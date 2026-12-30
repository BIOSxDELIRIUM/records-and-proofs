"""Offline regression tests for the public Heilbronn refresh and source checks."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
SAMPLE = "Reference44.lean"


class RefreshCase(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        base = Path(self.temp.name)
        self.package = base / "heilbronn"
        self.site = base / "upstream"
        self.proofs = self.package / "lean"
        self.points = self.package / "points"
        self.readme = base / "README.md"
        self.proofs.mkdir(parents=True)
        self.points.mkdir()
        self.readme.write_text("\n".join(f"<!--{m}-->old<!--/{m}-->" for m in
                                          ("day", "count", "shapes", "lean", "table")))
        for f in ("certify.py", "verify.py", "update.py"):
            shutil.copyfile(HERE / f, self.package / f)
        shutil.copyfile(HERE / "lean" / SAMPLE, self.proofs / SAMPLE)
        self.source("triangle")
        self.refresh()

    def source(self, shape, *, owner="BIOSxDELIRIUM", value=None, frame=None, points=None, file=None):
        frames = {"square": "unit-square", "triangle": "right", "circle": "unit-disk", "convex": "free"}
        scores = {"square": "0.25", "triangle": "0.5", "circle": "0.07957747154594766788", "convex": "0.5"}
        if points is None:
            points = [["0", "0"], ["0.500", "0"], ["0", "1"]]
            if shape == "convex":
                points.append(["0.5", "1"])
        row = dict(variant=shape, n=len(points), frame=frame or frames[shape], points=points,
                   value={"decimal": value or scores[shape]}, credit={"found": {"name": owner}})
        path = self.site / "data" / "canonical" / shape / (file or f"n{len(points)}.json")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(row))

    def call(self, script, *args, optimize=False, ok=True):
        cmd = [sys.executable, "-B"] + (["-O"] if optimize else [])
        proc = subprocess.run([*cmd, self.package / script, *args], cwd=self.package.parent,
                              capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode == 0, ok, proc.stdout + proc.stderr)
        return proc.stdout + proc.stderr

    def refresh(self, **kw):
        return self.call("update.py", self.site, **kw)

    def snapshot(self):
        return {p.name: p.read_bytes() for p in [self.readme, *self.points.iterdir(), *self.proofs.iterdir()]}

    def test_changes_all_shapes_and_idempotence(self):
        for shape in ("square", "convex", "circle"):
            self.source(shape)
        self.refresh()
        self.assertEqual(set(p.name for p in self.proofs.glob("*.lean")),
                         {SAMPLE, "Square3.lean", "Circle3.lean", "Triangle3.lean", "Convex4.lean"})
        self.assertIn("<!--lean-->4<!--/lean-->", self.readme.read_text())
        self.assertIn("4 of 4 configurations verified", self.call("verify.py"))
        previous = self.snapshot()
        self.refresh()
        self.assertEqual(previous, self.snapshot())

    def test_retire_last_previous_witness(self):
        self.source("square")
        self.source("triangle", owner="Another contributor")
        self.refresh()
        self.assertFalse((self.proofs / "Triangle3.lean").exists())
        self.assertTrue((self.proofs / "Square3.lean").exists())
        self.assertEqual((self.proofs / SAMPLE).read_bytes(), (HERE / "lean" / SAMPLE).read_bytes())
        self.assertIn("<!--lean-->1<!--/lean-->", self.readme.read_text())
        self.assertNotIn(SAMPLE, self.readme.read_text())
        self.call("verify.py")

    def test_same_size_new_witness(self):
        old = (self.proofs / "Triangle3.lean").read_bytes()
        self.source("triangle", points=[["0", "0"], ["1", "0"], ["0", "0.50"]])
        self.refresh()
        self.assertNotEqual((self.proofs / "Triangle3.lean").read_bytes(), old)
        self.call("verify.py")
        (self.proofs / "Triangle3.lean").write_bytes(old)
        self.assertIn("stale certificate", self.call("verify.py", ok=False))

    def test_malformed_sources_cannot_change_published_files(self):
        before = self.snapshot()
        for kw in (dict(owner="Different"), dict(value="0.8"), dict(frame="free"),
                   dict(points=[["0", "0"], ["0.1", "0"], ["1", "0"]]),
                   dict(points=[["0", "0"], ["0.1", "0"], ["0", "5"]]),
                   dict(points=[["0", "0"], ["1/2", "0"], ["0", "1"]])):
            with self.subTest(kw=kw):
                self.source("triangle", **kw)
                self.refresh(ok=False)
                self.refresh(ok=False, optimize=True)
                self.assertEqual(before, self.snapshot())
        self.source("triangle")
        self.source("triangle", file="n003.json")
        self.refresh(ok=False)
        self.assertEqual(before, self.snapshot())

    def test_missing_or_extra_sources_fail(self):
        p = self.proofs / "Triangle3.lean"
        original = p.read_bytes()
        p.unlink()
        self.assertIn("missing or stale", self.call("verify.py", ok=False))
        p.write_bytes(original)
        (self.proofs / "Square7.lean").write_bytes(original)
        self.assertIn("unmatched", self.call("verify.py", ok=False))
        self.refresh()
        self.call("verify.py")

    def test_reference_is_mandatory_and_exact(self):
        p = self.proofs / SAMPLE
        p.write_text("damaged")
        for mode in (True, False):
            self.assertIn("reference", self.call("verify.py", ok=False, optimize=mode))
            self.assertIn("reference", self.refresh(ok=False, optimize=mode))
        p.unlink()
        self.assertIn("reference", self.refresh(ok=False))

    def test_unrelated_files_and_missing_markers(self):
        other = self.proofs / "ForeignExample.lean"
        other.write_text("This is not a managed file.")
        before = self.snapshot()
        self.assertIn("unexpected file", self.refresh(ok=False))
        self.assertEqual(self.snapshot(), before)
        other.unlink()
        self.readme.write_text("no section markers")
        self.source("circle")
        before = self.snapshot()
        self.refresh(ok=False, optimize=True)
        self.assertEqual(self.snapshot(), before)


    def test_low_precision_cannot_hide_a_wrong_value(self):
        self.source("circle", value="0.07957747")
        before = self.snapshot()
        self.refresh(ok=False)
        self.assertEqual(before, self.snapshot())

    def test_removed_pair_still_listed(self):
        self.source("square")
        self.refresh()
        (self.points / "square-n003.json").unlink()
        (self.proofs / "Square3.lean").unlink()
        self.assertIn("incorrect README", self.call("verify.py", ok=False))

    def test_mismatched_input_and_incomplete_refresh(self):
        self.source("square")
        self.refresh()
        before = self.snapshot()
        p = self.site / "data/canonical/triangle/n3.json"
        original = json.loads(p.read_text())
        p.unlink()
        self.assertIn("missing table row", self.refresh(ok=False))
        for kw in ({"variant": "circle"}, {"n": 3.25}, {"n": 4}, {"credit": None},
                   {"value": {"decimal": "0.1"}}, {"value": {"decimal": "1/2"}},
                   {"value": {"decimal": "0"}}):
            with self.subTest(kw=kw):
                p.write_text(json.dumps({**original, **kw}))
                self.refresh(ok=False, optimize=True)
                self.assertEqual(before, self.snapshot())

    def test_value_rounding_must_never_overstate_the_bound(self):
        # The source rounds to 0.5 but the determinant is just below it.
        self.source("triangle", value="0.50000000000000000000000000000000",
                    points=[["0", "0"], ["0.499999999999999999999999999999998", "0"], ["0", "1"]])
        self.refresh()
        self.assertIn("| 3 | 0.499999999999999999 |", self.readme.read_text())
        self.call("verify.py")
        self.readme.write_text(self.readme.read_text().replace("0.499999999999999999", "0.500000000000000000"))
        self.assertIn("incorrect README table", self.call("verify.py", ok=False))

    def test_truncated_value_and_non_decimal(self):
        f = self.points / "triangle-n003.json"
        d = json.loads(f.read_text())
        for bad in ["1", "0.1", "1/2", "0", "0.0", "5e-1"]:
            with self.subTest(value=bad):
                f.write_text(json.dumps({**d, "value": bad}))
                self.call("verify.py", optimize=True, ok=False)

    def test_higher_bound_same_slot_and_unchanged_neighbour(self):
        self.source("square")
        self.refresh()
        old = self.snapshot()
        self.source("triangle", value="0.75", points=[["0", "0"], ["0.75", "0"], ["0", "1"]])
        self.refresh()
        new = self.snapshot()
        for key in (SAMPLE, "Square3.lean", "square-n003.json"):
            self.assertEqual(old[key], new[key])
        self.assertNotEqual(old["Triangle3.lean"], new["Triangle3.lean"])
        self.assertIn("0.750000000000000000", self.readme.read_text())
        self.call("verify.py")

    def test_44_point_row_does_not_replace_history(self):
        frozen = (self.proofs / SAMPLE).read_bytes()
        # Points on a parabola have consecutive-triple area 10^-6.
        values = [[f"{i/100:.2f}", f"{i*i/10000:.4f}"] for i in range(44)]
        self.source("square", value="0.000001", points=values)
        self.refresh()
        self.assertEqual(frozen, (self.proofs / SAMPLE).read_bytes())
        self.assertNotEqual(frozen, (self.proofs / "Square44.lean").read_bytes())
        self.assertIn("(heilbronn/lean/Square44.lean)", self.readme.read_text())
        self.call("verify.py")

    def test_same_rational_input(self):
        old = self.snapshot()
        self.source("triangle", points=[["00.000", "-0"], ["00.500000", "0"], ["0", "01.0"]])
        self.refresh()
        self.assertEqual(old["Triangle3.lean"], (self.proofs / "Triangle3.lean").read_bytes())
        self.assertEqual(old["README.md"], self.readme.read_bytes())
        self.call("verify.py")

    def test_bad_or_malformed_decimal_input(self):
        before = self.snapshot()
        for x in ["1e-2", "0/0", "", "∞", "NaN", "-Infinity", 0.5, None, "1.2.3"]:
            with self.subTest(value=x):
                self.source("triangle", points=[["0", "0"], [x, "0"], ["0", "1"]])
                self.refresh(ok=False, optimize=True)
                self.assertEqual(self.snapshot(), before)
        self.source("triangle", points=[["0", "0"], ["0.5"], ["0", "1"]])
        self.refresh(ok=False, optimize=True)
        self.assertEqual(self.snapshot(), before)

    def test_credit_is_not_a_substring(self):
        for wrong in (["BIOSxDELIRIUM"], {"BIOSxDELIRIUM": "lab"}, "BIOSxDELIRIUM-extra"):
            self.source("square", owner=wrong)
            self.refresh()
            self.assertFalse((self.proofs / "Square3.lean").exists())
        self.source("square", owner="OtherBIOSxDELIRIUM")
        self.refresh()
        self.assertFalse((self.proofs / "Square3.lean").exists())
        self.source("square", owner="Researcher and BIOSxDELIRIUM")
        self.refresh()
        self.assertTrue((self.proofs / "Square3.lean").exists())
        self.call("verify.py")


if __name__ == "__main__":
    unittest.main()

#!/bin/bash
# tools/nanoda.sh MODULE THEOREM...
# Writes the theorems with everything they depend on, the used part of Mathlib included, into one file and checks it with
# nanoda, a kernel written independently of Lean's. Any axiom other than the three below is an error.
# Both programs are in the folder bin of the Lean toolchain. Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."
bin=$(lake env printenv LEAN_SYSROOT)/bin
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
module=$1; shift
names=$(printf '"%s",' "$@")
lake env "$bin/leanexport" "$module" -- "$@" > "$dir/proof.export"
cat > "$dir/config.json" <<J
{"export_file_path": "$dir/proof.export",
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "num_threads": ${THREADS:-4},
 "pp_declars": [${names%,}], "pp_to_stdout": true, "print_success_message": true}
J
"$bin/nanoda_bin" "$dir/config.json"

# Reproduction notes

## Compact export

The standard Lean 4.36.0 exporter reserves space initially for 10,000,000 expressions. During a preliminary macOS run its process reached **945,274,880 bytes of resident memory** before the first watchdog stopped it. That exceeded the 650 MB local target. The interrupted export was discarded.

The completed replay used a separate local build of the official writer from the pinned distribution. Its source is generated in the temporary build directory by the function `compact_exporter` in [verify.py](verify.py). The implementation is derived from Lean FRO's LeanExport.Basic and the LeanExport CLI entry point by Henrik Böving, distributed with Lean under the Apache 2.0 license. The source check requires the following exact SHA-256 digests.

| Pinned source | SHA-256 |
|---|---|
| LeanExport/Basic.lean | `2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa` |
| LeanExport.lean | `ec95c53d108c5b014e7a53d6b88a4dbe41dc75c2e55102b2f8211268fcb94cf5` |
| Temporary compact exporter | `035adf2b1d88f3bea710b354f109f4fc2bb00b42942c4e174398d05a0158580f` |

The temporary writer imports only its needed modules, starts the three large hash tables at 4,096 entries, and includes the CLI entry point in the same compilation unit. The tables grow ordinarily on demand. The declaration traversal, proof term output and all checking rules are unchanged. No installed source or executable is edited. The generated binary is discarded with the temporary directory. The original writer can also be selected explicitly on larger machines.

Checking proceeds in distinct processes. The Lean kernel and leanchecker first verify each source module. The export then finishes writing all selected declarations before the unchanged Nanoda executable is started on that export. Its configuration uses one checking worker, the natural and string extensions, a hard error on an unpermitted axiom, and a whitelist of propext, Classical.choice and Quot.sound.

## Successful run

The full low-priority serial run used a new empty cache and an external process supervisor. The local supervisor paused before Nanoda during high memory pressure. A scalar comparison theorem was added at this point. The replay then resumed the same initially empty build directory. It reused only modules that matched the source and dependency hashes. The final export includes all updated modules. Both command logs are included. The supervisor measured memory and allowed the next command only during low wired-memory pressure. It is unnecessary for mathematical verification.

[receipts/resources.log](receipts/resources.log) records one line per command. Fields are executable, final argument, exit status, elapsed seconds, maximum resident memory from the operating system in bytes, maximum sampled child RSS in bytes, and wired-down pages before launch. The negative-control compilation has expected exit status 1. The maximum recorded process RSS was **521,306,112 bytes** during the completed 105-command run. The compact exporter used **424,280,064 bytes**, and Nanoda peaked at **490,258,432 bytes**. These values describe this run on the local Mac. They are not resource guarantees on other machines.

The successful export had SHA-256 `ecf5ca6a5d7a9051c2934c2d65931e46c53b447cb38c52c67091f5b0e0e5d4b3`. The proof is distributed as source. Verification does not depend on that export file.


## Checking the completed export

The stock `leanchecker --from-export` command also accepted the completed stream. It reloads the exported declarations into an empty kernel environment. See [receipts/from-export.log](receipts/from-export.log) for the outcome and [receipts/from-export-rss.log](receipts/from-export-rss.log) for the separate process measurement. This check was run directly on the full export above and is included in the packaged `--all` command.

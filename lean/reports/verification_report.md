# Verification report

Generated from the logs in `logs/verify-20261225T022034Z/` (command: `ALLOW_NO_SANDBOX=1 SKIP_FULL_EXPORT_PARANOID=1 bash scripts/verify_all.sh`).

* Date (UTC): 2026-12-25T02:20:34Z; machine: Linux 6.18.44-fc-v5705 x86_64, 2 cores, 8 GB of memory.
* Lean (version 4.35.0-rc2, x86_64-unknown-linux-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release)
* Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`, compiled from source in this environment (the cache server could not be reached).
* SHA-256 of the list of source hashes: `b7263300437ac3b1b1a6f79832a71ded7b836c905c53067241f7fef2911dcff0`

| Step | What | Result | Seconds |
|---|---|---|---|
| `00-sources` | static source checks: no forbidden keyword, sizes, one lakefile | passed | 0 |
| `00-generated` | `Challenge.lean`, `comparator.json`, `axioms.lean` agree with the library and `Solution.lean` | passed | 0 |
| `01-clean` | delete the build products of this project | passed | 0 |
| `01-build` | build the library and `Solution.lean` from scratch (Mathlib products kept) | passed | 142 |
| `01-build-challenge` | build `Challenge.lean` | passed | 5 |
| `02-axioms-print` | `#print axioms` for all compared theorems | passed | 2 |
| `02-axioms-check` | only `propext`, `Quot.sound`, `Classical.choice` | passed | 0 |
| `03-comparator` | Comparator: `Solution` proves exactly the statements of `Challenge`; kernels: Lean, Nanoda | not run: bwrap not installed: sandboxed run impossible | 0 |
| `04-check` | `lake check`: replay of the project through the kernel | not run: bwrap not installed: sandboxed run impossible | 0 |
| `05-check-paranoid` | replay of the whole export through every kernel | not run: bwrap not installed: sandboxed run impossible | 0 |
| `06-comparator-paranoid` | Comparator, replay through every kernel of the toolchain | not run: bwrap not installed: sandboxed run impossible | 0 |
| `07-palomar-local` | Comparator with the external kernels of the Palomar template | not run: bwrap not installed: sandboxed run impossible | 0 |
| `03-comparator-NOSANDBOX` | Comparator: `Solution` proves exactly the statements of `Challenge`; kernels: Lean, Nanoda | passed | 185 |
| `04-check-NOSANDBOX` | `lake check`: replay of the project through the kernel | passed | 1058 |
| `05-check-paranoid-NOSANDBOX` | replay of the whole export through every kernel | not run: SKIP_FULL_EXPORT_PARANOID=1: the paranoid replay of the whole export (Mathlib included) needs more memory than the machine has | 0 |
| `06-comparator-paranoid-NOSANDBOX` | Comparator, replay through every kernel of the toolchain | passed | 609 |
| `07-palomar-local-NOSANDBOX` | Comparator with the external kernels of the Palomar template | passed | 281 |
| `08-negative-sorry-NOSANDBOX` | negative control: a proof of `Solution.lean` is replaced by `sorry` | rejected as expected | 68 |
| `09-negative-definition-NOSANDBOX` | negative control: a definition of `Challenge.lean` is changed | rejected as expected | 60 |

## What was not run, and why

* **Sandboxed runs of Comparator and `lake check`** (steps 03–07 without the suffix): `bwrap` is not installed on this machine. The package was not in the package
  index of the machine, and updating the index was not permitted in this session.
  The same commands were run with `--inadvisably-no-sandbox`. The CI workflow of the repository installs `bwrap` and runs the sandboxed steps.
* **Paranoid replay of the whole export** (step 05): skipped on purpose. In the author's earlier project 8–16 GB of memory were not enough for it, and this
  machine has 8 GB; it was not tried here. Step 06 replays everything that the compared theorems use.
* Any check by Palomar: not run, nothing was submitted there. Runs of the CI workflow on GitHub Actions are recorded in `REVIEW_AND_VERIFICATION.md`, not here.
* No printed source of an outside theorem was opened, except one page (Waldhausen 1968, p. 65). No human has reviewed the Lean code.

## What the checks mean

They show that the Lean proofs of the statements in `Challenge.lean` are complete and use only the three standard axioms. They say nothing about the
truth of the hypotheses of these statements, nor about whether the statements say what the paper says. For this see `reports/ledger.md` and `reports/reviews/`.

# AI disclosure

The paper contains this statement:

> The main model was Claude Opus 5.6 (Anthropic). The author proposed the problem to the model, gave the directions of the work and proposed the generalizations, in the chat with the model. The main writing of the paper and the proofs were done by Claude Opus 5.6.

The Lean code in `lean/` was written by Claude Opus 5.6 (Anthropic). The review reports in `lean/reports/reviews/` were written by separate instances of Claude Opus 5.6.

## Formalization in Lean 4

*What is formalized.* 46 statements, collected in the file `lean/Challenge.lean`. 14 have no hypothesis. The others, among them Theorems A, B and C and the answer to Bing's question, are proved from explicit hypotheses that stand for published theorems which Mathlib lacks, among them the Poincaré conjecture. Every formal proof is complete and uses no axiom beyond the three standard ones of Lean.

*What is not formalized.* Theorem D, Lemma 2.3 and the parts listed in [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md). The correspondence between the formal statements and hypotheses, the paper and the cited sources has been checked only by AI systems.

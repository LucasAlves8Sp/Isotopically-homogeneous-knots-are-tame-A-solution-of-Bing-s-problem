# What was done about the findings of the reviews

The reports `review-*.md` are the unchanged texts of the checker agents. Some of their findings refer to intermediate versions. This file was written by the
agent that wrote the code.

| Review | Findings | Done |
|---|---|---|
| 01 | P1 (`OrientationPreservingAt` too weak, which made one hypothesis false), P2, P3, P4 | corrected in Lean before the proofs were finished |
| 02 | Q1–Q5, Q8 | corrected in docstrings, ledger, README and `formalization.yaml` |
| 02 | Q6 (two redundant clauses), Q7 (an elementary proof of `EmbeddedLoopsRigid` from another theorem) | not done; both are optional and change nothing in the results |
| 03 | F1 (a false sentence in the new proof of Lemma 3.3), F2–F16 | corrected in the paper and in docstrings. The Lean proof of Lemma 3.3 was right |
| 04 | 1–17 | corrected in the paper. Corollary 9.6 is now also formalized in the form of the paper (`cor_9_6_group`) |
| final | N1 (an intermediate `Challenge.lean` did not compile) | corrected, including the cause in `scripts/make_challenge.py` |
| final | N2 (Table 1 cut off in the PDF), N4–N14, N16 | corrected |
| final | N3 (no record of the Comparator run) | the run on the final files is in `logs/` and `reports/verification_report.md` |
| final | N15 | no action needed |
| 05 | 1–25 (review of the version in which eleven former hypotheses are proved or replaced) | corrected in the ledger, the paper, `PAPER_CHANGES.md`, README files, `formalization.yaml`, docstrings; unused lemmas and imports removed. Exception: `adm_Icc` stays, because the two files in `Classical/` are kept as copied |
| 06 | 1 (Kwasik–Schultz was cited as if their orbits were wild), 2–14 (review of the second revision: Lemma 2.3, Corollary 9.4, `WaldhausenProduct`) | corrected in the paper, ledger, README files, `PAPER_CHANGES.md`, docstrings; one unused import removed |

Review 02, Q7: `EmbeddedLoopsRigid` is no longer a hypothesis; it is proved in `OneDim.lean`.

The corrections made after reviews 05 and 06 were not reviewed again by a checker. They concern wording in the paper and the documentation, docstrings, imports,
and the removal of unused lemmas. No statement in `Challenge.lean` changed after review 06.

`PAPER_CHANGES.md`, `AUDIT_PROMPT.md` and the paths under `/home/claude/` that the reviews mention are working files that are not part of this repository.

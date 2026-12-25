# Isotopically homogeneous knots are tame: a solution of Bing's problem

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25620849.svg)](https://doi.org/10.5281/zenodo.25620849)
[![Hexagon](https://img.shields.io/badge/hexagon-2612.07572-1d4ed8.svg)](https://hexagonmath.org/2612.07572)
[![Lean 4](https://img.shields.io/badge/Lean_4-46_statements,_14_unconditional-2f6f4f.svg)](lean/)
[![CI](https://github.com/LucasAlves8Sp/Isotopically-homogeneous-knots-are-tame-A-solution-of-Bing-s-problem/actions/workflows/ci.yml/badge.svg)](https://github.com/LucasAlves8Sp/Isotopically-homogeneous-knots-are-tame-A-solution-of-Bing-s-problem/actions/workflows/ci.yml)

**Lucas Alves de Almeida** (independent researcher, ORCID [0009-0009-5606-7291](https://orcid.org/0009-0009-5606-7291))

**Main result.** Let $K\subset\mathbb R^3$ be a simple closed curve such that every point of $K$ can be carried to every other point by an ambient isotopy that preserves $K$ at each time. Then **$K$ is tame**. This answers a question of R H Bing (Problem 52 in W. Lewis's list, *Topology Proc.* 8 (1983)), as conjectured by Shilepsky. The local form is sharper: a point of $K$ is locally flat if and only if some $K$-preserving motion, defined only near that point, moves it.

**What Lean checks.** 46 statements of the paper are proved in Lean 4 with Mathlib, without `sorry` and without added axioms. 14 of them have no hypothesis. **The other 32, among them Theorem A and the answer to Bing's question, are proved from published theorems that Mathlib lacks**, which are explicit hypotheses of the Lean theorems and are not checked by Lean. One of them is the Poincaré conjecture. See [Dependencies](#dependencies).

| | |
| --- | --- |
| Paper (PDF) | [`paper/Isotopically_Homogeneous_Knots_Are_Tame.pdf`](paper/Isotopically_Homogeneous_Knots_Are_Tame.pdf), preprint, not peer reviewed |
| Zenodo | [doi:10.5281/zenodo.25620850](https://doi.org/10.5281/zenodo.25620850) (all versions: [10.5281/zenodo.25620849](https://doi.org/10.5281/zenodo.25620849)), published 25 December 2026 |
| Hexagon preprint | [hexagon:2612.07572v1](https://hexagonmath.org/2612.07572) [math.GT], 25 December 2026 |
| Lean formalization | [`lean/`](lean/); 46 statements compared by Comparator, main theorem `BingProblem.Paper.theorem_A`, Bing's problem `BingProblem.Paper.cor_1_3` |
| Review and verification | [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) |
| AI disclosure | [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) |

## Abstract

Bing asked whether a simple closed curve $K$ in 3-space must be tame if every point of $K$ can be carried to every other point by an ambient isotopy that preserves $K$ at each time. Shilepsky conjectured that the answer is yes. We prove that it is. More precisely, a single point of $K$ is locally flat exactly when some $K$-preserving isotopy moves it, even if the isotopy is defined only near that point. The proof closes up a short piece of the isotopy to a periodic family of local maps in an auxiliary 3-manifold. We also describe all motions of a wild knot along itself, and we show that dimension three is essential.

## What is proved

- **Theorem A.** Let $M$ be a 3-manifold without boundary, $K\subset M$ a 1-manifold and $p\in K$ not an endpoint. Then $K$ is locally flat at $p$ if and only if $p$ is locally movable, that is, some motion defined near $p$ that preserves $K$ at each time moves $p$.
- **Corollary 1.3 (Bing's problem).** Every isotopically homogeneous simple closed curve in $\mathbb R^3$, or in any 3-manifold without boundary, is tame.
- **Theorem B.** A path $(g_t)$ of homeomorphisms of $K$ with $g_0=\mathrm{id}$ is realized by a $K$-preserving isotopy of $\mathbb R^3$ if and only if every $g_t$ fixes every wild point of $K$. So a wild point is pinned, and everything else is free.
- **Theorem C.** A nondegenerate one-dimensional continuum in a 3-manifold that is isotopically homogeneous is a tame simple closed curve.
- **Theorem D.** Dimension three is essential: for $k\ge1$ and $n\ge k+3$ there is an action of $SO(k+1)$ on $\mathbb R^n$ with an orbit homeomorphic to $S^k$ that is wild at every point. (Everywhere wild isotopically homogeneous circles in $\mathbb R^4$ already follow from work of Cannon and Daverman; see Remark 10.2 of the paper.)

Section 9 draws consequences for ambiently homogeneous wild knots, toroidal knots, knots that pierce no disk, one-dimensional orbits and laminations.

### Idea of the proof

1. **Small loops decide.** By a theorem of Boyd and Wright it is enough that small loops near $K$ that do not link $K$ contract near $K$ without touching it.
2. **Closing up the motion** (Sections 3–4). The motion pushes a point $a$ of $K$ a short way to $b$. Cut out the piece of $K$ between them and glue its ends by the motion: $K$ becomes a closed curve $\widehat K$ in a new 3-manifold $X$, and the motion becomes a periodic family of local maps.
3. **Embedded tori** (Section 5). A small loop around $K$ sweeps out a singular torus. A theorem of Gabai replaces it by embedded tori around $\widehat K$, as close to $\widehat K$ as we like.
4. **A central element** (Section 6). The track of a point under the periodic family commutes with every small loop.
5. **The region between two tori** (Section 7). It has a central element in its fundamental group, so by Stallings' theorem it fibers over the circle, and a count of Betti numbers shows that its fundamental group is $\mathbb Z^2$. So a loop that has linking number zero and does not go around $\widehat K$ contracts there.
6. **Coming back** (Sections 7–8). A folding map $X\to\mathbb R^3$, built from the inverse motion, carries the contraction to a small ball and keeps it off $K$. This gives Theorem 3.6 (small loops contract), and with the loop theorem and Boyd–Wright, Theorem A.

## Dependencies

### Mathematical dependencies

The formalization takes 20 results as hypotheses. Each is a named proposition with its source in the docstring (`lean/BingProblem/Hypotheses.lean`, `lean/BingProblem/ConseqDefs.lean`). Rows 1–13 form the structure `LoopInputs`, rows 1–15 the structure `MainInputs`. The labels (T1)–(T10) are those of Table 1 of the paper.

| # | Theorem taken as a hypothesis (Lean name) | Source |
| --- | --- | --- |
| 1 | `H₁(ℝ³∖K) ≅ ℤ`, the isomorphism given by a map `ℝ³∖K → S¹` (`KnotComplementH1`) | Hatcher AT, Prop. 2B.1(b), Thm. 4.57 |
| 2 | loops in the complement of an arc in `ℝ³` are null-homologous (`ArcComplementH1`) | Hatcher AT, Prop. 2B.1(a) |
| 3 | (T5) compact connected subsets of 3-manifolds have small neighbourhoods that are compact regions with bicollared boundary and connected interior (`SmallRegions`) | Moise 1952; Bing 1959; regular neighbourhoods |
| 4 | `H₂(𝕋²) ≅ ℤ`; a self-map of `𝕋²` acts on it by the determinant on `H¹`; maps `S² → 𝕋²` are zero on `H₂` (`TorusH2`) | Hatcher AT, Ex. 2.3, 3.7, Prop. 1.33 |
| 5 | (T2) the class of a singular torus in a compact region is a sum of classes of disjoint embedded tori and spheres (`TorusNormZero`) | Gabai 1983, Cor. 6.18; Person 1993 (closed case: Chen–Matveyev, Geom. Topol. 4 (2000), Thm. 2.3); Lemma 2.3 of the paper for manifolds with boundary |
| 6 | a null-homologous embedded torus is not crossed exactly once by a closed curve or by an arc with ends on the boundary (`IntersectionPairing`) | Hatcher AT, Thm. 3.43, pp. 249–254 |
| 7 | (T4) if `∂W` is one torus, some loop `(m,n) ≠ 0` on it is null-homologous in `W`; a simply connected `W` has no torus in its boundary (`HalfLivesHalfDies`) | Hatcher 3M, Lemma 3.5 |
| 8 | (T8) the kernel of `H₂(X∖C) → H₂(X)` is generated by one class `g`, and every torus that bounds a region around `C` represents `± g` (`LocalOrientationClass`) | Hatcher AT, Lemma 3.27, Thm. 3.43 |
| 9 | (T9, part 1) a 2-sphere splits `π₁` of a compact region as a free product (`SphereSplitting`) | Hatcher AT, Thm. 1.20; Hempel, Ch. 3 |
| 10 | (T10) a simply connected compact region bounded by one 2-sphere is a ball (`PoincareBall`) | Perelman 2002–03 + Brown's Schoenflies theorem |
| 11 | (T3) fibering theorem, irreducible `A`, toral boundary (`StallingsFibration`) | Stallings 1962; Hempel, Thm. 11.6 |
| 12 | `π₁` of a compact connected surface with boundary is free of finite rank (`SurfaceGroupsFree`) | classification of surfaces; Hatcher AT, §1.A |
| 13 | `rank H₁(A) = rank H₂(A) + 1` for a connected region with nonempty toral boundary (`EulerCharTori`) | Hatcher AT, Cor. 3.37 |
| 14 | (T1) a simple closed curve in `ℝ³` with 1-ALG complement at each point is locally flat (`BoydWright`) | Boyd–Wright 1973, Main Theorem, p. 646 |
| 15 | (T9, part 2) a compact region with compressible torus boundary is `W₁` plus a 1-handle, `∂W₁` a sphere (`TorusCompression`) | Papakyriakopoulos 1957; Hempel, Thm. 4.2 |
| 16 | (T6) a locally flat simple closed curve in `ℝ³` is tame (`LocallyFlatIsTame`) | Bing 1954; Moise 1954 |
| 17 | the locally flat part `K∖Wild(K)` has a closed product neighbourhood in `ℝ³∖Wild(K)` (`TubularNeighborhood`) | Moise 1954; regular neighbourhoods |
| 18 | an orientable bundle over `S¹` with fibre an annulus and two boundary tori is `𝕋² × [0,1]` (`AnnulusBundles`) | classification of surfaces; Farb–Margalit, Prop. 2.4 |
| 19 | a bicollared torus in `𝕋² × (0,1)` that is injective on `π₁` is taken to `𝕋² × {1/2}` by a homeomorphism of `𝕋² × [0,1]` (`WaldhausenProduct`) | Waldhausen, Ann. of Math. 87 (1968), Prop. 3.1 and Cor. 3.2, p. 65 |
| 20 | a homogeneous locally connected 1-dimensional continuum is a simple closed curve or the Menger curve (`AndersonCurves`) | Anderson 1958 (two papers) |

| Result | Lean | Depends on |
| --- | --- | --- |
| Construction of $X$, of the periodic family and of the folding map (Lemmas 4.3, 4.4, 4.6); (T7) for closed subsets that embed in a circle; Lemmas 2.1, 3.1–3.3, 3.5, 4.1, 6.1, 10.1; Section 4.1 | `section_4_closing`, `fact_T7`, `lemma_*`, `sec_4_1_*` | **nothing** (14 statements) |
| Theorem 3.6 (small loops contract), Propositions 5.3 and 7.1 | `theorem_3_6`, `prop_5_3`, `prop_7_1` | 1–13 |
| **Theorem A** | `theorem_A` | 1–15 |
| **Corollary 1.3 (Bing's problem)** in $\mathbb R^3$ | `cor_1_3` | 1–15, 16 |
| Theorem B | `theorem_B`, `theorem_B_endpoint` | 1–15, 17 |
| Theorem C | `theorem_C`, `theorem_C_R3` | 1–15, 20; 1–15, 16, 20 |
| Corollary 9.4 (toroidal knots) | `cor_9_4`, `cor_9_4_wild` | 1–15, 17, 19; 17, 19 |
| Theorem D, Lemma 2.3 | not formalized | |

The complete table for all 46 statements is in [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md). Some hypotheses are a consequence of the cited theorem rather than its literal statement; the short steps in between are listed in Section 12 of the paper and in [`lean/reports/ledger.md`](lean/reports/ledger.md). Remark 7.4 of the paper explains how to avoid the Poincaré conjecture; that variant is not formalized.

**Quoted theorems that Mathlib lacks and that are proved here:** invariance of domain, the no-retraction theorem, forms of van Kampen's theorem, the covering space of a subgroup, finite generation of $\pi_1$ of a compact region, homotopy of close maps into a 3-manifold, Effros' theorem for compact metrizable spaces, and extension of circle-valued maps in dimension one.

### Software dependencies

Lean `v4.35.0-rc2` and Mathlib at commit [`0653561`](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55), pinned in `lean/lakefile.toml` and `lean/lake-manifest.json`. No other library is required directly. Two files (`lean/BingProblem/Classical/`, the arc theorem) are copied from [Double-midset-conjecture-for-metric-continua](https://github.com/LucasAlves8Sp/Double-midset-conjecture-for-metric-continua). The sandboxed checks need `bubblewrap`.

## Contents

| Path | Description |
| --- | --- |
| [`paper/Isotopically_Homogeneous_Knots_Are_Tame.pdf`](paper/Isotopically_Homogeneous_Knots_Are_Tame.pdf) | The paper (PDF, 39 pages, December 2026) |
| [`paper/Isotopically_Homogeneous_Knots_Are_Tame.tex`](paper/Isotopically_Homogeneous_Knots_Are_Tame.tex), [`paper/references.bib`](paper/references.bib) | LaTeX source (`amsart`, figures in TikZ) and bibliography |
| [`lean/`](lean/) | Lean 4 / Mathlib formalization; see [`lean/README.md`](lean/README.md) |
| [`lean/reports/ledger.md`](lean/reports/ledger.md) | Every hypothesis: statement, source, where it is used, verdict of the review |
| [`lean/reports/`](lean/reports/), [`lean/logs/`](lean/logs/) | Verification report, reviews by separate AI agents, logs of the last full run |
| [`REVIEW_AND_VERIFICATION.md`](REVIEW_AND_VERIFICATION.md) | Coverage of the paper by the Lean code, divergences, checks |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | Use of AI |
| [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json) | Citation metadata |
| [`LICENSE.md`](LICENSE.md) | CC BY 4.0 for the paper and texts; Apache-2.0 for the Lean code |

## The Lean formalization

The statements are collected in [`lean/Challenge.lean`](lean/Challenge.lean), which imports only Mathlib, and are proved under the same names in `lean/Solution.lean`. The library has about 14,800 lines in 44 files. The main theorem and Bing's problem are

```lean
theorem BingProblem.Paper.theorem_A (H : MainInputs) {M : Type*} [TopologicalSpace M]
    [Manifold3 M] {K : Set M} (hK : IsOneManifold K) {p : M} (hp : IsInteriorPoint K p) :
    LocallyFlatAt K p ↔ LocallyMovable K p

theorem BingProblem.Paper.cor_1_3 (H : MainInputs) (H6 : LocallyFlatIsTame) {K : Set E3}
    (hK : IsSimpleClosedCurve K) (hom : IsotopicallyHomogeneous K) : Tame K
```

Here `IsotopicallyHomogeneous K` says that for all `p q ∈ K` there is a level-preserving homeomorphism of `M × [0,1]` that starts at the identity, preserves `K` at every time and carries `p` to `q`; `Tame K` says that a homeomorphism of `ℝ³` carries `K` onto a polygon. The arguments `H` and `H6` are the outside theorems of the table above.

**Not formalized:** Theorem D; Lemma 2.3, whose case of one torus is contained in hypothesis 5; the last sentence of Corollary 9.7; tameness, as opposed to local flatness at every point, in 3-manifolds other than $\mathbb R^3$; the remarks except 7.3 and 7.6.

**Checks** (details in [`lean/reports/verification_report.md`](lean/reports/verification_report.md)):

| Check | Result |
| --- | --- |
| clean `lake build` against the pinned Mathlib | no errors; the only `sorry`s are the deliberate ones in `Challenge.lean` |
| axiom audit (all 46 compared results) | only `propext`, `Classical.choice`, `Quot.sound` |
| `lake comparator`, `Solution` against `Challenge` | accepted by the Lean kernel and nanoda (unsandboxed run) |
| `lake check` | passed (unsandboxed) |
| `lake comparator --paranoid` | accepted by every kernel of the toolchain (unsandboxed) |
| Palomar-style run with external kernels | accepted (unsandboxed; not a submission to Palomar) |
| `lake check --paranoid` on the whole export | not run (needs more memory than the 8 GB machine has) |
| negative controls (a `sorry` in `Solution.lean`; an altered definition in `Challenge.lean`) | both rejected, as they should be |
| GitHub Actions, sandboxed ([run 51715287308](https://github.com/LucasAlves8Sp/Isotopically-homogeneous-knots-are-tame-A-solution-of-Bing-s-problem/actions/runs/51715287308)): clean build, axiom audit, Comparator, `lake check`, `lake comparator --paranoid`, Palomar-style run, negative controls | all passed (negative controls rejected); whole-export `lake check --paranoid` not run there (memory) |

The local runs were unsandboxed, because bubblewrap was not available where the code was written. The [CI workflow](.github/workflows/ci.yml) runs the suite sandboxed on GitHub Actions, except the replay of the whole export; the [run of 25 December 2026](https://github.com/LucasAlves8Sp/Isotopically-homogeneous-knots-are-tame-A-solution-of-Bing-s-problem/actions/runs/51715287308) on commit `17c2c97` passed. These checks show that the Lean proofs are complete. They say nothing about the truth of the 20 hypotheses, or about whether the Lean statements say what the paper says.

## Building

**Paper.** In `paper/`, run `latexmk -pdf Isotopically_Homogeneous_Knots_Are_Tame.tex`.

**Lean.** In `lean/`, with Lean `v4.35.0-rc2` (installed by `elan` from `lean-toolchain`):

```
lake exe cache get
lake build                           # library and Solution
lake build Challenge                 # the statement file
lake env lean scripts/axioms.lean | python3 scripts/check_axioms.py
lake comparator --config comparator.json   # needs bubblewrap
bash scripts/verify_all.sh           # every check, logs in logs/verify-*/
```

## How to cite

Lucas Alves de Almeida, *Isotopically homogeneous knots are tame: a solution of Bing's problem*, preprint, Zenodo, 2026. [doi:10.5281/zenodo.25620849](https://doi.org/10.5281/zenodo.25620849). Also hexagon:2612.07572.

The DOI above always resolves to the latest version. Version 1 is [10.5281/zenodo.25620850](https://doi.org/10.5281/zenodo.25620850).

```bibtex
@misc{AlvesdeAlmeida2026bing,
  author = {Alves de Almeida, Lucas},
  title  = {Isotopically homogeneous knots are tame: a solution of {Bing}'s problem},
  year   = {2026},
  publisher = {Zenodo},
  note   = {Preprint, hexagon:2612.07572},
  doi    = {10.5281/zenodo.25620849},
  url    = {https://doi.org/10.5281/zenodo.25620849}
}
```

## Status

Preprint, not peer reviewed. No independent expert has yet verified the proofs, and no human has reviewed the Lean code or compared the Lean statements and hypotheses with the paper and the cited sources; that has been done only by AI agents (see `lean/reports/reviews/`). The work was done with extensive AI assistance; see [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md).

MSC 2020: Primary 57N45, 57M30; Secondary 57K10, 57K30, 57N37, 57S05, 54F15, 54H15.

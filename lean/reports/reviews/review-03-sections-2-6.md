# Review 03: Sections 2-6 against the Lean files (Agent C, checker)

Scope: Sections 2, 3, 4, 5, 6 of `paper/Isotopically_Homogeneous_Knots_Are_Tame.tex` (state of December 24, 2026, 1215 lines) against `Reduce`, `Meridian`, `Motion`,
`CleanStep`, `Translate`, `Tube`, `Glue`, `ClosingExists`, `Winding`, `TorusMaps`, `Homology`, `Regions`, `Tori`, `Chain`, `Central` (with `Defs`, `Hypotheses`, `Setup`, `Solution`).
The checker did not write the paper or the code. No project file other than this report was changed.

## Result

* **Fatal: none.** No result of Sections 2-6 was found to be false, and no step was found hidden in an undisclosed hypothesis.
* **Serious: 1 (F1).** One sentence in the new proof of Lemma 3.3 is false as written (order of quantifiers). The lemma is true, the Lean proof is right, and the repair is one extra constant.
* **Minor: 15 (F2-F16).** F2-F6 are places where paper and Lean use a slightly different argument, which the project rule forbids. The rest are wording, notation and documentation.

## How it was checked

* By machine: `#print axioms` for 20 library theorems of this batch gives only `propext`, `Classical.choice`, `Quot.sound`. The existing `.olean` files were used; nothing was rebuilt.
  No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `implemented_by` in the `.lean` files by text search.
* By machine: the counterexample in F1 was compiled as a Lean `example`.
* By script: for all 41 changes of `PAPER_CHANGES.md` with a text to look for (items 1-41), the new text is in the tex file, and the old text is gone except where the new text contains it.
  Items 42-43 (deleted macros) are done. There is no undefined `\cref`/`\eqref`. `germ` occurs only in label names, which are not printed.
* **By reading only:** everything else, in particular every "match" below and the mathematics of the paper.

## Table

"match*" = match, after a change listed in `PAPER_CHANGES.md`. "DIVERGES" = same statement, both proofs correct, but the argument is not the same (see the finding).

| Paper | Lean (file) | Verdict | Comment |
|---|---|---|---|
| 2.1 linking number by a map to R/Z | `IsLinkingClass` (Defs), `KnotComplementH1` | match* | |
| **Lemma 2.1**, par. 1: time `t_0` | `IsMotion.trim` (Motion) | DIVERGES | F2 |
| Lemma 2.1, par. 2: closing arc | `first_hit`, `reach`, `hj`, `scc_of_loop` in `reduce_to_R3` (Reduce); `Arc.exists_arc` (Classical/ArcParam) | match* | the arcwise connectedness theorem is proved, not assumed |
| Lemma 2.1, par. 3: motion of `p'` | end of `reduce_to_R3` | match | |
| **Lemma 2.2**, first statement | `NonSeparation.diff` (Meridian) | match | from (T7) |
| Lemma 2.2, second statement | `exists_complementary_arc`, `small_meridian` | match* | hypotheses `ArcComplementH1`, `MayerVietorisH1` |
| **Lemma 3.1** | `tracked_motion_exists` (CleanStep) | match* | first sentence inherits F2; Lean uses the open set `k((0,1))` where the paper uses `k((w/2,1/2))`, no difference |
| **Lemma 3.2** | `fam_small`, `ball_subset_image`, `fam_transport` (Motion) | match | |
| **Lemma 3.3** | `fam_open`, `inverse_family`; `lemma_3_3_injective` (Solution) | paper text **WRONG**, Lean right | F1 |
| Def. 3.4 | `IsCleanStep` (Setup) | match | |
| **Lemma 3.5** (a), (b) | `clean_times`, `IsTrackedMotion.clean_step` | match | Lean treats `s<s'` and `s>s'` at once by running the parameter from `s` to `s'` |
| **4.1** orientation of `G_t` | `IsCleanStep.orientation` (Translate) | match* | |
| 4.1 orientation of the inverse | `orientationAtScale_inv` (Glue) | match* | |
| 4.1 monotonicity | `hmono` in `IsCleanStep.translate` | DIVERGES | F4 |
| 4.1 reparametrization | `reparam_exists`, `IsCoord.reparam`, `IsCleanStep.translate` | DIVERGES | F3, another function `varpi` |
| **Lemma 4.1**, ball D, theta, sets, (O1)-(O3) | `tube_exists` (Tube) | match | step by step the same |
| eq. (thin) | `hthin` in `closing_exists` (ClosingExists) | match | |
| Def. 4.2 | `glueSetoid`, `ClosedUp`, `closedUpProj` (Setup) | match | |
| **Lemma 4.3** P open, locally injective, X Hausdorff | `proj_eq_iff`, `proj_open`, `proj_locInj`, `proj_locHomeo`, `isManifold` (Glue) | match | |
| Lemma 4.3 orientation | `exists_invChart`, `isOrientable` | match* | |
| Lemma 4.3 `K^`, `theta^` | `proj_mem_iff`, `Khat_arc`, `exists_theta` | match | |
| **Lemma 4.4** well defined, continuous, preimage of `K^` | `FoldData.closing` (`T0`, `hT01`, `hT`, `T_mem`) | match | |
| Lemma 4.4 degree 1 | `T_deg` in `FoldData.closing` | DIVERGES | F5 |
| Lemma 4.4 last claim | `hemb` in `FoldData.closing` | match* | |
| **Lemma 4.6** definition, continuity, `Phi^{-1}(K)=K^` | `psi`, `psi_form`, `psi_cont`, `psi_resp`, `exists_Phi` | match | Lean covers O by three closed pieces, the paper refers `O_b` back to `O_a`; same formulas |
| Lemma 4.6 homotopy | `foldH`, `foldH_cont`, `foldH_zero`, `foldH_one` | match | |
| **4.5** classes, `Pi`, eq. (det) | `Closing.ell`, `.theta`, `.Pi` (Setup); `TorusH2.map_eq` (TorusMaps) | match* | rescaling, F10 |
| 4.5 eq. (alpha) | `eq_alpha` (Homology) | match | |
| **5.1** region, neighborhood | `IsRegion`, `Closing.IsNbhd`, `SmallRegions` | match* | wording, F9 |
| 5.1 boundary not empty | `Closing.exists_nbhd` (Tori) | match* | |
| **Def. 5.1** | `Closing.Deep` | match* | |
| **Lemma 5.2** | `Closing.exists_deep`, `TorusH2.circle` | match*, one detail DIVERGES | F6, F7 |
| **Prop. 5.3**, statement | `prop_5_3`, `IsTorusNbhd` | match* | iso on `pi_1(T^2)` instead of `H_1(S)`, the same thing |
| Prop. 5.3, Step 1 | `Closing.T_small`, `small_meridian`, `eq_alpha` | match | |
| Prop. 5.3, Step 2 | `IsRegion.diff` (Regions), `TorusNormZero`, `hsum1` | match* | |
| Prop. 5.3, Step 3 | `torus_bounds` with `IntersectionPairing` | match* | that `W_i` is a region is proved in Lean and only asserted in the paper, F8 |
| Prop. 5.3, Step 4 | `hbound` in `exists_torus`, `HalfLivesHalfDies` | match* | |
| Prop. 5.3, Step 5 | `hdi`, `hd1`, `hdet1`, `LocalOrientationClass`, `HasMatrix.bijective` | match | |
| **6**, first paragraph | `exists_central` (Central), `hM0p`, `T_small`, `T_emb` | match* | |
| **Lemma 6.1** | `commute_of_torus` (Winding), `hLc` | match | |
| **Prop. 6.2**, main statement (lift of the inclusion) | constructed inside `exists_central` (`sg`, `hpsg`) | proved, not exported | F14 |
| Prop. 6.2, last statement | `prop_6_2` | match | |
| **Lemma 6.3** | `range_prod_circle_le`, `central_cover` | match* | internal step |
| **Lemma 6.4** | `hmoveX` | match | Lean uses connected open sets instead of cells, which is more general; F15 |
| **Lemma 6.5** | `hlocal` and the "neighbouring times" step | match* | internal step |
| **Lemma 6.6**, facts (i), (ii), (iii) | `hrefl`/`hsymm`/`htrans`, `hmove`, `hloc` in `hsame` | match* | |
| Lemma 6.6, claim about `J`, `E` | `Glued`, `glued_all`, `agree_of_same_level` (Chain) | match* | line by line the same argument |
| Lemma 6.6, shift of `t'` by an integer | `exists_track`, `hsame'` | match* | |
| Proof of 6.2: (6.1), section, `N_*` | `hunif`, `hcons`, `hsc`, `hKO`, `exists_nbhd` | match* | |
| Proof of 6.2: `Lambda_x`, `zeta_x` | `HasCentralLoop.move` | match | |

## Findings

### Fatal

None.

### Serious

**F1. Lemma 3.3, proof (new text): one number `delta` cannot do both jobs.**

> "By continuity of $F$ and compactness of $\Sigma$ there is $\delta>0$ such that for all $\tau$ with $|\tau-\tau_0|<\delta$ the set $F_\tau(\Sigma)$ misses $B(x_0,\delta)$ and $F_\tau(y_0)\in B(x_0,\delta)$."

This is false in general, because the last condition gets harder when `delta` shrinks. Counterexample: `U = R^3`, `F_tau(y) = y + 5 sqrt(tau) e_1`, `tau_0 = 0`, `y_0 = 0`, `eps = 1`. At `tau = 0` the
first condition forces `delta <= 1`. The second asks for `5 sqrt(tau) < delta` for all `0 <= tau < delta`, which fails at `tau = delta/4`. The arithmetic was compiled in Lean.
The lemma is true. Lean chooses first the radius (`eta/2`) and then the neighborhood of `tau_0` (`hA`, `c3` in `fam_open`).

Fix: two constants, and say that `tau` is in `[0,1]`. Replace from "By continuity of" to the end of the proof by

```latex
By continuity of $F$ and compactness of $\Sigma$ we can choose first $\delta>0$ and then $\delta_1>0$ such that for all $\tau\in[0,1]$ with $|\tau-\tau_0|<\delta_1$ the set $F_\tau(\Sigma)$ misses $B(x_0,\delta)$ and $F_\tau(y_0)\in B(x_0,\delta)$. For such $\tau$ the set $F_\tau(B(y_0,\eps))\cap B(x_0,\delta)$ is open, it is closed in $B(x_0,\delta)$, because it equals $F_\tau(\overline B(y_0,\eps))\cap B(x_0,\delta)$, and it is not empty. So $B(x_0,\delta)\subset F_\tau(B(y_0,\eps))$. Hence $(x,\tau)\in\mathcal D$ and $F_\tau^{-1}(x)\in B(y_0,\eps)$ whenever $|x-x_0|<\delta$, $\tau\in[0,1]$ and $|\tau-\tau_0|<\delta_1$. Since $\eps$ can be taken arbitrarily small, this proves both claims.
```

### Minor: the argument differs between paper and Lean

**F2. Lemma 2.1, proof, first paragraph (also used in Lemma 3.1).** Paper: "Let $t_0=\sup\{t:H_s(p)=p\text{ for all }s\le t\}$" (the first departure from `p`). Lean (`IsMotion.trim`): choose `t_1` with
`H_{t_1}(p) != p`; `t_0` is the *last* time in `[0,t_1]` with `H_{t_0}(p) = p`. Then `H'_t(p) != p` for *all* small `t > 0`, which is stronger. Not in `PAPER_CHANGES.md`. Fix:

```latex
Let $(U,H)$ be a motion of $p$. By \ref{M3} there is $t_1$ with $H_{t_1}(p)\neq p$. Let $t_0$ be the last time in $[0,t_1]$ with $H_{t_0}(p)=p$; so $t_0<t_1$. For $0\le t\le t_1-t_0$ the maps $H'_t=H_{t_0+t}\circ H_{t_0}^{-1}$ are defined on the neighborhood $H_{t_0}(U)$ of $p$. They satisfy \ref{M1} and \ref{M2}, and $H'_t(p)\neq p$ for $t>0$.
```

In Lemma 3.1 replace "whose track is nonconstant on every interval $[0,\eps]$" by "with $H_t(p)\neq p$ for all $t>0$".

**F3. 4.1, *Reparametrization*.** The paper's `varpi` is the identity outside `(v_1-eps_1, v_1+eps_1)`. Lean's is affine on all of `[v_0+delta', v_1-delta']` and `[v_1+delta', 1]`; there is no `eps_1`. Both have the
properties that are used. Fix (follows `reparam_exists`): replace the first two sentences by

```latex
Choose $0<\delta'\le\min(\delta,\frac L4,\frac14)$ with $\eta(v_0-\delta')>\frac12(v_0+v_1)$. Let $\varpi$ be the increasing homeomorphism of $(-1,1)$ that is the identity on $(-1,v_0+\delta']$, equals $u\mapsto\eta(u-L)$ on $[v_1-\delta',v_1+\delta']$, is affine on $[v_0+\delta',v_1-\delta']$, and is affine on $[v_1+\delta',1)$ with limit $1$ at $1$.
```

The rest of the paragraph stays true.

**F4. 4.1, *Monotonicity along $K$*.** The paper uses a distance `d` of compact sets and "injective, hence strictly monotone", then looks at the two end points. Lean uses that `k((-1,1))` is open in `K` and applies the
intermediate value theorem to each pair `v < v'`. (The same replacement of distances by openness was made in Lemma 3.1 as change 7, but not here.) Fix:

```latex
The set $\kappa((-1,1))$ is open in $K$ and contains all the points $G_\tau(a)=\kappa(u_\tau)$. By continuity of $G$ and compactness of $[0,1]$ there is $\delta>0$ with $[v_0-\delta,v_0+\delta]\subset(-1,1)$, $\kappa([v_0-\delta,v_0+\delta])\subset U_a$ and $G_\tau(\kappa(v))\in\kappa((-1,1))$ for $|v-v_0|\le\delta$ and all $\tau$. So $f_\tau=\kappa^{-1}G_\tau\kappa$ is defined on $[v_0-\delta,v_0+\delta]$. It is jointly continuous in $(v,\tau)$ and injective in $v$. For $v<v'$ in this interval the number $f_\tau(v')-f_\tau(v)$ depends continuously on $\tau$, never vanishes, and is positive for $\tau=0$. So every $f_\tau$ is increasing.
```

**F5. Lemma 4.4, proof, the degree.** Paper: "The degree does not depend on $y$. For $y=a$ the loop is $\tau\mapsto u_\tau$ modulo $L$". Lean computes for every `y`. Fix:

```latex
For $y\in V$ the function $\tau\mapsto\theta(G_\tau(y))$, $0\le\tau\le1$, lifts the loop $\tau\mapsto\hat\theta(\Tor(y,\tau))$, and $\theta(G_1(y))-\theta(G_0(y))=\theta(h(y))-\theta(y)=L$ by \ref{O3}. So the degree is $1$.
```

**F6. Lemma 5.2, nonempty boundary of the small neighborhood.** The paper relies on the remark in 5.1 (miss a point of `P(V)`). In `exists_deep` Lean argues differently: if the boundary of `N'` were empty, the connected set `int N` would
lie in `N'`, so `N` would be open, against `bd N` nonempty. Fix, either in Lean (call `exists_nbhd` with the open set `U ∩ (U₁ ∩ interior N)`; this needs (T7), so it would add a hypothesis to `lemma_5_2`), or, simpler, in the
paper, at the end of the proof of Lemma 5.2:

```latex
(The boundary of $N'$ is not empty: otherwise $N'$ would be open and closed and would contain the connected set $\inn N$, hence also $N=\cl(\inn N)$, although $N'\subset\inn N$ and $\partial N\neq\emptyset$.)
```

### Minor: mathematics and wording of the paper

**F7. Lemma 5.2, proof:** "Then $\varrho|_{N'}$ is homotopic in $N$ to the inclusion." The new conclusion concerns $H_2(\inn N)$, so the homotopy must be in $\inn N$, which is what the next sentence proves. Replace "in $N$" by "in $\inn N$".

**F8. Prop. 5.3, Step 3.** Three points.
(a) "Then $W_i\subset\inn N_1$ is a connected region with $\partial W_i=S_i$" has no reason; Lean needs about 60 lines. Add after it:

```latex
Indeed, the path components of $N_1\sm S_i$ are open in $N_1\sm S_i$, so $W_i$ is closed in $N_1$, hence compact, and $W_i\sm S_i$ is open in $X$, since it misses $\partial N_1$. The other side of $S_i$ is not in $W_i$, so $c$ (with the sign of $t$ changed if necessary) is a bicollar as required.
```

(b) "If a closed curve in $\inn N_1$": the curve obtained later lies in $N_1$ and may touch $\partial N_1$. Write "a closed curve in $N_1$".
(c) The letter $c$ is the loop of Step 1 and the bicollar of Step 3. Call the bicollar $b_i$ here (also in the text of (a)).

**F9. 5.1, definition of a region:** "A \emph{region} in a $3$-manifold is a compact subset $N$ whose boundary is a closed surface with a bicollar: there is an open embedding $c\from\partial N\times\R\to X$". $X$ is not introduced here, and
"boundary" means the topological frontier. Replace the beginning by "A \emph{region} in a $3$-manifold $X$ is a compact subset $N$ whose topological boundary $\partial N$ is a closed surface (possibly empty or not connected) with a bicollar:".

**F10. 4.5:** "The two classes are represented by maps to $\R/\Z$". The map $\hat\theta$ has values in $\R/L\Z$. Add "(for $\theta$ we divide $\hat\theta$ by $L$)". Lean rescales in the same way (`thetaHat`, docstring of `Closing`).

**F11. Lemma 4.6, proof, grammar:** "So $(x,\tau)$ lies in the open domain $\{(x,\tau):x\in G_\tau(U_a)\}$, and that $(x,\tau)\mapsto G_\tau^{-1}(x)$ is jointly continuous there by \cref{lem:inverse}." Replace "and that" by "and".

**F12. 6.1, after Lemma 6.4:** "if ... $\sigma_\tau,\sigma_{\tau'}$ agree near one point of $D\cap\Khat$, then they agree on $D\sm\Khat$". Lemma 6.4 needs a point of $D\sm\Khat$. Add "(every open set that meets $\Khat$ contains points outside $\Khat$ by (T7))".
Lean proves this (`hcell`).

**F13. Notation in the proof of Prop. 6.2:** "there is a ball $V'\subset V$" reuses the name $V'$ of Lemma 4.4, although $V$ was already shrunk to such a ball. This is the only place where the old meaning of $V'$ could confuse. Rename it $V_*$ (six
occurrences in this proof).

### Minor: Lean documentation and change log

**F14. Prop. 6.2.** The compared theorem exports only the last sentence of the proposition. The lift of the inclusion is constructed in the proof (`sg`, `hpsg`) but is not in the statement. Appendix A ("the last statement") and
`formalization.yaml` (8) say so. The row in `README.md` does not. Fix: write "Proposition 6.2, last sentence" there.

**F15. `Regions.lean`, `exists_cell`.** The docstring says "every point has a neighbourhood homeomorphic to a ball", but the theorem gives only a *connected* open neighbourhood. That is all the proof needs. Fix the docstring: "Every point has a
connected open neighbourhood inside a given open set (this replaces the open cells of Section 6)." In the paper one may add after Lemma 6.4: "The proof uses only that $D$ is open and connected."

**F16. `PAPER_CHANGES.md`, first paragraph:** "No statement of a theorem, proposition or corollary was weakened." In Prop. 5.3 "embedded PL torus" became "embedded bicollared torus". For a fixed triangulation PL implies bicollared and not conversely, so
literally this is weaker. Nothing later uses PL. Fix: add "except that Proposition 5.3 now says bicollared instead of PL, which is all that is used". If F2-F6 are applied, add them to this file.

## The changed texts that were checked and found correct

* **Lemma 2.1**, par. 2 and 3: `c_1' != c_2'` because `C_1`, `C_2` are disjoint; `p'` lies between them; `gamma_0` meets `C` only in its ends.
* **Lemma 2.2**: the four path connected sets and exactness at the middle term.
* **4.1** orientation, both directions.
* **Lemma 4.3**: the changes of charts are locally `id`, `h`, `h^{-1}`.
* **Lemma 4.4**, last claim: two different points of `G_tau(V')` with the same image under `P` would have distance at least `dist(cl O_a, h(cl O_a))`.
* **5.1**, nonempty boundary; **Def. 5.1**; **Prop. 5.3** Steps 1, 2, 4, 5, and Step 3 with F8.
* **Lemma 6.3**, by the lifting criterion; **Lemma 6.5**.
* **Lemma 6.6**: (i)-(iii); the set `{d in J ∩ A_s : E(d) ~_d s}` is open and closed in an interval and contains `u_T`; the extended `E` still satisfies the local compatibility at points of `A_s \ J`; the choice `T = t_1` covers both visits.
* **Proof of Prop. 6.2**: compactness of `(R/Z)^2`, openness and continuity of the section, conjugation by `beta`.

## Not checked

* While this review was being written, `Hypotheses.lean`, `ConseqDefs.lean`, `Solution.lean` and `BingProblem.lean` were changed by someone else, and `ArcLemma.lean` (Lemma 10.1) was added. I read the earlier versions.
  By script, comments stripped, all 35 definitions in the new `Hypotheses.lean` still have the same code as in `Challenge.lean` (09:50), so only comments changed there. The other changed files were not reviewed again. The axiom check used the `.olean` files that existed before the end of these changes and should be repeated after the next build.
* The outside theorems were not compared with their printed sources. I read their Lean statements only for consistency with the paper; review 02 treats them.
* Sections 1, 7-12 and the appendix were read only as far as they refer to Sections 2-6. In particular `Region`, `Loops`, `SolidTorus`, `Main`, `Sliding`, `Conseq` and the end of the proof of Theorem A were not reviewed.
* `Classical/ArcParam.lean` and `Classical/ArcMinimal.lean` were not read. I only know from the axiom check of `reduce_to_R3` that they compile without extra axioms.
* `Challenge.lean` was not compared with `Solution.lean`. No Comparator run, no rebuild, no LaTeX run. The PDF was only searched as text (no `??`); figures were not looked at.
* The proposed replacement texts were checked by hand only. They have not been typeset.

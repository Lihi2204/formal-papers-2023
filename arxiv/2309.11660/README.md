# Counting Rotational Sets for Laminations of the Unit Disk from First Principles (`arXiv:2309.11660v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counting Rotational Sets for Laminations of the Unit Disk from First Principles* (`arXiv:2309.11660v2`) by John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, and Matthew C. Williams.

## Formalization Notes

All main results of Mayer, Moorman, Quijano, and Williams, *Counting Rotational Sets for Laminations of the Unit Disk from First Principles* (`arXiv:2309.11660v2`, `main.tex`), hold as stated. Below we record two minor prose statement discrepancies in intermediate lemmas (Lemma 22 and Lemma 24 under the shared `[thm]` counter) inside the proof of Theorem 21 (`\label{count}`, Section 3.1), both of which are clarified later in the authors' own proof and lead to the exact Theorem 21 formula.

---

### 1. Section 3.1, Lemma 22 in the Proof of Theorem 21 (`main.tex`, lines 344–358) — Multiset vs. Subset Placements $P$

- **Source statement (`arXiv:2309.11660v2`, `main.tex`, lines 344–346 & 356)**:
  Lemma 22 inside the proof of Theorem 21 states that $|\mathcal{B}| = |P|$ when $P$ is defined as *"the set of all sets composed of $d - 2$ non-negative integers less than or equal to $qk$, such that each one contains at least one element from each non-zero congruence class modulo $k$."*
- **Context in the source proof**:
  Immediately following Lemma 22 (`main.tex`, line 360), the authors note that *"more than one [pre-image] can be placed [in a gap] for a valid rotational set"*, and in the completion step (`main.tex`, lines 439–440) they explicitly allow duplicate gap labels, counting $\binom{d + q - 2}{d - 2 - i}$ multiset completions for each $i$-element intra-group support $g \in \gamma_i$.
- **Formalization adjustment**:
  In `PlacementModel.lean` and `PreimagePlacement.lean`, `validPlacements d q k` models $P$ as multisets of size $d - 2$ (`Sym (Fin (q * k + 1)) (d - 2)`) meeting every nonzero congruence class modulo $k$, yielding the bijection `rotationalSetsEquivValidPlacements : rotationalSets d p q k ≃ validPlacements d q k` and `card_rotationalSets_eq_card_validPlacements`.
- **Counterexample to the literal subset reading (`Examples.lean`)**:
  For $(d, p, q, k) = (4, 1, 2, 2)$ (satisfying $d > 1$, $\gcd(p, q) = 1$, $q > 0$, and $1 \le k \le d - 1$), `card_rotationalSets_ne_subsetPlacements_example` proves on `UnitAddCircle` that
  `(rotationalSets 4 1 2 2).card = 9`, whereas the literal subset collection `subsetPlacements 4 2 2` of $2$-element subsets of $\{0, 1, 2, 3, 4\}$ containing an odd element has cardinality `7 ≠ 9` (missing the two duplicate intra-group placements $\{1, 1\}$ and $\{3, 3\}$).

---

### 2. Section 3.1, Lemma 24 in the Proof of Theorem 21 (`main.tex`, lines 410–435) — $|\gamma_i|$ vs. Fiber-Weighted Rotational-Set Count

- **Source statement (`arXiv:2309.11660v2`, `main.tex`, lines 410–415)**:
  Lemma 24 inside the proof of Theorem 21 states that *"the count of sets in $\mathcal{B}$ such that each $B \in \mathcal{B}$ has $i$ pre-images in its intra-group gaps is given by"*
  $$\sum_{j = 0}^{k - 1} (-1)^j \binom{k - 1}{j} \binom{q(k - 1 - j)}{i}.$$
- **Context in the source proof**:
  The proof of Lemma 24 (`main.tex`, lines 428–433) actually computes $|\gamma_i| = |T_i| - |W_i|$, the number of $i$-element subsets of intra-group gaps $\psi$ meeting every nonzero congruence class modulo $k$. In the immediately following paragraphs (`main.tex`, lines 437–450), the authors multiply $|\gamma_i|$ by the stars-and-bars completion factor $\binom{d + q - 2}{d - 2 - i}$ (allowing additional preimages in inter-group gaps $\lambda \setminus \psi$ or duplicating occupied intra-group gaps in $g \in \gamma_i$) before summing over $i$ to obtain Theorem 21.
- **Formalization adjustment**:
  In `CountingTheorem.lean`, `card_validIntraSubsets` proves the alternating-sum formula for `(validIntraSubsets q k i).card` ($|\gamma_i|$), `card_intraSupportFiber` proves that each $g \in \gamma_i$ extends to $\binom{d + q - 2}{d - 2 - i}$ valid placements, and `card_validPlacements_intraSupport_card_eq` combines the two factors to prove `card_rotationalSets`.
- **Counterexample to the un-multiplied prose statement (`CountingTheorem.lean`)**:
  For $(d, p, q, k, i) = (4, 1, 2, 2, 1)$ (satisfying $d > 1$, $\gcd(p, q) = 1$, $q > 0$, $1 \le k \le d - 1$, and $k - 1 \le i \le \min(q(k - 1), d - 2)$):
  - `validIntraSubsets_counterexample_card` proves that the alternating sum and `(validIntraSubsets 2 2 1).card` both equal `2`;
  - `card_rotationalSets_intraSupport_eq_one_example` proves that the number of rotational sets in `rotationalSets 4 1 2 2` occupying $i = 1$ intra-group gap is `8 ≠ 2` (namely $\binom{4 + 2 - 2}{4 - 2 - 1} \cdot 2 = 4 \cdot 2 = 8$);
  - `card_rotationalSets_sum_intraPreimages_eq_one_example` proves that the number of rotational sets in `rotationalSets 4 1 2 2` with total non-principal intra-group preimage multiplicity $i = 1$ is `6 ≠ 2`.

## Source & Attribution

- **Title**: *Counting Rotational Sets for Laminations of the Unit Disk from First Principles*
- **Author(s)**: John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, Matthew C. Williams
- **Copyright**: Copyright © 2023 John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, Matthew C. Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11660 (`arXiv:2309.11660v2`, `arXiv:2309.11660v2`); arXiv math.DS (2023-09-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, intermediate lemmas, main theorems, and concrete Section 3.3 examples in `main.tex` (`arXiv:2309.11660v2`) are formalized in `namespace Papers.arxiv_2309_11660` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

Note that the prose discussions of complex polynomial Julia sets, external rays, and the Mandelbrot set in Section 1.1 and at the end of Section 3.3 (Figure 1 and the third row of Figure 5) are motivational background rather than theorem statements in `arXiv:2309.11660v2`, and Section 3.4 poses open research questions for future work. All mathematical definitions, propositions, lemmas, counting theorems, maximal-set enumeration results, and rotational polygon / pullback lamination examples in Sections 1.2–3.3 are formalized.

## Shared Mathematical Foundations

Circle dynamics and lamination carriers come from `Mathlib` and `PaperLib`:

- `UnitAddCircle` (`Mathlib.Topology.Instances.AddCircle.Real`), forward orbits `Dynamics.forwardOrbit` (`PaperLib.Dynamics.Topological.Embedding`), and the expanding angle $d$-tupling map `Dynamics.circleMulMap` (`PaperLib.Dynamics.Circle.ExpandingMap`).
- Base-$d$ circle coordinates `UnitAddCircle.coord`, distinguished intervals `Dynamics.baseArc`, symbolic itineraries `Dynamics.baseItinerary`, finite periodic orbits `Dynamics.IsPeriodicOrbit`, rotational orbits `Dynamics.IsRotationalOrbit`, multi-orbit rotational sets `Dynamics.IsRotationalSet`, groups `Dynamics.rotationalGroup`, orbit slices `Dynamics.rotationalOrbitSlice`, fundamental-domain and circular complementary gaps (`Dynamics.gapArc`, `Dynamics.complementaryGapArc`), principal zero-preimages (`Dynamics.IsPrincipalPreimageZero`), Goldberg's bound $k \le d - 1$ (`Dynamics.IsRotationalSet.orbits_le_pred_degree`), and geodesic convex-hull circle laminations `Order.Circular.IsCircleLamination` (`PaperLib.Dynamics.Circle.RotationalSet.{Itinerary,Orbit,Basic}` and `PaperLib.Dynamics.Circle.Lamination.Geodesic`).

## Paper Modules (`Papers/arxiv_2309_11660/`)

- **`Setup.lean`** (Sections 1.2–1.4 & 2): integer angle multiplication `angleMulInt`, itineraries of zero-preimages $j / d$ (`baseItinerary_div_nat_coe`), bijectivity and strict monotonicity of `circleMulMap d` on each base interval $I_j$ (`bijOn_circleMulMap_baseArc`), spatial vs. temporal orderings (`temporalPoint`), periodic points `periodicPts`, the finite collection `rotationalSets d p q k`, group-boundary characterizations of the principal zero-preimage gap (`principalGap_leftEndpoint_rotationalGroup`, `principalGap_rightEndpoint_rotationalGroup`, `isPrincipalPreimageZero_iff_between_rotationalGroups`), and the digit–gap bridge `baseDigit_spatialPoint_eq_card_filter_gapIndexOf`.
- **`PlacementModel.lean`** (Section 3.1, Lemma 22): multiset preimage placements `validPlacements d q k : Finset (Sym (Fin (q * k + 1)) (d - 2))`, cumulative gap digits `cumDigit`, periodic-point reconstruction `placementPoint` / `placementToRotationalSet`, and proof that every valid placement reconstructs a genuine rotational set (`placementToRotationalSet_mem_rotationalSets`).
- **`PreimagePlacement.lean`** (Section 2, Definition 19 & Section 3.1, Lemmas 22–23): inverse non-principal zero-preimage extraction `rotationalSetToPlacement`, explicit bijection `rotationalSetsEquivValidPlacements : rotationalSets d p q k ≃ validPlacements d q k`, and sharp lower/upper bounds $k - 1 \le i \le \min(q(k - 1), d - 2)$ on the number of occupied intra-group gaps (`card_intraSupport_bounds`, `exists_validPlacement_card_intraSupport`).
- **`CountingTheorem.lean`** (Section 2, Definitions 19–20 & Section 3.1, Lemma 24 & Theorem 21 `\label{count}`): geometric characterizations of intra-group and inter-group gaps relative to `Dynamics.rotationalGroup` (`mem_intraGaps_iff_endpoints_same_rotationalGroup`, `mem_interGaps_iff_endpoints_consecutive_rotationalGroups`), inclusion-exclusion enumeration of valid intra-group gap subsets $\gamma_i$ (`card_validIntraSubsets`), stars-and-bars fiber bijection `intraSupportFiberEquivSym` of size $\binom{d + q - 2}{d - 2 - i}$ (`card_intraSupportFiber`), and the closed-form formula `card_rotationalSets`:
  $$|\mathcal{B}| = \sum_{i = k - 1}^{\min(q(k - 1),\, d - 2)} \binom{d + q - 2}{d - 2 - i} \sum_{j = 0}^{k - 1} (-1)^j \binom{k - 1}{j} \binom{q(k - 1 - j)}{i}.$$
- **`MaximalSets.lean`** (Section 3.2, Theorem 25): complete finite and placement-level algorithmic enumeration of all rotational sets containing a prescribed rotational orbit $\mathcal{O}$ (`containingRotationalSets`, `mem_containingRotationalSets_iff`, `orbitPlacements`, `orbitPlacementsEquiv`), proof that every rotational set with $k < d - 1$ orbits strictly extends to $k + 1$ orbits so maximal rotational sets containing $\mathcal{O}$ are precisely those with $k = d - 1$ orbits (`exists_rotationalSet_ssupset_of_lt`, `isMaximalRotationalSetContaining_iff_mem_rotationalSets`), and explicit closed-form multinomial and factorial formulas in terms of $d$, $p / q$, and the base-$d$ digits of $\mathcal{O}$ (`card_maximalRotationalSetsContaining_eq_multinomial`, `card_maximalRotationalSetsContaining_eq_factorial_div`).
- **`Examples.lean`** (Section 3.3, Figure 5 `\label{rabbits}` & concrete evaluations): the cubic rotation-number-$1/3$ orbits `orbit012` ($[\_012, \_120, \_201]$), `orbit002` ($[\_002, \_020, \_200]$), and `orbit112` ($[\_112, \_121, \_211]$), exhaustive proof that `maximalRotationalSetsContaining 3 1 3 orbit012 = {orbit012 ∪ orbit002, orbit012 ∪ orbit112}` while `orbit012 ∪ orbit002 ∪ orbit112` cannot form a rotational set under $\sigma_3$, geodesic polygon and 1-step pullback circle laminations, concrete Theorem 21 counts, and the subset-vs.-multiset placement counterexample `card_rotationalSets_ne_subsetPlacements_example`.

See `## Formalization Notes` for formalization notes on two minor prose statement discrepancies in Lemma 22 and Lemma 24 of Section 3.1.

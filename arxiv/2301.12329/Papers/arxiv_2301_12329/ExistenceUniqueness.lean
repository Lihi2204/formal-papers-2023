module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Existence and uniqueness of maximal elements for preference relations: Variational
   approach", arXiv:2301.12329 (v1), https://arxiv.org/abs/2301.12329v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12329/README.md.
-/

public import Papers.arxiv_2301_12329.NormalCones
public import PaperLib.Topology.FixedPoint.Kakutani

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Existence and Uniqueness of Maximal Elements via Variational Inequalities

This module formalizes Sections 3.2 and 3.3 (`main.tex` lines 493–627) of Orestes Bueno,
John Cotrina, and Yboon García, *"Existence and uniqueness of maximal elements for preference
relations: Variational approach"* (`arXiv:2301.12329v1`). It introduces the unit-sphere preference
normal hull correspondence $T(x) = \mathrm{conv}(N(x) \cap S[0,1])$, proves its closed-graph,
upper hemicontinuity, and non-emptiness properties, analyzes the Milasi–Scopelliti correspondence
counterexample on $[0, 1] \times \{0\} \subseteq \mathbb{R}^2$, connects Stampacchia variational
inequality solutions $\mathrm{SVIP}(T, X)$ to maximal elements $\mathscr{ME}_\succeq(X)$,
establishes existence of maximal elements on nonempty compact convex subsets via Kakutani's
fixed-point theorem, and develops Minty variational inequality uniqueness characterizations together
with counterexamples for missing transitivity or completeness.

## Main declarations

- `unitNormalHull`: the correspondence $T(x) = \mathrm{conv}(N(x) \cap S[0, 1])$, its
  convexity, unit-ball bound, global-maximum value, and explicit evaluation on `example32Rel`.
- `IsUpperSemicontinuousRel.isClosedRelGraph_unitNormalHull`,
  `IsUpperSemicontinuousRel.upperHemicontinuous_unitNormalHull`,
  `IsLowerSemicontinuousRel.unitNormalHull_nonempty_of_isStrictConvex`: Proposition 3.9 on closed
  graph, upper hemicontinuity, and non-emptiness of $T$.
- `milasiRestrictedNormalCone`, `milasiBallHullMap`, `milasiCompactSet`: the Milasi–Scopelliti
  correspondence $G$, its coincidence with $T$ when $X = E$ is nontrivial, and the counterexample
  on $K = [0, 1] \times \{0\} \subseteq \mathbb{R}^2$ where $\mathrm{SVIP}(G, K) = K$ while
  $\mathscr{ME}_\succeq(K) = \{(1, 0)\}$.
- `IsLowerSemicontinuousRel.svipSolSet_unitNormalHull_subset_prefMaximalSet`: Proposition 3.11
  showing $\mathrm{SVIP}(T, X) \subseteq \mathscr{ME}_\succeq(X)$ under lower semicontinuity.
- `exists_mem_svipSolSet_of_hasClosedGraphOn`,
  `exists_mem_prefMaximalSet_of_isContinuousRel_of_isStrictConvex`,
  `exists_mem_prefMaximalSet_euclideanSpace`: Stampacchia variational inequality existence via
  Kakutani's fixed-point theorem and Theorem 3.12 guaranteeing maximal elements on nonempty
  compact convex subsets for continuous $\text{convex}^s$ binary relations.
- `example313Rel`: Remark 3.13 example $x \succeq y \iff x = y = 0$ with empty strict upper
  contours and $T(x) = [-1, 1]$.
- `IsPreferenceRel.inner_le_zero_of_mem_prefMaximalSet`,
  `prefMaximalSet_eq_mvipSolSet_eq_singleton`,
  `IsPreferenceRel.prefMaximalSet_eq_singleton_iff_eq_mvipSolSet`: Lemma 3.14, Proposition 3.16,
  and Theorem 3.17 characterizing singleton maximal sets via $\mathrm{MVIP}(N, E)$, accompanied by
  Example 3.15, a complete non-transitive counterexample, and Remark 3.18.

## Source correspondence

Formalizes Sections 3.2 and 3.3 (`main.tex` lines 493–627, `arXiv:2301.12329v1`):
- Correspondence $T(x)$ (, lines 497–501): `unitNormalHull`,
  `convex_unitNormalHull`, `unitNormalHull_subset_closedBall`,
  `unitNormalHull_of_mem_prefMaximalSet_univ`, `unitNormalHull_example32Rel`.
- Proposition 3.9 (, lines 504–517):
  - Item 1: `IsUpperSemicontinuousRel.isClosedRelGraph_unitNormalHull`,
    `IsUpperSemicontinuousRel.upperHemicontinuous_unitNormalHull`,
    `isClosedRelGraph_unitNormalHull_euclideanSpace`,
    `upperHemicontinuous_unitNormalHull_euclideanSpace`.
  - Item 2: `IsLowerSemicontinuousRel.unitNormalHull_nonempty_of_isStrictConvex`,
    `unitNormalHull_nonempty_euclideanSpace`.
- Remark 3.10 (, lines 519–542): `milasiRestrictedNormalCone`,
  `milasiBallHullMap`, `milasiBallHullMap_univ`, `milasiBallHullMap_milasiRel`,
  `milasiCompactSet`, `svipSolSet_milasiBallHullMap_milasiCompactSet`,
  `prefMaximalSet_milasiCompactSet_milasiRel`,
  `zero_mem_svipSolSet_milasiBallHullMap_sdiff_prefMaximalSet`.
- Proposition 3.11 (, lines 545–555):
  `IsLowerSemicontinuousRel.svipSolSet_unitNormalHull_subset_prefMaximalSet`,
  `svipSolSet_unitNormalHull_subset_prefMaximalSet_euclideanSpace`.
- Theorem 3.12 (, lines 558–563):
  `exists_mem_svipSolSet_of_hasClosedGraphOn`,
  `exists_mem_prefMaximalSet_of_isContinuousRel_of_isStrictConvex`,
  `exists_mem_prefMaximalSet_euclideanSpace`.
- Remark 3.13 (, lines 566–572): `example313Rel`,
  `isContinuousRel_example313Rel`, `isStrictConvexPreferenceRel_example313Rel`,
  `strictUpperContourSet_example313Rel`, `unitNormalHull_example313Rel`,
  `exists_mem_prefMaximalSet_example313Rel`.
- Lemma 3.14 (, lines 581–591):
  `IsPreferenceRel.inner_le_zero_of_mem_prefMaximalSet`,
  `inner_le_zero_of_mem_prefMaximalSet_euclideanSpace`.
- Example 3.15 (, lines 594–602): `example315LiteralRel`, `example315Rel`,
  `not_complete_example315Rel`, `strictUpperContourSet_example315Rel`,
  `prefMaximalSet_univ_example315Rel`, `prefNormalCone_example315Rel`,
  `not_lemma314_example315Rel`, `mvipSolSet_prefNormalCone_example315Rel`.
- Proposition 3.16 (, lines 604–609):
  `prefMaximalSet_eq_mvipSolSet_eq_singleton`,
  `prefMaximalSet_eq_mvipSolSet_eq_singleton_euclideanSpace`.
- Theorem 3.17 (, lines 614–619):
  `IsPreferenceRel.prefMaximalSet_eq_singleton_iff_eq_mvipSolSet`,
  `prefMaximalSet_eq_singleton_iff_eq_mvipSolSet_euclideanSpace`.
- Remark 3.18 (lines 621–627):
  - Item 1: `mvipSolSet_eq_empty_of_prefMaximalSet_nontrivial`,
    `prefMaximalSet_eq_empty_of_mvipSolSet_nontrivial`.
  - Item 2: `not_complete_and_prefMaximalSet_ne_mvipSolSet_example315Rel`.
  - Item 3: `exists_mem_prefMaximaSet_of_hasFIPOn_of_isBounded`,
    `exists_mem_prefMaximalSet_of_hasFIPOn_of_isBounded`.

## Formalization Notes

- **Lemma 3.14 and Theorem 3.17 (`main.tex` lines 581–591, 614–619)**: The source states Lemma 3.14
  and Theorem 3.17 assuming only completeness of $\succeq$. However, if $\hat{x} \in
  \mathscr{ME}_\succeq(X)$ and $y \in X \setminus \mathscr{ME}_\succeq(X)$, completeness alone
  only yields $\hat{x} \succeq y$ and does not rule out indifference $\hat{x} \sim y$ (so
  $\hat{x}$ need not belong to $U^s(y)$). Both results hold under rationality (`IsPreferenceRel R`,
  i.e., completeness plus transitivity), while `completeNonTransCounterexampleRel` constructs an
  explicit complete, non-transitive relation on $\mathbb{R}$ and $\mathbb{R}^1$ with unique
  maximal element $0$ where Lemma 3.14 and Theorem 3.17 fail.
- **Example 3.15 (`main.tex` line 597)**: The displayed definition
  $x \succeq y \iff (x, y) = (0, 0) \vee (x \ge y \wedge x \ne 0)$ omits $y \ne 0$ in the second
  disjunct; under the literal formula (`example315LiteralRel`), $1 \succ 0$ so
  $U^s(0) = (0, \infty)$ and $\mathscr{ME}_\succeq(\mathbb{R}) = \emptyset$. Adjoining $y \ne 0$
  (`example315Rel`) recovers every property stated in lines 601–602.
-/

@[expose] public section

namespace Papers.arxiv_2301_12329

open Order

open Set Filter Topology
open scoped InnerProductSpace

/-! ### Unit-sphere preference normal hull $T(x) = \mathrm{conv}(N(x) \cap S[0,1])$ -/

section UnitNormalHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit-sphere preference normal hull correspondence
$T(x) := \mathrm{conv}(N(x) \cap S[0, 1])$ associated with a binary relation $R$ on a real
inner product space $E$. -/
def unitNormalHull (R : E → E → Prop) (x : E) : Set E :=
  convexHull ℝ (prefNormalCone R x ∩ Metric.sphere 0 1)

/-- Definitional equality expanding `unitNormalHull`. -/
lemma unitNormalHull_def (R : E → E → Prop) (x : E) :
    unitNormalHull R x = convexHull ℝ (prefNormalCone R x ∩ Metric.sphere 0 1) := rfl

@[simp, grind =]
lemma mem_unitNormalHull_iff {R : E → E → Prop} {x v : E} :
    v ∈ unitNormalHull R x ↔ v ∈ convexHull ℝ (prefNormalCone R x ∩ Metric.sphere 0 1) :=
  Iff.rfl

/-- For every $x \in E$, $T(x)$ is convex over $\mathbb{R}$. -/
theorem convex_unitNormalHull (R : E → E → Prop) (x : E) : Convex ℝ (unitNormalHull R x) :=
  convex_convexHull ℝ _

/-- Every value $T(x)$ is contained in the closed unit ball $\overline{B}(0, 1)$. -/
theorem unitNormalHull_subset_closedBall (R : E → E → Prop) (x : E) :
    unitNormalHull R x ⊆ Metric.closedBall 0 1 :=
  convexHull_min
    (inter_subset_right.trans Metric.sphere_subset_closedBall)
    (convex_closedBall (0 : E) 1)

/-- The union $\bigcup_{x \in E} T(x)$ is bounded in $E$. -/
theorem isBounded_iUnion_unitNormalHull (R : E → E → Prop) :
    Bornology.IsBounded (⋃ x : E, unitNormalHull R x) :=
  (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
    (iUnion_subset fun x ↦ unitNormalHull_subset_closedBall R x)

/-- In a nontrivial real inner product space $E$, the convex hull of the unit sphere $S[0, 1]$ is
the closed unit ball $\overline{B}(0, 1)$. -/
theorem convexHull_sphere_zero_one_eq_closedBall [Nontrivial E] :
    convexHull ℝ (Metric.sphere (0 : E) 1) = Metric.closedBall (0 : E) 1 := by
  refine Subset.antisymm
    (convexHull_min Metric.sphere_subset_closedBall (convex_closedBall (0 : E) 1))
    fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  rcases eq_or_ne v 0 with rfl | hv0
  · obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hnorm : 0 < ‖e‖ := norm_pos_iff.mpr he
    let u : E := ‖e‖⁻¹ • e
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hnu : -u ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hzero : (0 : E) = ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u)) := by
      rw [smul_neg, ← sub_eq_add_neg, sub_self]
    have hmem : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u)) ∈
        convexHull ℝ (Metric.sphere (0 : E) 1) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hnu)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [← hzero] at hmem
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : E := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hnu : -u ∈ Metric.sphere (0 : E) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    let a : ℝ := (1 + ‖v‖) / 2
    let b : ℝ := (1 - ‖v‖) / 2
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hv_comb : a • u + b • (-u) = v := by
      calc
        a • u + b • (-u) = (a - b) • u := by rw [smul_neg, ← sub_eq_add_neg, sub_smul]
        _ = ‖v‖ • (‖v‖⁻¹ • v) := by
          have hab' : a - b = ‖v‖ := by dsimp [a, b]; ring
          rw [hab']
        _ = v := smul_inv_smul₀ hnorm.ne' v
    rw [← hv_comb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hnu) ha hb hab

/-- Whenever $U_R^s(x) = \emptyset$, $T(x) = \mathrm{conv}(S[0, 1])$. -/
theorem unitNormalHull_of_strictUpperContourSet_eq_empty {R : E → E → Prop} {x : E}
    (h : strictUpperContourSet R x = ∅) :
    unitNormalHull R x = convexHull ℝ (Metric.sphere (0 : E) 1) := by
  rw [unitNormalHull_def, prefNormalCone_of_strictUpperContourSet_eq_empty h, univ_inter]

/-- At any global maximal element $x \in \mathscr{ME}_\succeq(E)$,
$T(x) = \mathrm{conv}(S[0, 1])$. -/
theorem unitNormalHull_of_mem_prefMaximalSet_univ {R : E → E → Prop} {x : E}
    (hx : x ∈ prefMaximalSet univ R) :
    unitNormalHull R x = convexHull ℝ (Metric.sphere (0 : E) 1) :=
  unitNormalHull_of_strictUpperContourSet_eq_empty (prefMaximalSet_univ_iff.mp hx)

/-- For `example32Rel` on $\mathbb{R}$, $T(x) = [-1, 1]$ when $x \ne 1$ and $T(1) = \emptyset$. -/
theorem unitNormalHull_example32Rel (x : ℝ) :
    unitNormalHull example32Rel x = if x = 1 then ∅ else Icc (-1) 1 := by
  rw [unitNormalHull_def, prefNormalCone_example32Rel]
  split_ifs with hx
  · have hinter : ({0} : Set ℝ) ∩ Metric.sphere (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      norm_num
    rw [hinter, convexHull_empty]
  · rw [univ_inter, convexHull_sphere_zero_one_eq_closedBall, Real.closedBall_eq_Icc]
    norm_num

end UnitNormalHull

/-! ### Closed graph, upper hemicontinuity, and non-emptiness of $T$ (Proposition 3.9) -/

section Proposition39

private lemma exists_fin_finrank_succ_convexHull
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {y : E} (hy : y ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (z : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = y := by
  classical
  obtain ⟨ι, hfin, z₀, w₀, hz₀_range, hind, hw₀_pos, hw₀_sum, hz₀_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have hi₀ : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp at hw₀_sum
  let i₀ : ι := Classical.arbitrary ι
  let k : ℕ := Fintype.card ι
  have hk_le : k ≤ Module.finrank ℝ E + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let d : ℕ := Module.finrank ℝ E
  let w : Fin (d + 1) → ℝ := fun j ↦
    if hj : j.1 < k then w₀ (e.symm ⟨j.1, hj⟩) else 0
  let z : Fin (d + 1) → E := fun j ↦
    if hj : j.1 < k then z₀ (e.symm ⟨j.1, hj⟩) else z₀ i₀
  have hsum_w : ∑ j : Fin (d + 1), w j = ∑ m : Fin k, w₀ (e.symm m) := by
    have hsplit := Finset.sum_subset (f := w)
      (Finset.subset_univ (Finset.univ.image (Fin.castLE hk_le))) ?_
    · rw [← hsplit, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hk_le hab)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [w]
    · intro j _ hj_not
      have hj_ge : ¬ j.1 < k := by
        intro hj_lt
        apply hj_not
        rw [Finset.mem_image]
        exact ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [w, hj_ge]
  have hsum_z : ∑ j : Fin (d + 1), w j • z j = ∑ m : Fin k, w₀ (e.symm m) • z₀ (e.symm m) := by
    have hsplit := Finset.sum_subset (f := fun j ↦ w j • z j)
      (Finset.subset_univ (Finset.univ.image (Fin.castLE hk_le))) ?_
    · rw [← hsplit, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hk_le hab)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [w, z]
    · intro j _ hj_not
      have hj_ge : ¬ j.1 < k := by
        intro hj_lt
        apply hj_not
        rw [Finset.mem_image]
        exact ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [w, hj_ge]
  refine ⟨w, z, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp [w]
    split_ifs with hj
    · exact (hw₀_pos _).le
    · exact le_rfl
  · rw [hsum_w, Equiv.sum_comp e.symm, hw₀_sum]
  · intro j
    dsimp [z]
    split_ifs with hj
    · exact hz₀_range (mem_range_self _)
    · exact hz₀_range (mem_range_self _)
  · rw [hsum_z, Equiv.sum_comp e.symm (fun i ↦ w₀ i • z₀ i), hz₀_sum]

private theorem tendsto_finset_sum_univ {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {ι : Type*} (s : Finset ι) {f : ι → α → M} {g : ι → M}
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Proposition 3.9 (1): If $R$ is upper semicontinuous on a finite-dimensional real inner product
space $E$, then $T(x) = \mathrm{conv}(N(x) \cap S[0, 1])$ has closed graph in $E \times E$. -/
theorem IsUpperSemicontinuousRel.isClosedRelGraph_unitNormalHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E → Prop} (hR : IsUpperSemicontinuousRel R) :
    IsClosedRelGraph (unitNormalHull R) := by
  let R₀ : E → Set E := fun x ↦ prefNormalCone R x ∩ Metric.sphere 0 1
  have hR₀_closed : IsClosed {p : E × E | p.2 ∈ R₀ p.1} := by
    have heq : {p : E × E | p.2 ∈ R₀ p.1} =
        {p : E × E | p.2 ∈ prefNormalCone R p.1} ∩ (Prod.snd ⁻¹' Metric.sphere 0 1) := by
      ext p
      simp [R₀]
    rw [heq]
    exact (isClosedRelGraph_iff.mp hR.isClosedRelGraph_prefNormalCone).inter
      (Metric.isClosed_sphere.preimage continuous_snd)
  rw [isClosedRelGraph_iff, ← isSeqClosed_iff_isClosed]
  intro pseq p hp_mem htp
  let d : ℕ := Module.finrank ℝ E
  have hrep : ∀ n : ℕ, ∃ (w : Fin (d + 1) → ℝ) (z : Fin (d + 1) → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ R₀ (pseq n).1) ∧
        ∑ i, w i • z i = (pseq n).2 :=
    fun n ↦ exists_fin_finrank_succ_convexHull (hp_mem n)
  choose w z hw_nonneg hw_sum hz_mem hz_sum using hrep
  let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → E)) :=
    Metric.closedBall (0 : Fin (d + 1) → ℝ) 1 ×ˢ Metric.closedBall (0 : Fin (d + 1) → E) 1
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Fin (d + 1) → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin (d + 1) → E) 1)
  have hseq_K : ∀ n : ℕ, (w n, z n) ∈ K := by
    intro n
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (hw_nonneg n i), ← hw_sum n]
      exact Finset.single_le_sum (fun j _ ↦ hw_nonneg n j) (Finset.mem_univ i)
    · rw [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hi_sphere : z n i ∈ Metric.sphere (0 : E) 1 := (hz_mem n i).2
      rw [Metric.mem_sphere, dist_zero_right] at hi_sphere
      exact hi_sphere.le
  obtain ⟨⟨wStar, zStar⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hseq_K
  have hw_lim : Tendsto (fun n ↦ w (φ n)) atTop (𝓝 wStar) :=
    (continuous_fst.tendsto (wStar, zStar)).comp hφ_lim
  have hz_lim : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 zStar) :=
    (continuous_snd.tendsto (wStar, zStar)).comp hφ_lim
  have hwStar_nonneg : ∀ i, 0 ≤ wStar i := fun i ↦
    ge_of_tendsto' ((continuous_apply i).tendsto wStar |>.comp hw_lim) fun n ↦ hw_nonneg (φ n) i
  have hwStar_sum : ∑ i, wStar i = 1 :=
    tendsto_nhds_unique
      (tendsto_finset_sum_univ Finset.univ fun i _ ↦
        (continuous_apply i).tendsto wStar |>.comp hw_lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hw_sum (φ n)).symm))
  have hzStar_mem : ∀ i, zStar i ∈ R₀ p.1 := by
    intro i
    have htx : Tendsto (fun n ↦ (pseq (φ n)).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp (htp.comp hφ_mono.tendsto_atTop)
    have hzi : Tendsto (fun n ↦ z (φ n) i) atTop (𝓝 (zStar i)) :=
      (continuous_apply i).tendsto zStar |>.comp hz_lim
    exact hR₀_closed.isSeqClosed (fun n ↦ hz_mem (φ n) i) (htx.prodMk_nhds hzi)
  have hcomb_lim : Tendsto (fun n ↦ ∑ i, w (φ n) i • z (φ n) i) atTop
      (𝓝 (∑ i, wStar i • zStar i)) :=
    tendsto_finset_sum_univ Finset.univ fun i _ ↦
      ((continuous_apply i).tendsto wStar |>.comp hw_lim).smul
        ((continuous_apply i).tendsto zStar |>.comp hz_lim)
  have hy_lim : Tendsto (fun n ↦ ∑ i, w (φ n) i • z (φ n) i) atTop (𝓝 p.2) :=
    ((continuous_snd.tendsto p).comp (htp.comp hφ_mono.tendsto_atTop)).congr'
      (Eventually.of_forall fun n ↦ (hz_sum (φ n)).symm)
  have hy_eq : p.2 = ∑ i, wStar i • zStar i := tendsto_nhds_unique hy_lim hcomb_lim
  rw [mem_ofPred_eq, mem_unitNormalHull_iff, hy_eq, mem_convexHull_iff_exists_fintype]
  exact ⟨Fin (d + 1), inferInstance, wStar, zStar, hwStar_nonneg, hwStar_sum, hzStar_mem, rfl⟩

/-- Specialization of `IsUpperSemicontinuousRel.isClosedRelGraph_unitNormalHull` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem isClosedRelGraph_unitNormalHull_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsUpperSemicontinuousRel R) :
    IsClosedRelGraph (unitNormalHull R) :=
  hR.isClosedRelGraph_unitNormalHull

/-- Proposition 3.9 (1): If $R$ is upper semicontinuous on a finite-dimensional real inner product
space $E$, then $T(x) = \mathrm{conv}(N(x) \cap S[0, 1])$ is upper hemicontinuous. -/
theorem IsUpperSemicontinuousRel.upperHemicontinuous_unitNormalHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E → Prop} (hR : IsUpperSemicontinuousRel R) :
    UpperHemicontinuous (unitNormalHull R) :=
  hR.isClosedRelGraph_unitNormalHull.upperHemicontinuous_of_isBounded_iUnion
    (isBounded_iUnion_unitNormalHull R)

/-- Specialization of `IsUpperSemicontinuousRel.upperHemicontinuous_unitNormalHull` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem upperHemicontinuous_unitNormalHull_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsUpperSemicontinuousRel R) :
    UpperHemicontinuous (unitNormalHull R) :=
  hR.upperHemicontinuous_unitNormalHull

/-- When $R$ is upper semicontinuous on a finite-dimensional real inner product space $E$, every
value $T(x)$ is compact. -/
theorem IsUpperSemicontinuousRel.isCompact_unitNormalHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E → Prop} (hR : IsUpperSemicontinuousRel R) (x : E) :
    IsCompact (unitNormalHull R x) := by
  have hcl : IsClosed (unitNormalHull R x) := by
    have heq : unitNormalHull R x =
        (fun y : E ↦ (x, y)) ⁻¹' {p : E × E | p.2 ∈ unitNormalHull R p.1} := rfl
    rw [heq]
    exact (isClosedRelGraph_iff.mp hR.isClosedRelGraph_unitNormalHull).preimage
      (continuous_const.prodMk continuous_id')
  exact (isCompact_closedBall (0 : E) 1).of_isClosed_subset hcl
    (unitNormalHull_subset_closedBall R x)

/-- Proposition 3.9 (2): In a nontrivial finite-dimensional real inner product space $E$, if $R$ is
lower semicontinuous and strictly-contour convex ($\text{convex}^s$), then $T(x)$ is non-empty for
every $x \in E$. -/
theorem IsLowerSemicontinuousRel.unitNormalHull_nonempty_of_isStrictConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {R : E → E → Prop}
    (hlsc : IsLowerSemicontinuousRel R) (hconv : IsStrictConvexPreferenceRel R) (x : E) :
    (unitNormalHull R x).Nonempty := by
  obtain ⟨xStar, hxStar, hx0⟩ :=
    hlsc.strictPrefNormalCone_diff_zero_nonempty_of_isStrictConvex hconv x
  have hxN : xStar ∈ prefNormalCone R x := strictPrefNormalCone_subset_prefNormalCone R x hxStar
  have hnorm : 0 < ‖xStar‖ := norm_pos_iff.mpr hx0
  let u : E := ‖xStar‖⁻¹ • xStar
  have huN : u ∈ prefNormalCone R x := smul_mem_prefNormalCone (inv_nonneg.mpr hnorm.le) hxN
  have huS : u ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  exact ⟨u, subset_convexHull ℝ _ ⟨huN, huS⟩⟩

/-- Specialization of `IsLowerSemicontinuousRel.unitNormalHull_nonempty_of_isStrictConvex` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) for $n \ge 1$. -/
theorem unitNormalHull_nonempty_euclideanSpace
    {n : ℕ} [NeZero n] {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hlsc : IsLowerSemicontinuousRel R) (hconv : IsStrictConvexPreferenceRel R)
    (x : EuclideanSpace ℝ (Fin n)) :
    (unitNormalHull R x).Nonempty :=
  hlsc.unitNormalHull_nonempty_of_isStrictConvex hconv x

end Proposition39

/-! ### Milasi–Scopelliti correspondence counterexample (Remark 3.10) -/

section Remark310

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Milasi–Scopelliti normal cone map $M_2 : E \to \mathrm{Set}\, E$ defined on $X \subseteq E$
by $M_2(x) := \mathscr{N}_{U_R^s(x)}(x)$ for $x \in X$ and $\emptyset$ for $x \notin X$. -/
noncomputable def milasiRestrictedNormalCone (X : Set E) (R : E → E → Prop) (x : E) : Set E := by
  classical
  exact if x ∈ X then prefNormalCone R x else ∅

/-- Definitional equality expanding `milasiRestrictedNormalCone`. -/
lemma milasiRestrictedNormalCone_def (X : Set E) (R : E → E → Prop) (x : E) :
    milasiRestrictedNormalCone X R x =
      by classical exact (if x ∈ X then prefNormalCone R x else ∅) := rfl

@[simp, grind =]
lemma mem_milasiRestrictedNormalCone_iff {X : Set E} {R : E → E → Prop} {x xStar : E} :
    xStar ∈ milasiRestrictedNormalCone X R x ↔ x ∈ X ∧ xStar ∈ prefNormalCone R x := by
  classical
  rw [milasiRestrictedNormalCone_def]
  split_ifs with hx
  · simp [hx]
  · simp [hx]

@[simp]
lemma milasiRestrictedNormalCone_univ (R : E → E → Prop) (x : E) :
    milasiRestrictedNormalCone univ R x = prefNormalCone R x := by
  ext xStar
  simp

/-- The Milasi–Scopelliti correspondence $G : E \to \mathrm{Set}\, E$ defined by
$G(x) := \mathrm{conv}(M_2(x) \cap S[0, 1])$ when $U_R^s(x) \ne \emptyset$ and
$\overline{B}(0, 1)$ when $U_R^s(x) = \emptyset$. -/
noncomputable def milasiBallHullMap (X : Set E) (R : E → E → Prop) (x : E) : Set E := by
  classical
  exact if (strictUpperContourSet R x).Nonempty then
    convexHull ℝ (milasiRestrictedNormalCone X R x ∩ Metric.sphere 0 1)
  else
    Metric.closedBall 0 1

/-- Definitional equality expanding `milasiBallHullMap`. -/
lemma milasiBallHullMap_def (X : Set E) (R : E → E → Prop) (x : E) :
    milasiBallHullMap X R x =
      by classical exact (if (strictUpperContourSet R x).Nonempty then
        convexHull ℝ (milasiRestrictedNormalCone X R x ∩ Metric.sphere 0 1)
      else
        Metric.closedBall 0 1) := rfl

/-- When $X = E$ (`Set.univ`) and $E$ is nontrivial, $G$ and $T$ coincide everywhere. -/
theorem milasiBallHullMap_univ [Nontrivial E] (R : E → E → Prop) (x : E) :
    milasiBallHullMap univ R x = unitNormalHull R x := by
  classical
  rw [milasiBallHullMap_def]
  split_ifs with hne
  · rw [milasiRestrictedNormalCone_univ, unitNormalHull_def]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [unitNormalHull_of_strictUpperContourSet_eq_empty hne,
      convexHull_sphere_zero_one_eq_closedBall]

private lemma inner_fin_two' (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two']
  ring

private lemma strictUpperContourSet_milasiRel_axis (x : ℝ) :
    strictUpperContourSet milasiRel !₂[x, 0] =
      {q : EuclideanSpace ℝ (Fin 2) | x < q 0 ∧ q 1 = 0} := by
  ext q
  simp only [mem_strictUpperContourSet_iff, strictPart_iff, milasiRel_iff, mem_milasiSet_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, true_and, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hq1, hle⟩, hnot⟩ ↦ ⟨lt_of_le_of_ne hle fun h ↦ hnot ⟨hq1, h.ge⟩, hq1⟩,
    fun ⟨hlt, hq1⟩ ↦ ⟨⟨hq1, hlt.le⟩, fun ⟨_, hle⟩ ↦ (not_le_of_gt hlt) hle⟩⟩

/-- Explicit evaluation of $G(x, 0)$ for `milasiRel` on `milasiSet`:
$G(x, 0) = \{(x^*, y^*) \in \mathbb{R}^2 \mid x^* \le 0 \wedge \|(x^*, y^*)\| \le 1\}$. -/
theorem milasiBallHullMap_milasiRel (x : ℝ) :
    milasiBallHullMap milasiSet milasiRel !₂[x, 0] =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ≤ 0 ∧ ‖v‖ ≤ 1} := by
  classical
  have hne : (strictUpperContourSet milasiRel !₂[x, 0]).Nonempty := by
    refine ⟨!₂[x + 1, 0], ?_⟩
    rw [strictUpperContourSet_milasiRel_axis]
    exact ⟨by change x < x + 1; linarith, rfl⟩
  have hM₂ : milasiRestrictedNormalCone milasiSet milasiRel !₂[x, 0] =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ≤ 0} := by
    ext v
    rw [mem_milasiRestrictedNormalCone_iff, prefNormalCone_def,
      strictUpperContourSet_milasiRel_axis, ← strictUpperContourSetOn_milasiRel,
      ← milasiConeOn_def, milasiConeOn_milasiRel]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨rfl, hv⟩⟩
  rw [milasiBallHullMap_def, ite_eq_left_iff.mpr (fun h ↦ (h hne).elim), hM₂]
  have hrhs : {v : EuclideanSpace ℝ (Fin 2) | v 0 ≤ 0 ∧ ‖v‖ ≤ 1} =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 ≤ 0} ∩ Metric.closedBall 0 1 := by
    ext v
    simp [Metric.mem_closedBall, dist_zero_right]
  refine Subset.antisymm ?_ fun v ⟨hv0, hv_norm⟩ ↦ ?_
  · rw [hrhs]
    refine convexHull_min (fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, Metric.sphere_subset_closedBall hw2⟩) ?_
    refine Convex.inter (fun u hu w hw a b ha hb hab ↦ ?_) (convex_closedBall 0 1)
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hw ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hw)
  · have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := by
      rw [← norm_sq_fin_two]
      nlinarith [norm_nonneg v]
    let s : ℝ := Real.sqrt (1 - (v 0) ^ 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - (v 0) ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg (v 1)])
    have hv1_abs : |v 1| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hv1_bounds : -s ≤ v 1 ∧ v 1 ≤ s := abs_le.mp hv1_abs
    let wPos : EuclideanSpace ℝ (Fin 2) := !₂[v 0, s]
    let wNeg : EuclideanSpace ℝ (Fin 2) := !₂[v 0, -s]
    have hwPos_mem : wPos ∈ {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0} ∩ Metric.sphere 0 1 := by
      refine ⟨hv0, Metric.mem_sphere.mpr ?_⟩
      rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg wPos) zero_le_one, one_pow, norm_sq_fin_two]
      change (v 0) ^ 2 + s ^ 2 = 1
      linarith
    have hwNeg_mem : wNeg ∈ {w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ 0} ∩ Metric.sphere 0 1 := by
      refine ⟨hv0, Metric.mem_sphere.mpr ?_⟩
      rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg wNeg) zero_le_one, one_pow, norm_sq_fin_two]
      change (v 0) ^ 2 + (-s) ^ 2 = 1
      linarith
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · have hv1_zero : v 1 = 0 := by linarith
      have hv_eq : v = wPos := by
        ext i
        fin_cases i
        · rfl
        · simp [wPos, hv1_zero, ← hs0]
      rw [hv_eq]
      exact subset_convexHull ℝ _ hwPos_mem
    · let a : ℝ := (v 1 + s) / (2 * s)
      let b : ℝ := (s - v 1) / (2 * s)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp
        ring
      have hv_comb : a • wPos + b • wNeg = v := by
        ext i
        fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, wPos, wNeg]
          calc
            a * v 0 + b * v 0 = (a + b) * v 0 := by ring
            _ = v 0 := by rw [hab, one_mul]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, wPos, wNeg]
          dsimp [a, b]
          field_simp
          ring
      rw [← hv_comb]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ hwPos_mem) (subset_convexHull ℝ _ hwNeg_mem) ha hb hab

/-- The compact segment $K = [0, 1] \times \{0\} \subseteq X = \mathbb{R} \times \{0\}$. -/
def milasiCompactSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc 0 1 ∧ p 1 = 0}

/-- Definitional equality expanding `milasiCompactSet`. -/
lemma milasiCompactSet_def :
    milasiCompactSet = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 1 ∧ p 1 = 0} := rfl

@[simp, grind =]
lemma mem_milasiCompactSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ milasiCompactSet ↔ p 0 ∈ Icc 0 1 ∧ p 1 = 0 := Iff.rfl

/-- For `milasiRel` on $K = [0, 1] \times \{0\}$, $\mathrm{SVIP}(G, K) = K$. -/
theorem svipSolSet_milasiBallHullMap_milasiCompactSet :
    svipSolSet (milasiBallHullMap milasiSet milasiRel) milasiCompactSet = milasiCompactSet := by
  refine Subset.antisymm (svipSolSet_subset _ _) fun p hp ↦ ?_
  have hp_eq : p = !₂[p 0, 0] := by
    ext i
    fin_cases i
    · rfl
    · exact hp.2
  refine ⟨hp, 0, ?_, fun q _ ↦ by simp⟩
  rw [hp_eq, milasiBallHullMap_milasiRel]
  simp

/-- For `milasiRel` on $K = [0, 1] \times \{0\}$, $\mathscr{ME}_\succeq(K) = \{(1, 0)\}$. -/
theorem prefMaximalSet_milasiCompactSet_milasiRel :
    prefMaximalSet milasiCompactSet milasiRel = {!₂[1, 0]} := by
  ext p
  simp only [mem_prefMaximalSet_iff, mem_milasiCompactSet_iff, mem_Icc, strictPart_iff,
    milasiRel_iff, mem_milasiSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨hp0_ge, hp0_le⟩, hp1⟩, hmax⟩
    have hp0_eq : p 0 = 1 := by
      by_contra hne
      have hp0_lt : p 0 < 1 := lt_of_le_of_ne hp0_le hne
      apply hmax !₂[1, 0] ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
      refine ⟨⟨rfl, hp1, by change p 0 ≤ 1; linarith⟩, fun h ↦ ?_⟩
      have h1 : (1 : ℝ) ≤ p 0 := h.2.2
      linarith
    ext i
    fin_cases i
    · exact hp0_eq
    · exact hp1
  · rintro rfl
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, rfl⟩, fun q ⟨⟨_, hq0⟩, hq1⟩ ⟨_, hnot⟩ ↦ ?_⟩
    exact hnot ⟨rfl, hq1, hq0⟩

/-- Counterexample refuting Milasi–Scopelliti Theorem 3(b): $(0, 0) \in \mathrm{SVIP}(G, K)
\setminus \mathscr{ME}_\succeq(K)$ for $K = [0, 1] \times \{0\}$. -/
theorem zero_mem_svipSolSet_milasiBallHullMap_sdiff_prefMaximalSet :
    (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      svipSolSet (milasiBallHullMap milasiSet milasiRel) milasiCompactSet \
        prefMaximalSet milasiCompactSet milasiRel := by
  rw [svipSolSet_milasiBallHullMap_milasiCompactSet, prefMaximalSet_milasiCompactSet_milasiRel]
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, rfl⟩, fun h ↦ ?_⟩
  have h0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 =
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
  change (0 : ℝ) = 1 at h0
  norm_num at h0

end Remark310

/-! ### Stampacchia variational inequality reformulation and existence (Propositions 3.11 & 3.12) -/

section ExistenceResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proposition 3.11: If $R$ is lower semicontinuous on $E$, then every solution of the
Stampacchia variational inequality $\mathrm{SVIP}(T, X)$ is a maximal element of $R$ on $X$:
$\mathrm{SVIP}(T, X) \subseteq \mathscr{ME}_\succeq(X)$. -/
theorem IsLowerSemicontinuousRel.svipSolSet_unitNormalHull_subset_prefMaximalSet
    {R : E → E → Prop} (hlsc : IsLowerSemicontinuousRel R) (X : Set E) :
    svipSolSet (unitNormalHull R) X ⊆ prefMaximalSet X R := by
  intro xHat hx
  rcases mem_svipSolSet_iff.mp hx with ⟨hxX, xStar, hxStar, hvip⟩
  rw [mem_unitNormalHull_iff, mem_convexHull_iff_exists_fintype] at hxStar
  obtain ⟨ι, hfin, w, z, hw_nonneg, hw_sum, hz_mem, hz_sum⟩ := hxStar
  refine mem_prefMaximalSet_iff.mpr ⟨hxX, fun y hyX hyx ↦ ?_⟩
  have hyU : y ∈ strictUpperContourSet R xHat := mem_strictUpperContourSet_iff.mpr hyx
  have hneg : ∀ i : ι, ⟪z i, y - xHat⟫_ℝ < 0 := by
    intro i
    have hz_ne : z i ≠ 0 := by
      intro h0
      have hs := (hz_mem i).2
      rw [h0, Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    have hz_strict : z i ∈ strictPrefNormalCone R xHat :=
      hlsc.prefNormalCone_diff_zero_subset_strictPrefNormalCone xHat ⟨(hz_mem i).1, hz_ne⟩
    exact mem_strictPrefNormalCone_iff.mp hz_strict y hyU
  have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra hnot
    push Not at hnot
    have hsum_le : ∑ i : ι, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnot i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hsum_neg : ∑ i : ι, w i * ⟪z i, y - xHat⟫_ℝ < 0 := by
    have hlt := Finset.sum_lt_sum
      (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nonneg i) (hneg i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg hi₀ (hneg i₀)⟩
    simpa only [Finset.sum_const_zero] using hlt
  have hinner : ⟪xStar, y - xHat⟫_ℝ = ∑ i : ι, w i * ⟪z i, y - xHat⟫_ℝ := by
    rw [← hz_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
  linarith [hvip y hyX]

/-- Specialization of `IsLowerSemicontinuousRel.svipSolSet_unitNormalHull_subset_prefMaximalSet` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem svipSolSet_unitNormalHull_subset_prefMaximalSet_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hlsc : IsLowerSemicontinuousRel R) (X : Set (EuclideanSpace ℝ (Fin n))) :
    svipSolSet (unitNormalHull R) X ⊆ prefMaximalSet X R :=
  hlsc.svipSolSet_unitNormalHull_subset_prefMaximalSet X

/-- Stampacchia variational inequality existence (Aubin, *Optima and Equilibria*, Theorem 9.9):
let $X$ be a nonempty, compact, and convex subset of a finite-dimensional real inner product space
$E$, and let $T : E \to \mathrm{Set}\, E$ have closed graph, bounded values on $X$, and nonempty
convex values on $X$. Then $\mathrm{SVIP}(T, X)$ is nonempty. -/
theorem exists_mem_svipSolSet_of_hasClosedGraphOn
    [FiniteDimensional ℝ E] {X : Set E} {T : E → Set E}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hT_closed : IsClosedRelGraph T)
    (hT_bdd : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x ∈ X, T x ⊆ Metric.closedBall 0 R₀)
    (hT_ne : ∀ x ∈ X, (T x).Nonempty)
    (hT_conv : ∀ x ∈ X, Convex ℝ (T x)) :
    (svipSolSet T X).Nonempty := by
  obtain ⟨R₀, hR₀_nonneg, hT_sub⟩ := hT_bdd
  let C : Set E := Metric.closedBall 0 R₀
  let K : Set (E × E) := X ×ˢ C
  let Φ : E × E → Set (E × E) := fun p ↦
    {y : E | y ∈ X ∧ ∀ z ∈ X, ⟪p.2, y⟫_ℝ ≤ ⟪p.2, z⟫_ℝ} ×ˢ T p.1
  have hK_ne : K.Nonempty := hX_ne.prod ⟨0, Metric.mem_closedBall_self hR₀_nonneg⟩
  have hK_comp : IsCompact K := hX_comp.prod (isCompact_closedBall 0 R₀)
  have hK_conv : Convex ℝ K := hX_conv.prod (convex_closedBall 0 R₀)
  have hΦ_sub : ∀ p ∈ K, Φ p ⊆ K := fun p hp q hq ↦ ⟨hq.1.1, hT_sub p.1 hp.1 hq.2⟩
  have hΦ_ne : ∀ p ∈ K, (Φ p).Nonempty := by
    intro p hp
    have hcont : ContinuousOn (fun y : E ↦ ⟪p.2, y⟫_ℝ) X :=
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id').continuousOn
    obtain ⟨y₀, hy₀X, hy₀_min⟩ := hX_comp.exists_isMinOn hX_ne hcont
    exact ⟨(y₀, (hT_ne p.1 hp.1).some), ⟨hy₀X, fun z hz ↦ hy₀_min hz⟩, (hT_ne p.1 hp.1).some_mem⟩
  have hΦ_conv : ∀ p ∈ K, Convex ℝ (Φ p) := by
    intro p hp
    refine Convex.prod ?_ (hT_conv p.1 hp.1)
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨hX_conv hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      a * ⟪p.2, y₁⟫_ℝ + b * ⟪p.2, y₂⟫_ℝ
          ≤ a * ⟪p.2, z⟫_ℝ + b * ⟪p.2, z⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.2 z hz) ha)
          (mul_le_mul_of_nonneg_left (hy₂.2 z hz) hb)
      _ = (a + b) * ⟪p.2, z⟫_ℝ := by ring
      _ = ⟪p.2, z⟫_ℝ := by rw [hab, one_mul]
  have hΦ_closed : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff_seq]
    intro pseq qseq p q _ hq _ _ hmem htp htq
    have hqX : q.1 ∈ X := (mem_prod.mp hq).1
    have hinner_cont : Continuous (fun ab : E × E ↦ ⟪ab.1, ab.2⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd
    have hp2_lim : Tendsto (fun n ↦ (pseq n).2) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp htp
    have hq1_lim : Tendsto (fun n ↦ (qseq n).1) atTop (𝓝 q.1) :=
      (continuous_fst.tendsto q).comp htq
    have hp1_lim : Tendsto (fun n ↦ (pseq n).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp htp
    have hq2_lim : Tendsto (fun n ↦ (qseq n).2) atTop (𝓝 q.2) :=
      (continuous_snd.tendsto q).comp htq
    refine ⟨⟨hqX, fun z hz ↦ ?_⟩, ?_⟩
    · have hle : ∀ n : ℕ, ⟪(pseq n).2, (qseq n).1⟫_ℝ ≤ ⟪(pseq n).2, z⟫_ℝ :=
        fun n ↦ (hmem n).1.2 z hz
      have hlhs : Tendsto (fun n ↦ ⟪(pseq n).2, (qseq n).1⟫_ℝ) atTop (𝓝 ⟪p.2, q.1⟫_ℝ) :=
        (hinner_cont.tendsto (p.2, q.1)).comp (hp2_lim.prodMk_nhds hq1_lim)
      have hrhs : Tendsto (fun n ↦ ⟪(pseq n).2, z⟫_ℝ) atTop (𝓝 ⟪p.2, z⟫_ℝ) :=
        (hinner_cont.tendsto (p.2, z)).comp (hp2_lim.prodMk_nhds tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto' hlhs hrhs hle
    · exact (isClosedRelGraph_iff.mp hT_closed).isSeqClosed
        (fun n ↦ (hmem n).2) (hp1_lim.prodMk_nhds hq2_lim)
  obtain ⟨pHat, hpHat_K, hpHat_fix⟩ :=
    exists_isKakutaniFixedPtOn_of_isCompact_of_convex
      hK_ne hK_comp hK_conv hΦ_closed hΦ_ne hΦ_conv hΦ_sub
  refine ⟨pHat.1, hpHat_K.1, pHat.2, hpHat_fix.2, fun z hz ↦ ?_⟩
  rw [inner_sub_right, sub_nonneg]
  exact hpHat_fix.1.2 z hz

/-- In a nontrivial finite-dimensional real inner product space $E$, if $X \subseteq E$ is
nonempty, compact, and convex and $R$ is continuous and $\text{convex}^s$, then
$\mathrm{SVIP}(T, X)$ is nonempty. -/
theorem exists_mem_svipSolSet_unitNormalHull_of_isContinuousRel_of_isStrictConvex
    [FiniteDimensional ℝ E] [Nontrivial E] {X : Set E} {R : E → E → Prop}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hcont : IsContinuousRel R) (hconv : IsStrictConvexPreferenceRel R) :
    (svipSolSet (unitNormalHull R) X).Nonempty :=
  exists_mem_svipSolSet_of_hasClosedGraphOn hX_ne hX_comp hX_conv
    hcont.1.isClosedRelGraph_unitNormalHull
    ⟨1, zero_le_one, fun x _ ↦ unitNormalHull_subset_closedBall R x⟩
    (fun x _ ↦ hcont.2.unitNormalHull_nonempty_of_isStrictConvex hconv x)
    (fun x _ ↦ convex_unitNormalHull R x)

/-- Theorem 3.12: Let $X$ be a nonempty, compact, and convex subset of a finite-dimensional real
inner product space $E$, and let $R$ be a continuous and $\text{convex}^s$ binary relation on
$E$. Then there exists at least one maximal element of $R$ on $X$. -/
theorem exists_mem_prefMaximalSet_of_isContinuousRel_of_isStrictConvex
    [FiniteDimensional ℝ E] {X : Set E} {R : E → E → Prop}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hcont : IsContinuousRel R) (hconv : IsStrictConvexPreferenceRel R) :
    (prefMaximalSet X R).Nonempty := by
  by_cases hnt : Nontrivial E
  · obtain ⟨xHat, hxHat⟩ :=
      exists_mem_svipSolSet_unitNormalHull_of_isContinuousRel_of_isStrictConvex
        hX_ne hX_comp hX_conv hcont hconv
    exact ⟨xHat, hcont.2.svipSolSet_unitNormalHull_subset_prefMaximalSet X hxHat⟩
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨x₀, hx₀⟩ := hX_ne
    refine ⟨x₀, mem_prefMaximalSet_iff.mpr ⟨hx₀, fun y _ hyx ↦ ?_⟩⟩
    rw [Subsingleton.elim y x₀] at hyx
    exact (strictPart_iff.mp hyx).2 (strictPart_iff.mp hyx).1

/-- Theorem 3.12 on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`): for every $n \in \mathbb{N}$
(including $n = 0$), every nonempty compact convex subset $X \subseteq \mathbb{R}^n$ admits a
maximal element for any continuous $\text{convex}^s$ binary relation $R$. -/
theorem exists_mem_prefMaximalSet_euclideanSpace
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hcont : IsContinuousRel R) (hconv : IsStrictConvexPreferenceRel R) :
    (prefMaximalSet X R).Nonempty :=
  exists_mem_prefMaximalSet_of_isContinuousRel_of_isStrictConvex hX_ne hX_comp hX_conv hcont hconv

end ExistenceResults

/-! ### Remark 3.13 example with empty strict upper contours -/

section Remark313

/-- The binary relation on $\mathbb{R}$ from Remark 3.13 defined by
$x \succeq y \iff x = 0 \wedge y = 0$. -/
def example313Rel (x y : ℝ) : Prop := x = 0 ∧ y = 0

/-- Definitional equality expanding `example313Rel`. -/
lemma example313Rel_def (x y : ℝ) : example313Rel x y = (x = 0 ∧ y = 0) := rfl

@[simp, grind =]
lemma example313Rel_iff {x y : ℝ} : example313Rel x y ↔ x = 0 ∧ y = 0 := Iff.rfl

/-- Every strict upper contour set of `example313Rel` (in particular at $x = 0$) is empty. -/
theorem strictUpperContourSet_example313Rel (x : ℝ) :
    strictUpperContourSet example313Rel x = ∅ := by
  ext y
  simp only [mem_strictUpperContourSet_iff, strictPart_iff, example313Rel_iff,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl, rfl⟩, hnot⟩
  exact hnot ⟨rfl, rfl⟩

/-- Every strict lower contour set of `example313Rel` is empty. -/
theorem strictLowerContourSet_example313Rel (x : ℝ) :
    strictLowerContourSet example313Rel x = ∅ := by
  ext y
  simp only [mem_strictLowerContourSet_iff, strictPart_iff, example313Rel_iff,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl, rfl⟩, hnot⟩
  exact hnot ⟨rfl, rfl⟩

/-- `example313Rel` is continuous on $\mathbb{R}$. -/
theorem isContinuousRel_example313Rel : IsContinuousRel example313Rel :=
  ⟨fun x ↦ strictLowerContourSet_example313Rel x ▸ isOpen_empty,
   fun x ↦ strictUpperContourSet_example313Rel x ▸ isOpen_empty⟩

/-- `example313Rel` is strictly-contour convex ($\text{convex}^s$) on $\mathbb{R}$. -/
theorem isStrictConvexPreferenceRel_example313Rel :
    IsStrictConvexPreferenceRel example313Rel :=
  fun x ↦ strictUpperContourSet_example313Rel x ▸ convex_empty

/-- For `example313Rel`, $T(x) = [-1, 1]$ for all $x \in \mathbb{R}$. -/
theorem unitNormalHull_example313Rel (x : ℝ) :
    unitNormalHull example313Rel x = Icc (-1) 1 := by
  rw [unitNormalHull_of_strictUpperContourSet_eq_empty (strictUpperContourSet_example313Rel x),
    convexHull_sphere_zero_one_eq_closedBall, Real.closedBall_eq_Icc]
  norm_num

/-- For any nonempty compact convex subset $X \subseteq \mathbb{R}$,
$\mathscr{ME}_{\succeq}(X) \ne \emptyset$ for `example313Rel`. -/
theorem exists_mem_prefMaximalSet_example313Rel {X : Set ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) :
    (prefMaximalSet X example313Rel).Nonempty :=
  exists_mem_prefMaximalSet_of_isContinuousRel_of_isStrictConvex
    hX_ne hX_comp hX_conv isContinuousRel_example313Rel isStrictConvexPreferenceRel_example313Rel

end Remark313

/-! ### Uniqueness of maximal elements and Minty variational inequalities (Section 3.3) -/

section UniquenessResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma 3.14 (under rationality `IsPreferenceRel R`): if $\hat{x} \in \mathscr{ME}_\succeq(X)$,
then $\langle y^*, \hat{x} - y \rangle \le 0$ for all $y \in X \setminus \mathscr{ME}_\succeq(X)$
and all $y^* \in N(y)$. -/
theorem IsPreferenceRel.inner_le_zero_of_mem_prefMaximalSet
    {R : E → E → Prop} (hR : IsPreferenceRel R) {X : Set E} {xHat y yStar : E}
    (hxHat : xHat ∈ prefMaximalSet X R) (hy : y ∈ X \ prefMaximalSet X R)
    (hyStar : yStar ∈ prefNormalCone R y) :
    ⟪yStar, xHat - y⟫_ℝ ≤ 0 := by
  rcases mem_prefMaximalSet_iff.mp hxHat with ⟨_, hmax⟩
  have hyX : y ∈ X := hy.1
  have hy_not_max : ¬ ∀ z ∈ X, ¬ StrictPart R z y := fun h ↦ hy.2 ⟨hyX, h⟩
  push Not at hy_not_max
  obtain ⟨z, hzX, hzy⟩ := hy_not_max
  have hxHat_y : R xHat y := by
    rcases hR.complete xHat y with h | h
    · exact h
    · by_contra hnot
      exact hmax y hyX (strictPart_iff.mpr ⟨h, hnot⟩)
  have hxHat_strict_y : StrictPart R xHat y := by
    refine strictPart_iff.mpr ⟨hxHat_y, fun hyx ↦ ?_⟩
    have hzx : R z xHat := hR.trans (strictPart_iff.mp hzy).1 hyx
    have hxHat_z : R xHat z := by
      rcases hR.complete xHat z with h | h
      · exact h
      · by_contra hnot
        exact hmax z hzX (strictPart_iff.mpr ⟨h, hnot⟩)
    exact (strictPart_iff.mp hzy).2 (hR.trans hyx hxHat_z)
  exact mem_prefNormalCone_iff.mp hyStar xHat (mem_strictUpperContourSet_iff.mpr hxHat_strict_y)

/-- Specialization of `Order.IsPreferenceRel.inner_le_zero_of_mem_prefMaximalSet` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem inner_le_zero_of_mem_prefMaximalSet_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsPreferenceRel R) {X : Set (EuclideanSpace ℝ (Fin n))}
    {xHat y yStar : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ prefMaximalSet X R) (hy : y ∈ X \ prefMaximalSet X R)
    (hyStar : yStar ∈ prefNormalCone R y) :
    ⟪yStar, xHat - y⟫_ℝ ≤ 0 :=
  IsPreferenceRel.inner_le_zero_of_mem_prefMaximalSet hR hxHat hy hyStar

/-- The literal formula printed in `main.tex` line 597 for Example 3.15:
$(x = 0 \wedge y = 0) \vee (y \le x \wedge x \ne 0)$. -/
def example315LiteralRel (x y : ℝ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0)

/-- Definitional equality expanding `example315LiteralRel`. -/
lemma example315LiteralRel_def (x y : ℝ) :
    example315LiteralRel x y = ((x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0)) := rfl

@[simp, grind =]
lemma example315LiteralRel_iff {x y : ℝ} :
    example315LiteralRel x y ↔ (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0) := Iff.rfl

/-- Under the literal formula `example315LiteralRel`, $U^s(0) = (0, +\infty)$ and
$\mathscr{ME}_\succeq(\mathbb{R}) = \emptyset$ (because $1 \succ 0$). -/
theorem strictUpperContourSet_example315LiteralRel_zero :
    strictUpperContourSet example315LiteralRel 0 = Ioi 0 := by
  ext y
  simp only [mem_strictUpperContourSet_iff, strictPart_iff, example315LiteralRel_iff, mem_Ioi]
  constructor
  · rintro ⟨⟨hy0, -⟩ | ⟨hy0, hyne⟩, hnot⟩
    · exact (hnot (Or.inl ⟨trivial, hy0⟩)).elim
    · exact lt_of_le_of_ne hy0 hyne.symm
  · intro hy0
    refine ⟨Or.inr ⟨hy0.le, hy0.ne'⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨_, h0⟩)
    · exact lt_irrefl (0 : ℝ) hy0
    · exact h0 rfl

/-- Under `example315LiteralRel`, there are no global maximal elements on $\mathbb{R}$. -/
theorem prefMaximalSet_univ_example315LiteralRel :
    prefMaximalSet univ example315LiteralRel = ∅ := by
  ext x
  simp only [prefMaximalSet_univ_iff, mem_empty_iff_false, iff_false]
  intro hemp
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [strictUpperContourSet_example315LiteralRel_zero] at hemp
    have h1 : (1 : ℝ) ∈ (∅ : Set ℝ) := hemp ▸ zero_lt_one
    exact h1
  · have hmem : max x 0 + 1 ∈ strictUpperContourSet example315LiteralRel x := by
      have hpos : 0 < max x 0 + 1 := by linarith [le_max_right x 0]
      have hgt : x < max x 0 + 1 := by linarith [le_max_left x 0]
      simp only [mem_strictUpperContourSet_iff, strictPart_iff, example315LiteralRel_iff]
      refine ⟨Or.inr ⟨hgt.le, hpos.ne'⟩, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨hle, _⟩)
      · exact hx0 rfl
      · linarith
    rw [hemp] at hmem
    exact hmem

/-- The repaired incomplete relation on $\mathbb{R}$ from Example 3.15:
$x \succeq y \iff (x = 0 \wedge y = 0) \vee (y \le x \wedge x \ne 0 \wedge y \ne 0)$. -/
def example315Rel (x y : ℝ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0 ∧ y ≠ 0)

/-- Definitional equality expanding `example315Rel`. -/
lemma example315Rel_def (x y : ℝ) :
    example315Rel x y = ((x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0 ∧ y ≠ 0)) := rfl

@[simp, grind =]
lemma example315Rel_iff {x y : ℝ} :
    example315Rel x y ↔ (x = 0 ∧ y = 0) ∨ (y ≤ x ∧ x ≠ 0 ∧ y ≠ 0) := Iff.rfl

/-- `example315Rel` is not complete on $\mathbb{R}$ ($0$ and $1$ are incomparable). -/
theorem not_complete_example315Rel :
    ¬ ∀ x y : ℝ, example315Rel x y ∨ example315Rel y x := by
  intro h
  rcases h 0 1 with h01 | h10
  · simp at h01
  · simp at h10

/-- For `example315Rel`, $U^s(0) = \emptyset$, and for $x \ne 0$,
$U^s(x) = (x, +\infty) \setminus \{0\}$ (which equals $(x, +\infty)$ whenever $x > 0$). -/
theorem strictUpperContourSet_example315Rel (x : ℝ) :
    strictUpperContourSet example315Rel x = if x = 0 then ∅ else Ioi x \ {0} := by
  split_ifs with hx0
  · subst hx0
    ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example315Rel_iff,
      mem_empty_iff_false, iff_false]
    rintro ⟨⟨rfl, -⟩ | ⟨_, _, h0⟩, hnot⟩
    · exact hnot (Or.inl ⟨trivial, rfl⟩)
    · exact h0 rfl
  · ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, example315Rel_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hx0'⟩ | ⟨hxy, hy0, _⟩, hnot⟩
      · exact (hx0 hx0').elim
      · refine ⟨lt_of_le_of_ne hxy fun heq ↦ hnot (Or.inr ⟨heq.ge, hx0, hy0⟩), hy0⟩
    · rintro ⟨hxy, hy0⟩
      refine ⟨Or.inr ⟨hxy.le, hy0, hx0⟩, ?_⟩
      rintro (⟨hx0'', _⟩ | ⟨hyx, _, _⟩)
      · exact hx0 hx0''
      · exact not_lt_of_ge hyx hxy

/-- For `example315Rel`, $\mathscr{ME}_\succeq(\mathbb{R}) = \{0\}$. -/
theorem prefMaximalSet_univ_example315Rel :
    prefMaximalSet univ example315Rel = {0} := by
  ext x
  rw [prefMaximalSet_univ_iff, strictUpperContourSet_example315Rel, mem_singleton_iff]
  split_ifs with hx0
  · exact ⟨fun _ ↦ hx0, fun _ ↦ rfl⟩
  · refine ⟨fun hemp ↦ ?_, fun h ↦ (hx0 h).elim⟩
    have hgt : x < max x 0 + 1 := by linarith [le_max_left x 0]
    have hpos : max x 0 + 1 ≠ 0 := by linarith [le_max_right x 0]
    have hmem : max x 0 + 1 ∈ Ioi x \ {0} := ⟨hgt, hpos⟩
    rw [hemp] at hmem
    exact hmem.elim

/-- For `example315Rel`, $N(0) = \mathbb{R}$ and $N(x) = (-\infty, 0]$ for all $x \ne 0$. -/
theorem prefNormalCone_example315Rel (x : ℝ) :
    prefNormalCone example315Rel x = if x = 0 then univ else Iic 0 := by
  rw [prefNormalCone_def, strictUpperContourSet_example315Rel]
  split_ifs with hx0
  · exact setNormalCone_empty x
  · ext xStar
    simp only [mem_setNormalCone_iff, Set.mem_sdiff, RCLike.inner_apply, conj_trivial, mem_Iic]
    refine ⟨fun h ↦ ?_, fun hxStar y ⟨hyx, _⟩ ↦
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyx.le) hxStar⟩
    let y : ℝ := max x 0 + 1
    have hgt : x < y := by dsimp [y]; linarith [le_max_left x 0]
    have hpos : y ≠ 0 := by dsimp [y]; linarith [le_max_right x 0]
    have hle : (y - x) * xStar ≤ 0 := h y ⟨hgt, hpos⟩
    have hyx_pos : 0 < y - x := sub_pos.mpr hgt
    exact nonpos_of_mul_nonpos_right hle hyx_pos

/-- In Example 3.15, $\hat{x} = 0 \in \mathscr{ME}_\succeq(\mathbb{R})$,
$y = 1 \in \mathbb{R} \setminus \mathscr{ME}_\succeq(\mathbb{R})$, and
$y^* = -1 \in N(1) = (-\infty, 0]$ violate inequality~\eqref{eq:lem314} of Lemma 3.14, and
$\mathrm{MVIP}(N, \mathbb{R}) = \emptyset$. -/
theorem not_lemma314_example315Rel :
    (0 : ℝ) ∈ prefMaximalSet univ example315Rel ∧
      (1 : ℝ) ∈ univ \ prefMaximalSet univ example315Rel ∧
      (-1 : ℝ) ∈ prefNormalCone example315Rel 1 ∧
      0 < ⟪(-1 : ℝ), (0 : ℝ) - 1⟫_ℝ := by
  rw [prefMaximalSet_univ_example315Rel, prefNormalCone_example315Rel]
  refine ⟨rfl, ⟨mem_univ 1, by norm_num⟩, ?_, by simp⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim), mem_Iic]
  norm_num

/-- In Example 3.15, $\mathrm{MVIP}(N, \mathbb{R}) = \emptyset$. -/
theorem mvipSolSet_prefNormalCone_example315Rel :
    mvipSolSet (prefNormalCone example315Rel) univ = ∅ := by
  ext x
  simp only [mem_mvipSolSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
  intro hmvip
  rcases eq_or_ne x 0 with rfl | hx0
  · obtain ⟨_, _, hyStar, hpos⟩ := not_lemma314_example315Rel
    linarith [hmvip 1 (mem_univ 1) (-1) hyStar]
  · have hyStar : x ∈ prefNormalCone example315Rel 0 := by
      rw [prefNormalCone_example315Rel, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      exact mem_univ x
    have hle := hmvip 0 (mem_univ 0) x hyStar
    rw [sub_zero, RCLike.inner_apply, conj_trivial] at hle
    have hpos : 0 < x * x := mul_self_pos.mpr hx0
    linarith

/-- Proposition 3.16: For any binary relation $R$ on a real inner product space $E$, if
$\mathscr{ME}_\succeq(E)$ and $\mathrm{MVIP}(N, E)$ are both non-empty, then
$\mathscr{ME}_\succeq(E) = \mathrm{MVIP}(N, E) = \{\hat{x}\}$ for some $\hat{x} \in E$. -/
theorem prefMaximalSet_eq_mvipSolSet_eq_singleton
    {R : E → E → Prop}
    (hme : (prefMaximalSet univ R).Nonempty)
    (hmvip : (mvipSolSet (prefNormalCone R) univ).Nonempty) :
    ∃ xHat : E, prefMaximalSet univ R = {xHat} ∧ mvipSolSet (prefNormalCone R) univ = {xHat} := by
  have heq_all : ∀ xHat ∈ mvipSolSet (prefNormalCone R) univ,
      ∀ y ∈ prefMaximalSet univ R, xHat = y := by
    intro xHat hxHat y hy
    have hNy : prefNormalCone R y = univ := prefNormalCone_of_mem_prefMaximalSet_univ hy
    have hle := (mem_mvipSolSet_iff.mp hxHat).2 y (mem_univ y) (xHat - y) (hNy ▸ mem_univ _)
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hle)
  obtain ⟨xHat, hxHat⟩ := hmvip
  obtain ⟨y₀, hy₀⟩ := hme
  have hxHat_eq_y₀ : xHat = y₀ := heq_all xHat hxHat y₀ hy₀
  refine ⟨xHat, ?_, ?_⟩
  · ext y
    simp only [mem_singleton_iff]
    exact ⟨fun hy ↦ (heq_all xHat hxHat y hy).symm, fun h ↦ h ▸ hxHat_eq_y₀ ▸ hy₀⟩
  · ext x
    simp only [mem_singleton_iff]
    exact ⟨fun hx ↦ (heq_all x hx y₀ hy₀).trans hxHat_eq_y₀.symm, fun h ↦ h ▸ hxHat⟩

/-- Specialization of `prefMaximalSet_eq_mvipSolSet_eq_singleton` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem prefMaximalSet_eq_mvipSolSet_eq_singleton_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hme : (prefMaximalSet univ R).Nonempty)
    (hmvip : (mvipSolSet (prefNormalCone R) univ).Nonempty) :
    ∃ xHat : EuclideanSpace ℝ (Fin n),
      prefMaximalSet univ R = {xHat} ∧ mvipSolSet (prefNormalCone R) univ = {xHat} :=
  prefMaximalSet_eq_mvipSolSet_eq_singleton hme hmvip

/-- Theorem 3.17 (under rationality `IsPreferenceRel R`): if
$\mathscr{ME}_\succeq(E) \ne \emptyset$, then $\mathscr{ME}_\succeq(E)$ is a singleton if and only
if $\mathscr{ME}_\succeq(E) = \mathrm{MVIP}(N, E)$. -/
theorem IsPreferenceRel.prefMaximalSet_eq_singleton_iff_eq_mvipSolSet
    {R : E → E → Prop} (hR : IsPreferenceRel R)
    (hme : (prefMaximalSet univ R).Nonempty) :
    (∃ xHat : E, prefMaximalSet univ R = {xHat}) ↔
      prefMaximalSet univ R = mvipSolSet (prefNormalCone R) univ := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro ⟨xHat, hxHat⟩
    have hxHat_mvip : xHat ∈ mvipSolSet (prefNormalCone R) univ := by
      refine mem_mvipSolSet_iff.mpr ⟨mem_univ xHat, fun y _ yStar hyStar ↦ ?_⟩
      rcases eq_or_ne y xHat with rfl | hyne
      · simp
      · refine IsPreferenceRel.inner_le_zero_of_mem_prefMaximalSet hR
          (hxHat ▸ mem_singleton xHat) ⟨mem_univ y, ?_⟩ hyStar
        rw [hxHat, mem_singleton_iff]
        exact hyne
    obtain ⟨_, h1, h2⟩ := prefMaximalSet_eq_mvipSolSet_eq_singleton hme ⟨xHat, hxHat_mvip⟩
    exact h1.trans h2.symm
  · obtain ⟨x₀, h1, _⟩ := prefMaximalSet_eq_mvipSolSet_eq_singleton hme (heq ▸ hme)
    exact ⟨x₀, h1⟩

/-- Specialization of `Order.IsPreferenceRel.prefMaximalSet_eq_singleton_iff_eq_mvipSolSet` to
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem prefMaximalSet_eq_singleton_iff_eq_mvipSolSet_euclideanSpace
    {n : ℕ} {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    (hR : IsPreferenceRel R) (hme : (prefMaximalSet univ R).Nonempty) :
    (∃ xHat : EuclideanSpace ℝ (Fin n), prefMaximalSet univ R = {xHat}) ↔
      prefMaximalSet univ R = mvipSolSet (prefNormalCone R) univ :=
  IsPreferenceRel.prefMaximalSet_eq_singleton_iff_eq_mvipSolSet hR hme

/-- Complete, non-transitive relation on $\mathbb{R}$ where $0$ and $1$ are indifferent,
$2 \succ 1$, $0 \succ 2$, and $\mathscr{ME}_\succeq(\mathbb{R}) = \{0\}$, showing that Lemma 3.14
and Theorem 3.17 fail under completeness alone without transitivity. -/
def completeNonTransCounterexampleRel (x y : ℝ) : Prop :=
  x = 0 ∨ (y = 0 ∧ x = 1) ∨
    (x ≠ 0 ∧ y ≠ 0 ∧ ((x = 2 ∧ y = 1) ∨ (y ≤ x ∧ ¬ (x = 1 ∧ y = 2))))

/-- Definitional equality expanding `completeNonTransCounterexampleRel`. -/
lemma completeNonTransCounterexampleRel_def (x y : ℝ) :
    completeNonTransCounterexampleRel x y =
      (x = 0 ∨ (y = 0 ∧ x = 1) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ ((x = 2 ∧ y = 1) ∨ (y ≤ x ∧ ¬ (x = 1 ∧ y = 2))))) := rfl

@[simp, grind =]
lemma completeNonTransCounterexampleRel_iff {x y : ℝ} :
    completeNonTransCounterexampleRel x y ↔
      x = 0 ∨ (y = 0 ∧ x = 1) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ ((x = 2 ∧ y = 1) ∨ (y ≤ x ∧ ¬ (x = 1 ∧ y = 2)))) := Iff.rfl

/-- `completeNonTransCounterexampleRel` is complete on $\mathbb{R}$. -/
theorem complete_completeNonTransCounterexampleRel :
    ∀ x y : ℝ, completeNonTransCounterexampleRel x y ∨ completeNonTransCounterexampleRel y x := by
  intro x y
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl (Or.inl rfl)
  · rcases eq_or_ne y 0 with rfl | hy0
    · exact Or.inr (Or.inl rfl)
    · by_cases h21 : x = 2 ∧ y = 1
      · exact Or.inl (Or.inr (Or.inr ⟨hx0, hy0, Or.inl h21⟩))
      · by_cases h12 : x = 1 ∧ y = 2
        · exact Or.inr (Or.inr (Or.inr ⟨hy0, hx0, Or.inl ⟨h12.2, h12.1⟩⟩))
        · rcases le_total y x with hyx | hxy
          · exact Or.inl (Or.inr (Or.inr ⟨hx0, hy0, Or.inr ⟨hyx, h12⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hy0, hx0, Or.inr ⟨hxy, fun h ↦ h21 ⟨h.2, h.1⟩⟩⟩))

/-- `completeNonTransCounterexampleRel` exhibits the indifference/cycle $0 \sim 1$, $2 \succ 1$,
and $0 \succ 2$ (hence is not transitive). -/
theorem cycle_completeNonTransCounterexampleRel :
    completeNonTransCounterexampleRel 0 1 ∧ completeNonTransCounterexampleRel 1 0 ∧
      StrictPart completeNonTransCounterexampleRel 2 1 ∧
      StrictPart completeNonTransCounterexampleRel 0 2 := by
  refine ⟨Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), strictPart_iff.mpr ⟨?_, ?_⟩,
    strictPart_iff.mpr ⟨Or.inl rfl, ?_⟩⟩
  · exact Or.inr (Or.inr ⟨by norm_num, by norm_num, Or.inl ⟨rfl, rfl⟩⟩)
  · rintro (h0 | ⟨h0, _⟩ | ⟨_, _, ⟨h2, _⟩ | ⟨_, hnot⟩⟩) <;> norm_num at *
  · rintro (h0 | ⟨h0, _⟩ | ⟨h0, _, _⟩) <;> norm_num at *

/-- For `completeNonTransCounterexampleRel`, $\mathscr{ME}_\succeq(\mathbb{R}) = \{0\}$. -/
theorem prefMaximalSet_univ_completeNonTransCounterexampleRel :
    prefMaximalSet univ completeNonTransCounterexampleRel = {0} := by
  ext x
  simp only [mem_prefMaximalSet_iff, mem_univ, forall_const, true_and, strictPart_iff,
    mem_singleton_iff]
  constructor
  · intro hmax
    by_contra hx0
    rcases eq_or_ne x 1 with rfl | hx1
    · exact hmax 2 cycle_completeNonTransCounterexampleRel.2.2.1
    · apply hmax 0
      refine ⟨Or.inl rfl, ?_⟩
      rintro (h0 | ⟨_, h1⟩ | ⟨_, h0, _⟩)
      · exact hx0 h0
      · exact hx1 h1
      · exact h0 rfl
  · rintro rfl y ⟨_, hnot⟩
    exact hnot (Or.inl rfl)

/-- For `completeNonTransCounterexampleRel`, $N(1) = (-\infty, 0]$. -/
theorem prefNormalCone_completeNonTransCounterexampleRel_one :
    prefNormalCone completeNonTransCounterexampleRel 1 = Iic 0 := by
  ext yStar
  simp only [mem_prefNormalCone_iff, mem_strictUpperContourSet_iff, RCLike.inner_apply,
    conj_trivial, mem_Iic]
  refine ⟨fun h ↦ ?_, fun hyStar z hz ↦ ?_⟩
  · have hle := h 2 cycle_completeNonTransCounterexampleRel.2.2.1
    linarith
  · have hz_gt : 1 < z := by
      rcases strictPart_iff.mp hz with ⟨hz1, h1z⟩
      rcases hz1 with rfl | ⟨h10, _⟩ | ⟨hz0, _, ⟨rfl, _⟩ | ⟨h1z_le, _⟩⟩
      · exact (h1z (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
      · norm_num at h10
      · norm_num
      · refine lt_of_le_of_ne h1z_le fun heq ↦ ?_
        subst heq
        exact h1z (Or.inr (Or.inr ⟨one_ne_zero, one_ne_zero, Or.inr ⟨le_rfl, by norm_num⟩⟩))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz_gt.le) hyStar

/-- Counterexample showing that under completeness alone (without transitivity), both Lemma 3.14
and Theorem 3.17 fail on $\mathbb{R}$. -/
theorem not_lemma314_and_not_theorem317_completeNonTransCounterexampleRel :
    (∀ x y : ℝ, completeNonTransCounterexampleRel x y ∨ completeNonTransCounterexampleRel y x) ∧
      prefMaximalSet univ completeNonTransCounterexampleRel = {0} ∧
      (0 : ℝ) ∈ prefMaximalSet univ completeNonTransCounterexampleRel ∧
      (1 : ℝ) ∈ univ \ prefMaximalSet univ completeNonTransCounterexampleRel ∧
      (-1 : ℝ) ∈ prefNormalCone completeNonTransCounterexampleRel 1 ∧
      0 < ⟪(-1 : ℝ), (0 : ℝ) - 1⟫_ℝ ∧
      prefMaximalSet univ completeNonTransCounterexampleRel ≠
        mvipSolSet (prefNormalCone completeNonTransCounterexampleRel) univ := by
  have h1_not_max : (1 : ℝ) ∈ univ \ prefMaximalSet univ completeNonTransCounterexampleRel := by
    rw [prefMaximalSet_univ_completeNonTransCounterexampleRel]
    exact ⟨mem_univ 1, by norm_num⟩
  have hyStar : (-1 : ℝ) ∈ prefNormalCone completeNonTransCounterexampleRel 1 := by
    rw [prefNormalCone_completeNonTransCounterexampleRel_one, mem_Iic]
    norm_num
  refine ⟨complete_completeNonTransCounterexampleRel,
    prefMaximalSet_univ_completeNonTransCounterexampleRel,
    by rw [prefMaximalSet_univ_completeNonTransCounterexampleRel]; rfl,
    h1_not_max, hyStar, by simp, fun heq ↦ ?_⟩
  have h0_mvip : (0 : ℝ) ∈ mvipSolSet (prefNormalCone completeNonTransCounterexampleRel) univ := by
    rw [← heq, prefMaximalSet_univ_completeNonTransCounterexampleRel]
    rfl
  have hle := (mem_mvipSolSet_iff.mp h0_mvip).2 1 (mem_univ 1) (-1) hyStar
  norm_num at hle

/-- Coordinatewise lift of `completeNonTransCounterexampleRel` to $\mathbb{R}^1$
(`EuclideanSpace ℝ (Fin 1)`), showing that Lemma 3.14 and Theorem 3.17 fail on $\mathbb{R}^n$
under completeness alone. -/
theorem not_lemma314_and_not_theorem317_euclideanSpace_one :
    let R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop :=
      fun p q ↦ completeNonTransCounterexampleRel (p 0) (q 0)
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let yStar₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    (∀ p q, R p q ∨ R q p) ∧
      prefMaximalSet univ R = {0} ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ prefMaximalSet univ R ∧
      p₁ ∈ univ \ prefMaximalSet univ R ∧
      yStar₁ ∈ prefNormalCone R p₁ ∧
      0 < ⟪yStar₁, (0 : EuclideanSpace ℝ (Fin 1)) - p₁⟫_ℝ ∧
      prefMaximalSet univ R ≠ mvipSolSet (prefNormalCone R) univ := by
  intro R p₁ yStar₁
  have hmax : prefMaximalSet univ R = {0} := by
    ext p; simp only [mem_prefMaximalSet_iff, mem_univ, forall_const, true_and, strictPart_iff,
      mem_singleton_iff, R]
    refine ⟨fun hp ↦ ?_, fun h q hq ↦ by
      subst h
      have h0max : (0 : ℝ) ∈ prefMaximalSet univ completeNonTransCounterexampleRel := by
        rw [prefMaximalSet_univ_completeNonTransCounterexampleRel]; rfl
      exact (mem_prefMaximalSet_iff.mp h0max).2 (q 0) (mem_univ _) hq⟩
    have hp0 : p 0 ∈ prefMaximalSet univ completeNonTransCounterexampleRel :=
      mem_prefMaximalSet_iff.mpr ⟨mem_univ _, fun y _ hy ↦ hp (WithLp.toLp 2 (fun _ ↦ y)) hy⟩
    rw [prefMaximalSet_univ_completeNonTransCounterexampleRel, mem_singleton_iff] at hp0
    ext i; fin_cases i; exact hp0
  have hyStar : yStar₁ ∈ prefNormalCone R p₁ := fun q hq ↦ by
    have hy1 : (-1 : ℝ) ∈ prefNormalCone completeNonTransCounterexampleRel 1 := by
      rw [prefNormalCone_completeNonTransCounterexampleRel_one, mem_Iic]; norm_num
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simpa [yStar₁, p₁] using mem_prefNormalCone_iff.mp hy1 (q 0) hq
  have h1_not_max : p₁ ∈ univ \ prefMaximalSet univ R := by
    rw [hmax]; refine ⟨mem_univ _, fun h ↦ ?_⟩
    have h0 : p₁ 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hpos : 0 < ⟪yStar₁, (0 : EuclideanSpace ℝ (Fin 1)) - p₁⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [yStar₁, p₁]
  refine ⟨fun p q ↦ complete_completeNonTransCounterexampleRel (p 0) (q 0),
    hmax, by rw [hmax]; rfl, h1_not_max, hyStar, hpos, fun heq ↦ ?_⟩
  have h0_mvip : (0 : EuclideanSpace ℝ (Fin 1)) ∈ mvipSolSet (prefNormalCone R) univ := by
    rw [← heq, hmax]; rfl
  linarith [(mem_mvipSolSet_iff.mp h0_mvip).2 p₁ (mem_univ _) yStar₁ hyStar]

/-- Remark 3.18 (1a): If $\mathscr{ME}_\succeq(E)$ has at least two elements, then
$\mathrm{MVIP}(N, E)$ must be empty. -/
theorem mvipSolSet_eq_empty_of_prefMaximalSet_nontrivial
    {R : E → E → Prop} (hnt : (prefMaximalSet univ R).Nontrivial) :
    mvipSolSet (prefNormalCone R) univ = ∅ := by
  by_contra hne
  obtain ⟨xHat, h1, _⟩ :=
    prefMaximalSet_eq_mvipSolSet_eq_singleton hnt.nonempty (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  rw [h1, mem_singleton_iff] at ha hb; exact hab (ha.trans hb.symm)

/-- Remark 3.18 (1b): If $\mathrm{MVIP}(N, E)$ has at least two elements, then
$\mathscr{ME}_\succeq(E)$ must be empty. -/
theorem prefMaximalSet_eq_empty_of_mvipSolSet_nontrivial
    {R : E → E → Prop} (hnt : (mvipSolSet (prefNormalCone R) univ).Nontrivial) :
    prefMaximalSet univ R = ∅ := by
  by_contra hne
  obtain ⟨xHat, _, h2⟩ :=
    prefMaximalSet_eq_mvipSolSet_eq_singleton (nonempty_iff_ne_empty.mpr hne) hnt.nonempty
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  rw [h2, mem_singleton_iff] at ha hb; exact hab (ha.trans hb.symm)

/-- Remark 3.18 (2): Example 3.15 shows that completeness cannot be dropped in Theorem 3.17:
$\mathscr{ME}_\succeq(\mathbb{R}) = \{0\}$ is a singleton while
$\mathrm{MVIP}(N, \mathbb{R}) = \emptyset$. -/
theorem not_complete_and_prefMaximalSet_ne_mvipSolSet_example315Rel :
    (¬ ∀ x y : ℝ, example315Rel x y ∨ example315Rel y x) ∧
      prefMaximalSet univ example315Rel = {0} ∧
      mvipSolSet (prefNormalCone example315Rel) univ = ∅ :=
  ⟨not_complete_example315Rel, prefMaximalSet_univ_example315Rel,
    mvipSolSet_prefNormalCone_example315Rel⟩

/-- Remark 3.18 (3): In a proper metric/normed space $E$, if $R$ has the finite intersection
property on $X$, $\bigcap_{x \in X} U_{R, X}(x) = \bigcap_{x \in X} \overline{U_{R, X}(x)}$, and
$U_{R, X}(x_0)$ is bounded for some $x_0 \in X$, then $\mathscr{M}_\succeq(X) \ne \emptyset$. -/
theorem exists_mem_prefMaximaSet_of_hasFIPOn_of_isBounded
    {V : Type*} [PseudoMetricSpace V] [ProperSpace V] {X : Set V} {R : V → V → Prop}
    (hfip : HasFIPOn X R)
    (hinter : (⋂ x ∈ X, upperContourSetOn X R x) = ⋂ x ∈ X, closure (upperContourSetOn X R x))
    (hbdd : ∃ x₀ ∈ X, Bornology.IsBounded (upperContourSetOn X R x₀)) :
    (prefMaximaSet X R).Nonempty := by
  classical
  obtain ⟨x₀, hx₀, hbdd₀⟩ := hbdd
  let t : X → Set V := fun x ↦ closure (upperContourSetOn X R x.1)
  have hst : ∀ u : Finset X, (closure (upperContourSetOn X R x₀) ∩ ⋂ x ∈ u, t x).Nonempty := by
    intro u
    let F : Finset V := insert x₀ (u.image Subtype.val)
    have hFX : (↑F : Set V) ⊆ X := fun y hy ↦ by
      rw [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with rfl | ⟨x, _, rfl⟩
      · exact hx₀
      · exact x.2
    obtain ⟨z, _, hzF⟩ := (hasFIPOn_iff_finset_inter_nonempty ⟨x₀, hx₀⟩).mp hfip F hFX
    exact ⟨z, subset_closure (mem_iInter₂.mp hzF x₀ (Finset.mem_insert_self _ _)),
      mem_iInter₂.mpr fun x hx ↦ subset_closure (mem_iInter₂.mp hzF x.1
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))⟩
  obtain ⟨z, _, hz_iInter⟩ := hbdd₀.isCompact_closure.inter_iInter_nonempty t
    (fun _ ↦ isClosed_closure) hst
  have hz_U : z ∈ ⋂ x ∈ X, upperContourSetOn X R x :=
    hinter ▸ mem_iInter₂.mpr fun x hx ↦ mem_iInter.mp hz_iInter ⟨x, hx⟩
  rw [prefMaximaSet_eq_biInter_upperContourSetOn_inter]
  exact ⟨z, hz_U, (mem_upperContourSetOn_iff.mp (mem_iInter₂.mp hz_U x₀ hx₀)).1⟩

/-- Remark 3.18 (3, maximal elements): Under the hypotheses of Remark 3.18 (3) (note that
completeness on $X$ already implies $\mathscr{M}_\succeq(X) = \mathscr{ME}_\succeq(X)$),
$\mathscr{ME}_\succeq(X)$ is non-empty. -/
theorem exists_mem_prefMaximalSet_of_hasFIPOn_of_isBounded
    {V : Type*} [PseudoMetricSpace V] [ProperSpace V] {X : Set V} {R : V → V → Prop}
    (hcomp : ∀ x ∈ X, ∀ y ∈ X, R x y ∨ R y x) (hfip : HasFIPOn X R)
    (hinter : (⋂ x ∈ X, upperContourSetOn X R x) = ⋂ x ∈ X, closure (upperContourSetOn X R x))
    (hbdd : ∃ x₀ ∈ X, Bornology.IsBounded (upperContourSetOn X R x₀)) :
    (prefMaximalSet X R).Nonempty := by
  rw [← prefMaximaSet_eq_prefMaximalSet_of_complete hcomp]
  exact exists_mem_prefMaximaSet_of_hasFIPOn_of_isBounded hfip hinter hbdd

/-- Non-degenerate witness for Theorem 3.12 (`exists_mem_prefMaximalSet_euclideanSpace`) on the
closed unit disk in $\mathbb{R}^2$ under $p \succeq q \iff q_0 \le p_0$. -/
theorem exists_nondegenerate_prefMaximalSet_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop := fun p q ↦ q 0 ≤ p 0
    X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ IsContinuousRel R ∧ IsStrictConvexPreferenceRel R ∧
      (strictUpperContourSet R 0).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ X \ prefMaximalSet X R ∧
      (prefMaximalSet X R).Nonempty := by
  intro X R
  have hst : ∀ p q, StrictPart R q p ↔ p 0 < q 0 := fun p q ↦ by
    simp only [strictPart_iff, R, not_le]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  have hcont : IsContinuousRel R := ⟨fun p ↦ by
    simpa only [strictLowerContourSet, hst] using
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const, fun p ↦ by
    simpa only [strictUpperContourSet, hst] using
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)⟩
  have hconv : IsStrictConvexPreferenceRel R := fun p y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    simp only [mem_strictUpperContourSet_iff, hst] at hy₁ hy₂ ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hp : p 0 = a * p 0 + b * p 0 := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [show b = 1 by linarith]; linarith
    · linarith [mul_lt_mul_of_pos_left hy₁ ha', mul_le_mul_of_nonneg_left hy₂.le hb]
  have he1 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ X := by
    simp [X, Metric.mem_closedBall, EuclideanSpace.norm_eq]
  have h01 : StrictPart R !₂[(1 : ℝ), 0] 0 := (hst 0 !₂[1, 0]).mpr (by simp)
  exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
    convex_closedBall 0 1, hcont, hconv, ⟨!₂[1, 0], mem_strictUpperContourSet_iff.mpr h01⟩,
    ⟨Metric.mem_closedBall_self zero_le_one, fun h ↦ (mem_prefMaximalSet_iff.mp h).2 _ he1 h01⟩,
    exists_mem_prefMaximalSet_euclideanSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (isCompact_closedBall 0 1) (convex_closedBall 0 1) hcont hconv⟩

/-- Non-degenerate witness for Theorem 3.17
(`prefMaximalSet_eq_singleton_iff_eq_mvipSolSet_euclideanSpace`) on $\mathbb{R}^1$ under
$p \succeq q \iff p_0^2 \le q_0^2$. -/
theorem exists_nondegenerate_uniqueness_mvip_witness :
    let R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop :=
      fun p q ↦ p 0 ^ 2 ≤ q 0 ^ 2
    IsPreferenceRel R ∧ prefMaximalSet univ R = {0} ∧
      (strictUpperContourSet R !₂[(1 : ℝ)]).Nonempty ∧
      prefMaximalSet univ R = mvipSolSet (prefNormalCone R) univ := by
  intro R
  have hR : IsPreferenceRel R := ⟨fun p q ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩
  have hmax : prefMaximalSet univ R = {0} := by
    ext p; simp only [mem_prefMaximalSet_iff, mem_univ, forall_const, true_and, strictPart_iff,
      R, not_le, mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h q hq ↦ by
      subst h; simp only [PiLp.zero_apply] at hq; nlinarith [sq_nonneg (q 0)]⟩
    ext i; fin_cases i; by_contra h0
    have hpos : 0 < p 0 ^ 2 := sq_pos_of_ne_zero h0
    exact hp 0 ⟨by simpa using hpos.le, by simpa using hpos⟩
  have hU1 : (strictUpperContourSet R !₂[(1 : ℝ)]).Nonempty :=
    ⟨0, mem_strictUpperContourSet_iff.mpr (strictPart_iff.mpr ⟨by simp [R], by simp [R]⟩)⟩
  exact ⟨hR, hmax, hU1, (prefMaximalSet_eq_singleton_iff_eq_mvipSolSet_euclideanSpace hR
    ⟨0, hmax ▸ mem_singleton 0⟩).mp ⟨0, hmax⟩⟩

end UniquenessResults

end Papers.arxiv_2301_12329

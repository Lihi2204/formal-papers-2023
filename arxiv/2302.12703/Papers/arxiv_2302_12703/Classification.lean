module

public import Papers.arxiv_2302_12703.ReflexiveCharacterization
public import Mathlib.Order.Sublattice

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Classification of Discrete Polymatroids with Reflexive Independence Polytopes

Proves the structural properties of `closedInseparable P` when `independencePolytope P` is
reflexive up to shift and establishes the unique constructive correspondence from bounded
sublattices of `Finset (Fin d)` to discrete polymatroids with reflexive independence polytopes.

## Main declarations

- `Papers.arxiv_2302_12703.IsBoundedSublattice`: sublattices of `Finset (Fin d)` containing both
  `∅` and `Finset.univ`.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid.biUnion_closedInseparable_eq_univ`,
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.three_smul_single_mem_independencePolytope`,
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.ratio_smul_indVec_mem_independencePolytope`,
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid`
  `.groundRank_gt_card_add_one_of_notMem_closedInseparable`:
  ground-set covering, explicit interior-ray / rational-point witnesses, and strict rank lower bound
  `X.card + 1 < groundRank P X` outside `closedInseparable P`.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid.infClosed_insert_empty_closedInseparable`,
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.closedInseparable_inter_mem_of_inter_nonempty`,
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.closedInseparable_union_mem_of_inter_nonempty`,
  `Papers.arxiv_2302_12703.IsDiscretePolymatroid.isBoundedSublattice_closedInseparable_iff`:
  unconditional intersection closure, unconditional overlapping union closure, and the necessary and
  sufficient disjoint-rank-subadditivity criterion for `insert ∅ (closedInseparable P)` to form a
  bounded sublattice.
- `Papers.arxiv_2302_12703.sublatticeClosure`, `Papers.arxiv_2302_12703.sublatticeRank`,
  `Papers.arxiv_2302_12703.isLeast_sublatticeRank`, `Papers.arxiv_2302_12703.ofSublattice`,
  `Papers.arxiv_2302_12703.existsUnique_discretePolymatroid_of_boundedSublattice`, and
  `Papers.arxiv_2302_12703.existsUnique_discretePolymatroid_closedInseparable_eq_sdiff`:
  unique recovery of a discrete polymatroid with reflexive independence polytope from any bounded
  sublattice `L` of `Finset (Fin d)`.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, line 300, Theorem
   parts `(a)` and `(b)` at lines 302–307, proof at lines 309–366 including
  Equation  at lines 333–340), together with J. Herzog and T. Hibi, *Discrete
  polymatroids*, J. Algebraic Combin. 16 (2002), 239–268 (Theorem 9.1).

## Formalization Notes

- In Theorem `(a)` (`arXiv:2302.12703v1`, lines 303–304 and 353–357), union
  closure of `closedInseparable P ∪ {∅}` fails when disjoint `A, B ∈ closedInseparable P` satisfy
  `ρ(A ∪ B) = ρ(A) + ρ(B)` (where `ρ(A ∩ B) = ρ(∅) = 0` rather than `|∅| + 1 = 1`); intersection
  closure and overlapping union closure hold unconditionally, and full bounded-sublattice closure
  holds if and only if `ρ(A ∪ B) < ρ(A) + ρ(B)` for all disjoint `A, B ∈ closedInseparable P`.
- In Theorem `(b)` (`arXiv:2302.12703v1`, line 306), a bounded sublattice `L`
  contains `∅` by definition (line 300), whereas `∅ ∉ closedInseparable P`; the unique constructed
  discrete polymatroid satisfies `insert ∅ (closedInseparable P) = L` (equivalently
  `closedInseparable P = L \ {∅}`). See `README.md#formalization-notes` and
  `Papers.arxiv_2302_12703.Counterexamples`.
-/

public section

namespace Papers.arxiv_2302_12703

open Set Finset Function
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Bounded sublattices and structural properties of `closedInseparable P` -/

section ClassificationA

/-- A sublattice `L` of `Finset (Fin d)` is bounded if `∅ ∈ L` and `Finset.univ ∈ L`. -/
def IsBoundedSublattice {d : ℕ} (L : Sublattice (Finset (Fin d))) : Prop :=
  ∅ ∈ L ∧ Finset.univ ∈ L

/-- Definitional unfolding of `IsBoundedSublattice`. -/
theorem isBoundedSublattice_def {d : ℕ} (L : Sublattice (Finset (Fin d))) :
    IsBoundedSublattice L = (∅ ∈ L ∧ Finset.univ ∈ L) := by rfl

/-- Membership characterization for `IsBoundedSublattice`. -/
@[simp, grind =] theorem isBoundedSublattice_iff {d : ℕ} {L : Sublattice (Finset (Fin d))} :
    IsBoundedSublattice L ↔ ∅ ∈ L ∧ Finset.univ ∈ L := by rfl

/-- If `independencePolytope P` is reflexive up to shift, the sets in `closedInseparable P` cover
`Finset.univ`. -/
theorem IsDiscretePolymatroid.biUnion_closedInseparable_eq_univ {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) :
    (closedInseparable P).biUnion id = Finset.univ := by
  have hunit := hP.unitVec_mem_of_isFullDimensional (isReflexiveUpToShift_iff.mp hrefl).2.1
  refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
  by_contra hi
  simp only [Finset.mem_biUnion, id_eq, not_exists, not_and] at hi
  obtain ⟨R, hR_pos, hbd⟩ := (isCompact_independencePolytope P).isBounded.exists_pos_norm_le
  let x : EuclideanSpace ℝ (Fin d) := (R + 1) • EuclideanSpace.single i (1 : ℝ)
  have hx_nn : ∀ j : Fin d, 0 ≤ x j := fun j ↦ by
    simp only [x, PiLp.smul_apply, smul_eq_mul]
    rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
    split_ifs <;> positivity
  have hx_rk : ∀ A ∈ closedInseparable P, ∑ j ∈ A, x j ≤ (groundRank P A : ℝ) := fun A hA ↦ by
    have hiA : i ∉ A := hi A hA
    have hsum0 : ∑ j ∈ A, x j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hiA (h ▸ hj)
      simp only [x, PiLp.smul_apply, smul_eq_mul]
      rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
      simp [hji]
    rw [hsum0]
    exact Nat.cast_nonneg _
  have hxP : x ∈ independencePolytope P :=
    (hP.mem_independencePolytope_iff_closedInseparable hunit).mpr ⟨hx_nn, hx_rk⟩
  have hle := hbd x hxP
  have hnorm : ‖x‖ = R + 1 := by
    simp only [x, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R + 1), PiLp.norm_single,
      norm_one, mul_one]
  linarith

/-- If `independencePolytope P` is reflexive up to shift and `{i} ∉ closedInseparable P`, then
`3 • e_i ∈ independencePolytope P`. -/
theorem IsDiscretePolymatroid.three_smul_single_mem_independencePolytope {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) {i : Fin d}
    (hi_not : ({i} : Finset (Fin d)) ∉ closedInseparable P) :
    (3 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ independencePolytope P := by
  rw [hP.mem_independencePolytope_iff_of_reflexive hrefl]
  refine ⟨fun j ↦ ?_, fun A hA ↦ ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
    split_ifs <;> norm_num
  · have hpt : ∀ j : Fin d, ((3 : ℝ) • EuclideanSpace.single i (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) j = if j = i then 3 else 0 := fun j ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_ite_eq']
    by_cases hiA : i ∈ A
    · have hne : A ≠ {i} := fun h ↦ hi_not (h ▸ hA)
      have hcard : 2 ≤ A.card := by
        have hpos : 0 < A.card := (closedInseparable_nonempty hA).card_pos
        by_contra! hlt
        have hc1 : A.card = 1 := by omega
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
        simp only [Finset.mem_singleton] at hiA
        exact hne (hiA ▸ rfl)
      simp only [hiA, ↓reduceIte]
      have hcard_r : (2 : ℝ) ≤ A.card := by exact_mod_cast hcard
      linarith
    · simp only [hiA, ↓reduceIte]
      positivity

/-- If `2 ≤ X.card` and `X ∉ closedInseparable P` in a discrete polymatroid with reflexive
independence polytope, then `(X.card / (X.card - 1)) • indVec X ∈ independencePolytope P`. -/
theorem IsDiscretePolymatroid.ratio_smul_indVec_mem_independencePolytope {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) {X : Finset (Fin d)}
    (hq : 2 ≤ X.card) (hXnot : X ∉ closedInseparable P) :
    ((X.card : ℝ) / ((X.card : ℝ) - 1)) • indVec X ∈ independencePolytope P := by
  let q : ℕ := X.card
  let r : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hr_nonneg : 0 ≤ r := div_nonneg (by positivity) hqm1_pos.le
  rw [hP.mem_independencePolytope_iff_of_reflexive hrefl]
  refine ⟨fun j ↦ ?_, fun A hA ↦ ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, indVec_apply]
    split_ifs <;> positivity
  · have hsum_eq : ∑ i ∈ A, (r • indVec X) i = ((X ∩ A).card : ℝ) * r := by
      have hterm : ∀ i ∈ A, (r • indVec X) i = if i ∈ X then r else 0 := fun i _ ↦ by
        simp [PiLp.smul_apply, smul_eq_mul, indVec_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const,
        nsmul_eq_mul]
    rw [hsum_eq]
    let k : ℕ := (X ∩ A).card
    change (k : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ≤ (A.card : ℝ) + 1
    by_cases hXA : X ⊆ A
    · have hss : X ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hXA, fun h ↦ hXnot (h ▸ hA)⟩
      have hk_eq : k = q := by dsimp [k, q]; rw [Finset.inter_eq_left.mpr hXA]
      have hcard_lt : q + 1 ≤ A.card := Finset.card_lt_card hss
      have hdiv : (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ≤ (q : ℝ) + 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hqm1_pos]
        nlinarith
      have hcard_r : (q : ℝ) + 2 ≤ (A.card : ℝ) + 1 := by
        have : (q : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hcard_lt
        linarith
      rw [hk_eq]
      exact hdiv.trans hcard_r
    · have hk_lt : k < q := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq ↦ ?_⟩)
        exact hXA (heq ▸ Finset.inter_subset_right)
      have hk_leA : k ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hdiv : (k : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ≤ (k : ℝ) + 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hqm1_pos]
        have hk_le_qm1 : (k : ℝ) ≤ (q : ℝ) - 1 := by
          have : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hk_lt
          linarith
        nlinarith
      have hk_r : (k : ℝ) + 1 ≤ (A.card : ℝ) + 1 := by
        have : (k : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hk_leA
        linarith
      exact hdiv.trans hk_r

/-- Every nonempty subset `X ∉ closedInseparable P` of a discrete polymatroid with reflexive
independence polytope satisfies `X.card + 1 < groundRank P X`. -/
theorem IsDiscretePolymatroid.groundRank_gt_card_add_one_of_notMem_closedInseparable {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) {X : Finset (Fin d)}
    (hXne : X.Nonempty) (hXnot : X ∉ closedInseparable P) :
    X.card + 1 < groundRank P X := by
  by_cases hcard1 : X.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hmem := hP.three_smul_single_mem_independencePolytope hrefl hXnot
    have hrk := (hP.mem_independencePolytope_iff.mp hmem).2 {i}
    have hpt : ((3 : ℝ) • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 3 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]; simp
    simp only [Finset.sum_singleton, hpt] at hrk
    have hrk_nat : 3 ≤ groundRank P {i} := by exact_mod_cast hrk
    simpa using (by omega : 2 < groundRank P {i})
  · have hq : 2 ≤ X.card := by have := hXne.card_pos; omega
    have hmem := hP.ratio_smul_indVec_mem_independencePolytope hrefl hq hXnot
    have hrk := (hP.mem_independencePolytope_iff.mp hmem).2 X
    have hsum : ∑ i ∈ X, (((X.card : ℝ) / ((X.card : ℝ) - 1)) • indVec X) i =
        (X.card : ℝ) * ((X.card : ℝ) / ((X.card : ℝ) - 1)) := by
      have hterm : ∀ i ∈ X, (((X.card : ℝ) / ((X.card : ℝ) - 1)) • indVec X) i =
          (X.card : ℝ) / ((X.card : ℝ) - 1) := fun i hi ↦ by
        simp [PiLp.smul_apply, smul_eq_mul, indVec_apply, hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at hrk
    have hq_r : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hq
    have hqm1_pos : (0 : ℝ) < (X.card : ℝ) - 1 := by linarith
    have hgt_r : (X.card : ℝ) + 1 < (X.card : ℝ) * ((X.card : ℝ) / ((X.card : ℝ) - 1)) := by
      rw [← mul_div_assoc, lt_div_iff₀ hqm1_pos]
      nlinarith
    have hrk_gt : ((X.card + 1 : ℕ) : ℝ) < (groundRank P X : ℝ) := by
      push_cast; linarith
    exact_mod_cast hrk_gt

/-- Unconditional closure under overlapping intersection: if `A, B ∈ closedInseparable P` overlap
(`(A ∩ B).Nonempty`), then `A ∩ B ∈ closedInseparable P`. -/
theorem IsDiscretePolymatroid.closedInseparable_inter_mem_of_inter_nonempty {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P))
    {A B : Finset (Fin d)} (hA : A ∈ closedInseparable P) (hB : B ∈ closedInseparable P)
    (hABne : (A ∩ B).Nonempty) : A ∩ B ∈ closedInseparable P := by
  have hunit := hP.unitVec_mem_of_isFullDimensional (isReflexiveUpToShift_iff.mp hrefl).2.1
  have hcond := (isReflexiveUpToShift_independencePolytope_iff hP hunit).mp hrefl
  by_contra hnot
  have hlt1 := hP.groundRank_gt_card_add_one_of_notMem_closedInseparable hrefl hABne hnot
  have hle2 := hP.card_add_one_le_groundRank_of_forall hunit
    (fun C hC ↦ (hcond C hC).ge) (Finset.Nonempty.mono (Finset.subset_union_left (s₂ := B))
      (closedInseparable_nonempty hA))
  have hsub := hP.groundRank_submod A B
  have hcard := Finset.card_inter_add_card_union A B
  rw [hcond A hA, hcond B hB] at hsub
  omega

/-- Unconditional intersection closure: whenever `independencePolytope P` is reflexive up to shift,
`insert ∅ (closedInseparable P)` is closed under binary intersection `∩`. -/
theorem IsDiscretePolymatroid.infClosed_insert_empty_closedInseparable {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) :
    InfClosed ((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) :
      Set (Finset (Fin d))) := by
  intro A hA B hB
  simp only [Finset.mem_coe, Finset.mem_insert] at hA hB ⊢
  rcases hA with rfl | hA
  · left; simp
  · rcases hB with rfl | hB
    · left; simp
    · by_cases hABne : (A ∩ B).Nonempty
      · exact Or.inr (hP.closedInseparable_inter_mem_of_inter_nonempty hrefl hA hB hABne)
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hABne

/-- Unconditional closure under overlapping union: if `A, B ∈ closedInseparable P` overlap
(`(A ∩ B).Nonempty`), then `A ∪ B ∈ closedInseparable P`. -/
theorem IsDiscretePolymatroid.closedInseparable_union_mem_of_inter_nonempty {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P))
    {A B : Finset (Fin d)} (hA : A ∈ closedInseparable P) (hB : B ∈ closedInseparable P)
    (hABne : (A ∩ B).Nonempty) : A ∪ B ∈ closedInseparable P := by
  have hunit := hP.unitVec_mem_of_isFullDimensional (isReflexiveUpToShift_iff.mp hrefl).2.1
  have hcond := (isReflexiveUpToShift_independencePolytope_iff hP hunit).mp hrefl
  by_contra hnot
  have hlt1 := hP.groundRank_gt_card_add_one_of_notMem_closedInseparable hrefl
    (Finset.Nonempty.mono (Finset.subset_union_left (s₂ := B)) (closedInseparable_nonempty hA)) hnot
  have hle2 := hP.card_add_one_le_groundRank_of_forall hunit
    (fun C hC ↦ (hcond C hC).ge) hABne
  have hsub := hP.groundRank_submod A B
  have hcard := Finset.card_inter_add_card_union A B
  rw [hcond A hA, hcond B hB] at hsub
  omega

/-- Exact criterion characterizing when `insert ∅ (closedInseparable P)` forms a bounded sublattice
of `Finset (Fin d)` for a discrete polymatroid with reflexive independence polytope: it holds if
and only if every disjoint pair `A, B ∈ closedInseparable P` satisfies
`groundRank P (A ∪ B) < groundRank P A + groundRank P B`. -/
theorem IsDiscretePolymatroid.isBoundedSublattice_closedInseparable_iff {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) :
    (∃ L : Sublattice (Finset (Fin d)),
        (L : Set (Finset (Fin d))) =
          ((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) : Set (Finset (Fin d))) ∧
          IsBoundedSublattice L) ↔
      ∀ A ∈ closedInseparable P, ∀ B ∈ closedInseparable P,
        Disjoint A B → groundRank P (A ∪ B) < groundRank P A + groundRank P B := by
  have hunit := hP.unitVec_mem_of_isFullDimensional (isReflexiveUpToShift_iff.mp hrefl).2.1
  have hcond := (isReflexiveUpToShift_independencePolytope_iff hP hunit).mp hrefl
  constructor
  · rintro ⟨L, hLcoe, _⟩ A hA B hB hdisj
    have hAL : A ∈ L := by
      rw [← SetLike.mem_coe, hLcoe, Finset.mem_coe, Finset.mem_insert]
      exact Or.inr hA
    have hBL : B ∈ L := by
      rw [← SetLike.mem_coe, hLcoe, Finset.mem_coe, Finset.mem_insert]
      exact Or.inr hB
    have hU : A ∪ B ∈ L := L.sup_mem hAL hBL
    rw [← SetLike.mem_coe, hLcoe, Finset.mem_coe, Finset.mem_insert] at hU
    rcases hU with h_empty | hU_in
    · have hne := (closedInseparable_nonempty hA).mono (Finset.subset_union_left (s₂ := B))
      rw [h_empty] at hne
      simp at hne
    · exact (isRhoInseparable_iff.mp (mem_closedInseparable_iff.mp hU_in).2).2 A B
        (closedInseparable_nonempty hA) (closedInseparable_nonempty hB) hdisj rfl
  · intro hdisj_lt
    have hsup : SupClosed ((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) :
        Set (Finset (Fin d))) := by
      intro A hA B hB
      simp only [Finset.mem_coe, Finset.mem_insert] at hA hB ⊢
      rcases hA with rfl | hA
      · simpa using hB
      · rcases hB with rfl | hB
        · simpa using Or.inr hA
        · right
          by_cases hABne : (A ∩ B).Nonempty
          · exact hP.closedInseparable_union_mem_of_inter_nonempty hrefl hA hB hABne
          · rw [Finset.not_nonempty_iff_eq_empty] at hABne
            have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hABne
            have hlt := hdisj_lt A hA B hB hdisj
            by_contra hnot
            have hgt := hP.groundRank_gt_card_add_one_of_notMem_closedInseparable hrefl
              ((closedInseparable_nonempty hA).mono Finset.subset_union_left) hnot
            have hcard := Finset.card_union_of_disjoint hdisj
            rw [hcond A hA, hcond B hB] at hlt
            omega
    have hinf := hP.infClosed_insert_empty_closedInseparable hrefl
    let L : Sublattice (Finset (Fin d)) := ⟨_, hsup, hinf⟩
    refine ⟨L, rfl, isBoundedSublattice_iff.mpr ⟨?_, ?_⟩⟩
    · simp [L]
    · by_cases hd0 : d = 0
      · subst hd0
        have huniv_eq : (Finset.univ : Finset (Fin 0)) = ∅ := by ext i; exact Fin.elim0 i
        rw [huniv_eq]
        simp [L]
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        have hbi := hP.biUnion_closedInseparable_eq_univ hrefl
        have hAc_ne : (closedInseparable P).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.biUnion_empty] at hbi
          have hne_u : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
          exact hne_u.ne_empty hbi.symm
        have hbi_mem : ∀ F : Finset (Finset (Fin d)), F.Nonempty → F ⊆ closedInseparable P →
            F.biUnion id ∈ closedInseparable P := by
          intro F
          induction F using Finset.induction_on with
          | empty => intro hne; simp at hne
          | @insert A F' hAF' ih =>
            intro _ hsub
            rw [Finset.biUnion_insert]
            rcases F'.eq_empty_or_nonempty with rfl | hF'ne
            · simpa using hsub (Finset.mem_insert_self A ∅)
            · have hA_in := hsub (Finset.mem_insert_self A F')
              have hF'_in := ih hF'ne fun B hB ↦ hsub (Finset.mem_insert_of_mem hB)
              have hAL : A ∈ L := show A ∈ insert ∅ (closedInseparable P) from
                Finset.mem_insert_of_mem hA_in
              have hF'L : F'.biUnion id ∈ L := show F'.biUnion id ∈ insert ∅ (closedInseparable P)
                from Finset.mem_insert_of_mem hF'_in
              have hU : A ∪ F'.biUnion id ∈ L := L.sup_mem hAL hF'L
              change A ∪ F'.biUnion id ∈ insert ∅ (closedInseparable P) at hU
              rcases Finset.mem_insert.mp hU with hemp | hmem
              · have hne := (closedInseparable_nonempty hA_in).mono
                  (Finset.subset_union_left (s₂ := F'.biUnion id))
                rw [hemp] at hne
                simp at hne
              · exact hmem
        have huniv_in := hbi_mem (closedInseparable P) hAc_ne Finset.Subset.rfl
        rw [hbi] at huniv_in
        exact Finset.mem_insert_of_mem huniv_in

/-- For `0 < d`, `Finset.univ ∈ closedInseparable P` iff `toPolymatroid hP` is connected. -/
theorem IsDiscretePolymatroid.univ_mem_closedInseparable_iff_connected {d : ℕ} [NeZero d]
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P) :
    Finset.univ ∈ closedInseparable P ↔ (toPolymatroid hP).Connected := by
  rw [mem_closedInseparable_iff, Polymatroid.connected_iff_forall_r_lt_rk_add_rk_compl]
  have huniv_cl : IsRhoClosed P Finset.univ :=
    isRhoClosed_iff.mpr ⟨Finset.univ_nonempty, fun i hi ↦ (hi (Finset.mem_univ i)).elim⟩
  simp only [huniv_cl, true_and, isRhoInseparable_def, Finset.univ_nonempty,
    toPolymatroid_ground, Polymatroid.r_def]
  have huniv : (Set.univ : Set (Fin d)) = ((Finset.univ : Finset (Fin d)) : Set (Fin d)) := by
    ext i; simp
  constructor
  · intro h X _ hXne hXtop
    let Xf : Finset (Fin d) := X.toFinite.toFinset
    have hXf_coe : (Xf : Set (Fin d)) = X := Set.Finite.coe_toFinset _
    have hXfc_coe : ((Finset.univ \ Xf : Finset (Fin d)) : Set (Fin d)) = Set.univ \ X := by
      ext i; simp [Xf]
    rw [← hXfc_coe, ← hXf_coe, huniv, toPolymatroid_rk, toPolymatroid_rk, toPolymatroid_rk]
    have hXf_ne : Xf.Nonempty := by rwa [← Finset.coe_nonempty, hXf_coe]
    have hXfc_ne : (Finset.univ \ Xf).Nonempty := by
      rw [← Finset.coe_nonempty, hXfc_coe]
      exact Set.nonempty_iff_ne_empty.mpr fun h ↦ hXtop (Set.Subset.antisymm (Set.subset_univ X)
        fun i _ ↦ by
          by_contra hi
          have : i ∈ Set.univ \ X := ⟨Set.mem_univ i, hi⟩
          rw [h] at this; simp at this)
    have hunion : Xf ∪ (Finset.univ \ Xf) = Finset.univ := by ext i; simp
    exact h Xf (Finset.univ \ Xf) hXf_ne hXfc_ne disjoint_sdiff_self_right hunion
  · intro h A₁ A₂ hA₁ne hA₂ne hdisj hunion
    have hA₂_eq : (Finset.univ \ A₁ : Finset (Fin d)) = A₂ := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hi₁
        have hiU : i ∈ A₁ ∪ A₂ := hunion ▸ Finset.mem_univ i
        exact (Finset.mem_union.mp hiU).resolve_left hi₁
      · intro hi₂ hi₁
        exact Finset.disjoint_left.mp hdisj hi₁ hi₂
    have hA₁top : (A₁ : Set (Fin d)) ≠ Set.univ := fun heq ↦ by
      obtain ⟨j, hj₂⟩ := hA₂ne
      have hj₁ : j ∈ A₁ := by rw [← Finset.mem_coe, heq]; exact Set.mem_univ j
      exact Finset.disjoint_left.mp hdisj hj₁ hj₂
    have hlt := h (A₁ : Set (Fin d)) (Set.subset_univ _) hA₁ne hA₁top
    have hcompl_eq : ((Finset.univ \ A₁ : Finset (Fin d)) : Set (Fin d)) =
        Set.univ \ (A₁ : Set (Fin d)) := by
      ext i; simp
    rw [← hcompl_eq, hA₂_eq, huniv, toPolymatroid_rk, toPolymatroid_rk, toPolymatroid_rk] at hlt
    exact hlt

end ClassificationA

/-! ### 2. Unique discrete polymatroid from a bounded sublattice -/

section ClassificationB

/-- Smallest element of a bounded sublattice `L` containing `X`. -/
noncomputable def sublatticeClosure {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X : Finset (Fin d)) : Finset (Fin d) := by
  classical
  exact (Finset.univ.filter fun A : Finset (Fin d) ↦ A ∈ L ∧ X ⊆ A).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isBoundedSublattice_iff.mp hL).2, Finset.subset_univ X⟩⟩ id

/-- `sublatticeClosure L hL X` belongs to `L`. -/
theorem sublatticeClosure_mem {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X : Finset (Fin d)) : sublatticeClosure L hL X ∈ L := by
  classical
  have aux : ∀ s : Finset (Finset (Fin d)), ∀ hs : s.Nonempty,
      (∀ A ∈ s, A ∈ L) → s.inf' hs id ∈ L := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; simp at hs
    | @insert A s hAs ih =>
      intro _ hsub
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simpa using hsub A (Finset.mem_insert_self A ∅)
      · rw [Finset.inf'_insert hsne]
        exact L.inf_mem (hsub A (Finset.mem_insert_self A s))
          (ih hsne fun B hB ↦ hsub B (Finset.mem_insert_of_mem hB))
  dsimp only [sublatticeClosure]
  refine aux _ _ fun A hA ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
  exact hA.1

/-- `X ⊆ sublatticeClosure L hL X`. -/
theorem subset_sublatticeClosure {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X : Finset (Fin d)) : X ⊆ sublatticeClosure L hL X := by
  classical
  dsimp only [sublatticeClosure]
  refine Finset.le_inf' _ _ fun A hA ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
  exact hA.2

/-- If `A ∈ L` and `X ⊆ A`, then `sublatticeClosure L hL X ⊆ A`. -/
theorem sublatticeClosure_le {d : ℕ} {L : Sublattice (Finset (Fin d))}
    (hL : IsBoundedSublattice L) {X A : Finset (Fin d)} (hAL : A ∈ L) (hXA : X ⊆ A) :
    sublatticeClosure L hL X ⊆ A := by
  classical
  dsimp only [sublatticeClosure]
  refine Finset.inf'_le id ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAL, hXA⟩

/-- For `A ∈ L`, `sublatticeClosure L hL A = A`. -/
theorem sublatticeClosure_eq_self {d : ℕ} {L : Sublattice (Finset (Fin d))}
    (hL : IsBoundedSublattice L) {A : Finset (Fin d)} (hAL : A ∈ L) :
    sublatticeClosure L hL A = A :=
  Finset.Subset.antisymm (sublatticeClosure_le hL hAL Finset.Subset.rfl)
    (subset_sublatticeClosure L hL A)

/-- Monotonicity of `sublatticeClosure`. -/
theorem sublatticeClosure_mono {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) {X Y : Finset (Fin d)} (hXY : X ⊆ Y) :
    sublatticeClosure L hL X ⊆ sublatticeClosure L hL Y :=
  sublatticeClosure_le hL (sublatticeClosure_mem L hL Y)
    (hXY.trans (subset_sublatticeClosure L hL Y))

/-- Submodular rank function `sublatticeRank L hL X = min { |A| + 1 : X ⊆ A, A ∈ L }` for nonempty
`X` and `0` at `∅`. -/
noncomputable def sublatticeRank {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X : Finset (Fin d)) : ℕ :=
  if X = ∅ then 0 else (sublatticeClosure L hL X).card + 1

/-- Definitional unfolding of `sublatticeRank`. -/
theorem sublatticeRank_def {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X : Finset (Fin d)) :
    sublatticeRank L hL X = if X = ∅ then 0 else (sublatticeClosure L hL X).card + 1 := by rfl

/-- `sublatticeRank L hL ∅ = 0`. -/
@[simp, grind =] theorem sublatticeRank_empty {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) : sublatticeRank L hL ∅ = 0 := by simp [sublatticeRank]

/-- On nonempty sets `X`, `sublatticeRank L hL X = (sublatticeClosure L hL X).card + 1`. -/
theorem sublatticeRank_of_nonempty {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) {X : Finset (Fin d)} (hXne : X.Nonempty) :
    sublatticeRank L hL X = (sublatticeClosure L hL X).card + 1 := by
  simp only [sublatticeRank, hXne.ne_empty, ↓reduceIte]

/-- On nonempty sets `X`, `sublatticeRank L hL X` is the exact minimum of `A.card + 1` over all
`A ∈ L` containing `X` (`main.tex`, line 363). -/
theorem isLeast_sublatticeRank {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) {X : Finset (Fin d)} (hXne : X.Nonempty) :
    IsLeast {n : ℕ | ∃ A ∈ L, X ⊆ A ∧ n = A.card + 1} (sublatticeRank L hL X) := by
  refine ⟨⟨sublatticeClosure L hL X, sublatticeClosure_mem L hL X,
    subset_sublatticeClosure L hL X, sublatticeRank_of_nonempty L hL hXne⟩, ?_⟩
  rintro n ⟨A, hAL, hXA, rfl⟩
  rw [sublatticeRank_of_nonempty L hL hXne]
  exact Nat.succ_le_succ (Finset.card_le_card (sublatticeClosure_le hL hAL hXA))

/-- Monotonicity of `sublatticeRank`. -/
theorem sublatticeRank_mono {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) {X Y : Finset (Fin d)} (hXY : X ⊆ Y) :
    sublatticeRank L hL X ≤ sublatticeRank L hL Y := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  · have hYne : Y.Nonempty := hXne.mono hXY
    rw [sublatticeRank_of_nonempty L hL hXne, sublatticeRank_of_nonempty L hL hYne]
    exact Nat.succ_le_succ (Finset.card_le_card (sublatticeClosure_mono L hL hXY))

/-- Submodularity of `sublatticeRank` on `Finset (Fin d)`. -/
theorem sublatticeRank_submod {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X Y : Finset (Fin d)) :
    sublatticeRank L hL (X ∩ Y) + sublatticeRank L hL (X ∪ Y) ≤
      sublatticeRank L hL X + sublatticeRank L hL Y := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  · rcases Y.eq_empty_or_nonempty with rfl | hYne
    · simp
    · let MX := sublatticeClosure L hL X
      let MY := sublatticeClosure L hL Y
      have hMX_mem : MX ∈ L := sublatticeClosure_mem L hL X
      have hMY_mem : MY ∈ L := sublatticeClosure_mem L hL Y
      have hU_mem : MX ∪ MY ∈ L := L.sup_mem hMX_mem hMY_mem
      have hU_sub : X ∪ Y ⊆ MX ∪ MY := Finset.union_subset_union
        (subset_sublatticeClosure L hL X) (subset_sublatticeClosure L hL Y)
      have hU_le : sublatticeRank L hL (X ∪ Y) ≤ (MX ∪ MY).card + 1 := by
        rw [sublatticeRank_of_nonempty L hL (Finset.Nonempty.mono Finset.subset_union_left hXne)]
        exact Nat.succ_le_succ (Finset.card_le_card (sublatticeClosure_le hL hU_mem hU_sub))
      rw [sublatticeRank_of_nonempty L hL hXne, sublatticeRank_of_nonempty L hL hYne]
      rcases (X ∩ Y).eq_empty_or_nonempty with hIemp | hIne
      · rw [hIemp, sublatticeRank_empty, zero_add]
        have hcardU := Finset.card_union_le MX MY
        dsimp only [MX, MY] at hU_le hcardU
        omega
      · have hI_mem : MX ∩ MY ∈ L := L.inf_mem hMX_mem hMY_mem
        have hI_sub : X ∩ Y ⊆ MX ∩ MY := Finset.inter_subset_inter
          (subset_sublatticeClosure L hL X) (subset_sublatticeClosure L hL Y)
        have hI_le : sublatticeRank L hL (X ∩ Y) ≤ (MX ∩ MY).card + 1 := by
          rw [sublatticeRank_of_nonempty L hL hIne]
          exact Nat.succ_le_succ (Finset.card_le_card (sublatticeClosure_le hL hI_mem hI_sub))
        have hcard := Finset.card_inter_add_card_union MX MY
        dsimp only [MX, MY] at hU_le hI_le hcard
        omega

/-- Polymatroid associated to a bounded sublattice `L` via `sublatticeRank L hL`. -/
noncomputable def ofSublatticePolymatroid {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) : Polymatroid (Fin d) := by
  classical
  exact Polymatroid.ofSetRank Set.univ Set.finite_univ
    (fun S ↦ sublatticeRank L hL S.toFinite.toFinset)
    (by
      have he : (∅ : Set (Fin d)).toFinite.toFinset = ∅ := by ext; simp
      rw [he, sublatticeRank_empty])
    (fun X Y hXY _ ↦ by
      refine sublatticeRank_mono L hL fun i hi ↦ ?_
      rw [Set.Finite.mem_toFinset] at hi ⊢; exact hXY hi)
    (fun X Y _ _ ↦ by
      have h1 : (X ∩ Y).toFinite.toFinset = X.toFinite.toFinset ∩ Y.toFinite.toFinset := by
        ext; simp
      have h2 : (X ∪ Y).toFinite.toFinset = X.toFinite.toFinset ∪ Y.toFinite.toFinset := by
        ext; simp
      rw [h1, h2]
      exact sublatticeRank_submod L hL _ _)

/-- Discrete polymatroid constructed from a bounded sublattice `L` of `Finset (Fin d)`. -/
noncomputable def ofSublattice {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) : Finset (Fin d → ℕ) :=
  ofPolymatroid (ofSublatticePolymatroid L hL)

/-- `ofSublattice L hL` is a discrete polymatroid. -/
theorem isDiscretePolymatroid_ofSublattice {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) : IsDiscretePolymatroid (ofSublattice L hL) := by
  exact isDiscretePolymatroid_ofPolymatroid _ (by simp [ofSublatticePolymatroid])

/-- Ground rank of `ofSublattice L hL` equals `sublatticeRank L hL`. -/
@[simp, grind =] theorem groundRank_ofSublattice {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (X : Finset (Fin d)) :
    groundRank (ofSublattice L hL) X = sublatticeRank L hL X := by
  rw [ofSublattice, groundRank_ofPolymatroid _ (by simp [ofSublatticePolymatroid]),
    ofSublatticePolymatroid, Polymatroid.ofSetRank_rk]
  simp only [Set.inter_univ]
  congr 1; ext i; simp

/-- Every unit vector `unitVec d i` belongs to `ofSublattice L hL`. -/
theorem unitVec_mem_ofSublattice {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) (i : Fin d) : unitVec d i ∈ ofSublattice L hL := by
  refine (isDiscretePolymatroid_ofSublattice L hL).mem_of_forall_sum_le_groundRank fun X ↦ ?_
  rw [groundRank_ofSublattice]
  by_cases hiX : i ∈ X
  · have hXne : X.Nonempty := ⟨i, hiX⟩
    rw [sublatticeRank_of_nonempty L hL hXne]
    simp only [unitVec_apply, Finset.sum_ite_eq', hiX, ↓reduceIte]
    omega
  · simp [unitVec_apply, hiX]

/-- Exact characterization of `closedInseparable (ofSublattice L hL)`:
`A ∈ closedInseparable (ofSublattice L hL)` if and only if `A.Nonempty ∧ A ∈ L`. -/
theorem closedInseparable_ofSublattice {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) {A : Finset (Fin d)} :
    A ∈ closedInseparable (ofSublattice L hL) ↔ A.Nonempty ∧ A ∈ L := by
  rw [mem_closedInseparable_iff]
  constructor
  · rintro ⟨hAcl, _⟩
    have hAne := (isRhoClosed_iff.mp hAcl).1
    refine ⟨hAne, ?_⟩
    by_contra hnotL
    let M := sublatticeClosure L hL A
    have hAM : A ⊆ M := subset_sublatticeClosure L hL A
    have hne : A ≠ M := fun h ↦ hnotL (h ▸ sublatticeClosure_mem L hL A)
    have hlt := (isRhoClosed_iff_ssubset _ A).mp hAcl |>.2 M
      (Finset.ssubset_iff_subset_ne.mpr ⟨hAM, hne⟩)
    rw [groundRank_ofSublattice, groundRank_ofSublattice,
      sublatticeRank_of_nonempty L hL hAne,
      sublatticeRank_of_nonempty L hL (hAne.mono hAM)] at hlt
    dsimp only [M] at hlt
    rw [sublatticeClosure_eq_self hL (sublatticeClosure_mem L hL A)] at hlt
    omega
  · rintro ⟨hAne, hAL⟩
    refine ⟨isRhoClosed_iff.mpr ⟨hAne, fun i hiA ↦ ?_⟩,
      isRhoInseparable_iff.mpr ⟨hAne, fun A₁ A₂ hA₁ne hA₂ne hdisj hunion ↦ ?_⟩⟩
    · rw [groundRank_ofSublattice, groundRank_ofSublattice, sublatticeRank_of_nonempty L hL hAne,
        sublatticeRank_of_nonempty L hL (Finset.insert_nonempty i A),
        sublatticeClosure_eq_self hL hAL]
      have hss : A ⊂ sublatticeClosure L hL (insert i A) :=
        (Finset.ssubset_insert hiA).trans_le (subset_sublatticeClosure L hL (insert i A))
      exact Nat.succ_lt_succ (Finset.card_lt_card hss)
    · rw [groundRank_ofSublattice, groundRank_ofSublattice, groundRank_ofSublattice,
        sublatticeRank_of_nonempty L hL hAne, sublatticeRank_of_nonempty L hL hA₁ne,
        sublatticeRank_of_nonempty L hL hA₂ne, sublatticeClosure_eq_self hL hAL]
      have hM₁ : sublatticeClosure L hL A₁ ⊆ A :=
        sublatticeClosure_le hL hAL (hunion ▸ Finset.subset_union_left)
      have hM₂ : sublatticeClosure L hL A₂ ⊆ A :=
        sublatticeClosure_le hL hAL (hunion ▸ Finset.subset_union_right)
      have hunionM : sublatticeClosure L hL A₁ ∪ sublatticeClosure L hL A₂ = A := by
        refine Finset.Subset.antisymm (Finset.union_subset hM₁ hM₂) ?_
        rw [← hunion]
        exact Finset.union_subset_union (subset_sublatticeClosure L hL A₁)
          (subset_sublatticeClosure L hL A₂)
      have hcard := Finset.card_union_le (sublatticeClosure L hL A₁) (sublatticeClosure L hL A₂)
      rw [hunionM] at hcard
      omega

/-- The independence polytope of `ofSublattice L hL` is reflexive up to shift. -/
theorem isReflexiveUpToShift_ofSublattice {d : ℕ} (L : Sublattice (Finset (Fin d)))
    (hL : IsBoundedSublattice L) :
    IsReflexiveUpToShift (independencePolytope (ofSublattice L hL)) := by
  rw [isReflexiveUpToShift_independencePolytope_iff (isDiscretePolymatroid_ofSublattice L hL)
    (unitVec_mem_ofSublattice L hL)]
  intro A hA
  obtain ⟨hAne, hAL⟩ := (closedInseparable_ofSublattice L hL).mp hA
  rw [groundRank_ofSublattice, sublatticeRank_of_nonempty L hL hAne,
    sublatticeClosure_eq_self hL hAL]

/-- Unique existence from a bounded sublattice: for any bounded sublattice `L` of `Finset (Fin d)`,
there exists a unique discrete polymatroid `P` such that `independencePolytope P` is reflexive up
to shift and `insert ∅ (closedInseparable P) = L`. -/
theorem existsUnique_discretePolymatroid_of_boundedSublattice {d : ℕ}
    (L : Sublattice (Finset (Fin d))) (hL : IsBoundedSublattice L) :
    ∃! P : Finset (Fin d → ℕ),
      IsDiscretePolymatroid P ∧
      IsReflexiveUpToShift (independencePolytope P) ∧
      ((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) : Set (Finset (Fin d))) =
        (L : Set (Finset (Fin d))) := by
  let P := ofSublattice L hL
  refine ⟨P, ⟨isDiscretePolymatroid_ofSublattice L hL, isReflexiveUpToShift_ofSublattice L hL,
    ?_⟩, fun P' ⟨hP', hrefl', hset'⟩ ↦ ?_⟩
  · rw [Set.ext_iff]
    intro A
    simp only [Finset.mem_insert, SetLike.mem_coe]
    dsimp only [P]
    rw [closedInseparable_ofSublattice L hL]
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp [(isBoundedSublattice_iff.mp hL).1]
    · simp [hAne, hAne.ne_empty]
  · have hunit : ∀ i : Fin d, unitVec d i ∈ P := unitVec_mem_ofSublattice L hL
    have hunit' := hP'.unitVec_mem_of_isFullDimensional (isReflexiveUpToShift_iff.mp hrefl').2.1
    have hcl_eq : closedInseparable P' = closedInseparable P := by
      ext A
      have heq_set : A ∈ ((insert ∅ (closedInseparable P') : Finset (Finset (Fin d))) :
          Set (Finset (Fin d))) ↔ A ∈ (L : Set (Finset (Fin d))) := by rw [hset']
      simp only [Finset.mem_insert, SetLike.mem_coe] at heq_set
      dsimp only [P]
      rw [closedInseparable_ofSublattice L hL]
      constructor
      · intro hA; exact ⟨closedInseparable_nonempty hA, heq_set.mp (Or.inr hA)⟩
      · rintro ⟨hAne, hAL⟩
        exact (heq_set.mpr hAL).resolve_left hAne.ne_empty
    have hpoly_eq : independencePolytope P' = independencePolytope P := by
      ext x
      rw [hP'.mem_independencePolytope_iff_of_reflexive hrefl',
        (isDiscretePolymatroid_ofSublattice L hL).mem_independencePolytope_iff_of_reflexive
          (isReflexiveUpToShift_ofSublattice L hL), hcl_eq]
    ext u
    have hmemP' : u ∈ P' ↔ natToEuclidean u ∈ independencePolytope P' :=
      ⟨natToEuclidean_mem_independencePolytope, fun hx ↦ hP'.mem_of_forall_sum_le_groundRank
        fun X ↦ by
          have hrk := (hP'.mem_independencePolytope_iff.mp hx).2 X
          simp only [natToEuclidean_apply] at hrk
          exact_mod_cast hrk⟩
    have hmemP : u ∈ P ↔ natToEuclidean u ∈ independencePolytope P :=
      ⟨natToEuclidean_mem_independencePolytope, fun hx ↦
        (isDiscretePolymatroid_ofSublattice L hL).mem_of_forall_sum_le_groundRank fun X ↦ by
          have hrk := ((isDiscretePolymatroid_ofSublattice L hL).mem_independencePolytope_iff.mp
            hx).2 X
          simp only [natToEuclidean_apply] at hrk
          exact_mod_cast hrk⟩
    rw [hmemP', hmemP, hpoly_eq]

/-- Equivalent set-difference formulation: for any bounded sublattice `L` of `Finset (Fin d)`,
there exists a unique discrete polymatroid `P` such that `independencePolytope P` is reflexive up
to shift and `closedInseparable P = L \ {∅}`. -/
theorem existsUnique_discretePolymatroid_closedInseparable_eq_sdiff {d : ℕ}
    (L : Sublattice (Finset (Fin d))) (hL : IsBoundedSublattice L) :
    ∃! P : Finset (Fin d → ℕ),
      IsDiscretePolymatroid P ∧
      IsReflexiveUpToShift (independencePolytope P) ∧
      (closedInseparable P : Set (Finset (Fin d))) = (L : Set (Finset (Fin d))) \ {∅} := by
  have hequiv : ∀ P : Finset (Fin d → ℕ),
      ((closedInseparable P : Set (Finset (Fin d))) = (L : Set (Finset (Fin d))) \ {∅}) ↔
      (((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) : Set (Finset (Fin d))) =
        (L : Set (Finset (Fin d)))) := fun P ↦ by
    have hempL : (∅ : Finset (Fin d)) ∈ L := (isBoundedSublattice_iff.mp hL).1
    constructor
    · intro h
      ext A
      simp only [Finset.mem_insert, SetLike.mem_coe]
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp [hempL]
      · have hA : A ∈ closedInseparable P ↔ A ∈ L ∧ A ≠ ∅ := by
          simpa [Set.ext_iff] using congrFun (congrArg Membership.mem h) A
        simp [hAne.ne_empty, hA]
    · intro h
      ext A
      simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · refine ⟨fun hm ↦ ?_, fun hm ↦ (hm.2 rfl).elim⟩
        exact absurd (closedInseparable_nonempty hm) (by simp)
      · have hA : (A = ∅ ∨ A ∈ closedInseparable P) ↔ A ∈ L := by
          have := Set.ext_iff.mp h A
          simpa only [Finset.mem_insert, SetLike.mem_coe] using this
        simp [hAne.ne_empty, hA.symm]
  simpa only [hequiv] using existsUnique_discretePolymatroid_of_boundedSublattice L hL

end ClassificationB

end Papers.arxiv_2302_12703

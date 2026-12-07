module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11764.ContactModel
public import Papers.arxiv_2301_11764.PartiallyAmbiguousIdentifiability

import Mathlib.Data.Fintype.Pi

/-!
# SNLC Reconstruction Objectives: ChromSDE, Homotopy Consensus, and Local Refinement

This module formalizes the first three stages of the SNLC diploid 3D genome reconstruction
method (ChromSDE estimation of unambiguous beads, numerical algebraic geometry preliminary
estimation of ambiguous beads with multi-system consensus selection, and global partially phased
local optimization) from Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas,
*3D genome reconstruction from partially phased Hi-C data* (`arXiv:2301.11764v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.unambiguousBeadIndices`,
  `Papers.arxiv_2301_11764.chromSdeObjective`,
  `Papers.arxiv_2301_11764.chromSdeObjective_nonneg`,
  `Papers.arxiv_2301_11764.chromSdeObjective_comp_isometryEquiv`,
  `Papers.arxiv_2301_11764.chromSdeObjective_eq_zero_of_noiseless`: unambiguous bead index set
  `U ∪ (n + U)` of cardinality `2 |U|` and the ChromSDE weighted squared-distance objective with
  nonnegativity, Euclidean isometry invariance, zero characterization, and noiseless exactness at
  `α = -2`.
* `Papers.arxiv_2301_11764.SatisfiesClearedPolySystem`,
  `Papers.arxiv_2301_11764.SatisfiesComplexClearedPolySystem`,
  `Papers.arxiv_2301_11764.satisfiesClearedPolySystem_iff_rpow_neg_two`,
  `Papers.arxiv_2301_11764.satisfiesClearedPolySystem_collision_iff`,
  `Papers.arxiv_2301_11764.satisfiesClearedPolySystem_iff_rpow_neg_two_or_anchor`,
  `Papers.arxiv_2301_11764.finite_satisfiesClearedPolySystem_iff`,
  `Papers.arxiv_2301_11764.noiseless_satisfiesClearedPolySystem_finite`,
  `Papers.arxiv_2301_11764.noisy_satisfiesClearedPolySystem_finite`,
  `Papers.arxiv_2301_11764.general_rhs_satisfiesClearedPolySystem_finite`,
  `Papers.arxiv_2301_11764.complex_satisfiesComplexClearedPolySystem_nonisotropic_finite`: real
  and complex cleared-denominator six-anchor polynomial systems, equivalence with the `α = -2`
  rational equations away from anchors, anchor-collision symmetry `x = t_k ↔ y = t_k`, unguarded
  real solution dichotomy, and generic finiteness in the noiseless, noisy, general real, and
  complex non-isotropic homotopy settings.
* `Papers.arxiv_2301_11764.IsApproxRealPair`, `Papers.arxiv_2301_11764.realPartPoint3D`,
  `Papers.arxiv_2301_11764.tupleMean`, `Papers.arxiv_2301_11764.consensusDispersion`,
  `Papers.arxiv_2301_11764.consensusDispersion_eq_zero_iff_const`,
  `Papers.arxiv_2301_11764.exists_consensusDispersion_minimizer`: max-norm imaginary-part
  filter, real-part projection, empirical mean, and multi-system consensus dispersion
  minimization.
* `Papers.arxiv_2301_11764.localOptimizationObjective`,
  `Papers.arxiv_2301_11764.localOptimizationObjective_eq_zero_of_noiseless`,
  `Papers.arxiv_2301_11764.localOptimizationObjective_eq_of_pointwise_swap`,
  `Papers.arxiv_2301_11764.localOptimizationObjective_swapHomologs`: global partially phased
  least-squares refinement objective, noiseless exactness, and homolog-swap invariance on `A`.

## Source correspondence

* Section 4.1: `unambiguousBeadIndices`, `chromSdeObjective`.
* Section 4.2 and the redraw/averaging remark at
  the end of Section 4.2: `SatisfiesClearedPolySystem`, `SatisfiesComplexClearedPolySystem`,
  `noiseless_satisfiesClearedPolySystem_finite`, `noisy_satisfiesClearedPolySystem_finite`,
  `complex_satisfiesComplexClearedPolySystem_nonisotropic_finite`, `IsApproxRealPair`,
  `realPartPoint3D`, `tupleMean`, `consensusDispersion`, `exists_consensusDispersion_minimizer`.
* Section 4.3:
  `localOptimizationObjective` and its homolog-swap symmetry.

## Formalization Notes

None. Explicit nonnegativity guards `0 ≤ CU i j` are stated when characterizing vanishing of
`Real.sqrt (CU i j)`, and both the anchor-disjoint rational equivalence and the unguarded
anchor-collision dichotomy are proved for `SatisfiesClearedPolySystem`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11764

private theorem rpow_neg_two_eq_inv_sq (r : ℝ) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  simp [sq]

/-! ### §4.1 Estimation of unambiguous beads via ChromSDE -/

/-- Combined index set `U ∪ (n + U)` in `Fin (2 * n)` of unambiguous beads `{x_i, y_i}_{i ∈ U}`. -/
def unambiguousBeadIndices {n : ℕ} (U : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  U.image firstHomologIndex ∪ U.image secondHomologIndex

/-- Definitional unfolding of `unambiguousBeadIndices`. -/
theorem unambiguousBeadIndices_def {n : ℕ} (U : Finset (Fin n)) :
    unambiguousBeadIndices U = U.image firstHomologIndex ∪ U.image secondHomologIndex := by rfl

@[simp, grind =] theorem mem_unambiguousBeadIndices {n : ℕ} {U : Finset (Fin n)}
    {k : Fin (2 * n)} : k ∈ unambiguousBeadIndices U ↔ beadLocus k ∈ U := by
  rw [unambiguousBeadIndices_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine ⟨fun h ↦ by rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simpa using hi, fun hkU ↦ ?_⟩
  rw [beadLocus_def] at hkU
  by_cases hk : k.1 < n
  · simp only [hk, ↓reduceDIte] at hkU
    exact Or.inl ⟨⟨k.1, hk⟩, hkU, Fin.ext (by simp)⟩
  · simp only [hk, ↓reduceDIte] at hkU
    exact Or.inr ⟨⟨k.1 - n, by omega⟩, hkU, Fin.ext (by simp; omega)⟩

@[simp, grind =] theorem card_unambiguousBeadIndices {n : ℕ} (U : Finset (Fin n)) :
    (unambiguousBeadIndices U).card = 2 * U.card := by
  rw [unambiguousBeadIndices_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ firstHomologIndex_injective,
      Finset.card_image_of_injective _ secondHomologIndex_injective, two_mul]
  · rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk₂
    exact firstHomologIndex_ne_secondHomologIndex i j hj.symm

/-- ChromSDE weighted squared-distance objective on unambiguous beads `U ∪ (n + U)` (`α = -2`). -/
noncomputable def chromSdeObjective {n : ℕ} (U : Finset (Fin n))
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ)
    (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ p ∈ (unambiguousBeadIndices U ×ˢ unambiguousBeadIndices U).filter (fun p ↦ CU p.1 p.2 ≠ 0),
      Real.sqrt (CU p.1 p.2) * ((CU p.1 p.2)⁻¹ - ‖z p.1 - z p.2‖ ^ 2) ^ 2) +
    lam * ∑ p ∈ (unambiguousBeadIndices U ×ˢ unambiguousBeadIndices U).filter
        (fun p ↦ CU p.1 p.2 = 0), ‖z p.1 - z p.2‖ ^ 2

/-- Definitional unfolding of `chromSdeObjective`. -/
theorem chromSdeObjective_def {n : ℕ} (U : Finset (Fin n))
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ)
    (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    chromSdeObjective U CU lam z =
      (∑ p ∈ (unambiguousBeadIndices U ×ˢ unambiguousBeadIndices U).filter
            (fun p ↦ CU p.1 p.2 ≠ 0),
          Real.sqrt (CU p.1 p.2) * ((CU p.1 p.2)⁻¹ - ‖z p.1 - z p.2‖ ^ 2) ^ 2) +
        lam * ∑ p ∈ (unambiguousBeadIndices U ×ˢ unambiguousBeadIndices U).filter
            (fun p ↦ CU p.1 p.2 = 0), ‖z p.1 - z p.2‖ ^ 2 := by rfl

/-- Double-sum reformulation of `chromSdeObjective` over `i, j ∈ unambiguousBeadIndices U`. -/
theorem chromSdeObjective_eq_double_sum {n : ℕ} (U : Finset (Fin n))
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ)
    (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    chromSdeObjective U CU lam z =
      ∑ i ∈ unambiguousBeadIndices U, ∑ j ∈ unambiguousBeadIndices U,
        if CU i j ≠ 0 then Real.sqrt (CU i j) * ((CU i j)⁻¹ - ‖z i - z j‖ ^ 2) ^ 2
        else lam * ‖z i - z j‖ ^ 2 := by
  rw [chromSdeObjective_def, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : CU p.1 p.2 = 0 <;> simp [h]

/-- Off-diagonal double-sum reformulation of `chromSdeObjective` when `CU` vanishes on the
unambiguous diagonal. -/
theorem chromSdeObjective_eq_offDiag_sum {n : ℕ} (U : Finset (Fin n))
    {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hDiag : ∀ i ∈ unambiguousBeadIndices U, CU i i = 0) (lam : ℝ)
    (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    chromSdeObjective U CU lam z =
      ∑ i ∈ unambiguousBeadIndices U, ∑ j ∈ unambiguousBeadIndices U,
        if i = j then 0
        else if CU i j ≠ 0 then Real.sqrt (CU i j) * ((CU i j)⁻¹ - ‖z i - z j‖ ^ 2) ^ 2
        else lam * ‖z i - z j‖ ^ 2 := by
  rw [chromSdeObjective_eq_double_sum]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hDiag i hi]
  · simp [hij]

/-- Nonnegativity of `chromSdeObjective` for nonnegative unambiguous counts and `0 ≤ lam`. -/
theorem chromSdeObjective_nonneg {n : ℕ} (U : Finset (Fin n))
    {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hCU : ∀ i ∈ unambiguousBeadIndices U, ∀ j ∈ unambiguousBeadIndices U, 0 ≤ CU i j)
    {lam : ℝ} (hlam : 0 ≤ lam) (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ chromSdeObjective U CU lam z := by
  rw [chromSdeObjective_eq_double_sum]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
  split_ifs with hne
  · exact mul_nonneg (Real.sqrt_pos.mpr (lt_of_le_of_ne (hCU i hi j hj) (Ne.symm hne))).le
      (sq_nonneg _)
  · exact mul_nonneg hlam (sq_nonneg _)

/-- Rigid-motion invariance of `chromSdeObjective` under any Euclidean isometry of `ℝ³`. -/
@[simp, grind =] theorem chromSdeObjective_comp_isometryEquiv {n : ℕ} (U : Finset (Fin n))
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ)
    (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    chromSdeObjective U CU lam (g ∘ z) = chromSdeObjective U CU lam z := by
  have hnorm : ∀ i j : Fin (2 * n), ‖g (z i) - g (z j)‖ = ‖z i - z j‖ := fun i j ↦ by
    simp only [← dist_eq_norm, g.dist_eq]
  simp only [chromSdeObjective_eq_double_sum, Function.comp_apply, hnorm]

/-- Zero-locus characterization of `chromSdeObjective` for nonnegative counts and `0 < lam`. -/
theorem chromSdeObjective_eq_zero_iff {n : ℕ} (U : Finset (Fin n))
    {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hCU : ∀ i ∈ unambiguousBeadIndices U, ∀ j ∈ unambiguousBeadIndices U, 0 ≤ CU i j)
    {lam : ℝ} (hlam : 0 < lam) (z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    chromSdeObjective U CU lam z = 0 ↔
      ∀ i ∈ unambiguousBeadIndices U, ∀ j ∈ unambiguousBeadIndices U,
        (CU i j ≠ 0 → ‖z i - z j‖ ^ 2 = (CU i j)⁻¹) ∧ (CU i j = 0 → z i = z j) := by
  rw [chromSdeObjective_eq_double_sum]
  have hnn : ∀ i ∈ unambiguousBeadIndices U, ∀ j ∈ unambiguousBeadIndices U,
      0 ≤ (if CU i j ≠ 0 then Real.sqrt (CU i j) * ((CU i j)⁻¹ - ‖z i - z j‖ ^ 2) ^ 2
        else lam * ‖z i - z j‖ ^ 2) := fun _ _ _ _ ↦ by split_ifs <;> positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hnn i hi j hj]
  refine forall₂_congr fun i hi ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ hnn i hi j hj]
  refine forall₂_congr fun j hj ↦ ?_
  split_ifs with hne
  · have hpos : 0 < Real.sqrt (CU i j) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (hCU i hi j hj) (Ne.symm hne))
    exact ⟨fun h ↦ ⟨fun _ ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp h).resolve_left hpos.ne'))).symm, fun h0 ↦ False.elim (hne h0)⟩,
      fun h ↦ by rw [h.1 hne, sub_self, zero_pow two_ne_zero, mul_zero]⟩
  · push Not at hne
    exact ⟨fun h ↦ ⟨fun h1 ↦ False.elim (h1 hne), fun _ ↦ sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hlam.ne')))⟩,
      fun h ↦ by rw [h.2 hne, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]⟩

/-- Noiseless exactness of `chromSdeObjective` at `γ = 1`, `α = -2` when unambiguous beads are
pairwise distinct. -/
theorem chromSdeObjective_eq_zero_of_noiseless {n : ℕ} (U : Finset (Fin n)) (lam : ℝ)
    {z : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} (hz : Set.InjOn z (unambiguousBeadIndices U)) :
    chromSdeObjective U (powerLawUnambiguous 1 (-2) z) lam z = 0 := by
  rw [chromSdeObjective_eq_double_sum]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hzij : z i ≠ z j := fun heq ↦ hij (hz hi hj heq)
    have hnsq : ‖z i - z j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_eq_zero_iff.not.mpr hzij)
    have hCU : powerLawUnambiguous 1 (-2) z i j = (‖z i - z j‖ ^ 2)⁻¹ := by
      rw [powerLawUnambiguous_apply_of_ne 1 (-2) z hij, one_mul, rpow_neg_two_eq_inv_sq]
    have hCU_ne : powerLawUnambiguous 1 (-2) z i j ≠ 0 := hCU ▸ inv_ne_zero hnsq
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hCU_ne), hCU, inv_inv, sub_self,
      zero_pow two_ne_zero, mul_zero]

/-- Specialization of noiseless ChromSDE exactness to an injective `diploidBeadSeq x y`. -/
theorem chromSdeObjective_diploidBeadSeq_eq_zero {n : ℕ} (U : Finset (Fin n)) (lam : ℝ)
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective (diploidBeadSeq x y)) :
    chromSdeObjective U (powerLawUnambiguous 1 (-2) (diploidBeadSeq x y)) lam
      (diploidBeadSeq x y) = 0 :=
  chromSdeObjective_eq_zero_of_noiseless U lam hinj.injOn

/-! ### §4.2 Preliminary estimation via numerical algebraic geometry -/

/-- Real cleared-denominator six-anchor polynomial system at `α = -2`:
`‖x - t_k‖^2 + ‖y - t_k‖^2 = c_k ‖x - t_k‖^2 ‖y - t_k‖^2` for `k : Fin 6`. -/
def SatisfiesClearedPolySystem (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k : Fin 6, ‖x - t k‖ ^ 2 + ‖y - t k‖ ^ 2 = c k * ‖x - t k‖ ^ 2 * ‖y - t k‖ ^ 2

/-- Definitional unfolding of `SatisfiesClearedPolySystem`. -/
theorem satisfiesClearedPolySystem_def (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    SatisfiesClearedPolySystem t c x y ↔
      ∀ k : Fin 6, ‖x - t k‖ ^ 2 + ‖y - t k‖ ^ 2 = c k * ‖x - t k‖ ^ 2 * ‖y - t k‖ ^ 2 := Iff.rfl

/-- Canonical coordinatewise embedding of `ℝ³` into `ℂ³`. -/
def embedRealPoint3D (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ := fun c ↦ (v.ofLp c : ℂ)

/-- Definitional unfolding of `embedRealPoint3D`. -/
theorem embedRealPoint3D_def (v : EuclideanSpace ℝ (Fin 3)) :
    embedRealPoint3D v = fun c ↦ (v.ofLp c : ℂ) := by rfl

@[simp, grind =] theorem embedRealPoint3D_apply (v : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) :
    embedRealPoint3D v c = (v.ofLp c : ℂ) := by rfl

/-- Compatibility of `quadricC` with squared Euclidean distance on embedded real points. -/
theorem quadricC_embedRealPoint3D_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    quadricC (embedRealPoint3D u - embedRealPoint3D v) = ((‖u - v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Complex cleared-denominator six-anchor polynomial system solved via homotopy continuation. -/
def SatisfiesComplexClearedPolySystem (t : Fin 6 → Fin 3 → ℂ) (c : Fin 6 → ℂ)
    (x y : Fin 3 → ℂ) : Prop :=
  ∀ k : Fin 6, quadricC (x - t k) + quadricC (y - t k) =
    c k * quadricC (x - t k) * quadricC (y - t k)

/-- Definitional unfolding of `SatisfiesComplexClearedPolySystem`. -/
theorem satisfiesComplexClearedPolySystem_def (t : Fin 6 → Fin 3 → ℂ) (c : Fin 6 → ℂ)
    (x y : Fin 3 → ℂ) :
    SatisfiesComplexClearedPolySystem t c x y ↔
      ∀ k : Fin 6, quadricC (x - t k) + quadricC (y - t k) =
        c k * quadricC (x - t k) * quadricC (y - t k) := Iff.rfl

/-- Real solutions of `SatisfiesClearedPolySystem` coincide with solutions of
`SatisfiesComplexClearedPolySystem` along `embedRealPoint3D`. -/
theorem satisfiesClearedPolySystem_iff_complex (t : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (c : Fin 6 → ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    SatisfiesClearedPolySystem t c x y ↔
      SatisfiesComplexClearedPolySystem (fun k ↦ embedRealPoint3D (t k)) (fun k ↦ (c k : ℂ))
        (embedRealPoint3D x) (embedRealPoint3D y) := by
  simp only [SatisfiesClearedPolySystem, SatisfiesComplexClearedPolySystem,
    quadricC_embedRealPoint3D_sub]
  exact forall_congr' fun _ ↦ by norm_cast

/-- Homolog-swap symmetry `(x, y) ↦ (y, x)` of `SatisfiesClearedPolySystem`. -/
theorem satisfiesClearedPolySystem_swap (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    SatisfiesClearedPolySystem t c x y ↔ SatisfiesClearedPolySystem t c y x :=
  forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Homolog-swap symmetry `(x, y) ↦ (y, x)` of `SatisfiesComplexClearedPolySystem`. -/
theorem satisfiesComplexClearedPolySystem_swap (t : Fin 6 → Fin 3 → ℂ) (c : Fin 6 → ℂ)
    (x y : Fin 3 → ℂ) :
    SatisfiesComplexClearedPolySystem t c x y ↔ SatisfiesComplexClearedPolySystem t c y x :=
  forall_congr' fun _ ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Equivalence on the non-coincident locus (`x ≠ t_k ∧ y ≠ t_k`) between the cleared-denominator
polynomial system and the `α = -2` rational equations `‖x - t_k‖^{-2} + ‖y - t_k‖^{-2} = c_k`. -/
theorem satisfiesClearedPolySystem_iff_rpow_neg_two
    {t : Fin 6 → EuclideanSpace ℝ (Fin 3)} {c : Fin 6 → ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hNe : ∀ k : Fin 6, x ≠ t k ∧ y ≠ t k) :
    SatisfiesClearedPolySystem t c x y ↔
      ∀ k : Fin 6, ‖x - t k‖ ^ (-2 : ℝ) + ‖y - t k‖ ^ (-2 : ℝ) = c k := by
  simp only [SatisfiesClearedPolySystem, rpow_neg_two_eq_inv_sq]
  refine forall_congr' fun k ↦ ?_
  have ha : ‖x - t k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_eq_zero_iff.not.mpr (hNe k).1)
  have hb : ‖y - t k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_eq_zero_iff.not.mpr (hNe k).2)
  constructor
  · intro h; rw [inv_add_inv ha hb, div_eq_iff (mul_ne_zero ha hb)]; linarith
  · intro h; rw [inv_add_inv ha hb, div_eq_iff (mul_ne_zero ha hb)] at h; linarith

/-- Under `SatisfiesClearedPolySystem t c x y`, `x` collides with anchor `t k` if and only if `y`
collides with the same anchor `t k`. -/
theorem satisfiesClearedPolySystem_collision_iff
    {t : Fin 6 → EuclideanSpace ℝ (Fin 3)} {c : Fin 6 → ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (h : SatisfiesClearedPolySystem t c x y) (k : Fin 6) :
    x = t k ↔ y = t k := by
  have hk := h k
  constructor
  · rintro rfl
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, mul_zero, zero_mul] at hk
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))
  · rintro rfl
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero] at hk
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))

/-- Characterization of when a coincident anchor pair `(t k₁, t k₁)` solves
`SatisfiesClearedPolySystem t c`. -/
theorem satisfiesClearedPolySystem_anchor_pair_iff
    (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ) (k₁ : Fin 6) :
    SatisfiesClearedPolySystem t c (t k₁) (t k₁) ↔
      ∀ k₂ : Fin 6, t k₁ ≠ t k₂ → c k₂ * ‖t k₁ - t k₂‖ ^ 2 = 2 := by
  rw [satisfiesClearedPolySystem_def]
  refine forall_congr' fun k₂ ↦ ?_
  by_cases hne : t k₁ = t k₂
  · rw [hne]; simp
  · have hd : ‖t k₁ - t k₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_eq_zero_iff.not.mpr hne)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · intro _
      have hsub : (c k₂ * ‖t k₁ - t k₂‖ ^ 2 - 2) * ‖t k₁ - t k₂‖ ^ 2 = 0 := by linarith
      linarith [(mul_eq_zero.mp hsub).resolve_right hd]
    · linear_combination -(h hne) * ‖t k₁ - t k₂‖ ^ 2

/-- Unguarded characterization of all real solutions of `SatisfiesClearedPolySystem`: every real
solution either avoids all six anchors and satisfies the `α = -2` rational equations, or coincides
with `(t k, t k)` at some anchor `k : Fin 6` satisfying `c k₂ * ‖t k - t k₂‖^2 = 2` for every
distinct anchor `t k₂ ≠ t k`. -/
theorem satisfiesClearedPolySystem_iff_rpow_neg_two_or_anchor
    (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    SatisfiesClearedPolySystem t c x y ↔
      ((∀ k : Fin 6, x ≠ t k ∧ y ≠ t k) ∧
        ∀ k : Fin 6, ‖x - t k‖ ^ (-2 : ℝ) + ‖y - t k‖ ^ (-2 : ℝ) = c k) ∨
      ∃ k : Fin 6, x = t k ∧ y = t k ∧
        ∀ k₂ : Fin 6, t k ≠ t k₂ → c k₂ * ‖t k - t k₂‖ ^ 2 = 2 := by
  constructor
  · intro h
    by_cases hNe : ∀ k : Fin 6, x ≠ t k ∧ y ≠ t k
    · exact Or.inl ⟨hNe, (satisfiesClearedPolySystem_iff_rpow_neg_two hNe).mp h⟩
    · obtain ⟨k, hk⟩ := not_forall.mp hNe
      have hxy : x = t k ∧ y = t k := by
        by_cases hxk : x = t k
        · exact ⟨hxk, (satisfiesClearedPolySystem_collision_iff h k).mp hxk⟩
        · have hyk : y = t k := by tauto
          exact ⟨(satisfiesClearedPolySystem_collision_iff h k).mpr hyk, hyk⟩
      rcases hxy with ⟨rfl, rfl⟩
      exact Or.inr ⟨k, rfl, rfl, (satisfiesClearedPolySystem_anchor_pair_iff t c k).mp h⟩
  · rintro (⟨hNe, hrpow⟩ | ⟨k, rfl, rfl, hank⟩)
    · exact (satisfiesClearedPolySystem_iff_rpow_neg_two hNe).mpr hrpow
    · exact (satisfiesClearedPolySystem_anchor_pair_iff t c k).mpr hank

/-- Every real solution pair `(x, y)` of `SatisfiesClearedPolySystem t c` lies either in the
anchor-disjoint `α = -2` rational solution set or among the at most six diagonal anchor pairs
`(t k, t k)`. -/
theorem setOf_satisfiesClearedPolySystem_subset
    (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ) :
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        SatisfiesClearedPolySystem t c p.1 p.2} ⊆
      {p | (∀ k : Fin 6, p.1 ≠ t k ∧ p.2 ≠ t k) ∧
          ∀ k : Fin 6, ‖p.1 - t k‖ ^ (-2 : ℝ) + ‖p.2 - t k‖ ^ (-2 : ℝ) = c k} ∪
        Set.range (fun k : Fin 6 ↦ (t k, t k)) := by
  rintro ⟨x, y⟩ h
  rcases (satisfiesClearedPolySystem_iff_rpow_neg_two_or_anchor t c x y).mp h with
    hRat | ⟨k, rfl, rfl, _⟩
  · exact Or.inl hRat
  · exact Or.inr ⟨k, rfl⟩

/-- Finiteness of the unguarded real solution set of `SatisfiesClearedPolySystem t c` is
equivalent to finiteness of the anchor-disjoint `α = -2` rational solution set. -/
theorem finite_satisfiesClearedPolySystem_iff
    (t : Fin 6 → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ) :
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        SatisfiesClearedPolySystem t c p.1 p.2}.Finite ↔
      {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        (∀ k : Fin 6, p.1 ≠ t k ∧ p.2 ≠ t k) ∧
          ∀ k : Fin 6, ‖p.1 - t k‖ ^ (-2 : ℝ) + ‖p.2 - t k‖ ^ (-2 : ℝ) = c k}.Finite := by
  refine ⟨fun hFin ↦ hFin.subset fun ⟨x, y⟩ ⟨hNe, hrpow⟩ ↦
    (satisfiesClearedPolySystem_iff_rpow_neg_two hNe).mpr hrpow, fun hFin ↦ ?_⟩
  exact (hFin.union (Set.finite_range _)).subset (setOf_satisfiesClearedPolySystem_subset t c)

/-- Generic finiteness of the unguarded real cleared-denominator six-anchor polynomial system in
the noiseless setting (`α = -2`): on a nonempty subset of `NoiselessParamSpace` that is open and
dense in both the Zariski and Euclidean topologies, the solution set is finite and contains the
two distinct homologous ground-truth pairs `(xStar, yStar)` and `(yStar, xStar)`. -/
theorem noiseless_satisfiesClearedPolySystem_finite :
    ∃ U : Set NoiselessParamSpace,
      @IsOpen NoiselessParamSpace (Module.zariskiTopology ℝ NoiselessParamSpace) U ∧
      @Dense NoiselessParamSpace (Module.zariskiTopology ℝ NoiselessParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U, p.2.1 ≠ p.2.2 ∧
        SatisfiesClearedPolySystem p.1 (noiselessContactVec (-2) p.1 p.2.1 p.2.2) p.2.1 p.2.2 ∧
        SatisfiesClearedPolySystem p.1 (noiselessContactVec (-2) p.1 p.2.1 p.2.2) p.2.2 p.2.1 ∧
        {xy : Point3D × Point3D |
          SatisfiesClearedPolySystem p.1
            (noiselessContactVec (-2) p.1 p.2.1 p.2.2) xy.1 xy.2}.Finite := by
  obtain ⟨U, hzo, hzd, heo, hed, hne, hU⟩ := noiseless_finite_identifiability (-2) (by norm_num)
  refine ⟨U, hzo, hzd, heo, hed, hne, fun p hp ↦ ?_⟩
  obtain ⟨_, hx_ne_y, hguard, hmem1, _, hfin, _⟩ := hU p hp
  have hrpow : ∀ k : Fin 6, ‖p.2.1 - p.1 k‖ ^ (-2 : ℝ) + ‖p.2.2 - p.1 k‖ ^ (-2 : ℝ) =
      noiselessContactVec (-2) p.1 p.2.1 p.2.2 k := fun k ↦ by
    have hk := (mem_partialContactSolSet_iff.mp hmem1).2 k
    rwa [Rat.cast_neg, Rat.cast_ofNat] at hk
  have hc1 := (satisfiesClearedPolySystem_iff_rpow_neg_two hguard).mpr hrpow
  have hc2 := (satisfiesClearedPolySystem_swap _ _ _ _).mp hc1
  have hset_eq :
      {xy : Point3D × Point3D | (∀ k : Fin 6, xy.1 ≠ p.1 k ∧ xy.2 ≠ p.1 k) ∧
        ∀ k : Fin 6, ‖xy.1 - p.1 k‖ ^ (-2 : ℝ) + ‖xy.2 - p.1 k‖ ^ (-2 : ℝ) =
          noiselessContactVec (-2) p.1 p.2.1 p.2.2 k} =
      partialContactSolSet (-2) p.1 (noiselessContactVec (-2) p.1 p.2.1 p.2.2) := by
    ext xy
    simp [mem_partialContactSolSet_iff, Rat.cast_neg, Rat.cast_ofNat]
  exact ⟨hx_ne_y, hc1, hc2, (finite_satisfiesClearedPolySystem_iff _ _).mpr (hset_eq ▸ hfin)⟩

/-- Generic finiteness of the unguarded real cleared-denominator six-anchor polynomial system in
the noisy setting (`α = -2`) across a nonempty Zariski-open dense and Euclidean-open dense subset
of `NoisyParamSpace`. -/
theorem noisy_satisfiesClearedPolySystem_finite :
    ∃ U : Set NoisyParamSpace,
      @IsOpen NoisyParamSpace (Module.zariskiTopology ℝ NoisyParamSpace) U ∧
      @Dense NoisyParamSpace (Module.zariskiTopology ℝ NoisyParamSpace) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ p ∈ U,
        {xy : Point3D × Point3D |
          SatisfiesClearedPolySystem p.1
            (noisyContactVec (-2) p.1 p.2.1 p.2.2.1 p.2.2.2) xy.1 xy.2}.Finite := by
  obtain ⟨U, hzo, hzd, heo, hed, hne, hU⟩ := noisy_finite_identifiability (-2) (by norm_num)
  refine ⟨U, hzo, hzd, heo, hed, hne, fun p hp ↦ ?_⟩
  have hfin := (hU p hp).2.2.2.1
  have hset_eq :
      {xy : Point3D × Point3D | (∀ k : Fin 6, xy.1 ≠ p.1 k ∧ xy.2 ≠ p.1 k) ∧
        ∀ k : Fin 6, ‖xy.1 - p.1 k‖ ^ (-2 : ℝ) + ‖xy.2 - p.1 k‖ ^ (-2 : ℝ) =
          noisyContactVec (-2) p.1 p.2.1 p.2.2.1 p.2.2.2 k} =
      partialContactSolSet (-2) p.1 (noisyContactVec (-2) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    ext xy
    simp [mem_partialContactSolSet_iff, Rat.cast_neg, Rat.cast_ofNat]
  exact (finite_satisfiesClearedPolySystem_iff _ _).mpr (hset_eq ▸ hfin)

/-- Generic finiteness of the unguarded real cleared-denominator six-anchor polynomial system for
general anchor tuples and contact vectors `(t, c) ∈ (Fin 6 → Point3D) × (Fin 6 → ℝ)`. -/
theorem general_rhs_satisfiesClearedPolySystem_finite :
    ∃ U : Set ((Fin 6 → Point3D) × (Fin 6 → ℝ)),
      @IsOpen ((Fin 6 → Point3D) × (Fin 6 → ℝ))
        (Module.zariskiTopology ℝ ((Fin 6 → Point3D) × (Fin 6 → ℝ))) U ∧
      @Dense ((Fin 6 → Point3D) × (Fin 6 → ℝ))
        (Module.zariskiTopology ℝ ((Fin 6 → Point3D) × (Fin 6 → ℝ))) U ∧
      IsOpen U ∧ Dense U ∧ U.Nonempty ∧
      ∀ tc ∈ U,
        {xy : Point3D × Point3D | SatisfiesClearedPolySystem tc.1 tc.2 xy.1 xy.2}.Finite := by
  obtain ⟨U, hzo, hzd, heo, hed, hne, hU⟩ := general_rhs_finite_identifiability (-2) (by norm_num)
  refine ⟨U, hzo, hzd, heo, hed, hne, fun tc htc ↦ ?_⟩
  have hfin := (hU tc htc).2.1
  have hset_eq :
      {xy : Point3D × Point3D | (∀ k : Fin 6, xy.1 ≠ tc.1 k ∧ xy.2 ≠ tc.1 k) ∧
        ∀ k : Fin 6, ‖xy.1 - tc.1 k‖ ^ (-2 : ℝ) + ‖xy.2 - tc.1 k‖ ^ (-2 : ℝ) = tc.2 k} =
      partialContactSolSet (-2) tc.1 tc.2 := by
    ext xy
    simp [mem_partialContactSolSet_iff, Rat.cast_neg, Rat.cast_ofNat]
  exact (finite_satisfiesClearedPolySystem_iff _ _).mpr (hset_eq ▸ hfin)

/-- Generic finiteness of non-isotropic complex homotopy solutions of
`SatisfiesComplexClearedPolySystem`: on a nonempty Zariski-open dense subset of
`(Fin 6 → Fin 3 → ℂ) × (Fin 6 → ℂ)` (identified via `TargetIdx → ℂ`), the set of complex solution
pairs `(x, y)` with `quadricC (x - t k) ≠ 0` and `quadricC (y - t k) ≠ 0` is finite. -/
theorem complex_satisfiesComplexClearedPolySystem_nonisotropic_finite :
    ∃ V : Set (TargetIdx → ℂ),
      @IsOpen (TargetIdx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx) V ∧
      @Dense (TargetIdx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx) V ∧
      @IsOpen (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V ∧
      @Dense (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V ∧
      V.Nonempty ∧
      ∀ (t : Fin 6 → Fin 3 → ℂ) (c : Fin 6 → ℂ),
        (fun u : TargetIdx ↦ match u with
          | Sum.inl (i, d) => t i d
          | Sum.inr i => c i) ∈ V →
        {xy : (Fin 3 → ℂ) × (Fin 3 → ℂ) |
          (∀ k : Fin 6, quadricC (xy.1 - t k) ≠ 0 ∧ quadricC (xy.2 - t k) ≠ 0) ∧
          SatisfiesComplexClearedPolySystem t c xy.1 xy.2}.Finite := by
  have hneg2 : (-2 : ℚ) < 0 := by norm_num
  let V : Set (TargetIdx → ℂ) := {tc | MvPolynomial.eval tc (targetLeadProd hneg2) ≠ 0}
  have hmod_open : @IsOpen (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V :=
    Module.isOpen_zariski_principal (Pi.basisFun ℂ TargetIdx) (targetLeadProd hneg2)
  have hne : V.Nonempty :=
    Module.nonempty_principal_of_ne_zero (Pi.basisFun ℂ TargetIdx) (targetLeadProd_ne_zero hneg2)
  have hmod_dense : @Dense (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V :=
    Module.dense_of_isOpen_zariski hmod_open hne
  have htop_eq : Module.zariskiTopology ℂ (TargetIdx → ℂ) =
      AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx := by
    rw [Module.zariskiTopology_eq_induced (LinearEquiv.refl ℂ (TargetIdx → ℂ))]
    change TopologicalSpace.induced id _ = _
    exact @induced_id (TargetIdx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx)
  refine ⟨V, htop_eq ▸ hmod_open, htop_eq ▸ hmod_dense, hmod_open, hmod_dense, hne,
    fun t c htc ↦ ?_⟩
  simpa [SatisfiesComplexClearedPolySystem] using
    complex_neg_two_noncoincident_solSet_finite t c htc

/-- Max-norm imaginary-part filter selecting approximately real homotopy solutions. -/
def IsApproxRealPair (tol : ℝ) (x y : Fin 3 → ℂ) : Prop :=
  (∀ c : Fin 3, |(x c).im| ≤ tol) ∧ (∀ c : Fin 3, |(y c).im| ≤ tol)

/-- Definitional unfolding of `IsApproxRealPair`. -/
theorem isApproxRealPair_def (tol : ℝ) (x y : Fin 3 → ℂ) :
    IsApproxRealPair tol x y ↔
      (∀ c : Fin 3, |(x c).im| ≤ tol) ∧ (∀ c : Fin 3, |(y c).im| ≤ tol) := Iff.rfl

/-- Real-part projection `ℂ³ → ℝ³` applied to approximately real homotopy solutions. -/
def realPartPoint3D (u : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun c ↦ (u c).re)

/-- Definitional unfolding of `realPartPoint3D`. -/
theorem realPartPoint3D_def (u : Fin 3 → ℂ) :
    realPartPoint3D u = WithLp.toLp 2 (fun c ↦ (u c).re) := by rfl

@[simp, grind =] theorem realPartPoint3D_embedRealPoint3D (v : EuclideanSpace ℝ (Fin 3)) :
    realPartPoint3D (embedRealPoint3D v) = v := by
  ext c; simp [realPartPoint3D]

/-- Exact real points satisfy `IsApproxRealPair tol` for every nonnegative tolerance `0 ≤ tol`. -/
theorem isApproxRealPair_embedRealPoint3D {tol : ℝ} (htol : 0 ≤ tol)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    IsApproxRealPair tol (embedRealPoint3D x) (embedRealPoint3D y) :=
  ⟨fun _ ↦ by simpa using htol, fun _ ↦ by simpa using htol⟩

/-- Empirical mean `(w_1 + ⋯ + w_N) / N` of `N` candidate estimates in a real normed space `E`. -/
noncomputable def tupleMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (w : Fin N → E) : E :=
  (N : ℝ)⁻¹ • ∑ r : Fin N, w r

/-- Definitional unfolding of `tupleMean`. -/
theorem tupleMean_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (w : Fin N → E) : tupleMean w = (N : ℝ)⁻¹ • ∑ r : Fin N, w r := by rfl

@[simp] theorem tupleMean_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) (v : E) : tupleMean (fun _ : Fin N ↦ v) = v := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [tupleMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Multi-system consensus dispersion `∑_{r=1}^N ‖w_r - (w_1 + ⋯ + w_N) / N‖`. -/
noncomputable def consensusDispersion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (w : Fin N → E) : ℝ :=
  ∑ r : Fin N, ‖w r - tupleMean w‖

/-- Definitional unfolding of `consensusDispersion`. -/
theorem consensusDispersion_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (w : Fin N → E) : consensusDispersion w = ∑ r : Fin N, ‖w r - tupleMean w‖ := by rfl

/-- Nonnegativity of `consensusDispersion`. -/
theorem consensusDispersion_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (w : Fin N → E) : 0 ≤ consensusDispersion w :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- For `0 < N`, `consensusDispersion w` vanishes if and only if all `N` candidate estimates
coincide. -/
theorem consensusDispersion_eq_zero_iff_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) (w : Fin N → E) :
    consensusDispersion w = 0 ↔ ∃ v : E, ∀ r : Fin N, w r = v := by
  rw [consensusDispersion_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  refine ⟨fun h ↦ ⟨tupleMean w, fun r ↦ sub_eq_zero.mp (norm_eq_zero.mp (h r (Finset.mem_univ r)))⟩,
    ?_⟩
  rintro ⟨v, hv⟩
  have hw : w = fun _ ↦ v := funext hv
  subst hw
  intro r _
  simp [tupleMean_const hN v]

/-- Translation invariance of `consensusDispersion` for `0 < N`. -/
@[simp] theorem consensusDispersion_add_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) (w : Fin N → E) (b : E) :
    consensusDispersion (fun r ↦ w r + b) = consensusDispersion w := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmean : tupleMean (fun r ↦ w r + b) = tupleMean w + b := by
    rw [tupleMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hN0,
      one_smul, ← tupleMean_def]
  simp only [consensusDispersion_def, hmean, add_sub_add_right_eq_sub]

/-- Existence of a minimizing consensus tuple `wStar ∈ S_0 × ⋯ × S_{N-1}` for nonempty finite
candidate sets `S r`. -/
theorem exists_consensusDispersion_minimizer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (S : Fin N → Finset E) (hS : ∀ r : Fin N, (S r).Nonempty) :
    ∃ wStar : Fin N → E, (∀ r : Fin N, wStar r ∈ S r) ∧
      ∀ w : Fin N → E, (∀ r : Fin N, w r ∈ S r) →
        consensusDispersion wStar ≤ consensusDispersion w := by
  classical
  let P : Finset (Fin N → E) := Fintype.piFinset S
  have hP : P.Nonempty :=
    ⟨fun r ↦ (hS r).choose, Fintype.mem_piFinset.mpr fun r ↦ (hS r).choose_spec⟩
  obtain ⟨wStar, hwStarP, hmin⟩ := Finset.exists_min_image P consensusDispersion hP
  exact ⟨wStar, Fintype.mem_piFinset.mp hwStarP,
    fun w hw ↦ hmin w (Fintype.mem_piFinset.mpr hw)⟩

/-! ### §4.3 Local optimization -/

/-- Global partially phased least-squares refinement objective over `{x_j, y_j}_{j ∈ A}`
(`α = -2`). -/
noncomputable def localOptimizationObjective {n : ℕ} (U A : Finset (Fin n))
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ A,
    ((CP (firstHomologIndex i) j - (‖x i - x j‖ ^ 2)⁻¹ - (‖x i - y j‖ ^ 2)⁻¹) ^ 2 +
      (CP (secondHomologIndex i) j - (‖y i - x j‖ ^ 2)⁻¹ - (‖y i - y j‖ ^ 2)⁻¹) ^ 2)

/-- Definitional unfolding of `localOptimizationObjective`. -/
theorem localOptimizationObjective_def {n : ℕ} (U A : Finset (Fin n))
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    localOptimizationObjective U A CP x y =
      ∑ i ∈ U, ∑ j ∈ A,
        ((CP (firstHomologIndex i) j - (‖x i - x j‖ ^ 2)⁻¹ - (‖x i - y j‖ ^ 2)⁻¹) ^ 2 +
          (CP (secondHomologIndex i) j - (‖y i - x j‖ ^ 2)⁻¹ - (‖y i - y j‖ ^ 2)⁻¹) ^ 2) := by rfl

/-- Nonnegativity of `localOptimizationObjective`. -/
theorem localOptimizationObjective_nonneg {n : ℕ} (U A : Finset (Fin n))
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ localOptimizationObjective U A CP x y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Rigid-motion invariance of `localOptimizationObjective` under any Euclidean isometry of `ℝ³`. -/
@[simp, grind =] theorem localOptimizationObjective_comp_isometryEquiv {n : ℕ}
    (U A : Finset (Fin n)) (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    localOptimizationObjective U A CP (g ∘ x) (g ∘ y) =
      localOptimizationObjective U A CP x y := by
  have hnorm : ∀ u v : EuclideanSpace ℝ (Fin 3), ‖g u - g v‖ = ‖u - v‖ := fun u v ↦ by
    simp only [← dist_eq_norm, g.dist_eq]
  simp only [localOptimizationObjective_def, Function.comp_apply, hnorm]

/-- Zero-locus characterization of `localOptimizationObjective`. -/
theorem localOptimizationObjective_eq_zero_iff {n : ℕ} (U A : Finset (Fin n))
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    localOptimizationObjective U A CP x y = 0 ↔
      ∀ i ∈ U, ∀ j ∈ A,
        CP (firstHomologIndex i) j = (‖x i - x j‖ ^ 2)⁻¹ + (‖x i - y j‖ ^ 2)⁻¹ ∧
          CP (secondHomologIndex i) j = (‖y i - x j‖ ^ 2)⁻¹ + (‖y i - y j‖ ^ 2)⁻¹ := by
  rw [localOptimizationObjective_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun j _ ↦ ?_
  set r₁ := CP (firstHomologIndex i) j - (‖x i - x j‖ ^ 2)⁻¹ - (‖x i - y j‖ ^ 2)⁻¹
  set r₂ := CP (secondHomologIndex i) j - (‖y i - x j‖ ^ 2)⁻¹ - (‖y i - y j‖ ^ 2)⁻¹
  constructor
  · intro h
    have hr₁ : r₁ ^ 2 = 0 := by linarith [sq_nonneg r₁, sq_nonneg r₂]
    have hr₂ : r₂ ^ 2 = 0 := by linarith [sq_nonneg r₁, sq_nonneg r₂]
    exact ⟨by linarith [sq_eq_zero_iff.mp hr₁], by linarith [sq_eq_zero_iff.mp hr₂]⟩
  · rintro ⟨h₁, h₂⟩
    have z₁ : r₁ = 0 := by dsimp [r₁]; linarith
    have z₂ : r₂ = 0 := by dsimp [r₂]; linarith
    rw [z₁, z₂]; norm_num

/-- Every solution of `SatisfiesFullContactSystem (-2) U A CA CP CU x y` with `Disjoint U A`
achieves `localOptimizationObjective U A CP x y = 0`. -/
theorem localOptimizationObjective_eq_zero_of_satisfiesFullContactSystem {n : ℕ}
    {U A : Finset (Fin n)} (hUA : Disjoint U A)
    {CA : Matrix (Fin n) (Fin n) ℝ} {CP : Matrix (Fin (2 * n)) (Fin n) ℝ}
    {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} {x y : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hSys : SatisfiesFullContactSystem (-2) U A CA CP CU x y) :
    localOptimizationObjective U A CP x y = 0 := by
  rw [localOptimizationObjective_eq_zero_iff]
  obtain ⟨_, hP, _⟩ := (satisfiesFullContactSystem_def (-2) U A CA CP CU x y).mp hSys
  intro i hi j hj
  obtain ⟨_, _, _, _, h₁, h₂⟩ := hP i hi j hj (fun h ↦ Finset.disjoint_left.mp hUA hi (h ▸ hj))
  simpa only [rpow_neg_two_eq_inv_sq] using And.intro h₁ h₂

/-- Noiseless exactness of `localOptimizationObjective` at `γ = 1`, `α = -2` for disjoint `U` and
`A`. -/
theorem localOptimizationObjective_eq_zero_of_noiseless {n : ℕ} {U A : Finset (Fin n)}
    (hUA : Disjoint U A) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    localOptimizationObjective U A
      (partiallyAmbiguousCountMatrix
        (powerLawUnambiguous 1 (-2) (diploidBeadSeq x y))) x y = 0 := by
  rw [localOptimizationObjective_eq_zero_iff]
  intro i hi j hj
  have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hUA hi (h ▸ hj)
  simp only [partiallyAmbiguousCountMatrix_apply,
    powerLawUnambiguous_apply_of_ne 1 (-2) _ (firstHomologIndex_injective.ne hij),
    powerLawUnambiguous_apply_of_ne 1 (-2) _ (firstHomologIndex_ne_secondHomologIndex i j),
    powerLawUnambiguous_apply_of_ne 1 (-2) _ (firstHomologIndex_ne_secondHomologIndex j i).symm,
    powerLawUnambiguous_apply_of_ne 1 (-2) _ (secondHomologIndex_injective.ne hij),
    diploidBeadSeq_castAdd, diploidBeadSeq_natAdd, one_mul, rpow_neg_two_eq_inv_sq, and_self]

/-- Unconditional pointwise homolog-swap invariance of `localOptimizationObjective` on `A` while
keeping `U` fixed. -/
theorem localOptimizationObjective_eq_of_pointwise_swap {n : ℕ} (U A : Finset (Fin n))
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (x y x' y' : Fin n → EuclideanSpace ℝ (Fin 3))
    (hU : ∀ i ∈ U, x' i = x i ∧ y' i = y i)
    (hA : ∀ j ∈ A, (x' j = x j ∧ y' j = y j) ∨ (x' j = y j ∧ y' j = x j)) :
    localOptimizationObjective U A CP x' y' = localOptimizationObjective U A CP x y := by
  rw [localOptimizationObjective_def, localOptimizationObjective_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hxi, hyi⟩ := hU i hi
  rcases hA j hj with ⟨hxj, hyj⟩ | ⟨hxj, hyj⟩
  · simp only [hxi, hyi, hxj, hyj]
  · simp only [hxi, hyi, hxj, hyj]; ring

/-- Homolog-swap invariance of `localOptimizationObjective` under `swapHomologFirst S x y` and
`swapHomologSecond S x y` for `S ⊆ A` and `IsLocusPartition U A`. -/
theorem localOptimizationObjective_swapHomologs {n : ℕ} {U A S : Finset (Fin n)}
    (hPart : IsLocusPartition U A) (hSA : S ⊆ A) (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective (diploidBeadSeq x y)) :
    localOptimizationObjective U A CP (swapHomologFirst S x y) (swapHomologSecond S x y) =
      localOptimizationObjective U A CP x y := by
  have hUA : Disjoint U A := (isLocusPartition_iff.mp hPart).1
  let CU₀ := powerLawUnambiguous 1 (-2) (diploidBeadSeq x y)
  have hSys := satisfiesFullContactSystem_powerLaw (-2) U A hinj
  have hSys' := (satisfiesFullContactSystem_swapHomologs_iff (-2) hUA hSA
    (ambiguousCountMatrix CU₀) (partiallyAmbiguousCountMatrix CU₀) CU₀ x y).mpr hSys
  obtain ⟨_, hP, _⟩ := (satisfiesFullContactSystem_def (-2) U A _ _ _ x y).mp hSys
  obtain ⟨_, hP', _⟩ := (satisfiesFullContactSystem_def (-2) U A _ _ _
    (swapHomologFirst S x y) (swapHomologSecond S x y)).mp hSys'
  rw [localOptimizationObjective_def, localOptimizationObjective_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hUA hi (h ▸ hj)
  obtain ⟨_, _, _, _, h₁, h₂⟩ := hP i hi j hj hij
  obtain ⟨_, _, _, _, h₁', h₂'⟩ := hP' i hi j hj hij
  simp only [rpow_neg_two_eq_inv_sq] at h₁ h₂ h₁' h₂'
  have sub₁ : CP (firstHomologIndex i) j -
        (‖swapHomologFirst S x y i - swapHomologFirst S x y j‖ ^ 2)⁻¹ -
        (‖swapHomologFirst S x y i - swapHomologSecond S x y j‖ ^ 2)⁻¹ =
      CP (firstHomologIndex i) j - (‖x i - x j‖ ^ 2)⁻¹ - (‖x i - y j‖ ^ 2)⁻¹ := by
    linarith [h₁'.symm.trans h₁]
  have sub₂ : CP (secondHomologIndex i) j -
        (‖swapHomologSecond S x y i - swapHomologFirst S x y j‖ ^ 2)⁻¹ -
        (‖swapHomologSecond S x y i - swapHomologSecond S x y j‖ ^ 2)⁻¹ =
      CP (secondHomologIndex i) j - (‖y i - x j‖ ^ 2)⁻¹ - (‖y i - y j‖ ^ 2)⁻¹ := by
    linarith [h₂'.symm.trans h₂]
  rw [sub₁, sub₂]

end Papers.arxiv_2301_11764

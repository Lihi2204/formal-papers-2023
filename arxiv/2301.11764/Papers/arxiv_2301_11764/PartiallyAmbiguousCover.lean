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

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Papers.arxiv_2301_11764.PartiallyAmbiguousBranches

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Complex Branched Cover, Jacobian Dominance, and Generic Complex Fiber Finiteness

This module proves unit-cube Jacobian nonsingularity across all $n^{12}$ branches, injectivity and
algebraicity of the branched contact pullback via transcendence bases over formal power series,
generic finiteness of the complex fibers of the partial contact map $\psi$, and
$(\mathbb{Z}/n\mathbb{Z})^{12}$ Galois norm descent to nonzero noisy and noiseless base polynomials
for Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas, *3D genome reconstruction from
partially phased Hi-C data* (`arXiv:2301.11764v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.branch_pullback_injective`: injectivity of the formal power-series
  pullback `(branchCoverHom hα m).comp (contactPullbackHom k n)` for every branch `m`.
* `Papers.arxiv_2301_11764.coverRing_polynomial_annihilating`: every coordinate of `CoverRing`
  satisfies a nonzero polynomial over `MvPolynomial TargetIdx ℂ`.
* `Papers.arxiv_2301_11764.ComplexPartialContactPoint`,
  `Papers.arxiv_2301_11764.complexContactImage`,
  `Papers.arxiv_2301_11764.complexPartialContactFiber`: complex algebraic cover $X(\mathbb{C})$
  and fibers of $\psi : X(\mathbb{C}) \to (\mathbb{C}^3 \times \mathbb{C})^6$.
* `Papers.arxiv_2301_11764.targetLeadProd`,
  `Papers.arxiv_2301_11764.complex_partial_contact_fiber_finite`: generic finiteness of complex
  partial contact fibers on a nonempty Zariski-open dense subset of `TargetIdx → ℂ`.
* `Papers.arxiv_2301_11764.exists_noisy_and_noiseless_leadNormPoly`,
  `Papers.arxiv_2301_11764.nonzeroRealSlicePoly`: Galois norm descent producing nonzero complex
  and real polynomials controlling both noisy and noiseless target fibers.

## Source correspondence

* Section 3.2 (, proof of , and
  complex fiber finiteness remark): $6 \times 6$ unit-cube Jacobian nonsingularity, dominance of
  $\psi$ on every branch, and generic finiteness of complex fibers.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11764

open scoped BigOperators
open Set Matrix MvPolynomial

/-! ### Unit-cube $6 \times 6$ Jacobian nonsingularity and branch pullback injectivity -/

private def hollowThreeMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private noncomputable def unitCubeMatrix (γ : ℝ) (ξ η : Fin 6 → ℂ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks
    (-Matrix.diagonal fun i : Fin 3 ↦ ξ (Fin.castAdd 3 i))
    ((γ : ℂ) • (Matrix.diagonal (fun i : Fin 3 ↦ η (Fin.castAdd 3 i)) * hollowThreeMatrix))
    (-(γ : ℂ) • (Matrix.diagonal (fun i : Fin 3 ↦ ξ (Fin.natAdd 3 i)) * hollowThreeMatrix))
    (Matrix.diagonal fun i : Fin 3 ↦ η (Fin.natAdd 3 i))

private lemma real_two_rpow_lt_half_of_neg {α : ℚ} (hα : α < 0) :
    0 < (2 : ℝ) ^ (((α : ℝ) - 2) / 2) ∧ (2 : ℝ) ^ (((α : ℝ) - 2) / 2) < 1 / 2 := by
  have hexp : ((α : ℝ) - 2) / 2 < -1 := by
    have : (α : ℝ) < 0 := Rat.cast_lt_zero.mpr hα; linarith
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp).trans_eq (by norm_num)⟩

private lemma unitCubeMatrix_mulVec_injective {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    {ξ η : Fin 6 → ℂ} (hξ : ∀ i, ‖ξ i‖ = 1) (hη : ∀ i, ‖η i‖ = 1) :
    Function.Injective (unitCubeMatrix γ ξ η).mulVec := by
  change Function.Injective (Matrix.mulVecLin (unitCubeMatrix γ ξ η))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  let u : Fin 3 → ℂ := w ∘ Sum.inl
  let v : Fin 3 → ℂ := w ∘ Sum.inr
  have hu_eq (i : Fin 3) : ξ (Fin.castAdd 3 i) * u i =
      (γ : ℂ) * η (Fin.castAdd 3 i) * ∑ j : Fin 3, (if i = j then 0 else 1) * v j := by
    have hrow : (unitCubeMatrix γ ξ η *ᵥ w) (Sum.inl i) = 0 := by rw [hw]; rfl
    have h1 : (unitCubeMatrix γ ξ η *ᵥ w) (Sum.inl i) = -ξ (Fin.castAdd 3 i) * u i +
        (γ : ℂ) * η (Fin.castAdd 3 i) * ∑ j : Fin 3, (if i = j then 0 else 1) * v j := by
      simp only [unitCubeMatrix, hollowThreeMatrix, Matrix.fromBlocks_mulVec, Sum.elim_inl,
        Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_diagonal,
        Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec, smul_eq_mul]
      congr 1; · ring
      · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, v]; ring
    rw [hrow] at h1; exact eq_of_sub_eq_zero (by linear_combination h1)
  have hv_eq (i : Fin 3) : η (Fin.natAdd 3 i) * v i =
      (γ : ℂ) * ξ (Fin.natAdd 3 i) * ∑ j : Fin 3, (if i = j then 0 else 1) * u j := by
    have hrow : (unitCubeMatrix γ ξ η *ᵥ w) (Sum.inr i) = 0 := by rw [hw]; rfl
    have h2 : (unitCubeMatrix γ ξ η *ᵥ w) (Sum.inr i) =
        -((γ : ℂ) * ξ (Fin.natAdd 3 i) * ∑ j : Fin 3, (if i = j then 0 else 1) * u j) +
          η (Fin.natAdd 3 i) * v i := by
      simp only [unitCubeMatrix, hollowThreeMatrix, Matrix.fromBlocks_mulVec, Sum.elim_inr,
        Pi.add_apply, Matrix.neg_mulVec, Matrix.mulVec_diagonal,
        Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec, smul_eq_mul]
      congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, u]; ring
    rw [hrow] at h2; exact eq_of_sub_eq_zero (by linear_combination -h2)
  let Mu : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ‖u j‖
  let Mv : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ‖v j‖
  have hMu0 : 0 ≤ Mu := le_trans (norm_nonneg (u 0))
    (Finset.le_sup' (fun j : Fin 3 ↦ ‖u j‖) (Finset.mem_univ 0))
  have hhol (z : Fin 3 → ℂ) (Mz : ℝ) (hMz : ∀ j, ‖z j‖ ≤ Mz) (i : Fin 3) :
      ‖∑ j : Fin 3, (if i = j then (0 : ℂ) else 1) * z j‖ ≤ 2 * Mz := by
    rw [Fin.sum_univ_three]
    fin_cases i
    · simpa [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide] using
        (norm_add_le (z 1) (z 2)).trans ((add_le_add (hMz 1) (hMz 2)).trans_eq (by ring))
    · simpa [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
        (norm_add_le (z 0) (z 2)).trans ((add_le_add (hMz 0) (hMz 2)).trans_eq (by ring))
    · simpa [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] using
        (norm_add_le (z 0) (z 1)).trans ((add_le_add (hMz 0) (hMz 1)).trans_eq (by ring))
  have hu_le (i : Fin 3) : ‖u i‖ ≤ 2 * γ * Mv := by
    have hnorm := congrArg norm (hu_eq i)
    rw [norm_mul, norm_mul, norm_mul, hξ, hη, one_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0] at hnorm
    exact hnorm.le.trans ((mul_le_mul_of_nonneg_left
      (hhol v Mv (fun j ↦ Finset.le_sup' (fun k : Fin 3 ↦ ‖v k‖) (Finset.mem_univ j)) i)
      hγ0).trans_eq (by ring))
  have hv_le (i : Fin 3) : ‖v i‖ ≤ 2 * γ * Mu := by
    have hnorm := congrArg norm (hv_eq i)
    rw [norm_mul, norm_mul, norm_mul, hη, hξ, one_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0] at hnorm
    exact hnorm.le.trans ((mul_le_mul_of_nonneg_left
      (hhol u Mu (fun j ↦ Finset.le_sup' (fun k : Fin 3 ↦ ‖u k‖) (Finset.mem_univ j)) i)
      hγ0).trans_eq (by ring))
  have hMu_le : Mu ≤ 2 * γ * Mv := Finset.sup'_le _ _ fun i _ ↦ hu_le i
  have hMv_le : Mv ≤ 2 * γ * Mu := Finset.sup'_le _ _ fun i _ ↦ hv_le i
  have hMu_c : Mu ≤ 4 * γ ^ 2 * Mu :=
    hMu_le.trans ((mul_le_mul_of_nonneg_left hMv_le (by linarith)).trans_eq (by ring))
  have hfour : 4 * γ ^ 2 < 1 := by nlinarith
  have hMu_zero : Mu = 0 := by nlinarith
  have hMv_zero : Mv = 0 := le_antisymm (by nlinarith)
    (le_trans (norm_nonneg (v 0)) (Finset.le_sup' (fun j : Fin 3 ↦ ‖v j‖) (Finset.mem_univ 0)))
  ext (i | i)
  · exact norm_le_zero_iff.mp
      (hMu_zero ▸ Finset.le_sup' (fun k : Fin 3 ↦ ‖u k‖) (Finset.mem_univ i))
  · exact norm_le_zero_iff.mp
      (hMv_zero ▸ Finset.le_sup' (fun k : Fin 3 ↦ ‖v k‖) (Finset.mem_univ i))

private lemma fin6_splitEquiv_unitCubeAnchor :
    (∀ c d : Fin 3, (-(unitCubeAnchor (Fin.castAdd 3 c) d : ℂ)) = if c = d then -1 else 0) ∧
    (∀ c d : Fin 3, (1 - (unitCubeAnchor (Fin.castAdd 3 c) d : ℂ)) = hollowThreeMatrix c d) ∧
    (∀ c d : Fin 3, (-(unitCubeAnchor (Fin.natAdd 3 c) d : ℂ)) = -hollowThreeMatrix c d) ∧
    (∀ c d : Fin 3, (1 - (unitCubeAnchor (Fin.natAdd 3 c) d : ℂ)) = if c = d then 1 else 0) :=
  ⟨fun c d ↦ by rw [unitCubeAnchor_def]; fin_cases c <;> fin_cases d <;> simp,
   fun c d ↦ by rw [unitCubeAnchor_def]; fin_cases c <;> fin_cases d <;> simp [hollowThreeMatrix],
   fun c d ↦ by rw [unitCubeAnchor_def]; fin_cases c <;> fin_cases d <;> simp [hollowThreeMatrix],
   fun c d ↦ by rw [unitCubeAnchor_def]; fin_cases c <;> fin_cases d <;> simp⟩

private lemma linearPart_branchTargetSeries_injective {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) {P : MvPolynomial TargetIdx ℂ}
    (h1 : MvPowerSeries.homogeneousComponent 1
      (MvPowerSeries.subst (branchTargetSeries hα m) (P : MvPowerSeries TargetIdx ℂ)) = 0) :
    MvPolynomial.homogeneousComponent 1 P = 0 := by
  classical
  have ha0 : ∀ idx, MvPowerSeries.constantCoeff (branchTargetSeries hα m idx) = 0 :=
    constantCoeff_branchTargetSeries hα m
  have hord1 : ∀ idx, ((1 : ℕ) : ℕ∞) ≤ (branchTargetSeries hα m idx - 0).order := fun idx ↦ by
    rw [sub_zero, Nat.cast_one]
    exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (ha0 idx)
  have hP_split (w : BaseIdx) :
      MvPowerSeries.coeff (Finsupp.single w 1)
        (MvPowerSeries.subst (branchTargetSeries hα m) (P : MvPowerSeries TargetIdx ℂ)) =
      ∑ idx : TargetIdx, P.coeff (Finsupp.single idx 1) *
        MvPowerSeries.coeff (Finsupp.single w 1) (branchTargetSeries hα m idx) := by
    have hdiff := MvPowerSeries.coeff_subst_sub_subst_of_degree_le
      (P : MvPowerSeries TargetIdx ℂ) ha0 (fun _ ↦ MvPowerSeries.constantCoeff_zero)
      hord1 (e := Finsupp.single w 1) (by simp)
    have hsubst0 : MvPowerSeries.coeff (Finsupp.single w 1)
        (MvPowerSeries.subst (fun _ : TargetIdx ↦ (0 : MvPowerSeries BaseIdx ℂ))
          (P : MvPowerSeries TargetIdx ℂ)) = 0 := by
      have hzero_fun : (fun _ : TargetIdx ↦ (0 : MvPowerSeries BaseIdx ℂ)) = 0 := rfl
      rw [hzero_fun, MvPowerSeries.subst_zero_eq_C_constantCoeff]
      simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply,
        MvPowerSeries.coeff_C,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero)]
    rw [map_sub, hsubst0, sub_zero] at hdiff
    simpa [sub_zero, MvPolynomial.coeff_coe] using hdiff
  have hw_zero (w : BaseIdx) : ∑ idx : TargetIdx, P.coeff (Finsupp.single idx 1) *
      MvPowerSeries.coeff (Finsupp.single w 1) (branchTargetSeries hα m idx) = 0 := by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single w 1)) h1
    rwa [MvPowerSeries.coeff_homogeneousComponent,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp : Finsupp.degree (Finsupp.single w 1) = 1) h,
      MvPowerSeries.coeff_zero, hP_split w] at hc
  have hC_coeff_zero : ∀ i : Fin 6, P.coeff (Finsupp.single (Sum.inr i : TargetIdx) 1) = 0 := by
    let γ : ℝ := (2 : ℝ) ^ (((α : ℝ) - 2) / 2)
    obtain ⟨hγ_pos, hγ_lt⟩ := real_two_rpow_lt_half_of_neg hα
    let ξ : Fin 6 → ℂ := fun i ↦ primRootC (alphaDen α) ^ (m (Sum.inl i) : ℕ)
    let η : Fin 6 → ℂ := fun i ↦ primRootC (alphaDen α) ^ (m (Sum.inr i) : ℕ)
    let u : Fin 3 ⊕ Fin 3 → ℂ := fun
      | Sum.inl c => P.coeff (Finsupp.single (Sum.inr (Fin.castAdd 3 c) : TargetIdx) 1)
      | Sum.inr c => P.coeff (Finsupp.single (Sum.inr (Fin.natAdd 3 c) : TargetIdx) 1)
    have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast (Rat.cast_lt_zero.mpr hα).ne
    have hunit : IsUnit (unitCubeMatrix γ ξ η) :=
      (Matrix.mulVec_injective_iff_isUnit (A := unitCubeMatrix γ ξ η)).mp
        (unitCubeMatrix_mulVec_injective hγ_pos.le hγ_lt
          (fun i ↦ primRootC_pow_norm _ _) (fun i ↦ primRootC_pow_norm _ _))
    have hdet_unit : IsUnit (unitCubeMatrix γ ξ η).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hvecMul_inj : Function.Injective (unitCubeMatrix γ ξ η).vecMul := fun w1 w2 hw ↦ by
      have hunit_tr : IsUnit (unitCubeMatrix γ ξ η)ᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]; exact hdet_unit
      exact Matrix.mulVec_injective_of_isUnit hunit_tr
        (by simpa [Matrix.mulVec_transpose] using hw)
    have hu_vecMul : (unitCubeMatrix γ ξ η).vecMul u = 0 := by
      ext v; have hv0 := hw_zero (Sum.inr v)
      rw [Fintype.sum_sum_type] at hv0
      have hinl_zero : ∑ tc : Fin 6 × Fin 3,
          P.coeff (Finsupp.single (Sum.inl tc : TargetIdx) 1) *
            MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1)
              (branchTargetSeries hα m (Sum.inl tc)) = 0 :=
        Finset.sum_eq_zero fun tc _ ↦ by
          have hsne : (Sum.inl tc : BaseIdx) ≠ Sum.inr v := Sum.inl_ne_inr
          rw [branchTargetSeries_inl, MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦
            absurd ((Finsupp.single_left_inj one_ne_zero).mp h.symm) hsne, mul_zero]
      rw [hinl_zero, zero_add, Fin.sum_univ_add (a := 3) (b := 3)] at hv0
      obtain ⟨hA1, hA2, hA3, hA4⟩ := fin6_splitEquiv_unitCubeAnchor
      rcases v with d | d
      · have hsum_eq :
            (∑ c : Fin 3, P.coeff (Finsupp.single (Sum.inr (Fin.castAdd 3 c) : TargetIdx) 1) *
                MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inl d) : BaseIdx) 1)
                  (branchTargetSeries hα m (Sum.inr (Fin.castAdd 3 c))) +
              ∑ c : Fin 3, P.coeff (Finsupp.single (Sum.inr (Fin.natAdd 3 c) : TargetIdx) 1) *
                MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inl d) : BaseIdx) 1)
                  (branchTargetSeries hα m (Sum.inr (Fin.natAdd 3 c)))) =
              (α : ℂ) * ((unitCubeMatrix γ ξ η).vecMul u (Sum.inl d)) := by
          simp only [coeff_single_branchTargetSeries_inr, Fin.castAdd_lt, ↓reduceIte,
            show ∀ c : Fin 3, ¬((Fin.natAdd 3 c).1 < 3) by intro c; simp,
            Matrix.vecMul, dotProduct, Fintype.sum_sum_type, unitCubeMatrix,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
            Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [u, ξ, hA1 c d]; split_ifs <;> ring
          · refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [u, ξ, γ, hA3 c d]; ring
        rw [hsum_eq, mul_eq_zero] at hv0; exact hv0.resolve_left hαC
      · have hsum_eq :
            (∑ c : Fin 3, P.coeff (Finsupp.single (Sum.inr (Fin.castAdd 3 c) : TargetIdx) 1) *
                MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inr d) : BaseIdx) 1)
                  (branchTargetSeries hα m (Sum.inr (Fin.castAdd 3 c))) +
              ∑ c : Fin 3, P.coeff (Finsupp.single (Sum.inr (Fin.natAdd 3 c) : TargetIdx) 1) *
                MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inr d) : BaseIdx) 1)
                  (branchTargetSeries hα m (Sum.inr (Fin.natAdd 3 c)))) =
              (α : ℂ) * ((unitCubeMatrix γ ξ η).vecMul u (Sum.inr d)) := by
          simp only [coeff_single_branchTargetSeries_inr, Fin.castAdd_lt, ↓reduceIte,
            show ∀ c : Fin 3, ¬((Fin.natAdd 3 c).1 < 3) by intro c; simp,
            Matrix.vecMul, dotProduct, Fintype.sum_sum_type, unitCubeMatrix,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
            Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [u, η, γ, hA2 c d]; ring
          · refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [u, η, hA4 c d]; split_ifs <;> ring
        rw [hsum_eq, mul_eq_zero] at hv0; exact hv0.resolve_left hαC
    have hu0 : u = 0 := hvecMul_inj (by
      change u ᵥ* unitCubeMatrix γ ξ η = 0 ᵥ* unitCubeMatrix γ ξ η
      rw [hu_vecMul, Matrix.zero_vecMul])
    intro i; fin_cases i
    · exact congrFun hu0 (Sum.inl 0)
    · exact congrFun hu0 (Sum.inl 1)
    · exact congrFun hu0 (Sum.inl 2)
    · exact congrFun hu0 (Sum.inr 0)
    · exact congrFun hu0 (Sum.inr 1)
    · exact congrFun hu0 (Sum.inr 2)
  have hT_coeff_zero (tc : Fin 6 × Fin 3) :
      P.coeff (Finsupp.single (Sum.inl tc : TargetIdx) 1) = 0 := by
    have htc0 := hw_zero (Sum.inl tc); rw [Fintype.sum_sum_type] at htc0
    have hinr_zero : ∑ i : Fin 6, P.coeff (Finsupp.single (Sum.inr i : TargetIdx) 1) *
        MvPowerSeries.coeff (Finsupp.single (Sum.inl tc : BaseIdx) 1)
          (branchTargetSeries hα m (Sum.inr i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hC_coeff_zero i, zero_mul]
    rw [hinr_zero, add_zero, Finset.sum_eq_single tc] at htc0
    · rwa [branchTargetSeries_inl, MvPowerSeries.coeff_X,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at htc0
    · intro tc' _ htc'
      have hne : Finsupp.single (Sum.inl tc : BaseIdx) 1 ≠
          Finsupp.single (Sum.inl tc' : BaseIdx) 1 :=
        fun heq ↦ htc' (Sum.inl.inj ((Finsupp.single_left_inj one_ne_zero).mp heq).symm)
      rw [branchTargetSeries_inl, MvPowerSeries.coeff_X,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · simp
  ext d; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hd
  · obtain ⟨tc | i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hd
    · exact hT_coeff_zero tc
    · exact hC_coeff_zero i
  · rfl

/-- Injectivity of the formal power-series pullback `(branchCoverHom hα m).comp
(contactPullbackHom (alphaNum α) (alphaDen α))` on every branch `m`. -/
theorem branch_pullback_injective {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
    Function.Injective
      ((branchCoverHom hα m).comp (contactPullbackHom (alphaNum α) (alphaDen α))) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf; rw [RingHom.mem_ker] at hf; by_contra hf0
  let c0 : TargetIdx → ℂ := fun idx ↦ MvPowerSeries.constantCoeff
    (branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X idx)))
  let P : MvPolynomial TargetIdx ℂ := MvPolynomial.taylor c0 f
  have hP0 : P ≠ 0 := fun h0 ↦ hf0 ((MvPolynomial.taylor_eq_zero (a := c0)).mp h0)
  have hf_eq : f = aeval (fun idx ↦ X idx - C (c0 idx)) P := by
    rw [← MvPolynomial.taylor_neg_taylor c0 f, MvPolynomial.taylor_apply]
    congr 1; ext idx; simp [sub_eq_add_neg]
  have hsubst_zero :
      MvPowerSeries.subst (branchTargetSeries hα m) (P : MvPowerSeries TargetIdx ℂ) = 0 := by
    rw [MvPowerSeries.subst_coe]
    have haeval : aeval (branchTargetSeries hα m) P =
        ((branchCoverHom hα m).comp (contactPullbackHom (alphaNum α) (alphaDen α))) f := by
      rw [hf_eq, ← AlgHom.comp_apply]
      have hhom : (aeval (branchTargetSeries hα m) :
          MvPolynomial TargetIdx ℂ →ₐ[ℂ] MvPowerSeries BaseIdx ℂ) =
          ((branchCoverHom hα m).comp (contactPullbackHom (alphaNum α) (alphaDen α))).comp
            (aeval fun idx ↦ X idx - C (c0 idx)) :=
        MvPolynomial.algHom_ext fun idx ↦ by simp [branchTargetSeries_def, c0]; rfl
      exact AlgHom.congr_fun hhom P
    rw [haeval]; exact hf
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp
    (by simp [MvPowerSeries.order_eq_top_iff, hP0] : (P : MvPowerSeries TargetIdx ℂ).order ≠ ⊤)
  have hp_symm : (P : MvPowerSeries TargetIdx ℂ).order = p := hp.symm
  have ha0 : ∀ idx, MvPowerSeries.constantCoeff (branchTargetSeries hα m idx) = 0 :=
    constantCoeff_branchTargetSeries hα m
  have ha : MvPowerSeries.HasSubst (branchTargetSeries hα m) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  rcases Nat.eq_zero_or_pos p with rfl | _
  · have hc_ne : MvPowerSeries.constantCoeff (P : MvPowerSeries TargetIdx ℂ) ≠ 0 := fun hc ↦ by
      have := MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hc; simp [hp_symm] at this
    have hc_subst : MvPowerSeries.constantCoeff
        (MvPowerSeries.subst (branchTargetSeries hα m) (P : MvPowerSeries TargetIdx ℂ)) =
        MvPowerSeries.constantCoeff (P : MvPowerSeries TargetIdx ℂ) := by
      classical
      rw [MvPowerSeries.constantCoeff_subst ha, finsum_eq_single _ 0]
      · simp [MvPolynomial.constantCoeff_eq]
      · intro d hd; obtain ⟨idx, hidx⟩ := Finsupp.support_nonempty_iff.mpr hd
        rw [Finsupp.prod, map_prod, Finset.prod_eq_zero hidx (by
          rw [map_pow, ha0 idx, zero_pow (Finsupp.mem_support_iff.mp hidx)]), smul_zero]
    rw [hsubst_zero, map_zero] at hc_subst; exact hc_ne hc_subst.symm
  · have hcomp_ne : MvPolynomial.homogeneousComponent p P ≠ 0 := by
      obtain ⟨d, hd_ne, hd_deg⟩ := (MvPowerSeries.order_eq_nat.mp hp_symm).1
      intro hcomp0; have hcd := congrArg (fun q : MvPolynomial TargetIdx ℂ ↦ q.coeff d) hcomp0
      rw [MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left_iff.mpr fun h ↦ absurd hd_deg h, AddMonoidAlgebra.coeff_zero] at hcd
      rw [MvPolynomial.coeff_coe] at hd_ne; exact hd_ne hcd
    let linForm : TargetIdx → MvPolynomial BaseIdx ℂ := fun idx ↦
      MvPowerSeries.homogeneousComponentPolynomial 1 (branchTargetSeries hα m idx)
    have hlin_coe : ∀ idx, MvPowerSeries.homogeneousComponent 1 (branchTargetSeries hα m idx) =
        (linForm idx : MvPowerSeries BaseIdx ℂ) := fun idx ↦
      (MvPowerSeries.coe_homogeneousComponentPolynomial 1 _).symm
    have hhom_subst := MvPowerSeries.homogeneousComponent_subst_eq_coe_aeval
      (le_of_eq hp) ha ha0 hlin_coe
    have hpolP : MvPowerSeries.homogeneousComponentPolynomial p (P : MvPowerSeries TargetIdx ℂ) =
        MvPolynomial.homogeneousComponent p P := by
      apply MvPolynomial.coe_injective
      rw [MvPowerSeries.coe_homogeneousComponentPolynomial,
        ← MvPolynomial.coe_homogeneousComponent]
    rw [hsubst_zero, map_zero, hpolP] at hhom_subst
    have haeval_zero : aeval linForm (MvPolynomial.homogeneousComponent p P) = 0 :=
      MvPolynomial.coe_eq_zero_iff.mp hhom_subst.symm
    let M_lin : Matrix TargetIdx BaseIdx ℂ := fun idx w ↦ (linForm idx).coeff (Finsupp.single w 1)
    have hlin_hom (idx : TargetIdx) : linForm idx = ∑ w : BaseIdx, C (M_lin idx w) * X w := by
      have hhom1 : (linForm idx).IsHomogeneous 1 :=
        MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial 1 _
      conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hhom1,
        MvPolynomial.homogeneousComponent_one_eq_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [M_lin, Algebra.smul_def]
    have hM_mulVec_inj : Function.Injective M_lin.vecMul := fun u1 u2 h12 ↦ by
      suffices hdiff : u1 - u2 = 0 from sub_eq_zero.mp hdiff
      set u := u1 - u2
      have hu : M_lin.vecMul u = 0 := by
        rw [Matrix.vecMul_eq_sum]
        calc ∑ idx, u idx • M_lin idx
            = ∑ idx, u1 idx • M_lin idx - ∑ idx, u2 idx • M_lin idx := by
              simp [u, sub_smul, Finset.sum_sub_distrib]
          _ = M_lin.vecMul u1 - M_lin.vecMul u2 := by simp [Matrix.vecMul_eq_sum]
          _ = 0 := sub_eq_zero.mpr h12
      let Q1 : MvPolynomial TargetIdx ℂ := ∑ idx : TargetIdx, C (u idx) * X idx
      have hQ1_hom : MvPolynomial.homogeneousComponent 1 Q1 = Q1 :=
        MvPolynomial.homogeneousComponent_eq_self <|
          MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ ↦ by
            simpa using (MvPolynomial.isHomogeneous_C TargetIdx (u idx)).mul
              (MvPolynomial.isHomogeneous_X ℂ idx)
      have hQ1_subst : MvPowerSeries.homogeneousComponent 1
          (MvPowerSeries.subst (branchTargetSeries hα m) (Q1 : MvPowerSeries TargetIdx ℂ)) =
          0 := by
        have hQ1_ord : (1 : ℕ∞) ≤ (Q1 : MvPowerSeries TargetIdx ℂ).order :=
          MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
            (by simp [Q1, MvPolynomial.constantCoeff_coe])
        rw [MvPowerSeries.homogeneousComponent_subst_eq_coe_aeval hQ1_ord ha ha0 hlin_coe]
        have hpol : MvPowerSeries.homogeneousComponentPolynomial 1
            (Q1 : MvPowerSeries TargetIdx ℂ) = Q1 := by
          apply MvPolynomial.coe_injective
          rw [MvPowerSeries.coe_homogeneousComponentPolynomial,
            ← MvPolynomial.coe_homogeneousComponent, hQ1_hom]
        rw [hpol]
        have hbind : aeval linForm Q1 = 0 := by
          simp only [Q1, map_sum, map_mul, aeval_C, aeval_X, hlin_hom, MvPolynomial.algebraMap_eq]
          calc ∑ idx : TargetIdx, C (u idx) * ∑ w : BaseIdx, C (M_lin idx w) * X w
              = ∑ w : BaseIdx, C (∑ idx : TargetIdx, u idx * M_lin idx w) * X w := by
                simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [← Finset.sum_mul, map_sum]
            _ = ∑ w : BaseIdx, C ((M_lin.vecMul u) w) * X w := rfl
            _ = 0 := by simp [hu]
        have hcoe0 : ((aeval linForm Q1 : MvPolynomial BaseIdx ℂ) :
            MvPowerSeries BaseIdx ℂ) = 0 := by rw [hbind]; rfl
        simpa [MvPolynomial.coe_homogeneousComponent] using hcoe0
      have hQ1_zero : Q1 = 0 := by
        simpa [hQ1_hom] using linearPart_branchTargetSeries_injective hα m hQ1_subst
      ext idx; classical
      have hc := congrArg (fun q : MvPolynomial TargetIdx ℂ ↦
        q.coeff (Finsupp.single idx 1)) hQ1_zero
      simp only [Q1, coeff_sum, coeff_C_mul, MvPolynomial.coeff_X,
        AddMonoidAlgebra.coeff_zero] at hc
      rw [Finset.sum_eq_single idx] at hc
      · simpa using hc
      · intro idx' _ hne
        simp [show Finsupp.single idx' 1 ≠ Finsupp.single idx 1 from
          fun h ↦ hne ((Finsupp.single_left_inj one_ne_zero).mp h)]
      · simp
    let eTB : TargetIdx ≃ BaseIdx := Fintype.equivOfCardEq (by decide)
    let M_sq : Matrix TargetIdx TargetIdx ℂ := Matrix.reindex (Equiv.refl _) eTB.symm M_lin
    have hM_sq_tr_inj : Function.Injective M_sqᵀ.mulVecLin := fun u1 u2 h12 ↦ by
      apply hM_mulVec_inj; ext w
      have hw := congrFun (show M_sq.vecMul u1 = M_sq.vecMul u2 by
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using h12) (eTB.symm w)
      simpa [M_sq, Matrix.vecMul, dotProduct] using hw
    have hM_sq_unit : IsUnit M_sq := by
      rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact (Matrix.mulVec_injective_iff_isUnit (A := M_sqᵀ)).mp hM_sq_tr_inj
    let Minv : Matrix BaseIdx TargetIdx ℂ := fun w idx ↦ (M_sq⁻¹) (eTB.symm w) idx
    have hM_Minv : M_lin * Minv = 1 := by
      ext idx1 idx2
      have hmul : (M_sq * M_sq⁻¹) idx1 idx2 = (1 : Matrix TargetIdx TargetIdx ℂ) idx1 idx2 := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_sq_unit)]
      rw [← hmul, Matrix.mul_apply, Matrix.mul_apply, ← eTB.symm.sum_comp]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [M_sq, Minv]
    let invForm : BaseIdx → MvPolynomial TargetIdx ℂ := fun w ↦
      ∑ idx : TargetIdx, C (Minv w idx) * X idx
    have hright_inv : (aeval invForm).comp (aeval linForm) = AlgHom.id ℂ _ := by
      refine MvPolynomial.algHom_ext fun idx1 ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, hlin_hom, map_sum, map_mul,
        aeval_C, MvPolynomial.algebraMap_eq, invForm]
      calc ∑ w : BaseIdx, C (M_lin idx1 w) * ∑ idx2 : TargetIdx, C (Minv w idx2) * X idx2
          = ∑ idx2 : TargetIdx, C (∑ w : BaseIdx, M_lin idx1 w * Minv w idx2) * X idx2 := by
            simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx2 _ ↦ ?_
            rw [← Finset.sum_mul, map_sum]
        _ = ∑ idx2 : TargetIdx, C ((M_lin * Minv) idx1 idx2) * X idx2 := rfl
        _ = X idx1 := by
            classical
            rw [hM_Minv, Finset.sum_eq_single idx1 (fun idx2 _ hne ↦ by
              simp [Matrix.one_apply_ne' hne]) (by simp)]; simp
    exact hcomp_ne <| by
      calc MvPolynomial.homogeneousComponent p P
          = aeval invForm (aeval linForm (MvPolynomial.homogeneousComponent p P)) := by
            simpa using (AlgHom.congr_fun hright_inv (MvPolynomial.homogeneousComponent p P)).symm
        _ = 0 := by rw [haeval_zero, map_zero]

/-! ### Character orthogonality, transcendence-basis algebraicity, and Galois norm descent -/

private lemma sum_primRootC_pow_sub {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    (∑ m : Fin n, (primRootC n ^ (m : ℕ)) ^ (a : ℕ) *
      (primRootC n ^ (m : ℕ))⁻¹ ^ (b : ℕ)) = if a = b then (n : ℂ) else 0 := by
  have hterm (m : Fin n) :
      (primRootC n ^ (m : ℕ)) ^ (a : ℕ) * (primRootC n ^ (m : ℕ))⁻¹ ^ (b : ℕ) =
        (primRootC n ^ (a : ℕ) * (primRootC n ^ (b : ℕ))⁻¹) ^ (m : ℕ) := by
    rw [mul_pow, inv_pow, inv_pow]; simp only [← pow_mul, mul_comm]
  simp_rw [hterm]
  set r : ℂ := primRootC n ^ (a : ℕ) * (primRootC n ^ (b : ℕ))⁻¹
  by_cases hab : a = b
  · subst hab; simp [show r = 1 from mul_inv_cancel₀ (pow_ne_zero _ (primRootC_ne_zero n))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hne_a : primRootC n ^ (a : ℕ) ≠ 0 := pow_ne_zero _ (primRootC_ne_zero n)
    have hne_b : primRootC n ^ (b : ℕ) ≠ 0 := pow_ne_zero _ (primRootC_ne_zero n)
    have hr_ne : r ≠ 1 := fun hr1 ↦ by
      have hpow_eq : primRootC n ^ (a : ℕ) = primRootC n ^ (b : ℕ) := by
        calc primRootC n ^ (a : ℕ) = r * primRootC n ^ (b : ℕ) := by
              simp [r, inv_mul_cancel_right₀ hne_b]
          _ = primRootC n ^ (b : ℕ) := by rw [hr1, one_mul]
      rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
      · exact primRootC_pow_ne_one (Nat.sub_pos_of_lt hlt) ((Nat.sub_le _ _).trans_lt b.2) <|
          mul_left_cancel₀ hne_a (by rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow_eq])
      · exact hab (Fin.ext heq)
      · exact primRootC_pow_ne_one (Nat.sub_pos_of_lt hgt) ((Nat.sub_le _ _).trans_lt a.2) <|
          mul_left_cancel₀ hne_b (by rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, ← hpow_eq])
    have hr_pow_n : r ^ n = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (a : ℕ) n, mul_comm (b : ℕ) n,
        pow_mul, pow_mul, primRootC_pow_self hn, one_pow, one_pow, inv_one, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ r ^ m) n]
    have hgeom := geom_sum_mul r n; rw [hr_pow_n, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

private lemma sum_branch_primRootC_orthog {n : ℕ} (hn : 0 < n) (a b : Fin 6 ⊕ Fin 6 → Fin n) :
    (∑ m : Fin 6 ⊕ Fin 6 → Fin n, ∏ j : Fin 6 ⊕ Fin 6,
      (primRootC n ^ (m j : ℕ)) ^ (a j : ℕ) * (primRootC n ^ (m j : ℕ))⁻¹ ^ (b j : ℕ)) =
      if a = b then (n : ℂ) ^ 12 else 0 := by
  rw [(Fintype.prod_sum fun (j : Fin 6 ⊕ Fin 6) (mj : Fin n) ↦
    (primRootC n ^ (mj : ℕ)) ^ (a j : ℕ) * (primRootC n ^ (mj : ℕ))⁻¹ ^ (b j : ℕ)).symm]
  simp_rw [sum_primRootC_pow_sub hn]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, Finset.prod_const]
    rw [show (Finset.univ : Finset (Fin 6 ⊕ Fin 6)).card = 12 by decide]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

private noncomputable def coverRootVar : Fin 6 ⊕ Fin 6 → MvPolynomial CoverIdx ℂ
  | Sum.inl i => X (Sum.inr (Sum.inl i))
  | Sum.inr i => X (Sum.inr (Sum.inr i))

private noncomputable def coverRootQ : Fin 6 ⊕ Fin 6 → MvPolynomial BaseIdx ℂ
  | Sum.inl i => quadricXPoly i
  | Sum.inr i => quadricYPoly i

private lemma coverRing_reduce_mod_collision {k n : ℕ} (hn : 0 < n) (x : CoverRing k n) :
    ∃ (N : ℕ) (P : (Fin 6 ⊕ Fin 6 → Fin n) → MvPolynomial BaseIdx ℂ),
      baseToCoverHom k n collisionProdPoly ^ N * x =
        ∑ a : Fin 6 ⊕ Fin 6 → Fin n,
          baseToCoverHom k n (P a) *
            ∏ j : Fin 6 ⊕ Fin 6,
              Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hroot_rel (j : Fin 6 ⊕ Fin 6) :
      Ideal.Quotient.mk (coverIdeal k n) (rename Sum.inl (coverRootQ j) ^ k * coverRootVar j ^ n) =
        1 := by
    rcases j with i | i
    · exact coverRing_quadricX_mul_pow_eq_one k n i
    · exact coverRing_quadricY_mul_pow_eq_one k n i
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    let e : Fin 6 ⊕ Fin 6 → ℕ
      | Sum.inl i => d (Sum.inr (Sum.inl i)) | Sum.inr i => d (Sum.inr (Sum.inr i))
    let a : Fin 6 ⊕ Fin 6 → Fin n := fun j ↦ ⟨e j % n, Nat.mod_lt _ hn⟩
    let qdiv : Fin 6 ⊕ Fin 6 → ℕ := fun j ↦ e j / n
    let N : ℕ := k * Finset.univ.sup qdiv
    let baseMon : MvPolynomial BaseIdx ℂ := C c * ∏ b : BaseIdx, X b ^ d (Sum.inl b)
    let remPoly : MvPolynomial BaseIdx ℂ :=
      baseMon * ∏ j : Fin 6 ⊕ Fin 6, (coverRootQ j) ^ (N - k * qdiv j)
    refine ⟨N, fun a' ↦ if a' = a then remPoly else 0, ?_⟩
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by
      simp [ite_eq_right_iff.mpr fun h ↦ absurd h ha']) (by simp)]
    simp only [↓reduceIte]
    have hcol_prod : collisionProdPoly = ∏ j : Fin 6 ⊕ Fin 6, coverRootQ j := by
      rw [collisionProdPoly_def, Fintype.prod_sum_type]; simp [coverRootQ, Finset.prod_mul_distrib]
    have hmon_decomp : monomial d c =
        rename Sum.inl baseMon * ∏ j : Fin 6 ⊕ Fin 6, coverRootVar j ^ e j := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
      simp only [baseMon, map_mul, map_prod, rename_C, map_pow, rename_X, mul_assoc]
      congr 2
    have hfactor (j : Fin 6 ⊕ Fin 6) :
        baseToCoverHom k n (coverRootQ j) ^ N *
          Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ e j =
        baseToCoverHom k n (coverRootQ j ^ (N - k * qdiv j)) *
          Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ) := by
      have hle_N : k * qdiv j ≤ N := Nat.mul_le_mul_left k (Finset.le_sup (Finset.mem_univ j))
      conv_lhs => rw [show N = (N - k * qdiv j) + k * qdiv j from (Nat.sub_add_cancel hle_N).symm,
        pow_add, show e j = n * qdiv j + (a j : ℕ) from (Nat.div_add_mod (e j) n).symm, pow_add]
      rw [map_pow]
      have hrel_pow : baseToCoverHom k n (coverRootQ j) ^ (k * qdiv j) *
          Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (n * qdiv j) = 1 := by
        rw [pow_mul, pow_mul, ← mul_pow]
        have h1 := hroot_rel j; simp only [map_mul, map_pow] at h1
        rw [show baseToCoverHom k n (coverRootQ j) ^ k *
          Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ n = 1 by simpa using h1, one_pow]
      calc (baseToCoverHom k n (coverRootQ j) ^ (N - k * qdiv j) *
              baseToCoverHom k n (coverRootQ j) ^ (k * qdiv j)) *
            (Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (n * qdiv j) *
              Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ))
          = baseToCoverHom k n (coverRootQ j) ^ (N - k * qdiv j) *
              (baseToCoverHom k n (coverRootQ j) ^ (k * qdiv j) *
                Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (n * qdiv j)) *
              Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ) := by ring
        _ = _ := by rw [hrel_pow, mul_one]
    rw [hmon_decomp, map_mul, ← baseToCoverHom_apply, map_prod,
      show baseToCoverHom k n collisionProdPoly ^ N =
        ∏ j, baseToCoverHom k n (coverRootQ j) ^ N by rw [hcol_prod, map_prod, Finset.prod_pow]]
    simp_rw [map_pow]
    calc (∏ j, baseToCoverHom k n (coverRootQ j) ^ N) *
          (baseToCoverHom k n baseMon *
            ∏ j, Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ e j)
        = baseToCoverHom k n baseMon * ∏ j, (baseToCoverHom k n (coverRootQ j) ^ N *
            Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ e j) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = baseToCoverHom k n baseMon * ∏ j, (baseToCoverHom k n (coverRootQ j ^ (N - k * qdiv j)) *
            Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ)) := by
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ hfactor j
      _ = baseToCoverHom k n remPoly *
            ∏ j, Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ) := by
          rw [Finset.prod_mul_distrib]; simp [remPoly, map_mul, map_prod]; ring
  | add p q hp hq =>
    obtain ⟨N1, P1, h1⟩ := hp; obtain ⟨N2, P2, h2⟩ := hq
    refine ⟨N1 + N2, fun a ↦ collisionProdPoly ^ N2 * P1 a + collisionProdPoly ^ N1 * P2 a, ?_⟩
    rw [map_add, mul_add]
    have heq1 : baseToCoverHom k n collisionProdPoly ^ (N1 + N2) *
        Ideal.Quotient.mk (coverIdeal k n) p =
        ∑ a, baseToCoverHom k n (collisionProdPoly ^ N2 * P1 a) *
          ∏ j, Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ) := by
      rw [pow_add, mul_comm (baseToCoverHom k n collisionProdPoly ^ N1), mul_assoc, h1,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, map_pow]; ring
    have heq2 : baseToCoverHom k n collisionProdPoly ^ (N1 + N2) *
        Ideal.Quotient.mk (coverIdeal k n) q =
        ∑ a, baseToCoverHom k n (collisionProdPoly ^ N1 * P2 a) *
          ∏ j, Ideal.Quotient.mk (coverIdeal k n) (coverRootVar j) ^ (a j : ℕ) := by
      rw [pow_add, mul_assoc, h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, map_pow]; ring
    rw [heq1, heq2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_add, add_mul]

private lemma branch_orthog_coeff {α : ℚ} (hα : α < 0)
    {x : CoverRing (alphaNum α) (alphaDen α)} {N : ℕ}
    {P : (Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) → MvPolynomial BaseIdx ℂ}
    (hNP : baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * x =
      ∑ a, baseToCoverHom (alphaNum α) (alphaDen α) (P a) *
        ∏ j, Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (coverRootVar j) ^ (a j : ℕ))
    (b : Fin 6 ⊕ Fin 6 → Fin (alphaDen α))
    (hsum0 : (∑ m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
      (∏ j, (primRootC (alphaDen α) ^ (m j : ℕ))⁻¹ ^ (b j : ℕ)) •
        branchCoverHom hα m
          (baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * x)) = 0) :
    P b = 0 := by
  have hn : 0 < alphaDen α := alphaDen_pos α
  have hbranch_root (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (j : Fin 6 ⊕ Fin 6) :
      branchCoverHom hα m
          (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (coverRootVar j)) =
        (primRootC (alphaDen α) ^ (m j : ℕ)) •
          (match j with | Sum.inl i => baseBranchR α i | Sum.inr i => baseBranchS α i) := by
    rcases j with i | i <;> simp [coverRootVar]
  have hbranch (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
      branchCoverHom hα m
          (baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * x) =
        ∑ a : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
          (∏ j, (primRootC (alphaDen α) ^ (m j : ℕ)) ^ (a j : ℕ)) •
            (taylorAtUnitCube (P a) * ∏ j,
              (match j with | Sum.inl i => baseBranchR α i | Sum.inr i => baseBranchS α i) ^
                (a j : ℕ)) := by
    rw [hNP, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, branchCoverHom_baseToCoverHom, map_prod]
    simp_rw [map_pow, hbranch_root, smul_pow, Finset.prod_smul, mul_smul_comm]
  simp_rw [hbranch, Finset.smul_sum, smul_smul] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hswap (a : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
      (∑ m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
        ((∏ j, (primRootC (alphaDen α) ^ (m j : ℕ))⁻¹ ^ (b j : ℕ)) *
          (∏ j, (primRootC (alphaDen α) ^ (m j : ℕ)) ^ (a j : ℕ))) •
            (taylorAtUnitCube (P a) * ∏ j,
              (match j with | Sum.inl i => baseBranchR α i | Sum.inr i => baseBranchS α i) ^
                (a j : ℕ))) =
      (if a = b then (alphaDen α : ℂ) ^ 12 else 0) •
        (taylorAtUnitCube (P a) * ∏ j,
          (match j with | Sum.inl i => baseBranchR α i | Sum.inr i => baseBranchS α i) ^
            (a j : ℕ)) := by
    rw [← Finset.sum_smul]; congr 1; rw [← sum_branch_primRootC_orthog hn a b]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hswap] at hsum0
  rw [Finset.sum_eq_single b (fun a _ hab ↦ by
    simp [ite_eq_right_iff.mpr fun h ↦ absurd h hab]) (by simp),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hsum0
  have hn12 : ((alphaDen α : ℂ) ^ 12) ≠ 0 := pow_ne_zero 12 (Nat.cast_ne_zero.mpr hn.ne')
  have hterm0 : taylorAtUnitCube (P b) * ∏ j : Fin 6 ⊕ Fin 6,
      (match j with | Sum.inl i => baseBranchR α i | Sum.inr i => baseBranchS α i) ^ (b j : ℕ) =
      0 := by
    have := congrArg (fun s : MvPowerSeries BaseIdx ℂ ↦ (((alphaDen α : ℂ) ^ 12)⁻¹) • s) hsum0
    simpa [smul_smul, inv_mul_cancel₀ hn12] using this
  have hprod_unit : IsUnit (∏ j : Fin 6 ⊕ Fin 6,
      (match j with | Sum.inl i => baseBranchR α i | Sum.inr i => baseBranchS α i) ^ (b j : ℕ)) :=
    IsUnit.prod_iff.mpr fun j _ ↦ by
      rcases j with i | i
      · exact (isUnit_baseBranchR hα i).pow _
      · exact (isUnit_baseBranchS hα i).pow _
  exact taylorAtUnitCube_injective
    (by simpa using hprod_unit.mul_left_eq_zero.mp hterm0)

private lemma branchCoverHom_jointly_injective {α : ℚ} (hα : α < 0)
    {x : CoverRing (alphaNum α) (alphaDen α)}
    (hx : ∀ m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α), branchCoverHom hα m x = 0) : x = 0 := by
  obtain ⟨N, P, hNP⟩ := coverRing_reduce_mod_collision (alphaDen_pos α) x
  have hP0 (b : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) : P b = 0 :=
    branch_orthog_coeff hα hNP b
      (Finset.sum_eq_zero fun m _ ↦ by rw [map_mul, hx m, mul_zero, smul_zero])
  have hmul0 : baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * x = 0 := by
    rw [hNP]; exact Finset.sum_eq_zero fun b _ ↦ by simp [hP0 b]
  exact ((isUnit_baseToCoverHom_collisionProdPoly (alphaNum_pos hα)).pow N).mul_right_eq_zero.mp
    hmul0

private lemma exists_collision_pow_mul_eq_base_of_branch_const {α : ℚ} (hα : α < 0)
    (x : CoverRing (alphaNum α) (alphaDen α))
    (hconst : ∀ m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
      branchCoverHom hα m x = branchCoverHom hα (fun _ ↦ ⟨0, alphaDen_pos α⟩) x) :
    ∃ (N : ℕ) (Q : MvPolynomial BaseIdx ℂ),
      baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * x =
        baseToCoverHom (alphaNum α) (alphaDen α) Q := by
  let z0 : Fin 6 ⊕ Fin 6 → Fin (alphaDen α) := fun _ ↦ ⟨0, alphaDen_pos α⟩
  obtain ⟨N, P, hNP⟩ := coverRing_reduce_mod_collision (alphaDen_pos α) x
  have hP_ne_z0 (b : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (hb : b ≠ z0) : P b = 0 := by
    refine branch_orthog_coeff hα hNP b ?_
    have hconst_m (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
        branchCoverHom hα m (baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * x) =
          taylorAtUnitCube (collisionProdPoly ^ N) * branchCoverHom hα z0 x := by
      rw [map_mul, ← map_pow, branchCoverHom_baseToCoverHom, hconst m]
    simp_rw [hconst_m, ← Finset.sum_smul]
    have horth := sum_branch_primRootC_orthog (alphaDen_pos α) z0 b
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb] at horth
    have hsum_s : (∑ m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
        ∏ j, (primRootC (alphaDen α) ^ (m j : ℕ))⁻¹ ^ (b j : ℕ)) = 0 := by
      simpa [z0] using horth
    rw [hsum_s, zero_smul]
  refine ⟨N, P z0, ?_⟩
  rw [hNP, Finset.sum_eq_single z0 (fun b _ hb ↦ by simp [hP_ne_z0 b hb]) (by simp)]
  simp [z0]

private lemma algHom_aeval_map {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) (x : A) (p : Polynomial A) :
    g (Polynomial.aeval x p) = Polynomial.aeval (g x) (p.map g.toRingHom) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  change g.toRingHom (Polynomial.eval₂ (algebraMap A A) x p) = _
  rw [Polynomial.hom_eval₂]
  have hcomp : g.toRingHom.comp (algebraMap A A) = (algebraMap B B).comp g.toRingHom := by
    ext a; simp
  rw [hcomp]; rfl

/-- Every coordinate generator of `CoverRing` satisfies a nonzero polynomial with coefficients in
`MvPolynomial TargetIdx ℂ`, and `contactPullbackHom` is injective. -/
theorem coverRing_polynomial_annihilating {α : ℚ} (hα : α < 0) :
    Function.Injective (contactPullbackHom (alphaNum α) (alphaDen α)) ∧
      (∀ idx : CoverIdx,
        ∃ p : Polynomial (MvPolynomial TargetIdx ℂ), p ≠ 0 ∧
          Polynomial.aeval (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X idx))
            (p.map (contactPullbackHom (alphaNum α) (alphaDen α)).toRingHom) = 0) := by
  have hk : 0 < alphaNum α := alphaNum_pos hα
  have hn : 0 < alphaDen α := alphaDen_pos α
  let φ := contactPullbackHom (alphaNum α) (alphaDen α)
  have hφ_inj : Function.Injective φ :=
    Function.Injective.of_comp (f := branchCoverHom hα (fun _ ↦ ⟨0, hn⟩))
      (branch_pullback_injective hα (fun _ ↦ ⟨0, hn⟩))
  refine ⟨hφ_inj, fun idx ↦ ?_⟩
  have hbranch_alg (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
      ∃ q : Polynomial (MvPolynomial TargetIdx ℂ), q ≠ 0 ∧
        Polynomial.aeval
            (branchCoverHom hα m (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X idx)))
          (q.map ((branchCoverHom hα m).comp φ).toRingHom) = 0 := by
    have : IsDomain (MvPowerSeries BaseIdx ℂ) := NoZeroDivisors.to_isDomain _
    let ψ := (branchCoverHom hα m).comp φ
    have hψ_inj : Function.Injective ψ := branch_pullback_injective hα m
    let gen : CoverIdx → MvPowerSeries BaseIdx ℂ := fun j ↦
      branchCoverHom hα m (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X j))
    let E : Subalgebra ℂ (MvPowerSeries BaseIdx ℂ) := Algebra.adjoin ℂ (Set.range gen)
    have : IsDomain E := NoZeroDivisors.to_isDomain _
    let xBase : BaseIdx → E := fun b ↦ ⟨gen (Sum.inl b), Algebra.subset_adjoin ⟨Sum.inl b, rfl⟩⟩
    let sBase : Set E := Set.range xBase
    let Abase : Subalgebra ℂ E := Algebra.adjoin ℂ sBase
    have : IsDomain Abase := NoZeroDivisors.to_isDomain _
    have halg_gen (j : CoverIdx) :
        IsAlgebraic Abase (⟨gen j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : E) := by
      rcases j with b | (i | i)
      · exact isAlgebraic_algebraMap (⟨xBase b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ : Abase)
      · let a : Abase := MvPolynomial.aeval
          (fun b : BaseIdx ↦ (⟨xBase b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ : Abase)) (quadricXPoly i)
        have ha_val : ((a : E) : MvPowerSeries BaseIdx ℂ) = taylorAtUnitCube (quadricXPoly i) := by
          have hhom : E.val.comp (Abase.val.comp
              (MvPolynomial.aeval fun b : BaseIdx ↦
                (⟨xBase b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ : Abase))) = taylorAtUnitCube :=
            MvPolynomial.algHom_ext fun b ↦ by simp [xBase, gen]
          exact AlgHom.congr_fun hhom (quadricXPoly i)
        have hak_ne : a ^ alphaNum α ≠ 0 := pow_ne_zero (alphaNum α) fun ha0 ↦
          quadricXPoly_ne_zero i <| taylorAtUnitCube_injective <| by
            rw [map_zero, ← ha_val, ha0]; rfl
        refine ⟨Polynomial.C (a ^ alphaNum α) * Polynomial.X ^ alphaDen α - 1, ?_, ?_⟩
        · intro hp0
          have hc := congrArg (fun p : Polynomial Abase ↦ p.coeff (alphaDen α)) hp0
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, Polynomial.coeff_one,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne', sub_zero,
            Polynomial.coeff_zero] at hc
          exact hak_ne hc
        · apply Subtype.ext
          simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
            Subalgebra.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_comp, RingHom.coe_coe,
            Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_one,
            ZeroMemClass.coe_zero]
          have hrel : taylorAtUnitCube (quadricXPoly i) ^ alphaNum α *
              gen (Sum.inr (Sum.inl i)) ^ alphaDen α = 1 := by
            have := congrArg (branchCoverHom hα m)
              (coverRing_quadricX_mul_pow_eq_one (alphaNum α) (alphaDen α) i)
            simpa [gen, ← baseToCoverHom_apply, branchCoverHom_baseToCoverHom] using this
          have ha_eq : ((Abase.val a : E) : MvPowerSeries BaseIdx ℂ) =
              taylorAtUnitCube (quadricXPoly i) := ha_val
          rw [ha_eq, hrel, sub_self]
      · let a : Abase := MvPolynomial.aeval
          (fun b : BaseIdx ↦ (⟨xBase b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ : Abase)) (quadricYPoly i)
        have ha_val : ((a : E) : MvPowerSeries BaseIdx ℂ) = taylorAtUnitCube (quadricYPoly i) := by
          have hhom : E.val.comp (Abase.val.comp
              (MvPolynomial.aeval fun b : BaseIdx ↦
                (⟨xBase b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ : Abase))) = taylorAtUnitCube :=
            MvPolynomial.algHom_ext fun b ↦ by simp [xBase, gen]
          exact AlgHom.congr_fun hhom (quadricYPoly i)
        have hak_ne : a ^ alphaNum α ≠ 0 := pow_ne_zero (alphaNum α) fun ha0 ↦
          quadricYPoly_ne_zero i <| taylorAtUnitCube_injective <| by
            rw [map_zero, ← ha_val, ha0]; rfl
        refine ⟨Polynomial.C (a ^ alphaNum α) * Polynomial.X ^ alphaDen α - 1, ?_, ?_⟩
        · intro hp0
          have hc := congrArg (fun p : Polynomial Abase ↦ p.coeff (alphaDen α)) hp0
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, Polynomial.coeff_one,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne', sub_zero,
            Polynomial.coeff_zero] at hc
          exact hak_ne hc
        · apply Subtype.ext
          simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
            Subalgebra.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_comp, RingHom.coe_coe,
            Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_one,
            ZeroMemClass.coe_zero]
          have hrel : taylorAtUnitCube (quadricYPoly i) ^ alphaNum α *
              gen (Sum.inr (Sum.inr i)) ^ alphaDen α = 1 := by
            have := congrArg (branchCoverHom hα m)
              (coverRing_quadricY_mul_pow_eq_one (alphaNum α) (alphaDen α) i)
            simpa [gen, ← baseToCoverHom_apply, branchCoverHom_baseToCoverHom] using this
          have ha_eq : ((Abase.val a : E) : MvPowerSeries BaseIdx ℂ) =
              taylorAtUnitCube (quadricYPoly i) := ha_val
          rw [ha_eq, hrel, sub_self]
    have halg_E : Algebra.IsAlgebraic Abase E := by
      refine ⟨fun e ↦ ?_⟩
      let Calg : Subalgebra ℂ E := (Subalgebra.algebraicClosure Abase E).restrictScalars ℂ
      have hmap_le : E ≤ Calg.map E.val := Algebra.adjoin_le (by
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨gen j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
          (Subalgebra.mem_algebraicClosure Abase E).mpr (halg_gen j), rfl⟩)
      obtain ⟨e', he'_alg, he'_eq⟩ := hmap_le e.2
      have he_eq : e' = e := Subtype.ext he'_eq
      exact he_eq ▸ (Subalgebra.mem_algebraicClosure Abase E).mp he'_alg
    have htrdeg_le : Algebra.trdeg ℂ E ≤ Cardinal.mk TargetIdx := by
      have h1 : Algebra.trdeg ℂ E ≤ Cardinal.mk sBase :=
        @Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ E _ _ _ sBase _ halg_E
      have h2 : Cardinal.mk sBase ≤ Cardinal.mk BaseIdx := Cardinal.mk_range_le
      have h3 : Cardinal.mk BaseIdx = Cardinal.mk TargetIdx :=
        Cardinal.mk_congr (Fintype.equivOfCardEq (by decide))
      exact h1.trans (h2.trans_eq h3)
    have hψX_mem (u : TargetIdx) : ψ (X u) ∈ E := by
      rcases u with tc | i
      · change branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X (Sum.inl tc))) ∈
          E
        rw [contactPullbackHom_X_inl]
        exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl tc), rfl⟩
      · change branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X (Sum.inr i))) ∈
          E
        rw [contactPullbackHom_X_inr, map_add, map_add]
        exact E.add_mem (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl i), rfl⟩)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr i), rfl⟩)
    let y : TargetIdx → E := fun u ↦ ⟨ψ (X u), hψX_mem u⟩
    have hy_comp : E.val.comp (MvPolynomial.aeval y) = ψ :=
      MvPolynomial.algHom_ext fun u ↦ by simp [y]
    have hy_ind : AlgebraicIndependent ℂ y :=
      Function.Injective.of_comp (f := E.val) (by rwa [show E.val ∘ aeval y = _ from
        DFunLike.coe_fn_eq.mpr hy_comp])
    have hy_tb : IsTranscendenceBasis ℂ y :=
      hy_ind.isTranscendenceBasis_of_trdeg_le_of_finite htrdeg_le
    obtain ⟨pSub, hpSub_ne, hpSub_eq⟩ :=
      hy_tb.isAlgebraic.1 (⟨gen idx, Algebra.subset_adjoin ⟨idx, rfl⟩⟩ : E)
    let fy : MvPolynomial TargetIdx ℂ →ₐ[ℂ] Algebra.adjoin ℂ (Set.range y) :=
      (MvPolynomial.aeval y).codRestrict (Algebra.adjoin ℂ (Set.range y)) fun f ↦ by
        rw [Algebra.adjoin_range_eq_range_aeval ℂ y]; exact ⟨f, rfl⟩
    have hfy_surj : Function.Surjective fy := fun z ↦ by
      have hz : z.1 ∈ (MvPolynomial.aeval (R := ℂ) y).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval ℂ y]; exact z.2
      obtain ⟨f, hf⟩ := (AlgHom.mem_range _).mp hz; exact ⟨f, Subtype.ext hf⟩
    obtain ⟨q, hq_map⟩ := Polynomial.map_surjective fy.toRingHom hfy_surj pSub
    refine ⟨q, fun hq0 ↦ hpSub_ne (by rw [← hq_map, hq0, Polynomial.map_zero]), ?_⟩
    have hhom_ψ : (E.val.toRingHom.comp (Algebra.adjoin ℂ (Set.range y)).val.toRingHom).comp
        fy.toRingHom = ψ.toRingHom :=
      MvPolynomial.ringHom_ext (fun c ↦ by simp [fy]) (fun u ↦ AlgHom.congr_fun hy_comp (X u))
    rw [Polynomial.aeval_def] at hpSub_eq
    have hev0 := congrArg E.val.toRingHom hpSub_eq
    rw [map_zero, Polynomial.hom_eval₂] at hev0
    have halg_eq : E.val.toRingHom.comp (algebraMap (Algebra.adjoin ℂ (Set.range y)) E) =
        E.val.toRingHom.comp (Algebra.adjoin ℂ (Set.range y)).val.toRingHom := rfl
    rw [halg_eq, ← hq_map, Polynomial.eval₂_map, hhom_ψ] at hev0
    change Polynomial.aeval (gen idx) (q.map ψ.toRingHom) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simpa using hev0
  choose qm hqm0 hqmeq using hbranch_alg
  let P : Polynomial (MvPolynomial TargetIdx ℂ) := ∏ m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α), qm m
  refine ⟨P, Finset.prod_ne_zero_iff.mpr fun m _ ↦ hqm0 m, ?_⟩
  refine branchCoverHom_jointly_injective hα fun m ↦ ?_
  rw [algHom_aeval_map, Polynomial.map_map]
  have hfac : P.map ((branchCoverHom hα m).toRingHom.comp φ.toRingHom) =
      ∏ m' : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
        (qm m').map ((branchCoverHom hα m).comp φ).toRingHom := by
    simp [P, Polynomial.map_prod]; rfl
  rw [hfac, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (hqmeq m)

/-! ### Complex algebraic cover, generic complex fiber finiteness, and Galois norm polynomials -/

/-- Points on the complex branched cover $X(\mathbb{C}) \subseteq (\mathbb{C}^3)^8 \times
(\mathbb{C}^2)^6$ for negative rational exponent $\alpha < 0$, satisfying
$\mathcal{Q}(x - t_i)^k r_i^n = 1$ and $\mathcal{Q}(y - t_i)^k s_i^n = 1$. -/
@[ext]
structure ComplexPartialContactPoint (α : ℚ) where
  /-- Full complex coordinate tuple `(T, X, Y, R, S) : CoverIdx → ℂ`. -/
  coord : CoverIdx → ℂ
  /-- Vanishing of all elements of `coverIdeal` at `coord`. -/
  mem_coverIdeal : ∀ q ∈ coverIdeal (alphaNum α) (alphaDen α), eval coord q = 0

/-- Base coordinates `(t, x, y) : BaseIdx → ℂ` of a point on `ComplexPartialContactPoint α`. -/
def ComplexPartialContactPoint.base {α : ℚ} (pt : ComplexPartialContactPoint α) : BaseIdx → ℂ :=
  fun b ↦ pt.coord (Sum.inl b)

@[simp] theorem ComplexPartialContactPoint.base_apply {α : ℚ} (pt : ComplexPartialContactPoint α)
    (b : BaseIdx) : pt.base b = pt.coord (Sum.inl b) := by rfl

/-- Complex branched partial contact map $\psi(t, x, y, r, s) = (t, (r_i + s_i)_{i=0}^5)$. -/
def complexContactImage {α : ℚ} (pt : ComplexPartialContactPoint α) : TargetIdx → ℂ
  | Sum.inl tc => pt.coord (Sum.inl (Sum.inl tc))
  | Sum.inr i => pt.coord (Sum.inr (Sum.inl i)) + pt.coord (Sum.inr (Sum.inr i))

@[simp] theorem complexContactImage_inl {α : ℚ} (pt : ComplexPartialContactPoint α)
    (tc : Fin 6 × Fin 3) :
    complexContactImage pt (Sum.inl tc) = pt.coord (Sum.inl (Sum.inl tc)) := by rfl

@[simp] theorem complexContactImage_inr {α : ℚ} (pt : ComplexPartialContactPoint α) (i : Fin 6) :
    complexContactImage pt (Sum.inr i) =
      pt.coord (Sum.inr (Sum.inl i)) + pt.coord (Sum.inr (Sum.inr i)) := by rfl

/-- Complex algebraic fiber $\psi^{-1}(tc) \subseteq X(\mathbb{C})$ over $tc : \mathrm{TargetIdx}
\to \mathbb{C}$. -/
def complexPartialContactFiber (α : ℚ) (tc : TargetIdx → ℂ) :
    Set (ComplexPartialContactPoint α) :=
  {pt | complexContactImage pt = tc}

@[simp, grind =] theorem mem_complexPartialContactFiber_iff {α : ℚ} {tc : TargetIdx → ℂ}
    {pt : ComplexPartialContactPoint α} :
    pt ∈ complexPartialContactFiber α tc ↔ complexContactImage pt = tc := by rfl

private noncomputable def evalCoverPtHom {α : ℚ} (pt : ComplexPartialContactPoint α) :
    CoverRing (alphaNum α) (alphaDen α) →ₐ[ℂ] ℂ :=
  let h := (forall_mem_coverIdeal_eval_eq_zero_iff pt.coord).mp pt.mem_coverIdeal
  liftCoverRingAlgHom pt.coord
    (fun i ↦ by simpa [aeval_eq_eval] using (h i).1)
    (fun i ↦ by simpa [aeval_eq_eval] using (h i).2)

private noncomputable def coverAnnihilatingPoly {α : ℚ} (hα : α < 0) (idx : CoverIdx) :
    Polynomial (MvPolynomial TargetIdx ℂ) :=
  ((coverRing_polynomial_annihilating hα).2 idx).choose

private lemma coverAnnihilatingPoly_spec {α : ℚ} (hα : α < 0) (idx : CoverIdx) :
    coverAnnihilatingPoly hα idx ≠ 0 ∧
      Polynomial.aeval (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X idx))
        ((coverAnnihilatingPoly hα idx).map
          (contactPullbackHom (alphaNum α) (alphaDen α)).toRingHom) = 0 :=
  ((coverRing_polynomial_annihilating hα).2 idx).choose_spec

/-- Product of leading coefficients over all `CoverIdx` of the annihilating polynomials of the
cover coordinates over `MvPolynomial TargetIdx ℂ`. -/
noncomputable def targetLeadProd {α : ℚ} (hα : α < 0) : MvPolynomial TargetIdx ℂ :=
  ∏ idx : CoverIdx, (coverAnnihilatingPoly hα idx).leadingCoeff

/-- `targetLeadProd hα` is a nonzero polynomial in `MvPolynomial TargetIdx ℂ`. -/
theorem targetLeadProd_ne_zero {α : ℚ} (hα : α < 0) : targetLeadProd hα ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun idx _ ↦
    Polynomial.leadingCoeff_ne_zero.mpr (coverAnnihilatingPoly_spec hα idx).1

/-- Every target parameter `tc : TargetIdx → ℂ` outside the zero locus of `targetLeadProd hα` has
finite complex fiber `complexPartialContactFiber α tc`. -/
theorem complexPartialContactFiber_finite_of_eval_ne_zero {α : ℚ} (hα : α < 0)
    {tc : TargetIdx → ℂ} (htc : eval tc (targetLeadProd hα) ≠ 0) :
    (complexPartialContactFiber α tc).Finite := by
  classical
  rw [targetLeadProd, map_prod] at htc
  have hlead (idx : CoverIdx) : eval tc (coverAnnihilatingPoly hα idx).leadingCoeff ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp htc) idx (Finset.mem_univ idx)
  let rootSet : CoverIdx → Finset ℂ := fun idx ↦
    ((coverAnnihilatingPoly hα idx).map (eval tc)).roots.toFinset
  have hmem_pi : ComplexPartialContactPoint.coord '' complexPartialContactFiber α tc ⊆
      (Fintype.piFinset rootSet : Set (CoverIdx → ℂ)) := by
    rintro _ ⟨pt, hpt, rfl⟩
    rw [mem_complexPartialContactFiber_iff] at hpt
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun idx ↦ ?_)
    have hmap_ne : (coverAnnihilatingPoly hα idx).map (eval tc) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℂ ↦
        p.coeff (coverAnnihilatingPoly hα idx).natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc
      exact hlead idx hc
    have hev_comp : (evalCoverPtHom pt).comp (contactPullbackHom (alphaNum α) (alphaDen α)) =
        aeval tc := MvPolynomial.algHom_ext fun
      | Sum.inl b => by simp [evalCoverPtHom, ← hpt]
      | Sum.inr i => by simp [evalCoverPtHom, ← hpt]
    have hroot : Polynomial.eval (pt.coord idx)
        ((coverAnnihilatingPoly hα idx).map (eval tc)) = 0 := by
      have hae := congrArg (evalCoverPtHom pt) (coverAnnihilatingPoly_spec hα idx).2
      rw [map_zero, algHom_aeval_map, Polynomial.map_map] at hae
      have hhom_eq : (evalCoverPtHom pt).toRingHom.comp
          (contactPullbackHom (alphaNum α) (alphaDen α)).toRingHom = eval tc :=
        MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun u ↦ by
          simpa [aeval_eq_eval] using AlgHom.congr_fun hev_comp (X u))
      have hx : evalCoverPtHom pt
          (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X idx)) = pt.coord idx := by
        simp [evalCoverPtHom]
      rw [hhom_eq, hx, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hae
      simpa using hae
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap_ne).mpr hroot)
  exact Set.Finite.of_finite_image (Set.Finite.subset (Finset.finite_toSet _) hmem_pi)
    fun _ _ _ _ h ↦ ComplexPartialContactPoint.ext h

/-- Generic complex fiber finiteness: for every $\alpha < 0$, there exists a nonempty subset
$V \subseteq (\mathbb{C}^3 \times \mathbb{C})^6$ that is open and dense in both the affine and
module Zariski topologies such that `complexPartialContactFiber α tc` is finite for all $tc \in V$.
-/
theorem complex_partial_contact_fiber_finite (α : ℚ) (hα : α < 0) :
    ∃ V : Set (TargetIdx → ℂ),
      @IsOpen (TargetIdx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx) V ∧
      @Dense (TargetIdx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx) V ∧
      @IsOpen (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V ∧
      @Dense (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V ∧
      V.Nonempty ∧
      ∀ tc ∈ V, (complexPartialContactFiber α tc).Finite := by
  let V : Set (TargetIdx → ℂ) := {tc | eval tc (targetLeadProd hα) ≠ 0}
  have hmod_open : @IsOpen (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V :=
    Module.isOpen_zariski_principal (Pi.basisFun ℂ TargetIdx) (targetLeadProd hα)
  have hne : V.Nonempty :=
    Module.nonempty_principal_of_ne_zero (Pi.basisFun ℂ TargetIdx) (targetLeadProd_ne_zero hα)
  have hmod_dense : @Dense (TargetIdx → ℂ) (Module.zariskiTopology ℂ (TargetIdx → ℂ)) V :=
    Module.dense_of_isOpen_zariski hmod_open hne
  have htop_eq : Module.zariskiTopology ℂ (TargetIdx → ℂ) =
      AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx := by
    rw [Module.zariskiTopology_eq_induced (LinearEquiv.refl ℂ (TargetIdx → ℂ))]
    change TopologicalSpace.induced id _ = _
    exact @induced_id (TargetIdx → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ TargetIdx)
  refine ⟨V, htop_eq ▸ hmod_open, htop_eq ▸ hmod_dense, hmod_open, hmod_dense, hne,
    fun tc htc ↦ complexPartialContactFiber_finite_of_eval_ne_zero hα htc⟩

private noncomputable def galoisCoverFun (k n : ℕ) (g : Fin 6 ⊕ Fin 6 → Fin n) :
    CoverIdx → CoverRing k n
  | Sum.inl b => Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inl b))
  | Sum.inr (Sum.inl i) => (primRootC n ^ (g (Sum.inl i) : ℕ)) •
      Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inr (Sum.inl i)))
  | Sum.inr (Sum.inr i) => (primRootC n ^ (g (Sum.inr i) : ℕ)) •
      Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inr (Sum.inr i)))

private noncomputable def galoisCoverHom {k n : ℕ} (hn : 0 < n) (g : Fin 6 ⊕ Fin 6 → Fin n) :
    CoverRing k n →ₐ[ℂ] CoverRing k n :=
  liftCoverRingAlgHom (galoisCoverFun k n g)
    (fun i ↦ by
      have hhom : aeval (fun b ↦ galoisCoverFun k n g (Sum.inl b)) = baseToCoverHom k n :=
        MvPolynomial.algHom_ext fun _ ↦ by simp [galoisCoverFun]
      rw [AlgHom.congr_fun hhom _, galoisCoverFun, smul_pow, mul_smul_comm, ← pow_mul,
        mul_comm _ n, pow_mul, primRootC_pow_self hn, one_pow, one_smul, baseToCoverHom_apply,
        ← map_pow (Ideal.Quotient.mk (coverIdeal k n)),
        ← map_pow (Ideal.Quotient.mk (coverIdeal k n)),
        ← map_mul (Ideal.Quotient.mk (coverIdeal k n)), coverRing_quadricX_mul_pow_eq_one])
    (fun i ↦ by
      have hhom : aeval (fun b ↦ galoisCoverFun k n g (Sum.inl b)) = baseToCoverHom k n :=
        MvPolynomial.algHom_ext fun _ ↦ by simp [galoisCoverFun]
      rw [AlgHom.congr_fun hhom _, galoisCoverFun, smul_pow, mul_smul_comm, ← pow_mul,
        mul_comm _ n, pow_mul, primRootC_pow_self hn, one_pow, one_smul, baseToCoverHom_apply,
        ← map_pow (Ideal.Quotient.mk (coverIdeal k n)),
        ← map_pow (Ideal.Quotient.mk (coverIdeal k n)),
        ← map_mul (Ideal.Quotient.mk (coverIdeal k n)), coverRing_quadricY_mul_pow_eq_one])

@[simp] private lemma galoisCoverHom_mk_X_inl {k n : ℕ} (hn : 0 < n) (g : Fin 6 ⊕ Fin 6 → Fin n)
    (b : BaseIdx) :
    galoisCoverHom hn g (Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inl b))) =
      Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inl b)) := by
  simp [galoisCoverHom, galoisCoverFun]

@[simp] private lemma galoisCoverHom_mk_X_inr_inl {k n : ℕ} (hn : 0 < n)
    (g : Fin 6 ⊕ Fin 6 → Fin n) (i : Fin 6) :
    galoisCoverHom hn g (Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inr (Sum.inl i)))) =
      (primRootC n ^ (g (Sum.inl i) : ℕ)) •
        Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inr (Sum.inl i))) := by
  simp [galoisCoverHom, galoisCoverFun]

@[simp] private lemma galoisCoverHom_mk_X_inr_inr {k n : ℕ} (hn : 0 < n)
    (g : Fin 6 ⊕ Fin 6 → Fin n) (i : Fin 6) :
    galoisCoverHom hn g (Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inr (Sum.inr i)))) =
      (primRootC n ^ (g (Sum.inr i) : ℕ)) •
        Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inr (Sum.inr i))) := by
  simp [galoisCoverHom, galoisCoverFun]

private lemma branchCoverHom_comp_galoisCoverHom {α : ℚ} (hα : α < 0)
    (m g : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
    (branchCoverHom hα m).comp (galoisCoverHom (alphaDen_pos α) g) =
      branchCoverHom hα (fun j ↦ ⟨((m j : ℕ) + (g j : ℕ)) % alphaDen α,
        Nat.mod_lt _ (alphaDen_pos α)⟩) := by
  have hn := alphaDen_pos α
  have hpow (a b : ℕ) : primRootC (alphaDen α) ^ ((a + b) % alphaDen α) =
      primRootC (alphaDen α) ^ a * primRootC (alphaDen α) ^ b := by
    conv_rhs => rw [← pow_add, ← Nat.div_add_mod (a + b) (alphaDen α), pow_add, pow_mul,
      primRootC_pow_self hn, one_pow, one_mul]
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hhom : ((branchCoverHom hα m).comp (galoisCoverHom hn g)).comp
      (Ideal.Quotient.mkₐ ℂ (coverIdeal (alphaNum α) (alphaDen α))) =
      (branchCoverHom hα (fun j ↦ ⟨((m j : ℕ) + (g j : ℕ)) % alphaDen α, Nat.mod_lt _ hn⟩)).comp
        (Ideal.Quotient.mkₐ ℂ (coverIdeal (alphaNum α) (alphaDen α))) :=
    MvPolynomial.algHom_ext fun
      | Sum.inl b => by simp
      | Sum.inr (Sum.inl i) => by simp [hpow, mul_comm, smul_smul]
      | Sum.inr (Sum.inr i) => by simp [hpow, mul_comm, smul_smul]
  exact AlgHom.congr_fun hhom p

/-- Galois norm descent producing nonzero complex polynomials on `NoisyIdx` and `BaseIdx` whose
nonvanishing guarantees `eval tc (targetLeadProd hα) ≠ 0` along shifted contact fibers. -/
theorem exists_noisy_and_noiseless_leadNormPoly {α : ℚ} (hα : α < 0) :
    ∃ (P_noisy : MvPolynomial NoisyIdx ℂ) (P_noiseless : MvPolynomial BaseIdx ℂ),
      P_noiseless ≠ 0 ∧ P_noisy ≠ 0 ∧
      (∀ b : BaseIdx → ℂ,
        eval (fun idx : NoisyIdx ↦ match idx with | Sum.inl b' => b b' | Sum.inr _ => 0) P_noisy =
          eval b P_noiseless) ∧
      (∀ (pt : ComplexPartialContactPoint α) (e : Fin 6 → ℂ),
        eval (fun idx : NoisyIdx ↦ match idx with | Sum.inl b => pt.base b | Sum.inr i => e i)
          P_noisy ≠ 0 →
        eval (fun u : TargetIdx ↦ match u with
          | Sum.inl tc => pt.base (Sum.inl tc)
          | Sum.inr i => complexContactImage pt (Sum.inr i) + e i) (targetLeadProd hα) ≠ 0) := by
  classical
  have hn := alphaDen_pos α
  let z0 : Fin 6 ⊕ Fin 6 → Fin (alphaDen α) := fun _ ↦ ⟨0, hn⟩
  let noisyPull : MvPolynomial TargetIdx ℂ →ₐ[ℂ]
      MvPolynomial (Fin 6) (CoverRing (alphaNum α) (alphaDen α)) :=
    MvPolynomial.aeval fun
      | Sum.inl tc => MvPolynomial.C (contactPullbackHom (alphaNum α) (alphaDen α) (X (Sum.inl tc)))
      | Sum.inr i =>
          MvPolynomial.C (contactPullbackHom (alphaNum α) (alphaDen α) (X (Sum.inr i))) +
            MvPolynomial.X i
  let normElem : MvPolynomial (Fin 6) (CoverRing (alphaNum α) (alphaDen α)) :=
    ∏ g : Fin 6 ⊕ Fin 6 → Fin (alphaDen α),
      MvPolynomial.mapAlgHom (galoisCoverHom hn g) (noisyPull (targetLeadProd hα))
  have hmap_const (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
      MvPolynomial.mapAlgHom (branchCoverHom hα m) normElem =
        MvPolynomial.mapAlgHom (branchCoverHom hα z0) normElem := by
    simp only [normElem, map_prod]
    let addM : (Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) ≃ (Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :=
      { toFun := fun g j ↦ ⟨((m j : ℕ) + (g j : ℕ)) % alphaDen α, Nat.mod_lt _ hn⟩
        invFun := fun g j ↦ ⟨((alphaDen α - (m j : ℕ)) + (g j : ℕ)) % alphaDen α, Nat.mod_lt _ hn⟩
        left_inv := fun g ↦ funext fun j ↦ Fin.ext <| by
          have hm := (m j).2; have hg := (g j).2; dsimp only
          rw [Nat.add_mod (alphaDen α - m j) _, Nat.mod_mod, ← Nat.add_mod, ← add_assoc,
            Nat.sub_add_cancel hm.le, Nat.add_mod_left, Nat.mod_eq_of_lt hg]
        right_inv := fun g ↦ funext fun j ↦ Fin.ext <| by
          have hm := (m j).2; have hg := (g j).2; dsimp only
          rw [Nat.add_mod (m j) _, Nat.mod_mod, ← Nat.add_mod, ← add_assoc,
            Nat.add_sub_of_le hm.le, Nat.add_mod_left, Nat.mod_eq_of_lt hg] }
    conv_rhs => rw [← addM.prod_comp]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    simp only [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_map]
    have hfg : (branchCoverHom hα m).toRingHom.comp (galoisCoverHom hn g).toRingHom =
        (branchCoverHom hα z0).toRingHom.comp (galoisCoverHom hn (addM g)).toRingHom := by
      refine RingHom.ext fun x ↦ ?_
      have hm_eq := AlgHom.congr_fun (branchCoverHom_comp_galoisCoverHom hα m g) x
      have h0_eq := AlgHom.congr_fun (branchCoverHom_comp_galoisCoverHom hα z0 (addM g)) x
      simp only [AlgHom.comp_apply] at hm_eq h0_eq
      change branchCoverHom hα m (galoisCoverHom hn g x) =
        branchCoverHom hα z0 (galoisCoverHom hn (addM g) x)
      rw [hm_eq, h0_eq]
      congr 2; ext j; simp [addM, z0]
    exact congrArg (fun f ↦ MvPolynomial.map f (noisyPull (targetLeadProd hα))) hfg
  have hcoeff_inv (d : Fin 6 →₀ ℕ) :
      ∃ (N : ℕ) (Q : MvPolynomial BaseIdx ℂ),
        baseToCoverHom (alphaNum α) (alphaDen α) collisionProdPoly ^ N * normElem.coeff d =
          baseToCoverHom (alphaNum α) (alphaDen α) Q :=
    exists_collision_pow_mul_eq_base_of_branch_const hα (normElem.coeff d) fun m ↦ by
      have hc := congrArg (fun p : MvPolynomial (Fin 6) _ ↦ p.coeff d) (hmap_const m)
      simpa [MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map] using hc
  choose Nd Qd hNQd using hcoeff_inv
  let Nmax : ℕ := normElem.support.sup Nd
  let Qpoly : MvPolynomial (Fin 6) (MvPolynomial BaseIdx ℂ) :=
    ∑ d ∈ normElem.support, MvPolynomial.monomial d (collisionProdPoly ^ (Nmax - Nd d) * Qd d)
  have hQ_eq :
      MvPolynomial.C (baseToCoverHom (alphaNum α) (alphaDen α) (collisionProdPoly ^ Nmax)) *
        normElem =
        MvPolynomial.mapAlgHom (baseToCoverHom (alphaNum α) (alphaDen α)) Qpoly := by
    ext d
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map,
      Qpoly, coeff_sum, coeff_monomial]
    by_cases hd : d ∈ normElem.support
    · rw [Finset.sum_eq_single d (fun d' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hd h)]
      simp only [↓reduceIte, AlgHom.coe_toRingHom, map_mul, map_pow]
      have hle : Nd d ≤ Nmax := Finset.le_sup hd
      rw [← hNQd d, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · rw [Finset.sum_eq_zero fun d' hd' ↦ ite_eq_right_iff.mpr
        (by rintro rfl; exact absurd hd' hd), MvPolynomial.notMem_support_iff.mp hd,
        mul_zero, map_zero]
  let liftNoisy : MvPolynomial (Fin 6) (MvPolynomial BaseIdx ℂ) →+* MvPolynomial NoisyIdx ℂ :=
    MvPolynomial.eval₂Hom (rename (R := ℂ) Sum.inl).toRingHom fun i ↦ X (Sum.inr i)
  let P_noisy : MvPolynomial NoisyIdx ℂ := liftNoisy Qpoly
  let P_noiseless : MvPolynomial BaseIdx ℂ := Qpoly.coeff 0
  have hspec_zero (b : BaseIdx → ℂ) :
      eval (fun idx : NoisyIdx ↦ match idx with | Sum.inl b' => b b' | Sum.inr _ => 0) P_noisy =
        eval b P_noiseless := by
    let ev0 : MvPolynomial NoisyIdx ℂ →+* ℂ :=
      eval fun idx : NoisyIdx ↦ match idx with | Sum.inl b' => b b' | Sum.inr _ => 0
    change ev0 (liftNoisy Qpoly) = eval b (Qpoly.coeff 0)
    have hcomp : ev0.comp liftNoisy = (eval b).comp MvPolynomial.constantCoeff := by
      refine MvPolynomial.ringHom_ext' ?_ (fun i ↦ by simp [ev0, liftNoisy])
      exact MvPolynomial.ringHom_ext (fun c ↦ by simp [ev0, liftNoisy])
        (fun b' ↦ by simp [ev0, liftNoisy])
    exact RingHom.congr_fun hcomp Qpoly
  have hP_noiseless_ne : P_noiseless ≠ 0 := by
    have hc0 := congrArg (fun p : MvPolynomial (Fin 6) _ ↦ p.coeff 0) hQ_eq
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.coeff_map, AlgHom.coe_toRingHom] at hc0
    have hpull0 : MvPolynomial.constantCoeff (noisyPull (targetLeadProd hα)) =
        contactPullbackHom (alphaNum α) (alphaDen α) (targetLeadProd hα) := by
      have hhom : (MvPolynomial.constantCoeff :
          MvPolynomial (Fin 6) (CoverRing (alphaNum α) (alphaDen α)) →+*
            CoverRing (alphaNum α) (alphaDen α)).comp noisyPull.toRingHom =
          (contactPullbackHom (alphaNum α) (alphaDen α)).toRingHom :=
        MvPolynomial.ringHom_ext (fun c ↦ by simp [noisyPull])
          (fun u ↦ by rcases u with tc | i <;> simp [noisyPull])
      exact RingHom.congr_fun hhom (targetLeadProd hα)
    have hnorm0 : normElem.coeff 0 =
        ∏ g : Fin 6 ⊕ Fin 6 → Fin (alphaDen α), galoisCoverHom hn g
          (contactPullbackHom (alphaNum α) (alphaDen α) (targetLeadProd hα)) := by
      change MvPolynomial.constantCoeff normElem = _
      simp only [normElem, map_prod]
      refine Finset.prod_congr rfl fun g _ ↦ ?_
      rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.constantCoeff_map, hpull0]; rfl
    have hbr := congrArg (branchCoverHom hα z0) hc0
    rw [map_mul, branchCoverHom_baseToCoverHom, branchCoverHom_baseToCoverHom, hnorm0,
      map_prod] at hbr
    have hlhs_ne : taylorAtUnitCube (collisionProdPoly ^ Nmax) *
        ∏ g, branchCoverHom hα z0
          (galoisCoverHom hn g
            (contactPullbackHom (alphaNum α) (alphaDen α) (targetLeadProd hα))) ≠ 0 := by
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun g _ ↦ ?_)
      · intro h0
        exact pow_ne_zero Nmax collisionProdPoly_ne_zero
          (taylorAtUnitCube_injective (by simpa using h0))
      · have hg_eq := AlgHom.congr_fun (branchCoverHom_comp_galoisCoverHom hα z0 g)
          (contactPullbackHom (alphaNum α) (alphaDen α) (targetLeadProd hα))
        simp only [AlgHom.comp_apply, z0, zero_add, Nat.mod_eq_of_lt (g _).2] at hg_eq
        rw [hg_eq]
        intro h0
        exact targetLeadProd_ne_zero hα (branch_pullback_injective hα g (by simpa using h0))
    intro h0; rw [show Qpoly.coeff 0 = 0 from h0, map_zero] at hbr; exact hlhs_ne hbr
  have hP_noisy_ne : P_noisy ≠ 0 := fun h0 ↦ by
    apply hP_noiseless_ne
    refine MvPolynomial.funext fun b ↦ ?_
    rw [← hspec_zero b, h0, map_zero, map_zero]
  refine ⟨P_noisy, P_noiseless, hP_noiseless_ne, hP_noisy_ne, hspec_zero, fun pt e hne ↦ ?_⟩
  let evNoisy : MvPolynomial (Fin 6) (CoverRing (alphaNum α) (alphaDen α)) →ₐ[ℂ] ℂ :=
    (MvPolynomial.aeval e).comp (MvPolynomial.mapAlgHom (evalCoverPtHom pt))
  have hevQ := congrArg evNoisy hQ_eq
  have hrhs_eq : evNoisy
        (MvPolynomial.mapAlgHom (baseToCoverHom (alphaNum α) (alphaDen α)) Qpoly) =
      eval (fun idx : NoisyIdx ↦ match idx with | Sum.inl b => pt.base b | Sum.inr i => e i)
        P_noisy := by
    let evN : MvPolynomial NoisyIdx ℂ →+* ℂ :=
      eval fun idx : NoisyIdx ↦ match idx with | Sum.inl b => pt.base b | Sum.inr i => e i
    have hhom : (evNoisy.comp
        (MvPolynomial.mapAlgHom (baseToCoverHom (alphaNum α) (alphaDen α)))).toRingHom =
        evN.comp liftNoisy := by
      refine MvPolynomial.ringHom_ext' ?_ (fun i ↦ by simp [evNoisy, liftNoisy, evN])
      exact MvPolynomial.ringHom_ext (fun c ↦ by simp [evNoisy, liftNoisy, evN])
        (fun b' ↦ by simp [evNoisy, liftNoisy, evN, evalCoverPtHom])
    exact RingHom.congr_fun hhom Qpoly
  rw [hrhs_eq] at hevQ
  have hprod_ne : evNoisy normElem ≠ 0 := fun h0 ↦ hne (by rw [← hevQ, map_mul, h0, mul_zero])
  rw [map_prod] at hprod_ne
  have hz0_ne : evNoisy (MvPolynomial.mapAlgHom (galoisCoverHom hn z0)
      (noisyPull (targetLeadProd hα))) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod_ne) z0 (Finset.mem_univ z0)
  have hgal_id : galoisCoverHom hn z0 = AlgHom.id ℂ (CoverRing (alphaNum α) (alphaDen α)) := by
    refine AlgHom.ext fun w ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hhom : (galoisCoverHom hn z0).comp
        (Ideal.Quotient.mkₐ ℂ (coverIdeal (alphaNum α) (alphaDen α))) =
        Ideal.Quotient.mkₐ ℂ (coverIdeal (alphaNum α) (alphaDen α)) :=
      MvPolynomial.algHom_ext fun
        | Sum.inl _ => by simp
        | Sum.inr (Sum.inl _) => by simp [z0]
        | Sum.inr (Sum.inr _) => by simp [z0]
    exact AlgHom.congr_fun hhom p
  rw [hgal_id, MvPolynomial.mapAlgHom_id, AlgHom.id_apply] at hz0_ne
  have hev_pull : evNoisy.comp noisyPull = aeval (fun u : TargetIdx ↦ match u with
      | Sum.inl tc => pt.base (Sum.inl tc)
      | Sum.inr i => complexContactImage pt (Sum.inr i) + e i) :=
    MvPolynomial.algHom_ext fun
      | Sum.inl tc => by simp [evNoisy, noisyPull, evalCoverPtHom]
      | Sum.inr i => by simp [evNoisy, noisyPull, evalCoverPtHom]
  simpa [aeval_eq_eval] using
    (AlgHom.congr_fun hev_pull (targetLeadProd hα) ▸ hz0_ne : _)

/-- Extraction of a nonzero real multivariate polynomial from a nonzero complex multivariate
polynomial whose nonvanishing on `σ → ℝ` implies nonvanishing of the complex polynomial. -/
noncomputable def nonzeroRealSlicePoly {σ : Type*} (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ := by
  classical
  let reP : MvPolynomial σ ℝ := ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).re
  let imP : MvPolynomial σ ℝ := ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).im
  exact if reP ≠ 0 then reP else imP

/-- If `Q ≠ 0`, then `nonzeroRealSlicePoly Q ≠ 0` and its nonvanishing at `u : σ → ℝ` implies
nonvanishing of `Q` at `(fun s ↦ (u s : ℂ))`. -/
theorem nonzeroRealSlicePoly_spec {σ : Type*} {Q : MvPolynomial σ ℂ} (hQ : Q ≠ 0) :
    nonzeroRealSlicePoly Q ≠ 0 ∧
      ∀ u : σ → ℝ, eval u (nonzeroRealSlicePoly Q) ≠ 0 →
        eval (fun s ↦ (u s : ℂ)) Q ≠ 0 := by
  classical
  let reP : MvPolynomial σ ℝ := ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).re
  let imP : MvPolynomial σ ℝ := ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).im
  have hre_coeff (d : σ →₀ ℕ) : reP.coeff d = (Q.coeff d).re := by
    simp only [reP, coeff_sum, coeff_monomial]
    by_cases hd : d ∈ Q.support
    · rw [Finset.sum_eq_single d (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hd h)]
      simp only [↓reduceIte]
    · rw [Finset.sum_eq_zero fun _ hd' ↦ ite_eq_right_iff.mpr
        (by rintro rfl; exact absurd hd' hd), MvPolynomial.notMem_support_iff.mp hd,
        Complex.zero_re]
  have him_coeff (d : σ →₀ ℕ) : imP.coeff d = (Q.coeff d).im := by
    simp only [imP, coeff_sum, coeff_monomial]
    by_cases hd : d ∈ Q.support
    · rw [Finset.sum_eq_single d (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hd h)]
      simp only [↓reduceIte]
    · rw [Finset.sum_eq_zero fun _ hd' ↦ ite_eq_right_iff.mpr
        (by rintro rfl; exact absurd hd' hd), MvPolynomial.notMem_support_iff.mp hd,
        Complex.zero_im]
  have hnot_both : ¬ (reP = 0 ∧ imP = 0) := fun ⟨hr0, hi0⟩ ↦ hQ <| by
    ext d; refine Complex.ext ?_ ?_
    · simpa [hr0] using (hre_coeff d).symm
    · simpa [hi0] using (him_coeff d).symm
  have heval_re_im (u : σ → ℝ) :
      (eval (fun s ↦ (u s : ℂ)) Q).re = eval u reP ∧
      (eval (fun s ↦ (u s : ℂ)) Q).im = eval u imP := by
    rw [eval_eq, eval_eq, eval_eq]
    have hsupp_re : reP.support ⊆ Q.support := fun d hd ↦ by
      rw [mem_support_iff, hre_coeff] at hd
      exact mem_support_iff.mpr fun h0 ↦ hd (by simp [h0])
    have hsupp_im : imP.support ⊆ Q.support := fun d hd ↦ by
      rw [mem_support_iff, him_coeff] at hd
      exact mem_support_iff.mpr fun h0 ↦ hd (by simp [h0])
    rw [Finset.sum_subset hsupp_re (fun d _ hd ↦ by
      rw [notMem_support_iff.mp hd, zero_mul]),
      Finset.sum_subset hsupp_im (fun d _ hd ↦ by
      rw [notMem_support_iff.mp hd, zero_mul]), Complex.re_sum, Complex.im_sum]
    constructor <;> refine Finset.sum_congr rfl fun d _ ↦ ?_ <;>
      simp [hre_coeff, him_coeff, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  dsimp [nonzeroRealSlicePoly]
  change (if reP ≠ 0 then reP else imP) ≠ 0 ∧ _
  split_ifs with hre
  · refine ⟨hre, fun u hu h0 ↦ hu ?_⟩
    rw [← (heval_re_im u).1, h0, Complex.zero_re]
  · push Not at hre
    refine ⟨fun him ↦ hnot_both ⟨hre, him⟩, fun u hu h0 ↦ hu ?_⟩
    rw [← (heval_re_im u).2, h0, Complex.zero_im]

end Papers.arxiv_2301_11764

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Milani, Florent Renac, Jean Ruel,
   "Maximum principle preserving time implicit DGSEM for linear scalar hyperbolic conservation
   laws", arXiv:2310.19521, https://arxiv.org/abs/2310.19521. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2310_19521.OneDimLinearSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Complex Eigenstructure and Diagonalization of the 1D Operator `L_cal`

This module formalizes Section 4.4.1 (`sec:1D_building_blocks`) of `arXiv:2310.19521`: the explicit
eigenpolynomial and eigenvectors (`eq:eigenmodes_matA`), strict left-half-plane spectrum,
separability via the Legendre ODE, and unconditional complex diagonalizability of `L_cal` and
`L_{1d}` (`eq:calL_from_psib`, `eq:L1D_from_psib`).

## Main declarations
- `calLMatrixC`, `calLEigenPolyReal`, `calLEigenPoly`, `calLEigenvector`,
  `calLMatrixC_mulVec_ne_zero`, `calLMatrixC_eigenpair_iff`, `calLMatrixC_eigenvalue_re_neg`,
  `genDiffMatrix_last_last_eq_legendre`, `calLEigenPolyReal_ode`,
  `exists_calL_diagonalization`, `blockL1D_diagonalization`

## Source correspondence
- Section 4.4.1 (`sec:1D_building_blocks`): `eq:calL_from_psib`, `eq:L1D_from_psib`,
  `eq:eigenmodes_matA`, `eq:eigenvalues_matA`, `eq:eigenvectors_matA` in `arXiv:2310.19521`.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

private theorem vecMulVec_mulVec_comm {m n R : Type*} [Fintype n] [CommSemiring R]
    (u : m → R) (v w : n → R) : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem isUnit_of_mulVec_eq_zero_imp {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} (h : ∀ v : n → K, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet; obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (h v hAv)

private theorem sum_ite_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ι → ℝ) :
    ∑ k : ι, ∑ l : ι, (if k = a ∧ l = a then (1 : ℝ) else 0) * g k l = g a a := by
  have hi : ∀ k : ι, ∑ l : ι, (if k = a ∧ l = a then (1 : ℝ) else 0) * g k l =
      if k = a then g a a else 0 := fun k ↦ by by_cases hk : k = a <;> simp [hk]
  simp_rw [hi]; simp

private theorem gll_sbp_bilin_symm {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → Fin (p + 1) → ℝ)
    (hsym : ∀ k l, f k l = f l k) :
    ∑ k : Fin (p + 1), ∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * f k l =
      (f (Fin.last p) (Fin.last p) - f 0 0) / 2 := by
  have hswap : ∑ k, ∑ l, gllRefWeights p k * gllDiffMatrix p k l * f k l =
      ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * f k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hsym l k]
  have h2 : 2 * ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * f k l =
      ∑ k, ∑ l, (gllRefWeights p k * gllDiffMatrix p k l +
        gllRefWeights p l * gllDiffMatrix p l k) * f k l := by
    simp_rw [add_mul, Finset.sum_add_distrib, hswap]; ring
  have hsbp : ∑ k, ∑ l, (gllRefWeights p k * gllDiffMatrix p k l +
        gllRefWeights p l * gllDiffMatrix p l k) * f k l =
      f (Fin.last p) (Fin.last p) - f 0 0 := by
    simp_rw [gll_sbp_entry hp, sub_mul, Finset.sum_sub_distrib, sum_ite_and_eq]
  linarith

/-! ### Section 4.4.1: Eigenpairs, spectrum, and unconditional complex diagonalization of `L_cal` -/

/-- Complexification of the rank-one upwind boundary operator `L_cal` (`eq:calL_from_psib`). -/
noncomputable def calLMatrixC (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
  (calLMatrix p).map (algebraMap ℝ ℂ)

theorem calLMatrixC_def (p : ℕ) :
    calLMatrixC p = (calLMatrix p).map (algebraMap ℝ ℂ) := by rfl

@[simp]
theorem calLMatrixC_apply (p : ℕ) (k l : Fin (p + 1)) :
    calLMatrixC p k l = (calLMatrix p k l : ℂ) := by rfl

/-- Real eigenpolynomial `ω_p X^{p+1} + ∑_{l=0}^p D^{(l)}_{p, p} X^{p-l}`
(`eq:eigenvalues_matA`). -/
noncomputable def calLEigenPolyReal (p : ℕ) : ℝ[X] :=
  Polynomial.C (gllRefWeights p (Fin.last p)) * Polynomial.X ^ (p + 1) +
    ∑ l ∈ Finset.range (p + 1),
      Polynomial.C (genDiffMatrix p l (Fin.last p) (Fin.last p)) * Polynomial.X ^ (p - l)

theorem calLEigenPolyReal_def (p : ℕ) :
    calLEigenPolyReal p =
      Polynomial.C (gllRefWeights p (Fin.last p)) * Polynomial.X ^ (p + 1) +
        ∑ l ∈ Finset.range (p + 1),
          Polynomial.C (genDiffMatrix p l (Fin.last p) (Fin.last p)) * Polynomial.X ^ (p - l) := by
  rfl

/-- Complex eigenpolynomial `ω_p X^{p+1} + ∑_{l=0}^p D^{(l)}_{p, p} X^{p-l}`
(`eq:eigenvalues_matA`). -/
noncomputable def calLEigenPoly (p : ℕ) : ℂ[X] :=
  (calLEigenPolyReal p).map (algebraMap ℝ ℂ)

theorem calLEigenPoly_def (p : ℕ) :
    calLEigenPoly p = (calLEigenPolyReal p).map (algebraMap ℝ ℂ) := by rfl

theorem calLEigenPoly_eval (p : ℕ) (ψ : ℂ) :
    (calLEigenPoly p).eval ψ =
      (gllRefWeights p (Fin.last p) : ℂ) * ψ ^ (p + 1) +
        ∑ l ∈ Finset.range (p + 1),
          (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ) * ψ ^ (p - l) := by
  rw [calLEigenPoly_def, calLEigenPolyReal_def, Polynomial.eval_map,
    ← Polynomial.coe_eval₂RingHom, map_add, map_mul, map_pow, map_sum]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_pow]
  rfl

/-- Explicit right eigenvector `r(ψ)` of `L_cal` normalized by `r_p = 1`
(`eq:eigenvectors_matA`). -/
noncomputable def calLEigenvector (p : ℕ) (ψ : ℂ) (k : Fin (p + 1)) : ℂ :=
  if k = Fin.last p then 1
  else -((gllRefWeights p (Fin.last p) : ℂ)⁻¹ *
    ∑ l ∈ Finset.range (p + 1), ψ⁻¹ ^ (l + 1) * (genDiffMatrix p l (Fin.last p) k : ℂ))

theorem calLEigenvector_def (p : ℕ) (ψ : ℂ) :
    calLEigenvector p ψ = fun k ↦
      if k = Fin.last p then 1
      else -((gllRefWeights p (Fin.last p) : ℂ)⁻¹ *
        ∑ l ∈ Finset.range (p + 1), ψ⁻¹ ^ (l + 1) * (genDiffMatrix p l (Fin.last p) k : ℂ)) := by
  rfl

@[simp]
theorem calLEigenvector_last (p : ℕ) (ψ : ℂ) : calLEigenvector p ψ (Fin.last p) = 1 := by
  simp [calLEigenvector]

private theorem calLMatrix_mulVec_eq_zero {p : ℕ} (hp : 1 ≤ p) {u : Fin (p + 1) → ℝ}
    (hu : calLMatrix p *ᵥ u = 0) : u = 0 := by
  have hsum : ∑ k : Fin (p + 1), (calLMatrix p *ᵥ u) k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hu]; rfl
  have hrow_sum : ∑ k : Fin (p + 1), (calLMatrix p *ᵥ u) k =
      -(gllRefWeights p (Fin.last p))⁻¹ * u (Fin.last p) := by
    change ∑ k, ∑ l, calLMatrix p k l * u l = _
    simp_rw [calLMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin (p + 1), ∑ l : Fin (p + 1), gllDiffMatrix p l k * u l = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.sum_mul, sum_gllDiffMatrix_row, zero_mul]
    have h2 : ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
        (if k = Fin.last p ∧ l = Fin.last p then (gllRefWeights p (Fin.last p))⁻¹ else 0) * u l =
        (gllRefWeights p (Fin.last p))⁻¹ * u (Fin.last p) := by
      have hi : ∀ k l, (if k = Fin.last p ∧ l = Fin.last p then
          (gllRefWeights p (Fin.last p))⁻¹ else 0) * u l =
          (if k = Fin.last p ∧ l = Fin.last p then (1 : ℝ) else 0) *
            ((gllRefWeights p (Fin.last p))⁻¹ * u l) := fun k l ↦ by
        by_cases h : k = Fin.last p ∧ l = Fin.last p <;> simp [h]
      simp_rw [hi, sum_ite_and_eq]
    rw [h1, h2]; ring
  have hup : u (Fin.last p) = 0 := by
    rw [hrow_sum] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt (gllRefWeights_pos hp (Fin.last p)))))
  set v : Fin (p + 1) → ℝ := fun k ↦ u k / gllRefWeights p k
  have huv : ∀ k, u k = gllRefWeights p k * v k := fun k ↦
    (mul_div_cancel₀ (u k) (ne_of_gt (gllRefWeights_pos hp k))).symm
  have hvp : v (Fin.last p) = 0 := by simp [v, hup]
  have hsbp_row : ∀ k : Fin (p + 1),
      -(if k = 0 then v 0 else 0) - gllRefWeights p k * ((gllDiffMatrix p) *ᵥ v) k = 0 := by
    intro k; have hk := congrFun hu k
    change ∑ l, calLMatrix p k l * u l = 0 at hk
    simp_rw [calLMatrix_apply, sub_mul, Finset.sum_sub_distrib] at hk
    have hzero2 : ∑ l, (if k = Fin.last p ∧ l = Fin.last p then
        (gllRefWeights p (Fin.last p))⁻¹ else 0) * u l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by by_cases hkl : k = Fin.last p ∧ l = Fin.last p <;>
        simp [hkl, hup]
    rw [hzero2, sub_zero] at hk
    rw [Finset.sum_congr rfl fun l _ ↦ show gllDiffMatrix p l k * u l =
        (gllRefWeights p l * gllDiffMatrix p l k) * v l by rw [huv l]; ring] at hk
    simp_rw [show ∀ l, gllRefWeights p l * gllDiffMatrix p l k =
        (if k = Fin.last p ∧ l = Fin.last p then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0) - gllRefWeights p k * gllDiffMatrix p k l from
        fun l ↦ by linarith [gll_sbp_entry hp k l], sub_mul, Finset.sum_sub_distrib] at hk
    have h1 : ∑ l, (if k = Fin.last p ∧ l = Fin.last p then (1 : ℝ) else 0) * v l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by by_cases hkl : k = Fin.last p ∧ l = Fin.last p <;>
        simp [hkl, hvp]
    have h2 : ∑ l, (if k = 0 ∧ l = 0 then (1 : ℝ) else 0) * v l = if k = 0 then v 0 else 0 := by
      by_cases hk0 : k = 0 <;> simp [hk0]
    have h3 : ∑ l, gllRefWeights p k * gllDiffMatrix p k l * v l =
        gllRefWeights p k * ((gllDiffMatrix p) *ᵥ v) k := by
      change _ = gllRefWeights p k * ∑ l, gllDiffMatrix p k l * v l
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rwa [h1, h2, h3, zero_sub] at hk
  have hv0 : v 0 = 0 := by
    have hsumv : ∑ k, (-(if k = 0 then v 0 else 0) -
        gllRefWeights p k * ((gllDiffMatrix p) *ᵥ v) k) * v k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hsbp_row k, zero_mul]
    simp_rw [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsumv
    have h1 : ∑ k : Fin (p + 1), (if k = 0 then v 0 else 0) * v k = (v 0) ^ 2 := by simp [sq]
    have h2 : ∑ k, gllRefWeights p k * ((gllDiffMatrix p) *ᵥ v) k * v k =
        (v (Fin.last p) * v (Fin.last p) - v 0 * v 0) / 2 := by
      rw [← gll_sbp_bilin_symm hp (fun k m ↦ v k * v m) (fun _ _ ↦ mul_comm _ _), Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change gllRefWeights p k * (∑ m, gllDiffMatrix p k m * v m) * v k = _
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, h2, hvp] at hsumv
    exact sq_eq_zero_iff.mp (by linarith [show v 0 * v 0 = (v 0) ^ 2 by ring])
  have hDv : (gllDiffMatrix p) *ᵥ v = 0 := by
    ext k; have hk := hsbp_row k
    rw [hv0, ite_self, neg_zero, zero_sub, neg_eq_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt (gllRefWeights_pos hp k))
  obtain ⟨c, hc⟩ := (mem_ker_gllDiffMatrix_iff v).mp hDv
  have hc0 : c = 0 := (congrFun hc (Fin.last p)).symm.trans hvp
  ext k; simp [huv k, hc, hc0]

/-- For `p ≥ 1`, `0` is not an eigenvalue of `L_cal` over `ℂ` (`calLMatrixC p *ᵥ r = 0 → r = 0`). -/
theorem calLMatrixC_mulVec_ne_zero {p : ℕ} (hp : 1 ≤ p) {r : Fin (p + 1) → ℂ} (hr : r ≠ 0) :
    calLMatrixC p *ᵥ r ≠ 0 := by
  intro hzero
  have hre : calLMatrix p *ᵥ (fun k ↦ (r k).re) = 0 := by
    ext k; have hk := congrArg Complex.re (congrFun hzero k)
    change (∑ l, (calLMatrix p k l : ℂ) * r l).re = 0 at hk
    rw [Complex.re_sum] at hk; simpa [Matrix.mulVec, dotProduct] using hk
  have him : calLMatrix p *ᵥ (fun k ↦ (r k).im) = 0 := by
    ext k; have hk := congrArg Complex.im (congrFun hzero k)
    change (∑ l, (calLMatrix p k l : ℂ) * r l).im = 0 at hk
    rw [Complex.im_sum] at hk; simpa [Matrix.mulVec, dotProduct] using hk
  exact hr (funext fun k ↦ Complex.ext (congrFun (calLMatrix_mulVec_eq_zero hp hre) k)
    (congrFun (calLMatrix_mulVec_eq_zero hp him) k))

private theorem calLEigenPoly_eval_zero_ne {p : ℕ} (hp : 1 ≤ p) : (calLEigenPoly p).eval 0 ≠ 0 := by
  rw [calLEigenPoly_eval, zero_pow (Nat.succ_ne_zero p), mul_zero, zero_add]
  have hsum : ∑ l ∈ Finset.range (p + 1),
      (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ) * (0 : ℂ) ^ (p - l) =
      (genDiffMatrix p p (Fin.last p) (Fin.last p) : ℂ) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro l hl hne
      have hlt : l < p := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hne
      rw [zero_pow (by omega : p - l ≠ 0), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self p))).elim
  rw [hsum]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (genDiffMatrix_last_last_pos hp (le_refl p)))

private theorem resolvent_calL_mul_eq_one (p : ℕ) {ψ : ℂ} (hψ : ψ ≠ 0) :
    (ψ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) -
        ((gllDiffMatrix p).map (algebraMap ℝ ℂ))ᵀ) *
      (∑ l ∈ Finset.range (p + 1),
        (ψ⁻¹ ^ (l + 1)) • (((gllDiffMatrix p).map (algebraMap ℝ ℂ))ᵀ ^ l)) = 1 := by
  set DT : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := ((gllDiffMatrix p).map (algebraMap ℝ ℂ))ᵀ
  have hnil : DT ^ (p + 1) = 0 := by
    have hmap : DT = ((gllDiffMatrix p)ᵀ).map (algebraMap ℝ ℂ) := rfl
    rw [hmap, ← Matrix.map_pow, gllDiffMatrix_transpose_pow_succ_eq_zero,
      Matrix.map_zero _ (map_zero _)]
  have hmul : (ψ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) - DT) *
      (∑ l ∈ Finset.range (p + 1), (ψ⁻¹ ^ (l + 1)) • (DT ^ l)) =
      ∑ l ∈ Finset.range (p + 1), (ψ⁻¹ ^ l) • (DT ^ l) -
        ∑ l ∈ Finset.range (p + 1), (ψ⁻¹ ^ (l + 1)) • (DT ^ (l + 1)) := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, pow_succ', ← mul_assoc,
          mul_inv_cancel₀ hψ, one_mul]
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_smul, ← pow_succ']
  have htele : ∀ m : ℕ, ∑ l ∈ Finset.range m, (ψ⁻¹ ^ l) • (DT ^ l) -
        ∑ l ∈ Finset.range m, (ψ⁻¹ ^ (l + 1)) • (DT ^ (l + 1)) = 1 - (ψ⁻¹ ^ m) • (DT ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, sub_add_eq_sub_sub, add_sub_right_comm, ih]
      abel
  rw [hmul, htele (p + 1), hnil, smul_zero, sub_zero]

private theorem resolvent_mulVec_single_last (p : ℕ) (ψ : ℂ) (k : Fin (p + 1)) :
    ((∑ l ∈ Finset.range (p + 1),
        (ψ⁻¹ ^ (l + 1)) • (((gllDiffMatrix p).map (algebraMap ℝ ℂ))ᵀ ^ l)) *ᵥ
      Pi.single (Fin.last p) (1 : ℂ)) k =
      ∑ l ∈ Finset.range (p + 1), ψ⁻¹ ^ (l + 1) * (genDiffMatrix p l (Fin.last p) k : ℂ) := by
  have hs : ∀ M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ,
      (M *ᵥ Pi.single (Fin.last p) (1 : ℂ)) k = M k (Fin.last p) := fun M ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hs, Matrix.sum_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]; congr 1
  have htr : ((gllDiffMatrix p).map (algebraMap ℝ ℂ))ᵀ = (gllDiffMatrix p)ᵀ.map (algebraMap ℝ ℂ) :=
    rfl
  rw [htr, ← Matrix.map_pow, Matrix.map_apply, ← Matrix.transpose_pow, Matrix.transpose_apply,
    ← genDiffMatrix_eq_pow]; rfl

/-- Characterization of complex eigenpairs of `L_cal` (`eq:eigenmodes_matA`):
(1) every nonzero eigenpair `(ψ, r)` satisfies `ψ ≠ 0`, `r_p ≠ 0`, `(calLEigenPoly p).eval ψ = 0`,
    and `r = r_p • calLEigenvector p ψ`;
(2) conversely, every root `ψ` of `calLEigenPoly p` satisfies `ψ ≠ 0` and
    `calLMatrixC p *ᵥ calLEigenvector p ψ = ψ • calLEigenvector p ψ`. -/
theorem calLMatrixC_eigenpair_iff {p : ℕ} (hp : 1 ≤ p) (ψ : ℂ) :
    (∀ r : Fin (p + 1) → ℂ, calLMatrixC p *ᵥ r = ψ • r → r ≠ 0 →
      ψ ≠ 0 ∧ r (Fin.last p) ≠ 0 ∧ (calLEigenPoly p).eval ψ = 0 ∧
        r = r (Fin.last p) • calLEigenvector p ψ) ∧
    ((calLEigenPoly p).eval ψ = 0 →
      ψ ≠ 0 ∧ calLMatrixC p *ᵥ calLEigenvector p ψ = ψ • calLEigenvector p ψ) := by
  have hω_ne : (gllRefWeights p (Fin.last p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (gllRefWeights_pos hp (Fin.last p)))
  set DT : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := ((gllDiffMatrix p).map (algebraMap ℝ ℂ))ᵀ
  set Res : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
    ∑ l ∈ Finset.range (p + 1), (ψ⁻¹ ^ (l + 1)) • (DT ^ l)
  have hL_eq : calLMatrixC p =
      DT - (gllRefWeights p (Fin.last p) : ℂ)⁻¹ •
        Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℂ)) (Pi.single (Fin.last p) (1 : ℂ)) := by
    ext k l; by_cases hk : k = Fin.last p <;> by_cases hl : l = Fin.last p <;>
      simp [calLMatrixC_apply, calLMatrix_apply, DT, Matrix.vecMulVec_apply, hk, hl]
  have hpoly_equiv : ∀ hψ : ψ ≠ 0,
      (calLEigenPoly p).eval ψ = 0 ↔
        -((gllRefWeights p (Fin.last p) : ℂ)⁻¹ *
          ∑ l ∈ Finset.range (p + 1),
            ψ⁻¹ ^ (l + 1) * (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ)) = 1 := by
    intro hψ; have hpow_ne : ψ ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hψ
    set S : ℂ := ∑ l ∈ Finset.range (p + 1),
      ψ⁻¹ ^ (l + 1) * (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ)
    have hsum_mul : ψ ^ (p + 1) * S = ∑ l ∈ Finset.range (p + 1),
        (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ) * ψ ^ (p - l) := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : l ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      have hsplit : ψ ^ (p + 1) = ψ ^ (l + 1) * ψ ^ (p - l) := by rw [← pow_add]; congr 1; omega
      have hcan : ψ ^ (l + 1) * ψ⁻¹ ^ (l + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hψ, one_pow]
      rw [hsplit]; linear_combination
        ψ ^ (p - l) * (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ) * hcan
    rw [calLEigenPoly_eval, ← hsum_mul]
    constructor
    · intro hroot
      have h1 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp (show ψ ^ (p + 1) *
        ((gllRefWeights p (Fin.last p) : ℂ) + S) = 0 by linear_combination hroot)).resolve_left
        hpow_ne)
      rw [h1, mul_neg, neg_neg, inv_mul_cancel₀ hω_ne]
    · intro hone
      have h2 : S = -(gllRefWeights p (Fin.last p) : ℂ) := by
        have h1 : (gllRefWeights p (Fin.last p) : ℂ)⁻¹ * S = -1 := neg_inj.mp (by simpa using hone)
        rw [← one_mul S, ← mul_inv_cancel₀ hω_ne, mul_assoc, h1]; ring
      rw [h2]; ring
  constructor
  · intro r heig hr
    have hψ : ψ ≠ 0 := fun h0 ↦ by
      subst h0; rw [zero_smul] at heig; exact calLMatrixC_mulVec_ne_zero hp hr heig
    have hResL : Res * (ψ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) - DT) = 1 :=
      mul_eq_one_comm.mp (resolvent_calL_mul_eq_one p hψ)
    have hsys : (ψ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) - DT) *ᵥ r =
        (-((gllRefWeights p (Fin.last p) : ℂ)⁻¹ * r (Fin.last p))) •
          Pi.single (Fin.last p) (1 : ℂ) := by
      have h1 : DT *ᵥ r -
          ((gllRefWeights p (Fin.last p) : ℂ)⁻¹ * r (Fin.last p)) •
            Pi.single (Fin.last p) (1 : ℂ) = ψ • r := by
        rw [← heig, hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_comm, smul_smul]
        congr 2; simp [dotProduct, Pi.single_apply]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext k
      have hk := congrFun h1 k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linear_combination -hk
    have hr_form : r = (-((gllRefWeights p (Fin.last p) : ℂ)⁻¹ * r (Fin.last p))) •
        (Res *ᵥ Pi.single (Fin.last p) (1 : ℂ)) := by
      rw [← Matrix.mulVec_smul, ← hsys, Matrix.mulVec_mulVec, hResL, Matrix.one_mulVec]
    have hrp : r (Fin.last p) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, neg_zero, zero_smul] at hr_form; exact hr hr_form
    have hlast_eq : -((gllRefWeights p (Fin.last p) : ℂ)⁻¹ *
        ∑ l ∈ Finset.range (p + 1),
          ψ⁻¹ ^ (l + 1) * (genDiffMatrix p l (Fin.last p) (Fin.last p) : ℂ)) = 1 := by
      have hk := congrFun hr_form (Fin.last p)
      rw [Pi.smul_apply, smul_eq_mul, resolvent_mulVec_single_last] at hk
      exact mul_left_cancel₀ hrp (by linear_combination -hk)
    refine ⟨hψ, hrp, (hpoly_equiv hψ).mpr hlast_eq, funext fun k ↦ ?_⟩
    by_cases hk : k = Fin.last p
    · subst hk; simp
    · have he := congrFun hr_form k
      rw [Pi.smul_apply, smul_eq_mul, resolvent_mulVec_single_last] at he
      simp only [Pi.smul_apply, smul_eq_mul, calLEigenvector, hk, ↓reduceIte]; rw [he]; ring
  · intro hroot
    have hψ : ψ ≠ 0 := fun h0 ↦ by subst h0; exact calLEigenPoly_eval_zero_ne hp hroot
    refine ⟨hψ, ?_⟩
    have hlast_eq := (hpoly_equiv hψ).mp hroot
    have hr_eq : calLEigenvector p ψ =
        -((gllRefWeights p (Fin.last p) : ℂ)⁻¹) • (Res *ᵥ Pi.single (Fin.last p) (1 : ℂ)) := by
      ext k; rw [Pi.smul_apply, smul_eq_mul, resolvent_mulVec_single_last]
      by_cases hk : k = Fin.last p
      · subst hk; rw [calLEigenvector_last]; linear_combination -hlast_eq
      · simp only [calLEigenvector, hk, ↓reduceIte]; ring
    have hsys : (ψ • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) - DT) *ᵥ calLEigenvector p ψ =
        -((gllRefWeights p (Fin.last p) : ℂ)⁻¹) • Pi.single (Fin.last p) (1 : ℂ) := by
      rw [hr_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, resolvent_calL_mul_eq_one p hψ,
        Matrix.one_mulVec]
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_comm]
    have hdot : Pi.single (Fin.last p) (1 : ℂ) ⬝ᵥ calLEigenvector p ψ = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hdot, one_smul]; ext k; have hk := congrFun hsys k
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linear_combination -hk

/-- Every root `ψ ∈ ℂ` of `calLEigenPoly p` (equivalently every eigenvalue of `L_cal`) has strictly
negative real part `ψ.re < 0`, proved via GLL summation-by-parts (`eq:SBP`). -/
theorem calLMatrixC_eigenvalue_re_neg {p : ℕ} (hp : 1 ≤ p) {ψ : ℂ}
    (hψ : (calLEigenPoly p).eval ψ = 0) : ψ.re < 0 := by
  have heig := ((calLMatrixC_eigenpair_iff hp ψ).2 hψ).2
  set r : Fin (p + 1) → ℂ := calLEigenvector p ψ
  set v : Fin (p + 1) → ℂ := fun k ↦ (2 / (gllRefWeights p k : ℂ)) * r k
  have hrv : ∀ k, r k = ((gllRefWeights p k : ℂ) / 2) * v k := fun k ↦ by
    dsimp only [v]
    have hω : (gllRefWeights p k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (gllRefWeights_pos hp k))
    field_simp [hω]
  have hnorm_mul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  set S : ℂ := ∑ k : Fin (p + 1), star (v k) * (calLMatrixC p *ᵥ r) k
  have hS_rhs : S.re =
      ψ.re * ∑ k : Fin (p + 1), (gllRefWeights p k / 2) * Complex.normSq (v k) := by
    have hS1 : S = ψ * ∑ k : Fin (p + 1),
        (((gllRefWeights p k / 2) * Complex.normSq (v k) : ℝ) : ℂ) := by
      dsimp only [S]; rw [heig, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, hrv k]; push_cast
      rw [← hnorm_mul (v k)]; ring
    rw [hS1, ← Complex.ofReal_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hS_lhs : S.re = -(Complex.normSq (v 0) + Complex.normSq (v (Fin.last p))) / 4 := by
    have hS_exp : S =
        (1 / 2 : ℂ) * (∑ k, ∑ l,
          ((gllRefWeights p l * gllDiffMatrix p l k : ℝ) : ℂ) * (star (v k) * v l)) -
        (1 / 2 : ℂ) * (Complex.normSq (v (Fin.last p)) : ℂ) := by
      dsimp only [S]
      have hterm : ∀ k : Fin (p + 1), star (v k) * (calLMatrixC p *ᵥ r) k =
            (1 / 2 : ℂ) * (∑ l,
              ((gllRefWeights p l * gllDiffMatrix p l k : ℝ) : ℂ) * (star (v k) * v l)) -
            if k = Fin.last p then (1 / 2 : ℂ) * (Complex.normSq (v (Fin.last p)) : ℂ) else 0 := by
        intro k; change star (v k) * (∑ l, (calLMatrix p k l : ℂ) * r l) = _
        simp_rw [calLMatrix_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [hrv l]; push_cast; ring
        · by_cases hk : k = Fin.last p
          · subst hk
            have hω : (gllRefWeights p (Fin.last p) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (ne_of_gt (gllRefWeights_pos hp (Fin.last p)))
            have hsum1 : ∑ l : Fin (p + 1),
                ((if Fin.last p = Fin.last p ∧ l = Fin.last p then
                    (gllRefWeights p (Fin.last p))⁻¹ else 0 : ℝ) : ℂ) * r l =
                (gllRefWeights p (Fin.last p) : ℂ)⁻¹ * r (Fin.last p) := by
              rw [Finset.sum_eq_single (Fin.last p)]
              · simp
              · intro l _ hl; simp [hl]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsum1, hrv (Fin.last p)]; simp only [↓reduceIte]; rw [← hnorm_mul]; field_simp [hω]
          · simp [hk]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    have hD_re : (∑ k, ∑ l,
        ((gllRefWeights p l * gllDiffMatrix p l k : ℝ) : ℂ) * (star (v k) * v l)).re =
        (Complex.normSq (v (Fin.last p)) - Complex.normSq (v 0)) / 2 := by
      have hre : (∑ k, ∑ l,
          ((gllRefWeights p l * gllDiffMatrix p l k : ℝ) : ℂ) * (star (v k) * v l)).re =
          ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * (star (v k) * v l).re := by
        simp_rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, gll_sbp_bilin_symm hp (fun k l ↦ (star (v k) * v l).re)
        (fun k l ↦ by simp [Complex.mul_re, mul_comm]), hnorm_mul, hnorm_mul, Complex.ofReal_re,
        Complex.ofReal_re]
    rw [hS_exp, Complex.sub_re, Complex.mul_re, Complex.mul_re,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
      Complex.ofReal_re, Complex.ofReal_im, hD_re]; ring
  have hvp_ne : v (Fin.last p) ≠ 0 := by
    dsimp only [v, r]; rw [calLEigenvector_last, mul_one]
    exact div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (gllRefWeights_pos hp _)))
  have hnorm_vp_pos : 0 < Complex.normSq (v (Fin.last p)) := Complex.normSq_pos.mpr hvp_ne
  have hnorm_v0_nonneg : 0 ≤ Complex.normSq (v 0) := Complex.normSq_nonneg _
  have hmass_pos : 0 < ∑ k : Fin (p + 1), (gllRefWeights p k / 2) * Complex.normSq (v k) :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp k))
      zero_le_two) (Complex.normSq_nonneg _)) ⟨Fin.last p, Finset.mem_univ _,
      mul_pos (div_pos (gllRefWeights_pos hp (Fin.last p)) zero_lt_two) hnorm_vp_pos⟩
  have hS_neg : S.re < 0 := by linarith
  rw [hS_rhs] at hS_neg; nlinarith

/-! ### Legendre ODE, separability of `calLEigenPoly`, and unconditional diagonalizability -/

private theorem iterate_derivative_C_mul (n : ℕ) (c : ℝ) (q : ℝ[X]) :
    Polynomial.derivative^[n] (Polynomial.C c * q) =
      Polynomial.C c * Polynomial.derivative^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Function.iterate_succ_apply']

private theorem iterate_derivative_one_add_X_mul (n : ℕ) (q : ℝ[X]) :
    Polynomial.derivative^[n] ((1 + Polynomial.X) * q) =
      (1 + Polynomial.X) * Polynomial.derivative^[n] q +
        Polynomial.C (n : ℝ) * Polynomial.derivative^[n - 1] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add,
      one_mul, Polynomial.derivative_C_mul]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.add_sub_cancel,
        Function.iterate_zero, id_eq]
      rw [Function.iterate_one, Nat.cast_one, map_one]; ring
    | succ n =>
      have hsub : n + 1 - 1 = n := rfl
      rw [hsub, Nat.add_sub_cancel,
        ← Function.iterate_succ_apply' Polynomial.derivative (n + 1) q,
        ← Function.iterate_succ_apply' Polynomial.derivative n q]
      push_cast; simp only [Nat.succ_eq_add_one, map_add, map_one]; ring

/-- Exact Legendre identity for the diagonal generalized differentiation entries:
`D^{(l)}_{p, p} = P_p^{(l)}(1) / (l + 1)` for all `p ≥ 1` and `l : ℕ`. -/
theorem genDiffMatrix_last_last_eq_legendre {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    genDiffMatrix p l (Fin.last p) (Fin.last p) =
      (Polynomial.derivative^[l] (Polynomial.legendre p)).eval 1 / ((l : ℝ) + 1) := by
  rw [genDiffMatrix_apply, gllRefNodes_last hp, lagrangePoly_last_eq hp,
    iterate_derivative_C_mul, iterate_derivative_one_add_X_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  have hode := Polynomial.iterate_derivative_legendre_eval_ode p l 1
  simp only [one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
  have hstep : 2 * ((l : ℝ) + 1) * (Polynomial.derivative^[l + 1] (Polynomial.legendre p)).eval 1 =
      ((p : ℝ) - l) * ((p : ℝ) + l + 1) *
        (Polynomial.derivative^[l] (Polynomial.legendre p)).eval 1 := by linarith
  have hiter_succ : Polynomial.derivative^[l] (Polynomial.legendre p).derivative =
      Polynomial.derivative^[l + 1] (Polynomial.legendre p) :=
    (Function.iterate_succ_apply Polynomial.derivative l (Polynomial.legendre p)).symm
  have hp_ne : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := by positivity
  cases l with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, div_one, Function.iterate_zero, id_eq]
    rw [Function.iterate_one, Function.iterate_zero, id_eq] at hstep
    simp only [Nat.cast_zero, zero_add, sub_zero, add_zero, mul_one] at hstep
    have h1 : (1 + 1 : ℝ) * (Polynomial.legendre p).derivative.eval 1 =
        (p : ℝ) * ((p : ℝ) + 1) * (Polynomial.legendre p).eval 1 := by linarith
    rw [h1]; field_simp [hp_ne]
  | succ l =>
    have hiter_prev : Polynomial.derivative^[l] (Polynomial.legendre p).derivative =
        Polynomial.derivative^[l + 1] (Polynomial.legendre p) :=
      (Function.iterate_succ_apply Polynomial.derivative l (Polynomial.legendre p)).symm
    rw [Nat.add_sub_cancel, hiter_succ, hiter_prev]
    have hcomb : ((l + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (1 + 1 : ℝ) *
        (Polynomial.derivative^[l + 1 + 1] (Polynomial.legendre p)).eval 1 +
        ((l + 1 : ℕ) : ℝ) * (Polynomial.derivative^[l + 1] (Polynomial.legendre p)).eval 1 =
        ((p : ℝ) * ((p : ℝ) + 1) / (((l + 1 : ℕ) : ℝ) + 1)) *
          (Polynomial.derivative^[l + 1] (Polynomial.legendre p)).eval 1 := by
      apply mul_left_cancel₀ hcomb
      have hdiv : (((l + 1 : ℕ) : ℝ) + 1) *
          (((p : ℝ) * ((p : ℝ) + 1) / (((l + 1 : ℕ) : ℝ) + 1)) *
            (Polynomial.derivative^[l + 1] (Polynomial.legendre p)).eval 1) =
          (p : ℝ) * ((p : ℝ) + 1) *
            (Polynomial.derivative^[l + 1] (Polynomial.legendre p)).eval 1 := by
        field_simp [hcomb]
      rw [mul_add, hdiv]; linear_combination hstep
    rw [h2]; field_simp [hp_ne, hcomb]

/-- Second-order polynomial ODE satisfied by `Q p = (1 / ω_p) • calLEigenPolyReal p`:
`X Q'' - 2 (X + p) Q' + 2 (p + 1) Q = 0`. -/
theorem calLEigenPolyReal_ode {p : ℕ} (hp : 1 ≤ p) :
    let Q : ℝ[X] := Polynomial.C ((gllRefWeights p (Fin.last p))⁻¹) * calLEigenPolyReal p
    Polynomial.X * Q.derivative.derivative -
      Polynomial.C (2 : ℝ) * (Polynomial.X + Polynomial.C (p : ℝ)) * Q.derivative +
      Polynomial.C (2 * ((p : ℝ) + 1)) * Q = 0 := by
  intro Q
  have hω_ne : gllRefWeights p (Fin.last p) ≠ 0 := ne_of_gt (gllRefWeights_pos hp (Fin.last p))
  set a : ℕ → ℝ := fun l ↦
    (gllRefWeights p (Fin.last p))⁻¹ * genDiffMatrix p l (Fin.last p) (Fin.last p)
  have ha_zero : a 0 = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
    dsimp only [a]
    rw [gllRefWeights_last_eq hp, genDiffMatrix_zero, Matrix.one_apply_eq, mul_one, inv_div]
  have ha_rec : ∀ l : ℕ, 2 * ((l : ℝ) + 2) * a (l + 1) =
      ((p : ℝ) - l) * ((p : ℝ) + l + 1) * a l := fun l ↦ by
    dsimp only [a]
    rw [gllRefWeights_last_eq hp, genDiffMatrix_last_last_eq_legendre hp (l + 1),
      genDiffMatrix_last_last_eq_legendre hp l]
    have hode := Polynomial.iterate_derivative_legendre_eval_ode p l 1
    simp only [one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
    have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
    have hl2 : (l : ℝ) + 2 ≠ 0 := by positivity
    push_cast; rw [show (l : ℝ) + 1 + 1 = (l : ℝ) + 2 by ring]
    field_simp [hl1, hl2]; nlinarith [hode]
  have hQ_eq : Q = Polynomial.X ^ (p + 1) +
      ∑ l ∈ Finset.range (p + 1), Polynomial.C (a l) * Polynomial.X ^ (p - l) := by
    dsimp only [Q, a]
    rw [calLEigenPolyReal_def, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hω_ne, map_one,
      one_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, ← map_mul]
  have hQ_coeff : ∀ m : ℕ, Q.coeff m =
      if m = p + 1 then 1 else if m ≤ p then a (p - m) else 0 := fun m ↦ by
    rw [hQ_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum_coeff : (∑ l ∈ Finset.range (p + 1),
        Polynomial.C (a l) * Polynomial.X ^ (p - l)).coeff m =
        ∑ l ∈ Finset.range (p + 1), if m = p - l then a l else 0 := by
      change (Polynomial.lcoeff ℝ m) (∑ l ∈ Finset.range (p + 1),
        Polynomial.C (a l) * Polynomial.X ^ (p - l)) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by simp
    rw [hsum_coeff]
    by_cases hm1 : m = p + 1
    · subst hm1
      rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]; simp
    · by_cases hmp : m ≤ p
      · have h1 : ∑ l ∈ Finset.range (p + 1), (if m = p - l then a l else 0) = a (p - m) := by
          rw [Finset.sum_eq_single (p - m)]
          · exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim
          · intro l hl hne
            have hlt : l ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
            exact ite_eq_right_iff.mpr fun h ↦ by omega
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        simp only [hm1, hmp, ↓reduceIte, zero_add, h1]
      · rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
        simp only [hm1, hmp, ↓reduceIte, add_zero]
  ext m; rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub]
  have h1' : (Polynomial.X * Q.derivative.derivative).coeff m =
      ((m : ℝ) * ((m : ℝ) + 1)) * Q.coeff (m + 1) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      push_cast; ring
  have h2 : (Polynomial.C (2 : ℝ) * (Polynomial.X + Polynomial.C (p : ℝ)) * Q.derivative).coeff m =
      2 * (m : ℝ) * Q.coeff m + 2 * (p : ℝ) * ((m : ℝ) + 1) * Q.coeff (m + 1) := by
    have hsplit : Polynomial.C (2 : ℝ) * (Polynomial.X + Polynomial.C (p : ℝ)) * Q.derivative =
        Polynomial.C (2 : ℝ) * (Polynomial.X * Q.derivative) +
          Polynomial.C (2 * (p : ℝ)) * Q.derivative := by rw [Polynomial.C_mul]; ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_derivative]
    cases m with
    | zero => simp
    | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [h1', h2, Polynomial.coeff_C_mul Q]
  rw [show ((m : ℝ) * ((m : ℝ) + 1)) * Q.coeff (m + 1) -
        (2 * (m : ℝ) * Q.coeff m + 2 * (p : ℝ) * ((m : ℝ) + 1) * Q.coeff (m + 1)) +
        2 * ((p : ℝ) + 1) * Q.coeff m =
      ((m : ℝ) + 1) * ((m : ℝ) - 2 * (p : ℝ)) * Q.coeff (m + 1) +
        2 * ((p : ℝ) + 1 - (m : ℝ)) * Q.coeff m by ring, hQ_coeff (m + 1), hQ_coeff m]
  by_cases hm_gt : p + 1 < m
  · simp only [show ¬ m + 1 = p + 1 by omega, show ¬ m + 1 ≤ p by omega,
      show ¬ m = p + 1 by omega, show ¬ m ≤ p by omega, ↓reduceIte]; ring
  · by_cases hm_eq : m = p + 1
    · subst hm_eq
      simp only [show ¬ p + 1 + 1 = p + 1 by omega, show ¬ p + 1 + 1 ≤ p by omega, ↓reduceIte]
      push_cast; ring
    · by_cases hm_p : m = p
      · subst hm_p; simp only [show ¬ m = m + 1 by omega, le_refl, Nat.sub_self, ↓reduceIte,
          ha_zero]; ring
      · set l : ℕ := p - m - 1
        simp only [show ¬ m + 1 = p + 1 by omega, show m + 1 ≤ p by omega,
          show ¬ m = p + 1 by omega, show m ≤ p by omega, ↓reduceIte,
          show p - (m + 1) = l by omega, show p - m = l + 1 by omega]
        have hm_cast : (m : ℝ) = (p : ℝ) - (l : ℝ) - 1 := by
          have : ((m + l + 1 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast (show m + l + 1 = p by omega)
          push_cast at this; linarith
        rw [hm_cast]; linarith [ha_rec l]

private theorem iterate_derivative_ode_eval {p : ℕ} {Q : ℂ[X]}
    (hode : Polynomial.X * Q.derivative.derivative -
      Polynomial.C (2 : ℂ) * (Polynomial.X + Polynomial.C (p : ℂ)) * Q.derivative +
      Polynomial.C (2 * ((p : ℂ) + 1)) * Q = 0) :
    ∀ k : ℕ,
      Polynomial.X * Polynomial.derivative^[k + 2] Q +
        (Polynomial.C (k : ℂ) - Polynomial.C (2 : ℂ) * (Polynomial.X + Polynomial.C (p : ℂ))) *
          Polynomial.derivative^[k + 1] Q +
        Polynomial.C (2 * ((p : ℂ) + 1 - (k : ℂ))) * Polynomial.derivative^[k] Q = 0 := by
  intro k; induction k with
  | zero => simpa [Function.iterate_succ_apply', sub_eq_add_neg] using hode
  | succ k ih =>
    have hd := congrArg Polynomial.derivative ih
    rw [Polynomial.derivative_zero, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_C, zero_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      Polynomial.derivative_C_mul] at hd
    simp only [← Function.iterate_succ_apply' Polynomial.derivative] at hd
    rw [← hd]; push_cast; simp only [map_add, map_sub, map_mul, map_one]; ring

private theorem iterate_derivative_monic_top {K : Type*} [CommRing K] {f : K[X]} {n : ℕ}
    (hm : f.Monic) (hd : f.natDegree = n) :
    Polynomial.derivative^[n] f = Polynomial.C (n.factorial : K) := by
  have hsub : ∀ m (r : K[X]), (Polynomial.derivative^[m] r).natDegree ≤ r.natDegree - m := by
    intro m; induction m with
    | zero => intro r; simp
    | succ m ihm =>
      intro r; rw [Function.iterate_succ_apply]
      exact (ihm r.derivative).trans (by have := Polynomial.natDegree_derivative_le r; omega)
  have hle : (Polynomial.derivative^[n] f).natDegree ≤ 0 := by simpa [hd] using hsub n f
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle),
    Polynomial.coeff_iterate_derivative, zero_add, ← hd, hm.coeff_natDegree, nsmul_eq_mul,
    mul_one, hd, Nat.descFactorial_self]

private theorem calLEigenPoly_roots_card_nodup {p : ℕ} (hp : 1 ≤ p) :
    (calLEigenPoly p).roots.Nodup ∧ (calLEigenPoly p).roots.card = p + 1 := by
  have hω_ne : gllRefWeights p (Fin.last p) ≠ 0 := ne_of_gt (gllRefWeights_pos hp (Fin.last p))
  have hωC_ne : (gllRefWeights p (Fin.last p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
  set QR : ℝ[X] := Polynomial.C ((gllRefWeights p (Fin.last p))⁻¹) * calLEigenPolyReal p
  set QC : ℂ[X] := QR.map (algebraMap ℝ ℂ)
  have hQC_eq : QC = Polynomial.C ((gllRefWeights p (Fin.last p) : ℂ)⁻¹) * calLEigenPoly p := by
    dsimp only [QC, QR, calLEigenPoly]; rw [Polynomial.map_mul, Polynomial.map_C, map_inv₀]; rfl
  have htail_deg : (∑ l ∈ Finset.range (p + 1),
      Polynomial.C ((gllRefWeights p (Fin.last p))⁻¹ *
        genDiffMatrix p l (Fin.last p) (Fin.last p)) * Polynomial.X ^ (p - l)).natDegree ≤ p := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le p,
      fun l _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le p l)⟩
  have hQR_split : QR = Polynomial.X ^ (p + 1) +
      ∑ l ∈ Finset.range (p + 1),
        Polynomial.C ((gllRefWeights p (Fin.last p))⁻¹ *
          genDiffMatrix p l (Fin.last p) (Fin.last p)) * Polynomial.X ^ (p - l) := by
    dsimp only [QR]
    rw [calLEigenPolyReal_def, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hω_ne, map_one,
      one_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, ← map_mul]
  have hQR_monic : QR.Monic := hQR_split ▸ (Polynomial.monic_X_pow (p + 1)).add_of_left <| by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le htail_deg))
  have hQC_monic : QC.Monic := hQR_monic.map (algebraMap ℝ ℂ)
  have hQC_deg : QC.natDegree = p + 1 := by
    rw [hQR_monic.natDegree_map (algebraMap ℝ ℂ), hQR_split,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_of_le htail_deg),
      Polynomial.natDegree_X_pow]
  have hQC_ode : Polynomial.X * QC.derivative.derivative -
      Polynomial.C (2 : ℂ) * (Polynomial.X + Polynomial.C (p : ℂ)) * QC.derivative +
      Polynomial.C (2 * ((p : ℂ) + 1)) * QC = 0 := by
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (calLEigenPolyReal_ode hp)
    rw [Polynomial.map_zero, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map] at hmap
    simpa [QC, QR] using hmap
  have hno_mult : ∀ z ∈ QC.roots, QC.derivative.eval z ≠ 0 := by
    intro z hz hdz
    have hz_root : QC.eval z = 0 := (Polynomial.mem_roots hQC_monic.ne_zero).mp hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      subst h0; rw [hQC_eq, Polynomial.eval_mul, Polynomial.eval_C] at hz_root
      exact calLEigenPoly_eval_zero_ne hp
        ((mul_eq_zero.mp hz_root).resolve_left (inv_ne_zero hωC_ne))
    have hall : ∀ n : ℕ, (Polynomial.derivative^[n] QC).eval z = 0 := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        match n with
        | 0 => simpa using hz_root
        | 1 => simpa using hdz
        | k + 2 =>
          have hk := congrArg (Polynomial.eval z) (iterate_derivative_ode_eval hQC_ode k)
          simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at hk
          rw [ih (k + 1) (by omega), ih k (by omega), mul_zero, mul_zero, add_zero, add_zero] at hk
          exact (mul_eq_zero.mp hk).resolve_left hz_ne
    have htop := hall (p + 1)
    rw [iterate_derivative_monic_top hQC_monic hQC_deg, Polynomial.eval_C] at htop
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1)) htop
  rw [show (calLEigenPoly p).roots = QC.roots by
    rw [hQC_eq, Polynomial.roots_C_mul _ (inv_ne_zero hωC_ne)]]
  exact ⟨Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero hno_mult,
    by rw [← (IsAlgClosed.splits QC).natDegree_eq_card_roots, hQC_deg]⟩

private theorem eigenvectors_linearIndependent {p : ℕ} (hp : 1 ≤ p) {ψ : Fin (p + 1) → ℂ}
    (hinj : Function.Injective ψ) (hroots : ∀ j, (calLEigenPoly p).eval (ψ j) = 0) :
    ∀ (s : Finset (Fin (p + 1))) (c : Fin (p + 1) → ℂ),
      (∑ j ∈ s, c j • calLEigenvector p (ψ j) = 0) → ∀ j ∈ s, c j = 0 := by
  intro s; induction s using Finset.induction_on with
  | empty => intro _ _ j hj; exact (Finset.notMem_empty j hj).elim
  | insert j₀ s hj₀ ih =>
    intro c hsum; rw [Finset.sum_insert hj₀] at hsum
    have heig : ∀ j, calLMatrixC p *ᵥ calLEigenvector p (ψ j) =
        ψ j • calLEigenvector p (ψ j) := fun j ↦
      ((calLMatrixC_eigenpair_iff hp (ψ j)).2 (hroots j)).2
    have hLfin : ∀ t : Finset (Fin (p + 1)),
        calLMatrixC p *ᵥ (∑ j ∈ t, c j • calLEigenvector p (ψ j)) =
          ∑ j ∈ t, (ψ j * c j) • calLEigenvector p (ψ j) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t hat iht =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, Matrix.mulVec_add, Matrix.mulVec_smul,
          heig a, iht, smul_smul, mul_comm (c a) (ψ a)]
    have hsub : ∑ j ∈ s, ((ψ j - ψ j₀) * c j) • calLEigenvector p (ψ j) = 0 := by
      have hL := congrArg (calLMatrixC p *ᵥ ·) hsum
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, heig j₀, smul_comm,
        hLfin s] at hL
      have h1 : ψ j₀ • (c j₀ • calLEigenvector p (ψ j₀)) +
          ∑ j ∈ s, ψ j₀ • (c j • calLEigenvector p (ψ j)) = 0 := by
        simpa [smul_add, Finset.smul_sum] using congrArg (ψ j₀ • ·) hsum
      have hdiff := congrArg₂ (· - ·) hL h1
      rw [sub_self, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hdiff
      convert hdiff using 2 with j _; rw [smul_smul, ← sub_smul, sub_mul]
    have hcs : ∀ j ∈ s, c j = 0 := fun j hj ↦
      (mul_eq_zero.mp (ih (fun k ↦ (ψ k - ψ j₀) * c k) hsub j hj)).resolve_left
        (sub_ne_zero.mpr fun heq ↦ hj₀ (hinj heq ▸ hj))
    have hcj₀ : c j₀ = 0 := by
      rw [Finset.sum_eq_zero fun j hj ↦ by rw [hcs j hj, zero_smul], add_zero] at hsum
      simpa using congrFun hsum (Fin.last p)
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hcj₀
    · exact hcs j hjs

/-- Unconditional complex diagonalization of `L_cal` (`eq:calL_from_psib`, Section 4.4.1):
for every `p ≥ 1`, there exist `p + 1` distinct roots `ψ : Fin (p + 1) → ℂ` of `calLEigenPoly p`
with strictly negative real parts and an invertible eigenvector matrix `R` whose columns are
`calLEigenvector p (ψ j)` such that `calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹`. -/
theorem exists_calL_diagonalization {p : ℕ} (hp : 1 ≤ p) :
    ∃ (ψ : Fin (p + 1) → ℂ) (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ),
      IsUnit R ∧
      (∀ j, (ψ j).re < 0) ∧
      (∀ j, (calLEigenPoly p).eval (ψ j) = 0) ∧
      (∀ k j, R k j = calLEigenvector p (ψ j) k) ∧
      calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := calLEigenPoly_roots_card_nodup hp
  let e : (calLEigenPoly p).roots.toFinset ≃ Fin (p + 1) :=
    Finset.equivFinOfCardEq (by rw [Multiset.toFinset_card_of_nodup hnodup, hcard])
  let ψ : Fin (p + 1) → ℂ := fun j ↦ (e.symm j).val
  have hinj : Function.Injective ψ := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have hpoly_ne : calLEigenPoly p ≠ 0 := fun h0 ↦ by
    have h := calLEigenPoly_eval_zero_ne hp; simp [h0] at h
  have hroots : ∀ j, (calLEigenPoly p).eval (ψ j) = 0 := fun j ↦
    (Polynomial.mem_roots hpoly_ne).mp (Multiset.mem_toFinset.mp (e.symm j).2)
  let R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := Matrix.of fun k j ↦ calLEigenvector p (ψ j) k
  have hR_unit : IsUnit R := isUnit_of_mulVec_eq_zero_imp fun c hc ↦ funext fun j ↦
    eigenvectors_linearIndependent hp hinj hroots Finset.univ c (funext fun k ↦ by
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hk using 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _) j (Finset.mem_univ j)
  have hLR : calLMatrixC p * R = R * Matrix.diagonal ψ := by
    ext k j; rw [Matrix.mul_diagonal, Matrix.mul_apply]
    change ∑ m : Fin (p + 1), calLMatrixC p k m * calLEigenvector p (ψ j) m =
      calLEigenvector p (ψ j) k * ψ j
    rw [mul_comm]; exact congrFun (((calLMatrixC_eigenpair_iff hp (ψ j)).2 (hroots j)).2) k
  exact ⟨ψ, R, hR_unit, fun j ↦ calLMatrixC_eigenvalue_re_neg hp (hroots j), hroots,
    fun _ _ ↦ rfl, by
      rw [← hLR, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit), mul_one]⟩

/-- Complex diagonalization of the 1D diagonal block factor `L_{1d} = I - 2 λ L_cal`
(`eq:L1D_from_psib`, Section 4.4.1). -/
theorem blockL1D_diagonalization {p : ℕ} (lam : ℝ) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    (blockL1D p lam).map (algebraMap ℝ ℂ) =
      R * Matrix.diagonal (fun j ↦ 1 - 2 * (lam : ℂ) * ψ j) * R⁻¹ := by
  have hR_det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmap : (blockL1D p lam).map (algebraMap ℝ ℂ) =
      (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) - (2 * (lam : ℂ)) • calLMatrixC p := by
    ext k l; by_cases hkl : k = l <;> simp [blockL1D_def, calLMatrixC_apply, hkl]
  rw [hmap, hdiag]
  have hone : (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) =
      R * Matrix.diagonal (fun _ : Fin (p + 1) ↦ (1 : ℂ)) * R⁻¹ := by
    rw [Matrix.diagonal_one, mul_one, Matrix.mul_nonsing_inv R hR_det]
  have hdiag_sub : Matrix.diagonal (fun j ↦ 1 - 2 * (lam : ℂ) * ψ j) =
      Matrix.diagonal (fun _ : Fin (p + 1) ↦ (1 : ℂ)) -
        (2 * (lam : ℂ)) • Matrix.diagonal ψ := by
    ext k l; by_cases hkl : k = l <;> simp [Matrix.diagonal, hkl]
  rw [hdiag_sub, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hone]

end

end Papers.arxiv_2310_19521

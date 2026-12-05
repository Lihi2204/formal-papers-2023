module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.Models2DJinXin
public import Papers.arxiv_2312_16323.EulerD2Q4

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancy Counterexamples (`arXiv:2312.16323`)

Formalizes standard-Lean-axiom refutations of the locally repairable compiled discrepancies found in
`main.tex`:

1. Example 5 (`main.tex:507`): the printed `D2Q4` moments matrix has `[-a, -a, 0, 0]` in row 2
   instead of `[-a, a, 0, 0]`, giving `det(Q_printed) = 0` for every `a : ℝ` and `p ≥ 1`.
2. Example 7 (`main.tex:748`), Example 8 (`main.tex:930`), Example 9 (`main.tex:972`), and
   Sec. 5.1 (`main.tex:1546`): Example 7 prints `J_Λ = a² I_p` whereas `J_Λ = (a² / 2) I_{2p}`;
   Example 8 omits `⊗ I_p` on `A₂`, Example 9 omits `⊗ I_p` on `Q̄⁺`, and Sec. 5.1 writes
   `0_{dkp × dkp}` for the `(sdp) × (sdp)` matrix `Ĉ_{(p)}⁻¹`.
3. Proposition 2 (, `main.tex:823`): the `{1,2}`-reflexive generalized inverse
   conditions `Q̄ Q̄⁺ Q̄ = Q̄` and `Q̄⁺ Q̄ Q̄⁺ = Q̄⁺` do not uniquely determine `Q̄⁺` when `0 < h`
   and `0 < p` (so `h ≥ 1, p ≥ 1`).
4. Example 3 (`main.tex:279`), Sec. 5.1 (`main.tex:1431`), and Sec. 5.2 (`main.tex:1611`):
   the subcharacteristic bounds omit absolute values around wave/advection speeds (`c₁, c₂`,
   `u, v`), violating monotonicity for negative speeds even though all standing hypotheses hold.
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2312_16323

private lemma fin4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-! ### 1. Erratum 1: Example 5 Printed D2Q4 Moments Matrix (`main.tex:507`) -/

section ErratumEx5

/-- Printed `D2Q4` velocity vector from `main.tex:507`, where row 2 has `[-a, -a, 0, 0]`. -/
def d2q4PrintedVel (a : ℝ) (i : Fin 2) : Fin 4 → ℝ := ![![-a, -a, 0, 0], ![0, 0, -a, a]] i

lemma d2q4PrintedVel_def (a : ℝ) (i : Fin 2) :
    d2q4PrintedVel a i = ![![-a, -a, 0, 0], ![0, 0, -a, a]] i := by rfl

@[simp, grind =]
lemma d2q4PrintedVel_apply (a : ℝ) (i : Fin 2) (w : Fin 4) :
    d2q4PrintedVel a i w = ![![-a, -a, 0, 0], ![0, 0, -a, a]] i w := by rfl

/-- Printed `D2Q4` moments matrix from `main.tex:507`. -/
def d2q4PrintedMomentsMatrix (a : ℝ) (p : ℕ) : Matrix (MomentRow 2 1 p) (Fin 4 × Fin p) ℝ :=
  momentsMatrix (d2q4PrintedVel a) (d2q4H p)

lemma d2q4PrintedMomentsMatrix_def (a : ℝ) (p : ℕ) :
    d2q4PrintedMomentsMatrix a p = momentsMatrix (d2q4PrintedVel a) (d2q4H p) := by rfl

private lemma det_fin_four_printed (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
        M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
        M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
        M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
        M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs : ∀ i : Fin 4, ∀ j : Fin 3,
      i.succAbove j = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 by rfl, hs, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 by rfl, fin4_2, fin4_3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

/-- Refutation of `main.tex:507`: the printed `D2Q4` moments matrix has determinant `0` and is
singular for every `a : ℝ` and every `p ≥ 1`. -/
theorem erratum_ex5_printed_momentsMatrix_singular (a : ℝ) {p : ℕ} (hp : 0 < p) :
    momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4PrintedMomentsMatrix a p) = 0 ∧
      ¬ IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4) (d2q4PrintedMomentsMatrix a p) := by
  have hsq : momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (d2q4PrintedMomentsMatrix a p) =
      Matrix.of ![![1, 1, 1, 1], ![-a, -a, 0, 0], ![0, 0, -a, a], ![1, 1, -1, -1]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [d2q4PrintedMomentsMatrix_def, d2q4H_def]
    exact momentsMatrixSq_kronecker (by omega) (d2q4PrintedVel a) (Matrix.of ![![1, 1, -1, -1]]) _
      (fun w ↦ by fin_cases w <;> simp)
      (fun i w ↦ by fin_cases i <;> fin_cases w <;> simp)
      (fun l w ↦ by fin_cases l; fin_cases w <;> simp)
  have hdet4 : (Matrix.of
      ![![(1 : ℝ), 1, 1, 1], ![-a, -a, 0, 0], ![0, 0, -a, a], ![1, 1, -1, -1]]).det = 0 := by
    rw [det_fin_four_printed]; simp only [Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]; ring
  have hdet0 : momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4PrintedMomentsMatrix a p) = 0 := by
    rw [momentsDet_def, hsq, Matrix.det_kronecker, hdet4, Fintype.card_fin,
      zero_pow hp.ne', zero_mul]
  refine ⟨hdet0, fun hInv ↦ ?_⟩
  rw [isInvertibleMomentsMatrix_iff_det_ne_zero] at hInv; exact hInv hdet0

end ErratumEx5

/-! ### 2. Erratum 2: Dimension and Factor Discrepancies (Ex. 7, 8, 9 & Sec. 5.1) -/

section ErratumEx7AndDims

/-- Refutation of `main.tex:748` (Example 7): for `D2Q4` with `a ≠ 0` and `p ≥ 1`, `J_Λ` has order
`2 * p ≠ p`, and `J_Λ = (a² / 2) I_{2p} ≠ a² I_{2p}`. -/
theorem erratum_ex7_d2q4_jVelMatrix_ne_a_sq {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : a ≠ 0)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    Fintype.card (Fin 2 × Fin p) ≠ Fintype.card (Fin p) ∧
      jVelMatrix (d2q4Vel a) (d2q4Maxwellian a flux) u ≠
        a ^ 2 • (1 : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ) := by
  refine ⟨by simp [Fintype.card_prod]; omega, fun hEq ↦ ?_⟩
  rw [jVelMatrix_d2q4 ha hf0 hf1] at hEq
  have hentry := congrFun (congrFun hEq (0, ⟨0, hp⟩)) (0, ⟨0, hp⟩)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  exact pow_ne_zero 2 ha (by linarith only [hentry])

/-- Refutation of dimension omissions in Examples 8 (`main.tex:930`), 9 (`main.tex:972`), and
Sec. 5.1 (`main.tex:1546`): `(d + 1) * p ≠ d + 1` and `k * p ≠ k` when `1 < p`, and
`s * d * p ≠ d * k * p` when `s ≠ k` (e.g. `s = 2` or `s = 3` vs `k = 4` for `D2Q4`). -/
theorem erratum_kronecker_dimension_mismatch {p : ℕ} (hp : 1 < p) :
    Fintype.card (ReducedMomentRow 2 p) ≠ 3 ∧ Fintype.card (Fin 8 × Fin p) ≠ 8 ∧
      (∀ d s k : ℕ, 0 < d → s ≠ k → s * d * p ≠ d * k * p) := by
  refine ⟨by simp [Fintype.card_sum, Fintype.card_prod]; omega,
    by simp [Fintype.card_prod]; omega, fun d s k hd hsk hEq ↦ hsk ?_⟩
  have hp0 : 0 < p := by omega
  have h1 : s * (d * p) = k * (d * p) := by linarith only [hEq]
  exact mul_right_cancel₀ (mul_pos hd hp0).ne' h1

end ErratumEx7AndDims

/-! ### 3. Erratum 3: Non-Uniqueness of `{1,2}`-Reflexive Inverse (`main.tex:823`) -/

section ErratumProp2

private lemma momentSelector01_mul_momentSelector2_transpose (d h p : ℕ) :
    momentSelector01 d h p * (momentSelector2 d h p)ᵀ = 0 := by
  ext row lc
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases row with r | ir <;>
    simp [momentSelector2_def, Matrix.transpose_apply]

/-- Refutation of `main.tex:823` (Proposition 2): whenever `0 < h` and `0 < p` and `Q` is an
invertible moments matrix, there exists a second matrix `QbarPlusAlt ≠ reducedMomentsPinv hk Q`
that also satisfies both `{1,2}`-reflexive inverse equations `Q̄ Q̄⁺ Q̄ = Q̄` and
`Q̄⁺ Q̄ Q̄⁺ = Q̄⁺`. -/
theorem erratum_prop2_reflexiveInverse_not_unique {d h k p : ℕ} (hk : 1 + d + h = k)
    (hh : 0 < h) (hp : 0 < p) {vel : Fin d → Fin k → ℝ}
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    ∃ QbarPlusAlt : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ,
      Matrix.IsReflexiveInverse (reducedMomentsMatrix p vel) QbarPlusAlt ∧
        QbarPlusAlt ≠ reducedMomentsPinv hk (momentsMatrix vel H) := by
  let Z : Matrix (Fin h × Fin p) (ReducedMomentRow d p) ℝ :=
    Matrix.of fun lr col ↦ if lr = (⟨0, hh⟩, ⟨0, hp⟩) ∧ col = Sum.inl ⟨0, hp⟩ then 1 else 0
  let Q := momentsMatrix vel H
  let Qbar := reducedMomentsMatrix p vel
  let QbarPlusAlt : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ :=
    momentsInv hk Q * (reducedMomentInclusion d h p + (momentSelector2 d h p)ᵀ * Z)
  have hRight : Qbar * QbarPlusAlt = 1 := by
    calc Qbar * QbarPlusAlt
        = (Qbar * momentsInv hk Q) *
            (reducedMomentInclusion d h p + (momentSelector2 d h p)ᵀ * Z) := by
            simp only [QbarPlusAlt, Matrix.mul_assoc]
      _ = momentSelector01 d h p * reducedMomentInclusion d h p +
            (momentSelector01 d h p * (momentSelector2 d h p)ᵀ) * Z := by
            rw [reducedMomentsMatrix_mul_momentsInv hk hQ, Matrix.mul_add, Matrix.mul_assoc]
      _ = 1 := by
            rw [momentSelector01_mul_reducedMomentInclusion,
              momentSelector01_mul_momentSelector2_transpose, Matrix.zero_mul, add_zero]
  have hRefl : Matrix.IsReflexiveInverse Qbar QbarPlusAlt :=
    Matrix.isReflexiveInverse_iff.mpr
      ⟨by rw [hRight, Matrix.one_mul], by rw [Matrix.mul_assoc, hRight, Matrix.mul_one]⟩
  refine ⟨QbarPlusAlt, hRefl, fun hEq ↦ ?_⟩
  have hH : H * QbarPlusAlt = H * reducedMomentsPinv hk Q := by rw [hEq]
  have hL : H * QbarPlusAlt = Z := by
    calc H * QbarPlusAlt
        = (H * momentsInv hk Q) *
            (reducedMomentInclusion d h p + (momentSelector2 d h p)ᵀ * Z) := by
            simp only [QbarPlusAlt, Matrix.mul_assoc]
      _ = momentSelector2 d h p * reducedMomentInclusion d h p +
            (momentSelector2 d h p * (momentSelector2 d h p)ᵀ) * Z := by
            rw [highMoment_mul_momentsInv hk hQ, Matrix.mul_add, Matrix.mul_assoc]
      _ = Z := by
            have hS2 : momentSelector2 d h p * (momentSelector2 d h p)ᵀ = 1 := by
              ext lr jc; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
              simp only [Matrix.transpose_apply, momentSelector2_apply_inl,
                momentSelector2_apply_inr, mul_zero, Finset.sum_const_zero, zero_add,
                Matrix.one_apply]
              rw [Finset.sum_eq_single lr]
              · simp [eq_comm]
              · intro x _ hx; simp [hx.symm]
              · intro hlr; exact absurd (Finset.mem_univ lr) hlr
            rw [momentSelector2_mul_reducedMomentInclusion, zero_add, hS2, Matrix.one_mul]
  rw [hL, highMoment_mul_reducedMomentsPinv hk hQ] at hH
  have hentry := congrFun (congrFun hH (⟨0, hh⟩, ⟨0, hp⟩)) (Sum.inl ⟨0, hp⟩)
  simp [Z] at hentry

/-- Concrete `D2Q4` (`d = 2, k = 4, h = 1, p = 1, a = 1`) witness refuting `main.tex:823`. -/
theorem erratum_prop2_d2q4_witness :
    ∃ QbarPlusAlt : Matrix (Fin 4 × Fin 1) (ReducedMomentRow 2 1) ℝ,
      Matrix.IsReflexiveInverse (reducedMomentsMatrix 1 (d2q4Vel 1)) QbarPlusAlt ∧
        QbarPlusAlt ≠ reducedMomentsPinv (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrix 1 1) := by
  have hQ : IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4)
      (momentsMatrix (d2q4Vel 1) (d2q4H 1)) := by
    rw [← d2q4MomentsMatrix_def]
    exact isInvertibleMomentsMatrix_d2q4 one_ne_zero 1
  simpa only [d2q4MomentsMatrix_def] using
    erratum_prop2_reflexiveInverse_not_unique (by omega : 1 + 2 + 1 = 4) zero_lt_one zero_lt_one hQ

end ErratumProp2

/-! ### 4. Erratum 4: Missing Absolute Values in Subcharacteristic Bounds -/

section ErratumSubcharacteristic

/-- Refutation of `main.tex:279` and `main.tex:1431`: for `c₁ = c₂ = -10`, `α = 0`, `a = 1`,
all standing hypotheses (`0 < a`) and the literal printed inequality `a > 2 max(c₁, c₂)` hold,
yet the `D2Q4` Maxwellian is strictly decreasing in component `1` and fails Bouchut monotonicity. -/
theorem erratum_ade_subcharacteristic_without_abs :
    let c₁ : ℝ := -10; let c₂ : ℝ := -10; let α : ℝ := 0; let a : ℝ := 1
    0 < a ∧ 2 * max c₁ c₂ < a ∧
      IsValidMaxwellian (d2q4Vel a) (adeSystem c₁ c₂ α).flux
        (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) ∧
      (∀ u : Fin 1 → ℝ,
        ¬ (adeHessian u *
          maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u 1).PosDef) := by
  intro c₁ c₂ α a
  refine ⟨by norm_num [a], by norm_num [c₁, c₂, a],
    isValidMaxwellian_d2q4 (by norm_num [a]) _, fun u hPos ↦ ?_⟩
  have hflux0 : DifferentiableAt ℝ ((adeSystem c₁ c₂ α).flux 0) u := by
    rw [differentiableAt_pi]; intro r; fin_cases r
    simpa [adeSystem_flux_zero] using
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt).const_mul
        c₁).differentiableAt
  have hflux1 : DifferentiableAt ℝ ((adeSystem c₁ c₂ α).flux 1) u := by
    rw [differentiableAt_pi]; intro r; fin_cases r
    simpa [adeSystem_flux_one] using
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt).const_mul
        c₂).differentiableAt
  have hJ0 : fluxJacobian ((adeSystem c₁ c₂ α).flux 0) u = c₁ • 1 := by
    have hf : HasFDerivAt ((adeSystem c₁ c₂ α).flux 0)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          c₁ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) u := by
      rw [hasFDerivAt_pi]; intro r; fin_cases r
      simpa [adeSystem_flux_zero] using
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt).const_mul
          c₁
    ext r c'; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c'
    simp [fluxJacobian_apply, hf.fderiv]
  have hM1 : maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u 1 =
      (1 / 4 + c₁ / (2 * a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [maxwellianBlock_d2q4 hflux0 hflux1 1, hJ0]
    ext r c'; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c'
    simp; ring
  have hq := hPos.dotProduct_mulVec_pos (x := fun _ ↦ 1) (fun h ↦ by simpa using congrFun h 0)
  rw [adeHessian_def, Matrix.one_mul, hM1] at hq
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, c₁, a] at hq
  linarith

/-- Refutation of `main.tex:1611`: for `γ = 7 / 5`, `u = ![1, -10, 0, 52.5]`, `a = 5`, all
standing hypotheses (`1 < γ`, `u ∈ nsDomain γ`, `0 < a`) and the literal printed inequality
`2 * max (vx + c) (vy + c) < a` hold, yet `2 * max (|vx| + c) (|vy| + c) ≥ a`, the printed
spectral-radius equality `max (ρ f₁', ρ f₂') = max (vx + c, vy + c)` fails, and the `l = 1`
Euler `D2Q4` Maxwellian block is not positive definite. -/
theorem erratum_ns_subcharacteristic_without_abs :
    let γ : ℝ := 7 / 5; let u : Fin 4 → ℝ := ![1, -10, 0, 105 / 2]; let a : ℝ := 5
    let vx := u 1 / u 0; let vy := u 2 / u 0; let c := √(γ * nsPressure γ u / u 0)
    1 < γ ∧ u ∈ nsDomain γ ∧ 0 < a ∧ 2 * max (vx + c) (vy + c) < a ∧
      (∃ μ ∈ spectrum ℝ (fluxJacobian (nsFlux γ 0) u), max (vx + c) (vy + c) < |μ|) ∧
      ¬ (nsHessian γ u * maxwellianBlock (d2q4Maxwellian a (nsFlux γ)) u 1).PosDef := by
  intro γ u a vx vy c
  have hγ : 1 < γ := by norm_num [γ]
  have hu : u ∈ nsDomain γ := by
    rw [nsDomain_def]; refine ⟨by norm_num [u], ?_⟩; norm_num [nsPressure_def, u, γ]
  have hc_ge : 1 ≤ c := by
    have hP : nsPressure γ u = 1 := by norm_num [nsPressure_def, u, γ]
    dsimp only [c]; rw [hP, show u 0 = 1 by rfl]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num [γ])
  have hc_lt : c < 2 := by
    have hP : nsPressure γ u = 1 := by norm_num [nsPressure_def, u, γ]
    dsimp only [c]; rw [hP, show u 0 = 1 by rfl]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [γ])
  have hvx : vx = -10 := by norm_num [vx, u]
  have hvy : vy = 0 := by norm_num [vy, u]
  have hlit : 2 * max (vx + c) (vy + c) < a := by
    rw [hvx, hvy]; have hm : max (-10 + c) (0 + c) < 2 := max_lt (by linarith) (by linarith)
    linarith [show a = 5 by rfl]
  have hspec : vx - c ∈ spectrum ℝ (fluxJacobian (nsFlux γ 0) u) := by
    exact (spectrum_fluxJacobian_nsFlux_zero hγ hu (vx - c)).1.mpr (Or.inr (Or.inl rfl))
  have hbig : max (vx + c) (vy + c) < |vx - c| := by
    rw [hvx, hvy]; have hneg : -10 - c ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    have hm : max (-10 + c) (0 + c) < 2 := max_lt (by linarith) (by linarith)
    linarith
  refine ⟨hγ, hu, by norm_num [a], hlit, ⟨vx - c, hspec, hbig⟩, fun hPos ↦ ?_⟩
  let k := (vx ^ 2 + vy ^ 2) / 2
  let H := γ * nsInternalEnergy u + k
  let v₂ : Fin 4 → ℝ := ![1, vx - c, vy, H - vx * c]
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by simpa [v₂] using congrFun h0 0
  have hv₂_eig : fluxJacobian (nsFlux γ 0) u *ᵥ v₂ = (vx - c) • v₂ :=
    (eigenvectors_fluxJacobian_nsFlux_zero hγ hu).2.2.1
  have hA₀_pos : 0 < v₂ ⬝ᵥ (nsHessian γ u *ᵥ v₂) := by
    simpa using (posDef_nsHessian hγ hu).dotProduct_mulVec_pos hv₂_ne
  have hM1 := maxwellianBlock_d2q4 (a := a) (differentiableAt_nsFlux 0 hu)
    (differentiableAt_nsFlux 1 hu) 1
  have hq : 0 < v₂ ⬝ᵥ ((nsHessian γ u *
      ((1 / 4 : ℝ) • 1 + (1 / (2 * a)) • fluxJacobian (nsFlux γ 0) u)) *ᵥ v₂) := by
    simpa [hM1, Matrix.cons_val_one] using hPos.dotProduct_mulVec_pos hv₂_ne
  have hact : (nsHessian γ u *
      ((1 / 4 : ℝ) • 1 + (1 / (2 * a)) • fluxJacobian (nsFlux γ 0) u)) *ᵥ v₂ =
      (1 / 4 + (vx - c) / (2 * a)) • (nsHessian γ u *ᵥ v₂) := by
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hv₂_eig, smul_smul, ← add_smul, Matrix.mulVec_smul]
    congr 2; ring
  rw [hact, dotProduct_smul, smul_eq_mul] at hq
  have hfac : 1 / 4 + (vx - c) / (2 * a) < 0 := by
    rw [hvx, show a = 5 by rfl]; linarith
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hfac.le hA₀_pos.le) hq

end ErratumSubcharacteristic

end Papers.arxiv_2312_16323

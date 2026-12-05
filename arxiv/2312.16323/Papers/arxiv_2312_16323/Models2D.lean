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

public import Papers.arxiv_2312_16323.Systems2D
public import Papers.arxiv_2312_16323.ChapmanEnskog

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 2D Kinetic Models: D2Q4 Four-Wave Model and Moments Matrix

Formalizes the concrete two-dimensional four-wave (`D2Q4`) kinetic model for 2D scalar
advection-diffusion and its moments matrix of Wissocq and Abgrall (`arXiv:2312.16323`),
together with shared Kronecker-block moment/pseudo-inverse infrastructure used in `EulerD2Q4`
and `Models2DJinXin`.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Example 3 (, ,
    `main.tex:237-280`): `d2q4Vel`, `d2q4Maxwellian`, `isValidMaxwellian_d2q4`,
    `d2q4_isValidMaxwellian_iff`, `d2q4Maxwellian_closure_equiv`, `d2q4Maxwellian_unique`,
    `deriv_d2q4Maxwellian_ade_pos`, `posDef_adeHessian_mul_maxwellianBlock_d2q4`,
    `linearIndependent_d2q4_reducedRows`, `isUnit_jVel_sub_jFlux_d2q4_ade`.
  - Example 5 (, `main.tex:455-513`) & Remark 1
    (`main.tex:515-517`): `d2q4HStar`, `d2q4MomentsMatrixStar`, `momentsDet_d2q4Star`,
    `d2q4Maxwellian_eq_inv_mulVec`, `d2q4H`, `d2q4MomentsMatrix`, `d2q4H_eq_vel_sq_sub`,
    `d2q4H_mulVec_maxwellian`, `momentsDet_d2q4`, `isInvertibleMomentsMatrix_d2q4`.

## Formalization Notes

- Example 3 (`main.tex:279`) omits absolute values around `f'_1, f'_2` in the subcharacteristic
  bound; the sharp `|·|` bound is used here (the literal bound is refuted in `Errata.lean`).
- Example 5 (`main.tex:507`) prints `[-a, -a, 0, 0]` instead of `[-a, a, 0, 0]` in row 2 of
  `Q`; this module uses the repaired `d2q4MomentsMatrix` (the printed matrix is refuted in
  `Errata.lean`).
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2312_16323

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-! ### 1. Shared 2D Moment and Kronecker Block Infrastructure -/

section MomentKroneckerHelpers

/-- Canonical equivalence flattening `ReducedMomentRow 2 p` to `Fin 3 × Fin p`. -/
def redRowEquiv (p : ℕ) : ReducedMomentRow 2 p ≃ Fin 3 × Fin p where
  toFun
    | Sum.inl r => (0, r)
    | Sum.inr (i, r) => (if i = 0 then 1 else 2, r)
  invFun
    | (0, r) => Sum.inl r
    | (1, r) => Sum.inr (0, r)
    | (_, r) => Sum.inr (1, r)
  left_inv x := by
    rcases x with r | ⟨i, r⟩
    · rfl
    · rcases fin2_cases i with rfl | rfl <;> rfl
  right_inv x := by
    rcases x with ⟨i, r⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> rfl

lemma redRowEquiv_apply_inl (p : ℕ) (r : Fin p) :
    redRowEquiv p (Sum.inl r) = (0, r) := by rfl

lemma redRowEquiv_apply_inr (p : ℕ) (i : Fin 2) (r : Fin p) :
    redRowEquiv p (Sum.inr (i, r)) = (if i = 0 then 1 else 2, r) := by rfl

lemma redRowEquiv_symm_zero (p : ℕ) (r : Fin p) :
    (redRowEquiv p).symm (0, r) = Sum.inl r := by rfl

lemma redRowEquiv_symm_one (p : ℕ) (r : Fin p) :
    (redRowEquiv p).symm (1, r) = Sum.inr (0, r) := by rfl

lemma redRowEquiv_symm_two (p : ℕ) (r : Fin p) :
    (redRowEquiv p).symm (2, r) = Sum.inr (1, r) := by rfl

lemma kineticProjector_mul_kineticVelMatrix_apply {k p : ℕ} (v : Fin k → ℝ)
    (r : Fin p) (w : Fin k) (c : Fin p) :
    (kineticProjector k p * kineticVelMatrix p v) r (w, c) = if r = c then v w else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single c]
    · simp only [kineticProjector_apply, kineticVelMatrix_apply]; split_ifs <;> simp_all
    · intro _ _ hs; simp [kineticVelMatrix_apply, hs]
    · simp
  · intro _ _ hw; simp [kineticVelMatrix_apply, hw]
  · simp

lemma jVelMatrix_entry_eq_sum {d k p : ℕ} (vel : Fin d → Fin k → ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (u : Fin p → ℝ) (i j : Fin d) (r c : Fin p) :
    jVelMatrix vel M u (i, r) (j, c) =
      ∑ l : Fin k, (vel i l * vel j l) * maxwellianBlock M u l r c := by
  rw [jVelMatrix_apply, Matrix.mul_apply, Matrix.mul_assoc, kineticVelMatrix_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp [kineticProjector_mul_kineticVelMatrix_apply, maxwellianBlock_apply]
  · intro _ _ ht; simp [kineticProjector_mul_kineticVelMatrix_apply, ht.symm]
  · simp

private lemma hasFDerivAt_comb {p : ℕ} (a b c : ℝ)
    {f0 f1 : (Fin p → ℝ) → ℝ} {f0' f1' : (Fin p → ℝ) →L[ℝ] ℝ} {u : Fin p → ℝ} (r : Fin p)
    (hf0 : HasFDerivAt f0 f0' u) (hf1 : HasFDerivAt f1 f1' u)
    {g : (Fin p → ℝ) → ℝ} (hg : ∀ x, g x = a * x r + b * f0 x + c * f1 x) :
    HasFDerivAt g
      (a • ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r +
        b • f0' + c • f1') u := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r
  refine (((pr.hasFDerivAt.const_mul a).add (hf0.const_mul b)).add
    (hf1.const_mul c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [pr, hg x]) |>.congr_fderiv ?_
  ext v; simp [pr]

lemma momentsMatrixSq_kronecker {h k p : ℕ} (hk : 1 + 2 + h = k)
    (vel : Fin 2 → Fin k → ℝ) (HZ : Matrix (Fin h) (Fin k) ℝ)
    (Q0 : Matrix (Fin k) (Fin k) ℝ)
    (h0 : ∀ w, Q0 ⟨0, by omega⟩ w = 1)
    (h1 : ∀ (i : Fin 2) w, Q0 ⟨1 + i.val, by omega⟩ w = vel i w)
    (h2 : ∀ (l : Fin h) w, Q0 ⟨1 + 2 + l.val, by omega⟩ w = HZ l w) :
    momentsMatrixSq hk (momentsMatrix vel (HZ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))) =
      Q0 ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext ⟨i, r⟩ ⟨w, c⟩
  rw [momentsMatrixSq_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, Matrix.kronecker_apply, Matrix.one_apply]
  obtain ⟨row, hrow⟩ := (momentRowEquiv hk).surjective (i, r)
  rw [(momentRowEquiv hk).symm_apply_eq.mpr hrow.symm]
  rcases row with (r' | ⟨j, r'⟩) | ⟨l, r'⟩
  · rw [momentRowEquiv_apply_inl_inl hk r', Prod.mk.injEq] at hrow; obtain ⟨rfl, rfl⟩ := hrow
    simp [momentsMatrix_def, reducedMomentsMatrix_def, kineticProjector_apply, h0]
  · rw [momentRowEquiv_apply_inl_inr hk j r', Prod.mk.injEq] at hrow; obtain ⟨rfl, rfl⟩ := hrow
    simp [momentsMatrix_def, reducedMomentsMatrix_def, firstOrderBlock_apply,
      kineticProjector_mul_kineticVelMatrix_apply, h1]
  · rw [momentRowEquiv_apply_inr hk l r', Prod.mk.injEq] at hrow; obtain ⟨rfl, rfl⟩ := hrow
    simp [momentsMatrix_def, Matrix.one_apply, h2]

lemma reducedMomentsPinv_eq_kronecker {h k p : ℕ} (hk : 1 + 2 + h = k)
    (vel : Fin 2 → Fin k → ℝ) (HZ : Matrix (Fin h) (Fin k) ℝ)
    (PinvCore : Matrix (Fin k) (Fin 3) ℝ)
    (hQ : IsInvertibleMomentsMatrix hk
      (momentsMatrix vel (HZ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))))
    (h00 : ∑ w : Fin k, PinvCore w 0 = 1)
    (h0j : ∀ j : Fin 2, ∑ w : Fin k, PinvCore w (if j = 0 then 1 else 2) = 0)
    (h10 : ∀ i : Fin 2, ∑ w : Fin k, vel i w * PinvCore w 0 = 0)
    (h1j : ∀ i j : Fin 2, ∑ w : Fin k, vel i w * PinvCore w (if j = 0 then 1 else 2) =
      if i = j then 1 else 0)
    (h20 : ∀ l : Fin h, ∑ w : Fin k, HZ l w * PinvCore w 0 = 0)
    (h2j : ∀ (l : Fin h) (j : Fin 2),
      ∑ w : Fin k, HZ l w * PinvCore w (if j = 0 then 1 else 2) = 0) :
    reducedMomentsPinv hk (momentsMatrix vel (HZ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))) =
      (PinvCore ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex
        (Equiv.refl _) (redRowEquiv p).symm := by
  let H := HZ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ); let Q := momentsMatrix vel H
  let Pinv := (PinvCore ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex
    (Equiv.refl _) (redRowEquiv p).symm
  have hPinv_inl : ∀ w x c, Pinv (w, x) (Sum.inl c) =
      if x = c then PinvCore w 0 else 0 := fun w x c ↦ by
    simp [Pinv, redRowEquiv_apply_inl, Matrix.one_apply]
  have hPinv_inr : ∀ w x (j : Fin 2) c, Pinv (w, x) (Sum.inr (j, c)) =
      if x = c then PinvCore w (if j = 0 then 1 else 2) else 0 := fun w x j c ↦ by
    rcases fin2_cases j with rfl | rfl <;> simp [Pinv, redRowEquiv_apply_inr, Matrix.one_apply]
  have hsum_c : ∀ (f : Fin k → ℝ) (idx : Fin 3) (r c : Fin p),
      (∑ w : Fin k, ∑ x : Fin p, (if r = x then f w else 0) *
        (if x = c then PinvCore w idx else 0)) =
      if r = c then ∑ w : Fin k, f w * PinvCore w idx else 0 := fun f idx r c ↦ by
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single r] <;> simp +contextual [eq_comm]
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : r = x
      · subst h1; simp [hrc]
      · simp [h1]
  have hQ_inl_inl : ∀ r w x, Q (Sum.inl (Sum.inl r)) (w, x) = if r = x then 1 else 0 :=
    fun r w x ↦ by simp [Q, momentsMatrix_def, reducedMomentsMatrix_def, kineticProjector_apply]
  have hQ_inl_inr : ∀ i r w x,
      Q (Sum.inl (Sum.inr (i, r))) (w, x) = if r = x then vel i w else 0 := fun i r w x ↦ by
    simp [Q, momentsMatrix_def, reducedMomentsMatrix_def, firstOrderBlock_apply,
      kineticProjector_mul_kineticVelMatrix_apply]
  have hQ_inr : ∀ l r w x, Q (Sum.inr (l, r)) (w, x) = if r = x then HZ l w else 0 :=
    fun l r w x ↦ by simp [Q, H, momentsMatrix_def, Matrix.one_apply]
  have hmul : Q * Pinv = reducedMomentInclusion 2 h p := by
    ext row col; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change (∑ w : Fin k, ∑ x : Fin p, Q row (w, x) * Pinv (w, x) col) =
      reducedMomentInclusion 2 h p row col
    rcases col with c | ⟨j, c⟩ <;> rcases row with (r | ⟨i, r⟩) | ⟨l, r⟩
    · simp_rw [hQ_inl_inl, hPinv_inl]
      have h1sum := hsum_c (fun _ ↦ 1) 0 r c
      simp only [one_mul] at h1sum; rw [h1sum, h00]
      by_cases hrc : r = c <;> simp [hrc, Ne.symm]
    · simp_rw [hQ_inl_inr, hPinv_inl]; rw [hsum_c _ 0 r c, h10 i]; simp
    · simp_rw [hQ_inr, hPinv_inl]; rw [hsum_c _ 0 r c, h20 l]; simp
    · simp_rw [hQ_inl_inl, hPinv_inr]
      have h1sum := hsum_c (fun _ ↦ 1) (if j = 0 then 1 else 2) r c
      simp only [one_mul] at h1sum; rw [h1sum, h0j j]; simp
    · simp_rw [hQ_inl_inr, hPinv_inr]; rw [hsum_c _ _ r c, h1j i j]
      by_cases hij : i = j <;> by_cases hrc : r = c <;> simp [hij, hrc, Ne.symm]
    · simp_rw [hQ_inr, hPinv_inr]; rw [hsum_c _ _ r c, h2j l j]; simp
  rw [reducedMomentsPinv_def, ← hmul, ← Matrix.mul_assoc, inv_mul_momentsMatrix hk hQ,
    Matrix.one_mul]

lemma jinXinAdvMatrix_kronecker {k p : ℕ}
    (vel : Fin 2 → Fin k → ℝ) (PinvCore : Matrix (Fin k) (Fin 3) ℝ)
    (i : Fin 2) (ACore : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : ∀ i₂ : Fin 3, ∑ w : Fin k, vel i w * PinvCore w i₂ = ACore 0 i₂)
    (h1 : ∀ i₂ : Fin 3, ∑ w : Fin k, vel 0 w * (vel i w * PinvCore w i₂) = ACore 1 i₂)
    (h2 : ∀ i₂ : Fin 3, ∑ w : Fin k, vel 1 w * (vel i w * PinvCore w i₂) = ACore 2 i₂) :
    (jinXinAdvMatrix p vel
      ((PinvCore ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex
        (Equiv.refl _) (redRowEquiv p).symm) i).reindex
        (redRowEquiv p) (redRowEquiv p) =
      ACore ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let Pinv := (PinvCore ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex
    (Equiv.refl _) (redRowEquiv p).symm
  ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, jinXinAdvMatrix_def, Matrix.mul_assoc,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  change (∑ w : Fin k, ∑ c : Fin p,
      reducedMomentsMatrix p vel ((redRowEquiv p).symm (i₁, r₁)) (w, c) *
        (kineticVelMatrix p (vel i) * Pinv) (w, c) ((redRowEquiv p).symm (i₂, r₂))) =
    ACore i₁ i₂ * (if r₁ = r₂ then 1 else 0)
  have hQbar : ∀ w c, reducedMomentsMatrix p vel ((redRowEquiv p).symm (i₁, r₁)) (w, c) =
      if r₁ = c then ![1, vel 0 w, vel 1 w] i₁ else 0 := fun w c ↦ by
    rcases fin3_cases i₁ with rfl | rfl | rfl
    · simp [redRowEquiv_symm_zero, reducedMomentsMatrix_def, kineticProjector_apply]
    · simp [redRowEquiv_symm_one, reducedMomentsMatrix_def, firstOrderBlock_apply,
        kineticProjector_mul_kineticVelMatrix_apply]
    · simp [redRowEquiv_symm_two, reducedMomentsMatrix_def, firstOrderBlock_apply,
        kineticProjector_mul_kineticVelMatrix_apply]
  have hR : ∀ w c, (kineticVelMatrix p (vel i) * Pinv) (w, c) ((redRowEquiv p).symm (i₂, r₂)) =
      if c = r₂ then vel i w * PinvCore w i₂ else 0 := fun w c ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single c]
      · simp [Pinv, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
          kineticVelMatrix_apply]
      · intro x _ hxc; simp [kineticVelMatrix_apply, hxc.symm]
      · simp
    · intro x _ hxw; simp [kineticVelMatrix_apply, hxw.symm]
    · simp
  simp_rw [hQbar, hR]
  by_cases hrr : r₁ = r₂
  · subst hrr; simp only [↓reduceIte, mul_one]
    have hsum : ∀ w, (∑ x : Fin p,
        (if r₁ = x then ![1, vel 0 w, vel 1 w] i₁ else 0) *
          (if x = r₁ then vel i w * PinvCore w i₂ else 0)) =
        ![1, vel 0 w, vel 1 w] i₁ * (vel i w * PinvCore w i₂) := fun w ↦ by
      rw [Finset.sum_eq_single r₁] <;> simp +contextual [eq_comm]
    simp_rw [hsum]
    rcases fin3_cases i₁ with rfl | rfl | rfl
    · simpa using h0 i₂
    · simpa using h1 i₂
    · simpa using h2 i₂
  · simp only [hrr, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1' : r₁ = x
    · subst h1'; simp [hrr]
    · simp [h1']

end MomentKroneckerHelpers

/-! ### 2. Example 3: D2Q4 Four-Wave Model and 2D Scalar Advection -/

section D2Q4Model

/-- Four-wave `D2Q4` kinetic velocities in two dimensions with speed parameter `a`:
direction `0` has `[-a, a, 0, 0]` and direction `1` has `[0, 0, -a, a]`. -/
def d2q4Vel (a : ℝ) (i : Fin 2) : Fin 4 → ℝ := ![![-a, a, 0, 0], ![0, 0, -a, a]] i

lemma d2q4Vel_def (a : ℝ) (i : Fin 2) :
    d2q4Vel a i = ![![-a, a, 0, 0], ![0, 0, -a, a]] i := by rfl

@[simp, grind =]
lemma d2q4Vel_apply (a : ℝ) (i : Fin 2) (w : Fin 4) :
    d2q4Vel a i w = ![![-a, a, 0, 0], ![0, 0, -a, a]] i w := by rfl

lemma d2q4Vel_zero (a : ℝ) : d2q4Vel a 0 = ![-a, a, 0, 0] := by rfl
lemma d2q4Vel_one (a : ℝ) : d2q4Vel a 1 = ![0, 0, -a, a] := by rfl

/-- Isotropic four-wave `D2Q4` Maxwellian state associated with flux vector `flux` and kinetic
speed `a`. -/
noncomputable def d2q4Maxwellian {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) : Fin 4 × Fin p → ℝ
  | ⟨l, r⟩ => ![(u r / 2 - flux 0 u r / a) / 2, (u r / 2 + flux 0 u r / a) / 2,
      (u r / 2 - flux 1 u r / a) / 2, (u r / 2 + flux 1 u r / a) / 2] l

lemma d2q4Maxwellian_def {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    d2q4Maxwellian a flux u = fun ⟨l, r⟩ ↦
      ![(u r / 2 - flux 0 u r / a) / 2, (u r / 2 + flux 0 u r / a) / 2,
        (u r / 2 - flux 1 u r / a) / 2, (u r / 2 + flux 1 u r / a) / 2] l := by rfl

@[simp, grind =]
lemma d2q4Maxwellian_apply {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) (l : Fin 4) (r : Fin p) :
    d2q4Maxwellian a flux u (l, r) =
      ![(u r / 2 - flux 0 u r / a) / 2, (u r / 2 + flux 0 u r / a) / 2,
        (u r / 2 - flux 1 u r / a) / 2, (u r / 2 + flux 1 u r / a) / 2] l := by rfl

/-- Explicit componentwise characterization of valid `D2Q4` Maxwellian states. -/
theorem d2q4_isValidMaxwellian_iff {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (M : (Fin p → ℝ) → (Fin 4 × Fin p → ℝ)) :
    IsValidMaxwellian (d2q4Vel a) flux M ↔
      ∀ u r, (M u (0, r) + M u (1, r) + M u (2, r) + M u (3, r) = u r) ∧
        a * (-M u (0, r) + M u (1, r)) = flux 0 u r ∧
        a * (-M u (2, r) + M u (3, r)) = flux 1 u r := by
  rw [isValidMaxwellian_iff]; constructor
  · intro ⟨h0, h1⟩ u r
    have ha := congrFun (h0 u) r
    have hb0 := congrFun (h1 u 0) r; have hb1 := congrFun (h1 u 1) r
    rw [kineticProjector_mulVec, Fin.sum_univ_four] at ha hb0 hb1
    simp only [kineticVelMatrix_mulVec, d2q4Vel_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add] at hb0 hb1
    exact ⟨ha, by linarith, by linarith⟩
  · intro h; refine ⟨fun u ↦ funext fun r ↦ ?_, fun u i ↦ funext fun r ↦ ?_⟩
    · rw [kineticProjector_mulVec, Fin.sum_univ_four]; exact (h u r).1
    · rw [kineticProjector_mulVec, Fin.sum_univ_four]; simp only [kineticVelMatrix_mulVec]
      fin_cases i <;> simp <;> linarith [(h u r).2.1, (h u r).2.2]

/-- For `a ≠ 0`, `d2q4Maxwellian a flux` satisfies the Maxwellian consistency conditions with
respect to `d2q4Vel a` and `flux`. -/
theorem isValidMaxwellian_d2q4 {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) :
    IsValidMaxwellian (d2q4Vel a) flux (d2q4Maxwellian a flux) := by
  rw [d2q4_isValidMaxwellian_iff]; intro u r
  refine ⟨by simp; ring, ?_, ?_⟩ <;> · simp; field_simp; ring

/-- Under the zero-moment condition `ℙ M(u) = u`, the isotropic closure `M₀ + M₁ = u / 2` is
equivalent to `M₂ + M₃ = u / 2`. -/
theorem d2q4Maxwellian_closure_equiv {p : ℕ} {a : ℝ}
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin 4 × Fin p → ℝ)} (hM : IsValidMaxwellian (d2q4Vel a) flux M)
    (u : Fin p → ℝ) (r : Fin p) :
    (M u (0, r) + M u (1, r) = u r / 2) ↔ (M u (2, r) + M u (3, r) = u r / 2) := by
  have h0 := ((d2q4_isValidMaxwellian_iff a flux M).mp hM u r).1
  constructor <;> intro h <;> linarith

/-- When `a ≠ 0`, `d2q4Maxwellian a flux` is the unique valid Maxwellian satisfying the isotropic
closure `M₀ + M₁ = u / 2`. -/
theorem d2q4Maxwellian_unique {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin 4 × Fin p → ℝ)} (hM : IsValidMaxwellian (d2q4Vel a) flux M)
    (hIso : ∀ u r, M u (0, r) + M u (1, r) = u r / 2) :
    M = d2q4Maxwellian a flux := by
  ext u ⟨l, r⟩
  have hm := (d2q4_isValidMaxwellian_iff a flux M).mp hM u r
  have h01 := hIso u r; have h23 := (d2q4Maxwellian_closure_equiv hM u r).mp h01
  have hd01 : M u (1, r) - M u (0, r) = flux 0 u r / a := by rw [eq_div_iff ha]; linarith [hm.2.1]
  have hd23 : M u (3, r) - M u (2, r) = flux 1 u r / a := by rw [eq_div_iff ha]; linarith [hm.2.2]
  fin_cases l <;> · simp; linarith

private noncomputable def coordProj1 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0

private lemma hasFDerivAt_d2q4Maxwellian_general {p : ℕ} (a : ℝ)
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    HasFDerivAt (d2q4Maxwellian a flux)
      (ContinuousLinearMap.pi fun ⟨l, r⟩ ↦
        let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r
        let df0 := pr.comp (fderiv ℝ (flux 0) u); let df1 := pr.comp (fderiv ℝ (flux 1) u)
        ![(1 / 4 : ℝ) • pr + (-(1 / (2 * a))) • df0 + (0 : ℝ) • df1,
          (1 / 4 : ℝ) • pr + (1 / (2 * a)) • df0 + (0 : ℝ) • df1,
          (1 / 4 : ℝ) • pr + (0 : ℝ) • df0 + (-(1 / (2 * a))) • df1,
          (1 / 4 : ℝ) • pr + (0 : ℝ) • df0 + (1 / (2 * a)) • df1] l) u := by
  rw [hasFDerivAt_pi]; intro ⟨l, r⟩
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) r
  have hdf0 := pr.hasFDerivAt.comp u hf0.hasFDerivAt
  have hdf1 := pr.hasFDerivAt.comp u hf1.hasFDerivAt
  fin_cases l <;> refine hasFDerivAt_comb _ _ _ r hdf0 hdf1 fun x ↦ ?_ <;> · simp [pr]; ring

/-- Differentiability of `d2q4Maxwellian a flux` whenever `flux 0` and `flux 1` are
differentiable at `u`. -/
theorem differentiableAt_d2q4Maxwellian {p : ℕ} {a : ℝ}
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) :
    DifferentiableAt ℝ (d2q4Maxwellian a flux) u :=
  (hasFDerivAt_d2q4Maxwellian_general a hf0 hf1).differentiableAt

/-- Explicit wave Jacobian blocks `M'_l(u)` for the `D2Q4` Maxwellian. -/
theorem maxwellianBlock_d2q4 {p : ℕ} {a : ℝ}
    {flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ}
    (hf0 : DifferentiableAt ℝ (flux 0) u) (hf1 : DifferentiableAt ℝ (flux 1) u) (l : Fin 4) :
    maxwellianBlock (d2q4Maxwellian a flux) u l =
      ![(1 / 4 : ℝ) • 1 - (1 / (2 * a)) • fluxJacobian (flux 0) u,
        (1 / 4 : ℝ) • 1 + (1 / (2 * a)) • fluxJacobian (flux 0) u,
        (1 / 4 : ℝ) • 1 - (1 / (2 * a)) • fluxJacobian (flux 1) u,
        (1 / 4 : ℝ) • 1 + (1 / (2 * a)) • fluxJacobian (flux 1) u] l := by
  have hfd := (hasFDerivAt_d2q4Maxwellian_general a hf0 hf1).fderiv
  ext r c; rw [maxwellianBlock_apply, maxwellianJacobian_apply, hfd, ContinuousLinearMap.pi_apply]
  fin_cases l <;> simp [Matrix.one_apply, fluxJacobian_apply, Pi.single_apply, eq_comm] <;> ring

private lemma quarter_sub_add_pos {c a : ℝ} (ha : 0 < a) (hc : 2 * |c| < a) :
    0 < 1 / 4 - c / (2 * a) ∧ 0 < 1 / 4 + c / (2 * a) := by
  have h1 : |c| / (2 * a) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2 : c / (2 * a) ≤ |c| / (2 * a) :=
    div_le_div_of_nonneg_right (le_abs_self c) (by positivity)
  have h3 : -(c / (2 * a)) ≤ |c| / (2 * a) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs c) (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma differentiableAt_adeFlux (c₁ c₂ α : ℝ) (i : Fin 2) (u : Fin 1 → ℝ) :
    DifferentiableAt ℝ ((adeSystem c₁ c₂ α).flux i) u := by
  have h0 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0) coordProj1 u := coordProj1.hasFDerivAt
  rw [differentiableAt_pi]; intro r; fin_cases r; fin_cases i
  · simpa [adeSystem_flux_zero] using (h0.const_mul c₁).differentiableAt
  · simpa [adeSystem_flux_one] using (h0.const_mul c₂).differentiableAt

private lemma fluxJacobian_ade_eq (c₁ c₂ α : ℝ) (i : Fin 2) (u : Fin 1 → ℝ) :
    fluxJacobian ((adeSystem c₁ c₂ α).flux i) u = (if i = 0 then c₁ else c₂) • 1 := by
  let k := if i = 0 then c₁ else c₂
  have h0 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0) coordProj1 u := coordProj1.hasFDerivAt
  have hf : HasFDerivAt ((adeSystem c₁ c₂ α).flux i)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ k • coordProj1) u := by
    rw [hasFDerivAt_pi]; intro r; fin_cases r; fin_cases i
    · simpa [adeSystem_flux_zero, k] using h0.const_mul c₁
    · simpa [adeSystem_flux_one, k] using h0.const_mul c₂
  ext r c; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c
  rw [fluxJacobian_apply, hf.fderiv]
  rcases fin2_cases i with rfl | rfl <;> simp [coordProj1, k]

/-- For the 2D scalar advection system, the repaired subcharacteristic condition
`2 * max |c₁| |c₂| < a` implies strictly positive Maxwellian derivatives for all four waves. -/
theorem deriv_d2q4Maxwellian_ade_pos {c₁ c₂ α a : ℝ} (ha : 2 * max |c₁| |c₂| < a)
    (l : Fin 4) (s : ℝ) :
    0 < deriv (fun t : ℝ ↦
      d2q4Maxwellian a (adeSystem c₁ c₂ α).flux (fun _ ↦ t) (l, 0)) s := by
  have ha_pos : 0 < a := lt_of_le_of_lt (by positivity) ha
  have h1 := quarter_sub_add_pos ha_pos (lt_of_le_of_lt (by gcongr; exact le_max_left _ _) ha)
  have h2 := quarter_sub_add_pos ha_pos (lt_of_le_of_lt (by gcongr; exact le_max_right _ _) ha)
  have hderiv : ∀ d : ℝ, (∀ t : ℝ, d2q4Maxwellian a (adeSystem c₁ c₂ α).flux (fun _ ↦ t)
      (l, 0) = d * t) → 0 < d →
      0 < deriv (fun t : ℝ ↦
        d2q4Maxwellian a (adeSystem c₁ c₂ α).flux (fun _ ↦ t) (l, 0)) s := fun d hd hpos ↦ by
    have hD := ((d • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := s)).hasDerivAt
    rw [show (fun t : ℝ ↦ d2q4Maxwellian a (adeSystem c₁ c₂ α).flux (fun _ ↦ t) (l, 0)) =
        ⇑(d • ContinuousLinearMap.id ℝ ℝ) from funext fun t ↦ by simpa using hd t, hD.deriv]
    simpa using hpos
  fin_cases l
  · exact hderiv (1 / 4 - c₁ / (2 * a)) (fun t ↦ by simp [adeSystem_flux_zero]; ring) h1.1
  · exact hderiv (1 / 4 + c₁ / (2 * a)) (fun t ↦ by simp [adeSystem_flux_zero]; ring) h1.2
  · exact hderiv (1 / 4 - c₂ / (2 * a)) (fun t ↦ by simp [adeSystem_flux_one]; ring) h2.1
  · exact hderiv (1 / 4 + c₂ / (2 * a)) (fun t ↦ by simp [adeSystem_flux_one]; ring) h2.2

/-- Under `2 * max |c₁| |c₂| < a`, every `D2Q4` Maxwellian block is entropy positive definite for
the 2D scalar advection system. -/
theorem posDef_adeHessian_mul_maxwellianBlock_d2q4 {c₁ c₂ α a : ℝ}
    (ha : 2 * max |c₁| |c₂| < a) (u : Fin 1 → ℝ) (l : Fin 4) :
    (adeHessian u *
      maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u l).PosDef := by
  have ha_pos : 0 < a := lt_of_le_of_lt (by positivity) ha
  have h1 := quarter_sub_add_pos ha_pos (lt_of_le_of_lt (by gcongr; exact le_max_left _ _) ha)
  have h2 := quarter_sub_add_pos ha_pos (lt_of_le_of_lt (by gcongr; exact le_max_right _ _) ha)
  have hM : maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u l =
      ![(1 / 4 - c₁ / (2 * a)) • 1, (1 / 4 + c₁ / (2 * a)) • 1,
        (1 / 4 - c₂ / (2 * a)) • 1, (1 / 4 + c₂ / (2 * a)) • 1] l := by
    rw [maxwellianBlock_d2q4 (differentiableAt_adeFlux c₁ c₂ α 0 u)
      (differentiableAt_adeFlux c₁ c₂ α 1 u),
      fluxJacobian_ade_eq c₁ c₂ α 0 u, fluxJacobian_ade_eq c₁ c₂ α 1 u]
    fin_cases l <;> ext r c <;> simp <;> ring
  have hpos_scalar : 0 < (adeHessian u *
      maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u l) 0 0 := by
    rw [adeHessian_def, hM, Matrix.one_mul]
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext r c; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c; rfl) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun r ↦ by obtain rfl := Fin.eq_zero r; exact h)
  have hq : star x ⬝ᵥ ((adeHessian u *
      maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u l) *ᵥ x) =
      (adeHessian u * maxwellianBlock (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u l) 0 0 *
        x 0 ^ 2 := by simp [dotProduct, Matrix.mulVec]; ring
  rw [hq]; exact mul_pos hpos_scalar (sq_pos_of_ne_zero hx0)

/-- Full row rank (linear independence of rows) of the reduced `D2Q4` moments matrix whenever
`a ≠ 0`. -/
theorem linearIndependent_d2q4_reducedRows {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    LinearIndependent ℝ (reducedMomentsMatrix p (d2q4Vel a)).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg row
  have hsum : ∀ w r,
      g (Sum.inl r) + d2q4Vel a 0 w * g (Sum.inr (0, r)) +
        d2q4Vel a 1 w * g (Sum.inr (1, r)) = 0 := fun w r ↦ by
    have hwc := congrFun hg (w, r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, reducedMomentsMatrix_def,
      Matrix.row, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, kineticProjector_apply,
      firstOrderBlock_apply, kineticProjector_mul_kineticVelMatrix_apply] at hwc
    have hA : (∑ c : Fin p, g (Sum.inl c) * if c = r then (1 : ℝ) else 0) = g (Sum.inl r) := by
      rw [Finset.sum_eq_single r] <;> simp +contextual
    have hB : ∀ i : Fin 2, (∑ c : Fin p, g (Sum.inr (i, c)) *
        if c = r then d2q4Vel a i w else 0) = d2q4Vel a i w * g (Sum.inr (i, r)) := fun i ↦ by
      rw [Finset.sum_eq_single r] <;> simp +contextual [mul_comm]
    rw [hA, hB 0, hB 1] at hwc; linarith only [hwc]
  rcases row with r | ⟨i, r⟩
  · have h2 := hsum 2 r; have h3 := hsum 3 r
    simp only [d2q4Vel_apply, Fin.isValue, Matrix.cons_val] at h2 h3; linarith only [h2, h3]
  · fin_cases i
    · have h0 := hsum 0 r; have h1 := hsum 1 r
      simp only [d2q4Vel_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact (mul_eq_zero.mp (by linarith only [h0, h1] :
        2 * a * g (Sum.inr (0, r)) = 0)).resolve_left (mul_ne_zero two_ne_zero ha)
    · have h2 := hsum 2 r; have h3 := hsum 3 r
      simp only [d2q4Vel_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val] at h2 h3
      exact (mul_eq_zero.mp (by linarith only [h2, h3] :
        2 * a * g (Sum.inr (1, r)) = 0)).resolve_left (mul_ne_zero two_ne_zero ha)

/-- Invertibility of `J_Λ - J_f` for the `D2Q4` 2D scalar advection model under
`2 * max |c₁| |c₂| < a`. -/
theorem isUnit_jVel_sub_jFlux_d2q4_ade {c₁ c₂ α a : ℝ} (ha : 2 * max |c₁| |c₂| < a)
    (u : Fin 1 → ℝ) :
    IsUnit (jVelMatrix (d2q4Vel a) (d2q4Maxwellian a (adeSystem c₁ c₂ α).flux) u -
      jFluxMatrix (adeSystem c₁ c₂ α).flux u) := by
  have ha_ne : a ≠ 0 := (lt_of_le_of_lt (by positivity) ha).ne'
  have hA₀ : (adeHessian u).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext r c; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c; rfl) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun r ↦ by obtain rfl := Fin.eq_zero r; exact h)
    have : star x ⬝ᵥ (adeHessian u *ᵥ x) = x 0 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, adeHessian_def]; ring
    rw [this]; exact sq_pos_of_ne_zero hx0
  have hFSym : ∀ i : Fin 2, (adeHessian u * fluxJacobian ((adeSystem c₁ c₂ α).flux i) u).IsSymm :=
    fun _ ↦ by ext r c; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c; rfl
  exact bouchut_isUnit hFSym (isValidMaxwellian_d2q4 ha_ne _)
    (differentiableAt_d2q4Maxwellian _ (differentiableAt_adeFlux c₁ c₂ α 0 u)
      (differentiableAt_adeFlux c₁ c₂ α 1 u))
    (fun i ↦ differentiableAt_adeFlux c₁ c₂ α i u) hA₀
    (posDef_adeHessian_mul_maxwellianBlock_d2q4 ha u) (linearIndependent_d2q4_reducedRows ha_ne 1)

end D2Q4Model

/-! ### 3. Example 5 & Remark 1: D2Q4 Moments Matrices -/

section MomentsD2Q4

/-- Auxiliary high-order moment block `[2, 2, 0, 0] ⊗ I_p` yielding `H_* M(u) = u`. -/
def d2q4HStar (p : ℕ) : Matrix (Fin 1 × Fin p) (Fin 4 × Fin p) ℝ :=
  Matrix.of ![![2, 2, 0, 0]] ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma d2q4HStar_def (p : ℕ) :
    d2q4HStar p = Matrix.of ![![2, 2, 0, 0]] ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

@[simp, grind =]
lemma d2q4HStar_apply (p : ℕ) (l : Fin 1) (r : Fin p) (w : Fin 4) (c : Fin p) :
    d2q4HStar p (l, r) (w, c) = if r = c then (![2, 2, 0, 0] : Fin 4 → ℝ) w else 0 := by
  fin_cases l; simp [d2q4HStar_def, Matrix.one_apply]

/-- Auxiliary `D2Q4` moments matrix `Q_* = momentsMatrix (d2q4Vel a) (d2q4HStar p)`. -/
def d2q4MomentsMatrixStar (a : ℝ) (p : ℕ) : Matrix (MomentRow 2 1 p) (Fin 4 × Fin p) ℝ :=
  momentsMatrix (d2q4Vel a) (d2q4HStar p)

lemma d2q4MomentsMatrixStar_def (a : ℝ) (p : ℕ) :
    d2q4MomentsMatrixStar a p = momentsMatrix (d2q4Vel a) (d2q4HStar p) := by rfl

@[simp, grind =]
lemma d2q4MomentsMatrixStar_apply (a : ℝ) (p : ℕ) (row : MomentRow 2 1 p)
    (col : Fin 4 × Fin p) :
    d2q4MomentsMatrixStar a p row col = momentsMatrix (d2q4Vel a) (d2q4HStar p) row col := by rfl

private lemma det_fin_four_d2q4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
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

private lemma momentsMatrixSq_d2q4Star_eq_kronecker (a : ℝ) (p : ℕ) :
    momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrixStar a p) =
      Matrix.of ![![1, 1, 1, 1], ![-a, a, 0, 0], ![0, 0, -a, a], ![2, 2, 0, 0]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q4MomentsMatrixStar_def, d2q4HStar_def]
  exact momentsMatrixSq_kronecker (by omega) (d2q4Vel a) (Matrix.of ![![2, 2, 0, 0]]) _
    (fun w ↦ by fin_cases w <;> simp)
    (fun i w ↦ by fin_cases i <;> fin_cases w <;> simp)
    (fun l w ↦ by fin_cases l; fin_cases w <;> simp)

/-- Determinant `det(Q_*) = (8 a²)ᵖ` of the auxiliary `D2Q4` moments matrix. -/
theorem momentsDet_d2q4Star (a : ℝ) (p : ℕ) :
    momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrixStar a p) = (8 * a ^ 2) ^ p := by
  rw [momentsDet_def, momentsMatrixSq_d2q4Star_eq_kronecker, Matrix.det_kronecker,
    Matrix.det_one, one_pow, mul_one, Fintype.card_fin]
  have hdet4 : (Matrix.of
      ![![(1 : ℝ), 1, 1, 1], ![-a, a, 0, 0], ![0, 0, -a, a], ![2, 2, 0, 0]]).det =
      8 * a ^ 2 := by
    rw [det_fin_four_d2q4]; simp only [Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]; ring
  rw [hdet4]

/-- One-component determinant `det(Q_*) = 8 a²` of the auxiliary `D2Q4` moments matrix. -/
theorem momentsDet_d2q4Star_one (a : ℝ) :
    momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrixStar a 1) = 8 * a ^ 2 := by
  simpa using momentsDet_d2q4Star a 1

/-- For `a ≠ 0`, `d2q4MomentsMatrixStar a p` is invertible. -/
theorem isInvertibleMomentsMatrix_d2q4Star {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrixStar a p) := by
  rw [isInvertibleMomentsMatrix_iff_det_ne_zero, momentsDet_d2q4Star]
  exact pow_ne_zero p (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))

/-- Closed-form inversion `M(u) = Q_*⁻¹ m_*^M` recovering `d2q4Maxwellian` from the auxiliary
`D2Q4` moments matrix. -/
theorem d2q4Maxwellian_eq_inv_mulVec {p : ℕ} {a : ℝ} (ha : a ≠ 0)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    d2q4Maxwellian a flux u =
      momentsInv (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrixStar a p) *ᵥ
        Sum.elim (Sum.elim u (fun ⟨i, r⟩ ↦ flux i u r)) (fun ⟨_, r⟩ ↦ u r) := by
  have hk : 1 + 2 + 1 = 4 := by omega
  have hQ := isInvertibleMomentsMatrix_d2q4Star ha p
  have hvalid := isValidMaxwellian_d2q4 ha flux
  have hm : d2q4MomentsMatrixStar a p *ᵥ d2q4Maxwellian a flux u =
      Sum.elim (Sum.elim u (fun ⟨i, r⟩ ↦ flux i u r)) (fun ⟨_, r⟩ ↦ u r) := by
    ext row; rcases row with (r | ⟨i, r⟩) | ⟨l, r⟩
    · have hu := congrFun ((isValidMaxwellian_iff.mp hvalid).1 u) r
      simpa [d2q4MomentsMatrixStar_def, momentsMatrix_def, reducedMomentsMatrix_def,
        Matrix.mulVec, dotProduct] using hu
    · have hi := congrFun ((isValidMaxwellian_iff.mp hvalid).2 u i) r
      have hm_i : (d2q4MomentsMatrixStar a p *ᵥ
            d2q4Maxwellian a flux u) (Sum.inl (Sum.inr (i, r))) =
          (firstOrderBlock p (d2q4Vel a) *ᵥ d2q4Maxwellian a flux u) (i, r) := by
        simp [momentsMatrix_def, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
      rw [hm_i, firstOrderBlock_mulVec]; simpa using hi
    · fin_cases l
      simp only [d2q4MomentsMatrixStar_def, momentsMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.fromRows_apply_inr, d2q4HStar_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero, Sum.elim_inr,
        d2q4Maxwellian_apply, fin4_2, fin4_3]
      ring
  rw [← hm, Matrix.mulVec_mulVec, inv_mul_momentsMatrix hk hQ, Matrix.one_mulVec]

/-- Canonical high-order moment block `[1, 1, -1, -1] ⊗ I_p` for `D2Q4`. -/
def d2q4H (p : ℕ) : Matrix (Fin 1 × Fin p) (Fin 4 × Fin p) ℝ :=
  Matrix.of ![![1, 1, -1, -1]] ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma d2q4H_def (p : ℕ) :
    d2q4H p = Matrix.of ![![1, 1, -1, -1]] ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

@[simp, grind =]
lemma d2q4H_apply (p : ℕ) (l : Fin 1) (r : Fin p) (w : Fin 4) (c : Fin p) :
    d2q4H p (l, r) (w, c) = if r = c then (![1, 1, -1, -1] : Fin 4 → ℝ) w else 0 := by
  fin_cases l; simp [d2q4H_def, Matrix.one_apply]

/-- Repaired `D2Q4` moments matrix `Q = momentsMatrix (d2q4Vel a) (d2q4H p)` with row 2
`[-a, a, 0, 0] ⊗ I_p`. -/
def d2q4MomentsMatrix (a : ℝ) (p : ℕ) : Matrix (MomentRow 2 1 p) (Fin 4 × Fin p) ℝ :=
  momentsMatrix (d2q4Vel a) (d2q4H p)

lemma d2q4MomentsMatrix_def (a : ℝ) (p : ℕ) :
    d2q4MomentsMatrix a p = momentsMatrix (d2q4Vel a) (d2q4H p) := by rfl

@[simp, grind =]
lemma d2q4MomentsMatrix_apply (a : ℝ) (p : ℕ) (row : MomentRow 2 1 p) (col : Fin 4 × Fin p) :
    d2q4MomentsMatrix a p row col = momentsMatrix (d2q4Vel a) (d2q4H p) row col := by rfl

/-- Kronecker-product form of the repaired `D2Q4` moments matrix. -/
theorem d2q4MomentsMatrix_eq_kronecker (a : ℝ) (p : ℕ) :
    momentsMatrixSq (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrix a p) =
      Matrix.of ![![1, 1, 1, 1], ![-a, a, 0, 0], ![0, 0, -a, a], ![1, 1, -1, -1]] ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [d2q4MomentsMatrix_def, d2q4H_def]
  exact momentsMatrixSq_kronecker (by omega) (d2q4Vel a) (Matrix.of ![![1, 1, -1, -1]]) _
    (fun w ↦ by fin_cases w <;> simp)
    (fun i w ↦ by fin_cases i <;> fin_cases w <;> simp)
    (fun l w ↦ by fin_cases l; fin_cases w <;> simp)

/-- `d2q4H p` agrees with the row-elimination matrix of `d2q4HStar p` with `μ₀ = 1` and
`μ = 0`. -/
theorem d2q4H_eq_highMomentZeroMatrix (a : ℝ) (p : ℕ) :
    d2q4H p = highMomentZeroMatrix (d2q4Vel a) (d2q4HStar p) (fun _ ↦ 1) (fun _ _ ↦ 0) := by
  ext ⟨l, r⟩ ⟨w, c⟩; fin_cases l; fin_cases w <;> by_cases hrc : r = c <;>
    simp [highMomentZeroMatrix_apply, kineticProjector_apply, hrc] <;> ring

/-- Polynomial representation `ℍ = (1 / a²) ℙ (Λ₁² - Λ₂²)` for `D2Q4` when `a ≠ 0`. -/
theorem d2q4H_eq_vel_sq_sub {a : ℝ} (ha : a ≠ 0) (p : ℕ) (l : Fin 1) (r : Fin p)
    (col : Fin 4 × Fin p) :
    d2q4H p (l, r) col =
      ((1 / a ^ 2) • ((kineticProjector 4 p *
        ((kineticVelMatrix p (d2q4Vel a 0)) ^ 2 -
          (kineticVelMatrix p (d2q4Vel a 1)) ^ 2)) : Matrix (Fin p) (Fin 4 × Fin p) ℝ)) r col := by
  rcases col with ⟨w, c⟩; fin_cases l
  have hsq : ∀ i : Fin 2, (kineticVelMatrix p (d2q4Vel a i)) ^ 2 =
      kineticVelMatrix p (fun x ↦ d2q4Vel a i x * d2q4Vel a i x) := fun i ↦ by
    rw [sq, kineticVelMatrix_mul]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_apply, hsq 0, hsq 1,
    kineticProjector_mul_kineticVelMatrix_apply, kineticProjector_mul_kineticVelMatrix_apply]
  rcases fin4_cases w with rfl | rfl | rfl | rfl <;> by_cases hrc : r = c
  · simp only [d2q4H_apply, d2q4Vel_zero, d2q4Vel_one, hrc, ↓reduceIte, fin4_0]
    field_simp; ring
  · simp only [d2q4H_apply, hrc, ↓reduceIte, mul_zero, sub_zero]
  · simp only [d2q4H_apply, d2q4Vel_zero, d2q4Vel_one, hrc, ↓reduceIte, fin4_1]
    field_simp; ring
  · simp only [d2q4H_apply, hrc, ↓reduceIte, mul_zero, sub_zero]
  · simp only [d2q4H_apply, d2q4Vel_zero, d2q4Vel_one, hrc, ↓reduceIte, fin4_2]
    field_simp; ring
  · simp only [d2q4H_apply, hrc, ↓reduceIte, mul_zero, sub_zero]
  · simp only [d2q4H_apply, d2q4Vel_zero, d2q4Vel_one, hrc, ↓reduceIte, fin4_3]
    field_simp; ring
  · simp only [d2q4H_apply, hrc, ↓reduceIte, mul_zero, sub_zero]

/-- The `D2Q4` high-order moments block annihilates `d2q4Maxwellian a flux u`. -/
theorem d2q4H_mulVec_maxwellian {p : ℕ} (a : ℝ)
    (flux : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    d2q4H p *ᵥ d2q4Maxwellian a flux u = 0 := by
  ext ⟨l, r⟩; fin_cases l
  simp only [Matrix.mulVec, dotProduct, d2q4H_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, d2q4Maxwellian_apply, Pi.zero_apply]
  ring

/-- Equality of determinants `det(Q) = det(Q_*)` for `D2Q4`. -/
theorem momentsDet_d2q4_eq_star (a : ℝ) (p : ℕ) :
    momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrix a p) =
      momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrixStar a p) := by
  rw [d2q4MomentsMatrix_def, d2q4H_eq_highMomentZeroMatrix a p,
    momentsDet_highMomentZero (by omega) (d2q4Vel a) (d2q4HStar p) (fun _ ↦ 1) (fun _ _ ↦ 0),
    d2q4MomentsMatrixStar_def]

/-- Exact determinant `det(Q) = (8 a²)ᵖ` of the repaired `D2Q4` moments matrix. -/
theorem momentsDet_d2q4 (a : ℝ) (p : ℕ) :
    momentsDet (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrix a p) = (8 * a ^ 2) ^ p :=
  (momentsDet_d2q4_eq_star a p).trans (momentsDet_d2q4Star a p)

/-- For `a ≠ 0`, the repaired `D2Q4` moments matrix is invertible. -/
theorem isInvertibleMomentsMatrix_d2q4 {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    IsInvertibleMomentsMatrix (by omega : 1 + 2 + 1 = 4) (d2q4MomentsMatrix a p) := by
  rw [isInvertibleMomentsMatrix_iff_det_ne_zero, momentsDet_d2q4]
  exact pow_ne_zero p (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))

end MomentsD2Q4

end Papers.arxiv_2312_16323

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

public import Papers.arxiv_2312_16323.IMEXAndDeC
public import Papers.arxiv_2312_16323.Models2DJinXin
public import Papers.arxiv_2312_16323.ChapmanEnskog

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalent Jin--Xin Schemes, Remarks 4--5, and Zero-Diffusion Reduction

Formalizes Sections 4.5.1, 4.5.2 (Eq. (63)), Remarks 4 and 5, and Section 5.1 Eq. (72) of
Wissocq and Abgrall (`arXiv:2312.16323`), under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Sec. 4.5.1 (`main.tex:1260-1282`): `jinXinLift`, `jinXinProj`, `firstOrderJinXinMacro`,
    `firstOrderJinXinFirstOrder`, `firstOrderJinXinStep`,
    `highMoment_mulVec_firstOrderIMEXStep_reg`, `firstOrderIMEXStep_reg_eq_jinXinStep`.
  - Sec. 4.5.2 (, `main.tex:1284-1322`): `decJinXinMacroUpdate`,
    `decJinXinFirstOrderRHS`, `decJinXinExplicitStep`, `isUnit_decReducedOperator_of_isUnit`,
    `isUnit_decExplicitOperator_of_isUnit_reduced`, `decBlockHighMoment_mulVec_decExplicitStep_reg`,
    `decExplicitStep_reg_eq_jinXin`, `decJinXin_iterated_equiv`,
    `lobattoIIICTwo_decJinXin_stageOut`, `lobattoIIICThree_decJinXin_stageOut`.
  - Remark 4 (, `main.tex:1324-1327`):
    `upwindVelDiff1D`, `rk4_upwind_not_in_range_reducedMomentsPinv`.
  - Remark 5 (`main.tex:1329-1331`): `rk5_d2q4_advMatrices_not_commute`,
    `rk5_d2q4_not_simultaneously_diagonalizable`, `rk5_d2q8_advMatrices_not_commute`,
    `rk5_d2q8_not_simultaneously_diagonalizable`.
  - Sec. 5.1 Eq. (72) (`main.tex:1546-1555`): `firstOrderJinXinStep_zero_diff`,
    `decJinXinExplicitStep_zero_diff`, `calibratedCtildeInv`, `calibratedCtildeInv_eq_diffusion`,
    `calibratedCtildeInv_adeSystem_zero`.

## Formalization Notes

- Sec. 5.1 (`main.tex:1546`) writes `\hat{C}_{(p)}^{-1} = 0_{dkp × dkp}` whereas `\hat{C}_{(p)}`
  has dimension `(sdp) × (sdp)` (`Errata.lean`).
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2312_16323

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma one_kronecker_mulVec_uncurry_jx {s : ℕ} {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) (V : Fin s → (n → ℝ)) :
    ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ B) *ᵥ Function.uncurry V =
      Function.uncurry (fun i ↦ B *ᵥ V i) := by
  rw [← stageBlockDiag_const, stageBlockDiag_mulVec_uncurry]

private lemma kronecker_one_mulVec_uncurry_jx {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin s) (Fin s) ℝ) (V : Fin s → (n → ℝ)) :
    (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ Function.uncurry V =
      Function.uncurry (fun i ↦ ∑ j : Fin s, A i j • V j) := by
  ext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Function.uncurry_apply_pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro c _ hc; simp [hc.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma isUnit_smul_mat {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A) : IsUnit (c • A) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨⟨c • A, c⁻¹ • A⁻¹, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv _ hdet, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
      Matrix.nonsing_inv_mul _ hdet, one_smul]

private lemma isUnit_kron_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} (hA : IsUnit A) :
    IsUnit (A ⊗ₖ (1 : Matrix n n ℝ)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨⟨A ⊗ₖ 1, A⁻¹ ⊗ₖ 1, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]

/-! ### 1. Lift/Projection Operators and Section 4.5.1 First-Order IMEX Equivalence -/

section JinXinIMEX

/-- Lift Jin--Xin variables `U : X → ReducedMomentRow d p → ℝ` to kinetic distributions via
`F = Q̄⁺ U` (`main.tex:1255`). -/
def jinXinLift {d k p : ℕ} {X : Type*}
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (U : X → ReducedMomentRow d p → ℝ) (x : X) : Fin k × Fin p → ℝ :=
  QbarPlus *ᵥ U x

lemma jinXinLift_def {d k p : ℕ} {X : Type*}
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (U : X → ReducedMomentRow d p → ℝ) (x : X) :
    jinXinLift QbarPlus U x = QbarPlus *ᵥ U x := by rfl

/-- Project kinetic distributions `F : X → Fin k × Fin p → ℝ` to Jin--Xin variables via
`U = Q̄ F` (`main.tex:1254`). -/
def jinXinProj {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (F : X → Fin k × Fin p → ℝ) (x : X) : ReducedMomentRow d p → ℝ :=
  reducedMomentsMatrix p vel *ᵥ F x

lemma jinXinProj_def {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (F : X → Fin k × Fin p → ℝ) (x : X) :
    jinXinProj vel F x = reducedMomentsMatrix p vel *ᵥ F x := by rfl

/-- First-order Jin--Xin IMEX macroscopic update (`main.tex:1264`):
`u_{n+1} = u_n - Δt ∑_i ℙ Λ_i δ_i (Q̄⁺ U_n)`. -/
def firstOrderJinXinMacro {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (dt : ℝ)
    (Un : X → ReducedMomentRow d p → ℝ) (x : X) : Fin p → ℝ :=
  (fun r ↦ Un x (Sum.inl r)) - dt • ∑ i : Fin d,
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i (jinXinLift QbarPlus Un) x)

@[simp, grind =]
lemma firstOrderJinXinMacro_apply {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (dt : ℝ)
    (Un : X → ReducedMomentRow d p → ℝ) (x : X) :
    firstOrderJinXinMacro vel delta QbarPlus dt Un x =
      (fun r ↦ Un x (Sum.inl r)) - dt • ∑ i : Fin d, kineticProjector k p *ᵥ
        (kineticVelMatrix p (vel i) *ᵥ delta i (jinXinLift QbarPlus Un) x) := by rfl

/-- First-order-moment convection RHS `v_n - Δt ∑_i [ℙ Λ₁; ...; ℙ Λ_d] Λ_i δ_i (Q̄⁺ U_n)`
(`main.tex:1269-1274`). -/
def firstOrderJinXinFirstOrder {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (dt : ℝ)
    (Un : X → ReducedMomentRow d p → ℝ) (x : X) : Fin d × Fin p → ℝ :=
  (fun ir ↦ Un x (Sum.inr ir)) - dt • ∑ i : Fin d,
    firstOrderBlock p vel *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i (jinXinLift QbarPlus Un) x)

@[simp, grind =]
lemma firstOrderJinXinFirstOrder_apply {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (dt : ℝ)
    (Un : X → ReducedMomentRow d p → ℝ) (x : X) :
    firstOrderJinXinFirstOrder vel delta QbarPlus dt Un x =
      (fun ir ↦ Un x (Sum.inr ir)) - dt • ∑ i : Fin d,
        firstOrderBlock p vel *ᵥ
          (kineticVelMatrix p (vel i) *ᵥ delta i (jinXinLift QbarPlus Un) x) := by rfl

/-- Explicit first-order IMEX Jin--Xin step (`main.tex:1264-1281`), depending only on the
convective fluxes `flux` and `C̃⁻¹`, without involving the Maxwellian `M`. -/
noncomputable def firstOrderJinXinStep {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (Un : X → ReducedMomentRow d p → ℝ) (x : X) :
    ReducedMomentRow d p → ℝ :=
  let u1 := firstOrderJinXinMacro vel delta QbarPlus dt Un x
  let Chat_inv := ((ℓ * ε) / (dt * normLambda)) • C_tilde_inv u1
  let vRhs := firstOrderJinXinFirstOrder vel delta QbarPlus dt Un x
  let f1 : Fin d × Fin p → ℝ := fun ir ↦ flux ir.1 u1 ir.2
  Sum.elim u1 ((1 + Chat_inv)⁻¹ *ᵥ (Chat_inv *ᵥ vRhs + f1))

@[simp, grind =]
lemma firstOrderJinXinStep_apply {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (Un : X → ReducedMomentRow d p → ℝ) (x : X) :
    firstOrderJinXinStep vel delta flux QbarPlus C_tilde_inv normLambda ℓ ε dt Un x =
      let u1 := firstOrderJinXinMacro vel delta QbarPlus dt Un x
      let Chat_inv := ((ℓ * ε) / (dt * normLambda)) • C_tilde_inv u1
      let vRhs := firstOrderJinXinFirstOrder vel delta QbarPlus dt Un x
      let f1 : Fin d × Fin p → ℝ := fun ir ↦ flux ir.1 u1 ir.2
      Sum.elim u1 ((1 + Chat_inv)⁻¹ *ᵥ (Chat_inv *ᵥ vRhs + f1)) := by rfl

/-- Regularization invariance: for a regularized inverse `Ω_inv = regCollisionInv`,
`firstOrderIMEXStep` automatically keeps high-order moments identically zero (`ℍ F_{n+1} = 0`)
whenever `ℍ M(u) = 0`, even when `δ_i F_n` does not lie in `ker ℍ`. -/
theorem highMoment_mulVec_firstOrderIMEXStep_reg {d h k p : ℕ} {X : Type*} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ}
    {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (Fn : X → Fin k × Fin p → ℝ) (x : X)
    (hC : IsUnit (1 + ((ℓ * ε) / (dt * normLambda)) •
      C_tilde_inv (firstOrderIMEXMacro vel delta dt Fn x))) :
    H *ᵥ firstOrderIMEXStep vel delta
        (fun u ↦ regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv u))
        normLambda ℓ ε dt M Fn x = 0 := by
  let u1 := firstOrderIMEXMacro vel delta dt Fn x
  let scale := (ℓ * ε) / (dt * normLambda)
  rw [firstOrderIMEXStep_apply]
  dsimp only
  have hC' : IsUnit (1 + scale • C_tilde_inv u1) := hC
  rw [Matrix.mulVec_mulVec, highMoment_mul_inv_one_add_smul_regCollisionInv hk hQ scale hC',
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_smul, highMoment_mul_regCollisionInv hk hQ,
    smul_zero, Matrix.zero_mulVec, zero_add, hHM u1]

/-- Exact equivalence between the regularized kinetic first-order IMEX update and the Jin--Xin
IMEX update (`main.tex:1264-1282`) from any regularized field `Fn` (`∀ y, ℍ F_n(y) = 0`). -/
theorem firstOrderIMEXStep_reg_eq_jinXinStep {d h k p : ℕ} {X : Type*} (hk : 1 + d + h = k)
    {vel : Fin d → Fin k → ℝ}
    {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} (Fn : X → Fin k × Fin p → ℝ)
    (hRegFn : ∀ y : X, H *ᵥ Fn y = 0) (x : X)
    (hC : IsUnit (1 + ((ℓ * ε) / (dt * normLambda)) •
      C_tilde_inv (firstOrderIMEXMacro vel delta dt Fn x))) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let Fn1 := firstOrderIMEXStep vel delta (fun u ↦ regCollisionInv hk Q (C_tilde_inv u))
      normLambda ℓ ε dt M Fn
    let Un1 := firstOrderJinXinStep vel delta flux QbarPlus C_tilde_inv normLambda ℓ ε dt
      (jinXinProj vel Fn)
    Qbar *ᵥ Fn1 x = Un1 x ∧ Fn1 x = QbarPlus *ᵥ Un1 x := by
  intro Q Qbar QbarPlus Fn1 Un1
  have hLift : jinXinLift QbarPlus (jinXinProj vel Fn) = Fn := by
    funext y; exact (dist_eq_reducedMomentsPinv_mulVec hk hQ (hRegFn y)).symm
  have huEq : firstOrderJinXinMacro vel delta QbarPlus dt (jinXinProj vel Fn) x =
      firstOrderIMEXMacro vel delta dt Fn x := by
    rw [firstOrderJinXinMacro_apply, firstOrderIMEXMacro_apply, hLift]
    have hP : (fun r ↦ jinXinProj vel Fn x (Sum.inl r)) = kineticProjector k p *ᵥ Fn x := by
      ext r; simp [jinXinProj_def, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
    rw [hP]
  let u1 := firstOrderIMEXMacro vel delta dt Fn x
  let scale := (ℓ * ε) / (dt * normLambda)
  let Chat_inv := scale • C_tilde_inv u1
  let rhs := Fn x - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x
  have hMacro : kineticProjector k p *ᵥ Fn1 x = u1 := by
    dsimp only [Fn1]
    rw [firstOrderIMEXStep_apply]
    dsimp only
    rw [Matrix.mulVec_mulVec,
      kineticProjector_mul_inv_one_add_smul_regCollisionInv hk hQ scale hC, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_smul, kineticProjector_mul_regCollisionInv hk hQ, smul_zero,
      Matrix.zero_mulVec, zero_add, (isValidMaxwellian_iff.mp hM).1 u1]
  have hFirstOrder : firstOrderBlock p vel *ᵥ Fn1 x =
      (1 + Chat_inv)⁻¹ *ᵥ (Chat_inv *ᵥ firstOrderJinXinFirstOrder vel delta QbarPlus dt
        (jinXinProj vel Fn) x + fun ir : Fin d × Fin p ↦ flux ir.1 u1 ir.2) := by
    have hvRhs : firstOrderBlock p vel *ᵥ rhs =
        firstOrderJinXinFirstOrder vel delta QbarPlus dt (jinXinProj vel Fn) x := by
      rw [firstOrderJinXinFirstOrder_apply, hLift, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_sum]
      have hv0 : firstOrderBlock p vel *ᵥ Fn x = fun ir ↦ jinXinProj vel Fn x (Sum.inr ir) := by
        ext ir; simp [jinXinProj_def, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
      rw [hv0]
    have hM1 : firstOrderBlock p vel *ᵥ M u1 = fun ir : Fin d × Fin p ↦ flux ir.1 u1 ir.2 := by
      ext ⟨i, r⟩; rw [firstOrderBlock_mulVec]
      exact congrFun ((isValidMaxwellian_iff.mp hM).2 u1 i) r
    dsimp only [Fn1]
    rw [firstOrderIMEXStep_apply]
    dsimp only
    rw [Matrix.mulVec_mulVec,
      firstOrderBlock_mul_inv_one_add_smul_regCollisionInv hk hQ scale hC, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_assoc _ (firstOrderBlock p vel),
      firstOrderBlock_mul_regCollisionInv hk hQ, ← Matrix.mul_assoc,
      ← Matrix.smul_mul, ← Matrix.mulVec_mulVec rhs, ← Matrix.mulVec_mulVec (M u1),
      hvRhs, hM1, ← Matrix.mul_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
  have hQbar : Qbar *ᵥ Fn1 x = Un1 x := by
    ext row
    have hproj : Un1 x = Sum.elim u1 ((1 + Chat_inv)⁻¹ *ᵥ
        (Chat_inv *ᵥ firstOrderJinXinFirstOrder vel delta QbarPlus dt (jinXinProj vel Fn) x +
          fun ir : Fin d × Fin p ↦ flux ir.1 u1 ir.2)) := by
      dsimp only [Un1]
      rw [firstOrderJinXinStep_apply, huEq]
    rw [hproj]
    rcases row with r | ir
    · simp only [Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.fromRows_apply_inl, Sum.elim_inl]
      exact congrFun hMacro r
    · simp only [Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.fromRows_apply_inr, Sum.elim_inr]
      exact congrFun hFirstOrder ir
  have hReg1 : H *ᵥ Fn1 x = 0 :=
    highMoment_mulVec_firstOrderIMEXStep_reg hk hQ C_tilde_inv hHM Fn x hC
  refine ⟨hQbar, ?_⟩
  rw [← hQbar]
  exact dist_eq_reducedMomentsPinv_mulVec hk hQ hReg1

end JinXinIMEX

/-! ### 2. Section 4.5.2 High-Order DeC Jin--Xin Equivalence (`main.tex:1284-1322`) -/

section JinXinDeC

section Defs45
variable {d k p s : ℕ} {X : Type*} (T : ButcherTableau s) (vel : Fin d → Fin k → ℝ)
  (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))

/-- Explicit Jin--Xin DeC macroscopic stage update (`main.tex:1295`):
`û^{(p+1)}_m = u^{(0)}_m - Δt ∑_j a_{mj} ∑_i ℙ Λ_i δ_i (Q̄⁺ Û^{(p)}_j)`. -/
def decJinXinMacroUpdate (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (dt : ℝ)
    (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) (m : Fin s) : Fin p → ℝ :=
  (fun r ↦ U0 x m (Sum.inl r)) - dt • ∑ j : Fin s, T.matrix m j • ∑ i : Fin d,
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ QbarPlus *ᵥ Up y j) x)

@[simp, grind =]
lemma decJinXinMacroUpdate_apply (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (dt : ℝ) (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) (m : Fin s) :
    decJinXinMacroUpdate T vel delta QbarPlus dt U0 Up x m =
      (fun r ↦ U0 x m (Sum.inl r)) - dt • ∑ j : Fin s, T.matrix m j • ∑ i : Fin d,
        kineticProjector k p *ᵥ
          (kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ QbarPlus *ᵥ Up y j) x) := by rfl

/-- Stage-stacked first-order convection RHS in Eq. (,
`main.tex:1299-1306`):
`v̂^{(0)} - Ã ∑_i (I_s ⊗ [ℙ Λ₁; ...; ℙ Λ_d]) Λ̂_i δ_i ((I_s ⊗ Q̄⁺) Û^{(p)})`. -/
def decJinXinFirstOrderRHS (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ) (dt : ℝ)
    (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) : Fin s × (Fin d × Fin p) → ℝ :=
  Function.uncurry (fun m ir ↦ U0 x m (Sum.inr ir)) - decStageAtilde T dt d p *ᵥ ∑ i : Fin d,
    ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ firstOrderBlock p vel) *ᵥ (decVelMatrix s p (vel i) *ᵥ
      Function.uncurry (fun j ↦ delta i (fun y ↦ QbarPlus *ᵥ Up y j) x))

lemma decJinXinFirstOrderRHS_def (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (dt : ℝ) (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) :
    decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x =
      Function.uncurry (fun m ir ↦ U0 x m (Sum.inr ir)) - decStageAtilde T dt d p *ᵥ ∑ i : Fin d,
        ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ firstOrderBlock p vel) *ᵥ (decVelMatrix s p (vel i) *ᵥ
          Function.uncurry (fun j ↦ delta i (fun y ↦ QbarPlus *ᵥ Up y j) x)) := by rfl

/-- Explicit Jin--Xin DeC stage update (, `main.tex:1295-1320`):
computes `Û^{(p+1)}_m = (û^{(p+1)}_m, v̂^{(p+1)}_m)` directly using `C̃⁻¹` and fluxes `flux`
without forming full distributions `F̂^{(p+1)}` or evaluating `M`. -/
noncomputable def decJinXinExplicitStep
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ)
    (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) :
    Fin s → ReducedMomentRow d p → ℝ :=
  let uNext := decJinXinMacroUpdate T vel delta QbarPlus dt U0 Up x
  let Ctilde_hat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • C_tilde_inv (uNext m))
  let Atilde := decStageAtilde T dt d p
  let Rtilde := Ctilde_hat_inv + Atilde
  let Bv := decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x
  let Fhat := Function.uncurry (fun m (ir : Fin d × Fin p) ↦ flux ir.1 (uNext m) ir.2)
  let vNext := Function.curry (Ctilde_hat_inv *ᵥ (Rtilde⁻¹ *ᵥ Bv) + Atilde *ᵥ (Rtilde⁻¹ *ᵥ Fhat))
  fun m ↦ Sum.elim (uNext m) (vNext m)

@[simp, grind =]
lemma decJinXinExplicitStep_apply
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ)
    (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) (m : Fin s) :
    decJinXinExplicitStep T vel delta flux QbarPlus C_tilde_inv normLambda ℓ ε dt U0 Up x m =
      let uNext := decJinXinMacroUpdate T vel delta QbarPlus dt U0 Up x
      let Ctilde_hat_inv := stageBlockDiag (fun j ↦ ((ℓ * ε) / normLambda) • C_tilde_inv (uNext j))
      let Atilde := decStageAtilde T dt d p
      let Rtilde := Ctilde_hat_inv + Atilde
      let Bv := decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x
      let Fhat := Function.uncurry (fun j (ir : Fin d × Fin p) ↦ flux ir.1 (uNext j) ir.2)
      let vNext := Function.curry
        (Ctilde_hat_inv *ᵥ (Rtilde⁻¹ *ᵥ Bv) + Atilde *ᵥ (Rtilde⁻¹ *ᵥ Fhat))
      Sum.elim (uNext m) (vNext m) := by rfl

end Defs45

section Thms45
variable {d h k p s : ℕ} {X : Type*} (hk : 1 + d + h = k)
  {T : ButcherTableau s} {vel : Fin d → Fin k → ℝ}
  {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
  {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}

private lemma one_kron_transpose {s : ℕ} {m n : Type*} (B : Matrix m n ℝ) :
    (((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ B)ᵀ) =
      (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Bᵀ := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

private lemma momentSelector1_mul_momentSelector1_transpose_jx (d h p : ℕ) :
    momentSelector1 d h p * (momentSelector1 d h p)ᵀ = 1 := by
  ext ir jc
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, momentSelector1_apply_inl_inl, momentSelector1_apply_inl_inr,
    momentSelector1_apply_inr, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ir]
  · simp [eq_comm]
  · intro x _ hx; simp [hx.symm]
  · intro hir; exact absurd (Finset.mem_univ ir) hir

private lemma momentSelector1_mul_regCollisionInvBlock_jx (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    momentSelector1 d h p * regCollisionInvBlock d h p C_tilde_inv =
      C_tilde_inv * momentSelector1 d h p := by
  ext ir idx; rcases idx with (c | jc) | lc
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector1_def]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, momentSelector1_apply_inl_inl, zero_mul,
      Finset.sum_const_zero, momentSelector1_apply_inl_inr, regCollisionInvBlock_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      momentSelector1_apply_inr, add_zero]
    have hL : (∑ x : Fin d × Fin p,
        (if ir = x then (1 : ℝ) else 0) * C_tilde_inv x jc) = C_tilde_inv ir jc := by
      rw [Finset.sum_eq_single ir]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hir; exact absurd (Finset.mem_univ ir) hir
    have hR : (∑ x : Fin d × Fin p,
        C_tilde_inv ir x * if x = jc then (1 : ℝ) else 0) = C_tilde_inv ir jc := by
      rw [Finset.sum_eq_single jc]
      · simp
      · intro x _ hx; simp [hx]
      · intro hjc; exact absurd (Finset.mem_univ jc) hjc
    rw [hL, hR, zero_add]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector1_def]

private lemma regCollisionInvBlock_mul_momentSelector1_transpose (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    regCollisionInvBlock d h p C_tilde_inv * (momentSelector1 d h p)ᵀ =
      (momentSelector1 d h p)ᵀ * C_tilde_inv := by
  ext row jc; rcases row with (c | ir) | lc
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector1_def]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
      momentSelector1_apply_inl_inl, momentSelector1_apply_inl_inr, momentSelector1_apply_inr,
      mul_zero, Finset.sum_const_zero, regCollisionInvBlock_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, zero_add, add_zero]
    have hL : (∑ x : Fin d × Fin p,
        C_tilde_inv ir x * if jc = x then (1 : ℝ) else 0) = C_tilde_inv ir jc := by
      rw [Finset.sum_eq_single jc]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hjc; exact absurd (Finset.mem_univ jc) hjc
    have hR : (∑ x : Fin d × Fin p,
        (if x = ir then (1 : ℝ) else 0) * C_tilde_inv x jc) = C_tilde_inv ir jc := by
      rw [Finset.sum_eq_single ir]
      · simp
      · intro x _ hx; simp [hx]
      · intro hir; exact absurd (Finset.mem_univ ir) hir
    rw [hL, hR]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, regCollisionInvBlock_def, momentSelector1_def]

private lemma momentSelector0_transpose_mul (d h p : ℕ) :
    (momentSelector0 d h p)ᵀ * momentSelector0 d h p = momentDiagBlock d h p 1 0 0 := by
  ext row col; rcases row with (r | ir) | lr <;> rcases col with (c | jc) | lc
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, momentSelector0_apply_inl_inl,
      momentDiagBlock_def, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hx; simp [hx]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  all_goals simp [Matrix.mul_apply, momentSelector0_def, momentDiagBlock_def]

private lemma momentSelector1_transpose_mul_mul (d h p : ℕ)
    (B : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    (momentSelector1 d h p)ᵀ * B * momentSelector1 d h p = momentDiagBlock d h p 0 B 0 := by
  ext row col
  have hL : ∀ j', ((momentSelector1 d h p)ᵀ * B) row j' = match row with
      | Sum.inl (Sum.inr ir) => B ir j'
      | _ => 0 := fun j' ↦ by
    rw [Matrix.mul_apply]; rcases row with (r | ir) | lr
    · simp
    · rw [Finset.sum_eq_single ir]
      · simp
      · intro x _ hx; simp [hx]
      · intro hir; exact absurd (Finset.mem_univ ir) hir
    · simp
  rw [Matrix.mul_apply]; rcases row with (r | ir) | lr <;> rcases col with (c | jc) | lc
  · simp [hL, momentDiagBlock_def]
  · simp [hL, momentDiagBlock_def]
  · simp [hL, momentDiagBlock_def]
  · simp [hL, momentDiagBlock_def]
  · simp only [hL, momentSelector1_apply_inl_inr, momentDiagBlock_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
    rw [Finset.sum_eq_single jc]
    · simp
    · intro x _ hx; simp [hx]
    · intro hjc; exact absurd (Finset.mem_univ jc) hjc
  all_goals simp [hL, momentDiagBlock_def]

private lemma momentSelector2_transpose_mul (d h p : ℕ) :
    (momentSelector2 d h p)ᵀ * momentSelector2 d h p = momentDiagBlock d h p 0 0 1 := by
  ext row col; rcases row with (r | ir) | lr <;> rcases col with (c | jc) | lc
  case inr.inr =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, momentSelector2_apply_inr,
      momentDiagBlock_def, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [Finset.sum_eq_single lr]
    · simp
    · intro x _ hx; simp [hx]
    · intro hlr; exact absurd (Finset.mem_univ lr) hlr
  all_goals simp [Matrix.mul_apply, momentSelector2_def, momentDiagBlock_def]

private lemma decBlockFirstOrder_mul_regStage
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (scale : ℝ) (C_tilde_inv : Fin s → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    decBlockFirstOrder s p vel *
        stageBlockDiag (fun m ↦ scale • regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv m)) =
      stageBlockDiag (fun m ↦ scale • C_tilde_inv m) * decBlockFirstOrder s p vel := by
  rw [decBlockFirstOrder_def, one_kronecker_mul_stageBlockDiag, stageBlockDiag_mul_one_kronecker]
  congr 1; funext m
  rw [Matrix.mul_smul, Matrix.smul_mul, firstOrderBlock_mul_regCollisionInv hk hQ]

private lemma regStage_mul_section1 (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (scale : ℝ) (C_tilde_inv : Fin s → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    let S₁ := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ
      (momentsInv hk (momentsMatrix vel H) * (momentSelector1 d h p)ᵀ)
    stageBlockDiag (fun m ↦ scale • regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv m)) * S₁ =
      S₁ * stageBlockDiag (fun m ↦ scale • C_tilde_inv m) := by
  intro S₁
  rw [stageBlockDiag_mul_one_kronecker, one_kronecker_mul_stageBlockDiag]
  congr 1; funext m
  rw [Matrix.smul_mul, Matrix.mul_smul, regCollisionInv_def]
  congr 1
  calc (momentsInv hk (momentsMatrix vel H) * regCollisionInvBlock d h p (C_tilde_inv m) *
          momentsMatrix vel H) * (momentsInv hk (momentsMatrix vel H) * (momentSelector1 d h p)ᵀ)
      = momentsInv hk (momentsMatrix vel H) * (regCollisionInvBlock d h p (C_tilde_inv m) *
          (momentsMatrix vel H * momentsInv hk (momentsMatrix vel H)) *
            (momentSelector1 d h p)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = momentsInv hk (momentsMatrix vel H) * (regCollisionInvBlock d h p (C_tilde_inv m) *
          (momentSelector1 d h p)ᵀ) := by rw [momentsMatrix_mul_inv hk hQ, Matrix.mul_one]
    _ = (momentsInv hk (momentsMatrix vel H) * (momentSelector1 d h p)ᵀ) * C_tilde_inv m := by
          rw [regCollisionInvBlock_mul_momentSelector1_transpose, Matrix.mul_assoc]

private lemma decBlockFirstOrder_mul_section1
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) :
    decBlockFirstOrder s p vel *
        ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ
          (momentsInv hk (momentsMatrix vel H) * (momentSelector1 d h p)ᵀ)) = 1 := by
  rw [decBlockFirstOrder_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    firstOrderBlock_mul_momentsInv hk hQ, momentSelector1_mul_momentSelector1_transpose_jx,
    Matrix.one_kronecker_one]

/-- Invertibility of the full DeC regularized operator `R = Ω̂⁻¹ + Â` implies invertibility of the
reduced Jin--Xin operator `R̃ = C̃̂⁻¹ + Ã` (`main.tex:1298`). -/
theorem isUnit_decReducedOperator_of_isUnit
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (scale dt : ℝ) (C_tilde_inv : Fin s → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hR : IsUnit (stageBlockDiag
        (fun m ↦ scale • regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv m)) +
      decStageA T dt k p)) :
    IsUnit (stageBlockDiag (fun m ↦ scale • C_tilde_inv m) + decStageAtilde T dt d p) := by
  let S₁ := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ
    (momentsInv hk (momentsMatrix vel H) * (momentSelector1 d h p)ᵀ)
  let R := stageBlockDiag
    (fun m ↦ scale • regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv m)) +
    decStageA T dt k p
  let Rtilde := stageBlockDiag (fun m ↦ scale • C_tilde_inv m) + decStageAtilde T dt d p
  have hRS : R * S₁ = S₁ * Rtilde := by
    have hA : decStageA T dt k p * S₁ = S₁ * decStageAtilde T dt d p := by
      simp only [S₁, decStageA_def, decStageAtilde_def, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.add_mul, regStage_mul_section1 hk hQ scale C_tilde_inv, hA, ← Matrix.mul_add]
  have hS1_inj : ∀ v : Fin s × (Fin d × Fin p) → ℝ, S₁ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    have hP := congrArg (decBlockFirstOrder s p vel *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, decBlockFirstOrder_mul_section1 hk hQ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hP
    exact hP
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : Rtilde *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRS0 : R *ᵥ (S₁ *ᵥ (x - y)) = 0 := by
    rw [Matrix.mulVec_mulVec, hRS, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hS0 : S₁ *ᵥ (x - y) = 0 := by
    calc S₁ *ᵥ (x - y) = (R⁻¹ * R) *ᵥ (S₁ *ᵥ (x - y)) := by
            rw [Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hRS0, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (hS1_inj (x - y) hS0)

private lemma regStage_conj_moment (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (scale : ℝ) (C_tilde_inv : Fin s → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    let Q := momentsMatrix vel H
    let Qhat := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Q
    let Qhat_inv := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentsInv hk Q
    Qhat * stageBlockDiag (fun m ↦ scale • regCollisionInv hk Q (C_tilde_inv m)) * Qhat_inv =
      stageBlockDiag (fun m ↦ momentDiagBlock d h p 0 (scale • C_tilde_inv m) 0) := by
  intro Q Qhat Qhat_inv
  rw [one_kronecker_mul_stageBlockDiag, stageBlockDiag_mul_one_kronecker]
  congr 1; funext m
  rw [Matrix.mul_smul, Matrix.smul_mul, regCollisionInv_def]
  calc scale • ((Q * (momentsInv hk Q * regCollisionInvBlock d h p (C_tilde_inv m) * Q)) *
          momentsInv hk Q)
      = scale • (((Q * momentsInv hk Q) * regCollisionInvBlock d h p (C_tilde_inv m)) *
          (Q * momentsInv hk Q)) := by simp only [Matrix.mul_assoc]
    _ = scale • regCollisionInvBlock d h p (C_tilde_inv m) := by
          rw [momentsMatrix_mul_inv hk hQ, Matrix.one_mul, Matrix.mul_one]
    _ = momentDiagBlock d h p 0 (scale • C_tilde_inv m) 0 := by
          ext row col; rcases row with (r | r) | r <;> rcases col with (c | c) | c <;>
            simp [regCollisionInvBlock_def, momentDiagBlock_def]

/-- Sufficient condition for invertibility of `R = Ω̂⁻¹ + Â`: whenever `dt ≠ 0`, `IsUnit T.matrix`,
and the reduced operator `R̃ = C̃̂⁻¹ + Ã` is invertible (for example with Lobatto IIIC tableaus),
`R` is invertible. -/
theorem isUnit_decExplicitOperator_of_isUnit_reduced
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {scale dt : ℝ} (hdt : dt ≠ 0) (hA : IsUnit T.matrix)
    (C_tilde_inv : Fin s → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hRtilde : IsUnit (stageBlockDiag (fun m ↦ scale • C_tilde_inv m) + decStageAtilde T dt d p)) :
    IsUnit (stageBlockDiag
        (fun m ↦ scale • regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv m)) +
      decStageA T dt k p) := by
  let Q := momentsMatrix vel H
  let Qhat := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ Q
  let Qhat_inv := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentsInv hk Q
  let R := stageBlockDiag (fun m ↦ scale • regCollisionInv hk Q (C_tilde_inv m)) +
    decStageA T dt k p
  let Rtilde := stageBlockDiag (fun m ↦ scale • C_tilde_inv m) + decStageAtilde T dt d p
  let A₀ : Matrix (Fin s × Fin p) (Fin s × Fin p) ℝ :=
    (dt • T.matrix) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
  let A₂ : Matrix (Fin s × (Fin h × Fin p)) (Fin s × (Fin h × Fin p)) ℝ :=
    (dt • T.matrix) ⊗ₖ (1 : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ)
  have hQhat2 : Qhat_inv * Qhat = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, inv_mul_momentsMatrix hk hQ,
      Matrix.one_kronecker_one]
  let P₀ : Matrix (Fin s × Fin p) (Fin s × MomentRow d h p) ℝ :=
    (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentSelector0 d h p
  let P₁ : Matrix (Fin s × (Fin d × Fin p)) (Fin s × MomentRow d h p) ℝ :=
    (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentSelector1 d h p
  let P₂ : Matrix (Fin s × (Fin h × Fin p)) (Fin s × MomentRow d h p) ℝ :=
    (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentSelector2 d h p
  let Rmom := Qhat * R * Qhat_inv
  have hA₀_unit : IsUnit A₀ := isUnit_kron_one (isUnit_smul_mat hdt hA)
  have hA₂_unit : IsUnit A₂ := isUnit_kron_one (isUnit_smul_mat hdt hA)
  have hA₀det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀_unit
  have hRtdet := (Matrix.isUnit_iff_isUnit_det Rtilde).mp hRtilde
  have hA₂det := (Matrix.isUnit_iff_isUnit_det A₂).mp hA₂_unit
  have hP₀A₀ : P₀ᵀ * A₀ * P₀ = (dt • T.matrix) ⊗ₖ momentDiagBlock d h p 1 0 0 := by
    dsimp only [P₀, A₀]
    rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, momentSelector0_transpose_mul]
  have hP₂A₂ : P₂ᵀ * A₂ * P₂ = (dt • T.matrix) ⊗ₖ momentDiagBlock d h p 0 0 1 := by
    dsimp only [P₂, A₂]
    rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, momentSelector2_transpose_mul]
  have hP₁R : P₁ᵀ * Rtilde * P₁ =
      stageBlockDiag (fun m ↦ momentDiagBlock d h p 0 (scale • C_tilde_inv m) 0) +
        (dt • T.matrix) ⊗ₖ momentDiagBlock d h p 0 1 0 := by
    dsimp only [P₁, Rtilde]
    rw [one_kron_transpose, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [one_kronecker_mul_stageBlockDiag, stageBlockDiag_mul_one_kronecker]
      congr 1; funext m; rw [momentSelector1_transpose_mul_mul]
    · rw [decStageAtilde_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_one (momentSelector1 d h p)ᵀ,
        momentSelector1_transpose_mul_mul]
  have hRmom : Rmom = P₀ᵀ * A₀ * P₀ + P₁ᵀ * Rtilde * P₁ + P₂ᵀ * A₂ * P₂ := by
    have hAconj : Qhat * decStageA T dt k p * Qhat_inv =
        ((dt • T.matrix) ⊗ₖ (1 : Matrix (MomentRow d h p) (MomentRow d h p) ℝ)) := by
      rw [decStageA_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, momentsMatrix_mul_inv hk hQ]
    have hMom : Rmom = stageBlockDiag (fun m ↦ momentDiagBlock d h p 0 (scale • C_tilde_inv m) 0) +
        ((dt • T.matrix) ⊗ₖ (1 : Matrix (MomentRow d h p) (MomentRow d h p) ℝ)) := by
      dsimp only [Rmom, R]
      rw [Matrix.mul_add, Matrix.add_mul, regStage_conj_moment hk hQ scale C_tilde_inv, hAconj]
    rw [hMom, hP₀A₀, hP₂A₂, hP₁R]
    ext ⟨i, row⟩ ⟨j, col⟩
    rcases row with (r | ir) | lr <;> rcases col with (c | jc) | lc <;>
      simp [momentDiagBlock_def, Matrix.one_apply]
  let Xmom := P₀ᵀ * A₀⁻¹ * P₀ + P₁ᵀ * Rtilde⁻¹ * P₁ + P₂ᵀ * A₂⁻¹ * P₂
  have hP_ortho : P₀ * P₀ᵀ = 1 ∧ P₁ * P₁ᵀ = 1 ∧ P₂ * P₂ᵀ = 1 ∧
      P₀ * P₁ᵀ = 0 ∧ P₀ * P₂ᵀ = 0 ∧ P₁ * P₀ᵀ = 0 ∧ P₁ * P₂ᵀ = 0 ∧
      P₂ * P₀ᵀ = 0 ∧ P₂ * P₁ᵀ = 0 := by
    have h00 : momentSelector0 d h p * (momentSelector0 d h p)ᵀ = 1 := by
      ext r c; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.transpose_apply, momentSelector0_apply_inl_inl,
        momentSelector0_apply_inl_inr, momentSelector0_apply_inr, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single r]
      · simp [eq_comm]
      · intro x _ hx; simp [hx.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have h22 : momentSelector2 d h p * (momentSelector2 d h p)ᵀ = 1 := by
      ext lr lc; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.transpose_apply, momentSelector2_apply_inl,
        momentSelector2_apply_inr, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply]
      rw [Finset.sum_eq_single lr]
      · simp [eq_comm]
      · intro x _ hx; simp [hx.symm]
      · intro hlr; exact absurd (Finset.mem_univ lr) hlr
    have h01 : momentSelector0 d h p * (momentSelector1 d h p)ᵀ = 0 := by
      ext r ir; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [momentSelector0_apply_inl_inl, momentSelector0_apply_inl_inr, momentSelector0_apply_inr,
        momentSelector1_apply_inl_inl, momentSelector1_apply_inl_inr, momentSelector1_apply_inr]
    have h02 : momentSelector0 d h p * (momentSelector2 d h p)ᵀ = 0 := by
      ext r lr; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [momentSelector0_apply_inl_inl, momentSelector0_apply_inl_inr, momentSelector0_apply_inr,
        momentSelector2_apply_inl, momentSelector2_apply_inr]
    have h12 : momentSelector1 d h p * (momentSelector2 d h p)ᵀ = 0 := by
      ext ir lr; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [momentSelector1_apply_inl_inl, momentSelector1_apply_inl_inr, momentSelector1_apply_inr,
        momentSelector2_apply_inl, momentSelector2_apply_inr]
    have h10 : momentSelector1 d h p * (momentSelector0 d h p)ᵀ = 0 := by
      rw [← Matrix.transpose_transpose (momentSelector1 d h p), ← Matrix.transpose_mul, h01,
        Matrix.transpose_zero]
    have h20 : momentSelector2 d h p * (momentSelector0 d h p)ᵀ = 0 := by
      rw [← Matrix.transpose_transpose (momentSelector2 d h p), ← Matrix.transpose_mul, h02,
        Matrix.transpose_zero]
    have h21 : momentSelector2 d h p * (momentSelector1 d h p)ᵀ = 0 := by
      rw [← Matrix.transpose_transpose (momentSelector2 d h p), ← Matrix.transpose_mul, h12,
        Matrix.transpose_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [P₀]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h00,
        Matrix.one_kronecker_one]
    · dsimp only [P₁]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        momentSelector1_mul_momentSelector1_transpose_jx, Matrix.one_kronecker_one]
    · dsimp only [P₂]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h22,
        Matrix.one_kronecker_one]
    · dsimp only [P₀, P₁]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, h01, Matrix.kronecker_zero]
    · dsimp only [P₀, P₂]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, h02, Matrix.kronecker_zero]
    · dsimp only [P₁, P₀]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, h10, Matrix.kronecker_zero]
    · dsimp only [P₁, P₂]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, h12, Matrix.kronecker_zero]
    · dsimp only [P₂, P₀]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, h20, Matrix.kronecker_zero]
    · dsimp only [P₂, P₁]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, h21, Matrix.kronecker_zero]
  have hP_sum : P₀ᵀ * P₀ + P₁ᵀ * P₁ + P₂ᵀ * P₂ = 1 := by
    have h0 : P₀ᵀ * P₀ = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentDiagBlock d h p 1 0 0 := by
      dsimp only [P₀]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        momentSelector0_transpose_mul]
    have h1 : P₁ᵀ * P₁ = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentDiagBlock d h p 0 1 0 := by
      dsimp only [P₁]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Matrix.mul_one (momentSelector1 d h p)ᵀ, momentSelector1_transpose_mul_mul]
    have h2 : P₂ᵀ * P₂ = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ momentDiagBlock d h p 0 0 1 := by
      dsimp only [P₂]
      rw [one_kron_transpose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        momentSelector2_transpose_mul]
    rw [h0, h1, h2]
    ext ⟨i, row⟩ ⟨j, col⟩
    by_cases hij : i = j <;> rcases row with (r | ir) | lr <;> rcases col with (c | jc) | lc <;>
      simp [hij, momentDiagBlock_def, Matrix.one_apply]
  have hRX : Rmom * Xmom = 1 := by
    rw [hRmom]; dsimp only [Xmom]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc P₀, ← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₂,
      hP_ortho.1, hP_ortho.2.1, hP_ortho.2.2.1, hP_ortho.2.2.2.1, hP_ortho.2.2.2.2.1,
      hP_ortho.2.2.2.2.2.1, hP_ortho.2.2.2.2.2.2.1, hP_ortho.2.2.2.2.2.2.2.1,
      hP_ortho.2.2.2.2.2.2.2.2, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      ← Matrix.mul_assoc A₀, ← Matrix.mul_assoc Rtilde, ← Matrix.mul_assoc A₂,
      Matrix.mul_nonsing_inv _ hA₀det, Matrix.mul_nonsing_inv _ hRtdet,
      Matrix.mul_nonsing_inv _ hA₂det, add_zero, zero_add, hP_sum]
  have hXR : Xmom * Rmom = 1 := by
    rw [hRmom]; dsimp only [Xmom]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc P₀, ← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₂,
      hP_ortho.1, hP_ortho.2.1, hP_ortho.2.2.1, hP_ortho.2.2.2.1, hP_ortho.2.2.2.2.1,
      hP_ortho.2.2.2.2.2.1, hP_ortho.2.2.2.2.2.2.1, hP_ortho.2.2.2.2.2.2.2.1,
      hP_ortho.2.2.2.2.2.2.2.2, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      ← Matrix.mul_assoc A₀⁻¹, ← Matrix.mul_assoc Rtilde⁻¹, ← Matrix.mul_assoc A₂⁻¹,
      Matrix.nonsing_inv_mul _ hA₀det, Matrix.nonsing_inv_mul _ hRtdet,
      Matrix.nonsing_inv_mul _ hA₂det, add_zero, zero_add, hP_sum]
  refine ⟨⟨R, Qhat_inv * Xmom * Qhat, ?_, ?_⟩, rfl⟩
  · calc R * (Qhat_inv * Xmom * Qhat)
        = (Qhat_inv * Qhat) * R * (Qhat_inv * Xmom * Qhat) := by rw [hQhat2, Matrix.one_mul]
      _ = Qhat_inv * (Rmom * Xmom) * Qhat := by simp only [Rmom, Matrix.mul_assoc]
      _ = 1 := by rw [hRX, Matrix.mul_one, hQhat2]
  · calc (Qhat_inv * Xmom * Qhat) * R
        = (Qhat_inv * Xmom * Qhat) * R * (Qhat_inv * Qhat) := by rw [hQhat2, Matrix.mul_one]
      _ = Qhat_inv * (Xmom * Rmom) * Qhat := by simp only [Rmom, Matrix.mul_assoc]
      _ = 1 := by rw [hXR, Matrix.mul_one, hQhat2]

/-- Regularization invariance for explicit DeC steps: `decBlockHighMoment s H *ᵥ F̂^{(p+1)} = 0`
whenever `ℍ M(u) = 0` and `R` is invertible, without requiring `ℍ δ_i F̂^{(p)} = 0`. -/
theorem decBlockHighMoment_mulVec_decExplicitStep_reg
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X)
    (hR : IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
        regCollisionInv hk (momentsMatrix vel H)
          (C_tilde_inv (decMacroUpdate T vel delta dt F0 Fp x m))) + decStageA T dt k p)) :
    decBlockHighMoment s H *ᵥ Function.uncurry (decExplicitStep T vel delta
        (fun u ↦ regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv u))
        normLambda ℓ ε dt M F0 Fp x) = 0 := by
  let Q := momentsMatrix vel H
  let uNext := decMacroUpdate T vel delta dt F0 Fp x
  let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
    regCollisionInv hk Q (C_tilde_inv (uNext m)))
  let Ahat := decStageA T dt k p
  let R := Ωhat_inv + Ahat
  let B := decStageRHS T vel delta dt F0 Fp x
  let Mhat := Function.uncurry (fun m ↦ M (uNext m))
  have hHΩ : decBlockHighMoment s H * Ωhat_inv = 0 := by
    rw [decBlockHighMoment_def, one_kronecker_mul_stageBlockDiag]
    have heach : ∀ m, H * (((ℓ * ε) / normLambda) •
        regCollisionInv hk Q (C_tilde_inv (uNext m))) = 0 := fun m ↦ by
      rw [Matrix.mul_smul, highMoment_mul_regCollisionInv hk hQ, smul_zero]
    simp_rw [heach]; ext ⟨i, lr⟩ ⟨j, wc⟩; by_cases hij : i = j <;> simp [hij]
  have hHA : decBlockHighMoment s H * Ahat = decBlockHighMoment s H * R := by
    dsimp only [R]; rw [Matrix.mul_add, hHΩ, zero_add]
  have hHMhat : decBlockHighMoment s H *ᵥ Mhat = 0 := by
    rw [decBlockHighMoment_def, one_kronecker_mulVec_uncurry_jx]; ext ⟨m, lr⟩
    exact congrFun (hHM (uNext m)) lr
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [uncurry_decExplicitStep_eq]
  dsimp only [Ωhat_inv, Ahat, R, B, Mhat, uNext, Q] at hHΩ hHA hHMhat hRdet ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hHΩ, Matrix.zero_mulVec, zero_add,
    Matrix.mulVec_mulVec, hHA, ← Matrix.mulVec_mulVec]
  conv_lhs => arg 2; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
  exact hHMhat

/-- Equivalence of one regularized kinetic DeC step with `decJinXinExplicitStep`
(`main.tex:1295-1320`): starting from `F0` and regularized `Fp` (`ℍ Fp = 0`),
`Q̄ F̂^{(p+1)} = Û^{(p+1)}` and `F̂^{(p+1)} = Q̄⁺ Û^{(p+1)}`. -/
theorem decExplicitStep_reg_eq_jinXin
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ}
    (F0 Fp : X → Fin s → Fin k × Fin p → ℝ)
    (hRegFp : ∀ y m, H *ᵥ Fp y m = 0) (x : X)
    (hR : IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
        regCollisionInv hk (momentsMatrix vel H)
          (C_tilde_inv (decMacroUpdate T vel delta dt F0 Fp x m))) + decStageA T dt k p)) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let Fnext := decExplicitStep T vel delta (fun u ↦ regCollisionInv hk Q (C_tilde_inv u))
      normLambda ℓ ε dt M F0 Fp x
    let U0 : X → Fin s → ReducedMomentRow d p → ℝ := fun y m ↦ Qbar *ᵥ F0 y m
    let Up : X → Fin s → ReducedMomentRow d p → ℝ := fun y m ↦ Qbar *ᵥ Fp y m
    let Unext := decJinXinExplicitStep T vel delta flux QbarPlus C_tilde_inv normLambda ℓ ε dt
      U0 Up x
    (∀ m : Fin s, Qbar *ᵥ Fnext m = Unext m) ∧
      (∀ m : Fin s, Fnext m = QbarPlus *ᵥ Unext m) := by
  intro Q Qbar QbarPlus Fnext U0 Up Unext
  have hFp_lift : ∀ y m, QbarPlus *ᵥ Up y m = Fp y m := fun y m ↦
    (dist_eq_reducedMomentsPinv_mulVec hk hQ (hRegFp y m)).symm
  have huEq : decJinXinMacroUpdate T vel delta QbarPlus dt U0 Up x =
      decMacroUpdate T vel delta dt F0 Fp x := by
    ext m r
    simp only [decJinXinMacroUpdate_apply, decMacroUpdate_apply, U0, hFp_lift]
    have hP0 : (fun r' ↦ (Qbar *ᵥ F0 x m) (Sum.inl r')) = kineticProjector k p *ᵥ F0 x m := by
      ext r'; simp [Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
    rw [hP0]
  let uNext := decMacroUpdate T vel delta dt F0 Fp x
  let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
    regCollisionInv hk Q (C_tilde_inv (uNext m)))
  let Ahat := decStageA T dt k p
  let R := Ωhat_inv + Ahat
  let B := decStageRHS T vel delta dt F0 Fp x
  let Mhat := Function.uncurry (fun m ↦ M (uNext m))
  let Ctilde_hat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • C_tilde_inv (uNext m))
  let Atilde := decStageAtilde T dt d p
  let Rtilde := Ctilde_hat_inv + Atilde
  let P₁ := decBlockFirstOrder s p vel
  have hRtilde_unit : IsUnit Rtilde :=
    isUnit_decReducedOperator_of_isUnit hk hQ ((ℓ * ε) / normLambda) dt
      (fun m ↦ C_tilde_inv (uNext m)) hR
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRtdet := (Matrix.isUnit_iff_isUnit_det Rtilde).mp hRtilde_unit
  have hP₁R : P₁ * R = Rtilde * P₁ := by
    dsimp only [R, Rtilde, P₁]
    rw [Matrix.mul_add, Matrix.add_mul,
      decBlockFirstOrder_mul_regStage hk hQ ((ℓ * ε) / normLambda) (fun m ↦ C_tilde_inv (uNext m)),
      decBlockFirstOrder_mul_decStageA]
  have hP₁Rinv : P₁ * R⁻¹ = Rtilde⁻¹ * P₁ := by
    calc P₁ * R⁻¹ = (Rtilde⁻¹ * Rtilde) * (P₁ * R⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hRtdet, Matrix.one_mul]
      _ = Rtilde⁻¹ * ((P₁ * R) * R⁻¹) := by simp only [Matrix.mul_assoc, hP₁R]
      _ = Rtilde⁻¹ * P₁ := by
            rw [Matrix.mul_assoc P₁ R, Matrix.mul_nonsing_inv _ hRdet, Matrix.mul_one]
  have hP₁B : P₁ *ᵥ B = decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x := by
    dsimp only [P₁, B]
    rw [decStageRHS_def, decJinXinFirstOrderRHS_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      decBlockFirstOrder_mul_decStageA, ← Matrix.mulVec_mulVec]
    have h0 : decBlockFirstOrder s p vel *ᵥ Function.uncurry (F0 x) =
        Function.uncurry (fun m ir ↦ U0 x m (Sum.inr ir)) := by
      rw [decBlockFirstOrder_def, one_kronecker_mulVec_uncurry_jx]; ext ⟨m, ir⟩
      simp [U0, Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct]
    rw [h0]; congr 2; rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [decBlockFirstOrder_def]
    simp_rw [hFp_lift]
  have hP₁Mhat : P₁ *ᵥ Mhat =
      Function.uncurry (fun m (ir : Fin d × Fin p) ↦ flux ir.1 (uNext m) ir.2) := by
    dsimp only [P₁, Mhat]
    rw [decBlockFirstOrder_def, one_kronecker_mulVec_uncurry_jx]
    ext ⟨m, ⟨i, r⟩⟩
    simp only [Function.uncurry_apply_pair, firstOrderBlock_mulVec]
    exact congrFun ((isValidMaxwellian_iff.mp hM).2 (uNext m) i) r
  have hP₁Fnext : P₁ *ᵥ Function.uncurry Fnext =
      Ctilde_hat_inv *ᵥ (Rtilde⁻¹ *ᵥ decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x) +
        Atilde *ᵥ (Rtilde⁻¹ *ᵥ
          Function.uncurry (fun m (ir : Fin d × Fin p) ↦ flux ir.1 (uNext m) ir.2)) := by
    dsimp only [Fnext]
    rw [uncurry_decExplicitStep_eq]
    have h1 : P₁ *ᵥ (Ωhat_inv *ᵥ (R⁻¹ *ᵥ B)) =
        Ctilde_hat_inv *ᵥ (Rtilde⁻¹ *ᵥ decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x) :=
      calc P₁ *ᵥ (Ωhat_inv *ᵥ (R⁻¹ *ᵥ B))
          = (P₁ * Ωhat_inv) *ᵥ (R⁻¹ *ᵥ B) := Matrix.mulVec_mulVec _ _ _
        _ = (Ctilde_hat_inv * P₁) *ᵥ (R⁻¹ *ᵥ B) := by
              dsimp only [P₁, Ωhat_inv, Ctilde_hat_inv]
              rw [decBlockFirstOrder_mul_regStage hk hQ ((ℓ * ε) / normLambda)
                (fun m ↦ C_tilde_inv (uNext m))]
        _ = Ctilde_hat_inv *ᵥ ((P₁ * R⁻¹) *ᵥ B) := by
              rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec B P₁ R⁻¹]
        _ = Ctilde_hat_inv *ᵥ (Rtilde⁻¹ *ᵥ (P₁ *ᵥ B)) := by
              rw [hP₁Rinv, ← Matrix.mulVec_mulVec]
        _ = _ := by rw [hP₁B]
    have h2 : P₁ *ᵥ (Ahat *ᵥ (R⁻¹ *ᵥ Mhat)) =
        Atilde *ᵥ (Rtilde⁻¹ *ᵥ
          Function.uncurry (fun m (ir : Fin d × Fin p) ↦ flux ir.1 (uNext m) ir.2)) :=
      calc P₁ *ᵥ (Ahat *ᵥ (R⁻¹ *ᵥ Mhat))
          = (P₁ * Ahat) *ᵥ (R⁻¹ *ᵥ Mhat) := Matrix.mulVec_mulVec _ _ _
        _ = (Atilde * P₁) *ᵥ (R⁻¹ *ᵥ Mhat) := by
              dsimp only [P₁, Ahat, Atilde]; rw [decBlockFirstOrder_mul_decStageA]
        _ = Atilde *ᵥ ((P₁ * R⁻¹) *ᵥ Mhat) := by
              rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec Mhat P₁ R⁻¹]
        _ = Atilde *ᵥ (Rtilde⁻¹ *ᵥ (P₁ *ᵥ Mhat)) := by
              rw [hP₁Rinv, ← Matrix.mulVec_mulVec]
        _ = _ := by rw [hP₁Mhat]
    change P₁ *ᵥ (Ωhat_inv *ᵥ (R⁻¹ *ᵥ B) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat)) = _
    rw [Matrix.mulVec_add, h1, h2]
  have hMacro : ∀ m : Fin s, kineticProjector k p *ᵥ Fnext m = uNext m := fun m ↦
    decExplicitStep_macro_eq_reg hk hQ C_tilde_inv (isValidMaxwellian_iff.mp hM).1 F0 Fp x hR m
  have hRegAll := decBlockHighMoment_mulVec_decExplicitStep_reg hk hQ C_tilde_inv hHM F0 Fp x hR
  have hReg : ∀ m : Fin s, H *ᵥ Fnext m = 0 := fun m ↦ by
    have h1 := hRegAll
    rw [decBlockHighMoment_def, one_kronecker_mulVec_uncurry_jx] at h1
    ext lr; exact congrFun h1 (m, lr)
  have hQbar : ∀ m : Fin s, Qbar *ᵥ Fnext m = Unext m := fun m ↦ by
    have hUn : Unext m = Sum.elim (uNext m)
        (Function.curry (Ctilde_hat_inv *ᵥ
            (Rtilde⁻¹ *ᵥ decJinXinFirstOrderRHS T vel delta QbarPlus dt U0 Up x) +
          Atilde *ᵥ (Rtilde⁻¹ *ᵥ
            Function.uncurry (fun j (ir : Fin d × Fin p) ↦ flux ir.1 (uNext j) ir.2))) m) := by
      dsimp only [Unext]
      rw [decJinXinExplicitStep_apply, huEq]
    rw [hUn]; ext row; rcases row with r | ir
    · simp only [Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.fromRows_apply_inl, Sum.elim_inl]
      exact congrFun (hMacro m) r
    · have hP₁m := congrFun hP₁Fnext (m, ir)
      dsimp only [P₁] at hP₁m
      rw [decBlockFirstOrder_def, one_kronecker_mulVec_uncurry_jx,
        Function.uncurry_apply_pair] at hP₁m
      simp only [Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.fromRows_apply_inr, Sum.elim_inr, Function.curry_apply]
      rw [← hP₁m]; rfl
  refine ⟨hQbar, fun m ↦ ?_⟩
  rw [← hQbar m]; exact dist_eq_reducedMomentsPinv_mulVec hk hQ (hReg m)

/-- Full multi-iteration DeC equivalence (`main.tex:1292-1321`): iterating `decExplicitStep` from
a regularized field `Fn` (`∀ x, ℍ Fn(x) = 0`) is identically equivalent across every iteration
`q : ℕ` to iterating `decJinXinExplicitStep` from `Un = Q̄ Fn`. -/
theorem decJinXin_iterated_equiv
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} (hdt : dt ≠ 0) (hA : IsUnit T.matrix)
    (Fn : X → Fin k × Fin p → ℝ) (hRegFn : ∀ x : X, H *ᵥ Fn x = 0)
    (hRtilde : ∀ (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X),
      let uNext := decJinXinMacroUpdate T vel delta (reducedMomentsPinv hk (momentsMatrix vel H))
        dt U0 Up x
      IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • C_tilde_inv (uNext m)) +
        decStageAtilde T dt d p)) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let FhatSeq : ℕ → X → Fin s → Fin k × Fin p → ℝ := Nat.rec
      (constStageField Fn)
      (fun _ Fp ↦ decExplicitStep T vel delta (fun u ↦ regCollisionInv hk Q (C_tilde_inv u))
        normLambda ℓ ε dt M (constStageField Fn) Fp)
    let U0 : X → Fin s → ReducedMomentRow d p → ℝ := fun x _ ↦ Qbar *ᵥ Fn x
    let UhatSeq : ℕ → X → Fin s → ReducedMomentRow d p → ℝ := Nat.rec
      U0
      (fun _ Up ↦ decJinXinExplicitStep T vel delta flux QbarPlus C_tilde_inv normLambda ℓ ε dt
        U0 Up)
    ∀ q : ℕ, ∀ x : X, ∀ m : Fin s,
      H *ᵥ FhatSeq q x m = 0 ∧ Qbar *ᵥ FhatSeq q x m = UhatSeq q x m ∧
        FhatSeq q x m = QbarPlus *ᵥ UhatSeq q x m := by
  intro Q Qbar QbarPlus FhatSeq U0 UhatSeq q
  induction q with
  | zero =>
    intro x m
    dsimp only [FhatSeq, UhatSeq, U0]
    change H *ᵥ constStageField Fn x m = 0 ∧
      Qbar *ᵥ constStageField Fn x m = Qbar *ᵥ Fn x ∧
      constStageField Fn x m = QbarPlus *ᵥ (Qbar *ᵥ Fn x)
    rw [constStageField_apply]
    exact ⟨hRegFn x, rfl, dist_eq_reducedMomentsPinv_mulVec hk hQ (hRegFn x)⟩
  | succ q ih =>
    intro x m
    have hRegFp : ∀ y m', H *ᵥ FhatSeq q y m' = 0 := fun y m' ↦ (ih y m').1
    have hFp_lift : ∀ y m', QbarPlus *ᵥ UhatSeq q y m' = FhatSeq q y m' := fun y m' ↦
      (ih y m').2.2.symm
    have hUp_eq : (fun y m' ↦ Qbar *ᵥ FhatSeq q y m') = UhatSeq q := by
      funext y m'; exact (ih y m').2.1
    have hU0_eq : (fun y m' ↦ Qbar *ᵥ constStageField Fn y m') = U0 := by
      funext y m'; rw [constStageField_apply]
    have huEq : decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x =
        decJinXinMacroUpdate T vel delta QbarPlus dt U0 (UhatSeq q) x := by
      ext j r; simp only [decMacroUpdate_apply, decJinXinMacroUpdate_apply, hFp_lift]
      have hP0 : kineticProjector k p *ᵥ constStageField Fn x j =
          fun r' ↦ U0 x j (Sum.inl r') := by
        ext r'; simp [U0, Qbar, reducedMomentsMatrix_def, Matrix.mulVec, dotProduct,
          constStageField_apply]
      rw [hP0]
    have hR : IsUnit (stageBlockDiag (fun m' ↦ ((ℓ * ε) / normLambda) •
        regCollisionInv hk Q (C_tilde_inv
          (decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x m'))) +
        decStageA T dt k p) := by
      rw [huEq]
      exact isUnit_decExplicitOperator_of_isUnit_reduced hk hQ hdt hA
        (fun m' ↦ C_tilde_inv (decJinXinMacroUpdate T vel delta QbarPlus dt U0 (UhatSeq q) x m'))
        (hRtilde U0 (UhatSeq q) x)
    have hStep := decExplicitStep_reg_eq_jinXin hk hQ hM hHM C_tilde_inv
      (constStageField Fn) (FhatSeq q) hRegFp x hR
    dsimp only at hStep
    rw [hU0_eq, hUp_eq] at hStep
    have hRegAll := decBlockHighMoment_mulVec_decExplicitStep_reg hk hQ C_tilde_inv hHM
      (constStageField Fn) (FhatSeq q) x hR
    have hRegNext : H *ᵥ FhatSeq (q + 1) x m = 0 := by
      have h1 := hRegAll
      rw [decBlockHighMoment_def, one_kronecker_mulVec_uncurry_jx] at h1
      ext lr; exact congrFun h1 (m, lr)
    exact ⟨hRegNext, hStep.1 m, hStep.2 m⟩

/-- Two-stage Lobatto IIIC stage-out update in Jin--Xin form (`main.tex:1321`): for the 2-stage
order-2 Lobatto IIIC tableau, the final stage `Û^{(q)}_1` recovers both the full kinetic final
stage `F̂^{(q)}_1 = Q̄⁺ Û^{(q)}_1` and the stiffly accurate RK `stageOut`. -/
theorem lobattoIIICTwo_decJinXin_stageOut
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} (hdt : dt ≠ 0)
    (Fn : X → Fin k × Fin p → ℝ) (hRegFn : ∀ x : X, H *ᵥ Fn x = 0)
    (hRtilde : ∀ (U0 Up : X → Fin 2 → ReducedMomentRow d p → ℝ) (x : X),
      let uNext := decJinXinMacroUpdate ButcherTableau.lobattoIIICTwoTableau vel delta
        (reducedMomentsPinv hk (momentsMatrix vel H)) dt U0 Up x
      IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • C_tilde_inv (uNext m)) +
        decStageAtilde ButcherTableau.lobattoIIICTwoTableau dt d p))
    (q : ℕ) (x : X) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let FhatSeq : ℕ → X → Fin 2 → Fin k × Fin p → ℝ := Nat.rec
      (constStageField Fn)
      (fun _ Fp ↦ decExplicitStep ButcherTableau.lobattoIIICTwoTableau vel delta
        (fun u ↦ regCollisionInv hk Q (C_tilde_inv u)) normLambda ℓ ε dt M
        (constStageField Fn) Fp)
    let U0 : X → Fin 2 → ReducedMomentRow d p → ℝ := fun y _ ↦ Qbar *ᵥ Fn y
    let UhatSeq : ℕ → X → Fin 2 → ReducedMomentRow d p → ℝ := Nat.rec
      U0
      (fun _ Up ↦ decJinXinExplicitStep ButcherTableau.lobattoIIICTwoTableau vel delta flux
        QbarPlus C_tilde_inv normLambda ℓ ε dt U0 Up)
    FhatSeq q x 1 = QbarPlus *ᵥ UhatSeq q x 1 ∧
      Qbar *ᵥ FhatSeq q x 1 = UhatSeq q x 1 ∧
      ButcherTableau.lobattoIIICTwoTableau.IsStifflyAccurate := by
  have heq := decJinXin_iterated_equiv hk hQ hM hHM C_tilde_inv hdt
    ButcherTableau.isUnit_lobattoIIICTwoTableau_matrix Fn hRegFn hRtilde q x 1
  exact ⟨heq.2.2, heq.2.1, ButcherTableau.lobattoIIICTwoTableau_isStifflyAccurate⟩

/-- Three-stage fourth-order Lobatto IIIC Jin--Xin stage-out correspondence (`main.tex:1321`). -/
theorem lobattoIIICThree_decJinXin_stageOut
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : IsValidMaxwellian vel flux M)
    (hHM : ∀ u : Fin p → ℝ, H *ᵥ M u = 0)
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} (hdt : dt ≠ 0)
    (Fn : X → Fin k × Fin p → ℝ) (hRegFn : ∀ x : X, H *ᵥ Fn x = 0)
    (hRtilde : ∀ (U0 Up : X → Fin 3 → ReducedMomentRow d p → ℝ) (x : X),
      let uNext := decJinXinMacroUpdate ButcherTableau.lobattoIIICThreeTableau vel delta
        (reducedMomentsPinv hk (momentsMatrix vel H)) dt U0 Up x
      IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • C_tilde_inv (uNext m)) +
        decStageAtilde ButcherTableau.lobattoIIICThreeTableau dt d p))
    (q : ℕ) (x : X) :
    let Q := momentsMatrix vel H
    let Qbar := reducedMomentsMatrix p vel
    let QbarPlus := reducedMomentsPinv hk Q
    let FhatSeq : ℕ → X → Fin 3 → Fin k × Fin p → ℝ := Nat.rec
      (constStageField Fn)
      (fun _ Fp ↦ decExplicitStep ButcherTableau.lobattoIIICThreeTableau vel delta
        (fun u ↦ regCollisionInv hk Q (C_tilde_inv u)) normLambda ℓ ε dt M
        (constStageField Fn) Fp)
    let U0 : X → Fin 3 → ReducedMomentRow d p → ℝ := fun y _ ↦ Qbar *ᵥ Fn y
    let UhatSeq : ℕ → X → Fin 3 → ReducedMomentRow d p → ℝ := Nat.rec
      U0
      (fun _ Up ↦ decJinXinExplicitStep ButcherTableau.lobattoIIICThreeTableau vel delta flux
        QbarPlus C_tilde_inv normLambda ℓ ε dt U0 Up)
    FhatSeq q x 2 = QbarPlus *ᵥ UhatSeq q x 2 ∧
      Qbar *ᵥ FhatSeq q x 2 = UhatSeq q x 2 ∧
      ButcherTableau.lobattoIIICThreeTableau.IsStifflyAccurate := by
  have heq := decJinXin_iterated_equiv hk hQ hM hHM C_tilde_inv hdt
    ButcherTableau.isUnit_lobattoIIICThreeTableau_matrix Fn hRegFn hRtilde q x 2
  exact ⟨heq.2.2, heq.2.1, ButcherTableau.lobattoIIICThreeTableau_isStifflyAccurate⟩

end Thms45

end JinXinDeC

/-! ### 3. Remarks 4 and 5 (`main.tex:1324-1331`) -/

section Remarks4And5

/-- Upwind finite-difference stencil `δ_x¹ F` associated with kinetic velocities `v : Fin k → ℝ`
on a uniform 1D grid (`Δx = dx`): backward difference for `0 ≤ v w`, forward difference for
`v w < 0`. -/
noncomputable def upwindVelDiff1D {k p : ℕ} (v : Fin k → ℝ) (dx : ℝ)
    (F : ℤ → (Fin k × Fin p → ℝ)) (j : ℤ) : Fin k × Fin p → ℝ :=
  fun ⟨w, r⟩ ↦ if 0 ≤ v w then (F j (w, r) - F (j - 1) (w, r)) / dx
    else (F (j + 1) (w, r) - F j (w, r)) / dx

lemma upwindVelDiff1D_def {k p : ℕ} (v : Fin k → ℝ) (dx : ℝ) (F : ℤ → (Fin k × Fin p → ℝ))
    (j : ℤ) :
    upwindVelDiff1D v dx F j = fun ⟨w, r⟩ ↦
      if 0 ≤ v w then (F j (w, r) - F (j - 1) (w, r)) / dx
      else (F (j + 1) (w, r) - F j (w, r)) / dx := by rfl

@[simp, grind =]
lemma upwindVelDiff1D_apply {k p : ℕ} (v : Fin k → ℝ) (dx : ℝ) (F : ℤ → (Fin k × Fin p → ℝ))
    (j : ℤ) (w : Fin k) (r : Fin p) :
    upwindVelDiff1D v dx F j (w, r) =
      if 0 ≤ v w then (F j (w, r) - F (j - 1) (w, r)) / dx
      else (F (j + 1) (w, r) - F j (w, r)) / dx := by rfl

/-- Remark 4 (, `main.tex:1324-1327`): applying the wave-dependent
upwind operator `δ_x¹` to `Q̄⁺ U` breaks regularization (`ℍ δ_x¹ (Q̄⁺ U) ≠ 0`), so `δ_x¹ (Q̄⁺ U)`
does not lie in `range Q̄⁺` and cannot equal `Q̄⁺ (D_U)` for any discrete gradient `D_U` applied
directly to `U`. -/
theorem rk4_upwind_not_in_range_reducedMomentsPinv {a : ℝ} (ha : 0 < a) :
    let U : ℤ → ReducedMomentRow 2 1 → ℝ := fun j row ↦ match row with
      | Sum.inl _ => (j : ℝ) ^ 2
      | Sum.inr _ => 0
    let D := upwindVelDiff1D (d2q4Vel a 0) 1 (fun j ↦ d2q4ReducedPinv a 1 *ᵥ U j) 0
    d2q4H 1 *ᵥ D ≠ 0 ∧ ∀ DU : ReducedMomentRow 2 1 → ℝ, D ≠ d2q4ReducedPinv a 1 *ᵥ DU := by
  intro U D
  have hH_ne : d2q4H 1 *ᵥ D ≠ 0 := by
    intro h0
    have hrow := congrFun h0 (0, 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_one, d2q4H_apply, ↓reduceIte, D, upwindVelDiff1D_apply, d2q4Vel_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      d2q4ReducedPinv_apply, U, Pi.zero_apply] at hrow
    have hneg : ¬ (0 ≤ -a) := not_le.mpr (neg_neg_of_pos ha)
    simp [hneg, ha.le] at hrow
  refine ⟨hH_ne, fun DU hEq ↦ hH_ne ?_⟩
  rw [hEq, Matrix.mulVec_mulVec]
  have h0 : d2q4H 1 * d2q4ReducedPinv a 1 = 0 := by
    rw [← reducedMomentsPinv_d2q4 ha.ne' 1, d2q4MomentsMatrix_def]
    exact highMoment_mul_reducedMomentsPinv (by omega : 1 + 2 + 1 = 4) (by
      rw [← d2q4MomentsMatrix_def]; exact isInvertibleMomentsMatrix_d2q4 ha.ne' 1)
  rw [h0, Matrix.zero_mulVec]

private lemma not_simultaneously_diagonalizable_of_not_commute {n : Type*} [Fintype n]
    [DecidableEq n] {A₁ A₂ : Matrix n n ℝ} (hnc : A₁ * A₂ ≠ A₂ * A₁) :
    ¬ ∃ (P : Matrix n n ℝ) (D₁ D₂ : n → ℝ), IsUnit P ∧
      A₁ = P * Matrix.diagonal D₁ * P⁻¹ ∧ A₂ = P * Matrix.diagonal D₂ * P⁻¹ := by
  rintro ⟨P, D₁, D₂, hP, rfl, rfl⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hcomm : Matrix.diagonal D₁ * Matrix.diagonal D₂ =
      Matrix.diagonal D₂ * Matrix.diagonal D₁ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm (D₁ i) (D₂ i)
  refine hnc ?_
  calc (P * Matrix.diagonal D₁ * P⁻¹) * (P * Matrix.diagonal D₂ * P⁻¹)
      = P * Matrix.diagonal D₁ * (P⁻¹ * P) * Matrix.diagonal D₂ * P⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal D₁ * Matrix.diagonal D₂) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal D₂ * Matrix.diagonal D₁) * P⁻¹ := by rw [hcomm]
    _ = P * Matrix.diagonal D₂ * (P⁻¹ * P) * Matrix.diagonal D₁ * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (P * Matrix.diagonal D₂ * P⁻¹) * (P * Matrix.diagonal D₁ * P⁻¹) := by
          simp only [Matrix.mul_assoc]

/-- Remark 5 (`main.tex:1329-1331`): the `D2Q4` Jin--Xin transport matrices `A₁` and `A₂` do not
commute whenever `a ≠ 0` and `0 < p`. -/
theorem rk5_d2q4_advMatrices_not_commute {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : 0 < p) :
    let A := jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p)
    A 0 * A 1 ≠ A 1 * A 0 := by
  intro A hcomm
  let e := redRowEquiv p
  have hR : (A 0).reindex e e * (A 1).reindex e e =
      (A 1).reindex e e * (A 0).reindex e e := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm _,
      hcomm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _]
  rw [jinXinAdvMatrix_d2q4_zero ha p, jinXinAdvMatrix_d2q4_one ha p,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hR
  have hentry := congrFun (congrFun hR (1, ⟨0, hp⟩)) (2, ⟨0, hp⟩)
  simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero] at hentry
  exact pow_ne_zero 2 ha (by linarith only [hentry])

/-- Remark 5 (`main.tex:1329-1331`): `A₁` and `A₂` of the `D2Q4` Jin--Xin system are not
simultaneously diagonalizable whenever `a ≠ 0` and `0 < p`. -/
theorem rk5_d2q4_not_simultaneously_diagonalizable {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : 0 < p) :
    let A := jinXinAdvMatrix p (d2q4Vel a) (d2q4ReducedPinv a p)
    ¬ ∃ (P : Matrix (ReducedMomentRow 2 p) (ReducedMomentRow 2 p) ℝ)
        (D₁ D₂ : ReducedMomentRow 2 p → ℝ), IsUnit P ∧
        A 0 = P * Matrix.diagonal D₁ * P⁻¹ ∧ A 1 = P * Matrix.diagonal D₂ * P⁻¹ :=
  not_simultaneously_diagonalizable_of_not_commute (rk5_d2q4_advMatrices_not_commute ha hp)

/-- Remark 5 (`main.tex:1329-1331`): the `D2Q8` Jin--Xin transport matrices `A₁` and `A₂` do not
commute whenever `a ≠ 0` and `0 < p`. -/
theorem rk5_d2q8_advMatrices_not_commute {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : 0 < p) :
    let A := jinXinAdvMatrix p (d2q8Vel a) (d2q8ReducedPinv a p)
    A 0 * A 1 ≠ A 1 * A 0 := by
  intro A hcomm
  let e := redRowEquiv p
  have hR : (A 0).reindex e e * (A 1).reindex e e =
      (A 1).reindex e e * (A 0).reindex e e := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm _,
      hcomm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _]
  rw [jinXinAdvMatrix_d2q8_zero ha p, jinXinAdvMatrix_d2q8_one ha p,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hR
  have hentry := congrFun (congrFun hR (1, ⟨0, hp⟩)) (2, ⟨0, hp⟩)
  simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero] at hentry
  exact pow_ne_zero 2 ha (by linarith only [hentry])

/-- Remark 5 (`main.tex:1329-1331`): `A₁` and `A₂` of the `D2Q8` Jin--Xin system are not
simultaneously diagonalizable whenever `a ≠ 0` and `0 < p`. -/
theorem rk5_d2q8_not_simultaneously_diagonalizable {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : 0 < p) :
    let A := jinXinAdvMatrix p (d2q8Vel a) (d2q8ReducedPinv a p)
    ¬ ∃ (P : Matrix (ReducedMomentRow 2 p) (ReducedMomentRow 2 p) ℝ)
        (D₁ D₂ : ReducedMomentRow 2 p → ℝ), IsUnit P ∧
        A 0 = P * Matrix.diagonal D₁ * P⁻¹ ∧ A 1 = P * Matrix.diagonal D₂ * P⁻¹ :=
  not_simultaneously_diagonalizable_of_not_commute (rk5_d2q8_advMatrices_not_commute ha hp)

end Remarks4And5

/-! ### 4. Section 5.1 Eq. (72) Zero-Diffusion Reduction (`main.tex:1546-1555`) -/

section ZeroDiffusionReduction

/-- Section 5.1 (`main.tex:1546`): in the zero-diffusion case `C̃⁻¹ = 0`, the first-order
Jin--Xin IMEX step projects fluxes instantaneously onto `v_{n+1} = f(u_{n+1})`. -/
theorem firstOrderJinXinStep_zero_diff {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (normLambda ℓ ε dt : ℝ) (Un : X → ReducedMomentRow d p → ℝ) (x : X) :
    let u1 := firstOrderJinXinMacro vel delta QbarPlus dt Un x
    firstOrderJinXinStep vel delta flux QbarPlus (fun _ ↦ 0) normLambda ℓ ε dt Un x =
      Sum.elim u1 (fun ir : Fin d × Fin p ↦ flux ir.1 u1 ir.2) := by
  simp [firstOrderJinXinStep_apply]

/-- Section 5.1 Eq. (72) (`main.tex:1546-1555`): when `C̃⁻¹ = 0`, `dt ≠ 0`, and `IsUnit T.matrix`,
`Ĉ_{(p+1)}⁻¹ = 0` and the DeC Jin--Xin flux update reduces to
`v̂^{(p+1)}_m = f(û^{(p+1)}_m)`. -/
theorem decJinXinExplicitStep_zero_diff {d k p s : ℕ} {X : Type*}
    {T : ButcherTableau s} (vel : Fin d → Fin k → ℝ)
    (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (QbarPlus : Matrix (Fin k × Fin p) (ReducedMomentRow d p) ℝ)
    (normLambda ℓ ε dt : ℝ) (hdt : dt ≠ 0) (hA : IsUnit T.matrix)
    (U0 Up : X → Fin s → ReducedMomentRow d p → ℝ) (x : X) (m : Fin s) :
    let uNext := decJinXinMacroUpdate T vel delta QbarPlus dt U0 Up x
    decJinXinExplicitStep T vel delta flux QbarPlus (fun _ ↦ 0) normLambda ℓ ε dt U0 Up x m =
      Sum.elim (uNext m) (fun ir : Fin d × Fin p ↦ flux ir.1 (uNext m) ir.2) := by
  intro uNext
  have hC0 : stageBlockDiag (fun j : Fin s ↦ ((ℓ * ε) / normLambda) •
      (0 : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)) = 0 := by
    ext ⟨i, r⟩ ⟨j, c⟩; by_cases hij : i = j <;> simp [hij]
  have hAt_unit : IsUnit (decStageAtilde T dt d p) := isUnit_decStageAtilde_of_isUnit hdt hA d p
  have hAt_det := (Matrix.isUnit_iff_isUnit_det _).mp hAt_unit
  rw [decJinXinExplicitStep_apply]
  dsimp only
  rw [hC0, Matrix.zero_mulVec, zero_add, zero_add, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hAt_det, Matrix.one_mulVec]
  rfl

/-- Calibrated inverse collision block `C̃⁻¹ = (‖Λ‖ / (ε ℓ)) D(u) (J_Λ - J_f)⁻¹` from Eq. (38)
(`main.tex:726`). -/
noncomputable def calibratedCtildeInv {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (normLambda ℓ ε : ℝ) (Jinv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ :=
  (normLambda / (ε * ℓ)) • (blockDiffusionMatrix sys u * Jinv)

lemma calibratedCtildeInv_def {d p : ℕ} (sys : ConvectionDiffusionSystem d p)
    (normLambda ℓ ε : ℝ) (Jinv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) :
    calibratedCtildeInv sys normLambda ℓ ε Jinv u =
      (normLambda / (ε * ℓ)) • (blockDiffusionMatrix sys u * Jinv) := by rfl

/-- Calibration identity (Eq. (38)): `calibratedCtildeInv` satisfies
`(ε * ℓ / ‖Λ‖) • (C̃⁻¹ * (J_Λ - J_f)) = D(u)` when `J_Λ - J_f` is invertible. -/
theorem calibratedCtildeInv_eq_diffusion {d k p : ℕ} (sys : ConvectionDiffusionSystem d p)
    {vel : Fin d → Fin k → ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    {normLambda ℓ ε : ℝ} (hε : ε ≠ 0) (hℓ : ℓ ≠ 0) (hΛ : normLambda ≠ 0)
    {u : Fin p → ℝ} (hJ : IsUnit (jVelMatrix vel M u - jFluxMatrix sys.flux u)) :
    (ε * ℓ / normLambda) • (calibratedCtildeInv sys normLambda ℓ ε
        (jVelMatrix vel M u - jFluxMatrix sys.flux u)⁻¹ u *
      (jVelMatrix vel M u - jFluxMatrix sys.flux u)) = blockDiffusionMatrix sys u :=
  (collisionInv_calibration_iff _ (blockDiffusionMatrix sys u) hε hℓ hΛ hJ).mpr rfl

/-- Specialization to the scalar ADE system (`adeSystem c₁ c₂ 0`, `main.tex:1454`): zero
diffusion yields `calibratedCtildeInv = 0`. -/
theorem calibratedCtildeInv_adeSystem_zero (c₁ c₂ normLambda ℓ ε : ℝ)
    (Jinv : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) (u : Fin 1 → ℝ) :
    calibratedCtildeInv (adeSystem c₁ c₂ 0) normLambda ℓ ε Jinv u = 0 := by
  rw [calibratedCtildeInv_def]
  have hD : blockDiffusionMatrix (adeSystem c₁ c₂ 0) u = 0 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [blockDiffusionMatrix_apply, adeSystem_diff_apply]
  rw [hD, Matrix.zero_mul, smul_zero]

end ZeroDiffusionReduction

end Papers.arxiv_2312_16323

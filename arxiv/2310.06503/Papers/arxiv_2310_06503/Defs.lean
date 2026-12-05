module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Hirota.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Functional Separation of Sinh-Gordon Type Equations

Core parameter predicates, planar wave/Laplace PDE definitions, generalized sinh-Gordon /
sine-Gordon PDE specializations, and functional-separation predicates for
G. Polychrou, *Functional separation solutions of the Sinh-Gordon type equations*
(`arXiv:2310.06503v4`, `Functionally_separation.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_06503.IsUnitImag`, `Papers.arxiv_2310_06503.unitImagSign`:
  unified parameter predicate `z ∈ {1, i} ⊂ ℂ` and associated real square `unitImagSign z ∈ {1, -1}`
  satisfying `(unitImagSign z : ℂ) = z ^ 2`.
* `Papers.arxiv_2310_06503.boxOp`: unified wave/Laplace operator `□_δ = ∂_x^2 - δ^2 ∂_y^2`.
* `Papers.arxiv_2310_06503.IsNonlinearWaveSol`: general functional-separation PDE
  `w_xx - δ^2 w_yy = Q(w)` (`\label{Q}`, `Functionally_separation.tex:67–70`).
* `Papers.arxiv_2310_06503.IsGenSinhGordonSol` and the four table equivalences
  `isGenSinhGordonSol_one_one_iff`, `isGenSinhGordonSol_one_I_iff`,
  `isGenSinhGordonSol_I_one_iff`, `isGenSinhGordonSol_I_I_iff`: the generalized sinh-Gordon
  equation `□_δ w = (2 a / κ) sinh(2 κ w)` (`\label{GShGordon}`, lines 88–111) and its four real
  hyperbolic/elliptic sinh-Gordon and sine-Gordon specializations.
* `Papers.arxiv_2310_06503.funcSepProfile`, `Papers.arxiv_2310_06503.IsFuncSepAdditive`,
  `Papers.arxiv_2310_06503.IsFuncSepCompatible`: additive functional separation
  `f(w(x, y)) = A(x) + B(y)` and mixed-partial compatibility `w_xy = F(w) w_x w_y` with
  `F = -f'' / f'` (Definition 1, lines 74–84).

## Source correspondence

* `Functionally_separation.tex` (`arXiv:2310.06503v4`):
  * `\label{Q}` (lines 67–71): `boxOp`, `IsNonlinearWaveSol`, `isNonlinearWaveSol_one_iff`,
    `isNonlinearWaveSol_I_iff`.
  * Definition 1 (lines 74–84): `funcSepProfile`, `IsFuncSepAdditive`, `IsFuncSepCompatible`.
  * `\label{GShGordon}` & table (lines 88–111): `IsUnitImag`, `unitImagSign`, `IsGenSinhGordonSol`,
    `isGenSinhGordonSol_one_one_iff`, `isGenSinhGordonSol_one_I_iff`,
    `isGenSinhGordonSol_I_one_iff`, `isGenSinhGordonSol_I_I_iff`,
    `isGenSinhGordonSol_iff_isNonlinearWaveSol`.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Unified `{1, i}` Parameter Calculus -/

/-- Membership in the unified parameter set `{1, i} ⊂ ℂ` (`δ, κ ∈ {1, i}`). -/
def IsUnitImag (z : ℂ) : Prop :=
  z = 1 ∨ z = Complex.I

/-- Definitional unfolding of `IsUnitImag`. -/
theorem isUnitImag_def (z : ℂ) : IsUnitImag z ↔ z = 1 ∨ z = Complex.I := by
  rfl

@[simp, grind =]
theorem isUnitImag_iff (z : ℂ) : IsUnitImag z ↔ z = 1 ∨ z = Complex.I := by
  rfl

theorem isUnitImag_one : IsUnitImag 1 := Or.inl rfl

theorem isUnitImag_I : IsUnitImag Complex.I := Or.inr rfl

/-- Real sign `(z ^ 2).re` associated to `z ∈ {1, i}`, taking value `1` at `1` and `-1` at `i`. -/
def unitImagSign (z : ℂ) : ℝ :=
  (z ^ 2).re

/-- Definitional unfolding of `unitImagSign`. -/
theorem unitImagSign_def (z : ℂ) : unitImagSign z = (z ^ 2).re := by
  rfl

@[simp, grind =]
theorem unitImagSign_one : unitImagSign 1 = 1 := by
  simp [unitImagSign_def]

@[simp, grind =]
theorem unitImagSign_I : unitImagSign Complex.I = -1 := by
  simp [unitImagSign_def]

/-- Every `z ∈ {1, i}` is nonzero. -/
theorem IsUnitImag.ne_zero {z : ℂ} (hz : IsUnitImag z) : z ≠ 0 := by
  rcases hz with rfl | rfl
  · exact one_ne_zero
  · exact Complex.I_ne_zero

/-- If `z ∈ {1, i}`, then `z ^ 2 = 1` or `z ^ 2 = -1`. -/
theorem IsUnitImag.sq_eq_one_or_neg_one {z : ℂ} (hz : IsUnitImag z) :
    z ^ 2 = 1 ∨ z ^ 2 = -1 := by
  rcases hz with rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inr Complex.I_sq

/-- If `z ∈ {1, i}`, then `z ^ 4 = 1`. -/
theorem IsUnitImag.pow_four {z : ℂ} (hz : IsUnitImag z) : z ^ 4 = 1 := by
  rcases hz with rfl | rfl
  · norm_num
  · calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num

/-- If `z ∈ {1, i}`, then `(z ^ 2) ^ 2 = 1`. -/
theorem IsUnitImag.sq_sq {z : ℂ} (hz : IsUnitImag z) : (z ^ 2) ^ 2 = 1 := by
  simpa [← pow_mul] using hz.pow_four

/-- If `z ∈ {1, i}`, then `(unitImagSign z : ℂ) = z ^ 2`. -/
theorem IsUnitImag.coe_unitImagSign {z : ℂ} (hz : IsUnitImag z) :
    (unitImagSign z : ℂ) = z ^ 2 := by
  rcases hz with rfl | rfl <;> simp

/-- If `z ∈ {1, i}`, then `unitImagSign z = 1` or `unitImagSign z = -1`. -/
theorem IsUnitImag.unitImagSign_eq {z : ℂ} (hz : IsUnitImag z) :
    unitImagSign z = 1 ∨ unitImagSign z = -1 := by
  rcases hz with rfl | rfl
  · exact Or.inl unitImagSign_one
  · exact Or.inr unitImagSign_I

/-- If `z ∈ {1, i}`, then `unitImagSign z ^ 2 = 1`. -/
theorem IsUnitImag.unitImagSign_sq {z : ℂ} (hz : IsUnitImag z) :
    unitImagSign z ^ 2 = 1 := by
  rcases hz.unitImagSign_eq with h | h <;> rw [h] <;> norm_num

/-- If `z ∈ {1, i}`, then `unitImagSign z ≠ 0`. -/
theorem IsUnitImag.unitImagSign_ne_zero {z : ℂ} (hz : IsUnitImag z) :
    unitImagSign z ≠ 0 := by
  rcases hz.unitImagSign_eq with h | h <;> rw [h] <;> norm_num

/-! ### 2. Wave/Laplace Operator and General Nonlinear PDE `\label{Q}` -/

/-- Planar wave/Laplace operator `□_δ u = u_xx - δ^2 u_yy` (`Functionally_separation.tex:68, 94`),
coinciding with the wave operator `u_xx - u_yy` at `δ = 1` and the Laplace operator
`u_xx + u_yy` at `δ = i`. -/
noncomputable def boxOp (δ : ℂ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedPartialFst 2 u p - unitImagSign δ * iteratedPartialSnd 2 u p

/-- Definitional unfolding of `boxOp`. -/
theorem boxOp_def (δ : ℂ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boxOp δ u p = iteratedPartialFst 2 u p - unitImagSign δ * iteratedPartialSnd 2 u p := by
  rfl

@[simp, grind =]
theorem boxOp_apply (δ : ℂ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boxOp δ u p = iteratedPartialFst 2 u p - unitImagSign δ * iteratedPartialSnd 2 u p := by
  rfl

theorem boxOp_one (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boxOp 1 u p = iteratedPartialFst 2 u p - iteratedPartialSnd 2 u p := by
  simp

theorem boxOp_I (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boxOp Complex.I u p = iteratedPartialFst 2 u p + iteratedPartialSnd 2 u p := by
  simp

/-- **General nonlinear wave/Laplace PDE solution** on an open planar domain `Ω ⊆ ℝ × ℝ`
(equation `\label{Q}`, `Functionally_separation.tex:67–70`): `w` is `C^2` on `Ω` and satisfies
`w_xx - δ^2 w_yy = Q(w)` everywhere on `Ω`. -/
def IsNonlinearWaveSol (Ω : Set (ℝ × ℝ)) (δ : ℂ) (Q : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ∀ p ∈ Ω, boxOp δ w p = Q (w p)

/-- Definitional unfolding of `IsNonlinearWaveSol`. -/
theorem isNonlinearWaveSol_def (Ω : Set (ℝ × ℝ)) (δ : ℂ) (Q : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsNonlinearWaveSol Ω δ Q w ↔ ContDiffOn ℝ 2 w Ω ∧ ∀ p ∈ Ω, boxOp δ w p = Q (w p) := by
  rfl

@[simp, grind =]
theorem isNonlinearWaveSol_iff (Ω : Set (ℝ × ℝ)) (δ : ℂ) (Q : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsNonlinearWaveSol Ω δ Q w ↔ ContDiffOn ℝ 2 w Ω ∧ ∀ p ∈ Ω, boxOp δ w p = Q (w p) := by
  rfl

/-- Restriction of `IsNonlinearWaveSol` to a smaller planar domain `Ω' ⊆ Ω`. -/
theorem IsNonlinearWaveSol.mono {Ω Ω' : Set (ℝ × ℝ)} {δ : ℂ} {Q : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hw : IsNonlinearWaveSol Ω δ Q w) (hsub : Ω' ⊆ Ω) : IsNonlinearWaveSol Ω' δ Q w :=
  ⟨hw.1.mono hsub, fun p hp ↦ hw.2 p (hsub hp)⟩

/-- Hyperbolic specialization `δ = 1` of `IsNonlinearWaveSol`: `w_xx - w_yy = Q(w)`. -/
theorem isNonlinearWaveSol_one_iff (Ω : Set (ℝ × ℝ)) (Q : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsNonlinearWaveSol Ω 1 Q w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, iteratedPartialFst 2 w p - iteratedPartialSnd 2 w p = Q (w p) := by
  simp [isNonlinearWaveSol_iff]

/-- Elliptic specialization `δ = i` of `IsNonlinearWaveSol`: `w_xx + w_yy = Q(w)`. -/
theorem isNonlinearWaveSol_I_iff (Ω : Set (ℝ × ℝ)) (Q : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsNonlinearWaveSol Ω Complex.I Q w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, iteratedPartialFst 2 w p + iteratedPartialSnd 2 w p = Q (w p) := by
  simp [isNonlinearWaveSol_iff]

/-! ### 3. Generalized Sinh-Gordon Equation `\label{GShGordon}` and Four Real Specializations -/

/-- **Generalized sinh-Gordon solution** on an open planar domain `Ω ⊆ ℝ × ℝ`
(equation `\label{GShGordon}`, `Functionally_separation.tex:88–95`): `w` is `C^2` on `Ω` and
satisfies `□_δ w = (2 a / κ) sinh(2 κ w)` everywhere on `Ω`, where `δ, κ ∈ {1, i}` and
`a ∈ ℝ`. -/
def IsGenSinhGordonSol (Ω : Set (ℝ × ℝ)) (δ κ : ℂ) (a : ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧
  ∀ p ∈ Ω, Complex.ofReal (boxOp δ w p) = (2 * (a : ℂ) / κ) * Complex.sinh (2 * κ * (w p : ℂ))

/-- Definitional unfolding of `IsGenSinhGordonSol`. -/
theorem isGenSinhGordonSol_def (Ω : Set (ℝ × ℝ)) (δ κ : ℂ) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω δ κ a w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω,
        Complex.ofReal (boxOp δ w p) = (2 * (a : ℂ) / κ) * Complex.sinh (2 * κ * (w p : ℂ)) := by
  rfl

@[simp, grind =]
theorem isGenSinhGordonSol_iff (Ω : Set (ℝ × ℝ)) (δ κ : ℂ) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω δ κ a w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω,
        Complex.ofReal (boxOp δ w p) = (2 * (a : ℂ) / κ) * Complex.sinh (2 * κ * (w p : ℂ)) := by
  rfl

/-- Restriction of `IsGenSinhGordonSol` to a smaller planar domain `Ω' ⊆ Ω`. -/
theorem IsGenSinhGordonSol.mono {Ω Ω' : Set (ℝ × ℝ)} {δ κ : ℂ} {a : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : IsGenSinhGordonSol Ω δ κ a w) (hsub : Ω' ⊆ Ω) :
    IsGenSinhGordonSol Ω' δ κ a w :=
  ⟨hw.1.mono hsub, fun p hp ↦ hw.2 p (hsub hp)⟩

private lemma div_I_mul_I (z : ℂ) : z / Complex.I * Complex.I = z := by
  rw [div_mul_cancel₀ _ Complex.I_ne_zero]

private lemma rhs_one_eq_ofReal (a u : ℝ) :
    (2 * (a : ℂ) / 1) * Complex.sinh (2 * 1 * (u : ℂ)) =
      Complex.ofReal (2 * a * Real.sinh (2 * u)) := by
  have harg : 2 * (1 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) := by push_cast; ring
  rw [div_one, harg, ← Complex.ofReal_sinh]
  push_cast; ring

private lemma rhs_I_eq_ofReal (a u : ℝ) :
    (2 * (a : ℂ) / Complex.I) * Complex.sinh (2 * Complex.I * (u : ℂ)) =
      Complex.ofReal (2 * a * Real.sin (2 * u)) := by
  have harg : 2 * Complex.I * (u : ℂ) = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  calc (2 * (a : ℂ) / Complex.I) * (Complex.ofReal (Real.sin (2 * u)) * Complex.I)
      = (2 * (a : ℂ) / Complex.I * Complex.I) * Complex.ofReal (Real.sin (2 * u)) := by ring
    _ = 2 * (a : ℂ) * Complex.ofReal (Real.sin (2 * u)) := by rw [div_I_mul_I]
    _ = Complex.ofReal (2 * a * Real.sin (2 * u)) := by push_cast; ring

/-- Table row `(δ, κ) = (1, 1)` (`Functionally_separation.tex:102`): hyperbolic sinh-Gordon
equation `w_xx - w_yy = 2 a sinh(2 w)`. -/
theorem isGenSinhGordonSol_one_one_iff (Ω : Set (ℝ × ℝ)) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω 1 1 a w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, iteratedPartialFst 2 w p - iteratedPartialSnd 2 w p =
        2 * a * Real.sinh (2 * w p) := by
  rw [isGenSinhGordonSol_iff]
  refine and_congr_right' (forall₂_congr fun p _ ↦ ?_)
  rw [boxOp_one, rhs_one_eq_ofReal]
  norm_cast

/-- Table row `(δ, κ) = (1, i)` (`Functionally_separation.tex:104`): hyperbolic sine-Gordon
equation `w_xx - w_yy = 2 a sin(2 w)`. -/
theorem isGenSinhGordonSol_one_I_iff (Ω : Set (ℝ × ℝ)) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω 1 Complex.I a w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, iteratedPartialFst 2 w p - iteratedPartialSnd 2 w p =
        2 * a * Real.sin (2 * w p) := by
  rw [isGenSinhGordonSol_iff]
  refine and_congr_right' (forall₂_congr fun p _ ↦ ?_)
  rw [boxOp_one, rhs_I_eq_ofReal]
  norm_cast

/-- Table row `(δ, κ) = (i, 1)` (`Functionally_separation.tex:106`): elliptic sinh-Gordon
equation `w_xx + w_yy = 2 a sinh(2 w)`. -/
theorem isGenSinhGordonSol_I_one_iff (Ω : Set (ℝ × ℝ)) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω Complex.I 1 a w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, iteratedPartialFst 2 w p + iteratedPartialSnd 2 w p =
        2 * a * Real.sinh (2 * w p) := by
  rw [isGenSinhGordonSol_iff]
  refine and_congr_right' (forall₂_congr fun p _ ↦ ?_)
  rw [boxOp_I, rhs_one_eq_ofReal]
  norm_cast

/-- Table row `(δ, κ) = (i, i)` (`Functionally_separation.tex:108`): elliptic sine-Gordon
equation `w_xx + w_yy = 2 a sin(2 w)`. -/
theorem isGenSinhGordonSol_I_I_iff (Ω : Set (ℝ × ℝ)) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω Complex.I Complex.I a w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, iteratedPartialFst 2 w p + iteratedPartialSnd 2 w p =
        2 * a * Real.sin (2 * w p) := by
  rw [isGenSinhGordonSol_iff]
  refine and_congr_right' (forall₂_congr fun p _ ↦ ?_)
  rw [boxOp_I, rhs_I_eq_ofReal]
  norm_cast

/-- Equivalence between `IsGenSinhGordonSol Ω δ κ a w` (`κ ∈ {1, i}`) and
`IsNonlinearWaveSol Ω δ Q w` with `Q u = if κ = 1 then 2 * a * sinh(2 u) else 2 * a * sin(2 u)`. -/
theorem isGenSinhGordonSol_iff_isNonlinearWaveSol (Ω : Set (ℝ × ℝ)) {δ κ : ℂ}
    (hκ : IsUnitImag κ) (a : ℝ) (w : ℝ × ℝ → ℝ) :
    IsGenSinhGordonSol Ω δ κ a w ↔
      IsNonlinearWaveSol Ω δ
        (fun u ↦ if κ = 1 then 2 * a * Real.sinh (2 * u) else 2 * a * Real.sin (2 * u)) w := by
  rw [isGenSinhGordonSol_iff, isNonlinearWaveSol_iff]
  refine and_congr_right' (forall₂_congr fun p _ ↦ ?_)
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · simp only [↓reduceIte, rhs_one_eq_ofReal]
    norm_cast
  · have hI1 : Complex.I ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
    simp only [hI1, ↓reduceIte, rhs_I_eq_ofReal]
    norm_cast

/-! ### 4. Functional Separation of Variables (Definition 1) -/

/-- Profile function `F(u) = -f''(u) / f'(u)` associated to a 1D transformation `f : ℝ → ℝ`
(`Functionally_separation.tex:83`). -/
noncomputable def funcSepProfile (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  -iteratedDeriv 2 f u / deriv f u

/-- Definitional unfolding of `funcSepProfile`. -/
theorem funcSepProfile_def (f : ℝ → ℝ) (u : ℝ) :
    funcSepProfile f u = -iteratedDeriv 2 f u / deriv f u := by
  rfl

@[simp, grind =]
theorem funcSepProfile_apply (f : ℝ → ℝ) (u : ℝ) :
    funcSepProfile f u = -iteratedDeriv 2 f u / deriv f u := by
  rfl

/-- **Additive functional separation** (`Functionally_separation.tex` Definition 1, lines 74–78):
`w` is `C^2` on `Ω` taking values in `U ⊆ ℝ`, `f` is `C^2` and injective on `U` with
nowhere-vanishing derivative `f'` on `U`, and `f(w(x, y)) = A(x) + B(y)` on `Ω`. -/
def IsFuncSepAdditive (Ω : Set (ℝ × ℝ)) (U : Set ℝ) (f A B : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContDiffOn ℝ 2 f U ∧ (∀ u ∈ U, deriv f u ≠ 0) ∧ Set.InjOn f U ∧
    MapsTo w Ω U ∧ ∀ p ∈ Ω, f (w p) = A p.1 + B p.2

/-- Definitional unfolding of `IsFuncSepAdditive`. -/
theorem isFuncSepAdditive_def (Ω : Set (ℝ × ℝ)) (U : Set ℝ) (f A B : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsFuncSepAdditive Ω U f A B w ↔
      ContDiffOn ℝ 2 w Ω ∧ ContDiffOn ℝ 2 f U ∧ (∀ u ∈ U, deriv f u ≠ 0) ∧ Set.InjOn f U ∧
        MapsTo w Ω U ∧ ∀ p ∈ Ω, f (w p) = A p.1 + B p.2 := by
  rfl

@[simp, grind =]
theorem isFuncSepAdditive_iff (Ω : Set (ℝ × ℝ)) (U : Set ℝ) (f A B : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsFuncSepAdditive Ω U f A B w ↔
      ContDiffOn ℝ 2 w Ω ∧ ContDiffOn ℝ 2 f U ∧ (∀ u ∈ U, deriv f u ≠ 0) ∧ Set.InjOn f U ∧
        MapsTo w Ω U ∧ ∀ p ∈ Ω, f (w p) = A p.1 + B p.2 := by
  rfl

/-- **Mixed-partial functional-separation compatibility** (`Functionally_separation.tex`
Definition 1, lines 79–83): `w` is `C^2` on `Ω` and satisfies `w_xy = F(w) w_x w_y` everywhere
on `Ω`. -/
def IsFuncSepCompatible (Ω : Set (ℝ × ℝ)) (F : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧
  ∀ p ∈ Ω, mixedPartial 1 1 w p = F (w p) * partialFst w p * partialSnd w p

/-- Definitional unfolding of `IsFuncSepCompatible`. -/
theorem isFuncSepCompatible_def (Ω : Set (ℝ × ℝ)) (F : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsFuncSepCompatible Ω F w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, mixedPartial 1 1 w p = F (w p) * partialFst w p * partialSnd w p := by
  rfl

@[simp, grind =]
theorem isFuncSepCompatible_iff (Ω : Set (ℝ × ℝ)) (F : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsFuncSepCompatible Ω F w ↔
      ContDiffOn ℝ 2 w Ω ∧
      ∀ p ∈ Ω, mixedPartial 1 1 w p = F (w p) * partialFst w p * partialSnd w p := by
  rfl

end Papers.arxiv_2310_06503

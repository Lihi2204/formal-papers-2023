module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02881.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Governing 1-D and 2-D MRSW Systems, Godunov–Powell Modifications, and Wave Speeds

This module formalizes the 1-D and 2-D governing PDE systems, Godunov–Powell modifications,
magnetic-derivative laws, and hyperbolic wave speeds in Alina Chertock, Alexander Kurganov,
Michael Redle, and Vladimir Zeitlin, *Divergence-Free Flux Globalization Based Well-Balanced
Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics*
(`arXiv:2312.02881v1`), under standard Lean axioms:

1. **Conservative 2-D MRSW**: `IsMRSW2DConsSolution`, `perpVec_coriolis_smul`, RSW reduction
   `isMRSW2DConsSolution_zero_mag_iff`, and $x$-independent reduction to `IsMRSW1DSolution`.
2. **1-D Godunov–Powell MRSW and speeds**: `IsPowellMRSW1DSolution`,
   `IsPowellMRSW1DVectorSolution`, $h b$ constancy, $B_t + (v B)_y = 0$, `jacobianMinusPowell1D`.
3. **2-D Godunov–Powell MRSW, $(A, B)$ evolution, and zonal speeds**: `IsPowellMRSW2DSolution`,
   `IsPowellMRSW2DVectorSolution`, $(A, B)$ evolution, `jacobianMinusPowell2DX`, and a smooth
   Alfvén wave refuting `IsPrintedEq31Induction` (`\label{3.1}`, lines 701–702 sign erratum).
- Source: `main-v.tex` (`arXiv:2312.02881v1`), `\label{sec1}`
  (lines 208–228), `\label{sec21}` (lines 311–380, 488–495), `\label{sec31}` (lines 692–745,
  850–866).
-/

public section
namespace Papers.arxiv_2312_02881
open scoped ContDiff

private theorem fin5_ext_iff {v w : Fin 5 → ℝ} :
    v = w ↔ v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3 ∧ v 4 = w 4 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun ⟨h0, h1, h2, h3, h4⟩ ↦ by
    ext i; fin_cases i <;> assumption⟩
private theorem flux1D_mrswState {g h u v a b : ℝ} (hh : h ≠ 0) :
    flux1D g (mrswState h u v a b) = vec5 (h * v) (h * u * v - h * a * b)
      (h * v ^ 2 + g / 2 * h ^ 2 - h * b ^ 2) (h * a * v - h * b * u) 0 := by
  ext i; fin_cases i <;> simp <;> field_simp [hh]
private theorem flux2DX_mrswState {g h u v a b : ℝ} (hh : h ≠ 0) :
    flux2DX g (mrswState h u v a b) = vec5 (h * u) (h * u ^ 2 + g / 2 * h ^ 2 - h * a ^ 2)
      (h * u * v - h * a * b) 0 (h * b * u - h * a * v) := by
  ext i; fin_cases i <;> simp <;> field_simp [hh]
private theorem pi_sub_flip (F G : ℝ → ℝ) : (fun s ↦ F s - G s) = -(fun s ↦ G s - F s) := by
  ext; simp only [Pi.neg_apply]; ring

/-! ### Section 1: Conservative 2-D MRSW System and Reductions -/

/-- Quarter-turn Coriolis identity $(-f h) (u, v)^\perp = (f h v, -f h u)^\top$. -/
theorem perpVec_coriolis_smul (f h u v : ℝ) :
    (-f * h) • perpVec ![u, v] = ![f * h * v, -f * h * u] := by ext i; fin_cases i <;> simp
/-- Conservative 2-D magnetic rotating shallow water PDE system over bottom topography $Z$. -/
def IsMRSW2DConsSolution (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (h u v a b : ℝ → ℝ × ℝ → ℝ) : Prop := ∀ t x y : ℝ,
  deriv (h · (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * u τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) ^ 2 + g / 2 * h t (ξ, y) ^ 2 -
      h t (ξ, y) * a t (ξ, y) ^ 2) x +
    deriv (fun η ↦ h t (x, η) * u t (x, η) * v t (x, η) -
      h t (x, η) * a t (x, η) * b t (x, η)) y =
    -g * h t (x, y) * deriv (Z ⟨·, y⟩) x + f y * h t (x, y) * v t (x, y) ∧
  deriv (fun τ ↦ h τ (x, y) * v τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) * v t (ξ, y) -
      h t (ξ, y) * a t (ξ, y) * b t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η) ^ 2 + g / 2 * h t (x, η) ^ 2 -
      h t (x, η) * b t (x, η) ^ 2) y =
    -g * h t (x, y) * deriv (Z ⟨x, ·⟩) y - f y * h t (x, y) * u t (x, y) ∧
  deriv (fun τ ↦ h τ (x, y) * a τ (x, y)) t + deriv (fun η ↦ h t (x, η) * a t (x, η) *
    v t (x, η) - h t (x, η) * b t (x, η) * u t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * b τ (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * b t (ξ, y) *
    u t (ξ, y) - h t (ξ, y) * a t (ξ, y) * v t (ξ, y)) x = 0 ∧
  deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y = 0
/-- Pointwise characterization of `IsMRSW2DConsSolution`. -/
@[simp, grind =] theorem isMRSW2DConsSolution_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (h u v a b : ℝ → ℝ × ℝ → ℝ) : IsMRSW2DConsSolution g f Z h u v a b ↔ ∀ t x y : ℝ,
  deriv (h · (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * u τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) ^ 2 + g / 2 * h t (ξ, y) ^ 2 -
      h t (ξ, y) * a t (ξ, y) ^ 2) x +
    deriv (fun η ↦ h t (x, η) * u t (x, η) * v t (x, η) -
      h t (x, η) * a t (x, η) * b t (x, η)) y =
    -g * h t (x, y) * deriv (Z ⟨·, y⟩) x + f y * h t (x, y) * v t (x, y) ∧
  deriv (fun τ ↦ h τ (x, y) * v τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) * v t (ξ, y) -
      h t (ξ, y) * a t (ξ, y) * b t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η) ^ 2 + g / 2 * h t (x, η) ^ 2 -
      h t (x, η) * b t (x, η) ^ 2) y =
    -g * h t (x, y) * deriv (Z ⟨x, ·⟩) y - f y * h t (x, y) * u t (x, y) ∧
  deriv (fun τ ↦ h τ (x, y) * a τ (x, y)) t + deriv (fun η ↦ h t (x, η) * a t (x, η) *
    v t (x, η) - h t (x, η) * b t (x, η) * u t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * b τ (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * b t (ξ, y) *
    u t (ξ, y) - h t (ξ, y) * a t (ξ, y) * v t (ξ, y)) x = 0 ∧
  deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y = 0 := by
  rfl
/-- With $a = 0$ and $b = 0$, `IsMRSW2DConsSolution` reduces to the 2-D RSW equations. -/
theorem isMRSW2DConsSolution_zero_mag_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (h u v : ℝ → ℝ × ℝ → ℝ) : IsMRSW2DConsSolution g f Z h u v 0 0 ↔ ∀ t x y : ℝ,
  deriv (h · (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * u τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) ^ 2 + g / 2 * h t (ξ, y) ^ 2) x +
    deriv (fun η ↦ h t (x, η) * u t (x, η) * v t (x, η)) y =
    -g * h t (x, y) * deriv (Z ⟨·, y⟩) x + f y * h t (x, y) * v t (x, y) ∧
  deriv (fun τ ↦ h τ (x, y) * v τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) * v t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η) ^ 2 + g / 2 * h t (x, η) ^ 2) y =
    -g * h t (x, y) * deriv (Z ⟨x, ·⟩) y - f y * h t (x, y) * u t (x, y) := by
  simp [IsMRSW2DConsSolution]
/-- One-dimensional (meridional, zonally symmetric) conservative MRSW PDE system. -/
def IsMRSW1DSolution (g : ℝ) (f Z : ℝ → ℝ) (h u v a b : ℝ → ℝ → ℝ) : Prop := ∀ t y : ℝ,
  deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
  deriv (fun τ ↦ h τ y * u τ y) t +
    deriv (fun η ↦ h t η * u t η * v t η - h t η * a t η * b t η) y = f y * h t y * v t y ∧
  deriv (fun τ ↦ h τ y * v τ y) t +
    deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - h t η * b t η ^ 2) y =
    -f y * h t y * u t y - g * h t y * deriv Z y ∧
  deriv (fun τ ↦ h τ y * a τ y) t +
    deriv (fun η ↦ h t η * a t η * v t η - h t η * b t η * u t η) y = 0 ∧
  deriv (fun η ↦ h t η * b t η) y = 0
/-- Pointwise characterization of `IsMRSW1DSolution`. -/
@[simp, grind =] theorem isMRSW1DSolution_iff (g : ℝ) (f Z : ℝ → ℝ) (h u v a b : ℝ → ℝ → ℝ) :
    IsMRSW1DSolution g f Z h u v a b ↔ ∀ t y : ℝ,
      deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
      deriv (fun τ ↦ h τ y * u τ y) t +
        deriv (fun η ↦ h t η * u t η * v t η - h t η * a t η * b t η) y = f y * h t y * v t y ∧
      deriv (fun τ ↦ h τ y * v τ y) t +
        deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - h t η * b t η ^ 2) y =
        -f y * h t y * u t y - g * h t y * deriv Z y ∧
      deriv (fun τ ↦ h τ y * a τ y) t +
        deriv (fun η ↦ h t η * a t η * v t η - h t η * b t η * u t η) y = 0 ∧
      deriv (fun η ↦ h t η * b t η) y = 0 := by rfl
/-- Zonal-symmetry reduction of `IsMRSW2DConsSolution` to `IsMRSW1DSolution` and $(h b)_t = 0$. -/
theorem isMRSW2DConsSolution_xIndep_iff (g : ℝ) (f Z₁ : ℝ → ℝ) (h₁ u₁ v₁ a₁ b₁ : ℝ → ℝ → ℝ) :
    IsMRSW2DConsSolution g f (fun p ↦ Z₁ p.2) (fun t p ↦ h₁ t p.2) (fun t p ↦ u₁ t p.2)
        (fun t p ↦ v₁ t p.2) (fun t p ↦ a₁ t p.2) (fun t p ↦ b₁ t p.2) ↔
      IsMRSW1DSolution g f Z₁ h₁ u₁ v₁ a₁ b₁ ∧
        ∀ t y : ℝ, deriv (fun τ ↦ h₁ τ y * b₁ τ y) t = 0 := by
  refine ⟨fun h2D ↦ ⟨fun t y ↦ ?_, fun t y ↦ by simpa [deriv_const] using (h2D t 0 y).2.2.2.2.1⟩,
    fun ⟨h1D, hbt⟩ t _ y ↦ ?_⟩
  · obtain ⟨e1, e2, e3, e4, _, e6⟩ := h2D t 0 y
    simp only [deriv_const, add_zero, zero_add, mul_zero] at e1 e2 e3 e4 e6
    exact ⟨e1, e2, by linarith, e4, e6⟩
  · obtain ⟨e1, e2, e3, e4, e6⟩ := h1D t y
    simp only [deriv_const, add_zero, zero_add, mul_zero]
    exact ⟨e1, e2, by linarith, e4, hbt t y, e6⟩

/-! ### Section 2.1: 1-D Godunov–Powell MRSW System and Hyperbolic Wave Speeds -/

/-- Componentwise 1-D MRSW PDE system with Godunov–Powell terms proportional to $(h b)_y$. -/
def IsPowellMRSW1DSolution (g : ℝ) (f Z : ℝ → ℝ) (h u v a b : ℝ → ℝ → ℝ) : Prop := ∀ t y : ℝ,
  deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
  deriv (fun τ ↦ h τ y * u τ y) t +
    deriv (fun η ↦ h t η * u t η * v t η - h t η * a t η * b t η) y =
    f y * h t y * v t y - a t y * deriv (fun η ↦ h t η * b t η) y ∧
  deriv (fun τ ↦ h τ y * v τ y) t +
    deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - h t η * b t η ^ 2) y =
    -f y * h t y * u t y - g * h t y * deriv Z y - b t y * deriv (fun η ↦ h t η * b t η) y ∧
  deriv (fun τ ↦ h τ y * a τ y) t +
    deriv (fun η ↦ h t η * a t η * v t η - h t η * b t η * u t η) y =
    -u t y * deriv (fun η ↦ h t η * b t η) y ∧
  deriv (fun τ ↦ h τ y * b τ y) t = -v t y * deriv (fun η ↦ h t η * b t η) y
/-- Pointwise characterization of `IsPowellMRSW1DSolution`. -/
@[simp, grind =] theorem isPowellMRSW1DSolution_iff (g : ℝ) (f Z : ℝ → ℝ)
    (h u v a b : ℝ → ℝ → ℝ) : IsPowellMRSW1DSolution g f Z h u v a b ↔ ∀ t y : ℝ,
  deriv (h · y) t + deriv (fun η ↦ h t η * v t η) y = 0 ∧
  deriv (fun τ ↦ h τ y * u τ y) t +
    deriv (fun η ↦ h t η * u t η * v t η - h t η * a t η * b t η) y =
    f y * h t y * v t y - a t y * deriv (fun η ↦ h t η * b t η) y ∧
  deriv (fun τ ↦ h τ y * v τ y) t +
    deriv (fun η ↦ h t η * v t η ^ 2 + g / 2 * h t η ^ 2 - h t η * b t η ^ 2) y =
    -f y * h t y * u t y - g * h t y * deriv Z y - b t y * deriv (fun η ↦ h t η * b t η) y ∧
  deriv (fun τ ↦ h τ y * a τ y) t +
    deriv (fun η ↦ h t η * a t η * v t η - h t η * b t η * u t η) y =
    -u t y * deriv (fun η ↦ h t η * b t η) y ∧
  deriv (fun τ ↦ h τ y * b τ y) t = -v t y * deriv (fun η ↦ h t η * b t η) y := by rfl

/-- Vector form $\bm U_t + \bm F(\bm U)_y = Q(\bm U) \bm U_y + \bm S(\bm U)$ of 1-D MRSW. -/
def IsPowellMRSW1DVectorSolution (g : ℝ) (f Z : ℝ → ℝ) (U : ℝ → ℝ → Fin 5 → ℝ) : Prop :=
  ∀ t y : ℝ, (fun i ↦ deriv (U · y i) t) + (fun i ↦ deriv (fun η ↦ flux1D g (U t η) i) y) =
    (powellMatrix1D (U t y)).mulVec (fun i ↦ deriv (U t · i) y) +
      source1D g (f y) (deriv Z y) (U t y)
/-- Pointwise characterization of `IsPowellMRSW1DVectorSolution`. -/
@[simp, grind =] theorem isPowellMRSW1DVectorSolution_iff (g : ℝ) (f Z : ℝ → ℝ)
    (U : ℝ → ℝ → Fin 5 → ℝ) : IsPowellMRSW1DVectorSolution g f Z U ↔ ∀ t y : ℝ,
  (fun i ↦ deriv (U · y i) t) + (fun i ↦ deriv (fun η ↦ flux1D g (U t η) i) y) =
    (powellMatrix1D (U t y)).mulVec (fun i ↦ deriv (U t · i) y) +
      source1D g (f y) (deriv Z y) (U t y) := by rfl
/-- The 1-D Godunov–Powell product $Q(\bm U) \bm U_y$ vanishes whenever $(h b)_y = 0$. -/
theorem powellMatrix1D_mulVec_eq_zero_of_four (U dU : Fin 5 → ℝ) (hdU : dU 4 = 0) :
    (powellMatrix1D U).mulVec dU = 0 := by ext i; fin_cases i <;> simp [hdU]
/-- Equivalence of vector and component 1-D Godunov–Powell MRSW systems when $h(t, y) \ne 0$. -/
theorem isPowellMRSW1DVectorSolution_mrswState_iff (g : ℝ) (f Z : ℝ → ℝ)
    (h u v a b : ℝ → ℝ → ℝ) (hh : ∀ t y : ℝ, h t y ≠ 0) :
    IsPowellMRSW1DVectorSolution g f Z
        (fun t y ↦ mrswState (h t y) (u t y) (v t y) (a t y) (b t y)) ↔
      IsPowellMRSW1DSolution g f Z h u v a b := by
  refine forall_congr' fun t ↦ forall_congr' fun y ↦ ?_
  rw [fin5_ext_iff]; simp_rw [flux1D_mrswState (hh t _)]
  simp only [Pi.add_apply, powellMatrix1D_mulVec, deriv_const, mrswState_zero, mrswState_one,
    mrswState_two, mrswState_three, mrswState_four, vec5_zero, vec5_one, vec5_two, vec5_three,
    vec5_four, source1D_zero, source1D_one, source1D_two, source1D_three, source1D_four,
    mul_div_cancel_left₀ _ (hh t y)]
  exact ⟨fun ⟨e0, e1, e2, e3, e4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith⟩, fun ⟨e0, e1, e2, e3, e4⟩ ↦ ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith⟩⟩
/-- Under $(h b)_y = 0$, `IsPowellMRSW1DSolution` is `IsMRSW1DSolution` with $(h b)_t = 0$. -/
theorem isPowellMRSW1DSolution_iff_isMRSW1DSolution_of_deriv_y_eq_zero (g : ℝ) (f Z : ℝ → ℝ)
    (h u v a b : ℝ → ℝ → ℝ) (hby : ∀ t y : ℝ, deriv (fun η ↦ h t η * b t η) y = 0) :
    IsPowellMRSW1DSolution g f Z h u v a b ↔
      IsMRSW1DSolution g f Z h u v a b ∧ ∀ t y : ℝ, deriv (fun τ ↦ h τ y * b τ y) t = 0 := by
  refine ⟨fun hPow ↦ ⟨fun t y ↦ ?_, fun t y ↦ ?_⟩, fun ⟨hCons, hbt⟩ t y ↦ ?_⟩
  · obtain ⟨e0, e1, e2, e3, _⟩ := hPow t y; rw [hby t y] at e1 e2 e3
    exact ⟨e0, by linarith, by linarith, by linarith, hby t y⟩
  · have e4 := (hPow t y).2.2.2.2; rw [hby t y, mul_zero] at e4; exact e4
  · obtain ⟨e0, e1, e2, e3, e4⟩ := hCons t y; rw [e4]
    exact ⟨e0, by linarith, by linarith, by linarith, by simpa using hbt t y⟩
/-- Global spacetime constancy of $h b$ for differentiable solutions with $(h b)_y = 0$. -/
theorem IsPowellMRSW1DSolution.magFluxB_const {g : ℝ} {f Z : ℝ → ℝ} {h u v a b : ℝ → ℝ → ℝ}
    (hSol : IsPowellMRSW1DSolution g f Z h u v a b)
    (hby : ∀ t y : ℝ, deriv (fun η ↦ h t η * b t η) y = 0)
    (hDiffT : ∀ y : ℝ, Differentiable ℝ (fun τ ↦ h τ y * b τ y))
    (hDiffY : ∀ t : ℝ, Differentiable ℝ (fun η ↦ h t η * b t η)) (t y t₀ y₀ : ℝ) :
    h t y * b t y = h t₀ y₀ * b t₀ y₀ := by
  have hbt := ((isPowellMRSW1DSolution_iff_isMRSW1DSolution_of_deriv_y_eq_zero g f Z h u v a b
    hby).mp hSol).2
  exact (is_const_of_deriv_eq_zero (hDiffY t) (fun η ↦ hby t η) y y₀).trans
    (is_const_of_deriv_eq_zero (hDiffT y₀) (fun τ ↦ hbt τ y₀) t t₀)
/-- Differentiating $(h b)_t = -v (h b)_y$ in $y$ yields $B_t + (v B)_y = 0$ for $B = (h b)_y$. -/
theorem IsPowellMRSW1DSolution.magDerivB_conservation {g : ℝ} {f Z : ℝ → ℝ}
    {h u v a b : ℝ → ℝ → ℝ} (hSol : IsPowellMRSW1DSolution g f Z h u v a b) {t y : ℝ}
    (hComm : deriv (fun τ ↦ deriv (fun η ↦ h τ η * b τ η) y) t =
      deriv (fun η ↦ deriv (fun τ ↦ h τ η * b τ η) t) y) :
    let B : ℝ → ℝ → ℝ := fun τ η ↦ deriv (fun s ↦ h τ s * b τ s) η
    deriv (B · y) t + deriv (fun η ↦ v t η * B t η) y = 0 := by
  intro B
  have hEq : (fun η ↦ deriv (fun τ ↦ h τ η * b τ η) t) = -(fun η ↦ v t η * B t η) := by
    ext η; simp only [Pi.neg_apply, B]; linarith [(hSol t η).2.2.2.2]
  change deriv (fun τ ↦ deriv (fun s ↦ h τ s * b τ s) y) t + deriv (fun η ↦ v t η * B t η) y = 0
  rw [hComm, hEq, deriv.neg]; ring
/-- Modified Jacobian $A(\bm U) = \frac{\mathrm{d}\bm F}{\mathrm{d}\bm U}(\bm U) - Q(\bm U)$. -/
noncomputable def jacobianMinusPowell1D (g : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1 | 1, 1 => velV U | 1, 2 => velU U | 1, 3 => -magB U | 2, 2 => 2 * velV U
    | 2, 4 => -magB U | 3, 1 => -magB U | 3, 2 => magA U | 3, 3 => velV U | 4, 4 => velV U
    | 1, 0 => -velU U * velV U + magA U * magB U | 3, 0 => -magA U * velV U + magB U * velU U
    | 2, 0 => -velV U ^ 2 + g * depthH U + magB U ^ 2 | _, _ => 0
/-- Unfolding identity for `jacobianMinusPowell1D`. -/
theorem jacobianMinusPowell1D_def (g : ℝ) (U : Fin 5 → ℝ) :
    jacobianMinusPowell1D g U = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => 1 | 1, 1 => velV U | 1, 2 => velU U | 1, 3 => -magB U | 2, 2 => 2 * velV U
      | 2, 4 => -magB U | 3, 1 => -magB U | 3, 2 => magA U | 3, 3 => velV U | 4, 4 => velV U
      | 1, 0 => -velU U * velV U + magA U * magB U | 3, 0 => -magA U * velV U + magB U * velU U
      | 2, 0 => -velV U ^ 2 + g * depthH U + magB U ^ 2 | _, _ => 0 := by rfl
/-- Action of `jacobianMinusPowell1D` on a five-component perturbation vector. -/
@[simp, grind =] theorem jacobianMinusPowell1D_mulVec (g : ℝ) (U dU : Fin 5 → ℝ) :
    (jacobianMinusPowell1D g U).mulVec dU = vec5 (dU 2)
      ((-velU U * velV U + magA U * magB U) * dU 0 + velV U * dU 1 +
        velU U * dU 2 - magB U * dU 3)
      ((-velV U ^ 2 + g * depthH U + magB U ^ 2) * dU 0 + 2 * velV U * dU 2 - magB U * dU 4)
      ((-magA U * velV U + magB U * velU U) * dU 0 - magB U * dU 1 +
        magA U * dU 2 + velV U * dU 3) (velV U * dU 4) := by
  ext i; fin_cases i <;>
    simp [jacobianMinusPowell1D, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
private abbrev proj5 (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
private theorem hasFDerivAt_mul_div_zero {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (i j : Fin 5) :
    HasFDerivAt (fun V : Fin 5 → ℝ ↦ V i * V j / V 0)
      ((U j / U 0) • proj5 i + (U i / U 0) • proj5 j - (U i * U j / U 0 ^ 2) • proj5 0) U := by
  have hmul := ((proj5 i).hasFDerivAt.mul (proj5 j).hasFDerivAt).mul
    ((hasFDerivAt_inv hU).comp U (proj5 0).hasFDerivAt)
  change HasFDerivAt (fun V : Fin 5 → ℝ ↦ V i * V j * (V 0)⁻¹) _ U at hmul
  simp_rw [← div_eq_mul_inv] at hmul
  exact hmul.congr_fderiv (by ext dU; simp [proj5]; field_simp [hU]; ring)
private theorem hasFDerivAt_sq_zero (c : ℝ) (U : Fin 5 → ℝ) :
    HasFDerivAt (fun V : Fin 5 → ℝ ↦ c * (V 0 * V 0)) ((2 * c * U 0) • proj5 0) U :=
  (((proj5 0).hasFDerivAt.mul (proj5 0).hasFDerivAt).const_mul c).congr_fderiv
    (by ext dU; simp [proj5]; ring)
/-- Fréchet derivative of `V ↦ flux1D g V - (powellMatrix1D U).mulVec V` at `U` (`U 0 ≠ 0`). -/
theorem hasFDerivAt_flux1D_sub_powell (g : ℝ) {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt (fun V ↦ flux1D g V - (powellMatrix1D U).mulVec V)
      ((jacobianMinusPowell1D g U).toLin'.toContinuousLinearMap) U := by
  have hFlux : HasFDerivAt (flux1D g)
      ((jacobianMinusPowell1D g U + powellMatrix1D U).toLin'.toContinuousLinearMap) U := by
    refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i <;> dsimp <;>
      simp only [flux1D_zero, flux1D_one, flux1D_two, flux1D_three, flux1D_four, sq]
    · exact (proj5 2).hasFDerivAt.congr_fderiv (by ext; simp [proj5, Matrix.toLin'_apply])
    · exact ((hasFDerivAt_mul_div_zero hU 1 2).sub (hasFDerivAt_mul_div_zero hU 3 4)).congr_fderiv
        (by ext; simp [proj5, Matrix.toLin'_apply]; field_simp [hU]; ring)
    · exact (((hasFDerivAt_mul_div_zero hU 2 2).add (hasFDerivAt_sq_zero (g / 2) U)).sub
        (hasFDerivAt_mul_div_zero hU 4 4)).congr_fderiv
        (by ext; simp [proj5, Matrix.toLin'_apply]; field_simp [hU]; ring)
    · exact ((hasFDerivAt_mul_div_zero hU 3 2).sub (hasFDerivAt_mul_div_zero hU 1 4)).congr_fderiv
        (by ext; simp [proj5, Matrix.toLin'_apply]; field_simp [hU]; ring)
    · exact (hasFDerivAt_const (0 : ℝ) U).congr_fderiv (by ext; simp [Matrix.toLin'_apply])
  have hLin := (powellMatrix1D U).toLin'.toContinuousLinearMap.hasFDerivAt (x := U)
  exact (hFlux.sub hLin).congr_fderiv (by ext dU i; simp [Matrix.toLin'_apply])
/-- Characteristic determinant factorization of `jacobianMinusPowell1D g U`. -/
theorem det_charMatrix_jacobianMinusPowell1D (g μ : ℝ) (U : Fin 5 → ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jacobianMinusPowell1D g U) =
      (μ - velV U) * ((μ - velV U) ^ 2 - magB U ^ 2) *
        ((μ - velV U) ^ 2 - (magB U ^ 2 + g * depthH U)) := by
  let M := μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jacobianMinusPowell1D g U
  change M.det = _; rw [Matrix.det_succ_row M 4, Fin.sum_univ_five]
  have h0 : M 4 0 = 0 ∧ M 4 1 = 0 ∧ M 4 2 = 0 ∧ M 4 3 = 0 := by simp [M, jacobianMinusPowell1D]
  rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; simp only [mul_zero, zero_mul, zero_add]
  let N := M.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove
  change (-1 : ℝ) ^ ((4 : ℕ) + 4) * M 4 4 * N.det = _
  have hN : N 0 1 = 0 ∧ N 0 3 = 0 := by simp [N, M, jacobianMinusPowell1D, Fin.succAbove]
  rw [Matrix.det_succ_row_zero N, Fin.sum_univ_four, hN.1, hN.2]; simp only [mul_zero]
  rw [Matrix.det_fin_three (N.submatrix Fin.succ (0 : Fin 4).succAbove),
    Matrix.det_fin_three (N.submatrix Fin.succ (2 : Fin 4).succAbove)]
  simp only [N, M, jacobianMinusPowell1D, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.succAbove]
  norm_num; ring
private theorem polynomial_roots_five {μ c b d : ℝ} (hd : 0 ≤ d) :
    (μ - c) * ((μ - c) ^ 2 - b ^ 2) * ((μ - c) ^ 2 - d) = 0 ↔
      μ = c - Real.sqrt d ∨ μ = c - |b| ∨ μ = c ∨ μ = c + |b| ∨ μ = c + Real.sqrt d := by
  have hb2 : (μ - c) ^ 2 - b ^ 2 = (μ - c + |b|) * (μ - c - |b|) := by nth_rw 1 [← sq_abs b]; ring
  have hd2 : (μ - c) ^ 2 - d = (μ - c + Real.sqrt d) * (μ - c - Real.sqrt d) := by
    nth_rw 1 [← Real.sq_sqrt hd]; ring
  rw [hb2, hd2]; simp only [mul_eq_zero]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
  rintro ((h | h | h) | h | h)
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
private theorem eigenvalue_fin5_iff_det (A : Matrix (Fin 5) (Fin 5) ℝ) (μ : ℝ) :
    (∃ w ≠ 0, A.mulVec w = μ • w) ↔ (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - A).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
private theorem speed_bounds_of_pos {c b g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    c - Real.sqrt (b ^ 2 + g * h) < c - |b| ∧ c - |b| ≤ c ∧ c ≤ c + |b| ∧
      c + |b| < c + Real.sqrt (b ^ 2 + g * h) := by
  have hlt : |b| < Real.sqrt (b ^ 2 + g * h) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have habs : 0 ≤ |b| := abs_nonneg _; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Real eigenvalues of `jacobianMinusPowell1D g U` for $g > 0$ and $h > 0$. -/
theorem eigenvalues_jacobianMinusPowell1D_iff {g : ℝ} {U : Fin 5 → ℝ}
    (hg : 0 < g) (hh : 0 < depthH U) (μ : ℝ) :
    (∃ w ≠ 0, (jacobianMinusPowell1D g U).mulVec w = μ • w) ↔
      μ ∈ ({velV U - Real.sqrt (magB U ^ 2 + g * depthH U), velV U - |magB U|, velV U,
        velV U + |magB U|, velV U + Real.sqrt (magB U ^ 2 + g * depthH U)} : Set ℝ) := by
  rw [eigenvalue_fin5_iff_det, det_charMatrix_jacobianMinusPowell1D]
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
    polynomial_roots_five (add_nonneg (sq_nonneg _) (mul_nonneg hg.le hh.le))
/-- Ordering of the 1-D fast magneto-gravity, Alfvén, and advection speeds for $g, h > 0$. -/
theorem waveSpeeds_strict_mono_1D {g : ℝ} {U : Fin 5 → ℝ} (hg : 0 < g) (hh : 0 < depthH U) :
    velV U - Real.sqrt (magB U ^ 2 + g * depthH U) < velV U - |magB U| ∧
      velV U - |magB U| ≤ velV U ∧ velV U ≤ velV U + |magB U| ∧
      velV U + |magB U| < velV U + Real.sqrt (magB U ^ 2 + g * depthH U) := by
  exact speed_bounds_of_pos hg hh

/-! ### Section 3.1: 2-D Godunov–Powell MRSW, $(A, B)$ Evolution, and Zonal Wave Speeds -/

/-- Consistent componentwise 2-D Godunov–Powell MRSW PDE system. -/
def IsPowellMRSW2DSolution (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (h u v a b : ℝ → ℝ × ℝ → ℝ) : Prop := ∀ t x y : ℝ,
  deriv (h · (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * u τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) ^ 2 + g / 2 * h t (ξ, y) ^ 2 -
      h t (ξ, y) * a t (ξ, y) ^ 2) x +
    deriv (fun η ↦ h t (x, η) * u t (x, η) * v t (x, η) -
      h t (x, η) * a t (x, η) * b t (x, η)) y =
    f y * h t (x, y) * v t (x, y) - g * h t (x, y) * deriv (Z ⟨·, y⟩) x - a t (x, y) *
      (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * v τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) * v t (ξ, y) -
      h t (ξ, y) * a t (ξ, y) * b t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η) ^ 2 + g / 2 * h t (x, η) ^ 2 -
      h t (x, η) * b t (x, η) ^ 2) y =
    -f y * h t (x, y) * u t (x, y) - g * h t (x, y) * deriv (Z ⟨x, ·⟩) y - b t (x, y) *
      (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * a τ (x, y)) t + deriv (fun η ↦ h t (x, η) * a t (x, η) *
      v t (x, η) - h t (x, η) * b t (x, η) * u t (x, η)) y = -u t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * b τ (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * b t (ξ, y) *
      u t (ξ, y) - h t (ξ, y) * a t (ξ, y) * v t (ξ, y)) x = -v t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y)
/-- Pointwise characterization of `IsPowellMRSW2DSolution`. -/
@[simp, grind =] theorem isPowellMRSW2DSolution_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (h u v a b : ℝ → ℝ × ℝ → ℝ) : IsPowellMRSW2DSolution g f Z h u v a b ↔ ∀ t x y : ℝ,
  deriv (h · (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η)) y = 0 ∧
  deriv (fun τ ↦ h τ (x, y) * u τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) ^ 2 + g / 2 * h t (ξ, y) ^ 2 -
      h t (ξ, y) * a t (ξ, y) ^ 2) x +
    deriv (fun η ↦ h t (x, η) * u t (x, η) * v t (x, η) -
      h t (x, η) * a t (x, η) * b t (x, η)) y =
    f y * h t (x, y) * v t (x, y) - g * h t (x, y) * deriv (Z ⟨·, y⟩) x - a t (x, y) *
      (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * v τ (x, y)) t +
    deriv (fun ξ ↦ h t (ξ, y) * u t (ξ, y) * v t (ξ, y) -
      h t (ξ, y) * a t (ξ, y) * b t (ξ, y)) x +
    deriv (fun η ↦ h t (x, η) * v t (x, η) ^ 2 + g / 2 * h t (x, η) ^ 2 -
      h t (x, η) * b t (x, η) ^ 2) y =
    -f y * h t (x, y) * u t (x, y) - g * h t (x, y) * deriv (Z ⟨x, ·⟩) y - b t (x, y) *
      (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * a τ (x, y)) t + deriv (fun η ↦ h t (x, η) * a t (x, η) *
      v t (x, η) - h t (x, η) * b t (x, η) * u t (x, η)) y = -u t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * b τ (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * b t (ξ, y) *
      u t (ξ, y) - h t (ξ, y) * a t (ξ, y) * v t (ξ, y)) x = -v t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) := by
  rfl

/-- Vector form of the 2-D Godunov–Powell MRSW system on `Fin 5 → ℝ`. -/
def IsPowellMRSW2DVectorSolution (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ → ℝ × ℝ → Fin 5 → ℝ) : Prop := ∀ t x y : ℝ,
  (fun i ↦ deriv (U · (x, y) i) t) + (fun i ↦ deriv (fun ξ ↦ flux2DX g (U t (ξ, y)) i) x) +
    (fun i ↦ deriv (fun η ↦ flux2DY g (U t (x, η)) i) y) =
    (powellMatrix2DX (U t (x, y))).mulVec (fun i ↦ deriv (fun ξ ↦ U t (ξ, y) i) x) +
      (powellMatrix2DY (U t (x, y))).mulVec (fun i ↦ deriv (fun η ↦ U t (x, η) i) y) +
      source2DX g (f y) (deriv (Z ⟨·, y⟩) x) (U t (x, y)) +
      source2DY g (f y) (deriv (Z ⟨x, ·⟩) y) (U t (x, y))
/-- Pointwise characterization of `IsPowellMRSW2DVectorSolution`. -/
@[simp, grind =] theorem isPowellMRSW2DVectorSolution_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ → ℝ × ℝ → Fin 5 → ℝ) : IsPowellMRSW2DVectorSolution g f Z U ↔ ∀ t x y : ℝ,
  (fun i ↦ deriv (U · (x, y) i) t) + (fun i ↦ deriv (fun ξ ↦ flux2DX g (U t (ξ, y)) i) x) +
    (fun i ↦ deriv (fun η ↦ flux2DY g (U t (x, η)) i) y) =
    (powellMatrix2DX (U t (x, y))).mulVec (fun i ↦ deriv (fun ξ ↦ U t (ξ, y) i) x) +
      (powellMatrix2DY (U t (x, y))).mulVec (fun i ↦ deriv (fun η ↦ U t (x, η) i) y) +
      source2DX g (f y) (deriv (Z ⟨·, y⟩) x) (U t (x, y)) +
      source2DY g (f y) (deriv (Z ⟨x, ·⟩) y) (U t (x, y)) := by rfl
/-- Equivalence of vector and component 2-D Godunov–Powell MRSW systems when $h \ne 0$. -/
theorem isPowellMRSW2DVectorSolution_mrswState_iff (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (h u v a b : ℝ → ℝ × ℝ → ℝ) (hh : ∀ t x y : ℝ, h t (x, y) ≠ 0) :
    IsPowellMRSW2DVectorSolution g f Z
        (fun t p ↦ mrswState (h t p) (u t p) (v t p) (a t p) (b t p)) ↔
      IsPowellMRSW2DSolution g f Z h u v a b := by
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [fin5_ext_iff]; simp only [flux2DY_apply]
  simp_rw [flux2DX_mrswState (hh t _ y), flux1D_mrswState (hh t x _)]
  simp only [Pi.add_apply, powellMatrix2DX_mulVec, powellMatrix2DY_mulVec, powellMatrix1D_mulVec,
    deriv_const, mrswState_zero, mrswState_one, mrswState_two, mrswState_three, mrswState_four,
    vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four, source2DX_zero, source2DX_one,
    source2DX_two, source2DX_three, source2DX_four, source2DY_zero, source2DY_one, source2DY_two,
    source2DY_three, source2DY_four, mul_div_cancel_left₀ _ (hh t x y)]
  exact ⟨fun ⟨e0, e1, e2, e3, e4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith⟩, fun ⟨e0, e1, e2, e3, e4⟩ ↦ ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith⟩⟩
private theorem hasDerivAt_snd_of_contDiff2 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (r₀ s₀ : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ G (r, s)) s₀)
      (fderiv ℝ (fderiv ℝ G) (r₀, s₀) (1, 0) (0, 1)) r₀ := by
  have hG1 := hG.differentiable (by decide)
  have hG2 := ((contDiff_succ_iff_fderiv (n := 1)).mp hG).2.2.differentiable (by decide)
  have hds (r : ℝ) : deriv (fun s ↦ G (r, s)) s₀ = fderiv ℝ G (r, s₀) (0, 1) :=
    ((hG1 (r, s₀)).hasFDerivAt.comp_hasDerivAt s₀
      ((hasDerivAt_const s₀ r).prodMk (hasDerivAt_id s₀))).deriv
  simp_rw [hds]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp_hasDerivAt r₀
    ((hG2 (r₀, s₀)).hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ s₀)))
private theorem deriv_commute_of_contDiff2 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (r₀ s₀ : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ G (r, s)) s₀) r₀ =
      deriv (fun s ↦ deriv (fun r ↦ G (r, s)) r₀) s₀ := by
  have hG1 := hG.differentiable (by decide)
  have hG2 := ((contDiff_succ_iff_fderiv (n := 1)).mp hG).2.2.differentiable (by decide)
  have hdr (s : ℝ) : deriv (fun r ↦ G (r, s)) r₀ = fderiv ℝ G (r₀, s) (1, 0) :=
    ((hG1 (r₀, s)).hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ s))).deriv
  have h2 : deriv (fun s ↦ deriv (fun r ↦ G (r, s)) r₀) s₀ =
      fderiv ℝ (fderiv ℝ G) (r₀, s₀) (0, 1) (1, 0) := by
    simp_rw [hdr]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp_hasDerivAt s₀
      ((hG2 (r₀, s₀)).hasFDerivAt.comp_hasDerivAt s₀
        ((hasDerivAt_const s₀ r₀).prodMk (hasDerivAt_id s₀)))).deriv
  rw [(hasDerivAt_snd_of_contDiff2 hG r₀ s₀).deriv, h2]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
private theorem deriv_neg_add_commute (Φ Ψ : ℝ → ℝ × ℝ → ℝ) (c t x y : ℝ)
    (hΦ : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2)
    (hΨ : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ Ψ q.1 q.2) :
    deriv (fun ξ ↦ -deriv (Φ · (ξ, y)) t + c * deriv (fun η ↦ Ψ t (ξ, η)) y) x =
      -deriv (fun τ ↦ deriv (fun ξ ↦ Φ τ (ξ, y)) x) t +
        c * deriv (fun η ↦ deriv (fun ξ ↦ Ψ t (ξ, η)) x) y := by
  have hcTX := hΦ.comp (by fun_prop : ContDiff ℝ 2 fun r : ℝ × ℝ ↦ (r.1, (r.2, y)))
  have hcXT := hΦ.comp (by fun_prop : ContDiff ℝ 2 fun r : ℝ × ℝ ↦ (r.2, (r.1, y)))
  have hcXY := hΨ.comp (by fun_prop : ContDiff ℝ 2 fun r : ℝ × ℝ ↦ (t, r))
  have hd1 :=
    (hasDerivAt_snd_of_contDiff2 (G := fun r ↦ Φ r.2 (r.1, y)) hcXT x t).differentiableAt
  have hd2 := (hasDerivAt_snd_of_contDiff2 (G := fun r ↦ Ψ t r) hcXY x y).differentiableAt
  have hadd : deriv (fun ξ ↦ -deriv (Φ · (ξ, y)) t + c * deriv (fun η ↦ Ψ t (ξ, η)) y) x =
      deriv (-(fun ξ ↦ deriv (Φ · (ξ, y)) t)) x +
        deriv (fun ξ ↦ c * deriv (fun η ↦ Ψ t (ξ, η)) y) x := deriv_add hd1.neg (hd2.const_mul c)
  rw [hadd, deriv.neg, deriv_const_mul c hd2,
    deriv_commute_of_contDiff2 (G := fun r ↦ Φ r.1 (r.2, y)) hcTX t x,
    deriv_commute_of_contDiff2 (G := fun r ↦ Ψ t r) hcXY x y]
private theorem magDeriv_single_eq (p q u v : ℝ → ℝ × ℝ → ℝ) (t x y : ℝ)
    (hp : ContDiff ℝ 2 fun r : ℝ × ℝ × ℝ ↦ p r.1 r.2)
    (hq : ContDiff ℝ 2 fun r : ℝ × ℝ × ℝ ↦ q r.1 r.2)
    (hu : ContDiff ℝ 2 fun r : ℝ × ℝ × ℝ ↦ u r.1 r.2)
    (hv : ContDiff ℝ 2 fun r : ℝ × ℝ × ℝ ↦ v r.1 r.2)
    (hEq : ∀ ξ : ℝ, deriv (p · (ξ, y)) t +
      deriv (fun η ↦ p t (ξ, η) * v t (ξ, η) - q t (ξ, η) * u t (ξ, η)) y =
      -u t (ξ, y) * (deriv (fun s ↦ p t (s, y)) ξ + deriv (fun η ↦ q t (ξ, η)) y)) :
    deriv (fun τ ↦ deriv (fun s ↦ p τ (s, y)) x) t +
      deriv (fun ξ ↦ u t (ξ, y) * deriv (fun s ↦ p t (s, y)) ξ -
        q t (ξ, y) * deriv (fun η ↦ u t (ξ, η)) y) x +
      deriv (fun η ↦ v t (x, η) * deriv (fun s ↦ p t (s, η)) x +
        p t (x, η) * deriv (fun ξ ↦ v t (ξ, η)) x) y = 0 := by
  have hDY {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (τ ξ η : ℝ) : _ :=
    ((hψ.comp (by fun_prop : ContDiff ℝ 2 fun s : ℝ ↦ (τ, (ξ, s)))).differentiable (by decide)) η
  have hDX {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (τ ξ η : ℝ) : _ :=
    ((hψ.comp (by fun_prop : ContDiff ℝ 2 fun s : ℝ ↦ (τ, (s, η)))).differentiable (by decide)) ξ
  have hpv := hp.mul hv; have hqu := hq.mul hu
  have hFx : (fun ξ ↦ u t (ξ, y) * deriv (fun s ↦ p t (s, y)) ξ -
        q t (ξ, y) * deriv (fun η ↦ u t (ξ, η)) y) =
      fun ξ ↦ -deriv (p · (ξ, y)) t + (-1) * deriv (fun η ↦ p t (ξ, η) * v t (ξ, η)) y := by
    ext ξ; have e := hEq ξ
    have hs := deriv_sub (hDY hpv t ξ y) (hDY hqu t ξ y)
    have hm := deriv_mul (hDY hq t ξ y) (hDY hu t ξ y)
    rw [Pi.sub_def] at hs; rw [Pi.mul_def] at hm; dsimp only [Function.comp_def] at hs hm
    have hc := mul_comm (deriv (fun η ↦ q t (ξ, η)) y) (u t (ξ, y)); linarith
  have hFy : (fun η ↦ v t (x, η) * deriv (fun s ↦ p t (s, η)) x +
        p t (x, η) * deriv (fun ξ ↦ v t (ξ, η)) x) =
      fun η ↦ deriv (fun ξ ↦ p t (ξ, η) * v t (ξ, η)) x := by
    ext η; have hm := deriv_mul (hDX hp t x η) (hDX hv t x η)
    rw [Pi.mul_def] at hm; dsimp only [Function.comp_def] at hm; rw [hm]; ring
  rw [hFx, hFy, deriv_neg_add_commute p (fun τ r ↦ p τ r * v τ r) (-1) t x y hp hpv]; ring
/-- For any $C^2$ solution of `IsPowellMRSW2DSolution`, $A = (h a)_x$ and $B = (h b)_y$ satisfy
$A_t + (u A - h b u_y)_x + (v A + h a v_x)_y = 0$,
$B_t + (u B + h b u_y)_x + (v B - h a v_x)_y = 0$, and divergence transport for $A + B$. -/
theorem IsPowellMRSW2DSolution.magDerivAB_evolution_and_div_transport {g : ℝ} {f : ℝ → ℝ}
    {Z : ℝ × ℝ → ℝ} {h u v a b : ℝ → ℝ × ℝ → ℝ} (hSol : IsPowellMRSW2DSolution g f Z h u v a b)
    (hh : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ h q.1 q.2)
    (hu : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2)
    (hv : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2)
    (ha : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ a q.1 q.2)
    (hb : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ b q.1 q.2) (t x y : ℝ) :
    let A (τ : ℝ) (p : ℝ × ℝ) := deriv (fun ξ ↦ h τ (ξ, p.2) * a τ (ξ, p.2)) p.1
    let B (τ : ℝ) (p : ℝ × ℝ) := deriv (fun η ↦ h τ (p.1, η) * b τ (p.1, η)) p.2
    deriv (A · (x, y)) t + deriv (fun ξ ↦ u t (ξ, y) * A t (ξ, y) -
        h t (ξ, y) * b t (ξ, y) * deriv (fun η ↦ u t (ξ, η)) y) x +
      deriv (fun η ↦ v t (x, η) * A t (x, η) +
        h t (x, η) * a t (x, η) * deriv (fun ξ ↦ v t (ξ, η)) x) y = 0 ∧
    deriv (B · (x, y)) t + deriv (fun ξ ↦ u t (ξ, y) * B t (ξ, y) +
        h t (ξ, y) * b t (ξ, y) * deriv (fun η ↦ u t (ξ, η)) y) x +
      deriv (fun η ↦ v t (x, η) * B t (x, η) -
        h t (x, η) * a t (x, η) * deriv (fun ξ ↦ v t (ξ, η)) x) y = 0 ∧
    deriv (fun τ ↦ A τ (x, y) + B τ (x, y)) t + deriv (fun ξ ↦ u t (ξ, y) *
      (A t (ξ, y) + B t (ξ, y))) x +
      deriv (fun η ↦ v t (x, η) * (A t (x, η) + B t (x, η))) y = 0 := by
  intro A B
  have hSw {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
      ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ ψ (q.1, (q.2.2, q.2.1)) :=
    hψ.comp (by fun_prop : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ (q.1, (q.2.2, q.2.1)))
  have eA := magDeriv_single_eq (fun τ r ↦ h τ r * a τ r) (fun τ r ↦ h τ r * b τ r) u v t x y
    (hh.mul ha) (hh.mul hb) hu hv (fun ξ ↦ (hSol t ξ y).2.2.2.1)
  have eB' := magDeriv_single_eq (fun τ r ↦ h τ (r.2, r.1) * b τ (r.2, r.1))
    (fun τ r ↦ h τ (r.2, r.1) * a τ (r.2, r.1)) (fun τ r ↦ v τ (r.2, r.1))
    (fun τ r ↦ u τ (r.2, r.1)) t y x (hSw (hh.mul hb)) (hSw (hh.mul ha)) (hSw hv) (hSw hu)
    (fun η ↦ by linarith [(hSol t x η).2.2.2.2])
  refine ⟨eA, by dsimp only [B]; linarith, ?_⟩
  let W (τ : ℝ) (r : ℝ × ℝ) := h τ r * a τ r * v τ r - h τ r * b τ r * u τ r
  have hW : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ W q.1 q.2 :=
    ((hh.mul ha).mul hv).sub ((hh.mul hb).mul hu)
  have huD : (fun ξ ↦ u t (ξ, y) * (A t (ξ, y) + B t (ξ, y))) = fun ξ ↦
      -deriv (fun τ ↦ h τ (ξ, y) * a τ (ξ, y)) t + (-1) * deriv (fun η ↦ W t (ξ, η)) y := by
    ext ξ; have e3 := (hSol t ξ y).2.2.2.1; dsimp only [A, B, W]; linarith
  have hvD : (fun η ↦ v t (x, η) * (A t (x, η) + B t (x, η))) = fun η ↦
      -deriv (fun τ ↦ h τ (x, η) * b τ (x, η)) t + 1 * deriv (fun ξ ↦ W t (ξ, η)) x := by
    ext η; have e4 := (hSol t x η).2.2.2.2
    rw [pi_sub_flip, deriv.neg] at e4; dsimp only [A, B, W]; linarith
  have hAt := hasDerivAt_snd_of_contDiff2 (G := fun r ↦ h r.1 (r.2, y) * a r.1 (r.2, y))
    ((hh.mul ha).comp (by fun_prop : ContDiff ℝ 2 fun r : ℝ × ℝ ↦ (r.1, (r.2, y)))) t x
  have hBt := hasDerivAt_snd_of_contDiff2 (G := fun r ↦ h r.1 (x, r.2) * b r.1 (x, r.2))
    ((hh.mul hb).comp (by fun_prop : ContDiff ℝ 2 fun r : ℝ × ℝ ↦ (r.1, (x, r.2)))) t y
  have ht : deriv (fun τ ↦ A τ (x, y) + B τ (x, y)) t =
      deriv (A · (x, y)) t + deriv (B · (x, y)) t :=
    deriv_add hAt.differentiableAt hBt.differentiableAt
  have hx := deriv_neg_add_commute (fun τ r ↦ h τ r * a τ r) W (-1) t x y (hh.mul ha) hW
  have hy := deriv_neg_add_commute (fun τ r ↦ h τ (r.2, r.1) * b τ (r.2, r.1))
    (fun τ r ↦ W τ (r.2, r.1)) 1 t y x (hSw (hh.mul hb)) (hSw hW)
  have hWsw := deriv_commute_of_contDiff2 (G := fun r : ℝ × ℝ ↦ W t r)
    (hW.comp (by fun_prop : ContDiff ℝ 2 fun r : ℝ × ℝ ↦ (t, r))) x y
  rw [huD, hvD, ht, hx, hy, hWsw]; dsimp only [A, B]; ring
/-- Zonal Jacobian $A^x(\bm U) = \frac{\partial\bm F^x}{\partial\bm U}(\bm U) - Q^x(\bm U)$. -/
noncomputable def jacobianMinusPowell2DX (g : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 1 => 2 * velU U | 1, 3 => -magA U | 2, 1 => velV U | 2, 2 => velU U
    | 2, 4 => -magA U | 3, 3 => velU U | 4, 1 => magB U | 4, 2 => -magA U | 4, 4 => velU U
    | 2, 0 => -velU U * velV U + magA U * magB U | 4, 0 => -magB U * velU U + magA U * velV U
    | 1, 0 => -velU U ^ 2 + g * depthH U + magA U ^ 2 | _, _ => 0
/-- Unfolding identity for `jacobianMinusPowell2DX`. -/
theorem jacobianMinusPowell2DX_def (g : ℝ) (U : Fin 5 → ℝ) :
    jacobianMinusPowell2DX g U = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1 | 1, 1 => 2 * velU U | 1, 3 => -magA U | 2, 1 => velV U | 2, 2 => velU U
      | 2, 4 => -magA U | 3, 3 => velU U | 4, 1 => magB U | 4, 2 => -magA U | 4, 4 => velU U
      | 2, 0 => -velU U * velV U + magA U * magB U | 4, 0 => -magB U * velU U + magA U * velV U
      | 1, 0 => -velU U ^ 2 + g * depthH U + magA U ^ 2 | _, _ => 0 := by rfl
/-- Action of `jacobianMinusPowell2DX` on a five-component perturbation vector. -/
@[simp, grind =] theorem jacobianMinusPowell2DX_mulVec (g : ℝ) (U dU : Fin 5 → ℝ) :
    (jacobianMinusPowell2DX g U).mulVec dU = vec5 (dU 1)
      ((-velU U ^ 2 + g * depthH U + magA U ^ 2) * dU 0 + 2 * velU U * dU 1 - magA U * dU 3)
      ((-velU U * velV U + magA U * magB U) * dU 0 + velV U * dU 1 +
        velU U * dU 2 - magA U * dU 4) (velU U * dU 3)
      ((-magB U * velU U + magA U * velV U) * dU 0 + magB U * dU 1 -
        magA U * dU 2 + velU U * dU 4) := by
  ext i; fin_cases i <;>
    simp [jacobianMinusPowell2DX, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- Fréchet derivative of `V ↦ flux2DX g V - (powellMatrix2DX U).mulVec V` at `U` (`U 0 ≠ 0`). -/
theorem hasFDerivAt_flux2DX_sub_powell (g : ℝ) {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt (fun V ↦ flux2DX g V - (powellMatrix2DX U).mulVec V)
      ((jacobianMinusPowell2DX g U).toLin'.toContinuousLinearMap) U := by
  have hFlux : HasFDerivAt (flux2DX g)
      ((jacobianMinusPowell2DX g U + powellMatrix2DX U).toLin'.toContinuousLinearMap) U := by
    refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i <;> dsimp <;>
      simp only [flux2DX_zero, flux2DX_one, flux2DX_two, flux2DX_three, flux2DX_four, sq]
    · exact (proj5 1).hasFDerivAt.congr_fderiv (by ext; simp [proj5, Matrix.toLin'_apply])
    · exact (((hasFDerivAt_mul_div_zero hU 1 1).add (hasFDerivAt_sq_zero (g / 2) U)).sub
        (hasFDerivAt_mul_div_zero hU 3 3)).congr_fderiv
        (by ext; simp [proj5, Matrix.toLin'_apply]; field_simp [hU]; ring)
    · exact ((hasFDerivAt_mul_div_zero hU 1 2).sub (hasFDerivAt_mul_div_zero hU 3 4)).congr_fderiv
        (by ext; simp [proj5, Matrix.toLin'_apply]; field_simp [hU]; ring)
    · exact (hasFDerivAt_const (0 : ℝ) U).congr_fderiv (by ext; simp [Matrix.toLin'_apply])
    · exact ((hasFDerivAt_mul_div_zero hU 4 1).sub (hasFDerivAt_mul_div_zero hU 3 2)).congr_fderiv
        (by ext; simp [proj5, Matrix.toLin'_apply]; field_simp [hU]; ring)
  have hLin := (powellMatrix2DX U).toLin'.toContinuousLinearMap.hasFDerivAt (x := U)
  exact (hFlux.sub hLin).congr_fderiv (by ext dU i; simp [Matrix.toLin'_apply])
/-- Characteristic determinant factorization of `jacobianMinusPowell2DX g U`. -/
theorem det_charMatrix_jacobianMinusPowell2DX (g μ : ℝ) (U : Fin 5 → ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jacobianMinusPowell2DX g U) =
      (μ - velU U) * ((μ - velU U) ^ 2 - magA U ^ 2) *
        ((μ - velU U) ^ 2 - (magA U ^ 2 + g * depthH U)) := by
  let M := μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jacobianMinusPowell2DX g U
  change M.det = _; rw [Matrix.det_succ_row M 3, Fin.sum_univ_five]
  have h0 : M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 ∧ M 3 4 = 0 := by simp [M, jacobianMinusPowell2DX]
  rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; simp only [mul_zero, zero_mul, zero_add, add_zero]
  let N := M.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove
  change (-1 : ℝ) ^ ((3 : ℕ) + 3) * M 3 3 * N.det = _
  have hN : N 0 2 = 0 ∧ N 0 3 = 0 := by simp [N, M, jacobianMinusPowell2DX, Fin.succAbove]
  rw [Matrix.det_succ_row_zero N, Fin.sum_univ_four, hN.1, hN.2]; simp only [mul_zero]
  rw [Matrix.det_fin_three (N.submatrix Fin.succ (0 : Fin 4).succAbove),
    Matrix.det_fin_three (N.submatrix Fin.succ (1 : Fin 4).succAbove)]
  simp only [N, M, jacobianMinusPowell2DX, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.succAbove]
  norm_num; ring
/-- Real eigenvalues of `jacobianMinusPowell2DX g U` for $g > 0$ and $h > 0$. -/
theorem eigenvalues_jacobianMinusPowell2DX_iff {g : ℝ} {U : Fin 5 → ℝ}
    (hg : 0 < g) (hh : 0 < depthH U) (μ : ℝ) :
    (∃ w ≠ 0, (jacobianMinusPowell2DX g U).mulVec w = μ • w) ↔
      μ ∈ ({velU U - Real.sqrt (magA U ^ 2 + g * depthH U), velU U - |magA U|, velU U,
        velU U + |magA U|, velU U + Real.sqrt (magA U ^ 2 + g * depthH U)} : Set ℝ) := by
  rw [eigenvalue_fin5_iff_det, det_charMatrix_jacobianMinusPowell2DX]
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
    polynomial_roots_five (add_nonneg (sq_nonneg _) (mul_nonneg hg.le hh.le))
/-- Ordering of the 2-D zonal fast magneto-gravity, Alfvén, and advection speeds. -/
theorem waveSpeeds_strict_mono_2DX {g : ℝ} {U : Fin 5 → ℝ} (hg : 0 < g) (hh : 0 < depthH U) :
    velU U - Real.sqrt (magA U ^ 2 + g * depthH U) < velU U - |magA U| ∧
      velU U - |magA U| ≤ velU U ∧ velU U ≤ velU U + |magA U| ∧
      velU U + |magA U| < velU U + Real.sqrt (magA U ^ 2 + g * depthH U) := by
  exact speed_bounds_of_pos hg hh

/-! ### Printed Sign Comparison and Counterexample for the 2-D Induction Subsystem -/

/-- Flipped-sign induction subsystem with $(h b u - h a v)_y$ and $(h a v - h b u)_x$. -/
def IsPrintedEq31Induction (h u v a b : ℝ → ℝ × ℝ → ℝ) : Prop := ∀ t x y : ℝ,
  deriv (fun τ ↦ h τ (x, y) * a τ (x, y)) t + deriv (fun η ↦ h t (x, η) * b t (x, η) *
      u t (x, η) - h t (x, η) * a t (x, η) * v t (x, η)) y = -u t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * b τ (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y) *
      v t (ξ, y) - h t (ξ, y) * b t (ξ, y) * u t (ξ, y)) x = -v t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y)
/-- Pointwise characterization of `IsPrintedEq31Induction`. -/
@[simp, grind =] theorem isPrintedEq31Induction_iff (h u v a b : ℝ → ℝ × ℝ → ℝ) :
    IsPrintedEq31Induction h u v a b ↔ ∀ t x y : ℝ,
  deriv (fun τ ↦ h τ (x, y) * a τ (x, y)) t + deriv (fun η ↦ h t (x, η) * b t (x, η) *
      u t (x, η) - h t (x, η) * a t (x, η) * v t (x, η)) y = -u t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) ∧
  deriv (fun τ ↦ h τ (x, y) * b τ (x, y)) t + deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y) *
      v t (ξ, y) - h t (ξ, y) * b t (ξ, y) * u t (ξ, y)) x = -v t (x, y) *
    (deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x + deriv (fun η ↦ h t (x, η) * b t (x, η)) y) := by
  rfl
/-- `IsPrintedEq31Induction` matches `IsPowellMRSW2DSolution` iff $(h a v - h b u)_{x,y} = 0$. -/
theorem IsPowellMRSW2DSolution.isPrintedEq31Induction_iff {g : ℝ} {f : ℝ → ℝ}
    {Z : ℝ × ℝ → ℝ} {h u v a b : ℝ → ℝ × ℝ → ℝ} (hSol : IsPowellMRSW2DSolution g f Z h u v a b) :
    IsPrintedEq31Induction h u v a b ↔ ∀ t x y : ℝ,
      deriv (fun η ↦ h t (x, η) * a t (x, η) * v t (x, η) -
        h t (x, η) * b t (x, η) * u t (x, η)) y = 0 ∧
      deriv (fun ξ ↦ h t (ξ, y) * b t (ξ, y) * u t (ξ, y) -
        h t (ξ, y) * a t (ξ, y) * v t (ξ, y)) x = 0 := by
  refine ⟨fun hP t x y ↦ ?_, fun hZ t x y ↦ ?_⟩
  · obtain ⟨_, _, _, e3, e4⟩ := hSol t x y; obtain ⟨p3, p4⟩ := hP t x y
    rw [pi_sub_flip, deriv.neg] at p3; rw [pi_sub_flip, deriv.neg] at p4
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨_, _, _, e3, e4⟩ := hSol t x y; obtain ⟨z3, z4⟩ := hZ t x y
    rw [pi_sub_flip, deriv.neg, z3, pi_sub_flip, deriv.neg, z4]; exact ⟨by linarith, by linarith⟩
/-- Smooth ($C^\infty$) divergence-free 2-D solution refuting `IsPrintedEq31Induction`. -/
theorem exists_smooth_divFree_powell2D_not_printedEq31 :
    ∃ (g : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (h u v a b : ℝ → ℝ × ℝ → ℝ),
    0 < g ∧ (∀ t x y : ℝ, h t (x, y) = 1) ∧
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ h q.1 q.2) ∧ ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2) ∧
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2) ∧ ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ a q.1 q.2) ∧
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ b q.1 q.2) ∧
    (∀ t x y : ℝ, deriv (fun ξ ↦ h t (ξ, y) * a t (ξ, y)) x +
      deriv (fun η ↦ h t (x, η) * b t (x, η)) y = 0) ∧
    IsMRSW2DConsSolution g f Z h u v a b ∧
    IsPowellMRSW2DVectorSolution g f Z
      (fun t p ↦ mrswState (h t p) (u t p) (v t p) (a t p) (b t p)) ∧
    ¬ IsPrintedEq31Induction h u v a b := by
  have hdLin (r c : ℝ) : deriv (fun τ : ℝ ↦ τ + c) r = 1 := ((hasDerivAt_id r).add_const c).deriv
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 1, fun t p ↦ t + p.2, fun _ _ ↦ 0,
    fun t p ↦ t + p.2, fun _ _ ↦ 1, one_pos, fun _ _ _ ↦ rfl, by fun_prop, by fun_prop,
    by fun_prop, by fun_prop, by fun_prop, fun _ _ _ ↦ by simp [deriv_const],
    fun t _ y ↦ by simp [deriv_const, hdLin t y], ?_, ?_⟩
  · rw [isPowellMRSW2DVectorSolution_mrswState_iff _ _ _ _ _ _ _ _ (fun _ _ _ ↦ one_ne_zero)]
    intro t _ y; simp [deriv_const, hdLin t y]
  · intro hPrint; have h00 := (hPrint 0 0 0).1
    have hd0 : deriv (fun τ : ℝ ↦ τ) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
    simp [deriv_const, hd0] at h00

end Papers.arxiv_2312_02881

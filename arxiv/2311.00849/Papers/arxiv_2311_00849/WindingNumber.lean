module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Guo, Shanhui Fan, "Winding number
   criterion for the origin to belong to the numerical range of a matrix on a loop of matrices",
   arXiv:2311.00849, https://arxiv.org/abs/2311.00849. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Winding Numbers of Closed Paths in `ℂ` and Matrix Loops in `GL(n, ℂ)`

This module formalizes Section 2 (Definitions 1 and 2, Eqs. (9)–(14)) and the winding-number
properties used in Section 3 (Eqs. (20) and (29)–(30)) of Cheng Guo and Shanhui Fan,
*Winding number criterion for the origin to belong to the numerical range of a matrix on a loop
of matrices* (`arXiv:2311.00849v1`), proved under standard Lean axioms.

## Main Definitions and Results

- `polarCover`: the polar covering map `(ρ, s) ↦ ρ * exp(2πis)` (Definition 1, Eq. (10)).
- `IsPolarLift`: predicate asserting that `s : ℝ → ℝ` is a continuous polar angle lift of
  `γ : ℝ → ℂ` on `[a, b]` (Definition 1, Eqs. (9)–(10)).
- `exists_isPolarLift`: existence of a continuous polar lift `s` for any continuous
  nonvanishing path `γ` on `[a, b]`, constructed by lifting the normalized loop in `Circle`
  through `AddCircle (1 : ℝ)`.
- `loopWinding` and `IsPolarLift.sub_eq_loopWinding`: winding number `wn(γ) ∈ ℤ` of a closed
  continuous nonvanishing path on `[a, b]` via `AddCircle.windingNumber`, and its equality
  `wn(γ) = s(b) - s(a)` (Definition 1, Eq. (9)).
- `loopWinding_const`, `loopWinding_mul`, `loopWinding_finset_prod` (Eq. (20)),
  `loopConcat` (Eq. (29)), `loopWinding_loopConcat` (Eq. (30)),
  `loopWinding_exp_two_pi_mul_I_mul_int`, and `loopWinding_eq_zero_of_convex_avoid`.
- `loopWinding_eq_integral`: integral formula `wn(γ) = (2πi)⁻¹ ∫_a^b γ(t)⁻¹ γ'(t) dt` (Eq. (11)).
- `matrixLoopWinding`, `matrixLoopWinding_eq_integral`, and
  `matrixLoopWinding_eq_integral_trace`: matrix loop winding number `wn(A) := wn(det A)` and its
  integral and Jacobi trace formulas (Definition 2, Eqs. (12)–(14)).
-/

@[expose] public section

namespace Papers.arxiv_2311_00849

open scoped unitInterval Topology

section PolarLift

/-- The polar covering map `p : ℝ × ℝ → ℂ`, `(ρ₀, s₀) ↦ ρ₀ * exp(2πi s₀)`
(Definition 1, Eq. (10) of `arXiv:2311.00849v1`). -/
noncomputable def polarCover (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ))

@[simp]
theorem polarCover_apply (ρ s : ℝ) :
    polarCover (ρ, s) = (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) :=
  rfl

/-- `IsPolarLift γ a b s` means that `s : ℝ → ℝ` is continuous on `[a, b]` and lifts the angular
part of `γ : ℝ → ℂ` on `[a, b]` via `γ(t) = ‖γ(t)‖ * exp(2πi s(t))`
(Definition 1, Eqs. (9)–(10) of `arXiv:2311.00849v1`). -/
def IsPolarLift (γ : ℝ → ℂ) (a b : ℝ) (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s t : ℂ))

theorem isPolarLift_def {γ : ℝ → ℂ} {a b : ℝ} {s : ℝ → ℝ} :
    IsPolarLift γ a b s ↔
      ContinuousOn s (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s t : ℂ)) :=
  Iff.rfl

theorem IsPolarLift.continuousOn {γ : ℝ → ℂ} {a b : ℝ} {s : ℝ → ℝ} (hs : IsPolarLift γ a b s) :
    ContinuousOn s (Set.Icc a b) :=
  hs.1

theorem IsPolarLift.spec {γ : ℝ → ℂ} {a b : ℝ} {s : ℝ → ℝ} (hs : IsPolarLift γ a b s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    γ t = (‖γ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s t : ℂ)) :=
  hs.2 t ht

/-- Affine reparameterization `t ↦ a + (b - a) * t` from `[0, 1]` onto `[a, b]`. -/
def affineParam (a b : ℝ) (t : I) : ℝ :=
  a + (b - a) * (t : ℝ)

lemma continuous_affineParam (a b : ℝ) : Continuous (affineParam a b) := by
  unfold affineParam
  fun_prop

lemma affineParam_zero (a b : ℝ) : affineParam a b 0 = a := by
  simp [affineParam]

lemma affineParam_one (a b : ℝ) : affineParam a b 1 = b := by
  simp [affineParam]

lemma affineParam_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : I) :
    affineParam a b t ∈ Set.Icc a b := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · dsimp [affineParam]
    nlinarith
  · dsimp [affineParam]
    nlinarith

/-- Radial normalization `z / ‖z‖` on the unit circle `Circle` for `z ≠ 0`. -/
noncomputable def normalizedCirclePoint (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

lemma coe_normalizedCirclePoint (z : ℂ) (hz : z ≠ 0) :
    (normalizedCirclePoint z hz : ℂ) = z / (‖z‖ : ℂ) :=
  rfl

/-- Normalized continuous path in `AddCircle (1 : ℝ)` associated to a continuous nonvanishing
path `γ` on `[a, b]`. -/
noncomputable def normalizedAddCircleMap {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0) : C(I, AddCircle (1 : ℝ)) where
  toFun t :=
    (AddCircle.homeomorphCircle one_ne_zero).symm
      (normalizedCirclePoint (γ (affineParam a b t)) (hne _ (affineParam_mem_Icc hab t)))
  continuous_toFun := by
    refine (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    have hγt : Continuous (fun t : I ↦ γ (affineParam a b t)) :=
      hcont.comp_continuous (continuous_affineParam a b) (affineParam_mem_Icc hab)
    have hnorm : ∀ t : I, (‖γ (affineParam a b t)‖ : ℂ) ≠ 0 := fun t ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ (affineParam_mem_Icc hab t)))
    exact hγt.div (Complex.continuous_ofReal.comp hγt.norm) hnorm

/-- Every continuous nonvanishing path `γ : [a, b] → ℂ \ {0}` admits a continuous polar angle
lift `s : ℝ → ℝ` with `γ(t) = ‖γ(t)‖ * exp(2πi s(t))` on `[a, b]`. -/
theorem exists_isPolarLift {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0) :
    ∃ s : ℝ → ℝ, IsPolarLift γ a b s := by
  let c : C(I, AddCircle (1 : ℝ)) := normalizedAddCircleMap hab hcont hne
  let f : C(I, ℝ) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath c (Quotient.out (c 0))
      (Quotient.out_eq' (c 0)).symm
  have hf_lift : ∀ t : I, ((f t : ℝ) : AddCircle (1 : ℝ)) = c t := fun t ↦
    congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts c _ _) t
  have hf_exp : ∀ t : I,
      γ (affineParam a b t) =
        (‖γ (affineParam a b t)‖ : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (f t : ℂ)) := by
    intro t
    have h1 := congrArg (AddCircle.homeomorphCircle one_ne_zero) (hf_lift t)
    dsimp [c, normalizedAddCircleMap] at h1
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one] at h1
    have h2 : (Circle.exp (2 * Real.pi * f t) : ℂ) =
        (normalizedCirclePoint (γ (affineParam a b t)) (hne _ (affineParam_mem_Icc hab t)) : ℂ) :=
      congrArg Subtype.val h1
    rw [Circle.coe_exp, coe_normalizedCirclePoint] at h2
    have hnorm_ne : (‖γ (affineParam a b t)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ (affineParam_mem_Icc hab t)))
    have harg : ((2 * Real.pi * f t : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (f t : ℂ) := by
      push_cast
      ring
    rw [harg] at h2
    exact (div_eq_iff hnorm_ne).mp h2.symm |>.trans (mul_comm _ _)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ ↦ f 0, continuousOn_const, fun t ht ↦ ?_⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht
    subst ht
    simpa [affineParam_zero] using hf_exp 0
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    let proj : ℝ → I := fun t ↦ Set.projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))
    have hproj_cont : Continuous proj := by
      dsimp [proj]
      fun_prop
    refine ⟨fun t ↦ f (proj t), (f.continuous.comp hproj_cont).continuousOn, fun t ht ↦ ?_⟩
    have h01 : (t - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab), ?_⟩
      exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 a)
    have hproj : (proj t : ℝ) = (t - a) / (b - a) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h01)
    have hτ : affineParam a b (proj t) = t := by
      dsimp [affineParam]
      rw [hproj, mul_div_cancel₀ _ hba, add_sub_cancel]
    simpa [hτ] using hf_exp (proj t)

end PolarLift

section WindingNumber

/-- Closed loop in `AddCircle (1 : ℝ)` obtained by radially normalizing a closed continuous
nonvanishing path `γ` on `[a, b]`. -/
noncomputable def closedUnitAddCircleLoop {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hclosed : γ a = γ b) (hcont : ContinuousOn γ (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0) :
    Path
      ((AddCircle.homeomorphCircle one_ne_zero).symm
        (normalizedCirclePoint (γ a) (hne a (Set.left_mem_Icc.mpr hab))))
      ((AddCircle.homeomorphCircle one_ne_zero).symm
        (normalizedCirclePoint (γ a) (hne a (Set.left_mem_Icc.mpr hab)))) where
  toContinuousMap := normalizedAddCircleMap hab hcont hne
  source' := by
    dsimp [normalizedAddCircleMap]
    congr 2
    simp [affineParam_zero]
  target' := by
    dsimp [normalizedAddCircleMap]
    congr 2
    simp [affineParam_one, hclosed]

/-- Winding number `wn(γ) ∈ ℤ` of a closed continuous nonvanishing path `γ : [a, b] → ℂ \ {0}`
around the origin, defined via `AddCircle.windingNumber` on the normalized loop in
`AddCircle (1 : ℝ)` (and `0` outside the closed nonvanishing domain). -/
noncomputable def loopWinding (γ : ℝ → ℂ) (a b : ℝ) : ℤ := by
  classical
  exact if h : a ≤ b ∧ γ a = γ b ∧ ContinuousOn γ (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, γ t ≠ 0 then
    AddCircle.windingNumber
      (.of (.mk (closedUnitAddCircleLoop h.1 h.2.1 h.2.2.1 h.2.2.2)))
  else
    0

/-- For any continuous polar lift `s` of a closed continuous nonvanishing path `γ` on `[a, b]`,
`wn(γ) = s(b) - s(a)` (Definition 1, Eq. (9) of `arXiv:2311.00849v1`). -/
theorem IsPolarLift.sub_eq_loopWinding {γ : ℝ → ℂ} {a b : ℝ} {s : ℝ → ℝ}
    (hs : IsPolarLift γ a b s) (hab : a ≤ b) (hclosed : γ a = γ b)
    (hcont : ContinuousOn γ (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0) :
    (loopWinding γ a b : ℝ) = s b - s a := by
  have hw : loopWinding γ a b =
      AddCircle.windingNumber (.of (.mk (closedUnitAddCircleLoop hab hclosed hcont hne))) := by
    dsimp [loopWinding]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨hab, hclosed, hcont, hne⟩)
  rw [hw]
  let f : C(I, ℝ) :=
    ⟨fun t ↦ s (affineParam a b t),
      hs.1.comp_continuous (continuous_affineParam a b) (affineParam_mem_Icc hab)⟩
  have hf : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ f = closedUnitAddCircleLoop hab hclosed hcont hne := by
    ext t
    change ((f t : ℝ) : AddCircle (1 : ℝ)) = (closedUnitAddCircleLoop hab hclosed hcont hne) t
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    change (AddCircle.homeomorphCircle one_ne_zero)
        ((s (affineParam a b t) : ℝ) : AddCircle (1 : ℝ)) =
      (AddCircle.homeomorphCircle one_ne_zero) (normalizedAddCircleMap hab hcont hne t)
    dsimp [normalizedAddCircleMap]
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one]
    apply Subtype.ext
    rw [Circle.coe_exp, coe_normalizedCirclePoint]
    have hnorm_ne : (‖γ (affineParam a b t)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ (affineParam_mem_Icc hab t)))
    have hspec := hs.2 _ (affineParam_mem_Icc hab t)
    have harg : ((2 * Real.pi * s (affineParam a b t) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (s (affineParam a b t) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact (div_eq_iff hnorm_ne).mpr (hspec.trans (mul_comm _ _)) |>.symm
  have hdiv := AddCircle.windingNumber_eq_div (closedUnitAddCircleLoop hab hclosed hcont hne) f hf
  simpa [f, affineParam_zero, affineParam_one] using hdiv

/-- Congruence of `loopWinding` for paths agreeing pointwise on `[a, b]`. -/
theorem loopWinding_congr {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : Set.EqOn γ₁ γ₂ (Set.Icc a b)) :
    loopWinding γ₁ a b = loopWinding γ₂ a b := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  by_cases h₁ : a ≤ b ∧ γ₁ a = γ₁ b ∧ ContinuousOn γ₁ (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b, γ₁ t ≠ 0
  · obtain ⟨_, hcl₁, hc₁, hne₁⟩ := h₁
    have hcl₂ : γ₂ a = γ₂ b := by rw [← h ha, ← h hb, hcl₁]
    have hc₂ : ContinuousOn γ₂ (Set.Icc a b) := hc₁.congr h.symm
    have hne₂ : ∀ t ∈ Set.Icc a b, γ₂ t ≠ 0 := fun t ht ↦ by
      rw [← h ht]
      exact hne₁ t ht
    obtain ⟨s, hs₁⟩ := exists_isPolarLift hab hc₁ hne₁
    have hs₂ : IsPolarLift γ₂ a b s := ⟨hs₁.1, fun t ht ↦ by rw [← h ht]; exact hs₁.2 t ht⟩
    have hsub₁ := hs₁.sub_eq_loopWinding hab hcl₁ hc₁ hne₁
    have hsub₂ := hs₂.sub_eq_loopWinding hab hcl₂ hc₂ hne₂
    exact Int.cast_injective (hsub₁.trans hsub₂.symm)
  · have h₂ : ¬ (a ≤ b ∧ γ₂ a = γ₂ b ∧ ContinuousOn γ₂ (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, γ₂ t ≠ 0) := by
      intro ⟨_, hcl₂, hc₂, hne₂⟩
      refine h₁ ⟨hab, ?_, hc₂.congr h, fun t ht ↦ ?_⟩
      · rw [h ha, h hb, hcl₂]
      · rw [h ht]
        exact hne₂ t ht
    dsimp [loopWinding]
    rw [dite_eq_right, dite_eq_right]
    · intro h
      exact False.elim (h₂ h)
    · intro h
      exact False.elim (h₁ h)

/-- A constant nonvanishing loop has winding number `0`. -/
theorem loopWinding_const {a b : ℝ} (hab : a ≤ b) {c : ℂ} (hc : c ≠ 0) :
    loopWinding (fun _ ↦ c) a b = 0 := by
  have hs : IsPolarLift (fun _ ↦ c) a b (fun _ ↦ Complex.arg c / (2 * Real.pi)) := by
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have harg : 2 * Real.pi * Complex.I * ((Complex.arg c / (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.arg c : ℂ) * Complex.I := by
      push_cast
      field_simp [h2pi]
    rw [harg, Complex.norm_mul_exp_arg_mul_I]
  have hsub := hs.sub_eq_loopWinding hab rfl continuousOn_const (fun _ _ ↦ hc)
  have hcast : ((loopWinding (fun _ ↦ c) a b : ℤ) : ℝ) = (0 : ℤ) := by
    simpa using hsub
  exact Int.cast_injective hcast

/-- The winding number of a pointwise product of two closed continuous nonvanishing loops is
the sum of their winding numbers. -/
theorem loopWinding_mul {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h₁ : γ₁ a = γ₁ b) (h₂ : γ₂ a = γ₂ b)
    (hc₁ : ContinuousOn γ₁ (Set.Icc a b)) (hc₂ : ContinuousOn γ₂ (Set.Icc a b))
    (hne₁ : ∀ t ∈ Set.Icc a b, γ₁ t ≠ 0) (hne₂ : ∀ t ∈ Set.Icc a b, γ₂ t ≠ 0) :
    loopWinding (fun t ↦ γ₁ t * γ₂ t) a b = loopWinding γ₁ a b + loopWinding γ₂ a b := by
  obtain ⟨s₁, hs₁⟩ := exists_isPolarLift hab hc₁ hne₁
  obtain ⟨s₂, hs₂⟩ := exists_isPolarLift hab hc₂ hne₂
  have hs : IsPolarLift (fun t ↦ γ₁ t * γ₂ t) a b (fun t ↦ s₁ t + s₂ t) := by
    refine ⟨hs₁.1.add hs₂.1, fun t ht ↦ ?_⟩
    dsimp only
    have hexp : 2 * Real.pi * Complex.I * ((s₁ t + s₂ t : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (s₁ t : ℂ) + 2 * Real.pi * Complex.I * (s₂ t : ℂ) := by
      push_cast
      ring
    calc γ₁ t * γ₂ t
        = ((‖γ₁ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s₁ t : ℂ))) *
            ((‖γ₂ t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s₂ t : ℂ))) := by
          conv_lhs => rw [hs₁.2 t ht, hs₂.2 t ht]
      _ = ((‖γ₁ t‖ * ‖γ₂ t‖ : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (s₁ t : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (s₂ t : ℂ))) := by
          push_cast
          ring
      _ = (‖γ₁ t * γ₂ t‖ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((s₁ t + s₂ t : ℝ) : ℂ)) := by
          rw [norm_mul, Complex.ofReal_mul, ← Complex.exp_add, hexp]
  have hmul_closed : γ₁ a * γ₂ a = γ₁ b * γ₂ b := by rw [h₁, h₂]
  have hmul_cont : ContinuousOn (fun t ↦ γ₁ t * γ₂ t) (Set.Icc a b) := hc₁.mul hc₂
  have hmul_ne : ∀ t ∈ Set.Icc a b, γ₁ t * γ₂ t ≠ 0 := fun t ht ↦
    mul_ne_zero (hne₁ t ht) (hne₂ t ht)
  have hsub := hs.sub_eq_loopWinding hab hmul_closed hmul_cont hmul_ne
  have hsub₁ := hs₁.sub_eq_loopWinding hab h₁ hc₁ hne₁
  have hsub₂ := hs₂.sub_eq_loopWinding hab h₂ hc₂ hne₂
  have hcast : ((loopWinding (fun t ↦ γ₁ t * γ₂ t) a b : ℤ) : ℝ) =
      ((loopWinding γ₁ a b + loopWinding γ₂ a b : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_injective hcast

/-- The winding number of a finite pointwise product of closed continuous nonvanishing loops is
the sum of their winding numbers (Section 3, Eq. (20) of `arXiv:2311.00849v1`). -/
theorem loopWinding_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ}
    (hab : a ≤ b) (hclosed : ∀ j ∈ S, f j a = f j b)
    (hcont : ∀ j ∈ S, ContinuousOn (f j) (Set.Icc a b))
    (hne : ∀ j ∈ S, ∀ t ∈ Set.Icc a b, f j t ≠ 0) :
    loopWinding (fun t ↦ ∏ j ∈ S, f j t) a b = ∑ j ∈ S, loopWinding (f j) a b := by
  classical
  have h_all :
      (∏ j ∈ S, f j a) = (∏ j ∈ S, f j b) ∧
      ContinuousOn (fun t ↦ ∏ j ∈ S, f j t) (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, (∏ j ∈ S, f j t) ≠ 0) ∧
      loopWinding (fun t ↦ ∏ j ∈ S, f j t) a b = ∑ j ∈ S, loopWinding (f j) a b := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨rfl, continuousOn_const, fun _ _ ↦ one_ne_zero, ?_⟩
      simpa using loopWinding_const hab (one_ne_zero : (1 : ℂ) ≠ 0)
    | @insert i S hi ih =>
      have hclosed_S : ∀ j ∈ S, f j a = f j b := fun j hj ↦
        hclosed j (Finset.mem_insert_of_mem hj)
      have hcont_S : ∀ j ∈ S, ContinuousOn (f j) (Set.Icc a b) := fun j hj ↦
        hcont j (Finset.mem_insert_of_mem hj)
      have hne_S : ∀ j ∈ S, ∀ t ∈ Set.Icc a b, f j t ≠ 0 := fun j hj t ht ↦
        hne j (Finset.mem_insert_of_mem hj) t ht
      obtain ⟨hprod_closed, hprod_cont, hprod_ne, hprod_wn⟩ := ih hclosed_S hcont_S hne_S
      have hi_closed : f i a = f i b := hclosed i (Finset.mem_insert_self i S)
      have hi_cont : ContinuousOn (f i) (Set.Icc a b) := hcont i (Finset.mem_insert_self i S)
      have hi_ne : ∀ t ∈ Set.Icc a b, f i t ≠ 0 := hne i (Finset.mem_insert_self i S)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Finset.prod_insert hi]
        rw [hi_closed, hprod_closed]
      · simp only [Finset.prod_insert hi]
        exact hi_cont.mul hprod_cont
      · intro t ht
        simp only [Finset.prod_insert hi]
        exact mul_ne_zero (hi_ne t ht) (hprod_ne t ht)
      · have hmul := loopWinding_mul hab hi_closed hprod_closed hi_cont hprod_cont hi_ne hprod_ne
        simp only [Finset.prod_insert hi, Finset.sum_insert hi]
        rw [hmul, hprod_wn]
  exact h_all.2.2.2

/-- Concatenation of two loops `γ₁, γ₂ : [0, 1] → ℂ` (Section 3, Eq. (29) of
`arXiv:2311.00849v1`). -/
noncomputable def loopConcat (γ₁ γ₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

theorem loopConcat_apply_le {γ₁ γ₂ : ℝ → ℂ} {t : ℝ} (ht : t ≤ 1 / 2) :
    loopConcat γ₁ γ₂ t = γ₁ (2 * t) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

theorem loopConcat_apply_gt {γ₁ γ₂ : ℝ → ℂ} {t : ℝ} (ht : ¬ t ≤ 1 / 2) :
    loopConcat γ₁ γ₂ t = γ₂ (2 * t - 1) :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim (ht hle)

/-- Additivity of the winding number under loop concatenation `γ₁ ⋆ γ₂` on `[0, 1]`
(Section 3, Eq. (30) of `arXiv:2311.00849v1`). -/
theorem loopWinding_loopConcat {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : γ₁ 0 = γ₁ 1) (h₂ : γ₂ 0 = γ₂ 1) (hjoin : γ₁ 1 = γ₂ 0)
    (hc₁ : ContinuousOn γ₁ (Set.Icc 0 1)) (hc₂ : ContinuousOn γ₂ (Set.Icc 0 1))
    (hne₁ : ∀ t ∈ Set.Icc 0 1, γ₁ t ≠ 0) (hne₂ : ∀ t ∈ Set.Icc 0 1, γ₂ t ≠ 0) :
    loopWinding (loopConcat γ₁ γ₂) 0 1 = loopWinding γ₁ 0 1 + loopWinding γ₂ 0 1 := by
  obtain ⟨s₁, hs₁⟩ := exists_isPolarLift zero_le_one hc₁ hne₁
  obtain ⟨s₂, hs₂⟩ := exists_isPolarLift zero_le_one hc₂ hne₂
  have h01_0 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h01_1 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((s₂ 0 - s₁ 1 : ℝ) : ℂ)) = 1 := by
    have hsp1 := hs₁.2 1 h01_1
    have hsp2 := hs₂.2 0 h01_0
    rw [hjoin] at hsp1
    have hnorm_eq : (‖γ₂ 0‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne₂ 0 h01_0))
    have heq : Complex.exp (2 * Real.pi * Complex.I * (s₁ 1 : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (s₂ 0 : ℂ)) :=
      mul_left_cancel₀ hnorm_eq (hsp1.symm.trans hsp2)
    have hdiff : 2 * Real.pi * Complex.I * ((s₂ 0 - s₁ 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (s₂ 0 : ℂ) - 2 * Real.pi * Complex.I * (s₁ 1 : ℂ) := by
      push_cast
      ring
    rw [hdiff, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_eq
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm' : ((s₂ 0 - s₁ 1 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hm
  have hm_real : s₂ 0 - s₁ 1 = (m : ℝ) :=
    Complex.ofReal_injective (mul_right_cancel₀ h2piI hm')
  let s : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then s₁ (2 * t) else s₂ (2 * t - 1) - (m : ℝ)
  have hs_join : s₁ (2 * (1 / 2)) = s₂ (2 * (1 / 2) - 1) - (m : ℝ) := by
    norm_num
    linarith
  have hcompl : (Set.Iic (1 / 2 : ℝ))ᶜ = Set.Ioi (1 / 2) := Set.compl_Iic
  have hs_cont : ContinuousOn s (Set.Icc 0 1) := by
    refine ContinuousOn.if (fun t ht ↦ ?_) ?_ ?_
    · rcases ht with ⟨_, hfr⟩
      change t ∈ frontier (Set.Iic (1 / 2)) at hfr
      rw [frontier_Iic] at hfr
      subst hfr
      exact hs_join
    · refine hs₁.1.comp (by fun_prop) fun t ht ↦ ?_
      rcases ht with ⟨ht01, hcl⟩
      change t ∈ closure (Set.Iic (1 / 2)) at hcl
      rw [closure_Iic] at hcl
      have hle : t ≤ 1 / 2 := hcl
      exact ⟨by linarith [ht01.1], by linarith⟩
    · refine (hs₂.1.comp (by fun_prop) fun t ht ↦ ?_).sub continuousOn_const
      rcases ht with ⟨ht01, hcl⟩
      have hcl' : t ∈ closure (Set.Ioi (1 / 2 : ℝ)) := hcompl ▸ hcl
      rw [closure_Ioi] at hcl'
      have hge : 1 / 2 ≤ t := hcl'
      exact ⟨by linarith, by linarith [ht01.2]⟩
  have hcat_cont : ContinuousOn (loopConcat γ₁ γ₂) (Set.Icc 0 1) := by
    refine ContinuousOn.if (fun t ht ↦ ?_) ?_ ?_
    · rcases ht with ⟨_, hfr⟩
      change t ∈ frontier (Set.Iic (1 / 2)) at hfr
      rw [frontier_Iic] at hfr
      subst hfr
      norm_num [hjoin]
    · refine hc₁.comp (by fun_prop) fun t ht ↦ ?_
      rcases ht with ⟨ht01, hcl⟩
      change t ∈ closure (Set.Iic (1 / 2)) at hcl
      rw [closure_Iic] at hcl
      have hle : t ≤ 1 / 2 := hcl
      exact ⟨by linarith [ht01.1], by linarith⟩
    · refine hc₂.comp (by fun_prop) fun t ht ↦ ?_
      rcases ht with ⟨ht01, hcl⟩
      have hcl' : t ∈ closure (Set.Ioi (1 / 2 : ℝ)) := hcompl ▸ hcl
      rw [closure_Ioi] at hcl'
      have hge : 1 / 2 ≤ t := hcl'
      exact ⟨by linarith, by linarith [ht01.2]⟩
  have hcat_closed : loopConcat γ₁ γ₂ 0 = loopConcat γ₁ γ₂ 1 := by
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    rw [loopConcat_apply_le h0, loopConcat_apply_gt h1]
    norm_num [h₁, hjoin, h₂]
  have hcat_ne : ∀ t ∈ Set.Icc 0 1, loopConcat γ₁ γ₂ t ≠ 0 := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · rw [loopConcat_apply_le hle]
      exact hne₁ _ ⟨by linarith [ht.1], by linarith⟩
    · rw [loopConcat_apply_gt hle]
      exact hne₂ _ ⟨by linarith, by linarith [ht.2]⟩
  have hs_lift : IsPolarLift (loopConcat γ₁ γ₂) 0 1 s := by
    refine ⟨hs_cont, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ 1 / 2
    · dsimp [s]
      rw [loopConcat_apply_le hle, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hle)]
      exact hs₁.2 _ ⟨by linarith [ht.1], by linarith⟩
    · dsimp [s]
      rw [loopConcat_apply_gt hle, ite_eq_right_iff.mpr fun hle' ↦ False.elim (hle hle')]
      have hexp_m : Complex.exp (2 * Real.pi * Complex.I * ((s₂ (2 * t - 1) - (m : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (s₂ (2 * t - 1) : ℂ)) := by
        have harg : 2 * Real.pi * Complex.I * ((s₂ (2 * t - 1) - (m : ℝ) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (s₂ (2 * t - 1) : ℂ) +
              (-m : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp_m]
      exact hs₂.2 _ ⟨by linarith, by linarith [ht.2]⟩
  have hsub := hs_lift.sub_eq_loopWinding zero_le_one hcat_closed hcat_cont hcat_ne
  have hsub₁ := hs₁.sub_eq_loopWinding zero_le_one h₁ hc₁ hne₁
  have hsub₂ := hs₂.sub_eq_loopWinding zero_le_one h₂ hc₂ hne₂
  have hs0 : s 0 = s₁ 0 := by
    dsimp [s]
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by norm_num))]
    ring_nf
  have hs1 : s 1 = s₂ 1 - (m : ℝ) := by
    dsimp [s]
    rw [ite_eq_right_iff.mpr fun hle' ↦ False.elim ((by norm_num : ¬ (1 : ℝ) ≤ 1 / 2) hle')]
    ring_nf
  have hcast : ((loopWinding (loopConcat γ₁ γ₂) 0 1 : ℤ) : ℝ) =
      ((loopWinding γ₁ 0 1 + loopWinding γ₂ 0 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_injective hcast

/-- The standard winding loop `t ↦ exp(2πi k t)` on `[0, 1]` has winding number `k : ℤ`. -/
theorem loopWinding_exp_two_pi_mul_I_mul_int (k : ℤ) :
    loopWinding (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) 0 1 = k := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  have hs : IsPolarLift γ 0 1 (fun t ↦ (k : ℝ) * t) := by
    refine ⟨by fun_prop, fun t _ ↦ ?_⟩
    have hnorm : ‖γ t‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
          ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      dsimp [γ]
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have harg' : 2 * Real.pi * Complex.I * (((k : ℝ) * t : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) := by
      push_cast
      ring
    rw [hnorm, Complex.ofReal_one, one_mul, harg']
  have hclosed : γ 0 = γ 1 := by
    dsimp [γ]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    dsimp [γ]
    fun_prop
  have hne : ∀ t ∈ Set.Icc 0 1, γ t ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  have hsub := hs.sub_eq_loopWinding zero_le_one hclosed hcont hne
  have hcast : ((loopWinding γ 0 1 : ℤ) : ℝ) = (k : ℝ) := by
    simpa using hsub
  exact Int.cast_injective hcast

/-- If the convex hull of the image of a closed continuous path `γ : [a, b] → ℂ` does not contain
`0`, then `wn(γ) = 0`. -/
theorem loopWinding_eq_zero_of_convex_avoid {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hclosed : γ a = γ b) (hcont : ContinuousOn γ (Set.Icc a b))
    (h0 : (0 : ℂ) ∉ convexHull ℝ (γ '' Set.Icc a b)) :
    loopWinding γ a b = 0 := by
  have hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0 := fun t ht hzt ↦
    h0 (subset_convexHull ℝ _ (hzt ▸ Set.mem_image_of_mem γ ht))
  have hcompact_img : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hcont
  have hcompact : IsCompact (convexHull ℝ (γ '' Set.Icc a b)) := IsCompact.convexHull hcompact_img
  obtain ⟨f, u, hfu0, hfuK⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcompact.isClosed h0
  rw [map_zero] at hfu0
  let c : ℂ := ⟨f 1, -f Complex.I⟩
  have hf_eq : ∀ z : ℂ, f z = (c * z).re := by
    intro z
    have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [c, Complex.mul_re]
    ring
  have hre_pos : ∀ t ∈ Set.Icc a b, 0 < (c * γ t).re := by
    intro t ht
    rw [← hf_eq]
    exact hfu0.trans (hfuK _ (subset_convexHull ℝ _ (Set.mem_image_of_mem γ ht)))
  have hc_ne : c ≠ 0 := by
    intro hc0
    have ha := hre_pos a (Set.left_mem_Icc.mpr hab)
    simp [hc0] at ha
  let η : ℝ → ℂ := fun t ↦ c * γ t
  have hη_closed : η a = η b := by dsimp [η]; rw [hclosed]
  have hη_cont : ContinuousOn η (Set.Icc a b) := continuousOn_const.mul hcont
  have hη_ne : ∀ t ∈ Set.Icc a b, η t ≠ 0 := fun t ht ↦ mul_ne_zero hc_ne (hne t ht)
  obtain ⟨s, hs⟩ := exists_isPolarLift hab hη_cont hη_ne
  have hcos_pos : ∀ t ∈ Set.Icc a b, 0 < Real.cos (2 * Real.pi * s t) := by
    intro t ht
    have hre := hre_pos t ht
    change 0 < (η t).re at hre
    rw [hs.2 t ht] at hre
    have hexp_re : ((‖η t‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s t : ℂ))).re =
        ‖η t‖ * Real.cos (2 * Real.pi * s t) := by
      have harg : 2 * Real.pi * Complex.I * (s t : ℂ) =
          ((2 * Real.pi * s t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hexp_re] at hre
    exact pos_of_mul_pos_right hre (norm_nonneg _)
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hcos_a : 0 < Real.cos (2 * Real.pi * s a) := hcos_pos a ha_mem
  have hlt1 : s b - s a < 1 := by
    by_contra hge
    push Not at hge
    have hmid : s a + 1 / 2 ∈ Set.Icc (s a) (s b) := ⟨by linarith, by linarith⟩
    obtain ⟨t₀, ht₀, hst₀⟩ := intermediate_value_Icc hab hs.1 hmid
    have hc0 := hcos_pos t₀ ht₀
    have hpi : 2 * Real.pi * s t₀ = 2 * Real.pi * s a + Real.pi := by
      rw [hst₀]
      ring
    rw [hpi, Real.cos_add_pi] at hc0
    linarith
  have hgt_neg1 : -1 < s b - s a := by
    by_contra hle
    push Not at hle
    have hmid : s a - 1 / 2 ∈ Set.Icc (s b) (s a) := ⟨by linarith, by linarith⟩
    obtain ⟨t₀, ht₀, hst₀⟩ := intermediate_value_Icc' hab hs.1 hmid
    have hc0 := hcos_pos t₀ ht₀
    have hpi : 2 * Real.pi * s t₀ = 2 * Real.pi * s a - Real.pi := by
      rw [hst₀]
      ring
    rw [hpi, Real.cos_sub_pi] at hc0
    linarith
  have hsub := hs.sub_eq_loopWinding hab hη_closed hη_cont hη_ne
  have hη_wn : loopWinding η a b = 0 := by
    have hlt_int : loopWinding η a b < 1 := by
      exact_mod_cast (hsub.trans_lt hlt1)
    have hgt_int : -1 < loopWinding η a b := by
      exact_mod_cast (hgt_neg1.trans_eq hsub.symm)
    omega
  have hmul := loopWinding_mul hab rfl hclosed continuousOn_const hcont
    (fun _ _ ↦ hc_ne) hne
  rw [loopWinding_const hab hc_ne, zero_add] at hmul
  exact hmul.symm.trans hη_wn

/-- Integral formula for the winding number of a differentiable closed nonvanishing loop
`γ : [a, b] → ℂ \ {0}`:
`wn(γ) = (2πi)⁻¹ ∫_a^b γ(t)⁻¹ γ'(t) dt` (Definition 1, Eq. (11) of `arXiv:2311.00849v1`). -/
theorem loopWinding_eq_integral {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hclosed : γ a = γ b) (hne : ∀ t ∈ Set.Icc a b, γ t ≠ 0)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b)) :
    (loopWinding γ a b : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t in a..b, (γ t)⁻¹ * γ' t := by
  have hcont : ContinuousOn γ (Set.Icc a b) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  let g : ℝ → ℂ := fun u ↦ (γ u)⁻¹ * γ' u
  have hg_cont : ContinuousOn g (Set.Icc a b) := (hcont.inv₀ hne).mul hcont'
  let gExt : ℝ → ℂ := fun u ↦ g (Set.projIcc a b hab.le u)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u ↦
      ⟨(Set.projIcc a b hab.le u).2.1, (Set.projIcc a b hab.le u).2.2⟩
  have hgExt_eq : ∀ u ∈ Set.Icc a b, gExt u = g u := fun u hu ↦ by
    dsimp [gExt]
    rw [Set.projIcc_of_mem hab.le hu]
  let F : ℝ → ℂ := fun t ↦ ∫ u in a..t, gExt u
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (gExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable a t)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt
  let H : ℝ → ℂ := fun t ↦ γ t * Complex.exp (-F t)
  have hH_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt H 0 t := by
    intro t ht
    have hexp_deriv : HasDerivAt (fun x ↦ Complex.exp (-F x)) (Complex.exp (-F t) * -gExt t) t :=
      (Complex.hasDerivAt_exp (-F t)).comp t (hF_deriv t).neg
    have h1 := (hderiv t ht).mul hexp_deriv
    have h0 : γ' t * Complex.exp (-F t) + γ t * (Complex.exp (-F t) * -gExt t) = 0 := by
      rw [hgExt_eq t ht]
      dsimp [g]
      have hmul : γ t * ((γ t)⁻¹ * γ' t) = γ' t := by
        rw [← mul_assoc, mul_inv_cancel₀ (hne t ht), one_mul]
      calc
        γ' t * Complex.exp (-F t) + γ t * (Complex.exp (-F t) * -((γ t)⁻¹ * γ' t))
            = γ' t * Complex.exp (-F t) - (γ t * ((γ t)⁻¹ * γ' t)) * Complex.exp (-F t) := by ring
        _ = 0 := by rw [hmul, sub_self]
    convert h1 using 1
    exact h0.symm
  have hH_const : ∀ t ∈ Set.Icc a b, H t = H a := by
    intro t ht
    have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hH_deriv x hx).hasDerivWithinAt) (C := 0) (fun _ _ ↦ by simp)
      (Set.left_mem_Icc.mpr hab.le) ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    exact hnorm
  have hHa : H a = γ a := by
    dsimp [H, F]
    simp
  have hγ_eq : ∀ t ∈ Set.Icc a b, γ t = γ a * Complex.exp (F t) := by
    intro t ht
    have hHt : γ t * Complex.exp (-F t) = γ a := (hH_const t ht).trans hHa
    calc
      γ t = (γ t * Complex.exp (-F t)) * Complex.exp (F t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = γ a * Complex.exp (F t) := by rw [hHt]
  obtain ⟨s₀, hs₀⟩ := exists_isPolarLift hab.le hcont hne
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let s : ℝ → ℝ := fun t ↦ s₀ a + (F t).im / (2 * Real.pi)
  have hs_cont : ContinuousOn s (Set.Icc a b) := by
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt
    exact (continuous_const.add ((Complex.continuous_im.comp hF_cont).div_const _)).continuousOn
  have hs_lift : IsPolarLift γ a b s := by
    refine ⟨hs_cont, fun t ht ↦ ?_⟩
    have hγt := hγ_eq t ht
    rw [hs₀.2 a ha_mem] at hγt
    have hsplit : 2 * Real.pi * Complex.I * (s₀ a : ℂ) + F t =
        ((F t).re : ℂ) + 2 * Real.pi * Complex.I * ((s t : ℝ) : ℂ) := by
      have hF_re_im : F t = ((F t).re : ℂ) + ((F t).im : ℂ) * Complex.I :=
        (Complex.re_add_im (F t)).symm
      conv_lhs => rw [hF_re_im]
      dsimp [s]
      push_cast
      field_simp [h2pi_ne]
      ring
    have hpolar : γ t = ((‖γ a‖ * Real.exp (F t).re : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((s t : ℝ) : ℂ)) := by
      rw [hγt, mul_assoc, ← Complex.exp_add, hsplit, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_exp]
      ring
    have hnorm_t : ‖γ t‖ = ‖γ a‖ * Real.exp (F t).re := by
      have harg : 2 * Real.pi * Complex.I * ((s t : ℝ) : ℂ) =
          ((2 * Real.pi * s t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hpolar, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)),
        harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm_t]
    exact hpolar
  have hsub := hs_lift.sub_eq_loopWinding hab.le hclosed hcont hne
  have hFa : F a = 0 := by dsimp [F]; simp
  have hwn_im : (loopWinding γ a b : ℝ) = (F b).im / (2 * Real.pi) := by
    simpa [s, hFa] using hsub
  have hexp_Fb : Complex.exp (F b) = 1 := by
    have hγb := hγ_eq b hb_mem
    rw [← hclosed] at hγb
    exact mul_left_cancel₀ (hne a ha_mem) (hγb.symm.trans (mul_one (γ a)).symm)
  have hFb_re : (F b).re = 0 := by
    have hnorm1 : ‖Complex.exp (F b)‖ = 1 := by rw [hexp_Fb, norm_one]
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at hnorm1
    exact hnorm1
  have hFb_eq : F b = 2 * Real.pi * Complex.I * (loopWinding γ a b : ℂ) := by
    have hF_re_im : F b = ((F b).re : ℂ) + ((F b).im : ℂ) * Complex.I :=
      (Complex.re_add_im (F b)).symm
    rw [hF_re_im, hFb_re, Complex.ofReal_zero, zero_add]
    have him : ((F b).im : ℂ) = 2 * Real.pi * ((loopWinding γ a b : ℝ) : ℂ) := by
      have h1 : (F b).im = 2 * Real.pi * (loopWinding γ a b : ℝ) := by
        linarith [(div_eq_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp hwn_im.symm]
      exact_mod_cast h1
    rw [him]
    push_cast
    ring
  have hint_eq : F b = ∫ t in a..b, (γ t)⁻¹ * γ' t := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hu
    exact hgExt_eq u hu
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero h2pi_ne Complex.I_ne_zero
  rw [← hint_eq, hFb_eq, inv_mul_cancel_left₀ h2piI_ne]

end WindingNumber

section MatrixLoopWinding

/-- Winding number `wn(A) := wn(det A) ∈ ℤ` of a closed continuous loop of invertible complex
matrices `A : [a, b] → GL(n, ℂ)` (Definition 2, Eq. (12) of `arXiv:2311.00849v1`). -/
noncomputable def matrixLoopWinding {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (a b : ℝ) : ℤ :=
  loopWinding (fun t ↦ (A t).det) a b

theorem matrixLoopWinding_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (a b : ℝ) :
    matrixLoopWinding A a b = loopWinding (fun t ↦ (A t).det) a b :=
  rfl

/-- Integral formula for the winding number of a differentiable loop in `GL(n, ℂ)` in terms of
`det A(t)` and its derivative (Definition 2, Eq. (13) of `arXiv:2311.00849v1`). -/
theorem matrixLoopWinding_eq_integral {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {detA' : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hclosed : A a = A b)
    (hunit : ∀ t ∈ Set.Icc a b, IsUnit (A t))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ (A s).det) (detA' t) t)
    (hcont' : ContinuousOn detA' (Set.Icc a b)) :
    (matrixLoopWinding A a b : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t in a..b, ((A t).det)⁻¹ * detA' t := by
  have hdet_closed : (A a).det = (A b).det := by rw [hclosed]
  have hdet_ne : ∀ t ∈ Set.Icc a b, (A t).det ≠ 0 := fun t ht ↦
    ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hunit t ht)).ne_zero
  exact loopWinding_eq_integral hab hdet_closed hdet_ne hderiv hcont'

/-- Jacobi trace integral formula for the winding number of a differentiable loop in `GL(n, ℂ)`:
`wn(A) = (2πi)⁻¹ ∫_a^b Tr(A(t)⁻¹ A'(t)) dt` (Definition 2, Eq. (14) of `arXiv:2311.00849v1`). -/
theorem matrixLoopWinding_eq_integral_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A A' : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hab : a < b) (hclosed : A a = A b)
    (hunit : ∀ t ∈ Set.Icc a b, IsUnit (A t))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt A (A' t) t)
    (hcont' : ContinuousOn A' (Set.Icc a b)) :
    (matrixLoopWinding A a b : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t in a..b, ((A t)⁻¹ * A' t).trace := by
  have hA_cont : ContinuousOn A (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ fun t ht ↦
      ((continuous_apply_apply i j).continuousAt.comp (hderiv t ht).continuousAt).continuousWithinAt
  have hdet_unit : ∀ t ∈ Set.Icc a b, IsUnit (A t).det := fun t ht ↦
    (Matrix.isUnit_iff_isUnit_det (A t)).mp (hunit t ht)
  have hdet_ne : ∀ t ∈ Set.Icc a b, (A t).det ≠ 0 := fun t ht ↦ (hdet_unit t ht).ne_zero
  let detA' : ℝ → ℂ := fun t ↦ (A t).det * ((A t)⁻¹ * A' t).trace
  open scoped Matrix.Norms.Operator in
  have hdet_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ (A s).det) (detA' t) t := by
    intro t ht
    have hdet_fderiv := (Matrix.hasFDerivAt_det (hdet_unit t ht)).restrictScalars ℝ
    have hcomp := hdet_fderiv.comp_hasDerivAt t (hderiv t ht)
    convert hcomp <;> rfl
  have hinv_cont : ContinuousOn (fun t ↦ (A t)⁻¹) (Set.Icc a b) := by
    have h_eq : Set.EqOn (fun t ↦ (A t)⁻¹)
        (fun t ↦ ((A t).det)⁻¹ • (A t).adjugate) (Set.Icc a b) := by
      intro t ht
      dsimp only
      rw [Matrix.nonsing_inv_apply (A t) (hdet_unit t ht)]
      simp
    refine ContinuousOn.congr ?_ h_eq
    exact (((continuous_id.matrix_det).comp_continuousOn hA_cont).inv₀ hdet_ne).smul
      ((continuous_id.matrix_adjugate).comp_continuousOn hA_cont)
  have hdet'_cont : ContinuousOn detA' (Set.Icc a b) := by
    refine ((continuous_id.matrix_det).comp_continuousOn hA_cont).mul ?_
    exact (continuous_id.matrix_trace).comp_continuousOn (hinv_cont.mul hcont')
  rw [matrixLoopWinding_eq_integral hab hclosed hunit hdet_deriv hdet'_cont]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab.le] at ht
  dsimp [detA']
  rw [← mul_assoc, inv_mul_cancel₀ (hdet_ne t ht), one_mul]

end MatrixLoopWinding

end Papers.arxiv_2311_00849

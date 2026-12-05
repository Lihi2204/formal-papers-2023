module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07054.RepeatedGambles
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Decision Convergence and Its Failure under Multiplicative Dynamics

Formalizes Appendix B (`\label{appendixB}`, lines 530–590) of Price and Connaughton
(`arXiv:2308.07054v1`) under standard Lean axioms:
- Exact first and second derivatives of the one-step utility map `W(z) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(X) + z))`
  for `γ ∈ [0, 1)` on both positive and negative wealth branches, showing `W''(0) / W'(0) → 0`
  as `X → ±∞`.
- General decision convergence for `γ ∈ [0, 1)` and arbitrary `η ∈ ℝ` as `X → +∞` and as
  `X → -∞`, proved rigorously via second-order Lagrange Taylor expansion.
- Non-convergence at `γ = 1` (multiplicative dynamics): `W''(0) / W'(0) = 1 - η` remains constant
  as `X → +∞`, and for every `η ∈ [0, 1)` we construct explicit bounded gambles `Z₁, Z₂` with
  `𝔼[Z₂] < 𝔼[Z₁]` whose expected utility ordering reverses for all `X ≥ 0`.

## Main declarations
- `yjUtilityStepMap`, `yjUtilityStepMap_def`, `yjUtilityStepMap_apply`,
  `hasDerivAt_yjUtilityStepMap_of_lt_one`, `hasDeriv2At_yjUtilityStepMap_of_lt_one`,
  `yjUtilityStepMap_deriv_zero_of_lt_one`, `yjUtilityStepMap_deriv2_zero_of_lt_one`,
  `tendsto_yjUtilityStepMap_deriv2_div_deriv_atTop`: derivatives and curvature-to-slope
  asymptotics of `W(z) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(X) + z))` for `γ ∈ [0, 1)`.
- `decision_convergence_atTop_of_lt_one`, `decision_convergence_atBot_of_lt_one`: general
  Yeo-Johnson decision convergence as `X → +∞` and `X → -∞` for `γ ∈ [0, 1)`.
- `hasDerivAt_yjUtilityStepMap_one`, `yjUtilityStepMap_deriv_zero_one`,
  `yjUtilityStepMap_deriv2_zero_one`, `no_decision_convergence_at_one`: derivatives and failure
  of decision convergence at `γ = 1` for `η ∈ [0, 1)`.

## Source correspondence
- Appendix B (`\label{appendixB}`, lines 530–590).
-/

public section

namespace Papers.arxiv_2308_07054

open Real Set Filter Topology MeasureTheory

/-! ### Appendix B: Derivatives of `W(z) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(X) + z))` -/

section UtilityStepDerivatives

private lemma deriv_eq_of_eventuallyEq_Ici {f g : ℝ → ℝ} {d y x : ℝ} (hx : 0 ≤ x)
    (hdf : HasDerivAt f d x) (hev : f =ᶠ[𝓝[Ici 0] x] g) (hfx : f x = g x)
    (hdg : HasDerivAt g y x) : d = y := by
  have huniq := (uniqueDiffOn_Ici 0 x hx).eq hdf.hasDerivWithinAt
    (hdg.hasDerivWithinAt.congr_of_eventuallyEq hev hfx)
  simpa using DFunLike.congr_fun huniq 1

private lemma yeoJohnsonDeriv_of_nonneg {γ x : ℝ} (hx : 0 ≤ x) :
    yeoJohnsonDeriv γ x = (x + 1) ^ (-γ) := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  by_cases hγ : γ = 1
  · subst hγ
    refine deriv_eq_of_eventuallyEq_Ici hx (hasDerivAt_yeoJohnson 1 x)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ yeoJohnson_nonneg_one ht)
      (yeoJohnson_nonneg_one hx) (by simpa [Real.rpow_neg_one, one_div] using hd_lin.log hx1)
  · have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    refine deriv_eq_of_eventuallyEq_Ici hx (hasDerivAt_yeoJohnson γ x)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ yeoJohnson_nonneg_of_ne_one ht hγ)
      (yeoJohnson_nonneg_of_ne_one hx hγ) ?_
    convert ((hd_lin.rpow_const (p := 1 - γ) (Or.inl hx1)).sub_const 1).div_const (1 - γ) using 1
    rw [show 1 - γ - 1 = -γ by ring]; field_simp [h1γ]

private lemma yeoJohnsonDeriv_of_neg {γ x : ℝ} (hx : x < 0) :
    yeoJohnsonDeriv γ x = (1 - x) ^ γ := by
  have hx1 : 1 - x ≠ 0 := by linarith
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  by_cases hγ : γ = -1
  · subst hγ
    refine (hasDerivAt_yeoJohnson (-1) x).unique ?_
    convert (hd_lin.log hx1).neg.congr_of_eventuallyEq
      ((eventually_lt_nhds hx).mono fun _ ht ↦ yeoJohnson_neg_neg_one ht) using 1
    simp only [Real.rpow_neg_one]; field_simp [hx1]; ring
  · have h1γ : 1 + γ ≠ 0 := fun h ↦ hγ (by linarith)
    refine (hasDerivAt_yeoJohnson γ x).unique ?_
    convert (((hasDerivAt_const x (1 : ℝ)).sub
      (hd_lin.rpow_const (p := 1 + γ) (Or.inl hx1))).div_const (1 + γ)).congr_of_eventuallyEq
      ((eventually_lt_nhds hx).mono fun _ ht ↦ yeoJohnson_neg_of_ne_neg_one ht hγ) using 1
    rw [show 1 + γ - 1 = γ by ring]; field_simp [h1γ]; ring

private lemma yeoJohnsonDeriv2_of_nonneg {γ x : ℝ} (hx : 0 ≤ x) :
    yeoJohnsonDeriv2 γ x = -γ * (x + 1) ^ (-γ - 1) := by
  refine deriv_eq_of_eventuallyEq_Ici hx (hasDerivAt_yeoJohnsonDeriv γ x)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ yeoJohnsonDeriv_of_nonneg ht)
    (yeoJohnsonDeriv_of_nonneg hx) ?_
  simpa using ((hasDerivAt_id x).add_const 1).rpow_const (p := -γ) (Or.inl (by simp; linarith))

/-- One-step utility transformation `W(z) = Ψ_η(Ψ_γ⁻¹(Ψ_γ(X) + z))` as a function of the
transformed shock `z` at wealth `X` (`\label{appendixB}`). -/
noncomputable def yjUtilityStepMap (γ η X z : ℝ) : ℝ :=
  yeoJohnson η (yjStep γ X z)

/-- Definitional unfolding of `yjUtilityStepMap`. -/
theorem yjUtilityStepMap_def (γ η X z : ℝ) :
    yjUtilityStepMap γ η X z = yeoJohnson η (yjStep γ X z) := by
  unfold yjUtilityStepMap; rfl

/-- Evaluation of `yjUtilityStepMap`. -/
@[simp]
theorem yjUtilityStepMap_apply (γ η X z : ℝ) :
    yjUtilityStepMap γ η X z = yeoJohnson η (yjStep γ X z) :=
  yjUtilityStepMap_def γ η X z

private lemma hasDerivAt_yjUtilityStepMap_general {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1)
    (η X z : ℝ) :
    HasDerivAt (yjUtilityStepMap γ η X)
      (yeoJohnsonDeriv η (yjStep γ X z) / yeoJohnsonDeriv γ (yjStep γ X z)) z := by
  have hcomp : yjUtilityStepMap γ η X = yjComposite γ η ∘ fun t ↦ yeoJohnson γ X + t := by
    ext t; simp [yjStep_def, yjComposite_def]
  rw [hcomp]
  simpa [yjStep_def] using (hasDerivAt_yjComposite hγ η (yeoJohnson γ X + z)).comp z
    ((hasDerivAt_id z).const_add (yeoJohnson γ X))

/-- Exact first derivative of `yjUtilityStepMap γ η X` on the positive branch
(`0 ≤ yeoJohnson γ X + z`) for `γ ∈ [0, 1)`. -/
theorem hasDerivAt_yjUtilityStepMap_of_lt_one {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η : ℝ)
    {X z : ℝ} (huz : 0 ≤ yeoJohnson γ X + z) :
    HasDerivAt (yjUtilityStepMap γ η X)
      ((1 + (1 - γ) * (yeoJohnson γ X + z)) ^ ((γ - η) / (1 - γ))) z := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ.2)
  have hstep_nonneg : 0 ≤ yjStep γ X z := by
    rw [← yeoJohnson_nonneg_iff γ, yeoJohnson_yjStep hγ_Icc]; exact huz
  have hbase : yjStep γ X z + 1 = (1 + (1 - γ) * (yeoJohnson γ X + z)) ^ (1 / (1 - γ)) := by
    simp only [yjStep_def, yeoJohnsonInv_def, huz, ↓reduceIte, ne_of_lt hγ.2, sub_add_cancel]
  have hb_pos : 0 < 1 + (1 - γ) * (yeoJohnson γ X + z) := by nlinarith [hγ.2]
  convert hasDerivAt_yjUtilityStepMap_general hγ_Icc η X z using 1
  rw [yeoJohnsonDeriv_of_nonneg hstep_nonneg, yeoJohnsonDeriv_of_nonneg hstep_nonneg,
    hbase, ← Real.rpow_mul (le_of_lt hb_pos), ← Real.rpow_mul (le_of_lt hb_pos),
    ← Real.rpow_sub hb_pos]
  congr 1; field_simp [h1γ_ne]; ring

/-- Derivative of the positive-branch slope formula for `yjUtilityStepMap γ η X` when
`0 < 1 + (1 - γ) * (yeoJohnson γ X + z)` and `γ ∈ [0, 1)`. -/
theorem hasDeriv2At_yjUtilityStepMap_of_lt_one {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η X : ℝ)
    {z : ℝ} (hb : 0 < 1 + (1 - γ) * (yeoJohnson γ X + z)) :
    HasDerivAt (fun t ↦ (1 + (1 - γ) * (yeoJohnson γ X + t)) ^ ((γ - η) / (1 - γ)))
      ((γ - η) * (1 + (1 - γ) * (yeoJohnson γ X + z)) ^ ((γ - η) / (1 - γ) - 1)) z := by
  have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ.2)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 + (1 - γ) * (yeoJohnson γ X + t)) (1 - γ) z := by
    simpa using (((hasDerivAt_id z).const_add (yeoJohnson γ X)).const_mul (1 - γ)).const_add 1
  convert hd_lin.rpow_const (p := (γ - η) / (1 - γ)) (Or.inl (ne_of_gt hb)) using 1
  field_simp [h1γ_ne]

private lemma one_add_mul_yeoJohnson_nonneg {γ X : ℝ} (hγ : γ ≠ 1) (hX : 0 ≤ X) :
    1 + (1 - γ) * (yeoJohnson γ X + 0) = (X + 1) ^ (1 - γ) := by
  rw [add_zero, yeoJohnson_nonneg_of_ne_one hX hγ]
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  field_simp [h1γ]; ring

/-- First derivative at `z = 0` for `γ ∈ [0, 1)` and `0 ≤ X`: `W'(0) = (X + 1)^(γ - η)`. -/
theorem yjUtilityStepMap_deriv_zero_of_lt_one {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η : ℝ)
    {X : ℝ} (hX : 0 ≤ X) :
    deriv (yjUtilityStepMap γ η X) 0 = (X + 1) ^ (γ - η) := by
  have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ.2)
  have huz : 0 ≤ yeoJohnson γ X + 0 := by rw [add_zero, yeoJohnson_nonneg_iff]; exact hX
  rw [(hasDerivAt_yjUtilityStepMap_of_lt_one hγ η huz).deriv,
    one_add_mul_yeoJohnson_nonneg (ne_of_lt hγ.2) hX, ← Real.rpow_mul (by linarith)]
  congr 1; field_simp [h1γ_ne]

private lemma hasDerivAt_deriv_yjUtilityStepMap_general {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1)
    (η X z : ℝ) :
    HasDerivAt (deriv (yjUtilityStepMap γ η X))
      ((yeoJohnsonDeriv2 η (yjStep γ X z) * yeoJohnsonDeriv γ (yjStep γ X z) -
          yeoJohnsonDeriv η (yjStep γ X z) * yeoJohnsonDeriv2 γ (yjStep γ X z)) /
        (yeoJohnsonDeriv γ (yjStep γ X z)) ^ 3) z := by
  have heq : deriv (yjUtilityStepMap γ η X) =
      fun t ↦ yeoJohnsonDeriv η (yjStep γ X t) / yeoJohnsonDeriv γ (yjStep γ X t) := by
    ext t; exact (hasDerivAt_yjUtilityStepMap_general hγ η X t).deriv
  rw [heq]
  have hd_step : HasDerivAt (fun t ↦ yjStep γ X t) (1 / yeoJohnsonDeriv γ (yjStep γ X z)) z := by
    have hcomp : (fun t ↦ yjStep γ X t) = yeoJohnsonInv γ ∘ fun t ↦ yeoJohnson γ X + t := by
      ext t; exact yjStep_def γ X t
    rw [hcomp]
    simpa [yjStep_def] using (hasDerivAt_yeoJohnsonInv hγ (yeoJohnson γ X + z)).comp z
      ((hasDerivAt_id z).const_add (yeoJohnson γ X))
  have hden_ne : yeoJohnsonDeriv γ (yjStep γ X z) ≠ 0 := ne_of_gt (yeoJohnsonDeriv_pos γ _)
  have hd_div := ((hasDerivAt_yeoJohnsonDeriv η (yjStep γ X z)).comp z hd_step).div
    ((hasDerivAt_yeoJohnsonDeriv γ (yjStep γ X z)).comp z hd_step) hden_ne
  change HasDerivAt
    (fun t ↦ yeoJohnsonDeriv η (yjStep γ X t) / yeoJohnsonDeriv γ (yjStep γ X t))
    ((yeoJohnsonDeriv2 η (yjStep γ X z) * (1 / yeoJohnsonDeriv γ (yjStep γ X z)) *
        yeoJohnsonDeriv γ (yjStep γ X z) -
      yeoJohnsonDeriv η (yjStep γ X z) *
        (yeoJohnsonDeriv2 γ (yjStep γ X z) * (1 / yeoJohnsonDeriv γ (yjStep γ X z)))) /
      yeoJohnsonDeriv γ (yjStep γ X z) ^ 2) z at hd_div
  convert hd_div using 1
  field_simp [hden_ne]

private lemma yjUtilityStepMap_deriv2_zero_of_Icc {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η : ℝ)
    {X : ℝ} (hX : 0 ≤ X) :
    deriv (deriv (yjUtilityStepMap γ η X)) 0 = (γ - η) * (X + 1) ^ (2 * γ - η - 1) := by
  have hstep0 : yjStep γ X 0 = X := by
    rw [yjStep_def, add_zero, yeoJohnsonInv_yeoJohnson hγ]
  have hX1 : 0 < X + 1 := by linarith
  rw [(hasDerivAt_deriv_yjUtilityStepMap_general hγ η X 0).deriv, hstep0,
    yeoJohnsonDeriv_of_nonneg hX, yeoJohnsonDeriv_of_nonneg hX,
    yeoJohnsonDeriv2_of_nonneg hX, yeoJohnsonDeriv2_of_nonneg hX]
  have h1 : (X + 1) ^ (-η - 1) * (X + 1) ^ (-γ) = (X + 1) ^ (-η - γ - 1) := by
    rw [← Real.rpow_add hX1]; congr 1; ring
  have h2 : (X + 1) ^ (-η) * (X + 1) ^ (-γ - 1) = (X + 1) ^ (-η - γ - 1) := by
    rw [← Real.rpow_add hX1]; congr 1; ring
  have h3 : ((X + 1) ^ (-γ)) ^ (3 : ℕ) = (X + 1) ^ (3 * (-γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX1)]; ring_nf
  calc
    (-η * (X + 1) ^ (-η - 1) * (X + 1) ^ (-γ) -
        (X + 1) ^ (-η) * (-γ * (X + 1) ^ (-γ - 1))) / ((X + 1) ^ (-γ)) ^ (3 : ℕ)
        = (γ - η) * ((X + 1) ^ (-η - γ - 1) / (X + 1) ^ (3 * (-γ))) := by
          rw [mul_assoc (-η), h1, mul_left_comm ((X + 1) ^ (-η)), h2, h3]; ring
    _ = (γ - η) * (X + 1) ^ (2 * γ - η - 1) := by
          rw [← Real.rpow_sub hX1]; congr 2; ring

/-- Second derivative at `z = 0` for `γ ∈ [0, 1)` and `0 ≤ X`:
`W''(0) = (γ - η) * (X + 1)^(2γ - η - 1)`. -/
theorem yjUtilityStepMap_deriv2_zero_of_lt_one {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η : ℝ)
    {X : ℝ} (hX : 0 ≤ X) :
    deriv (deriv (yjUtilityStepMap γ η X)) 0 = (γ - η) * (X + 1) ^ (2 * γ - η - 1) :=
  yjUtilityStepMap_deriv2_zero_of_Icc ⟨by linarith [hγ.1], le_of_lt hγ.2⟩ η hX

/-- Curvature-to-slope ratio `W''(0) / W'(0) = (γ - η) * (X + 1)^(γ - 1) → 0` as `X → +∞`
for `γ ∈ [0, 1)`. -/
theorem tendsto_yjUtilityStepMap_deriv2_div_deriv_atTop {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1)
    (η : ℝ) :
    Tendsto (fun X : ℝ ↦
      deriv (deriv (yjUtilityStepMap γ η X)) 0 / deriv (yjUtilityStepMap γ η X) 0)
      atTop (𝓝 0) := by
  have h_eq : ∀ᶠ X : ℝ in atTop,
      deriv (deriv (yjUtilityStepMap γ η X)) 0 / deriv (yjUtilityStepMap γ η X) 0 =
        (γ - η) * (X + 1) ^ (γ - 1) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    rw [yjUtilityStepMap_deriv_zero_of_lt_one hγ η hX,
      yjUtilityStepMap_deriv2_zero_of_lt_one hγ η hX,
      mul_div_assoc, ← Real.rpow_sub (by linarith)]
    congr 2; ring
  have hX1_top : Tendsto (fun X : ℝ ↦ X + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hrpow : Tendsto (fun X : ℝ ↦ (X + 1) ^ (γ - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith [hγ.2] : 0 < -(γ - 1))).comp hX1_top).congr
      (fun X ↦ by dsimp; ring_nf)
  simpa using (hrpow.const_mul (γ - η)).congr' (h_eq.mono fun _ h ↦ h.symm)

end UtilityStepDerivatives

/-! ### Appendix B: General Yeo-Johnson Decision Convergence for `γ ∈ [0, 1)` -/

section GeneralDecisionConvergence

private lemma lagrange_taylor_order_two {f f' f'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf' : ∀ t ∈ Icc (-M) M, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc (-M) M, HasDerivAt f' (f'' t) t)
    {z : ℝ} (hz : z ∈ Icc (-M) M) :
    ∃ ξ ∈ Icc (-M) M, f z - f 0 = z * f' 0 + f'' ξ * z ^ 2 / 2 := by
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨0, ⟨by linarith, hM⟩, by ring⟩
  · have hsub : uIcc 0 z ⊆ Icc (-M) M := uIcc_subset_Icc ⟨by linarith, hM⟩ hz
    have hud : UniqueDiffOn ℝ (uIcc 0 z) := uniqueDiffOn_uIcc (Ne.symm hz0)
    have hderiv_f : EqOn (derivWithin f (uIcc 0 z)) f' (uIcc 0 z) := fun t ht ↦
      (hf' t (hsub ht)).hasDerivWithinAt.derivWithin (hud t ht)
    have hcont1 : ContDiffOn ℝ 1 f (uIcc 0 z) := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_derivWithin hud]
      refine ⟨fun t ht ↦ (hf' t (hsub ht)).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by decide), ?_⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      exact ContinuousOn.congr (fun t ht ↦ (hf'' t (hsub ht)).continuousAt.continuousWithinAt)
        hderiv_f
    have hdiff_f' : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc 0 z)) (uIoo 0 z) := by
      intro t ht
      have hev : iteratedDerivWithin 1 f (uIcc 0 z) =ᶠ[𝓝 t] f' :=
        (isOpen_Ioo.mem_nhds ht |> eventually_of_mem) fun s hs ↦ by
          rw [iteratedDerivWithin_one]; exact hderiv_f (Ioo_subset_Icc_self hs)
      exact ((hf'' t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.congr_of_eventuallyEq
        hev).differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange (Ne.symm hz0) hcont1 hdiff_f'
    refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ_mem), ?_⟩
    have htay : taylorWithinEval f 1 (uIcc 0 z) 0 z = f 0 + z * f' 0 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [iteratedDerivWithin_zero, iteratedDerivWithin_one, hderiv_f left_mem_uIcc, mul_comm]
    have h2 : iteratedDerivWithin 2 f (uIcc 0 z) ξ = f'' ξ := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hev : derivWithin f (uIcc 0 z) =ᶠ[𝓝 ξ] f' :=
        (isOpen_Ioo.mem_nhds hξ_mem |> eventually_of_mem) fun t ht ↦
          hderiv_f (Ioo_subset_Icc_self ht)
      rw [(hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq
        (hderiv_f (Ioo_subset_Icc_self hξ_mem))]
      exact (hf'' ξ (hsub (Ioo_subset_Icc_self hξ_mem))).hasDerivWithinAt.derivWithin
        (hud ξ (Ioo_subset_Icc_self hξ_mem))
    change f z - taylorWithinEval f 1 (uIcc 0 z) 0 z =
      iteratedDerivWithin 2 f (uIcc 0 z) ξ * (z - 0) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) at hrem
    rw [htay, h2, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], sub_zero]
      at hrem
    linarith

private lemma rpow_envelope_bound {c B b p A₁ A₂ : ℝ} (hB : 0 < B)
    (hlo : (1 / 2) * B ≤ b) (hhi : b ≤ 2 * B) (hbp : B ^ p = A₁ * A₂) :
    |c * b ^ p| ≤ |c| * max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * A₁ * A₂ := by
  have hb_pos : 0 < b := by linarith
  have hpow : b ^ p ≤ max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * B ^ p := by
    rcases le_or_gt 0 p with hp | hp
    · exact (Real.rpow_le_rpow (le_of_lt hb_pos) hhi hp).trans_eq
        (Real.mul_rpow (by norm_num) (le_of_lt hB)) |>.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hB) p))
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (le_of_lt hp)).trans_eq
        (Real.mul_rpow (by norm_num) (le_of_lt hB)) |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hB) p))
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb_pos p)]
  calc
    |c| * b ^ p ≤ |c| * (max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * B ^ p) := by gcongr
    _ = |c| * max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * A₁ * A₂ := by rw [hbp]; ring

private lemma measurable_yeoJohnsonInv (γ : ℝ) : Measurable (yeoJohnsonInv γ) := by
  have heq : yeoJohnsonInv γ = fun y ↦
      if 0 ≤ y then if γ = 1 then Real.exp y - 1 else (1 + (1 - γ) * y) ^ (1 / (1 - γ)) - 1
      else if γ = -1 then 1 - Real.exp (-y) else 1 - (1 - (1 + γ) * y) ^ (1 / (1 + γ)) := by
    ext y; exact yeoJohnsonInv_def γ y
  rw [heq]; refine Measurable.ite measurableSet_Ici ?_ ?_ <;> split_ifs <;> fun_prop

private lemma integrable_yjUtilityStepMap_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η X : ℝ)
    {Z : Ω → ℝ} (hmeas : Measurable Z) {M : ℝ} (hM : ∀ ω, |Z ω| ≤ M) :
    Integrable (fun ω ↦ yeoJohnson η (yjStep γ X (Z ω)) - yeoJohnson η X) P := by
  have hfn_meas : Measurable (fun ω ↦ yeoJohnson η (yjStep γ X (Z ω)) - yeoJohnson η X) := by
    simp_rw [yjStep_def]
    exact (((continuous_yeoJohnson η).measurable.comp (measurable_yeoJohnsonInv γ)).comp
      (measurable_const.add hmeas)).sub measurable_const
  refine Integrable.of_bound hfn_meas.aestronglyMeasurable
    (max |yeoJohnson η (yjStep γ X (-M)) - yeoJohnson η X|
      |yeoJohnson η (yjStep γ X M) - yeoJohnson η X|) (ae_of_all P fun ω ↦ ?_)
  have hz := abs_le.mp (hM ω)
  have hmono : Monotone (fun z : ℝ ↦ yeoJohnson η (yjStep γ X z) - yeoJohnson η X) := by
    intro z₁ z₂ hzz
    refine sub_le_sub_right ((yeoJohnson_strictMono η).monotone ?_) _
    rw [← (yeoJohnson_strictMono γ).le_iff_le, yeoJohnson_yjStep hγ, yeoJohnson_yjStep hγ]; linarith
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hmono hz.1)),
    (hmono hz.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma decision_convergence_of_taylor_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1)
    {η X M W0' rem : ℝ} (hM : 0 < M) (hW0' : 0 < W0')
    {Z₁ Z₂ : Ω → ℝ} (hZ₁_meas : Measurable Z₁) (hZ₂_meas : Measurable Z₂)
    (hM₁ : ∀ ω, |Z₁ ω| ≤ M) (hM₂ : ∀ ω, |Z₂ ω| ≤ M)
    {f' f'' : ℝ → ℝ} (hf'0 : f' 0 = W0')
    (hf' : ∀ t ∈ Icc (-M) M, HasDerivAt (yjUtilityStepMap γ η X) (f' t) t)
    (hf'' : ∀ t ∈ Icc (-M) M, HasDerivAt f' (f'' t) t)
    (hf''_bound : ∀ ξ ∈ Icc (-M) M, |f'' ξ| * M ^ 2 / 2 ≤ W0' * rem)
    (hrem_lt : rem < (∫ ω, Z₁ ω ∂P - ∫ ω, Z₂ ω ∂P) / 2) :
    riskyExpectedUtilityChange P γ η X Z₂ < riskyExpectedUtilityChange P γ η X Z₁ := by
  have hW0 : yjUtilityStepMap γ η X 0 = yeoJohnson η X := by
    rw [yjUtilityStepMap_def, yjStep_def, add_zero, yeoJohnsonInv_yeoJohnson hγ]
  have hpoint : ∀ z ∈ Icc (-M) M,
      |yjUtilityStepMap γ η X z - yeoJohnson η X - W0' * z| ≤ W0' * rem := by
    intro z hz
    obtain ⟨ξ, hξ, hrem⟩ := lagrange_taylor_order_two (le_of_lt hM) hf' hf'' hz
    rw [hW0, hf'0] at hrem
    have hsub_eq : yjUtilityStepMap γ η X z - yeoJohnson η X - W0' * z = f'' ξ * z ^ 2 / 2 := by
      linarith
    have hz_sq : |z ^ 2| ≤ M ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 2
    rw [hsub_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq (abs_nonneg _))
      (by norm_num)).trans (hf''_bound ξ hξ)
  have hint1 : Integrable Z₁ P := Integrable.of_bound hZ₁_meas.aestronglyMeasurable M
    (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hM₁ ω)
  have hint2 : Integrable Z₂ P := Integrable.of_bound hZ₂_meas.aestronglyMeasurable M
    (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hM₂ ω)
  have hub2 : riskyExpectedUtilityChange P γ η X Z₂ ≤ W0' * (∫ ω, Z₂ ω ∂P + rem) := by
    rw [riskyExpectedUtilityChange_def]
    refine (integral_mono (integrable_yjUtilityStepMap_sub hγ η X hZ₂_meas hM₂)
      ((hint2.const_mul W0').add (integrable_const (W0' * rem))) fun ω ↦ ?_).trans_eq ?_
    · dsimp only [Pi.add_apply]
      have h := (abs_le.mp (hpoint (Z₂ ω) (abs_le.mp (hM₂ ω)))).2
      rw [yjUtilityStepMap_def] at h; linarith
    · change ∫ ω, (W0' * Z₂ ω + W0' * rem) ∂P = W0' * (∫ ω, Z₂ ω ∂P + rem)
      rw [integral_add (hint2.const_mul W0') (integrable_const (W0' * rem)),
        integral_const_mul, integral_const]; simp [mul_add]
  have hlb1 : W0' * (∫ ω, Z₁ ω ∂P - rem) ≤ riskyExpectedUtilityChange P γ η X Z₁ := by
    rw [riskyExpectedUtilityChange_def]
    refine Eq.trans_le ?_ (integral_mono ((hint1.const_mul W0').sub (integrable_const (W0' * rem)))
      (integrable_yjUtilityStepMap_sub hγ η X hZ₁_meas hM₁) fun ω ↦ ?_)
    · change W0' * (∫ ω, Z₁ ω ∂P - rem) = ∫ ω, (W0' * Z₁ ω - W0' * rem) ∂P
      rw [integral_sub (hint1.const_mul W0') (integrable_const (W0' * rem)),
        integral_const_mul, integral_const]; simp [mul_sub]
    · dsimp only [Pi.sub_apply]
      have h := (abs_le.mp (hpoint (Z₁ ω) (abs_le.mp (hM₁ ω)))).1
      rw [yjUtilityStepMap_def] at h; linarith
  exact lt_of_le_of_lt hub2 (lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) hW0') hlb1)

private lemma decision_convergence_of_rpow_envelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ℝ} {γ : ℝ}
    (hγ : γ ∈ Icc (-1 : ℝ) 1) (η : ℝ) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁_meas : Measurable Z₁) (hZ₂_meas : Measurable Z₂)
    {M : ℝ} (hM_pos : 0 < M) (hM₁ : ∀ ω, |Z₁ ω| ≤ M) (hM₂ : ∀ ω, |Z₂ ω| ≤ M)
    (hmean : ∫ ω, Z₂ ω ∂P < ∫ ω, Z₁ ω ∂P)
    {P_X : ℝ → Prop} {base W0' B : ℝ → ℝ} {f' f'' : ℝ → ℝ → ℝ} {c_lin p exp_rem : ℝ}
    (hexp_rem : exp_rem < 0) (hbase_top : Tendsto base l atTop)
    (hX_ev : ∀ᶠ X : ℝ in l,
      P_X X ∧ 0 < base X ∧ 0 < B X ∧ 0 < W0' X ∧ 2 * c_lin * M + 2 ≤ B X)
    (hf'0 : ∀ X : ℝ, P_X X → 0 < base X → f' X 0 = W0' X)
    (hf' : ∀ X : ℝ, P_X X → 0 < base X → 0 < B X → 2 * c_lin * M + 2 ≤ B X →
      ∀ t ∈ Icc (-M) M, HasDerivAt (yjUtilityStepMap γ η X) (f' X t) t)
    (hf'' : ∀ X : ℝ, P_X X → 0 < base X → 0 < B X → 2 * c_lin * M + 2 ≤ B X →
      ∀ t ∈ Icc (-M) M, HasDerivAt (f' X) (f'' X t) t)
    (hf''_bound : ∀ X : ℝ, P_X X → 0 < base X → 0 < B X → 2 * c_lin * M + 2 ≤ B X →
      ∀ ξ ∈ Icc (-M) M,
        |f'' X ξ| ≤ |γ - η| * max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * W0' X * base X ^ exp_rem) :
    ∀ᶠ X : ℝ in l,
      riskyExpectedUtilityChange P γ η X Z₂ < riskyExpectedUtilityChange P γ η X Z₁ := by
  let K : ℝ := |γ - η| * max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * M ^ 2 / 2
  have hrem_zero : Tendsto (fun X : ℝ ↦ K * base X ^ exp_rem) l (𝓝 0) := by
    have hr : Tendsto (fun X : ℝ ↦ base X ^ exp_rem) l (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_rem)).comp hbase_top).congr
        (fun X ↦ by dsimp [Function.comp_apply]; rw [neg_neg])
    simpa using hr.const_mul K
  have hev_rem : ∀ᶠ X : ℝ in l, K * base X ^ exp_rem < (∫ ω, Z₁ ω ∂P - ∫ ω, Z₂ ω ∂P) / 2 :=
    hrem_zero.eventually (eventually_lt_nhds (half_pos (sub_pos.mpr hmean)))
  filter_upwards [hX_ev, hev_rem] with X ⟨hPX, hbase_pos, hB_pos, hW0'_pos, hB_ge⟩ hrem_lt
  refine decision_convergence_of_taylor_bound hγ hM_pos hW0'_pos hZ₁_meas hZ₂_meas hM₁ hM₂
    (hf'0 X hPX hbase_pos) (hf' X hPX hbase_pos hB_pos hB_ge)
    (hf'' X hPX hbase_pos hB_pos hB_ge) (fun ξ hξ ↦ ?_) hrem_lt
  calc
    |f'' X ξ| * M ^ 2 / 2
        ≤ (|γ - η| * max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p) * W0' X * base X ^ exp_rem) *
            M ^ 2 / 2 := by gcongr; exact hf''_bound X hPX hbase_pos hB_pos hB_ge ξ hξ
    _ = W0' X * (K * base X ^ exp_rem) := by dsimp [K]; ring

/-- Decision convergence as `X → +∞` (`\label{appendixB}`): for `γ ∈ [0, 1)`, any `η ∈ ℝ`, and
bounded measurable gambles `Z₁, Z₂` with `𝔼[Z₂] < 𝔼[Z₁]`, the `η`-agent prefers `Z₁` over `Z₂`
for all sufficiently large positive wealth `X`. -/
theorem decision_convergence_atTop_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η : ℝ)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁_meas : Measurable Z₁) (hZ₂_meas : Measurable Z₂)
    (hZ_bdd : ∃ M : ℝ, (∀ ω, |Z₁ ω| ≤ M) ∧ (∀ ω, |Z₂ ω| ≤ M))
    (hmean : ∫ ω, Z₂ ω ∂P < ∫ ω, Z₁ ω ∂P) :
    ∀ᶠ X : ℝ in atTop,
      riskyExpectedUtilityChange P γ η X Z₂ < riskyExpectedUtilityChange P γ η X Z₁ := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt h1γ_pos
  let M : ℝ := max (Classical.choose hZ_bdd) 1
  let p : ℝ := (γ - η) / (1 - γ) - 1
  have hX1_top : Tendsto (fun X : ℝ ↦ X + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hB_top : Tendsto (fun X : ℝ ↦ (X + 1) ^ (1 - γ)) atTop atTop :=
    (tendsto_rpow_atTop h1γ_pos).comp hX1_top
  have hb_eq : ∀ X : ℝ, 0 ≤ X → ∀ t : ℝ,
      1 + (1 - γ) * (yeoJohnson γ X + t) = (X + 1) ^ (1 - γ) + (1 - γ) * t := by
    intro X hX t; rw [yeoJohnson_nonneg_of_ne_one hX (ne_of_lt hγ.2)]; field_simp [h1γ_ne]; ring
  refine decision_convergence_of_rpow_envelope hγ_Icc η hZ₁_meas hZ₂_meas
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (fun ω ↦ ((Classical.choose_spec hZ_bdd).1 ω).trans (le_max_left _ _))
    (fun ω ↦ ((Classical.choose_spec hZ_bdd).2 ω).trans (le_max_left _ _)) hmean
    (P_X := fun X ↦ 0 ≤ X) (W0' := fun X ↦ (X + 1) ^ (γ - η)) (B := fun X ↦ (X + 1) ^ (1 - γ))
    (c_lin := 1 - γ) (p := p) (by linarith [hγ.2] : γ - 1 < 0) hX1_top
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        hB_top.eventually (eventually_ge_atTop (2 * (1 - γ) * M + 2))] with X hX hB_ge
      have hX1 : 0 < X + 1 := by linarith
      exact ⟨hX, hX1, Real.rpow_pos_of_pos hX1 _, Real.rpow_pos_of_pos hX1 _, hB_ge⟩)
    (fun X hX hX1 ↦ by
      rw [one_add_mul_yeoJohnson_nonneg (ne_of_lt hγ.2) hX, ← Real.rpow_mul (le_of_lt hX1)]
      congr 1; field_simp [h1γ_ne])
    (fun X hX _ _ _ t ht ↦ hasDerivAt_yjUtilityStepMap_of_lt_one hγ η (by
      have h1 := hb_eq X hX t; nlinarith [ht.1]))
    (fun X hX _ _ _ t ht ↦ hasDeriv2At_yjUtilityStepMap_of_lt_one hγ η X (by
      have h1 := hb_eq X hX t; nlinarith [ht.1]))
    (fun X hX hX1 hB hB_ge ξ hξ ↦ ?_)
  have h1 := hb_eq X hX ξ
  refine rpow_envelope_bound hB (by nlinarith [hξ.1]) (by nlinarith [hξ.2]) ?_
  rw [← Real.rpow_mul (le_of_lt hX1), ← Real.rpow_add hX1]
  congr 1; field_simp [h1γ_ne]; ring

private lemma hasDerivAt_yjUtilityStepMap_neg_of_lt_one {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η : ℝ)
    {X z : ℝ} (huz : yeoJohnson γ X + z < 0) :
    HasDerivAt (yjUtilityStepMap γ η X)
      ((1 - (1 + γ) * (yeoJohnson γ X + z)) ^ ((η - γ) / (1 + γ))) z := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  have h1γ_ne : 1 + γ ≠ 0 := ne_of_gt (by linarith [hγ.1] : 0 < 1 + γ)
  have hstep_neg : yjStep γ X z < 0 := by
    rw [← yeoJohnson_lt_zero_iff γ, yeoJohnson_yjStep hγ_Icc]; exact huz
  have hbase : 1 - yjStep γ X z = (1 - (1 + γ) * (yeoJohnson γ X + z)) ^ (1 / (1 + γ)) := by
    simp only [yjStep_def, yeoJohnsonInv_def, not_le.mpr huz, ↓reduceIte,
      (by linarith [hγ.1] : γ ≠ -1), sub_sub_cancel]
  have hb_pos : 0 < 1 - (1 + γ) * (yeoJohnson γ X + z) := by nlinarith [hγ.1]
  convert hasDerivAt_yjUtilityStepMap_general hγ_Icc η X z using 1
  rw [yeoJohnsonDeriv_of_neg hstep_neg, yeoJohnsonDeriv_of_neg hstep_neg,
    hbase, ← Real.rpow_mul (le_of_lt hb_pos), ← Real.rpow_mul (le_of_lt hb_pos),
    ← Real.rpow_sub hb_pos]
  congr 1; field_simp [h1γ_ne]

private lemma hasDeriv2At_yjUtilityStepMap_neg_of_lt_one {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η X : ℝ)
    {z : ℝ} (hb : 0 < 1 - (1 + γ) * (yeoJohnson γ X + z)) :
    HasDerivAt (fun t ↦ (1 - (1 + γ) * (yeoJohnson γ X + t)) ^ ((η - γ) / (1 + γ)))
      ((γ - η) * (1 - (1 + γ) * (yeoJohnson γ X + z)) ^ ((η - γ) / (1 + γ) - 1)) z := by
  have h1γ_ne : 1 + γ ≠ 0 := ne_of_gt (by linarith [hγ.1] : 0 < 1 + γ)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - (1 + γ) * (yeoJohnson γ X + t)) (-(1 + γ)) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub
      (((hasDerivAt_id z).const_add (yeoJohnson γ X)).const_mul (1 + γ)) using 1
    · ext t; simp only [Pi.sub_apply, id_eq]
    · ring
  convert hd_lin.rpow_const (p := (η - γ) / (1 + γ)) (Or.inl (ne_of_gt hb)) using 1
  field_simp [h1γ_ne]; ring

/-- Decision convergence as `X → -∞` (`\label{appendixB}`): for `γ ∈ [0, 1)`, any `η ∈ ℝ`, and
bounded measurable gambles `Z₁, Z₂` with `𝔼[Z₂] < 𝔼[Z₁]`, the `η`-agent prefers `Z₁` over `Z₂`
for all sufficiently negative wealth `X`. -/
theorem decision_convergence_atBot_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (η : ℝ)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁_meas : Measurable Z₁) (hZ₂_meas : Measurable Z₂)
    (hZ_bdd : ∃ M : ℝ, (∀ ω, |Z₁ ω| ≤ M) ∧ (∀ ω, |Z₂ ω| ≤ M))
    (hmean : ∫ ω, Z₂ ω ∂P < ∫ ω, Z₁ ω ∂P) :
    ∀ᶠ X : ℝ in atBot,
      riskyExpectedUtilityChange P γ η X Z₂ < riskyExpectedUtilityChange P γ η X Z₁ := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  have h1γ_pos : 0 < 1 + γ := by linarith [hγ.1]
  have h1γ_ne : 1 + γ ≠ 0 := ne_of_gt h1γ_pos
  let M : ℝ := max (Classical.choose hZ_bdd) 1
  let p : ℝ := (η - γ) / (1 + γ) - 1
  have h1X_top : Tendsto (fun X : ℝ ↦ 1 - X) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot (1 : ℝ) tendsto_neg_atBot_atTop
  have hB_top : Tendsto (fun X : ℝ ↦ (1 - X) ^ (1 + γ)) atBot atTop :=
    (tendsto_rpow_atTop h1γ_pos).comp h1X_top
  have hb_eq : ∀ X : ℝ, X < 0 → ∀ t : ℝ,
      1 - (1 + γ) * (yeoJohnson γ X + t) = (1 - X) ^ (1 + γ) - (1 + γ) * t := by
    intro X hX t
    rw [yeoJohnson_neg_of_ne_neg_one hX (by linarith [hγ.1])]; field_simp [h1γ_ne]; ring
  refine decision_convergence_of_rpow_envelope hγ_Icc η hZ₁_meas hZ₂_meas
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (fun ω ↦ ((Classical.choose_spec hZ_bdd).1 ω).trans (le_max_left _ _))
    (fun ω ↦ ((Classical.choose_spec hZ_bdd).2 ω).trans (le_max_left _ _)) hmean
    (P_X := fun X ↦ X < 0) (W0' := fun X ↦ (1 - X) ^ (η - γ)) (B := fun X ↦ (1 - X) ^ (1 + γ))
    (c_lin := 1 + γ) (p := p) (by linarith [hγ.1] : -γ - 1 < 0) h1X_top
    (by
      filter_upwards [eventually_lt_atBot (0 : ℝ),
        hB_top.eventually (eventually_ge_atTop (2 * (1 + γ) * M + 2))] with X hX hB_ge
      have h1X : 0 < 1 - X := by linarith
      exact ⟨hX, h1X, Real.rpow_pos_of_pos h1X _, Real.rpow_pos_of_pos h1X _, hB_ge⟩)
    (fun X hX h1X ↦ by
      rw [hb_eq X hX 0, mul_zero, sub_zero, ← Real.rpow_mul (le_of_lt h1X)]
      congr 1; field_simp [h1γ_ne])
    (fun X hX _ _ _ t ht ↦ hasDerivAt_yjUtilityStepMap_neg_of_lt_one hγ η (by
      have h1 := hb_eq X hX t; nlinarith [ht.2]))
    (fun X hX _ _ _ t ht ↦ hasDeriv2At_yjUtilityStepMap_neg_of_lt_one hγ η X (by
      have h1 := hb_eq X hX t; nlinarith [ht.2]))
    (fun X hX h1X hB hB_ge ξ hξ ↦ ?_)
  have h1 := hb_eq X hX ξ
  refine rpow_envelope_bound hB (by nlinarith [hξ.2]) (by nlinarith [hξ.1]) ?_
  rw [← Real.rpow_mul (le_of_lt h1X), ← Real.rpow_add h1X]
  congr 1; field_simp [h1γ_ne]; ring

end GeneralDecisionConvergence

/-! ### Appendix B: Failure of Decision Convergence at `γ = 1` -/

section FailureAtOne

private lemma one_mem_Icc : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩

/-- First derivative of `yjUtilityStepMap 1 η X` when `0 ≤ X` and `0 ≤ log(X + 1) + z`:
`W'(z) = ((X + 1) exp z)^(1 - η)`. -/
theorem hasDerivAt_yjUtilityStepMap_one (η : ℝ) {X z : ℝ} (hX : 0 ≤ X)
    (hxz : 0 ≤ Real.log (X + 1) + z) :
    HasDerivAt (yjUtilityStepMap 1 η X) (((X + 1) * Real.exp z) ^ (1 - η)) z := by
  have hstep_eq : yjStep 1 X z = (X + 1) * Real.exp z - 1 := yjStep_one_of_nonneg hX hxz
  have hstep_nonneg : 0 ≤ yjStep 1 X z := by
    rw [hstep_eq]
    have hlog : Real.exp (-z) ≤ X + 1 := by rw [← Real.le_log_iff_exp_le (by linarith)]; linarith
    have hexp : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos z]
  convert hasDerivAt_yjUtilityStepMap_general one_mem_Icc η X z using 1
  rw [yeoJohnsonDeriv_of_nonneg hstep_nonneg, yeoJohnsonDeriv_of_nonneg hstep_nonneg,
    hstep_eq, sub_add_cancel, ← Real.rpow_sub (mul_pos (by linarith) (Real.exp_pos z))]
  congr 1; ring

/-- First derivative at `z = 0` for `γ = 1` and `0 ≤ X`: `W'(0) = (X + 1)^(1 - η)`. -/
theorem yjUtilityStepMap_deriv_zero_one (η : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    deriv (yjUtilityStepMap 1 η X) 0 = (X + 1) ^ (1 - η) := by
  rw [(hasDerivAt_yjUtilityStepMap_one η hX
    (by rw [add_zero]; exact Real.log_nonneg (by linarith))).deriv, Real.exp_zero, mul_one]

/-- Second derivative at `z = 0` for `γ = 1` and `0 ≤ X`:
`W''(0) = (1 - η) * (X + 1)^(1 - η)`. -/
theorem yjUtilityStepMap_deriv2_zero_one (η : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    deriv (deriv (yjUtilityStepMap 1 η X)) 0 = (1 - η) * (X + 1) ^ (1 - η) := by
  rw [yjUtilityStepMap_deriv2_zero_of_Icc one_mem_Icc η hX]; congr 2; ring

private noncomputable def boolUniformMeasure : Measure Bool := (1 / 2 : ENNReal) • Measure.count

private lemma isProbabilityMeasure_boolUniform : IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  rw [boolUniformMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_boolUniform (f : Bool → ℝ) :
    ∫ ω, f ω ∂boolUniformMeasure = (1 / 2) * (f true + f false) := by
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniform
  rw [integral_fintype Integrable.of_finite]; simp [Measure.real, boolUniformMeasure]; ring

private lemma riskyExpectedUtilityChange_one_of_nonneg {η X : ℝ} (hη : η ∈ Ico (0 : ℝ) 1)
    (hX : 0 ≤ X) {Z : Bool → ℝ} (hZ : ∀ ω, 0 ≤ Z ω) :
    riskyExpectedUtilityChange boolUniformMeasure 1 η X Z =
      ((X + 1) ^ (1 - η) / (1 - η)) *
        ((1 / 2) * ((Real.exp ((1 - η) * Z true) - 1) + (Real.exp ((1 - η) * Z false) - 1))) := by
  have h1η_ne : 1 - η ≠ 0 := ne_of_gt (sub_pos.mpr hη.2)
  have hterm : ∀ ω, yeoJohnson η (yjStep 1 X (Z ω)) - yeoJohnson η X =
      ((X + 1) ^ (1 - η) / (1 - η)) * (Real.exp ((1 - η) * Z ω) - 1) := by
    intro ω
    have hxz : 0 ≤ Real.log (X + 1) + Z ω := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ X + 1), hZ ω]
    have hstep : yjStep 1 X (Z ω) = (X + 1) * Real.exp (Z ω) - 1 := yjStep_one_of_nonneg hX hxz
    have hstep_nonneg : 0 ≤ yjStep 1 X (Z ω) := by
      have : 1 ≤ (X + 1) * Real.exp (Z ω) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (hZ ω))
      linarith
    rw [yeoJohnson_nonneg_of_ne_one hstep_nonneg (ne_of_lt hη.2),
      yeoJohnson_nonneg_of_ne_one hX (ne_of_lt hη.2), hstep, sub_add_cancel,
      Real.mul_rpow (by linarith) (le_of_lt (Real.exp_pos (Z ω))),
      ← Real.exp_mul, mul_comm (Z ω) (1 - η)]
    field_simp [h1η_ne]; ring
  rw [riskyExpectedUtilityChange_def, integral_boolUniform, hterm true, hterm false]; ring

/-- Failure of decision convergence at `γ = 1` (`\label{appendixB}`, lines 579–590): for every
`η ∈ [0, 1)`, there exist bounded measurable gambles `Z₁, Z₂` with `𝔼[Z₂] < 𝔼[Z₁]` such that
the `η`-agent strictly prefers `Z₂` over `Z₁` for every `X ≥ 0`, so preferences never converge to
those of the growth-rate maximizing agent as `X → +∞`. -/
theorem no_decision_convergence_at_one {η : ℝ} (hη : η ∈ Ico (0 : ℝ) 1) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Z₁ Z₂ : Bool → ℝ),
      Measurable Z₁ ∧ Measurable Z₂ ∧
      (∃ M : ℝ, (∀ ω, |Z₁ ω| ≤ M) ∧ (∀ ω, |Z₂ ω| ≤ M)) ∧
      ∫ ω, Z₂ ω ∂P < ∫ ω, Z₁ ω ∂P ∧
      (∀ X : ℝ, 0 ≤ X →
        riskyExpectedUtilityChange P 1 η X Z₁ < riskyExpectedUtilityChange P 1 η X Z₂) ∧
      ¬ ∀ᶠ X : ℝ in atTop,
        riskyExpectedUtilityChange P 1 η X Z₂ < riskyExpectedUtilityChange P 1 η X Z₁ := by
  let p : ℝ := 1 - η
  have hp_pos : 0 < p := sub_pos.mpr hη.2
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  let a : ℝ := Real.log 9 / p
  let c : ℝ := Real.log 4 / p
  have ha_pos : 0 < a := div_pos (Real.log_pos (by norm_num)) hp_pos
  have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) hp_pos
  let Z₁ : Bool → ℝ := fun _ ↦ c
  let Z₂ : Bool → ℝ := fun ω ↦ if ω then a else 0
  have hpref : ∀ X : ℝ, 0 ≤ X →
      riskyExpectedUtilityChange boolUniformMeasure 1 η X Z₁ <
        riskyExpectedUtilityChange boolUniformMeasure 1 η X Z₂ := by
    intro X hX
    have hZ₂_nonneg : ∀ ω, 0 ≤ Z₂ ω := fun ω ↦ by cases ω <;> simp [Z₂, le_of_lt ha_pos]
    rw [riskyExpectedUtilityChange_one_of_nonneg hη hX (fun _ ↦ le_of_lt hc_pos),
      riskyExpectedUtilityChange_one_of_nonneg hη hX hZ₂_nonneg,
      show (1 - η) * Z₁ true = Real.log 4 from mul_div_cancel₀ _ hp_ne,
      show (1 - η) * Z₂ true = Real.log 9 by
        change p * (if true = true then a else 0) = Real.log 9
        simp only [↓reduceIte]; exact mul_div_cancel₀ _ hp_ne,
      show (1 - η) * Z₂ false = 0 by simp [Z₂],
      Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_zero]
    have hscale : 0 < (X + 1) ^ (1 - η) / (1 - η) :=
      div_pos (Real.rpow_pos_of_pos (by linarith) _) hp_pos
    nlinarith
  refine ⟨boolUniformMeasure, isProbabilityMeasure_boolUniform, Z₁, Z₂,
    measurable_of_countable _, measurable_of_countable _, ?_, ?_, hpref, ?_⟩
  · refine ⟨a, fun _ ↦ ?_, fun ω ↦ ?_⟩
    · simp only [Z₁, abs_of_pos hc_pos]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by norm_num) (by norm_num)) (le_of_lt hp_pos)
    · cases ω <;> simp [Z₂, abs_of_pos ha_pos, le_of_lt ha_pos]
  · rw [integral_boolUniform, integral_boolUniform]
    simp only [Z₁, Z₂, ↓reduceIte, Bool.false_eq_true, add_zero]
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [show (1 / 2 : ℝ) * a = Real.log 3 / p by dsimp [a]; rw [hlog9]; ring,
      show (1 / 2 : ℝ) * (c + c) = Real.log 4 / p by dsimp [c]; ring]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hp_pos
  · intro h_ev
    obtain ⟨M, hM⟩ := eventually_atTop.mp h_ev
    linarith [hM (max M 0) (le_max_left _ _), hpref (max M 0) (le_max_right _ _)]

end FailureAtOne

end Papers.arxiv_2308_07054

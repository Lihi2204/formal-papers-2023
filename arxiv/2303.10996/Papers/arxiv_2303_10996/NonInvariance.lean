module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu,
   Torbjörn E. M. Nordling, "An analysis of $\mathbb{P}$-invariance and dynamical compensation
   properties from a control perspective", arXiv:2303.10996 (v1),
   https://arxiv.org/abs/2303.10996v1, DOI: https://doi.org/10.1186/s12859-024-05718-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10996.PInvariance
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Non-$\mathbb{P}$-Invariance and Failure of Dynamical Compensation for `b` and `c`

This module formalizes the negative $\mathbb{P}$-invariance and non-dynamical-compensation (non-DC)
theorems for the open-loop growth rate `b` and the integral adaptation rate `c` from Section 3.2
(`\label{subsec:dc_p-invariance_result}`, Eqs. (18)–(26) and Eqs. (28)–(29)) of Ashyani, Wu, Hsu,
and Nordling (`arXiv:2303.10996v1`):

1. Non-equivariance, non-$\mathbb{P}$-invariance, and failure of dynamical compensation with
   respect to `b` (`adaptivePISystemB`, `alphaB`, `not_isPEquivariant_b`, `not_isPInvariant_b`,
   `not_isPEquivariant_b_of_nonempty`, `adaptivePI_variableSub_b`,
   `not_dynamicalCompensation_b`, `not_dynamicalCompensation_b_of_eq2`,
   `not_dynamicalCompensation_b_any_init`).
2. Non-equivariance, non-$\mathbb{P}$-invariance, and failure of dynamical compensation with
   respect to `c` in both the `(y, z)` output-`z` formulation (`adaptivePISystemC_zOutput`,
   `alphaC_zOutput`, `not_isPEquivariant_c_zOutput`, `not_isPInvariant_c_zOutput`,
   `not_isPEquivariant_c_zOutput_of_nonempty`) and the `(z, y)` output-`y` formulation
   (`adaptivePISystemC_yOutput`, `not_isPEquivariant_c_yOutput`, `not_isPInvariant_c_yOutput`,
   `not_isPEquivariant_c_yOutput_of_nonempty`, `adaptivePI_variableSub_c`,
   `not_dynamicalCompensation_c`, `not_dynamicalCompensation_c_of_eq2`,
   `not_dynamicalCompensation_c_any_init`).

## Main declarations

- `adaptivePISystemB`, `alphaB`, `hasDerivAt_alphaB_fst`, `hasDerivAt_alphaB_snd`,
  `not_isPEquivariant_b`, `not_isPInvariant_b`, `not_isPEquivariant_b_of_nonempty`:
  non-$\mathbb{P}$-invariance for `b`.
- `adaptivePI_variableSub_b`, `not_dynamicalCompensation_b`,
  `not_dynamicalCompensation_b_of_eq2`, `not_dynamicalCompensation_b_any_init`:
  failure of dynamical compensation for `b`.
- `alphaC_zOutput`, `hasDerivAt_alphaC_zOutput_fst`, `adaptivePISystemC_zOutput`,
  `not_isPEquivariant_c_zOutput`, `not_isPInvariant_c_zOutput`,
  `not_isPEquivariant_c_zOutput_of_nonempty`: non-$\mathbb{P}$-invariance for `c` (output `z`).
- `adaptivePISystemC_yOutput`, `not_isPEquivariant_c_yOutput`, `not_isPInvariant_c_yOutput`,
  `not_isPEquivariant_c_yOutput_of_nonempty`, `adaptivePI_variableSub_c`,
  `not_dynamicalCompensation_c`, `not_dynamicalCompensation_c_of_eq2`,
  `not_dynamicalCompensation_c_any_init`: non-$\mathbb{P}$-invariance (output `y`) and
  failure of dynamical compensation for `c`.

## Source correspondence

- `elsarticle-template-num_single_column.tex`, Section 3.2
  (`\label{subsec:dc_p-invariance_result}`, Section 3.2.1 Eqs. (18)–(26), Section 3.2.2
  Eqs. (28)–(29)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10996

open Set Filter Topology

/-- Adaptive PI system parameterized by open-loop growth rate `b` (nominal `b₀ = 1`) in
coordinates `(x₁, x₂) = (z, y)` with output `g(x₁, x₂) = x₂`. -/
noncomputable def adaptivePISystemB (c l s r₀ d₀ : ℝ) :
    ParamControlODE (ℝ × ℝ) (ℝ × ℝ) ℝ ℝ where
  f x u b := (-c * x.1 * (u.1 - x.2), b * x.2 + u.2 + s * x.1 * (l * u.1 - x.2))
  g x _ _ := x.2
  γ b := ((d₀ + b * r₀) / (s * r₀ * (1 - l)), r₀)

/-- Candidate first-coordinate transformation `α_b(x₁, x₂)` forced by the second component of
vector-field equivariance when `s (l r - x₂) ≠ 0` (Section 3.2.1, Eq. (22)). -/
noncomputable def alphaB (s b l r x₁ x₂ : ℝ) : ℝ :=
  (x₂ + s * x₁ * (l * r - x₂) - b * x₂) / (s * (l * r - x₂))

/-- Partial derivative `∂α_b / ∂x₁ = 1` (Eq. (23a)). -/
theorem hasDerivAt_alphaB_fst (s b l r x₁ x₂ : ℝ) (hs : s ≠ 0) (hlr : l * r - x₂ ≠ 0) :
    HasDerivAt (fun u₁ ↦ alphaB s b l r u₁ x₂) 1 x₁ := by
  have hden : s * (l * r - x₂) ≠ 0 := mul_ne_zero hs hlr
  have hlin : HasDerivAt (fun u₁ ↦ x₂ + s * u₁ * (l * r - x₂) - b * x₂)
      (s * (l * r - x₂)) x₁ := by
    have h1 : HasDerivAt (fun u₁ ↦ s * u₁ * (l * r - x₂)) (s * (l * r - x₂)) x₁ := by
      have hid := (hasDerivAt_id x₁).const_mul s
      simpa [mul_assoc] using hid.mul_const (l * r - x₂)
    simpa using (h1.const_add x₂).sub_const (b * x₂)
  have hdiv := hlin.div_const (s * (l * r - x₂))
  rw [div_self hden] at hdiv
  exact hdiv

/-- Partial derivative `∂α_b / ∂x₂ = (1 - b)(s l r) / (s (l r - x₂))²` (Eq. (23b)). -/
theorem hasDerivAt_alphaB_snd (s b l r x₁ x₂ : ℝ) (hs : s ≠ 0) (hlr : l * r - x₂ ≠ 0) :
    HasDerivAt (fun u₂ ↦ alphaB s b l r x₁ u₂)
      ((1 - b) * (s * l * r) / (s * (l * r - x₂)) ^ 2) x₂ := by
  have hden : s * (l * r - x₂) ≠ 0 := mul_ne_zero hs hlr
  have h1 : HasDerivAt (fun u₂ ↦ l * r - u₂) (-1) x₂ := by
    simpa using (hasDerivAt_id x₂).const_sub (l * r)
  have hnum : HasDerivAt (fun u₂ ↦ u₂ + s * x₁ * (l * r - u₂) - b * u₂)
      (1 + s * x₁ * (-1) - b) x₂ := by
    have hsub := ((hasDerivAt_id x₂).add (h1.const_mul (s * x₁))).sub
      ((hasDerivAt_id x₂).const_mul b)
    convert hsub using 1
    · ext u₂
      simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hden_deriv : HasDerivAt (fun u₂ ↦ s * (l * r - u₂)) (-s) x₂ := by
    convert h1.const_mul s using 1
    ring
  convert hnum.div hden_deriv hden using 1
  · ext u₂
    simp [alphaB]
  · field_simp
    ring

/-- Non-equivariance with respect to `b` (Section 3.2.1, Eqs. (18)–(23)): whenever `b ≠ 1`,
`s ≠ 0`, `l ≠ 0`, `r ≠ 0`, no differentiable equivariance `(η, η')` exists on any open
set `Ω` containing a point `(x₁₀, x₂₀)` with `l r - x₂₀ ≠ 0`. -/
theorem not_isPEquivariant_b (c l s r₀ d₀ b r d x₁₀ x₂₀ : ℝ)
    (hb : b ≠ 1) (hs : s ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0)
    (hlr : l * r - x₂₀ ≠ 0) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hx₀ : (x₁₀, x₂₀) ∈ Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPEquivariantOn (adaptivePISystemB c l s r₀ d₀) 1 b Ω η η' := by
  rw [isPEquivariantOn_iff]
  intro ⟨hdiff, hf, hg⟩
  have hden0 : s * (l * r - x₂₀) ≠ 0 := mul_ne_zero hs hlr
  have hη2 : ∀ x ∈ Ω, (η x).2 = x.2 := fun x hx ↦ hg x hx (r, d)
  have hderiv2 := snd_fderiv_eq_snd_of_snd_eq hΩ hdiff hη2
  have hη1 : ∀ x ∈ Ω, l * r - x.2 ≠ 0 → (η x).1 = alphaB s b l r x.1 x.2 := by
    intro x hx hlrx
    have h2 := congrArg Prod.snd (hf x hx (r, d))
    simp only [adaptivePISystemB, hη2 x hx] at h2
    rw [hderiv2 x hx] at h2
    have hdenx : s * (l * r - x.2) ≠ 0 := mul_ne_zero hs hlrx
    simp only [alphaB]
    field_simp
    linarith
  have hopen_sub : IsOpen (Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0}) :=
    hΩ.inter (isOpen_ne.preimage (continuous_const.sub continuous_snd))
  have hderiv1 : ∀ x ∈ Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0}, ∀ v : ℝ × ℝ,
      (η' x v).1 = v.1 + ((1 - b) * (s * l * r) / (s * (l * r - x.2)) ^ 2) * v.2 := by
    intro x hx v
    have hxΩ : x ∈ Ω := hx.1
    have hlrx : l * r - x.2 ≠ 0 := hx.2
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (η p).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (η' x)) x :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x (hdiff x hxΩ)
    have hd1_x0 : HasFDerivAt (fun p : ℝ × ℝ ↦ (η p).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (η' x)) (x.1 + 0, x.2) := by
      simpa using hd1
    have hcurve1 : HasDerivAt (fun t : ℝ ↦ (x.1 + t, x.2)) ((1 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add x.1).prodMk (hasDerivAt_const (0 : ℝ) x.2)
    have hd_line1 : HasDerivAt (fun t ↦ (η (x.1 + t, x.2)).1) ((η' x (1, 0)).1) 0 := by
      convert hd1_x0.comp_hasDerivAt 0 hcurve1 using 1
      · ext t
        rfl
      · rfl
    have hshift1 : HasDerivAt (fun t : ℝ ↦ x.1 + t) (1 : ℝ) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add x.1
    have ha1_x0 : HasDerivAt (fun u₁ ↦ alphaB s b l r u₁ x.2) 1 (x.1 + 0) := by
      simpa using hasDerivAt_alphaB_fst s b l r x.1 x.2 hs hlrx
    have hd_line1' : HasDerivAt (fun t ↦ alphaB s b l r (x.1 + t) x.2) 1 0 := by
      have hcomp := ha1_x0.comp 0 hshift1
      rw [mul_one] at hcomp
      exact hcomp
    have heq_line1 : (fun t ↦ (η (x.1 + t, x.2)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun t ↦ alphaB s b l r (x.1 + t) x.2) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (x.1 + t, x.2)) 0 := by fun_prop
      exact (hcont.eventually (hopen_sub.mem_nhds (by simpa using hx))).mono
        (fun t ht ↦ hη1 _ ht.1 ht.2)
    have hv1 : (η' x (1, 0)).1 = 1 :=
      (hd_line1.congr_of_eventuallyEq heq_line1.symm).unique hd_line1'
    have hd1_0y : HasFDerivAt (fun p : ℝ × ℝ ↦ (η p).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (η' x)) (x.1, x.2 + 0) := by
      simpa using hd1
    have hcurve2 : HasDerivAt (fun t : ℝ ↦ (x.1, x.2 + t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) x.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add x.2)
    have hd_line2 : HasDerivAt (fun t ↦ (η (x.1, x.2 + t)).1) ((η' x (0, 1)).1) 0 := by
      convert hd1_0y.comp_hasDerivAt 0 hcurve2 using 1
      · ext t
        rfl
      · rfl
    have hshift2 : HasDerivAt (fun t : ℝ ↦ x.2 + t) (1 : ℝ) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add x.2
    have ha2_0y : HasDerivAt (fun u₂ ↦ alphaB s b l r x.1 u₂)
        ((1 - b) * (s * l * r) / (s * (l * r - x.2)) ^ 2) (x.2 + 0) := by
      simpa using hasDerivAt_alphaB_snd s b l r x.1 x.2 hs hlrx
    have hd_line2' : HasDerivAt (fun t ↦ alphaB s b l r x.1 (x.2 + t))
        ((1 - b) * (s * l * r) / (s * (l * r - x.2)) ^ 2) 0 := by
      have hcomp := ha2_0y.comp 0 hshift2
      rw [mul_one] at hcomp
      exact hcomp
    have heq_line2 : (fun t ↦ (η (x.1, x.2 + t)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun t ↦ alphaB s b l r x.1 (x.2 + t)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (x.1, x.2 + t)) 0 := by fun_prop
      exact (hcont.eventually (hopen_sub.mem_nhds (by simpa using hx))).mono
        (fun t ht ↦ hη1 _ ht.1 ht.2)
    have hv2 : (η' x (0, 1)).1 = (1 - b) * (s * l * r) / (s * (l * r - x.2)) ^ 2 :=
      (hd_line2.congr_of_eventuallyEq heq_line2.symm).unique hd_line2'
    have hv_decomp : v = v.1 • (1, 0) + v.2 • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hv1, hv2,
      smul_eq_mul, smul_eq_mul]
    ring
  have h1_eq : ∀ x ∈ Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0},
      -c * alphaB s b l r x.1 x.2 * (r - x.2) =
        (-c * x.1 * (r - x.2)) +
          ((1 - b) * (s * l * r) / (s * (l * r - x.2)) ^ 2) *
            (1 * x.2 + d + s * x.1 * (l * r - x.2)) := by
    intro x hx
    have hcomp1 := congrArg Prod.fst (hf x hx.1 (r, d))
    simp only [adaptivePISystemB, hη1 x hx.1 hx.2, hη2 x hx.1] at hcomp1
    rw [hderiv1 x hx] at hcomp1
    exact hcomp1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_sub (x₁₀, x₂₀) ⟨hx₀, hlr⟩
  set ε : ℝ := δ / 2
  have hε : ε ≠ 0 := (half_pos hδ).ne'
  have hp0 : (x₁₀, x₂₀) ∈ Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0} := ⟨hx₀, hlr⟩
  have hp1 : (x₁₀ + ε, x₂₀) ∈ Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0} := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [hδ]⟩
    simp only [Real.dist_eq, add_sub_cancel_left, ε, abs_div, abs_of_pos hδ, Nat.abs_ofNat]
    linarith
  have heq0 := h1_eq (x₁₀, x₂₀) hp0
  have heq1 := h1_eq (x₁₀ + ε, x₂₀) hp1
  simp only [alphaB] at heq0 heq1
  have hdiff_eq :
      -c * (s * ε * (l * r - x₂₀) / (s * (l * r - x₂₀))) * (r - x₂₀) =
        (-c * ε * (r - x₂₀)) +
          ((1 - b) * (s * l * r) / (s * (l * r - x₂₀)) ^ 2) * (s * ε * (l * r - x₂₀)) := by
    linear_combination heq1 - heq0
  have hprod : l * r * (1 - b) = 0 := by
    field_simp at hdiff_eq
    linarith
  rcases mul_eq_zero.mp hprod with hlr0 | h1b
  · rcases mul_eq_zero.mp hlr0 with hl0 | hr0
    · exact hl hl0
    · exact hr hr0
  · exact hb (sub_eq_zero.mp h1b).symm

/-- Non-$\mathbb{P}$-invariance with respect to `b` on any open set `Ω` containing a point
with `l r - x₂₀ ≠ 0`. -/
theorem not_isPInvariant_b (c l s r₀ d₀ b r d x₁₀ x₂₀ : ℝ)
    (hb : b ≠ 1) (hs : s ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0)
    (hlr : l * r - x₂₀ ≠ 0) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hx₀ : (x₁₀, x₂₀) ∈ Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPInvariantOn (adaptivePISystemB c l s r₀ d₀) 1 b Ω η η' :=
  fun h ↦ not_isPEquivariant_b c l s r₀ d₀ b r d x₁₀ x₂₀ hb hs hl hr hlr hΩ hx₀
    h.isPEquivariantOn

/-- Non-equivariance (and hence non-$\mathbb{P}$-invariance) with respect to `b` holds on every
nonempty open set `Ω ⊆ ℝ²` whenever `b ≠ 1`, `s ≠ 0`, `l ≠ 0`. -/
theorem not_isPEquivariant_b_of_nonempty (c l s r₀ d₀ b : ℝ)
    (hb : b ≠ 1) (hs : s ≠ 0) (hl : l ≠ 0)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPEquivariantOn (adaptivePISystemB c l s r₀ d₀) 1 b Ω η η' := by
  obtain ⟨⟨x₁₀, x₂₀⟩, hx₀, _, hne1, _⟩ := exists_avoid_three_in_open hΩ hne 0 l 0
  exact not_isPEquivariant_b c l s r₀ d₀ b 1 0 x₁₀ x₂₀ hb hs hl one_ne_zero
    (by simpa [sub_ne_zero] using hne1.symm) hΩ hx₀

/-- Variable substitution `v₁ = x₁`, `v₂ = b x₂` for `b ≠ 0` (Section 3.2.2, Eq. (28)):
demonstrates that scaling `x₂` by `b` fails to remove `b` from the equations. -/
theorem adaptivePI_variableSub_b (P : AdaptivePI) (hb : P.b ≠ 0) {r d x₁ x₂ : ℝ → ℝ}
    (hsol : IsAdaptivePISol P r d x₂ x₁) :
    ∀ t : ℝ,
      HasDerivAt x₁ (-P.c * x₁ t * (r t - P.b⁻¹ * (P.b * x₂ t))) t ∧
      HasDerivAt (fun τ ↦ P.b * x₂ τ)
        (P.b * (P.b * x₂ t) + P.b * d t +
          P.b * x₁ t * (P.s * (P.l * r t - P.b⁻¹ * (P.b * x₂ t)))) t := by
  have hsol' := (isAdaptivePISol_iff P r d x₂ x₁).mp hsol
  intro t
  obtain ⟨hy, hx⟩ := hsol' t
  refine ⟨?_, ?_⟩
  · convert hx using 1
    field_simp
  · convert hy.const_mul P.b using 1
    field_simp

/-- Failure of dynamical compensation for `b` from nominal initial state `E₂(b₀)`: when `b ≠ b₀`,
`s ≠ 0`, `r ≠ 0`, `l ≠ 1`, and `T > 0`, no solution `(y, z)` of the parameter-`b` system
initialized at `E₂(b₀)` can keep the output constant at `y(t) = r` on `[0, T]`. -/
theorem not_dynamicalCompensation_b (P : AdaptivePI) (b₀ r d T : ℝ)
    (hb : P.b ≠ b₀) (hs : P.s ≠ 0) (hr : r ≠ 0) (hl : P.l ≠ 1) (hT : 0 < T)
    {y z : ℝ → ℝ}
    (hsol : IsAdaptivePISol P (fun _ ↦ r) (fun _ ↦ d) y z)
    (hinit : (y 0, z 0) = equilibrium2 { P with b := b₀ } r d)
    (hy_const : ∀ t ∈ Icc (0 : ℝ) T, y t = r) :
    False := by
  have heq := eq_equilibrium2_of_y_const hs hr hl hT hsol hy_const
  rw [hinit, equilibrium2_def, equilibrium2_def] at heq
  have hz_eq := congrArg Prod.snd heq
  have hl' : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl.symm
  have hprod : (b₀ - P.b) * r = 0 := by
    field_simp at hz_eq
    linarith
  rcases mul_eq_zero.mp hprod with hbb | hr0
  · exact hb (sub_eq_zero.mp hbb).symm
  · exact hr hr0

/-- Failure of dynamical compensation for `b` even when each parameter value `b₁, b₂` initializes
at its own steady state `E₂(bᵢ, r₀, d₀)`: under a step input `(r₁, d₀)` with `r₁ ≠ r₀`, identical
output trajectories `y₁ =ᶠ[𝓝 0] y₂` force `b₁ = b₂` whenever `l ≠ 0`, `l ≠ 1`, `r₀ ≠ 0`. -/
theorem not_dynamicalCompensation_b_of_eq2 (P : AdaptivePI) (b₂ r₀ d₀ r₁ d₁ : ℝ)
    (hs : P.s ≠ 0) (hl0 : P.l ≠ 0) (hl1 : P.l ≠ 1) (hr₀ : r₀ ≠ 0) (hr1 : r₁ ≠ r₀)
    {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (hsol1 : IsAdaptivePISol P (fun _ ↦ r₁) (fun _ ↦ d₁) y₁ z₁)
    (hsol2 : IsAdaptivePISol { P with b := b₂ } (fun _ ↦ r₁) (fun _ ↦ d₁) y₂ z₂)
    (hinit1 : (y₁ 0, z₁ 0) = equilibrium2 P r₀ d₀)
    (hinit2 : (y₂ 0, z₂ 0) = equilibrium2 { P with b := b₂ } r₀ d₀)
    (hy_eq : y₁ =ᶠ[𝓝 (0 : ℝ)] y₂) :
    P.b = b₂ := by
  have h1 := ((isAdaptivePISol_iff P (fun _ ↦ r₁) (fun _ ↦ d₁) y₁ z₁).mp hsol1 0).1.deriv
  have h2 := ((isAdaptivePISol_iff { P with b := b₂ }
    (fun _ ↦ r₁) (fun _ ↦ d₁) y₂ z₂).mp hsol2 0).1.deriv
  have hd_eq : deriv y₁ 0 = deriv y₂ 0 := hy_eq.deriv_eq
  rw [h1, h2] at hd_eq
  rw [equilibrium2_def] at hinit1 hinit2
  have hy10 : y₁ 0 = r₀ := congrArg Prod.fst hinit1
  have hz10 : z₁ 0 = (d₀ + P.b * r₀) / (P.s * r₀ * (1 - P.l)) := congrArg Prod.snd hinit1
  have hy20 : y₂ 0 = r₀ := congrArg Prod.fst hinit2
  have hz20 : z₂ 0 = (d₀ + b₂ * r₀) / (P.s * r₀ * (1 - P.l)) := congrArg Prod.snd hinit2
  rw [hy10, hz10, hy20, hz20] at hd_eq
  have hl' : 1 - P.l ≠ 0 := sub_ne_zero.mpr hl1.symm
  have hprod' : r₀ * ((P.b - b₂) * (P.l * (r₁ - r₀))) = 0 := by
    field_simp at hd_eq
    linarith
  have hprod : (P.b - b₂) * (P.l * (r₁ - r₀)) = 0 :=
    (mul_eq_zero.mp hprod').resolve_left hr₀
  rcases mul_eq_zero.mp hprod with hbb | hlr
  · exact sub_eq_zero.mp hbb
  · rcases mul_eq_zero.mp hlr with hlz | hrr
    · exact False.elim (hl0 hlz)
    · exact False.elim (hr1 (sub_eq_zero.mp hrr))

/-- Universal failure of dynamical compensation for `b` under arbitrary parameter-dependent initial
states `γ(b)`: if steady-state solutions `(y₁ᶜ, z₁ᶜ)` and `(y₂ᶜ, z₂ᶜ)` under `(r₀, d₀)` keep
output `r₀` on `[0, T]`, then step-response solutions `(y₁, z₁)` and `(y₂, z₂)` from those same
initial states under `(r₁, d₀)` (`r₁ ≠ r₀`) cannot have matching outputs unless `b₁ = b₂`. -/
theorem not_dynamicalCompensation_b_any_init (P : AdaptivePI) (b₂ r₀ d₀ r₁ d₁ T : ℝ)
    (hs : P.s ≠ 0) (hl0 : P.l ≠ 0) (hl1 : P.l ≠ 1) (hr₀ : r₀ ≠ 0) (hr1 : r₁ ≠ r₀) (hT : 0 < T)
    {y₁c z₁c y₂c z₂c y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (hc1 : IsAdaptivePISol P (fun _ ↦ r₀) (fun _ ↦ d₀) y₁c z₁c)
    (hc2 : IsAdaptivePISol { P with b := b₂ } (fun _ ↦ r₀) (fun _ ↦ d₀) y₂c z₂c)
    (hyc1 : ∀ t ∈ Icc (0 : ℝ) T, y₁c t = r₀) (hyc2 : ∀ t ∈ Icc (0 : ℝ) T, y₂c t = r₀)
    (hsol1 : IsAdaptivePISol P (fun _ ↦ r₁) (fun _ ↦ d₁) y₁ z₁)
    (hsol2 : IsAdaptivePISol { P with b := b₂ } (fun _ ↦ r₁) (fun _ ↦ d₁) y₂ z₂)
    (hmatch1 : (y₁ 0, z₁ 0) = (y₁c 0, z₁c 0)) (hmatch2 : (y₂ 0, z₂ 0) = (y₂c 0, z₂c 0))
    (hy_eq : y₁ =ᶠ[𝓝 (0 : ℝ)] y₂) :
    P.b = b₂ :=
  not_dynamicalCompensation_b_of_eq2 P b₂ r₀ d₀ r₁ d₁ hs hl0 hl1 hr₀ hr1 hsol1 hsol2
    (hmatch1.trans (eq_equilibrium2_of_y_const hs hr₀ hl1 hT hc1 hyc1))
    (hmatch2.trans (eq_equilibrium2_of_y_const (P := { P with b := b₂ })
      hs hr₀ hl1 hT hc2 hyc2)) hy_eq

/-- Candidate transformation `α_c(x₁, x₂) = ((c - 1) r + x₁) / c` in Section 3.2.1, Eq. (26),
where `(x₁, x₂) = (y, z)` and output is `z = x₂`. -/
noncomputable def alphaC_zOutput (c r x₁ : ℝ) : ℝ :=
  ((c - 1) * r + x₁) / c

/-- Partial derivative `∂α_c / ∂x₁ = 1 / c` (Section 3.2.1, unnumbered display after Eq. (26)). -/
theorem hasDerivAt_alphaC_zOutput_fst (c r x₁ : ℝ) :
    HasDerivAt (fun u₁ ↦ alphaC_zOutput c r u₁) c⁻¹ x₁ := by
  have h1 : HasDerivAt (fun u₁ ↦ (c - 1) * r + u₁) 1 x₁ := by
    simpa using (hasDerivAt_id x₁).const_add ((c - 1) * r)
  have h2 := h1.div_const c
  simpa [alphaC_zOutput, div_eq_inv_mul] using h2

/-- Adaptive PI system parameterized by `c` (nominal `c₀ = 1`) in the coordinates
`(x₁, x₂) = (y, z)` with output `z = x₂` used in Section 3.2.1, Eqs. (24)–(26). -/
noncomputable def adaptivePISystemC_zOutput (b l s r₀ d₀ : ℝ) :
    ParamControlODE (ℝ × ℝ) (ℝ × ℝ) ℝ ℝ where
  f x u c := (b * x.1 + u.2 + s * x.2 * (l * u.1 - x.1), -c * x.2 * (u.1 - x.1))
  g x _ _ := x.2
  γ _ := (r₀, (d₀ + b * r₀) / (s * r₀ * (1 - l)))

/-- Non-equivariance with respect to `c` in the `(x₁, x₂) = (y, z)` output-`z` formulation
(Section 3.2.1, Eqs. (24)–(26)): whenever `c ≠ 0`, `c ≠ 1`, `s ≠ 0`, `r ≠ 0`, `l ≠ 1`, no
differentiable equivariance `(η, η')` exists on any open set `Ω` containing `(x₁₀, x₂₀)` with
`x₂₀ ≠ 0` and `x₂₀ ≠ (d + b r) / (s r (1 - l))`. -/
theorem not_isPEquivariant_c_zOutput (b l s r₀ d₀ c r d x₁₀ x₂₀ : ℝ)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : s ≠ 0) (hr : r ≠ 0) (hl : l ≠ 1)
    (hx₂₀_ne : x₂₀ ≠ 0) (hx₂₀_eq : x₂₀ ≠ (d + b * r) / (s * r * (1 - l)))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hx₀ : (x₁₀, x₂₀) ∈ Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPEquivariantOn (adaptivePISystemC_zOutput b l s r₀ d₀) 1 c Ω η η' := by
  rw [isPEquivariantOn_iff]
  intro ⟨hdiff, hf, hg⟩
  have hl' : 1 - l ≠ 0 := sub_ne_zero.mpr hl.symm
  have hη2 : ∀ x ∈ Ω, (η x).2 = x.2 := fun x hx ↦ hg x hx (r, d)
  have hderiv2 := snd_fderiv_eq_snd_of_snd_eq hΩ hdiff hη2
  have hη1 : ∀ x ∈ Ω, x.2 ≠ 0 → (η x).1 = alphaC_zOutput c r x.1 := by
    intro x hx hx2
    have h2 := congrArg Prod.snd (hf x hx (r, d))
    simp only [adaptivePISystemC_zOutput, hη2 x hx] at h2
    rw [hderiv2 x hx] at h2
    dsimp only at h2
    have hprod : (c * (η x).1 - ((c - 1) * r + x.1)) * x.2 = 0 := by linarith
    have hlin : c * (η x).1 - ((c - 1) * r + x.1) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hx2
    simp only [alphaC_zOutput]
    field_simp
    linarith
  have hopen_sub : IsOpen (Ω ∩ {p : ℝ × ℝ | p.2 ≠ 0}) :=
    hΩ.inter (isOpen_ne.preimage continuous_snd)
  have hp0 : (x₁₀, x₂₀) ∈ Ω ∩ {p : ℝ × ℝ | p.2 ≠ 0} := ⟨hx₀, hx₂₀_ne⟩
  have hderiv1 : ∀ v : ℝ × ℝ, (η' (x₁₀, x₂₀) v).1 = c⁻¹ * v.1 := by
    intro v
    have heq : (fun p : ℝ × ℝ ↦ (η p).1) =ᶠ[𝓝 (x₁₀, x₂₀)]
        (fun p : ℝ × ℝ ↦ alphaC_zOutput c r p.1) :=
      Filter.eventuallyEq_of_mem (hopen_sub.mem_nhds hp0) (fun p hp ↦ hη1 p hp.1 hp.2)
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (η p).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (η' (x₁₀, x₂₀))) (x₁₀, x₂₀) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (x₁₀, x₂₀) (hdiff (x₁₀, x₂₀) hx₀)
    have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ alphaC_zOutput c r p.1)
        (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₁₀, x₂₀) := by
      convert (hasDerivAt_alphaC_zOutput_fst c r x₁₀).comp_hasFDerivAt (x₁₀, x₂₀)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt using 1
      ext p
      rfl
    have huniq := (hd1.congr_of_eventuallyEq heq.symm).unique hd2
    simpa [smul_eq_mul] using DFunLike.congr_fun huniq v
  have hcomp1 := congrArg Prod.fst (hf (x₁₀, x₂₀) hx₀ (r, d))
  simp only [adaptivePISystemC_zOutput, hη1 (x₁₀, x₂₀) hx₀ hx₂₀_ne, hη2 (x₁₀, x₂₀) hx₀] at hcomp1
  rw [hderiv1] at hcomp1
  simp only [alphaC_zOutput] at hcomp1
  have hnum0 : (c - 1) * (b * r + d + s * x₂₀ * (l * r - r)) = 0 := by
    field_simp at hcomp1
    linarith
  rcases mul_eq_zero.mp hnum0 with hc_sub | hline
  · exact hc1 (sub_eq_zero.mp hc_sub)
  · apply hx₂₀_eq
    field_simp
    linarith

/-- Non-$\mathbb{P}$-invariance with respect to `c` in the `(x₁, x₂) = (y, z)` output-`z`
formulation (Section 3.2.1, Eqs. (24)–(26)). -/
theorem not_isPInvariant_c_zOutput (b l s r₀ d₀ c r d x₁₀ x₂₀ : ℝ)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : s ≠ 0) (hr : r ≠ 0) (hl : l ≠ 1)
    (hx₂₀_ne : x₂₀ ≠ 0) (hx₂₀_eq : x₂₀ ≠ (d + b * r) / (s * r * (1 - l)))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hx₀ : (x₁₀, x₂₀) ∈ Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPInvariantOn (adaptivePISystemC_zOutput b l s r₀ d₀) 1 c Ω η η' :=
  fun h ↦ not_isPEquivariant_c_zOutput b l s r₀ d₀ c r d x₁₀ x₂₀ hc0 hc1 hs hr hl hx₂₀_ne
    hx₂₀_eq hΩ hx₀ h.isPEquivariantOn

/-- Non-equivariance (and hence non-$\mathbb{P}$-invariance) with respect to `c` in the output-`z`
formulation holds on every nonempty open set `Ω ⊆ ℝ²` whenever `c ≠ 0`, `c ≠ 1`, `s ≠ 0`,
`l ≠ 1`. -/
theorem not_isPEquivariant_c_zOutput_of_nonempty (b l s r₀ d₀ c : ℝ)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : s ≠ 0) (hl : l ≠ 1)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPEquivariantOn (adaptivePISystemC_zOutput b l s r₀ d₀) 1 c Ω η η' := by
  obtain ⟨⟨x₁₀, x₂₀⟩, hx₀, _, hne1, hne2⟩ :=
    exists_avoid_three_in_open hΩ hne 0 0 ((0 + b * 1) / (s * 1 * (1 - l)))
  exact not_isPEquivariant_c_zOutput b l s r₀ d₀ c 1 0 x₁₀ x₂₀ hc0 hc1 hs one_ne_zero hl
    hne1 hne2 hΩ hx₀

/-- Adaptive PI system parameterized by `c` (nominal `c₀ = 1`) in the original state-output
coordinates `(x₁, x₂) = (z, y)` with output `g(x₁, x₂) = x₂ = y` (Eq. (15)). -/
noncomputable def adaptivePISystemC_yOutput (b l s r₀ d₀ : ℝ) :
    ParamControlODE (ℝ × ℝ) (ℝ × ℝ) ℝ ℝ where
  f x u c := (-c * x.1 * (u.1 - x.2), b * x.2 + u.2 + s * x.1 * (l * u.1 - x.2))
  g x _ _ := x.2
  γ _ := ((d₀ + b * r₀) / (s * r₀ * (1 - l)), r₀)

/-- Non-equivariance with respect to `c` for the actual system output `y = x₂`: whenever `c ≠ 1`
and `s ≠ 0`, no differentiable equivariance `(η, η')` exists on any open set `Ω` containing a
point `(x₁₀, x₂₀)` with `x₁₀ ≠ 0`, `x₂₀ ≠ r`, and `l r - x₂₀ ≠ 0`. -/
theorem not_isPEquivariant_c_yOutput (b l s r₀ d₀ c r d x₁₀ x₂₀ : ℝ)
    (hc1 : c ≠ 1) (hs : s ≠ 0) (hx₁₀ : x₁₀ ≠ 0) (hx₂₀_r : x₂₀ ≠ r) (hlr : l * r - x₂₀ ≠ 0)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hx₀ : (x₁₀, x₂₀) ∈ Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPEquivariantOn (adaptivePISystemC_yOutput b l s r₀ d₀) 1 c Ω η η' := by
  rw [isPEquivariantOn_iff]
  intro ⟨hdiff, hf, hg⟩
  have hη2 : ∀ x ∈ Ω, (η x).2 = x.2 := fun x hx ↦ hg x hx (r, d)
  have hderiv2 := snd_fderiv_eq_snd_of_snd_eq hΩ hdiff hη2
  have hη1 : ∀ x ∈ Ω, l * r - x.2 ≠ 0 → (η x).1 = x.1 := by
    intro x hx hlrx
    have h2 := congrArg Prod.snd (hf x hx (r, d))
    simp only [adaptivePISystemC_yOutput, hη2 x hx] at h2
    rw [hderiv2 x hx] at h2
    dsimp only at h2
    have hprod : (s * (l * r - x.2)) * ((η x).1 - x.1) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hden | hdiff1
    · exact False.elim (mul_ne_zero hs hlrx hden)
    · exact sub_eq_zero.mp hdiff1
  have hopen_sub : IsOpen (Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0}) :=
    hΩ.inter (isOpen_ne.preimage (continuous_const.sub continuous_snd))
  have hp0 : (x₁₀, x₂₀) ∈ Ω ∩ {p : ℝ × ℝ | l * r - p.2 ≠ 0} := ⟨hx₀, hlr⟩
  have hderiv_id : η' (x₁₀, x₂₀) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have heq : η =ᶠ[𝓝 (x₁₀, x₂₀)] id :=
      Filter.eventuallyEq_of_mem (hopen_sub.mem_nhds hp0) fun p hp ↦ by
        ext
        · exact hη1 p hp.1 hp.2
        · exact hη2 p hp.1
    exact ((hdiff (x₁₀, x₂₀) hx₀).congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id (x₁₀, x₂₀))
  have hcomp1 := congrArg Prod.fst (hf (x₁₀, x₂₀) hx₀ (r, d))
  simp only [adaptivePISystemC_yOutput, hη1 (x₁₀, x₂₀) hx₀ hlr, hη2 (x₁₀, x₂₀) hx₀,
    hderiv_id, ContinuousLinearMap.id_apply] at hcomp1
  have hprod : ((c - 1) * x₁₀) * (r - x₂₀) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hcx | hrx
  · rcases mul_eq_zero.mp hcx with hc | hx1
    · exact hc1 (sub_eq_zero.mp hc)
    · exact hx₁₀ hx1
  · exact hx₂₀_r (sub_eq_zero.mp hrx).symm

/-- Non-$\mathbb{P}$-invariance with respect to `c` for the actual system output `y = x₂`. -/
theorem not_isPInvariant_c_yOutput (b l s r₀ d₀ c r d x₁₀ x₂₀ : ℝ)
    (hc1 : c ≠ 1) (hs : s ≠ 0) (hx₁₀ : x₁₀ ≠ 0) (hx₂₀_r : x₂₀ ≠ r) (hlr : l * r - x₂₀ ≠ 0)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hx₀ : (x₁₀, x₂₀) ∈ Ω)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPInvariantOn (adaptivePISystemC_yOutput b l s r₀ d₀) 1 c Ω η η' :=
  fun h ↦ not_isPEquivariant_c_yOutput b l s r₀ d₀ c r d x₁₀ x₂₀ hc1 hs hx₁₀ hx₂₀_r hlr hΩ hx₀
    h.isPEquivariantOn

/-- Non-equivariance (and hence non-$\mathbb{P}$-invariance) with respect to `c` for the output `y`
holds on every nonempty open set `Ω ⊆ ℝ²` whenever `c ≠ 1` and `s ≠ 0`. -/
theorem not_isPEquivariant_c_yOutput_of_nonempty (b l s r₀ d₀ c : ℝ)
    (hc1 : c ≠ 1) (hs : s ≠ 0) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {η : ℝ × ℝ → ℝ × ℝ} {η' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} :
    ¬ IsPEquivariantOn (adaptivePISystemC_yOutput b l s r₀ d₀) 1 c Ω η η' := by
  obtain ⟨⟨x₁₀, x₂₀⟩, hx₀, hne0, hne1, hne2⟩ := exists_avoid_three_in_open hΩ hne 0 1 l
  exact not_isPEquivariant_c_yOutput b l s r₀ d₀ c 1 0 x₁₀ x₂₀ hc1 hs hne0 hne1
    (by simpa [sub_ne_zero] using hne2.symm) hΩ hx₀

/-- Variable substitution `v₁ = c x₁`, `v₂ = x₂` for `c ≠ 0` (Section 3.2.2, Eq. (29)):
replaces `s` by `s / c` while leaving `-c v₁ (r(t) - v₂)` dependent on `c`. -/
theorem adaptivePI_variableSub_c (P : AdaptivePI) (hc : P.c ≠ 0) {r d x₁ x₂ : ℝ → ℝ}
    (hsol : IsAdaptivePISol P r d x₂ x₁) :
    IsAdaptivePISol { P with s := P.s / P.c } r d x₂ (fun t ↦ P.c * x₁ t) := by
  have hsol' := (isAdaptivePISol_iff P r d x₂ x₁).mp hsol
  rw [isAdaptivePISol_iff]
  intro t
  obtain ⟨hy, hx⟩ := hsol' t
  refine ⟨?_, ?_⟩
  · convert hy using 1
    field_simp
  · convert hx.const_mul P.c using 1
    ring

/-- Failure of dynamical compensation for `c`: if two solutions `(y₁, z₁)` (for `c₁`) and
`(y₂, z₂)` (for `c₂`) share the same initial state `(y₀, z₀)` with `s z₀ (r - y₀) (l r - y₀) ≠ 0`
under constant inputs `(r, d)`, then identical outputs `y₁ =ᶠ[𝓝 0] y₂` force `c₁ = c₂`. -/
theorem not_dynamicalCompensation_c (b l s c₁ c₂ r d y₀ z₀ : ℝ)
    (hs : s ≠ 0) (hz₀ : z₀ ≠ 0) (hy₀_r : y₀ ≠ r) (hy₀_lr : y₀ ≠ l * r)
    {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (hsol1 : IsAdaptivePISol ⟨b, c₁, l, s⟩ (fun _ ↦ r) (fun _ ↦ d) y₁ z₁)
    (hsol2 : IsAdaptivePISol ⟨b, c₂, l, s⟩ (fun _ ↦ r) (fun _ ↦ d) y₂ z₂)
    (hinit1 : y₁ 0 = y₀ ∧ z₁ 0 = z₀)
    (hinit2 : y₂ 0 = y₀ ∧ z₂ 0 = z₀)
    (hy_eq : y₁ =ᶠ[𝓝 (0 : ℝ)] y₂) :
    c₁ = c₂ := by
  have hsecond_deriv : ∀ (c : ℝ) (y z : ℝ → ℝ),
      IsAdaptivePISol ⟨b, c, l, s⟩ (fun _ ↦ r) (fun _ ↦ d) y z →
      y 0 = y₀ → z 0 = z₀ →
      deriv (deriv y) 0 =
        (b - s * z₀) * (b * y₀ + d + s * z₀ * (l * r - y₀)) -
          c * s * z₀ * (r - y₀) * (l * r - y₀) := by
    intro c y z hsol hy0 hz0
    have hsol' := (isAdaptivePISol_iff ⟨b, c, l, s⟩ (fun _ ↦ r) (fun _ ↦ d) y z).mp hsol
    have hdy_fn : deriv y = fun t ↦ b * y t + d + s * z t * (l * r - y t) := by
      ext t
      exact (hsol' t).1.deriv
    rw [hdy_fn]
    have hy_d : HasDerivAt y (b * y₀ + d + s * z₀ * (l * r - y₀)) 0 := by
      simpa [hy0, hz0] using (hsol' 0).1
    have hz_d : HasDerivAt z (-c * z₀ * (r - y₀)) 0 := by
      simpa [hy0, hz0] using (hsol' 0).2
    have h1 : HasDerivAt (fun t ↦ b * y t + d) (b * (b * y₀ + d + s * z₀ * (l * r - y₀))) 0 :=
      (hy_d.const_mul b).add_const d
    have hsz : HasDerivAt (fun t ↦ s * z t) (s * (-c * z₀ * (r - y₀))) 0 := hz_d.const_mul s
    have hlry : HasDerivAt (fun t ↦ l * r - y t) (-(b * y₀ + d + s * z₀ * (l * r - y₀))) 0 :=
      hy_d.const_sub (l * r)
    have h2 : HasDerivAt (fun t ↦ s * z t * (l * r - y t))
        ((s * z₀) * (-(b * y₀ + d + s * z₀ * (l * r - y₀))) +
          (l * r - y₀) * (s * (-c * z₀ * (r - y₀)))) 0 := by
      convert hsz.mul hlry using 1
      simp only [hz0, hy0]
      ring
    have hsum : HasDerivAt (fun t ↦ b * y t + d + s * z t * (l * r - y t))
        (b * (b * y₀ + d + s * z₀ * (l * r - y₀)) +
          ((s * z₀) * (-(b * y₀ + d + s * z₀ * (l * r - y₀))) +
            (l * r - y₀) * (s * (-c * z₀ * (r - y₀))))) 0 :=
      h1.add h2
    rw [hsum.deriv]
    ring
  have hd2_eq : deriv (deriv y₁) 0 = deriv (deriv y₂) 0 := by
    have hd1_ev : deriv y₁ =ᶠ[𝓝 (0 : ℝ)] deriv y₂ := hy_eq.deriv
    exact hd1_ev.deriv_eq
  rw [hsecond_deriv c₁ y₁ z₁ hsol1 hinit1.1 hinit1.2,
    hsecond_deriv c₂ y₂ z₂ hsol2 hinit2.1 hinit2.2] at hd2_eq
  have hprod : ((c₂ - c₁) * s * z₀ * (r - y₀)) * (l * r - y₀) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h1 | hlr0
  · rcases mul_eq_zero.mp h1 with h2 | hry0
    · rcases mul_eq_zero.mp h2 with h3 | hz0'
      · rcases mul_eq_zero.mp h3 with hc | hs0
        · exact (sub_eq_zero.mp hc).symm
        · exact False.elim (hs hs0)
      · exact False.elim (hz₀ hz0')
    · exact False.elim (hy₀_r (sub_eq_zero.mp hry0).symm)
  · exact False.elim (hy₀_lr (sub_eq_zero.mp hlr0).symm)

/-- Failure of dynamical compensation for `c` starting from the interior equilibrium `E₂(r₀, d₀)`
under a step change `(r₁, d₁)` with `r₀ ≠ r₁` and `r₀ ≠ l * r₁` (`d₀ + b * r₀ ≠ 0`). -/
theorem not_dynamicalCompensation_c_of_eq2 (b l s c₁ c₂ r₀ d₀ r₁ d₁ : ℝ)
    (hs : s ≠ 0) (hr₀ : r₀ ≠ 0) (hl : l ≠ 1) (hdr : d₀ + b * r₀ ≠ 0)
    (hr1 : r₀ ≠ r₁) (hlr1 : r₀ ≠ l * r₁) {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (hsol1 : IsAdaptivePISol ⟨b, c₁, l, s⟩ (fun _ ↦ r₁) (fun _ ↦ d₁) y₁ z₁)
    (hsol2 : IsAdaptivePISol ⟨b, c₂, l, s⟩ (fun _ ↦ r₁) (fun _ ↦ d₁) y₂ z₂)
    (hinit1 : (y₁ 0, z₁ 0) = equilibrium2 ⟨b, c₁, l, s⟩ r₀ d₀)
    (hinit2 : (y₂ 0, z₂ 0) = equilibrium2 ⟨b, c₂, l, s⟩ r₀ d₀)
    (hy_eq : y₁ =ᶠ[𝓝 (0 : ℝ)] y₂) :
    c₁ = c₂ := by
  rw [equilibrium2_def] at hinit1 hinit2
  have hz_ne : (d₀ + b * r₀) / (s * r₀ * (1 - l)) ≠ 0 :=
    div_ne_zero hdr (mul_ne_zero (mul_ne_zero hs hr₀) (sub_ne_zero.mpr hl.symm))
  exact not_dynamicalCompensation_c b l s c₁ c₂ r₁ d₁ r₀ ((d₀ + b * r₀) / (s * r₀ * (1 - l)))
    hs hz_ne hr1 hlr1 hsol1 hsol2 (Prod.ext_iff.mp hinit1) (Prod.ext_iff.mp hinit2) hy_eq

/-- Universal failure of dynamical compensation for `c` under arbitrary parameter-dependent initial
states `γ(c)`: if steady-state solutions `(y₁ᶜ, z₁ᶜ)` and `(y₂ᶜ, z₂ᶜ)` under `(r₀, d₀)` keep
output `r₀` on `[0, T]`, then step-response solutions under `(r₁, d₁)` (`r₀ ≠ r₁`, `r₀ ≠ l * r₁`)
from those initial states cannot match on `𝓝 0` unless `c₁ = c₂`. -/
theorem not_dynamicalCompensation_c_any_init (b l s c₁ c₂ r₀ d₀ r₁ d₁ T : ℝ)
    (hs : s ≠ 0) (hr₀ : r₀ ≠ 0) (hl : l ≠ 1) (hdr : d₀ + b * r₀ ≠ 0)
    (hr1 : r₀ ≠ r₁) (hlr1 : r₀ ≠ l * r₁) (hT : 0 < T)
    {y₁c z₁c y₂c z₂c y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (hc1 : IsAdaptivePISol ⟨b, c₁, l, s⟩ (fun _ ↦ r₀) (fun _ ↦ d₀) y₁c z₁c)
    (hc2 : IsAdaptivePISol ⟨b, c₂, l, s⟩ (fun _ ↦ r₀) (fun _ ↦ d₀) y₂c z₂c)
    (hyc1 : ∀ t ∈ Icc (0 : ℝ) T, y₁c t = r₀) (hyc2 : ∀ t ∈ Icc (0 : ℝ) T, y₂c t = r₀)
    (hsol1 : IsAdaptivePISol ⟨b, c₁, l, s⟩ (fun _ ↦ r₁) (fun _ ↦ d₁) y₁ z₁)
    (hsol2 : IsAdaptivePISol ⟨b, c₂, l, s⟩ (fun _ ↦ r₁) (fun _ ↦ d₁) y₂ z₂)
    (hmatch1 : (y₁ 0, z₁ 0) = (y₁c 0, z₁c 0)) (hmatch2 : (y₂ 0, z₂ 0) = (y₂c 0, z₂c 0))
    (hy_eq : y₁ =ᶠ[𝓝 (0 : ℝ)] y₂) :
    c₁ = c₂ :=
  not_dynamicalCompensation_c_of_eq2 b l s c₁ c₂ r₀ d₀ r₁ d₁ hs hr₀ hl hdr hr1 hlr1 hsol1 hsol2
    (hmatch1.trans (eq_equilibrium2_of_y_const hs hr₀ hl hT hc1 hyc1))
    (hmatch2.trans (eq_equilibrium2_of_y_const hs hr₀ hl hT hc2 hyc2)) hy_eq

end Papers.arxiv_2303_10996

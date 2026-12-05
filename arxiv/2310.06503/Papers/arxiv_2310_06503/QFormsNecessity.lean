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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Section 2 Necessity of Proposition `\label{Q forms}`

Riccati first-integral reduction, profile ODE verification for the six canonical profiles of
`\label{EquationF}`, exact ODE-to-formula necessity for Cases 1–8 of Proposition `\label{Q forms}`,
and literal-display counterexamples for Items 3 and 5 in Section 2 of Polychrou
(`arXiv:2310.06503v4`, `Functionally_separation.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_06503.funcSep_profile_riccati_const`: Riccati conservation law
  `F' + F^2 = c` on open preconnected sets for `F'' + 2 F F' = 0`.
* `Papers.arxiv_2310_06503.funcSep_profile_const_ode`,
  `Papers.arxiv_2310_06503.funcSep_profile_inv_ode`,
  `Papers.arxiv_2310_06503.funcSep_profile_neg_tan_ode`,
  `Papers.arxiv_2310_06503.funcSep_profile_tanh_ode`,
  `Papers.arxiv_2310_06503.funcSep_profile_cot_ode`,
  `Papers.arxiv_2310_06503.funcSep_profile_coth_ode`: canonical profile ODE checks.
* `Papers.arxiv_2310_06503.qforms_case1_of_ode` ..
  `Papers.arxiv_2310_06503.qforms_case8_of_ode`: exact ODE-to-formula integration for Cases 1–8.
* `Papers.arxiv_2310_06503.qforms_case1_of_fandq`,
  `Papers.arxiv_2310_06503.qforms_case2_of_fandq`,
  `Papers.arxiv_2310_06503.qforms_case3_of_fandq`,
  `Papers.arxiv_2310_06503.qforms_case4_of_fandq`: bridge theorems from the `\label{FandQ}`
  compatibility equation to Cases 1–4.
* `Papers.arxiv_2310_06503.qforms_item3_literal_counterexample`,
  `Papers.arxiv_2310_06503.qforms_item5_literal_counterexample`: literal-display counterexamples
  for Items 3 and 5.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter Set
open scoped Topology

/-! ### 1. Internal Calculus Helpers and Integrating-Factor Span Lemmas -/

private lemma ideriv2_eq (f : ℝ → ℝ) (x : ℝ) : iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma ideriv2_of_nhds {f f₁ : ℝ → ℝ} {f₂ w : ℝ}
    (h₁ : ∀ᶠ t in 𝓝 w, HasDerivAt f (f₁ t) t) (h₂ : HasDerivAt f₁ f₂ w) :
    iteratedDeriv 2 f w = f₂ := by
  rw [ideriv2_eq]; exact (h₂.congr_of_eventuallyEq (h₁.mono fun _ ht ↦ ht.deriv)).deriv

private lemma hasDerivAt_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {u : ℝ} (hu : u ∈ U) :
    HasDerivAt f (deriv f u) u ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le one_le_two
  have hf'1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  refine ⟨(hf1.contDiffAt (hU.mem_nhds hu)).differentiableAt_one.hasDerivAt, ?_⟩
  rw [ideriv2_eq]
  exact (hf'1.contDiffAt (hU.mem_nhds hu)).differentiableAt_one.hasDerivAt

private lemma hasDerivAt_one_div {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun t ↦ 1 / g t) (-g' / g x ^ 2) x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_div hg hx).congr_deriv (by ring)

private lemma hasDerivAt_const_div_sq {g : ℝ → ℝ} {g' k x : ℝ}
    (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun t ↦ k / g t ^ 2) (-2 * k * g' / g x ^ 3) x := by
  refine ((hasDerivAt_const x k).fun_div (hg.fun_pow 2) (pow_ne_zero 2 hx)).congr_deriv ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; field_simp [hx]; ring

private lemma hasDerivAt_cot_of_sin_ne {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  have h := ((Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) hx).congr_of_eventuallyEq
    (Eventually.of_forall Real.cot_eq_cos_div_sin)
  refine h.congr_deriv ?_; have hpyth := Real.sin_sq_add_cos_sq x; field_simp [hx]; linarith

private lemma hasDerivAt_neg_tan_of_cos_ne {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun t ↦ -Real.tan t) (-1 / Real.cos x ^ 2) x := by
  have h := ((Real.hasDerivAt_tan hx).const_mul (-1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ show -Real.tan t = -1 * Real.tan t by ring)
  refine h.congr_deriv ?_; rw [neg_div, one_div]; ring

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private lemma linear_ode2_span_of_integratingFactor {U : Set ℝ}
    {p q μ φ₁ φ₁' φ₁'' φ₂ φ₂' φ₂'' Q : ℝ → ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hμ : ∀ u ∈ U, HasDerivAt μ (p u * μ u) u) (hμ_ne : ∀ u ∈ U, μ u ≠ 0)
    (hφ₁ : ∀ u ∈ U, HasDerivAt φ₁ (φ₁' u) u) (hφ₁' : ∀ u ∈ U, HasDerivAt φ₁' (φ₁'' u) u)
    (hφ₁_ode : ∀ u ∈ U, φ₁'' u + p u * φ₁' u + q u * φ₁ u = 0)
    (hφ₂ : ∀ u ∈ U, HasDerivAt φ₂ (φ₂' u) u) (hφ₂' : ∀ u ∈ U, HasDerivAt φ₂' (φ₂'' u) u)
    (hφ₂_ode : ∀ u ∈ U, φ₂'' u + p u * φ₂' u + q u * φ₂ u = 0)
    (hW_ne : ∀ u ∈ U, φ₁ u * φ₂' u - φ₁' u * φ₂ u ≠ 0)
    (hQ_ode : ∀ u ∈ U, iteratedDeriv 2 Q u + p u * deriv Q u + q u * Q u = 0) :
    ∃ c₁ c₂ : ℝ, ∀ u ∈ U, Q u = c₁ * φ₁ u + c₂ * φ₂ u := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, 0, by simp⟩
  have hW₀ : φ₁ u₀ * φ₂' u₀ - φ₁' u₀ * φ₂ u₀ ≠ 0 := hW_ne u₀ hu₀
  set c₁ := (Q u₀ * φ₂' u₀ - deriv Q u₀ * φ₂ u₀) / (φ₁ u₀ * φ₂' u₀ - φ₁' u₀ * φ₂ u₀)
  set c₂ := (φ₁ u₀ * deriv Q u₀ - φ₁' u₀ * Q u₀) / (φ₁ u₀ * φ₂' u₀ - φ₁' u₀ * φ₂ u₀)
  let R : ℝ → ℝ := fun u ↦ Q u - c₁ * φ₁ u - c₂ * φ₂ u
  let R' : ℝ → ℝ := fun u ↦ deriv Q u - c₁ * φ₁' u - c₂ * φ₂' u
  let R'' : ℝ → ℝ := fun u ↦ iteratedDeriv 2 Q u - c₁ * φ₁'' u - c₂ * φ₂'' u
  have hR₀ : R u₀ = 0 := by
    dsimp [R, c₁, c₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_sub, ← add_div, sub_eq_zero,
      eq_div_iff hW₀]; ring
  have hR'₀ : R' u₀ = 0 := by
    dsimp [R', c₁, c₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_sub, ← add_div, sub_eq_zero,
      eq_div_iff hW₀]; ring
  have hR_hd : ∀ u ∈ U, HasDerivAt R (R' u) u := fun u hu ↦
    ((hasDerivAt_of_contDiffOn hU hQ2 hu).1.fun_sub ((hφ₁ u hu).const_mul c₁)).fun_sub
      ((hφ₂ u hu).const_mul c₂)
  have hR'_hd : ∀ u ∈ U, HasDerivAt R' (R'' u) u := fun u hu ↦
    ((hasDerivAt_of_contDiffOn hU hQ2 hu).2.fun_sub ((hφ₁' u hu).const_mul c₁)).fun_sub
      ((hφ₂' u hu).const_mul c₂)
  have hR_ode : ∀ u ∈ U, R'' u + p u * R' u + q u * R u = 0 := fun u hu ↦ by
    dsimp [R, R', R'']; linear_combination hQ_ode u hu - c₁ * hφ₁_ode u hu - c₂ * hφ₂_ode u hu
  have hwronsk : ∀ {ψ ψ' ψ'' : ℝ → ℝ},
      (∀ u ∈ U, HasDerivAt ψ (ψ' u) u) → (∀ u ∈ U, HasDerivAt ψ' (ψ'' u) u) →
      (∀ u ∈ U, ψ'' u + p u * ψ' u + q u * ψ u = 0) →
      ∀ u ∈ U, R u * ψ' u - R' u * ψ u = 0 := by
    intro ψ ψ' ψ'' hψ hψ' hψ_ode
    let G : ℝ → ℝ := fun u ↦ μ u * (R u * ψ' u - R' u * ψ u)
    have hGd : ∀ u ∈ U, HasDerivAt G 0 u := fun u hu ↦
      ((hμ u hu).fun_mul (((hR_hd u hu).fun_mul (hψ' u hu)).fun_sub
        ((hR'_hd u hu).fun_mul (hψ u hu)))).congr_deriv (by
          linear_combination μ u * (R u * hψ_ode u hu - hR_ode u hu * ψ u))
    obtain ⟨C, hC⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
      (fun u hu ↦ (hGd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hGd u hu).deriv)
    have hG₀ : G u₀ = 0 := by simp [G, hR₀, hR'₀]
    intro u hu
    exact (mul_eq_zero.mp (by rw [hC u hu, ← hC u₀ hu₀, hG₀] : G u = 0)).resolve_left
      (hμ_ne u hu)
  have hw₁ := hwronsk hφ₁ hφ₁' hφ₁_ode; have hw₂ := hwronsk hφ₂ hφ₂' hφ₂_ode
  refine ⟨c₁, c₂, fun u hu ↦ ?_⟩
  have hRu : R u = 0 := (mul_eq_zero.mp (by
    linear_combination φ₁ u * hw₂ u hu - φ₂ u * hw₁ u hu :
      R u * (φ₁ u * φ₂' u - φ₁' u * φ₂ u) = 0)).resolve_right (hW_ne u hu)
  dsimp [R] at hRu; linear_combination hRu

private lemma trig_double_ode2_span {U : Set ℝ} {g g' ψ Q : ℝ → ℝ} {σ : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hσ : σ ^ 2 = 1) (hg : ∀ u ∈ U, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ U, HasDerivAt g' (-g u) u) (hg_ne : ∀ u ∈ U, g u ≠ 0)
    (hpyth : ∀ u ∈ U, g u ^ 2 + g' u ^ 2 = 1)
    (hsin2 : ∀ u, Real.sin (2 * u) = 2 * σ * g u * g' u)
    (hcos2 : ∀ u, σ * Real.cos (2 * u) = g' u ^ 2 - g u ^ 2)
    (hψ : ∀ u ∈ U, HasDerivAt ψ (1 / g u) u)
    (hQ_ode : ∀ u ∈ U,
      iteratedDeriv 2 Q u + (-g' u / g u) * deriv Q u + (1 / g u ^ 2 + 2) * Q u = 0) :
    ∃ c₁ c₂ : ℝ, ∀ u ∈ U, Q u = c₁ * Real.sin (2 * u) +
      c₂ * (2 * σ * g u + Real.sin (2 * u) * ψ u) := by
  have hd_sn2 : ∀ u : ℝ, HasDerivAt (fun t ↦ Real.sin (2 * t)) (2 * Real.cos (2 * u)) u := fun u ↦
    ((Real.hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hd_cs2 : ∀ u : ℝ, HasDerivAt (fun t ↦ 2 * Real.cos (2 * t)) (-4 * Real.sin (2 * u)) u :=
    fun u ↦ (((Real.hasDerivAt_cos (2 * u)).comp u
      ((hasDerivAt_id u).const_mul 2)).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hcos2' : ∀ u, Real.cos (2 * u) = σ * (g' u ^ 2 - g u ^ 2) := fun u ↦ by
    linear_combination congrArg (σ * ·) (hcos2 u) - Real.cos (2 * u) * hσ
  refine linear_ode2_span_of_integratingFactor
    (p := fun u ↦ -g' u / g u) (q := fun u ↦ 1 / g u ^ 2 + 2) (μ := fun u ↦ 1 / g u)
    (φ₁ := fun u ↦ Real.sin (2 * u)) (φ₁' := fun u ↦ 2 * Real.cos (2 * u))
    (φ₁'' := fun u ↦ -4 * Real.sin (2 * u))
    (φ₂ := fun u ↦ 2 * σ * g u + Real.sin (2 * u) * ψ u)
    (φ₂' := fun u ↦ 4 * σ * g' u + 2 * Real.cos (2 * u) * ψ u)
    (φ₂'' := fun u ↦ -4 * σ * g u + 2 * σ * (g' u ^ 2 - g u ^ 2) / g u -
      4 * Real.sin (2 * u) * ψ u) hU hUc hQ2
    (fun u hu ↦ (hasDerivAt_one_div (hg u hu) (hg_ne u hu)).congr_deriv
      (by field_simp [hg_ne u hu]))
    (fun u hu ↦ div_ne_zero one_ne_zero (hg_ne u hu)) (fun u _ ↦ hd_sn2 u) (fun u _ ↦ hd_cs2 u)
    (fun u hu ↦ by
      have hg0 := hg_ne u hu
      have h1 : (1 / g u ^ 2 + 2) * (2 * σ * g u * g' u) =
          (2 * σ * g' u) / g u + 4 * σ * g u * g' u := by field_simp [hg0]; ring
      rw [hsin2 u, hcos2' u, h1]; field_simp [hg0]; linear_combination -2 * σ * g' u * hpyth u hu)
    (fun u hu ↦ (((hg u hu).const_mul (2 * σ)).fun_add ((hd_sn2 u).fun_mul (hψ u hu))).congr_deriv
      (by rw [hsin2 u]; field_simp [hg_ne u hu]; ring))
    (fun u hu ↦ (((hg' u hu).const_mul (4 * σ)).fun_add
      ((hd_cs2 u).fun_mul (hψ u hu))).congr_deriv (by rw [hcos2' u]; field_simp [hg_ne u hu]; ring))
    (fun u hu ↦ by
      have hg0 := hg_ne u hu
      have h1 : (1 / g u ^ 2 + 2) * (2 * σ * g u + 2 * σ * g u * g' u * ψ u) =
          (2 * σ + 2 * σ * g' u * ψ u) / g u + 4 * σ * g u + 4 * σ * g u * g' u * ψ u := by
        field_simp [hg0]; ring
      rw [hsin2 u, hcos2' u, h1]; field_simp [hg0]
      linear_combination (-2 * σ - 2 * σ * g' u * ψ u) * hpyth u hu)
    (fun u hu ↦ by
      have heq : Real.sin (2 * u) * (4 * σ * g' u + 2 * Real.cos (2 * u) * ψ u) -
          2 * Real.cos (2 * u) * (2 * σ * g u + Real.sin (2 * u) * ψ u) = 4 * g u := by
        rw [hsin2 u, hcos2' u]
        linear_combination 4 * g u * (g' u ^ 2 + g u ^ 2) * hσ + 4 * g u * hpyth u hu
      rw [heq]; exact mul_ne_zero (by norm_num) (hg_ne u hu))
    hQ_ode

private lemma hyp_double_ode2_span {U : Set ℝ} {g g' ψ Q : ℝ → ℝ} {ε : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hg : ∀ u ∈ U, HasDerivAt g (g' u) u) (hg' : ∀ u ∈ U, HasDerivAt g' (g u) u)
    (hg_ne : ∀ u ∈ U, g u ≠ 0) (hε_ne : ε ≠ 0)
    (hpyth : ∀ u ∈ U, g u ^ 2 - g' u ^ 2 = ε)
    (hsinh2 : ∀ u, Real.sinh (2 * u) = 2 * g u * g' u)
    (hcosh2 : ∀ u, Real.cosh (2 * u) = g u ^ 2 + g' u ^ 2)
    (hψ : ∀ u ∈ U, HasDerivAt ψ (1 / g u) u)
    (hQ_ode : ∀ u ∈ U,
      iteratedDeriv 2 Q u + (-g' u / g u) * deriv Q u + (-(ε / g u ^ 2 + 2)) * Q u = 0) :
    ∃ c₁ c₂ : ℝ, ∀ u ∈ U, Q u = c₁ * Real.sinh (2 * u) +
      c₂ * (2 * g u + Real.sinh (2 * u) * ψ u) := by
  have hd_sh2 : ∀ u : ℝ, HasDerivAt (fun t ↦ Real.sinh (2 * t)) (2 * Real.cosh (2 * u)) u :=
    fun u ↦
      ((Real.hasDerivAt_sinh (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hd_ch2 : ∀ u : ℝ, HasDerivAt (fun t ↦ 2 * Real.cosh (2 * t)) (4 * Real.sinh (2 * u)) u :=
    fun u ↦ (((Real.hasDerivAt_cosh (2 * u)).comp u
      ((hasDerivAt_id u).const_mul 2)).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  refine linear_ode2_span_of_integratingFactor
    (p := fun u ↦ -g' u / g u) (q := fun u ↦ -(ε / g u ^ 2 + 2)) (μ := fun u ↦ 1 / g u)
    (φ₁ := fun u ↦ Real.sinh (2 * u)) (φ₁' := fun u ↦ 2 * Real.cosh (2 * u))
    (φ₁'' := fun u ↦ 4 * Real.sinh (2 * u))
    (φ₂ := fun u ↦ 2 * g u + Real.sinh (2 * u) * ψ u)
    (φ₂' := fun u ↦ 4 * g' u + 2 * Real.cosh (2 * u) * ψ u)
    (φ₂'' := fun u ↦ 4 * g u + 2 * Real.cosh (2 * u) / g u + 4 * Real.sinh (2 * u) * ψ u)
    hU hUc hQ2
    (fun u hu ↦ (hasDerivAt_one_div (hg u hu) (hg_ne u hu)).congr_deriv
      (by field_simp [hg_ne u hu]))
    (fun u hu ↦ div_ne_zero one_ne_zero (hg_ne u hu)) (fun u _ ↦ hd_sh2 u) (fun u _ ↦ hd_ch2 u)
    (fun u hu ↦ by
      have hg0 := hg_ne u hu
      have h1 : -(ε / g u ^ 2 + 2) * (2 * g u * g' u) =
          -(2 * ε * g' u) / g u - 4 * g u * g' u := by field_simp [hg0]; ring
      rw [hsinh2 u, hcosh2 u, h1]; field_simp [hg0]; linear_combination 2 * g' u * hpyth u hu)
    (fun u hu ↦ (((hg u hu).const_mul 2).fun_add ((hd_sh2 u).fun_mul (hψ u hu))).congr_deriv
      (by rw [hsinh2 u]; field_simp [hg_ne u hu]; ring))
    (fun u hu ↦ (((hg' u hu).const_mul 4).fun_add ((hd_ch2 u).fun_mul (hψ u hu))).congr_deriv
      (by field_simp [hg_ne u hu]; ring))
    (fun u hu ↦ by
      have hg0 := hg_ne u hu
      have h1 : -(ε / g u ^ 2 + 2) * (2 * g u + 2 * g u * g' u * ψ u) =
          -(2 * ε + 2 * ε * g' u * ψ u) / g u - 4 * g u - 4 * g u * g' u * ψ u := by
        field_simp [hg0]; ring
      rw [hsinh2 u, hcosh2 u, h1]; field_simp [hg0]
      linear_combination (2 + 2 * g' u * ψ u) * hpyth u hu)
    (fun u hu ↦ by
      have heq : Real.sinh (2 * u) * (4 * g' u + 2 * Real.cosh (2 * u) * ψ u) -
          2 * Real.cosh (2 * u) * (2 * g u + Real.sinh (2 * u) * ψ u) = -4 * ε * g u := by
        rw [hsinh2 u, hcosh2 u]; linear_combination -4 * g u * hpyth u hu
      rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) (hg_ne u hu))
    hQ_ode

/-! ### 2. Riccati First Integral and Canonical Profile ODEs -/

/-- Riccati first integral of `\label{EquationF}` (`Functionally_separation.tex:309–311`):
any `C^2` solution of `F'' + 2 F F' = 0` on an open preconnected set `U` satisfies `F' + F^2 = c`
for a constant `c : ℝ`. -/
theorem funcSep_profile_riccati_const {U : Set ℝ} {F : ℝ → ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hF2 : ContDiffOn ℝ 2 F U)
    (hode : ∀ u ∈ U, iteratedDeriv 2 F u + 2 * F u * deriv F u = 0) :
    ∃ c : ℝ, ∀ u ∈ U, deriv F u + F u ^ 2 = c := by
  have hd : ∀ u ∈ U, HasDerivAt (fun t ↦ deriv F t + F t ^ 2) 0 u := fun u hu ↦ by
    obtain ⟨hF, hF'⟩ := hasDerivAt_of_contDiffOn hU hF2 hu
    refine (hF'.fun_add (hF.fun_pow 2)).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; linear_combination hode u hu
  exact hU.exists_is_const_of_deriv_eq_zero hUc
    (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ (hd u hu).deriv)

/-- Constant profile `F(w) = c` solves `F'' + 2 F F' = 0`. -/
theorem funcSep_profile_const_ode (c w : ℝ) :
    iteratedDeriv 2 (fun _ : ℝ ↦ c) w + 2 * c * deriv (fun _ : ℝ ↦ c) w = 0 := by
  rw [ideriv2_of_nhds (Eventually.of_forall fun t ↦ hasDerivAt_const t c)
    (hasDerivAt_const w (0 : ℝ)), deriv_const]; ring

/-- Reciprocal profile `F(w) = 1 / w` solves `F'' + 2 F F' = 0` on `{0}ᶜ`. -/
theorem funcSep_profile_inv_ode {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ 1 / t) w + 2 * (1 / w) * deriv (fun t : ℝ ↦ 1 / t) w = 0 := by
  have hid : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id
  have hd : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := fun t ht ↦
    hasDerivAt_one_div (hid t) ht
  have h₁ : ∀ᶠ t in 𝓝 w, HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
    filter_upwards [isOpen_ne.mem_nhds hw] with t ht using hd t ht
  rw [ideriv2_of_nhds h₁ (hasDerivAt_const_div_sq (hid w) hw (k := -1)),
    (hd w hw).deriv]; field_simp [hw]; ring

/-- Negative-tangent profile `F(w) = -tan w` solves `F'' + 2 F F' = 0` where `cos w ≠ 0`. -/
theorem funcSep_profile_neg_tan_ode {w : ℝ} (hw : Real.cos w ≠ 0) :
    iteratedDeriv 2 (fun t ↦ -Real.tan t) w +
      2 * (-Real.tan w) * deriv (fun t ↦ -Real.tan t) w = 0 := by
  have hopen : IsOpen {t : ℝ | Real.cos t ≠ 0} := Real.continuous_cos.isOpen_preimage _ isOpen_ne
  have h₁ : ∀ᶠ t in 𝓝 w, HasDerivAt (fun s ↦ -Real.tan s) (-1 / Real.cos t ^ 2) t := by
    filter_upwards [hopen.mem_nhds hw] with t ht using hasDerivAt_neg_tan_of_cos_ne ht
  rw [ideriv2_of_nhds h₁ (hasDerivAt_const_div_sq (Real.hasDerivAt_cos w) hw (k := -1)),
    (hasDerivAt_neg_tan_of_cos_ne hw).deriv, Real.tan_eq_sin_div_cos]; field_simp [hw]; ring

/-- Hyperbolic-tangent profile `F(w) = tanh w` solves `F'' + 2 F F' = 0` everywhere on `ℝ`. -/
theorem funcSep_profile_tanh_ode (w : ℝ) :
    iteratedDeriv 2 Real.tanh w + 2 * Real.tanh w * deriv Real.tanh w = 0 := by
  have hch : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
  rw [ideriv2_of_nhds (Eventually.of_forall Real.hasDerivAt_tanh)
    (hasDerivAt_const_div_sq (Real.hasDerivAt_cosh w) hch (k := 1)), Real.deriv_tanh,
    Real.tanh_eq_sinh_div_cosh]; field_simp [hch]; ring

/-- Cotangent profile `F(w) = cot w` solves `F'' + 2 F F' = 0` where `sin w ≠ 0`. -/
theorem funcSep_profile_cot_ode {w : ℝ} (hw : Real.sin w ≠ 0) :
    iteratedDeriv 2 Real.cot w + 2 * Real.cot w * deriv Real.cot w = 0 := by
  have hopen : IsOpen {t : ℝ | Real.sin t ≠ 0} := Real.continuous_sin.isOpen_preimage _ isOpen_ne
  have h₁ : ∀ᶠ t in 𝓝 w, HasDerivAt Real.cot (-1 / Real.sin t ^ 2) t := by
    filter_upwards [hopen.mem_nhds hw] with t ht using hasDerivAt_cot_of_sin_ne ht
  rw [ideriv2_of_nhds h₁ (hasDerivAt_const_div_sq (Real.hasDerivAt_sin w) hw (k := -1)),
    (hasDerivAt_cot_of_sin_ne hw).deriv, Real.cot_eq_cos_div_sin]; field_simp [hw]; ring

/-- Hyperbolic-cotangent profile `F(w) = coth w` solves `F'' + 2 F F' = 0` on `{0}ᶜ`. -/
theorem funcSep_profile_coth_ode {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 2 Real.coth w + 2 * Real.coth w * deriv Real.coth w = 0 := by
  have h₁ : ∀ᶠ t in 𝓝 w, HasDerivAt Real.coth (-1 / Real.sinh t ^ 2) t := by
    filter_upwards [isOpen_ne.mem_nhds hw] with t ht using Real.hasDerivAt_coth ht
  have hsh : Real.sinh w ≠ 0 := Real.sinh_ne_zero.mpr hw
  rw [ideriv2_of_nhds h₁ (hasDerivAt_const_div_sq (Real.hasDerivAt_sinh w) hsh (k := -1)),
    Real.deriv_coth hw, Real.coth_def]; field_simp [hsh]; ring

/-! ### 3. Necessity of Cases 1–8 of Proposition `\label{Q forms}` -/

/-- **Case 1 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:122, 323–326`):
for `F = 0`, `Q'' = 0` on an open preconnected set `U` yields `Q(w) = c₁ w + c₂`. -/
theorem qforms_case1_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hQ2 : ContDiffOn ℝ 2 Q U) (hode : ∀ w ∈ U, iteratedDeriv 2 Q w = 0) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * w + c₂ := by
  have hQ'1 : ContDiffOn ℝ 1 (deriv Q) U := hQ2.deriv_of_isOpen hU (by norm_num)
  obtain ⟨c₁, hc₁⟩ := hU.exists_is_const_of_deriv_eq_zero hUc hQ'1.differentiableOn_one
    (fun w hw ↦ by rw [← ideriv2_eq]; exact hode w hw)
  have hd : ∀ w ∈ U, HasDerivAt (fun t ↦ Q t - c₁ * t) 0 w := fun w hw ↦ by
    have h := (hasDerivAt_of_contDiffOn hU hQ2 hw).1.fun_sub ((hasDerivAt_id w).const_mul c₁)
    refine h.congr_deriv ?_; rw [hc₁ w hw]; ring
  obtain ⟨c₂, hc₂⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hd w hw).deriv)
  exact ⟨c₁, c₂, fun w hw ↦ by linear_combination hc₂ w hw⟩

/-- **Case 3 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:124, 332–335`,
repaired from line 124's `2 w u` typo to `2 c w`): for `F = c ≠ 0`, `Q'' - c Q' - 2 c^2 Q = 0` on
an open preconnected set `U` yields `Q(w) = c₁ e^{2cw} + c₂ e^{-cw}`. -/
theorem qforms_case3_of_ode {U : Set ℝ} {c : ℝ} {Q : ℝ → ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hc : c ≠ 0) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, iteratedDeriv 2 Q w - c * deriv Q w - 2 * c ^ 2 * Q w = 0) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.exp (2 * c * w) + c₂ * Real.exp (-c * w) :=
  linear_ode2_span_of_integratingFactor
    (p := fun _ ↦ -c) (q := fun _ ↦ -2 * c ^ 2) (μ := fun w ↦ Real.exp (-c * w))
    (φ₁ := fun w ↦ Real.exp (2 * c * w)) (φ₁' := fun w ↦ 2 * c * Real.exp (2 * c * w))
    (φ₁'' := fun w ↦ 4 * c ^ 2 * Real.exp (2 * c * w))
    (φ₂ := fun w ↦ Real.exp (-c * w)) (φ₂' := fun w ↦ -c * Real.exp (-c * w))
    (φ₂'' := fun w ↦ c ^ 2 * Real.exp (-c * w)) hU hUc hQ2
    (fun u _ ↦ (hasDerivAt_exp_const_mul (-c) u).congr_deriv (by ring))
    (fun _ _ ↦ (Real.exp_pos _).ne') (fun u _ ↦ hasDerivAt_exp_const_mul (2 * c) u)
    (fun u _ ↦ ((hasDerivAt_exp_const_mul (2 * c) u).const_mul (2 * c)).congr_deriv (by ring))
    (fun _ _ ↦ by ring) (fun u _ ↦ hasDerivAt_exp_const_mul (-c) u)
    (fun u _ ↦ ((hasDerivAt_exp_const_mul (-c) u).const_mul (-c)).congr_deriv (by ring))
    (fun _ _ ↦ by ring)
    (fun u _ ↦ by
      have heq : Real.exp (2 * c * u) * (-c * Real.exp (-c * u)) -
          2 * c * Real.exp (2 * c * u) * Real.exp (-c * u) =
          (-3 * c) * (Real.exp (2 * c * u) * Real.exp (-c * u)) := by ring
      rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hc)
        (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'))
    (fun w hw ↦ by linear_combination hode w hw)

/-- **Case 2 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:123, 327–330`):
for `F = 1`, `Q'' - Q' - 2 Q = 0` on an open preconnected set `U` yields
`Q(w) = c₁ e^{2w} + c₂ e^{-w}`. -/
theorem qforms_case2_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, iteratedDeriv 2 Q w - deriv Q w - 2 * Q w = 0) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.exp (2 * w) + c₂ * Real.exp (-w) := by
  have hode' : ∀ w ∈ U, iteratedDeriv 2 Q w - 1 * deriv Q w - 2 * 1 ^ 2 * Q w = 0 := fun w hw ↦ by
    rw [one_mul, one_pow, mul_one]; exact hode w hw
  obtain ⟨c₁, c₂, hc⟩ := qforms_case3_of_ode hU hUc one_ne_zero hQ2 hode'
  exact ⟨c₁, c₂, fun w hw ↦ by have h := hc w hw; rw [mul_one, neg_one_mul] at h; exact h⟩

/-- **Case 4 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:125, 340–343`):
for `F(w) = 1 / w`, `w^2 Q'' - w Q' + Q = 0` on an open preconnected set `U ⊆ (0, ∞)` yields
`Q(w) = c₁ w + c₂ w log w`. -/
theorem qforms_case4_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUsub : U ⊆ Ioi 0) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, w ^ 2 * iteratedDeriv 2 Q w - w * deriv Q w + Q w = 0) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * w + c₂ * w * Real.log w := by
  obtain ⟨c₁, c₂, hc⟩ := linear_ode2_span_of_integratingFactor
    (p := fun w ↦ -1 / w) (q := fun w ↦ 1 / w ^ 2) (μ := fun w ↦ 1 / w)
    (φ₁ := fun w ↦ w) (φ₁' := fun _ ↦ 1) (φ₁'' := fun _ ↦ 0)
    (φ₂ := fun w ↦ w * Real.log w) (φ₂' := fun w ↦ Real.log w + 1) (φ₂'' := fun w ↦ 1 / w)
    hU hUc hQ2
    (fun u hu ↦ (hasDerivAt_one_div (hasDerivAt_id' u) (hUsub hu).ne').congr_deriv (by ring))
    (fun u hu ↦ div_ne_zero one_ne_zero (hUsub hu).ne')
    (fun u _ ↦ hasDerivAt_id' u) (fun u _ ↦ hasDerivAt_const u (1 : ℝ))
    (fun u hu ↦ by have hu0 := (hUsub hu).ne'; field_simp [hu0]; ring)
    (fun u hu ↦ ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log (hUsub hu).ne')).congr_deriv
      (by have hu0 := (hUsub hu).ne'; field_simp [hu0]))
    (fun u hu ↦ by simpa [one_div] using (Real.hasDerivAt_log (hUsub hu).ne').add_const 1)
    (fun u hu ↦ by have hu0 := (hUsub hu).ne'; field_simp [hu0]; ring)
    (fun u hu ↦ by
      have heq : u * (Real.log u + 1) - 1 * (u * Real.log u) = u := by ring
      rw [heq]; exact (hUsub hu).ne')
    (fun w hw ↦ by
      have hw0 := (hUsub hw).ne'; have h0 := hode w hw; field_simp [hw0]; linear_combination h0)
  exact ⟨c₁, c₂, fun w hw ↦ by rw [hc w hw, mul_assoc]⟩

/-- **Case 1 `\label{FandQ}` bridge** (`Functionally_separation.tex:122, 306–308, 323–326`):
for `F = 0`, the compatibility equation `\eqref{FandQ}` on an open preconnected set `U` yields
`Q(w) = c₁ w + c₂`. -/
theorem qforms_case1_of_fandq {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv (fun _ : ℝ ↦ (0 : ℝ)) w + 2 * Q w * (0 : ℝ) ^ 2 +
      deriv Q w * 0 = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * w + c₂ := by
  refine qforms_case1_of_ode hU hUc hQ2 fun w hw ↦ ?_
  have h := hode w hw
  rw [deriv_const] at h
  linear_combination -h

/-- **Case 2 `\label{FandQ}` bridge** (`Functionally_separation.tex:123, 306–308, 327–330`):
for `F = 1`, the compatibility equation `\eqref{FandQ}` on an open preconnected set `U` yields
`Q(w) = c₁ e^{2w} + c₂ e^{-w}`. -/
theorem qforms_case2_of_fandq {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv (fun _ : ℝ ↦ (1 : ℝ)) w + 2 * Q w * (1 : ℝ) ^ 2 +
      deriv Q w * 1 = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.exp (2 * w) + c₂ * Real.exp (-w) := by
  refine qforms_case2_of_ode hU hUc hQ2 fun w hw ↦ ?_
  have h := hode w hw
  rw [deriv_const] at h
  linear_combination -h

/-- **Case 3 `\label{FandQ}` bridge** (`Functionally_separation.tex:124, 306–308, 332–335`):
for `F = c ≠ 0`, the compatibility equation `\eqref{FandQ}` on an open preconnected set `U` yields
`Q(w) = c₁ e^{2cw} + c₂ e^{-cw}`. -/
theorem qforms_case3_of_fandq {U : Set ℝ} {c : ℝ} {Q : ℝ → ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hc : c ≠ 0) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv (fun _ : ℝ ↦ c) w + 2 * Q w * c ^ 2 +
      deriv Q w * c = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.exp (2 * c * w) + c₂ * Real.exp (-c * w) := by
  refine qforms_case3_of_ode hU hUc hc hQ2 fun w hw ↦ ?_
  have h := hode w hw
  rw [deriv_const] at h
  linear_combination -h

/-- **Case 4 `\label{FandQ}` bridge** (`Functionally_separation.tex:125, 306–308, 340–343`):
for `F(w) = 1 / w`, the compatibility equation `\eqref{FandQ}` on an open preconnected set
`U ⊆ (0, ∞)` yields `Q(w) = c₁ w + c₂ w log w`. -/
theorem qforms_case4_of_fandq {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUsub : U ⊆ Ioi 0) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv (fun t : ℝ ↦ 1 / t) w + 2 * Q w * (1 / w) ^ 2 +
      deriv Q w * (1 / w) = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * w + c₂ * w * Real.log w := by
  refine qforms_case4_of_ode hU hUc hUsub hQ2 fun w hw ↦ ?_
  have hw0 : w ≠ 0 := (hUsub hw).ne'
  have h := hode w hw
  rw [(hasDerivAt_one_div (hasDerivAt_id' w) hw0).deriv] at h
  have h1 : w ^ 2 * (-1 / w ^ 2) = -1 := by field_simp [hw0]
  have h2 : w ^ 2 * (1 / w) ^ 2 = 1 := by field_simp [hw0]
  have h3 : w ^ 2 * (1 / w) = w := by field_simp [hw0]
  linear_combination -w ^ 2 * h + 3 * Q w * h1 + 2 * Q w * h2 + deriv Q w * h3

/-- **Case 5 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:126–129, 344–361`,
repaired with `sinh(2w)`): for `F = tanh`, `3 Q tanh' + 2 Q tanh^2 + Q' tanh = Q''` on an open
preconnected set `U` yields `Q(w) = c₁ sinh(2w) + c₂ (2 cosh w + sinh(2w) arctan(sinh w))`. -/
theorem qforms_case5_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv Real.tanh w + 2 * Q w * Real.tanh w ^ 2 +
      deriv Q w * Real.tanh w = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.sinh (2 * w) +
      c₂ * (2 * Real.cosh w + Real.sinh (2 * w) * Real.arctan (Real.sinh w)) :=
  hyp_double_ode2_span (g := Real.cosh) (g' := Real.sinh)
    (ψ := fun t ↦ Real.arctan (Real.sinh t)) (ε := 1) hU hUc hQ2
    (fun u _ ↦ Real.hasDerivAt_cosh u) (fun u _ ↦ Real.hasDerivAt_sinh u)
    (fun u _ ↦ (Real.cosh_pos u).ne') one_ne_zero (fun u _ ↦ Real.cosh_sq_sub_sinh_sq u)
    (fun u ↦ by rw [Real.sinh_two_mul]; ring) Real.cosh_two_mul
    (fun u _ ↦ ((Real.hasDerivAt_arctan (Real.sinh u)).comp u
      (Real.hasDerivAt_sinh u)).congr_deriv (by
        have h : 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 := by
          linear_combination -Real.cosh_sq_sub_sinh_sq u
        rw [h]; field_simp [(Real.cosh_pos u).ne']))
    (fun w hw ↦ by
      have hch := (Real.cosh_pos w).ne'; have h0 := hode w hw; rw [Real.deriv_tanh] at h0
      have hq : 3 * (1 / Real.cosh w ^ 2) + 2 * Real.tanh w ^ 2 = 1 / Real.cosh w ^ 2 + 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
        linear_combination -2 * Real.cosh_sq_sub_sinh_sq w
      rw [neg_div, ← Real.tanh_eq_sinh_div_cosh]; linear_combination -h0 + Q w * hq)

/-- **Case 6 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:130–133, 363–384`):
for `F(w) = -tan w`, `3 Q (-tan)' + 2 Q (-tan)^2 + Q' (-tan) = Q''` on an open preconnected set
`U ⊆ (-π/2, π/2)` yields `Q(w) = c₁ sin(2w) + (c₂ / 4) (sin(2w) artanh(sin w) - 2 cos w)`. -/
theorem qforms_case6_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUsub : U ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv (fun t ↦ -Real.tan t) w + 2 * Q w * (-Real.tan w) ^ 2 +
      deriv Q w * (-Real.tan w) = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.sin (2 * w) +
      (c₂ / 4) * (Real.sin (2 * w) * Real.artanh (Real.sin w) - 2 * Real.cos w) := by
  have hcos : ∀ u ∈ U, 0 < Real.cos u := fun u hu ↦ Real.cos_pos_of_mem_Ioo (hUsub hu)
  obtain ⟨c₁, c₂, hc⟩ := trig_double_ode2_span (g := Real.cos) (g' := fun t ↦ -Real.sin t)
    (ψ := fun t ↦ Real.artanh (Real.sin t)) (σ := -1) hU hUc hQ2 (by norm_num)
    (fun u _ ↦ Real.hasDerivAt_cos u)
    (fun u _ ↦ ((Real.hasDerivAt_sin u).const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ show -Real.sin t = -1 * Real.sin t by ring)
      |>.congr_deriv (by ring))
    (fun u hu ↦ (hcos u hu).ne') (fun u _ ↦ by linear_combination Real.sin_sq_add_cos_sq u)
    (fun u ↦ by rw [Real.sin_two_mul]; ring)
    (fun u ↦ by rw [Real.cos_two_mul]; linear_combination -Real.sin_sq_add_cos_sq u)
    (fun u hu ↦ by
      have hc0 := hcos u hu; have hsq := Real.sin_sq_add_cos_sq u
      have hmem : Real.sin u ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by nlinarith [sq_pos_of_pos hc0, hsq], by nlinarith [sq_pos_of_pos hc0, hsq]⟩
      refine ((Real.hasDerivAt_artanh hmem).comp u (Real.hasDerivAt_sin u)).congr_deriv ?_
      have h : 1 - Real.sin u ^ 2 = Real.cos u ^ 2 := by linear_combination -hsq
      rw [h]; field_simp [hc0.ne'])
    (fun w hw ↦ by
      have hc0 := (hcos w hw).ne'; have h0 := hode w hw
      rw [(hasDerivAt_neg_tan_of_cos_ne hc0).deriv] at h0
      have hq : 3 * (-1 / Real.cos w ^ 2) + 2 * (-Real.tan w) ^ 2 = -(1 / Real.cos w ^ 2 + 2) := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hc0]
        linear_combination 2 * Real.sin_sq_add_cos_sq w
      have htan : -(-Real.sin w) / Real.cos w = Real.tan w := by
        rw [neg_neg, Real.tan_eq_sin_div_cos]
      rw [htan]; linear_combination -h0 + Q w * hq)
  exact ⟨c₁, 4 * c₂, fun w hw ↦ by
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), hc w hw]; ring⟩

/-- **Case 7 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:134–137, 385–408`):
for `F = cot`, `3 Q cot' + 2 Q cot^2 + Q' cot = Q''` on an open preconnected set `U ⊆ (0, π)`
yields `Q(w) = c₁ sin(2w) + c₂ (2 sin w + sin(2w) log(tan(w/2)))`. -/
theorem qforms_case7_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUsub : U ⊆ Ioo 0 Real.pi) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv Real.cot w + 2 * Q w * Real.cot w ^ 2 +
      deriv Q w * Real.cot w = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.sin (2 * w) +
      c₂ * (2 * Real.sin w + Real.sin (2 * w) * Real.log (Real.tan (w / 2))) := by
  have hsin : ∀ u ∈ U, 0 < Real.sin u := fun u hu ↦ Real.sin_pos_of_mem_Ioo (hUsub hu)
  obtain ⟨c₁, c₂, hc⟩ := trig_double_ode2_span (g := Real.sin) (g' := Real.cos)
    (ψ := fun t ↦ Real.log (Real.tan (t / 2))) (σ := 1) hU hUc hQ2 (by norm_num)
    (fun u _ ↦ Real.hasDerivAt_sin u) (fun u _ ↦ Real.hasDerivAt_cos u)
    (fun u hu ↦ (hsin u hu).ne') (fun u _ ↦ Real.sin_sq_add_cos_sq u)
    (fun u ↦ by rw [Real.sin_two_mul]; ring)
    (fun u ↦ by rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq u)
    (fun u hu ↦ by
      have hu2 : u / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
        ⟨half_pos (hUsub hu).1, by linarith [(hUsub hu).2]⟩
      have hc2 : Real.cos (u / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu2.1, Real.pi_pos], hu2.2⟩).ne'
      have hs2 : Real.sin (u / 2) ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨hu2.1, by linarith [hu2.2, Real.pi_pos]⟩).ne'
      have ht2 : Real.tan (u / 2) ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hu2.1 hu2.2).ne'
      have hsin_dbl : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
        have h2 : (2 : ℝ) * (u / 2) = u := by ring
        have hs := Real.sin_two_mul (u / 2); rwa [h2] at hs
      refine ((Real.hasDerivAt_log ht2).comp u ((Real.hasDerivAt_tan hc2).comp u
        ((hasDerivAt_id u).div_const (2 : ℝ)))).congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, hsin_dbl]; field_simp [hs2, hc2])
    (fun w hw ↦ by
      have hs := (hsin w hw).ne'; have h0 := hode w hw
      rw [(hasDerivAt_cot_of_sin_ne hs).deriv] at h0
      have hq : 3 * (-1 / Real.sin w ^ 2) + 2 * Real.cot w ^ 2 =
          -(1 / Real.sin w ^ 2 + 2) := by
        rw [Real.cot_eq_cos_div_sin]; field_simp [hs]
        linear_combination 2 * Real.sin_sq_add_cos_sq w
      rw [neg_div, ← Real.cot_eq_cos_div_sin]; linear_combination -h0 + Q w * hq)
  exact ⟨c₁, c₂, fun w hw ↦ by rw [hc w hw, mul_one]⟩

/-- **Case 8 of Proposition `\label{Q forms}`** (`Functionally_separation.tex:138–141, 409–426`):
for `F = coth`, `3 Q coth' + 2 Q coth^2 + Q' coth = Q''` on an open preconnected set `U ⊆ (0, ∞)`
yields `Q(w) = c₁ sinh(2w) + c₂ (2 sinh w + sinh(2w) log(tanh(w/2)))`. -/
theorem qforms_case8_of_ode {U : Set ℝ} {Q : ℝ → ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUsub : U ⊆ Ioi 0) (hQ2 : ContDiffOn ℝ 2 Q U)
    (hode : ∀ w ∈ U, 3 * Q w * deriv Real.coth w + 2 * Q w * Real.coth w ^ 2 +
      deriv Q w * Real.coth w = iteratedDeriv 2 Q w) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ U, Q w = c₁ * Real.sinh (2 * w) +
      c₂ * (2 * Real.sinh w + Real.sinh (2 * w) * Real.log (Real.tanh (w / 2))) := by
  have hsh : ∀ u ∈ U, 0 < Real.sinh u := fun u hu ↦ Real.sinh_pos_iff.mpr (hUsub hu)
  exact hyp_double_ode2_span (g := Real.sinh) (g' := Real.cosh)
    (ψ := fun t ↦ Real.log (Real.tanh (t / 2))) (ε := -1) hU hUc hQ2
    (fun u _ ↦ Real.hasDerivAt_sinh u) (fun u _ ↦ Real.hasDerivAt_cosh u)
    (fun u hu ↦ (hsh u hu).ne') (by norm_num)
    (fun u _ ↦ by linear_combination -Real.cosh_sq_sub_sinh_sq u)
    Real.sinh_two_mul (fun u ↦ by rw [Real.cosh_two_mul, add_comm])
    (fun u hu ↦ by
      have hs2 : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos (hUsub hu))).ne'
      have hc2 : Real.cosh (u / 2) ≠ 0 := (Real.cosh_pos (u / 2)).ne'
      have ht2 : Real.tanh (u / 2) ≠ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hs2 hc2
      have hsh_dbl : Real.sinh u = 2 * Real.sinh (u / 2) * Real.cosh (u / 2) := by
        have h2 : (2 : ℝ) * (u / 2) = u := by ring
        have hs := Real.sinh_two_mul (u / 2); rwa [h2] at hs
      refine ((Real.hasDerivAt_log ht2).comp u ((Real.hasDerivAt_tanh (u / 2)).comp u
        ((hasDerivAt_id u).div_const (2 : ℝ)))).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh, hsh_dbl]; field_simp [hs2, hc2])
    (fun w hw ↦ by
      have hs := (hsh w hw).ne'; have h0 := hode w hw; rw [Real.deriv_coth (hUsub hw).ne'] at h0
      have hq : 3 * (-1 / Real.sinh w ^ 2) + 2 * Real.coth w ^ 2 =
          -(1 / Real.sinh w ^ 2 - 2) := by
        rw [Real.coth_def]; field_simp [hs]; linear_combination 2 * Real.cosh_sq_sub_sinh_sq w
      rw [neg_div, ← Real.coth_def]; linear_combination -h0 + Q w * hq)

/-! ### 4. Literal-Display Counterexamples for Items 3 and 5 -/

/-- Literal-display counterexample for Item 3 of Proposition `\label{Q forms}`
(`Functionally_separation.tex:124`): `Q_lit(w) = e^{2w} + e^{-2w}` fails `Q'' - 2 Q' - 8 Q = 0`
at `0`. -/
theorem qforms_item3_literal_counterexample :
    let Q_lit : ℝ → ℝ := fun w ↦ Real.exp (2 * w * 1) + Real.exp (-2 * w)
    iteratedDeriv 2 Q_lit 0 - 2 * deriv Q_lit 0 - 2 * 2 ^ 2 * Q_lit 0 ≠ 0 := by
  intro Q_lit
  have hd1 : ∀ w : ℝ, HasDerivAt Q_lit (2 * Real.exp (2 * w) - 2 * Real.exp (-2 * w)) w := by
    intro w
    have h1 := (hasDerivAt_exp_const_mul 2 w).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ show Real.exp (2 * t * 1) = Real.exp (2 * t) by rw [mul_one])
    exact (h1.fun_add (hasDerivAt_exp_const_mul (-2) w)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (2 * t) - 2 * Real.exp (-2 * t))
      (4 * Real.exp 0 + 4 * Real.exp 0) 0 :=
    (((hasDerivAt_exp_const_mul 2 0).const_mul 2).fun_sub
      ((hasDerivAt_exp_const_mul (-2) 0).const_mul 2)).congr_deriv (by simp; ring)
  rw [ideriv2_of_nhds (Eventually.of_forall hd1) hd2, (hd1 0).deriv]; simp [Q_lit]; norm_num

/-- Literal-display counterexample for Item 5 of Proposition `\label{Q forms}`
(`Functionally_separation.tex:128, 359`): `Q_lit(w) = 2 cosh w + arctan(sinh w)` fails the Case 5
ODE for `F = tanh` at `0`, and satisfies the compatibility ODE for no `C^2` Riccati profile `F` on
any open neighborhood `U` of `0`. -/
theorem qforms_item5_literal_counterexample :
    let Q_lit : ℝ → ℝ := fun w ↦ 2 * Real.cosh w + Real.arctan (Real.sinh w)
    3 * Q_lit 0 * deriv Real.tanh 0 + 2 * Q_lit 0 * Real.tanh 0 ^ 2 +
        deriv Q_lit 0 * Real.tanh 0 ≠ iteratedDeriv 2 Q_lit 0 ∧
      ∀ {U : Set ℝ}, IsOpen U → (0 : ℝ) ∈ U →
        ¬ ∃ F : ℝ → ℝ, ContDiffOn ℝ 2 F U ∧
          (∀ u ∈ U, iteratedDeriv 2 F u + 2 * F u * deriv F u = 0) ∧
          (∀ u ∈ U, 3 * Q_lit u * deriv F u + 2 * Q_lit u * F u ^ 2 +
            deriv Q_lit u * F u = iteratedDeriv 2 Q_lit u) := by
  intro Q_lit
  let Q₁ : ℝ → ℝ := fun w ↦ 2 * Real.sinh w + 1 / Real.cosh w
  let Q₂ : ℝ → ℝ := fun w ↦ 2 * Real.cosh w - Real.sinh w / Real.cosh w ^ 2
  let Q₃ : ℝ → ℝ := fun w ↦ 2 * Real.sinh w - 2 / Real.cosh w ^ 3 + 1 / Real.cosh w
  let Q₄ : ℝ → ℝ := fun w ↦
    2 * Real.cosh w + 6 * Real.sinh w / Real.cosh w ^ 4 - Real.sinh w / Real.cosh w ^ 2
  have hQ₁ : ∀ w : ℝ, HasDerivAt Q_lit (Q₁ w) w := fun w ↦ by
    have hch : 1 + Real.sinh w ^ 2 = Real.cosh w ^ 2 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq w
    have hat : HasDerivAt (fun t ↦ Real.arctan (Real.sinh t)) (1 / Real.cosh w) w :=
      ((Real.hasDerivAt_arctan (Real.sinh w)).comp w (Real.hasDerivAt_sinh w)).congr_deriv (by
        rw [hch]; field_simp [(Real.cosh_pos w).ne'])
    exact ((Real.hasDerivAt_cosh w).const_mul 2).fun_add hat
  have hQ₂ : ∀ w : ℝ, HasDerivAt Q₁ (Q₂ w) w := fun w ↦
    (((Real.hasDerivAt_sinh w).const_mul 2).fun_add
      (hasDerivAt_one_div (Real.hasDerivAt_cosh w) (Real.cosh_pos w).ne')).congr_deriv
      (by dsimp [Q₂]; ring)
  have hQ₃ : ∀ w : ℝ, HasDerivAt Q₂ (Q₃ w) w := fun w ↦ by
    have hch := (Real.cosh_pos w).ne'
    have hdiv := (Real.hasDerivAt_sinh w).fun_div ((Real.hasDerivAt_cosh w).fun_pow 2)
      (pow_ne_zero 2 hch)
    refine (((Real.hasDerivAt_cosh w).const_mul 2).fun_sub hdiv).congr_deriv ?_
    dsimp [Q₃]; rw [pow_one]; field_simp [hch]
    linear_combination -2 * Real.cosh_sq_sub_sinh_sq w
  have hQ₄ : HasDerivAt Q₃ (Q₄ 0) 0 := by
    have hch : Real.cosh 0 ≠ 0 := by norm_num
    have h3 := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div
      ((Real.hasDerivAt_cosh 0).fun_pow 3) (pow_ne_zero 3 hch)
    refine ((((Real.hasDerivAt_sinh 0).const_mul 2).fun_sub h3).fun_add
      (hasDerivAt_one_div (Real.hasDerivAt_cosh 0) hch)).congr_deriv ?_
    dsimp [Q₄]; simp
  have hQ_eq : ∀ w : ℝ, deriv Q_lit w = Q₁ w := fun w ↦ (hQ₁ w).deriv
  have hQ''_eq : ∀ w : ℝ, iteratedDeriv 2 Q_lit w = Q₂ w := fun w ↦
    ideriv2_of_nhds (Eventually.of_forall hQ₁) (hQ₂ w)
  refine ⟨?_, ?_⟩
  · rw [hQ_eq, hQ''_eq, Real.deriv_tanh, Real.tanh_zero]; simp [Q_lit, Q₂]
  · rintro U hU h0 ⟨F, hF2, hFode, hQode⟩
    let R : ℝ → ℝ := fun u ↦ deriv F u + F u ^ 2
    have hR_hd : ∀ u ∈ U, HasDerivAt R 0 u := fun u hu ↦ by
      obtain ⟨hF, hF'⟩ := hasDerivAt_of_contDiffOn hU hF2 hu
      refine (hF'.fun_add (hF.fun_pow 2)).congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; linear_combination hFode u hu
    let G : ℝ → ℝ := fun u ↦ 3 * Q_lit u * R u - Q_lit u * F u ^ 2 + Q₁ u * F u - Q₂ u
    have hG_zero : ∀ u ∈ U, G u = 0 := fun u hu ↦ by
      have h0 := hQode u hu; rw [hQ_eq u, hQ''_eq u] at h0
      dsimp only [G, R]; rw [← h0]; ring
    have hG_hd : ∀ u ∈ U, HasDerivAt G 0 u := fun u hu ↦
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (hU.mem_nhds hu) hG_zero)
    let H : ℝ → ℝ := fun u ↦ 4 * Q₁ u * R u - 2 * Q_lit u * R u * F u -
      2 * Q₁ u * F u ^ 2 + 2 * Q_lit u * F u ^ 3 + Q₂ u * F u - Q₃ u
    have hG_deriv : ∀ u ∈ U, H u = 0 := fun u hu ↦ by
      obtain ⟨hF, _⟩ := hasDerivAt_of_contDiffOn hU hF2 hu
      have hd_G := (((((hQ₁ u).const_mul 3).fun_mul (hR_hd u hu)).fun_sub
        ((hQ₁ u).fun_mul (hF.fun_pow 2))).fun_add ((hQ₂ u).fun_mul hF)).fun_sub (hQ₃ u)
      have heq0 : deriv G u = 0 := (hG_hd u hu).deriv; rw [hd_G.deriv] at heq0
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at heq0
      have hF_sub : deriv F u = R u - F u ^ 2 := by dsimp [R]; ring
      dsimp [H]; linear_combination heq0 + (Q₁ u - 2 * Q_lit u * F u) * hF_sub
    have hH_hd : HasDerivAt H 0 0 := (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
      (Eventually.mono (hU.mem_nhds h0) hG_deriv)
    obtain ⟨hF0, _⟩ := hasDerivAt_of_contDiffOn hU hF2 h0
    have hd_H := (((((((hQ₂ 0).const_mul 4).fun_mul (hR_hd 0 h0)).fun_sub
      ((((hQ₁ 0).const_mul 2).fun_mul (hR_hd 0 h0)).fun_mul hF0)).fun_sub
      (((hQ₂ 0).const_mul 2).fun_mul (hF0.fun_pow 2))).fun_add
      (((hQ₁ 0).const_mul 2).fun_mul (hF0.fun_pow 3))).fun_add ((hQ₃ 0).fun_mul hF0)).fun_sub hQ₄
    have hH'0 : deriv H 0 = 0 := hH_hd.deriv; rw [hd_H.deriv] at hH'0
    rw [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, pow_one] at hH'0
    obtain ⟨f, hF_val⟩ : ∃ f : ℝ, F 0 = f := ⟨F 0, rfl⟩
    obtain ⟨c, hR_val⟩ : ∃ c : ℝ, R 0 = c := ⟨R 0, rfl⟩
    have hfc : F 0 = f ∧ R 0 = c := ⟨hF_val, hR_val⟩
    have hvalQ : Q_lit 0 = 2 ∧ Q₁ 0 = 1 ∧ Q₂ 0 = 2 ∧ Q₃ 0 = -1 ∧ Q₄ 0 = 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Q_lit, Q₁, Q₂, Q₃, Q₄]; norm_num
    rcases hvalQ with ⟨hq0, hq1, hq2, hq3, hq4⟩
    have he0 : -6 * c + 2 * f ^ 2 - f + 2 = 0 := by
      have h := hG_zero 0 h0; dsimp [G] at h
      rw [hq0, hq1, hq2, hfc.1, hfc.2] at h; linear_combination -h
    have he1 : -3 * c + f ^ 2 - 2 * f + (c - f ^ 2) * (4 * f - 1) - 1 = 0 := by
      have h := hG_deriv 0 h0; dsimp [H] at h
      rw [hq0, hq1, hq2, hq3, hfc.1, hfc.2] at h; linear_combination -h
    have he2 : 4 * c ^ 2 - 16 * c * f ^ 2 + 6 * c * f - 10 * c +
        12 * f ^ 4 - 6 * f ^ 3 + 6 * f ^ 2 + f + 2 = 0 := by
      have hF'0 : deriv F 0 = c - f ^ 2 := by dsimp [R] at hR_val; rw [← hF_val, ← hR_val]; ring
      rw [hq0, hq1, hq2, hq3, hq4, hfc.1, hfc.2, hF'0] at hH'0
      linear_combination -hH'0
    have hcub : 8 * f ^ 3 + 7 = 0 := by
      linear_combination (-(4 * f - 4) * he0 - 6 * he1) / 2
    have hquad : (4 * f - 1) * (f + 1) = 0 := by
      have hpoly : 32 * f ^ 4 - 8 * f ^ 3 - 12 * f ^ 2 + 19 * f - 4 = 0 := by
        linear_combination (9 * he2 + (6 * c - 22 * f ^ 2 + 8 * f - 13) * he0) / 2
      linear_combination (-hpoly + (4 * f - 1) * hcub) / 3
    rcases mul_eq_zero.mp hquad with h | h
    · have hf : f = 1 / 4 := by linarith
      rw [hf] at hcub; norm_num at hcub
    · have hf : f = -1 := by linarith
      rw [hf] at hcub; norm_num at hcub

end Papers.arxiv_2310_06503

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13667.ThreeBodyJacobi
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Body Polar Separation, Angular Pöschl–Teller Equation, and Radial ODE (`Section 3.2`)

Formalization of the polar separation of variables in Section 3.2 of M. Znojil,
*Calogero-like model without rearrangement symmetry* (`arXiv:2312.13667v1`), covering:

* `Papers.arxiv_2312_13667.reducedThreeBodyPotential_polar`: exact simplification of the
  reduced 3-body potential in polar coordinates `(X, Y) = (ρ sin φ, ρ cos φ)`.
* `Papers.arxiv_2312_13667.angularCalogeroOp3`, `angularEigenfun3`, and
  `angularCalogeroOp3_angularEigenfun3`: angular Pöschl–Teller equation `Eq. (15)` solved via
  Gegenbauer polynomials.
* `Papers.arxiv_2312_13667.threeBodyEnergy`, `threeBodyRadialEigenfun`, and
  `radialCalogero3_eigen_eq`: closed-form spectrum `Eq. (16)` and radial harmonic-oscillator
  eigenvalue identity via generalized Laguerre polynomials.
* `Papers.arxiv_2312_13667.exists_local_polar_chart_of_fst_ne_zero` and
  `laplacian2D_polar_prod`: smooth local polar chart and 2D polar Laplacian identity.
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators Topology
open Filter Set

/-! ### Private Trigonometric and Calculus Helpers -/

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sin_three_mul_eq_factors (φ : ℝ) :
    Real.sin (3 * φ) =
      Real.sin φ * (Real.sqrt 3 * Real.cos φ - Real.sin φ) *
        (Real.sqrt 3 * Real.cos φ + Real.sin φ) := by
  have h3 := sq_sqrt_three
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [Real.sin_three_mul]
  calc 3 * Real.sin φ - 4 * Real.sin φ ^ 3
      = Real.sin φ * (3 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - 4 * Real.sin φ ^ 2) := by
          rw [hsc]; ring
    _ = Real.sin φ * (Real.sqrt 3 ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2) := by rw [h3]; ring
    _ = Real.sin φ * (Real.sqrt 3 * Real.cos φ - Real.sin φ) *
          (Real.sqrt 3 * Real.cos φ + Real.sin φ) := by ring

private lemma iteratedDeriv_two_eq {f f' : ℝ → ℝ} {x₀ f'' : ℝ}
    (hf : ∀ᶠ t in 𝓝 x₀, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' x₀) :
    iteratedDeriv 2 f x₀ = f'' := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hderiv : deriv f =ᶠ[𝓝 x₀] f' := hf.mono fun _ ht => ht.deriv
  rw [hderiv.deriv_eq, hf'.deriv]

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f x₀) : DifferentiableAt ℝ (deriv f) x₀ :=
  ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma hasDerivAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')
  have heq : (fun t : ℝ => t ^ (1 / 2 : ℝ)) = Real.sqrt := by
    ext t; exact (Real.sqrt_eq_rpow t).symm
  rw [heq] at h
  refine h.congr_deriv ?_
  have h1 : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [h1]; ring

/-! ### 1. Polar Potential and Angular Pöschl–Teller Equation (`Eq. (15)`) -/

/-- Exact trigonometric simplification of the reduced 3-body potential in polar coordinates
`(X, Y) = (ρ sin φ, ρ cos φ)` (`Eq. (14)`–`(15)`). -/
theorem reducedThreeBodyPotential_polar (ω C : ℝ) {ρ φ : ℝ} (hρ : ρ ≠ 0)
    (hsin : Real.sin (3 * φ) ≠ 0) :
    reducedThreeBodyPotential ω C (ρ * Real.sin φ) (ρ * Real.cos φ) =
      (3 / 8 : ℝ) * ω ^ 2 * ρ ^ 2 + 9 * C / (ρ ^ 2 * Real.sin (3 * φ) ^ 2) := by
  have h3 := sq_sqrt_three
  have hsc := Real.sin_sq_add_cos_sq φ
  have hsin3 := sin_three_mul_eq_factors φ
  have hs0 : Real.sin φ ≠ 0 := fun h => hsin (by rw [hsin3, h]; ring)
  have hm0 : Real.sqrt 3 * Real.cos φ - Real.sin φ ≠ 0 := fun h => hsin (by rw [hsin3, h]; ring)
  have hp0 : Real.sqrt 3 * Real.cos φ + Real.sin φ ≠ 0 := fun h => hsin (by rw [hsin3, h]; ring)
  have hharm : (ρ * Real.sin φ) ^ 2 + (ρ * Real.cos φ) ^ 2 = ρ ^ 2 := by
    calc (ρ * Real.sin φ) ^ 2 + (ρ * Real.cos φ) ^ 2
        = ρ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [hsc, mul_one]
  rw [reducedThreeBodyPotential_def]
  simp only [hharm, add_assoc]
  congr 1
  rw [show Real.sqrt 3 * (ρ * Real.cos φ) - ρ * Real.sin φ =
        ρ * (Real.sqrt 3 * Real.cos φ - Real.sin φ) by ring,
      show Real.sqrt 3 * (ρ * Real.cos φ) + ρ * Real.sin φ =
        ρ * (Real.sqrt 3 * Real.cos φ + Real.sin φ) by ring, hsin3]
  field_simp [hρ, hs0, hm0, hp0]
  have htrig :
      (Real.sqrt 3 * Real.cos φ - Real.sin φ) ^ 2 * (Real.sqrt 3 * Real.cos φ + Real.sin φ) ^ 2 +
        Real.sin φ ^ 2 * 4 *
          ((Real.sqrt 3 * Real.cos φ + Real.sin φ) ^ 2 +
           (Real.sqrt 3 * Real.cos φ - Real.sin φ) ^ 2) = 9 := by
    calc (Real.sqrt 3 * Real.cos φ - Real.sin φ) ^ 2 *
            (Real.sqrt 3 * Real.cos φ + Real.sin φ) ^ 2 +
          Real.sin φ ^ 2 * 4 *
            ((Real.sqrt 3 * Real.cos φ + Real.sin φ) ^ 2 +
             (Real.sqrt 3 * Real.cos φ - Real.sin φ) ^ 2)
        = (Real.sqrt 3 ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2) ^ 2 +
            8 * Real.sin φ ^ 2 * (Real.sqrt 3 ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = (3 * Real.cos φ ^ 2 - Real.sin φ ^ 2) ^ 2 +
            8 * Real.sin φ ^ 2 * (3 * Real.cos φ ^ 2 + Real.sin φ ^ 2) := by rw [h3]
      _ = 9 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsc, one_pow, mul_one]
  linear_combination C * htrig

/-- Angular Pöschl–Teller differential operator `-χ''(φ) + (9C / sin^2(3φ)) χ(φ)` (`Eq. (15)`). -/
@[expose] noncomputable def angularCalogeroOp3 (C : ℝ) (χ : ℝ → ℝ) (φ : ℝ) : ℝ :=
  -iteratedDeriv 2 χ φ + (9 * C / Real.sin (3 * φ) ^ 2) * χ φ

theorem angularCalogeroOp3_def (C : ℝ) (χ : ℝ → ℝ) (φ : ℝ) :
    angularCalogeroOp3 C χ φ = -iteratedDeriv 2 χ φ + (9 * C / Real.sin (3 * φ) ^ 2) * χ φ :=
  rfl

/-- Exact Gegenbauer angular eigenfunction `|sin(3φ)|^{ℓ+1} C_k^{ℓ+1}(cos(3φ))` (`Eq. (15)`). -/
@[expose] noncomputable def angularEigenfun3 (C : ℝ) (k : ℕ) (φ : ℝ) : ℝ :=
  |Real.sin (3 * φ)| ^ (angularParam C + 1) *
    (Polynomial.gegenbauerPoly ℝ (angularParam C + 1) k).eval (Real.cos (3 * φ))

theorem angularEigenfun3_def (C : ℝ) (k : ℕ) (φ : ℝ) :
    angularEigenfun3 C k φ =
      |Real.sin (3 * φ)| ^ (angularParam C + 1) *
        (Polynomial.gegenbauerPoly ℝ (angularParam C + 1) k).eval (Real.cos (3 * φ)) :=
  rfl

/-- Exact angular eigenvalue identity `Eq. (15)`:
`angularCalogeroOp3 C (angularEigenfun3 C k) φ = 9 (k + ℓ + 1)^2 angularEigenfun3 C k φ`
for `C ≥ -1/4` and `sin(3φ) ≠ 0`. -/
theorem angularCalogeroOp3_angularEigenfun3 {C : ℝ} (hC : -(1 / 4 : ℝ) ≤ C) (k : ℕ) {φ : ℝ}
    (hsin : Real.sin (3 * φ) ≠ 0) :
    angularCalogeroOp3 C (angularEigenfun3 C k) φ =
      9 * ((k : ℝ) + angularParam C + 1) ^ 2 * angularEigenfun3 C k φ := by
  set lam := angularParam C + 1
  set P := Polynomial.gegenbauerPoly ℝ lam k
  have hC_lam : C = lam * (lam - 1) := by
    have h1 := calogeroCoupling_angularParam hC
    simp only [calogeroCoupling_def] at h1; dsimp [lam]; linarith
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ θ in 𝓝 φ, |Real.sin (3 * θ)| = σ * Real.sin (3 * θ) := by
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hev : ∀ᶠ θ in 𝓝 φ, Real.sin (3 * θ) < 0 :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).eventually
          (gt_mem_nhds hneg)
      filter_upwards [hev] with θ hθ; rw [abs_of_neg hθ]; ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hev : ∀ᶠ θ in 𝓝 φ, 0 < Real.sin (3 * θ) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).eventually
          (lt_mem_nhds hpos)
      filter_upwards [hev] with θ hθ; rw [abs_of_pos hθ, one_mul]
  obtain ⟨σ, hσ_cases, hσ_ev⟩ := hsign
  have hσ2 : σ ^ 2 = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
  have hs_pos : 0 < σ * Real.sin (3 * φ) := by rw [← hσ_ev.self_of_nhds]; exact abs_pos.mpr hsin
  let s : ℝ → ℝ := fun θ => σ * Real.sin (3 * θ)
  let c : ℝ → ℝ := fun θ => Real.cos (3 * θ)
  have hs_ev_pos : ∀ᶠ θ in 𝓝 φ, 0 < s θ :=
    (((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousAt)).eventually (lt_mem_nhds hs_pos)
  have hds : ∀ θ, HasDerivAt s (3 * σ * c θ) θ := fun θ => by
    refine (((Real.hasDerivAt_sin (3 * θ)).comp θ
      ((hasDerivAt_id θ).const_mul 3)).const_mul σ).congr_deriv ?_
    dsimp [c]; ring
  have hdc : ∀ θ, HasDerivAt c (-3 * σ * s θ) θ := fun θ => by
    refine ((Real.hasDerivAt_cos (3 * θ)).comp θ ((hasDerivAt_id θ).const_mul 3)).congr_deriv ?_
    dsimp [s]
    calc -Real.sin (3 * θ) * (3 * 1) = -3 * Real.sin (3 * θ) * 1 := by ring
      _ = -3 * Real.sin (3 * θ) * σ ^ 2 := by rw [hσ2]
      _ = -3 * σ * (σ * Real.sin (3 * θ)) := by ring
  let f : ℝ → ℝ := fun θ => s θ ^ lam * P.eval (c θ)
  let f' : ℝ → ℝ := fun θ =>
    3 * σ * (lam * c θ * s θ ^ (lam - 1) * P.eval (c θ) - s θ ^ (lam + 1) * P.derivative.eval (c θ))
  have hf_eq : angularEigenfun3 C k =ᶠ[𝓝 φ] f := by
    filter_upwards [hσ_ev] with θ hθ; simp only [angularEigenfun3, f, s, c, lam, P, hθ]
  have hf1 : ∀ᶠ θ in 𝓝 φ, HasDerivAt f (f' θ) θ := by
    filter_upwards [hs_ev_pos] with θ hθ
    refine (((Real.hasDerivAt_rpow_const (p := lam) (Or.inl hθ.ne')).comp θ (hds θ)).mul
      ((P.hasDerivAt (c θ)).comp θ (hdc θ))).congr_deriv ?_
    have hp1 : s θ ^ (lam + 1) = s θ ^ lam * s θ := by rw [Real.rpow_add hθ, Real.rpow_one]
    dsimp [f']; rw [hp1]; ring
  have hsc : s φ ^ 2 + c φ ^ 2 = 1 := by
    dsimp [s, c]
    calc (σ * Real.sin (3 * φ)) ^ 2 + Real.cos (3 * φ) ^ 2
        = σ ^ 2 * Real.sin (3 * φ) ^ 2 + Real.cos (3 * φ) ^ 2 := by ring
      _ = 1 * Real.sin (3 * φ) ^ 2 + Real.cos (3 * φ) ^ 2 := by rw [hσ2]
      _ = 1 := by linarith [Real.sin_sq_add_cos_sq (3 * φ)]
  have hf2 : HasDerivAt f'
      (9 * (s φ ^ (lam - 2) *
        (s φ ^ 2 * (1 - c φ ^ 2) * P.derivative.derivative.eval (c φ) -
          (2 * lam + 1) * c φ * s φ ^ 2 * P.derivative.eval (c φ) +
          (lam * (lam - 1) * c φ ^ 2 - lam * s φ ^ 2) * P.eval (c φ)))) φ := by
    have hsp1 := (Real.hasDerivAt_rpow_const (p := lam - 1) (Or.inl hs_pos.ne')).comp φ (hds φ)
    have hsp2 := (Real.hasDerivAt_rpow_const (p := lam + 1) (Or.inl hs_pos.ne')).comp φ (hds φ)
    have htot :=
      ((((hdc φ).const_mul lam).mul hsp1).mul ((P.hasDerivAt (c φ)).comp φ (hdc φ)) |>.sub
        (hsp2.mul ((P.derivative.hasDerivAt (c φ)).comp φ (hdc φ)))).const_mul (3 * σ)
    refine htot.congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
    change 3 * σ *
      ((lam * (-3 * σ * s φ) * s φ ^ (lam - 1) +
        lam * c φ * ((lam - 1) * s φ ^ (lam - 1 - 1) * (3 * σ * c φ))) * P.eval (c φ) +
       lam * c φ * s φ ^ (lam - 1) * (P.derivative.eval (c φ) * (-3 * σ * s φ)) -
       ((lam + 1) * s φ ^ (lam + 1 - 1) * (3 * σ * c φ) * P.derivative.eval (c φ) +
        s φ ^ (lam + 1) * (P.derivative.derivative.eval (c φ) * (-3 * σ * s φ)))) = _
    have hp_a : s φ ^ (lam - 1) = s φ ^ (lam - 2) * s φ := by
      rw [show lam - 1 = (lam - 2) + 1 by ring, Real.rpow_add hs_pos, Real.rpow_one]
    have hp_b : s φ ^ (lam - 1 - 1) = s φ ^ (lam - 2) := by ring_nf
    have hp_c : s φ ^ (lam + 1) = s φ ^ (lam - 2) * s φ ^ 3 := by
      rw [show lam + 1 = (lam - 2) + 3 by ring, Real.rpow_add hs_pos, Real.rpow_ofNat]
    have hp_d : s φ ^ (lam + 1 - 1) = s φ ^ (lam - 2) * s φ ^ 2 := by
      rw [show lam + 1 - 1 = (lam - 2) + 2 by ring, Real.rpow_add hs_pos, Real.rpow_ofNat]
    have h1c : 1 - c φ ^ 2 = s φ ^ 2 := by linarith
    rw [hp_a, hp_b, hp_c, hp_d, h1c]
    calc 3 * σ *
          ((lam * (-3 * σ * s φ) * (s φ ^ (lam - 2) * s φ) +
            lam * c φ * ((lam - 1) * s φ ^ (lam - 2) * (3 * σ * c φ))) * P.eval (c φ) +
           lam * c φ * (s φ ^ (lam - 2) * s φ) * (P.derivative.eval (c φ) * (-3 * σ * s φ)) -
           ((lam + 1) * (s φ ^ (lam - 2) * s φ ^ 2) * (3 * σ * c φ) * P.derivative.eval (c φ) +
            s φ ^ (lam - 2) * s φ ^ 3 * (P.derivative.derivative.eval (c φ) * (-3 * σ * s φ))))
        = σ ^ 2 * (9 * (s φ ^ (lam - 2) *
            (s φ ^ 2 * s φ ^ 2 * P.derivative.derivative.eval (c φ) -
              (2 * lam + 1) * c φ * s φ ^ 2 * P.derivative.eval (c φ) +
              (lam * (lam - 1) * c φ ^ 2 - lam * s φ ^ 2) * P.eval (c φ)))) := by ring
      _ = 9 * (s φ ^ (lam - 2) *
            (s φ ^ 2 * s φ ^ 2 * P.derivative.derivative.eval (c φ) -
              (2 * lam + 1) * c φ * s φ ^ 2 * P.derivative.eval (c φ) +
              (lam * (lam - 1) * c φ ^ 2 - lam * s φ ^ 2) * P.eval (c φ))) := by rw [hσ2, one_mul]
  have h2nd : iteratedDeriv 2 (angularEigenfun3 C k) φ =
      9 * (s φ ^ (lam - 2) *
        (s φ ^ 2 * (1 - c φ ^ 2) * P.derivative.derivative.eval (c φ) -
          (2 * lam + 1) * c φ * s φ ^ 2 * P.derivative.eval (c φ) +
          (lam * (lam - 1) * c φ ^ 2 - lam * s φ ^ 2) * P.eval (c φ))) := by
    rw [hf_eq.iteratedDeriv_eq 2]; exact iteratedDeriv_two_eq hf1 hf2
  have hode := congrArg (Polynomial.eval (c φ)) (Polynomial.gegenbauerPoly_ode ℝ lam k)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero] at hode
  have hs_abs : |Real.sin (3 * φ)| = s φ := hσ_ev.self_of_nhds
  have hs_pow : s φ ^ lam = s φ ^ (lam - 2) * s φ ^ 2 := by
    have h1 : s φ ^ (lam - 2) * s φ ^ 2 = s φ ^ ((lam - 2) + 2) := by
      rw [Real.rpow_add hs_pos, Real.rpow_ofNat]
    rw [h1, sub_add_cancel]
  have hs_sq_eq : Real.sin (3 * φ) ^ 2 = s φ ^ 2 := by
    dsimp [s]; rw [mul_pow, hσ2, one_mul]
  have hs_ne : s φ ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
  have hdiv :
      9 * C / s φ ^ 2 * (s φ ^ (lam - 2) * s φ ^ 2 * P.eval (c φ)) =
        9 * C * s φ ^ (lam - 2) * P.eval (c φ) := by
    calc 9 * C / s φ ^ 2 * (s φ ^ (lam - 2) * s φ ^ 2 * P.eval (c φ))
        = (9 * C * s φ ^ (lam - 2) * P.eval (c φ)) * (s φ ^ 2 / s φ ^ 2) := by ring
      _ = 9 * C * s φ ^ (lam - 2) * P.eval (c φ) := by rw [div_self hs_ne, mul_one]
  have hlam_k : (k : ℝ) + angularParam C + 1 = (k : ℝ) + lam := by dsimp [lam]; ring
  have hsc0 : 1 - (s φ ^ 2 + c φ ^ 2) = 0 := by linarith [hsc]
  simp only [angularCalogeroOp3]
  rw [h2nd]
  simp only [angularEigenfun3]
  rw [hs_abs, hs_sq_eq, hs_pow, hdiv, hlam_k]
  change
    -(9 * (s φ ^ (lam - 2) *
      (s φ ^ 2 * (1 - c φ ^ 2) * P.derivative.derivative.eval (c φ) -
        (2 * lam + 1) * c φ * s φ ^ 2 * P.derivative.eval (c φ) +
        (lam * (lam - 1) * c φ ^ 2 - lam * s φ ^ 2) * P.eval (c φ)))) +
      9 * C * s φ ^ (lam - 2) * P.eval (c φ) =
    9 * ((k : ℝ) + lam) ^ 2 * (s φ ^ (lam - 2) * s φ ^ 2 * P.eval (c φ))
  linear_combination
    -9 * s φ ^ (lam - 2) * s φ ^ 2 * hode +
      9 * lam * (lam - 1) * s φ ^ (lam - 2) * P.eval (c φ) * hsc0 +
      9 * s φ ^ (lam - 2) * P.eval (c φ) * hC_lam

/-! ### 2. Three-Body Spectrum and Radial Laguerre Eigenvalue Equation (`Eq. (16)`) -/

/-- Exact closed-form 3-body bound-state energy `E_{n,k}` (`Eq. (16)`). -/
@[expose] noncomputable def threeBodyEnergy (ω C : ℝ) (n k : ℕ) : ℝ :=
  Real.sqrt (3 / 8) * ω *
    (4 * (n : ℝ) + 6 * (k : ℝ) + 6 * ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)) + 5)

theorem threeBodyEnergy_def (ω C : ℝ) (n k : ℕ) :
    threeBodyEnergy ω C n k =
      Real.sqrt (3 / 8) * ω *
        (4 * (n : ℝ) + 6 * (k : ℝ) + 6 * ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)) + 5) :=
  rfl

/-- Radial Laguerre oscillator wave function `ψ_{n,k}(ρ)` for the 3-body relative radius `ρ`. -/
@[expose] noncomputable def threeBodyRadialEigenfun (ω C : ℝ) (n k : ℕ) (ρ : ℝ) : ℝ :=
  let α := (1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)
  let μ := 3 * (k : ℝ) + 3 * α + 3 / 2
  let β := Real.sqrt (3 / 8) * ω
  ρ ^ μ * Real.exp (-β * ρ ^ 2 / 2) * (Polynomial.genLaguerre ℝ μ n).eval (β * ρ ^ 2)

theorem threeBodyRadialEigenfun_def (ω C : ℝ) (n k : ℕ) (ρ : ℝ) :
    threeBodyRadialEigenfun ω C n k ρ =
      let α := (1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)
      let μ := 3 * (k : ℝ) + 3 * α + 3 / 2
      let β := Real.sqrt (3 / 8) * ω
      ρ ^ μ * Real.exp (-β * ρ ^ 2 / 2) * (Polynomial.genLaguerre ℝ μ n).eval (β * ρ ^ 2) :=
  rfl

/-- Exact radial oscillator eigenvalue equation for `threeBodyRadialEigenfun` on `ρ > 0`. -/
theorem radialCalogero3_eigen_eq (ω C : ℝ) (n k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    let α := (1 / 2 : ℝ) * Real.sqrt (1 + 4 * C);
    let μ := 3 * (k : ℝ) + 3 * α + 3 / 2;
    -iteratedDeriv 2 (threeBodyRadialEigenfun ω C n k) ρ -
      (1 / ρ) * deriv (threeBodyRadialEigenfun ω C n k) ρ +
      (μ ^ 2 / ρ ^ 2 + (3 / 8 : ℝ) * ω ^ 2 * ρ ^ 2) * threeBodyRadialEigenfun ω C n k ρ =
      threeBodyEnergy ω C n k * threeBodyRadialEigenfun ω C n k ρ := by
  intro α μ
  let β := Real.sqrt (3 / 8) * ω
  let L := Polynomial.genLaguerre ℝ μ n
  let g : ℝ → ℝ := fun r =>
    r ^ μ * Real.exp (-β * r ^ 2 / 2) * (μ * L.eval (β * r ^ 2) -
      (β * r ^ 2) * L.eval (β * r ^ 2) + 2 * (β * r ^ 2) * L.derivative.eval (β * r ^ 2))
  have hd1 : ∀ r > 0, HasDerivAt (threeBodyRadialEigenfun ω C n k) (r⁻¹ * g r) r := fun r hr => by
    have hu : HasDerivAt (fun t => β * t ^ 2) (2 * β * r) r :=
      ((hasDerivAt_pow 2 r).const_mul β).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t => Real.exp (-β * t ^ 2 / 2))
        (Real.exp (-β * r ^ 2 / 2) * (-β * r)) r :=
      (((hu.neg.div_const 2).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun t => by dsimp only [Pi.neg_apply]; ring))).congr_deriv
        (by ring)).exp
    refine (((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hr.ne')).mul hexp).mul
      ((L.hasDerivAt (β * r ^ 2)).comp r hu)).congr_deriv ?_
    have hr_split : r ^ (μ - 1) = r⁻¹ * r ^ μ := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, mul_comm]
    have hr_sq : r - r⁻¹ * r ^ 2 = 0 := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, sub_self]
    dsimp [g, threeBodyRadialEigenfun]; rw [hr_split]
    linear_combination
      r ^ μ * Real.exp (-β * r ^ 2 / 2) * β *
        (2 * L.derivative.eval (β * r ^ 2) - L.eval (β * r ^ 2)) * hr_sq
  have hdg : HasDerivAt g
      (ρ ^ (μ - 1) * Real.exp (-β * ρ ^ 2 / 2) *
        (μ ^ 2 * L.eval (β * ρ ^ 2) + (β * ρ ^ 2) ^ 2 * L.eval (β * ρ ^ 2) -
          2 * (μ + 1) * (β * ρ ^ 2) * L.eval (β * ρ ^ 2) +
          4 * (β * ρ ^ 2) * ((β * ρ ^ 2) * L.derivative.derivative.eval (β * ρ ^ 2) +
            (μ + 1 - β * ρ ^ 2) * L.derivative.eval (β * ρ ^ 2)))) ρ := by
    have hu : HasDerivAt (fun t => β * t ^ 2) (2 * β * ρ) ρ :=
      ((hasDerivAt_pow 2 ρ).const_mul β).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t => Real.exp (-β * t ^ 2 / 2))
        (Real.exp (-β * ρ ^ 2 / 2) * (-β * ρ)) ρ :=
      (((hu.neg.div_const 2).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun t => by dsimp only [Pi.neg_apply]; ring))).congr_deriv
        (by ring)).exp
    have hL0 := (L.hasDerivAt (β * ρ ^ 2)).comp ρ hu
    have hL1 := (L.derivative.hasDerivAt (β * ρ ^ 2)).comp ρ hu
    refine (((((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hρ.ne')).mul hexp).mul
      (((hL0.const_mul μ).sub (hu.mul hL0)).add ((hu.mul hL1).const_mul 2))).congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun r => by dsimp [g]; ring)))).congr_deriv ?_
    have hr_split : ρ ^ μ = ρ ^ (μ - 1) * ρ := by
      have h1 : ρ ^ (μ - 1) * ρ = ρ ^ ((μ - 1) + 1) := by
        rw [Real.rpow_add hρ, Real.rpow_one]
      rw [h1, sub_add_cancel]
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    rw [hr_split, sub_eq_add_neg, add_comm μ (-1)]; ring
  have hd2 := (hasDerivAt_inv hρ.ne').mul hdg
  have h2_val := iteratedDeriv_two_eq ((lt_mem_nhds hρ).mono fun r hr => hd1 r hr) hd2
  have hode := congrArg (Polynomial.eval (β * ρ ^ 2)) (Polynomial.genLaguerre_ode ℝ μ n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  have hβ2 : β ^ 2 = (3 / 8 : ℝ) * ω ^ 2 := by
    dsimp [β]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hr_pow2 : ρ ^ (μ - 1) = ρ ^ μ * ρ⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_neg_one]
  have hrad : threeBodyRadialEigenfun ω C n k ρ =
      ρ ^ μ * Real.exp (-β * ρ ^ 2 / 2) * L.eval (β * ρ ^ 2) := rfl
  set L0 := L.eval (β * ρ ^ 2)
  set L1 := L.derivative.eval (β * ρ ^ 2)
  set L2 := L.derivative.derivative.eval (β * ρ ^ 2)
  set w := ρ ^ μ * Real.exp (-β * ρ ^ 2 / 2)
  have hode' : β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1 + (n : ℝ) * L0 = 0 := hode
  have hρ2_inv : (ρ ^ 2)⁻¹ * ρ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hρ.ne')
  have hcancel_g :
      -(-(ρ ^ 2)⁻¹ * g ρ) - (1 / ρ) * (ρ⁻¹ * g ρ) = 0 := by
    field_simp [hρ.ne']; ring
  have hderiv_split :
      -(-(ρ ^ 2)⁻¹ * g ρ +
        ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2) *
          (μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 - 2 * (μ + 1) * (β * ρ ^ 2) * L0 +
            4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)))) -
      (1 / ρ) * (ρ⁻¹ * g ρ) =
      w * (-(μ ^ 2 / ρ ^ 2) * L0 - β ^ 2 * ρ ^ 2 * L0 + 2 * (μ + 1) * β * L0 -
        4 * β * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)) := by
    have h1 :
        -(ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2) *
          (μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 - 2 * (μ + 1) * (β * ρ ^ 2) * L0 +
            4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)))) =
        w * (-((ρ ^ 2)⁻¹ * μ ^ 2 * L0) - β ^ 2 * ((ρ ^ 2)⁻¹ * ρ ^ 2) * ρ ^ 2 * L0 +
          2 * (μ + 1) * β * ((ρ ^ 2)⁻¹ * ρ ^ 2) * L0 -
          4 * β * ((ρ ^ 2)⁻¹ * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)) := by
      have hrp : ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2)) = w * (ρ ^ 2)⁻¹ := by
        calc ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2))
            = w * (ρ⁻¹ * ρ⁻¹) := by dsimp [w]; ring
          _ = w * (ρ ^ 2)⁻¹ := by rw [← mul_inv, ← sq]
      calc -(ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2) *
            (μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 - 2 * (μ + 1) * (β * ρ ^ 2) * L0 +
              4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1))))
          = (w * (ρ ^ 2)⁻¹) * -(μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 -
              2 * (μ + 1) * (β * ρ ^ 2) * L0 +
              4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)) := by
              rw [← hrp]; ring
        _ = w * (-((ρ ^ 2)⁻¹ * μ ^ 2 * L0) - β ^ 2 * ((ρ ^ 2)⁻¹ * ρ ^ 2) * ρ ^ 2 * L0 +
              2 * (μ + 1) * β * ((ρ ^ 2)⁻¹ * ρ ^ 2) * L0 -
              4 * β * ((ρ ^ 2)⁻¹ * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)) := by
              ring
    have h_rearrange :
        -(-(ρ ^ 2)⁻¹ * g ρ +
          ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2) *
            (μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 - 2 * (μ + 1) * (β * ρ ^ 2) * L0 +
              4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)))) -
        (1 / ρ) * (ρ⁻¹ * g ρ) =
        -(ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2) *
          (μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 - 2 * (μ + 1) * (β * ρ ^ 2) * L0 +
            4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)))) +
        (-(-(ρ ^ 2)⁻¹ * g ρ) - (1 / ρ) * (ρ⁻¹ * g ρ)) := by ring
    rw [h_rearrange, h1, hcancel_g, add_zero, hρ2_inv, div_eq_mul_inv]
    ring
  rw [h2_val, (hd1 ρ hρ).deriv, hr_pow2, hrad]
  have hgoal_eq :
      -(-(ρ ^ 2)⁻¹ * g ρ +
        ρ⁻¹ * (ρ ^ μ * ρ⁻¹ * Real.exp (-β * ρ ^ 2 / 2) *
          (μ ^ 2 * L0 + (β * ρ ^ 2) ^ 2 * L0 - 2 * (μ + 1) * (β * ρ ^ 2) * L0 +
            4 * (β * ρ ^ 2) * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)))) -
      (1 / ρ) * (ρ⁻¹ * g ρ) +
      (μ ^ 2 / ρ ^ 2 + (3 / 8 : ℝ) * ω ^ 2 * ρ ^ 2) * (w * L0) =
      w * (2 * (μ + 1) * β * L0 -
        4 * β * (β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1)) := by
    rw [hderiv_split]
    linear_combination -w * ρ ^ 2 * L0 * hβ2
  have hE : threeBodyEnergy ω C n k = β * (4 * (n : ℝ) + 2 * μ + 2) := by
    simp only [threeBodyEnergy, β, μ]; ring
  have hode'' : β * ρ ^ 2 * L2 + (μ + 1 - β * ρ ^ 2) * L1 = -(n : ℝ) * L0 := by
    linarith [hode']
  rw [hgoal_eq, hE, hode'']
  ring

/-! ### 3. Local Polar Chart and 2D Polar Laplacian Separation -/

/-- Smooth local polar coordinate chart `(X, Y) = (ρ sin φ, ρ cos φ)` around any `(X₀, Y₀)`
with `X₀ ≠ 0`. -/
theorem exists_local_polar_chart_of_fst_ne_zero {X₀ Y₀ : ℝ} (hX₀ : X₀ ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ),
      IsOpen U ∧ (X₀, Y₀) ∈ U ∧
      (∀ p ∈ U,
        let ρ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
        0 < ρ ∧ p.1 = ρ * Real.sin (φ p) ∧ p.2 = ρ * Real.cos (φ p)) ∧
      (∀ p ∈ U,
        HasDerivAt (fun t => φ (t, p.2)) (p.2 / (p.1 ^ 2 + p.2 ^ 2)) p.1 ∧
        HasDerivAt (fun t => φ (p.1, t)) (-p.1 / (p.1 ^ 2 + p.2 ^ 2)) p.2) := by
  let sgn : ℝ := if 0 < X₀ then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_pos : 0 < sgn * X₀ := by
    dsimp [sgn]; split_ifs with h
    · linarith
    · have hlt : X₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hX₀; linarith
  refine ⟨{p : ℝ × ℝ | 0 < sgn * p.1}, fun p => sgn * (Real.pi / 2) - Real.arctan (p.2 / p.1),
    isOpen_lt continuous_const (continuous_const.mul continuous_fst), hsgn_pos, ?_, ?_⟩
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    have hpX : p.1 ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl 0 hp
    have hρ := Real.sqrt_pos.mpr (show 0 < p.1 ^ 2 + p.2 ^ 2 by positivity)
    have hsqrt_div : Real.sqrt (1 + (p.2 / p.1) ^ 2) =
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / (sgn * p.1) := by
      have h1 : 1 + (p.2 / p.1) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / (sgn * p.1) ^ 2 := by
        field_simp [hpX]; rw [hsgn2]; ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
    have hsin_ang : Real.sin (sgn * (Real.pi / 2) - Real.arctan (p.2 / p.1)) =
        sgn * Real.cos (Real.arctan (p.2 / p.1)) := by
      dsimp [sgn]; split_ifs
      · simp [Real.sin_pi_div_two_sub]
      · rw [show -1 * (Real.pi / 2) - Real.arctan (p.2 / p.1) =
            -(Real.pi / 2 + Real.arctan (p.2 / p.1)) by ring, Real.sin_neg, Real.sin_add,
          Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hcos_ang : Real.cos (sgn * (Real.pi / 2) - Real.arctan (p.2 / p.1)) =
        sgn * Real.sin (Real.arctan (p.2 / p.1)) := by
      dsimp [sgn]; split_ifs
      · simp [Real.cos_pi_div_two_sub]
      · rw [show -1 * (Real.pi / 2) - Real.arctan (p.2 / p.1) =
            -(Real.pi / 2 + Real.arctan (p.2 / p.1)) by ring, Real.cos_neg, Real.cos_add,
          Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hsne := hp.ne'
    refine ⟨hρ, ?_, ?_⟩
    · rw [hsin_ang, Real.cos_arctan, hsqrt_div]; field_simp [hρ.ne', hsne]; rw [hsgn2]
    · rw [hcos_ang, Real.sin_arctan, hsqrt_div]; field_simp [hρ.ne', hsne]; rw [hsgn2, mul_one]
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    have hpX : p.1 ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl 0 hp
    have hden : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · have hq : HasDerivAt (fun t => p.2 / t) (-p.2 / p.1 ^ 2) p.1 := by
        refine ((hasDerivAt_inv hpX).const_mul p.2).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
        · exact EventuallyEq.of_eq (funext fun t => by simp [div_eq_mul_inv])
        · ring
      refine ((hasDerivAt_const p.1 (sgn * (Real.pi / 2))).sub
        ((Real.hasDerivAt_arctan (p.2 / p.1)).comp p.1 hq)).congr_deriv ?_
      field_simp [hpX, hden]; ring
    · have hq : HasDerivAt (fun t => t / p.1) (1 / p.1) p.2 := by
        simpa using (hasDerivAt_id p.2).div_const p.1
      refine ((hasDerivAt_const p.2 (sgn * (Real.pi / 2))).sub
        ((Real.hasDerivAt_arctan (p.2 / p.1)).comp p.2 hq)).congr_deriv ?_
      field_simp [hpX, hden]; ring

private lemma slice_second_deriv_polar {R_fn A_fn f r ψ : ℝ → ℝ} {t₀ r' r'' ψ' ψ'' : ℝ}
    (hfeq : ∀ᶠ t in 𝓝 t₀, f t = R_fn (r t) * A_fn (ψ t))
    (hr1 : ∀ᶠ t in 𝓝 t₀, HasDerivAt r (deriv r t) t) (hr1_val : deriv r t₀ = r')
    (hr2 : HasDerivAt (deriv r) r'' t₀)
    (hψ1 : ∀ᶠ t in 𝓝 t₀, HasDerivAt ψ (deriv ψ t) t) (hψ1_val : deriv ψ t₀ = ψ')
    (hψ2 : HasDerivAt (deriv ψ) ψ'' t₀)
    (hR : ContDiffAt ℝ 2 R_fn (r t₀)) (hA : ContDiffAt ℝ 2 A_fn (ψ t₀)) :
    iteratedDeriv 2 f t₀ =
      deriv (deriv R_fn) (r t₀) * r' ^ 2 * A_fn (ψ t₀) +
      deriv R_fn (r t₀) * r'' * A_fn (ψ t₀) +
      2 * deriv R_fn (r t₀) * r' * deriv A_fn (ψ t₀) * ψ' +
      R_fn (r t₀) * deriv (deriv A_fn) (ψ t₀) * ψ' ^ 2 +
      R_fn (r t₀) * deriv A_fn (ψ t₀) * ψ'' := by
  have hr_cont : ContinuousAt r t₀ := hr1.self_of_nhds.continuousAt
  have hψ_cont : ContinuousAt ψ t₀ := hψ1.self_of_nhds.continuousAt
  have hf1 : ∀ᶠ t in 𝓝 t₀, HasDerivAt f
      ((deriv R_fn (r t) * deriv r t) * A_fn (ψ t) +
        R_fn (r t) * (deriv A_fn (ψ t) * deriv ψ t)) t := by
    filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hfeq, hr1, hψ1,
      hr_cont.preimage_mem_nhds (hR.eventually (by norm_num)),
      hψ_cont.preimage_mem_nhds (hA.eventually (by norm_num))] with t hft hrt hψt htR htA
    rw [Filter.EventuallyEq.hasDerivAt_iff hft]
    exact ((ContDiffAt.differentiableAt (n := 2) htR (by decide)).hasDerivAt.comp t hrt).mul
      ((ContDiffAt.differentiableAt (n := 2) htA (by decide)).hasDerivAt.comp t hψt)
  refine iteratedDeriv_two_eq hf1 ?_
  have hd_R0 := (hR.differentiableAt (by decide)).hasDerivAt.comp t₀ hr1.self_of_nhds
  have hd_A0 := (hA.differentiableAt (by decide)).hasDerivAt.comp t₀ hψ1.self_of_nhds
  have hd_dR := (differentiableAt_deriv_of_contDiffAt_two hR).hasDerivAt.comp t₀ hr1.self_of_nhds
  have hd_dA := (differentiableAt_deriv_of_contDiffAt_two hA).hasDerivAt.comp t₀ hψ1.self_of_nhds
  refine (((hd_dR.mul hr2).mul hd_A0).add (hd_R0.mul (hd_dA.mul hψ2))).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply]; rw [hr1_val, hψ1_val]; ring

/-- Polar-coordinate decomposition of the 2D `(X, Y)` Laplacian for a separated product
`F(X, Y) = R(ρ) A(φ)`. -/
theorem laplacian2D_polar_prod {R_fn A_fn : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {X₀ Y₀ : ℝ}
    (hX₀ : X₀ ≠ 0) (hU_open : IsOpen U) (hU_mem : (X₀, Y₀) ∈ U)
    (hU_deriv : ∀ p ∈ U,
      HasDerivAt (fun t => φ (t, p.2)) (p.2 / (p.1 ^ 2 + p.2 ^ 2)) p.1 ∧
      HasDerivAt (fun t => φ (p.1, t)) (-p.1 / (p.1 ^ 2 + p.2 ^ 2)) p.2)
    (hF_polar : ∀ p ∈ U, F p.1 p.2 = R_fn (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * A_fn (φ p))
    (hR_cd : ContDiffAt ℝ 2 R_fn (Real.sqrt (X₀ ^ 2 + Y₀ ^ 2)))
    (hA_cd : ContDiffAt ℝ 2 A_fn (φ (X₀, Y₀))) :
    let ρ₀ := Real.sqrt (X₀ ^ 2 + Y₀ ^ 2)
    let φ₀ := φ (X₀, Y₀)
    iteratedDeriv 2 (fun t => F t Y₀) X₀ + iteratedDeriv 2 (fun t => F X₀ t) Y₀ =
      (iteratedDeriv 2 R_fn ρ₀ + (1 / ρ₀) * deriv R_fn ρ₀) * A_fn φ₀ +
        (1 / ρ₀ ^ 2) * R_fn ρ₀ * iteratedDeriv 2 A_fn φ₀ := by
  intro ρ₀ φ₀
  have hsum_pos : 0 < X₀ ^ 2 + Y₀ ^ 2 := by positivity
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hsum_pos
  have hρ₀_ne := hρ₀_pos.ne'
  have hρ₀_sq : ρ₀ ^ 2 = X₀ ^ 2 + Y₀ ^ 2 := Real.sq_sqrt hsum_pos.le
  let r₁ : ℝ → ℝ := fun t => Real.sqrt (t ^ 2 + Y₀ ^ 2)
  have hdr₁ : ∀ᶠ t in 𝓝 X₀, HasDerivAt r₁ (t / r₁ t) t :=
    (eventually_ne_nhds hX₀).mono fun t ht => by
      have hp : 0 < t ^ 2 + Y₀ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)
      refine ((hasDerivAt_sqrt_of_pos hp).comp t
        ((hasDerivAt_pow 2 t).add_const (Y₀ ^ 2))).congr_deriv ?_
      dsimp [r₁]; ring
  have hU_x : ∀ᶠ t in 𝓝 X₀, (t, Y₀) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hU_mem)
  have hψ₁ : ∀ᶠ t in 𝓝 X₀, HasDerivAt (fun s => φ (s, Y₀)) (Y₀ / r₁ t ^ 2) t :=
    hU_x.mono fun t ht => by
      simpa [r₁, Real.sq_sqrt (show 0 ≤ t ^ 2 + Y₀ ^ 2 by positivity)] using
        (hU_deriv (t, Y₀) ht).1
  have hdr₁_deriv : HasDerivAt (deriv r₁) (Y₀ ^ 2 / ρ₀ ^ 3) X₀ :=
    (Filter.EventuallyEq.hasDerivAt_iff (hdr₁.mono fun _ ht => ht.deriv)).mpr <| by
      refine ((hasDerivAt_id X₀).div hdr₁.self_of_nhds hρ₀_ne).congr_deriv ?_
      dsimp only [id_eq]; change (1 * ρ₀ - X₀ * (X₀ / ρ₀)) / ρ₀ ^ 2 = Y₀ ^ 2 / ρ₀ ^ 3
      field_simp [hρ₀_ne]; linear_combination hρ₀_sq
  have hψ₁_deriv : HasDerivAt (deriv (fun s => φ (s, Y₀))) (-2 * X₀ * Y₀ / ρ₀ ^ 4) X₀ :=
    (Filter.EventuallyEq.hasDerivAt_iff (hψ₁.mono fun _ ht => ht.deriv)).mpr <| by
      have hsq_d : HasDerivAt (fun t => r₁ t ^ 2) (2 * X₀) X₀ := by
        refine (hdr₁.self_of_nhds.pow 2).congr_deriv ?_
        change 2 * ρ₀ ^ (2 - 1) * (X₀ / ρ₀) = 2 * X₀; field_simp [hρ₀_ne]; ring
      refine ((hasDerivAt_const X₀ Y₀).div hsq_d (pow_ne_zero 2 hρ₀_ne)).congr_deriv ?_
      change (0 * ρ₀ ^ 2 - Y₀ * (2 * X₀)) / (ρ₀ ^ 2) ^ 2 = -2 * X₀ * Y₀ / ρ₀ ^ 4
      field_simp [hρ₀_ne]; ring
  have hF_x : (fun t => F t Y₀) =ᶠ[𝓝 X₀] fun t => R_fn (r₁ t) * A_fn (φ (t, Y₀)) :=
    hU_x.mono fun t ht => hF_polar (t, Y₀) ht
  have hX_lap := slice_second_deriv_polar
    hF_x
    (hdr₁.mono fun _ ht => by rw [ht.deriv]; exact ht) hdr₁.self_of_nhds.deriv
    hdr₁_deriv
    (hψ₁.mono fun _ ht => by rw [ht.deriv]; exact ht) hψ₁.self_of_nhds.deriv
    hψ₁_deriv
    hR_cd hA_cd
  let r₂ : ℝ → ℝ := fun t => Real.sqrt (X₀ ^ 2 + t ^ 2)
  have hdr₂ : ∀ t, HasDerivAt r₂ (t / r₂ t) t := fun t => by
    refine ((hasDerivAt_sqrt_of_pos (by positivity : 0 < X₀ ^ 2 + t ^ 2)).comp t
      ((hasDerivAt_pow 2 t).const_add (X₀ ^ 2))).congr_deriv ?_
    dsimp [r₂]; ring
  have hU_y : ∀ᶠ t in 𝓝 Y₀, (X₀, t) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hU_mem)
  have hψ₂ : ∀ᶠ t in 𝓝 Y₀, HasDerivAt (fun s => φ (X₀, s)) (-X₀ / r₂ t ^ 2) t :=
    hU_y.mono fun t ht => by
      simpa [r₂, Real.sq_sqrt (show 0 ≤ X₀ ^ 2 + t ^ 2 by positivity)] using
        (hU_deriv (X₀, t) ht).2
  have hψ₂_deriv : HasDerivAt (deriv (fun s => φ (X₀, s))) (2 * X₀ * Y₀ / ρ₀ ^ 4) Y₀ :=
    (Filter.EventuallyEq.hasDerivAt_iff (hψ₂.mono fun _ ht => ht.deriv)).mpr <| by
      have hsq_d : HasDerivAt (fun t => r₂ t ^ 2) (2 * Y₀) Y₀ := by
        refine ((hdr₂ Y₀).pow 2).congr_deriv ?_
        change 2 * ρ₀ ^ (2 - 1) * (Y₀ / ρ₀) = 2 * Y₀; field_simp [hρ₀_ne]; ring
      refine ((hasDerivAt_const Y₀ (-X₀)).div hsq_d (pow_ne_zero 2 hρ₀_ne)).congr_deriv ?_
      change (0 * ρ₀ ^ 2 - -X₀ * (2 * Y₀)) / (ρ₀ ^ 2) ^ 2 = 2 * X₀ * Y₀ / ρ₀ ^ 4
      field_simp [hρ₀_ne]; ring
  have hdr₂_deriv : HasDerivAt (deriv r₂) (X₀ ^ 2 / ρ₀ ^ 3) Y₀ := by
    have heq : deriv r₂ = fun t => t / r₂ t := funext fun t => (hdr₂ t).deriv
    rw [heq]
    refine ((hasDerivAt_id Y₀).div (hdr₂ Y₀) hρ₀_ne).congr_deriv ?_
    dsimp only [id_eq]; change (1 * ρ₀ - Y₀ * (Y₀ / ρ₀)) / ρ₀ ^ 2 = X₀ ^ 2 / ρ₀ ^ 3
    field_simp [hρ₀_ne]; linear_combination hρ₀_sq
  have hF_y : (fun t => F X₀ t) =ᶠ[𝓝 Y₀] fun t => R_fn (r₂ t) * A_fn (φ (X₀, t)) :=
    hU_y.mono fun t ht => hF_polar (X₀, t) ht
  have hY_lap := slice_second_deriv_polar
    hF_y
    (Eventually.of_forall fun t => by rw [(hdr₂ t).deriv]; exact hdr₂ t) (hdr₂ Y₀).deriv
    hdr₂_deriv
    (hψ₂.mono fun _ ht => by rw [ht.deriv]; exact ht) hψ₂.self_of_nhds.deriv
    hψ₂_deriv
    hR_cd hA_cd
  have hr₁_X₀ : r₁ X₀ = ρ₀ := rfl
  have hr₂_Y₀ : r₂ Y₀ = ρ₀ := rfl
  rw [hX_lap, hY_lap, hr₁_X₀, hr₂_Y₀, iteratedDeriv_succ', iteratedDeriv_one,
    iteratedDeriv_succ', iteratedDeriv_one]
  dsimp only [φ₀]
  field_simp [hρ₀_ne]
  linear_combination
    -(ρ₀ ^ 2 * A_fn (φ (X₀, Y₀)) * deriv (deriv R_fn) ρ₀ +
      ρ₀ * A_fn (φ (X₀, Y₀)) * deriv R_fn ρ₀ +
      R_fn ρ₀ * deriv (deriv A_fn) (φ (X₀, Y₀))) * hρ₀_sq

end Papers.arxiv_2312_13667

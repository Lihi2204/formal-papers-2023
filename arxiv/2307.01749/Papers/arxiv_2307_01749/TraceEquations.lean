module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_01749.ResolventOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Contact-Point Trace Equations (Proposition 2.1)

Formalization of Proposition 2.1 (`prop1`, Section 2.2, eqs. (2.6)-(2.9)) of Beck, Lannes, and
Weynans: reducing the exterior Boussinesq-Abbott momentum equation via the Dirichlet and Neumann
resolvents `R_0`, `R_1` and deriving the exact second-order ODEs satisfied by the contact-point
surface elevation traces `ζ_+ = ζ|_{x=ℓ}` and `ζ_- = ζ|_{x=-ℓ}`.

## Main declarations

- `boussinesq_reduced_momentum_right`, `boussinesq_reduced_momentum_left`: the reduced momentum
  equations `∂_t q + ∂_x (R_1 f_sw) = (f' ± g') exp(-|x ∓ ℓ| / κ)` on `E_±` (eq. `pb1reduced0`).
- `trace_equation_right`, `trace_equation_left`: the individual contact-point trace ODEs at
  `x = ℓ` and `x = -ℓ`.
- `proposition_trace_equations`: combined statement of Proposition 2.1 (eq. `trace-equation-gen`).
- `trace_equations_nonvacuous`: concrete instantiation of Proposition 2.1 on a non-trivial smooth
  bounded standing-wave solution with `ℓ = 1`, `κ = 1`, `ε = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

open Set Filter

/-! ### Symmetry of Mixed Partial Derivatives -/

private theorem hasDerivAt_deriv_time_eq_deriv_space_time {q : ℝ → ℝ → ℝ} {t₀ x₀ : ℝ}
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t₀, x₀)) :
    HasDerivAt (fun x => deriv (fun s => q s x) t₀)
      (deriv (fun s => deriv (fun y => q s y) x₀) t₀) x₀ := by
  let Q : ℝ × ℝ → ℝ := Function.uncurry q
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hQ_c2 : ContDiffAt ℝ 2 Q (t₀, x₀) := hq
  have hdiff_ev : ∀ᶠ p : ℝ × ℝ in nhds (t₀, x₀), DifferentiableAt ℝ Q p :=
    (hQ_c2.eventually (by norm_num)).mono fun _ hp => hp.differentiableAt (by norm_num)
  have hdt_ev : ∀ᶠ x in nhds x₀,
      deriv (fun s => q s x) t₀ = fderiv ℝ Q (t₀, x) e₁ := by
    have hcont : ContinuousAt (fun x : ℝ => (t₀, x)) x₀ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually hdiff_ev] with x hx
    have hline : HasDerivAt (fun s : ℝ => (s, x)) e₁ t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x)
    exact (hx.hasFDerivAt.comp_hasDerivAt t₀ hline).deriv
  have hdx_ev : ∀ᶠ s in nhds t₀,
      deriv (fun y => q s y) x₀ = fderiv ℝ Q (s, x₀) e₂ := by
    have hcont : ContinuousAt (fun s : ℝ => (s, x₀)) t₀ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hdiff_ev] with s hs
    have hline : HasDerivAt (fun y : ℝ => (s, y)) e₂ x₀ :=
      (hasDerivAt_const x₀ s).prodMk (hasDerivAt_id x₀)
    exact (hs.hasFDerivAt.comp_hasDerivAt x₀ hline).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ Q) (t₀, x₀) :=
    (hQ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdx_fd : HasDerivAt (fun x => fderiv ℝ Q (t₀, x) e₁)
      (fderiv ℝ (fderiv ℝ Q) (t₀, x₀) e₂ e₁) x₀ := by
    have hline : HasDerivAt (fun x : ℝ => (t₀, x)) e₂ x₀ :=
      (hasDerivAt_const x₀ t₀).prodMk (hasDerivAt_id x₀)
    have h1 := hfd_diff.hasFDerivAt.comp_hasDerivAt x₀ hline
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp_hasDerivAt x₀ h1
  have hdt_fd : HasDerivAt (fun s => fderiv ℝ Q (s, x₀) e₂)
      (fderiv ℝ (fderiv ℝ Q) (t₀, x₀) e₁ e₂) t₀ := by
    have hline : HasDerivAt (fun s : ℝ => (s, x₀)) e₁ t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    have h1 := hfd_diff.hasFDerivAt.comp_hasDerivAt t₀ hline
    exact (ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp_hasDerivAt t₀ h1
  have hsymm : fderiv ℝ (fderiv ℝ Q) (t₀, x₀) e₂ e₁ =
      fderiv ℝ (fderiv ℝ Q) (t₀, x₀) e₁ e₂ :=
    (hQ_c2.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  have hrhs : deriv (fun s => deriv (fun y => q s y) x₀) t₀ =
      fderiv ℝ (fderiv ℝ Q) (t₀, x₀) e₁ e₂ :=
    (hdt_fd.congr_of_eventuallyEq hdx_ev).deriv
  rw [hrhs, ← hsymm]
  exact hdx_fd.congr_of_eventuallyEq hdt_ev

/-! ### Step 1: Reduced Momentum Equation on `E_+` and `E_-` (eq. `pb1reduced0`) -/

/-- Reduced momentum equation on `E_+ = (ℓ, ∞)`: applying `R_0` to
`(1 - κ² ∂_x²)(∂_t q) + ∂_x f_sw = 0`, using boundedness, the boundary transmission conditions
`⟨q⟩ = f`, `⟦q⟧ = 2 g`, and the commutation identity `R_0 ∂_x = ∂_x R_1`, yields
`∂_t q(t, x) + ∂_x (R_1 f_sw(t, ·))(x) = (f'(t) + g'(t)) exp(-(x - ℓ) / κ)` (eq. `pb1reduced0`). -/
theorem boussinesq_reduced_momentum_right
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {ζ q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_diff : DifferentiableAt ℝ f t) (hg_diff : DifferentiableAt ℝ g t)
    (havg : ∀ s > 0, avg ℓ (q s) = f s) (hjump : ∀ s > 0, jump ℓ (q s) = 2 * g s)
    (hqt_cont : ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_diff1 : ∀ x > ℓ, DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ x > ℓ, DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd : ∃ M, ∀ x ≥ ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont : ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_diff : ∀ x > ℓ, DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont : ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Ici ℓ))
    (hfsw_bdd : ∃ M, ∀ x ≥ ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd : ∃ M, ∀ x ≥ ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hmom : ∀ x > ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) :
    ∀ x > ℓ,
      deriv (fun s => q s x) t +
        deriv (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y))) x =
        (deriv f t + deriv g t) * Real.exp (-(x - ℓ) / κ) := by
  let qt : ℝ → ℝ := fun x => deriv (fun s => q s x) t
  let F : ℝ → ℝ := fun y => swFlux ε (ζ t y) (q t y)
  let F' : ℝ → ℝ := deriv F
  obtain ⟨M1, hM1⟩ := hfsw_bdd
  obtain ⟨M2, hM2⟩ := hfsw'_bdd
  set M := max M1 M2
  have hF_bdd : ∀ y ≥ ℓ, |F y| ≤ M := fun y hy => le_trans (hM1 y hy) (le_max_left _ _)
  have hF'_bdd : ∀ y ≥ ℓ, |F' y| ≤ M := fun y hy => le_trans (hM2 y hy) (le_max_right _ _)
  -- Consider `w(x) = ∂_t q(t, x) + R_0 (∂_x f_sw)(x)` on `[ℓ, ∞)`
  let w : ℝ → ℝ := fun x => qt x + dirichletResolventRight ℓ κ F' x
  let w' : ℝ → ℝ := fun x => deriv qt x + deriv (dirichletResolventRight ℓ κ F') x
  have hw_cont : ContinuousOn w (Set.Ici ℓ) :=
    hqt_cont.add (continuousOn_dirichletResolventRight hκ hfsw'_cont hF'_bdd)
  have hw_ode : ∀ x > ℓ, HasDerivAt w (w' x) x ∧ HasDerivAt w' (w x / κ ^ 2) x := by
    intro x hx
    have hR1 := hasDerivAt_dirichletResolventRight hκ hx hfsw'_cont hF'_bdd
    have hR1' : HasDerivAt (dirichletResolventRight ℓ κ F')
        (deriv (dirichletResolventRight ℓ κ F') x) x := by rwa [hR1.deriv]
    have hR2 := hasDerivAt_deriv_dirichletResolventRight hκ hx hfsw'_cont hF'_bdd
    refine ⟨(hqt_diff1 x hx).hasDerivAt.add hR1', ?_⟩
    refine ((hqt_diff2 x hx).hasDerivAt.add hR2).congr_deriv ?_
    have hhm := hmom x hx
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    dsimp only [w, qt, F, F'] at hhm ⊢
    field_simp [hκ0]
    linarith
  have hw_bdd : ∃ M0, ∀ x ≥ ℓ, |w x| ≤ M0 := by
    obtain ⟨Mq, hMq⟩ := hqt_bdd
    refine ⟨Mq + M, fun x hx => ?_⟩
    calc |qt x + dirichletResolventRight ℓ κ F' x|
        ≤ |qt x| + |dirichletResolventRight ℓ κ F' x| := abs_add_le _ _
      _ ≤ Mq + M := add_le_add (hMq x hx)
          (abs_dirichletResolventRight_le hκ hx hfsw'_cont hF'_bdd)
  have huniq := helmholtz_homog_unique_right hκ hw_cont hw_ode hw_bdd
  -- Boundary value at `x = ℓ`: `w(ℓ) = ∂_t q(t, ℓ) = f'(t) + g'(t)`
  have hqt_bdy : qt ℓ = deriv f t + deriv g t := by
    have hev : (fun s => q s ℓ) =ᶠ[nhds t] (fun s => f s + g s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (trace_eq_of_avg_jump (havg s hs) (hjump s hs)).1
    exact ((hf_diff.hasDerivAt.add hg_diff.hasDerivAt).congr_of_eventuallyEq hev).deriv
  have hw_bdy : w ℓ = deriv f t + deriv g t := by
    simp only [w, dirichletResolventRight_at_boundary, add_zero, hqt_bdy]
  intro x hx
  have hcomm := dirichletResolventRight_deriv_eq_deriv_neumannResolventRight hκ hx
    hfsw_cont (fun y hy => (hfsw_diff y hy).hasDerivAt) hfsw'_cont hF_bdd hF'_bdd
  have h := huniq x (le_of_lt hx)
  rw [hw_bdy] at h
  dsimp only [w, qt, F, F'] at h hcomm
  rw [← hcomm]
  exact h

/-- Reduced momentum equation on `E_- = (-∞, -ℓ)`:
`∂_t q(t, x) + ∂_x (R_1 f_sw(t, ·))(x) = (f'(t) - g'(t)) exp((x + ℓ) / κ)` (eq. `pb1reduced0`). -/
theorem boussinesq_reduced_momentum_left
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {ζ q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_diff : DifferentiableAt ℝ f t) (hg_diff : DifferentiableAt ℝ g t)
    (havg : ∀ s > 0, avg ℓ (q s) = f s) (hjump : ∀ s > 0, jump ℓ (q s) = 2 * g s)
    (hqt_cont : ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hqt_diff1 : ∀ x < -ℓ, DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ x < -ℓ, DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd : ∃ M, ∀ x ≤ -ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont : ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff : ∀ x < -ℓ, DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont : ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Iic (-ℓ)))
    (hfsw_bdd : ∃ M, ∀ x ≤ -ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd : ∃ M, ∀ x ≤ -ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hmom : ∀ x < -ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) :
    ∀ x < -ℓ,
      deriv (fun s => q s x) t +
        deriv (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y))) x =
        (deriv f t - deriv g t) * Real.exp ((x + ℓ) / κ) := by
  let qt : ℝ → ℝ := fun x => deriv (fun s => q s x) t
  let F : ℝ → ℝ := fun y => swFlux ε (ζ t y) (q t y)
  let F' : ℝ → ℝ := deriv F
  obtain ⟨M1, hM1⟩ := hfsw_bdd
  obtain ⟨M2, hM2⟩ := hfsw'_bdd
  set M := max M1 M2
  have hF_bdd : ∀ y ≤ -ℓ, |F y| ≤ M := fun y hy => le_trans (hM1 y hy) (le_max_left _ _)
  have hF'_bdd : ∀ y ≤ -ℓ, |F' y| ≤ M := fun y hy => le_trans (hM2 y hy) (le_max_right _ _)
  let w : ℝ → ℝ := fun x => qt x + dirichletResolventLeft ℓ κ F' x
  let w' : ℝ → ℝ := fun x => deriv qt x + deriv (dirichletResolventLeft ℓ κ F') x
  have hw_cont : ContinuousOn w (Set.Iic (-ℓ)) :=
    hqt_cont.add (continuousOn_dirichletResolventLeft hκ hfsw'_cont hF'_bdd)
  have hw_ode : ∀ x < -ℓ, HasDerivAt w (w' x) x ∧ HasDerivAt w' (w x / κ ^ 2) x := by
    intro x hx
    have hR1 := hasDerivAt_dirichletResolventLeft hκ hx hfsw'_cont hF'_bdd
    have hR1' : HasDerivAt (dirichletResolventLeft ℓ κ F')
        (deriv (dirichletResolventLeft ℓ κ F') x) x := by rwa [hR1.deriv]
    have hR2 := hasDerivAt_deriv_dirichletResolventLeft hκ hx hfsw'_cont hF'_bdd
    refine ⟨(hqt_diff1 x hx).hasDerivAt.add hR1', ?_⟩
    refine ((hqt_diff2 x hx).hasDerivAt.add hR2).congr_deriv ?_
    have hhm := hmom x hx
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    dsimp only [w, qt, F, F'] at hhm ⊢
    field_simp [hκ0]
    linarith
  have hw_bdd : ∃ M0, ∀ x ≤ -ℓ, |w x| ≤ M0 := by
    obtain ⟨Mq, hMq⟩ := hqt_bdd
    refine ⟨Mq + M, fun x hx => ?_⟩
    calc |qt x + dirichletResolventLeft ℓ κ F' x|
        ≤ |qt x| + |dirichletResolventLeft ℓ κ F' x| := abs_add_le _ _
      _ ≤ Mq + M := add_le_add (hMq x hx)
          (abs_dirichletResolventLeft_le hκ hx hfsw'_cont hF'_bdd)
  have huniq := helmholtz_homog_unique_left hκ hw_cont hw_ode hw_bdd
  have hqt_bdy : qt (-ℓ) = deriv f t - deriv g t := by
    have hev : (fun s => q s (-ℓ)) =ᶠ[nhds t] (fun s => f s - g s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (trace_eq_of_avg_jump (havg s hs) (hjump s hs)).2
    exact ((hf_diff.hasDerivAt.sub hg_diff.hasDerivAt).congr_of_eventuallyEq hev).deriv
  have hw_bdy : w (-ℓ) = deriv f t - deriv g t := by
    simp only [w, dirichletResolventLeft_at_boundary, add_zero, hqt_bdy]
  intro x hx
  have hcomm := dirichletResolventLeft_deriv_eq_deriv_neumannResolventLeft hκ hx
    hfsw_cont (fun y hy => (hfsw_diff y hy).hasDerivAt) hfsw'_cont hF_bdd hF'_bdd
  have h := huniq x (le_of_lt hx)
  rw [hw_bdy] at h
  dsimp only [w, qt, F, F'] at h hcomm
  rw [← hcomm]
  exact h

/-! ### Step 2: Contact-Point Trace ODEs (Proposition 2.1, eq. `trace-equation-gen`) -/

/-- Right contact-point trace ODE at `x = ℓ` (Proposition 2.1, first equation of (2.8)). -/
theorem trace_equation_right
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {ζ q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_diff : DifferentiableAt ℝ f t) (hg_diff : DifferentiableAt ℝ g t)
    (havg : ∀ s > 0, avg ℓ (q s) = f s) (hjump : ∀ s > 0, jump ℓ (q s) = 2 * g s)
    (hq_c2 : ∀ x > ℓ, ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hζtt_cont : ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t) (Set.Ici ℓ))
    (hqt_cont : ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_diff1 : ∀ x > ℓ, DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ x > ℓ, DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd : ∃ M, ∀ x ≥ ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont : ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_diff : ∀ x > ℓ, DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont : ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Ici ℓ))
    (hfsw_bdd : ∃ M, ∀ x ≥ ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd : ∃ M, ∀ x ≥ ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hmass : ∀ s > 0, ∀ x > ℓ, deriv (fun r => ζ r x) s + deriv (fun y => q s y) x = 0)
    (hmom : ∀ x > ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) :
    deriv (fun s => deriv (fun r => tracePlus ℓ (ζ r)) s) t +
        tracePlus ℓ (ζ t) / κ ^ 2 +
        (ε / κ ^ 2) * (tracePlus ℓ (ζ t) ^ 2 / 2 +
          (f t + g t) ^ 2 / (1 + ε * tracePlus ℓ (ζ t))) =
      neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ / κ ^ 2 +
        (deriv f t + deriv g t) / κ := by
  let F : ℝ → ℝ := fun y => swFlux ε (ζ t y) (q t y)
  let ζtt : ℝ → ℝ := fun x => deriv (fun s => deriv (fun r => ζ r x) s) t
  obtain ⟨M1, hM1⟩ := hfsw_bdd
  have hred := boussinesq_reduced_momentum_right hκ ht hf_diff hg_diff havg hjump
    hqt_cont hqt_diff1 hqt_diff2 hqt_bdd hfsw_cont hfsw_diff hfsw'_cont ⟨M1, hM1⟩ hfsw'_bdd hmom
  -- Differentiate the reduced momentum equation on `E_+ = (ℓ, ∞)`
  have hident : ∀ x > ℓ,
      ζtt x + F x / κ ^ 2 =
        neumannResolventRight ℓ κ F x / κ ^ 2 +
          ((deriv f t + deriv g t) / κ) * Real.exp (-(x - ℓ) / κ) := by
    intro x hx
    -- `∂_x ∂_t q = ∂_t ∂_x q = -∂_t² ζ` via Schwarz symmetry and mass conservation
    have hschwarz := hasDerivAt_deriv_time_eq_deriv_space_time (hq_c2 x hx)
    have hdt_dxq : deriv (fun s => deriv (fun y => q s y) x) t = -ζtt x := by
      have hev : (fun s => deriv (fun y => q s y) x) =ᶠ[nhds t]
          (fun s => -deriv (fun r => ζ r x) s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        linarith [hmass s hs x hx]
      rw [Filter.EventuallyEq.deriv_eq hev, deriv.fun_neg]
    rw [hdt_dxq] at hschwarz
    have hR2 := hasDerivAt_deriv_neumannResolventRight hκ hx hfsw_cont hM1
    have hlhs := hschwarz.add hR2
    have hrhs : HasDerivAt (fun y => (deriv f t + deriv g t) * Real.exp (-(y - ℓ) / κ))
        (-((deriv f t + deriv g t) / κ) * Real.exp (-(x - ℓ) / κ)) x := by
      have h1 : HasDerivAt (fun y => -(y - ℓ) / κ) (-1 / κ) x := by
        simpa [neg_div] using ((hasDerivAt_id x).sub_const ℓ).neg.div_const κ
      refine (((Real.hasDerivAt_exp _).comp x h1).const_mul (deriv f t + deriv g t)).congr_deriv ?_
      ring
    have heq_ev : (fun y => deriv (fun s => q s y) t + deriv (neumannResolventRight ℓ κ F) y)
        =ᶠ[nhds x] (fun y => (deriv f t + deriv g t) * Real.exp (-(y - ℓ) / κ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hred y hy
    have hderiv_eq := hlhs.unique (hrhs.congr_of_eventuallyEq heq_ev)
    rw [sub_div] at hderiv_eq
    dsimp only [F] at hderiv_eq ⊢
    linarith
  -- Pass to the limit `x → ℓ⁺`
  have hcont_lhs : ContinuousWithinAt (fun x => ζtt x + F x / κ ^ 2) (Set.Ioi ℓ) ℓ :=
    ((hζtt_cont.continuousWithinAt le_rfl).add
      ((hfsw_cont.continuousWithinAt le_rfl).div_const (κ ^ 2))).mono Set.Ioi_subset_Ici_self
  have hcont_rhs : ContinuousWithinAt
      (fun x => neumannResolventRight ℓ κ F x / κ ^ 2 +
        ((deriv f t + deriv g t) / κ) * Real.exp (-(x - ℓ) / κ)) (Set.Ioi ℓ) ℓ := by
    have hR_c := (continuousOn_neumannResolventRight hκ hfsw_cont hM1).continuousWithinAt le_rfl
    have hE_c : ContinuousWithinAt (fun x => Real.exp (-(x - ℓ) / κ)) (Set.Ici ℓ) ℓ :=
      (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).neg).div_const κ)).continuousAt.continuousWithinAt
    exact ((hR_c.div_const (κ ^ 2)).add (continuousWithinAt_const.mul hE_c)).mono
      Set.Ioi_subset_Ici_self
  have hlim := tendsto_nhds_unique hcont_lhs
    (hcont_rhs.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hident x hx).symm))
  -- Substitute `F ℓ = swFlux ε (ζ t ℓ) (f t + g t)` and `exp 0 = 1`
  have hq_bdy : q t ℓ = f t + g t := (trace_eq_of_avg_jump (havg t ht) (hjump t ht)).1
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one] at hlim
  simp only [tracePlus_apply]
  dsimp only [ζtt, F] at hlim
  rw [swFlux_apply, hq_bdy] at hlim
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  field_simp [hκ0] at hlim ⊢
  linarith

/-- Left contact-point trace ODE at `x = -ℓ` (Proposition 2.1, second equation of (2.8)). -/
theorem trace_equation_left
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {ζ q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_diff : DifferentiableAt ℝ f t) (hg_diff : DifferentiableAt ℝ g t)
    (havg : ∀ s > 0, avg ℓ (q s) = f s) (hjump : ∀ s > 0, jump ℓ (q s) = 2 * g s)
    (hq_c2 : ∀ x < -ℓ, ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hζtt_cont : ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t)
      (Set.Iic (-ℓ)))
    (hqt_cont : ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hqt_diff1 : ∀ x < -ℓ, DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ x < -ℓ, DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd : ∃ M, ∀ x ≤ -ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont : ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff : ∀ x < -ℓ, DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont : ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Iic (-ℓ)))
    (hfsw_bdd : ∃ M, ∀ x ≤ -ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd : ∃ M, ∀ x ≤ -ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hmass : ∀ s > 0, ∀ x < -ℓ, deriv (fun r => ζ r x) s + deriv (fun y => q s y) x = 0)
    (hmom : ∀ x < -ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) :
    deriv (fun s => deriv (fun r => traceMinus ℓ (ζ r)) s) t +
        traceMinus ℓ (ζ t) / κ ^ 2 +
        (ε / κ ^ 2) * (traceMinus ℓ (ζ t) ^ 2 / 2 +
          (f t - g t) ^ 2 / (1 + ε * traceMinus ℓ (ζ t))) =
      neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ) / κ ^ 2 -
        (deriv f t - deriv g t) / κ := by
  let F : ℝ → ℝ := fun y => swFlux ε (ζ t y) (q t y)
  let ζtt : ℝ → ℝ := fun x => deriv (fun s => deriv (fun r => ζ r x) s) t
  obtain ⟨M1, hM1⟩ := hfsw_bdd
  have hred := boussinesq_reduced_momentum_left hκ ht hf_diff hg_diff havg hjump
    hqt_cont hqt_diff1 hqt_diff2 hqt_bdd hfsw_cont hfsw_diff hfsw'_cont ⟨M1, hM1⟩ hfsw'_bdd hmom
  have hident : ∀ x < -ℓ,
      ζtt x + F x / κ ^ 2 =
        neumannResolventLeft ℓ κ F x / κ ^ 2 -
          ((deriv f t - deriv g t) / κ) * Real.exp ((x + ℓ) / κ) := by
    intro x hx
    have hschwarz := hasDerivAt_deriv_time_eq_deriv_space_time (hq_c2 x hx)
    have hdt_dxq : deriv (fun s => deriv (fun y => q s y) x) t = -ζtt x := by
      have hev : (fun s => deriv (fun y => q s y) x) =ᶠ[nhds t]
          (fun s => -deriv (fun r => ζ r x) s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        linarith [hmass s hs x hx]
      rw [Filter.EventuallyEq.deriv_eq hev, deriv.fun_neg]
    rw [hdt_dxq] at hschwarz
    have hR2 := hasDerivAt_deriv_neumannResolventLeft hκ hx hfsw_cont hM1
    have hlhs := hschwarz.add hR2
    have hrhs : HasDerivAt (fun y => (deriv f t - deriv g t) * Real.exp ((y + ℓ) / κ))
        (((deriv f t - deriv g t) / κ) * Real.exp ((x + ℓ) / κ)) x := by
      have h1 : HasDerivAt (fun y => (y + ℓ) / κ) (1 / κ) x := by
        simpa using ((hasDerivAt_id x).add_const ℓ).div_const κ
      refine (((Real.hasDerivAt_exp _).comp x h1).const_mul (deriv f t - deriv g t)).congr_deriv ?_
      ring
    have heq_ev : (fun y => deriv (fun s => q s y) t + deriv (neumannResolventLeft ℓ κ F) y)
        =ᶠ[nhds x] (fun y => (deriv f t - deriv g t) * Real.exp ((y + ℓ) / κ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact hred y hy
    have hderiv_eq := hlhs.unique (hrhs.congr_of_eventuallyEq heq_ev)
    rw [sub_div] at hderiv_eq
    dsimp only [F] at hderiv_eq ⊢
    linarith
  have hcont_lhs : ContinuousWithinAt (fun x => ζtt x + F x / κ ^ 2) (Set.Iio (-ℓ)) (-ℓ) :=
    ((hζtt_cont.continuousWithinAt le_rfl).add
      ((hfsw_cont.continuousWithinAt le_rfl).div_const (κ ^ 2))).mono Set.Iio_subset_Iic_self
  have hcont_rhs : ContinuousWithinAt
      (fun x => neumannResolventLeft ℓ κ F x / κ ^ 2 -
        ((deriv f t - deriv g t) / κ) * Real.exp ((x + ℓ) / κ)) (Set.Iio (-ℓ)) (-ℓ) := by
    have hR_c := (continuousOn_neumannResolventLeft hκ hfsw_cont hM1).continuousWithinAt le_rfl
    have hE_c : ContinuousWithinAt (fun x => Real.exp ((x + ℓ) / κ)) (Set.Iic (-ℓ)) (-ℓ) :=
      (Real.continuous_exp.comp
        ((continuous_id.add continuous_const).div_const κ)).continuousAt.continuousWithinAt
    exact ((hR_c.div_const (κ ^ 2)).sub (continuousWithinAt_const.mul hE_c)).mono
      Set.Iio_subset_Iic_self
  have hlim := tendsto_nhds_unique hcont_lhs
    (hcont_rhs.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hident x hx).symm))
  have hq_bdy : q t (-ℓ) = f t - g t := (trace_eq_of_avg_jump (havg t ht) (hjump t ht)).2
  simp only [neg_add_cancel, zero_div, Real.exp_zero, mul_one] at hlim
  simp only [traceMinus_apply]
  dsimp only [ζtt, F] at hlim
  rw [swFlux_apply, hq_bdy] at hlim
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  field_simp [hκ0] at hlim ⊢
  linarith

/-- **Proposition 2.1** (`prop1`, Section 2.2, eq. `trace-equation-gen`): If `(ζ, q)` is a smooth
bounded solution on `E = (-∞, -ℓ) ∪ (ℓ, ∞)` to the Boussinesq-Abbott equations (2.6) with
transmission conditions `⟨q⟩ = f` and `⟦q⟧ = 2 g` (2.7), then the contact-point surface traces
`ζ_+ = ζ|_{x=ℓ}` and `ζ_- = ζ|_{x=-ℓ}` satisfy the pair of second-order ODEs (2.8). -/
theorem proposition_trace_equations
    {ℓ κ ε t : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (ht : 0 < t)
    {ζ q : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_diff : DifferentiableAt ℝ f t) (hg_diff : DifferentiableAt ℝ g t)
    (havg : ∀ s > 0, avg ℓ (q s) = f s) (hjump : ∀ s > 0, jump ℓ (q s) = 2 * g s)
    (hq_c2 : ∀ x ∈ exteriorDomain ℓ, ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hζtt_cont_r : ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t)
      (Set.Ici ℓ))
    (hζtt_cont_l : ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t)
      (Set.Iic (-ℓ)))
    (hqt_cont_r : ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_cont_l : ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hqt_diff1 : ∀ x ∈ exteriorDomain ℓ, DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd_r : ∃ M, ∀ x ≥ ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hqt_bdd_l : ∃ M, ∀ x ≤ -ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont_r : ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_cont_l : ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff : ∀ x ∈ exteriorDomain ℓ, DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont_r : ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Ici ℓ))
    (hfsw'_cont_l : ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Iic (-ℓ)))
    (hfsw_bdd_r : ∃ M, ∀ x ≥ ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw_bdd_l : ∃ M, ∀ x ≤ -ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd_r : ∃ M, ∀ x ≥ ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hfsw'_bdd_l : ∃ M, ∀ x ≤ -ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hmass : ∀ s > 0, ∀ x ∈ exteriorDomain ℓ,
      deriv (fun r => ζ r x) s + deriv (fun y => q s y) x = 0)
    (hmom : ∀ x ∈ exteriorDomain ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) :
    (deriv (fun s => deriv (fun r => tracePlus ℓ (ζ r)) s) t +
        tracePlus ℓ (ζ t) / κ ^ 2 +
        (ε / κ ^ 2) * (tracePlus ℓ (ζ t) ^ 2 / 2 +
          (f t + g t) ^ 2 / (1 + ε * tracePlus ℓ (ζ t))) =
      tracePlus ℓ (neumannResolvent ℓ κ (fun y => swFlux ε (ζ t y) (q t y))) / κ ^ 2 +
        (deriv f t + deriv g t) / κ) ∧
    (deriv (fun s => deriv (fun r => traceMinus ℓ (ζ r)) s) t +
        traceMinus ℓ (ζ t) / κ ^ 2 +
        (ε / κ ^ 2) * (traceMinus ℓ (ζ t) ^ 2 / 2 +
          (f t - g t) ^ 2 / (1 + ε * traceMinus ℓ (ζ t))) =
      traceMinus ℓ (neumannResolvent ℓ κ (fun y => swFlux ε (ζ t y) (q t y))) / κ ^ 2 -
        (deriv f t - deriv g t) / κ) := by
  have hr := trace_equation_right hκ ht hf_diff hg_diff havg hjump
    (fun x hx => hq_c2 x (mem_exteriorDomain.mpr (Or.inr hx))) hζtt_cont_r hqt_cont_r
    (fun x hx => hqt_diff1 x (mem_exteriorDomain.mpr (Or.inr hx)))
    (fun x hx => hqt_diff2 x (mem_exteriorDomain.mpr (Or.inr hx))) hqt_bdd_r
    hfsw_cont_r (fun x hx => hfsw_diff x (mem_exteriorDomain.mpr (Or.inr hx)))
    hfsw'_cont_r hfsw_bdd_r hfsw'_bdd_r
    (fun s hs x hx => hmass s hs x (mem_exteriorDomain.mpr (Or.inr hx)))
    (fun x hx => hmom x (mem_exteriorDomain.mpr (Or.inr hx)))
  have hl := trace_equation_left hκ ht hf_diff hg_diff havg hjump
    (fun x hx => hq_c2 x (mem_exteriorDomain.mpr (Or.inl hx))) hζtt_cont_l hqt_cont_l
    (fun x hx => hqt_diff1 x (mem_exteriorDomain.mpr (Or.inl hx)))
    (fun x hx => hqt_diff2 x (mem_exteriorDomain.mpr (Or.inl hx))) hqt_bdd_l
    hfsw_cont_l (fun x hx => hfsw_diff x (mem_exteriorDomain.mpr (Or.inl hx)))
    hfsw'_cont_l hfsw_bdd_l hfsw'_bdd_l
    (fun s hs x hx => hmass s hs x (mem_exteriorDomain.mpr (Or.inl hx)))
    (fun x hx => hmom x (mem_exteriorDomain.mpr (Or.inl hx)))
  refine ⟨?_, ?_⟩
  · simpa only [tracePlus_apply, neumannResolvent_eq_right hℓ le_rfl] using hr
  · simpa only [traceMinus_apply, neumannResolvent_eq_left hℓ le_rfl] using hl

/-! ### Non-Vacuity Witness for Proposition 2.1 -/

/-- Non-vacuity of Proposition 2.1: the linear dispersive standing wave
`ζ(t, x) = cos x cos(ω t)`, `q(t, x) = ω sin x sin(ω t)` with `ℓ = 1`, `κ = 1`, `ε = 0`,
`ω = 1 / √2` (satisfying the Boussinesq dispersion relation `ω² = 1 / (1 + κ²) = 1 / 2`)
satisfies all hypotheses of `proposition_trace_equations` at `t = 1` with non-zero traces
`ζ_+(1) ≠ 0`, `ζ_-(1) ≠ 0`, and non-zero discharge jump `g(1) ≠ 0`. -/
theorem trace_equations_nonvacuous :
    ∃ (ζ q : ℝ → ℝ → ℝ) (f g : ℝ → ℝ),
      tracePlus 1 (ζ 1) ≠ 0 ∧ traceMinus 1 (ζ 1) ≠ 0 ∧ g 1 ≠ 0 ∧
      (deriv (fun s => deriv (fun r => tracePlus 1 (ζ r)) s) 1 + tracePlus 1 (ζ 1) =
        tracePlus 1 (neumannResolvent 1 1 (fun y => swFlux 0 (ζ 1 y) (q 1 y))) +
          (deriv f 1 + deriv g 1)) ∧
      (deriv (fun s => deriv (fun r => traceMinus 1 (ζ r)) s) 1 + traceMinus 1 (ζ 1) =
        traceMinus 1 (neumannResolvent 1 1 (fun y => swFlux 0 (ζ 1 y) (q 1 y))) -
          (deriv f 1 - deriv g 1)) := by
  let ω : ℝ := 1 / Real.sqrt 2
  have hω_sq : ω ^ 2 = 1 / 2 := by
    dsimp only [ω]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hω_pos : 0 < ω := by positivity
  let ζ : ℝ → ℝ → ℝ := fun t x => Real.cos x * Real.cos (ω * t)
  let q : ℝ → ℝ → ℝ := fun t x => ω * Real.sin x * Real.sin (ω * t)
  let f : ℝ → ℝ := fun _ => 0
  let g : ℝ → ℝ := fun t => ω * Real.sin 1 * Real.sin (ω * t)
  -- Closed-form partial derivatives
  have hd_ζt : ∀ s x, HasDerivAt (fun r => ζ r x) (-ω * Real.cos x * Real.sin (ω * s)) s := by
    intro s x
    have h1 : HasDerivAt (fun r => Real.cos (ω * r)) (-Real.sin (ω * s) * ω) s :=
      (Real.hasDerivAt_cos (ω * s)).comp s (by simpa using (hasDerivAt_id s).const_mul ω)
    exact (h1.const_mul (Real.cos x)).congr_deriv (by ring)
  have hd_ζtt : ∀ s x, HasDerivAt (fun r => deriv (fun r' => ζ r' x) r)
      (-ω ^ 2 * Real.cos x * Real.cos (ω * s)) s := by
    intro s x
    have hfun : (fun r => deriv (fun r' => ζ r' x) r) =
        (fun r => -ω * Real.cos x * Real.sin (ω * r)) := funext fun r => (hd_ζt r x).deriv
    rw [hfun]
    have h1 : HasDerivAt (fun r => Real.sin (ω * r)) (Real.cos (ω * s) * ω) s :=
      (Real.hasDerivAt_sin (ω * s)).comp s (by simpa using (hasDerivAt_id s).const_mul ω)
    exact (h1.const_mul (-ω * Real.cos x)).congr_deriv (by ring)
  have hd_qx : ∀ s x, HasDerivAt (fun y => q s y) (ω * Real.cos x * Real.sin (ω * s)) x := by
    intro s x
    exact (((Real.hasDerivAt_sin x).const_mul ω).mul_const (Real.sin (ω * s))).congr_deriv (by ring)
  have hd_qt : ∀ s x, HasDerivAt (fun r => q r x) (ω ^ 2 * Real.sin x * Real.cos (ω * s)) s := by
    intro s x
    have h1 : HasDerivAt (fun r => Real.sin (ω * r)) (Real.cos (ω * s) * ω) s :=
      (Real.hasDerivAt_sin (ω * s)).comp s (by simpa using (hasDerivAt_id s).const_mul ω)
    exact (h1.const_mul (ω * Real.sin x)).congr_deriv (by ring)
  have hqt_eq : (fun x => deriv (fun s => q s x) 1) =
      (fun x => ω ^ 2 * Real.sin x * Real.cos (ω * 1)) := funext fun x => (hd_qt 1 x).deriv
  have hd_qtx : ∀ x, HasDerivAt (fun y => deriv (fun s => q s y) 1)
      (ω ^ 2 * Real.cos x * Real.cos (ω * 1)) x := by
    intro x; rw [hqt_eq]
    exact (((Real.hasDerivAt_sin x).const_mul (ω ^ 2)).mul_const (Real.cos (ω * 1))).congr_deriv
      (by ring)
  have hqtx_eq : deriv (fun y => deriv (fun s => q s y) 1) =
      (fun x => ω ^ 2 * Real.cos x * Real.cos (ω * 1)) := funext fun x => (hd_qtx x).deriv
  have hd_qtxx : ∀ x, HasDerivAt (deriv (fun y => deriv (fun s => q s y) 1))
      (-ω ^ 2 * Real.sin x * Real.cos (ω * 1)) x := by
    intro x; rw [hqtx_eq]
    exact (((Real.hasDerivAt_cos x).const_mul (ω ^ 2)).mul_const (Real.cos (ω * 1))).congr_deriv
      (by ring)
  have hfsw_eq : (fun y => swFlux 0 (ζ 1 y) (q 1 y)) =
      (fun y => Real.cos y * Real.cos (ω * 1)) := by
    ext y; simp [ζ]
  have hd_fsw : ∀ x, HasDerivAt (fun y => swFlux 0 (ζ 1 y) (q 1 y))
      (-Real.sin x * Real.cos (ω * 1)) x := by
    intro x; rw [hfsw_eq]
    exact ((Real.hasDerivAt_cos x).mul_const (Real.cos (ω * 1))).congr_deriv (by ring)
  have hfsw'_eq : deriv (fun y => swFlux 0 (ζ 1 y) (q 1 y)) =
      (fun y => -Real.sin y * Real.cos (ω * 1)) := funext fun y => (hd_fsw y).deriv
  have hζtt_eq : (fun x => deriv (fun s => deriv (fun r => ζ r x) s) 1) =
      (fun x => -ω ^ 2 * Real.cos x * Real.cos (ω * 1)) := funext fun x => (hd_ζtt 1 x).deriv
  -- Verify Proposition 2.1 hypotheses
  have hprop := proposition_trace_equations (ℓ := 1) (κ := 1) (ε := 0) (t := 1)
    zero_lt_one zero_lt_one zero_lt_one (ζ := ζ) (q := q) (f := f) (g := g)
    (differentiableAt_const 0)
    (((Real.hasDerivAt_sin (ω * 1)).comp 1
      (by simpa using (hasDerivAt_id 1).const_mul ω)).const_mul (ω * Real.sin 1)).differentiableAt
    (fun s _ => by simp [avg_apply, q, f, Real.sin_neg])
    (fun s _ => by simp [jump_apply, q, g, Real.sin_neg]; ring)
    (fun x _ => by
      have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ => ω * Real.sin p.2 * Real.sin (ω * p.1)) :=
        (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).mul
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
      exact hc.contDiffAt)
    (by rw [hζtt_eq]
        exact ((continuous_const.mul Real.continuous_cos).mul continuous_const).continuousOn)
    (by rw [hζtt_eq]
        exact ((continuous_const.mul Real.continuous_cos).mul continuous_const).continuousOn)
    (by rw [hqt_eq]
        exact ((continuous_const.mul Real.continuous_sin).mul continuous_const).continuousOn)
    (by rw [hqt_eq]
        exact ((continuous_const.mul Real.continuous_sin).mul continuous_const).continuousOn)
    (fun x _ => (hd_qtx x).differentiableAt)
    (fun x _ => (hd_qtxx x).differentiableAt)
    ⟨1, fun x _ => by
      rw [(hd_qt 1 x).deriv, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ω), hω_sq]
      calc (1 / 2 : ℝ) * |Real.sin x| * |Real.cos (ω * 1)|
          ≤ (1 / 2) * 1 * 1 := by gcongr <;> [exact Real.abs_sin_le_one x;
            exact Real.abs_cos_le_one _]
        _ ≤ 1 := by norm_num⟩
    ⟨1, fun x _ => by
      rw [(hd_qt 1 x).deriv, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ω), hω_sq]
      calc (1 / 2 : ℝ) * |Real.sin x| * |Real.cos (ω * 1)|
          ≤ (1 / 2) * 1 * 1 := by gcongr <;> [exact Real.abs_sin_le_one x;
            exact Real.abs_cos_le_one _]
        _ ≤ 1 := by norm_num⟩
    (by rw [hfsw_eq]; exact (Real.continuous_cos.mul continuous_const).continuousOn)
    (by rw [hfsw_eq]; exact (Real.continuous_cos.mul continuous_const).continuousOn)
    (fun x _ => (hd_fsw x).differentiableAt)
    (by rw [hfsw'_eq]; exact (Real.continuous_sin.neg.mul continuous_const).continuousOn)
    (by rw [hfsw'_eq]; exact (Real.continuous_sin.neg.mul continuous_const).continuousOn)
    ⟨1, fun x _ => by
      simp only [swFlux_zero_eps, ζ, abs_mul]
      calc |Real.cos x| * |Real.cos (ω * 1)| ≤ 1 * 1 :=
            mul_le_mul (Real.abs_cos_le_one x) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
    ⟨1, fun x _ => by
      simp only [swFlux_zero_eps, ζ, abs_mul]
      calc |Real.cos x| * |Real.cos (ω * 1)| ≤ 1 * 1 :=
            mul_le_mul (Real.abs_cos_le_one x) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
    ⟨1, fun x _ => by
      rw [hfsw'_eq, abs_mul, abs_neg]
      calc |Real.sin x| * |Real.cos (ω * 1)| ≤ 1 * 1 :=
            mul_le_mul (Real.abs_sin_le_one x) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
    ⟨1, fun x _ => by
      rw [hfsw'_eq, abs_mul, abs_neg]
      calc |Real.sin x| * |Real.cos (ω * 1)| ≤ 1 * 1 :=
            mul_le_mul (Real.abs_sin_le_one x) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
    (fun s _ x _ => by rw [(hd_ζt s x).deriv, (hd_qx s x).deriv]; ring)
    (fun x _ => by
      rw [(hd_qt 1 x).deriv, (hd_qtxx x).deriv, (hd_fsw x).deriv]
      linear_combination (2 * Real.sin x * Real.cos (ω * 1)) * hω_sq)
  -- Non-degeneracy: `0 < 1 < π / 2` and `0 < ω < π / 2`
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1_lt : (1 : ℝ) < Real.pi / 2 := by linarith
  have hω_lt1 : ω < 1 := by
    dsimp only [ω]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h1 : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    simpa using h1
  have hcos1 : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1_lt⟩
  have hcosω : 0 < Real.cos (ω * 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)
  have hsinω : 0 < Real.sin (ω * 1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨ζ, q, f, g, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tracePlus_apply, ζ]
    exact ne_of_gt (mul_pos hcos1 hcosω)
  · simp only [traceMinus_apply, ζ, Real.cos_neg]
    exact ne_of_gt (mul_pos hcos1 hcosω)
  · dsimp only [g]
    exact ne_of_gt (mul_pos (mul_pos hω_pos hsin1) hsinω)
  · simpa using hprop.1
  · simpa using hprop.2

end Papers.arxiv_2307_01749

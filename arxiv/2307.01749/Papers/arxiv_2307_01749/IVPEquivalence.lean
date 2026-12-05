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

public import Papers.arxiv_2307_01749.AugmentedSystem
public import Papers.arxiv_2307_01749.TraceEquations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transformation into an Initial Value Problem (Proposition 2.2)

Formalization of Proposition 2.2 (`propIVP`, Section 2.4, eqs. (2.15)-(2.18)) of Beck, Lannes, and
Weynans, showing the equivalence between the augmented wave-structure transmission problem
(2.11)-(2.13) and the nonlocal initial value problem (2.15)-(2.16), the exact coincidence
`ζ|_{x=±ℓ} = ζ̲_±` under the initial compatibility conditions (2.17)-(2.18) via Proposition 2.1
(`proposition_trace_equations`) and Grönwall ODE uniqueness, and the specialization to the
half-line wave generation problem (Section 4.1).

## Main declarations

- `propIVP_forward_right`, `propIVP_forward_left`, `propIVP_forward`: direct implication of
  Proposition 2.2 (augmented transmission problem implies nonlocal IVP).
- `propIVP_converse_momentum_right`, `propIVP_converse_momentum_left`,
  `propIVP_converse_transmission`, `propIVP_converse`: converse implication under the discharge
  compatibility conditions (2.17).
- `secondOrderTraceODE_unique`: Grönwall uniqueness on `[0, T]` for the scalar second-order
  contact-point trace ODE with derivatives on `(0, T)` and positive water depth.
- `propIVP_trace_coincidence_of_transmission`, `propIVP_trace_coincidence`: exact trace
  coincidence `ζ(t, ±ℓ) = ζ̲_±(t)` and `∂_t ζ(t, ±ℓ) = ζ̲_±'(t)` for all `t ≥ 0` under
  (2.17)-(2.18), wired directly through `proposition_trace_equations` and
  `secondOrderTraceODE_unique`.
- `waveGeneration_ivp_forward`, `waveGeneration_ivp_converse`: specialization to the half-line
  wave generation IBVP (Section 4.1, eqs. (4.1)-(4.5)).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

open Set Filter

private theorem hasDerivAt_fin7_coord {Θ : ℝ → Fin 7 → ℝ} {v : Fin 7 → ℝ} {t : ℝ}
    (h : HasDerivAt Θ v t) (i : Fin 7) :
    HasDerivAt (fun s => Θ s i) (v i) t := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i).hasFDerivAt.comp_hasDerivAt t h

/-! ### Part 1: Direct Implication (Augmented Transmission Problem → Nonlocal IVP) -/

/-- Direct implication of Proposition 2.2 on `E_+ = (ℓ, ∞)`: a regular solution of the augmented
transmission problem satisfies `∂_t q + ∂_x (R_1 f_sw) = S_+ exp(-(x - ℓ) / κ)`. -/
theorem propIVP_forward_right
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hΘ_diff : HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (havg : ∀ s > 0, avg ℓ (q s) = Θ s 0)
    (hjump : ∀ s > 0, jump ℓ (q s) = -2 * ℓ * Θ s 1)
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
        sourceTermPlus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
          (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
          (F_ext t) * Real.exp (-(x - ℓ) / κ) := by
  let g : ℝ → ℝ := fun s => -ℓ * Θ s 1
  have hΘ0 := hasDerivAt_fin7_coord hΘ_diff 0
  have hΘ1 := hasDerivAt_fin7_coord hΘ_diff 1
  have hg_has := hΘ1.const_mul (-ℓ)
  have hjump' : ∀ s > 0, jump ℓ (q s) = 2 * g s := by
    intro s hs
    rw [hjump s hs]
    dsimp only [g]
    ring
  have hred := boussinesq_reduced_momentum_right hκ ht hΘ0.differentiableAt hg_has.differentiableAt
    havg hjump' hqt_cont hqt_diff1 hqt_diff2 hqt_bdd hfsw_cont hfsw_diff hfsw'_cont hfsw_bdd
    hfsw'_bdd hmom
  intro x hx
  rw [hred x hx, hΘ0.deriv, hg_has.deriv, sourceTermPlus_def]
  ring

/-- Direct implication of Proposition 2.2 on `E_- = (-∞, -ℓ)`: a regular solution of the augmented
transmission problem satisfies `∂_t q + ∂_x (R_1 f_sw) = S_- exp((x + ℓ) / κ)`. -/
theorem propIVP_forward_left
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hΘ_diff : HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (havg : ∀ s > 0, avg ℓ (q s) = Θ s 0)
    (hjump : ∀ s > 0, jump ℓ (q s) = -2 * ℓ * Θ s 1)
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
        sourceTermMinus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
          (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
          (F_ext t) * Real.exp ((x + ℓ) / κ) := by
  let g : ℝ → ℝ := fun s => -ℓ * Θ s 1
  have hΘ0 := hasDerivAt_fin7_coord hΘ_diff 0
  have hΘ1 := hasDerivAt_fin7_coord hΘ_diff 1
  have hg_has := hΘ1.const_mul (-ℓ)
  have hjump' : ∀ s > 0, jump ℓ (q s) = 2 * g s := by
    intro s hs
    rw [hjump s hs]
    dsimp only [g]
    ring
  have hred := boussinesq_reduced_momentum_left hκ ht hΘ0.differentiableAt hg_has.differentiableAt
    havg hjump' hqt_cont hqt_diff1 hqt_diff2 hqt_bdd hfsw_cont hfsw_diff hfsw'_cont hfsw_bdd
    hfsw'_bdd hmom
  intro x hx
  rw [hred x hx, hΘ0.deriv, hg_has.deriv, sourceTermMinus_def]
  ring

/-- Combined direct implication of **Proposition 2.2** (`propIVP`, Section 2.4): a regular solution
of the augmented transmission problem on `E = E_- ∪ E_+` solves the nonlocal IVP (2.15) on both
connected components `E_+` and `E_-`. -/
theorem propIVP_forward
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hΘ_diff : HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (havg : ∀ s > 0, avg ℓ (q s) = Θ s 0)
    (hjump : ∀ s > 0, jump ℓ (q s) = -2 * ℓ * Θ s 1)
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
    (hmom : ∀ x ∈ exteriorDomain ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) :
    (∀ x > ℓ,
      deriv (fun s => q s x) t +
        deriv (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y))) x =
        sourceTermPlus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
          (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
          (F_ext t) * Real.exp (-(x - ℓ) / κ)) ∧
    (∀ x < -ℓ,
      deriv (fun s => q s x) t +
        deriv (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y))) x =
        sourceTermMinus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
          (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
          (F_ext t) * Real.exp ((x + ℓ) / κ)) :=
  ⟨propIVP_forward_right hκ ht hΘ_diff havg hjump hqt_cont_r
      (fun x hx => hqt_diff1 x (mem_exteriorDomain.mpr (Or.inr hx)))
      (fun x hx => hqt_diff2 x (mem_exteriorDomain.mpr (Or.inr hx)))
      hqt_bdd_r hfsw_cont_r
      (fun x hx => hfsw_diff x (mem_exteriorDomain.mpr (Or.inr hx)))
      hfsw'_cont_r hfsw_bdd_r hfsw'_bdd_r
      (fun x hx => hmom x (mem_exteriorDomain.mpr (Or.inr hx))),
    propIVP_forward_left hκ ht hΘ_diff havg hjump hqt_cont_l
      (fun x hx => hqt_diff1 x (mem_exteriorDomain.mpr (Or.inl hx)))
      (fun x hx => hqt_diff2 x (mem_exteriorDomain.mpr (Or.inl hx)))
      hqt_bdd_l hfsw_cont_l
      (fun x hx => hfsw_diff x (mem_exteriorDomain.mpr (Or.inl hx)))
      hfsw'_cont_l hfsw_bdd_l hfsw'_bdd_l
      (fun x hx => hmom x (mem_exteriorDomain.mpr (Or.inl hx)))⟩

/-! ### Part 2: Converse Implication (Nonlocal IVP + Compatibility (2.17) → Transmission Problem) -/

/-- Applying `1 - κ² ∂_x²` to the right-exterior nonlocal momentum equation
`∂_t q + ∂_x (R_1 f_sw) = S exp(-(x - ℓ) / κ)` recovers the Boussinesq-Abbott momentum equation
`(1 - κ² ∂_x²) ∂_t q + ∂_x f_sw = 0` on `E_+ = (ℓ, ∞)`. -/
theorem propIVP_converse_momentum_right
    {ℓ κ S x : ℝ} (hκ : 0 < κ) (hx : ℓ < x)
    {qt F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici ℓ))
    (hF_diff : DifferentiableAt ℝ F x)
    (hF_bdd : ∃ M, ∀ y ≥ ℓ, |F y| ≤ M)
    (hivp : ∀ y > ℓ, qt y + deriv (neumannResolventRight ℓ κ F) y =
      S * Real.exp (-(y - ℓ) / κ)) :
    qt x - κ ^ 2 * deriv (deriv qt) x + deriv F x = 0 := by
  obtain ⟨M, hM⟩ := hF_bdd
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hderiv1 : ∀ y > ℓ, deriv qt y =
      -(S / κ) * Real.exp (-(y - ℓ) / κ) - (neumannResolventRight ℓ κ F y - F y) / κ ^ 2 := by
    intro y hy
    have hqt_y : qt =ᶠ[nhds y] fun z =>
        S * Real.exp (-(z - ℓ) / κ) - deriv (neumannResolventRight ℓ κ F) z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      linarith [hivp z hz]
    have hexp : HasDerivAt (fun z => S * Real.exp (-(z - ℓ) / κ))
        (-(S / κ) * Real.exp (-(y - ℓ) / κ)) y := by
      have h1 : HasDerivAt (fun z => -(z - ℓ) / κ) (-1 / κ) y := by
        simpa [neg_div] using ((hasDerivAt_id y).sub_const ℓ).neg.div_const κ
      refine (((Real.hasDerivAt_exp _).comp y h1).const_mul S).congr_deriv ?_
      ring
    have hR2 := hasDerivAt_deriv_neumannResolventRight hκ hy hF_cont hM
    exact ((hexp.sub hR2).congr_of_eventuallyEq hqt_y).deriv
  have hderiv1_ev : deriv qt =ᶠ[nhds x] fun y =>
      -(S / κ) * Real.exp (-(y - ℓ) / κ) - (neumannResolventRight ℓ κ F y - F y) / κ ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hderiv1 y hy
  have hexp2 : HasDerivAt (fun z => -(S / κ) * Real.exp (-(z - ℓ) / κ))
      ((S / κ ^ 2) * Real.exp (-(x - ℓ) / κ)) x := by
    have h1 : HasDerivAt (fun z => -(z - ℓ) / κ) (-1 / κ) x := by
      simpa [neg_div] using ((hasDerivAt_id x).sub_const ℓ).neg.div_const κ
    refine (((Real.hasDerivAt_exp _).comp x h1).const_mul (-(S / κ))).congr_deriv ?_
    ring
  have hR1 := hasDerivAt_neumannResolventRight hκ hx hF_cont hM
  have hR1' : HasDerivAt (neumannResolventRight ℓ κ F)
      (deriv (neumannResolventRight ℓ κ F) x) x := by
    rwa [hR1.deriv]
  have hsub : HasDerivAt (fun y => (neumannResolventRight ℓ κ F y - F y) / κ ^ 2)
      ((deriv (neumannResolventRight ℓ κ F) x - deriv F x) / κ ^ 2) x :=
    (hR1'.sub hF_diff.hasDerivAt).div_const (κ ^ 2)
  have hqt'' : deriv (deriv qt) x =
      (S / κ ^ 2) * Real.exp (-(x - ℓ) / κ) -
        (deriv (neumannResolventRight ℓ κ F) x - deriv F x) / κ ^ 2 :=
    ((hexp2.sub hsub).congr_of_eventuallyEq hderiv1_ev).deriv
  rw [hqt'']
  have hx_eq := hivp x hx
  rw [neg_div] at hx_eq
  field_simp [hκ0]
  linarith

/-- Applying `1 - κ² ∂_x²` to the left-exterior nonlocal momentum equation
`∂_t q + ∂_x (R_1 f_sw) = S exp((x + ℓ) / κ)` recovers the Boussinesq-Abbott momentum equation
`(1 - κ² ∂_x²) ∂_t q + ∂_x f_sw = 0` on `E_- = (-∞, -ℓ)`. -/
theorem propIVP_converse_momentum_left
    {ℓ κ S x : ℝ} (hκ : 0 < κ) (hx : x < -ℓ)
    {qt F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Iic (-ℓ)))
    (hF_diff : DifferentiableAt ℝ F x)
    (hF_bdd : ∃ M, ∀ y ≤ -ℓ, |F y| ≤ M)
    (hivp : ∀ y < -ℓ, qt y + deriv (neumannResolventLeft ℓ κ F) y =
      S * Real.exp ((y + ℓ) / κ)) :
    qt x - κ ^ 2 * deriv (deriv qt) x + deriv F x = 0 := by
  obtain ⟨M, hM⟩ := hF_bdd
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hderiv1 : ∀ y < -ℓ, deriv qt y =
      (S / κ) * Real.exp ((y + ℓ) / κ) - (neumannResolventLeft ℓ κ F y - F y) / κ ^ 2 := by
    intro y hy
    have hqt_y : qt =ᶠ[nhds y] fun z =>
        S * Real.exp ((z + ℓ) / κ) - deriv (neumannResolventLeft ℓ κ F) z := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      linarith [hivp z hz]
    have hexp : HasDerivAt (fun z => S * Real.exp ((z + ℓ) / κ))
        ((S / κ) * Real.exp ((y + ℓ) / κ)) y := by
      have h1 : HasDerivAt (fun z => (z + ℓ) / κ) (1 / κ) y := by
        simpa using ((hasDerivAt_id y).add_const ℓ).div_const κ
      refine (((Real.hasDerivAt_exp _).comp y h1).const_mul S).congr_deriv ?_
      ring
    have hR2 := hasDerivAt_deriv_neumannResolventLeft hκ hy hF_cont hM
    exact ((hexp.sub hR2).congr_of_eventuallyEq hqt_y).deriv
  have hderiv1_ev : deriv qt =ᶠ[nhds x] fun y =>
      (S / κ) * Real.exp ((y + ℓ) / κ) - (neumannResolventLeft ℓ κ F y - F y) / κ ^ 2 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hderiv1 y hy
  have hexp2 : HasDerivAt (fun z => (S / κ) * Real.exp ((z + ℓ) / κ))
      ((S / κ ^ 2) * Real.exp ((x + ℓ) / κ)) x := by
    have h1 : HasDerivAt (fun z => (z + ℓ) / κ) (1 / κ) x := by
      simpa using ((hasDerivAt_id x).add_const ℓ).div_const κ
    refine (((Real.hasDerivAt_exp _).comp x h1).const_mul (S / κ)).congr_deriv ?_
    ring
  have hR1 := hasDerivAt_neumannResolventLeft hκ hx hF_cont hM
  have hR1' : HasDerivAt (neumannResolventLeft ℓ κ F)
      (deriv (neumannResolventLeft ℓ κ F) x) x := by
    rwa [hR1.deriv]
  have hsub : HasDerivAt (fun y => (neumannResolventLeft ℓ κ F y - F y) / κ ^ 2)
      ((deriv (neumannResolventLeft ℓ κ F) x - deriv F x) / κ ^ 2) x :=
    (hR1'.sub hF_diff.hasDerivAt).div_const (κ ^ 2)
  have hqt'' : deriv (deriv qt) x =
      (S / κ ^ 2) * Real.exp ((x + ℓ) / κ) -
        (deriv (neumannResolventLeft ℓ κ F) x - deriv F x) / κ ^ 2 :=
    ((hexp2.sub hsub).congr_of_eventuallyEq hderiv1_ev).deriv
  rw [hqt'']
  have hx_eq := hivp x hx
  field_simp [hκ0]
  linarith

/-- Trace recovery at `x = ℓ` from the right nonlocal IVP equation: because
`∂_x (R_1 F)(x) = R_0 (∂_x F)(x) → 0` as `x → ℓ⁺`, taking the right limit gives `qt ℓ = S`. -/
private theorem trace_right_of_ivp
    {ℓ κ S : ℝ} (hκ : 0 < κ) {qt F : ℝ → ℝ}
    (hqt_cont : ContinuousOn qt (Set.Ici ℓ))
    (hF_cont : ContinuousOn F (Set.Ici ℓ))
    (hF_diff : ∀ y > ℓ, DifferentiableAt ℝ F y)
    (hF'_cont : ContinuousOn (deriv F) (Set.Ici ℓ))
    (hF_bdd : ∃ M, ∀ y ≥ ℓ, |F y| ≤ M)
    (hF'_bdd : ∃ M, ∀ y ≥ ℓ, |deriv F y| ≤ M)
    (hivp : ∀ y > ℓ, qt y + deriv (neumannResolventRight ℓ κ F) y =
      S * Real.exp (-(y - ℓ) / κ)) :
    qt ℓ = S := by
  obtain ⟨M1, hM1⟩ := hF_bdd
  obtain ⟨M2, hM2⟩ := hF'_bdd
  set M := max M1 M2
  have hF_M : ∀ y ≥ ℓ, |F y| ≤ M := fun y hy => le_trans (hM1 y hy) (le_max_left _ _)
  have hF'_M : ∀ y ≥ ℓ, |deriv F y| ≤ M := fun y hy => le_trans (hM2 y hy) (le_max_right _ _)
  have hident : ∀ y > ℓ, qt y + dirichletResolventRight ℓ κ (deriv F) y =
      S * Real.exp (-(y - ℓ) / κ) := by
    intro y hy
    rw [dirichletResolventRight_deriv_eq_deriv_neumannResolventRight hκ hy hF_cont
      (fun z hz => (hF_diff z hz).hasDerivAt) hF'_cont hF_M hF'_M]
    exact hivp y hy
  have hlhs : ContinuousWithinAt (fun y => qt y + dirichletResolventRight ℓ κ (deriv F) y)
      (Set.Ioi ℓ) ℓ :=
    ((hqt_cont.continuousWithinAt le_rfl).add
      ((continuousOn_dirichletResolventRight hκ hF'_cont hF'_M).continuousWithinAt le_rfl)).mono
      Set.Ioi_subset_Ici_self
  have hrhs : ContinuousWithinAt (fun y => S * Real.exp (-(y - ℓ) / κ)) (Set.Ioi ℓ) ℓ := by
    have he : Continuous (fun y : ℝ => S * Real.exp (-(y - ℓ) / κ)) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).neg).div_const κ))
    exact he.continuousAt.continuousWithinAt
  have hlim := tendsto_nhds_unique hlhs
    (hrhs.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hident y hy).symm))
  simpa [dirichletResolventRight_at_boundary] using hlim

/-- Trace recovery at `x = -ℓ` from the left nonlocal IVP equation: because
`∂_x (R_1 F)(x) = R_0 (∂_x F)(x) → 0` as `x → -ℓ⁻`, taking the left limit gives `qt (-ℓ) = S`. -/
private theorem trace_left_of_ivp
    {ℓ κ S : ℝ} (hκ : 0 < κ) {qt F : ℝ → ℝ}
    (hqt_cont : ContinuousOn qt (Set.Iic (-ℓ)))
    (hF_cont : ContinuousOn F (Set.Iic (-ℓ)))
    (hF_diff : ∀ y < -ℓ, DifferentiableAt ℝ F y)
    (hF'_cont : ContinuousOn (deriv F) (Set.Iic (-ℓ)))
    (hF_bdd : ∃ M, ∀ y ≤ -ℓ, |F y| ≤ M)
    (hF'_bdd : ∃ M, ∀ y ≤ -ℓ, |deriv F y| ≤ M)
    (hivp : ∀ y < -ℓ, qt y + deriv (neumannResolventLeft ℓ κ F) y =
      S * Real.exp ((y + ℓ) / κ)) :
    qt (-ℓ) = S := by
  obtain ⟨M1, hM1⟩ := hF_bdd
  obtain ⟨M2, hM2⟩ := hF'_bdd
  set M := max M1 M2
  have hF_M : ∀ y ≤ -ℓ, |F y| ≤ M := fun y hy => le_trans (hM1 y hy) (le_max_left _ _)
  have hF'_M : ∀ y ≤ -ℓ, |deriv F y| ≤ M := fun y hy => le_trans (hM2 y hy) (le_max_right _ _)
  have hident : ∀ y < -ℓ, qt y + dirichletResolventLeft ℓ κ (deriv F) y =
      S * Real.exp ((y + ℓ) / κ) := by
    intro y hy
    rw [dirichletResolventLeft_deriv_eq_deriv_neumannResolventLeft hκ hy hF_cont
      (fun z hz => (hF_diff z hz).hasDerivAt) hF'_cont hF_M hF'_M]
    exact hivp y hy
  have hlhs : ContinuousWithinAt (fun y => qt y + dirichletResolventLeft ℓ κ (deriv F) y)
      (Set.Iio (-ℓ)) (-ℓ) :=
    ((hqt_cont.continuousWithinAt le_rfl).add
      ((continuousOn_dirichletResolventLeft hκ hF'_cont hF'_M).continuousWithinAt le_rfl)).mono
      Set.Iio_subset_Iic_self
  have hrhs : ContinuousWithinAt (fun y => S * Real.exp ((y + ℓ) / κ)) (Set.Iio (-ℓ)) (-ℓ) := by
    have he : Continuous (fun y : ℝ => S * Real.exp ((y + ℓ) / κ)) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.add continuous_const).div_const κ))
    exact he.continuousAt.continuousWithinAt
  have hlim := tendsto_nhds_unique hlhs
    (hrhs.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hident y hy).symm))
  simpa [dirichletResolventLeft_at_boundary] using hlim

/-- Helper: a continuous function on `[0, T]` with zero derivative on `(0, T)` is constant on
`[0, T]`. -/
private theorem eq_at_zero_of_deriv_zero_Ioo {T : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ 0 t) :
    ∀ t ∈ Set.Icc 0 T, φ t = φ 0 := by
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hcont.mono (Set.Icc_subset_Icc le_rfl ht.2))
    (fun s hs => hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
    (continuous_const.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- Converse transmission-condition propagation in Proposition 2.2: if `(ζ, q)` and `Θ` solve the
nonlocal IVP (2.15)-(2.16) on `(0, T)` and satisfy the initial compatibility conditions (2.17)
`⟨q(0)⟩ = Θ(0)_1`, `⟦q(0)⟧ = -2 ℓ Θ(0)_2`, then the transmission conditions `⟨q(t)⟩ = Θ(t)_1` and
`⟦q(t)⟧ = -2 ℓ Θ(t)_2` hold for all `t ∈ [0, T]`. -/
theorem propIVP_converse_transmission
    {ℓ κ ε T : ℝ} (hκ : 0 < κ)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hqP_cont_t : ContinuousOn (fun s => q s ℓ) (Set.Icc 0 T))
    (hqM_cont_t : ContinuousOn (fun s => q s (-ℓ)) (Set.Icc 0 T))
    (hΘ0_cont_t : ContinuousOn (fun s => Θ s 0) (Set.Icc 0 T))
    (hΘ1_cont_t : ContinuousOn (fun s => Θ s 1) (Set.Icc 0 T))
    (hqP_diff_t : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => q s ℓ) t)
    (hqM_diff_t : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => q s (-ℓ)) t)
    (hΘ_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (hqt_cont_r : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_cont_l : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hfsw_cont_r : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_cont_l : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff_r : ∀ t ∈ Set.Ioo 0 T, ∀ y > ℓ,
      DifferentiableAt ℝ (fun z => swFlux ε (ζ t z) (q t z)) y)
    (hfsw_diff_l : ∀ t ∈ Set.Ioo 0 T, ∀ y < -ℓ,
      DifferentiableAt ℝ (fun z => swFlux ε (ζ t z) (q t z)) y)
    (hfsw'_cont_r : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (deriv (fun z => swFlux ε (ζ t z) (q t z))) (Set.Ici ℓ))
    (hfsw'_cont_l : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (deriv (fun z => swFlux ε (ζ t z) (q t z))) (Set.Iic (-ℓ)))
    (hfsw_bdd_r : ∀ t ∈ Set.Ioo 0 T, ∃ M, ∀ y ≥ ℓ, |swFlux ε (ζ t y) (q t y)| ≤ M)
    (hfsw_bdd_l : ∀ t ∈ Set.Ioo 0 T, ∃ M, ∀ y ≤ -ℓ, |swFlux ε (ζ t y) (q t y)| ≤ M)
    (hfsw'_bdd_r : ∀ t ∈ Set.Ioo 0 T,
      ∃ M, ∀ y ≥ ℓ, |deriv (fun z => swFlux ε (ζ t z) (q t z)) y| ≤ M)
    (hfsw'_bdd_l : ∀ t ∈ Set.Ioo 0 T,
      ∃ M, ∀ y ≤ -ℓ, |deriv (fun z => swFlux ε (ζ t z) (q t z)) y| ≤ M)
    (hivp_r : ∀ t ∈ Set.Ioo 0 T, ∀ y > ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        sourceTermPlus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) * Real.exp (-(y - ℓ) / κ))
    (hivp_l : ∀ t ∈ Set.Ioo 0 T, ∀ y < -ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        sourceTermMinus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) * Real.exp ((y + ℓ) / κ))
    (hCI_avg : avg ℓ (q 0) = Θ 0 0)
    (hCI_jump : jump ℓ (q 0) = -2 * ℓ * Θ 0 1) :
    ∀ t ∈ Set.Icc 0 T, avg ℓ (q t) = Θ t 0 ∧ jump ℓ (q t) = -2 * ℓ * Θ t 1 := by
  have htrace_r : ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s => q s ℓ) t =
        sourceTermPlus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) := fun t ht =>
    trace_right_of_ivp (qt := fun x => deriv (fun s => q s x) t) hκ (hqt_cont_r t ht)
      (hfsw_cont_r t ht) (hfsw_diff_r t ht) (hfsw'_cont_r t ht) (hfsw_bdd_r t ht)
      (hfsw'_bdd_r t ht) (hivp_r t ht)
  have htrace_l : ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s => q s (-ℓ)) t =
        sourceTermMinus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) := fun t ht =>
    trace_left_of_ivp (qt := fun x => deriv (fun s => q s x) t) hκ (hqt_cont_l t ht)
      (hfsw_cont_l t ht) (hfsw_diff_l t ht) (hfsw'_cont_l t ht) (hfsw_bdd_l t ht)
      (hfsw'_bdd_l t ht) (hivp_l t ht)
  have havg_eq : ∀ t ∈ Set.Icc 0 T,
      (q t ℓ + q t (-ℓ)) / 2 - Θ t 0 = (q 0 ℓ + q 0 (-ℓ)) / 2 - Θ 0 0 := by
    refine eq_at_zero_of_deriv_zero_Ioo
      (((hqP_cont_t.add hqM_cont_t).div_const 2).sub hΘ0_cont_t) ?_
    intro t ht
    have h1 := ((hqP_diff_t t ht).hasDerivAt.add (hqM_diff_t t ht).hasDerivAt).div_const 2
    have h2 := hasDerivAt_fin7_coord (hΘ_ode t ht) 0
    refine (h1.sub h2).congr_deriv ?_
    rw [htrace_r t ht, htrace_l t ht, sourceTermPlus_def, sourceTermMinus_def]
    ring
  have hjump_eq : ∀ t ∈ Set.Icc 0 T,
      (q t ℓ - q t (-ℓ)) + 2 * ℓ * Θ t 1 = (q 0 ℓ - q 0 (-ℓ)) + 2 * ℓ * Θ 0 1 := by
    refine eq_at_zero_of_deriv_zero_Ioo
      ((hqP_cont_t.sub hqM_cont_t).add (continuousOn_const.mul hΘ1_cont_t)) ?_
    intro t ht
    have h1 := (hqP_diff_t t ht).hasDerivAt.sub (hqM_diff_t t ht).hasDerivAt
    have h2 := (hasDerivAt_fin7_coord (hΘ_ode t ht) 1).const_mul (2 * ℓ)
    refine (h1.add h2).congr_deriv ?_
    rw [htrace_r t ht, htrace_l t ht, sourceTermPlus_def, sourceTermMinus_def]
    ring
  intro t ht
  simp only [avg_apply, jump_apply] at hCI_avg hCI_jump ⊢
  constructor
  · linarith [havg_eq t ht, hCI_avg]
  · linarith [hjump_eq t ht, hCI_jump]

/-- Combined converse implication of **Proposition 2.2** (`propIVP`, Section 2.4): a regular
solution of the nonlocal IVP (2.15)-(2.16) on `(0, T)` satisfying the discharge compatibility
conditions (2.17) recovers both the Boussinesq-Abbott momentum PDE (2.11) on `E` and the
transmission conditions (2.12) on `[0, T]`. -/
theorem propIVP_converse
    {ℓ κ ε T : ℝ} (hκ : 0 < κ)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hqP_cont_t : ContinuousOn (fun s => q s ℓ) (Set.Icc 0 T))
    (hqM_cont_t : ContinuousOn (fun s => q s (-ℓ)) (Set.Icc 0 T))
    (hΘ0_cont_t : ContinuousOn (fun s => Θ s 0) (Set.Icc 0 T))
    (hΘ1_cont_t : ContinuousOn (fun s => Θ s 1) (Set.Icc 0 T))
    (hqP_diff_t : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => q s ℓ) t)
    (hqM_diff_t : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => q s (-ℓ)) t)
    (hΘ_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (hqt_cont_r : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_cont_l : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hfsw_cont_r : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_cont_l : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff_r : ∀ t ∈ Set.Ioo 0 T, ∀ y > ℓ,
      DifferentiableAt ℝ (fun z => swFlux ε (ζ t z) (q t z)) y)
    (hfsw_diff_l : ∀ t ∈ Set.Ioo 0 T, ∀ y < -ℓ,
      DifferentiableAt ℝ (fun z => swFlux ε (ζ t z) (q t z)) y)
    (hfsw'_cont_r : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (deriv (fun z => swFlux ε (ζ t z) (q t z))) (Set.Ici ℓ))
    (hfsw'_cont_l : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (deriv (fun z => swFlux ε (ζ t z) (q t z))) (Set.Iic (-ℓ)))
    (hfsw_bdd_r : ∀ t ∈ Set.Ioo 0 T, ∃ M, ∀ y ≥ ℓ, |swFlux ε (ζ t y) (q t y)| ≤ M)
    (hfsw_bdd_l : ∀ t ∈ Set.Ioo 0 T, ∃ M, ∀ y ≤ -ℓ, |swFlux ε (ζ t y) (q t y)| ≤ M)
    (hfsw'_bdd_r : ∀ t ∈ Set.Ioo 0 T,
      ∃ M, ∀ y ≥ ℓ, |deriv (fun z => swFlux ε (ζ t z) (q t z)) y| ≤ M)
    (hfsw'_bdd_l : ∀ t ∈ Set.Ioo 0 T,
      ∃ M, ∀ y ≤ -ℓ, |deriv (fun z => swFlux ε (ζ t z) (q t z)) y| ≤ M)
    (hivp_r : ∀ t ∈ Set.Ioo 0 T, ∀ y > ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        sourceTermPlus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) * Real.exp (-(y - ℓ) / κ))
    (hivp_l : ∀ t ∈ Set.Ioo 0 T, ∀ y < -ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        sourceTermMinus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) * Real.exp ((y + ℓ) / κ))
    (hCI_avg : avg ℓ (q 0) = Θ 0 0)
    (hCI_jump : jump ℓ (q 0) = -2 * ℓ * Θ 0 1) :
    (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ exteriorDomain ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) ∧
    (∀ t ∈ Set.Icc 0 T, avg ℓ (q t) = Θ t 0 ∧ jump ℓ (q t) = -2 * ℓ * Θ t 1) := by
  refine ⟨fun t ht x hx => ?_, propIVP_converse_transmission hκ hqP_cont_t hqM_cont_t hΘ0_cont_t
    hΘ1_cont_t hqP_diff_t hqM_diff_t hΘ_ode hqt_cont_r hqt_cont_l hfsw_cont_r hfsw_cont_l
    hfsw_diff_r hfsw_diff_l hfsw'_cont_r hfsw'_cont_l hfsw_bdd_r hfsw_bdd_l hfsw'_bdd_r
    hfsw'_bdd_l hivp_r hivp_l hCI_avg hCI_jump⟩
  rcases mem_exteriorDomain.mp hx with hxl | hxr
  · exact propIVP_converse_momentum_left hκ hxl (hfsw_cont_l t ht) (hfsw_diff_l t ht x hxl)
      (hfsw_bdd_l t ht) (hivp_l t ht)
  · exact propIVP_converse_momentum_right hκ hxr (hfsw_cont_r t ht) (hfsw_diff_r t ht x hxr)
      (hfsw_bdd_r t ht) (hivp_r t ht)

/-! ### Part 3: Second-Order Trace ODE Uniqueness and Coincidence `ζ_± = ζ̲_±` -/

/-- Uniqueness on `[0, T]` for the scalar second-order contact-point trace ODE
`y'' + y / κ² + (ε / κ²) (y² / 2 + Q(t)² / (1 + ε y)) = H(t)` with positive water depth
`1 + ε y > 0`, assuming the ODE only on the open interval `(0, T)` and continuity on `[0, T]`.
Proved via Grönwall stability (`dist_le_of_trajectories_ODE_of_mem`) on `[a, T]` as `a → 0⁺`. -/
theorem secondOrderTraceODE_unique
    {κ ε T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    {Q H y₁ y₂ v₁ v₂ : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Set.Icc 0 T))
    (hy₁_cont : ContinuousOn y₁ (Set.Icc 0 T))
    (hv₁_cont : ContinuousOn v₁ (Set.Icc 0 T))
    (hy₂_cont : ContinuousOn y₂ (Set.Icc 0 T))
    (hv₂_cont : ContinuousOn v₂ (Set.Icc 0 T))
    (hy₁_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y₁ (v₁ t) t)
    (hy₂_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y₂ (v₂ t) t)
    (hv₁_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt v₁
        (H t - y₁ t / κ ^ 2 - (ε / κ ^ 2) * (y₁ t ^ 2 / 2 + Q t ^ 2 / (1 + ε * y₁ t))) t)
    (hv₂_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt v₂
        (H t - y₂ t / κ ^ 2 - (ε / κ ^ 2) * (y₂ t ^ 2 / 2 + Q t ^ 2 / (1 + ε * y₂ t))) t)
    (hh₁_pos : ∀ t ∈ Set.Icc 0 T, 0 < 1 + ε * y₁ t)
    (hh₂_pos : ∀ t ∈ Set.Icc 0 T, 0 < 1 + ε * y₂ t)
    (hy0 : y₁ 0 = y₂ 0) (hv0 : v₁ 0 = v₂ 0) :
    ∀ t ∈ Set.Icc 0 T, y₁ t = y₂ t ∧ v₁ t = v₂ t := by
  have hcomp : IsCompact (Set.Icc 0 T) := isCompact_Icc
  have hne : (Set.Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨t₁, _, ht₁⟩ := hcomp.exists_isMaxOn hne hy₁_cont.abs
  obtain ⟨t₂, _, ht₂⟩ := hcomp.exists_isMaxOn hne hy₂_cont.abs
  obtain ⟨tQ, _, htQ⟩ := hcomp.exists_isMaxOn hne hQ_cont.abs
  obtain ⟨s₁, hs₁, hmin₁⟩ := hcomp.exists_isMinOn hne
    (continuousOn_const.add (continuousOn_const.mul hy₁_cont))
  obtain ⟨s₂, hs₂, hmin₂⟩ := hcomp.exists_isMinOn hne
    (continuousOn_const.add (continuousOn_const.mul hy₂_cont))
  set B : ℝ := max (max |y₁ t₁| |y₂ t₂|) 0
  set MQ : ℝ := max |Q tQ| 0
  set δ₀ : ℝ := min (1 + ε * y₁ s₁) (1 + ε * y₂ s₂)
  have hB : 0 ≤ B := le_max_right _ _
  have hMQ : 0 ≤ MQ := le_max_right _ _
  have hδ₀ : 0 < δ₀ := lt_min (hh₁_pos s₁ hs₁) (hh₂_pos s₂ hs₂)
  have hy₁_B : ∀ t ∈ Set.Icc 0 T, |y₁ t| ≤ B := fun t ht =>
    le_trans (le_trans (ht₁ ht) (le_max_left _ _)) (le_max_left _ _)
  have hy₂_B : ∀ t ∈ Set.Icc 0 T, |y₂ t| ≤ B := fun t ht =>
    le_trans (le_trans (ht₂ ht) (le_max_right _ _)) (le_max_left _ _)
  have hQ_MQ : ∀ t ∈ Set.Icc 0 T, |Q t| ≤ MQ := fun t ht =>
    le_trans (htQ ht) (le_max_left _ _)
  have hh₁_δ : ∀ t ∈ Set.Icc 0 T, δ₀ ≤ 1 + ε * y₁ t := fun t ht =>
    le_trans (min_le_left _ _) (hmin₁ ht)
  have hh₂_δ : ∀ t ∈ Set.Icc 0 T, δ₀ ≤ 1 + ε * y₂ t := fun t ht =>
    le_trans (min_le_right _ _) (hmin₂ ht)
  let rhs : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    (p.2, H t - p.1 / κ ^ 2 - (ε / κ ^ 2) * (p.1 ^ 2 / 2 + Q t ^ 2 / (1 + ε * p.1)))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ B ∧ δ₀ ≤ 1 + ε * p.1}
  set L : ℝ := max 1 (1 / κ ^ 2 + |ε| / κ ^ 2 * B + ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2))
  have hL_nonneg : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  let K : NNReal := ⟨L, hL_nonneg⟩
  have hLip : ∀ t ∈ Set.Ioo 0 T, LipschitzOnWith K (rhs t) S := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    have hpB : |p.1| ≤ B := hp.1
    have hqB : |q.1| ≤ B := hq.1
    have hpδ : δ₀ ≤ 1 + ε * p.1 := hp.2
    have hqδ : δ₀ ≤ 1 + ε * q.1 := hq.2
    have hQt : |Q t| ≤ MQ := hQ_MQ t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have h1p : 1 + ε * p.1 ≠ 0 := by linarith
    have h1q : 1 + ε * q.1 ≠ 0 := by linarith
    have hdiff2 :
        |(rhs t p).2 - (rhs t q).2| ≤
          (1 / κ ^ 2 + |ε| / κ ^ 2 * B + ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2)) * |p.1 - q.1| := by
      have halg : (rhs t p).2 - (rhs t q).2 =
          -(p.1 - q.1) * (1 / κ ^ 2 + (ε / κ ^ 2) * ((p.1 + q.1) / 2)) +
            (ε ^ 2 / κ ^ 2) * Q t ^ 2 * ((p.1 - q.1) / ((1 + ε * p.1) * (1 + ε * q.1))) := by
        dsimp only [rhs]
        have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hκ)
        have hinv : Q t ^ 2 / (1 + ε * p.1) - Q t ^ 2 / (1 + ε * q.1) =
            -(ε * Q t ^ 2 * ((p.1 - q.1) / ((1 + ε * p.1) * (1 + ε * q.1)))) := by
          field_simp [h1p, h1q]
          ring
        have hstep :
            H t - p.1 / κ ^ 2 - ε / κ ^ 2 * (p.1 ^ 2 / 2 + Q t ^ 2 / (1 + ε * p.1)) -
              (H t - q.1 / κ ^ 2 - ε / κ ^ 2 * (q.1 ^ 2 / 2 + Q t ^ 2 / (1 + ε * q.1))) =
            -(p.1 - q.1) * (1 / κ ^ 2 + ε / κ ^ 2 * ((p.1 + q.1) / 2)) -
              (ε / κ ^ 2) * (Q t ^ 2 / (1 + ε * p.1) - Q t ^ 2 / (1 + ε * q.1)) := by
          field_simp [hκ2]
          ring
        rw [hstep, hinv]
        ring
      rw [halg]
      have hterm1 : |-(p.1 - q.1) * (1 / κ ^ 2 + (ε / κ ^ 2) * ((p.1 + q.1) / 2))| ≤
          (1 / κ ^ 2 + |ε| / κ ^ 2 * B) * |p.1 - q.1| := by
        rw [abs_mul, abs_neg]
        have hsum : |(p.1 + q.1) / 2| ≤ B := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : |p.1 + q.1| ≤ |p.1| + |q.1| := abs_add_le p.1 q.1
          linarith
        have hfac : |1 / κ ^ 2 + (ε / κ ^ 2) * ((p.1 + q.1) / 2)| ≤
            1 / κ ^ 2 + |ε| / κ ^ 2 * B := by
          calc |1 / κ ^ 2 + (ε / κ ^ 2) * ((p.1 + q.1) / 2)|
              ≤ |1 / κ ^ 2| + |(ε / κ ^ 2) * ((p.1 + q.1) / 2)| := abs_add_le _ _
            _ = 1 / κ ^ 2 + |ε| / κ ^ 2 * |(p.1 + q.1) / 2| := by
                rw [abs_of_pos (by positivity), abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hκ)]
            _ ≤ 1 / κ ^ 2 + |ε| / κ ^ 2 * B := by gcongr
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      have hterm2 : |(ε ^ 2 / κ ^ 2) * Q t ^ 2 *
            ((p.1 - q.1) / ((1 + ε * p.1) * (1 + ε * q.1)))| ≤
          (ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2)) * |p.1 - q.1| := by
        have hden_pos : 0 < (1 + ε * p.1) * (1 + ε * q.1) := by nlinarith
        have hden_ge : δ₀ ^ 2 ≤ (1 + ε * p.1) * (1 + ε * q.1) := by nlinarith
        have hQsq : Q t ^ 2 ≤ MQ ^ 2 := by
          rw [← sq_abs (Q t)]
          exact pow_le_pow_left₀ (abs_nonneg _) hQt 2
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg (sq_nonneg ε),
          abs_of_pos (sq_pos_of_pos hκ), abs_of_nonneg (sq_nonneg (Q t)), abs_of_pos hden_pos]
        calc ε ^ 2 / κ ^ 2 * Q t ^ 2 * (|p.1 - q.1| / ((1 + ε * p.1) * (1 + ε * q.1)))
            = ε ^ 2 / κ ^ 2 * (Q t ^ 2 / ((1 + ε * p.1) * (1 + ε * q.1))) * |p.1 - q.1| := by ring
          _ ≤ ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2) * |p.1 - q.1| := by gcongr
      calc |-(p.1 - q.1) * (1 / κ ^ 2 + (ε / κ ^ 2) * ((p.1 + q.1) / 2)) +
              (ε ^ 2 / κ ^ 2) * Q t ^ 2 * ((p.1 - q.1) / ((1 + ε * p.1) * (1 + ε * q.1)))|
          ≤ |-(p.1 - q.1) * (1 / κ ^ 2 + (ε / κ ^ 2) * ((p.1 + q.1) / 2))| +
              |(ε ^ 2 / κ ^ 2) * Q t ^ 2 *
                ((p.1 - q.1) / ((1 + ε * p.1) * (1 + ε * q.1)))| := abs_add_le _ _
        _ ≤ (1 / κ ^ 2 + |ε| / κ ^ 2 * B) * |p.1 - q.1| +
              (ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2)) * |p.1 - q.1| := add_le_add hterm1 hterm2
        _ = (1 / κ ^ 2 + |ε| / κ ^ 2 * B + ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2)) * |p.1 - q.1| := by
            ring
    rw [Prod.dist_eq, Prod.dist_eq]
    have hK_val : (K : ℝ) = L := rfl
    rw [hK_val]
    have hL1 : 1 ≤ L := le_max_left _ _
    have hL2 : 1 / κ ^ 2 + |ε| / κ ^ 2 * B + ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2) ≤ L :=
      le_max_right _ _
    have hd1 : dist (rhs t p).1 (rhs t q).1 ≤ L * max (dist p.1 q.1) (dist p.2 q.2) := by
      dsimp only [rhs]
      calc dist p.2 q.2 ≤ 1 * max (dist p.1 q.1) (dist p.2 q.2) := by
            rw [one_mul]; exact le_max_right _ _
        _ ≤ L * max (dist p.1 q.1) (dist p.2 q.2) :=
            mul_le_mul_of_nonneg_right hL1 (le_trans dist_nonneg (le_max_left _ _))
    have hd2 : dist (rhs t p).2 (rhs t q).2 ≤ L * max (dist p.1 q.1) (dist p.2 q.2) := by
      rw [Real.dist_eq]
      calc |(rhs t p).2 - (rhs t q).2|
          ≤ (1 / κ ^ 2 + |ε| / κ ^ 2 * B + ε ^ 2 / κ ^ 2 * (MQ ^ 2 / δ₀ ^ 2)) * |p.1 - q.1| :=
            hdiff2
        _ ≤ L * |p.1 - q.1| := mul_le_mul_of_nonneg_right hL2 (abs_nonneg _)
        _ = L * dist p.1 q.1 := by rw [Real.dist_eq]
        _ ≤ L * max (dist p.1 q.1) (dist p.2 q.2) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hL_nonneg
    exact max_le hd1 hd2
  -- Grönwall bound on `[a, T]` for every `a ∈ (0, t)`, then let `a → 0⁺`
  let z₁ : ℝ → ℝ × ℝ := fun t => (y₁ t, v₁ t)
  let z₂ : ℝ → ℝ × ℝ := fun t => (y₂ t, v₂ t)
  have hz₁_cont : ContinuousOn z₁ (Set.Icc 0 T) := hy₁_cont.prodMk hv₁_cont
  have hz₂_cont : ContinuousOn z₂ (Set.Icc 0 T) := hy₂_cont.prodMk hv₂_cont
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact ⟨hy0, hv0⟩
  · have hbound_a : ∀ a ∈ Set.Ioo 0 t,
        dist (z₁ t) (z₂ t) ≤ dist (z₁ a) (z₂ a) * Real.exp (L * (t - a)) := by
      intro a ha
      have haT : Set.Icc a T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc (le_of_lt ha.1) le_rfl
      have hsub_oo : Set.Ico a T ⊆ Set.Ioo 0 T := fun s hs => ⟨lt_of_lt_of_le ha.1 hs.1, hs.2⟩
      have hgr := dist_le_of_trajectories_ODE_of_mem (v := rhs) (s := fun _ => S) (K := K)
        (f := z₁) (g := z₂) (a := a) (b := T)
        (fun s hs => hLip s (hsub_oo hs))
        (hz₁_cont.mono haT)
        (fun s hs =>
          (HasDerivAt.prodMk (hy₁_deriv s (hsub_oo hs))
            (hv₁_deriv s (hsub_oo hs))).hasDerivWithinAt)
        (fun s hs => ⟨hy₁_B s (haT ⟨hs.1, le_of_lt hs.2⟩), hh₁_δ s (haT ⟨hs.1, le_of_lt hs.2⟩)⟩)
        (hz₂_cont.mono haT)
        (fun s hs =>
          (HasDerivAt.prodMk (hy₂_deriv s (hsub_oo hs))
            (hv₂_deriv s (hsub_oo hs))).hasDerivWithinAt)
        (fun s hs => ⟨hy₂_B s (haT ⟨hs.1, le_of_lt hs.2⟩), hh₂_δ s (haT ⟨hs.1, le_of_lt hs.2⟩)⟩)
        le_rfl t ⟨le_of_lt ha.2, ht.2⟩
      have hK : (K : ℝ) = L := by rfl
      rwa [hK] at hgr
    have hdist_cont : ContinuousWithinAt (fun a => dist (z₁ a) (z₂ a) * Real.exp (L * (t - a)))
        (Set.Ioo 0 t) 0 := by
      have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T :=
        fun a ha => ⟨le_of_lt ha.1, le_trans (le_of_lt ha.2) ht.2⟩
      have h1 : ContinuousWithinAt z₁ (Set.Ioo 0 t) 0 :=
        (hz₁_cont.continuousWithinAt ⟨le_rfl, hT⟩).mono hsub
      have h2 : ContinuousWithinAt z₂ (Set.Ioo 0 t) 0 :=
        (hz₂_cont.continuousWithinAt ⟨le_rfl, hT⟩).mono hsub
      have hexp : ContinuousWithinAt (fun a => Real.exp (L * (t - a))) (Set.Ioo 0 t) 0 :=
        (Real.continuous_exp.comp
          (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousAt.continuousWithinAt
      exact (h1.dist h2).mul hexp
    have hne_nhds : (nhdsWithin (0 : ℝ) (Set.Ioo 0 t)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo (ne_of_lt ht0)]; exact ⟨le_rfl, le_of_lt ht0⟩)
    have hle0 : dist (z₁ t) (z₂ t) ≤ dist (z₁ 0) (z₂ 0) * Real.exp (L * (t - 0)) :=
      ge_of_tendsto hdist_cont (Filter.eventually_of_mem self_mem_nhdsWithin hbound_a)
    have hz0 : z₁ 0 = z₂ 0 := Prod.ext hy0 hv0
    rw [hz0, dist_self, zero_mul] at hle0
    have heq : z₁ t = z₂ t := dist_le_zero.mp hle0
    exact ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩

/-- Trace coincidence in **Proposition 2.2** (`propIVP`, Section 2.4, eq. (2.18)) from the
augmented transmission problem (2.11)-(2.13): wiring directly through Proposition 2.1
(`proposition_trace_equations`) and Grönwall uniqueness (`secondOrderTraceODE_unique`), any
regular solution satisfying the initial trace compatibility conditions (2.18) (`CI2`) and positive
water depth satisfies `ζ(t, ±ℓ) = ζ̲_±(t)` and `∂_t ζ(t, ±ℓ) = ζ̲_±'(t)` for all `t ≥ 0`. -/
theorem propIVP_trace_coincidence_of_transmission
    {ℓ κ ε : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hD : ∀ t > 0,
      couplingDetD ℓ κ (α (ε * Θ t 4)) (τSq (ε * Θ t 4))
        (waterDepth ε (Θ t 5)) (waterDepth ε (Θ t 6)) ≠ 0)
    -- Continuity on `[0, ∞)` of the trace variables and ODE components
    (hΘ0_cont : ContinuousOn (fun t => Θ t 0) (Set.Ici 0))
    (hΘ1_cont : ContinuousOn (fun t => Θ t 1) (Set.Ici 0))
    (hΘ2_cont : ContinuousOn (fun t => Θ t 2) (Set.Ici 0))
    (hΘ3_cont : ContinuousOn (fun t => Θ t 3) (Set.Ici 0))
    (hΘ5_cont : ContinuousOn (fun t => Θ t 5) (Set.Ici 0))
    (hΘ6_cont : ContinuousOn (fun t => Θ t 6) (Set.Ici 0))
    (hζP_cont : ContinuousOn (fun t => tracePlus ℓ (ζ t)) (Set.Ici 0))
    (hζM_cont : ContinuousOn (fun t => traceMinus ℓ (ζ t)) (Set.Ici 0))
    (hζP'_cont : ContinuousOn (fun t => deriv (fun s => tracePlus ℓ (ζ s)) t) (Set.Ici 0))
    (hζM'_cont : ContinuousOn (fun t => deriv (fun s => traceMinus ℓ (ζ s)) t) (Set.Ici 0))
    -- Differentiability of contact-point traces for `t > 0`
    (hζP_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => tracePlus ℓ (ζ s)) t)
    (hζM_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => traceMinus ℓ (ζ s)) t)
    (hζP'_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => deriv (fun r => tracePlus ℓ (ζ r)) s) t)
    (hζM'_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => deriv (fun r => traceMinus ℓ (ζ r)) s) t)
    -- Augmented ODE (2.13) and transmission conditions (2.12)
    (hΘ_ode : ∀ t > 0, HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (havg : ∀ t > 0, avg ℓ (q t) = Θ t 0)
    (hjump : ∀ t > 0, jump ℓ (q t) = -2 * ℓ * Θ t 1)
    -- Spatial regularity and boundedness of `(ζ, q)` for `t > 0`
    (hq_c2 : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ, ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hζtt_cont_r : ∀ t > 0,
      ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t) (Set.Ici ℓ))
    (hζtt_cont_l : ∀ t > 0,
      ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t) (Set.Iic (-ℓ)))
    (hqt_cont_r : ∀ t > 0, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_cont_l : ∀ t > 0, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hqt_diff1 : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd_r : ∀ t > 0, ∃ M, ∀ x ≥ ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hqt_bdd_l : ∀ t > 0, ∃ M, ∀ x ≤ -ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont_r : ∀ t > 0, ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_cont_l : ∀ t > 0, ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont_r : ∀ t > 0,
      ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Ici ℓ))
    (hfsw'_cont_l : ∀ t > 0,
      ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Iic (-ℓ)))
    (hfsw_bdd_r : ∀ t > 0, ∃ M, ∀ x ≥ ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw_bdd_l : ∀ t > 0, ∃ M, ∀ x ≤ -ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd_r : ∀ t > 0, ∃ M, ∀ x ≥ ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hfsw'_bdd_l : ∀ t > 0, ∃ M, ∀ x ≤ -ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    -- Boussinesq-Abbott PDE (2.11)
    (hmass : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      deriv (fun r => ζ r x) t + deriv (fun y => q t y) x = 0)
    (hmom : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0)
    -- Positive water depth on `[0, ∞)`
    (hhζP_pos : ∀ t ≥ 0, 0 < waterDepth ε (tracePlus ℓ (ζ t)))
    (hhζM_pos : ∀ t ≥ 0, 0 < waterDepth ε (traceMinus ℓ (ζ t)))
    (hhΘP_pos : ∀ t ≥ 0, 0 < waterDepth ε (Θ t 5))
    (hhΘM_pos : ∀ t ≥ 0, 0 < waterDepth ε (Θ t 6))
    -- Compatibility conditions (2.18) (`CI2`) and initial mass conservation at `x = ±ℓ`
    (hCI_ζP : tracePlus ℓ (ζ 0) = Θ 0 5)
    (hCI_ζM : traceMinus ℓ (ζ 0) = Θ 0 6)
    (hCI_ζP' : -deriv (fun x => q 0 x) ℓ = Θ 0 2)
    (hCI_ζM' : -deriv (fun x => q 0 x) (-ℓ) = Θ 0 3)
    (hmass0_P : deriv (fun s => tracePlus ℓ (ζ s)) 0 + deriv (fun x => q 0 x) ℓ = 0)
    (hmass0_M : deriv (fun s => traceMinus ℓ (ζ s)) 0 + deriv (fun x => q 0 x) (-ℓ) = 0) :
    ∀ t ≥ 0,
      tracePlus ℓ (ζ t) = Θ t 5 ∧ deriv (fun s => tracePlus ℓ (ζ s)) t = Θ t 2 ∧
      traceMinus ℓ (ζ t) = Θ t 6 ∧ deriv (fun s => traceMinus ℓ (ζ s)) t = Θ t 3 := by
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  -- Step 1: Derive both contact-point trace ODEs for `t > 0` by calling Proposition 2.1 directly
  have hprop1 : ∀ t > 0,
      (deriv (fun s => deriv (fun r => tracePlus ℓ (ζ r)) s) t +
          tracePlus ℓ (ζ t) / κ ^ 2 +
          (ε / κ ^ 2) * (tracePlus ℓ (ζ t) ^ 2 / 2 +
            (Θ t 0 - ℓ * Θ t 1) ^ 2 / (1 + ε * tracePlus ℓ (ζ t))) =
        neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ / κ ^ 2 +
          (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
            (τSq (ε * Θ t 4)) (Θ t)
            (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
            (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
            (F_ext t) 0 -
            ℓ * augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
              (τSq (ε * Θ t 4)) (Θ t)
              (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
              (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
              (F_ext t) 1) / κ) ∧
      (deriv (fun s => deriv (fun r => traceMinus ℓ (ζ r)) s) t +
          traceMinus ℓ (ζ t) / κ ^ 2 +
          (ε / κ ^ 2) * (traceMinus ℓ (ζ t) ^ 2 / 2 +
            (Θ t 0 + ℓ * Θ t 1) ^ 2 / (1 + ε * traceMinus ℓ (ζ t))) =
        neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ) / κ ^ 2 -
          (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
            (τSq (ε * Θ t 4)) (Θ t)
            (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
            (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
            (F_ext t) 0 +
            ℓ * augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
              (τSq (ε * Θ t 4)) (Θ t)
              (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
              (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
              (F_ext t) 1) / κ) := by
    intro t ht
    let f : ℝ → ℝ := fun s => Θ s 0
    let g : ℝ → ℝ := fun s => -ℓ * Θ s 1
    have hΘ0 := hasDerivAt_fin7_coord (hΘ_ode t ht) 0
    have hΘ1 := hasDerivAt_fin7_coord (hΘ_ode t ht) 1
    have hg_has := hΘ1.const_mul (-ℓ)
    have hjump' : ∀ s > 0, jump ℓ (q s) = 2 * g s := fun s hs => by
      rw [hjump s hs]; dsimp only [g]; ring
    have hpe := proposition_trace_equations hℓ hκ ht hΘ0.differentiableAt hg_has.differentiableAt
      havg hjump' (hq_c2 t ht) (hζtt_cont_r t ht) (hζtt_cont_l t ht) (hqt_cont_r t ht)
      (hqt_cont_l t ht) (hqt_diff1 t ht) (hqt_diff2 t ht) (hqt_bdd_r t ht) (hqt_bdd_l t ht)
      (hfsw_cont_r t ht) (hfsw_cont_l t ht) (hfsw_diff t ht) (hfsw'_cont_r t ht)
      (hfsw'_cont_l t ht) (hfsw_bdd_r t ht) (hfsw_bdd_l t ht) (hfsw'_bdd_r t ht)
      (hfsw'_bdd_l t ht) hmass (hmom t ht)
    rw [hΘ0.deriv, hg_has.deriv] at hpe
    simp only [tracePlus_apply, traceMinus_apply, neumannResolvent_eq_right hℓ le_rfl,
      neumannResolvent_eq_left hℓ le_rfl] at hpe
    simp only [tracePlus_apply, traceMinus_apply]
    constructor
    · convert hpe.1 using 2 <;> ring
    · convert hpe.2 using 2 <;> ring
  -- Step 2: Apply Grönwall uniqueness on `[0, T]` for any `T ≥ 0`
  intro T hT
  have hsub : Set.Icc 0 T ⊆ Set.Ici 0 := fun s hs => hs.1
  let Q_P : ℝ → ℝ := fun t => Θ t 0 - ℓ * Θ t 1
  let H_P : ℝ → ℝ := fun t =>
    neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ / κ ^ 2 +
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t) 0 -
        ℓ * augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
          (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
          (F_ext t) 1) / κ
  have hright : tracePlus ℓ (ζ T) = Θ T 5 ∧ deriv (fun s => tracePlus ℓ (ζ s)) T = Θ T 2 := by
    refine secondOrderTraceODE_unique hκ hT (Q := Q_P) (H := H_P)
      ((hΘ0_cont.sub (continuousOn_const.mul hΘ1_cont)).mono hsub)
      (hζP_cont.mono hsub) (hζP'_cont.mono hsub) (hΘ5_cont.mono hsub) (hΘ2_cont.mono hsub)
      (fun t ht => (hζP_diff t ht.1).hasDerivAt) ?_ ?_ ?_
      (fun t ht => by simpa [waterDepth_apply] using hhζP_pos t ht.1)
      (fun t ht => by simpa [waterDepth_apply] using hhΘP_pos t ht.1)
      hCI_ζP (by linarith) T ⟨hT, le_rfl⟩
    · intro t ht
      have h5 := hasDerivAt_fin7_coord (hΘ_ode t ht.1) 5
      rw [augmentedVectorField_def] at h5
      simpa using h5
    · intro t ht
      refine (hζP'_diff t ht.1).hasDerivAt.congr_deriv ?_
      linarith [(hprop1 t ht.1).1]
    · intro t ht
      have h2 := hasDerivAt_fin7_coord (hΘ_ode t ht.1) 2
      have hrow := augmentedVectorField_trace_row_plus
        (α' := α' (ε * Θ t 4)) (β := β (ε * Θ t 4))
        (R_P := neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (R_M := neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext := F_ext t) hℓ0 hκ0 (hD t ht.1) rfl
      refine h2.congr_deriv ?_
      dsimp only [Q_P, H_P]
      simp only [waterDepth_apply] at hrow
      linear_combination hrow
  let Q_M : ℝ → ℝ := fun t => Θ t 0 + ℓ * Θ t 1
  let H_M : ℝ → ℝ := fun t =>
    neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ) / κ ^ 2 -
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t) 0 +
        ℓ * augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
          (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
          (F_ext t) 1) / κ
  have hleft : traceMinus ℓ (ζ T) = Θ T 6 ∧ deriv (fun s => traceMinus ℓ (ζ s)) T = Θ T 3 := by
    refine secondOrderTraceODE_unique hκ hT (Q := Q_M) (H := H_M)
      ((hΘ0_cont.add (continuousOn_const.mul hΘ1_cont)).mono hsub)
      (hζM_cont.mono hsub) (hζM'_cont.mono hsub) (hΘ6_cont.mono hsub) (hΘ3_cont.mono hsub)
      (fun t ht => (hζM_diff t ht.1).hasDerivAt) ?_ ?_ ?_
      (fun t ht => by simpa [waterDepth_apply] using hhζM_pos t ht.1)
      (fun t ht => by simpa [waterDepth_apply] using hhΘM_pos t ht.1)
      hCI_ζM (by linarith) T ⟨hT, le_rfl⟩
    · intro t ht
      have h6 := hasDerivAt_fin7_coord (hΘ_ode t ht.1) 6
      rw [augmentedVectorField_def] at h6
      simpa using h6
    · intro t ht
      refine (hζM'_diff t ht.1).hasDerivAt.congr_deriv ?_
      linarith [(hprop1 t ht.1).2]
    · intro t ht
      have h3 := hasDerivAt_fin7_coord (hΘ_ode t ht.1) 3
      have hrow := augmentedVectorField_trace_row_minus
        (α' := α' (ε * Θ t 4)) (β := β (ε * Θ t 4))
        (R_P := neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (R_M := neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext := F_ext t) hℓ0 hκ0 (hD t ht.1) rfl
      refine h3.congr_deriv ?_
      dsimp only [Q_M, H_M]
      simp only [waterDepth_apply] at hrow
      linear_combination hrow
  exact ⟨hright.1, hright.2, hleft.1, hleft.2⟩

/-- End-to-end trace coincidence in **Proposition 2.2** (`propIVP`, Section 2.4, eqs.
(2.15)-(2.18)): if `(ζ, q)` and `Θ` solve the nonlocal IVP (2.15)-(2.16) on `(0, ∞) × E` and
satisfy both sets of initial compatibility conditions (2.17) (`CI1`) and (2.18) (`CI2`), then the
Boussinesq-Abbott PDE and transmission conditions are recovered via `propIVP_converse`,
Proposition 2.1 yields the trace ODEs, and Grönwall uniqueness proves `ζ(t, ±ℓ) = ζ̲_±(t)` and
`∂_t ζ(t, ±ℓ) = ζ̲_±'(t)` for all `t ≥ 0`. -/
theorem propIVP_trace_coincidence
    {ℓ κ ε : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ)
    {α α' β τSq : ℝ → ℝ} {ζ q : ℝ → ℝ → ℝ} {Θ : ℝ → Fin 7 → ℝ} {F_ext : ℝ → ℝ}
    (hD : ∀ t > 0,
      couplingDetD ℓ κ (α (ε * Θ t 4)) (τSq (ε * Θ t 4))
        (waterDepth ε (Θ t 5)) (waterDepth ε (Θ t 6)) ≠ 0)
    -- Continuity on `[0, ∞)` of traces and ODE components
    (hqP_cont_t : ContinuousOn (fun t => q t ℓ) (Set.Ici 0))
    (hqM_cont_t : ContinuousOn (fun t => q t (-ℓ)) (Set.Ici 0))
    (hΘ0_cont : ContinuousOn (fun t => Θ t 0) (Set.Ici 0))
    (hΘ1_cont : ContinuousOn (fun t => Θ t 1) (Set.Ici 0))
    (hΘ2_cont : ContinuousOn (fun t => Θ t 2) (Set.Ici 0))
    (hΘ3_cont : ContinuousOn (fun t => Θ t 3) (Set.Ici 0))
    (hΘ5_cont : ContinuousOn (fun t => Θ t 5) (Set.Ici 0))
    (hΘ6_cont : ContinuousOn (fun t => Θ t 6) (Set.Ici 0))
    (hζP_cont : ContinuousOn (fun t => tracePlus ℓ (ζ t)) (Set.Ici 0))
    (hζM_cont : ContinuousOn (fun t => traceMinus ℓ (ζ t)) (Set.Ici 0))
    (hζP'_cont : ContinuousOn (fun t => deriv (fun s => tracePlus ℓ (ζ s)) t) (Set.Ici 0))
    (hζM'_cont : ContinuousOn (fun t => deriv (fun s => traceMinus ℓ (ζ s)) t) (Set.Ici 0))
    -- Time differentiability of traces for `t > 0`
    (hqP_diff_t : ∀ t > 0, DifferentiableAt ℝ (fun s => q s ℓ) t)
    (hqM_diff_t : ∀ t > 0, DifferentiableAt ℝ (fun s => q s (-ℓ)) t)
    (hζP_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => tracePlus ℓ (ζ s)) t)
    (hζM_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => traceMinus ℓ (ζ s)) t)
    (hζP'_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => deriv (fun r => tracePlus ℓ (ζ r)) s) t)
    (hζM'_diff : ∀ t > 0, DifferentiableAt ℝ (fun s => deriv (fun r => traceMinus ℓ (ζ r)) s) t)
    -- Nonlocal IVP (2.15)-(2.16)
    (hΘ_ode : ∀ t > 0, HasDerivAt Θ
      (augmentedVectorField ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
        (τSq (ε * Θ t 4)) (Θ t)
        (neumannResolventRight ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) ℓ)
        (neumannResolventLeft ℓ κ (fun y => swFlux ε (ζ t y) (q t y)) (-ℓ))
        (F_ext t)) t)
    (hmass : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      deriv (fun r => ζ r x) t + deriv (fun y => q t y) x = 0)
    (hivp_r : ∀ t > 0, ∀ y > ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        sourceTermPlus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) * Real.exp (-(y - ℓ) / κ))
    (hivp_l : ∀ t > 0, ∀ y < -ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        sourceTermMinus ℓ κ ε (α (ε * Θ t 4)) (α' (ε * Θ t 4)) (β (ε * Θ t 4))
          (τSq (ε * Θ t 4)) (Θ t)
          (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) ℓ)
          (neumannResolventLeft ℓ κ (fun z => swFlux ε (ζ t z) (q t z)) (-ℓ))
          (F_ext t) * Real.exp ((y + ℓ) / κ))
    -- Spatial regularity and boundedness of `(ζ, q)` for `t > 0`
    (hq_c2 : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ, ContDiffAt ℝ 2 (Function.uncurry q) (t, x))
    (hζtt_cont_r : ∀ t > 0,
      ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t) (Set.Ici ℓ))
    (hζtt_cont_l : ∀ t > 0,
      ContinuousOn (fun x => deriv (fun s => deriv (fun r => ζ r x) s) t) (Set.Iic (-ℓ)))
    (hqt_cont_r : ∀ t > 0, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hqt_cont_l : ∀ t > 0, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Iic (-ℓ)))
    (hqt_diff1 : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (fun y => deriv (fun s => q s y) t) x)
    (hqt_diff2 : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (deriv (fun y => deriv (fun s => q s y) t)) x)
    (hqt_bdd_r : ∀ t > 0, ∃ M, ∀ x ≥ ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hqt_bdd_l : ∀ t > 0, ∃ M, ∀ x ≤ -ℓ, |deriv (fun s => q s x) t| ≤ M)
    (hfsw_cont_r : ∀ t > 0, ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_cont_l : ∀ t > 0, ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Iic (-ℓ)))
    (hfsw_diff : ∀ t > 0, ∀ x ∈ exteriorDomain ℓ,
      DifferentiableAt ℝ (fun y => swFlux ε (ζ t y) (q t y)) x)
    (hfsw'_cont_r : ∀ t > 0,
      ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Ici ℓ))
    (hfsw'_cont_l : ∀ t > 0,
      ContinuousOn (deriv (fun y => swFlux ε (ζ t y) (q t y))) (Set.Iic (-ℓ)))
    (hfsw_bdd_r : ∀ t > 0, ∃ M, ∀ x ≥ ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw_bdd_l : ∀ t > 0, ∃ M, ∀ x ≤ -ℓ, |swFlux ε (ζ t x) (q t x)| ≤ M)
    (hfsw'_bdd_r : ∀ t > 0, ∃ M, ∀ x ≥ ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    (hfsw'_bdd_l : ∀ t > 0, ∃ M, ∀ x ≤ -ℓ, |deriv (fun y => swFlux ε (ζ t y) (q t y)) x| ≤ M)
    -- Positive water depth on `[0, ∞)`
    (hhζP_pos : ∀ t ≥ 0, 0 < waterDepth ε (tracePlus ℓ (ζ t)))
    (hhζM_pos : ∀ t ≥ 0, 0 < waterDepth ε (traceMinus ℓ (ζ t)))
    (hhΘP_pos : ∀ t ≥ 0, 0 < waterDepth ε (Θ t 5))
    (hhΘM_pos : ∀ t ≥ 0, 0 < waterDepth ε (Θ t 6))
    -- Compatibility conditions (2.17) (`CI1`) and (2.18) (`CI2`)
    (hCI_avg : avg ℓ (q 0) = Θ 0 0)
    (hCI_jump : jump ℓ (q 0) = -2 * ℓ * Θ 0 1)
    (hCI_ζP : tracePlus ℓ (ζ 0) = Θ 0 5)
    (hCI_ζM : traceMinus ℓ (ζ 0) = Θ 0 6)
    (hCI_ζP' : -deriv (fun x => q 0 x) ℓ = Θ 0 2)
    (hCI_ζM' : -deriv (fun x => q 0 x) (-ℓ) = Θ 0 3)
    (hmass0_P : deriv (fun s => tracePlus ℓ (ζ s)) 0 + deriv (fun x => q 0 x) ℓ = 0)
    (hmass0_M : deriv (fun s => traceMinus ℓ (ζ s)) 0 + deriv (fun x => q 0 x) (-ℓ) = 0) :
    ∀ t ≥ 0,
      tracePlus ℓ (ζ t) = Θ t 5 ∧ deriv (fun s => tracePlus ℓ (ζ s)) t = Θ t 2 ∧
      traceMinus ℓ (ζ t) = Θ t 6 ∧ deriv (fun s => traceMinus ℓ (ζ s)) t = Θ t 3 := by
  -- Recover the Boussinesq-Abbott momentum PDE and transmission conditions for all `t > 0`
  have hconv : ∀ t > 0,
      (∀ x ∈ exteriorDomain ℓ,
        deriv (fun s => q s x) t -
          κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
          deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) ∧
      avg ℓ (q t) = Θ t 0 ∧ jump ℓ (q t) = -2 * ℓ * Θ t 1 := by
    intro t ht
    have hsub : Set.Icc 0 (t + 1) ⊆ Set.Ici 0 := fun s hs => hs.1
    have h := propIVP_converse (T := t + 1) hκ
      (hqP_cont_t.mono hsub) (hqM_cont_t.mono hsub) (hΘ0_cont.mono hsub) (hΘ1_cont.mono hsub)
      (fun s hs => hqP_diff_t s hs.1) (fun s hs => hqM_diff_t s hs.1)
      (fun s hs => hΘ_ode s hs.1) (fun s hs => hqt_cont_r s hs.1) (fun s hs => hqt_cont_l s hs.1)
      (fun s hs => hfsw_cont_r s hs.1) (fun s hs => hfsw_cont_l s hs.1)
      (fun s hs y hy => hfsw_diff s hs.1 y (mem_exteriorDomain.mpr (Or.inr hy)))
      (fun s hs y hy => hfsw_diff s hs.1 y (mem_exteriorDomain.mpr (Or.inl hy)))
      (fun s hs => hfsw'_cont_r s hs.1) (fun s hs => hfsw'_cont_l s hs.1)
      (fun s hs => hfsw_bdd_r s hs.1) (fun s hs => hfsw_bdd_l s hs.1)
      (fun s hs => hfsw'_bdd_r s hs.1) (fun s hs => hfsw'_bdd_l s hs.1)
      (fun s hs => hivp_r s hs.1) (fun s hs => hivp_l s hs.1) hCI_avg hCI_jump
    have ht_oo : t ∈ Set.Ioo 0 (t + 1) := ⟨ht, by linarith⟩
    have ht_cc : t ∈ Set.Icc 0 (t + 1) := ⟨le_of_lt ht, by linarith⟩
    exact ⟨h.1 t ht_oo, (h.2 t ht_cc).1, (h.2 t ht_cc).2⟩
  exact propIVP_trace_coincidence_of_transmission hℓ hκ hD hΘ0_cont hΘ1_cont hΘ2_cont hΘ3_cont
    hΘ5_cont hΘ6_cont hζP_cont hζM_cont hζP'_cont hζM'_cont hζP_diff hζM_diff hζP'_diff hζM'_diff
    hΘ_ode (fun t ht => (hconv t ht).2.1) (fun t ht => (hconv t ht).2.2) hq_c2 hζtt_cont_r
    hζtt_cont_l hqt_cont_r hqt_cont_l hqt_diff1 hqt_diff2 hqt_bdd_r hqt_bdd_l hfsw_cont_r
    hfsw_cont_l hfsw_diff hfsw'_cont_r hfsw'_cont_l hfsw_bdd_r hfsw_bdd_l hfsw'_bdd_r hfsw'_bdd_l
    hmass (fun t ht => (hconv t ht).1) hhζP_pos hhζM_pos hhΘP_pos hhΘM_pos hCI_ζP hCI_ζM hCI_ζP'
    hCI_ζM' hmass0_P hmass0_M

/-! ### Part 4: Wave Generation Specialization (Section 4.1, eqs. (4.1)-(4.5)) -/

/-- Direct implication for the half-line wave generation problem (Section 4.1, eqs. (4.1)-(4.5)):
a regular solution `(ζ, q)` of the Boussinesq-Abbott IBVP on `E_+ = (ℓ, ∞)` with prescribed
boundary discharge `q(t, ℓ) = g(t)` satisfies the nonlocal IVP
`∂_t q + ∂_x (R_1 f_sw) = g'(t) exp(-(x - ℓ) / κ)`. -/
theorem waveGeneration_ivp_forward
    {ℓ κ ε t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {ζ q : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_diff : DifferentiableAt ℝ g t)
    (hbc : ∀ s > 0, q s ℓ = g s)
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
        deriv g t * Real.exp (-(x - ℓ) / κ) := by
  let qt : ℝ → ℝ := fun x => deriv (fun s => q s x) t
  let F : ℝ → ℝ := fun y => swFlux ε (ζ t y) (q t y)
  let F' : ℝ → ℝ := deriv F
  obtain ⟨M1, hM1⟩ := hfsw_bdd
  obtain ⟨M2, hM2⟩ := hfsw'_bdd
  set M := max M1 M2
  have hF_M : ∀ y ≥ ℓ, |F y| ≤ M := fun y hy => le_trans (hM1 y hy) (le_max_left _ _)
  have hF'_M : ∀ y ≥ ℓ, |F' y| ≤ M := fun y hy => le_trans (hM2 y hy) (le_max_right _ _)
  let w : ℝ → ℝ := fun x => qt x + dirichletResolventRight ℓ κ F' x
  let w' : ℝ → ℝ := fun x => deriv qt x + deriv (dirichletResolventRight ℓ κ F') x
  have hw_cont : ContinuousOn w (Set.Ici ℓ) :=
    hqt_cont.add (continuousOn_dirichletResolventRight hκ hfsw'_cont hF'_M)
  have hw_ode : ∀ x > ℓ, HasDerivAt w (w' x) x ∧ HasDerivAt w' (w x / κ ^ 2) x := by
    intro x hx
    have hR1 := hasDerivAt_dirichletResolventRight hκ hx hfsw'_cont hF'_M
    have hR1' : HasDerivAt (dirichletResolventRight ℓ κ F')
        (deriv (dirichletResolventRight ℓ κ F') x) x := by rwa [hR1.deriv]
    have hR2 := hasDerivAt_deriv_dirichletResolventRight hκ hx hfsw'_cont hF'_M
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
          (abs_dirichletResolventRight_le hκ hx hfsw'_cont hF'_M)
  have huniq := helmholtz_homog_unique_right hκ hw_cont hw_ode hw_bdd
  have hqt_bdy : qt ℓ = deriv g t := by
    have hev : (fun s => q s ℓ) =ᶠ[nhds t] g := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hbc s hs
    exact (hg_diff.hasDerivAt.congr_of_eventuallyEq hev).deriv
  have hw_bdy : w ℓ = deriv g t := by
    simp only [w, dirichletResolventRight_at_boundary, add_zero, hqt_bdy]
  intro x hx
  have hcomm := dirichletResolventRight_deriv_eq_deriv_neumannResolventRight hκ hx
    hfsw_cont (fun y hy => (hfsw_diff y hy).hasDerivAt) hfsw'_cont hF_M hF'_M
  have h := huniq x (le_of_lt hx)
  rw [hw_bdy] at h
  dsimp only [w, qt, F, F'] at h hcomm
  rw [← hcomm]
  exact h

/-- Converse implication for the half-line wave generation problem (Section 4.1, eqs. (4.1)-(4.5)):
a regular solution of the nonlocal IVP (4.5) on `E_+ = (ℓ, ∞)` with compatibility `q(0, ℓ) = g(0)`
recovers both the Boussinesq-Abbott momentum PDE (4.1) and the boundary condition `q(t, ℓ) = g(t)`
for all `t ∈ [0, T]`. -/
theorem waveGeneration_ivp_converse
    {ℓ κ ε T : ℝ} (hκ : 0 < κ)
    {ζ q : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hq_cont_t : ContinuousOn (fun s => q s ℓ) (Set.Icc 0 T))
    (hg_cont_t : ContinuousOn g (Set.Icc 0 T))
    (hq_diff_t : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => q s ℓ) t)
    (hg_diff_t : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ g t)
    (hqt_cont : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => deriv (fun s => q s x) t) (Set.Ici ℓ))
    (hfsw_cont : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x => swFlux ε (ζ t x) (q t x)) (Set.Ici ℓ))
    (hfsw_diff : ∀ t ∈ Set.Ioo 0 T, ∀ y > ℓ,
      DifferentiableAt ℝ (fun z => swFlux ε (ζ t z) (q t z)) y)
    (hfsw'_cont : ∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (deriv (fun z => swFlux ε (ζ t z) (q t z))) (Set.Ici ℓ))
    (hfsw_bdd : ∀ t ∈ Set.Ioo 0 T, ∃ M, ∀ y ≥ ℓ, |swFlux ε (ζ t y) (q t y)| ≤ M)
    (hfsw'_bdd : ∀ t ∈ Set.Ioo 0 T,
      ∃ M, ∀ y ≥ ℓ, |deriv (fun z => swFlux ε (ζ t z) (q t z)) y| ≤ M)
    (hivp : ∀ t ∈ Set.Ioo 0 T, ∀ y > ℓ,
      deriv (fun s => q s y) t +
        deriv (neumannResolventRight ℓ κ (fun z => swFlux ε (ζ t z) (q t z))) y =
        deriv g t * Real.exp (-(y - ℓ) / κ))
    (hcompat : q 0 ℓ = g 0) :
    (∀ t ∈ Set.Ioo 0 T, ∀ x > ℓ,
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (deriv (fun y => deriv (fun s => q s y) t)) x +
        deriv (fun y => swFlux ε (ζ t y) (q t y)) x = 0) ∧
      (∀ t ∈ Set.Icc 0 T, q t ℓ = g t) := by
  refine ⟨fun t ht x hx => propIVP_converse_momentum_right hκ hx (hfsw_cont t ht)
    (hfsw_diff t ht x hx) (hfsw_bdd t ht) (hivp t ht), ?_⟩
  have hdiff0 : ∀ t ∈ Set.Icc 0 T, q t ℓ - g t = q 0 ℓ - g 0 := by
    refine eq_at_zero_of_deriv_zero_Ioo (hq_cont_t.sub hg_cont_t) ?_
    intro t ht
    have htr := trace_right_of_ivp (qt := fun x => deriv (fun s => q s x) t) hκ (hqt_cont t ht)
      (hfsw_cont t ht) (hfsw_diff t ht) (hfsw'_cont t ht) (hfsw_bdd t ht) (hfsw'_bdd t ht)
      (hivp t ht)
    refine ((hq_diff_t t ht).hasDerivAt.sub (hg_diff_t t ht).hasDerivAt).congr_deriv ?_
    linarith
  intro t ht
  linarith [hdiff0 t ht, hcompat]

end Papers.arxiv_2307_01749

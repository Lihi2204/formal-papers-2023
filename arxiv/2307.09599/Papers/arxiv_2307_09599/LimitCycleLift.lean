module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09599.DiscontinuousAveraging
public import Papers.arxiv_2307_09599.LiftHelpers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lifting Crossing Radial Solutions to Cartesian Periodic Orbits

Bridges the $2\pi$-periodic crossing radial solutions of the $\theta$-reparametrized system
(`Papers.«arxiv-2307.09599».IsCrossingRadialSol`) to Cartesian periodic orbits
(`Papers.«arxiv-2307.09599».IsPeriodicOrbit`) of the discontinuous generalized Liénard system
$$\dot{x} = y, \qquad \dot{y} = -x - \varepsilon(f(x) y + \mathrm{sgn}(y) g(x)).$$

## Main declarations

* `Papers.«arxiv-2307.09599».lift_crossingRadialSol_to_periodicOrbit`:
  Lifts a $2\pi$-periodic crossing radial solution $\rho$ in an annulus $(r_{\min}, r_{\max})$ to
  a Carathéodory periodic orbit $\Gamma = \{( \rho(\theta)\cos\theta, \rho(\theta)\sin\theta)\}$
  inside $\{p \mid r_{\min}^2 < p_1^2 + p_2^2 < r_{\max}^2\}$.

## Source correspondence

- `main.tex` (`arXiv:2307.09599`), Section 3 (`main.tex:188-302`):
  Polar-to-Cartesian orbit lifting along the $\theta$-reparametrized flow.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Forward Lift: Crossing Radial Periodic Solution to Cartesian Periodic Orbit -/

private lemma crossingRadialSol_hasDerivAt_all_non_pi {f g : ℝ[X]} {ε : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsCrossingRadialSol f g ε ρ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ₀_ge : 0 ≤ θ₀ := by
    have := Int.floor_le (θ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at this; dsimp [θ₀]; linarith
  have hθ₀_lt : θ₀ < 2 * Real.pi := by
    have := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at this; dsimp [θ₀]; linarith
  have hper_int : ∀ (m : ℤ) (s : ℝ), ρ (s + (m : ℝ) * (2 * Real.pi)) = ρ s := by
    intro m s
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
        push_cast at ih ⊢
        have hrew : s + ((i : ℝ) + 1) * (2 * Real.pi) =
            (s + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [hrew, hρ.2.2.2, ih]
    | pred i ih =>
        push_cast at ih ⊢
        have hrew : s + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            s + (-(i : ℝ)) * (2 * Real.pi) := by ring
        rw [← hρ.2.2.2, hrew, ih]
  have hsin₀ : Real.sin θ₀ ≠ 0 := by
    have hrew : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    rw [hrew, Real.sin_add_int_mul_two_pi] at hsin; exact hsin
  have hθ₀_ne0 : θ₀ ≠ 0 := fun h0 ↦ hsin₀ (by simp [h0])
  have hθ₀_nepi : θ₀ ≠ Real.pi := fun hpi ↦ hsin₀ (by simp [hpi])
  have hd₀ : HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ₀) θ₀) θ₀ := by
    rcases lt_or_gt_of_ne hθ₀_nepi with hlt | hgt
    · exact hρ.2.1 θ₀ ⟨lt_of_le_of_ne hθ₀_ge hθ₀_ne0.symm, hlt⟩
    · exact hρ.2.2.1 θ₀ ⟨hgt, hθ₀_lt⟩
  have hrhs_eq : thetaReparamRHS f g ε (ρ θ₀) θ₀ = thetaReparamRHS f g ε (ρ θ) θ := by
    have hrew : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    have hρeq : ρ θ = ρ θ₀ := by rw [hrew]; exact hper_int k θ₀
    rw [hρeq, hrew]
    simp [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply,
      polarPerturbation_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hd_shift : HasDerivAt (fun s : ℝ ↦ ρ (s - (k : ℝ) * (2 * Real.pi)))
      (thetaReparamRHS f g ε (ρ θ₀) θ₀) θ := by
    have hc := hd₀.comp θ ((hasDerivAt_id θ).sub_const ((k : ℝ) * (2 * Real.pi)))
    rw [mul_one] at hc; exact hc
  have hfn_eq : (fun s : ℝ ↦ ρ (s - (k : ℝ) * (2 * Real.pi))) = ρ := by
    funext s
    have hrew : s = (s - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
    nth_rw 2 [hrew]; exact (hper_int k (s - (k : ℝ) * (2 * Real.pi))).symm
  rw [hfn_eq, hrhs_eq] at hd_shift
  exact hd_shift

/-- Forward lift of a $2\pi$-periodic crossing radial solution $\rho$ in an annulus
$(r_{\min}, r_{\max})$ to a Cartesian periodic orbit of the discontinuous generalized Liénard
system. -/
lemma lift_crossingRadialSol_to_periodicOrbit {f g : ℝ[X]} {rmin rmax ε : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax)
    {ε₁ MA : ℝ} (hε₁ : 0 < ε₁) (hMA : 0 ≤ MA) (hε : |ε| < ε₁)
    (hang_bd : ∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
      polarAngularRHS f g ε r θ ≤ -1 / 2 ∧
        1 / 2 ≤ -polarAngularRHS f g ε r θ ∧
        -polarAngularRHS f g ε r θ ≤ 1 + (ε₁ / rmin) * MA ∧
        r + ε * Real.cos θ * polarPerturbation f g r θ ≠ 0)
    {ρ : ℝ → ℝ} (hρ : IsCrossingRadialSol f g ε ρ)
    (hρ_mem : ∀ θ : ℝ, ρ θ ∈ Set.Ioo rmin rmax) :
    IsPeriodicOrbit f g ε (Set.range (fun θ ↦ polarToCart (ρ θ) θ)) ∧
      Set.range (fun θ ↦ polarToCart (ρ θ) θ) ⊆
        {p : ℝ × ℝ | rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2} := by
  let Mω := 1 + (ε₁ / rmin) * MA
  have hMω : 1 / 2 ≤ Mω := by
    dsimp [Mω]; linarith [show 0 ≤ (ε₁ / rmin) * MA by positivity]
  let ψ : ℝ → ℝ := fun s ↦ (polarAngularRHS f g ε (ρ s) s)⁻¹
  have hψ_bounds : ∀ s : ℝ, -2 ≤ ψ s ∧ ψ s ≤ -(1 / Mω) := by
    intro s
    have hmem : ρ s ∈ Set.Icc rmin rmax := Set.Ioo_subset_Icc_self (hρ_mem s)
    obtain ⟨h1, h2, h3, _⟩ := hang_bd ε (ρ s) s hε hmem
    have hneg : polarAngularRHS f g ε (ρ s) s < 0 := by linarith
    have hinv1 : (-polarAngularRHS f g ε (ρ s) s)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (neg_pos.mpr hneg) (by norm_num : (0 : ℝ) < 2)]; linarith
    have hinv2 : 1 / Mω ≤ (-polarAngularRHS f g ε (ρ s) s)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity : (0 : ℝ) < Mω) (neg_pos.mpr hneg)]; exact h3
    rw [inv_neg] at hinv1 hinv2
    change -2 ≤ (polarAngularRHS f g ε (ρ s) s)⁻¹ ∧
      (polarAngularRHS f g ε (ρ s) s)⁻¹ ≤ -(1 / Mω)
    exact ⟨by linarith, by linarith⟩
  have hψ_abs : ∀ s : ℝ, |ψ s| ≤ 2 := fun s ↦ abs_le.mpr
    ⟨(hψ_bounds s).1, by linarith [(hψ_bounds s).2, show (0 : ℝ) < 1 / Mω by positivity]⟩
  have hψ_per : ∀ s : ℝ, ψ (s + 2 * Real.pi) = ψ s := by
    intro s; dsimp [ψ]; rw [hρ.2.2.2 s]
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hψ_per_int : ∀ (m : ℤ) (s : ℝ), ψ (s + (m : ℝ) * (2 * Real.pi)) = ψ s := by
    intro m s
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
        push_cast at ih ⊢
        have hrew : s + ((i : ℝ) + 1) * (2 * Real.pi) =
            (s + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [hrew, hψ_per, ih]
    | pred i ih =>
        push_cast at ih ⊢
        have hrew : s + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            s + (-(i : ℝ)) * (2 * Real.pi) := by ring
        rw [← hψ_per, hrew, ih]
  have hψ_cont1 : ContinuousOn ψ (Set.Ioo 0 Real.pi) := by
    have heq : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi,
        ψ s = (-1 - (ε / ρ s) * Real.cos s *
          (f.eval (ρ s * Real.cos s) * (ρ s * Real.sin s) + g.eval (ρ s * Real.cos s)))⁻¹ := by
      intro s hs
      change (polarAngularRHS f g ε (ρ s) s)⁻¹ = _
      rw [polarAngularRHS_apply, polarPerturbation_eq_upper_of_pos (hrmin.trans (hρ_mem s).1) hs]
    refine (ContinuousOn.inv₀ (f := fun s ↦ -1 - (ε / ρ s) * Real.cos s *
        (f.eval (ρ s * Real.cos s) * (ρ s * Real.sin s) + g.eval (ρ s * Real.cos s)))
      ?_ ?_).congr fun s hs ↦ heq s hs
    · exact continuousOn_const.sub (((continuousOn_const.div hρ.1.continuousOn
        (fun s _ ↦ (hrmin.trans (hρ_mem s).1).ne')).mul Real.continuous_cos.continuousOn).mul
        (((f.continuous.comp (hρ.1.mul Real.continuous_cos)).mul
          (hρ.1.mul Real.continuous_sin)).add
          (g.continuous.comp (hρ.1.mul Real.continuous_cos))).continuousOn)
    · intro s hs h0
      have hang := (hang_bd ε (ρ s) s hε (Set.Ioo_subset_Icc_self (hρ_mem s))).1
      rw [polarAngularRHS_apply,
        polarPerturbation_eq_upper_of_pos (hrmin.trans (hρ_mem s).1) hs] at hang
      linarith
  have hψ_cont2 : ContinuousOn ψ (Set.Ioo Real.pi (2 * Real.pi)) := by
    have heq : ∀ s ∈ Set.Ioo Real.pi (2 * Real.pi),
        ψ s = (-1 - (ε / ρ s) * Real.cos s *
          (f.eval (ρ s * Real.cos s) * (ρ s * Real.sin s) - g.eval (ρ s * Real.cos s)))⁻¹ := by
      intro s hs
      change (polarAngularRHS f g ε (ρ s) s)⁻¹ = _
      rw [polarAngularRHS_apply, polarPerturbation_eq_lower_of_pos (hrmin.trans (hρ_mem s).1) hs]
    refine (ContinuousOn.inv₀ (f := fun s ↦ -1 - (ε / ρ s) * Real.cos s *
        (f.eval (ρ s * Real.cos s) * (ρ s * Real.sin s) - g.eval (ρ s * Real.cos s)))
      ?_ ?_).congr fun s hs ↦ heq s hs
    · exact continuousOn_const.sub (((continuousOn_const.div hρ.1.continuousOn
        (fun s _ ↦ (hrmin.trans (hρ_mem s).1).ne')).mul Real.continuous_cos.continuousOn).mul
        (((f.continuous.comp (hρ.1.mul Real.continuous_cos)).mul
          (hρ.1.mul Real.continuous_sin)).sub
          (g.continuous.comp (hρ.1.mul Real.continuous_cos))).continuousOn)
    · intro s hs h0
      have hang := (hang_bd ε (ρ s) s hε (Set.Ioo_subset_Icc_self (hρ_mem s))).1
      rw [polarAngularRHS_apply,
        polarPerturbation_eq_lower_of_pos (hrmin.trans (hρ_mem s).1) hs] at hang
      linarith
  have hψ_int : ∀ a b : ℝ, IntervalIntegrable ψ volume a b :=
    intervalIntegrable_periodic_piecewise_cont hψ_per hψ_cont1 hψ_cont2 hψ_abs
  let τ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, ψ s
  have hτ_cont : Continuous τ := intervalIntegral.continuous_primitive (fun a b ↦ hψ_int a b) 0
  have hτ_lip : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
      -2 * (θ₂ - θ₁) ≤ τ θ₂ - τ θ₁ ∧ τ θ₂ - τ θ₁ ≤ -(1 / Mω) * (θ₂ - θ₁) := by
    intro θ₁ θ₂ hle
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hψ_int 0 θ₁) (hψ_int θ₁ θ₂)
    have hdiff : τ θ₂ - τ θ₁ = ∫ s in θ₁..θ₂, ψ s := by dsimp [τ]; linarith
    rw [hdiff]
    constructor
    · have h1 : (∫ _ in θ₁..θ₂, (-2 : ℝ)) ≤ ∫ s in θ₁..θ₂, ψ s :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const (hψ_int θ₁ θ₂)
          (fun s _ ↦ (hψ_bounds s).1)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    · have h2 : (∫ s in θ₁..θ₂, ψ s) ≤ ∫ _ in θ₁..θ₂, -(1 / Mω) :=
        intervalIntegral.integral_mono_on hle (hψ_int θ₁ θ₂) intervalIntegrable_const
          (fun s _ ↦ (hψ_bounds s).2)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h2
  obtain ⟨Θ, hΘ_cont, hΘ_anti, hτΘ, hΘτ, _, hΘ_deriv⟩ :=
    exists_biLipschitz_inverse (by positivity : (0 : ℝ) < 1 / Mω) hτ_cont hτ_lip
  let T := τ (-2 * Real.pi)
  have hT_pos : 0 < T := by
    have h := (hτ_lip (-2 * Real.pi) 0 (by linarith [Real.pi_pos])).2
    have hτ0 : τ 0 = 0 := by simp [τ]
    rw [hτ0] at h
    have hp : 0 < (1 / Mω) * (0 - -2 * Real.pi) :=
      mul_pos (div_pos zero_lt_one (by linarith)) (by linarith [Real.pi_pos])
    linarith
  have hτ_add_two_pi : ∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ (2 * Real.pi) + τ θ := by
    intro θ
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψ_int 0 (2 * Real.pi)) (hψ_int (2 * Real.pi) (θ + 2 * Real.pi))
    have hcomp := intervalIntegral.integral_comp_add_right ψ (2 * Real.pi) (a := 0) (b := θ)
    have hper_int : (∫ s in (0 : ℝ)..θ, ψ (s + 2 * Real.pi)) = ∫ s in (0 : ℝ)..θ, ψ s :=
      intervalIntegral.integral_congr fun s _ ↦ hψ_per s
    have hshift : (∫ s in (2 * Real.pi)..(θ + 2 * Real.pi), ψ s) = τ θ := by
      dsimp [τ]; rw [← hper_int, hcomp, zero_add]
    dsimp [τ] at hadj ⊢
    linarith
  have hτ_two_pi : τ (2 * Real.pi) = -T := by
    have h0 := hτ_add_two_pi (-2 * Real.pi)
    have hzero : τ (-2 * Real.pi + 2 * Real.pi) = 0 := by
      have : (-2 * Real.pi + 2 * Real.pi) = 0 := by ring
      rw [this]; simp [τ]
    dsimp [T]; linarith
  have hτ_shift : ∀ θ : ℝ, τ (θ - 2 * Real.pi) = τ θ + T := by
    intro θ
    have h := hτ_add_two_pi (θ - 2 * Real.pi)
    have hsub : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
    rw [hsub, hτ_two_pi] at h
    linarith
  have hΘ_shift : ∀ t : ℝ, Θ (t + T) = Θ t - 2 * Real.pi := by
    intro t
    have hinj : Function.Injective τ := fun a b hab ↦ by
      have h := congrArg Θ hab; rwa [hΘτ, hΘτ] at h
    exact hinj (by rw [hτΘ, hτ_shift, hτΘ])
  let γ : ℝ → ℝ × ℝ := fun t ↦ polarToCart (ρ (Θ t)) (Θ t)
  have hγ_cont : Continuous γ :=
    ((hρ.1.comp hΘ_cont).mul (Real.continuous_cos.comp hΘ_cont)).prodMk
      ((hρ.1.comp hΘ_cont).mul (Real.continuous_sin.comp hΘ_cont))
  have hγ_per : Function.Periodic γ T := by
    intro t; dsimp [γ]; rw [hΘ_shift t]
    have hρp : ρ (Θ t) = ρ (Θ t - 2 * Real.pi) := by
      have h := hρ.2.2.2 (Θ t - 2 * Real.pi)
      rwa [sub_add_cancel] at h
    rw [← hρp]
    simp only [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hγ_nontriv : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂ := by
    refine ⟨τ 0, τ (-Real.pi), fun heq ↦ ?_⟩
    have h1 := congrArg Prod.fst heq
    dsimp [γ] at h1; rw [hΘτ, hΘτ] at h1
    simp only [Real.cos_zero, mul_one, Real.cos_neg, Real.cos_pi, mul_neg] at h1
    linarith [(hρ_mem 0).1, (hρ_mem (-Real.pi)).1]
  have hrange_eq : Set.range γ = Set.range (fun θ ↦ polarToCart (ρ θ) θ) := by
    ext p
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨Θ t, ht⟩, fun ⟨θ, hθ⟩ ↦ ⟨τ θ, by dsimp [γ]; rw [hΘτ]; exact hθ⟩⟩
  have hγ_deriv : ∀ t : ℝ, Real.sin (Θ t) ≠ 0 →
      HasDerivAt γ (lienardVectorField f g ε (γ t)) t := by
    intro t hsin
    let θ := Θ t
    let k : ℤ := ⌊θ / Real.pi⌋
    have hne_pi : θ ≠ (k : ℝ) * Real.pi := fun heq ↦
      hsin (by dsimp [θ] at heq; rw [heq]; simp)
    have hlt1 : (k : ℝ) * Real.pi < θ :=
      lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)) hne_pi.symm
    have hlt2 : θ < ((k : ℝ) + 1) * Real.pi := by
      have := Int.lt_floor_add_one (θ / Real.pi); rwa [div_lt_iff₀ Real.pi_pos] at this
    have hψ_on : ContinuousOn ψ (Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
      let m : ℤ := k / 2
      have hshift_cont : Continuous (fun s : ℝ ↦ s - (m : ℝ) * (2 * Real.pi)) :=
        continuous_id.sub continuous_const
      rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
      · have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : k = 2 * m)
        refine (hψ_cont1.comp hshift_cont.continuousOn
          fun s hs ↦ ⟨by rw [hk_cast] at hs; linarith [hs.1],
            by rw [hk_cast] at hs; linarith [hs.2]⟩).congr fun s _ ↦ ?_
        change ψ s = ψ (s - (m : ℝ) * (2 * Real.pi))
        have hper := hψ_per_int m (s - (m : ℝ) * (2 * Real.pi))
        have harg : (s - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) = s := by ring
        rw [harg] at hper; exact hper
      · have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : k = 2 * m + 1)
        refine (hψ_cont2.comp hshift_cont.continuousOn
          fun s hs ↦ ⟨by rw [hk_cast] at hs; linarith [hs.1],
            by rw [hk_cast] at hs; linarith [hs.2]⟩).congr fun s _ ↦ ?_
        change ψ s = ψ (s - (m : ℝ) * (2 * Real.pi))
        have hper := hψ_per_int m (s - (m : ℝ) * (2 * Real.pi))
        have harg : (s - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) = s := by ring
        rw [harg] at hper; exact hper
    have hnhds : Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∈ 𝓝 θ :=
      Ioo_mem_nhds hlt1 hlt2
    have hτd : HasDerivAt τ (ψ θ) θ :=
      intervalIntegral.integral_hasDerivAt_right (hψ_int 0 θ)
        (hψ_on.stronglyMeasurableAtFilter isOpen_Ioo θ ⟨hlt1, hlt2⟩) (hψ_on.continuousAt hnhds)
    have hψ_ne : ψ θ ≠ 0 := by
      have hb := (hψ_bounds θ).2
      have hp : 0 < 1 / Mω := div_pos zero_lt_one (by linarith)
      linarith
    have hΘd : HasDerivAt Θ (polarAngularRHS f g ε (ρ θ) θ) t := by
      simpa [ψ, inv_inv] using hΘ_deriv t (ψ θ) hψ_ne hτd
    have hρd : HasDerivAt ρ (thetaReparamRHS f g ε (ρ θ) θ) θ :=
      crossingRadialSol_hasDerivAt_all_non_pi hρ hsin
    have hr_pos : 0 < ρ θ := hrmin.trans (hρ_mem θ).1
    have hang_ne : polarAngularRHS f g ε (ρ θ) θ ≠ 0 :=
      by linarith [(hang_bd ε (ρ θ) θ hε (Set.Ioo_subset_Icc_self (hρ_mem θ))).1]
    have hrt : HasDerivAt (fun s : ℝ ↦ ρ (Θ s)) (polarRadialRHS f g ε (ρ θ) θ) t := by
      have hc := hρd.comp t hΘd
      have hid : thetaReparamRHS f g ε (ρ θ) θ * polarAngularRHS f g ε (ρ θ) θ =
          polarRadialRHS f g ε (ρ θ) θ := by
        rw [thetaReparamRHS_apply]; exact div_mul_cancel₀ _ hang_ne
      rwa [hid] at hc
    have hcost : HasDerivAt (fun s : ℝ ↦ Real.cos (Θ s))
        (-Real.sin θ * polarAngularRHS f g ε (ρ θ) θ) t := (Real.hasDerivAt_cos θ).comp t hΘd
    have hsint : HasDerivAt (fun s : ℝ ↦ Real.sin (Θ s))
        (Real.cos θ * polarAngularRHS f g ε (ρ θ) θ) t := (Real.hasDerivAt_sin θ).comp t hΘd
    have hd1 : HasDerivAt (fun s : ℝ ↦ (γ s).1) (lienardVectorField f g ε (γ t)).1 t := by
      refine (hrt.mul hcost).congr_deriv ?_
      have hj := polar_cart_jacobian_fst f g (ε := ε) (r := ρ θ) (θ := θ) hr_pos.ne'
      dsimp [γ, θ] at hj ⊢
      linarith [show polarRadialRHS f g ε (ρ (Θ t)) (Θ t) * Real.cos (Θ t) +
          ρ (Θ t) * (-Real.sin (Θ t) * polarAngularRHS f g ε (ρ (Θ t)) (Θ t)) =
          polarRadialRHS f g ε (ρ (Θ t)) (Θ t) * Real.cos (Θ t) -
          ρ (Θ t) * Real.sin (Θ t) * polarAngularRHS f g ε (ρ (Θ t)) (Θ t) by ring]
    have hd2 : HasDerivAt (fun s : ℝ ↦ (γ s).2) (lienardVectorField f g ε (γ t)).2 t := by
      refine (hrt.mul hsint).congr_deriv ?_
      have hj := polar_cart_jacobian_snd f g (ε := ε) (r := ρ θ) (θ := θ) hr_pos.ne'
      dsimp [γ, θ] at hj ⊢
      linarith [show polarRadialRHS f g ε (ρ (Θ t)) (Θ t) * Real.sin (Θ t) +
          ρ (Θ t) * (Real.cos (Θ t) * polarAngularRHS f g ε (ρ (Θ t)) (Θ t)) =
          polarRadialRHS f g ε (ρ (Θ t)) (Θ t) * Real.sin (Θ t) +
          ρ (Θ t) * Real.cos (Θ t) * polarAngularRHS f g ε (ρ (Θ t)) (Θ t) by ring]
    exact hd1.prodMk hd2
  have hint1_all : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ (lienardVectorField f g ε (γ s)).1) volume a b := fun a b ↦
    (continuous_snd.comp hγ_cont).intervalIntegrable a b
  have hint2_all : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ (lienardVectorField f g ε (γ s)).2) volume a b :=
    intervalIntegrable_lienardVectorField_snd hγ_cont
  have hsingle : ∀ x y : ℝ, x ≤ y → (∀ s ∈ Set.Ioo x y, Real.sin (Θ s) ≠ 0) →
      (γ y).1 - (γ x).1 = ∫ s in x..y, (lienardVectorField f g ε (γ s)).1 ∧
      (γ y).2 - (γ x).2 = ∫ s in x..y, (lienardVectorField f g ε (γ s)).2 := by
    intro x y hxy hsin_ioo
    refine ⟨?_, ?_⟩
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        (continuous_fst.comp hγ_cont).continuousOn
        (fun s hs ↦ ((hγ_deriv s (hsin_ioo s hs)).fst)) (hint1_all x y)).symm
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        (continuous_snd.comp hγ_cont).continuousOn
        (fun s hs ↦ ((hγ_deriv s (hsin_ioo s hs)).snd)) (hint2_all x y)).symm
  have hchain : ∀ (n : ℕ) (k : ℤ) (x y : ℝ), x ≤ y →
      (k : ℝ) * Real.pi ≤ Θ y → Θ x ≤ ((k + (n : ℤ) : ℤ) : ℝ) * Real.pi →
      (γ y).1 - (γ x).1 = ∫ s in x..y, (lienardVectorField f g ε (γ s)).1 ∧
      (γ y).2 - (γ x).2 = ∫ s in x..y, (lienardVectorField f g ε (γ s)).2 := by
    intro n
    induction n with
    | zero =>
        intro k x y hxy hlo hhi
        simp only [Nat.cast_zero, add_zero] at hhi
        have hΘeq : Θ x = Θ y := le_antisymm (hhi.trans hlo) (hΘ_anti.antitone hxy)
        have hxy_eq : x = y := by
          have h := congrArg τ hΘeq; rwa [hτΘ, hτΘ] at h
        subst hxy_eq; simp
    | succ n ih =>
        intro k x y hxy hlo hhi
        let c := τ (((k + (n : ℤ) : ℤ) : ℝ) * Real.pi)
        have hΘc : Θ c = ((k + (n : ℤ) : ℤ) : ℝ) * Real.pi := hΘτ _
        have hsin_upper : ∀ {u v : ℝ},
            ((k + (n : ℤ) : ℤ) : ℝ) * Real.pi ≤ Θ v →
            Θ u ≤ ((k + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi →
            ∀ s ∈ Set.Ioo u v, Real.sin (Θ s) ≠ 0 := by
          intro u v hlv hhu s hs h0
          rw [Real.sin_eq_zero_iff] at h0
          obtain ⟨m, hm⟩ := h0
          have hlt1 : ((k + (n : ℤ) : ℤ) : ℝ) < (m : ℝ) := by
            have := lt_of_le_of_lt hlv (hΘ_anti hs.2)
            rw [← hm] at this; exact lt_of_mul_lt_mul_right this Real.pi_pos.le
          have hlt2 : (m : ℝ) < ((k + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            have := lt_of_lt_of_le (hΘ_anti hs.1) hhu
            rw [← hm] at this; exact lt_of_mul_lt_mul_right this Real.pi_pos.le
          have hm1 : k + (n : ℤ) < m := by exact_mod_cast hlt1
          have hm2 : m < k + ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hlt2
          omega
        rcases le_or_gt y c with hyc | hcy
        · have hlo' : ((k + (n : ℤ) : ℤ) : ℝ) * Real.pi ≤ Θ y := by
            rw [← hΘc]; exact hΘ_anti.antitone hyc
          exact hsingle x y hxy (hsin_upper hlo' hhi)
        · rcases le_or_gt c x with hcx | hxc
          · have hhi' : Θ x ≤ ((k + (n : ℤ) : ℤ) : ℝ) * Real.pi := by
              rw [← hΘc]; exact hΘ_anti.antitone hcx
            exact ih k x y hxy hlo hhi'
          · have hleft := hsingle x c hxc.le (hsin_upper (le_of_eq hΘc.symm) hhi)
            have hright := ih k c y hcy.le hlo (le_of_eq hΘc)
            refine ⟨?_, ?_⟩
            · rw [← intervalIntegral.integral_add_adjacent_intervals
                (hint1_all x c) (hint1_all c y)]
              linarith [hleft.1, hright.1]
            · rw [← intervalIntegral.integral_add_adjacent_intervals
                (hint2_all x c) (hint2_all c y)]
              linarith [hleft.2, hright.2]
  have hγ_sol_le : ∀ x y : ℝ, x ≤ y →
      (γ y).1 - (γ x).1 = ∫ s in x..y, (lienardVectorField f g ε (γ s)).1 ∧
      (γ y).2 - (γ x).2 = ∫ s in x..y, (lienardVectorField f g ε (γ s)).2 := by
    intro x y hxy
    let k : ℤ := ⌊Θ y / Real.pi⌋
    let m : ℤ := ⌈Θ x / Real.pi⌉
    have hlo : (k : ℝ) * Real.pi ≤ Θ y := by
      have := Int.floor_le (Θ y / Real.pi); rwa [le_div_iff₀ Real.pi_pos] at this
    have hhi : Θ x ≤ (m : ℝ) * Real.pi := by
      have := Int.le_ceil (Θ x / Real.pi); rwa [div_le_iff₀ Real.pi_pos] at this
    have hkm : k ≤ m := by
      have : (k : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi := hlo.trans ((hΘ_anti.antitone hxy).trans hhi)
      exact_mod_cast le_of_mul_le_mul_right this Real.pi_pos
    let n : ℕ := Int.toNat (m - k)
    have hmn : (k + (n : ℤ) : ℤ) = m := by dsimp [n]; omega
    exact hchain n k x y hxy hlo (by rwa [hmn])
  have hγ_sol : IsDiscontinuousLienardSol f g ε γ := by
    refine ⟨hγ_cont, fun t₀ t ↦ ?_⟩
    rcases le_total t₀ t with hle | hge
    · exact hγ_sol_le t₀ t hle
    · obtain ⟨h1, h2⟩ := hγ_sol_le t t₀ hge
      rw [intervalIntegral.integral_symm t₀ t] at h1 h2
      refine ⟨by linarith, by linarith⟩
  refine ⟨⟨γ, T, hT_pos, hγ_sol, hγ_per, hγ_nontriv, hrange_eq⟩, ?_⟩
  rintro p ⟨θ, rfl⟩
  dsimp only
  have hmem := hρ_mem θ
  have hr_pos : 0 < ρ θ := hrmin.trans hmem.1
  have hsq_eq : (polarToCart (ρ θ) θ).1 ^ 2 + (polarToCart (ρ θ) θ).2 ^ 2 = (ρ θ) ^ 2 := by
    simp only [polarToCart_apply]
    calc (ρ θ * Real.cos θ) ^ 2 + (ρ θ * Real.sin θ) ^ 2
        = (ρ θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (ρ θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [Set.mem_ofPred_eq, hsq_eq]
  exact ⟨sq_lt_sq.mpr (by rw [abs_of_pos hrmin, abs_of_pos hr_pos]; exact hmem.1),
    sq_lt_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos (hrmin.trans hrmax)]; exact hmem.2)⟩


end Papers.arxiv_2307_09599

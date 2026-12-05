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

public import Papers.arxiv_2307_09599.LimitCycleLift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orbit Isolation and Bifurcation of Limit Cycles from the Linear Center

Proves that any periodic orbit of the discontinuous generalized Liénard system lying inside
an annular neighborhood of a simple positive root $a > 0$ of $F_0$ lifts to a $2\pi$-periodic
crossing radial solution, establishing isolation and bifurcation of limit-cycle families from
circles of the unperturbed linear center.

## Main declarations

* `Papers.«arxiv-2307.09599».lifting_crossingRadialSol_to_limitCycle`:
  Lifts a simple positive zero $a > 0$ of `averagedFunc f g` to a unique isolated Cartesian
  limit cycle $\Gamma$ inside the annulus $\{(x, y) \mid (a - \delta)^2 < x^2 + y^2 <
  (a + \delta)^2\}$.
* `Papers.«arxiv-2307.09599».bifurcatesFromCenterCircle_of_simple_root`,
  `Papers.«arxiv-2307.09599».bifurcatesFromCenterCircle_of_forall_simple_roots`:
  Constructs bifurcating limit-cycle families $\Gamma(\varepsilon)$ from simple positive zeros of
  $F_0$, preserving pairwise disjointness for multiple roots.

## Source correspondence

- `main.tex` (`arXiv:2307.09599`), Section 3 (`main.tex:188-302`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2307_09599

/-! ### 2. Reverse Lift: Cartesian Periodic Orbit in an Annulus to Crossing Radial Solution -/

private lemma periodicOrbit_in_annulus_eq_crossingRadial_range {f g : ℝ[X]} {rmin rmax ε : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax)
    {ε₁ MA L : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ rmin / (2 * (MA + 1)))
    (hMA : 0 ≤ MA) (hL : 0 ≤ L) (hε : |ε| < ε₁)
    (hMA_bd : ∀ r θ : ℝ, r ∈ Set.Icc rmin rmax → |polarPerturbation f g r θ| ≤ MA)
    (hcart_bd : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ rmax ^ 2 →
      |x * f.eval x * y + Real.sign y * x * g.eval x| ≤ Real.sqrt (x ^ 2 + y ^ 2) * MA)
    (hang_bd : ∀ ε r θ : ℝ, |ε| < ε₁ → r ∈ Set.Icc rmin rmax →
      polarAngularRHS f g ε r θ ≤ -1 / 2)
    (hlip_rhs : ∀ ε θ r₁ r₂ : ℝ, |ε| < ε₁ → Real.sin θ ≠ 0 →
      r₁ ∈ Set.Icc rmin rmax → r₂ ∈ Set.Icc rmin rmax →
      |thetaReparamRHS f g ε r₁ θ - thetaReparamRHS f g ε r₂ θ| ≤ L * |r₁ - r₂|)
    {Γ' : Set (ℝ × ℝ)} (hΓ' : IsPeriodicOrbit f g ε Γ')
    (hΓ'_sub : Γ' ⊆ {p : ℝ × ℝ | rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2}) :
    ∃ ρ' : ℝ → ℝ, IsCrossingRadialSol f g ε ρ' ∧
      (∀ θ : ℝ, ρ' θ ∈ Set.Ioo rmin rmax) ∧
      Set.range (fun θ ↦ polarToCart (ρ' θ) θ) = Γ' := by
  obtain ⟨γ', T', hT'_pos, hγ'_sol, hγ'_per, _, hγ'_range⟩ := hΓ'
  have hγ'_ann : ∀ t : ℝ, rmin ^ 2 < (γ' t).1 ^ 2 + (γ' t).2 ^ 2 ∧
      (γ' t).1 ^ 2 + (γ' t).2 ^ 2 < rmax ^ 2 := fun t ↦ hΓ'_sub (hγ'_range ▸ ⟨t, rfl⟩)
  let r' : ℝ → ℝ := fun t ↦ Real.sqrt ((γ' t).1 ^ 2 + (γ' t).2 ^ 2)
  have hr'_cont : Continuous r' :=
    (((continuous_fst.comp hγ'_sol.1).pow 2).add ((continuous_snd.comp hγ'_sol.1).pow 2)).sqrt
  have hr'_sq : ∀ t : ℝ, (r' t) ^ 2 = (γ' t).1 ^ 2 + (γ' t).2 ^ 2 := fun t ↦
    Real.sq_sqrt (by positivity)
  have hr'_mem : ∀ t : ℝ, r' t ∈ Set.Ioo rmin rmax := by
    intro t
    have ha := hγ'_ann t
    constructor
    · have h1 : Real.sqrt (rmin ^ 2) < r' t := Real.sqrt_lt_sqrt (sq_nonneg rmin) ha.1
      rwa [Real.sqrt_sq hrmin.le] at h1
    · have h2 : r' t < Real.sqrt (rmax ^ 2) := Real.sqrt_lt_sqrt (by positivity) ha.2
      rwa [Real.sqrt_sq (hrmin.trans hrmax).le] at h2
  have hr'_per : Function.Periodic r' T' := fun t ↦ by dsimp [r']; rw [hγ'_per t]
  let Mω := 1 + (ε₁ / rmin) * MA
  have hMω : 1 / 2 ≤ Mω := by
    dsimp [Mω]; linarith [show 0 ≤ (ε₁ / rmin) * MA by positivity]
  let Ω' : ℝ → ℝ := fun t ↦ -1 - (ε / (r' t) ^ 2) *
    ((γ' t).1 * f.eval (γ' t).1 * (γ' t).2 + Real.sign (γ' t).2 * (γ' t).1 * g.eval (γ' t).1)
  have hΩ'_bounds : ∀ t : ℝ, -Mω ≤ Ω' t ∧ Ω' t ≤ -1 / 2 := by
    intro t
    have hrm := hr'_mem t
    have hr_pos : 0 < r' t := hrmin.trans hrm.1
    have hc := hcart_bd (γ' t).1 (γ' t).2 (hγ'_ann t).2.le
    have hdiv_le : |(ε / (r' t) ^ 2) * ((γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
        Real.sign (γ' t).2 * (γ' t).1 * g.eval (γ' t).1)| ≤ (ε₁ / rmin) * MA := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hr_pos]
      have hnum : |ε| * |(γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
          Real.sign (γ' t).2 * (γ' t).1 * g.eval (γ' t).1| ≤ ε₁ * (r' t * MA) :=
        mul_le_mul hε.le hc (abs_nonneg _) hε₁.le
      calc |ε| / (r' t) ^ 2 * |(γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
            Real.sign (γ' t).2 * (γ' t).1 * g.eval (γ' t).1|
          = (|ε| * |(γ' t).1 * f.eval (γ' t).1 * (γ' t).2 +
              Real.sign (γ' t).2 * (γ' t).1 * g.eval (γ' t).1|) / (r' t) ^ 2 := by ring
        _ ≤ (ε₁ * (r' t * MA)) / (r' t) ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
        _ = (ε₁ * MA) / r' t := by rw [sq]; field_simp [hr_pos.ne']
        _ ≤ (ε₁ * MA) / rmin := div_le_div₀ (by positivity) le_rfl hrmin hrm.1.le
        _ = (ε₁ / rmin) * MA := by ring
    have hhalf : (ε₁ / rmin) * MA ≤ 1 / 2 := by
      have h1 : ε₁ * MA ≤ rmin / 2 := by
        have hpos : 0 < 2 * (MA + 1) := by positivity
        have hmul : ε₁ * (2 * (MA + 1)) ≤ rmin := (le_div_iff₀ hpos).mp hε₁_le
        nlinarith [hrmin.le, hMA]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hrmin two_pos]
      linarith
    have hab := abs_le.mp hdiv_le
    dsimp [Ω', Mω]
    exact ⟨by linarith, by linarith⟩
  have hΩ'_abs : ∀ t : ℝ, |Ω' t| ≤ Mω := fun t ↦ abs_le.mpr
    ⟨(hΩ'_bounds t).1, by linarith [(hΩ'_bounds t).2, hMω]⟩
  have hΩ'_per : Function.Periodic Ω' T' := fun t ↦ by
    dsimp [Ω']; rw [hγ'_per t, hr'_per t]
  have hΩ'_int : ∀ a b : ℝ, IntervalIntegrable Ω' volume a b := by
    intro a b
    have hmeas : Measurable Ω' := by
      dsimp [Ω']
      exact measurable_const.sub ((measurable_const.div (hr'_cont.measurable.pow_const 2)).mul
        ((((continuous_fst.comp hγ'_sol.1).measurable.mul
          (f.continuous.comp (continuous_fst.comp hγ'_sol.1)).measurable).mul
          (continuous_snd.comp hγ'_sol.1).measurable).add
          (((measurable_real_sign.comp (continuous_snd.comp hγ'_sol.1).measurable).mul
            (continuous_fst.comp hγ'_sol.1).measurable).mul
            (g.continuous.comp (continuous_fst.comp hγ'_sol.1)).measurable)))
    exact ⟨Integrable.of_bound hmeas.aestronglyMeasurable Mω
        (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact hΩ'_abs s),
      Integrable.of_bound hmeas.aestronglyMeasurable Mω
        (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact hΩ'_abs s)⟩
  have hunit0 : ((γ' 0).1 / r' 0) ^ 2 + ((γ' 0).2 / r' 0) ^ 2 = 1 := by
    have hr0_ne : r' 0 ≠ 0 := (hrmin.trans (hr'_mem 0).1).ne'
    have hsq0 : (r' 0) ^ 2 = (γ' 0).1 ^ 2 + (γ' 0).2 ^ 2 := hr'_sq 0
    field_simp [hr0_ne]; linarith
  obtain ⟨θ₀, _, hcos0, hsin0⟩ := exists_unit_cos_sin hunit0
  let θ' : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, Ω' s
  have hθ'_cont : Continuous θ' :=
    continuous_const.add (intervalIntegral.continuous_primitive (fun a b ↦ hΩ'_int a b) 0)
  have hθ'_lip : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      -Mω * (t₂ - t₁) ≤ θ' t₂ - θ' t₁ ∧ θ' t₂ - θ' t₁ ≤ -(1 / 2) * (t₂ - t₁) := by
    intro t₁ t₂ hle
    have hdiff : θ' t₂ - θ' t₁ = ∫ s in t₁..t₂, Ω' s := by
      dsimp [θ']
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (hΩ'_int 0 t₁) (hΩ'_int t₁ t₂)).symm
      linarith
    rw [hdiff]
    constructor
    · have h1 : (∫ _ in t₁..t₂, -Mω) ≤ ∫ s in t₁..t₂, Ω' s :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const (hΩ'_int t₁ t₂)
          (fun s _ ↦ (hΩ'_bounds s).1)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    · have h2 : (∫ s in t₁..t₂, Ω' s) ≤ ∫ _ in t₁..t₂, -(1 / 2 : ℝ) :=
        intervalIntegral.integral_mono_on hle (hΩ'_int t₁ t₂) intervalIntegrable_const
          (fun s _ ↦ by linarith [(hΩ'_bounds s).2])
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h2
  have hθ'_shift : ∀ t : ℝ, θ' (t + T') = θ' t + (θ' T' - θ' 0) := by
    intro t
    have h1 : θ' (t + T') - θ' t = ∫ s in t..(t + T'), Ω' s := by
      dsimp [θ']
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (hΩ'_int 0 t) (hΩ'_int t (t + T'))).symm
      linarith
    have h2 : θ' T' - θ' 0 = ∫ s in (0 : ℝ)..T', Ω' s := by simp [θ']
    have hcomp : (∫ x in (0 : ℝ)..T', Ω' (x + t)) = ∫ x in t..(t + T'), Ω' x := by
      have hsub := intervalIntegral.integral_comp_add_right Ω' t (a := 0) (b := T')
      simp [add_comm]
    have hshift : (∫ x in (0 : ℝ)..T', Ω' (x + t)) = ∫ x in (0 : ℝ)..T', Ω' x := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hΩ'_int 0 t) (hΩ'_int t (t + T'))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hΩ'_int 0 T') (hΩ'_int T' (t + T'))
      have htail : (∫ x in T'..(t + T'), Ω' x) = ∫ x in (0 : ℝ)..t, Ω' x := by
        have hsub := intervalIntegral.integral_comp_add_right Ω' T' (a := 0) (b := t)
        have hcongr : (∫ x in (0 : ℝ)..t, Ω' (x + T')) = ∫ x in (0 : ℝ)..t, Ω' x :=
          intervalIntegral.integral_congr fun x _ ↦ hΩ'_per x
        rw [zero_add, hcongr] at hsub
        simpa [add_comm] using hsub.symm
      linarith
    linarith
  have hderiv_open : ∀ t : ℝ, (γ' t).2 ≠ 0 →
      HasDerivAt γ' (lienardVectorField f g ε (γ' t)) t ∧ HasDerivAt θ' (Ω' t) t := by
    intro t hy_ne
    have hsgn_ev : (fun s ↦ Real.sign (γ' s).2) =ᶠ[𝓝 t] fun _ ↦ Real.sign (γ' t).2 := by
      rcases lt_or_gt_of_ne hy_ne with hneg | hpos
      · filter_upwards [(continuous_snd.comp hγ'_sol.1).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds hneg)] with s hs
        rw [Real.sign_of_neg (show (γ' s).2 < 0 from hs), Real.sign_of_neg hneg]
      · filter_upwards [(continuous_snd.comp hγ'_sol.1).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hpos)] with s hs
        rw [Real.sign_of_pos (show 0 < (γ' s).2 from hs), Real.sign_of_pos hpos]
    have hvf_cont : ContinuousAt (fun s ↦ lienardVectorField f g ε (γ' s)) t := by
      have hc1 : ContinuousAt (fun s ↦ (γ' s).2) t := (continuous_snd.comp hγ'_sol.1).continuousAt
      have hc2 : ContinuousAt (fun s ↦ -(γ' s).1 - ε * (f.eval (γ' s).1 * (γ' s).2 +
          Real.sign (γ' t).2 * g.eval (γ' s).1)) t :=
        ((continuous_fst.comp hγ'_sol.1).neg.sub (continuous_const.mul
          (((f.continuous.comp (continuous_fst.comp hγ'_sol.1)).mul
            (continuous_snd.comp hγ'_sol.1)).add
            (continuous_const.mul
              (g.continuous.comp (continuous_fst.comp hγ'_sol.1)))))).continuousAt
      refine (hc1.prodMk hc2).congr ?_
      filter_upwards [hsgn_ev] with s hs
      dsimp [lienardVectorField_apply]; rw [hs]
    have hΩ_cont : ContinuousAt Ω' t := by
      have hc : ContinuousAt (fun s ↦ -1 - (ε / (r' s) ^ 2) *
          ((γ' s).1 * f.eval (γ' s).1 * (γ' s).2 +
            Real.sign (γ' t).2 * (γ' s).1 * g.eval (γ' s).1)) t := by
        refine (continuousOn_const.sub (((continuousOn_const.div (hr'_cont.pow 2).continuousOn
          (fun s _ ↦ pow_ne_zero 2 (hrmin.trans (hr'_mem s).1).ne')).mul
          ((((continuous_fst.comp hγ'_sol.1).mul
            (f.continuous.comp (continuous_fst.comp hγ'_sol.1))).mul
            (continuous_snd.comp hγ'_sol.1)).add
            ((continuous_const.mul (continuous_fst.comp hγ'_sol.1)).mul
              (g.continuous.comp (continuous_fst.comp hγ'_sol.1)))).continuousOn))).continuousAt
          Filter.univ_mem
      refine hc.congr ?_
      filter_upwards [hsgn_ev] with s hs
      dsimp [Ω']; rw [hs]
    have hU_open : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
        ∀ s ∈ U, Real.sign (γ' s).2 = Real.sign (γ' t).2 := by
      rcases lt_or_gt_of_ne hy_ne with hneg | hpos
      · refine ⟨(fun s ↦ (γ' s).2) ⁻¹' Set.Iio 0,
          isOpen_Iio.preimage (continuous_snd.comp hγ'_sol.1), hneg, fun s hs ↦ ?_⟩
        rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
      · refine ⟨(fun s ↦ (γ' s).2) ⁻¹' Set.Ioi 0,
          isOpen_Ioi.preimage (continuous_snd.comp hγ'_sol.1), hpos, fun s hs ↦ ?_⟩
        rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
    obtain ⟨U, hU_open, htU, hU_sgn⟩ := hU_open
    refine ⟨?_, ?_⟩
    · have hint1 : ∀ a b : ℝ, IntervalIntegrable
          (fun s ↦ (lienardVectorField f g ε (γ' s)).1) volume a b := fun a b ↦
        (continuous_snd.comp hγ'_sol.1).intervalIntegrable a b
      have hint2 : ∀ a b : ℝ, IntervalIntegrable
          (fun s ↦ (lienardVectorField f g ε (γ' s)).2) volume a b :=
        intervalIntegrable_lienardVectorField_snd hγ'_sol.1
      have hd1 : HasDerivAt (fun s ↦ (γ' s).1) (lienardVectorField f g ε (γ' t)).1 t := by
        have hc1 : ContinuousAt (fun s ↦ (lienardVectorField f g ε (γ' s)).1) t :=
          continuous_fst.continuousAt.comp hvf_cont
        have hprim := intervalIntegral.integral_hasDerivAt_right (hint1 t t)
          ((continuous_snd.comp hγ'_sol.1).continuousOn.stronglyMeasurableAtFilter
            isOpen_univ t (Set.mem_univ t)) hc1
        have hcongr : (fun s ↦ ∫ w in t..s, (lienardVectorField f g ε (γ' w)).1) =
            fun s ↦ (γ' s).1 - (γ' t).1 := funext fun s ↦ ((hγ'_sol.2 t s).1).symm
        rw [hcongr] at hprim
        simpa using hprim.add_const (γ' t).1
      have hd2 : HasDerivAt (fun s ↦ (γ' s).2) (lienardVectorField f g ε (γ' t)).2 t := by
        have hc2 : ContinuousAt (fun s ↦ (lienardVectorField f g ε (γ' s)).2) t :=
          continuous_snd.continuousAt.comp hvf_cont
        have h2_on : ContinuousOn (fun s ↦ (lienardVectorField f g ε (γ' s)).2) U := by
          have hc_cont : Continuous (fun s ↦ -(γ' s).1 - ε * (f.eval (γ' s).1 * (γ' s).2 +
              Real.sign (γ' t).2 * g.eval (γ' s).1)) :=
            (continuous_fst.comp hγ'_sol.1).neg.sub (continuous_const.mul
              (((f.continuous.comp (continuous_fst.comp hγ'_sol.1)).mul
                (continuous_snd.comp hγ'_sol.1)).add
                (continuous_const.mul (g.continuous.comp (continuous_fst.comp hγ'_sol.1)))))
          exact hc_cont.continuousOn.congr fun s hs ↦ by
            rw [lienardVectorField_apply, hU_sgn s hs]
        have hprim := intervalIntegral.integral_hasDerivAt_right (hint2 t t)
          (h2_on.stronglyMeasurableAtFilter hU_open t htU) hc2
        have hcongr : (fun s ↦ ∫ w in t..s, (lienardVectorField f g ε (γ' w)).2) =
            fun s ↦ (γ' s).2 - (γ' t).2 := funext fun s ↦ ((hγ'_sol.2 t s).2).symm
        rw [hcongr] at hprim
        simpa using hprim.add_const (γ' t).2
      exact hd1.prodMk hd2
    · have hΩ_on : ContinuousOn Ω' U := by
        have hc_on : ContinuousOn (fun s ↦ -1 - (ε / (r' s) ^ 2) *
            ((γ' s).1 * f.eval (γ' s).1 * (γ' s).2 +
              Real.sign (γ' t).2 * (γ' s).1 * g.eval (γ' s).1)) U :=
          continuousOn_const.sub ((continuousOn_const.div (hr'_cont.pow 2).continuousOn
            (fun s _ ↦ pow_ne_zero 2 (hrmin.trans (hr'_mem s).1).ne')).mul
            ((((continuous_fst.comp hγ'_sol.1).mul
              (f.continuous.comp (continuous_fst.comp hγ'_sol.1))).mul
              (continuous_snd.comp hγ'_sol.1)).add
              ((continuous_const.mul (continuous_fst.comp hγ'_sol.1)).mul
                (g.continuous.comp (continuous_fst.comp hγ'_sol.1)))).continuousOn)
        exact hc_on.congr fun s hs ↦ by dsimp [Ω']; rw [hU_sgn s hs]
      have hprim := intervalIntegral.integral_hasDerivAt_right (hΩ'_int 0 t)
        (hΩ_on.stronglyMeasurableAtFilter hU_open t htU) hΩ_cont
      simpa [θ'] using hprim.const_add θ₀
  have hP_bd : ∀ w : ℝ,
      |f.eval (γ' w).1 * (γ' w).2 + Real.sign (γ' w).2 * g.eval (γ' w).1| ≤ MA := by
    intro w
    have hrw_ne : r' w ≠ 0 := (hrmin.trans (hr'_mem w).1).ne'
    have hunit_w : ((γ' w).1 / r' w) ^ 2 + ((γ' w).2 / r' w) ^ 2 = 1 := by
      have hsq_w : (r' w) ^ 2 = (γ' w).1 ^ 2 + (γ' w).2 ^ 2 := hr'_sq w
      field_simp [hrw_ne]; linarith
    obtain ⟨φ, _, hcosφ, hsinφ⟩ := exists_unit_cos_sin hunit_w
    have hxφ : r' w * Real.cos φ = (γ' w).1 := by
      rw [hcosφ]; field_simp [hrw_ne]
    have hyφ : r' w * Real.sin φ = (γ' w).2 := by
      rw [hsinφ]; field_simp [hrw_ne]
    have hbd := hMA_bd (r' w) φ (Set.Ioo_subset_Icc_self (hr'_mem w))
    rw [polarPerturbation_apply, hxφ, hyφ] at hbd
    exact hbd
  let u : ℝ → ℝ := fun t ↦ (γ' t).1 * Real.sin (θ' t) - (γ' t).2 * Real.cos (θ' t)
  let v : ℝ → ℝ := fun t ↦ (γ' t).1 * Real.cos (θ' t) + (γ' t).2 * Real.sin (θ' t)
  have hu_cont : Continuous u :=
    ((continuous_fst.comp hγ'_sol.1).mul (Real.continuous_sin.comp hθ'_cont)).sub
      ((continuous_snd.comp hγ'_sol.1).mul (Real.continuous_cos.comp hθ'_cont))
  have hv_cont : Continuous v :=
    ((continuous_fst.comp hγ'_sol.1).mul (Real.continuous_cos.comp hθ'_cont)).add
      ((continuous_snd.comp hγ'_sol.1).mul (Real.continuous_sin.comp hθ'_cont))
  let A_u : ℝ → ℝ := fun t ↦
    -(ε * (f.eval (γ' t).1 * (γ' t).2 + Real.sign (γ' t).2 * g.eval (γ' t).1) * (γ' t).2) /
      (r' t) ^ 2
  have hA_u_bd : ∀ t : ℝ, |A_u t| ≤ 1 := by
    intro t
    have hrm := hr'_mem t
    have hr_pos : 0 < r' t := hrmin.trans hrm.1
    have hy_le : |(γ' t).2| ≤ r' t := by
      have h1 : |(γ' t).2| ≤ Real.sqrt ((γ' t).2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      have h2 : Real.sqrt ((γ' t).2 ^ 2) ≤ Real.sqrt ((γ' t).1 ^ 2 + (γ' t).2 ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (γ' t).1))
      exact h1.trans (h2.trans_eq rfl)
    have hhalf : (ε₁ / rmin) * MA ≤ 1 / 2 := by
      have h1 : ε₁ * MA ≤ rmin / 2 := by
        have hpos : 0 < 2 * (MA + 1) := by positivity
        have hmul : ε₁ * (2 * (MA + 1)) ≤ rmin := (le_div_iff₀ hpos).mp hε₁_le
        nlinarith [hrmin.le, hMA]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hrmin two_pos]
      linarith
    dsimp [A_u]
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_pos hr_pos]
    have hnum : |ε| * |f.eval (γ' t).1 * (γ' t).2 + Real.sign (γ' t).2 * g.eval (γ' t).1| *
        |(γ' t).2| ≤ ε₁ * MA * r' t := by
      refine mul_le_mul (mul_le_mul hε.le (hP_bd t) (abs_nonneg _) hε₁.le) hy_le
        (abs_nonneg _) (mul_nonneg hε₁.le hMA)
    calc (|ε| * |f.eval (γ' t).1 * (γ' t).2 + Real.sign (γ' t).2 * g.eval (γ' t).1| *
          |(γ' t).2|) / (r' t) ^ 2
        ≤ (ε₁ * MA * r' t) / (r' t) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
      _ = (ε₁ * MA) / r' t := by rw [sq]; field_simp [hr_pos.ne']
      _ ≤ (ε₁ * MA) / rmin := div_le_div₀ (by positivity) le_rfl hrmin hrm.1.le
      _ = (ε₁ / rmin) * MA := by ring
      _ ≤ 1 / 2 := hhalf
      _ ≤ 1 := by norm_num
  have hu_deriv : ∀ t : ℝ, (γ' t).2 ≠ 0 → HasDerivAt u (A_u t * u t) t := by
    intro t hy_ne
    obtain ⟨hγd, hθd⟩ := hderiv_open t hy_ne
    have h1 := (by simpa using hγd.hasFDerivAt.fst.hasDerivAt :
      HasDerivAt (fun s ↦ (γ' s).1) (lienardVectorField f g ε (γ' t)).1 t).mul
      ((Real.hasDerivAt_sin (θ' t)).comp t hθd)
    have h2 := (by simpa using hγd.hasFDerivAt.snd.hasDerivAt :
      HasDerivAt (fun s ↦ (γ' s).2) (lienardVectorField f g ε (γ' t)).2 t).mul
      ((Real.hasDerivAt_cos (θ' t)).comp t hθd)
    refine (h1.sub h2).congr_deriv ?_
    have hr_ne : r' t ≠ 0 := (hrmin.trans (hr'_mem t).1).ne'
    have hsq : (r' t) ^ 2 = (γ' t).1 ^ 2 + (γ' t).2 ^ 2 := hr'_sq t
    change (lienardVectorField f g ε (γ' t)).1 * Real.sin (θ' t) +
        (γ' t).1 * (Real.cos (θ' t) * Ω' t) -
      ((lienardVectorField f g ε (γ' t)).2 * Real.cos (θ' t) +
        (γ' t).2 * (-Real.sin (θ' t) * Ω' t)) = A_u t * u t
    rw [lienardVectorField_apply]
    dsimp [Ω', A_u, u]
    field_simp [hr_ne]
    rw [hsq]
    ring
  have hzero_isolated : ∀ t₀ : ℝ, (γ' t₀).2 = 0 →
      ∃ η > 0, ∀ s ∈ Metric.ball t₀ η, s ≠ t₀ → (γ' s).2 ≠ 0 := by
    intro t₀ hy0
    have hx_sq : (γ' t₀).1 ^ 2 > rmin ^ 2 := by
      have := (hγ'_ann t₀).1; rw [hy0] at this; linarith
    have hx_abs : rmin < |(γ' t₀).1| := by
      rw [← Real.sqrt_sq hrmin.le, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hx_sq
    have hcont1 : ContinuousAt (fun s ↦ (γ' s).1) t₀ :=
      (continuous_fst.comp hγ'_sol.1).continuousAt
    rw [Metric.continuousAt_iff] at hcont1
    obtain ⟨η, hη_pos, hη_ball⟩ := hcont1 (rmin / 4) (by positivity)
    refine ⟨η, hη_pos, fun s hs hs_ne hys ↦ ?_⟩
    have hε_lt : |ε| * (2 * (MA + 1)) < rmin := by
      have hpos : 0 < 2 * (MA + 1) := by positivity
      exact (lt_div_iff₀ hpos).mp (hε.trans_le hε₁_le)
    have hvf_sign : ∀ w ∈ Set.uIcc t₀ s,
        (0 < (γ' t₀).1 → (lienardVectorField f g ε (γ' w)).2 ≤ -(rmin / 4)) ∧
        ((γ' t₀).1 < 0 → rmin / 4 ≤ (lienardVectorField f g ε (γ' w)).2) := by
      intro w hw
      have hw_ball : w ∈ Metric.ball t₀ η := by
        rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
        rcases le_total t₀ s with hts | hst
        · rw [Set.uIcc_of_le hts] at hw
          rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hts)] at *
          linarith [hw.2]
        · rw [Set.uIcc_of_ge hst] at hw
          rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hst)] at *
          linarith [hw.1]
      have hx_close : |(γ' w).1 - (γ' t₀).1| < rmin / 4 := by
        simpa [Real.dist_eq] using hη_ball hw_ball
      have hpert : |ε * (f.eval (γ' w).1 * (γ' w).2 +
          Real.sign (γ' w).2 * g.eval (γ' w).1)| ≤ rmin / 2 := by
        rw [abs_mul]
        have h2 : |ε| * |f.eval (γ' w).1 * (γ' w).2 + Real.sign (γ' w).2 * g.eval (γ' w).1| ≤
            |ε| * MA := mul_le_mul_of_nonneg_left (hP_bd w) (abs_nonneg _)
        have h3 : |ε| * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
        linarith
      have hxc_ab := abs_lt.mp hx_close
      have hp_ab := abs_le.mp hpert
      rw [lienardVectorField_apply]
      rcases lt_or_gt_of_ne (abs_pos.mp (hrmin.trans hx_abs)) with hneg0 | hpos0
      · rw [abs_of_neg hneg0] at hx_abs
        exact ⟨fun h ↦ absurd h (not_lt.mpr hneg0.le), fun _ ↦ by linarith⟩
      · rw [abs_of_pos hpos0] at hx_abs
        exact ⟨fun _ ↦ by linarith, fun h ↦ absurd h (not_lt.mpr hpos0.le)⟩
    have hint2 := intervalIntegrable_lienardVectorField_snd (f := f) (g := g) (ε := ε)
      hγ'_sol.1 t₀ s
    have hdiff := (hγ'_sol.2 t₀ s).2
    rw [hy0, hys, sub_zero] at hdiff
    rcases lt_or_gt_of_ne (abs_pos.mp (hrmin.trans hx_abs)) with hneg0 | hpos0
    · rcases lt_or_gt_of_ne hs_ne with hst | hts
      · have hmono : (∫ _ in s..t₀, rmin / 4) ≤
            ∫ w in s..t₀, (lienardVectorField f g ε (γ' w)).2 :=
          intervalIntegral.integral_mono_on hst.le intervalIntegrable_const hint2.symm
            fun w hw ↦ (hvf_sign w (Set.uIcc_of_ge hst.le ▸ hw)).2 hneg0
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hpos_rhs : 0 < (t₀ - s) * (rmin / 4) := mul_pos (sub_pos.mpr hst) (by positivity)
        rw [intervalIntegral.integral_symm s t₀] at hdiff
        linarith
      · have hmono : (∫ _ in t₀..s, rmin / 4) ≤
            ∫ w in t₀..s, (lienardVectorField f g ε (γ' w)).2 :=
          intervalIntegral.integral_mono_on hts.le intervalIntegrable_const hint2
            fun w hw ↦ (hvf_sign w (Set.uIcc_of_le hts.le ▸ hw)).2 hneg0
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hpos_rhs : 0 < (s - t₀) * (rmin / 4) := mul_pos (sub_pos.mpr hts) (by positivity)
        linarith
    · rcases lt_or_gt_of_ne hs_ne with hst | hts
      · have hmono : (∫ w in s..t₀, (lienardVectorField f g ε (γ' w)).2) ≤
            ∫ _ in s..t₀, -(rmin / 4) :=
          intervalIntegral.integral_mono_on hst.le hint2.symm intervalIntegrable_const
            fun w hw ↦ (hvf_sign w (Set.uIcc_of_ge hst.le ▸ hw)).1 hpos0
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hneg_rhs : (t₀ - s) * -(rmin / 4) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hst) (by linarith)
        rw [intervalIntegral.integral_symm s t₀] at hdiff
        linarith
      · have hmono : (∫ w in t₀..s, (lienardVectorField f g ε (γ' w)).2) ≤
            ∫ _ in t₀..s, -(rmin / 4) :=
          intervalIntegral.integral_mono_on hts.le hint2 intervalIntegrable_const
            fun w hw ↦ (hvf_sign w (Set.uIcc_of_le hts.le ▸ hw)).1 hpos0
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hneg_rhs : (s - t₀) * -(rmin / 4) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hts) (by linarith)
        linarith
  have hu_zero_iff_on : ∀ a b : ℝ, a ≤ b → (u a = 0 → u b = 0) ∧ (u b = 0 → u a = 0) := by
    intro a b hab
    let Z := Set.Icc a b ∩ {s : ℝ | (γ' s).2 = 0}
    have hZ_comp : IsCompact Z :=
      isCompact_Icc.inter_right (isClosed_eq (continuous_snd.comp hγ'_sol.1) continuous_const)
    have hZ_disc : ∀ s ∈ Z, ∃ U ∈ 𝓝 s, U ∩ Z = {s} := by
      intro s hs
      obtain ⟨η, hη, hball⟩ := hzero_isolated s hs.2
      refine ⟨Metric.ball s η, Metric.ball_mem_nhds s hη, ?_⟩
      ext w
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hw1, hw2⟩ ↦ by_contra fun hne ↦ hball w hw1 hne hw2.2, ?_⟩
      rintro rfl
      exact ⟨Metric.mem_ball_self hη, hs⟩
    let U_fun : ℝ → Set ℝ := fun s ↦
      if h : s ∈ Z then Classical.choose (hZ_disc s h) else ∅
    obtain ⟨F, hF_subZ, hF_cov⟩ := hZ_comp.elim_nhds_subcover U_fun fun s hs ↦ by
      simp only [U_fun, hs, ↓reduceDIte]
      exact (Classical.choose_spec (hZ_disc s hs)).1
    have hZ_sub_F : Z ⊆ (F : Set ℝ) := by
      intro s hs
      obtain ⟨w, hwF, hsw⟩ := Set.mem_iUnion₂.mp (hF_cov hs)
      have hwZ : w ∈ Z := hF_subZ w hwF
      simp only [U_fun, hwZ, ↓reduceDIte] at hsw
      have hweq : s = w := by
        have := (Classical.choose_spec (hZ_disc w hwZ)).2
        have hmem : s ∈ Classical.choose (hZ_disc w hwZ) ∩ Z := ⟨hsw, hs⟩
        rwa [this, Set.mem_singleton_iff] at hmem
      rwa [hweq]
    have hZ_fin : Z.Finite := (Finset.finite_toSet F).subset hZ_sub_F
    let S_fin : Finset ℝ := hZ_fin.toFinset
    have h_ind : ∀ (k : ℕ) (x y : ℝ), a ≤ x → x ≤ y → y ≤ b →
        (S_fin.filter (fun s ↦ x < s ∧ s < y)).card = k →
        (u x = 0 → u y = 0) ∧ (u y = 0 → u x = 0) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro x y hax hxy hyb hcard
          by_cases hk0 : k = 0
          · subst hk0
            have hnoZ : ∀ s ∈ Set.Ioo x y, (γ' s).2 ≠ 0 := by
              intro s hs hy0
              have hsZ : s ∈ Z := ⟨⟨hax.trans hs.1.le, hs.2.le.trans hyb⟩, hy0⟩
              have hmem_filt : s ∈ S_fin.filter (fun w ↦ x < w ∧ w < y) :=
                Finset.mem_filter.mpr ⟨hZ_fin.mem_toFinset.mpr hsZ, hs⟩
              rw [Finset.card_eq_zero] at hcard
              rw [hcard] at hmem_filt
              exact Finset.notMem_empty s hmem_filt
            refine ⟨fun hux ↦ ?_, fun huy ↦ ?_⟩
            · exact gronwall_unique_of_lip (K := 1) hxy hu_cont.continuousOn
                continuousOn_const hux
                (v := fun t r ↦ A_u t * r)
                (fun s hs ↦ hu_deriv s (hnoZ s hs))
                (fun s _ ↦ by simpa using hasDerivAt_const s (0 : ℝ))
                (fun s _ ↦ by
                  simp only [mul_zero, sub_zero, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hA_u_bd s) (abs_nonneg _))
                y ⟨hxy, le_rfl⟩
            · let z : ℝ → ℝ := fun w ↦ u (y - w)
              have hz_c : ContinuousOn z (Set.Icc 0 (y - x)) :=
                (hu_cont.comp (continuous_const.sub continuous_id)).continuousOn
              have hz0 : z 0 = (0 : ℝ) := by simp [z, huy]
              have hz_y : z (y - x) = (0 : ℝ) := by
                refine gronwall_unique_of_lip (K := 1) (sub_nonneg.mpr hxy) hz_c
                  continuousOn_const hz0
                  (v := fun t r ↦ -A_u (y - t) * r)
                  (fun w hw ↦ by
                    have hmem : y - w ∈ Set.Ioo x y := ⟨by linarith [hw.2], by linarith [hw.1]⟩
                    have hd := (hu_deriv (y - w) (hnoZ _ hmem)).comp w
                      ((hasDerivAt_const w y).sub (hasDerivAt_id w))
                    have hfn : (u ∘ fun t : ℝ ↦ y - t) = z := rfl
                    rw [hfn, zero_sub, mul_neg_one] at hd
                    simpa [neg_mul] using hd)
                  (fun w _ ↦ by simpa using hasDerivAt_const w (0 : ℝ))
                  (fun w _ ↦ by
                    simp only [mul_zero, sub_zero, abs_mul, abs_neg]
                    exact mul_le_mul_of_nonneg_right (hA_u_bd (y - w)) (abs_nonneg _))
                  (y - x) ⟨sub_nonneg.mpr hxy, le_rfl⟩
              simpa [z, sub_sub_cancel] using hz_y
          · have hne : (S_fin.filter (fun s ↦ x < s ∧ s < y)).Nonempty :=
              Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hk0)
            obtain ⟨c, hc⟩ := hne
            rw [Finset.mem_filter] at hc
            have hlt1 : (S_fin.filter (fun s ↦ x < s ∧ s < c)).card < k := by
              rw [← hcard]
              refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
              · rw [Finset.mem_filter] at hs ⊢
                exact ⟨hs.1, hs.2.1, hs.2.2.trans hc.2.2⟩
              · have hc_mem := hsub (Finset.mem_filter.mpr ⟨hc.1, hc.2⟩)
                rw [Finset.mem_filter] at hc_mem
                linarith [hc_mem.2.2]
            have hlt2 : (S_fin.filter (fun s ↦ c < s ∧ s < y)).card < k := by
              rw [← hcard]
              refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
              · rw [Finset.mem_filter] at hs ⊢
                exact ⟨hs.1, hc.2.1.trans hs.2.1, hs.2.2⟩
              · have hc_mem := hsub (Finset.mem_filter.mpr ⟨hc.1, hc.2⟩)
                rw [Finset.mem_filter] at hc_mem
                linarith [hc_mem.2.1]
            have huc := ih _ hlt1 x c hax hc.2.1.le (hc.2.2.le.trans hyb) rfl
            have huy := ih _ hlt2 c y (hax.trans hc.2.1.le) hc.2.2.le hyb rfl
            exact ⟨fun hux ↦ huy.1 (huc.1 hux), fun huy_eq ↦ huc.2 (huy.2 huy_eq)⟩
    exact h_ind _ a b le_rfl hab le_rfl rfl
  have hu0 : u 0 = 0 := by
    dsimp [u, θ']; simp only [intervalIntegral.integral_same, add_zero]
    have hr0_ne : r' 0 ≠ 0 := (hrmin.trans (hr'_mem 0).1).ne'
    rw [hcos0, hsin0]; field_simp [hr0_ne]; ring
  have hu_all : ∀ t : ℝ, u t = 0 := by
    intro t
    rcases le_total 0 t with h0t | ht0
    · exact (hu_zero_iff_on 0 t h0t).1 hu0
    · exact (hu_zero_iff_on t 0 ht0).2 hu0
  have hv0 : v 0 = r' 0 := by
    dsimp [v, θ']; simp only [intervalIntegral.integral_same, add_zero]
    have hr0_ne : r' 0 ≠ 0 := (hrmin.trans (hr'_mem 0).1).ne'
    have hsq0 : (r' 0) ^ 2 = (γ' 0).1 ^ 2 + (γ' 0).2 ^ 2 := hr'_sq 0
    rw [hcos0, hsin0]; field_simp [hr0_ne]; linarith
  have hv_sq : ∀ t : ℝ, (v t) ^ 2 = (r' t) ^ 2 := by
    intro t
    have hut := hu_all t
    have h1 : (u t) ^ 2 + (v t) ^ 2 = (r' t) ^ 2 := by
      dsimp [u, v]
      calc ((γ' t).1 * Real.sin (θ' t) - (γ' t).2 * Real.cos (θ' t)) ^ 2 +
            ((γ' t).1 * Real.cos (θ' t) + (γ' t).2 * Real.sin (θ' t)) ^ 2
          = ((γ' t).1 ^ 2 + (γ' t).2 ^ 2) * (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by
            ring
        _ = (r' t) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, hr'_sq]
    rw [hut, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h1
    exact h1
  have hv_all : ∀ t : ℝ, v t = r' t := by
    intro t
    by_contra hne
    have hneg : v t = -r' t := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv_sq t) with h1 | h2
      · exact absurd h1 hne
      · exact h2
    have hvt_neg : v t < 0 := by linarith [hrmin.trans (hr'_mem t).1]
    have hv0_pos : 0 < v 0 := by linarith [hrmin.trans (hr'_mem 0).1]
    obtain ⟨s₀, _, hs₀⟩ := intermediate_value_uIcc hv_cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hvt_neg.le, hv0_pos.le⟩))
    have hsq0 := hv_sq s₀
    rw [hs₀, zero_pow (by norm_num : 2 ≠ 0)] at hsq0
    have hrs₀_pos : 0 < r' s₀ := hrmin.trans (hr'_mem s₀).1
    nlinarith
  have hγ'_polar : ∀ t : ℝ, γ' t = polarToCart (r' t) (θ' t) := by
    intro t
    have hut := hu_all t
    have hvt := hv_all t
    dsimp [u, v] at hut hvt
    have hsc := Real.sin_sq_add_cos_sq (θ' t)
    rw [polarToCart_apply]
    ext
    · calc (γ' t).1 = (γ' t).1 * (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by rw [hsc, mul_one]
        _ = ((γ' t).1 * Real.cos (θ' t) + (γ' t).2 * Real.sin (θ' t)) * Real.cos (θ' t) +
            ((γ' t).1 * Real.sin (θ' t) - (γ' t).2 * Real.cos (θ' t)) * Real.sin (θ' t) := by ring
        _ = r' t * Real.cos (θ' t) := by rw [hvt, hut]; ring
    · calc (γ' t).2 = (γ' t).2 * (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by rw [hsc, mul_one]
        _ = ((γ' t).1 * Real.cos (θ' t) + (γ' t).2 * Real.sin (θ' t)) * Real.sin (θ' t) -
            ((γ' t).1 * Real.sin (θ' t) - (γ' t).2 * Real.cos (θ' t)) * Real.cos (θ' t) := by ring
        _ = r' t * Real.sin (θ' t) := by rw [hvt, hut]; ring
  have hcos_per : Real.cos (θ' T') = Real.cos (θ' 0) := by
    have h1 := congrArg Prod.fst (hγ'_per 0)
    have hrp : r' T' = r' 0 := by simpa [zero_add] using hr'_per 0
    rw [zero_add, hγ'_polar T', hγ'_polar 0, hrp] at h1
    simp only [polarToCart_apply] at h1
    exact mul_left_cancel₀ (hrmin.trans (hr'_mem 0).1).ne' h1
  have hsin_per : Real.sin (θ' T') = Real.sin (θ' 0) := by
    have h1 := congrArg Prod.snd (hγ'_per 0)
    have hrp : r' T' = r' 0 := by simpa [zero_add] using hr'_per 0
    rw [zero_add, hγ'_polar T', hγ'_polar 0, hrp] at h1
    simp only [polarToCart_apply] at h1
    exact mul_left_cancel₀ (hrmin.trans (hr'_mem 0).1).ne' h1
  have hex_int : ∃ m : ℤ, θ' T' - θ' 0 = (m : ℝ) * (2 * Real.pi) := by
    rw [Real.cos_eq_cos_iff] at hcos_per
    rcases hcos_per with ⟨m, hm | hm⟩
    · refine ⟨-m, ?_⟩; push_cast; linarith
    · rw [Real.sin_eq_sin_iff] at hsin_per
      rcases hsin_per with ⟨n, hn | hn⟩
      · refine ⟨-n, ?_⟩; push_cast; linarith
      · exfalso
        have hsum : θ' T' + θ' 0 = 2 * (m : ℝ) * Real.pi := by linarith
        have hsum2 : θ' T' + θ' 0 = (2 * (n : ℝ) + 1) * Real.pi := by linarith
        have hdiff : ((2 * m - 2 * n - 1 : ℤ) : ℝ) * Real.pi = 0 := by
          push_cast; linarith
        have hz : ((2 * m - 2 * n - 1 : ℤ) : ℝ) = 0 :=
          (mul_eq_zero.mp hdiff).resolve_right Real.pi_ne_zero
        have hzi : (2 * m - 2 * n - 1 : ℤ) = 0 := by exact_mod_cast hz
        omega
  obtain ⟨m, hm_shift⟩ := hex_int
  have hm_neg : m < 0 := by
    have hlt : θ' T' - θ' 0 ≤ -(1 / 2) * (T' - 0) := (hθ'_lip 0 T' hT'_pos.le).2
    have hneg_diff : θ' T' - θ' 0 < 0 := by linarith
    rw [hm_shift] at hneg_diff
    have : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  let k_turn : ℕ := Int.natAbs m
  have hk_pos : 1 ≤ k_turn := by dsimp [k_turn]; omega
  have hm_cast : (m : ℝ) = -(k_turn : ℝ) := by
    have : m = -(k_turn : ℤ) := by dsimp [k_turn]; omega
    exact_mod_cast this
  have hθ'_turn : ∀ t : ℝ, θ' (t + T') = θ' t - (k_turn : ℝ) * (2 * Real.pi) := by
    intro t
    rw [hθ'_shift t, hm_shift, hm_cast]; ring
  obtain ⟨τ', hτ'_cont, hτ'_anti, hθ'τ', hτ'θ', _, hτ'_deriv⟩ :=
    exists_biLipschitz_inverse (by norm_num : (0 : ℝ) < 1 / 2) hθ'_cont hθ'_lip
  have hτ'_turn : ∀ θ : ℝ, τ' (θ - (k_turn : ℝ) * (2 * Real.pi)) = τ' θ + T' := by
    intro θ
    have hinj : Function.Injective θ' := fun a b hab ↦ by
      have h := congrArg τ' hab; rwa [hτ'θ', hτ'θ'] at h
    exact hinj (by rw [hθ'τ', hθ'_turn, hθ'τ'])
  let ρ' : ℝ → ℝ := fun θ ↦ r' (τ' θ)
  have hρ'_cont : Continuous ρ' := hr'_cont.comp hτ'_cont
  have hρ'_mem : ∀ θ : ℝ, ρ' θ ∈ Set.Ioo rmin rmax := fun θ ↦ hr'_mem (τ' θ)
  have hρ'_kper : ∀ θ : ℝ, ρ' (θ - (k_turn : ℝ) * (2 * Real.pi)) = ρ' θ := by
    intro θ; dsimp [ρ']; rw [hτ'_turn θ, hr'_per]
  have hρ'_deriv : ∀ θ : ℝ, Real.sin θ ≠ 0 →
      HasDerivAt ρ' (thetaReparamRHS f g ε (ρ' θ) θ) θ := by
    intro θ hsin
    let t := τ' θ
    have hθ't : θ' t = θ := hθ'τ' θ
    have hy_ne : (γ' t).2 ≠ 0 := by
      rw [hγ'_polar t, polarToCart_apply, hθ't]
      exact mul_ne_zero (hrmin.trans (hr'_mem t).1).ne' hsin
    obtain ⟨hγd, hθd⟩ := hderiv_open t hy_ne
    have hΩ_eq : Ω' t = polarAngularRHS f g ε (ρ' θ) θ := by
      have hgt := hγ'_polar t
      dsimp [Ω', polarAngularRHS_apply, polarPerturbation_apply, ρ']
      rw [hgt, hθ't]
      simp only [polarToCart_apply]
      have hr_ne : r' t ≠ 0 := (hrmin.trans (hr'_mem t).1).ne'
      change -1 - ε / r' t ^ 2 *
          (r' t * Real.cos θ * f.eval (r' t * Real.cos θ) * (r' t * Real.sin θ) +
          Real.sign (r' t * Real.sin θ) * (r' t * Real.cos θ) * g.eval (r' t * Real.cos θ)) =
        -1 - ε / r' t * Real.cos θ * (f.eval (r' t * Real.cos θ) * (r' t * Real.sin θ) +
          Real.sign (r' t * Real.sin θ) * g.eval (r' t * Real.cos θ))
      field_simp [hr_ne]
    have hΩ_ne : Ω' t ≠ 0 := by
      rw [hΩ_eq]
      linarith [hang_bd ε (ρ' θ) θ hε (Set.Ioo_subset_Icc_self (hρ'_mem θ))]
    have hτd : HasDerivAt τ' (Ω' t)⁻¹ θ := hτ'_deriv θ (Ω' t) hΩ_ne hθd
    have hrd : HasDerivAt r' (polarRadialRHS f g ε (ρ' θ) θ) t := by
      have h1 := (by simpa using hγd.hasFDerivAt.fst.hasDerivAt :
        HasDerivAt (fun s ↦ (γ' s).1) (lienardVectorField f g ε (γ' t)).1 t).mul
        ((Real.hasDerivAt_cos (θ' t)).comp t hθd)
      have h2 := (by simpa using hγd.hasFDerivAt.snd.hasDerivAt :
        HasDerivAt (fun s ↦ (γ' s).2) (lienardVectorField f g ε (γ' t)).2 t).mul
        ((Real.hasDerivAt_sin (θ' t)).comp t hθd)
      have hsum := (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hv_all s).symm)
      refine hsum.congr_deriv ?_
      have hgt := hγ'_polar t
      dsimp only [Function.comp_apply]
      rw [hgt, hθ't]
      dsimp [lienardVectorField_apply, polarToCart_apply, polarRadialRHS_apply,
        polarPerturbation_apply]
      have hr_eq : r' t = ρ' θ := rfl
      change ((r' t * Real.sin θ) * Real.cos θ +
          (r' t * Real.cos θ) * (-Real.sin θ * Ω' t)) +
        ((-(r' t * Real.cos θ) - ε * (f.eval (r' t * Real.cos θ) * (r' t * Real.sin θ) +
            Real.sign (r' t * Real.sin θ) * g.eval (r' t * Real.cos θ))) * Real.sin θ +
          (r' t * Real.sin θ) * (Real.cos θ * Ω' t)) =
        -ε * Real.sin θ * (f.eval (ρ' θ * Real.cos θ) * (ρ' θ * Real.sin θ) +
          Real.sign (ρ' θ * Real.sin θ) * g.eval (ρ' θ * Real.cos θ))
      rw [← hr_eq]
      ring
    refine (hrd.comp θ hτd).congr_deriv ?_
    rw [thetaReparamRHS_apply, ← hΩ_eq, div_eq_mul_inv]
  let clamp : ℝ → ℝ := fun r ↦ max rmin (min rmax r)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Set.Icc rmin rmax := fun r ↦
    ⟨le_max_left _ _, max_le hrmax.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ {r : ℝ}, r ∈ Set.Icc rmin rmax → clamp r = r := fun hr ↦ by
    dsimp [clamp]; rw [min_eq_right hr.2, max_eq_right hr.1]
  have hclamp_lip : ∀ r₁ r₂ : ℝ, |clamp r₁ - clamp r₂| ≤ |r₁ - r₂| := by
    have hmono_step : ∀ x y : ℝ, clamp x ≤ clamp y + |x - y| := by
      intro x y
      have hxy : x ≤ y + |x - y| := by linarith [(abs_le.mp (le_rfl : |x - y| ≤ |x - y|)).2]
      dsimp [clamp]
      refine max_le ?_ ?_
      · linarith [le_max_left rmin (min rmax y), abs_nonneg (x - y)]
      · refine (min_le_min le_rfl hxy).trans ?_
        by_cases hy : y ≤ rmax
        · have h1 : min rmax (y + |x - y|) ≤ y + |x - y| := min_le_right _ _
          have h2 : y ≤ max rmin (min rmax y) := by
            calc y = min rmax y := (min_eq_right hy).symm
              _ ≤ max rmin (min rmax y) := le_max_right _ _
          linarith
        · have hy_eq : min rmax y = rmax := min_eq_left (le_of_not_ge hy)
          have hrmax_le : rmax ≤ max rmin (min rmax y) := by
            calc rmax = min rmax y := hy_eq.symm
              _ ≤ max rmin (min rmax y) := le_max_right _ _
          exact (min_le_left rmax _).trans (by linarith [abs_nonneg (x - y)])
    intro r₁ r₂
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := hmono_step r₂ r₁
      rw [abs_sub_comm] at h
      linarith
    · linarith [hmono_step r₁ r₂]
  let v_clamp : ℝ → ℝ → ℝ := fun θ r ↦ thetaReparamRHS f g ε (clamp r) θ
  have hv_clamp_lip : ∀ θ : ℝ, Real.sin θ ≠ 0 → ∀ r₁ r₂ : ℝ,
      |v_clamp θ r₁ - v_clamp θ r₂| ≤ L * |r₁ - r₂| := by
    intro θ hsin r₁ r₂
    dsimp [v_clamp]
    exact (hlip_rhs ε θ (clamp r₁) (clamp r₂) hε hsin (hclamp_mem r₁) (hclamp_mem r₂)).trans
      (mul_le_mul_of_nonneg_left (hclamp_lip r₁ r₂) hL)
  have hshift_deriv : ∀ (m : ℤ) (θ : ℝ), Real.sin θ ≠ 0 →
      HasDerivAt (fun w ↦ ρ' (w + (m : ℝ) * (2 * Real.pi)))
        (v_clamp θ (ρ' (θ + (m : ℝ) * (2 * Real.pi)))) θ := by
    intro m θ hsin
    have hd := hρ'_deriv (θ + (m : ℝ) * (2 * Real.pi)) (by
      rw [Real.sin_add_int_mul_two_pi]; exact hsin)
    have hrhs : thetaReparamRHS f g ε (ρ' (θ + (m : ℝ) * (2 * Real.pi)))
        (θ + (m : ℝ) * (2 * Real.pi)) =
        v_clamp θ (ρ' (θ + (m : ℝ) * (2 * Real.pi))) := by
      dsimp [v_clamp]
      rw [hclamp_eq (Set.Ioo_subset_Icc_self (hρ'_mem _))]
      simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [hrhs] at hd
    have hc := hd.comp θ ((hasDerivAt_id θ).add_const ((m : ℝ) * (2 * Real.pi)))
    rw [mul_one] at hc; exact hc
  have hnoncross_shift : ∀ m₁ m₂ : ℤ,
      (ρ' ((m₁ : ℝ) * (2 * Real.pi)) = ρ' ((m₂ : ℝ) * (2 * Real.pi)) →
        ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ρ' (θ + (m₁ : ℝ) * (2 * Real.pi)) = ρ' (θ + (m₂ : ℝ) * (2 * Real.pi))) ∧
      (ρ' ((m₁ : ℝ) * (2 * Real.pi)) < ρ' ((m₂ : ℝ) * (2 * Real.pi)) →
        ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ρ' (θ + (m₁ : ℝ) * (2 * Real.pi)) < ρ' (θ + (m₂ : ℝ) * (2 * Real.pi))) := by
    intro m₁ m₂
    have hcont1 : Continuous (fun w ↦ ρ' (w + (m₁ : ℝ) * (2 * Real.pi))) :=
      hρ'_cont.comp (continuous_id.add continuous_const)
    have hcont2 : Continuous (fun w ↦ ρ' (w + (m₂ : ℝ) * (2 * Real.pi))) :=
      hρ'_cont.comp (continuous_id.add continuous_const)
    have hnc := noncrossing_two_zone (τ := Real.pi) (T := 2 * Real.pi)
      Real.pi_pos (by linarith [Real.pi_pos])
      (v₁ := v_clamp) (v₂ := v_clamp)
      hcont1.continuousOn hcont2.continuousOn
      (fun θ hθ ↦ hshift_deriv m₁ θ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
      (fun θ hθ ↦ hshift_deriv m₂ θ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
      (fun θ hθ ↦ by
        have hsin_neg : Real.sin θ < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2])
          rw [Real.sin_sub_pi] at h; linarith
        exact hshift_deriv m₁ θ hsin_neg.ne)
      (fun θ hθ ↦ by
        have hsin_neg : Real.sin θ < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2])
          rw [Real.sin_sub_pi] at h; linarith
        exact hshift_deriv m₂ θ hsin_neg.ne)
      (fun θ hθ r₁ r₂ ↦ hv_clamp_lip θ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' r₁ r₂)
      (fun θ hθ r₁ r₂ ↦ by
        have hsin_neg : Real.sin θ < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2])
          rw [Real.sin_sub_pi] at h; linarith
        exact hv_clamp_lip θ hsin_neg.ne r₁ r₂)
    simpa only [zero_add] using hnc
  have hstep_fwd : ∀ m₁ m₂ : ℤ,
      ρ' ((m₁ : ℝ) * (2 * Real.pi)) < ρ' ((m₂ : ℝ) * (2 * Real.pi)) →
      ρ' (((m₁ + 1 : ℤ) : ℝ) * (2 * Real.pi)) < ρ' (((m₂ + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    intro m₁ m₂ hltm
    have h := (hnoncross_shift m₁ m₂).2 hltm (2 * Real.pi) ⟨by positivity, le_rfl⟩
    have ha : 2 * Real.pi + (m₁ : ℝ) * (2 * Real.pi) = ((m₁ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hb : 2 * Real.pi + (m₂ : ℝ) * (2 * Real.pi) = ((m₂ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rwa [ha, hb] at h
  have h2pi_eq0 : ρ' 0 = ρ' (-2 * Real.pi) := by
    rcases lt_trichotomy (ρ' 0) (ρ' (-2 * Real.pi)) with hlt | heq | hgt
    · exfalso
      have hstep : ∀ j : ℕ, ρ' ((j : ℝ) * (2 * Real.pi)) <
          ρ' (((j : ℤ) - 1 : ℝ) * (2 * Real.pi)) := by
        intro j
        induction j with
        | zero => simpa [neg_mul] using hlt
        | succ k ih =>
            have h := hstep_fwd (k : ℤ) ((k : ℤ) - 1) (by push_cast; exact ih)
            push_cast at h ⊢
            convert h using 2; ring
      have hmono : ∀ n : ℕ, 1 ≤ n → ρ' ((n : ℝ) * (2 * Real.pi)) < ρ' 0 := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hpos
            · simpa using hstep 1
            · have hnext : ρ' (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) <
                  ρ' ((n : ℝ) * (2 * Real.pi)) := by
                push_cast; convert hstep (n + 1) using 2 <;> push_cast <;> ring
              exact hnext.trans (ih hpos)
      have hcontra := hmono k_turn hk_pos
      have hk_eq := hρ'_kper ((k_turn : ℝ) * (2 * Real.pi))
      rw [sub_self] at hk_eq
      linarith
    · exact heq
    · exfalso
      have hstep : ∀ j : ℕ, ρ' (((j : ℤ) - 1 : ℝ) * (2 * Real.pi)) <
          ρ' ((j : ℝ) * (2 * Real.pi)) := by
        intro j
        induction j with
        | zero => simpa [neg_mul] using hgt
        | succ k ih =>
            have h := hstep_fwd ((k : ℤ) - 1) (k : ℤ) (by push_cast; exact ih)
            push_cast at h ⊢
            convert h using 2; ring
      have hmono : ∀ n : ℕ, 1 ≤ n → ρ' 0 < ρ' ((n : ℝ) * (2 * Real.pi)) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hpos
            · simpa using hstep 1
            · have hnext : ρ' ((n : ℝ) * (2 * Real.pi)) <
                  ρ' (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
                push_cast; convert hstep (n + 1) using 2 <;> push_cast <;> ring
              exact (ih hpos).trans hnext
      have hcontra := hmono k_turn hk_pos
      have hk_eq := hρ'_kper ((k_turn : ℝ) * (2 * Real.pi))
      rw [sub_self] at hk_eq
      linarith
  have hper_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ρ' θ = ρ' (θ - 2 * Real.pi) := by
    have h := (hnoncross_shift 0 (-1)).1 (by simpa [neg_mul] using h2pi_eq0)
    intro θ hθ
    have h1 := h θ hθ
    push_cast at h1
    simpa [sub_eq_add_neg, neg_mul] using h1
  have hshift_nat : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ρ' (s + (n : ℝ) * (2 * Real.pi)) = ρ' s := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
        have h0_eq : ρ' (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = ρ' 0 := by
          have hrew : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              2 * Real.pi + (n : ℝ) * (2 * Real.pi) := by push_cast; ring
          rw [hrew, ih (2 * Real.pi) ⟨by positivity, le_rfl⟩]
          have h2 := hper_Icc (2 * Real.pi) ⟨by positivity, le_rfl⟩
          simpa using h2
        have h := (hnoncross_shift ((n + 1 : ℕ) : ℤ) 0).1
          (by push_cast; simpa using h0_eq)
        intro s hs
        have h1 := h s hs
        push_cast at h1
        simpa using h1
  have hρ'_kshift :
      ∀ (j : ℕ) (w : ℝ), ρ' (w + (j : ℝ) * ((k_turn : ℝ) * (2 * Real.pi))) = ρ' w := by
    intro j w
    induction j with
    | zero => simp
    | succ j ih =>
        have h1 := hρ'_kper (w + ((j + 1 : ℕ) : ℝ) * ((k_turn : ℝ) * (2 * Real.pi)))
        have hrew : w + ((j + 1 : ℕ) : ℝ) * ((k_turn : ℝ) * (2 * Real.pi)) -
            (k_turn : ℝ) * (2 * Real.pi) = w + (j : ℝ) * ((k_turn : ℝ) * (2 * Real.pi)) := by
          push_cast; ring
        rw [hrew] at h1
        exact h1.symm.trans ih
  have hρ'_per : ∀ θ : ℝ, ρ' (θ + 2 * Real.pi) = ρ' θ := by
    intro θ
    have hk_pos_real : 0 < (k_turn : ℝ) * (2 * Real.pi) := by
      have : (1 : ℝ) ≤ (k_turn : ℝ) := by exact_mod_cast hk_pos
      positivity
    let j : ℕ := Int.toNat ⌈max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi))⌉
    let shift := (j : ℝ) * ((k_turn : ℝ) * (2 * Real.pi))
    have hshift_ge : -θ ≤ shift := by
      have h1 : max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi)) ≤ (j : ℝ) := by
        have hceil := Int.le_ceil (max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi)))
        have hnonneg : (0 : ℤ) ≤ ⌈max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi))⌉ :=
          Int.ceil_nonneg (div_nonneg (le_max_left _ _) hk_pos_real.le)
        have hcast : ((Int.toNat ⌈max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi))⌉ : ℕ) : ℝ) =
            (⌈max 0 (-θ) / ((k_turn : ℝ) * (2 * Real.pi))⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        dsimp [j]; rw [hcast]; exact_mod_cast hceil
      have h2 := (div_le_iff₀ hk_pos_real).mp h1
      exact (le_max_right 0 (-θ)).trans h2
    let w := θ + shift
    have hw_nn : 0 ≤ w := by dsimp [w]; linarith
    have h2pi : 0 < 2 * Real.pi := by positivity
    let n : ℕ := Int.toNat ⌊w / (2 * Real.pi)⌋
    have hn_cast : (n : ℝ) = (⌊w / (2 * Real.pi)⌋ : ℝ) := by
      have hnn : (0 : ℤ) ≤ ⌊w / (2 * Real.pi)⌋ := Int.floor_nonneg.mpr (div_nonneg hw_nn h2pi.le)
      dsimp [n]; exact_mod_cast Int.toNat_of_nonneg hnn
    let s := w - (n : ℝ) * (2 * Real.pi)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (w / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (w / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at hfl
      rw [div_lt_iff₀ h2pi] at hlt
      dsimp [s]; rw [hn_cast]; exact ⟨by linarith, by linarith⟩
    have hw_eq : w = s + (n : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
    have hw2_eq : w + 2 * Real.pi = s + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [s]; push_cast; ring
    have h1 := hρ'_kshift j (θ + 2 * Real.pi)
    have h2 := hρ'_kshift j θ
    have hrew_w : θ + 2 * Real.pi + shift = w + 2 * Real.pi := by dsimp [w, shift]; ring
    rw [hrew_w, hw2_eq, hshift_nat (n + 1) s hs_mem] at h1
    change ρ' w = ρ' θ at h2
    rw [hw_eq, hshift_nat n s hs_mem] at h2
    exact h1.symm.trans h2
  refine ⟨ρ', ⟨hρ'_cont, fun θ hθ ↦ hρ'_deriv θ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne',
    fun θ hθ ↦ ?_, hρ'_per⟩, hρ'_mem, ?_⟩
  · have hsin_neg : Real.sin θ < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2])
      rw [Real.sin_sub_pi] at h; linarith
    exact hρ'_deriv θ hsin_neg.ne
  · rw [← hγ'_range]
    ext p
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨τ' θ, ?_⟩
      dsimp [ρ']
      rw [hγ'_polar (τ' θ), hθ'τ' θ, polarToCart_apply]
    · rintro ⟨t, rfl⟩
      refine ⟨θ' t, ?_⟩
      dsimp [ρ']
      rw [hτ'θ' t, hγ'_polar t, polarToCart_apply]

/-! ### 3. Public Lifting and Bifurcation Theorems -/

/-- **Lifting simple averaged zeros to isolated Cartesian limit cycles**:
At every simple positive zero $a > 0$ of $F_0$ (`averagedFunc f g a = 0` with
`HasDerivAt (averagedFunc f g) f' a` and `f' ≠ 0`), there exists $\delta_0 \in (0, a / 2)$ such
that for every $\delta \in (0, \delta_0]$ and all sufficiently small $|\varepsilon| \neq 0$, the
discontinuous generalized Liénard system admits a unique isolated limit cycle $\Gamma$ inside the
$\delta$-annulus $\{p \in \mathbb{R} \times \mathbb{R} \mid (a - \delta)^2 < p_1^2 + p_2^2 <
(a + \delta)^2\}$. -/
theorem lifting_crossingRadialSol_to_limitCycle {f g : ℝ[X]} {a f' : ℝ}
    (ha_pos : 0 < a) (hfa : averagedFunc f g a = 0)
    (hd : HasDerivAt (averagedFunc f g) f' a) (hf' : f' ≠ 0) :
    ∃ δ₀ ∈ Set.Ioo 0 (a / 2), ∀ δ ∈ Set.Ioc 0 δ₀, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∃ Γ : Set (ℝ × ℝ), IsLimitCycle f g ε Γ ∧
          Γ ⊆ {p : ℝ × ℝ | (a - δ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ) ^ 2} ∧
          ∀ Γ' : Set (ℝ × ℝ), IsPeriodicOrbit f g ε Γ' →
            Γ' ⊆ {p : ℝ × ℝ | (a - δ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ) ^ 2} →
            Γ' = Γ := by
  obtain ⟨δ₀, hδ₀_mem, hrad⟩ :=
    first_order_averaging_crossing_periodic_radial ha_pos hfa hd hf'
  refine ⟨δ₀, hδ₀_mem, fun δ hδ ↦ ?_⟩
  have hrmin : 0 < a - δ := by linarith [hδ.2, hδ₀_mem.2]
  have hrmax : a - δ < a + δ := by linarith [hδ.1]
  obtain ⟨ε₁, hε₁, MA, hMA, L, hL, hMA_bd, hcart_bd, hang_bd, hlip_rhs⟩ :=
    exists_annulus_bounds f g hrmin hrmax
  let ε₁' := min ε₁ (a - δ) / (2 * (MA + 1))
  have hε₁' : 0 < ε₁' := div_pos (lt_min hε₁ hrmin) (by positivity)
  have hε₁'_le_rmin : ε₁' ≤ (a - δ) / (2 * (MA + 1)) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hε₁'_le_ε₁ : ε₁' ≤ ε₁ := by
    have h1 : min ε₁ (a - δ) / (2 * (MA + 1)) ≤ ε₁ / (2 * (MA + 1)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : ε₁ / (2 * (MA + 1)) ≤ ε₁ :=
      div_le_self hε₁.le (by linarith)
    exact h1.trans h2
  obtain ⟨ε₂, hε₂, hsol⟩ := hrad δ hδ
  refine ⟨min ε₁' ε₂, lt_min hε₁' hε₂, fun ε hε_ne hε ↦ ?_⟩
  have hε_1' : |ε| < ε₁' := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_1 : |ε| < ε₁ := lt_of_lt_of_le hε_1' hε₁'_le_ε₁
  have hε_2 : |ε| < ε₂ := lt_of_lt_of_le hε (min_le_right _ _)
  obtain ⟨⟨ρ, hρ_sol, _, hρ_mem⟩, hρ_uniq⟩ := hsol ε hε_ne hε_2
  let Γ := Set.range (fun θ ↦ polarToCart (ρ θ) θ)
  obtain ⟨hΓ_per, hΓ_sub⟩ :=
    lift_crossingRadialSol_to_periodicOrbit hrmin hrmax hε₁ hMA hε_1 hang_bd hρ_sol hρ_mem
  let W := {p : ℝ × ℝ | (a - δ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ) ^ 2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have huniq_ann : ∀ Γ' : Set (ℝ × ℝ), IsPeriodicOrbit f g ε Γ' → Γ' ⊆ W → Γ' = Γ := by
    intro Γ' hΓ'_per hΓ'_W
    obtain ⟨ρ', hρ'_sol, hρ'_mem, hρ'_range⟩ :=
      periodicOrbit_in_annulus_eq_crossingRadial_range hrmin hrmax hε₁' hε₁'_le_rmin hMA hL hε_1'
        hMA_bd hcart_bd
        (fun ε' r θ hε' hr ↦ (hang_bd ε' r θ (hε'.trans_le hε₁'_le_ε₁) hr).1)
        (fun ε' θ r₁ r₂ hε' hsin hr₁ hr₂ ↦
          hlip_rhs ε' θ r₁ r₂ (hε'.trans_le hε₁'_le_ε₁) hsin hr₁ hr₂)
        hΓ'_per hΓ'_W
    have hρ_eq : ρ' = ρ := hρ_uniq ρ' ρ hρ'_sol hρ_sol
      (fun θ ↦ Set.Ioo_subset_Icc_self (hρ'_mem θ))
      (fun θ ↦ Set.Ioo_subset_Icc_self (hρ_mem θ))
    rw [← hρ'_range, hρ_eq]
  exact ⟨Γ, ⟨hΓ_per, W, hW_open, hΓ_sub, huniq_ann⟩, hΓ_sub, huniq_ann⟩

/-- **Single-root center bifurcation**: At every simple positive zero $a > 0$ of $F_0$, there
exists a family $\Gamma : \mathbb{R} \to \mathrm{Set}\,(\mathbb{R} \times \mathbb{R})$ of limit
cycles of the discontinuous generalized Liénard system bifurcating from `centerCircle a` as
$\varepsilon \to 0$. -/
theorem bifurcatesFromCenterCircle_of_simple_root {f g : ℝ[X]} {a f' : ℝ}
    (ha_pos : 0 < a) (hfa : averagedFunc f g a = 0)
    (hd : HasDerivAt (averagedFunc f g) f' a) (hf' : f' ≠ 0) :
    ∃ Γ : ℝ → Set (ℝ × ℝ), BifurcatesFromCenterCircle f g a Γ := by
  obtain ⟨δ₀, hδ₀_mem, hlim⟩ := lifting_crossingRadialSol_to_limitCycle ha_pos hfa hd hf'
  obtain ⟨ε_base, hε_base, hΓ_base⟩ := hlim δ₀ ⟨hδ₀_mem.1, le_rfl⟩
  classical
  let Γ : ℝ → Set (ℝ × ℝ) := fun ε ↦
    if h : 0 < |ε| ∧ |ε| < ε_base then Classical.choose (hΓ_base ε h.1 h.2) else ∅
  refine ⟨Γ, fun δ hδ ↦ ?_⟩
  let δ' := min δ δ₀
  have hδ'_mem : δ' ∈ Set.Ioc 0 δ₀ := ⟨lt_min hδ hδ₀_mem.1, min_le_right _ _⟩
  obtain ⟨ε', hε', hΓ'⟩ := hlim δ' hδ'_mem
  refine ⟨min ε_base ε', lt_min hε_base hε', fun ε hε_ne hε ↦ ?_⟩
  have hε_b : |ε| < ε_base := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_p : |ε| < ε' := lt_of_lt_of_le hε (min_le_right _ _)
  have hΓ_eq : Γ ε = Classical.choose (hΓ_base ε hε_ne hε_b) := by
    simp only [Γ, hε_ne, hε_b, and_self, ↓reduceDIte]
  have hspec_base := Classical.choose_spec (hΓ_base ε hε_ne hε_b)
  obtain ⟨Γ₁, hΓ₁_lc, hΓ₁_sub, _⟩ := hΓ' ε hε_ne hε_p
  have hΓ₁_sub_base : Γ₁ ⊆
      {p : ℝ × ℝ | (a - δ₀) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ₀) ^ 2} := by
    intro p hp
    have h := hΓ₁_sub hp
    have hδ'_le : δ' ≤ δ₀ := min_le_right _ _
    have h1 : 0 < a - δ₀ := by linarith [hδ₀_mem.2]
    have h2 : 0 < a - δ' := by linarith
    refine ⟨lt_of_le_of_lt (sq_le_sq.mpr ?_) h.1, lt_of_lt_of_le h.2 (sq_le_sq.mpr ?_)⟩
    · rw [abs_of_pos h1, abs_of_pos h2]; linarith
    · rw [abs_of_pos (by linarith [hδ'_mem.1]), abs_of_pos (by linarith [hδ₀_mem.1])]; linarith
  have hΓ_ident : Γ ε = Γ₁ := by
    rw [hΓ_eq]
    exact (hspec_base.2.2 Γ₁ hΓ₁_lc.1 hΓ₁_sub_base).symm
  rw [hΓ_ident]
  refine ⟨hΓ₁_lc, fun p hp ↦ ?_⟩
  have h := hΓ₁_sub hp
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h2 : 0 < a - δ' := by linarith [hδ'_mem.2, hδ₀_mem.2]
  have hsum_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h2) h.1.le
  have hlo : a - δ' < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) h.1
    rwa [Real.sqrt_sq h2.le] at this
  have hhi : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < a + δ' := by
    have := Real.sqrt_lt_sqrt hsum_pos.le h.2
    rwa [Real.sqrt_sq (by linarith [hδ'_mem.1])] at this
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Multi-root center bifurcation (`\label{main-syst}` / `\label{aver-theo-2}` applied to $k$
simple positive zeros)**:
Given $k$ distinct simple positive zeros $a : \mathrm{Fin}\,k \to \mathbb{R}$ of $F_0$, there
exist $k$ limit-cycle families $\Gamma : \mathrm{Fin}\,k \to \mathbb{R} \to
\mathrm{Set}\,(\mathbb{R} \times \mathbb{R})$ such that each $\Gamma\,i$ bifurcates from
`centerCircle (a i)` as $\varepsilon \to 0$, and for all sufficiently small $|\varepsilon| \neq 0$
the limit cycles $\Gamma\,i\,\varepsilon$ ($i \in \mathrm{Fin}\,k$) are pairwise disjoint. -/
theorem bifurcatesFromCenterCircle_of_forall_simple_roots {f g : ℝ[X]} {k : ℕ}
    {a f' : Fin k → ℝ} (ha_inj : Function.Injective a)
    (ha_pos : ∀ i : Fin k, 0 < a i)
    (hfa : ∀ i : Fin k, averagedFunc f g (a i) = 0)
    (hd : ∀ i : Fin k, HasDerivAt (averagedFunc f g) (f' i) (a i))
    (hf' : ∀ i : Fin k, f' i ≠ 0) :
    ∃ Γ : Fin k → ℝ → Set (ℝ × ℝ),
      (∀ i : Fin k, BifurcatesFromCenterCircle f g (a i) (Γ i)) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∀ i j : Fin k, i ≠ j → Disjoint (Γ i ε) (Γ j ε) := by
  have hex : ∀ i : Fin k, ∃ Γi : ℝ → Set (ℝ × ℝ), BifurcatesFromCenterCircle f g (a i) Γi :=
    fun i ↦ bifurcatesFromCenterCircle_of_simple_root (ha_pos i) (hfa i) (hd i) (hf' i)
  choose Γ hΓ_bif using hex
  by_cases hk : k = 0
  · subst hk
    exact ⟨Γ, hΓ_bif, 1, zero_lt_one, fun _ _ _ i ↦ i.elim0⟩
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hk⟩,
    Finset.mem_univ _⟩
  let offDiag := (Finset.univ : Finset (Fin k)).offDiag
  by_cases hoff : offDiag.Nonempty
  · let sep := offDiag.inf' hoff fun p ↦ |a p.1 - a p.2| / 3
    have hsep_pos : 0 < sep := (Finset.lt_inf'_iff hoff).mpr fun p hp ↦ by
      rw [Finset.mem_offDiag] at hp
      have hne : a p.1 ≠ a p.2 := fun heq ↦ hp.2.2 (ha_inj heq)
      have := abs_pos.mpr (sub_ne_zero.mpr hne)
      positivity
    have hex_ε : ∀ i : Fin k, ∃ εi > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
        IsLimitCycle f g ε (Γ i ε) ∧
          ∀ p ∈ Γ i ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i| < sep :=
      fun i ↦ hΓ_bif i sep hsep_pos
    choose εi hεi_pos hεi_spec using hex_ε
    let ε₀ := Finset.univ.inf' huniv εi
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hεi_pos i
    refine ⟨Γ, hΓ_bif, ε₀, hε₀_pos, fun ε hε_ne hε i j hij ↦ ?_⟩
    rw [Set.disjoint_left]
    intro p hpi hpj
    have h1 := (hεi_spec i ε hε_ne (hε.trans_le (Finset.inf'_le εi (Finset.mem_univ i)))).2 p hpi
    have h2 := (hεi_spec j ε hε_ne (hε.trans_le (Finset.inf'_le εi (Finset.mem_univ j)))).2 p hpj
    have hsep_ij : sep ≤ |a i - a j| / 3 := by
      have hmem : (i, j) ∈ offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      exact Finset.inf'_le (fun p : Fin k × Fin k ↦ |a p.1 - a p.2| / 3) hmem
    have htri : |a i - a j| ≤ |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i| +
        |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a j| := by
      calc |a i - a j| = |(Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a j) -
            (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i)| := by ring_nf
        _ ≤ |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a j| +
              |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i| := abs_sub _ _
        _ = |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a i| +
              |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a j| := add_comm _ _
    have hpos_ij : 0 < |a i - a j| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hij (ha_inj heq))
    linarith
  · refine ⟨Γ, hΓ_bif, 1, zero_lt_one, fun _ _ _ i j hij ↦ False.elim ?_⟩
    exact hoff ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩

end Papers.arxiv_2307_09599

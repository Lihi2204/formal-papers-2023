module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jongrae Kim, "Dynamic System Stability Verification Using Numerical Simulator", arXiv:2311.11372
(v1), https://arxiv.org/abs/2311.11372. Original paper copyright (c) 2023 Jongrae Kim, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2311_11372.ForwardInvariance

/-!
# Source Discrepancies, Counterexamples, and Repaired Bounds

Formal counterexamples on genuine Euclidean carriers (`EuclideanSpace ℝ (Fin 1)` and
`EuclideanSpace ℝ (Fin 2)`) satisfying every standing and local hypothesis of Jongrae Kim,
*"Dynamic System Stability Verification Using Numerical Simulator"* (`arXiv:2311.11372v1`),
together with pointers to the sharp repaired theorems proved in `ExponentialStability.lean` and
`ForwardInvariance.lean`.

## Main declarations

- **Item 1 (`conv_Lyp_archiev.tex`, Theorems 4, 5, and 6, Eqs. `(26)`, `(29)`, `(32)`,
  lines 502–538 & 586–592)**:
  - `Papers.arxiv_2311_11372.negVecField`, `Papers.arxiv_2311_11372.negVecFlow`,
    `Papers.arxiv_2311_11372.negVecField_assumesExpStableSystem`
  - `Papers.arxiv_2311_11372.erratum1_theorem4_counterexample`
  - `Papers.arxiv_2311_11372.erratum1_theorem5_counterexample`
  - `Papers.arxiv_2311_11372.erratum1_theorem6_counterexample`
- **Item 2 (`conv_Lyp_archiev.tex`, Theorem 6, Eq. `(33)`, lines 594–597)**:
  - `Papers.arxiv_2311_11372.erratum2_theorem6_integral_counterexample`
- **Item 3 (`conv_Lyp_archiev.tex`, Theorems 7 and 8, Eqs. `(34)` and `(38)`,
  lines 620–626 & 672–682)**:
  - `Papers.arxiv_2311_11372.erratum3_theorem7_and_8_counterexample`
- **Item 4 (`conv_Lyp_archiev.tex`, Theorem 9, `\label{eq:gamma_cond_02}`, Eq. `(42)`,
  lines 708–720 vs. Eq. `(47)`, lines 754–756)**:
  - `Papers.arxiv_2311_11372.coupled2DField`, `Papers.arxiv_2311_11372.coupled2DMatrix`,
    `Papers.arxiv_2311_11372.coupled2DGridPoint`, `Papers.arxiv_2311_11372.coupled2DSampleSet`
  - `Papers.arxiv_2311_11372.erratum4_theorem9_eq42_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2311_11372

/-! ### Item 1: Continuous-Time vs. Discrete-Time Exponential Stability in Theorems 4, 5, and 6 -/

section Item1ContinuousVsDiscrete

/-- Linear globally Lipschitz vector field `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)`. -/
def negVecField (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -x

/-- Definitional unfolding of `negVecField`. -/
lemma negVecField_def (x : EuclideanSpace ℝ (Fin 1)) : negVecField x = -x := rfl

/-- Exact continuous-time flow `φ(t, t₀, x₀) = e^{-(t - t₀)} x₀` of `negVecField`. -/
noncomputable def negVecFlow (t t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  Real.exp (-(t - t₀)) • x₀

/-- Definitional unfolding of `negVecFlow`. -/
lemma negVecFlow_def (t t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    negVecFlow t t₀ x₀ = Real.exp (-(t - t₀)) • x₀ := rfl

private lemma unique_linear_integral_eq_of_integrable {c t₀ a b σ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, g t = c + σ * ∫ s in t₀..t, g s)
    (hint : IntervalIntegrable g MeasureTheory.volume a b)
    (hab : a ≤ b) (ht₀ : t₀ ∈ Set.Icc a b) :
    ∀ t ∈ Set.Icc a b, g t = c * Real.exp (σ * (t - t₀)) := by
  have ht₀_u : t₀ ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le hab] using ht₀
  have hcont_int : ContinuousOn (fun t ↦ ∫ s in t₀..t, g s) (Set.Icc a b) := by
    simpa [Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hint ht₀_u
  have hcont : ContinuousOn g (Set.Icc a b) := by
    have heq : g = fun t ↦ c + σ * ∫ s in t₀..t, g s := funext hg
    rw [heq]
    exact continuousOn_const.add (continuousOn_const.mul hcont_int)
  let h : ℝ → ℝ := fun t ↦ g t * Real.exp (-σ * (t - t₀))
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    hcont.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hh_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt h 0 (Set.Ici x) x := by
    intro x hx
    have hsub_xb : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hx.1
    have hnhds : Set.Icc x b ∈ nhdsWithin x (Set.Ici x) := Icc_mem_nhdsGE hx.2
    have hnhds_oi : Set.Icc x b ∈ nhdsWithin x (Set.Ioi x) :=
      nhdsWithin_mono x Set.Ioi_subset_Ici_self hnhds
    have hcont_xb : ContinuousOn g (Set.Icc x b) := hcont.mono hsub_xb
    have hcwa : ContinuousWithinAt g (Set.Ioi x) x :=
      (hcont_xb.continuousWithinAt (Set.left_mem_Icc.mpr hx.2.le)).mono_of_mem_nhdsWithin
        hnhds_oi
    have hmeas : StronglyMeasurableAtFilter g (nhdsWithin x (Set.Ioi x)) :=
      ⟨Set.Icc x b, hnhds_oi, hcont_xb.aestronglyMeasurable measurableSet_Icc⟩
    have hint_t₀x : IntervalIntegrable g MeasureTheory.volume t₀ x :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hab]
        exact Set.uIcc_subset_Icc ht₀ ⟨hx.1, hx.2.le⟩)
    have hint_deriv : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g x) (Set.Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hint_t₀x (t := Set.Ioi x) hmeas hcwa
    have hg_deriv : HasDerivWithinAt g (σ * g x) (Set.Ici x) x := by
      have heq : g = fun t ↦ c + σ * ∫ s in t₀..t, g s := funext hg
      have h1 : HasDerivWithinAt (fun t ↦ c + σ * ∫ s in t₀..t, g s) (0 + σ * g x) (Set.Ici x) x :=
        (hasDerivWithinAt_const x (Set.Ici x) c).add (hint_deriv.const_mul σ)
      rw [← heq, zero_add] at h1
      exact h1
    have hexp_deriv : HasDerivWithinAt (fun t ↦ Real.exp (-σ * (t - t₀)))
        (-σ * Real.exp (-σ * (x - t₀))) (Set.Ici x) x := by
      refine HasDerivWithinAt.congr_deriv
        (((hasDerivWithinAt_id x (Set.Ici x)).sub_const t₀).const_mul (-σ)).exp ?_
      simp
      ring
    have hprod := hg_deriv.mul hexp_deriv
    convert hprod using 1
    ring
  have hh_const : ∀ t ∈ Set.Icc a b, h t = h a :=
    constant_of_has_deriv_right_zero hh_cont hh_deriv
  have ht₀_eq : h t₀ = c := by
    simp [h, hg t₀]
  have ha_eq : h a = c := (hh_const t₀ ht₀).symm.trans ht₀_eq
  intro t ht
  have ht_eq : g t * Real.exp (-σ * (t - t₀)) = c := (hh_const t ht).trans ha_eq
  calc
    g t = (g t * Real.exp (-σ * (t - t₀))) * Real.exp (σ * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]
      have : -σ * (t - t₀) + σ * (t - t₀) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    _ = c * Real.exp (σ * (t - t₀)) := by rw [ht_eq]

private lemma integrable_of_linear_integral_ge {c t₀ σ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, g t = c + σ * ∫ s in t₀..t, g s) {b : ℝ} (hb : t₀ ≤ b) :
    IntervalIntegrable g MeasureTheory.volume t₀ b := by
  by_contra hnot
  let S : Set ℝ := {t : ℝ | t₀ ≤ t ∧ IntervalIntegrable g MeasureTheory.volume t₀ t}
  have hS_ne : S.Nonempty := ⟨t₀, le_rfl, IntervalIntegrable.refl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨b, fun t ht ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnot (ht.2.mono_set (by
      rw [Set.uIcc_of_le hb, Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right hlt.le))
  let s : ℝ := sSup S
  have ht₀_le_s : t₀ ≤ s := le_csSup hS_bdd ⟨le_rfl, IntervalIntegrable.refl⟩
  have hs_le_b : s ≤ b := by
    refine csSup_le hS_ne fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hnot (ht.2.mono_set (by
      rw [Set.uIcc_of_le hb, Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right hlt.le))
  have h_lt_s : ∀ t ∈ Set.Ico t₀ s, g t = c * Real.exp (σ * (t - t₀)) := by
    intro t ht
    obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup hS_ne ht.2
    have hint_t : IntervalIntegrable g MeasureTheory.volume t₀ t :=
      huS.2.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le huS.1]
        exact Set.Icc_subset_Icc_right htu.le)
    exact unique_linear_integral_eq_of_integrable hg hint_t ht.1
      ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩
  have h_gt_s : ∀ t ∈ Set.Ioi s, g t = c := by
    intro t ht
    have ht_not : ¬ IntervalIntegrable g MeasureTheory.volume t₀ t := by
      intro hint_t
      have ht_le : t ≤ s := le_csSup hS_bdd ⟨ht₀_le_s.trans ht.out.le, hint_t⟩
      linarith [ht.out]
    rw [hg t, intervalIntegral.integral_undef ht_not, mul_zero, add_zero]
  let g₀ : ℝ → ℝ :=
    Set.indicator (Set.Iio s) (fun t ↦ c * Real.exp (σ * (t - t₀))) +
      Set.indicator (Set.Ici s) (fun _ ↦ c)
  have hs1 : t₀ ≤ s + 1 := by linarith
  have hint_g₀ : IntervalIntegrable g₀ MeasureTheory.volume t₀ (s + 1) := by
    have h1 : IntervalIntegrable (fun t ↦ c * Real.exp (σ * (t - t₀)))
        MeasureTheory.volume t₀ (s + 1) :=
      (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) MeasureTheory.volume t₀ (s + 1) :=
      intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs1] at h1 h2 ⊢
    exact (h1.indicator measurableSet_Iio).add (h2.indicator measurableSet_Ici)
  have hae : g =ᵐ[MeasureTheory.volume.restrict (Set.uIoc t₀ (s + 1))] g₀ := by
    rw [Set.uIoc_of_le hs1, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have hne_s : ∀ᵐ t ∂MeasureTheory.volume, t ≠ s := by
      rw [MeasureTheory.ae_iff]
      simp
    refine hne_s.mono fun t hts ht_mem ↦ ?_
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · have ht_ico : t ∈ Set.Ico t₀ s := ⟨ht_mem.1.le, hlt⟩
      simp [g₀, h_lt_s t ht_ico, hlt, not_le.mpr hlt]
    · have ht_ioi : t ∈ Set.Ioi s := hgt
      simp [g₀, h_gt_s t ht_ioi, hgt.le, not_lt.mpr hgt.le]
  have hint_s1 : IntervalIntegrable g MeasureTheory.volume t₀ (s + 1) :=
    hint_g₀.congr_ae hae.symm
  have hs1_le : s + 1 ≤ s := le_csSup hS_bdd ⟨hs1, hint_s1⟩
  linarith

private lemma unique_linear_integral_eq {c t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, g t = c - ∫ s in t₀..t, g s) :
    ∀ t : ℝ, g t = c * Real.exp (-(t - t₀)) := by
  have hg' : ∀ t : ℝ, g t = c + (-1 : ℝ) * ∫ s in t₀..t, g s := by
    intro t
    rw [hg t]
    ring
  intro t
  rcases le_or_gt t₀ t with hle | hgt
  · have hint := integrable_of_linear_integral_ge hg' hle
    simpa using unique_linear_integral_eq_of_integrable hg' hint hle ⟨le_rfl, hle⟩ t ⟨hle, le_rfl⟩
  · let g_rev : ℝ → ℝ := fun u ↦ g (2 * t₀ - u)
    have hg_rev : ∀ u : ℝ, g_rev u = c + (1 : ℝ) * ∫ s in t₀..u, g_rev s := by
      intro u
      dsimp only [g_rev]
      rw [hg (2 * t₀ - u)]
      have hcomp := intervalIntegral.integral_comp_sub_left g (2 * t₀) (a := t₀) (b := u)
      have h2 : 2 * t₀ - t₀ = t₀ := by ring
      have hsym2 : ∫ s in (2 * t₀ - u)..t₀, g s = - ∫ s in t₀..(2 * t₀ - u), g s :=
        intervalIntegral.integral_symm _ _
      rw [h2, hsym2] at hcomp
      linarith
    have hle' : t₀ ≤ 2 * t₀ - t := by linarith
    have hint' := integrable_of_linear_integral_ge hg_rev hle'
    have heq := unique_linear_integral_eq_of_integrable hg_rev hint' hle'
      ⟨le_rfl, hle'⟩ (2 * t₀ - t) ⟨hle', le_rfl⟩
    have h2 : 2 * t₀ - (2 * t₀ - t) = t := by ring
    have h2' : (1 : ℝ) * (2 * t₀ - t - t₀) = -(t - t₀) := by ring
    simpa [g_rev, h2, h2'] using heq

/-- `negVecField` and `negVecFlow` satisfy every hypothesis of `AssumesExpStableSystem` on
`EuclideanSpace ℝ (Fin 1)` with `L = 1`, `M = 0`, `r₀ = 1`, `k = 1`, `λ = 1`. -/
theorem negVecField_assumesExpStableSystem :
    AssumesExpStableSystem negVecField negVecFlow 1 0 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isIntegralEquilibrium_of_apply_eq_zero (by simp [negVecField])
  · intro x _ y _
    rw [negVecField_def, negVecField_def, neg_sub_neg, norm_sub_rev, one_mul, add_zero]
  · refine ⟨?_, ?_⟩
    · intro x₀ _ t₀ t
      have hderiv : ∀ τ ∈ Set.uIcc t₀ t,
          HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t₀)) • x₀)
            (negVecField (negVecFlow τ t₀ x₀)) τ := by
        intro τ _
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t₀))) (-Real.exp (-(τ - t₀))) τ := by
          simpa using ((hasDerivAt_id τ).sub_const t₀).neg.exp
        convert h1.smul_const x₀ using 1
        simp [negVecField, negVecFlow]
      have hint : IntervalIntegrable (fun τ ↦ negVecField (negVecFlow τ t₀ x₀))
          MeasureTheory.volume t₀ t := by
        refine Continuous.intervalIntegrable ?_ t₀ t
        exact continuous_neg.comp
          ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul
            continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [negVecFlow]
    · intro x₀ _ ψ hψ t₀ t
      let L₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      let R₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have hL₀_apply : ∀ z : EuclideanSpace ℝ (Fin 1), L₀ z = z.ofLp 0 := by
        intro z
        simp [L₀, EuclideanSpace.inner_single_left]
      have hR₀_L₀ : ∀ z : EuclideanSpace ℝ (Fin 1), R₀ (L₀ z) = z := by
        intro z
        ext i
        fin_cases i
        simp [R₀, hL₀_apply]
      let g : ℝ → ℝ := fun τ ↦ (ψ τ t₀ x₀).ofLp 0
      have hg_eq : ∀ τ : ℝ, g τ = x₀.ofLp 0 - ∫ s in t₀..τ, g s := by
        intro τ
        have hτ := hψ t₀ τ
        by_cases hint : IntervalIntegrable g MeasureTheory.volume t₀ τ
        · have hint_vec : IntervalIntegrable (fun s ↦ negVecField (ψ s t₀ x₀))
              MeasureTheory.volume t₀ τ := by
            have heq : (fun s ↦ negVecField (ψ s t₀ x₀)) = fun s ↦ -(R₀ (g s)) := by
              funext s
              simp only [negVecField_def, g]
              rw [← hL₀_apply, hR₀_L₀]
            rw [heq]
            exact IntervalIntegrable.neg ⟨R₀.integrable_comp hint.1, R₀.integrable_comp hint.2⟩
          have hcomm := L₀.intervalIntegral_comp_comm hint_vec
          have hLτ := congrArg L₀ hτ
          rw [map_add, ← hcomm] at hLτ
          have hinner_eq : (fun s ↦ L₀ (negVecField (ψ s t₀ x₀))) = fun s ↦ -g s := by
            ext s
            simp [hL₀_apply, negVecField_def, g]
          rw [hinner_eq, intervalIntegral.integral_neg] at hLτ
          simpa [g, hL₀_apply, sub_eq_add_neg] using hLτ
        · have hint_vec : ¬ IntervalIntegrable (fun s ↦ negVecField (ψ s t₀ x₀))
              MeasureTheory.volume t₀ τ := by
            intro hint_vec
            have hcomp : IntervalIntegrable (fun s ↦ L₀ (negVecField (ψ s t₀ x₀)))
                MeasureTheory.volume t₀ τ :=
              ⟨L₀.integrable_comp hint_vec.1, L₀.integrable_comp hint_vec.2⟩
            have hinner_eq : (fun s ↦ L₀ (negVecField (ψ s t₀ x₀))) = fun s ↦ -g s := by
              ext s
              simp [hL₀_apply, negVecField_def, g]
            rw [hinner_eq] at hcomp
            have hneg : (fun s ↦ -(-g s)) = g := funext fun s ↦ neg_neg (g s)
            exact hint (hneg ▸ hcomp.neg)
          rw [intervalIntegral.integral_undef hint, sub_zero]
          have hτ' : ψ τ t₀ x₀ = x₀ := by
            simpa [intervalIntegral.integral_undef hint_vec] using hτ
          simpa [g] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hτ'
      have hg_sol := unique_linear_integral_eq hg_eq t
      ext i
      fin_cases i
      simpa [g, negVecFlow_def, mul_comm] using hg_sol
  · refine ⟨by norm_num, le_rfl, by norm_num, fun x₀ _ t₀ t _ htt ↦ ?_⟩
    rw [negVecFlow_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-(t - t₀)) = Real.exp (-1 * (t - t₀)) := by ring_nf
    rw [hexp]
    linarith [mul_comm (Real.exp (-1 * (t - t₀))) ‖x₀‖, one_mul ‖x₀‖]

/-- Exact 1-step RK4 update of `negVecField` with step size `Δt = 3`:
`rk4Step negVecField 3 x = (11 / 8 : ℝ) • x`. -/
theorem rk4Step_negVecField_three (x : EuclideanSpace ℝ (Fin 1)) :
    rk4Step negVecField 3 x = (11 / 8 : ℝ) • x := by
  rw [rk4Step_def, rk4Stage4_def, rk4Stage3_def, rk4Stage2_def, rk4Stage1_def]
  ext i
  fin_cases i
  simp [negVecField]
  ring

private lemma exp_three_gt_twenty_seven_tenths_cube :
    (19683 / 1000 : ℝ) < Real.exp 3 := by
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp3]
  calc
    (19683 / 1000 : ℝ) = (27 / 10 : ℝ) ^ 3 := by norm_num
    _ < Real.exp 1 ^ 3 := by
      gcongr
      exact (by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9

/-- **Item 1a (`conv_Lyp_archiev.tex`, Theorem 4, `\label{eq:exponential_bound}`, Eq. `(26)`,
lines 502–524)**: under continuous-time exponential stability (`AssumesExpStableSystem`) with
`Δt = 3` and `N = 1`, the discrete RK4 simulator violates
`‖φ_N(NΔt, x) - φ_N(NΔt, y)‖ ≤ 2 k r₀ e^{-λ(NΔt)}`.
Repaired in `norm_simIterate_sub_le_exp_of_approx` (adding `+ 2 * ε`) and
`norm_simIterate_sub_le_exp` (assuming `IsExpStableSimulatorOn`). -/
theorem erratum1_theorem4_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L M r₀ k lam Δt : ℝ) (N : ℕ) (x y : EuclideanSpace ℝ (Fin 1)),
      AssumesExpStableSystem f φ L M r₀ k lam ∧
        0 < Δt ∧ 0 < N ∧
        x ∈ Metric.closedBall 0 r₀ ∧ y ∈ Metric.closedBall 0 r₀ ∧
        2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) <
          ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  refine ⟨negVecField, negVecFlow, 1, 0, 1, 1, 1, 3, 1, x, y,
    negVecField_assumesExpStableSystem, by norm_num, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [x]
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [y]
  · have hstep : simIterate (rk4Step negVecField) 1 3 x -
        simIterate (rk4Step negVecField) 1 3 y = (11 / 8 : ℝ) • (x - y) := by
      simp only [simIterate_succ, simIterate_zero, rk4Step_negVecField_three, smul_sub]
    have hdiff_norm : ‖x - y‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [x, y]
      norm_num
    have hlhs : ‖simIterate (rk4Step negVecField) 1 3 x -
        simIterate (rk4Step negVecField) 1 3 y‖ = 11 / 4 := by
      rw [hstep, norm_smul, Real.norm_of_nonneg (by norm_num), hdiff_norm]
      norm_num
    have hexp_inv : 2 * (1 : ℝ) * 1 * Real.exp (-1 * ((1 : ℕ) * 3)) = 2 * (Real.exp 3)⁻¹ := by
      have : (-1 : ℝ) * ((1 : ℕ) * 3) = -3 := by norm_num
      rw [this, Real.exp_neg]
      ring
    rw [hlhs, hexp_inv]
    have hexp3 := exp_three_gt_twenty_seven_tenths_cube
    calc
      2 * (Real.exp 3)⁻¹ < 2 * (19683 / 1000 : ℝ)⁻¹ := by gcongr
      _ < 11 / 4 := by norm_num

/-- **Item 1b (`conv_Lyp_archiev.tex`, Theorem 5, `\label{eq:multiplied_bound}`, Eq. `(29)`,
lines 530–538)**: under the same continuous-time assumptions (`AssumesExpStableSystem`) with
`Δt = 3` and `N = 1`, the discrete RK4 simulator violates
`‖φ_N(NΔt, x) - φ_N(NΔt, y)‖ ≤ √(2 k r₀ e^{-λT} a ‖x - y‖ + 2 k r₀ e^{-λT} b)`.
Repaired in `norm_simIterate_rk4Step_sub_le_sqrt_of_approx` and
`norm_simIterate_rk4Step_sub_le_sqrt`. -/
theorem erratum1_theorem5_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L M r₀ k lam Δt : ℝ) (N : ℕ) (x y : EuclideanSpace ℝ (Fin 1)),
      AssumesExpStableSystem f φ L M r₀ k lam ∧
        0 < Δt ∧ 0 < N ∧
        x ∈ Metric.closedBall 0 r₀ ∧ y ∈ Metric.closedBall 0 r₀ ∧
        Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) <
          ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  refine ⟨negVecField, negVecFlow, 1, 0, 1, 1, 1, 3, 1, x, y,
    negVecField_assumesExpStableSystem, by norm_num, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [x]
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [y]
  · have hstep : simIterate (rk4Step negVecField) 1 3 x -
        simIterate (rk4Step negVecField) 1 3 y = (11 / 8 : ℝ) • (x - y) := by
      simp only [simIterate_succ, simIterate_zero, rk4Step_negVecField_three, smul_sub]
    have hdiff_norm : ‖x - y‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [x, y]
      norm_num
    have hlhs : ‖simIterate (rk4Step negVecField) 1 3 x -
        simIterate (rk4Step negVecField) 1 3 y‖ = 11 / 4 := by
      rw [hstep, norm_smul, Real.norm_of_nonneg (by norm_num), hdiff_norm]
      norm_num
    have hα : rk4Amplification 1 3 = 123 / 8 := by
      rw [rk4Amplification_def]
      norm_num
    have ha : multiStepAmpA 1 (rk4Amplification 1 3) 1 = 131 / 8 := by
      rw [multiStepAmpA_def, hα]
      norm_num
    have hb : multiStepAmpB 1 (rk4Amplification 1 3) 0 1 = 0 := by
      rw [multiStepAmpB_succ, multiStepAmpB_zero]
      ring
    have hexp3 := exp_three_gt_twenty_seven_tenths_cube
    have hinside : 2 * (1 : ℝ) * 1 * Real.exp (-1 * ((1 : ℕ) * 3)) *
        multiStepAmpA 1 (rk4Amplification 1 3) 1 * ‖x - y‖ +
        2 * (1 : ℝ) * 1 * Real.exp (-1 * ((1 : ℕ) * 3)) *
          multiStepAmpB 1 (rk4Amplification 1 3) 0 1 < 4 := by
      rw [ha, hb, hdiff_norm]
      have hexp_eq : Real.exp (-1 * ((1 : ℕ) * 3)) = (Real.exp 3)⁻¹ := by
        have : (-1 : ℝ) * ((1 : ℕ) * 3) = -3 := by norm_num
        rw [this, Real.exp_neg]
      rw [hexp_eq]
      calc
        2 * (1 : ℝ) * 1 * (Real.exp 3)⁻¹ * (131 / 8) * 2 +
            2 * 1 * 1 * (Real.exp 3)⁻¹ * 0
            = (131 / 2) * (Real.exp 3)⁻¹ := by ring
        _ < (131 / 2) * (19683 / 1000 : ℝ)⁻¹ := by gcongr
        _ < 4 := by norm_num
    rw [hlhs]
    calc
      Real.sqrt _ < Real.sqrt 4 := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < 11 / 4 := by norm_num

/-- **Item 1c (`conv_Lyp_archiev.tex`, Theorem 6, Eq. `(32)`, lines 586–592)**:
under `AssumesExpStableSystem` with `P = I₁`, `Δt = 3`, `N = 1`, the discrete RK4 energy
violates `E[φ_N(NΔt, x)] ≤ (k_E / 2) k^2 e^{-2λ(NΔt)} ‖x‖^2`.
Repaired in `quadraticEnergy_le_of_norm_le_exp` when `φ_N` itself satisfies the exponential
bound. -/
theorem erratum1_theorem6_counterexample :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (hP : P.PosDef)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L M r₀ k lam Δt : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)),
      AssumesExpStableSystem f φ L M r₀ k lam ∧
        0 < Δt ∧ 0 < N ∧
        x ∈ Metric.closedBall 0 r₀ ∧
        (maxEigenvalue hP.isHermitian / 2) * k ^ 2 *
            Real.exp (-2 * lam * ((N : ℝ) * Δt)) * ‖x‖ ^ 2 <
          quadraticEnergy P (simIterate (rk4Step f) N Δt x) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  refine ⟨1, Matrix.PosDef.one, negVecField, negVecFlow, 1, 0, 1, 1, 1, 3, 1, x,
    negVecField_assumesExpStableSystem, by norm_num, Nat.zero_lt_one, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [x]
  · have hx_norm : ‖x‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x]
    have hstep : simIterate (rk4Step negVecField) 1 3 x = (11 / 8 : ℝ) • x := by
      simp only [simIterate_succ, simIterate_zero, rk4Step_negVecField_three]
    have hlhs : quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (simIterate (rk4Step negVecField) 1 3 x) = 121 / 128 := by
      rw [hstep, quadraticEnergy_one_eq_half_norm_sq, norm_smul,
        Real.norm_of_nonneg (by norm_num), hx_norm]
      norm_num
    have hexp6 : (19683 / 1000 : ℝ) ^ 2 < Real.exp 6 := by
      have h6 : Real.exp 6 = Real.exp 3 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h6]
      exact pow_lt_pow_left₀ exp_three_gt_twenty_seven_tenths_cube (by norm_num) (by norm_num)
    rw [hlhs, maxEigenvalue_one_fin1, hx_norm]
    have hexp_eq : Real.exp (-2 * 1 * ((1 : ℕ) * 3)) = (Real.exp 6)⁻¹ := by
      have : (-2 : ℝ) * 1 * ((1 : ℕ) * 3) = -6 := by norm_num
      rw [this, Real.exp_neg]
    rw [hexp_eq]
    calc
      (1 / 2 : ℝ) * 1 ^ 2 * (Real.exp 6)⁻¹ * 1 ^ 2
          = (1 / 2) * (Real.exp 6)⁻¹ := by ring
      _ < (1 / 2) * ((19683 / 1000 : ℝ) ^ 2)⁻¹ := by gcongr
      _ < 121 / 128 := by norm_num

end Item1ContinuousVsDiscrete

/-! ### Item 2: Free Dummy Variable `τ` in Theorem 6's Energy-Integral Bound -/

section Item2EnergyIntegralDummy

/-- **Item 2 (`conv_Lyp_archiev.tex`, Theorem 6, Eq. `(33)`, lines 594–597)**:
the printed inequality `V[t, x(t)] ≤ T (k_E / 2) k^2 e^{-2λ(τ - t)} ‖x(t)‖^2` leaves the
integration dummy `τ` free on the right-hand side; evaluating at `τ = t + T = 1` for
`ψ(s) = e^{-s} x₀` (`P = I₁`, `k = 1`, `λ = 1`, `t = 0`, `T = 1`, `‖x₀‖ = 1`) yields
`V[0, x₀] = (1 - e^{-2}) / 4 > e^{-2} / 2`.
Repaired in `energyIntegral_le_exp_bound` and `energyIntegral_le_mul_horizon`. -/
theorem erratum2_theorem6_integral_counterexample :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (hP : P.PosDef)
      (ψ : ℝ → EuclideanSpace ℝ (Fin 1)) (t T k lam tau : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      0 < T ∧ 1 ≤ k ∧ 0 < lam ∧ tau ∈ Set.Icc t (t + T) ∧
        IntervalIntegrable (fun s ↦ quadraticEnergy P (ψ s)) MeasureTheory.volume t (t + T) ∧
        (∀ s ∈ Set.Icc t (t + T), ‖ψ s‖ ≤ k * ‖x‖ * Real.exp (-lam * (s - t))) ∧
        T * (maxEigenvalue hP.isHermitian / 2) * k ^ 2 *
            Real.exp (-2 * lam * (tau - t)) * ‖x‖ ^ 2 <
          energyIntegral P ψ t T := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ Real.exp (-s) • x
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hE_eq : ∀ s : ℝ, quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) (ψ s) =
      (1 / 2 : ℝ) * Real.exp (-2 * s) := by
    intro s
    rw [quadraticEnergy_one_eq_half_norm_sq, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), hx_norm, mul_one]
    have hsq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hsq]
  have hint : IntervalIntegrable
      (fun s ↦ quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) (ψ s))
      MeasureTheory.volume 0 (0 + 1) := by
    have heq : (fun s ↦ quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) (ψ s)) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (-2 * s) := funext hE_eq
    rw [heq]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hV_eq : energyIntegral (1 : Matrix (Fin 1) (Fin 1) ℝ) ψ 0 1 =
      (1 - Real.exp (-2)) / 4 := by
    rw [energyIntegral_def, zero_add]
    have heq : (fun s ↦ quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) (ψ s)) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (-2 * s) := funext hE_eq
    rw [heq, intervalIntegral.integral_const_mul]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * u)) (Real.exp (-2 * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      convert h1.exp.const_mul (-(1 / 2 : ℝ)) using 1
      ring
    have hint0 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-2 * s))
        MeasureTheory.volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint0]
    norm_num
    ring
  refine ⟨1, Matrix.PosDef.one, ψ, 0, 1, 1, 1, 1, x,
    by norm_num, le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩, hint, ?_, ?_⟩
  · intro s _
    simp [ψ, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), hx_norm]
  · rw [hV_eq, maxEigenvalue_one_fin1, hx_norm]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ < Real.exp 1 ^ 2 := by
          gcongr
          exact (by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
    have hpos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    have hlt : 3 * Real.exp (-2) < 1 := by
      rw [Real.exp_neg]
      calc
        3 * (Real.exp 2)⁻¹ < 3 * (4 : ℝ)⁻¹ := by gcongr
        _ < 1 := by norm_num
    have hsim : (1 : ℝ) * (1 / 2) * 1 ^ 2 * Real.exp (-2 * 1 * (1 - 0)) * 1 ^ 2 =
        Real.exp (-2) / 2 := by
      norm_num
      ring
    rw [hsim]
    linarith

end Item2EnergyIntegralDummy

/-! ### Item 3: Omitted State-Norm Factor `k r₀ e^{-λT}` in Theorems 7 and 8 -/

section Item3EnergySlopeFactor

/-- Exact 1-step RK4 update of `negVecField` with step size `Δt = 1 / 100`:
`rk4Step negVecField (1 / 100) z = (2376119601 / 2400000000 : ℝ) • z`. -/
theorem rk4Step_negVecField_dt001 (z : EuclideanSpace ℝ (Fin 1)) :
    rk4Step negVecField (1 / 100) z = (2376119601 / 2400000000 : ℝ) • z := by
  rw [rk4Step_def, rk4Stage4_def, rk4Stage3_def, rk4Stage2_def, rk4Stage1_def]
  ext i
  fin_cases i
  simp [negVecField]
  ring

/-- The 1-step RK4 simulator for `negVecField` with `Δt = 1 / 100` is exponentially stable on
`Metric.closedBall 0 10` with `k = 1`, `λ = 9 / 10`, `N = 1`. -/
theorem negVecField_rk4_isExpStableSimulatorOn_10 :
    IsExpStableSimulatorOn (rk4Step negVecField) (1 / 100) 10 1 (9 / 10) 1 := by
  refine ⟨by norm_num, le_rfl, by norm_num, fun x₀ _ ↦ ?_⟩
  rw [simIterate_succ, simIterate_zero, rk4Step_negVecField_dt001, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  have hexp : (2376119601 / 2400000000 : ℝ) ≤ Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := by
    have h1 : (2376119601 / 2400000000 : ℝ) ≤ -(9 / 10) * ((1 : ℕ) * (1 / 100)) + 1 := by
      norm_num
    exact h1.trans (Real.add_one_le_exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))))
  calc
    (2376119601 / 2400000000 : ℝ) * ‖x₀‖
        ≤ Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg x₀)
    _ = 1 * ‖x₀‖ * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := by ring

/-- **Item 3 (`conv_Lyp_archiev.tex`, Theorem 7, `\label{eq:energy_slope_bound}`, Eq. `(34)`,
lines 620–626, and Theorem 8, Eq. `(38)`, lines 672–682)**:
when `k r₀ e^{-λ(NΔt)} > 1` (`r₀ = 10`, `k = 1`, `λ = 9 / 10`, `Δt = 1 / 100`, `N = 1`, `P = I₁`),
omitting the state-norm factor `k r₀ e^{-λ(NΔt)}` underestimates `|E[φ_N(NΔt, x)] - E[φ_N(NΔt, y)]|`
at `x = 10`, `y = 9` (`|E(Φ(10)) - E(Φ(9))| > 9 > 5 ≥ k_E √(...)`).
Repaired in `abs_quadraticEnergy_simIterate_sub_le_scaled` (general `k r₀ e^{-λ(NΔt)}`) and
`abs_quadraticEnergy_simIterate_sub_le` (when `k r₀ e^{-λ(NΔt)} ≤ 1`). -/
theorem erratum3_theorem7_and_8_counterexample :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (hP : P.PosDef)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L M Δt r₀ k lam : ℝ) (N : ℕ) (x y : EuclideanSpace ℝ (Fin 1)),
      0 ≤ L ∧ 0 < Δt ∧ 0 < N ∧
        IsAffinelyBounded f L M ∧
        IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N ∧
        x ∈ Metric.closedBall 0 r₀ ∧ y ∈ Metric.closedBall 0 r₀ ∧
        maxEigenvalue hP.isHermitian *
            Real.sqrt
              (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                  multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
                2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                  multiStepAmpB L (rk4Amplification L Δt) M N) <
          |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
            quadraticEnergy P (simIterate (rk4Step f) N Δt y)| := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (10 : ℝ))
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (9 : ℝ))
  refine ⟨1, Matrix.PosDef.one, negVecField, 1, 0, 1 / 100, 10, 1, 9 / 10, 1, x, y,
    by norm_num, by norm_num, Nat.zero_lt_one, ?_,
    negVecField_rk4_isExpStableSimulatorOn_10, ?_, ?_, ?_⟩
  · intro u _ v _
    rw [negVecField_def, negVecField_def, neg_sub_neg, norm_sub_rev, one_mul, add_zero]
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [x]
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [y]
    norm_num
  · have hx_norm : ‖x‖ = 10 := by
      rw [EuclideanSpace.norm_eq]
      simp [x]
    have hy_norm : ‖y‖ = 9 := by
      rw [EuclideanSpace.norm_eq]
      simp [y]
    have hdiff_norm : ‖x - y‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x, y]
      norm_num
    have hEx : quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (simIterate (rk4Step negVecField) 1 (1 / 100) x) =
        (1 / 2 : ℝ) * (2376119601 / 2400000000 : ℝ) ^ 2 * 100 := by
      rw [simIterate_succ, simIterate_zero, rk4Step_negVecField_dt001,
        quadraticEnergy_one_eq_half_norm_sq, norm_smul, Real.norm_of_nonneg (by norm_num), hx_norm]
      ring
    have hEy : quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (simIterate (rk4Step negVecField) 1 (1 / 100) y) =
        (1 / 2 : ℝ) * (2376119601 / 2400000000 : ℝ) ^ 2 * 81 := by
      rw [simIterate_succ, simIterate_zero, rk4Step_negVecField_dt001,
        quadraticEnergy_one_eq_half_norm_sq, norm_smul, Real.norm_of_nonneg (by norm_num), hy_norm]
      ring
    have hlhs_gt : 9 < |quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (simIterate (rk4Step negVecField) 1 (1 / 100) x) -
        quadraticEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (simIterate (rk4Step negVecField) 1 (1 / 100) y)| := by
      rw [hEx, hEy, abs_of_pos (by norm_num)]
      norm_num
    have hα : rk4Amplification 1 (1 / 100) < 2 / 100 := by
      rw [rk4Amplification_def]
      norm_num
    have ha : multiStepAmpA 1 (rk4Amplification 1 (1 / 100)) 1 < 102 / 100 := by
      rw [multiStepAmpA_def]
      linarith
    have hb : multiStepAmpB 1 (rk4Amplification 1 (1 / 100)) 0 1 = 0 := by
      rw [multiStepAmpB_succ, multiStepAmpB_zero]
      ring
    have hexp_le : Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num
    have hinside : 2 * (1 : ℝ) * 10 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
        multiStepAmpA 1 (rk4Amplification 1 (1 / 100)) 1 * ‖x - y‖ +
        2 * (1 : ℝ) * 10 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
          multiStepAmpB 1 (rk4Amplification 1 (1 / 100)) 0 1 ≤ 25 := by
      rw [hb, hdiff_norm]
      have hexp0 : 0 ≤ Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := Real.exp_nonneg _
      have hα0 : 0 ≤ rk4Amplification 1 (1 / 100) :=
        rk4Amplification_nonneg zero_le_one (by norm_num)
      have ha0 : 0 ≤ multiStepAmpA 1 (rk4Amplification 1 (1 / 100)) 1 :=
        multiStepAmpA_nonneg (by linarith) 1
      calc
        2 * (1 : ℝ) * 10 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
            multiStepAmpA 1 (rk4Amplification 1 (1 / 100)) 1 * 1 +
            2 * 1 * 10 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) * 0
            = 20 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
              multiStepAmpA 1 (rk4Amplification 1 (1 / 100)) 1 := by ring
        _ ≤ 20 * 1 * (102 / 100) := by gcongr
        _ ≤ 25 := by norm_num
    rw [maxEigenvalue_one_fin1, one_mul]
    calc
      Real.sqrt _ ≤ Real.sqrt 25 := Real.sqrt_le_sqrt hinside
      _ = 5 := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < 9 := by norm_num
      _ < _ := hlhs_gt

end Item3EnergySlopeFactor

/-! ### Item 4: Omitted `k_E` Factor in Theorem 9 (Eq. `(42)`) -/

section Item4Theorem9Margin

open Matrix

/-- Coupled linear vector field `f(z₀, z₁) = (-z₀ + 10⁻³ z₁, -z₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coupled2DField (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then -z.ofLp 0 + (1 / 1000 : ℝ) * z.ofLp 1 else -z.ofLp 1)

/-- Definitional unfolding of `coupled2DField`. -/
lemma coupled2DField_def (z : EuclideanSpace ℝ (Fin 2)) :
    coupled2DField z =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then -z.ofLp 0 + (1 / 1000 : ℝ) * z.ofLp 1 else -z.ofLp 1) := rfl

private lemma coupled2DField_ofLp_zero (z : EuclideanSpace ℝ (Fin 2)) :
    (coupled2DField z).ofLp 0 = -z.ofLp 0 + (1 / 1000 : ℝ) * z.ofLp 1 := rfl

private lemma coupled2DField_ofLp_one (z : EuclideanSpace ℝ (Fin 2)) :
    (coupled2DField z).ofLp 1 = -z.ofLp 1 := rfl

/-- Diagonal weight matrix `P = diag(5 × 10⁹, 200)` on `EuclideanSpace ℝ (Fin 2)`. -/
def coupled2DMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (5 * 10 ^ 9 : ℝ) else 200)

/-- Definitional unfolding of `coupled2DMatrix`. -/
lemma coupled2DMatrix_def :
    coupled2DMatrix =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (5 * 10 ^ 9 : ℝ) else 200) := rfl

/-- `coupled2DMatrix` is strictly positive definite. -/
theorem coupled2DMatrix_posDef : coupled2DMatrix.PosDef := by
  refine Matrix.PosDef.diagonal (fun i : Fin 2 ↦ ?_)
  fin_cases i <;> norm_num

/-- Explicit coordinate formula for `quadraticEnergy coupled2DMatrix z`. -/
theorem quadraticEnergy_coupled2DMatrix (z : EuclideanSpace ℝ (Fin 2)) :
    quadraticEnergy coupled2DMatrix z =
      (2500000000 : ℝ) * (z.ofLp 0) ^ 2 + 100 * (z.ofLp 1) ^ 2 := by
  rw [quadraticEnergy_def]
  simp only [coupled2DMatrix, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  norm_num
  ring

/-- `coupled2DField` satisfies `IsAffinelyBounded coupled2DField 2 0`. -/
theorem coupled2DField_isAffinelyBounded : IsAffinelyBounded coupled2DField 2 0 := by
  intro u _ v _
  rw [add_zero]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))]
  have h1 : ‖coupled2DField u - coupled2DField v‖ ^ 2 =
      (-(u.ofLp 0 - v.ofLp 0) + (1 / 1000 : ℝ) * (u.ofLp 1 - v.ofLp 1)) ^ 2 +
        (-(u.ofLp 1 - v.ofLp 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, coupled2DField_ofLp_zero, coupled2DField_ofLp_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ‖u - v‖ ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [h1, mul_pow, h2]
  have hcross : (-(u.ofLp 0 - v.ofLp 0) + (1 / 1000 : ℝ) * (u.ofLp 1 - v.ofLp 1)) ^ 2 ≤
      2 * (u.ofLp 0 - v.ofLp 0) ^ 2 + 2 * ((1 / 1000 : ℝ) * (u.ofLp 1 - v.ofLp 1)) ^ 2 := by
    nlinarith [sq_nonneg ((u.ofLp 0 - v.ofLp 0) + (1 / 1000 : ℝ) * (u.ofLp 1 - v.ofLp 1))]
  nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]

/-- Exact 1-step RK4 update of `coupled2DField` at step size `Δt = 1 / 100`. -/
theorem rk4Step_coupled2DField_dt001 (z : EuclideanSpace ℝ (Fin 2)) :
    (rk4Step coupled2DField (1 / 100) z).ofLp 0 =
        (2376119601 / 2400000000 : ℝ) * z.ofLp 0 +
          (5940299 / 600000000000 : ℝ) * z.ofLp 1 ∧
      (rk4Step coupled2DField (1 / 100) z).ofLp 1 =
        (2376119601 / 2400000000 : ℝ) * z.ofLp 1 := by
  have hk1_0 : (rk4Stage1 coupled2DField z).ofLp 0 =
      -z.ofLp 0 + (1 / 1000 : ℝ) * z.ofLp 1 :=
    coupled2DField_ofLp_zero z
  have hk1_1 : (rk4Stage1 coupled2DField z).ofLp 1 = -z.ofLp 1 :=
    coupled2DField_ofLp_one z
  have hk2_0 : (rk4Stage2 coupled2DField (1 / 100) z).ofLp 0 =
      -(z.ofLp 0 + (1 / 200 : ℝ) * (-z.ofLp 0 + (1 / 1000) * z.ofLp 1)) +
        (1 / 1000 : ℝ) * (z.ofLp 1 + (1 / 200) * (-z.ofLp 1)) := by
    rw [rk4Stage2_def, coupled2DField_ofLp_zero]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hk1_0, hk1_1]
    norm_num
  have hk2_1 : (rk4Stage2 coupled2DField (1 / 100) z).ofLp 1 =
      -(z.ofLp 1 + (1 / 200 : ℝ) * (-z.ofLp 1)) := by
    rw [rk4Stage2_def, coupled2DField_ofLp_one]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk1_1]
    norm_num
  have hk3_0 : (rk4Stage3 coupled2DField (1 / 100) z).ofLp 0 =
      -(z.ofLp 0 + (1 / 200 : ℝ) * (rk4Stage2 coupled2DField (1 / 100) z).ofLp 0) +
        (1 / 1000 : ℝ) *
          (z.ofLp 1 + (1 / 200) * (rk4Stage2 coupled2DField (1 / 100) z).ofLp 1) := by
    rw [rk4Stage3_def, coupled2DField_ofLp_zero]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hk3_1 : (rk4Stage3 coupled2DField (1 / 100) z).ofLp 1 =
      -(z.ofLp 1 + (1 / 200 : ℝ) * (rk4Stage2 coupled2DField (1 / 100) z).ofLp 1) := by
    rw [rk4Stage3_def, coupled2DField_ofLp_one]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hk4_0 : (rk4Stage4 coupled2DField (1 / 100) z).ofLp 0 =
      -(z.ofLp 0 + (1 / 100 : ℝ) * (rk4Stage3 coupled2DField (1 / 100) z).ofLp 0) +
        (1 / 1000 : ℝ) *
          (z.ofLp 1 + (1 / 100) * (rk4Stage3 coupled2DField (1 / 100) z).ofLp 1) := by
    rw [rk4Stage4_def, coupled2DField_ofLp_zero]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hk4_1 : (rk4Stage4 coupled2DField (1 / 100) z).ofLp 1 =
      -(z.ofLp 1 + (1 / 100 : ℝ) * (rk4Stage3 coupled2DField (1 / 100) z).ofLp 1) := by
    rw [rk4Stage4_def, coupled2DField_ofLp_one]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rw [rk4Step_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hk4_0, hk3_0, hk2_0, hk1_0, hk3_1, hk2_1]
    ring
  · rw [rk4Step_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hk4_1, hk3_1, hk2_1, hk1_1]
    ring

/-- Uniform 2001-point grid along the `z₁`-axis in `energySublevel coupled2DMatrix 1`. -/
noncomputable def coupled2DGridPoint (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else -(1 / 10 : ℝ) + (j : ℝ) / 10000)

/-- Definitional unfolding of `coupled2DGridPoint`. -/
lemma coupled2DGridPoint_def (j : ℕ) :
    coupled2DGridPoint j =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else -(1 / 10 : ℝ) + (j : ℝ) / 10000) :=
  rfl

private lemma coupled2DGridPoint_ofLp_zero (j : ℕ) :
    (coupled2DGridPoint j).ofLp 0 = 0 := rfl

private lemma coupled2DGridPoint_ofLp_one (j : ℕ) :
    (coupled2DGridPoint j).ofLp 1 = -(1 / 10 : ℝ) + (j : ℝ) / 10000 := rfl

/-- Finite `δ`-sample set `𝕊_δ` of 2001 points in `energySublevel coupled2DMatrix 1`. -/
noncomputable def coupled2DSampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.image coupled2DGridPoint (Finset.range 2001) : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `coupled2DSampleSet`. -/
lemma coupled2DSampleSet_def :
    coupled2DSampleSet =
      (Finset.image coupled2DGridPoint (Finset.range 2001) : Set (EuclideanSpace ℝ (Fin 2))) :=
  rfl

private lemma coupled2DSublevel_subset_and_cover :
    energySublevel coupled2DMatrix 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 5) ∧
      IsDeltaCover coupled2DSampleSet (energySublevel coupled2DMatrix 1) (6 / 100000) := by
  have hsub_coords : ∀ z ∈ energySublevel coupled2DMatrix 1,
      |z.ofLp 0| ≤ 1 / 50000 ∧ |z.ofLp 1| ≤ 1 / 10 := by
    intro z hz
    rw [mem_energySublevel_iff, quadraticEnergy_coupled2DMatrix] at hz
    have h0_nn : 0 ≤ (z.ofLp 0) ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ (z.ofLp 1) ^ 2 := sq_nonneg _
    have h0_sq : |z.ofLp 0| ^ 2 ≤ (1 / 50000 : ℝ) ^ 2 := by
      rw [sq_abs]
      nlinarith
    have h1_sq : |z.ofLp 1| ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [sq_abs]
      nlinarith
    exact ⟨(sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp h0_sq,
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp h1_sq⟩
  refine ⟨?_, Finset.finite_toSet _, ?_, ?_⟩
  · intro z hz
    obtain ⟨h0, h1⟩ := hsub_coords z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_sq₀ (norm_nonneg z) (by norm_num), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0_sq : (z.ofLp 0) ^ 2 ≤ (1 / 50000 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1_sq : (z.ofLp 1) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  · intro z hz
    simp only [coupled2DSampleSet, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨j, hj_lt, rfl⟩ := hz
    rw [mem_energySublevel_iff, quadraticEnergy_coupled2DMatrix]
    have hj_le : (j : ℝ) ≤ 2000 := by exact_mod_cast Nat.lt_succ_iff.mp hj_lt
    have hcoord0 : (coupled2DGridPoint j).ofLp 0 = 0 := coupled2DGridPoint_ofLp_zero j
    have hcoord1 : (coupled2DGridPoint j).ofLp 1 = -(1 / 10 : ℝ) + (j : ℝ) / 10000 :=
      coupled2DGridPoint_ofLp_one j
    have hy_abs : |-(1 / 10 : ℝ) + (j : ℝ) / 10000| ≤ 1 / 10 := by
      rw [abs_le]
      have h0 : 0 ≤ (j : ℝ) / 10000 := by positivity
      have h1 : (j : ℝ) / 10000 ≤ 2 / 10 := by linarith
      constructor <;> linarith
    have hy_sq : (-(1 / 10 : ℝ) + (j : ℝ) / 10000) ^ 2 ≤ 1 / 100 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
      rw [sq_abs] at h
      linarith [show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num]
    rw [hcoord0, hcoord1]
    nlinarith
  · intro z hz
    obtain ⟨h0, h1⟩ := hsub_coords z hz
    have h1_bounds := abs_le.mp h1
    let u : ℝ := (z.ofLp 1 + 1 / 10) * 10000
    have hu_nn : 0 ≤ u := by
      dsimp only [u]
      linarith [h1_bounds.1]
    have hu_le : u ≤ 2000 := by
      dsimp only [u]
      linarith [h1_bounds.2]
    let j : ℕ := min (Nat.floor (u + 1 / 2)) 2000
    have hj_le : j ≤ 2000 := min_le_right _ _
    have hj_mem : coupled2DGridPoint j ∈ coupled2DSampleSet := by
      simp only [coupled2DSampleSet, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      exact ⟨j, by omega, rfl⟩
    refine ⟨coupled2DGridPoint j, hj_mem, ?_⟩
    have huj_abs : |u - (j : ℝ)| ≤ 1 / 2 := by
      rcases le_or_gt (Nat.floor (u + 1 / 2)) 2000 with hfl | hfl
      · have hj_eq : (j : ℝ) = (Nat.floor (u + 1 / 2) : ℝ) := by
          simp [j, Nat.min_eq_left hfl]
        rw [hj_eq]
        have hfl_le : (Nat.floor (u + 1 / 2) : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith)
        have hlt_fl : u + 1 / 2 < (Nat.floor (u + 1 / 2) : ℝ) + 1 :=
          Nat.lt_floor_add_one (u + 1 / 2)
        rw [abs_le]
        constructor <;> linarith
      · have hj_eq : (j : ℝ) = 2000 := by simp [j, Nat.min_eq_right hfl.le]
        rw [hj_eq]
        have h2000_le : (2000 : ℝ) + 1 ≤ (Nat.floor (u + 1 / 2) : ℝ) := by exact_mod_cast hfl
        have hfl_le : (Nat.floor (u + 1 / 2) : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith)
        rw [abs_le]
        constructor <;> linarith
    have hdiff1 : z.ofLp 1 - (coupled2DGridPoint j).ofLp 1 = (1 / 10000 : ℝ) * (u - (j : ℝ)) := by
      rw [coupled2DGridPoint_ofLp_one]
      dsimp only [u]
      ring
    have hdiff1_abs : |z.ofLp 1 - (coupled2DGridPoint j).ofLp 1| ≤ 1 / 20000 := by
      rw [hdiff1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
      linarith
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [coupled2DGridPoint_ofLp_zero, sub_zero]
    have h0_sq : (z.ofLp 0) ^ 2 ≤ (1 / 50000 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1_sq : (z.ofLp 1 - (coupled2DGridPoint j).ofLp 1) ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff1_abs 2
    nlinarith

/-- **Item 4 (`conv_Lyp_archiev.tex`, Theorem 9, `\label{eq:gamma_cond_02}`, Eq. `(42)`,
lines 708–720 vs. Eq. `(47)`, lines 754–756)**:
omitting `k_E` from Eq. `(42)` (`√(2 k r₀ e^{-λT} a δ + 2 k r₀ e^{-λT} b) ≤ γ`) breaks
forward invariance of `𝕊 = {z | E(z) ≤ 1}` on `EuclideanSpace ℝ (Fin 2)` even when `𝕊 ⊆ 𝔻₀`
and `𝕊_δ` is a genuine finite `δ`-cover of `𝕊`: all 2001 sample points satisfy
`E(Φ(x_δ)) ≤ 1 - γ` and Eq. `(42)` holds strictly, yet `z* = (1.6 × 10⁻⁵, 0.06) ∈ 𝕊` maps to
`E(Φ(z*)) > 1.028 > 1`.
Repaired in `isEnergyForwardInvariant_of_deltaCover_scaled` (and
`isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one`). -/
theorem erratum4_theorem9_eq42_counterexample :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (_ : P.PosDef)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L M Δt r₀ k lam ell delta gamma : ℝ) (N : ℕ)
      (S_delta : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ L ∧ 0 < Δt ∧ 0 < N ∧ 0 < gamma ∧
        IsAffinelyBounded f L M ∧
        IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N ∧
        energySublevel P ell ⊆ Metric.closedBall 0 r₀ ∧
        IsDeltaCover S_delta (energySublevel P ell) delta ∧
        (∀ x_delta ∈ S_delta,
          quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - gamma) ∧
        Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * delta +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) ≤ gamma ∧
        ¬ IsEnergyForwardInvariant P (rk4Step f) N Δt ell := by
  obtain ⟨hsub, hcov⟩ := coupled2DSublevel_subset_and_cover
  have hsim_stable : IsExpStableSimulatorOn (rk4Step coupled2DField)
      (1 / 100) (1 / 5) 2 (9 / 10) 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun x₀ _ ↦ ?_⟩
    rw [simIterate_succ, simIterate_zero]
    have h0_eq : rk4Step coupled2DField (1 / 100) 0 = 0 := by
      ext i
      fin_cases i
      · change (rk4Step coupled2DField (1 / 100) 0).ofLp 0 = 0
        rw [(rk4Step_coupled2DField_dt001 0).1]
        simp
      · change (rk4Step coupled2DField (1 / 100) 0).ofLp 1 = 0
        rw [(rk4Step_coupled2DField_dt001 0).2]
        simp
    have hlip := norm_rk4Step_sub_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 100)
      coupled2DField_isAffinelyBounded x₀ 0
    rw [h0_eq, sub_zero, sub_zero, mul_zero, add_zero] at hlip
    have hα : rk4Amplification 2 (1 / 100) < 1 / 10 := by
      rw [rk4Amplification_def]
      norm_num
    have hexp : (1982 / 1000 : ℝ) ≤ 2 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := by
      have h1 : (991 / 1000 : ℝ) ≤ -(9 / 10) * ((1 : ℕ) * (1 / 100)) + 1 := by norm_num
      linarith [h1.trans (Real.add_one_le_exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))))]
    have hfac : 1 + 2 * rk4Amplification 2 (1 / 100) ≤
        2 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := by
      linarith
    calc
      ‖rk4Step coupled2DField (1 / 100) x₀‖
          ≤ (1 + 2 * rk4Amplification 2 (1 / 100)) * ‖x₀‖ := hlip
      _ ≤ (2 * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100)))) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right hfac (norm_nonneg x₀)
      _ = 2 * ‖x₀‖ * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := by ring
  refine ⟨coupled2DMatrix, coupled2DMatrix_posDef, coupled2DField, 2, 0, 1 / 100, 1 / 5, 2,
    9 / 10, 1, 6 / 100000, 8 / 1000, 1, coupled2DSampleSet,
    by norm_num, by norm_num, Nat.zero_lt_one, by norm_num,
    coupled2DField_isAffinelyBounded, hsim_stable, hsub, hcov, ?_, ?_, ?_⟩
  · intro x_delta hxδ
    simp only [coupled2DSampleSet, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hxδ
    obtain ⟨j, hj_lt, rfl⟩ := hxδ
    have hj_le : (j : ℝ) ≤ 2000 := by exact_mod_cast Nat.lt_succ_iff.mp hj_lt
    have hcoord0 : (coupled2DGridPoint j).ofLp 0 = 0 := coupled2DGridPoint_ofLp_zero j
    have hcoord1 : (coupled2DGridPoint j).ofLp 1 = -(1 / 10 : ℝ) + (j : ℝ) / 10000 :=
      coupled2DGridPoint_ofLp_one j
    have hy_abs : |-(1 / 10 : ℝ) + (j : ℝ) / 10000| ≤ 1 / 10 := by
      rw [abs_le]
      have h0 : 0 ≤ (j : ℝ) / 10000 := by positivity
      have h1 : (j : ℝ) / 10000 ≤ 2 / 10 := by linarith
      constructor <;> linarith
    have hy_sq : (-(1 / 10 : ℝ) + (j : ℝ) / 10000) ^ 2 ≤ 1 / 100 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
      rw [sq_abs] at h
      linarith [show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num]
    rw [simIterate_succ, simIterate_zero, quadraticEnergy_coupled2DMatrix]
    obtain ⟨hstep0, hstep1⟩ := rk4Step_coupled2DField_dt001 (coupled2DGridPoint j)
    rw [hstep0, hstep1, hcoord0, hcoord1, mul_zero, zero_add]
    nlinarith [sq_nonneg (-(1 / 10 : ℝ) + (j : ℝ) / 10000)]
  · have hα : rk4Amplification 2 (1 / 100) < 3 / 100 := by
      rw [rk4Amplification_def]
      norm_num
    have ha : multiStepAmpA 2 (rk4Amplification 2 (1 / 100)) 1 < 106 / 100 := by
      rw [multiStepAmpA_def]
      linarith
    have hb : multiStepAmpB 2 (rk4Amplification 2 (1 / 100)) 0 1 = 0 := by
      rw [multiStepAmpB_succ, multiStepAmpB_zero]
      ring
    have hexp_le : Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num
    have hinside : 2 * (2 : ℝ) * (1 / 5) * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
        multiStepAmpA 2 (rk4Amplification 2 (1 / 100)) 1 * (6 / 100000) +
        2 * (2 : ℝ) * (1 / 5) * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
          multiStepAmpB 2 (rk4Amplification 2 (1 / 100)) 0 1 ≤ (8 / 1000 : ℝ) ^ 2 := by
      rw [hb]
      have hexp0 : 0 ≤ Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) := Real.exp_nonneg _
      have hα0 : 0 ≤ rk4Amplification 2 (1 / 100) :=
        rk4Amplification_nonneg (by norm_num) (by norm_num)
      have ha0 : 0 ≤ multiStepAmpA 2 (rk4Amplification 2 (1 / 100)) 1 :=
        multiStepAmpA_nonneg (by linarith) 1
      calc
        2 * (2 : ℝ) * (1 / 5) * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
            multiStepAmpA 2 (rk4Amplification 2 (1 / 100)) 1 * (6 / 100000) +
            2 * 2 * (1 / 5) * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) * 0
            = (6 / 125000) * Real.exp (-(9 / 10) * ((1 : ℕ) * (1 / 100))) *
              multiStepAmpA 2 (rk4Amplification 2 (1 / 100)) 1 := by ring
        _ ≤ (6 / 125000) * 1 * (106 / 100) := by gcongr
        _ ≤ (8 / 1000 : ℝ) ^ 2 := by norm_num
    calc
      Real.sqrt _ ≤ Real.sqrt ((8 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hinside
      _ = 8 / 1000 := Real.sqrt_sq (by norm_num)
  · intro hinv
    let z_star : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (16 / 1000000 : ℝ) else (6 / 100 : ℝ))
    have hz_mem : z_star ∈ energySublevel coupled2DMatrix 1 := by
      rw [mem_energySublevel_iff, quadraticEnergy_coupled2DMatrix]
      have h0 : z_star.ofLp 0 = 16 / 1000000 := by simp [z_star]
      have h1 : z_star.ofLp 1 = 6 / 100 := by simp [z_star]
      rw [h0, h1]
      norm_num
    have hstep_mem := hinv z_star hz_mem
    rw [mem_energySublevel_iff, simIterate_succ, simIterate_zero,
      quadraticEnergy_coupled2DMatrix] at hstep_mem
    obtain ⟨hstep0, hstep1⟩ := rk4Step_coupled2DField_dt001 z_star
    have h0 : z_star.ofLp 0 = 16 / 1000000 := by simp [z_star]
    have h1 : z_star.ofLp 1 = 6 / 100 := by simp [z_star]
    rw [hstep0, hstep1, h0, h1] at hstep_mem
    norm_num at hstep_mem

end Item4Theorem9Margin

end Papers.arxiv_2311_11372

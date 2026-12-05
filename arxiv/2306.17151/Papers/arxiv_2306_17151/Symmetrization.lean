module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.QAggregation
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Bernstein

/-!
# Empirical-Process Symmetrization, Ledoux–Talagrand Contraction, and Bernstein Tail Bounds

This module develops the shared empirical-process concentration infrastructure for the random-design
and transductive localization theorems in *"Local Risk Bounds for Statistical Aggregation"*
(`arXiv:2306.17151v1`) under standard Lean axioms:

1. **Quadratic-loss Lipschitz bound, Rademacher Hoeffding MGF, and Ledoux–Talagrand contraction**:
   `abs_sq_sub_sq_le`, `rademacherSign`, `integral_rademacher_vec_eq_sum`,
   `sum_exp_rademacherSign_le`, `integral_exp_sum_rademacher_le`,
   `convex_mono_contraction_sup_bool`, `talagrand_mgf_contraction_sup_bool`, and
   `talagrand_mgf_contraction_sup`.
2. **Coordinate-swap invariance and ghost-sample MGF symmetrization**:
   `coordSwap`, `measurePreserving_coordSwap`, `integral_eq_avg_coordSwap`,
   `two_sample_symmetrization_mgf_sup`, `iid_symmetrization_mgf_sup`, and
   `iid_symmetrization_mgf`.
3. **Rational Fenchel quadratic linearization and self-bounding Bernstein upper tail**:
   `sq_eq_ciSup_rat`, `sum_ciSup_rat_eq`, and `bernstein_nonneg_upper_tail`.

## Main declarations

- `Papers.arxiv_2306_17151.abs_sq_sub_sq_le`,
  `Papers.arxiv_2306_17151.sum_exp_rademacherSign_le`,
  `Papers.arxiv_2306_17151.integral_exp_sum_rademacher_le`,
  `Papers.arxiv_2306_17151.talagrand_mgf_contraction_sup_bool`,
  `Papers.arxiv_2306_17151.talagrand_mgf_contraction_sup`.
- `Papers.arxiv_2306_17151.coordSwap`,
  `Papers.arxiv_2306_17151.measurePreserving_coordSwap`,
  `Papers.arxiv_2306_17151.integral_eq_avg_coordSwap`,
  `Papers.arxiv_2306_17151.two_sample_symmetrization_mgf_sup`,
  `Papers.arxiv_2306_17151.iid_symmetrization_mgf_sup`,
  `Papers.arxiv_2306_17151.iid_symmetrization_mgf`.
- `Papers.arxiv_2306_17151.sq_eq_ciSup_rat`,
  `Papers.arxiv_2306_17151.sum_ciSup_rat_eq`,
  `Papers.arxiv_2306_17151.bernstein_nonneg_upper_tail`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Appendix A.5 (`\label{sec:proof-random-design-localization}`, lines 2402–2564, 2608–2806):
  ghost-sample MGF symmetrization, quadratic-loss Lipschitz contraction, Rademacher Hoeffding MGF,
  and self-bounding Bernstein concentration.
- Appendix A.6 (lines 2873–2886): pairwise coordinate-swap invariance of $(P^{\otimes n})^{\otimes
  2}$ on samples of size $2n$.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Quadratic-Loss Lipschitz, Rademacher Hoeffding, and Ledoux–Talagrand Contraction -/

section RademacherAndContraction

/-- **Quadratic-loss Lipschitz bound** over $[-b, b]$: for $|u|, |v|, |y| \le b$,
$|(u - y)^2 - (v - y)^2| \le 4 b |u - v|$. -/
theorem abs_sq_sub_sq_le {b u v y : ℝ} (hu : |u| ≤ b) (hv : |v| ≤ b) (hy : |y| ≤ b) :
    |(u - y) ^ 2 - (v - y) ^ 2| ≤ 4 * b * |u - v| := by
  have hfac : (u - y) ^ 2 - (v - y) ^ 2 = (u + v - 2 * y) * (u - v) := by ring
  have hsum : |u + v - 2 * y| ≤ 4 * b := by
    have h1 := abs_sub_le (u + v) 0 (2 * y)
    have h2 := abs_add_le u v
    simp only [sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- Rademacher sign map sending `true` to $1$ and `false` to $-1$. -/
def rademacherSign (ε : Bool) : ℝ :=
  if ε then 1 else -1

/-- Defining formula for `rademacherSign`. -/
theorem rademacherSign_def (ε : Bool) : rademacherSign ε = if ε then 1 else -1 := by rfl

@[simp, grind =]
theorem rademacherSign_true : rademacherSign true = 1 := by rfl

@[simp, grind =]
theorem rademacherSign_false : rademacherSign false = -1 := by rfl

@[simp, grind =]
theorem rademacherSign_not (ε : Bool) : rademacherSign (!ε) = -rademacherSign ε := by
  cases ε <;> simp [rademacherSign_def]

@[simp, grind =]
theorem abs_rademacherSign (ε : Bool) : |rademacherSign ε| = 1 := by
  cases ε <;> norm_num [rademacherSign_def]

@[simp, grind =]
theorem sq_rademacherSign (ε : Bool) : (rademacherSign ε) ^ 2 = 1 := by
  cases ε <;> norm_num [rademacherSign_def]

/-- Exact bridge evaluating the expectation of any function $F : (\mathrm{Fin}\,n \to \mathbb{R})
\to \mathbb{R}$ of mutually independent Rademacher random variables as a uniform hypercube average,
without measurability assumptions on $F$. -/
theorem integral_rademacher_vec_eq_sum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {σ : Fin n → Ω → ℝ} (h_indep : iIndepFun σ μ)
    (h_law : ∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure μ)
    (F : (Fin n → ℝ) → ℝ) :
    Integrable (fun ω ↦ F (fun i ↦ σ i ω)) μ ∧
      ∫ ω, F (fun i ↦ σ i ω) ∂μ =
        (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, F (fun i ↦ rademacherSign (ε i)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hvec_law : HasLaw (fun ω i ↦ σ i ω)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) μ :=
    h_indep.hasLaw_pi h_law
  let atom (ε : Fin n → Bool) : Set Ω := (fun ω i ↦ σ i ω) ⁻¹' {fun i ↦ rademacherSign (ε i)}
  let step : Ω → ℝ := fun ω ↦
    ∑ ε : Fin n → Bool, (atom ε).indicator (fun _ ↦ F (fun i ↦ rademacherSign (ε i))) ω
  have h_ae_pm : ∀ᵐ ω ∂μ, ∀ i : Fin n, σ i ω = 1 ∨ σ i ω = -1 := by
    rw [ae_all_iff]
    exact fun i ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (h_law i).map_eq
  have h_disj : ∀ ε₁ ε₂ : Fin n → Bool, ε₁ ≠ ε₂ → Disjoint (atom ε₁) (atom ε₂) := by
    intro ε₁ ε₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne; ext i
    have heq : rademacherSign (ε₁ i) = rademacherSign (ε₂ i) :=
      (congrFun h₁ i).symm.trans (congrFun h₂ i)
    cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2, rademacherSign_def] at heq ⊢ <;>
      norm_num at heq
  have h_ae_eq : step =ᵐ[μ] fun ω ↦ F (fun i ↦ σ i ω) := by
    filter_upwards [h_ae_pm] with ω hω
    let ε₀ : Fin n → Bool := fun i ↦ decide (σ i ω = 1)
    have hmem₀ : ω ∈ atom ε₀ := by
      ext i
      change σ i ω = rademacherSign (decide (σ i ω = 1))
      rcases hω i with h1 | hneg1
      · simp [h1, rademacherSign_def]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hneg1, hne, rademacherSign_def]
    simp only [step]
    rw [Finset.sum_eq_single ε₀]
    · rw [Set.indicator_of_mem hmem₀, show (fun i ↦ σ i ω) = fun i ↦ rademacherSign (ε₀ i)
        from hmem₀]
    · intro ε _ hne
      exact Set.indicator_of_notMem (fun hmem ↦ Set.disjoint_left.mp (h_disj ε ε₀ hne) hmem hmem₀) _
    · intro h_abs; exact absurd (Finset.mem_univ ε₀) h_abs
  have h_atom_null_meas : ∀ ε : Fin n → Bool, NullMeasurableSet (atom ε) μ := fun ε ↦
    hvec_law.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton _)
  have h_atom_meas_val : ∀ ε : Fin n → Bool, μ (atom ε) = (1 / 2 : ℝ≥0∞) ^ n := by
    intro ε
    rw [← Measure.map_apply_of_aemeasurable hvec_law.aemeasurable (measurableSet_singleton _),
      hvec_law.map_eq, Measure.pi_singleton]
    have h_each (i : Fin n) :
        TauCeti.Probability.rademacherMeasure {rademacherSign (ε i)} = 1 / 2 := by
      rw [TauCeti.Probability.rademacherMeasure_singleton]
      cases ε i <;> simp [rademacherSign_def]
    simp_rw [h_each, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_ind_ae (ε : Fin n → Bool) {t : Set Ω} (ht_ae : t =ᵐ[μ] atom ε) :
      (t.indicator fun _ ↦ F (fun i ↦ rademacherSign (ε i))) =ᵐ[μ]
        (atom ε).indicator fun _ ↦ F (fun i ↦ rademacherSign (ε i)) := by
    filter_upwards [ht_ae] with ω hω
    by_cases h : ω ∈ t
    · have ha : ω ∈ atom ε := by simpa [← hω] using h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem ha]
    · have ha : ω ∉ atom ε := by simpa [← hω] using h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ha]
  have h_ind_int : ∀ ε : Fin n → Bool,
      Integrable ((atom ε).indicator fun _ ↦ F (fun i ↦ rademacherSign (ε i))) μ := by
    intro ε
    obtain ⟨t, _, ht_meas, ht_null⟩ := (h_atom_null_meas ε).exists_measurable_subset_ae_eq
    exact ((integrable_indicator_iff ht_meas).mpr
      (integrableOn_const (measure_ne_top μ t) (by simp))).congr (h_ind_ae ε ht_null)
  have h_step_int : Integrable step μ :=
    integrable_finsetSum Finset.univ fun ε _ ↦ h_ind_int ε
  refine ⟨h_step_int.congr h_ae_eq, ?_⟩
  rw [← integral_congr_ae h_ae_eq, integral_finsetSum Finset.univ fun ε _ ↦ h_ind_int ε]
  have h_ind_val (ε : Fin n → Bool) :
      ∫ ω, (atom ε).indicator (fun _ ↦ F (fun i ↦ rademacherSign (ε i))) ω ∂μ =
        (1 / 2 ^ n : ℝ) * F (fun i ↦ rademacherSign (ε i)) := by
    obtain ⟨t, _, ht_meas, ht_ae⟩ := (h_atom_null_meas ε).exists_measurable_subset_ae_eq
    have hμt : μ t = (1 / 2 : ℝ≥0∞) ^ n := (measure_congr ht_ae).trans (h_atom_meas_val ε)
    rw [← integral_congr_ae (h_ind_ae ε ht_ae), integral_indicator_const _ ht_meas,
      Measure.real, hμt, smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_pow]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [hhalf, one_div, one_div, inv_pow]
  simp_rw [h_ind_val, ← Finset.mul_sum]

/-- **Rademacher Hoeffding MGF bound** (hypercube average form):
$\frac{1}{2^n}\sum_{\varepsilon \in \{\pm 1\}^n} \exp(\sum_i \varepsilon_i c_i) \le
\exp(\frac{1}{2}\sum_i c_i^2)$. -/
theorem sum_exp_rademacherSign_le {n : ℕ} (c : Fin n → ℝ) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i) ≤
      Real.exp ((1 / 2) * ∑ i : Fin n, (c i) ^ 2) := by
  have h_prod : (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (∑ i : Fin n, rademacherSign (ε i) * c i) =
      ∏ i : Fin n, Real.cosh (c i) := by
    simp_rw [Real.exp_sum]
    rw [← Fintype.prod_sum (f := fun (i : Fin n) (b : Bool) ↦ Real.exp (rademacherSign b * c i))]
    have h_bool (i : Fin n) : (∑ b : Bool, Real.exp (rademacherSign b * c i)) =
        2 * Real.cosh (c i) := by
      rw [Fintype.sum_bool, rademacherSign_true, rademacherSign_false, one_mul, neg_one_mul,
        Real.cosh_eq]
      ring
    simp_rw [h_bool, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  rw [h_prod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.cosh_pos (c i)).le) fun i _ ↦ ?_
  simpa [div_eq_inv_mul] using Real.cosh_le_exp_half_sq (c i)

/-- **Rademacher Hoeffding MGF bound**: for mutually independent Rademacher signs
$\sigma_0, \dots, \sigma_{n-1}$, $\mathbb{E}[\exp(\sum_i \sigma_i c_i)] \le
\exp(\frac{1}{2}\sum_i c_i^2)$. -/
theorem integral_exp_sum_rademacher_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {σ : Fin n → Ω → ℝ} (h_indep : iIndepFun σ μ)
    (h_law : ∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure μ) (c : Fin n → ℝ) :
    ∫ ω, Real.exp (∑ i : Fin n, σ i ω * c i) ∂μ ≤
      Real.exp ((1 / 2) * ∑ i : Fin n, (c i) ^ 2) := by
  rw [(integral_rademacher_vec_eq_sum h_indep h_law
    (fun s ↦ Real.exp (∑ i : Fin n, s i * c i))).2]
  exact sum_exp_rademacherSign_le c

private lemma convex_mono_add_le {F : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ F) (hmono : Monotone F)
    {x y X Y : ℝ} (hx : x ≤ max X Y) (hy : y ≤ max X Y) (hsum : x + y ≤ X + Y) :
    F x + F y ≤ F X + F Y := by
  wlog hXY : Y ≤ X generalizing X Y
  · rw [add_comm (F X) (F Y)]
    exact this (by rwa [max_comm]) (by rwa [max_comm]) (by linarith) (le_of_not_ge hXY)
  wlog hxy : y ≤ x generalizing x y
  · rw [add_comm (F x) (F y)]
    exact this hy hx (by linarith) (le_of_not_ge hxy)
  rw [max_eq_left hXY] at hx
  by_cases hxY : x ≤ Y
  · exact add_le_add (hmono (hxY.trans hXY)) (hmono (hxy.trans hxY))
  · push Not at hxY
    by_cases hYX_eq : X = Y
    · linarith
    have hYX_pos : 0 < X - Y := sub_pos.mpr (lt_of_le_of_ne hXY (Ne.symm hYX_eq))
    set t := (x - Y) / (X - Y)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxY.le) hYX_pos.le
    have ht1 : t ≤ 1 := (div_le_one hYX_pos).mpr (sub_le_sub_right hx Y)
    let y' := t * Y + (1 - t) * X
    have hx_eq : (1 - t) * Y + t * X = x := by
      have : (1 - t) * Y + t * X = Y + t * (X - Y) := by ring
      rw [this, div_mul_cancel₀ _ hYX_pos.ne']; ring
    have hy_le : y ≤ y' := by
      have hsum' : x + y' = X + Y := by
        rw [← hx_eq]; dsimp only [y']; ring
      linarith
    have h1 := hconv.2 (Set.mem_univ Y) (Set.mem_univ X) (sub_nonneg.mpr ht1) ht0 (by ring)
    have h2 := hconv.2 (Set.mem_univ Y) (Set.mem_univ X) ht0 (sub_nonneg.mpr ht1) (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hx_eq] at h1
    linarith [hmono hy_le]

private lemma one_coord_contraction_sup {T : Type*} [Nonempty T] {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hmono : Monotone F) (hcont : Continuous F)
    {u ψ φ : T → ℝ} (hu : BddAbove (Set.range u)) (hφ_bdd : ∃ C, ∀ t, |φ t| ≤ C)
    (h_zero : ∀ t, |ψ t| ≤ |φ t|) (h_lip : ∀ t t', |ψ t - ψ t'| ≤ |φ t - φ t'|) :
    F (⨆ t : T, (u t + ψ t)) + F (⨆ t : T, (u t - ψ t)) ≤
      F (⨆ t : T, (u t + φ t)) + F (⨆ t : T, (u t - φ t)) := by
  obtain ⟨Cu, hCu⟩ := hu
  obtain ⟨Cφ, hCφ⟩ := hφ_bdd
  have hbdd_ψpos : BddAbove (Set.range fun t ↦ u t + ψ t) :=
    ⟨Cu + Cφ, by
      rintro _ ⟨t, rfl⟩; linarith [hCu ⟨t, rfl⟩, le_abs_self (ψ t), (h_zero t).trans (hCφ t)]⟩
  have hbdd_ψneg : BddAbove (Set.range fun t ↦ u t - ψ t) :=
    ⟨Cu + Cφ, by
      rintro _ ⟨t, rfl⟩; linarith [hCu ⟨t, rfl⟩, neg_le_abs (ψ t), (h_zero t).trans (hCφ t)]⟩
  have hbdd_φpos : BddAbove (Set.range fun t ↦ u t + φ t) :=
    ⟨Cu + Cφ, by rintro _ ⟨t, rfl⟩; linarith [hCu ⟨t, rfl⟩, le_abs_self (φ t), hCφ t]⟩
  have hbdd_φneg : BddAbove (Set.range fun t ↦ u t - φ t) :=
    ⟨Cu + Cφ, by rintro _ ⟨t, rfl⟩; linarith [hCu ⟨t, rfl⟩, neg_le_abs (φ t), hCφ t]⟩
  have h_two (t₁ t₂ : T) :
      F (u t₁ + ψ t₁) + F (u t₂ - ψ t₂) ≤
        F (⨆ t : T, (u t + φ t)) + F (⨆ t : T, (u t - φ t)) := by
    let X := max (u t₁ + φ t₁) (u t₂ + φ t₂)
    let Y := max (u t₁ - φ t₁) (u t₂ - φ t₂)
    have hX_le : X ≤ ⨆ t : T, (u t + φ t) :=
      max_le (le_ciSup hbdd_φpos t₁) (le_ciSup hbdd_φpos t₂)
    have hY_le : Y ≤ ⨆ t : T, (u t - φ t) :=
      max_le (le_ciSup hbdd_φneg t₁) (le_ciSup hbdd_φneg t₂)
    have hx_le : u t₁ + ψ t₁ ≤ max X Y := by
      have hc : ψ t₁ ≤ max (φ t₁) (-φ t₁) :=
        (le_abs_self _).trans ((h_zero t₁).trans_eq (abs_eq_max_neg (a := φ t₁)))
      rcases max_choice (φ t₁) (-φ t₁) with h | h
      · rw [h] at hc
        exact (add_le_add_right hc (u t₁)).trans ((le_max_left _ _).trans (le_max_left X Y))
      · rw [h] at hc
        exact (by linarith : u t₁ + ψ t₁ ≤ u t₁ - φ t₁).trans
          ((le_max_left _ _).trans (le_max_right X Y))
    have hy_le : u t₂ - ψ t₂ ≤ max X Y := by
      have hd : -ψ t₂ ≤ max (φ t₂) (-φ t₂) :=
        (neg_le_abs _).trans ((h_zero t₂).trans_eq (abs_eq_max_neg (a := φ t₂)))
      rcases max_choice (φ t₂) (-φ t₂) with h | h
      · rw [h] at hd
        exact (by linarith : u t₂ - ψ t₂ ≤ u t₂ + φ t₂).trans
          ((le_max_right _ _).trans (le_max_left X Y))
      · rw [h] at hd
        exact (by linarith : u t₂ - ψ t₂ ≤ u t₂ - φ t₂).trans
          ((le_max_right _ _).trans (le_max_right X Y))
    have hsum_le : (u t₁ + ψ t₁) + (u t₂ - ψ t₂) ≤ X + Y := by
      have h1 : u t₁ + u t₂ + (φ t₁ - φ t₂) ≤ X + Y := by
        have := add_le_add (le_max_left (u t₁ + φ t₁) (u t₂ + φ t₂))
          (le_max_right (u t₁ - φ t₁) (u t₂ - φ t₂))
        linarith
      have h2 : u t₁ + u t₂ - (φ t₁ - φ t₂) ≤ X + Y := by
        have := add_le_add (le_max_right (u t₁ + φ t₁) (u t₂ + φ t₂))
          (le_max_left (u t₁ - φ t₁) (u t₂ - φ t₂))
        linarith
      have habs : |φ t₁ - φ t₂| = max (φ t₁ - φ t₂) (-(φ t₁ - φ t₂)) := abs_eq_max_neg
      have h3 : u t₁ + u t₂ + |φ t₁ - φ t₂| ≤ X + Y := by
        rcases max_choice (φ t₁ - φ t₂) (-(φ t₁ - φ t₂)) with h | h <;> linarith [habs]
      linarith [le_abs_self (ψ t₁ - ψ t₂), h_lip t₁ t₂]
    exact (convex_mono_add_le hconv hmono hx_le hy_le hsum_le).trans
      (add_le_add (hmono hX_le) (hmono hY_le))
  set Spos := ⨆ t : T, (u t + ψ t)
  set Sneg := ⨆ t : T, (u t - ψ t)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := Spos)) (η / 2) hη2
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := Sneg)) (η / 2) hη2
  obtain ⟨t₁, ht₁⟩ :=
    exists_lt_of_lt_ciSup (f := fun t ↦ u t + ψ t) (sub_lt_self Spos (half_pos hδ₁_pos))
  obtain ⟨t₂, ht₂⟩ :=
    exists_lt_of_lt_ciSup (f := fun t ↦ u t - ψ t) (sub_lt_self Sneg (half_pos hδ₂_pos))
  have hF₁ : F Spos - η / 2 ≤ F (u t₁ + ψ t₁) := by
    have hd : dist (Spos - δ₁ / 2) Spos < δ₁ := by
      rw [Real.dist_eq]; ring_nf; rw [abs_of_neg (by linarith)]; linarith
    have hc := Real.dist_eq (F (Spos - δ₁ / 2)) (F Spos) ▸ hδ₁ hd
    linarith [abs_lt.mp hc, hmono ht₁.le]
  have hF₂ : F Sneg - η / 2 ≤ F (u t₂ - ψ t₂) := by
    have hd : dist (Sneg - δ₂ / 2) Sneg < δ₂ := by
      rw [Real.dist_eq]; ring_nf; rw [abs_of_neg (by linarith)]; linarith
    have hc := Real.dist_eq (F (Sneg - δ₂ / 2)) (F Sneg) ▸ hδ₂ hd
    linarith [abs_lt.mp hc, hmono ht₂.le]
  linarith [h_two t₁ t₂]

/-- **Offset-penalized Ledoux–Talagrand contraction** for any continuous convex nondecreasing
$\Phi : \mathbb{R} \to \mathbb{R}$ over the Rademacher hypercube. -/
theorem convex_mono_contraction_sup_bool {T : Type*} [Nonempty T] {n : ℕ} {Φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ Φ) (hmono : Monotone Φ) (hcont : Continuous Φ)
    {a : T → ℝ} (ha : BddAbove (Set.range a)) {ψ g : Fin n → T → ℝ} {L : ℝ}
    (hg_bdd : ∀ i, ∃ C, ∀ t, |g i t| ≤ C)
    (h_zero : ∀ i t, |ψ i t| ≤ L * |g i t|)
    (h_lip : ∀ i t t', |ψ i t - ψ i t'| ≤ L * |g i t - g i t'|) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Φ (⨆ t : T, (a t + ∑ i : Fin n, rademacherSign (ε i) * ψ i t)) ≤
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Φ (⨆ t : T, (a t + L * ∑ i : Fin n, rademacherSign (ε i) * g i t)) := by
  have h_zero' : ∀ i t, |ψ i t| ≤ |L * g i t| := fun i t ↦ by
    rw [abs_mul]
    exact (h_zero i t).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
  have h_lip' : ∀ i t t', |ψ i t - ψ i t'| ≤ |L * g i t - L * g i t'| := fun i t t' ↦ by
    rw [← mul_sub, abs_mul]
    exact (h_lip i t t').trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
  let H (k : ℕ) : ℝ := ∑ ε : Fin n → Bool,
    Φ (⨆ t : T, (a t + ∑ i : Fin n, rademacherSign (ε i) * (if i.1 < k then L * g i t else ψ i t)))
  have h_step : ∀ k : ℕ, (hk : k < n) → H k ≤ H (k + 1) := by
    intro k hk
    let ik : Fin n := ⟨k, hk⟩
    let S_true : Finset (Fin n → Bool) := Finset.univ.filter (fun ε ↦ ε ik = true)
    have h_part : ∀ B : (Fin n → Bool) → ℝ,
        ∑ ε : Fin n → Bool, B ε = ∑ ε ∈ S_true, (B ε + B (Function.update ε ik false)) := by
      intro B
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε : Fin n → Bool ↦ ε ik = true)]
      rw [Finset.sum_add_distrib]; congr 1
      refine Finset.sum_bij (fun ε _ ↦ Function.update ε ik true) ?_ ?_ ?_ ?_
      · intro ε _; simp [S_true]
      · intro ε₁ h₁ ε₂ h₂ heq
        ext j
        by_cases hj : j = ik
        · rw [hj]
          have b1 : ε₁ ik = false := by simpa using (Finset.mem_filter.mp h₁).2
          have b2 : ε₂ ik = false := by simpa using (Finset.mem_filter.mp h₂).2
          rw [b1, b2]
        · simpa [Function.update_of_ne hj] using congrFun heq j
      · intro ε hε
        refine ⟨Function.update ε ik false, by simp [Finset.mem_filter], ?_⟩
        ext j; by_cases hj : j = ik
        · simp [hj, (Finset.mem_filter.mp hε).2]
        · simp [Function.update_of_ne hj]
      · intro ε hε
        have heq : Function.update (Function.update ε ik true) ik false = ε := by
          ext j; by_cases hj : j = ik
          · simp [hj, (Finset.mem_filter.mp hε).2]
          · simp [Function.update_of_ne hj]
        rw [heq]
    dsimp only [H]
    rw [h_part, h_part]
    refine Finset.sum_le_sum fun ε hε ↦ ?_
    have hεk : ε ik = true := (Finset.mem_filter.mp hε).2
    let u_ε : T → ℝ := fun t ↦ a t + ∑ i ∈ Finset.univ.erase ik,
      rademacherSign (ε i) * (if i.1 < k then L * g i t else ψ i t)
    have hu_bdd : BddAbove (Set.range u_ε) := by
      obtain ⟨Ca, hCa⟩ := ha
      choose Cg hCg using hg_bdd
      refine ⟨Ca + ∑ i : Fin n, (|L| * |Cg i| + 1), ?_⟩
      rintro _ ⟨t, rfl⟩
      have hsum : ∑ i ∈ Finset.univ.erase ik,
          rademacherSign (ε i) * (if i.1 < k then L * g i t else ψ i t) ≤
          ∑ i : Fin n, (|L| * |Cg i| + 1) := by
        calc ∑ i ∈ Finset.univ.erase ik,
              rademacherSign (ε i) * (if i.1 < k then L * g i t else ψ i t)
            ≤ ∑ i ∈ Finset.univ.erase ik, (|L| * |Cg i| + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hterm : |rademacherSign (ε i) * (if i.1 < k then L * g i t else ψ i t)| ≤
                  |L| * |Cg i| + 1 := by
                rw [abs_mul, abs_rademacherSign, one_mul]
                have hLg : |L * g i t| ≤ |L| * |Cg i| := by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    ((hCg i t).trans (le_abs_self _)) (abs_nonneg L)
                split_ifs
                · linarith
                · linarith [h_zero' i t]
              exact (le_abs_self _).trans hterm
          _ ≤ ∑ i : Fin n, (|L| * |Cg i| + 1) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      have ha_t : a t ≤ Ca := hCa ⟨t, rfl⟩
      dsimp only [u_ε]
      linarith
    have h_split (b : Bool) (m : ℕ) (hm : ∀ j : Fin n, j ≠ ik → (j.1 < m ↔ j.1 < k)) (t : T) :
        a t + ∑ i : Fin n, rademacherSign (Function.update ε ik b i) *
          (if i.1 < m then L * g i t else ψ i t) =
        u_ε t + rademacherSign b * (if k < m then L * g ik t else ψ ik t) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik), Function.update_self]
      have h_er : ∑ i ∈ Finset.univ.erase ik,
          rademacherSign (Function.update ε ik b i) * (if i.1 < m then L * g i t else ψ i t) =
          ∑ i ∈ Finset.univ.erase ik,
          rademacherSign (ε i) * (if i.1 < k then L * g i t else ψ i t) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjne : j ≠ ik := Finset.ne_of_mem_erase hj
        simp only [Function.update_of_ne hjne, hm j hjne]
      rw [h_er]; dsimp only [u_ε, ik]; ring
    have hm0 : ∀ j : Fin n, j ≠ ik → (j.1 < k ↔ j.1 < k) := fun _ _ ↦ Iff.rfl
    have hm1 : ∀ j : Fin n, j ≠ ik → (j.1 < k + 1 ↔ j.1 < k) := by
      intro j hjne
      have hjv : j.1 ≠ k := fun hv ↦ hjne (Fin.ext hv)
      omega
    have h_upd_true : Function.update ε ik true = ε := by
      ext j; by_cases hj : j = ik
      · simp [hj, hεk]
      · simp [Function.update_of_ne hj]
    have hL1 : (fun t ↦ a t + ∑ i : Fin n, rademacherSign (ε i) *
        (if i.1 < k then L * g i t else ψ i t)) = fun t ↦ u_ε t + ψ ik t := by
      ext t; simpa [h_upd_true] using h_split true k hm0 t
    have hL2 : (fun t ↦ a t + ∑ i : Fin n, rademacherSign (Function.update ε ik false i) *
        (if i.1 < k then L * g i t else ψ i t)) = fun t ↦ u_ε t - ψ ik t := by
      ext t; simpa [sub_eq_add_neg] using h_split false k hm0 t
    have hR1 : (fun t ↦ a t + ∑ i : Fin n, rademacherSign (ε i) *
        (if i.1 < k + 1 then L * g i t else ψ i t)) = fun t ↦ u_ε t + L * g ik t := by
      ext t; simpa [h_upd_true] using h_split true (k + 1) hm1 t
    have hR2 : (fun t ↦ a t + ∑ i : Fin n, rademacherSign (Function.update ε ik false i) *
        (if i.1 < k + 1 then L * g i t else ψ i t)) = fun t ↦ u_ε t - L * g ik t := by
      ext t; simpa [sub_eq_add_neg] using h_split false (k + 1) hm1 t
    rw [hL1, hL2, hR1, hR2]
    obtain ⟨Ck, hCk⟩ := hg_bdd ik
    exact one_coord_contraction_sup hconv hmono hcont hu_bdd
      ⟨|L| * Ck, fun t ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCk t) (abs_nonneg L)⟩
      (h_zero' ik) (h_lip' ik)
  have h_ind : ∀ k ≤ n, H 0 ≤ H k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (h_step k (Nat.lt_of_succ_le hk))
  have h0_eq : H 0 = ∑ ε : Fin n → Bool,
      Φ (⨆ t : T, (a t + ∑ i : Fin n, rademacherSign (ε i) * ψ i t)) := by
    dsimp only [H]; simp
  have hn_eq : H n = ∑ ε : Fin n → Bool,
      Φ (⨆ t : T, (a t + L * ∑ i : Fin n, rademacherSign (ε i) * g i t)) := by
    dsimp only [H]
    congr 1; ext ε; congr 1; congr 1; ext t
    simp only [Fin.is_lt, ↓reduceIte, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact mul_le_mul_of_nonneg_left (h0_eq ▸ hn_eq ▸ h_ind n le_rfl) (by positivity)

/-- **Ledoux–Talagrand MGF contraction** (hypercube average form):
$\frac{1}{2^n}\sum_\varepsilon \exp(\sup_t \{a(t) + \sum_i \varepsilon_i \psi_i(t)\}) \le
\frac{1}{2^n}\sum_\varepsilon \exp(\sup_t \{a(t) + L \sum_i \varepsilon_i g_i(t)\})$. -/
theorem talagrand_mgf_contraction_sup_bool {T : Type*} [Nonempty T] {n : ℕ}
    {a : T → ℝ} (ha : BddAbove (Set.range a)) {ψ g : Fin n → T → ℝ} {L : ℝ}
    (hg_bdd : ∀ i, ∃ C, ∀ t, |g i t| ≤ C)
    (h_zero : ∀ i t, |ψ i t| ≤ L * |g i t|)
    (h_lip : ∀ i t t', |ψ i t - ψ i t'| ≤ L * |g i t - g i t'|) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (⨆ t : T, (a t + ∑ i : Fin n, rademacherSign (ε i) * ψ i t)) ≤
      (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (⨆ t : T, (a t + L * ∑ i : Fin n, rademacherSign (ε i) * g i t)) :=
  convex_mono_contraction_sup_bool convexOn_exp Real.exp_monotone Real.continuous_exp
    ha hg_bdd h_zero h_lip

/-- **Ledoux–Talagrand MGF contraction** for mutually independent Rademacher signs
$\sigma_0, \dots, \sigma_{n-1}$:
$\mathbb{E}_\sigma[\exp(\sup_t \{a(t) + \sum_i \sigma_i \psi_i(t)\})] \le
\mathbb{E}_\sigma[\exp(\sup_t \{a(t) + L \sum_i \sigma_i g_i(t)\})]$. -/
theorem talagrand_mgf_contraction_sup {Ω T : Type*} [MeasurableSpace Ω] [Nonempty T] {n : ℕ}
    {μ : Measure Ω} {σ : Fin n → Ω → ℝ} (h_indep : iIndepFun σ μ)
    (h_law : ∀ i, HasLaw (σ i) TauCeti.Probability.rademacherMeasure μ)
    {a : T → ℝ} (ha : BddAbove (Set.range a)) {ψ g : Fin n → T → ℝ} {L : ℝ}
    (hg_bdd : ∀ i, ∃ C, ∀ t, |g i t| ≤ C)
    (h_zero : ∀ i t, |ψ i t| ≤ L * |g i t|)
    (h_lip : ∀ i t t', |ψ i t - ψ i t'| ≤ L * |g i t - g i t'|) :
    ∫ ω, Real.exp (⨆ t : T, (a t + ∑ i : Fin n, σ i ω * ψ i t)) ∂μ ≤
      ∫ ω, Real.exp (⨆ t : T, (a t + L * ∑ i : Fin n, σ i ω * g i t)) ∂μ := by
  rw [(integral_rademacher_vec_eq_sum h_indep h_law
      (fun s ↦ Real.exp (⨆ t : T, (a t + ∑ i : Fin n, s i * ψ i t)))).2,
    (integral_rademacher_vec_eq_sum h_indep h_law
      (fun s ↦ Real.exp (⨆ t : T, (a t + L * ∑ i : Fin n, s i * g i t)))).2]
  exact talagrand_mgf_contraction_sup_bool ha hg_bdd h_zero h_lip

end RademacherAndContraction

/-! ### 2. Coordinate-Swap Invariance and Ghost-Sample MGF Symmetrization -/

section SymmetrizationAndBernstein

/-- Coordinatewise sample swap between $S$ and $S'$ controlled by $\varepsilon : \mathrm{Fin}\,n
\to \mathrm{Bool}$: keeps $(S_i, S'_i)$ where $\varepsilon_i = \mathrm{true}$ and swaps them where
$\varepsilon_i = \mathrm{false}$. -/
def coordSwap {α : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i)

/-- Defining formula for `coordSwap`. -/
theorem coordSwap_def {α : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) :
    coordSwap ε p =
      (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i) := by rfl

@[simp, grind =]
theorem coordSwap_fst {α : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) (i : Fin n) :
    (coordSwap ε p).1 i = if ε i then p.1 i else p.2 i := by rfl

@[simp, grind =]
theorem coordSwap_snd {α : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) (i : Fin n) :
    (coordSwap ε p).2 i = if ε i then p.2 i else p.1 i := by rfl

@[simp, grind =]
theorem coordSwap_involutive {α : Type*} {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) :
    coordSwap ε (coordSwap ε p) = p := by
  ext i <;> cases h : ε i <;> simp [coordSwap_def, h]

/-- Measurability of `coordSwap ε` on product sample spaces. -/
theorem measurable_coordSwap {α : Type*} [MeasurableSpace α] {n : ℕ} (ε : Fin n → Bool) :
    Measurable (coordSwap (α := α) ε) := by
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (Measurable.of_eval fun i ↦ ?_)
  · change Measurable (fun p : (Fin n → α) × (Fin n → α) ↦ if ε i then p.1 i else p.2 i)
    cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (measurable_pi_apply i).comp measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst
  · change Measurable (fun p : (Fin n → α) × (Fin n → α) ↦ if ε i then p.2 i else p.1 i)
    cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd

/-- `coordSwap ε` preserves $(P^{\otimes n}) \otimes (P^{\otimes n})$ for every $\varepsilon$. -/
theorem measurePreserving_coordSwap {α : Type*} [MeasurableSpace α] {n : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] (ε : Fin n → Bool) :
    MeasurePreserving (coordSwap ε)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ P.prod P)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) :=
    measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  let sw : (Fin n → α × α) → (Fin n → α × α) := fun q i ↦ if ε i then q i else (q i).swap
  have hsw_meas : Measurable sw := Measurable.of_eval fun i ↦ by
    change Measurable (fun q : Fin n → α × α ↦ if ε i then q i else (q i).swap)
    cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurable_swap.comp (measurable_pi_apply i)
    · exact measurable_pi_apply i
  have hsw_mp : MeasurePreserving sw (Measure.pi fun _ : Fin n ↦ P.prod P)
      (Measure.pi fun _ : Fin n ↦ P.prod P) := by
    refine ⟨hsw_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    have h_pre : sw ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i ↦ if ε i then s i else Prod.swap ⁻¹' s i) := by
      ext q; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, sw]
      exact forall_congr' fun i ↦ by cases ε i <;> simp
    rw [Measure.map_apply hsw_meas (MeasurableSet.univ_pi hs), h_pre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ε i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Measure.map_apply measurable_swap (hs i), Measure.prod_swap]
    · simp
  have h_eq : coordSwap ε = e ∘ sw ∘ e.symm := by
    ext p i <;> cases h : ε i <;>
      simp [coordSwap_def, e, sw, h, MeasurableEquiv.arrowProdEquivProdArrow]
  rw [h_eq]
  exact he_mp.comp (hsw_mp.comp (he_mp.symm e))

/-- **Coordinate-swap averaging identity**: for any integrable $G$ on
$(P^{\otimes n}) \otimes (P^{\otimes n})$, $\int G(p)\,d(\mu_n \otimes \mu_n) =
\int \big(\frac{1}{2^n}\sum_{\varepsilon} G(\mathrm{coordSwap}\;\varepsilon\;p)\big)\,d(\mu_n
\otimes \mu_n)$. -/
theorem integral_eq_avg_coordSwap {α : Type*} [MeasurableSpace α] {n : ℕ}
    (P : Measure α) [IsProbabilityMeasure P]
    {G : (Fin n → α) × (Fin n → α) → ℝ}
    (hG : Integrable G ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))) :
    ∫ p, G p ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) =
      ∫ p, ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, G (coordSwap ε p))
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  have h_int_ε (ε : Fin n → Bool) :
      Integrable (fun p ↦ G (coordSwap ε p))
        ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) :=
    (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hG
  have h_eq_ε (ε : Fin n → Bool) :
      ∫ p, G (coordSwap ε p)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) =
      ∫ p, G p ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) :=
    (measurePreserving_coordSwap P ε).hasLaw.integral_comp hG.aestronglyMeasurable
  rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ h_int_ε ε]
  simp_rw [h_eq_ε, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

private lemma sum_bool_not {n : ℕ} (G : (Fin n → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, G (fun i ↦ !(ε i))) = ∑ ε : Fin n → Bool, G ε :=
  Fintype.sum_equiv ⟨fun ε i ↦ !(ε i), fun ε i ↦ !(ε i), fun ε ↦ by ext i; simp,
    fun ε ↦ by ext i; simp⟩ _ _ (fun _ ↦ rfl)

private noncomputable def empAvg {𝒵 : Type*} {n : ℕ} (g : 𝒵 → ℝ) (s : Fin n → 𝒵) : ℝ :=
  (∑ i : Fin n, g (s i)) / (n : ℝ)

private lemma empAvg_coordSwap_diff {𝒵 : Type*} {n : ℕ} (g : 𝒵 → ℝ) (ε : Fin n → Bool)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) :
    empAvg g (coordSwap ε p).2 - empAvg g (coordSwap ε p).1 =
      (∑ i : Fin n, rademacherSign (ε i) * g (p.2 i)) / (n : ℝ) +
        (∑ i : Fin n, rademacherSign (!(ε i)) * g (p.1 i)) / (n : ℝ) := by
  dsimp only [empAvg]
  rw [← sub_div, ← Finset.sum_sub_distrib, ← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hc : ε i <;> simp [coordSwap_def, hc, rademacherSign_def] <;> ring

private lemma empAvg_coordSwap_add {𝒵 : Type*} {n : ℕ} (g : 𝒵 → ℝ) (ε : Fin n → Bool)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) :
    empAvg g (coordSwap ε p).1 + empAvg g (coordSwap ε p).2 = empAvg g p.1 + empAvg g p.2 := by
  dsimp only [empAvg]
  rw [← add_div, ← Finset.sum_add_distrib, ← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hc : ε i <;> simp [coordSwap_def, hc]; ring

private lemma empAvg_abs_le {𝒵 : Type*} {n : ℕ} (hn : 0 < n) {g : 𝒵 → ℝ} {B : ℝ}
    (hg : ∀ z, |g z| ≤ B) (s : Fin n → 𝒵) : |empAvg g s| ≤ B := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [empAvg]; rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc |∑ i : Fin n, g (s i)| ≤ ∑ i : Fin n, |g (s i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ hg (s i)
    _ = B * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Two-sample coordinate-swap MGF symmetrization** over a countable family $T$ with
coordinatewise penalty $\phi$:
$\mathbb{E}_{S, S'}[\exp(\sup_{t \in T} \{(P_n(S') - P_n(S)) h_t - P_n(S)\phi_t - P_n(S')\phi_t
- c_0(t)\})] \le \mathbb{E}_{S, \sigma}[\exp(\sup_{t \in T} \{2 P_n^\sigma(S) h_t - 2 P_n(S)\phi_t
- c_0(t)\})]$. -/
theorem two_sample_symmetrization_mgf_sup {𝒵 T : Type*} [MeasurableSpace 𝒵] [Countable T]
    [Nonempty T] {n : ℕ} (hn : 0 < n) (P : Measure 𝒵) [IsProbabilityMeasure P]
    {h φ : T → 𝒵 → ℝ} {c₀ : T → ℝ}
    (hh_meas : ∀ t, Measurable (h t)) (hφ_meas : ∀ t, Measurable (φ t))
    (hh_bdd : ∃ B, ∀ t z, |h t z| ≤ B) (hφ_bdd : ∃ B, ∀ t z, |φ t z| ≤ B)
    (hc₀_bdd : ∃ C, ∀ t, -C ≤ c₀ t) :
    ∫ p : (Fin n → 𝒵) × (Fin n → 𝒵),
        Real.exp (⨆ t : T, (((∑ i : Fin n, h t (p.2 i)) / (n : ℝ) -
            (∑ i : Fin n, h t (p.1 i)) / (n : ℝ)) -
          (∑ i : Fin n, φ t (p.1 i)) / (n : ℝ) -
          (∑ i : Fin n, φ t (p.2 i)) / (n : ℝ) - c₀ t))
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) ≤
      ∫ s : Fin n → 𝒵, ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (⨆ t : T, ((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (s i)) / (n : ℝ) -
          (2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ) - c₀ t))) ∂(Measure.pi fun _ : Fin n ↦ P) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨Bh, hBh⟩ := hh_bdd; obtain ⟨Bφ, hBφ⟩ := hφ_bdd; obtain ⟨Cc, hCc⟩ := hc₀_bdd
  let M_top : ℝ := 2 * Bh + 2 * Bφ + |Cc|
  let W₂ (p : (Fin n → 𝒵) × (Fin n → 𝒵)) : ℝ := ⨆ t : T,
    ((empAvg (h t) p.2 - empAvg (h t) p.1) - empAvg (φ t) p.1 - empAvg (φ t) p.2 - c₀ t)
  let R_ε (ε : Fin n → Bool) (s : Fin n → 𝒵) : ℝ := ⨆ t : T,
    ((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (s i)) / (n : ℝ) -
      (2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ) - c₀ t)
  have h_avg_meas {g : 𝒵 → ℝ} (hg : Measurable g) : Measurable (empAvg (n := n) g) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)).div
      measurable_const
  have hW₂_meas : Measurable W₂ := Measurable.iSup fun t ↦
    (((((h_avg_meas (hh_meas t)).comp measurable_snd).sub
      ((h_avg_meas (hh_meas t)).comp measurable_fst)).sub
      ((h_avg_meas (hφ_meas t)).comp measurable_fst)).sub
      ((h_avg_meas (hφ_meas t)).comp measurable_snd)).sub measurable_const
  have hR_meas (ε : Fin n → Bool) : Measurable (R_ε ε) := Measurable.iSup fun t ↦
    (((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((hh_meas t).comp (measurable_pi_apply i)))).div measurable_const).sub
      ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ_meas t).comp (measurable_pi_apply i))).div measurable_const)).sub measurable_const
  have hW₂_bdd (p : (Fin n → 𝒵) × (Fin n → 𝒵)) (t : T) :
      ((empAvg (h t) p.2 - empAvg (h t) p.1) - empAvg (φ t) p.1 - empAvg (φ t) p.2 - c₀ t) ≤
        M_top := by
    have hc : -c₀ t ≤ |Cc| := (neg_le.mpr (hCc t)).trans (le_abs_self Cc)
    dsimp only [M_top]
    linarith [le_abs_self (empAvg (h t) p.2), empAvg_abs_le hn (hBh t) p.2,
      neg_le_abs (empAvg (h t) p.1), empAvg_abs_le hn (hBh t) p.1,
      neg_le_abs (empAvg (φ t) p.1), empAvg_abs_le hn (hBφ t) p.1,
      neg_le_abs (empAvg (φ t) p.2), empAvg_abs_le hn (hBφ t) p.2]
  have hR_bdd (ε : Fin n → Bool) (s : Fin n → 𝒵) (t : T) :
      ((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (s i)) / (n : ℝ) -
        (2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ) - c₀ t) ≤ M_top := by
    have h_rh : |(2 * ∑ i : Fin n, rademacherSign (ε i) * h t (s i)) / (n : ℝ)| ≤ 2 * Bh := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hn_pos,
        div_le_iff₀ hn_pos]
      have hs : |∑ i : Fin n, rademacherSign (ε i) * h t (s i)| ≤ (n : ℝ) * Bh := by
        calc |∑ i : Fin n, rademacherSign (ε i) * h t (s i)|
            ≤ ∑ i : Fin n, |rademacherSign (ε i) * h t (s i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, Bh := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_rademacherSign, one_mul]; exact hBh t (s i)
          _ = (n : ℝ) * Bh := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have h_rφ : |(2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ)| ≤ 2 * Bφ := by
      rw [show (2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ) = 2 * empAvg (φ t) s by
          dsimp only [empAvg]; ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [empAvg_abs_le hn (hBφ t) s]
    have hc : -c₀ t ≤ |Cc| := (neg_le.mpr (hCc t)).trans (le_abs_self Cc)
    dsimp only [M_top]
    linarith [le_abs_self ((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (s i)) / (n : ℝ)),
      neg_le_abs ((2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ))]
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hexpW₂_int : Integrable (fun p ↦ Real.exp (W₂ p)) (μn.prod μn) :=
    Integrable.of_bound hW₂_meas.exp.aestronglyMeasurable (Real.exp M_top) (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (ciSup_le (hW₂_bdd p)))
  have hexpR_int (ε : Fin n → Bool) : Integrable (fun s ↦ Real.exp (R_ε ε s)) μn :=
    Integrable.of_bound (hR_meas ε).exp.aestronglyMeasurable (Real.exp M_top) (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (ciSup_le (hR_bdd ε s)))
  have h_pt_split (ε : Fin n → Bool) (p : (Fin n → 𝒵) × (Fin n → 𝒵)) :
      Real.exp (W₂ (coordSwap ε p)) ≤
        (1 / 2 : ℝ) * Real.exp (R_ε ε p.2) +
          (1 / 2 : ℝ) * Real.exp (R_ε (fun i ↦ !(ε i)) p.1) := by
    have h_sup_le : W₂ (coordSwap ε p) ≤
        (1 / 2 : ℝ) * R_ε ε p.2 + (1 / 2 : ℝ) * R_ε (fun i ↦ !(ε i)) p.1 := by
      refine ciSup_le fun t ↦ ?_
      have h1 := empAvg_coordSwap_diff (h t) ε p
      have h2 := empAvg_coordSwap_add (φ t) ε p
      have h_alg :
          ((empAvg (h t) (coordSwap ε p).2 - empAvg (h t) (coordSwap ε p).1) -
            empAvg (φ t) (coordSwap ε p).1 - empAvg (φ t) (coordSwap ε p).2 - c₀ t) =
          (1 / 2 : ℝ) * (((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (p.2 i)) / (n : ℝ) -
              (2 * ∑ i : Fin n, φ t (p.2 i)) / (n : ℝ) - c₀ t)) +
            (1 / 2 : ℝ) * (((2 * ∑ i : Fin n, rademacherSign (!(ε i)) * h t (p.1 i)) / (n : ℝ) -
              (2 * ∑ i : Fin n, φ t (p.1 i)) / (n : ℝ) - c₀ t)) := by
        have h_rhs :
            (1 / 2 : ℝ) * (((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (p.2 i)) / (n : ℝ) -
                (2 * ∑ i : Fin n, φ t (p.2 i)) / (n : ℝ) - c₀ t)) +
              (1 / 2 : ℝ) * (((2 * ∑ i : Fin n, rademacherSign (!(ε i)) * h t (p.1 i)) / (n : ℝ) -
                (2 * ∑ i : Fin n, φ t (p.1 i)) / (n : ℝ) - c₀ t)) =
            ((∑ i : Fin n, rademacherSign (ε i) * h t (p.2 i)) / (n : ℝ) +
              (∑ i : Fin n, rademacherSign (!(ε i)) * h t (p.1 i)) / (n : ℝ)) -
              (empAvg (φ t) p.1 + empAvg (φ t) p.2) - c₀ t := by dsimp only [empAvg]; ring
        linarith
      rw [h_alg]
      linarith [le_ciSup ⟨M_top, by rintro _ ⟨t', rfl⟩; exact hR_bdd ε p.2 t'⟩ t,
        le_ciSup ⟨M_top, by rintro _ ⟨t', rfl⟩; exact hR_bdd (fun i ↦ !(ε i)) p.1 t'⟩ t]
    have hconv := convexOn_exp.2 (Set.mem_univ (R_ε ε p.2))
      (Set.mem_univ (R_ε (fun i ↦ !(ε i)) p.1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    exact (Real.exp_le_exp.mpr h_sup_le).trans hconv
  have h_int_split (ε : Fin n → Bool) :
      ∫ p, Real.exp (W₂ (coordSwap ε p)) ∂(μn.prod μn) ≤
        (1 / 2 : ℝ) * (∫ s, Real.exp (R_ε ε s) ∂μn) +
          (1 / 2 : ℝ) * (∫ s, Real.exp (R_ε (fun i ↦ !(ε i)) s) ∂μn) := by
    have hR1 : Integrable (fun p : (Fin n → 𝒵) × (Fin n → 𝒵) ↦
        (1 / 2 : ℝ) * Real.exp (R_ε ε p.2)) (μn.prod μn) :=
      ((hexpR_int ε).comp_snd μn).const_mul (1 / 2)
    have hR2 : Integrable (fun p : (Fin n → 𝒵) × (Fin n → 𝒵) ↦
        (1 / 2 : ℝ) * Real.exp (R_ε (fun i ↦ !(ε i)) p.1)) (μn.prod μn) :=
      ((hexpR_int (fun i ↦ !(ε i))).comp_fst μn).const_mul (1 / 2)
    refine (integral_mono ((measurePreserving_coordSwap P ε).hasLaw.integrable_comp hexpW₂_int)
      (hR1.add hR2) (h_pt_split ε)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hR1 hR2, integral_const_mul, integral_const_mul,
      integral_prod _ ((hexpR_int ε).comp_snd μn),
      integral_prod _ ((hexpR_int (fun i ↦ !(ε i))).comp_fst μn)]
    simp
  have hexpW₂_swap (ε : Fin n → Bool) :
      Integrable (fun p ↦ Real.exp (W₂ (coordSwap ε p)))
        ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) :=
    (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hexpW₂_int
  change ∫ p, Real.exp (W₂ p) ∂(μn.prod μn) ≤
    ∫ s, ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, Real.exp (R_ε ε s)) ∂μn
  rw [integral_eq_avg_coordSwap P hexpW₂_int, integral_const_mul,
    integral_finsetSum Finset.univ fun ε _ ↦ hexpW₂_swap ε]
  calc (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, ∫ p, Real.exp (W₂ (coordSwap ε p)) ∂(μn.prod μn)
      ≤ (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
          ((1 / 2 : ℝ) * (∫ s, Real.exp (R_ε ε s) ∂μn) +
            (1 / 2 : ℝ) * (∫ s, Real.exp (R_ε (fun i ↦ !(ε i)) s) ∂μn)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ h_int_split ε) (by positivity)
    _ = (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, ∫ s, Real.exp (R_ε ε s) ∂μn := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_bool_not (fun ε ↦ ∫ s, Real.exp (R_ε ε s) ∂μn)]; ring
    _ = ∫ s, ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, Real.exp (R_ε ε s)) ∂μn := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ hexpR_int ε]

/-- **Ghost-sample i.i.d. MGF symmetrization** over a countable family $T$ with coordinatewise
penalty $\phi$:
$\mathbb{E}_S[\exp(\sup_{t \in T} \{(P - P_n(S)) h_t - P_n(S)\phi_t - P\phi_t - c_0(t)\})] \le
\mathbb{E}_{S, \sigma}[\exp(\sup_{t \in T} \{2 P_n^\sigma(S) h_t - 2 P_n(S)\phi_t - c_0(t)\})]$. -/
theorem iid_symmetrization_mgf_sup {Ω 𝒵 T : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [Countable T] [Nonempty T] {n : ℕ} (hn : 0 < n) {μ : Measure Ω} {P : Measure 𝒵}
    [IsProbabilityMeasure P] {Z : Fin n → Ω → 𝒵} (h_indep : iIndepFun Z μ)
    (hZ_law : ∀ i, HasLaw (Z i) P μ) {h φ : T → 𝒵 → ℝ} {c₀ : T → ℝ}
    (hh_meas : ∀ t, Measurable (h t)) (hφ_meas : ∀ t, Measurable (φ t))
    (hh_bdd : ∃ B, ∀ t z, |h t z| ≤ B) (hφ_bdd : ∃ B, ∀ t z, |φ t z| ≤ B)
    (hc₀_bdd : ∃ C, ∀ t, -C ≤ c₀ t) :
    ∫ ω, Real.exp (⨆ t : T, (((∫ z, h t z ∂P) - (∑ i : Fin n, h t (Z i ω)) / (n : ℝ)) -
        (∑ i : Fin n, φ t (Z i ω)) / (n : ℝ) - (∫ z, φ t z ∂P) - c₀ t)) ∂μ ≤
      ∫ s : Fin n → 𝒵, ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (⨆ t : T, ((2 * ∑ i : Fin n, rademacherSign (ε i) * h t (s i)) / (n : ℝ) -
          (2 * ∑ i : Fin n, φ t (s i)) / (n : ℝ) - c₀ t))) ∂(Measure.pi fun _ : Fin n ↦ P) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hvec_law : HasLaw (fun ω i ↦ Z i ω) μn μ := h_indep.hasLaw_pi hZ_law
  obtain ⟨Bh, hBh⟩ := hh_bdd; obtain ⟨Bφ, hBφ⟩ := hφ_bdd; obtain ⟨Cc, hCc⟩ := hc₀_bdd
  have hh_int (t : T) : Integrable (h t) P := Integrable.of_bound (hh_meas t).aestronglyMeasurable
    Bh (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hBh t z)
  have hφ_int (t : T) : Integrable (φ t) P := Integrable.of_bound (hφ_meas t).aestronglyMeasurable
    Bφ (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hBφ t z)
  let M_top : ℝ := 2 * Bh + 2 * Bφ + |Cc|
  let U₁ (s : Fin n → 𝒵) : ℝ := ⨆ t : T,
    (((∫ z, h t z ∂P) - empAvg (h t) s) - empAvg (φ t) s - (∫ z, φ t z ∂P) - c₀ t)
  let W₂ (p : (Fin n → 𝒵) × (Fin n → 𝒵)) : ℝ := ⨆ t : T,
    ((empAvg (h t) p.2 - empAvg (h t) p.1) - empAvg (φ t) p.1 - empAvg (φ t) p.2 - c₀ t)
  have h_avg_meas {g : 𝒵 → ℝ} (hg : Measurable g) : Measurable (empAvg (n := n) g) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)).div
      measurable_const
  have h_avg_int {g : 𝒵 → ℝ} (hg_int : Integrable g P) : Integrable (empAvg g) μn :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integrable_comp hg_int).div_const _
  have h_avg_expect {g : 𝒵 → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g P) :
      ∫ s', empAvg g s' ∂μn = ∫ z, g z ∂P := by
    have hi_int (i : Fin n) : Integrable (fun s' : Fin n → 𝒵 ↦ g (s' i)) μn :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integrable_comp hg_int
    rw [show empAvg g = fun s' ↦ (∑ i : Fin n, g (s' i)) / (n : ℝ) from rfl, integral_div,
      integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    have hi_eq (i : Fin n) : ∫ s' : Fin n → 𝒵, g (s' i) ∂μn = ∫ z, g z ∂P :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integral_comp
        hg_meas.aestronglyMeasurable
    simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn_pos.ne']
  have h_int_bdd {g : 𝒵 → ℝ} {B : ℝ} (hg_int : Integrable g P) (hg : ∀ z, |g z| ≤ B) :
      |∫ z, g z ∂P| ≤ B :=
    (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g :
      |∫ z, g z ∂P| ≤ ∫ z, |g z| ∂P).trans
      ((integral_mono hg_int.norm (integrable_const B) hg).trans_eq (by simp))
  have hU₁_meas : Measurable U₁ := Measurable.iSup fun t ↦
    ((((measurable_const.sub (h_avg_meas (hh_meas t))).sub (h_avg_meas (hφ_meas t))).sub
      measurable_const).sub measurable_const)
  have hW₂_meas : Measurable W₂ := Measurable.iSup fun t ↦
    (((((h_avg_meas (hh_meas t)).comp measurable_snd).sub
      ((h_avg_meas (hh_meas t)).comp measurable_fst)).sub
      ((h_avg_meas (hφ_meas t)).comp measurable_fst)).sub
      ((h_avg_meas (hφ_meas t)).comp measurable_snd)).sub measurable_const
  have hW₂_bdd (p : (Fin n → 𝒵) × (Fin n → 𝒵)) (t : T) :
      ((empAvg (h t) p.2 - empAvg (h t) p.1) - empAvg (φ t) p.1 - empAvg (φ t) p.2 - c₀ t) ≤
        M_top := by
    have hc : -c₀ t ≤ |Cc| := (neg_le.mpr (hCc t)).trans (le_abs_self Cc)
    dsimp only [M_top]
    linarith [le_abs_self (empAvg (h t) p.2), empAvg_abs_le hn (hBh t) p.2,
      neg_le_abs (empAvg (h t) p.1), empAvg_abs_le hn (hBh t) p.1,
      neg_le_abs (empAvg (φ t) p.1), empAvg_abs_le hn (hBφ t) p.1,
      neg_le_abs (empAvg (φ t) p.2), empAvg_abs_le hn (hBφ t) p.2]
  have hU₁_bdd (s : Fin n → 𝒵) (t : T) :
      (((∫ z, h t z ∂P) - empAvg (h t) s) - empAvg (φ t) s - (∫ z, φ t z ∂P) - c₀ t) ≤ M_top := by
    have hc : -c₀ t ≤ |Cc| := (neg_le.mpr (hCc t)).trans (le_abs_self Cc)
    dsimp only [M_top]
    linarith [le_abs_self (∫ z, h t z ∂P), h_int_bdd (hh_int t) (hBh t),
      neg_le_abs (empAvg (h t) s), empAvg_abs_le hn (hBh t) s, neg_le_abs (empAvg (φ t) s),
      empAvg_abs_le hn (hBφ t) s, neg_le_abs (∫ z, φ t z ∂P), h_int_bdd (hφ_int t) (hBφ t)]
  have hexpU₁_int : Integrable (fun s ↦ Real.exp (U₁ s)) μn :=
    Integrable.of_bound hU₁_meas.exp.aestronglyMeasurable (Real.exp M_top) (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (ciSup_le (hU₁_bdd s)))
  have hexpW₂_int : Integrable (fun p ↦ Real.exp (W₂ p)) (μn.prod μn) :=
    Integrable.of_bound hW₂_meas.exp.aestronglyMeasurable (Real.exp M_top) (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (ciSup_le (hW₂_bdd p)))
  have h_jensen (s : Fin n → 𝒵) :
      Real.exp (U₁ s) ≤ ∫ s' : Fin n → 𝒵, Real.exp (W₂ (s, s')) ∂μn := by
    have hW₂_s_int : Integrable (fun s' ↦ Real.exp (W₂ (s, s'))) μn :=
      Integrable.of_bound
        (hW₂_meas.comp (measurable_const.prodMk measurable_id)).exp.aestronglyMeasurable
        (Real.exp M_top) (.of_forall fun s' ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (ciSup_le (hW₂_bdd (s, s'))))
    have hpos : 0 < ∫ s', Real.exp (W₂ (s, s')) ∂μn := integral_exp_pos hW₂_s_int
    rw [← Real.exp_log hpos]
    refine Real.exp_le_exp.mpr (ciSup_le fun t ↦ ?_)
    let c_s : ℝ := -empAvg (h t) s - empAvg (φ t) s - c₀ t
    let inner (s' : Fin n → 𝒵) : ℝ := (empAvg (h t) s' - empAvg (φ t) s') + c_s
    have h_inner_eq (s' : Fin n → 𝒵) :
        inner s' = (empAvg (h t) s' - empAvg (h t) s) - empAvg (φ t) s -
          empAvg (φ t) s' - c₀ t := by
      dsimp only [inner, c_s]; ring
    have h_inner_int : Integrable inner μn :=
      ((h_avg_int (hh_int t)).sub (h_avg_int (hφ_int t))).add (integrable_const c_s)
    have h_inner_exp_int : Integrable (Real.exp ∘ inner) μn :=
      Integrable.of_bound h_inner_int.1.aemeasurable.exp.aestronglyMeasurable (Real.exp M_top)
        (.of_forall fun s' ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, h_inner_eq s']
          exact Real.exp_le_exp.mpr (hW₂_bdd (s, s') t))
    have h_int_inner : ∫ s', inner s' ∂μn =
        (((∫ z, h t z ∂P) - empAvg (h t) s) - empAvg (φ t) s - (∫ z, φ t z ∂P) - c₀ t) := by
      have h1 := integral_add ((h_avg_int (hh_int t)).sub (h_avg_int (hφ_int t)))
        (integrable_const c_s)
      have h2 := integral_sub (h_avg_int (hh_int t)) (h_avg_int (hφ_int t))
      simp only [Pi.sub_apply] at h1
      change ∫ s', (empAvg (h t) s' - empAvg (φ t) s') + c_s ∂μn = _
      rw [h1, h2, h_avg_expect (hh_meas t) (hh_int t), h_avg_expect (hφ_meas t) (hφ_int t)]
      simp only [integral_const, probReal_univ, one_smul, c_s]; ring
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (by simp) h_inner_int h_inner_exp_int
    rw [h_int_inner] at hj
    have h_le_W₂ : ∫ s', Real.exp (inner s') ∂μn ≤ ∫ s', Real.exp (W₂ (s, s')) ∂μn :=
      integral_mono h_inner_exp_int hW₂_s_int fun s' ↦ Real.exp_le_exp.mpr (by
        rw [h_inner_eq s']
        exact le_ciSup ⟨M_top, by rintro _ ⟨t', rfl⟩; exact hW₂_bdd (s, s') t'⟩ t)
    exact (Real.le_log_iff_exp_le hpos).mpr (hj.trans h_le_W₂)
  have h_law_eq : ∫ ω, Real.exp (U₁ (fun i ↦ Z i ω)) ∂μ = ∫ s, Real.exp (U₁ s) ∂μn :=
    hvec_law.integral_comp hU₁_meas.exp.aestronglyMeasurable
  change ∫ ω, Real.exp (U₁ (fun i ↦ Z i ω)) ∂μ ≤ _
  rw [h_law_eq]
  exact ((integral_mono hexpU₁_int hexpW₂_int.integral_prod_left h_jensen).trans_eq
    (integral_prod _ hexpW₂_int).symm).trans
    (two_sample_symmetrization_mgf_sup hn P hh_meas hφ_meas ⟨Bh, hBh⟩ ⟨Bφ, hBφ⟩ ⟨Cc, hCc⟩)

/-- Single-function specialization of `iid_symmetrization_mgf_sup`:
$\mathbb{E}_S[\exp((P - P_n(S)) h - P_n(S)\phi - P\phi)] \le
\mathbb{E}_{S, \sigma}[\exp(2 P_n^\sigma(S) h - 2 P_n(S)\phi)]$. -/
theorem iid_symmetrization_mgf {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} {P : Measure 𝒵} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝒵} (h_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {h φ : 𝒵 → ℝ} (hh_meas : Measurable h) (hφ_meas : Measurable φ)
    (hh_bdd : ∃ B, ∀ z, |h z| ≤ B) (hφ_bdd : ∃ B, ∀ z, |φ z| ≤ B) :
    ∫ ω, Real.exp (((∫ z, h z ∂P) - (∑ i : Fin n, h (Z i ω)) / (n : ℝ)) -
        (∑ i : Fin n, φ (Z i ω)) / (n : ℝ) - (∫ z, φ z ∂P)) ∂μ ≤
      ∫ s : Fin n → 𝒵, ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp ((2 * ∑ i : Fin n, rademacherSign (ε i) * h (s i)) / (n : ℝ) -
          (2 * ∑ i : Fin n, φ (s i)) / (n : ℝ))) ∂(Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨Bh, hBh⟩ := hh_bdd
  obtain ⟨Bφ, hBφ⟩ := hφ_bdd
  simpa using iid_symmetrization_mgf_sup (T := Unit) hn h_indep hZ_law
    (h := fun _ ↦ h) (φ := fun _ ↦ φ) (c₀ := fun _ ↦ 0)
    (fun _ ↦ hh_meas) (fun _ ↦ hφ_meas) ⟨Bh, fun _ ↦ hBh⟩ ⟨Bφ, fun _ ↦ hBφ⟩
    ⟨0, fun _ ↦ by norm_num⟩

/-- Rational Fenchel conjugate representation $(u - y)^2 = \sup_{q \in \mathbb{Q}} (2 q (u - y) -
q^2)$. -/
theorem sq_eq_ciSup_rat (u y : ℝ) :
    (u - y) ^ 2 = ⨆ q : ℚ, (2 * (q : ℝ) * (u - y) - (q : ℝ) ^ 2) := by
  have hbdd : BddAbove (Set.range fun q : ℚ ↦ 2 * (q : ℝ) * (u - y) - (q : ℝ) ^ 2) :=
    ⟨(u - y) ^ 2, by rintro _ ⟨q, rfl⟩; nlinarith [sq_nonneg ((u - y) - (q : ℝ))]⟩
  refine le_antisymm ?_ (ciSup_le fun q ↦ by nlinarith [sq_nonneg ((u - y) - (q : ℝ))])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u - y) - Real.sqrt ε < u - y by linarith)
  have hsq : ((u - y) - (q : ℝ)) ^ 2 ≤ ε := by
    calc ((u - y) - (q : ℝ)) ^ 2 = |(u - y) - (q : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      _ = ε := Real.sq_sqrt hε.le
  linarith [le_ciSup hbdd q, show (u - y) ^ 2 = (2 * (q : ℝ) * (u - y) - (q : ℝ) ^ 2) +
    ((u - y) - (q : ℝ)) ^ 2 by ring]

/-- Commutation of finite sums with countable `ℚ`-indexed suprema. -/
theorem sum_ciSup_rat_eq {n : ℕ} (F : Fin n → ℚ → ℝ)
    (hbdd : ∀ i, ∃ C, ∀ q : ℚ, F i q ≤ C) :
    (∑ i : Fin n, ⨆ q : ℚ, F i q) = ⨆ q : Fin n → ℚ, ∑ i : Fin n, F i (q i) := by
  choose C hC using hbdd
  have hbdd_i (i : Fin n) : BddAbove (Set.range (F i)) := ⟨C i, by rintro _ ⟨q, rfl⟩; exact hC i q⟩
  have hbdd_vec : BddAbove (Set.range fun q : Fin n → ℚ ↦ ∑ i : Fin n, F i (q i)) :=
    ⟨∑ i : Fin n, C i, by rintro _ ⟨q, rfl⟩; exact Finset.sum_le_sum fun i _ ↦ hC i (q i)⟩
  refine le_antisymm ?_
    (ciSup_le fun q ↦ Finset.sum_le_sum fun i _ ↦ le_ciSup (hbdd_i i) (q i))
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  refine le_of_forall_pos_le_add fun ε hη ↦ ?_
  have hex (i : Fin n) : ∃ qi : ℚ, (⨆ q : ℚ, F i q) - ε / (n : ℝ) < F i qi :=
    exists_lt_of_lt_ciSup (sub_lt_self _ (div_pos hη hn_pos))
  choose qVec hqVec using hex
  have hsum_lt : (∑ i : Fin n, ⨆ q : ℚ, F i q) - ε ≤ ∑ i : Fin n, F i (qVec i) := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hqVec i).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at hs
    exact hs
  linarith [le_ciSup hbdd_vec qVec]

/-- **Self-bounding one-sided Bernstein upper tail**: for i.i.d. $Z_0, \dots, Z_{n-1} \sim P$ and a
measurable $g : \mathcal{Z} \to \mathbb{R}$ satisfying $0 \le g(z) \le B$ almost surely under $P$
with $B > 0$, for every $\eta \in (0, 1]$,
$\mu.\mathrm{real}\!\left\{\omega \mid \sqrt{\frac{2 B (\int g\,dP) \log(1/\eta)}{n}} +
\frac{2 B \log(1/\eta)}{3 n} \le \frac{1}{n}\sum_{i=0}^{n-1} g(Z_i(\omega)) - \int g\,dP\right\}
\le \eta$. -/
theorem bernstein_nonneg_upper_tail {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} {P : Measure 𝒵} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → 𝒵} (h_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {g : 𝒵 → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : 0 < B)
    (hg_nonneg : ∀ᵐ z ∂P, 0 ≤ g z) (hg_le : ∀ᵐ z ∂P, g z ≤ B)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    μ.real {ω |
      Real.sqrt ((2 * B * (∫ z, g z ∂P) * Real.log (1 / η)) / (n : ℝ)) +
        (2 * B * Real.log (1 / η)) / (3 * (n : ℝ)) ≤
      (∑ i : Fin n, g (Z i ω)) / (n : ℝ) - ∫ z, g z ∂P} ≤ η := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases eq_or_lt_of_le hη1 with rfl | hη_lt
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη_lt)
  set L := Real.log (1 / η)
  set m := ∫ z, g z ∂P
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable B (by
      filter_upwards [hg_nonneg, hg_le] with z hz0 hzB
      rw [Real.norm_of_nonneg hz0]; exact hzB)
  have hm_nonneg : 0 ≤ m := integral_nonneg_of_ae hg_nonneg
  have hm_le : m ≤ B :=
    (integral_mono_ae hg_int (integrable_const B) hg_le).trans_eq (by simp)
  let g₀ (z : 𝒵) : ℝ := g z - m
  have hg₀_meas : Measurable g₀ := hg_meas.sub measurable_const
  let X (i : Fin n) (ω : Ω) : ℝ := g₀ (Z i ω)
  have hX_indep : iIndepFun X μ := h_indep.comp (fun _ ↦ g₀) (fun _ ↦ hg₀_meas)
  have h_ae_P : ∀ᵐ z ∂P, 0 ≤ g z ∧ g z ≤ B := hg_nonneg.and hg_le
  have hS_meas : MeasurableSet {z : 𝒵 | 0 ≤ g z ∧ g z ≤ B} :=
    (measurableSet_Ici.preimage hg_meas).inter (measurableSet_Iic.preimage hg_meas)
  have h_ae_μ (i : Fin n) : ∀ᵐ ω ∂μ, 0 ≤ g (Z i ω) ∧ g (Z i ω) ≤ B := by
    rw [ae_iff]
    change μ {ω | Z i ω ∉ {z | 0 ≤ g z ∧ g z ≤ B}} = 0
    rw [(hZ_law i).measure_eq hS_meas.compl]
    exact ae_iff.mp h_ae_P
  have hg₀_memLp : MemLp g₀ 2 P :=
    MemLp.of_bound hg₀_meas.aestronglyMeasurable B (by
      filter_upwards [h_ae_P] with z ⟨h0, hle⟩
      dsimp only [g₀]; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hX_memLp (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : MemLp (X i) 2 μ :=
    (hZ_law i).memLp_comp hg₀_memLp
  have hX_le (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : ∀ᵐ ω ∂μ, X i ω ≤ B := by
    filter_upwards [h_ae_μ i] with ω ⟨_, hle⟩; dsimp only [X, g₀]; linarith
  have hX_mean (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : ∫ ω, X i ω ∂μ = 0 := by
    have h1 : ∫ ω, X i ω ∂μ = ∫ z, g₀ z ∂P :=
      (hZ_law i).integral_comp hg₀_meas.aestronglyMeasurable
    rw [h1, show g₀ = fun z ↦ g z - m from rfl, integral_sub hg_int (integrable_const m)]
    simp [m]
  have hg2_int : Integrable (fun z ↦ g z ^ 2) P :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (B * B) (by
      filter_upwards [h_ae_P] with z ⟨h0, hle⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact mul_le_mul hle hle h0 hB.le)
  have hg2_le : ∫ z, g z ^ 2 ∂P ≤ B * m := by
    rw [← integral_const_mul]
    refine integral_mono_ae hg2_int (hg_int.const_mul B) ?_
    filter_upwards [h_ae_P] with z ⟨h0, hle⟩; nlinarith
  have hX_var_i (i : Fin n) : ∫ ω, X i ω ^ 2 ∂μ ≤ B * m := by
    have h1 : ∫ ω, X i ω ^ 2 ∂μ = ∫ z, g₀ z ^ 2 ∂P :=
      (hZ_law i).integral_comp (hg₀_meas.pow_const 2).aestronglyMeasurable
    have h_lin_int : Integrable (fun z ↦ m ^ 2 - 2 * m * g z) P :=
      (integrable_const (m ^ 2)).sub (hg_int.const_mul (2 * m))
    have h_exp : (fun z ↦ g₀ z ^ 2) = fun z ↦ g z ^ 2 + (m ^ 2 - 2 * m * g z) := by
      ext z; dsimp only [g₀]; ring
    have h2 : ∫ z, g₀ z ^ 2 ∂P = (∫ z, g z ^ 2 ∂P) - m ^ 2 := by
      rw [h_exp, integral_add hg2_int h_lin_int,
        integral_sub (integrable_const (m ^ 2)) (hg_int.const_mul (2 * m)),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      change (∫ z, g z ^ 2 ∂P) + (m ^ 2 - 2 * m * m) = _
      ring
    linarith [sq_nonneg m]
  let δ : ℝ := Real.sqrt ((2 * B * m * L) / (n : ℝ)) + (2 * B * L) / (3 * (n : ℝ))
  let s₀ : ℝ := (n : ℝ) * Real.sqrt ((2 * B * m * L) / (n : ℝ))
  let c : ℝ := 2 * B * L / 3
  let ε : ℝ := s₀ + c
  have hε_eq : ε = (n : ℝ) * δ := by
    dsimp only [ε, s₀, c, δ]; rw [mul_add]; congr 1; field_simp
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hs₀_nonneg : 0 ≤ s₀ := by dsimp only [s₀]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have h_set_eq : {ω | δ ≤ (∑ i : Fin n, g (Z i ω)) / (n : ℝ) - m} =
      {ω | ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω} := by
    ext ω; simp only [Set.mem_ofPred, hε_eq, X, g₀]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    constructor <;> intro h
    · have h' := mul_le_mul_of_nonneg_left h hn_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne'] at h'; exact h'
    · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]; linarith
  rw [h_set_eq]
  have h_bern := hX_indep.measureReal_sum_ge_le_of_ae_le (s := Finset.univ) (b := B) (ε := ε)
    hX_memLp hX_mean hX_le hε_pos.le
  set v := ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  have hv_le : v ≤ (n : ℝ) * (B * m) := by
    calc v ≤ ∑ _i : Fin n, (B * m) := Finset.sum_le_sum fun i _ ↦ hX_var_i i
      _ = (n : ℝ) * (B * m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs₀_sq : s₀ ^ 2 = 2 * ((n : ℝ) * (B * m)) * L := by
    dsimp only [s₀]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hden_pos : 0 < 2 * (v + B * ε / 3) := by positivity
  have hexp_arg : -ε ^ 2 / (2 * (v + B * ε / 3)) ≤ -L := by
    rw [div_le_iff₀ hden_pos]
    have h_quad : L * (2 * (v + B * ε / 3)) ≤ ε ^ 2 := by
      calc L * (2 * (v + B * ε / 3))
          ≤ L * (2 * ((n : ℝ) * (B * m) + B * ε / 3)) := by
              nlinarith
        _ = 2 * ((n : ℝ) * (B * m)) * L + c * ε := by
              dsimp only [c]; ring
        _ = s₀ ^ 2 + c * s₀ + c ^ 2 := by
              rw [hs₀_sq]; dsimp only [ε]; ring
        _ ≤ (s₀ + c) ^ 2 := by nlinarith
        _ = ε ^ 2 := rfl
    linarith
  have hexp_L : Real.exp (-L) = η := by
    dsimp only [L]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη0]
  exact h_bern.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_L)

end SymmetrizationAndBernstein

end Papers.arxiv_2306_17151

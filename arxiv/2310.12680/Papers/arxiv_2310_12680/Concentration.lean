module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v2), https://arxiv.org/abs/2310.12680v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.TokenMixtureDefs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.IdentDistrib
import TauCeti.Analysis.Calculus.Gradient

/-!
# Concentration Inequalities and First-Phase Gradient Analysis

Sub-Gaussian Euclidean norm concentration (`propo:subgn`), one-sided and repaired two-sided
Hoeffding tail bounds (`propo:Hoeffding`), zero-initialization attention gradients
(`lem:W1 U1 formulas`), DM1 first-phase perturbation bounds (`lem:first phase`), and counterexamples
to the two unadjusted source claims in `arXiv:2310.12680v2`.

## Source correspondence
* `ntk.tex`: Fact 1 (`propo:subgn`), Fact 2 (`propo:Hoeffding`).
* `specific_results.tex`: Section 5.2 update, `lem:first phase`.
* `proof_first_phase.tex`: `lem:W1 U1 formulas`, $\mathbf{p}_1,
  \mathbf{p}_2$ bounds.

## Formalization Notes
* `propo:Hoeffding` states a two-sided bound with $\log(1/\delta)$ instead of $\log(2/\delta)$;
  refuted via `hoeffding_unadjusted_false` and repaired in `hoeffding_avg_abs_sub_le`.
* `lem:first phase` / `lem:W1 U1 formulas` write $\mathbb{E}[y_i \boldsymbol{\mu}_{y_i}] =
  \mathbf{u}_\star$ instead of $\frac{1}{2}\mathbf{u}_\star$; refuted via
  `firstPhase_unadjusted_false` and repaired in `firstPhase_bound_step` /
  `firstPhase_bound_two_mul_step`.
-/

public section
namespace Papers.arxiv_2310_12680
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory

/-! ### 1. Sub-Gaussian Euclidean Vector Concentration -/

private lemma prob_ge_one_sub_of_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ) (hc : P sᶜ ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ P s := by
  rcases le_or_gt 1 δ with h1 | h1
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact bot_le
  · have hu : (1 : ℝ≥0∞) ≤ P s + P sᶜ :=
      measure_univ (μ := P) ▸ Set.union_compl_self s ▸ measure_union_le s sᶜ
    have hs : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ, sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hs.symm ▸ hu.trans (by gcongr))

private lemma prob_inter_ge_one_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂)
    (hA : P Aᶜ ≤ ENNReal.ofReal δ₁) (hB : P Bᶜ ≤ ENNReal.ofReal δ₂) :
    ENNReal.ofReal (1 - (δ₁ + δ₂)) ≤ P (A ∩ B) := by
  refine prob_ge_one_sub_of_compl (add_nonneg h1 h2) ?_
  rw [Set.compl_inter, ENNReal.ofReal_add h1 h2]; exact (measure_union_le Aᶜ Bᶜ).trans (by gcongr)

/-- Explicit Euclidean norm tail bound ($C = 4$) for a $K^2$-sub-Gaussian vector. -/
theorem subgaussianVec_norm_tail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {K : ℝ≥0} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubgaussianVec X (K ^ 2) P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P {ω | 4 * (K : ℝ) * (Real.sqrt d + Real.sqrt (Real.log (1 / δ))) < ‖X ω‖} ≤
      ENNReal.ofReal δ := by
  rcases eq_zero_or_pos K with rfl | hK
  · simp only [NNReal.coe_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)] at hX ⊢
    have hc : ∀ᵐ ω ∂P, ∀ j : Fin d, X ω j = 0 := ae_all_iff.mpr fun j ↦
      (hX.hasSubgaussianMGF_coord_euclideanSpace j).ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [show P {ω | 0 < ‖X ω‖} = 0 from measure_eq_zero_iff_ae_notMem.mpr (by
      filter_upwards [hc] with ω hω; simp [show X ω = 0 by ext j; exact hω j])]; exact bot_le
  · have hKr : (0 : ℝ) < K := mod_cast hK
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
    let t : ℝ := 4 * (K : ℝ) * (Real.sqrt d + Real.sqrt (Real.log (1 / δ)))
    have hsub : {ω | t < ‖X ω‖} ⊆ {ω | t ≤ ‖X ω‖} := fun _ hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
    rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsub
      (measure_ne_top P _)).trans ((hX.measure_norm_ge_le_five_pow_mul_exp (pow_pos hK 2)
      (by positivity) (t := t)).trans ?_))
    have h5e : (5 : ℝ) ≤ Real.exp 2 := by
      have h2 := pow_le_pow_left₀ (by positivity)
        (show (3 / 2 : ℝ) ≤ Real.exp (1 / 2) by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 4
      rw [← Real.exp_nat_mul] at h2; linarith [show (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 by norm_num,
        show ((4 : ℕ) * (1 / 2 : ℝ)) = 2 by norm_num]
    have h5d : (5 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) h5e d).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have hsq : (d : ℝ) + Real.log (1 / δ) ≤ (Real.sqrt d + Real.sqrt (Real.log (1 / δ))) ^ 2 := by
      have : 0 ≤ 2 * Real.sqrt d * Real.sqrt (Real.log (1 / δ)) := by positivity
      linarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hlog.le]
    have hdiv : -t ^ 2 / (8 * ↑(K ^ 2)) =
        -2 * (Real.sqrt d + Real.sqrt (Real.log (1 / δ))) ^ 2 := by
      dsimp only [t]; push_cast; field_simp [hKr.ne']; ring
    calc (5 : ℝ) ^ d * Real.exp (-t ^ 2 / (8 * ↑(K ^ 2)))
      _ ≤ Real.exp (2 * (d : ℝ)) * Real.exp (-2 * (d : ℝ) - Real.log (1 / δ)) :=
          mul_le_mul h5d (Real.exp_le_exp.mpr (by rw [hdiv]; linarith))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = δ := by
          rw [← Real.exp_add, show 2 * (d : ℝ) + (-2 * (d : ℝ) - Real.log (1 / δ)) =
            -Real.log (1 / δ) by ring, one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]

/-- High-probability Euclidean norm bound ($C = 4$) for a $K^2$-sub-Gaussian vector. -/
theorem subgaussianVec_norm_le_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {K : ℝ≥0} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubgaussianVec X (K ^ 2) P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ‖X ω‖ ≤ 4 * (K : ℝ) * (Real.sqrt d + Real.sqrt (Real.log (1 / δ)))} := by
  refine prob_ge_one_sub_of_compl hδ.1.le ?_
  convert subgaussianVec_norm_tail_le P hX hδ using 2; ext ω; simp [not_le]

/-- Universal-constant Euclidean norm concentration for $K^2$-sub-Gaussian random vectors. -/
theorem subgaussianVec_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (d : ℕ) (K : ℝ≥0) (X : Ω → EuclideanSpace ℝ (Fin d)), IsSubgaussianVec X (K ^ 2) P →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        P {ω | C * (K : ℝ) * (Real.sqrt d + Real.sqrt (Real.log (1 / δ))) < ‖X ω‖} ≤
          ENNReal.ofReal δ ∧ ENNReal.ofReal (1 - δ) ≤
          P {ω | ‖X ω‖ ≤ C * (K : ℝ) * (Real.sqrt d + Real.sqrt (Real.log (1 / δ)))} :=
  ⟨4, by norm_num, fun P _ d K X hX δ hδ ↦
    ⟨subgaussianVec_norm_tail_le P hX hδ, subgaussianVec_norm_le_prob P hX hδ⟩⟩

/-! ### 2. Hoeffding's Inequality: One-Sided, Repaired Two-Sided, and Counterexample -/

/-- Centered sub-Gaussian MGF of a bounded random variable $|X| \le B$ with mean $\mu$. -/
lemma hasSubgaussianMGF_sub_mean_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {μ B : ℝ} (hint : Integrable X P)
    (hmean : ∫ ω, X ω ∂P = μ) (hB : 0 ≤ B) (habs : ∀ᵐ ω ∂P, |X ω| ≤ B) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ) (Real.toNNReal B ^ 2) P := by
  have hb : ∀ᵐ ω ∂P, X ω - μ ∈ Set.Icc (-B - μ) (B - μ) := by
    filter_upwards [habs] with ω hω
    exact ⟨by linarith [(abs_le.mp hω).1], by linarith [(abs_le.mp hω).2]⟩
  have h0 : ∫ ω, (X ω - μ) ∂P = 0 := by
    rw [integral_sub hint (integrable_const μ), hmean, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hpar : ((‖(B - μ) - (-B - μ)‖₊ / 2) ^ 2 : ℝ≥0) = Real.toNNReal B ^ 2 := by
    apply NNReal.coe_injective; rw [show (B - μ) - (-B - μ) = 2 * B by ring]
    simp [Real.norm_eq_abs, abs_of_nonneg hB, Real.coe_toNNReal B hB]
  exact hpar ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (hint.aemeasurable.sub_const μ) hb h0

/-- One-sided upper Hoeffding tail bound ($B > 0$, weak inequality with $\log(1/\delta)$). -/
theorem hoeffding_avg_ge_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 < B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P {ω | (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ ≥
        2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ)))} ≤ ENNReal.ofReal δ := by
  have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  let ε : ℝ := 2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ)))
  have hev : {ω | (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ ≥ ε} =
      {ω | (H : ℝ) * ε ≤ ∑ h : Fin H, (X h ω - μ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, ge_iff_le, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_eq_div, le_sub_iff_add_le,
      le_div_iff₀' hHp]; constructor <;> intro h <;> linarith
  rw [hev, ← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal
    ((HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hindep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ)
      (fun h _ ↦ hasSubgaussianMGF_sub_mean_of_abs_le (hint h) (hmean h) hB.le (habs h))
      (by positivity)).trans ?_)
  have hexp : -((H : ℝ) * ε) ^ 2 / (2 * ↑(∑ _h : Fin H, Real.toNNReal B ^ 2)) =
      -Real.log (1 / δ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, Real.coe_toNNReal B hB.le]
    dsimp only [ε]
    rw [show -((H : ℝ) * (2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ))))) ^ 2 =
        -(4 * (H : ℝ) ^ 2 * B ^ 2 * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ))) ^ 2) by ring,
      Real.sq_sqrt (by positivity)]; field_simp [hHp.ne', hB.ne']; ring
  rw [hexp, one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]

/-- One-sided strict upper Hoeffding tail bound valid for all $B \ge 0$. -/
theorem hoeffding_avg_gt_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 ≤ B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P {ω | 2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ))) <
        (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ} ≤ ENNReal.ofReal δ := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp only [mul_zero, zero_mul]
    have hae : ∀ h : Fin H, ∀ᵐ ω ∂P, X h ω = 0 := fun h ↦ by
      filter_upwards [habs h] with ω hω using abs_nonpos_iff.mp hω
    have hμ0 : μ = 0 := by rw [← hmean ⟨0, hH⟩, integral_congr_ae (hae ⟨0, hH⟩), integral_zero]
    rw [← ae_all_iff] at hae
    rw [show P {ω | 0 < (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ} = 0 from
      measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [hae] with ω hω; simp [hω, hμ0])]; exact bot_le
  · refine (measure_mono fun _ hω ↦ ?_).trans
      (hoeffding_avg_ge_sub P hH hindep hint hmean hBpos habs hδ)
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hω ⊢; exact hω.le

private lemma hoeffding_avg_lt_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 ≤ B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P {ω | 2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ))) <
        μ - (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω)} ≤ ENNReal.ofReal δ := by
  let X' : Fin H → Ω → ℝ := fun h ω ↦ -X h ω
  have hb := hoeffding_avg_gt_sub P hH (X := X') (μ := -μ) (B := B)
    (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun h ↦ (hint h).neg)
    (fun h ↦ by simp [X', integral_neg, hmean h]) hB
    (fun h ↦ by filter_upwards [habs h] with ω hω using by simpa [X'] using hω) hδ
  refine (congrArg P ?_).trans_le hb; ext ω
  simp only [Set.mem_ofPred_eq, X', Finset.sum_neg_distrib, mul_neg]; ring_nf

/-- One-sided lower Hoeffding tail bound ($B > 0$, weak inequality with $\log(1/\delta)$). -/
theorem hoeffding_avg_le_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 < B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P {ω | μ - (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) ≥
        2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ)))} ≤ ENNReal.ofReal δ := by
  let X' : Fin H → Ω → ℝ := fun h ω ↦ -X h ω
  have hb := hoeffding_avg_ge_sub P hH (X := X') (μ := -μ) (B := B)
    (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun h ↦ (hint h).neg)
    (fun h ↦ by simp [X', integral_neg, hmean h]) hB
    (fun h ↦ by filter_upwards [habs h] with ω hω using by simpa [X'] using hω) hδ
  refine (congrArg P ?_).trans_le hb; ext ω
  simp only [Set.mem_ofPred_eq, X', Finset.sum_neg_distrib, mul_neg]; ring_nf

/-- High-probability one-sided lower Hoeffding event valid for all $B \ge 0$. -/
theorem hoeffding_avg_ge_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 ≤ B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | μ - 2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ))) ≤
        (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω)} := by
  refine prob_ge_one_sub_of_compl hδ.1.le ?_
  convert hoeffding_avg_lt_add P hH hindep hint hmean hB habs hδ using 2; ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; constructor <;> intro h <;> linarith

/-- Repaired two-sided Hoeffding tail bound ($B > 0$, weak inequality with $\log(2/\delta)$). -/
theorem hoeffding_avg_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 < B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P {ω | |(H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ| ≥
        2 * B * Real.sqrt (Real.log (2 / δ) / (2 * (H : ℝ)))} ≤ ENNReal.ofReal δ := by
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hdiv : 1 / (δ / 2) = 2 / δ := by field_simp [hδ.1.ne']
  let ε : ℝ := 2 * B * Real.sqrt (Real.log (2 / δ) / (2 * (H : ℝ)))
  have hu : {ω | |(H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ| ≥ ε} ⊆
      {ω | (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ ≥ ε} ∪
      {ω | μ - (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) ≥ ε} := fun ω hω ↦ by
    change ε ≤ |(H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ| at hω
    exact (le_abs.mp hω).imp id fun _ ↦ show ε ≤ μ - (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) by linarith
  have hup := hoeffding_avg_ge_sub P hH hindep hint hmean hB habs hδ2
  have hlo := hoeffding_avg_le_add P hH hindep hint hmean hB habs hδ2
  rw [hdiv] at hup hlo
  refine ((measure_mono hu).trans (measure_union_le _ _)).trans ((add_le_add hup hlo).trans_eq ?_)
  rw [← ENNReal.ofReal_add hδ2.1.le hδ2.1.le, add_halves]

/-- Repaired two-sided Hoeffding event bound ($B \ge 0$, with $\log(2/\delta)$). -/
theorem hoeffding_avg_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) {X : Fin H → Ω → ℝ} {μ B : ℝ}
    (hindep : iIndepFun X P) (hint : ∀ h : Fin H, Integrable (X h) P)
    (hmean : ∀ h : Fin H, ∫ ω, X h ω ∂P = μ) (hB : 0 ≤ B)
    (habs : ∀ h : Fin H, ∀ᵐ ω ∂P, |X h ω| ≤ B) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | |(H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ| ≤
        2 * B * Real.sqrt (Real.log (2 / δ) / (2 * (H : ℝ)))} := by
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hdiv : 1 / (δ / 2) = 2 / δ := by field_simp [hδ.1.ne']
  let ε : ℝ := 2 * B * Real.sqrt (Real.log (2 / δ) / (2 * (H : ℝ)))
  have hup := hoeffding_avg_gt_sub P hH hindep hint hmean hB habs hδ2
  have hlo := hoeffding_avg_lt_add P hH hindep hint hmean hB habs hδ2
  rw [hdiv] at hup hlo
  have hi := prob_inter_ge_one_sub_add hδ2.1.le hδ2.1.le
    (A := {ω | (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) - μ ≤ ε})
    (B := {ω | μ - (H : ℝ)⁻¹ * (∑ h : Fin H, X h ω) ≤ ε})
    (by convert hup using 2; ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ε])
    (by convert hlo using 2; ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ε])
  rw [add_halves] at hi
  refine hi.trans_eq (congrArg P ?_); ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma rademacher_boolSign_properties {J : Type*} [Fintype J] :
    iIndepFun (fun (j : J) (ω : J → Bool) ↦ boolSign (ω j)) (rademacherProductMeasure J) ∧
    (∀ j : J, Integrable (fun ω : J → Bool ↦ boolSign (ω j)) (rademacherProductMeasure J)) ∧
    (∀ j : J, ∫ ω, boolSign (ω j) ∂rademacherProductMeasure J = 0) := by
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hφ : Measurable boolSign := Measurable.of_discrete
  refine ⟨by rw [rademacherProductMeasure_def]; exact iIndepFun_pi fun _ ↦ hφ.aemeasurable,
    fun j ↦ Integrable.of_bound (hφ.comp (measurable_pi_apply j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]), fun j ↦ ?_⟩
  rw [rademacherProductMeasure_def]
  have hi : ∫ ω : J → Bool, boolSign (ω j) ∂Measure.pi (fun _ : J ↦ μ₀) =
      ∫ b, boolSign b ∂μ₀ := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : J ↦ μ₀) j).map_eq]
    exact (integral_map (measurable_pi_apply j).aemeasurable hφ.aestronglyMeasurable).symm
  rw [hi]; dsimp only [μ₀]; rw [integral_bernoulliMeasure]; simp; norm_num

/-- Counterexample to the unadjusted two-sided Hoeffding bound with $\log(1/\delta)$ at $H = 1$,
$B = 1$, $\mu = 0$, and $\delta = e^{-1/8}$ on `rademacherProductMeasure (Fin 1)`. -/
theorem hoeffding_unadjusted_false :
    let P := rademacherProductMeasure (Fin 1)
    let X : Fin 1 → (Fin 1 → Bool) → ℝ := fun h ω ↦ boolSign (ω h)
    let δ : ℝ := Real.exp (-1 / 8)
    IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ h₁ h₂ : Fin 1, IdentDistrib (X h₁) (X h₂) P P) ∧
      (∀ h : Fin 1, Integrable (X h) P) ∧ (∀ h : Fin 1, ∫ ω, X h ω ∂P = 0) ∧
      (∀ h : Fin 1, ∀ᵐ ω ∂P, |X h ω| ≤ 1) ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      P {ω | |(1 : ℝ)⁻¹ * (∑ h : Fin 1, X h ω) - 0| ≤
          2 * 1 * Real.sqrt (Real.log (1 / δ) / (2 * (1 : ℝ)))} = 0 ∧
      P {ω | |(1 : ℝ)⁻¹ * (∑ h : Fin 1, X h ω) - 0| ≤
          2 * 1 * Real.sqrt (Real.log (1 / δ) / (2 * (1 : ℝ)))} < ENNReal.ofReal (1 - δ) := by
  dsimp only; obtain ⟨hindep, hint, hmean⟩ := rademacher_boolSign_properties (J := Fin 1)
  have hδ : Real.exp (-1 / 8) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, by simpa using Real.exp_lt_exp.mpr (by norm_num : (-1 / 8 : ℝ) < 0)⟩
  have hrhs : 2 * (1 : ℝ) *
      Real.sqrt (Real.log (1 / Real.exp (-1 / 8)) / (2 * (1 : ℝ))) = 1 / 2 := by
    rw [one_div, ← Real.exp_neg, show -(-1 / 8 : ℝ) = 1 / 8 by ring, Real.log_exp,
      show (1 / 8 : ℝ) / (2 * 1) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hempty : {ω : Fin 1 → Bool | |(1 : ℝ)⁻¹ * (∑ h : Fin 1, boolSign (ω h)) - 0| ≤
      2 * 1 * Real.sqrt (Real.log (1 / Real.exp (-1 / 8)) / (2 * (1 : ℝ)))} = ∅ := by
    rw [hrhs]; ext ω; simp only [Fin.sum_univ_one, inv_one, one_mul, sub_zero, abs_boolSign,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; norm_num
  refine ⟨inferInstance, hindep, fun h₁ h₂ ↦ by
      rw [Subsingleton.elim h₁ h₂]; exact IdentDistrib.refl (hint h₂).aemeasurable,
    hint, hmean, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp, hδ,
    by rw [hempty, measure_empty],
    by rw [hempty, measure_empty]; exact ENNReal.ofReal_pos.mpr (by linarith [hδ.2])⟩

/-! ### 3. Zero-Initialization Gradients and First-Phase Formula -/

private lemma ofLp_sum {ι J : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ J) (j : J) :
    (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma hasGradientAt_inner_self_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → E} (hg : ContinuousAt g 0) :
    HasGradientAt (fun x ↦ ⟪g x, x⟫_ℝ) (g 0) 0 := by
  rw [hasGradientAt_iff_tendsto]
  have h0 : Filter.Tendsto (fun x : E ↦ ‖g x - g 0‖) (𝓝 0) (𝓝 0) := by
    simpa [sub_self] using
      ((hg.sub (continuousAt_const : ContinuousAt (fun _ : E ↦ g 0) 0)).norm).tendsto
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) h0
  simp only [sub_zero, inner_zero_right, ← inner_sub_left]
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).const_mul c

/-- Extracting $\mathbf{U}$ from the zero single-head parameter yields zero. -/
@[simp] lemma projU_zero {T d : ℕ} : projU (0 : SingleHeadSpace T d) = 0 := by ext t j; simp

/-- Extracting $\mathbf{W}$ from the zero single-head parameter yields zero. -/
@[simp] lemma projW_zero {T d : ℕ} : projW (0 : SingleHeadSpace T d) = 0 := by ext i j; simp

/-- At zero parameters, the single-head attention output vanishes. -/
@[simp] lemma singleHeadAttn_zero {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) :
    singleHeadAttn X (0 : SingleHeadSpace T d) = 0 := by simp [singleHeadAttn_def, matFrobInner_def]

/-- At zero parameters, the multi-head attention output vanishes. -/
@[simp] lemma multiHeadAttn_zero {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) :
    multiHeadAttn X (0 : MultiHeadSpace H T d) = 0 := by simp [multiHeadAttn_def]

/-- Derivative of the logistic loss $\ell(z) = \log(1 + e^{-z})$ at $z = 0$ is $-1/2$. -/
lemma hasDerivAt_logisticLoss_zero : HasDerivAt logisticLoss (-1 / 2) 0 := by
  have hexp : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (-z)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_add 1
  convert hexp.log (by norm_num : (1 : ℝ) + Real.exp (-0) ≠ 0) using 1
  · ext z; exact logisticLoss_def z
  · norm_num

/-- At $z = 0$, $\ell'(0) = -1/2$. -/
lemma deriv_logisticLoss_zero : deriv logisticLoss 0 = -1 / 2 := hasDerivAt_logisticLoss_zero.deriv

private noncomputable def singleHeadAttnMap {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) : SingleHeadSpace T d :=
  mkHeadParam (rowSoftmax (X * projW θ * Xᵀ) * X) 0

private lemma singleHeadAttn_eq_inner_map {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) : singleHeadAttn X θ = ⟪singleHeadAttnMap X θ, θ⟫_ℝ := by
  have h : singleHeadAttn X θ = ⟪singleHeadAttnMap X θ, mkHeadParam (projU θ) (projW θ)⟫_ℝ := by
    rw [singleHeadAttnMap, inner_mkHeadParam, singleHeadAttn_def]
    simp only [matFrobInner_def, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rwa [mkHeadParam_projU_projW] at h

private lemma continuous_singleHeadAttnMap {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ) :
    Continuous (singleHeadAttnMap X) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hexp : ∀ t τ : Fin T,
      Continuous fun θ : SingleHeadSpace T d ↦ Real.exp ((X * projW θ * Xᵀ) t τ) := fun t τ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, projW_apply]; fun_prop
  have hden : ∀ t : Fin T,
      Continuous fun θ : SingleHeadSpace T d ↦ ∑ s : Fin T, Real.exp ((X * projW θ * Xᵀ) t s) :=
    fun t ↦ by have := hexp t; fun_prop
  have hsoft : ∀ t τ : Fin T,
      Continuous fun θ : SingleHeadSpace T d ↦ softmaxVec ((X * projW θ * Xᵀ) t) τ := fun t τ ↦ by
    simp only [softmaxVec_apply]
    exact (hexp t τ).div (hden t) fun _ ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  rw [show singleHeadAttnMap X =
      fun θ ↦ WithLp.toLp 2 (fun idx ↦ (singleHeadAttnMap X θ).ofLp idx) by ext θ idx; rfl]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  rintro (⟨t, j⟩ | ⟨i, j⟩)
  · simp only [singleHeadAttnMap, mkHeadParam_apply_inl, Matrix.mul_apply, rowSoftmax_apply]
    have := hsoft t; fun_prop
  · simp only [singleHeadAttnMap, mkHeadParam_apply_inr]; exact continuous_const

private lemma singleHeadAttnMap_zero {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ) :
    singleHeadAttnMap X 0 =
      mkHeadParam (Matrix.of fun _ j ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, X t j) 0 := by
  have hs : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  ext (⟨τ, j⟩ | ⟨i, j⟩)
  · simp only [singleHeadAttnMap, mkHeadParam_apply_inl, projW_zero, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_apply, rowSoftmax_apply, Matrix.of_apply, softmaxVec_def]
    have h0 : (0 : Matrix (Fin T) (Fin T) ℝ) τ = fun _ ↦ 0 := rfl
    have hconst : ∀ t : Fin T, Finset.univ.softmax (fun _ : Fin T ↦ (0 : ℝ)) t = (T : ℝ)⁻¹ :=
      fun t ↦ by simpa using Finset.softmax_const hs 0 t
    simp_rw [h0, hconst, ← Finset.mul_sum]
  · simp [singleHeadAttnMap]

/-- Exact `HasGradientAt` of `singleHeadAttn X` at $\boldsymbol{\theta} = \mathbf{0}$ ($T > 0$). -/
lemma hasGradientAt_singleHeadAttn_zero {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ) :
    HasGradientAt (singleHeadAttn X)
      (mkHeadParam (Matrix.of fun _ j ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, X t j) 0) 0 := by
  rw [show singleHeadAttn X = fun θ ↦ ⟪singleHeadAttnMap X θ, θ⟫_ℝ by
      ext θ; exact singleHeadAttn_eq_inner_map X θ, ← singleHeadAttnMap_zero hT X]
  exact hasGradientAt_inner_self_zero (continuous_singleHeadAttnMap hT X).continuousAt

/-- Formula for `gradient (singleHeadAttn X) 0` when $T > 0$. -/
theorem gradient_singleHeadAttn_zero {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ) :
    gradient (singleHeadAttn X) 0 =
      mkHeadParam (Matrix.of fun _ j ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, X t j) 0 :=
  (hasGradientAt_singleHeadAttn_zero hT X).gradient

/-- At zero initialization ($T > 0$), $\nabla_{\mathbf{W}} \Phi(\mathbf{X}; \mathbf{0}) = 0$. -/
@[simp] lemma projW_gradient_singleHeadAttn_zero {T d : ℕ} (hT : 0 < T)
    (X : Matrix (Fin T) (Fin d) ℝ) :
    projW (gradient (singleHeadAttn X) 0) = 0 := by rw [gradient_singleHeadAttn_zero hT]; simp

/-- Every row of $\nabla_{\mathbf{U}} \Phi(\mathbf{X}; \mathbf{0})$ equals $\frac{1}{T}\sum_t
\mathbf{x}_t$ ($T > 0$). -/
lemma tokenRow_projU_gradient_singleHeadAttn_zero {T d : ℕ} (hT : 0 < T)
    (X : Matrix (Fin T) (Fin d) ℝ) (τ : Fin T) :
    tokenRow (projU (gradient (singleHeadAttn X) 0)) τ = (T : ℝ)⁻¹ • ∑ t : Fin T, tokenRow X t := by
  rw [gradient_singleHeadAttn_zero hT]; ext j; simp [PiLp.smul_apply, ofLp_sum]

/-- Exact `HasGradientAt` of `multiHeadAttn X` at $\widetilde{\boldsymbol{\theta}} = \mathbf{0}$
($T > 0$). -/
lemma hasGradientAt_multiHeadAttn_zero {H T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ) :
    HasGradientAt (multiHeadAttn X)
      ((Real.sqrt H)⁻¹ • concatHeads fun _ : Fin H ↦ gradient (singleHeadAttn X) 0) 0 := by
  let G : MultiHeadSpace H T d → MultiHeadSpace H T d := fun θ ↦
    (Real.sqrt H)⁻¹ • concatHeads fun h : Fin H ↦ singleHeadAttnMap X (headSlice θ h)
  have hconcat : Continuous fun θ : MultiHeadSpace H T d ↦
      concatHeads fun h : Fin H ↦ singleHeadAttnMap X (headSlice θ h) := by
    simp only [concatHeads_def]
    refine (PiLp.continuous_toLp 2 (fun _ : MultiHeadIdx H T d ↦ ℝ)).comp <| continuous_pi fun p ↦
      ((continuous_apply p.2).comp (PiLp.continuous_ofLp 2 fun _ : SingleHeadIdx T d ↦ ℝ)).comp <|
        (continuous_singleHeadAttnMap hT X).comp <| by
          simp only [headSlice_def]
          exact (PiLp.continuous_toLp 2 (fun _ : SingleHeadIdx T d ↦ ℝ)).comp <| continuous_pi
            fun idx ↦ (continuous_apply (p.1, idx)).comp
              (PiLp.continuous_ofLp 2 fun _ : MultiHeadIdx H T d ↦ ℝ)
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have heq : multiHeadAttn X = fun θ ↦ ⟪G θ, θ⟫_ℝ := by
    ext θ; simp only [G, real_inner_smul_left, inner_multiHead_eq_sum, headSlice_concatHeads,
      multiHeadAttn_def]
    congr 1; exact Finset.sum_congr rfl fun h _ ↦ singleHeadAttn_eq_inner_map X (headSlice θ h)
  have hG0 : G 0 = (Real.sqrt H)⁻¹ • concatHeads fun _ : Fin H ↦ gradient (singleHeadAttn X) 0 := by
    simp only [G, headSlice_zero, singleHeadAttnMap_zero hT X, gradient_singleHeadAttn_zero hT X]
  rw [heq, ← hG0]; exact hasGradientAt_inner_self_zero hG_cont.continuousAt

/-- Exact gradient of the empirical risk $\widehat{L}_{n_1}$ at zero initialization ($T > 0$). -/
theorem gradient_empiricalRisk_zero {n₁ H T d : ℕ} (hT : 0 < T)
    (S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ) :
    gradient (empiricalRisk S₁) (0 : MultiHeadSpace H T d) =
      -(2 * (n₁ : ℝ) * Real.sqrt H)⁻¹ • ∑ i : Fin n₁, (S₁ i).2 •
        concatHeads (fun _ : Fin H ↦ gradient (singleHeadAttn (S₁ i).1) 0) := by
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin n₁)), HasGradientAt (sampleLoss (S₁ i).1 (S₁ i).2)
      ((-(1 / 2 : ℝ) * (S₁ i).2 * (Real.sqrt H)⁻¹) •
        concatHeads (fun _ : Fin H ↦ gradient (singleHeadAttn (S₁ i).1) 0)) 0 := fun i _ ↦ by
    have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y ↦ (S₁ i).2 * multiHeadAttn (S₁ i).1 y)
      (x := (0 : MultiHeadSpace H T d)) (by simpa using hasDerivAt_logisticLoss_zero)
      (hasGradientAt_const_mul (hasGradientAt_multiHeadAttn_zero (H := H) hT (S₁ i).1) (S₁ i).2)
    rw [show logisticLoss ∘ (fun θ ↦ (S₁ i).2 * multiHeadAttn (S₁ i).1 θ) =
        sampleLoss (S₁ i).1 (S₁ i).2 by ext θ; exact (sampleLoss_def _ _ θ).symm] at hcomp
    convert hcomp using 1; rw [smul_smul, smul_smul]; congr 1; ring
  have hsum : HasGradientAt (fun y ↦ ∑ i : Fin n₁, sampleLoss (S₁ i).1 (S₁ i).2 y)
      (∑ i : Fin n₁, ((-(1 / 2 : ℝ) * (S₁ i).2 * (Real.sqrt H)⁻¹) •
        concatHeads (fun _ : Fin H ↦ gradient (singleHeadAttn (S₁ i).1) 0))) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum, ← Finset.sum_fn]
    exact HasFDerivAt.sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt.mp (hs i hi)
  have hrisk := hasGradientAt_const_mul hsum (n₁ : ℝ)⁻¹
  rw [show (fun θ ↦ (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, sampleLoss (S₁ i).1 (S₁ i).2 θ) =
      empiricalRisk S₁ by ext θ; exact (empiricalRisk_def S₁ θ).symm] at hrisk
  rw [hrisk.gradient]; ext p; simp only [PiLp.smul_apply, ofLp_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The key-query matrix $\mathbf{W}_h^{(1)}$ after the first-phase gradient step is zero. -/
@[simp] theorem projW_firstPhaseStep {n₁ H T d : ℕ} (hT : 0 < T)
    (S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ) (αh : ℝ) (h : Fin H) :
    projW (firstPhaseStep S₁ αh h) = 0 := by
  rw [firstPhaseStep_def, gradient_empiricalRisk_zero hT]
  ext a b; simp [headSlice_apply, concatHeads_def, ofLp_sum, gradient_singleHeadAttn_zero hT]

/-- Exact row formula for $\mathbf{U}_h^{(1)}$ after one gradient step from zero initialization. -/
theorem tokenRow_projU_firstPhaseStep {n₁ H T d : ℕ} (hH : 0 < H) (hT : 0 < T)
    (S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ) (αh : ℝ) (h : Fin H) (τ : Fin T) :
    tokenRow (projU (firstPhaseStep S₁ αh h)) τ = (αh / (2 * (n₁ : ℝ) * (T : ℝ))) •
        ∑ i : Fin n₁, (S₁ i).2 • ∑ t : Fin T, tokenRow (S₁ i).1 t := by
  have hsqrtH : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hH)).ne'
  rw [firstPhaseStep_def, gradient_empiricalRisk_zero hT]; ext j
  simp only [tokenRow_apply, projU_apply, headSlice_apply, PiLp.smul_apply, ofLp_sum,
    concatHeads_def, gradient_singleHeadAttn_zero hT, mkHeadParam_apply_inl, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hsqrtH]

/-- Complete parameter identity for `firstPhaseStep` from zero initialization. -/
theorem firstPhaseStep_eq {n₁ H T d : ℕ} (hH : 0 < H) (hT : 0 < T)
    (S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ) (αh : ℝ) (h : Fin H) :
    firstPhaseStep S₁ αh h = mkHeadParam (Matrix.of fun _ j ↦ ((αh / (2 * (n₁ : ℝ) * (T : ℝ))) •
        ∑ i : Fin n₁, (S₁ i).2 • ∑ t : Fin T, tokenRow (S₁ i).1 t).ofLp j) 0 := by
  rw [← mkHeadParam_projU_projW (firstPhaseStep S₁ αh h), projW_firstPhaseStep hT]
  congr 1; ext τ j
  exact (tokenRow_apply _ τ j).symm.trans (by simp [tokenRow_projU_firstPhaseStep hH hT])

/-! ### 4. DM1 First-Phase Decomposition, Sub-Gaussian Perturbations, and Counterexample -/

private lemma boolSign_dichotomy (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp

/-- Exact decomposition $y \boldsymbol{\mu}_y = \frac{1}{2}\mathbf{u}_\star +
\frac{y}{2}(\boldsymbol{\mu}_+ + \boldsymbol{\mu}_-)$ for $y \in \{\pm 1\}$. -/
lemma label_smul_signal_eq {d M : ℕ} (dict : TokenMixtureDictionary d M) {y : ℝ}
    (hy : y = 1 ∨ y = -1) : y • (if y = 1 then dict.muPos else dict.muNeg) =
      (1 / 2 : ℝ) • oracleClassifier dict + (y / 2) • (dict.muPos + dict.muNeg) := by
  rcases hy with rfl | rfl
  · ext j; simp [oracleClassifier_apply]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; ext j
    simp [oracleClassifier_apply]; ring

/-- Token matrix $\mathbf{X} \in \mathbb{R}^{T \times d}$ of a tokenized-mixture example. -/
noncomputable def tokenMixtureMatrix {T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (R : Finset (Fin T)) (ℓ : Fin T → Fin M) (z : Fin T → EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    Matrix (Fin T) (Fin d) ℝ :=
  Matrix.of fun t j ↦
    (if t ∈ R then (if y = 1 then dict.muPos else dict.muNeg) else dict.nu (ℓ t) + z t).ofLp j

/-- Definitional unfolding of `tokenMixtureMatrix`. -/
lemma tokenMixtureMatrix_def {T d M : ℕ} (dict : TokenMixtureDictionary d M) (R : Finset (Fin T))
    (ℓ : Fin T → Fin M) (z : Fin T → EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    tokenMixtureMatrix dict R ℓ z y = Matrix.of fun t j ↦ (if t ∈ R then
      (if y = 1 then dict.muPos else dict.muNeg) else dict.nu (ℓ t) + z t).ofLp j := by rfl

/-- Row extraction formula for `tokenMixtureMatrix`. -/
@[simp] lemma tokenRow_tokenMixtureMatrix {T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (R : Finset (Fin T)) (ℓ : Fin T → Fin M) (z : Fin T → EuclideanSpace ℝ (Fin d))
    (y : ℝ) (t : Fin T) :
    tokenRow (tokenMixtureMatrix dict R ℓ z y) t =
      if t ∈ R then (if y = 1 then dict.muPos else dict.muNeg) else dict.nu (ℓ t) + z t := by
  ext j; simp [tokenMixtureMatrix_def]

/-- First-phase $n_1$-sample dataset parameterized by Rademacher label draws. -/
noncomputable def tokenMixtureDataset {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) :
    Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ :=
  fun i ↦ (tokenMixtureMatrix dict (relSet i) (ℓ i) (z i) (boolSign (ω i)), boolSign (ω i))

/-- Definitional unfolding of `tokenMixtureDataset`. -/
lemma tokenMixtureDataset_def {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) :
    tokenMixtureDataset dict relSet ℓ z ω = fun i ↦
      (tokenMixtureMatrix dict (relSet i) (ℓ i) (z i) (boolSign (ω i)), boolSign (ω i)) := by rfl

/-- Sample-wise evaluation of `tokenMixtureDataset`. -/
@[simp] lemma tokenMixtureDataset_apply {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) (i : Fin n₁) :
    tokenMixtureDataset dict relSet ℓ z ω i =
      (tokenMixtureMatrix dict (relSet i) (ℓ i) (z i) (boolSign (ω i)), boolSign (ω i)) := by rfl

/-- Every sample in `tokenMixtureDataset` satisfies `IsTokenMixtureExample`. -/
lemma isTokenMixtureExample_tokenMixtureDataset {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ Zmu Znu Z : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d))
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → IsBoundedMixtureNoise dict Zmu Znu Z (z i t))
    (ω : Fin n₁ → Bool) (i : Fin n₁) :
    IsTokenMixtureExample dict (relSet i) ζ Zmu Znu Z
      (tokenMixtureDataset dict relSet ℓ z ω i).1 (tokenMixtureDataset dict relSet ℓ z ω i).2 := by
  rw [isTokenMixtureExample_iff]
  refine ⟨boolSign_dichotomy (ω i), hζ0, hζ1, hcard i, fun t ↦ ⟨fun ht ↦ by simp [ht], fun ht ↦ ?_⟩⟩
  exact ⟨ℓ i t, z i t, hz i t ht, by simp [ht]⟩

/-- Centered relevant-token Rademacher perturbation $\mathbf{p}_1(\omega)$. -/
noncomputable def firstPhaseP1 {n₁ d M : ℕ} (dict : TokenMixtureDictionary d M)
    (ω : Fin n₁ → Bool) : EuclideanSpace ℝ (Fin d) :=
  (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, (boolSign (ω i) / 2) • (dict.muPos + dict.muNeg)

/-- Definitional unfolding of `firstPhaseP1`. -/
lemma firstPhaseP1_def {n₁ d M : ℕ} (dict : TokenMixtureDictionary d M) (ω : Fin n₁ → Bool) :
    firstPhaseP1 dict ω =
      (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, (boolSign (ω i) / 2) • (dict.muPos + dict.muNeg) := by rfl

/-- When $n_1 > 0$, `firstPhaseP1` equals $\frac{1}{n_1} \sum_i y_i \boldsymbol{\mu}_{y_i} -
\frac{1}{2}\mathbf{u}_\star$. -/
lemma firstPhaseP1_eq_avg_sub_half_oracle {n₁ d M : ℕ} (hn₁ : 0 < n₁)
    (dict : TokenMixtureDictionary d M) (ω : Fin n₁ → Bool) :
    firstPhaseP1 dict ω = ((n₁ : ℝ)⁻¹ • ∑ i : Fin n₁,
        boolSign (ω i) • (if boolSign (ω i) = 1 then dict.muPos else dict.muNeg)) -
      (1 / 2 : ℝ) • oracleClassifier dict := by
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn₁).ne'
  have hsig : ∀ i : Fin n₁, boolSign (ω i) • (if boolSign (ω i) = 1 then dict.muPos else
      dict.muNeg) = (1 / 2 : ℝ) • oracleClassifier dict +
      (boolSign (ω i) / 2) • (dict.muPos + dict.muNeg) :=
    fun i ↦ label_smul_signal_eq dict (boolSign_dichotomy (ω i))
  simp_rw [hsig]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn₁_ne, one_smul, add_sub_cancel_left,
    firstPhaseP1_def]

/-- Centered contextual-and-noise Rademacher perturbation $\mathbf{p}_2(\omega)$. -/
noncomputable def firstPhaseP2 {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ζ : ℝ) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁,
    boolSign (ω i) • (((1 - ζ) * (T : ℝ))⁻¹ • ∑ t ∈ (relSet i)ᶜ, (dict.nu (ℓ i t) + z i t))

/-- Definitional unfolding of `firstPhaseP2`. -/
lemma firstPhaseP2_def {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ζ : ℝ) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) :
    firstPhaseP2 dict relSet ζ ℓ z ω = (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁,
      boolSign (ω i) • (((1 - ζ) * (T : ℝ))⁻¹ • ∑ t ∈ (relSet i)ᶜ, (dict.nu (ℓ i t) + z i t)) := by
  rfl

/-- Combined first-phase perturbation $\mathbf{p}(\omega) = \frac{\zeta}{2}\mathbf{p}_1(\omega) +
\frac{1 - \zeta}{2}\mathbf{p}_2(\omega)$ at step size $\alpha_h$. -/
noncomputable def firstPhasePerturb {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ζ : ℝ) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (ζ / 2) • firstPhaseP1 dict ω + ((1 - ζ) / 2) • firstPhaseP2 dict relSet ζ ℓ z ω

/-- Definitional unfolding of `firstPhasePerturb`. -/
lemma firstPhasePerturb_def {n₁ T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Fin n₁ → Finset (Fin T)) (ζ : ℝ) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) :
    firstPhasePerturb dict relSet ζ ℓ z ω =
      (ζ / 2) • firstPhaseP1 dict ω + ((1 - ζ) / 2) • firstPhaseP2 dict relSet ζ ℓ z ω := by rfl

private lemma dm1_weighted_sum_decomp {n₁ d M : ℕ} (hn₁ : 0 < n₁) {T : ℕ} (hT : 0 < T)
    (dict : TokenMixtureDictionary d M) {ζ : ℝ} (hζ1 : ζ < 1) (αh : ℝ)
    (y : Fin n₁ → ℝ) (irrelSum : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    (αh / (2 * (n₁ : ℝ) * (T : ℝ))) • ∑ i : Fin n₁, ((ζ * (T : ℝ)) • ((1 / 2 : ℝ) •
        oracleClassifier dict + (y i / 2) • (dict.muPos + dict.muNeg)) + y i • irrelSum i) =
      (αh * ζ / 4) • oracleClassifier dict + (αh * ζ / 2) • ((n₁ : ℝ)⁻¹ • ∑ i : Fin n₁,
        (y i / 2) • (dict.muPos + dict.muNeg)) + (αh * (1 - ζ) / 2) • ((n₁ : ℝ)⁻¹ •
        ∑ i : Fin n₁, y i • (((1 - ζ) * (T : ℝ))⁻¹ • irrelSum i)) := by
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn₁).ne'
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have h1ζ_ne : 1 - ζ ≠ 0 := by linarith
  ext j
  have hconst : (αh * ζ / 4) * (oracleClassifier dict).ofLp j =
      ∑ _i : Fin n₁, ((αh * ζ / 4) * (oracleClassifier dict).ofLp j) / (n₁ : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn₁_ne]
  simp only [PiLp.add_apply, PiLp.smul_apply, ofLp_sum, smul_eq_mul]
  rw [hconst]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn₁_ne, hT_ne, h1ζ_ne]; ring

private lemma label_smul_sum_split {T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (R : Finset (Fin T)) {ζ y : ℝ} (hy : y = 1 ∨ y = -1) (hcard : (R.card : ℝ) = ζ * (T : ℝ))
    (X : Matrix (Fin T) (Fin d) ℝ)
    (htok : ∀ t ∈ R, tokenRow X t = if y = 1 then dict.muPos else dict.muNeg) :
    y • ∑ t : Fin T, tokenRow X t = (ζ * (T : ℝ)) • ((1 / 2 : ℝ) • oracleClassifier dict +
        (y / 2) • (dict.muPos + dict.muNeg)) + y • ∑ t ∈ Rᶜ, tokenRow X t := by
  rw [← Finset.sum_add_sum_compl R, smul_add]; congr 1
  trans y • ∑ _t ∈ R, (if y = 1 then dict.muPos else dict.muNeg)
  · congr 1; exact Finset.sum_congr rfl htok
  · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_comm,
      label_smul_signal_eq dict hy]

/-- Deterministic decomposition of `firstPhaseStep` for any dataset $S_1$ of DM1 realizations:
at step size $\alpha_h$, the signal term is $\frac{\alpha_h \zeta}{4} \mathbf{u}_\star$. -/
theorem tokenRow_projU_firstPhaseStep_dm1 {n₁ H T d M : ℕ} (hn₁ : 0 < n₁) (hH : 0 < H)
    (hT : 0 < T) {dict : TokenMixtureDictionary d M} {relSet : Fin n₁ → Finset (Fin T)}
    {ζ Zmu Znu Z : ℝ} {S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ}
    (hS₁ : ∀ i : Fin n₁, IsTokenMixtureExample dict (relSet i) ζ Zmu Znu Z (S₁ i).1 (S₁ i).2)
    (αh : ℝ) (h : Fin H) (τ : Fin T) :
    tokenRow (projU (firstPhaseStep S₁ αh h)) τ = (αh * ζ / 4) • oracleClassifier dict +
      (αh * ζ / 2) • ((n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, ((S₁ i).2 / 2) • (dict.muPos + dict.muNeg)) +
      (αh * (1 - ζ) / 2) • ((n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, (S₁ i).2 •
        (((1 - ζ) * (T : ℝ))⁻¹ • ∑ t ∈ (relSet i)ᶜ, tokenRow (S₁ i).1 t)) := by
  have hζ1 : ζ < 1 := (isTokenMixtureExample_iff.mp (hS₁ ⟨0, hn₁⟩)).2.2.1
  rw [tokenRow_projU_firstPhaseStep hH hT]
  have hsplit : ∀ i : Fin n₁, (S₁ i).2 • ∑ t : Fin T, tokenRow (S₁ i).1 t =
      (ζ * (T : ℝ)) • ((1 / 2 : ℝ) • oracleClassifier dict +
        ((S₁ i).2 / 2) • (dict.muPos + dict.muNeg)) +
      (S₁ i).2 • ∑ t ∈ (relSet i)ᶜ, tokenRow (S₁ i).1 t := fun i ↦ by
    rcases isTokenMixtureExample_iff.mp (hS₁ i) with ⟨hy, _, _, hcard, htok⟩
    exact label_smul_sum_split dict (relSet i) hy hcard (S₁ i).1 fun t ht ↦ (htok t).1 ht
  simp_rw [hsplit]; exact dm1_weighted_sum_decomp hn₁ hT dict hζ1 αh (fun i ↦ (S₁ i).2) _

/-- Exact identity for `firstPhaseStep` on `tokenMixtureDataset` at step size $\alpha_h$: rows equal
$\alpha_h (\frac{\zeta}{4}\mathbf{u}_\star + \mathbf{p}(\omega))$. -/
theorem firstPhaseStep_tokenMixture_eq {n₁ H T d M : ℕ} (hn₁ : 0 < n₁) (hH : 0 < H) (hT : 0 < T)
    (dict : TokenMixtureDictionary d M) (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) (ω : Fin n₁ → Bool) (αh : ℝ) (h : Fin H) :
    firstPhaseStep (tokenMixtureDataset dict relSet ℓ z ω) αh h =
      firstPhaseInitHead T dict (ζ / 2) αh (firstPhasePerturb dict relSet ζ ℓ z ω) := by
  rw [firstPhaseStep_eq hH hT, firstPhaseInitHead_def]; congr 1; ext τ j
  have hsplit : ∀ i : Fin n₁, boolSign (ω i) • ∑ t : Fin T,
        tokenRow (tokenMixtureMatrix dict (relSet i) (ℓ i) (z i) (boolSign (ω i))) t =
      (ζ * (T : ℝ)) • ((1 / 2 : ℝ) • oracleClassifier dict +
        (boolSign (ω i) / 2) • (dict.muPos + dict.muNeg)) +
      boolSign (ω i) • ∑ t ∈ (relSet i)ᶜ, (dict.nu (ℓ i t) + z i t) := fun i ↦ by
    have hs := label_smul_sum_split dict (relSet i) (boolSign_dichotomy (ω i)) (hcard i)
      (tokenMixtureMatrix dict (relSet i) (ℓ i) (z i) (boolSign (ω i))) fun t ht ↦ by simp [ht]
    refine hs.trans (congrArg _ (congrArg _ ?_))
    exact Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_compl.mp ht]
  simp only [Matrix.of_apply, tokenMixtureDataset_apply]; simp_rw [hsplit]
  rw [dm1_weighted_sum_decomp hn₁ hT dict hζ1 αh (fun i ↦ boolSign (ω i)) _]
  simp only [firstPhasePerturb_def, firstPhaseP1_def, firstPhaseP2_def, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Identity for `firstPhaseStep` on `tokenMixtureDataset` at doubled step size $2\alpha_h$. -/
theorem firstPhaseStep_two_mul_tokenMixture_eq {n₁ H T d M : ℕ} (hn₁ : 0 < n₁) (hH : 0 < H)
    (hT : 0 < T) (dict : TokenMixtureDictionary d M) (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ}
    (hζ1 : ζ < 1) (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ))
    (ℓ : Fin n₁ → Fin T → Fin M) (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d))
    (ω : Fin n₁ → Bool) (αh : ℝ) (h : Fin H) :
    firstPhaseStep (tokenMixtureDataset dict relSet ℓ z ω) (2 * αh) h =
      firstPhaseInitHead T dict ζ αh ((2 : ℝ) • firstPhasePerturb dict relSet ζ ℓ z ω) := by
  rw [firstPhaseStep_tokenMixture_eq hn₁ hH hT dict relSet hζ1 hcard ℓ z ω (2 * αh) h]
  ext (⟨τ, j⟩ | ⟨a, b⟩)
  · simp only [firstPhaseInitHead_apply_inl, PiLp.smul_apply, smul_eq_mul]; ring
  · simp

private lemma isSubgaussianVec_rademacher_avg {n₁ d : ℕ} (v : Fin n₁ → EuclideanSpace ℝ (Fin d))
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i : Fin n₁, ‖v i‖ ≤ B) :
    IsSubgaussianVec (fun ω : Fin n₁ → Bool ↦ (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, boolSign (ω i) • v i)
      (Real.toNNReal (B / Real.sqrt n₁) ^ 2) (rademacherProductMeasure (Fin n₁)) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · simp only [Nat.cast_zero, inv_zero, zero_smul, Real.sqrt_zero, div_zero, Real.toNNReal_zero,
      zero_pow (by decide : 2 ≠ 0)]; exact IsSubgaussianVec.fun_zero
  · have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
    rw [isSubgaussianVec_iff_forall_norm_le_one]; intro u hu
    obtain ⟨hindep, hint, hmean⟩ := rademacher_boolSign_properties (J := Fin n₁)
    let c₀ : ℝ≥0 := Real.toNNReal (B / (n₁ : ℝ)) ^ 2
    have hY : ∀ i ∈ (Finset.univ : Finset (Fin n₁)), HasSubgaussianMGF
        (fun ω ↦ ((n₁ : ℝ)⁻¹ * ⟪u, v i⟫_ℝ) * boolSign (ω i)) c₀
        (rademacherProductMeasure (Fin n₁)) := fun i _ ↦ by
      have hrad : HasSubgaussianMGF (fun ω : Fin n₁ → Bool ↦ boolSign (ω i)) 1
          (rademacherProductMeasure (Fin n₁)) :=
        hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero (hint i).aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ by simp) (hmean i)
      let a : ℝ := (n₁ : ℝ)⁻¹ * ⟪u, v i⟫_ℝ
      have ha_le : |a| ≤ B / (n₁ : ℝ) := by
        dsimp only [a]; rw [abs_mul, abs_inv, abs_of_pos hn₁_pos, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn₁_pos.le)
        exact (Real.norm_eq_abs _).symm.trans_le ((norm_inner_le_norm u (v i)).trans
          ((mul_le_mul hu (hv i) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)))
      refine (hrad.const_mul a).mono ?_; change NNReal.mk (a ^ 2) (sq_nonneg a) * 1 ≤ c₀
      rw [← NNReal.coe_le_coe]; push_cast [c₀, Real.coe_toNNReal _ (div_nonneg hB hn₁_pos.le)]
      rw [mul_one, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg a) ha_le 2
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun
      (hindep.comp (fun i x ↦ ((n₁ : ℝ)⁻¹ * ⟪u, v i⟫_ℝ) * x)
        fun _ ↦ measurable_const.mul measurable_id) hY
    have hproxy : (∑ _i : Fin n₁, c₀) = Real.toNNReal (B / Real.sqrt n₁) ^ 2 := by
      apply NNReal.coe_injective
      simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast [Real.coe_toNNReal _ (div_nonneg hB hn₁_pos.le),
        Real.coe_toNNReal _ (div_nonneg hB (Real.sqrt_nonneg _))]
      rw [div_pow, div_pow, Real.sq_sqrt hn₁_pos.le]; field_simp [hn₁_pos.ne']
    rw [hproxy] at hsum; refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [real_inner_smul_right, inner_sum, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_half_muPos_add_muNeg_le {d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    0 ≤ S ∧ ‖(1 / 2 : ℝ) • (dict.muPos + dict.muNeg)‖ ≤ S := by
  rcases TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict with
    ⟨hS, hpos, hneg, _, horth, _, _, _⟩
  have hsq : ‖(1 / 2 : ℝ) • (dict.muPos + dict.muNeg)‖ ^ 2 ≤ S ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real, hpos, hneg,
      horth]; nlinarith [sq_nonneg S]
  refine ⟨hS.le, ?_⟩
  have hnn : 0 ≤ ‖(1 / 2 : ℝ) • (dict.muPos + dict.muNeg)‖ + S := by positivity
  nlinarith [mul_nonneg hnn (sub_nonneg.mpr hsq)]

private lemma norm_irrel_avg_le {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {R : Finset (Fin T)} {ζ : ℝ} (hζ1 : ζ < 1)
    (hcard : (R.card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin T → Fin M)
    (z : Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hz : ∀ t : Fin T, t ∉ R → ‖z t‖ ≤ Z) :
    ‖((1 - ζ) * (T : ℝ))⁻¹ • ∑ t ∈ Rᶜ, (dict.nu (ℓ t) + z t)‖ ≤ S + Z := by
  rcases TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict with ⟨_, _, _, hnu, _⟩
  have hpos : 0 < (1 - ζ) * (T : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr hT)
  have htot := Finset.card_add_card_compl R; rw [Fintype.card_fin] at htot
  have hcompl : (Rᶜ.card : ℝ) = (1 - ζ) * (T : ℝ) := by
    linarith [show (R.card : ℝ) + (Rᶜ.card : ℝ) = (T : ℝ) by exact_mod_cast htot]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ S + Z) fun t ht ↦ (norm_add_le _ _).trans
      (add_le_add (hnu (ℓ t)).le (hz t (Finset.mem_compl.mp ht)))))
    (inv_nonneg.mpr hpos.le)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, hcompl, inv_mul_cancel_left₀ hpos.ne']

private lemma rademacher_tail_le_of_subgaussian {n₁ d : ℕ} (hn₁ : 0 < n₁)
    {f : (Fin n₁ → Bool) → EuclideanSpace ℝ (Fin d)} {A δ : ℝ} (hA : 0 ≤ A)
    (hf : IsSubgaussianVec f (Real.toNNReal (A / Real.sqrt n₁) ^ 2)
      (rademacherProductMeasure (Fin n₁))) (hδ : δ ∈ Set.Ioo 0 1) :
    rademacherProductMeasure (Fin n₁)
      {ω | 4 * A * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁)) < ‖f ω‖} ≤
      ENNReal.ofReal δ := by
  have hsqrt : 0 < Real.sqrt n₁ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₁)
  have hlog : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le
  have hfac : 4 * (Real.toNNReal (A / Real.sqrt n₁) : ℝ) *
      (Real.sqrt d + Real.sqrt (Real.log (1 / δ))) =
      4 * A * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁)) := by
    rw [Real.coe_toNNReal _ (div_nonneg hA hsqrt.le), Real.sqrt_div (Nat.cast_nonneg d),
      Real.sqrt_div hlog]; field_simp [hsqrt.ne']
  have ht := subgaussianVec_norm_tail_le (rademacherProductMeasure (Fin n₁)) hf hδ
  rwa [hfac] at ht

private lemma rademacher_prob_le_of_subgaussian {n₁ d : ℕ} (hn₁ : 0 < n₁)
    {f : (Fin n₁ → Bool) → EuclideanSpace ℝ (Fin d)} {A δ : ℝ} (hA : 0 ≤ A)
    (hf : IsSubgaussianVec f (Real.toNNReal (A / Real.sqrt n₁) ^ 2)
      (rademacherProductMeasure (Fin n₁))) (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin n₁)
      {ω | ‖f ω‖ ≤ 4 * A * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁))} := by
  refine prob_ge_one_sub_of_compl hδ.1.le ?_
  convert rademacher_tail_le_of_subgaussian hn₁ hA hf hδ using 2; ext ω; simp [not_le]

/-- `firstPhaseP1` is sub-Gaussian with parameter $S / \sqrt{n_1}$ under equal-energy orthogonal
patterns. -/
theorem isSubgaussianVec_firstPhaseP1 {n₁ d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    IsSubgaussianVec (firstPhaseP1 dict)
      (Real.toNNReal (S / Real.sqrt n₁) ^ 2) (rademacherProductMeasure (Fin n₁)) := by
  obtain ⟨hS, hnorm⟩ := norm_half_muPos_add_muNeg_le hdict
  refine (isSubgaussianVec_rademacher_avg (fun _ ↦ (1 / 2 : ℝ) • (dict.muPos + dict.muNeg)) hS
    (fun _ ↦ hnorm)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [firstPhaseP1_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; congr 1; ring

/-- `firstPhaseP2` is sub-Gaussian with parameter $(S + Z) / \sqrt{n_1}$. -/
theorem isSubgaussianVec_firstPhaseP2 {n₁ T d M : ℕ} (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → ‖z i t‖ ≤ Z) :
    IsSubgaussianVec (firstPhaseP2 dict relSet ζ ℓ z)
      (Real.toNNReal ((S + Z) / Real.sqrt n₁) ^ 2) (rademacherProductMeasure (Fin n₁)) :=
  isSubgaussianVec_rademacher_avg _ (add_nonneg (norm_half_muPos_add_muNeg_le hdict).1 hZ)
    fun i ↦ norm_irrel_avg_le hT hdict hζ1 (hcard i) (ℓ i) (z i) (hz i)

/-- Joint high-probability concentration of $\mathbf{p}_1$ and $\mathbf{p}_2$ with probability at
least $1 - 2\delta$. -/
theorem firstPhaseP1_P2_norm_bound {n₁ T d M : ℕ} (hn₁ : 0 < n₁) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → ‖z i t‖ ≤ Z) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - 2 * δ) ≤ rademacherProductMeasure (Fin n₁)
      {ω | ‖firstPhaseP1 dict ω‖ ≤
            4 * S * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁)) ∧
           ‖firstPhaseP2 dict relSet ζ ℓ z ω‖ ≤
            4 * (S + Z) * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁))} := by
  have hS : 0 ≤ S := (norm_half_muPos_add_muNeg_le hdict).1
  have h1 := rademacher_tail_le_of_subgaussian hn₁ hS (isSubgaussianVec_firstPhaseP1 hdict) hδ
  have h2 := rademacher_tail_le_of_subgaussian hn₁ (add_nonneg hS hZ)
    (isSubgaussianVec_firstPhaseP2 hT hdict relSet hζ1 hcard ℓ z hZ hz) hδ
  have hi := prob_inter_ge_one_sub_add hδ.1.le hδ.1.le
    (A := {ω | ‖firstPhaseP1 dict ω‖ ≤
      4 * S * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁))})
    (B := {ω | ‖firstPhaseP2 dict relSet ζ ℓ z ω‖ ≤
      4 * (S + Z) * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁))})
    (by convert h1 using 2; ext ω; simp [not_le]) (by convert h2 using 2; ext ω; simp [not_le])
  rwa [← two_mul] at hi

/-- `2 • firstPhasePerturb` is sub-Gaussian with parameter $(2 S + Z) / \sqrt{n_1}$. -/
theorem isSubgaussianVec_two_smul_firstPhasePerturb {n₁ T d M : ℕ} (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → ‖z i t‖ ≤ Z) :
    IsSubgaussianVec (fun ω ↦ (2 : ℝ) • firstPhasePerturb dict relSet ζ ℓ z ω)
      (Real.toNNReal ((2 * S + Z) / Real.sqrt n₁) ^ 2) (rademacherProductMeasure (Fin n₁)) := by
  obtain ⟨hS, hmu⟩ := norm_half_muPos_add_muNeg_le hdict
  let w : Fin n₁ → EuclideanSpace ℝ (Fin d) := fun i ↦
    ((1 - ζ) * (T : ℝ))⁻¹ • ∑ t ∈ (relSet i)ᶜ, (dict.nu (ℓ i t) + z i t)
  let v : Fin n₁ → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (ζ / 2) • (dict.muPos + dict.muNeg) + (1 - ζ) • w i
  have hv_norm : ∀ i : Fin n₁, ‖v i‖ ≤ 2 * S + Z := fun i ↦ by
    have hmu' : ‖(ζ / 2) • (dict.muPos + dict.muNeg)‖ ≤ ζ * S := by
      rw [show (ζ / 2 : ℝ) • (dict.muPos + dict.muNeg) =
          ζ • ((1 / 2 : ℝ) • (dict.muPos + dict.muNeg)) by rw [smul_smul]; congr 1; ring,
        norm_smul, Real.norm_of_nonneg hζ0.le]
      exact mul_le_mul_of_nonneg_left hmu hζ0.le
    have hnu : ‖(1 - ζ) • w i‖ ≤ (1 - ζ) * (S + Z) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (norm_irrel_avg_le hT hdict hζ1 (hcard i) (ℓ i) (z i) (hz i)) (by linarith)
    exact ((norm_add_le _ _).trans (add_le_add hmu' hnu)).trans (by nlinarith)
  refine (isSubgaussianVec_rademacher_avg v (by linarith) hv_norm).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hw : firstPhaseP2 dict relSet ζ ℓ z ω = (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, boolSign (ω i) • w i :=
    firstPhaseP2_def dict relSet ζ ℓ z ω
  dsimp only; ext j; rw [firstPhasePerturb_def, firstPhaseP1_def, hw]
  simp only [v, PiLp.add_apply, PiLp.smul_apply, ofLp_sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `firstPhasePerturb` is sub-Gaussian with parameter $(2 S + Z) / \sqrt{n_1}$. -/
theorem isSubgaussianVec_firstPhasePerturb {n₁ T d M : ℕ} (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → ‖z i t‖ ≤ Z) :
    IsSubgaussianVec (firstPhasePerturb dict relSet ζ ℓ z)
      (Real.toNNReal ((2 * S + Z) / Real.sqrt n₁) ^ 2) (rademacherProductMeasure (Fin n₁)) := by
  have hsmul := (isSubgaussianVec_two_smul_firstPhasePerturb hT hdict relSet hζ0 hζ1 hcard ℓ z hZ
    hz).const_smul (1 / 2 : ℝ)
  have hhalf : ‖(1 / 2 : ℝ)‖₊ ^ 2 ≤ (1 : ℝ≥0) := by rw [← NNReal.coe_le_coe]; norm_num
  have hle := mul_le_mul_of_nonneg_right hhalf
    (zero_le : (0 : ℝ≥0) ≤ Real.toNNReal ((2 * S + Z) / Real.sqrt n₁) ^ 2)
  rw [one_mul] at hle
  exact (hsmul.mono hle).congr (Filter.Eventually.of_forall fun _ ↦ by simp [smul_smul])

/-- Repaired first-phase concentration at step size $\alpha_h$ (signal coefficient $\zeta/4$). -/
theorem firstPhase_bound_step {n₁ H T d M : ℕ} (hn₁ : 0 < n₁) (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → ‖z i t‖ ≤ Z) (αh : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) :
    (∀ (ω : Fin n₁ → Bool) (h : Fin H),
      firstPhaseStep (tokenMixtureDataset dict relSet ℓ z ω) αh h =
        firstPhaseInitHead T dict (ζ / 2) αh (firstPhasePerturb dict relSet ζ ℓ z ω)) ∧
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin n₁)
      {ω | ‖firstPhasePerturb dict relSet ζ ℓ z ω‖ ≤
          4 * (2 * S + Z) * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁))} :=
  ⟨fun ω h ↦ firstPhaseStep_tokenMixture_eq hn₁ hH hT dict relSet hζ1 hcard ℓ z ω αh h,
   rademacher_prob_le_of_subgaussian hn₁ (by linarith [(norm_half_muPos_add_muNeg_le hdict).1])
     (isSubgaussianVec_firstPhasePerturb hT hdict relSet hζ0 hζ1 hcard ℓ z hZ hz) hδ⟩

/-- Repaired first-phase concentration at doubled step size $2\alpha_h$ (signal coefficient
$\zeta/2$). -/
theorem firstPhase_bound_two_mul_step {n₁ H T d M : ℕ} (hn₁ : 0 < n₁) (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (relSet : Fin n₁ → Finset (Fin T)) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hcard : ∀ i : Fin n₁, ((relSet i).card : ℝ) = ζ * (T : ℝ)) (ℓ : Fin n₁ → Fin T → Fin M)
    (z : Fin n₁ → Fin T → EuclideanSpace ℝ (Fin d)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ (i : Fin n₁) (t : Fin T), t ∉ relSet i → ‖z i t‖ ≤ Z) (αh : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) :
    (∀ (ω : Fin n₁ → Bool) (h : Fin H),
      firstPhaseStep (tokenMixtureDataset dict relSet ℓ z ω) (2 * αh) h =
        firstPhaseInitHead T dict ζ αh ((2 : ℝ) • firstPhasePerturb dict relSet ζ ℓ z ω)) ∧
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin n₁)
      {ω | ‖(2 : ℝ) • firstPhasePerturb dict relSet ζ ℓ z ω‖ ≤
          4 * (2 * S + Z) * (Real.sqrt ((d : ℝ) / n₁) + Real.sqrt (Real.log (1 / δ) / n₁))} :=
  ⟨fun ω h ↦ firstPhaseStep_two_mul_tokenMixture_eq hn₁ hH hT dict relSet hζ1 hcard ℓ z ω αh h,
   rademacher_prob_le_of_subgaussian hn₁ (by linarith [(norm_half_muPos_add_muNeg_le hdict).1])
     (isSubgaussianVec_two_smul_firstPhasePerturb hT hdict relSet hζ0 hζ1 hcard ℓ z hZ hz) hδ⟩

private noncomputable def ceDict : TokenMixtureDictionary 3 1 where
  muPos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  muNeg := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  nu := fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Genuine DM1 counterexample to the unadjusted $(1/2)\mathbf{u}_\star$ signal coefficient at
step size $\alpha_h = 1$ ($d = 3, M = 1, T = 2, H = 1, \zeta = 1/2, S = 1, Z = 0$). -/
theorem firstPhase_unadjusted_false :
    ∃ (dict : TokenMixtureDictionary 3 1), dict.IsOrthogonalEqualEnergy 1 ∧
      (∀ (n₁ : ℕ), 0 < n₁ →
        let ds := tokenMixtureDataset dict (fun _ : Fin n₁ ↦ ({0} : Finset (Fin 2)))
          (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (∀ (ω : Fin n₁ → Bool) (i : Fin n₁),
          IsTokenMixtureExample dict {0} (1 / 2) 0 0 0 (ds ω i).1 (ds ω i).2) ∧
        (∀ (ω : Fin n₁ → Bool) (p : EuclideanSpace ℝ (Fin 3)),
          firstPhaseStep (ds ω) 1 (0 : Fin 1) = firstPhaseInitHead 2 dict (1 / 2) 1 p →
          ⟪p, oracleClassifier dict⟫_ℝ = -1 / 4 ∧ 1 / (4 * Real.sqrt 2) ≤ ‖p‖)) ∧
      (∀ C : ℝ, 0 < C → ∃ n₁ : ℕ, 0 < n₁ ∧
        let ds := tokenMixtureDataset dict (fun _ : Fin n₁ ↦ ({0} : Finset (Fin 2)))
          (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        rademacherProductMeasure (Fin n₁) {ω | ∃ p : EuclideanSpace ℝ (Fin 3),
          firstPhaseStep (ds ω) 1 (0 : Fin 1) = firstPhaseInitHead 2 dict (1 / 2) 1 p ∧
          ‖p‖ ≤ C * (2 * 1 + 0) * (Real.sqrt ((3 : ℝ) / n₁) +
            Real.sqrt (Real.log (1 / (1 / 2 : ℝ)) / n₁))} = 0 ∧
        0 < ENNReal.ofReal (1 - (1 / 2 : ℝ))) := by
  have hce : ceDict.IsOrthogonalEqualEnergy 1 := by
    rw [TokenMixtureDictionary.isOrthogonalEqualEnergy_iff]
    refine ⟨zero_lt_one, by simp [ceDict], by simp [ceDict], fun _ ↦ by simp [ceDict],
      ?_, ?_, ?_, fun ℓ ℓ' hne ↦ absurd (Subsingleton.elim ℓ ℓ') hne⟩ <;>
      simp [ceDict, EuclideanSpace.inner_single_right]
  have hor : (oracleClassifier ceDict).ofLp 0 = 1 ∧ (oracleClassifier ceDict).ofLp 1 = -1 ∧
      (oracleClassifier ceDict).ofLp 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [oracleClassifier_apply, ceDict]
  have hdet : ∀ (n₁ : ℕ), 0 < n₁ → ∀ (ω : Fin n₁ → Bool) (p : EuclideanSpace ℝ (Fin 3)),
      firstPhaseStep (tokenMixtureDataset ceDict (fun _ ↦ {0}) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ω) 1
        (0 : Fin 1) = firstPhaseInitHead 2 ceDict (1 / 2) 1 p →
      ⟪p, oracleClassifier ceDict⟫_ℝ = -1 / 4 ∧ 1 / (4 * Real.sqrt 2) ≤ ‖p‖ := by
    intro n₁ hn₁ ω p hp
    have hstep := firstPhaseStep_tokenMixture_eq hn₁ zero_lt_one (by decide : 0 < 2) ceDict
      (fun _ ↦ {0}) (by norm_num : (1 / 2 : ℝ) < 1) (fun _ ↦ by norm_num) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) ω 1 (0 : Fin 1)
    rw [hp] at hstep
    have heq0 := congrArg (fun v : SingleHeadSpace 2 3 ↦ v.ofLp (Sum.inl (0, 0))) hstep
    have heq1 := congrArg (fun v : SingleHeadSpace 2 3 ↦ v.ofLp (Sum.inl (0, 1))) hstep
    simp only [firstPhaseInitHead_apply_inl, one_mul, hor.1, hor.2.1] at heq0 heq1
    have hp_eq : (firstPhasePerturb ceDict (fun _ : Fin n₁ ↦ ({0} : Finset (Fin 2))) (1 / 2)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) ω).ofLp 0 =
        (firstPhasePerturb ceDict (fun _ : Fin n₁ ↦ ({0} : Finset (Fin 2))) (1 / 2)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) ω).ofLp 1 := by
      simp [firstPhasePerturb_def, firstPhaseP1_def, firstPhaseP2_def, ceDict, PiLp.add_apply,
        PiLp.smul_apply, ofLp_sum]
    have hinner : ⟪p, oracleClassifier ceDict⟫_ℝ = -1 / 4 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, hor.1, hor.2.1, hor.2.2]; linarith
    have hsq : (1 / (4 * Real.sqrt 2)) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (p.ofLp 0 + p.ofLp 1), sq_nonneg (p.ofLp 2)]
    refine ⟨hinner, ?_⟩
    have : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 2) := by positivity
    nlinarith [sq_nonneg (‖p‖ + 1 / (4 * Real.sqrt 2)), norm_nonneg p]
  refine ⟨ceDict, hce, fun n₁ hn₁ ↦ ⟨fun ω i ↦ ?_, hdet n₁ hn₁⟩, ?_⟩
  · refine isTokenMixtureExample_tokenMixtureDataset ceDict (fun _ ↦ {0}) (by norm_num)
      (by norm_num) (fun _ ↦ by norm_num) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ ?_) ω i
    simp [isBoundedMixtureNoise_iff]
  · intro C hC
    let M : ℝ := 8 * Real.sqrt 2 * C * (Real.sqrt 3 + Real.sqrt (Real.log 2)) + 1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hM_pos : 0 < M := by positivity
    let n₁ : ℕ := Nat.ceil (M ^ 2) + 1
    refine ⟨n₁, Nat.succ_pos _, ?_, ENNReal.ofReal_pos.mpr (by norm_num)⟩
    have hsqrt_gt : M < Real.sqrt n₁ := by
      rw [← Real.sqrt_sq hM_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg M)
        (by dsimp only [n₁]; push_cast; linarith [Nat.le_ceil (M ^ 2)])
    have hsqrt_pos : 0 < Real.sqrt n₁ := hM_pos.trans hsqrt_gt
    have hsmall : C * (2 * 1 + 0) * (Real.sqrt ((3 : ℝ) / n₁) +
        Real.sqrt (Real.log (1 / (1 / 2 : ℝ)) / n₁)) < 1 / (4 * Real.sqrt 2) := by
      have hrw : C * (2 * 1 + 0) *
          (Real.sqrt 3 / Real.sqrt n₁ + Real.sqrt (Real.log 2) / Real.sqrt n₁) =
          (2 * C * (Real.sqrt 3 + Real.sqrt (Real.log 2))) / Real.sqrt n₁ := by
        field_simp [hsqrt_pos.ne']; ring
      rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_div hlog2,
        hrw, div_lt_div_iff₀ hsqrt_pos (by positivity)]
      dsimp only [M] at hsqrt_gt; linarith
    have hempty : {ω : Fin n₁ → Bool | ∃ p : EuclideanSpace ℝ (Fin 3),
        firstPhaseStep (tokenMixtureDataset ceDict (fun _ ↦ {0}) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ω) 1
          (0 : Fin 1) = firstPhaseInitHead 2 ceDict (1 / 2) 1 p ∧
        ‖p‖ ≤ C * (2 * 1 + 0) * (Real.sqrt ((3 : ℝ) / n₁) +
          Real.sqrt (Real.log (1 / (1 / 2 : ℝ)) / n₁))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp, hle⟩; linarith [(hdet n₁ (Nat.succ_pos _) ω p hp).2]
    rw [hempty, measure_empty]

end Papers.arxiv_2310_12680

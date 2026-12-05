module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2303_02826.Defs
import TauCeti.Probability.Independence.InfinitePi

/-!
# Periodic Shiryaev Posterior Recursion, Exact Optimality, and Constrained Reductions

Bayesian posterior probability recursion for quickest change detection in independent and
periodically identically distributed (i.p.i.d.) processes under a geometric change-point prior,
equivalence between Bayesian detection risk and the periodic POMDP cost functional, dynamic
programming optimality of periodic-threshold stopping rules, and Lagrangian-to-constrained
reduction lemmas under standard Lean axioms.

## Main declarations

* `shiryaevPriorStep`, `shiryaevBeliefStep`, `shiryaevBelief`, `stronglyAdapted_shiryaevBelief`,
  `shiryaevBeliefFromLLR`, `shiryaevBelief_eq_shiryaevBeliefFromLLR`,
  `continuous_shiryaevBeliefFromLLR`, `monotone_shiryaevBeliefFromLLR`.
* `jointChangePointLaw_le_eq_setLIntegral_shiryaevBelief`, `bayesianShiryaevRisk`,
  `jointChangePointLaw_gt_eq_setLIntegral_one_sub_shiryaevBelief`, `shiryaevPOMDPRisk`,
  `bayesianShiryaevRisk_eq_shiryaevPOMDPRisk`, `periodicShiryaevStoppingTime`,
  `isObsStoppingTime_periodicShiryaevStoppingTime`, `bellmanExpectOp`, `bellmanOp`,
  `exists_periodicThresholds_optimal`, `optimal_constrained_of_optimal_relaxed`,
  `tendsto_falseAlarmProb_zero_of_optimal_relaxed`,
  `tendsto_toReal_falseAlarmProb_zero_of_optimal_relaxed`.

## Source correspondence & errata

* `arXiv:2303.02826v1`, Section 2.2.1 (`main.tex:224-270`, Theorem 2.2) and Section 2.2.3
  (`main.tex:318-375`, Lemmas 2.4–2.5). Source discrepancies: None.
-/
@[expose] public section
namespace Papers.arxiv_2303_02826
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Shiryaev posterior belief recursion and monotone LLR representation -/
section BeliefRecursion
/-- One-step geometric prior transition `p ↦ p + (1 - p) * ρ`. -/
def shiryaevPriorStep (ρ p : ℝ) : ℝ := p + (1 - p) * ρ
/-- Definitional unfolding of `shiryaevPriorStep`. -/
theorem shiryaevPriorStep_def (ρ p : ℝ) : shiryaevPriorStep ρ p = p + (1 - p) * ρ := rfl
/-- Evaluation of `shiryaevPriorStep`. -/
@[simp, grind =]
theorem shiryaevPriorStep_eq (ρ p : ℝ) : shiryaevPriorStep ρ p = p + (1 - p) * ρ := rfl
/-- When `ρ ∈ [0, 1]` and `p ∈ [0, 1]`, `shiryaevPriorStep ρ p ∈ [0, 1]`. -/
theorem shiryaevPriorStep_mem_Icc {ρ p : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    shiryaevPriorStep ρ p ∈ Icc (0 : ℝ) 1 :=
  ⟨by simp; nlinarith [hp.1, hp.2], by simp; nlinarith [hp.1, hp.2]⟩
/-- When `0 < ρ ≤ 1` and `0 ≤ p`, `shiryaevPriorStep ρ p > 0`. -/
theorem shiryaevPriorStep_pos {ρ p : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) :
    0 < shiryaevPriorStep ρ p := by simp; nlinarith
/-- Monotonicity of `p ↦ shiryaevPriorStep ρ p` when `ρ ≤ 1`. -/
theorem monotone_shiryaevPriorStep {ρ : ℝ} (hρ₁ : ρ ≤ 1) : Monotone (shiryaevPriorStep ρ) :=
  fun _ _ _ ↦ by simp; nlinarith
/-- Continuity of `p ↦ shiryaevPriorStep ρ p`. -/
theorem continuous_shiryaevPriorStep (ρ : ℝ) : Continuous (shiryaevPriorStep ρ) := by
  unfold shiryaevPriorStep; fun_prop
/-- One-step Bayes posterior update map `(fVal, gVal, ρ, p) ↦ p' g / (p' g + (1 - p') f)`. -/
noncomputable def shiryaevBeliefStep (fVal gVal ρ p : ℝ) : ℝ := (shiryaevPriorStep ρ p * gVal) /
    (shiryaevPriorStep ρ p * gVal + (1 - shiryaevPriorStep ρ p) * fVal)
/-- Definitional unfolding of `shiryaevBeliefStep`. -/
theorem shiryaevBeliefStep_def (fVal gVal ρ p : ℝ) : shiryaevBeliefStep fVal gVal ρ p =
    (shiryaevPriorStep ρ p * gVal) / (shiryaevPriorStep ρ p * gVal + (1 - shiryaevPriorStep ρ p) *
    fVal) := rfl
/-- When `0 < ρ < 1`, `p ∈ [0, 1]`, `0 ≤ fVal`, and `0 ≤ gVal`, `shiryaevBeliefStep ∈ [0, 1]`. -/
theorem shiryaevBeliefStep_mem_Icc {fVal gVal ρ p : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hp : p ∈ Icc (0
    : ℝ) 1) (hf : 0 ≤ fVal) (hg : 0 ≤ gVal) : shiryaevBeliefStep fVal gVal ρ p ∈ Icc (0 : ℝ) 1 :=
    by
  have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hp
  have h1 := mul_nonneg hp'.1 hg; have h2 := mul_nonneg (sub_nonneg.mpr hp'.2) hf
  rw [shiryaevBeliefStep_def]; refine ⟨div_nonneg h1 (add_nonneg h1 h2), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with h0 | hd
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hd).mpr (le_add_of_nonneg_right h2)
/-- Strict positivity of the denominator of `shiryaevBeliefStep` for positive densities. -/
theorem shiryaevBeliefStep_denom_pos {fVal gVal ρ p : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hp : p ∈ Icc
    (0 : ℝ) 1) (hf : 0 < fVal) (hg : 0 < gVal) : 0 < shiryaevPriorStep ρ p * gVal + (1 -
    shiryaevPriorStep ρ p) * fVal := by
  have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hp
  linarith [mul_pos (shiryaevPriorStep_pos hρ₀ hρ₁.le hp.1) hg, mul_nonneg (sub_nonneg.mpr hp'.2)
    hf.le]
/-- Recursive Shiryaev posterior belief process `p_n` for periodic densities `f, g` and `ρ`. -/
noncomputable def shiryaevBelief {T : ℕ} [NeZero T] {𝒳 : Type*} (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) : ℕ →
    (ℕ → 𝒳) → ℝ
  | 0, _ => 0
  | n + 1, ω => shiryaevBeliefStep (f (slotIdx T (n + 1)) (ω (n + 1)))
      (g (slotIdx T (n + 1)) (ω (n + 1))) ρ (shiryaevBelief f g ρ n ω)
/-- Definitional unfolding of `shiryaevBelief`. -/
theorem shiryaevBelief_def {T : ℕ} [NeZero T] {𝒳 : Type*} (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ)
    (n : ℕ) (ω : ℕ → 𝒳) : shiryaevBelief f g ρ n ω = match n with
      | 0 => 0
      | k + 1 => shiryaevBeliefStep (f (slotIdx T (k + 1)) (ω (k + 1)))
          (g (slotIdx T (k + 1)) (ω (k + 1))) ρ (shiryaevBelief f g ρ k ω) := by cases n <;> rfl
/-- Initial value `p_0 = 0` of `shiryaevBelief`. -/
@[simp, grind =]
theorem shiryaevBelief_zero {T : ℕ} [NeZero T] {𝒳 : Type*} (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) (ω : ℕ →
    𝒳) : shiryaevBelief f g ρ 0 ω = 0 := rfl
/-- Recursive update step for `shiryaevBelief` at time `n + 1`. -/
@[simp, grind =]
theorem shiryaevBelief_succ {T : ℕ} [NeZero T] {𝒳 : Type*} (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) (n : ℕ) (ω
    : ℕ → 𝒳) : shiryaevBelief f g ρ (n + 1) ω = shiryaevBeliefStep (f (slotIdx T (n + 1)) (ω (n +
    1))) (g (slotIdx T (n + 1)) (ω (n + 1))) ρ (shiryaevBelief f g ρ n ω) := rfl
/-- The recursive Shiryaev belief `shiryaevBelief f g ρ n ω` lies in `[0, 1]`. -/
theorem shiryaevBelief_mem_Icc {T : ℕ} [NeZero T] {𝒳 : Type*} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ} (hρ₀ :
    0 < ρ) (hρ₁ : ρ < 1) (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x) (n : ℕ) (ω : ℕ → 𝒳) :
    shiryaevBelief f g ρ n ω ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ _ ih => exact shiryaevBeliefStep_mem_Icc hρ₀ hρ₁ ih (hf _ _) (hg _ _)
/-- The Shiryaev belief process `shiryaevBelief f g ρ` is strongly adapted to `obsFiltration 𝒳`. -/
theorem stronglyAdapted_shiryaevBelief {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳] {f g :
    Fin T → 𝒳 → ℝ} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (ρ : ℝ) :
    StronglyAdapted (obsFiltration 𝒳) (shiryaevBelief f g ρ) := by
  intro n; induction n with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hp := (continuous_shiryaevPriorStep ρ).measurable.comp (ih.measurable.mono ((obsFiltration
      𝒳).mono (Nat.le_succ k)) le_rfl)
    have hev := measurable_eval_obsFiltration (𝒳 := 𝒳) (Nat.succ_pos k) le_rfl
    have hnum := hp.mul ((hg (slotIdx T (k + 1))).comp hev)
    exact (hnum.div (hnum.add (((measurable_const (a := (1 : ℝ))).sub hp).mul ((hf (slotIdx T (k +
      1))).comp hev)))).stronglyMeasurable
/-- Recursive Shiryaev posterior belief expressed via the `n`-tuple of log-likelihood ratios. -/
noncomputable def shiryaevBeliefFromLLR (ρ : ℝ) : ∀ n : ℕ, (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, z =>
      let pTil := shiryaevPriorStep ρ (shiryaevBeliefFromLLR ρ n (Fin.init z))
      (pTil * Real.exp (z (Fin.last n))) / (pTil * Real.exp (z (Fin.last n)) + (1 - pTil))
/-- Definitional unfolding of `shiryaevBeliefFromLLR`. -/
theorem shiryaevBeliefFromLLR_def (ρ : ℝ) (n : ℕ) (z : Fin n → ℝ) :
    shiryaevBeliefFromLLR ρ n z = match n, z with
      | 0, _ => 0
      | k + 1, w =>
          let pTil := shiryaevPriorStep ρ (shiryaevBeliefFromLLR ρ k (Fin.init w))
          (pTil * Real.exp (w (Fin.last k))) /
            (pTil * Real.exp (w (Fin.last k)) + (1 - pTil)) := by cases n <;> rfl
/-- Evaluation of `shiryaevBeliefFromLLR` at `n = 0`. -/
@[simp, grind =]
theorem shiryaevBeliefFromLLR_zero (ρ : ℝ) (z : Fin 0 → ℝ) : shiryaevBeliefFromLLR ρ 0 z = 0 := rfl
/-- Evaluation of `shiryaevBeliefFromLLR` at `n + 1`. -/
@[simp, grind =]
theorem shiryaevBeliefFromLLR_succ (ρ : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) : shiryaevBeliefFromLLR ρ
    (n + 1) z =
      let pTil := shiryaevPriorStep ρ (shiryaevBeliefFromLLR ρ n (Fin.init z))
      (pTil * Real.exp (z (Fin.last n))) / (pTil * Real.exp (z (Fin.last n)) + (1 - pTil)) := rfl
private lemma llr_denom_pos {ρ p x : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hp : p ∈ Icc (0 : ℝ) 1) : 0 <
    shiryaevPriorStep ρ p * Real.exp x + (1 - shiryaevPriorStep ρ p) := by
  have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hp
  linarith [mul_pos (shiryaevPriorStep_pos hρ₀ hρ₁.le hp.1) (Real.exp_pos x), hp'.2]
/-- Bounds `shiryaevBeliefFromLLR ρ n z ∈ [0, 1]` for `0 < ρ < 1`. -/
theorem shiryaevBeliefFromLLR_mem_Icc {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : ∀ (n : ℕ) (z : Fin n →
    ℝ), shiryaevBeliefFromLLR ρ n z ∈ Icc (0 : ℝ) 1
  | 0, _ => ⟨le_rfl, zero_le_one⟩
  | n + 1, z => by
      have ih := shiryaevBeliefFromLLR_mem_Icc hρ₀ hρ₁ n (Fin.init z)
      have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le ih
      have hd := llr_denom_pos hρ₀ hρ₁ ih (x := z (Fin.last n)); rw [shiryaevBeliefFromLLR_succ]
      exact ⟨div_nonneg (mul_nonneg hp'.1 (Real.exp_pos _).le) hd.le, (div_le_one hd).mpr
        (le_add_of_nonneg_right (sub_nonneg.mpr hp'.2))⟩
/-- Exact representation of `shiryaevBelief` through `shiryaevBeliefFromLLR` for positive `f, g`. -/
theorem shiryaevBelief_eq_shiryaevBeliefFromLLR {T : ℕ} [NeZero T] {𝒳 : Type*} {f g : Fin T → 𝒳 →
    ℝ} (hf : ∀ i x, 0 < f i x) (hg : ∀ i x, 0 < g i x) (ρ : ℝ) (n : ℕ) (ω : ℕ → 𝒳) : shiryaevBelief
    f g ρ n ω = shiryaevBeliefFromLLR ρ n (fun j : Fin n ↦ Real.log (g (slotIdx T (j.1 + 1)) (ω
    (j.1 + 1)) / f (slotIdx T (j.1 + 1)) (ω (j.1 + 1)))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [shiryaevBelief_succ, shiryaevBeliefStep_def, shiryaevBeliefFromLLR_succ]
    have hinit : Fin.init (fun j : Fin (k + 1) ↦ Real.log (g (slotIdx T (j.1 + 1)) (ω (j.1 + 1)) /
      f (slotIdx T (j.1 + 1)) (ω (j.1 + 1)))) = fun j : Fin k ↦ Real.log (g (slotIdx T (j.1 + 1))
      (ω (j.1 + 1)) / f (slotIdx T (j.1 + 1)) (ω (j.1 + 1))) := rfl
    dsimp only; rw [hinit, ← ih, Fin.val_last, Real.exp_log (div_pos (hg _ _) (hf _ _))]
    set pTil := shiryaevPriorStep ρ (shiryaevBelief f g ρ k ω)
    set fv := f (slotIdx T (k + 1)) (ω (k + 1)); set gv := g (slotIdx T (k + 1)) (ω (k + 1))
    have hfv : fv ≠ 0 := (hf _ _).ne'
    calc (pTil * gv) / (pTil * gv + (1 - pTil) * fv)
        = ((pTil * (gv / fv)) * fv) / ((pTil * (gv / fv) + (1 - pTil)) * fv) := by
            congr 1 <;> field_simp [hfv]
      _ = (pTil * (gv / fv)) / (pTil * (gv / fv) + (1 - pTil)) := mul_div_mul_right _ _ hfv
/-- Continuity of `shiryaevBeliefFromLLR ρ n` on `Fin n → ℝ` for `0 < ρ < 1`. -/
theorem continuous_shiryaevBeliefFromLLR {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : ∀ n : ℕ, Continuous
    (shiryaevBeliefFromLLR ρ n)
  | 0 => continuous_const
  | n + 1 => by
      have hinit : Continuous (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) := continuous_pi fun i ↦
        continuous_apply i.castSucc
      have hprev := (continuous_shiryaevPriorStep ρ).comp ((continuous_shiryaevBeliefFromLLR hρ₀
        hρ₁ n).comp hinit)
      have hexp : Continuous (fun z : Fin (n + 1) → ℝ ↦ Real.exp (z (Fin.last n))) :=
        Real.continuous_exp.comp (continuous_apply (Fin.last n))
      exact (hprev.mul hexp).div ((hprev.mul hexp).add (continuous_const.sub hprev)) fun z ↦
        (llr_denom_pos hρ₀ hρ₁ (shiryaevBeliefFromLLR_mem_Icc hρ₀ hρ₁ n (Fin.init z))).ne'
/-- Coordinatewise monotonicity of `shiryaevBeliefFromLLR ρ n` on `Fin n → ℝ` for `0 < ρ < 1`. -/
theorem monotone_shiryaevBeliefFromLLR {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : ∀ n : ℕ, Monotone
    (shiryaevBeliefFromLLR ρ n)
  | 0 => fun _ _ _ ↦ le_rfl
  | n + 1 => fun z₁ z₂ hz ↦ by
      rw [shiryaevBeliefFromLLR_succ, shiryaevBeliefFromLLR_succ]
      set p₁ := shiryaevPriorStep ρ (shiryaevBeliefFromLLR ρ n (Fin.init z₁))
      set p₂ := shiryaevPriorStep ρ (shiryaevBeliefFromLLR ρ n (Fin.init z₂))
      have hp : p₁ ≤ p₂ := monotone_shiryaevPriorStep hρ₁.le (monotone_shiryaevBeliefFromLLR hρ₀
        hρ₁ n fun i ↦ hz i.castSucc)
      have hm₁ := shiryaevBeliefFromLLR_mem_Icc hρ₀ hρ₁ n (Fin.init z₁)
      have hm₂ := shiryaevBeliefFromLLR_mem_Icc hρ₀ hρ₁ n (Fin.init z₂)
      have hp₁ := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hm₁
      have hp₂ := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hm₂
      have he := Real.exp_le_exp.mpr (hz (Fin.last n))
      rw [div_le_div_iff₀ (llr_denom_pos hρ₀ hρ₁ hm₁) (llr_denom_pos hρ₀ hρ₁ hm₂)]
      have h1 : p₁ * (1 - p₂) ≤ p₂ * (1 - p₁) := by nlinarith
      nlinarith [mul_nonneg hp₂.1 (sub_nonneg.mpr hp₁.2), Real.exp_pos (z₁ (Fin.last n))]
end BeliefRecursion

/-! ### Exact Bayesian posterior identity and POMDP cost equivalence -/
section PosteriorAndPOMDP
private noncomputable def sOdds {T : ℕ} [NeZero T] {𝒳 : Type*} (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) (n :
    ℕ) (ω : ℕ → 𝒳) : ℝ := ∑ k ∈ Finset.Icc 1 n, geomPrior ρ k * ∏ i ∈ Finset.Icc k n, (g (slotIdx T
    i) (ω i) / f (slotIdx T i) (ω i))
private lemma sOdds_succ {T : ℕ} [NeZero T] {𝒳 : Type*} (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) (n : ℕ) (ω :
    ℕ → 𝒳) : sOdds f g ρ (n + 1) ω = (sOdds f g ρ n ω + (1 - ρ) ^ n * ρ) * (g (slotIdx T (n + 1))
    (ω (n + 1)) / f (slotIdx T (n + 1)) (ω (n + 1))) := by
  unfold sOdds
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext; simp; omega,
    Finset.sum_insert (by simp), Finset.Icc_self, Finset.prod_singleton, geomPrior_succ,
    add_mul, add_comm]
  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := (Finset.mem_Icc.mp hk).2
  rw [show Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) by ext; simp; omega,
    Finset.prod_insert (by simp)]; ring
private lemma sOdds_nonneg {T : ℕ} [NeZero T] {𝒳 : Type*} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ} (hρ₀ : 0 <
    ρ) (hρ₁ : ρ < 1) (hf : ∀ i x, 0 < f i x) (hg : ∀ i x, 0 < g i x) (n : ℕ) (ω : ℕ → 𝒳) : 0 ≤
    sOdds f g ρ n ω := Finset.sum_nonneg fun _ hk ↦ mul_nonneg ((isChangePrior_geomPrior hρ₀
    hρ₁).nonneg (Finset.mem_Icc.mp hk).1) (Finset.prod_nonneg fun _ _ ↦ (div_pos (hg _ _) (hf _
    _)).le)
private lemma shiryaevBelief_eq_odds_div {T : ℕ} [NeZero T] {𝒳 : Type*} {f g : Fin T → 𝒳 → ℝ} {ρ :
    ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hf : ∀ i x, 0 < f i x) (hg : ∀ i x, 0 < g i x) (n : ℕ) (ω : ℕ →
    𝒳) : shiryaevBelief f g ρ n ω = sOdds f g ρ n ω / (sOdds f g ρ n ω + (1 - ρ) ^ n) := by
  induction n with
  | zero => simp [sOdds]
  | succ k ih =>
    set S := sOdds f g ρ k ω; set q := (1 - ρ) ^ k
    set fv := f (slotIdx T (k + 1)) (ω (k + 1)); set gv := g (slotIdx T (k + 1)) (ω (k + 1))
    have hSq : S + q ≠ 0 := (add_pos_of_nonneg_of_pos
      (sOdds_nonneg hρ₀ hρ₁ hf hg k ω) (pow_pos (by linarith) k)).ne'
    have hfv : fv ≠ 0 := (hf _ _).ne'; rw [shiryaevBelief_succ, shiryaevBeliefStep_def, ih, show
      shiryaevPriorStep ρ (S / (S + q)) = (S + q * ρ) / (S + q) by
        rw [shiryaevPriorStep_def]; field_simp [hSq]; ring, sOdds_succ]
    change (((S + q * ρ) / (S + q)) * gv) / (((S + q * ρ) / (S + q)) * gv + (1 - (S + q * ρ) / (S +
      q)) * fv) = ((S + q * ρ) * (gv / fv)) / ((S + q * ρ) * (gv / fv) + (1 - ρ) ^ (k + 1))
    rw [pow_succ (1 - ρ) k, show ((S + q * ρ) / (S + q)) * gv + (1 - (S + q * ρ) / (S + q)) * fv =
        ((S + q * ρ) * gv + q * (1 - ρ) * fv) / (S + q) by field_simp [hSq]; ring,
      show (S + q * ρ) * (gv / fv) + q * (1 - ρ) = ((S + q * ρ) * gv + q * (1 - ρ) * fv) / fv by
        field_simp [hfv]]
    field_simp [hSq, hfv]
private lemma tsum_ge_shift (f : ℕ → ℝ≥0∞) (n : ℕ) : (∑' k : ℕ, if n ≤ k then f k else 0) = ∑' j :
    ℕ, f (n + j) := by
  suffices ∀ m c, (∑' k : ℕ, if m ≤ k then f (c + k) else 0) = ∑' j : ℕ, f (c + m + j) by
    simpa only [Nat.zero_add] using this n 0
  intro m; induction m with
  | zero => intro c; simp
  | succ m ih =>
    intro c; rw [tsum_eq_zero_add' CompleteLattice.summable, ite_eq_right (Nat.not_succ_le_zero m),
      zero_add, show (fun k ↦ if m + 1 ≤ k + 1 then f (c + (k + 1)) else 0) = fun k ↦ if m ≤ k then
      f ((c + 1) + k) else 0 from funext fun k ↦ by
          simp only [Nat.add_le_add_iff_right, show c + (k + 1) = (c + 1) + k by omega], ih (c + 1)]
    exact tsum_congr fun _ ↦ by congr 1; omega
private lemma enat_sub_tsum (t : ℕ∞) (k : ℕ) : (t - (k : ℕ∞)).toENNReal = ∑' n : ℕ, if k ≤ n ∧ (n :
    ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    simp only [ENat.natCast_lt_top, and_true, ENat.top_sub_natCast, ENat.toENNReal_top]
    rw [tsum_ge_shift (fun _ ↦ (1 : ℝ≥0∞)) k]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [show ((m : ℕ∞) - (k : ℕ∞)).toENNReal = ((m - k : ℕ) : ℝ≥0∞) by norm_cast,
      tsum_eq_sum (s := Finset.Ico k m) fun n hn ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hn
        (Finset.mem_Ico.mpr ⟨h1, Nat.cast_lt.mp h2⟩),
      Finset.sum_congr rfl fun _ hn ↦ ite_eq_left ⟨(Finset.mem_Ico.mp hn).1, Nat.cast_lt.mpr
        (Finset.mem_Ico.mp hn).2⟩,
      Finset.sum_const, nsmul_one, Nat.card_Ico]
private lemma lt_iff_succ (n : ℕ) (t : ℕ∞) : (n : ℕ∞) < t ↔ ((n + 1 : ℕ) : ℕ∞) ≤ t := by
  cases t with | top => simp | coe m => exact_mod_cast Nat.lt_iff_add_one_le
private lemma m_tsum {α : Type*} [MeasurableSpace α] {F : ℕ → α → ℝ≥0∞} (hF : ∀ n, Measurable (F
    n)) : Measurable (fun x ↦ ∑' n : ℕ, F n x) := by
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun _ ↦ Finset.measurable_fun_sum _ fun n _ ↦ hF n
private lemma ind_stop {T : ℕ} [NeZero T] {𝒴 : Type*} (f g : Fin T → 𝒴 → ℝ) (ρ lam : ℝ) (τ : (ℕ →
    𝒴) → ℕ∞) : (fun ω ↦ if τ ω ≠ ⊤ then ENNReal.ofReal (lam * (1 - shiryaevBelief f g ρ (τ
    ω).untopA ω)) else 0) = fun ω ↦ ∑' n : ℕ, Set.indicator {ω | τ ω = (n : ℕ∞)} (fun ω ↦
    ENNReal.ofReal (lam * (1 - shiryaevBelief f g ρ n ω))) ω := by
  ext ω; cases hτw : τ ω with
  | top =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact (tsum_eq_zero_iff.mpr fun _ ↦ Set.indicator_of_notMem (by simp [hτw]) _).symm
  | coe m =>
    rw [tsum_eq_single m (fun _ hnm ↦ Set.indicator_of_notMem (by simp [hτw, hnm.symm]) _),
      Set.indicator_of_mem (by simp [hτw])]; simp
private lemma disj_eq {𝒴 : Type*} (τ : (ℕ → 𝒴) → ℕ∞) : Pairwise (Function.onFun Disjoint fun n : ℕ
    ↦ {ω : ℕ → 𝒴 | τ ω = (n : ℕ∞)}) := fun _ _ hnm ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hnm
    (Nat.cast_injective (h1.symm.trans h2))
variable {𝒳 : Type*} [MeasurableSpace 𝒳]
private lemma mObs_gt {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (n : ℕ) :
    MeasurableSet[obsFiltration 𝒳 n] {ω | (n : ℕ∞) < τ ω} := by
  rw [show {ω : ℕ → 𝒳 | (n : ℕ∞) < τ ω} = {ω | τ ω ≤ (n : ℕ∞)}ᶜ from by ext ω; simp [not_le]]
  exact (hτ.isStoppingTime n).compl
private lemma mObs_eq {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (n : ℕ) :
    MeasurableSet[obsFiltration 𝒳 n] {ω | τ ω = (n : ℕ∞)} := hτ.isStoppingTime.measurableSet_eq n
private lemma mSet_gt {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (n : ℕ) : MeasurableSet {ω | (n
    : ℕ∞) < τ ω} := ((obsFiltration 𝒳).le n) _ (mObs_gt hτ n)
private lemma mSet_eq {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (n : ℕ) : MeasurableSet {ω | τ
    ω = (n : ℕ∞)} := ((obsFiltration 𝒳).le n) _ (mObs_eq hτ n)
private lemma mSet_le {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (N : ℕ) : MeasurableSet {ω | (N
    : ℕ∞) ≤ τ ω} := by
  rcases N with _ | m
  · simp
  · rw [show {ω : ℕ → 𝒳 | ((m + 1 : ℕ) : ℕ∞) ≤ τ ω} = {ω | (m : ℕ∞) < τ ω} from
      Set.ext fun ω ↦ (lt_iff_succ m (τ ω)).symm]; exact mSet_gt hτ m
private lemma m_bel_obs {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i,
    IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (ρ : ℝ) (n : ℕ) :
    Measurable[obsFiltration 𝒳 n] (shiryaevBelief f g ρ n) := (stronglyAdapted_shiryaevBelief (fun
    i ↦ (hf i).measurable) (fun i ↦ (hg i).measurable) ρ n).measurable
private lemma bel_Icc {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ} (hf : ∀ i,
    IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) (ω :
    ℕ → 𝒳) : shiryaevBelief f g ρ n ω ∈ Icc (0 : ℝ) 1 := shiryaevBelief_mem_Icc hρ₀ hρ₁ (fun i x ↦
    ((hf i).pos x).le) (fun i x ↦ ((hg i).pos x).le) n ω
section PrivatePosterior
variable {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
private lemma m_sOdds (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (n : ℕ) :
    Measurable[obsFiltration 𝒳 n] (sOdds f g ρ n) := Finset.measurable_sum _ fun _ hk ↦
    measurable_const.mul (Finset.measurable_prod _ fun _ hi ↦ ((hg _).comp
    (measurable_eval_obsFiltration (le_trans (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hi).1)
    (Finset.mem_Icc.mp hi).2)).div ((hf _).comp (measurable_eval_obsFiltration (le_trans
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2)))
private lemma jointLaw_gt_eq_pre (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) (hρ₀ :
    0 < ρ) (hρ₁ : ρ < 1) {n : ℕ} {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 n] A) :
    jointChangePointLaw μ f g (geomPrior ρ) {q | n < q.1 ∧ q.2 ∈ A} = ENNReal.ofReal ((1 - ρ) ^ n)
    * preChangeLaw μ f A := by
  have hset : MeasurableSet {q : ℕ × (ℕ → 𝒳) | n < q.1 ∧ q.2 ∈ A} := (measurable_fst
    (measurableSet_Ioi : MeasurableSet (Ioi n))).inter (measurable_snd (((obsFiltration 𝒳).le n) _
    hA))
  rw [jointChangePointLaw_def, Measure.sum_apply _ hset]
  have hterm (k : ℕ) : (ENNReal.ofReal (geomPrior ρ (k + 1)) • (Measure.dirac (k + 1)).prod
    (changePointLaw μ f g (k + 1))) {q : ℕ × (ℕ → 𝒳) | n < q.1 ∧ q.2 ∈ A} = if n ≤ k then
    ENNReal.ofReal (geomPrior ρ (k + 1)) * preChangeLaw μ f A else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_prod, Measure.map_apply (by fun_prop) hset]
    by_cases hnk : n ≤ k
    · rw [ite_eq_left hnk, show (Prod.mk (k + 1) ⁻¹' {q : ℕ × (ℕ → 𝒳) | n < q.1 ∧ q.2 ∈ A}) = A by
        ext; simp [show n < k + 1 by omega],
        changePointLaw_apply_of_obsFiltration hf hg (by omega) hA]
    · rw [ite_eq_right hnk, show (Prod.mk (k + 1) ⁻¹' {q : ℕ × (ℕ → 𝒳) | n < q.1 ∧ q.2 ∈ A}) = ∅ by
        ext; simp [show ¬ n < k + 1 by omega]]; simp
  simp_rw [hterm]
  rw [tsum_ge_shift (fun k ↦ ENNReal.ofReal (geomPrior ρ (k + 1)) * preChangeLaw μ f A) n, show
    (fun j : ℕ ↦ ENNReal.ofReal (geomPrior ρ (n + j + 1)) * preChangeLaw μ f A) = fun j ↦
    ENNReal.ofReal (geomPrior ρ (n + 1 + j)) * preChangeLaw μ f A from
        funext fun j ↦ by rw [show n + j + 1 = n + 1 + j by omega],
    ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ (isChangePrior_geomPrior hρ₀ hρ₁).nonneg (by omega))
      ((isChangePrior_geomPrior hρ₀ hρ₁).summable.comp_injective fun _ _ h ↦ by omega),
    ← priorTail_def, priorTail_geomPrior hρ₀ hρ₁ n]
variable (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ <
    1)
include hf hg hρ₀ hρ₁
private lemma jointLaw_le_eq_odds {n : ℕ} {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 n]
    A) : jointChangePointLaw μ f g (geomPrior ρ) {q | q.1 ≤ n ∧ q.2 ∈ A} = ∫⁻ ω in A,
    ENNReal.ofReal (sOdds f g ρ n ω) ∂preChangeLaw μ f := by
  let F : ℕ → (ℕ → 𝒳) → ℝ := fun k ω ↦ geomPrior ρ k * ∏ i ∈ Finset.Icc k n, (g (slotIdx T i) (ω i)
    / f (slotIdx T i) (ω i))
  have hset : MeasurableSet {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ q.2 ∈ A} := (measurable_fst
    (measurableSet_Iic : MeasurableSet (Iic n))).inter (measurable_snd (((obsFiltration 𝒳).le n) _
    hA))
  rw [jointChangePointLaw_def, Measure.sum_apply _ hset]
  have hterm (k : ℕ) : (ENNReal.ofReal (geomPrior ρ (k + 1)) • (Measure.dirac (k + 1)).prod
    (changePointLaw μ f g (k + 1))) {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ q.2 ∈ A} = if k + 1 ≤ n then ∫⁻ ω
    in A, ENNReal.ofReal (F (k + 1) ω) ∂preChangeLaw μ f else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_prod, Measure.map_apply (by fun_prop) hset]
    by_cases hkn : k + 1 ≤ n
    · rw [ite_eq_left hkn, show (Prod.mk (k + 1) ⁻¹' {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ q.2 ∈ A}) = A by
        ext; simp [hkn], changePointLaw_apply_eq_setLIntegral_preChangeLaw hf hg (Nat.succ_pos k)
        hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul ((isChangePrior_geomPrior hρ₀ hρ₁).nonneg
        (Nat.succ_pos k))).symm
    · rw [ite_eq_right hkn, show (Prod.mk (k + 1) ⁻¹' {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ q.2 ∈ A}) = ∅ by
        ext; simp [hkn]]; simp
  simp_rw [hterm]; have hsum : ∑ k ∈ Finset.range n, (if k + 1 ≤ n then ∫⁻ ω in A, ENNReal.ofReal
    (F (k + 1) ω) ∂preChangeLaw μ f else 0) = ∑ k ∈ Finset.Icc 1 n, ∫⁻ ω in A, ENNReal.ofReal (F k
    ω) ∂preChangeLaw μ f :=
    Finset.sum_nbij (· + 1) (fun k hk ↦ by simp at hk ⊢; omega) (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun m hm ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      fun k hk ↦ by simp at hk; rw [ite_eq_left (by omega)]
  have hm_term : ∀ k ∈ Finset.Icc 1 n, Measurable (fun ω : ℕ → 𝒳 ↦ ENNReal.ofReal (F k ω)) := fun _
    _ ↦ (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ ((hg _).measurable.comp
    (measurable_pi_apply i)).div ((hf _).measurable.comp (measurable_pi_apply i)))).ennreal_ofReal
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk ↦ ite_eq_right (by simp at hk; omega)), hsum,
    ← lintegral_finsetSum _ hm_term]
  exact lintegral_congr fun _ ↦ by
    rw [sOdds, ENNReal.ofReal_sum_of_nonneg fun _ hk ↦ mul_nonneg ((isChangePrior_geomPrior hρ₀
      hρ₁).nonneg (Finset.mem_Icc.mp hk).1) (Finset.prod_nonneg fun _ _ ↦ (div_pos ((hg _).pos _)
      ((hf _).pos _)).le)]
private lemma trim_avgLaw_eq (n : ℕ) : (avgChangePointLaw μ f g (geomPrior ρ)).trim ((obsFiltration
    𝒳).le n) = ((preChangeLaw μ f).trim ((obsFiltration 𝒳).le n)).withDensity (fun ω ↦
    ENNReal.ofReal (sOdds f g ρ n ω + (1 - ρ) ^ n)) := by
  have hm_odds := m_sOdds (ρ := ρ) (fun i ↦ (hf i).measurable) (fun i ↦ (hg i).measurable) n
  have hm_den : Measurable[obsFiltration 𝒳 n] (fun ω ↦ ENNReal.ofReal (sOdds f g ρ n ω + (1 - ρ) ^
    n)) := (hm_odds.add measurable_const).ennreal_ofReal
  refine @Measure.ext _ (obsFiltration 𝒳 n) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq _ hA, withDensity_apply _ hA, setLIntegral_trim _ hm_den hA]
  have hA' := ((obsFiltration 𝒳).le n) _ hA
  have hdisj : Disjoint {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ q.2 ∈ A} {q : ℕ × (ℕ → 𝒳) | n < q.1 ∧ q.2 ∈ A}
    := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.1 h2.1
  have hunion : {q : ℕ × (ℕ → 𝒳) | q.2 ∈ A} = {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ q.2 ∈ A} ∪ {q : ℕ × (ℕ →
    𝒳) | n < q.1 ∧ q.2 ∈ A} := by
    ext ⟨k, _⟩; rcases le_or_gt k n with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
  calc avgChangePointLaw μ f g (geomPrior ρ) A
      = jointChangePointLaw μ f g (geomPrior ρ) {q : ℕ × (ℕ → 𝒳) | q.2 ∈ A} := by
          rw [← snd_jointChangePointLaw_eq_avgChangePointLaw]
          exact Measure.map_apply measurable_snd hA'
    _ = jointChangePointLaw μ f g (geomPrior ρ) {q | q.1 ≤ n ∧ q.2 ∈ A} +
          jointChangePointLaw μ f g (geomPrior ρ) {q | n < q.1 ∧ q.2 ∈ A} := by
          rw [hunion, measure_union hdisj ((measurable_fst (measurableSet_Ioi : MeasurableSet (Ioi
            n))).inter (measurable_snd hA'))]
    _ = (∫⁻ ω in A, ENNReal.ofReal (sOdds f g ρ n ω) ∂preChangeLaw μ f) +
          ENNReal.ofReal ((1 - ρ) ^ n) * preChangeLaw μ f A := by
          rw [jointLaw_le_eq_odds hf hg hρ₀ hρ₁ hA, jointLaw_gt_eq_pre (fun i ↦ (hf i).isDensity)
            (fun i ↦ (hg i).isDensity) hρ₀ hρ₁ hA]
    _ = ∫⁻ ω in A, ENNReal.ofReal (sOdds f g ρ n ω + (1 - ρ) ^ n) ∂preChangeLaw μ f := by
          rw [← setLIntegral_const (μ := preChangeLaw μ f) (s := A), ← lintegral_add_left
            (hm_odds.mono ((obsFiltration 𝒳).le n) le_rfl).ennreal_ofReal]
          exact lintegral_congr fun ω ↦ (ENNReal.ofReal_add (sOdds_nonneg hρ₀ hρ₁ (fun i ↦ (hf
            i).pos) (fun i ↦ (hg i).pos) n ω)
            (pow_nonneg (by linarith) n)).symm
private lemma setLIntegral_avg_eq {n : ℕ} {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 n]
    A) {φ : (ℕ → 𝒳) → ℝ} (hφ : Measurable[obsFiltration 𝒳 n] φ) : ∫⁻ ω in A, ENNReal.ofReal (φ ω)
    ∂avgChangePointLaw μ f g (geomPrior ρ) = ∫⁻ ω in A, ENNReal.ofReal ((sOdds f g ρ n ω + (1 - ρ)
    ^ n) * φ ω) ∂preChangeLaw μ f := by
  have hm_den : Measurable[obsFiltration 𝒳 n] (fun ω ↦ ENNReal.ofReal (sOdds f g ρ n ω + (1 - ρ) ^
    n)) := ((m_sOdds (ρ := ρ) (fun i ↦ (hf i).measurable) (fun i ↦ (hg i).measurable) n).add
    measurable_const).ennreal_ofReal
  rw [← setLIntegral_trim ((obsFiltration 𝒳).le n) hφ.ennreal_ofReal hA, trim_avgLaw_eq hf hg hρ₀
    hρ₁ n, setLIntegral_withDensity_eq_setLIntegral_mul _ hm_den hφ.ennreal_ofReal hA,
    setLIntegral_trim ((obsFiltration 𝒳).le n) (hm_den.mul hφ.ennreal_ofReal) hA]
  exact lintegral_congr fun ω ↦ (ENNReal.ofReal_mul (add_nonneg (sOdds_nonneg hρ₀ hρ₁ (fun i ↦ (hf
    i).pos) (fun i ↦ (hg i).pos) n ω)
    (pow_nonneg (by linarith) n))).symm
end PrivatePosterior
/-- Exact Bayesian posterior probability identity `P(ν ≤ n, A) = ∫_A p_n dP^{π, G}` on any
`obsFiltration 𝒳 n`-measurable event `A`. -/
theorem jointChangePointLaw_le_eq_setLIntegral_shiryaevBelief {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f
    g : Fin T → 𝒳 → ℝ} {ρ : ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {n : ℕ} {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 n] A)
    : jointChangePointLaw μ f g (geomPrior ρ) {q | q.1 ≤ n ∧ q.2 ∈ A} = ∫⁻ ω in A, ENNReal.ofReal
    (shiryaevBelief f g ρ n ω) ∂avgChangePointLaw μ f g (geomPrior ρ) := by
  rw [setLIntegral_avg_eq hf hg hρ₀ hρ₁ hA (m_bel_obs hf hg ρ n), jointLaw_le_eq_odds hf hg hρ₀ hρ₁
    hA]
  refine lintegral_congr fun ω ↦ ?_
  have hSq : 0 < sOdds f g ρ n ω + (1 - ρ) ^ n := add_pos_of_nonneg_of_pos (sOdds_nonneg hρ₀ hρ₁
    (fun i ↦ (hf i).pos) (fun i ↦ (hg i).pos) n ω)
    (pow_pos (by linarith) n)
  rw [shiryaevBelief_eq_odds_div hρ₀ hρ₁ (fun i ↦ (hf i).pos) (fun i ↦ (hg i).pos), mul_div_cancel₀
    _ hSq.ne']
/-- Complementary Bayesian posterior identity `P(ν > n, A) = ∫_A (1 - p_n) dP^{π, G}` on any
`obsFiltration 𝒳 n`-measurable event `A`. -/
theorem jointChangePointLaw_gt_eq_setLIntegral_one_sub_shiryaevBelief {T : ℕ} [NeZero T] {μ :
    Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i,
    IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {n : ℕ} {A : Set (ℕ → 𝒳)} (hA :
    MeasurableSet[obsFiltration 𝒳 n] A) : jointChangePointLaw μ f g (geomPrior ρ) {q | n < q.1 ∧
    q.2 ∈ A} = ∫⁻ ω in A, ENNReal.ofReal (1 - shiryaevBelief f g ρ n ω) ∂avgChangePointLaw μ f g
    (geomPrior ρ) := by
  have hm_sub : Measurable[obsFiltration 𝒳 n] (fun ω ↦ 1 - shiryaevBelief f g ρ n ω) :=
    measurable_const.sub (m_bel_obs hf hg ρ n)
  rw [setLIntegral_avg_eq hf hg hρ₀ hρ₁ hA hm_sub, jointLaw_gt_eq_pre (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) hρ₀ hρ₁ hA, ← setLIntegral_const (μ := preChangeLaw μ f) (s := A)]
  refine lintegral_congr fun ω ↦ ?_
  have hSq : 0 < sOdds f g ρ n ω + (1 - ρ) ^ n := add_pos_of_nonneg_of_pos (sOdds_nonneg hρ₀ hρ₁
    (fun i ↦ (hf i).pos) (fun i ↦ (hg i).pos) n ω)
    (pow_pos (by linarith) n)
  rw [shiryaevBelief_eq_odds_div hρ₀ hρ₁ (fun i ↦ (hf i).pos) (fun i ↦ (hg i).pos)]
  congr 1; field_simp [hSq.ne']; ring
/-- Relaxed Bayesian Shiryaev risk `E^{π, G}[(τ - ν)⁺] + λ_f · P^π(τ < ν)`. -/
noncomputable def bayesianShiryaevRisk {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (π
    : ℕ → ℝ) (lam : ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ := avgDetectionDelay μ f g π τ + ENNReal.ofReal
    lam * falseAlarmProb μ f π τ
/-- Definitional unfolding of `bayesianShiryaevRisk`. -/
theorem bayesianShiryaevRisk_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (π : ℕ →
    ℝ) (lam : ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : bayesianShiryaevRisk μ f g π lam τ = avgDetectionDelay μ f g
    π τ + ENNReal.ofReal lam * falseAlarmProb μ f π τ := rfl
/-- Equivalent POMDP cost `E^{π, G}[∑_{n < τ} p_n + λ_f (1 - p_τ) · 1_{τ < ∞}]`. -/
noncomputable def shiryaevPOMDPRisk {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ lam
    : ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ := ∫⁻ ω, ((∑' n : ℕ, if (n : ℕ∞) < τ ω then ENNReal.ofReal
    (shiryaevBelief f g ρ n ω) else 0) + (if τ ω ≠ ⊤ then ENNReal.ofReal (lam * (1 - shiryaevBelief
    f g ρ (τ ω).untopA ω)) else 0)) ∂avgChangePointLaw μ f g (geomPrior ρ)
/-- Definitional unfolding of `shiryaevPOMDPRisk`. -/
theorem shiryaevPOMDPRisk_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ lam : ℝ)
    (τ : (ℕ → 𝒳) → ℕ∞) : shiryaevPOMDPRisk μ f g ρ lam τ = ∫⁻ ω, ((∑' n : ℕ, if (n : ℕ∞) < τ ω then
    ENNReal.ofReal (shiryaevBelief f g ρ n ω) else 0) + (if τ ω ≠ ⊤ then ENNReal.ofReal (lam * (1 -
    shiryaevBelief f g ρ (τ ω).untopA ω)) else 0)) ∂avgChangePointLaw μ f g (geomPrior ρ) := rfl
private lemma pomdpRisk_split {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {ρ lam : ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) {τ : (ℕ → 𝒳) → ℕ∞} (hτ :
    IsObsStoppingTime τ) : shiryaevPOMDPRisk μ f g ρ lam τ = (∑' n : ℕ, ∫⁻ ω in {ω | (n : ℕ∞) < τ
    ω}, ENNReal.ofReal (shiryaevBelief f g ρ n ω) ∂avgChangePointLaw μ f g (geomPrior ρ)) + (∑' n :
    ℕ, ∫⁻ ω in {ω | τ ω = (n : ℕ∞)}, ENNReal.ofReal (lam * (1 - shiryaevBelief f g ρ n ω))
    ∂avgChangePointLaw μ f g (geomPrior ρ)) := by
  have hm_bel (n : ℕ) : Measurable (shiryaevBelief f g ρ n) := (stronglyAdapted_shiryaevBelief hf
    hg ρ n).measurable.mono ((obsFiltration 𝒳).le n) le_rfl
  have hm_term (n : ℕ) : Measurable (fun ω ↦ if (n : ℕ∞) < τ ω then ENNReal.ofReal (shiryaevBelief
    f g ρ n ω) else 0) := Measurable.ite (mSet_gt hτ n) (hm_bel n).ennreal_ofReal measurable_const
  have hm_ind (n : ℕ) : Measurable (Set.indicator {ω | τ ω = (n : ℕ∞)} (fun ω ↦ ENNReal.ofReal (lam
    * (1 - shiryaevBelief f g ρ n ω)))) := ((measurable_const.mul (measurable_const.sub (hm_bel
    n))).ennreal_ofReal).indicator (mSet_eq hτ n)
  rw [shiryaevPOMDPRisk_def, lintegral_add_left (m_tsum hm_term), lintegral_tsum fun n ↦ (hm_term
    n).aemeasurable,
    congrArg (lintegral _) (ind_stop f g ρ lam τ),
    lintegral_tsum fun n ↦ (hm_ind n).aemeasurable]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [← lintegral_indicator (mSet_gt hτ n)]
    exact lintegral_congr fun ω ↦ by by_cases h : (n : ℕ∞) < τ ω <;> simp [h]
  · exact tsum_congr fun n ↦ lintegral_indicator (mSet_eq hτ n) _
/-- Exact equivalence between `bayesianShiryaevRisk` and `shiryaevPOMDPRisk` under a geometric
change-point prior. -/
theorem bayesianShiryaevRisk_eq_shiryaevPOMDPRisk {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T →
    𝒳 → ℝ} {ρ lam : ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 <
    ρ) (hρ₁ : ρ < 1) (hlam : 0 ≤ lam) {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) :
    bayesianShiryaevRisk μ f g (geomPrior ρ) lam τ = shiryaevPOMDPRisk μ f g ρ lam τ := by
  let Pj := jointChangePointLaw μ f g (geomPrior ρ)
  rw [bayesianShiryaevRisk_def, pomdpRisk_split (fun i ↦ (hf i).measurable) (fun i ↦ (hg
    i).measurable) hτ]
  congr 1
  · have hset (n : ℕ) : MeasurableSet {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ (n : ℕ∞) < τ q.2} :=
      (measurable_fst (measurableSet_Iic : MeasurableSet (Iic n))).inter (measurable_snd (mSet_gt
        hτ n))
    have hfun : (fun p : ℕ × (ℕ → 𝒳) ↦ (τ p.2 - (p.1 : ℕ∞)).toENNReal) = fun p ↦ ∑' n : ℕ,
      Set.indicator {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ (n : ℕ∞) < τ q.2} 1 p := by
      ext ⟨k, ω⟩; rw [enat_sub_tsum]; exact tsum_congr fun _ ↦ by simp [Set.indicator]
    rw [avgDetectionDelay_def, show ∫⁻ p, (τ p.2 - (p.1 : ℕ∞)).toENNReal ∂Pj = ∫⁻ p, ∑' n : ℕ,
      Set.indicator {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ (n : ℕ∞) < τ q.2} 1 p ∂Pj from
          congrArg (lintegral _) hfun,
      lintegral_tsum (f := fun n p ↦ Set.indicator {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ (n : ℕ∞) < τ q.2} 1
        p) fun n ↦ (measurable_const.indicator (hset n)).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_indicator_one (hset n), show {q : ℕ × (ℕ → 𝒳) | q.1 ≤ n ∧ (n : ℕ∞) < τ q.2} = {q
      | q.1 ≤ n ∧ q.2 ∈ {ω | (n : ℕ∞) < τ ω}} from rfl,
      jointChangePointLaw_le_eq_setLIntegral_shiryaevBelief hf hg hρ₀ hρ₁ (mObs_gt hτ n)]
  · rw [← falseAlarmProbWith_eq_falseAlarmProb hτ (fun i ↦ (hf i).isDensity)
      (fun i ↦ (hg i).isDensity), falseAlarmProbWith_def]
    have hpart : {p : ℕ × (ℕ → 𝒳) | τ p.2 < (p.1 : ℕ∞)} = ⋃ n : ℕ, {p : ℕ × (ℕ → 𝒳) | n < p.1 ∧ τ
      p.2 = (n : ℕ∞)} := by
      ext ⟨k, ω⟩; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hlt ↦ by cases hτw : τ ω with
          | top => rw [hτw] at hlt; exact absurd hlt (not_lt_of_ge le_top)
          | coe n => rw [hτw] at hlt; exact ⟨n, Nat.cast_lt.mp hlt, rfl⟩,
        fun ⟨n, hnk, hτw⟩ ↦ by rw [hτw]; exact Nat.cast_lt.mpr hnk⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ {p : ℕ × (ℕ → 𝒳) | n < p.1 ∧ τ p.2 =
      (n : ℕ∞)}) := fun _ _ hnm ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hnm (Nat.cast_injective
      (h1.2.symm.trans h2.2))
    rw [hpart, measure_iUnion hdisj fun n ↦ (measurable_fst (measurableSet_Ioi : MeasurableSet (Ioi
      n))).inter (measurable_snd (mSet_eq hτ n)), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show {p : ℕ × (ℕ → 𝒳) | n < p.1 ∧ τ p.2 = (n : ℕ∞)} = {q | n < q.1 ∧ q.2 ∈ {ω | τ ω = (n :
      ℕ∞)}} from rfl, jointChangePointLaw_gt_eq_setLIntegral_one_sub_shiryaevBelief hf hg hρ₀ hρ₁
      (mObs_eq hτ n), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul hlam).symm
end PosteriorAndPOMDP

/-! ### Periodic-threshold stopping rules and exact dynamic-programming optimality -/
section PeriodicOptimality
variable {𝒳 : Type*} [MeasurableSpace 𝒳]
/-- Periodic-threshold Shiryaev stopping time `inf {n ≥ 1 : p_n ≥ A_{slotIdx T n}}`. -/
noncomputable def periodicShiryaevStoppingTime {T : ℕ} [NeZero T] {𝒴 : Type*} (f g : Fin T → 𝒴 → ℝ)
    (ρ : ℝ) (A : Fin T → ℝ) (ω : ℕ → 𝒴) : ℕ∞ := sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A
    (slotIdx T n) ≤ shiryaevBelief f g ρ n ω})
/-- Definitional unfolding of `periodicShiryaevStoppingTime`. -/
theorem periodicShiryaevStoppingTime_def {T : ℕ} [NeZero T] {𝒴 : Type*} (f g : Fin T → 𝒴 → ℝ) (ρ :
    ℝ) (A : Fin T → ℝ) (ω : ℕ → 𝒴) : periodicShiryaevStoppingTime f g ρ A ω = sInf ((Nat.cast : ℕ →
    ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A (slotIdx T n) ≤ shiryaevBelief f g ρ n ω}) := rfl
/-- Characterization of `periodicShiryaevStoppingTime f g ρ A ω ≤ n`. -/
theorem periodicShiryaevStoppingTime_le_iff {T : ℕ} [NeZero T] {𝒴 : Type*} {f g : Fin T → 𝒴 → ℝ} {ρ
    : ℝ} {A : Fin T → ℝ} {n : ℕ} {ω : ℕ → 𝒴} : periodicShiryaevStoppingTime f g ρ A ω ≤ (n : ℕ∞) ↔
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ A (slotIdx T k) ≤ shiryaevBelief f g ρ k ω := by
  rw [periodicShiryaevStoppingTime_def]; constructor
  · intro hle; by_contra hnone; push Not at hnone
    have hlb : ((n + 1 : ℕ) : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ A (slotIdx T k) ≤
      shiryaevBelief f g ρ k ω}) := by
      refine le_sInf ?_; rintro _ ⟨k, ⟨hk1, hAk⟩, rfl⟩
      have hgt : n < k := by by_contra hle'; exact not_lt.mpr hAk (hnone k hk1 (not_lt.mp hle'))
      exact_mod_cast hgt
    exact Nat.not_succ_le_self n (Nat.cast_le.mp (hlb.trans hle))
  · rintro ⟨k, hk1, hkn, hAk⟩
    have hm : (k : ℕ∞) ∈ (Nat.cast : ℕ → ℕ∞) '' {m : ℕ | 1 ≤ m ∧ A (slotIdx T m) ≤ shiryaevBelief f
      g ρ m ω} := ⟨k, ⟨hk1, hAk⟩, rfl⟩
    exact (sInf_le hm).trans (Nat.cast_le.mpr hkn)
/-- Every `periodicShiryaevStoppingTime` is an observation stopping time (`IsObsStoppingTime`). -/
theorem isObsStoppingTime_periodicShiryaevStoppingTime {T : ℕ} [NeZero T] {f g : Fin T → 𝒳 → ℝ} (hf
    : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (ρ : ℝ) (A : Fin T → ℝ) :
    IsObsStoppingTime (periodicShiryaevStoppingTime f g ρ A) := by
  refine ⟨fun n ↦ ?_, fun _ ↦ by rw [periodicShiryaevStoppingTime_def]; refine le_sInf ?_
                                 rintro _ ⟨_, ⟨hk1, _⟩, rfl⟩; exact_mod_cast hk1⟩
  have heq : {ω : ℕ → 𝒳 | periodicShiryaevStoppingTime f g ρ A ω ≤ (n : ℕ∞)} = ⋃ k ∈ Finset.Icc 1
    n, {ω | A (slotIdx T k) ≤ shiryaevBelief f g ρ k ω} := by
    ext ω; simp only [mem_ofPred_eq, Finset.mem_Icc, mem_iUnion]
    exact ⟨fun h ↦ let ⟨k, hk1, hkn, hA⟩ := periodicShiryaevStoppingTime_le_iff.mp h
        ⟨k, ⟨hk1, hkn⟩, hA⟩,
      fun ⟨k, ⟨hk1, hkn⟩, hA⟩ ↦ periodicShiryaevStoppingTime_le_iff.mpr ⟨k, hk1, hkn, hA⟩⟩
  change MeasurableSet[obsFiltration 𝒳 n] {ω | periodicShiryaevStoppingTime f g ρ A ω ≤ (n : ℕ∞)}
  rw [heq]; exact Finset.measurableSet_biUnion _ fun k hk ↦ measurableSet_le measurable_const
    ((stronglyAdapted_shiryaevBelief hf hg ρ k).measurable.mono ((obsFiltration 𝒳).mono
    (Finset.mem_Icc.mp hk).2) le_rfl)
/-- One-step posterior expectation operator for slot `i : Fin T` and value function `V : ℝ → ℝ`. -/
noncomputable def bellmanExpectOp {T : ℕ} (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ)
    (i : Fin T) (V : ℝ → ℝ) (p : ℝ) : ℝ := ∫ x, V (shiryaevBeliefStep (f i x) (g i x) ρ p) *
    (shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) * f i x) ∂μ
/-- Definitional unfolding of `bellmanExpectOp`. -/
theorem bellmanExpectOp_def {T : ℕ} (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) (i :
    Fin T) (V : ℝ → ℝ) (p : ℝ) : bellmanExpectOp μ f g ρ i V p = ∫ x, V (shiryaevBeliefStep (f i x)
    (g i x) ρ p) * (shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) * f i x) ∂μ := rfl
/-- One-step periodic Bellman dynamic-programming operator at slot `i : Fin T`. -/
noncomputable def bellmanOp {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ lam : ℝ) (i
    : Fin T) (V : ℝ → ℝ) (p : ℝ) : ℝ := min (lam * (1 - p)) (p + bellmanExpectOp μ f g ρ ⟨(i.1 + 1)
    % T, Nat.mod_lt _ (NeZero.pos T)⟩ V p)
/-- Definitional unfolding of `bellmanOp`. -/
theorem bellmanOp_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ lam : ℝ) (i : Fin
    T) (V : ℝ → ℝ) (p : ℝ) : bellmanOp μ f g ρ lam i V p = min (lam * (1 - p)) (p + bellmanExpectOp
    μ f g ρ ⟨(i.1 + 1) % T, Nat.mod_lt _ (NeZero.pos T)⟩ V p) := rfl
section PrivateBellman
section StepBounds
variable {T : ℕ} {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
private lemma exp_meas (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (i : Fin T)
    {V : ℝ → ℝ} (hV_m : Measurable V) : Measurable (bellmanExpectOp μ f g ρ i V) := by
  let _ := (hf i).isDensity.isProbabilityMeasure_densityMeasure
  rw [show bellmanExpectOp μ f g ρ i V = fun p ↦ ∫ x, V (shiryaevBeliefStep (f i x) (g i x) ρ p) *
    ((shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) * f i x) / f i x) ∂densityMeasure
    μ (f i) from funext fun p ↦ by
    rw [bellmanExpectOp_def, integral_densityMeasure (hf i).isDensity]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [smul_eq_mul]; field_simp [((hf i).pos x).ne'])]
  have hp_m : Measurable (fun q : ℝ × 𝒳 ↦ shiryaevPriorStep ρ q.1) :=
    (continuous_shiryaevPriorStep ρ).measurable.comp measurable_fst
  have hf_m : Measurable (fun q : ℝ × 𝒳 ↦ f i q.2) := (hf i).measurable.comp measurable_snd
  have hnum := hp_m.mul ((hg i).measurable.comp measurable_snd)
  have hden := hnum.add (((measurable_const (a := (1 : ℝ))).sub hp_m).mul hf_m)
  exact ((hV_m.comp (hnum.div hden)).mul (hden.div
    hf_m)).stronglyMeasurable.integral_prod_right'.measurable
variable (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ <
    1)
include hf hg hρ₀ hρ₁
private lemma step_Icc (i : Fin T) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : 𝒳) : shiryaevBeliefStep (f
    i x) (g i x) ρ p ∈ Icc (0 : ℝ) 1 := shiryaevBeliefStep_mem_Icc hρ₀ hρ₁ hp ((hf i).pos x).le
    ((hg i).pos x).le
private lemma step_den_pos (i : Fin T) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : 𝒳) : 0 <
    shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) * f i x :=
    shiryaevBeliefStep_denom_pos hρ₀ hρ₁ hp ((hf i).pos x) ((hg i).pos x)
private lemma exp_norm {M : ℝ} (i : Fin T) {V : ℝ → ℝ} (hV_bd : ∀ q ∈ Icc (0 : ℝ) 1, |V q| ≤ M) {p :
    ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : 𝒳) : ‖V (shiryaevBeliefStep (f i x) (g i x) ρ p) *
    (shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) * f i x)‖ ≤ max M 0 * (g i x + f i
    x) := by
  have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hp; have hwt := (step_den_pos hf hg hρ₀ hρ₁ i
    hp x).le; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt]
  exact mul_le_mul ((hV_bd _ (step_Icc hf hg hρ₀ hρ₁ i hp x)).trans (le_max_left _ _))
    (by nlinarith [hp'.1, hp'.2, ((hg i).pos x).le, ((hf i).pos x).le]) hwt (le_max_right _ _)
private lemma exp_int {M : ℝ} (i : Fin T) {V : ℝ → ℝ} (hV_m : Measurable V) (hV_bd : ∀ q ∈ Icc (0 :
    ℝ) 1, |V q| ≤ M) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : Integrable (fun x ↦ V (shiryaevBeliefStep (f
    i x) (g i x) ρ p) * (shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) * f i x)) μ :=
    by
  have h1 : Measurable (fun x ↦ shiryaevPriorStep ρ p * g i x) := measurable_const.mul (hg i).1
  have h2 : Measurable (fun x ↦ (1 - shiryaevPriorStep ρ p) * f i x) :=
    measurable_const.mul (hf i).1
  exact (((hg i).isDensity.integrable).add (hf i).isDensity.integrable).const_mul (max M 0)
    |>.mono' ((hV_m.comp (h1.div (h1.add h2))).mul (h1.add h2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ exp_norm hf hg hρ₀ hρ₁ i hV_bd hp x)
private lemma exp_bds {M : ℝ} (i : Fin T) {V : ℝ → ℝ} (hV_m : Measurable V) (hV_nn : ∀ q ∈ Icc (0 :
    ℝ) 1, 0 ≤ V q) (hV_le : ∀ q ∈ Icc (0 : ℝ) 1, V q ≤ M) (hM : 0 ≤ M) {p : ℝ} (hp : p ∈ Icc (0 :
    ℝ) 1) : 0 ≤ bellmanExpectOp μ f g ρ i V p ∧ bellmanExpectOp μ f g ρ i V p ≤ 2 * M := by
  have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hp
  refine ⟨integral_nonneg fun x ↦ mul_nonneg (hV_nn _ (step_Icc hf hg hρ₀ hρ₁ i hp x))
    (step_den_pos hf hg hρ₀ hρ₁ i hp x).le, ?_⟩
  have h1 : bellmanExpectOp μ f g ρ i V p ≤ ∫ x, M * (g i x + f i x) ∂μ := integral_mono (exp_int
    hf hg hρ₀ hρ₁ i hV_m
        (fun q hq ↦ by rw [abs_of_nonneg (hV_nn q hq)]; exact hV_le q hq) hp)
      (((hg i).isDensity.integrable.add (hf i).isDensity.integrable).const_mul M) fun x ↦
        mul_le_mul (hV_le _ (step_Icc hf hg hρ₀ hρ₁ i hp x))
          (by nlinarith [hp'.1, hp'.2, ((hg i).pos x).le, ((hf i).pos x).le])
          (step_den_pos hf hg hρ₀ hρ₁ i hp x).le hM
  rw [integral_const_mul, integral_add (hg i).isDensity.integrable (hf i).isDensity.integrable, (hg
    i).isDensity.integral_eq_one, (hf i).isDensity.integral_eq_one, mul_add_one] at h1
  linarith
private lemma conc_exp {M : ℝ} (i : Fin T) {V : ℝ → ℝ} (hV_m : Measurable V) (hV_bd : ∀ q ∈ Icc (0
    : ℝ) 1, |V q| ≤ M) (hV_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) V) : ConcaveOn ℝ (Icc (0 : ℝ) 1)
    (bellmanExpectOp μ f g ρ i V) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz : a * x + b * y ∈ Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hix := exp_int hf hg hρ₀ hρ₁ i hV_m hV_bd hx
  have hiy := exp_int hf hg hρ₀ hρ₁ i hV_m hV_bd hy
  simp only [smul_eq_mul, bellmanExpectOp_def]; rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add (hix.const_mul a) (hiy.const_mul b)]
  refine integral_mono ((hix.const_mul a).add (hiy.const_mul b)) (exp_int hf hg hρ₀ hρ₁ i hV_m
    hV_bd hz) fun ω ↦ ?_
  set fv := f i ω; set gv := g i ω; set z := a * x + b * y
  set wx := shiryaevPriorStep ρ x * gv + (1 - shiryaevPriorStep ρ x) * fv; set wy :=
    shiryaevPriorStep ρ y * gv + (1 - shiryaevPriorStep ρ y) * fv
  set wz := shiryaevPriorStep ρ z * gv + (1 - shiryaevPriorStep ρ z) * fv
  have hwx : 0 < wx := step_den_pos hf hg hρ₀ hρ₁ i hx ω
  have hwy : 0 < wy := step_den_pos hf hg hρ₀ hρ₁ i hy ω
  have hwz : 0 < wz := step_den_pos hf hg hρ₀ hρ₁ i hz ω
  have haff : shiryaevPriorStep ρ z = a * shiryaevPriorStep ρ x + b * shiryaevPriorStep ρ y := by
    simp only [shiryaevPriorStep_eq, z]; nlinarith
  have hwz_eq : wz = a * wx + b * wy := by
    simp only [wz, wx, wy, haff]; linear_combination -fv * hab
  have hcomb : (a * wx / wz) * shiryaevBeliefStep fv gv ρ x + (b * wy / wz) * shiryaevBeliefStep fv
    gv ρ y = shiryaevBeliefStep fv gv ρ z := by
    simp only [shiryaevBeliefStep_def]; change (a * wx / wz) * ((shiryaevPriorStep ρ x * gv) / wx)
      + (b * wy / wz) * ((shiryaevPriorStep ρ y * gv) / wy) = (shiryaevPriorStep ρ z * gv) / wz
    rw [show (a * wx / wz) * ((shiryaevPriorStep ρ x * gv) / wx) =
        (a * shiryaevPriorStep ρ x * gv) / wz by field_simp [hwx.ne', hwz.ne'],
      show (b * wy / wz) * ((shiryaevPriorStep ρ y * gv) / wy) =
        (b * shiryaevPriorStep ρ y * gv) / wz by field_simp [hwy.ne', hwz.ne'], ← add_div, haff]
    ring
  have hconc := hV_conc.2 (step_Icc hf hg hρ₀ hρ₁ i hx ω) (step_Icc hf hg hρ₀ hρ₁ i hy ω)
    (div_nonneg (mul_nonneg ha hwx.le) hwz.le) (div_nonneg (mul_nonneg hb hwy.le) hwz.le)
    (by rw [← add_div, ← hwz_eq, div_self hwz.ne'])
  simp only [smul_eq_mul] at hconc; rw [hcomb] at hconc
  have hmul := mul_le_mul_of_nonneg_right hconc hwz.le
  have hlhs : ((a * wx / wz) * V (shiryaevBeliefStep fv gv ρ x) + (b * wy / wz) * V
    (shiryaevBeliefStep fv gv ρ y)) * wz = a
    * (V (shiryaevBeliefStep fv gv ρ x) * wx) + b * (V (shiryaevBeliefStep fv gv ρ y) * wy) := by
    rw [add_mul, mul_right_comm (a * wx / wz), div_mul_cancel₀ _ hwz.ne', mul_right_comm (b * wy /
      wz), div_mul_cancel₀ _ hwz.ne']; ring
  linarith
private lemma cont_exp {M : ℝ} (i : Fin T) {V : ℝ → ℝ} (hV_m : Measurable V) (hV_bd : ∀ q ∈ Icc (0
    : ℝ) 1, |V q| ≤ M) (hV_cont : ContinuousOn V (Ioo (0 : ℝ) 1)) (hV_one : ContinuousWithinAt V
    (Icc 0 1) 1) : ContinuousOn (bellmanExpectOp μ f g ρ i V) (Icc (0 : ℝ) 1) := by
  refine continuousOn_of_dominated (bound := fun x ↦ max M 0 * (g i x + f i x)) (fun p hp ↦
    (exp_int hf hg hρ₀ hρ₁ i hV_m hV_bd hp).aestronglyMeasurable) (fun p hp ↦ ae_of_all _ fun x ↦
    exp_norm hf hg hρ₀ hρ₁ i hV_bd hp x) (((hg i).isDensity.integrable.add (hf
    i).isDensity.integrable).const_mul (max M 0)) (ae_of_all _ fun x ↦ ?_)
  have hp_c := (continuous_shiryaevPriorStep ρ).continuousOn (s := Icc (0 : ℝ) 1)
  have hwt_c : ContinuousOn (fun p ↦ shiryaevPriorStep ρ p * g i x + (1 - shiryaevPriorStep ρ p) *
    f i x) (Icc (0 : ℝ) 1) := (hp_c.mul continuousOn_const).add ((continuousOn_const.sub hp_c).mul
    continuousOn_const)
  have hstep_c : ContinuousOn (fun p ↦ shiryaevBeliefStep (f i x) (g i x) ρ p) (Icc 0 1) :=
    (hp_c.mul continuousOn_const).div hwt_c fun p hp ↦ (step_den_pos hf hg hρ₀ hρ₁ i hp x).ne'
  refine ContinuousOn.mul (fun p hp ↦ ?_) hwt_c
  have hpos : 0 < shiryaevBeliefStep (f i x) (g i x) ρ p := div_pos (mul_pos (shiryaevPriorStep_pos
    hρ₀ hρ₁.le hp.1) ((hg i).pos x)) (step_den_pos hf hg hρ₀ hρ₁ i hp x)
  rcases eq_or_lt_of_le (step_Icc hf hg hρ₀ hρ₁ i hp x).2 with h1 | hlt1
  · exact (by rw [h1]; exact hV_one : ContinuousWithinAt V (Icc (0 : ℝ) 1) _).comp (hstep_c p hp)
      fun q hq ↦ step_Icc hf hg hρ₀ hρ₁ i hq x
  · exact (hV_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨hpos, hlt1⟩)).continuousWithinAt.comp
      (hstep_c p hp) (mapsTo_univ _ _)
end StepBounds
variable {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
private abbrev nextSlot (i : Fin T) : Fin T := ⟨(i.1 + 1) % T, Nat.mod_lt _ (NeZero.pos T)⟩
private noncomputable abbrev avgLaw (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ : ℝ) : Measure (ℕ → 𝒳)
    := avgChangePointLaw μ f g (geomPrior ρ)
private lemma slotIdx_succ_eq {n : ℕ} (hn : 1 ≤ n) : slotIdx T (n + 1) = ⟨((slotIdx T n).1 + 1) % T,
    Nat.mod_lt _ (NeZero.pos T)⟩ := by
  ext; simp only [slotIdx_val, show n + 1 - 1 = (n - 1) + 1 by omega, Nat.mod_add_mod]
private noncomputable def bIter (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ lam : ℝ) :
    ℕ → Fin T → ℝ → ℝ
  | 0, _, p => lam * (1 - p)
  | k + 1, i, p => bellmanOp μ f g ρ lam i (bIter μ f g ρ lam k (nextSlot i)) p
private noncomputable def optVal (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ρ lam : ℝ) (i : Fin T)
    (p : ℝ) : ℝ := ⨅ k : ℕ, bIter μ f g ρ lam k i p
section PosBellman
variable (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ <
    1)
include hf hg hρ₀ hρ₁
private lemma int_comp {M : ℝ} {V : ℝ → ℝ} (hV_m : Measurable V) (hV_bd : ∀ q ∈ Icc (0 : ℝ) 1, |V
    q| ≤ M) (n : ℕ) : Integrable (fun ω ↦ V (shiryaevBelief f g ρ n ω)) (avgLaw μ f g ρ) := by
  let _ := isProbabilityMeasure_avgChangePointLaw (isChangePrior_geomPrior hρ₀ hρ₁) (fun i ↦ (hf
    i).isDensity) (fun i ↦ (hg i).isDensity)
  exact Integrable.of_bound (hV_m.comp ((m_bel_obs hf hg ρ n).mono ((obsFiltration 𝒳).le n)
    le_rfl)).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hV_bd _ (bel_Icc hf hg hρ₀ hρ₁ n ω))
private lemma int_bel (n : ℕ) : Integrable (shiryaevBelief f g ρ n) (avgLaw μ f g ρ) := int_comp hf
    hg hρ₀ hρ₁ (V := fun q : ℝ ↦ q) measurable_id
    (fun _ hq ↦ by rw [abs_of_nonneg hq.1]; exact hq.2) n
private lemma one_step_cond_exp {M : ℝ} {V : ℝ → ℝ} (hV_m : Measurable V) (hV_nn : ∀ q ∈ Icc (0 :
    ℝ) 1, 0 ≤ V q) (hV_le : ∀ q ∈ Icc (0 : ℝ) 1, V q ≤ M) (hM : 0 ≤ M) {n : ℕ} {B : Set (ℕ → 𝒳)}
    (hB : MeasurableSet[obsFiltration 𝒳 n] B) : ∫ ω in B, V (shiryaevBelief f g ρ (n + 1) ω)
    ∂avgLaw μ f g ρ = ∫ ω in B, bellmanExpectOp μ f g ρ (slotIdx T (n + 1)) V
      (shiryaevBelief f g ρ n ω) ∂avgLaw μ f g ρ := by
  let _ := isProbabilityMeasure_preChangeLaw (fun i ↦ (hf i).isDensity)
  let _ := isProbabilityMeasure_avgChangePointLaw (isChangePrior_geomPrior hρ₀ hρ₁) (fun i ↦ (hf
    i).isDensity) (fun i ↦ (hg i).isDensity)
  let P₀ := preChangeLaw μ f; let Pavg := avgLaw μ f g ρ
  let iN := slotIdx T (n + 1); let r := (Finset.Icc 1 n).restrict (π := fun _ : ℕ ↦ 𝒳)
  have hExp_m := exp_meas (ρ := ρ) hf hg iN hV_m; have hV_int := int_comp hf hg hρ₀ hρ₁ hV_m
    (fun q hq ↦ by rw [abs_of_nonneg (hV_nn q hq)]; exact hV_le q hq) (n + 1)
  have hExp_int := int_comp hf hg hρ₀ hρ₁ hExp_m (M := 2 * M) (fun q hq ↦ by
    have hb := exp_bds hf hg hρ₀ hρ₁ iN hV_m hV_nn hV_le hM hq
    rw [abs_of_nonneg hb.1]; exact hb.2) n
  have hlin_eq : ∫⁻ ω in B, ENNReal.ofReal (V (shiryaevBelief f g ρ (n + 1) ω)) ∂Pavg = ∫⁻ ω in B,
    ENNReal.ofReal (bellmanExpectOp μ f g ρ iN V (shiryaevBelief f g ρ n ω)) ∂Pavg := by
    have hm1 : Measurable[obsFiltration 𝒳 (n + 1)] (fun ω ↦ V (shiryaevBelief f g ρ (n + 1) ω)) :=
      hV_m.comp (m_bel_obs hf hg ρ (n + 1))
    have hm2 : Measurable[obsFiltration 𝒳 n] (fun ω ↦ bellmanExpectOp μ f g ρ iN V (shiryaevBelief
      f g ρ n ω)) := hExp_m.comp (m_bel_obs hf hg ρ n)
    rw [show Pavg = avgChangePointLaw μ f g (geomPrior ρ) from rfl, setLIntegral_avg_eq hf hg hρ₀
      hρ₁ ((obsFiltration 𝒳).mono (Nat.le_succ n) _ hB) hm1, setLIntegral_avg_eq hf hg hρ₀ hρ₁ hB
      hm2]
    have hfactor (ω : ℕ → 𝒳) : (sOdds f g ρ (n + 1) ω + (1 - ρ) ^ (n + 1)) * V (shiryaevBelief f g
      ρ (n + 1) ω) = (sOdds f g ρ n ω + (1 - ρ) ^ n) * (V (shiryaevBeliefStep (f iN (ω (n + 1))) (g
      iN (ω (n + 1))) ρ (shiryaevBelief f g ρ n ω)) * ((shiryaevPriorStep ρ (shiryaevBelief f g ρ n
      ω) * g iN (ω (n + 1)) + (1 - shiryaevPriorStep ρ (shiryaevBelief f g ρ n ω)) * f iN (ω (n +
      1))) / f iN (ω (n + 1)))) := by
      set S := sOdds f g ρ n ω; set q := (1 - ρ) ^ n
      set fv := f iN (ω (n + 1)); set gv := g iN (ω (n + 1))
      have hfv : fv ≠ 0 := ((hf iN).pos _).ne'
      have hSq : S + q ≠ 0 := (add_pos_of_nonneg_of_pos (sOdds_nonneg hρ₀ hρ₁
        (fun i ↦ (hf i).pos) (fun i ↦ (hg i).pos) n ω) (pow_pos (by linarith) n)).ne'
      have hprior : shiryaevPriorStep ρ (shiryaevBelief f g ρ n ω) = (S + q * ρ) / (S + q) := by
        rw [shiryaevBelief_eq_odds_div hρ₀ hρ₁ (fun i ↦ (hf i).pos) (fun i ↦ (hg i).pos),
          shiryaevPriorStep_def]
        change S / (S + q) + (1 - S / (S + q)) * ρ = (S + q * ρ) / (S + q); field_simp [hSq]; ring
      rw [shiryaevBelief_succ, sOdds_succ, hprior]
      change ((S + q * ρ) * (gv / fv) + (1 - ρ) ^ (n + 1)) * _ = (S + q) * (_ * (((S + q * ρ) / (S
        + q) * gv + (1 - (S + q * ρ) / (S + q)) * fv) / fv))
      rw [pow_succ (1 - ρ) n, show (S + q * ρ) * (gv / fv) + q * (1 - ρ) = (S + q) * (((S + q * ρ)
        / (S + q) * gv + (1 - (S + q * ρ) / (S + q)) * fv) / fv) by field_simp [hSq, hfv]; ring]
      ring
    obtain ⟨B₀, hB₀, rfl⟩ := measurableSet_obsFiltration_iff.mp hB
    let x₀ : 𝒳 := (Classical.choice (nonempty_of_isProbabilityMeasure (μ := P₀))) 0
    let extP : (Finset.Icc 1 n → 𝒳) → (ℕ → 𝒳) := fun y k ↦ if hk : k ∈ Finset.Icc 1 n then y ⟨k,
      hk⟩ else x₀
    have hext_m : Measurable extP := Measurable.of_eval fun k ↦ by
      by_cases hk : k ∈ Finset.Icc 1 n
      · simpa only [extP, dite_eq_left hk] using measurable_pi_apply (⟨k, hk⟩ : Finset.Icc 1 n)
      · simpa only [extP, dite_eq_right hk] using (measurable_const (a := x₀))
    have hbel_dep (ω) : shiryaevBelief f g ρ n ω = shiryaevBelief f g ρ n (extP (r ω)) := by
      suffices ∀ k ≤ n, shiryaevBelief f g ρ k ω = shiryaevBelief f g ρ k (extP (r ω)) from
        this n le_rfl
      intro k hk; induction k with
      | zero => rfl
      | succ j ih =>
        rw [shiryaevBelief_succ, shiryaevBelief_succ, ih (by omega)]
        simp only [extP, r, dite_eq_left (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hk⟩),
          Finset.restrict_def]
    have hodds_dep (ω) : sOdds f g ρ n ω = sOdds f g ρ n (extP (r ω)) := Finset.sum_congr rfl fun _
      hk ↦ congrArg _ (Finset.prod_congr rfl fun _ hj ↦ by
        simp only [extP, r, dite_eq_left (Finset.mem_Icc.mpr ⟨le_trans (Finset.mem_Icc.mp hk).1
          (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩), Finset.restrict_def])
    let W : (Finset.Icc 1 n → 𝒳) → ℝ := fun y ↦ sOdds f g ρ n (extP y) + (1 - ρ) ^ n
    let Pp : (Finset.Icc 1 n → 𝒳) → ℝ := fun y ↦ shiryaevBelief f g ρ n (extP y)
    let G : (Finset.Icc 1 n → 𝒳) × 𝒳 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (W q.1 * (V
      (shiryaevBeliefStep (f iN q.2) (g iN q.2) ρ (Pp q.1)) * ((shiryaevPriorStep ρ (Pp q.1) * g iN
      q.2 + (1 - shiryaevPriorStep ρ (Pp q.1)) * f iN q.2) / f iN q.2)))
    have hlaw_pair : P₀.map (fun ω : ℕ → 𝒳 ↦ (r ω, ω (n + 1))) = (P₀.map r).prod (densityMeasure μ
      (f iN)) := by
      let fac : ℕ → Measure 𝒳 := fun k ↦ if k = 0 then densityMeasure μ (f 0) else densityMeasure μ
        (f (slotIdx T k))
      have _ (k : ℕ) : IsProbabilityMeasure (fac k) := by
        dsimp only [fac]; split_ifs <;> exact (hf _).isDensity.isProbabilityMeasure_densityMeasure
      have hind : IndepFun r (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) (Measure.infinitePi fac) :=
        (TauCeti.Probability.indepFun_domRestrict_infinitePi fac
          (Set.disjoint_singleton_right.mpr (by simp))).comp
          (Measurable.of_eval (f := fun (y : ↥(Finset.Icc 1 n : Set ℕ) → 𝒳) (i : Finset.Icc 1 n) ↦
            y ⟨i.1, i.2⟩) fun i ↦ measurable_pi_apply (⟨i.1, i.2⟩ : ↥(Finset.Icc 1 n : Set ℕ)))
          (measurable_pi_apply (⟨n + 1, rfl⟩ : ↥({n + 1} : Set ℕ)))
      have hnext : (Measure.infinitePi fac).map (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) =
          densityMeasure μ (f iN) := by
        rw [Measure.infinitePi_map_eval]; simp only [fac, Nat.succ_ne_zero, ite_false, iN]
      simpa only [P₀, preChangeLaw_def, hnext] using hind.map_prod_eq_prod_map_map
        (Finset.measurable_restrict (Finset.Icc 1 n)).aemeasurable
        (measurable_pi_apply (n + 1)).aemeasurable
    have hW_m : Measurable W := ((m_sOdds (ρ := ρ) (fun i ↦ (hf i).measurable) (fun i ↦ (hg
      i).measurable) n).mono ((obsFiltration 𝒳).le n) le_rfl |>.comp hext_m).add measurable_const
    have hPp_m : Measurable Pp := (m_bel_obs hf hg ρ n).mono ((obsFiltration 𝒳).le n) le_rfl
      |>.comp hext_m
    have hG_m : Measurable G := by
      have hp_m : Measurable (fun q : (Finset.Icc 1 n → 𝒳) × 𝒳 ↦ shiryaevPriorStep ρ (Pp q.1)) :=
        (continuous_shiryaevPriorStep ρ).measurable.comp (hPp_m.comp measurable_fst)
      have hf_m : Measurable (fun q : (Finset.Icc 1 n → 𝒳) × 𝒳 ↦ f iN q.2) :=
        (hf iN).measurable.comp measurable_snd
      have hnum := hp_m.mul ((hg iN).measurable.comp measurable_snd)
      have hden := hnum.add (((measurable_const (a := (1 : ℝ))).sub hp_m).mul hf_m)
      exact ((hW_m.comp measurable_fst).mul ((hV_m.comp (hnum.div hden)).mul (hden.div
        hf_m))).ennreal_ofReal
    let _ := (hf iN).isDensity.isProbabilityMeasure_densityMeasure
    have hlhs : ∫⁻ ω in r ⁻¹' B₀, ENNReal.ofReal ((sOdds f g ρ (n + 1) ω + (1 - ρ) ^ (n + 1)) * V
      (shiryaevBelief f g ρ (n + 1) ω)) ∂P₀ = ∫⁻ q in B₀ ×ˢ Set.univ, G q ∂((P₀.map r).prod
      (densityMeasure μ (f iN))) := by
      rw [← hlaw_pair, setLIntegral_map (hB₀.prod MeasurableSet.univ) hG_m
        ((Finset.measurable_restrict (Finset.Icc 1 n)).prodMk (measurable_pi_apply (n + 1))),
        show (fun ω ↦ (r ω, ω (n + 1))) ⁻¹' (B₀ ×ˢ Set.univ) = r ⁻¹' B₀ by ext; simp]
      exact lintegral_congr fun ω ↦ by
        rw [hfactor ω]; simp only [G, W, Pp, ← hodds_dep ω, ← hbel_dep ω]
    have hinner (y : Finset.Icc 1 n → 𝒳) : ∫⁻ x, G (y, x) ∂densityMeasure μ (f iN) = ENNReal.ofReal
      (W y * bellmanExpectOp μ f g ρ iN V (Pp y)) := by
      have hW_nn : 0 ≤ W y := add_nonneg (sOdds_nonneg hρ₀ hρ₁ (fun i ↦ (hf i).pos)
        (fun i ↦ (hg i).pos) n _) (pow_nonneg (by linarith) n)
      have hP_Icc := bel_Icc hf hg hρ₀ hρ₁ n (extP y)
      rw [lintegral_densityMeasure (hf iN).measurable, ENNReal.ofReal_mul hW_nn,
        bellmanExpectOp_def, ofReal_integral_eq_lintegral_ofReal (exp_int hf hg hρ₀ hρ₁ iN hV_m
            (fun q hq ↦ by rw [abs_of_nonneg (hV_nn q hq)]; exact hV_le q hq) hP_Icc)
          (ae_of_all _ fun x ↦ mul_nonneg (hV_nn _ (step_Icc hf hg hρ₀ hρ₁ iN hP_Icc x))
            (step_den_pos hf hg hρ₀ hρ₁ iN hP_Icc x).le),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      have hfv := (hf iN).pos x; rw [← ENNReal.ofReal_mul hfv.le, ← ENNReal.ofReal_mul hW_nn]
      congr 1; field_simp [hfv.ne']; ring
    rw [show preChangeLaw μ f = P₀ from rfl, hlhs, setLIntegral_prod _ hG_m.aemeasurable]
    simp_rw [Measure.restrict_univ, hinner]
    rw [setLIntegral_map (f := fun y ↦ ENNReal.ofReal (W y * bellmanExpectOp μ f g ρ iN V (Pp y)))
      (g := r) hB₀ (hW_m.mul (hExp_m.comp hPp_m)).ennreal_ofReal (Finset.measurable_restrict
      (Finset.Icc 1 n))]
    exact lintegral_congr fun ω ↦ by simp only [W, Pp, ← hodds_dep ω, ← hbel_dep ω]
  have hof : ENNReal.ofReal (∫ ω in B, V (shiryaevBelief f g ρ (n + 1) ω) ∂Pavg) = ENNReal.ofReal
    (∫ ω in B, bellmanExpectOp μ f g ρ iN V (shiryaevBelief f g ρ n ω) ∂Pavg) := by
    rw [ofReal_integral_eq_lintegral_ofReal hV_int.integrableOn (ae_of_all _ fun ω ↦ hV_nn _
      (bel_Icc hf hg hρ₀ hρ₁ (n + 1) ω)), ofReal_integral_eq_lintegral_ofReal hExp_int.integrableOn
      (ae_of_all _ fun ω ↦ (exp_bds hf hg hρ₀ hρ₁ iN hV_m hV_nn hV_le hM (bel_Icc hf hg hρ₀ hρ₁ n
      ω)).1), hlin_eq]
  have htr := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg (((obsFiltration 𝒳).le n) _ hB) fun ω _ ↦ hV_nn _
    (bel_Icc hf hg hρ₀ hρ₁ (n + 1) ω)), ENNReal.toReal_ofReal (setIntegral_nonneg (((obsFiltration
    𝒳).le n) _ hB) fun ω _ ↦ (exp_bds hf hg hρ₀ hρ₁ iN hV_m hV_nn hV_le hM (bel_Icc hf hg hρ₀ hρ₁ n
    ω)).1)] at htr; exact htr
private lemma tendsto_tail_zero {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (hfin : (∑' n : ℕ,
    ENNReal.ofReal (∫ ω in {ω | (n : ℕ∞) < τ ω}, shiryaevBelief f g ρ n ω ∂avgLaw μ f g ρ)) ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ (avgLaw μ f g ρ).real {ω | (N : ℕ∞) ≤ τ ω}) atTop (𝓝 0) := by
  let Pavg := avgLaw μ f g ρ
  let _ := isProbabilityMeasure_avgChangePointLaw (isChangePrior_geomPrior hρ₀ hρ₁) (fun i ↦ (hf
    i).isDensity) (fun i ↦ (hg i).isDensity)
  have hterm_tend : Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : ℕ∞) < τ ω}, shiryaevBelief f g ρ n ω
    ∂Pavg) atTop (𝓝 0) := (ENNReal.summable_toReal hfin |>.congr fun n ↦ ENNReal.toReal_ofReal
    (setIntegral_nonneg (mSet_gt hτ n) fun ω _ ↦ (bel_Icc hf hg hρ₀ hρ₁ n ω).1)).tendsto_atTop_zero
  have heq_zero : Tendsto (fun n : ℕ ↦ Pavg.real {ω | τ ω = ((n + 1 : ℕ) : ℕ∞)}) atTop (𝓝 0) := by
    have htsum_ne : (∑' n : ℕ, Pavg {ω | τ ω = (n : ℕ∞)}) ≠ ⊤ := by
      rw [← measure_iUnion (disj_eq τ) (mSet_eq hτ)]; exact measure_ne_top Pavg _
    exact (ENNReal.summable_toReal htsum_ne).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hbound (n : ℕ) : Pavg.real {ω | ((n + 1 : ℕ) : ℕ∞) ≤ τ ω} ≤ (∫ ω in
      {ω | ((n + 1 : ℕ) : ℕ∞) < τ ω}, shiryaevBelief f g ρ (n + 1) ω ∂Pavg +
      Pavg.real {ω | τ ω = ((n + 1 : ℕ) : ℕ∞)}) / ρ := by
    rw [le_div_iff₀ hρ₀, mul_comm]
    have hgt_eq : {ω : ℕ → 𝒳 | (n : ℕ∞) < τ ω} = {ω | ((n + 1 : ℕ) : ℕ∞) ≤ τ ω} := Set.ext fun ω ↦
      lt_iff_succ n (τ ω)
    rw [← hgt_eq]
    have hbe_id (ω) : bellmanExpectOp μ f g ρ (slotIdx T (n + 1)) (fun q ↦ q) (shiryaevBelief f g ρ
      n ω) = shiryaevPriorStep ρ (shiryaevBelief f g ρ n ω) := by
      rw [bellmanExpectOp_def, show (fun x ↦ shiryaevBeliefStep (f (slotIdx T (n + 1)) x) (g
        (slotIdx T (n + 1)) x) ρ (shiryaevBelief f g ρ n ω) * (shiryaevPriorStep ρ (shiryaevBelief
        f g ρ n ω) * g (slotIdx T (n + 1)) x + (1 - shiryaevPriorStep ρ (shiryaevBelief f g ρ n ω))
        * f (slotIdx T (n + 1)) x)) = fun x ↦ shiryaevPriorStep ρ (shiryaevBelief f g ρ n ω) * g
        (slotIdx T (n + 1)) x from funext fun x ↦ by rw [shiryaevBeliefStep_def, div_mul_cancel₀ _
          (step_den_pos hf hg hρ₀ hρ₁ _ (bel_Icc hf hg hρ₀ hρ₁ n ω) x).ne'],
        integral_const_mul, (hg _).isDensity.integral_eq_one, mul_one]
    have hlb : ρ * Pavg.real {ω | (n : ℕ∞) < τ ω} ≤ ∫ ω in {ω | (n : ℕ∞) < τ ω}, shiryaevBelief f g
      ρ (n + 1) ω ∂Pavg := by
      have hstep := one_step_cond_exp hf hg hρ₀ hρ₁ (V := fun q : ℝ ↦ q) measurable_id (fun _ hq ↦
        hq.1) (fun _ hq ↦ hq.2) zero_le_one (mObs_gt hτ n)
      rw [show ∫ ω in {ω | (n : ℕ∞) < τ ω}, shiryaevBelief f g ρ (n + 1) ω ∂Pavg = ∫ ω in {ω | (n :
        ℕ∞) < τ ω}, bellmanExpectOp μ f g ρ (slotIdx T (n + 1)) (fun q ↦ q) (shiryaevBelief f g ρ n
        ω) ∂Pavg from hstep]
      have hI := int_comp hf hg hρ₀ hρ₁ (continuous_shiryaevPriorStep ρ).measurable (M := 1)
        (fun q hq ↦ by
          have hp' := shiryaevPriorStep_mem_Icc hρ₀.le hρ₁.le hq
          rw [abs_of_nonneg hp'.1]; exact hp'.2) n
      simp_rw [hbe_id]
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
        (integrable_const ρ).integrableOn hI.integrableOn (mSet_gt hτ n) fun ω _ ↦ by
          rw [shiryaevPriorStep_def]
          nlinarith [(bel_Icc hf hg hρ₀ hρ₁ n ω).1, (bel_Icc hf hg hρ₀ hρ₁ n ω).2]
    refine hlb.trans ?_
    have hbel1 := int_bel hf hg hρ₀ hρ₁ (n + 1)
    have hdisj : Disjoint {ω : ℕ → 𝒳 | τ ω = ((n + 1 : ℕ) : ℕ∞)} {ω | ((n + 1 : ℕ) : ℕ∞) < τ ω} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h2) h1.symm
    rw [show {ω : ℕ → 𝒳 | (n : ℕ∞) < τ ω} = {ω | τ ω = ((n + 1 : ℕ) : ℕ∞)} ∪ {ω | ((n + 1 : ℕ) :
      ℕ∞) < τ ω} by
        ext ω; rw [hgt_eq]; simp only [mem_ofPred_eq, mem_union, le_iff_eq_or_lt, eq_comm],
      setIntegral_union hdisj (mSet_gt hτ (n + 1)) hbel1.integrableOn hbel1.integrableOn, add_comm]
    exact add_le_add_right (by
      simpa only [setIntegral_const, smul_eq_mul, mul_one] using setIntegral_mono_on
        hbel1.integrableOn (integrable_const (1 : ℝ)).integrableOn (mSet_eq hτ (n + 1)) fun ω _ ↦
        (bel_Icc hf hg hρ₀ hρ₁ (n + 1) ω).2) _
  exact (tendsto_add_atTop_iff_nat 1).mp (squeeze_zero (fun _ ↦ measureReal_nonneg) hbound
    (by simpa using ((hterm_tend.comp (tendsto_add_atTop_nat 1)).add heq_zero).div_const ρ))
variable {lam : ℝ}
private lemma bIt_p (hlam : 0 < lam) : ∀ k : ℕ, ∀ i : Fin T, (∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ bIter μ f g
    ρ lam k i p ∧ bIter μ f g ρ lam k i p ≤ lam * (1 - p)) ∧ ConcaveOn ℝ (Icc (0 : ℝ) 1) (bIter μ f
    g ρ lam k i) ∧ Measurable (bIter μ f g ρ lam k i) := by
  have haff : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun p : ℝ ↦ lam * (1 - p)) :=
    ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
  intro k; induction k with
  | zero => intro _; exact ⟨fun _ hp ↦ ⟨mul_nonneg hlam.le (sub_nonneg.mpr hp.2), le_rfl⟩, haff,
      show Measurable (fun p : ℝ ↦ lam * (1 - p)) by fun_prop⟩
  | succ k ih =>
    intro i; obtain ⟨hbd, hconc, hmeas⟩ := ih (nextSlot i)
    have hV_bd (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
        |bIter μ f g ρ lam k (nextSlot i) q| ≤ lam := by
      rw [abs_of_nonneg (hbd q hq).1]; exact (hbd q hq).2.trans (by nlinarith [hq.1])
    refine ⟨fun p hp ↦ ⟨le_min (mul_nonneg hlam.le (sub_nonneg.mpr hp.2)) (add_nonneg hp.1 (exp_bds
      hf hg hρ₀ hρ₁ (nextSlot i) hmeas
          (fun q hq ↦ (hbd q hq).1) (fun q hq ↦ (hbd q hq).2.trans (by nlinarith [hq.1]))
          hlam.le hp).1), min_le_left _ _⟩,
      haff.inf ((concaveOn_id (convex_Icc (0 : ℝ) 1)).add (conc_exp hf hg hρ₀ hρ₁ (nextSlot i)
        hmeas hV_bd hconc)),
      (measurable_const.mul (measurable_const.sub measurable_id)).min (measurable_id.add (exp_meas
        hf hg (nextSlot i) hmeas))⟩
private lemma bIt_abs (hlam : 0 < lam) (k : ℕ) (i : Fin T) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |bIter μ f g ρ lam k i q| ≤ lam := by
  have hbd := (bIt_p hf hg hρ₀ hρ₁ hlam k i).1 q hq
  rw [abs_of_nonneg hbd.1]; exact hbd.2.trans (by nlinarith [hq.1])
private lemma bIt_anti (hlam : 0 < lam) : ∀ k : ℕ, ∀ i : Fin T, ∀ p ∈ Icc (0 : ℝ) 1, bIter μ f g ρ
    lam (k + 1) i p ≤ bIter μ f g ρ lam k i p := by
  intro k; induction k with
  | zero => intro _ _ _; exact min_le_left _ _
  | succ k ih =>
    intro i p hp; refine min_le_min le_rfl (add_le_add_right (integral_mono (exp_int hf hg hρ₀ hρ₁
      (nextSlot i) (bIt_p hf hg hρ₀ hρ₁ hlam (k + 1) (nextSlot i)).2.2 (fun _ hq ↦ bIt_abs hf hg
      hρ₀ hρ₁ hlam (k + 1) (nextSlot i) hq) hp) (exp_int hf hg hρ₀ hρ₁ (nextSlot i) (bIt_p hf hg
      hρ₀ hρ₁ hlam k (nextSlot i)).2.2 (fun _ hq ↦ bIt_abs hf hg hρ₀ hρ₁ hlam k (nextSlot i) hq)
      hp) fun x ↦ mul_le_mul_of_nonneg_right (ih (nextSlot i) _ (step_Icc hf hg hρ₀ hρ₁ _ hp x))
      (step_den_pos hf hg hρ₀ hρ₁ _ hp x).le) p)
private lemma optVal_props (hlam : 0 < lam) (i : Fin T) : (∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ optVal μ f g ρ
    lam i p ∧ optVal μ f g ρ lam i p ≤ lam * (1 - p)) ∧ ConcaveOn ℝ (Icc (0 : ℝ) 1) (optVal μ f g ρ
    lam i) ∧ Measurable (optVal μ f g ρ lam i) ∧ (∀ p ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ bIter μ f g
    ρ lam k i p) atTop (𝓝 (optVal μ f g ρ lam i p))) := by
  have hanti (p) (hp : p ∈ Icc (0 : ℝ) 1) : Antitone (fun k ↦ bIter μ f g ρ lam k i p) :=
    antitone_nat_of_succ_le fun k ↦ bIt_anti hf hg hρ₀ hρ₁ hlam k i p hp
  have hbdd (p) (hp : p ∈ Icc (0 : ℝ) 1) : BddBelow (range (fun k ↦ bIter μ f g ρ lam k i p)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact ((bIt_p hf hg hρ₀ hρ₁ hlam k i).1 p hp).1⟩
  refine ⟨fun p hp ↦ ⟨le_ciInf fun k ↦ ((bIt_p hf hg hρ₀ hρ₁ hlam k i).1 p hp).1, ciInf_le (hbdd p
    hp) 0⟩, ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩, Measurable.iInf fun k ↦ (bIt_p hf
    hg hρ₀ hρ₁ hlam k i).2.2, fun p hp ↦ tendsto_atTop_ciInf (hanti p hp) (hbdd p hp)⟩
  simp only [smul_eq_mul]; refine le_ciInf fun k ↦ ?_
  have hk := (bIt_p hf hg hρ₀ hρ₁ hlam k i).2.1.2 hx hy ha hb hab; simp only [smul_eq_mul] at hk
  have hx_le : optVal μ f g ρ lam i x ≤ bIter μ f g ρ lam k i x := ciInf_le (hbdd x hx) k
  have hy_le : optVal μ f g ρ lam i y ≤ bIter μ f g ρ lam k i y := ciInf_le (hbdd y hy) k
  nlinarith
private lemma optVal_abs_le (hlam : 0 < lam) (i : Fin T) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |optVal μ f g ρ lam i q| ≤ lam := by
  have hbd := (optVal_props hf hg hρ₀ hρ₁ hlam i).1 q hq
  rw [abs_of_nonneg hbd.1]; exact hbd.2.trans (by nlinarith [hq.1])
private lemma optVal_fp (hlam : 0 < lam) (i : Fin T) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : optVal μ f
    g ρ lam i p = bellmanOp μ f g ρ lam i (optVal μ f g ρ lam (nextSlot i)) p := by
  have hlim_exp : Tendsto (fun k ↦ bellmanExpectOp μ f g ρ (nextSlot i) (bIter μ f g ρ lam k
    (nextSlot i)) p) atTop (𝓝 (bellmanExpectOp μ f g ρ (nextSlot i) (optVal μ f g ρ lam (nextSlot
    i)) p)) := tendsto_integral_of_dominated_convergence (fun x ↦ max lam 0 * (g (nextSlot i) x + f
    (nextSlot i) x)) (fun k ↦ (exp_int hf hg hρ₀ hρ₁ (nextSlot i) (bIt_p hf hg hρ₀ hρ₁ hlam k
    (nextSlot i)).2.2 (fun _ hq ↦ bIt_abs hf hg hρ₀ hρ₁ hlam k (nextSlot i) hq)
    hp).aestronglyMeasurable) (((hg _).isDensity.integrable.add (hf
    _).isDensity.integrable).const_mul (max lam 0)) (fun k ↦ ae_of_all _ fun x ↦ exp_norm hf hg hρ₀
    hρ₁ (nextSlot i) (fun _ hq ↦ bIt_abs hf hg hρ₀ hρ₁ hlam k (nextSlot i) hq) hp x) (ae_of_all _
    fun x ↦ ((optVal_props hf hg hρ₀ hρ₁ hlam (nextSlot i)).2.2.2 _ (step_Icc hf hg hρ₀ hρ₁ _ hp
    x)).mul_const _)
  exact tendsto_nhds_unique (((optVal_props hf hg hρ₀ hρ₁ hlam i).2.2.2 p hp).comp
    (tendsto_add_atTop_nat 1)) (tendsto_const_nhds.min (tendsto_const_nhds.add hlim_exp))
private lemma int_opt (hlam : 0 < lam) (i : Fin T) (n : ℕ) : Integrable (fun ω ↦ optVal μ f g ρ lam
    i (shiryaevBelief f g ρ n ω)) (avgLaw μ f g ρ) := int_comp hf hg hρ₀ hρ₁ (optVal_props hf hg
    hρ₀ hρ₁ hlam i).2.2.1 (fun _ hq ↦ optVal_abs_le hf hg hρ₀ hρ₁ hlam i hq) n
private lemma int_exp_opt (hlam : 0 < lam) (i : Fin T) (n : ℕ) : Integrable (fun ω ↦ bellmanExpectOp
    μ f g ρ i (optVal μ f g ρ lam i) (shiryaevBelief f g ρ n ω)) (avgLaw μ f g ρ) := by
  obtain ⟨hbd, _, hm, _⟩ := optVal_props hf hg hρ₀ hρ₁ hlam i
  exact int_comp hf hg hρ₀ hρ₁ (exp_meas hf hg i hm) (M := 2 * lam) (fun _ hq ↦ by
      have hb := exp_bds hf hg hρ₀ hρ₁ i hm (fun r hr ↦ (hbd r hr).1)
        (fun r hr ↦ (hbd r hr).2.trans (by nlinarith [hr.1])) hlam.le hq
      rw [abs_of_nonneg hb.1]; exact hb.2) n
private lemma horiz_rel (hlam : 0 < lam) {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ)
    (R : ℝ → ℝ → Prop) (hR_refl : ∀ x, R x x) (hR_trans : ∀ {x y z}, R x y → R y z → R x z)
    (hR_add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d))
    (hstep1 : ∀ k : ℕ, 1 ≤ k → R (∫ ω in {ω | τ ω = (k : ℕ∞)}, optVal μ f g ρ lam (slotIdx T k)
      (shiryaevBelief f g ρ k ω) ∂avgLaw μ f g ρ) (∫ ω in {ω | τ ω = (k : ℕ∞)},
      lam * (1 - shiryaevBelief f g ρ k ω) ∂avgLaw μ f g ρ))
    (hstep2 : ∀ k : ℕ, 1 ≤ k → R (∫ ω in {ω | (k : ℕ∞) < τ ω}, optVal μ f g ρ lam (slotIdx T k)
      (shiryaevBelief f g ρ k ω) ∂avgLaw μ f g ρ) (∫ ω in {ω | (k : ℕ∞) < τ ω},
      (shiryaevBelief f g ρ k ω + bellmanExpectOp μ f g ρ (slotIdx T (k + 1))
        (optVal μ f g ρ lam (slotIdx T (k + 1))) (shiryaevBelief f g ρ k ω)) ∂avgLaw μ f g ρ)) :
    ∀ N : ℕ, 1 ≤ N → R (bellmanExpectOp μ f g ρ 0 (optVal μ f g ρ lam 0) 0)
      ((∑ n ∈ Finset.Ico 1 N, ∫ ω in {ω | (n : ℕ∞) < τ ω}, shiryaevBelief f g ρ n ω
        ∂avgLaw μ f g ρ) + (∑ n ∈ Finset.Ico 1 N, ∫ ω in {ω | τ ω = (n : ℕ∞)},
        lam * (1 - shiryaevBelief f g ρ n ω) ∂avgLaw μ f g ρ) +
      ∫ ω in {ω | (N : ℕ∞) ≤ τ ω}, optVal μ f g ρ lam (slotIdx T N) (shiryaevBelief f g ρ N ω)
        ∂avgLaw μ f g ρ) := by
  let _ := isProbabilityMeasure_avgChangePointLaw (isChangePrior_geomPrior hρ₀ hρ₁) (fun i ↦ (hf
    i).isDensity) (fun i ↦ (hg i).isDensity)
  intro N hN; induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.cast_one, slotIdx_one]
    rw [Set.eq_univ_of_forall (s := {ω : ℕ → 𝒳 | (1 : ℕ∞) ≤ τ ω}) hτ.one_le, Measure.restrict_univ]
    obtain ⟨hbd, _, hm, _⟩ := optVal_props hf hg hρ₀ hρ₁ hlam 0
    have h0 := one_step_cond_exp hf hg hρ₀ hρ₁ hm (fun q hq ↦ (hbd q hq).1)
      (fun q hq ↦ (hbd q hq).2.trans (by nlinarith [hq.1])) hlam.le (n := 0) MeasurableSet.univ
    simp only [zero_add, slotIdx_one, shiryaevBelief_zero, Measure.restrict_univ, integral_const,
      smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at h0
    rw [h0]; exact hR_refl _
  | succ k hk ih =>
    rw [show Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) by ext; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    obtain ⟨hbd_n, _, hm_n, _⟩ := optVal_props hf hg hρ₀ hρ₁ hlam (slotIdx T (k + 1))
    have hopt := int_opt hf hg hρ₀ hρ₁ hlam (slotIdx T k) k
    have hgt_eq : {ω : ℕ → 𝒳 | (k : ℕ∞) < τ ω} = {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω} := Set.ext fun ω ↦
      lt_iff_succ k (τ ω)
    have hdisj : Disjoint {ω : ℕ → 𝒳 | τ ω = (k : ℕ∞)} {ω | (k : ℕ∞) < τ ω} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (ne_of_lt h2) h1.symm
    have hsplit : ∫ ω in {ω | (k : ℕ∞) ≤ τ ω}, optVal μ f g ρ lam (slotIdx T k) (shiryaevBelief f g
      ρ k ω) ∂avgLaw μ f g ρ = (∫ ω in {ω | τ ω = (k : ℕ∞)}, optVal μ f g ρ lam (slotIdx T k)
      (shiryaevBelief f g ρ k ω) ∂avgLaw μ f g ρ) + (∫ ω in {ω | (k : ℕ∞) < τ ω}, optVal μ f g ρ
      lam (slotIdx T k) (shiryaevBelief f g ρ k ω) ∂avgLaw μ f g ρ) := by
      rw [show {ω : ℕ → 𝒳 | (k : ℕ∞) ≤ τ ω} = {ω | τ ω = (k : ℕ∞)} ∪ {ω | (k : ℕ∞) < τ ω} by
          ext ω; simp only [mem_ofPred_eq, mem_union, le_iff_eq_or_lt, eq_comm],
        setIntegral_union hdisj (mSet_gt hτ k) hopt.integrableOn hopt.integrableOn]
    have hcont : ∫ ω in {ω | (k : ℕ∞) < τ ω}, (shiryaevBelief f g ρ k ω + bellmanExpectOp μ f g ρ
      (slotIdx T (k + 1)) (optVal μ f g ρ lam (slotIdx T (k + 1))) (shiryaevBelief f g ρ k ω))
      ∂avgLaw μ f g ρ = (∫ ω in {ω | (k : ℕ∞) < τ ω}, shiryaevBelief f g ρ k ω ∂avgLaw μ f g ρ) +
      (∫ ω in {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω}, optVal μ f g ρ lam (slotIdx T (k + 1))
      (shiryaevBelief f g ρ (k + 1) ω) ∂avgLaw μ f g ρ) := by
      rw [integral_add (int_bel hf hg hρ₀ hρ₁ k).integrableOn (int_exp_opt hf hg hρ₀ hρ₁ hlam
        (slotIdx T (k + 1)) k).integrableOn, ← hgt_eq, one_step_cond_exp hf hg hρ₀ hρ₁ hm_n
        (fun q hq ↦ (hbd_n q hq).1) (fun q hq ↦ (hbd_n q hq).2.trans (by nlinarith [hq.1]))
        hlam.le (mObs_gt hτ k)]
    refine hR_trans ih ?_
    convert hR_add (hR_refl _) (hsplit.symm ▸ hR_add (hstep1 k hk) (hcont ▸ hstep2 k hk)) using 1
    ring
private lemma pomdpRisk_eq_tsum (hlam : 0 ≤ lam) {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) :
    shiryaevPOMDPRisk μ f g ρ lam τ = (∑' n : ℕ, ENNReal.ofReal (∫ ω in {ω | (n : ℕ∞) < τ ω},
    shiryaevBelief f g ρ n ω ∂avgLaw μ f g ρ)) + (∑' n : ℕ, ENNReal.ofReal (∫ ω in {ω | τ ω = (n :
    ℕ∞)}, lam * (1 - shiryaevBelief f g ρ n ω) ∂avgLaw μ f g ρ)) := by
  rw [pomdpRisk_split (fun i ↦ (hf i).measurable) (fun i ↦ (hg i).measurable) hτ]; congr 1
  · exact tsum_congr fun n ↦ (ofReal_integral_eq_lintegral_ofReal (int_bel hf hg hρ₀ hρ₁
      n).integrableOn (ae_of_all _ fun ω ↦ (bel_Icc hf hg hρ₀ hρ₁ n ω).1)).symm
  · refine tsum_congr fun n ↦ ?_
    have hI := int_comp hf hg hρ₀ hρ₁ (V := fun q ↦ lam * (1 - q)) (by fun_prop) (M := lam)
      (fun q hq ↦ by rw [abs_of_nonneg (mul_nonneg hlam (sub_nonneg.mpr hq.2))]; nlinarith [hq.1]) n
    exact (ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ fun ω ↦ mul_nonneg hlam
      (sub_nonneg.mpr (bel_Icc hf hg hρ₀ hρ₁ n ω).2))).symm
end PosBellman
end PrivateBellman
/-- Exact optimality of a periodic-threshold stopping rule for the relaxed geometric-prior Bayesian
change-point problem (dynamic programming via periodic Bellman fixed point). -/
theorem exists_periodicThresholds_optimal {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    {ρ lam : ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (hlam : 0 < lam) : ∃ A : Fin T → ℝ, (∀ i, 0 ≤ A i) ∧ IsObsStoppingTime
    (periodicShiryaevStoppingTime f g ρ A) ∧ (∀ τ : (ℕ → 𝒳) → ℕ∞, IsObsStoppingTime τ →
    shiryaevPOMDPRisk μ f g ρ lam (periodicShiryaevStoppingTime f g ρ A) ≤ shiryaevPOMDPRisk μ f g
    ρ lam τ) ∧ (∀ τ : (ℕ → 𝒳) → ℕ∞, IsObsStoppingTime τ → bayesianShiryaevRisk μ f g (geomPrior ρ)
    lam (periodicShiryaevStoppingTime f g ρ A) ≤ bayesianShiryaevRisk μ f g (geomPrior ρ) lam τ) :=
    by
  let _ := isProbabilityMeasure_avgChangePointLaw (isChangePrior_geomPrior hρ₀ hρ₁) (fun i ↦ (hf
    i).isDensity) (fun i ↦ (hg i).isDensity)
  let D : Fin T → ℝ → ℝ := fun i p ↦ p + bellmanExpectOp μ f g ρ (nextSlot i) (optVal μ f g ρ lam
    (nextSlot i)) p - lam * (1 - p)
  have hD_props (i : Fin T) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (D i) ∧ ContinuousOn (D i) (Icc (0 : ℝ)
    1) ∧ 0 < D i 1 := by
    obtain ⟨hbd, hconc, hm, _⟩ := optVal_props hf hg hρ₀ hρ₁ hlam (nextSlot i)
    have hV_bd : ∀ q ∈ Icc (0 : ℝ) 1, |optVal μ f g ρ lam (nextSlot i) q| ≤ lam := fun _ hq ↦
      optVal_abs_le hf hg hρ₀ hρ₁ hlam (nextSlot i) hq
    have hV_one : ContinuousWithinAt (optVal μ f g ρ lam (nextSlot i)) (Icc (0 : ℝ) 1) 1 := by
      rw [ContinuousWithinAt, show optVal μ f g ρ lam (nextSlot i) 1 = 0 by
        linarith [hbd 1 ⟨zero_le_one, le_rfl⟩]]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ((show Continuous (fun q : ℝ ↦ lam * (1 - q)) by fun_prop).tendsto
          (1 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun q hq ↦ (hbd q hq).1)
        (eventually_nhdsWithin_of_forall fun q hq ↦ (hbd q hq).2)
    have hD_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (D i) := by
      rw [show D i = (fun p ↦ p - lam * (1 - p)) + bellmanExpectOp μ f g ρ (nextSlot i) (optVal μ f
        g ρ lam (nextSlot i)) from funext fun p ↦ by simp only [D, Pi.add_apply]; ring]
      exact ConcaveOn.add ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ hab ↦ by
        simp only [smul_eq_mul]; nlinarith⟩ (conc_exp hf hg hρ₀ hρ₁ (nextSlot i) hm hV_bd hconc)
    refine ⟨hD_conc, (continuousOn_id.add (cont_exp hf hg hρ₀ hρ₁ (nextSlot i) hm hV_bd
      (by simpa only [interior_Icc] using hconc.continuousOn_interior) hV_one)).sub
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)), ?_⟩
    have hnn := (exp_bds hf hg hρ₀ hρ₁ (nextSlot i) hm (fun q hq ↦ (hbd q hq).1)
      (fun q hq ↦ (hbd q hq).2.trans (by nlinarith [hq.1])) hlam.le ⟨zero_le_one, le_rfl⟩).1
    simp only [D]; linarith
  let A : Fin T → ℝ := fun i ↦ sInf {p ∈ Icc (0 : ℝ) 1 | 0 ≤ D i p}
  have hA_mem (i : Fin T) : A i ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ D i (A i) := ((hD_props
    i).2.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem ⟨1, ⟨zero_le_one,
    le_rfl⟩, (hD_props i).2.2.le⟩ ⟨0, fun _ hp ↦ hp.1.1⟩
  have hA_iff (i : Fin T) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : A i ≤ p ↔ lam * (1 - p) ≤ p +
    bellmanExpectOp μ f g ρ (nextSlot i) (optVal μ f g ρ lam (nextSlot i)) p := by
    obtain ⟨hconc, _, h1⟩ := hD_props i; have hA_m := hA_mem i; constructor
    · intro hAp
      have hD_nn : 0 ≤ D i p := by
        rcases eq_or_lt_of_le hAp with rfl | hlt
        · exact hA_m.2
        · rcases eq_or_lt_of_le hp.2 with rfl | hlt1
          · exact h1.le
          · have hden : 0 < 1 - A i := by linarith
            set t := (p - A i) / (1 - A i); have ht₀ : 0 ≤ t := div_nonneg (by linarith) hden.le
            have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
            have hcomb : (1 - t) * A i + t * 1 = p := by
              change (1 - (p - A i) / (1 - A i)) * A i + (p - A i) / (1 - A i) * 1 = p
              field_simp [hden.ne']; ring
            have hc := hconc.2 hA_m.1 ⟨zero_le_one, le_rfl⟩ ht₁ ht₀ (by ring)
            simp only [smul_eq_mul] at hc; rw [hcomb] at hc; nlinarith [hA_m.2, h1.le]
      simp only [D] at hD_nn; linarith
    · intro hle; exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨hp, by simp only [D]; linarith⟩
  have hnn1 {τ} (hτ : IsObsStoppingTime τ) (n : ℕ) : 0 ≤ ∫ ω in {ω | (n : ℕ∞) < τ ω},
    shiryaevBelief f g ρ n ω ∂avgLaw μ f g ρ := setIntegral_nonneg (mSet_gt hτ n) fun ω _ ↦
    (bel_Icc hf hg hρ₀ hρ₁ n ω).1
  have hnn2 {τ} (hτ : IsObsStoppingTime τ) (n : ℕ) : 0 ≤ ∫ ω in {ω | τ ω = (n : ℕ∞)}, lam * (1 -
    shiryaevBelief f g ρ n ω) ∂avgLaw μ f g ρ := setIntegral_nonneg (mSet_eq hτ n) fun ω _ ↦
    mul_nonneg hlam.le (sub_nonneg.mpr (bel_Icc hf hg hρ₀ hρ₁ n ω).2)
  let τStar := periodicShiryaevStoppingTime f g ρ A
  have hτStar := isObsStoppingTime_periodicShiryaevStoppingTime (fun i ↦ (hf i).measurable) (fun i
    ↦ (hg i).measurable) ρ A
  have hlower (τ : (ℕ → 𝒳) → ℕ∞) (hτ : IsObsStoppingTime τ) : ENNReal.ofReal (bellmanExpectOp μ f g
    ρ 0 (optVal μ f g ρ lam 0) 0) ≤ shiryaevPOMDPRisk μ f g ρ lam τ := by
    rw [pomdpRisk_eq_tsum hf hg hρ₀ hρ₁ hlam.le hτ]
    by_cases htop : (∑' n : ℕ, ENNReal.ofReal (∫ ω in {ω | (n : ℕ∞) < τ ω}, shiryaevBelief f g ρ n
      ω ∂avgLaw μ f g ρ)) + (∑' n : ℕ, ENNReal.ofReal (∫ ω in {ω | τ ω = (n : ℕ∞)}, lam * (1 -
      shiryaevBelief f g ρ n ω) ∂avgLaw μ f g ρ)) = ⊤
    · rw [htop]; exact le_top
    have hrem_zero : Tendsto (fun N : ℕ ↦ ∫ ω in {ω | (N : ℕ∞) ≤ τ ω}, optVal μ f g ρ lam (slotIdx
      T N) (shiryaevBelief f g ρ N ω) ∂avgLaw μ f g ρ) atTop (𝓝 0) := squeeze_zero (fun N ↦
      setIntegral_nonneg (mSet_le hτ N) fun ω _ ↦ ((optVal_props hf hg hρ₀ hρ₁ hlam (slotIdx T
      N)).1 _ (bel_Icc hf hg hρ₀ hρ₁ N ω)).1) (fun N ↦ by
        simpa only [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on (int_opt
          hf hg hρ₀ hρ₁ hlam (slotIdx T N) N).integrableOn (integrable_const lam).integrableOn
          (mSet_le hτ N) fun ω _ ↦ ((optVal_props hf hg hρ₀ hρ₁ hlam (slotIdx T N)).1 _ (bel_Icc
          hf hg hρ₀ hρ₁ N ω)).2.trans (by nlinarith [(bel_Icc hf hg hρ₀ hρ₁ N ω).1]))
      (by simpa using (tendsto_tail_zero hf hg hρ₀ hρ₁ hτ
        (fun h ↦ htop (by rw [h]; simp))).const_mul lam)
    have hfin_ineq := horiz_rel hf hg hρ₀ hρ₁ hlam hτ (· ≤ ·) (fun _ ↦ le_rfl) le_trans add_le_add
      (fun k _ ↦ setIntegral_mono_on (int_opt hf hg hρ₀ hρ₁ hlam (slotIdx T k) k).integrableOn
      (((integrable_const (1 : ℝ)).sub (int_bel hf hg hρ₀ hρ₁ k)).const_mul lam).integrableOn
      (mSet_eq hτ k) fun ω _ ↦ ((optVal_props hf hg hρ₀ hρ₁ hlam (slotIdx T k)).1 _ (bel_Icc hf hg
      hρ₀ hρ₁ k ω)).2) (fun k hk ↦ setIntegral_mono_on (int_opt hf hg hρ₀ hρ₁ hlam (slotIdx T k)
      k).integrableOn ((int_bel hf hg hρ₀ hρ₁ k).add (int_exp_opt hf hg hρ₀ hρ₁ hlam (slotIdx T (k
      + 1)) k)).integrableOn (mSet_gt hτ k) fun ω _ ↦ by
        rw [optVal_fp hf hg hρ₀ hρ₁ hlam (slotIdx T k) (bel_Icc hf hg hρ₀ hρ₁ k ω), bellmanOp_def]
        dsimp only [nextSlot]; rw [← slotIdx_succ_eq hk]; exact min_le_right _ _)
    refine ge_of_tendsto (by
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hrem_zero
      rw [ENNReal.ofReal_zero] at h0; simpa using tendsto_const_nhds.add h0)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have h1 := ENNReal.ofReal_le_ofReal (hfin_ineq N hN)
    rw [ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun n _ ↦ hnn1 hτ n) (Finset.sum_nonneg
      fun n _ ↦ hnn2 hτ n)) (setIntegral_nonneg (mSet_le hτ N) fun ω _ ↦ ((optVal_props hf hg hρ₀
      hρ₁ hlam (slotIdx T N)).1 _ (bel_Icc hf hg hρ₀ hρ₁ N ω)).1), ENNReal.ofReal_add
      (Finset.sum_nonneg fun n _ ↦ hnn1 hτ n) (Finset.sum_nonneg fun n _ ↦ hnn2 hτ n),
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn1 hτ n), ENNReal.ofReal_sum_of_nonneg (fun n _ ↦
      hnn2 hτ n)] at h1
    exact h1.trans (add_le_add_left (add_le_add (sum_le_tsum _) (sum_le_tsum _)) _)
  have hupper : shiryaevPOMDPRisk μ f g ρ lam τStar ≤ ENNReal.ofReal (bellmanExpectOp μ f g ρ 0
    (optVal μ f g ρ lam 0) 0) := by
    rw [pomdpRisk_eq_tsum hf hg hρ₀ hρ₁ hlam.le hτStar, ← tsum_add]
    have hfin_eq := horiz_rel hf hg hρ₀ hρ₁ hlam hτStar Eq (fun _ ↦ rfl) Eq.trans (fun h1 h2 ↦ h1 ▸
      h2 ▸ rfl) (fun k _ ↦ setIntegral_congr_fun (mSet_eq hτStar k) fun ω hω ↦ by
        obtain ⟨j, hj1, hjk, hAj⟩ := periodicShiryaevStoppingTime_le_iff.mp hω.le
        have hle : periodicShiryaevStoppingTime f g ρ A ω ≤ (j : ℕ∞) :=
          periodicShiryaevStoppingTime_le_iff.mpr ⟨j, hj1, le_rfl, hAj⟩
        rw [show periodicShiryaevStoppingTime f g ρ A ω = (k : ℕ∞) from hω] at hle
        obtain rfl : j = k := le_antisymm hjk (Nat.cast_le.mp hle)
        rw [optVal_fp hf hg hρ₀ hρ₁ hlam (slotIdx T j) (bel_Icc hf hg hρ₀ hρ₁ j ω), bellmanOp_def,
          min_eq_left ((hA_iff (slotIdx T j) _ (bel_Icc hf hg hρ₀ hρ₁ j ω)).mp hAj)])
      (fun k hk ↦ setIntegral_congr_fun (mSet_gt hτStar k) fun ω hω ↦ by
        have hlt : ¬ A (slotIdx T k) ≤ shiryaevBelief f g ρ k ω := fun hAk ↦ not_le_of_gt hω
          (periodicShiryaevStoppingTime_le_iff.mpr ⟨k, hk, le_rfl, hAk⟩)
        have hgt := lt_of_not_ge (mt (hA_iff (slotIdx T k) _ (bel_Icc hf hg hρ₀ hρ₁ k ω)).mpr hlt)
        rw [optVal_fp hf hg hρ₀ hρ₁ hlam (slotIdx T k) (bel_Icc hf hg hρ₀ hρ₁ k ω), bellmanOp_def,
          min_eq_right hgt.le]; dsimp only [nextSlot]; rw [← slotIdx_succ_eq hk])
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rcases N with _ | M
    · simp
    · have ht1 : ∫ ω in {ω | ((0 : ℕ) : ℕ∞) < τStar ω},
          shiryaevBelief f g ρ 0 ω ∂avgLaw μ f g ρ = 0 := by simp
      have ht2 : ∫ ω in {ω | τStar ω = ((0 : ℕ) : ℕ∞)}, lam * (1 - shiryaevBelief f g ρ 0 ω)
        ∂avgLaw μ f g ρ = 0 := by
        have he : {ω : ℕ → 𝒳 | τStar ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, Nat.cast_zero, mem_empty_iff_false, iff_false]
          intro h0; have h1 : (1 : ℕ∞) ≤ τStar ω := hτStar.one_le ω
          rw [h0] at h1; exact absurd h1 (by decide)
        rw [he, Measure.restrict_empty, integral_zero_measure]
      rw [Finset.sum_add_distrib,
        show Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) by ext; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), ht1, ht2, ENNReal.ofReal_zero,
        zero_add, zero_add, ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn1 hτStar n),
        ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn2 hτStar n),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun n _ ↦ hnn1 hτStar n) (Finset.sum_nonneg fun n _
          ↦ hnn2 hτStar n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq := hfin_eq (M + 1) (Nat.succ_pos M)
      have hrem_nn := setIntegral_nonneg (μ := avgLaw μ f g ρ) (mSet_le hτStar (M + 1)) fun ω _ ↦
        ((optVal_props hf hg hρ₀ hρ₁ hlam (slotIdx T (M + 1))).1 _ (bel_Icc hf hg hρ₀ hρ₁ (M + 1)
        ω)).1
      linarith
  refine ⟨A, fun i ↦ (hA_mem i).1.1, hτStar, fun τ hτ ↦ hupper.trans (hlower τ hτ), fun τ hτ ↦ ?_⟩
  rw [bayesianShiryaevRisk_eq_shiryaevPOMDPRisk hf hg hρ₀ hρ₁ hlam.le hτStar,
    bayesianShiryaevRisk_eq_shiryaevPOMDPRisk hf hg hρ₀ hρ₁ hlam.le hτ]
  exact hupper.trans (hlower τ hτ)
end PeriodicOptimality

/-! ### Lagrangian-to-constrained reductions -/
section LagrangianReductions
variable {𝒳 : Type*} [MeasurableSpace 𝒳]
/-- A stopping rule optimal for the relaxed Bayesian risk at multiplier `λ_f` achieving false alarm
probability `ENNReal.ofReal α` is optimal for the constrained average detection delay problem over
`falseAlarmClass μ f π α`. -/
theorem optimal_constrained_of_optimal_relaxed {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳
    → ℝ} {π : ℕ → ℝ} {lam α : ℝ} {τStar : (ℕ → 𝒳) → ℕ∞} (hτStar : IsObsStoppingTime τStar) (hopt :
    ∀ τ, IsObsStoppingTime τ → bayesianShiryaevRisk μ f g π lam τStar ≤ bayesianShiryaevRisk μ f g
    π lam τ) (hfa : falseAlarmProb μ f π τStar = ENNReal.ofReal α) : τStar ∈ falseAlarmClass μ f π
    α ∧ ∀ τ ∈ falseAlarmClass μ f π α, avgDetectionDelay μ f g π τStar ≤ avgDetectionDelay μ f g π
    τ := by
  refine ⟨⟨hτStar, hfa.le⟩, fun τ hτ ↦ ?_⟩
  have hrisk := hopt τ hτ.1; rw [bayesianShiryaevRisk_def, bayesianShiryaevRisk_def, hfa] at hrisk
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (hrisk.trans (by gcongr; exact hτ.2))
/-- The false alarm probability of any family of relaxed Bayesian optimal stopping rules converges
to `0` in `ℝ≥0∞` as the false-alarm penalty `λ_f → ∞`. -/
theorem tendsto_falseAlarmProb_zero_of_optimal_relaxed {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g :
    Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} (hπ : IsChangePrior π) (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i,
    IsDensity μ (g i)) {τStar : ℝ → (ℕ → 𝒳) → ℕ∞} (hopt : ∀ lam > 0, IsObsStoppingTime (τStar lam)
    ∧ ∀ τ, IsObsStoppingTime τ → bayesianShiryaevRisk μ f g π lam (τStar lam) ≤
    bayesianShiryaevRisk μ f g π lam τ) : Tendsto (fun lam : ℝ ↦ falseAlarmProb μ f π (τStar lam))
    atTop (𝓝 0) := by
  let _ := isProbabilityMeasure_preChangeLaw hf; let _ := isProbabilityMeasure_jointChangePointLaw
    hπ hf hg
  have hdet_delay (N : ℕ) : avgDetectionDelay μ f g π (fun _ ↦ (N : ℕ∞)) ≤ (N : ℝ≥0∞) := by
    rw [avgDetectionDelay_def]; exact (lintegral_mono fun p ↦ by
      change (((N - p.1 : ℕ) : ℝ≥0∞)) ≤ (N : ℝ≥0∞); exact Nat.cast_le.mpr (Nat.sub_le N p.1)).trans
      (by simp)
  have hdet_fa (N : ℕ) : falseAlarmProb μ f π (fun _ ↦ (N : ℕ∞)) = ENNReal.ofReal (priorTail π N) :=
    by
    rw [falseAlarmProb_def]
    have hterm (k : ℕ) : ENNReal.ofReal (π (k + 1)) * preChangeLaw μ f {ω | (N : ℕ∞) < ((k + 1 : ℕ)
      : ℕ∞)} = if N ≤ k then ENNReal.ofReal (π (k + 1)) else 0 := by
      by_cases hNk : N ≤ k
      · rw [ite_eq_left hNk, show {ω : ℕ → 𝒳 | (N : ℕ∞) < ((k + 1 : ℕ) : ℕ∞)} = Set.univ from
          Set.eq_univ_of_forall fun _ ↦ by exact_mod_cast Nat.lt_succ_of_le hNk,
          measure_univ, mul_one]
      · rw [ite_eq_right hNk, show {ω : ℕ → 𝒳 | (N : ℕ∞) < ((k + 1 : ℕ) : ℕ∞)} = ∅ by
          ext; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, Nat.cast_lt]; omega,
          measure_empty, mul_zero]
    simp_rw [hterm]; rw [tsum_ge_shift (fun k ↦ ENNReal.ofReal (π (k + 1))) N,
      show (fun j : ℕ ↦ ENNReal.ofReal (π (N + j + 1))) = fun j ↦ ENNReal.ofReal (π (N + 1 + j)) by
        funext j; rw [show N + j + 1 = N + 1 + j by omega],
      priorTail_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hπ.nonneg (by omega))
        (hπ.summable.comp_injective fun _ _ h ↦ by omega)]
  have htail_zero : Tendsto (fun N : ℕ ↦ priorTail π N) atTop (𝓝 0) := by
    have hsub (N : ℕ) : priorTail π N = 1 - ∑ k ∈ Finset.range N, π (k + 1) := by
      induction N with
      | zero => simp [priorTail_zero hπ]
      | succ k ih => rw [Finset.sum_range_succ]; linarith [priorTail_sub_succ hπ k]
    simp_rw [hsub]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hπ.hasSum.tendsto_sum_nat
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  rcases eq_or_lt_of_le (le_top : ε ≤ ⊤) with rfl | hε_top
  · exact ⟨1, fun _ _ ↦ le_top⟩
  set δ : ℝ := ε.toReal / 2; have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hε.ne' hε_top.ne)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_zero) δ hδ; let N := max N₀ 1
  have htail_lt : priorTail π N ≤ δ := by
    have hdist := hN₀ N (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (priorTail_nonneg hπ N)] at hdist; exact hdist.le
  refine ⟨max 1 ((N : ℝ) / δ), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
  have hmul_le : ENNReal.ofReal lam * falseAlarmProb μ f π (τStar lam) ≤ (N : ℝ≥0∞) +
    ENNReal.ofReal lam * ENNReal.ofReal (priorTail π N) :=
    calc ENNReal.ofReal lam * falseAlarmProb μ f π (τStar lam)
        ≤ bayesianShiryaevRisk μ f g π lam (τStar lam) := le_add_self
      _ ≤ bayesianShiryaevRisk μ f g π lam (fun _ ↦ (N : ℕ∞)) :=
          (hopt lam hlam_pos).2 _ (isObsStoppingTime_const (by exact_mod_cast le_max_right N₀ 1))
      _ ≤ (N : ℝ≥0∞) + ENNReal.ofReal lam * ENNReal.ofReal (priorTail π N) := by
          rw [bayesianShiryaevRisk_def, hdet_fa N]; exact add_le_add_left (hdet_delay N) _
  have hrhs_le : (N : ℝ≥0∞) + ENNReal.ofReal lam * ENNReal.ofReal (priorTail π N) ≤ ENNReal.ofReal
    lam * ε := by
    rw [← show ENNReal.ofReal (2 * δ) = ε by
        rw [show 2 * δ = ε.toReal by dsimp only [δ]; ring, ENNReal.ofReal_toReal hε_top.ne],
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hlam_pos.le,
      ← ENNReal.ofReal_add (Nat.cast_nonneg N) (mul_nonneg hlam_pos.le (priorTail_nonneg hπ N)),
      ← ENNReal.ofReal_mul hlam_pos.le]
    exact ENNReal.ofReal_le_ofReal
      (by nlinarith [(div_le_iff₀ hδ).mp ((le_max_right _ _).trans hlam)])
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hlam_pos).ne'
    ENNReal.ofReal_ne_top).mp (hmul_le.trans hrhs_le)
/-- The real-valued false alarm probability of any family of relaxed Bayesian optimal stopping
rules converges to `0` as `λ_f → ∞`. -/
theorem tendsto_toReal_falseAlarmProb_zero_of_optimal_relaxed {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f
    g : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} (hπ : IsChangePrior π) (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i,
    IsDensity μ (g i)) {τStar : ℝ → (ℕ → 𝒳) → ℕ∞} (hopt : ∀ lam > 0, IsObsStoppingTime (τStar lam)
    ∧ ∀ τ, IsObsStoppingTime τ → bayesianShiryaevRisk μ f g π lam (τStar lam) ≤
    bayesianShiryaevRisk μ f g π lam τ) : Tendsto (fun lam : ℝ ↦ (falseAlarmProb μ f π (τStar
    lam)).toReal) atTop (𝓝 0) := by
  have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_falseAlarmProb_zero_of_optimal_relaxed hπ hf hg hopt)
  rw [ENNReal.toReal_zero] at hc; exact hc
end LagrangianReductions
end Papers.arxiv_2303_02826

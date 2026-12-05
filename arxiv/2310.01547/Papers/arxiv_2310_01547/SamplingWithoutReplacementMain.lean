module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.SamplingWithoutReplacementBetting

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sampling Without Replacement: Band Approximation and Width Comparison (arXiv:2310.01547, §6.3)

Formalizes the band approximation lemmas (`lemma:wor-lemma-2`, `lemma:wor-lemma-3`) and the main
sampling-without-replacement limiting-width comparison (`prop:wor-limiting-width`) from Shekhar
and Ramdas (2023, arXiv:2310.01547v1, §6.3 and Appendix F):
- Enlarged deterministic-radius band `worBandCI` and a.s.-finite threshold time
  `worFanThresholdTime` beyond which `worFanCI ⊆ worBandCI`.
- Weighted mean concentration `|μ̃_n - μ_M| ≤ C √(log n / n)` (`lemma_wor_lemma_2`) and uniform
  quadratic approximation `(X_t - m_t)² ≤ (X_t - μ_M)² + C √(log n / max t 1)` on `worBandCI`
  (`lemma_wor_lemma_3`).
- Main comparison `γ₁^(bet)(ρ) ≤ γ₁^(PrPl-EB)(ρ) = 2 σ √(2 log(2/α)) (ρ / (-log(1 - ρ)))` a.s.
  (`prop_wor_limiting_width`, `prop_wor_limiting_width_trunc`), with corollaries for both
  `n = ⌈ρ M⌉` (`prop_wor_limiting_width_ceil`) and `n = ⌊ρ M⌋` (`prop_wor_limiting_width_floor`).

## Source correspondence

* `lemma:wor-lemma-2`: `worWeightedMeanConst`, `lemma_wor_lemma_2_of_event`, `lemma_wor_lemma_2`.
* `lemma:wor-lemma-3`: `worBandCI`, `worFanThresholdTime`, `worQuadApproxConst`,
  `lemma_wor_lemma_3`.
* `prop:wor-limiting-width`: `prop_wor_limiting_width`, `prop_wor_limiting_width_trunc`,
  `prop_wor_limiting_width_ceil`, `prop_wor_limiting_width_floor`.

## Formalization notes

* `newMain.tex:1853–1873` writes `√(log(2/α))` in place of `log(2/α)` for the numerator limit,
  and `newMain.tex:600` writes `n = ⌊ρ M⌋` while `593, 595, 1757, 1805` write `n = ⌈ρ M⌉`;
  formalized for general schedules `n M / M → ρ ∈ (0, 1)` with corollaries for both `⌈ρ M⌉` and
  `⌊ρ M⌋`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 0. Private helpers for `worEventE` and schedule limits -/

private lemma worEventE_mean' {Ω : Type*} {M n t : ℕ} {x : Fin M → ℝ}
    {π : Ω → Equiv.Perm (Fin M)} {ω : Ω} (hE : ω ∈ worEventE x π n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤ Real.sqrt (2 * Real.log n / t) := by
  rw [worEventE_def, Set.mem_inter_iff, worEventE1_def, Set.mem_ofPred_eq] at hE
  exact hE.1 t (Finset.mem_Icc.mpr ⟨ht1, htn⟩)

private lemma worEventE_var' {Ω : Type*} {M n t : ℕ} {x : Fin M → ℝ}
    {π : Ω → Equiv.Perm (Fin M)} {ω : Ω} (hE : ω ∈ worEventE x π n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    |predVar (worObs x π) t ω - worPopVar x| ≤ 17 * Real.sqrt (Real.log n / t) := by
  rw [worEventE_def, Set.mem_inter_iff, worEventE2_def, Set.mem_ofPred_eq] at hE
  exact hE.2 t (Finset.mem_Icc.mpr ⟨ht1, htn⟩)

private lemma one_le_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log (k : ℝ) := by
  have h3 : (Real.exp 1 : ℝ) ≤ (k : ℝ) :=
    Real.exp_one_lt_three.le.trans (by exact_mod_cast hk)
  exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) h3

/-! ### 1. Band enclosure, weighted mean (`lemma:wor-lemma-2`), and quadratic approximation
(`lemma:wor-lemma-3`) -/

/-- Enlarged deterministic-radius band `C̃_n = [μ̃_n ± 2 c₂ / √n]` (`newMain.tex:1809`). -/
noncomputable def worBandCI {Ω : Type*} (X lam : ℕ → Ω → ℝ) (c₂ : ℝ) (M n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (worWeightedMean X lam M n ω - 2 * c₂ / Real.sqrt n)
    (worWeightedMean X lam M n ω + 2 * c₂ / Real.sqrt n)

lemma worBandCI_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (c₂ : ℝ) (M n : ℕ) (ω : Ω) :
    worBandCI X lam c₂ M n ω =
      Set.Icc (worWeightedMean X lam M n ω - 2 * c₂ / Real.sqrt n)
        (worWeightedMean X lam M n ω + 2 * c₂ / Real.sqrt n) := by rfl

/-- Random threshold time `N = sup { M + 1 : |C_n^†| > 4 c₂ / √n }` (`newMain.tex:1810`),
so `M ≥ N` implies `|C_n^†| ≤ 4 c₂ / √n` and hence `C_n^† ⊆ C̃_n`. -/
noncomputable def worFanThresholdTime {Ω : Type*} (x : (M : ℕ) → Fin M → ℝ)
    (π : (M : ℕ) → Ω → Equiv.Perm (Fin M)) (n : ℕ → ℕ) (α B c₂ : ℝ) (ω : Ω) : ℕ∞ :=
  ⨆ (M : ℕ) (_ : 4 * c₂ / Real.sqrt (n M) <
      ciWidth (worFanCI (worObs (x M) (π M))
        (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω)), ((M + 1 : ℕ) : ℕ∞)

lemma worFanThresholdTime_lt_top_of_tendsto {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {α B c₂ : ℝ} {ω : Ω} (hc₂ : 0 < c₂)
    (hn_atTop : Tendsto n atTop atTop)
    (hlim : Tendsto (fun M : ℕ ↦
      Real.sqrt (n M) * ciWidth (worFanCI (worObs (x M) (π M))
        (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω)) atTop (𝓝 (2 * c₂))) :
    worFanThresholdTime x π n α B c₂ ω < ⊤ := by
  have hev : ∀ᶠ M : ℕ in atTop,
      Real.sqrt (n M) * ciWidth (worFanCI (worObs (x M) (π M))
        (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω) ≤ 4 * c₂ :=
    hlim.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev.and (hn_atTop.eventually (eventually_ge_atTop 1)))
  have hle : worFanThresholdTime x π n α B c₂ ω ≤ (M₀ : ℕ∞) := by
    refine iSup₂_le fun M hM ↦ ?_
    by_contra hgt
    push Not at hgt
    have hM_ge : M₀ ≤ M := by
      have : (M₀ : ℕ) < M + 1 := Nat.cast_lt.mp hgt
      omega
    obtain ⟨hbd, hn1⟩ := hM₀ M hM_ge
    have hsr : 0 < Real.sqrt (n M) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have : ciWidth (worFanCI (worObs (x M) (π M))
        (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω) ≤ 4 * c₂ / Real.sqrt (n M) :=
      (le_div_iff₀ hsr).mpr (by linarith)
    linarith
  exact hle.trans_lt (WithTop.coe_lt_top M₀)

lemma worFanCI_subset_worBandCI_of_ge_threshold {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {α B c₂ : ℝ} {M : ℕ} {ω : Ω}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hnM : n M < M)
    (hlamB : ∀ t < n M, B * prplBet (worObs (x M) (π M)) α (n M) t ω < 1)
    (hge : worFanThresholdTime x π n α B c₂ ω ≤ (M : ℕ∞)) :
    worFanCI (worObs (x M) (π M)) (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω ⊆
      worBandCI (worObs (x M) (π M)) (prplBet (worObs (x M) (π M)) α (n M)) c₂ M (n M) ω := by
  have hw_le : ciWidth (worFanCI (worObs (x M) (π M))
      (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω) ≤ 4 * c₂ / Real.sqrt (n M) := by
    by_contra hgt; push Not at hgt
    have h1 : ((M + 1 : ℕ) : ℕ∞) ≤ worFanThresholdTime x π n α B c₂ ω :=
      le_iSup₂_of_le M hgt le_rfl
    have h2 : ((M + 1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := h1.trans hge
    have : M + 1 ≤ M := Nat.cast_le.mp h2
    omega
  rw [ciWidth_worFanCI _ _ hα0 hα1 hnM (fun _ _ ↦ prplBet_nonneg _ _ _ _ _) hlamB] at hw_le
  change 2 * worFanHalfWidth (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω ≤
    4 * c₂ / Real.sqrt (n M) at hw_le
  have hhw : worFanHalfWidth (prplBet (worObs (x M) (π M)) α (n M)) α B M (n M) ω ≤
      2 * c₂ / Real.sqrt (n M) := by
    have h4 : 4 * c₂ / Real.sqrt (n M) = 2 * (2 * c₂ / Real.sqrt (n M)) := by ring
    linarith
  intro m hm
  rw [worFanCI_def, Set.mem_Icc] at hm
  rw [worBandCI_def, Set.mem_Icc]
  constructor <;> linarith

/-- Explicit constant for `lemma:wor-lemma-2`. -/
noncomputable def worWeightedMeanConst (B σ : ℝ) : ℝ :=
  4 * (Real.sqrt 2 + (2 + B) + 17 * Real.sqrt 2 / σ ^ 3 + 4 * B * Real.sqrt 2)

lemma worWeightedMeanConst_def (B σ : ℝ) :
    worWeightedMeanConst B σ =
      4 * (Real.sqrt 2 + (2 + B) + 17 * Real.sqrt 2 / σ ^ 3 + 4 * B * Real.sqrt 2) := by rfl

/-- Deterministic weighted-mean concentration (`lemma:wor-lemma-2`, `newMain.tex:1816–1823`):
on `worEventE`, eventually `|μ̃_{n(M)} - μ_M| ≤ worWeightedMeanConst B σ * √(log n(M) / n(M))`. -/
lemma lemma_wor_lemma_2_of_event {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {ρ σ α : ℝ}
    (hx : ∀ M i, x M i ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    ∀ᶠ M : ℕ in atTop,
      |worWeightedMean (worObs (x M) (π M)) (prplBet (worObs (x M) (π M)) α (n M)) M (n M) ω -
        worPopMean (x M)| ≤
          worWeightedMeanConst (1 / (1 - (1 + ρ) / 2)) σ *
            Real.sqrt (Real.log (n M) / (n M : ℝ)) := by
  set ρ' : ℝ := (1 + ρ) / 2
  have hρ_lt_ρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
  set B : ℝ := 1 / (1 - ρ')
  have hB1 : 1 ≤ B := (one_le_div (sub_pos.mpr hρ'1)).mpr (by dsimp [ρ']; linarith)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlog_α : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog_α
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hvar_ev : ∀ᶠ M : ℕ in atTop,
      3 * σ ^ 2 / 4 ≤ worPopVar (x M) ∧ worPopVar (x M) ≤ 5 * σ ^ 2 / 4 :=
    hvar.eventually (Icc_mem_nhds (by nlinarith) (by nlinarith))
  have hdiv_ev : ∀ᶠ M : ℕ in atTop, (n M : ℝ) / M ≤ ρ' :=
    hn_ratio.eventually (Iic_mem_nhds hρ_lt_ρ')
  have ht0_half : ∀ᶠ M : ℕ in atTop, (worCutoff σ (n M) : ℝ) ≤ (n M : ℝ) / 2 := by
    filter_upwards [(tendsto_worCutoff_div hσ hn_atTop).eventually
        (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hn_atTop.eventually (eventually_ge_atTop 1)] with M hdiv hn1
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr hn1
    exact ((div_le_iff₀ hn_pos).mp hdiv).trans_eq (by ring)
  have ht0_cube : ∀ᶠ M : ℕ in atTop,
      (worCutoff σ (n M) : ℝ) ^ 3 ≤ (n M : ℝ) * Real.log (n M) := by
    set C₀ : ℝ := (68 / σ ^ 2) ^ 2 + 1
    have hlog2 : Tendsto (fun M : ℕ ↦ (Real.log (n M)) ^ 2 / n M) atTop (𝓝 0) :=
      (tendsto_log_pow_div_nat 2).comp hn_atTop
    filter_upwards [(hlog2.const_mul (C₀ ^ 3)).eventually
        (by rw [mul_zero]; exact Iic_mem_nhds zero_lt_one),
      hn_atTop.eventually (eventually_ge_atTop 3)] with M hbd hn3
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
    have hlog1 : 1 ≤ Real.log (n M) := one_le_log_of_three_le hn3
    have ht0_le : (worCutoff σ (n M) : ℝ) ≤ C₀ * Real.log (n M) := by
      have h := worCutoff_le_bound hσ (by omega : 2 ≤ n M)
      dsimp [C₀]; nlinarith
    have h1 : (worCutoff σ (n M) : ℝ) ^ 3 ≤ C₀ ^ 3 * (Real.log (n M)) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ht0_le 3
    have h2 : C₀ ^ 3 * (Real.log (n M)) ^ 2 ≤ n M := by
      have hbd' : C₀ ^ 3 * (Real.log (n M)) ^ 2 / (n M : ℝ) ≤ 1 := by
        rwa [mul_div_assoc]
      have := (div_le_iff₀ hn_pos).mp hbd'
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.log (n M))
    linarith [show C₀ ^ 3 * (Real.log (n M)) ^ 2 * Real.log (n M) =
      C₀ ^ 3 * (Real.log (n M)) ^ 3 by ring]
  filter_upwards [hE_ev, hvar_ev, hdiv_ev, hn_lt, ht0_half, ht0_cube,
    hn_atTop.eventually (eventually_ge_atTop 3)] with M hEM ⟨hlo, hhi⟩ hdiv ⟨_, hnM⟩ ht0h ht0c hn3
  set X := worObs (x M) (π M)
  set μ := worPopMean (x M)
  set s := worPopVar (x M)
  set t₀ := worCutoff σ (n M)
  have hM1 : 1 ≤ M := by omega
  have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by nlinarith
  have hs_le : s ≤ 1 / 4 := worPopVar_le_one_fourth hM1 (hx M)
  have hμ01 : μ ∈ Set.Icc (0 : ℝ) 1 := worPopMean_mem_Icc hM1 (hx M)
  have hlog_nn : 0 ≤ Real.log (n M) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n M))
  have ht0_le_n : t₀ ≤ n M := by
    have : (t₀ : ℝ) ≤ n M := by linarith
    exact_mod_cast this
  set lam_star : ℝ := Real.sqrt (2 * Real.log (2 / α) / ((n M : ℝ) * s))
  have hls_pos : 0 < lam_star := Real.sqrt_pos.mpr (div_pos hL (mul_pos hn_pos hs_pos))
  set q : ℕ → ℝ := fun i ↦ Real.sqrt (s / predVar X i ω)
  have hlam_eq : ∀ i, prplBet X α (n M) i ω = lam_star * q i := fun i ↦ by
    rw [prplBet_def]
    dsimp [lam_star, q]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne', hs_pos.ne', (predVar_pos X i ω).ne']
  set Dq : ℝ := ∑ i ∈ Finset.range (n M), q i * worWeight M i
  have hDq_lb : (n M : ℝ) / 4 ≤ Dq := by
    have hge : ∑ i ∈ Finset.Ico t₀ (n M), (1 / 2 : ℝ) ≤ Dq := by
      have h1 : ∑ i ∈ Finset.Ico t₀ (n M), (1 / 2 : ℝ) ≤
          ∑ i ∈ Finset.Ico t₀ (n M), q i * worWeight M i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_t0 : t₀ ≤ i := (Finset.mem_Ico.mp hi).1
        have hi_n : i < n M := (Finset.mem_Ico.mp hi).2
        have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hi_t0 hi_n.le).2
        have hw1 : 1 ≤ worWeight M i := one_le_worWeight (hi_n.trans hnM)
        have hq_lb : 1 / 2 ≤ q i := by
          dsimp [q]
          refine Real.le_sqrt_of_sq_le ?_
          rw [le_div_iff₀ (predVar_pos X i ω)]; nlinarith
        nlinarith
      refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun i hi _ ↦
        mul_nonneg (Real.sqrt_nonneg _)
          (zero_le_one.trans (one_le_worWeight ((Finset.mem_range.mp hi).trans hnM))))
    have hcard : ∑ _i ∈ Finset.Ico t₀ (n M), (1 / 2 : ℝ) = ((n M : ℝ) - t₀) / 2 := by
      simp [Nat.cast_sub ht0_le_n]; ring
    linarith
  have hDq_pos : 0 < Dq := by linarith
  have hdiff_eq : worWeightedMean X (prplBet X α (n M)) M (n M) ω - μ =
      (∑ i ∈ Finset.range (n M), (X i ω - μ) +
        ∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ) +
        ∑ i ∈ Finset.range (n M),
          q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ)) / Dq := by
    have hD_eq : ∑ i ∈ Finset.range (n M), prplBet X α (n M) i ω * worWeight M i =
        lam_star * Dq := by
      dsimp [Dq]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam_eq i, mul_assoc]
    have hnum_eq : ∑ i ∈ Finset.range (n M),
          prplBet X α (n M) i ω * (X i ω + (∑ j ∈ Finset.range i, X j ω) / ((M : ℝ) - i)) =
        lam_star * ∑ i ∈ Finset.range (n M),
          q i * (X i ω + (∑ j ∈ Finset.range i, X j ω) / ((M : ℝ) - i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam_eq i, mul_assoc]
    rw [worWeightedMean_def, hnum_eq, hD_eq, mul_div_mul_left _ _ hls_pos.ne',
      sub_eq_iff_eq_add, div_add' _ _ _ hDq_pos.ne', div_eq_div_iff hDq_pos.ne' hDq_pos.ne']
    have hsum_id : ∑ i ∈ Finset.range (n M),
          q i * (X i ω + (∑ j ∈ Finset.range i, X j ω) / ((M : ℝ) - i)) =
        ∑ i ∈ Finset.range (n M), (X i ω - μ) +
          ∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ) +
          ∑ i ∈ Finset.range (n M),
            q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ) + μ * Dq := by
      dsimp [Dq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [worWeight_def]
      rcases i.eq_zero_or_pos with rfl | hi1
      · simp; ring
      · rw [sampleMeanPrefix_apply X i ω]
        have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hMi : (M : ℝ) - i ≠ 0 :=
          sub_ne_zero.mpr (Nat.cast_lt.mpr ((Finset.mem_range.mp hi).trans hnM)).ne'
        field_simp [hi_ne, hMi]; ring
    rw [hsum_id]
  rw [hdiff_eq, abs_div, abs_of_pos hDq_pos]
  -- Bound the three numerator sums.
  have hS1 : |∑ i ∈ Finset.range (n M), (X i ω - μ)| ≤
      Real.sqrt 2 * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
    have hmean := worEventE_mean' hEM (by omega : 1 ≤ n M) le_rfl
    have hid : ∑ i ∈ Finset.range (n M), (X i ω - μ) =
        (n M : ℝ) * (sampleMeanPrefix X (n M) ω - μ) := by
      rw [sampleMeanPrefix_apply X (n M) ω, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
    rw [hid, abs_mul, abs_of_pos hn_pos]
    calc (n M : ℝ) * |sampleMeanPrefix X (n M) ω - μ|
        ≤ (n M : ℝ) * Real.sqrt (2 * Real.log (n M) / n M) :=
          mul_le_mul_of_nonneg_left hmean hn_pos.le
      _ = Real.sqrt 2 * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul two_pos.le, Real.sqrt_mul hn_pos.le]
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
          rw [Real.sq_sqrt hn_pos.le]; ring
  have hq_small : ∀ i < t₀, q i ≤ Real.sqrt t₀ := fun i hi ↦ by
    dsimp [q]
    have hinv := inv_predVar_le_of_lt_worCutoff X hi ω
    refine Real.sqrt_le_sqrt ?_
    rw [div_eq_mul_inv]
    calc s * (predVar X i ω)⁻¹ ≤ (1 / 4) * (4 * (t₀ : ℝ)) :=
          mul_le_mul hs_le hinv (inv_nonneg.mpr (predVar_pos X i ω).le) (by norm_num)
      _ = t₀ := by ring
  have ht0_sqrt_le : (t₀ : ℝ) * Real.sqrt t₀ ≤ Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t₀)]
    linarith [show (t₀ : ℝ) ^ 2 * (t₀ : ℝ) = (t₀ : ℝ) ^ 3 by ring]
  have hsqrt_Ico : ∑ i ∈ Finset.Ico t₀ (n M), (1 : ℝ) / Real.sqrt i ≤ 2 * Real.sqrt (n M) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Ico.mpr
      ⟨(one_le_worCutoff σ (n M)).trans (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2⟩)
      fun _ _ _ ↦ by positivity).trans (sum_inv_sqrt_Ico_le (n M))
  have hS2 : |∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ)| ≤
      (2 + 17 * Real.sqrt 2 / σ ^ 3) * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
    have hle_sum : |∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ)| ≤
        ∑ i ∈ Finset.range (n M), |q i - 1| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        have hXi := worObs_mem_Icc (hx M) (π M) i ω
        have hX1 : |X i ω - μ| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hXi.1, hμ01.2], by linarith [hXi.2, hμ01.1]⟩
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hX1)
    refine hle_sum.trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ ht0_le_n]
    have hp1 : ∑ i ∈ Finset.range t₀, |q i - 1| ≤
        2 * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
      have ht01 : (1 : ℝ) ≤ Real.sqrt t₀ :=
        Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (one_le_worCutoff σ (n M)))
      calc ∑ i ∈ Finset.range t₀, |q i - 1|
          ≤ ∑ _i ∈ Finset.range t₀, (2 * Real.sqrt t₀) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hqi := hq_small i (Finset.mem_range.mp hi)
              exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (s / predVar X i ω)], by linarith⟩
        _ = 2 * ((t₀ : ℝ) * Real.sqrt t₀) := by simp; ring
        _ ≤ 2 * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by linarith
    have hp2 : ∑ i ∈ Finset.Ico t₀ (n M), |q i - 1| ≤
        (17 * Real.sqrt 2 / σ ^ 3) * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
      set δ : ℝ := σ ^ 2 / 2
      have hδ : 0 < δ := by positivity
      calc ∑ i ∈ Finset.Ico t₀ (n M), |q i - 1|
          ≤ ∑ i ∈ Finset.Ico t₀ (n M),
              (17 * Real.sqrt 2 / (2 * σ ^ 3) * Real.sqrt (Real.log (n M))) *
                ((1 : ℝ) / Real.sqrt i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_t0 : t₀ ≤ i := (Finset.mem_Ico.mp hi).1
            have hi_n : i < n M := (Finset.mem_Ico.mp hi).2
            have hi1 : 1 ≤ i := (one_le_worCutoff σ (n M)).trans hi_t0
            have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hi_t0 hi_n.le).1
            have hq_sub : |q i - 1| =
                Real.sqrt s * |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt s)⁻¹| := by
              dsimp [q]
              rw [Real.sqrt_div hs_pos.le, ← abs_of_pos (Real.sqrt_pos.mpr hs_pos), ← abs_mul]
              congr 1
              rw [abs_of_pos (Real.sqrt_pos.mpr hs_pos)]
              field_simp [(Real.sqrt_pos.mpr hs_pos).ne',
                (Real.sqrt_pos.mpr (predVar_pos X i ω)).ne']
            have hlip := abs_inv_sqrt_sub_inv_sqrt_le (b := s) hδ hV (by dsimp [δ]; linarith)
            have hE2 := worEventE_var' hEM hi1 hi_n.le
            have hs_sr : Real.sqrt s ≤ 1 / 2 :=
              (Real.sqrt_le_sqrt hs_le).trans_eq (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)])
            have hδ_eq : (1 / 2 : ℝ) / (2 * δ * Real.sqrt δ) = Real.sqrt 2 / (2 * σ ^ 3) := by
              dsimp [δ]
              rw [Real.sqrt_div hσ2.le, Real.sqrt_sq hσ.le]
              field_simp [hσ.ne', (Real.sqrt_pos.mpr two_pos).ne']
            rw [hq_sub]
            calc Real.sqrt s * |(Real.sqrt (predVar X i ω))⁻¹ - (Real.sqrt s)⁻¹|
                ≤ (1 / 2) * (|predVar X i ω - s| / (2 * δ * Real.sqrt δ)) :=
                  mul_le_mul hs_sr hlip (abs_nonneg _) (by norm_num)
              _ = (Real.sqrt 2 / (2 * σ ^ 3)) * |predVar X i ω - s| := by
                  rw [← hδ_eq]; ring
              _ ≤ (Real.sqrt 2 / (2 * σ ^ 3)) * (17 * Real.sqrt (Real.log (n M) / i)) :=
                  mul_le_mul_of_nonneg_left hE2 (by positivity)
              _ = (17 * Real.sqrt 2 / (2 * σ ^ 3) * Real.sqrt (Real.log (n M))) *
                    ((1 : ℝ) / Real.sqrt i) := by
                  rw [Real.sqrt_div hlog_nn]; ring
        _ = (17 * Real.sqrt 2 / (2 * σ ^ 3) * Real.sqrt (Real.log (n M))) *
              ∑ i ∈ Finset.Ico t₀ (n M), (1 : ℝ) / Real.sqrt i := (Finset.mul_sum _ _ _).symm
        _ ≤ (17 * Real.sqrt 2 / (2 * σ ^ 3) * Real.sqrt (Real.log (n M))) *
              (2 * Real.sqrt (n M)) :=
            mul_le_mul_of_nonneg_left hsqrt_Ico (by positivity)
        _ = (17 * Real.sqrt 2 / σ ^ 3) * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
            rw [Real.sqrt_mul hn_pos.le]; ring
    linarith
  have hS3 : |∑ i ∈ Finset.range (n M),
        q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ)| ≤
      (B + 4 * B * Real.sqrt 2) * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
    have hle_sum : |∑ i ∈ Finset.range (n M),
          q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ)| ≤
        ∑ i ∈ Finset.range (n M), q i * B * |sampleMeanPrefix X i ω - μ| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
        have hi_n : i < n M := Finset.mem_range.mp hi
        have hMi : (0 : ℝ) < (M : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr (hi_n.trans hnM))
        have hrat0 : 0 ≤ (i : ℝ) / ((M : ℝ) - i) := div_nonneg (Nat.cast_nonneg i) hMi.le
        have hratB : (i : ℝ) / ((M : ℝ) - i) ≤ B := by
          have := worWeight_le_of_div_le hi_n hnM hρ'1 hdiv
          rw [worWeight_def] at this; linarith
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hrat0]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratB (Real.sqrt_nonneg _)) (abs_nonneg _))
    refine hle_sum.trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ ht0_le_n]
    have hp1 : ∑ i ∈ Finset.range t₀, q i * B * |sampleMeanPrefix X i ω - μ| ≤
        B * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
      calc ∑ i ∈ Finset.range t₀, q i * B * |sampleMeanPrefix X i ω - μ|
          ≤ ∑ _i ∈ Finset.range t₀, (B * Real.sqrt t₀) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hqi := hq_small i (Finset.mem_range.mp hi)
              have hmi := sampleMeanPrefix_mem_Icc (fun j ↦ worObs_mem_Icc (hx M) (π M) j ω) i
              have hm1 : |sampleMeanPrefix X i ω - μ| ≤ 1 :=
                abs_le.mpr ⟨by linarith [hmi.1, hμ01.2], by linarith [hmi.2, hμ01.1]⟩
              calc q i * B * |sampleMeanPrefix X i ω - μ|
                  ≤ q i * B * 1 :=
                    mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Real.sqrt_nonneg _) hB0.le)
                _ ≤ Real.sqrt t₀ * B * 1 := by nlinarith
                _ = B * Real.sqrt t₀ := by ring
        _ = B * ((t₀ : ℝ) * Real.sqrt t₀) := by simp; ring
        _ ≤ B * Real.sqrt ((n M : ℝ) * Real.log (n M)) :=
            mul_le_mul_of_nonneg_left ht0_sqrt_le hB0.le
    have hp2 : ∑ i ∈ Finset.Ico t₀ (n M), q i * B * |sampleMeanPrefix X i ω - μ| ≤
        4 * B * Real.sqrt 2 * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
      calc ∑ i ∈ Finset.Ico t₀ (n M), q i * B * |sampleMeanPrefix X i ω - μ|
          ≤ ∑ i ∈ Finset.Ico t₀ (n M),
              (2 * B * Real.sqrt (2 * Real.log (n M))) * ((1 : ℝ) / Real.sqrt i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_t0 : t₀ ≤ i := (Finset.mem_Ico.mp hi).1
            have hi_n : i < n M := (Finset.mem_Ico.mp hi).2
            have hi1 : 1 ≤ i := (one_le_worCutoff σ (n M)).trans hi_t0
            have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hi_t0 hi_n.le).1
            have hq2 : q i ≤ 2 := by
              dsimp [q]
              refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
              rw [div_le_iff₀ (predVar_pos X i ω)]; nlinarith
            have hE1 := worEventE_mean' hEM hi1 hi_n.le
            rw [Real.sqrt_div (by positivity), ← mul_one_div] at hE1
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hq2 hB0.le) (abs_nonneg (sampleMeanPrefix X i ω - μ))
            have h2 := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 2 * B by positivity)
            linarith
        _ = (2 * B * Real.sqrt (2 * Real.log (n M))) *
              ∑ i ∈ Finset.Ico t₀ (n M), (1 : ℝ) / Real.sqrt i := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * B * Real.sqrt (2 * Real.log (n M))) * (2 * Real.sqrt (n M)) :=
            mul_le_mul_of_nonneg_left hsqrt_Ico (by positivity)
        _ = 4 * B * Real.sqrt 2 * Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
            rw [Real.sqrt_mul two_pos.le, Real.sqrt_mul hn_pos.le]; ring
    linarith
  have hnum_tot : |∑ i ∈ Finset.range (n M), (X i ω - μ) +
        ∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ) +
        ∑ i ∈ Finset.range (n M),
          q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ)| ≤
      (Real.sqrt 2 + (2 + B) + 17 * Real.sqrt 2 / σ ^ 3 + 4 * B * Real.sqrt 2) *
        Real.sqrt ((n M : ℝ) * Real.log (n M)) := by
    have htri₁ := abs_add_le
      (∑ i ∈ Finset.range (n M), (X i ω - μ) + ∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ))
      (∑ i ∈ Finset.range (n M), q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ))
    have htri₂ := abs_add_le
      (∑ i ∈ Finset.range (n M), (X i ω - μ))
      (∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ))
    linarith
  calc |∑ i ∈ Finset.range (n M), (X i ω - μ) +
          ∑ i ∈ Finset.range (n M), (q i - 1) * (X i ω - μ) +
          ∑ i ∈ Finset.range (n M),
            q i * ((i : ℝ) / ((M : ℝ) - i)) * (sampleMeanPrefix X i ω - μ)| / Dq
      ≤ ((Real.sqrt 2 + (2 + B) + 17 * Real.sqrt 2 / σ ^ 3 + 4 * B * Real.sqrt 2) *
          Real.sqrt ((n M : ℝ) * Real.log (n M))) / ((n M : ℝ) / 4) :=
        div_le_div₀ (by positivity) hnum_tot (by positivity) hDq_lb
    _ = worWeightedMeanConst B σ * Real.sqrt (Real.log (n M) / (n M : ℝ)) := by
        rw [worWeightedMeanConst_def, Real.sqrt_mul hn_pos.le, Real.sqrt_div hlog_nn]
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        rw [Real.sq_sqrt hn_pos.le]; ring

/-- **Lemma `lemma:wor-lemma-2` (`newMain.tex:1816–1823`)**: almost surely, eventually
`|μ̃_{n(M)} - μ_M| ≤ worWeightedMeanConst (1 / (1 - (1 + ρ) / 2)) σ * √(log n(M) / n(M))`. -/
theorem lemma_wor_lemma_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
      |worWeightedMean (worObs (x M) (π M)) (prplBet (worObs (x M) (π M)) α (n M)) M (n M) ω -
        worPopMean (x M)| ≤
          worWeightedMeanConst (1 / (1 - (1 + ρ) / 2)) σ *
            Real.sqrt (Real.log (n M) / (n M : ℝ)) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1] with ω hE_ev
  exact lemma_wor_lemma_2_of_event hx hρ0 hρ1 hσ hα0 hα1 hvar hn_lt hn_ratio hE_ev

/-- Explicit constant for the quadratic approximation in `lemma:wor-lemma-3`. -/
noncomputable def worQuadApproxConst (B σ α ρ : ℝ) : ℝ :=
  3 * B * (Real.sqrt 2 + worWeightedMeanConst B σ + 2 * worBettingLimC2 B ρ σ α)

lemma worQuadApproxConst_def (B σ α ρ : ℝ) :
    worQuadApproxConst B σ α ρ =
      3 * B * (Real.sqrt 2 + worWeightedMeanConst B σ + 2 * worBettingLimC2 B ρ σ α) := by rfl

/-- **Lemma `lemma:wor-lemma-3` (`newMain.tex:1825–1831`)**: the threshold time
`N = worFanThresholdTime` is finite almost surely, and on `worEventE` for all sufficiently large
`M ≥ N`, every `m ∈ worBandCI` and every `t < n M` satisfy
`(X_t - m_t)² ≤ (X_t - μ_M)² + worQuadApproxConst B σ α ρ * √(log n(M) / max t 1)`. -/
theorem lemma_wor_lemma_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    let B := 1 / (1 - (1 + ρ) / 2)
    let c₂ := worBettingLimC2 B ρ σ α
    (∀ᵐ ω ∂P, worFanThresholdTime x π n α B c₂ ω < ⊤) ∧
    (∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
      worFanThresholdTime x π n α B c₂ ω ≤ (M : ℕ∞) ∧
      ∀ m ∈ worBandCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) c₂ M (n M) ω,
        ∀ t < n M,
          (worObs (x M) (π M) t ω - worCondMean (worObs (x M) (π M)) M m t ω) ^ 2 ≤
            (worObs (x M) (π M) t ω - worPopMean (x M)) ^ 2 +
              worQuadApproxConst B σ α ρ *
                Real.sqrt (Real.log (n M) / (max t 1 : ℕ))) := by
  intro B c₂
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  set ρ' : ℝ := (1 + ρ) / 2
  have hρ_lt_ρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
  have hB1 : 1 ≤ B := (one_le_div (sub_pos.mpr hρ'1)).mpr (by dsimp [ρ']; linarith)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hc₂_pos : 0 < c₂ := worBettingLimC2_pos hB1 hρ0 hρ1 hσ hα0 hα1
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  have hae_E := (lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1
  have hae_N : ∀ᵐ ω ∂P, worFanThresholdTime x π n α B c₂ ω < ⊤ := by
    filter_upwards [hae_E] with ω hE_ev
    exact worFanThresholdTime_lt_top_of_tendsto hc₂_pos hn_atTop
      (worFanCI_lim_of_event hB1 hρ0 hρ1 hσ hα0 hα1 hvar hn_lt hn_ratio hE_ev)
  refine ⟨hae_N, ?_⟩
  have hdiv_ev : ∀ᶠ M : ℕ in atTop, (n M : ℝ) / M ≤ ρ' :=
    hn_ratio.eventually (Iic_mem_nhds hρ_lt_ρ')
  set C_m : ℝ := worWeightedMeanConst B σ + 2 * c₂
  have hsmall_m : ∀ᶠ M : ℕ in atTop, B * C_m * Real.sqrt (Real.log (n M) / n M) ≤ 1 := by
    have h := (tendsto_sqrt_log_div_nat.comp hn_atTop).const_mul (B * C_m)
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hae_E, hae_N] with ω hE_ev hN_lt
  obtain ⟨N₀, hN₀⟩ := WithTop.ne_top_iff_exists.mp hN_lt.ne
  have hL2 := lemma_wor_lemma_2_of_event hx hρ0 hρ1 hσ hα0 hα1 hvar hn_lt hn_ratio hE_ev
  filter_upwards [hE_ev, hL2, hdiv_ev, hn_lt, hsmall_m, eventually_ge_atTop N₀,
    hn_atTop.eventually (eventually_ge_atTop 3)] with M hEM hμtilde hdiv ⟨_, hnM⟩ hsm hMN hn3
  refine ⟨by rw [← hN₀]; exact Nat.cast_le.mpr hMN, fun m hm t ht ↦ ?_⟩
  set X := worObs (x M) (π M)
  set μ := worPopMean (x M)
  set μt := worCondMean X M μ t ω
  set mt := worCondMean X M m t ω
  have htM : t < M := ht.trans hnM
  have hM1 : 1 ≤ M := by omega
  have hlog1 : 1 ≤ Real.log (n M) := one_le_log_of_three_le hn3
  have hlog_nn : 0 ≤ Real.log (n M) := by linarith
  have hXt01 := worObs_mem_Icc (hx M) (π M) t ω
  have hμ01 := worPopMean_mem_Icc hM1 (hx M)
  have hμt01 := worCondMean_true_mem_Icc (hx M) (π M) htM ω
  have hm_band : |m - worWeightedMean X (prplBet X α (n M)) M (n M) ω| ≤
      2 * c₂ / Real.sqrt (n M) := by
    rw [worBandCI_def, Set.mem_Icc] at hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2c2_le : 2 * c₂ / Real.sqrt (n M) ≤ 2 * c₂ * Real.sqrt (Real.log (n M) / n M) := by
    rw [Real.sqrt_div hlog_nn]
    have h1 : 1 ≤ Real.sqrt (Real.log (n M)) := Real.one_le_sqrt.mpr hlog1
    have h2 : 2 * c₂ ≤ 2 * c₂ * Real.sqrt (Real.log (n M)) :=
      le_mul_of_one_le_right (by positivity) h1
    calc 2 * c₂ / Real.sqrt (n M)
        ≤ (2 * c₂ * Real.sqrt (Real.log (n M))) / Real.sqrt (n M) :=
          div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = 2 * c₂ * (Real.sqrt (Real.log (n M)) / Real.sqrt (n M)) := by ring
  have hm_sub_μ : |m - μ| ≤ C_m * Real.sqrt (Real.log (n M) / n M) := by
    have htri := abs_sub_le m (worWeightedMean X (prplBet X α (n M)) M (n M) ω) μ
    dsimp [C_m]; linarith
  have hμt_sub_mt : |μt - mt| ≤ B * C_m * Real.sqrt (Real.log (n M) / n M) := by
    have hMi : (0 : ℝ) < (M : ℝ) - t := sub_pos.mpr (Nat.cast_lt.mpr htM)
    have hid : μt - mt = worWeight M t * (μ - m) := by
      dsimp [μt, mt]; rw [worCondMean_def, worCondMean_def, worWeight_eq_div htM]
      field_simp [hMi.ne']; ring
    rw [hid, abs_mul, abs_sub_comm, abs_of_nonneg (zero_le_one.trans (one_le_worWeight htM))]
    have hwB := worWeight_le_of_div_le ht hnM hρ'1 hdiv
    calc worWeight M t * |m - μ|
        ≤ B * (C_m * Real.sqrt (Real.log (n M) / n M)) :=
          mul_le_mul hwB hm_sub_μ (abs_nonneg _) hB0.le
      _ = B * C_m * Real.sqrt (Real.log (n M) / n M) := by ring
  have hstep1 : (X t ω - mt) ^ 2 ≤ (X t ω - μt) ^ 2 + 3 * |μt - mt| := by
    have hXμt : |X t ω - μt| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hXt01.1, hμt01.2], by linarith [hXt01.2, hμt01.1]⟩
    have h1 : |μt - mt| ≤ 1 := hμt_sub_mt.trans hsm
    have hsq : (μt - mt) ^ 2 ≤ |μt - mt| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (μt - mt)]
    have hcross : 2 * (X t ω - μt) * (μt - mt) ≤ 2 * |μt - mt| := by
      have habs : |(X t ω - μt) * (μt - mt)| ≤ |μt - mt| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hXμt
      linarith [(abs_le.mp habs).2]
    linarith [show (X t ω - mt) ^ 2 =
      (X t ω - μt) ^ 2 + (μt - mt) ^ 2 + 2 * (X t ω - μt) * (μt - mt) by ring]
  have hstep2 : (X t ω - μt) ^ 2 ≤ (X t ω - μ) ^ 2 + 3 * |μt - μ| := by
    have hXμ : |X t ω - μ| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hXt01.1, hμ01.2], by linarith [hXt01.2, hμ01.1]⟩
    have hμtμ : |μt - μ| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hμt01.1, hμ01.2], by linarith [hμt01.2, hμ01.1]⟩
    have hsq : (μ - μt) ^ 2 ≤ |μt - μ| := by
      rw [← sq_abs, abs_sub_comm]; nlinarith [abs_nonneg (μt - μ)]
    have hcross : 2 * (X t ω - μ) * (μ - μt) ≤ 2 * |μt - μ| := by
      have habs : |(X t ω - μ) * (μ - μt)| ≤ |μt - μ| := by
        rw [abs_mul, abs_sub_comm μ μt]; exact mul_le_of_le_one_left (abs_nonneg _) hXμ
      linarith [(abs_le.mp habs).2]
    linarith [show (X t ω - μt) ^ 2 =
      (X t ω - μ) ^ 2 + (μ - μt) ^ 2 + 2 * (X t ω - μ) * (μ - μt) by ring]
  have hμt_sub_μ : |μt - μ| ≤
      B * Real.sqrt 2 * Real.sqrt (Real.log (n M) / (max t 1 : ℕ)) := by
    rcases t.eq_zero_or_pos with rfl | ht1
    · dsimp [μt]; rw [worCondMean_zero X hM1 μ ω, sub_self, abs_zero]; positivity
    · have hMi : (0 : ℝ) < (M : ℝ) - t := sub_pos.mpr (Nat.cast_lt.mpr htM)
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hid : μt - μ = ((t : ℝ) / ((M : ℝ) - t)) * (μ - sampleMeanPrefix X t ω) := by
        dsimp [μt]; rw [worCondMean_def, sampleMeanPrefix_apply X t ω]
        field_simp [hMi.ne', ht_ne]; ring
      have hratB : (t : ℝ) / ((M : ℝ) - t) ≤ B := by
        have := worWeight_le_of_div_le ht hnM hρ'1 hdiv
        rw [worWeight_def] at this; linarith
      have hE1 := worEventE_mean' hEM ht1 ht.le
      rw [hid, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg t) hMi.le), abs_sub_comm,
        Nat.max_eq_left ht1]
      calc ((t : ℝ) / ((M : ℝ) - t)) * |sampleMeanPrefix X t ω - μ|
          ≤ B * Real.sqrt (2 * Real.log (n M) / t) :=
            mul_le_mul hratB hE1 (abs_nonneg _) hB0.le
        _ = B * Real.sqrt 2 * Real.sqrt (Real.log (n M) / t) := by
            rw [mul_div_assoc, Real.sqrt_mul two_pos.le]; ring
  have hsqrt_mono : Real.sqrt (Real.log (n M) / n M) ≤
      Real.sqrt (Real.log (n M) / (max t 1 : ℕ)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog_nn ?_ ?_)
    · exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right t 1))
    · exact_mod_cast max_le ht.le (by omega : 1 ≤ n M)
  have hC_pos : 0 ≤ B * C_m := by
    have : 0 ≤ worWeightedMeanConst B σ := by rw [worWeightedMeanConst_def]; positivity
    dsimp [C_m]; positivity
  rw [worQuadApproxConst_def]
  have h3 := mul_le_mul_of_nonneg_left hsqrt_mono hC_pos
  dsimp [C_m] at h3 hμt_sub_mt
  linarith

/-! ### 2. Proposition `prop:wor-limiting-width` -/

private lemma wor_psiE_sqrt_log_div_tendsto_zero {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ α B : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 1 ≤ B)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_atTop : Tendsto n atTop atTop) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    Tendsto (fun M : ℕ ↦
      (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
        psiE (B * prplBet (worObs (x M) (π M)) α (n M) t ω) *
          Real.sqrt (Real.log (n M) / (max t 1 : ℕ))) atTop (𝓝 0) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hlog_α : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog_α
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set C₀ : ℝ := (68 / σ ^ 2) ^ 2 + 1
  have hlog3 : Tendsto (fun M : ℕ ↦ (Real.log (n M)) ^ 3 / n M) atTop (𝓝 0) :=
    (tendsto_log_pow_div_nat 3).comp hn_atTop
  have hsqrt_n : Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) :=
    tendsto_sqrt_log_div_nat.comp hn_atTop
  have hup : Tendsto (fun M : ℕ ↦
      8 * Real.log (2 / α) * C₀ ^ 2 * ((Real.log (n M)) ^ 3 / n M) +
        (8 * Real.log (2 / α) / σ ^ 2) * Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hlog3.const_mul (8 * Real.log (2 / α) * C₀ ^ 2)).add
        (hsqrt_n.const_mul (8 * Real.log (2 / α) / σ ^ 2))
  have hbet_ev := wor_eventually_prplBet_le hσ hα0 hα1 (show 0 < 1 / (2 * B) by positivity)
    hvar hn_atTop hE_ev
  have hvar_ev : ∀ᶠ M : ℕ in atTop,
      3 * σ ^ 2 / 4 ≤ worPopVar (x M) ∧ worPopVar (x M) ≤ 5 * σ ^ 2 / 4 :=
    hvar.eventually (Icc_mem_nhds (by nlinarith) (by nlinarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hbet_ev] with M hbet
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦ mul_nonneg ?_
      (Real.sqrt_nonneg _))
    have hle := mul_le_mul_of_nonneg_left (hbet t (Finset.mem_range.mp ht)) hB0.le
    rw [show B * (1 / (2 * B)) = 1 / 2 by field_simp [hB0.ne']] at hle
    exact psiE_nonneg (hle.trans_lt (by norm_num))
  · filter_upwards [hE_ev, hvar_ev, hbet_ev, hn_atTop.eventually (eventually_ge_atTop 3)] with
      M hEM ⟨hlo, hhi⟩ hbet hn3
    set X := worObs (x M) (π M)
    set t₀ := worCutoff σ (n M)
    set m := min t₀ (n M)
    have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
    have hlog1 : 1 ≤ Real.log (n M) := one_le_log_of_three_le hn3
    have hlog_nn : 0 ≤ Real.log (n M) := by linarith
    have hpsi_bound : ∀ t < n M,
        (4 / B ^ 2) * psiE (B * prplBet X α (n M) t ω) ≤
          2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω) := fun t ht ↦ by
      set u := B * prplBet X α (n M) t ω
      have hu0 : 0 ≤ u := mul_nonneg hB0.le (prplBet_nonneg _ _ _ _ _)
      have hu_half : u ≤ 1 / 2 := by
        have hle := mul_le_mul_of_nonneg_left (hbet t ht) hB0.le
        rwa [show B * (1 / (2 * B)) = 1 / 2 by field_simp [hB0.ne']] at hle
      have hpsi_u : psiE u ≤ u ^ 2 / 4 := by
        have h := psiE_sub_sq_div_eight_le_wor hu0 hu_half (by norm_num : (1 : ℝ) / 2 < 1)
        have h6 : u ^ 3 / (12 * (1 - (1 : ℝ) / 2)) = u ^ 3 / 6 := by ring
        have hcube : u ^ 3 ≤ u ^ 2 / 2 := by nlinarith [sq_nonneg u]
        linarith [sq_nonneg u]
      have hsq_lam : (prplBet X α (n M) t ω) ^ 2 =
          2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω) := by
        rw [prplBet_def, Real.sq_sqrt
          (div_nonneg hL.le (mul_nonneg hn_pos.le (predVar_pos X t ω).le))]
      calc (4 / B ^ 2) * psiE u
          ≤ (4 / B ^ 2) * (u ^ 2 / 4) := mul_le_mul_of_nonneg_left hpsi_u (by positivity)
        _ = (prplBet X α (n M) t ω) ^ 2 := by dsimp [u]; field_simp [hB0.ne']
        _ = 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω) := hsq_lam
    rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (min_le_right t₀ (n M))]
    have hp1 : ∑ t ∈ Finset.range m,
          (4 / B ^ 2) * (psiE (B * prplBet X α (n M) t ω) *
            Real.sqrt (Real.log (n M) / (max t 1 : ℕ))) ≤
        8 * Real.log (2 / α) * C₀ ^ 2 * ((Real.log (n M)) ^ 3 / n M) := by
      have ht0_le : (t₀ : ℝ) ≤ C₀ * Real.log (n M) := by
        have h := worCutoff_le_bound hσ (by omega : 2 ≤ n M)
        dsimp [C₀]; nlinarith
      have hsr_le : Real.sqrt (Real.log (n M)) ≤ Real.log (n M) := by
        refine Real.sqrt_le_iff.mpr ⟨hlog_nn, ?_⟩; nlinarith
      calc ∑ t ∈ Finset.range m,
            (4 / B ^ 2) * (psiE (B * prplBet X α (n M) t ω) *
              Real.sqrt (Real.log (n M) / (max t 1 : ℕ)))
          ≤ ∑ _t ∈ Finset.range m,
              (8 * Real.log (2 / α) * ((t₀ : ℝ) * Real.sqrt (Real.log (n M)) / n M)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_t0 : t < t₀ := (Finset.mem_range.mp ht).trans_le (min_le_left _ _)
            have ht_n : t < n M := (Finset.mem_range.mp ht).trans_le (min_le_right _ _)
            have hinv := inv_predVar_le_of_lt_worCutoff X ht_t0 ω
            have hsr : Real.sqrt (Real.log (n M) / (max t 1 : ℕ)) ≤ Real.sqrt (Real.log (n M)) :=
              Real.sqrt_le_sqrt (div_le_self hlog_nn (by exact_mod_cast le_max_right t 1))
            have h1 := hpsi_bound t ht_n
            have h2 : 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω) ≤
                8 * Real.log (2 / α) * ((t₀ : ℝ) / n M) := by
              rw [show 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω) =
                (2 * Real.log (2 / α) / n M) * (predVar X t ω)⁻¹ by ring]
              exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
            calc (4 / B ^ 2) * (psiE (B * prplBet X α (n M) t ω) *
                    Real.sqrt (Real.log (n M) / (max t 1 : ℕ)))
                = ((4 / B ^ 2) * psiE (B * prplBet X α (n M) t ω)) *
                    Real.sqrt (Real.log (n M) / (max t 1 : ℕ)) := by ring
              _ ≤ (8 * Real.log (2 / α) * ((t₀ : ℝ) / n M)) * Real.sqrt (Real.log (n M)) :=
                    mul_le_mul (h1.trans h2) hsr (Real.sqrt_nonneg _) (by positivity)
              _ = 8 * Real.log (2 / α) * ((t₀ : ℝ) * Real.sqrt (Real.log (n M)) / n M) := by ring
        _ = (m : ℝ) * (8 * Real.log (2 / α) * ((t₀ : ℝ) * Real.sqrt (Real.log (n M)) / n M)) := by
            simp
        _ ≤ (t₀ : ℝ) * (8 * Real.log (2 / α) * ((t₀ : ℝ) * Real.sqrt (Real.log (n M)) / n M)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
        _ = 8 * Real.log (2 / α) * (((t₀ : ℝ) ^ 2 * Real.sqrt (Real.log (n M))) / n M) := by ring
        _ ≤ 8 * Real.log (2 / α) * C₀ ^ 2 * ((Real.log (n M)) ^ 3 / n M) := by
            have hcube : (t₀ : ℝ) ^ 2 * Real.sqrt (Real.log (n M)) ≤
                C₀ ^ 2 * (Real.log (n M)) ^ 3 := by
              have hsq : (t₀ : ℝ) ^ 2 ≤ C₀ ^ 2 * (Real.log (n M)) ^ 2 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ht0_le 2
              calc (t₀ : ℝ) ^ 2 * Real.sqrt (Real.log (n M))
                  ≤ (C₀ ^ 2 * (Real.log (n M)) ^ 2) * Real.log (n M) :=
                    mul_le_mul hsq hsr_le (Real.sqrt_nonneg _) (by positivity)
                _ = C₀ ^ 2 * (Real.log (n M)) ^ 3 := by ring
            have hdiv := div_le_div_of_nonneg_right hcube hn_pos.le
            exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
    have hp2 : ∑ t ∈ Finset.Ico m (n M),
          (4 / B ^ 2) * (psiE (B * prplBet X α (n M) t ω) *
            Real.sqrt (Real.log (n M) / (max t 1 : ℕ))) ≤
        (8 * Real.log (2 / α) / σ ^ 2) * Real.sqrt (Real.log (n M) / n M) := by
      have hIco_sub : Finset.Ico m (n M) ⊆ Finset.Ico 1 (n M) := fun t ht ↦ by
        rw [Finset.mem_Ico] at ht ⊢
        exact ⟨(le_min (one_le_worCutoff σ (n M)) (by omega)).trans ht.1, ht.2⟩
      have hsqrt_sum : ∑ t ∈ Finset.Ico m (n M), (1 : ℝ) / Real.sqrt t ≤ 2 * Real.sqrt (n M) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ by positivity).trans
          (sum_inv_sqrt_Ico_le (n M))
      calc ∑ t ∈ Finset.Ico m (n M),
            (4 / B ^ 2) * (psiE (B * prplBet X α (n M) t ω) *
              Real.sqrt (Real.log (n M) / (max t 1 : ℕ)))
          ≤ ∑ t ∈ Finset.Ico m (n M),
              ((4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2)) * Real.sqrt (Real.log (n M))) *
                ((1 : ℝ) / Real.sqrt t) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_n : t < n M := (Finset.mem_Ico.mp ht).2
            have ht_t0 : t₀ ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
            have ht1 : 1 ≤ t := (one_le_worCutoff σ (n M)).trans ht_t0
            have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi ht_t0 ht_n.le).1
            have h1 := hpsi_bound t ht_n
            have h2 : 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω) ≤
                4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2) := by
              calc 2 * Real.log (2 / α) / ((n M : ℝ) * predVar X t ω)
                  ≤ 2 * Real.log (2 / α) / ((n M : ℝ) * (σ ^ 2 / 2)) :=
                    div_le_div_of_nonneg_left hL.le (by positivity)
                      (mul_le_mul_of_nonneg_left hV hn_pos.le)
                _ = 4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2) := by ring
            rw [Nat.max_eq_left ht1, Real.sqrt_div hlog_nn]
            calc (4 / B ^ 2) * (psiE (B * prplBet X α (n M) t ω) *
                    (Real.sqrt (Real.log (n M)) / Real.sqrt t))
                = ((4 / B ^ 2) * psiE (B * prplBet X α (n M) t ω)) *
                    (Real.sqrt (Real.log (n M)) / Real.sqrt t) := by ring
              _ ≤ (4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2)) *
                    (Real.sqrt (Real.log (n M)) / Real.sqrt t) :=
                  mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
              _ = ((4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2)) * Real.sqrt (Real.log (n M))) *
                    ((1 : ℝ) / Real.sqrt t) := by ring
        _ = ((4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2)) * Real.sqrt (Real.log (n M))) *
              ∑ t ∈ Finset.Ico m (n M), (1 : ℝ) / Real.sqrt t := (Finset.mul_sum _ _ _).symm
        _ ≤ ((4 * Real.log (2 / α) / ((n M : ℝ) * σ ^ 2)) * Real.sqrt (Real.log (n M))) *
              (2 * Real.sqrt (n M)) :=
            mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)
        _ = (8 * Real.log (2 / α) / σ ^ 2) * Real.sqrt (Real.log (n M) / n M) := by
            rw [Real.sqrt_div hlog_nn]
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hσ2.ne']
            rw [Real.sq_sqrt hn_pos.le]; ring
    linarith

/-- **Proposition `prop:wor-limiting-width` (`newMain.tex:598–604`, App. F `1833–1875`)** for
untruncated `prplBet` and any sampling schedule `n M / M → ρ ∈ (0, 1)`: almost surely,
`γ₁^(bet)(ρ) ≤ γ₁^(PrPl-EB)(ρ) = 2 σ √(2 log(2/α)) (ρ / (-log(1 - ρ)))`. -/
theorem prop_wor_limiting_width {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P,
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) M) α (n M) ω)) ω ≤
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  set ρ' : ℝ := (1 + ρ) / 2
  have hρ_lt_ρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
  set B : ℝ := 1 / (1 - ρ')
  have hB1 : 1 ≤ B := (one_le_div (sub_pos.mpr hρ'1)).mpr (by dsimp [ρ']; linarith)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  set c₂ : ℝ := worBettingLimC2 B ρ σ α
  have hlog_α : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog_α
  have hlog_ρ : 0 < -Real.log (1 - ρ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  have hdiv_ev : ∀ᶠ M : ℕ in atTop, (n M : ℝ) / M ≤ ρ' :=
    hn_ratio.eventually (Iic_mem_nhds hρ_lt_ρ')
  have hC3_nn : 0 ≤ worQuadApproxConst B σ α ρ := by
    rw [worQuadApproxConst_def, worWeightedMeanConst_def]
    have hc2_pos : 0 < worBettingLimC2 B ρ σ α := worBettingLimC2_pos hB1 hρ0 hρ1 hσ hα0 hα1
    positivity
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1,
    (lemma_wor_lemma_3 hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio).2,
    worFirstOrderWidth_prplCI hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio] with ω hE_ev hL3 ⟨_, hprpl⟩
  refine ⟨?_, hprpl⟩
  rw [hprpl]
  -- Define the numerator and denominator sequences for the uniform upper bound.
  let Q₁ : ℕ → ℝ := fun M ↦
    (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
      (worObs (x M) (π M) t ω - worPopMean (x M)) ^ 2 *
        psiE (B * prplBet (worObs (x M) (π M)) α (n M) t ω)
  let Q₂ : ℕ → ℝ := fun M ↦
    (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
      psiE (B * prplBet (worObs (x M) (π M)) α (n M) t ω) *
        Real.sqrt (Real.log (n M) / (max t 1 : ℕ))
  let D : ℕ → ℝ := fun M ↦
    ∑ t ∈ Finset.range (n M),
      prplBet (worObs (x M) (π M)) α (n M) t ω * worWeight M t
  let f : ℕ → ℝ := fun M ↦
    2 * (Real.log (2 / α) + Q₁ M + worQuadApproxConst B σ α ρ * Q₂ M) /
      ((1 / Real.sqrt (n M)) * D M)
  have hQ₁ : Tendsto Q₁ atTop (𝓝 (Real.log (2 / α))) := by
    have h := wor_psiE_weighted_sum_tendsto_of_event hσ hα0 hα1 hB1 hvar hn_atTop
      (d := fun M t ↦ (worObs (x M) (π M) t ω - worPopMean (x M)) ^ 2)
      (fun _ _ ↦ sq_nonneg _)
      (fun M t ↦ by
        have hXt := worObs_mem_Icc (hx M) (π M) t ω
        have hμ : worPopMean (x M) ∈ Set.Icc (0 : ℝ) 1 := by
          rcases M.eq_zero_or_pos with rfl | hM1
          · rw [worPopMean_def]; simp
          · exact worPopMean_mem_Icc hM1 (hx M)
        nlinarith [hXt.1, hXt.2, hμ.1, hμ.2])
      (wor_centered_sq_avg_tendsto_of_event hx hvar hn_atTop hn_le hE_ev) hE_ev
    rwa [mul_div_cancel_right₀ _ (sq_pos_of_pos hσ).ne'] at h
  have hQ₂ : Tendsto Q₂ atTop (𝓝 0) :=
    wor_psiE_sqrt_log_div_tendsto_zero hσ hα0 hα1 hB1 hvar hn_atTop hE_ev
  have hden := wor_weighted_bet_sum_tendsto_of_event hσ hα0 hα1 hρ0 hρ1 hvar hn_lt hn_ratio hE_ev
  have hden_pos : 0 < (1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ) := by
    positivity
  have hf_tend : Tendsto f atTop (𝓝 (worPrplLimitingWidth σ α ρ)) := by
    have hnum : Tendsto (fun M : ℕ ↦
        2 * (Real.log (2 / α) + Q₁ M + worQuadApproxConst B σ α ρ * Q₂ M))
        atTop (𝓝 (4 * Real.log (2 / α))) := by
      have h := (((tendsto_const_nhds (x := Real.log (2 / α))).add hQ₁).add
        (hQ₂.const_mul (worQuadApproxConst B σ α ρ))).const_mul 2
      rwa [mul_zero, add_zero, show 2 * (Real.log (2 / α) + Real.log (2 / α)) =
        4 * Real.log (2 / α) by ring] at h
    have hq := hnum.div hden hden_pos.ne'
    have hlim_eq : 4 * Real.log (2 / α) /
        ((1 / ρ) * (-Real.log (1 - ρ)) * (Real.sqrt (2 * Real.log (2 / α)) / σ)) =
        worPrplLimitingWidth σ α ρ := by
      rw [worPrplLimitingWidth_def]
      field_simp [hρ0.ne', hlog_ρ.ne', hσ.ne', (Real.sqrt_pos.mpr (mul_pos two_pos hlog_α)).ne']
      rw [Real.sq_sqrt (by positivity)]; ring
    rwa [hlim_eq] at hq
  refine worFirstOrderWidth_le_of_eventually_le ?_ hf_tend
  filter_upwards [hL3, hdiv_ev, hn_lt,
    wor_eventually_prplBet_le hσ hα0 hα1 (show 0 < 1 / (2 * B) by positivity)
      hvar hn_atTop hE_ev] with M ⟨hMN, hquad⟩ hdiv ⟨hn1, hnM⟩ hbet
  set X := worObs (x M) (π M)
  set lam := prplBet X α (n M)
  have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n M) := Real.sqrt_pos.mpr hn_pos
  have hlamB : ∀ t < n M, B * lam t ω < 1 := fun t ht ↦ by
    have hle := mul_le_mul_of_nonneg_left (hbet t ht) hB0.le
    rw [show B * (1 / (2 * B)) = 1 / 2 by field_simp [hB0.ne']] at hle; linarith
  have hwB : ∀ t < n M, worWeight M t ≤ B := fun t ht ↦
    worWeight_le_of_div_le ht hnM hρ'1 hdiv
  have hD_pos : 0 < D M := by
    refine Finset.sum_pos' (fun t ht ↦ mul_nonneg (prplBet_nonneg _ _ _ _ _)
      (zero_le_one.trans (one_le_worWeight ((Finset.mem_range.mp ht).trans hnM))))
      ⟨0, Finset.mem_range.mpr hn1, mul_pos ?_ (zero_lt_one.trans_le (one_le_worWeight (by omega)))⟩
    rw [prplBet_def]
    exact Real.sqrt_pos.mpr (div_pos hL (mul_pos hn_pos (predVar_pos X 0 ω)))
  have hsub_fan : worBettingCI (worSymmBettingWealth X lam M) α (n M) ω ⊆
      worFanCI X lam α B M (n M) ω :=
    worBettingCI_subset_worFanCI hB1 hnM (fun t _ ↦ worObs_mem_Icc (hx M) (π M) t ω)
      (fun _ _ ↦ prplBet_nonneg _ _ _ _ _) hlamB hwB hD_pos
  have hsub_band : worFanCI X lam α B M (n M) ω ⊆ worBandCI X lam c₂ M (n M) ω :=
    worFanCI_subset_worBandCI_of_ge_threshold hα0 hα1 hnM hlamB hMN
  let R : ℝ := (Real.log (2 / α) + Q₁ M + worQuadApproxConst B σ α ρ * Q₂ M) / D M
  have hQ₁_nn : 0 ≤ Q₁ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦
    mul_nonneg (sq_nonneg _) (psiE_nonneg (hlamB t (Finset.mem_range.mp ht))))
  have hQ₂_nn : 0 ≤ Q₂ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦
    mul_nonneg (psiE_nonneg (hlamB t (Finset.mem_range.mp ht))) (Real.sqrt_nonneg _))
  have hR_nn : 0 ≤ R :=
    div_nonneg (by nlinarith [hlog_α.le, hQ₁_nn, mul_nonneg hC3_nn hQ₂_nn]) hD_pos.le
  have hci_sub : worBettingCI (worSymmBettingWealth X lam M) α (n M) ω ⊆
      Set.Icc (worWeightedMean X lam M (n M) ω - R) (worWeightedMean X lam M (n M) ω + R) := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := mem_worSymmBetting_quadratic_bounds hB1 hnM
      (fun t _ ↦ worObs_mem_Icc (hx M) (π M) t ω) (fun _ _ ↦ prplBet_nonneg _ _ _ _ _)
      hlamB hwB hD_pos hm
    have hm_band : m ∈ worBandCI X lam c₂ M (n M) ω := hsub_band (hsub_fan hm)
    have hsum_le : (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
          psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2 ≤
        Q₁ M + worQuadApproxConst B σ α ρ * Q₂ M := by
      have hterm : ∑ t ∈ Finset.range (n M),
            psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2 ≤
          ∑ t ∈ Finset.range (n M),
            ((X t ω - worPopMean (x M)) ^ 2 * psiE (B * lam t ω) +
              worQuadApproxConst B σ α ρ *
                (psiE (B * lam t ω) * Real.sqrt (Real.log (n M) / (max t 1 : ℕ)))) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_n : t < n M := Finset.mem_range.mp ht
        have hpsi_nn : 0 ≤ psiE (B * lam t ω) := psiE_nonneg (hlamB t ht_n)
        have hq := hquad m hm_band t ht_n
        have hmul := mul_le_mul_of_nonneg_left hq hpsi_nn
        linarith
      calc (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
              psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2
          ≤ (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
              ((X t ω - worPopMean (x M)) ^ 2 * psiE (B * lam t ω) +
                worQuadApproxConst B σ α ρ *
                  (psiE (B * lam t ω) * Real.sqrt (Real.log (n M) / (max t 1 : ℕ)))) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = Q₁ M + worQuadApproxConst B σ α ρ * Q₂ M := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp [Q₁, Q₂]; ring
    have hdiv_le : (Real.log (2 / α) + (4 / B ^ 2) * ∑ t ∈ Finset.range (n M),
          psiE (B * lam t ω) * (X t ω - worCondMean X M m t ω) ^ 2) / D M ≤ R :=
      div_le_div_of_nonneg_right (by linarith) hD_pos.le
    exact ⟨by linarith, by linarith⟩
  have hw_le : ciWidth (worBettingCI (worSymmBettingWealth X lam M) α (n M) ω) ≤ 2 * R :=
    (ciWidth_le_sub (by linarith) hci_sub).trans_eq (by ring)
  calc Real.sqrt (n M) * ciWidth (worBettingCI (worSymmBettingWealth X lam M) α (n M) ω)
      ≤ Real.sqrt (n M) * (2 * R) := mul_le_mul_of_nonneg_left hw_le hsqrt_pos.le
    _ = f M := by dsimp [f, R]; field_simp [hsqrt_pos.ne', hD_pos.ne']

/-- **Proposition `prop:wor-limiting-width` (`newMain.tex:598–604`)** for truncated bets
`prplBetTrunc` (`c > 0`, e.g. `c ∈ (0, 1)`): almost surely,
`γ₁^(bet)(ρ) ≤ γ₁^(PrPl-EB)(ρ) = 2 σ √(2 log(2/α)) (ρ / (-log(1 - ρ)))`. -/
theorem prop_wor_limiting_width_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α c ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P,
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) M) α (n M) ω)) ω ≤
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) := by
  obtain ⟨hx, hσ, hvar⟩ := worLimitingAssumption_iff.mp hA
  have hn_atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M := hn_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  filter_upwards [(lemma_eb_cs_width_2 hx hπ hρ0 hn_le hn_ratio).2.1,
    prop_wor_limiting_width hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio,
    worFirstOrderWidth_prplCI_trunc hA hα0 hα1 hc0 hρ0 hρ1 hπ hn_lt hn_ratio]
    with ω hE_ev ⟨hbet_le, hprpl⟩ ⟨_, hprpl_t⟩
  have hbet_eq : worFirstOrderWidth n (fun M ω ↦
      ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
        (prplBetTrunc (worObs (x M) (π M)) c α (n M)) M) α (n M) ω)) ω =
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) M) α (n M) ω)) ω := by
    rw [worFirstOrderWidth_def, worFirstOrderWidth_def]
    refine Filter.limsup_congr ?_
    filter_upwards [wor_eventually_prplBet_le hσ hα0 hα1 hc0 hvar hn_atTop hE_ev] with M hbet
    have hci_eq : worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
        (prplBetTrunc (worObs (x M) (π M)) c α (n M)) M) α (n M) ω =
        worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) M) α (n M) ω := by
      ext m
      simp only [mem_worBettingCI_iff, worSymmBettingWealth_def, worBettingWealth_def]
      have hp1 : ∏ t ∈ Finset.range (n M),
            (1 + prplBetTrunc (worObs (x M) (π M)) c α (n M) t ω *
              (worObs (x M) (π M) t ω - worCondMean (worObs (x M) (π M)) M m t ω)) =
          ∏ t ∈ Finset.range (n M),
            (1 + prplBet (worObs (x M) (π M)) α (n M) t ω *
              (worObs (x M) (π M) t ω - worCondMean (worObs (x M) (π M)) M m t ω)) :=
        Finset.prod_congr rfl fun t ht ↦ by
          rw [prplBetTrunc_def, min_eq_right (hbet t (Finset.mem_range.mp ht))]
      have hp2 : ∏ t ∈ Finset.range (n M),
            (1 + -prplBetTrunc (worObs (x M) (π M)) c α (n M) t ω *
              (worObs (x M) (π M) t ω - worCondMean (worObs (x M) (π M)) M m t ω)) =
          ∏ t ∈ Finset.range (n M),
            (1 + -prplBet (worObs (x M) (π M)) α (n M) t ω *
              (worObs (x M) (π M) t ω - worCondMean (worObs (x M) (π M)) M m t ω)) :=
        Finset.prod_congr rfl fun t ht ↦ by
          rw [prplBetTrunc_def, min_eq_right (hbet t (Finset.mem_range.mp ht))]
      rw [hp1, hp2]
    rw [hci_eq]
  rw [hbet_eq, hprpl_t]
  exact ⟨hbet_le.trans_eq hprpl, rfl⟩

/-! ### 3. Specializations to `n = ⌈ρ M⌉` and `n = ⌊ρ M⌋` -/

private lemma wor_ceil_schedule {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ᶠ M : ℕ in atTop, 1 ≤ ⌈ρ * (M : ℝ)⌉₊ ∧ ⌈ρ * (M : ℝ)⌉₊ < M) ∧
    Tendsto (fun M : ℕ ↦ (⌈ρ * (M : ℝ)⌉₊ : ℝ) / M) atTop (𝓝 ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  constructor
  · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (1 - ρ))
    filter_upwards [eventually_ge_atTop (max M₀ 1)] with M hM
    have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hgt : 1 / (1 - ρ) < (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hM))
    have hgap : 1 < (1 - ρ) * (M : ℝ) := (div_lt_iff₀ h1mρ).mp hgt |>.trans_eq (mul_comm _ _)
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hρ0 hM_pos)).ne', ?_⟩
    have hlt : (⌈ρ * (M : ℝ)⌉₊ : ℝ) < (M : ℝ) :=
      (Nat.ceil_lt_add_one (mul_nonneg hρ0.le hM_pos.le)).trans (by linarith)
    exact Nat.cast_lt.mp hlt
  · have hhi : Tendsto (fun M : ℕ ↦ ρ + (1 : ℝ) / M) atTop (𝓝 ρ) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ρ)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      exact (le_div_iff₀ hM_pos).mpr (Nat.le_ceil (ρ * (M : ℝ)))
    · filter_upwards [eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      have hlt := (Nat.ceil_lt_add_one (mul_nonneg hρ0.le hM_pos.le)).le
      have hmul : (ρ + 1 / (M : ℝ)) * M = ρ * M + 1 := by field_simp [hM_pos.ne']
      exact (div_le_iff₀ hM_pos).mpr (by linarith)

private lemma wor_floor_schedule {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ᶠ M : ℕ in atTop, 1 ≤ ⌊ρ * (M : ℝ)⌋₊ ∧ ⌊ρ * (M : ℝ)⌋₊ < M) ∧
    Tendsto (fun M : ℕ ↦ (⌊ρ * (M : ℝ)⌋₊ : ℝ) / M) atTop (𝓝 ρ) := by
  constructor
  · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ρ)
    filter_upwards [eventually_ge_atTop (max M₀ 1)] with M hM
    have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hgt : 1 / ρ < (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hM))
    have h1le : ((1 : ℕ) : ℝ) ≤ ρ * (M : ℝ) := by
      simpa only [Nat.cast_one] using ((div_lt_iff₀ hρ0).mp hgt).le.trans_eq (mul_comm _ _)
    refine ⟨Nat.le_floor h1le, ?_⟩
    have hlt : (⌊ρ * (M : ℝ)⌋₊ : ℝ) < (M : ℝ) :=
      (Nat.floor_le (mul_nonneg hρ0.le hM_pos.le)).trans_lt (by nlinarith)
    exact Nat.cast_lt.mp hlt
  · have hlo : Tendsto (fun M : ℕ ↦ ρ - (1 : ℝ) / M) atTop (𝓝 ρ) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ρ)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      have hlt := (Nat.sub_one_lt_floor (ρ * (M : ℝ))).le
      have hmul : (ρ - 1 / (M : ℝ)) * M = ρ * M - 1 := by field_simp [hM_pos.ne']
      exact (le_div_iff₀ hM_pos).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      exact (div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg hρ0.le hM_pos.le))

/-- **Proposition `prop:wor-limiting-width` (`newMain.tex:595, 598–604`)** specialized to the
ceiling schedule `n(M) = ⌈ρ M⌉`. -/
theorem prop_wor_limiting_width_ceil {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P) :
    let n : ℕ → ℕ := fun M ↦ ⌈ρ * (M : ℝ)⌉₊
    ∀ᵐ ω ∂P,
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) M) α (n M) ω)) ω ≤
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) :=
  let ⟨hn_lt, hn_ratio⟩ := wor_ceil_schedule hρ0 hρ1
  prop_wor_limiting_width hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio

/-- **Proposition `prop:wor-limiting-width` (`newMain.tex:600–604`)** specialized to the
floor schedule `n(M) = ⌊ρ M⌋`. -/
theorem prop_wor_limiting_width_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P) :
    let n : ℕ → ℕ := fun M ↦ ⌊ρ * (M : ℝ)⌋₊
    ∀ᵐ ω ∂P,
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) M) α (n M) ω)) ω ≤
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBet (worObs (x M) (π M)) α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) :=
  let ⟨hn_lt, hn_ratio⟩ := wor_floor_schedule hρ0 hρ1
  prop_wor_limiting_width hA hα0 hα1 hρ0 hρ1 hπ hn_lt hn_ratio

/-- Truncated-bet version of `prop_wor_limiting_width_ceil` (`n(M) = ⌈ρ M⌉`). -/
theorem prop_wor_limiting_width_ceil_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α c ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P) :
    let n : ℕ → ℕ := fun M ↦ ⌈ρ * (M : ℝ)⌉₊
    ∀ᵐ ω ∂P,
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) M) α (n M) ω)) ω ≤
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) :=
  let ⟨hn_lt, hn_ratio⟩ := wor_ceil_schedule hρ0 hρ1
  prop_wor_limiting_width_trunc hA hα0 hα1 hc0 hρ0 hρ1 hπ hn_lt hn_ratio

/-- Truncated-bet version of `prop_wor_limiting_width_floor` (`n(M) = ⌊ρ M⌋`). -/
theorem prop_wor_limiting_width_floor_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ} {σ α c ρ : ℝ}
    (hA : WorLimitingAssumption x σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P) :
    let n : ℕ → ℕ := fun M ↦ ⌊ρ * (M : ℝ)⌋₊
    ∀ᵐ ω ∂P,
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worBettingCI (worSymmBettingWealth (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) M) α (n M) ω)) ω ≤
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω ∧
      worFirstOrderWidth n (fun M ω ↦
        ciWidth (worPrplCI (worObs (x M) (π M))
          (prplBetTrunc (worObs (x M) (π M)) c α (n M)) α M (n M) ω)) ω =
        (worPrplLimitingWidth σ α ρ : EReal) :=
  let ⟨hn_lt, hn_ratio⟩ := wor_floor_schedule hρ0 hρ1
  prop_wor_limiting_width_trunc hA hα0 hα1 hc0 hρ0 hρ1 hπ hn_lt hn_ratio

end Papers.arxiv_2310_01547

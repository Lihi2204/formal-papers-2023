module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Morales Herrera, Raúl
   Salgado-García, "Trend patterns statistics for assessing irreversibility in cryptocurrencies:
   time-asymmetry versus inefficiency", arXiv:2307.08612 (v1), https://arxiv.org/abs/2307.08612.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08612.TrendPatterns
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.PMF
import TauCeti.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Trend Irreversibility Index and Entropy Production Rate for Biased Random Walks

Formalization of the nearest-neighbor biased random walk on $\mathbb{Z}$, the geometric law of
its uptrend and downtrend durations $T_{\uparrow}(0)$ and $T_{\downarrow}(0)$, and the exact
proportionality between the trend irreversibility index $I_{\mathrm{T}}$ and the entropy
production rate $e_{\mathrm{p}}$ from Section 2.2 of Morales Herrera and Salgado-García
(`arXiv:2307.08612v1`).

## Main declarations
- `rwStepPMF`, `rwKernel`, `rwLaw`, `rwEntropyProductionRate`: one-step transition PMF, Markov
  kernel, path law starting at $0$, and Cocconi et al. entropy production rate $e_{\mathrm{p}}(p)$
  of the nearest-neighbor biased random walk on $\mathbb{Z}$.
- `uptrendDist_rwLaw_singleton`, `downtrendDist_rwLaw_singleton`,
  `isProbabilityMeasure_uptrendDist_rwLaw`, `isProbabilityMeasure_downtrendDist_rwLaw`: geometric
  laws $P_{\uparrow}(n) = p^n(1 - p)$ and $P_{\downarrow}(n) = (1 - p)^n p$ on $\mathbb{N}$.
- `prop_DKL_up_down`, `prop_DKL_up_down_of_hasLaw`, `eq_DKL_down_up`: exact identities
  $D_{\mathrm{KL}}(P_{\uparrow} \parallel P_{\downarrow}) = e_{\mathrm{p}} / (1 - p)$ and
  $D_{\mathrm{KL}}(P_{\downarrow} \parallel P_{\uparrow}) = e_{\mathrm{p}} / p$ for
  $p \in (0, 1)$.
- `errata_swapped_trend_inequalities_counterexample`,
  `errata_unnormalized_ep_singularity_counterexample`: counterexamples witnessing source
  statement discrepancies documented in `README.md#formalization-notes`.

## Source correspondence
In `CryptoIrreversibility.tex` (`arXiv:2307.08612v1`):
- Section 2.2, Eqs. (15)–(17): `rwStepPMF`, `rwKernel`, `rwLaw`,
  `uptrendDist_rwLaw_singleton`, `downtrendDist_rwLaw_singleton`.
- Section 2.2, Eq. (19) (citing Cocconi et al.): `rwEntropyProductionRate`.
- Proposition 2.1 (Eqs. (13) and (20)): `prop_DKL_up_down`, `prop_DKL_up_down_of_hasLaw`.
- Section 2.2, Eq. (21): `eq_DKL_down_up`.
-/

public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2307_08612

section RandomWalkModel

/-- One-step transition probability mass function on $\mathbb{Z}$ moving right ($a \mapsto a + 1$)
with probability $p$ and left ($a \mapsto a - 1$) with probability $1 - p$. -/
@[expose] noncomputable def rwStepPMF (p : ℝ≥0) (hp : p ≤ 1) (a : ℤ) : PMF ℤ :=
  ⟨fun b : ℤ ↦
      if b = a + 1 then (p : ℝ≥0∞)
      else if b = a - 1 then ((1 - p : ℝ≥0) : ℝ≥0∞)
      else 0, by
    have hsum :
        HasSum
          (fun b : ℤ ↦
            if b = a + 1 then (p : ℝ≥0∞)
            else if b = a - 1 then ((1 - p : ℝ≥0) : ℝ≥0∞)
            else 0)
          ((p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞)) := by
      convert (hasSum_ite_eq (a + 1) (p : ℝ≥0∞)).add
        (hasSum_ite_eq (a - 1) ((1 - p : ℝ≥0) : ℝ≥0∞)) using 1
      ext b
      split_ifs with h1 h2 <;> simp_all
      omega
    have hone : (p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
    rwa [hone] at hsum⟩

/-- Explicit transition probability formula
$M(a, b) = p\,\delta_{a+1, b} + (1 - p)\,\delta_{a-1, b}$ (Eq. (15)). -/
lemma rwStepPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (a b : ℤ) :
    rwStepPMF p hp a b =
      (if b = a + 1 then (p : ℝ≥0∞) else 0) +
        (if b = a - 1 then ((1 - p : ℝ≥0) : ℝ≥0∞) else 0) := by
  change (if b = a + 1 then (p : ℝ≥0∞) else if b = a - 1 then ((1 - p : ℝ≥0) : ℝ≥0∞) else 0) = _
  split_ifs with h1 h2 <;> simp_all
  omega

/-- Probability of stepping right from $a$ to $a + 1$. -/
@[simp]
lemma rwStepPMF_apply_add_one (p : ℝ≥0) (hp : p ≤ 1) (a : ℤ) :
    rwStepPMF p hp a (a + 1) = p := by
  have hne : a + 1 ≠ a - 1 := by omega
  simp [rwStepPMF_apply, hne]

/-- Probability of stepping left from $a$ to $a - 1$. -/
@[simp]
lemma rwStepPMF_apply_sub_one (p : ℝ≥0) (hp : p ≤ 1) (a : ℤ) :
    rwStepPMF p hp a (a - 1) = (1 - p : ℝ≥0) := by
  have hne : a - 1 ≠ a + 1 := by omega
  simp [rwStepPMF_apply, hne]

/-- Non-adjacent transitions of the nearest-neighbor random walk have probability zero. -/
lemma rwStepPMF_apply_of_ne {p : ℝ≥0} {hp : p ≤ 1} {a b : ℤ}
    (h1 : b ≠ a + 1) (h2 : b ≠ a - 1) :
    rwStepPMF p hp a b = 0 := by
  simp [rwStepPMF_apply, h1, h2]

/-- Markov transition kernel on $\mathbb{Z}$ for the biased nearest-neighbor random walk. -/
@[expose] noncomputable def rwKernel (p : ℝ≥0) (hp : p ≤ 1) : Kernel ℤ ℤ :=
  Kernel.ofPMF (rwStepPMF p hp)

/-- Definitional unfolding of `rwKernel`. -/
lemma rwKernel_def (p : ℝ≥0) (hp : p ≤ 1) :
    rwKernel p hp = Kernel.ofPMF (rwStepPMF p hp) := rfl

instance (p : ℝ≥0) (hp : p ≤ 1) : IsMarkovKernel (rwKernel p hp) := by
  rw [rwKernel_def]
  infer_instance

/-- Singleton transition probability under `rwKernel`. -/
@[simp]
lemma rwKernel_apply_singleton (p : ℝ≥0) (hp : p ≤ 1) (a b : ℤ) :
    rwKernel p hp a {b} = rwStepPMF p hp a b := by
  rw [rwKernel_def, Kernel.ofPMF_apply_singleton]

/-- Path law on $\mathbb{N} \to \mathbb{Z}$ of the biased nearest-neighbor random walk started
at the origin $0 \in \mathbb{Z}$. -/
@[expose] noncomputable def rwLaw (p : ℝ≥0) (hp : p ≤ 1) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (rwKernel p hp)

/-- Definitional unfolding of `rwLaw`. -/
lemma rwLaw_def (p : ℝ≥0) (hp : p ≤ 1) :
    rwLaw p hp = TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (rwKernel p hp) :=
  rfl

instance (p : ℝ≥0) (hp : p ≤ 1) : IsProbabilityMeasure (rwLaw p hp) := by
  rw [rwLaw_def]
  infer_instance

/-- Entropy production rate $e_{\mathrm{p}}(p) = (2p - 1) \log(p / (1 - p))$ of the biased
nearest-neighbor random walk on $\mathbb{Z}$ (Eq. (19)). -/
@[expose] noncomputable def rwEntropyProductionRate (p : ℝ) : ℝ :=
  (2 * p - 1) * Real.log (p / (1 - p))

/-- Definitional unfolding of `rwEntropyProductionRate`. -/
lemma rwEntropyProductionRate_def (p : ℝ) :
    rwEntropyProductionRate p = (2 * p - 1) * Real.log (p / (1 - p)) := rfl

/-- Symmetry of the entropy production rate under $p \mapsto 1 - p$. -/
lemma rwEntropyProductionRate_one_sub (p : ℝ) :
    rwEntropyProductionRate (1 - p) = rwEntropyProductionRate p := by
  simp only [rwEntropyProductionRate_def, sub_sub_cancel]
  have hlog : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
    rw [← inv_div, Real.log_inv]
  rw [hlog]
  ring

end RandomWalkModel

section GeometricTrendLaws

private lemma rwLaw_prefix_singleton (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) (w : Fin (m + 1) → ℤ) :
    rwLaw p hp {x : ℕ → ℤ | ∀ i : Fin (m + 1), x i.val = w i} =
      (Measure.dirac (0 : ℤ)) {w 0} * ∏ i : Fin m, rwStepPMF p hp (w i.castSucc) (w i.succ) := by
  have hset : {x : ℕ → ℤ | ∀ i : Fin (m + 1), x i.val = w i} =
      (fun x (i : Fin (m + 1)) ↦ x i.val) ⁻¹' {w} := by
    ext x
    simp [funext_iff]
  have hmeas : Measurable (fun x : ℕ → ℤ ↦ fun i : Fin (m + 1) ↦ x i.val) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton w), rwLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp

private lemma rwLaw_uptrend_cylinder (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    rwLaw p hp {x : ℕ → ℤ | (∀ k : Fin (n + 1), x k.val = (k.val : ℤ)) ∧ x (n + 1) = (n : ℤ) - 1} =
      ENNReal.ofReal ((p : ℝ) ^ n * (1 - (p : ℝ))) := by
  let w : Fin (n + 2) → ℤ :=
    fun i ↦ if i.val < n + 1 then (i.val : ℤ) else (n : ℤ) - 1
  have hset : {x : ℕ → ℤ | (∀ k : Fin (n + 1), x k.val = (k.val : ℤ)) ∧ x (n + 1) = (n : ℤ) - 1} =
      {x : ℕ → ℤ | ∀ i : Fin (n + 2), x i.val = w i} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hk, hlast⟩ i
      by_cases hi : i.val < n + 1
      · simp only [w, hi, ↓reduceIte]
        exact hk ⟨i.val, hi⟩
      · have hi_eq : i.val = n + 1 := by omega
        simp [w, hi_eq, hlast]
    · intro hall
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk := hall k.castSucc
        simp only [w, Fin.val_castSucc, k.isLt, ↓reduceIte] at hk
        exact hk
      · have hlast := hall (Fin.last (n + 1))
        simp only [w, Fin.val_last, lt_self_iff_false, ↓reduceIte] at hlast
        exact hlast
  rw [hset, rwLaw_prefix_singleton]
  have hw0 : w 0 = 0 := by simp [w]
  rw [hw0, Measure.dirac_apply_of_mem (mem_singleton 0), one_mul]
  have hprod :
      (∏ i : Fin (n + 1), rwStepPMF p hp (w i.castSucc) (w i.succ)) =
        (p : ℝ≥0∞) ^ n * ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [Fin.prod_univ_castSucc]
    have hlast_step :
        rwStepPMF p hp (w (Fin.last n).castSucc) (w (Fin.last n).succ) =
          ((1 - p : ℝ≥0) : ℝ≥0∞) := by
      have h1 : w (Fin.last n).castSucc = (n : ℤ) := by simp [w]
      have h2 : w (Fin.last n).succ = (n : ℤ) - 1 := by simp [w]
      rw [h1, h2, rwStepPMF_apply_sub_one]
    have hinit_step :
        (∏ j : Fin n, rwStepPMF p hp (w j.castSucc.castSucc) (w j.castSucc.succ)) =
          (p : ℝ≥0∞) ^ n := by
      have hterm (j : Fin n) :
          rwStepPMF p hp (w j.castSucc.castSucc) (w j.castSucc.succ) = (p : ℝ≥0∞) := by
        have hj1 : j.val < n + 1 := by omega
        have hj2 : j.val + 1 < n + 1 := by omega
        have h1 : w j.castSucc.castSucc = (j.val : ℤ) := by
          simp only [w, Fin.val_castSucc, hj1, ↓reduceIte]
        have h2 : w j.castSucc.succ = (j.val : ℤ) + 1 := by
          simp only [w, Fin.val_succ, Fin.val_castSucc, hj2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [h1, h2, rwStepPMF_apply_add_one]
      simp [hterm]
    rw [hinit_step, hlast_step]
  rw [hprod]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hq_eq : ((1 - p : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hp0]
  rw [ENNReal.ofReal_mul (pow_nonneg hp0 n), ENNReal.ofReal_pow hp0 n, ENNReal.ofReal_coe_nnreal,
    hq_eq]

private lemma rwLaw_downtrend_cylinder (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    rwLaw p hp
        {x : ℕ → ℤ | (∀ k : Fin (n + 1), x k.val = -(k.val : ℤ)) ∧ x (n + 1) = -(n : ℤ) + 1} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) := by
  let w : Fin (n + 2) → ℤ :=
    fun i ↦ if i.val < n + 1 then -(i.val : ℤ) else -(n : ℤ) + 1
  have hset :
      {x : ℕ → ℤ | (∀ k : Fin (n + 1), x k.val = -(k.val : ℤ)) ∧ x (n + 1) = -(n : ℤ) + 1} =
        {x : ℕ → ℤ | ∀ i : Fin (n + 2), x i.val = w i} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hk, hlast⟩ i
      by_cases hi : i.val < n + 1
      · simp only [w, hi, ↓reduceIte]
        exact hk ⟨i.val, hi⟩
      · have hi_eq : i.val = n + 1 := by omega
        simp [w, hi_eq, hlast]
    · intro hall
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk := hall k.castSucc
        simp only [w, Fin.val_castSucc, k.isLt, ↓reduceIte] at hk
        exact hk
      · have hlast := hall (Fin.last (n + 1))
        simp only [w, Fin.val_last, lt_self_iff_false, ↓reduceIte] at hlast
        exact hlast
  rw [hset, rwLaw_prefix_singleton]
  have hw0 : w 0 = 0 := by simp [w]
  rw [hw0, Measure.dirac_apply_of_mem (mem_singleton 0), one_mul]
  have hprod :
      (∏ i : Fin (n + 1), rwStepPMF p hp (w i.castSucc) (w i.succ)) =
        ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n * (p : ℝ≥0∞) := by
    rw [Fin.prod_univ_castSucc]
    have hlast_step :
        rwStepPMF p hp (w (Fin.last n).castSucc) (w (Fin.last n).succ) = (p : ℝ≥0∞) := by
      have h1 : w (Fin.last n).castSucc = -(n : ℤ) := by simp [w]
      have h2 : w (Fin.last n).succ = -(n : ℤ) + 1 := by simp [w]
      rw [h1, h2, rwStepPMF_apply_add_one]
    have hinit_step :
        (∏ j : Fin n, rwStepPMF p hp (w j.castSucc.castSucc) (w j.castSucc.succ)) =
          ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n := by
      have hterm (j : Fin n) :
          rwStepPMF p hp (w j.castSucc.castSucc) (w j.castSucc.succ) =
            ((1 - p : ℝ≥0) : ℝ≥0∞) := by
        have hj1 : j.val < n + 1 := by omega
        have hj2 : j.val + 1 < n + 1 := by omega
        have h1 : w j.castSucc.castSucc = -(j.val : ℤ) := by
          simp only [w, Fin.val_castSucc, hj1, ↓reduceIte]
        have h2 : w j.castSucc.succ = -(j.val : ℤ) - 1 := by
          simp only [w, Fin.val_succ, Fin.val_castSucc, hj2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          omega
        rw [h1, h2, rwStepPMF_apply_sub_one]
      simp [hterm]
    rw [hinit_step, hlast_step]
  rw [hprod]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hq0 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp
  have hq_eq : ((1 - p : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hp0]
  rw [ENNReal.ofReal_mul (pow_nonneg hq0 n), ENNReal.ofReal_pow hq0 n, hq_eq,
    ENNReal.ofReal_coe_nnreal]

private lemma rwLaw_ae_valid_steps (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ᵐ x ∂(rwLaw p hp), x 0 = 0 ∧ ∀ t : ℕ, x (t + 1) = x t + 1 ∨ x (t + 1) = x t - 1 := by
  refine Filter.Eventually.and ?_ ?_
  · rw [rwLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (rwKernel p hp) (0 : ℤ)
  · rw [ae_all_iff]
    intro t
    rw [ae_iff]
    let bad : Set (ℤ × ℤ) := {ab | ¬ (ab.2 = ab.1 + 1 ∨ ab.2 = ab.1 - 1)}
    have hmeas_pair : Measurable (fun x : ℕ → ℤ ↦ (x t, x (t + 1))) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hset : {x : ℕ → ℤ | ¬ (x (t + 1) = x t + 1 ∨ x (t + 1) = x t - 1)} =
        (fun x : ℕ → ℤ ↦ (x t, x (t + 1))) ⁻¹' bad := rfl
    rw [hset, ← Measure.map_apply hmeas_pair (Set.to_countable bad).measurableSet, rwLaw_def,
      TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply (Set.to_countable bad).measurableSet]
    have hzero (a : ℤ) : rwKernel p hp a (Prod.mk a ⁻¹' bad) = 0 := by
      have hcnt : (Prod.mk a ⁻¹' bad).Countable := Set.to_countable _
      rw [← Set.biUnion_of_singleton (Prod.mk a ⁻¹' bad), measure_biUnion_null_iff hcnt]
      intro b hb
      simp only [bad, mem_preimage, mem_ofPred_eq, not_or] at hb
      rw [rwKernel_apply_singleton, rwStepPMF_apply_of_ne hb.1 hb.2]
    simp_rw [hzero]
    simp

private lemma rwLaw_uptrendDuration_ae_iff {p : ℝ≥0} (hp1 : p < 1) (n : ℕ) :
    {x : ℕ → ℤ | uptrendDuration (fun t ↦ x t) 0 = n} =ᵐ[rwLaw p hp1.le]
      {x : ℕ → ℤ | (∀ k : Fin (n + 1), x k.val = (k.val : ℤ)) ∧ x (n + 1) = (n : ℤ) - 1} := by
  have hall_inc : rwLaw p hp1.le {x : ℕ → ℤ | ∀ t : ℕ, x t = (t : ℤ)} = 0 := by
    have hinter : {x : ℕ → ℤ | ∀ t : ℕ, x t = (t : ℤ)} =
        ⋂ m : ℕ, {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = (k.val : ℤ)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h m k ↦ h k.val, fun h t ↦ h t (Fin.last t)⟩
    have hmeas (m : ℕ) : MeasurableSet {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = (k.val : ℤ)} := by
      have : {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = (k.val : ℤ)} =
          ⋂ k : Fin (m + 1), {x : ℕ → ℤ | x k.val = (k.val : ℤ)} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have hanti : Antitone fun m : ℕ ↦ {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = (k.val : ℤ)} := by
      intro a b hab x hx k
      exact hx ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.add_le_add_right hab 1)⟩
    have hval (m : ℕ) :
        rwLaw p hp1.le {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = (k.val : ℤ)} =
          ENNReal.ofReal ((p : ℝ) ^ m) := by
      rw [rwLaw_prefix_singleton]
      simp only [Fin.val_zero, Nat.cast_zero, Measure.dirac_apply_of_mem (mem_singleton (0 : ℤ)),
        one_mul, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        rwStepPMF_apply_add_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow p.coe_nonneg m, ENNReal.ofReal_coe_nnreal]
    have htend :
        Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ m)) Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one p.coe_nonneg hp1)
    have htend_meas :=
      tendsto_measure_iInter_atTop (fun m ↦ (hmeas m).nullMeasurableSet) hanti
        ⟨0, measure_ne_top (rwLaw p hp1.le) _⟩
    simp only [Function.comp_def, hval] at htend_meas
    rw [hinter]
    exact tendsto_nhds_unique htend_meas htend
  have hnot_all : ∀ᵐ x ∂(rwLaw p hp1.le), ¬ ∀ t : ℕ, x t = (t : ℤ) := by
    rw [ae_iff]
    simpa [not_not] using hall_inc
  filter_upwards [rwLaw_ae_valid_steps p hp1.le, hnot_all] with x ⟨hx0, hstep⟩ hnot_all
  constructor
  · intro hdur
    have hex_neq : ∃ t : ℕ, x t ≠ (t : ℤ) := by
      by_contra hall
      push Not at hall
      exact hnot_all hall
    obtain ⟨t₀, ht₀⟩ := hex_neq
    have hprefix_eq (m : ℕ) (hm : IsUptrend (fun t ↦ x t) 0 m) : x m = (m : ℤ) := by
      induction m with
      | zero => simpa using hx0
      | succ k ih =>
        have hk := ih (isUptrend_mono (Nat.le_succ k) hm)
        have hstep_k := hm (Fin.last k)
        simp only [zero_add, Fin.val_last] at hstep_k
        rcases hstep k with hplus | hminus <;> omega
    have hbdd : BddAbove {m : ℕ | IsUptrend (fun t ↦ x t) 0 m} :=
      ⟨t₀, fun m hm ↦ not_lt.mp fun hlt ↦
        ht₀ (hprefix_eq t₀ (isUptrend_mono (Nat.le_of_lt hlt) hm))⟩
    rw [uptrendDuration_eq_iff_of_bddAbove hbdd n] at hdur
    rcases hdur with ⟨hup, hstop⟩
    refine ⟨fun k ↦ hprefix_eq k.val (isUptrend_mono (Nat.le_of_lt_succ k.isLt) hup), ?_⟩
    have hn_eq : x n = (n : ℤ) := hprefix_eq n hup
    simp only [zero_add] at hstop
    rcases hstep n with hplus | hminus <;> omega
  · rintro ⟨hk, hlast⟩
    refine uptrendDuration_eq_of_isUptrend_of_not ?_ ?_
    · intro k
      have h1 := hk k.castSucc
      have h2 := hk k.succ
      simp only [zero_add, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      omega
    · intro hsucc
      have h1 := hsucc (Fin.last n)
      have hn := hk (Fin.last n)
      simp only [zero_add, Fin.val_last] at h1 hn
      omega

private lemma rwLaw_downtrendDuration_ae_iff {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    {x : ℕ → ℤ | downtrendDuration (fun t ↦ x t) 0 = n} =ᵐ[rwLaw p hp1]
      {x : ℕ → ℤ | (∀ k : Fin (n + 1), x k.val = -(k.val : ℤ)) ∧ x (n + 1) = -(n : ℤ) + 1} := by
  have hall_dec : rwLaw p hp1 {x : ℕ → ℤ | ∀ t : ℕ, x t = -(t : ℤ)} = 0 := by
    have hinter : {x : ℕ → ℤ | ∀ t : ℕ, x t = -(t : ℤ)} =
        ⋂ m : ℕ, {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = -(k.val : ℤ)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h m k ↦ h k.val, fun h t ↦ h t (Fin.last t)⟩
    have hmeas (m : ℕ) : MeasurableSet {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = -(k.val : ℤ)} := by
      have : {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = -(k.val : ℤ)} =
          ⋂ k : Fin (m + 1), {x : ℕ → ℤ | x k.val = -(k.val : ℤ)} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have hanti : Antitone fun m : ℕ ↦ {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = -(k.val : ℤ)} := by
      intro a b hab x hx k
      exact hx ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.add_le_add_right hab 1)⟩
    have hval (m : ℕ) :
        rwLaw p hp1 {x : ℕ → ℤ | ∀ k : Fin (m + 1), x k.val = -(k.val : ℤ)} =
          ENNReal.ofReal ((1 - (p : ℝ)) ^ m) := by
      rw [rwLaw_prefix_singleton]
      have hterm (i : Fin m) :
          rwStepPMF p hp1 (-(i.castSucc.val : ℤ)) (-(i.succ.val : ℤ)) =
            ((1 - p : ℝ≥0) : ℝ≥0∞) := by
        have hsub : (-(i.succ.val : ℤ)) = -(i.castSucc.val : ℤ) - 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          omega
        rw [hsub, rwStepPMF_apply_sub_one]
      simp only [Fin.val_zero, Nat.cast_zero, neg_zero, Measure.dirac_apply_of_mem
        (mem_singleton (0 : ℤ)), one_mul, hterm, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hq_eq : ((1 - p : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
        rw [ENNReal.coe_sub, ENNReal.coe_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 p.coe_nonneg]
      rw [hq_eq, ← ENNReal.ofReal_pow (sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp1)) m]
    have hq_nonneg : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    have hq_lt_one : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
    have htend :
        Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - (p : ℝ)) ^ m)) Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one)
    have htend_meas :=
      tendsto_measure_iInter_atTop (fun m ↦ (hmeas m).nullMeasurableSet) hanti
        ⟨0, measure_ne_top (rwLaw p hp1) _⟩
    simp only [Function.comp_def, hval] at htend_meas
    rw [hinter]
    exact tendsto_nhds_unique htend_meas htend
  have hnot_all : ∀ᵐ x ∂(rwLaw p hp1), ¬ ∀ t : ℕ, x t = -(t : ℤ) := by
    rw [ae_iff]
    simpa [not_not] using hall_dec
  filter_upwards [rwLaw_ae_valid_steps p hp1, hnot_all] with x ⟨hx0, hstep⟩ hnot_all
  constructor
  · intro hdur
    have hex_neq : ∃ t : ℕ, x t ≠ -(t : ℤ) := by
      by_contra hall
      push Not at hall
      exact hnot_all hall
    obtain ⟨t₀, ht₀⟩ := hex_neq
    have hprefix_eq (m : ℕ) (hm : IsDowntrend (fun t ↦ x t) 0 m) : x m = -(m : ℤ) := by
      induction m with
      | zero => simpa using hx0
      | succ k ih =>
        have hk := ih (isDowntrend_mono (Nat.le_succ k) hm)
        have hstep_k := hm (Fin.last k)
        simp only [zero_add, Fin.val_last] at hstep_k
        rcases hstep k with hplus | hminus <;> omega
    have hbdd : BddAbove {m : ℕ | IsDowntrend (fun t ↦ x t) 0 m} :=
      ⟨t₀, fun m hm ↦ not_lt.mp fun hlt ↦
        ht₀ (hprefix_eq t₀ (isDowntrend_mono (Nat.le_of_lt hlt) hm))⟩
    rw [downtrendDuration_eq_iff_of_bddAbove hbdd n] at hdur
    rcases hdur with ⟨hdown, hstop⟩
    refine ⟨fun k ↦ hprefix_eq k.val (isDowntrend_mono (Nat.le_of_lt_succ k.isLt) hdown), ?_⟩
    have hn_eq : x n = -(n : ℤ) := hprefix_eq n hdown
    simp only [zero_add] at hstop
    rcases hstep n with hplus | hminus <;> omega
  · rintro ⟨hk, hlast⟩
    refine downtrendDuration_eq_of_isDowntrend_of_not ?_ ?_
    · intro k
      have h1 := hk k.castSucc
      have h2 := hk k.succ
      simp only [zero_add, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      omega
    · intro hsucc
      have h1 := hsucc (Fin.last n)
      have hn := hk (Fin.last n)
      simp only [zero_add, Fin.val_last] at h1 hn
      omega

/-- Geometric uptrend duration distribution $P_{\uparrow}(n) = p^n(1 - p)$ for the nearest-neighbor
biased random walk started at $0$ with $p < 1$ (Eq. (16)). -/
theorem uptrendDist_rwLaw_singleton (p : ℝ≥0) (hp1 : p < 1) (n : ℕ) :
    (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) {n} =
      ENNReal.ofReal ((p : ℝ) ^ n * (1 - (p : ℝ))) := by
  rw [uptrendDist_def,
    Measure.map_apply (measurable_uptrendDuration (fun t ↦ measurable_pi_apply t) 0)
      (measurableSet_singleton n)]
  change rwLaw p hp1.le {x : ℕ → ℤ | uptrendDuration (fun t ↦ x t) 0 = n} = _
  rw [measure_congr (rwLaw_uptrendDuration_ae_iff hp1 n), rwLaw_uptrend_cylinder]

/-- Geometric downtrend duration distribution $P_{\downarrow}(n) = (1 - p)^n p$ for the
nearest-neighbor biased random walk started at $0$ with $0 < p \le 1$ (Eq. (17)). -/
theorem downtrendDist_rwLaw_singleton (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1)) {n} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) := by
  rw [downtrendDist_def,
    Measure.map_apply (measurable_downtrendDuration (fun t ↦ measurable_pi_apply t) 0)
      (measurableSet_singleton n)]
  change rwLaw p hp1 {x : ℕ → ℤ | downtrendDuration (fun t ↦ x t) 0 = n} = _
  rw [measure_congr (rwLaw_downtrendDuration_ae_iff hp0 hp1 n), rwLaw_downtrend_cylinder]

/-- The uptrend duration distribution $P_{\uparrow}$ of the nearest-neighbor biased random walk
is a probability measure on $\mathbb{N}$ whenever $p < 1$. -/
theorem isProbabilityMeasure_uptrendDist_rwLaw (p : ℝ≥0) (hp1 : p < 1) :
    IsProbabilityMeasure (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) := by
  refine ⟨?_⟩
  have huniv :
      (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) univ =
        ∑' n : ℕ, (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) {n} := by
    simpa using (lintegral_countable'
      (μ := uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) (fun _ : ℕ ↦ (1 : ℝ≥0∞)))
  rw [huniv]
  simp only [uptrendDist_rwLaw_singleton p hp1]
  have hq_ne : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (NNReal.coe_ne_one.mpr hp1.ne).symm
  have hsum : HasSum (fun n : ℕ ↦ (p : ℝ) ^ n * (1 - (p : ℝ))) 1 := by
    have hgeom := (hasSum_geometric_of_lt_one p.coe_nonneg hp1).mul_right (1 - (p : ℝ))
    simpa [inv_mul_cancel₀ hq_ne] using hgeom
  have hnonneg : ∀ n : ℕ, 0 ≤ (p : ℝ) ^ n * (1 - (p : ℝ)) :=
    fun n ↦ mul_nonneg (pow_nonneg p.coe_nonneg n) (sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp1.le))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- The downtrend duration distribution $P_{\downarrow}$ of the nearest-neighbor biased random walk
is a probability measure on $\mathbb{N}$ whenever $0 < p \le 1$. -/
theorem isProbabilityMeasure_downtrendDist_rwLaw (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1)) := by
  refine ⟨?_⟩
  have huniv :
      (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1)) univ =
        ∑' n : ℕ, (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1)) {n} := by
    simpa using (lintegral_countable'
      (μ := downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1)) (fun _ : ℕ ↦ (1 : ℝ≥0∞)))
  rw [huniv]
  simp only [downtrendDist_rwLaw_singleton p hp0 hp1]
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  have hp_ne : (p : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hp0.ne'
  have hsum : HasSum (fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ)) 1 := by
    have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_right (p : ℝ)
    have h1q : 1 - (1 - (p : ℝ)) = (p : ℝ) := sub_sub_cancel 1 (p : ℝ)
    simpa [h1q, inv_mul_cancel₀ hp_ne] using hgeom
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (pow_nonneg hq0 n) p.coe_nonneg)
    hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

end GeometricTrendLaws

section Proposition2_1

/-- **Proposition 2.1** (Eqs. (13) and (20)): for the nearest-neighbor
biased random walk on $\mathbb{Z}$ with right-step probability $p \in (0, 1)$, the trend
irreversibility index $I_{\mathrm{T}} = D_{\mathrm{KL}}(P_{\uparrow} \parallel P_{\downarrow})$
equals $e_{\mathrm{p}}(p) / (1 - p)$. -/
theorem prop_DKL_up_down (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1) :
    trendIrreversibilityIndexReal
        (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le))
        (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) =
      rwEntropyProductionRate (p : ℝ) / (1 - (p : ℝ)) := by
  let P_up : Measure ℕ := uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)
  let P_down : Measure ℕ := downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)
  have hprob_up : IsProbabilityMeasure P_up := isProbabilityMeasure_uptrendDist_rwLaw p hp1
  have hprob_down : IsProbabilityMeasure P_down :=
    isProbabilityMeasure_downtrendDist_rwLaw p hp0 hp1.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := hp0
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hup_real (n : ℕ) : P_up.real {n} = (p : ℝ) ^ n * (1 - (p : ℝ)) := by
    simp only [P_up, Measure.real, uptrendDist_rwLaw_singleton p hp1 n]
    exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.coe_nonneg n) hq_pos.le)
  have hdown_real (n : ℕ) : P_down.real {n} = (1 - (p : ℝ)) ^ n * (p : ℝ) := by
    simp only [P_down, Measure.real, downtrendDist_rwLaw_singleton p hp0 hp1.le n]
    exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq_pos.le n) hp_pos.le)
  have hdown_ne_zero (n : ℕ) : P_down {n} ≠ 0 := by
    rw [show P_down {n} = ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) from
      downtrendDist_rwLaw_singleton p hp0 hp1.le n]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hq_pos n) hp_pos))
  have hac : P_up ≪ P_down := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    have hemp : s = ∅ := by
      ext n
      simp only [mem_empty_iff_false, iff_false]
      intro hns
      exact hdown_ne_zero n (measure_mono_null (singleton_subset_iff.mpr hns) hs0)
    simp [hemp]
  have hllr (n : ℕ) :
      llr P_up P_down n = ((n : ℝ) - 1) * Real.log ((p : ℝ) / (1 - (p : ℝ))) := by
    rw [Measure.llr_eq_log_real_div_real_singleton P_up P_down n (hdown_ne_zero n)
      (measure_ne_top P_down {n}), hup_real n, hdown_real n]
    have hratio :
        ((p : ℝ) ^ n * (1 - (p : ℝ))) / ((1 - (p : ℝ)) ^ n * (p : ℝ)) =
          ((p : ℝ) / (1 - (p : ℝ))) ^ n * ((1 - (p : ℝ)) / (p : ℝ)) := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hq_ne : 1 - (p : ℝ) ≠ 0 := hq_pos.ne'
      rw [div_pow]
      field_simp
    rw [hratio, Real.log_mul (pow_ne_zero n (div_ne_zero hp_pos.ne' hq_pos.ne'))
      (div_ne_zero hq_pos.ne' hp_pos.ne'), Real.log_pow, ← inv_div, Real.log_inv]
    ring
  let L : ℝ := Real.log ((p : ℝ) / (1 - (p : ℝ)))
  have hsum_geom : HasSum (fun n : ℕ ↦ (p : ℝ) ^ n * (1 - (p : ℝ))) 1 := by
    have h := (hasSum_geometric_of_lt_one p.coe_nonneg hp1).mul_right (1 - (p : ℝ))
    simpa [inv_mul_cancel₀ hq_pos.ne'] using h
  have hsum_n :
      HasSum (fun n : ℕ ↦ (n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ))) ((p : ℝ) / (1 - (p : ℝ))) := by
    have hnorm : ‖(p : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg p.coe_nonneg]
      exact hp1
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (1 - (p : ℝ))
    have hsimp :
        (fun n : ℕ ↦ ((n : ℝ) * (p : ℝ) ^ n) * (1 - (p : ℝ))) =
          fun n : ℕ ↦ (n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) := by
      ext n; ring
    have hval : ((p : ℝ) / (1 - (p : ℝ)) ^ 2) * (1 - (p : ℝ)) = (p : ℝ) / (1 - (p : ℝ)) := by
      have hq_ne : 1 - (p : ℝ) ≠ 0 := hq_pos.ne'
      field_simp
    rwa [hsimp, hval] at h
  have hterm_eq (n : ℕ) :
      P_up.real {n} • llr P_up P_down n =
        ((n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) - (p : ℝ) ^ n * (1 - (p : ℝ))) * L := by
    rw [smul_eq_mul, hup_real n, hllr n]
    dsimp [L]
    ring
  have hsum_total :
      HasSum (fun n : ℕ ↦ P_up.real {n} • llr P_up P_down n)
        (rwEntropyProductionRate (p : ℝ) / (1 - (p : ℝ))) := by
    have hdiff := (hsum_n.sub hsum_geom).mul_right L
    have hfn :
        (fun n : ℕ ↦ P_up.real {n} • llr P_up P_down n) =
          fun n : ℕ ↦ ((n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) - (p : ℝ) ^ n * (1 - (p : ℝ))) * L :=
      funext hterm_eq
    have hval :
        ((p : ℝ) / (1 - (p : ℝ)) - 1) * L = rwEntropyProductionRate (p : ℝ) / (1 - (p : ℝ)) := by
      rw [rwEntropyProductionRate_def]
      dsimp [L]
      have hq_ne : 1 - (p : ℝ) ≠ 0 := hq_pos.ne'
      field_simp
      ring
    rwa [← hfn, hval] at hdiff
  have hint : Integrable (llr P_up P_down) P_up := by
    have hsum_norm : Summable fun n : ℕ ↦ (P_up {n}).toReal * ‖llr P_up P_down n‖ := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (fun n ↦ ?_)
        ((hsum_n.summable.add hsum_geom.summable).mul_right |L|)
      change P_up.real {n} * ‖llr P_up P_down n‖ ≤ _
      rw [Real.norm_eq_abs, hllr n, abs_mul, hup_real n]
      have hn1 : |((n : ℝ) - 1)| ≤ (n : ℝ) + 1 := by
        calc |((n : ℝ) - 1)| ≤ |(n : ℝ)| + |1| := abs_sub _ _
          _ = (n : ℝ) + 1 := by simp
      have hnonneg : 0 ≤ (p : ℝ) ^ n * (1 - (p : ℝ)) :=
        mul_nonneg (pow_nonneg p.coe_nonneg n) hq_pos.le
      calc ((p : ℝ) ^ n * (1 - (p : ℝ))) * (|((n : ℝ) - 1)| * |L|)
          ≤ ((p : ℝ) ^ n * (1 - (p : ℝ))) * (((n : ℝ) + 1) * |L|) := by
            gcongr
        _ = ((n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) + (p : ℝ) ^ n * (1 - (p : ℝ))) * |L| := by
            ring
    have hint_sum := integrable_sum_dirac (fun n ↦ measure_ne_top P_up {n}) hsum_norm
    rwa [Measure.sum_smul_dirac P_up] at hint_sum
  rw [trendIrreversibilityIndexReal_def, trendIrreversibilityIndex_def,
    InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    MeasureTheory.integral_countable hint, hsum_total.tsum_eq]

/-- **Proposition 2.1** for an arbitrary stochastic process $\{X_t : t \in \mathbb{N}_0\}$
whose path distribution on $\mathbb{N} \to \mathbb{Z}$ equals the nearest-neighbor biased random
walk law `rwLaw p hp1.le`. -/
theorem prop_DKL_up_down_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    (hX : HasLaw (fun ω t ↦ X t ω) (rwLaw p hp1.le) P) :
    trendIrreversibilityIndexReal (uptrendDist X P) (downtrendDist X P) =
      rwEntropyProductionRate (p : ℝ) / (1 - (p : ℝ)) := by
  have hup : uptrendDist X P = uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le) := by
    rw [uptrendDist_def, uptrendDist_def, ← hX.map_eq,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_uptrendDuration (fun t ↦ measurable_pi_apply t) 0).aemeasurable
        hX.aemeasurable]
    rfl
  have hdown : downtrendDist X P = downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le) := by
    rw [downtrendDist_def, downtrendDist_def, ← hX.map_eq,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_downtrendDuration (fun t ↦ measurable_pi_apply t) 0).aemeasurable
        hX.aemeasurable]
    rfl
  rw [hup, hdown, prop_DKL_up_down p hp0 hp1]

/-- **Dual KL Divergence Identity** (Eq. (21)): swapping $P_{\uparrow}$
and $P_{\downarrow}$ for the nearest-neighbor biased random walk on $\mathbb{Z}$ with
$p \in (0, 1)$ gives
$D_{\mathrm{KL}}(P_{\downarrow} \parallel P_{\uparrow}) = e_{\mathrm{p}}(p) / p$. -/
theorem eq_DKL_down_up (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1) :
    trendIrreversibilityIndexReal
        (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le))
        (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)) =
      rwEntropyProductionRate (p : ℝ) / (p : ℝ) := by
  let P_up : Measure ℕ := uptrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)
  let P_down : Measure ℕ := downtrendDist (fun t (x : ℕ → ℤ) ↦ x t) (rwLaw p hp1.le)
  have hprob_up : IsProbabilityMeasure P_up := isProbabilityMeasure_uptrendDist_rwLaw p hp1
  have hprob_down : IsProbabilityMeasure P_down :=
    isProbabilityMeasure_downtrendDist_rwLaw p hp0 hp1.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := hp0
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hup_real (n : ℕ) : P_up.real {n} = (p : ℝ) ^ n * (1 - (p : ℝ)) := by
    simp only [P_up, Measure.real, uptrendDist_rwLaw_singleton p hp1 n]
    exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.coe_nonneg n) hq_pos.le)
  have hdown_real (n : ℕ) : P_down.real {n} = (1 - (p : ℝ)) ^ n * (p : ℝ) := by
    simp only [P_down, Measure.real, downtrendDist_rwLaw_singleton p hp0 hp1.le n]
    exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq_pos.le n) hp_pos.le)
  have hup_ne_zero (n : ℕ) : P_up {n} ≠ 0 := by
    rw [show P_up {n} = ENNReal.ofReal ((p : ℝ) ^ n * (1 - (p : ℝ))) from
      uptrendDist_rwLaw_singleton p hp1 n]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hp_pos n) hq_pos))
  have hac : P_down ≪ P_up := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    have hemp : s = ∅ := by
      ext n
      simp only [mem_empty_iff_false, iff_false]
      intro hns
      exact hup_ne_zero n (measure_mono_null (singleton_subset_iff.mpr hns) hs0)
    simp [hemp]
  have hllr (n : ℕ) :
      llr P_down P_up n = ((n : ℝ) - 1) * Real.log ((1 - (p : ℝ)) / (p : ℝ)) := by
    rw [Measure.llr_eq_log_real_div_real_singleton P_down P_up n (hup_ne_zero n)
      (measure_ne_top P_up {n}), hdown_real n, hup_real n]
    have hratio :
        ((1 - (p : ℝ)) ^ n * (p : ℝ)) / ((p : ℝ) ^ n * (1 - (p : ℝ))) =
          ((1 - (p : ℝ)) / (p : ℝ)) ^ n * ((p : ℝ) / (1 - (p : ℝ))) := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hq_ne : 1 - (p : ℝ) ≠ 0 := hq_pos.ne'
      rw [div_pow]
      field_simp
    rw [hratio, Real.log_mul (pow_ne_zero n (div_ne_zero hq_pos.ne' hp_pos.ne'))
      (div_ne_zero hp_pos.ne' hq_pos.ne'), Real.log_pow, ← inv_div, Real.log_inv]
    ring
  let L : ℝ := Real.log ((1 - (p : ℝ)) / (p : ℝ))
  have hq_lt_one : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  have hsum_geom : HasSum (fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ)) 1 := by
    have h := (hasSum_geometric_of_lt_one hq_pos.le hq_lt_one).mul_right (p : ℝ)
    have h1q : 1 - (1 - (p : ℝ)) = (p : ℝ) := sub_sub_cancel 1 (p : ℝ)
    simpa [h1q, inv_mul_cancel₀ hp_pos.ne'] using h
  have hsum_n :
      HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - (p : ℝ)) ^ n * (p : ℝ)) ((1 - (p : ℝ)) / (p : ℝ)) := by
    have hnorm : ‖1 - (p : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg hq_pos.le]
      exact hq_lt_one
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (p : ℝ)
    have hsimp :
        (fun n : ℕ ↦ ((n : ℝ) * (1 - (p : ℝ)) ^ n) * (p : ℝ)) =
          fun n : ℕ ↦ (n : ℝ) * (1 - (p : ℝ)) ^ n * (p : ℝ) := by
      ext n; ring
    have hval : ((1 - (p : ℝ)) / (1 - (1 - (p : ℝ))) ^ 2) * (p : ℝ) = (1 - (p : ℝ)) / (p : ℝ) := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have h1q : 1 - (1 - (p : ℝ)) = (p : ℝ) := sub_sub_cancel 1 (p : ℝ)
      rw [h1q]
      field_simp
    rwa [hsimp, hval] at h
  have hterm_eq (n : ℕ) :
      P_down.real {n} • llr P_down P_up n =
        ((n : ℝ) * (1 - (p : ℝ)) ^ n * (p : ℝ) - (1 - (p : ℝ)) ^ n * (p : ℝ)) * L := by
    rw [smul_eq_mul, hdown_real n, hllr n]
    dsimp [L]
    ring
  have hsum_total :
      HasSum (fun n : ℕ ↦ P_down.real {n} • llr P_down P_up n)
        (rwEntropyProductionRate (p : ℝ) / (p : ℝ)) := by
    have hdiff := (hsum_n.sub hsum_geom).mul_right L
    have hfn :
        (fun n : ℕ ↦ P_down.real {n} • llr P_down P_up n) =
          fun n : ℕ ↦
            ((n : ℝ) * (1 - (p : ℝ)) ^ n * (p : ℝ) - (1 - (p : ℝ)) ^ n * (p : ℝ)) * L :=
      funext hterm_eq
    have hval :
        ((1 - (p : ℝ)) / (p : ℝ) - 1) * L = rwEntropyProductionRate (p : ℝ) / (p : ℝ) := by
      rw [← rwEntropyProductionRate_one_sub (p : ℝ), rwEntropyProductionRate_def]
      dsimp [L]
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have h1q : 1 - (1 - (p : ℝ)) = (p : ℝ) := sub_sub_cancel 1 (p : ℝ)
      rw [h1q]
      field_simp
      ring
    rwa [← hfn, hval] at hdiff
  have hint : Integrable (llr P_down P_up) P_down := by
    have hsum_norm : Summable fun n : ℕ ↦ (P_down {n}).toReal * ‖llr P_down P_up n‖ := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (fun n ↦ ?_)
        ((hsum_n.summable.add hsum_geom.summable).mul_right |L|)
      change P_down.real {n} * ‖llr P_down P_up n‖ ≤ _
      rw [Real.norm_eq_abs, hllr n, abs_mul, hdown_real n]
      have hn1 : |((n : ℝ) - 1)| ≤ (n : ℝ) + 1 := by
        calc |((n : ℝ) - 1)| ≤ |(n : ℝ)| + |1| := abs_sub _ _
          _ = (n : ℝ) + 1 := by simp
      have hnonneg : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
        mul_nonneg (pow_nonneg hq_pos.le n) hp_pos.le
      calc ((1 - (p : ℝ)) ^ n * (p : ℝ)) * (|((n : ℝ) - 1)| * |L|)
          ≤ ((1 - (p : ℝ)) ^ n * (p : ℝ)) * (((n : ℝ) + 1) * |L|) := by
            gcongr
        _ = ((n : ℝ) * (1 - (p : ℝ)) ^ n * (p : ℝ) + (1 - (p : ℝ)) ^ n * (p : ℝ)) * |L| := by
            ring
    have hint_sum := integrable_sum_dirac (fun n ↦ measure_ne_top P_down {n}) hsum_norm
    rwa [Measure.sum_smul_dirac P_down] at hint_sum
  rw [trendIrreversibilityIndexReal_def, trendIrreversibilityIndex_def,
    InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    MeasureTheory.integral_countable hint, hsum_total.tsum_eq]

end Proposition2_1

section ErrataCounterexamples

/-- Counterexample witnessing that swapping the strict inequalities between $T_{\uparrow}(t)$ and
$T_{\downarrow}(t)$ (as in Eqs. (8)–(9) of `CryptoIrreversibility.tex`) exchanges $P_{\uparrow}$
and $P_{\downarrow}$ and yields $e_{\mathrm{p}}(p) / p \ne e_{\mathrm{p}}(p) / (1 - p)$ at
$p = 3/4$. -/
theorem errata_swapped_trend_inequalities_counterexample :
    trendIrreversibilityIndexReal
        (downtrendDist (fun t (x : ℕ → ℤ) ↦ x t)
          (rwLaw (3 / 4 : ℝ≥0) (by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1))))
        (uptrendDist (fun t (x : ℕ → ℤ) ↦ x t)
          (rwLaw (3 / 4 : ℝ≥0) (by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1)))) ≠
      rwEntropyProductionRate ((3 / 4 : ℝ≥0) : ℝ) / (1 - ((3 / 4 : ℝ≥0) : ℝ)) := by
  have hp0 : (0 : ℝ≥0) < 3 / 4 := by exact_mod_cast (by norm_num : (0 : ℝ) < 3 / 4)
  have hp1 : (3 / 4 : ℝ≥0) < 1 := by exact_mod_cast (by norm_num : (3 / 4 : ℝ) < 1)
  rw [eq_DKL_down_up (3 / 4 : ℝ≥0) hp0 hp1]
  intro heq
  have hlog : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hep : rwEntropyProductionRate ((3 / 4 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) * Real.log 3 := by
    rw [rwEntropyProductionRate_def]
    norm_num
  rw [hep] at heq
  norm_num at heq
  exact hlog (by linarith)

/-- Counterexample witnessing that for the unbiased random walk ($p = 1/2$) started at $0$, the
length-$2$ path $\mathbf{a} = (0, 1)$ has probability $1/2$ whereas its time-reversal
$\overline{\mathbf{a}} = (1, 0)$ has probability $0$, causing a division by zero in the unnormalized
path-ratio formula of Eq. (5) of `CryptoIrreversibility.tex`. -/
theorem errata_unnormalized_ep_singularity_counterexample :
    rwLaw (1 / 2 : ℝ≥0) (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1))
        {x : ℕ → ℤ | traj (fun t y ↦ y t) 0 1 x = ![0, 1]} = ENNReal.ofReal (1 / 2) ∧
      rwLaw (1 / 2 : ℝ≥0) (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1))
        {x : ℕ → ℤ | traj (fun t y ↦ y t) 0 1 x = revTraj ![0, 1]} = 0 := by
  constructor
  · have hset : {x : ℕ → ℤ | traj (fun t y ↦ y t) 0 1 x = ![0, 1]} =
        {x : ℕ → ℤ | ∀ i : Fin 2, x i.val = (![0, 1] : Fin 2 → ℤ) i} := by
      ext x
      simp [traj_apply, funext_iff]
    rw [hset, rwLaw_prefix_singleton, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    have h0 : (![0, 1] : Fin 2 → ℤ) 0 = 0 := rfl
    have h1 : (![0, 1] : Fin 2 → ℤ) (0 : Fin 1).succ = 0 + 1 := rfl
    change (Measure.dirac (0 : ℤ)) {(![0, 1] : Fin 2 → ℤ) 0} *
        rwStepPMF (1 / 2 : ℝ≥0) _ ((![0, 1] : Fin 2 → ℤ) 0)
          ((![0, 1] : Fin 2 → ℤ) (0 : Fin 1).succ) = _
    rw [h0, h1, Measure.dirac_apply_of_mem (mem_singleton (0 : ℤ)), one_mul,
      rwStepPMF_apply_add_one, show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num,
      ENNReal.ofReal_coe_nnreal]
  · have hset : {x : ℕ → ℤ | traj (fun t y ↦ y t) 0 1 x = revTraj ![0, 1]} =
        {x : ℕ → ℤ | ∀ i : Fin 2, x i.val = (revTraj (![0, 1] : Fin 2 → ℤ)) i} := by
      ext x
      simp [traj_apply, funext_iff]
    rw [hset, rwLaw_prefix_singleton]
    have h0 : (revTraj (![0, 1] : Fin 2 → ℤ)) 0 = 1 := rfl
    rw [h0, Measure.dirac_apply' (0 : ℤ) (measurableSet_singleton 1)]
    simp

end ErrataCounterexamples

end Papers.arxiv_2307_08612

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PoissonBinomial
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.Sampling
public import Papers.arxiv_2311_10924.SinglePassLemmas
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.MultiPass
import Papers.arxiv_2311_10924.Probability
import Papers.arxiv_2311_10924.SetSample
import Papers.arxiv_2311_10924.SinglePassCore
import Papers.arxiv_2311_10924.SinglePassStream

/-!
# MPC Supermartingale Helpers, `n_cap`-Batch Concentration, and Stream Coupling

Core analytical primitives supporting the unified MPC phase machine (`MPCPhase.lean`) and Theorems
5.1–5.2 (`MPC.lean`) of `arXiv:2311.10924`:
* `pmf_bind_potential_le`, `pmf_toOuterMeasure_le_of_potential`, `pmf_potential_step_le`: reusable
  `ℝ≥0∞` supermartingale lemmas bounding total failure probability over variable-length random
  phases and peeling steps without `R · K` union-bound blowup.
* `mpcBatchSize`, `mpcTailThresh`: `n_cap`-parameterized sample batch and tail-absorption sizes.
* `bernoulliSubsetPMF_univ_map_card`, `poissonBinomial_replicate_upper_fail_le`: polynomial upper
  tail for `Bin(n_est, p)`.
* `mpc_setSample_step_fail_le`, `mpc_progress_step_fail_le`: `n_cap`-parameterized one-step
  `Set-Sample` degree/cardinality concentration and edge-progress concentration bounds.
* `splitAfterCount_take_of_le`, `splitAfterCount_of_lt`, `uniformStreamPMF_take_drop_coupling`:
  prefix-stopping and stream-to-batch coupling identities.

## Main definitions

* `Papers.arxiv_2311_10924.mpcBatchSize`, `mpcTailThresh`: `n_cap`-parameterized batch and tail
  thresholds.

## Main results

* `Papers.arxiv_2311_10924.pmf_bind_potential_le`, `pmf_potential_step_le`: `ℝ≥0∞`
  supermartingale bounds over `PMF.bind`.
* `Papers.arxiv_2311_10924.mpc_setSample_step_fail_le`, `mpc_progress_step_fail_le`: one-step
  concentration and edge-progress bounds for `n_cap`-sized batches.
* `Papers.arxiv_2311_10924.uniformStreamPMF_take_drop_coupling`: exact coupling between
  `uniformSubsetPMF` + local shuffle and `uniformStreamPMF` split at `k`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section Supermartingale

/-- One-step `ℝ≥0∞` supermartingale inequality for `PMF.bind`: if `Φ : α → ℝ≥0∞` satisfies
`∑' y, f x y * Φ₂ y ≤ Φ₁ x` for every `x` in the support of `μ`, then the expectation of `Φ₂`
under `μ.bind f` is at most the expectation of `Φ₁` under `μ`. -/
theorem pmf_bind_potential_le {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (Φ₁ : α → ℝ≥0∞) (Φ₂ : β → ℝ≥0∞)
    (hstep : ∀ x ∈ μ.support, ∑' y : β, f x y * Φ₂ y ≤ Φ₁ x) :
    ∑' y : β, (μ.bind f) y * Φ₂ y ≤ ∑' x : α, μ x * Φ₁ x := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ μ.support
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hstep x hx) (μ x)
  · rw [(PMF.apply_eq_zero_iff _ _).2 hx]
    simp

/-- Bounding an event's probability by the `ℝ≥0∞` expectation of any potential `Φ` dominating
`Set.indicator E 1`. -/
theorem pmf_toOuterMeasure_le_of_potential {α : Type*} (μ : PMF α) (E : Set α)
    (Φ : α → ℝ≥0∞) (hdom : ∀ x ∈ μ.support, x ∈ E → 1 ≤ Φ x) :
    μ.toOuterMeasure E ≤ ∑' x : α, μ x * Φ x := by
  classical
  rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ μ.support
  · by_cases hE : x ∈ E
    · rw [Set.indicator_of_mem hE]
      calc μ x = μ x * 1 := (mul_one _).symm
        _ ≤ μ x * Φ x := mul_le_mul_right (hdom x hx hE) (μ x)
    · rw [Set.indicator_of_notMem hE]; exact zero_le
  · have h0 : μ x = 0 := (PMF.apply_eq_zero_iff _ _).2 hx
    rw [Set.indicator_apply, h0, ite_self, zero_mul]

/-- Potential drop inequality for a step with failure probability `≤ δ` that advances a step
counter `c` by at least `1` whenever `Good` holds: the potential
`Φ x = if Good x then ((M - c x : ℕ) : ℝ≥0∞) * δ else 1` is a supermartingale. -/
theorem pmf_potential_step_le {α : Type*} {μ : PMF α} {Good : α → Prop} [DecidablePred Good]
    {c : α → ℕ} {M m : ℕ} {δ : ℝ≥0∞}
    (hm : m < M) (hfail : μ.toOuterMeasure {x | ¬ Good x} ≤ δ)
    (hinc : ∀ x ∈ μ.support, Good x → m + 1 ≤ c x) :
    ∑' x : α, μ x * (if Good x then ((M - c x : ℕ) : ℝ≥0∞) * δ else 1) ≤
      ((M - m : ℕ) : ℝ≥0∞) * δ := by
  have hpoint : ∀ x : α,
      μ x * (if Good x then ((M - c x : ℕ) : ℝ≥0∞) * δ else 1) ≤
        μ x * (((M - (m + 1) : ℕ) : ℝ≥0∞) * δ) +
          ({x | ¬ Good x}).indicator (fun y ↦ μ y) x := by
    intro x
    by_cases hx : x ∈ μ.support
    · by_cases hg : Good x
      · rw [ite_eq_left hg, Set.indicator_of_notMem (by simp [hg]), add_zero]
        have hsub : M - c x ≤ M - (m + 1) := Nat.sub_le_sub_left (hinc x hx hg) M
        exact mul_le_mul_right (mul_le_mul_left (Nat.cast_le.2 hsub) δ) (μ x)
      · rw [ite_eq_right hg, mul_one, Set.indicator_of_mem (show x ∈ {x | ¬ Good x} from hg)]
        exact le_add_self
    · rw [(PMF.apply_eq_zero_iff _ _).2 hx, zero_mul, zero_mul, zero_add]
      exact zero_le
  have hsum := tsum_le_tsum hpoint
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ← PMF.toOuterMeasure_apply] at hsum
  have hsub_eq : M - m = M - (m + 1) + 1 := by omega
  calc ∑' x : α, μ x * (if Good x then ((M - c x : ℕ) : ℝ≥0∞) * δ else 1)
      ≤ ((M - (m + 1) : ℕ) : ℝ≥0∞) * δ + μ.toOuterMeasure {x | ¬ Good x} := hsum
    _ ≤ ((M - (m + 1) : ℕ) : ℝ≥0∞) * δ + δ := add_le_add_right hfail _
    _ = ((M - m : ℕ) : ℝ≥0∞) * δ := by rw [hsub_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end Supermartingale

section MPCStepHelpers

/-- `n_cap`-parameterized sample batch size `max 1 ⌈n_cap · ξ(n, ε)⌉`. -/
@[expose] noncomputable def mpcBatchSize (n_cap n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((n_cap : ℝ) * threshold n ε))

/-- `n_cap`-parameterized tail-absorption threshold. -/
@[expose] noncomputable def mpcTailThresh (n_cap n : ℕ) (ε : ℝ) : ℕ :=
  max (mpcBatchSize n_cap n ε)
    (Nat.ceil (2 * (mpcBatchSize n_cap n ε : ℝ) / (ε * (1 - ε))))

/-- `mpcBatchSize` is always positive. -/
theorem mpcBatchSize_pos (n_cap n : ℕ) (ε : ℝ) : 0 < mpcBatchSize n_cap n ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `mpcBatchSize` never exceeds `mpcTailThresh`. -/
theorem mpcBatchSize_le_mpcTailThresh (n_cap n : ℕ) (ε : ℝ) :
    mpcBatchSize n_cap n ε ≤ mpcTailThresh n_cap n ε :=
  le_max_left _ _

/-- For `n ≥ 2`, `1 ≤ n_cap`, and `ε ∈ (0, 1)`, `mpcBatchSize n_cap n ε = ⌈n_cap · ξ⌉`. -/
theorem mpcBatchSize_eq_ceil {n_cap n : ℕ} {ε : ℝ} (hcap : 1 ≤ n_cap) (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    mpcBatchSize n_cap n ε = Nat.ceil ((n_cap : ℝ) * threshold n ε) := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hxi : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  have hcap1 : (1 : ℝ) ≤ (n_cap : ℝ) := by exact_mod_cast hcap
  have h1 : (1 : ℝ) ≤ (n_cap : ℝ) * threshold n ε := by nlinarith
  exact max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne')

/-- For `n ≥ 2`, `1 ≤ n_cap`, and `ε ∈ (0, 1)`, `mpcBatchSize n_cap n ε ≤ 2 n_cap ξ`. -/
theorem mpcBatchSize_le_two_mul {n_cap n : ℕ} {ε : ℝ} (hcap : 1 ≤ n_cap) (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (mpcBatchSize n_cap n ε : ℝ) ≤ 2 * ((n_cap : ℝ) * threshold n ε) := by
  rw [mpcBatchSize_eq_ceil hcap hn hε0 hε1]
  have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hxi : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  have hcap1 : (1 : ℝ) ≤ (n_cap : ℝ) := by exact_mod_cast hcap
  have h1 : (1 : ℝ) ≤ (n_cap : ℝ) * threshold n ε := by nlinarith
  have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (n_cap : ℝ) * threshold n ε)
  linarith

/-- For `n ≥ 2`, `1 ≤ n_cap`, and `ε ∈ (0, 1)`, `mpcTailThresh n_cap n ε ≤ 5 n_cap ξ / (ε(1-ε))`. -/
theorem mpcTailThresh_le_five_mul {n_cap n : ℕ} {ε : ℝ} (hcap : 1 ≤ n_cap) (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (mpcTailThresh n_cap n ε : ℝ) ≤ 5 * ((n_cap : ℝ) * threshold n ε) / (ε * (1 - ε)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hden : 0 < ε * (1 - ε) := mul_pos hε0 h1ε
  have hden_le : ε * (1 - ε) ≤ 1 := by nlinarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hxi : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  have hcap1 : (1 : ℝ) ≤ (n_cap : ℝ) := by exact_mod_cast hcap
  have hnA_le := mpcBatchSize_le_two_mul hcap hn hε0 hε1
  have hnA_ge1 : (1 : ℝ) ≤ (mpcBatchSize n_cap n ε : ℝ) := by
    exact_mod_cast mpcBatchSize_pos n_cap n ε
  have h2ge : (mpcBatchSize n_cap n ε : ℝ) ≤
      2 * (mpcBatchSize n_cap n ε : ℝ) / (ε * (1 - ε)) := by
    rw [le_div_iff₀ hden]; nlinarith
  have hmax : mpcTailThresh n_cap n ε =
      Nat.ceil (2 * (mpcBatchSize n_cap n ε : ℝ) / (ε * (1 - ε))) := by
    unfold mpcTailThresh
    refine max_eq_right ?_
    have hcm := Nat.ceil_mono h2ge
    rwa [Nat.ceil_natCast] at hcm
  rw [hmax]
  have hlt := Nat.ceil_lt_add_one
    (show (0 : ℝ) ≤ 2 * (mpcBatchSize n_cap n ε : ℝ) / (ε * (1 - ε)) by positivity)
  have h1le : (1 : ℝ) ≤ (n_cap : ℝ) * threshold n ε / (ε * (1 - ε)) := by
    rw [one_le_div hden]; nlinarith
  have h2le : 2 * (mpcBatchSize n_cap n ε : ℝ) / (ε * (1 - ε)) ≤
      4 * ((n_cap : ℝ) * threshold n ε) / (ε * (1 - ε)) := by
    rw [div_le_div_iff_of_pos_right hden]; linarith
  have hadd : 4 * ((n_cap : ℝ) * threshold n ε) / (ε * (1 - ε)) +
      (n_cap : ℝ) * threshold n ε / (ε * (1 - ε)) =
      5 * ((n_cap : ℝ) * threshold n ε) / (ε * (1 - ε)) := by ring
  linarith

/-- Exact law identity: `poissonBinomial (List.replicate m p)` equals the cardinality distribution
of `bernoulliSubsetPMF (Finset.univ : Finset (Fin m)) p`. -/
theorem bernoulliSubsetPMF_univ_map_card (m : ℕ) (p : I) :
    (bernoulliSubsetPMF (Finset.univ : Finset (Fin m)) p).map Finset.card =
      poissonBinomial (List.replicate m p) := by
  have hle : m ≤ (Finset.univ : Finset (Fin m)).card := by simp
  have hts := setSampleStreamPMF_eq_twoStage (Finset.univ : Finset (Fin m)) hle p
  have huniv : uniformSubsetPMF (Finset.univ : Finset (Fin m)) m hle = PMF.pure Finset.univ := by
    ext U
    rw [uniformSubsetPMF_apply, PMF.pure_apply]
    by_cases hU : U = Finset.univ
    · subst hU
      have hmem : (Finset.univ : Finset (Fin m)) ∈
          (Finset.univ : Finset (Fin m)).powersetCard m := by
        simp [Finset.mem_powersetCard]
      rw [ite_eq_left hmem, ite_eq_left rfl, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Nat.choose_self, Nat.cast_one, inv_one]
    · have hnot : U ∉ (Finset.univ : Finset (Fin m)).powersetCard m := by
        intro hm
        rcases Finset.mem_powersetCard.1 hm with ⟨hsub, hcard⟩
        exact hU (Finset.eq_of_subset_of_card_le hsub (by simp [hcard]))
      rw [ite_eq_right hnot, ite_eq_right hU]
  rw [huniv, PMF.pure_bind] at hts
  rw [← hts, setSampleStreamPMF_eq_bind, PMF.map_bind]
  have hbind : (poissonBinomial (List.replicate m p)).bind (fun x ↦
      (uniformSubsetPMF (Finset.univ : Finset (Fin m)) (min x (Finset.univ : Finset (Fin m)).card)
        (min_le_right _ _)).map Finset.card) =
      (poissonBinomial (List.replicate m p)).bind PMF.pure := by
    ext y
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ (poissonBinomial (List.replicate m p)).support
    · have hxle : x ≤ m := by
        have hlen := mem_support_poissonBinomial_le hx
        simpa using hlen
      have hmin : min x (Finset.univ : Finset (Fin m)).card = x := by simp [hxle]
      congr 1
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl]
        refine (tsum_congr fun U ↦ ?_).trans
          (PMF.tsum_coe (uniformSubsetPMF Finset.univ
            (min y (Finset.univ : Finset (Fin m)).card) (min_le_right _ _)))
        by_cases hU : U ∈ (uniformSubsetPMF Finset.univ
            (min y (Finset.univ : Finset (Fin m)).card) (min_le_right _ _)).support
        · have hcard := ((mem_support_uniformSubsetPMF _).1 hU).2
          rw [hmin] at hcard; rw [ite_eq_left hcard.symm]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hU, ite_self]
      · rw [ite_eq_right hyx]
        refine tsum_eq_zero_iff.2 fun U ↦ ?_
        by_cases hU : U ∈ (uniformSubsetPMF Finset.univ
            (min x (Finset.univ : Finset (Fin m)).card) (min_le_right _ _)).support
        · have hcard := ((mem_support_uniformSubsetPMF _).1 hU).2
          rw [hmin] at hcard; rw [hcard, ite_eq_right hyx]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hU, ite_self]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hx, zero_mul, zero_mul]
  rw [hbind, PMF.bind_pure]

/-- Polynomial upper-tail bound for `Bin(n_est, p)`: whenever `ξ ≤ m` and `n_est · p ≤ m`,
`Pr[x ≥ (1 + ε) · m] ≤ 1 / n^20`. -/
theorem poissonBinomial_replicate_upper_fail_le {n n_est : ℕ} {ε m : ℝ} (hn : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (p : I) (hm_xi : threshold n ε ≤ m)
    (hmean : (n_est : ℝ) * (p : ℝ) ≤ m) :
    ((poissonBinomial (List.replicate n_est p)).toOuterMeasure
      {x : ℕ | (1 + ε) * m ≤ (x : ℝ)}).toReal ≤ 1 / (n : ℝ) ^ 20 := by
  let U : Finset (Fin n_est) := Finset.univ
  let μ := bernoulliSubsetPMF U p
  let X : U → Finset (Fin n_est) → Bool := fun e H ↦ decide (e.1 ∈ H)
  have hnc := bernoulliSubsetPMF_negativelyCorrelated U p
  have hbm : boolMean μ X = (n_est : ℝ) * (p : ℝ) := by
    rw [boolMean_eq_sum_prob]
    have hterm : ∀ e : U,
        (μ.toOuterMeasure {H | X e H = true}).toReal = (p : ℝ) := fun e ↦ by
      have heq : {H : Finset (Fin n_est) | X e H = true} = {H | e.1 ∈ H} := by
        ext H; simp [X]
      rw [heq]
      exact bernoulliSubsetPMF_prob_mem U p e.2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum_card : ∀ H : Finset (Fin n_est), boolSum X H = (H.card : ℝ) := fun H ↦ by
    rw [boolSum_eq_sum]
    simp only [X, decide_eq_true_eq, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun (e : U) _ ↦ e.1) ?_ ?_ ?_
    · intro e he; exact (Finset.mem_filter.1 he).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, Finset.mem_univ a⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have htail := negCorr_threshold_upper_large (μ := μ) (X := X) hnc.1 hn hε0 hε1 hm_xi
    (hbm ▸ hmean)
  rw [← bernoulliSubsetPMF_univ_map_card n_est p, PMF.toOuterMeasure_map_apply]
  have hpre : Finset.card ⁻¹' {x : ℕ | (1 + ε) * m ≤ (x : ℝ)} =
      {H : Finset (Fin n_est) | (1 + ε) * m ≤ boolSum X H} := by
    ext H; simp [hsum_card]
  rwa [hpre]

/-- Generalized `n_cap`-parameterized one-step `Set-Sample` concentration bound: given
`S.card ≤ n_cap`, `T.card ≤ n_cap`, `E'_1 ∪ A₁ = edgesBetween G S T`, and
`p = n_cap · ξ / ((1 - ε) s_est)`, `H ← setSamplePMF E'_1 A₁ n_est p` satisfies both the
`((1 + ε)⁴ / (1 - ε)²)` peeled-degree bounds and `|H| ≤ (1 + ε)² n_cap ξ / (1 - ε)²` except with
probability `≤ 2 / n^6 + 1 / n^7`. -/
theorem mpc_setSample_step_fail_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hSne : S.Nonempty) (hTne : T.Nonempty)
    {n_cap : ℕ} (hS_cap : S.card ≤ n_cap) (hT_cap : T.card ≤ n_cap)
    {E'_1 A₁ : Finset (V × V)} (hdisj : Disjoint E'_1 A₁)
    (hpart : E'_1 ∪ A₁ = edgesBetween G S T)
    {n_est : ℕ} (hn_pos : 0 < n_est) (hn_le : n_est ≤ A₁.card)
    {ε s_est : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hs_pos : 0 < s_est)
    (hs_lo : ((1 - ε) / (1 + ε)) * ((edgesBetween G S T).card : ℝ) ≤ s_est)
    (hs_hi : s_est ≤ ((edgesBetween G S T).card : ℝ))
    (hfrac : (1 - ε) ^ 2 / (1 + ε) * (A₁.card : ℝ) ≤ (n_est : ℝ))
    (p : I) (hp_eq : (p : ℝ) = (n_cap : ℝ) * threshold (Fintype.card V) ε /
      ((1 - ε) * s_est)) :
    let n := Fintype.card V
    let ξ := threshold n ε
    let E := edgesBetween G S T
    ((setSamplePMF E'_1 A₁ n_est p).toOuterMeasure
      {H | ¬ (
        (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
          (outDegIn G u T : ℝ) ≤
            ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ))) ∧
        (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
          (inDegIn G S v : ℝ) ≤
            ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ))) ∧
        (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2))}).toReal ≤
      2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
  intro n ξ E
  have hcap_pos : 0 < n_cap := hSne.card_pos.trans_le hS_cap
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hxi_pos : 0 < ξ := by
    dsimp only [ξ]; rw [threshold_eq]
    have hlog : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have hA1_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.2 (hn_pos.trans_le hn_le)
  set q : ℝ := ((n_est : ℝ) / (A₁.card : ℝ)) * (p : ℝ)
  have hq_pos : 0 < q := mul_pos (div_pos (Nat.cast_pos.2 hn_pos) hA1_pos) hp_pos
  have hqp : q ≤ (p : ℝ) := by
    have hle1 : (n_est : ℝ) / (A₁.card : ℝ) ≤ 1 := (div_le_one hA1_pos).2 (Nat.cast_le.2 hn_le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hp_pos.le
  have hq_ge : ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) ≤ q := by
    refine mul_le_mul_of_nonneg_right ?_ hp_pos.le
    rw [le_div_iff₀ hA1_pos]; exact hfrac
  have hsupp : ∀ H ∈ (setSamplePMF E'_1 A₁ n_est p).support, H ⊆ E'_1 ∪ A₁ :=
    fun _ hH ↦ subset_of_mem_support_setSamplePMF hH
  have hnc := setSamplePMF_negativelyCorrelated hdisj hn_le p
  have hprob : ∀ e ∈ E'_1 ∪ A₁,
      q ≤ ((setSamplePMF E'_1 A₁ n_est p).toOuterMeasure {H | e ∈ H}).toReal ∧
      ((setSamplePMF E'_1 A₁ n_est p).toOuterMeasure {H | e ∈ H}).toReal ≤ (p : ℝ) := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · rw [(setSamplePMF_prob_mem hdisj hn_le p).1 h1]; exact ⟨hqp, le_rfl⟩
    · rw [(setSamplePMF_prob_mem hdisj hn_le p).2 h2]; exact ⟨le_rfl, hqp⟩
  have hdeg_fail := negCorr_digraph_degree_bounds (E'_1 ∪ A₁) hsupp hnc hq_pos hqp hε0 hε1 hn2 hprob
  have hpE_ge : (n_cap : ℝ) * ξ / (1 - ε) ≤ (p : ℝ) * (E.card : ℝ) := by
    rw [hp_eq]
    calc (n_cap : ℝ) * ξ / (1 - ε)
        = (n_cap : ℝ) * ξ / ((1 - ε) * s_est) * s_est := by field_simp [h1ε.ne', hs_pos.ne']
      _ ≤ (n_cap : ℝ) * ξ / ((1 - ε) * s_est) * (E.card : ℝ) :=
          mul_le_mul_of_nonneg_left hs_hi (by positivity)
  have hpE_ge_xi : ξ ≤ (p : ℝ) * ((E'_1 ∪ A₁).card : ℝ) := by
    rw [hpart]
    have hcap1 : (1 : ℝ) ≤ (n_cap : ℝ) := by exact_mod_cast hcap_pos
    have h1 : ξ ≤ (n_cap : ℝ) * ξ / (1 - ε) := by rw [le_div_iff₀ h1ε]; nlinarith
    exact h1.trans hpE_ge
  have hpE_le : (p : ℝ) * (E.card : ℝ) ≤ (1 + ε) * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2) := by
    rw [hp_eq]
    have hE_le : (E.card : ℝ) ≤ ((1 + ε) / (1 - ε)) * s_est := by
      have h1 := mul_le_mul_of_nonneg_left hs_lo (show 0 ≤ (1 + ε) / (1 - ε) by positivity)
      have hc : (1 + ε) / (1 - ε) * (((1 - ε) / (1 + ε)) * (E.card : ℝ)) = (E.card : ℝ) := by
        field_simp [h1ε.ne', h1p.ne']
      linarith
    calc (n_cap : ℝ) * ξ / ((1 - ε) * s_est) * (E.card : ℝ)
        ≤ (n_cap : ℝ) * ξ / ((1 - ε) * s_est) * (((1 + ε) / (1 - ε)) * s_est) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (1 + ε) * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2) := by field_simp [h1ε.ne', hs_pos.ne']
  have hcard_fail := negCorr_card_upper_tail (E'_1 ∪ A₁) hsupp hnc.1 hε0 hε1 hn2
    (fun e he ↦ (hprob e he).2) hpE_ge_xi le_rfl
  have hcard_fail7 : ((setSamplePMF E'_1 A₁ n_est p).toOuterMeasure
      {H | (1 + ε) * ((p : ℝ) * ((E'_1 ∪ A₁).card : ℝ)) ≤ (H.card : ℝ)}).toReal ≤
      1 / (n : ℝ) ^ 7 := by
    refine hcard_fail.trans ?_
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact one_div_le_one_div_of_le (pow_pos (by linarith) 7) (pow_le_pow_right₀ hn_r (by omega))
  set B₁ : Set (Finset (V × V)) := {H | ¬ ∀ v : V,
    (ξ / q ≤ (inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) →
      q * (inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
    ((inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) < ξ / (p : ℝ) →
      (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
    (ξ / q ≤ (outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) →
      q * (outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) ≤
        (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
    ((outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) < ξ / (p : ℝ) →
      (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}
  set B₂ : Set (Finset (V × V)) :=
    {H | (1 + ε) * ((p : ℝ) * ((E'_1 ∪ A₁).card : ℝ)) ≤ (H.card : ℝ)}
  have hsub : ∀ H ∈ (setSamplePMF E'_1 A₁ n_est p).support,
      H ∈ {H | ¬ (
        (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
          (outDegIn G u T : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ))) ∧
        (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
          (inDegIn G S v : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ))) ∧
        (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2))} →
      H ∈ B₁ ∪ B₂ := by
    intro H hHsupp hbad
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hgood1, hgood2⟩
    have hdeg : ∀ v : V,
        (ξ / q ≤ (inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) →
          q * (inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) ≤
            (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) < ξ / (p : ℝ) →
          (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / q ≤ (outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) →
          q * (outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) ≤
            (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) < ξ / (p : ℝ) →
          (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) := by
      simpa [B₁] using hgood1
    have hH_lt_pE : (H.card : ℝ) < (1 + ε) * ((p : ℝ) * (E.card : ℝ)) := by
      change ¬ ((1 + ε) * ((p : ℝ) * ((E'_1 ∪ A₁).card : ℝ)) ≤ (H.card : ℝ)) at hgood2
      have h := lt_of_not_ge hgood2; rwa [hpart] at h
    have hH_sub_E : H ⊆ E := by dsimp only [E]; rw [← hpart]; exact hsupp H hHsupp
    have hH_edges : edgesBetween (digraphOfEdges H) S T = H := by
      ext ⟨u, v⟩
      rw [mem_edgesBetween, digraphOfEdges_adj]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(mem_edgesBetween.1 (hH_sub_E h)).1,
        (mem_edgesBetween.1 (hH_sub_E h)).2.1, h⟩⟩
    have hH_card_eq : ((edgesBetween (digraphOfEdges H) S T).card : ℝ) = (H.card : ℝ) := by
      rw [hH_edges]
    have hH_le_sq : (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2) := by
      calc (H.card : ℝ) ≤ (1 + ε) * ((p : ℝ) * (E.card : ℝ)) := hH_lt_pE.le
        _ ≤ (1 + ε) * ((1 + ε) * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2)) :=
            mul_le_mul_of_nonneg_left hpE_le h1p.le
        _ = (1 + ε) ^ 2 * ((n_cap : ℝ) * ξ / (1 - ε) ^ 2) := by ring
    have hS_cap_r : (S.card : ℝ) ≤ (n_cap : ℝ) := Nat.cast_le.2 hS_cap
    have hT_cap_r : (T.card : ℝ) ≤ (n_cap : ℝ) := Nat.cast_le.2 hT_cap
    have hxi_le_pE_S : ξ ≤ (p : ℝ) * ((E.card : ℝ) / (S.card : ℝ)) := by
      have h3 : (S.card : ℝ) * (1 - ε) ≤ (n_cap : ℝ) := by
        calc (S.card : ℝ) * (1 - ε) ≤ (S.card : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith only [hε0]) hSpos.le
          _ = (S.card : ℝ) := mul_one _
          _ ≤ (n_cap : ℝ) := hS_cap_r
      have h2 : ξ * (S.card : ℝ) ≤ (n_cap : ℝ) * ξ / (1 - ε) := by
        rw [le_div_iff₀ h1ε]
        calc ξ * (S.card : ℝ) * (1 - ε) = ξ * ((S.card : ℝ) * (1 - ε)) := by ring
          _ ≤ ξ * (n_cap : ℝ) := mul_le_mul_of_nonneg_left h3 hxi_pos.le
          _ = (n_cap : ℝ) * ξ := mul_comm _ _
      rw [← mul_div_assoc, le_div_iff₀ hSpos]
      exact h2.trans hpE_ge
    have hxi_le_pE_T : ξ ≤ (p : ℝ) * ((E.card : ℝ) / (T.card : ℝ)) := by
      have h3 : (T.card : ℝ) * (1 - ε) ≤ (n_cap : ℝ) := by
        calc (T.card : ℝ) * (1 - ε) ≤ (T.card : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith only [hε0]) hTpos.le
          _ = (T.card : ℝ) := mul_one _
          _ ≤ (n_cap : ℝ) := hT_cap_r
      have h2 : ξ * (T.card : ℝ) ≤ (n_cap : ℝ) * ξ / (1 - ε) := by
        rw [le_div_iff₀ h1ε]
        calc ξ * (T.card : ℝ) * (1 - ε) = ξ * ((T.card : ℝ) * (1 - ε)) := by ring
          _ ≤ ξ * (n_cap : ℝ) := mul_le_mul_of_nonneg_left h3 hxi_pos.le
          _ = (n_cap : ℝ) * ξ := mul_comm _ _
      rw [← mul_div_assoc, le_div_iff₀ hTpos]
      exact h2.trans hpE_ge
    have hfac_pos : 0 < ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) := by positivity
    have h1p4 : (1 + ε) / (1 - ε) ^ 2 ≤ (1 + ε) ^ 4 / (1 - ε) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : 1 ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    apply hbad
    refine ⟨?_, ?_, hH_le_sq⟩
    · intro u hu
      rcases (mem_peelSetS_iff hSne).1 hu with ⟨huS, hdegH⟩
      rw [hH_card_eq] at hdegH
      have houtE : outDeg (digraphOfEdges (E'_1 ∪ A₁)) u = outDegIn G u T := by
        rw [hpart, outDeg_eq_outDegIn]
        rw [outDegIn_eq_card_filter, outDegIn_eq_card_filter]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj,
          mem_edgesBetween, huS]
      have houtH : outDeg (digraphOfEdges H) u = outDegIn (digraphOfEdges H) u T := by
        rw [outDeg_eq_outDegIn]
        rw [outDegIn_eq_card_filter, outDegIn_eq_card_filter]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj]
        exact ⟨fun h ↦ ⟨(mem_edgesBetween.1 (hH_sub_E h)).2.1, h⟩, fun h ↦ h.2⟩
      by_cases hge : ξ / q ≤ (outDegIn G u T : ℝ)
      · have hlow := (hdeg u).2.2.1 (by rwa [houtE])
        rw [houtE, houtH] at hlow
        have hmul : ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) * (outDegIn G u T : ℝ) ≤
            (1 + ε) * ((1 + ε) * ((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (S.card : ℝ)) := by
          calc ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) * (outDegIn G u T : ℝ)
              ≤ q * (outDegIn G u T : ℝ) := mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg _)
            _ ≤ (1 + ε) * (outDegIn (digraphOfEdges H) u T : ℝ) := hlow
            _ ≤ (1 + ε) * ((1 + ε) * (H.card : ℝ) / (S.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hdegH h1p.le
            _ ≤ (1 + ε) * ((1 + ε) * ((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (S.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ h1p.le
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_lt_pE.le h1p.le)
                  hSpos.le
        exact ((le_div_iff₀' hfac_pos).2 hmul).trans_eq (by
          field_simp [h1ε.ne', h1p.ne', hp_pos.ne', hSpos.ne'])
      · have hlt : (outDegIn G u T : ℝ) < ξ / q := lt_of_not_ge hge
        have hxi_q : ξ / q ≤ ((1 + ε) / (1 - ε) ^ 2) * (ξ / (p : ℝ)) := by
          calc ξ / q ≤ ξ / (((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ)) :=
                div_le_div_of_nonneg_left hxi_pos.le hfac_pos hq_ge
            _ = ((1 + ε) / (1 - ε) ^ 2) * (ξ / (p : ℝ)) := by
                field_simp [h1ε.ne', h1p.ne', hp_pos.ne']
        have hxi_p : ξ / (p : ℝ) ≤ (E.card : ℝ) / (S.card : ℝ) :=
          (div_le_iff₀' hp_pos).2 hxi_le_pE_S
        calc (outDegIn G u T : ℝ) ≤ ξ / q := hlt.le
          _ ≤ ((1 + ε) / (1 - ε) ^ 2) * (ξ / (p : ℝ)) := hxi_q
          _ ≤ ((1 + ε) / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hxi_p (by positivity)
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h1p4 (by positivity)
    · intro v hv
      rcases (mem_peelSetT_iff hTne).1 hv with ⟨hvT, hdegH⟩
      rw [hH_card_eq] at hdegH
      have hinE : inDeg (digraphOfEdges (E'_1 ∪ A₁)) v = inDegIn G S v := by
        rw [hpart, inDeg_eq_inDegIn]
        rw [inDegIn_eq_card_filter, inDegIn_eq_card_filter]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj,
          mem_edgesBetween, hvT]
      have hinH : inDeg (digraphOfEdges H) v = inDegIn (digraphOfEdges H) S v := by
        rw [inDeg_eq_inDegIn]
        rw [inDegIn_eq_card_filter, inDegIn_eq_card_filter]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj]
        exact ⟨fun h ↦ ⟨(mem_edgesBetween.1 (hH_sub_E h)).1, h⟩, fun h ↦ h.2⟩
      by_cases hge : ξ / q ≤ (inDegIn G S v : ℝ)
      · have hlow := (hdeg v).1 (by rwa [hinE])
        rw [hinE, hinH] at hlow
        have hmul : ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) * (inDegIn G S v : ℝ) ≤
            (1 + ε) * ((1 + ε) * ((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (T.card : ℝ)) := by
          calc ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) * (inDegIn G S v : ℝ)
              ≤ q * (inDegIn G S v : ℝ) := mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg _)
            _ ≤ (1 + ε) * (inDegIn (digraphOfEdges H) S v : ℝ) := hlow
            _ ≤ (1 + ε) * ((1 + ε) * (H.card : ℝ) / (T.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hdegH h1p.le
            _ ≤ (1 + ε) * ((1 + ε) * ((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (T.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ h1p.le
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_lt_pE.le h1p.le)
                  hTpos.le
        exact ((le_div_iff₀' hfac_pos).2 hmul).trans_eq (by
          field_simp [h1ε.ne', h1p.ne', hp_pos.ne', hTpos.ne'])
      · have hlt : (inDegIn G S v : ℝ) < ξ / q := lt_of_not_ge hge
        have hxi_q : ξ / q ≤ ((1 + ε) / (1 - ε) ^ 2) * (ξ / (p : ℝ)) := by
          calc ξ / q ≤ ξ / (((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ)) :=
                div_le_div_of_nonneg_left hxi_pos.le hfac_pos hq_ge
            _ = ((1 + ε) / (1 - ε) ^ 2) * (ξ / (p : ℝ)) := by
                field_simp [h1ε.ne', h1p.ne', hp_pos.ne']
        have hxi_p : ξ / (p : ℝ) ≤ (E.card : ℝ) / (T.card : ℝ) :=
          (div_le_iff₀' hp_pos).2 hxi_le_pE_T
        calc (inDegIn G S v : ℝ) ≤ ξ / q := hlt.le
          _ ≤ ((1 + ε) / (1 - ε) ^ 2) * (ξ / (p : ℝ)) := hxi_q
          _ ≤ ((1 + ε) / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hxi_p (by positivity)
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h1p4 (by positivity)
  exact (toOuterMeasure_toReal_le_of_support_subset _ hsub).trans
    ((toOuterMeasure_union_toReal_le _ _ _).trans (add_le_add hdeg_fail hcard_fail7))

/-- One-step edge-progress failure bound for a Branch 4 step (`x ← Bin(n_est, p)`,
`s₁ ← uniformStreamPMF E_rem1`): except with probability `≤ 2 / n^6`,
1. `x ≤ 2 n_cap ξ / (1 - ε)`, and
2. if `0 < L ≤ |E_rem1|` and `|A₁| ≥ (4 n_cap ξ / ((1 - ε)² L)) · |E_rem1|`, then
   `x ≤ ((s₁.take L).filter (· ∈ A₁)).length` (so `splitAfterCount A₁ x s₁` stops within `L`!). -/
theorem mpc_progress_step_fail_le {α : Type*} [Finite α] [DecidableEq α]
    {E_rem1 A₁ : Finset α} (hA₁ : A₁ ⊆ E_rem1)
    {n n_cap n_est L : ℕ} {ε : ℝ} (hn2 : 2 ≤ n) (hcap : 1 ≤ n_cap) (hε0 : 0 < ε) (hε1 : ε < 1)
    (p : I) (hmean : (n_est : ℝ) * (p : ℝ) ≤ (n_cap : ℝ) * threshold n ε / (1 - ε))
    (hL_pos : 0 < L) (hL_le : L ≤ E_rem1.card) :
    let ξ := threshold n ε
    (((poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure
      {xs | ¬ ((xs.1 : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) ∧
        (4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤ (A₁.card : ℝ) →
          xs.1 ≤ ((xs.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))}).toReal ≤
      2 / (n : ℝ) ^ 6 := by
  intro ξ
  have h1ε : 0 < 1 - ε := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcap1 : (1 : ℝ) ≤ (n_cap : ℝ) := by exact_mod_cast hcap
  have hxi_nn : 0 ≤ ξ := threshold_nonneg (by omega)
  have hm_xi : ξ ≤ (n_cap : ℝ) * ξ / (1 - ε) := by rw [le_div_iff₀ h1ε]; nlinarith
  have hx_fail20 := poissonBinomial_replicate_upper_fail_le hn2 hε0 hε1 p hm_xi hmean
  have h20_le6 : 1 / (n : ℝ) ^ 20 ≤ 1 / (n : ℝ) ^ 6 :=
    one_div_le_one_div_of_le (pow_pos hn_pos 6)
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
  have hx_fail : ((poissonBinomial (List.replicate n_est p)).toOuterMeasure
      {x : ℕ | 2 * (n_cap : ℝ) * ξ / (1 - ε) < (x : ℝ)}).toReal ≤ 1 / (n : ℝ) ^ 6 := by
    refine (toOuterMeasure_toReal_le_of_support_subset _ fun x _ hx ↦ ?_).trans
      (hx_fail20.trans h20_le6)
    change 2 * (n_cap : ℝ) * ξ / (1 - ε) < (x : ℝ) at hx
    change (1 + ε) * ((n_cap : ℝ) * ξ / (1 - ε)) ≤ (x : ℝ)
    have h1 : (1 + ε) * ((n_cap : ℝ) * ξ / (1 - ε)) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) := by
      have : 2 * (n_cap : ℝ) * ξ / (1 - ε) = 2 * ((n_cap : ℝ) * ξ / (1 - ε)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hs_fail : ∀ x : ℕ, (x : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) →
      (((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure
        {xs | ¬ ((xs.1 : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) ∧
          (4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤ (A₁.card : ℝ) →
            xs.1 ≤ ((xs.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))}).toReal ≤
        1 / (n : ℝ) ^ 6 := by
    intro x hx
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hA_big : 4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤
        (A₁.card : ℝ)
    · have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
      have hE_pos : (0 : ℝ) < (E_rem1.card : ℝ) := Nat.cast_pos.2 (hL_pos.trans_le hL_le)
      have hmean_L : 4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 ≤
          (L : ℝ) / (E_rem1.card : ℝ) * (A₁.card : ℝ) := by
        calc 4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2
            = (L : ℝ) / (E_rem1.card : ℝ) *
                (4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ)) := by
              field_simp [hL_real.ne', hE_pos.ne']
          _ ≤ (L : ℝ) / (E_rem1.card : ℝ) * (A₁.card : ℝ) :=
              mul_le_mul_of_nonneg_left hA_big (by positivity)
      have hxi_m : ξ ≤ 4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
        have : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
        nlinarith
      have hlo20 := uniformSubset_inter_lower_fail_le hA₁ hL_le hn2 hε0 hxi_m hmean_L
      have hpre_sub : ∀ s₁ ∈ (uniformStreamPMF E_rem1).support,
          s₁ ∈ (fun s₁ ↦ (x, s₁)) ⁻¹' {xs | ¬ ((xs.1 : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) ∧
            (4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤ (A₁.card : ℝ) →
              xs.1 ≤ ((xs.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))} →
          s₁ ∈ (fun s₁ : List α ↦ (s₁.take L).toFinset) ⁻¹'
            {U | ((U ∩ A₁).card : ℝ) ≤ (1 - ε) * (4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2)} := by
        intro s₁ hs₁ hbad
        have hlt_x : ((s₁.take L).filter fun e ↦ decide (e ∈ A₁)).length < x := by
          by_contra hge
          exact hbad ⟨hx, fun _ ↦ le_of_not_gt hge⟩
        have hnodup : (s₁.take L).Nodup := ((mem_support_uniformStreamPMF _).1 hs₁).1.take
        have hcard_eq : ((s₁.take L).toFinset ∩ A₁).card =
            ((s₁.take L).filter fun e ↦ decide (e ∈ A₁)).length := by
          have h1 : (s₁.take L).toFinset ∩ A₁ =
              ((s₁.take L).filter fun e ↦ decide (e ∈ A₁)).toFinset := by
            ext e; simp only [Finset.mem_inter, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq]
          rw [h1, List.toFinset_card_of_nodup (hnodup.filter _)]
        change (((s₁.take L).toFinset ∩ A₁).card : ℝ) ≤
          (1 - ε) * (4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2)
        rw [hcard_eq]
        have hlt_r : (((s₁.take L).filter fun e ↦ decide (e ∈ A₁)).length : ℝ) < (x : ℝ) :=
          Nat.cast_lt.2 hlt_x
        have h4eq : (1 - ε) * (4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2) =
            4 * (n_cap : ℝ) * ξ / (1 - ε) := by field_simp [h1ε.ne']
        rw [h4eq]
        have h2le4 : 2 * (n_cap : ℝ) * ξ / (1 - ε) ≤ 4 * (n_cap : ℝ) * ξ / (1 - ε) := by
          have hnn : 0 ≤ (n_cap : ℝ) * ξ / (1 - ε) := by positivity
          have h2e : 2 * (n_cap : ℝ) * ξ / (1 - ε) = 2 * ((n_cap : ℝ) * ξ / (1 - ε)) := by ring
          have h4e : 4 * (n_cap : ℝ) * ξ / (1 - ε) = 4 * ((n_cap : ℝ) * ξ / (1 - ε)) := by ring
          linarith
        linarith
      calc ((uniformStreamPMF E_rem1).toOuterMeasure _).toReal
          ≤ ((uniformStreamPMF E_rem1).toOuterMeasure
              ((fun s₁ : List α ↦ (s₁.take L).toFinset) ⁻¹'
                {U | ((U ∩ A₁).card : ℝ) ≤
                  (1 - ε) * (4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2)})).toReal :=
            toOuterMeasure_toReal_le_of_support_subset _ hpre_sub
        _ = ((uniformSubsetPMF E_rem1 L hL_le).toOuterMeasure
              {U | ((U ∩ A₁).card : ℝ) ≤
                (1 - ε) * (4 * (n_cap : ℝ) * ξ / (1 - ε) ^ 2)}).toReal := by
            rw [← PMF.toOuterMeasure_map_apply, uniformStreamPMF_map_take_toFinset E_rem1 hL_le]
        _ ≤ 1 / (n : ℝ) ^ 20 := hlo20
        _ ≤ 1 / (n : ℝ) ^ 6 := h20_le6
    · have hzero : (uniformStreamPMF E_rem1).toOuterMeasure
          ((fun s₁ ↦ (x, s₁)) ⁻¹' {xs | ¬ ((xs.1 : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) ∧
            (4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤ (A₁.card : ℝ) →
              xs.1 ≤ ((xs.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))}) = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro s₁ _ hbad
        exact hbad ⟨hx, fun hbig ↦ (hA_big hbig).elim⟩
      rw [hzero, ENNReal.toReal_zero]; positivity
  set B : Set (ℕ × List α) := {xs | ¬ ((xs.1 : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε) ∧
    (4 * (n_cap : ℝ) * ξ / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤ (A₁.card : ℝ) →
      xs.1 ≤ ((xs.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))}
  set δe : ℝ≥0∞ := ENNReal.ofReal (1 / (n : ℝ) ^ 6)
  have hbound_e : ((poissonBinomial (List.replicate n_est p)).bind fun x ↦
      (uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure B ≤ δe + δe := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hpt : ∀ x : ℕ,
        poissonBinomial (List.replicate n_est p) x *
          ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure B ≤
          poissonBinomial (List.replicate n_est p) x * δe +
            ({x : ℕ | 2 * (n_cap : ℝ) * ξ / (1 - ε) < (x : ℝ)}).indicator
              (fun y ↦ poissonBinomial (List.replicate n_est p) y) x := by
      intro x
      by_cases hx : (x : ℝ) ≤ 2 * (n_cap : ℝ) * ξ / (1 - ε)
      · rw [Set.indicator_of_notMem (by simp [not_lt.2 hx]), add_zero]
        have hle : ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure B ≤ δe :=
          (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)).2
            (hs_fail x hx)
        exact mul_le_mul_right hle _
      · have hgt : 2 * (n_cap : ℝ) * ξ / (1 - ε) < (x : ℝ) := lt_of_not_ge hx
        rw [Set.indicator_of_mem hgt]
        have hle1 : ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure B ≤ 1 := by
          refine (((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure.mono
            (Set.subset_univ _)).trans_eq ?_
          change ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure Set.univ = 1
          rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
        calc poissonBinomial (List.replicate n_est p) x *
              ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure B
            ≤ poissonBinomial (List.replicate n_est p) x * 1 := mul_le_mul_right hle1 _
          _ = poissonBinomial (List.replicate n_est p) x := mul_one _
          _ ≤ _ := le_add_self
    calc ∑' x : ℕ, poissonBinomial (List.replicate n_est p) x *
            ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).toOuterMeasure B
        ≤ ∑' x : ℕ, (poissonBinomial (List.replicate n_est p) x * δe +
            ({x : ℕ | 2 * (n_cap : ℝ) * ξ / (1 - ε) < (x : ℝ)}).indicator
              (fun y ↦ poissonBinomial (List.replicate n_est p) y) x) := tsum_le_tsum hpt
      _ = δe + (poissonBinomial (List.replicate n_est p)).toOuterMeasure
            {x : ℕ | 2 * (n_cap : ℝ) * ξ / (1 - ε) < (x : ℝ)} := by
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← PMF.toOuterMeasure_apply]
      _ ≤ δe + δe := add_le_add_right
          ((ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)).2
            hx_fail) _
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hbound_e
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have h2eq : (1 : ℝ) / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 6 = 2 / (n : ℝ) ^ 6 := by ring
  linarith

/-- If `(s.take m)` already contains at least `x` elements of `A`, then `splitAfterCount A x`
behaves identically on `s.take m` and `s`, with its prefix contained in the first `m` entries. -/
theorem splitAfterCount_take_of_le {α : Type*} [DecidableEq α] (A : Finset α) (x m : ℕ)
    (s : List α) (h : x ≤ ((s.take m).filter fun a ↦ decide (a ∈ A)).length) :
    (splitAfterCount A x s).1.length ≤ m ∧
    (splitAfterCount A x (s.take m)).1 = (splitAfterCount A x s).1 ∧
    (splitAfterCount A x (s.take m)).2 =
      (splitAfterCount A x s).2.take (m - (splitAfterCount A x s).1.length) := by
  induction s generalizing x m with
  | nil => simp
  | cons a s ih =>
    cases x with
    | zero => simp
    | succ x =>
      cases m with
      | zero => simp at h
      | succ m =>
        simp only [List.take_succ_cons, List.filter_cons] at h ⊢
        simp_rw [splitAfterCount_cons_succ]
        by_cases ha : a ∈ A
        · rw [ite_eq_left ha, ite_eq_left ha]
          simp only [decide_eq_true ha, ↓reduceIte, List.length_cons] at h ⊢
          rcases ih x m (by omega) with ⟨hlen, h1, h2⟩
          exact ⟨Nat.succ_le_succ hlen, congrArg (a :: ·) h1,
            by simpa [Nat.succ_sub_succ] using h2⟩
        · rw [ite_eq_right ha, ite_eq_right ha]
          simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte] at h
          rcases ih (x + 1) m h with ⟨hlen, h1, h2⟩
          exact ⟨Nat.succ_le_succ hlen, congrArg (a :: ·) h1,
            by simpa [Nat.succ_sub_succ] using h2⟩

/-- If `s` has strictly fewer than `x` elements of `A`, `splitAfterCount A x s` consumes all of
`s` and leaves an empty suffix. -/
theorem splitAfterCount_of_lt {α : Type*} [DecidableEq α] (A : Finset α) (x : ℕ) (s : List α)
    (h : (s.filter fun a ↦ decide (a ∈ A)).length < x) :
    splitAfterCount A x s = (s, []) := by
  induction s generalizing x with
  | nil => cases x <;> [simp at h; rfl]
  | cons a s ih =>
    cases x with
    | zero => simp at h
    | succ x =>
      simp only [List.filter_cons] at h
      rw [splitAfterCount_cons_succ]
      by_cases ha : a ∈ A
      · rw [ite_eq_left ha]
        simp only [decide_eq_true ha, ↓reduceIte, List.length_cons] at h
        rw [ih x (by omega)]
      · rw [ite_eq_right ha]
        simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte] at h
        rw [ih (x + 1) h]

/-- Exact stream-to-batch coupling: drawing `X ← uniformSubsetPMF R k hk` and shuffling `X` into
`s_X ← uniformStreamPMF X` yields `(s_X, R \ X)` with the exact distribution of
`(s.take k, (s.drop k).toFinset)` for `s ← uniformStreamPMF R`. -/
theorem uniformStreamPMF_take_drop_coupling {α : Type*} [DecidableEq α] (R : Finset α) {k : ℕ}
    (hk : k ≤ R.card) :
    (uniformSubsetPMF R k hk).bind (fun X ↦ (uniformStreamPMF X).map fun s_X ↦ (s_X, R \ X)) =
      (uniformStreamPMF R).map fun s ↦ (s.take k, (s.drop k).toFinset) := by
  have hsp := uniformStreamPMF_split_stopping R (fun s ↦ (s.take k, s.drop k))
    (fun s ↦ List.take_append_drop k s)
    (fun p q q' hpq _ hqf ↦ by
      have hp : (p ++ q).take k = p := (Prod.mk.inj hpq).1
      have hlen : p.length = k ∨ q = [] := by
        by_cases hle : k ≤ p.length
        · left
          have h1 : p.take k = p := by
            simpa [List.take_append_of_le_length hle] using hp
          have h2 := congrArg List.length h1
          rw [List.length_take, min_eq_left hle] at h2
          exact h2.symm
        · right
          have h2 := congrArg List.length hp
          rw [List.length_take, List.length_append] at h2
          exact List.eq_nil_of_length_eq_zero (by omega)
      rcases hlen with rfl | rfl
      · simp
      · have hq0 : q' = [] := (List.toFinset_eq_empty_iff q').1 (by simpa using hqf)
        subst hq0; exact hpq)
  have hmap : (uniformStreamPMF R).map (fun s ↦ (s.take k, (s.drop k).toFinset)) =
      ((uniformStreamPMF R).map fun s ↦ s.take k).bind fun s_X ↦
        PMF.pure (s_X, R \ s_X.toFinset) := by
    have h1 := congrArg (PMF.map fun pq : List α × List α ↦ (pq.1, pq.2.toFinset)) hsp.symm
    rw [PMF.map_bind, PMF.map_comp] at h1
    refine h1.symm.trans ?_
    ext ⟨u, T⟩
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun s_X ↦ ?_
    by_cases hs : s_X ∈ ((uniformStreamPMF R).map fun s ↦ s.take k).support
    · rw [PMF.mem_support_map_iff] at hs
      rcases hs with ⟨s0, hs0, rfl⟩
      congr 1
      rw [PMF.map_comp, PMF.map_apply, PMF.pure_apply]
      have hrest : ∀ q ∈ (uniformStreamPMF (R \ (s0.take k).toFinset)).support,
          (s0.take k, q.toFinset) = (s0.take k, R \ (s0.take k).toFinset) := fun q hq ↦ by
        rw [((mem_support_uniformStreamPMF _).1 hq).2]
      by_cases heq : (u, T) = (s0.take k, R \ (s0.take k).toFinset)
      · rw [ite_eq_left heq]
        refine (tsum_congr fun q ↦ ?_).trans
          (PMF.tsum_coe (uniformStreamPMF (R \ (s0.take k).toFinset)))
        by_cases hq : q ∈ (uniformStreamPMF (R \ (s0.take k).toFinset)).support
        · simp only [Function.comp_apply, hrest q hq, ite_eq_left heq]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hq, ite_self]
      · rw [ite_eq_right heq]
        refine tsum_eq_zero_iff.2 fun q ↦ ?_
        by_cases hq : q ∈ (uniformStreamPMF (R \ (s0.take k).toFinset)).support
        · simp only [Function.comp_apply, hrest q hq, ite_eq_right heq]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hq, ite_self]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]
  rw [hmap]
  -- Now prove `((uniformStreamPMF R).map fun s ↦ s.take k) = (uniformSubsetPMF R k hk).bind
  -- uniformStreamPMF`!
  have htake : ((uniformStreamPMF R).map fun s ↦ s.take k) =
      (uniformSubsetPMF R k hk).bind uniformStreamPMF := by
    ext u
    rw [PMF.bind_apply, PMF.map_apply]
    by_cases hu : u.Nodup ∧ u.toFinset ⊆ R ∧ u.length = k
    · rcases hu with ⟨hund, husub, hulen⟩
      have hX_mem : u.toFinset ∈ R.powersetCard k := Finset.mem_powersetCard.2
        ⟨husub, by rw [List.toFinset_card_of_nodup hund, hulen]⟩
      rw [tsum_eq_single u.toFinset]
      · rw [uniformSubsetPMF_apply, ite_eq_left hX_mem, Finset.card_powersetCard,
          uniformStreamPMF_apply, ite_eq_left ⟨hund, rfl⟩, List.toFinset_card_of_nodup hund, hulen]
        -- LHS: count permutations of R starting with u = (R.card - k)!
        let S_u : Finset (List α) :=
          (Finset.univ.image fun τ : Equiv.Perm (Fin (R \ u.toFinset).card) ↦
            let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ u.toFinset))).symm
            u ++ (List.finRange (R \ u.toFinset).card).map fun i ↦ (e (τ i)).1)
        have htsum : (∑' s : List α, if u = s.take k then uniformStreamPMF R s else 0) =
            ∑ s ∈ S_u, ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
          rw [tsum_eq_sum (s := S_u)]
          · refine Finset.sum_congr rfl fun s hs ↦ ?_
            rcases Finset.mem_image.1 hs with ⟨τ, _, rfl⟩
            set e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ u.toFinset))).symm
            set q := (List.finRange (R \ u.toFinset).card).map fun i ↦ (e (τ i)).1
            have hqnd : q.Nodup := (List.nodup_finRange _).map fun i j hij ↦
              τ.injective (e.injective (Subtype.ext hij))
            have hqtf : q.toFinset = R \ u.toFinset := by
              ext x
              simp only [q, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
              exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e (τ i)).2, fun hx ↦ ⟨τ.symm (e.symm ⟨x, hx⟩), by simp⟩⟩
            have hdisj_uq : ∀ a ∈ u, a ∉ q := fun a ha hq' ↦ by
              have h1 := List.mem_toFinset.2 hq'; rw [hqtf, Finset.mem_sdiff] at h1
              exact h1.2 (List.mem_toFinset.2 ha)
            have hnd_app : (u ++ q).Nodup := List.nodup_append.2 ⟨hund, hqnd, fun a ha b hb h ↦
              hdisj_uq a ha (h ▸ hb)⟩
            have htf_app : (u ++ q).toFinset = R := by
              rw [List.toFinset_append, hqtf, Finset.union_sdiff_of_subset husub]
            rw [List.take_left' hulen, ite_eq_left rfl, uniformStreamPMF_apply,
              ite_eq_left ⟨hnd_app, htf_app⟩]
          · intro s hs
            by_cases hmem : s ∈ (uniformStreamPMF R).support
            · by_cases htk : u = s.take k
              · exfalso; apply hs
                rcases (mem_support_uniformStreamPMF R).1 hmem with ⟨hsnd, hstf⟩
                have hq := List.take_append_drop k s
                have hqnd : (s.drop k).Nodup := hsnd.drop
                have hqtf : (s.drop k).toFinset = R \ u.toFinset := by
                  have hdisj_td : Disjoint (s.take k).toFinset (s.drop k).toFinset := by
                    rw [Finset.disjoint_left]
                    intro a ha1 ha2
                    have hnd' : (s.take k ++ s.drop k).Nodup := by rwa [hq]
                    exact (List.nodup_append.1 hnd').2.2 a (List.mem_toFinset.1 ha1) a
                      (List.mem_toFinset.1 ha2) rfl
                  have hunion : (s.take k).toFinset ∪ (s.drop k).toFinset = R := by
                    rw [← List.toFinset_append, hq, hstf]
                  ext a
                  simp only [Finset.mem_sdiff, htk]
                  constructor
                  · intro ha
                    exact ⟨hunion ▸ Finset.mem_union_right _ ha,
                      fun h1 ↦ Finset.disjoint_left.1 hdisj_td h1 ha⟩
                  · rintro ⟨haR, hnot⟩
                    rw [← hunion, Finset.mem_union] at haR
                    exact haR.resolve_left hnot
                set e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ u.toFinset))).symm
                have hqlen : (s.drop k).length = (R \ u.toFinset).card := by
                  rw [← hqtf, List.toFinset_card_of_nodup hqnd]
                have hqmem : ∀ i : Fin (R \ u.toFinset).card,
                    (s.drop k)[i.1]'(i.2.trans_eq hqlen.symm) ∈ R \ u.toFinset := fun i ↦
                  (Finset.ext_iff.1 hqtf _).1
                    (List.mem_toFinset.2 (List.getElem_mem (i.2.trans_eq hqlen.symm)))
                let g : Fin (R \ u.toFinset).card → Fin (R \ u.toFinset).card :=
                  fun i ↦ e.symm ⟨(s.drop k)[i.1]'(i.2.trans_eq hqlen.symm), hqmem i⟩
                have hg_inj : Function.Injective g := by
                  intro i j hij
                  have h1 : (s.drop k)[i.1]'(i.2.trans_eq hqlen.symm) =
                      (s.drop k)[j.1]'(j.2.trans_eq hqlen.symm) :=
                    congrArg Subtype.val (e.symm.injective hij)
                  exact Fin.ext ((List.Nodup.getElem_inj_iff hqnd).1 h1)
                let τ : Equiv.Perm (Fin (R \ u.toFinset).card) :=
                  Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
                have hτeq : (List.finRange (R \ u.toFinset).card).map (fun i ↦ (e (τ i)).1) =
                    s.drop k := by
                  refine List.ext_getElem (by simp [hqlen]) fun i hi1 hi2 ↦ ?_
                  simp only [List.getElem_map, List.getElem_finRange, τ, Equiv.ofBijective_apply, g,
                    Equiv.apply_symm_apply, Fin.val_cast]
                exact Finset.mem_image.2 ⟨τ, Finset.mem_univ _, by
                  change u ++ (List.finRange (R \ u.toFinset).card).map (fun i ↦ (e (τ i)).1) = s
                  rw [hτeq, htk, hq]⟩
              · rw [ite_eq_right htk]
            · rw [(PMF.apply_eq_zero_iff _ _).2 hmem, ite_self]
        have hSu_card : S_u.card = Nat.factorial (R.card - k) := by
          have hcard_diff : (R \ u.toFinset).card = R.card - k := by
            rw [Finset.card_sdiff_of_subset husub, List.toFinset_card_of_nodup hund, hulen]
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hcard_diff]
          · intro τ₁ τ₂ heq
            have htail : ((List.finRange (R \ u.toFinset).card).map fun i ↦
                (((Fintype.equivFinOfCardEq (Fintype.card_coe (R \ u.toFinset))).symm) (τ₁ i)).1) =
              ((List.finRange (R \ u.toFinset).card).map fun i ↦
                (((Fintype.equivFinOfCardEq (Fintype.card_coe (R \ u.toFinset))).symm) (τ₂ i)).1) :=
              List.append_cancel_left heq
            ext i
            set e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ u.toFinset))).symm
            have hget : ((List.finRange (R \ u.toFinset).card).map
                  fun j ↦ (e (τ₁ j)).1)[i.1]'(by simp) =
                ((List.finRange (R \ u.toFinset).card).map
                  fun j ↦ (e (τ₂ j)).1)[i.1]'(by simp) := by
              simp [htail]
            simp only [List.getElem_map, List.getElem_finRange] at hget
            exact congrArg Fin.val (e.injective (Subtype.ext hget))
        have hdec : (∑' a : List α, @ite _ (u = a.take k) (Classical.propDecidable _)
            (uniformStreamPMF R a) 0) =
            ∑' s : List α, if u = s.take k then uniformStreamPMF R s else 0 :=
          tsum_congr fun _ ↦ by split_ifs <;> rfl
        rw [hdec, htsum, Finset.sum_const, nsmul_eq_mul, hSu_card]
        have hchoose_id : R.card.choose k * Nat.factorial k * Nat.factorial (R.card - k) =
            Nat.factorial R.card := Nat.choose_mul_factorial_mul_factorial hk
        have hid_e : (R.card.choose k : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞) *
            (Nat.factorial (R.card - k) : ℝ≥0∞) = (Nat.factorial R.card : ℝ≥0∞) := by
          exact_mod_cast hchoose_id
        have hc0 : (R.card.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
        have hk0 : (Nat.factorial k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hR0 : (Nat.factorial R.card : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hct : (R.card.choose k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hkt : (Nat.factorial k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hRt : (Nat.factorial R.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        calc (Nat.factorial (R.card - k) : ℝ≥0∞) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹
            = ((R.card.choose k : ℝ≥0∞))⁻¹ * ((Nat.factorial k : ℝ≥0∞))⁻¹ *
                ((R.card.choose k : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞) *
                  (Nat.factorial (R.card - k) : ℝ≥0∞)) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
              rw [mul_assoc ((R.card.choose k : ℝ≥0∞))⁻¹, ← mul_assoc ((Nat.factorial k : ℝ≥0∞))⁻¹,
                mul_comm ((Nat.factorial k : ℝ≥0∞))⁻¹, mul_assoc (R.card.choose k : ℝ≥0∞),
                mul_assoc (R.card.choose k : ℝ≥0∞), ENNReal.mul_inv_cancel hk0 hkt, one_mul,
                ← mul_assoc ((R.card.choose k : ℝ≥0∞))⁻¹,
                ENNReal.inv_mul_cancel hc0 hct, one_mul]
          _ = ((R.card.choose k : ℝ≥0∞))⁻¹ * ((Nat.factorial k : ℝ≥0∞))⁻¹ *
                ((Nat.factorial R.card : ℝ≥0∞) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹) := by
              rw [hid_e, mul_assoc]
          _ = ((R.card.choose k : ℝ≥0∞))⁻¹ * ((Nat.factorial k : ℝ≥0∞))⁻¹ := by
              rw [ENNReal.mul_inv_cancel hR0 hRt, mul_one]
      · intro X hX
        have h0 : uniformStreamPMF X u = 0 := by
          rw [uniformStreamPMF_apply]
          have hnot : ¬ (u.Nodup ∧ u.toFinset = X) := fun h ↦ hX h.2.symm
          rw [ite_eq_right hnot]
        rw [h0, mul_zero]
    · have hlhs0 : (∑' s : List α, if u = s.take k then uniformStreamPMF R s else 0) = 0 := by
        refine tsum_eq_zero_iff.2 fun s ↦ ?_
        by_cases hs : s ∈ (uniformStreamPMF R).support
        · rcases (mem_support_uniformStreamPMF R).1 hs with ⟨hsnd, hstf⟩
          have hne : u ≠ s.take k := by
            intro heq; apply hu; rw [heq]
            have hlen_s : s.length = R.card := by rw [← hstf, List.toFinset_card_of_nodup hsnd]
            refine ⟨hsnd.take, ?_, List.length_take_of_le (hk.trans_eq hlen_s.symm)⟩
            intro a ha
            exact hstf ▸ List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 ha))
          rw [ite_eq_right hne]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hs, ite_self]
      have hrhs0 : (∑' X : Finset α, uniformSubsetPMF R k hk X * uniformStreamPMF X u) = 0 := by
        refine tsum_eq_zero_iff.2 fun X ↦ ?_
        by_cases hX : X ∈ (uniformSubsetPMF R k hk).support
        · rcases (mem_support_uniformSubsetPMF hk).1 hX with ⟨hXR, hXcard⟩
          have h0 : uniformStreamPMF X u = 0 := by
            rw [uniformStreamPMF_apply]
            have hnot : ¬ (u.Nodup ∧ u.toFinset = X) := by
              rintro ⟨hund, rfl⟩; apply hu
              exact ⟨hund, hXR, by rw [← List.toFinset_card_of_nodup hund, hXcard]⟩
            rw [ite_eq_right hnot]
          rw [h0, mul_zero]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hX, zero_mul]
      exact ((tsum_congr fun _ ↦ by split_ifs <;> rfl).trans hlhs0).trans hrhs0.symm
  rw [htake, PMF.bind_bind]
  congr 1; funext X
  ext ⟨u, T⟩
  rw [PMF.map_apply, PMF.bind_apply]
  refine tsum_congr fun s_X ↦ ?_
  by_cases hs : s_X ∈ (uniformStreamPMF X).support
  · have htf : s_X.toFinset = X := ((mem_support_uniformStreamPMF X).1 hs).2
    rw [htf, PMF.pure_apply]
    split_ifs <;> simp
  · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, ite_self]

end MPCStepHelpers

end Papers.arxiv_2311_10924

end

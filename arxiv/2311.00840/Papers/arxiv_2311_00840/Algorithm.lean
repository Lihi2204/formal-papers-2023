module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00840.Screening
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Screening Search, Main Upper Bound, and Expected-Query Corollary (Section 4)

Formalizes Algorithms 3 and 4 (`BayesianScreeningSearch`, `SillyBayesianScreeningSearch`),
Theorem `thm:main`, and Corollary `cor:expect` from Section 4 of Lucas Gretta and Eric Price,
*Sharp Noisy Binary Search with Monotonic Probabilities* (`arXiv:2311.00840`).

## Main definitions

* `bayesianScreeningSearchBaseTree`: base case (`γ = 1 / 7`) of Algorithm 3.
* `bayesianScreeningSearchTree`: Algorithm 3 (`BayesianScreeningSearch`, recursing at most once).
* `sillyBayesianScreeningSearch`: Algorithm 4 (`SillyBayesianScreeningSearch`).

## Main results

* `bayesianScreeningSearch_main`: **Theorem `thm:main`** — universal-constant worst-case query
  complexity `(lg n + O(lg^{2/3} n · lg^{1/3}(1 / δ) + lg(1 / δ))) / C_{τ, ε}` and `1 - δ`
  success probability on every `MonotonicNBSInstance`.
* `sillyBayesianScreeningSearch_expected_queries`: **Corollary `cor:expect`** — expected query
  complexity `((1 - δ) / C_{τ, ε}) (lg n + O(lg^{2/3} n · lg^{1/3}(lg n / δ) + lg(1 / δ)))` and
  `1 - δ` success probability on every `MonotonicNBSInstance`.
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Elementary Real/Logarithm Bounds -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem three_halves_lt_logb_three : (3 / 2 : ℝ) < Real.logb 2 3 := by
  have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlt
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, div_lt_div_iff₀ zero_lt_two hl2]
  linarith

private theorem log_lt_nat_of_lt_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x)
    (hlt : x < (2 : ℝ) ^ k) : Real.log x < (k : ℝ) := by
  have h1 : Real.log x < Real.log ((2 : ℝ) ^ k) := Real.log_lt_log hx hlt
  rw [Real.log_pow] at h1
  have hl2 : Real.log 2 < 1 := log_two_lt_five_sixths.trans (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem logb_le_three_mul_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 3 * x ^ ((2 : ℝ) / 3) := by
  have hx0 : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ ((2 : ℝ) / 3)) ≤ x ^ ((2 : ℝ) / 3) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx0] at hlog
  have hln : Real.log x ≤ (3 / 2 : ℝ) * x ^ ((2 : ℝ) / 3) := by linarith
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hl2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hl2_pos]
  nlinarith

private theorem sqrt_mul_le_rpow_add {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    Real.sqrt (A * D) ≤ A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) + D := by
  by_cases hDA : D ≤ A
  · have h16 : D ^ ((1 : ℝ) / 6) ≤ A ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hD.le hDA (by norm_num)
    have hmul : A ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 6) ≤
        A ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left h16 (by positivity)
    have hlhs : A ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 6) =
        Real.sqrt (A * D) := by
      rw [mul_assoc, ← Real.rpow_add hD, show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num,
        Real.sqrt_mul hA.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hrhs : A ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6) =
        A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
      calc A ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6)
          = (A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 6)) * D ^ ((1 : ℝ) / 3) := by ring
        _ = A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hA]; norm_num
    linarith
  · push Not at hDA
    have hsq : Real.sqrt (A * D) ≤ D := by
      calc Real.sqrt (A * D) ≤ Real.sqrt (D * D) := Real.sqrt_le_sqrt (by nlinarith)
        _ = D := Real.sqrt_mul_self hD.le
    have hnn : 0 ≤ A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by positivity
    linarith

private theorem inv_alpha_sq_mul_le {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    let α := min ((D / A) ^ ((1 : ℝ) / 3)) (1 / 3)
    (1 / α) ^ 2 * D ≤ A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) + 9 * D := by
  dsimp only
  by_cases h : (D / A) ^ ((1 : ℝ) / 3) ≤ 1 / 3
  · rw [min_eq_left h]
    have heq : (1 / (D / A) ^ ((1 : ℝ) / 3)) ^ 2 * D = A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
      have hdiv : (D / A) ^ ((1 : ℝ) / 3) = D ^ ((1 : ℝ) / 3) / A ^ ((1 : ℝ) / 3) :=
        Real.div_rpow hD.le hA.le _
      rw [hdiv, one_div_div, div_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 3)) 2,
        ← Real.rpow_mul hA.le, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 3)) 2,
        ← Real.rpow_mul hD.le]
      have hD_split : D = D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hD]; norm_num
      have hD23 : 0 < D ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hD _
      have hmul : (1 : ℝ) / 3 * (2 : ℕ) = 2 / 3 := by norm_num
      rw [hmul]
      calc A ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3) * D
          = A ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3) * (D ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) := by
            rw [← hD_split]
        _ = A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by field_simp [hD23.ne']
    linarith
  · push Not at h
    rw [min_eq_right h.le]
    have hnn : 0 ≤ A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by positivity
    linarith [show (1 / (1 / 3 : ℝ)) ^ 2 * D = 9 * D by ring]

/-! ### Algorithm 3 (`BayesianScreeningSearch`) and Algorithm 4 (`SillyBayesianScreeningSearch`) -/

/-- Base-case `BayesianScreeningSearch` (`γ = 1 / 7`, `ε' = (2 / 3) ε`): always has `|R| ≤ 7`
and finishes via a linear scan without recursing. -/
public noncomputable def bayesianScreeningSearchBaseTree {n : ℕ} (hn : 2 ≤ n)
    (τ ε δ : ℝ) : QueryTree n (Fin (n - 1)) :=
  let ε' := (2 / 3 : ℝ) * ε
  let k := biasTestSamples τ ε ε' (δ / 21)
  (reductionToGammaTree hn τ ε' (δ / 3) (1 / 7)).bind fun R =>
    linearScanTree hn (τ - (ε + ε') / 2) k (R.take 7)

/-- Post-extraction screening/recursion stage of Algorithm 3 given a candidate list `R'`. -/
private noncomputable def bssPostStage {n : ℕ} (hn : 2 ≤ n) (τ ε ε' δ : ℝ)
    (R' : List (Fin (n - 1))) : QueryTree n (Fin (n - 1)) :=
  if _hR : R'.length ≤ 7 then
    linearScanTree hn (τ - (ε + ε') / 2) (biasTestSamples τ ε ε' (δ / 21)) R'
  else
    let P := padCoins hn R'
    if hP : 2 ≤ P.length then
      let idx : Fin P.length → Fin n := fun i => P[i]
      let subTree : QueryTree n (Fin (P.length - 1)) :=
        (bayesianScreeningSearchBaseTree hP τ ε' (δ / 3)).reindex idx
      let kFinal := biasTestSamples τ ε ε' (δ / 3)
      subTree.bind fun i =>
        let u := P[i.1]'(by omega)
        let v := P[i.1 + 1]'(by omega)
        if _huv : u.1 < v.1 then
          (flipCountTree ⟨u.1 + 1, by omega⟩ kFinal).bind fun heads =>
            if τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ) then
              .done ⟨u.1, by omega⟩
            else
              .done ⟨v.1 - 1, by omega⟩
        else
          .done ⟨0, by omega⟩
    else
      .done ⟨0, by omega⟩

/-- Algorithm 3 (`BayesianScreeningSearch`, recursing at most once):
for `n = 2`, returns the unique interval in `0` queries; for `n ≥ 3`, sets
`ε' = ε · max(1 - (lg(1/δ) / lg n)^(1/3), 2/3)` and `γ = 1 / (7 lg n)`, extracts quantiles `R`,
and either runs a linear scan (`|R| ≤ 7`) or recurses once on padded `R` with `γ = 1 / 7` followed
by one coin-bias test. -/
public noncomputable def bayesianScreeningSearchTree {n : ℕ} (hn : 2 ≤ n)
    (τ ε δ : ℝ) : QueryTree n (Fin (n - 1)) :=
  if _hn3 : 3 ≤ n then
    let α := min ((Real.logb 2 (1 / δ) / Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3)) (1 / 3)
    let ε' := (1 - α) * ε
    let γ := 1 / (7 * Real.logb 2 (n : ℝ))
    let capLen := Nat.floor (7 * Real.logb 2 (n : ℝ))
    (reductionToGammaTree hn τ ε' (δ / 3) γ).bind fun R =>
      bssPostStage hn τ ε ε' δ (R.take capLen)
  else
    .done ⟨0, by omega⟩

/-- Algorithm 4 (`SillyBayesianScreeningSearch`): with probability `δ - δ / lg n` skips querying
and outputs a uniformly random interval; otherwise runs `BayesianScreeningSearch` with failure
probability `δ / lg n`. -/
public noncomputable def sillyBayesianScreeningSearch {n : ℕ} (hn : 2 ≤ n)
    (τ ε δ : ℝ) : RandQueryAlg n (Fin (n - 1)) :=
  if hn3 : 3 ≤ n then
    let pSkip : ℝ := δ - δ / Real.logb 2 (n : ℝ)
    let qSkip : I := ⟨min 1 (max 0 pSkip), by constructor <;> simp⟩
    RandQueryAlg.mix qSkip (@RandQueryAlg.uniformDone n (n - 1) ⟨by omega⟩)
      (RandQueryAlg.ofTree (bayesianScreeningSearchTree hn τ ε (δ / Real.logb 2 (n : ℝ))))
  else
    RandQueryAlg.ofTree (.done ⟨0, by omega⟩)

/-! ### Base-Case and Full Correctness of Algorithm 3 -/

private theorem reductionToGamma_fail_le {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε δ γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 7) :
    (((reductionToGammaTree inst.hn τ ε δ γ).run inst.probs).toOuterMeasure
      {R | ¬ (R.Pairwise (· < ·) ∧ R.length ≤ Nat.floor (1 / γ) ∧
        ∃ x ∈ R, IsGoodInterval inst.probs τ ε x)}).toReal ≤ δ := by
  let M := bayesLearnIters n τ ε δ γ
  have hbl := bayesLearn_good_fraction_prob inst hτ0 hτ1 hε0 hε hδ0 hδ1 hγ0 hγ1 (le_refl M)
  have hcompl := toOuterMeasure_toReal_add_compl
    ((bayesLearnTree inst.hn τ ε M).runWithCount inst.probs)
    {z | γ * (M : ℝ) < (goodCount inst.probs τ ε z.1 : ℝ)}
  have hbl_fail : (((bayesLearnTree inst.hn τ ε M).runWithCount inst.probs).toOuterMeasure
      ({z | γ * (M : ℝ) < (goodCount inst.probs τ ε z.1 : ℝ)})ᶜ).toReal ≤ δ := by linarith
  refine le_trans ?_ hbl_fail
  rw [← toOuterMeasure_run_eq, reductionToGammaTree_eq, QueryTree.runWithCount_map,
    PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono
    ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne ?_
  refine toOuterMeasure_le_of_support_subset _ _ _ fun z hzm hz => ?_
  change ¬ (γ * (M : ℝ) < (goodCount inst.probs τ ε z.1 : ℝ))
  intro hgt
  apply hz
  change (extractQuantiles z.1 γ).Pairwise (· < ·) ∧
    (extractQuantiles z.1 γ).length ≤ Nat.floor (1 / γ) ∧
    ∃ x ∈ extractQuantiles z.1 γ, IsGoodInterval inst.probs τ ε x
  have hlen := mem_support_bayesLearnTree_length inst.hn τ ε inst.probs M hzm
  rw [← hlen] at hgt
  exact ⟨extractQuantiles_pairwise_lt z.1 γ, extractQuantiles_length_le z.1 hγ0,
    extractQuantiles_has_good inst hε0 hγ0 z.1 hgt⟩

private theorem bayesianScreeningSearchBase_spec {n : ℕ} {τ : ℝ}
    (inst : MonotonicNBSInstance n τ) {ε δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((bayesianScreeningSearchBaseTree inst.hn τ ε δ).depth ≤
      bayesLearnIters n τ ((2 / 3) * ε) (δ / 3) (1 / 7) +
        7 * biasTestSamples τ ε ((2 / 3) * ε) (δ / 21)) ∧
    (((bayesianScreeningSearchBaseTree inst.hn τ ε δ).run inst.probs).toOuterMeasure
      {j | ¬ IsGoodInterval inst.probs τ ε j}).toReal ≤ δ := by
  set ε' := (2 / 3 : ℝ) * ε
  set k := biasTestSamples τ ε ε' (δ / 21)
  have hε'0 : 0 < ε' := by dsimp [ε']; positivity
  have hε'lt : ε' < ε := by dsimp [ε']; linarith
  have hε'le : ε' ≤ min τ (1 - τ) / 2 := hε'lt.le.trans hε
  constructor
  · dsimp only [bayesianScreeningSearchBaseTree]
    have h1 := QueryTree.depth_bind_le (reductionToGammaTree inst.hn τ ε' (δ / 3) (1 / 7))
      (fun R => linearScanTree inst.hn (τ - (ε + ε') / 2) k (R.take 7))
      (B := 7 * k) (fun R => (depth_linearScanTree_le inst.hn _ k (R.take 7)).trans
        (Nat.mul_le_mul_right k (List.length_take_le 7 R)))
    rw [depth_reductionToGammaTree] at h1
    exact h1
  · dsimp only [bayesianScreeningSearchBaseTree]
    have h7 : Nat.floor (1 / (1 / 7 : ℝ)) = 7 := by norm_num
    have hRfail := reductionToGamma_fail_le inst hτ0 hτ1 hε'0 hε'le
      (by positivity : 0 < δ / 3) (by linarith : δ / 3 < 1)
      (by norm_num : (0 : ℝ) < 1 / 7) le_rfl
    rw [h7] at hRfail
    have hbind := run_bind_fail_le inst.probs
      (reductionToGammaTree inst.hn τ ε' (δ / 3) (1 / 7))
      (fun R => linearScanTree inst.hn (τ - (ε + ε') / 2) k (R.take 7))
      (fun R => R.Pairwise (· < ·) ∧ R.length ≤ 7 ∧ ∃ x ∈ R, IsGoodInterval inst.probs τ ε' x)
      (IsGoodInterval inst.probs τ ε) (δ1 := δ / 3) (δ2 := 7 * (δ / 21)) (by positivity)
      hRfail (fun R ⟨hpair, hlen, hgood⟩ => by
        rw [List.take_of_length_le hlen]
        have hscan := linearScanTree_fail_le inst hτ0 hτ1 hε'0 hε'lt hε
          (by positivity : 0 < δ / 21) (by linarith : δ / 21 < 1) le_rfl R hpair hgood
        have hlenR : (R.length : ℝ) ≤ 7 := by exact_mod_cast hlen
        nlinarith)
    linarith

private theorem bayesianScreeningSearch_fail_le {n : ℕ} {τ : ℝ}
    (inst : MonotonicNBSInstance n τ) {ε δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (((bayesianScreeningSearchTree inst.hn τ ε δ).run inst.probs).toOuterMeasure
      {j | ¬ IsGoodInterval inst.probs τ ε j}).toReal ≤ δ := by
  dsimp only [bayesianScreeningSearchTree]
  by_cases hn3 : 3 ≤ n
  · simp only [hn3, ↓reduceDIte]
    have hA_gt : (3 / 2 : ℝ) < Real.logb 2 (n : ℝ) :=
      three_halves_lt_logb_three.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (by exact_mod_cast hn3))
    have hA_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    have hD_gt : 1 < Real.logb 2 (1 / δ) := by
      have h2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ < Real.logb 2 (1 / δ) := Real.logb_lt_logb one_lt_two (by norm_num) h2
    have hD_pos : 0 < Real.logb 2 (1 / δ) := by linarith
    set α := min ((Real.logb 2 (1 / δ) / Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3)) (1 / 3)
    have hα_pos : 0 < α := lt_min (Real.rpow_pos_of_pos (div_pos hD_pos hA_pos) _) (by norm_num)
    have hα_le : α ≤ 1 / 3 := min_le_right _ _
    set ε' := (1 - α) * ε
    have hε'0 : 0 < ε' := mul_pos (by linarith) hε0
    have hε'lt : ε' < ε := by dsimp [ε']; nlinarith
    have hε'le : ε' ≤ min τ (1 - τ) / 2 := hε'lt.le.trans hε
    set γ := 1 / (7 * Real.logb 2 (n : ℝ))
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 / 7 := by
      dsimp [γ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    set capLen := Nat.floor (7 * Real.logb 2 (n : ℝ))
    have hcap_eq : Nat.floor (1 / γ) = capLen := by
      dsimp [γ, capLen]; rw [one_div_one_div]
    have hRfail := reductionToGamma_fail_le inst hτ0 hτ1 hε'0 hε'le
      (by positivity : 0 < δ / 3) (by linarith : δ / 3 < 1) hγ0 hγ1
    rw [hcap_eq] at hRfail
    have hbind := run_bind_fail_le inst.probs
      (reductionToGammaTree inst.hn τ ε' (δ / 3) γ)
      (fun R => bssPostStage inst.hn τ ε ε' δ (R.take capLen))
      (fun R => R.Pairwise (· < ·) ∧ R.length ≤ capLen ∧ ∃ x ∈ R, IsGoodInterval inst.probs τ ε' x)
      (IsGoodInterval inst.probs τ ε) (δ1 := δ / 3) (δ2 := 2 * δ / 3) (by positivity)
      hRfail (fun R ⟨hpair, hlen, hgood⟩ => by
        rw [List.take_of_length_le hlen]
        dsimp only [bssPostStage]
        by_cases hR7 : R.length ≤ 7
        · simp only [hR7, ↓reduceDIte]
          have hscan := linearScanTree_fail_le inst hτ0 hτ1 hε'0 hε'lt hε
            (by positivity : 0 < δ / 21) (by linarith : δ / 21 < 1) le_rfl R hpair hgood
          have hlenR : (R.length : ℝ) ≤ 7 := by exact_mod_cast hR7
          nlinarith
        · simp only [hR7, ↓reduceDIte]
          obtain ⟨hP_ge, _, hP_lt, hP_first, hP_last, hP_mem⟩ := padCoins_spec inst.hn hpair
          rw [dite_eq_left hP_ge]
          set P := padCoins inst.hn R
          let idx : Fin P.length → Fin n := fun i => P[i]
          have hmono_idx : Monotone idx := fun a b hab => by
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.1 hP_lt a.1 b.1 a.2 b.2 hlt).le
          have hidx0 : idx ⟨0, by omega⟩ = ⟨0, by omega⟩ := hP_first (by omega)
          have hidxL : idx ⟨P.length - 1, by omega⟩ = ⟨n - 1, by omega⟩ := hP_last (by omega)
          let instSub : MonotonicNBSInstance P.length τ :=
            inst.restrict hP_ge idx hmono_idx hidx0 hidxL
          have hprobs : instSub.probs = inst.probs ∘ idx :=
            MonotonicNBSInstance.restrict_probs inst hP_ge idx hmono_idx hidx0 hidxL
          have hsub_spec := bayesianScreeningSearchBase_spec instSub hτ0 hτ1 hε'0 hε'le
            (by positivity : 0 < δ / 3) (by linarith : δ / 3 < 1)
          have hsub_fail : ((((bayesianScreeningSearchBaseTree hP_ge τ ε' (δ / 3)).reindex idx).run
              inst.probs).toOuterMeasure
              {i | ¬ IsGoodInterval instSub.probs τ ε' i}).toReal ≤ δ / 3 := by
            rw [← toOuterMeasure_run_eq, QueryTree.runWithCount_reindex,
              toOuterMeasure_run_eq (inst.probs ∘ idx) _
                (fun j => ¬ IsGoodInterval instSub.probs τ ε' j), ← hprobs]
            exact hsub_spec.2
          set kFinal := biasTestSamples τ ε ε' (δ / 3)
          have hstep := run_bind_fail_le inst.probs
            ((bayesianScreeningSearchBaseTree hP_ge τ ε' (δ / 3)).reindex idx)
            (fun i =>
              let u := P[i.1]'(by omega)
              let v := P[i.1 + 1]'(by omega)
              if huv : u.1 < v.1 then
                (flipCountTree ⟨u.1 + 1, by omega⟩ kFinal).bind fun heads =>
                  if τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ) then
                    .done ⟨u.1, by omega⟩
                  else
                    .done ⟨v.1 - 1, by omega⟩
              else
                .done ⟨0, by omega⟩)
            (IsGoodInterval instSub.probs τ ε') (IsGoodInterval inst.probs τ ε)
            (δ1 := δ / 3) (δ2 := δ / 3) (by positivity) hsub_fail (fun i hi_good => by
              dsimp only
              have huv : (P[i.1]'(by omega)).1 < (P[i.1 + 1]'(by omega)).1 :=
                List.pairwise_iff_getElem.1 hP_lt i.1 (i.1 + 1) (by omega) (by omega)
                  (Nat.lt_succ_self _)
              rw [dite_eq_left huv]
              set u := P[i.1]'(by omega)
              set v := P[i.1 + 1]'(by omega)
              have hi_iff := (isGoodInterval_iff_of_mono instSub.mono hε'0 i).1 hi_good
              have hpu_lt : (inst.probs u : ℝ) < τ + ε' := by
                simpa only [hprobs, Function.comp_apply, idx, Fin.getElem_fin] using hi_iff.1
              have hpv_gt : τ - ε' < (inst.probs v : ℝ) := by
                simpa only [hprobs, Function.comp_apply, idx, Fin.getElem_fin] using hi_iff.2
              have hu_lt : u.1 < n - 1 := by have := v.2; omega
              have hv_sub : v.1 - 1 < n - 1 := by have := v.2; omega
              have hu_or_v : IsGoodInterval inst.probs τ ε' ⟨u.1, hu_lt⟩ ∨
                  IsGoodInterval inst.probs τ ε' ⟨v.1 - 1, hv_sub⟩ := by
                rcases hgood with ⟨g, hgR, hggood⟩
                have hg_iff := (isGoodInterval_iff_of_mono inst.mono hε'0 g).1 hggood
                have hgP : (⟨g.1, by have := inst.hn; omega⟩ : Fin n) ∈ P := hP_mem g hgR
                obtain ⟨kg, hkg_lt, hkg_eq⟩ := List.getElem_of_mem hgP
                by_cases hkg : kg ≤ i.1
                · left
                  have hgu : g.1 ≤ u.1 := by
                    rcases eq_or_lt_of_le hkg with rfl | hlt
                    · exact le_of_eq (congrArg Fin.val hkg_eq).symm
                    · have hlt' := List.pairwise_iff_getElem.1 hP_lt kg i.1 hkg_lt (by omega) hlt
                      rw [hkg_eq] at hlt'; exact hlt'.le
                  rw [isGoodInterval_iff_of_mono inst.mono hε'0]
                  refine ⟨hpu_lt, lt_of_lt_of_le hg_iff.2 ?_⟩
                  exact inst.mono (Fin.mk_le_mk.2 (Nat.add_le_add_right hgu 1))
                · right
                  have hvg : v.1 ≤ g.1 := by
                    have hi1 : i.1 + 1 ≤ kg := by omega
                    rcases eq_or_lt_of_le hi1 with rfl | hlt
                    · exact le_of_eq (congrArg Fin.val hkg_eq)
                    · have hlt' := List.pairwise_iff_getElem.1 hP_lt (i.1 + 1) kg (by omega) hkg_lt
                        hlt
                      rw [hkg_eq] at hlt'; exact hlt'.le
                  rw [isGoodInterval_iff_of_mono inst.mono hε'0]
                  have hvm1 : (inst.probs ⟨v.1 - 1, by have := v.2; omega⟩ : ℝ) ≤
                      (inst.probs ⟨g.1, by have := inst.hn; omega⟩ : ℝ) :=
                    inst.mono (Fin.mk_le_mk.2 (by omega))
                  have hveq : (⟨v.1 - 1 + 1, by have := v.2; omega⟩ : Fin n) = v :=
                    Fin.ext (by dsimp; omega)
                  exact ⟨lt_of_le_of_lt hvm1 hg_iff.1, by simpa [hveq] using hpv_gt⟩
              -- Now analyze the coin test on `u + 1`
              by_cases hu_good_eps : IsGoodInterval inst.probs τ ε ⟨u.1, hu_lt⟩
              · by_cases hv_good_eps : IsGoodInterval inst.probs τ ε ⟨v.1 - 1, hv_sub⟩
                · -- Both outcomes are `(τ, ε)`-good, so failure probability is `0 ≤ δ / 3`
                  have h0 := run_bind_fail_le inst.probs
                    (flipCountTree ⟨u.1 + 1, by omega⟩ kFinal)
                    (fun heads => if τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ) then
                      .done ⟨u.1, hu_lt⟩ else .done ⟨v.1 - 1, hv_sub⟩)
                    (fun _ => True) (IsGoodInterval inst.probs τ ε) (δ1 := 0) (δ2 := 0) le_rfl
                    (by simp) (fun heads _ => by
                      split_ifs
                      · simp only [QueryTree.run_done]
                        have hzero : (PMF.pure ⟨u.1, hu_lt⟩).toOuterMeasure
                            {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
                          rw [PMF.toOuterMeasure_pure_apply]; simp [hu_good_eps]
                        simp [hzero]
                      · simp only [QueryTree.run_done]
                        have hzero : (PMF.pure ⟨v.1 - 1, hv_sub⟩).toOuterMeasure
                            {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
                          rw [PMF.toOuterMeasure_pure_apply]; simp [hv_good_eps]
                        simp [hzero])
                  linarith
                · -- `v - 1` is not `ε`-good, so `v - 1` is not `ε'`-good, hence `u` IS `ε'`-good!
                  have hu_good' : IsGoodInterval inst.probs τ ε' ⟨u.1, hu_lt⟩ := by
                    rcases hu_or_v with h | h
                    · exact h
                    · exact absurd (h.mono_eps hε'lt.le) hv_good_eps
                  have hpu1_gt : τ - ε' < (inst.probs ⟨u.1 + 1, by omega⟩ : ℝ) :=
                    ((isGoodInterval_iff_of_mono inst.mono hε'0 _).1 hu_good').2
                  have h1 := run_bind_fail_le inst.probs
                    (flipCountTree ⟨u.1 + 1, by omega⟩ kFinal)
                    (fun heads => if τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ) then
                      .done ⟨u.1, hu_lt⟩ else .done ⟨v.1 - 1, hv_sub⟩)
                    (fun heads => τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ))
                    (IsGoodInterval inst.probs τ ε) (δ1 := δ / 3) (δ2 := 0) le_rfl
                    (by
                      have hset : {m : ℕ | ¬ (τ - (ε + ε') / 2 < (m : ℝ) / (kFinal : ℝ))} =
                          {m : ℕ | (m : ℝ) / (kFinal : ℝ) ≤ τ - (ε + ε') / 2} := by ext m; simp
                      rw [hset]
                      exact flipCountTree_lower_tail inst.probs ⟨u.1 + 1, by omega⟩
                        hτ0 hτ1 hε'0 hε'lt hε (by positivity) (by linarith) hpu1_gt le_rfl)
                    (fun heads hheads => by
                      simp only [hheads, ↓reduceIte, QueryTree.run_done]
                      have hzero : (PMF.pure ⟨u.1, hu_lt⟩).toOuterMeasure
                          {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
                        rw [PMF.toOuterMeasure_pure_apply]; simp [hu_good_eps]
                      simp [hzero])
                  linarith
              · -- `u` is not `ε`-good, so `p_{u+1} ≤ τ - ε`, and `v - 1` is `ε'`-good!
                have hv_good' : IsGoodInterval inst.probs τ ε' ⟨v.1 - 1, hv_sub⟩ := by
                  rcases hu_or_v with h | h
                  · exact absurd (h.mono_eps hε'lt.le) hu_good_eps
                  · exact h
                have hv_good_eps : IsGoodInterval inst.probs τ ε ⟨v.1 - 1, hv_sub⟩ :=
                  hv_good'.mono_eps hε'lt.le
                have hpu1_le : (inst.probs ⟨u.1 + 1, by omega⟩ : ℝ) ≤ τ - ε := by
                  by_contra hgt
                  push Not at hgt
                  exact hu_good_eps
                    ((isGoodInterval_iff_of_mono inst.mono hε0 _).2 ⟨by linarith, hgt⟩)
                have h1 := run_bind_fail_le inst.probs
                  (flipCountTree ⟨u.1 + 1, by omega⟩ kFinal)
                  (fun heads => if τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ) then
                    .done ⟨u.1, hu_lt⟩ else .done ⟨v.1 - 1, hv_sub⟩)
                  (fun heads => (heads : ℝ) / (kFinal : ℝ) ≤ τ - (ε + ε') / 2)
                  (IsGoodInterval inst.probs τ ε) (δ1 := δ / 3) (δ2 := 0) le_rfl
                  (by
                    have hset : {m : ℕ | ¬ ((m : ℝ) / (kFinal : ℝ) ≤ τ - (ε + ε') / 2)} =
                        {m : ℕ | τ - (ε + ε') / 2 < (m : ℝ) / (kFinal : ℝ)} := by ext m; simp
                    rw [hset]
                    exact flipCountTree_upper_tail inst.probs ⟨u.1 + 1, by omega⟩
                      hτ0 hτ1 hε'0 hε'lt hε (by positivity) (by linarith) hpu1_le le_rfl)
                  (fun heads hheads => by
                    have hnot : ¬ (τ - (ε + ε') / 2 < (heads : ℝ) / (kFinal : ℝ)) :=
                      not_lt.2 hheads
                    simp only [hnot, ↓reduceIte, QueryTree.run_done]
                    have hzero : (PMF.pure ⟨v.1 - 1, hv_sub⟩).toOuterMeasure
                        {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
                      rw [PMF.toOuterMeasure_pure_apply]; simp [hv_good_eps]
                    simp [hzero])
                linarith)
          linarith)
    linarith
  · -- `n = 2`: unique interval `[0, 1]` has `p_0 ≤ τ < τ + ε` and `p_1 ≥ τ > τ - ε`!
    simp only [hn3, ↓reduceDIte, QueryTree.run_done]
    have hgood0 : IsGoodInterval inst.probs τ ε ⟨0, by have := inst.hn; omega⟩ := by
      rw [isGoodInterval_iff_of_mono inst.mono hε0]
      have h0 : (inst.probs ⟨0, by have := inst.hn; omega⟩ : ℝ) ≤ τ := inst.hlo
      have hn2 : n = 2 := by have := inst.hn; omega
      have h1eq : (⟨0 + 1, by have := inst.hn; omega⟩ : Fin n) =
          ⟨n - 1, by have := inst.hn; omega⟩ := Fin.ext (by dsimp; omega)
      have h1p : τ ≤ (inst.probs ⟨0 + 1, by have := inst.hn; omega⟩ : ℝ) := by
        rw [h1eq]; exact inst.hhi
      constructor <;> linarith
    have hzero : (PMF.pure (⟨0, by have := inst.hn; omega⟩ : Fin (n - 1))).toOuterMeasure
        {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]; simp [hgood0]
    rw [hzero, ENNReal.toReal_zero]
    exact hδ0.le

/-! ### Depth Analysis and Theorem `thm:main` -/

private theorem bayesLearnIters_mono_n {n1 n2 : ℕ} (h12 : n1 ≤ n2) (hn1 : 2 ≤ n1)
    {τ ε δ γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ1 : γ ≤ 1 / 7) :
    bayesLearnIters n1 τ ε δ γ ≤ bayesLearnIters n2 τ ε δ γ := by
  rw [bayesLearnIters_eq, bayesLearnIters_eq]
  refine Nat.ceil_mono ?_
  have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hgpos : 0 < (1 - 6 * γ) * bacCapacity τ ε := mul_pos (by linarith) hcpos
  refine div_le_div_of_nonneg_right ?_ hgpos.le
  have hlog : Real.logb 2 ((n1 - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n2 - 1 : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two
      (by exact_mod_cast (show 0 < n1 - 1 by omega))
      (by exact_mod_cast (show n1 - 1 ≤ n2 - 1 by omega))
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).2 hδ1.le)
  have hsq : Real.sqrt (490 * Real.logb 2 ((n1 - 1 : ℕ) : ℝ) * Real.log (1 / δ)) ≤
      Real.sqrt (490 * Real.logb 2 ((n2 - 1 : ℕ) : ℝ) * Real.log (1 / δ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Shared parameter positivity and scaling bounds for `bayesianScreeningSearchTree` depth. -/
private theorem bss_param_setup {n : ℕ} (hn3 : 3 ≤ n)
    {τ ε δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let A := Real.logb 2 (n : ℝ)
    let D := Real.logb 2 (1 / δ)
    let α := min ((D / A) ^ ((1 : ℝ) / 3)) (1 / 3)
    0 < bacCapacity τ ε ∧ bacCapacity τ ε ≤ 1 ∧ (3 / 2 : ℝ) < A ∧ 1 < D ∧
      0 < α ∧ α ≤ 1 / 3 ∧ (2 / 9 : ℝ) * bacCapacity τ ε ≤ bacCapacity τ ((1 - α) * ε) ∧
      (1 : ℝ) ≤ D / bacCapacity τ ε ∧ Real.log (1 / δ) ≤ D := by
  intro A D α
  have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hcle1 := bacCapacity_le_one hτ0 hτ1 hε0 (by linarith) (by linarith)
  have hA_gt : (3 / 2 : ℝ) < A :=
    three_halves_lt_logb_three.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num)
      (by exact_mod_cast hn3))
  have hD_gt : 1 < D := by
    have h2' : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ < Real.logb 2 (1 / δ) := Real.logb_lt_logb one_lt_two (by norm_num) h2'
  have hA_pos : 0 < A := by linarith
  have hD_pos : 0 < D := by linarith
  have hα_pos : 0 < α := lt_min (Real.rpow_pos_of_pos (div_pos hD_pos hA_pos) _) (by norm_num)
  have hα_le : α ≤ 1 / 3 := min_le_right _ _
  have hc'ge : (2 / 9 : ℝ) * bacCapacity τ ε ≤ bacCapacity τ ((1 - α) * ε) :=
    bacCapacity_scale_ge_two_ninths hτ0 hτ1 hε0 hε (by linarith) (by linarith)
  have h1_le_DC : (1 : ℝ) ≤ D / bacCapacity τ ε := by rw [le_div_iff₀ hcpos]; linarith
  have hlogD : Real.log (1 / δ) ≤ D := by
    have heq : Real.log (1 / δ) = Real.log 2 * D := by
      dsimp [D]; rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    have hl2 : Real.log 2 < 1 := log_two_lt_five_sixths.trans (by norm_num)
    nlinarith
  exact ⟨hcpos, hcle1, hA_gt, hD_gt, hα_pos, hα_le, hc'ge, h1_le_DC, hlogD⟩

private theorem depth_bss_mtop_le {n : ℕ} (hn3 : 3 ≤ n)
    {τ ε δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let A := Real.logb 2 (n : ℝ)
    let D := Real.logb 2 (1 / δ)
    let α := min ((D / A) ^ ((1 : ℝ) / 3)) (1 / 3)
    let ε' := (1 - α) * ε
    let γ := 1 / (7 * A)
    let T := A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)
    (bayesLearnIters n τ ε' (δ / 3) γ : ℝ) ≤ (A + 500 * T + 30000 * D) / bacCapacity τ ε := by
  intro A D α ε' γ T
  obtain ⟨hcpos, _, hA_gt, hD_gt, hα_pos, hα_le, hc'ge, h1_le_DC, hlogD⟩ :=
    bss_param_setup hn3 hτ0 hτ1 hε0 hε hδ0 hδ1
  have hA_pos : 0 < A := by linarith
  have hD_pos : 0 < D := by linarith
  have hγ0 : 0 < γ := by positivity
  have h6γ : 6 * γ ≤ 4 / 7 := by
    dsimp [γ]; rw [show 6 * (1 / (7 * A)) = 6 / (7 * A) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hT_nn : 0 ≤ T := by positivity
  have hlog3 : Real.log (3 / δ) ≤ 3 * D := by
    rw [show (3 : ℝ) / δ = 3 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 3 < 2 :=
      log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
    linarith
  have hA0_le : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ A :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (show 0 < n - 1 by omega))
      (by exact_mod_cast (show n - 1 ≤ n by omega))
  have hA0_nn : 0 ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n - 1 by omega))
  have hLtop_eq : 1 / (δ / 3) = 3 / δ := by ring
  have hLtop_nn : 0 ≤ Real.log (1 / (δ / 3)) := by
    rw [hLtop_eq]; exact Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hdenom_ge : (2 / 21 : ℝ) * bacCapacity τ ε ≤ (1 - 6 * γ) * bacCapacity τ ε' := by nlinarith
  have hdenom_pos : 0 < (1 - 6 * γ) * bacCapacity τ ε' := by linarith
  have hceil : (bayesLearnIters n τ ε' (δ / 3) γ : ℝ) <
      (Real.logb 2 ((n - 1 : ℕ) : ℝ) +
        Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3))) +
        490 * Real.log (1 / (δ / 3))) / ((1 - 6 * γ) * bacCapacity τ ε') + 1 := by
    rw [bayesLearnIters_eq]
    exact Nat.ceil_lt_add_one (by positivity)
  have hsqrt_le : Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3))) ≤
      40 * (T + D) := by
    have h1' : 490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3)) ≤ 1600 * (A * D) := by
      rw [hLtop_eq]; nlinarith
    calc Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3)))
        ≤ Real.sqrt (1600 * (A * D)) := Real.sqrt_le_sqrt h1'
      _ = 40 * Real.sqrt (A * D) := by
          rw [Real.sqrt_mul (by norm_num), show (1600 : ℝ) = 40 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ 40 * (T + D) := mul_le_mul_of_nonneg_left (sqrt_mul_le_rpow_add hA_pos hD_pos)
          (by norm_num)
  have hrem : (Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3))) +
        490 * Real.log (1 / (δ / 3))) / ((1 - 6 * γ) * bacCapacity τ ε') ≤
      (420 * T + 16000 * D) / bacCapacity τ ε := by
    have hnum : Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3))) +
        490 * Real.log (1 / (δ / 3)) ≤ 40 * T + 1510 * D := by
      rw [hLtop_eq]; linarith
    calc _ ≤ (40 * T + 1510 * D) / ((2 / 21 : ℝ) * bacCapacity τ ε) :=
          div_le_div₀ (by positivity) hnum (by positivity) hdenom_ge
      _ = (420 * T + 15855 * D) / bacCapacity τ ε := by ring
      _ ≤ (420 * T + 16000 * D) / bacCapacity τ ε :=
          div_le_div_of_nonneg_right (by linarith) hcpos.le
  have hlead : A / ((1 - 6 * γ) * bacCapacity τ ε') ≤
      (A + 10 * T + 11000 * D) / bacCapacity τ ε := by
    by_cases hα10 : α ≤ 1 / 10
    · have hc'_lin : (1 - 5 * α) * bacCapacity τ ε ≤ bacCapacity τ ε' := by
        have := bacCapacity_scale_ge hτ0 hτ1 hε0 hε (α := 1 - α) (by linarith) (by linarith)
        simpa only [sub_sub_cancel] using this
      have hinv_c : 1 / (1 - 5 * α) ≤ 1 + 10 * α := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hinv_g : 1 / (1 - 6 * γ) ≤ 1 + 2 / A := by
        rw [div_le_iff₀ (by linarith)]
        have h6γA : 6 * γ * A = 6 / 7 := by dsimp [γ]; field_simp [hA_pos.ne']
        have : (1 + 2 / A) * (1 - 6 * γ) = 1 + (2 - 6 * γ * A - 12 * γ) / A := by
          field_simp [hA_pos.ne']; ring
        rw [this]
        have hnum_nn : 0 ≤ 2 - 6 * γ * A - 12 * γ := by linarith
        have : 0 ≤ (2 - 6 * γ * A - 12 * γ) / A := div_nonneg hnum_nn hA_pos.le
        linarith
      have h1m6γ_pos : 0 < 1 - 6 * γ := by linarith
      have h1m5α_pos : 0 < 1 - 5 * α := by linarith
      have hαA_le : α * A ≤ T := by
        have hα_le_r : α ≤ (D / A) ^ ((1 : ℝ) / 3) := min_le_left _ _
        have hA_sp : A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3) = A := by
          rw [← Real.rpow_add hA_pos]; norm_num
        calc α * A ≤ (D / A) ^ ((1 : ℝ) / 3) * A := mul_le_mul_of_nonneg_right hα_le_r hA_pos.le
          _ = D ^ ((1 : ℝ) / 3) / A ^ ((1 : ℝ) / 3) * (A ^ ((1 : ℝ) / 3) * A ^ ((2 : ℝ) / 3)) := by
              rw [Real.div_rpow hD_pos.le hA_pos.le, hA_sp]
          _ = T := by
              have hA13 : 0 < A ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hA_pos _
              dsimp [T]; field_simp [hA13.ne']
      have hprod_le : A / ((1 - 6 * γ) * (1 - 5 * α)) ≤ A + 10 * T + 4 * D := by
        calc A / ((1 - 6 * γ) * (1 - 5 * α))
            = A * (1 / (1 - 6 * γ)) * (1 / (1 - 5 * α)) := by
              field_simp [h1m6γ_pos.ne', h1m5α_pos.ne']
          _ ≤ A * (1 + 2 / A) * (1 + 10 * α) := by
              have h1' : A * (1 / (1 - 6 * γ)) ≤ A * (1 + 2 / A) :=
                mul_le_mul_of_nonneg_left hinv_g hA_pos.le
              exact mul_le_mul h1' hinv_c (by positivity) (by positivity)
          _ = A + 2 + 10 * (α * A) + 20 * α := by field_simp [hA_pos.ne']; ring
          _ ≤ A + 10 * T + 4 * D := by linarith
      have hden_lin : (1 - 6 * γ) * ((1 - 5 * α) * bacCapacity τ ε) ≤
          (1 - 6 * γ) * bacCapacity τ ε' :=
        mul_le_mul_of_nonneg_left hc'_lin (by linarith)
      calc A / ((1 - 6 * γ) * bacCapacity τ ε')
          ≤ A / ((1 - 6 * γ) * ((1 - 5 * α) * bacCapacity τ ε)) :=
            div_le_div_of_nonneg_left hA_pos.le (by positivity) hden_lin
        _ = (A / ((1 - 6 * γ) * (1 - 5 * α))) / bacCapacity τ ε := by
            field_simp [h1m6γ_pos.ne', h1m5α_pos.ne', hcpos.ne']
        _ ≤ (A + 10 * T + 4 * D) / bacCapacity τ ε :=
            div_le_div_of_nonneg_right hprod_le hcpos.le
        _ ≤ (A + 10 * T + 11000 * D) / bacCapacity τ ε :=
            div_le_div_of_nonneg_right (by linarith) hcpos.le
    · push Not at hα10
      have hr_gt : (1 / 10 : ℝ) < (D / A) ^ ((1 : ℝ) / 3) :=
        lt_of_lt_of_le hα10 (min_le_left _ _)
      have hDA_gt : (1 / 1000 : ℝ) < D / A := by
        have hpow : ((1 / 10 : ℝ) ^ (3 : ℕ)) < (((D / A) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) :=
          pow_lt_pow_left₀ hr_gt (by norm_num) (by norm_num)
        rw [← Real.rpow_natCast ((D / A) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul (div_pos hD_pos hA_pos).le] at hpow
        norm_num at hpow
        exact hpow
      have hA_lt : A < 1000 * D := by
        have := (lt_div_iff₀ hA_pos).1 hDA_gt; linarith
      calc A / ((1 - 6 * γ) * bacCapacity τ ε')
          ≤ (1000 * D) / ((2 / 21 : ℝ) * bacCapacity τ ε) :=
            div_le_div₀ (by positivity) hA_lt.le (by positivity) hdenom_ge
        _ = (10500 * D) / bacCapacity τ ε := by ring
        _ ≤ (A + 10 * T + 11000 * D) / bacCapacity τ ε :=
            div_le_div_of_nonneg_right (by linarith) hcpos.le
  have hdiv_split : (Real.logb 2 ((n - 1 : ℕ) : ℝ) +
        Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3))) +
        490 * Real.log (1 / (δ / 3))) / ((1 - 6 * γ) * bacCapacity τ ε') ≤
      A / ((1 - 6 * γ) * bacCapacity τ ε') +
        (Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 3))) +
          490 * Real.log (1 / (δ / 3))) / ((1 - 6 * γ) * bacCapacity τ ε') := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
  have hadd : (A + 10 * T + 11000 * D) / bacCapacity τ ε +
      (420 * T + 16000 * D) / bacCapacity τ ε + D / bacCapacity τ ε =
      (A + 430 * T + 27001 * D) / bacCapacity τ ε := by ring
  have hfin_le : (A + 430 * T + 27001 * D) / bacCapacity τ ε ≤
      (A + 500 * T + 30000 * D) / bacCapacity τ ε :=
    div_le_div_of_nonneg_right (by linarith) hcpos.le
  linarith

private theorem depth_bss_mbase_le {n : ℕ} (hn3 : 3 ≤ n)
    {τ ε δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let A := Real.logb 2 (n : ℝ)
    let D := Real.logb 2 (1 / δ)
    let α := min ((D / A) ^ ((1 : ℝ) / 3)) (1 / 3)
    let ε' := (1 - α) * ε
    let mMax := Nat.floor (7 * A) + 2
    let T := A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)
    (bayesLearnIters mMax τ ((2 / 3) * ε') (δ / 9) (1 / 7) : ℝ) ≤
      (220000 * T + 600000 * D) / bacCapacity τ ε := by
  intro A D α ε' mMax T
  obtain ⟨hcpos, _, hA_gt, hD_gt, hα_pos, hα_le, hc'ge, h1_le_DC, hlogD⟩ :=
    bss_param_setup hn3 hτ0 hτ1 hε0 hε hδ0 hδ1
  have hA_pos : 0 < A := by linarith
  have hD_pos : 0 < D := by linarith
  have hA_ge1 : 1 ≤ A := by linarith
  have hε'0 : 0 < ε' := mul_pos (by linarith) hε0
  have hε'le : ε' ≤ min τ (1 - τ) / 2 := (by dsimp [ε']; nlinarith : ε' < ε).le.trans hε
  have hc''ge : (4 / 81 : ℝ) * bacCapacity τ ε ≤ bacCapacity τ ((2 / 3) * ε') := by
    have h1' := bacCapacity_scale_ge_two_ninths hτ0 hτ1 hε'0 hε'le (α := 2 / 3) le_rfl (by norm_num)
    linarith
  have hden_ge : (4 / 567 : ℝ) * bacCapacity τ ε ≤
      (1 - 6 * (1 / 7 : ℝ)) * bacCapacity τ ((2 / 3) * ε') := by linarith
  set capLen := Nat.floor (7 * A)
  have hT_nn : 0 ≤ T := by positivity
  have hlog9 : Real.log (9 / δ) ≤ 5 * D := by
    rw [show (9 : ℝ) / δ = 9 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h9 : Real.log 9 < 4 :=
      log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (9 : ℝ) < 2 ^ 4)
    linarith
  have hm1_le : ((mMax - 1 : ℕ) : ℝ) ≤ 8 * A := by
    have hcap_le_7A : (capLen : ℝ) ≤ 7 * A := Nat.floor_le (by positivity)
    have : mMax - 1 = capLen + 1 := by omega
    rw [this]; push_cast; linarith
  have hB_le : Real.logb 2 ((mMax - 1 : ℕ) : ℝ) ≤ 3 * T + 3 * D := by
    have hpos1 : (0 : ℝ) < ((mMax - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < mMax - 1 by omega)
    have h1' : Real.logb 2 ((mMax - 1 : ℕ) : ℝ) ≤ Real.logb 2 (8 * A) :=
      Real.logb_le_logb_of_le one_lt_two hpos1 hm1_le
    have h8 : Real.logb 2 (8 * A) = 3 + Real.logb 2 A := by
      rw [Real.logb_mul (by norm_num) hA_pos.ne',
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    have hlogA : Real.logb 2 A ≤ 3 * A ^ ((2 : ℝ) / 3) := logb_le_three_mul_rpow hA_ge1
    have hD13 : (1 : ℝ) ≤ D ^ ((1 : ℝ) / 3) := Real.one_le_rpow hD_gt.le (by norm_num)
    have hA23_le : A ^ ((2 : ℝ) / 3) ≤ T := by
      dsimp [T]; nlinarith [Real.rpow_nonneg hA_pos.le ((2 : ℝ) / 3)]
    linarith
  have hB_nn : 0 ≤ Real.logb 2 ((mMax - 1 : ℕ) : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ mMax - 1 by omega))
  have hL9_eq : 1 / (δ / 9) = 9 / δ := by ring
  have hL9_nn : 0 ≤ Real.log (1 / (δ / 9)) := by
    rw [hL9_eq]; exact Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hceil : (bayesLearnIters mMax τ ((2 / 3) * ε') (δ / 9) (1 / 7) : ℝ) <
      (Real.logb 2 ((mMax - 1 : ℕ) : ℝ) +
        Real.sqrt (490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 9))) +
        490 * Real.log (1 / (δ / 9))) /
          ((1 - 6 * (1 / 7 : ℝ)) * bacCapacity τ ((2 / 3) * ε')) + 1 := by
    rw [bayesLearnIters_eq]
    have hdp : 0 < (1 - 6 * (1 / 7 : ℝ)) * bacCapacity τ ((2 / 3) * ε') := by linarith
    exact Nat.ceil_lt_add_one (by positivity)
  have hsq_amgm :
      Real.sqrt (490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 9))) ≤
        490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) + Real.log (1 / (δ / 9)) := by
    have hsq : 490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 9)) ≤
        (490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) + Real.log (1 / (δ / 9))) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hnum_le : Real.logb 2 ((mMax - 1 : ℕ) : ℝ) +
        Real.sqrt (490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 9))) +
        490 * Real.log (1 / (δ / 9)) ≤ 1473 * T + 3928 * D := by
    rw [hL9_eq] at hsq_amgm ⊢; linarith
  have hquot : (Real.logb 2 ((mMax - 1 : ℕ) : ℝ) +
        Real.sqrt (490 * Real.logb 2 ((mMax - 1 : ℕ) : ℝ) * Real.log (1 / (δ / 9))) +
        490 * Real.log (1 / (δ / 9))) /
          ((1 - 6 * (1 / 7 : ℝ)) * bacCapacity τ ((2 / 3) * ε')) ≤
      (1473 * T + 3928 * D) / ((4 / 567 : ℝ) * bacCapacity τ ε) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have heq : (1473 * T + 3928 * D) / ((4 / 567 : ℝ) * bacCapacity τ ε) +
      D / bacCapacity τ ε = (208797.75 * T + 556795 * D) / bacCapacity τ ε := by ring
  have hfin : (208797.75 * T + 556795 * D) / bacCapacity τ ε ≤
      (220000 * T + 600000 * D) / bacCapacity τ ε :=
    div_le_div_of_nonneg_right (by linarith) hcpos.le
  linarith

private theorem depth_bss_tests_le {n : ℕ} (hn3 : 3 ≤ n)
    {τ ε δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let A := Real.logb 2 (n : ℝ)
    let D := Real.logb 2 (1 / δ)
    let α := min ((D / A) ^ ((1 : ℝ) / 3)) (1 / 3)
    let ε' := (1 - α) * ε
    let T := A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)
    ((7 * biasTestSamples τ ε ε' (δ / 21) : ℕ) : ℝ) +
      ((7 * biasTestSamples τ ε' ((2 / 3) * ε') (δ / 63) : ℕ) : ℝ) +
      ((biasTestSamples τ ε ε' (δ / 3) : ℕ) : ℝ) ≤
      (1500 * T + 79000 * D) / bacCapacity τ ε := by
  intro A D α ε' T
  obtain ⟨hcpos, _, hA_gt, hD_gt, hα_pos, hα_le, hc'ge, h1_le_DC, hlogD⟩ :=
    bss_param_setup hn3 hτ0 hτ1 hε0 hε hδ0 hδ1
  have hA_pos : 0 < A := by linarith
  have hD_pos : 0 < D := by linarith
  have hε'0 : 0 < ε' := mul_pos (by linarith) hε0
  have hε'lt : ε' < ε := by dsimp [ε']; nlinarith
  have hε'le : ε' ≤ min τ (1 - τ) / 2 := hε'lt.le.trans hε
  have hT_nn : 0 ≤ T := by positivity
  have hlog3 : Real.log (3 / δ) ≤ 3 * D := by
    rw [show (3 : ℝ) / δ = 3 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 3 < 2 :=
      log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)
    linarith
  have hlog21 : Real.log (21 / δ) ≤ 6 * D := by
    rw [show (21 : ℝ) / δ = 21 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h21 : Real.log 21 < 5 :=
      log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (21 : ℝ) < 2 ^ 5)
    linarith
  have hlog63 : Real.log (63 / δ) ≤ 7 * D := by
    rw [show (63 : ℝ) / δ = 63 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h63 : Real.log 63 < 6 :=
      log_lt_nat_of_lt_two_pow (by norm_num) (by norm_num : (63 : ℝ) < 2 ^ 6)
    linarith
  have heps_ratio : ε / (ε - ε') = 1 / α := by
    dsimp [ε']; field_simp [hε0.ne', hα_pos.ne']; ring
  have hKscan : ((7 * biasTestSamples τ ε ε' (δ / 21) : ℕ) : ℝ) ≤
      (1400 * T + 13000 * D) / bacCapacity τ ε := by
    have hb := biasTestSamples_le hτ0 hτ1 hε0 hε'lt hε
      (by positivity : 0 < δ / 21) (by linarith : δ / 21 < 1)
    rw [heps_ratio, show 1 / (δ / 21) = 21 / δ by ring] at hb
    have h1' : (1 / α) ^ 2 * Real.log (21 / δ) ≤ 6 * (T + 9 * D) := by
      have h2' := inv_alpha_sq_mul_le hA_pos hD_pos
      have hmul : (1 / α) ^ 2 * Real.log (21 / δ) ≤ (1 / α) ^ 2 * (6 * D) :=
        mul_le_mul_of_nonneg_left hlog21 (sq_nonneg _)
      linarith
    have h3 : (biasTestSamples τ ε ε' (δ / 21) : ℝ) ≤
        (D + 32 * (6 * (T + 9 * D))) / bacCapacity τ ε := by
      have hdiv : 32 * (1 / α) ^ 2 * Real.log (21 / δ) / bacCapacity τ ε ≤
          32 * (6 * (T + 9 * D)) / bacCapacity τ ε :=
        div_le_div_of_nonneg_right (by linarith) hcpos.le
      rw [add_div]; linarith
    have h4 : ((7 * biasTestSamples τ ε ε' (δ / 21) : ℕ) : ℝ) =
        7 * (biasTestSamples τ ε ε' (δ / 21) : ℝ) := by push_cast; ring
    have h5 : 7 * ((D + 32 * (6 * (T + 9 * D))) / bacCapacity τ ε) =
        (1344 * T + 12103 * D) / bacCapacity τ ε := by ring
    have h6 : (1344 * T + 12103 * D) / bacCapacity τ ε ≤
        (1400 * T + 13000 * D) / bacCapacity τ ε :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    linarith
  have hKfin : ((biasTestSamples τ ε ε' (δ / 3) : ℕ) : ℝ) ≤
      (100 * T + 1000 * D) / bacCapacity τ ε := by
    have hb := biasTestSamples_le hτ0 hτ1 hε0 hε'lt hε
      (by positivity : 0 < δ / 3) (by linarith : δ / 3 < 1)
    rw [heps_ratio, show 1 / (δ / 3) = 3 / δ by ring] at hb
    have h1' : (1 / α) ^ 2 * Real.log (3 / δ) ≤ 3 * (T + 9 * D) := by
      have h2' := inv_alpha_sq_mul_le hA_pos hD_pos
      have hmul : (1 / α) ^ 2 * Real.log (3 / δ) ≤ (1 / α) ^ 2 * (3 * D) :=
        mul_le_mul_of_nonneg_left hlog3 (sq_nonneg _)
      linarith
    have hdiv : 32 * (1 / α) ^ 2 * Real.log (3 / δ) / bacCapacity τ ε ≤
        32 * (3 * (T + 9 * D)) / bacCapacity τ ε :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    have h5 : D / bacCapacity τ ε + 32 * (3 * (T + 9 * D)) / bacCapacity τ ε =
        (96 * T + 865 * D) / bacCapacity τ ε := by ring
    have h6 : (96 * T + 865 * D) / bacCapacity τ ε ≤ (100 * T + 1000 * D) / bacCapacity τ ε :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    linarith
  have hKbase : ((7 * biasTestSamples τ ε' ((2 / 3) * ε') (δ / 63) : ℕ) : ℝ) ≤
      (65000 * D) / bacCapacity τ ε := by
    have hb := biasTestSamples_le hτ0 hτ1 hε'0 (show (2 / 3) * ε' < ε' by linarith) hε'le
      (by positivity : 0 < δ / 63) (by linarith : δ / 63 < 1)
    rw [show ε' / (ε' - 2 / 3 * ε') = 3 by field_simp [hε'0.ne']; ring,
      show 1 / (δ / 63) = 63 / δ by ring] at hb
    have hdiv : 32 * (3 : ℝ) ^ 2 * Real.log (63 / δ) / bacCapacity τ ε' ≤
        (32 * 9 * (7 * D)) / ((2 / 9 : ℝ) * bacCapacity τ ε) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) hc'ge
    have h4 : ((7 * biasTestSamples τ ε' ((2 / 3) * ε') (δ / 63) : ℕ) : ℝ) =
        7 * (biasTestSamples τ ε' ((2 / 3) * ε') (δ / 63) : ℝ) := by push_cast; ring
    have h5 : 7 * (D / bacCapacity τ ε +
        (32 * 9 * (7 * D)) / ((2 / 9 : ℝ) * bacCapacity τ ε)) =
        (63511 * D) / bacCapacity τ ε := by ring
    have h6 : (63511 * D) / bacCapacity τ ε ≤ (65000 * D) / bacCapacity τ ε :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    linarith
  have hsum : (1400 * T + 13000 * D) / bacCapacity τ ε +
      (65000 * D) / bacCapacity τ ε +
      (100 * T + 1000 * D) / bacCapacity τ ε =
      (1500 * T + 79000 * D) / bacCapacity τ ε := by ring
  linarith

private theorem bayesianScreeningSearch_depth_le {n : ℕ} (hn : 2 ≤ n)
    {τ ε δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((bayesianScreeningSearchTree hn τ ε δ).depth : ℝ) ≤
      (Real.logb 2 (n : ℝ) +
        1000000 * ((Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) *
          (Real.logb 2 (1 / δ)) ^ ((1 : ℝ) / 3) + Real.logb 2 (1 / δ))) /
        bacCapacity τ ε := by
  have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
  set A : ℝ := Real.logb 2 (n : ℝ)
  set D : ℝ := Real.logb 2 (1 / δ)
  have hD_gt : 1 < D := by
    have h2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ < Real.logb 2 (1 / δ) := Real.logb_lt_logb one_lt_two (by norm_num) h2
  have hA_ge1 : 1 ≤ A := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hn)
  dsimp only [bayesianScreeningSearchTree]
  by_cases hn3 : 3 ≤ n
  · simp only [hn3, ↓reduceDIte]
    have hA_gt : (3 / 2 : ℝ) < A :=
      three_halves_lt_logb_three.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (by exact_mod_cast hn3))
    have hA_pos : 0 < A := by linarith
    have hD_pos : 0 < D := by linarith
    set α := min ((D / A) ^ ((1 : ℝ) / 3)) (1 / 3)
    have hα_pos : 0 < α := lt_min (Real.rpow_pos_of_pos (div_pos hD_pos hA_pos) _) (by norm_num)
    have hα_le : α ≤ 1 / 3 := min_le_right _ _
    set ε' := (1 - α) * ε
    have hε'0 : 0 < ε' := mul_pos (by linarith) hε0
    have hε'le : ε' ≤ min τ (1 - τ) / 2 := (by dsimp [ε']; nlinarith : ε' < ε).le.trans hε
    set γ := 1 / (7 * A)
    set capLen := Nat.floor (7 * A)
    set mMax := capLen + 2
    set Mtop := bayesLearnIters n τ ε' (δ / 3) γ
    set Kscan := 7 * biasTestSamples τ ε ε' (δ / 21)
    set Mbase := bayesLearnIters mMax τ ((2 / 3) * ε') (δ / 9) (1 / 7)
    set Kbase := 7 * biasTestSamples τ ε' ((2 / 3) * ε') (δ / 63)
    set Kfin := biasTestSamples τ ε ε' (δ / 3)
    have hdepth_nat : ((reductionToGammaTree hn τ ε' (δ / 3) γ).bind fun R =>
          bssPostStage hn τ ε ε' δ (R.take capLen)).depth ≤
        Mtop + (Kscan + Mbase + Kbase + Kfin) := by
      have hb := QueryTree.depth_bind_le (reductionToGammaTree hn τ ε' (δ / 3) γ)
        (fun R => bssPostStage hn τ ε ε' δ (R.take capLen))
        (B := Kscan + Mbase + Kbase + Kfin) (fun R => by
          dsimp only [bssPostStage]
          set R' := R.take capLen
          by_cases hR7 : R'.length ≤ 7
          · simp only [hR7, ↓reduceDIte]
            have h1 := (depth_linearScanTree_le hn (τ - (ε + ε') / 2)
              (biasTestSamples τ ε ε' (δ / 21)) R').trans (Nat.mul_le_mul_right _ hR7)
            omega
          · simp only [hR7, ↓reduceDIte]
            by_cases hP : 2 ≤ (padCoins hn R').length
            · rw [dite_eq_left hP]
              set P := padCoins hn R'
              have hP_le : P.length ≤ mMax := by
                have h1 : P.length ≤ R'.length + 2 := padCoins_length_le_add_two hn R'
                have h2 : R'.length ≤ capLen := List.length_take_le capLen R
                omega
              have hsub_depth : (bayesianScreeningSearchBaseTree hP τ ε' (δ / 3)).depth ≤
                  Mbase + Kbase := by
                dsimp only [bayesianScreeningSearchBaseTree]
                have h1 := QueryTree.depth_bind_le
                  (reductionToGammaTree hP τ ((2 / 3) * ε') (δ / 3 / 3) (1 / 7))
                  (fun R0 => linearScanTree hP (τ - (ε' + (2 / 3) * ε') / 2)
                    (biasTestSamples τ ε' ((2 / 3) * ε') (δ / 3 / 21)) (R0.take 7))
                  (B := Kbase) (fun R0 => by
                    rw [show δ / 3 / 21 = δ / 63 by ring]
                    exact (depth_linearScanTree_le hP (τ - (ε' + (2 / 3) * ε') / 2)
                      (biasTestSamples τ ε' ((2 / 3) * ε') (δ / 63)) (R0.take 7)).trans
                      (Nat.mul_le_mul_right _ (List.length_take_le 7 R0)))
                rw [depth_reductionToGammaTree] at h1
                have hmono : bayesLearnIters P.length τ ((2 / 3) * ε') (δ / 3 / 3) (1 / 7) ≤
                    Mbase := by
                  rw [show δ / 3 / 3 = δ / 9 by ring]
                  exact bayesLearnIters_mono_n hP_le hP hτ0 hτ1
                    (show 0 < (2 / 3) * ε' by positivity)
                    ((show (2 / 3) * ε' ≤ ε' by linarith).trans hε'le)
                    (show 0 < δ / 9 by positivity) (by linarith) le_rfl
                exact h1.trans (Nat.add_le_add_right hmono _)
              refine (QueryTree.depth_bind_le _ _ (B := Kfin) fun i => ?_).trans ?_
              · split_ifs
                · refine (QueryTree.depth_bind_le _ _ (B := 0)
                    (fun _ => by split_ifs <;> simp)).trans ?_
                  rw [depth_flipCountTree]; omega
                · simp
              · rw [QueryTree.depth_reindex]; omega
            · rw [dite_eq_right hP, QueryTree.depth_done]; omega)
      rw [depth_reductionToGammaTree] at hb
      exact hb
    set T : ℝ := A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)
    have hT_nn : 0 ≤ T := by positivity
    have hMtop := depth_bss_mtop_le hn3 hτ0 hτ1 hε0 hε hδ0 hδ1
    have hMbase := depth_bss_mbase_le hn3 hτ0 hτ1 hε0 hε hδ0 hδ1
    have hTests := depth_bss_tests_le hn3 hτ0 hτ1 hε0 hε hδ0 hδ1
    have hcast : (((reductionToGammaTree hn τ ε' (δ / 3) γ).bind fun R =>
          bssPostStage hn τ ε ε' δ (R.take capLen)).depth : ℝ) ≤
        (Mtop : ℝ) + (Kscan : ℝ) + (Mbase : ℝ) + (Kbase : ℝ) + (Kfin : ℝ) := by
      have hcast' : ((_ : ℕ) : ℝ) ≤ ((Mtop + (Kscan + Mbase + Kbase + Kfin) : ℕ) : ℝ) :=
        Nat.cast_le.2 hdepth_nat
      push_cast at hcast'
      linarith
    have hsum_eq : (A + 500 * T + 30000 * D) / bacCapacity τ ε +
        (220000 * T + 600000 * D) / bacCapacity τ ε +
        (1500 * T + 79000 * D) / bacCapacity τ ε =
        (A + 222000 * T + 709000 * D) / bacCapacity τ ε := by ring
    have hfinal : (A + 222000 * T + 709000 * D) / bacCapacity τ ε ≤
        (A + 1000000 * (T + D)) / bacCapacity τ ε :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    dsimp only at hMtop hMbase hTests
    linarith
  · -- `n = 2`: depth is `0 ≤ RHS`
    simp only [hn3, ↓reduceDIte, QueryTree.depth_done, Nat.cast_zero]
    have hpos_num : 0 ≤ A + 1000000 * (A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) + D) := by
      have : 0 ≤ A ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by positivity
      linarith
    exact div_nonneg hpos_num hcpos.le

/-- **Theorem `thm:main`** (Upper bound, Section 1 & Section 4):
There is an explicit universal constant `C₀ > 0` (independent of `τ, ε, δ, n`) such that for every
`0 < τ < 1`, `0 < ε ≤ min(τ, 1 - τ) / 2`, `0 < δ < 1 / 2`, and every `MonotonicNBSInstance`,
`BayesianScreeningSearch` uses at most
`(lg n + C₀ (lg^{2/3} n · lg^{1/3}(1 / δ) + lg(1 / δ))) / C_{τ, ε}` queries in the worst case and
succeeds with probability at least `1 - δ`. -/
theorem bayesianScreeningSearch_main :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ) {ε δ : ℝ},
        0 < τ → τ < 1 → 0 < ε → ε ≤ min τ (1 - τ) / 2 → 0 < δ → δ < 1 / 2 →
        ((bayesianScreeningSearchTree inst.hn τ ε δ).depth : ℝ) ≤
          (Real.logb 2 (n : ℝ) +
            C₀ * ((Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) *
              (Real.logb 2 (1 / δ)) ^ ((1 : ℝ) / 3) + Real.logb 2 (1 / δ))) /
            bacCapacity τ ε ∧
        1 - δ ≤ (RandQueryAlg.ofTree
          (bayesianScreeningSearchTree inst.hn τ ε δ)).successProb inst.probs τ ε := by
  refine ⟨1000000, by norm_num, fun {n τ} inst {ε δ} hτ0 hτ1 hε0 hε hδ0 hδ1 => ⟨?_, ?_⟩⟩
  · exact bayesianScreeningSearch_depth_le inst.hn hτ0 hτ1 hε0 hε hδ0 hδ1
  · have hfail := bayesianScreeningSearch_fail_le inst hτ0 hτ1 hε0 hε hδ0 hδ1
    rw [RandQueryAlg.successProb_eq, RandQueryAlg.runWithCount_ofTree, toOuterMeasure_run_eq]
    have hcompl := toOuterMeasure_toReal_add_compl
      ((bayesianScreeningSearchTree inst.hn τ ε δ).run inst.probs)
      {j | IsGoodInterval inst.probs τ ε j}
    have hset : ({j : Fin (n - 1) | IsGoodInterval inst.probs τ ε j})ᶜ =
        {j | ¬ IsGoodInterval inst.probs τ ε j} := rfl
    rw [hset] at hcompl
    linarith

/-! ### Corollary `cor:expect` (Expected Query Complexity) -/

/-- **Corollary `cor:expect`** (Upper bound: expected queries, Section 1 & Section 4):
There is an explicit universal constant `C₁ > 0` such that under the hypotheses of Theorem
`thm:main`, `SillyBayesianScreeningSearch` uses at most
`((1 - δ) / C_{τ, ε}) (lg n + C₁ (lg^{2/3} n · lg^{1/3}(lg n / δ) + lg(1 / δ)))` queries in
expectation and succeeds with probability at least `1 - δ` on every `MonotonicNBSInstance`. -/
theorem sillyBayesianScreeningSearch_expected_queries :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ) {ε δ : ℝ},
        0 < τ → τ < 1 → 0 < ε → ε ≤ min τ (1 - τ) / 2 → 0 < δ → δ < 1 / 2 →
        (sillyBayesianScreeningSearch inst.hn τ ε δ).expectedQueries inst.probs ≤
          (1 - δ) / bacCapacity τ ε *
            (Real.logb 2 (n : ℝ) +
              C₁ * ((Real.logb 2 (n : ℝ)) ^ ((2 : ℝ) / 3) *
                (Real.logb 2 (Real.logb 2 (n : ℝ) / δ)) ^ ((1 : ℝ) / 3) +
                Real.logb 2 (1 / δ))) ∧
        1 - δ ≤ (sillyBayesianScreeningSearch inst.hn τ ε δ).successProb inst.probs τ ε := by
  obtain ⟨C₀, hC₀, hmain⟩ := bayesianScreeningSearch_main
  refine ⟨8 * C₀ + 2, by positivity, fun {n τ} inst {ε δ} hτ0 hτ1 hε0 hε hδ0 hδ1 => ?_⟩
  have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
  set A : ℝ := Real.logb 2 (n : ℝ)
  set D : ℝ := Real.logb 2 (1 / δ)
  have hA_ge1 : 1 ≤ A := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast inst.hn)
  have hD_gt : 1 < D := by
    have h2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ < Real.logb 2 (1 / δ) := Real.logb_lt_logb one_lt_two (by norm_num) h2
  dsimp only [sillyBayesianScreeningSearch]
  by_cases hn3 : 3 ≤ n
  · simp only [hn3, ↓reduceDIte]
    have hA_gt : (3 / 2 : ℝ) < A :=
      three_halves_lt_logb_three.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (by exact_mod_cast hn3))
    have hA_pos : 0 < A := by linarith
    set δ' : ℝ := δ / A
    have hδ'0 : 0 < δ' := div_pos hδ0 hA_pos
    have hδ'_lt : δ' < δ := by dsimp [δ']; rw [div_lt_iff₀ hA_pos]; nlinarith
    have hδ'1 : δ' < 1 / 2 := hδ'_lt.trans hδ1
    set pSkip : ℝ := δ - δ'
    have hpSkip0 : 0 ≤ pSkip := by dsimp [pSkip]; linarith
    have hpSkip1 : pSkip ≤ 1 := by dsimp [pSkip]; linarith
    set qSkip : I := ⟨min 1 (max 0 pSkip), by constructor <;> simp⟩
    have hq_val : (qSkip : ℝ) = pSkip := by
      dsimp only [qSkip]; rw [max_eq_right hpSkip0, min_eq_right hpSkip1]
    obtain ⟨hdepth, hsucc⟩ := hmain inst hτ0 hτ1 hε0 hε hδ'0 hδ'1
    constructor
    · -- Expected query bound
      have hexp_mix := RandQueryAlg.expectedQueries_mix qSkip
        (@RandQueryAlg.uniformDone n (n - 1) ⟨by omega⟩)
        (RandQueryAlg.ofTree (bayesianScreeningSearchTree inst.hn τ ε δ')) inst.probs
      have hexp0 : (@RandQueryAlg.uniformDone n (n - 1) ⟨by omega⟩).expectedQueries inst.probs =
        0 :=
        @RandQueryAlg.expectedQueries_uniformDone n (n - 1) ⟨by omega⟩ inst.probs
      have hexp1 : (RandQueryAlg.ofTree
          (bayesianScreeningSearchTree inst.hn τ ε δ')).expectedQueries inst.probs ≤
          ((bayesianScreeningSearchTree inst.hn τ ε δ').depth : ℝ) := by
        simpa [RandQueryAlg.maxDepth_ofTree] using RandQueryAlg.expectedQueries_le_maxDepth
          (RandQueryAlg.ofTree (bayesianScreeningSearchTree inst.hn τ ε δ')) inst.probs
      rw [hexp_mix, hexp0, mul_zero, zero_add, hq_val]
      have h1mp : 0 ≤ 1 - pSkip := by dsimp [pSkip]; linarith
      have hbound1 : (1 - pSkip) * (RandQueryAlg.ofTree
          (bayesianScreeningSearchTree inst.hn τ ε δ')).expectedQueries inst.probs ≤
          (1 - pSkip) * ((A + C₀ * (A ^ ((2 : ℝ) / 3) * (Real.logb 2 (1 / δ')) ^ ((1 : ℝ) / 3) +
            Real.logb 2 (1 / δ'))) / bacCapacity τ ε) :=
        mul_le_mul_of_nonneg_left (hexp1.trans hdepth) h1mp
      refine hbound1.trans ?_
      have hinvδ' : 1 / δ' = A / δ := by dsimp [δ']; field_simp [hA_pos.ne', hδ0.ne']
      rw [hinvδ']
      set D' : ℝ := Real.logb 2 (A / δ)
      have hD'_eq : D' = Real.logb 2 A + D := by
        dsimp [D', D]
        rw [show A / δ = A * (1 / δ) by ring, Real.logb_mul hA_pos.ne' (by positivity)]
      have hD'_ge : D ≤ D' := by
        rw [hD'_eq]; linarith [Real.logb_nonneg one_lt_two hA_ge1]
      have hD'13_ge : 1 ≤ D' ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hlogA_le : Real.logb 2 A ≤ 3 * A ^ ((2 : ℝ) / 3) := logb_le_three_mul_rpow hA_ge1
      have hD'_le : D' ≤ 3 * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3)) + D := by
        have hA23_nn : 0 ≤ A ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hA_pos.le _
        have h1 : Real.logb 2 A ≤ 3 * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3)) := by nlinarith
        linarith
      have h1mp_eq : 1 - pSkip = (1 - δ) + δ / A := by dsimp [pSkip, δ']; ring
      have h1md_ge : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
      have h1mp_le2 : 1 - pSkip ≤ 2 * (1 - δ) := by
        rw [h1mp_eq]
        have : δ / A ≤ δ := by rw [div_le_iff₀ hA_pos]; nlinarith
        linarith
      have hlead_mul : (1 - pSkip) * A ≤ (1 - δ) * (A + 2 * D) := by
        rw [h1mp_eq]
        have : ((1 - δ) + δ / A) * A = (1 - δ) * A + δ := by field_simp [hA_pos.ne']
        rw [this]
        nlinarith
      have htail_nn : 0 ≤ A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D' := by
        have : 0 ≤ A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) := by positivity
        linarith
      have htail_mul : (1 - pSkip) * (C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D')) ≤
          (1 - δ) * (8 * C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D)) := by
        have h1 : A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D' ≤
            4 * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D) := by linarith
        calc (1 - pSkip) * (C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D'))
            ≤ (2 * (1 - δ)) * (C₀ * (4 * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D))) :=
              mul_le_mul h1mp_le2 (mul_le_mul_of_nonneg_left h1 hC₀.le) (by positivity)
                (by linarith)
          _ = (1 - δ) * (8 * C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D)) := by ring
      have hcomb : (1 - pSkip) * (A + C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D')) ≤
          (1 - δ) * (A + (8 * C₀ + 2) * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D)) := by
        have hnn : 0 ≤ A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) := by positivity
        nlinarith
      calc (1 - pSkip) * ((A + C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D')) /
            bacCapacity τ ε)
          = ((1 - pSkip) * (A + C₀ * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D'))) /
              bacCapacity τ ε := by ring
        _ ≤ ((1 - δ) * (A + (8 * C₀ + 2) * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D))) /
              bacCapacity τ ε := div_le_div_of_nonneg_right hcomb hcpos.le
        _ = (1 - δ) / bacCapacity τ ε *
              (A + (8 * C₀ + 2) * (A ^ ((2 : ℝ) / 3) * D' ^ ((1 : ℝ) / 3) + D)) := by ring
    · -- Success probability bound: `(1 - pSkip) * (1 - δ') = (1 - δ + δ')(1 - δ') ≥ 1 - δ`
      rw [RandQueryAlg.successProb_mix, hq_val]
      have h0_nn : 0 ≤ (@RandQueryAlg.uniformDone n (n - 1) ⟨by omega⟩).successProb
          inst.probs τ ε := RandQueryAlg.successProb_nonneg _ _ _ _
      have h1mp_nn : 0 ≤ 1 - pSkip := by dsimp [pSkip]; linarith
      have hprod : (1 - pSkip) * (1 - δ') ≥ 1 - δ := by
        have : (1 - pSkip) * (1 - δ') - (1 - δ) = δ' * (δ - δ') := by dsimp [pSkip]; ring
        have hnn : 0 ≤ δ' * (δ - δ') := mul_nonneg hδ'0.le (sub_nonneg.2 hδ'_lt.le)
        linarith
      nlinarith
  · -- `n = 2`: returns unique interval in `0` queries with success probability `1`
    simp only [hn3, ↓reduceDIte]
    constructor
    · have hexp0 : (RandQueryAlg.ofTree (.done (⟨0, by have := inst.hn; omega⟩ :
          Fin (n - 1)))).expectedQueries inst.probs ≤ 0 := by
        simpa [RandQueryAlg.maxDepth_ofTree] using RandQueryAlg.expectedQueries_le_maxDepth
          (RandQueryAlg.ofTree (.done (⟨0, by have := inst.hn; omega⟩ : Fin (n - 1)))) inst.probs
      refine hexp0.trans ?_
      have hD'_nn : 0 ≤ Real.logb 2 (A / δ) :=
        Real.logb_nonneg one_lt_two (by rw [one_le_div hδ0]; linarith)
      have h1md : 0 ≤ 1 - δ := by linarith
      have hrpow_nn : 0 ≤ A ^ ((2 : ℝ) / 3) * (Real.logb 2 (A / δ)) ^ ((1 : ℝ) / 3) := by
        positivity
      have hA_nn : 0 ≤ A := by linarith
      have hD_nn : 0 ≤ D := by linarith
      have hC1_nn : 0 ≤ 8 * C₀ + 2 := by positivity
      have hnum_nn : 0 ≤ A + (8 * C₀ + 2) *
          (A ^ ((2 : ℝ) / 3) * (Real.logb 2 (A / δ)) ^ ((1 : ℝ) / 3) + D) :=
        add_nonneg hA_nn (mul_nonneg hC1_nn (add_nonneg hrpow_nn hD_nn))
      exact mul_nonneg (div_nonneg h1md hcpos.le) hnum_nn
    · have hgood0 : IsGoodInterval inst.probs τ ε ⟨0, by have := inst.hn; omega⟩ := by
        rw [isGoodInterval_iff_of_mono inst.mono hε0]
        have h0 : (inst.probs ⟨0, by have := inst.hn; omega⟩ : ℝ) ≤ τ := inst.hlo
        have hn2 : n = 2 := by have := inst.hn; omega
        have h1eq : (⟨0 + 1, by have := inst.hn; omega⟩ : Fin n) =
            ⟨n - 1, by have := inst.hn; omega⟩ := Fin.ext (by dsimp; omega)
        have h1p : τ ≤ (inst.probs ⟨0 + 1, by have := inst.hn; omega⟩ : ℝ) := by
          rw [h1eq]; exact inst.hhi
        constructor <;> linarith
      rw [RandQueryAlg.successProb_eq, RandQueryAlg.runWithCount_ofTree,
        QueryTree.runWithCount_done, PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_ofPred_eq, hgood0, ↓reduceIte, ENNReal.toReal_one]
      linarith

end Papers.arxiv_2311_00840

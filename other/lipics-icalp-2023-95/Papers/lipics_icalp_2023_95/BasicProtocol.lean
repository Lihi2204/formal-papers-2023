module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_95.Defs
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sections 4.1–4.2: Basic Protocol, Marginal Approximation, and Theorem 1

Formalizes Sections 4.1 and 4.2 and Theorem 1 of Oshman and Roth (ICALP 2023,
DOI `10.4230/LIPIcs.ICALP.2023.95`):

* **Definition 10** (`IsApprox`, `IsMarginalApprox`): `(α, ε)`-approximation of Bernoulli
  probabilities and product-distribution marginals.
* **Lemma 13** (`lemma13_idealized_cost_le`): per-coordinate idealized communication cost bound
  on `J_0` and `J_1`.
* **Protocol `Π_base`** (`baseProtocolOn`, `baseProtocol`): two-round zero-error deterministic
  coordinator-model protocol for set intersection given approximate marginals.
* **Claim 12** (`claim12_baseProtocol_expectedCost`): fine expected communication cost bound (1).
* **Theorem 11** (`theorem11_baseProtocol`): expected communication cost
  `O(((1 + α) / (1 - α)) * (k * n^(1 - 1/k) * E[|S|]^(1/k) + 2 * ε * k * n) * log n + k)`.
* **Lemma 14** (`lemma14_approxBernoulli`): `O((1 / (α^2 * ε)) * log (1 / δ))` iid Bernoulli
  samples yield an `(α, 0)`- or `(0, ε)`-approximation with probability at least `1 - δ`.
* **Theorem 1** (`theorem1_learning_intersection`): learning a two-round zero-error protocol
  from `O(n^(1/k) * log (n * k / δ))` iid samples of an unknown product distribution `μ`.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability.PMF

/-! ### Definition 10: `(α, ε)`-approximation of marginals -/

/-- **Definition 10** (`paper.md:172`): `a` is an `(α, ε)`-approximation of `b` if
`(1 - α) * a - ε ≤ b ≤ (1 + α) * a + ε` and
`(1 - α) * (1 - a) - ε ≤ 1 - b ≤ (1 + α) * (1 - a) + ε`. -/
@[expose] def IsApprox (α ε b a : ℝ) : Prop :=
  (1 - α) * a - ε ≤ b ∧ b ≤ (1 + α) * a + ε ∧
    (1 - α) * (1 - a) - ε ≤ 1 - b ∧ 1 - b ≤ (1 + α) * (1 - a) + ε

/-- Extension of Definition 10 to all marginals `(μ_i^ℓ)` of a product distribution `μ`. -/
@[expose] def IsMarginalApprox {n k : ℕ} (α ε : ℝ) (μ : ProductDist n k)
    (a : Fin k → Fin n → ℝ) : Prop :=
  ∀ ℓ i, a ℓ i ∈ Set.Icc (0 : ℝ) 1 ∧ IsApprox α ε (marginal μ ℓ i) (a ℓ i)

theorem isApprox_self {α ε b : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsApprox α ε b b := by
  refine ⟨by nlinarith [hb.1], by nlinarith [hb.1], by nlinarith [hb.2], by nlinarith [hb.2]⟩

theorem isApprox_mono {α₁ α₂ ε₁ ε₂ b a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hα : α₁ ≤ α₂) (hε : ε₁ ≤ ε₂) (h : IsApprox α₁ ε₁ b a) :
    IsApprox α₂ ε₂ b a := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨by nlinarith [ha.1], by nlinarith [ha.1], by nlinarith [ha.2], by nlinarith [ha.2]⟩

theorem isMarginalApprox_self {n k : ℕ} (μ : ProductDist n k) :
    IsMarginalApprox 0 0 μ (marginal μ) := fun ℓ i ↦
  ⟨⟨marginal_nonneg μ ℓ i, marginal_le_one μ ℓ i⟩,
    isApprox_self le_rfl le_rfl ⟨marginal_nonneg μ ℓ i, marginal_le_one μ ℓ i⟩⟩

/-! ### Helper inequality: Jensen / Hölder for `x ↦ x ^ (1 / k)` -/

/-- Concave power-mean inequality: for `k ≥ 1` and nonnegative `f : ι → ℝ`,
`∑ i ∈ s, (f i) ^ (1 / k) ≤ (#s) ^ (1 - 1 / k) * (∑ i ∈ s, f i) ^ (1 / k)`. -/
theorem sum_rpow_inv_le {ι : Type*} (s : Finset ι) {k : ℕ} (hk : 0 < k) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ (1 / (k : ℝ)) ≤
      (s.card : ℝ) ^ (1 - 1 / (k : ℝ)) * (∑ i ∈ s, f i) ^ (1 / (k : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | hk2
  · rw [← h1]; simp
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < k := by linarith
  have hq_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) - 1) := div_pos hk_pos (by linarith)
  have hconj : Real.HolderConjugate (k : ℝ) ((k : ℝ) / ((k : ℝ) - 1)) := by
    refine Real.holderConjugate_iff.mpr ⟨hk_gt1, ?_⟩
    have hne : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hk_pos.ne', hne]
    ring
  have hhold := Real.inner_le_Lp_mul_Lq s (fun i ↦ (f i) ^ (1 / (k : ℝ))) (fun _ ↦ (1 : ℝ)) hconj
  have hLHS : ∑ i ∈ s, (f i) ^ (1 / (k : ℝ)) * (1 : ℝ) = ∑ i ∈ s, (f i) ^ (1 / (k : ℝ)) := by
    simp
  have hLp : (∑ i ∈ s, |(f i) ^ (1 / (k : ℝ))| ^ (k : ℝ)) ^ (1 / (k : ℝ)) =
      (∑ i ∈ s, f i) ^ (1 / (k : ℝ)) := by
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hf i hi) _), ← Real.rpow_mul (hf i hi),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hLq : (∑ _i ∈ s, |(1 : ℝ)| ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
      (1 / ((k : ℝ) / ((k : ℝ) - 1))) = (s.card : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    have hexp : 1 / ((k : ℝ) / ((k : ℝ) - 1)) = 1 - 1 / (k : ℝ) := by
      field_simp [hk_pos.ne']
    simp only [abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, hexp]
  rw [hLHS, hLp, hLq, mul_comm] at hhold
  exact hhold

/-! ### Lemma 13: Idealized per-coordinate cost bound -/

/-- Minimum player marginal `min_ℓ E[X_i^ℓ]` at coordinate `i` (requires `0 < k`). -/
noncomputable def minMarginal {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (i : Fin n) : ℝ :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ marginal μ ℓ i)

/-- Idealized 0-strategy cost `∑_ℓ (1 - E[X_i^ℓ])` at coordinate `i`. -/
noncomputable def zeroStrategyCost {n k : ℕ} (μ : ProductDist n k) (i : Fin n) : ℝ :=
  ∑ ℓ : Fin k, (1 - marginal μ ℓ i)

theorem zeroStrategyCost_eq {n k : ℕ} (μ : ProductDist n k) (i : Fin n) :
    zeroStrategyCost μ i = ∑ ℓ : Fin k, (1 - marginal μ ℓ i) := by rfl

theorem zeroStrategyCost_nonneg {n k : ℕ} (μ : ProductDist n k) (i : Fin n) :
    0 ≤ zeroStrategyCost μ i :=
  Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (marginal_le_one μ ℓ i)

/-- Idealized 1-strategy coordinate set `J_1` (`paper.md:239`). -/
noncomputable def idealSet1 {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ (k : ℝ) * minMarginal hk μ i ≤ zeroStrategyCost μ i

/-- Idealized 0-strategy coordinate set `J_0 = [n] \ J_1` (`paper.md:239`). -/
noncomputable def idealSet0 {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) : Finset (Fin n) :=
  Finset.univ \ idealSet1 hk μ

theorem minMarginal_le {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (i : Fin n) (ℓ : Fin k) :
    minMarginal hk μ i ≤ marginal μ ℓ i := by
  unfold minMarginal
  exact Finset.inf'_le (fun m : Fin k ↦ marginal μ m i) (Finset.mem_univ ℓ)

theorem minMarginal_nonneg {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (i : Fin n) :
    0 ≤ minMarginal hk μ i := by
  unfold minMarginal
  rw [Finset.le_inf'_iff]
  exact fun ℓ _ ↦ marginal_nonneg μ ℓ i

theorem minMarginal_le_rpow_expectedIntersectionBit {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k)
    (i : Fin n) :
    minMarginal hk μ i ≤ (expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmin_nn : 0 ≤ minMarginal hk μ i := minMarginal_nonneg hk μ i
  have hpow : (minMarginal hk μ i) ^ k ≤ ∏ ℓ : Fin k, marginal μ ℓ i := by
    calc
      (minMarginal hk μ i) ^ k = ∏ _ℓ : Fin k, minMarginal hk μ i := by simp
      _ ≤ ∏ ℓ : Fin k, marginal μ ℓ i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hmin_nn) (fun ℓ _ ↦ minMarginal_le hk μ i ℓ)
  rw [← expectedIntersectionBit_product μ i] at hpow
  have hrpow := Real.rpow_le_rpow (pow_nonneg hmin_nn k) hpow (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_nn, mul_one_div_cancel hk_pos.ne',
    Real.rpow_one] at hrpow
  exact hrpow

/-- **Lemma 13** (`paper.md:246`): For every coordinate `i ∈ [n]`, both the idealized 0-strategy
cost on `J_0` and the idealized 1-strategy cost on `J_1` are bounded by
`k * min (E[S_i]^(1/k)) ((1 - E[S_i])^(1/k))`. -/
theorem lemma13_idealized_cost_le {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (i : Fin n) :
    (i ∈ idealSet0 hk μ →
      zeroStrategyCost μ i ≤
        (k : ℝ) * min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) ∧
    (i ∈ idealSet1 hk μ →
      (k : ℝ) * minMarginal hk μ i ≤
        (k : ℝ) * min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set s := expectedIntersectionBit μ.toPMF i
  have hs0 : 0 ≤ s := expectedIntersectionBit_nonneg μ.toPMF i
  have hs1 : s ≤ 1 := expectedIntersectionBit_le_one μ.toPMF i
  have hmin_le : minMarginal hk μ i ≤ s ^ (1 / (k : ℝ)) :=
    minMarginal_le_rpow_expectedIntersectionBit hk μ i
  have hcase_small : s ^ (1 / (k : ℝ)) ≤ (1 - s) ^ (1 / (k : ℝ)) →
      (i ∈ idealSet0 hk μ → zeroStrategyCost μ i ≤ (k : ℝ) * s ^ (1 / (k : ℝ))) ∧
      (i ∈ idealSet1 hk μ → (k : ℝ) * minMarginal hk μ i ≤ (k : ℝ) * s ^ (1 / (k : ℝ))) := by
    intro _
    refine ⟨fun hi0 ↦ ?_, fun _ ↦ mul_le_mul_of_nonneg_left hmin_le hk_pos.le⟩
    have hnot : ¬ ((k : ℝ) * minMarginal hk μ i ≤ zeroStrategyCost μ i) := by
      simp only [idealSet0, idealSet1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and] at hi0
      exact hi0
    have hlt : zeroStrategyCost μ i < (k : ℝ) * minMarginal hk μ i := lt_of_not_ge hnot
    exact hlt.le.trans (mul_le_mul_of_nonneg_left hmin_le hk_pos.le)
  have hcase_large : (1 - s) ^ (1 / (k : ℝ)) < s ^ (1 / (k : ℝ)) →
      i ∈ idealSet0 hk μ ∧ zeroStrategyCost μ i ≤ (k : ℝ) * (1 - s) ^ (1 / (k : ℝ)) := by
    intro hlt
    have hs_gt_half : 1 / 2 < s := by
      by_contra hle
      push Not at hle
      have h1 : s ≤ 1 - s := by linarith
      have h2 := Real.rpow_le_rpow hs0 h1 (by positivity : (0 : ℝ) ≤ 1 / k)
      linarith
    have hmin_gt_half : 1 / 2 < minMarginal hk μ i := by
      have hs_le_min : s ≤ minMarginal hk μ i := by
        unfold minMarginal
        rw [Finset.le_inf'_iff]
        intro ℓ _
        rw [show s = ∏ m : Fin k, marginal μ m i from expectedIntersectionBit_product μ i]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun m : Fin k ↦ marginal μ m i)
          (Finset.mem_univ ℓ)
        have hrest_le : ∏ m ∈ Finset.univ.erase ℓ, marginal μ m i ≤ 1 := by
          calc
            ∏ m ∈ Finset.univ.erase ℓ, marginal μ m i
                ≤ ∏ _m ∈ Finset.univ.erase ℓ, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun m _ ↦ marginal_nonneg μ m i)
                    (fun m _ ↦ marginal_le_one μ m i)
            _ = 1 := by simp
        calc
          ∏ m : Fin k, marginal μ m i
              = marginal μ ℓ i * ∏ m ∈ Finset.univ.erase ℓ, marginal μ m i := hsplit.symm
          _ ≤ marginal μ ℓ i * 1 := mul_le_mul_of_nonneg_left hrest_le (marginal_nonneg μ ℓ i)
          _ = marginal μ ℓ i := mul_one _
      linarith
    have hzero_lt : zeroStrategyCost μ i < (k : ℝ) * minMarginal hk μ i := by
      have hsum_le : zeroStrategyCost μ i ≤ (k : ℝ) * (1 - minMarginal hk μ i) := by
        unfold zeroStrategyCost
        calc
          ∑ ℓ : Fin k, (1 - marginal μ ℓ i)
              ≤ ∑ _ℓ : Fin k, (1 - minMarginal hk μ i) :=
                Finset.sum_le_sum fun ℓ _ ↦ sub_le_sub_left (minMarginal_le hk μ i ℓ) 1
          _ = (k : ℝ) * (1 - minMarginal hk μ i) := by simp; ring
      nlinarith
    have hi0 : i ∈ idealSet0 hk μ := by
      simp only [idealSet0, idealSet1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_le]
      exact hzero_lt
    -- AM-GM inequality on `marginal μ ℓ i`.
    have hamgm : s ^ (1 / (k : ℝ)) ≤ (1 / (k : ℝ)) * ∑ ℓ : Fin k, marginal μ ℓ i := by
      have hgm := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin k)))
        (w := fun _ ↦ (1 : ℝ) / k) (z := fun ℓ ↦ marginal μ ℓ i)
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul, hk_pos.ne'])
        (fun ℓ _ ↦ marginal_nonneg μ ℓ i)
      rw [← Finset.mul_sum] at hgm
      have hprod_rpow : ∀ t : Finset (Fin k),
          ∏ ℓ ∈ t, (marginal μ ℓ i) ^ (1 / (k : ℝ)) =
            (∏ ℓ ∈ t, marginal μ ℓ i) ^ (1 / (k : ℝ)) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (marginal_nonneg μ a i)
              (Finset.prod_nonneg fun ℓ _ ↦ marginal_nonneg μ ℓ i)]
      have hprod_eq : ∏ ℓ : Fin k, (marginal μ ℓ i) ^ (1 / (k : ℝ)) = s ^ (1 / (k : ℝ)) := by
        rw [hprod_rpow, ← expectedIntersectionBit_product]
      rwa [hprod_eq] at hgm
    have hstep1 : zeroStrategyCost μ i ≤ (k : ℝ) * (1 - s ^ (1 / (k : ℝ))) := by
      unfold zeroStrategyCost
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hamgm hk_pos.le
      rw [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
      linarith
    have h1_le_rpow : 1 - s ^ (1 / (k : ℝ)) ≤ (1 - s) ^ (1 / (k : ℝ)) := by
      have hk_inv_le : 1 / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]
        exact_mod_cast hk
      have hs_le_rpow : s ≤ s ^ (1 / (k : ℝ)) := by
        rcases eq_or_lt_of_le hs0 with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity)]
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hs1 hk_inv_le
      have h1s_le_rpow : 1 - s ≤ (1 - s) ^ (1 / (k : ℝ)) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr hs1) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity)]
        · simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hk_inv_le
      linarith
    exact ⟨hi0, hstep1.trans (mul_le_mul_of_nonneg_left h1_le_rpow hk_pos.le)⟩
  by_cases hcmp : s ^ (1 / (k : ℝ)) ≤ (1 - s) ^ (1 / (k : ℝ))
  · rw [min_eq_left hcmp]
    exact hcase_small hcmp
  · have hlt : (1 - s) ^ (1 / (k : ℝ)) < s ^ (1 / (k : ℝ)) := lt_of_not_ge hcmp
    rw [min_eq_right hlt.le]
    have ⟨hi0, hbound⟩ := hcase_large hlt
    refine ⟨fun _ ↦ hbound, fun hi1 ↦ ?_⟩
    exfalso
    simp only [idealSet0, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi0
    exact hi0 hi1

/-! ### Protocol `Π_base` (Section 4.1) in the coordinator model -/

/-- Estimated minimum marginal `min_m a_i^m` at coordinate `i`. -/
noncomputable def estMin {n k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ) (i : Fin n) : ℝ :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ a ℓ i)

/-- Coordinate set `I_1 ⊆ I` assigned to the 1-strategy by estimates `a` (`paper.md:204`). -/
noncomputable def estSet1 {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ) :
    Finset (Fin n) := by
  classical
  exact I.filter fun i ↦ (k : ℝ) * estMin hk a i ≤ ∑ ℓ : Fin k, (1 - a ℓ i)

/-- Coordinate set `I_0 = I \ I_1` assigned to the 0-strategy (`paper.md:204`). -/
noncomputable def estSet0 {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ) :
    Finset (Fin n) :=
  I \ estSet1 hk I a

theorem mem_estSet1_iff {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (i : Fin n) :
    i ∈ estSet1 hk I a ↔ i ∈ I ∧ (k : ℝ) * estMin hk a i ≤ ∑ ℓ : Fin k, (1 - a ℓ i) := by
  classical
  simp [estSet1]

theorem mem_estSet0_iff {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (i : Fin n) :
    i ∈ estSet0 hk I a ↔ i ∈ I ∧ i ∉ estSet1 hk I a := by
  simp [estSet0]

/-- `owner(i)`: smallest player `ℓ` minimizing `a_i^ℓ` (`paper.md:211`). -/
noncomputable def owner {n k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ) (i : Fin n) : Fin k := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne : (Finset.univ.filter fun ℓ : Fin k ↦ a ℓ i = estMin hk a i).Nonempty := by
    obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin k ↦ a m i)
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ.symm⟩⟩
  exact (Finset.univ.filter fun ℓ : Fin k ↦ a ℓ i = estMin hk a i).min' hne

theorem estMin_eq_apply_owner {n k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ) (i : Fin n) :
    a (owner hk a i) i = estMin hk a i := by
  classical
  unfold owner
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne : (Finset.univ.filter fun ℓ : Fin k ↦ a ℓ i = estMin hk a i).Nonempty := by
    obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin k ↦ a m i)
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ.symm⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

theorem estMin_le {n k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ) (i : Fin n) (ℓ : Fin k) :
    estMin hk a i ≤ a ℓ i := by
  unfold estMin
  exact Finset.inf'_le (fun m : Fin k ↦ a m i) (Finset.mem_univ ℓ)

/-- Subset `I_1^ℓ = {i ∈ I_1 | owner(i) = ℓ}` owned by player `ℓ`. -/
noncomputable def ownerSet {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (ℓ : Fin k) : Finset (Fin n) := by
  classical
  exact (estSet1 hk I a).filter fun i ↦ owner hk a i = ℓ

theorem mem_ownerSet_iff {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (ℓ : Fin k) (i : Fin n) :
    i ∈ ownerSet hk I a ℓ ↔ i ∈ estSet1 hk I a ∧ owner hk a i = ℓ := by
  classical
  simp [ownerSet]

/-- **Protocol `Π_base` on a coordinate subset `I ⊆ Fin n`** (Section 4.1, `paper.md:216-218`):
a two-round zero-error deterministic coordinator-model protocol computing `S ∩ I` (and `false`
outside `I`) given marginal estimates `a`. -/
noncomputable def baseProtocolOn {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) :
    CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool) := by
  classical
  let I0 := estSet0 hk I a
  let I1 := estSet1 hk I a
  let I1Of : Fin k → Finset (Fin n) := ownerSet hk I a
  let decPair : List Bool → Finset (Fin n) × Finset (Fin n) :=
    decodeOfPrefixFree (encodeFinsetPair n)
  let decSet : List Bool → Finset (Fin n) :=
    decodeOfPrefixFree (encodeFinset n)
  refine CoordinatorProtocol.round
    (fun ℓ x _ ↦
      encodeFinsetPair n (I0.filter (fun i ↦ x i = false), (I1Of ℓ).filter (fun i ↦ x i = true)))
    (fun ℓ _ x₁ x₂ hpre ↦ by
      have heq := isPrefixFree_encodeFinsetPair n _ _ hpre
      exact congrArg (encodeFinsetPair n) heq)
    (fun u _ ↦
      let T : Finset (Fin n) := Finset.univ.biUnion fun ℓ ↦ (decPair (u ℓ)).2
      encodeFinset n T)
    (fun _ u₁ u₂ hpre ↦ by
      have heq := isPrefixFree_encodeFinset n _ _ hpre
      exact congrArg (encodeFinset n) heq)
    (fun u₁ ↦
      let T : Finset (Fin n) := Finset.univ.biUnion fun ℓ ↦ (decPair (u₁ ℓ)).2
      CoordinatorProtocol.round
        (fun _ x v ↦
          let T' : Finset (Fin n) := decSet (v.getD 0 [])
          encodeRestriction T' (fun i ↦ x i.1))
        (fun _ v x₁ x₂ hpre ↦ by
          have heq := isPrefixFree_encodeRestriction (decSet (v.getD 0 [])) _ _ hpre
          exact congrArg (encodeRestriction (decSet (v.getD 0 []))) heq)
        (fun _ _ ↦ [])
        (fun _ _ _ _ ↦ rfl)
        (fun u₂ ↦
          CoordinatorProtocol.halt fun i ↦
            if i ∈ I0 then
              decide (∀ ℓ : Fin k, i ∉ (decPair (u₁ ℓ)).1)
            else if hi : i ∈ T then
              let decR : List Bool → (T → Bool) := decodeOfPrefixFree (encodeRestriction T)
              decide (∀ ℓ : Fin k, decR (u₂ ℓ) ⟨i, hi⟩ = true)
            else
              false))

/-- Full-universe two-round protocol `Π_base` (`baseProtocolOn hk Finset.univ a`). -/
noncomputable def baseProtocol {n k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ) :
    CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool) :=
  baseProtocolOn hk Finset.univ a

private theorem decode_baseProtocolOn_round1 {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (X : Input n k) (ℓ : Fin k) :
    decodeOfPrefixFree (encodeFinsetPair n)
        (encodeFinsetPair n
          ((estSet0 hk I a).filter (fun i ↦ X ℓ i = false),
           (ownerSet hk I a ℓ).filter (fun i ↦ X ℓ i = true))) =
      ((estSet0 hk I a).filter (fun i ↦ X ℓ i = false),
       (ownerSet hk I a ℓ).filter (fun i ↦ X ℓ i = true)) :=
  decodeOfPrefixFree_encode (isPrefixFree_encodeFinsetPair n) _

theorem baseProtocolOn_rounds {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (X : Input n k) :
    (baseProtocolOn hk I a).totalRounds X = 2 := by
  simp [CoordinatorProtocol.totalRounds_eq_roundsOn, CoordinatorProtocol.roundsOn_round,
    CoordinatorProtocol.roundsOn_halt, baseProtocolOn]

theorem baseProtocolOn_eval {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (X : Input n k) (i : Fin n) :
    (baseProtocolOn hk I a).eval X i = if i ∈ I then intersectionBit X i else false := by
  classical
  simp only [CoordinatorProtocol.eval_eq_run, CoordinatorProtocol.run_round,
    CoordinatorProtocol.run_halt, baseProtocolOn]
  have hdec1 := decode_baseProtocolOn_round1 hk I a X
  have hgetD : ∀ l : List Bool, ([l] : List (List Bool)).getD 0 [] = l := fun _ ↦ rfl
  simp only [List.nil_append, hdec1]
  set T : Finset (Fin n) :=
    Finset.univ.biUnion fun ℓ ↦ (ownerSet hk I a ℓ).filter fun j ↦ X ℓ j = true
  have hdecT : decodeOfPrefixFree (encodeFinset n) (encodeFinset n T) = T :=
    decodeOfPrefixFree_encode (isPrefixFree_encodeFinset n) T
  have hdec2_gen : ∀ (T₁ T₂ : Finset (Fin n)) (_ : T₁ = T₂) (hi₁ : i ∈ T₁) (ℓ : Fin k),
      decodeOfPrefixFree (encodeRestriction T₁)
        (encodeRestriction T₂ (fun j ↦ X ℓ j.1)) ⟨i, hi₁⟩ = X ℓ i := by
    rintro T₁ _ rfl hi₁ ℓ
    rw [decodeOfPrefixFree_encode (isPrefixFree_encodeRestriction T₁)]
  by_cases hi0 : i ∈ estSet0 hk I a
  · have hiI : i ∈ I := (Finset.mem_sdiff.mp hi0).1
    rw [ite_eq_left hi0, ite_eq_left hiI]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_filter, hi0, true_and, Bool.not_eq_false,
      intersectionBit_eq_true_iff]
  · rw [ite_eq_right hi0]
    by_cases hiI : i ∈ I
    · rw [ite_eq_left hiI]
      have hi1 : i ∈ estSet1 hk I a := by
        by_contra hnot
        exact hi0 (Finset.mem_sdiff.mpr ⟨hiI, hnot⟩)
      by_cases hiT : i ∈ T
      · rw [dite_eq_left hiT]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, intersectionBit_eq_true_iff]
        refine forall_congr' fun ℓ ↦ ?_
        rw [hdec2_gen _ _ (by simp only [hdec1, hgetD, hdecT, T]) _ ℓ]
      · rw [dite_eq_right hiT]
        symm
        rw [intersectionBit_eq_false_iff]
        refine ⟨owner hk a i, ?_⟩
        by_contra hne
        have htrue : X (owner hk a i) i = true := Bool.eq_true_of_not_eq_false hne
        apply hiT
        rw [Finset.mem_biUnion]
        exact ⟨owner hk a i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi1, rfl⟩, htrue⟩⟩
    · rw [ite_eq_right hiI]
      have hiT : i ∉ T := by
        intro hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨ℓ, _, hℓ⟩ := hmem
        have hi1 : i ∈ estSet1 hk I a := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
        exact hiI (Finset.mem_filter.mp hi1).1
      rw [dite_eq_right hiT]

theorem baseProtocol_isZeroError {n k : ℕ} (hk : 0 < k) (a : Fin k → Fin n → ℝ) :
    (baseProtocol hk a).IsZeroError intersection := by
  intro X
  funext i
  simpa [baseProtocol, intersection_apply] using baseProtocolOn_eval hk Finset.univ a X i

theorem baseProtocolOn_totalCost_eq {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (X : Input n k) :
    let T : Finset (Fin n) :=
      Finset.univ.biUnion fun ℓ ↦ (ownerSet hk I a ℓ).filter fun j ↦ X ℓ j = true
    (baseProtocolOn hk I a).totalCost X =
      (∑ ℓ : Fin k,
          (encodeFinsetPair n
            ((estSet0 hk I a).filter fun i ↦ X ℓ i = false,
             (ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true)).length) +
        k * (encodeFinset n T).length + k * T.card := by
  classical
  intro T
  simp only [CoordinatorProtocol.totalCost_eq_commCost, CoordinatorProtocol.commCost_round,
    CoordinatorProtocol.commCost_halt, baseProtocolOn]
  have hdec1 := decode_baseProtocolOn_round1 hk I a X
  have hgetD : ∀ l : List Bool, ([l] : List (List Bool)).getD 0 [] = l := fun _ ↦ rfl
  have hdecT : decodeOfPrefixFree (encodeFinset n) (encodeFinset n T) = T :=
    decodeOfPrefixFree_encode (isPrefixFree_encodeFinset n) T
  simp only [List.nil_append, length_encodeRestriction, List.length_nil, hgetD, hdec1,
    Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [show decodeOfPrefixFree (encodeFinset n) (encodeFinset n T) = T from hdecT]

theorem baseProtocolOn_totalCost_le {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (X : Input n k) :
    (baseProtocolOn hk I a).totalCost X ≤
      (Nat.clog 2 n + 1) * (∑ ℓ : Fin k, ((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card) +
        ((k + 1) * (Nat.clog 2 n + 1) + k) *
          (∑ ℓ : Fin k, ((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card) +
        3 * k := by
  classical
  simp only [CoordinatorProtocol.totalCost_eq_commCost, CoordinatorProtocol.commCost_round,
    CoordinatorProtocol.commCost_halt, baseProtocolOn]
  have hdec1 := decode_baseProtocolOn_round1 hk I a X
  have hgetD : ∀ l : List Bool, ([l] : List (List Bool)).getD 0 [] = l := fun _ ↦ rfl
  simp only [List.nil_append, length_encodeFinsetPair, length_encodeFinset,
    length_encodeRestriction, List.length_nil, hgetD, hdec1, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  set T : Finset (Fin n) :=
    Finset.univ.biUnion fun ℓ ↦ (ownerSet hk I a ℓ).filter fun j ↦ X ℓ j = true
  have hdecT : decodeOfPrefixFree (encodeFinset n) (encodeFinset n T) = T :=
    decodeOfPrefixFree_encode (isPrefixFree_encodeFinset n) T
  rw [hdecT]
  have hT_le : T.card ≤ ∑ ℓ : Fin k, ((ownerSet hk I a ℓ).filter fun j ↦ X ℓ j = true).card :=
    Finset.card_biUnion_le
  set S0 : ℕ := ∑ ℓ : Fin k, ((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card
  set S1 : ℕ := ∑ ℓ : Fin k, ((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card
  have hsum1 :
      ∑ ℓ : Fin k,
          ((((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card +
            ((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card) * (Nat.clog 2 n + 1) + 2) =
        (S0 + S1) * (Nat.clog 2 n + 1) + 2 * k := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, S0, S1]
    ring
  rw [hsum1]
  have hTmul : k * (T.card * (Nat.clog 2 n + 1) + 1) ≤ k * (S1 * (Nat.clog 2 n + 1) + 1) :=
    Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_right _ hT_le) 1)
  have hTmul2 : k * T.card ≤ k * S1 := Nat.mul_le_mul_left k hT_le
  nlinarith

/-! ### Misclassification analysis and Claim 12 -/

/-- Expected raw communication quantity `∑_{i ∈ I_0} ∑_ℓ (1 - μ_i^ℓ) + k ∑_{i ∈ I_1} μ_i^{owner(i)}`
bounded by the idealized quantity under `(α, ε)`-approximation (all 4 cases of Section 4.1). -/
theorem baseProtocolOn_raw_cost_le {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (μ : ProductDist n k) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε)
    {a : Fin k → Fin n → ℝ} (ha : IsMarginalApprox α ε μ a) :
    (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
        (k : ℝ) * (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) ≤
      ((1 + α) / (1 - α)) *
        ((k : ℝ) * (∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) +
          2 * ε * (k : ℝ) * (I.card : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hratio_ge : 1 ≤ (1 + α) / (1 - α) := by
    rw [one_le_div h1α]
    linarith
  have ha_ub : ∀ ℓ i, a ℓ i ≤ (marginal μ ℓ i + ε) / (1 - α) := fun ℓ i ↦ by
    have h1 := (ha ℓ i).2.1
    rw [le_div_iff₀ h1α]
    linarith
  have h1a_ub : ∀ ℓ i, 1 - a ℓ i ≤ (1 - marginal μ ℓ i + ε) / (1 - α) := fun ℓ i ↦ by
    have h3 := (ha ℓ i).2.2.2.1
    rw [le_div_iff₀ h1α]
    linarith
  have hmin_ub : ∀ i, estMin hk a i ≤ (minMarginal hk μ i + ε) / (1 - α) := by
    intro i
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨m, _, hm⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ marginal μ ℓ i)
    have hmin_eq : minMarginal hk μ i = marginal μ m i := hm
    rw [hmin_eq]
    exact (estMin_le hk a i m).trans (ha_ub m i)
  have hsum1a_ub :
      ∀ i, ∑ ℓ : Fin k, (1 - a ℓ i) ≤ (zeroStrategyCost μ i + ε * (k : ℝ)) / (1 - α) := by
    intro i
    calc
      ∑ ℓ : Fin k, (1 - a ℓ i)
          ≤ ∑ ℓ : Fin k, (1 - marginal μ ℓ i + ε) / (1 - α) :=
            Finset.sum_le_sum fun ℓ _ ↦ h1a_ub ℓ i
      _ = (∑ ℓ : Fin k, (1 - marginal μ ℓ i) + ∑ _ℓ : Fin k, ε) / (1 - α) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (zeroStrategyCost μ i + ε * (k : ℝ)) / (1 - α) := by
            simp [zeroStrategyCost, mul_comm]
  have hcoord : ∀ i ∈ I,
      (if i ∈ estSet0 hk I a then zeroStrategyCost μ i
        else (k : ℝ) * marginal μ (owner hk a i) i) ≤
      ((1 + α) / (1 - α)) *
        ((k : ℝ) * min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ))) + 2 * ε * (k : ℝ)) := by
    intro i hi
    set target := (k : ℝ) * min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
      ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
    have hL13 := lemma13_idealized_cost_le hk μ i
    have hstep_from_J0 : i ∈ idealSet0 hk μ → zeroStrategyCost μ i ≤ target := hL13.1
    have hstep_from_J1 : i ∈ idealSet1 hk μ → (k : ℝ) * minMarginal hk μ i ≤ target := hL13.2
    have hzero_nn : 0 ≤ zeroStrategyCost μ i :=
      Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (marginal_le_one μ ℓ i)
    by_cases hi0 : i ∈ estSet0 hk I a
    · rw [ite_eq_left hi0]
      by_cases hj0 : i ∈ idealSet0 hk μ
      · have hle : zeroStrategyCost μ i ≤ target := hstep_from_J0 hj0
        have h1 : zeroStrategyCost μ i ≤ target + 2 * ε * (k : ℝ) := by nlinarith
        have h2 : target + 2 * ε * (k : ℝ) ≤
            ((1 + α) / (1 - α)) * (target + 2 * ε * (k : ℝ)) := by
          nlinarith
        exact h1.trans h2
      · have hj1 : i ∈ idealSet1 hk μ := by
          by_contra hnot
          exact hj0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
        have hlt_est : ∑ ℓ : Fin k, (1 - a ℓ i) < (k : ℝ) * estMin hk a i := by
          simp only [estSet0, estSet1, Finset.mem_sdiff, Finset.mem_filter, hi, true_and,
            not_le] at hi0
          exact hi0
        have h1 : zeroStrategyCost μ i ≤ (1 + α) * (∑ ℓ : Fin k, (1 - a ℓ i)) + ε * (k : ℝ) := by
          unfold zeroStrategyCost
          calc
            ∑ ℓ : Fin k, (1 - marginal μ ℓ i)
                ≤ ∑ ℓ : Fin k, ((1 + α) * (1 - a ℓ i) + ε) :=
                  Finset.sum_le_sum fun ℓ _ ↦ (ha ℓ i).2.2.2.2
            _ = (1 + α) * (∑ ℓ : Fin k, (1 - a ℓ i)) + ε * (k : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  simp [mul_comm]
        have h2 : (1 + α) * (∑ ℓ : Fin k, (1 - a ℓ i)) ≤ (1 + α) * ((k : ℝ) * estMin hk a i) :=
          mul_le_mul_of_nonneg_left hlt_est.le (by linarith)
        have h3 : (1 + α) * ((k : ℝ) * estMin hk a i) + ε * (k : ℝ) ≤
            ((1 + α) / (1 - α)) * ((k : ℝ) * minMarginal hk μ i + 2 * ε * (k : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left (hmin_ub i)
            (mul_nonneg (by linarith : 0 ≤ 1 + α) hk_pos.le)
          have hε_le : ε * (k : ℝ) ≤ ((1 + α) / (1 - α)) * (ε * (k : ℝ)) := by
            have : 0 ≤ ε * (k : ℝ) := by positivity
            nlinarith
          have hrearr :
              (1 + α) * (k : ℝ) * ((minMarginal hk μ i + ε) / (1 - α)) =
                ((1 + α) / (1 - α)) * ((k : ℝ) * minMarginal hk μ i + ε * (k : ℝ)) := by
            ring
          linarith
        have h4 : ((1 + α) / (1 - α)) * ((k : ℝ) * minMarginal hk μ i + 2 * ε * (k : ℝ)) ≤
            ((1 + α) / (1 - α)) * (target + 2 * ε * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hstep_from_J1 hj1]) (by positivity)
        linarith
    · rw [ite_eq_right hi0]
      have hi1 : i ∈ estSet1 hk I a := by
        by_contra hnot
        exact hi0 (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
      have hle_est : (k : ℝ) * estMin hk a i ≤ ∑ ℓ : Fin k, (1 - a ℓ i) :=
        (Finset.mem_filter.mp hi1).2
      have h1 : (k : ℝ) * marginal μ (owner hk a i) i ≤
          (1 + α) * ((k : ℝ) * estMin hk a i) + ε * (k : ℝ) := by
        have hown := (ha (owner hk a i) i).2.2.1
        rw [estMin_eq_apply_owner hk a i] at hown
        nlinarith
      by_cases hj0 : i ∈ idealSet0 hk μ
      · have h2 : (1 + α) * ((k : ℝ) * estMin hk a i) ≤
            (1 + α) * ((zeroStrategyCost μ i + ε * (k : ℝ)) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (hle_est.trans (hsum1a_ub i)) (by linarith)
        have h3 : (1 + α) * ((zeroStrategyCost μ i + ε * (k : ℝ)) / (1 - α)) + ε * (k : ℝ) ≤
            ((1 + α) / (1 - α)) * (zeroStrategyCost μ i + 2 * ε * (k : ℝ)) := by
          have hε_le : ε * (k : ℝ) ≤ ((1 + α) / (1 - α)) * (ε * (k : ℝ)) := by
            have : 0 ≤ ε * (k : ℝ) := by positivity
            nlinarith
          have hrearr :
              (1 + α) * ((zeroStrategyCost μ i + ε * (k : ℝ)) / (1 - α)) =
                ((1 + α) / (1 - α)) * (zeroStrategyCost μ i + ε * (k : ℝ)) := by ring
          linarith
        have h4 : ((1 + α) / (1 - α)) * (zeroStrategyCost μ i + 2 * ε * (k : ℝ)) ≤
            ((1 + α) / (1 - α)) * (target + 2 * ε * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hstep_from_J0 hj0]) (by positivity)
        linarith
      · have hj1 : i ∈ idealSet1 hk μ := by
          by_contra hnot
          exact hj0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
        have h3 : (1 + α) * ((k : ℝ) * estMin hk a i) + ε * (k : ℝ) ≤
            ((1 + α) / (1 - α)) * ((k : ℝ) * minMarginal hk μ i + 2 * ε * (k : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left (hmin_ub i)
            (mul_nonneg (by linarith : 0 ≤ 1 + α) hk_pos.le)
          have hε_le : ε * (k : ℝ) ≤ ((1 + α) / (1 - α)) * (ε * (k : ℝ)) := by
            have : 0 ≤ ε * (k : ℝ) := by positivity
            nlinarith
          have hrearr :
              (1 + α) * (k : ℝ) * ((minMarginal hk μ i + ε) / (1 - α)) =
                ((1 + α) / (1 - α)) * ((k : ℝ) * minMarginal hk μ i + ε * (k : ℝ)) := by ring
          linarith
        have h4 : ((1 + α) / (1 - α)) * ((k : ℝ) * minMarginal hk μ i + 2 * ε * (k : ℝ)) ≤
            ((1 + α) / (1 - α)) * (target + 2 * ε * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hstep_from_J1 hj1]) (by positivity)
        linarith
  have hsum := Finset.sum_le_sum hcoord
  have hLHS :
      ∑ i ∈ I, (if i ∈ estSet0 hk I a then zeroStrategyCost μ i
          else (k : ℝ) * marginal μ (owner hk a i) i) =
        (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
          (k : ℝ) * (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) := by
    have hdisj : Disjoint (estSet0 hk I a) (estSet1 hk I a) := Finset.sdiff_disjoint
    have hunion : estSet0 hk I a ∪ estSet1 hk I a = I :=
      Finset.sdiff_union_of_subset (Finset.filter_subset _ I)
    have hsplit := Finset.sum_union (f := fun i ↦
      if i ∈ estSet0 hk I a then zeroStrategyCost μ i
      else (k : ℝ) * marginal μ (owner hk a i) i) hdisj
    rw [hunion] at hsplit
    rw [hsplit, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
    · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.disjoint_right.mp hdisj hi)
  rw [hLHS, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  convert hsum using 2
  ring

/-- Expected cardinalities of the Round-1 messages of `Π_base`. -/
theorem baseProtocolOn_expectedCost_le_raw {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (μ : ProductDist n k) (a : Fin k → Fin n → ℝ) :
    (baseProtocolOn hk I a).expectedCost μ.toPMF ≤
      ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
        (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
          (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) +
        3 * (k : ℝ) := by
  classical
  have hpt : ∀ X : Input n k, ((baseProtocolOn hk I a).totalCost X : ℝ) ≤
      ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
        (∑ ℓ : Fin k, (((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card : ℝ)) +
      (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
        (∑ ℓ : Fin k, (((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card : ℝ)) +
      3 * (k : ℝ) := by
    intro X
    exact_mod_cast baseProtocolOn_totalCost_le hk I a X
  have hexp0 :
      ∑ X : Input n k, (μ.toPMF X).toReal *
          ∑ ℓ : Fin k, (((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card : ℝ) =
        ∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i := by
    have h1 := sum_pi_mul_sum μ
      (fun ℓ (x : Fin n → Bool) ↦ (((estSet0 hk I a).filter fun i ↦ x i = false).card : ℝ))
    rw [ProductDist.toPMF_eq_pi, h1]
    have hterm : ∀ ℓ : Fin k,
        ∑ x : Fin n → Bool, (μ ℓ x).toReal *
            (((estSet0 hk I a).filter fun i ↦ x i = false).card : ℝ) =
          ∑ i ∈ estSet0 hk I a, (1 - marginal μ ℓ i) := by
      intro ℓ
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_sub_marginal_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x i <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    rfl
  have hexp1 :
      ∑ X : Input n k, (μ.toPMF X).toReal *
          ∑ ℓ : Fin k, (((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card : ℝ) =
        ∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i := by
    have h1 := sum_pi_mul_sum μ
      (fun ℓ (x : Fin n → Bool) ↦ (((ownerSet hk I a ℓ).filter fun i ↦ x i = true).card : ℝ))
    rw [ProductDist.toPMF_eq_pi, h1]
    have hterm : ∀ ℓ : Fin k,
        ∑ x : Fin n → Bool, (μ ℓ x).toReal *
            (((ownerSet hk I a ℓ).filter fun i ↦ x i = true).card : ℝ) =
          ∑ i ∈ ownerSet hk I a ℓ, marginal μ ℓ i := by
      intro ℓ
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [marginal_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x i <;> simp
    simp_rw [hterm]
    have hpart :
        ∑ ℓ : Fin k, ∑ i ∈ ownerSet hk I a ℓ, marginal μ ℓ i =
          ∑ ℓ : Fin k, ∑ i ∈ estSet1 hk I a, if owner hk a i = ℓ then marginal μ ℓ i else 0 := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [ownerSet, Finset.sum_filter]
    rw [hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [CoordinatorProtocol.expectedCost_eq]
  have hrearr1 :
      ∑ X : Input n k, (μ.toPMF X).toReal *
          (((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            ∑ ℓ : Fin k, (((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card : ℝ)) =
        ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) := by
    rw [← hexp0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ ↦ by ring
  have hrearr2 :
      ∑ X : Input n k, (μ.toPMF X).toReal *
          ((((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
            ∑ ℓ : Fin k, (((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card : ℝ)) =
        (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
          (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) := by
    rw [← hexp1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ ↦ by ring
  have hsum_split :
      ∑ X : Input n k, (μ.toPMF X).toReal *
          (((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            (∑ ℓ : Fin k, (((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card : ℝ)) +
          (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
            (∑ ℓ : Fin k, (((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card : ℝ)) +
          3 * (k : ℝ)) =
        ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
        (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
          (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) +
        3 * (k : ℝ) := by
    calc
      ∑ X : Input n k, (μ.toPMF X).toReal *
          (((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            (∑ ℓ : Fin k, (((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card : ℝ)) +
          (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
            (∑ ℓ : Fin k, (((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card : ℝ)) +
          3 * (k : ℝ))
        = ∑ X : Input n k,
            ((μ.toPMF X).toReal *
              (((Nat.clog 2 n + 1 : ℕ) : ℝ) *
                ∑ ℓ : Fin k, (((estSet0 hk I a).filter fun i ↦ X ℓ i = false).card : ℝ)) +
            (μ.toPMF X).toReal *
              ((((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
                ∑ ℓ : Fin k, (((ownerSet hk I a ℓ).filter fun i ↦ X ℓ i = true).card : ℝ)) +
            (μ.toPMF X).toReal * (3 * (k : ℝ))) :=
          Finset.sum_congr rfl fun X _ ↦ by ring
      _ = ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
            (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
              (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) +
            3 * (k : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrearr1, hrearr2, ← Finset.sum_mul,
            sum_toReal, one_mul]
  calc
    ∑ X : Input n k, (μ.toPMF X).toReal * ((baseProtocolOn hk I a).totalCost X : ℝ)
        ≤ _ := Finset.sum_le_sum fun X _ ↦
            mul_le_mul_of_nonneg_left (hpt X) ENNReal.toReal_nonneg
    _ = _ := hsum_split

/-- Utility bound: `Nat.clog 2 n + 1 ≤ 3 * Real.logb 2 n` for all `n ≥ 2`. -/
theorem clog_two_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 n := by
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hle
    push Not at hle
    have h1 : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    omega
  have hlog_ge : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have hcast : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by exact_mod_cast hpow_lt.le
    simpa [Real.rpow_natCast] using hcast
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hclog_pos)
  rw [hsub] at hlog_ge
  push_cast
  linarith

/-- **Claim 12** (`paper.md:221`, fine bound on subset `I`): for `n ≥ 2`, `k ≥ 1`, and an
`(α, ε)`-approximation `a` of `μ`, the expected communication cost of `baseProtocolOn hk I a` is
at most `7 * ((1 + α) / (1 - α)) * (k * ∑_{i ∈ I} min (E[S_i]^(1/k)) ((1 - E[S_i])^(1/k)) +
2 ε k |I|) * log₂ n + 3 k`. -/
theorem claim12_baseProtocolOn_expectedCost {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (I : Finset (Fin n)) (μ : ProductDist n k) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 ≤ ε) {a : Fin k → Fin n → ℝ} (ha : IsMarginalApprox α ε μ a) :
    (baseProtocolOn hk I a).expectedCost μ.toPMF ≤
      7 * ((1 + α) / (1 - α)) *
        ((k : ℝ) * (∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) +
          2 * ε * (k : ℝ) * (I.card : ℝ)) * Real.logb 2 n +
        3 * (k : ℝ) := by
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hclog := clog_two_add_one_le hn
  have hraw := baseProtocolOn_expectedCost_le_raw hk I μ a
  have hbound := baseProtocolOn_raw_cost_le hk I μ hα0 hα1 hε ha
  have hcoeff1 : ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 7 * Real.logb 2 n := by linarith
  have hcoeff2 : (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) ≤ 7 * Real.logb 2 n * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hcast : (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) =
        ((k : ℝ) + 1) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) + (k : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith
  have hnn0 : 0 ≤ ∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i :=
    Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (marginal_le_one μ ℓ i)
  have hnn1 : 0 ≤ ∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i :=
    Finset.sum_nonneg fun i _ ↦ marginal_nonneg μ _ i
  calc
    (baseProtocolOn hk I a).expectedCost μ.toPMF
        ≤ ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
            (((k + 1) * (Nat.clog 2 n + 1) + k : ℕ) : ℝ) *
              (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) + 3 * (k : ℝ) := hraw
    _ ≤ (7 * Real.logb 2 n) * (∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
          (7 * Real.logb 2 n * (k : ℝ)) *
            (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i) + 3 * (k : ℝ) := by
          gcongr
    _ = 7 * Real.logb 2 n *
          ((∑ i ∈ estSet0 hk I a, zeroStrategyCost μ i) +
            (k : ℝ) * (∑ i ∈ estSet1 hk I a, marginal μ (owner hk a i) i)) + 3 * (k : ℝ) := by
          ring
    _ ≤ 7 * Real.logb 2 n *
          (((1 + α) / (1 - α)) *
            ((k : ℝ) * (∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
              ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) +
              2 * ε * (k : ℝ) * (I.card : ℝ))) + 3 * (k : ℝ) := by
          gcongr
    _ = _ := by ring

/-- **Claim 12** (`paper.md:221`) on the full universe `Fin n`. -/
theorem claim12_baseProtocol_expectedCost {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (μ : ProductDist n k) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε)
    {a : Fin k → Fin n → ℝ} (ha : IsMarginalApprox α ε μ a) :
    (baseProtocol hk a).expectedCost μ.toPMF ≤
      7 * ((1 + α) / (1 - α)) *
        ((k : ℝ) * (∑ i : Fin n, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) +
          2 * ε * (k : ℝ) * (n : ℝ)) * Real.logb 2 n +
        3 * (k : ℝ) := by
  simpa [baseProtocol] using claim12_baseProtocolOn_expectedCost hn hk Finset.univ μ hα0 hα1 hε ha

/-- **Theorem 11** (`paper.md:180`): given `(α, ε)`-approximate marginals `a` of a product
distribution `μ`, `baseProtocol hk a` is a zero-error two-round coordinator-model protocol for
set intersection with expected communication cost
`≤ 7 * ((1 + α) / (1 - α)) * (k * n^(1 - 1/k) * E[|S|]^(1/k) + 2 ε k n) * log₂ n + 3 k`. -/
theorem theorem11_baseProtocol {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (μ : ProductDist n k)
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε)
    {a : Fin k → Fin n → ℝ} (ha : IsMarginalApprox α ε μ a) :
    (baseProtocol hk a).IsZeroError intersection ∧
    (baseProtocol hk a).HasRoundBound 2 ∧
    (baseProtocol hk a).expectedCost μ.toPMF ≤
      7 * ((1 + α) / (1 - α)) *
        ((k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) +
          2 * ε * (k : ℝ) * (n : ℝ)) * Real.logb 2 n +
        3 * (k : ℝ) := by
  refine ⟨baseProtocol_isZeroError hk a, fun X ↦ (baseProtocolOn_rounds hk Finset.univ a X).le, ?_⟩
  have h12 := claim12_baseProtocol_expectedCost hn hk μ hα0 hα1 hε ha
  have hlog0 : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
  have hratio0 : 0 ≤ (1 + α) / (1 - α) := div_nonneg (by linarith) (sub_pos.mpr hα1).le
  have hsum_le :
      ∑ i : Fin n, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ))) ≤
        (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) := by
    calc
      ∑ i : Fin n, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ≤ ∑ i : Fin n, (expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ min_le_left _ _
      _ ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (∑ i : Fin n, expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)) := by
            simpa using sum_rpow_inv_le (Finset.univ : Finset (Fin n)) hk
              (fun i _ ↦ expectedIntersectionBit_nonneg μ.toPMF i)
      _ = (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) := by
            rw [expectedIntersectionSize_eq_sum]
  refine h12.trans ?_
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul_sum :
      (k : ℝ) * (∑ i : Fin n, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) ≤
        (k : ℝ) * ((n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hsum_le hk_nn
  have hcoeff : 0 ≤ 7 * ((1 + α) / (1 - α)) := by positivity
  have hadd :
      (k : ℝ) * (∑ i : Fin n, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) +
          2 * ε * (k : ℝ) * (n : ℝ) ≤
        (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) +
          2 * ε * (k : ℝ) * (n : ℝ) := by
    linarith [mul_assoc (k : ℝ) ((n : ℝ) ^ (1 - 1 / (k : ℝ)))
      ((expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)))]
  have hstep1 := mul_le_mul_of_nonneg_left hadd hcoeff
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlog0
  linarith

/-! ### Section 4.2: Lemma 14 (Approximating a Bernoulli marginal) and Theorem 1 -/

/-- Empirical mean of `m` Boolean samples. -/
noncomputable def empiricalMean {m : ℕ} (samples : Fin m → Bool) : ℝ :=
  (∑ j : Fin m, if samples j then (1 : ℝ) else 0) / (m : ℝ)

theorem empiricalMean_mem_Icc {m : ℕ} (hm : 0 < m) (samples : Fin m → Bool) :
    empiricalMean samples ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold empiricalMean
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ by cases samples j <;> norm_num) hm_pos.le
  · rw [div_le_one hm_pos]
    calc
      ∑ j : Fin m, (if samples j then (1 : ℝ) else 0)
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by cases samples j <;> norm_num
      _ = (m : ℝ) := by simp

/-- Sample count `⌈(100 / (α^2 * ε)) * ln (4 / δ)⌉` for Lemma 14. -/
noncomputable def approxSampleCount (α ε δ : ℝ) : ℕ :=
  Nat.ceil (100 / (α ^ 2 * ε) * Real.log (4 / δ))

/-- **Lemma 14** (`paper.md:333`): For any `α, ε, δ ∈ (0, 1)` and `b ∈ [0, 1]` (generalizing
`b ∈ (0, 1)`), with `m = ⌈(100 / (α^2 * ε)) * ln (4 / δ)⌉` iid samples from `Bernoulli(b)`,
with probability at least `1 - δ` the empirical mean is either an `(α, 0)`-approximation or a
`(0, ε)`-approximation to `b`. -/
theorem lemma14_approxBernoulli {α ε δ : ℝ} {b : unitInterval}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let m := approxSampleCount α ε δ
    1 - δ ≤
      ((iid (coin b) m).toOuterMeasure
        {B | IsApprox α 0 (b : ℝ) (empiricalMean B) ∨
          IsApprox 0 ε (b : ℝ) (empiricalMean B)}).toReal := by
  intro m
  have hα0 : 0 < α := hα.1
  have hε0 : 0 < ε := hε.1
  have hδ0 : 0 < δ := hδ.1
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith [hδ.2])
  have hm_ge : 100 / (α ^ 2 * ε) * Real.log (4 / δ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_r : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_r
  have hα2_le : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
  have hm_eps_ge : 100 * Real.log (4 / δ) ≤ (m : ℝ) * ε := by
    have h1 : 100 / ε * Real.log (4 / δ) ≤ 100 / (α ^ 2 * ε) * Real.log (4 / δ) := by
      have hden : α ^ 2 * ε ≤ ε := by nlinarith
      have hdiv : 100 / ε ≤ 100 / (α ^ 2 * ε) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      exact mul_le_mul_of_nonneg_right hdiv hlog_pos.le
    have h2 : 100 / ε * Real.log (4 / δ) ≤ (m : ℝ) := h1.trans hm_ge
    have h3 := mul_le_mul_of_nonneg_right h2 hε0.le
    have hEq : 100 / ε * Real.log (4 / δ) * ε = 100 * Real.log (4 / δ) := by
      field_simp [hε0.ne']
    linarith
  have hm_α2ε_ge : 100 * Real.log (4 / δ) ≤ α ^ 2 * ε * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ α ^ 2 * ε)
    have hEq : α ^ 2 * ε * (100 / (α ^ 2 * ε) * Real.log (4 / δ)) = 100 * Real.log (4 / δ) := by
      field_simp [hα0.ne', hε0.ne']
    linarith
  have hexp_quarter : ∀ c : ℝ, Real.log (4 / δ) ≤ c → Real.exp (-c) ≤ δ / 4 := by
    intro c hc
    calc
      Real.exp (-c) ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hc)
      _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 4 := by field_simp [hδ0.ne']
  -- Reduce to bounding the complement (failure) probability by `δ`.
  have hcompl := toOuterMeasure_toReal_add_compl (iid (coin b) m)
    {B | IsApprox α 0 (b : ℝ) (empiricalMean B) ∨ IsApprox 0 ε (b : ℝ) (empiricalMean B)}
  suffices hfail :
      ((iid (coin b) m).toOuterMeasure
        {B | IsApprox α 0 (b : ℝ) (empiricalMean B) ∨
          IsApprox 0 ε (b : ℝ) (empiricalMean B)}ᶜ).toReal ≤ δ by
    linarith
  rw [iid_eq_pi]
  let score1 : Fin m → Bool → ℝ := fun _ x ↦ if x then 1 else 0
  let score0 : Fin m → Bool → ℝ := fun _ x ↦ if x then 0 else 1
  have hscore1 : ∀ (j : Fin m) (x : Bool), x ∈ (coin b).support → score1 j x ∈ Set.Icc 0 1 := by
    intro _ x _; cases x <;> simp [score1]
  have hscore0 : ∀ (j : Fin m) (x : Bool), x ∈ (coin b).support → score0 j x ∈ Set.Icc 0 1 := by
    intro _ x _; cases x <;> simp [score0]
  have hmean1 : ∑ j : Fin m, ∑ x : Bool, (coin b x).toReal * score1 j x = (m : ℝ) * (b : ℝ) := by
    simp [score1, coin_apply_toReal]
  have hmean0 : ∑ j : Fin m, ∑ x : Bool, (coin b x).toReal * score0 j x =
      (m : ℝ) * (1 - (b : ℝ)) := by
    simp [score0, coin_apply_toReal]
    ring
  have hsum0_eq : ∀ B : Fin m → Bool,
      ∑ j : Fin m, score0 j (B j) = (m : ℝ) * (1 - empiricalMean B) := by
    intro B
    unfold empiricalMean
    have hadd :
        (∑ j : Fin m, score0 j (B j)) + (∑ j : Fin m, if B j then (1 : ℝ) else 0) = (m : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin m, score0 j (B j) + (if B j then (1 : ℝ) else 0) = 1 := by
        intro j; cases B j <;> simp [score0]
      simp [h1]
    field_simp [hm_pos_r.ne']
    linarith
  by_cases hb_low : (b : ℝ) ≤ ε
  · -- Small-`b` case: empirical mean is a `(0, ε)`-approximation with prob `≥ 1 - δ`.
    have hsub : {B : Fin m → Bool |
        IsApprox α 0 (b : ℝ) (empiricalMean B) ∨ IsApprox 0 ε (b : ℝ) (empiricalMean B)}ᶜ ⊆
        {B | (1 + 1) * ((m : ℝ) * ((b : ℝ) + ε) / 2) ≤ ∑ j : Fin m, score1 j (B j)} := by
      intro B hB
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hB
      have hnot0 := hB.2
      have hmem := empiricalMean_mem_Icc hm_pos B
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hsum_eq : ∑ j : Fin m, score1 j (B j) = (m : ℝ) * empiricalMean B := by
        unfold empiricalMean score1
        field_simp [hm_pos_r.ne']
      rw [hsum_eq] at hlt
      have ha_lt : empiricalMean B < (b : ℝ) + ε := by nlinarith
      apply hnot0
      refine ⟨by linarith [hmem.1], by linarith [hmem.1, hb_low],
        by linarith [hmem.1, hb_low], by linarith [hmem.1]⟩
    have hmono : ((pi fun _ : Fin m ↦ coin b).toOuterMeasure _).toReal ≤
        ((pi fun _ : Fin m ↦ coin b).toOuterMeasure
          {B | (1 + 1) * ((m : ℝ) * ((b : ℝ) + ε) / 2) ≤ ∑ j : Fin m, score1 j (B j)}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((pi _).toOuterMeasure.mono hsub)
    have hch := pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin m ↦ coin b) score1 hscore1
      (μ := (m : ℝ) * ((b : ℝ) + ε) / 2) (δ := 1)
      (by rw [hmean1]; nlinarith only [hb_low, hm_pos_r]) zero_le_one le_rfl
    have hexp : Real.exp (-(1 ^ 2 * ((m : ℝ) * ((b : ℝ) + ε) / 2) / 3)) ≤ δ / 4 :=
      hexp_quarter _ (by nlinarith only [b.2.1, hm_eps_ge, hlog_pos, hm_pos_r])
    exact hmono.trans (hch.trans (hexp.trans (by linarith only [hδ0])))
  · push Not at hb_low
    by_cases hb_high : 1 - (b : ℝ) ≤ ε
    · -- High-`b` case (symmetric to small `b` via `1 - B_j`).
      have hsub : {B : Fin m → Bool |
          IsApprox α 0 (b : ℝ) (empiricalMean B) ∨ IsApprox 0 ε (b : ℝ) (empiricalMean B)}ᶜ ⊆
          {B | (1 + 1) * ((m : ℝ) * ((1 - (b : ℝ)) + ε) / 2) ≤ ∑ j : Fin m, score0 j (B j)} := by
        intro B hB
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hB
        have hnot0 := hB.2
        have hmem := empiricalMean_mem_Icc hm_pos B
        by_contra hlt
        simp only [Set.mem_ofPred_eq, not_le] at hlt
        rw [hsum0_eq B] at hlt
        have h1a_lt : 1 - empiricalMean B < (1 - (b : ℝ)) + ε := by nlinarith only [hlt, hm_pos_r]
        apply hnot0
        refine ⟨by linarith only [hmem.2, hb_high, h1a_lt],
          by linarith only [hmem.2, hb_high, h1a_lt],
          by linarith only [hmem.2, hb_high, h1a_lt],
          by linarith only [hmem.2, hb_high, h1a_lt]⟩
      have hmono : ((pi fun _ : Fin m ↦ coin b).toOuterMeasure _).toReal ≤
          ((pi fun _ : Fin m ↦ coin b).toOuterMeasure
            {B | (1 + 1) * ((m : ℝ) * ((1 - (b : ℝ)) + ε) / 2) ≤
              ∑ j : Fin m, score0 j (B j)}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((pi _).toOuterMeasure.mono hsub)
      have hch := pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin m ↦ coin b) score0 hscore0
        (μ := (m : ℝ) * ((1 - (b : ℝ)) + ε) / 2) (δ := 1)
        (by rw [hmean0]; nlinarith only [hb_high, hm_pos_r]) zero_le_one le_rfl
      have hexp : Real.exp (-(1 ^ 2 * ((m : ℝ) * ((1 - (b : ℝ)) + ε) / 2) / 3)) ≤ δ / 4 :=
        hexp_quarter _ (by nlinarith only [b.2.2, hm_eps_ge, hlog_pos, hm_pos_r])
      exact hmono.trans (hch.trans (hexp.trans (by linarith only [hδ0])))
    · push Not at hb_high
      -- Middle case `ε < b < 1 - ε`: empirical mean is an `(α, 0)`-approximation w.p. `≥ 1 - δ`.
      let E1 : Set (Fin m → Bool) :=
        {B | (α / 2) * (∑ j : Fin m, ∑ x : Bool, (coin b x).toReal * score1 j x) ≤
          |∑ j : Fin m, score1 j (B j) -
            ∑ j : Fin m, ∑ x : Bool, (coin b x).toReal * score1 j x|}
      let E0 : Set (Fin m → Bool) :=
        {B | (α / 2) * (∑ j : Fin m, ∑ x : Bool, (coin b x).toReal * score0 j x) ≤
          |∑ j : Fin m, score0 j (B j) -
            ∑ j : Fin m, ∑ x : Bool, (coin b x).toReal * score0 j x|}
      have hsub : {B : Fin m → Bool |
          IsApprox α 0 (b : ℝ) (empiricalMean B) ∨ IsApprox 0 ε (b : ℝ) (empiricalMean B)}ᶜ ⊆
          E1 ∪ E0 := by
        intro B hB
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hB
        by_contra hnot
        simp only [Set.mem_union, not_or, E1, E0, Set.mem_ofPred_eq, not_le, hmean1, hmean0] at hnot
        have hsum1_eq : ∑ j : Fin m, score1 j (B j) = (m : ℝ) * empiricalMean B := by
          unfold empiricalMean score1; field_simp [hm_pos_r.ne']
        rw [hsum1_eq] at hnot
        rw [hsum0_eq] at hnot
        have h1 : |empiricalMean B - (b : ℝ)| < (α / 2) * (b : ℝ) := by
          have habs : |(m : ℝ) * empiricalMean B - (m : ℝ) * (b : ℝ)| =
              (m : ℝ) * |empiricalMean B - (b : ℝ)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hm_pos_r]
          nlinarith only [hnot.1, habs, hm_pos_r]
        have h0 : |(1 - empiricalMean B) - (1 - (b : ℝ))| < (α / 2) * (1 - (b : ℝ)) := by
          have habs : |(m : ℝ) * (1 - empiricalMean B) - (m : ℝ) * (1 - (b : ℝ))| =
              (m : ℝ) * |(1 - empiricalMean B) - (1 - (b : ℝ))| := by
            rw [← mul_sub, abs_mul, abs_of_pos hm_pos_r]
          nlinarith only [hnot.2, habs, hm_pos_r]
        rw [abs_lt] at h1 h0
        apply hB.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · nlinarith only [h1.1, h1.2, hα.1, hα.2, b.2.1]
        · nlinarith only [h1.1, h1.2, hα.1, hα.2, b.2.1]
        · nlinarith only [h0.1, h0.2, hα.1, hα.2, b.2.2]
        · nlinarith only [h0.1, h0.2, hα.1, hα.2, b.2.2]
      have hunion :
          ((pi fun _ : Fin m ↦ coin b).toOuterMeasure (E1 ∪ E0)).toReal ≤
            ((pi fun _ : Fin m ↦ coin b).toOuterMeasure E1).toReal +
              ((pi fun _ : Fin m ↦ coin b).toOuterMeasure E0).toReal := by
        rw [← ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)]
        refine ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) ?_
        rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
          ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
          ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
        exact MeasureTheory.measure_union_le E1 E0
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((pi fun _ : Fin m ↦ coin b).toOuterMeasure.mono hsub)
      have hch1 :
          ((pi fun _ : Fin m ↦ coin b).toOuterMeasure E1).toReal ≤
            2 * Real.exp (-((α / 2) ^ 2 * ((m : ℝ) * (b : ℝ)) / 3)) := by
        have h := pi_sum_abs_sub_mean_ge_mul (fun _ : Fin m ↦ coin b) score1 hscore1
          (δ := α / 2) (by linarith only [hα.1]) (by linarith only [hα.2])
        exact h.trans_eq (by rw [hmean1])
      have hch0 :
          ((pi fun _ : Fin m ↦ coin b).toOuterMeasure E0).toReal ≤
            2 * Real.exp (-((α / 2) ^ 2 * ((m : ℝ) * (1 - (b : ℝ))) / 3)) := by
        have h := pi_sum_abs_sub_mean_ge_mul (fun _ : Fin m ↦ coin b) score0 hscore0
          (δ := α / 2) (by linarith only [hα.1]) (by linarith only [hα.2])
        exact h.trans_eq (by rw [hmean0])
      have he1 : Real.exp (-((α / 2) ^ 2 * ((m : ℝ) * (b : ℝ)) / 3)) ≤ δ / 4 := by
        refine hexp_quarter _ ?_
        have h1 : α ^ 2 * ε * (m : ℝ) ≤ α ^ 2 * ((m : ℝ) * (b : ℝ)) := by
          rw [mul_assoc, mul_comm ε]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb_low.le hm_pos_r.le) (sq_nonneg α)
        linarith only [h1, hm_α2ε_ge, hlog_pos]
      have he0 : Real.exp (-((α / 2) ^ 2 * ((m : ℝ) * (1 - (b : ℝ))) / 3)) ≤ δ / 4 := by
        refine hexp_quarter _ ?_
        have h1 : α ^ 2 * ε * (m : ℝ) ≤ α ^ 2 * ((m : ℝ) * (1 - (b : ℝ))) := by
          rw [mul_assoc, mul_comm ε]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb_high.le hm_pos_r.le) (sq_nonneg α)
        linarith only [h1, hm_α2ε_ge, hlog_pos]
      calc
        ((pi fun _ : Fin m ↦ coin b).toOuterMeasure
            {B | IsApprox α 0 (b : ℝ) (empiricalMean B) ∨
              IsApprox 0 ε (b : ℝ) (empiricalMean B)}ᶜ).toReal
          ≤ ((pi fun _ : Fin m ↦ coin b).toOuterMeasure (E1 ∪ E0)).toReal := hmono
        _ ≤ ((pi fun _ : Fin m ↦ coin b).toOuterMeasure E1).toReal +
              ((pi fun _ : Fin m ↦ coin b).toOuterMeasure E0).toReal := hunion
        _ ≤ 2 * Real.exp (-((α / 2) ^ 2 * ((m : ℝ) * (b : ℝ)) / 3)) +
              2 * Real.exp (-((α / 2) ^ 2 * ((m : ℝ) * (1 - (b : ℝ))) / 3)) :=
            add_le_add hch1 hch0
        _ ≤ 2 * (δ / 4) + 2 * (δ / 4) := by linarith [he1, he0]
        _ = δ := by ring

/-- Empirical marginal estimates computed from `m` iid samples of an unknown product
distribution `μ`. -/
noncomputable def empiricalMarginals {m n k : ℕ} (samples : Fin m → Input n k) :
    Fin k → Fin n → ℝ :=
  fun ℓ i ↦ empiricalMean (fun r : Fin m ↦ samples r ℓ i)

/-- **Theorem 1** (`paper.md:35`): Given `δ ∈ (0, 1)` and
`m = ⌈1600 * n^(1/k) * ln (4 * n * k / δ)⌉ = O(n^(1/k) * log (n * k / δ))` iid samples from an
unknown product distribution `μ` (for `n ≥ 2, k ≥ 1`), the algorithm outputs a zero-error
two-round coordinator-model protocol `Π` for set intersection such that with probability at least
`1 - δ` over the samples, `Π` has expected communication cost at most
`40 * k * n^(1 - 1/k) * (E[|S|] + 1)^(1/k) * log₂ n` on inputs drawn from `μ`. -/
theorem theorem1_learning_intersection {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (μ : ProductDist n k) :
    let m := approxSampleCount (1 / 4) ((n : ℝ) ^ (-(1 / (k : ℝ)))) (δ / ((n : ℝ) * (k : ℝ)))
    let learner : (Fin m → Input n k) →
        CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool) :=
      fun samples ↦ baseProtocol hk (empiricalMarginals samples)
    (∀ samples, (learner samples).IsZeroError intersection ∧ (learner samples).HasRoundBound 2) ∧
    (m : ℝ) ≤ 1600 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (4 * (n : ℝ) * (k : ℝ) / δ) + 1 ∧
    1 - δ ≤
      ((iid μ.toPMF m).toOuterMeasure
        {samples | (learner samples).expectedCost μ.toPMF ≤
          40 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n}).toReal := by
  intro m learner
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  set ε : ℝ := (n : ℝ) ^ (-(1 / (k : ℝ)))
  set δ' : ℝ := δ / ((n : ℝ) * (k : ℝ))
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.rpow_pos_of_pos hn_pos _, ?_⟩
    simp only [ε]
    rw [Real.rpow_neg hn_pos.le, inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by positivity)
  have hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hδ.1 (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [hδ.2]
  have hm_ub : (m : ℝ) ≤
      1600 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (4 * (n : ℝ) * (k : ℝ) / δ) + 1 := by
    have hceil : (m : ℝ) < 100 / ((1 / 4 : ℝ) ^ 2 * ε) * Real.log (4 / δ') + 1 :=
      Nat.ceil_lt_add_one (by
        have hlog_pos : 0 < Real.log (4 / δ') :=
          Real.log_pos (by rw [one_lt_div hδ'.1]; linarith [hδ'.2])
        positivity)
    have hEq1 : 100 / ((1 / 4 : ℝ) ^ 2 * ε) = 1600 * (n : ℝ) ^ (1 / (k : ℝ)) := by
      simp only [ε, Real.rpow_neg hn_pos.le]
      field_simp
      ring
    have hEq2 : 4 / δ' = 4 * (n : ℝ) * (k : ℝ) / δ := by
      simp only [δ']
      field_simp [hδ.1.ne', hn_pos.ne', hk_pos.ne']
    rw [hEq1, hEq2] at hceil
    exact hceil.le
  refine ⟨fun samples ↦ ⟨baseProtocol_isZeroError hk _, fun X ↦
    (baseProtocolOn_rounds hk Finset.univ _ X).le⟩, hm_ub, ?_⟩
  have hlog_pos : 0 < Real.log (4 / δ') :=
    Real.log_pos (by rw [one_lt_div hδ'.1]; linarith [hδ'.2])
  have hm_pos : 0 < m :=
    Nat.ceil_pos.mpr (by positivity)
  -- Show that whenever all marginals are `(1/4, ε)`-approximated, Theorem 11 gives the cost bound.
  have hgood_imp : ∀ samples : Fin m → Input n k,
      (∀ ℓ i, IsApprox (1 / 4) 0 (marginal μ ℓ i) (empiricalMarginals samples ℓ i) ∨
        IsApprox 0 ε (marginal μ ℓ i) (empiricalMarginals samples ℓ i)) →
      (learner samples).expectedCost μ.toPMF ≤
        40 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
    intro samples hgood
    have hma : IsMarginalApprox (1 / 4) ε μ (empiricalMarginals samples) := by
      intro ℓ i
      have hmem := empiricalMean_mem_Icc hm_pos (fun r ↦ samples r ℓ i)
      refine ⟨hmem, ?_⟩
      rcases hgood ℓ i with h1 | h2
      · exact isApprox_mono hmem le_rfl hε.1.le h1
      · exact isApprox_mono hmem (by norm_num) le_rfl h2
    have h11 := (theorem11_baseProtocol hn hk μ (by norm_num) (by norm_num) hε.1.le hma).2.2
    have hlog1 : 1 ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]
      simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    have hS_nn : 0 ≤ expectedIntersectionSize μ.toPMF := by
      rw [expectedIntersectionSize_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ expectedIntersectionBit_nonneg μ.toPMF i
    have hS1_ge : 1 ≤ (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hS_le : (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) ≤
        (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow hS_nn (by linarith) (by positivity)
    have hn_rpow_ge : 1 ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      have hexp : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hk_pos]
        exact_mod_cast hk
      exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hexp
    have hεn : ε * (n : ℝ) = (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      simp only [ε]
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
    have hratio : (1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) = 5 / 3 := by norm_num
    rw [hratio] at h11
    have hrew : 2 * ε * (k : ℝ) * (n : ℝ) = 2 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      rw [← hεn]; ring
    rw [hrew] at h11
    have hkn_nn : 0 ≤ (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by positivity
    have hinner :
        (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) +
          2 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
        3 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hS_le hkn_nn
      have h2 := mul_le_mul_of_nonneg_left hS1_ge
        (show 0 ≤ 2 * ((k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ))) by positivity)
      linarith
    have h3k : 3 * (k : ℝ) ≤
        5 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
      have hprod1 : 1 ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
        nlinarith [mul_le_mul hn_rpow_ge hS1_ge zero_le_one (by positivity)]
      nlinarith
    have hmain :
        7 * (5 / 3 : ℝ) *
          ((k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) +
            2 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ))) * Real.logb 2 n ≤
        35 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
      nlinarith
    linarith
  -- Union bound over all `k * n` pairs `(ℓ, i)` via Lemma 14.
  have hcompl := toOuterMeasure_toReal_add_compl (iid μ.toPMF m)
    {samples | (learner samples).expectedCost μ.toPMF ≤
      40 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
        (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n}
  suffices hfail :
      ((iid μ.toPMF m).toOuterMeasure
        {samples | (learner samples).expectedCost μ.toPMF ≤
          40 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n}ᶜ).toReal ≤
        δ by
    linarith
  let badAt (p : Fin k × Fin n) : Set (Fin m → Input n k) :=
    {samples | ¬ (IsApprox (1 / 4) 0 (marginal μ p.1 p.2) (empiricalMarginals samples p.1 p.2) ∨
      IsApprox 0 ε (marginal μ p.1 p.2) (empiricalMarginals samples p.1 p.2))}
  have hsub_union :
      {samples | (learner samples).expectedCost μ.toPMF ≤
          40 * (k : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n}ᶜ ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin k × Fin n)), badAt p := by
    intro samples hfail_s
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hfail_s
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, badAt, Set.mem_ofPred_eq, not_exists,
      not_not] at hnot
    exact hfail_s (hgood_imp samples fun ℓ i ↦ hnot (ℓ, i) trivial)
  have hEach : ∀ p : Fin k × Fin n, ((iid μ.toPMF m).toOuterMeasure (badAt p)).toReal ≤ δ' := by
    intro ⟨ℓ, i⟩
    let proj : (Fin m → Input n k) → (Fin m → Bool) := fun samples r ↦ samples r ℓ i
    let b : unitInterval := ⟨marginal μ ℓ i, marginal_nonneg μ ℓ i, marginal_le_one μ ℓ i⟩
    have hmap_single : μ.toPMF.map (fun X : Input n k ↦ X ℓ i) = coin b := by
      apply ext_bool
      have h1 : (μ.toPMF.map (fun X : Input n k ↦ X ℓ i)) true =
          ((μ ℓ).map (fun x : Fin n → Bool ↦ x i)) true := by
        rw [show (fun X : Input n k ↦ X ℓ i) = (fun x : Fin n → Bool ↦ x i) ∘ (fun X ↦ X ℓ) from
          rfl, ← PMF.map_comp, ProductDist.toPMF_eq_pi, pi_map_eval]
      rw [h1, coin_apply, ite_eq_left rfl]
      dsimp only [b]
      rw [marginal_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    have hmap_iid : (iid μ.toPMF m).map proj = iid (coin b) m := by
      rw [← hmap_single, iid_map]
    let badBool : Set (Fin m → Bool) :=
      {B | IsApprox (1 / 4) 0 (b : ℝ) (empiricalMean B) ∨
        IsApprox 0 ε (b : ℝ) (empiricalMean B)}ᶜ
    have hpre : badAt (ℓ, i) = proj ⁻¹' badBool := rfl
    have hmeas_eq : (iid μ.toPMF m).toOuterMeasure (badAt (ℓ, i)) =
        (iid (coin b) m).toOuterMeasure badBool := by
      rw [hpre, ← hmap_iid, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _
        (Set.to_countable _).measurableSet,
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
        ← PMF.toMeasure_map _ _ (measurable_of_countable _),
        MeasureTheory.Measure.map_apply (measurable_of_countable _)
          (Set.to_countable _).measurableSet]
    rw [hmeas_eq]
    have hL14 := lemma14_approxBernoulli (b := b) (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1) hε hδ'
    have hadd := toOuterMeasure_toReal_add_compl (iid (coin b) m)
      {B | IsApprox (1 / 4) 0 (b : ℝ) (empiricalMean B) ∨ IsApprox 0 ε (b : ℝ) (empiricalMean B)}
    linarith
  have hunion_le :
      ((iid μ.toPMF m).toOuterMeasure
        (⋃ p ∈ (Finset.univ : Finset (Fin k × Fin n)), badAt p)).toReal ≤
      ∑ p : Fin k × Fin n, ((iid μ.toPMF m).toOuterMeasure (badAt p)).toReal := by
    rw [← ENNReal.toReal_sum (fun p _ ↦ toOuterMeasure_ne_top _ _)]
    refine ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun p _ ↦ toOuterMeasure_ne_top _ _) ?_
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
    simp_rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
    exact MeasureTheory.measure_biUnion_finset_le Finset.univ badAt
  calc
    ((iid μ.toPMF m).toOuterMeasure _).toReal
        ≤ ((iid μ.toPMF m).toOuterMeasure
            (⋃ p ∈ (Finset.univ : Finset (Fin k × Fin n)), badAt p)).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            ((iid μ.toPMF m).toOuterMeasure.mono hsub_union)
    _ ≤ ∑ p : Fin k × Fin n, ((iid μ.toPMF m).toOuterMeasure (badAt p)).toReal := hunion_le
    _ ≤ ∑ _p : Fin k × Fin n, δ' := Finset.sum_le_sum fun p _ ↦ hEach p
    _ = ((k * n : ℕ) : ℝ) * δ' := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = δ := by
          simp only [δ', Nat.cast_mul]
          field_simp [hn_pos.ne', hk_pos.ne']

end Papers.lipics_icalp_2023_95

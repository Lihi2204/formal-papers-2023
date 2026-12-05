module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.BiasedNoise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C (Part 2): Explicit biased-noise lower bound and typical-set test

This module proves the explicit biased-noise total variation distance lower bound
(`thm_biased_noise_explicit`), used in `BiasedNoiseAsymptotic.lean` to prove Theorem C.2.

Because the conditioning step in the paper's Claim C.4 (`eq:likely_y-fixed`) has a gap (witnessed
by `counterexample_likely_yFixed_entropy_bound` in `BiasedNoise.lean`), we prove Theorem C.2 using:
1. A uniform second-moment bound `E[(-log₂ p_b(B_b))²] ≤ 72` valid for ALL biases `|b| < 1/2`,
   yielding a Chebyshev concentration bound on independent sums of bit surprisals;
2. The typical-set statistical test `testTFHeavy` collecting images of `(w, y)` with at least
   `N_F` `y`-fixed blocks whose reduced probability (omitting `N_F` canonical `y`-fixed bits)
   exceeds `2^{-(2m - t)}`, giving `|testTFHeavy| ≤ 2^{2m - t}` directly without entropy
   conditioning;
3. Combining `testTM`, `testTFHeavy`, `prob_cond_wrong_ge_of_good`, and `lem_high_bias_bound`
   across the high-bias and low-bias regimes.
-/

namespace Papers.arxiv_2301_00995

public section

open Finset

/-! ### Bit surprisal, uniform second-moment bound, and Chebyshev inequality -/

/-- Single-bit probability under `bernoulliPMF b`: `1/2 - b` for `true`, `1/2 + b` for `false`. -/
@[expose] noncomputable def bitProb (b : ℝ) (x : Bool) : ℝ :=
  if x then 1 / 2 - b else 1 / 2 + b

/-- Base-2 surprisal `-log₂(p_b(x))` of a single biased bit `x`. -/
@[expose] noncomputable def surprisalBit (b : ℝ) (x : Bool) : ℝ :=
  -Real.log (bitProb b x) / Real.log 2

theorem bitProb_pos {b : ℝ} (hb : |b| < 1 / 2) (x : Bool) : 0 < bitProb b x := by
  have hab := abs_lt.mp hb
  cases x <;> simp only [bitProb, ↓reduceIte, Bool.false_eq_true] <;> linarith

theorem bitProb_le_one {b : ℝ} (hb : |b| ≤ 1 / 2) (x : Bool) : bitProb b x ≤ 1 := by
  have hab := abs_le.mp hb
  cases x <;> simp only [bitProb, ↓reduceIte, Bool.false_eq_true] <;> linarith

theorem bitProb_sum (b : ℝ) : bitProb b false + bitProb b true = 1 := by
  simp only [bitProb, ↓reduceIte, Bool.false_eq_true]; ring

theorem iidBernoulliPMF_apply_toReal {m : ℕ} {b : ℝ} (hb : |b| ≤ 1 / 2) (u : Fin m → Bool) :
    (iidBernoulliPMF m b hb u).toReal = ∏ j : Fin m, bitProb b (u j) := by
  rw [iidBernoulliPMF_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [bernoulliPMF_apply_toReal]; rfl

theorem mean_surprisalBit {b : ℝ} (_hb : |b| < 1 / 2) :
    bitProb b false * surprisalBit b false + bitProb b true * surprisalBit b true =
      bernoulliEntropy b := by
  unfold surprisalBit bitProb; simp only [bernoulliEntropy_eq]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 / 2 + b) = 1 / 2 - b by ring, Real.negMulLog, Real.negMulLog]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private theorem log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Elementary uniform bound: for all `p ∈ (0, 1]`, `p * (-Real.log p / Real.log 2)^2 ≤ 36`. -/
private theorem mul_surprisal_sq_le_36 {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (-Real.log p / Real.log 2) ^ 2 ≤ 36 := by
  set r : ℝ := Real.sqrt (Real.sqrt p)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp0)
  have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hp1)
  have hr4 : r ^ 4 = p := by
    have hsq1 : r ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [hsq1]
      _ = p := Real.sq_sqrt hp0.le
  have hlog_le : -Real.log p ≤ 4 * r⁻¹ := by
    have h1 : -Real.log p = 4 * Real.log r⁻¹ := by
      rw [← hr4, Real.log_pow, Real.log_inv]; ring
    have h2 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    linarith
  have hlog_nn : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  have hsq : (-Real.log p) ^ 2 ≤ 16 * (r⁻¹) ^ 2 := by
    have := mul_self_le_mul_self hlog_nn hlog_le
    nlinarith
  have hmul : p * (-Real.log p) ^ 2 ≤ 16 := by
    calc p * (-Real.log p) ^ 2
        ≤ r ^ 4 * (16 * (r⁻¹) ^ 2) := by
          rw [hr4]; exact mul_le_mul_of_nonneg_left hsq hp0.le
      _ = 16 * r ^ 2 := by field_simp [ne_of_gt hr_pos]
      _ ≤ 16 * 1 ^ 2 := by nlinarith
      _ = 16 := by ring
  have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_two_thirds]
  have hlog2_sq : (4 / 9 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith [log_two_gt_two_thirds]
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (Real.log 2) ^ 2)]
  nlinarith

/-- Uniform second-moment bound: `E[(-log₂ p_b(B_b))²] ≤ 72` for ALL biases `|b| < 1/2`. -/
theorem secondMoment_surprisalBit_le {b : ℝ} (hb : |b| < 1 / 2) :
    bitProb b false * (surprisalBit b false) ^ 2 +
      bitProb b true * (surprisalBit b true) ^ 2 ≤ 72 := by
  have h0 := mul_surprisal_sq_le_36 (bitProb_pos hb false) (bitProb_le_one hb.le false)
  have h1 := mul_surprisal_sq_le_36 (bitProb_pos hb true) (bitProb_le_one hb.le true)
  unfold surprisalBit
  linarith

/-- Expectation of a single-coordinate function under `iidBernoulliPMF`. -/
private theorem sum_iidBernoulli_single {m : ℕ} (b : ℝ) (j : Fin m) (g : Bool → ℝ) :
    ∑ u : Fin m → Bool, (∏ r : Fin m, bitProb b (u r)) * g (u j) =
      bitProb b false * g false + bitProb b true * g true := by
  let F : Fin m → Bool → ℝ := fun r c => if r = j then bitProb b c * g c else bitProb b c
  have hlhs : ∀ u : Fin m → Bool,
      (∏ r : Fin m, bitProb b (u r)) * g (u j) = ∏ r : Fin m, F r (u r) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun r => bitProb b (u r)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun r => F r (u r)) (Finset.mem_univ j)]
    have hrest : ∏ r ∈ Finset.univ.erase j, F r (u r) =
        ∏ r ∈ Finset.univ.erase j, bitProb b (u r) :=
      Finset.prod_congr rfl fun r hr => by
        simp [F, (Finset.mem_erase.mp hr).1]
    rw [hrest]
    simp only [F, ↓reduceIte]
    ring
  simp_rw [hlhs, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ r ∈ Finset.univ.erase j, ∑ c : Bool, F r c = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    simp [F, (Finset.mem_erase.mp hr).1, add_comm, bitProb_sum]
  rw [hrest, mul_one, Fintype.sum_bool]
  simp [F, add_comm]

/-- Expectation of a product of two distinct-coordinate functions under `iidBernoulliPMF`. -/
private theorem sum_iidBernoulli_pair {m : ℕ} (b : ℝ) {j k : Fin m} (hjk : j ≠ k)
    (g h : Bool → ℝ) :
    ∑ u : Fin m → Bool, (∏ r : Fin m, bitProb b (u r)) * (g (u j) * h (u k)) =
      (bitProb b false * g false + bitProb b true * g true) *
      (bitProb b false * h false + bitProb b true * h true) := by
  let F : Fin m → Bool → ℝ := fun r c =>
    if r = j then bitProb b c * g c
    else if r = k then bitProb b c * h c
    else bitProb b c
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  have hlhs : ∀ u : Fin m → Bool,
      (∏ r : Fin m, bitProb b (u r)) * (g (u j) * h (u k)) = ∏ r : Fin m, F r (u r) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun r => bitProb b (u r)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) (fun r => bitProb b (u r)) hk_mem,
      ← Finset.mul_prod_erase Finset.univ (fun r => F r (u r)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) (fun r => F r (u r)) hk_mem]
    have hrest : ∏ r ∈ (Finset.univ.erase j).erase k, F r (u r) =
        ∏ r ∈ (Finset.univ.erase j).erase k, bitProb b (u r) :=
      Finset.prod_congr rfl fun r hr => by
        have h1 : r ≠ k := (Finset.mem_erase.mp hr).1
        have h2 : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [F, h1, h2]
    rw [hrest]
    simp only [F, ↓reduceIte, hjk.symm]
    ring
  simp_rw [hlhs, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
  have hrest : ∏ r ∈ (Finset.univ.erase j).erase k, ∑ c : Bool, F r c = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have h1 : r ≠ k := (Finset.mem_erase.mp hr).1
    have h2 : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [F, h1, h2, add_comm, bitProb_sum]
  rw [hrest, mul_one, Fintype.sum_bool, Fintype.sum_bool]
  simp only [F, ↓reduceIte, hjk.symm]
  ring

/-- Chebyshev concentration inequality for the sum of bit surprisals over any coordinate subset
`S ⊆ Fin m` under `iidBernoulliPMF m b`:
`Pr[|∑_{j ∈ S} surprisalBit b (u j) - |S| * H(b)| ≥ t] ≤ 72 * |S| / t²`. -/
theorem chebyshev_sum_surprisal {m : ℕ} (S : Finset (Fin m)) (b : ℝ) (hb : |b| < 1 / 2)
    {t : ℝ} (ht : 0 < t) :
    ((iidBernoulliPMF m b hb.le).toOuterMeasure
      {u : Fin m → Bool |
        t ≤ |∑ j ∈ S, surprisalBit b (u j) - (S.card : ℝ) * bernoulliEntropy b|}).toReal ≤
      72 * (S.card : ℝ) / t ^ 2 := by
  classical
  let μ : ℝ := bernoulliEntropy b
  let X : Bool → ℝ := fun c => surprisalBit b c - μ
  have hXmean : bitProb b false * X false + bitProb b true * X true = 0 := by
    have h1 := mean_surprisalBit hb
    have h2 := bitProb_sum b
    calc bitProb b false * X false + bitProb b true * X true
        = (bitProb b false * surprisalBit b false + bitProb b true * surprisalBit b true) -
            (bitProb b false + bitProb b true) * μ := by simp only [X]; ring
      _ = 0 := by rw [h1, h2]; simp [μ]
  have hXsq : bitProb b false * (X false) ^ 2 + bitProb b true * (X true) ^ 2 ≤ 72 := by
    have h1 := secondMoment_surprisalBit_le hb
    have h2 := mean_surprisalBit hb
    have h3 := bitProb_sum b
    have hexp : bitProb b false * (X false) ^ 2 + bitProb b true * (X true) ^ 2 =
        (bitProb b false * (surprisalBit b false) ^ 2 +
          bitProb b true * (surprisalBit b true) ^ 2) - μ ^ 2 := by
      simp only [X]
      calc bitProb b false * (surprisalBit b false - μ) ^ 2 +
            bitProb b true * (surprisalBit b true - μ) ^ 2
          = (bitProb b false * (surprisalBit b false) ^ 2 +
              bitProb b true * (surprisalBit b true) ^ 2) -
            2 * μ * (bitProb b false * surprisalBit b false +
              bitProb b true * surprisalBit b true) +
            μ ^ 2 * (bitProb b false + bitProb b true) := by ring
        _ = (bitProb b false * (surprisalBit b false) ^ 2 +
              bitProb b true * (surprisalBit b true) ^ 2) - μ ^ 2 := by
            rw [h2, h3]; ring
    nlinarith [sq_nonneg μ]
  -- Variance of ∑_{j ∈ S} X (u j) is ≤ 72 * |S|
  have hvar : ∑ u : Fin m → Bool,
      (∏ r : Fin m, bitProb b (u r)) * (∑ j ∈ S, X (u j)) ^ 2 ≤ 72 * (S.card : ℝ) := by
    have hexpand : ∀ u : Fin m → Bool,
        (∏ r : Fin m, bitProb b (u r)) * (∑ j ∈ S, X (u j)) ^ 2 =
          ∑ j ∈ S, ∑ k ∈ S, (∏ r : Fin m, bitProb b (u r)) * (X (u j) * X (u k)) := by
      intro u
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ S,
        ∑ u : Fin m → Bool, ∑ k ∈ S, (∏ r : Fin m, bitProb b (u r)) * (X (u j) * X (u k)) =
          bitProb b false * (X false) ^ 2 + bitProb b true * (X true) ^ 2 := by
      intro j hj
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hj]
      have hoff : ∑ k ∈ S.erase j,
          ∑ u : Fin m → Bool, (∏ r : Fin m, bitProb b (u r)) * (X (u j) * X (u k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [sum_iidBernoulli_pair b (Finset.mem_erase.mp hk).1.symm X X, hXmean, mul_zero]
      rw [hoff, add_zero]
      have hdiag : ∀ u : Fin m → Bool,
          (∏ r : Fin m, bitProb b (u r)) * (X (u j) * X (u j)) =
            (∏ r : Fin m, bitProb b (u r)) * (X (u j)) ^ 2 := fun u => by rw [sq]
      simp_rw [hdiag]
      exact sum_iidBernoulli_single b j (fun c => (X c) ^ 2)
    calc ∑ j ∈ S, ∑ u : Fin m → Bool, ∑ k ∈ S,
            (∏ r : Fin m, bitProb b (u r)) * (X (u j) * X (u k))
        = ∑ _j ∈ S, (bitProb b false * (X false) ^ 2 + bitProb b true * (X true) ^ 2) :=
            Finset.sum_congr rfl hinner
      _ ≤ ∑ _j ∈ S, (72 : ℝ) := Finset.sum_le_sum fun _ _ => hXsq
      _ = 72 * (S.card : ℝ) := by simp [mul_comm]
  -- Markov's inequality on the event set
  let E : Finset (Fin m → Bool) := Finset.univ.filter fun u =>
    t ≤ |∑ j ∈ S, surprisalBit b (u j) - (S.card : ℝ) * μ|
  have hmeas : ((iidBernoulliPMF m b hb.le).toOuterMeasure (E : Set (Fin m → Bool))).toReal =
      ∑ u ∈ E, (∏ r : Fin m, bitProb b (u r)) := by
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ u)]
    exact Finset.sum_congr rfl fun u _ => iidBernoulliPMF_apply_toReal hb.le u
  have hEqSet : {u : Fin m → Bool |
      t ≤ |∑ j ∈ S, surprisalBit b (u j) - (S.card : ℝ) * bernoulliEntropy b|} =
      (E : Set (Fin m → Bool)) := by
    ext u; simp [E, μ]
  rw [hEqSet, hmeas, le_div_iff₀ (by positivity : 0 < t ^ 2)]
  calc (∑ u ∈ E, (∏ r : Fin m, bitProb b (u r))) * t ^ 2
      = ∑ u ∈ E, (∏ r : Fin m, bitProb b (u r)) * t ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ u ∈ E, (∏ r : Fin m, bitProb b (u r)) * (∑ j ∈ S, X (u j)) ^ 2 := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hprob_nn : 0 ≤ ∏ r : Fin m, bitProb b (u r) :=
          Finset.prod_nonneg fun r _ => (bitProb_pos hb (u r)).le
        have hsum_eq : ∑ j ∈ S, X (u j) = ∑ j ∈ S, surprisalBit b (u j) - (S.card : ℝ) * μ := by
          simp only [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hge : t ≤ |∑ j ∈ S, X (u j)| := by
          rw [hsum_eq]; exact (Finset.mem_filter.mp hu).2
        have hsq : t ^ 2 ≤ (∑ j ∈ S, X (u j)) ^ 2 := by
          nlinarith [sq_abs (∑ j ∈ S, X (u j))]
        exact mul_le_mul_of_nonneg_left hsq hprob_nn
    _ ≤ ∑ u : Fin m → Bool, (∏ r : Fin m, bitProb b (u r)) * (∑ j ∈ S, X (u j)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun u =>
          mul_nonneg (Finset.prod_nonneg fun r _ => (bitProb_pos hb (u r)).le) (sq_nonneg _)
    _ ≤ 72 * (S.card : ℝ) := hvar

/-! ### Typical-set statistical test `testTFHeavy` (replaces Claim C.4's `T_F'`) -/

section HeavyTest

variable {ℓ m : ℕ} {f : (Fin ℓ → Bool) → Fin (2 * m + 0 + 1) → Bool}
variable (D : ForestDecomposition (m := m) (extra := 0) f)

/-- Canonical subset of `N_F` `y`-fixed blocks when `N_F ≤ D.numYFixed y` (empty otherwise). -/
@[expose] noncomputable def canonFixed (N_F : ℕ)
    (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) : Finset (Fin D.s) := by
  classical
  exact if h : N_F ≤ (Finset.univ.filter fun i : Fin D.s => D.isYFixed y i).card then
    (Finset.exists_subset_card_eq h).choose
  else ∅

theorem canonFixed_subset (N_F : ℕ) (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) :
    ∀ i ∈ canonFixed D N_F y, D.isYFixed y i := by
  classical
  intro i hi
  unfold canonFixed at hi
  split_ifs at hi with h
  · exact (Finset.mem_filter.mp ((Finset.exists_subset_card_eq h).choose_spec.1 hi)).2
  · simp at hi

theorem canonFixed_card {N_F : ℕ} {y : {k : Fin ℓ // k ∉ D.wSet} → Bool}
    (hy : N_F ≤ D.numYFixed y) : (canonFixed D N_F y).card = N_F := by
  classical
  unfold canonFixed
  have h : N_F ≤ (Finset.univ.filter fun i : Fin D.s => D.isYFixed y i).card := by
    simpa [ForestDecomposition.numYFixed_eq] using hy
  simp only [h, ↓reduceDIte]
  exact (Finset.exists_subset_card_eq h).choose_spec.2

private theorem prod_bitProb_inputEquiv (b : ℝ)
    (w : Fin D.s → Bool) (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) :
    ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) =
      (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
        ∏ i : Fin D.s, bitProb b (w i) := by
  classical
  rw [← Finset.prod_mul_prod_compl D.wSet, mul_comm]
  congr 1
  · rw [← Finset.prod_attach (D.wSetᶜ)]
    refine Finset.prod_bij (fun k _ => ⟨k.1, Finset.mem_compl.mp k.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {k : Fin ℓ // k ∉ D.wSet} => x.1) h))
      (fun k _ => ⟨⟨k.1, Finset.mem_compl.mpr k.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun k _ => by rw [D.inputEquiv_symm_notMem w y (Finset.mem_compl.mp k.2)])
  · change ∏ r ∈ Finset.univ.map D.wIdx, bitProb b (D.inputEquiv.symm (w, y) r) = _
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => by rw [D.inputEquiv_symm_wIdx]

/-- Reduced input probability omitting the `N_F` canonical `y`-fixed coordinates
`canonFixed D N_F y`. -/
@[expose] noncomputable def reducedProb (N_F : ℕ) (b : ℝ)
    (w : Fin D.s → Bool) (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) : ℝ :=
  (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
    ∏ i ∈ (canonFixed D N_F y)ᶜ, bitProb b (w i)

/-- If `w₁` and `w₂` agree outside `canonFixed D N_F y`, then `f` produces the same output on
`(w₁, y)` and `(w₂, y)` because every coordinate in `canonFixed D N_F y` is `y`-fixed. -/
theorem eval_eq_of_agree_outside_canonFixed {N_F : ℕ}
    (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) {w₁ w₂ : Fin D.s → Bool}
    (hagree : ∀ i : Fin D.s, i ∉ canonFixed D N_F y → w₁ i = w₂ i) :
    f (D.inputEquiv.symm (w₁, y)) = f (D.inputEquiv.symm (w₂, y)) := by
  funext o
  by_cases h2m : 2 * m ≤ o.1
  · exact D.eval_wire_eq_of_no_wDep y o (fun i => D.no_dep_extra_last i o h2m) w₁ w₂
  · by_cases hom : o.1 < m
    · let v : Fin m := ⟨o.1, hom⟩
      have ho_eq : o = treeEdgeWire m 0 v := Fin.ext rfl
      rw [ho_eq]
      by_cases hv : ∃ i : Fin D.s, v ∈ D.verts i
      · obtain ⟨i, hvi⟩ := hv
        have h1 := congrArg Prod.fst (D.eval_block_eq y i w₁ hvi)
        have h2 := congrArg Prod.fst (D.eval_block_eq y i w₂ hvi)
        dsimp only at h1 h2
        rw [h1, h2]
        by_cases hic : i ∈ canonFixed D N_F y
        · have hfix : D.isYFixed y i := canonFixed_subset D N_F y i hic
          cases w₁ i <;> cases w₂ i <;> simp [hfix v hvi]
        · rw [hagree i hic]
      · push Not at hv
        exact D.eval_wire_eq_of_no_wDep y _ (fun i => (D.no_dep_outside i v hv).1) w₁ w₂
    · let v : Fin m := ⟨o.1 - m, by omega⟩
      have ho_eq : o = treeVertexWire m 0 v := Fin.ext (by simp [treeVertexWire_eq, v]; omega)
      rw [ho_eq]
      by_cases hv : ∃ i : Fin D.s, v ∈ D.verts i
      · obtain ⟨i, hvi⟩ := hv
        have h1 := congrArg Prod.snd (D.eval_block_eq y i w₁ hvi)
        have h2 := congrArg Prod.snd (D.eval_block_eq y i w₂ hvi)
        dsimp only at h1 h2
        rw [h1, h2]
        by_cases hic : i ∈ canonFixed D N_F y
        · have hfix : D.isYFixed y i := canonFixed_subset D N_F y i hic
          cases w₁ i <;> cases w₂ i <;> simp [hfix v hvi]
        · rw [hagree i hic]
      · push Not at hv
        exact D.eval_wire_eq_of_no_wDep y _ (fun i => (D.no_dep_outside i v hv).2) w₁ w₂

/-- The typical-set test `testTFHeavy`: outputs `z` realized by some `(w, y)` with
`D.numYFixed y ≥ N_F` and `reducedProb D N_F b w y ≥ 2^{-(2m - t)}`. -/
@[expose] noncomputable def testTFHeavy (N_F : ℕ) (b : ℝ) (t : ℝ) :
    Finset (Fin (2 * m + 0 + 1) → Bool) := by
  classical
  exact Finset.univ.filter fun z =>
    ∃ (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (w : Fin D.s → Bool),
      N_F ≤ D.numYFixed y ∧
      (2 : ℝ) ^ (-((2 * m : ℝ) - t)) ≤ reducedProb D N_F b w y ∧
      f (D.inputEquiv.symm (w, y)) = z

/-- Cardinality bound `|testTFHeavy| ≤ 2^{2m - t}`: proved directly by summing reduced
probabilities over the Sigma space of `(y, w|_{∉ canonFixed y})`, with zero entropy conditioning. -/
theorem card_testTFHeavy_le (N_F : ℕ) {b : ℝ} (hb : |b| < 1 / 2) (t : ℝ) :
    ((testTFHeavy D N_F b t).card : ℝ) ≤ (2 : ℝ) ^ ((2 * m : ℝ) - t) := by
  classical
  let YTy := {k : Fin ℓ // k ∉ D.wSet} → Bool
  let RestTy (y : YTy) := {i : Fin D.s // i ∉ canonFixed D N_F y} → Bool
  let padW (y : YTy) (r : RestTy y) : Fin D.s → Bool :=
    fun i => if h : i ∉ canonFixed D N_F y then r ⟨i, h⟩ else false
  let rProb (p : Σ y : YTy, RestTy y) : ℝ :=
    (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (p.1 k)) *
      ∏ i : {i : Fin D.s // i ∉ canonFixed D N_F p.1}, bitProb b (p.2 i)
  have hrProb_eq : ∀ (y : YTy) (w : Fin D.s → Bool),
      rProb ⟨y, fun i => w i.1⟩ = reducedProb D N_F b w y := by
    intro y w
    simp only [rProb, reducedProb]
    congr 1
    rw [← Finset.prod_attach ((canonFixed D N_F y)ᶜ)]
    refine Finset.prod_bij (fun i _ => ⟨i.1, Finset.mem_compl.mpr i.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (by simpa [Subtype.ext_iff] using h))
      (fun a _ => ⟨⟨a.1, Finset.mem_compl.mp a.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  -- Sum of rProb over all ⟨y, r⟩ equals 1
  have hsum_one : ∑ p : (Σ y : YTy, RestTy y), rProb p = 1 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ y : YTy, ∑ r : RestTy y, rProb ⟨y, r⟩ =
        ∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k) := by
      intro y
      simp only [rProb, ← Finset.mul_sum]
      rw [← Fintype.prod_sum]
      have h1 : ∏ _i : {i : Fin D.s // i ∉ canonFixed D N_F y},
          (∑ c : Bool, bitProb b c) = 1 :=
        Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool, add_comm, bitProb_sum]
      rw [h1, mul_one]
    simp_rw [hinner]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool, add_comm, bitProb_sum]
  -- Pick an injective witness map z ↦ ⟨y_z, wRest_z⟩ for z ∈ testTFHeavy
  have hex : ∀ z ∈ testTFHeavy D N_F b t,
      ∃ p : (Σ y : YTy, RestTy y),
        (2 : ℝ) ^ (-((2 * m : ℝ) - t)) ≤ rProb p ∧
        f (D.inputEquiv.symm (padW p.1 p.2, p.1)) = z := by
    intro z hz
    obtain ⟨y, w, _, hrp, hfz⟩ := (Finset.mem_filter.mp hz).2
    refine ⟨⟨y, fun i => w i.1⟩, ?_, ?_⟩
    · rw [hrProb_eq]; exact hrp
    · rw [← hfz]
      exact eval_eq_of_agree_outside_canonFixed D (N_F := N_F) y fun i hi => by
        simp [padW, hi]
  let witness : (z : Fin (2 * m + 0 + 1) → Bool) → (Σ y : YTy, RestTy y) :=
    fun z => if hz : z ∈ testTFHeavy D N_F b t then (hex z hz).choose
      else ⟨fun _ => false, fun _ => false⟩
  have hinj : Set.InjOn witness (testTFHeavy D N_F b t : Set _) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁' : z₁ ∈ testTFHeavy D N_F b t := hz₁
    have hz₂' : z₂ ∈ testTFHeavy D N_F b t := hz₂
    have h1 := (hex z₁ hz₁').choose_spec.2
    have h2 := (hex z₂ hz₂').choose_spec.2
    have hw1 : witness z₁ = (hex z₁ hz₁').choose := by simp only [witness, hz₁', ↓reduceDIte]
    have hw2 : witness z₂ = (hex z₂ hz₂').choose := by simp only [witness, hz₂', ↓reduceDIte]
    rw [hw1, hw2] at heq
    rw [← h1, heq, h2]
  have hsum_le : ((testTFHeavy D N_F b t).card : ℝ) * (2 : ℝ) ^ (-((2 * m : ℝ) - t)) ≤ 1 := by
    calc ((testTFHeavy D N_F b t).card : ℝ) * (2 : ℝ) ^ (-((2 * m : ℝ) - t))
        = ∑ _z ∈ testTFHeavy D N_F b t, (2 : ℝ) ^ (-((2 * m : ℝ) - t)) := by simp
      _ ≤ ∑ z ∈ testTFHeavy D N_F b t, rProb (witness z) := Finset.sum_le_sum fun z hz => by
            simp only [witness, hz, ↓reduceDIte]
            exact (hex z hz).choose_spec.1
      _ = ∑ p ∈ (testTFHeavy D N_F b t).image witness, rProb p :=
            (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ p : (Σ y : YTy, RestTy y), rProb p :=
            Finset.sum_le_univ_sum_of_nonneg fun p =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le)
                (Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le)
      _ = 1 := hsum_one
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((2 * m : ℝ) - t)) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : ((2 : ℝ) ^ (-((2 * m : ℝ) - t)))⁻¹ = (2 : ℝ) ^ ((2 * m : ℝ) - t) := by
    rw [Real.rpow_neg (by norm_num), inv_inv]
  calc ((testTFHeavy D N_F b t).card : ℝ)
      ≤ 1 / (2 : ℝ) ^ (-((2 * m : ℝ) - t)) := (le_div_iff₀ hpow_pos).mpr hsum_le
    _ = (2 : ℝ) ^ ((2 * m : ℝ) - t) := by rw [one_div, hinv]

/-- Under ANY target distribution `targetDist h` on `{0, 1}^{2m + 1}`,
`Pr[targetDist h ∈ testTFHeavy] ≤ 2^{-t}`. -/
theorem prob_targetDist_testTFHeavy_le (h : (Fin (2 * m + 0) → Bool) → Bool)
    (N_F : ℕ) {b : ℝ} (hb : |b| < 1 / 2) (t : ℝ) :
    ((targetDist h).toOuterMeasure
        (testTFHeavy D N_F b t : Set (Fin (2 * m + 0 + 1) → Bool))).toReal ≤
      (2 : ℝ) ^ (-t) := by
  have hmeas : ((targetDist h).toOuterMeasure
      (testTFHeavy D N_F b t : Set (Fin (2 * m + 0 + 1) → Bool))).toReal =
      ∑ z ∈ testTFHeavy D N_F b t, (targetDist h z).toReal := by
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top _ z)]
  rw [hmeas]
  have hpt : ∀ z : Fin (2 * m + 0 + 1) → Bool, (targetDist h z).toReal ≤ ((2 : ℝ) ^ (2 * m))⁻¹ := by
    intro z
    rw [targetDist_apply]
    split_ifs
    · rw [add_zero, inv_pow]
    · positivity
  calc ∑ z ∈ testTFHeavy D N_F b t, (targetDist h z).toReal
      ≤ ∑ _z ∈ testTFHeavy D N_F b t, ((2 : ℝ) ^ (2 * m))⁻¹ :=
          Finset.sum_le_sum fun z _ => hpt z
    _ = ((testTFHeavy D N_F b t).card : ℝ) * ((2 : ℝ) ^ (2 * m))⁻¹ := by simp
    _ ≤ (2 : ℝ) ^ ((2 * m : ℝ) - t) * ((2 : ℝ) ^ (2 * m))⁻¹ :=
          mul_le_mul_of_nonneg_right (card_testTFHeavy_le D N_F hb t) (by positivity)
    _ = (2 : ℝ) ^ (-t) := by
          have hcast : ((2 : ℝ) ^ (2 * m))⁻¹ = (2 : ℝ) ^ (-(2 * m : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]; norm_cast
          rw [hcast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring

/-- Chebyshev tail bound: when `ℓ * H(b) + t ≤ 2m + N_F * H(b) / 4`, the probability under
`iidBernoulliPMF ℓ b` that `D.numYFixed y ≥ N_F` yet `f(w, y) ∉ testTFHeavy` is at most
`72 * ℓ / (N_F * H(b) / 4)² + 72 * N_F / (N_F * H(b) / 2)²`. -/
theorem prob_yFixed_not_heavy_le {N_F : ℕ} (hNF : 1 ≤ N_F)
    {b : ℝ} (hb : |b| < 1 / 2) {t : ℝ}
    (ht_cond : (ℓ : ℝ) * bernoulliEntropy b + t ≤
      (2 * m : ℝ) + (N_F : ℝ) * bernoulliEntropy b / 4) :
    ((iidBernoulliPMF ℓ b hb.le).toOuterMeasure
      {u : Fin ℓ → Bool |
        N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t}).toReal ≤
      72 * (ℓ : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 +
      72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 := by
  classical
  have hHb_pos : 0 < bernoulliEntropy b := bernoulliEntropy_pos hb
  have hNF_pos : (0 : ℝ) < (N_F : ℝ) := by exact_mod_cast hNF
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t₁ : ℝ := (N_F : ℝ) * bernoulliEntropy b / 4
  let t₂ : ℝ := (N_F : ℝ) * bernoulliEntropy b / 2
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₂_pos : 0 < t₂ := by positivity
  -- Split into E₁ (total surprisal too large) and E₂ (canonical y-fixed surprisal too small)
  let E₁ : Set (Fin ℓ → Bool) :=
    {u | t₁ ≤ |∑ j : Fin ℓ, surprisalBit b (u j) - (ℓ : ℝ) * bernoulliEntropy b|}
  let E₂ : Set (Fin ℓ → Bool) :=
    {u | N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧
      t₂ ≤ |∑ i ∈ canonFixed D N_F (D.inputEquiv u).2,
              surprisalBit b ((D.inputEquiv u).1 i) - (N_F : ℝ) * bernoulliEntropy b|}
  -- Show Bad ⊆ E₁ ∪ E₂
  have hsub : {u : Fin ℓ → Bool |
      N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t} ⊆ E₁ ∪ E₂ := by
    intro u ⟨hy_nf, hnot⟩
    set w := (D.inputEquiv u).1
    set y := (D.inputEquiv u).2
    have hu_eq : D.inputEquiv.symm (w, y) = u := D.inputEquiv.symm_apply_apply u
    -- Since f u ∉ testTFHeavy and N_F ≤ numYFixed y, reducedProb < 2^{-(2m - t)}
    have hrp_lt : reducedProb D N_F b w y < (2 : ℝ) ^ (-((2 * m : ℝ) - t)) := by
      by_contra hge
      push Not at hge
      apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, w, hy_nf, hge, by rw [hu_eq]⟩
    -- Express -log₂(reducedProb) as total surprisal minus canonFixed surprisal
    have hprod_split : (∏ j : Fin ℓ, bitProb b (u j)) =
        reducedProb D N_F b w y * ∏ i ∈ canonFixed D N_F y, bitProb b (w i) := by
      have h1 : ∏ j : Fin ℓ, bitProb b (u j) =
          (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
          (∏ i : Fin D.s, bitProb b (w i)) := by
        rw [← hu_eq]
        exact prod_bitProb_inputEquiv D b w y
      rw [h1, reducedProb, mul_assoc,
        Finset.prod_compl_mul_prod (canonFixed D N_F y) (fun i => bitProb b (w i))]
    have hrp_pos : 0 < reducedProb D N_F b w y :=
      mul_pos (Finset.prod_pos fun _ _ => bitProb_pos hb _)
        (Finset.prod_pos fun _ _ => bitProb_pos hb _)
    have hcf_pos : 0 < ∏ i ∈ canonFixed D N_F y, bitProb b (w i) :=
      Finset.prod_pos fun _ _ => bitProb_pos hb _
    have hsurp_eq : -Real.log (reducedProb D N_F b w y) / Real.log 2 =
        (∑ j : Fin ℓ, surprisalBit b (u j)) -
          ∑ i ∈ canonFixed D N_F y, surprisalBit b (w i) := by
      have htot : -Real.log (∏ j : Fin ℓ, bitProb b (u j)) / Real.log 2 =
          ∑ j : Fin ℓ, surprisalBit b (u j) := by
        rw [Real.log_prod (fun j _ => ne_of_gt (bitProb_pos hb _)), ← Finset.sum_neg_distrib,
          Finset.sum_div]
        rfl
      have hcf : -Real.log (∏ i ∈ canonFixed D N_F y, bitProb b (w i)) / Real.log 2 =
          ∑ i ∈ canonFixed D N_F y, surprisalBit b (w i) := by
        rw [Real.log_prod (fun i _ => ne_of_gt (bitProb_pos hb _)), ← Finset.sum_neg_distrib,
          Finset.sum_div]
        rfl
      rw [← htot, ← hcf, hprod_split, Real.log_mul (ne_of_gt hrp_pos) (ne_of_gt hcf_pos)]
      ring
    have hlog_gt : (2 * m : ℝ) - t < -Real.log (reducedProb D N_F b w y) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]
      have hlg := Real.log_lt_log hrp_pos hrp_lt
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlg
      linarith
    rw [hsurp_eq] at hlog_gt
    by_cases h1 : (ℓ : ℝ) * bernoulliEntropy b + t₁ ≤ ∑ j : Fin ℓ, surprisalBit b (u j)
    · exact Or.inl ((show t₁ ≤ ∑ j : Fin ℓ, surprisalBit b (u j) -
        (ℓ : ℝ) * bernoulliEntropy b by linarith).trans (le_abs_self _))
    · refine Or.inr ⟨hy_nf, ?_⟩
      have h2 : ∑ i ∈ canonFixed D N_F y, surprisalBit b (w i) ≤
          (N_F : ℝ) * bernoulliEntropy b - t₂ := by
        simp only [t₁, t₂] at h1 ⊢; linarith
      exact (show t₂ ≤ -(∑ i ∈ canonFixed D N_F y, surprisalBit b (w i) -
        (N_F : ℝ) * bernoulliEntropy b) by linarith).trans (neg_le_abs _)
  -- Bound Pr[E₁] by chebyshev_sum_surprisal
  have hE₁ : ((iidBernoulliPMF ℓ b hb.le).toOuterMeasure E₁).toReal ≤ 72 * (ℓ : ℝ) / t₁ ^ 2 := by
    have h := chebyshev_sum_surprisal (Finset.univ : Finset (Fin ℓ)) b hb ht₁_pos
    simpa [E₁, Fintype.card_fin] using h
  -- Bound Pr[E₂] by conditioning on y and applying chebyshev_sum_surprisal on canonFixed y
  have hE₂ : ((iidBernoulliPMF ℓ b hb.le).toOuterMeasure E₂).toReal ≤ 72 * (N_F : ℝ) / t₂ ^ 2 := by
    let E₂Fin : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => u ∈ E₂
    have hE₂_eq : E₂ = (E₂Fin : Set (Fin ℓ → Bool)) := by ext u; simp [E₂Fin]
    rw [hE₂_eq, PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ u)]
    have hsum : ∑ u ∈ E₂Fin, ((iidBernoulliPMF ℓ b hb.le) u).toReal =
        ∑ u : Fin ℓ → Bool, if u ∈ E₂ then (∏ r : Fin ℓ, bitProb b (u r)) else 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [iidBernoulliPMF_apply_toReal]
    rw [hsum, ← Equiv.sum_comp D.inputEquiv.symm, Fintype.sum_prod_type_right]
    have hfactor : ∀ (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (w : Fin D.s → Bool),
        ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) =
          (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
            ∏ i : Fin D.s, bitProb b (w i) :=
      fun y w => prod_bitProb_inputEquiv D b w y
    have hinner : ∀ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
        ∑ w : Fin D.s → Bool,
          (if D.inputEquiv.symm (w, y) ∈ E₂ then
            ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) ≤
          (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * (72 * (N_F : ℝ) / t₂ ^ 2) := by
      intro y
      by_cases hy : N_F ≤ D.numYFixed y
      · have hS_card : (canonFixed D N_F y).card = N_F := canonFixed_card D hy
        have hcheb := chebyshev_sum_surprisal (canonFixed D N_F y) b hb ht₂_pos
        rw [hS_card] at hcheb
        let Ew : Finset (Fin D.s → Bool) := Finset.univ.filter fun w =>
          t₂ ≤ |∑ i ∈ canonFixed D N_F y, surprisalBit b (w i) - (N_F : ℝ) * bernoulliEntropy b|
        have hEw_sum : ∑ w : Fin D.s → Bool,
            (if D.inputEquiv.symm (w, y) ∈ E₂ then
              ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) =
            (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
              ∑ w ∈ Ew, (∏ i : Fin D.s, bitProb b (w i)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hmem : D.inputEquiv.symm (w, y) ∈ E₂ ↔
              t₂ ≤ |∑ i ∈ canonFixed D N_F y,
                surprisalBit b (w i) - (N_F : ℝ) * bernoulliEntropy b| := by
            simp [E₂, hy]
          by_cases hw : t₂ ≤ |∑ i ∈ canonFixed D N_F y,
              surprisalBit b (w i) - (N_F : ℝ) * bernoulliEntropy b|
          · simp only [hmem.mpr hw, hw, ↓reduceIte, hfactor]
          · simp only [show D.inputEquiv.symm (w, y) ∉ E₂ from fun h => hw (hmem.mp h),
              hw, ↓reduceIte]
        have hEw_meas : ∑ w ∈ Ew, (∏ i : Fin D.s, bitProb b (w i)) =
            ((iidBernoulliPMF D.s b hb.le).toOuterMeasure
              {w : Fin D.s → Bool |
                t₂ ≤ |∑ i ∈ canonFixed D N_F y,
                  surprisalBit b (w i) - (N_F : ℝ) * bernoulliEntropy b|}).toReal := by
          have hset : {w : Fin D.s → Bool |
              t₂ ≤ |∑ i ∈ canonFixed D N_F y,
                surprisalBit b (w i) - (N_F : ℝ) * bernoulliEntropy b|} = (Ew : Set _) := by
            ext w; simp [Ew]
          rw [hset, PMF.toOuterMeasure_apply_finset,
            ENNReal.toReal_sum (fun w _ => PMF.apply_ne_top _ w)]
          exact Finset.sum_congr rfl fun w _ => (iidBernoulliPMF_apply_toReal hb.le w).symm
        rw [hEw_sum, hEw_meas]
        exact mul_le_mul_of_nonneg_left hcheb
          (Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le)
      · have hzero : ∑ w : Fin D.s → Bool,
            (if D.inputEquiv.symm (w, y) ∈ E₂ then
              ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          have hnot : D.inputEquiv.symm (w, y) ∉ E₂ := by simp [E₂, hy]
          simp [hnot]
        rw [hzero]
        exact mul_nonneg (Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le) (by positivity)
    calc ∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool, ∑ w : Fin D.s → Bool,
          (if D.inputEquiv.symm (w, y) ∈ E₂ then
            ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0)
        ≤ ∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
            (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * (72 * (N_F : ℝ) / t₂ ^ 2) :=
          Finset.sum_le_sum fun y _ => hinner y
      _ = (∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
            ∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * (72 * (N_F : ℝ) / t₂ ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = 72 * (N_F : ℝ) / t₂ ^ 2 := by
          rw [← Fintype.prod_sum]
          have h1 : ∏ _k : {k : Fin ℓ // k ∉ D.wSet}, (∑ c : Bool, bitProb b c) = 1 :=
            Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool, add_comm, bitProb_sum]
          rw [h1, one_mul]
  -- Union bound via Finset sums
  have hle_union : ((iidBernoulliPMF ℓ b hb.le).toOuterMeasure
      {u : Fin ℓ → Bool |
        N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t}).toReal ≤
      ((iidBernoulliPMF ℓ b hb.le).toOuterMeasure E₁).toReal +
      ((iidBernoulliPMF ℓ b hb.le).toOuterMeasure E₂).toReal := by
    let BadF : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u =>
      N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t
    let E₁F : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => u ∈ E₁
    let E₂F : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u => u ∈ E₂
    have hB : {u : Fin ℓ → Bool |
        N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t} = (BadF : Set _) := by
      ext u; simp [BadF]
    have h1 : E₁ = (E₁F : Set _) := by ext u; simp [E₁F]
    have h2 : E₂ = (E₂F : Set _) := by ext u; simp [E₂F]
    rw [hB, h1, h2, PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
      PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ u),
      ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ u),
      ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ u)]
    simp only [BadF, E₁F, E₂F, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hnn : 0 ≤ ((iidBernoulliPMF ℓ b hb.le) u).toReal := ENNReal.toReal_nonneg
    split_ifs with hbu hE1 hE2 hE1' hE2'
    · linarith
    · linarith
    · linarith
    · exfalso; rcases hsub hbu with h | h <;> contradiction
    · linarith
    · linarith
    · linarith
    · linarith
  linarith

end HeavyTest

/-! ### Explicit non-asymptotic biased-noise lower bound -/

private theorem parity_eq_intParity_hw {m : ℕ} (x : Fin m → Bool) :
    parity x = intParity (hammingWeight x : ℤ) := rfl

/-- Explicit non-asymptotic TVD lower bound for any `d`-local function `f` with biased i.i.d.
inputs `iidBernoulliPMF ℓ b` against `targetDist (pmmajmod p)` (even `N = 2 m`). -/
theorem thm_biased_noise_explicit {ℓ m d p N_M N_F mParam : ℕ}
    (f : (Fin ℓ → Bool) → Fin (2 * m + 1) → Bool)
    (hloc : IsLocalFunction d f) (hd : 1 ≤ d) (hdm : 4 * d ≤ m) (hℓ : 2 * m ≤ ℓ)
    (hp : Nat.Prime p) (hodd : p % 2 = 1) (h96 : 96 * d ^ 2 < p)
    (hNF_pos : 1 ≤ N_F) (hNF_lt_NM : N_F < N_M) (hmParam : mParam ≤ (N_M - N_F) / 2)
    {b : ℝ} (hb : |b| < 1 / 2) {t : ℝ}
    (hNM : (N_M : ℝ) ≤ (1 / 2 : ℝ) * (((m / (194 * d ^ 3) : ℕ) : ℝ) *
      ((2 : ℝ) ^ (96 * d ^ 2))⁻¹))
    (ht_cond : (ℓ : ℝ) * bernoulliEntropy b + t ≤
      (2 * m : ℝ) + (N_F : ℝ) * bernoulliEntropy b / 4) :
    (1 / 2 : ℝ) - (1 / 2) * (2 * |b|) ^ mParam -
        (1 + 2 * (mParam : ℝ) * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
          (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) -
        Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) -
        (2 : ℝ) ^ (-t) -
        72 * (ℓ : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 -
        72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 ≤
      tvd ((iidBernoulliPMF ℓ b hb.le).map f) (targetDist (pmmajmod p)) := by
  classical
  obtain ⟨D, hs_ge, hVmax⟩ := lem_partition_inputs_tree (extra :=
    0) f hloc hd (by simpa using hdm) hℓ
  have h2Vp : 2 * D.Vmax < p := by omega
  -- Combined statistical test T = testTM ∪ testTFHeavy ∪ WrongSet
  let WrongSet : Finset (Fin (2 * m + 1) → Bool) :=
    Finset.univ.filter fun z => pmmajmod p (Fin.init z) ≠ z (Fin.last (2 * m))
  let T : Finset (Fin (2 * m + 1) → Bool) :=
    D.testTM N_M ∪ testTFHeavy D N_F b t ∪ WrongSet
  -- Helper: pmmajmod matches the ForestDecomposition formula with extraAdd = 0
  have hpm_eq : ∀ z : Fin (2 * m + 1) → Bool,
      pmmajmod p (Fin.init z) =
        xor (mmMod p (pmmajmodSum (ForestDecomposition.outVert (m := m) (extra := 0) z)
          (ForestDecomposition.outEdge (m := m) (extra := 0) z) + 0))
          (intParity ((hammingWeight (ForestDecomposition.outVert (m := m) (extra := 0) z) : ℤ) +
            0)) := by
    intro z
    simp only [pmmajmod_eq, add_zero, ← parity_eq_intParity_hw]
    congr 2
  -- Upper bound on Pr[targetDist ∈ T]
  have hqT : ∑ z ∈ T, (targetDist (pmmajmod p) z).toReal ≤
      Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) +
      (2 : ℝ) ^ (-t) := by
    have hq_wrong : ∑ z ∈ WrongSet, (targetDist (pmmajmod p) z).toReal = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hne : pmmajmod p (Fin.init z) ≠ z (Fin.last (2 * m)) := (Finset.mem_filter.mp hz).2
      rw [targetDist_apply]
      have : ¬ z (Fin.last (2 * m)) = pmmajmod p (Fin.init z) := fun h => hne h.symm
      simp [this]
    have hq_tm : ∑ z ∈ D.testTM N_M, (targetDist (pmmajmod p) z).toReal ≤
        Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) := by
      have hNM_D : (N_M : ℝ) ≤ (1 / 2 : ℝ) * ((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) := by
        rw [hVmax, show 2 * (48 * d ^ 2) = 96 * d ^ 2 by ring]
        refine hNM.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hs_ge) (by positivity)) (by norm_num))
      have h1 := D.prob_targetDist_testTM_le (pmmajmod p) N_M hNM_D
      rw [PMF.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top _ z)] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      rw [hVmax, show 2 * (48 * d ^ 2) = 96 * d ^ 2 by ring]
      have hsR : ((m / (194 * d ^ 3) : ℕ) : ℝ) ≤ (D.s : ℝ) := by exact_mod_cast hs_ge
      have hpow : (0 : ℝ) ≤ ((2 : ℝ) ^ (96 * d ^ 2))⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hsR hpow]
    have hq_tf : ∑ z ∈ testTFHeavy D N_F b t, (targetDist (pmmajmod p) z).toReal ≤
        (2 : ℝ) ^ (-t) := by
      have h1 := prob_targetDist_testTFHeavy_le D (pmmajmod p) N_F hb t
      rwa [PMF.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top _ z)] at h1
    have hnn : ∀ z : Fin (2 * m + 1) → Bool, 0 ≤ (targetDist (pmmajmod p) z).toReal :=
      fun _ => ENNReal.toReal_nonneg
    have hsum_union : ∀ A B : Finset (Fin (2 * m + 1) → Bool),
        ∑ z ∈ A ∪ B, (targetDist (pmmajmod p) z).toReal ≤
          (∑ z ∈ A, (targetDist (pmmajmod p) z).toReal) +
          ∑ z ∈ B, (targetDist (pmmajmod p) z).toReal := by
      intro A B
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun z => (targetDist (pmmajmod p) z).toReal)
      have hinter : 0 ≤ ∑ z ∈ A ∩ B, (targetDist (pmmajmod p) z).toReal :=
        Finset.sum_nonneg fun z _ => hnn z
      linarith
    calc ∑ z ∈ T, (targetDist (pmmajmod p) z).toReal
        ≤ ∑ z ∈ D.testTM N_M ∪ testTFHeavy D N_F b t, (targetDist (pmmajmod p) z).toReal +
            ∑ z ∈ WrongSet, (targetDist (pmmajmod p) z).toReal :=
          hsum_union _ _
      _ ≤ (∑ z ∈ D.testTM N_M, (targetDist (pmmajmod p) z).toReal +
            ∑ z ∈ testTFHeavy D N_F b t, (targetDist (pmmajmod p) z).toReal) + 0 := by
          rw [hq_wrong]; linarith [hsum_union (D.testTM N_M) (testTFHeavy D N_F b t)]
      _ ≤ _ := by linarith
  -- Lower bound on Pr[f(B_b) ∈ T]
  set pGood : ℝ :=
    (1 / 2 : ℝ) - (1 / 2) * (2 * |b|) ^ mParam -
      (1 + 2 * (mParam : ℝ) * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
      Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
        (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2)
  have hpT : pGood -
      72 * (ℓ : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 -
      72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 ≤
      ∑ z ∈ T, ((iidBernoulliPMF ℓ b hb.le).map f z).toReal := by
    let BadYFix : Finset (Fin ℓ → Bool) := Finset.univ.filter fun u =>
      N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t
    have hBad_bound : ∑ u ∈ BadYFix, (∏ r : Fin ℓ, bitProb b (u r)) ≤
        72 * (ℓ : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 +
        72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 := by
      have h1 := prob_yFixed_not_heavy_le D hNF_pos hb ht_cond
      have hset : {u : Fin ℓ → Bool |
          N_F ≤ D.numYFixed (D.inputEquiv u).2 ∧ f u ∉ testTFHeavy D N_F b t} =
          (BadYFix : Set _) := by ext u; simp [BadYFix]
      rw [hset, PMF.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ u)] at h1
      simpa [iidBernoulliPMF_apply_toReal] using h1
    have hmap : ∑ z ∈ T, ((iidBernoulliPMF ℓ b hb.le).map f z).toReal =
        ∑ u : Fin ℓ → Bool, if f u ∈ T then ∏ r : Fin ℓ, bitProb b (u r) else 0 := by
      have h1 : ∑ z ∈ T, ((iidBernoulliPMF ℓ b hb.le).map f z).toReal =
          ∑ z : Fin (2 * m + 1) → Bool,
            ((iidBernoulliPMF ℓ b hb.le).map f z).toReal * (if z ∈ T then (1 : ℝ) else 0) := by
        have hT_eq : T = Finset.univ.filter (· ∈ T) := by ext z; simp
        conv_lhs => rw [hT_eq, Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [h1, sum_map_mul_toReal]
      exact Finset.sum_congr rfl fun u _ => by
        rw [iidBernoulliPMF_apply_toReal]; split_ifs <;> ring
    have hsum_add : ∑ u : Fin ℓ → Bool,
        (if f u ∈ T ∨ u ∈ BadYFix then ∏ r : Fin ℓ, bitProb b (u r) else 0) ≤
        (∑ u : Fin ℓ → Bool, if f u ∈ T then ∏ r : Fin ℓ, bitProb b (u r) else 0) +
        ∑ u ∈ BadYFix, ∏ r : Fin ℓ, bitProb b (u r) := by
      have hBad_eq : ∑ u ∈ BadYFix, ∏ r : Fin ℓ, bitProb b (u r) =
          ∑ u : Fin ℓ → Bool, if u ∈ BadYFix then ∏ r : Fin ℓ, bitProb b (u r) else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp
      rw [hBad_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have hnn : 0 ≤ ∏ r : Fin ℓ, bitProb b (u r) :=
        Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le
      split_ifs with h1 h2 h3
      · linarith
      · linarith
      · linarith
      · exfalso; rcases h1 with h | h <;> contradiction
      · linarith
      · linarith
      · linarith
      · linarith
    -- Show ∑_u [f u ∈ T ∨ u ∈ BadYFix] prob(u) ≥ pGood by conditioning on y!
    have hge_pGood : pGood ≤ ∑ u : Fin ℓ → Bool,
        if f u ∈ T ∨ u ∈ BadYFix then ∏ r : Fin ℓ, bitProb b (u r) else 0 := by
      rw [← Equiv.sum_comp D.inputEquiv.symm, Fintype.sum_prod_type_right]
      have hfactor : ∀ (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (w : Fin D.s → Bool),
          ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) =
            (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
              ∏ i : Fin D.s, bitProb b (w i) :=
        fun y w => prod_bitProb_inputEquiv D b w y
      have hsum_w_one : ∑ w : Fin D.s → Bool, ∏ i : Fin D.s, bitProb b (w i) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool, add_comm, bitProb_sum]
      have hpGood_le_one : pGood ≤ 1 := by
        have h1 : 0 ≤ (1 / 2 : ℝ) * (2 * |b|) ^ mParam := by positivity
        have h2 : 0 ≤ (1 + 2 * (mParam : ℝ) * (96 * d ^ 2 : ℝ)) / (p : ℝ) := by positivity
        have h3 : 0 ≤ Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
          (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) := by positivity
        simp only [pGood]
        linarith
      have hinner : ∀ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
          (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * pGood ≤
            ∑ w : Fin D.s → Bool,
              if f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix then
                ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0 := by
        intro y
        have hy_nn : 0 ≤ ∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k) :=
          Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le
        by_cases hy_nf : N_F ≤ D.numYFixed y
        · -- Every w has either f(w, y) ∈ testTFHeavy (⊆ T) or (w, y) ∈ BadYFix!
          have hall : ∀ w : Fin D.s → Bool,
              f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix := by
            intro w
            by_cases hh : f (D.inputEquiv.symm (w, y)) ∈ testTFHeavy D N_F b t
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy_nf, hh⟩)
          have heq : ∑ w : Fin D.s → Bool,
              (if f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix then
                ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) =
              ∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k) := by
            have hpt : ∀ w : Fin D.s → Bool,
                (if f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix then
                  ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) =
                (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
                  ∏ i : Fin D.s, bitProb b (w i) := fun w => by
              rw [ite_eq_left_of_eq_true _ _ (eq_true (hall w)), hfactor]
            simp_rw [hpt, ← Finset.mul_sum, hsum_w_one, mul_one]
          rw [heq]
          nlinarith
        · push Not at hy_nf
          by_cases hy_min : ∃ w₀ : Fin D.s → Bool, f (D.inputEquiv.symm (w₀, y)) ∉ D.testTM N_M
          · -- Good y: apply prob_cond_wrong_ge_of_good!
            have hcond := D.prob_cond_wrong_ge_of_good hp hodd h2Vp hNF_lt_NM hmParam b hb.le
              y hy_nf hy_min (fun _ => 0) (fun _ _ => rfl)
            have hV_cast : (2 * D.Vmax : ℝ) = (96 * d ^ 2 : ℝ) := by
              rw [hVmax]; push_cast; ring
            rw [hV_cast] at hcond
            let WWrong : Finset (Fin D.s → Bool) :=
              Finset.univ.filter fun w => f (D.inputEquiv.symm (w, y)) ∈ WrongSet
            have hset_eq : {w : Fin D.s → Bool |
                let z := f (D.inputEquiv.symm (w, y))
                xor (mmMod p (pmmajmodSum (ForestDecomposition.outVert (m := m) (extra := 0) z)
                    (ForestDecomposition.outEdge (m := m) (extra := 0) z) + 0))
                  (intParity ((hammingWeight
                    (ForestDecomposition.outVert (m := m) (extra := 0) z) : ℤ) + 0)) ≠
                z (Fin.last (2 * m + 0))} = (WWrong : Set _) := by
              ext w
              simp only [Set.mem_ofPred_eq, Finset.mem_coe, WWrong, WrongSet, Finset.mem_filter,
                Finset.mem_univ, true_and]
              rw [hpm_eq]
              rfl
            rw [hset_eq, PMF.toOuterMeasure_apply_finset,
              ENNReal.toReal_sum (fun w _ => PMF.apply_ne_top _ w)] at hcond
            have hcond' : pGood ≤ ∑ w ∈ WWrong, ∏ i : Fin D.s, bitProb b (w i) := by
              simpa [pGood, iidBernoulliPMF_apply_toReal] using hcond
            calc (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * pGood
                ≤ (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
                    ∑ w ∈ WWrong, ∏ i : Fin D.s, bitProb b (w i) :=
                  mul_le_mul_of_nonneg_left hcond' hy_nn
              _ = ∑ w : Fin D.s → Bool,
                    if w ∈ WWrong then ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w,
                      y) r) else 0 := by
                  have hW_eq : ∑ w ∈ WWrong, ∏ i : Fin D.s, bitProb b (w i) =
                      ∑ w : Fin D.s → Bool,
                        if w ∈ WWrong then ∏ i : Fin D.s, bitProb b (w i) else 0 := by
                    rw [← Finset.sum_filter]; congr 1; ext w; simp
                  rw [hW_eq, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun w _ => by
                    by_cases hw : w ∈ WWrong <;> simp [hw, hfactor]
              _ ≤ ∑ w : Fin D.s → Bool,
                    if f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix then
                      ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0 := by
                  refine Finset.sum_le_sum fun w _ => ?_
                  by_cases hw : w ∈ WWrong
                  · have hT : f (D.inputEquiv.symm (w, y)) ∈ T :=
                      Finset.mem_union_right _ (Finset.mem_filter.mp hw).2
                    simp [hw, hT]
                  · simp only [hw, ↓reduceIte]
                    split_ifs
                    · exact Finset.prod_nonneg fun _ _ => (bitProb_pos hb _).le
                    · exact le_rfl
          · push Not at hy_min
            -- Every w has f(w, y) ∈ testTM N_M ⊆ T
            have hall : ∀ w : Fin D.s → Bool,
                f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix :=
              fun w => Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (hy_min w)))
            have heq : ∑ w : Fin D.s → Bool,
                (if f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix then
                  ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) =
                ∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k) := by
              have hpt : ∀ w : Fin D.s → Bool,
                  (if f (D.inputEquiv.symm (w, y)) ∈ T ∨ D.inputEquiv.symm (w, y) ∈ BadYFix then
                    ∏ r : Fin ℓ, bitProb b (D.inputEquiv.symm (w, y) r) else 0) =
                  (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) *
                    ∏ i : Fin D.s, bitProb b (w i) := fun w => by
                rw [ite_eq_left_of_eq_true _ _ (eq_true (hall w)), hfactor]
              simp_rw [hpt, ← Finset.mul_sum, hsum_w_one, mul_one]
            rw [heq]
            nlinarith
      calc pGood
          = (∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
              ∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * pGood := by
            rw [← Fintype.prod_sum]
            have h1 : ∏ _k : {k : Fin ℓ // k ∉ D.wSet}, (∑ c : Bool, bitProb b c) = 1 :=
              Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool, add_comm, bitProb_sum]
            rw [h1, one_mul]
        _ = ∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
              (∏ k : {k : Fin ℓ // k ∉ D.wSet}, bitProb b (y k)) * pGood :=
            Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun y _ => hinner y
    rw [hmap]
    linarith
  have htvd := abs_prob_sub_le_tvd ((iidBernoulliPMF ℓ b hb.le).map f) (targetDist (pmmajmod p)) T
  have hdiff : pGood -
      Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) -
      (2 : ℝ) ^ (-t) -
      72 * (ℓ : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 4) ^ 2 -
      72 * (N_F : ℝ) / ((N_F : ℝ) * bernoulliEntropy b / 2) ^ 2 ≤
      ∑ z ∈ T, ((iidBernoulliPMF ℓ b hb.le).map f z).toReal -
      ∑ z ∈ T, (targetDist (pmmajmod p) z).toReal := by linarith
  exact hdiff.trans ((le_abs_self _).trans htvd)

end

end Papers.arxiv_2301_00995

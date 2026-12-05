module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.LowerBoundSchedule

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fundamental-Interval Hölder Estimate for the Lower-Bound Cantor Measure (`§4.3`)

Building on the rapid-schedule and step-counter machinery of `LowerBoundSchedule`, this module
establishes the uniform fundamental-interval Hölder bound for the Cantor probability measure
`cantorMeasure` under standard Lean axioms:

1. **Master step-product bound**: uniform inductive bound relating the product of per-step weights
   `cantorStepWeight` to the continuant denominator `cfDenSeq`, tracking `𝒰`-blocks, `2`-padding
   digits, and large digits.
2. **Large-digit spacing and product bounds**: each large-digit step is preceded by at least
   `f(N)^2` `𝒰`-block steps (`kCount * f(N)^2 ≤ uCount`), controlling the cumulative large-digit
   product via `optA` optimization identities.
3. **Fundamental-interval Hölder estimate (`holderLoss`, `cantorMeasure_fundInterval_holder`)**:
   explicit exponent loss `holderLoss d t B N = O_{d,t,B}(1 / f(N)) → 0` and uniform bound
   `μ(J_len) ≤ C * diam(J_len)^(s - holderLoss d t B N)` across all orders `len ≥ 1`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Elementary Continuant Denominator and Real-Power Bounds -/

private lemma two_pow_sub_one_le_cfDenSeq_sq {a : ℕ → ℕ} {len : ℕ} (hlen : 1 ≤ len)
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) :
    (2 : ℝ) ^ (len - 1) ≤ (cfDenSeq a len : ℝ) ^ 2 := by
  have hnat : ∀ m, 1 ≤ m → (∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) → 2 ^ (m - 1) ≤ cfDenSeq a m ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 ham
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp only [Nat.sub_self, pow_zero]
        have := one_le_cfDenSeq ham
        nlinarith
      · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
        · have h1 := ham 1 le_rfl (by omega)
          have h2 := ham 2 (by omega) le_rfl
          have hq : cfDenSeq a 2 = a 2 * a 1 + 1 := by
            have := cfDenSeq_add_two a 0
            simp only [zero_add, cfDenSeq_zero, cfDenSeq_one] at this; exact this
          have hq2 : 2 ≤ cfDenSeq a 2 := by
            have : 1 ≤ a 2 * a 1 := Nat.mul_pos h2 h1
            omega
          norm_num only; nlinarith
        · have hprev := ih (m - 2) (by omega) (by omega) (fun j h1 h2 ↦ ham j h1 (by omega))
          have hrec : cfDenSeq a m = a m * cfDenSeq a (m - 1) + cfDenSeq a (m - 2) := by
            have := cfDenSeq_add_two a (m - 2)
            rwa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at this
          have hmono : cfDenSeq a (m - 2) ≤ cfDenSeq a (m - 1) :=
            cfDenSeq_mono (fun j h1 h2 ↦ ham j h1 (by omega)) (by omega)
          have ham_m : 1 ≤ a m := ham m (by omega) le_rfl
          have h2q : 2 * cfDenSeq a (m - 2) ≤ cfDenSeq a m := by nlinarith
          have hpow : 2 ^ (m - 1) = 4 * 2 ^ (m - 2 - 1) := by
            rw [show m - 1 = 2 + (m - 2 - 1) by omega, pow_add]; norm_num
          rw [hpow]; nlinarith
  exact_mod_cast hnat len hlen ha

private lemma cfDenSeq_le_two_mul_pow_mul {a : ℕ → ℕ} {L₀ len M : ℕ} (hM : 1 ≤ M)
    (hL : L₀ ≤ len) (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j)
    (hb : ∀ j, L₀ < j → j ≤ len → a j ≤ M) :
    (cfDenSeq a len : ℝ) ≤ (2 * (M : ℝ)) ^ (len - L₀) * (cfDenSeq a L₀ : ℝ) := by
  induction len, hL using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have ih' := ih (fun j h1 h2 ↦ ha j h1 (by omega)) (fun j h1 h2 ↦ hb j h1 (by omega))
    have hrec : (cfDenSeq a (m + 1) : ℝ) =
        (a (m + 1) : ℝ) * (cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ) := by
      exact_mod_cast cfDenSeq_succ_eq_mul_add_prev a m
    have hprev : (cfDenPrev a m : ℝ) ≤ cfDenSeq a m := by
      exact_mod_cast cfDenPrev_le_cfDenSeq fun j h1 h2 ↦ ha j h1 (by omega)
    have ham : (a (m + 1) : ℝ) ≤ M := by exact_mod_cast hb (m + 1) (by omega) le_rfl
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hqm : (0 : ℝ) ≤ cfDenSeq a m := Nat.cast_nonneg _
    have hstep : (cfDenSeq a (m + 1) : ℝ) ≤ (2 * (M : ℝ)) * (cfDenSeq a m : ℝ) := by
      rw [hrec]; nlinarith
    have hpow : (2 * (M : ℝ)) ^ (m + 1 - L₀) = (2 * (M : ℝ)) * (2 * (M : ℝ)) ^ (m - L₀) := by
      rw [show m + 1 - L₀ = (m - L₀) + 1 by omega, pow_succ']
    rw [hpow, mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by positivity))

private lemma rpow_le_cfDenSeq_sq_rpow {a : ℕ → ℕ} {len : ℕ} {K c : ℝ} (hlen : 1 ≤ len)
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) (hK : 1 ≤ K) (hc : 0 ≤ c) :
    K ^ (c * ((len - 1 : ℕ) : ℝ)) ≤
      ((cfDenSeq a len : ℝ) ^ 2) ^ (c * (Real.log K / Real.log 2)) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hq := two_pow_sub_one_le_cfDenSeq_sq hlen ha
  have h2pow : K ^ (c * ((len - 1 : ℕ) : ℝ)) =
      ((2 : ℝ) ^ (len - 1)) ^ (c * (Real.log K / Real.log 2)) := by
    rw [Real.rpow_def_of_pos hK0,
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (len - 1)), Real.log_pow]
    congr 1; field_simp [hlog2.ne']
  rw [h2pow]
  exact Real.rpow_le_rpow (by positivity) hq (by positivity)

private lemma rpow_neg_le_mul {x y K s : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 0 < K)
    (hs0 : 0 < s) (h : y ≤ K * x) : x ^ (-s) ≤ K ^ s * y ^ (-s) := by
  have h1 : y ^ s ≤ K ^ s * x ^ s := by
    rw [← Real.mul_rpow hK.le hx.le]; exact Real.rpow_le_rpow hy.le h hs0.le
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hx s)]
  calc (1 : ℝ) = y ^ s * (y ^ s)⁻¹ := (mul_inv_cancel₀ (Real.rpow_pos_of_pos hy s).ne').symm
    _ ≤ (K ^ s * x ^ s) * (y ^ s)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = K ^ s * (y ^ s)⁻¹ * x ^ s := by ring

private lemma rpow_neg_le_mul_of_one_le {x y K s : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 1 ≤ K)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (h : y ≤ K * x) : x ^ (-s) ≤ K * y ^ (-s) := by
  have hKs : K ^ s ≤ K := (Real.rpow_le_rpow_of_exponent_le hK hs1).trans_eq (Real.rpow_one K)
  exact (rpow_neg_le_mul hx hy (lt_of_lt_of_le zero_lt_one hK) hs0 h).trans
    (mul_le_mul_of_nonneg_right hKs (by positivity))

private lemma rpow_neg_le_of_div_le {x d K s : ℝ} (hx : 0 < x) (hK : 0 < K) (hs0 : 0 < s)
    (h : 1 / (K * x) ≤ d) : x ^ (-s) ≤ K ^ s * d ^ s := by
  have h1 : (1 / (K * x)) ^ s ≤ d ^ s := Real.rpow_le_rpow (by positivity) h hs0.le
  have h2 : (1 / (K * x)) ^ s = K ^ (-s) * x ^ (-s) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hK.le hx.le, mul_inv,
      Real.rpow_neg hK.le, Real.rpow_neg hx.le]
  rw [h2] at h1
  calc x ^ (-s) = K ^ s * (K ^ (-s) * x ^ (-s)) := by
        rw [← mul_assoc, ← Real.rpow_add hK, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ K ^ s * d ^ s := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma finset_prod_rpow {ι : Type*} (S : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) : (∏ i ∈ S, f i) ^ y = ∏ i ∈ S, (f i) ^ y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Master Step-Product Bound -/

private noncomputable def largeProd (B : ℝ) (d t : ℕ) (s : ℝ) (N : ℕ) (n : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => largeProd B d t s N n p *
      match stepSpec d t N n p with
      | .uBlock _ => 1
      | .largeDigit k i => optA B d (n k) s i ^ ((2 * s - 1) * (n k : ℝ))

private lemma largeProd_pos {B : ℝ} (hB : 1 ≤ B) {d t : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) (P : ℕ) :
    0 < largeProd B d t s N n P := by
  induction P with
  | zero => simp [largeProd]
  | succ p ih =>
    simp only [largeProd]
    cases hsp : stepSpec d t N n p with
    | uBlock _ => simpa using ih
    | largeDigit k i =>
      obtain ⟨hk, -, -⟩ := stepSpec_eq_largeDigit_bounds h hsp
      have hApos : 0 < optA B d (n k) s i :=
        lt_of_lt_of_le zero_lt_one (one_le_optA hB d (h.one_le hk) hs0 hs1 i)
      exact mul_pos ih (Real.rpow_pos_of_pos hApos _)

private lemma master_step_prod_bound {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hu : 1 < levelCritSum d t (Icc 1 M) B s N) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    (P : ℕ) {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n (endIdx d t N n P) a) :
    (∏ p ∈ Finset.range P, cantorStepWeight d t B s M N hM n p a) ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ (2 * uCount d t N n P + 4 * padCount d t N n P + 5 * kCount d t N n P) *
          B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (uCount d t N n P : ℝ)) *
          largeProd B d t s N n P *
          ((cfDenSeq a (endIdx d t N n P) : ℝ) ^ 2) ^ (-s)) := by
  have hs_pos : 0 < s := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  induction P with
  | zero => simp [largeProd, cfDenSeq_zero]
  | succ p ih =>
    have hle_pre := endIdx_le_stepMinIdx_sub_one hd hN h p
    have hpos_min := stepMinIdx_pos (N := N) hd h p
    have hpre_le_end : stepMinIdx d t N n p - 1 ≤ endIdx d t N n (p + 1) := by
      rw [endIdx_succ]
      exact (Nat.sub_le _ 1).trans (stepMinIdx_le_stepMaxIdx hd hN n p)
    have hle_end : endIdx d t N n p ≤ endIdx d t N n (p + 1) := hle_pre.trans hpre_le_end
    have ha_one := admissiblePrefix_one_le hd hB hs_pos hs1 h ha
    have hq_pos : ∀ m ≤ endIdx d t N n (p + 1), (0 : ℝ) < cfDenSeq a m := fun m hm ↦
      Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ ha_one j h1 (h2.trans hm))
    have h2pad : ∀ m, endIdx d t N n p < m → m ≤ stepMinIdx d t N n p - 1 → a m = 2 := by
      intro m h1 h2
      have hcon := (admissiblePrefix_iff d t B s M N n _ a).mp ha m (by omega)
        (h2.trans hpre_le_end)
      rwa [stepConstraint_def, classifyIndex_pad2_between hd hN h h1 (by omega)] at hcon
    set gap := stepMinIdx d t N n p - 1 - endIdx d t N n p
    have hpad_rpow : ((cfDenSeq a (endIdx d t N n p) : ℝ) ^ 2) ^ (-s) ≤
        (2 : ℝ) ^ (4 * gap) * ((cfDenSeq a (stepMinIdx d t N n p - 1) : ℝ) ^ 2) ^ (-s) :=
      rpow_neg_le_mul_of_one_le (sq_pos_of_pos (hq_pos _ hle_end))
        (sq_pos_of_pos (hq_pos _ hpre_le_end)) (one_le_pow₀ (by norm_num)) hs_pos hs1.le
        (cfDenSeq_sq_pad2_bounds hle_pre (fun j h1 h2 ↦ ha_one j h1 (h2.trans hpre_le_end)) h2pad).2
    rw [Finset.prod_range_succ]
    have hih := ih (admissiblePrefix_mono hle_end ha)
    have hLP_pos := largeProd_pos hB hs_pos hs1 (N := N) h p
    cases hsp : stepSpec d t N n p with
    | uBlock base =>
      have hmin_eq : stepMinIdx d t N n p - 1 = base := by
        rw [stepMinIdx_def, hsp]; exact Nat.add_sub_cancel base 1
      have hmax_eq : endIdx d t N n (p + 1) = base + linearGap d t N := by
        simp [stepMaxIdx_def, hsp]
      have hw_le : cantorStepWeight d t B s M N hM n p a ≤
          ENNReal.ofReal ((cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ) ^ (-2 * s) *
            B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ))) := by
        rw [cantorStepWeight_uBlock hM hsp]
        refine (mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr hu.le)).trans ?_
        rw [uBlockWeight_def]; refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        congr 3; refine cfDenSeq_congr fun j hj1 hjl ↦ ?_
        have hcon := (admissiblePrefix_iff d t B s M N n _ a).mp ha (base + j) (by omega) (by omega)
        have hcls := classifyIndex_uBlock_of_stepSpec hd hN h hsp ⟨j - 1, by omega⟩
        rw [show base + (j - 1) + 1 = base + j by omega] at hcls
        rw [stepConstraint_def, hcls] at hcon; rw [wordSeq_def]
        split_ifs with hcond
        · dsimp only; rw [show base + (j - 1) + 1 = base + j by omega, Nat.mod_eq_of_lt (by omega)]
          omega
        · exact (hcond ⟨hj1, hjl⟩).elim
      refine (mul_le_mul' hih hw_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have hq_base : (0 : ℝ) < cfDenSeq a base := by simpa [hmin_eq] using hq_pos _ hpre_le_end
      have hq_blk : (0 : ℝ) < cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ ha_one (base + j) (by omega) (by omega))
      have hq_tot : (0 : ℝ) < cfDenSeq a (base + linearGap d t N) := by
        rw [← hmax_eq]; exact hq_pos _ le_rfl
      have hcat : (cfDenSeq a (base + linearGap d t N) : ℝ) ≤
          2 * ((cfDenSeq a base : ℝ) *
            (cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ)) := by
        exact_mod_cast cfDenSeq_add_le_two_mul fun j h1 h2 ↦ ha_one j h1 (by omega)
      have hcat_rpow : ((cfDenSeq a base : ℝ) ^ 2) ^ (-s) *
            (cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ) ^ (-2 * s) ≤
          (2 : ℝ) ^ 2 * ((cfDenSeq a (base + linearGap d t N) : ℝ) ^ 2) ^ (-s) := by
        have hq_blk_eq : (cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ) ^ (-2 * s) =
            ((cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ) ^ 2) ^ (-s) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_blk.le]; congr 1; push_cast; ring
        rw [hq_blk_eq, ← Real.mul_rpow (by positivity) (by positivity)]
        have hsq : (cfDenSeq a (base + linearGap d t N) : ℝ) ^ 2 ≤
            (2 : ℝ) ^ 2 * ((cfDenSeq a base : ℝ) ^ 2 *
              (cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ) ^ 2) := by
          nlinarith [sq_nonneg (cfDenSeq a (base + linearGap d t N) : ℝ),
            mul_nonneg hq_base.le hq_blk.le]
        exact rpow_neg_le_mul_of_one_le (by positivity) (sq_pos_of_pos hq_tot)
          (by norm_num) hs_pos hs1.le hsq
      have hB_exp : B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (uCount d t N n p : ℝ)) *
            B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ)) =
          B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * ((uCount d t N n p + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hB0]; congr 1; push_cast; ring
      have h2_exp : (2 : ℝ) ^ (2 * uCount d t N n p + 4 * padCount d t N n p +
            5 * kCount d t N n p) * (2 : ℝ) ^ (4 * gap) * (2 : ℝ) ^ 2 =
          (2 : ℝ) ^ (2 * (uCount d t N n p + 1) + 4 * (padCount d t N n p + gap) +
            5 * kCount d t N n p) := by rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hmin_eq] at hpad_rpow
      simp only [uCount_succ, kCount_succ, padCount_succ, largeProd, hsp, add_zero, mul_one]
      rw [hmax_eq, ← hB_exp, ← h2_exp]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpad_rpow
        (by positivity : 0 ≤ (cfDenSeq (fun i ↦ a (base + i)) (linearGap d t N) : ℝ) ^ (-2 * s) *
          B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ))))
        (by positivity : 0 ≤ (2 : ℝ) ^ (2 * uCount d t N n p + 4 * padCount d t N n p +
          5 * kCount d t N n p) * B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (uCount d t N n p : ℝ)) *
          largeProd B d t s N n p)
      have h2 := mul_le_mul_of_nonneg_left hcat_rpow (by positivity :
        0 ≤ (2 : ℝ) ^ (2 * uCount d t N n p + 4 * padCount d t N n p + 5 * kCount d t N n p) *
          (2 : ℝ) ^ (4 * gap) *
          (B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (uCount d t N n p : ℝ)) *
            B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ))) * largeProd B d t s N n p)
      linarith
    | largeDigit k i =>
      obtain ⟨hk, hi1, hin⟩ := stepSpec_eq_largeDigit_bounds h hsp
      have hnk := h.one_le hk
      have hA1 : 1 ≤ optA B d (n k) s i := one_le_optA hB d hnk hs_pos hs1 i
      have hApos : 0 < optA B d (n k) s i := lt_of_lt_of_le zero_lt_one hA1
      refine (mul_le_mul' hih (cantorStepWeight_largeDigit_le hB hs_pos hs1 hM hnk hsp a)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have hmin_eq : stepMinIdx d t N n p = i * linearGap d t (n k) := by rw [stepMinIdx_def, hsp]
      have hmax_eq : endIdx d t N n (p + 1) = i * linearGap d t (n k) := by
        simp [stepMaxIdx_def, hsp]
      have hidx_pos : 1 ≤ i * linearGap d t (n k) := Nat.mul_pos hi1 (one_le_linearGap hd t hnk)
      have hcon := (admissiblePrefix_iff d t B s M N n _ a).mp ha (i * linearGap d t (n k))
        hidx_pos (by omega)
      rw [stepConstraint_def, classifyIndex_largeDigit hd h hk hi1 hin] at hcon
      have ha_le : (a (i * linearGap d t (n k)) : ℝ) ≤ 2 * optA B d (n k) s i ^ (n k) :=
        le_trans (Nat.cast_le.mpr hcon.2) (by rw [digitHi_def]; exact Nat.floor_le (by positivity))
      have hrec : (cfDenSeq a (i * linearGap d t (n k)) : ℝ) =
          (a (i * linearGap d t (n k)) : ℝ) * (cfDenSeq a (i * linearGap d t (n k) - 1) : ℝ) +
          (cfDenPrev a (i * linearGap d t (n k) - 1) : ℝ) := by
        have := cfDenSeq_succ_eq_mul_add_prev a (i * linearGap d t (n k) - 1)
        rw [Nat.sub_add_cancel hidx_pos] at this; exact_mod_cast this
      have hprev_le : (cfDenPrev a (i * linearGap d t (n k) - 1) : ℝ) ≤
          cfDenSeq a (i * linearGap d t (n k) - 1) := by
        exact_mod_cast cfDenPrev_le_cfDenSeq fun j h1 h2 ↦ ha_one j h1 (by omega)
      have hq_pre : (0 : ℝ) < cfDenSeq a (i * linearGap d t (n k) - 1) := by
        simpa [hmin_eq] using hq_pos _ hpre_le_end
      have hq_end : (0 : ℝ) < cfDenSeq a (i * linearGap d t (n k)) := by
        rw [← hmax_eq]; exact hq_pos _ le_rfl
      have hX1 : 1 ≤ optA B d (n k) s i ^ (n k) := one_le_pow₀ hA1
      have hq_step : (cfDenSeq a (i * linearGap d t (n k)) : ℝ) ≤
          4 * optA B d (n k) s i ^ (n k) * (cfDenSeq a (i * linearGap d t (n k) - 1) : ℝ) := by
        rw [hrec]; nlinarith
      have hq_sq : (cfDenSeq a (i * linearGap d t (n k)) : ℝ) ^ 2 ≤
          (16 * (optA B d (n k) s i ^ (n k)) ^ 2) *
            (cfDenSeq a (i * linearGap d t (n k) - 1) : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (cfDenSeq a (i * linearGap d t (n k)) : ℝ),
          mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * optA B d (n k) s i ^ (n k)) hq_pre.le]
      have hq_rpow : ((cfDenSeq a (i * linearGap d t (n k) - 1) : ℝ) ^ 2) ^ (-s) *
            (2 * optA B d (n k) s i ^ (-(n k : ℝ))) ≤
          (2 : ℝ) ^ 5 * optA B d (n k) s i ^ ((2 * s - 1) * (n k : ℝ)) *
            ((cfDenSeq a (i * linearGap d t (n k)) : ℝ) ^ 2) ^ (-s) := by
        have hinv := rpow_neg_le_mul (sq_pos_of_pos hq_pre) (sq_pos_of_pos hq_end)
          (by positivity : 0 < 16 * (optA B d (n k) s i ^ (n k)) ^ 2) hs_pos hq_sq
        have hK : (16 * (optA B d (n k) s i ^ (n k)) ^ 2) ^ s ≤
            16 * optA B d (n k) s i ^ (2 * s * (n k : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast,
            ← Real.rpow_mul hApos.le]
          have h16 : (16 : ℝ) ^ s ≤ 16 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le).trans_eq (Real.rpow_one 16)
          have hexp : (n k * 2 : ℕ) * s = 2 * s * (n k : ℝ) := by push_cast; ring
          rw [hexp]; exact mul_le_mul_of_nonneg_right h16 (by positivity)
        have hAcomb : optA B d (n k) s i ^ (2 * s * (n k : ℝ)) *
              optA B d (n k) s i ^ (-(n k : ℝ)) =
            optA B d (n k) s i ^ ((2 * s - 1) * (n k : ℝ)) := by
          rw [← Real.rpow_add hApos]; congr 1; ring
        calc ((cfDenSeq a (i * linearGap d t (n k) - 1) : ℝ) ^ 2) ^ (-s) *
                (2 * optA B d (n k) s i ^ (-(n k : ℝ)))
            ≤ (16 * optA B d (n k) s i ^ (2 * s * (n k : ℝ)) *
                ((cfDenSeq a (i * linearGap d t (n k)) : ℝ) ^ 2) ^ (-s)) *
                (2 * optA B d (n k) s i ^ (-(n k : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (hinv.trans (mul_le_mul_of_nonneg_right hK (by positivity))) (by positivity)
          _ = (2 : ℝ) ^ 5 * (optA B d (n k) s i ^ (2 * s * (n k : ℝ)) *
                optA B d (n k) s i ^ (-(n k : ℝ))) *
                ((cfDenSeq a (i * linearGap d t (n k)) : ℝ) ^ 2) ^ (-s) := by ring
          _ = _ := by rw [hAcomb]
      have h2_exp : (2 : ℝ) ^ (2 * uCount d t N n p + 4 * padCount d t N n p +
            5 * kCount d t N n p) * (2 : ℝ) ^ (4 * gap) * (2 : ℝ) ^ 5 =
          (2 : ℝ) ^ (2 * uCount d t N n p + 4 * (padCount d t N n p + gap) +
            5 * (kCount d t N n p + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hmin_eq] at hpad_rpow
      simp only [uCount_succ, kCount_succ, padCount_succ, largeProd, hsp, add_zero]
      rw [hmax_eq, ← h2_exp]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpad_rpow
        (by positivity : 0 ≤ 2 * optA B d (n k) s i ^ (-(n k : ℝ))))
        (by positivity : 0 ≤ (2 : ℝ) ^ (2 * uCount d t N n p + 4 * padCount d t N n p +
          5 * kCount d t N n p) * B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (uCount d t N n p : ℝ)) *
          largeProd B d t s N n p)
      have h2 := mul_le_mul_of_nonneg_left hq_rpow (by positivity :
        0 ≤ (2 : ℝ) ^ (2 * uCount d t N n p + 4 * padCount d t N n p + 5 * kCount d t N n p) *
          (2 : ℝ) ^ (4 * gap) * B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (uCount d t N n p : ℝ)) *
          largeProd B d t s N n p)
      linarith

/-! ### Exponent Loss `holderLoss` and Large-Digit Spacing (`§4.3`) -/

/-- Explicit Hölder exponent loss `δ(d, t, B, N) = (11 + (t + 4) * log B / log 2) / f(N)`
vanishing as `N → ∞`, independent of `s`, `M`, the schedule `n`, `len`, and `a`. -/
noncomputable def holderLoss (d t : ℕ) (B : ℝ) (N : ℕ) : ℝ :=
  (11 + ((t : ℝ) + 4) * (Real.log B / Real.log 2)) / (linearGap d t N : ℝ)

/-- Definitional formula for `holderLoss`. -/
theorem holderLoss_def (d t : ℕ) (B : ℝ) (N : ℕ) :
    holderLoss d t B N =
      (11 + ((t : ℝ) + 4) * (Real.log B / Real.log 2)) / (linearGap d t N : ℝ) := by rfl

/-- Nonnegativity of `holderLoss` for `1 ≤ B`. -/
theorem holderLoss_nonneg (d t : ℕ) {B : ℝ} (hB : 1 ≤ B) (N : ℕ) :
    0 ≤ holderLoss d t B N := by
  rw [holderLoss_def]
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- The Hölder exponent loss `holderLoss d t B N` tends to `0` as `N → ∞`. -/
theorem tendsto_holderLoss_zero {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (B : ℝ) :
    Tendsto (fun N ↦ holderLoss d t B N) atTop (𝓝 0) := by
  have hgap : Tendsto (fun N ↦ (linearGap d t N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (strictMono_linearGap hd t).tendsto_atTop
  simpa only [holderLoss_def] using
    tendsto_const_nhds (x := 11 + ((t : ℝ) + 4) * (Real.log B / Real.log 2)) |>.div_atTop hgap

private lemma stepSpec_uBlock_before_largeDigit {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {B s : ℝ} {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) {p k i : ℕ}
    (hp : stepSpec d t N n p = .largeDigit k i) :
    linearGap d t N ^ 2 ≤ p ∧
      ∀ q, p - linearGap d t N ^ 2 ≤ q → q < p → ∃ base, stepSpec d t N n q = .uBlock base := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hk, hi1, hin⟩ := stepSpec_eq_largeDigit_bounds h.valid hp
  have hp_eq : p = largeStepIdx d t N n k i := by
    refine (stepMinIdx_strictMono hd hN1 h.valid).injective ?_
    rw [stepMinIdx_def, stepMinIdx_def, hp, stepSpec_largeStepIdx h.valid hk hi1 hin]
  subst hp_eq
  have hrk := h.sq_le_rBlock hd hk
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hp_val : largeStepIdx d t N n 1 1 = rBlock d t N n 1 := by
        simp [largeStepIdx_def, firstUCount_def]
      rw [hp_val]
      refine ⟨hrk, fun q _ hq ↦ ?_⟩
      have hq_hi : q < cumSteps d t N n 2 := by
        rw [cumSteps_succ, cumSteps_one, zero_add, stageSteps_eq_expanded d t N n le_rfl h.valid,
          firstUCount_def]; simp only [↓reduceIte]; omega
      have hst := (stageOfStep_eq_iff (N := N) h.valid le_rfl).mpr ⟨by simp, hq_hi⟩
      refine ⟨q * linearGap d t N, ?_⟩
      rw [stepSpec_def, hst]; dsimp only
      rw [cumSteps_one, Nat.sub_zero, firstUCount_def]
      simp only [↓reduceIte, ite_eq_left_iff.mpr (fun hno ↦ absurd hq hno)]
    · have hk1 : 1 ≤ k - 1 := by omega
      have hvk := h.sq_le_vBlock hd hN hk1
      have hcum := largeStepIdx_end_succ_eq_cumSteps (N := N) h.valid hk1
      rw [show k - 1 + 1 = k by omega] at hcum
      have hp_val : largeStepIdx d t N n k 1 = cumSteps d t N n k := by
        rw [largeStepIdx_def, firstUCount_def, ite_eq_right_iff.mpr (by omega)]; simp
      rw [hp_val]
      refine ⟨by omega, fun q hq1 hq2 ↦ ?_⟩
      have hq_lo : cumSteps d t N n (k - 1) ≤ q := by
        have : cumSteps d t N n (k - 1) ≤ largeStepIdx d t N n (k - 1) (n (k - 1)) := by
          rw [largeStepIdx_def]; omega
        omega
      have hst := (stageOfStep_eq_iff (N := N) h.valid hk1).mpr
        ⟨hq_lo, by rwa [show k - 1 + 1 = k by omega]⟩
      set k' := k - 1
      have hq_ge : firstUCount d t N n k' + 1 + (n k' - 1) * (rBlock d t N n k' + 1) ≤
          q - cumSteps d t N n k' := by
        have hstage := stageSteps_eq_expanded d t N n hk1 h.valid
        have hcum2 : cumSteps d t N n k = cumSteps d t N n k' + stageSteps d t N n k' := by
          simpa [show k' + 1 = k by omega] using cumSteps_succ d t N n k'
        rw [hstage] at hcum2; omega
      refine ⟨n k' * linearGap d t (n k') +
          (q - cumSteps d t N n k' -
            (firstUCount d t N n k' + 1 + (n k' - 1) * (rBlock d t N n k' + 1))) *
            linearGap d t N, ?_⟩
      rw [stepSpec_def, hst]; dsimp only
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
  · have hp_def : largeStepIdx d t N n k i =
        cumSteps d t N n k + firstUCount d t N n k + 1 +
          (i - 2) * (rBlock d t N n k + 1) + rBlock d t N n k := by
      rw [largeStepIdx_def, ite_eq_right_iff.mpr (by omega)]; omega
    refine ⟨by omega, fun q hq1 hq2 ↦ ?_⟩
    have hq_lo : cumSteps d t N n k ≤ q := by omega
    have hq_hi : q < cumSteps d t N n (k + 1) := by
      rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h.valid]
      have hmul : (i - 2 + 1) * (rBlock d t N n k + 1) ≤ (n k - 1) * (rBlock d t N n k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hmul; omega
    have hst := (stageOfStep_eq_iff (N := N) h.valid hk).mpr ⟨hq_lo, hq_hi⟩
    set r := q - cumSteps d t N n k
    set fu := firstUCount d t N n k
    set rk := rBlock d t N n k
    have hr_gt : fu < r := by omega
    have hr_lt : r < fu + 1 + (n k - 1) * (rk + 1) := by
      have hmul : (i - 2 + 1) * (rk + 1) ≤ (n k - 1) * (rk + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hmul; omega
    set rem := r - (fu + 1) - (i - 2) * (rk + 1)
    have hrem_lt : rem < rk := by omega
    have hu_eq : r - (fu + 1) = rem + (i - 2) * (rk + 1) := by omega
    have hmod : (r - (fu + 1)) % (rk + 1) = rem := by
      rw [hu_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (r - (fu + 1)) / (rk + 1) = i - 2 := by
      rw [hu_eq, Nat.add_mul_div_right _ _ (Nat.succ_pos rk),
        Nat.div_eq_of_lt (by omega), zero_add]
    refine ⟨(i - 2 + 1) * linearGap d t (n k) + rem * linearGap d t N, ?_⟩
    rw [stepSpec_def, hst]; dsimp only
    change (if r < fu then _ else if r = fu then _ else
      if r < fu + 1 + (n k - 1) * (rk + 1) then
        if (r - (fu + 1)) % (rk + 1) < rk then
          StepSpec.uBlock (((r - (fu + 1)) / (rk + 1) + 1) * linearGap d t (n k) +
            (r - (fu + 1)) % (rk + 1) * linearGap d t N)
        else _
      else _) = _
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun hno ↦ absurd hr_lt hno), hmod, hdiv,
      ite_eq_left_iff.mpr (fun hno ↦ absurd hrem_lt hno)]

private def isUBlock : StepSpec → Bool
  | .uBlock _ => true
  | .largeDigit _ _ => false

private lemma uCount_eq_card_filter (d t N : ℕ) (n : ℕ → ℕ) (P : ℕ) :
    uCount d t N n P =
      ((Finset.range P).filter fun p ↦ isUBlock (stepSpec d t N n p) = true).card := by
  induction P with
  | zero => simp
  | succ p ih =>
    rw [uCount_succ, Finset.range_add_one, Finset.filter_insert, ih]
    cases hsp : stepSpec d t N n p with
    | uBlock _ =>
      have hnm : p ∉ (Finset.range p).filter (fun q ↦ isUBlock (stepSpec d t N n q) = true) :=
        fun h ↦ Finset.notMem_range_self (Finset.mem_filter.mp h).1
      rw [ite_eq_left_iff.mpr (fun hno ↦ absurd (by rw [isUBlock]) hno),
        Finset.card_insert_of_notMem hnm]
    | largeDigit _ _ => rw [ite_eq_right_iff.mpr (by simp [isUBlock]), add_zero]

private lemma kCount_eq_card_filter (d t N : ℕ) (n : ℕ → ℕ) (P : ℕ) :
    kCount d t N n P =
      ((Finset.range P).filter fun p ↦ isUBlock (stepSpec d t N n p) = false).card := by
  induction P with
  | zero => simp
  | succ p ih =>
    rw [kCount_succ, Finset.range_add_one, Finset.filter_insert, ih]
    cases hsp : stepSpec d t N n p with
    | uBlock _ => rw [ite_eq_right_iff.mpr (by simp [isUBlock]), add_zero]
    | largeDigit _ _ =>
      have hnm : p ∉ (Finset.range p).filter (fun q ↦ isUBlock (stepSpec d t N n q) = false) :=
        fun h ↦ Finset.notMem_range_self (Finset.mem_filter.mp h).1
      rw [ite_eq_left_iff.mpr (fun hno ↦ absurd (by rw [isUBlock]) hno),
        Finset.card_insert_of_notMem hnm]

private lemma kCount_mul_sq_le_uCount {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ}
    {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) (P : ℕ) :
    kCount d t N n P * linearGap d t N ^ 2 ≤ uCount d t N n P := by
  rw [kCount_eq_card_filter, uCount_eq_card_filter]
  set S_k := (Finset.range P).filter fun p ↦ isUBlock (stepSpec d t N n p) = false
  set S_u := (Finset.range P).filter fun p ↦ isUBlock (stepSpec d t N n p) = true
  set L := linearGap d t N ^ 2
  rw [show S_k.card * L = (S_k ×ˢ Finset.range L).card by
    rw [Finset.card_product, Finset.card_range]]
  refine Finset.card_le_card_of_injOn (fun x : ℕ × ℕ ↦ x.1 - 1 - x.2) ?_ ?_
  · intro ⟨p, r⟩ hpr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hpr
    obtain ⟨hp_mem, hr_lt⟩ := hpr
    have hp_lt : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hp_f : isUBlock (stepSpec d t N n p) = false := (Finset.mem_filter.mp hp_mem).2
    cases hsp : stepSpec d t N n p with
    | uBlock _ => rw [hsp, isUBlock] at hp_f; cases hp_f
    | largeDigit k i =>
      obtain ⟨hp_ge, hub⟩ := stepSpec_uBlock_before_largeDigit hd hN h hsp
      have hr_lt' : r < linearGap d t N ^ 2 := hr_lt
      obtain ⟨base, hbase⟩ := hub (p - 1 - r) (by omega) (by omega)
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [hbase, isUBlock]⟩)
  · intro ⟨p₁, r₁⟩ h₁ ⟨p₂, r₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    dsimp only at heq
    have hge : ∀ p, p ∈ S_k → L ≤ p ∧
        ∀ q, p - L ≤ q → q < p → ∃ b, stepSpec d t N n q = .uBlock b := by
      intro p hp
      have hp_f : isUBlock (stepSpec d t N n p) = false := (Finset.mem_filter.mp hp).2
      cases hsp : stepSpec d t N n p with
      | uBlock _ => rw [hsp, isUBlock] at hp_f; cases hp_f
      | largeDigit k i => exact stepSpec_uBlock_before_largeDigit hd hN h hsp
    have hnotu : ∀ p, p ∈ S_k → ∀ b, stepSpec d t N n p ≠ .uBlock b := by
      intro p hp b hsp
      have hp_f : isUBlock (stepSpec d t N n p) = false := (Finset.mem_filter.mp hp).2
      rw [hsp, isUBlock] at hp_f; cases hp_f
    obtain ⟨hp1_ge, hub1⟩ := hge p₁ h₁.1
    obtain ⟨hp2_ge, hub2⟩ := hge p₂ h₂.1
    have hp_eq : p₁ = p₂ := by
      rcases lt_trichotomy p₁ p₂ with hlt | he | hgt
      · obtain ⟨b, hb⟩ := hub2 p₁ (by omega) hlt; exact absurd hb (hnotu p₁ h₁.1 b)
      · exact he
      · obtain ⟨b, hb⟩ := hub1 p₂ (by omega) hgt; exact absurd hb (hnotu p₂ h₂.1 b)
    subst hp_eq
    exact Prod.ext rfl (by omega)

/-! ### Large-Digit Product Formulas and Fundamental-Interval Hölder Bound (`§4.3`) -/

private noncomputable def largeFactor (B : ℝ) (d t : ℕ) (s : ℝ) (N : ℕ) (n : ℕ → ℕ) (p : ℕ) : ℝ :=
  match stepSpec d t N n p with
  | .uBlock _ => 1
  | .largeDigit k i => optA B d (n k) s i ^ ((2 * s - 1) * (n k : ℝ))

private lemma largeProd_eq_prod_range (B : ℝ) (d t : ℕ) (s : ℝ) (N : ℕ) (n : ℕ → ℕ) (P : ℕ) :
    largeProd B d t s N n P = ∏ p ∈ Finset.range P, largeFactor B d t s N n p := by
  induction P with
  | zero => simp [largeProd]
  | succ p ih => rw [largeProd, ih, Finset.prod_range_succ, largeFactor]

private lemma largeStepIdx_lt_cumSteps_succ {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k i : ℕ} (hk : 1 ≤ k) (hin : i ≤ n k) :
    largeStepIdx d t N n k i < cumSteps d t N n (k + 1) := by
  rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h, largeStepIdx_def]
  have hnk := h.one_le hk
  split_ifs with hi
  · omega
  · have hmul : (i - 2 + 1) * (rBlock d t N n k + 1) ≤ (n k - 1) * (rBlock d t N n k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hmul; omega

private lemma cumSteps_le_largeStepIdx (d t N : ℕ) (n : ℕ → ℕ) (k i : ℕ) :
    cumSteps d t N n k ≤ largeStepIdx d t N n k i := by
  rw [largeStepIdx_def]; omega

private lemma largeStepIdx_strictMono_i {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {k i₁ i₂ : ℕ} (hk : 1 ≤ k)
    (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ n k) :
    largeStepIdx d t N n k i₁ < largeStepIdx d t N n k i₂ := by
  have hlt : stepMinIdx d t N n (largeStepIdx d t N n k i₁) <
      stepMinIdx d t N n (largeStepIdx d t N n k i₂) := by
    rw [stepMinIdx_def, stepMinIdx_def, stepSpec_largeStepIdx h hk h1 (by omega),
      stepSpec_largeStepIdx h hk (by omega) h2]
    exact Nat.mul_lt_mul_of_pos_right h12 (one_le_linearGap hd t (h.one_le hk))
  exact (stepMinIdx_strictMono hd hN h).lt_iff_lt.mp hlt

private lemma prod_Ico_cumSteps_stage {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {B s : ℝ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k j P : ℕ} (hk : 1 ≤ k) (hjn : j ≤ n k) (hhi : P ≤ cumSteps d t N n (k + 1))
    (hiff : ∀ i, 1 ≤ i → i ≤ n k → (largeStepIdx d t N n k i < P ↔ i ≤ j)) :
    ∏ p ∈ Finset.Ico (cumSteps d t N n k) P, largeFactor B d t s N n p =
      ∏ i ∈ Finset.Icc 1 j, optA B d (n k) s i ^ ((2 * s - 1) * (n k : ℝ)) := by
  let S := (Finset.Icc 1 j).image (largeStepIdx d t N n k)
  have hS_sub : S ⊆ Finset.Ico (cumSteps d t N n k) P := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Ico.mpr
      ⟨cumSteps_le_largeStepIdx d t N n k i, (hiff i hi1 (hij.trans hjn)).mpr hij⟩
  have hone : ∀ p ∈ Finset.Ico (cumSteps d t N n k) P, p ∉ S → largeFactor B d t s N n p = 1 := by
    intro p hp hpS; obtain ⟨hp_lo, hp_lt⟩ := Finset.mem_Ico.mp hp; rw [largeFactor]
    cases hsp : stepSpec d t N n p with
    | uBlock _ => rfl
    | largeDigit k' i' =>
      exfalso; obtain ⟨hk', hi1', hin'⟩ := stepSpec_eq_largeDigit_bounds h hsp
      have hst : stageOfStep d t N n p = k :=
        (stageOfStep_eq_iff h hk).mpr ⟨hp_lo, hp_lt.trans_le hhi⟩
      have hp_eq : p = largeStepIdx d t N n k' i' :=
        (stepMinIdx_strictMono hd hN h).injective <| by
          rw [stepMinIdx_def, stepMinIdx_def, hsp, stepSpec_largeStepIdx h hk' hi1' hin']
      have hk_eq : k' = k := by
        have hst' := (stageOfStep_eq_iff (N := N) h hk').mpr
          ⟨cumSteps_le_largeStepIdx d t N n k' i', largeStepIdx_lt_cumSteps_succ h hk' hin'⟩
        rw [← hp_eq, hst] at hst'; exact hst'.symm
      rw [hk_eq] at hp_eq hin'
      exact hpS (Finset.mem_image.mpr ⟨i', Finset.mem_Icc.mpr ⟨hi1',
        (hiff i' hi1' hin').mp (hp_eq ▸ hp_lt)⟩, hp_eq.symm⟩)
  rw [← Finset.prod_subset hS_sub hone, Finset.prod_image (fun i₁ hi₁ i₂ hi₂ heq ↦ by
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hi₁; obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | he | hgt
    · exact absurd heq (largeStepIdx_strictMono_i hd hN h hk h1a hlt (h2b.trans hjn)).ne
    · exact he
    · exact absurd heq.symm (largeStepIdx_strictMono_i hd hN h hk h2a hgt (h1b.trans hjn)).ne)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hi
  rw [largeFactor, stepSpec_largeStepIdx h hk hi1 (hij.trans hjn)]

private lemma largeProd_cumSteps_le {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {B s : ℝ} (hB : 1 ≤ B) (hs0 : 1 / 2 < s) (hs1 : s < 1) {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    largeProd B d t s N n (cumSteps d t N n k) ≤
      B ^ ((linearGap d t (n k) : ℝ) / (2 * (linearGap d t N : ℝ))) := by
  have hN1 : 1 ≤ N := by omega
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hprod_eq : largeProd B d t s N n (cumSteps d t N n k) =
      ∏ l ∈ Finset.Ico 1 k, B ^ ((2 * s - 1) * (d : ℝ) * (n l : ℝ) ^ 2) := by
    induction k, hk using Nat.le_induction with
    | base => simp [largeProd]
    | succ m hm ih =>
      rw [largeProd_eq_prod_range,
        ← Finset.prod_range_mul_prod_Ico _ (cumSteps_mono (Nat.le_succ m)),
        ← largeProd_eq_prod_range, ih, Finset.prod_Ico_succ_top hm]
      congr 1
      rw [prod_Ico_cumSteps_stage hd hN1 h.valid hm le_rfl le_rfl
        (fun i _ hin ↦ ⟨fun _ ↦ hin, fun _ ↦ largeStepIdx_lt_cumSteps_succ h.valid hm hin⟩),
        ← finset_prod_rpow _ _ _ (fun i _ ↦
          (lt_of_lt_of_le zero_lt_one
            (one_le_optA hB d (h.valid.one_le hm) (by linarith) hs1 i)).le),
        prod_optA_eq_pow hB d (h.valid.one_le hm) (by linarith) hs1,
        ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
      congr 1; push_cast; ring
  rw [hprod_eq, ← Real.rpow_sum_of_pos hB0]
  refine Real.rpow_le_rpow_of_exponent_le hB ?_
  have hfN_pos : (0 : ℝ) < linearGap d t N := Nat.cast_pos.mpr (one_le_linearGap hd t hN1)
  have hsum_le : ∑ l ∈ Finset.Ico 1 k, (2 * s - 1) * (d : ℝ) * (n l : ℝ) ^ 2 ≤
      ∑ l ∈ Finset.Ico 1 k, (n l : ℝ) * (linearGap d t (n l) : ℝ) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hd_le : (d : ℝ) * (n l : ℝ) ≤ (linearGap d t (n l) : ℝ) := by
      rw [linearGap_apply]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
    have h1 : (d : ℝ) * (n l : ℝ) ^ 2 ≤ (n l : ℝ) * (linearGap d t (n l) : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n l)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n l))
      (Nat.cast_nonneg (α := ℝ) (linearGap d t (n l)))]
  have hnat_sum : 2 * (linearGap d t N : ℝ) *
      ∑ l ∈ Finset.Ico 1 k, (n l : ℝ) * (linearGap d t (n l) : ℝ) ≤ (linearGap d t (n k) : ℝ) := by
    have h0 : ((2 * linearGap d t N * ∑ l ∈ Finset.Ico 1 k, n l * linearGap d t (n l) : ℕ) : ℝ) ≤
        (linearGap d t (n k) : ℝ) := by exact_mod_cast two_mul_fN_sum_le_linearGap hd hN h hk
    simpa [Nat.cast_sum] using h0
  rw [le_div_iff₀ (by positivity)]; nlinarith

private lemma cor1_rpow {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∏ i ∈ Finset.Icc 1 j, optA B d m s i ^ ((2 * s - 1) * (m : ℝ)) =
      optA B d m s 1 ^ (s * (j : ℝ) * (m : ℝ)) * optA B d m s j ^ (-(1 - s) * (m : ℝ)) := by
  have hApos : ∀ i, 0 < optA B d m s i := fun i ↦
    lt_of_lt_of_le zero_lt_one (one_le_optA hB d hm hs0 hs1 i)
  have hPpos : 0 < ∏ i ∈ Finset.Icc 1 j, optA B d m s i := Finset.prod_pos fun i _ ↦ hApos i
  rw [← finset_prod_rpow _ _ _ (fun i _ ↦ (hApos i).le)]
  set P := ∏ i ∈ Finset.Icc 1 j, optA B d m s i
  have h1 : P ^ (2 * s - 1) = optA B d m s 1 ^ (s * (j : ℝ)) * optA B d m s j ^ (-(1 - s)) := by
    have hlog := congrArg Real.log (prod_optA_eq_cor1 hB d hm hs0 hs1 hj1 hjm)
    rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos (hApos 1) _)
        (Real.rpow_pos_of_pos (hApos j) _)).ne' (Real.rpow_pos_of_pos hPpos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (hApos 1) _).ne'
        (Real.rpow_pos_of_pos (hApos j) _).ne',
      Real.log_rpow (hApos 1), Real.log_rpow (hApos j), Real.log_rpow hPpos] at hlog
    rw [Real.rpow_def_of_pos hPpos, Real.rpow_def_of_pos (hApos 1),
      Real.rpow_def_of_pos (hApos j), ← Real.exp_add]
    congr 1; linarith
  rw [Real.rpow_mul hPpos.le, h1,
    Real.mul_rpow (Real.rpow_nonneg (hApos 1).le _) (Real.rpow_nonneg (hApos j).le _),
    ← Real.rpow_mul (hApos 1).le, ← Real.rpow_mul (hApos j).le]

private lemma cor2_rpow {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
    optA B d m s j ^ (-(1 - s) * (m : ℝ)) * optA B d m s (j + 1) ^ (s * (m : ℝ)) =
      optA B d m s 1 ^ (s * (m : ℝ)) := by
  have hApos : ∀ i, 0 < optA B d m s i := fun i ↦
    lt_of_lt_of_le zero_lt_one (one_le_optA hB d hm hs0 hs1 i)
  have hlog := s_mul_log_optA_succ hB d hm hs0 hs1 hj1 hjm
  rw [Real.rpow_def_of_pos (hApos j), Real.rpow_def_of_pos (hApos (j + 1)),
    Real.rpow_def_of_pos (hApos 1), ← Real.exp_add]
  congr 1; nlinarith

private lemma optA_one_mul_le {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n)
    {k j : ℕ} (hk : 1 ≤ k) :
    optA B d (n k) s 1 ^ (s * (j : ℝ) * (n k : ℝ)) ≤
      B ^ (((2 * s - 1) + 1 / (linearGap d t N : ℝ)) * ((j * linearGap d t (n k) : ℕ) : ℝ)) := by
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hApos : 0 < optA B d (n k) s 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_optA hB.le d (h.valid.one_le hk) (by linarith) hs1 1)
  have hfN_pos : (0 : ℝ) < linearGap d t N := Nat.cast_pos.mpr (one_le_linearGap hd t (by omega))
  calc optA B d (n k) s 1 ^ (s * (j : ℝ) * (n k : ℝ))
      = (optA B d (n k) s 1 ^ s) ^ ((j : ℝ) * (n k : ℝ)) := by
        rw [← Real.rpow_mul hApos.le]; congr 1; ring
    _ ≤ (B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ))) ^ ((j : ℝ) * (n k : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hApos.le _) (h.optA_one_rpow_le hk) (by positivity)
    _ = B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * ((j : ℝ) * ((d : ℝ) * (n k : ℝ)))) := by
        rw [← Real.rpow_mul hB0.le]; congr 1; ring
    _ ≤ B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * ((j * linearGap d t (n k) : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hB.le ?_
        have h2s : 0 < 2 * s - 1 := by linarith
        have hdn : (d : ℝ) * (n k : ℝ) ≤ (linearGap d t (n k) : ℝ) := by
          rw [linearGap_apply]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
        push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdn (Nat.cast_nonneg j))
          (by positivity)

private lemma largeProd_general_le {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n)
    {P : ℕ} (hP : 1 ≤ P) :
    largeProd B d t s N n P ≤
      B ^ ((2 * s - 1) * (endIdx d t N n P : ℝ) +
        (2 : ℝ) * ((endIdx d t N n P : ℝ) / (linearGap d t N : ℝ))) := by
  have hN1 : 1 ≤ N := by omega
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hfN_pos : (0 : ℝ) < linearGap d t N := Nat.cast_pos.mpr (one_le_linearGap hd t hN1)
  obtain ⟨hk, hp_lo, hp_hi⟩ := stageOfStep_spec (N := N) h.valid (P - 1)
  generalize hk_eq : stageOfStep d t N n (P - 1) = k at hk hp_lo hp_hi
  have hP_lo : cumSteps d t N n k ≤ P := by omega
  have hP_hi : P ≤ cumSteps d t N n (k + 1) := by omega
  let S := (Finset.Icc 1 (n k)).filter fun i ↦ largeStepIdx d t N n k i < P
  by_cases hS : S.Nonempty
  · set j := S.max' hS
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj_mem.1
    have hj_lt : largeStepIdx d t N n k j < P := hj_mem.2
    have hiff : ∀ i, 1 ≤ i → i ≤ n k → (largeStepIdx d t N n k i < P ↔ i ≤ j) := fun i hi1 hin ↦
      ⟨fun hlt ↦ Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hin⟩, hlt⟩),
       fun hij ↦ by
         rcases eq_or_lt_of_le hij with rfl | hlt
         · exact hj_lt
         · exact (largeStepIdx_strictMono_i hd hN1 h.valid hk hi1 hlt hjn).trans hj_lt⟩
    have hsplit : largeProd B d t s N n P =
        largeProd B d t s N n (cumSteps d t N n k) *
          ∏ i ∈ Finset.Icc 1 j, optA B d (n k) s i ^ ((2 * s - 1) * (n k : ℝ)) := by
      rw [largeProd_eq_prod_range, ← Finset.prod_range_mul_prod_Ico _ hP_lo,
        ← largeProd_eq_prod_range, prod_Ico_cumSteps_stage hd hN1 h.valid hk hjn hP_hi hiff]
    have hj_end : j * linearGap d t (n k) ≤ endIdx d t N n P := by
      have hle : stepMaxIdx d t N n (largeStepIdx d t N n k j) ≤ stepMaxIdx d t N n (P - 1) :=
        (stepMaxIdx_strictMono hd hN1 h.valid).monotone (by omega)
      rw [stepMaxIdx_def, stepSpec_largeStepIdx h.valid hk hj1 hjn] at hle
      cases P with | zero => omega | succ q => rw [endIdx_succ]; exact hle
    have hAj_le1 : optA B d (n k) s j ^ (-(1 - s) * (n k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_optA hB.le d (h.valid.one_le hk) (by linarith) hs1 j)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (n k)])
    have hA1_pos : 0 < optA B d (n k) s 1 :=
      lt_of_lt_of_le zero_lt_one (one_le_optA hB.le d (h.valid.one_le hk) (by linarith) hs1 1)
    have hAj_pos : 0 < optA B d (n k) s j :=
      lt_of_lt_of_le zero_lt_one (one_le_optA hB.le d (h.valid.one_le hk) (by linarith) hs1 j)
    rw [hsplit, cor1_rpow hB.le d (h.valid.one_le hk) (by linarith) hs1 hj1 hjn]
    have hprod_le : largeProd B d t s N n (cumSteps d t N n k) *
          (optA B d (n k) s 1 ^ (s * (j : ℝ) * (n k : ℝ)) *
            optA B d (n k) s j ^ (-(1 - s) * (n k : ℝ))) ≤
        B ^ ((linearGap d t (n k) : ℝ) / (2 * (linearGap d t N : ℝ))) *
          B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * ((j * linearGap d t (n k) : ℕ) : ℝ)) := by
      have h1 : optA B d (n k) s 1 ^ (s * (j : ℝ) * (n k : ℝ)) *
            optA B d (n k) s j ^ (-(1 - s) * (n k : ℝ)) ≤
          B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * ((j * linearGap d t (n k) : ℕ) : ℝ)) :=
        (mul_le_of_le_one_right (by positivity) hAj_le1).trans
          (optA_one_mul_le hd hN hB hs0 hs1 h hk (j := j))
      exact mul_le_mul (largeProd_cumSteps_le hd hN hB.le hs0 hs1 h hk) h1
        (by positivity) (by positivity)
    refine hprod_le.trans ?_
    rw [← Real.rpow_add hB0]
    refine Real.rpow_le_rpow_of_exponent_le hB.le ?_
    have h1 : ((j * linearGap d t (n k) : ℕ) : ℝ) ≤ (endIdx d t N n P : ℝ) := by
      exact_mod_cast hj_end
    have h2 : (linearGap d t (n k) : ℝ) ≤ (endIdx d t N n P : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ hj1).trans hj_end
    have hdiv1 : (linearGap d t (n k) : ℝ) / (2 * (linearGap d t N : ℝ)) ≤
        (endIdx d t N n P : ℝ) / (linearGap d t N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hfN_pos]; nlinarith
    have hdiv2 : (1 / (linearGap d t N : ℝ)) * ((j * linearGap d t (n k) : ℕ) : ℝ) ≤
        (endIdx d t N n P : ℝ) / (linearGap d t N : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right h1 hfN_pos.le
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hk1 : k = 1 := by
      by_contra hne
      have h1 : largeStepIdx d t N n k 1 = cumSteps d t N n k := by
        rw [largeStepIdx_def, firstUCount_def, ite_eq_right_iff.mpr (by omega)]; simp
      have hmem : 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, h.valid.one_le hk⟩, by omega⟩
      simp [hS] at hmem
    subst hk1
    have hsplit : largeProd B d t s N n P = 1 := by
      rw [largeProd_eq_prod_range, ← Finset.prod_range_mul_prod_Ico _ hP_lo,
        ← largeProd_eq_prod_range,
        prod_Ico_cumSteps_stage hd hN1 h.valid le_rfl (Nat.zero_le _) hP_hi
          (fun i hi1 hin ↦ ⟨fun hlt ↦ by
            have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hin⟩, hlt⟩
            simp [hS] at hmem, fun h0 ↦ by omega⟩), cumSteps_one, largeProd]
      simp
    rw [hsplit]; have : 0 < 2 * s - 1 := by linarith
    exact Real.one_le_rpow hB.le (by positivity)

private lemma largeProd_before_largeDigit_le {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {B s : ℝ} (hB : 1 < B) (hs0 : 1 / 2 < s) (hs1 : s < 1) {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hin : i ≤ n k) :
    let P := largeStepIdx d t N n k i
    largeProd B d t s N n P * optA B d (n k) s i ^ (s * (n k : ℝ)) ≤
      B ^ ((linearGap d t N : ℝ) + 2) *
        B ^ ((2 * s - 1) * (endIdx d t N n P : ℝ) +
          (2 : ℝ) * ((endIdx d t N n P : ℝ) / (linearGap d t N : ℝ))) := by
  dsimp only; set P := largeStepIdx d t N n k i
  have hN1 : 1 ≤ N := by omega
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hfN_pos : (0 : ℝ) < linearGap d t N := Nat.cast_pos.mpr (one_le_linearGap hd t hN1)
  have hifk_le : i * linearGap d t (n k) ≤ endIdx d t N n P + linearGap d t N := by
    have hgap := (stepGap_bounds hd hN h P).1
    have hmin : stepMinIdx d t N n P = i * linearGap d t (n k) := by
      rw [stepMinIdx_def, stepSpec_largeStepIdx h.valid hk hi1 hin]
    rw [hmin] at hgap
    omega
  have hP_lo : cumSteps d t N n k ≤ P := cumSteps_le_largeStepIdx d t N n k i
  have hP_hi : P ≤ cumSteps d t N n (k + 1) := (largeStepIdx_lt_cumSteps_succ h.valid hk hin).le
  have hA1_pos : 0 < optA B d (n k) s 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_optA hB.le d (h.valid.one_le hk) (by linarith) hs1 1)
  have hcomb : largeProd B d t s N n P * optA B d (n k) s i ^ (s * (n k : ℝ)) =
      largeProd B d t s N n (cumSteps d t N n k) *
        optA B d (n k) s 1 ^ (s * (i : ℝ) * (n k : ℝ)) := by
    rw [largeProd_eq_prod_range, ← Finset.prod_range_mul_prod_Ico _ hP_lo,
      ← largeProd_eq_prod_range, prod_Ico_cumSteps_stage hd hN1 h.valid hk (by omega : i - 1 ≤ n k)
        hP_hi (fun i' hi1' hin' ↦ ⟨fun hlt ↦ by
          by_contra hgt; rcases eq_or_lt_of_le (by omega : i ≤ i') with rfl | hlt'
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (largeStepIdx_strictMono_i hd hN1 h.valid hk hi1 hlt' hin'),
          fun hle ↦ largeStepIdx_strictMono_i hd hN1 h.valid hk hi1' (by omega) hin⟩), mul_assoc]
    congr 1
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · simp
    · rw [cor1_rpow hB.le d (h.valid.one_le hk) (by linarith) hs1 (by omega : 1 ≤ i - 1) (by omega),
        mul_assoc]
      have hcor2 := cor2_rpow hB.le d (h.valid.one_le hk) (by linarith) hs1 (by omega : 1 ≤ i - 1)
        (by omega : i - 1 < n k)
      rw [show i - 1 + 1 = i by omega] at hcor2
      rw [hcor2, ← Real.rpow_add hA1_pos]; congr 1; rw [Nat.cast_sub hi1, Nat.cast_one]; ring
  rw [hcomb]
  refine (mul_le_mul (largeProd_cumSteps_le hd hN hB.le hs0 hs1 h hk)
    (optA_one_mul_le hd hN hB hs0 hs1 h hk (j := i)) (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]
  refine Real.rpow_le_rpow_of_exponent_le hB.le ?_
  have h1 : ((i * linearGap d t (n k) : ℕ) : ℝ) ≤
      (endIdx d t N n P : ℝ) + (linearGap d t N : ℝ) := by exact_mod_cast hifk_le
  have h2 : (linearGap d t (n k) : ℝ) ≤
      (endIdx d t N n P : ℝ) + (linearGap d t N : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ hi1).trans hifk_le
  have hdiv1 : (linearGap d t (n k) : ℝ) / (2 * (linearGap d t N : ℝ)) ≤
      (endIdx d t N n P : ℝ) / (linearGap d t N : ℝ) + 1 := by
    rw [div_add_one hfN_pos.ne', div_le_div_iff₀ (by positivity) hfN_pos]; nlinarith
  have hdiv2 : (1 / (linearGap d t N : ℝ)) * ((i * linearGap d t (n k) : ℕ) : ℝ) ≤
      (endIdx d t N n P : ℝ) / (linearGap d t N : ℝ) + 1 := by
    rw [one_div_mul_eq_div, div_add_one hfN_pos.ne']
    exact div_le_div_of_nonneg_right h1 hfN_pos.le
  nlinarith

/-- Uniform fundamental-interval Hölder bound (`§4.3` of `arXiv:2309.00353`): for any rapid
schedule `n` and supercritical parameters `1 < levelCritSum d t (Icc 1 M) B s N`, there exists a
constant `C > 0` (independent of `len` and `a`) such that every admissible fundamental interval
`J_len(a)` satisfies `μ(J_len(a)) ≤ C * diam(J_len(a))^(s - holderLoss d t B N)`. -/
theorem cantorMeasure_fundInterval_holder {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hu : 1 < levelCritSum d t (Icc 1 M) B s N) {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) :
    ∃ C : ℝ, 0 < C ∧ ∀ len, 1 ≤ len → ∀ a : ℕ → ℕ, admissiblePrefix d t B s M N n len a →
      cantorMeasure d t B s M N n hB.le (by linarith) hs1 (by omega) h.valid
          (fundInterval d t B s M N n len a) ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (Metric.diam (fundInterval d t B s M N n len a)) ^
            (s - holderLoss d t B N) := by
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hs_pos : 0 < s := by linarith
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  have hfN_pos : (0 : ℝ) < linearGap d t N := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB.le
  set δ := holderLoss d t B N
  have hδ0 : 0 ≤ δ := holderLoss_nonneg d t hB.le N
  let C : ℝ := 32 * (2 : ℝ) ^ 11 * B ^ ((linearGap d t N : ℝ) + (t : ℝ) + 6) *
    (2 * (M : ℝ)) ^ (2 * linearGap d t N)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun len hlen a ha ↦ ?_⟩
  have ha1 := admissiblePrefix_one_le hd hB.le hs_pos hs1 h.valid ha
  have hq_pos : (0 : ℝ) < cfDenSeq a len := Nat.cast_pos.mpr (cfDenSeq_pos ha1)
  set D := Metric.diam (fundInterval d t B s M N n len a)
  have hdiam_le : D ≤ 1 / (cfDenSeq a len : ℝ) ^ 2 :=
    diam_fundInterval_le hd hB.le hs_pos hs1 M N h.valid hlen ha1
  have hdiam_pos : 0 < D := by
    cases hcls : classifyIndex d t N n (len + 1) with
    | uBlock _ _ =>
      exact lt_of_lt_of_le (by positivity)
        (diam_fundInterval_uBlock_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
    | pad2 =>
      exact lt_of_lt_of_le (by positivity)
        (diam_fundInterval_pad2_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
    | largeDigit k i =>
      obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h.valid (by omega) hcls
      have hApos := lt_of_lt_of_le zero_lt_one
        (one_le_optA hB.le d (h.valid.one_le hk) hs_pos hs1 i)
      exact lt_of_lt_of_le (by positivity)
        (diam_fundInterval_largeDigit_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
  rw [ENNReal.ofReal_rpow_of_pos hdiam_pos, ← ENNReal.ofReal_mul hC_pos.le]
  set P := completedSteps d t N n len
  have hP_lt : ∀ p, p < P ↔ stepMaxIdx d t N n p ≤ len :=
    mem_range_completedSteps_iff hd hN1 h.valid len
  have hlen_lt_max : len < stepMaxIdx d t N n P := by
    by_contra hle; exact lt_irrefl P ((hP_lt P).mpr (Nat.not_lt.mp hle))
  have hL0_le : endIdx d t N n P ≤ len := by
    cases hP_eq : P with
    | zero => rw [endIdx_zero]; exact Nat.zero_le len
    | succ q => rw [endIdx_succ]; exact (hP_lt q).mp (by omega)
  have hgapP := stepGap_bounds hd hN h P
  have hlen_sub_L0 : len - endIdx d t N n P < linearGap d t N := by
    cases hsp : stepSpec d t N n P with
    | uBlock base =>
      have hmin := hgapP.2 base hsp
      have hmin' : stepMinIdx d t N n P = base + 1 := by rw [stepMinIdx_def, hsp]
      have hmax' : stepMaxIdx d t N n P = base + linearGap d t N := by rw [stepMaxIdx_def, hsp]
      omega
    | largeDigit k i =>
      have hmin' : stepMinIdx d t N n P = i * linearGap d t (n k) := by rw [stepMinIdx_def, hsp]
      have hmax' : stepMaxIdx d t N n P = i * linearGap d t (n k) := by rw [stepMaxIdx_def, hsp]
      have := hgapP.1; omega
  have ha_le_M : ∀ j, endIdx d t N n P < j → j ≤ len → a j ≤ M := by
    intro j hj1 hj2
    have hcon := (admissiblePrefix_iff d t B s M N n len a).mp ha j (by omega) hj2
    rw [stepConstraint_def] at hcon
    cases hcls : classifyIndex d t N n j with
    | uBlock _ _ => rw [hcls] at hcon; exact hcon.2
    | pad2 => rw [hcls] at hcon; omega
    | largeDigit k i =>
      exfalso
      obtain ⟨hk, hi1, hin, hj_eq, hsp⟩ :=
        classifyIndex_eq_largeDigit_imp hd h.valid (by omega) hcls
      have hmax_q : stepMaxIdx d t N n (largeStepIdx d t N n k i) = j := by
        rw [stepMaxIdx_def, hsp, hj_eq]
      have hq_lt : largeStepIdx d t N n k i < P := (hP_lt _).mpr (hmax_q.le.trans hj2)
      cases hP_eq : P with
      | zero => omega
      | succ r =>
        have hle :=
          (stepMaxIdx_strictMono hd hN1 h.valid).monotone (by omega : largeStepIdx d t N n k i ≤ r)
        rw [hP_eq, endIdx_succ] at hj1; omega
  have hq_rel : (cfDenSeq a len : ℝ) ≤
      (2 * (M : ℝ)) ^ linearGap d t N * (cfDenSeq a (endIdx d t N n P) : ℝ) := by
    have hM1r : (1 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1; linarith
    exact (cfDenSeq_le_two_mul_pow_mul hM1 hL0_le ha1 ha_le_M).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1r hlen_sub_L0.le) (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos P with hP0 | hP_pos
  · have hmeas_le1 : cantorMeasure d t B s M N n hB.le hs_pos hs1 hM1 h.valid
        (fundInterval d t B s M N n len a) ≤ 1 := by
      have := isProbabilityMeasure_cantorMeasure d t B s M N n hd hB.le hs_pos hs1 hM1 hN1 h.valid
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    refine hmeas_le1.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlen_lt_fN : len < linearGap d t N := by rw [hP0, endIdx_zero] at hlen_sub_L0; omega
    have hq_ub : (cfDenSeq a len : ℝ) ≤ (2 * (M : ℝ)) ^ linearGap d t N := by
      simpa [hP0, cfDenSeq_zero] using hq_rel
    have hsq : (cfDenSeq a len : ℝ) ^ 2 ≤ (2 * (M : ℝ)) ^ (2 * linearGap d t N) := by
      calc (cfDenSeq a len : ℝ) ^ 2 ≤ ((2 * (M : ℝ)) ^ linearGap d t N) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hq_ub 2
        _ = (2 * (M : ℝ)) ^ (2 * linearGap d t N) := by
            rw [← pow_mul, mul_comm (linearGap d t N) 2]
    set K0 : ℝ := 32 * (2 * (M : ℝ)) ^ (2 * linearGap d t N)
    have hK0_ge1 : 1 ≤ K0 := by
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have : (1 : ℝ) ≤ (2 * (M : ℝ)) ^ (2 * linearGap d t N) := one_le_pow₀ (by linarith)
      dsimp [K0]; linarith
    have hK0_le_C : K0 ≤ C := by
      dsimp [K0, C]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
      have h2 : (1 : ℝ) ≤ B ^ ((linearGap d t N : ℝ) + (t : ℝ) + 6) :=
        Real.one_le_rpow hB.le (by positivity)
      nlinarith [show (0 : ℝ) ≤ (2 * (M : ℝ)) ^ (2 * linearGap d t N) by positivity]
    have hdiam_ge : 1 / K0 ≤ D := by
      cases hcls : classifyIndex d t N n (len + 1) with
      | largeDigit k i =>
        exfalso
        obtain ⟨hk, hi1, _, hlen_eq, _⟩ :=
          classifyIndex_eq_largeDigit_imp hd h.valid (by omega) hcls
        have hcube := h.cube_lt_linearGap hd hN hk
        have hfk_le := Nat.le_mul_of_pos_left (linearGap d t (n k)) hi1
        have hpow : linearGap d t N + 1 ≤ linearGap d t N ^ 3 := by
          have h3 : linearGap d t N ^ 3 =
              linearGap d t N * linearGap d t N * linearGap d t N := by ring
          nlinarith
        omega
      | uBlock _ _ =>
        exact (one_div_le_one_div_of_le (by positivity) (by dsimp [K0]; nlinarith)).trans
          (diam_fundInterval_uBlock_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
      | pad2 =>
        have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
        exact (one_div_le_one_div_of_le (by positivity) (by dsimp [K0]; rw [h32]; linarith)).trans
          (diam_fundInterval_pad2_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
    have hdiam_le1 : D ≤ 1 := hdiam_le.trans ((div_le_one (sq_pos_of_pos hq_pos)).mpr (by
      have hq1 : (1 : ℝ) ≤ cfDenSeq a len := by exact_mod_cast cfDenSeq_pos ha1
      nlinarith))
    rcases le_or_gt (s - δ) 0 with hle0 | hgt0
    · nlinarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdiam_pos hdiam_le1 hle0]
    · have hrpow_ge : K0⁻¹ ≤ D ^ (s - δ) := calc
          K0⁻¹ = K0 ^ (-1 : ℝ) := (Real.rpow_neg_one K0).symm
        _ ≤ K0 ^ (-(s - δ)) := Real.rpow_le_rpow_of_exponent_le hK0_ge1 (by linarith)
        _ = (1 / K0) ^ (s - δ) := by
            rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
        _ ≤ D ^ (s - δ) := Real.rpow_le_rpow (by positivity) hdiam_ge hgt0.le
      calc (1 : ℝ) = K0 * K0⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ C * D ^ (s - δ) := mul_le_mul hK0_le_C hrpow_ge (by positivity) hC_pos.le
  · refine (cantorMeasure_fundInterval_le hd hB.le hs_pos hs1 hM1 hN1 h.valid hlen ha).trans
      ((master_step_prod_bound hd hB.le hs0 hs1 hM1 hN1 hu h.valid P
        (admissiblePrefix_mono hL0_le ha)).trans (ENNReal.ofReal_le_ofReal ?_))
    set u := uCount d t N n P; set L0 := endIdx d t N n P
    set q := (cfDenSeq a len : ℝ) ^ 2; set fN := (linearGap d t N : ℝ)
    have hfN_ge2 : (2 : ℝ) ≤ fN := by dsimp only [fN]; exact_mod_cast hfN
    have hq_sq_pos : 0 < q := sq_pos_of_pos hq_pos
    have hk_u := kCount_mul_sq_le_uCount hd hN h P
    have hpad_k := padCount_le_kCount_mul hd hN h P
    have hdecomp := uCount_mul_add_kCount_add_padCount hd hN1 h.valid P
    have hk_le_u : kCount d t N n P ≤ u :=
      (Nat.le_mul_of_pos_right _ (by nlinarith : 0 < linearGap d t N ^ 2)).trans hk_u
    have hpad_le_u : padCount d t N n P ≤ u := by
      have h1 : padCount d t N n P * linearGap d t N ≤ u :=
        (Nat.mul_le_mul_right _ hpad_k).trans (by
          rw [mul_assoc, show linearGap d t N * linearGap d t N = linearGap d t N ^ 2 by ring]
          exact hk_u)
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < linearGap d t N)).trans h1
    have hu_le_L0 : u * linearGap d t N ≤ L0 := by dsimp only [u, L0]; omega
    have hu_L0 : (u : ℝ) ≤ (L0 : ℝ) / fN := by
      rw [le_div_iff₀ hfN_pos]; dsimp only [fN]; exact_mod_cast hu_le_L0
    have h2_bound : (2 : ℝ) ^ (2 * u + 4 * padCount d t N n P + 5 * kCount d t N n P) ≤
        (2 : ℝ) ^ 11 * q ^ (11 / fN) := by
      have h1 : (2 : ℝ) ^ (2 * u + 4 * padCount d t N n P + 5 * kCount d t N n P) ≤
          (2 : ℝ) ^ (11 / fN + (11 / fN) * ((len - 1 : ℕ) : ℝ)) := by
        calc (2 : ℝ) ^ (2 * u + 4 * padCount d t N n P + 5 * kCount d t N n P)
            ≤ (2 : ℝ) ^ (11 * u) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = (2 : ℝ) ^ ((11 * u : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
          _ ≤ (2 : ℝ) ^ (11 / fN + (11 / fN) * ((len - 1 : ℕ) : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hle : (L0 : ℝ) / fN ≤ (len : ℝ) / fN :=
                div_le_div_of_nonneg_right (by exact_mod_cast hL0_le) hfN_pos.le
              rw [Nat.cast_sub hlen, Nat.cast_one]; push_cast
              have hring : 11 / fN + 11 / fN * ((len : ℝ) - 1) = 11 * ((len : ℝ) / fN) := by ring
              linarith
      have h2_11 : (2 : ℝ) ^ (11 / fN) ≤ (2 : ℝ) ^ 11 := by
        rw [← Real.rpow_natCast 2 11]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by rw [div_le_iff₀ hfN_pos]; push_cast; linarith)
      have hrp := rpow_le_cfDenSeq_sq_rpow (K := 2) (c := 11 / fN) hlen ha1 (by norm_num)
        (by positivity)
      rw [div_self hlog2.ne', mul_one] at hrp
      refine h1.trans ?_
      rw [Real.rpow_add two_pos]
      exact mul_le_mul h2_11 hrp (by positivity) (by positivity)
    have hB_u_bound : B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (u : ℝ)) ≤
        B ^ (-(2 * s - 1) * (L0 : ℝ)) * B ^ (((t : ℝ) + 2) * ((L0 : ℝ) / fN)) := by
      rw [← Real.rpow_add hB0]; refine Real.rpow_le_rpow_of_exponent_le hB.le ?_
      have hle_mul : u * (d * N) ≤ L0 :=
        (Nat.mul_le_mul_left _ (by rw [linearGap_apply]; omega)).trans hu_le_L0
      have hdiff : L0 - u * (d * N) ≤ (t + 2) * u := by
        have hgap_eq := linearGap_apply d t N
        rw [hgap_eq] at hdecomp
        have h1 : u * (d * N + t) = u * (d * N) + t * u := by ring
        have h2 : (t + 2) * u = t * u + 2 * u := by ring
        dsimp only [u, L0] at *; omega
      have hdiff_r : (L0 : ℝ) - (d : ℝ) * (N : ℝ) * (u : ℝ) ≤ ((t : ℝ) + 2) * (u : ℝ) := by
        have h1 : ((L0 - u * (d * N) : ℕ) : ℝ) ≤ (((t + 2) * u : ℕ) : ℝ) := by exact_mod_cast hdiff
        rw [Nat.cast_sub hle_mul] at h1; push_cast at h1; linarith
      have hnonneg : (0 : ℝ) ≤ (L0 : ℝ) - (d : ℝ) * (N : ℝ) * (u : ℝ) := by
        have hcast : ((u * (d * N) : ℕ) : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hle_mul
        push_cast at hcast; linarith
      have h2s_le : (2 * s - 1) * ((L0 : ℝ) - (d : ℝ) * (N : ℝ) * (u : ℝ)) ≤
          (L0 : ℝ) - (d : ℝ) * (N : ℝ) * (u : ℝ) :=
        mul_le_of_le_one_left hnonneg (by linarith)
      have ht2 : ((t : ℝ) + 2) * (u : ℝ) ≤ ((t : ℝ) + 2) * ((L0 : ℝ) / fN) :=
        mul_le_mul_of_nonneg_left hu_L0 (by positivity)
      linarith
    have hq_L0_rpow : ((cfDenSeq a L0 : ℝ) ^ 2) ^ (-s) ≤
        (2 * (M : ℝ)) ^ (2 * linearGap d t N) * q ^ (-s) := by
      have hq_L0_pos : (0 : ℝ) < cfDenSeq a L0 :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ ha1 j h1 (h2.trans hL0_le))
      have hsq : q ≤ (2 * (M : ℝ)) ^ (2 * linearGap d t N) * (cfDenSeq a L0 : ℝ) ^ 2 := by
        calc q ≤ ((2 * (M : ℝ)) ^ linearGap d t N * (cfDenSeq a L0 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hq_rel 2
          _ = (2 * (M : ℝ)) ^ (2 * linearGap d t N) * (cfDenSeq a L0 : ℝ) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (linearGap d t N) 2]
      have h1M : (1 : ℝ) ≤ 2 * (M : ℝ) := by
        have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1; linarith
      exact rpow_neg_le_mul_of_one_le (sq_pos_of_pos hq_L0_pos) hq_sq_pos
        (one_le_pow₀ h1M) hs_pos hs1.le hsq
    have hB_t4 : B ^ (((t : ℝ) + 4) * ((L0 : ℝ) / fN)) ≤
        B ^ ((t : ℝ) + 4) * q ^ (((t : ℝ) + 4) * (Real.log B / Real.log 2) / fN) := by
      have h1 : B ^ (((t : ℝ) + 4) * ((L0 : ℝ) / fN)) ≤
          B ^ (((t : ℝ) + 4) / fN + (((t : ℝ) + 4) / fN) * ((len - 1 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hB.le ?_
        rw [Nat.cast_sub hlen, Nat.cast_one]
        have hdiv : (L0 : ℝ) / fN ≤ (len : ℝ) / fN :=
          div_le_div_of_nonneg_right (by exact_mod_cast hL0_le) hfN_pos.le
        have hring : ((t : ℝ) + 4) / fN + ((t : ℝ) + 4) / fN * ((len : ℝ) - 1) =
            ((t : ℝ) + 4) * ((len : ℝ) / fN) := by ring
        rw [hring]; exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      have hBt : B ^ (((t : ℝ) + 4) / fN) ≤ B ^ ((t : ℝ) + 4) :=
        Real.rpow_le_rpow_of_exponent_le hB.le
          (div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ fN))
      have hrp := rpow_le_cfDenSeq_sq_rpow (K := B) (c := ((t : ℝ) + 4) / fN) hlen ha1 hB.le
        (by positivity)
      rw [show ((t : ℝ) + 4) / fN * (Real.log B / Real.log 2) =
        ((t : ℝ) + 4) * (Real.log B / Real.log 2) / fN by ring] at hrp
      refine h1.trans ?_
      rw [Real.rpow_add hB0]
      exact mul_le_mul hBt hrp (by positivity) (by positivity)
    have hcore : largeProd B d t s N n P * q ^ (-s) ≤
        32 * B ^ (fN + 2) * B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * D ^ s := by
      have h32 : (32 : ℝ) ^ s ≤ 32 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le).trans_eq (Real.rpow_one 32)
      have hB1 : (1 : ℝ) ≤ B ^ (fN + 2) := Real.one_le_rpow hB.le (by positivity)
      have hLP_gen := largeProd_general_le hd hN hB hs0 hs1 h hP_pos
      cases hcls : classifyIndex d t N n (len + 1) with
      | uBlock _ _ =>
        have hd_lo :=
          (diam_fundInterval_uBlock_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
        have hqd : q ^ (-s) ≤ 32 * D ^ s :=
          (rpow_neg_le_of_div_le hq_sq_pos (by norm_num : (0 : ℝ) < 32) hs_pos
            ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hd_lo)).trans
            (mul_le_mul_of_nonneg_right h32 (by positivity))
        have h1 := mul_le_mul hLP_gen hqd (by positivity) (by positivity)
        have h2 : B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * (32 * D ^ s) ≤
            32 * B ^ (fN + 2) * B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * D ^ s := by
          have hmul := mul_le_mul_of_nonneg_right hB1 (by positivity :
            0 ≤ 32 * B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * D ^ s)
          linarith
        exact h1.trans h2
      | pad2 =>
        have hd_lo :=
          (diam_fundInterval_pad2_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
        have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
        rw [h25] at hd_lo
        have hqd : q ^ (-s) ≤ 32 * D ^ s :=
          (rpow_neg_le_of_div_le hq_sq_pos (by norm_num : (0 : ℝ) < 32) hs_pos hd_lo).trans
            (mul_le_mul_of_nonneg_right h32 (by positivity))
        have h1 := mul_le_mul hLP_gen hqd (by positivity) (by positivity)
        have h2 : B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * (32 * D ^ s) ≤
            32 * B ^ (fN + 2) * B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * D ^ s := by
          have hmul := mul_le_mul_of_nonneg_right hB1 (by positivity :
            0 ≤ 32 * B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) * D ^ s)
          linarith only [hmul]
        exact h1.trans h2
      | largeDigit k i =>
        obtain ⟨hk, hi1, hin, hlen_eq, hsp⟩ :=
          classifyIndex_eq_largeDigit_imp hd h.valid (by omega) hcls
        have hP_eq : P = largeStepIdx d t N n k i := le_antisymm
          (by by_contra hgt; have := (hP_lt (largeStepIdx d t N n k i)).mp (by omega)
              rw [stepMaxIdx_def, hsp] at this; dsimp only at this; rw [← hlen_eq] at this; omega)
          (by by_contra hlt
              have := stepMaxIdx_lt_stepMinIdx hd hN1 h.valid
                (by omega : P < largeStepIdx d t N n k i)
              rw [stepMinIdx_def, hsp] at this; dsimp only at this; rw [← hlen_eq] at this; omega)
        have hApos : 0 < optA B d (n k) s i :=
          lt_of_lt_of_le zero_lt_one (one_le_optA hB.le d (h.valid.one_le hk) hs_pos hs1 i)
        have hd_lo :=
          (diam_fundInterval_largeDigit_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha1 hcls).1
        have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
        rw [h25] at hd_lo
        have hqd : q ^ (-s) ≤ 32 * optA B d (n k) s i ^ (s * (n k : ℝ)) * D ^ s := by
          have hr := rpow_neg_le_of_div_le hq_sq_pos
            (by positivity : 0 < 32 * optA B d (n k) s i ^ (n k)) hs_pos hd_lo
          have hKs : (32 * optA B d (n k) s i ^ (n k)) ^ s ≤
              32 * optA B d (n k) s i ^ (s * (n k : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul hApos.le, mul_comm (n k : ℝ) s]
            exact mul_le_mul_of_nonneg_right h32 (by positivity)
          exact hr.trans (mul_le_mul_of_nonneg_right hKs (by positivity))
        have hLP := largeProd_before_largeDigit_le hd hN hB hs0 hs1 h hk hi1 hin
        rw [← hP_eq] at hLP
        have h1 :=
          mul_le_mul_of_nonneg_left hqd (largeProd_pos hB.le hs_pos hs1 (N := N) h.valid P).le
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLP (by norm_num : (0 : ℝ) ≤ 32))
          (Real.rpow_nonneg hdiam_pos.le s)
        linarith only [h1, h2]
    have hq_diam_δ : q ^ δ ≤ D ^ (-δ) := by
      have hinv : q ≤ D⁻¹ := by rw [le_inv_comm₀ hq_sq_pos hdiam_pos, ← one_div]; exact hdiam_le
      calc q ^ δ ≤ (D⁻¹) ^ δ := Real.rpow_le_rpow hq_sq_pos.le hinv hδ0
        _ = D ^ (-δ) := by rw [Real.inv_rpow hdiam_pos.le, Real.rpow_neg hdiam_pos.le]
    have hq_exp_eq : q ^ (11 / fN) * q ^ (((t : ℝ) + 4) * (Real.log B / Real.log 2) / fN) =
        q ^ δ := by
      rw [← Real.rpow_add hq_sq_pos]; congr 1; dsimp [δ, fN]; rw [holderLoss_def]; ring
    have hB_cancel : B ^ (-(2 * s - 1) * (L0 : ℝ)) * B ^ (((t : ℝ) + 2) * ((L0 : ℝ) / fN)) *
        B ^ ((2 * s - 1) * (L0 : ℝ) + 2 * ((L0 : ℝ) / fN)) =
        B ^ (((t : ℝ) + 4) * ((L0 : ℝ) / fN)) := by
      rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; congr 1; ring
    have hB_const : B ^ (fN + 2) * B ^ ((t : ℝ) + 4) = B ^ (fN + (t : ℝ) + 6) := by
      rw [← Real.rpow_add hB0]; congr 1; ring
    have hLP0 := (largeProd_pos hB.le hs_pos hs1 (N := N) h.valid P).le
    have hs1_le : (2 : ℝ) ^ (2 * u + 4 * padCount d t N n P + 5 * kCount d t N n P) *
          B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ) * (u : ℝ)) * largeProd B d t s N n P *
          ((cfDenSeq a L0 : ℝ) ^ 2) ^ (-s) ≤
        ((2 : ℝ) ^ 11 * q ^ (11 / fN)) *
          (B ^ (-(2 * s - 1) * (L0 : ℝ)) * B ^ (((t : ℝ) + 2) * ((L0 : ℝ) / fN))) *
          largeProd B d t s N n P * ((2 * (M : ℝ)) ^ (2 * linearGap d t N) * q ^ (-s)) := by
      gcongr
    have hs2_le : (2 : ℝ) ^ 11 * (2 * (M : ℝ)) ^ (2 * linearGap d t N) * q ^ (11 / fN) *
          (B ^ (-(2 * s - 1) * (L0 : ℝ)) * B ^ (((t : ℝ) + 2) * ((L0 : ℝ) / fN))) *
          (largeProd B d t s N n P * q ^ (-s)) ≤
        32 * (2 : ℝ) ^ 11 * (2 * (M : ℝ)) ^ (2 * linearGap d t N) * B ^ (fN + 2) *
          B ^ (((t : ℝ) + 4) * ((L0 : ℝ) / fN)) * q ^ (11 / fN) * D ^ s := by
      have htmp := mul_le_mul_of_nonneg_left hcore (by positivity :
        0 ≤ (2 : ℝ) ^ 11 * (2 * (M : ℝ)) ^ (2 * linearGap d t N) * q ^ (11 / fN) *
          (B ^ (-(2 * s - 1) * (L0 : ℝ)) * B ^ (((t : ℝ) + 2) * ((L0 : ℝ) / fN))))
      rw [← hB_cancel]; linarith only [htmp]
    have hs3_le : 32 * (2 : ℝ) ^ 11 * (2 * (M : ℝ)) ^ (2 * linearGap d t N) * B ^ (fN + 2) *
          B ^ (((t : ℝ) + 4) * ((L0 : ℝ) / fN)) * q ^ (11 / fN) * D ^ s ≤ C * q ^ δ * D ^ s := by
      have htmp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB_t4 (by positivity :
          0 ≤ 32 * (2 : ℝ) ^ 11 * (2 * (M : ℝ)) ^ (2 * linearGap d t N) * B ^ (fN + 2)))
        (by positivity : 0 ≤ q ^ (11 / fN) * D ^ s)
      dsimp only [C]; rw [← hB_const, ← hq_exp_eq]; linarith only [htmp]
    have hs4_le : C * q ^ δ * D ^ s ≤ C * D ^ (s - δ) := by
      have htmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_diam_δ hC_pos.le)
        (Real.rpow_nonneg hdiam_pos.le s)
      have heq : D ^ (-δ) * D ^ s = D ^ (s - δ) := by
        rw [← Real.rpow_add hdiam_pos]; congr 1; ring
      rw [mul_assoc C (D ^ (-δ)), heq] at htmp
      exact htmp
    linarith only [hs1_le, hs2_le, hs3_le, hs4_le]

end Papers.arxiv_2309_00353

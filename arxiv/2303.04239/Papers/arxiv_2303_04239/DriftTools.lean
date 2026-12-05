module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.Defs

/-!
# Drift and Return-Time Exponential Moment Tools (Appendix A of `arXiv:2303.04239`)

Formalization of weighted return sums, iterated return stopping times, and Theorem A.1
(`CReturnTimes`, Meyn–Tweedie Theorem 15.2.5) from Appendix A of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `weightedSumUpTo`, `realWeightedReturnSum`: extended-real and real `r`-weighted trajectory sums
  up to a `WithTop ℕ` horizon and up to `firstReturnTime B`.
* `nthReturn`: iterated return stopping time `T_k` to a measurable set `C`.
* `lintegral_weightedReturnSum_le_of_fosterDrift`, `cReturnTimes`: Theorem A.1 (`CReturnTimes`),
  bounding `𝔼_x[(r^{τ_C} - 1) / (r - 1)]` and `𝔼_x[∑_{k=0}^{τ_C - 1} V(Φ^k) r^k]` by
  `((1 + r * b) / (1 - lam * r)) * V(x)` for `r ∈ (1, lam⁻¹)`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Weighted Return Sums and Iterated Return Stopping Times -/

section SumAndStoppingDefs

variable {S : Type*}

/-- Extended-real `r`-weighted trajectory sum of `V` strictly before a `WithTop ℕ` horizon `t`:
`∑_{k < t} V(ω k) r^k`. -/
def weightedSumUpTo (V : S → ℝ) (r : ℝ) (t : WithTop ℕ) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' k : ℕ, if (k : WithTop ℕ) < t then ENNReal.ofReal (V (ω k) * r ^ k) else 0

/-- Definitional unfolding of `weightedSumUpTo`. -/
theorem weightedSumUpTo_def (V : S → ℝ) (r : ℝ) (t : WithTop ℕ) (ω : ℕ → S) :
    weightedSumUpTo V r t ω =
      ∑' k : ℕ, if (k : WithTop ℕ) < t then ENNReal.ofReal (V (ω k) * r ^ k) else 0 := by rfl

/-- Real-valued `r`-weighted return-time sum up to `firstReturnTime B ω` (totalized via `.untopD 0`
on the null event `{firstReturnTime B ω = ⊤}`). -/
def realWeightedReturnSum (V : S → ℝ) (B : Set S) (r : ℝ) (ω : ℕ → S) : ℝ :=
  ∑ k ∈ Finset.range ((firstReturnTime B ω).untopD 0), V (ω k) * r ^ k

/-- Definitional unfolding of `realWeightedReturnSum`. -/
theorem realWeightedReturnSum_def (V : S → ℝ) (B : Set S) (r : ℝ) (ω : ℕ → S) :
    realWeightedReturnSum V B r ω =
      ∑ k ∈ Finset.range ((firstReturnTime B ω).untopD 0), V (ω k) * r ^ k := by rfl

/-- Iterated positive return time `T_k` to `C`: `T_0 = 0` and
`T_{k+1}(ω) = T_k(ω) + firstReturnTime C (shift^[T_k(ω)] ω)`. -/
def nthReturn (C : Set S) : ℕ → (ℕ → S) → WithTop ℕ
  | 0, _ => 0
  | k + 1, ω =>
    (nthReturn C k ω).recTopCoe ⊤ fun m ↦
      (m : WithTop ℕ) + firstReturnTime C ((shift S)^[m] ω)

/-- `nthReturn C 0 ω = 0`. -/
@[simp]
theorem nthReturn_zero (C : Set S) (ω : ℕ → S) : nthReturn C 0 ω = 0 := by rw [nthReturn]

/-- Recursive step of `nthReturn C (k + 1) ω`. -/
theorem nthReturn_succ (C : Set S) (k : ℕ) (ω : ℕ → S) :
    nthReturn C (k + 1) ω =
      (nthReturn C k ω).recTopCoe ⊤ fun m ↦
        (m : WithTop ℕ) + firstReturnTime C ((shift S)^[m] ω) := by
  rw [nthReturn]

/-- At `k = 1`, `nthReturn C 1` coincides with `firstReturnTime C`. -/
@[simp]
theorem nthReturn_one (C : Set S) (ω : ℕ → S) :
    nthReturn C 1 ω = firstReturnTime C ω := by
  rw [nthReturn_succ, nthReturn_zero, ← WithTop.coe_zero, WithTop.recTopCoe_coe,
    Nat.cast_zero, zero_add, Function.iterate_zero, id_eq]

/-- Weighted trajectory sum up to horizon `0` is `0`. -/
@[simp]
theorem weightedSumUpTo_zero (V : S → ℝ) (r : ℝ) (ω : ℕ → S) :
    weightedSumUpTo V r 0 ω = 0 := by
  simp [weightedSumUpTo]

/-- Monotonicity of `weightedSumUpTo` in the horizon `t`. -/
theorem weightedSumUpTo_mono (V : S → ℝ) (r : ℝ) {t₁ t₂ : WithTop ℕ}
    (hle : t₁ ≤ t₂) (ω : ℕ → S) :
    weightedSumUpTo V r t₁ ω ≤ weightedSumUpTo V r t₂ ω := by
  refine tsum_le_tsum fun k ↦ ?_
  by_cases h1 : (k : WithTop ℕ) < t₁
  · have h2 : (k : WithTop ℕ) < t₂ := lt_of_lt_of_le h1 hle
    simp [h1, h2]
  · simp [h1]

/-- Monotonicity of `weightedSumUpTo` in the rate `r ≥ 0` when `V ≥ 0`. -/
theorem weightedSumUpTo_mono_rate {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {r₂ r₁ : ℝ} (hr₂0 : 0 ≤ r₂) (hle : r₂ ≤ r₁) (t : WithTop ℕ) (ω : ℕ → S) :
    weightedSumUpTo V r₂ t ω ≤ weightedSumUpTo V r₁ t ω := by
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hk : (k : WithTop ℕ) < t
  · simp only [hk, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₂0 hle k) (hV0 _))
  · simp [hk]

/-- Evaluation of `weightedSumUpTo` at a finite horizon `m : ℕ`. -/
theorem weightedSumUpTo_coe (V : S → ℝ) (r : ℝ) (m : ℕ) (ω : ℕ → S) :
    weightedSumUpTo V r (m : WithTop ℕ) ω =
      ∑ k ∈ Finset.range m, ENNReal.ofReal (V (ω k) * r ^ k) := by
  rw [weightedSumUpTo_def]
  have hsum : ∀ k ∉ Finset.range m,
      (if (k : WithTop ℕ) < (m : WithTop ℕ) then ENNReal.ofReal (V (ω k) * r ^ k) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : ¬ (k : WithTop ℕ) < (m : WithTop ℕ) := by
      rw [Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_lt_coe]
      exact not_lt.mpr hk
    simp [hnot]
  rw [tsum_eq_sum hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : (k : WithTop ℕ) < (m : WithTop ℕ) := by
    rw [Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_lt_coe]
    exact Finset.mem_range.mp hk
  simp [hklt]

/-- When `1 ≤ V` and `1 ≤ r`, `weightedSumUpTo V r ⊤ ω = ⊤`. -/
theorem weightedSumUpTo_eq_top_of_ge {V : S → ℝ} (hV1 : ∀ x, 1 ≤ V x)
    {r : ℝ} (hr1 : 1 ≤ r) (ω : ℕ → S) :
    weightedSumUpTo V r ⊤ ω = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne
  have hsum : (N : ℝ≥0∞) ≤ weightedSumUpTo V r ⊤ ω := by
    calc (N : ℝ≥0∞) = ∑ _k ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.range N,
          (if (k : WithTop ℕ) < ⊤ then ENNReal.ofReal (V (ω k) * r ^ k) else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : (k : WithTop ℕ) < ⊤ := by rw [Nat.cast_withTop]; exact WithTop.coe_lt_top k
          simp only [hk, ↓reduceIte]
          exact ENNReal.one_le_ofReal.mpr
            (one_le_mul_of_one_le_of_one_le (hV1 (ω k)) (one_le_pow₀ hr1))
      _ ≤ weightedSumUpTo V r ⊤ ω := sum_le_tsum (Finset.range N)
  exact not_lt_of_ge hsum hN

private lemma ennreal_tsum_split (f : ℕ → ℝ≥0∞) :
    ∀ m : ℕ, ∑' k : ℕ, f k = (∑ k ∈ Finset.range m, f k) + ∑' k : ℕ, f (m + k)
  | 0 => by simp
  | m + 1 => by
    rw [ennreal_tsum_split f m, Finset.sum_range_succ, add_assoc]
    congr 1
    calc ∑' k : ℕ, f (m + k)
        = f (m + 0) + ∑' k : ℕ, f (m + (k + 1)) := tsum_eq_zero_add' CompleteLattice.summable
      _ = f m + ∑' k : ℕ, f (m + 1 + k) := by
          rw [add_zero]
          congr 1
          exact tsum_congr fun k ↦ congrArg f (by omega)

/-- Splitting `weightedSumUpTo` at a finite prefix `m` followed by a shifted tail `t`. -/
theorem weightedSumUpTo_add_coe {V : S → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (m : ℕ)
    (t : WithTop ℕ) (ω : ℕ → S) :
    weightedSumUpTo V r ((m : WithTop ℕ) + t) ω =
      weightedSumUpTo V r (m : WithTop ℕ) ω +
        (ENNReal.ofReal r) ^ m * weightedSumUpTo V r t ((shift S)^[m] ω) := by
  rw [weightedSumUpTo_def, ennreal_tsum_split _ m]
  congr 1
  · rw [weightedSumUpTo_coe]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : (k : WithTop ℕ) < (m : WithTop ℕ) + t := by
      have hkm : (k : WithTop ℕ) < (m : WithTop ℕ) := by
        rw [Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_lt_coe]
        exact Finset.mem_range.mp hk
      exact lt_of_lt_of_le hkm le_self_add
    simp [hklt]
  · rw [weightedSumUpTo_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hlt : ((m + j : ℕ) : WithTop ℕ) < (m : WithTop ℕ) + t ↔ (j : WithTop ℕ) < t := by
      cases t with
      | top => simp
      | coe s =>
        rw [Nat.cast_withTop, Nat.cast_withTop, Nat.cast_withTop, ← WithTop.coe_add,
          WithTop.coe_lt_coe, WithTop.coe_lt_coe]
        omega
    by_cases hj : (j : WithTop ℕ) < t
    · have hm : ((m + j : ℕ) : WithTop ℕ) < (m : WithTop ℕ) + t := hlt.mpr hj
      simp only [hm, hj, ↓reduceIte, shift_iterate_apply m j ω, add_comm j m, pow_add,
        mul_comm (V (ω (m + j))), mul_assoc, ENNReal.ofReal_mul (pow_nonneg hr0 m),
        ENNReal.ofReal_pow hr0 m]
    · simp [hj]

private lemma withTop_ne_top_iff_coe {t : WithTop ℕ} :
    t ≠ ⊤ ↔ ∃ m : ℕ, t = (m : WithTop ℕ) := by
  rw [WithTop.ne_top_iff_exists]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [← hm, Nat.cast_withTop]⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm, Nat.cast_withTop]⟩

/-- On `{firstReturnTime B ω ≠ ⊤}`, `weightedSumUpTo` coincides with `ENNReal.ofReal` of
`realWeightedReturnSum`. -/
theorem weightedSumUpTo_eq_ofReal_realWeightedReturnSum {V : S → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) {B : Set S} {r : ℝ} (hr0 : 0 ≤ r) {ω : ℕ → S}
    (hfin : firstReturnTime B ω ≠ ⊤) :
    weightedSumUpTo V r (firstReturnTime B ω) ω =
      ENNReal.ofReal (realWeightedReturnSum V B r ω) := by
  obtain ⟨m, hm⟩ := withTop_ne_top_iff_coe.mp hfin
  have hu : (firstReturnTime B ω).untopD 0 = m := by rw [hm, Nat.cast_withTop]; rfl
  rw [hm, weightedSumUpTo_coe, realWeightedReturnSum_def, hu, ENNReal.ofReal_sum_of_nonneg]
  intro k _
  exact mul_nonneg (hV0 (ω k)) (pow_nonneg hr0 k)

/-- Nonnegativity of `realWeightedReturnSum` for `V ≥ 0` and `r ≥ 0`. -/
theorem realWeightedReturnSum_nonneg {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (B : Set S) {r : ℝ} (hr0 : 0 ≤ r) (ω : ℕ → S) :
    0 ≤ realWeightedReturnSum V B r ω := by
  rw [realWeightedReturnSum_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hV0 (ω k)) (pow_nonneg hr0 k)

/-- Pointwise geometric comparison `(r^{τ_B} - 1) / (r - 1) ≤ realWeightedReturnSum V B r` when
`1 ≤ V`, `1 < r`, and `firstReturnTime B ω ≠ ⊤`. -/
theorem real_pow_sub_one_div_le_realWeightedReturnSum {V : S → ℝ}
    (hV1 : ∀ x, 1 ≤ V x) {B : Set S} {r : ℝ} (hr1 : 1 < r) {ω : ℕ → S}
    (_hfin : firstReturnTime B ω ≠ ⊤) :
    (r ^ (firstReturnTime B ω).untopD 0 - 1) / (r - 1) ≤
      realWeightedReturnSum V B r ω := by
  set m : ℕ := (firstReturnTime B ω).untopD 0
  have hgeom : (r ^ m - 1) / (r - 1) = ∑ k ∈ Finset.range m, r ^ k := by
    have hmul := mul_geom_sum r m
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
    exact (div_eq_iff hne).mpr (by linarith [hmul])
  rw [hgeom, realWeightedReturnSum_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hrk : 0 ≤ r ^ k := pow_nonneg (zero_le_one.trans hr1.le) k
  nlinarith [hV1 (ω k)]

/-- Pointwise comparison `r^{τ_B} ≤ 1 + (r - 1) * realWeightedReturnSum V B r` when
`1 ≤ V`, `1 < r`, and `firstReturnTime B ω ≠ ⊤`. -/
theorem real_pow_le_one_add_mul_realWeightedReturnSum {V : S → ℝ}
    (hV1 : ∀ x, 1 ≤ V x) {B : Set S} {r : ℝ} (hr1 : 1 < r) {ω : ℕ → S}
    (hfin : firstReturnTime B ω ≠ ⊤) :
    r ^ (firstReturnTime B ω).untopD 0 ≤ 1 + (r - 1) * realWeightedReturnSum V B r ω := by
  have hdiv := real_pow_sub_one_div_le_realWeightedReturnSum hV1 hr1 hfin
  have hpos : 0 < r - 1 := sub_pos.mpr hr1
  have hmul := (div_le_iff₀ hpos).mp hdiv
  linarith

/-- Extended-real exponential return bound: for `1 ≤ V`, `1 ≤ r`, and finite `t`,
`(ENNReal.ofReal r) ^ t.untopD 0 ≤ 1 + ENNReal.ofReal (r - 1) * weightedSumUpTo V r t ω`. -/
theorem ennreal_pow_le_one_add_mul_weightedSumUpTo {V : S → ℝ} (hV1 : ∀ x, 1 ≤ V x)
    {r : ℝ} (hr1 : 1 ≤ r) {t : WithTop ℕ} (ht : t ≠ ⊤) (ω : ℕ → S) :
    (ENNReal.ofReal r) ^ t.untopD 0 ≤ 1 + ENNReal.ofReal (r - 1) * weightedSumUpTo V r t ω := by
  obtain ⟨m, hm⟩ := withTop_ne_top_iff_coe.mp ht
  have hu : t.untopD 0 = m := by rw [hm, Nat.cast_withTop]; rfl
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  rw [hu, hm, weightedSumUpTo_coe]
  have hgeom : (r - 1) * ∑ k ∈ Finset.range m, r ^ k = r ^ m - 1 := by
    simpa [mul_comm] using mul_geom_sum r m
  have hreal : r ^ m ≤ 1 + (r - 1) * ∑ k ∈ Finset.range m, V (ω k) * r ^ k := by
    have hsum : ∑ k ∈ Finset.range m, r ^ k ≤ ∑ k ∈ Finset.range m, V (ω k) * r ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      nlinarith [hV1 (ω k)]
    have hm_mul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr1)
    linarith [hgeom]
  have hle := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_pow hr0, ENNReal.ofReal_add zero_le_one
    (mul_nonneg (sub_nonneg.mpr hr1) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (zero_le_one.trans (hV1 (ω k))) (pow_nonneg hr0 k))),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (sub_nonneg.mpr hr1),
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (zero_le_one.trans (hV1 (ω k))) (pow_nonneg hr0 k)] at hle
  exact hle

/-- Monotonicity of `k ↦ nthReturn C k ω`. -/
theorem nthReturn_monotone (C : Set S) (ω : ℕ → S) : Monotone fun k ↦ nthReturn C k ω := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih =>
    refine ih.trans ?_
    change nthReturn C b ω ≤ nthReturn C (b + 1) ω
    rw [nthReturn_succ]
    cases hn : nthReturn C b ω using WithTop.recTopCoe with
    | top => rw [WithTop.recTopCoe_top]
    | coe m => rw [WithTop.recTopCoe_coe]; exact le_self_add

/-- Each `nthReturn C (k + 1) ω` is at least `k + 1`. -/
theorem one_le_nthReturn_succ (C : Set S) (k : ℕ) (ω : ℕ → S) :
    ((k + 1 : ℕ) : WithTop ℕ) ≤ nthReturn C (k + 1) ω := by
  induction k generalizing ω with
  | zero =>
    rw [nthReturn_one]
    exact one_le_firstReturnTime C ω
  | succ k ih =>
    rw [nthReturn_succ]
    cases hk : nthReturn C (k + 1) ω using WithTop.recTopCoe with
    | top => rw [WithTop.recTopCoe_top]; exact le_top
    | coe m =>
      rw [WithTop.recTopCoe_coe]
      have hm : k + 1 ≤ m := by
        have h1 := (ih ω).trans_eq hk
        rw [Nat.cast_withTop, WithTop.coe_le_coe] at h1
        exact h1
      have hret := one_le_firstReturnTime C ((shift S)^[m] ω)
      calc ((k + 2 : ℕ) : WithTop ℕ)
          = ((k + 1 : ℕ) : WithTop ℕ) + 1 := by norm_cast
        _ ≤ (m : WithTop ℕ) + 1 := by
            rw [Nat.cast_withTop, Nat.cast_withTop]
            exact add_le_add (WithTop.coe_le_coe.mpr hm) le_rfl
        _ ≤ (m : WithTop ℕ) + firstReturnTime C ((shift S)^[m] ω) := add_le_add le_rfl hret

/-- For all `k : ℕ`, `(k : WithTop ℕ) ≤ nthReturn C k ω`. -/
theorem natCast_le_nthReturn (C : Set S) (k : ℕ) (ω : ℕ → S) :
    (k : WithTop ℕ) ≤ nthReturn C k ω := by
  cases k with
  | zero => simp
  | succ k => exact one_le_nthReturn_succ C k ω

/-- Additivity of iterated return times:
`nthReturn C (k + j) ω = nthReturn C k ω + nthReturn C j (shift^[nthReturn C k ω] ω)`. -/
theorem nthReturn_add (C : Set S) (k j : ℕ) (ω : ℕ → S) :
    nthReturn C (k + j) ω =
      (nthReturn C k ω).recTopCoe ⊤ fun m ↦
        (m : WithTop ℕ) + nthReturn C j ((shift S)^[m] ω) := by
  induction j with
  | zero =>
    rw [Nat.add_zero]
    cases hk : nthReturn C k ω using WithTop.recTopCoe with
    | top => rw [WithTop.recTopCoe_top]
    | coe m => rw [WithTop.recTopCoe_coe, nthReturn_zero, add_zero]; rfl
  | succ j ih =>
    rw [← Nat.add_assoc, nthReturn_succ, ih]
    cases hk : nthReturn C k ω using WithTop.recTopCoe with
    | top => simp only [WithTop.recTopCoe_top]
    | coe m =>
      rw [WithTop.recTopCoe_coe, WithTop.recTopCoe_coe, nthReturn_succ]
      cases hj : nthReturn C j ((shift S)^[m] ω) using WithTop.recTopCoe with
      | top => rw [WithTop.recTopCoe_top, add_top, WithTop.recTopCoe_top]
      | coe r =>
        have hadd : (m : WithTop ℕ) + WithTop.some r = WithTop.some (m + r) := by
          rw [Nat.cast_withTop, ← WithTop.coe_add]
        have hadd2 : ((m + r : ℕ) : WithTop ℕ) = (m : WithTop ℕ) + WithTop.some r := by
          rw [Nat.cast_withTop, Nat.cast_withTop, ← WithTop.coe_add]
        rw [WithTop.recTopCoe_coe, hadd, WithTop.recTopCoe_coe, hadd2, add_assoc,
          Nat.add_comm m r, Function.iterate_add_apply]
        rfl

/-- If `nthReturn C (k + 1) ω ≠ ⊤`, then the state at `nthReturn C (k + 1) ω` belongs to `C`. -/
theorem stoppedValue_nthReturn_succ_mem {C : Set S} {k : ℕ} {ω : ℕ → S}
    (hfin : nthReturn C (k + 1) ω ≠ ⊤) :
    stoppedValue (fun n w ↦ w n) (nthReturn C (k + 1)) ω ∈ C := by
  rw [nthReturn_succ] at hfin
  cases hk : nthReturn C k ω using WithTop.recTopCoe with
  | top =>
    rw [hk, WithTop.recTopCoe_top] at hfin
    exact False.elim (hfin rfl)
  | coe m =>
    rw [hk, WithTop.recTopCoe_coe] at hfin
    have hret_ne : firstReturnTime C ((shift S)^[m] ω) ≠ ⊤ := by
      intro htop
      apply hfin
      rw [htop, add_top]
    have hmem : stoppedValue (fun n w ↦ w n) (firstReturnTime C) ((shift S)^[m] ω) ∈ C :=
      hittingAfter_mem_set_of_ne_top hret_ne
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hret_ne
    have hsucc : nthReturn C (k + 1) ω = WithTop.some (m + d) := by
      rw [nthReturn_succ, hk, WithTop.recTopCoe_coe, ← hd, Nat.cast_withTop, ← WithTop.coe_add]
    have hu1 : (nthReturn C (k + 1) ω).untopA = m + d := by rw [hsucc]; rfl
    have hu2 : (firstReturnTime C ((shift S)^[m] ω)).untopA = d := by rw [← hd]; rfl
    dsimp only [stoppedValue] at hmem ⊢
    rw [hu1, add_comm m d, ← shift_iterate_apply m d ω, ← hu2]
    exact hmem

/-- Decomposition of `firstReturnTime B ω` past an earlier finite return `nthReturn C k ω`:
if `nthReturn C k ω < firstReturnTime B ω`, then
`firstReturnTime B ω = T_k + τ_B(shift^[T_k] ω)`. -/
theorem firstReturnTime_eq_add_of_gt_nthReturn {C B : Set S} {k : ℕ} {ω : ℕ → S}
    (hk : nthReturn C k ω ≠ ⊤) (hlt : nthReturn C k ω < firstReturnTime B ω) :
    firstReturnTime B ω =
      ((nthReturn C k ω).untopA : WithTop ℕ) +
        firstReturnTime B ((shift S)^[(nthReturn C k ω).untopA] ω) := by
  obtain ⟨m, hm⟩ := withTop_ne_top_iff_coe.mp hk
  have hu : (nthReturn C k ω).untopA = m := by rw [hm, Nat.cast_withTop]; rfl
  rw [hm] at hlt
  rw [hu]
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  rw [← Nat.cast_withTop, firstReturnTime_le_iff]
  by_cases hn : n ≤ m
  · constructor
    · rintro ⟨j, ⟨hj1, hjn⟩, hjB⟩
      have hle : firstReturnTime B ω ≤ (m : WithTop ℕ) :=
        firstReturnTime_le_iff.mpr ⟨j, ⟨hj1, hjn.trans hn⟩, hjB⟩
      exact absurd hle (not_le_of_gt hlt)
    · intro h
      have hge : ((m + 1 : ℕ) : WithTop ℕ) ≤
          (m : WithTop ℕ) + firstReturnTime B ((shift S)^[m] ω) := by
        calc ((m + 1 : ℕ) : WithTop ℕ) = (m : WithTop ℕ) + 1 := by norm_cast
          _ ≤ (m : WithTop ℕ) + firstReturnTime B ((shift S)^[m] ω) :=
            add_le_add le_rfl (one_le_firstReturnTime B _)
      have hmn : m + 1 ≤ n := by
        have h1 := hge.trans h
        rw [Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_le_coe] at h1
        exact h1
      omega
  · have hmn : m < n := Nat.lt_of_not_le hn
    cases hR : firstReturnTime B ((shift S)^[m] ω) with
    | top =>
      simp only [add_top, top_le_iff]
      refine iff_of_false ?_ WithTop.coe_ne_top
      rintro ⟨j, ⟨hj1, hjn⟩, hjB⟩
      rcases le_or_gt j m with hjm | hmj
      · have hle : firstReturnTime B ω ≤ (m : WithTop ℕ) :=
          firstReturnTime_le_iff.mpr ⟨j, ⟨hj1, hjm⟩, hjB⟩
        exact not_le_of_gt hlt hle
      · have hle : firstReturnTime B ((shift S)^[m] ω) ≤ ((j - m : ℕ) : WithTop ℕ) :=
          firstReturnTime_le_iff.mpr
            ⟨j - m, ⟨by omega, le_rfl⟩, by
              simpa [shift_iterate_apply, Nat.sub_add_cancel hmj.le]⟩
        rw [hR] at hle
        exact not_le_of_gt (WithTop.coe_lt_top (j - m)) hle
    | coe d =>
      rw [Nat.cast_withTop, Nat.cast_withTop, ← WithTop.coe_add, WithTop.coe_le_coe]
      constructor
      · rintro ⟨j, ⟨hj1, hjn⟩, hjB⟩
        have hmj : m < j := by
          by_contra hjm
          have hle : firstReturnTime B ω ≤ (m : WithTop ℕ) :=
            firstReturnTime_le_iff.mpr ⟨j, ⟨hj1, not_lt.mp hjm⟩, hjB⟩
          exact not_le_of_gt hlt hle
        have hle : firstReturnTime B ((shift S)^[m] ω) ≤ ((j - m : ℕ) : WithTop ℕ) :=
          firstReturnTime_le_iff.mpr
            ⟨j - m, ⟨by omega, le_rfl⟩, by
              simpa [shift_iterate_apply, Nat.sub_add_cancel hmj.le]⟩
        rw [hR, Nat.cast_withTop, WithTop.coe_le_coe] at hle
        omega
      · intro hmd
        have hd_mem : ((shift S)^[m] ω) (firstReturnTime B ((shift S)^[m] ω)).untopA ∈ B :=
          hittingAfter_mem_set_of_ne_top
            (by rw [← firstReturnTime_def, hR]; exact WithTop.coe_ne_top)
        have hd1 : 1 ≤ d := by
          have h1 := one_le_firstReturnTime B ((shift S)^[m] ω)
          rw [hR, ← Nat.cast_one, Nat.cast_withTop, WithTop.coe_le_coe] at h1
          exact h1
        have hu' : (firstReturnTime B ((shift S)^[m] ω)).untopA = d := by rw [hR]; rfl
        rw [hu', shift_iterate_apply, add_comm d m] at hd_mem
        exact ⟨m + d, ⟨by omega, hmd⟩, hd_mem⟩

end SumAndStoppingDefs

section StoppingMeasurable

variable {S : Type*} [MeasurableSpace S]

/-- `nthReturn C k` is a stopping time of the coordinate filtration `Filtration.piLE` for every
`k : ℕ` whenever `C` is measurable. -/
theorem isStoppingTime_nthReturn {C : Set S} (hC : MeasurableSet C) :
    ∀ k : ℕ, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (nthReturn C k)
  | 0 => fun n ↦ by
    change MeasurableSet[Filtration.piLE n] {ω : ℕ → S | nthReturn C 0 ω ≤ WithTop.some n}
    have heq : {ω : ℕ → S | nthReturn C 0 ω ≤ WithTop.some n} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, nthReturn_zero]
      exact bot_le
    rw [heq]
    exact MeasurableSet.univ
  | k + 1 => fun n ↦ by
    change MeasurableSet[Filtration.piLE n]
      {ω : ℕ → S | nthReturn C (k + 1) ω ≤ WithTop.some n}
    have ih := isStoppingTime_nthReturn hC k
    have heq : {ω : ℕ → S | nthReturn C (k + 1) ω ≤ WithTop.some n} =
        ⋃ m ∈ Finset.range n,
          ({ω : ℕ → S | nthReturn C k ω = WithTop.some m} ∩
            ⋃ j ∈ Finset.Icc (m + 1) n, (fun ω : ℕ → S ↦ ω j) ⁻¹' C) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        Finset.mem_Icc, Set.mem_preimage]
      constructor
      · intro hle
        rw [nthReturn_succ] at hle
        cases hk : nthReturn C k ω using WithTop.recTopCoe with
        | top =>
          rw [hk, WithTop.recTopCoe_top] at hle
          exact False.elim (not_le_of_gt (WithTop.coe_lt_top n) hle)
        | coe m =>
          rw [hk, WithTop.recTopCoe_coe] at hle
          have h1 : (1 : WithTop ℕ) ≤ firstReturnTime C ((shift S)^[m] ω) :=
            one_le_firstReturnTime C _
          have hm_lt : m < n := by
            have hm1 : ((m + 1 : ℕ) : WithTop ℕ) ≤ WithTop.some n := by
              calc ((m + 1 : ℕ) : WithTop ℕ) = (m : WithTop ℕ) + 1 := by norm_cast
                _ ≤ (m : WithTop ℕ) + firstReturnTime C ((shift S)^[m] ω) :=
                  add_le_add le_rfl h1
                _ ≤ WithTop.some n := hle
            rw [Nat.cast_withTop, WithTop.coe_le_coe] at hm1
            omega
          have hret_le : firstReturnTime C ((shift S)^[m] ω) ≤ ((n - m : ℕ) : WithTop ℕ) := by
            cases hr : firstReturnTime C ((shift S)^[m] ω) with
            | top =>
              rw [hr, add_top] at hle
              exact False.elim (not_le_of_gt (WithTop.coe_lt_top n) hle)
            | coe d =>
              rw [hr, Nat.cast_withTop, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
              rw [Nat.cast_withTop, WithTop.coe_le_coe]
              omega
          obtain ⟨d, ⟨hd1, hdn⟩, hdC⟩ := firstReturnTime_le_iff.mp hret_le
          rw [shift_iterate_apply, add_comm d m] at hdC
          exact ⟨m, hm_lt, rfl, m + d, ⟨by omega, by omega⟩, hdC⟩
      · rintro ⟨m, hm, hkm, j, ⟨hj1, hjn⟩, hjC⟩
        have hret_le : firstReturnTime C ((shift S)^[m] ω) ≤ ((n - m : ℕ) : WithTop ℕ) :=
          firstReturnTime_le_iff.mpr
            ⟨j - m, ⟨by omega, by omega⟩, by
              simpa [shift_iterate_apply, Nat.sub_add_cancel (by omega : m ≤ j)]⟩
        rw [nthReturn_succ, hkm, WithTop.recTopCoe_coe]
        calc (m : WithTop ℕ) + firstReturnTime C ((shift S)^[m] ω)
            ≤ (m : WithTop ℕ) + ((n - m : ℕ) : WithTop ℕ) := add_le_add le_rfl hret_le
          _ = WithTop.some n := by
              rw [Nat.cast_withTop, Nat.cast_withTop, ← WithTop.coe_add,
                Nat.add_sub_cancel' hm.le]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ MeasurableSet.inter ?_ ?_
    · have hmn : m ≤ n := (Finset.mem_range.mp hm).le
      exact Filtration.mono _ hmn _ (ih.measurableSet_eq_of_countable m)
    · refine Finset.measurableSet_biUnion _ fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      exact Filtration.mono _ hjn _ (Filtration.adapted_piLE j hC)

/-- Measurability of `ω ↦ weightedSumUpTo V r (t ω) ω` for measurable `V` and `t`. -/
theorem measurable_weightedSumUpTo {V : S → ℝ} (hVm : Measurable V) (r : ℝ)
    {t : (ℕ → S) → WithTop ℕ} (ht : Measurable t) :
    Measurable (fun ω ↦ weightedSumUpTo V r (t ω) ω) := by
  simp only [weightedSumUpTo_def]
  refine Measurable.tsum fun k ↦ ?_
  have hmk : MeasurableSet {ω : ℕ → S | (k : WithTop ℕ) < t ω} :=
    measurableSet_Ioi.preimage ht
  exact Measurable.ite hmk
    (ENNReal.measurable_ofReal.comp ((hVm.comp (measurable_pi_apply k)).mul measurable_const))
    measurable_const

/-- Measurability of `realWeightedReturnSum V B r` when `V` and `B` are measurable. -/
theorem measurable_realWeightedReturnSum {V : S → ℝ} (hVm : Measurable V)
    {B : Set S} (hB : MeasurableSet B) (r : ℝ) :
    Measurable (realWeightedReturnSum V B r) := by
  have hm_untop : Measurable fun ω : ℕ → S ↦ (firstReturnTime B ω).untopD 0 :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ t.untopD 0)).comp
      (measurable_firstReturnTime hB)
  have heq : realWeightedReturnSum V B r = fun ω ↦
      ∑' k : ℕ, if k < (firstReturnTime B ω).untopD 0 then V (ω k) * r ^ k else 0 := by
    funext ω
    rw [realWeightedReturnSum_def, tsum_eq_sum (s := Finset.range ((firstReturnTime B ω).untopD 0))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.mem_range.mp hk]
    · intro k hk
      simp [Finset.mem_range.not.mp hk]
  rw [heq]
  refine measurable_of_tendsto_metrizable (f := fun N ω ↦
      ∑ k ∈ Finset.range N, if k < (firstReturnTime B ω).untopD 0 then V (ω k) * r ^ k else 0)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ ?_) ?_
  · have hset : MeasurableSet {ω : ℕ → S | k < (firstReturnTime B ω).untopD 0} :=
      measurableSet_Ioi.preimage hm_untop
    exact Measurable.ite hset ((hVm.comp (measurable_pi_apply k)).mul measurable_const)
      measurable_const
  · refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    have hfin : Summable fun k : ℕ ↦
        if k < (firstReturnTime B ω).untopD 0 then V (ω k) * r ^ k else 0 :=
      summable_of_ne_finset_zero (s := Finset.range ((firstReturnTime B ω).untopD 0)) fun k hk ↦
        by simp [Finset.mem_range.not.mp hk]
    exact hfin.hasSum.tendsto_sum_nat

private lemma setLIntegral_eval_succ_markovChainLaw (κ : Kernel S S) [IsMarkovKernel κ]
    (x : S) (k : ℕ) {A : Set (ℕ → S)} (hA_pi : MeasurableSet[Filtration.piLE k] A)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (ω (k + 1)) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ ω in A, (∫⁻ y, f y ∂κ (ω k)) ∂markovChainLaw (Measure.dirac x) κ := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hAm : MeasurableSet A := Filtration.le _ k _ hA_pi
  rw [Filtration.piLE_eq_comap_prefix] at hA_pi
  obtain ⟨B, hB, hB_eq⟩ := hA_pi
  let pref : (ℕ → S) → (Fin (k + 1) → S) × S :=
    fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))
  have hpref_m : Measurable pref :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (k + 1))
  have hpre_m : Measurable fun ω : ℕ → S ↦ (fun i : Fin (k + 1) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hG : Measurable fun q : (Fin (k + 1) → S) × S ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 * f q.2 :=
    Measurable.mul ((measurable_const.indicator hB).comp measurable_fst) (hf.comp measurable_snd)
  have hind_eq (ω : ℕ → S) :
      A.indicator (fun ω ↦ f (ω (k + 1))) ω =
        (fun q : (Fin (k + 1) → S) × S ↦
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 * f q.2) (pref ω) := by
    have hmem : ω ∈ A ↔ (fun i : Fin (k + 1) ↦ ω i.1) ∈ B := by rw [← hB_eq]; rfl
    by_cases h1 : ω ∈ A
    · simp [pref, h1, hmem.mp h1]
    · simp [pref, h1, mt hmem.mpr h1]
  rw [← lintegral_indicator hAm]
  simp_rw [hind_eq]
  rw [← MeasureTheory.lintegral_map hG hpref_m, markovChainLaw_map_prefix_succ_eq_compProd,
    Measure.lintegral_compProd hG]
  have hK_m : Measurable fun s : S ↦ ∫⁻ y, f y ∂κ s := Measurable.lintegral_kernel hf
  have hH : Measurable fun w : Fin (k + 1) → S ↦
      B.indicator (fun v ↦ ∫⁻ y, f y ∂κ (v (Fin.last k))) w :=
    (hK_m.comp (measurable_pi_apply (Fin.last k))).indicator hB
  have hrhs_eq : ∫⁻ ω, A.indicator (fun ω ↦ ∫⁻ y, f y ∂κ (ω k)) ω ∂P =
      ∫⁻ w, B.indicator (fun v ↦ ∫⁻ y, f y ∂κ (v (Fin.last k))) w
        ∂(P.map fun ω (i : Fin (k + 1)) ↦ ω i.1) := by
    rw [MeasureTheory.lintegral_map hH hpre_m]
    refine lintegral_congr fun ω ↦ ?_
    have hmem : ω ∈ A ↔ (fun i : Fin (k + 1) ↦ ω i.1) ∈ B := by rw [← hB_eq]; rfl
    by_cases h1 : ω ∈ A
    · simp [h1, hmem.mp h1]
    · simp [h1, mt hmem.mpr h1]
  rw [← lintegral_indicator hAm, hrhs_eq]
  refine lintegral_congr fun w ↦ ?_
  simp only [Kernel.comap_apply]
  by_cases hw : w ∈ B <;> simp [hw]

end StoppingMeasurable

/-! ### 2. Theorem A.1 (`CReturnTimes`: Meyn–Tweedie Theorem 15.2.5) -/

section TheoremA1

variable {S : Type*} [MeasurableSpace S]

/-- Extended-real version of Theorem A.1 (`CReturnTimes`): under `IsFosterDrift κ V lam b C`,
for any `r > 1` with `lam * r < 1`, the `r`-weighted trajectory sum up to `firstReturnTime C`
has expectation at most `((1 + r * b) / (1 - lam * r)) * V x`. -/
theorem lintegral_weightedReturnSum_le_of_fosterDrift (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {r : ℝ} (hr1 : 1 < r) (hrlam : lam * r < 1) (x : S) :
    ∫⁻ ω, weightedSumUpTo V r (firstReturnTime C ω) ω
        ∂markovChainLaw (Measure.dirac x) κ ≤
      ENNReal.ofReal ((1 + r * b) / (1 - lam * r) * V x) := by
  classical
  set P := markovChainLaw (Measure.dirac x) κ
  have hC := hdr.measurableSet
  have hVm := hdr.measurable
  have hr0 : 0 ≤ r := zero_le_one.trans hr1.le
  have hVnn : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hdr.one_le y)
  have hm_term (k : ℕ) : Measurable fun ω : ℕ → S ↦
      {w : ℕ → S | WithTop.some k < firstReturnTime C w}.indicator
        (fun w ↦ ENNReal.ofReal (V (w k) * r ^ k)) ω :=
    (ENNReal.measurable_ofReal.comp
      ((hVm.comp (measurable_pi_apply k)).mul measurable_const)).indicator
      (Filtration.le _ k _ ((isStoppingTime_firstReturnTime hC).measurableSet_gt k))
  have hsum_eq : (fun ω ↦ weightedSumUpTo V r (firstReturnTime C ω) ω) = fun ω ↦
      ∑' k : ℕ, {w : ℕ → S | WithTop.some k < firstReturnTime C w}.indicator
        (fun w ↦ ENNReal.ofReal (V (w k) * r ^ k)) ω := by
    funext ω
    rw [weightedSumUpTo_def]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : WithTop.some k < firstReturnTime C ω
    · have hk' : (k : WithTop ℕ) < firstReturnTime C ω := by rwa [Nat.cast_withTop]
      simp [hk']
    · have hk' : ¬ (k : WithTop ℕ) < firstReturnTime C ω := by rwa [Nat.cast_withTop]
      simp [hk']
  rw [hsum_eq, lintegral_tsum fun k ↦ (hm_term k).aemeasurable]
  let a : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ ω in {w : ℕ → S | WithTop.some k < firstReturnTime C w},
      ENNReal.ofReal (V (ω k)) ∂P
  have ha0 : a 0 = ENNReal.ofReal (V x) := by
    have huniv : {w : ℕ → S | WithTop.some 0 < firstReturnTime C w} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) (one_le_firstReturnTime C ω)
    dsimp only [a]
    rw [huniv, setLIntegral_univ, ← MeasureTheory.lintegral_map hVm.ennreal_ofReal
        (measurable_pi_apply 0), markovChainLaw_map_eval_zero, lintegral_dirac' _
        hVm.ennreal_ofReal]
  have ha1 : a 1 ≤ ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x := by
    calc a 1 ≤ ∫⁻ ω, ENNReal.ofReal (V (ω 1)) ∂P := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y, ENNReal.ofReal (V y) ∂(κ x) := by
        rw [← MeasureTheory.lintegral_map hVm.ennreal_ofReal (measurable_pi_apply 1),
          Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
      _ ≤ ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x :=
        hdr.lintegral_drift_le x
  have ha_step (k : ℕ) (hk : 1 ≤ k) : a (k + 1) ≤ ENNReal.ofReal lam * a k := by
    set Ak := {w : ℕ → S | WithTop.some k < firstReturnTime C w}
    set Ak1 := {w : ℕ → S | WithTop.some (k + 1) < firstReturnTime C w}
    have hsub : Ak1 ⊆ Ak := fun ω hω ↦
      lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) hω
    have hAk_pi : MeasurableSet[Filtration.piLE k] Ak :=
      (isStoppingTime_firstReturnTime hC).measurableSet_gt k
    have hnotC : ∀ ω ∈ Ak, ω k ∉ C := by
      intro ω hω hkC
      have hle : firstReturnTime C ω ≤ (k : WithTop ℕ) :=
        firstReturnTime_le_iff.mpr ⟨k, ⟨hk, le_rfl⟩, hkC⟩
      rw [Nat.cast_withTop] at hle
      exact not_lt_of_ge hle hω
    calc a (k + 1)
        = ∫⁻ ω in Ak1, ENNReal.ofReal (V (ω (k + 1))) ∂P := rfl
      _ ≤ ∫⁻ ω in Ak, ENNReal.ofReal (V (ω (k + 1))) ∂P := lintegral_mono_set hsub
      _ = ∫⁻ ω in Ak, (∫⁻ y, ENNReal.ofReal (V y) ∂κ (ω k)) ∂P :=
        setLIntegral_eval_succ_markovChainLaw κ x k hAk_pi hVm.ennreal_ofReal
      _ ≤ ∫⁻ ω in Ak, ENNReal.ofReal lam * ENNReal.ofReal (V (ω k)) ∂P := by
        refine setLIntegral_mono' (Filtration.le _ k _ hAk_pi) fun ω hω ↦ ?_
        have hdr_ω := hdr.lintegral_drift_le (ω k)
        rw [Set.indicator_of_notMem (hnotC ω hω), add_zero,
          ENNReal.ofReal_mul hdr.lam_pos.le] at hdr_ω
        exact hdr_ω
      _ = ENNReal.ofReal lam * a k :=
        lintegral_const_mul _ (hVm.ennreal_ofReal.comp (measurable_pi_apply k))
  have ha_ind (k : ℕ) : a (k + 1) ≤
      ENNReal.ofReal lam ^ k *
        (ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x) := by
    induction k with
    | zero => simpa only [pow_zero, one_mul] using ha1
    | succ k ih =>
      calc a (k + 2) ≤ ENNReal.ofReal lam * a (k + 1) := ha_step (k + 1) (by omega)
        _ ≤ ENNReal.ofReal lam * (ENNReal.ofReal lam ^ k *
              (ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x)) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal lam ^ (k + 1) *
              (ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x) := by
            rw [pow_succ', mul_assoc]
  have ha_real (k : ℕ) : a (k + 1) ≤
      ENNReal.ofReal (lam ^ (k + 1) * V x + lam ^ k * b * V x) := by
    have hC_le : C.indicator (fun _ ↦ ENNReal.ofReal b) x ≤ ENNReal.ofReal (b * V x) := by
      have h1 : C.indicator (fun _ ↦ ENNReal.ofReal b) x ≤ ENNReal.ofReal b := by
        by_cases hx : x ∈ C <;> simp [hx]
      refine h1.trans ?_
      rw [← mul_one (ENNReal.ofReal b), ENNReal.ofReal_mul hdr.b_nonneg]
      exact mul_le_mul_right (ENNReal.one_le_ofReal.mpr (hdr.one_le x)) _
    have hsum_le :
        ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x ≤
          ENNReal.ofReal (lam * V x + b * V x) := by
      rw [ENNReal.ofReal_add (mul_nonneg hdr.lam_pos.le (hVnn x))
        (mul_nonneg hdr.b_nonneg (hVnn x))]
      exact add_le_add_right hC_le _
    calc a (k + 1)
        ≤ ENNReal.ofReal lam ^ k *
            (ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x) := ha_ind k
      _ ≤ ENNReal.ofReal lam ^ k * ENNReal.ofReal (lam * V x + b * V x) :=
          mul_le_mul_right hsum_le _
      _ = ENNReal.ofReal (lam ^ (k + 1) * V x + lam ^ k * b * V x) := by
          rw [← ENNReal.ofReal_pow hdr.lam_pos.le,
            ← ENNReal.ofReal_mul (pow_nonneg hdr.lam_pos.le k)]
          congr 1
          rw [pow_succ']
          ring
  have hterm (k : ℕ) :
      ∫⁻ ω, {w : ℕ → S | WithTop.some k < firstReturnTime C w}.indicator
          (fun w ↦ ENNReal.ofReal (V (w k) * r ^ k)) ω ∂P =
        ENNReal.ofReal r ^ k * a k := by
    rw [lintegral_indicator
      (Filtration.le _ k _ ((isStoppingTime_firstReturnTime hC).measurableSet_gt k))]
    have hrew : (fun ω : ℕ → S ↦ ENNReal.ofReal (V (ω k) * r ^ k)) =
        fun ω : ℕ → S ↦ ENNReal.ofReal r ^ k * ENNReal.ofReal (V (ω k)) := funext fun ω ↦ by
      rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg hr0 k), ENNReal.ofReal_pow hr0 k]
    simp_rw [hrew]
    exact lintegral_const_mul _ (hVm.ennreal_ofReal.comp (measurable_pi_apply k))
  simp_rw [hterm]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have htail :
      (∑' k : ℕ, ENNReal.ofReal r ^ (k + 1) * a (k + 1)) ≤
        ∑' k : ℕ, ENNReal.ofReal ((lam * r) ^ (k + 1) * V x +
          r * b * (lam * r) ^ k * V x) := by
    refine tsum_le_tsum fun k ↦ ?_
    calc ENNReal.ofReal r ^ (k + 1) * a (k + 1)
        ≤ ENNReal.ofReal r ^ (k + 1) *
            ENNReal.ofReal (lam ^ (k + 1) * V x + lam ^ k * b * V x) :=
          mul_le_mul_right (ha_real k) _
      _ = ENNReal.ofReal ((lam * r) ^ (k + 1) * V x + r * b * (lam * r) ^ k * V x) := by
          rw [← ENNReal.ofReal_pow hr0 (k + 1),
            ← ENNReal.ofReal_mul (pow_nonneg hr0 (k + 1))]
          congr 1
          rw [pow_succ' r k, mul_pow, mul_pow]
          ring
  have hlr0 : 0 ≤ lam * r := mul_nonneg hdr.lam_pos.le hr0
  have h1 : Summable fun k : ℕ ↦ (lam * r) ^ (k + 1) * V x :=
    (((summable_geometric_of_lt_one hlr0 hrlam).mul_left (lam * r)).mul_right (V x)).congr
      fun k ↦ by rw [pow_succ']
  have h2 : Summable fun k : ℕ ↦ r * b * (lam * r) ^ k * V x :=
    ((summable_geometric_of_lt_one hlr0 hrlam).mul_left (r * b)).mul_right (V x)
  have hsumm : Summable fun k : ℕ ↦ (lam * r) ^ (k + 1) * V x + r * b * (lam * r) ^ k * V x :=
    h1.add h2
  have hnn : ∀ k : ℕ, 0 ≤ (lam * r) ^ (k + 1) * V x + r * b * (lam * r) ^ k * V x := fun k ↦
    add_nonneg (mul_nonneg (pow_nonneg hlr0 _) (hVnn x))
      (mul_nonneg (mul_nonneg (mul_nonneg hr0 hdr.b_nonneg) (pow_nonneg hlr0 _)) (hVnn x))
  have htsum_eq :
      (∑' k : ℕ, ((lam * r) ^ (k + 1) * V x + r * b * (lam * r) ^ k * V x)) =
        ((lam * r) / (1 - lam * r) + (r * b) / (1 - lam * r)) * V x := by
    rw [h1.tsum_add h2, tsum_mul_right, tsum_mul_right]
    simp_rw [pow_succ', mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one hlr0 hrlam]
    ring
  calc ENNReal.ofReal r ^ 0 * a 0 + ∑' k : ℕ, ENNReal.ofReal r ^ (k + 1) * a (k + 1)
      ≤ ENNReal.ofReal (V x) + ∑' k : ℕ,
          ENNReal.ofReal ((lam * r) ^ (k + 1) * V x + r * b * (lam * r) ^ k * V x) := by
        rw [pow_zero, one_mul, ha0]
        exact add_le_add_right htail _
    _ = ENNReal.ofReal (V x) + ENNReal.ofReal (((lam * r) / (1 - lam * r) +
          (r * b) / (1 - lam * r)) * V x) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, htsum_eq]
    _ = ENNReal.ofReal ((1 + r * b) / (1 - lam * r) * V x) := by
        have hpos : 0 < 1 - lam * r := sub_pos.mpr hrlam
        rw [← ENNReal.ofReal_add (hVnn x) (mul_nonneg (add_nonneg (div_nonneg hlr0 hpos.le)
          (div_nonneg (mul_nonneg hr0 hdr.b_nonneg) hpos.le)) (hVnn x))]
        congr 1
        field_simp [hpos.ne']
        ring

/-- **Theorem A.1 (`CReturnTimes`, Meyn–Tweedie Theorem 15.2.5)**: under
`IsFosterDrift κ V lam b C`, for every `r ∈ (1, lam⁻¹)` and every initial state `x : S`,
`firstReturnTime C` is a.s. finite, both `r^{τ_C}` and `∑_{k=0}^{τ_C - 1} V(Φ^k) r^k` are
integrable under `ℙ_x`, and
`(𝔼_x[r^{τ_C}] - 1) / (r - 1) ≤ 𝔼_x[∑_{k=0}^{τ_C - 1} V(Φ^k) r^k] ≤ ((1+r*b)/(1-lam*r)) V(x)`.
-/
theorem cReturnTimes (κ : Kernel S S) [IsMarkovKernel κ] {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (hdr : IsFosterDrift κ V lam b C) {r : ℝ} (hr : r ∈ Set.Ioo 1 lam⁻¹) (x : S) :
    let P := markovChainLaw (Measure.dirac x) κ
    (∀ᵐ ω ∂P, firstReturnTime C ω ≠ ⊤) ∧
      Integrable (fun ω ↦ r ^ (firstReturnTime C ω).untopD 0) P ∧
      Integrable (realWeightedReturnSum V C r) P ∧
      ((∫ ω, r ^ (firstReturnTime C ω).untopD 0 ∂P) - 1) / (r - 1) ≤
        ∫ ω, realWeightedReturnSum V C r ω ∂P ∧
      ∫ ω, realWeightedReturnSum V C r ω ∂P ≤ (1 + r * b) / (1 - lam * r) * V x := by
  intro P
  have hr1 : 1 < r := hr.1
  have hr_lt : r < lam⁻¹ := hr.2
  have hrlam : lam * r < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hdr.lam_pos).mp (by simpa [one_div] using hr_lt)
  have hlt := lintegral_weightedReturnSum_le_of_fosterDrift κ hdr hr1 hrlam x
  have hlt_top : ∫⁻ ω, weightedSumUpTo V r (firstReturnTime C ω) ω ∂P < ⊤ :=
    lt_of_le_of_lt hlt ENNReal.ofReal_lt_top
  have hm_sum : Measurable fun ω : ℕ → S ↦ weightedSumUpTo V r (firstReturnTime C ω) ω :=
    measurable_weightedSumUpTo hdr.measurable r (measurable_firstReturnTime hdr.measurableSet)
  have hae_fin : ∀ᵐ ω ∂P, firstReturnTime C ω ≠ ⊤ := by
    filter_upwards [ae_lt_top hm_sum hlt_top.ne] with ω hω htop
    have hinf := weightedSumUpTo_eq_top_of_ge hdr.one_le hr1.le ω
    rw [htop, hinf] at hω
    exact lt_irrefl ⊤ hω
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hdr.one_le y)
  have hr0 : 0 ≤ r := zero_le_one.trans hr1.le
  have hae_eq : ∀ᵐ ω ∂P,
      ENNReal.ofReal (realWeightedReturnSum V C r ω) =
        weightedSumUpTo V r (firstReturnTime C ω) ω := by
    filter_upwards [hae_fin] with ω hfin
    exact (weightedSumUpTo_eq_ofReal_realWeightedReturnSum hV0 hr0 hfin).symm
  have hm_real := measurable_realWeightedReturnSum hdr.measurable hdr.measurableSet r
  have hint_sum : Integrable (realWeightedReturnSum V C r) P := by
    refine ⟨hm_real.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : (fun ω ↦ ‖realWeightedReturnSum V C r ω‖ₑ) =ᵐ[P]
        fun ω ↦ weightedSumUpTo V r (firstReturnTime C ω) ω := by
      filter_upwards [hae_eq] with ω hω
      rw [Real.eNorm_eq_ofReal (realWeightedReturnSum_nonneg hV0 C hr0 ω), hω]
    rwa [lintegral_congr_ae henorm]
  have hm_pow : Measurable fun ω : ℕ → S ↦ r ^ (firstReturnTime C ω).untopD 0 :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ r ^ t.untopD 0)).comp
      (measurable_firstReturnTime hdr.measurableSet)
  have hpow_le : ∀ᵐ ω ∂P,
      ‖r ^ (firstReturnTime C ω).untopD 0‖ ≤ 1 + (r - 1) * realWeightedReturnSum V C r ω := by
    filter_upwards [hae_fin] with ω hfin
    rw [Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact real_pow_le_one_add_mul_realWeightedReturnSum hdr.one_le hr1 hfin
  have hint_pow : Integrable (fun ω ↦ r ^ (firstReturnTime C ω).untopD 0) P :=
    ((integrable_const 1).add (hint_sum.const_mul (r - 1))).mono' hm_pow.aestronglyMeasurable
      hpow_le
  have hbound_real : ∫ ω, realWeightedReturnSum V C r ω ∂P ≤ (1 + r * b) / (1 - lam * r) * V x := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((lintegral_congr_ae hae_eq).trans_le hlt)
    rw [← integral_toReal (hm_real.ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at htr
    have hid : (fun ω ↦ (ENNReal.ofReal (realWeightedReturnSum V C r ω)).toReal) =
        realWeightedReturnSum V C r := funext fun ω ↦
      ENNReal.toReal_ofReal (realWeightedReturnSum_nonneg hV0 C hr0 ω)
    have hpos : 0 ≤ (1 + r * b) / (1 - lam * r) * V x :=
      mul_nonneg (div_nonneg (by nlinarith [hdr.b_nonneg]) (sub_pos.mpr hrlam).le) (hV0 x)
    rwa [hid, ENNReal.toReal_ofReal hpos] at htr
  have hlow_real : ((∫ ω, r ^ (firstReturnTime C ω).untopD 0 ∂P) - 1) / (r - 1) ≤
      ∫ ω, realWeightedReturnSum V C r ω ∂P := by
    have hpt : (fun ω ↦ (r ^ (firstReturnTime C ω).untopD 0 - 1) / (r - 1)) ≤ᵐ[P]
        realWeightedReturnSum V C r := by
      filter_upwards [hae_fin] with ω hfin
      exact real_pow_sub_one_div_le_realWeightedReturnSum hdr.one_le hr1 hfin
    have hint_sub : Integrable (fun ω ↦ (r ^ (firstReturnTime C ω).untopD 0 - 1) / (r - 1)) P :=
      (hint_pow.sub (integrable_const 1)).div_const (r - 1)
    have hmono := integral_mono_ae hint_sub hint_sum hpt
    rwa [integral_div, integral_sub hint_pow (integrable_const 1), integral_const,
      smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hmono
  exact ⟨hae_fin, hint_pow, hint_sum, hlow_real, hbound_real⟩

end TheoremA1

end

end Papers.arxiv_2303_04239

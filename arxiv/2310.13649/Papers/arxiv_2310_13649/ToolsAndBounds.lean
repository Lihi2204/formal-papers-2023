module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Long increasing subsequences
   and non-algebraicity", arXiv:2310.13649v6, https://arxiv.org/abs/2310.13649v6, DOI:
   https://doi.org/10.46298/dmtcs.12539. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.JungenBostan
public import PaperLib.Combinatorics.Permutation.RegevAsymptotics
public import Papers.arxiv_2310_13649.FrontTail

import Mathlib.Data.Nat.Choose.Sum

/-!
# Analytic Non-Algebraicity Tools and Binomial-Sum Bounds

Formalization of Section 2 and the analytic asymptotic bounds of Section 3 of Miklos Bona's paper
*Long increasing subsequences and non-algebraicity* (`arXiv:2310.13649`, `DMTCS` vol. 26:1,
doi `10.46298/dmtcs.12539`):

1. **Section 2 (Analytic Tools)**: Jungen's theorem (`jungen_theorem`), Regev's asymptotic formula
   (`regev_theorem`), non-algebraicity for even monotone patterns (`evenMonotone_not_isAlgebraic`),
   and Bostan's two-sided coefficient-bound criterion (`bostan_lemma`, `bostan_lemma_real`), all
   proved unconditionally under standard Lean axioms.
2. **Section 3.1 (`Conjecture \ref{asym}` → `Conjecture \ref{nonalg}`)**: direct implication
   `conjectureAsym_implies_conjectureNonAlg`.
3. **Two-sided Regev and binomial-sum bounds (`regev_two_sided_bounds`, `defalpha`,
   `first_general`, `first`, `second_general`, `second`)**: upper and lower bounds on
   `∑_{i=k-2}^n |Av_i(12...(k-1))| * choose n (n - i)` for `k ≥ 4` and specialized to `k = 5`.

## Source correspondence

Compiled source: `finallongtail_qed_right_aligned.tex`:
- Section 2 (lines 111-141): `jungen_theorem`, `regev_theorem`, `evenMonotone_not_isAlgebraic`,
  `bostan_lemma`, `bostan_lemma_real`.
- Section 3.1 (lines 159-240): `conjectureAsym_implies_conjectureNonAlg`, `defalpha`, `first`,
  `second`.
- Section 3.2 (line 269): `regev_two_sided_bounds`, `first_general`, `second_general`.
-/

public section

open Filter Asymptotics
open scoped Polynomial PowerSeries BigOperators Topology

namespace Papers.arxiv_2310_13649

private theorem isEquivalent_ofReal {u v : ℕ → ℝ} (h : u ~[atTop] v) :
    (fun n : ℕ ↦ (u n : ℂ)) ~[atTop] (fun n : ℕ ↦ (v n : ℂ)) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  refine (h hc).mono fun n hn ↦ ?_
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hn

/-! ### Section 2: Tools to Prove Non-algebraicity -/

section Tools

/-- **Theorem (`\label{jungen}`)**: if `m ≥ 1`, `c > 0`, `γ > 0`, and `a_n ~ c * γ^n / n^m`,
then `∑ a_n z^n` is not algebraic over `ℂ[X]`. -/
theorem jungen_theorem {m : ℕ} (hm : 1 ≤ m) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (A : PowerSeries ℂ)
    (hA : (fun n : ℕ ↦ PowerSeries.coeff n A) ~[atTop]
      fun n ↦ (c : ℂ) * (γ : ℂ) ^ n / (n : ℂ) ^ m) :
    ¬ IsAlgebraic ℂ[X] A :=
  PowerSeries.not_isAlgebraic_of_isEquivalent_coeff_mul_pow_div hm
    (Complex.ofReal_ne_zero.mpr hc.ne') hγ hA

/-- **Theorem (`\label{regev}`)**: for all `k ≥ 2`, there exists `r > 0` such that
`|Av_n(12...k)| ~ r * (k - 1)^(2n) / n^((k^2 - 2k)/2)` as `n → ∞`. -/
theorem regev_theorem (k : ℕ) (hk : 2 ≤ k) :
    ∃ r : ℝ, 0 < r ∧
      (fun n : ℕ ↦ (avCount {PatternPerm.increasingPerm k (by omega)} n : ℝ)) ~[atTop]
        (fun n ↦ r * (k - 1 : ℝ) ^ (2 * n) /
          (n : ℝ) ^ ((((k : ℝ) ^ 2 - 2 * k) / 2 : ℝ))) := by
  simpa only [avCount_singleton] using Equiv.Perm.regev_increasingPerm_asymptotic k hk

/-- **Corollary (`\label{evenmonotone}`)**: for every even integer `k > 2`, the generating series
of `Av(12...k)` is not algebraic over `ℂ[X]`. -/
theorem evenMonotone_not_isAlgebraic {k : ℕ} (hk : 2 < k) (heven : Even k) :
    ¬ IsAlgebraic ℂ[X] (avSeries ℂ {PatternPerm.increasingPerm k (by omega)}) := by
  obtain ⟨r, hr_pos, hr_asymp⟩ := Equiv.Perm.regev_increasingPerm_asymptotic_even hk heven
  have hm : 1 ≤ (k ^ 2 - 2 * k) / 2 := by
    rcases heven with ⟨t, rfl⟩
    have ht : 2 ≤ t := by omega
    have h4 : 2 * 1 ≤ (t + t) ^ 2 - 2 * (t + t) := by
      have hsq : 4 + 4 * t ≤ (t + t) ^ 2 := by nlinarith
      omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  have hk1_pos : (0 : ℝ) < ((k : ℝ) - 1) ^ 2 := by
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    exact sq_pos_of_pos (sub_pos.mpr hk1)
  refine jungen_theorem hm hr_pos hk1_pos (avSeries ℂ {PatternPerm.increasingPerm k (by omega)}) ?_
  have hcomp := isEquivalent_ofReal hr_asymp
  refine (Asymptotics.IsEquivalent.congr_left hcomp
    (Eventually.of_forall fun n ↦ ?_)).congr_right (Eventually.of_forall fun n ↦ ?_)
  · simp [avCount_singleton]
  · push_cast
    rw [← pow_mul]

/-- **Lemma (`\label{bostan}`)** (complexified form): if `A : ℝ⟦X⟧`, `m > 1`, `c, C, K > 0`, and
`c * K^n / n^m ≤ a_n ≤ C * K^n / n^m` for all `n ≥ 1`, then `A` (embedded in `ℂ⟦X⟧`) is not
algebraic over `ℂ[X]`. -/
theorem bostan_lemma (A : PowerSeries ℝ) {m : ℕ} (hm : 1 < m) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ^ m ≤ PowerSeries.coeff n A ∧
        PowerSeries.coeff n A ≤ C * K ^ n / (n : ℝ) ^ m) :
    ¬ IsAlgebraic ℂ[X] (A.map (algebraMap ℝ ℂ)) :=
  PowerSeries.not_isAlgebraic_map_of_coeff_bounds_mul_pow_div (Nat.le_of_lt hm) hc hC hK hbounds

/-- **Lemma (`\label{bostan}`)** (real form): under the same hypotheses, `A : ℝ⟦X⟧` is not
algebraic over `ℝ[X]`. -/
theorem bostan_lemma_real (A : PowerSeries ℝ) {m : ℕ} (hm : 1 < m) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c * K ^ n / (n : ℝ) ^ m ≤ PowerSeries.coeff n A ∧
        PowerSeries.coeff n A ≤ C * K ^ n / (n : ℝ) ^ m) :
    ¬ IsAlgebraic ℝ[X] A :=
  PowerSeries.not_isAlgebraic_of_coeff_bounds_mul_pow_div (Nat.le_of_lt hm) hc hC hK hbounds

end Tools

/-! ### Section 3.1: `Conjecture \ref{asym}` Implication and Binomial-Sum Bounds -/

section Bounds

/-- Direct implication (Section 3.1): `Conjecture \ref{asym}` implies `Conjecture \ref{nonalg}`
via `Theorem \ref{jungen}`. -/
theorem conjectureAsym_implies_conjectureNonAlg : conjectureAsym → conjectureNonAlg := by
  rw [conjectureAsym_def]
  rintro ⟨R, hR⟩
  have hpos_ge : ∀ n : ℕ, (1 : ℝ) ≤ (avCount (patternA 5 (by decide)) n : ℝ) := fun n ↦ by
    exact_mod_cast one_le_avCount_patternA (k := 5) (by decide) n
  have hR_pos : 0 < R := by
    have hbd := Asymptotics.isLittleO_iff.mp hR (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbd
    let n := max N 1
    have hn_N : N ≤ n := le_max_left N 1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1 : 1 ≤ n)
    have h1 := hN n hn_N
    have h_abs : |((avCount (patternA 5 (by decide)) n : ℝ)) - R * (10 : ℝ) ^ n / (n : ℝ) ^ 4| ≤
        (1 / 2 : ℝ) * |R * (10 : ℝ) ^ n / (n : ℝ) ^ 4| := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using h1
    have h_av : (1 : ℝ) ≤ (avCount (patternA 5 (by decide)) n : ℝ) := hpos_ge n
    have h_denom : 0 < (10 : ℝ) ^ n / (n : ℝ) ^ 4 := by positivity
    by_contra hR_le
    push Not at hR_le
    rcases eq_or_lt_of_le hR_le with rfl | hR_lt
    · simp only [zero_mul, zero_div, abs_zero, mul_zero, sub_zero] at h_abs
      linarith [le_abs_self (avCount (patternA 5 (by decide)) n : ℝ)]
    · have hneg : R * (10 : ℝ) ^ n / (n : ℝ) ^ 4 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hR_lt (by positivity)) (by positivity)
      rw [abs_of_neg hneg] at h_abs
      have hge := (abs_le.mp h_abs).2
      linarith
  rw [conjectureNonAlg_def]
  refine jungen_theorem (m := 4) (by decide) hR_pos (γ := 10) (by norm_num)
    (avSeries ℂ (patternA 5 (by decide))) ?_
  have hcomp := isEquivalent_ofReal hR
  refine (Asymptotics.IsEquivalent.congr_left hcomp
    (Eventually.of_forall fun n ↦ ?_)).congr_right (Eventually.of_forall fun n ↦ ?_)
  · simp
  · push_cast; rfl

private theorem tendsto_pow_mul_const_nhds_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * q ^ n) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [zero_pow (by omega : n ≠ 0)]
  · let a : ℝ := -Real.log q
    have ha : 0 < a := neg_pos.mpr (Real.log_neg hq_pos hq1)
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ (a ^ m)⁻¹ * ((a * n) ^ m * Real.exp (-(a * n))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (a ^ m)⁻¹)).mul h1
    refine h2.congr' (Eventually.of_forall fun n ↦ ?_)
    have hq_exp : q ^ n = Real.exp (-(a * n)) := by
      rw [neg_mul, neg_neg, show Real.log q * n = (n : ℕ) * Real.log q by ring, Real.exp_nat_mul,
        Real.exp_log hq_pos]
    dsimp only
    rw [mul_pow, ← hq_exp]
    have ha_ne : a ^ m ≠ 0 := pow_ne_zero m ha.ne'
    field_simp [ha_ne]

private theorem exists_upper_const_of_tendsto_zero {f : ℕ → ℝ} (hf_pos : ∀ n, 1 ≤ n → 0 < f n)
    (hlim : Tendsto f atTop (𝓝 0)) : ∃ M : ℝ, 0 < M ∧ ∀ n, 1 ≤ n → f n ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  let s := Finset.Icc 1 (max N 1)
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩
  let M₀ := s.sup' hs f
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (hf_pos 1 le_rfl)
    (Finset.le_sup' f (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩))
  refine ⟨max M₀ 1, lt_max_of_lt_right one_pos, fun n hn ↦ ?_⟩
  by_cases hle : n ≤ max N 1
  · exact (Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hn, hle⟩)).trans (le_max_left M₀ 1)
  · have hlt : N ≤ n := by omega
    have hdist := hN n hlt
    rw [dist_zero_right, Real.norm_of_nonneg (hf_pos n hn).le] at hdist
    exact hdist.le.trans (le_max_right M₀ 1)

/-- Two-sided Regev bounds for `|Av_i(12...(k-1))|` for all `k ≥ 4` and all `i ≥ 1`. -/
theorem regev_two_sided_bounds {k : ℕ} (hk : 4 ≤ k) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ i : ℕ, 1 ≤ i →
        α * (((k : ℝ) - 2) ^ 2) ^ i / (i : ℝ) ^ (((k : ℝ) ^ 2 - 4 * k + 3) / 2) ≤
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) ∧
        ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) ≤
          β * (((k : ℝ) - 2) ^ 2) ^ i / (i : ℝ) ^ (((k : ℝ) ^ 2 - 4 * k + 3) / 2) := by
  let ℓ := k - 1
  let e : ℝ := ((k : ℝ) ^ 2 - 4 * k + 3) / 2
  let B : ℝ := ((k : ℝ) - 2) ^ 2
  have hℓ : 3 ≤ ℓ := by omega
  have hB_pos : 0 < B := by
    have hk2 : (2 : ℝ) < k := by exact_mod_cast (by omega : 2 < k)
    exact sq_pos_of_pos (sub_pos.mpr hk2)
  obtain ⟨r, hr_pos, hr_asymp⟩ := Equiv.Perm.regev_increasingPerm_asymptotic ℓ (by omega)
  let f : ℕ → ℝ := fun i ↦
    ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ)
  let g : ℕ → ℝ := fun i ↦ B ^ i / (i : ℝ) ^ e
  have he_eq : (((ℓ : ℝ) ^ 2 - 2 * ℓ) / 2 : ℝ) = e := by
    have hℓ_cast : (ℓ : ℝ) = (k : ℝ) - 1 := by
      dsimp [ℓ]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [e]; rw [hℓ_cast]; ring
  have hB_eq : ∀ i : ℕ, ((ℓ - 1 : ℝ) ^ (2 * i)) = B ^ i := fun i ↦ by
    have hℓ_cast : (ℓ - 1 : ℝ) = (k : ℝ) - 2 := by
      dsimp [ℓ]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hℓ_cast, pow_mul]
  have hf_asymp : f ~[atTop] fun i ↦ r * g i := by
    refine (Asymptotics.IsEquivalent.congr_left hr_asymp
      (Eventually.of_forall fun _ ↦ rfl)).congr_right (Eventually.of_forall fun i ↦ ?_)
    dsimp [g]; rw [hB_eq i, he_eq, mul_div_assoc]
  have hbd := Asymptotics.isLittleO_iff.mp hf_asymp (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbd
  have hf_pos : ∀ i : ℕ, 1 ≤ i → 0 < f i := fun i _ ↦ by
    dsimp [f]
    exact_mod_cast Finset.one_le_card.mpr
      ⟨Fin.revPerm, revPerm_mem_avoidsFinset_increasingPerm (k := k - 1) (by omega) i⟩
  have hg_pos : ∀ i : ℕ, 1 ≤ i → 0 < g i := fun i hi ↦ by
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
    exact div_pos (pow_pos hB_pos i) (Real.rpow_pos_of_pos hi_pos e)
  let s := Finset.Icc 1 (max N 1)
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩
  let α₀ := s.inf' hs fun i ↦ f i / g i
  let β₀ := s.sup' hs fun i ↦ f i / g i
  have hα₀_pos : 0 < α₀ := by
    rw [Finset.lt_inf'_iff]; intro i hi
    exact div_pos (hf_pos i (Finset.mem_Icc.mp hi).1) (hg_pos i (Finset.mem_Icc.mp hi).1)
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le
    (div_pos (hf_pos 1 le_rfl) (hg_pos 1 le_rfl))
    (Finset.le_sup' (fun i ↦ f i / g i) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩))
  let α := min (r / 2) α₀
  let β := max (3 * r / 2) β₀
  refine ⟨α, β, lt_min (half_pos hr_pos) hα₀_pos, lt_max_of_lt_right hβ₀_pos, fun i hi ↦ ?_⟩
  by_cases hle : i ≤ max N 1
  · have his : i ∈ s := Finset.mem_Icc.mpr ⟨hi, hle⟩
    have h1 : α ≤ f i / g i := (min_le_right _ _).trans (Finset.inf'_le _ his)
    have h2 : f i / g i ≤ β := (Finset.le_sup' (fun j ↦ f j / g j) his).trans (le_max_right _ _)
    have hgi := hg_pos i hi
    rw [le_div_iff₀ hgi] at h1
    rw [div_le_iff₀ hgi] at h2
    exact ⟨by simpa [g, mul_div_assoc] using h1, by simpa [g, mul_div_assoc] using h2⟩
  · have hiN : N ≤ i := by omega
    have hlt := hN i hiN
    dsimp only [Pi.sub_apply] at hlt
    have hgi := hg_pos i hi
    have hrgi : 0 < r * g i := mul_pos hr_pos hgi
    rw [Real.norm_of_nonneg hrgi.le, Real.norm_eq_abs, abs_le] at hlt
    have hlo : (r / 2) * g i ≤ f i := by linarith
    have hhi : f i ≤ (3 * r / 2) * g i := by linarith
    refine ⟨?_, ?_⟩
    · calc α * B ^ i / (i : ℝ) ^ e = α * g i := mul_div_assoc _ _ _
        _ ≤ (r / 2) * g i := mul_le_mul_of_nonneg_right (min_le_left _ _) hgi.le
        _ ≤ f i := hlo
    · calc f i ≤ (3 * r / 2) * g i := hhi
        _ ≤ β * g i := mul_le_mul_of_nonneg_right (le_max_left _ _) hgi.le
        _ = β * B ^ i / (i : ℝ) ^ e := (mul_div_assoc _ _ _).symm

/-- **Equation (`\ref{defalpha}`)** (`1 ≤ i`): two-sided Regev bounds for `f_i = |Av_i(1234)|`. -/
theorem defalpha :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ i : ℕ, 1 ≤ i →
        α * (9 : ℝ) ^ i / (i : ℝ) ^ 4 ≤
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm 4 (by decide))).card : ℝ) ∧
        ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm 4 (by decide))).card : ℝ) ≤
          β * (9 : ℝ) ^ i / (i : ℝ) ^ 4 := by
  obtain ⟨α, β, hα, hβ, h⟩ := regev_two_sided_bounds (k := 5) (by decide)
  refine ⟨α, β, hα, hβ, fun i hi ↦ ?_⟩
  have hi' := h i hi
  have hpow9 : ((((5 : ℕ) : ℝ) - 2) ^ 2) ^ i = (9 : ℝ) ^ i := by norm_num
  have hexp4 : (i : ℝ) ^ ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2) = (i : ℝ) ^ 4 := by
    rw [show ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  simpa only [hpow9, hexp4] using hi'

/-- Upper bound on the binomial sum for general `k ≥ 4` and all `n ≥ 1`. -/
theorem first_general {k : ℕ} (hk : 4 ≤ k) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc (k - 2) n,
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
            (n.choose (n - i) : ℝ) ≤
        C₁ * (((k : ℝ) - 2) ^ 2 + 1) ^ n / (n : ℝ) ^ (((k : ℝ) ^ 2 - 4 * k + 3) / 2) := by
  obtain ⟨_, β, _, hβ, hregev⟩ := regev_two_sided_bounds hk
  let b : ℝ := (k : ℝ) - 2
  let B : ℝ := b ^ 2
  let e : ℝ := ((k : ℝ) ^ 2 - 4 * k + 3) / 2
  have hb : 2 ≤ b := by
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hB1_pos : 0 < B + 1 := by positivity
  have he_nonneg : 0 ≤ e := by
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [e]; nlinarith
  have h2b_lt : 2 * b < B + 1 := by
    dsimp [B]
    have hsq : 0 < (b - 1) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  let q : ℝ := 2 * b / (B + 1)
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hB1_pos.le
  have hq_pos : 0 < q := div_pos (by positivity) hB1_pos
  have hq1 : q < 1 := (div_lt_one hB1_pos).mpr h2b_lt
  let M : ℕ := Nat.ceil (e + 1)
  have hM_ge : e + 1 ≤ (M : ℝ) := Nat.le_ceil (e + 1)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ M * q ^ n) atTop (𝓝 0) :=
    tendsto_pow_mul_const_nhds_zero hq0 hq1 M
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_upper_const_of_tendsto_zero
    (fun n hn ↦ mul_pos (pow_pos (by exact_mod_cast hn) M) (pow_pos hq_pos n)) hlim
  let C₂ : ℝ := 2 * β * K₀
  let C₃ : ℝ := β * (2 : ℝ) ^ e
  refine ⟨C₂ + C₃, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hne_pos : (0 : ℝ) < (n : ℝ) ^ e := Real.rpow_pos_of_pos hn_pos e
  let f : ℕ → ℝ := fun i ↦
    ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
      (n.choose (n - i) : ℝ)
  have hsplit : ∑ i ∈ Finset.Icc (k - 2) n, f i =
      ∑ i ∈ (Finset.Icc (k - 2) n).filter (fun i ↦ i ≤ n / 2), f i +
      ∑ i ∈ (Finset.Icc (k - 2) n).filter (fun i ↦ ¬ i ≤ n / 2), f i :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc (k - 2) n) (fun i ↦ i ≤ n / 2) f).symm
  have hpart1 : ∑ i ∈ (Finset.Icc (k - 2) n).filter (fun i ↦ i ≤ n / 2), f i ≤
      C₂ * (B + 1) ^ n / (n : ℝ) ^ e := by
    let S₁ := (Finset.Icc (k - 2) n).filter (fun i ↦ i ≤ n / 2)
    have hterm : ∀ i ∈ S₁, f i ≤ β * (2 * b) ^ n := by
      intro i hi
      have him := (Finset.mem_filter.mp hi).1
      have hil : i ≤ n / 2 := (Finset.mem_filter.mp hi).2
      have hi1 : 1 ≤ i := le_trans (by omega : 1 ≤ k - 2) (Finset.mem_Icc.mp him).1
      have hin : i ≤ n := (Finset.mem_Icc.mp him).2
      have hre := (hregev i hi1).2
      have hie_ge1 : (1 : ℝ) ≤ (i : ℝ) ^ e := Real.one_le_rpow (by exact_mod_cast hi1) he_nonneg
      have hBi : B ^ i ≤ b ^ n := by
        dsimp [B]
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by omega : 2 * i ≤ n)
      have hch : (n.choose (n - i) : ℝ) ≤ (2 : ℝ) ^ n := by
        rw [Nat.choose_symm hin]
        have hsum_ch : n.choose i ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        rw [Nat.sum_range_choose n] at hsum_ch
        exact_mod_cast hsum_ch
      have hfi_le : ((Equiv.Perm.avoidsFinset i
          (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) ≤ β * b ^ n := by
        calc _ ≤ β * B ^ i / (i : ℝ) ^ e := hre
          _ ≤ β * B ^ i := div_le_self (by positivity) hie_ge1
          _ ≤ β * b ^ n := mul_le_mul_of_nonneg_left hBi hβ.le
      calc f i ≤ (β * b ^ n) * (2 : ℝ) ^ n :=
            mul_le_mul hfi_le hch (Nat.cast_nonneg _) (by positivity)
        _ = β * (2 * b) ^ n := by rw [mul_pow]; ring
    have hcard : (S₁.card : ℝ) ≤ 2 * (n : ℝ) := by
      have hc : S₁.card ≤ n + 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans
          ((Finset.card_le_card (show Finset.Icc (k - 2) n ⊆ Finset.range (n + 1) from
            fun x hx ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega))).trans
            (by rw [Finset.card_range]))
      exact_mod_cast (hc.trans (by omega : n + 1 ≤ 2 * n))
    have hsum1 : ∑ i ∈ S₁, f i ≤ 2 * β * (n : ℝ) * (2 * b) ^ n := by
      calc ∑ i ∈ S₁, f i ≤ ∑ _i ∈ S₁, (β * (2 * b) ^ n) := Finset.sum_le_sum hterm
        _ = (S₁.card : ℝ) * (β * (2 * b) ^ n) := by simp
        _ ≤ (2 * (n : ℝ)) * (β * (2 * b) ^ n) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * β * (n : ℝ) * (2 * b) ^ n := by ring
    have hpow_M : (n : ℝ) ^ (e + 1) ≤ (n : ℝ) ^ M := by
      rw [← Real.rpow_natCast (n : ℝ) M]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hM_ge
    have hq_bound : (n : ℝ) * (2 * b) ^ n ≤ K₀ * (B + 1) ^ n / (n : ℝ) ^ e := by
      have h1 : (n : ℝ) ^ (e + 1) * q ^ n ≤ K₀ :=
        (mul_le_mul_of_nonneg_right hpow_M (pow_nonneg hq0 n)).trans (hK₀ n hn)
      have h2 : (n : ℝ) ^ (e + 1) = (n : ℝ) ^ e * (n : ℝ) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      have h3 : q ^ n = (2 * b) ^ n / (B + 1) ^ n := div_pow _ _ _
      rw [h2, h3] at h1
      have hB1_pow_pos : 0 < (B + 1) ^ n := pow_pos hB1_pos n
      rw [le_div_iff₀ hne_pos]
      have h1' : (n : ℝ) ^ e * ((n : ℝ) * (2 * b) ^ n) / (B + 1) ^ n ≤ K₀ := by
        simpa only [mul_div_assoc', mul_assoc] using h1
      rw [div_le_iff₀ hB1_pow_pos] at h1'
      linarith
    calc ∑ i ∈ S₁, f i ≤ 2 * β * ((n : ℝ) * (2 * b) ^ n) := by linarith
      _ ≤ 2 * β * (K₀ * (B + 1) ^ n / (n : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left hq_bound (by positivity)
      _ = C₂ * (B + 1) ^ n / (n : ℝ) ^ e := by dsimp [C₂]; ring
  have hpart2 : ∑ i ∈ (Finset.Icc (k - 2) n).filter (fun i ↦ ¬ i ≤ n / 2), f i ≤
      C₃ * (B + 1) ^ n / (n : ℝ) ^ e := by
    let S₂ := (Finset.Icc (k - 2) n).filter (fun i ↦ ¬ i ≤ n / 2)
    have hterm : ∀ i ∈ S₂, f i ≤ (C₃ / (n : ℝ) ^ e) * (B ^ i * (n.choose i : ℝ)) := by
      intro i hi
      have him := (Finset.mem_filter.mp hi).1
      have hnot : n / 2 < i := lt_of_not_ge (Finset.mem_filter.mp hi).2
      have hi1 : 1 ≤ i := le_trans (by omega : 1 ≤ k - 2) (Finset.mem_Icc.mp him).1
      have hin : i ≤ n := (Finset.mem_Icc.mp him).2
      have hre := (hregev i hi1).2
      have hn2_le : (n : ℝ) / 2 ≤ (i : ℝ) := by
        have h2i' : (n : ℝ) < 2 * (i : ℝ) := by exact_mod_cast (by omega : n < 2 * i)
        linarith
      have hpow_le : ((n : ℝ) / 2) ^ e ≤ (i : ℝ) ^ e :=
        Real.rpow_le_rpow (by positivity) hn2_le he_nonneg
      have hdiv_le : (i : ℝ) ^ (-e) ≤ ((n : ℝ) / 2) ^ (-e) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) e) hpow_le
      have hinv_eq : ((n : ℝ) / 2) ^ (-e) = (2 : ℝ) ^ e / (n : ℝ) ^ e := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hn_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          inv_div]
      calc f i = ((Equiv.Perm.avoidsFinset i
            (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) * (n.choose i : ℝ) := by
            simp only [f, Nat.choose_symm hin]
        _ ≤ (β * B ^ i / (i : ℝ) ^ e) * (n.choose i : ℝ) :=
            mul_le_mul_of_nonneg_right hre (Nat.cast_nonneg _)
        _ = β * (i : ℝ) ^ (-e) * (B ^ i * (n.choose i : ℝ)) := by
            rw [Real.rpow_neg (by positivity), div_eq_mul_inv]; ring
        _ ≤ β * ((n : ℝ) / 2) ^ (-e) * (B ^ i * (n.choose i : ℝ)) := by gcongr
        _ = (C₃ / (n : ℝ) ^ e) * (B ^ i * (n.choose i : ℝ)) := by rw [hinv_eq]; dsimp [C₃]; ring
    have hsum_sub : ∑ i ∈ S₂, B ^ i * (n.choose i : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), B ^ i * (n.choose i : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro i hi
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hbinom : ∑ i ∈ Finset.range (n + 1), B ^ i * (n.choose i : ℝ) = (B + 1) ^ n := by
      simpa only [one_pow, mul_one] using (add_pow B (1 : ℝ) n).symm
    calc ∑ i ∈ S₂, f i ≤ ∑ i ∈ S₂, (C₃ / (n : ℝ) ^ e) * (B ^ i * (n.choose i : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (C₃ / (n : ℝ) ^ e) * ∑ i ∈ S₂, B ^ i * (n.choose i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C₃ / (n : ℝ) ^ e) * (B + 1) ^ n := by gcongr; exact hsum_sub.trans_eq hbinom
      _ = C₃ * (B + 1) ^ n / (n : ℝ) ^ e := by ring
  rw [hsplit]
  calc ∑ i ∈ (Finset.Icc (k - 2) n).filter (fun i ↦ i ≤ n / 2), f i +
        ∑ i ∈ (Finset.Icc (k - 2) n).filter (fun i ↦ ¬ i ≤ n / 2), f i
      ≤ C₂ * (B + 1) ^ n / (n : ℝ) ^ e + C₃ * (B + 1) ^ n / (n : ℝ) ^ e :=
        add_le_add hpart1 hpart2
    _ = (C₂ + C₃) * (B + 1) ^ n / (n : ℝ) ^ e := by ring

/-- **Proposition (`\label{first}`)** (`n ≥ 1`): upper bound on `s_n` for `A_{5,5}`. -/
theorem first :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc 3 n,
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm 4 (by decide))).card : ℝ) *
            (n.choose (n - i) : ℝ) ≤
        C₁ * (10 : ℝ) ^ n / (n : ℝ) ^ 4 := by
  obtain ⟨C₁, hC₁, h⟩ := first_general (k := 5) (by decide)
  refine ⟨C₁, hC₁, fun n hn ↦ ?_⟩
  have hn' := h n hn
  have h10 : (((5 : ℕ) : ℝ) - 2) ^ 2 + 1 = 10 := by norm_num
  have h4 : (n : ℝ) ^ ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2) = (n : ℝ) ^ 4 := by
    rw [show ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  simpa only [h10, h4] using hn'

private theorem nat_choose_le_pow (n i : ℕ) : n.choose i ≤ n ^ i := by
  calc n.choose i = n.descFactorial i / i.factorial := Nat.choose_eq_descFactorial_div_factorial n i
    _ ≤ n.descFactorial i := Nat.div_le_self _ _
    _ ≤ n ^ i := Nat.descFactorial_le_pow n i

/-- Lower bound on the binomial sum for general `k ≥ 4` and all `n ≥ k - 2`. -/
theorem second_general {k : ℕ} (hk : 4 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, k - 2 ≤ n →
      c₁ * (((k : ℝ) - 2) ^ 2 + 1) ^ n / (n : ℝ) ^ (((k : ℝ) ^ 2 - 4 * k + 3) / 2) ≤
        ∑ i ∈ Finset.Icc (k - 2) n,
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
            (n.choose (n - i) : ℝ) := by
  obtain ⟨α, _, hα, _, hregev⟩ := regev_two_sided_bounds hk
  let B : ℝ := ((k : ℝ) - 2) ^ 2
  let e : ℝ := ((k : ℝ) ^ 2 - 4 * k + 3) / 2
  have hk2 : (2 : ℝ) ≤ (k : ℝ) - 2 := by
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hB_ge4 : 4 ≤ B := by dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hB1_gt1 : 1 < B + 1 := by linarith
  have hB1_pos : 0 < B + 1 := by linarith
  have he_nonneg : 0 ≤ e := by
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [e]; nlinarith
  let q : ℝ := (B + 1)⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr hB1_pos.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hB1_gt1
  have hlim_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - 2) * q ^ n) atTop (𝓝 0) :=
    tendsto_pow_mul_const_nhds_zero hq0 hq1 (k - 2)
  let tailConst : ℝ := ∑ _i ∈ Finset.range (k - 2), B ^ _i
  have htail_lim :
      Tendsto (fun n : ℕ ↦ tailConst * ((n : ℝ) ^ (k - 2) * q ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := tailConst)).mul hlim_pow
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_lim (1 / 2) (by norm_num)
  let N := max N₀ (k - 2)
  let s := Finset.Icc (k - 2) N
  have hs : s.Nonempty := ⟨k - 2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let δ₀ : ℝ := s.inf' hs fun n ↦ (B / (B + 1)) ^ n
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]; intro n _
    exact pow_pos (div_pos hB_pos hB1_pos) n
  let δ : ℝ := min (1 / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (by norm_num) hδ₀_pos
  refine ⟨α * δ, mul_pos hα hδ_pos, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ k - 2) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsum_tail : ∑ i ∈ Finset.Icc (k - 2) n, B ^ i * (n.choose i : ℝ) ≥ δ * (B + 1) ^ n := by
    by_cases hle : n ≤ N
    · have hns : n ∈ s := Finset.mem_Icc.mpr ⟨hn, hle⟩
      have hδ_le : δ ≤ (B / (B + 1)) ^ n := (min_le_right _ _).trans (Finset.inf'_le _ hns)
      have hsingle : B ^ n ≤ ∑ i ∈ Finset.Icc (k - 2) n, B ^ i * (n.choose i : ℝ) := by
        simpa using Finset.single_le_sum (f := fun i ↦ B ^ i * (n.choose i : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      have hpow : δ * (B + 1) ^ n ≤ B ^ n := by
        rw [div_pow] at hδ_le
        exact (le_div_iff₀ (pow_pos hB1_pos n)).mp hδ_le
      exact hpow.trans hsingle
    · have hn_ge : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_not_ge hle)
      have hbinom : ∑ i ∈ Finset.range (n + 1), B ^ i * (n.choose i : ℝ) = (B + 1) ^ n := by
        simpa only [one_pow, mul_one] using (add_pow B (1 : ℝ) n).symm
      have hsplit_sum : ∑ i ∈ Finset.range (n + 1), B ^ i * (n.choose i : ℝ) =
          ∑ i ∈ Finset.range (k - 2), B ^ i * (n.choose i : ℝ) +
          ∑ i ∈ Finset.Icc (k - 2) n, B ^ i * (n.choose i : ℝ) := by
        have hdisj : Disjoint (Finset.range (k - 2)) (Finset.Icc (k - 2) n) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Icc] at hi2; omega
        have hunion : Finset.range (n + 1) = Finset.range (k - 2) ∪ Finset.Icc (k - 2) n := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        rw [hunion, Finset.sum_union hdisj]
      have hpref_ub : ∑ i ∈ Finset.range (k - 2), B ^ i * (n.choose i : ℝ) ≤
          (1 / 2) * (B + 1) ^ n := by
        have h1 : ∀ i ∈ Finset.range (k - 2),
            B ^ i * (n.choose i : ℝ) ≤ B ^ i * (n : ℝ) ^ (k - 2) := fun i hi ↦ by
          have hi_lt : i < k - 2 := Finset.mem_range.mp hi
          have hch : (n.choose i : ℝ) ≤ (n : ℝ) ^ i := by exact_mod_cast nat_choose_le_pow n i
          have hpow : (n : ℝ) ^ i ≤ (n : ℝ) ^ (k - 2) :=
            pow_le_pow_right₀ (by exact_mod_cast hn1) hi_lt.le
          exact mul_le_mul_of_nonneg_left (hch.trans hpow) (pow_nonneg hB_pos.le i)
        have h2 : ∑ i ∈ Finset.range (k - 2), B ^ i * (n.choose i : ℝ) ≤
            tailConst * (n : ℝ) ^ (k - 2) := by
          calc ∑ i ∈ Finset.range (k - 2), B ^ i * (n.choose i : ℝ)
              ≤ ∑ i ∈ Finset.range (k - 2), B ^ i * (n : ℝ) ^ (k - 2) := Finset.sum_le_sum h1
            _ = tailConst * (n : ℝ) ^ (k - 2) := (Finset.sum_mul _ _ _).symm
        have hdist := hN₀ n hn_ge
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
        have h3 : tailConst * (n : ℝ) ^ (k - 2) ≤ (1 / 2) * (B + 1) ^ n := by
          have hqpow : q ^ n = ((B + 1) ^ n)⁻¹ := by simp [q, inv_pow]
          rw [hqpow, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hB1_pos n)] at hdist
          linarith
        exact h2.trans h3
      have hge_half :
          (1 / 2) * (B + 1) ^ n ≤ ∑ i ∈ Finset.Icc (k - 2) n, B ^ i * (n.choose i : ℝ) := by
        linarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hB1_pos.le n)).trans hge_half
  have hterm_lb : ∀ i ∈ Finset.Icc (k - 2) n,
      (α / (n : ℝ) ^ e) * (B ^ i * (n.choose i : ℝ)) ≤
        ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
          (n.choose (n - i) : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := le_trans (by omega : 1 ≤ k - 2) (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hre := (hregev i hi1).1
    have hi_le_n : (i : ℝ) ^ e ≤ (n : ℝ) ^ e :=
      Real.rpow_le_rpow (Nat.cast_nonneg i) (by exact_mod_cast hin) he_nonneg
    have hdiv_ge : α * B ^ i / (n : ℝ) ^ e ≤ α * B ^ i / (i : ℝ) ^ e :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (by exact_mod_cast hi1) e) hi_le_n
    rw [Nat.choose_symm hin]
    calc (α / (n : ℝ) ^ e) * (B ^ i * (n.choose i : ℝ))
        = (α * B ^ i / (n : ℝ) ^ e) * (n.choose i : ℝ) := by ring
      _ ≤ (α * B ^ i / (i : ℝ) ^ e) * (n.choose i : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg _)
      _ ≤ ((Equiv.Perm.avoidsFinset i
            (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) * (n.choose i : ℝ) :=
          mul_le_mul_of_nonneg_right hre (Nat.cast_nonneg _)
  calc (α * δ) * (B + 1) ^ n / (n : ℝ) ^ e
      = (α / (n : ℝ) ^ e) * (δ * (B + 1) ^ n) := by ring
    _ ≤ (α / (n : ℝ) ^ e) * ∑ i ∈ Finset.Icc (k - 2) n, B ^ i * (n.choose i : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_tail (div_nonneg hα.le (Real.rpow_pos_of_pos hn_pos e).le)
    _ = ∑ i ∈ Finset.Icc (k - 2) n, (α / (n : ℝ) ^ e) * (B ^ i * (n.choose i : ℝ)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.Icc (k - 2) n,
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
            (n.choose (n - i) : ℝ) := Finset.sum_le_sum hterm_lb

/-- **Proposition (`\label{second}`)** (`n ≥ 3`): lower bound on `s_n` for `A_{5,5}`. -/
theorem second :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 3 ≤ n →
      c₁ * (10 : ℝ) ^ n / (n : ℝ) ^ 4 ≤
        ∑ i ∈ Finset.Icc 3 n,
          ((Equiv.Perm.avoidsFinset i (PatternPerm.increasingPerm 4 (by decide))).card : ℝ) *
            (n.choose (n - i) : ℝ) := by
  obtain ⟨c₁, hc₁, h⟩ := second_general (k := 5) (by decide)
  refine ⟨c₁, hc₁, fun n hn ↦ ?_⟩
  have hn' := h n hn
  have h10 : (((5 : ℕ) : ℝ) - 2) ^ 2 + 1 = 10 := by norm_num
  have h4 : (n : ℝ) ^ ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2) = (n : ℝ) ^ 4 := by
    rw [show ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  simpa only [h10, h4] using hn'

end Bounds

end Papers.arxiv_2310_13649

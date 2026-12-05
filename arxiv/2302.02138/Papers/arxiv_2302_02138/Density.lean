module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "A Dombi Counterexample with Positive Lower Density", arXiv:2302.02138
(2023-02-04), https://arxiv.org/abs/2302.02138v1. Original paper copyright (c) 2023 Jeffrey
Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Papers.arxiv_2302_02138.Defs

/-!
# Asymptotic Lower and Upper Density of Shallit's Excluded Set

This module computes the exact prefix counts, empirical densities, interval envelope bounds, and
asymptotic lower and upper natural densities of `Papers.arxiv_2302_02138.shallitSet` (`F ⊆ ℕ`),
establishing the density result in Section 2 of Jeffrey Shallit's paper *"A Dombi Counterexample
with Positive Lower Density"* (`arXiv:2302.02138`, `examp.tex`):

1. **Prefix counting formulas**: exact values and interval constancy/linearity for
   `ProbabilityTheory.natInitialCount shallitSet n` on `[4 ^ k, 3 * 4 ^ k]` and
   `[3 * 4 ^ k, 4 ^ (k + 1)]`, yielding `3 * natInitialCount shallitSet (4 ^ k) + 1 = 4 ^ k`.
2. **Empirical densities and envelope bounds**: exact formulas at `3 * 4 ^ k` and `4 ^ k`,
   uniform lower and upper bounds on each block `[4 ^ k, 4 ^ (k + 1)]`, and limits `1 / 9` and
   `1 / 3` along `3 * 4 ^ k` and `4 ^ k`.
3. **Lower and upper natural density**: `lowerAsymptoticDensity shallitSet = 1 / 9`,
   `Dynamics.upperNaturalDensity shallitSet = 1 / 3`, and positivity of the lower density.

## Main declarations

- `Papers.arxiv_2302_02138.natInitialCount_shallitSet_eq_of_le_three_mul`,
  `Papers.arxiv_2302_02138.natInitialCount_shallitSet_eq_of_three_mul_le`,
  `Papers.arxiv_2302_02138.natInitialCount_shallitSet_four_pow_succ`,
  `Papers.arxiv_2302_02138.three_mul_natInitialCount_shallitSet_four_pow`: prefix
  counting formulas for `shallitSet` on `[4 ^ k, 4 ^ (k + 1)]`.
- `Papers.arxiv_2302_02138.natInitialDensity_shallitSet_three_mul_four_pow`,
  `Papers.arxiv_2302_02138.natInitialDensity_shallitSet_four_pow`,
  `Papers.arxiv_2302_02138.le_natInitialDensity_shallitSet_of_four_pow_le`,
  `Papers.arxiv_2302_02138.natInitialDensity_shallitSet_le_of_four_pow_le`,
  `Papers.arxiv_2302_02138.tendsto_natInitialDensity_shallitSet_three_mul_four_pow`,
  `Papers.arxiv_2302_02138.tendsto_natInitialDensity_shallitSet_four_pow`:
  exact empirical densities, blockwise bounds, and subsequence limits.
- `Papers.arxiv_2302_02138.lowerAsymptoticDensity_shallitSet`,
  `Papers.arxiv_2302_02138.upperNaturalDensity_shallitSet`,
  `Papers.arxiv_2302_02138.pos_lowerAsymptoticDensity_shallitSet`:
  exact lower and upper natural densities (`1 / 9` and `1 / 3`) and positivity of the lower
  density of `shallitSet`.

## Source correspondence

- `examp.tex` (lines 117–147; Section 2, Proposition 1 and its
  proof): all declarations in this module formalize the counting formulas, empirical density
  limits, `lowerAsymptoticDensity shallitSet = 1 / 9`,
  `Dynamics.upperNaturalDensity shallitSet = 1 / 3`, and
  `0 < lowerAsymptoticDensity shallitSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_02138

open Filter
open scoped Topology

/-! ### 1. Prefix counting formulas for `shallitSet` -/

section PrefixCount

private lemma notMem_shallitSet_of_four_pow_le_lt {k m : ℕ} (hm1 : 4 ^ k ≤ m)
    (hm2 : m < 3 * 4 ^ k) : m ∉ shallitSet := by
  rw [mem_shallitSet_iff_exists_pow]
  rintro ⟨j, hj1, hj2⟩
  rcases lt_or_ge j k with hjk | hjk
  · have hpow : 4 ^ (j + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hjk
    omega
  · have hpow : 4 ^ k ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hjk
    omega

private lemma mem_shallitSet_of_three_mul_le_lt {k m : ℕ} (hm1 : 3 * 4 ^ k ≤ m)
    (hm2 : m < 4 ^ (k + 1)) : m ∈ shallitSet :=
  (mem_shallitSet_iff_exists_pow m).mpr ⟨k, hm1, hm2⟩

private lemma natInitialCount_eq_add_sum_Ico (B : Set ℕ) {a b : ℕ} (hab : a ≤ b) :
    ProbabilityTheory.natInitialCount B b =
      ProbabilityTheory.natInitialCount B a + ∑ m ∈ Finset.Ico a b, B.indicator 1 m := by
  rw [ProbabilityTheory.natInitialCount_def, ProbabilityTheory.natInitialCount_def,
    Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab]

/-- On the gap `[4 ^ k, 3 * 4 ^ k]`, `shallitSet` has no elements, so its prefix count remains
constant at `natInitialCount shallitSet (4 ^ k)`. -/
theorem natInitialCount_shallitSet_eq_of_le_three_mul {k n : ℕ} (hk : 4 ^ k ≤ n)
    (hn : n ≤ 3 * 4 ^ k) :
    ProbabilityTheory.natInitialCount shallitSet n =
      ProbabilityTheory.natInitialCount shallitSet (4 ^ k) := by
  rw [natInitialCount_eq_add_sum_Ico shallitSet hk]
  have hzero : ∑ m ∈ Finset.Ico (4 ^ k) n, shallitSet.indicator (1 : ℕ → ℕ) m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hnot : m ∉ shallitSet :=
      notMem_shallitSet_of_four_pow_le_lt hm.1 (lt_of_lt_of_le hm.2 hn)
    simp [hnot]
  rw [hzero, add_zero]

/-- On the block `[3 * 4 ^ k, 4 ^ (k + 1)]`, every integer belongs to `shallitSet`, so the prefix
count grows linearly from `natInitialCount shallitSet (4 ^ k)` by `n - 3 * 4 ^ k`. -/
theorem natInitialCount_shallitSet_eq_of_three_mul_le {k n : ℕ} (hk : 3 * 4 ^ k ≤ n)
    (hn : n ≤ 4 ^ (k + 1)) :
    ProbabilityTheory.natInitialCount shallitSet n =
      ProbabilityTheory.natInitialCount shallitSet (4 ^ k) + (n - 3 * 4 ^ k) := by
  have h4le : 4 ^ k ≤ 3 * 4 ^ k := Nat.le_mul_of_pos_left _ (by decide)
  rw [natInitialCount_eq_add_sum_Ico shallitSet hk,
    natInitialCount_shallitSet_eq_of_le_three_mul h4le le_rfl]
  have hsum :
      ∑ m ∈ Finset.Ico (3 * 4 ^ k) n, shallitSet.indicator (1 : ℕ → ℕ) m = n - 3 * 4 ^ k := by
    have hcongr : ∀ m ∈ Finset.Ico (3 * 4 ^ k) n,
        shallitSet.indicator (1 : ℕ → ℕ) m = 1 := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have hmem : m ∈ shallitSet :=
        mem_shallitSet_of_three_mul_le_lt hm.1 (lt_of_lt_of_le hm.2 hn)
      simp [hmem]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  rw [hsum]

/-- Prefix count recurrence at powers of `4`: `natInitialCount shallitSet (4 ^ (k + 1))` equals
`natInitialCount shallitSet (4 ^ k) + 4 ^ k`. -/
theorem natInitialCount_shallitSet_four_pow_succ (k : ℕ) :
    ProbabilityTheory.natInitialCount shallitSet (4 ^ (k + 1)) =
      ProbabilityTheory.natInitialCount shallitSet (4 ^ k) + 4 ^ k := by
  have hle : 3 * 4 ^ k ≤ 4 ^ (k + 1) := by
    rw [pow_succ']
    omega
  rw [natInitialCount_shallitSet_eq_of_three_mul_le hle le_rfl, pow_succ']
  omega

/-- Closed-form identity for the prefix count of `shallitSet` up to `4 ^ k`:
`3 * natInitialCount shallitSet (4 ^ k) + 1 = 4 ^ k`. -/
theorem three_mul_natInitialCount_shallitSet_four_pow (k : ℕ) :
    3 * ProbabilityTheory.natInitialCount shallitSet (4 ^ k) + 1 = 4 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, ProbabilityTheory.natInitialCount_def, Finset.range_one, Finset.sum_singleton]
    simp
  | succ k ih =>
    rw [natInitialCount_shallitSet_four_pow_succ, pow_succ']
    omega

end PrefixCount

/-! ### 2. Empirical densities, envelope bounds, and subsequence limits -/

section EmpiricalDensity

/-- Exact empirical density of `shallitSet` at `3 * 4 ^ k`. -/
theorem natInitialDensity_shallitSet_three_mul_four_pow (k : ℕ) :
    ProbabilityTheory.natInitialDensity shallitSet (3 * 4 ^ k) =
      ((4 : ℝ) ^ k - 1) / (9 * 4 ^ k) := by
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4le : 4 ^ k ≤ 3 * 4 ^ k := Nat.le_mul_of_pos_left _ (by decide)
  have hmul : 3 * (ProbabilityTheory.natInitialCount shallitSet (4 ^ k) : ℝ) + 1 =
      (4 : ℝ) ^ k := by
    exact_mod_cast three_mul_natInitialCount_shallitSet_four_pow k
  have hcount : (ProbabilityTheory.natInitialCount shallitSet (3 * 4 ^ k) : ℝ) =
      ((4 : ℝ) ^ k - 1) / 3 := by
    rw [natInitialCount_shallitSet_eq_of_le_three_mul h4le le_rfl]
    linarith
  rw [ProbabilityTheory.natInitialDensity_def, hcount]
  push_cast
  field_simp
  ring

/-- Exact empirical density of `shallitSet` at `4 ^ k` for `1 ≤ k`. -/
theorem natInitialDensity_shallitSet_four_pow {k : ℕ} (hk : 1 ≤ k) :
    ProbabilityTheory.natInitialDensity shallitSet (4 ^ k) =
      ((4 : ℝ) ^ k - 1) / (3 * 4 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
  have hmul : 3 * (ProbabilityTheory.natInitialCount shallitSet (4 ^ (m + 1)) : ℝ) + 1 =
      (4 : ℝ) ^ (m + 1) := by
    exact_mod_cast three_mul_natInitialCount_shallitSet_four_pow (m + 1)
  have hcount : (ProbabilityTheory.natInitialCount shallitSet (4 ^ (m + 1)) : ℝ) =
      ((4 : ℝ) ^ (m + 1) - 1) / 3 := by
    linarith
  rw [ProbabilityTheory.natInitialDensity_def, hcount]
  push_cast
  field_simp

/-- Uniform lower bound on the empirical density of `shallitSet` across `[4 ^ k, 4 ^ (k + 1)]`. -/
theorem le_natInitialDensity_shallitSet_of_four_pow_le {k n : ℕ} (hk : 4 ^ k ≤ n)
    (hn : n ≤ 4 ^ (k + 1)) :
    ((4 : ℝ) ^ k - 1) / (9 * 4 ^ k) ≤ ProbabilityTheory.natInitialDensity shallitSet n := by
  have h4pos : 0 < 4 ^ k := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le h4pos hk
  have h4r : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hmul : 3 * (ProbabilityTheory.natInitialCount shallitSet (4 ^ k) : ℝ) + 1 =
      (4 : ℝ) ^ k := by
    exact_mod_cast three_mul_natInitialCount_shallitSet_four_pow k
  have hc_nonneg : (0 : ℝ) ≤ ProbabilityTheory.natInitialCount shallitSet (4 ^ k) :=
    Nat.cast_nonneg _
  rcases le_or_gt n (3 * 4 ^ k) with hn3 | h3n
  · have hn3_r : (n : ℝ) ≤ 3 * (4 : ℝ) ^ k := by exact_mod_cast hn3
    rw [ProbabilityTheory.natInitialDensity_def,
      natInitialCount_shallitSet_eq_of_le_three_mul hk hn3,
      div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  · have h3n_le : 3 * 4 ^ k ≤ n := h3n.le
    have h3n_r : 3 * (4 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h3n_le
    rw [ProbabilityTheory.natInitialDensity_def,
      natInitialCount_shallitSet_eq_of_three_mul_le h3n_le hn,
      Nat.cast_add, Nat.cast_sub h3n_le, div_le_div_iff₀ (by positivity) hn_pos]
    push_cast
    nlinarith

/-- Uniform upper bound on the empirical density of `shallitSet` across `[4 ^ k, 4 ^ (k + 1)]` for
`1 ≤ k`. -/
theorem natInitialDensity_shallitSet_le_of_four_pow_le {k n : ℕ} (hk1 : 1 ≤ k) (hk : 4 ^ k ≤ n)
    (hn : n ≤ 4 ^ (k + 1)) :
    ProbabilityTheory.natInitialDensity shallitSet n ≤
      ((4 : ℝ) ^ (k + 1) - 1) / (3 * 4 ^ (k + 1)) := by
  have h4pos : 0 < 4 ^ k := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le h4pos hk
  have h4r : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4r1 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ']
  rcases le_or_gt n (3 * 4 ^ k) with hn3 | h3n
  · have hhk : (4 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hk
    have hc_nonneg : (0 : ℝ) ≤ ProbabilityTheory.natInitialCount shallitSet (4 ^ k) :=
      Nat.cast_nonneg _
    have hle1 : ProbabilityTheory.natInitialDensity shallitSet n ≤
        ProbabilityTheory.natInitialDensity shallitSet (4 ^ k) := by
      rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def,
        natInitialCount_shallitSet_eq_of_le_three_mul hk hn3]
      push_cast
      exact div_le_div_of_nonneg_left hc_nonneg h4r hhk
    rw [natInitialDensity_shallitSet_four_pow hk1] at hle1
    refine hle1.trans ?_
    rw [h4r1, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have h3n_le : 3 * 4 ^ k ≤ n := h3n.le
    have hn_r : (n : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by exact_mod_cast hn
    have hmul : 3 * (ProbabilityTheory.natInitialCount shallitSet (4 ^ k) : ℝ) + 1 =
        (4 : ℝ) ^ k := by
      exact_mod_cast three_mul_natInitialCount_shallitSet_four_pow k
    rw [ProbabilityTheory.natInitialDensity_def,
      natInitialCount_shallitSet_eq_of_three_mul_le h3n_le hn,
      Nat.cast_add, Nat.cast_sub h3n_le, div_le_div_iff₀ hn_pos (by positivity)]
    push_cast
    rw [h4r1] at hn_r ⊢
    nlinarith

/-- Along `3 * 4 ^ k`, the empirical density of `shallitSet` converges to `1 / 9`. -/
theorem tendsto_natInitialDensity_shallitSet_three_mul_four_pow :
    Filter.Tendsto (fun k ↦ ProbabilityTheory.natInitialDensity shallitSet (3 * 4 ^ k))
      Filter.atTop (nhds (1 / 9)) := by
  have hrew : (fun k ↦ ProbabilityTheory.natInitialDensity shallitSet (3 * 4 ^ k)) =
      fun k ↦ 1 / 9 - (1 / 9 : ℝ) * (4⁻¹ : ℝ) ^ k := by
    ext k
    rw [natInitialDensity_shallitSet_three_mul_four_pow, inv_pow]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [hrew]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := (1 / 9 : ℝ))).sub (tendsto_const_nhds.mul hpow)

/-- Along `4 ^ k`, the empirical density of `shallitSet` converges to `1 / 3`. -/
theorem tendsto_natInitialDensity_shallitSet_four_pow :
    Filter.Tendsto (fun k ↦ ProbabilityTheory.natInitialDensity shallitSet (4 ^ k))
      Filter.atTop (nhds (1 / 3)) := by
  have hev : (fun k ↦ ProbabilityTheory.natInitialDensity shallitSet (4 ^ k)) =ᶠ[Filter.atTop]
      fun k ↦ 1 / 3 - (1 / 3 : ℝ) * (4⁻¹ : ℝ) ^ k := by
    refine (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_
    dsimp only
    rw [natInitialDensity_shallitSet_four_pow hk, inv_pow]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [Filter.tendsto_congr' hev]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (tendsto_const_nhds.mul hpow)

end EmpiricalDensity

/-! ### 3. Asymptotic lower and upper density of `shallitSet` -/

section AsymptoticDensity

/-- The lower asymptotic density of `shallitSet` equals `1 / 9`. -/
theorem lowerAsymptoticDensity_shallitSet :
    ProbabilityTheory.lowerAsymptoticDensity shallitSet = 1 / 9 := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_def]
  refine le_antisymm ?_ ?_
  · have hseq : Filter.Tendsto (fun k : ℕ ↦ 3 * 4 ^ k) Filter.atTop Filter.atTop := by
      refine (strictMono_nat_of_lt_succ fun k ↦ ?_).tendsto_atTop
      have hpos : 0 < 4 ^ k := by positivity
      rw [pow_succ']
      omega
    have hle := hseq.liminf_le_liminf_comp
      (Filter.isCoboundedUnder_ge_of_le (Filter.map _ Filter.atTop)
        (ProbabilityTheory.natInitialDensity_le_one shallitSet))
      (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity shallitSet)
    exact hle.trans_eq tendsto_natInitialDensity_shallitSet_three_mul_four_pow.liminf_eq
  · have hlog : Filter.Tendsto (fun n : ℕ ↦ Nat.log 4 n) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro K
      exact ⟨4 ^ K, fun n hn ↦ Nat.le_log_of_pow_le (by decide) hn⟩
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ((4 : ℝ) ^ k - 1) / (9 * 4 ^ k))
        Filter.atTop (nhds (1 / 9)) :=
      tendsto_natInitialDensity_shallitSet_three_mul_four_pow.congr
        natInitialDensity_shallitSet_three_mul_four_pow
    have hlow : Filter.Tendsto
        (fun n : ℕ ↦ ((4 : ℝ) ^ Nat.log 4 n - 1) / (9 * 4 ^ Nat.log 4 n))
        Filter.atTop (nhds (1 / 9)) :=
      hlim.comp hlog
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((4 : ℝ) ^ Nat.log 4 n - 1) / (9 * 4 ^ Nat.log 4 n) ≤
          ProbabilityTheory.natInitialDensity shallitSet n := by
      refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
      exact le_natInitialDensity_shallitSet_of_four_pow_le
        (Nat.pow_log_le_self 4 (by omega))
        (Nat.lt_pow_succ_log_self (by decide) n).le
    rw [← hlow.liminf_eq]
    exact Filter.liminf_le_liminf hev hlow.isBoundedUnder_ge
      (ProbabilityTheory.isCoboundedUnder_ge_natInitialDensity shallitSet)

/-- The upper natural density of `shallitSet` equals `1 / 3`. -/
theorem upperNaturalDensity_shallitSet :
    Dynamics.upperNaturalDensity shallitSet = 1 / 3 := by
  rw [ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity]
  refine le_antisymm ?_ ?_
  · have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ProbabilityTheory.natInitialDensity shallitSet n ≤ 1 / 3 := by
      refine (Filter.eventually_ge_atTop 4).mono fun n hn ↦ ?_
      have hk1 : 1 ≤ Nat.log 4 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
      have hup := natInitialDensity_shallitSet_le_of_four_pow_le hk1
        (Nat.pow_log_le_self 4 (by omega))
        (Nat.lt_pow_succ_log_self (by decide) n).le
      refine hup.trans ?_
      have h4 : (0 : ℝ) < (4 : ℝ) ^ (Nat.log 4 n + 1) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact Filter.limsup_le_of_le
      (ProbabilityTheory.isCoboundedUnder_le_natInitialDensity shallitSet) hev
  · have hseq : Filter.Tendsto (fun k : ℕ ↦ 4 ^ k) Filter.atTop Filter.atTop := by
      refine (strictMono_nat_of_lt_succ fun k ↦ ?_).tendsto_atTop
      have hpos : 0 < 4 ^ k := by positivity
      rw [pow_succ']
      omega
    have hle := hseq.limsup_comp_le_limsup
      (Filter.isCoboundedUnder_le_of_le (Filter.map _ Filter.atTop)
        (ProbabilityTheory.natInitialDensity_nonneg shallitSet))
      (ProbabilityTheory.isBoundedUnder_le_natInitialDensity shallitSet)
    exact tendsto_natInitialDensity_shallitSet_four_pow.limsup_eq.symm.trans_le hle

/-- The lower asymptotic density of `shallitSet` is strictly positive. -/
theorem pos_lowerAsymptoticDensity_shallitSet :
    0 < ProbabilityTheory.lowerAsymptoticDensity shallitSet := by
  rw [lowerAsymptoticDensity_shallitSet]
  norm_num

end AsymptoticDensity

end Papers.arxiv_2302_02138

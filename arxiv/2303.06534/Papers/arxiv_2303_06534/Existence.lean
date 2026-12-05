module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Harrington, Matthew Litman, Tony W.
   H. Wong, "Every arithmetic progression contains infinitely many $b$-Niven numbers",
   arXiv:2303.06534 (v1), https://arxiv.org/abs/2303.06534v1, DOI:
   https://doi.org/10.1017/S0004972723000758. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06534.Defs

import PaperLib.Data.Int.LinearCongruence
import PaperLib.NumberTheory.Diophantine.ConsecutivePowers

/-!
# Existence of Base-`b` Niven Numbers in Coprime-Sum Arithmetic Progressions

This module formalizes the threshold inequality, the exponent-spread construction `τ_b`, the
iterative carry-breaking sequence `x_t`, and the existence proposition showing that whenever
`gcd(s_b(m), s_b(r)) = gcd(s_b(m), s_b(r), b - 1)`, the positive arithmetic progression
`{m * x + r | 0 < x}` contains at least one `b`-Niven number.

## Main declarations

* `Papers.arxiv_2303_06534.exists_threshold_clog_bound`,
  `Papers.arxiv_2303_06534.exists_threshold_ceil_logb_bound`: existence of a positive threshold
  `k₀` above which `(b - 1) * ⌈log_b(A * k + B)⌉ + (b - 2) * (...) ≤ k`.
* `Papers.arxiv_2303_06534.radixSpreadExps`, `Papers.arxiv_2303_06534.radixSpreadExps_def`,
  `Papers.arxiv_2303_06534.radixSpread`, `Papers.arxiv_2303_06534.radixSpread_def`,
  `Papers.arxiv_2303_06534.radixSpreadExps_zero`, `Papers.arxiv_2303_06534.radixSpread_zero`,
  `Papers.arxiv_2303_06534.card_radixSpreadExps`,
  `Papers.arxiv_2303_06534.le_of_mem_radixSpreadExps`,
  `Papers.arxiv_2303_06534.pairwise_radixSpreadExps`,
  `Papers.arxiv_2303_06534.sum_digits_sum_pow_eq_card`,
  `Papers.arxiv_2303_06534.sum_digits_radixSpread`,
  `Papers.arxiv_2303_06534.radixSpread_modEq`:
  exponent-spread operator `τ_b` separating base-`b` digit powers by at least `ω` while
  preserving digit sums and residues modulo `p` when `b ^ ω ≡ 1 [MOD p]`.
* `Papers.arxiv_2303_06534.carryBreakStep`, `Papers.arxiv_2303_06534.carryBreakStep_def`,
  `Papers.arxiv_2303_06534.carryBreakStep_nonempty`,
  `Papers.arxiv_2303_06534.le_of_mem_carryBreakStep`,
  `Papers.arxiv_2303_06534.pairwise_carryBreakStep`,
  `Papers.arxiv_2303_06534.card_carryBreakStep`,
  `Papers.arxiv_2303_06534.log_sum_pow_eq_max'`,
  `Papers.arxiv_2303_06534.sum_pow_carryBreakStep_eq`,
  `Papers.arxiv_2303_06534.sum_pow_carryBreakStep_modEq`: single carry-breaking step replacing
  the leading power `b ^ E` by `b` spaced powers `b ^ ((ι + 1) * ω + E - 1)`.
* `Papers.arxiv_2303_06534.exists_isNiven_in_arithProgPos_of_gcd_eq`: existence of a `b`-Niven
  number in `arithProgPos m r` when `gcd(s_b(m), s_b(r)) = gcd(s_b(m), s_b(r), b - 1)`.

## Source correspondence

* `main.tex` (`arXiv:2303.06534v1`):
  * : `Papers.arxiv_2303_06534.exists_threshold_clog_bound`,
    `Papers.arxiv_2303_06534.exists_threshold_ceil_logb_bound`
  *  (proof constructions):
    `Papers.arxiv_2303_06534.radixSpreadExps`, `Papers.arxiv_2303_06534.radixSpread`,
    `Papers.arxiv_2303_06534.carryBreakStep`
  * :
    `Papers.arxiv_2303_06534.exists_isNiven_in_arithProgPos_of_gcd_eq`
-/

public section

namespace Papers.arxiv_2303_06534

private lemma le_natAbs_sub_of_add_le {ω a b : ℕ} (h : a + ω ≤ b) :
    ω ≤ Int.natAbs ((a : ℤ) - b) := by
  omega

private lemma le_natAbs_sub_of_add_le_symm {ω a b : ℕ} (h : b + ω ≤ a) :
    ω ≤ Int.natAbs ((a : ℤ) - b) := by
  omega

/-! ### 1. Threshold Bounds (`k₀`) -/

private lemma mul_succ_le_two_pow (c : ℕ) : ∀ q : ℕ, c + 4 ≤ q → (c + 1) * (q + 1) ≤ 2 ^ q := by
  have hbase : ∀ k : ℕ, (k + 1) * (k + 5) ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rcases k with _ | k
      · decide
      · rw [Nat.pow_succ]
        nlinarith
  intro q hq
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  induction t with
  | zero =>
    simpa [Nat.add_assoc] using hbase c
  | succ t ih =>
    have hstep : (c + 1) * (c + 4 + (t + 1) + 1) ≤ 2 * ((c + 1) * (c + 4 + t + 1)) := by
      have : c + 4 + (t + 1) + 1 ≤ 2 * (c + 4 + t + 1) := by omega
      calc (c + 1) * (c + 4 + (t + 1) + 1)
          ≤ (c + 1) * (2 * (c + 4 + t + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * ((c + 1) * (c + 4 + t + 1)) := by ring
    calc (c + 1) * (c + 4 + (t + 1) + 1)
        ≤ 2 * ((c + 1) * (c + 4 + t + 1)) := hstep
      _ ≤ 2 * 2 ^ (c + 4 + t) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (c + 4 + (t + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ']

/-- For `2 ≤ b` and positive `A, B : ℕ`, there exists `k₀ ≥ 1` such that for all `k ≥ k₀`,
`(b - 1) * Nat.clog b (A * k + B) + (b - 2) * ((b - 1) * Nat.clog b (A * k + B) - 1) ≤ k`. -/
theorem exists_threshold_clog_bound {b A B : ℕ} (hb : 2 ≤ b) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      (b - 1) * Nat.clog b (A * k + B) +
        (b - 2) * ((b - 1) * Nat.clog b (A * k + B) - 1) ≤ k := by
  let c : ℕ := A * (b - 1) ^ 2 + B
  let k₀ : ℕ := max ((b - 1) ^ 2 * (c + 4)) 1
  refine ⟨k₀, le_max_right _ _, fun k hk ↦ ?_⟩
  have hb1_pos : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
  have hle_k₀ : (b - 1) ^ 2 * (c + 4) ≤ k := (le_max_left _ 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right _ 1).trans hk
  let q : ℕ := k / (b - 1) ^ 2
  have hq_ge : c + 4 ≤ q :=
    (Nat.le_div_iff_mul_le hb1_pos).mpr (by simpa [Nat.mul_comm] using hle_k₀)
  have hk_lt : k < (b - 1) ^ 2 * (q + 1) := by
    simpa [q] using Nat.lt_mul_div_succ k hb1_pos
  have hpow_le : A * k + B ≤ b ^ q := by
    have h1 : A * k + B ≤ (c + 1) * (q + 1) := by
      have hk_le : k ≤ (b - 1) ^ 2 * (q + 1) := hk_lt.le
      have hB_le : B ≤ B * (q + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos q)
      calc A * k + B
          ≤ A * ((b - 1) ^ 2 * (q + 1)) + B := by gcongr
        _ ≤ A * ((b - 1) ^ 2 * (q + 1)) + B * (q + 1) := by gcongr
        _ = c * (q + 1) := by dsimp [c]; ring
        _ ≤ (c + 1) * (q + 1) := Nat.mul_le_mul_right _ (Nat.le_succ c)
    exact h1.trans ((mul_succ_le_two_pow c q hq_ge).trans (Nat.pow_le_pow_left hb q))
  have hclog_le : Nat.clog b (A * k + B) ≤ q := (Nat.clog_le_iff_le_pow (by omega)).mpr hpow_le
  have h2le : 2 ≤ A * k + B := Nat.add_le_add (Nat.mul_pos hA hk1) hB
  have hclog_pos : 1 ≤ Nat.clog b (A * k + B) := Nat.clog_pos (by omega) h2le
  have hL1 : 1 ≤ (b - 1) * Nat.clog b (A * k + B) := Nat.mul_pos (by omega) hclog_pos
  set L := (b - 1) * Nat.clog b (A * k + B)
  have hid : L + (b - 2) * (L - 1) + (b - 2) = (b - 1) ^ 2 * Nat.clog b (A * k + B) := by
    have h1 : (b - 2) * (L - 1) + (b - 2) = (b - 2) * L := by
      calc (b - 2) * (L - 1) + (b - 2)
          = (b - 2) * (L - 1 + 1) := by ring
        _ = (b - 2) * L := by rw [Nat.sub_add_cancel hL1]
    have h2 : 1 + (b - 2) = b - 1 := by omega
    calc L + (b - 2) * (L - 1) + (b - 2)
        = L + ((b - 2) * (L - 1) + (b - 2)) := by rw [Nat.add_assoc]
      _ = L + (b - 2) * L := by rw [h1]
      _ = (1 + (b - 2)) * L := by ring
      _ = (b - 1) * L := by rw [h2]
      _ = (b - 1) ^ 2 * Nat.clog b (A * k + B) := by dsimp [L]; ring
  calc L + (b - 2) * (L - 1)
      ≤ L + (b - 2) * (L - 1) + (b - 2) := Nat.le_add_right _ _
    _ = (b - 1) ^ 2 * Nat.clog b (A * k + B) := hid
    _ ≤ (b - 1) ^ 2 * q := Nat.mul_le_mul_left _ hclog_le
    _ ≤ k := Nat.mul_div_le k ((b - 1) ^ 2)

/-- Real ceiling-logarithm threshold bound: for `2 ≤ b` and positive `A, B : ℕ`, there exists
`k₀ ≥ 1` such that `(b - 1) * ⌈Real.logb b (A * k + B)⌉₊ + (b - 2) * (...) ≤ k` for `k ≥ k₀`. -/
theorem exists_threshold_ceil_logb_bound {b A B : ℕ} (hb : 2 ≤ b) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      (b - 1) * ⌈Real.logb (b : ℝ) ((A * k + B : ℕ) : ℝ)⌉₊ +
        (b - 2) * ((b - 1) * ⌈Real.logb (b : ℝ) ((A * k + B : ℕ) : ℝ)⌉₊ - 1) ≤ k := by
  simpa only [Real.natCeil_logb_natCast] using exists_threshold_clog_bound hb hA hB

/-! ### 2. Exponent-Spread Construction (`τ_b`) -/

/-- The finite set of base-`b` exponents used in the spread operator `τ_b(n)` with spacing `ω`. -/
def radixSpreadExps (b ω n : ℕ) : Finset ℕ :=
  ((Nat.digits b n).foldl
    (fun (s : ℕ × ℕ × Finset ℕ) d ↦
      (s.1 + 1, s.2.1 + d, s.2.2 ∪ (Finset.range d).image fun m ↦ (s.2.1 + m + 1) * ω + s.1))
    (0, 0, ∅)).2.2

/-- Definitional expansion of `Papers.arxiv_2303_06534.radixSpreadExps`. -/
theorem radixSpreadExps_def (b ω n : ℕ) :
    radixSpreadExps b ω n =
      ((Nat.digits b n).foldl
        (fun (s : ℕ × ℕ × Finset ℕ) d ↦
          (s.1 + 1, s.2.1 + d,
            s.2.2 ∪ (Finset.range d).image fun m ↦ (s.2.1 + m + 1) * ω + s.1))
        (0, 0, ∅)).2.2 := by
  unfold radixSpreadExps
  rfl

/-- The exponent-spread value `τ_b(n) = ∑ e ∈ radixSpreadExps b ω n, b ^ e`. -/
def radixSpread (b ω n : ℕ) : ℕ :=
  ∑ e ∈ radixSpreadExps b ω n, b ^ e

/-- Definitional expansion of `Papers.arxiv_2303_06534.radixSpread`. -/
theorem radixSpread_def (b ω n : ℕ) :
    radixSpread b ω n = ∑ e ∈ radixSpreadExps b ω n, b ^ e := by
  unfold radixSpread
  rfl

/-- At `n = 0`, `Papers.arxiv_2303_06534.radixSpreadExps` is empty. -/
@[simp, grind =]
theorem radixSpreadExps_zero (b ω : ℕ) : radixSpreadExps b ω 0 = ∅ := by
  rw [radixSpreadExps_def, Nat.digits_zero, List.foldl_nil]

/-- At `n = 0`, `Papers.arxiv_2303_06534.radixSpread` is `0`. -/
@[simp, grind =]
theorem radixSpread_zero (b ω : ℕ) : radixSpread b ω 0 = 0 := by
  rw [radixSpread_def, radixSpreadExps_zero, Finset.sum_empty]

private lemma foldl_radixSpreadStep_spec (b ω : ℕ) (hω : 1 ≤ ω) (L : List ℕ) :
    ∀ (i c : ℕ) (S : Finset ℕ),
      (∀ e ∈ S, ω ≤ e) →
      (∀ e ∈ S, e ≤ c * ω + i) →
      Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) →
      let res := L.foldl
        (fun (s : ℕ × ℕ × Finset ℕ) d ↦
          (s.1 + 1, s.2.1 + d,
            s.2.2 ∪ (Finset.range d).image fun m ↦ (s.2.1 + m + 1) * ω + s.1))
        (i, c, S)
      res.1 = i + L.length ∧
      res.2.1 = c + L.sum ∧
      res.2.2.card = S.card + L.sum ∧
      (∀ e ∈ res.2.2, ω ≤ e) ∧
      (∀ e ∈ res.2.2, e ≤ res.2.1 * ω + res.1) ∧
      Set.Pairwise (res.2.2 : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) ∧
      (∀ p : ℕ, b ^ ω ≡ 1 [MOD p] →
        ∑ e ∈ res.2.2, b ^ e ≡ ∑ e ∈ S, b ^ e + b ^ i * Nat.ofDigits b L [MOD p]) := by
  induction L with
  | nil =>
    intro i c S hS_ge hS_le hS_sep
    refine ⟨rfl, rfl, rfl, hS_ge, hS_le, hS_sep, fun p _ ↦ ?_⟩
    simp [Nat.ofDigits_nil, Nat.ModEq.rfl]
  | cons d L' ih =>
    intro i c S hS_ge hS_le hS_sep
    let f : ℕ → ℕ := fun m ↦ (c + m + 1) * ω + i
    let T : Finset ℕ := (Finset.range d).image f
    let S' : Finset ℕ := S ∪ T
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hm
      dsimp [f] at hm
      have h1 : (c + m₁ + 1) * ω = (c + m₂ + 1) * ω := by omega
      have h2 := Nat.eq_of_mul_eq_mul_right hω h1
      omega
    have hT_ge : ∀ e ∈ T, c * ω + i + ω ≤ e := by
      intro e he
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp he
      dsimp [f]
      calc c * ω + i + ω = (c + 0 + 1) * ω + i := by ring
        _ ≤ (c + m + 1) * ω + i := by gcongr; exact Nat.zero_le m
    have hT_le : ∀ e ∈ T, e ≤ (c + d) * ω + (i + 1) := by
      intro e he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_range] at hm
      dsimp [f]
      have hm1 : c + m + 1 ≤ c + d := by omega
      calc (c + m + 1) * ω + i ≤ (c + d) * ω + i := by gcongr
        _ ≤ (c + d) * ω + (i + 1) := by omega
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro e heS heT
      have h1 := hS_le e heS
      have h2 := hT_ge e heT
      omega
    have hS'_ge : ∀ e ∈ S', ω ≤ e := by
      intro e he
      rcases Finset.mem_union.mp he with heS | heT
      · exact hS_ge e heS
      · have := hT_ge e heT
        omega
    have hS'_le : ∀ e ∈ S', e ≤ (c + d) * ω + (i + 1) := by
      intro e he
      rcases Finset.mem_union.mp he with heS | heT
      · have h1 := hS_le e heS
        have h2 : c * ω ≤ (c + d) * ω := Nat.mul_le_mul_right ω (Nat.le_add_right c d)
        omega
      · exact hT_le e heT
    have hS'_sep : Set.Pairwise (S' : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) := by
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1S | h1T <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2S | h2T
      · exact hS_sep (Finset.mem_coe.mpr h1S) (Finset.mem_coe.mpr h2S) hne
      · exact le_natAbs_sub_of_add_le ((Nat.add_le_add_right (hS_le e₁ h1S) ω).trans (hT_ge e₂ h2T))
      · exact le_natAbs_sub_of_add_le_symm
          ((Nat.add_le_add_right (hS_le e₂ h2S) ω).trans (hT_ge e₁ h1T))
      · obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp h1T
        obtain ⟨m₂, -, rfl⟩ := Finset.mem_image.mp h2T
        rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg f h)) with hm | hm
        · have hle : f m₁ + ω ≤ f m₂ := by
            have hm_le : c + m₁ + 2 ≤ c + m₂ + 1 := by omega
            have hmul : (c + m₁ + 2) * ω ≤ (c + m₂ + 1) * ω := Nat.mul_le_mul_right ω hm_le
            have hadd : f m₁ + ω = (c + m₁ + 2) * ω + i := by dsimp [f]; ring
            have heq2 : f m₂ = (c + m₂ + 1) * ω + i := rfl
            omega
          exact le_natAbs_sub_of_add_le hle
        · have hle : f m₂ + ω ≤ f m₁ := by
            have hm_le : c + m₂ + 2 ≤ c + m₁ + 1 := by omega
            have hmul : (c + m₂ + 2) * ω ≤ (c + m₁ + 1) * ω := Nat.mul_le_mul_right ω hm_le
            have hadd : f m₂ + ω = (c + m₂ + 2) * ω + i := by dsimp [f]; ring
            have heq1 : f m₁ = (c + m₁ + 1) * ω + i := rfl
            omega
          exact le_natAbs_sub_of_add_le_symm hle
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ := ih (i + 1) (c + d) S' hS'_ge hS'_le hS'_sep
    rw [List.foldl_cons]
    refine ⟨?_, ?_, ?_, ih4, ih5, ih6, fun p hbω ↦ ?_⟩
    · rw [ih1, List.length_cons]; ring
    · rw [ih2, List.sum_cons]; ring
    · rw [ih3, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf_inj,
        Finset.card_range, List.sum_cons]
      ring
    · have hsum_T : ∑ e ∈ T, b ^ e ≡ d * b ^ i [MOD p] := by
        rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ hf_inj h)]
        clear ih1 ih2 ih3 ih4 ih5 ih6 ih7 hS'_ge hS'_le hS'_sep hdisj hT_ge hT_le
        induction d with
        | zero => simp; rfl
        | succ d ihd =>
          rw [Finset.sum_range_succ, Nat.succ_mul]
          refine ihd.add ?_
          dsimp [f]
          rw [pow_add, mul_comm (c + d + 1) ω, pow_mul]
          simpa [one_pow, one_mul] using (hbω.pow (c + d + 1)).mul_right (b ^ i)
      have hS'_sum : ∑ e ∈ S', b ^ e ≡ ∑ e ∈ S, b ^ e + d * b ^ i [MOD p] := by
        rw [Finset.sum_union hdisj]
        exact (Nat.ModEq.refl _).add hsum_T
      have hL := (ih7 p hbω).trans (hS'_sum.add (Nat.ModEq.refl _))
      have hof : ∑ e ∈ S, b ^ e + d * b ^ i + b ^ (i + 1) * Nat.ofDigits b L' =
          ∑ e ∈ S, b ^ e + b ^ i * Nat.ofDigits b (d :: L') := by
        rw [Nat.ofDigits_cons, Nat.pow_succ']
        ring
      rwa [hof] at hL

/-- For `1 ≤ ω`, `(radixSpreadExps b ω n).card` equals the base-`b` digit sum of `n`. -/
theorem card_radixSpreadExps {b ω n : ℕ} (hω : 1 ≤ ω) :
    (radixSpreadExps b ω n).card = (Nat.digits b n).sum := by
  have h := (foldl_radixSpreadStep_spec b ω hω (Nat.digits b n) 0 0 ∅
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (by simp)).2.2.1
  simpa [radixSpreadExps_def] using h

/-- Every exponent in `radixSpreadExps b ω n` is at least `ω`. -/
theorem le_of_mem_radixSpreadExps {b ω n e : ℕ} (he : e ∈ radixSpreadExps b ω n) : ω ≤ e := by
  rcases eq_or_ne ω 0 with rfl | hω0
  · exact Nat.zero_le e
  · have h := (foldl_radixSpreadStep_spec b ω (Nat.pos_of_ne_zero hω0) (Nat.digits b n) 0 0 ∅
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by simp)).2.2.2.1
    exact h e (by simpa [radixSpreadExps_def] using he)

/-- For `1 ≤ ω`, distinct exponents in `radixSpreadExps b ω n` are separated by at least `ω`. -/
theorem pairwise_radixSpreadExps {b ω n : ℕ} (hω : 1 ≤ ω) :
    Set.Pairwise (radixSpreadExps b ω n : Set ℕ)
      (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) := by
  have h := (foldl_radixSpreadStep_spec b ω hω (Nat.digits b n) 0 0 ∅
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (by simp)).2.2.2.2.2.1
  simpa [radixSpreadExps_def] using h

/-- For `2 ≤ b` and `1 ≤ ω`, any sum `∑ e ∈ S, b ^ e` over an `ω`-separated finset `S` of
exponents `≥ ω` has base-`b` digit sum equal to `S.card`. -/
theorem sum_digits_sum_pow_eq_card {b ω : ℕ} (hb : 2 ≤ b) (hω1 : 1 ≤ ω) (S : Finset ℕ)
    (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    (Nat.digits b (∑ e ∈ S, b ^ e)).sum = S.card := by
  have hb_pos : 0 < b := by omega
  have h0_lt : 0 < b ^ ω := pow_pos hb_pos ω
  have h1_lt : 1 < b ^ ω := by
    calc 1 < b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ ω := Nat.pow_le_pow_right hb_pos hω1
  have h := sum_digits_add_sum_mul_pow (b := b) (ω := ω) (r := 0) (m := 1)
    hb h0_lt h1_lt S hω hsep
  simpa [Nat.digits_of_lt b 1 one_ne_zero hb] using h

/-- For `2 ≤ b` and `1 ≤ ω`, `Papers.arxiv_2303_06534.radixSpread b ω n` preserves the base-`b`
digit sum of `n`. -/
theorem sum_digits_radixSpread {b ω n : ℕ} (hb : 2 ≤ b) (hω : 1 ≤ ω) :
    (Nat.digits b (radixSpread b ω n)).sum = (Nat.digits b n).sum := by
  rw [radixSpread_def, sum_digits_sum_pow_eq_card hb hω _
    (fun _ he ↦ le_of_mem_radixSpreadExps he) (pairwise_radixSpreadExps hω),
    card_radixSpreadExps hω]

/-- When `1 ≤ ω` and `b ^ ω ≡ 1 [MOD p]`,
`Papers.arxiv_2303_06534.radixSpread b ω n ≡ n [MOD p]`. -/
theorem radixSpread_modEq {b ω n p : ℕ} (hω : 1 ≤ ω) (hp : b ^ ω ≡ 1 [MOD p]) :
    radixSpread b ω n ≡ n [MOD p] := by
  have h := (foldl_radixSpreadStep_spec b ω hω (Nat.digits b n) 0 0 ∅
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (by simp)).2.2.2.2.2.2 p hp
  simpa [radixSpread_def, radixSpreadExps_def, Nat.ofDigits_digits] using h

/-! ### 3. Iterative Carry-Breaking Step (`x_t`) -/

/-- One carry-breaking step on an exponent finset `S`: replaces `E := S.max' hne` with
`{(ι + 1) * ω + (E - 1) | ι < b}`. -/
def carryBreakStep (b ω : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if hne : S.Nonempty then
    let E := S.max' hne
    S.erase E ∪ (Finset.range b).image fun ι ↦ (ι + 1) * ω + (E - 1)
  else S

/-- Definitional expansion of `Papers.arxiv_2303_06534.carryBreakStep`. -/
theorem carryBreakStep_def (b ω : ℕ) (S : Finset ℕ) :
    carryBreakStep b ω S =
      if hne : S.Nonempty then
        let E := S.max' hne
        S.erase E ∪ (Finset.range b).image fun ι ↦ (ι + 1) * ω + (E - 1)
      else S := by
  unfold carryBreakStep
  rfl

/-- `Papers.arxiv_2303_06534.carryBreakStep` preserves nonemptiness when `1 ≤ b`. -/
theorem carryBreakStep_nonempty {b ω : ℕ} (hb : 1 ≤ b) {S : Finset ℕ} (hne : S.Nonempty) :
    (carryBreakStep b ω S).Nonempty := by
  rw [carryBreakStep_def, dite_eq_left hne]
  refine ⟨(0 + 1) * ω + (S.max' hne - 1), Finset.mem_union_right _ ?_⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hb, rfl⟩

private lemma carryBreakStep_disjoint {b ω : ℕ} (hω1 : 1 ≤ ω) {S : Finset ℕ} (hne : S.Nonempty)
    (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    Disjoint (S.erase (S.max' hne))
      ((Finset.range b).image fun ι ↦ (ι + 1) * ω + (S.max' hne - 1)) := by
  set E := S.max' hne
  have hE_mem : E ∈ S := Finset.max'_mem S hne
  have hE_ge : ω ≤ E := hω E hE_mem
  rw [Finset.disjoint_left]
  intro e heS heT
  obtain ⟨hne_E, he_mem⟩ := Finset.mem_erase.mp heS
  obtain ⟨ι, -, he_eq⟩ := Finset.mem_image.mp heT
  have hle : e ≤ E := Finset.le_max' S e he_mem
  have hgap := hsep (Finset.mem_coe.mpr he_mem) (Finset.mem_coe.mpr hE_mem) hne_E
  have h1 : 1 ≤ (ι + 1) * ω := Nat.mul_pos (Nat.succ_pos ι) hω1
  omega

/-- `Papers.arxiv_2303_06534.carryBreakStep` preserves the lower bound `ω ≤ e`. -/
theorem le_of_mem_carryBreakStep {b ω : ℕ} {S : Finset ℕ} (hω : ∀ e ∈ S, ω ≤ e)
    {e : ℕ} (he : e ∈ carryBreakStep b ω S) : ω ≤ e := by
  by_cases hne : S.Nonempty
  · rw [carryBreakStep_def, dite_eq_left hne] at he
    rcases Finset.mem_union.mp he with he_er | he_im
    · exact hω e (Finset.mem_of_mem_erase he_er)
    · obtain ⟨ι, -, rfl⟩ := Finset.mem_image.mp he_im
      calc ω = 1 * ω := (Nat.one_mul ω).symm
        _ ≤ (ι + 1) * ω := Nat.mul_le_mul_right ω (Nat.succ_pos ι)
        _ ≤ (ι + 1) * ω + (S.max' hne - 1) := Nat.le_add_right _ _
  · rw [carryBreakStep_def, dite_eq_right hne] at he
    exact hω e he

/-- `Papers.arxiv_2303_06534.carryBreakStep` preserves pairwise `≥ ω` exponent separation when
`1 ≤ ω`. -/
theorem pairwise_carryBreakStep {b ω : ℕ} (hω1 : 1 ≤ ω) {S : Finset ℕ}
    (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    Set.Pairwise (carryBreakStep b ω S : Set ℕ)
      (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) := by
  by_cases hne : S.Nonempty
  · rw [carryBreakStep_def, dite_eq_left hne]
    set E := S.max' hne
    have hE_mem : E ∈ S := Finset.max'_mem S hne
    have hE_ge : ω ≤ E := hω E hE_mem
    let f : ℕ → ℕ := fun ι ↦ (ι + 1) * ω + (E - 1)
    intro e₁ he₁ e₂ he₂ hne12
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1S | h1T <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2S | h2T
    · exact hsep (Finset.mem_coe.mpr (Finset.mem_of_mem_erase h1S))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_erase h2S)) hne12
    · obtain ⟨hne_E, h1_mem⟩ := Finset.mem_erase.mp h1S
      obtain ⟨ι, -, rfl⟩ := Finset.mem_image.mp h2T
      have hle : e₁ ≤ E := Finset.le_max' S e₁ h1_mem
      have hgap := hsep (Finset.mem_coe.mpr h1_mem) (Finset.mem_coe.mpr hE_mem) hne_E
      have h1ω : ω ≤ (ι + 1) * ω :=
        (Nat.one_mul ω).symm.trans_le (Nat.mul_le_mul_right ω (Nat.succ_pos ι))
      have hadd : e₁ + ω ≤ (ι + 1) * ω + (E - 1) := by
        have he₁_le : e₁ + ω ≤ E := by omega
        have hE_le : E ≤ ω + (E - 1) := by omega
        exact he₁_le.trans (hE_le.trans (Nat.add_le_add_right h1ω (E - 1)))
      exact le_natAbs_sub_of_add_le hadd
    · obtain ⟨ι, -, rfl⟩ := Finset.mem_image.mp h1T
      obtain ⟨hne_E, h2_mem⟩ := Finset.mem_erase.mp h2S
      have hle : e₂ ≤ E := Finset.le_max' S e₂ h2_mem
      have hgap := hsep (Finset.mem_coe.mpr h2_mem) (Finset.mem_coe.mpr hE_mem) hne_E
      have h1ω : ω ≤ (ι + 1) * ω :=
        (Nat.one_mul ω).symm.trans_le (Nat.mul_le_mul_right ω (Nat.succ_pos ι))
      have hadd : e₂ + ω ≤ (ι + 1) * ω + (E - 1) := by
        have he₂_le : e₂ + ω ≤ E := by omega
        have hE_le : E ≤ ω + (E - 1) := by omega
        exact he₂_le.trans (hE_le.trans (Nat.add_le_add_right h1ω (E - 1)))
      exact le_natAbs_sub_of_add_le_symm hadd
    · obtain ⟨ι₁, -, rfl⟩ := Finset.mem_image.mp h1T
      obtain ⟨ι₂, -, rfl⟩ := Finset.mem_image.mp h2T
      rcases lt_or_gt_of_ne (fun h ↦ hne12 (congrArg f h)) with hlt | hlt
      · have hle : f ι₁ + ω ≤ f ι₂ := by
          have hι : ι₁ + 2 ≤ ι₂ + 1 := by omega
          have hmul : (ι₁ + 2) * ω ≤ (ι₂ + 1) * ω := Nat.mul_le_mul_right ω hι
          have hadd : f ι₁ + ω = (ι₁ + 2) * ω + (E - 1) := by dsimp [f]; ring
          have heq2 : f ι₂ = (ι₂ + 1) * ω + (E - 1) := rfl
          omega
        exact le_natAbs_sub_of_add_le hle
      · have hle : f ι₂ + ω ≤ f ι₁ := by
          have hι : ι₂ + 2 ≤ ι₁ + 1 := by omega
          have hmul : (ι₂ + 2) * ω ≤ (ι₁ + 1) * ω := Nat.mul_le_mul_right ω hι
          have hadd : f ι₂ + ω = (ι₂ + 2) * ω + (E - 1) := by dsimp [f]; ring
          have heq1 : f ι₁ = (ι₁ + 1) * ω + (E - 1) := rfl
          omega
        exact le_natAbs_sub_of_add_le_symm hle
  · rw [carryBreakStep_def, dite_eq_right hne]
    exact hsep

/-- `Papers.arxiv_2303_06534.carryBreakStep` increases cardinality by `b - 1` when `1 ≤ b` and
`1 ≤ ω`. -/
theorem card_carryBreakStep {b ω : ℕ} (hb : 1 ≤ b) (hω1 : 1 ≤ ω) {S : Finset ℕ}
    (hne : S.Nonempty) (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    (carryBreakStep b ω S).card = S.card + (b - 1) := by
  rw [carryBreakStep_def, dite_eq_left hne]
  have hdisj := carryBreakStep_disjoint (b := b) hω1 hne hω hsep
  have hinj : Function.Injective (fun ι ↦ (ι + 1) * ω + (S.max' hne - 1)) := by
    intro ι₁ ι₂ h
    dsimp at h
    have h1 : (ι₁ + 1) * ω = (ι₂ + 1) * ω := by omega
    have h2 := Nat.eq_of_mul_eq_mul_right hω1 h1
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.max'_mem S hne),
    Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard : 1 ≤ S.card := hne.card_pos
  omega

/-- For `2 ≤ b` and any nonempty `S : Finset ℕ`, `Nat.log b (∑ e ∈ S, b ^ e) = S.max' hne`. -/
theorem log_sum_pow_eq_max' {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hne : S.Nonempty) :
    Nat.log b (∑ e ∈ S, b ^ e) = S.max' hne := by
  set E := S.max' hne
  set X := ∑ e ∈ S, b ^ e
  have hE_mem : E ∈ S := Finset.max'_mem S hne
  have h_lower : b ^ E ≤ X := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hE_mem
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos (by omega) E) h_lower
  have h_sub : S ⊆ Finset.range (E + 1) := fun e he ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S e he))
  have h_sum_le : X ≤ ∑ e ∈ Finset.range (E + 1), b ^ e :=
    Finset.sum_le_sum_of_subset h_sub
  have hgeom : (b - 1) * ∑ e ∈ Finset.range (E + 1), b ^ e = b ^ (E + 1) - 1 := by
    rw [Nat.mul_comm]
    exact geom_sum_mul_of_one_le (by omega : 1 ≤ b) (E + 1)
  have h_upper : X < b ^ (E + 1) := by
    have h1 : ∑ e ∈ Finset.range (E + 1), b ^ e ≤ b ^ (E + 1) - 1 := by
      have hmul : ∑ e ∈ Finset.range (E + 1), b ^ e ≤
          (b - 1) * ∑ e ∈ Finset.range (E + 1), b ^ e :=
        Nat.le_mul_of_pos_left _ (by omega : 0 < b - 1)
      exact hmul.trans_eq hgeom
    have hpow_pos : 1 ≤ b ^ (E + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨hb, hX_pos.ne'⟩)).mpr ⟨h_lower, h_upper⟩

/-- Exact value identity for one `Papers.arxiv_2303_06534.carryBreakStep` in terms of
`Nat.log b (∑ e ∈ S, b ^ e)`. -/
theorem sum_pow_carryBreakStep_eq {b ω : ℕ} (hb : 2 ≤ b) (hω1 : 1 ≤ ω) {S : Finset ℕ}
    (hne : S.Nonempty) (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    ∑ e ∈ carryBreakStep b ω S, b ^ e =
      (∑ e ∈ S, b ^ e) - b ^ (Nat.log b (∑ e ∈ S, b ^ e)) +
        ∑ ι ∈ Finset.range b, b ^ ((ι + 1) * ω + Nat.log b (∑ e ∈ S, b ^ e) - 1) := by
  rw [log_sum_pow_eq_max' hb hne, carryBreakStep_def, dite_eq_left hne]
  set E := S.max' hne
  have hE_mem : E ∈ S := Finset.max'_mem S hne
  have hE_pos : 1 ≤ E := hω1.trans (hω E hE_mem)
  have hdisj := carryBreakStep_disjoint (b := b) hω1 hne hω hsep
  have hinj : Function.Injective (fun ι ↦ (ι + 1) * ω + (E - 1)) := by
    intro ι₁ ι₂ h
    dsimp at h
    have h1 : (ι₁ + 1) * ω = (ι₂ + 1) * ω := by omega
    have h2 := Nat.eq_of_mul_eq_mul_right hω1 h1
    omega
  rw [Finset.sum_union hdisj, Finset.sum_image (fun ι₁ _ ι₂ _ h ↦ hinj h)]
  have herase : ∑ e ∈ S.erase E, b ^ e = (∑ e ∈ S, b ^ e) - b ^ E := by
    have hadd := Finset.add_sum_erase S (fun e ↦ b ^ e) hE_mem
    omega
  rw [herase]
  congr 1
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [Nat.add_sub_assoc hE_pos]

private lemma sum_range_pow_add_modEq (b ω E p : ℕ) (hp : b ^ ω ≡ 1 [MOD p]) :
    ∀ n : ℕ, ∑ ι ∈ Finset.range n, b ^ ((ι + 1) * ω + (E - 1)) ≡ n * b ^ (E - 1) [MOD p] := by
  intro n
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul n (b ^ (E - 1))]
    refine ih.add ?_
    rw [pow_add, mul_comm (n + 1) ω, pow_mul]
    simpa [one_pow, one_mul] using (hp.pow (n + 1)).mul_right (b ^ (E - 1))

/-- When `1 ≤ ω` and `b ^ ω ≡ 1 [MOD p]`, `Papers.arxiv_2303_06534.carryBreakStep` preserves
`∑ e ∈ S, b ^ e` modulo `p`. -/
theorem sum_pow_carryBreakStep_modEq {b ω p : ℕ} (hω1 : 1 ≤ ω) (hp : b ^ ω ≡ 1 [MOD p])
    {S : Finset ℕ} (hne : S.Nonempty) (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    ∑ e ∈ carryBreakStep b ω S, b ^ e ≡ ∑ e ∈ S, b ^ e [MOD p] := by
  rw [carryBreakStep_def, dite_eq_left hne]
  set E := S.max' hne
  have hE_mem : E ∈ S := Finset.max'_mem S hne
  have hE_pos : 1 ≤ E := hω1.trans (hω E hE_mem)
  have hdisj := carryBreakStep_disjoint (b := b) hω1 hne hω hsep
  have hinj : Function.Injective (fun ι ↦ (ι + 1) * ω + (E - 1)) := by
    intro ι₁ ι₂ h
    dsimp at h
    have h1 : (ι₁ + 1) * ω = (ι₂ + 1) * ω := by omega
    have h2 := Nat.eq_of_mul_eq_mul_right hω1 h1
    omega
  rw [Finset.sum_union hdisj, Finset.sum_image (fun ι₁ _ ι₂ _ h ↦ hinj h)]
  have hsum_T : ∑ ι ∈ Finset.range b, b ^ ((ι + 1) * ω + (E - 1)) ≡ b ^ E [MOD p] := by
    have hterm := sum_range_pow_add_modEq b ω E p hp b
    have hpowE : b * b ^ (E - 1) = b ^ E := by
      calc b * b ^ (E - 1) = b ^ (E - 1 + 1) := by rw [Nat.pow_succ']
        _ = b ^ E := by rw [Nat.sub_add_cancel hE_pos]
    rwa [hpowE] at hterm
  have hS_eq : ∑ e ∈ S.erase E, b ^ e + b ^ E = ∑ e ∈ S, b ^ e := by
    rw [Nat.add_comm]
    exact Finset.add_sum_erase S (fun e ↦ b ^ e) hE_mem
  have hmod := (Nat.ModEq.refl (∑ e ∈ S.erase E, b ^ e)).add hsum_T
  rwa [hS_eq] at hmod

/-! ### 4. Existence Proposition -/

private lemma iterate_carryBreakStep_spec {b ω p : ℕ} (hb : 2 ≤ b) (hω1 : 1 ≤ ω)
    (hp : b ^ ω ≡ 1 [MOD p]) {S₀ : Finset ℕ} (hne₀ : S₀.Nonempty) (hω₀ : ∀ e ∈ S₀, ω ≤ e)
    (hsep₀ : Set.Pairwise (S₀ : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂))) :
    ∀ g : ℕ,
      let S := (carryBreakStep b ω)^[g] S₀
      S.Nonempty ∧
      (∀ e ∈ S, ω ≤ e) ∧
      Set.Pairwise (S : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) ∧
      S.card = S₀.card + g * (b - 1) ∧
      ∑ e ∈ S, b ^ e ≡ ∑ e ∈ S₀, b ^ e [MOD p] := by
  intro g
  induction g with
  | zero =>
    simp only [Function.iterate_zero_apply, zero_mul, add_zero, true_and]
    exact ⟨hne₀, hω₀, hsep₀, Nat.ModEq.rfl⟩
  | succ g ih =>
    obtain ⟨ih_ne, ih_ω, ih_sep, ih_card, ih_mod⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨carryBreakStep_nonempty (by omega) ih_ne,
      fun _ he ↦ le_of_mem_carryBreakStep ih_ω he,
      pairwise_carryBreakStep hω1 ih_ω ih_sep, ?_, ?_⟩
    · rw [card_carryBreakStep (by omega) hω1 ih_ne ih_ω ih_sep, ih_card, Nat.succ_mul]
      ring
    · exact (sum_pow_carryBreakStep_modEq hω1 hp ih_ne ih_ω ih_sep).trans ih_mod

private lemma final_blocks_spec {b ω p h : ℕ} (hb : 2 ≤ b) (hω1 : 1 ≤ ω)
    (S_g P : Finset ℕ) (hSg_ne : S_g.Nonempty)
    (hSg_ω : ∀ e ∈ S_g, ω ≤ e)
    (hSg_sep : Set.Pairwise (S_g : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)))
    (hP_ω : ∀ e ∈ P, ω ≤ e)
    (hP_sep : Set.Pairwise (P : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)))
    (hτp_mod : ∑ e ∈ P, b ^ e ≡ p [MOD p]) :
    ∃ S_final : Finset ℕ,
      S_final.card = S_g.card + h * P.card ∧
      (∀ e ∈ S_final, ω ≤ e) ∧
      Set.Pairwise (S_final : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) ∧
      0 < ∑ e ∈ S_final, b ^ e ∧
      ∑ e ∈ S_final, b ^ e ≡ ∑ e ∈ S_g, b ^ e [MOD p] := by
  set x_g : ℕ := ∑ e ∈ S_g, b ^ e
  set τp : ℕ := ∑ e ∈ P, b ^ e
  have hτp_dvd : τp ≡ 0 [MOD p] := hτp_mod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  set α : ℕ := x_g + 1
  set β : ℕ := τp + 1
  have hxg_lt_bαω : x_g < b ^ (α * ω) := by
    have h1 : x_g < 2 ^ α := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have h2 : α ≤ α * ω := Nat.le_mul_of_pos_right α hω1
    calc x_g < 2 ^ α := h1
      _ ≤ 2 ^ (α * ω) := Nat.pow_le_pow_right (by decide) h2
      _ ≤ b ^ (α * ω) := Nat.pow_le_pow_left hb _
  have hτp_lt_bβω : τp < b ^ (β * ω) := by
    have h1 : τp < 2 ^ β := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have h2 : β ≤ β * ω := Nat.le_mul_of_pos_right β hω1
    calc τp < 2 ^ β := h1
      _ ≤ 2 ^ (β * ω) := Nat.pow_le_pow_right (by decide) h2
      _ ≤ b ^ (β * ω) := Nat.pow_le_pow_left hb _
  let block : ℕ → Finset ℕ := fun ι ↦ P.image (· + (ι * β + α) * ω)
  let S_final : Finset ℕ := S_g ∪ (Finset.range h).biUnion block
  have hSg_lt_αω : ∀ e ∈ S_g, e < α * ω := by
    intro e he
    have hpow_le : b ^ e ≤ x_g := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp (hpow_le.trans_lt hxg_lt_bαω)
  have hP_lt_βω : ∀ e ∈ P, e < β * ω := by
    intro e he
    have hpow_le : b ^ e ≤ τp := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp (hpow_le.trans_lt hτp_lt_bβω)
  have hSg_block_sep : ∀ e₁ ∈ S_g, ∀ ι e₂, e₂ ∈ block ι → e₁ + ω ≤ e₂ := by
    intro e₁ he₁ ι e₂ he₂
    obtain ⟨ep, hep, rfl⟩ := Finset.mem_image.mp he₂
    have h1 : e₁ < α * ω := hSg_lt_αω e₁ he₁
    have h2 : ω ≤ ep := hP_ω ep hep
    have h3 : α * ω ≤ (ι * β + α) * ω := Nat.mul_le_mul_right ω (Nat.le_add_left α (ι * β))
    omega
  have hblock_block_sep : ∀ {ι₁ ι₂}, ι₁ < ι₂ →
      ∀ e₁ ∈ block ι₁, ∀ e₂ ∈ block ι₂, e₁ + ω ≤ e₂ := by
    intro ι₁ ι₂ hι e₁ he₁ e₂ he₂
    obtain ⟨ep₁, hep₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨ep₂, hep₂, rfl⟩ := Finset.mem_image.mp he₂
    have h1 : ep₁ < β * ω := hP_lt_βω ep₁ hep₁
    have h2 : ω ≤ ep₂ := hP_ω ep₂ hep₂
    have h3 : (ι₁ + 1) * β + α ≤ ι₂ * β + α :=
      Nat.add_le_add_right (Nat.mul_le_mul_right β hι) α
    have h4 : ((ι₁ + 1) * β + α) * ω ≤ (ι₂ * β + α) * ω := Nat.mul_le_mul_right ω h3
    have h5 : (ι₁ * β + α) * ω + β * ω = ((ι₁ + 1) * β + α) * ω := by ring
    omega
  have hdisj_Sg_bi : Disjoint S_g ((Finset.range h).biUnion block) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨ι, -, he₂'⟩ := Finset.mem_biUnion.mp he₂
    have := hSg_block_sep e he₁ ι e he₂'
    omega
  have hdisj_blocks :
      Set.Pairwise (Finset.range h : Set ℕ) (fun ι₁ ι₂ ↦ Disjoint (block ι₁) (block ι₂)) := by
    intro ι₁ _ ι₂ _ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hblock_block_sep hlt e he₁ e he₂; omega
    · have := hblock_block_sep hlt e he₂ e he₁; omega
  refine ⟨S_final, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_Sg_bi, Finset.card_biUnion hdisj_blocks]
    have hcard_bl : ∀ ι ∈ Finset.range h, (block ι).card = P.card := fun ι _ ↦
      Finset.card_image_of_injective _ (add_left_injective _)
    rw [Finset.sum_congr rfl hcard_bl, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro e he
    rcases Finset.mem_union.mp he with he_g | he_bi
    · exact hSg_ω e he_g
    · obtain ⟨ι, -, he_bl⟩ := Finset.mem_biUnion.mp he_bi
      obtain ⟨ep, hep, rfl⟩ := Finset.mem_image.mp he_bl
      exact (hP_ω ep hep).trans (Nat.le_add_right _ _)
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1g | h1b <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2g | h2b
    · exact hSg_sep (Finset.mem_coe.mpr h1g) (Finset.mem_coe.mpr h2g) hne
    · obtain ⟨ι, -, h2bl⟩ := Finset.mem_biUnion.mp h2b
      exact le_natAbs_sub_of_add_le (hSg_block_sep e₁ h1g ι e₂ h2bl)
    · obtain ⟨ι, -, h1bl⟩ := Finset.mem_biUnion.mp h1b
      exact le_natAbs_sub_of_add_le_symm (hSg_block_sep e₂ h2g ι e₁ h1bl)
    · obtain ⟨ι₁, -, h1bl⟩ := Finset.mem_biUnion.mp h1b
      obtain ⟨ι₂, -, h2bl⟩ := Finset.mem_biUnion.mp h2b
      rcases lt_trichotomy ι₁ ι₂ with hlt | rfl | hlt
      · exact le_natAbs_sub_of_add_le (hblock_block_sep hlt e₁ h1bl e₂ h2bl)
      · obtain ⟨ep₁, hep₁, rfl⟩ := Finset.mem_image.mp h1bl
        obtain ⟨ep₂, hep₂, rfl⟩ := Finset.mem_image.mp h2bl
        have hne_ep : ep₁ ≠ ep₂ := fun heq ↦ hne (by rw [heq])
        have hgap := hP_sep (Finset.mem_coe.mpr hep₁) (Finset.mem_coe.mpr hep₂) hne_ep
        have hdiff : ((ep₁ + (ι₁ * β + α) * ω : ℕ) : ℤ) -
            ((ep₂ + (ι₁ * β + α) * ω : ℕ) : ℤ) = (ep₁ : ℤ) - (ep₂ : ℤ) := by push_cast; ring
        rwa [hdiff]
      · exact le_natAbs_sub_of_add_le_symm (hblock_block_sep hlt e₂ h2bl e₁ h1bl)
  · obtain ⟨e, he⟩ := hSg_ne
    have hpow_pos : 0 < b ^ e := pow_pos (by omega) e
    exact lt_of_lt_of_le hpow_pos
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_union_left _ he))
  · have hsum_bi : ∑ e ∈ (Finset.range h).biUnion block, b ^ e =
        ∑ ι ∈ Finset.range h, τp * b ^ ((ι * β + α) * ω) := by
      rw [Finset.sum_biUnion hdisj_blocks]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [Finset.sum_image (fun e₁ _ e₂ _ h ↦ add_left_injective _ h)]
      simp_rw [pow_add]
      rw [← Finset.sum_mul]
    have hx_eq : ∑ e ∈ S_final, b ^ e =
        x_g + ∑ ι ∈ Finset.range h, τp * b ^ ((ι * β + α) * ω) := by
      dsimp [S_final, x_g]
      rw [Finset.sum_union hdisj_Sg_bi, hsum_bi]
    have hsum_mod0 : ∑ ι ∈ Finset.range h, τp * b ^ ((ι * β + α) * ω) ≡ 0 [MOD p] := by
      clear hdisj_Sg_bi hdisj_blocks hsum_bi hx_eq
      induction h with
      | zero => simp; rfl
      | succ h ihh =>
        rw [Finset.sum_range_succ]
        simpa using ihh.add (hτp_dvd.mul_right (b ^ ((h * β + α) * ω)))
    rw [hx_eq]
    simpa using (Nat.ModEq.refl x_g).add hsum_mod0

private lemma exists_prime_split_of_gcd_eq {b m r A B : ℕ}
    (hb : 2 ≤ b) (hm : 0 < m) (hr : 0 < r) (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB_cop : Nat.Coprime B A) :
    ∃ p k xTilde g h : ℕ,
      p.Prime ∧ p = A * k + B ∧ b < p ∧
      1 ≤ xTilde ∧ m * xTilde + r ≡ 0 [MOD p] ∧
      k = (Nat.digits b xTilde).sum + g * (b - 1) + h * (Nat.digits b p).sum := by
  obtain ⟨k₀, -, hk₀_bound⟩ := exists_threshold_clog_bound hb hA hB
  obtain ⟨p, hp_gt, hp_prime, k, -, hp_eq⟩ :=
    Nat.exists_prime_gt_and_exists_add_mul hA hAB_cop (B + A * max k₀ (max b (max m r)))
  have hp_add : p = A * k + B := by rw [hp_eq, Nat.add_comm, Nat.mul_comm]
  have hk_ge_max : max k₀ (max b (max m r)) < k := by
    have hmul : A * max k₀ (max b (max m r)) < A * k := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hk_ge_k₀ : k₀ ≤ k := (le_max_left _ _).trans hk_ge_max.le
  have h1 : k ≤ A * k := Nat.le_mul_of_pos_left k hA
  have hp_gt_b : b < p := by
    have hb_le : b ≤ max k₀ (max b (max m r)) := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hp_gt_m : m < p := by
    have hm_le : m ≤ max k₀ (max b (max m r)) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    omega
  have hp_gt_r : r < p := by
    have hr_le : r ≤ max k₀ (max b (max m r)) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    omega
  have hmp_cop : Nat.Coprime m p :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hp_gt_m)).symm
  let xMin : ℤ := Int.minLinearCongruenceSol (p : ℤ) (m : ℤ) (r : ℤ) 0
  have hp_zpos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_prime.pos
  have hgcd_z : Int.gcd (m : ℤ) (p : ℤ) = 1 := by simpa [Int.gcd] using hmp_cop
  have hxMin_nonneg : 0 ≤ xMin := Int.minLinearCongruenceSol_nonneg _ _ _ _
  have hxMin_lt : xMin < (p : ℤ) := Int.minLinearCongruenceSol_lt hp_zpos _ _ _
  have hxMin_sol : ((m : ℤ) * xMin + (r : ℤ)) % (p : ℤ) = 0 % (p : ℤ) :=
    Int.linear_emod_minLinearCongruenceSol_of_gcd_eq_one hp_zpos hgcd_z _ _
  have hxMin_ne0 : xMin ≠ 0 := by
    intro hx0
    rw [hx0, mul_zero, zero_add, Int.zero_emod] at hxMin_sol
    have hpr : p ∣ r := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero hxMin_sol)
    exact Nat.not_dvd_of_pos_of_lt hr hp_gt_r hpr
  let xTilde : ℕ := xMin.natAbs
  have hxTilde_cast : (xTilde : ℤ) = xMin := Int.natAbs_of_nonneg hxMin_nonneg
  have hxTilde_pos : 1 ≤ xTilde := by omega
  have hxTilde_lt : xTilde < p := by omega
  have hxTilde_mod : m * xTilde + r ≡ 0 [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    simpa [Nat.ModEq, Int.ModEq, hxTilde_cast] using hxMin_sol
  have hs_xTilde_le : (Nat.digits b xTilde).sum ≤ (b - 1) * Nat.clog b p :=
    sum_digits_le_mul_clog_of_one_le hb hxTilde_pos hxTilde_lt.le (by omega)
  have hs_p_le : (Nat.digits b p).sum ≤ (b - 1) * Nat.clog b p :=
    sum_digits_le_mul_clog_of_one_le hb (by omega) le_rfl (by omega)
  have hk_clog := hk₀_bound k hk_ge_k₀
  rw [← hp_add] at hk_clog
  have hs_p_pos : 1 ≤ (Nat.digits b p).sum := sum_digits_pos hp_prime.pos
  have hk_frob : (Nat.digits b xTilde).sum + (b - 2) * ((Nat.digits b p).sum - 1) ≤ k := by
    have hmul : (b - 2) * ((Nat.digits b p).sum - 1) ≤ (b - 2) * ((b - 1) * Nat.clog b p - 1) :=
      Nat.mul_le_mul_left (b - 2) (Nat.sub_le_sub_right hs_p_le 1)
    omega
  have hcop_b1_sp : Nat.Coprime (b - 1) (Nat.digits b p).sum := by
    set e := Nat.gcd (b - 1) (Nat.digits b p).sum
    have he_b1 : e ∣ b - 1 := Nat.gcd_dvd_left _ _
    have he_sp : e ∣ (Nat.digits b p).sum := Nat.gcd_dvd_right _ _
    have he_p : e ∣ p := (dvd_iff_dvd_sum_digits_of_dvd_sub_one he_b1).mpr he_sp
    rcases (Nat.dvd_prime hp_prime).mp he_p with he1 | hep
    · exact he1
    · exfalso
      have he_le : e ≤ b - 1 := Nat.le_of_dvd (by omega) he_b1
      omega
  have hle_frob : ((b - 1) - 1) * ((Nat.digits b p).sum - 1) ≤ k - (Nat.digits b xTilde).sum := by
    rw [show (b - 1) - 1 = b - 2 by omega]
    omega
  obtain ⟨g, h, hk_split_sub⟩ := exists_add_mul_eq_of_coprime hcop_b1_sp hle_frob
  have hk_split : k = (Nat.digits b xTilde).sum + g * (b - 1) + h * (Nat.digits b p).sum := by
    omega
  exact ⟨p, k, xTilde, g, h, hp_prime, hp_add, hp_gt_b, hxTilde_pos, hxTilde_mod, hk_split⟩

/-- If `d = gcd(s_b(m), s_b(r), b - 1)` satisfies `gcd(s_b(m), s_b(r)) = d`, then
`arithProgPos m r` contains at least one `b`-Niven number. -/
theorem exists_isNiven_in_arithProgPos_of_gcd_eq {b m r : ℕ}
    (hb : 2 ≤ b) (hm : 0 < m) (hr : 0 < r)
    (hd : Nat.gcd (Nat.digits b m).sum (Nat.digits b r).sum =
      Nat.gcd (Nat.digits b m).sum (Nat.gcd (Nat.digits b r).sum (b - 1))) :
    ∃ n ∈ arithProgPos m r, IsNiven b n := by
  set sm := (Nat.digits b m).sum
  set sr := (Nat.digits b r).sum
  set d := Nat.gcd sm (Nat.gcd sr (b - 1))
  have hsm_pos : 0 < sm := sum_digits_pos hm
  have hsr_pos : 0 < sr := sum_digits_pos hr
  have hd_eq : Nat.gcd sm sr = d := hd
  have hd_pos : 0 < d := hd_eq ▸ Nat.gcd_pos_of_pos_left sr hsm_pos
  have hd_sm : d ∣ sm := hd_eq ▸ Nat.gcd_dvd_left sm sr
  have hd_sr : d ∣ sr := hd_eq ▸ Nat.gcd_dvd_right sm sr
  have hd_b1 : d ∣ b - 1 := (Nat.gcd_dvd_right sm (Nat.gcd sr (b - 1))).trans
    (Nat.gcd_dvd_right sr (b - 1))
  have hd_le_b1 : d ≤ b - 1 := Nat.le_of_dvd (by omega) hd_b1
  set A := sm / d
  set B := sr / d
  have hAd : d * A = sm := Nat.mul_div_cancel' hd_sm
  have hBd : d * B = sr := Nat.mul_div_cancel' hd_sr
  have hA : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd hsm_pos hd_sm) hd_pos
  have hB : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd hsr_pos hd_sr) hd_pos
  have hAB_cop : Nat.Coprime B A := by
    have hmul : d * Nat.gcd B A = d * 1 := by
      calc d * Nat.gcd B A = Nat.gcd (d * B) (d * A) := (Nat.gcd_mul_left d B A).symm
        _ = Nat.gcd sr sm := by rw [hBd, hAd]
        _ = Nat.gcd sm sr := Nat.gcd_comm sr sm
        _ = d * 1 := by rw [hd_eq, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  obtain ⟨p, k, xTilde, g, h, hp_prime, hp_add, hp_gt_b,
    hxTilde_pos, hxTilde_mod, hk_split⟩ :=
    exists_prime_split_of_gcd_eq hb hm hr hA hB hAB_cop
  have hbp_cop : Nat.Coprime b p :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp_gt_b)).symm
  have hdp_cop : Nat.Coprime d p :=
    (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos (by omega))).symm
  let ω : ℕ := (max m r + 1) * (p - 1)
  have hω1 : 1 ≤ ω := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hmax_lt_bω : max m r < b ^ ω := by
    have h1 : max m r < 2 ^ (max m r + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have h2 : max m r + 1 ≤ ω := Nat.le_mul_of_pos_right _ (by omega : 0 < p - 1)
    calc max m r < 2 ^ (max m r + 1) := h1
      _ ≤ 2 ^ ω := Nat.pow_le_pow_right (by decide) h2
      _ ≤ b ^ ω := Nat.pow_le_pow_left hb ω
  have hm_lt_bω : m < b ^ ω := (le_max_left m r).trans_lt hmax_lt_bω
  have hr_lt_bω : r < b ^ ω := (le_max_right m r).trans_lt hmax_lt_bω
  have hbω_mod : b ^ ω ≡ 1 [MOD p] := by
    have hflt : b ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp_prime hbp_cop
    dsimp [ω]
    rw [mul_comm, pow_mul]
    simpa [one_pow] using hflt.pow (max m r + 1)
  let S₀ : Finset ℕ := radixSpreadExps b ω xTilde
  have hS₀_card : S₀.card = (Nat.digits b xTilde).sum := card_radixSpreadExps hω1
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (hS₀_card ▸ sum_digits_pos hxTilde_pos)
  have hS₀_ω : ∀ e ∈ S₀, ω ≤ e := fun _ he ↦ le_of_mem_radixSpreadExps he
  have hS₀_sep : Set.Pairwise (S₀ : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) :=
    pairwise_radixSpreadExps hω1
  have hx₀_mod : ∑ e ∈ S₀, b ^ e ≡ xTilde [MOD p] := radixSpread_modEq hω1 hbω_mod
  let S_g : Finset ℕ := (carryBreakStep b ω)^[g] S₀
  obtain ⟨hSg_ne, hSg_ω, hSg_sep, hSg_card, hSg_mod⟩ :=
    iterate_carryBreakStep_spec hb hω1 hbω_mod hS₀_ne hS₀_ω hS₀_sep g
  have hxg_mod : ∑ e ∈ S_g, b ^ e ≡ xTilde [MOD p] := hSg_mod.trans hx₀_mod
  let P : Finset ℕ := radixSpreadExps b ω p
  have hP_card : P.card = (Nat.digits b p).sum := card_radixSpreadExps hω1
  have hP_ω : ∀ e ∈ P, ω ≤ e := fun _ he ↦ le_of_mem_radixSpreadExps he
  have hP_sep : Set.Pairwise (P : Set ℕ) (fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) :=
    pairwise_radixSpreadExps hω1
  have hτp_mod : ∑ e ∈ P, b ^ e ≡ p [MOD p] := radixSpread_modEq hω1 hbω_mod
  obtain ⟨S_final, hSfinal_card', hSfinal_ω, hSfinal_sep, hx_pos, hx_mod_g⟩ :=
    final_blocks_spec (h := h) hb hω1 S_g P hSg_ne hSg_ω hSg_sep hP_ω hP_sep hτp_mod
  have hSfinal_card : S_final.card = k := by
    rw [hSfinal_card', hSg_card, hS₀_card, hP_card, hk_split]
  let x : ℕ := ∑ e ∈ S_final, b ^ e
  have hx_mod : x ≡ xTilde [MOD p] := hx_mod_g.trans hxg_mod
  refine ⟨m * x + r, mem_arithProgPos_iff.mpr ⟨x, hx_pos, rfl⟩,
    isNiven_iff.mpr ⟨hb, Nat.add_pos_right (m * x) hr, ?_⟩⟩
  have hsum_mxr : (Nat.digits b (m * x + r)).sum = d * p := by
    have hrew : m * x + r = r + ∑ e ∈ S_final, m * b ^ e := by
      rw [Nat.add_comm, ← Finset.mul_sum]
    rw [hrew, sum_digits_add_sum_mul_pow hb hr_lt_bω hm_lt_bω S_final hSfinal_ω hSfinal_sep,
      hSfinal_card]
    calc sr + k * sm = d * B + k * (d * A) := by rw [hBd, hAd]
      _ = d * (A * k + B) := by ring
      _ = d * p := by rw [hp_add]
  rw [hsum_mxr]
  have hp_dvd : p ∣ m * x + r := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((Nat.ModEq.refl m).mul hx_mod |>.add (Nat.ModEq.refl r)).trans hxTilde_mod
  have hd_dvd : d ∣ m * x + r :=
    (dvd_iff_dvd_sum_digits_of_dvd_sub_one hd_b1).mpr ⟨p, hsum_mxr⟩
  exact hdp_cop.mul_dvd_of_dvd_of_dvd hd_dvd hp_dvd

end Papers.arxiv_2303_06534

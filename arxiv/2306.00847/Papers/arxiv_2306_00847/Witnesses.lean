module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.Counterparts
public import Papers.arxiv_2306_00847.ExactMain
public import Papers.arxiv_2306_00847.LocalUbiquityDivergence
public import Papers.arxiv_2306_00847.MainTheorems
public import Papers.arxiv_2306_00847.TransferenceAndWeyl
public import Papers.arxiv_2306_00847.UbiquityAndMain

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for `arXiv:2306.00847v2`

This module constructs explicit, unconditional witnesses certifying joint satisfiability of the
hypotheses of the main results in Taehyeong Kim, *On a Kurzweil type theorem via ubiquity*
(`arXiv:2306.00847v2`):

* `witness_counterpart_summable_counterGamma`: constructs an explicit `2 × 1` lacunary matrix
  with maximal transpose rank `3`, uniform homogeneous transpose exponent `\hat{w}({}^t A) ≥ 4 > 2`,
  a best approximation sequence `y` with `∑ γ_k < ∞`, singular transpose `{}^t A`, and full
  Lebesgue measure `volume (badApproxSet A) = 1` (witnessing Theorem 1.6 and Remark 1.7).
* `witness_joint_kurzweil_theorems`: instantiates `A = √2 • I₂` and `ψ(r) = r⁻¹` to jointly
  satisfy the hypotheses and conclusions of Theorems 1.1, 1.3, 1.4, 1.5, 3.2, 3.5, and 4.1.
-/

public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

/-! ### Lacunary `2 × 1` Matrix Witness for Theorem 1.6 and Remark 1.7 -/

private def lacExp (k : ℕ) : ℕ := 2 * 10 ^ k

private lemma lacExp_zero : lacExp 0 = 2 := by simp [lacExp]

private lemma lacExp_succ (k : ℕ) : lacExp (k + 1) = 10 * lacExp k := by
  dsimp [lacExp]; rw [pow_succ']; ring

private lemma two_le_lacExp (k : ℕ) : 2 ≤ lacExp k := by
  dsimp [lacExp]
  have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
  omega

private lemma two_mul_le_lacExp (k : ℕ) : 2 * k ≤ lacExp k := by
  induction k with
  | zero => simp [lacExp]
  | succ k ih => have h2 := two_le_lacExp k; rw [lacExp_succ]; omega

private lemma lacExp_add_ge (n r : ℕ) : lacExp n + r ≤ lacExp (n + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 := two_le_lacExp (n + r)
    have hstep : lacExp (n + (r + 1)) = 10 * lacExp (n + r) := by
      rw [← Nat.add_assoc, lacExp_succ]
    omega

private noncomputable def lacTerm (k : ℕ) : ℝ := ((2 : ℝ) ^ lacExp k)⁻¹

private lemma lacTerm_pos (k : ℕ) : 0 < lacTerm k := by dsimp [lacTerm]; positivity

private lemma lacTerm_le_half_pow (k : ℕ) : lacTerm k ≤ (1 / 2 : ℝ) ^ k := by
  have hk : k ≤ lacExp k := by have := two_mul_le_lacExp k; omega
  dsimp [lacTerm]; rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hk)

private lemma summable_lacTerm : Summable lacTerm :=
  Summable.of_nonneg_of_le (fun k ↦ (lacTerm_pos k).le) lacTerm_le_half_pow
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma summable_lacSeq (n : ℕ) : Summable (fun r : ℕ ↦ lacTerm (n + 2 * r)) :=
  summable_lacTerm.comp_injective fun _ _ h ↦ by omega

private noncomputable def lacSeq (n : ℕ) : ℝ := ∑' r : ℕ, lacTerm (n + 2 * r)

private lemma lacSeq_nonneg (n : ℕ) : 0 ≤ lacSeq n := tsum_nonneg fun _ ↦ (lacTerm_pos _).le

private noncomputable def lacAlpha : ℝ := lacSeq 0

private noncomputable def lacBeta : ℝ := lacSeq 1

private noncomputable def lacMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![lacAlpha], ![lacBeta]]

private lemma lacTerm_add_le (n r : ℕ) : lacTerm (n + r) ≤ (1 / 2 : ℝ) ^ r * lacTerm n := by
  dsimp [lacTerm]
  have hle : (2 : ℝ) ^ (lacExp n + r) ≤ (2 : ℝ) ^ lacExp (n + r) :=
    pow_le_pow_right₀ one_le_two (lacExp_add_ge n r)
  calc ((2 : ℝ) ^ lacExp (n + r))⁻¹
      ≤ ((2 : ℝ) ^ (lacExp n + r))⁻¹ := inv_anti₀ (by positivity) hle
    _ = (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ lacExp n)⁻¹ := by
        rw [pow_add, mul_inv, mul_comm, one_div, inv_pow]

private lemma lacSeq_le_two_mul (n : ℕ) : lacSeq n ≤ 2 * lacTerm n := by
  have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r * lacTerm n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hpt : ∀ r : ℕ, lacTerm (n + 2 * r) ≤ (1 / 2 : ℝ) ^ r * lacTerm n := fun r ↦
    (lacTerm_add_le n (2 * r)).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : r ≤ 2 * r))
        (lacTerm_pos _).le)
  calc lacSeq n ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ r * lacTerm n :=
    (summable_lacSeq n).tsum_le_tsum hpt hgeom
    _ = (∑' r : ℕ, (1 / 2 : ℝ) ^ r) * lacTerm n := tsum_mul_right
    _ = 2 * lacTerm n := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma lacSeq_split (n J : ℕ) :
    lacSeq n = (∑ r ∈ Finset.range J, lacTerm (n + 2 * r)) + lacSeq (n + 2 * J) := by
  rw [lacSeq, ← (summable_lacSeq n).sum_add_tsum_nat_add J]
  congr 1; exact tsum_congr fun r ↦ by ring_nf

private lemma pow_lacExp_mul_lacTerm_of_le {a b : ℕ} (hab : b ≤ a) :
    (2 : ℝ) ^ lacExp a * lacTerm b = (2 : ℝ) ^ (lacExp a - lacExp b) := by
  have hexp_le : lacExp b ≤ lacExp a := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (Nat.le_add_right _ _).trans (lacExp_add_ge b d)
  dsimp [lacTerm]
  have hsplit : (2 : ℝ) ^ lacExp a = (2 : ℝ) ^ (lacExp a - lacExp b) * (2 : ℝ) ^ lacExp b := by
    rw [← pow_add, Nat.sub_add_cancel hexp_le]
  rw [hsplit, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma abs_linear_tail_le (c₀ c₁ : ℤ) (M : ℕ) (hM : c₀.natAbs + c₁.natAbs ≤ M)
    {tA tB bound : ℝ} (htA0 : 0 ≤ tA) (htB0 : 0 ≤ tB)
    (htA : tA ≤ 2 * bound) (htB : tB ≤ 2 * bound) :
    |(c₀ : ℝ) * tA + (c₁ : ℝ) * tB| ≤ 2 * (M : ℝ) * bound := by
  have hb0 : 0 ≤ bound := by linarith
  have hc_sum : |(c₀ : ℝ)| + |(c₁ : ℝ)| ≤ (M : ℝ) := by
    have hcast : ((c₀.natAbs + c₁.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    simpa [Int.cast_abs] using hcast
  calc |(c₀ : ℝ) * tA + (c₁ : ℝ) * tB|
      ≤ |(c₀ : ℝ) * tA| + |(c₁ : ℝ) * tB| := abs_add_le _ _
    _ = |(c₀ : ℝ)| * tA + |(c₁ : ℝ)| * tB := by
        rw [abs_mul, abs_mul, abs_of_nonneg htA0, abs_of_nonneg htB0]
    _ ≤ |(c₀ : ℝ)| * (2 * bound) + |(c₁ : ℝ)| * (2 * bound) := by gcongr
    _ ≤ 2 * (M : ℝ) * bound := by nlinarith

private lemma hasMaximalTransposeRank_lacMatrix : HasMaximalTransposeRank lacMatrix := by
  intro c d hrel
  have h0 : (c 0 : ℝ) * lacAlpha + (c 1 : ℝ) * lacBeta + (d 0 : ℝ) = 0 := by
    simpa [lacMatrix, Fin.sum_univ_two] using hrel 0
  suffices hc : c = 0 by
    refine ⟨hc, funext fun j ↦ ?_⟩
    fin_cases j
    simp only [hc, Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    exact h0
  by_contra hc_ne
  let M : ℕ := (c 0).natAbs + (c 1).natAbs + 1
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (4 * (M : ℝ)) one_lt_two
  let k : ℕ := if c 0 ≠ 0 then 2 * (k₀ + 1) else 2 * k₀ + 1
  have hk_ge : 2 * k₀ + 1 ≤ k := by dsimp [k]; split_ifs <;> omega
  have h1_le_k : 1 ≤ k := by omega
  have hk_sub_ge : 2 * k₀ ≤ k - 1 := by omega
  have h_nine_ge : k₀ + 1 ≤ 9 * lacExp (k - 1) := by
    have h1 : 2 * (k - 1) ≤ lacExp (k - 1) := two_mul_le_lacExp (k - 1)
    have h2 := two_le_lacExp (k - 1)
    omega
  have h4M_lt : 4 * (M : ℝ) < (2 : ℝ) ^ (9 * lacExp (k - 1)) :=
    hk₀.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_of_succ_le h_nine_ge))
  obtain ⟨N_pref, c_sel, T_tail, hc_sel_ne, hc_sel_le, h_decomp, hT_bound⟩ :
      ∃ (N_pref : ℤ) (c_sel : ℤ) (T_tail : ℝ),
        c_sel ≠ 0 ∧ (c_sel.natAbs : ℝ) ≤ (M : ℝ) ∧
        (2 : ℝ) ^ lacExp (k - 1) * ((c 0 : ℝ) * lacAlpha + (c 1 : ℝ) * lacBeta + (d 0 : ℝ)) =
          (N_pref : ℝ) + (c_sel : ℝ) * ((2 : ℝ) ^ lacExp (k - 1) * lacTerm k) +
            (2 : ℝ) ^ lacExp (k - 1) * T_tail ∧
        |T_tail| ≤ 2 * (M : ℝ) * lacTerm (k + 1) := by
    by_cases hc0 : c 0 ≠ 0
    · have hk_eq : k = 2 * (k₀ + 1) := ite_eq_left_iff.mpr fun h ↦ absurd hc0 h
      have hk_sub : k - 1 = 2 * k₀ + 1 := by omega
      have hk_add : k + 1 = 2 * (k₀ + 1) + 1 := by omega
      refine ⟨c 0 * (∑ r ∈ Finset.range (k₀ + 1), (2 : ℤ) ^ (lacExp (k - 1) - lacExp (2 * r))) +
          c 1 * (∑ r ∈ Finset.range (k₀ + 1), (2 : ℤ) ^ (lacExp (k - 1) - lacExp (2 * r + 1))) +
          d 0 * (2 : ℤ) ^ lacExp (k - 1),
        c 0, (c 0 : ℝ) * lacSeq (2 * (k₀ + 2)) + (c 1 : ℝ) * lacSeq (1 + 2 * (k₀ + 1)),
        hc0, by exact_mod_cast (by omega : (c 0).natAbs ≤ M), ?_, ?_⟩
      · have hA_sp := lacSeq_split 0 (k₀ + 2)
        rw [Finset.sum_range_succ, zero_add, ← hk_eq] at hA_sp
        have hsumA : (2 : ℝ) ^ lacExp (k - 1) * ∑ r ∈ Finset.range (k₀ + 1), lacTerm (2 * r) =
            ∑ r ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ (lacExp (k - 1) - lacExp (2 * r)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have := Finset.mem_range.mp hr; exact pow_lacExp_mul_lacTerm_of_le (by omega)
        have hsumB : (2 : ℝ) ^ lacExp (k - 1) * ∑ r ∈ Finset.range (k₀ + 1), lacTerm (2 * r + 1) =
            ∑ r ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ (lacExp (k - 1) - lacExp (2 * r + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have := Finset.mem_range.mp hr; exact pow_lacExp_mul_lacTerm_of_le (by omega)
        have hB_sp := lacSeq_split 1 (k₀ + 1)
        simp only [lacAlpha, lacBeta, zero_add, add_comm 1 (2 * _)] at hA_sp hB_sp ⊢
        rw [hA_sp, hB_sp]; push_cast; rw [← hsumA, ← hsumB]; ring
      · refine abs_linear_tail_le (c 0) (c 1) M (by omega)
          (lacSeq_nonneg _) (lacSeq_nonneg _) ?_ ?_
        · calc lacSeq (2 * (k₀ + 2)) ≤ 2 * lacTerm (2 * (k₀ + 2)) := lacSeq_le_two_mul _
            _ ≤ 2 * lacTerm (k + 1) := by
                rw [hk_add]; have h := lacTerm_add_le (2 * (k₀ + 1) + 1) 1
                have hp := lacTerm_pos (2 * (k₀ + 1) + 1)
                rw [show 2 * (k₀ + 1) + 1 + 1 = 2 * (k₀ + 2) by ring, pow_one] at h; linarith
        · rw [show 1 + 2 * (k₀ + 1) = k + 1 by omega]; exact lacSeq_le_two_mul _
    · have hc1 : c 1 ≠ 0 := fun h1 ↦ hc_ne (by ext i; fin_cases i <;> simp_all)
      have hk_eq : k = 2 * k₀ + 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hc0
      have hk_sub : k - 1 = 2 * k₀ := by omega
      have hk_add : k + 1 = 2 * (k₀ + 1) := by omega
      refine ⟨c 0 * (∑ r ∈ Finset.range (k₀ + 1), (2 : ℤ) ^ (lacExp (k - 1) - lacExp (2 * r))) +
          c 1 * (∑ r ∈ Finset.range k₀, (2 : ℤ) ^ (lacExp (k - 1) - lacExp (2 * r + 1))) +
          d 0 * (2 : ℤ) ^ lacExp (k - 1),
        c 1, (c 0 : ℝ) * lacSeq (2 * (k₀ + 1)) + (c 1 : ℝ) * lacSeq (1 + 2 * (k₀ + 1)),
        hc1, by exact_mod_cast (by omega : (c 1).natAbs ≤ M), ?_, ?_⟩
      · have hB_sp := lacSeq_split 1 (k₀ + 1)
        rw [Finset.sum_range_succ, add_comm 1 (2 * k₀), ← hk_eq] at hB_sp
        have hsumA : (2 : ℝ) ^ lacExp (k - 1) * ∑ r ∈ Finset.range (k₀ + 1), lacTerm (2 * r) =
            ∑ r ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ (lacExp (k - 1) - lacExp (2 * r)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have := Finset.mem_range.mp hr; exact pow_lacExp_mul_lacTerm_of_le (by omega)
        have hsumB : (2 : ℝ) ^ lacExp (k - 1) * ∑ r ∈ Finset.range k₀, lacTerm (2 * r + 1) =
            ∑ r ∈ Finset.range k₀, (2 : ℝ) ^ (lacExp (k - 1) - lacExp (2 * r + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have := Finset.mem_range.mp hr; exact pow_lacExp_mul_lacTerm_of_le (by omega)
        have hA_sp := lacSeq_split 0 (k₀ + 1)
        simp only [lacAlpha, lacBeta, zero_add, add_comm 1 (2 * _)] at hA_sp hB_sp ⊢
        rw [hA_sp, hB_sp]; push_cast; rw [← hsumA, ← hsumB]; ring
      · refine abs_linear_tail_le (c 0) (c 1) M (by omega)
          (lacSeq_nonneg _) (lacSeq_nonneg _) (hk_add ▸ lacSeq_le_two_mul _) ?_
        calc lacSeq (1 + 2 * (k₀ + 1)) ≤ 2 * lacTerm (1 + 2 * (k₀ + 1)) := lacSeq_le_two_mul _
          _ ≤ 2 * lacTerm (k + 1) := by
              rw [hk_add]; have h := lacTerm_add_le (2 * (k₀ + 1)) 1
              have hp := lacTerm_pos (2 * (k₀ + 1))
              rw [show 1 + 2 * (k₀ + 1) = 2 * (k₀ + 1) + 1 by ring]; rw [pow_one] at h; linarith
  have hk_succ_eq : k - 1 + 1 = k := by omega
  have h_exp_k : lacExp k = lacExp (k - 1) + 9 * lacExp (k - 1) := by
    conv_lhs => rw [← hk_succ_eq, lacExp_succ]
    ring
  have h_exp_k1 : lacExp (k + 1) = lacExp (k - 1) + 99 * lacExp (k - 1) := by
    have hk2 : k + 1 = (k - 1 + 1) + 1 := by omega
    rw [hk2, lacExp_succ, lacExp_succ]; ring
  set E : ℝ := ((2 : ℝ) ^ (9 * lacExp (k - 1)))⁻¹
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hmain_fac : (2 : ℝ) ^ lacExp (k - 1) * lacTerm k = E := by
    dsimp [lacTerm, E]
    rw [h_exp_k, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have htail_fac : (2 : ℝ) ^ lacExp (k - 1) * lacTerm (k + 1) =
      ((2 : ℝ) ^ (90 * lacExp (k - 1)))⁻¹ * E := by
    dsimp [lacTerm, E]
    rw [h_exp_k1, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
      show 99 * lacExp (k - 1) = 90 * lacExp (k - 1) + 9 * lacExp (k - 1) by ring,
      pow_add, mul_inv, mul_comm]
  have hmain_lb : E ≤ |(c_sel : ℝ) * ((2 : ℝ) ^ lacExp (k - 1) * lacTerm k)| := by
    rw [hmain_fac, abs_mul, abs_of_pos hE_pos]
    have h1 : (1 : ℝ) ≤ |(c_sel : ℝ)| := by exact_mod_cast Int.one_le_abs hc_sel_ne
    nlinarith
  have hmain_ub : |(c_sel : ℝ) * ((2 : ℝ) ^ lacExp (k - 1) * lacTerm k)| < 1 / 4 := by
    rw [hmain_fac, abs_mul, abs_of_pos hE_pos]
    have hcsel_abs : |(c_sel : ℝ)| ≤ (M : ℝ) := by simpa [Int.cast_abs] using hc_sel_le
    have hEM : (M : ℝ) * E < 1 / 4 := by
      dsimp [E]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right hcsel_abs hE_pos.le).trans_lt hEM
  have htail_ub : |(2 : ℝ) ^ lacExp (k - 1) * T_tail| < (1 / 2) * E := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : (2 : ℝ) ^ lacExp (k - 1) * |T_tail| ≤
        (2 * (M : ℝ) * ((2 : ℝ) ^ (90 * lacExp (k - 1)))⁻¹) * E := by
      calc (2 : ℝ) ^ lacExp (k - 1) * |T_tail|
          ≤ (2 : ℝ) ^ lacExp (k - 1) * (2 * (M : ℝ) * lacTerm (k + 1)) :=
            mul_le_mul_of_nonneg_left hT_bound (by positivity)
        _ = (2 * (M : ℝ) * ((2 : ℝ) ^ (90 * lacExp (k - 1)))⁻¹) * E := by
            rw [show (2 : ℝ) ^ lacExp (k - 1) * (2 * (M : ℝ) * lacTerm (k + 1)) =
              2 * (M : ℝ) * ((2 : ℝ) ^ lacExp (k - 1) * lacTerm (k + 1)) by ring, htail_fac]
            ring
    have h2 : 2 * (M : ℝ) * ((2 : ℝ) ^ (90 * lacExp (k - 1)))⁻¹ < 1 / 2 := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      have hpow_le : (2 : ℝ) ^ (9 * lacExp (k - 1)) ≤ (2 : ℝ) ^ (90 * lacExp (k - 1)) :=
        pow_le_pow_right₀ one_le_two (by omega)
      linarith
    exact h1.trans_lt (mul_lt_mul_of_pos_right h2 hE_pos)
  set main_s : ℝ := (c_sel : ℝ) * ((2 : ℝ) ^ lacExp (k - 1) * lacTerm k)
  set tail_s : ℝ := (2 : ℝ) ^ lacExp (k - 1) * T_tail
  have hsum_zero : (N_pref : ℝ) + (main_s + tail_s) = 0 := by
    have hz : (2 : ℝ) ^ lacExp (k - 1) *
        ((c 0 : ℝ) * lacAlpha + (c 1 : ℝ) * lacBeta + (d 0 : ℝ)) = 0 := by rw [h0, mul_zero]
    linarith [h_decomp]
  have hrem_pos : 0 < |main_s + tail_s| := by
    have htri : |main_s| ≤ |main_s + tail_s| + |tail_s| := by
      simpa using abs_add_le (main_s + tail_s) (-tail_s)
    linarith
  have hrem_lt_half : |main_s + tail_s| < 1 / 2 := by
    have hE_lt : E < 1 / 4 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hcsel1 : (1 : ℝ) ≤ |(c_sel : ℝ)| := by exact_mod_cast Int.one_le_abs hc_sel_ne
      nlinarith [hmain_lb, hmain_ub]
    linarith [abs_add_le main_s tail_s]
  have hN_eq : |(N_pref : ℝ)| = |main_s + tail_s| := by
    have : (N_pref : ℝ) = -(main_s + tail_s) := by linarith
    rw [this, abs_neg]
  have hN_ne : N_pref ≠ 0 := fun hN0 ↦ by rw [hN0, Int.cast_zero, abs_zero] at hN_eq; linarith
  have hN_ge1 : (1 : ℝ) ≤ |(N_pref : ℝ)| := by exact_mod_cast Int.one_le_abs hN_ne
  linarith

private lemma distIntVec_fin1_le_abs_sub (v : Fin 1 → ℝ) (M : ℤ) :
    distIntVec v ≤ |v 0 - (M : ℝ)| := by
  rw [distIntVec_le_iff (abs_nonneg _)]
  intro i; fin_cases i; rw [UnitAddCircle.norm_eq]; exact round_le (v 0) M

private lemma uniformHomogExponent_lacMatrix_gt_two :
    ENNReal.ofReal ((2 : ℝ) / (1 : ℝ)) < uniformHomogExponent lacMatrix.transpose := by
  have h4_le : ENNReal.ofReal 4 ≤ uniformHomogExponent lacMatrix.transpose := by
    refine le_sSup ⟨4, rfl, 5, fun X hX _ ↦ ?_⟩
    classical
    have hex : ∃ m : ℕ, X ≤ (2 : ℝ) ^ lacExp m := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt X one_lt_two
      exact ⟨m, hm.le.trans (pow_le_pow_right₀ one_le_two (by have := two_mul_le_lacExp m; omega))⟩
    let m : ℕ := Nat.find hex
    have hm_spec : X ≤ (2 : ℝ) ^ lacExp m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      rw [h0, lacExp_zero] at hm_spec; norm_num at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hk_lt_X : (2 : ℝ) ^ lacExp k < X := by
      have hnot := Nat.find_min hex (by omega : k < m); push Not at hnot; exact hnot
    have hX_le_k1 : X ≤ (2 : ℝ) ^ lacExp (k + 1) := by rw [hk] at hm_spec; exact hm_spec
    have hX_rpow_lb : ((2 : ℝ) ^ lacExp (k + 1)) ^ (-4 : ℝ) ≤ X ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hX_le_k1 (by norm_num)
    have hrpow_eq : ((2 : ℝ) ^ lacExp (k + 1)) ^ (-4 : ℝ) = ((2 : ℝ) ^ (40 * lacExp k))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) (lacExp (k + 1)), ← Real.rpow_mul zero_le_two,
        lacExp_succ k, show ((10 * lacExp k : ℕ) : ℝ) * (-4 : ℝ) = -((40 * lacExp k : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    let p : ℕ := k % 2
    let j : ℕ := k / 2
    have hk_pj : k = p + 2 * j := by omega
    let i₀ : Fin 2 := ⟨p, Nat.mod_lt k (by omega)⟩
    let z : Fin 2 → ℤ := Pi.single i₀ ((2 : ℤ) ^ lacExp k)
    let M_int : ℤ := ∑ r ∈ Finset.range (j + 1), (2 : ℤ) ^ (lacExp k - lacExp (p + 2 * r))
    have hmv : (lacMatrix.transpose *ᵥ (fun i ↦ (z i : ℝ))) 0 - (M_int : ℝ) =
        (2 : ℝ) ^ lacExp k * lacSeq (p + 2 * (j + 1)) := by
      have hdot : (lacMatrix.transpose *ᵥ (fun i ↦ (z i : ℝ))) 0 =
          (2 : ℝ) ^ lacExp k * lacSeq p := by
        rcases Nat.mod_two_eq_zero_or_one k with hp | hp
        · simp [i₀, p, hp, lacMatrix, lacAlpha, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            mul_comm]
        · simp [i₀, p, hp, lacMatrix, lacBeta, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            mul_comm]
      have hsum : (2 : ℝ) ^ lacExp k * ∑ r ∈ Finset.range (j + 1), lacTerm (p + 2 * r) =
          (M_int : ℝ) := by
        dsimp only [M_int]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have := Finset.mem_range.mp hr; exact pow_lacExp_mul_lacTerm_of_le (by omega)
      rw [hdot, lacSeq_split p (j + 1), mul_add, hsum]; ring
    refine ⟨z, fun h0 ↦ by have := congr_fun h0 i₀; simp [z] at this, ?_, ?_⟩
    · calc distIntVec (lacMatrix.transpose *ᵥ (fun i ↦ (z i : ℝ)))
          ≤ |(lacMatrix.transpose *ᵥ (fun i ↦ (z i : ℝ))) 0 - (M_int : ℝ)| :=
            distIntVec_fin1_le_abs_sub _ M_int
        _ = (2 : ℝ) ^ lacExp k * lacSeq (p + 2 * (j + 1)) := by
            rw [hmv, abs_of_nonneg (mul_nonneg (by positivity) (lacSeq_nonneg _))]
        _ ≤ (2 : ℝ) ^ lacExp k * (2 * lacTerm (k + 2)) := by
            rw [show p + 2 * (j + 1) = k + 2 by omega]
            exact mul_le_mul_of_nonneg_left (lacSeq_le_two_mul _) (by positivity)
        _ = 2 * ((2 : ℝ) ^ (99 * lacExp k))⁻¹ := by
            dsimp [lacTerm]
            have hexp : lacExp (k + 2) = lacExp k + 99 * lacExp k := by
              rw [lacExp_succ (k + 1), lacExp_succ k]; ring
            rw [hexp, pow_add, mul_inv]
            calc (2 : ℝ) ^ lacExp k * (2 * (((2 : ℝ) ^ lacExp k)⁻¹ * ((2 : ℝ) ^ (99 * lacExp k))⁻¹))
                = 2 * (((2 : ℝ) ^ lacExp k * ((2 : ℝ) ^ lacExp k)⁻¹) *
                    ((2 : ℝ) ^ (99 * lacExp k))⁻¹) := by ring
              _ = 2 * ((2 : ℝ) ^ (99 * lacExp k))⁻¹ := by
                    rw [mul_inv_cancel₀ (by positivity), one_mul]
        _ < ((2 : ℝ) ^ (40 * lacExp k))⁻¹ := by
            rw [show 99 * lacExp k = 59 * lacExp k + 40 * lacExp k by ring, pow_add, mul_inv]
            have h59 : (2 : ℝ) < (2 : ℝ) ^ (59 * lacExp k) := by
              have h2e := two_le_lacExp k
              exact_mod_cast (show 2 ^ 1 < 2 ^ (59 * lacExp k) from
                Nat.pow_lt_pow_right (by norm_num) (by omega))
            have h59_inv : 2 * ((2 : ℝ) ^ (59 * lacExp k))⁻¹ < 1 := by
              rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact h59
            nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ (40 * lacExp k))⁻¹ by positivity]
        _ ≤ X ^ (-4 : ℝ) := hrpow_eq ▸ hX_rpow_lb
    · have hz_norm : ‖z‖ = (2 : ℝ) ^ lacExp k := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
        · by_cases hi : i = i₀ <;> simp [z, hi, Int.norm_eq_abs]
        · simpa [z, Int.norm_eq_abs] using norm_le_pi_norm z i₀
      rwa [hz_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num) |>.trans_le h4_le

/-! ### Public Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the counterpart full-measure theorem and
its transpose-singularity and Diophantine-exponent remarks: the explicit
`2 × 1` lacunary matrix `lacMatrix` has maximal transpose rank `3`, uniform homogeneous transpose
exponent `\hat{w}({}^t A) ≥ 4 > 2 / 1`, a best approximation sequence `y` for `{}^t A` with
`∑_{k ≥ 1} γ_k < ∞`, singular transpose `{}^t A`, and full Lebesgue measure
`volume (Bad_A) = 1`. -/
theorem witness_counterpart_summable_counterGamma :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (y : ℕ → Fin 2 → ℤ),
      HasMaximalTransposeRank A ∧
      ENNReal.ofReal ((2 : ℝ) / (1 : ℝ)) < uniformHomogExponent A.transpose ∧
      IsBestApproxSeq A.transpose y ∧
      Summable (counterGamma A.transpose y) ∧
      IsSingularMatrix A.transpose ∧
      volume (badApproxSet A) = 1 := by
  have hrank := hasMaximalTransposeRank_lacMatrix
  have hexp := uniformHomogExponent_lacMatrix_gt_two
  obtain ⟨y, hy⟩ := exists_isBestApproxSeq (by omega) (by omega) hrank
  have hsum := summable_counterGamma_of_uniformHomogExponent_gt (by omega)
    (by omega) lacMatrix hy (by simpa using hexp)
  have hsing := isSingularMatrix_transpose_of_summable_counterGamma (by omega)
    (by omega) lacMatrix hy hsum
  have hvol := counterpart_badApproxSet_full_volume (by omega) (by omega) lacMatrix hy hsum
  exact ⟨lacMatrix, y, hrank, hexp, hy, hsum, hsing, hvol⟩

/-- Joint-hypothesis non-vacuity witness for Kurzweil's Lebesgue and Hausdorff zero–one laws,
the non-singular Hausdorff measure theorem and
zero-measure corollary, BDV06 local ubiquity, Weyl-type equidistribution, and return-sequence local
ubiquity: `A = √2 • I₂` and `ψ(r) = r⁻¹` satisfy all hypotheses and conclusions
simultaneously. -/
theorem witness_joint_kurzweil_theorems :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (ψ : ℝ → ℝ),
      IsBadlyApproximableMatrix A ∧
      IsNonSingularMatrix A ∧
      HasMaximalTransposeRank A ∧
      0 < ε ∧ (returnSet A ε).Infinite ∧
      IsDecreasingWeight ψ ∧
      ¬Summable (fun i : ℕ ↦
        (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (2 : ℝ)) *
          (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ (1 : ℝ)) ∧
      μH[(1 : ℝ)] (psiApproximableSet A ψ) = μH[(1 : ℝ)] (Set.Icc (0 : Fin 2 → ℝ) 1) ∧
      volume (psiApproximableSet A ψ) = 1 ∧
      (∀ δ > 0, volume (badApproxSetDelta A δ) = 0) ∧
      volume (badApproxSet A) = 0 ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧
        IsLocallyUbiquitous A (returnUbiquityFn 2 2 ε) (returnLowerSeq A ε c₁)
          (returnUpperSeq A ε) ∧
        IsURegular (returnUbiquityFn 2 2 ε) (returnUpperSeq A ε)) := by
  obtain ⟨A, hbad, hns, hrank, ε, hε, hinf, _⟩ := witness_badlyApproximable_2x2
  let ψ : ℝ → ℝ := badApproxWeight 2 2 1
  have hψ : IsDecreasingWeight ψ := isDecreasingWeight_badApproxWeight 2 2 zero_lt_one
  have hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (2 : ℝ)) *
        (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ (1 : ℝ)) := by
    intro hsum
    have hge1 : ∀ i : ℕ, (1 : ℝ) ≤
        (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (2 : ℝ)) *
          (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ (1 : ℝ) := fun i ↦ by
      dsimp only [ψ]
      rw [badApproxWeight_apply, one_mul, Real.rpow_one,
        ← Real.rpow_natCast (2 : ℝ) (returnSeq A ε i), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]
      have hexp : (returnSeq A ε i : ℝ) * (2 : ℝ) +
          (returnSeq A ε i : ℝ) * (-((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) =
          (returnSeq A ε i : ℝ) := by norm_num; ring
      rw [hexp]
      exact Real.one_le_rpow one_le_two (Nat.cast_nonneg _)
    have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) hge1 hsum
    rw [summable_const_iff] at hconst
    exact one_ne_zero hconst
  have hnot_sum_kur : ¬Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) ^ ((2 : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ (2 : ℕ)) := by
    intro hsum
    have hsum_rpow : Summable (fun q : ℕ ↦
        ((q + 1 : ℕ) : ℝ) ^ ((2 : ℝ) - 1) * (ψ ((q + 1 : ℕ) : ℝ)) ^ (2 : ℝ)) := by
      simpa only [Real.rpow_two] using hsum
    have hdyad := (summable_dyadic_iff_summable_nat (by omega : 1 ≤ 2) hψ
      (by norm_num : (0 : ℝ) ≤ 2)).mpr hsum_rpow
    have hconst : (fun ℓ : ℕ ↦
        (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) * (ψ ((2 : ℝ) ^ (ℓ + 1))) ^ (2 : ℝ)) =
        fun _ ↦ (1 : ℝ) := by
      ext ℓ
      dsimp only [ψ]
      rw [badApproxWeight_apply, one_mul, show -((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, Real.rpow_two, inv_pow, ← Real.rpow_natCast (2 : ℝ) (ℓ + 1),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ)) 2, ← Real.rpow_mul zero_le_two,
        Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
    rw [hconst, summable_const_iff] at hdyad
    exact one_ne_zero hdyad
  exact ⟨A, ε, ψ, hbad, hns, hrank, hε, hinf, hψ, hnot_sum,
    kurzweil_nonSingular_hausdorffMeasure_eq (by omega) (by omega) A hε hinf hψ
      zero_le_one (by norm_num) hnot_sum,
    (kurzweil_lebesgue_zero_one_law (by omega) (by omega) A hbad hψ).2 hnot_sum_kur,
    fun _ hδ ↦ volume_badApproxSetDelta_eq_zero_of_isNonSingularMatrix (by omega)
      (by omega) A hns hδ,
    volume_badApproxSet_eq_zero_of_isNonSingularMatrix (by omega) (by omega) A hns,
    localUbiquity_of_returnSet_infinite (by omega) (by omega) A hε hinf⟩

/-- Non-vacuity witness for Cassels' inhomogeneous transference and
return-scale transference on `A = √2 • I₂`. -/
theorem witness_cassels_and_return_transference :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (ℓ : ℕ),
      0 < ε ∧ ℓ ∈ returnSet A ε ∧
      ∀ b : Fin 2 → ℝ, ∃ q : Fin 2 → ℤ,
        distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) ≤
          (1 / 2) * (ε ^ (-(2 : ℝ)) + 1) * ε * (2 : ℝ) ^ (-(2 : ℝ) / (2 : ℝ) * (ℓ : ℝ)) ∧
        ‖q‖ ≤ (1 / 2) * (ε ^ (-(2 : ℝ)) + 1) * (2 : ℝ) ^ ℓ := by
  obtain ⟨A, _, _, _, ε, hε, hinf, _⟩ := witness_badlyApproximable_2x2
  exact ⟨A, ε, returnSeq A ε 0, hε, returnSeq_mem hinf 0, fun b ↦
    return_scale_transference (by omega) (by omega) A hε (returnSeq_mem hinf 0) b⟩

end Papers.arxiv_2306_00847

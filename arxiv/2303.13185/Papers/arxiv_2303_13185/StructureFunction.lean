module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v1), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.FiniteSetModels
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Computability.KolmogorovComplexity.Symmetry
import Papers.arxiv_2303_13185.ResourceBounded
import TauCeti.Computability.Primrec.Bitwise

/-!
# Binary Entropy Bound, Kolmogorov's Structure Function, and Sophistication

Formalizes Sections 2–3 (*Двухчастные описания и структурная функция Колмогорова*,
`\label{sec:structure}`, compiled lines 208–438) of Semenov, Shen, and Vereshchagin,
*Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)* (`arXiv:2303.13185v1`):
- **Asymmetric coin / binary entropy bound**: `Papers.«arxiv-2303.13185».wordsWithOnes`,
  `Papers.«arxiv-2303.13185».card_wordsWithOnes`,
  `Papers.«arxiv-2303.13185».logb_two_choose_le_mul_binEntropy`, and
  `Papers.«arxiv-2303.13185».plainComplexity_le_binEntropy`.
- **Kolmogorov's structure function and minimal sufficient statistic**:
  `Papers.«arxiv-2303.13185».structureFn`, `Papers.«arxiv-2303.13185».structureFnLevel`,
  `Papers.«arxiv-2303.13185».exists_mem_eq_structureFn`,
  `Papers.«arxiv-2303.13185».minSufficientStat`, and
  `Papers.«arxiv-2303.13185».exists_model_minSufficientStat`.
- **Koppel's finite-set and total-program sophistication**:
  `Papers.«arxiv-2303.13185».setSophistication`,
  `Papers.«arxiv-2303.13185».setSophistication_eq_minSufficientStat`,
  `Papers.«arxiv-2303.13185».progSophistication`, and
  `Papers.«arxiv-2303.13185».exists_progSophistication_equiv_setSophistication`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability InformationTheory
open scoped BigOperators

section Helpers

private lemma plainComplexity_map_le_length {f : List Bool → List Bool} (hf : Primrec f) :
    ∃ c : ℕ, ∀ p : List Bool, plainComplexity (f p) ≤ p.length + c := by
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le hf.to_comp
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_length
  exact ⟨c₁ + c₂, fun p ↦ (hc₁ p).trans (by have := hc₂ p; omega)⟩

private lemma pairwise_lt_wordsOfLength (n : ℕ) : (wordsOfLength n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordsOfLength_succ, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h),
      List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h), fun u hu v hv ↦ ?_⟩
    rw [List.mem_map] at hu hv; rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
    exact List.Lex.rel (by decide)

private lemma encodeFinset_toFinset_of_pairwise {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    encodeFinset L.toFinset = encodeSortedList L := by
  have hsort : finsetSortedList L.toFinset = L := by
    rw [finsetSortedList_def]; exact (List.toFinset_sort (· ≤
      ·) (hL.imp ne_of_lt)).mpr (hL.imp le_of_lt)
  rw [encodeFinset_def, hsort]

private lemma length_bits_le_log2_add_two_succ {k n : ℕ} (hkn : k ≤ n) :
    k.bits.length ≤ Nat.log2 (n + 2) + 1 := by
  have h1 := length_bits_le_log2_add_one k
  have h2 : Nat.log2 k ≤ Nat.log2 (n + 2) := by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  omega

private lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos := Nat.clog_pos (by decide : 1 < 2) hgt
    have hlt : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
    have hnat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have hcast : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hcast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma log2_clog_le_of_subset_stringsOfLength {n : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ stringsOfLength n) : Nat.log2 (Nat.clog 2 S.card + 2) ≤ Nat.log2 (n + 2) := by
  have hcard_le : S.card ≤ 2 ^ n := (Finset.card_le_card hS).trans_eq (card_stringsOfLength n)
  have hclog_le : Nat.clog 2 S.card ≤ n := by
    simpa [Nat.clog_pow 2 n (by decide)] using Nat.clog_mono_right 2 hcard_le
  simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)

private lemma log2_add_const_le (M k : ℕ) : Nat.log2 (M + k + 2) ≤ Nat.log2 (M + 2) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlog : Nat.log2 (M + (k + 1) + 2) ≤ Nat.log2 (2 * (M + k + 2)) := by
      simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    have h2 : Nat.log2 (2 * (M + k + 2)) = Nat.log2 (M + k + 2) + 1 := by
      simp only [Nat.log2_eq_log_two]
      rw [Nat.mul_comm 2, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
    omega

end Helpers

section BinaryEntropyBound

/-- The finite set of all binary words of length `n` containing exactly `m` ones (`true` bits). -/
def wordsWithOnes (n m : ℕ) : Finset (List Bool) :=
  (stringsOfLength n).filter fun x ↦ x.count true = m
lemma wordsWithOnes_def (n m : ℕ) :
    wordsWithOnes n m = (stringsOfLength n).filter fun x ↦ x.count true = m := by rfl
@[simp, grind =] lemma mem_wordsWithOnes {n m : ℕ} {x : List Bool} :
    x ∈ wordsWithOnes n m ↔ x.length = n ∧ x.count true = m := by simp [wordsWithOnes]
lemma wordsWithOnes_subset_stringsOfLength (n m : ℕ) : wordsWithOnes n m ⊆ stringsOfLength n :=
  Finset.filter_subset _ _

/-- `Papers.«arxiv-2303.13185».wordsWithOnes n m` has exact cardinality `n.choose m`. -/
@[simp, grind =] theorem card_wordsWithOnes (n m : ℕ) : (wordsWithOnes n m).card = n.choose m := by
  have heq : wordsWithOnes n m =
      ((wordsOfLength n).filter fun x ↦ decide (x.count true = m)).toFinset := by
    ext x; simp [wordsWithOnes]
  rw [heq, List.toFinset_card_of_nodup ((nodup_wordsOfLength n).filter _)]; clear heq
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => simp [wordsOfLength_succ, List.filter_map, Function.comp_def, ih 0]
    | succ k => simp [wordsOfLength_succ, List.filter_map, Function.comp_def, ih (k + 1), ih k,
        Nat.choose_succ_succ, add_comm]

/-- Non-asymptotic binomial Shannon binary-entropy upper bound:
$\log_2 \binom{n}{m} \le n \, H(m / n) / \ln 2$. -/
theorem logb_two_choose_le_mul_binEntropy {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    Real.logb 2 (n.choose m) ≤ (n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_lt_of_le hm with rfl | hmlt
    · rw [Nat.choose_self, Nat.cast_one, Real.logb_one, div_self hn_pos.ne',
        Real.binEntropy_one, zero_div, mul_zero]
    · set p : ℝ := (m : ℝ) / n; set q : ℝ := 1 - p
      have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hn_pos
      have hq_pos : 0 < q := by
        have hq_eq : q = ((n - m : ℕ) : ℝ) / n := by
          dsimp only [q, p]; rw [Nat.cast_sub hm]; field_simp [hn_pos.ne']
        rw [hq_eq]; exact div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
      have hsum_one : (p + q) ^ n = 1 := by rw [add_sub_cancel p 1, one_pow]
      rw [add_pow] at hsum_one
      have hterm_le : p ^ m * q ^ (n - m) * (n.choose m : ℝ) ≤ 1 := by
        rw [← hsum_one]
        exact Finset.single_le_sum (f := fun k ↦ p ^ k * q ^ (n - k) * (n.choose k : ℝ))
          (fun _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg hq_pos.le _))
            (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      have hprod_pos : 0 < p ^ m * q ^ (n - m) :=
        mul_pos (pow_pos hp_pos m) (pow_pos hq_pos (n - m))
      have hchoose_le : (n.choose m : ℝ) ≤ (p⁻¹) ^ m * (q⁻¹) ^ (n - m) := by
        calc (n.choose m : ℝ)
            = (p ^ m * q ^ (n - m) * (n.choose m : ℝ)) / (p ^ m * q ^ (n - m)) := by
              field_simp [hprod_pos.ne']
          _ ≤ 1 / (p ^ m * q ^ (n - m)) := div_le_div_of_nonneg_right hterm_le hprod_pos.le
          _ = (p⁻¹) ^ m * (q⁻¹) ^ (n - m) := by rw [one_div, mul_inv, inv_pow, inv_pow]
      have hlog_le := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hm)) hchoose_le
      rw [Real.log_mul (pow_pos (inv_pos.mpr hp_pos) m).ne'
        (pow_pos (inv_pos.mpr hq_pos) (n - m)).ne', Real.log_pow, Real.log_pow] at hlog_le
      have hent_eq : (m : ℝ) * Real.log p⁻¹ + ((n - m : ℕ) : ℝ) * Real.log q⁻¹ =
          (n : ℝ) * Real.binEntropy p := by
        have hm_eq : (m : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp [hn_pos.ne']
        have hnmp : Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, congr_fun Real.negMulLog_def p,
            congr_fun Real.negMulLog_def (1 - p), Real.log_inv, Real.log_inv]; ring
        rw [Nat.cast_sub hm, hm_eq, hnmp]; dsimp only [q]; ring
      rw [hent_eq] at hlog_le; rw [Real.logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog_le (Real.log_pos one_lt_two).le

private lemma plainComplexitySet_wordsWithOnes_le :
    ∃ c : ℕ, ∀ (n m : ℕ), m ≤ n →
      plainComplexitySet (wordsWithOnes n m) ≤ 3 * Nat.log2 (n + 2) + c := by
  have hcount : Primrec (fun x : List Bool ↦ x.count true) := (Primrec.list_length.comp
      (Primrec.listFilter (Primrec.eq.comp Primrec.id (Primrec.const true)))).of_eq
      fun x ↦ by simp [List.count_eq_length_filter]
  have hrel : PrimrecRel (fun (x : List Bool) (nm : ℕ × ℕ) ↦ x.count true = nm.2) :=
    Primrec.eq.comp (hcount.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  let fpair (ab : List Bool × List Bool) : List (List Bool) :=
    (wordsOfLength (ofBits ab.1)).filter fun x ↦ decide (x.count true = ofBits ab.2)
  have hfpair : Primrec fpair :=
    (hrel.listFilter.comp (primrec_wordsOfLength.comp (primrec_ofBits.comp Primrec.fst))
      ((primrec_ofBits.comp Primrec.fst).pair (primrec_ofBits.comp Primrec.snd))).of_eq
      fun _ ↦ rfl
  have hf : Primrec (fun p : List Bool ↦
      encodeSortedList (((unpairStrings p).map fpair).getD [])) :=
    primrec_encodeSortedList.comp (Primrec.option_getD.comp
      (Primrec.option_map primrec_unpairStrings (hfpair.comp Primrec.snd).to₂)
      (Primrec.const ([] : List (List Bool))))
  obtain ⟨c, hc⟩ := plainComplexity_map_le_length hf
  refine ⟨c + 4, fun n m hmn ↦ ?_⟩
  have hle := hc (pairStrings n.bits m.bits)
  have htoFin : ((wordsOfLength n).filter (fun x ↦ decide (x.count true = m))).toFinset =
      wordsWithOnes n m := by ext x; simp [wordsWithOnes]
  have henc : encodeSortedList ((wordsOfLength n).filter (fun x ↦ decide (x.count true = m))) =
      encodeFinset (wordsWithOnes n m) := by rw [← htoFin, encodeFinset_toFinset_of_pairwise
      ((pairwise_lt_wordsOfLength n).sublist List.filter_sublist)]
  simp only [unpairStrings_pairStrings, Option.map_some, Option.getD_some, fpair, ofBits_bits,
    henc, ← plainComplexitySet_def, length_pairStrings] at hle
  have := length_bits_le_log2_add_two_succ (le_refl n)
  have := length_bits_le_log2_add_two_succ hmn
  omega

/-- Asymmetric-coin plain Kolmogorov complexity upper bound:
$C(x) \le n \, H(\mathrm{ones}(x) / n) / \ln 2 + c_1 \log_2(n + 2) + c_0$. -/
theorem plainComplexity_le_binEntropy :
    ∃ c₁ c₀ : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ x : List Bool, x.length = n →
      (plainComplexity x : ℝ) ≤ (n : ℝ) * (Real.binEntropy ((x.count true : ℝ) / n) / Real.log 2) +
        (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c_set, hc_set⟩ := plainComplexitySet_wordsWithOnes_le
  obtain ⟨c₁, c₀, hc_two⟩ := plainComplexity_le_twoPart
  refine ⟨c₁ + 3, c_set + c₀ + 1, fun n hn x hxlen ↦ ?_⟩
  set m := x.count true; have hmn : m ≤ n := hxlen ▸ List.count_le_length
  set S := wordsWithOnes n m; have hxS : x ∈ S := mem_wordsWithOnes.mpr ⟨hxlen, rfl⟩
  have hcard_eq : S.card = n.choose m := card_wordsWithOnes n m
  have hlog2_le := log2_clog_le_of_subset_stringsOfLength (wordsWithOnes_subset_stringsOfLength n m)
  have hnat : plainComplexity x ≤
      Nat.clog 2 S.card + (c₁ + 3) * Nat.log2 (n + 2) + (c_set + c₀) := by
    have h1 := hc_two S x hxS; have h2 := hc_set n m hmn
    calc plainComplexity x ≤ plainComplexitySet S + Nat.clog 2 S.card +
            c₁ * Nat.log2 (Nat.clog 2 S.card + 2) + c₀ := h1
      _ ≤ (3 * Nat.log2 (n + 2) + c_set) + Nat.clog 2 S.card +
            c₁ * Nat.log2 (n + 2) + c₀ := by gcongr
      _ = Nat.clog 2 S.card + (c₁ + 3) * Nat.log2 (n + 2) + (c_set + c₀) := by ring
  rw [hcard_eq] at hnat; have hreal : (plainComplexity x : ℝ) ≤ (Nat.clog 2 (n.choose m) : ℝ) +
      ((c₁ : ℝ) + 3) * (Nat.log2 (n + 2) : ℝ) + ((c_set : ℝ) + c₀) := by exact_mod_cast hnat
  have hclog := nat_clog_two_le_logb_add_one (hcard_eq ▸ Finset.card_pos.mpr ⟨x, hxS⟩)
  have hent := logb_two_choose_le_mul_binEntropy hn hmn
  have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hmul : ((c₁ : ℝ) + 3) * (Nat.log2 (n + 2) : ℝ) ≤
      ((c₁ : ℝ) + 3) * Real.logb 2 ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hlog_n2 (by positivity)
  push_cast; linarith

end BinaryEntropyBound

section StructureFunction

/-- Kolmogorov's structure function $H_k(x)$ (`EReal`-valued, equal to `⊤` when empty). -/
noncomputable def structureFn (x : List Bool) (k : ℕ) : EReal :=
  ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k},
    ((Real.logb 2 S.1.card : ℝ) : EReal)
lemma structureFn_def (x : List Bool) (k : ℕ) :
    structureFn x k = ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k},
      ((Real.logb 2 S.1.card : ℝ) : EReal) := by rfl

/-- Level-restricted Kolmogorov structure function $H_k(x \mid n)$ over `S ⊆ stringsOfLength n`. -/
noncomputable def structureFnLevel (n : ℕ) (x : List Bool) (k : ℕ) : EReal :=
  ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ S ⊆ stringsOfLength n ∧ plainComplexitySet S ≤ k},
    ((Real.logb 2 S.1.card : ℝ) : EReal)
lemma structureFnLevel_def (n : ℕ) (x : List Bool) (k : ℕ) :
    structureFnLevel n x k =
      ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ S ⊆ stringsOfLength n ∧ plainComplexitySet S ≤ k},
        ((Real.logb 2 S.1.card : ℝ) : EReal) := by rfl

/-- At budget `0`, `Papers.«arxiv-2303.13185».structureFn x 0 = ⊤`. -/
@[simp, grind =] theorem structureFn_zero (x : List Bool) : structureFn x 0 = ⊤ := by
  rw [structureFn_def]
  have : IsEmpty {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ 0} :=
    ⟨fun ⟨S, _, hk⟩ ↦ (Nat.not_lt.mpr hk) (plainComplexitySet_pos S)⟩
  exact iInf_of_empty _
/-- At budget `0`, `Papers.«arxiv-2303.13185».structureFnLevel n x 0 = ⊤`. -/
@[simp, grind =] theorem structureFnLevel_zero (n : ℕ) (x : List Bool) :
    structureFnLevel n x 0 = ⊤ := by
  rw [structureFnLevel_def]
  have : IsEmpty
      {S : Finset (List Bool) // x ∈ S ∧ S ⊆ stringsOfLength n ∧ plainComplexitySet S ≤ 0} :=
    ⟨fun ⟨S, _, _, hk⟩ ↦ (Nat.not_lt.mpr hk) (plainComplexitySet_pos S)⟩
  exact iInf_of_empty _
/-- Any `S` with `x ∈ S` and `plainComplexitySet S ≤ k` bounds `structureFn x k` above. -/
theorem structureFn_le_of_mem {x : List Bool} {S : Finset (List Bool)} {k : ℕ}
    (hx : x ∈ S) (hk : plainComplexitySet S ≤ k) :
    structureFn x k ≤ ((Real.logb 2 S.card : ℝ) : EReal) := by
  rw [structureFn_def]
  exact iInf_le (fun T : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} ↦
    ((Real.logb 2 T.1.card : ℝ) : EReal)) ⟨S, hx, hk⟩
/-- `k ↦ structureFn x k` is antitone in `k`. -/
theorem antitone_structureFn (x : List Bool) : Antitone (structureFn x) := fun k₁ _ hk ↦ by
  rw [structureFn_def x k₁]; exact le_iInf fun ⟨_, hx, hS⟩ ↦ structureFn_le_of_mem hx (hS.trans hk)
/-- `k ↦ structureFnLevel n x k` is antitone in `k`. -/
theorem antitone_structureFnLevel (n : ℕ) (x : List Bool) :
    Antitone (structureFnLevel n x) := fun k₁ k₂ hk ↦ by
  rw [structureFnLevel_def n x k₁, structureFnLevel_def n x k₂]
  exact le_iInf fun ⟨S, hx, hsub, hS⟩ ↦ iInf_le (fun T : {S : Finset (List Bool) //
      x ∈ S ∧ S ⊆ stringsOfLength n ∧ plainComplexitySet S ≤ k₂} ↦
        ((Real.logb 2 T.1.card : ℝ) : EReal)) ⟨S, hx, hsub, hS.trans hk⟩
/-- `structureFn x k ≤ structureFnLevel n x k` for all `n`, `x`, and `k`. -/
theorem structureFn_le_structureFnLevel (n : ℕ) (x : List Bool) (k : ℕ) :
    structureFn x k ≤ structureFnLevel n x k := by
  rw [structureFnLevel_def]; exact le_iInf fun ⟨_, hx, _, hS⟩ ↦ structureFn_le_of_mem hx hS
/-- Kolmogorov's structure function is nonnegative everywhere (`0 ≤ structureFn x k`). -/
theorem structureFn_nonneg (x : List Bool) (k : ℕ) : 0 ≤ structureFn x k := by
  rw [structureFn_def]; exact le_iInf fun ⟨S, hx, _⟩ ↦ EReal.coe_nonneg.mpr <|
    Real.logb_nonneg one_lt_two (by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩)
/-- `structureFnLevel n x k` is nonnegative everywhere. -/
theorem structureFnLevel_nonneg (n : ℕ) (x : List Bool) (k : ℕ) : 0 ≤ structureFnLevel n x k :=
  (structureFn_nonneg x k).trans (structureFn_le_structureFnLevel n x k)
/-- Whenever `plainComplexitySet {x} ≤ k`, `structureFn x k = 0`. -/
theorem structureFn_eq_zero_of_plainComplexitySet_singleton_le {x : List Bool} {k : ℕ}
    (hk : plainComplexitySet {x} ≤ k) : structureFn x k = 0 :=
  le_antisymm (by simpa using structureFn_le_of_mem (Finset.mem_singleton_self x) hk)
    (structureFn_nonneg x k)

/-- Finite-model attainment whenever `structureFn x k ≠ ⊤`. -/
theorem exists_mem_eq_structureFn {x : List Bool} {k : ℕ} (hfin : structureFn x k ≠ ⊤) :
    ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧
      structureFn x k = ((Real.logb 2 S.card : ℝ) : EReal) := by
  have : Nonempty {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hfin (by rw [structureFn_def]; exact iInf_of_empty _)
  have hsub : {S : Finset (List Bool) | x ∈ S ∧ plainComplexitySet S ≤ k}.Finite :=
    (finite_plainComplexitySet_le k).subset fun _ hS ↦ hS.2
  have : Finite {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} := hsub.to_subtype
  obtain ⟨⟨S, hx, hk⟩, hmin⟩ := exists_eq_ciInf_of_finite (f := fun
    (T : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k}) ↦
      ((Real.logb 2 T.1.card : ℝ) : EReal))
  exact ⟨S, hx, hk, by rw [structureFn_def, ← hmin]⟩

private lemma exists_optDeficiency_le_of_add_structureFn_le {c : ℝ} {x : List Bool} {k : ℕ}
    (hk : (k : EReal) + structureFn x k ≤ (((plainComplexity x : ℝ) + c : ℝ) : EReal)) :
    ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ c := by
  have hfin : structureFn x k ≠ ⊤ := fun htop ↦ by
    rw [show (k : EReal) = ((k : ℝ) : EReal) by rfl, htop, EReal.coe_add_top, top_le_iff] at hk
    exact EReal.coe_ne_top _ hk
  obtain ⟨S, hx, hSk, heq⟩ := exists_mem_eq_structureFn hfin
  rw [show (k : EReal) = ((k : ℝ) : EReal) by rfl, heq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
  have hSk_real : (plainComplexitySet S : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  exact ⟨S, hx, hSk, by rw [optDeficiency_def]; linarith⟩

/-- Kolmogorov's minimal sufficient statistic complexity $k^*_c(x)$. -/
noncomputable def minSufficientStat (c : ℝ) (x : List Bool) : ℕ :=
  sInf {k : ℕ | (k : EReal) + structureFn x k ≤ (((plainComplexity x : ℝ) + c : ℝ) : EReal)}
lemma minSufficientStat_def (c : ℝ) (x : List Bool) :
    minSufficientStat c x = sInf {k : ℕ | (k : EReal) + structureFn x k ≤
        (((plainComplexity x : ℝ) + c : ℝ) : EReal)} := by rfl

private lemma singleton_mem_minSufficientStat_set {c : ℝ} {x : List Bool}
    (hc : (singletonModelOverhead : ℝ) ≤ c) :
    plainComplexitySet {x} ∈
      {k : ℕ | (k : EReal) + structureFn x k ≤ (((plainComplexity x : ℝ) + c : ℝ) : EReal)} := by
  simp only [Set.mem_ofPred_eq, structureFn_eq_zero_of_plainComplexitySet_singleton_le le_rfl,
    add_zero]
  have h1 : (plainComplexitySet {x} : ℝ) ≤
      (plainComplexity x : ℝ) + (singletonModelOverhead : ℝ) := by
    exact_mod_cast plainComplexitySet_singleton_le x
  exact_mod_cast (by linarith : (plainComplexitySet {x} : ℝ) ≤ (plainComplexity x : ℝ) + c)

/-- Attainment of `Papers.«arxiv-2303.13185».minSufficientStat c x`. -/
theorem minSufficientStat_spec {c : ℝ} (x : List Bool) (hc : (singletonModelOverhead : ℝ) ≤ c) :
    (minSufficientStat c x : EReal) + structureFn x (minSufficientStat c x) ≤
      (((plainComplexity x : ℝ) + c : ℝ) : EReal) := by
  rw [minSufficientStat_def]
  exact Nat.sInf_mem ⟨plainComplexitySet {x}, singleton_mem_minSufficientStat_set hc⟩
/-- Upper bound `minSufficientStat c x ≤ plainComplexitySet {x}`. -/
theorem minSufficientStat_le_plainComplexitySet_singleton {c : ℝ} (x : List Bool)
    (hc : (singletonModelOverhead : ℝ) ≤ c) : minSufficientStat c x ≤ plainComplexitySet {x} := by
  rw [minSufficientStat_def]; exact Nat.sInf_le (singleton_mem_minSufficientStat_set hc)
/-- Explicit finite-set model attaining `Papers.«arxiv-2303.13185».minSufficientStat c x`. -/
theorem exists_model_minSufficientStat {c : ℝ} (x : List Bool)
    (hc : (singletonModelOverhead : ℝ) ≤ c) :
    ∃ S : Finset (List Bool),
      x ∈ S ∧ plainComplexitySet S ≤ minSufficientStat c x ∧ optDeficiency x S ≤ c :=
  exists_optDeficiency_le_of_add_structureFn_le (minSufficientStat_spec x hc)
end StructureFunction

section Sophistication
/-- Koppel's finite-set $c$-sophistication $\mathrm{SOPH}_c(x)$. -/
noncomputable def setSophistication (c : ℝ) (x : List Bool) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (List Bool),
    x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ c}
lemma setSophistication_def (c : ℝ) (x : List Bool) :
    setSophistication c x = sInf {k : ℕ | ∃ S : Finset (List Bool),
        x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ c} := by rfl
/-- Galois / coordinate-inversion duality for Koppel's $c$-sophistication. -/
theorem setSophistication_le_iff {c : ℝ} {x : List Bool}
    (hc : (singletonModelOverhead : ℝ) ≤ c) (k : ℕ) :
    setSophistication c x ≤ k ↔
      ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ c := by
  rw [setSophistication_def]; refine ⟨fun hle ↦ ?_, fun hmem ↦ Nat.sInf_le hmem⟩
  have hsing : plainComplexitySet {x} ∈ {k : ℕ | ∃ S : Finset (List Bool),
      x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ c} :=
    exists_optDeficiency_le_of_add_structureFn_le (singleton_mem_minSufficientStat_set (x := x) hc)
  obtain ⟨S, hx, hS, hdef⟩ := Nat.sInf_mem ⟨plainComplexitySet {x}, hsing⟩
  exact ⟨S, hx, hS.trans hle, hdef⟩

/-- Exact coincidence of `setSophistication c x` and `minSufficientStat c x`. -/
theorem setSophistication_eq_minSufficientStat (c : ℝ) (x : List Bool) :
    setSophistication c x = minSufficientStat c x := by
  set A : Set ℕ :=
    {k : ℕ | (k : EReal) + structureFn x k ≤ (((plainComplexity x : ℝ) + c : ℝ) : EReal)}
  set B : Set ℕ :=
    {k : ℕ | ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ c}
  have hAB : A ⊆ B := fun _ hk ↦ exists_optDeficiency_le_of_add_structureFn_le hk
  have hBA : ∀ k ∈ B, ∃ k₀ ∈ A, k₀ ≤ k := by
    rintro k ⟨S, hx, hSk, hdef⟩
    refine ⟨plainComplexitySet S, ?_, hSk⟩; simp only [A, Set.mem_ofPred_eq]
    have hsum : ((plainComplexitySet S : ℝ) : EReal) + structureFn x (plainComplexitySet S) ≤
        (((plainComplexitySet S : ℝ) + Real.logb 2 S.card : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact add_le_add_right (structureFn_le_of_mem hx le_rfl) _
    exact hsum.trans (EReal.coe_le_coe_iff.mpr (by rw [optDeficiency_def] at hdef; linarith))
  rw [setSophistication_def, minSufficientStat_def]; change sInf B = sInf A
  by_cases hB : B.Nonempty
  · obtain ⟨k, hk⟩ := hB; obtain ⟨k₀, hk₀, -⟩ := hBA k hk
    apply le_antisymm (Nat.sInf_le (hAB (Nat.sInf_mem ⟨k₀, hk₀⟩)))
    obtain ⟨k₁, hk₁, hle⟩ := hBA (sInf B) (Nat.sInf_mem ⟨k, hk⟩)
    exact (Nat.sInf_le hk₁).trans hle
  · rw [Set.not_nonempty_iff_eq_empty] at hB; simp [Set.eq_empty_of_subset hAB hB, hB]

/-- Koppel's total-program $c$-sophistication: the minimum length of a total plain program `P`
(halting on every binary input `D'`) for which some data string `D` satisfies `U(P, D) = x` and
`|P| + |D| ≤ C(x) + c`. -/
noncomputable def progSophistication (c : ℝ) (x : List Bool) : ℕ :=
  sInf {k : ℕ | ∃ P D : List Bool,
    P.length ≤ k ∧ (∀ D' : List Bool, (univPlainMachine P D').Dom) ∧
    x ∈ univPlainMachine P D ∧ (P.length : ℝ) + (D.length : ℝ) ≤ (plainComplexity x : ℝ) + c}
lemma progSophistication_def (c : ℝ) (x : List Bool) :
    progSophistication c x = sInf {k : ℕ | ∃ P D : List Bool,
        P.length ≤ k ∧ (∀ D' : List Bool, (univPlainMachine P D').Dom) ∧
        x ∈ univPlainMachine P D ∧
          (P.length : ℝ) + (D.length : ℝ) ≤ (plainComplexity x : ℝ) + c} := by rfl

private lemma primrec_clog_two : Primrec (Nat.clog 2) := by
  have hrel : PrimrecRel (fun k n : ℕ ↦ 2 ^ k < n) :=
    Primrec.nat_lt.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst) Primrec.snd
  refine (Primrec.list_length.comp
    ((hrel.listFilter.comp Primrec.list_range Primrec.id).of_eq fun _ ↦ rfl)).of_eq fun n ↦ ?_
  have hle : Nat.clog 2 n ≤ n := by
    rcases eq_or_ne n 0 with rfl | _; · simp
    · exact Nat.clog_le_of_le_pow n.lt_two_pow_self.le
  have htoFin : ((List.range n).filter (fun k ↦ decide (2 ^ k < n))).toFinset =
      Finset.range (Nat.clog 2 n) := by
    ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range, ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  have hcard := congr_arg Finset.card htoFin
  rwa [List.card_toFinset, List.dedup_eq_self.mpr (List.nodup_range.filter _),
    Finset.card_range] at hcard

private lemma plainComplexitySet_inter_stringsOfLength_le :
    ∃ c : ℕ, ∀ (n : ℕ) (S : Finset (List Bool)), plainComplexitySet (S ∩ stringsOfLength n) ≤
        plainComplexitySet S + 2 * Nat.log2 (n + 2) + c := by
  let filterLen (nu : ℕ × List Bool) : List Bool :=
    encodeSortedList (((decodeSortedList nu.2).getD []).filter fun w ↦ decide (w.length = nu.1))
  have hlenRel : PrimrecRel (fun (w : List Bool) (nu : ℕ × List Bool) ↦ w.length = nu.1) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hdec : Primrec (fun nu : ℕ × List Bool ↦ (decodeSortedList nu.2).getD []) :=
    Primrec.option_getD.comp (primrec_decodeSortedList.comp Primrec.snd)
      (Primrec.const ([] : List (List Bool)))
  have hfilt : Primrec filterLen :=
    primrec_encodeSortedList.comp ((hlenRel.listFilter.comp hdec Primrec.id).of_eq fun _ ↦ rfl)
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    (unpairStrings p).elim Part.none fun nq ↦
      (univPlainMachine nq.2 []).map fun u ↦ filterLen (ofBits nq.1, u)
  have hM : IsPlainMachine M := by
    have hu : Partrec (fun p : List Bool ↦ (Part.ofOption (unpairStrings p)).bind fun nq ↦
          (univPlainMachine nq.2 []).map fun u ↦ filterLen (ofBits nq.1, u)) :=
      Partrec.bind (primrec_unpairStrings.to_comp.ofOption)
        (Partrec.map (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
            (Primrec.snd.comp Primrec.snd).to_comp (Computable.const []))
          (hfilt.comp ((primrec_ofBits.comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)).to_comp)
    refine isPlainMachine_iff.mpr ((hu.comp Primrec.fst.to_comp).of_eq fun ⟨p, _⟩ ↦ ?_)
    dsimp only [M]; cases unpairStrings p <;> simp
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨c + 3, fun n S ↦ ?_⟩
  set q := minPlainProg (encodeFinset S) []; set p := pairStrings n.bits q
  have htoFin : ((finsetSortedList S).filter fun w ↦ decide (w.length = n)).toFinset =
      S ∩ stringsOfLength n := by ext w; simp
  have henc : filterLen (n, encodeFinset S) = encodeFinset (S ∩ stringsOfLength n) := by
    dsimp only [filterLen]
    rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S),
      Option.getD_some, ← htoFin, encodeFinset_toFinset_of_pairwise
        ((pairwise_lt_finsetSortedList S).sublist List.filter_sublist)]
  have hmem : encodeFinset (S ∩ stringsOfLength n) ∈ M p [] := by
    simp only [M, p, unpairStrings_pairStrings, Option.elim_some, ofBits_bits, Part.mem_map_iff]
    exact ⟨encodeFinset S, mem_univPlainMachine_minPlainProg _ [], henc⟩
  have hle := hc p (encodeFinset (S ∩ stringsOfLength n)) hmem
  rw [← plainComplexitySet_def, length_pairStrings, length_minPlainProg, plainComplexityCond_nil,
    ← plainComplexitySet_def] at hle
  have := length_bits_le_log2_add_two_succ (le_refl n); omega

private lemma exists_total_prog_of_finset_subset :
    ∃ c : ℕ, ∀ (S₀ : Finset (List Bool)) (x : List Bool), x ∈ S₀ → ∃ P D : List Bool,
        P.length = plainComplexitySet S₀ + c ∧ D.length = Nat.clog 2 S₀.card ∧
        (∀ D' : List Bool, (univPlainMachine P D').Dom) ∧ x ∈ univPlainMachine P D := by
  let M : List Bool → List Bool →. List Bool := fun q D' ↦ (univPlainMachine q []).map fun v ↦
      let L := (decodeSortedList v).getD []
      L.getD (ofBits (D'.take (Nat.clog 2 L.length))) []
  have hM : IsPlainMachine M := by
    have hu : Partrec (fun qd : List Bool × List Bool ↦ univPlainMachine qd.1 []) :=
      Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        Primrec.fst.to_comp (Computable.const [])
    have hL : Primrec (fun v : List Bool ↦ (decodeSortedList v).getD []) :=
      Primrec.option_getD.comp primrec_decodeSortedList (Primrec.const ([] : List (List Bool)))
    have hr : Primrec (fun v : List Bool ↦ Nat.clog 2 ((decodeSortedList v).getD []).length) :=
      primrec_clog_two.comp (Primrec.list_length.comp hL)
    have hpost : Primrec₂ (fun (qd : List Bool × List Bool) (v : List Bool) ↦
        ((decodeSortedList v).getD []).getD
          (ofBits (qd.2.take (Nat.clog 2 ((decodeSortedList v).getD []).length))) []) :=
      ((Primrec.list_getD ([] : List Bool)).comp (hL.comp Primrec.snd)
        (primrec_ofBits.comp
          (Primrec.list_take.comp (hr.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))).to₂
    exact isPlainMachine_iff.mpr (Partrec.map hu hpost.to_comp)
  obtain ⟨π, hπ⟩ := universal_univPlainMachine hM
  refine ⟨π.length, fun S₀ x hx ↦ ?_⟩
  set q := minPlainProg (encodeFinset S₀) []; set r := Nat.clog 2 S₀.card
  set idx := (finsetSortedList S₀).idxOf x; set D := padBits r idx
  refine ⟨π ++ q, D, ?_, length_padBits r idx, fun D' ↦ ?_, ?_⟩
  · rw [List.length_append, length_minPlainProg, plainComplexityCond_nil,
      ← plainComplexitySet_def]; omega
  · rw [hπ]; exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (mem_univPlainMachine_minPlainProg _ [])⟩
  · rw [hπ]
    have hdec : (decodeSortedList (encodeFinset S₀)).getD [] = finsetSortedList S₀ := by
      rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S₀),
        Option.getD_some]
    have hlt_len : idx < (finsetSortedList S₀).length :=
      List.idxOf_lt_length_of_mem (mem_finsetSortedList.mpr hx)
    have hlt : idx < S₀.card := by simpa using hlt_len
    have htake : D.take (Nat.clog 2 (finsetSortedList S₀).length) = D := by
      rw [length_finsetSortedList]; exact List.take_of_length_le (length_padBits r idx).le
    have hof : ofBits (D.take (Nat.clog 2 (finsetSortedList S₀).length)) = idx := by
      rw [htake]; exact ofBits_padBits_of_lt (lt_of_lt_of_le hlt (Nat.le_pow_clog (by decide) _))
    have hval : ((decodeSortedList (encodeFinset S₀)).getD []).getD
        (ofBits (D.take (Nat.clog 2 ((decodeSortedList (encodeFinset S₀)).getD []).length))) [] =
        x := by rw [hdec, hof, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len,
        Option.getD_some, List.getElem_idxOf]
    rw [← hval]; exact Part.mem_map _ (mem_univPlainMachine_minPlainProg _ [])

private def lexLtAt (u v : List Bool) (i : ℕ) : Prop :=
  u.take i = v.take i ∧ (u[i]? = none ∨ (u[i]? = some false ∧ v[i]? = some true))

private lemma lex_lt_iff_exists_lexLtAt (u v : List Bool) :
    u < v ↔ ∃ i < v.length, lexLtAt u v i := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => change List.Lex (· < ·) [] [] ↔ _; simp
    | cons _ _ =>
      change List.Lex (· < ·) [] (_ :: _) ↔ _
      exact ⟨fun _ ↦ ⟨0, Nat.succ_pos _, by simp [lexLtAt]⟩,
        fun _ ↦ (List.Lex.nil : List.Lex (· < ·) [] (_ :: _))⟩
  | cons a us ih =>
    cases v with
    | nil => change List.Lex (· < ·) (a :: us) [] ↔ _; simp
    | cons b vs =>
      change List.Lex (· < ·) (a :: us) (b :: vs) ↔ _; refine ⟨fun h ↦ ?_, ?_⟩
      · cases h with
        | rel hab =>
          cases a <;> cases b
          · cases hab
          · exact ⟨0, Nat.succ_pos _, by simp [lexLtAt]⟩
          · cases hab
          · cases hab
        | cons hus =>
          obtain ⟨j, hj, hlex⟩ := (ih vs).mp hus
          exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa [lexLtAt] using hlex⟩
      · rintro ⟨_ | j, hi, hlex⟩
        · simp only [lexLtAt, List.take_zero, List.getElem?_cons_zero, Option.some.injEq,
            reduceCtorEq, false_or, true_and] at hlex
          rcases hlex with ⟨rfl, rfl⟩; exact List.Lex.rel (by decide)
        · simp only [lexLtAt, List.take_succ_cons, List.cons.injEq, List.getElem?_cons_succ] at hlex
          rcases hlex with ⟨⟨rfl, htake⟩, hbit⟩
          exact List.Lex.cons ((ih vs).mpr ⟨j, Nat.lt_of_succ_lt_succ hi, htake, hbit⟩)

private lemma primrecRel_listBool_lt : PrimrecRel ((· < ·) : List Bool → List Bool → Prop) := by
  have hu : Primrec (fun p : ℕ × (List Bool × List Bool) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : ℕ × (List Bool × List Bool) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hui := Primrec.list_getElem?.comp hu Primrec.fst
  have hvi := Primrec.list_getElem?.comp hv Primrec.fst
  have hR : PrimrecRel (fun (i : ℕ) (uv : List Bool × List Bool) ↦ lexLtAt uv.1 uv.2 i) :=
    (Primrec.eq.comp (Primrec.list_take.comp Primrec.fst hu)
      (Primrec.list_take.comp Primrec.fst hv)).and
      ((Primrec.eq.comp hui (Primrec.const none)).or
        ((Primrec.eq.comp hui (Primrec.const (some false))).and
          (Primrec.eq.comp hvi (Primrec.const (some true)))))
  exact ((PrimrecRel.exists_mem_list hR).comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id).of_eq
    fun ⟨u, v⟩ ↦ by simp [lex_lt_iff_exists_lexLtAt]

private def insertSorted (x : List Bool) : List (List Bool) → List (List Bool)
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

private lemma primrec_insertSorted : Primrec₂ insertSorted := by
  have hstep : Primrec (fun a : (List Bool × List (List Bool)) ×
      (List Bool × (List (List Bool) × List (List Bool))) ↦
      if a.1.1 < a.2.1 then a.1.1 :: a.2.1 :: a.2.2.1
      else if a.1.1 = a.2.1 then a.2.1 :: a.2.2.1 else a.2.1 :: a.2.2.2) := Primrec.ite
      (primrecRel_listBool_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  refine (Primrec.to₂ (Primrec.list_rec Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const ([] : List (List Bool))))
    hstep.to₂)).of_eq fun x L ↦ ?_
  induction L with | nil => rfl | cons y ys ih => simp [insertSorted, ih]

private lemma insertSorted_spec {x : List Bool} {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    (insertSorted x L).Pairwise (· < ·) ∧ (insertSorted x L).toFinset = insert x L.toFinset := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hL; obtain ⟨hpair, htoFin⟩ := ih hL.2; dsimp only [insertSorted]
    split_ifs with hlt heq
    · refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr ⟨hL.1, hL.2⟩⟩, by simp⟩
      rcases List.mem_cons.mp hz with rfl | hmem; · exact hlt
      · exact lt_trans hlt (hL.1 z hmem)
    · subst heq; refine ⟨List.pairwise_cons.mpr ⟨hL.1, hL.2⟩, ?_⟩
      ext z; simp only [List.toFinset_cons, Finset.mem_insert]; tauto
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpair⟩, ?_⟩
      · have hz' : z ∈ insert x ys.toFinset := by rwa [← htoFin, List.mem_toFinset]
        rcases Finset.mem_insert.mp hz' with rfl | hmem; · exact hyx
        · exact hL.1 z (List.mem_toFinset.mp hmem)
      · simp only [List.toFinset_cons, htoFin]; exact (Finset.insert_comm x y ys.toFinset).symm

private lemma foldr_insertSorted_spec (M : List (List Bool)) :
    (M.foldr insertSorted []).Pairwise (· < ·) ∧
      (M.foldr insertSorted []).toFinset = M.toFinset := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hpair, htoFin⟩ := insertSorted_spec ih.1; exact ⟨hpair, by simp [htoFin, ih.2]⟩

private noncomputable def progRunStage (w : List Bool) (t : ℕ) : Option (List Bool) :=
  match unpairStrings w with
  | none => none
  | some (mb, P) =>
    if (wordsOfLength (ofBits mb)).all fun D' ↦ (univPlainStep P D' t).isSome then
      some (encodeSortedList
        (((wordsOfLength (ofBits mb)).map fun D' ↦ (univPlainStep P D' t).getD []).foldr
          insertSorted []))
    else none

private lemma primrec_progRunStage : Primrec₂ progRunStage := by
  have hstep : PrimrecRel (fun (D' : List Bool) (a : (List Bool × List Bool) × ℕ) ↦
      (univPlainStep a.1.2 D' a.2).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (primrec_univPlainStep.comp
      (((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair Primrec.fst).pair
        (Primrec.snd.comp Primrec.snd)))) (Primrec.const true)
  have hall : PrimrecPred (fun a : (List Bool × List Bool) × ℕ ↦
      ∀ D' ∈ wordsOfLength (ofBits a.1.1), (univPlainStep a.1.2 D' a.2).isSome = true) :=
    ((PrimrecRel.forall_mem_list hstep).comp
      (primrec_wordsOfLength.comp (primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.id).of_eq fun _ ↦ Iff.rfl
  have hmap : Primrec (fun a : (List Bool × List Bool) × ℕ ↦
      (wordsOfLength (ofBits a.1.1)).map fun D' ↦ (univPlainStep a.1.2 D' a.2).getD []) :=
    Primrec.list_map
      (primrec_wordsOfLength.comp (primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.option_getD.comp (primrec_univPlainStep.comp
        (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).pair
          (Primrec.snd.comp Primrec.fst))) (Primrec.const ([] : List Bool))).to₂
  have hfold : Primrec (fun a : (List Bool × List Bool) × ℕ ↦
      encodeSortedList (((wordsOfLength (ofBits a.1.1)).map fun D' ↦
        (univPlainStep a.1.2 D' a.2).getD []).foldr insertSorted [])) :=
    primrec_encodeSortedList.comp (Primrec.list_foldr hmap (Primrec.const ([] : List (List Bool)))
      (primrec_insertSorted.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂)
  have hinner : Primrec₂ (fun (wt : List Bool × ℕ) (mbP : List Bool × List Bool) ↦
      if (wordsOfLength (ofBits mbP.1)).all fun D' ↦ (univPlainStep mbP.2 D' wt.2).isSome then
        some (encodeSortedList (((wordsOfLength (ofBits mbP.1)).map fun D' ↦
          (univPlainStep mbP.2 D' wt.2).getD []).foldr insertSorted []))
      else none) := ((Primrec.ite (hall.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp (hfold.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))
      (Primrec.const none)).to₂).of_eq fun wt mbP ↦ by simp only [List.all_eq_true]
  refine (Primrec.option_bind (primrec_unpairStrings.comp Primrec.fst) hinner).of_eq
    fun ⟨w, t⟩ ↦ ?_
  dsimp only [progRunStage]; cases unpairStrings w <;> simp

private lemma exists_finset_of_total_prog :
    ∃ c : ℕ, ∀ (P D x : List Bool),
      (∀ D' : List Bool, (univPlainMachine P D').Dom) → x ∈ univPlainMachine P D →
      ∃ S : Finset (List Bool),
        x ∈ S ∧ plainComplexitySet S ≤ P.length + 2 * Nat.log2 (D.length + 2) + c ∧
        S.card ≤ 2 ^ D.length := by
  let M : List Bool → List Bool →. List Bool := fun w _ ↦ Nat.rfindOpt (progRunStage w)
  have hM : IsPlainMachine M := isPlainMachine_iff.mpr (Partrec.rfindOpt
    (primrec_progRunStage.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp.to₂)
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨c + 3, fun P D x htot hxPD ↦ ?_⟩
  set m := D.length; set w := pairStrings m.bits P
  have hex_step : ∀ D' ∈ wordsOfLength m, ∃ t : ℕ, (univPlainStep P D' t).isSome = true := by
    intro D' _
    obtain ⟨t, ht⟩ := mem_univPlainMachine_iff_exists_univPlainStep.mp (Part.get_mem (htot D'))
    exact ⟨t, Option.isSome_iff_exists.mpr ⟨_, ht⟩⟩
  let tMax : ℕ := ((wordsOfLength m).map fun D' ↦
    if h : D' ∈ wordsOfLength m then Classical.choose (hex_step D' h) else 0).foldr max 0
  have hle_tMax : ∀ L : List ℕ, ∀ a ∈ L, a ≤ L.foldr max 0 := by
    intro L; induction L with
    | nil => simp
    | cons b bs ih =>
      intro a ha; rcases List.mem_cons.mp ha with rfl | hmem; · exact le_max_left _ _
      · exact (ih a hmem).trans (le_max_right _ _)
  have hall_tMax : ((wordsOfLength m).all fun D' ↦ (univPlainStep P D' tMax).isSome) = true := by
    rw [List.all_eq_true]; intro D' hD'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec (hex_step D' hD'))
    have hmem_map : Classical.choose (hex_step D' hD') ∈ (wordsOfLength m).map fun D'' ↦
        if h : D'' ∈ wordsOfLength m then Classical.choose (hex_step D'' h) else 0 :=
      List.mem_map.mpr ⟨D', hD', by simp [hD']⟩
    exact Option.isSome_iff_exists.mpr ⟨y, univPlainStep_mono (hle_tMax _ _ hmem_map) hy⟩
  have hdom : (M w []).Dom := Nat.rfindOpt_dom.mpr ⟨tMax,
    encodeSortedList (((wordsOfLength m).map fun D' ↦
      (univPlainStep P D' tMax).getD []).foldr insertSorted []),
    by simp [progRunStage, w, hall_tMax]⟩
  obtain ⟨t, ht_eq⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  simp only [progRunStage, w, unpairStrings_pairStrings, ofBits_bits] at ht_eq
  split_ifs at ht_eq with hall_t
  · injection ht_eq with hu_eq
    set L := (wordsOfLength m).map fun D' ↦ (univPlainStep P D' t).getD []; set S := L.toFinset
    obtain ⟨hpair, htoFin⟩ := foldr_insertSorted_spec L
    have hcomp : plainComplexitySet S ≤ w.length + c := by
      dsimp only [S]
      rw [plainComplexitySet_def, ← htoFin, encodeFinset_toFinset_of_pairwise hpair, hu_eq]
      exact hc w (Part.get (M w []) hdom) (Part.get_mem hdom)
    rw [length_pairStrings] at hcomp; have := length_bits_le_log2_add_two_succ (le_refl m)
    have hxS : x ∈ S := by
      have hD_mem : D ∈ wordsOfLength m := mem_wordsOfLength.mpr rfl
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall_t D hD_mem)
      obtain rfl : y = x :=
        Part.mem_unique (mem_univPlainMachine_iff_exists_univPlainStep.mpr ⟨t, hy⟩) hxPD
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨D, hD_mem, ?_⟩); rw [hy, Option.getD_some]
    have hlen_w : (wordsOfLength m).length = 2 ^ m := by
      rw [← List.toFinset_card_of_nodup (nodup_wordsOfLength m), toFinset_wordsOfLength,
        card_stringsOfLength]
    exact ⟨S, hxS, by omega,
      (List.toFinset_card_le (l := L)).trans ((List.length_map _).trans hlen_w).le⟩
  · simp at ht_eq

/-- Quantitative equivalence between Koppel's total-program $c$-sophistication
`Papers.«arxiv-2303.13185».progSophistication` and finite-set $c$-sophistication
`Papers.«arxiv-2303.13185».setSophistication` (`arXiv:2303.13185v1`, Section 2, lines 308–334). -/
theorem exists_progSophistication_equiv_setSophistication :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n → ∀ c : ℝ,
      let M := n + Nat.ceil (max c 0)
      ((singletonModelOverhead : ℝ) ≤ c →
        progSophistication (c + (c₁ : ℝ) * Real.logb 2 (M + 2) + (c₀ : ℝ)) x ≤
          setSophistication c x + c₁ * Nat.log2 (M + 2) + c₀) ∧
      (∀ P D : List Bool, (∀ D' : List Bool, (univPlainMachine P D').Dom) →
        x ∈ univPlainMachine P D → (P.length : ℝ) + (D.length : ℝ) ≤ (plainComplexity x : ℝ) + c →
        setSophistication (c + (c₁ : ℝ) * Real.logb 2 (M + 2) + (c₀ : ℝ)) x ≤
          P.length + c₁ * Nat.log2 (M + 2) + c₀) ∧
      ((∃ P D : List Bool, (∀ D' : List Bool, (univPlainMachine P D').Dom) ∧
        x ∈ univPlainMachine P D ∧
        (P.length : ℝ) + (D.length : ℝ) ≤ (plainComplexity x : ℝ) + c) →
        setSophistication (c + (c₁ : ℝ) * Real.logb 2 (M + 2) + (c₀ : ℝ)) x ≤
          progSophistication c x + c₁ * Nat.log2 (M + 2) + c₀) := by
  obtain ⟨c_filt, hc_filt⟩ := plainComplexitySet_inter_stringsOfLength_le
  obtain ⟨c_tot, hc_tot⟩ := exists_total_prog_of_finset_subset
  obtain ⟨c_run, hc_run⟩ := exists_finset_of_total_prog
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  refine ⟨2, c_filt + c_tot + c_run + 2 * c_len + 1, fun n x hxlen c ↦ ?_⟩
  dsimp only; set M := n + Nat.ceil (max c 0)
  set K := c_filt + c_tot + c_run + 2 * c_len + 1
  set EN := 2 * Nat.log2 (M + 2) + K
  set E : ℝ := (2 : ℝ) * Real.logb 2 ((M : ℝ) + 2) + (K : ℝ)
  have hEN_real : (EN : ℝ) ≤ E := by
    have hlog_M : (Nat.log2 (M + 2) : ℝ) ≤ Real.logb 2 ((M : ℝ) + 2) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := M + 2) (by omega)
    dsimp only [EN, E]; push_cast; linarith
  have hdir2 : ∀ P D : List Bool, (∀ D' : List Bool, (univPlainMachine P D').Dom) →
      x ∈ univPlainMachine P D → (P.length : ℝ) + (D.length : ℝ) ≤ (plainComplexity x : ℝ) + c →
      setSophistication (c + (2 : ℝ) * Real.logb 2 (M + 2) + (K : ℝ)) x ≤
        P.length + 2 * Nat.log2 (M + 2) + K := by
    intro P D htot hxPD hcost
    obtain ⟨S, hxS, hcompS, hcardS⟩ := hc_run P D x htot hxPD
    have hD_le : D.length ≤ M + c_len := by
      have hCx : (plainComplexity x : ℝ) ≤ (n : ℝ) + c_len := by
        have := hc_len x; rw [hxlen] at this; exact_mod_cast this
      have hc_ceil : c ≤ (Nat.ceil (max c 0) : ℝ) :=
        (le_max_left c 0).trans (Nat.le_ceil (max c 0))
      have hD_real : (D.length : ℝ) ≤ ((M + c_len : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (P.length : ℝ) := Nat.cast_nonneg _
        simp only [M, Nat.cast_add]; linarith
      exact Nat.cast_le.mp hD_real
    have hlog_D : Nat.log2 (D.length + 2) ≤ Nat.log2 (M + 2) + c_len :=
      (by simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega) :
        Nat.log2 (D.length + 2) ≤ Nat.log2 (M + c_len + 2)).trans (log2_add_const_le M c_len)
    have hSk : plainComplexitySet S ≤ P.length + 2 * Nat.log2 (M + 2) + K := by
      dsimp only [K]; omega
    have hlogS_le : Real.logb 2 S.card ≤ (D.length : ℝ) := by
      have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxS⟩)
      have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ D.length := by exact_mod_cast hcardS
      calc Real.logb 2 S.card ≤ Real.logb 2 ((2 : ℝ) ^ D.length) :=
              Real.logb_le_logb_of_le one_lt_two hpos hcast
        _ = (D.length : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hSk_real : (plainComplexitySet S : ℝ) ≤ (P.length : ℝ) + E := by
      have : (plainComplexitySet S : ℝ) ≤ (P.length : ℝ) + (EN : ℝ) := by
        have : plainComplexitySet S ≤ P.length + EN := by dsimp only [EN, K]; omega
        exact_mod_cast this
      linarith
    have hdef : optDeficiency x S ≤ c + (2 : ℝ) * Real.logb 2 ((M : ℝ) + 2) + (K : ℝ) := by
      rw [optDeficiency_def]; dsimp only [E] at hSk_real; linarith
    rw [setSophistication_def]; exact Nat.sInf_le ⟨S, hxS, hSk, hdef⟩
  refine ⟨fun hc ↦ ?_, hdir2, fun ⟨P, D, htot, hxPD, hcost⟩ ↦ ?_⟩
  · obtain ⟨S, hxS, hSk, hdef⟩ := (setSophistication_le_iff hc (setSophistication c x)).mp le_rfl
    set S₀ := S ∩ stringsOfLength n
    have hxS₀ : x ∈ S₀ := Finset.mem_inter.mpr ⟨hxS, mem_stringsOfLength.mpr hxlen⟩
    obtain ⟨P, D, hPlen, hDlen, htot, hxPD⟩ := hc_tot S₀ x hxS₀
    have hlog_n : Nat.log2 (n + 2) ≤ Nat.log2 (M + 2) := by
      simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    have hS₀_comp : plainComplexitySet S₀ ≤
        plainComplexitySet S + 2 * Nat.log2 (M + 2) + c_filt := by
      have h := hc_filt n S; change plainComplexitySet S₀ ≤ _ at h; omega
    have hP_le : P.length ≤ setSophistication c x + 2 * Nat.log2 (M + 2) + K := by
      dsimp only [K]; omega
    have hclog_le : Nat.clog 2 S₀.card ≤ Nat.clog 2 S.card :=
      Nat.clog_mono_right 2 (Finset.card_le_card Finset.inter_subset_left)
    have hclog_real : (Nat.clog 2 S.card : ℝ) ≤ Real.logb 2 S.card + 1 :=
      nat_clog_two_le_logb_add_one (Finset.card_pos.mpr ⟨x, hxS⟩)
    have hP_real : (P.length : ℝ) ≤ (plainComplexitySet S : ℝ) + E - 1 := by
      have h1 : (P.length : ℝ) ≤ (plainComplexitySet S : ℝ) + ((EN - 1 : ℕ) : ℝ) := by
        have : P.length ≤ plainComplexitySet S + (EN - 1) := by dsimp only [EN, K]; omega
        exact_mod_cast this
      have h2 : ((EN - 1 : ℕ) : ℝ) = (EN : ℝ) - 1 := by
        rw [Nat.cast_sub (by dsimp only [EN, K]; omega), Nat.cast_one]
      linarith
    have hD_real : (D.length : ℝ) ≤ Real.logb 2 S.card + 1 := by
      have : (D.length : ℝ) ≤ (Nat.clog 2 S.card : ℝ) := by exact_mod_cast hDlen.trans_le hclog_le
      linarith
    have hcost : (P.length : ℝ) + (D.length : ℝ) ≤
        (plainComplexity x : ℝ) + (c + (2 : ℝ) * Real.logb 2 ((M : ℝ) + 2) + (K : ℝ)) := by
      rw [optDeficiency_def] at hdef; dsimp only [E] at hP_real; linarith
    rw [progSophistication_def]; exact Nat.sInf_le ⟨P, D, hP_le, htot, hxPD, hcost⟩
  · obtain ⟨P₀, D₀, hP₀_len, htot₀, hxPD₀, hcost₀⟩ :=
      Nat.sInf_mem (s := {k : ℕ | ∃ P D : List Bool,
        P.length ≤ k ∧ (∀ D' : List Bool, (univPlainMachine P D').Dom) ∧
        x ∈ univPlainMachine P D ∧ (P.length : ℝ) + (D.length : ℝ) ≤ (plainComplexity x : ℝ) + c})
        ⟨P.length, P, D, le_rfl, htot, hxPD, hcost⟩
    rw [progSophistication_def]; exact (hdir2 P₀ D₀ htot₀ hxPD₀ hcost₀).trans (by omega)

end Sophistication

end Papers.arxiv_2303_13185

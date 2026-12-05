module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "On Chaitin's Heuristic
   Principle and Halting Probability", arXiv:2310.14807, https://arxiv.org/abs/2310.14807.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14807.OmegaDefs
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Topology.Instances.CantorSpace

/-!
# Part II Measure Theory: Kraft's Inequality, Dyadic Intervals, and Halting Probabilities

Formalization of the measure-theoretic foundations of Chaitin's Omega in Part II of Saeed Salehi
(joint work with Manizheh Jalilvand and Behzad Nikzad), *On Chaitin's Heuristic Principle and
Halting Probability* (`arXiv:2310.14807v8`), under standard Lean axioms.

## Main declarations
- Concrete binary string examples `str0`, `str1`, `str00`, `str01`, `str01001`, `exCodeC` and
  their Omega weights, prefix-freeness properties, and dyadic intervals.
- `Papers.arxiv_2310_14807.existsUnique_binaryWordToNat_pos`: uniqueness of binary expansions
  of positive integers.
- `Papers.arxiv_2310_14807.isNonTermBinSeq_nonTermBinExp`,
  `Papers.arxiv_2310_14807.binaryCantorToReal_nonTermBinExp`,
  `Papers.arxiv_2310_14807.eq_nonTermBinExp_of_isNonTermBinSeq`,
  `Papers.arxiv_2310_14807.mem_dyadicIoc_iff_hasBinPrefix`: uniqueness of non-terminating binary
  expansions on `(0, 1]` and prefix characterization of `dyadicIoc`.
- `Papers.arxiv_2310_14807.dyadicIoc_subset_Ioc`, `Papers.arxiv_2310_14807.volume_dyadicIoc`,
  `Papers.arxiv_2310_14807.disjoint_dyadicIoc`,
  `Papers.arxiv_2310_14807.volume_biUnion_dyadicIoc_of_isPrefixFree`: geometric properties of
  dyadic intervals and additivity for prefix-free sets.
- `Papers.arxiv_2310_14807.kraft_inequality`, `Papers.arxiv_2310_14807.not_converse_kraft`:
  Kraft's inequality and failure of its converse.
- `Papers.arxiv_2310_14807.omegaVal_lt_one_of_exists_incomparable`,
  `Papers.arxiv_2310_14807.omegaVal_partrecPrograms_lt_one`,
  `Papers.arxiv_2310_14807.isProbabilityMeasure_mhoMeasure`: strict inequality `Ω_P < 1` and
  the normalized program probability measure `℧`.
- `Papers.arxiv_2310_14807.unitIocMeasure_hasBinPrefix_singleton`,
  `Papers.arxiv_2310_14807.unitIocMeasure_hasBinPrefix_set`,
  `Papers.arxiv_2310_14807.unitIocMeasure_hasBinPrefix_of_isPrefixFree`,
  `Papers.arxiv_2310_14807.unitIocMeasure_hasBinPrefix_partrecHalting`: probabilistic
  interpretation of `Ω_S` and Chaitin's `Ω` on `(0, 1]`.

## Source correspondence
- `ex:omega-s`, `ex:prefixf`, `ex:base2`, `rem:base2`, `def:iell`, `ex:iell`, `lem:big`,
  `prop:kraft`, `lem:pi`, `def:mho`, `lem:prob`, and `cor:prob` in
  `arxiv-CHP+Omega-zml.tex` (`arXiv:2310.14807v8`).
-/

public section

namespace Papers.arxiv_2310_14807

open MeasureTheory Set

/-! ### Helper Lemmas on `omegaVal` -/

lemma omegaVal_union_of_disjoint {S T : Set BinString} (h : Disjoint S T) :
    omegaVal (S ∪ T) = omegaVal S + omegaVal T := by
  rw [← omegaMeasure_apply, ← omegaMeasure_apply, ← omegaMeasure_apply,
    measure_union h MeasurableSet.of_discrete]

lemma omegaVal_insert_of_notMem {σ : BinString} {S : Set BinString} (h : σ ∉ S) :
    omegaVal (insert σ S) = (2 : ENNReal)⁻¹ ^ σ.val.length + omegaVal S := by
  rw [← singleton_union, omegaVal_union_of_disjoint (disjoint_singleton_left.mpr h),
    omegaVal_singleton]

lemma omegaVal_pos_of_nonempty {S : Set BinString} (hS : S.Nonempty) : 0 < omegaVal S := by
  rcases hS with ⟨σ, hσ⟩
  have h1 : (0 : ENNReal) < (2 : ENNReal)⁻¹ ^ σ.val.length :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  have h2 : omegaVal {σ} ≤ omegaVal S := omegaVal_mono (singleton_subset_iff.mpr hσ)
  rw [omegaVal_singleton] at h2
  exact lt_of_lt_of_le h1 h2

/-! ### Concrete Binary String Examples -/

/-- The single-bit string `0`. -/
def str0 : BinString := ⟨[false], List.cons_ne_nil _ _⟩

lemma str0_def : str0 = ⟨[false], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str0_val : str0.val = [false] := by rfl

/-- The single-bit string `1`. -/
def str1 : BinString := ⟨[true], List.cons_ne_nil _ _⟩

lemma str1_def : str1 = ⟨[true], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str1_val : str1.val = [true] := by rfl

/-- The two-bit string `00`. -/
def str00 : BinString := ⟨[false, false], List.cons_ne_nil _ _⟩

lemma str00_def : str00 = ⟨[false, false], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str00_val : str00.val = [false, false] := by rfl

/-- The two-bit string `01`. -/
def str01 : BinString := ⟨[false, true], List.cons_ne_nil _ _⟩

lemma str01_def : str01 = ⟨[false, true], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str01_val : str01.val = [false, true] := by rfl

/-- The five-bit string `01001`. -/
def str01001 : BinString := ⟨[false, true, false, false, true], List.cons_ne_nil _ _⟩

lemma str01001_def : str01001 = ⟨[false, true, false, false, true], List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma str01001_val : str01001.val = [false, true, false, false, true] := by rfl

/-- The `n`-th word `0 1^n 0` in the infinite prefix-free code `C`. -/
def exCodeSeq (n : ℕ) : BinString :=
  ⟨false :: (List.replicate n true ++ [false]), List.cons_ne_nil _ _⟩

lemma exCodeSeq_def (n : ℕ) :
    exCodeSeq n = ⟨false :: (List.replicate n true ++ [false]), List.cons_ne_nil _ _⟩ := by rfl

@[simp]
lemma exCodeSeq_val (n : ℕ) :
    (exCodeSeq n).val = false :: (List.replicate n true ++ [false]) := by rfl

/-- The infinite prefix-free code `C = {1, 00, 010, 0110, 01110, ...}`. -/
def exCodeC : Set BinString :=
  {str1} ∪ Set.range exCodeSeq

lemma exCodeC_def : exCodeC = {str1} ∪ Set.range exCodeSeq := by rfl

private lemma exCodeSeq_length (n : ℕ) : (exCodeSeq n).val.length = n + 2 := by
  simp [exCodeSeq_val]

private lemma exCodeSeq_injective : Function.Injective exCodeSeq := by
  intro m n h
  have hlen := congrArg (fun σ : BinString ↦ σ.val.length) h
  rw [exCodeSeq_length, exCodeSeq_length] at hlen
  omega

private lemma ennreal_inv_two_eq_two_div_four : (2 : ENNReal)⁻¹ = 2 / 4 := by
  rw [div_eq_mul_inv, show (4 : ENNReal) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private lemma ennreal_inv_two_sq : (2 : ENNReal)⁻¹ ^ 2 = 1 / 4 := by
  rw [pow_two, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num [div_eq_mul_inv]

/-- Omega weight of `{0}` is `1/2`. -/
theorem omegaVal_singleton_str0 : omegaVal {str0} = 2⁻¹ := by
  rw [omegaVal_singleton]; simp

/-- Omega weight of `{0, 00}` is `3/4`. -/
theorem omegaVal_pair_str0_str00 : omegaVal ({str0, str00} : Set BinString) = 3 / 4 := by
  have hne : str0 ∉ ({str00} : Set BinString) := fun h ↦ by
    have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  rw [omegaVal_insert_of_notMem hne, omegaVal_singleton]
  simp only [str0_val, str00_val, List.length_cons, List.length_nil, Nat.reduceAdd, pow_one]
  rw [ennreal_inv_two_sq, ennreal_inv_two_eq_two_div_four, ← ENNReal.add_div]
  norm_num

/-- Omega weight of `{1, 00}` is `3/4`. -/
theorem omegaVal_pair_str1_str00 : omegaVal ({str1, str00} : Set BinString) = 3 / 4 := by
  have hne : str1 ∉ ({str00} : Set BinString) := fun h ↦ by
    have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  rw [omegaVal_insert_of_notMem hne, omegaVal_singleton]
  simp only [str1_val, str00_val, List.length_cons, List.length_nil, Nat.reduceAdd, pow_one]
  rw [ennreal_inv_two_sq, ennreal_inv_two_eq_two_div_four, ← ENNReal.add_div]
  norm_num

/-- Omega weight of `{0, 1, 00}` is `5/4`. -/
theorem omegaVal_triple_str0_str1_str00 :
    omegaVal ({str0, str1, str00} : Set BinString) = 5 / 4 := by
  have hne : str0 ∉ ({str1, str00} : Set BinString) := by
    rintro (h | h)
    · have := congrArg BinString.val h; simp at this
    · have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  rw [omegaVal_insert_of_notMem hne, omegaVal_pair_str1_str00]
  simp only [str0_val, List.length_cons, List.length_nil, Nat.reduceAdd, pow_one]
  rw [ennreal_inv_two_eq_two_div_four, ← ENNReal.add_div]
  norm_num

/-- Omega weight of the infinite prefix-free code `C` is `1`. -/
theorem omegaVal_exCodeC : omegaVal exCodeC = 1 := by
  rw [exCodeC_def]
  have hdisj : Disjoint ({str1} : Set BinString) (Set.range exCodeSeq) := by
    rw [disjoint_singleton_left]
    rintro ⟨n, hn⟩
    have hlen := congrArg (fun σ : BinString ↦ σ.val.length) hn
    rw [exCodeSeq_length] at hlen; simp at hlen
  rw [omegaVal_union_of_disjoint hdisj, omegaVal_singleton]
  have hrange : omegaVal (Set.range exCodeSeq) = ∑' n : ℕ, (2 : ENNReal)⁻¹ ^ (n + 2) := by
    rw [omegaVal_def]
    let e : ℕ ≃ Set.range exCodeSeq := Equiv.ofInjective exCodeSeq exCodeSeq_injective
    rw [← e.tsum_eq]
    congr 1 with n
    simp [e]
  have hgeom : (∑' n : ℕ, (2 : ENNReal)⁻¹ ^ (n + 2)) = (2 : ENNReal)⁻¹ := by
    have hpow : (fun n : ℕ ↦ (2 : ENNReal)⁻¹ ^ (n + 2)) =
        fun n : ℕ ↦ (2 : ENNReal)⁻¹ ^ 2 * (2 : ENNReal)⁻¹ ^ n :=
      funext fun n ↦ by rw [add_comm, pow_add]
    rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_two, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  rw [hrange, hgeom]
  simp only [str1_val, List.length_cons, List.length_nil, Nat.reduceAdd, pow_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- `{0}` is prefix-free. -/
theorem isPrefixFree_singleton_str0 : BinString.IsPrefixFree {str0} := by
  rw [BinString.isPrefixFree_iff]
  rintro σ rfl τ rfl _; rfl

/-- `{1, 00}` is prefix-free. -/
theorem isPrefixFree_pair_str1_str00 :
    BinString.IsPrefixFree ({str1, str00} : Set BinString) := by
  rw [BinString.isPrefixFree_iff]
  rintro σ (rfl | hσ) τ (rfl | hτ) hpre
  · rfl
  · rw [mem_singleton_iff.mp hτ] at hpre; simp at hpre
  · rw [mem_singleton_iff.mp hσ] at hpre; simp at hpre
  · rw [mem_singleton_iff.mp hσ, mem_singleton_iff.mp hτ]

/-- The infinite code `C = {1, 00, 010, 0110, ...}` is prefix-free. -/
theorem isPrefixFree_exCodeC : BinString.IsPrefixFree exCodeC := by
  rw [BinString.isPrefixFree_iff]
  rintro σ (rfl | ⟨m, rfl⟩) τ (rfl | ⟨n, rfl⟩) hpre
  · rfl
  · simp [exCodeSeq_val] at hpre
  · simp [exCodeSeq_val] at hpre
  · have hle : m ≤ n := by
      have := hpre.length_le; rw [exCodeSeq_length, exCodeSeq_length] at this; omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      rcases hpre with ⟨t, ht⟩
      have hidx := congrArg (fun l : List Bool ↦ l[m + 1]?) ht
      have hleft : ((exCodeSeq m).val ++ t)[m + 1]? = some false := by
        rw [List.getElem?_append_left (by rw [exCodeSeq_length]; omega)]
        simp [exCodeSeq_val]
      have hright : (exCodeSeq n).val[m + 1]? = some true := by
        rw [exCodeSeq_val, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
        simp [hlt]
      rw [hleft, hright] at hidx; cases hidx

/-- `{0, 1, 00}` is not prefix-free because `0` is a proper prefix of `00`. -/
theorem not_isPrefixFree_triple_str0_str1_str00 :
    ¬ BinString.IsPrefixFree ({str0, str1, str00} : Set BinString) := fun hpf ↦ by
  have hval := congrArg BinString.val
    (BinString.isPrefixFree_iff.mp hpf str0 (by simp) str00 (by simp) ⟨[false], by simp⟩)
  simp at hval

/-- `{0, 00}` is not prefix-free because `0` is a proper prefix of `00`. -/
theorem not_isPrefixFree_pair_str0_str00 :
    ¬ BinString.IsPrefixFree ({str0, str00} : Set BinString) := fun hpf ↦ by
  have hval := congrArg BinString.val
    (BinString.isPrefixFree_iff.mp hpf str0 (by simp) str00 (by simp) ⟨[false], by simp⟩)
  simp at hval

/-- The class of prefix-free sets is not closed under disjoint unions. -/
theorem not_closed_disjoint_union_isPrefixFree :
    ∃ A B : Set BinString, Disjoint A B ∧ BinString.IsPrefixFree A ∧
      BinString.IsPrefixFree B ∧ ¬ BinString.IsPrefixFree (A ∪ B) := by
  refine ⟨{str0}, {str1, str00}, ?_, isPrefixFree_singleton_str0,
    isPrefixFree_pair_str1_str00, ?_⟩
  · rw [disjoint_singleton_left]
    rintro (h | h)
    · have := congrArg BinString.val h; simp at this
    · have := congrArg BinString.val (mem_singleton_iff.mp h); simp at this
  · simpa [singleton_union] using not_isPrefixFree_triple_str0_str1_str00

/-! ### Binary Expansion Uniqueness and Characterization of `dyadicIoc` -/

private lemma binaryWordToNat_eq_of_length_eq :
    ∀ {w₁ w₂ : List Bool}, w₁.length = w₂.length →
      MeasureTheory.binaryWordToNat w₁ = MeasureTheory.binaryWordToNat w₂ → w₁ = w₂
  | [], [], _, _ => rfl
  | b₁ :: t₁, b₂ :: t₂, hlen, hval => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_cons, hlen] at hval
    have h₁ : MeasureTheory.binaryWordToNat t₁ < 2 ^ t₂.length := by
      rw [← hlen]; exact MeasureTheory.binaryWordToNat_lt_two_pow t₁
    have h₂ := MeasureTheory.binaryWordToNat_lt_two_pow t₂
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
    subst hb
    have ht : MeasureTheory.binaryWordToNat t₁ = MeasureTheory.binaryWordToNat t₂ := by
      cases b₁ <;> simp at hval <;> omega
    rw [binaryWordToNat_eq_of_length_eq hlen ht]

/-- Every positive integer has a unique base-2 representation starting with `1`. -/
theorem existsUnique_binaryWordToNat_pos (n : ℕ+) :
    ∃! w : List Bool, MeasureTheory.binaryWordToNat (true :: w) = (n : ℕ) := by
  have hex : ∀ m : ℕ, 0 < m → ∃ w : List Bool, MeasureTheory.binaryWordToNat (true :: w) = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases h1 : m = 1
      · subst h1
        exact ⟨[], by simp [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil]⟩
      · rcases ih (m / 2) (by omega) (by omega) with ⟨w', hw'⟩
        refine ⟨w' ++ [decide (m % 2 = 1)], ?_⟩
        rw [← List.cons_append, MeasureTheory.binaryWordToNat_append_singleton, hw']
        by_cases hmod : m % 2 = 1 <;> simp [hmod] <;> omega
  rcases hex n.1 n.2 with ⟨w, hw⟩
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  have heq : MeasureTheory.binaryWordToNat (true :: w') =
      MeasureTheory.binaryWordToNat (true :: w) := hw'.trans hw.symm
  have hbound : ∀ u : List Bool,
      2 ^ u.length ≤ MeasureTheory.binaryWordToNat (true :: u) ∧
        MeasureTheory.binaryWordToNat (true :: u) < 2 ^ (u.length + 1) := fun u ↦ by
    rw [MeasureTheory.binaryWordToNat_cons]
    simp only [↓reduceIte, one_mul, pow_succ]
    have := MeasureTheory.binaryWordToNat_lt_two_pow u; omega
  have hlen : w'.length = w.length := by
    rcases lt_trichotomy w'.length w.length with hlt | heql | hgt
    · have := (hbound w').2; have := (hbound w).1
      have : 2 ^ (w'.length + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · exact heql
    · have := (hbound w).2; have := (hbound w').1
      have : 2 ^ (w.length + 1) ≤ 2 ^ w'.length := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  exact (List.cons.inj (binaryWordToNat_eq_of_length_eq (by simp [hlen]) heq)).2

/-- Binary expansion example: `9 = ((1001))₂`. -/
theorem binaryWordToNat_nine :
    MeasureTheory.binaryWordToNat [true, false, false, true] = 9 := by
  simp [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil]

/-- Binary expansion example: `26 = ((11010))₂`. -/
theorem binaryWordToNat_twentySix :
    MeasureTheory.binaryWordToNat [true, true, false, true, false] = 26 := by
  simp [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil]

/-- Binary expansion example: `41 = ((101001))₂`. -/
theorem binaryWordToNat_fortyOne :
    MeasureTheory.binaryWordToNat [true, false, true, false, false, true] = 41 := by
  simp [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil]

private lemma ceil_two_pow_mul_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    1 ≤ Nat.ceil ((2 : ℝ) ^ n * α) := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hle := Nat.le_ceil ((2 : ℝ) ^ n * α)
  rw [h0, Nat.cast_zero] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * α := by positivity
  linarith

private lemma ceil_sub_one_lt_and_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ((Nat.ceil ((2 : ℝ) ^ n * α) - 1 : ℕ) : ℝ) < (2 : ℝ) ^ n * α ∧
      (2 : ℝ) ^ n * α ≤ ((Nat.ceil ((2 : ℝ) ^ n * α) - 1 : ℕ) : ℝ) + 1 := by
  have hpos := ceil_two_pow_mul_pos hα n
  refine ⟨by rw [← Nat.lt_ceil]; omega, ?_⟩
  have hle := Nat.le_ceil ((2 : ℝ) ^ n * α)
  have hcast : ((Nat.ceil ((2 : ℝ) ^ n * α) - 1 : ℕ) : ℝ) + 1 =
      (Nat.ceil ((2 : ℝ) ^ n * α) : ℝ) := by rw [Nat.cast_sub hpos, Nat.cast_one]; ring
  linarith

private lemma ceil_sub_one_eq_iff {α : ℝ} (hα : 0 < α) {n k : ℕ} :
    Nat.ceil ((2 : ℝ) ^ n * α) - 1 = k ↔
      (k : ℝ) < (2 : ℝ) ^ n * α ∧ (2 : ℝ) ^ n * α ≤ (k : ℝ) + 1 := by
  have hpos := ceil_two_pow_mul_pos hα n
  refine ⟨fun h ↦ h ▸ ceil_sub_one_lt_and_le hα n, fun ⟨hlt, hle⟩ ↦ ?_⟩
  have h1 : Nat.ceil ((2 : ℝ) ^ n * α) ≤ k + 1 := Nat.ceil_le.mpr (by exact_mod_cast hle)
  have h2 : k < Nat.ceil ((2 : ℝ) ^ n * α) := Nat.lt_ceil.mpr hlt
  omega

private lemma ceil_sub_one_succ {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Nat.ceil ((2 : ℝ) ^ (n + 1) * α) - 1 =
      2 * (Nat.ceil ((2 : ℝ) ^ n * α) - 1) + if nonTermBinExp α n then 1 else 0 := by
  set c := Nat.ceil ((2 : ℝ) ^ n * α) - 1
  set c' := Nat.ceil ((2 : ℝ) ^ (n + 1) * α) - 1
  have ⟨hc_lt, hc_le⟩ := ceil_sub_one_lt_and_le hα n
  have ⟨hc'_lt, hc'_le⟩ := ceil_sub_one_lt_and_le hα (n + 1)
  have hmul : (2 : ℝ) ^ (n + 1) * α = 2 * ((2 : ℝ) ^ n * α) := by ring
  have hlo : 2 * c ≤ c' := by
    by_contra h; push Not at h
    have hcast : (c' : ℝ) + 1 ≤ (2 * c : ℕ) := by exact_mod_cast h
    push_cast at hcast; linarith
  have hhi : c' ≤ 2 * c + 1 := by
    by_contra h; push Not at h
    have hcast : (2 * c + 2 : ℕ) ≤ (c' : ℝ) := by exact_mod_cast h
    push_cast at hcast; linarith
  rw [nonTermBinExp_def]
  change c' = 2 * c + if decide (c' % 2 = 1) then 1 else 0
  rcases (show c' = 2 * c ∨ c' = 2 * c + 1 by omega) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma binaryWordToNat_ofFn_nonTermBinExp {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    MeasureTheory.binaryWordToNat (List.ofFn fun i : Fin n ↦ nonTermBinExp α i.1) =
      Nat.ceil ((2 : ℝ) ^ n * α) - 1 := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, MeasureTheory.binaryWordToNat_nil, pow_zero, one_mul]
    have h1 : 1 ≤ Nat.ceil α := by simpa using ceil_two_pow_mul_pos hα.1 0
    have h2 : Nat.ceil α ≤ 1 := Nat.ceil_le.mpr (by simpa using hα.2)
    omega
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, MeasureTheory.binaryWordToNat_append_singleton,
      Fin.val_last]
    simp_rw [Fin.val_castSucc]
    rw [ih, ceil_sub_one_succ hα.1 n]

/-- The canonical binary expansion `nonTermBinExp α` of any `α ∈ (0, 1]` is non-terminating. -/
theorem isNonTermBinSeq_nonTermBinExp {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsNonTermBinSeq (nonTermBinExp α) := by
  rw [isNonTermBinSeq_iff]
  intro N
  by_contra hno
  push Not at hno
  have hfalse : ∀ k ≥ N, nonTermBinExp α k = false := fun k hk ↦ Bool.eq_false_iff.mpr (hno k hk)
  have hstep : ∀ m : ℕ, Nat.ceil ((2 : ℝ) ^ (N + m) * α) - 1 =
      2 ^ m * (Nat.ceil ((2 : ℝ) ^ N * α) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, ceil_sub_one_succ hα.1 (N + m), hfalse (N + m) (Nat.le_add_right N m)]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]; ring
  set cN := Nat.ceil ((2 : ℝ) ^ N * α) - 1
  have hdiff_pos : (0 : ℝ) < (2 : ℝ) ^ N * α - cN := by
    linarith [(ceil_sub_one_lt_and_le hα.1 N).1]
  obtain ⟨m, hm⟩ := exists_nat_gt (((2 : ℝ) ^ N * α - cN)⁻¹)
  have hpow_gt : ((2 : ℝ) ^ N * α - cN)⁻¹ < (2 : ℝ) ^ m :=
    lt_trans hm (by exact_mod_cast Nat.lt_two_pow_self (n := m))
  have hbound := (ceil_sub_one_lt_and_le hα.1 (N + m)).2
  rw [hstep m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ (N + m) * α = (2 : ℝ) ^ m * ((2 : ℝ) ^ N * α) by rw [pow_add]; ring] at hbound
  have h2 := (inv_lt_iff_one_lt_mul₀ hdiff_pos).mp hpow_gt
  linarith

/-- The canonical non-terminating binary expansion of `α ∈ (0, 1]` sums to `α`. -/
theorem binaryCantorToReal_nonTermBinExp {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    MeasureTheory.binaryCantorToReal (nonTermBinExp α) = α := by
  by_contra hne
  have hpos : 0 < |MeasureTheory.binaryCantorToReal (nonTermBinExp α) - α| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (|MeasureTheory.binaryCantorToReal (nonTermBinExp α) - α|⁻¹)
  have hpow_gt : |MeasureTheory.binaryCantorToReal (nonTermBinExp α) - α|⁻¹ < (2 : ℝ) ^ n :=
    lt_trans hn (by exact_mod_cast Nat.lt_two_pow_self (n := n))
  set w := List.ofFn fun i : Fin n ↦ nonTermBinExp α i.1
  have hmem : nonTermBinExp α ∈ PiNat.wordCylinder w := by
    rw [PiNat.mem_wordCylinder_iff]; intro i hi; simp [w]
  have hdecomp := MeasureTheory.binaryCantorToReal_of_mem_wordCylinder hmem
  rw [show w.length = n from List.length_ofFn, binaryWordToNat_ofFn_nonTermBinExp hα n] at hdecomp
  have htail := MeasureTheory.binaryCantorToReal_mem_Icc
    ((TauCeti.Probability.shift Bool)^[n] (nonTermBinExp α))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have ⟨hc_lt, hc_le⟩ := ceil_sub_one_lt_and_le hα.1 n
  set c := (Nat.ceil ((2 : ℝ) ^ n * α) - 1 : ℕ)
  have hα_lo : (c : ℝ) / (2 : ℝ) ^ n < α := (div_lt_iff₀ h2pos).mpr (by linarith)
  have hα_hi : α ≤ ((c : ℝ) + 1) / (2 : ℝ) ^ n := (le_div_iff₀ h2pos).mpr (by linarith)
  have hx_lo : (c : ℝ) / (2 : ℝ) ^ n ≤ MeasureTheory.binaryCantorToReal (nonTermBinExp α) := by
    rw [hdecomp]; linarith [div_nonneg htail.1 h2pos.le]
  have hx_hi : MeasureTheory.binaryCantorToReal (nonTermBinExp α) ≤
      ((c : ℝ) + 1) / (2 : ℝ) ^ n := by
    rw [hdecomp, add_div]; linarith [div_le_div_of_nonneg_right htail.2 h2pos.le]
  have habs : |MeasureTheory.binaryCantorToReal (nonTermBinExp α) - α| ≤ 1 / (2 : ℝ) ^ n := by
    rw [abs_le]
    have hdiff : ((c : ℝ) + 1) / (2 : ℝ) ^ n - (c : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
      rw [← sub_div]; ring
    constructor <;> linarith
  have h1 := (le_div_iff₀ h2pos).mp habs
  have h2 := (inv_lt_iff_one_lt_mul₀ hpos).mp hpow_gt
  linarith

private lemma binaryCantorToReal_pos_of_exists_true {x : ℕ → Bool} {k : ℕ} (hk : x k = true) :
    0 < MeasureTheory.binaryCantorToReal x := by
  rw [MeasureTheory.binaryCantorToReal_apply]
  set a : ℕ → Fin 2 := fun n ↦ if x n then 1 else 0
  have hsum_le := Real.sum_ofDigitsTerm_le_ofDigits a (k + 1)
  have hterm_le : Real.ofDigitsTerm a k ≤ ∑ i ∈ Finset.range (k + 1), Real.ofDigitsTerm a i :=
    Finset.single_le_sum (fun i _ ↦ by simp only [Real.ofDigitsTerm]; positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hterm_pos : 0 < Real.ofDigitsTerm a k := by
    simp only [Real.ofDigitsTerm, a, hk, ↓reduceIte, Fin.val_one, Nat.cast_one, one_mul]
    positivity
  linarith

/-- Every non-terminating binary sequence evaluates into `(0, 1]`. -/
theorem binaryCantorToReal_mem_Ioc_of_isNonTermBinSeq {x : ℕ → Bool} (hx : IsNonTermBinSeq x) :
    MeasureTheory.binaryCantorToReal x ∈ Set.Ioc (0 : ℝ) 1 := by
  rcases (isNonTermBinSeq_iff.mp hx) 0 with ⟨k, _, hk⟩
  exact ⟨binaryCantorToReal_pos_of_exists_true hk, (MeasureTheory.binaryCantorToReal_mem_Icc x).2⟩

private lemma shift_iterate_apply {A : Type*} (n : ℕ) (x : ℕ → A) (k : ℕ) :
    ((TauCeti.Probability.shift A)^[n] x) k = x (k + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    change x (k + n + 1) = x (k + (n + 1))
    rw [add_assoc]

/-- Uniqueness of non-terminating binary expansions on `(0, 1]`: any non-terminating sequence
evaluating to `α` equals `nonTermBinExp α`. -/
theorem eq_nonTermBinExp_of_isNonTermBinSeq {x : ℕ → Bool} {α : ℝ}
    (hx : IsNonTermBinSeq x) (hval : MeasureTheory.binaryCantorToReal x = α) :
    x = nonTermBinExp α := by
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := hval ▸ binaryCantorToReal_mem_Ioc_of_isNonTermBinSeq hx
  funext k
  set n := k + 1
  set vx : List Bool := List.ofFn fun i : Fin n ↦ x i.1
  set vα : List Bool := List.ofFn fun i : Fin n ↦ nonTermBinExp α i.1
  have hmem : x ∈ PiNat.wordCylinder vx := by
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    have hi' : i < n := by rw [List.length_ofFn] at hi; exact hi
    change x i = (List.ofFn fun j : Fin n ↦ x j.1)[i]
    rw [List.getElem_ofFn]
  have hdecomp := MeasureTheory.binaryCantorToReal_of_mem_wordCylinder hmem
  rw [hval, show vx.length = n from List.length_ofFn] at hdecomp
  have htail_pos :
      0 < MeasureTheory.binaryCantorToReal ((TauCeti.Probability.shift Bool)^[n] x) := by
    rcases (isNonTermBinSeq_iff.mp hx) n with ⟨m, hm, hmx⟩
    refine binaryCantorToReal_pos_of_exists_true (k := m - n) ?_
    rw [shift_iterate_apply, Nat.sub_add_cancel hm]; exact hmx
  have htail_le :
      MeasureTheory.binaryCantorToReal ((TauCeti.Probability.shift Bool)^[n] x) ≤ 1 :=
    (MeasureTheory.binaryCantorToReal_mem_Icc _).2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbounds : (MeasureTheory.binaryWordToNat vx : ℝ) < (2 : ℝ) ^ n * α ∧
      (2 : ℝ) ^ n * α ≤ (MeasureTheory.binaryWordToNat vx : ℝ) + 1 := by
    have hmul : (2 : ℝ) ^ n * α =
        (MeasureTheory.binaryWordToNat vx : ℝ) +
          MeasureTheory.binaryCantorToReal ((TauCeti.Probability.shift Bool)^[n] x) := by
      rw [hdecomp]; field_simp [h2pos.ne']
    constructor <;> linarith
  have hnat_eq : MeasureTheory.binaryWordToNat vx = MeasureTheory.binaryWordToNat vα := by
    rw [binaryWordToNat_ofFn_nonTermBinExp hα n]
    exact ((ceil_sub_one_eq_iff hα.1).mpr hbounds).symm
  have hlist_eq : vx = vα := binaryWordToNat_eq_of_length_eq (by simp [vx, vα]) hnat_eq
  have hget := congrArg (fun l : List Bool ↦ l[k]?) hlist_eq
  have hk_vx : k < vx.length := by simp [vx, n]
  have hk_vα : k < vα.length := by simp [vα, n]
  rw [List.getElem?_eq_getElem hk_vx, List.getElem?_eq_getElem hk_vα] at hget
  have hget' := Option.some.inj hget
  change (List.ofFn fun i : Fin n ↦ x i.1)[k] =
      (List.ofFn fun i : Fin n ↦ nonTermBinExp α i.1)[k] at hget'
  simpa only [List.getElem_ofFn] using hget'

/-- Every real number `α ∈ (0, 1]` has a unique non-terminating binary expansion. -/
theorem existsUnique_nonTermBinSeq {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! x : ℕ → Bool, IsNonTermBinSeq x ∧ MeasureTheory.binaryCantorToReal x = α :=
  ⟨nonTermBinExp α, ⟨isNonTermBinSeq_nonTermBinExp hα, binaryCantorToReal_nonTermBinExp hα⟩,
    fun _ ⟨hx, hval⟩ ↦ eq_nonTermBinExp_of_isNonTermBinSeq hx hval⟩

/-- A real number `α ∈ (0, 1]` lies in `dyadicIoc σ` iff `σ` is a prefix of its canonical
non-terminating binary expansion `nonTermBinExp α`. -/
theorem mem_dyadicIoc_iff_hasBinPrefix {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (σ : BinString) :
    α ∈ dyadicIoc σ ↔ HasBinPrefix (nonTermBinExp α) σ := by
  rw [dyadicIoc_def, Set.mem_Ioc, hasBinPrefix_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ σ.val.length := by positivity
  rw [div_lt_iff₀ h2pos, le_div_iff₀ h2pos, mul_comm α ((2 : ℝ) ^ σ.val.length),
    ← ceil_sub_one_eq_iff hα.1, ← binaryWordToNat_ofFn_nonTermBinExp hα σ.val.length]
  exact ⟨fun h ↦ binaryWordToNat_eq_of_length_eq (by simp) h, fun h ↦ by rw [h]⟩

/-! ### Geometric Properties of Dyadic Intervals and Concrete Interval Examples -/

/-- Every dyadic interval `I_σ` is a subset of `(0, 1]`. -/
theorem dyadicIoc_subset_Ioc (σ : BinString) : dyadicIoc σ ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro α hα
  rw [dyadicIoc_def, Set.mem_Ioc] at hα
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ σ.val.length := by positivity
  have h0 : (0 : ℝ) ≤ (MeasureTheory.binaryWordToNat σ.val : ℝ) / (2 : ℝ) ^ σ.val.length :=
    div_nonneg (Nat.cast_nonneg _) h2pos.le
  have h1 : ((MeasureTheory.binaryWordToNat σ.val : ℝ) + 1) / (2 : ℝ) ^ σ.val.length ≤ 1 := by
    rw [div_le_one h2pos]
    exact_mod_cast MeasureTheory.binaryWordToNat_lt_two_pow σ.val
  exact ⟨lt_of_le_of_lt h0 hα.1, le_trans hα.2 h1⟩

/-- Removing `1` from `I_σ` yields a subset of `(0, 1)`. -/
theorem dyadicIoc_sdiff_one_subset_Ioo (σ : BinString) :
    dyadicIoc σ \ {1} ⊆ Set.Ioo (0 : ℝ) 1 := by
  rintro α ⟨hα, hne⟩
  have hmem := dyadicIoc_subset_Ioc σ hα
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 (mem_singleton_iff.not.mp hne)⟩

/-- The Lebesgue measure of `I_σ` equals `2^{-|σ|}`. -/
theorem volume_dyadicIoc (σ : BinString) :
    volume (dyadicIoc σ) = (2 : ENNReal)⁻¹ ^ σ.val.length := by
  rw [dyadicIoc_def, Real.volume_Ioc]
  have hsub : ((MeasureTheory.binaryWordToNat σ.val : ℝ) + 1) / (2 : ℝ) ^ σ.val.length -
      (MeasureTheory.binaryWordToNat σ.val : ℝ) / (2 : ℝ) ^ σ.val.length =
      ((2 : ℝ)⁻¹) ^ σ.val.length := by
    rw [← sub_div, add_sub_cancel_left, one_div, inv_pow]
  rw [hsub, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Incomparable binary strings have disjoint dyadic intervals. -/
theorem disjoint_dyadicIoc {σ σ' : BinString}
    (h₁ : ¬ (σ.val <+: σ'.val)) (h₂ : ¬ (σ'.val <+: σ.val)) :
    Disjoint (dyadicIoc σ) (dyadicIoc σ') := by
  rw [Set.disjoint_left]
  intro α hα hα'
  have hIoc := dyadicIoc_subset_Ioc σ hα
  have hc₁ : nonTermBinExp α ∈ PiNat.wordCylinder σ.val := by
    rw [PiNat.mem_wordCylinder_iff]
    exact fun i hi ↦ (hasBinPrefix_iff.mp ((mem_dyadicIoc_iff_hasBinPrefix hIoc σ).mp hα)) ⟨i, hi⟩
  have hc₂ : nonTermBinExp α ∈ PiNat.wordCylinder σ'.val := by
    rw [PiNat.mem_wordCylinder_iff]
    exact fun i hi ↦
      (hasBinPrefix_iff.mp ((mem_dyadicIoc_iff_hasBinPrefix hIoc σ').mp hα')) ⟨i, hi⟩
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hc₁ hc₂ with hpre | hpre
  · exact h₁ hpre
  · exact h₂ hpre

/-- For any prefix-free set `S ⊆ Σ`, the Lebesgue measure of `⋃_{σ ∈ S} I_σ` equals `Ω_S`. -/
theorem volume_biUnion_dyadicIoc_of_isPrefixFree {S : Set BinString}
    (hS : BinString.IsPrefixFree S) :
    volume (⋃ σ ∈ S, dyadicIoc σ) = omegaVal S := by
  have hdisj : S.PairwiseDisjoint dyadicIoc := fun σ hσ τ hτ hne ↦
    disjoint_dyadicIoc
      (fun hpre ↦ hne (BinString.isPrefixFree_iff.mp hS σ hσ τ hτ hpre))
      (fun hpre ↦ hne (BinString.isPrefixFree_iff.mp hS τ hτ σ hσ hpre).symm)
  have hmeas : ∀ σ ∈ S, MeasurableSet (dyadicIoc σ) := fun σ _ ↦ by
    rw [dyadicIoc_def]; exact measurableSet_Ioc
  rw [measure_biUnion S.to_countable hdisj hmeas, omegaVal_def]
  congr 1 with σ
  exact volume_dyadicIoc σ.1

/-- Concrete dyadic interval: `I_0 = (0, 1/2]`. -/
theorem dyadicIoc_str0 : dyadicIoc str0 = Set.Ioc (0 : ℝ) (1 / 2) := by
  rw [dyadicIoc_def]
  simp [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil]

/-- Concrete dyadic interval: `I_1 = (1/2, 1]`. -/
theorem dyadicIoc_str1 : dyadicIoc str1 = Set.Ioc (1 / 2 : ℝ) 1 := by
  rw [dyadicIoc_def]
  simp only [str1_val, MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil,
    ↓reduceIte, List.length_nil, pow_zero, mul_one, add_zero, Nat.cast_one, List.length_cons,
    Nat.reduceAdd, pow_one]
  norm_num

/-- Concrete dyadic interval: `I_00 = (0, 1/4]`. -/
theorem dyadicIoc_str00 : dyadicIoc str00 = Set.Ioc (0 : ℝ) (1 / 4) := by
  rw [dyadicIoc_def]
  simp only [str00_val, MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil,
    Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, Nat.cast_zero, List.length_cons,
    List.length_nil, Nat.reduceAdd]
  norm_num

/-- Concrete dyadic interval: `I_01001 = (9/32, 5/16]`. -/
theorem dyadicIoc_str01001 : dyadicIoc str01001 = Set.Ioc (9 / 32 : ℝ) (5 / 16) := by
  rw [dyadicIoc_def]
  simp only [str01001_val, MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_nil,
    Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd,
    zero_mul, one_mul, zero_add, add_zero]
  norm_num

/-- Concrete dyadic interval volume: `vol(I_0) = 1/2`. -/
theorem volume_dyadicIoc_str0 : volume (dyadicIoc str0) = 1 / 2 := by
  rw [volume_dyadicIoc]; simp [div_eq_mul_inv]

/-- Concrete dyadic interval volume: `vol(I_1) = 1/2`. -/
theorem volume_dyadicIoc_str1 : volume (dyadicIoc str1) = 1 / 2 := by
  rw [volume_dyadicIoc]; simp [div_eq_mul_inv]

/-- Concrete dyadic interval volume: `vol(I_00) = 1/4`. -/
theorem volume_dyadicIoc_str00 : volume (dyadicIoc str00) = 1 / 4 := by
  rw [volume_dyadicIoc]
  simp only [str00_val, List.length_cons, List.length_nil, Nat.reduceAdd]
  exact ennreal_inv_two_sq

/-- Concrete dyadic interval volume: `vol(I_01001) = 1/32`. -/
theorem volume_dyadicIoc_str01001 : volume (dyadicIoc str01001) = 1 / 32 := by
  rw [volume_dyadicIoc]
  simp only [str01001_val, List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [← ENNReal.inv_pow, div_eq_mul_inv, one_mul]
  norm_num

/-! ### Kraft's Inequality -/

/-- Kraft's inequality: for every prefix-free set `S ⊆ Σ`, `Ω_S ≤ 1`. -/
theorem kraft_inequality {S : Set BinString} (hS : BinString.IsPrefixFree S) :
    omegaVal S ≤ 1 := by
  rw [← volume_biUnion_dyadicIoc_of_isPrefixFree hS]
  calc
    volume (⋃ σ ∈ S, dyadicIoc σ)
        ≤ volume (Set.Ioc (0 : ℝ) 1) :=
          measure_mono (iUnion₂_subset fun σ _ ↦ dyadicIoc_subset_Ioc σ)
    _ = 1 := by simp [Real.volume_Ioc]

/-- Every prefix-free set has finite Omega weight (`Ω_S ≠ ∞`). -/
theorem omegaVal_ne_top_of_isPrefixFree {S : Set BinString} (hS : BinString.IsPrefixFree S) :
    omegaVal S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (kraft_inequality hS)

/-- The converse of Kraft's inequality fails: `{0, 00}` satisfies `Ω_S < 1` but is not
prefix-free. -/
theorem not_converse_kraft :
    ∃ S : Set BinString, omegaVal S < 1 ∧ ¬ BinString.IsPrefixFree S := by
  refine ⟨{str0, str00}, ?_, not_isPrefixFree_pair_str0_str00⟩
  rw [omegaVal_pair_str0_str00,
    ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-! ### Strict Inequality `Ω_P < 1`, Turing-Complete Instantiation, and `℧` -/

/-- If `P` admits an external string `x ∉ P` such that `insert x P` remains prefix-free, then
`Ω_P < 1`. -/
theorem omegaVal_lt_one_of_exists_incomparable {P : Set BinString} {x : BinString}
    (hx : x ∉ P) (hpf : BinString.IsPrefixFree (insert x P)) : omegaVal P < 1 := by
  have hP_ne_top : omegaVal P ≠ ⊤ :=
    omegaVal_ne_top_of_isPrefixFree (hpf.anti (subset_insert x P))
  have hx_ne_zero : (2 : ENNReal)⁻¹ ^ x.val.length ≠ 0 :=
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).ne'
  calc
    omegaVal P < omegaVal P + (2 : ENNReal)⁻¹ ^ x.val.length :=
      ENNReal.lt_add_right hP_ne_top hx_ne_zero
    _ = omegaVal (insert x P) := by rw [add_comm, omegaVal_insert_of_notMem hx]
    _ ≤ 1 := kraft_inequality hpf

/-- The concrete encoding `partrecProgCode` of partial recursive codes is injective. -/
theorem partrecProgCode_injective : Function.Injective partrecProgCode := by
  intro c₁ c₂ h
  have hval := congrArg BinString.val h
  rw [partrecProgCode_def, partrecProgCode_def] at hval
  have hdec := congrArg Computability.decodeSelfDelim (List.cons.inj hval).2
  rw [Computability.decodeSelfDelim_selfDelim, Computability.decodeSelfDelim_selfDelim] at hdec
  have hc := congrArg Computability.stringToCode (Option.some.inj hdec)
  rwa [Computability.stringToCode_codeToString, Computability.stringToCode_codeToString] at hc

/-- The concrete set `partrecPrograms` of all input-free programs is prefix-free. -/
theorem partrecPrograms_isPrefixFree : BinString.IsPrefixFree partrecPrograms := by
  rw [BinString.isPrefixFree_iff, partrecPrograms_def]
  rintro σ ⟨c₁, rfl⟩ τ ⟨c₂, rfl⟩ hpre
  rw [partrecProgCode_def, partrecProgCode_def, List.cons_prefix_cons] at hpre
  have heq : Computability.selfDelim (Computability.codeToString c₁) =
      Computability.selfDelim (Computability.codeToString c₂) :=
    Computability.isPrefixFree_range_selfDelim _ ⟨Computability.codeToString c₁, rfl⟩
      _ ⟨Computability.codeToString c₂, rfl⟩ hpre.2
  apply BinString.ext
  rw [partrecProgCode_def, partrecProgCode_def, heq]

/-- The concrete set `partrecHalting` of halting input-free programs is prefix-free. -/
theorem partrecHalting_isPrefixFree : BinString.IsPrefixFree partrecHalting :=
  partrecPrograms_isPrefixFree.anti partrecHalting_subset_partrecPrograms

/-- For our concrete Turing-complete prefix-free language, `Ω_P < 1`. -/
theorem omegaVal_partrecPrograms_lt_one : omegaVal partrecPrograms < 1 := by
  refine omegaVal_lt_one_of_exists_incomparable (x := str0) ?_ ?_
  · rw [partrecPrograms_def]
    rintro ⟨c, hc⟩
    have hval := congrArg BinString.val hc
    rw [partrecProgCode_def, str0_val] at hval; cases hval
  · rw [BinString.isPrefixFree_iff]
    rintro σ (rfl | hσ) τ (rfl | hτ) hpre
    · rfl
    · rw [partrecPrograms_def] at hτ; rcases hτ with ⟨c, rfl⟩
      rw [str0_val, partrecProgCode_def] at hpre; rcases hpre with ⟨t, ht⟩; cases ht
    · rw [partrecPrograms_def] at hσ; rcases hσ with ⟨c, rfl⟩
      rw [str0_val, partrecProgCode_def] at hpre; rcases hpre with ⟨t, ht⟩; cases ht
    · exact BinString.isPrefixFree_iff.mp partrecPrograms_isPrefixFree σ hσ τ hτ hpre

/-- The set `partrecPrograms` has strictly positive Omega weight. -/
theorem omegaVal_partrecPrograms_pos : 0 < omegaVal partrecPrograms := by
  refine omegaVal_pos_of_nonempty ?_
  rw [partrecPrograms_def]
  exact ⟨partrecProgCode Nat.Partrec.Code.zero, ⟨Nat.Partrec.Code.zero, rfl⟩⟩

/-- For our concrete Turing-complete prefix-free language, Chaitin's halting weight satisfies
`Ω_H < 1`. -/
theorem omegaVal_partrecHalting_lt_one : omegaVal partrecHalting < 1 :=
  lt_of_le_of_lt (omegaVal_mono partrecHalting_subset_partrecPrograms)
    omegaVal_partrecPrograms_lt_one

/-- Evaluation formula for the normalized program measure `℧(S) = Ω_S / Ω_P`. -/
@[simp]
theorem mhoMeasure_apply (P : Set BinString) (S : Set P) :
    mhoMeasure P S = omegaVal (Subtype.val '' S) / omegaVal P := by
  rw [mhoMeasure_def, smul_apply, smul_eq_mul,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ _ ↦ MeasurableSet.of_discrete) _ MeasurableSet.of_discrete,
    omegaMeasure_apply, div_eq_mul_inv, mul_comm]

/-- The normalized program measure assigns measure `0` to the empty set. -/
theorem mhoMeasure_empty (P : Set BinString) : mhoMeasure P ∅ = 0 := by
  simp

/-- For any nonempty prefix-free set `P`, the normalized measure assigns total mass `1`. -/
theorem mhoMeasure_univ {P : Set BinString} (hne : P.Nonempty)
    (hpf : BinString.IsPrefixFree P) : mhoMeasure P Set.univ = 1 := by
  rw [mhoMeasure_apply, Subtype.coe_image_univ]
  exact ENNReal.div_self (omegaVal_pos_of_nonempty hne).ne'
    (omegaVal_ne_top_of_isPrefixFree hpf)

/-- For any nonempty prefix-free set `P`, `mhoMeasure P` is a probability measure. -/
theorem isProbabilityMeasure_mhoMeasure {P : Set BinString} (hne : P.Nonempty)
    (hpf : BinString.IsPrefixFree P) : IsProbabilityMeasure (mhoMeasure P) :=
  ⟨mhoMeasure_univ hne hpf⟩

/-- `mhoMeasure partrecPrograms` is a probability measure on the concrete program space. -/
theorem isProbabilityMeasure_mhoMeasure_partrecPrograms :
    IsProbabilityMeasure (mhoMeasure partrecPrograms) :=
  isProbabilityMeasure_mhoMeasure
    (by rw [partrecPrograms_def]; exact ⟨partrecProgCode Nat.Partrec.Code.zero, ⟨_, rfl⟩⟩)
    partrecPrograms_isPrefixFree

/-! ### Probabilistic Interpretation on `(0, 1]` -/

/-- The Lebesgue measure restricted to `(0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_unitIocMeasure : IsProbabilityMeasure unitIocMeasure := by
  refine ⟨?_⟩
  rw [unitIocMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- The probability that a random real `α ∈ (0, 1]` has `σ` as a prefix of its canonical
non-terminating binary expansion equals `vol(I_σ)`. -/
theorem unitIocMeasure_hasBinPrefix_singleton (σ : BinString) :
    unitIocMeasure {α : ℝ | α ∈ Set.Ioc 0 1 ∧ HasBinPrefix (nonTermBinExp α) σ} =
      volume (dyadicIoc σ) := by
  have hset : {α : ℝ | α ∈ Set.Ioc (0 : ℝ) 1 ∧ HasBinPrefix (nonTermBinExp α) σ} =
      dyadicIoc σ := by
    ext α
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hα, hpre⟩ ↦ (mem_dyadicIoc_iff_hasBinPrefix hα σ).mpr hpre,
      fun hα ↦ ⟨dyadicIoc_subset_Ioc σ hα,
        (mem_dyadicIoc_iff_hasBinPrefix (dyadicIoc_subset_Ioc σ hα) σ).mp hα⟩⟩
  rw [hset, unitIocMeasure_def,
    Measure.restrict_apply (by rw [dyadicIoc_def]; exact measurableSet_Ioc),
    inter_eq_left.mpr (dyadicIoc_subset_Ioc σ)]

/-- The probability that a random real `α ∈ (0, 1]` has a prefix from `S ⊆ Σ` in its canonical
non-terminating binary expansion equals `vol(⋃_{σ ∈ S} I_σ)`. -/
theorem unitIocMeasure_hasBinPrefix_set (S : Set BinString) :
    unitIocMeasure {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∃ σ ∈ S, HasBinPrefix (nonTermBinExp α) σ} =
      volume (⋃ σ ∈ S, dyadicIoc σ) := by
  have hset : {α : ℝ | α ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ σ ∈ S, HasBinPrefix (nonTermBinExp α) σ} =
      ⋃ σ ∈ S, dyadicIoc σ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hα, σ, hσ, hpre⟩ ↦ ⟨σ, hσ, (mem_dyadicIoc_iff_hasBinPrefix hα σ).mpr hpre⟩,
      fun ⟨σ, hσ, hα⟩ ↦ ⟨dyadicIoc_subset_Ioc σ hα, σ, hσ,
        (mem_dyadicIoc_iff_hasBinPrefix (dyadicIoc_subset_Ioc σ hα) σ).mp hα⟩⟩
  have hmeas : MeasurableSet (⋃ σ ∈ S, dyadicIoc σ) :=
    MeasurableSet.biUnion S.to_countable fun σ _ ↦ by rw [dyadicIoc_def]; exact measurableSet_Ioc
  rw [hset, unitIocMeasure_def, Measure.restrict_apply hmeas,
    inter_eq_left.mpr (iUnion₂_subset fun σ _ ↦ dyadicIoc_subset_Ioc σ)]

/-- For any prefix-free set `S ⊆ Σ`, `Ω_S` equals the probability that a random real `α ∈ (0, 1]`
has a prefix from `S` in its non-terminating binary expansion. -/
theorem unitIocMeasure_hasBinPrefix_of_isPrefixFree {S : Set BinString}
    (hS : BinString.IsPrefixFree S) :
    unitIocMeasure {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∃ σ ∈ S, HasBinPrefix (nonTermBinExp α) σ} =
      omegaVal S := by
  rw [unitIocMeasure_hasBinPrefix_set, volume_biUnion_dyadicIoc_of_isPrefixFree hS]

/-- Chaitin's halting weight `Ω_H` equals the probability that a random real `α ∈ (0, 1]` has a
halting program code as a prefix of its non-terminating binary expansion. -/
theorem unitIocMeasure_hasBinPrefix_partrecHalting :
    unitIocMeasure {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∃ σ ∈ partrecHalting,
      HasBinPrefix (nonTermBinExp α) σ} = omegaVal partrecHalting :=
  unitIocMeasure_hasBinPrefix_of_isPrefixFree partrecHalting_isPrefixFree

end Papers.arxiv_2310_14807

end

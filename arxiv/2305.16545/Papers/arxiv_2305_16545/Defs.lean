module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Coleman, David Torres Ramos, Vihan
   Lakshman, Chen Luo, Anshumali Shrivastava, "CARAMEL: A Succinct Read-Only Lookup Table via
   Compressed Static Functions", arXiv:2305.16545, https://arxiv.org/abs/2305.16545. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CARAMEL: Core Definitions

Core mathematical definitions for the Lean 4 formalization of Benjamin Coleman, David Torres Ramos,
Vihan Lakshman, Chen Luo, and Anshumali Shrivastava,
*"CARAMEL: A Succinct Read-Only Lookup Table via Compressed Static Functions"* (`arXiv:2305.16545`).

## Main definitions

* `Papers.arxiv_2305_16545.IsStaticFunction`: static function specification matching
  Definition 1 (`\label{def:csf_function}`, `main.tex:247-250`).
* `Papers.arxiv_2305_16545.valueMultiset`: multiset of values associated with a finite key set.
* `Papers.arxiv_2305_16545.empiricalEntropy`: zeroth-order empirical entropy `H_0(V)` of a finite
  multiset `V` (Definition 2, `main.tex:254-256`, using the standard frequency weight `#(v) / N`;
  connected to `Cslib.Probability.PMF.entropy`).
* `Papers.arxiv_2305_16545.literalPaperH0`: the literal formula with `1 / #(v)` printed in
  `main.tex:255, 530`, kept to state the formalization-note counterexample.
* `Papers.arxiv_2305_16545.huffmanDictHeaderBits`, `bloomFilterBits`, `optimalBloomFPR`,
  `bloomThresholdRatio`: canonical Huffman codebook header bits, Bloom filter bit cost, optimal
  false-positive rate `ε⋆`, and threshold expression from Section 4.1 and Appendix A
  (`main.tex:477-490, 731-770`).
* `Papers.arxiv_2305_16545.columnMultiset`, `rowMultiset`, `flatMultiset`, `rowPermute`,
  `rowPermuteSet`, `totalColumnEntropy`, `IsRowPermuteMinimizer`: matrix column/row multisets and
  the Row Permutation Problem (Definition 3, `main.tex:529-531`).
-/

public section

namespace Papers.arxiv_2305_16545

open scoped BigOperators

section StaticFunction

variable {U Val : Type*}

/-- Definition 1 (`\label{def:csf_function}`, `main.tex:247-250`): `f : U → Val` is a static
function for the key-value mapping `v` on the finite key set `K ⊆ U` if `f k = v k` for every
`k ∈ K` (and `f k` may be arbitrary for `k ∉ K`). -/
def IsStaticFunction (K : Finset U) (v f : U → Val) : Prop :=
  ∀ k ∈ K, f k = v k

theorem isStaticFunction_iff {K : Finset U} {v f : U → Val} :
    IsStaticFunction K v f ↔ ∀ k ∈ K, f k = v k :=
  Iff.rfl

/-- The multiset of values `{v(k) : k ∈ K}` associated with a static function specification. -/
def valueMultiset (K : Finset U) (v : U → Val) : Multiset Val :=
  K.val.map v

@[simp]
theorem card_valueMultiset (K : Finset U) (v : U → Val) :
    (valueMultiset K v).card = K.card := by
  simp [valueMultiset]

theorem mem_valueMultiset {K : Finset U} {v : U → Val} {x : Val} :
    x ∈ valueMultiset K v ↔ ∃ k ∈ K, v k = x := by
  simp [valueMultiset]

theorem toFinset_valueMultiset [DecidableEq Val] (K : Finset U) (v : U → Val) :
    (valueMultiset K v).toFinset = K.image v := by
  ext x
  simp [valueMultiset]

theorem count_valueMultiset [DecidableEq Val] (K : Finset U) (v : U → Val) (x : Val) :
    (valueMultiset K v).count x = (K.filter fun k => v k = x).card := by
  rw [valueMultiset, Multiset.count_map]
  change (K.filter fun k => x = v k).card = (K.filter fun k => v k = x).card
  congr 1
  ext k
  simp [eq_comm]

end StaticFunction

section EmpiricalEntropy

variable {Val : Type*}

/-- Standard zeroth-order empirical entropy (in bits) of a finite multiset `V` of `N = V.card`
values:
`H₀(V) = ∑ v ∈ supp(V), (#(v) / N) * log₂(N / #(v))`
(returning `0` when `V = 0`).

This is the standard empirical entropy required by `main.tex:301` (`∑_{v ∈ V} log₂(N / #(v)) =
N H₀(V)`) and Table 1; see `literalPaperH0` for the literal `1 / #(v)` expression printed in
`main.tex:255, 530`. -/
noncomputable def empiricalEntropy [DecidableEq Val] (V : Multiset Val) : ℝ :=
  if V.card = 0 then 0
  else
    ∑ v ∈ V.toFinset,
      ((V.count v : ℝ) / (V.card : ℝ)) * Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ))

/-- The literal empirical-entropy expression printed in Definition 2 (`main.tex:255`) and
Definition 3 (`main.tex:530`), with weight `1 / #(v)` instead of `#(v) / N`. Kept solely to
formally compare against `empiricalEntropy` in the formalization notes. -/
noncomputable def literalPaperH0 [DecidableEq Val] (V : Multiset Val) : ℝ :=
  if V.card = 0 then 0
  else
    ∑ v ∈ V.toFinset,
      (1 / (V.count v : ℝ)) * Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ))

@[simp]
theorem empiricalEntropy_zero [DecidableEq Val] :
    empiricalEntropy (0 : Multiset Val) = 0 := by
  simp [empiricalEntropy]

theorem empiricalEntropy_eq_sum [DecidableEq Val] {V : Multiset Val} (hV : V ≠ 0) :
    empiricalEntropy V =
      ∑ v ∈ V.toFinset,
        ((V.count v : ℝ) / (V.card : ℝ)) * Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) := by
  have hne : V.card ≠ 0 := mt Multiset.card_eq_zero.mp hV
  simp [empiricalEntropy, hne]

theorem literalPaperH0_eq_sum [DecidableEq Val] {V : Multiset Val} (hV : V ≠ 0) :
    literalPaperH0 V =
      ∑ v ∈ V.toFinset,
        (1 / (V.count v : ℝ)) * Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) := by
  have hne : V.card ≠ 0 := mt Multiset.card_eq_zero.mp hV
  simp [literalPaperH0, hne]

theorem empiricalEntropy_nonneg [DecidableEq Val] (V : Multiset Val) :
    0 ≤ empiricalEntropy V := by
  by_cases hV : V = 0
  · subst hV; simp
  · rw [empiricalEntropy_eq_sum hV]
    refine Finset.sum_nonneg fun v hv => ?_
    have hv_mem : v ∈ V := Multiset.mem_toFinset.mp hv
    have hcnt_pos : (0 : ℝ) < V.count v := Nat.cast_pos.mpr (Multiset.count_pos.mpr hv_mem)
    have hcnt_le : (V.count v : ℝ) ≤ V.card := Nat.cast_le.mpr (Multiset.count_le_card v V)
    have hratio : (1 : ℝ) ≤ (V.card : ℝ) / (V.count v : ℝ) :=
      (one_le_div hcnt_pos).mpr hcnt_le
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hratio)

theorem empiricalEntropy_replicate [DecidableEq Val] (n : ℕ) (a : Val) :
    empiricalEntropy (Multiset.replicate n a) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : Multiset.replicate n a ≠ 0 := by
      intro h
      have hcard := congrArg Multiset.card h
      simp at hcard
      omega
    rw [empiricalEntropy_eq_sum hne]
    have hsupp : (Multiset.replicate n a).toFinset = {a} := by
      ext x
      simp [Nat.ne_of_gt hn]
    rw [hsupp, Finset.sum_singleton]
    have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [hneR]

/-- Exact sum identity from `main.tex:301`: summing `log₂(N / #(v))` over all occurrences `v ∈ V`
equals `N * H₀(V)`. -/
theorem sum_logb_inv_freq_eq_mul_empiricalEntropy [DecidableEq Val] (V : Multiset Val) :
    ∑ v ∈ V.toFinset, (V.count v : ℝ) * Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) =
      (V.card : ℝ) * empiricalEntropy V := by
  by_cases hV : V = 0
  · subst hV; simp
  · rw [empiricalEntropy_eq_sum hV, Finset.mul_sum]
    have hcard : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hV)
    refine Finset.sum_congr rfl fun v _ => ?_
    field_simp [hcard]

/-- Empirical probability mass function of a nonempty finite multiset `V` supported on its
distinct values `V.toFinset`. -/
noncomputable def empiricalPMF [DecidableEq Val] (V : Multiset Val) (hV : V ≠ 0) :
    PMF {x : Val // x ∈ V.toFinset} :=
  PMF.ofFintype (fun x => ((V.count x.1 : ENNReal) / (V.card : ENNReal))) <| by
    have hcard_ne : (V.card : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hV)
    have hcard_top : (V.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum_nat : ∑ x : {x : Val // x ∈ V.toFinset}, V.count x.1 = V.card := by
      rw [Finset.sum_coe_sort V.toFinset (fun x => V.count x)]
      exact Multiset.toFinset_sum_count_eq V
    have hsum_enn : (∑ x : {x : Val // x ∈ V.toFinset}, (V.count x.1 : ENNReal)) = V.card := by
      exact_mod_cast hsum_nat
    rw [hsum_enn, ENNReal.mul_inv_cancel hcard_ne hcard_top]

/-- The empirical entropy `empiricalEntropy V` agrees identically with
`Cslib.Probability.PMF.entropy` applied to the empirical PMF `empiricalPMF V hV`. -/
theorem empiricalEntropy_eq_pmfEntropy [DecidableEq Val] (V : Multiset Val) (hV : V ≠ 0) :
    empiricalEntropy V = Cslib.Probability.PMF.entropy (empiricalPMF V hV) := by
  rw [empiricalEntropy_eq_sum hV, Cslib.Probability.PMF.entropy_eq_sum_surprisal]
  rw [← Finset.sum_coe_sort V.toFinset
    (fun v => ((V.count v : ℝ) / (V.card : ℝ)) * Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have htoReal : (empiricalPMF V hV x).toReal = (V.count x.1 : ℝ) / (V.card : ℝ) := by
    simp [empiricalPMF, ENNReal.toReal_div]
  rw [Cslib.Probability.PMF.surprisal, htoReal]
  have hlog : -Real.logb 2 ((V.count x.1 : ℝ) / (V.card : ℝ)) =
      Real.logb 2 ((V.card : ℝ) / (V.count x.1 : ℝ)) := by
    rw [← Real.logb_inv, inv_div]
  rw [hlog]

end EmpiricalEntropy

section BloomCostParameters

/-- Canonical Huffman dictionary-length header cost `D_e = z * ⌈log₂ l_max⌉` in bits
(`main.tex:479, 759`). Using `Nat.clog 2 lmax` matches `⌈log₂ l_max⌉` for every `lmax ≥ 1`
(and equals `0` for `lmax ≤ 1`). -/
@[expose] def huffmanDictHeaderBits (z lmax : ℕ) : ℕ :=
  z * Nat.clog 2 lmax

theorem huffmanDictHeaderBits_eq_mul_clog (z lmax : ℕ) :
    huffmanDictHeaderBits z lmax = z * Nat.clog 2 lmax := by
  unfold huffmanDictHeaderBits; rfl

/-- Bloom filter bit cost `c * log₂(1 / ε) * numItems` (`main.tex:479, 481`), where the paper
instantiates `c = 1.44` (`≈ 1 / (ln 2)^2 · ln 2 = 1 / ln 2`) and `numItems = N - f₀`. -/
noncomputable def bloomFilterBits (c eps : ℝ) (numItems : ℕ) : ℝ :=
  c * Real.logb 2 (1 / eps) * (numItems : ℝ)

theorem bloomFilterBits_eq_mul_logb (c eps : ℝ) (numItems : ℕ) :
    bloomFilterBits c eps numItems = c * Real.logb 2 (1 / eps) * (numItems : ℝ) := by
  unfold bloomFilterBits; rfl

/-- Optimal Bloom filter false-positive rate `ε⋆ = (c / (δ ln 2)) * ((1 - α) / α)` from
Appendix A (`main.tex:733, 769`) and Algorithm 1 (`main.tex:339`). -/
noncomputable def optimalBloomFPR (c delta alpha : ℝ) : ℝ :=
  (c / (delta * Real.log 2)) * ((1 - alpha) / alpha)

theorem optimalBloomFPR_eq_div_log (c delta alpha : ℝ) :
    optimalBloomFPR c delta alpha = (c / (delta * Real.log 2)) * ((1 - alpha) / alpha) := by
  unfold optimalBloomFPR; rfl

/-- Section 4.1 false-positive rate formula (`main.tex:488`), which omits `δ` (agreeing with
`optimalBloomFPR` when `δ = 1`). -/
noncomputable def sec4OptimalBloomFPR (c alpha : ℝ) : ℝ :=
  optimalBloomFPR c 1 alpha

theorem sec4OptimalBloomFPR_eq_optimal (c alpha : ℝ) :
    sec4OptimalBloomFPR c alpha = optimalBloomFPR c 1 alpha := by
  unfold sec4OptimalBloomFPR; rfl

/-- Left-hand side of the Bloom-filter decision inequality (`main.tex:733`):
`((1 - α) / (δ α)) * c * log₂(1 / ε) + ε`. -/
noncomputable def bloomThresholdRatio (c delta alpha eps : ℝ) : ℝ :=
  ((1 - alpha) / (delta * alpha)) * c * Real.logb 2 (1 / eps) + eps

theorem bloomThresholdRatio_eq_add (c delta alpha eps : ℝ) :
    bloomThresholdRatio c delta alpha eps =
      ((1 - alpha) / (delta * alpha)) * c * Real.logb 2 (1 / eps) + eps := by
  unfold bloomThresholdRatio; rfl

theorem bloomThresholdRatio_one (c delta alpha : ℝ) :
    bloomThresholdRatio c delta alpha 1 = 1 := by
  simp [bloomThresholdRatio]

/-- Bloom-filter constant `1.44` used throughout `main.tex:339-343, 479-490, 733-769`. -/
noncomputable def bloomConst : ℝ := 144 / 100

theorem bloomConst_eq_rat : bloomConst = 144 / 100 := by
  unfold bloomConst; rfl

theorem bloomConst_pos : (0 : ℝ) < bloomConst := by
  norm_num [bloomConst]

end BloomCostParameters

section MatrixRowPermutation

variable {N m : ℕ} {Val : Type*}

/-- Multiset of values in column `j` of an `N × m` matrix `A` (`A_j` in `main.tex:467, 529`). -/
@[expose] def columnMultiset (A : Matrix (Fin N) (Fin m) Val) (j : Fin m) : Multiset Val :=
  Finset.univ.val.map fun i => A i j

theorem columnMultiset_eq_map (A : Matrix (Fin N) (Fin m) Val) (j : Fin m) :
    columnMultiset A j = Finset.univ.val.map fun i => A i j := by
  unfold columnMultiset; rfl

theorem mem_columnMultiset {A : Matrix (Fin N) (Fin m) Val} {j : Fin m} {v : Val} :
    v ∈ columnMultiset A j ↔ ∃ i : Fin N, A i j = v := by
  simp [columnMultiset]

theorem valueMultiset_univ_column (A : Matrix (Fin N) (Fin m) Val) (j : Fin m) :
    valueMultiset (Finset.univ : Finset (Fin N)) (fun r => A r j) = columnMultiset A j := by
  rfl

/-- Multiset of values in row `i` of an `N × m` matrix `A`. -/
@[expose] def rowMultiset (A : Matrix (Fin N) (Fin m) Val) (i : Fin N) : Multiset Val :=
  Finset.univ.val.map fun j => A i j

theorem rowMultiset_eq_map (A : Matrix (Fin N) (Fin m) Val) (i : Fin N) :
    rowMultiset A i = Finset.univ.val.map fun j => A i j := by
  unfold rowMultiset; rfl

/-- Flattened multiset of all `N * m` entries of an `N × m` matrix `A`. -/
@[expose] def flatMultiset (A : Matrix (Fin N) (Fin m) Val) : Multiset Val :=
  (Finset.univ : Finset (Fin N × Fin m)).val.map fun p => A p.1 p.2

theorem flatMultiset_eq_map (A : Matrix (Fin N) (Fin m) Val) :
    flatMultiset A = (Finset.univ : Finset (Fin N × Fin m)).val.map fun p => A p.1 p.2 := by
  unfold flatMultiset; rfl

theorem mem_flatMultiset {A : Matrix (Fin N) (Fin m) Val} {v : Val} :
    v ∈ flatMultiset A ↔ ∃ (i : Fin N) (j : Fin m), A i j = v := by
  simp [flatMultiset]

@[simp]
theorem card_columnMultiset (A : Matrix (Fin N) (Fin m) Val) (j : Fin m) :
    (columnMultiset A j).card = N := by
  simp [columnMultiset]

@[simp]
theorem card_rowMultiset (A : Matrix (Fin N) (Fin m) Val) (i : Fin N) :
    (rowMultiset A i).card = m := by
  simp [rowMultiset]

@[simp]
theorem card_flatMultiset (A : Matrix (Fin N) (Fin m) Val) :
    (flatMultiset A).card = N * m := by
  simp [flatMultiset]

/-- Row-wise permuted matrix `A'_{(i, j)} = A_{(i, π_i(j))}` from Definition 3
(`\label{def:permute_problem}`, `main.tex:529`). -/
@[expose] def rowPermute (A : Matrix (Fin N) (Fin m) Val) (π : Fin N → Equiv.Perm (Fin m)) :
    Matrix (Fin N) (Fin m) Val :=
  Matrix.of fun i j => A i (π i j)

@[simp]
theorem rowPermute_apply (A : Matrix (Fin N) (Fin m) Val)
    (π : Fin N → Equiv.Perm (Fin m)) (i : Fin N) (j : Fin m) :
    rowPermute A π i j = A i (π i j) := by
  rfl

/-- Feasible set `𝒜(A)` of all row-wise column-permuted matrices (Definition 3, `main.tex:529`). -/
def rowPermuteSet (A : Matrix (Fin N) (Fin m) Val) : Set (Matrix (Fin N) (Fin m) Val) :=
  Set.range (rowPermute A)

theorem mem_rowPermuteSet_iff {A A' : Matrix (Fin N) (Fin m) Val} :
    A' ∈ rowPermuteSet A ↔ ∃ π : Fin N → Equiv.Perm (Fin m), rowPermute A π = A' :=
  Iff.rfl

theorem rowPermuteSet_eq_range (A : Matrix (Fin N) (Fin m) Val) :
    rowPermuteSet A = Set.range (rowPermute A) := by
  unfold rowPermuteSet
  rfl

/-- Sum of column empirical entropies `∑_{j=1}^m H₀(A_j)` (objective of Definition 3,
`main.tex:530`, and Corollary 1, `main.tex:467`). -/
noncomputable def totalColumnEntropy [DecidableEq Val]
    (A : Matrix (Fin N) (Fin m) Val) : ℝ :=
  ∑ j : Fin m, empiricalEntropy (columnMultiset A j)

theorem totalColumnEntropy_eq_sum [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    totalColumnEntropy A = ∑ j : Fin m, empiricalEntropy (columnMultiset A j) := by
  unfold totalColumnEntropy; rfl

theorem totalColumnEntropy_nonneg [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    0 ≤ totalColumnEntropy A :=
  Finset.sum_nonneg fun j _ => empiricalEntropy_nonneg (columnMultiset A j)

/-- Optimality predicate for Definition 3 (`\label{def:permute_problem}`, `main.tex:529-531`):
`A_star ∈ 𝒜(A)` minimizes `∑_j H₀(A'_j)` over all `A' ∈ 𝒜(A)`. -/
def IsRowPermuteMinimizer [DecidableEq Val] (A A_star : Matrix (Fin N) (Fin m) Val) : Prop :=
  A_star ∈ rowPermuteSet A ∧
    ∀ A' ∈ rowPermuteSet A, totalColumnEntropy A_star ≤ totalColumnEntropy A'

theorem isRowPermuteMinimizer_iff [DecidableEq Val] {A A_star : Matrix (Fin N) (Fin m) Val} :
    IsRowPermuteMinimizer A A_star ↔
      A_star ∈ rowPermuteSet A ∧
        ∀ A' ∈ rowPermuteSet A, totalColumnEntropy A_star ≤ totalColumnEntropy A' := by
  unfold IsRowPermuteMinimizer
  rfl

end MatrixRowPermutation

end Papers.arxiv_2305_16545

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Ryabko, "Reduction of the secret key length in the perfect cipher by data compression and
randomisation", arXiv:2307.09735 (v1), https://arxiv.org/abs/2307.09735v1. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord
public import PaperLib.InformationTheory.Coding.DirectAccess.TrimmedCode
public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Tactic.FinCases

/-!
# Trimmed Prefix-Free Codes and Maximum Codeword Length

Formalization of Section 2.1 ("Prefix-free and trimmed codes") and Equation `(\ref{i})` of
Section 2.2 of Boris Ryabko, *"Reduction of the secret key length in the perfect cipher by data
compression and randomisation"*, `arXiv:2307.09735v1`.

Building on the canonical `PaperLib` carriers `Nat.binWord`, `Nat.ofBinWord`,
`Real.natCeil_log_div_log_two_eq_clog` (`PaperLib.InformationTheory.DirectAccess.BinaryWord`)
and `InformationTheory.fixedWidthCode`, `InformationTheory.trimmedCode`,
`InformationTheory.decodePrefixCode`, `InformationTheory.decodeTrimmedCode`
(`PaperLib.InformationTheory.DirectAccess.TrimmedCode`), we lift the trimmed code transformation
$\varphi^{\mathrm{tr}}$ and its computable first-bit streaming decoder to arbitrary finite message
spaces $M$ equipped with an enumeration $e : M \simeq \mathrm{Fin}\,L$:
$$\varphi^{\mathrm{tr}}(m) =
  \begin{cases}
    0\,\varphi(m) & \text{if } |\varphi(m)| \le \lceil \log_2 L \rceil, \\
    1\,\mathrm{bin}_{\lceil \log_2 L \rceil}(e(m))
      & \text{if } |\varphi(m)| > \lceil \log_2 L \rceil.
  \end{cases}$$
We verify the source example $\mathrm{bin}_4(3) = 0011$, preservation of prefix-freeness and
lossless injectivity, exact streaming decoding, existence of prefix-free codes attaining maximum
lengths $\lceil \log_2 L \rceil$ and $|M| - 1$, and exact maximum codeword length
$\max_{u \in M} |\varphi^{\mathrm{tr}}(u)| = \lceil \log_2 |M| \rceil + 1$ (and
$\lceil n \log_2 |A| \rceil + 1$ on block spaces $A^n$) for every prefix-free code $\varphi$.

## Main declarations

- `Papers.arxiv_2307_09735.binWord_four_three`
- `Papers.arxiv_2307_09735.trimmedCode`
- `Papers.arxiv_2307_09735.trimmedCodeFintype`
- `Papers.arxiv_2307_09735.isPrefixFreeCode_trimmedCode`
- `Papers.arxiv_2307_09735.isPrefixFreeCode_trimmedCodeFintype`
- `Papers.arxiv_2307_09735.trimmedCode_injective`
- `Papers.arxiv_2307_09735.decodeTrimmedCode`
- `Papers.arxiv_2307_09735.decodeTrimmedCode_trimmedCode_append`
- `Papers.arxiv_2307_09735.decodeTrimmedCode_trimmedCode`
- `Papers.arxiv_2307_09735.maxCodeLength`
- `Papers.arxiv_2307_09735.exists_isPrefixFreeCode_maxCodeLength_eq_clog`
- `Papers.arxiv_2307_09735.exists_isPrefixFreeCode_maxCodeLength_eq_card_sub_one`
- `Papers.arxiv_2307_09735.maxCodeLength_trimmedCode_le`
- `Papers.arxiv_2307_09735.maxCodeLength_trimmedCode_eq`
- `Papers.arxiv_2307_09735.maxCodeLength_trimmedCodeFintype_eq`
- `Papers.arxiv_2307_09735.maxCodeLength_trimmedCodeFintype_block_eq_ceil_mul_log`
- `Papers.arxiv_2307_09735.exists_fin_four_skewed_trimmedCode_strict_reduction`

## Source correspondence

In `main.tex` (`arXiv:2307.09735v1`, Section 2):
- `\label{tr}` (Section 2.1, Equation (1), binary example $\mathrm{bin}_4(3) = 0011$, and
  first-bit decoder): `binWord_four_three`, `trimmedCode`, `trimmedCode_def`,
  `trimmedCode_of_length_le`, `trimmedCode_of_lt_length`, `trimmedCodeFintype`,
  `trimmedCodeFintype_def`, `trimmedCode_length_of_le`, `trimmedCode_length_of_gt`,
  `trimmedCode_length_le_clog_add_one`, `trimmedCode_length_le_length_add_one`,
  `trimmedCodeFintype_length_le`, `trimmedCodeFintype_length_le_length_add_one`,
  `isPrefixFreeCode_trimmedCode`, `isPrefixFreeCode_trimmedCodeFintype`, `trimmedCode_injective`,
  `decodeTrimmedCode`, `decodeTrimmedCode_def`, `decodeTrimmedCode_trimmedCode_append`,
  `decodeTrimmedCode_trimmedCode`, `exists_isPrefixFreeCode_maxCodeLength_eq_clog`,
  `exists_isPrefixFreeCode_maxCodeLength_eq_card_sub_one`,
  `exists_fin_four_skewed_trimmedCode_strict_reduction`.
- `\label{i}` (Section 2.2, Equation (2) and exact trimmed maximum codeword length):
  `maxCodeLength`, `maxCodeLength_def`, `length_le_maxCodeLength`,
  `exists_length_eq_maxCodeLength`, `maxCodeLength_trimmedCode_le`,
  `maxCodeLength_trimmedCode_eq`, `maxCodeLength_trimmedCodeFintype_le`,
  `maxCodeLength_trimmedCodeFintype_eq`, `maxCodeLength_trimmedCodeFintype_block_eq`,
  `maxCodeLength_trimmedCodeFintype_block_le_ceil_mul_log`,
  `maxCodeLength_trimmedCodeFintype_block_eq_ceil_mul_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09735

open InformationTheory
open PaperLib
open scoped BigOperators ENNReal

/-! ### Source example $\mathrm{bin}_4(3) = 0011$ and trimmed code $\lambda^{\mathrm{tr}}$ -/

section TrimmedCode

private lemma length_binWord : ∀ m n : ℕ, (Nat.binWord m n).length = m
  | 0, _ => by rw [Nat.binWord_def]; rfl
  | k + 1, n => by rw [Nat.binWord_def]; simp [length_binWord k (n / 2)]

/-- Sanity check matching the source example $\mathrm{bin}_4(3) = 0011$ on the canonical binary
word carrier `Nat.binWord`. -/
theorem binWord_four_three : Nat.binWord 4 3 = [false, false, true, true] := by
  rw [Nat.binWord_def]; simp

/-- The trimmed code transformation $\lambda^{\mathrm{tr}}$ on a finite message space `M` equipped
with an enumeration `e : M ≃ Fin L`, defined directly by lifting the canonical
`InformationTheory.trimmedCode` along `e`. -/
def trimmedCode {M : Type*} {L : ℕ} (e : M ≃ Fin L) (φ : M → List Bool) (m : M) : List Bool :=
  InformationTheory.trimmedCode (φ ∘ e.symm) (e m)

/-- Definitional unfolding of `trimmedCode` into the canonical `InformationTheory.trimmedCode`. -/
lemma trimmedCode_def {M : Type*} {L : ℕ} (e : M ≃ Fin L) (φ : M → List Bool) (m : M) :
    trimmedCode e φ m = InformationTheory.trimmedCode (φ ∘ e.symm) (e m) := by
  rw [trimmedCode]

/-- Piecewise evaluation of `trimmedCode` matching Equation `(\ref{tr})`. -/
lemma trimmedCode_eq_ite {M : Type*} {L : ℕ} (e : M ≃ Fin L) (φ : M → List Bool) (m : M) :
    trimmedCode e φ m =
      if (φ m).length ≤ Nat.clog 2 L then
        false :: φ m
      else
        true :: Nat.binWord (Nat.clog 2 L) (e m).val := by
  simp [trimmedCode_def, InformationTheory.trimmedCode_def]

/-- When `(φ m).length ≤ Nat.clog 2 L`, `trimmedCode e φ m` is `false :: φ m`. -/
lemma trimmedCode_of_length_le {M : Type*} {L : ℕ} (e : M ≃ Fin L) {φ : M → List Bool} {m : M}
    (h : (φ m).length ≤ Nat.clog 2 L) :
    trimmedCode e φ m = false :: φ m := by
  simp [trimmedCode_eq_ite, h]

/-- When `Nat.clog 2 L < (φ m).length`, `trimmedCode e φ m` is
`true :: Nat.binWord (Nat.clog 2 L) (e m).val`. -/
lemma trimmedCode_of_lt_length {M : Type*} {L : ℕ} (e : M ≃ Fin L) {φ : M → List Bool} {m : M}
    (h : Nat.clog 2 L < (φ m).length) :
    trimmedCode e φ m = true :: Nat.binWord (Nat.clog 2 L) (e m).val := by
  simp [trimmedCode_eq_ite, not_le.mpr h]

/-- Canonical finite-type specialization of `trimmedCode` using `Fintype.equivFin M`. -/
noncomputable def trimmedCodeFintype {M : Type*} [Fintype M] (φ : M → List Bool) (m : M) :
    List Bool :=
  trimmedCode (Fintype.equivFin M) φ m

/-- Definitional unfolding of `trimmedCodeFintype`. -/
lemma trimmedCodeFintype_def {M : Type*} [Fintype M] (φ : M → List Bool) (m : M) :
    trimmedCodeFintype φ m = trimmedCode (Fintype.equivFin M) φ m := by
  rw [trimmedCodeFintype]

/-- In the non-truncated branch `(φ m).length ≤ Nat.clog 2 L`, `trimmedCode` increases codeword
length by `1`. -/
lemma trimmedCode_length_of_le {M : Type*} {L : ℕ} (e : M ≃ Fin L) {φ : M → List Bool} {m : M}
    (h : (φ m).length ≤ Nat.clog 2 L) :
    (trimmedCode e φ m).length = (φ m).length + 1 := by
  simp [trimmedCode_of_length_le e h]

/-- In the truncated branch `Nat.clog 2 L < (φ m).length`, `trimmedCode` produces a codeword of
length `Nat.clog 2 L + 1`. -/
lemma trimmedCode_length_of_gt {M : Type*} {L : ℕ} (e : M ≃ Fin L) {φ : M → List Bool} {m : M}
    (h : Nat.clog 2 L < (φ m).length) :
    (trimmedCode e φ m).length = Nat.clog 2 L + 1 := by
  simp [trimmedCode_of_lt_length e h]

/-- Every codeword of `trimmedCode e φ` has length at most `Nat.clog 2 L + 1`. -/
theorem trimmedCode_length_le_clog_add_one {M : Type*} {L : ℕ} (e : M ≃ Fin L)
    (φ : M → List Bool) (m : M) :
    (trimmedCode e φ m).length ≤ Nat.clog 2 L + 1 := by
  rw [trimmedCode_def]
  exact InformationTheory.length_trimmedCode_le_clog_add_one (φ ∘ e.symm) (e m)

/-- Every codeword of `trimmedCode e φ` has length at most `(φ m).length + 1`. -/
theorem trimmedCode_length_le_length_add_one {M : Type*} {L : ℕ} (e : M ≃ Fin L)
    (φ : M → List Bool) (m : M) :
    (trimmedCode e φ m).length ≤ (φ m).length + 1 := by
  rw [trimmedCode_def]
  simpa using InformationTheory.length_trimmedCode_le_length_add_one (φ ∘ e.symm) (e m)

/-- Every codeword of `trimmedCodeFintype φ` has length at most
`Nat.clog 2 (Fintype.card M) + 1`. -/
theorem trimmedCodeFintype_length_le {M : Type*} [Fintype M] (φ : M → List Bool) (m : M) :
    (trimmedCodeFintype φ m).length ≤ Nat.clog 2 (Fintype.card M) + 1 := by
  rw [trimmedCodeFintype_def]
  exact trimmedCode_length_le_clog_add_one (Fintype.equivFin M) φ m

/-- Every codeword of `trimmedCodeFintype φ` has length at most `(φ m).length + 1`. -/
theorem trimmedCodeFintype_length_le_length_add_one {M : Type*} [Fintype M]
    (φ : M → List Bool) (m : M) :
    (trimmedCodeFintype φ m).length ≤ (φ m).length + 1 := by
  rw [trimmedCodeFintype_def]
  exact trimmedCode_length_le_length_add_one (Fintype.equivFin M) φ m

/-- Trimming preserves injective prefix-free codes: if `φ` is prefix-free, then `trimmedCode e φ`
is prefix-free. -/
theorem isPrefixFreeCode_trimmedCode {M : Type*} {L : ℕ} (e : M ≃ Fin L)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    IsPrefixFreeCode (trimmedCode e φ) := by
  have hfun : trimmedCode e φ = InformationTheory.trimmedCode (φ ∘ e.symm) ∘ e := by
    funext m; exact trimmedCode_def e φ m
  rw [hfun]
  exact ((hφ.comp_equiv e.symm).trimmedCode).comp_equiv e

/-- Trimming preserves injective prefix-free codes on any `Fintype` message space. -/
theorem isPrefixFreeCode_trimmedCodeFintype {M : Type*} [Fintype M]
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    IsPrefixFreeCode (trimmedCodeFintype φ) := by
  have hfun : trimmedCodeFintype φ = trimmedCode (Fintype.equivFin M) φ := by
    funext m; exact trimmedCodeFintype_def φ m
  rw [hfun]
  exact isPrefixFreeCode_trimmedCode (Fintype.equivFin M) hφ

/-- Trimming preserves lossless (injective) codes: if `φ` is injective, then `trimmedCode e φ` is
injective. -/
theorem trimmedCode_injective {M : Type*} {L : ℕ} (e : M ≃ Fin L) {φ : M → List Bool}
    (hφ : Function.Injective φ) :
    Function.Injective (trimmedCode e φ) := by
  intro m₁ m₂ heq
  by_cases h₁ : (φ m₁).length ≤ Nat.clog 2 L <;> by_cases h₂ : (φ m₂).length ≤ Nat.clog 2 L
  · rw [trimmedCode_of_length_le e h₁, trimmedCode_of_length_le e h₂, List.cons.injEq] at heq
    exact hφ heq.2
  · rw [trimmedCode_of_length_le e h₁, trimmedCode_of_lt_length e (lt_of_not_ge h₂),
      List.cons.injEq] at heq
    exact False.elim (Bool.false_ne_true heq.1)
  · rw [trimmedCode_of_lt_length e (lt_of_not_ge h₁), trimmedCode_of_length_le e h₂,
      List.cons.injEq] at heq
    exact False.elim (Bool.false_ne_true heq.1.symm)
  · rw [trimmedCode_of_lt_length e (lt_of_not_ge h₁),
      trimmedCode_of_lt_length e (lt_of_not_ge h₂), List.cons.injEq] at heq
    have hlt₁ : (e m₁).val < 2 ^ Nat.clog 2 L :=
      (e m₁).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two L)
    have hlt₂ : (e m₂).val < 2 ^ Nat.clog 2 L :=
      (e m₂).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two L)
    have hval : (e m₁).val = (e m₂).val := (Nat.binWord_eq_iff hlt₁ hlt₂).mp heq.2
    exact e.injective (Fin.ext hval)

/-- Computable streaming first-bit decoder for `trimmedCode e φ` on a binary bitstream `w`,
built directly on the canonical `InformationTheory.decodeTrimmedCode` and
`InformationTheory.decodePrefixCode`. If the leading bit is `false` (`0`), it decodes the prefix
codeword of `φ`; if the leading bit is `true` (`1`), it reads the next `Nat.clog 2 L` bits via
`Nat.ofBinWord` and recovers the message via `e.symm`, returning `(m, rest)`. -/
def decodeTrimmedCode {M : Type*} {L : ℕ} (e : M ≃ Fin L) (φ : M → List Bool)
    (w : List Bool) : Option (M × List Bool) :=
  (InformationTheory.decodeTrimmedCode L (InformationTheory.decodePrefixCode (φ ∘ e.symm)) w).map
    fun p ↦ (e.symm p.1, p.2)

/-- Definitional unfolding of `decodeTrimmedCode`. -/
lemma decodeTrimmedCode_def {M : Type*} {L : ℕ} (e : M ≃ Fin L) (φ : M → List Bool)
    (w : List Bool) :
    decodeTrimmedCode e φ w =
      (InformationTheory.decodeTrimmedCode L
        (InformationTheory.decodePrefixCode (φ ∘ e.symm)) w).map
        fun p ↦ (e.symm p.1, p.2) := by
  rw [decodeTrimmedCode]

/-- For any prefix-free code `φ`, the computable streaming decoder `decodeTrimmedCode e φ` uniquely
recovers `(m, rest)` from `trimmedCode e φ m ++ rest`. -/
theorem decodeTrimmedCode_trimmedCode_append {M : Type*} {L : ℕ} (e : M ≃ Fin L)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) (m : M) (rest : List Bool) :
    decodeTrimmedCode e φ (trimmedCode e φ m ++ rest) = some (m, rest) := by
  have hdec : ∀ (i : Fin L) (r : List Bool),
      InformationTheory.decodePrefixCode (φ ∘ e.symm) ((φ ∘ e.symm) i ++ r) = some (i, r) :=
    fun i r ↦ InformationTheory.decodePrefixCode_append (hφ.comp_equiv e.symm) i r
  rw [decodeTrimmedCode_def, trimmedCode_def,
    InformationTheory.decodeTrimmedCode_append hdec (e m) rest]
  simp

/-- For any prefix-free code `φ`, `decodeTrimmedCode e φ` recovers `(m, [])` from the isolated
trimmed codeword `trimmedCode e φ m`. -/
theorem decodeTrimmedCode_trimmedCode {M : Type*} {L : ℕ} (e : M ≃ Fin L)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) (m : M) :
    decodeTrimmedCode e φ (trimmedCode e φ m) = some (m, []) := by
  simpa using decodeTrimmedCode_trimmedCode_append e hφ m []

end TrimmedCode

/-! ### Maximum codeword length $l = \max_{u} |\varphi(u)|$ and block messages $A^n$ -/

section MaxCodeLength

/-- Maximum codeword length $l = \max_{m \in M} |\varphi(m)|$ of a binary code `φ` on a finite
message space `M`. -/
def maxCodeLength {M : Type*} [Fintype M] (φ : M → List Bool) : ℕ :=
  Finset.univ.sup fun m ↦ (φ m).length

/-- Definitional unfolding of `maxCodeLength`. -/
lemma maxCodeLength_def {M : Type*} [Fintype M] (φ : M → List Bool) :
    maxCodeLength φ = Finset.univ.sup fun m ↦ (φ m).length := by
  rw [maxCodeLength]

/-- Every codeword `φ m` has length at most `maxCodeLength φ`. -/
theorem length_le_maxCodeLength {M : Type*} [Fintype M] (φ : M → List Bool) (m : M) :
    (φ m).length ≤ maxCodeLength φ := by
  rw [maxCodeLength_def]
  exact Finset.le_sup (f := fun m ↦ (φ m).length) (Finset.mem_univ m)

/-- On a nonempty finite message space `M`, the maximum codeword length `maxCodeLength φ` is
attained by some message `m : M`. -/
theorem exists_length_eq_maxCodeLength {M : Type*} [Fintype M] [Nonempty M]
    (φ : M → List Bool) :
    ∃ m : M, (φ m).length = maxCodeLength φ := by
  rw [maxCodeLength_def]
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun m : M ↦ (φ m).length)
  exact ⟨m, hm.symm⟩

/-- On any nonempty finite message space `M`, there exists a prefix-free binary code whose maximum
codeword length equals `Nat.clog 2 (Fintype.card M)` ($\lceil \log_2 L \rceil$), realized by
lifting the canonical `InformationTheory.fixedWidthCode`. -/
theorem exists_isPrefixFreeCode_maxCodeLength_eq_clog {M : Type*} [Fintype M] [Nonempty M] :
    ∃ φ : M → List Bool, IsPrefixFreeCode φ ∧
      maxCodeLength φ = Nat.clog 2 (Fintype.card M) := by
  let e := Fintype.equivFin M
  let φ : M → List Bool := InformationTheory.fixedWidthCode (Fintype.card M) ∘ e
  refine ⟨φ, (InformationTheory.isPrefixFreeCode_fixedWidthCode (Fintype.card M)).comp_equiv e, ?_⟩
  have hlen_fn : ∀ i : Fin (Fintype.card M),
      (InformationTheory.fixedWidthCode (Fintype.card M) i).length =
        Nat.clog 2 (Fintype.card M) := fun i ↦ by
    rw [InformationTheory.fixedWidthCode_def, length_binWord]
  rw [maxCodeLength_def]
  refine le_antisymm (Finset.sup_le fun m _ ↦ by simp [φ, hlen_fn]) ?_
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have hlen : (φ m₀).length = Nat.clog 2 (Fintype.card M) := hlen_fn (e m₀)
  exact hlen ▸ Finset.le_sup (f := fun m ↦ (φ m).length) (Finset.mem_univ m₀)

/-- Auxiliary unary-terminated prefix-free code on `Fin L`: assigns `1^i 0` to `i < L - 1` and
`1^{L - 1}` to `L - 1`. -/
def unaryTreeCode (L : ℕ) (i : Fin L) : List Bool :=
  if i.val + 1 < L then List.replicate i.val true ++ [false] else List.replicate (L - 1) true

/-- Definitional unfolding of `unaryTreeCode`. -/
lemma unaryTreeCode_def (L : ℕ) (i : Fin L) :
    unaryTreeCode L i =
      if i.val + 1 < L then List.replicate i.val true ++ [false]
      else List.replicate (L - 1) true := by
  rw [unaryTreeCode]

/-- Codeword length of `unaryTreeCode L i`: `i + 1` for `i + 1 < L`, and `L - 1` for `i = L - 1`. -/
lemma unaryTreeCode_length (L : ℕ) (i : Fin L) :
    (unaryTreeCode L i).length = if i.val + 1 < L then i.val + 1 else L - 1 := by
  by_cases hi : i.val + 1 < L <;> simp [unaryTreeCode_def, hi]

/-- The unary-terminated code `unaryTreeCode L` is prefix-free for every `L : ℕ`. -/
theorem isPrefixFreeCode_unaryTreeCode (L : ℕ) : IsPrefixFreeCode (unaryTreeCode L) := by
  rw [isPrefixFreeCode_iff_forall_prefix]
  intro i j ⟨t, ht⟩
  by_cases hi : i.val + 1 < L <;> by_cases hj : j.val + 1 < L
  · simp only [unaryTreeCode_def, hi, hj, ↓reduceIte] at ht
    have hget_i : (List.replicate i.val true ++ [false] ++ t)[i.val]? = some false := by
      simp [List.append_assoc]
    rw [ht] at hget_i
    by_cases hlt : i.val < j.val
    · have hget_j : (List.replicate j.val true ++ [false])[i.val]? = some true := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
        simp [hlt]
      rw [hget_j] at hget_i
      exact False.elim (Bool.false_ne_true (Option.some.inj hget_i).symm)
    · by_cases hgt : j.val < i.val
      · have hlen_le : i.val + 1 ≤ j.val + 1 := by
          have := congrArg List.length ht
          simp only [List.length_append, List.length_replicate, List.length_singleton] at this
          omega
        omega
      · exact Fin.ext (by omega)
  · simp only [unaryTreeCode_def, hi, hj, ↓reduceIte] at ht
    have hget_i : (List.replicate i.val true ++ [false] ++ t)[i.val]? = some false := by
      simp [List.append_assoc]
    rw [ht] at hget_i
    have hlt : i.val < L - 1 := by omega
    rw [List.getElem?_replicate] at hget_i
    simp [hlt] at hget_i
  · simp only [unaryTreeCode_def, hi, hj, ↓reduceIte] at ht
    have hlen_le : L - 1 ≤ j.val + 1 := by
      have := congrArg List.length ht
      simp only [List.length_append, List.length_replicate, List.length_singleton] at this
      omega
    have hj_eq : j.val = L - 2 := by omega
    have hget_j : (List.replicate j.val true ++ [false])[j.val]? = some false := by simp
    rw [← ht] at hget_j
    have hget_i : (List.replicate (L - 1) true ++ t)[j.val]? = some true := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [hj_eq]; omega
    rw [hget_i] at hget_j
    exact False.elim (Bool.false_ne_true (Option.some.inj hget_j).symm)
  · exact Fin.ext (by omega)

/-- On any finite message space `M` with `2 ≤ Fintype.card M`, there exists an injective
prefix-free binary code whose maximum codeword length is `Fintype.card M - 1`. -/
theorem exists_isPrefixFreeCode_maxCodeLength_eq_card_sub_one {M : Type*} [Fintype M]
    (hcard : 2 ≤ Fintype.card M) :
    ∃ φ : M → List Bool, IsPrefixFreeCode φ ∧ maxCodeLength φ = Fintype.card M - 1 := by
  let L := Fintype.card M
  let e := Fintype.equivFin M
  let φ : M → List Bool := unaryTreeCode L ∘ e
  refine ⟨φ, (isPrefixFreeCode_unaryTreeCode L).comp_equiv e, le_antisymm ?_ ?_⟩
  · rw [maxCodeLength_def]
    refine Finset.sup_le fun m _ ↦ ?_
    rw [show (φ m).length = (unaryTreeCode L (e m)).length from rfl, unaryTreeCode_length]
    split_ifs with h <;> omega
  · let mLast : M := e.symm ⟨L - 1, by omega⟩
    have hmLast : (φ mLast).length = L - 1 := by
      have hnot : ¬ (L - 1 + 1 < L) := by omega
      simp [φ, mLast, unaryTreeCode_length, hnot]
    exact hmLast ▸ length_le_maxCodeLength φ mLast

/-- The maximum codeword length of `trimmedCode e φ` is at most `Nat.clog 2 L + 1` for any code
`φ`. -/
theorem maxCodeLength_trimmedCode_le {M : Type*} [Fintype M] {L : ℕ} (e : M ≃ Fin L)
    (φ : M → List Bool) :
    maxCodeLength (trimmedCode e φ) ≤ Nat.clog 2 L + 1 := by
  rw [maxCodeLength_def]
  exact Finset.sup_le fun m _ ↦ trimmedCode_length_le_clog_add_one e φ m

/-- **Exact maximum codeword length of a trimmed prefix-free code** (Section 2.2, Equation
`(\ref{i})` & lines 148–149): for any nonempty finite message space `M` with `e : M ≃ Fin L` and
any prefix-free binary code `φ : M → List Bool`, Kraft's inequality guarantees that some codeword
has length at least `Nat.clog 2 L`, so `maxCodeLength (trimmedCode e φ) = Nat.clog 2 L + 1`. -/
theorem maxCodeLength_trimmedCode_eq {M : Type*} [Fintype M] [Nonempty M] {L : ℕ} (e : M ≃ Fin L)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    maxCodeLength (trimmedCode e φ) = Nat.clog 2 L + 1 := by
  refine le_antisymm (maxCodeLength_trimmedCode_le e φ) ?_
  have hcard : Fintype.card M = L := by simpa using Fintype.card_congr e
  have hL : 1 ≤ L := hcard ▸ Fintype.card_pos
  have hex : ∃ m₀ : M, Nat.clog 2 L ≤ (φ m₀).length := by
    by_cases hL1 : L = 1
    · obtain ⟨m₀⟩ := ‹Nonempty M›
      exact ⟨m₀, by simp [hL1]⟩
    · have hL2 : 2 ≤ L := by omega
      set k := Nat.clog 2 L
      have hk_pos : 1 ≤ k := Nat.clog_pos Nat.one_lt_two (by omega)
      have hpow_lt : 2 ^ (k - 1) < L := by
        by_contra hge
        have hle : L ≤ 2 ^ (k - 1) := le_of_not_gt hge
        have hk_le : k ≤ k - 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle
        omega
      by_contra hlt_all
      push Not at hlt_all
      have hKraft : ∑ m : M, (1 / (2 : ℝ)) ^ (φ m).length ≤ 1 := by
        simpa [Fintype.card_bool] using hφ.sum_one_div_card_pow_length_le_one
      have hterm : ∀ m : M, (1 / (2 : ℝ)) ^ (k - 1) ≤ (1 / (2 : ℝ)) ^ (φ m).length := fun m ↦ by
        have hm : (φ m).length ≤ k - 1 := Nat.le_sub_one_of_lt (hlt_all m)
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hm
      have hsum_ge : (L : ℝ) * (1 / (2 : ℝ)) ^ (k - 1) ≤ 1 := by
        calc
          (L : ℝ) * (1 / (2 : ℝ)) ^ (k - 1)
            = ∑ _m : M, (1 / (2 : ℝ)) ^ (k - 1) := by
              simp [hcard]
          _ ≤ ∑ m : M, (1 / (2 : ℝ)) ^ (φ m).length := Finset.sum_le_sum fun m _ ↦ hterm m
          _ ≤ 1 := hKraft
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have hL_le_real : (L : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        have h1 : (L : ℝ) / (2 : ℝ) ^ (k - 1) ≤ 1 := by
          simpa [one_div, inv_pow, div_eq_mul_inv] using hsum_ge
        exact (div_le_one hpow_pos).mp h1
      have hL_le : L ≤ 2 ^ (k - 1) := by exact_mod_cast hL_le_real
      omega
  obtain ⟨m₀, hm₀⟩ := hex
  have hlen_m₀ : (trimmedCode e φ m₀).length = Nat.clog 2 L + 1 := by
    by_cases hle : (φ m₀).length ≤ Nat.clog 2 L
    · have heq : (φ m₀).length = Nat.clog 2 L := le_antisymm hle hm₀
      rw [trimmedCode_length_of_le e hle, heq]
    · exact trimmedCode_length_of_gt e (lt_of_not_ge hle)
  exact hlen_m₀ ▸ length_le_maxCodeLength (trimmedCode e φ) m₀

/-- The maximum codeword length of `trimmedCodeFintype φ` is at most
`Nat.clog 2 (Fintype.card M) + 1`. -/
theorem maxCodeLength_trimmedCodeFintype_le {M : Type*} [Fintype M] (φ : M → List Bool) :
    maxCodeLength (trimmedCodeFintype φ) ≤ Nat.clog 2 (Fintype.card M) + 1 := by
  have hfun : trimmedCodeFintype φ = trimmedCode (Fintype.equivFin M) φ := by
    funext m; exact trimmedCodeFintype_def φ m
  rw [hfun]
  exact maxCodeLength_trimmedCode_le (Fintype.equivFin M) φ

/-- For any nonempty finite message space `M` and any prefix-free code `φ : M → List Bool`, the
maximum codeword length of `trimmedCodeFintype φ` equals `Nat.clog 2 (Fintype.card M) + 1`. -/
theorem maxCodeLength_trimmedCodeFintype_eq {M : Type*} [Fintype M] [Nonempty M]
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    maxCodeLength (trimmedCodeFintype φ) = Nat.clog 2 (Fintype.card M) + 1 := by
  have hfun : trimmedCodeFintype φ = trimmedCode (Fintype.equivFin M) φ := by
    funext m; exact trimmedCodeFintype_def φ m
  rw [hfun]
  exact maxCodeLength_trimmedCode_eq (Fintype.equivFin M) hφ

/-- For block messages $M = A^n$ (`Fin n → A`) over a nonempty finite alphabet `A` and any
prefix-free code `φ`, the maximum codeword length of `trimmedCodeFintype φ` equals
`Nat.clog 2 (Fintype.card A ^ n) + 1`. -/
theorem maxCodeLength_trimmedCodeFintype_block_eq {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    {φ : (Fin n → A) → List Bool} (hφ : IsPrefixFreeCode φ) :
    maxCodeLength (trimmedCodeFintype φ) = Nat.clog 2 (Fintype.card A ^ n) + 1 := by
  simpa [Fintype.card_fun, Fintype.card_fin] using maxCodeLength_trimmedCodeFintype_eq hφ

/-- For block messages $M = A^n$ over a nonempty finite alphabet `A`, the maximum codeword length
of `trimmedCodeFintype φ` is at most $\lceil n \log_2 |A| \rceil + 1$ for any code `φ`. -/
theorem maxCodeLength_trimmedCodeFintype_block_le_ceil_mul_log {A : Type*} [Fintype A] [Nonempty A]
    (n : ℕ) (φ : (Fin n → A) → List Bool) :
    maxCodeLength (trimmedCodeFintype φ) ≤
      ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ + 1 := by
  have h1 : 1 ≤ Fintype.card A ^ n := Nat.one_le_pow n (Fintype.card A) Fintype.card_pos
  have hthresh :
      Nat.clog 2 (Fintype.card A ^ n) =
        ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ := by
    rw [← Real.natCeil_log_div_log_two_eq_clog h1, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  simpa [Fintype.card_fun, Fintype.card_fin, hthresh] using maxCodeLength_trimmedCodeFintype_le φ

/-- **Section 2.2, lines 148–149**: for block messages $M = A^n$ over a nonempty finite alphabet
`A` and any prefix-free code `φ : (Fin n → A) → List Bool`, the maximum codeword length of
`trimmedCodeFintype φ` equals $\lceil n \log_2 |A| \rceil + 1$ (known in advance without
evaluating Equation `(\ref{i})`). -/
theorem maxCodeLength_trimmedCodeFintype_block_eq_ceil_mul_log {A : Type*} [Fintype A] [Nonempty A]
    (n : ℕ) {φ : (Fin n → A) → List Bool} (hφ : IsPrefixFreeCode φ) :
    maxCodeLength (trimmedCodeFintype φ) =
      ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ + 1 := by
  have h1 : 1 ≤ Fintype.card A ^ n := Nat.one_le_pow n (Fintype.card A) Fintype.card_pos
  have hthresh :
      Nat.clog 2 (Fintype.card A ^ n) =
        ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ := by
    rw [← Real.natCeil_log_div_log_two_eq_clog h1, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  rw [maxCodeLength_trimmedCodeFintype_block_eq n hφ, hthresh]

end MaxCodeLength

/-! ### Non-vacuity benchmark on `Fin 4` -/

section Benchmark

/-- Concrete non-degenerate benchmark on `Fin 4` (`Nat.clog 2 4 = 2`): a skewed prefix-free
binary code `φ` having a codeword of length `3 > Nat.clog 2 4` and maximum codeword length `4`
whose trimmed code `trimmedCode (Equiv.refl (Fin 4)) φ` remains prefix-free while strictly
reducing `maxCodeLength` from `4` to `3 = Nat.clog 2 4 + 1`. -/
theorem exists_fin_four_skewed_trimmedCode_strict_reduction :
    ∃ φ : Fin 4 → List Bool,
      IsPrefixFreeCode φ ∧
      IsPrefixFreeCode (trimmedCode (Equiv.refl (Fin 4)) φ) ∧
      Nat.clog 2 4 = 2 ∧
      (φ 2).length = 3 ∧
      Nat.clog 2 4 < (φ 2).length ∧
      maxCodeLength (trimmedCode (Equiv.refl (Fin 4)) φ) = 3 ∧
      maxCodeLength (trimmedCode (Equiv.refl (Fin 4)) φ) < maxCodeLength φ := by
  let φ : Fin 4 → List Bool :=
    ![[false], [true, false], [true, true, false], [true, true, true, false]]
  have hφ : IsPrefixFreeCode φ :=
    isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp [φ] at ht ⊢
  have hthresh : Nat.clog 2 4 = 2 := by decide
  have hmax_φ : maxCodeLength φ = 4 := by rw [maxCodeLength_def]; decide
  have hmax_tr : maxCodeLength (trimmedCode (Equiv.refl (Fin 4)) φ) = 3 := by
    rw [maxCodeLength_trimmedCode_eq (Equiv.refl (Fin 4)) hφ, hthresh]
  refine ⟨φ, hφ, isPrefixFreeCode_trimmedCode (Equiv.refl (Fin 4)) hφ, hthresh, rfl, ?_,
    hmax_tr, ?_⟩
  · rw [hthresh]; decide
  · omega

end Benchmark

end Papers.arxiv_2307_09735

end

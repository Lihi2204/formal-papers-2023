module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary $\ell$-Run-Length Limited Encoder and Boundary-Complement Block Padding

This module formalizes the binary $\ell$-run-length limited (RLL) counting lower bound, canonical
$1$-bit redundancy encoder/decoder, and boundary-complement block padding and concatenation used
in Construction I (Algorithm 1) from Section III (`\label{sec-3}`, lines 197–228) of
`main.tex` using standard Lean axioms:

1. **Binary $\ell$-RLL set and counting lower bound (`main.tex:197`, citing `\cite{b11}`)**:
   `binRLLSet`, `binRLLSet_def`, `mem_binRLLSet`, `isRunLengthLimited_of_le`,
   `binRLLSet_eq_univ_of_le`, `two_pow_pred_le_card_binRLLSet`, `nonempty_embedding_binRLLSet`,
   `rllEncoder`, `rllEncoder_def`, `rllDecoder`, `rllDecoder_def`, `rllEncoder_injective`,
   `isRunLengthLimited_rllEncoder`, and `rllDecoder_rllEncoder`.
2. **Boundary-complement padding and block concatenation (Algorithm 1 Steps 1–3)**:
   `padRLLBlock`, `unpadRLLBlock`, `concatPaddedBlocks`, `extractPaddedBlock`, boundary separation
   lemmas `padRLLBlock_zero_ne_one` and `padRLLBlock_n_ne_succ`, and preservation of the
   $\ell$-run-length limit under padding (`isRunLengthLimited_padRLLBlock`), unpadding
   (`isRunLengthLimited_unpadRLLBlock`), and concatenation
   (`isRunLengthLimited_concatPaddedBlocks`, `isRunLengthLimited_concatPaddedBlocks_of_blocks`).
3. **Concrete non-vacuity witness**:
   `binRLLSet_nonempty_and_rllEncoder_rll` and `concatPaddedBlocks_rllEncoder_rll_witness` for
   $\ell = 4$, $n = 11$.

## Main declarations

* `Papers.arxiv_2307_00221.binRLLSet`,
  `Papers.arxiv_2307_00221.two_pow_pred_le_card_binRLLSet`,
  `Papers.arxiv_2307_00221.rllEncoder`,
  `Papers.arxiv_2307_00221.rllDecoder`,
  `Papers.arxiv_2307_00221.rllEncoder_injective`,
  `Papers.arxiv_2307_00221.isRunLengthLimited_rllEncoder`,
  `Papers.arxiv_2307_00221.rllDecoder_rllEncoder`
* `Papers.arxiv_2307_00221.padRLLBlock`,
  `Papers.arxiv_2307_00221.unpadRLLBlock`,
  `Papers.arxiv_2307_00221.concatPaddedBlocks`,
  `Papers.arxiv_2307_00221.extractPaddedBlock`,
  `Papers.arxiv_2307_00221.isRunLengthLimited_padRLLBlock`,
  `Papers.arxiv_2307_00221.isRunLengthLimited_concatPaddedBlocks`,
  `Papers.arxiv_2307_00221.binRLLSet_nonempty_and_rllEncoder_rll`

## Source correspondence

* Section III, line 197 (citing `\cite{b11}`): `binRLLSet`, `two_pow_pred_le_card_binRLLSet`,
  `rllEncoder`, `rllDecoder`, `rllEncoder_injective`, `isRunLengthLimited_rllEncoder`,
  `rllDecoder_rllEncoder`.
* Section III, Algorithm 1 (`\label{ALG:1}`, lines 212–228), Steps 2–4: `padRLLBlock`,
  `unpadRLLBlock`, `concatPaddedBlocks`, `extractPaddedBlock`, `isRunLengthLimited_padRLLBlock`,
  `isRunLengthLimited_concatPaddedBlocks`, `isRunLengthLimited_concatPaddedBlocks_of_blocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Binary $\ell$-Run-Length Limited Sequences and Canonical $1$-Bit RLL Encoder -/

/-- The finite set of all $\ell$-run-length limited binary sequences of length $n$. -/
noncomputable def binRLLSet (ℓ n : ℕ) : Finset (Fin n → ZMod 2) :=
  @Finset.filter (Fin n → ZMod 2) (fun x ↦ IsRunLengthLimited ℓ x)
    (Classical.decPred _) Finset.univ

theorem binRLLSet_def (ℓ n : ℕ) :
    binRLLSet ℓ n =
      @Finset.filter (Fin n → ZMod 2) (fun x ↦ IsRunLengthLimited ℓ x)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_binRLLSet {ℓ n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ binRLLSet ℓ n ↔ IsRunLengthLimited ℓ x := by
  classical simp [binRLLSet_def]

/-- When $n \le \ell$, every sequence of length $n$ is $\ell$-run-length limited. -/
theorem isRunLengthLimited_of_le {n ℓ : ℕ} {α : Type*} (hn : n ≤ ℓ) (x : Fin n → α) :
    IsRunLengthLimited ℓ x := by
  rw [isRunLengthLimited_def]
  intro _ k hi _
  omega

/-- When $n \le \ell$, `binRLLSet ℓ n` is the entire space $\mathbb{Z}_2^n$. -/
theorem binRLLSet_eq_univ_of_le {ℓ n : ℕ} (hn : n ≤ ℓ) :
    binRLLSet ℓ n = Finset.univ := by
  ext x; simp [isRunLengthLimited_of_le hn x]

/-- Expand a length-$(n - \ell)$ binary sequence into a length-$n$ binary sequence whose
contiguous window of length $\ell + 1$ starting at $i < n - \ell$ is constant. -/
private def expandBadWindow {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (i : Fin (n - ℓ))
    (z : Fin (n - ℓ) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦
    if hj1 : j.val ≤ i.val then z ⟨j.val, by omega⟩
    else if _hj2 : j.val ≤ i.val + ℓ then z i
    else z ⟨j.val - ℓ, by omega⟩

/-- Project a length-$n$ binary sequence to the $n - \ell$ coordinates outside the redundant
positions $\{i + 1, \dots, i + \ell\}$. -/
private def compressBadWindow {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (i : Fin (n - ℓ))
    (x : Fin n → ZMod 2) : Fin (n - ℓ) → ZMod 2 :=
  fun k ↦
    if k.val ≤ i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val + ℓ, by omega⟩

private lemma compressBadWindow_expandBadWindow {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (i : Fin (n - ℓ))
    (z : Fin (n - ℓ) → ZMod 2) :
    compressBadWindow hℓn i (expandBadWindow hℓn i z) = z := by
  funext k
  simp only [compressBadWindow, expandBadWindow]
  by_cases hk : k.val ≤ i.val
  · simp [hk]
  · have hnot1 : ¬ (k.val + ℓ ≤ i.val) := by omega
    have hnot2 : ¬ (k.val + ℓ ≤ i.val + ℓ) := by omega
    simp only [hk, ↓reduceIte, hnot1, hnot2]
    exact congrArg z (Fin.ext (by dsimp; omega))

private lemma expandBadWindow_compressBadWindow {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (i : Fin (n - ℓ))
    {x : Fin n → ZMod 2}
    (hconst : ∀ a b : Fin (ℓ + 1),
      x ⟨i.val + a.val, by omega⟩ = x ⟨i.val + b.val, by omega⟩) :
    expandBadWindow hℓn i (compressBadWindow hℓn i x) = x := by
  funext j
  simp only [expandBadWindow, compressBadWindow]
  by_cases hj1 : j.val ≤ i.val
  · simp [hj1]
  · by_cases hj2 : j.val ≤ i.val + ℓ
    · simp only [hj1, ↓reduceIte, hj2, le_refl]
      have h := hconst ⟨0, Nat.zero_lt_succ ℓ⟩ ⟨j.val - i.val, by omega⟩
      refine (congrArg x (Fin.ext (by dsimp))).trans (h.trans ?_)
      exact congrArg x (Fin.ext (by dsimp; omega))
    · have hnot : ¬ (j.val - ℓ ≤ i.val) := by omega
      simp only [hj1, ↓reduceIte, hj2, hnot]
      exact congrArg x (Fin.ext (by dsimp; omega))

/-- The finite set of length-$n$ binary sequences whose window of length $\ell + 1$ starting at
offset $i < n - \ell$ is constant. -/
private def badWindowSet {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (i : Fin (n - ℓ)) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.image (expandBadWindow hℓn i)

private lemma card_badWindowSet_le {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (i : Fin (n - ℓ)) :
    (badWindowSet hℓn i).card ≤ 2 ^ (n - ℓ) := by
  calc (badWindowSet hℓn i).card
    _ ≤ (Finset.univ : Finset (Fin (n - ℓ) → ZMod 2)).card := Finset.card_image_le
    _ = 2 ^ (n - ℓ) := by simp

private lemma compl_binRLLSet_subset_biUnion_badWindowSet {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) :
    (Finset.univ \ binRLLSet ℓ n) ⊆
      Finset.univ.biUnion (fun i : Fin (n - ℓ) ↦ badWindowSet hℓn i) := by
  intro x hx
  rw [Finset.mem_sdiff, mem_binRLLSet, isRunLengthLimited_iff_not_exists_const_succ] at hx
  push Not at hx
  obtain ⟨_, i, hi, hconst⟩ := hx
  let idx : Fin (n - ℓ) := ⟨i, by omega⟩
  rw [Finset.mem_biUnion]
  refine ⟨idx, Finset.mem_univ idx, Finset.mem_image.mpr ?_⟩
  exact ⟨compressBadWindow hℓn idx x, Finset.mem_univ _,
    expandBadWindow_compressBadWindow hℓn idx hconst⟩

/-- **Counting lower bound for $\ell$-run-length limited binary words**: for $1 \le \ell$ and
$1 \le n \le 2^{\ell-1} + \ell - 1$, at least $2^{n-1}$ binary sequences of length $n$ are
$\ell$-run-length limited. -/
theorem two_pow_pred_le_card_binRLLSet {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn_pos : 1 ≤ n)
    (hn : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    2 ^ (n - 1) ≤ (binRLLSet ℓ n).card := by
  by_cases hle : n ≤ ℓ
  · rw [binRLLSet_eq_univ_of_le hle]
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hℓn : ℓ + 1 ≤ n := by omega
    have hbad_card : (Finset.univ \ binRLLSet ℓ n).card ≤ 2 ^ (n - 1) := by
      calc (Finset.univ \ binRLLSet ℓ n).card
        _ ≤ (Finset.univ.biUnion (fun i : Fin (n - ℓ) ↦ badWindowSet hℓn i)).card :=
            Finset.card_le_card (compl_binRLLSet_subset_biUnion_badWindowSet hℓn)
        _ ≤ ∑ i : Fin (n - ℓ), (badWindowSet hℓn i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (n - ℓ), 2 ^ (n - ℓ) :=
            Finset.sum_le_sum fun i _ ↦ card_badWindowSet_le hℓn i
        _ = (n - ℓ) * 2 ^ (n - ℓ) := by simp
        _ ≤ 2 ^ (ℓ - 1) * 2 ^ (n - ℓ) :=
            Nat.mul_le_mul_right (2 ^ (n - ℓ)) (by omega)
        _ = 2 ^ (n - 1) := by
            rw [← Nat.pow_add]
            congr 1; omega
    have hsum : (binRLLSet ℓ n).card + (Finset.univ \ binRLLSet ℓ n).card = 2 ^ n := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (binRLLSet ℓ n))
      rw [add_comm] at h1
      simpa using h1
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Nat.pow_succ]
      ring
    omega

/-- Existence of an injective embedding from $\mathbb{Z}_2^{n-1}$ into `binRLLSet ℓ n` whenever
$2^{n-1} \le |\mathrm{binRLLSet}(\ell, n)|$. -/
theorem nonempty_embedding_binRLLSet {ℓ n : ℕ}
    (hcard : 2 ^ (n - 1) ≤ (binRLLSet ℓ n).card) :
    Nonempty ((Fin (n - 1) → ZMod 2) ↪ binRLLSet ℓ n) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using hcard

/-- Canonical $1$-bit redundancy $\ell$-run-length limited encoder
$\mathbb{Z}_2^{n-1} \to \mathbb{Z}_2^n$: whenever $2^{n-1} \le |\mathrm{binRLLSet}(\ell, n)|$
(in particular for $1 \le \ell$ and $1 \le n \le 2^{\ell-1} + \ell - 1$), this maps
$\mathbb{Z}_2^{n-1}$ injectively into the $\ell$-run-length limited binary words of length $n$. -/
noncomputable def rllEncoder (ℓ n : ℕ) (y : Fin (n - 1) → ZMod 2) : Fin n → ZMod 2 :=
  if h : 2 ^ (n - 1) ≤ (binRLLSet ℓ n).card then
    ((Classical.choice (nonempty_embedding_binRLLSet h)) y).1
  else
    0

theorem rllEncoder_def (ℓ n : ℕ) (y : Fin (n - 1) → ZMod 2) :
    rllEncoder ℓ n y =
      if h : 2 ^ (n - 1) ≤ (binRLLSet ℓ n).card then
        ((Classical.choice (nonempty_embedding_binRLLSet h)) y).1
      else
        0 := by rfl

/-- Canonical left-inverse decoder $\mathbb{Z}_2^n \to \mathbb{Z}_2^{n-1}$ for
`rllEncoder ℓ n`. -/
noncomputable def rllDecoder (ℓ n : ℕ) (x : Fin n → ZMod 2) : Fin (n - 1) → ZMod 2 :=
  @dite _ (∃ y : Fin (n - 1) → ZMod 2, rllEncoder ℓ n y = x) (Classical.dec _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem rllDecoder_def (ℓ n : ℕ) (x : Fin n → ZMod 2) :
    rllDecoder ℓ n x =
      @dite _ (∃ y : Fin (n - 1) → ZMod 2, rllEncoder ℓ n y = x) (Classical.dec _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- For $1 \le \ell$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, `rllEncoder ℓ n` is injective. -/
theorem rllEncoder_injective {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn_pos : 1 ≤ n)
    (hn : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    Function.Injective (rllEncoder ℓ n) := by
  have hcard := two_pow_pred_le_card_binRLLSet hℓ hn_pos hn
  intro y₁ y₂ heq
  simp only [rllEncoder_def, hcard, ↓reduceDIte] at heq
  exact (Classical.choice (nonempty_embedding_binRLLSet hcard)).injective (Subtype.ext heq)

/-- For $1 \le \ell$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, every output of `rllEncoder ℓ n` is
$\ell$-run-length limited. -/
theorem isRunLengthLimited_rllEncoder {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn_pos : 1 ≤ n)
    (hn : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) (y : Fin (n - 1) → ZMod 2) :
    IsRunLengthLimited ℓ (rllEncoder ℓ n y) := by
  have hcard := two_pow_pred_le_card_binRLLSet hℓ hn_pos hn
  simp only [rllEncoder_def, hcard, ↓reduceDIte]
  exact mem_binRLLSet.mp ((Classical.choice (nonempty_embedding_binRLLSet hcard)) y).2

/-- For $1 \le \ell$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, `rllDecoder ℓ n` is a left inverse
of `rllEncoder ℓ n`. -/
@[simp, grind =] theorem rllDecoder_rllEncoder {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn_pos : 1 ≤ n)
    (hn : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) (y : Fin (n - 1) → ZMod 2) :
    rllDecoder ℓ n (rllEncoder ℓ n y) = y := by
  have hex : ∃ y' : Fin (n - 1) → ZMod 2, rllEncoder ℓ n y' = rllEncoder ℓ n y := ⟨y, rfl⟩
  simp only [rllDecoder_def, hex, ↓reduceDIte]
  exact rllEncoder_injective hℓ hn_pos hn (Classical.choose_spec hex)

/-! ### Boundary-Complement Padding and Block Concatenation (Algorithm 1 Steps 1–3) -/

/-- Pad an encoded block $\bm{y}' \in \mathbb{Z}_2^n$ ($n \ge 1$) with boundary complement bits
$z_1 = y'_1 + 1 \in \mathbb{Z}_2 \setminus \{y'_1\}$ and
$z_2 = y'_n + 1 \in \mathbb{Z}_2 \setminus \{y'_n\}$ to obtain
$z_1 \bm{y}' z_2 \in \mathbb{Z}_2^{n+2}$. -/
def padRLLBlock {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) : Fin (n + 2) → ZMod 2 :=
  fun j ↦
    if _hj0 : j.val = 0 then y' ⟨0, hn⟩ + 1
    else if _hjn : j.val ≤ n then y' ⟨j.val - 1, by omega⟩
    else y' ⟨n - 1, by omega⟩ + 1

theorem padRLLBlock_def {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) :
    padRLLBlock hn y' =
      fun j ↦
        if _hj0 : j.val = 0 then y' ⟨0, hn⟩ + 1
        else if _hjn : j.val ≤ n then y' ⟨j.val - 1, by omega⟩
        else y' ⟨n - 1, by omega⟩ + 1 := by rfl

@[grind =] theorem padRLLBlock_zero {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) :
    padRLLBlock hn y' ⟨0, by omega⟩ = y' ⟨0, hn⟩ + 1 := by
  simp [padRLLBlock_def]

@[simp, grind =] theorem padRLLBlock_succ_cast {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2)
    (j : Fin n) :
    padRLLBlock hn y' ⟨j.val + 1, by omega⟩ = y' j := by
  have hne : j.val + 1 ≠ 0 := by omega
  have hle : j.val + 1 ≤ n := by omega
  simp only [padRLLBlock_def, hne, ↓reduceDIte, hle]
  exact congrArg y' (Fin.ext (by dsimp))

@[simp, grind =] theorem padRLLBlock_last {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) :
    padRLLBlock hn y' ⟨n + 1, by omega⟩ = y' ⟨n - 1, by omega⟩ + 1 := by
  have hnotle : ¬ (n + 1 ≤ n) := by omega
  simp [padRLLBlock_def, hnotle]

/-- Strip the two boundary padding bits from a padded block in $\mathbb{Z}_2^{n+2}$ to recover
the interior block in $\mathbb{Z}_2^n$. -/
def unpadRLLBlock {n : ℕ} (z : Fin (n + 2) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ z ⟨j.val + 1, by omega⟩

theorem unpadRLLBlock_def {n : ℕ} (z : Fin (n + 2) → ZMod 2) :
    unpadRLLBlock z = fun j ↦ z ⟨j.val + 1, by omega⟩ := by rfl

@[simp, grind =] theorem unpadRLLBlock_apply {n : ℕ} (z : Fin (n + 2) → ZMod 2) (j : Fin n) :
    unpadRLLBlock z j = z ⟨j.val + 1, by omega⟩ := by rfl

@[simp, grind =] theorem unpadRLLBlock_padRLLBlock {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) :
    unpadRLLBlock (padRLLBlock hn y') = y' := by
  funext j; simp

/-- Boundary-complement padding `padRLLBlock hn` is injective. -/
theorem padRLLBlock_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (padRLLBlock hn) :=
  Function.LeftInverse.injective (unpadRLLBlock_padRLLBlock hn)

/-- Concatenate $t$ padded blocks of length $n + 2$ into $\bm{y}'' \in \mathbb{Z}_2^{(n+2)t}$. -/
def concatPaddedBlocks {n t : ℕ} (blocks : Fin t → Fin (n + 2) → ZMod 2) :
    Fin ((n + 2) * t) → ZMod 2 :=
  fun k ↦
    blocks
      ⟨k.val / (n + 2),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos (n + 1))).mpr
          (by simpa [Nat.mul_comm] using k.isLt)⟩
      ⟨k.val % (n + 2), Nat.mod_lt k.val (Nat.succ_pos (n + 1))⟩

theorem concatPaddedBlocks_def {n t : ℕ} (blocks : Fin t → Fin (n + 2) → ZMod 2) :
    concatPaddedBlocks blocks =
      fun k ↦
        blocks
          ⟨k.val / (n + 2),
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos (n + 1))).mpr
              (by simpa [Nat.mul_comm] using k.isLt)⟩
          ⟨k.val % (n + 2), Nat.mod_lt k.val (Nat.succ_pos (n + 1))⟩ := by rfl

/-- Extract the $i$-th padded block of length $n + 2$ from
$\bm{y}'' \in \mathbb{Z}_2^{(n+2)t}$. -/
def extractPaddedBlock {n t : ℕ} (y'' : Fin ((n + 2) * t) → ZMod 2) (i : Fin t) :
    Fin (n + 2) → ZMod 2 :=
  fun j ↦ y'' ⟨i.val * (n + 2) + j.val, by nlinarith [i.isLt, j.isLt]⟩

theorem extractPaddedBlock_def {n t : ℕ} (y'' : Fin ((n + 2) * t) → ZMod 2) (i : Fin t) :
    extractPaddedBlock y'' i =
      fun j ↦ y'' ⟨i.val * (n + 2) + j.val, by nlinarith [i.isLt, j.isLt]⟩ := by rfl

@[simp, grind =] theorem extractPaddedBlock_apply {n t : ℕ} (y'' : Fin ((n + 2) * t) → ZMod 2)
    (i : Fin t) (j : Fin (n + 2)) :
    extractPaddedBlock y'' i j =
      y'' ⟨i.val * (n + 2) + j.val, by nlinarith [i.isLt, j.isLt]⟩ := by rfl

@[simp, grind =] theorem extractPaddedBlock_concatPaddedBlocks {n t : ℕ}
    (blocks : Fin t → Fin (n + 2) → ZMod 2) (i : Fin t) :
    extractPaddedBlock (concatPaddedBlocks blocks) i = blocks i := by
  funext j
  have hm_pos : 0 < n + 2 := Nat.succ_pos (n + 1)
  have hdiv : (i.val * (n + 2) + j.val) / (n + 2) = i.val := by
    rw [Nat.mul_comm i.val (n + 2), Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * (n + 2) + j.val) % (n + 2) = j.val := by
    rw [Nat.mul_comm i.val (n + 2), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [extractPaddedBlock_apply, concatPaddedBlocks_def]
  exact congrArg₂ blocks (Fin.ext hdiv) (Fin.ext hmod)

@[simp, grind =] theorem concatPaddedBlocks_extractPaddedBlock {n t : ℕ}
    (y'' : Fin ((n + 2) * t) → ZMod 2) :
    concatPaddedBlocks (extractPaddedBlock y'') = y'' := by
  funext k
  simp only [concatPaddedBlocks_def, extractPaddedBlock_apply]
  exact congrArg y'' (Fin.ext (by dsimp; exact Nat.div_add_mod' k.val (n + 2)))

/-- Padded-block concatenation `concatPaddedBlocks` is injective. -/
theorem concatPaddedBlocks_injective (n t : ℕ) :
    Function.Injective (@concatPaddedBlocks n t) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrArg (fun y'' ↦ extractPaddedBlock y'' i) h

/-! ### Run-Length Limit Preservation Under Padding and Concatenation -/

private lemma add_one_ne_self_zmod2 (b : ZMod 2) : b + 1 ≠ b := by simp

/-- In `padRLLBlock hn y'`, position $0$ and position $1$ always carry distinct bits. -/
theorem padRLLBlock_zero_ne_one {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) :
    padRLLBlock hn y' ⟨0, by omega⟩ ≠ padRLLBlock hn y' ⟨1, by omega⟩ := by
  have h1 : padRLLBlock hn y' ⟨1, by omega⟩ = y' ⟨0, hn⟩ := padRLLBlock_succ_cast hn y' ⟨0, hn⟩
  rw [padRLLBlock_zero, h1]
  exact add_one_ne_self_zmod2 (y' ⟨0, hn⟩)

/-- In `padRLLBlock hn y'`, position $n$ and position $n + 1$ always carry distinct bits. -/
theorem padRLLBlock_n_ne_succ {n : ℕ} (hn : 1 ≤ n) (y' : Fin n → ZMod 2) :
    padRLLBlock hn y' ⟨n, by omega⟩ ≠ padRLLBlock hn y' ⟨n + 1, by omega⟩ := by
  have hn_eq :
      (⟨n, by omega⟩ : Fin (n + 2)) = ⟨(⟨n - 1, by omega⟩ : Fin n).val + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hn_eq, padRLLBlock_succ_cast, padRLLBlock_last]
  exact (add_one_ne_self_zmod2 (y' ⟨n - 1, by omega⟩)).symm

/-- Boundary-complement padding preserves the $\ell$-run-length limit for any $\ell \ge 1$. -/
theorem isRunLengthLimited_padRLLBlock {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    {y' : Fin n → ZMod 2} (hy' : IsRunLengthLimited ℓ y') :
    IsRunLengthLimited ℓ (padRLLBlock hn y') := by
  rw [isRunLengthLimited_def] at hy' ⊢
  intro i k hi hconst
  by_cases hk : k ≤ 1
  · omega
  · have hk2 : 2 ≤ k := by omega
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact padRLLBlock_zero_ne_one hn y' (hconst ⟨0, by omega⟩ ⟨1, by omega⟩)
    have hik : i + k ≤ n + 1 := by
      by_contra hgt
      have hn1 := hconst ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
      have e1 : (⟨i + (k - 2), by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have e2 : (⟨i + (k - 1), by omega⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e1, e2] at hn1
      exact padRLLBlock_n_ne_succ hn y' hn1
    have hshift : ∀ a : Fin k,
        padRLLBlock hn y' ⟨i + a.val, by omega⟩ = y' ⟨(i - 1) + a.val, by omega⟩ := fun a ↦ by
      have e : (⟨i + a.val, by omega⟩ : Fin (n + 2)) =
          ⟨(⟨(i - 1) + a.val, by omega⟩ : Fin n).val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e, padRLLBlock_succ_cast]
    refine hy' (i - 1) k (by omega) (fun a b ↦ ?_)
    rw [← hshift a, ← hshift b]
    exact hconst a b

/-- Dot-notation alias for `isRunLengthLimited_padRLLBlock`. -/
theorem IsRunLengthLimited.padRLLBlock {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    {y' : Fin n → ZMod 2} (hy' : IsRunLengthLimited ℓ y') :
    IsRunLengthLimited ℓ (Papers.arxiv_2307_00221.padRLLBlock hn y') :=
  isRunLengthLimited_padRLLBlock hn hℓ hy'

/-- Unpadding a padded block preserves the $\ell$-run-length limit. -/
theorem isRunLengthLimited_unpadRLLBlock {n ℓ : ℕ} {z : Fin (n + 2) → ZMod 2}
    (hz : IsRunLengthLimited ℓ z) :
    IsRunLengthLimited ℓ (unpadRLLBlock z) := by
  rw [isRunLengthLimited_def] at hz ⊢
  intro i k hi hconst
  refine hz (i + 1) k (by omega) fun a b ↦ ?_
  have h := hconst a b
  simp only [unpadRLLBlock_apply] at h
  exact (congrArg z (Fin.ext (by dsimp; omega))).trans
    (h.trans (congrArg z (Fin.ext (by dsimp; omega))))

/-- Dot-notation alias for `isRunLengthLimited_unpadRLLBlock`. -/
theorem IsRunLengthLimited.unpadRLLBlock {n ℓ : ℕ} {z : Fin (n + 2) → ZMod 2}
    (hz : IsRunLengthLimited ℓ z) :
    IsRunLengthLimited ℓ (Papers.arxiv_2307_00221.unpadRLLBlock z) :=
  isRunLengthLimited_unpadRLLBlock hz

/-- **Run-length limit preservation under padded-block concatenation**: for $\ell \ge 3$ and
$n \ge 1$, if each block $\bm{y}'_i \in \mathbb{Z}_2^n$ ($i \in \mathrm{Fin}\,t$) is
$\ell$-run-length limited, then the concatenation
$\bm{y}'' = (z_{1,1}\bm{y}'_1 z_{1,2}, \dots, z_{t,1}\bm{y}'_t z_{t,2}) \in \mathbb{Z}_2^{(n+2)t}$
of their boundary-padded blocks is also $\ell$-run-length limited. -/
theorem isRunLengthLimited_concatPaddedBlocks {n t ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 3 ≤ ℓ)
    (y' : Fin t → Fin n → ZMod 2) (hy' : ∀ i : Fin t, IsRunLengthLimited ℓ (y' i)) :
    IsRunLengthLimited ℓ (concatPaddedBlocks (fun i ↦ padRLLBlock hn (y' i))) := by
  let blocks : Fin t → Fin (n + 2) → ZMod 2 := fun i ↦ padRLLBlock hn (y' i)
  change IsRunLengthLimited ℓ (concatPaddedBlocks blocks)
  have hval : ∀ (r : ℕ) (hr : r < t) (j : ℕ) (hj : j < n + 2),
      concatPaddedBlocks blocks ⟨r * (n + 2) + j, by nlinarith⟩ = blocks ⟨r, hr⟩ ⟨j, hj⟩ :=
    fun r hr j hj ↦ by
      simpa [extractPaddedBlock_apply] using
        congrFun (extractPaddedBlock_concatPaddedBlocks blocks ⟨r, hr⟩) ⟨j, hj⟩
  rw [isRunLengthLimited_def]
  intro i k hi hconst
  by_cases hk : k ≤ 2
  · omega
  · have hk3 : 3 ≤ k := by omega
    have hrem_lt : i % (n + 2) < n + 2 := Nat.mod_lt i (Nat.succ_pos (n + 1))
    have hi_decomp : (i / (n + 2)) * (n + 2) + i % (n + 2) = i := Nat.div_add_mod' i (n + 2)
    generalize i / (n + 2) = q at hi_decomp
    generalize i % (n + 2) = rem at hi_decomp hrem_lt
    have hq_lt : q < t := by
      by_contra! hge
      have hmul : (n + 2) * t ≤ q * (n + 2) := by
        rw [Nat.mul_comm (n + 2) t]
        exact Nat.mul_le_mul_right (n + 2) hge
      omega
    have hq_bound : q * (n + 2) + (n + 2) ≤ (n + 2) * t := by
      have h1 : (q + 1) * (n + 2) ≤ t * (n + 2) := Nat.mul_le_mul_right (n + 2) hq_lt
      linarith
    have hrem_ne_zero : rem ≠ 0 := fun hrem0 ↦ by
      have h01 := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
      have e0 : (⟨i + 0, by omega⟩ : Fin ((n + 2) * t)) = ⟨q * (n + 2) + 0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have e1 : (⟨i + 1, by omega⟩ : Fin ((n + 2) * t)) = ⟨q * (n + 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e0, e1, hval q hq_lt 0 (by omega), hval q hq_lt 1 (by omega)] at h01
      exact padRLLBlock_zero_ne_one hn (y' ⟨q, hq_lt⟩) h01
    have hrem_ne_last : rem ≠ n + 1 := fun hremlast ↦ by
      have hq1_lt : q + 1 < t := by
        by_contra! hge
        have hmul : (n + 2) * t ≤ (q + 1) * (n + 2) := by
          rw [Nat.mul_comm (n + 2) t]
          exact Nat.mul_le_mul_right (n + 2) hge
        linarith
      have hq1_bound : (q + 1) * (n + 2) + (n + 2) ≤ (n + 2) * t := by
        have h1 : (q + 2) * (n + 2) ≤ t * (n + 2) := Nat.mul_le_mul_right (n + 2) hq1_lt
        linarith
      have h12 := hconst ⟨1, by omega⟩ ⟨2, by omega⟩
      have e1 :
          (⟨i + 1, by omega⟩ : Fin ((n + 2) * t)) = ⟨(q + 1) * (n + 2) + 0, by omega⟩ :=
        Fin.ext (by dsimp; linarith)
      have e2 :
          (⟨i + 2, by omega⟩ : Fin ((n + 2) * t)) = ⟨(q + 1) * (n + 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; linarith)
      rw [e1, e2, hval (q + 1) hq1_lt 0 (by omega), hval (q + 1) hq1_lt 1 (by omega)] at h12
      exact padRLLBlock_zero_ne_one hn (y' ⟨q + 1, hq1_lt⟩) h12
    have hrem_le_n : rem ≤ n := by omega
    have hrem_k_le : rem + k ≤ n + 1 := by
      by_contra hgt
      have hnn1 := hconst ⟨n - rem, by omega⟩ ⟨n + 1 - rem, by omega⟩
      have en : (⟨i + (n - rem), by omega⟩ : Fin ((n + 2) * t)) =
          ⟨q * (n + 2) + n, by omega⟩ := Fin.ext (by dsimp; omega)
      have en1 : (⟨i + (n + 1 - rem), by omega⟩ : Fin ((n + 2) * t)) =
          ⟨q * (n + 2) + (n + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [en, en1, hval q hq_lt n (by omega), hval q hq_lt (n + 1) (by omega)] at hnn1
      exact padRLLBlock_n_ne_succ hn (y' ⟨q, hq_lt⟩) hnn1
    have hpad_rll : IsRunLengthLimited ℓ (blocks ⟨q, hq_lt⟩) :=
      isRunLengthLimited_padRLLBlock hn (by omega) (hy' ⟨q, hq_lt⟩)
    rw [isRunLengthLimited_def] at hpad_rll
    have hlocal : ∀ a : Fin k,
        concatPaddedBlocks blocks ⟨i + a.val, by omega⟩ =
          blocks ⟨q, hq_lt⟩ ⟨rem + a.val, by omega⟩ := fun a ↦ by
      have e : (⟨i + a.val, by omega⟩ : Fin ((n + 2) * t)) =
          ⟨q * (n + 2) + (rem + a.val), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e, hval q hq_lt (rem + a.val) (by omega)]
    refine hpad_rll rem k (by omega) (fun a b ↦ ?_)
    rw [← hlocal a, ← hlocal b]
    exact hconst a b

/-- Variant of `isRunLengthLimited_concatPaddedBlocks` phrased directly in terms of padded blocks
`blocks i = padRLLBlock hn (y' i)` that are each $\ell$-run-length limited. -/
theorem isRunLengthLimited_concatPaddedBlocks_of_blocks {n t ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 3 ≤ ℓ)
    (blocks : Fin t → Fin (n + 2) → ZMod 2) (y' : Fin t → Fin n → ZMod 2)
    (hblocks_eq : ∀ i : Fin t, blocks i = padRLLBlock hn (y' i))
    (hblocks_rll : ∀ i : Fin t, IsRunLengthLimited ℓ (blocks i)) :
    IsRunLengthLimited ℓ (concatPaddedBlocks blocks) := by
  have heq : blocks = fun i ↦ padRLLBlock hn (y' i) := funext hblocks_eq
  rw [heq]
  refine isRunLengthLimited_concatPaddedBlocks hn hℓ y' (fun i ↦ ?_)
  rw [← unpadRLLBlock_padRLLBlock hn (y' i), ← hblocks_eq i]
  exact isRunLengthLimited_unpadRLLBlock (hblocks_rll i)

/-! ### Concrete Non-Vacuity Witness ($\ell = 4, n = 11$) -/

/-- Concrete non-vacuity witness for `binRLLSet`, `rllEncoder`, and `rllDecoder` at the
Construction I parameters $\ell = 4$, $n = 11$ ($n = 2^{\ell - 1} + \ell - 1$):
`binRLLSet 4 11` has cardinality at least $2^{10}$ and is nonempty, `rllEncoder 4 11` is
injective, and every encoded word is $4$-run-length limited and inverted by `rllDecoder 4 11`. -/
theorem binRLLSet_nonempty_and_rllEncoder_rll :
    2 ^ 10 ≤ (binRLLSet 4 11).card ∧
      (binRLLSet 4 11).Nonempty ∧
      Function.Injective (rllEncoder 4 11) ∧
      (∀ y : Fin 10 → ZMod 2,
        IsRunLengthLimited 4 (rllEncoder 4 11 y) ∧
        rllDecoder 4 11 (rllEncoder 4 11 y) = y) := by
  have hℓ : (1 : ℕ) ≤ 4 := by norm_num
  have hn_pos : (1 : ℕ) ≤ 11 := by norm_num
  have hn_ub : 11 ≤ 2 ^ (4 - 1) + 4 - 1 := by norm_num
  have hcard : 2 ^ (11 - 1) ≤ (binRLLSet 4 11).card :=
    two_pow_pred_le_card_binRLLSet hℓ hn_pos hn_ub
  refine ⟨hcard, ⟨rllEncoder 4 11 0, mem_binRLLSet.mpr ?_⟩,
    rllEncoder_injective hℓ hn_pos hn_ub,
    fun y ↦ ⟨isRunLengthLimited_rllEncoder hℓ hn_pos hn_ub y,
      rllDecoder_rllEncoder hℓ hn_pos hn_ub y⟩⟩
  exact isRunLengthLimited_rllEncoder hℓ hn_pos hn_ub 0

/-- Concrete non-vacuity witness for boundary-complement padding and block concatenation at
$\ell = 4$, $n = 11$, $t = 2$. -/
theorem concatPaddedBlocks_rllEncoder_rll_witness (y : Fin 2 → Fin 10 → ZMod 2) :
    IsRunLengthLimited 4
      (concatPaddedBlocks (fun i ↦
        padRLLBlock (by norm_num : 1 ≤ 11) (rllEncoder 4 11 (y i)))) :=
  isRunLengthLimited_concatPaddedBlocks (by norm_num : 1 ≤ 11) (by norm_num : 3 ≤ 4)
    (fun i ↦ rllEncoder 4 11 (y i))
    (fun i ↦ isRunLengthLimited_rllEncoder (ℓ := 4) (n := 11)
      (by norm_num) (by norm_num) (by norm_num) (y i))

end Papers.arxiv_2307_00221

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shibsankar Das, Adrish Banerjee, and Zilong Liu, "Root Cross Z-Complementary Pairs with Large ZCZ
Width", arXiv:2308.06687 (v1), https://arxiv.org/abs/2308.06687v1, published in 2022 IEEE
International Symposium on Information Theory (ISIT), Espoo, Finland, 2022, pp. 522-527,
https://doi.org/10.1109/ISIT50566.2022.9834651. Original paper copyright (c) 2022-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.CrossZComplementary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Definitions and Preliminaries for Root Cross $Z$-Complementary Pairs (`arXiv:2308.06687v1`)

This module formalizes Section II ("Preliminaries") and the shared construction definitions of
Section III ("Proposed Construction of Root Cross $Z$-Complementary Sequences of Length
$2^{n-1}+2^{\nu+1}$") of Shibsankar Das, Adrish Banerjee, and Zilong Liu, *"Root Cross
$Z$-Complementary Pairs with Large ZCZ Width"* (`arXiv:2308.06687v1`), built on the canonical
`InformationTheory` carriers from `PaperLib.InformationTheory.ComplementaryCode`.

## Main declarations

* `Papers.arxiv_2308_06687.psiQ`: $q$-ary phase modulation $\psi_q(\mathbf{x})$ built on
  `InformationTheory.rootOfUnity`, with Eq. (1) explicit `Fin (N - τ)` sum characterizations
  (`zmodCrossCorr_of_nonneg_fin`, `zmodCrossCorr_of_neg_fin`) and Eq. (2) / Definition 1 bridges
  (`isCrossZComplementaryPair_psiQ_iff`, `isCrossZComplementaryPair_psiQ_iff_nat`) to
  `InformationTheory.IsCrossZComplementaryPair`.
* `Papers.arxiv_2308_06687.zczMax`, `Papers.arxiv_2308_06687.czcRatio`,
  `Papers.arxiv_2308_06687.czcRatio_le_one`, `Papers.arxiv_2308_06687.IsPerfectCZCP`,
  `Papers.arxiv_2308_06687.czcRatio_eq_one_of_isPerfectCZCP`: Definitions 2 and 3.
* `Papers.arxiv_2308_06687.GBF`, `Papers.arxiv_2308_06687.bitComp`,
  `Papers.arxiv_2308_06687.binVec`, `Papers.arxiv_2308_06687.sum_binVec_mul_two_pow`,
  `Papers.arxiv_2308_06687.binVec_sub_one_comp`, `Papers.arxiv_2308_06687.gbfSeq`,
  `Papers.arxiv_2308_06687.truncateSeq`, `Papers.arxiv_2308_06687.gbfTruncSeq`,
  `Papers.arxiv_2308_06687.truncateSeq_exampleSeq10`: Section II-B GBFs, little-endian binary
  vectors (via `InformationTheory.littleEndianBit`), truncation, and the length-10 example.
* `Papers.arxiv_2308_06687.Bipartition`, `Papers.arxiv_2308_06687.IsPrefixPerm`,
  `Papers.arxiv_2308_06687.huangQuad`, `Papers.arxiv_2308_06687.huangQuadMod`,
  `Papers.arxiv_2308_06687.huangGBF`, `Papers.arxiv_2308_06687.huangCompanionGBF`,
  `Papers.arxiv_2308_06687.rczcpModulus`, `Papers.arxiv_2308_06687.rczcpF`,
  `Papers.arxiv_2308_06687.rczcpG`, `Papers.arxiv_2308_06687.rczcpTruncLen`,
  `Papers.arxiv_2308_06687.rczcpSeqLen`, `Papers.arxiv_2308_06687.rczcpZCZWidth`,
  `Papers.arxiv_2308_06687.genRCZCPF`, `Papers.arxiv_2308_06687.genRCZCPG`: shared
  definitions for Lemma 1 and Algorithm 1.

## Source correspondence

* Section II-A, Eq. (1) -> `InformationTheory.zmodCrossCorr`,
  `InformationTheory.zmodAutoCorr`, `zmodCrossCorr_of_nonneg_fin`, `zmodCrossCorr_of_neg_fin`
* Section II-A, Definition 1 (`\label{def:CZCP}`, Eq. (2) `\label{cross:z:com:conditions}`) ->
  `InformationTheory.IsCrossZComplementaryPair`, `isCrossZComplementaryPair_psiQ_iff`,
  `isCrossZComplementaryPair_psiQ_iff_nat`
* Section II-A, Definition 2 (lines 158–161) -> `zczMax`, `czcRatio`, `czcRatio_le_one`
* Section II-A, Definition 3 (`\label{definition:perfect:CZCP}`, lines 162–165) -> `IsPerfectCZCP`,
  `czcRatio_eq_one_of_isPerfectCZCP`
* Section II-B, Eq. (3) (`\label{notation:rho:ACCF}`, lines 168–178) -> `GBF`, `binVec`, `gbfSeq`,
  `psiQ`, `psiQ_gbfSeq_eq_gbfPhaseSeq`, `zmodCrossCorr_gbfSeq_eq_aperiodicCrossCorr`,
  `truncateSeq`, `gbfTruncSeq`, `truncateSeq_exampleSeq10`
* Section II-B Lemma 1 (`\label{Huang:Lemma:CZCP}`, Eq. (4) `\label{Huang:equ:CZCP}`) and
  Section III-A Algorithm 1 -> `Bipartition`, `IsPrefixPerm`, `huangQuad`,
  `huangQuadMod`, `huangGBF`, `huangCompanionGBF`, `rczcpModulus`, `rczcpF`, `rczcpG`,
  `rczcpTruncLen`, `rczcpSeqLen`, `rczcpZCZWidth`
-/

public section

namespace Papers.arxiv_2308_06687

open PaperLib.InformationTheory

/-! ## Section II-A: Phase Modulation, Correlation Bridges, CZCPs, and Perfect CZCPs -/

/-- Complex phase modulation $\psi_q(\mathbf{x}) = [\omega_q^{x_0}, \dots, \omega_q^{x_{N-1}}]$ of a
$q$-ary sequence $\mathbf{x} \in \mathbb{Z}_q^N$ (Section II-B, lines 171–175), defined via
`InformationTheory.rootOfUnity`. -/
noncomputable def psiQ {q N : ℕ} (hq : 0 < q) (x : Fin N → ZMod q) : Fin N → ℂ :=
  fun k ↦ rootOfUnity q hq (x k)

/-- Definitional expansion of `psiQ`. -/
theorem psiQ_def {q N : ℕ} (hq : 0 < q) (x : Fin N → ZMod q) :
    psiQ hq x = fun k ↦ rootOfUnity q hq (x k) := by rfl

/-- Evaluation of `psiQ` at index `k`. -/
@[simp, grind =]
theorem psiQ_apply {q N : ℕ} (hq : 0 < q) (x : Fin N → ZMod q) (k : Fin N) :
    psiQ hq x k = rootOfUnity q hq (x k) := by rfl

/-- Unimodularity of `psiQ`: every entry has modulus $1$. -/
theorem norm_psiQ {q N : ℕ} (hq : 0 < q) (x : Fin N → ZMod q) (k : Fin N) :
    ‖psiQ hq x k‖ = 1 :=
  norm_rootOfUnity hq (x k)

/-- Explicit `Fin (N - τ)` sum formula for `InformationTheory.zmodCrossCorr` at a non-negative
time-shift $0 \le \tau < N$, matching the first branch of Eq. (1). -/
theorem zmodCrossCorr_of_nonneg_fin {q N : ℕ} (hq : 0 < q) (x y : Fin N → ZMod q)
    {τ : ℕ} (hτ : τ < N) :
    zmodCrossCorr hq x y (τ : ℤ) =
      ∑ k : Fin (N - τ), rootOfUnity q hq (x ⟨k.val, by omega⟩ - y ⟨k.val + τ, by omega⟩) := by
  rw [zmodCrossCorr_of_nonneg hq x y (Int.natCast_nonneg τ)]
  simp only [Int.natAbs_natCast]
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N ↦ i.val + τ < N) Finset.univ)]
  · refine Finset.sum_nbij'
      (fun i : Fin N ↦ (⟨i.val % (N - τ), Nat.mod_lt _ (by omega)⟩ : Fin (N - τ)))
      (fun k : Fin (N - τ) ↦ (⟨k.val, by omega⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := k.isLt; omega⟩)
      (fun i hi ↦ Fin.ext (Nat.mod_eq_of_lt (by have := (Finset.mem_filter.mp hi).2; omega)))
      (fun k _ ↦ Fin.ext (Nat.mod_eq_of_lt k.isLt)) ?_
    intro i hi
    have hi' : i.val + τ < N := (Finset.mem_filter.mp hi).2
    have hmod : i.val % (N - τ) = i.val := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_left hi']
    congr 3 <;> apply Fin.ext <;> dsimp <;> omega
  · intro i _ hi
    have hnot : ¬ i.val + τ < N := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact dite_eq_right hnot

/-- Explicit `Fin (N - τ)` sum formula for `InformationTheory.zmodCrossCorr` at a negative
time-shift $-(N - 1) \le -\tau < 0$, matching the second branch of Eq. (1). -/
theorem zmodCrossCorr_of_neg_fin {q N : ℕ} (hq : 0 < q) (x y : Fin N → ZMod q)
    {τ : ℕ} (hτ0 : 0 < τ) (hτ : τ < N) :
    zmodCrossCorr hq x y (-(τ : ℤ)) =
      ∑ k : Fin (N - τ), rootOfUnity q hq (x ⟨k.val + τ, by omega⟩ - y ⟨k.val, by omega⟩) := by
  rw [zmodCrossCorr_of_neg hq x y (by omega)]
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N ↦ i.val + τ < N) Finset.univ)]
  · refine Finset.sum_nbij'
      (fun i : Fin N ↦ (⟨i.val % (N - τ), Nat.mod_lt _ (by omega)⟩ : Fin (N - τ)))
      (fun k : Fin (N - τ) ↦ (⟨k.val, by omega⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := k.isLt; omega⟩)
      (fun i hi ↦ Fin.ext (Nat.mod_eq_of_lt (by have := (Finset.mem_filter.mp hi).2; omega)))
      (fun k _ ↦ Fin.ext (Nat.mod_eq_of_lt k.isLt)) ?_
    intro i hi
    have hi' : i.val + τ < N := (Finset.mem_filter.mp hi).2
    have hmod : i.val % (N - τ) = i.val := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_left hi']
    congr 3 <;> apply Fin.ext <;> dsimp <;> omega
  · intro i _ hi
    have hnot : ¬ i.val + τ < N := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact dite_eq_right hnot

/-- At zero shift, `InformationTheory.zmodAutoCorr` equals the sequence length $N$. -/
theorem zmodAutoCorr_zero {q N : ℕ} (hq : 0 < q) (x : Fin N → ZMod q) :
    zmodAutoCorr hq x 0 = (N : ℂ) := by
  rw [zmodAutoCorr_eq_aperiodicAutoCorr, neg_zero]
  exact aperiodicAutoCorr_zero_of_norm_eq_one fun i ↦ norm_rootOfUnity hq (x i)

/-- Conjugate reflection symmetry of `InformationTheory.zmodAutoCorr`. -/
theorem zmodAutoCorr_neg {q N : ℕ} (hq : 0 < q) (x : Fin N → ZMod q) (τ : ℤ) :
    zmodAutoCorr hq x (-τ) = star (zmodAutoCorr hq x τ) := by
  rw [zmodAutoCorr_def, zmodAutoCorr_def]
  exact zmodCrossCorr_neg hq x x τ

/-- Definition 1 (`\label{def:CZCP}`, Eq. (2) `\label{cross:z:com:conditions}`): the canonical
carrier `InformationTheory.IsCrossZComplementaryPair` applied to modulated $q$-ary sequences
$(\psi_q(\mathbf{x}), \psi_q(\mathbf{y}))$ is equivalent to conditions $C_1$ and $C_2$ in terms
of `zmodAutoCorr` and `zmodCrossCorr`. -/
theorem isCrossZComplementaryPair_psiQ_iff {q N Z : ℕ} (hq : 0 < q) (x y : Fin N → ZMod q) :
    IsCrossZComplementaryPair N Z (psiQ hq x) (psiQ hq y) ↔
      (∀ τ : ℤ, |τ| ∈ frontZCZ Z ∪ tailZCZ N Z →
        zmodAutoCorr hq x τ + zmodAutoCorr hq y τ = 0) ∧
      (∀ τ : ℤ, |τ| ∈ tailZCZ N Z →
        zmodCrossCorr hq x y τ + zmodCrossCorr hq y x τ = 0) := by
  rw [isCrossZComplementaryPair_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have hτ' : |-τ| ∈ frontZCZ Z ∪ tailZCZ N Z := by simpa [abs_neg] using hτ
      simpa only [zmodAutoCorr_eq_aperiodicAutoCorr, psiQ_def] using h1 (-τ) hτ'
    · simpa only [zmodCrossCorr_def, psiQ_def] using h2 τ hτ
  · rintro ⟨h1, h2⟩
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have hτ' : |-τ| ∈ frontZCZ Z ∪ tailZCZ N Z := by simpa [abs_neg] using hτ
      have h := h1 (-τ) hτ'
      simpa only [zmodAutoCorr_eq_aperiodicAutoCorr, neg_neg, psiQ_def] using h
    · simpa only [zmodCrossCorr_def, psiQ_def] using h2 τ hτ

/-- Positive-shift characterization of `InformationTheory.IsCrossZComplementaryPair` for modulated
$q$-ary sequences when $Z \le N$. -/
theorem isCrossZComplementaryPair_psiQ_iff_nat {q N Z : ℕ} (hq : 0 < q) (hZN : Z ≤ N)
    (x y : Fin N → ZMod q) :
    IsCrossZComplementaryPair N Z (psiQ hq x) (psiQ hq y) ↔
      (∀ τ : ℕ, (1 ≤ τ ∧ τ ≤ Z) ∨ (N - Z ≤ τ ∧ τ < N) →
        zmodAutoCorr hq x (τ : ℤ) + zmodAutoCorr hq y (τ : ℤ) = 0) ∧
      (∀ τ : ℕ, N - Z ≤ τ ∧ τ < N →
        zmodCrossCorr hq x y (τ : ℤ) + zmodCrossCorr hq y x (τ : ℤ) = 0) := by
  rw [isCrossZComplementaryPair_psiQ_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun τ hτ ↦ h1 (τ : ℤ) ?_, fun τ hτ ↦ h2 (τ : ℤ) ?_⟩
    · simp only [Finset.mem_union, mem_frontZCZ, mem_tailZCZ, Nat.abs_cast]
      rcases hτ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> [left; right] <;> omega
    · simp only [mem_tailZCZ, Nat.abs_cast]
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · intro τ hτ
      simp only [Finset.mem_union, mem_frontZCZ, mem_tailZCZ, Int.abs_eq_natAbs] at hτ
      have hnat : (1 ≤ τ.natAbs ∧ τ.natAbs ≤ Z) ∨ (N - Z ≤ τ.natAbs ∧ τ.natAbs < N) := by
        rcases hτ with ⟨a, b⟩ | ⟨a, b⟩ <;> [left; right] <;> omega
      rcases Int.natAbs_eq τ with hpos | hneg
      · rw [hpos]; exact h1 τ.natAbs hnat
      · rw [hneg, zmodAutoCorr_neg, zmodAutoCorr_neg, ← star_add, h1 τ.natAbs hnat, star_zero]
    · intro τ hτ
      simp only [mem_tailZCZ, Int.abs_eq_natAbs] at hτ
      have hnat : N - Z ≤ τ.natAbs ∧ τ.natAbs < N := by omega
      rcases Int.natAbs_eq τ with hpos | hneg
      · rw [hpos]; exact h2 τ.natAbs hnat
      · rw [hneg, zmodCrossCorr_neg, zmodCrossCorr_neg, add_comm (star _), ← star_add,
          h2 τ.natAbs hnat, star_zero]

/-- Theoretical maximum zero-correlation zone width $Z_{\max} = N / 2$ for a sequence pair of
length $N$ (Section II-A, line 161). -/
def zczMax (N : ℕ) : ℚ :=
  (N : ℚ) / 2

/-- Definitional expansion of `zczMax`. -/
@[simp, grind =]
theorem zczMax_def (N : ℕ) : zczMax N = (N : ℚ) / 2 := by rfl

/-- Definition 2 (lines 158–161): the cross $Z$-complementary ratio
$\mathrm{CZC}_{\mathrm{ratio}} = Z / Z_{\max}$. -/
def czcRatio (N Z : ℕ) : ℚ :=
  (Z : ℚ) / zczMax N

/-- Definitional expansion of `czcRatio`. -/
theorem czcRatio_def (N Z : ℕ) : czcRatio N Z = (Z : ℚ) / zczMax N := by rfl

/-- Explicit rational formula $\mathrm{CZC}_{\mathrm{ratio}} = 2Z / N$. -/
theorem czcRatio_eq (N Z : ℕ) : czcRatio N Z = (2 * (Z : ℚ)) / (N : ℚ) := by
  unfold czcRatio zczMax
  ring

/-- When $N > 0$ and $Z \le Z_{\max}$, the cross $Z$-complementary ratio satisfies
$\mathrm{CZC}_{\mathrm{ratio}} \le 1$ (Section II-A, line 161). -/
theorem czcRatio_le_one {N Z : ℕ} (hN : 0 < N) (hZ : (Z : ℚ) ≤ zczMax N) :
    czcRatio N Z ≤ 1 := by
  unfold czcRatio
  have hpos : (0 : ℚ) < zczMax N := by
    rw [zczMax_def]
    positivity
  exact (div_le_one hpos).mpr hZ

/-- Definition 3 (`\label{definition:perfect:CZCP}`, lines 162–165): an $(N, Z)$-CZCP over
$\mathbb{Z}_q$ ($q > 0$) is a perfect $(N, Z)$-CZCP if $N$ is an even positive integer and
$Z = N / 2$. -/
def IsPerfectCZCP {q N : ℕ} (hq : 0 < q) (Z : ℕ) (x y : Fin N → ZMod q) : Prop :=
  IsCrossZComplementaryPair N Z (psiQ hq x) (psiQ hq y) ∧ 0 < N ∧ Even N ∧ Z = N / 2

/-- Unfolding equivalence for `IsPerfectCZCP`. -/
@[simp, grind =]
theorem isPerfectCZCP_iff {q N Z : ℕ} {hq : 0 < q} {x y : Fin N → ZMod q} :
    IsPerfectCZCP hq Z x y ↔
      IsCrossZComplementaryPair N Z (psiQ hq x) (psiQ hq y) ∧ 0 < N ∧ Even N ∧ Z = N / 2 :=
  Iff.rfl

/-- Every perfect $(N, Z)$-CZCP achieves $\mathrm{CZC}_{\mathrm{ratio}} = 1$
(Section II-A, lines 117 and 165). -/
theorem czcRatio_eq_one_of_isPerfectCZCP {q N Z : ℕ} {hq : 0 < q} {x y : Fin N → ZMod q}
    (h : IsPerfectCZCP hq Z x y) : czcRatio N Z = 1 := by
  rcases h with ⟨_, hNpos, ⟨k, rfl⟩, rfl⟩
  have hk : 0 < k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [czcRatio_eq, hdiv]
  push_cast
  have h2k : (2 : ℚ) * (k : ℚ) = (k : ℚ) + (k : ℚ) := by ring
  rw [h2k]
  exact div_self (by positivity)

/-! ## Section II-B: Generalized Boolean Functions, Binary Expansion, and Truncation -/

/-- A generalized Boolean function (GBF) in $n$ variables over $\mathbb{Z}_q$ is a function
$f : \mathbb{Z}_2^n \to \mathbb{Z}_q$ (Section II-B, line 169). -/
abbrev GBF (n q : ℕ) : Type :=
  (Fin n → ZMod 2) → ZMod q

/-- Binary complement $\bar{u} = 1 - u$ on $\mathbb{Z}_2$ (Section II-B, line 186). -/
@[expose] def bitComp (u : ZMod 2) : ZMod 2 :=
  1 - u

/-- Definitional expansion of `bitComp`. -/
theorem bitComp_def (u : ZMod 2) : bitComp u = 1 - u := rfl

/-- Natural-number value of the binary complement $\bar{u} = 1 - u$. -/
@[simp, grind =]
theorem bitComp_val (u : ZMod 2) : (bitComp u).val = 1 - u.val := by
  fin_cases u <;> rfl

/-- The binary complement is an involution: $\bar{\bar{u}} = u$. -/
@[simp]
theorem bitComp_bitComp (u : ZMod 2) : bitComp (bitComp u) = u := by
  rw [bitComp_def, bitComp_def]
  ring

/-- Binary vector representation $\mathbf{u}_i = (u_{i,1}, \dots, u_{i,n}) \in \mathbb{Z}_2^n$ of
an index $i \in \mathbb{N}$ via `InformationTheory.littleEndianBit`, satisfying
$i = \sum_{l=1}^n u_{i,l} 2^{l-1}$ (Section II-B, lines 169–170). -/
@[expose] def binVec (n : ℕ) (i : ℕ) : Fin n → ZMod 2 :=
  fun l ↦ ((littleEndianBit n i l).val : ZMod 2)

/-- Coordinate value of `binVec`: $(u_{i,l}).\mathrm{val} = (i / 2^l) \bmod 2$. -/
@[simp, grind =]
theorem binVec_val (n i : ℕ) (l : Fin n) :
    (binVec n i l).val = (i / 2 ^ l.val) % 2 := by
  unfold binVec
  rw [← littleEndianBit_val]
  exact ZMod.val_natCast_of_lt (littleEndianBit n i l).isLt

/-- Compatibility with `InformationTheory.littleEndianBit`. -/
theorem binVec_val_eq_littleEndianBit_val (n i : ℕ) (l : Fin n) :
    (binVec n i l).val = (littleEndianBit n i l).val := by
  rw [binVec_val, littleEndianBit_val]

/-- Binary expansion identity $i = \sum_{l=0}^{n-1} u_{i,l} 2^l$ for $0 \le i < 2^n$
(Section II-B, line 170), derived from `InformationTheory.sum_pow_mul_littleEndianBit`. -/
theorem sum_binVec_mul_two_pow (n : ℕ) {i : ℕ} (hi : i < 2 ^ n) :
    (∑ l : Fin n, (binVec n i l).val * 2 ^ l.val) = i := by
  have h := sum_pow_mul_littleEndianBit n ⟨i, hi⟩
  simpa [binVec_val_eq_littleEndianBit_val, mul_comm] using h

/-- The binary vector map `binVec n` is injective on $\{0, 1, \dots, 2^n - 1\}$. -/
theorem binVec_injOn (n : ℕ) : Set.InjOn (binVec n) (Set.Iio (2 ^ n)) := by
  intro i hi j hj hij
  have h := eq_of_littleEndianBit_eq (m := n) (r := ⟨i, hi⟩) (s := ⟨j, hj⟩) fun l ↦ by
    apply Fin.ext
    simpa only [binVec_val_eq_littleEndianBit_val] using congrArg (fun v ↦ (v l).val) hij
  exact congrArg Fin.val h

/-- Complementing the index $i \mapsto 2^n - 1 - i$ (for $i < 2^n$) complements every coordinate of
its binary vector representation: $\mathbf{u}_{2^n - 1 - i} = \overline{\mathbf{u}_i}$. -/
theorem binVec_sub_one_comp (n : ℕ) {i : ℕ} (hi : i < 2 ^ n) (l : Fin n) :
    binVec n (2 ^ n - 1 - i) l = bitComp (binVec n i l) := by
  apply ZMod.val_injective
  rw [binVec_val, bitComp_val, binVec_val]
  set A := 2 ^ l.val
  set B := 2 ^ (n - l.val)
  have hA : 0 < A := by positivity
  have hBA : 2 ^ n = B * A := by
    dsimp [A, B]
    rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt l.isLt)]
  have hdiv_lt : i / A < B := by
    rw [Nat.div_lt_iff_lt_mul hA, ← hBA]
    exact hi
  have hdiv_eq : (2 ^ n - 1 - i) / A = B - 1 - i / A := by
    have hmod : i % A < A := Nat.mod_lt i hA
    have hi_eq : (i / A) * A + i % A = i := Nat.div_add_mod' i A
    have hmul : (B - 1 - i / A) * A = B * A - A - (i / A) * A := by
      rw [Nat.sub_mul, Nat.sub_mul, one_mul]
    have hle1 : A ≤ B * A := Nat.le_mul_of_pos_left A (by positivity)
    have hle2 : (i / A) * A ≤ B * A - A := by
      have : (i / A + 1) * A ≤ B * A := Nat.mul_le_mul_right A hdiv_lt
      rw [Nat.add_mul, one_mul] at this
      omega
    have hrew : 2 ^ n - 1 - i = (A - 1 - i % A) + (B - 1 - i / A) * A := by omega
    rw [hrew, Nat.add_mul_div_right _ _ hA,
      Nat.div_eq_of_lt (by omega : A - 1 - i % A < A), zero_add]
  have hBeven : ∃ K, B = 2 * K := by
    dsimp [B]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n - l.val ≠ 0) with ⟨k, hk⟩
    exact ⟨2 ^ k, by rw [hk, Nat.pow_succ']⟩
  rcases hBeven with ⟨K, hK⟩
  rw [hdiv_eq]
  omega

/-- The length-$2^n$ $q$-ary sequence $\mathbf{f} = [f_0, f_1, \dots, f_{2^n-1}]$ associated with a
generalized Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_q$, where $f_i = f(\mathbf{u}_i)$
(Section II-B, lines 170–171). -/
@[expose] def gbfSeq {n q : ℕ} (f : GBF n q) : Fin (2 ^ n) → ZMod q :=
  fun i ↦ f (binVec n i.val)

/-- Evaluation of `gbfSeq` at index $i$. -/
@[simp, grind =]
theorem gbfSeq_apply {n q : ℕ} (f : GBF n q) (i : Fin (2 ^ n)) :
    gbfSeq f i = f (binVec n i.val) := rfl

/-- Agreement between `psiQ hq (gbfSeq f)` and the canonical carrier
`InformationTheory.gbfPhaseSeq`. -/
theorem psiQ_gbfSeq_eq_gbfPhaseSeq {n q : ℕ} (hq : 0 < q) (f : GBF n q) :
    psiQ hq (gbfSeq f) =
      gbfPhaseSeq q n (2 ^ n) hq (fun v ↦ f (fun l ↦ ((v l).val : ZMod 2))) := by
  rw [psiQ_def, gbfPhaseSeq_def]
  rfl

/-- Equation (3) (`\label{notation:rho:ACCF}`, lines 172–175): the $q$-ary ACCF
$\rho^{(q)}_{f,g}(\tau)$ coincides with the complex aperiodic cross-correlation of the modulated
sequences $(\psi_q(\mathbf{f}), \psi_q(\mathbf{g}))$. -/
theorem zmodCrossCorr_gbfSeq_eq_aperiodicCrossCorr {n q : ℕ} (hq : 0 < q) (f g : GBF n q)
    (τ : ℤ) :
    zmodCrossCorr hq (gbfSeq f) (gbfSeq g) τ =
      aperiodicCrossCorr (psiQ hq (gbfSeq f)) (psiQ hq (gbfSeq g)) (-τ) := by
  rw [zmodCrossCorr_def]
  rfl

/-- Symmetric truncation $\mathbf{s}^{(L)}$ of a length-$M$ sequence $\mathbf{s}$, obtained by
discarding the first $L$ and the last $L$ elements to leave a sequence of length $M - 2L$
(Section II-B, line 177). -/
@[expose] def truncateSeq {α : Type*} {M : ℕ} (L : ℕ) (hL : 2 * L ≤ M) (s : Fin M → α) :
    Fin (M - 2 * L) → α :=
  fun i ↦ s ⟨i.val + L, by omega⟩

/-- Evaluation of `truncateSeq` at index $i$: $\mathbf{s}^{(L)}_i = s_{i + L}$. -/
@[simp, grind =]
theorem truncateSeq_apply {α : Type*} {M : ℕ} (L : ℕ) (hL : 2 * L ≤ M) (s : Fin M → α)
    (i : Fin (M - 2 * L)) :
    truncateSeq L hL s i = s ⟨i.val + L, by omega⟩ := rfl

/-- The truncated sequence $\mathbf{f}^{(L)}$ of length $2^n - 2L$ corresponding to a generalized
Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_q$ (Section II-B, line 177). -/
@[expose] def gbfTruncSeq {n q : ℕ} (f : GBF n q) (L : ℕ) (hL : 2 * L ≤ 2 ^ n) :
    Fin (2 ^ n - 2 * L) → ZMod q :=
  truncateSeq L hL (gbfSeq f)

/-- Evaluation of `gbfTruncSeq` at index $i$: $\mathbf{f}^{(L)}_i = f(\mathbf{u}_{i + L})$. -/
@[simp, grind =]
theorem gbfTruncSeq_apply {n q : ℕ} (f : GBF n q) (L : ℕ) (hL : 2 * L ≤ 2 ^ n)
    (i : Fin (2 ^ n - 2 * L)) :
    gbfTruncSeq f L hL i = f (binVec n (i.val + L)) := rfl

/-- The binary sequence $\mathbf{f} = (1, 1, 0, 0, 1, 1, 1, 1, 0, 1)$ of length $N = 10$ from the
worked truncation example in Section II-B (line 177). -/
def exampleSeq10 : Fin 10 → ZMod 2 :=
  ![1, 1, 0, 0, 1, 1, 1, 1, 0, 1]

/-- Verification of the Section II-B truncation example (line 177): discarding the first $L = 3$ and
last $L = 3$ entries of $\mathbf{f} = (1, 1, 0, 0, 1, 1, 1, 1, 0, 1)$ yields
$\mathbf{f}^{(3)} = (0, 1, 1, 1)$ of length $10 - 2 \cdot 3 = 4$. -/
theorem truncateSeq_exampleSeq10 :
    truncateSeq 3 (by decide) exampleSeq10 = ![0, 1, 1, 1] := by
  ext i
  fin_cases i <;> rfl

/-! ## Shared Definitions for Lemma 1 (Huang et al. 2021) and Algorithm 1 (RCZCP Construction) -/

/-- An ordered 2-block partition $P = (R_{k_1}, R_{k_2})$ of $\{1, 2, \dots, n\}$ (modeled as
`Fin n`) into two disjoint subsets covering the whole index set (Algorithm 1, Step 2, line 208). -/
@[ext]
structure Bipartition (n : ℕ) where
  /-- First subset $R_{k_1}$ of the partition of $\{1, \dots, n\}$. -/
  part1 : Finset (Fin n)
  /-- Second subset $R_{k_2}$ of the partition of $\{1, \dots, n\}$. -/
  part2 : Finset (Fin n)
  /-- The two subsets are disjoint. -/
  disjoint : Disjoint part1 part2
  /-- The union of the two subsets covers $\{1, \dots, n\}$. -/
  union_eq : part1 ∪ part2 = Finset.univ

/-- A bipartition $P = (R_{k_1}, R_{k_2})$ is proper (both blocks non-empty), as counted by the
Stirling number of the second kind $S(n; 2)$ in Section IV (line 305). -/
def Bipartition.IsProper {n : ℕ} (P : Bipartition n) : Prop :=
  P.part1.Nonempty ∧ P.part2.Nonempty

/-- Unfolding equivalence for `Bipartition.IsProper`. -/
@[simp, grind =]
theorem Bipartition.isProper_iff {n : ℕ} (P : Bipartition n) :
    P.IsProper ↔ P.part1.Nonempty ∧ P.part2.Nonempty := Iff.rfl

/-- Every index $i \in \mathrm{Fin}\ n$ belongs to `P.part2` if and only if it does not belong to
`P.part1`. -/
theorem Bipartition.mem_part2_iff {n : ℕ} (P : Bipartition n) (i : Fin n) :
    i ∈ P.part2 ↔ i ∉ P.part1 := by
  constructor
  · intro hi2 hi1
    exact Finset.disjoint_left.mp P.disjoint hi1 hi2
  · intro hi1
    have huniv : i ∈ P.part1 ∪ P.part2 := by
      rw [P.union_eq]
      exact Finset.mem_univ i
    rcases Finset.mem_union.mp huniv with h1 | h2
    · exact False.elim (hi1 h1)
    · exact h2

/-- Two bipartitions $P, P'$ of $\mathrm{Fin}\ n$ are equal if their first blocks coincide. -/
theorem Bipartition.ext_part1 {n : ℕ} {P P' : Bipartition n} (h : P.part1 = P'.part1) :
    P = P' := by
  ext i
  · rw [h]
  · rw [P.mem_part2_iff, P'.mem_part2_iff, h]

/-- Prefix-invariance condition on a permutation $\pi$ of $\{1, \dots, m\}$ (modeled as `Fin m`):
$\{\pi(1), \dots, \pi(\nu)\} = \{1, \dots, \nu\}$ or $\nu = 0$ (Lemma 1, line 186; Algorithm 1,
Step 6, line 220). -/
def IsPrefixPerm {m : ℕ} (ν : ℕ) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin m, i.val < ν → (π i).val < ν

/-- Unfolding equivalence for `IsPrefixPerm`. -/
theorem isPrefixPerm_iff {m : ℕ} (ν : ℕ) (π : Equiv.Perm (Fin m)) :
    IsPrefixPerm ν π ↔ ∀ i : Fin m, i.val < ν → (π i).val < ν := Iff.rfl

/-- Every permutation vacuously satisfies the prefix condition for $\nu = 0$. -/
@[simp]
theorem isPrefixPerm_zero {m : ℕ} (π : Equiv.Perm (Fin m)) : IsPrefixPerm 0 π := by
  intro i hi
  omega

/-- Set-image equivalence for `IsPrefixPerm`: `IsPrefixPerm ν π` holds if and only if
$\pi(\{i \in \mathrm{Fin}\,m : i < \nu\}) = \{i \in \mathrm{Fin}\,m : i < \nu\}$. -/
theorem isPrefixPerm_iff_image_eq {m : ℕ} (ν : ℕ) (π : Equiv.Perm (Fin m)) :
    IsPrefixPerm ν π ↔
      Finset.image π (Finset.univ.filter fun i : Fin m ↦ i.val < ν) =
        Finset.univ.filter fun i : Fin m ↦ i.val < ν := by
  set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < ν
  constructor
  · intro hπ
    have hsub : S.image π ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hπ i hi
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective S π.injective])
  · intro heq i hi
    have hmem : π i ∈ S := by
      rw [← heq]
      exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact (Finset.mem_filter.mp hmem).2

/-- If $\pi$ preserves the prefix $\{0, \dots, \nu - 1\}$, then $\pi$ maps indices $\ge \nu$ to
indices $\ge \nu$. -/
theorem le_apply_of_isPrefixPerm {m ν : ℕ} {π : Equiv.Perm (Fin m)} (hπ : IsPrefixPerm ν π)
    {j : Fin m} (hj : ν ≤ j.val) : ν ≤ (π j).val := by
  by_contra hlt
  have heq := (isPrefixPerm_iff_image_eq ν π).mp hπ
  have hmem : π j ∈ Finset.image π (Finset.univ.filter fun i : Fin m ↦ i.val < ν) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hij⟩
  have hij' : i = j := π.injective hij
  subst hij'
  have := (Finset.mem_filter.mp hi).2
  omega

/-- Embedding of an index $k \in \mathrm{Fin}\ (n - 2)$ into $\mathrm{Fin}\ n$. -/
@[expose] def embedIdx {n : ℕ} (k : Fin (n - 2)) : Fin n :=
  ⟨k.val, by omega⟩

/-- Value of `embedIdx`. -/
@[simp, grind =]
theorem embedIdx_val {n : ℕ} (k : Fin (n - 2)) : (embedIdx k).val = k.val := rfl

/-- The quadratic Boolean core of Huang et al.'s construction (Eq. (4) `\label{Huang:equ:CZCP}` and
Algorithm 1, Step 3):
$$\bar{x}_n \sum_{k=1}^{n-3} \bar{x}_{\pi(k)}\bar{x}_{\pi(k+1)}
  + x_n \sum_{k=1}^{n-3} x_{\pi(k)}x_{\pi(k+1)} + x_n x_{\pi(1)}$$
evaluated in $\mathbb{Z}_2$ in 0-indexed coordinates `Fin n`. -/
@[expose] def huangQuad {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  bitComp (x ⟨n - 1, by omega⟩) *
      (∑ i : Fin (n - 3),
        bitComp (x (embedIdx (π ⟨i.val, by omega⟩))) *
          bitComp (x (embedIdx (π ⟨i.val + 1, by omega⟩)))) +
    x ⟨n - 1, by omega⟩ *
      (∑ i : Fin (n - 3),
        x (embedIdx (π ⟨i.val, by omega⟩)) *
          x (embedIdx (π ⟨i.val + 1, by omega⟩))) +
    x ⟨n - 1, by omega⟩ * x (embedIdx (π ⟨0, by omega⟩))

/-- Definitional expansion of `huangQuad`. -/
theorem huangQuad_def {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2))) (x : Fin n → ZMod 2) :
    huangQuad hn π x =
      bitComp (x ⟨n - 1, by omega⟩) *
          (∑ i : Fin (n - 3),
            bitComp (x (embedIdx (π ⟨i.val, by omega⟩))) *
              bitComp (x (embedIdx (π ⟨i.val + 1, by omega⟩)))) +
        x ⟨n - 1, by omega⟩ *
          (∑ i : Fin (n - 3),
            x (embedIdx (π ⟨i.val, by omega⟩)) * x (embedIdx (π ⟨i.val + 1, by omega⟩))) +
        x ⟨n - 1, by omega⟩ * x (embedIdx (π ⟨0, by omega⟩)) := rfl

/-- The quadratic core of Algorithm 1, Step 3 evaluated directly in $\mathbb{Z}_q$. -/
@[expose] def huangQuadMod {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) : ZMod q :=
  ((bitComp (x ⟨n - 1, by omega⟩)).val : ZMod q) *
      (∑ i : Fin (n - 3),
        ((bitComp (x (embedIdx (π ⟨i.val, by omega⟩)))).val : ZMod q) *
          ((bitComp (x (embedIdx (π ⟨i.val + 1, by omega⟩)))).val : ZMod q)) +
    ((x ⟨n - 1, by omega⟩).val : ZMod q) *
      (∑ i : Fin (n - 3),
        ((x (embedIdx (π ⟨i.val, by omega⟩))).val : ZMod q) *
          ((x (embedIdx (π ⟨i.val + 1, by omega⟩))).val : ZMod q)) +
    ((x ⟨n - 1, by omega⟩).val : ZMod q) * ((x (embedIdx (π ⟨0, by omega⟩))).val : ZMod q)

/-- Definitional expansion of `huangQuadMod`. -/
theorem huangQuadMod_def {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) :
    huangQuadMod (q := q) hn π x =
      ((bitComp (x ⟨n - 1, by omega⟩)).val : ZMod q) *
          (∑ i : Fin (n - 3),
            ((bitComp (x (embedIdx (π ⟨i.val, by omega⟩)))).val : ZMod q) *
              ((bitComp (x (embedIdx (π ⟨i.val + 1, by omega⟩)))).val : ZMod q)) +
        ((x ⟨n - 1, by omega⟩).val : ZMod q) *
          (∑ i : Fin (n - 3),
            ((x (embedIdx (π ⟨i.val, by omega⟩))).val : ZMod q) *
              ((x (embedIdx (π ⟨i.val + 1, by omega⟩))).val : ZMod q)) +
        ((x ⟨n - 1, by omega⟩).val : ZMod q) * ((x (embedIdx (π ⟨0, by omega⟩))).val : ZMod q) :=
  rfl

private def huangQuadNat {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) : ℕ :=
  (bitComp (x ⟨n - 1, by omega⟩)).val *
      (∑ i : Fin (n - 3),
        (bitComp (x (embedIdx (π ⟨i.val, by omega⟩)))).val *
          (bitComp (x (embedIdx (π ⟨i.val + 1, by omega⟩)))).val) +
    (x ⟨n - 1, by omega⟩).val *
      (∑ i : Fin (n - 3),
        (x (embedIdx (π ⟨i.val, by omega⟩))).val *
          (x (embedIdx (π ⟨i.val + 1, by omega⟩))).val) +
    (x ⟨n - 1, by omega⟩).val * (x (embedIdx (π ⟨0, by omega⟩))).val

private theorem huangQuadMod_eq_natCast {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) :
    huangQuadMod (q := q) hn π x = (huangQuadNat hn π x : ZMod q) := by
  unfold huangQuadMod huangQuadNat
  push_cast
  rfl

private theorem huangQuad_eq_natCast {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) :
    huangQuad hn π x = (huangQuadNat hn π x : ZMod 2) := by
  unfold huangQuad huangQuadNat
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- At $q = 2$, `huangQuadMod` coincides identically with `huangQuad`. -/
@[simp]
theorem huangQuadMod_two_eq {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (x : Fin n → ZMod 2) :
    huangQuadMod (q := 2) hn π x = huangQuad hn π x := by
  rw [huangQuadMod_eq_natCast, huangQuad_eq_natCast]

/-- For an even integer $q$, $2 \cdot (q / 2) = 0$ in $\mathbb{Z}_q$. -/
theorem two_mul_half_natCast_eq_zero {q : ℕ} (heven : Even q) :
    (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0 := by
  rcases heven with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  have h2k : (2 : ZMod (k + k)) * (k : ZMod (k + k)) = ((k + k : ℕ) : ZMod (k + k)) := by
    push_cast; ring
  rw [h2k, ZMod.natCast_self]

/-- For any even modulus $q$, scaling `huangQuadMod` by $q / 2$ depends only on its parity
`huangQuad`. -/
theorem half_mul_huangQuadMod_eq {n q : ℕ} (hn : 4 ≤ n) (heven : Even q)
    (π : Equiv.Perm (Fin (n - 2))) (x : Fin n → ZMod 2) :
    ((q / 2 : ℕ) : ZMod q) * huangQuadMod (q := q) hn π x =
      ((q / 2 : ℕ) : ZMod q) * ((huangQuad hn π x).val : ZMod q) := by
  rw [huangQuadMod_eq_natCast, huangQuad_eq_natCast, ZMod.val_natCast]
  set m := huangQuadNat hn π x
  have hdm : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  conv_lhs => rw [hdm]
  push_cast
  have h2 : (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0 := two_mul_half_natCast_eq_zero heven
  calc ((q / 2 : ℕ) : ZMod q) * (2 * ((m / 2 : ℕ) : ZMod q) + ((m % 2 : ℕ) : ZMod q))
    _ = ((2 : ZMod q) * ((q / 2 : ℕ) : ZMod q)) * ((m / 2 : ℕ) : ZMod q) +
          ((q / 2 : ℕ) : ZMod q) * ((m % 2 : ℕ) : ZMod q) := by ring
    _ = ((q / 2 : ℕ) : ZMod q) * ((m % 2 : ℕ) : ZMod q) := by rw [h2, zero_mul, zero_add]

/-- The generalized Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_q$ of Eq. (4) and
Algorithm 1, Step 3 (lines 210–213):
$$f(x) = Q_\pi(x) + \sum_{i=1}^{n-1} c_i x_i + c_0.$$ -/
@[expose] def huangGBF {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (x : Fin n → ZMod 2) : ZMod q :=
  huangQuadMod hn π x +
    (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) + c₀

/-- Definitional expansion of `huangGBF`. -/
theorem huangGBF_def {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (x : Fin n → ZMod 2) :
    huangGBF hn π c c₀ x =
      huangQuadMod hn π x +
        (∑ i : Fin (n - 1), c i * ((x ⟨i.val, by omega⟩).val : ZMod q)) + c₀ := rfl

/-- The companion generalized Boolean function $g = f + x_n : \mathbb{Z}_2^n \to \mathbb{Z}_q$ of
Lemma 1 (line 186) and Algorithm 1, Step 4 (line 214). -/
@[expose] def huangCompanionGBF {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (x : Fin n → ZMod 2) : ZMod q :=
  huangGBF hn π c c₀ x + ((x ⟨n - 1, by omega⟩).val : ZMod q)

/-- Definitional expansion of `huangCompanionGBF`. -/
theorem huangCompanionGBF_def {n q : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q) (x : Fin n → ZMod 2) :
    huangCompanionGBF hn π c c₀ x =
      huangGBF hn π c c₀ x + ((x ⟨n - 1, by omega⟩).val : ZMod q) := rfl

/-- The alphabet modulus $q = \mathrm{lcm}(2, k_1, k_2)$ of Algorithm 1, Step 2 (line 208). -/
@[expose] def rczcpModulus (k₁ k₂ : ℕ) : ℕ :=
  Nat.lcm 2 (Nat.lcm k₁ k₂)

/-- Definitional expansion of `rczcpModulus`. -/
@[simp, grind =]
theorem rczcpModulus_def (k₁ k₂ : ℕ) :
    rczcpModulus k₁ k₂ = Nat.lcm 2 (Nat.lcm k₁ k₂) := rfl

/-- For $k_1, k_2 > 0$, the Algorithm 1 modulus $q = \mathrm{lcm}(2, k_1, k_2)$ is positive. -/
theorem rczcpModulus_pos {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < rczcpModulus k₁ k₂ := by
  rw [rczcpModulus_def]
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide)
    (Nat.lcm_ne_zero (Nat.ne_of_gt hk₁) (Nat.ne_of_gt hk₂)))

/-- The Algorithm 1 modulus $q = \mathrm{lcm}(2, k_1, k_2)$ is always even. -/
theorem even_rczcpModulus (k₁ k₂ : ℕ) : Even (rczcpModulus k₁ k₂) := by
  rw [rczcpModulus_def, even_iff_two_dvd]
  exact Nat.dvd_lcm_left 2 (Nat.lcm k₁ k₂)

/-- The first root order $k_1$ divides $q = \mathrm{lcm}(2, k_1, k_2)$. -/
theorem dvd_rczcpModulus_left (k₁ k₂ : ℕ) : k₁ ∣ rczcpModulus k₁ k₂ := by
  rw [rczcpModulus_def]
  exact dvd_trans (Nat.dvd_lcm_left k₁ k₂) (Nat.dvd_lcm_right 2 (Nat.lcm k₁ k₂))

/-- The second root order $k_2$ divides $q = \mathrm{lcm}(2, k_1, k_2)$. -/
theorem dvd_rczcpModulus_right (k₁ k₂ : ℕ) : k₂ ∣ rczcpModulus k₁ k₂ := by
  rw [rczcpModulus_def]
  exact dvd_trans (Nat.dvd_lcm_right k₁ k₂) (Nat.dvd_lcm_right 2 (Nat.lcm k₁ k₂))

/-- The first constructed $q$-ary GBF $f_P : \mathbb{Z}_2^n \to \mathbb{Z}_q$ of Algorithm 1,
Step 5 (line 217) and Appendix Eq. (17):
$$f_P(x) = \frac{q}{2} f(x) + \frac{q}{k_1} \sum_{i \in R_{k_1}} x_i
  + \frac{q}{k_2} \sum_{j \in R_{k_2}} x_j.$$ -/
@[expose] def rczcpF {n q : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (x : Fin n → ZMod 2) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) * huangGBF hn π c c₀ x +
    ((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
    ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q))

/-- Definitional expansion of `rczcpF`. -/
theorem rczcpF_def {n q : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (x : Fin n → ZMod 2) :
    rczcpF hn k₁ k₂ P π c c₀ x =
      ((q / 2 : ℕ) : ZMod q) * huangGBF hn π c c₀ x +
        ((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
        ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q)) := rfl

/-- The second constructed $q$-ary GBF $g_P : \mathbb{Z}_2^n \to \mathbb{Z}_q$ of Algorithm 1,
Step 5 (line 218) and Appendix Eq. (18):
$$g_P(x) = \frac{q}{2} g(x) + \frac{q}{k_1} \sum_{i \in R_{k_1}} x_i
  + \frac{q}{k_2} \sum_{j \in R_{k_2}} x_j.$$ -/
@[expose] def rczcpG {n q : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (x : Fin n → ZMod 2) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) * huangCompanionGBF hn π c c₀ x +
    ((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
    ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q))

/-- Definitional expansion of `rczcpG`. -/
theorem rczcpG_def {n q : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (x : Fin n → ZMod 2) :
    rczcpG hn k₁ k₂ P π c c₀ x =
      ((q / 2 : ℕ) : ZMod q) * huangCompanionGBF hn π c c₀ x +
        ((q / k₁ : ℕ) : ZMod q) * (∑ i ∈ P.part1, ((x i).val : ZMod q)) +
        ((q / k₂ : ℕ) : ZMod q) * (∑ j ∈ P.part2, ((x j).val : ZMod q)) := rfl

/-- The companion RCZCP GBF $g_P$ differs from $f_P$ by $\frac{q}{2} x_n$. -/
theorem rczcpG_eq_rczcpF_add {n q : ℕ} (hn : 4 ≤ n) (k₁ k₂ : ℕ) (P : Bipartition n)
    (π : Equiv.Perm (Fin (n - 2))) (c : Fin (n - 1) → ZMod q) (c₀ : ZMod q)
    (x : Fin n → ZMod 2) :
    rczcpG hn k₁ k₂ P π c c₀ x =
      rczcpF hn k₁ k₂ P π c c₀ x +
        ((q / 2 : ℕ) : ZMod q) * ((x ⟨n - 1, by omega⟩).val : ZMod q) := by
  rw [rczcpG_def, rczcpF_def, huangCompanionGBF_def]
  ring

/-- The truncation parameter $L = 2^{n-2} - 2^\nu$ of Lemma 1 (line 186) and Algorithm 1
(lines 204, 220). -/
@[expose] def rczcpTruncLen (n ν : ℕ) : ℕ :=
  2 ^ (n - 2) - 2 ^ ν

/-- Definitional expansion of `rczcpTruncLen`. -/
@[simp, grind =]
theorem rczcpTruncLen_def (n ν : ℕ) : rczcpTruncLen n ν = 2 ^ (n - 2) - 2 ^ ν := rfl

/-- The truncated sequence length $N = 2^{n-1} + 2^{\nu+1}$ of Lemma 1 (line 186) and Algorithm 1,
Step 7 (line 221). -/
@[expose] def rczcpSeqLen (n ν : ℕ) : ℕ :=
  2 ^ (n - 1) + 2 ^ (ν + 1)

/-- Definitional expansion of `rczcpSeqLen`. -/
@[simp, grind =]
theorem rczcpSeqLen_def (n ν : ℕ) : rczcpSeqLen n ν = 2 ^ (n - 1) + 2 ^ (ν + 1) := rfl

/-- For $n \ge 4$ and $\nu \le n - 3$, the symmetric truncation amount $2L$ does not exceed
$2^n$. -/
theorem two_mul_rczcpTruncLen_le {n ν : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3) :
    2 * rczcpTruncLen n ν ≤ 2 ^ n := by
  rw [rczcpTruncLen_def]
  have h1 : 2 ^ ν ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_add]
    ring
  rw [h2]
  generalize 2 ^ (n - 2) = X at h1 ⊢
  generalize 2 ^ ν = Y at h1 ⊢
  omega

/-- Discarding the first and last $L = 2^{n-2} - 2^\nu$ entries from a sequence of length $2^n$
leaves a sequence of length $N = 2^n - 2L = 2^{n-1} + 2^{\nu+1}$. -/
theorem two_pow_sub_two_mul_rczcpTruncLen {n ν : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3) :
    2 ^ n - 2 * rczcpTruncLen n ν = rczcpSeqLen n ν := by
  rw [rczcpTruncLen_def, rczcpSeqLen_def]
  have h1 : 2 ^ ν ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_add]
    ring
  have h3 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    ring
  have h4 : 2 ^ (ν + 1) = 2 * 2 ^ ν := by rw [Nat.pow_succ]; ring
  rw [h2, h3, h4]
  generalize 2 ^ (n - 2) = X at h1 ⊢
  generalize 2 ^ ν = Y at h1 ⊢
  omega

/-- The achievable ZCZ width $Z = 2^{\pi(\nu+1)-1} + 2^\nu - 1$ (written in 0-indexed coordinates
where `(π ⟨ν, _⟩).val` corresponds to $\pi(\nu+1) - 1$) of Lemma 1 (line 186) and Algorithm 1,
Step 7 (line 221). -/
@[expose] def rczcpZCZWidth {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) : ℕ :=
  2 ^ (π ⟨ν, by omega⟩).val + 2 ^ ν - 1

/-- Definitional expansion of `rczcpZCZWidth`. -/
@[simp, grind =]
theorem rczcpZCZWidth_def {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) :
    rczcpZCZWidth hn ν hν π = 2 ^ (π ⟨ν, by omega⟩).val + 2 ^ ν - 1 := rfl

/-- For any $\nu \le n - 3$ and $\pi \in S_{n-2}$, the ZCZ width satisfies
$Z \le 2^{n-3} + 2^\nu - 1$. -/
theorem rczcpZCZWidth_le_two_pow_add {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) :
    rczcpZCZWidth hn ν hν π ≤ 2 ^ (n - 3) + 2 ^ ν - 1 := by
  rw [rczcpZCZWidth_def]
  have hlt : (π ⟨ν, by omega⟩).val ≤ n - 3 := by have := (π ⟨ν, by omega⟩).isLt; omega
  have hpow : 2 ^ (π ⟨ν, by omega⟩).val ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by decide) hlt
  omega

/-- The ZCZ width $Z = 2^{\pi(\nu+1)-1} + 2^\nu - 1$ is strictly bounded by $2^{n-2}$. -/
theorem rczcpZCZWidth_lt_two_pow {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) :
    rczcpZCZWidth hn ν hν π < 2 ^ (n - 2) := by
  have h1 := rczcpZCZWidth_le_two_pow_add hn ν hν π
  have h2 : 2 ^ ν ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by decide) hν
  have h3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have h : n - 2 = (n - 3) + 1 := by omega
    conv_lhs => rw [h, Nat.pow_succ]
    ring
  have h4 : 0 < 2 ^ (n - 3) := by positivity
  omega

/-- The ZCZ width $Z$ is strictly bounded by the truncated sequence length $2^n - 2L$. -/
theorem rczcpZCZWidth_lt_trunc_len {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) :
    rczcpZCZWidth hn ν hν π < 2 ^ n - 2 * rczcpTruncLen n ν := by
  rw [two_pow_sub_two_mul_rczcpTruncLen hn hν, rczcpSeqLen_def]
  calc rczcpZCZWidth hn ν hν π
    _ < 2 ^ (n - 2) := rczcpZCZWidth_lt_two_pow hn ν hν π
    _ < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ 2 ^ (n - 1) + 2 ^ (ν + 1) := Nat.le_add_right _ _

/-- General $q$-ary GBF $f_{d,d_0} : \mathbb{Z}_2^n \to \mathbb{Z}_q$ combining the scaled Huang
quadratic core $\frac{q}{2} Q_\pi(x)$ with an arbitrary $\mathbb{Z}_q$-linear phase
$\sum_{i=0}^{n-1} d_i x_i + d_0$. -/
def genRCZCPF {n : ℕ} (hn : 4 ≤ n) (q : ℕ) (π : Equiv.Perm (Fin (n - 2)))
    (d : Fin n → ZMod q) (d₀ : ZMod q) (x : Fin n → ZMod 2) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) * ((huangQuad hn π x).val : ZMod q) +
    (∑ i : Fin n, d i * ((x i).val : ZMod q)) + d₀

/-- Evaluation of `genRCZCPF`. -/
@[simp, grind =]
theorem genRCZCPF_apply {n : ℕ} (hn : 4 ≤ n) (q : ℕ) (π : Equiv.Perm (Fin (n - 2)))
    (d : Fin n → ZMod q) (d₀ : ZMod q) (x : Fin n → ZMod 2) :
    genRCZCPF hn q π d d₀ x =
      ((q / 2 : ℕ) : ZMod q) * ((huangQuad hn π x).val : ZMod q) +
        (∑ i : Fin n, d i * ((x i).val : ZMod q)) + d₀ := by rfl

/-- Companion general $q$-ary GBF $g_{d,d_0}(x) = f_{d,d_0}(x) + \frac{q}{2} x_{n-1}$. -/
def genRCZCPG {n : ℕ} (hn : 4 ≤ n) (q : ℕ) (π : Equiv.Perm (Fin (n - 2)))
    (d : Fin n → ZMod q) (d₀ : ZMod q) (x : Fin n → ZMod 2) : ZMod q :=
  genRCZCPF hn q π d d₀ x + ((q / 2 : ℕ) : ZMod q) * ((x ⟨n - 1, by omega⟩).val : ZMod q)

/-- Evaluation of `genRCZCPG`. -/
@[simp, grind =]
theorem genRCZCPG_apply {n : ℕ} (hn : 4 ≤ n) (q : ℕ) (π : Equiv.Perm (Fin (n - 2)))
    (d : Fin n → ZMod q) (d₀ : ZMod q) (x : Fin n → ZMod 2) :
    genRCZCPG hn q π d d₀ x =
      genRCZCPF hn q π d d₀ x +
        ((q / 2 : ℕ) : ZMod q) * ((x ⟨n - 1, by omega⟩).val : ZMod q) := by rfl

end Papers.arxiv_2308_06687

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

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.TenengoltsCode
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2307_00221.MultipleConstraints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained DNA Codes with Single-Substitution and Single-Edit Error Correction

This module formalizes the Section II-B $q$-ary Varshamov--Tenengolts recalls
(`\label{sec_pre}`, lines 135–155) and Section IV-B (`\label{subsecB}`, lines 335–382) of
`main.tex` using standard Lean axioms, backed by
`PaperLib.InformationTheory.Coding.TenengoltsCode` and
`PaperLib.InformationTheory.Coding.ProjectiveHamming`:

1. **Section II-B ($q$-ary Varshamov--Tenengolts recalls)**:
   `vtSignature`, `qaryVTSyndrome`, `qarySymbolSum`, `qaryVTCode`,
   `exists_le_mul_card_inter_qaryVTCode`, `exists_div_le_card_qaryVTCode`, and
   `isInsdelCorrecting_qaryVTCode`.
2. **Construction II (buffer extension and projective Hamming concatenation)**:
   `z1Buffer`, `z2Buffer`, `extendDNAWord`, `extendedSet`, `IsExtendedConstrainedWord`,
   `concatBlocks`, `card_projectivization_fin_eq_div`, `exists_equiv_fin_projectivization`,
   `exists_inj_into_extendedSet`, `codeCe`, `codeCe_nonempty`, Theorem 2 (`theorem2_codeCe`,
   `codeRate_codeCe_eq_mul`, `tendsto_logb_card_extendedSet_div_add_four`,
   `tendsto_codeRate_codeCe_of_card_bounds`, `two_le_card_extendedSet`,
   `exists_primePower_card_le_extendedSet`, `exists_constructionII_codeCe_galoisField`, and
   `tendsto_codeRate_codeCe_galoisField`, establishing $3$-SSA, $\ell$-run-length limit,
   GC-$\varepsilon$-global balance, minimum Hamming distance $\ge 3$, single-substitution error
   correction, cardinality $q^{t - r}$, exact code rate $\frac{t}{N}(1 - \frac{r}{t})\log_2 q$,
   and asymptotic rate $(1 - \frac{r}{t})(1 + \log_2 \rho_\ell)$ realized over binary extension
   fields $\mathrm{GF}(2^k)$), and the unified existence theorem `exists_constructionII_codeCe`.
3. **Construction III (quaternary Varshamov–Tenengolts intersection)**:
   `vtIntersectDNACode`, pigeonhole lower bounds `exists_le_mul_card_vtIntersectDNACode` and
   `exists_codeRate_le_vtIntersectDNACode`, single-edit-error correction
   `vtIntersectDNACode_single_edit_unique` and `vtIntersectDNACode_codeCe_single_edit_unique`, and
   the unified existence theorem `exists_constructionIII_vtIntersectDNACode`.

## Main declarations

* `Papers.arxiv_2307_00221.vtSignature`, `Papers.arxiv_2307_00221.qaryVTSyndrome`,
  `Papers.arxiv_2307_00221.qarySymbolSum`, `Papers.arxiv_2307_00221.qaryVTCode`,
  `Papers.arxiv_2307_00221.exists_le_mul_card_inter_qaryVTCode`,
  `Papers.arxiv_2307_00221.exists_div_le_card_qaryVTCode`,
  `Papers.arxiv_2307_00221.isInsdelCorrecting_qaryVTCode`
* `Papers.arxiv_2307_00221.z1Buffer`, `Papers.arxiv_2307_00221.z2Buffer`,
  `Papers.arxiv_2307_00221.extendDNAWord`, `Papers.arxiv_2307_00221.extendedSet`,
  `Papers.arxiv_2307_00221.IsExtendedConstrainedWord`,
  `Papers.arxiv_2307_00221.isExtendedConstrainedWord_iff`,
  `Papers.arxiv_2307_00221.isExtendedConstrainedWord_extendDNAWord`,
  `Papers.arxiv_2307_00221.isExtendedConstrainedWord_concatBlocks`
* `Papers.arxiv_2307_00221.concatBlocks`,
  `Papers.arxiv_2307_00221.card_projectivization_fin_eq_div`,
  `Papers.arxiv_2307_00221.exists_equiv_fin_projectivization`,
  `Papers.arxiv_2307_00221.exists_inj_into_extendedSet`,
  `Papers.arxiv_2307_00221.codeCe`, `Papers.arxiv_2307_00221.codeCe_nonempty`,
  `Papers.arxiv_2307_00221.isSSACode_codeCe`,
  `Papers.arxiv_2307_00221.isRunLengthLimitedCode_codeCe`,
  `Papers.arxiv_2307_00221.isGCGloballyBalancedCode_codeCe`,
  `Papers.arxiv_2307_00221.three_le_hammingDist_of_mem_codeCe`,
  `Papers.arxiv_2307_00221.codeCe_single_substitution_unique`,
  `Papers.arxiv_2307_00221.card_codeCe`, `Papers.arxiv_2307_00221.codeRate_codeCe`,
  `Papers.arxiv_2307_00221.codeRate_codeCe_eq_mul`,
  `Papers.arxiv_2307_00221.tendsto_logb_card_extendedSet_div_add_four`,
  `Papers.arxiv_2307_00221.tendsto_codeRate_codeCe_of_card_bounds`,
  `Papers.arxiv_2307_00221.two_le_card_extendedSet`,
  `Papers.arxiv_2307_00221.exists_primePower_card_le_extendedSet`,
  `Papers.arxiv_2307_00221.exists_constructionII_codeCe_galoisField`,
  `Papers.arxiv_2307_00221.tendsto_codeRate_codeCe_galoisField`,
  `Papers.arxiv_2307_00221.theorem2_codeCe`,
  `Papers.arxiv_2307_00221.exists_constructionII_codeCe`
* `Papers.arxiv_2307_00221.vtIntersectDNACode`,
  `Papers.arxiv_2307_00221.exists_le_mul_card_vtIntersectDNACode`,
  `Papers.arxiv_2307_00221.exists_codeRate_le_vtIntersectDNACode`,
  `Papers.arxiv_2307_00221.vtIntersectDNACode_single_edit_unique`,
  `Papers.arxiv_2307_00221.vtIntersectDNACode_codeCe_single_edit_unique`,
  `Papers.arxiv_2307_00221.exists_constructionIII_vtIntersectDNACode`

## Source correspondence

* Section II-B (`\label{sec_pre}`, lines 135–155): Tenengolts $q$-ary VT signature, syndrome,
  code definition, pigeonhole lower bounds, and single-insdel error correction (`vtSignature`,
  `qaryVTSyndrome`, `qarySymbolSum`, `qaryVTCode`, `exists_le_mul_card_inter_qaryVTCode`,
  `exists_div_le_card_qaryVTCode`, `isInsdelCorrecting_qaryVTCode`).
* Section IV-B (`\label{subsecB}`, lines 335–382): Construction II (`z1Buffer`, `z2Buffer`,
  `extendDNAWord`, `extendedSet`, `codeCe`, `exists_constructionII_codeCe`), Theorem 2
  (`theorem2_codeCe`, `codeRate_codeCe_eq_mul`, `tendsto_logb_card_extendedSet_div_add_four`,
  `tendsto_codeRate_codeCe_of_card_bounds`, `two_le_card_extendedSet`,
  `exists_primePower_card_le_extendedSet`, `exists_constructionII_codeCe_galoisField`,
  `tendsto_codeRate_codeCe_galoisField`), and Construction III (`vtIntersectDNACode`,
  `exists_le_mul_card_vtIntersectDNACode`, `exists_codeRate_le_vtIntersectDNACode`,
  `vtIntersectDNACode_single_edit_unique`, `exists_constructionIII_vtIntersectDNACode`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00221

open PaperLib
open scoped List

/-! ### Section II-B: $q$-ary Varshamov--Tenengolts Codes -/

/-- Ascent signature $\alpha(\bm{x}) \in \{0, 1\}^{n-1}$ of a $q$-ary sequence
$\bm{x} \in \mathbb{Z}_q^n$: $\alpha_i = 1$ if $x_i \le x_{i+1}$ and $0$ otherwise. -/
abbrev vtSignature {n q : ℕ} (x : Fin n → Fin q) : Fin (n - 1) → ZMod 2 :=
  Coding.tenengoltsSignature x

/-- Binary VT syndrome $\mathrm{Syn}(\alpha(\bm{x})) \bmod n$ of the ascent signature of
$\bm{x} \in \mathbb{Z}_q^n$. -/
abbrev qaryVTSyndrome {n q : ℕ} (x : Fin n → Fin q) : ZMod n :=
  Coding.tenengoltsVT x

/-- Coordinate sum $\sum_{i=1}^n x_i \bmod q$ of a $q$-ary sequence
$\bm{x} \in \mathbb{Z}_q^n$. -/
abbrev qarySymbolSum {n q : ℕ} (x : Fin n → Fin q) : ZMod q :=
  Coding.tenengoltsSum x

/-- The $q$-ary Varshamov--Tenengolts code $\mathrm{T}_{a,b}(n; q)$ of words
$\bm{x} \in \mathbb{Z}_q^n$ with $\mathrm{Syn}(\alpha(\bm{x})) \equiv a \pmod{n}$ and
$\sum_{i=1}^n x_i \equiv b \pmod{q}$. -/
abbrev qaryVTCode (n q : ℕ) (a : ZMod n) (b : ZMod q) : Set (Fin n → Fin q) :=
  Coding.tenengoltsCode n q a b

/-- Pigeonhole coset-intersection lower bound for $q$-ary VT codes: for $n > 0$ and $q > 0$,
some coset $\mathrm{T}_{a,b}(n; q)$ captures at least $|C| / (qn)$ codewords of $C$. -/
theorem exists_le_mul_card_inter_qaryVTCode {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (C : Finset (Fin n → Fin q)) :
    ∃ (a : ZMod n) (b : ZMod q),
      C.card ≤ (q * n) * (C.filter (fun x ↦
        Coding.tenengoltsVT x = a ∧ Coding.tenengoltsSum x = b)).card := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : NeZero q := ⟨hq.ne'⟩
  let g : (Fin n → Fin q) → ZMod n × ZMod q :=
    fun x ↦ (Coding.tenengoltsVT x, Coding.tenengoltsSum x)
  have hfib : (∑ ab : ZMod n × ZMod q, (C.filter fun x ↦ g x = ab).card) = C.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter C
      (Finset.univ : Finset (ZMod n × ZMod q)) g
  by_contra! hlt
  have hsum : (∑ ab : ZMod n × ZMod q, (q * n) * (C.filter fun x ↦ g x = ab).card) <
      ∑ _ab : ZMod n × ZMod q, C.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ab _ ↦ by
      simpa [g, Prod.ext_iff] using hlt ab.1 ab.2
  rw [← Finset.mul_sum, hfib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card n, ZMod.card q, smul_eq_mul, mul_comm n q] at hsum
  exact lt_irrefl _ hsum

/-- Pigeonhole lower bound for full $q$-ary VT codes: for $n > 0$ and $q > 0$, there exist
$a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_q$ with
$\frac{q^n}{qn} \le |\mathrm{T}_{a,b}(n; q)|$. -/
theorem exists_div_le_card_qaryVTCode {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    ∃ (a : ZMod n) (b : ZMod q),
      ((q : ℝ) ^ n) / ((q : ℝ) * (n : ℝ)) ≤ ((qaryVTCode n q a b).ncard : ℝ) := by
  obtain ⟨a, b, hab⟩ := Coding.exists_tenengoltsCode_ncard_ge hn hq
  refine ⟨a, b, ?_⟩
  have hqn : (0 : ℝ) < (q : ℝ) * (n : ℝ) := by positivity
  rw [div_le_iff₀ hqn]
  calc ((q : ℝ) ^ n)
    _ ≤ ((n * q * (qaryVTCode n q a b).ncard : ℕ) : ℝ) := by exact_mod_cast hab
    _ = ((qaryVTCode n q a b).ncard : ℝ) * ((q : ℝ) * (n : ℝ)) := by push_cast; ring

/-- Every $q$-ary Varshamov--Tenengolts code $\mathrm{T}_{a,b}(n; q)$ corrects one insertion or
deletion error. -/
theorem isInsdelCorrecting_qaryVTCode (n q : ℕ) (a : ZMod n) (b : ZMod q) :
    Set.IsInsdelCorrecting (qaryVTCode n q a b) 1 :=
  Coding.isInsdelCorrecting_tenengoltsCode n q a b

/-! ### Subsection IV-B: Construction II, Block Concatenation, and Theorem 2 -/

/-- The 2-nucleotide prefix buffer $\bm{z}_1(\bm{y}) \in \{\mathrm{TC}, \mathrm{CT}\}$ of
Construction II: $\mathrm{TC}$ if $y_1 \ne \mathrm{C}$, and $\mathrm{CT}$ if $y_1 = \mathrm{C}$. -/
def z1Buffer {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) : Fin 2 → DNABase :=
  if y ⟨0, hn⟩ ≠ .C then ![.T, .C] else ![.C, .T]

theorem z1Buffer_def {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) :
    z1Buffer hn y = if y ⟨0, hn⟩ ≠ .C then ![.T, .C] else ![.C, .T] := by rfl

/-- The 2-nucleotide suffix buffer $\bm{z}_2(\bm{y}) \in \{\mathrm{TC}, \mathrm{CT}\}$ of
Construction II: $\mathrm{TC}$ if $y_n \ne \mathrm{T}$, and $\mathrm{CT}$ if $y_n = \mathrm{T}$. -/
def z2Buffer {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) : Fin 2 → DNABase :=
  if y ⟨n - 1, by omega⟩ ≠ .T then ![.T, .C] else ![.C, .T]

theorem z2Buffer_def {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) :
    z2Buffer hn y = if y ⟨n - 1, by omega⟩ ≠ .T then ![.T, .C] else ![.C, .T] := by rfl

/-- The extended DNA sequence
$\bm{z}_1(\bm{y})\bm{y}\bm{z}_2(\bm{y}) \in \Sigma_{\mathrm{DNA}}^{n+4}$ of Construction II. -/
def extendDNAWord {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) : Fin (n + 4) → DNABase :=
  fun i ↦
    if h1 : i.val < 2 then z1Buffer hn y ⟨i.val, h1⟩
    else if h2 : i.val < n + 2 then y ⟨i.val - 2, by omega⟩
    else z2Buffer hn y ⟨i.val - (n + 2), by omega⟩

theorem extendDNAWord_def {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) :
    extendDNAWord hn y = fun i ↦
      if h1 : i.val < 2 then z1Buffer hn y ⟨i.val, h1⟩
      else if h2 : i.val < n + 2 then y ⟨i.val - 2, by omega⟩
      else z2Buffer hn y ⟨i.val - (n + 2), by omega⟩ := by rfl

@[simp, grind =] theorem extendDNAWord_middle {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase)
    (j : Fin n) : extendDNAWord hn y ⟨j.val + 2, by omega⟩ = y j := by
  have h1 : ¬ (j.val + 2 < 2) := by omega
  have h2 : j.val + 2 < n + 2 := by omega
  simp only [extendDNAWord_def, h1, h2, ↓reduceDIte]
  exact congrArg y (Fin.ext (Nat.add_sub_cancel j.val 2))

/-- The buffer extension map $\bm{y} \mapsto \bm{z}_1(\bm{y})\bm{y}\bm{z}_2(\bm{y})$ is injective.
-/
theorem extendDNAWord_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (extendDNAWord hn) := fun y₁ y₂ heq ↦ by
  funext j; simpa using congrFun heq ⟨j.val + 2, by omega⟩

/-- The extended constrained DNA set $S = \{\bm{z}_1(\bm{y})\bm{y}\bm{z}_2(\bm{y}) :
\bm{y} \in \mathcal{C}_{\ell, \varepsilon}\} \subseteq \Sigma_{\mathrm{DNA}}^{n+4}$ of
Construction II. -/
noncomputable def extendedSet (ℓ : ℕ) (ε : ℝ) (n : ℕ) (hn : 0 < n) :
    Finset (Fin (n + 4) → DNABase) := (codeC ℓ ε n).image (extendDNAWord hn)

theorem extendedSet_def (ℓ : ℕ) (ε : ℝ) (n : ℕ) (hn : 0 < n) :
    extendedSet ℓ ε n hn = (codeC ℓ ε n).image (extendDNAWord hn) := by rfl

@[simp, grind =] theorem mem_extendedSet {ℓ : ℕ} {ε : ℝ} {n : ℕ} {hn : 0 < n}
    {w : Fin (n + 4) → DNABase} :
    w ∈ extendedSet ℓ ε n hn ↔ ∃ y ∈ codeC ℓ ε n, extendDNAWord hn y = w := by
  simp [extendedSet_def]

@[simp, grind =] theorem card_extendedSet (ℓ : ℕ) (ε : ℝ) (n : ℕ) (hn : 0 < n) :
    (extendedSet ℓ ε n hn).card = (codeC ℓ ε n).card :=
  Finset.card_image_of_injective _ (extendDNAWord_injective hn)

/-- Predicate capturing the structural invariants of an extended constrained DNA word
$\bm{w} \in \Sigma_{\mathrm{DNA}}^m$: length $m \ge 3$, TC-$3$-dominance, $\ell$-run-length limit,
GC-$\varepsilon$-global balance, and distinct $\{\mathrm{T}, \mathrm{C}\}$ boundary pairs at both
the first two coordinates and the last two coordinates. -/
def IsExtendedConstrainedWord {m : ℕ} (ℓ : ℕ) (ε : ℝ) (w : Fin m → DNABase) : Prop :=
  ∃ hm : 3 ≤ m, IsTCDominant 3 w ∧ IsRunLengthLimited ℓ w ∧ IsGCGloballyBalanced ε w ∧
    isTCBase (w ⟨0, by omega⟩) = true ∧ isTCBase (w ⟨1, by omega⟩) = true ∧
    w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩ ∧ isTCBase (w ⟨m - 2, by omega⟩) = true ∧
    isTCBase (w ⟨m - 1, by omega⟩) = true ∧ w ⟨m - 2, by omega⟩ ≠ w ⟨m - 1, by omega⟩

theorem isExtendedConstrainedWord_iff {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase} :
    IsExtendedConstrainedWord ℓ ε w ↔
      ∃ hm : 3 ≤ m, IsTCDominant 3 w ∧ IsRunLengthLimited ℓ w ∧ IsGCGloballyBalanced ε w ∧
        isTCBase (w ⟨0, by omega⟩) = true ∧ isTCBase (w ⟨1, by omega⟩) = true ∧
        w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩ ∧ isTCBase (w ⟨m - 2, by omega⟩) = true ∧
        isTCBase (w ⟨m - 1, by omega⟩) = true ∧ w ⟨m - 2, by omega⟩ ≠ w ⟨m - 1, by omega⟩ := by
  rfl

theorem IsExtendedConstrainedWord.three_le {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) : 3 ≤ m := h.1
theorem IsExtendedConstrainedWord.isTCDominant {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) : IsTCDominant 3 w := h.2.1
theorem IsExtendedConstrainedWord.isSSA {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) : IsSSA 3 w := h.isTCDominant.isSSA
theorem IsExtendedConstrainedWord.isRunLengthLimited {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) : IsRunLengthLimited ℓ w := h.2.2.1
theorem IsExtendedConstrainedWord.isGCGloballyBalanced {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) : IsGCGloballyBalanced ε w := h.2.2.2.1
theorem IsExtendedConstrainedWord.first_tc {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) :
    isTCBase (w ⟨0, by have := h.1; omega⟩) = true := h.2.2.2.2.1
theorem IsExtendedConstrainedWord.second_tc {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) :
    isTCBase (w ⟨1, by have := h.1; omega⟩) = true := h.2.2.2.2.2.1
theorem IsExtendedConstrainedWord.first_ne_second {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) :
    w ⟨0, by have := h.1; omega⟩ ≠ w ⟨1, by have := h.1; omega⟩ := h.2.2.2.2.2.2.1
theorem IsExtendedConstrainedWord.penult_tc {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) :
    isTCBase (w ⟨m - 2, by have := h.1; omega⟩) = true := h.2.2.2.2.2.2.2.1
theorem IsExtendedConstrainedWord.last_tc {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) :
    isTCBase (w ⟨m - 1, by have := h.1; omega⟩) = true := h.2.2.2.2.2.2.2.2.1
theorem IsExtendedConstrainedWord.penult_ne_last {m ℓ : ℕ} {ε : ℝ} {w : Fin m → DNABase}
    (h : IsExtendedConstrainedWord ℓ ε w) :
    w ⟨m - 2, by have := h.1; omega⟩ ≠ w ⟨m - 1, by have := h.1; omega⟩ := h.2.2.2.2.2.2.2.2.2

private lemma tcWeight_fin_three_gt_iff (w : Fin 3 → DNABase) :
    3 < 2 * tcWeight w ↔
      (isTCBase (w 0) = true ∧ isTCBase (w 1) = true) ∨
      (isTCBase (w 0) = true ∧ isTCBase (w 2) = true) ∨
      (isTCBase (w 1) = true ∧ isTCBase (w 2) = true) := by
  rw [tcWeight_eq_sum, Fin.sum_univ_three]
  cases isTCBase (w 0) <;> cases isTCBase (w 1) <;> cases isTCBase (w 2) <;> decide

private lemma isTCDominant_three_iff {n : ℕ} (x : Fin n → DNABase) :
    IsTCDominant 3 x ↔ ∀ (p : ℕ) (hp : p + 3 ≤ n),
      (isTCBase (x ⟨p, by omega⟩) = true ∧ isTCBase (x ⟨p + 1, by omega⟩) = true) ∨
      (isTCBase (x ⟨p, by omega⟩) = true ∧ isTCBase (x ⟨p + 2, by omega⟩) = true) ∨
      (isTCBase (x ⟨p + 1, by omega⟩) = true ∧ isTCBase (x ⟨p + 2, by omega⟩) = true) := by
  rw [isTCDominant_iff_mul]; refine forall₂_congr fun p hp ↦ ?_
  rw [tcWeight_fin_three_gt_iff]; simp [subword_apply]

private lemma z1Buffer_props {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) :
    isTCBase (z1Buffer hn y 0) = true ∧ isTCBase (z1Buffer hn y 1) = true ∧
      z1Buffer hn y 0 ≠ z1Buffer hn y 1 ∧ z1Buffer hn y 1 ≠ y ⟨0, hn⟩ ∧
      (if isGCBase (z1Buffer hn y 0) = true then 1 else 0) +
        (if isGCBase (z1Buffer hn y 1) = true then 1 else 0) = 1 := by
  by_cases h : y ⟨0, hn⟩ ≠ .C
  · rw [z1Buffer_def, ite_eq_left h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨isTCBase_T, isTCBase_C, by decide, h.symm, by decide⟩
  · rw [z1Buffer_def, ite_eq_right h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push Not at h
    exact ⟨isTCBase_C, isTCBase_T, by decide, by rw [h]; decide, by decide⟩

private lemma z2Buffer_props {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) :
    isTCBase (z2Buffer hn y 0) = true ∧ isTCBase (z2Buffer hn y 1) = true ∧
      z2Buffer hn y 0 ≠ z2Buffer hn y 1 ∧ y ⟨n - 1, by omega⟩ ≠ z2Buffer hn y 0 ∧
      (if isGCBase (z2Buffer hn y 0) = true then 1 else 0) +
        (if isGCBase (z2Buffer hn y 1) = true then 1 else 0) = 1 := by
  by_cases h : y ⟨n - 1, by omega⟩ ≠ .T
  · rw [z2Buffer_def, ite_eq_left h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨isTCBase_T, isTCBase_C, by decide, h, by decide⟩
  · rw [z2Buffer_def, ite_eq_right h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push Not at h
    exact ⟨isTCBase_C, isTCBase_T, by decide, by rw [h]; decide, by decide⟩

/-- The GC weight of $\bm{z}_1(\bm{y})\bm{y}\bm{z}_2(\bm{y})$ equals
$\mathrm{wt}_{\mathrm{GC}}(\bm{y}) + 2$. -/
theorem gcWeight_extendDNAWord {n : ℕ} (hn : 0 < n) (y : Fin n → DNABase) :
    gcWeight (extendDNAWord hn y) = gcWeight y + 2 := by
  rw [gcWeight_eq_sum, gcWeight_eq_sum]
  let f : Fin (n + 4) → ℕ := fun i ↦ if isGCBase (extendDNAWord hn y i) = true then 1 else 0
  change (∑ i : Fin (n + 4), f i) = (∑ j : Fin n, if isGCBase (y j) = true then 1 else 0) + 2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hf01 : f (Fin.castSucc (Fin.castSucc (0 : Fin (n + 2)))) +
      f (Fin.castSucc (Fin.castSucc (Fin.succ (0 : Fin (n + 1))))) = 1 :=
    (z1Buffer_props hn y).2.2.2.2
  have hf23 : f (Fin.castSucc (Fin.last (n + 2))) + f (Fin.last (n + 3)) = 1 := by
    have e0 : extendDNAWord hn y (Fin.castSucc (Fin.last (n + 2))) = z2Buffer hn y 0 := by
      simp only [extendDNAWord_def, Fin.val_castSucc, Fin.val_last,
        show ¬ (n + 2 < 2) by omega, show ¬ (n + 2 < n + 2) by omega, ↓reduceDIte]
      exact congrArg (z2Buffer hn y) (Fin.ext (by dsimp; omega))
    have e1 : extendDNAWord hn y (Fin.last (n + 3)) = z2Buffer hn y 1 := by
      simp only [extendDNAWord_def, Fin.val_last,
        show ¬ (n + 3 < 2) by omega, show ¬ (n + 3 < n + 2) by omega, ↓reduceDIte]
      exact congrArg (z2Buffer hn y) (Fin.ext (by dsimp; omega))
    dsimp [f]; rw [e0, e1]; exact (z2Buffer_props hn y).2.2.2.2
  have hmid : (∑ j : Fin n, f (Fin.castSucc (Fin.castSucc (Fin.succ (Fin.succ j))))) =
      ∑ j : Fin n, if isGCBase (y j) = true then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦
      congrArg (fun b ↦ if isGCBase b = true then 1 else 0) (extendDNAWord_middle hn y j)
  rw [hmid]; linarith

/-- Extending a TC-$3$-dominant, $\ell$-RLL, GC-$\varepsilon$-balanced DNA word $\bm{y}$ of length
$n \ge 3$ ($\ell \ge 1$) produces a word satisfying `IsExtendedConstrainedWord ℓ ε`. -/
theorem isExtendedConstrainedWord_extendDNAWord {n ℓ : ℕ} {ε : ℝ} (hn : 0 < n) (hn3 : 3 ≤ n)
    (hℓ : 1 ≤ ℓ) {y : Fin n → DNABase} (hy_tc : IsTCDominant 3 y)
    (hy_rll : IsRunLengthLimited ℓ y) (hy_gc : IsGCGloballyBalanced ε y) :
    IsExtendedConstrainedWord ℓ ε (extendDNAWord hn y) := by
  have hz1 := z1Buffer_props hn y; have hz2 := z2Buffer_props hn y
  set w := extendDNAWord hn y
  have hw_mid : ∀ (k : ℕ) (hk : k < n + 4) (j : ℕ) (hj : j < n), k = j + 2 →
      w ⟨k, hk⟩ = y ⟨j, hj⟩ := fun k hk j hj hkj ↦
    (congrArg w (Fin.ext (by dsimp; exact hkj))).trans (extendDNAWord_middle hn y ⟨j, hj⟩)
  have hw0 : w ⟨0, by omega⟩ = z1Buffer hn y 0 := rfl
  have hw1 : w ⟨1, by omega⟩ = z1Buffer hn y 1 := rfl
  have hw2 : w ⟨2, by omega⟩ = y ⟨0, hn⟩ := hw_mid 2 (by omega) 0 hn rfl
  have hwn1 : w ⟨n + 1, by omega⟩ = y ⟨n - 1, by omega⟩ :=
    hw_mid (n + 1) (by omega) (n - 1) (by omega) (by omega)
  have hwn2 : w ⟨n + 2, by omega⟩ = z2Buffer hn y 0 := by
    simp only [w, extendDNAWord_def, show ¬ (n + 2 < 2) by omega,
      show ¬ (n + 2 < n + 2) by omega, ↓reduceDIte]
    exact congrArg (z2Buffer hn y) (Fin.ext (by dsimp; omega))
  have hwn3 : w ⟨n + 3, by omega⟩ = z2Buffer hn y 1 := by
    simp only [w, extendDNAWord_def, show ¬ (n + 3 < 2) by omega,
      show ¬ (n + 3 < n + 2) by omega, ↓reduceDIte]
    exact congrArg (z2Buffer hn y) (Fin.ext (by dsimp; omega))
  refine ⟨by omega, ?_, ?_, ?_, hw0 ▸ hz1.1, hw1 ▸ hz1.2.1, hw0 ▸ hw1 ▸ hz1.2.2.1,
    hwn2 ▸ hz2.1, hwn3 ▸ hz2.2.1, hwn2 ▸ hwn3 ▸ hz2.2.2.1⟩
  · rw [isTCDominant_three_iff] at hy_tc ⊢; intro p hp
    rcases eq_or_ne p 0 with rfl | hp0
    · left; rw [hw0, hw1]; exact ⟨hz1.1, hz1.2.1⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · have hw3 : w ⟨3, by omega⟩ = y ⟨1, by omega⟩ := hw_mid 3 (by omega) 1 (by omega) rfl
        rcases hy_tc 0 (by omega) with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨hw1 ▸ hz1.2.1, hw2 ▸ h0⟩
        · exact Or.inl ⟨hw1 ▸ hz1.2.1, hw2 ▸ h0⟩
        · exact Or.inr (Or.inl ⟨hw1 ▸ hz1.2.1, hw3 ▸ h1⟩)
      · rcases eq_or_ne p (n + 1) with hp_n1 | hpn1
        · right; right
          rw [(congrArg w (Fin.ext (by dsimp; omega))).trans hwn2,
            (congrArg w (Fin.ext (by dsimp; omega))).trans hwn3]
          exact ⟨hz2.1, hz2.2.1⟩
        · rcases eq_or_ne p n with hp_n | hpn
          · have hyn : isTCBase (y ⟨n - 2, by omega⟩) = true ∨
                isTCBase (y ⟨n - 1, by omega⟩) = true := by
              have hcast (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a = b)
                  (h : isTCBase (y ⟨a, ha⟩) = true) : isTCBase (y ⟨b, hb⟩) = true :=
                (congrArg (fun idx ↦ isTCBase (y idx) = true) (Fin.ext hab)).mp h
              rcases hy_tc (n - 3) (by omega) with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inl (hcast _ _ _ _ (by omega) h1)
              · exact Or.inr (hcast _ _ _ _ (by omega) h2)
              · exact Or.inl (hcast _ _ _ _ (by omega) h1)
            rw [hw_mid p (by omega) (n - 2) (by omega) (by omega),
              hw_mid (p + 1) (by omega) (n - 1) (by omega) (by omega),
              (congrArg w (Fin.ext (by dsimp; omega))).trans hwn2]
            rcases hyn with hyn2 | hyn1
            · exact Or.inr (Or.inl ⟨hyn2, hz2.1⟩)
            · exact Or.inr (Or.inr ⟨hyn1, hz2.1⟩)
          · rw [hw_mid p (by omega) (p - 2) (by omega) (by omega),
              hw_mid (p + 1) (by omega) ((p - 2) + 1) (by omega) (by omega),
              hw_mid (p + 2) (by omega) ((p - 2) + 2) (by omega) (by omega)]
            exact hy_tc (p - 2) (by omega)
  · rw [isRunLengthLimited_def]; intro p k hp hconst
    by_cases hk1 : k ≤ 1
    · omega
    · have hp_ge2 : 2 ≤ p := by
        by_contra hlt2
        rcases eq_or_ne p 0 with rfl | hp0
        · have h01 := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
          simp only [zero_add] at h01; rw [hw0, hw1] at h01; exact hz1.2.2.1 h01
        · have hp1 : p = 1 := by omega
          subst hp1; have h12 := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
          change w ⟨1, by omega⟩ = w ⟨2, by omega⟩ at h12
          rw [hw1, hw2] at h12; exact hz1.2.2.2.1 h12
      have hpk_le : p + k ≤ n + 2 := by
        by_contra hgt
        by_cases hpn2 : p ≤ n + 1
        · have h_n1_n2 := hconst ⟨n + 1 - p, by omega⟩ ⟨n + 2 - p, by omega⟩
          have e1 : w ⟨p + (n + 1 - p), by omega⟩ = w ⟨n + 1, by omega⟩ :=
            congrArg w (Fin.ext (by dsimp; omega))
          have e2 : w ⟨p + (n + 2 - p), by omega⟩ = w ⟨n + 2, by omega⟩ :=
            congrArg w (Fin.ext (by dsimp; omega))
          rw [e1, e2, hwn1, hwn2] at h_n1_n2; exact hz2.2.2.2.1 h_n1_n2
        · have hp_eq : p = n + 2 := by omega
          subst hp_eq; have h_n2_n3 := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
          change w ⟨n + 2, by omega⟩ = w ⟨n + 3, by omega⟩ at h_n2_n3
          rw [hwn2, hwn3] at h_n2_n3; exact hz2.2.2.1 h_n2_n3
      refine (isRunLengthLimited_def ℓ y).mp hy_rll (p - 2) k (by omega) fun a b ↦ ?_
      exact (hw_mid (p + a.val) (by omega) (p - 2 + a.val) (by omega) (by omega)).symm.trans
        ((hconst a b).trans (hw_mid (p + b.val) (by omega) (p - 2 + b.val) (by omega) (by omega)))
  · rw [isGCGloballyBalanced_def] at hy_gc ⊢; rw [gcWeight_extendDNAWord]
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn4_real : (0 : ℝ) < ((n + 4 : ℕ) : ℝ) := by positivity
    have hnum_w : ((gcWeight y + 2 : ℕ) : ℝ) / ((n + 4 : ℕ) : ℝ) - 0.5 =
        ((gcWeight y : ℝ) - 0.5 * (n : ℝ)) / ((n + 4 : ℕ) : ℝ) := by
      have h1 : ((gcWeight y : ℝ) - 0.5 * (n : ℝ)) =
          ((gcWeight y + 2 : ℕ) : ℝ) - 0.5 * ((n + 4 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, sub_div, mul_div_cancel_right₀ _ hn4_real.ne']
    have hnum_y : (gcWeight y : ℝ) / (n : ℝ) - 0.5 =
        ((gcWeight y : ℝ) - 0.5 * (n : ℝ)) / (n : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ hn_real.ne']
    rw [hnum_w, abs_div, abs_of_pos hn4_real]
    rw [hnum_y, abs_div, abs_of_pos hn_real] at hy_gc
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hn_real (by push_cast; linarith)).trans hy_gc

/-- Under the hypotheses of Theorem 1 with $1 \le \ell$ and $0 < \varepsilon < 0.5$ (which
together with $2 \le n$ and $(1 / \varepsilon^2) \log_e n < n$ force $9 \le n$), every word in
`extendedSet ℓ ε n hn` satisfies `IsExtendedConstrainedWord ℓ ε`. -/
theorem isExtendedConstrainedWord_of_mem_extendedSet {ℓ n : ℕ} {ε : ℝ} (hn : 0 < n)
    (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    {w : Fin (n + 4) → DNABase} (hw : w ∈ extendedSet ℓ ε n hn) :
    IsExtendedConstrainedWord ℓ ε w := by
  have hn3 : 3 ≤ n := le_trans (by omega) (nine_le_of_log_lt hε hε_half hn2 hn_log)
  obtain ⟨y, hy, rfl⟩ := mem_extendedSet.mp hw
  exact isExtendedConstrainedWord_extendDNAWord hn hn3 hℓ (isTCDominant_of_mem_codeC hy)
    ((isRunLengthLimitedCode_def _ _).mp (isRunLengthLimitedCode_codeC ℓ ε n) y hy)
    ((isGCGloballyBalancedCode_def _ _).mp
      (isGCGloballyBalancedCode_codeC ℓ hε hn2 hn_log) y hy)

/-- Concatenation of $t$ blocks $\bm{B}_0, \dots, \bm{B}_{t-1} \in \alpha^m$ into a single word of
length $m t$. -/
def concatBlocks {t m : ℕ} {α : Type*} (B : Fin t → Fin m → α) (k : Fin (m * t)) : α :=
  have hm : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at k; exact Fin.elim0 k
  B ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mul_comm m t ▸ k.isLt)⟩
    ⟨k.val % m, Nat.mod_lt k.val hm⟩

theorem concatBlocks_def {t m : ℕ} {α : Type*} (B : Fin t → Fin m → α) (k : Fin (m * t)) :
    concatBlocks B k =
      B ⟨k.val / m, (Nat.div_lt_iff_lt_mul
          (Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at k; exact Fin.elim0 k)).mpr
          (Nat.mul_comm m t ▸ k.isLt)⟩
        ⟨k.val % m, Nat.mod_lt k.val
          (Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at k; exact Fin.elim0 k)⟩ := by rfl

@[simp, grind =] theorem concatBlocks_apply_mul_add {t m : ℕ} {α : Type*}
    (B : Fin t → Fin m → α) (q : Fin t) (r : Fin m) :
    concatBlocks B ⟨q.val * m + r.val, by nlinarith [q.isLt, r.isLt]⟩ = B q r := by
  have hm : 0 < m := r.pos; rw [concatBlocks_def]
  have hdiv : (q.val * m + r.val) / m = q.val := by
    rw [mul_comm q.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (q.val * m + r.val) % m = r.val := by
    rw [mul_comm q.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  exact congrArg₂ B (Fin.ext hdiv) (Fin.ext hmod)

@[simp, grind =] theorem partitionSegment_concatBlocks {t m : ℕ} {α : Type*} (hm : 0 < m)
    (B : Fin t → Fin m → α) (i : Fin (m * t / m)) :
    partitionSegment (concatBlocks B) i (dvd_mul_right m t) =
      B ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_div_right t hm)⟩ := by
  funext j; rw [partitionSegment_apply]; exact concatBlocks_apply_mul_add B ⟨i.val, _⟩ j

/-- `concatBlocks` is injective. -/
theorem concatBlocks_injective {t m : ℕ} {α : Type*} :
    Function.Injective (@concatBlocks t m α) := fun B₁ B₂ heq ↦ by
  funext q r; simpa using congrFun heq ⟨q.val * m + r.val, by nlinarith [q.isLt, r.isLt]⟩

/-- If every block $\bm{B}_i$ ($i \in \mathrm{Fin}\,t$) is GC-$\varepsilon$-globally balanced and
$0 < m$, then `concatBlocks B` is GC-$(m, \varepsilon)$-partition balanced. -/
theorem isGCPartitionBalanced_concatBlocks {t m : ℕ} {ε : ℝ} (hm : 0 < m)
    {B : Fin t → Fin m → DNABase} (hB : ∀ i : Fin t, IsGCGloballyBalanced ε (B i)) :
    IsGCPartitionBalanced m ε (concatBlocks B) := by
  rw [isGCPartitionBalanced_def]
  refine ⟨hm, dvd_mul_right m t, fun _ i ↦ ?_⟩
  rw [partitionSegment_concatBlocks hm]; exact hB _

/-- If every block $\bm{B}_i$ ($i \in \mathrm{Fin}\,t$, $0 < t$, $0 < m$) is
GC-$\varepsilon$-globally balanced, then `concatBlocks B` is GC-$\varepsilon$-globally balanced. -/
theorem isGCGloballyBalanced_concatBlocks {t m : ℕ} {ε : ℝ} (ht : 0 < t) (hm : 0 < m)
    {B : Fin t → Fin m → DNABase} (hB : ∀ i : Fin t, IsGCGloballyBalanced ε (B i)) :
    IsGCGloballyBalanced ε (concatBlocks B) :=
  (isGCPartitionBalanced_concatBlocks hm hB).isGCGloballyBalanced (Nat.mul_pos hm ht)

/-- **Concatenation closure of `IsExtendedConstrainedWord`**: for $t \ge 1$ and $\ell \ge 2$, the
block concatenation `concatBlocks B` of any family $B : \mathrm{Fin}\,t \to \mathrm{Fin}\,m \to
\Sigma_{\mathrm{DNA}}$ of words satisfying `IsExtendedConstrainedWord ℓ ε` again satisfies
`IsExtendedConstrainedWord ℓ ε`. -/
theorem isExtendedConstrainedWord_concatBlocks {t m ℓ : ℕ} {ε : ℝ} (ht : 0 < t) (hℓ : 2 ≤ ℓ)
    {B : Fin t → Fin m → DNABase} (hB : ∀ q : Fin t, IsExtendedConstrainedWord ℓ ε (B q)) :
    IsExtendedConstrainedWord ℓ ε (concatBlocks B) := by
  have hm3 : 3 ≤ m := (hB ⟨0, ht⟩).three_le; have hm_pos : 0 < m := by omega
  have hmt3 : 3 ≤ m * t := le_trans hm3 (Nat.le_mul_of_pos_right m ht)
  set W := concatBlocks B
  have hW_at (p q r : ℕ) (hp : p < m * t) (hq : q < t) (hr : r < m) (heq : p = q * m + r) :
      W ⟨p, hp⟩ = B ⟨q, hq⟩ ⟨r, hr⟩ :=
    (congrArg W (Fin.ext (by dsimp; exact heq))).trans
      (concatBlocks_apply_mul_add B ⟨q, hq⟩ ⟨r, hr⟩)
  have htm_last : (t - 1) * m + m = m * t := by
    calc (t - 1) * m + m = (t - 1 + 1) * m := by ring
      _ = t * m := by rw [Nat.sub_add_cancel ht]
      _ = m * t := mul_comm t m
  have hW0 := hW_at 0 0 0 (by omega) ht (by omega) (by omega)
  have hW1 := hW_at 1 0 1 (by omega) ht (by omega) (by omega)
  have hW_penult := hW_at (m * t - 2) (t - 1) (m - 2) (by omega) (by omega) (by omega) (by omega)
  have hW_last := hW_at (m * t - 1) (t - 1) (m - 1) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hmt3, ?_, ?_,
    isGCGloballyBalanced_concatBlocks ht hm_pos fun q ↦ (hB q).isGCGloballyBalanced,
    hW0 ▸ (hB ⟨0, ht⟩).first_tc, hW1 ▸ (hB ⟨0, ht⟩).second_tc,
    hW0 ▸ hW1 ▸ (hB ⟨0, ht⟩).first_ne_second,
    hW_penult ▸ (hB ⟨t - 1, by omega⟩).penult_tc, hW_last ▸ (hB ⟨t - 1, by omega⟩).last_tc,
    hW_penult ▸ hW_last ▸ (hB ⟨t - 1, by omega⟩).penult_ne_last⟩
  · rw [isTCDominant_three_iff]; intro p hp
    let q := p / m; let r := p % m
    have hdiv_eq : q * m + r = p := by dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
    have hr_lt : r < m := Nat.mod_lt p hm_pos
    have hq_lt : q < t := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [mul_comm]; omega)
    have hqm : (q + 1) * m = q * m + m := Nat.succ_mul q m
    by_cases hr3 : r + 3 ≤ m
    · rw [hW_at p q r (by omega) hq_lt (by omega) hdiv_eq.symm,
        hW_at (p + 1) q (r + 1) (by omega) hq_lt (by omega) (by omega),
        hW_at (p + 2) q (r + 2) (by omega) hq_lt (by omega) (by omega)]
      exact (isTCDominant_three_iff (B ⟨q, hq_lt⟩)).mp (hB ⟨q, hq_lt⟩).isTCDominant r hr3
    · rcases eq_or_ne r (m - 2) with hr_m2 | hr_ne
      · left; rw [hW_at p q (m - 2) (by omega) hq_lt (by omega) (by omega),
          hW_at (p + 1) q (m - 1) (by omega) hq_lt (by omega) (by omega)]
        exact ⟨(hB ⟨q, hq_lt⟩).penult_tc, (hB ⟨q, hq_lt⟩).last_tc⟩
      · have hr_m1 : r = m - 1 := by omega
        have hq1_lt : q + 1 < t := by
          by_contra hge; have hq_eq : q = t - 1 := by omega
          have hqm_eq : q * m + m = m * t := hq_eq ▸ htm_last; omega
        left; rw [hW_at p q (m - 1) (by omega) hq_lt (by omega) (by omega),
          hW_at (p + 1) (q + 1) 0 (by omega) hq1_lt (by omega) (by omega)]
        exact ⟨(hB ⟨q, hq_lt⟩).last_tc, (hB ⟨q + 1, hq1_lt⟩).first_tc⟩
  · rw [isRunLengthLimited_def]; intro p k hp hconst
    by_cases hk2 : k ≤ 2
    · omega
    · let q := p / m; let r := p % m
      have hdiv_eq : q * m + r = p := by dsimp [q, r]; rw [mul_comm, Nat.div_add_mod]
      have hr_lt : r < m := Nat.mod_lt p hm_pos
      have hq_lt : q < t := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [mul_comm]; omega)
      have hqm : (q + 1) * m = q * m + m := Nat.succ_mul q m
      have hrk_le : r + k ≤ m := by
        by_contra hgt
        have hq1_lt : q + 1 < t := by
          by_contra hge; have hq_eq : q = t - 1 := by omega
          have hqm_eq : q * m + m = m * t := hq_eq ▸ htm_last; omega
        by_cases hrm2 : r ≤ m - 2
        · have heq_end := hconst ⟨m - 2 - r, by omega⟩ ⟨m - 1 - r, by omega⟩
          rw [hW_at (p + (m - 2 - r)) q (m - 2) (by omega) hq_lt (by omega) (by omega),
            hW_at (p + (m - 1 - r)) q (m - 1) (by omega) hq_lt (by omega) (by omega)] at heq_end
          exact (hB ⟨q, hq_lt⟩).penult_ne_last heq_end
        · have hr_m1 : r = m - 1 := by omega
          have heq_start := hconst ⟨1, by omega⟩ ⟨2, by omega⟩
          rw [hW_at (p + 1) (q + 1) 0 (by omega) hq1_lt (by omega) (by omega),
            hW_at (p + 2) (q + 1) 1 (by omega) hq1_lt (by omega) (by omega)] at heq_start
          exact (hB ⟨q + 1, hq1_lt⟩).first_ne_second heq_start
      refine (isRunLengthLimited_def ℓ _).mp ((hB ⟨q, hq_lt⟩).isRunLengthLimited) r k hrk_le
        fun a b ↦ ?_
      exact (hW_at (p + a.val) q (r + a.val) (by omega) hq_lt (by omega) (by omega)).symm.trans
        ((hconst a b).trans
          (hW_at (p + b.val) q (r + b.val) (by omega) hq_lt (by omega) (by omega)))

/-- For $0 < m$, the block-level Hamming distance between $B_1$ and $B_2$ is bounded above by the
nucleotide Hamming distance between `concatBlocks B₁` and `concatBlocks B₂`. -/
theorem hammingDist_le_hammingDist_concatBlocks {t m : ℕ} {α : Type*} [DecidableEq α]
    (hm : 0 < m) (B₁ B₂ : Fin t → Fin m → α) :
    hammingDist B₁ B₂ ≤ hammingDist (concatBlocks B₁) (concatBlocks B₂) := by
  classical
  have hchoose : ∀ q : Fin t, ∃ r : Fin m, B₁ q ≠ B₂ q → B₁ q r ≠ B₂ q r := fun q ↦ by
    by_cases hne : B₁ q ≠ B₂ q
    · have hex : ∃ r : Fin m, B₁ q r ≠ B₂ q r := by by_contra! hall; exact hne (funext hall)
      obtain ⟨r, hr⟩ := hex; exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨⟨0, hm⟩, fun h ↦ False.elim (hne h)⟩
  choose r_of hr_of using hchoose
  let f : Fin t → Fin (m * t) := fun q ↦
    ⟨q.val * m + (r_of q).val, by nlinarith [q.isLt, (r_of q).isLt]⟩
  refine Finset.card_le_card_of_injOn f (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_)
  · have hne : B₁ q ≠ B₂ q := (Finset.mem_filter.mp hq).2
    rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [f]; rw [concatBlocks_apply_mul_add, concatBlocks_apply_mul_add]; exact hr_of q hne
  · have hval := congrArg Fin.val heq; dsimp [f] at hval
    have hdiv := congrArg (· / m) hval
    rw [mul_comm q₁.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt (r_of q₁).isLt, add_zero,
      mul_comm q₂.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt (r_of q₂).isLt, add_zero] at hdiv
    exact Fin.ext hdiv

/-- The single-substitution-error-correcting constrained DNA code
$\mathcal{C}_e = \{(\pi(c_1), \dots, \pi(c_t)) : (c_1, \dots, c_t) \in \mathrm{Ham}(r; q)\}
\subseteq \Sigma_{\mathrm{DNA}}^{(n+4)t}$ of Construction II. -/
noncomputable def codeCe {F : Type*} [Field F] [Fintype F] (r n t : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) : Finset (Fin ((n + 4) * t) → DNABase) := by
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  exact (Finset.univ.filter
    (fun c : Projectivization F (Fin r → F) → F ↦
      c ∈ TauCeti.projectiveHammingCode F (Fin r → F))).image
    (fun c ↦ concatBlocks (fun i ↦ π (c (eIdx i))))

theorem codeCe_def {F : Type*} [Field F] [Fintype F] (r n t : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) :
    codeCe r n t eIdx π =
      let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
      (@Finset.filter (Projectivization F (Fin r → F) → F)
        (fun c ↦ c ∈ TauCeti.projectiveHammingCode F (Fin r → F))
        (Classical.decPred _)
        (@Finset.univ (Projectivization F (Fin r → F) → F)
          (@Pi.instFintype _ _ (Classical.decEq _) _ _))).image
        (fun c ↦ concatBlocks (fun i ↦ π (c (eIdx i)))) := by
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  rfl

@[simp, grind =] theorem mem_codeCe {F : Type*} [Field F] [Fintype F] {r n t : ℕ}
    {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} {w : Fin ((n + 4) * t) → DNABase} :
    w ∈ codeCe r n t eIdx π ↔
      let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
      ∃ c ∈ TauCeti.projectiveHammingCode F (Fin r → F),
        concatBlocks (fun i ↦ π (c (eIdx i))) = w := by
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  simp [codeCe_def]

/-- For all parameters, $\mathcal{C}_e$ is nonempty (containing the image of the zero codeword).
-/
theorem codeCe_nonempty {F : Type*} [Field F] [Fintype F] (r n t : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) : (codeCe r n t eIdx π).Nonempty := by
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  exact ⟨concatBlocks (fun _ ↦ π 0),
    mem_codeCe.mpr ⟨0, (TauCeti.projectiveHammingCode F (Fin r → F)).zero_mem, rfl⟩⟩

/-- Every codeword in $\mathcal{C}_e$ satisfies `IsExtendedConstrainedWord ℓ ε` whenever $0 < t$,
$2 \le \ell$, and every $\pi(a)$ ($a \in F$) satisfies `IsExtendedConstrainedWord ℓ ε`. -/
theorem isExtendedConstrainedWord_of_mem_codeCe {F : Type*} [Field F] [Fintype F]
    {r n t ℓ : ℕ} {ε : ℝ} (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (ht : 0 < t) (hℓ : 2 ≤ ℓ)
    (hπ : ∀ a : F, IsExtendedConstrainedWord ℓ ε (π a))
    {w : Fin ((n + 4) * t) → DNABase} (hw : w ∈ codeCe r n t eIdx π) :
    IsExtendedConstrainedWord ℓ ε w := by
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  obtain ⟨c, _, rfl⟩ := mem_codeCe.mp hw
  exact isExtendedConstrainedWord_concatBlocks ht hℓ fun i ↦ hπ (c (eIdx i))

private lemma isExtendedConstrainedWord_of_codeCe_mem {F : Type*} [Field F] [Fintype F]
    {r n t ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t) (hℓ : 3 ≤ ℓ) (hε : 0 < ε)
    (hε_half : ε < 0.5) (hn2 : 2 ≤ n) (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn)
    {w : Fin ((n + 4) * t) → DNABase} (hw : w ∈ codeCe r n t eIdx π) :
    IsExtendedConstrainedWord ℓ ε w :=
  isExtendedConstrainedWord_of_mem_codeCe eIdx ht (by omega)
    (fun a ↦ isExtendedConstrainedWord_of_mem_extendedSet hn (by omega) hε hε_half hn2 hn_log
      (hπ a)) hw

/-- Theorem 2 (part 1a): under the Construction II hypotheses ($\ell \ge 3$,
$0 < \varepsilon < 0.5$, $2 \le n$, $(1/\varepsilon^2)\log_e n < n$, $0 < t$, and
$\forall a \in F, \pi(a) \in S$), $\mathcal{C}_e$ is a $3$-SSA DNA code. -/
theorem isSSACode_codeCe {F : Type*} [Field F] [Fintype F]
    {r n t ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t) (hℓ : 3 ≤ ℓ)
    (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) :
    IsSSACode 3 (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) := by
  rw [isSSACode_def]; intro _ hw
  exact (isExtendedConstrainedWord_of_codeCe_mem hn ht hℓ hε hε_half hn2 hn_log hπ hw).isSSA

/-- Theorem 2 (part 1b): under the Construction II hypotheses, $\mathcal{C}_e$ is an
$\ell$-run-length limited DNA code. -/
theorem isRunLengthLimitedCode_codeCe {F : Type*} [Field F] [Fintype F]
    {r n t ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t) (hℓ : 3 ≤ ℓ)
    (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) :
    IsRunLengthLimitedCode ℓ (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) := by
  rw [isRunLengthLimitedCode_def]; intro _ hw
  exact (isExtendedConstrainedWord_of_codeCe_mem hn ht hℓ hε hε_half hn2 hn_log hπ
    hw).isRunLengthLimited

/-- Theorem 2 (part 1c): under the Construction II hypotheses, $\mathcal{C}_e$ is a
GC-$\varepsilon$-globally balanced DNA code. -/
theorem isGCGloballyBalancedCode_codeCe {F : Type*} [Field F] [Fintype F]
    {r n t ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t) (hℓ : 3 ≤ ℓ)
    (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) :
    IsGCGloballyBalancedCode ε (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) := by
  rw [isGCGloballyBalancedCode_def]; intro _ hw
  exact (isExtendedConstrainedWord_of_codeCe_mem hn ht hℓ hε hε_half hn2 hn_log hπ
    hw).isGCGloballyBalanced

/-- Theorem 2 (part 2a): when $\pi$ is injective, any two distinct codewords
$\bm{w}_1 \ne \bm{w}_2$ in $\mathcal{C}_e$ have Hamming distance at least $3$. -/
theorem three_le_hammingDist_of_mem_codeCe {F : Type*} [Field F] [Fintype F]
    {r n t : ℕ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    {w₁ w₂ : Fin ((n + 4) * t) → DNABase}
    (hw₁ : w₁ ∈ codeCe r n t eIdx π) (hw₂ : w₂ ∈ codeCe r n t eIdx π) (hne : w₁ ≠ w₂) :
    3 ≤ hammingDist w₁ w₂ := by
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  obtain ⟨c₁, hc₁, rfl⟩ := mem_codeCe.mp hw₁; obtain ⟨c₂, hc₂, rfl⟩ := mem_codeCe.mp hw₂
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (by rw [h])
  have h3 : 3 ≤ hammingDist c₁ c₂ := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    exact TauCeti.three_le_hammingNorm_of_mem_projectiveHammingCode
      ((TauCeti.projectiveHammingCode F (Fin r → F)).sub_mem hc₁ hc₂) (sub_ne_zero.mpr hc_ne)
  have hblock_eq :
      hammingDist (fun i : Fin t ↦ π (c₁ (eIdx i))) (fun i : Fin t ↦ π (c₂ (eIdx i))) =
        hammingDist c₁ c₂ := by
    simp only [hammingDist, ne_eq, hπ_inj.eq_iff]
    refine Finset.card_bij (fun i _ ↦ eIdx i)
      (fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩)
      (fun i₁ _ i₂ _ h ↦ eIdx.injective h)
      (fun p hp ↦ ⟨eIdx.symm p, by
        rw [Finset.mem_filter] at hp ⊢; simpa using hp.2, eIdx.apply_symm_apply p⟩)
  calc 3 ≤ hammingDist c₁ c₂ := h3
    _ = hammingDist (fun i : Fin t ↦ π (c₁ (eIdx i))) (fun i : Fin t ↦ π (c₂ (eIdx i))) :=
        hblock_eq.symm
    _ ≤ hammingDist (concatBlocks (fun i ↦ π (c₁ (eIdx i))))
          (concatBlocks (fun i ↦ π (c₂ (eIdx i)))) :=
        hammingDist_le_hammingDist_concatBlocks (by omega) _ _

/-- Theorem 2 (part 2b): single-substitution error correction of $\mathcal{C}_e$: any received word
$\bm{u} \in \Sigma_{\mathrm{DNA}}^{(n+4)t}$ is within Hamming distance $1$ of at most one codeword
in $\mathcal{C}_e$. -/
theorem codeCe_single_substitution_unique {F : Type*} [Field F] [Fintype F]
    {r n t : ℕ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    {w₁ w₂ u : Fin ((n + 4) * t) → DNABase}
    (hw₁ : w₁ ∈ codeCe r n t eIdx π) (hw₂ : w₂ ∈ codeCe r n t eIdx π)
    (hd₁ : hammingDist w₁ u ≤ 1) (hd₂ : hammingDist w₂ u ≤ 1) : w₁ = w₂ := by
  by_contra hne
  have h3 := three_le_hammingDist_of_mem_codeCe hπ_inj hw₁ hw₂ hne
  have htri : hammingDist w₁ w₂ ≤ hammingDist w₁ u + hammingDist w₂ u := by
    simpa [hammingDist_comm u w₂] using hammingDist_triangle w₁ u w₂
  omega

/-- Theorem 2 (part 3a): when $\pi$ is injective, $|\mathcal{C}_e| = |F|^{t - r}$. -/
theorem card_codeCe {F : Type*} [Field F] [Fintype F] (r n t : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π) :
    (codeCe r n t eIdx π).card = (Fintype.card F) ^ (t - r) := by
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  rw [codeCe_def, Finset.card_image_of_injective]
  · have hfilter_card :
        (Finset.univ.filter
          (fun c : Projectivization F (Fin r → F) → F ↦
            c ∈ TauCeti.projectiveHammingCode F (Fin r → F))).card =
          Nat.card (TauCeti.projectiveHammingCode F (Fin r → F)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype]; intro c; simp
    have ht_eq : Fintype.card (Projectivization F (Fin r → F)) = t := by
      simpa using Fintype.card_congr eIdx.symm
    have hfinrank : Module.finrank F (Fin r → F) = r := by simp
    rw [hfilter_card, TauCeti.natCard_projectiveHammingCode, ht_eq, hfinrank]
  · intro c₁ c₂ heq
    have hblocks := concatBlocks_injective heq
    funext p; simpa using hπ_inj (congrFun hblocks (eIdx.symm p))

/-- Theorem 2 (part 3b): when $\pi$ is injective, $0 < t$, and $r \le t$, the code rate of
$\mathcal{C}_e$ is $\frac{t}{(n + 4) t}\left(1 - \frac{r}{t}\right)\log_2 |F|$. -/
theorem codeRate_codeCe {F : Type*} [Field F] [Fintype F] {r n t : ℕ}
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    (ht : 0 < t) (hrt : r ≤ t) :
    codeRate ((n + 4) * t) (codeCe r n t eIdx π) =
      ((t : ℝ) / (((n + 4) * t : ℕ) : ℝ)) * (1 - (r : ℝ) / (t : ℝ)) *
        Real.logb 2 (Fintype.card F : ℝ) := by
  have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [codeRate_def, card_codeCe r n t eIdx hπ_inj, Nat.cast_pow, Real.logb_pow, Nat.cast_sub hrt]
  have hrew : ((t : ℝ) - (r : ℝ)) = (t : ℝ) * (1 - (r : ℝ) / (t : ℝ)) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ht_real.ne']
  rw [hrew]; ring

/-- Cardinality of the projective space $\mathbb{P}(F^r)$ over a finite field $F$:
$|\mathbb{P}(F^r)| = \frac{|F|^r - 1}{|F| - 1}$. -/
theorem card_projectivization_fin_eq_div {F : Type*} [Field F] [Fintype F] (r : ℕ) :
    let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
    Fintype.card (Projectivization F (Fin r → F)) =
      ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) := by
  dsimp only
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  rw [← Nat.card_eq_fintype_card, Projectivization.card'' F (Fin r → F),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

private lemma le_card_projectivization_fin {F : Type*} [Field F] [Finite F] (r : ℕ) :
    let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
    r ≤ Fintype.card (Projectivization F (Fin r → F)) := by
  dsimp only
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  have hfinrank : Module.finrank F (Fin r → F) = r := Module.finrank_fin_fun F
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank F (Fin r → F) hfinrank,
    Nat.card_eq_fintype_card]
  calc r = ∑ _i ∈ Finset.range r, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range r, Fintype.card F ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i _ Fintype.card_pos

/-- Existence of a coordinate equivalence $\mathrm{Fin}\,t \simeq \mathbb{P}(F^r)$ for
$t = \frac{|F|^r - 1}{|F| - 1}$. -/
theorem exists_equiv_fin_projectivization {F : Type*} [Field F] [Fintype F] (r : ℕ) :
    Nonempty
      (Fin (((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)) ≃
        Projectivization F (Fin r → F)) := by
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  exact ⟨(Fintype.equivFinOfCardEq (card_projectivization_fin_eq_div r)).symm⟩

/-- Whenever $|F| \le |S|$, there exists an injective map $\pi : F \to S \subseteq
\Sigma_{\mathrm{DNA}}^{n+4}$. -/
theorem exists_inj_into_extendedSet {F : Type*} [Fintype F] {ℓ n : ℕ} {ε : ℝ} (hn : 0 < n)
    (hcard : Fintype.card F ≤ (extendedSet ℓ ε n hn).card) :
    ∃ π : F → Fin (n + 4) → DNABase,
      Function.Injective π ∧ ∀ a : F, π a ∈ extendedSet ℓ ε n hn := by
  have hcard_coe :
      Fintype.card F ≤ Fintype.card {w : Fin (n + 4) → DNABase // w ∈ extendedSet ℓ ε n hn} := by
    simpa [Fintype.card_coe] using hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_coe
  exact ⟨fun a ↦ (emb a).1, fun a₁ a₂ h ↦ emb.injective (Subtype.ext h), fun a ↦ (emb a).2⟩

/-- **Theorem 2 (`main.tex:355–357`)**: under the Construction II hypotheses ($0 < n$, $0 < t$,
$r \le t$, $3 \le \ell$, $0 < \varepsilon < 0.5$, $2 \le n$, $(1/\varepsilon^2)\log_e n < n$,
$\forall a \in F, \pi(a) \in S$, and $\pi$ injective), the code $\mathcal{C}_e$ of length
$N = (n + 4)t$ is $3$-SSA, $\ell$-run-length limited, and GC-$\varepsilon$-globally balanced, has
minimum Hamming distance $\ge 3$ (hence corrects any single substitution error), has cardinality
$|F|^{t - r}$, and has rate $\frac{t}{N}(1 - \frac{r}{t})\log_2 |F|$. -/
theorem theorem2_codeCe {F : Type*} [Field F] [Fintype F] {r n t ℓ : ℕ} {ε : ℝ}
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t) (hrt : r ≤ t) (hℓ : 3 ≤ ℓ)
    (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) (hπ_inj : Function.Injective π) :
    IsSSACode 3 (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
      IsRunLengthLimitedCode ℓ (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
      IsGCGloballyBalancedCode ε (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
      (∀ w₁ ∈ codeCe r n t eIdx π, ∀ w₂ ∈ codeCe r n t eIdx π,
        w₁ ≠ w₂ → 3 ≤ hammingDist w₁ w₂) ∧
      (∀ w₁ ∈ codeCe r n t eIdx π, ∀ w₂ ∈ codeCe r n t eIdx π,
        ∀ u : Fin ((n + 4) * t) → DNABase,
          hammingDist w₁ u ≤ 1 → hammingDist w₂ u ≤ 1 → w₁ = w₂) ∧
      (codeCe r n t eIdx π).card = (Fintype.card F) ^ (t - r) ∧
      codeRate ((n + 4) * t) (codeCe r n t eIdx π) =
        ((t : ℝ) / (((n + 4) * t : ℕ) : ℝ)) * (1 - (r : ℝ) / (t : ℝ)) *
          Real.logb 2 (Fintype.card F : ℝ) :=
  ⟨isSSACode_codeCe hn ht hℓ hε hε_half hn2 hn_log hπ,
    isRunLengthLimitedCode_codeCe hn ht hℓ hε hε_half hn2 hn_log hπ,
    isGCGloballyBalancedCode_codeCe hn ht hℓ hε hε_half hn2 hn_log hπ,
    fun _ hw₁ _ hw₂ hne ↦ three_le_hammingDist_of_mem_codeCe hπ_inj hw₁ hw₂ hne,
    fun _ hw₁ _ hw₂ _ hd₁ hd₂ ↦ codeCe_single_substitution_unique hπ_inj hw₁ hw₂ hd₁ hd₂,
    card_codeCe r n t eIdx hπ_inj,
    codeRate_codeCe eIdx hπ_inj ht hrt⟩

/-- **Construction II unified existence theorem (`main.tex:343–357`)**: given $\ell \ge 3$,
$0 < \varepsilon < 0.5$, $2 \le n$, $(1/\varepsilon^2)\log_e n < n$, a finite field $F$, $r > 0$,
and $|F| \le |S|$, setting $t = \frac{|F|^r - 1}{|F| - 1}$ and $N = (n + 4) t$, there exist an
indexing equivalence $\mathrm{Fin}\,t \simeq \mathbb{P}(F^r)$ and an injective embedding
$\pi : F \to S$ such that $\mathcal{C}_e \subseteq \Sigma_{\mathrm{DNA}}^N$ satisfies all
conclusions of Theorem 2. -/
theorem exists_constructionII_codeCe {F : Type*} [Field F] [Fintype F] {ℓ n r : ℕ} {ε : ℝ}
    (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) (hr : 0 < r)
    (hcard : Fintype.card F ≤ (extendedSet ℓ ε n (by omega)).card) :
    let t := ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)
    ∃ (eIdx : Fin t ≃ Projectivization F (Fin r → F)) (π : F → Fin (n + 4) → DNABase),
      Function.Injective π ∧
      (∀ a : F, π a ∈ extendedSet ℓ ε n (by omega)) ∧
      IsSSACode 3 (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
      IsRunLengthLimitedCode ℓ (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
      IsGCGloballyBalancedCode ε (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
      (∀ w₁ ∈ codeCe r n t eIdx π, ∀ w₂ ∈ codeCe r n t eIdx π,
        w₁ ≠ w₂ → 3 ≤ hammingDist w₁ w₂) ∧
      (∀ w₁ ∈ codeCe r n t eIdx π, ∀ w₂ ∈ codeCe r n t eIdx π,
        ∀ u : Fin ((n + 4) * t) → DNABase,
          hammingDist w₁ u ≤ 1 → hammingDist w₂ u ≤ 1 → w₁ = w₂) ∧
      (codeCe r n t eIdx π).card = (Fintype.card F) ^ (t - r) ∧
      codeRate ((n + 4) * t) (codeCe r n t eIdx π) =
        ((t : ℝ) / (((n + 4) * t : ℕ) : ℝ)) * (1 - (r : ℝ) / (t : ℝ)) *
          Real.logb 2 (Fintype.card F : ℝ) := by
  dsimp only
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  obtain ⟨eIdx⟩ := exists_equiv_fin_projectivization (F := F) r
  obtain ⟨π, hπ_inj, hπ⟩ := exists_inj_into_extendedSet (by omega : 0 < n) hcard
  have hrt : r ≤ ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) := by
    rw [← card_projectivization_fin_eq_div r]
    exact le_card_projectivization_fin r
  have ht : 0 < ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) := lt_of_lt_of_le hr hrt
  exact ⟨eIdx, π, hπ_inj, hπ,
    theorem2_codeCe eIdx (by omega) ht hrt hℓ hε hε_half hn2 hn_log hπ hπ_inj⟩

/-- Simplified rate identity for $\mathcal{C}_e$:
$\mathrm{rate}(\mathcal{C}_e) = \left(1 - \frac{r}{t}\right)\frac{\log_2 |F|}{n + 4}$. -/
theorem codeRate_codeCe_eq_mul {F : Type*} [Field F] [Fintype F] {r n t : ℕ}
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    (ht : 0 < t) (hrt : r ≤ t) :
    codeRate ((n + 4) * t) (codeCe r n t eIdx π) =
      (1 - (r : ℝ) / (t : ℝ)) * (Real.logb 2 (Fintype.card F : ℝ) / ((n : ℝ) + 4)) := by
  rw [codeRate_codeCe eIdx hπ_inj ht hrt, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hn4_ne : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [ht_ne, hn4_ne]

/-- Asymptotic normalized cardinality rate of the extended set $S$:
$\lim_{n \to \infty} \frac{\log_2 |S|}{n + 4} = 1 + \log_2 \rho_\ell$. -/
theorem tendsto_logb_card_extendedSet_div_add_four {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if hn : 0 < n then Real.logb 2 ((extendedSet ℓ ε n hn).card : ℝ) / ((n : ℝ) + 4)
        else 0)
      Filter.atTop (nhds (1 + Real.logb 2 (rllDomGrowthBase ℓ))) := by
  have hadd4 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  have hdiv4 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 4)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hadd4
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 4)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (4 : ℝ) / ((n : ℝ) + 4)) Filter.atTop
        (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv4
    refine h1.congr fun n ↦ ?_
    have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
    rw [one_sub_div hn4, add_sub_cancel_right]
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ codeRate n (codeC ℓ ε n) * ((n : ℝ) / ((n : ℝ) + 4)))
      Filter.atTop (nhds (1 + Real.logb 2 (rllDomGrowthBase ℓ))) := by
    simpa using (tendsto_codeRate_codeC hℓ hε).mul hratio
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn : 0 < n := hn1
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn4_ne : (n : ℝ) + 4 ≠ 0 := by positivity
  rw [dite_eq_left hn, card_extendedSet, codeRate_def]
  field_simp [hn_ne, hn4_ne]

/-- Asymptotic code-rate theorem for Construction II: whenever $q(n)$ satisfies
$c\,|S(n)| \le q(n) \le |S(n)|$ eventually for some constant $c > 0$, the normalized rate
$(1 - r / t)\frac{\log_2 q(n)}{n + 4}$ converges to
$(1 - r / t)(1 + \log_2 \rho_\ell)$ as $n \to \infty$. -/
theorem tendsto_codeRate_codeCe_of_card_bounds {ℓ r t : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : 0 < c) {q : ℕ → ℕ}
    (hq : ∀ᶠ n : ℕ in Filter.atTop, ∀ hn : 0 < n,
      c * ((extendedSet ℓ ε n hn).card : ℝ) ≤ (q n : ℝ) ∧
        (q n : ℝ) ≤ ((extendedSet ℓ ε n hn).card : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 - (r : ℝ) / (t : ℝ)) * (Real.logb 2 (q n : ℝ) / ((n : ℝ) + 4)))
      Filter.atTop
      (nhds ((1 - (r : ℝ) / (t : ℝ)) * (1 + Real.logb 2 (rllDomGrowthBase ℓ)))) := by
  let extTerm : ℕ → ℝ := fun n ↦
    if hn : 0 < n then Real.logb 2 ((extendedSet ℓ ε n hn).card : ℝ) / ((n : ℝ) + 4) else 0
  have hext : Filter.Tendsto extTerm Filter.atTop
      (nhds (1 + Real.logb 2 (rllDomGrowthBase ℓ))) :=
    tendsto_logb_card_extendedSet_div_add_four hℓ hε
  have hadd4 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  have hlogc_div : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 c / ((n : ℝ) + 4))
      Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := Real.logb 2 c)).div_atTop hadd4
  have hlo_lim : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 c / ((n : ℝ) + 4) + extTerm n)
      Filter.atTop (nhds (1 + Real.logb 2 (rllDomGrowthBase ℓ))) := by
    simpa using hlogc_div.add hext
  have hlo_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 c / ((n : ℝ) + 4) + extTerm n ≤ Real.logb 2 (q n : ℝ) / ((n : ℝ) + 4) := by
    filter_upwards [hq, Filter.eventually_ge_atTop 1] with n hqn hn1
    have hn : 0 < n := hn1
    obtain ⟨hq_lo, _⟩ := hqn hn
    have hcard_pos : (0 : ℝ) < ((extendedSet ℓ ε n hn).card : ℝ) := by
      rw [card_extendedSet]
      exact Nat.cast_pos.mpr (codeC_nonempty ℓ (by omega) ε n).card_pos
    have hmul_pos : 0 < c * ((extendedSet ℓ ε n hn).card : ℝ) := mul_pos hc hcard_pos
    have hlog_le : Real.logb 2 (c * ((extendedSet ℓ ε n hn).card : ℝ)) ≤
        Real.logb 2 (q n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmul_pos hq_lo
    rw [Real.logb_mul hc.ne' hcard_pos.ne'] at hlog_le
    have hn4_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hdiv := div_le_div_of_nonneg_right hlog_le hn4_pos.le
    dsimp only [extTerm]; rw [dite_eq_left hn]
    simpa only [add_div] using hdiv
  have hhi_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (q n : ℝ) / ((n : ℝ) + 4) ≤ extTerm n := by
    filter_upwards [hq, Filter.eventually_ge_atTop 1] with n hqn hn1
    have hn : 0 < n := hn1
    obtain ⟨hq_lo, hq_hi⟩ := hqn hn
    have hcard_pos : (0 : ℝ) < ((extendedSet ℓ ε n hn).card : ℝ) := by
      rw [card_extendedSet]
      exact Nat.cast_pos.mpr (codeC_nonempty ℓ (by omega) ε n).card_pos
    have hq_pos : (0 : ℝ) < (q n : ℝ) :=
      lt_of_lt_of_le (mul_pos hc hcard_pos) hq_lo
    have hlog_le : Real.logb 2 (q n : ℝ) ≤
        Real.logb 2 ((extendedSet ℓ ε n hn).card : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hq_pos hq_hi
    have hn4_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    dsimp only [extTerm]; rw [dite_eq_left hn]
    exact div_le_div_of_nonneg_right hlog_le hn4_pos.le
  have hinner : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (q n : ℝ) / ((n : ℝ) + 4))
      Filter.atTop (nhds (1 + Real.logb 2 (rllDomGrowthBase ℓ))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hext hlo_ev hhi_ev
  exact hinner.const_mul (1 - (r : ℝ) / (t : ℝ))

/-- Lower bound $2 \le |S|$ for every $n \ge 2$, $\ell \ge 2$, $0 < \varepsilon$, and
$(1 / \varepsilon^2)\log_e n < n$. -/
theorem two_le_card_extendedSet {ℓ n : ℕ} {ε : ℝ} (hℓ : 2 ≤ ℓ) (hε : 0 < ε) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    2 ≤ (extendedSet ℓ ε n (by omega)).card := by
  rw [card_extendedSet, card_codeC ℓ hε hn2 hn_log]
  have hpow : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : 1 ≤ (zeroDomRLLSet ℓ n).card := (zeroDomRLLSet_nonempty (n := n) hℓ).card_pos
  calc 2 ≤ 2 ^ (n - 1) * 1 := by omega
    _ ≤ 2 ^ (n - 1) * (zeroDomRLLSet ℓ n).card := Nat.mul_le_mul_left _ hf

/-- Prime-power field realization of $q \approx |S|$ (`main.tex:356`): for any $n \ge 2$,
$\ell \ge 2$, $0 < \varepsilon$, and $(1 / \varepsilon^2)\log_e n < n$, setting
$k = \lfloor \log_2 |S| \rfloor \ge 1$ gives a finite field $F = \mathrm{GF}(2^k)$ whose
cardinality satisfies $\frac{1}{2}|S| \le |F| \le |S|$ (and hence $|F| \le |S|$ for
Construction II). -/
theorem exists_primePower_card_le_extendedSet {ℓ n : ℕ} {ε : ℝ} (hℓ : 2 ≤ ℓ) (hε : 0 < ε)
    (hn2 : 2 ≤ n) (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) :
    let k := Nat.log 2 (extendedSet ℓ ε n (by omega)).card
    let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
    1 ≤ k ∧
      (1 / 2 : ℝ) * ((extendedSet ℓ ε n (by omega)).card : ℝ) ≤
        (Fintype.card (GaloisField 2 k) : ℝ) ∧
      Fintype.card (GaloisField 2 k) ≤ (extendedSet ℓ ε n (by omega)).card := by
  dsimp only
  set S := extendedSet ℓ ε n (by omega)
  set k := Nat.log 2 S.card
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have hS2 : 2 ≤ S.card := two_le_card_extendedSet hℓ hε hn2 hn_log
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hS2)
  have hcard_eq : Fintype.card (GaloisField 2 k) = 2 ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 k (by omega)]
  have hle_nat : 2 ^ k ≤ S.card := Nat.pow_log_le_self 2 (by omega)
  have hlt_nat : S.card < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) S.card
  refine ⟨hk1, ?_, hcard_eq ▸ hle_nat⟩
  rw [hcard_eq]
  have hlt_real : (S.card : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by
    have h1 : (S.card : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_nat
    have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    linarith
  linarith

/-- Prime-power Construction II witness over $\mathrm{GF}(2^k)$ (`main.tex:355–357`): for
$\ell \ge 3$, $0 < \varepsilon < 0.5$, $2 \le n$, $(1/\varepsilon^2)\log_e n < n$, and $r > 0$,
choosing $k = \lfloor \log_2 |S| \rfloor \ge 1$ and $F = \mathrm{GF}(2^k)$ gives
$\frac{1}{2}|S| \le |F| \le |S|$ and produces a Construction II code $\mathcal{C}_e$ over
$\mathrm{GF}(2^k)$ satisfying all conclusions of Theorem 2. -/
theorem exists_constructionII_codeCe_galoisField {ℓ n r : ℕ} {ε : ℝ}
    (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) (hr : 0 < r) :
    let k := Nat.log 2 (extendedSet ℓ ε n (by omega)).card
    let F := GaloisField 2 k
    let _ : Fintype F := Fintype.ofFinite _
    let t := ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)
    1 ≤ k ∧
      (1 / 2 : ℝ) * ((extendedSet ℓ ε n (by omega)).card : ℝ) ≤ (Fintype.card F : ℝ) ∧
      Fintype.card F ≤ (extendedSet ℓ ε n (by omega)).card ∧
      ∃ (eIdx : Fin t ≃ Projectivization F (Fin r → F)) (π : F → Fin (n + 4) → DNABase),
        Function.Injective π ∧
        (∀ a : F, π a ∈ extendedSet ℓ ε n (by omega)) ∧
        IsSSACode 3 (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
        IsRunLengthLimitedCode ℓ (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
        IsGCGloballyBalancedCode ε (codeCe r n t eIdx π : Set (Fin ((n + 4) * t) → DNABase)) ∧
        (∀ w₁ ∈ codeCe r n t eIdx π, ∀ w₂ ∈ codeCe r n t eIdx π,
          w₁ ≠ w₂ → 3 ≤ hammingDist w₁ w₂) ∧
        (∀ w₁ ∈ codeCe r n t eIdx π, ∀ w₂ ∈ codeCe r n t eIdx π,
          ∀ u : Fin ((n + 4) * t) → DNABase,
            hammingDist w₁ u ≤ 1 → hammingDist w₂ u ≤ 1 → w₁ = w₂) ∧
        (codeCe r n t eIdx π).card = (Fintype.card F) ^ (t - r) ∧
        codeRate ((n + 4) * t) (codeCe r n t eIdx π) =
          ((t : ℝ) / (((n + 4) * t : ℕ) : ℝ)) * (1 - (r : ℝ) / (t : ℝ)) *
            Real.logb 2 (Fintype.card F : ℝ) := by
  dsimp only
  let k := Nat.log 2 (extendedSet ℓ ε n (by omega)).card
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  obtain ⟨hk1, hlo, hhi⟩ :=
    exists_primePower_card_le_extendedSet (ℓ := ℓ) (n := n) (by omega) hε hn2 hn_log
  exact ⟨hk1, hlo, hhi,
    exists_constructionII_codeCe (F := GaloisField 2 k) hℓ hε hε_half hn2 hn_log hr hhi⟩

/-- Prime-power asymptotic rate theorem for Theorem 2 (`main.tex:356`): for any $\ell \ge 3$,
$0 < \varepsilon$, and $r, t \in \mathbb{N}$, taking $k(n) = \lfloor \log_2 |S(n)| \rfloor$
for $n \ge 1$ yields prime-power fields $F_n = \mathrm{GF}(2^{k(n)})$ with
$\frac{1}{2}|S(n)| \le |F_n| \le |S(n)|$ eventually and normalized rate
$\left(1 - \frac{r}{t}\right)\frac{\log_2 |F_n|}{n + 4} \to
\left(1 - \frac{r}{t}\right)(1 + \log_2 \rho_\ell)$ as $n \to \infty$. -/
theorem tendsto_codeRate_codeCe_galoisField {ℓ r t : ℕ} (hℓ : 3 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    let q : ℕ → ℕ := fun n ↦
      if hn : 0 < n then
        let _ : Fintype (GaloisField 2 (Nat.log 2 (extendedSet ℓ ε n hn).card)) :=
          Fintype.ofFinite _
        Fintype.card (GaloisField 2 (Nat.log 2 (extendedSet ℓ ε n hn).card))
      else 0
    Filter.Tendsto
      (fun n : ℕ ↦ (1 - (r : ℝ) / (t : ℝ)) * (Real.logb 2 (q n : ℝ) / ((n : ℝ) + 4)))
      Filter.atTop
      (nhds ((1 - (r : ℝ) / (t : ℝ)) * (1 + Real.logb 2 (rllDomGrowthBase ℓ)))) := by
  dsimp only
  refine tendsto_codeRate_codeCe_of_card_bounds hℓ hε (by norm_num : (0 : ℝ) < 1 / 2) ?_
  filter_upwards [eventually_inv_sq_mul_log_lt hε, Filter.eventually_ge_atTop 2]
    with n hn_log hn2 hn
  let _ : Fintype (GaloisField 2 (Nat.log 2 (extendedSet ℓ ε n hn).card)) :=
    Fintype.ofFinite _
  obtain ⟨_, hlo, hhi⟩ :=
    exists_primePower_card_le_extendedSet (ℓ := ℓ) (n := n) (by omega) hε hn2 hn_log
  rw [dite_eq_left hn]
  exact ⟨by convert hlo using 2, by exact_mod_cast hhi⟩

/-! ### Construction III: Quaternary VT Intersection and Single-Edit-Error Correction -/

/-- The quaternary Varshamov–Tenengolts intersection $\mathcal{C}_{a,b} = \mathcal{C} \cap
\mathrm{T}_{a,b}(N; 4)$ of a DNA code $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^N$ via the
canonical alphabet identification `dnaFin4Equiv` ($\mathrm{A} \mapsto 0, \mathrm{T} \mapsto 1,
\mathrm{C} \mapsto 2, \mathrm{G} \mapsto 3$). -/
def vtIntersectDNACode {N : ℕ} (C : Finset (Fin N → DNABase)) (a : ZMod N) (b : ZMod 4) :
    Finset (Fin N → DNABase) :=
  C.filter (fun c ↦
    Coding.tenengoltsVT (dnaFin4Equiv ∘ c) = a ∧
      Coding.tenengoltsSum (dnaFin4Equiv ∘ c) = b)

theorem vtIntersectDNACode_def {N : ℕ} (C : Finset (Fin N → DNABase)) (a : ZMod N) (b : ZMod 4) :
    vtIntersectDNACode C a b =
      C.filter (fun c ↦
        Coding.tenengoltsVT (dnaFin4Equiv ∘ c) = a ∧
          Coding.tenengoltsSum (dnaFin4Equiv ∘ c) = b) := by rfl

@[simp, grind =] theorem mem_vtIntersectDNACode {N : ℕ} {C : Finset (Fin N → DNABase)}
    {a : ZMod N} {b : ZMod 4} {c : Fin N → DNABase} :
    c ∈ vtIntersectDNACode C a b ↔ c ∈ C ∧ (dnaFin4Equiv ∘ c) ∈ qaryVTCode N 4 a b := by
  simp [vtIntersectDNACode_def, Coding.mem_tenengoltsCode_iff]

theorem vtIntersectDNACode_subset {N : ℕ} (C : Finset (Fin N → DNABase)) (a : ZMod N)
    (b : ZMod 4) : vtIntersectDNACode C a b ⊆ C := by
  rw [vtIntersectDNACode_def]
  exact Finset.filter_subset _ C

/-- Pigeonhole principle lower bound for Construction III: for any finite DNA code
$\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^N$ of positive length $N > 0$, there exist
$(a_0, b_0) \in \mathbb{Z}_N \times \mathbb{Z}_4$ such that
$|\mathcal{C}| \le 4 N\,|\mathcal{C}_{a_0, b_0}|$ and
$\frac{|\mathcal{C}|}{4 N} \le |\mathcal{C}_{a_0, b_0}|$. -/
theorem exists_le_mul_card_vtIntersectDNACode {N : ℕ} (hN : 0 < N)
    (C : Finset (Fin N → DNABase)) :
    ∃ (a₀ : ZMod N) (b₀ : ZMod 4),
      C.card ≤ (4 * N) * (vtIntersectDNACode C a₀ b₀).card ∧
        (C.card : ℝ) / (4 * (N : ℝ)) ≤ ((vtIntersectDNACode C a₀ b₀).card : ℝ) := by
  let φ : (Fin N → DNABase) → (Fin N → Fin 4) := fun c ↦ dnaFin4Equiv ∘ c
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
    funext i; exact dnaFin4Equiv.injective (congrFun h i)
  obtain ⟨a₀, b₀, hab⟩ :=
    exists_le_mul_card_inter_qaryVTCode hN (by decide : 0 < 4) (C.image φ)
  have hcard_C : (C.image φ).card = C.card := Finset.card_image_of_injective C hφ_inj
  have hcard_inter : ((C.image φ).filter (fun x ↦
        Coding.tenengoltsVT x = a₀ ∧ Coding.tenengoltsSum x = b₀)).card =
      (vtIntersectDNACode C a₀ b₀).card := by
    rw [vtIntersectDNACode_def, ← Finset.card_image_of_injective _ hφ_inj]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_image, φ]
    exact ⟨fun ⟨⟨c, hc, hcx⟩, hvt⟩ ↦ ⟨c, ⟨hc, hcx.symm ▸ hvt⟩, hcx⟩,
      fun ⟨c, ⟨hc, hvt⟩, hcx⟩ ↦ ⟨⟨c, hc, hcx⟩, hcx ▸ hvt⟩⟩
  rw [hcard_C, hcard_inter] at hab; refine ⟨a₀, b₀, hab, ?_⟩
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  rw [div_le_iff₀ h4N, mul_comm]; exact_mod_cast hab

private lemma codeRate_sub_le_of_card_le_four_mul {N : ℕ} (hN : 0 < N)
    {C D : Finset (Fin N → DNABase)} (hC : C.Nonempty) (hD : D.Nonempty)
    (hle : C.card ≤ (4 * N) * D.card) :
    codeRate N C - (2 + Real.logb 2 (N : ℝ)) / (N : ℝ) ≤ codeRate N D := by
  have hC_pos : 0 < C.card := hC.card_pos
  have hD_pos : 0 < D.card := hD.card_pos
  have hlog_le : Real.logb 2 (C.card : ℝ) ≤ Real.logb 2 (((4 * N) * D.card : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hC_pos)
      (by exact_mod_cast hle)
  have hlog_split : Real.logb 2 (((4 * N) * D.card : ℕ) : ℝ) =
      2 + Real.logb 2 (N : ℝ) + Real.logb 2 (D.card : ℝ) := by
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity)]
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_ofNat, mul_one]
    rw [hlog4]
  rw [hlog_split] at hlog_le; rw [codeRate_def, codeRate_def, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Code-rate lower bound for Construction III: for any finite DNA code
$\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^N$ with $0 < N$ and $0 < |\mathcal{C}|$, there exist
$(a_0, b_0) \in \mathbb{Z}_N \times \mathbb{Z}_4$ such that
$\mathrm{rate}(\mathcal{C}) - \frac{2 + \log_2 N}{N} \le \mathrm{rate}(\mathcal{C}_{a_0, b_0})$. -/
theorem exists_codeRate_le_vtIntersectDNACode {N : ℕ} (hN : 0 < N)
    (C : Finset (Fin N → DNABase)) (hC : C.Nonempty) :
    ∃ (a₀ : ZMod N) (b₀ : ZMod 4),
      codeRate N C - (2 + Real.logb 2 (N : ℝ)) / (N : ℝ) ≤
        codeRate N (vtIntersectDNACode C a₀ b₀) := by
  obtain ⟨a₀, b₀, hab_nat, _⟩ := exists_le_mul_card_vtIntersectDNACode hN C
  have hC_pos : 0 < C.card := hC.card_pos
  have hvt_ne : (vtIntersectDNACode C a₀ b₀).Nonempty := by
    refine Finset.card_pos.mp ?_
    by_contra h0; have h0' : (vtIntersectDNACode C a₀ b₀).card = 0 := by omega
    rw [h0', mul_zero] at hab_nat; omega
  exact ⟨a₀, b₀, codeRate_sub_le_of_card_le_four_mul hN hC hvt_ne hab_nat⟩

private lemma singleInsdelStep_of_singleEditStep_of_length_ne {α : Type*}
    {u w : List α} (h : List.SingleEditStep u w) (hlen : u.length ≠ w.length) :
    List.SingleInsdelStep u w := by
  induction h with
  | delete a u => exact .delete a u
  | insert a u => exact .insert a u
  | substitute a b u => exact False.elim (hlen rfl)
  | cons a _ ih => exact .cons a (ih (by simpa using hlen))

private lemma singleInsdelStep_map {α β : Type*} (f : α → β) {u w : List α}
    (h : List.SingleInsdelStep u w) : List.SingleInsdelStep (u.map f) (w.map f) := by
  induction h with
  | delete a u => exact .delete (f a) (u.map f)
  | insert a u => exact .insert (f a) (u.map f)
  | cons a _ ih => exact .cons (f a) ih

private lemma hasInsdelSeq_one_map_of_editDist_le_one_of_length_ne {α β : Type*} [DecidableEq α]
    (f : α → β) {u w : List α} (hed : List.editDist u w ≤ 1) (hlen : u.length ≠ w.length) :
    List.HasInsdelSeq (u.map f) (w.map f) 1 := by
  have hseq := List.hasEditSeq_editDist u w
  have hed1 : List.editDist u w = 1 := by
    by_contra hne1; have hed0 : List.editDist u w = 0 := by omega
    exact hlen (congrArg List.length (List.editDist_eq_zero.mp hed0))
  rw [hed1, List.hasEditSeq_succ_iff] at hseq; obtain ⟨v, hstep, hv⟩ := hseq
  rw [List.hasEditSeq_zero_iff] at hv; subst hv
  exact .step (singleInsdelStep_map f (singleInsdelStep_of_singleEditStep_of_length_ne hstep hlen))
    (.refl _)

private lemma exists_unique_diff_of_singleEditStep_of_length_eq {α : Type*}
    {u w : List α} (h : List.SingleEditStep u w) (hlen : u.length = w.length) :
    ∃ idx : ℕ, ∀ (i : ℕ) (hi_u : i < u.length) (hi_w : i < w.length),
      i ≠ idx → u[i]'hi_u = w[i]'hi_w := by
  induction h with
  | delete _ _ | insert _ _ => simp at hlen
  | substitute _ _ _ =>
    refine ⟨0, fun i _ _ hne ↦ ?_⟩
    rcases i with _ | j
    · exact False.elim (hne rfl)
    · rfl
  | cons _ _ ih =>
    obtain ⟨idx, hidx⟩ := ih (by simpa using hlen)
    refine ⟨idx + 1, fun i hi_u hi_w hne ↦ ?_⟩
    rcases i with _ | j
    · rfl
    · exact hidx j (Nat.lt_of_succ_lt_succ hi_u) (Nat.lt_of_succ_lt_succ hi_w) (by omega)

private lemma hammingDist_le_one_of_editDist_ofFn_le_one {N : ℕ} {α : Type*} [DecidableEq α]
    (c : Fin N → α) (w : List α) (hlen : w.length = N) (hed : List.editDist (List.ofFn c) w ≤ 1) :
    hammingDist c (fun i : Fin N ↦ w[i.val]'(by omega)) ≤ 1 := by
  have hseq := List.hasEditSeq_editDist (List.ofFn c) w
  rcases eq_or_ne (List.editDist (List.ofFn c) w) 0 with hed0 | hed_ne0
  · have hofFn : List.ofFn (fun i : Fin N ↦ w[i.val]'(by omega)) = w :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ List.getElem_ofFn _
    have hfun : c = fun i : Fin N ↦ w[i.val]'(by omega) :=
      List.ofFn_inj.mp ((List.editDist_eq_zero.mp hed0).trans hofFn.symm)
    rw [← hfun, hammingDist_self]; omega
  · have hed1 : List.editDist (List.ofFn c) w = 1 := by omega
    rw [hed1, List.hasEditSeq_succ_iff] at hseq; obtain ⟨v, hstep, hv⟩ := hseq
    rw [List.hasEditSeq_zero_iff] at hv; subst hv
    obtain ⟨idx, hidx⟩ := exists_unique_diff_of_singleEditStep_of_length_eq hstep (by simp [hlen])
    by_cases hlt : idx < N
    · refine (Finset.card_le_card (t := ({⟨idx, hlt⟩} : Finset (Fin N))) ?_).trans (by simp)
      intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]
      by_contra hne
      have heq_i := hidx i.val (by simp) (by omega) (fun h ↦ hne (Fin.ext h))
      rw [List.getElem_ofFn] at heq_i; exact hi.2 heq_i
    · refine (Finset.card_le_card (t := (∅ : Finset (Fin N))) ?_).trans (by simp)
      intro i hi; rw [Finset.mem_filter] at hi
      have heq_i := hidx i.val (by simp) (by omega) (by have := i.isLt; omega)
      rw [List.getElem_ofFn] at heq_i; exact False.elim (hi.2 heq_i)

private lemma map_ofFn {N : ℕ} {α β : Type*} (f : α → β) (c : Fin N → α) :
    (List.ofFn c).map f = List.ofFn (f ∘ c) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- **Single-edit-error correction for Construction III**: if every pair of distinct codewords in
$C \subseteq \Sigma_{\mathrm{DNA}}^N$ has Hamming distance at least $3$, then for any
$(a, b) \in \mathbb{Z}_N \times \mathbb{Z}_4$, the VT-intersected DNA code
$\mathcal{C}_{a,b} = \mathrm{vtIntersectDNACode}(C, a, b)$ corrects any single edit error
(deletion, insertion, or substitution): no word $w \in \Sigma_{\mathrm{DNA}}^*$ is within
Levenshtein edit distance $1$ of two distinct codewords in $\mathcal{C}_{a,b}$. -/
theorem vtIntersectDNACode_single_edit_unique {N : ℕ} {C : Finset (Fin N → DNABase)}
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 3 ≤ hammingDist c₁ c₂)
    (a : ZMod N) (b : ZMod 4) {c₁ c₂ : Fin N → DNABase}
    (hc₁ : c₁ ∈ vtIntersectDNACode C a b) (hc₂ : c₂ ∈ vtIntersectDNACode C a b)
    (w : List DNABase) (hed₁ : List.editDist (List.ofFn c₁) w ≤ 1)
    (hed₂ : List.editDist (List.ofFn c₂) w ≤ 1) : c₁ = c₂ := by
  obtain ⟨hc₁_C, hc₁_vt⟩ := mem_vtIntersectDNACode.mp hc₁
  obtain ⟨hc₂_C, hc₂_vt⟩ := mem_vtIntersectDNACode.mp hc₂
  by_cases hlen : w.length = N
  · let wFn : Fin N → DNABase := fun i ↦ w[i.val]'(by omega)
    have hd₁ : hammingDist c₁ wFn ≤ 1 :=
      hammingDist_le_one_of_editDist_ofFn_le_one c₁ w hlen hed₁
    have hd₂ : hammingDist c₂ wFn ≤ 1 :=
      hammingDist_le_one_of_editDist_ofFn_le_one c₂ w hlen hed₂
    by_contra hne; have h3 := hd c₁ hc₁_C c₂ hc₂_C hne
    have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ wFn + hammingDist c₂ wFn := by
      simpa [hammingDist_comm wFn c₂] using hammingDist_triangle c₁ wFn c₂
    omega
  · have hlen₁ : (List.ofFn c₁).length ≠ w.length := by simpa using Ne.symm hlen
    have hlen₂ : (List.ofFn c₂).length ≠ w.length := by simpa using Ne.symm hlen
    have hins₁ := hasInsdelSeq_one_map_of_editDist_le_one_of_length_ne dnaFin4Equiv hed₁ hlen₁
    have hins₂ := hasInsdelSeq_one_map_of_editDist_le_one_of_length_ne dnaFin4Equiv hed₂ hlen₂
    rw [map_ofFn] at hins₁ hins₂
    have heq_comp :=
      (Set.isInsdelCorrecting_def _ 1).mp (Coding.isInsdelCorrecting_tenengoltsCode N 4 a b)
      (dnaFin4Equiv ∘ c₁) hc₁_vt (dnaFin4Equiv ∘ c₂) hc₂_vt (w.map dnaFin4Equiv) hins₁ hins₂
    funext i; exact dnaFin4Equiv.injective (congrFun heq_comp i)

/-- Corollary for Construction III applied to $\mathcal{C}_e$: when $\pi$ is injective,
`vtIntersectDNACode (codeCe r n t eIdx π) a b` corrects any single edit error (deletion, insertion,
or substitution). -/
theorem vtIntersectDNACode_codeCe_single_edit_unique {F : Type*} [Field F] [Fintype F]
    {r n t : ℕ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    (a : ZMod ((n + 4) * t)) (b : ZMod 4) {c₁ c₂ : Fin ((n + 4) * t) → DNABase}
    (hc₁ : c₁ ∈ vtIntersectDNACode (codeCe r n t eIdx π) a b)
    (hc₂ : c₂ ∈ vtIntersectDNACode (codeCe r n t eIdx π) a b) (w : List DNABase)
    (hed₁ : List.editDist (List.ofFn c₁) w ≤ 1)
    (hed₂ : List.editDist (List.ofFn c₂) w ≤ 1) : c₁ = c₂ :=
  vtIntersectDNACode_single_edit_unique
    (fun _ hw₁ _ hw₂ hne ↦ three_le_hammingDist_of_mem_codeCe hπ_inj hw₁ hw₂ hne)
    a b hc₁ hc₂ w hed₁ hed₂

/-- **Construction III unified existence theorem (`main.tex:372–382`)**: given $\ell \ge 3$,
$0 < \varepsilon < 0.5$, $2 \le n$, $(1/\varepsilon^2)\log_e n < n$, a finite field $F$, $r > 0$,
and $|F| \le |S|$, setting $t = \frac{|F|^r - 1}{|F| - 1}$ and $N = (n + 4) t$, there exist
`eIdx`, `π`, and VT parameters $(a_0, b_0) \in \mathbb{Z}_N \times \mathbb{Z}_4$ such that
$\mathcal{C}_{a_0, b_0} = \mathcal{C}_e \cap \mathrm{T}_{a_0, b_0}(N; 4)$ is nonempty, $3$-SSA,
$\ell$-run-length limited, GC-$\varepsilon$-globally balanced, single-edit-error correcting,
satisfies $|F|^{t - r} \le 4 N\,|\mathcal{C}_{a_0, b_0}|$, and satisfies
$\mathrm{rate}(\mathcal{C}_e) - \frac{2 + \log_2 N}{N} \le \mathrm{rate}(\mathcal{C}_{a_0, b_0})$.
-/
theorem exists_constructionIII_vtIntersectDNACode {F : Type*} [Field F] [Fintype F]
    {ℓ n r : ℕ} {ε : ℝ}
    (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) (hr : 0 < r)
    (hcard : Fintype.card F ≤ (extendedSet ℓ ε n (by omega)).card) :
    let t := ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)
    let N := (n + 4) * t
    ∃ (eIdx : Fin t ≃ Projectivization F (Fin r → F))
      (π : F → Fin (n + 4) → DNABase) (a₀ : ZMod N) (b₀ : ZMod 4),
      let C_ab := vtIntersectDNACode (codeCe r n t eIdx π) a₀ b₀
      C_ab.Nonempty ∧
      IsSSACode 3 (C_ab : Set (Fin N → DNABase)) ∧
      IsRunLengthLimitedCode ℓ (C_ab : Set (Fin N → DNABase)) ∧
      IsGCGloballyBalancedCode ε (C_ab : Set (Fin N → DNABase)) ∧
      (∀ c₁ ∈ C_ab, ∀ c₂ ∈ C_ab, ∀ w : List DNABase,
        List.editDist (List.ofFn c₁) w ≤ 1 → List.editDist (List.ofFn c₂) w ≤ 1 → c₁ = c₂) ∧
      (Fintype.card F) ^ (t - r) ≤ (4 * N) * C_ab.card ∧
      codeRate N (codeCe r n t eIdx π) - (2 + Real.logb 2 (N : ℝ)) / (N : ℝ) ≤
        codeRate N C_ab := by
  dsimp only
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  obtain ⟨eIdx, π, hπ_inj, -, hSSA, hRLL, hGC, -, -, hcard_Ce, -⟩ :=
    exists_constructionII_codeCe hℓ hε hε_half hn2 hn_log hr hcard
  have hrt : r ≤ ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) := by
    rw [← card_projectivization_fin_eq_div (F := F) r]
    exact le_card_projectivization_fin r
  have ht : 0 < ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) := lt_of_lt_of_le hr hrt
  have hN : 0 < (n + 4) * (((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)) :=
    Nat.mul_pos (by omega) ht
  obtain ⟨a₀, b₀, hab_nat, _⟩ := exists_le_mul_card_vtIntersectDNACode hN (codeCe r n _ eIdx π)
  have hCe_ne : (codeCe r n _ eIdx π).Nonempty := codeCe_nonempty r n _ eIdx π
  have hvt_ne : (vtIntersectDNACode (codeCe r n _ eIdx π) a₀ b₀).Nonempty := by
    refine Finset.card_pos.mp ?_
    by_contra h0
    have h0' : (vtIntersectDNACode (codeCe r n _ eIdx π) a₀ b₀).card = 0 := by omega
    rw [h0', mul_zero] at hab_nat; exact absurd hCe_ne.card_pos (by omega)
  exact ⟨eIdx, π, a₀, b₀, hvt_ne,
    (isSSACode_def 3 _).mpr fun c hc ↦
      (isSSACode_def 3 _).mp hSSA c (vtIntersectDNACode_subset _ a₀ b₀ hc),
    (isRunLengthLimitedCode_def ℓ _).mpr fun c hc ↦
      (isRunLengthLimitedCode_def ℓ _).mp hRLL c (vtIntersectDNACode_subset _ a₀ b₀ hc),
    (isGCGloballyBalancedCode_def ε _).mpr fun c hc ↦
      (isGCGloballyBalancedCode_def ε _).mp hGC c (vtIntersectDNACode_subset _ a₀ b₀ hc),
    fun _ hc₁ _ hc₂ _ hed₁ hed₂ ↦
      vtIntersectDNACode_codeCe_single_edit_unique hπ_inj a₀ b₀ hc₁ hc₂ _ hed₁ hed₂,
    hcard_Ce ▸ hab_nat,
    codeRate_sub_le_of_card_le_four_mul hN hCe_ne hvt_ne hab_nat⟩

end Papers.arxiv_2307_00221

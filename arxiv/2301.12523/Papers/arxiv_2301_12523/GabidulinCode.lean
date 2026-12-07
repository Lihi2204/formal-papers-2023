module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.FieldTheory.Finite.MooreMatrix
public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.InformationTheory.Coding.GabidulinDual
public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2301_12523.Preliminaries
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.FieldTheory.Finite.Basic

/-!
# Linearized ($q$-)Polynomials and Gabidulin Codes

This module formalizes Section 4.1 of Ndiaye--Kidoudou--Kalachi (*Generalized
Subspace Subcodes in the Rank Metric*, `arXiv:2301.12523v2`) on canonical `PaperLib` and
`TauCeti` carriers:

1. **Frobenius powers and the non-commutative $q$-polynomial ring $\mathcal{P}_{q^m}$**:
   - `frobPow`: the $i$-th $q$-Frobenius power $x^{[i]} = x^{q^i}$ ($q = |F|$) via
     `FiniteField.frobeniusAlgHom`, with composition law `frobPow_add` and periodicity
     `frobPow_finrank_eq_self` ($x^{[m]} = x$ for $m = [L : F]$).
   - `QPolyRing` (transparent alias of `RankMetric.QPoly F L`, the Ore-extension ring
     $\mathcal{P}_{q^m}$ under addition and composition), `RankMetric.qPolyLT`,
     `RankMetric.evalQPoly`, and the root-dimension bound `finrank_ker_evalQPoly_le`.
2. **Gabidulin codes, Moore generator matrix, MRD property, unique decoding radius, and dual
   Gabidulin parity-check matrices**:
   - `gabidulinCode` (re-export of `RankMetric.gabidulinCode`),
     `mem_gabidulinCode_iff_qPolyLT`, and `mem_gabidulinCode_iff_natDegree_lt`.
   - `gabidulinGenMat` (re-export of `FiniteField.mooreMatrix`),
     `isGeneratorMatrix_gabidulinGenMat`, and `finrank_gabidulinCode`.
   - `rankMinDist_gabidulinCode`, `isMRD_gabidulinCode`, and unique decoding up to
     $\tau_{\max} = \lfloor (n - k)/2 \rfloor$ (`eq_of_vectorRankDist_le_gabidulinCode`).
   - `exists_gabidulin_parityCheckMat`: existence of an $F$-linearly independent vector
     $\mathbf{h} = (h_1, \dots, h_n)$ with $\mathrm{Gab}_k(\mathbf{g})^\perp =
     \mathrm{Gab}_{n-k}(\mathbf{h})$ and Moore parity-check matrix
     $(h_j^{[i]})_{0 \le i \le d-2,\, 1 \le j \le n}$, plus the concrete `[3, 2, 2]`-MRD
     witness `exists_gabidulinCode_witness` over $\mathbb{F}_8 / \mathbb{F}_2$.

## Main declarations

* `frobPow`, `frobPow_eq_pow`, `frobPow_add`, `frobPow_finrank_eq_self`, `frobPow_bijective`
* `QPolyRing`, `finrank_ker_evalQPoly_le`
* `gabidulinCode`, `mem_gabidulinCode_iff_qPolyLT`, `mem_gabidulinCode_iff_natDegree_lt`,
  `gabidulinGenMat`, `isGeneratorMatrix_gabidulinGenMat`, `finrank_gabidulinCode`
* `rankMinDist_gabidulinCode`, `isMRD_gabidulinCode`, `eq_of_vectorRankDist_le_gabidulinCode`,
  `exists_gabidulin_parityCheckMat`, `exists_gabidulinCode_witness`

## Source correspondence

* `Geralized_suspace_subcode.tex` (`arXiv:2301.12523v2`),
  Section 4.1, lines 520–546.
-/

public section

namespace Papers.arxiv_2301_12523

open scoped Matrix
open TauCeti

/-! ### 1. Frobenius Powers on Field Extensions -/

section FrobeniusPower

variable (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Algebra F L]

/-- The `i`-th `q`-Frobenius power `x^[i] = x ^ (Nat.card F ^ i)` on an extension field `L / F`,
implemented via `FiniteField.frobeniusAlgHom`. -/
noncomputable def frobPow (i : ℕ) (x : L) : L :=
  ((FiniteField.frobeniusAlgHom F L) ^ i) x

/-- Unfolding characterization of `frobPow`. -/
lemma frobPow_def (i : ℕ) (x : L) :
    frobPow F i x = ((FiniteField.frobeniusAlgHom F L) ^ i) x := by
  unfold frobPow; rfl

/-- Power-formula characterization of `frobPow`: `frobPow F i x = x ^ (Nat.card F ^ i)`. -/
lemma frobPow_eq_pow (i : ℕ) (x : L) : frobPow F i x = x ^ (Nat.card F ^ i) :=
  TauCeti.FiniteField.frobeniusAlgHom_pow_apply F L i x

/-- `Fintype.card` power formula for `frobPow`. -/
lemma frobPow_eq_fintypeCard_pow (i : ℕ) (x : L) :
    frobPow F i x = x ^ (Fintype.card F ^ i) := by
  rw [frobPow_eq_pow, Nat.card_eq_fintype_card]

/-- The `0`-th Frobenius power is the identity. -/
@[simp, grind =]
lemma frobPow_zero (x : L) : frobPow F 0 x = x := by
  rw [frobPow_def, pow_zero]; rfl

/-- The `1`-st Frobenius power is `x ^ Nat.card F`. -/
lemma frobPow_one (x : L) : frobPow F 1 x = x ^ Nat.card F := by
  rw [frobPow_eq_pow, pow_one]

/-- Composition law for Frobenius powers: `x^[i + j] = (x^[j])^[i]`. -/
lemma frobPow_add (i j : ℕ) (x : L) :
    frobPow F (i + j) x = frobPow F i (frobPow F j x) := by
  simp only [frobPow_eq_pow, ← pow_mul, Nat.pow_add, mul_comm]

/-- Iterated composition law `x^[i + j] = (x^[i])^[j]`. -/
lemma frobPow_add_comm (i j : ℕ) (x : L) :
    frobPow F (i + j) x = frobPow F j (frobPow F i x) := by
  rw [Nat.add_comm, frobPow_add]

/-- Frobenius power of `0` is `0`. -/
@[simp, grind =]
lemma frobPow_zero_val (i : ℕ) : frobPow F i (0 : L) = 0 := by
  rw [frobPow_def]; exact map_zero ((FiniteField.frobeniusAlgHom F L) ^ i)

/-- Frobenius power of `1` is `1`. -/
@[simp, grind =]
lemma frobPow_one_val (i : ℕ) : frobPow F i (1 : L) = 1 := by
  rw [frobPow_def]; exact map_one ((FiniteField.frobeniusAlgHom F L) ^ i)

/-- Frobenius power preserves multiplication. -/
@[simp]
lemma frobPow_mul_val (i : ℕ) (x y : L) :
    frobPow F i (x * y) = frobPow F i x * frobPow F i y := by
  rw [frobPow_def, frobPow_def, frobPow_def]
  exact map_mul ((FiniteField.frobeniusAlgHom F L) ^ i) x y

/-- Frobenius power preserves addition on any extension field `L / F`. -/
@[simp]
lemma frobPow_add_val (i : ℕ) (x y : L) :
    frobPow F i (x + y) = frobPow F i x + frobPow F i y := by
  rw [frobPow_def, frobPow_def, frobPow_def]
  exact map_add ((FiniteField.frobeniusAlgHom F L) ^ i) x y

/-- Frobenius power preserves negation. -/
@[simp]
lemma frobPow_neg_val (i : ℕ) (x : L) :
    frobPow F i (-x) = -frobPow F i x := by
  rw [frobPow_def, frobPow_def]
  exact map_neg ((FiniteField.frobeniusAlgHom F L) ^ i) x

/-- Frobenius power preserves subtraction. -/
@[simp]
lemma frobPow_sub_val (i : ℕ) (x y : L) :
    frobPow F i (x - y) = frobPow F i x - frobPow F i y := by
  rw [frobPow_def, frobPow_def, frobPow_def]
  exact map_sub ((FiniteField.frobeniusAlgHom F L) ^ i) x y

/-- Elements of the base field `F` are fixed by every `q`-Frobenius power. -/
@[simp]
lemma frobPow_algebraMap (i : ℕ) (c : F) :
    frobPow F i (algebraMap F L c) = algebraMap F L c := by
  rw [frobPow_def]
  exact AlgHom.commutes ((FiniteField.frobeniusAlgHom F L) ^ i) c

/-- Frobenius power is `F`-linear with respect to scalar multiplication. -/
@[simp]
lemma frobPow_smul_val (i : ℕ) (c : F) (x : L) :
    frobPow F i (c • x) = c • frobPow F i x := by
  rw [frobPow_def, frobPow_def]
  exact map_smul ((FiniteField.frobeniusAlgHom F L) ^ i) c x

/-- Frobenius power vanishes if and only if the input is `0`. -/
@[simp]
lemma frobPow_eq_zero_iff (i : ℕ) {x : L} : frobPow F i x = 0 ↔ x = 0 := by
  rw [frobPow_eq_pow, pow_eq_zero_iff (Nat.ne_of_gt (Nat.pow_pos Nat.card_pos))]

/-- Every `q`-Frobenius power on an extension field `L / F` is injective. -/
theorem frobPow_injective (i : ℕ) : Function.Injective (frobPow F i : L → L) := by
  intro x y hxy
  have hsub : frobPow F i (x - y) = 0 := by rw [frobPow_sub_val, hxy, sub_self]
  exact sub_eq_zero.mp ((frobPow_eq_zero_iff F i).mp hsub)

/-- Over a finite extension `L / F`, every `q`-Frobenius power is bijective. -/
theorem frobPow_bijective [Finite L] (i : ℕ) : Function.Bijective (frobPow F i : L → L) :=
  Finite.injective_iff_bijective.mp (frobPow_injective F i)

/-- Over a finite extension `L / F` of degree `m = Module.finrank F L`, the `m`-th Frobenius
power is the identity (`x^[m] = x`). -/
@[simp]
theorem frobPow_finrank_eq_self [FiniteDimensional F L] (x : L) :
    frobPow F (Module.finrank F L) x = x := by
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  have : Fintype L := Fintype.ofFinite L
  rw [frobPow_eq_pow, ← Module.natCard_eq_pow_finrank (K := F) (V := L), Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

/-- Reducing the Frobenius exponent modulo `Module.finrank F L`. -/
lemma frobPow_mod_finrank [FiniteDimensional F L] (i : ℕ) (x : L) :
    frobPow F (i % Module.finrank F L) x = frobPow F i x := by
  have hdiv : Module.finrank F L * (i / Module.finrank F L) + i % Module.finrank F L = i :=
    Nat.div_add_mod i (Module.finrank F L)
  conv_rhs => rw [← hdiv, frobPow_add_comm]
  generalize i / Module.finrank F L = q
  induction q with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, frobPow_add, frobPow_finrank_eq_self, ih]

end FrobeniusPower

/-! ### 2. Non-Commutative Ring $\mathcal{P}_{q^m}$ and Gabidulin Codes -/

section GabidulinCodes

/-- The non-commutative ring $\mathcal{P}_{q^m}$ of $q$-linearized polynomials over $L / F$ under
addition and composition, realized by `RankMetric.QPoly F L`. -/
abbrev QPolyRing (F L : Type*) [Field F] [Fintype F] [Field L] [Algebra F L] :=
  RankMetric.QPoly F L

/-- Root-dimension bound for nonzero $q$-polynomials in $\mathcal{P}_{q^m}$, recalled from
`RankMetric.finrank_ker_evalQPoly_le`. -/
theorem finrank_ker_evalQPoly_le {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    [FiniteDimensional F L] {P : QPolyRing F L} (hP : P ≠ 0) :
    Module.finrank F (LinearMap.ker (RankMetric.evalQPoly F L P)) ≤ P.natDegree :=
  RankMetric.finrank_ker_evalQPoly_le F L hP

variable (F : Type*) [Field F] [Fintype F] {L ι : Type*} [Field L] [Algebra F L]

/-- The `[|ι|, k]`-Gabidulin code `Gab_k(g)` over `L / F`, realized by `RankMetric.gabidulinCode`.
-/
noncomputable abbrev gabidulinCode (g : ι → L) (k : ℕ) : TauCeti.LinearCode L ι :=
  RankMetric.gabidulinCode F g k

/-- Membership characterization of `gabidulinCode` via `q`-polynomials of `q`-degree `< k`
in `QPolyRing F L` (Section 4.1 Definition, lines 524–527). -/
theorem mem_gabidulinCode_iff_qPolyLT {g : ι → L} {k : ℕ} {c : ι → L} :
    c ∈ gabidulinCode F g k ↔
      ∃ P ∈ RankMetric.qPolyLT F L k, ∀ i, RankMetric.evalQPoly F L P (g i) = c i :=
  RankMetric.mem_gabidulinCode_iff_qPolyLT F L

/-- Membership characterization of `gabidulinCode` via `q`-degree `< k` (`0 < k`), matching
Section 4.1 Definition (lines 524–527). -/
theorem mem_gabidulinCode_iff_natDegree_lt {g : ι → L} {k : ℕ} (hk : 0 < k) {c : ι → L} :
    c ∈ gabidulinCode F g k ↔
      ∃ P : QPolyRing F L, P.natDegree < k ∧ ∀ i, RankMetric.evalQPoly F L P (g i) = c i := by
  rw [mem_gabidulinCode_iff_qPolyLT]
  exact exists_congr fun P ↦ and_congr_left fun _ ↦
    RankMetric.mem_qPolyLT_iff_natDegree_lt F L hk

/-- The `k × n` Moore generator matrix `(g_j^[i])_{0 ≤ i < k, 0 ≤ j < n}` of `Gab_k(g)`, realized
by `FiniteField.mooreMatrix`. -/
abbrev gabidulinGenMat {n : ℕ} (g : Fin n → L) (k : ℕ) : Matrix (Fin k) (Fin n) L :=
  FiniteField.mooreMatrix F L k g

/-- Entrywise formula for `gabidulinGenMat` in terms of `frobPow`. -/
lemma gabidulinGenMat_apply_eq_frobPow {n : ℕ} (g : Fin n → L) (k : ℕ)
    (i : Fin k) (j : Fin n) :
    gabidulinGenMat F g k i j = frobPow F i.val (g j) := by
  dsimp only [gabidulinGenMat]
  rw [FiniteField.mooreMatrix_apply, frobPow_eq_fintypeCard_pow]

/-- `gabidulinGenMat F g k` is a generator matrix of `gabidulinCode F g k` (Section 4.1,
lines 529–534). -/
theorem isGeneratorMatrix_gabidulinGenMat {n : ℕ} (g : Fin n → L) (k : ℕ) :
    (gabidulinCode F g k).IsGeneratorMatrix (gabidulinGenMat F g k) :=
  RankMetric.isGeneratorMatrix_mooreMatrix F k g

/-- The `L`-dimension of `gabidulinCode F g k` is `k` when `g` is `F`-linearly independent and
`k ≤ |ι|`. -/
theorem finrank_gabidulinCode [FiniteDimensional F L] [Fintype ι] {g : ι → L}
    (hg : LinearIndependent F g) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank L (gabidulinCode F g k) = k :=
  RankMetric.finrank_gabidulinCode hg hk

/-- The minimum rank distance of `gabidulinCode F g k` is `|ι| - k + 1` for `1 ≤ k ≤ |ι|`
(Section 4.1, line 535). -/
theorem rankMinDist_gabidulinCode [FiniteDimensional F L] [Fintype ι] {g : ι → L}
    (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    RankMetric.rankMinDist F L (gabidulinCode F g k) = Fintype.card ι - k + 1 :=
  RankMetric.rankMinDist_gabidulinCode F L hg hk1 hkn

/-- `gabidulinCode F g k` is Maximum Rank Distance (MRD) for `1 ≤ k ≤ |ι|` and `F`-linearly
independent `g` (Section 4.1, line 535). -/
theorem isMRD_gabidulinCode [FiniteDimensional F L] [Fintype ι] {g : ι → L}
    (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    IsMRD F L (gabidulinCode F g k : Set (ι → L)) := by
  have hle : Fintype.card ι ≤ Module.finrank F L := hg.fintype_card_le_finrank
  rw [isMRD_linear_iff_of_le hle]
  have hdim := finrank_gabidulinCode F hg hkn
  have hne : gabidulinCode F g k ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  have hd := rankMinDist_gabidulinCode F hg hk1 hkn
  exact ⟨hne, by omega⟩

/-- **Unique decoding up to $\tau_{\max} = \lfloor (n - k) / 2 \rfloor$** (Section 4.1, line 535):
any word `y` has at most one codeword of `gabidulinCode F g k` within rank distance
`(Fintype.card ι - k) / 2`. -/
theorem eq_of_vectorRankDist_le_gabidulinCode [Fintype ι] {g : ι → L}
    (hg : LinearIndependent F g) {k : ℕ} (hkn : k ≤ Fintype.card ι)
    {y c₁ c₂ : ι → L} (hc₁ : c₁ ∈ gabidulinCode F g k) (hc₂ : c₂ ∈ gabidulinCode F g k)
    (hd₁ : RankMetric.vectorRankDist F L y c₁ ≤ (Fintype.card ι - k) / 2)
    (hd₂ : RankMetric.vectorRankDist F L y c₂ ≤ (Fintype.card ι - k) / 2) :
    c₁ = c₂ := by
  have hwt : RankMetric.rankWeight F L g = Fintype.card ι :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent F g).mpr hg
  exact RankMetric.eq_of_vectorRankDist_le_gabidulinCode F hkn hwt (Nat.mul_div_le _ 2)
    hc₁ hc₂ hd₁ hd₂

/-- **Existence of a Gabidulin parity-check matrix** (Section 4.1, lines 538–545): for `1 ≤ k < n`
and `F`-linearly independent `g : Fin n → L`, there exists an `F`-linearly independent vector
`h : Fin n → L` such that `(gabidulinCode F g k)ᗮ = gabidulinCode F h (n - k)` and the Moore
matrix `gabidulinGenMat F h (n - k)` is a parity-check matrix of `gabidulinCode F g k`. -/
theorem exists_gabidulin_parityCheckMat [FiniteDimensional F L] {n k : ℕ} {g : Fin n → L}
    (hg : LinearIndependent F g) (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ h : Fin n → L,
      LinearIndependent F h ∧
      (gabidulinCode F g k).euclideanDual = gabidulinCode F h (n - k) ∧
      (gabidulinCode F g k).IsParityCheckMatrix (gabidulinGenMat F h (n - k)) := by
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  have hwt : RankMetric.rankWeight F L g = Fintype.card (Fin n) :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent F g).mpr hg
  rw [Fintype.card_fin] at hwt
  obtain ⟨h, hh_wt, hdual⟩ := RankMetric.exists_euclideanDual_gabidulinCode_eq_fin F hk1 hkn hwt
  have hh_li : LinearIndependent F h :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent F h).mp (by simpa using hh_wt)
  exact ⟨h, hh_li, hdual, RankMetric.isParityCheckMatrix_mooreMatrix_of_euclideanDual_eq F hdual⟩

/-- Joint non-vacuity witness for Section 4.1: over `F = ZMod 2` and `L = GaloisField 2 3`,
there exist `F`-linearly independent vectors `g, h : Fin 3 → L` such that `gabidulinCode F g 2`
is a `[3, 2, 2]`-MRD code with dual `gabidulinCode F h 1` and parity-check matrix
`gabidulinGenMat F h 1`. -/
theorem exists_gabidulinCode_witness :
    ∃ (g h : Fin 3 → GaloisField 2 3),
      LinearIndependent (ZMod 2) g ∧
      LinearIndependent (ZMod 2) h ∧
      Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      Module.finrank (GaloisField 2 3) (gabidulinCode (ZMod 2) g 2) = 2 ∧
      RankMetric.rankMinDist (ZMod 2) (GaloisField 2 3) (gabidulinCode (ZMod 2) g 2) = 2 ∧
      IsMRD (ZMod 2) (GaloisField 2 3)
        (gabidulinCode (ZMod 2) g 2 : Set (Fin 3 → GaloisField 2 3)) ∧
      (gabidulinCode (ZMod 2) g 2).euclideanDual = gabidulinCode (ZMod 2) h 1 ∧
      (gabidulinCode (ZMod 2) g 2).IsParityCheckMatrix (gabidulinGenMat (ZMod 2) h 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E, _, _, _, _, b, _, hfinE, _, _, _, _, hb_wt, _, _, _, _⟩ :=
    RankMetric.exists_gabidulinCode_euclideanDual_witness_zmod_two
  have hcardE : Nat.card E = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, @Module.card_eq_pow_finrank (K := ZMod 2) (V := E), hfinE,
      ZMod.card]
  let e : E ≃ₐ[ZMod 2] GaloisField 2 3 := GaloisField.algEquivGaloisField 2 3 hcardE
  have hb_li : LinearIndependent (ZMod 2) b :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent (ZMod 2) b).mp
      (by simpa [Fintype.card_fin] using hb_wt)
  let g : Fin 3 → GaloisField 2 3 := e ∘ b
  have hg : LinearIndependent (ZMod 2) g := hb_li.map' e.toLinearMap e.toLinearEquiv.ker
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by norm_num : (3 : ℕ) ≠ 0)
  obtain ⟨h, hh, hdual, hpc⟩ :=
    exists_gabidulin_parityCheckMat (ZMod 2) hg (by omega : 1 ≤ 2) (by omega : 2 < 3)
  refine ⟨g, h, hg, hh, hm, finrank_gabidulinCode (ZMod 2) hg (by simp), ?_,
    isMRD_gabidulinCode (ZMod 2) hg (by omega : 1 ≤ 2) (by simp),
    by simpa using hdual, by simpa using hpc⟩
  simpa [Fintype.card_fin] using
    rankMinDist_gabidulinCode (ZMod 2) hg (by omega : 1 ≤ 2) (by simp)

end GabidulinCodes

end Papers.arxiv_2301_12523

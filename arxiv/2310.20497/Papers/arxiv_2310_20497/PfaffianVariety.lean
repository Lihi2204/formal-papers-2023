module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco Mora, "On the matrix code of
   quadratic relationships for a Goppa code", arXiv:2310.20497 (v2),
   https://arxiv.org/abs/2310.20497. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20497.CanonicalBasis
public import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.KrullDimension

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Section 4 Pfaffian Variety of a Binary Degree-2 Goppa Code

This module formalizes the Pfaffian variety subsection of Section 4 of `arXiv:2310.20497v2`:
the characteristic-$2$ presentation of the rank-$2$ Pfaffian ideals $\mathcal{P}_2(\mathbf{M})$ and
$\mathcal{P}_2^+(\mathbf{M})$, the four-parameter skew-symmetric matrix family $\mathbf{A}(\lambda)$
spanned by two Type 3 and two Type 5 relationship matrices, its $4 \times 4$ Pfaffian and
determinant identities, its three-degree-of-freedom rank-$\le 2$ solution locus, and
**Proposition 4.1** establishing $\dim \mathcal{V}(\mathcal{P}_2^+(\mathbf{M})) \ge 3$ across all
canonical Krull-dimension models (coordinate-ring quotient, Zariski prime spectrum, and classical
affine zero locus over the algebraic closure $\overline{E}$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20497.pfaffian2Ideal_charP_two_eq`,
  `Papers.arxiv_2310_20497.exists_pfaffian2PlusIdeal_eq_sup_span_linear`: characteristic-$2$
  three-term Pfaffian generator presentation of $\mathcal{P}_2(\mathbf{M})$ and augmented linear
  generator presentation of $\mathcal{P}_2^+(\mathbf{M})$.
* `Papers.arxiv_2310_20497.varietyCoreCoords`,
  `Papers.arxiv_2310_20497.varietyCoreMatrix`,
  `Papers.arxiv_2310_20497.topFourEmb`,
  `Papers.arxiv_2310_20497.varietyMatrixCoords`,
  `Papers.arxiv_2310_20497.varietyMatrixFamily`: the $4 \times 4$ core matrix and $2m \times 2m$
  parametrized matrix family $\mathbf{A}(\lambda)$.
* `Papers.arxiv_2310_20497.pfaffian_varietyCoreMatrix`,
  `Papers.arxiv_2310_20497.det_varietyCoreMatrix`,
  `Papers.arxiv_2310_20497.rank_varietyMatrixFamily_le_two_iff`,
  `Papers.arxiv_2310_20497.injective_varietyMatrixFamily`,
  `Papers.arxiv_2310_20497.varietyMatrixFamily_mem_quadraticRelMatrixCode`: Pfaffian and
  determinant formulas, rank-$\le 2$ characterization, $\lambda$-injectivity when $\gamma_2 \ne 0$,
  membership in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$, and explicit $3$-parameter rank-$2$
  solutions.
* `Papers.arxiv_2310_20497.three_le_ringKrullDim_quotient_pfaffian2PlusIdeal`,
  `Papers.arxiv_2310_20497.three_le_topologicalKrullDim_primeSpectrum_pfaffian2PlusIdeal`,
  `Papers.arxiv_2310_20497.three_le_topologicalKrullDim_pfaffianVariety`,
  `Papers.arxiv_2310_20497.three_le_topologicalKrullDim_pfaffianVariety_of_pos_dim`,
  `Papers.arxiv_2310_20497.three_le_topologicalKrullDim_pfaffianVariety_canonicalBasis`:
  Proposition 4.1 lower bound $\dim \mathcal{V}(\mathcal{P}_2^+(\mathbf{M})) \ge 3$ for any ordered
  basis of $(\mathscr{G}(\mathbf{x}, \Gamma)^\perp)_E$ (with $2 \le m$, or automatically from
  positive code dimension $2m < n$ and injective support).
* `Papers.arxiv_2310_20497.three_le_topologicalKrullDim_pfaffianVariety_gf8_witness`: concrete
  non-vacuity instantiation on the $[8, 2]_2$ binary square-free degree-$2$ Goppa code over
  $\mathbb{F}_8$.

## Source correspondence

* `main.tex` (`arXiv:2310.20497v2`, Section 4):
  `\label{prop: variety}` (L604–606, L829–871), `\label{eq: pfaffian_ideal}` (L808–813),
  `\label{eq: pfaffian_ideal+}` (L816–820), and L824–874.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2310_20497

open TauCeti InformationTheory

/-! ### Characteristic-2 presentation of rank-2 Pfaffian ideals -/

section PfaffianIdealsCharTwo

private lemma genericSkewMatrix_eq_ofStrictUpper (R : Type*) [CommRing R] (s : ℕ) :
    genericSkewMatrix R s = Matrix.ofStrictUpper MvPolynomial.X := by
  have h := map_aeval_genericSkewMatrix (R := R)
    (Matrix.isAlternating_ofStrictUpper
      (MvPolynomial.X : StrictUpperIndex s → MvPolynomial (StrictUpperIndex s) R))
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun h i) j
  simpa [coordsOfSkew_ofStrictUpper, MvPolynomial.aeval_X_left_apply] using hij

/-- In characteristic `2`, the rank-`2` Pfaffian ideal `pfaffian2Ideal R s` ($\mathcal{P}_2(M)$) is
generated by the unsigned three-term quadratic Pfaffians
$m_{i,j} m_{k,l} + m_{i,k} m_{j,l} + m_{i,l} m_{j,k}$ over all $i < j < k < l$ in `Fin s`. -/
theorem pfaffian2Ideal_charP_two_eq (R : Type*) [CommRing R] [CharP R 2] (s : ℕ) :
    pfaffian2Ideal R s =
      Ideal.span (Set.range fun f : Fin (2 * 2) ↪o Fin s ↦
        MvPolynomial.X ⟨(f 0, f 1), f.strictMono (by decide)⟩ *
          MvPolynomial.X ⟨(f 2, f 3), f.strictMono (by decide)⟩ +
        MvPolynomial.X ⟨(f 0, f 2), f.strictMono (by decide)⟩ *
          MvPolynomial.X ⟨(f 1, f 3), f.strictMono (by decide)⟩ +
        MvPolynomial.X ⟨(f 0, f 3), f.strictMono (by decide)⟩ *
          MvPolynomial.X ⟨(f 1, f 2), f.strictMono (by decide)⟩) := by
  rw [pfaffian2Ideal_def]
  congr 1
  ext p
  simp only [Set.mem_range]
  refine exists_congr fun f ↦ ?_
  have hpf := ((isAlternating_genericSkewMatrix R s).submatrix f).pfaffian_two
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have h02 : f 0 < f 2 := f.strictMono (by decide)
  have h13 : f 1 < f 3 := f.strictMono (by decide)
  have h03 : f 0 < f 3 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  rw [hpf]
  simp only [Matrix.submatrix_apply, genericSkewMatrix_eq_ofStrictUpper,
    Matrix.ofStrictUpper_apply, h01, h23, h02, h13, h03, h12, ↓reduceDIte, CharTwo.sub_eq_add]

/-- In characteristic `2`, `pfaffian2PlusIdeal F v` ($\mathcal{P}_2^+(M)$) decomposes as
`pfaffian2Ideal F k ⊔ Ideal.span (Set.range L)` where `L` consists of
`t = Nat.choose k 2 - Module.finrank F (quadraticRelMatrixCode F v)` linearly independent
homogeneous linear polynomials in `MvPolynomial (StrictUpperIndex k) F`. -/
theorem exists_pfaffian2PlusIdeal_eq_sup_span_linear (F : Type*) [Field F] [CharP F 2]
    {ι : Type*} {k : ℕ} (v : Fin k → ι → F) :
    ∃ L : Fin (Nat.choose k 2 - Module.finrank F (quadraticRelMatrixCode F v)) →
        MvPolynomial (StrictUpperIndex k) F,
      LinearIndependent F L ∧
      (∀ i, ∃ a : StrictUpperIndex k → F,
        L i = ∑ p : StrictUpperIndex k, MvPolynomial.C (a p) * MvPolynomial.X p) ∧
      pfaffian2PlusIdeal F v = pfaffian2Ideal F k ⊔ Ideal.span (Set.range L) := by
  obtain ⟨L₀, hli₀, hlin₀, hspan₀⟩ :=
    exists_linearIndependent_span_linearSubspaceIdeal (quadraticRelMatrixCoordSubspace F v)
  have hdim : Fintype.card (StrictUpperIndex k) -
      Module.finrank F (quadraticRelMatrixCoordSubspace F v) =
        Nat.choose k 2 - Module.finrank F (quadraticRelMatrixCode F v) := by
    rw [card_strictUpperIndex, finrank_quadraticRelMatrixCoordSubspace]
  let e : Fin (Nat.choose k 2 - Module.finrank F (quadraticRelMatrixCode F v)) ≃
      Fin (Fintype.card (StrictUpperIndex k) -
        Module.finrank F (quadraticRelMatrixCoordSubspace F v)) :=
    finCongr hdim.symm
  refine ⟨L₀ ∘ e, hli₀.comp e e.injective, fun i ↦ hlin₀ (e i), ?_⟩
  rw [pfaffian2PlusIdeal_def, hspan₀]
  congr 2
  ext f
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩

end PfaffianIdealsCharTwo

/-! ### Four-parameter matrix family $\mathbf{A}(\lambda)$ -/

section VarietyMatrixFamily

/-- Strictly upper-triangular coordinates of the $4 \times 4$ core block of
$\mathbf{A}(\lambda)$. -/
def varietyCoreCoords {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K)
    (p : StrictUpperIndex (2 * 2)) : K :=
  match p.1.1.1, p.1.2.1 with
  | 0, 1 => lam 0
  | 0, 2 => lam 2 * γ₀
  | 0, 3 => lam 2 * γ₂ + lam 3 * γ₁
  | 1, 2 => lam 2 * γ₁ + lam 3 * γ₀
  | 1, 3 => lam 3 * γ₂
  | 2, 3 => lam 1
  | _, _ => 0

/-- The $4 \times 4$ skew-symmetric core block of the parametrized matrix $\mathbf{A}(\lambda)$
(`main.tex`, L840–844). -/
def varietyCoreMatrix {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    Matrix (Fin (2 * 2)) (Fin (2 * 2)) K :=
  Matrix.ofStrictUpper (varietyCoreCoords γ₀ γ₁ γ₂ lam)

/-- Defining equation for `varietyCoreMatrix`. -/
theorem varietyCoreMatrix_def {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam = Matrix.ofStrictUpper (varietyCoreCoords γ₀ γ₁ γ₂ lam) :=
  (rfl)

/-- `varietyCoreMatrix` is alternating over any commutative ring. -/
theorem isAlternating_varietyCoreMatrix {K : Type*} [CommRing K]
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (varietyCoreMatrix γ₀ γ₁ γ₂ lam).IsAlternating :=
  Matrix.isAlternating_ofStrictUpper _

/-- Strictly upper-triangular entries of `varietyCoreMatrix`. -/
@[simp]
theorem varietyCoreMatrix_zero_one {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam 0 1 = lam 0 := by
  simp [varietyCoreMatrix, varietyCoreCoords, Matrix.ofStrictUpper_apply]

/-- `(0, 2)` entry of `varietyCoreMatrix`. -/
@[simp]
theorem varietyCoreMatrix_zero_two {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam 0 2 = lam 2 * γ₀ := by
  simp [varietyCoreMatrix, varietyCoreCoords, Matrix.ofStrictUpper_apply]

/-- `(0, 3)` entry of `varietyCoreMatrix`. -/
@[simp]
theorem varietyCoreMatrix_zero_three {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam 0 3 = lam 2 * γ₂ + lam 3 * γ₁ := by
  simp [varietyCoreMatrix, varietyCoreCoords, Matrix.ofStrictUpper_apply]

/-- `(1, 2)` entry of `varietyCoreMatrix`. -/
@[simp]
theorem varietyCoreMatrix_one_two {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam 1 2 = lam 2 * γ₁ + lam 3 * γ₀ := by
  simp [varietyCoreMatrix, varietyCoreCoords, Matrix.ofStrictUpper_apply]

/-- `(1, 3)` entry of `varietyCoreMatrix`. -/
@[simp]
theorem varietyCoreMatrix_one_three {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam 1 3 = lam 3 * γ₂ := by
  simp [varietyCoreMatrix, varietyCoreCoords, Matrix.ofStrictUpper_apply]

/-- `(2, 3)` entry of `varietyCoreMatrix`. -/
@[simp]
theorem varietyCoreMatrix_two_three {K : Type*} [CommRing K] (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam 2 3 = lam 1 := by
  simp [varietyCoreMatrix, varietyCoreCoords, Matrix.ofStrictUpper_apply]

/-- Order embedding `Fin (2 * 2) ↪o Fin (m * 2)` selecting the top-left `4 × 4` block when
`2 ≤ m`. -/
abbrev topFourEmb {m : ℕ} (h2m : 2 ≤ m) : Fin (2 * 2) ↪o Fin (m * 2) :=
  Fin.castLEOrderEmb (by omega)

/-- Underlying natural-number value of `topFourEmb h2m i`. -/
theorem val_topFourEmb {m : ℕ} (h2m : 2 ≤ m) (i : Fin (2 * 2)) :
    (topFourEmb h2m i : ℕ) = i.1 := by
  simp

/-- Strictly upper-triangular coordinates of the $2m \times 2m$ matrix $\mathbf{A}(\lambda)$,
supported on the top-left $4 \times 4$ block. -/
def varietyMatrixCoords {K : Type*} [CommRing K] (m : ℕ) (_h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) (p : StrictUpperIndex (m * 2)) : K :=
  if h : p.1.2.1 < 4 then
    varietyCoreCoords γ₀ γ₁ γ₂ lam ⟨(⟨p.1.1.1, lt_trans p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
  else 0

/-- The $2m \times 2m$ four-parameter skew-symmetric matrix family $\mathbf{A}(\lambda)$
(`main.tex`, L840–848). -/
def varietyMatrixFamily {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) : Matrix (Fin (m * 2)) (Fin (m * 2)) K :=
  Matrix.ofStrictUpper (varietyMatrixCoords m h2m γ₀ γ₁ γ₂ lam)

/-- Defining equation for `varietyMatrixFamily`. -/
theorem varietyMatrixFamily_def {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam =
      Matrix.ofStrictUpper (varietyMatrixCoords m h2m γ₀ γ₁ γ₂ lam) := (rfl)

/-- `varietyMatrixFamily` is alternating over any commutative ring. -/
theorem isAlternating_varietyMatrixFamily {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam).IsAlternating :=
  Matrix.isAlternating_ofStrictUpper _

/-- Restricting `varietyMatrixFamily` to the top-left `4 × 4` block recovers
`varietyCoreMatrix`. -/
theorem submatrix_topFourEmb_varietyMatrixFamily {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam).submatrix (topFourEmb h2m) (topFourEmb h2m) =
      varietyCoreMatrix γ₀ γ₁ γ₂ lam := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij' : topFourEmb h2m i < topFourEmb h2m j := (topFourEmb h2m).strictMono hij
    have hj4 : (j : ℕ) < 4 := j.isLt
    simp only [Matrix.submatrix_apply, varietyMatrixFamily, varietyCoreMatrix,
      Matrix.ofStrictUpper_apply, hij, hij', ↓reduceDIte]
    simp [varietyMatrixCoords, hj4]
  · simp [varietyMatrixFamily, varietyCoreMatrix]
  · have hji' : topFourEmb h2m j < topFourEmb h2m i := (topFourEmb h2m).strictMono hji
    have hi4 : (i : ℕ) < 4 := i.isLt
    simp only [Matrix.submatrix_apply, varietyMatrixFamily, varietyCoreMatrix,
      Matrix.ofStrictUpper_apply, not_lt.mpr hji.le, not_lt.mpr hji'.le, hji, hji', ↓reduceDIte,
      neg_inj]
    simp [varietyMatrixCoords, hi4]

/-- All rows of `varietyMatrixFamily` at index `4 ≤ i` vanish. -/
theorem varietyMatrixFamily_apply_eq_zero_of_four_le_left {K : Type*} [CommRing K]
    {m : ℕ} (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K)
    {i j : Fin (m * 2)} (hi : 4 ≤ (i : ℕ)) :
    varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam i j = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hj : ¬ (j : ℕ) < 4 := by have : (i : ℕ) < (j : ℕ) := hij; omega
    simp [varietyMatrixFamily, varietyMatrixCoords, Matrix.ofStrictUpper_apply, hij, hj]
  · simp [varietyMatrixFamily]
  · have hi' : ¬ (i : ℕ) < 4 := not_lt.mpr hi
    simp [varietyMatrixFamily, varietyMatrixCoords, Matrix.ofStrictUpper_apply,
      not_lt.mpr hji.le, hji, hi']

/-- All columns of `varietyMatrixFamily` at index `4 ≤ j` vanish. -/
theorem varietyMatrixFamily_apply_eq_zero_of_four_le_right {K : Type*} [CommRing K]
    {m : ℕ} (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K)
    {i j : Fin (m * 2)} (hj : 4 ≤ (j : ℕ)) :
    varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam i j = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hj' : ¬ (j : ℕ) < 4 := not_lt.mpr hj
    simp [varietyMatrixFamily, varietyMatrixCoords, Matrix.ofStrictUpper_apply, hij, hj']
  · simp [varietyMatrixFamily]
  · have hi : ¬ (i : ℕ) < 4 := by have : (j : ℕ) < (i : ℕ) := hji; omega
    simp [varietyMatrixFamily, varietyMatrixCoords, Matrix.ofStrictUpper_apply,
      not_lt.mpr hji.le, hji, hi]

private lemma varietyCoreCoords_sum_single {K : Type*} [CommRing K]
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreCoords γ₀ γ₁ γ₂ lam =
      ∑ j : Fin 4, lam j • varietyCoreCoords γ₀ γ₁ γ₂ (Pi.single j 1) := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp_all [varietyCoreCoords]

private lemma varietyMatrixFamily_eq_sum_single {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam =
      ∑ j : Fin 4, lam j • varietyMatrixFamily m h2m γ₀ γ₁ γ₂ (Pi.single j 1) := by
  have hcoords : varietyMatrixCoords m h2m γ₀ γ₁ γ₂ lam =
      ∑ j : Fin 4, lam j • varietyMatrixCoords m h2m γ₀ γ₁ γ₂ (Pi.single j 1) := by
    ext p
    simp only [varietyMatrixCoords, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · have hc := congrFun (varietyCoreCoords_sum_single γ₀ γ₁ γ₂ lam)
        ⟨(⟨p.1.1.1, lt_trans p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
    · simp
  rw [varietyMatrixFamily_def, ← ofStrictUpperLinearMap_apply K (m * 2), hcoords, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [varietyMatrixFamily_def]

private lemma map_ofStrictUpper_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {s : ℕ} (v : StrictUpperIndex s → R) :
    (Matrix.ofStrictUpper v).map f = Matrix.ofStrictUpper (fun p ↦ f (v p)) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [Matrix.ofStrictUpper_apply, hij]
  · simp
  · simp [Matrix.ofStrictUpper_apply, not_lt.mpr hji.le, hji]

private lemma map_varietyCoreCoords {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (γ₀ γ₁ γ₂ : R) (lam : Fin 4 → R) (p : StrictUpperIndex (2 * 2)) :
    f (varietyCoreCoords γ₀ γ₁ γ₂ lam p) =
      varietyCoreCoords (f γ₀) (f γ₁) (f γ₂) (fun j ↦ f (lam j)) p := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> simp_all [varietyCoreCoords]

private lemma map_varietyMatrixFamily {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ : R) (lam : Fin 4 → R) :
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam).map f =
      varietyMatrixFamily m h2m (f γ₀) (f γ₁) (f γ₂) (fun j ↦ f (lam j)) := by
  rw [varietyMatrixFamily_def, varietyMatrixFamily_def, map_ofStrictUpper_ringHom]
  congr 1; ext p; simp only [varietyMatrixCoords]
  split_ifs with h
  · exact map_varietyCoreCoords f γ₀ γ₁ γ₂ lam _
  · exact map_zero f

/-- Explicit $4 \times 4$ Pfaffian formula for `varietyCoreMatrix` in characteristic `2`
(`main.tex`, L857–863):
$\mathrm{pf}(\mathbf{A}_{\mathrm{core}}(\lambda)) =
\lambda_1 \lambda_2 + \lambda_3^2 \gamma_1 \gamma_2 + \lambda_3 \lambda_4 \gamma_1^2 +
\lambda_4^2 \gamma_0 \gamma_1$. -/
theorem pfaffian_varietyCoreMatrix {K : Type*} [CommRing K] [CharP K 2]
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).pfaffian =
      lam 0 * lam 1 + (lam 2) ^ 2 * γ₁ * γ₂ + lam 2 * lam 3 * γ₁ ^ 2 +
        (lam 3) ^ 2 * γ₀ * γ₁ := by
  rw [(isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).pfaffian_two,
    varietyCoreMatrix_zero_one, varietyCoreMatrix_two_three,
    varietyCoreMatrix_zero_two, varietyCoreMatrix_one_three,
    varietyCoreMatrix_zero_three, varietyCoreMatrix_one_two, CharTwo.sub_eq_add]
  have hcancel : lam 2 * lam 3 * γ₀ * γ₂ + lam 2 * lam 3 * γ₀ * γ₂ = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination hcancel

/-- Determinant of `varietyCoreMatrix` as the square of its Pfaffian in characteristic `2`
(`main.tex`, L851–864). -/
theorem det_varietyCoreMatrix {K : Type*} [CommRing K] [CharP K 2]
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (varietyCoreMatrix γ₀ γ₁ γ₂ lam).det =
      ((isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).pfaffian) ^ 2 ∧
    (varietyCoreMatrix γ₀ γ₁ γ₂ lam).det =
      (lam 0 * lam 1 + (lam 2) ^ 2 * γ₁ * γ₂ + lam 2 * lam 3 * γ₁ ^ 2 +
        (lam 3) ^ 2 * γ₀ * γ₁) ^ 2 := by
  have hdet := ((isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).pfaffian_sq_eq_det).symm
  exact ⟨hdet, hdet.trans (by rw [pfaffian_varietyCoreMatrix])⟩

private def topFourPadMatrix (K : Type*) [CommRing K] (m : ℕ) :
    Matrix (Fin (m * 2)) (Fin (2 * 2)) K :=
  Matrix.of fun i a ↦ if (i : ℕ) = (a : ℕ) then 1 else 0

private lemma varietyMatrixFamily_eq_pad_mul {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam =
      topFourPadMatrix K m * varietyCoreMatrix γ₀ γ₁ γ₂ lam * (topFourPadMatrix K m)ᵀ := by
  ext i j
  by_cases hi : (i : ℕ) < 4
  · by_cases hj : (j : ℕ) < 4
    · let i' : Fin (2 * 2) := ⟨i.1, hi⟩
      let j' : Fin (2 * 2) := ⟨j.1, hj⟩
      have hij_eq : varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam i j =
          varietyCoreMatrix γ₀ γ₁ γ₂ lam i' j' := by
        have hi_emb : topFourEmb h2m i' = i := Fin.ext rfl
        have hj_emb : topFourEmb h2m j' = j := Fin.ext rfl
        rw [← submatrix_topFourEmb_varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam,
          Matrix.submatrix_apply, hi_emb, hj_emb]
      rw [hij_eq, Matrix.mul_apply]
      rw [Finset.sum_eq_single j']
      · rw [Matrix.mul_apply, Finset.sum_eq_single i']
        · simp [topFourPadMatrix, i', j']
        · intro a _ ha
          have hne : (i : ℕ) ≠ (a : ℕ) := fun h ↦ ha (Fin.ext h.symm)
          simp [topFourPadMatrix, hne]
        · exact fun h ↦ absurd (Finset.mem_univ i') h
      · intro b _ hb
        have hne : (j : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        simp [topFourPadMatrix, Matrix.transpose_apply, hne]
      · exact fun h ↦ absurd (Finset.mem_univ j') h
    · rw [varietyMatrixFamily_apply_eq_zero_of_four_le_right h2m _ _ _ _ (not_lt.mp hj),
        Matrix.mul_apply]
      refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
      have hne : (j : ℕ) ≠ (b : ℕ) := by have := b.isLt; omega
      simp [topFourPadMatrix, Matrix.transpose_apply, hne]
  · rw [varietyMatrixFamily_apply_eq_zero_of_four_le_left h2m _ _ _ _ (not_lt.mp hi),
      Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
    rw [Matrix.mul_apply]
    have hrow : ∑ a : Fin (2 * 2), topFourPadMatrix K m i a *
        varietyCoreMatrix γ₀ γ₁ γ₂ lam a b = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : (i : ℕ) ≠ (a : ℕ) := by have := a.isLt; omega
      simp [topFourPadMatrix, hne]
    rw [hrow, zero_mul]

private lemma varietyCoreMatrix_eq_pad_mul {K : Type*} [CommRing K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    varietyCoreMatrix γ₀ γ₁ γ₂ lam =
      (topFourPadMatrix K m)ᵀ * varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam * topFourPadMatrix K m := by
  have hpad : (topFourPadMatrix K m)ᵀ * topFourPadMatrix K m = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (topFourEmb h2m a)]
    · by_cases hab : a = b
      · subst hab
        simp [topFourPadMatrix]
      · have hne : (a : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hab
        rw [Matrix.one_apply_ne hab]
        simp [topFourPadMatrix, hne]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (a : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [topFourPadMatrix, Matrix.transpose_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [varietyMatrixFamily_eq_pad_mul]
  calc varietyCoreMatrix γ₀ γ₁ γ₂ lam
      = 1 * varietyCoreMatrix γ₀ γ₁ γ₂ lam * 1 := by simp
    _ = ((topFourPadMatrix K m)ᵀ * topFourPadMatrix K m) * varietyCoreMatrix γ₀ γ₁ γ₂ lam *
          ((topFourPadMatrix K m)ᵀ * topFourPadMatrix K m) := by rw [hpad]
    _ = (topFourPadMatrix K m)ᵀ *
          (topFourPadMatrix K m * varietyCoreMatrix γ₀ γ₁ γ₂ lam * (topFourPadMatrix K m)ᵀ) *
          topFourPadMatrix K m := by simp only [Matrix.mul_assoc]

/-- Padding `varietyCoreMatrix` by zeros to size `2m × 2m` preserves matrix rank. -/
theorem rank_varietyMatrixFamily_eq {K : Type*} [Field K] (m : ℕ) (h2m : 2 ≤ m)
    (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam).rank =
      (varietyCoreMatrix γ₀ γ₁ γ₂ lam).rank := by
  refine le_antisymm ?_ ?_
  · rw [varietyMatrixFamily_eq_pad_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [varietyCoreMatrix_eq_pad_mul m h2m]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Rank-`≤ 2` Pfaffian characterization of `varietyMatrixFamily` over a characteristic-`2` field
(`main.tex`, L850–865). -/
theorem rank_varietyMatrixFamily_le_two_iff {K : Type*} [Field K] [CharP K 2]
    (m : ℕ) (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K) :
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam).rank ≤ 2 ↔
      lam 0 * lam 1 + (lam 2) ^ 2 * γ₁ * γ₂ + lam 2 * lam 3 * γ₁ ^ 2 +
        (lam 3) ^ 2 * γ₀ * γ₁ = 0 := by
  rw [rank_varietyMatrixFamily_eq,
    ← (isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).pfaffian_two_eq_zero_iff_rank_le_two,
    pfaffian_varietyCoreMatrix]

/-- When `γ₂ ≠ 0` in a domain (or reduced ring with no zero divisors), the parametrization
`lam ↦ varietyMatrixFamily m h2m γ₀ γ₁ γ₂ lam` is injective (`main.tex`, L839–848). -/
theorem injective_varietyMatrixFamily {K : Type*} [CommRing K] [NoZeroDivisors K]
    (m : ℕ) (h2m : 2 ≤ m) (γ₀ γ₁ : K) {γ₂ : K} (hγ₂ : γ₂ ≠ 0) :
    Function.Injective (varietyMatrixFamily m h2m γ₀ γ₁ γ₂) := by
  intro μ ν hμν
  have hcore : varietyCoreMatrix γ₀ γ₁ γ₂ μ = varietyCoreMatrix γ₀ γ₁ γ₂ ν := by
    rw [← submatrix_topFourEmb_varietyMatrixFamily m h2m γ₀ γ₁ γ₂ μ,
      ← submatrix_topFourEmb_varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ν, hμν]
  have h0 : μ 0 = ν 0 := by
    simpa only [varietyCoreMatrix_zero_one] using congrFun (congrFun hcore 0) 1
  have h1 : μ 1 = ν 1 := by
    simpa only [varietyCoreMatrix_two_three] using congrFun (congrFun hcore 2) 3
  have h3_mul : μ 3 * γ₂ = ν 3 * γ₂ := by
    simpa only [varietyCoreMatrix_one_three] using congrFun (congrFun hcore 1) 3
  have h3 : μ 3 = ν 3 := mul_right_cancel₀ hγ₂ h3_mul
  have h2_add : μ 2 * γ₂ + μ 3 * γ₁ = ν 2 * γ₂ + ν 3 * γ₁ := by
    simpa only [varietyCoreMatrix_zero_three] using congrFun (congrFun hcore 0) 3
  rw [h3] at h2_add
  have h2 : μ 2 = ν 2 := mul_right_cancel₀ hγ₂ (add_right_cancel h2_add)
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma two_le_rank_varietyCoreMatrix_of_zero_one_ne_zero {K : Type*} [Field K]
    {γ₀ γ₁ γ₂ : K} {lam : Fin 4 → K} (h0 : lam 0 ≠ 0) :
    2 ≤ (varietyCoreMatrix γ₀ γ₁ γ₂ lam).rank := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let emb : Fin 2 ↪ Fin (2 * 2) := ⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;>
    simp_all⟩
  have hemb0 : emb 0 = 0 := rfl
  have hemb1 : emb 1 = 1 := rfl
  refine ⟨emb, emb, ?_⟩
  rw [Matrix.det_fin_two]
  have hdiag0 : varietyCoreMatrix γ₀ γ₁ γ₂ lam 0 0 = 0 :=
    (isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).diag_eq_zero 0
  have hdiag1 : varietyCoreMatrix γ₀ γ₁ γ₂ lam 1 1 = 0 :=
    (isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).diag_eq_zero 1
  have h10 : varietyCoreMatrix γ₀ γ₁ γ₂ lam 1 0 = -lam 0 := by
    rw [(isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).apply_symm 0 1, varietyCoreMatrix_zero_one]
  simp only [Matrix.submatrix_apply, hemb0, hemb1, hdiag0, hdiag1, varietyCoreMatrix_zero_one, h10,
    mul_zero, mul_neg, sub_neg_eq_add, zero_add]
  exact mul_ne_zero h0 h0

private lemma two_le_rank_varietyCoreMatrix_of_two_three_ne_zero {K : Type*} [Field K]
    {γ₀ γ₁ γ₂ : K} {lam : Fin 4 → K} (h1 : lam 1 ≠ 0) :
    2 ≤ (varietyCoreMatrix γ₀ γ₁ γ₂ lam).rank := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let emb : Fin 2 ↪ Fin (2 * 2) := ⟨![2, 3], by intro a b hab; fin_cases a <;> fin_cases b <;>
    simp_all⟩
  have hemb0 : emb 0 = 2 := rfl
  have hemb1 : emb 1 = 3 := rfl
  refine ⟨emb, emb, ?_⟩
  rw [Matrix.det_fin_two]
  have hdiag2 : varietyCoreMatrix γ₀ γ₁ γ₂ lam 2 2 = 0 :=
    (isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).diag_eq_zero 2
  have hdiag3 : varietyCoreMatrix γ₀ γ₁ γ₂ lam 3 3 = 0 :=
    (isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).diag_eq_zero 3
  have h32 : varietyCoreMatrix γ₀ γ₁ γ₂ lam 3 2 = -lam 1 := by
    rw [(isAlternating_varietyCoreMatrix γ₀ γ₁ γ₂ lam).apply_symm 2 3, varietyCoreMatrix_two_three]
  simp only [Matrix.submatrix_apply, hemb0, hemb1, hdiag2, hdiag3, varietyCoreMatrix_two_three, h32,
    mul_zero, mul_neg, sub_neg_eq_add, zero_add]
  exact mul_ne_zero h1 h1

/-- Explicit 3-parameter rank-`≤ 2` solution branch (`main.tex`, L867): when
$\mu_3^2 \gamma_1 \gamma_2 + \mu_3 \mu_4 \gamma_1^2 + \mu_4^2 \gamma_0 \gamma_1
= 0$, setting $\lambda_1 = 0$ and $\lambda_2 = t$ yields rank `≤ 2` for every `t : K` (and exact
rank `2` whenever `t ≠ 0`), and symmetrically for $\lambda_1 = t, \lambda_2 = 0$. -/
theorem rank_varietyMatrixFamily_of_quad_eq_zero {K : Type*} [Field K] [CharP K 2]
    (m : ℕ) (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ μ₃ μ₄ : K)
    (hq : μ₃ ^ 2 * γ₁ * γ₂ + μ₃ * μ₄ * γ₁ ^ 2 + μ₄ ^ 2 * γ₀ * γ₁ = 0) (t : K) :
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![0, t, μ₃, μ₄]).rank ≤ 2 ∧
      (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![t, 0, μ₃, μ₄]).rank ≤ 2 ∧
      (t ≠ 0 → (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![0, t, μ₃, μ₄]).rank = 2 ∧
        (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![t, 0, μ₃, μ₄]).rank = 2) := by
  have hle1 : (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![0, t, μ₃, μ₄]).rank ≤ 2 := by
    rw [rank_varietyMatrixFamily_le_two_iff]
    simpa [add_assoc] using hq
  have hle2 : (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![t, 0, μ₃, μ₄]).rank ≤ 2 := by
    rw [rank_varietyMatrixFamily_le_two_iff]
    simpa [add_assoc] using hq
  refine ⟨hle1, hle2, fun ht ↦ ⟨le_antisymm hle1 ?_, le_antisymm hle2 ?_⟩⟩
  · rw [rank_varietyMatrixFamily_eq]
    exact two_le_rank_varietyCoreMatrix_of_two_three_ne_zero (by simpa using ht)
  · rw [rank_varietyMatrixFamily_eq]
    exact two_le_rank_varietyCoreMatrix_of_zero_one_ne_zero (by simpa using ht)

/-- Explicit 3-parameter rank-`2` solution branch (`main.tex`, L868): for any `μ₃, μ₄ : K` and
any `t ≠ 0`, setting $\lambda_1 = t$ and
$\lambda_2 = (\mu_3^2 \gamma_1 \gamma_2 + \mu_3 \mu_4 \gamma_1^2 +
\mu_4^2 \gamma_0 \gamma_1) t^{-1}$ yields a matrix in `varietyMatrixFamily` of exact rank `2`.
-/
theorem rank_varietyMatrixFamily_eq_two_of_ne_zero {K : Type*} [Field K] [CharP K 2]
    (m : ℕ) (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ μ₃ μ₄ : K) {t : K} (ht : t ≠ 0) :
    let q := μ₃ ^ 2 * γ₁ * γ₂ + μ₃ * μ₄ * γ₁ ^ 2 + μ₄ ^ 2 * γ₀ * γ₁
    (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![t, q * t⁻¹, μ₃, μ₄]).rank = 2 := by
  intro q
  have hle : (varietyMatrixFamily m h2m γ₀ γ₁ γ₂ ![t, q * t⁻¹, μ₃, μ₄]).rank ≤ 2 := by
    rw [rank_varietyMatrixFamily_le_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hmul : t * (q * t⁻¹) = q := by
      rw [mul_comm q t⁻¹, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    rw [hmul]
    simpa only [q, add_assoc] using CharTwo.add_self_eq_zero q
  refine le_antisymm hle ?_
  rw [rank_varietyMatrixFamily_eq]
  exact two_le_rank_varietyCoreMatrix_of_zero_one_ne_zero (by simpa using ht)

/-! ### Membership of $\mathbf{A}(\lambda)$ in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ -/

private lemma charP_two_of_card_two (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    (E : Type*) [Ring E] [Nontrivial E] [Algebra F E] : CharP E 2 := by
  classical
  have hcardU : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, hF]
  have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  have hneg1 : (-1 : F) = 1 := congrArg Units.val (Subsingleton.elim (-1 : Fˣ) (1 : Fˣ))
  have h2F : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1 : F) := by rw [hneg1]
      _ = 0 := add_neg_cancel 1
  have h2E : (2 : E) = 0 := by
    calc (2 : E) = algebraMap F E 2 := (map_ofNat (algebraMap F E) 2).symm
      _ = 0 := by rw [h2F, map_zero]
  exact ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Nat.prime_two h2E)

private def coreSixTuple : Fin 6 → StrictUpperIndex (2 * 2) :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

private lemma sum_strictUpperIndex_four {M : Type*} [AddCommMonoid M]
    (g : StrictUpperIndex (2 * 2) → M) :
    ∑ q : StrictUpperIndex (2 * 2), g q =
      g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(0, 3), by decide⟩ +
        g ⟨(1, 2), by decide⟩ + g ⟨(1, 3), by decide⟩ + g ⟨(2, 3), by decide⟩ := by
  have hinj : Function.Injective coreSixTuple := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [coreSixTuple]
  have hcard : Fintype.card (Fin 6) = Fintype.card (StrictUpperIndex (2 * 2)) := by
    rw [card_strictUpperIndex]; decide
  have hbij : Function.Bijective coreSixTuple :=
    (Fintype.bijective_iff_injective_and_card coreSixTuple).2 ⟨hinj, hcard⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective coreSixTuple hbij)]
  simp only [Equiv.ofBijective_apply, Fin.sum_univ_six, coreSixTuple]
  rfl

private lemma sum_varietyMatrixCoords_smul {K M : Type*} [CommRing K] [AddCommMonoid M]
    [Module K M] (m : ℕ) (h2m : 2 ≤ m) (γ₀ γ₁ γ₂ : K) (lam : Fin 4 → K)
    (g : StrictUpperIndex (m * 2) → M) :
    ∑ p : StrictUpperIndex (m * 2), varietyMatrixCoords m h2m γ₀ γ₁ γ₂ lam p • g p =
      ∑ q : StrictUpperIndex (2 * 2), varietyCoreCoords γ₀ γ₁ γ₂ lam q •
        g ⟨(topFourEmb h2m q.1.1, topFourEmb h2m q.1.2), (topFourEmb h2m).strictMono q.2⟩ := by
  let emb : StrictUpperIndex (2 * 2) ↪ StrictUpperIndex (m * 2) :=
    ⟨fun q ↦ ⟨(topFourEmb h2m q.1.1, topFourEmb h2m q.1.2), (topFourEmb h2m).strictMono q.2⟩,
      fun q₁ q₂ h ↦ Subtype.ext (Prod.ext
        ((topFourEmb h2m).injective (congrArg (fun p : StrictUpperIndex (m * 2) ↦ p.1.1) h))
        ((topFourEmb h2m).injective (congrArg (fun p : StrictUpperIndex (m * 2) ↦ p.1.2) h)))⟩
  have hsub : ∑ p : StrictUpperIndex (m * 2), varietyMatrixCoords m h2m γ₀ γ₁ γ₂ lam p • g p =
      ∑ p ∈ Finset.univ.map emb, varietyMatrixCoords m h2m γ₀ γ₁ γ₂ lam p • g p := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro p _ hp
    have hnot : ¬ p.1.2.1 < 4 := by
      intro hlt
      refine hp (Finset.mem_map.2 ⟨⟨(⟨p.1.1.1, lt_trans p.2 hlt⟩, ⟨p.1.2.1, hlt⟩), p.2⟩,
        Finset.mem_univ _, Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))⟩)
    simp [varietyMatrixCoords, hnot]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hemb : emb q =
      ⟨(topFourEmb h2m q.1.1, topFourEmb h2m q.1.2), (topFourEmb h2m).strictMono q.2⟩ := rfl
  have hq4 : (q.1.2 : ℕ) < 4 := q.1.2.isLt
  rw [hemb]
  simp [varietyMatrixCoords, hq4]

/-- Every matrix in the four-parameter family $\mathbf{A}(\lambda)$ (built from the coefficients of
a square-free degree-`2` Goppa polynomial $\Gamma$) belongs to the matrix code of quadratic
relationships $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ of the canonical family $\mathcal{A}$
(`main.tex`, L831–849). -/
theorem varietyMatrixFamily_mem_quadraticRelMatrixCode
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) (h2m : 2 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) (lam : Fin 4 → E) :
    varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) lam ∈
      quadraticRelMatrixCode E (canonicalBasisWord F m 2 x (goppaUnit x Γ hΓ)) := by
  let _ : CharP E 2 := charP_two_of_card_two F hF E
  let _ : Fintype E := Fintype.ofFinite E
  let y := goppaUnit x Γ hΓ
  let cA := canonicalBasisWord F m 2 x y
  rw [varietyMatrixFamily_eq_sum_single]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (lam j) ?_
  have h4le : 2 * 2 ≤ m * 2 := by omega
  have hk0 : Fin.castLE h4le 0 = blockRowIndex ⟨0, by omega⟩ ⟨0, by decide⟩ := Fin.ext (by simp)
  have hk1 : Fin.castLE h4le 1 = blockRowIndex ⟨0, by omega⟩ ⟨1, by decide⟩ := Fin.ext (by simp)
  have hk2 : Fin.castLE h4le 2 = blockRowIndex ⟨1, by omega⟩ ⟨0, by decide⟩ := Fin.ext (by simp)
  have hk3 : Fin.castLE h4le 3 = blockRowIndex ⟨1, by omega⟩ ⟨1, by decide⟩ := Fin.ext (by simp)
  have hcA0 : ∀ i, cA (Fin.castLE h4le 0) i = (y i : E) := fun i ↦ by
    rw [hk0]; simp [cA, hF]
  have hcA1 : ∀ i, cA (Fin.castLE h4le 1) i = x i * (y i : E) := fun i ↦ by
    rw [hk1]; simp [cA, hF]
  have hcA2 : ∀ i, cA (Fin.castLE h4le 2) i = (y i : E) ^ 2 := fun i ↦ by
    rw [hk2]; simp [cA, hF]
  have hcA3 : ∀ i, cA (Fin.castLE h4le 3) i = x i ^ 2 * (y i : E) ^ 2 := fun i ↦ by
    rw [hk3]; simp [cA, hF, mul_pow]
  have hΓ_eval : ∀ i, Γ.coeff 0 + Γ.coeff 1 * x i + Γ.coeff 2 * x i ^ 2 = Γ.eval (x i) := by
    intro i
    have hlt : Γ.natDegree < 3 := by omega
    rw [Polynomial.eval_eq_sum_range' hlt (x i), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hΓy : ∀ i, Γ.eval (x i) * (y i : E) = 1 := fun i ↦ by
    rw [coe_goppaUnit]
    exact mul_inv_cancel₀ (hΓ i)
  have hcardE : Fintype.card E = 2 ^ m := by
    simpa only [Nat.card_eq_fintype_card, hF, ← hm] using
      Module.card_eq_pow_finrank (K := F) (V := E)
  let w₁ : ι → E := fun i ↦ (x i ^ 1 * (y i : E) ^ 2) ^ (2 ^ (m - 1))
  have hw₁_mem : w₁ ∈ Submodule.span E (Set.range cA) :=
    goppaDual_pow_mem_span_canonicalBasisWord F hF hm x hsq hdeg hΓ (by decide) (m - 1)
  have hw₁_sq : ∀ i, w₁ i * w₁ i = x i * (y i : E) ^ 2 := fun i ↦ by
    dsimp only [w₁]
    rw [← sq, ← pow_mul, show 2 ^ (m - 1) * 2 = 2 ^ m by
      rw [← pow_succ, show m - 1 + 1 = m by omega], ← hcardE, FiniteField.pow_card, pow_one]
  let w₀ : ι → E := fun i ↦ (x i ^ 1 * (y i : E) ^ 2) ^ (2 ^ 0)
  have hw₀_mem : w₀ ∈ Submodule.span E (Set.range cA) :=
    goppaDual_pow_mem_span_canonicalBasisWord F hF hm x hsq hdeg hΓ (by decide) 0
  fin_cases j
  · refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E cA _ hw₁_mem ?_
    rw [sum_varietyMatrixCoords_smul, sum_strictUpperIndex_four]
    ext i
    simp [varietyCoreCoords, hcA0, hcA1, hw₁_sq]
    ring
  · refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E cA _ hw₀_mem ?_
    rw [sum_varietyMatrixCoords_smul, sum_strictUpperIndex_four]
    ext i
    simp [varietyCoreCoords, w₀, hcA2, hcA3]
    ring
  · refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E cA _
      (Submodule.subset_span ⟨topFourEmb h2m 0, rfl⟩) ?_
    rw [sum_varietyMatrixCoords_smul, sum_strictUpperIndex_four]
    ext i
    simp [varietyCoreCoords, hcA0, hcA1, hcA2, hcA3]
    linear_combination (y i : E) ^ 3 * hΓ_eval i + (y i : E) ^ 2 * hΓy i
  · refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E cA _ hw₁_mem ?_
    rw [sum_varietyMatrixCoords_smul, sum_strictUpperIndex_four]
    ext i
    simp [varietyCoreCoords, hcA0, hcA1, hcA2, hcA3, hw₁_sq]
    linear_combination x i * (y i : E) ^ 3 * hΓ_eval i + x i * (y i : E) ^ 2 * hΓy i

end VarietyMatrixFamily

/-! ### Proposition 4.1: Krull dimension $\ge 3$ of the Pfaffian variety -/

section PfaffianVarietyDimension

private lemma infinite_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] : Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ : Fintype K := Fintype.ofFinite K
  let n : ℕ := Fintype.card K
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  let p : K[X] := Polynomial.X ^ n - Polynomial.X + 1
  have hdeg : p.natDegree ≠ 0 := by
    have h1 : (Polynomial.X ^ n - Polynomial.X : K[X]).natDegree = n := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp; omega
    have h2 : p.natDegree = n := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1]; simp; omega
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.eval_surjective hdeg 0
  have heval : p.eval r = 1 := by
    simp [p, n, FiniteField.pow_card]
  exact one_ne_zero (heval.symm.trans hr)

private lemma three_le_krullDim_of_lt_four {α : Type*} [Preorder α] {a₀ a₁ a₂ a₃ : α}
    (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    3 ≤ Order.krullDim α := by
  let s : LTSeries α :=
    { length := 3
      toFun := fun i ↦ match i with
        | 0 => a₀
        | 1 => a₁
        | 2 => a₂
        | 3 => a₃
      step := fun i ↦ by
        fin_cases i
        · exact h01
        · exact h12
        · exact h23 }
  exact Order.LTSeries.length_le_krullDim s

/-- Generic strict 4-prime chain induced by any ring homomorphism `ψ : R →+* MvPolynomial (Fin 3) K`
hitting `X 0`, `X 0 * X 1`, and `X 0 * X 2`. -/
private lemma exists_four_primes_of_blowup_hom {R K : Type*} [CommRing R] [Field K]
    {I : Ideal R} (ψ : R →+* MvPolynomial (Fin 3) K) (hI : I ≤ RingHom.ker ψ)
    {f₀ f₂ f₃ : R} (hf₀ : ψ f₀ = MvPolynomial.X 0)
    (hf₂ : ψ f₂ = MvPolynomial.X 0 * MvPolynomial.X 1)
    (hf₃ : ψ f₃ = MvPolynomial.X 0 * MvPolynomial.X 2) :
    ∃ (q₀ q₁ q₂ q₃ : Ideal R),
      q₀.IsPrime ∧ q₁.IsPrime ∧ q₂.IsPrime ∧ q₃.IsPrime ∧
      I ≤ q₀ ∧ q₀ < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ := by
  let e₀ : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K := RingHom.id _
  let e₁ : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) K :=
    (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), 0]).toRingHom
  let e₂ : MvPolynomial (Fin 3) K →+* K[X] :=
    (MvPolynomial.aeval ![Polynomial.X, (0 : K[X]), 0]).toRingHom
  let e₃ : MvPolynomial (Fin 3) K →+* K :=
    (MvPolynomial.aeval ![(0 : K), 0, 0]).toRingHom
  have he₂_comp : e₂ = ((MvPolynomial.aeval ![Polynomial.X, (0 : K[X])]).toRingHom).comp e₁ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [e₁, e₂]
    · intro i; fin_cases i <;> simp [e₁, e₂]
  have he₃_comp : e₃ = (Polynomial.evalRingHom 0).comp e₂ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [e₂, e₃]
    · intro i; fin_cases i <;> simp [e₂, e₃]
  let q₀ := RingHom.ker (e₀.comp ψ)
  let q₁ := RingHom.ker (e₁.comp ψ)
  let q₂ := RingHom.ker (e₂.comp ψ)
  let q₃ := RingHom.ker (e₃.comp ψ)
  have hle01 : q₀ ≤ q₁ := fun r hr ↦ by
    rw [RingHom.mem_ker] at hr ⊢
    change e₁ (ψ r) = 0
    have h0 : ψ r = 0 := hr
    rw [h0, map_zero]
  have hle12 : q₁ ≤ q₂ := fun r hr ↦ by
    rw [RingHom.mem_ker] at hr ⊢
    change e₂ (ψ r) = 0
    rw [he₂_comp, RingHom.comp_apply]
    have h1 : e₁ (ψ r) = 0 := hr
    rw [h1, map_zero]
  have hle23 : q₂ ≤ q₃ := fun r hr ↦ by
    rw [RingHom.mem_ker] at hr ⊢
    change e₃ (ψ r) = 0
    rw [he₃_comp, RingHom.comp_apply]
    have h2 : e₂ (ψ r) = 0 := hr
    rw [h2, map_zero]
  have hlt01 : q₀ < q₁ := by
    refine lt_of_le_of_ne hle01 fun h ↦ ?_
    have hmem1 : f₃ ∈ q₁ := by
      rw [RingHom.mem_ker, RingHom.comp_apply, hf₃]
      simp [e₁]
    have hmem0 : f₃ ∈ q₀ := h ▸ hmem1
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.id_apply, hf₃] at hmem0
    have h1 : MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : K))
        (MvPolynomial.X 0 * MvPolynomial.X 2) = 0 := by rw [hmem0, map_zero]
    simp at h1
  have hlt12 : q₁ < q₂ := by
    refine lt_of_le_of_ne hle12 fun h ↦ ?_
    have hmem2 : f₂ ∈ q₂ := by
      rw [RingHom.mem_ker, RingHom.comp_apply, hf₂]
      simp [e₂]
    have hmem1 : f₂ ∈ q₁ := h ▸ hmem2
    rw [RingHom.mem_ker, RingHom.comp_apply, hf₂] at hmem1
    have h1 : MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : K))
        (e₁ (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := by rw [hmem1, map_zero]
    simp [e₁] at h1
  have hlt23 : q₂ < q₃ := by
    refine lt_of_le_of_ne hle23 fun h ↦ ?_
    have hmem3 : f₀ ∈ q₃ := by
      rw [RingHom.mem_ker, RingHom.comp_apply, hf₀]
      simp [e₃]
    have hmem2 : f₀ ∈ q₂ := h ▸ hmem3
    rw [RingHom.mem_ker, RingHom.comp_apply, hf₀] at hmem2
    have h1 : (e₂ (MvPolynomial.X 0)).eval 1 = 0 := by rw [hmem2, Polynomial.eval_zero]
    simp [e₂] at h1
  exact ⟨q₀, q₁, q₂, q₃, RingHom.ker_isPrime _, RingHom.ker_isPrime _,
    RingHom.ker_isPrime _, RingHom.ker_isPrime _, hI, hlt01, hlt12, hlt23⟩

private def blowupLambda {E K : Type*} [CommRing E] [CommRing K] [Algebra E K]
    (γ₀ γ₁ γ₂ : E) : Fin 4 → MvPolynomial (Fin 3) K
  | 0 => MvPolynomial.X 0
  | 1 =>
      MvPolynomial.X 0 *
        (MvPolynomial.C (algebraMap E K (γ₁ * γ₂)) * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (algebraMap E K (γ₁ ^ 2)) * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C (algebraMap E K (γ₀ * γ₁)) * MvPolynomial.X 2 ^ 2)
  | 2 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 3 => MvPolynomial.X 0 * MvPolynomial.X 2

private lemma eval_blowupLambda_pfaffian_eq_zero {E K : Type*} [CommRing E] [CommRing K]
    [CharP K 2] [Algebra E K] (γ₀ γ₁ γ₂ : E) (z : Fin 3 → K) :
    let μ : Fin 4 → K := fun j ↦ MvPolynomial.eval z (blowupLambda γ₀ γ₁ γ₂ j)
    μ 0 * μ 1 + (μ 2) ^ 2 * algebraMap E K γ₁ * algebraMap E K γ₂ +
      μ 2 * μ 3 * (algebraMap E K γ₁) ^ 2 +
      (μ 3) ^ 2 * algebraMap E K γ₀ * algebraMap E K γ₁ = 0 := by
  intro μ
  have hμ0 : μ 0 = z 0 := by simp [μ, blowupLambda]
  have hμ1 : μ 1 = z 0 * (algebraMap E K γ₁ * algebraMap E K γ₂ * z 1 ^ 2 +
      (algebraMap E K γ₁) ^ 2 * z 1 * z 2 +
      algebraMap E K γ₀ * algebraMap E K γ₁ * z 2 ^ 2) := by
    simp [μ, blowupLambda]
  have hμ2 : μ 2 = z 0 * z 1 := by simp [μ, blowupLambda]
  have hμ3 : μ 3 = z 0 * z 2 := by simp [μ, blowupLambda]
  rw [hμ0, hμ1, hμ2, hμ3]
  let qz : K := z 0 ^ 2 * (algebraMap E K γ₁ * algebraMap E K γ₂ * z 1 ^ 2 +
    (algebraMap E K γ₁) ^ 2 * z 1 * z 2 +
    algebraMap E K γ₀ * algebraMap E K γ₁ * z 2 ^ 2)
  have hq : z 0 * (z 0 * (algebraMap E K γ₁ * algebraMap E K γ₂ * z 1 ^ 2 +
        (algebraMap E K γ₁) ^ 2 * z 1 * z 2 +
        algebraMap E K γ₀ * algebraMap E K γ₁ * z 2 ^ 2)) +
      (z 0 * z 1) ^ 2 * algebraMap E K γ₁ * algebraMap E K γ₂ +
      z 0 * z 1 * (z 0 * z 2) * (algebraMap E K γ₁) ^ 2 +
      (z 0 * z 2) ^ 2 * algebraMap E K γ₀ * algebraMap E K γ₁ = qz + qz := by
    dsimp only [qz]
    ring
  rw [hq]
  exact CharTwo.add_self_eq_zero qz

/-- Construction of the blowup polynomial homomorphism
`φ_K : MvPolynomial (StrictUpperIndex (m * 2)) (AlgebraicClosure E) →+*
  MvPolynomial (Fin 3) (AlgebraicClosure E)` vanishing on `pfaffian2PlusIdeal E cB` and separating
three independent parameters. -/
private lemma exists_blowup_hom_pfaffian2PlusIdeal
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) (h2m : 2 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) {cB : Fin (m * 2) → ι → E}
    (hcB_li : LinearIndependent E cB)
    (hcB_span : Submodule.span E (Set.range cB) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual) :
    let K := AlgebraicClosure E
    ∃ (φ_K : MvPolynomial (StrictUpperIndex (m * 2)) K →+* MvPolynomial (Fin 3) K)
      (f₀ f₂ f₃ : MvPolynomial (StrictUpperIndex (m * 2)) E),
      pfaffian2PlusIdeal E cB ≤ RingHom.ker (φ_K.comp (MvPolynomial.map (algebraMap E K))) ∧
      (φ_K.comp (MvPolynomial.map (algebraMap E K))) f₀ = MvPolynomial.X 0 ∧
      (φ_K.comp (MvPolynomial.map (algebraMap E K))) f₂ =
        MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      (φ_K.comp (MvPolynomial.map (algebraMap E K))) f₃ =
        MvPolynomial.X 0 * MvPolynomial.X 2 := by
  classical
  let K := AlgebraicClosure E
  let _ : CharP E 2 := charP_two_of_card_two F hF E
  let _ : CharP K 2 := (RingHom.charP_iff_charP (algebraMap E K) 2).mp ‹CharP E 2›
  let _ : Infinite K := infinite_of_isAlgClosed K
  let cA := canonicalBasisWord F m 2 x (goppaUnit x Γ hΓ)
  have hcA_span : Submodule.span E (Set.range cA) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual := by
    rw [goppaCode_def, hdeg]
    exact span_canonicalBasisWord F hm 2 x (goppaUnit x Γ hΓ)
  have hcA_li : LinearIndependent E cA := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hB_card := linearIndependent_iff_card_eq_finrank_span.1 hcB_li
    change Fintype.card (Fin (m * 2)) = Module.finrank E (Submodule.span E (Set.range cA))
    rw [hcA_span, ← hcB_span]
    exact hB_card
  obtain ⟨P, hBM, _⟩ := exists_congruence_quadraticRelMatrixCode_of_same_span E
    hcA_li hcA_span hcB_li hcB_span
  have hBM_of : Matrix.of cB = (P : Matrix (Fin (m * 2)) (Fin (m * 2)) E) * Matrix.of cA := by
    simpa only [basisMatrix_def] using hBM
  let Q : Matrix (Fin (m * 2)) (Fin (m * 2)) E :=
    ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (m * 2)) E) : Matrix (Fin (m * 2)) (Fin (m * 2)) E)
  have hQP : Q * (P : Matrix (Fin (m * 2)) (Fin (m * 2)) E) = 1 := by simp [Q]
  let BMat : Fin 4 → Matrix (Fin (m * 2)) (Fin (m * 2)) E := fun j ↦
    Qᵀ * varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) (Pi.single j 1) * Q
  have hB_alt : ∀ j, (BMat j).IsAlternating := fun j ↦
    (isAlternating_varietyMatrixFamily m h2m _ _ _ _).congr Q
  have hB_mem : ∀ j, BMat j ∈ quadraticRelMatrixCode E cB := by
    intro j
    rw [mem_quadraticRelMatrixCode_congruence_iff E cA cB P hBM_of]
    have hPTQT : (P : Matrix _ _ E)ᵀ * Qᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    have hcongr : (P : Matrix _ _ E)ᵀ * BMat j * (P : Matrix _ _ E) =
        varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) (Pi.single j 1) := by
      calc (P : Matrix _ _ E)ᵀ *
            (Qᵀ * varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2)
              (Pi.single j 1) * Q) * (P : Matrix _ _ E)
          = ((P : Matrix _ _ E)ᵀ * Qᵀ) *
              varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) (Pi.single j 1) *
              (Q * (P : Matrix _ _ E)) := by simp only [Matrix.mul_assoc]
        _ = varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) (Pi.single j 1) := by
            rw [hPTQT, hQP, Matrix.one_mul, Matrix.mul_one]
    rw [hcongr]
    exact varietyMatrixFamily_mem_quadraticRelMatrixCode F hF hm h2m x hsq hdeg hΓ (Pi.single j 1)
  let b : Fin 4 → StrictUpperIndex (m * 2) → E := fun j ↦ coordsOfSkew (BMat j)
  have hb_ofStrict : ∀ j, Matrix.ofStrictUpper (b j) = BMat j := fun j ↦
    ofStrictUpper_coordsOfSkew (hB_alt j)
  have hb_mem : ∀ j, b j ∈ quadraticRelMatrixCoordSubspace E cB := fun j ↦ by
    rw [mem_quadraticRelMatrixCoordSubspace_iff, hb_ofStrict]
    exact hB_mem j
  have hγ₂_ne : Γ.coeff 2 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.2 hsq.ne_zero
  have hb_li : LinearIndependent E b := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have h0 := congrArg (ofStrictUpperLinearMap E (m * 2)) hα
    rw [map_sum, map_zero] at h0
    simp only [map_smul] at h0
    have hsum : ∑ j : Fin 4, α j • ofStrictUpperLinearMap E (m * 2) (b j) =
        Qᵀ * varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) α * Q := by
      simp only [ofStrictUpperLinearMap_apply, hb_ofStrict, BMat]
      rw [varietyMatrixFamily_eq_sum_single m h2m _ _ _ α, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsum] at h0
    have hPTQT : (P : Matrix _ _ E)ᵀ * Qᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    have hA0 : varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) α = 0 := by
      calc varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) α
          = ((P : Matrix _ _ E)ᵀ * Qᵀ) *
              varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) α *
              (Q * (P : Matrix _ _ E)) := by rw [hPTQT, hQP, Matrix.one_mul, Matrix.mul_one]
        _ = (P : Matrix _ _ E)ᵀ *
              (Qᵀ * varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) α * Q) *
              (P : Matrix _ _ E) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hA_zero : varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) 0 = 0 := by
      rw [varietyMatrixFamily_eq_sum_single]; simp
    have hα_eq := injective_varietyMatrixFamily m h2m (Γ.coeff 0) (Γ.coeff 1) hγ₂_ne
      (hA0.trans hA_zero.symm)
    exact fun j ↦ congrFun hα_eq j
  let embedLin : (Fin 4 → E) →ₗ[E] (StrictUpperIndex (m * 2) → E) :=
    { toFun := fun α ↦ ∑ j : Fin 4, α j • b j
      map_add' := fun α₁ α₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by simp [Finset.smul_sum, mul_smul] }
  have hembed_ker : LinearMap.ker embedLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro α hα
    ext j
    exact Fintype.linearIndependent_iff.1 hb_li α hα j
  obtain ⟨retr, hretr⟩ := LinearMap.exists_leftInverse_of_injective embedLin hembed_ker
  let dualForm : Fin 4 → (StrictUpperIndex (m * 2) → E) →ₗ[E] E :=
    fun i ↦ (LinearMap.proj i).comp retr
  have hdual : ∀ i j : Fin 4, dualForm i (b j) = if i = j then 1 else 0 := by
    intro i j
    have hb_eq : b j = embedLin (Pi.single j 1) := by simp [embedLin]
    rw [hb_eq]
    have hcomp := congrArg (fun f : (Fin 4 → E) →ₗ[E] (Fin 4 → E) ↦ f (Pi.single j 1) i) hretr
    simpa [dualForm, Pi.single_apply, eq_comm] using hcomp
  let Λ : Fin 4 → MvPolynomial (Fin 3) K :=
    blowupLambda (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2)
  let coordPoly : StrictUpperIndex (m * 2) → MvPolynomial (Fin 3) K :=
    fun p ↦ ∑ j : Fin 4, MvPolynomial.C (algebraMap E K (b j p)) * Λ j
  let φ_K : MvPolynomial (StrictUpperIndex (m * 2)) K →+* MvPolynomial (Fin 3) K :=
    (MvPolynomial.aeval coordPoly).toRingHom
  let φ_E : MvPolynomial (StrictUpperIndex (m * 2)) E →+* MvPolynomial (Fin 3) K :=
    φ_K.comp (MvPolynomial.map (algebraMap E K))
  let linPoly : Fin 4 → MvPolynomial (StrictUpperIndex (m * 2)) E := fun i ↦
    ∑ p : StrictUpperIndex (m * 2),
      MvPolynomial.C (dualForm i (Pi.single p 1)) * MvPolynomial.X p
  have hφ_lin : ∀ i : Fin 4, φ_E (linPoly i) = Λ i := by
    intro i
    have hpair : ∀ j : Fin 4,
        ∑ p : StrictUpperIndex (m * 2), dualForm i (Pi.single p 1) * b j p =
          if i = j then 1 else 0 := fun j ↦ by
      have hbj : b j = ∑ p : StrictUpperIndex (m * 2), b j p • Pi.single p 1 := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      calc ∑ p : StrictUpperIndex (m * 2), dualForm i (Pi.single p 1) * b j p
          = ∑ p : StrictUpperIndex (m * 2), dualForm i (b j p • Pi.single p 1) :=
              Finset.sum_congr rfl fun p _ ↦ by simp only [map_smul, smul_eq_mul]; ring
        _ = dualForm i (b j) := by rw [← map_sum, ← hbj]
        _ = if i = j then 1 else 0 := hdual i j
    have hC : ∀ c : E, φ_E (MvPolynomial.C c) = MvPolynomial.C (algebraMap E K c) := fun c ↦ by
      simp [φ_E, φ_K, MvPolynomial.algebraMap_eq]
    have hX : ∀ p, φ_E (MvPolynomial.X p) = coordPoly p := fun p ↦ by simp [φ_E, φ_K]
    simp only [linPoly, map_sum, map_mul, hC, hX, coordPoly, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 4,
        ∑ p : StrictUpperIndex (m * 2),
          MvPolynomial.C (algebraMap E K (dualForm i (Pi.single p 1))) *
            (MvPolynomial.C (algebraMap E K (b j p)) * Λ j) =
          MvPolynomial.C (algebraMap E K (if i = j then 1 else 0)) * Λ j := fun j ↦ by
      rw [← hpair j, map_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by simp only [map_mul]; ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  refine ⟨φ_K, linPoly 0, linPoly 2, linPoly 3, ?_, hφ_lin 0, hφ_lin 2, hφ_lin 3⟩
  intro f hf
  rw [RingHom.mem_ker]
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  let pt : StrictUpperIndex (m * 2) → K := fun p ↦ MvPolynomial.eval z (coordPoly p)
  have heval_eq : MvPolynomial.eval z (φ_E f) = MvPolynomial.aeval pt f := by
    have hhom : (MvPolynomial.eval z).comp φ_E = (MvPolynomial.aeval pt).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ_E, φ_K]
      · intro p; simp [φ_E, φ_K, pt]
    exact RingHom.congr_fun hhom f
  rw [heval_eq]
  suffices hpt : pt ∈ MvPolynomial.zeroLocus K (pfaffian2PlusIdeal E cB) from
    (MvPolynomial.mem_zeroLocus_iff.1 hpt) f hf
  rw [mem_zeroLocus_pfaffian2PlusIdeal_iff]
  let μ : Fin 4 → K := fun j ↦ MvPolynomial.eval z (Λ j)
  have hpt_sum : pt = ∑ j : Fin 4, μ j • LinearCode.embedCodeword E K _ (b j) := by
    ext p
    simp only [pt, coordPoly, μ, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, LinearCode.embedCodeword_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hpt_sum, LinearCode.extendScalars_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (μ j) (Submodule.subset_span ⟨b j, hb_mem j, rfl⟩)
  · apply forall_pfaffian_submatrix_eq_zero_of_rank_le_two (Matrix.isAlternating_ofStrictUpper pt)
    let Q_K : Matrix (Fin (m * 2)) (Fin (m * 2)) K := Q.map (algebraMap E K)
    have hmat : Matrix.ofStrictUpper pt =
        Q_Kᵀ * varietyMatrixFamily m h2m (algebraMap E K (Γ.coeff 0))
          (algebraMap E K (Γ.coeff 1)) (algebraMap E K (Γ.coeff 2)) μ * Q_K := by
      rw [← ofStrictUpperLinearMap_apply K (m * 2) pt, hpt_sum, map_sum,
        varietyMatrixFamily_eq_sum_single m h2m _ _ _ μ, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ofStrictUpperLinearMap_apply]
      have hemb : Matrix.ofStrictUpper (LinearCode.embedCodeword E K _ (b j)) =
          Q_Kᵀ * varietyMatrixFamily m h2m (algebraMap E K (Γ.coeff 0))
            (algebraMap E K (Γ.coeff 1)) (algebraMap E K (Γ.coeff 2)) (Pi.single j 1) * Q_K := by
        have hcw : LinearCode.embedCodeword E K _ (b j) = fun p ↦ algebraMap E K (b j p) := by
          ext p; simp only [LinearCode.embedCodeword_apply]
        have h1 : Matrix.ofStrictUpper (LinearCode.embedCodeword E K _ (b j)) =
            (Matrix.ofStrictUpper (b j)).map (algebraMap E K) := by
          rw [hcw, ← map_ofStrictUpper_ringHom]
        have hsingle : (fun r : Fin 4 ↦ algebraMap E K ((Pi.single j 1 : Fin 4 → E) r)) =
            Pi.single j (1 : K) := by
          ext r; by_cases hr : r = j <;> simp [hr]
        rw [h1, hb_ofStrict, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
          map_varietyMatrixFamily, hsingle]
      rw [hemb, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat]
    refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
    rw [rank_varietyMatrixFamily_le_two_iff]
    exact eval_blowupLambda_pfaffian_eq_zero (Γ.coeff 0) (Γ.coeff 1) (Γ.coeff 2) z

/-- **Proposition 4.1 (Coordinate-ring Krull dimension)**: for any square-free binary Goppa code of
degree `2` over an extension `E / F` of degree `m ≥ 2` and any ordered `E`-basis `cB` of
$(\mathscr{G}(\mathbf{x}, \Gamma)^\perp)_E$, the coordinate-ring quotient by the rank-`2` Pfaffian
ideal $\mathcal{P}_2^+(\mathbf{M})$ has Krull dimension at least `3` (`main.tex`, L604–606,
L829–871). -/
theorem three_le_ringKrullDim_quotient_pfaffian2PlusIdeal
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) (h2m : 2 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) {cB : Fin (m * 2) → ι → E}
    (hcB_li : LinearIndependent E cB)
    (hcB_span : Submodule.span E (Set.range cB) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual) :
    3 ≤ ringKrullDim (MvPolynomial (StrictUpperIndex (m * 2)) E ⧸ pfaffian2PlusIdeal E cB) := by
  obtain ⟨φ_K, f₀, f₂, f₃, hker, hf₀, hf₂, hf₃⟩ :=
    exists_blowup_hom_pfaffian2PlusIdeal F hF hm h2m x hsq hdeg hΓ hcB_li hcB_span
  obtain ⟨q₀, q₁, q₂, q₃, hq₀, hq₁, hq₂, hq₃, hI₀, h01, h12, h23⟩ :=
    exists_four_primes_of_blowup_hom (φ_K.comp (MvPolynomial.map (algebraMap E _)))
      hker hf₀ hf₂ hf₃
  rw [ringKrullDim_quotient]
  let S : Set (MvPolynomial (StrictUpperIndex (m * 2)) E) := pfaffian2PlusIdeal E cB
  let p₀ : PrimeSpectrum.zeroLocus S := ⟨⟨q₀, hq₀⟩, (PrimeSpectrum.mem_zeroLocus _ _).2 hI₀⟩
  let p₁ : PrimeSpectrum.zeroLocus S :=
    ⟨⟨q₁, hq₁⟩, (PrimeSpectrum.mem_zeroLocus _ _).2 (hI₀.trans h01.le)⟩
  let p₂ : PrimeSpectrum.zeroLocus S :=
    ⟨⟨q₂, hq₂⟩, (PrimeSpectrum.mem_zeroLocus _ _).2 (hI₀.trans (h01.le.trans h12.le))⟩
  let p₃ : PrimeSpectrum.zeroLocus S :=
    ⟨⟨q₃, hq₃⟩, (PrimeSpectrum.mem_zeroLocus _ _).2
      (hI₀.trans (h01.le.trans (h12.le.trans h23.le)))⟩
  exact three_le_krullDim_of_lt_four
    ((PrimeSpectrum.asIdeal_lt_asIdeal p₀.1 p₁.1).1 h01)
    ((PrimeSpectrum.asIdeal_lt_asIdeal p₁.1 p₂.1).1 h12)
    ((PrimeSpectrum.asIdeal_lt_asIdeal p₂.1 p₃.1).1 h23)

/-- **Proposition 4.1 (Prime-spectrum Zariski Krull dimension)**: the Zariski zero locus
`PrimeSpectrum.zeroLocus (pfaffian2PlusIdeal E cB)` has topological Krull dimension at least `3`. -/
theorem three_le_topologicalKrullDim_primeSpectrum_pfaffian2PlusIdeal
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) (h2m : 2 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) {cB : Fin (m * 2) → ι → E}
    (hcB_li : LinearIndependent E cB)
    (hcB_span : Submodule.span E (Set.range cB) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual) :
    3 ≤ topologicalKrullDim
      (PrimeSpectrum.zeroLocus
        (pfaffian2PlusIdeal E cB : Set (MvPolynomial (StrictUpperIndex (m * 2)) E))) := by
  rw [Ideal.topologicalKrullDim_zeroLocus]
  exact three_le_ringKrullDim_quotient_pfaffian2PlusIdeal F hF hm h2m x hsq hdeg hΓ hcB_li hcB_span

private lemma isIrreducible_preimage_subtype_of_subset {X : Type*} [TopologicalSpace X]
    {V Z : Set X} (hZV : Z ⊆ V) (hZ : IsIrreducible Z) :
    IsIrreducible ((Subtype.val : V → X) ⁻¹' Z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hZ.nonempty
    exact ⟨⟨x, hZV hx⟩, hx⟩
  · rintro u w ⟨U, hU, rfl⟩ ⟨W, hW, rfl⟩ ⟨⟨x, _⟩, hxZ, hxU⟩ ⟨⟨y, _⟩, hyZ, hyW⟩
    obtain ⟨z, hzZ, hzU, hzW⟩ := hZ.isPreirreducible U W hU hW ⟨x, hxZ, hxU⟩ ⟨y, hyZ, hyW⟩
    exact ⟨⟨z, hZV hzZ⟩, hzZ, hzU, hzW⟩

/-- **Proposition 4.1 (Classical affine Zariski Krull dimension over $\overline{E}$)**: for any
square-free binary Goppa code of degree `2` over an extension `E / F` of degree `m ≥ 2` and any
ordered `E`-basis `cB` of $(\mathscr{G}(\mathbf{x}, \Gamma)^\perp)_E$, the classical affine variety
$\mathcal{V}(\mathcal{P}_2^+(\mathbf{M})) \subseteq \overline{E}^{\binom{2m}{2}}$ (equipped with the
subspace Zariski topology induced by `MvPolynomial.relZariskiTopology`) has topological Krull
dimension at least `3` (`main.tex`, Proposition 4.1, L604–606, L829–871). -/
theorem three_le_topologicalKrullDim_pfaffianVariety
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) (h2m : 2 ≤ m)
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) {cB : Fin (m * 2) → ι → E}
    (hcB_li : LinearIndependent E cB)
    (hcB_span : Submodule.span E (Set.range cB) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual) :
    3 ≤ @topologicalKrullDim
      (MvPolynomial.zeroLocus (AlgebraicClosure E) (pfaffian2PlusIdeal E cB))
      (@instTopologicalSpaceSubtype _ _
        (MvPolynomial.relZariskiTopology (AlgebraicClosure E) (AlgebraicClosure E)
          (StrictUpperIndex (m * 2)))) := by
  let K := AlgebraicClosure E
  let σ := StrictUpperIndex (m * 2)
  let _ : TopologicalSpace (σ → K) := MvPolynomial.relZariskiTopology K K σ
  obtain ⟨φ_K, f₀, f₂, f₃, hker, hf₀, hf₂, hf₃⟩ :=
    exists_blowup_hom_pfaffian2PlusIdeal F hF hm h2m x hsq hdeg hΓ hcB_li hcB_span
  have hmap_ker : Ideal.map (MvPolynomial.map (algebraMap E K)) (pfaffian2PlusIdeal E cB) ≤
      RingHom.ker φ_K :=
    Ideal.map_le_iff_le_comap.2 hker
  obtain ⟨q₀, q₁, q₂, q₃, hq₀, hq₁, hq₂, hq₃, hI₀, h01, h12, h23⟩ :=
    exists_four_primes_of_blowup_hom φ_K hmap_ker
      (f₀ := MvPolynomial.map (algebraMap E K) f₀)
      (f₂ := MvPolynomial.map (algebraMap E K) f₂)
      (f₃ := MvPolynomial.map (algebraMap E K) f₃) hf₀ hf₂ hf₃
  let V : Set (σ → K) := MvPolynomial.zeroLocus K (pfaffian2PlusIdeal E cB)
  have hZ₀_sub : MvPolynomial.zeroLocus K q₀ ⊆ V := by
    intro pt hpt p hp
    have hmap_mem : MvPolynomial.map (algebraMap E K) p ∈ q₀ :=
      hI₀ (Ideal.mem_map_of_mem _ hp)
    have hval0 := (MvPolynomial.mem_zeroLocus_iff.1 hpt) _ hmap_mem
    rwa [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hval0
  let mkSub := fun (q : Ideal (MvPolynomial σ K)) (_ : q.IsPrime) (hq : q₀ ≤ q) ↦
    (⟨(Subtype.val : V → (σ → K)) ⁻¹' MvPolynomial.zeroLocus K q,
      isIrreducible_preimage_subtype_of_subset
        ((MvPolynomial.zeroLocus_anti_mono hq).trans hZ₀_sub)
        (MvPolynomial.IsPrime.isIrreducible_zeroLocus q),
      (MvPolynomial.isClosed_zeroLocus_relZariskiTopology q).preimage continuous_subtype_val⟩ :
        TopologicalSpace.IrreducibleCloseds V)
  have hlt_sub : ∀ {P Q : Ideal (MvPolynomial σ K)} [P.IsPrime] [Q.IsPrime]
      (hP : q₀ ≤ P) (hQ : q₀ ≤ Q) (hPQ : P < Q),
      mkSub Q ‹_› hQ < mkSub P ‹_› hP := by
    intro P Q _ _ hP hQ hPQ
    refine lt_of_le_of_ne (Set.preimage_mono (MvPolynomial.zeroLocus_anti_mono hPQ.le)) fun heq ↦ ?_
    have hZP : MvPolynomial.zeroLocus K P ⊆ V :=
      (MvPolynomial.zeroLocus_anti_mono hP).trans hZ₀_sub
    have hZQ : MvPolynomial.zeroLocus K Q ⊆ V :=
      (MvPolynomial.zeroLocus_anti_mono hQ).trans hZ₀_sub
    have hset_eq : MvPolynomial.zeroLocus K Q = MvPolynomial.zeroLocus K P := by
      ext pt
      constructor
      · intro hpt
        have hmem : (⟨pt, hZQ hpt⟩ : V) ∈ (mkSub Q ‹_› hQ : Set V) := hpt
        rw [heq] at hmem
        exact hmem
      · intro hpt
        have hmem : (⟨pt, hZP hpt⟩ : V) ∈ (mkSub P ‹_› hP : Set V) := hpt
        rw [← heq] at hmem
        exact hmem
    have hvan := congrArg (MvPolynomial.vanishingIdeal K) hset_eq
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P] at hvan
    exact hPQ.ne' hvan
  exact three_le_krullDim_of_lt_four
    (hlt_sub (h01.le.trans h12.le) (h01.le.trans (h12.le.trans h23.le)) h23)
    (hlt_sub h01.le (h01.le.trans h12.le) h12)
    (hlt_sub le_rfl h01.le h01)

/-- **Proposition 4.1 (Positive-dimension Goppa code corollary)**: whenever the support `x` is
injective and `2 * m < Fintype.card ι` (so the target dimension `n - 2m` is positive), `3 ≤ m` holds
automatically (`three_le_finrank_of_binary_deg_two_pos_dim`), giving
$\dim \mathcal{V}(\mathcal{P}_2^+(\mathbf{M})) \ge 3$ without assuming `2 ≤ m` separately. -/
theorem three_le_topologicalKrullDim_pfaffianVariety_of_pos_dim
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) {x : ι → E} (hx : Function.Injective x)
    (hn : 2 * m < Fintype.card ι) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) {cB : Fin (m * 2) → ι → E}
    (hcB_li : LinearIndependent E cB)
    (hcB_span : Submodule.span E (Set.range cB) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual) :
    3 ≤ @topologicalKrullDim
      (MvPolynomial.zeroLocus (AlgebraicClosure E) (pfaffian2PlusIdeal E cB))
      (@instTopologicalSpaceSubtype _ _
        (MvPolynomial.relZariskiTopology (AlgebraicClosure E) (AlgebraicClosure E)
          (StrictUpperIndex (m * 2)))) := by
  have hm3 : 3 ≤ m := hm ▸ three_le_finrank_of_binary_deg_two_pos_dim F hF hx (hm ▸ hn)
  exact three_le_topologicalKrullDim_pfaffianVariety F hF hm (by omega) x hsq hdeg hΓ
    hcB_li hcB_span

/-- **Proposition 4.1 for an `[n, n - 2m]` binary Goppa code in the canonical basis
$\mathcal{A}$**: if `goppaCode F x Γ hΓ` has exact dimension `Fintype.card ι - 2 * m` with
`2 * m < Fintype.card ι` and injective `x`, then `canonicalBasisWord F m 2 x (goppaUnit x Γ hΓ)` is
an `E`-basis of $(\mathscr{G}(\mathbf{x}, \Gamma)^\perp)_E$ and its Pfaffian variety has Krull
dimension at least `3`. -/
theorem three_le_topologicalKrullDim_pfaffianVariety_canonicalBasis
    (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) {x : ι → E} (hx : Function.Injective x)
    (hn : 2 * m < Fintype.card ι) {Γ : E[X]} (hsq : Squarefree Γ) (hdeg : Γ.natDegree = 2)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    (hdim : Module.finrank F (goppaCode F x Γ hΓ) = Fintype.card ι - 2 * m) :
    3 ≤ @topologicalKrullDim
      (MvPolynomial.zeroLocus (AlgebraicClosure E)
        (pfaffian2PlusIdeal E (canonicalBasisWord F m 2 x (goppaUnit x Γ hΓ))))
      (@instTopologicalSpaceSubtype _ _
        (MvPolynomial.relZariskiTopology (AlgebraicClosure E) (AlgebraicClosure E)
          (StrictUpperIndex (m * 2)))) := by
  have hcode : goppaCode F x Γ hΓ = alternantCode F 2 x (goppaUnit x Γ hΓ) := by
    rw [goppaCode_def, hdeg]
  have hcA_span : Submodule.span E
      (Set.range (canonicalBasisWord F m 2 x (goppaUnit x Γ hΓ))) =
      LinearCode.extendScalars E (goppaCode F x Γ hΓ).euclideanDual := by
    rw [hcode]
    exact span_canonicalBasisWord F hm 2 x (goppaUnit x Γ hΓ)
  have hcA_li : LinearIndependent E (canonicalBasisWord F m 2 x (goppaUnit x Γ hΓ)) := by
    rw [linearIndependent_canonicalBasisWord_iff F hm x (goppaUnit x Γ hΓ) hn.le, ← hcode]
    exact hdim
  exact three_le_topologicalKrullDim_pfaffianVariety_of_pos_dim F hF hm hx hn hsq hdeg hΓ
    hcA_li hcA_span

/-! ### Non-vacuity witness on the `[8, 2]_2` binary Goppa code over $\mathbb{F}_8$ -/

private lemma squarefree_of_natDegree_eq_two_of_forall_eval_ne_zero {E : Type*} [Field E]
    {Γ : E[X]} (hdeg : Γ.natDegree = 2) (hΓ : ∀ a : E, Γ.eval a ≠ 0) : Squarefree Γ := by
  have hΓ_ne : Γ ≠ 0 := by
    intro h0; simp [h0] at hdeg
  have hirr : Irreducible Γ := by
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro p q hpq
    by_contra hnot
    rw [not_or] at hnot
    have hp0 : p ≠ 0 := fun h ↦ hΓ_ne (by simp [hpq, h])
    have hq0 : q ≠ 0 := fun h ↦ hΓ_ne (by simp [hpq, h])
    have hp_deg : 1 ≤ p.natDegree :=
      Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.2
        (Polynomial.degree_pos_of_ne_zero_of_nonunit hp0 hnot.1))
    have hq_deg : 1 ≤ q.natDegree :=
      Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.2
        (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hnot.2))
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hp1 : p.natDegree = 1 := by omega
    have hlead : p.coeff 1 ≠ 0 := by
      rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.2 hp0
    let r : E := -p.coeff 0 * (p.coeff 1)⁻¹
    have hroot : p.eval r = 0 := by
      rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < 2) r,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, pow_one, mul_one, r]
      calc p.coeff 0 + p.coeff 1 * (-p.coeff 0 * (p.coeff 1)⁻¹)
          = p.coeff 0 - p.coeff 0 * (p.coeff 1 * (p.coeff 1)⁻¹) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hlead, mul_one, sub_self]
    exact hΓ r (by rw [hpq, Polynomial.eval_mul, hroot, zero_mul])
  exact hirr.squarefree

/-- Concrete non-vacuity witness instantiating Proposition 4.1 on the full-support `[8, 2]_2`
binary Goppa code over `GaloisField 2 3` ($\mathbb{F}_8$) with Goppa polynomial
$\Gamma(z) = z^2 + z + 1$. -/
theorem three_le_topologicalKrullDim_pfaffianVariety_gf8_witness :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    3 ≤ @topologicalKrullDim
      (MvPolynomial.zeroLocus (AlgebraicClosure (GaloisField 2 3))
        (pfaffian2PlusIdeal (GaloisField 2 3)
          (canonicalBasisWord (ZMod 2) 3 2 (id : GaloisField 2 3 → GaloisField 2 3)
            (goppaUnit id (Polynomial.X ^ 2 + Polynomial.X + 1) gf8_goppaPoly_ne_zero))))
      (@instTopologicalSpaceSubtype _ _
        (MvPolynomial.relZariskiTopology (AlgebraicClosure (GaloisField 2 3))
          (AlgebraicClosure (GaloisField 2 3)) (StrictUpperIndex (3 * 2)))) := by
  let E := GaloisField 2 3
  let _ : Fintype E := Fintype.ofFinite E
  let Γ : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hm : 3 = Module.finrank (ZMod 2) E :=
    (GaloisField.finrank 2 (by norm_num)).symm
  have hcard : Fintype.card E = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))
  have hdeg : Γ.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.X : E[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [show Γ = (Polynomial.X ^ 2 + Polynomial.X) + 1 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [h1]; simp
  have hsq : Squarefree Γ :=
    squarefree_of_natDegree_eq_two_of_forall_eval_ne_zero hdeg gf8_goppaPoly_ne_zero
  have hdim : Module.finrank (ZMod 2) (goppaCode (ZMod 2) (id : E → E) Γ gf8_goppaPoly_ne_zero) =
      Fintype.card E - 2 * 3 := by
    rw [hcard]
    exact finrank_binaryGoppa_gf8_witness
  exact three_le_topologicalKrullDim_pfaffianVariety_canonicalBasis (ZMod 2) (ZMod.card 2)
    hm Function.injective_id (by omega) hsq hdeg gf8_goppaPoly_ne_zero hdim

end PfaffianVarietyDimension

end Papers.arxiv_2310_20497

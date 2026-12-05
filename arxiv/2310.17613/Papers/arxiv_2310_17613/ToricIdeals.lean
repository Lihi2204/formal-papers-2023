module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.RationalNormalCurve
public import PaperLib.Optimization.IntegerProgramming.GraverBasis
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2310_17613.PartitionIdentity
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Graver Basis of the CSPI Matrix and Cartoon Quadric Ideals

This module continues `Papers.«arxiv-2310.17613».PartitionIdentity` and completes Section 4 of
Adeyemo (`arXiv:2310.17613v1`) in Lean under standard Lean axioms:

1. **Graver basis of the CSPI matrix**: proves that both primitive parity-subidentity exponent
   vectors `cspiOddGraverVec ℓ` and `cspiEvenGraverVec ℓ` belong to the integer Graver basis
   `(cspiMatrix ℓ).graverBasis`, and constructs the explicit additional Graver-basis element
   `cspiTwoOneGraverVec` ($2 e_0 - e_1$) showing that `(cspiMatrix ℓ).graverBasis` strictly
   contains the four signed parity-subidentity vectors for every $\ell \ge 2$.
2. **Cartoon diagram combinatorics and unconditional resolution of the cartoon quadric conjecture**:
   adjacent-layer vs. distance-$2$ colour separation and edge counts on `staircaseGraph`, the
   homogeneous quadric ideal `cartoonIdeal` and quotient algebra `cartoonAlgebra`, comparison with
   the rational normal curve and $\ker(x_k \mapsto t^k)$, and a complete Gröbner-basis proof of
   all claims on `cartoonIdeal` (minimal generation by $\ell - 1$ quadrics, Krull dimension $2$ of
   `cartoonAlgebra`, finite integral extension over $K[x_0, x_\ell]$, and exact graded Hilbert
   polynomial of degree $1$ and projective multiplicity $2^{\ell - 1}$).

## Main declarations

- `Papers.«arxiv-2310.17613».cspiOddGraverVec`,
  `Papers.«arxiv-2310.17613».cspiEvenGraverVec`,
  `Papers.«arxiv-2310.17613».cspiOddGraverVec_mem_graverBasis`,
  `Papers.«arxiv-2310.17613».cspiEvenGraverVec_mem_graverBasis`,
  `Papers.«arxiv-2310.17613».cspiTwoOneGraverVec`,
  `Papers.«arxiv-2310.17613».cspiTwoOneGraverVec_mem_graverBasis_sdiff`,
  `Papers.«arxiv-2310.17613».graverBasis_cspiMatrix_ne_subidentities`,
  `Papers.«arxiv-2310.17613».cartoonQuadric`,
  `Papers.«arxiv-2310.17613».cartoonIdeal`,
  `Papers.«arxiv-2310.17613».cartoonAlgebra`,
  `Papers.«arxiv-2310.17613».cartoonHomogeneousIdeal`,
  `Papers.«arxiv-2310.17613».cartoonZeroLocus`,
  `Papers.«arxiv-2310.17613».cartoonProjectiveEmbedding`,
  `Papers.«arxiv-2310.17613».range_rationalNormalCurve_subset_cartoonZeroLocus`,
  `Papers.«arxiv-2310.17613».range_rationalNormalCurve_ssubset_cartoonZeroLocus`,
  `Papers.«arxiv-2310.17613».cartoonIdeal_three_eq_span`,
  `Papers.«arxiv-2310.17613».cartoonIdeal_le_ker_aeval`,
  `Papers.«arxiv-2310.17613».isGroebnerBasis_cartoonIdeal`,
  `Papers.«arxiv-2310.17613».cartoonQuadric_notMem_span_others`,
  `Papers.«arxiv-2310.17613».ringKrullDim_cartoonAlgebra`,
  `Papers.«arxiv-2310.17613».cartoonHilbertPoly`,
  `Papers.«arxiv-2310.17613».finrank_cartoonHomogeneousIdeal_quotientGrading`,
  `Papers.«arxiv-2310.17613».finrank_cartoonHomogeneousIdeal_quotientGrading_eq_eval`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, Section 4,
lines 706–816):

- Section 4, Remark 4.2 Graver basis analysis (lines 706–711):
  `cspiOddGraverVec`, `cspiEvenGraverVec`, `cspiOddGraverVec_mem_graverBasis`,
  `cspiEvenGraverVec_mem_graverBasis`, `cspiTwoOneGraverVec`,
  `cspiTwoOneGraverVec_mem_graverBasis_sdiff`, `graverBasis_cspiMatrix_ne_subidentities`.
- Section 4, cartoon diagram, Eqs. (4.3)–(4.6), and Conjecture 2 (lines 713–816):
  `diagonalLayer_subset_oddLayerCells`, `diagonalLayer_subset_evenLayerCells`,
  `not_staircaseGraph_adj_diagonalLayer_sub_two`, `card_interLayerEdges_weight_layer`,
  `card_interLayerEdges_five_two_ne`, `cartoonQuadric`, `cartoonIdeal`, `cartoonAlgebra`,
  `isHomogeneous_cartoonQuadric`, `isHomogeneous_cartoonIdeal`, `cartoonHomogeneousIdeal`,
  `cartoonIdeal_three_eq_span`, `cartoonQuadric_eq_hankelQuadric`,
  `eval_rationalNormalMonomials_cartoonQuadric`, `cartoonZeroLocus`, `cartoonProjectiveEmbedding`,
  `range_rationalNormalCurve_subset_cartoonZeroLocus`,
  `range_rationalNormalCurve_ssubset_cartoonZeroLocus`, `cartoonIdeal_le_ker_aeval`,
  `crossQuadric_mem_ker_aeval_sdiff_cartoonIdeal`, `isGroebnerBasis_cartoonIdeal`,
  `cartoonQuadric_injective`, `cartoonQuadric_notMem_span_others`,
  `ringKrullDim_cartoonAlgebra`, `cartoonHilbertPoly`, `cartoonHilbertPoly_natDegree`,
  `cartoonHilbertPoly_leadingCoeff`, `finrank_cartoonHomogeneousIdeal_quotientGrading`,
  `finrank_cartoonHomogeneousIdeal_quotientGrading_eq_eval`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2310_17613

/-! ### 1. Graver Basis of the CSPI Matrix -/

/-- Exponent vector in `Fin (ℓ + 2) → ℤ` of the odd-parts primitive subidentity. -/
def cspiOddGraverVec (ℓ : ℕ) : Fin (ℓ + 2) → ℤ := fun i ↦
  if i.1 < ℓ then (if Odd (i.1 + 1) then 1 else 0)
  else if i = (if Odd ℓ then cspiMuIdx ℓ else cspiKappaIdx ℓ) then -1 else 0
/-- Definitional formula for `cspiOddGraverVec`. -/
theorem cspiOddGraverVec_apply (ℓ : ℕ) (i : Fin (ℓ + 2)) :
    cspiOddGraverVec ℓ i =
      if i.1 < ℓ then (if Odd (i.1 + 1) then 1 else 0)
      else if i = (if Odd ℓ then cspiMuIdx ℓ else cspiKappaIdx ℓ) then -1 else 0 := by
  rfl
/-- Exponent vector in `Fin (ℓ + 2) → ℤ` of the even-parts primitive subidentity. -/
def cspiEvenGraverVec (ℓ : ℕ) : Fin (ℓ + 2) → ℤ := fun i ↦
  if i.1 < ℓ then (if Even (i.1 + 1) then 1 else 0)
  else if i = (if Odd ℓ then cspiKappaIdx ℓ else cspiMuIdx ℓ) then -1 else 0
/-- Definitional formula for `cspiEvenGraverVec`. -/
theorem cspiEvenGraverVec_apply (ℓ : ℕ) (i : Fin (ℓ + 2)) :
    cspiEvenGraverVec ℓ i =
      if i.1 < ℓ then (if Even (i.1 + 1) then 1 else 0)
      else if i = (if Odd ℓ then cspiKappaIdx ℓ else cspiMuIdx ℓ) then -1 else 0 := by
  rfl

/-- General Graver-minimality helper for `{0, 1}`-part subsets summing to a single target column. -/
private lemma subset_sub_single_mem_graverBasis {ℓ : ℕ} (S : Finset (Fin ℓ))
    (k : Fin (ℓ + 2)) (hk : ℓ ≤ k.1)
    (hsum : ∑ j ∈ S, (j.1 + 1) = cspiWeight ℓ k) :
    (fun i : Fin (ℓ + 2) ↦
      if hi : i.1 < ℓ then (if (⟨i.1, hi⟩ : Fin ℓ) ∈ S then (1 : ℤ) else 0)
      else if i = k then -1 else 0) ∈ (cspiMatrix ℓ).graverBasis := by
  let g : Fin (ℓ + 2) → ℤ := fun i ↦
    if hi : i.1 < ℓ then (if (⟨i.1, hi⟩ : Fin ℓ) ∈ S then (1 : ℤ) else 0)
    else if i = k then -1 else 0
  have hgk : g k = -1 := by simp [g, show ¬ (k.1 < ℓ) by omega]
  have hg_part : ∀ j : Fin ℓ, g (cspiPartIdx ℓ j) = if j ∈ S then 1 else 0 := fun j ↦ by
    simp [g, j.2]
  have hg_other : ∀ i : Fin (ℓ + 2), ¬ i.1 < ℓ → i ≠ k → g i = 0 := fun i hi hik ↦ by
    simp [g, hi, hik]
  have hdecomp : ∀ x : Fin (ℓ + 2) → ℤ,
      ((cspiMatrix ℓ).mulVecLin x) 0 =
        (∑ j : Fin ℓ, ((j.1 + 1 : ℕ) : ℤ) * x (cspiPartIdx ℓ j)) +
          ((μCard ℓ : ℤ) * x (cspiMuIdx ℓ) + (κCard ℓ : ℤ) * x (cspiKappaIdx ℓ)) := by
    intro x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, cspiMatrix_apply]
    rw [Fin.sum_univ_add (fun i : Fin (ℓ + 2) ↦ (cspiWeight ℓ i : ℤ) * x i)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : Fin.castAdd 2 j = cspiPartIdx ℓ j := by ext; simp
      rw [hj, cspiWeight_cspiPartIdx]
    · rw [Fin.sum_univ_two]
      have h0 : Fin.natAdd ℓ (0 : Fin 2) = cspiMuIdx ℓ := by ext; simp
      have h1 : Fin.natAdd ℓ (1 : Fin 2) = cspiKappaIdx ℓ := by ext; simp
      rw [h0, h1, cspiWeight_cspiMuIdx, cspiWeight_cspiKappaIdx]
  have hk_cases : k = cspiMuIdx ℓ ∨ k = cspiKappaIdx ℓ := by
    by_cases h1 : k.1 = ℓ
    · exact Or.inl (by ext; simp [h1])
    · exact Or.inr (by ext; simp; omega)
  have hg_ker : g ∈ LinearMap.ker (cspiMatrix ℓ).mulVecLin := by
    rw [LinearMap.mem_ker]
    ext r; fin_cases r
    change ((cspiMatrix ℓ).mulVecLin g) 0 = 0
    rw [hdecomp]
    have hsum1 :
        (∑ j : Fin ℓ, ((j.1 + 1 : ℕ) : ℤ) * g (cspiPartIdx ℓ j)) =
          ((∑ j ∈ S, (j.1 + 1) : ℕ) : ℤ) := by
      simp_rw [hg_part, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Nat.cast_sum]
    rw [hsum1, hsum]
    rcases hk_cases with rfl | rfl
    · have hne : cspiKappaIdx ℓ ≠ cspiMuIdx ℓ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [cspiWeight_cspiMuIdx, hgk, hg_other (cspiKappaIdx ℓ) (by simp) hne]; ring
    · have hne : cspiMuIdx ℓ ≠ cspiKappaIdx ℓ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [cspiWeight_cspiKappaIdx, hgk, hg_other (cspiMuIdx ℓ) (by simp) hne]; ring
  have hg_ne : g ≠ 0 := by
    intro h0; have hk0 : g k = 0 := congrFun h0 k; rw [hgk] at hk0; norm_num at hk0
  rw [Matrix.mem_graverBasis_iff]
  refine ⟨hg_ker, hg_ne, fun h hh_ker hh_ne hconf ↦ ?_⟩
  rw [conformalLe_iff] at hconf
  have hh_zero : ∀ i, g i = 0 → h i = 0 := by
    intro i hgi
    have habs : |h i| ≤ |g i| := (hconf i).2
    rw [hgi, abs_zero] at habs; exact abs_nonpos_iff.mp habs
  have hh_part_bounds : ∀ j ∈ S, 0 ≤ h (cspiPartIdx ℓ j) ∧ h (cspiPartIdx ℓ j) ≤ 1 := by
    intro j hj
    have hc1 : 0 ≤ h (cspiPartIdx ℓ j) * g (cspiPartIdx ℓ j) := (hconf _).1
    have hc2 : |h (cspiPartIdx ℓ j)| ≤ |g (cspiPartIdx ℓ j)| := (hconf _).2
    rw [hg_part, ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot] at hc1 hc2
    rw [abs_one] at hc2
    rcases abs_le.mp hc2 with ⟨_, hhi⟩
    exact ⟨by nlinarith, hhi⟩
  have hh_part_out : ∀ j ∉ S, h (cspiPartIdx ℓ j) = 0 := fun j hj ↦
    hh_zero _ (by simp [hg_part, hj])
  have hhk_bounds : -1 ≤ h k ∧ h k ≤ 0 := by
    have hc1 : 0 ≤ h k * g k := (hconf k).1
    have hc2 : |h k| ≤ |g k| := (hconf k).2
    rw [hgk] at hc1 hc2; rw [abs_neg, abs_one] at hc2
    rcases abs_le.mp hc2 with ⟨hlo, _⟩
    exact ⟨hlo, by nlinarith⟩
  have hh_eq : (∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j)) +
      (cspiWeight ℓ k : ℤ) * h k = 0 := by
    have hker0 : ((cspiMatrix ℓ).mulVecLin h) 0 = 0 := by rw [LinearMap.mem_ker.mp hh_ker]; rfl
    rw [hdecomp] at hker0
    have hsum_part :
        (∑ j : Fin ℓ, ((j.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j)) =
          ∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS; rw [hh_part_out j hjS, mul_zero]
    rw [hsum_part] at hker0
    rcases hk_cases with rfl | rfl
    · have hne : cspiKappaIdx ℓ ≠ cspiMuIdx ℓ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [hh_zero (cspiKappaIdx ℓ) (hg_other _ (by simp) hne)] at hker0
      rw [cspiWeight_cspiMuIdx]; linarith
    · have hne : cspiMuIdx ℓ ≠ cspiKappaIdx ℓ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [hh_zero (cspiMuIdx ℓ) (hg_other _ (by simp) hne)] at hker0
      rw [cspiWeight_cspiKappaIdx]; linarith
  have hhk_neg_one : h k = -1 := by
    rcases (by omega : h k = 0 ∨ h k = -1) with h0 | hm1
    · exfalso
      rw [h0, mul_zero, add_zero] at hh_eq
      have hall0 : ∀ j ∈ S, h (cspiPartIdx ℓ j) = 0 := by
        by_contra hnot; push Not at hnot; rcases hnot with ⟨j₀, hj₀, hne0⟩
        have hb₀ := hh_part_bounds j₀ hj₀
        have hpos₀ : 0 < ((j₀.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j₀) :=
          mul_pos (by positivity) (by omega)
        have hnonneg : ∀ j ∈ S, 0 ≤ ((j.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j) :=
          fun j hj ↦ mul_nonneg (by positivity) (hh_part_bounds j hj).1
        have hsum_pos : 0 < ∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j) :=
          lt_of_lt_of_le hpos₀ (Finset.single_le_sum hnonneg hj₀)
        omega
      apply hh_ne; ext i
      by_cases hi : i.1 < ℓ
      · have hi_eq : i = cspiPartIdx ℓ ⟨i.1, hi⟩ := by ext; simp
        rw [hi_eq, Pi.zero_apply]
        by_cases hmS : (⟨i.1, hi⟩ : Fin ℓ) ∈ S
        · exact hall0 _ hmS
        · exact hh_part_out _ hmS
      · by_cases hik : i = k
        · subst hik; exact h0
        · exact hh_zero i (hg_other i hi hik)
    · exact hm1
  have hall_one : ∀ j ∈ S, h (cspiPartIdx ℓ j) = 1 := by
    rw [hhk_neg_one, ← hsum, Nat.cast_sum] at hh_eq
    have hdiff : ∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * (1 - h (cspiPartIdx ℓ j)) = 0 := by
      have hexp :
          ∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * (1 - h (cspiPartIdx ℓ j)) =
            (∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ)) -
              ∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * h (cspiPartIdx ℓ j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    intro j₀ hj₀; by_contra hne1
    have hb₀ := hh_part_bounds j₀ hj₀
    have hpos₀ : 0 < ((j₀.1 + 1 : ℕ) : ℤ) * (1 - h (cspiPartIdx ℓ j₀)) :=
      mul_pos (by positivity) (by omega)
    have hnonneg : ∀ j ∈ S, 0 ≤ ((j.1 + 1 : ℕ) : ℤ) * (1 - h (cspiPartIdx ℓ j)) :=
      fun j hj ↦ mul_nonneg (by positivity) (by linarith [(hh_part_bounds j hj).2])
    have hsum_pos : 0 < ∑ j ∈ S, ((j.1 + 1 : ℕ) : ℤ) * (1 - h (cspiPartIdx ℓ j)) :=
      lt_of_lt_of_le hpos₀ (Finset.single_le_sum hnonneg hj₀)
    omega
  ext i
  change h i = g i
  by_cases hi : i.1 < ℓ
  · have hi_eq : i = cspiPartIdx ℓ ⟨i.1, hi⟩ := by ext; simp
    rw [hi_eq, hg_part]
    by_cases hmS : (⟨i.1, hi⟩ : Fin ℓ) ∈ S
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmS hnot, hall_one _ hmS]
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hmS, hh_part_out _ hmS]
  · by_cases hik : i = k
    · subst hik; rw [hgk, hhk_neg_one]
    · rw [hg_other i hi hik, hh_zero i (hg_other i hi hik)]

/-- For every `ℓ`, `cspiOddGraverVec ℓ` belongs to `(cspiMatrix ℓ).graverBasis`. -/
theorem cspiOddGraverVec_mem_graverBasis (ℓ : ℕ) :
    cspiOddGraverVec ℓ ∈ (cspiMatrix ℓ).graverBasis := by
  convert subset_sub_single_mem_graverBasis
    (Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)))
    (if Odd ℓ then cspiMuIdx ℓ else cspiKappaIdx ℓ)
    (by split_ifs <;> simp)
    (by rw [sum_fin_odd_eq]; split_ifs <;> simp) using 1
  ext i; simp [cspiOddGraverVec_apply]

/-- For every `ℓ`, `cspiEvenGraverVec ℓ` belongs to `(cspiMatrix ℓ).graverBasis`. -/
theorem cspiEvenGraverVec_mem_graverBasis (ℓ : ℕ) :
    cspiEvenGraverVec ℓ ∈ (cspiMatrix ℓ).graverBasis := by
  convert subset_sub_single_mem_graverBasis
    (Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)))
    (if Odd ℓ then cspiKappaIdx ℓ else cspiMuIdx ℓ)
    (by split_ifs <;> simp)
    (by rw [sum_fin_even_eq]; split_ifs <;> simp) using 1
  ext i; simp [cspiEvenGraverVec_apply]

/-- Additional Graver-basis vector $2 e_0 - e_1$ (representing $2 \cdot 1 - 1 \cdot 2 = 0$) in
`Fin (ℓ + 2) → ℤ` for `2 ≤ ℓ`. -/
def cspiTwoOneGraverVec {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Fin (ℓ + 2) → ℤ :=
  Pi.single (cspiPartIdx ℓ ⟨0, by omega⟩) 2 - Pi.single (cspiPartIdx ℓ ⟨1, by omega⟩) 1

/-- Coordinate formula for `cspiTwoOneGraverVec`. -/
theorem cspiTwoOneGraverVec_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin (ℓ + 2)) :
    cspiTwoOneGraverVec hℓ i =
      if i.1 = 0 then 2 else if i.1 = 1 then -1 else 0 := by
  dsimp [cspiTwoOneGraverVec]
  by_cases h0 : i = cspiPartIdx ℓ ⟨0, by omega⟩
  · subst h0; simp [Fin.ext_iff]
  · by_cases h1 : i = cspiPartIdx ℓ ⟨1, by omega⟩
    · subst h1; simp [Fin.ext_iff]
    · have hv0 : i.1 ≠ 0 := fun hv ↦ h0 (by ext; simp [hv])
      have hv1 : i.1 ≠ 1 := fun hv ↦ h1 (by ext; simp [hv])
      simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, hv0, hv1]

/-- For every `2 ≤ ℓ`, `cspiTwoOneGraverVec hℓ` lies in `(cspiMatrix ℓ).graverBasis` and is
distinct from all four signed parity-subidentity vectors `± cspiOddGraverVec ℓ`,
`± cspiEvenGraverVec ℓ`. -/
theorem cspiTwoOneGraverVec_mem_graverBasis_sdiff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    cspiTwoOneGraverVec hℓ ∈
      (cspiMatrix ℓ).graverBasis \
        {cspiOddGraverVec ℓ, -cspiOddGraverVec ℓ,
          cspiEvenGraverVec ℓ, -cspiEvenGraverVec ℓ} := by
  let i₀ : Fin (ℓ + 2) := cspiPartIdx ℓ ⟨0, by omega⟩
  let i₁ : Fin (ℓ + 2) := cspiPartIdx ℓ ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_graverBasis_iff]
    have hg_ker : cspiTwoOneGraverVec hℓ ∈ LinearMap.ker (cspiMatrix ℓ).mulVecLin := by
      rw [LinearMap.mem_ker]
      ext r; fin_cases r
      change ((cspiMatrix ℓ).mulVecLin (cspiTwoOneGraverVec hℓ)) 0 = 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, cspiMatrix_apply,
        cspiTwoOneGraverVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hs0 :
          (∑ x : Fin (ℓ + 2),
            (cspiWeight ℓ x : ℤ) * (Pi.single i₀ (2 : ℤ) : Fin (ℓ + 2) → ℤ) x) = 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hs1 :
          (∑ x : Fin (ℓ + 2),
            (cspiWeight ℓ x : ℤ) * (Pi.single i₁ (1 : ℤ) : Fin (ℓ + 2) → ℤ) x) = 2 := by
        rw [Finset.sum_eq_single i₁]
        · simp [i₁]
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hs0, hs1, sub_self]
    have hg_ne : cspiTwoOneGraverVec hℓ ≠ 0 := by
      intro h0
      have hval := congrFun h0 i₀
      rw [cspiTwoOneGraverVec_apply] at hval
      simp [i₀] at hval
    refine ⟨hg_ker, hg_ne, fun h hh_ker hh_ne hconf ↦ ?_⟩
    rw [conformalLe_iff] at hconf
    have hh_other : ∀ i : Fin (ℓ + 2), i ≠ i₀ → i ≠ i₁ → h i = 0 := by
      intro i h0 h1
      have hc := (hconf i).2
      have hv0 : i.1 ≠ 0 := fun hv ↦ h0 (by ext; simp [i₀, hv])
      have hv1 : i.1 ≠ 1 := fun hv ↦ h1 (by ext; simp [i₁, hv])
      rw [cspiTwoOneGraverVec_apply, ite_eq_right_iff.mpr fun hv ↦ absurd hv hv0,
        ite_eq_right_iff.mpr fun hv ↦ absurd hv hv1, abs_zero] at hc
      exact abs_nonpos_iff.mp hc
    have hh0 : 0 ≤ h i₀ ∧ h i₀ ≤ 2 := by
      have hc1 : 0 ≤ h i₀ * cspiTwoOneGraverVec hℓ i₀ := (hconf i₀).1
      have hc2 : |h i₀| ≤ |cspiTwoOneGraverVec hℓ i₀| := (hconf i₀).2
      rw [cspiTwoOneGraverVec_apply] at hc1 hc2
      simp only [i₀, val_cspiPartIdx, ite_true] at hc1 hc2
      rcases abs_le.mp hc2 with ⟨_, hhi⟩
      norm_num at hc1 hhi
      exact ⟨by nlinarith, hhi⟩
    have hh1 : -1 ≤ h i₁ ∧ h i₁ ≤ 0 := by
      have hc1 : 0 ≤ h i₁ * cspiTwoOneGraverVec hℓ i₁ := (hconf i₁).1
      have hc2 : |h i₁| ≤ |cspiTwoOneGraverVec hℓ i₁| := (hconf i₁).2
      rw [cspiTwoOneGraverVec_apply] at hc1 hc2
      simp only [i₁, val_cspiPartIdx, one_ne_zero, ite_false, ite_true] at hc1 hc2
      rcases abs_le.mp hc2 with ⟨hlo, _⟩
      norm_num at hc1 hlo
      exact ⟨hlo, by nlinarith⟩
    have hrel : h i₀ + 2 * h i₁ = 0 := by
      have hker0 : ((cspiMatrix ℓ).mulVecLin h) 0 = 0 := by rw [LinearMap.mem_ker.mp hh_ker]; rfl
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, cspiMatrix_apply] at hker0
      have hpair : ({i₀, i₁} : Finset (Fin (ℓ + 2))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair] at hker0
      · rw [Finset.sum_pair hi01] at hker0
        simp only [i₀, i₁, cspiWeight_cspiPartIdx] at hker0
        norm_num at hker0
        linarith
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hh_other i hi.1 hi.2, mul_zero]
    have hvals : h i₀ = 2 ∧ h i₁ = -1 := by
      by_cases h10 : h i₁ = 0
      · exfalso
        have h00 : h i₀ = 0 := by omega
        apply hh_ne; ext i
        by_cases ha : i = i₀
        · subst ha; exact h00
        · by_cases hb : i = i₁
          · subst hb; exact h10
          · exact hh_other i ha hb
      · omega
    ext i
    by_cases ha : i = i₀
    · subst ha; rw [hvals.1, cspiTwoOneGraverVec_apply]; simp [i₀]
    · by_cases hb : i = i₁
      · subst hb; rw [hvals.2, cspiTwoOneGraverVec_apply]; simp [i₁]
      · have hv0 : i.1 ≠ 0 := fun hv ↦ ha (by ext; simp [i₀, hv])
        have hv1 : i.1 ≠ 1 := fun hv ↦ hb (by ext; simp [i₁, hv])
        rw [hh_other i ha hb, cspiTwoOneGraverVec_apply]; simp [hv0, hv1]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro heq; have hv := congrFun heq i₀;
       simp [cspiTwoOneGraverVec_apply, cspiOddGraverVec_apply, cspiEvenGraverVec_apply, i₀,
         show 0 < ℓ by omega] at hv)

/-- For every `2 ≤ ℓ` (and in particular every `5 ≤ ℓ`), `(cspiMatrix ℓ).graverBasis` is strictly
larger than the four signed parity-subidentity vectors. -/
theorem graverBasis_cspiMatrix_ne_subidentities {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiMatrix ℓ).graverBasis ≠
      {cspiOddGraverVec ℓ, -cspiOddGraverVec ℓ,
        cspiEvenGraverVec ℓ, -cspiEvenGraverVec ℓ} := fun heq ↦
  (cspiTwoOneGraverVec_mem_graverBasis_sdiff hℓ).2
    (heq ▸ (cspiTwoOneGraverVec_mem_graverBasis_sdiff hℓ).1)

/-! ### 3. Cartoon Diagram and Unconditional Proof of Conjecture 2 -/

/-- Every odd-indexed anti-diagonal layer $V_k$ is contained in the odd-colour class
`oddLayerCells ℓ`. -/
theorem diagonalLayer_subset_oddLayerCells {ℓ k : ℕ} (hk : Odd k) :
    diagonalLayer ℓ k ⊆ oddLayerCells ℓ := by
  intro c hc
  rw [mem_diagonalLayer_iff] at hc
  rw [mem_oddLayerCells_iff]
  have heq : ℓ - (c.1.1 + c.1.2) = k := by omega
  rwa [heq]

/-- Every even-indexed anti-diagonal layer $V_k$ is contained in the even-colour class
`evenLayerCells ℓ`. -/
theorem diagonalLayer_subset_evenLayerCells {ℓ k : ℕ} (hk : Even k) :
    diagonalLayer ℓ k ⊆ evenLayerCells ℓ := by
  intro c hc
  rw [mem_diagonalLayer_iff] at hc
  rw [mem_evenLayerCells_iff]
  have heq : ℓ - (c.1.1 + c.1.2) = k := by omega
  rwa [heq]

/-- Distance-$2$ layers $V_k$ and $V_{k-2}$ ($3 \le k$) share the same colour class and therefore
have no edges between them in `staircaseGraph ℓ`. -/
theorem not_staircaseGraph_adj_diagonalLayer_sub_two {ℓ k : ℕ} (hk : 3 ≤ k)
    {u v : YoungDiagram.staircase ℓ}
    (hu : u ∈ diagonalLayer ℓ k) (hv : v ∈ diagonalLayer ℓ (k - 2)) :
    ¬ (staircaseGraph ℓ).Adj u v := by
  rcases Nat.even_or_odd k with hev | hodd
  · have hev2 : Even (k - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    exact (isIndepSet_oddLayerCells_and_evenLayerCells ℓ).2
      (diagonalLayer_subset_evenLayerCells hev hu)
      (diagonalLayer_subset_evenLayerCells hev2 hv)
      (fun h ↦ by subst h; rw [mem_diagonalLayer_iff] at hu hv; omega)
  · have hodd2 : Odd (k - 2) := by rcases hodd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    exact (isIndepSet_oddLayerCells_and_evenLayerCells ℓ).1
      (diagonalLayer_subset_oddLayerCells hodd hu)
      (diagonalLayer_subset_oddLayerCells hodd2 hv)
      (fun h ↦ by subst h; rw [mem_diagonalLayer_iff] at hu hv; omega)

/-- Under cardinality-weight indexing $W_k = V_{\ell + 1 - k}$ ($|W_k| = k$), the number of edges
between $W_k$ and $W_{k-1}$ equals $2(k - 1)$ for all $2 \le k \le \ell$. -/
theorem card_interLayerEdges_weight_layer {ℓ k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ ℓ) :
    (interLayerEdges ℓ (ℓ + 1 - k)).card = 2 * (k - 1) := by
  rw [card_interLayerEdges_staircaseGraph (by omega) (by omega)]
  omega

/-- Under anti-diagonal layer indexing ($|V_i| = \ell + 1 - i$), at $\ell = 5, i = 2$ the edge
count between $V_2$ and $V_3$ is $6 \ne 2(3 - 1)$. -/
theorem card_interLayerEdges_five_two_ne : (interLayerEdges 5 2).card ≠ 2 * (3 - 1) := by
  rw [card_interLayerEdges_staircaseGraph (by omega) (by omega)]
  decide

/-- The $i$-th cartoon quadric $x_{\ell - 2 - i} x_{\ell - i} - x_{\ell - 1 - i}^2$ in
`MvPolynomial (Fin (ℓ + 1)) R` for `i : Fin (ℓ - 1)`. -/
noncomputable def cartoonQuadric (R : Type*) [CommRing R] (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    MvPolynomial (Fin (ℓ + 1)) R :=
  MvPolynomial.X ⟨ℓ - 2 - i.1, by omega⟩ * MvPolynomial.X ⟨ℓ - i.1, by omega⟩ -
    MvPolynomial.X ⟨ℓ - 1 - i.1, by omega⟩ ^ 2

/-- Definitional formula for `cartoonQuadric`. -/
theorem cartoonQuadric_def (R : Type*) [CommRing R] (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    cartoonQuadric R ℓ i =
      MvPolynomial.X ⟨ℓ - 2 - i.1, by omega⟩ * MvPolynomial.X ⟨ℓ - i.1, by omega⟩ -
        MvPolynomial.X ⟨ℓ - 1 - i.1, by omega⟩ ^ 2 := by
  rfl

/-- The cartoon quadric ideal
$\mathcal{I}_{\mathcal{C}} =
\langle x_{\ell-2-i} x_{\ell-i} - x_{\ell-1-i}^2 : 0 \le i \le \ell - 2 \rangle$. -/
noncomputable def cartoonIdeal (R : Type*) [CommRing R] (ℓ : ℕ) :
    Ideal (MvPolynomial (Fin (ℓ + 1)) R) :=
  Ideal.span (Set.range (cartoonQuadric R ℓ))

/-- Definitional formula for `cartoonIdeal`. -/
theorem cartoonIdeal_def (R : Type*) [CommRing R] (ℓ : ℕ) :
    cartoonIdeal R ℓ = Ideal.span (Set.range (cartoonQuadric R ℓ)) := by
  rfl

/-- Homogeneous coordinate ring $R[x_0, \dots, x_\ell] / \mathcal{I}_{\mathcal{C}}$ of the
cartoon diagram. -/
abbrev cartoonAlgebra (R : Type*) [CommRing R] (ℓ : ℕ) :=
  MvPolynomial (Fin (ℓ + 1)) R ⧸ cartoonIdeal R ℓ

/-- Each generator `cartoonQuadric R ℓ i` is homogeneous of degree $2$. -/
theorem isHomogeneous_cartoonQuadric (R : Type*) [CommRing R] (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    (cartoonQuadric R ℓ i).IsHomogeneous 2 := by
  rw [cartoonQuadric_def]
  exact ((MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _)).sub
    (by simpa [one_mul] using (MvPolynomial.isHomogeneous_X R _).pow 2)

section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- `cartoonIdeal R ℓ` is a homogeneous ideal with respect to total degree. -/
theorem isHomogeneous_cartoonIdeal (R : Type*) [CommRing R] (ℓ : ℕ) :
    (cartoonIdeal R ℓ).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (ℓ + 1)) R) := by
  rw [cartoonIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨2, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (isHomogeneous_cartoonQuadric R ℓ i)⟩

/-- `cartoonIdeal R ℓ` packaged as a `HomogeneousIdeal` for total-degree grading. -/
noncomputable def cartoonHomogeneousIdeal (R : Type*) [CommRing R] (ℓ : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (ℓ + 1)) R) :=
  ⟨cartoonIdeal R ℓ, isHomogeneous_cartoonIdeal R ℓ⟩

end

/-- Concrete $\ell = 3$ specialization of `cartoonIdeal`:
$\mathcal{I}_{\mathcal{C}} = \langle x_0 x_2 - x_1^2, x_1 x_3 - x_2^2 \rangle$. -/
theorem cartoonIdeal_three_eq_span (R : Type*) [CommRing R] :
    cartoonIdeal R 3 =
      Ideal.span
        {MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
         MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2} := by
  rw [cartoonIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_range, cartoonQuadric_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- Each cartoon quadric coincides with the adjacent-minor Hankel quadric
`MvPolynomial.hankelQuadric R ℓ ⟨ℓ - 2 - i, _⟩ ⟨ℓ - 1 - i, _⟩` of the rational normal curve. -/
theorem cartoonQuadric_eq_hankelQuadric (R : Type*) [CommRing R] (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    cartoonQuadric R ℓ i =
      MvPolynomial.hankelQuadric R ℓ ⟨ℓ - 2 - i.1, by omega⟩ ⟨ℓ - 1 - i.1, by omega⟩ := by
  have hi : i.1 < ℓ - 1 := i.2
  rw [cartoonQuadric_def, MvPolynomial.hankelQuadric_def, sq]
  have h1 : (⟨ℓ - 2 - i.1, by omega⟩ : Fin ℓ).castSucc = (⟨ℓ - 2 - i.1, by omega⟩ : Fin (ℓ + 1)) :=
    rfl
  have h2 : (⟨ℓ - 1 - i.1, by omega⟩ : Fin ℓ).succ = (⟨ℓ - i.1, by omega⟩ : Fin (ℓ + 1)) := by
    ext; simp; omega
  have h3 : (⟨ℓ - 2 - i.1, by omega⟩ : Fin ℓ).succ = (⟨ℓ - 1 - i.1, by omega⟩ : Fin (ℓ + 1)) := by
    ext; simp; omega
  have h4 : (⟨ℓ - 1 - i.1, by omega⟩ : Fin ℓ).castSucc =
      (⟨ℓ - 1 - i.1, by omega⟩ : Fin (ℓ + 1)) := rfl
  rw [h1, h2, h3, h4]

/-- Every cartoon quadric vanishes identically along the rational normal curve parameterization. -/
theorem eval_rationalNormalMonomials_cartoonQuadric (R : Type*) [CommRing R] (ℓ : ℕ)
    (i : Fin (ℓ - 1)) (u v : R) :
    MvPolynomial.eval (Projectivization.rationalNormalMonomials ℓ ![u, v])
      (cartoonQuadric R ℓ i) = 0 := by
  rw [cartoonQuadric_eq_hankelQuadric]
  exact Projectivization.eval_rationalNormalMonomials_hankelQuadric _ _ ![u, v]

section ProjectiveZeroLocus

open scoped LinearAlgebra.Projectivization

/-- Projective zero locus $X_{\mathcal{C}} \subseteq \mathbb{P}^{\ell}$ cut out by the cartoon
quadrics `cartoonQuadric K ℓ` in `ℙ K (Fin (ℓ + 1) → K)`. -/
noncomputable def cartoonZeroLocus (K : Type*) [Field K] (ℓ : ℕ) :
    Set (ℙ K (Fin (ℓ + 1) → K)) :=
  Projectivization.zeroLocus (cartoonQuadric K ℓ)

/-- Definitional formula for `cartoonZeroLocus`. -/
theorem cartoonZeroLocus_def (K : Type*) [Field K] (ℓ : ℕ) :
    cartoonZeroLocus K ℓ = Projectivization.zeroLocus (cartoonQuadric K ℓ) := by
  rfl

/-- Canonical projective inclusion $\phi : X_{\mathcal{C}} \hookrightarrow \mathbb{P}^{\ell}$ of
`cartoonZeroLocus K ℓ` into `ℙ K (Fin (ℓ + 1) → K)`. -/
def cartoonProjectiveEmbedding (K : Type*) [Field K] (ℓ : ℕ) :
    cartoonZeroLocus K ℓ ↪ ℙ K (Fin (ℓ + 1) → K) :=
  Function.Embedding.subtype _

/-- The image of `Projectivization.rationalNormalCurve K ℓ` in `ℙ K (Fin (ℓ + 1) → K)` is
contained in `cartoonZeroLocus K ℓ`. -/
theorem range_rationalNormalCurve_subset_cartoonZeroLocus (K : Type*) [Field K] (ℓ : ℕ) :
    Set.range (Projectivization.rationalNormalCurve K ℓ) ⊆ cartoonZeroLocus K ℓ := by
  rintro _ ⟨p, rfl⟩
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.rationalNormalCurve_mk, cartoonZeroLocus_def,
      Projectivization.mk_mem_zeroLocus_iff (fun i ↦ isHomogeneous_cartoonQuadric K ℓ i)]
    intro i
    have hv_eq : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv_eq]
    exact eval_rationalNormalMonomials_cartoonQuadric K ℓ i (v 0) (v 1)

/-- For every `3 ≤ ℓ`, `cartoonZeroLocus K ℓ` strictly contains the rational normal curve
`Set.range (Projectivization.rationalNormalCurve K ℓ)` (witnessed by `[1 : 0 : ... : 0 : 1]`). -/
theorem range_rationalNormalCurve_ssubset_cartoonZeroLocus (K : Type*) [Field K] {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) :
    Set.range (Projectivization.rationalNormalCurve K ℓ) ⊂ cartoonZeroLocus K ℓ := by
  refine Set.ssubset_iff_of_subset (range_rationalNormalCurve_subset_cartoonZeroLocus K ℓ) |>.mpr ?_
  let v : Fin (ℓ + 1) → K := fun k ↦ if k.1 = 0 ∨ k.1 = ℓ then 1 else 0
  have hv0 : v 0 = 1 := by simp [v]
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (hv0.symm.trans (congrFun h 0))
  refine ⟨Projectivization.mk K v hv_ne, ?_, ?_⟩
  · rw [cartoonZeroLocus_def,
      Projectivization.mk_mem_zeroLocus_iff (fun i ↦ isHomogeneous_cartoonQuadric K ℓ i)]
    intro i
    have hi : i.1 < ℓ - 1 := i.2
    rw [cartoonQuadric_def, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X,
      MvPolynomial.eval_X]
    have hmid : v ⟨ℓ - 1 - i.1, by omega⟩ = 0 := by simp [v]; omega
    have hleft_or_right :
        v ⟨ℓ - 2 - i.1, by omega⟩ = 0 ∨ v ⟨ℓ - i.1, by omega⟩ = 0 := by
      by_cases h0 : ℓ - 2 - i.1 = 0
      · right; simp [v]; omega
      · left; simp [v]; omega
    rw [hmid, zero_pow (by decide)]
    rcases hleft_or_right with hL | hR
    · simp [hL]
    · simp [hR]
  · rw [Projectivization.range_rationalNormalCurve_eq_zeroLocus_hankelQuadric K (by omega),
      Projectivization.mk_mem_zeroLocus_iff
        (fun p : Fin ℓ × Fin ℓ ↦ MvPolynomial.isHomogeneous_hankelQuadric K ℓ p.1 p.2)]
    intro hall
    let z0 : Fin ℓ := ⟨0, by omega⟩
    let zlast : Fin ℓ := ⟨ℓ - 1, by omega⟩
    have hspec := hall (z0, zlast)
    rw [MvPolynomial.eval_hankelQuadric] at hspec
    have hc0 : (z0.castSucc : Fin (ℓ + 1)) = 0 := rfl
    have hs0 : (z0.succ : Fin (ℓ + 1)) = ⟨1, by omega⟩ := rfl
    have hcl : (zlast.castSucc : Fin (ℓ + 1)) = ⟨ℓ - 1, by omega⟩ := rfl
    have hsl : (zlast.succ : Fin (ℓ + 1)) = ⟨ℓ, by omega⟩ := by
      ext; simp [zlast]; omega
    rw [hc0, hs0, hcl, hsl] at hspec
    have hv1 : v ⟨1, by omega⟩ = 0 := by simp [v]; omega
    have hv_pen : v ⟨ℓ - 1, by omega⟩ = 0 := by simp [v]; omega
    have hvl : v ⟨ℓ, by omega⟩ = 1 := by simp [v]
    rw [hv0, hvl, hv1, hv_pen, mul_one, mul_zero, sub_zero] at hspec
    exact one_ne_zero hspec

end ProjectiveZeroLocus

/-- `cartoonIdeal R ℓ` is contained in the kernel of $x_k \mapsto t^k$. -/
theorem cartoonIdeal_le_ker_aeval (R : Type*) [CommRing R] (ℓ : ℕ) :
    cartoonIdeal R ℓ ≤
      RingHom.ker
        (MvPolynomial.aeval fun k : Fin (ℓ + 1) ↦ (Polynomial.X : Polynomial R) ^ k.1) := by
  rw [cartoonIdeal_def, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, cartoonQuadric_def, map_sub, map_mul, map_pow]
  simp only [MvPolynomial.aeval_X, ← pow_add, ← pow_mul]
  have hi : i.1 < ℓ - 1 := i.2
  have hexp : (ℓ - 2 - i.1) + (ℓ - i.1) = (ℓ - 1 - i.1) * 2 := by omega
  rw [hexp, sub_self]

/-- For every `3 ≤ ℓ`, $x_0 x_\ell - x_1 x_{\ell - 1}$ lies in $\ker(x_k \mapsto t^k)$ but not
in `cartoonIdeal R ℓ` (witnessed by $[1 : 0 : \dots : 0 : 1]$). -/
theorem crossQuadric_mem_ker_aeval_sdiff_cartoonIdeal (R : Type*) [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    MvPolynomial.X (0 : Fin (ℓ + 1)) * MvPolynomial.X ⟨ℓ, by omega⟩ -
        MvPolynomial.X ⟨1, by omega⟩ * MvPolynomial.X ⟨ℓ - 1, by omega⟩ ∈
      ((RingHom.ker
          (MvPolynomial.aeval (R := R)
            fun k : Fin (ℓ + 1) ↦ (Polynomial.X : Polynomial R) ^ k.1) :
          Ideal (MvPolynomial (Fin (ℓ + 1)) R)) :
          Set (MvPolynomial (Fin (ℓ + 1)) R)) \
        cartoonIdeal R ℓ := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul]
    simp only [MvPolynomial.aeval_X, ← pow_add, Fin.val_zero]
    have hexp : 0 + ℓ = 1 + (ℓ - 1) := by omega
    rw [hexp, sub_self]
  · intro hmem
    let v : Fin (ℓ + 1) → R := fun k ↦ if k.1 = 0 ∨ k.1 = ℓ then 1 else 0
    have hvan : ∀ p ∈ cartoonIdeal R ℓ, MvPolynomial.eval v p = 0 := by
      intro p hp
      rw [cartoonIdeal_def] at hp
      refine Submodule.span_induction (fun _ hg ↦ ?_) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun a _ _ h1 ↦ by simp [h1]) hp
      rcases hg with ⟨i, rfl⟩
      have hi : i.1 < ℓ - 1 := i.2
      rw [cartoonQuadric_def, map_sub, map_mul, map_pow]
      have hmid : v ⟨ℓ - 1 - i.1, by omega⟩ = 0 := by
        dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      have hprod : v ⟨ℓ - 2 - i.1, by omega⟩ * v ⟨ℓ - i.1, by omega⟩ = 0 := by
        by_cases htop : i.1 = ℓ - 2
        · have hvhi : v ⟨ℓ - i.1, by omega⟩ = 0 := by
            dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ by omega
          rw [hvhi, mul_zero]
        · have hvlo : v ⟨ℓ - 2 - i.1, by omega⟩ = 0 := by
            dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ by omega
          rw [hvlo, zero_mul]
      simp [hmid, hprod]
    have hev := hvan _ hmem
    rw [map_sub, map_mul, map_mul] at hev
    have hv0 : v 0 = 1 := by simp [v]
    have hvℓ : v ⟨ℓ, by omega⟩ = 1 := by simp [v]
    have hv1 : v ⟨1, by omega⟩ = 0 := by
      dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    simp only [MvPolynomial.eval_X, hv0, hvℓ, hv1, mul_one, zero_mul, sub_zero] at hev
    exact one_ne_zero hev

/-- Interior middle variable index `⟨ℓ - 1 - i, _⟩` of `cartoonQuadric R ℓ i`. -/
private def cartoonMidIdx (ℓ : ℕ) (i : Fin (ℓ - 1)) : Fin (ℓ + 1) :=
  ⟨ℓ - 1 - i.1, by omega⟩

private lemma cartoonMidIdx_injective (ℓ : ℕ) : Function.Injective (cartoonMidIdx ℓ) := by
  intro i₁ i₂ h
  have hv := congrArg Fin.val h
  dsimp [cartoonMidIdx] at hv
  ext
  omega

private lemma zero_ne_cartoonMidIdx (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    (0 : Fin (ℓ + 1)) ≠ cartoonMidIdx ℓ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [cartoonMidIdx] at hv; omega

private lemma last_ne_cartoonMidIdx (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    Fin.last ℓ ≠ cartoonMidIdx ℓ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [cartoonMidIdx] at hv; omega

/-- Under `degRevLex`, the leading monomial of `cartoonQuadric R ℓ i` is $x_{\ell - 1 - i}^2$ with
leading coefficient $-1$. -/
private lemma degRevLex_degree_and_leadingCoeff_cartoonQuadric (R : Type*) [CommRing R]
    [Nontrivial R] (ℓ : ℕ) (i : Fin (ℓ - 1)) :
    TauCeti.MonomialOrder.degRevLex.degree (cartoonQuadric R ℓ i) =
        Finsupp.single (cartoonMidIdx ℓ i) 2 ∧
      TauCeti.MonomialOrder.degRevLex.leadingCoeff (cartoonQuadric R ℓ i) = -1 := by
  have hi : i.1 < ℓ - 1 := i.2
  have hi2 : 2 ≤ ℓ := by omega
  let a : Fin (ℓ + 1) := ⟨ℓ - 2 - i.1, by omega⟩
  let b : Fin (ℓ + 1) := cartoonMidIdx ℓ i
  let c : Fin (ℓ + 1) := ⟨ℓ - i.1, by omega⟩
  let d₁ : Fin (ℓ + 1) →₀ ℕ := Finsupp.single a 1 + Finsupp.single c 1
  let d₂ : Fin (ℓ + 1) →₀ ℕ := Finsupp.single b 2
  have hcb : c ≠ b := by
    intro h; have hv := congrArg Fin.val h; dsimp [b, c, cartoonMidIdx] at hv; omega
  have hca : c ≠ a := by
    intro h; have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
  have hne : d₁ ≠ d₂ := by
    intro heq
    have hv := congrArg (fun f ↦ f c) heq
    dsimp [d₁, d₂] at hv
    simp [hca, hcb] at hv
  have hlt : TauCeti.toDegRevLex d₁ < TauCeti.toDegRevLex d₂ := by
    rw [TauCeti.DegRevLex.lt_iff_exists]
    refine Or.inr ⟨?_, c, fun j hj ↦ ?_, ?_⟩
    · simp [d₁, d₂, TauCeti.ofDegRevLex_toDegRevLex, Finsupp.degree_eq_weight_one,
        Finsupp.weight_apply, Finsupp.sum_add_index']
    · have hj' : c.1 < j.1 := hj
      dsimp [c] at hj'
      have hj_ne : j ≠ a ∧ j ≠ b ∧ j ≠ c := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (have hv := congrArg Fin.val h; dsimp [a, b, c, cartoonMidIdx] at hv; omega)
      simp [d₁, d₂, TauCeti.ofDegRevLex_toDegRevLex, hj_ne.1, hj_ne.2.1, hj_ne.2.2]
    · simp [d₁, d₂, TauCeti.ofDegRevLex_toDegRevLex, hcb, hca]
  have hq : cartoonQuadric R ℓ i = MvPolynomial.monomial d₁ 1 - MvPolynomial.monomial d₂ 1 := by
    simp only [cartoonQuadric_def, sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul, ← Finsupp.single_add]
    rfl
  have hsupp : (cartoonQuadric R ℓ i).support = {d₁, d₂} := by
    rw [hq]; ext m
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    by_cases hm1 : m = d₁
    · subst hm1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, sub_zero]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
    · by_cases hm2 : m = d₂
      · subst hm2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm1,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_sub]
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ neg_ne_zero.mpr one_ne_zero⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm2, sub_self]
        simp [hm1, hm2]
  have hdeg : TauCeti.MonomialOrder.degRevLex.degree (cartoonQuadric R ℓ i) = d₂ := by
    rw [MonomialOrder.degree, hsupp, Finset.sup_insert, Finset.sup_singleton,
      TauCeti.MonomialOrder.degRevLex.toSyn.symm_apply_eq]
    exact sup_eq_right.mpr (TauCeti.MonomialOrder.degRevLex_le_iff.mpr (le_of_lt hlt))
  refine ⟨hdeg, ?_⟩
  rw [MonomialOrder.leadingCoeff, hdeg, hq]
  simp [hne]

/-- The $\ell - 1$ cartoon quadrics form a Gröbner basis of `cartoonIdeal R ℓ` with respect to
`degRevLex` over every nontrivial commutative ring `R`. -/
theorem isGroebnerBasis_cartoonIdeal (R : Type*) [CommRing R] [Nontrivial R] (ℓ : ℕ) :
    TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis
      (Set.range (cartoonQuadric R ℓ)) (cartoonIdeal R ℓ) := by
  rw [cartoonIdeal_def]
  refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
    (m := TauCeti.MonomialOrder.degRevLex) (fun g hg _ ↦ ?_) ?_
  · rcases hg with ⟨i, rfl⟩
    rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i).2]
    exact isUnit_one.neg
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₁).1,
      (degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₂).1]
    exact Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset
      (Finset.disjoint_singleton.mpr fun heq ↦
        hne (congrArg (cartoonQuadric R ℓ) (cartoonMidIdx_injective ℓ heq)))

/-- Distinct indices in `Fin (ℓ - 1)` yield distinct cartoon quadrics over any nontrivial ring. -/
theorem cartoonQuadric_injective (R : Type*) [CommRing R] [Nontrivial R] (ℓ : ℕ) :
    Function.Injective (cartoonQuadric R ℓ) := by
  intro i₁ i₂ heq
  have hd := congrArg TauCeti.MonomialOrder.degRevLex.degree heq
  rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₁).1,
    (degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₂).1] at hd
  exact cartoonMidIdx_injective ℓ (Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0) |>.mp hd)

/-- Minimal generation of `cartoonIdeal R ℓ` by $\ell - 1$ quadrics: no generator lies in the
ideal spanned by the remaining $\ell - 2$ generators. -/
theorem cartoonQuadric_notMem_span_others (R : Type*) [CommRing R] [Nontrivial R] (ℓ : ℕ)
    (i₀ : Fin (ℓ - 1)) :
    cartoonQuadric R ℓ i₀ ∉
      Ideal.span (Set.range (cartoonQuadric R ℓ) \ {cartoonQuadric R ℓ i₀}) := by
  let G₀ : Set (MvPolynomial (Fin (ℓ + 1)) R) :=
    Set.range (cartoonQuadric R ℓ) \ {cartoonQuadric R ℓ i₀}
  have hGB₀ : TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis G₀ (Ideal.span G₀) := by
    refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
      (m := TauCeti.MonomialOrder.degRevLex) (fun g hg _ ↦ ?_) ?_
    · rcases hg.1 with ⟨i, rfl⟩
      rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i).2]
      exact isUnit_one.neg
    · rintro _ ⟨⟨i₁, rfl⟩, _⟩ _ ⟨⟨i₂, rfl⟩, _⟩ hne
      rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₁).1,
        (degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₂).1]
      exact Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset
        (Finset.disjoint_singleton.mpr fun heq ↦
          hne (congrArg (cartoonQuadric R ℓ) (cartoonMidIdx_injective ℓ heq)))
  intro hmem
  have hne0 : cartoonQuadric R ℓ i₀ ≠ 0 := by
    intro h0
    have hlc := (degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₀).2
    rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
    exact one_ne_zero (neg_eq_zero.mp hlc.symm)
  have hnot_std :
      TauCeti.MonomialOrder.degRevLex.degree (cartoonQuadric R ℓ i₀) ∉
        TauCeti.MonomialOrder.degRevLex.standardMonomials (Ideal.span G₀) := by
    rw [MonomialOrder.mem_standardMonomials_iff]; push Not
    exact ⟨cartoonQuadric R ℓ i₀, hmem, hne0, le_rfl⟩
  rw [hGB₀.mem_standardMonomials_iff] at hnot_std; push Not at hnot_std
  rcases hnot_std with ⟨g, ⟨⟨i, rfl⟩, hg_ne⟩, _, hle⟩
  rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i).1,
    (degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i₀).1] at hle
  have h2 := hle (cartoonMidIdx ℓ i)
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h2
  by_cases heq : cartoonMidIdx ℓ i₀ = cartoonMidIdx ℓ i
  · exact hg_ne (congrArg (cartoonQuadric R ℓ) (cartoonMidIdx_injective ℓ heq).symm)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq] at h2; omega

/-- Characterization of `degRevLex` standard monomials of `cartoonIdeal R ℓ`: a monomial $c$ is
standard iff every interior variable $x_{\ell - 1 - i}$ has exponent $\le 1$. -/
private lemma mem_standardMonomials_cartoonIdeal_iff (R : Type*) [CommRing R] [Nontrivial R]
    (ℓ : ℕ) (c : Fin (ℓ + 1) →₀ ℕ) :
    c ∈ TauCeti.MonomialOrder.degRevLex.standardMonomials (cartoonIdeal R ℓ) ↔
      ∀ i : Fin (ℓ - 1), c (cartoonMidIdx ℓ i) ≤ 1 := by
  rw [(isGroebnerBasis_cartoonIdeal R ℓ).mem_standardMonomials_iff]
  constructor
  · intro h i
    have hni := h (cartoonQuadric R ℓ i) ⟨i, rfl⟩ (by
      intro h0
      have hlc := (degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i).2
      rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
      exact one_ne_zero (neg_eq_zero.mp hlc.symm))
    rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i).1, Finsupp.single_le_iff] at hni
    omega
  · rintro h _ ⟨i, rfl⟩ _
    rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric R ℓ i).1, Finsupp.single_le_iff]
    have hi := h i; omega

private lemma sum_single_cartoonMidIdx_apply (ℓ : ℕ) (S : Finset (Fin (ℓ - 1)))
    (k : Fin (ℓ + 1)) :
    (∑ i ∈ S, Finsupp.single (cartoonMidIdx ℓ i) (1 : ℕ)) k =
      ∑ i ∈ S, if cartoonMidIdx ℓ i = k then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih, Finsupp.single_apply]

private lemma single_apply_eq_zero_of_val_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) (c : ℕ) :
    Finsupp.single a c b = 0 :=
  Finsupp.single_eq_of_ne (fun heq ↦ h (congrArg Fin.val heq.symm))

private lemma single_apply_eq_self_of_val_eq {n : ℕ} {a b : Fin n} (h : a.1 = b.1) (c : ℕ) :
    Finsupp.single a c b = c := by
  have : a = b := Fin.ext h; subst this; exact Finsupp.single_eq_same

/-- Bijection between `(Finset (Fin (ℓ - 1)) × (Fin 2 →₀ ℕ))` and the standard monomials of
`cartoonIdeal R ℓ` for `1 ≤ ℓ`. -/
private noncomputable def cartoonStdMonomialEquiv (R : Type*) [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Finset (Fin (ℓ - 1)) × (Fin 2 →₀ ℕ)) ≃
      TauCeti.MonomialOrder.degRevLex.standardMonomials (cartoonIdeal R ℓ) where
  toFun p :=
    ⟨Finsupp.single (0 : Fin (ℓ + 1)) (p.2 0) +
        Finsupp.single (Fin.last ℓ) (p.2 1) +
        ∑ i ∈ p.1, Finsupp.single (cartoonMidIdx ℓ i) 1, by
      rw [mem_standardMonomials_cartoonIdeal_iff]; intro i
      have h0 : (0 : Fin (ℓ + 1)).1 ≠ (cartoonMidIdx ℓ i).1 := by dsimp [cartoonMidIdx]; omega
      have hℓ' : (Fin.last ℓ).1 ≠ (cartoonMidIdx ℓ i).1 := by simp [cartoonMidIdx]; omega
      simp only [Finsupp.add_apply, sum_single_cartoonMidIdx_apply,
        single_apply_eq_zero_of_val_ne h0, single_apply_eq_zero_of_val_ne hℓ', zero_add]
      by_cases hi : i ∈ p.1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ absurd (cartoonMidIdx_injective ℓ h) hji
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · simp
        · intro j hj
          exact ite_eq_right_iff.mpr fun h ↦ absurd (cartoonMidIdx_injective ℓ h ▸ hj) hi⟩
  invFun c :=
    (Finset.univ.filter fun i : Fin (ℓ - 1) ↦ c.1 (cartoonMidIdx ℓ i) = 1,
      Finsupp.single 0 (c.1 0) + Finsupp.single 1 (c.1 (Fin.last ℓ)))
  left_inv p := by
    rcases p with ⟨S, e⟩
    ext1
    · ext i
      rw [Finset.mem_filter]
      have h0 : (0 : Fin (ℓ + 1)).1 ≠ (cartoonMidIdx ℓ i).1 := by dsimp [cartoonMidIdx]; omega
      have hℓ' : (Fin.last ℓ).1 ≠ (cartoonMidIdx ℓ i).1 := by simp [cartoonMidIdx]; omega
      simp only [Finset.mem_univ, true_and, Finsupp.add_apply, sum_single_cartoonMidIdx_apply,
        single_apply_eq_zero_of_val_ne h0, single_apply_eq_zero_of_val_ne hℓ', zero_add]
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ absurd (cartoonMidIdx_injective ℓ h) hji
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · simp [hi]
        · intro j hj
          exact ite_eq_right_iff.mpr fun h ↦ absurd (cartoonMidIdx_injective ℓ h ▸ hj) hi
    · ext k; fin_cases k
      · dsimp only
        rw [Fin.zero_eta, Finsupp.add_apply, Finsupp.single_eq_same,
          single_apply_eq_zero_of_val_ne (by decide : (1 : Fin 2).1 ≠ (0 : Fin 2).1), add_zero,
          Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          single_apply_eq_zero_of_val_ne (by simp; omega : (Fin.last ℓ).1 ≠ (0 : Fin (ℓ + 1)).1),
          sum_single_cartoonMidIdx_apply, Finset.sum_eq_zero, add_zero, add_zero]
        intro j _; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (zero_ne_cartoonMidIdx ℓ j)
      · dsimp only
        rw [Fin.mk_one, Finsupp.add_apply,
          single_apply_eq_zero_of_val_ne (by decide : (0 : Fin 2).1 ≠ (1 : Fin 2).1),
          Finsupp.single_eq_same, zero_add,
          Finsupp.add_apply, Finsupp.add_apply,
          single_apply_eq_zero_of_val_ne (by simp; omega : (0 : Fin (ℓ + 1)).1 ≠ (Fin.last ℓ).1),
          Finsupp.single_eq_same, sum_single_cartoonMidIdx_apply, Finset.sum_eq_zero,
          zero_add, add_zero]
        intro j _; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (last_ne_cartoonMidIdx ℓ j)
  right_inv c := by
    dsimp only; ext k
    have hc := (mem_standardMonomials_cartoonIdeal_iff R ℓ c.1).mp c.2
    have h0_eval :
        ((Finsupp.single (0 : Fin 2) (c.1 0) +
          Finsupp.single 1 (c.1 (Fin.last ℓ)) : Fin 2 →₀ ℕ) 0) = c.1 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        single_apply_eq_zero_of_val_ne (by decide : (1 : Fin 2).1 ≠ (0 : Fin 2).1), add_zero]
    have h1_eval :
        ((Finsupp.single (0 : Fin 2) (c.1 0) +
          Finsupp.single 1 (c.1 (Fin.last ℓ)) : Fin 2 →₀ ℕ) 1) = c.1 (Fin.last ℓ) := by
      rw [Finsupp.add_apply,
        single_apply_eq_zero_of_val_ne (by decide : (0 : Fin 2).1 ≠ (1 : Fin 2).1),
        Finsupp.single_eq_same, zero_add]
    rw [Finsupp.add_apply, Finsupp.add_apply, h0_eval, h1_eval]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      rw [Finsupp.single_eq_same,
        single_apply_eq_zero_of_val_ne (by simp; omega : (Fin.last ℓ).1 ≠ (0 : Fin (ℓ + 1)).1),
        sum_single_cartoonMidIdx_apply, Finset.sum_eq_zero, add_zero, add_zero]
      intro j _; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (zero_ne_cartoonMidIdx ℓ j)
    · by_cases hkℓ : k.1 = ℓ
      · have hk_eq : k = Fin.last ℓ := Fin.ext hkℓ
        subst hk_eq
        rw [single_apply_eq_zero_of_val_ne (by simp; omega : (0 : Fin (ℓ + 1)).1 ≠ (Fin.last ℓ).1),
          Finsupp.single_eq_same, sum_single_cartoonMidIdx_apply, Finset.sum_eq_zero,
          zero_add, add_zero]
        intro j _; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (last_ne_cartoonMidIdx ℓ j)
      · let i₀ : Fin (ℓ - 1) := ⟨ℓ - 1 - k.1, by omega⟩
        have hki₀ : cartoonMidIdx ℓ i₀ = k := by ext; dsimp [cartoonMidIdx, i₀]; omega
        have h0k : (0 : Fin (ℓ + 1)).1 ≠ k.1 := by simp [Ne.symm hk0]
        have hℓk : (Fin.last ℓ).1 ≠ k.1 := by simp [Ne.symm hkℓ]
        rw [single_apply_eq_zero_of_val_ne h0k, single_apply_eq_zero_of_val_ne hℓk,
          zero_add, zero_add, sum_single_cartoonMidIdx_apply]
        have hi₀_le := hc i₀; rw [hki₀] at hi₀_le
        rcases (by omega : c.1 k = 0 ∨ c.1 k = 1) with hk_val | hk_val
        · rw [Finset.sum_eq_zero, hk_val]
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ite_eq_right_iff.mpr fun h ↦ by subst h; omega
        · rw [Finset.sum_eq_single i₀, hk_val]
          · simp [hki₀]
          · intro j _ hji
            exact ite_eq_right_iff.mpr fun h ↦
              absurd (cartoonMidIdx_injective ℓ (h.trans hki₀.symm)) hji
          · intro hnot; exfalso; apply hnot; simp [hki₀, hk_val]

/-- Boundary parameterization algebra homomorphism `MvPolynomial (Fin 2) R →ₐ[R] cartoonAlgebra R ℓ`
sending `X 0 ↦ x_0` and `X 1 ↦ x_ℓ`. -/
noncomputable def cartoonParamHom (R : Type*) [CommRing R] (ℓ : ℕ) :
    MvPolynomial (Fin 2) R →ₐ[R] cartoonAlgebra R ℓ :=
  MvPolynomial.aeval fun k : Fin 2 ↦
    Ideal.Quotient.mk (cartoonIdeal R ℓ)
      (MvPolynomial.X (if k = 0 then (0 : Fin (ℓ + 1)) else Fin.last ℓ))

private lemma prod_X_eq_monomial_sum {ι σ R : Type*} [CommRing R] (S : Finset ι) (f : ι → σ) :
    (∏ i ∈ S, (MvPolynomial.X (f i) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (f i) 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Over any field `K` and `1 ≤ ℓ`, the cartoon quotient algebra `cartoonAlgebra K ℓ` has Krull
dimension $2$. -/
theorem ringKrullDim_cartoonAlgebra (K : Type*) [Field K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ringKrullDim (cartoonAlgebra K ℓ) = 2 := by
  classical
  let this : Algebra (MvPolynomial (Fin 2) K) (cartoonAlgebra K ℓ) :=
    (cartoonParamHom K ℓ).toRingHom.toAlgebra
  let hGB := isGroebnerBasis_cartoonIdeal K ℓ
  have hU : ∀ g ∈ Set.range (cartoonQuadric K ℓ), g ≠ 0 →
      IsUnit (TauCeti.MonomialOrder.degRevLex.leadingCoeff g) := by
    rintro _ ⟨i, rfl⟩ _
    rw [(degRevLex_degree_and_leadingCoeff_cartoonQuadric K ℓ i).2]
    exact isUnit_one.neg
  have hspan :
      Submodule.span (MvPolynomial (Fin 2) K)
        (Set.range fun S : Finset (Fin (ℓ - 1)) ↦
          ∏ i ∈ S,
            Ideal.Quotient.mk (cartoonIdeal K ℓ) (MvPolynomial.X (cartoonMidIdx ℓ i))) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ Submodule.span K (Set.range (hGB.basisQuotient hU)) := by
      rw [(hGB.basisQuotient hU).span_eq]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨f, rfl⟩; rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    rw [MonomialOrder.IsGroebnerBasis.basisQuotient_apply]
    rcases (cartoonStdMonomialEquiv K hℓ).surjective c with ⟨⟨S, e⟩, hSe⟩
    have he_eq : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
      ext k; fin_cases k <;> simp
    have hmon_e : (MvPolynomial.monomial e (1 : K)) =
        MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
      calc (MvPolynomial.monomial e (1 : K))
          = MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) 1 := by
            rw [← he_eq]
        _ = MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
            simp only [MvPolynomial.X, MvPolynomial.monomial_pow,
              MvPolynomial.monomial_mul_monomial, Finsupp.smul_single, smul_eq_mul,
              one_pow, mul_one]
    have hc_eq : Ideal.Quotient.mk (cartoonIdeal K ℓ) (MvPolynomial.monomial c.1 1) =
        (MvPolynomial.monomial e (1 : K)) •
          (∏ i ∈ S, Ideal.Quotient.mk (cartoonIdeal K ℓ) (MvPolynomial.X (cartoonMidIdx ℓ i))) := by
      rw [← hSe, hmon_e, Algebra.smul_def]
      change Ideal.Quotient.mk (cartoonIdeal K ℓ) _ = cartoonParamHom K ℓ _ * _
      rw [map_mul, map_pow, map_pow]
      dsimp only [cartoonParamHom]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      rw [← map_pow, ← map_pow, ← map_mul, ← map_prod, ← map_mul, prod_X_eq_monomial_sum]
      congr 1
      simp only [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
        Finsupp.smul_single, smul_eq_mul, one_pow, mul_one]
      rfl
    have hsmul : (f c : K) • Ideal.Quotient.mk (cartoonIdeal K ℓ) (MvPolynomial.monomial c.1 1) =
        (MvPolynomial.C (f c) : MvPolynomial (Fin 2) K) •
          Ideal.Quotient.mk (cartoonIdeal K ℓ) (MvPolynomial.monomial c.1 1) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change _ = cartoonParamHom K ℓ (MvPolynomial.C (f c)) * _
      rw [cartoonParamHom, MvPolynomial.aeval_C]
    rw [hsmul, hc_eq, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  have hfin : Module.Finite (MvPolynomial (Fin 2) K) (cartoonAlgebra K ℓ) :=
    ⟨⟨Finset.univ.image fun S : Finset (Fin (ℓ - 1)) ↦
      ∏ i ∈ S, Ideal.Quotient.mk (cartoonIdeal K ℓ) (MvPolynomial.X (cartoonMidIdx ℓ i)),
      by simpa using hspan⟩⟩
  have hint : (cartoonParamHom K ℓ).toRingHom.IsIntegral :=
    Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin 2) K)
  have hinj : Function.Injective (cartoonParamHom K ℓ).toRingHom := by
    let emb : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin (ℓ + 1)) K :=
      MvPolynomial.aeval fun k : Fin 2 ↦
        MvPolynomial.X (if k = 0 then (0 : Fin (ℓ + 1)) else Fin.last ℓ)
    let ret : MvPolynomial (Fin (ℓ + 1)) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval fun k : Fin (ℓ + 1) ↦
        if k = 0 then MvPolynomial.X 0 else if k = Fin.last ℓ then MvPolynomial.X 1 else 0
    have hret_emb : ret.comp emb = AlgHom.id K _ := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_; fin_cases k
      · simp [emb, ret]
      · simp [emb, ret, show Fin.last ℓ ≠ (0 : Fin (ℓ + 1)) by
          intro h; have := congrArg Fin.val h; simp at this; omega]
    have hcomp_mk : (Ideal.Quotient.mkₐ K (cartoonIdeal K ℓ)).comp emb = cartoonParamHom K ℓ :=
      MvPolynomial.algHom_ext fun k ↦ by simp [emb, cartoonParamHom]
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro p hp
    have hmk0 : Ideal.Quotient.mk (cartoonIdeal K ℓ) (emb p) = 0 := by
      have h1 := AlgHom.congr_fun hcomp_mk p
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
      exact h1.trans hp
    have hstd_mem :
        emb p ∈ MvPolynomial.restrictSupport K
          (TauCeti.MonomialOrder.degRevLex.standardMonomials (cartoonIdeal K ℓ)) := by
      rw [MvPolynomial.mem_restrictSupport_iff]; intro d hd
      rw [mem_standardMonomials_cartoonIdeal_iff]; intro i
      have hd0 : ∀ (q : MvPolynomial (Fin 2) K) (d' : Fin (ℓ + 1) →₀ ℕ),
          d' ∈ (emb q).support → d' (cartoonMidIdx ℓ i) = 0 := by
        intro q; induction q using MvPolynomial.induction_on' with
        | monomial e c =>
          intro d' hq
          have he_eq : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
            ext k; fin_cases k <;> simp
          have hmon : (MvPolynomial.monomial e c : MvPolynomial (Fin 2) K) =
              MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
            calc (MvPolynomial.monomial e c : MvPolynomial (Fin 2) K)
                = MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) c := by
                  rw [← he_eq]
              _ = MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
                  simp only [MvPolynomial.X, MvPolynomial.monomial_pow,
                    MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial,
                    Finsupp.smul_single, smul_eq_mul, one_pow, mul_one]
          rw [hmon, map_mul, map_mul, map_pow, map_pow] at hq
          dsimp only [emb] at hq
          rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hq
          simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
            ← MvPolynomial.C_eq_algebraMap, MvPolynomial.X, MvPolynomial.monomial_pow,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial,
            Finsupp.smul_single, smul_eq_mul, one_pow, mul_one] at hq
          have hsub := MvPolynomial.support_monomial_subset hq
          rw [Finset.mem_singleton] at hsub; subst hsub
          rw [Finsupp.add_apply,
            single_apply_eq_zero_of_val_ne (by dsimp [cartoonMidIdx]; omega),
            single_apply_eq_zero_of_val_ne (by simp [cartoonMidIdx]; omega), add_zero]
        | add q₁ q₂ ih₁ ih₂ =>
          intro d' hq; rw [map_add] at hq
          rcases Finset.mem_union.mp (MvPolynomial.support_add hq) with h1 | h2
          · exact ih₁ d' h1
          · exact ih₂ d' h2
      have := hd0 p d hd; omega
    have hnf := hGB.normalForm_of_mem_restrictSupport hU hstd_mem
    rw [hGB.normalForm_eq_zero_iff hU |>.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)] at hnf
    have hp_eq := AlgHom.congr_fun hret_emb p
    rw [AlgHom.comp_apply, AlgHom.id_apply, hnf.symm, map_zero] at hp_eq
    exact hp_eq.symm
  rw [TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    (cartoonParamHom K ℓ).toRingHom hinj hint, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- Graded Hilbert polynomial $P_{\mathcal{C}}(t) = 2^{\ell - 1}(t + 1) - (\ell - 1) 2^{\ell - 2}$
in $\mathbb{Q}[t]$ of the cartoon quotient algebra (degree $1$, leading coefficient
$2^{\ell - 1}$). -/
noncomputable def cartoonHilbertPoly (ℓ : ℕ) : Polynomial ℚ :=
  Polynomial.C ((2 : ℚ) ^ (ℓ - 1)) * (Polynomial.X + 1) -
    Polynomial.C (((ℓ - 1 : ℕ) : ℚ) * (2 : ℚ) ^ (ℓ - 2))

/-- The graded Hilbert polynomial `cartoonHilbertPoly ℓ` has degree $1$. -/
theorem cartoonHilbertPoly_natDegree (ℓ : ℕ) : (cartoonHilbertPoly ℓ).natDegree = 1 := by
  rw [cartoonHilbertPoly]
  have h2 : (2 : ℚ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdeg1 : (Polynomial.C ((2 : ℚ) ^ (ℓ - 1)) * (Polynomial.X + 1)).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_C_mul h2, Polynomial.natDegree_X_add_C]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact hdeg1
  · rw [hdeg1, Polynomial.natDegree_C]; omega

/-- The leading coefficient (projective degree) of `cartoonHilbertPoly ℓ` equals $2^{\ell - 1}$. -/
theorem cartoonHilbertPoly_leadingCoeff (ℓ : ℕ) :
    (cartoonHilbertPoly ℓ).leadingCoeff = (2 : ℚ) ^ (ℓ - 1) := by
  rw [Polynomial.leadingCoeff, cartoonHilbertPoly_natDegree, cartoonHilbertPoly,
    ← Polynomial.C_1, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_one, Polynomial.coeff_C_succ, Polynomial.coeff_C_succ]
  ring

/-- Sum of subset cardinalities over all subsets of `Fin m` equals `m * 2 ^ (m - 1)`. -/
private lemma sum_card_finset_fin (m : ℕ) :
    ∑ S : Finset (Fin m), S.card = m * 2 ^ (m - 1) := by
  have hswap :
      (∑ S : Finset (Fin m), S.card) =
        ∑ i : Fin m, (Finset.univ.filter fun S : Finset (Fin m) ↦ i ∈ S).card := by
    have h1 : ∀ S : Finset (Fin m),
        S.card = ∑ i : Fin m, if i ∈ S then 1 else 0 := fun S ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext i; simp
    simp_rw [h1, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfib :
      ∀ i : Fin m, (Finset.univ.filter fun S : Finset (Fin m) ↦ i ∈ S).card = 2 ^ (m - 1) := by
    intro i
    have hcard_compl : (Finset.univ.erase i).card = m - 1 := by simp
    rw [← hcard_compl, ← Finset.card_powerset]
    refine Finset.card_nbij (fun S : Finset (Fin m) ↦ S.erase i)
      (fun S _ ↦ Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ S)))
      (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun T hT ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      dsimp only at heq; rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, heq]
    · simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_erase] at hT
      refine ⟨insert i T, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩), Finset.erase_insert hT.2⟩
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

section
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Exact Hilbert function of the graded quotient `(cartoonHomogeneousIdeal K ℓ).quotientGrading d`
for all $d \ge \ell - 1$ (`1 ≤ ℓ`). -/
theorem finrank_cartoonHomogeneousIdeal_quotientGrading (K : Type*) [Field K]
    {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : ℓ - 1 ≤ d) :
    Module.finrank K ((cartoonHomogeneousIdeal K ℓ).quotientGrading d) =
      2 ^ (ℓ - 1) * (d + 1) - (ℓ - 1) * 2 ^ (ℓ - 2) := by
  have hw : ∀ n, MvPolynomial.weightedHomogeneousSubmodule K (1 : Fin (ℓ + 1) → ℕ) n =
      MvPolynomial.homogeneousSubmodule (Fin (ℓ + 1)) K n :=
    fun n ↦ MvPolynomial.weightedHomogeneousSubmodule_one (Fin (ℓ + 1)) K n
  have hI_w : (cartoonIdeal K ℓ).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (1 : Fin (ℓ + 1) → ℕ)) := by
    rw [cartoonIdeal_def]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨2, ?_⟩
    rw [hw]
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (isHomogeneous_cartoonQuadric K ℓ i)
  have hsub_eq :
      (cartoonHomogeneousIdeal K ℓ).quotientGrading d =
        (MvPolynomial.weightedHomogeneousSubmodule K (1 : Fin (ℓ + 1) → ℕ) d).map
          (Ideal.Quotient.mkₐ K (cartoonIdeal K ℓ)).toLinearMap := by
    change TauCeti.GradedAlgebra.quotientPiece _ (cartoonIdeal K ℓ) d = _
    rw [TauCeti.GradedAlgebra.quotientPiece_def, hw]
  have hfin_eq :
      Module.finrank K ((cartoonHomogeneousIdeal K ℓ).quotientGrading d) =
        Module.finrank K
          ((MvPolynomial.weightedHomogeneousSubmodule K (1 : Fin (ℓ + 1) → ℕ) d).map
            (Ideal.Quotient.mkₐ K (cartoonIdeal K ℓ)).toLinearMap) :=
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hsub_eq)
  rw [hfin_eq,
    TauCeti.MonomialOrder.degRevLex.finrank_map_weightedHomogeneousSubmodule hI_w d]
  have hwt : ∀ c : Fin (ℓ + 1) →₀ ℕ,
      Finsupp.weight (1 : Fin (ℓ + 1) → ℕ) c = c.sum fun _ e ↦ e := fun c ↦ by
    simp [Finsupp.weight_apply]
  have hsum_mid : ∀ S : Finset (Fin (ℓ - 1)),
      ((∑ i ∈ S, Finsupp.single (cartoonMidIdx ℓ i) (1 : ℕ)).sum fun _ n ↦ n) = S.card := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.card_insert_of_notMem has,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih, add_comm]
  have hdeg_eq : ∀ (S : Finset (Fin (ℓ - 1))) (e : Fin 2 →₀ ℕ),
      ((cartoonStdMonomialEquiv K hℓ (S, e)).1.sum fun _ n ↦ n) = S.card + (e 0 + e 1) := by
    intro S e; dsimp [cartoonStdMonomialEquiv]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hsum_mid]
    omega
  let e_deg :
      ↥(TauCeti.MonomialOrder.degRevLex.standardMonomials (cartoonIdeal K ℓ) ∩
          {c | Finsupp.weight (1 : Fin (ℓ + 1) → ℕ) c = d}) ≃
        {p : Finset (Fin (ℓ - 1)) × (Fin 2 →₀ ℕ) // p.1.card + (p.2 0 + p.2 1) = d} :=
    { toFun := fun x ↦
        ⟨(cartoonStdMonomialEquiv K hℓ).symm ⟨x.1, x.2.1⟩, by
          have hx : Finsupp.weight (1 : Fin (ℓ + 1) → ℕ) x.1 = d := x.2.2
          rw [hwt] at hx
          have h1 := hdeg_eq ((cartoonStdMonomialEquiv K hℓ).symm ⟨x.1, x.2.1⟩).1
            ((cartoonStdMonomialEquiv K hℓ).symm ⟨x.1, x.2.1⟩).2
          rw [Prod.mk.eta, Equiv.apply_symm_apply] at h1
          exact h1.symm.trans hx⟩
      invFun := fun p ↦
        ⟨(cartoonStdMonomialEquiv K hℓ p.1).1,
          ⟨(cartoonStdMonomialEquiv K hℓ p.1).2, by
            change Finsupp.weight (1 : Fin (ℓ + 1) → ℕ) _ = d
            rw [hwt]
            exact (hdeg_eq p.1.1 p.1.2).trans p.2⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((cartoonStdMonomialEquiv K hℓ).apply_symm_apply ⟨x.1, x.2.1⟩)
      right_inv := fun p ↦ by
        apply Subtype.ext; dsimp only
        exact (cartoonStdMonomialEquiv K hℓ).symm_apply_apply p.1 }
  rw [Nat.card_congr e_deg]
  have hfib_equiv : ∀ S : Finset (Fin (ℓ - 1)),
      {e : Fin 2 →₀ ℕ // S.card + (e 0 + e 1) = d} ≃ Fin (d + 1 - S.card) := fun S ↦
    { toFun := fun e ↦ ⟨e.1 0, by have := e.2; omega⟩
      invFun := fun k ↦
        ⟨Finsupp.single 0 k.1 + Finsupp.single 1 (d - S.card - k.1), by
          have hScard : S.card ≤ d := le_trans (le_trans (Finset.card_le_univ S) (by simp)) hd
          have hk : k.1 < d + 1 - S.card := k.2
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            single_apply_eq_zero_of_val_ne (by decide : (1 : Fin 2).1 ≠ (0 : Fin 2).1),
            single_apply_eq_zero_of_val_ne (by decide : (0 : Fin 2).1 ≠ (1 : Fin 2).1),
            Finsupp.single_eq_same, add_zero, zero_add]
          omega⟩
      left_inv := fun e ↦ by
        apply Subtype.ext; dsimp only; ext j; fin_cases j
        · rw [Fin.zero_eta, Finsupp.add_apply, Finsupp.single_eq_same,
            single_apply_eq_zero_of_val_ne (by decide : (1 : Fin 2).1 ≠ (0 : Fin 2).1), add_zero]
        · rw [Fin.mk_one, Finsupp.add_apply,
            single_apply_eq_zero_of_val_ne (by decide : (0 : Fin 2).1 ≠ (1 : Fin 2).1),
            Finsupp.single_eq_same, zero_add]
          change d - S.card - e.1 0 = e.1 1
          have := e.2; omega
      right_inv := fun k ↦ by
        ext; dsimp only
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          single_apply_eq_zero_of_val_ne (by decide : (1 : Fin 2).1 ≠ (0 : Fin 2).1), add_zero] }
  have hfin_fib : ∀ S : Finset (Fin (ℓ - 1)),
      Finite {e : Fin 2 →₀ ℕ // S.card + (e 0 + e 1) = d} :=
    fun S ↦ Finite.of_equiv _ (hfib_equiv S).symm
  have hcard_sigma :
      Nat.card {p : Finset (Fin (ℓ - 1)) × (Fin 2 →₀ ℕ) // p.1.card + (p.2 0 + p.2 1) = d} =
        ∑ S : Finset (Fin (ℓ - 1)), (d + 1 - S.card) := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (S : Finset (Fin (ℓ - 1))) (e : Fin 2 →₀ ℕ) ↦ S.card + (e 0 + e 1) = d)),
      Nat.card_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Nat.card_congr (hfib_equiv S), Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard_sigma]
  have hsum_split :
      (∑ S : Finset (Fin (ℓ - 1)), (d + 1 - S.card)) + (∑ S : Finset (Fin (ℓ - 1)), S.card) =
        ∑ _S : Finset (Fin (ℓ - 1)), (d + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hScard : S.card ≤ d := le_trans (le_trans (Finset.card_le_univ S) (by simp)) hd
    omega
  rw [sum_card_finset_fin, show ℓ - 1 - 1 = ℓ - 2 by omega, Finset.sum_const,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul] at hsum_split
  omega

/-- Over $\mathbb{Q}$, the Hilbert function of `(cartoonHomogeneousIdeal K ℓ).quotientGrading d`
agrees with `cartoonHilbertPoly ℓ` for all $d \ge \ell - 1$ (`1 ≤ ℓ`). -/
theorem finrank_cartoonHomogeneousIdeal_quotientGrading_eq_eval (K : Type*) [Field K]
    {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : ℓ - 1 ≤ d) :
    ((Module.finrank K ((cartoonHomogeneousIdeal K ℓ).quotientGrading d) : ℕ) : ℚ) =
      (cartoonHilbertPoly ℓ).eval (d : ℚ) := by
  rw [finrank_cartoonHomogeneousIdeal_quotientGrading K hℓ hd]
  have hle : (ℓ - 1) * 2 ^ (ℓ - 2) ≤ 2 ^ (ℓ - 1) * (d + 1) := by
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1; simp
    · have hpow : 2 ^ (ℓ - 1) = 2 * 2 ^ (ℓ - 2) := by
        rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ']
      have hpos : 0 < 2 ^ (ℓ - 2) := pow_pos (by decide) _
      rw [hpow]
      nlinarith
  rw [Nat.cast_sub hle, cartoonHilbertPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]

end

end Papers.arxiv_2310_17613

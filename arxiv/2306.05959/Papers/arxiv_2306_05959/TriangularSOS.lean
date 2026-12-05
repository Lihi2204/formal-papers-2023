module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne,
   "On the Pythagoras number for polynomials of degree 4 in 5 variables",
   arXiv:2306.05959 (v1), https://arxiv.org/abs/2306.05959v1. Original paper copyright (c) 2023
   Santiago Laplagne, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import PaperLib.LinearAlgebra.TensorProduct.Rank
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Triangular Sum-of-Squares Reduction via QR Factorization

This module formalizes Lemma 2.4 of `arXiv:2306.05959v1`: any
sum-of-squares decomposition $g = \sum_{i=1}^t q_i^2$ with each $q_i$ in the real span of a
finite family $(p_1, \dots, p_s)$ of homogeneous polynomials of degree $d$ can be reduced via
Gram factorization $A^T A = B^T B$ and real QR decomposition $B = QR$ to a decomposition of length
$t' \le \min(t, s)$ (and a zero-padded decomposition of length $t$) in triangular shape with
respect to $(p_1, \dots, p_s)$.

## Main declarations

* `Papers.arxiv_2306_05959.IsTriangularIn`,
  `Papers.arxiv_2306_05959.isTriangularIn_iff_exists_upperTrapezoidal`,
  `Papers.arxiv_2306_05959.exists_triangular_sum_sq`,
  `Papers.arxiv_2306_05959.exists_padded_triangular_sum_sq`,
  `Papers.arxiv_2306_05959.exists_upperTrapezoidal_sum_sq`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Section 2, Lemma 2.4 (`\label{lemma:triangular}`, lines 271–284):
  `IsTriangularIn`, `isTriangularIn_def`, `isTriangularIn_iff`,
  `isTriangularIn_iff_exists_upperTrapezoidal`, `exists_triangular_sum_sq`,
  `exists_padded_triangular_sum_sq`, `exists_upperTrapezoidal_sum_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

private lemma sum_sq_linear_comb_eq_gram {σ R : Type*} [CommSemiring R] {κ ι : Type*}
    [Fintype κ] [Fintype ι] (B : Matrix κ ι R) (v : ι → MvPolynomial σ R) :
    ∑ k : κ, (∑ i : ι, B k i • v i) ^ 2 =
      ∑ i : ι, ∑ j : ι, (Bᵀ * B) i j • (v i * v j) := by
  calc ∑ k : κ, (∑ i : ι, B k i • v i) ^ 2
      = ∑ k : κ, ∑ i : ι, ∑ j : ι, (B k i * B k j) • (v i * v j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_smul_comm, mul_smul]
    _ = ∑ i : ι, ∑ j : ι, (∑ k : κ, B k i * B k j) • (v i * v j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm
    _ = ∑ i : ι, ∑ j : ι, (Bᵀ * B) i j • (v i * v j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [Matrix.mul_apply, Matrix.transpose_apply]

section TriangularSOS

variable {σ : Type*}

/-- A family of polynomials `q : Fin t' → MvPolynomial σ ℝ` is *in triangular shape* with respect
to `p : Fin s → MvPolynomial σ ℝ` if each `q i` belongs to the real span of
`{p j | i.1 ≤ j.1}`. -/
def IsTriangularIn {s t' : ℕ} (p : Fin s → MvPolynomial σ ℝ)
    (q : Fin t' → MvPolynomial σ ℝ) : Prop :=
  ∀ i : Fin t', q i ∈ Submodule.span ℝ (p '' {j : Fin s | i.1 ≤ j.1})

/-- Definitional formula for `IsTriangularIn`. -/
theorem isTriangularIn_def {s t' : ℕ} (p : Fin s → MvPolynomial σ ℝ)
    (q : Fin t' → MvPolynomial σ ℝ) :
    IsTriangularIn p q =
      (∀ i : Fin t', q i ∈ Submodule.span ℝ (p '' {j : Fin s | i.1 ≤ j.1})) := rfl

@[simp, grind =]
theorem isTriangularIn_iff {s t' : ℕ} {p : Fin s → MvPolynomial σ ℝ}
    {q : Fin t' → MvPolynomial σ ℝ} :
    IsTriangularIn p q ↔
      ∀ i : Fin t', q i ∈ Submodule.span ℝ (p '' {j : Fin s | i.1 ≤ j.1}) := Iff.rfl

/-- `IsTriangularIn p q` holds if and only if `q` is obtained from `p` via an upper-trapezoidal
real coefficient matrix `R : Matrix (Fin t') (Fin s) ℝ`. -/
theorem isTriangularIn_iff_exists_upperTrapezoidal {s t' : ℕ}
    {p : Fin s → MvPolynomial σ ℝ} {q : Fin t' → MvPolynomial σ ℝ} :
    IsTriangularIn p q ↔
      ∃ R : Matrix (Fin t') (Fin s) ℝ, R.IsUpperTrapezoidal ∧ ∀ i, q i = ∑ j, R i j • p j := by
  refine ⟨fun hq ↦ ?_, fun ⟨R, hR, hq⟩ i ↦ ?_⟩
  · have hex : ∀ i : Fin t', ∃ l : Fin s →₀ ℝ,
        l ∈ Finsupp.supported ℝ ℝ {j : Fin s | i.1 ≤ j.1} ∧
          Finsupp.linearCombination ℝ p l = q i :=
      fun i ↦ (Finsupp.mem_span_image_iff_linearCombination ℝ).mp (hq i)
    choose l hl_supp hl_eq using hex
    refine ⟨Matrix.of fun i j ↦ l i j, Matrix.isUpperTrapezoidal_iff.mpr fun i j hji ↦ ?_,
      fun i ↦ ?_⟩
    · by_contra hne
      have hmem : j ∈ {k : Fin s | i.1 ≤ k.1} :=
        hl_supp i (Finsupp.mem_support_iff.mpr hne)
      simp only [Set.mem_ofPred_eq] at hmem
      omega
    · rw [← hl_eq i, Finsupp.linearCombination_apply]
      simpa only [Matrix.of_apply] using
        Finsupp.sum_fintype (l i) (fun j a ↦ a • p j) (fun _ ↦ zero_smul ℝ _)
  · rw [hq i]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hji : j.1 < i.1
    · rw [Matrix.isUpperTrapezoidal_iff.mp hR i j hji, zero_smul]
      exact Submodule.zero_mem _
    · have hij : i.1 ≤ j.1 := Nat.le_of_not_lt hji
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hij, rfl⟩)

/-- **Triangular sum-of-squares reduction**: if `p : Fin s → MvPolynomial σ ℝ` consists of
degree-`d` homogeneous polynomials and `g = ∑ i : Fin t, q i ^ 2` where every `q i` lies in
`Submodule.span ℝ (Set.range p)`, then `g` decomposes as a sum of `t' ≤ min t s` squares of
degree-`d` homogeneous polynomials in triangular shape with respect to `p`. -/
theorem exists_triangular_sum_sq {d s t : ℕ} {p : Fin s → MvPolynomial σ ℝ}
    (hp : ∀ j, (p j).IsHomogeneous d) {g : MvPolynomial σ ℝ} {q : Fin t → MvPolynomial σ ℝ}
    (hg : g = ∑ i, q i ^ 2) (hq : ∀ i, q i ∈ Submodule.span ℝ (Set.range p)) :
    ∃ t' ≤ min t s, ∃ q' : Fin t' → MvPolynomial σ ℝ,
      g = ∑ i, q' i ^ 2 ∧ (∀ i, (q' i).IsHomogeneous d) ∧ IsTriangularIn p q' := by
  have hex : ∀ i : Fin t, ∃ l : Fin s →₀ ℝ, Finsupp.linearCombination ℝ p l = q i := fun i ↦ by
    have hmem : q i ∈ Submodule.span ℝ (p '' Set.univ) := by
      rw [Set.image_univ]; exact hq i
    obtain ⟨l, -, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmem
    exact ⟨l, hl⟩
  choose l hl using hex
  let A : Matrix (Fin t) (Fin s) ℝ := Matrix.of fun i j ↦ l i j
  have hq_eq : ∀ i : Fin t, q i = ∑ j : Fin s, A i j • p j := fun i ↦ by
    rw [← hl i, Finsupp.linearCombination_apply]
    simpa only [A, Matrix.of_apply] using
      Finsupp.sum_fintype (l i) (fun j a ↦ a • p j) (fun _ ↦ zero_smul ℝ _)
  let M : Matrix (Fin s) (Fin s) ℝ := Aᴴ * A
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hM_rank : M.rank ≤ min t s := by
    rw [Matrix.rank_conjTranspose_mul_self]
    exact le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  let t' : ℕ := M.rank
  obtain ⟨B, hB⟩ :=
    hM_psd.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin t') (by simp [t'])
  obtain ⟨Q, R, hQ, hR, hBR⟩ := Matrix.exists_real_qr B
  have hRR : Rᵀ * R = Aᵀ * A := by
    have hQTQ : Qᵀ * Q = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
    have hBB : Bᵀ * B = Rᵀ * R := by
      rw [hBR, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul]
    have hMA : Aᵀ * A = Bᵀ * B := by
      simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    exact hBB.symm.trans hMA.symm
  let q' : Fin t' → MvPolynomial σ ℝ := fun i ↦ ∑ j : Fin s, R i j • p j
  refine ⟨t', hM_rank, q', ?_, ?_,
    isTriangularIn_iff_exists_upperTrapezoidal.mpr ⟨R, hR, fun _ ↦ rfl⟩⟩
  · calc g = ∑ i : Fin t, (∑ j : Fin s, A i j • p j) ^ 2 := by
          rw [hg]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hq_eq i]
      _ = ∑ j₁ : Fin s, ∑ j₂ : Fin s, (Aᵀ * A) j₁ j₂ • (p j₁ * p j₂) :=
          sum_sq_linear_comb_eq_gram A p
      _ = ∑ j₁ : Fin s, ∑ j₂ : Fin s, (Rᵀ * R) j₁ j₂ • (p j₁ * p j₂) := by rw [hRR]
      _ = ∑ i : Fin t', q' i ^ 2 := (sum_sq_linear_comb_eq_gram R p).symm
  · intro i
    rw [← mem_homogeneousSubmodule]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ ((mem_homogeneousSubmodule d _).mpr (hp j))

/-- Zero-padded form of `exists_triangular_sum_sq`: any `t`-square decomposition
`g = ∑ i : Fin t, q i ^ 2` inside `Submodule.span ℝ (Set.range p)` can be replaced by a `t`-square
decomposition `g = ∑ i : Fin t, f i ^ 2` of degree-`d` homogeneous polynomials in triangular shape
with respect to `p`. -/
theorem exists_padded_triangular_sum_sq {d s t : ℕ} {p : Fin s → MvPolynomial σ ℝ}
    (hp : ∀ j, (p j).IsHomogeneous d) {g : MvPolynomial σ ℝ} {q : Fin t → MvPolynomial σ ℝ}
    (hg : g = ∑ i, q i ^ 2) (hq : ∀ i, q i ∈ Submodule.span ℝ (Set.range p)) :
    ∃ f : Fin t → MvPolynomial σ ℝ,
      g = ∑ i, f i ^ 2 ∧ (∀ i, (f i).IsHomogeneous d) ∧ IsTriangularIn p f := by
  obtain ⟨t', ht'le, q', hg', hq'_hom, hq'_tri⟩ := exists_triangular_sum_sq hp hg hq
  have ht't : t' ≤ t := ht'le.trans (Nat.min_le_left t s)
  let f : Fin t → MvPolynomial σ ℝ := fun i ↦ if hi : i.1 < t' then q' ⟨i.1, hi⟩ else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hg', ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE ht't)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective ht't hab]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.isLt]
    · intro i _ hnot
      have hge : ¬ i.1 < t' := fun hlt ↦
        hnot (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [f, hge]
  · intro i
    by_cases hi : i.1 < t'
    · simpa only [f, hi, ↓reduceDIte] using hq'_hom ⟨i.1, hi⟩
    · simpa only [f, hi, ↓reduceDIte] using isHomogeneous_zero σ ℝ d
  · intro i
    by_cases hi : i.1 < t'
    · simpa only [f, hi, ↓reduceDIte] using hq'_tri ⟨i.1, hi⟩
    · simp only [f, hi, ↓reduceDIte]
      exact Submodule.zero_mem _

/-- Matrix-coefficient form of `exists_padded_triangular_sum_sq`: under the same hypotheses, there
exists an upper-trapezoidal matrix `U : Matrix (Fin t) (Fin s) ℝ` such that
`g = ∑ i : Fin t, (∑ j : Fin s, U i j • p j) ^ 2`. -/
theorem exists_upperTrapezoidal_sum_sq {d s t : ℕ} {p : Fin s → MvPolynomial σ ℝ}
    (hp : ∀ j, (p j).IsHomogeneous d) {g : MvPolynomial σ ℝ} {q : Fin t → MvPolynomial σ ℝ}
    (hg : g = ∑ i, q i ^ 2) (hq : ∀ i, q i ∈ Submodule.span ℝ (Set.range p)) :
    ∃ U : Matrix (Fin t) (Fin s) ℝ,
      U.IsUpperTrapezoidal ∧ g = ∑ i : Fin t, (∑ j : Fin s, U i j • p j) ^ 2 := by
  obtain ⟨f, hgf, -, htri⟩ := exists_padded_triangular_sum_sq hp hg hq
  obtain ⟨U, hU, hfU⟩ := isTriangularIn_iff_exists_upperTrapezoidal.mp htri
  refine ⟨U, hU, ?_⟩
  rw [hgf]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hfU i]

end TriangularSOS

end Papers.arxiv_2306_05959

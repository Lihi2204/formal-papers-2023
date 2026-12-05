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

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule

import PaperLib.LinearAlgebra.TensorProduct.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Pythagoras Numbers of Real Forms and Homogeneous Sum-of-Squares Cones

This module formalizes the foundational definitions and properties of sum-of-squares length,
Pythagoras numbers of real multivariate forms, and homogeneous sum-of-squares cones from Section 1
and Subsection 1.1.1 of `arXiv:2306.05959v1`:

1. **SOS length and Pythagoras numbers of forms**: `HasSOSLengthAtMost` and `pythagorasNumber n m`,
   with unconditional `sInf` attainment (`isLeast_pythagorasNumber`), odd-degree vanishing
   (`pythagorasNumber_of_odd`), and the Gram-rank dimension upper bound `n.multichoose d` in
   degree `2 * d` (`pythagorasNumber_two_mul_le_multichoose`).
2. **Homogeneous SOS and nonnegativity cones**: `homogeneousSOSCone` ($\Sigma_{\sigma, 2d}$) and
   `homogeneousNonnegCone` ($P_{\sigma, m}$), homogeneous half-degree of SOS summands
   (`isHomogeneous_of_sum_sq_eq`), full linear span (`span_homogeneousSOSCone`), and nonempty
   topological interior (`interior_homogeneousSOSCone_nonempty`).

## Main declarations

* `Papers.arxiv_2306_05959.HasSOSLengthAtMost`,
  `Papers.arxiv_2306_05959.pythagorasNumber`,
  `Papers.arxiv_2306_05959.isLeast_pythagorasNumber`,
  `Papers.arxiv_2306_05959.le_pythagorasNumber_of_not_hasSOSLengthAtMost`,
  `Papers.arxiv_2306_05959.pythagorasNumber_of_odd`,
  `Papers.arxiv_2306_05959.pythagorasNumber_two_mul_le_multichoose`.
* `Papers.arxiv_2306_05959.homogeneousSOSCone`,
  `Papers.arxiv_2306_05959.homogeneousNonnegCone`,
  `Papers.arxiv_2306_05959.homogeneousSOSCone_le_homogeneousNonnegCone`,
  `Papers.arxiv_2306_05959.isHomogeneous_of_sum_sq_eq`,
  `Papers.arxiv_2306_05959.span_homogeneousSOSCone`,
  `Papers.arxiv_2306_05959.interior_homogeneousSOSCone_nonempty`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Section 1 (`\label{introduction}`, lines 209–211): `HasSOSLengthAtMost`,
  `hasSOSLengthAtMost_def`, `hasSOSLengthAtMost_iff`, `hasSOSLengthAtMost_zero`,
  `hasSOSLengthAtMost_zero_left_iff`, `HasSOSLengthAtMost.mono`, `HasSOSLengthAtMost.add`,
  `HasSOSLengthAtMost.isSumSq`, `isSumSq_iff_exists_hasSOSLengthAtMost`, `pythagorasNumber`,
  `pythagorasNumber_def`, `nonempty_setOf_forall_hasSOSLengthAtMost`, `isLeast_pythagorasNumber`,
  `hasSOSLengthAtMost_pythagorasNumber`, `pythagorasNumber_le_iff`, `le_pythagorasNumber_iff`,
  `le_pythagorasNumber_of_not_hasSOSLengthAtMost`, `pythagorasNumber_of_odd`,
  `pythagorasNumber_two_mul_le_multichoose`.
* Subsection 1.1.1 (`\label{section:prelim}`, lines 219–220):
  `mul_mem_homogeneousSubmodule_two_mul`, `homogeneousSOSCone`, `homogeneousSOSCone_def`,
  `mem_homogeneousSOSCone_iff`, `homogeneousNonnegCone`, `homogeneousNonnegCone_def`,
  `mem_homogeneousNonnegCone_iff`, `homogeneousSOSCone_le_homogeneousNonnegCone`,
  `isHomogeneous_of_sum_sq_eq`, `isHomogeneous_of_fin_sum_sq_eq`,
  `mem_homogeneousSOSCone_iff_exists_homogeneous_sum_sq`, `span_homogeneousSOSCone`,
  `interior_homogeneousSOSCone_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

/-! ### Internal homogeneous-component and quadratic-expansion helpers -/

section PrivateHelpers

private lemma sum_sq_eq_zero_iff {σ ι : Type*} {s : Finset ι} {q : ι → MvPolynomial σ ℝ} :
    ∑ i ∈ s, q i ^ 2 = 0 ↔ ∀ i ∈ s, q i = 0 := by
  refine ⟨fun h i hi ↦ MvPolynomial.funext fun x ↦ ?_, fun h ↦ Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · have hev := congrArg (eval x) h
    simp only [map_sum, map_pow, map_zero] at hev
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hev i hi
    simpa only [map_zero] using sq_eq_zero_iff.mp hsq
  · rw [h i hi, sq, zero_mul]

private lemma homogeneousComponent_two_mul_sq {σ : Type*} {m : ℕ} {q : MvPolynomial σ ℝ}
    (hvanish : ∀ x y : σ →₀ ℕ, x.degree + y.degree = 2 * m → x.degree ≠ m →
      q.coeff x * q.coeff y = 0) :
    homogeneousComponent (2 * m) (q ^ 2) = homogeneousComponent m q ^ 2 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hd : d.degree = 2 * m
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg : x.1.degree + x.2.degree = 2 * m := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = m
    · have h2 : x.2.degree = m := by omega
      simp [h1, h2]
    · simpa [h1] using hvanish x.1 x.2 hdeg h1
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = m
    · have h2 : x.2.degree ≠ m := fun h2 ↦
        hd (by rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2, two_mul])
      simp [h2]
    · simp [h1]

private lemma homogeneousComponent_sq_of_totalDegree_le {σ : Type*} {M : ℕ}
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ M) :
    homogeneousComponent (2 * M) (q ^ 2) = homogeneousComponent M q ^ 2 :=
  homogeneousComponent_two_mul_sq fun x y hsum h1 ↦ by
    by_cases h1lt : M < x.degree
    · rw [coeff_eq_zero_of_totalDegree_lt (hq.trans_lt h1lt), zero_mul]
    · have h2lt : M < y.degree := by omega
      rw [coeff_eq_zero_of_totalDegree_lt (hq.trans_lt h2lt), mul_zero]

private lemma homogeneousComponent_sq_of_lt_eq_zero {σ : Type*} {m : ℕ}
    {q : MvPolynomial σ ℝ} (hq : ∀ k < m, homogeneousComponent k q = 0) :
    homogeneousComponent (2 * m) (q ^ 2) = homogeneousComponent m q ^ 2 :=
  homogeneousComponent_two_mul_sq fun x y hsum h1 ↦ by
    by_cases h1lt : x.degree < m
    · have h0 := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff x) (hq x.degree h1lt)
      rw [show q.coeff x = 0 by simpa [coeff_homogeneousComponent] using h0, zero_mul]
    · have h2lt : y.degree < m := by omega
      have h0 := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff y) (hq y.degree h2lt)
      rw [show q.coeff y = 0 by simpa [coeff_homogeneousComponent] using h0, mul_zero]

private lemma exists_sup_totalDegree_of_sum_sq_isHomogeneous {σ ι : Type*} {m : ℕ}
    {f : MvPolynomial σ ℝ} (hf : f.IsHomogeneous m) {s : Finset ι} {q : ι → MvPolynomial σ ℝ}
    (hsum : f = ∑ i ∈ s, q i ^ 2) (hne : ∃ i ∈ s, q i ≠ 0) :
    ∃ M : ℕ, 2 * M = m ∧ ∀ i ∈ s, (q i).totalDegree ≤ M := by
  classical
  let S := s.filter fun i ↦ q i ≠ 0
  have hS : S.Nonempty := by obtain ⟨i, hi, hqi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hqi⟩⟩
  let M := S.sup fun i ↦ (q i).totalDegree
  have hall_M : ∀ i ∈ s, (q i).totalDegree ≤ M := fun i hi ↦ by
    by_cases hqi : q i = 0
    · simp [hqi]
    · exact Finset.le_sup (f := fun j ↦ (q j).totalDegree) (Finset.mem_filter.mpr ⟨hi, hqi⟩)
  refine ⟨M, ?_, hall_M⟩
  by_contra h2M_ne
  obtain ⟨j₀, hj₀S, hj₀M⟩ := Finset.exists_mem_eq_sup S hS fun i ↦ (q i).totalDegree
  have hj₀s : j₀ ∈ s := (Finset.mem_filter.mp hj₀S).1
  have hqj₀ : q j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  have hcomp_f : homogeneousComponent (2 * M) f = 0 := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hf)]
    simp [h2M_ne]
  have hsum_M : ∑ i ∈ s, homogeneousComponent M (q i) ^ 2 = 0 := by
    rw [← Finset.sum_congr rfl fun i hi ↦
      homogeneousComponent_sq_of_totalDegree_le (hall_M i hi), ← map_sum, ← hsum]
    exact hcomp_f
  have hzero := sum_sq_eq_zero_iff.mp hsum_M j₀ hj₀s
  have hMj₀ : M = (q j₀).totalDegree := hj₀M
  rw [hMj₀] at hzero
  exact homogeneousComponent_totalDegree_ne_zero (q j₀) hqj₀ hzero

private lemma eq_zero_of_isHomogeneous_odd_of_sum_sq {σ ι : Type*} {m : ℕ} (hm : Odd m)
    {f : MvPolynomial σ ℝ} (hf : f.IsHomogeneous m) {s : Finset ι} {q : ι → MvPolynomial σ ℝ}
    (hsum : f = ∑ i ∈ s, q i ^ 2) : f = 0 := by
  by_cases hne : ∃ i ∈ s, q i ≠ 0
  · obtain ⟨M, h2M, -⟩ := exists_sup_totalDegree_of_sum_sq_isHomogeneous hf hsum hne
    obtain ⟨r, rfl⟩ := hm; omega
  · push Not at hne; rw [hsum]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hne i hi, sq, zero_mul]

private lemma isHomogeneous_of_sum_sq_eq_aux {σ ι : Type*} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.IsHomogeneous (2 * d)) {s : Finset ι} {p : ι → MvPolynomial σ ℝ}
    (hsum : f = ∑ i ∈ s, p i ^ 2) {i : ι} (hi : i ∈ s) : (p i).IsHomogeneous d := by
  have htd : ∀ j ∈ s, (p j).totalDegree ≤ d := by
    by_cases hne : ∃ j ∈ s, p j ≠ 0
    · obtain ⟨M, h2M, hall⟩ := exists_sup_totalDegree_of_sum_sq_isHomogeneous hf hsum hne
      exact fun j hj ↦ (hall j hj).trans (by omega)
    · push Not at hne; exact fun j hj ↦ by simp [hne j hj]
  have hlt : ∀ m : ℕ, m < d → ∀ j ∈ s, homogeneousComponent m (p j) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmd
      have hprev : ∀ j ∈ s, ∀ k < m, homogeneousComponent k (p j) = 0 :=
        fun j hj k hkm ↦ ih k hkm (hkm.trans hmd) j hj
      have hcomp_f : homogeneousComponent (2 * m) f = 0 := by
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hf)]
        have hne : 2 * m ≠ 2 * d := by omega
        simp [hne]
      have hsum_m : ∑ j ∈ s, homogeneousComponent m (p j) ^ 2 = 0 := by
        rw [← Finset.sum_congr rfl fun j hj ↦
          homogeneousComponent_sq_of_lt_eq_zero (hprev j hj), ← map_sum, ← hsum]
        exact hcomp_f
      exact sum_sq_eq_zero_iff.mp hsum_m
  have hp_eq : homogeneousComponent d (p i) = p i := by
    ext α; rw [coeff_homogeneousComponent]; split_ifs with hα
    · rfl
    · rcases lt_or_gt_of_ne hα with hk | hk
      · have h0 := congrArg (fun q : MvPolynomial σ ℝ ↦ q.coeff α) (hlt α.degree hk i hi)
        simpa [coeff_homogeneousComponent] using h0.symm
      · exact (coeff_eq_zero_of_totalDegree_lt ((htd i hi).trans_lt hk)).symm
  exact hp_eq ▸ homogeneousComponent_isHomogeneous d (p i)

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

private lemma finsupp_peel_one {σ : Type*} {k : ℕ} {α : σ →₀ ℕ} (hα : α.degree = k + 1) :
    ∃ (i : σ) (α' : σ →₀ ℕ), α = α' + Finsupp.single i 1 ∧ α'.degree = k := by
  classical
  have hne : α ≠ 0 := by rintro rfl; simp at hα
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let α' : σ →₀ ℕ := α - Finsupp.single i 1
  have hadd : α' + Finsupp.single i 1 = α := by
    ext j; by_cases hj : j = i
    · subst hj; simp [α']; omega
    · simp [α', Finsupp.single_eq_of_ne hj]
  have hdeg : α'.degree = k := by
    have h := congrArg Finsupp.degree hadd
    rw [map_add, hα] at h
    have hs : (Finsupp.single i 1).degree = 1 := by simp
    omega
  exact ⟨i, α', hadd.symm, hdeg⟩

private lemma exists_finsupp_split_two_mul {σ : Type*} :
    ∀ {d : ℕ} {α : σ →₀ ℕ}, α.degree = 2 * d →
      ∃ β γ : σ →₀ ℕ, α = β + γ ∧ β.degree = d ∧ γ.degree = d
  | 0, α, hα => by
    have hα0 : α = 0 := by rw [← Finsupp.degree_eq_zero_iff]; simpa using hα
    exact ⟨0, 0, by simp [hα0]⟩
  | d + 1, α, hα => by
    obtain ⟨i₁, α₁, rfl, hdeg₁⟩ := finsupp_peel_one (k := 2 * d + 1) (by omega)
    obtain ⟨i₂, α₂, rfl, hdeg₂⟩ := finsupp_peel_one (k := 2 * d) hdeg₁
    obtain ⟨β₀, γ₀, rfl, hβ₀, hγ₀⟩ := exists_finsupp_split_two_mul hdeg₂
    refine ⟨β₀ + Finsupp.single i₁ 1, γ₀ + Finsupp.single i₂ 1, by abel, ?_, ?_⟩
    · rw [map_add, hβ₀]; simp
    · rw [map_add, hγ₀]; simp

private lemma sq_perturbation_identity {σ : Type*} (a b : MvPolynomial σ ℝ)
    (t r : ℝ) (hr : (t / 2) ^ 2 + r ^ 2 = 1) :
    a ^ 2 + b ^ 2 + t • (a * b) = (a + (t / 2) • b) ^ 2 + (r • b) ^ 2 := by
  simp only [smul_eq_C_mul]
  have h1 : (C t : MvPolynomial σ ℝ) = 2 * C (t / 2) := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← map_mul]; congr 1; ring
  have h2 : (1 : MvPolynomial σ ℝ) = C (t / 2) ^ 2 + C r ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_add, hr, map_one]
  calc a ^ 2 + b ^ 2 + C t * (a * b)
      = a ^ 2 + (1 : MvPolynomial σ ℝ) * b ^ 2 + C t * (a * b) := by ring
    _ = a ^ 2 + (C (t / 2) ^ 2 + C r ^ 2) * b ^ 2 + (2 * C (t / 2)) * (a * b) := by rw [← h2, ← h1]
    _ = (a + C (t / 2) * b) ^ 2 + (C r * b) ^ 2 := by ring

end PrivateHelpers

/-! ### 1. Sum-of-squares length and Pythagoras numbers of forms -/

section SOSLength

variable {σ : Type*}

/-- A real multivariate polynomial `f : MvPolynomial σ ℝ` has *sum-of-squares length at most `k`*
if it can be written as a sum of `k` squares `∑ i : Fin k, q i ^ 2`. -/
def HasSOSLengthAtMost (k : ℕ) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ q : Fin k → MvPolynomial σ ℝ, f = ∑ i, q i ^ 2

/-- Definitional formula for `HasSOSLengthAtMost`. -/
theorem hasSOSLengthAtMost_def (k : ℕ) (f : MvPolynomial σ ℝ) :
    HasSOSLengthAtMost k f = (∃ q : Fin k → MvPolynomial σ ℝ, f = ∑ i, q i ^ 2) := rfl

@[simp, grind =]
theorem hasSOSLengthAtMost_iff {k : ℕ} {f : MvPolynomial σ ℝ} :
    HasSOSLengthAtMost k f ↔ ∃ q : Fin k → MvPolynomial σ ℝ, f = ∑ i, q i ^ 2 := Iff.rfl

/-- The zero polynomial has sum-of-squares length at most `k` for every `k : ℕ`. -/
theorem hasSOSLengthAtMost_zero (k : ℕ) : HasSOSLengthAtMost k (0 : MvPolynomial σ ℝ) :=
  ⟨0, by simp⟩

/-- A polynomial has sum-of-squares length at most `0` if and only if it is `0`. -/
theorem hasSOSLengthAtMost_zero_left_iff {f : MvPolynomial σ ℝ} :
    HasSOSLengthAtMost 0 f ↔ f = 0 :=
  ⟨fun ⟨_, hf⟩ ↦ by simpa using hf, fun hf ↦ hf ▸ hasSOSLengthAtMost_zero 0⟩

/-- Monotonicity of `HasSOSLengthAtMost` in the number of squares `k`. -/
theorem HasSOSLengthAtMost.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : MvPolynomial σ ℝ}
    (hf : HasSOSLengthAtMost k₁ f) : HasSOSLengthAtMost k₂ f := by
  obtain ⟨q, rfl⟩ := hf
  refine ⟨fun i ↦ if hi : i.1 < k₁ then q ⟨i.1, hi⟩ else 0, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  · intro i _ hnot
    have hge : ¬ i.1 < k₁ := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hge]

/-- Adding two polynomials adds upper bounds on their sum-of-squares lengths. -/
theorem HasSOSLengthAtMost.add {k₁ k₂ : ℕ} {f g : MvPolynomial σ ℝ}
    (hf : HasSOSLengthAtMost k₁ f) (hg : HasSOSLengthAtMost k₂ g) :
    HasSOSLengthAtMost (k₁ + k₂) (f + g) := by
  obtain ⟨q₁, rfl⟩ := hf
  obtain ⟨q₂, rfl⟩ := hg
  refine ⟨Fin.addCases q₁ q₂, ?_⟩
  rw [Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Every polynomial satisfying `HasSOSLengthAtMost k` is a sum of squares (`IsSumSq`). -/
theorem HasSOSLengthAtMost.isSumSq {k : ℕ} {f : MvPolynomial σ ℝ}
    (hf : HasSOSLengthAtMost k f) : IsSumSq f := by
  obtain ⟨q, rfl⟩ := hf
  exact IsSumSq.sum_sq Finset.univ q

/-- A real multivariate polynomial is a sum of squares if and only if it has finite SOS length. -/
theorem isSumSq_iff_exists_hasSOSLengthAtMost {f : MvPolynomial σ ℝ} :
    IsSumSq f ↔ ∃ k : ℕ, HasSOSLengthAtMost k f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hk⟩ ↦ hk.isSumSq⟩
  induction hf with
  | zero => exact ⟨0, hasSOSLengthAtMost_zero 0⟩
  | sq_add a _ ih =>
    obtain ⟨k, hk⟩ := ih
    rw [← sq]
    exact ⟨1 + k, HasSOSLengthAtMost.add ⟨fun _ ↦ a, by simp⟩ hk⟩

end SOSLength

section PythagorasNumber

private lemma hasSOSLengthAtMost_multichoose_of_isHomogeneous_two_mul {σ : Type*} [Fintype σ]
    {d : ℕ} {f : MvPolynomial σ ℝ} (hf : f.IsHomogeneous (2 * d)) (hsos : IsSumSq f) :
    HasSOSLengthAtMost ((Fintype.card σ).multichoose d) f := by
  classical
  obtain ⟨k, q, hsum⟩ := isSumSq_iff_exists_hasSOSLengthAtMost.mp hsos
  have hq_hom : ∀ r : Fin k, q r ∈ homogeneousSubmodule σ ℝ d := fun r ↦
    (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_of_sum_sq_eq_aux hf hsum (Finset.mem_univ r))
  let Idx := {s : σ →₀ ℕ // s.degree = d}
  let b := TauCeti.homogeneousMonomialBasis (σ := σ) (R := ℝ) d
  have hcard : Fintype.card Idx = (Fintype.card σ).multichoose d := by
    rw [← Module.finrank_eq_card_basis b,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose σ ℝ d]
  let V : Matrix (Fin k) Idx ℝ := Matrix.of fun r s ↦ b.repr ⟨q r, hq_hom r⟩ s
  have hq_exp : ∀ r : Fin k, q r = ∑ s : Idx, V r s • (b s : MvPolynomial σ ℝ) := fun r ↦ by
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨q r, hq_hom r⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
    exact hrepr.symm
  have hrank : (Vᴴ * V).rank ≤ Fintype.card (Fin ((Fintype.card σ).multichoose d)) := by
    rw [Fintype.card_fin, ← hcard]
    exact (Vᴴ * V).rank_le_card_height
  obtain ⟨B, hB⟩ :=
    (Matrix.posSemidef_conjTranspose_mul_self V).exists_eq_conjTranspose_mul_self_of_rank_le hrank
  refine ⟨fun m ↦ ∑ s : Idx, B m s • (b s : MvPolynomial σ ℝ), ?_⟩
  calc f = ∑ r : Fin k, (∑ s : Idx, V r s • (b s : MvPolynomial σ ℝ)) ^ 2 := by
        rw [hsum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [← hq_exp r]
    _ = ∑ s₁ : Idx, ∑ s₂ : Idx, (Vᵀ * V) s₁ s₂ • ((b s₁ : MvPolynomial σ ℝ) * (b s₂ : _)) :=
        sum_sq_linear_comb_eq_gram V _
    _ = ∑ s₁ : Idx, ∑ s₂ : Idx, (Bᵀ * B) s₁ s₂ • ((b s₁ : MvPolynomial σ ℝ) * (b s₂ : _)) := by
        have hVB : Vᵀ * V = Bᵀ * B := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB
        rw [hVB]
    _ = ∑ m, (∑ s : Idx, B m s • (b s : MvPolynomial σ ℝ)) ^ 2 :=
        (sum_sq_linear_comb_eq_gram B _).symm

/-- The *Pythagoras number* `pythagorasNumber n m` of `n`-ary real forms of degree `m`, defined as
the least `k : ℕ` such that every homogeneous sum-of-squares polynomial in `MvPolynomial (Fin n) ℝ`
of degree `m` is a sum of `k` squares. -/
noncomputable def pythagorasNumber (n m : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ f : MvPolynomial (Fin n) ℝ,
    f.IsHomogeneous m → IsSumSq f → HasSOSLengthAtMost k f}

/-- Definitional formula for `pythagorasNumber`. -/
theorem pythagorasNumber_def (n m : ℕ) :
    pythagorasNumber n m =
      sInf {k : ℕ | ∀ f : MvPolynomial (Fin n) ℝ,
        f.IsHomogeneous m → IsSumSq f → HasSOSLengthAtMost k f} := rfl

/-- For all `(n, m : ℕ)`, the set of uniform SOS length bounds on degree-`m` homogeneous SOS
polynomials in `n` variables is nonempty (hence `sInf` in `pythagorasNumber n m` never takes a
default value on the empty set). -/
theorem nonempty_setOf_forall_hasSOSLengthAtMost (n m : ℕ) :
    {k : ℕ | ∀ f : MvPolynomial (Fin n) ℝ,
      f.IsHomogeneous m → IsSumSq f → HasSOSLengthAtMost k f}.Nonempty := by
  rcases m.even_or_odd with ⟨d, rfl⟩ | hm
  · refine ⟨n.multichoose d, fun _ hf hsos ↦ ?_⟩
    rw [← two_mul] at hf
    simpa only [Fintype.card_fin] using
      hasSOSLengthAtMost_multichoose_of_isHomogeneous_two_mul hf hsos
  · refine ⟨0, fun f hf hsos ↦ ?_⟩
    obtain ⟨k, q, hsum⟩ := isSumSq_iff_exists_hasSOSLengthAtMost.mp hsos
    rw [eq_zero_of_isHomogeneous_odd_of_sum_sq hm hf hsum]
    exact hasSOSLengthAtMost_zero 0

/-- `pythagorasNumber n m` is the least uniform SOS length bound for degree-`m` homogeneous SOS
polynomials in `n` variables. -/
theorem isLeast_pythagorasNumber (n m : ℕ) :
    IsLeast {k : ℕ | ∀ f : MvPolynomial (Fin n) ℝ,
      f.IsHomogeneous m → IsSumSq f → HasSOSLengthAtMost k f} (pythagorasNumber n m) :=
  ⟨Nat.sInf_mem (nonempty_setOf_forall_hasSOSLengthAtMost n m), fun _ hk ↦ Nat.sInf_le hk⟩

/-- Every homogeneous sum-of-squares polynomial `f : MvPolynomial (Fin n) ℝ` of degree `m` admits a
sum-of-squares decomposition of length `pythagorasNumber n m`. -/
theorem hasSOSLengthAtMost_pythagorasNumber {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous m) (hsos : IsSumSq f) :
    HasSOSLengthAtMost (pythagorasNumber n m) f :=
  (isLeast_pythagorasNumber n m).1 f hf hsos

/-- Upper-bound characterization of `pythagorasNumber`. -/
theorem pythagorasNumber_le_iff {n m k : ℕ} :
    pythagorasNumber n m ≤ k ↔
      ∀ f : MvPolynomial (Fin n) ℝ, f.IsHomogeneous m → IsSumSq f → HasSOSLengthAtMost k f :=
  ⟨fun hle _ hf hsos ↦ (hasSOSLengthAtMost_pythagorasNumber hf hsos).mono hle,
    fun hk ↦ (isLeast_pythagorasNumber n m).2 hk⟩

/-- Lower-bound characterization of `pythagorasNumber`. -/
theorem le_pythagorasNumber_iff {n m k : ℕ} :
    k ≤ pythagorasNumber n m ↔
      ∀ l : ℕ, (∀ f : MvPolynomial (Fin n) ℝ,
        f.IsHomogeneous m → IsSumSq f → HasSOSLengthAtMost l f) → k ≤ l :=
  ⟨fun hle _ hl ↦ hle.trans ((isLeast_pythagorasNumber n m).2 hl),
    fun hall ↦ hall (pythagorasNumber n m) (isLeast_pythagorasNumber n m).1⟩

/-- Witnessing a homogeneous sum-of-squares polynomial of degree `m` in `n` variables that cannot
be written as a sum of `k` squares proves `k + 1 ≤ pythagorasNumber n m`. -/
theorem le_pythagorasNumber_of_not_hasSOSLengthAtMost {n m k : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous m) (hsos : IsSumSq f) (hnot : ¬ HasSOSLengthAtMost k f) :
    k + 1 ≤ pythagorasNumber n m := by
  by_contra hlt
  exact hnot ((hasSOSLengthAtMost_pythagorasNumber hf hsos).mono (by omega))

/-- In odd degree `m`, every homogeneous SOS polynomial vanishes and `pythagorasNumber n m = 0`. -/
theorem pythagorasNumber_of_odd {n m : ℕ} (hm : Odd m) : pythagorasNumber n m = 0 := by
  refine Nat.eq_zero_of_le_zero (pythagorasNumber_le_iff.mpr fun f hf hsos ↦ ?_)
  obtain ⟨k, q, hsum⟩ := isSumSq_iff_exists_hasSOSLengthAtMost.mp hsos
  rw [eq_zero_of_isHomogeneous_odd_of_sum_sq hm hf hsum]
  exact hasSOSLengthAtMost_zero 0

/-- Dimension upper bound on the Pythagoras number in even degree: `pythagorasNumber n (2 * d)` is
bounded above by `dim H_{n, d} = n.multichoose d`. -/
theorem pythagorasNumber_two_mul_le_multichoose (n d : ℕ) :
    pythagorasNumber n (2 * d) ≤ n.multichoose d :=
  pythagorasNumber_le_iff.mpr fun _ hf hsos ↦ by
    simpa only [Fintype.card_fin] using
      hasSOSLengthAtMost_multichoose_of_isHomogeneous_two_mul hf hsos

end PythagorasNumber

/-! ### 2. Homogeneous SOS cone and nonnegative cone -/

section HomogeneousCones

/-- The product of two degree-`d` homogeneous polynomials lies in
`homogeneousSubmodule σ ℝ (2 * d)`. -/
theorem mul_mem_homogeneousSubmodule_two_mul {σ : Type*} {d : ℕ}
    (p q : homogeneousSubmodule σ ℝ d) :
    (p : MvPolynomial σ ℝ) * (q : MvPolynomial σ ℝ) ∈ homogeneousSubmodule σ ℝ (2 * d) := by
  rw [mem_homogeneousSubmodule, two_mul]
  exact ((mem_homogeneousSubmodule d _).mp p.2).mul ((mem_homogeneousSubmodule d _).mp q.2)

/-- The pointed convex cone `Σ_{σ, 2d}` of homogeneous sum-of-squares polynomials in
`homogeneousSubmodule σ ℝ (2 * d)`. -/
noncomputable def homogeneousSOSCone (σ : Type*) (d : ℕ) :
    PointedCone ℝ (homogeneousSubmodule σ ℝ (2 * d)) where
  carrier := {f | IsSumSq (f : MvPolynomial σ ℝ)}
  zero_mem' := by simp
  add_mem' {_ _} hf hg := hf.add hg
  smul_mem' c {f} hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    change IsSumSq ((c : ℝ) • (f : MvPolynomial σ ℝ))
    have hc_eq : ((c : ℝ) • (f : MvPolynomial σ ℝ)) =
        (C (Real.sqrt (c : ℝ)) * C (Real.sqrt (c : ℝ))) * (f : MvPolynomial σ ℝ) := by
      rw [← map_mul, Real.mul_self_sqrt c.2, smul_eq_C_mul]
    rw [hc_eq]
    exact (IsSumSq.mul_self _).mul hf

/-- Definitional carrier formula for `homogeneousSOSCone`. -/
theorem homogeneousSOSCone_def (σ : Type*) (d : ℕ) :
    (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d))) =
      {f : homogeneousSubmodule σ ℝ (2 * d) | IsSumSq (f : MvPolynomial σ ℝ)} := rfl

@[simp, grind =]
theorem mem_homogeneousSOSCone_iff {σ : Type*} {d : ℕ}
    {f : homogeneousSubmodule σ ℝ (2 * d)} :
    f ∈ homogeneousSOSCone σ d ↔ IsSumSq (f : MvPolynomial σ ℝ) := Iff.rfl

/-- The pointed convex cone `P_{σ, m}` of globally nonnegative homogeneous polynomials in
`homogeneousSubmodule σ ℝ m`. -/
noncomputable def homogeneousNonnegCone (σ : Type*) (m : ℕ) :
    PointedCone ℝ (homogeneousSubmodule σ ℝ m) where
  carrier := {f | ∀ x : σ → ℝ, 0 ≤ eval x (f : MvPolynomial σ ℝ)}
  zero_mem' := by simp
  add_mem' {_ _} hf hg x := by
    simp only [Submodule.coe_add, map_add]
    exact add_nonneg (hf x) (hg x)
  smul_mem' c {f} hf x := by
    change 0 ≤ eval x ((c : ℝ) • (f : MvPolynomial σ ℝ))
    rw [smul_eq_C_mul, map_mul, eval_C]
    exact mul_nonneg c.2 (hf x)

/-- Definitional carrier formula for `homogeneousNonnegCone`. -/
theorem homogeneousNonnegCone_def (σ : Type*) (m : ℕ) :
    (homogeneousNonnegCone σ m : Set (homogeneousSubmodule σ ℝ m)) =
      {f : homogeneousSubmodule σ ℝ m |
        ∀ x : σ → ℝ, 0 ≤ eval x (f : MvPolynomial σ ℝ)} := rfl

@[simp, grind =]
theorem mem_homogeneousNonnegCone_iff {σ : Type*} {m : ℕ}
    {f : homogeneousSubmodule σ ℝ m} :
    f ∈ homogeneousNonnegCone σ m ↔ ∀ x : σ → ℝ, 0 ≤ eval x (f : MvPolynomial σ ℝ) := Iff.rfl

/-- Every homogeneous sum-of-squares polynomial of degree `2 * d` is globally nonnegative:
`Σ_{σ, 2d} ≤ P_{σ, 2d}`. -/
theorem homogeneousSOSCone_le_homogeneousNonnegCone (σ : Type*) (d : ℕ) :
    homogeneousSOSCone σ d ≤ homogeneousNonnegCone σ (2 * d) := by
  intro f hf x
  obtain ⟨k, q, hsum⟩ := isSumSq_iff_exists_hasSOSLengthAtMost.mp hf
  rw [hsum, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by rw [map_pow]; exact sq_nonneg _

/-- Every polynomial appearing in a finite sum-of-squares decomposition of a homogeneous polynomial
of degree `2 * d` over `ℝ` is itself homogeneous of degree `d`. -/
theorem isHomogeneous_of_sum_sq_eq {σ ι : Type*} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.IsHomogeneous (2 * d)) {s : Finset ι} {p : ι → MvPolynomial σ ℝ}
    (hsum : f = ∑ i ∈ s, p i ^ 2) {i : ι} (hi : i ∈ s) : (p i).IsHomogeneous d :=
  isHomogeneous_of_sum_sq_eq_aux hf hsum hi

/-- `Fin`-indexed form of `isHomogeneous_of_sum_sq_eq`: every summand in
`f = ∑ i : Fin k, p i ^ 2` for homogeneous `f` of degree `2 * d` is homogeneous of degree `d`. -/
theorem isHomogeneous_of_fin_sum_sq_eq {σ : Type*} {d k : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.IsHomogeneous (2 * d)) {p : Fin k → MvPolynomial σ ℝ}
    (hsum : f = ∑ i, p i ^ 2) (i : Fin k) : (p i).IsHomogeneous d :=
  isHomogeneous_of_sum_sq_eq hf hsum (Finset.mem_univ i)

/-- Membership in `homogeneousSOSCone σ d` is equivalent to decomposing into squares of degree-`d`
homogeneous polynomials. -/
theorem mem_homogeneousSOSCone_iff_exists_homogeneous_sum_sq {σ : Type*} {d : ℕ}
    {f : homogeneousSubmodule σ ℝ (2 * d)} :
    f ∈ homogeneousSOSCone σ d ↔
      ∃ (k : ℕ) (p : Fin k → homogeneousSubmodule σ ℝ d),
        (f : MvPolynomial σ ℝ) = ∑ i, (p i : MvPolynomial σ ℝ) ^ 2 := by
  rw [mem_homogeneousSOSCone_iff, isSumSq_iff_exists_hasSOSLengthAtMost]
  refine ⟨fun ⟨k, q, hsum⟩ ↦ ⟨k, fun i ↦
      ⟨q i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_fin_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum i)⟩,
      hsum⟩,
    fun ⟨k, p, hsum⟩ ↦ ⟨k, fun i ↦ (p i : MvPolynomial σ ℝ), hsum⟩⟩

/-- The homogeneous SOS cone `homogeneousSOSCone σ d` spans the full space
`homogeneousSubmodule σ ℝ (2 * d)`. -/
theorem span_homogeneousSOSCone (σ : Type*) (d : ℕ) :
    Submodule.span ℝ (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hmem_basis : ∀ s : {s : σ →₀ ℕ // s.degree = 2 * d},
      TauCeti.homogeneousMonomialBasis (2 * d) s ∈
        Submodule.span ℝ (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d))) := by
    intro s
    obtain ⟨β, γ, hs, hβ, hγ⟩ := exists_finsupp_split_two_mul s.2
    let pβ : homogeneousSubmodule σ ℝ d :=
      ⟨monomial β 1, (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 hβ)⟩
    let pγ : homogeneousSubmodule σ ℝ d :=
      ⟨monomial γ 1, (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 hγ)⟩
    let g₁ : homogeneousSubmodule σ ℝ (2 * d) :=
      ⟨((pβ + pγ : homogeneousSubmodule σ ℝ d) : MvPolynomial σ ℝ) *
        ((pβ + pγ : homogeneousSubmodule σ ℝ d) : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul (pβ + pγ) (pβ + pγ)⟩
    let g₂ : homogeneousSubmodule σ ℝ (2 * d) :=
      ⟨(pβ : MvPolynomial σ ℝ) * (pβ : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul pβ pβ⟩ +
      ⟨(pγ : MvPolynomial σ ℝ) * (pγ : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul pγ pγ⟩
    have hg₁ : g₁ ∈ homogeneousSOSCone σ d := IsSumSq.mul_self _
    have hg₂ : g₂ ∈ homogeneousSOSCone σ d := (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
    have hmon : TauCeti.homogeneousMonomialBasis (R := ℝ) (2 * d) s =
        (1 / 2 : ℝ) • (g₁ - g₂) := by
      apply Subtype.ext
      rw [TauCeti.coe_homogeneousMonomialBasis, Submodule.coe_smul_of_tower, Submodule.coe_sub]
      have hmul : (pβ : MvPolynomial σ ℝ) * (pγ : MvPolynomial σ ℝ) = monomial s.1 (1 : ℝ) := by
        simp [pβ, pγ, hs]
      calc monomial s.1 (1 : ℝ)
          = (1 / 2 : ℝ) • ((2 : ℝ) • ((pβ : MvPolynomial σ ℝ) * (pγ : MvPolynomial σ ℝ))) := by
            rw [hmul, smul_smul]; norm_num
        _ = (1 / 2 : ℝ) • ((g₁ : MvPolynomial σ ℝ) - (g₂ : MvPolynomial σ ℝ)) := by
            congr 1; simp only [g₁, g₂, Submodule.coe_add, two_smul]; ring
    rw [hmon]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span hg₁) (Submodule.subset_span hg₂))
  rw [← (TauCeti.homogeneousMonomialBasis (2 * d)).linearCombination_repr f,
    Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hmem_basis s)

/-- In finitely many variables, the homogeneous SOS cone `homogeneousSOSCone σ d` is
full-dimensional: its topological interior in `homogeneousSubmodule σ ℝ (2 * d)` is nonempty. -/
theorem interior_homogeneousSOSCone_nonempty (σ : Type*) [Finite σ] (d : ℕ) :
    (interior (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d)))).Nonempty := by
  classical
  cases nonempty_fintype σ
  let Idx := {s : σ →₀ ℕ // s.degree = 2 * d}
  choose β γ hsplit hβ hγ using fun α : Idx ↦ exists_finsupp_split_two_mul α.2
  let pβ : Idx → homogeneousSubmodule σ ℝ d :=
    fun α ↦ ⟨monomial (β α) 1,
      (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 (hβ α))⟩
  let pγ : Idx → homogeneousSubmodule σ ℝ d :=
    fun α ↦ ⟨monomial (γ α) 1,
      (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 (hγ α))⟩
  let f₀ : homogeneousSubmodule σ ℝ (2 * d) :=
    ∑ α : Idx,
      (⟨(pβ α : MvPolynomial σ ℝ) * (pβ α : MvPolynomial σ ℝ),
          mul_mem_homogeneousSubmodule_two_mul (pβ α) (pβ α)⟩ +
        ⟨(pγ α : MvPolynomial σ ℝ) * (pγ α : MvPolynomial σ ℝ),
          mul_mem_homogeneousSubmodule_two_mul (pγ α) (pγ α)⟩)
  let U : Set (homogeneousSubmodule σ ℝ (2 * d)) :=
    {g | ∀ α : Idx, |TauCeti.homogeneousCoeffCLM (2 * d) α.1 (g - f₀)| < 2}
  have hU_open : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun α ↦ isOpen_lt (by fun_prop) continuous_const
  have hf₀U : f₀ ∈ U := fun α ↦ by simp
  have hU_sub : U ⊆ (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d))) := by
    intro g hg
    rw [SetLike.mem_coe, mem_homogeneousSOSCone_iff]
    let h := g - f₀
    let ε : Idx → ℝ := fun α ↦ (h : MvPolynomial σ ℝ).coeff α.1
    have hε_lt : ∀ α, |ε α| < 2 := fun α ↦ by
      simpa only [TauCeti.homogeneousCoeffCLM_apply] using hg α
    have hh_eq : (h : MvPolynomial σ ℝ) =
        ∑ α : Idx, ε α • ((pβ α : MvPolynomial σ ℝ) * (pγ α : MvPolynomial σ ℝ)) := by
      have heq_fun : ε = (TauCeti.homogeneousCoeffEquiv (2 * d) h : Idx → ℝ) :=
        _root_.funext fun α ↦ (TauCeti.homogeneousCoeffEquiv_apply h α).symm
      have hsymm : (TauCeti.homogeneousCoeffEquiv (2 * d)).symm ε = h :=
        (TauCeti.homogeneousCoeffEquiv (2 * d)).symm_apply_eq.mpr heq_fun
      have hcoe := congrArg Subtype.val hsymm
      rw [TauCeti.coe_homogeneousCoeffEquiv_symm_apply] at hcoe
      rw [← hcoe]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [pβ, pγ, ← hsplit α, smul_monomial]
    have hg_eq : (g : MvPolynomial σ ℝ) =
        ∑ α : Idx,
          (((pβ α : MvPolynomial σ ℝ) + (ε α / 2) • (pγ α : MvPolynomial σ ℝ)) ^ 2 +
            (Real.sqrt (1 - (ε α) ^ 2 / 4) • (pγ α : MvPolynomial σ ℝ)) ^ 2) := by
      have hgf : g = f₀ + h := (add_sub_cancel f₀ g).symm
      rw [hgf, Submodule.coe_add, hh_eq]
      simp only [f₀, Submodule.coe_sum, Submodule.coe_add, ← sq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hnonneg : 0 ≤ 1 - (ε α) ^ 2 / 4 := by
        have hlt := abs_lt.mp (hε_lt α)
        nlinarith
      exact sq_perturbation_identity _ _ (ε α) (Real.sqrt (1 - (ε α) ^ 2 / 4))
        (by rw [Real.sq_sqrt hnonneg]; ring)
    rw [hg_eq]
    exact IsSumSq.sum fun α _ ↦ (IsSquare.isSumSq ⟨_, sq _⟩).add (IsSquare.isSumSq ⟨_, sq _⟩)
  exact ⟨f₀, mem_interior.mpr ⟨U, hU_sub, hU_open, hf₀U⟩⟩

end HomogeneousCones

end Papers.arxiv_2306_05959

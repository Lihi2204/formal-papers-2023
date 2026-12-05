module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Linear Codes with
   Prescribed Hull Dimension and Minimum Distance", arXiv:2305.07140 (v1),
   https://arxiv.org/abs/2305.07140v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Algebra.Field.ZMod
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Foundational Linear-Code Definitions and Diagonal-Gram Hulls (`arXiv:2305.07140v1`)

This module formalizes the foundational definitions and structural lemmas from Section 2 of
Ghurumuruhan Ganesan, *"Linear Codes with Prescribed Hull Dimension and
Minimum Distance"* (`arXiv:2305.07140v1`), expressed directly on canonical `TauCeti` and
`PaperLib` carriers:

1. **$[m, k]_q$-spaces, Euclidean hulls, and minimum distance (lines 292–299)**:
   * Characterization of dimension `Module.finrank F C = k` of a linear code
     `C : TauCeti.LinearCode F (Fin m)` via linearly independent $k$-tuples
     (`finrank_eq_iff_exists_basis`), cardinality `Nat.card C = q ^ Module.finrank F C`
     (`natCard_eq_pow_finrank`), and direct bridges for Euclidean hull dimension `C.hullDim`
     at $t = 0$ (`hullDim_eq_zero_iff_isLCD`) and $t = k$
     (`hullDim_eq_finrank_iff_isSelfOrthogonal`).
   * Equivalence between pairwise Hamming distance lower bounds $d(x, y) \ge d$ ($x \ne y$) and
     nonzero Hamming weight lower bounds $\mathrm{wt}(x) \ge d$ ($x \ne 0$) for vector spaces, and
     equivalence with `d ≤ (C : Set (Fin m → F)).hammingMinDist` when `1 ≤ Module.finrank F C`.
2. **Mutually orthogonal vector families and Diagonal-Gram Hull Theorem (lines 334, 407–409)**:
   * Pairwise orthogonality `IsMutuallyOrthogonal g` ($g_i \cdot g_j^T = 0$ for $i \ne j$), and
     proof that if a generator matrix $G \in \mathbb{F}^{k \times \iota}$ has linearly independent,
     mutually orthogonal rows with self-dot-products vanishing precisely for $i < t$, then
     `G.generatedBy.euclideanHull` is spanned by the first $t$ rows and `G.generatedBy.hullDim = t`.
3. **Gilbert–Varshamov-type sum $\theta(q, m, d)$ (`hullTheta`, lines 303–305, 375)**:
   * $\theta(q, m, d) = \sum_{j=0}^{d-1} (q - 1)^{j+1} \binom{m}{j}$, its factorization
     `(q - 1) * TauCeti.hammingBallVolume q m (d - 1)`, parameter consequences (`2 * k ≤ m` and
     monotonicity in $i \le k$), and equivalence of $1 + \theta < q^{m + 2 - 2k}$ over $\mathbb{N}$
     with the signed-exponent inequality over $\mathbb{Z}$ (`one_add_hullTheta_lt_zpow_iff`).

## Main declarations

* `Papers.arxiv_2305_07140.finrank_span_of_linearIndependent`,
  `Papers.arxiv_2305_07140.finrank_generatedBy_of_linearIndependent`,
  `Papers.arxiv_2305_07140.finrank_eq_iff_exists_basis`,
  `Papers.arxiv_2305_07140.natCard_eq_pow_finrank`,
  `Papers.arxiv_2305_07140.hullDim_eq_zero_iff_isLCD`,
  `Papers.arxiv_2305_07140.hullDim_eq_finrank_iff_isSelfOrthogonal`,
  `Papers.arxiv_2305_07140.forall_le_hammingDist_iff_forall_le_hammingNorm`,
  `Papers.arxiv_2305_07140.le_hammingMinDist_iff_forall_ne`,
  `Papers.arxiv_2305_07140.le_hammingMinDist_iff_hammingNorm`.
* `Papers.arxiv_2305_07140.IsMutuallyOrthogonal`,
  `Papers.arxiv_2305_07140.isMutuallyOrthogonal_def`,
  `Papers.arxiv_2305_07140.isMutuallyOrthogonal_iff`,
  `Papers.arxiv_2305_07140.vecMul_dotProduct_row_of_isMutuallyOrthogonal`,
  `Papers.arxiv_2305_07140.mem_euclideanHull_generatedBy_iff_of_diagonal_gram`,
  `Papers.arxiv_2305_07140.euclideanHull_generatedBy_eq_span_take_of_diagonal_gram`,
  `Papers.arxiv_2305_07140.hullDim_generatedBy_of_diagonal_gram`.
* `Papers.arxiv_2305_07140.hullTheta`, `Papers.arxiv_2305_07140.hullTheta_def`,
  `Papers.arxiv_2305_07140.hullTheta_zero`, `Papers.arxiv_2305_07140.hullTheta_succ`,
  `Papers.arxiv_2305_07140.hullTheta_eq_mul_hammingBallVolume`,
  `Papers.arxiv_2305_07140.le_one_add_hullTheta`,
  `Papers.arxiv_2305_07140.two_mul_le_of_one_add_hullTheta_lt`,
  `Papers.arxiv_2305_07140.one_add_hullTheta_lt_pow_sub_of_le`,
  `Papers.arxiv_2305_07140.one_add_hullTheta_lt_zpow_iff`.
* `Papers.arxiv_2305_07140.hullDim_repetitionCode_zmod_two_fin_three`,
  `Papers.arxiv_2305_07140.hullDim_repetitionCode_zmod_three_fin_three`,
  `Papers.arxiv_2305_07140.hammingMinDist_repetitionCode_zmod_two_fin_three`,
  `Papers.arxiv_2305_07140.isMutuallyOrthogonal_one_row`,
  `Papers.arxiv_2305_07140.not_isMutuallyOrthogonal_const_one`.

## Source correspondence

* `main.tex` (`arXiv:2305.07140v1`), Section 2:
  * Line 292 (basis and $[m, k]_q$-space dimension):
    `Papers.arxiv_2305_07140.finrank_span_of_linearIndependent`,
    `Papers.arxiv_2305_07140.finrank_generatedBy_of_linearIndependent`,
    `Papers.arxiv_2305_07140.finrank_eq_iff_exists_basis`,
    `Papers.arxiv_2305_07140.natCard_eq_pow_finrank`.
  * Lines 294–296 (dual, hull, LCD $t = 0$, self-orthogonal $t = k$):
    `Submodule.euclideanDual`, `Submodule.euclideanHull`, `Submodule.hullDim`,
    `Papers.arxiv_2305_07140.hullDim_eq_zero_iff_isLCD`,
    `Papers.arxiv_2305_07140.hullDim_eq_finrank_iff_isSelfOrthogonal`.
  * Lines 297–299 (Hamming distance, weight, and minimum distance equivalence):
    `Set.hammingMinDist`,
    `Papers.arxiv_2305_07140.forall_le_hammingDist_iff_forall_le_hammingNorm`,
    `Papers.arxiv_2305_07140.le_hammingMinDist_iff_forall_ne`,
    `Papers.arxiv_2305_07140.le_hammingMinDist_iff_hammingNorm`.
  * Lines 303–305, 375 (`\label{q_cond}` and $\theta$):
    `Papers.arxiv_2305_07140.hullTheta`,
    `Papers.arxiv_2305_07140.hullTheta_eq_mul_hammingBallVolume`,
    `Papers.arxiv_2305_07140.two_mul_le_of_one_add_hullTheta_lt`,
    `Papers.arxiv_2305_07140.one_add_hullTheta_lt_pow_sub_of_le`,
    `Papers.arxiv_2305_07140.one_add_hullTheta_lt_zpow_iff`.
  * Lines 334, 407–409 (mutually orthogonal vectors and diagonal-Gram hull dimension $t$):
    `Papers.arxiv_2305_07140.IsMutuallyOrthogonal`,
    `Papers.arxiv_2305_07140.mem_euclideanHull_generatedBy_iff_of_diagonal_gram`,
    `Papers.arxiv_2305_07140.euclideanHull_generatedBy_eq_span_take_of_diagonal_gram`,
    `Papers.arxiv_2305_07140.hullDim_generatedBy_of_diagonal_gram`.

## Formalization Notes

* Line 297 writes the summation upper limit in the Hamming distance formula as `n` in place of the
  ambient block length `m`; the formalization uses the ambient coordinate type `Fin m` throughout.
-/

public section

noncomputable section

open Finset Function Matrix Module Set
open scoped Matrix

namespace Papers.arxiv_2305_07140

/-! ### `[m, k]_q`-spaces, hulls, and minimum distance -/

section CodeBasics

variable {F ι : Type*} [Field F]

/-- The space spanned by `k` linearly independent vectors `g : Fin k → ι → F` has dimension
`k`. -/
theorem finrank_span_of_linearIndependent {k : ℕ} {g : Fin k → ι → F}
    (hg : LinearIndependent F g) :
    Module.finrank F (Submodule.span F (Set.range g)) = k := by
  rw [finrank_span_eq_card hg, Fintype.card_fin]

/-- The linear code generated by a `k × ι` matrix with linearly independent rows has dimension `k`.
-/
theorem finrank_generatedBy_of_linearIndependent {k : ℕ} {G : Matrix (Fin k) ι F}
    (hG : LinearIndependent F G.row) :
    Module.finrank F G.generatedBy = k := by
  rw [Matrix.generatedBy_eq_span_rows, finrank_span_of_linearIndependent hG]

/-- A linear code `C : TauCeti.LinearCode F ι` has dimension `k` if and only if it is spanned by
`k` linearly independent vectors `g : Fin k → ι → F`. -/
theorem finrank_eq_iff_exists_basis [Finite ι] {C : TauCeti.LinearCode F ι} {k : ℕ} :
    Module.finrank F C = k ↔
      ∃ g : Fin k → ι → F, LinearIndependent F g ∧ Submodule.span F (Set.range g) = C := by
  constructor
  · intro hk
    let b : Module.Basis (Fin k) F C := Module.finBasisOfFinrankEq F C hk
    have hgen := TauCeti.LinearCode.isGeneratorMatrix_of_basis b
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows] at hgen
    exact ⟨(Matrix.of fun r ↦ (b r : ι → F)).row,
      TauCeti.LinearCode.linearIndependent_row_of_basis b, hgen⟩
  · rintro ⟨g, hg, rfl⟩
    exact finrank_span_of_linearIndependent hg

/-- Over a finite field `F` of cardinality `q`, a linear code `C : TauCeti.LinearCode F ι` has
`Nat.card C = q ^ Module.finrank F C` codewords. -/
theorem natCard_eq_pow_finrank [Finite ι] [Fintype F] (C : TauCeti.LinearCode F ι) :
    Nat.card C = Fintype.card F ^ Module.finrank F C := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]

variable [Fintype ι]

/-- **Complementary dual (`t = 0`) characterization**: a linear code `C` has hull dimension `0`
if and only if `C.IsLCD`. -/
theorem hullDim_eq_zero_iff_isLCD (C : TauCeti.LinearCode F ι) :
    C.hullDim = 0 ↔ C.IsLCD :=
  (Submodule.isLCD_iff_hullDim_eq_zero C).symm

/-- **Self-orthogonal (`t = k`) characterization**: a linear code `C` has hull dimension equal to
`Module.finrank F C` if and only if `C.IsSelfOrthogonal`. -/
theorem hullDim_eq_finrank_iff_isSelfOrthogonal (C : TauCeti.LinearCode F ι) :
    C.hullDim = Module.finrank F C ↔ C.IsSelfOrthogonal :=
  (Submodule.isSelfOrthogonal_iff_hullDim_eq_finrank C).symm

/-- For any linear code `C : TauCeti.LinearCode F ι`, every pair of distinct codewords has Hamming
distance at least `d` if and only if every nonzero codeword has Hamming weight at least `d`. -/
theorem forall_le_hammingDist_iff_forall_le_hammingNorm [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {d : ℕ} :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  constructor
  · intro h x hx hx0
    simpa only [hammingDist_zero_right] using h x hx 0 C.zero_mem hx0
  · intro h x hx y hy hxy
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]
    exact h (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)

/-- For a nonzero linear code (`1 ≤ Module.finrank F C`), `d ≤ (C : Set (ι → F)).hammingMinDist`
is equivalent to every pair of distinct codewords having Hamming distance at least `d`. -/
theorem le_hammingMinDist_iff_forall_ne [DecidableEq F] {C : TauCeti.LinearCode F ι}
    (hC : 1 ≤ Module.finrank F C) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  have hne : C ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hC
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff C).mp hne
  exact Set.le_hammingMinDist_iff ⟨x, hx, 0, C.zero_mem, hx0⟩

/-- For a nonzero linear code (`1 ≤ Module.finrank F C`), `d ≤ (C : Set (ι → F)).hammingMinDist`
is equivalent to every nonzero codeword having Hamming weight at least `d`. -/
theorem le_hammingMinDist_iff_hammingNorm [DecidableEq F] {C : TauCeti.LinearCode F ι}
    (hC : 1 ≤ Module.finrank F C) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  rw [le_hammingMinDist_iff_forall_ne hC, forall_le_hammingDist_iff_forall_le_hammingNorm]

end CodeBasics

/-! ### Mutually orthogonal vectors and Diagonal-Gram Hull Dimension Theorem -/

section DiagonalGramHull

variable {R : Type*} {ι κ : Type*}

/-- A family of vectors `g : κ → ι → R` is *mutually orthogonal* if `g i ⬝ᵥ g j = 0` for all
distinct indices `i ≠ j`. -/
def IsMutuallyOrthogonal [Mul R] [AddCommMonoid R] [Fintype ι] (g : κ → ι → R) : Prop :=
  Pairwise fun i j ↦ g i ⬝ᵥ g j = 0

/-- Definitional expansion of `IsMutuallyOrthogonal`. -/
theorem isMutuallyOrthogonal_def [Mul R] [AddCommMonoid R] [Fintype ι] (g : κ → ι → R) :
    IsMutuallyOrthogonal g = Pairwise fun i j ↦ g i ⬝ᵥ g j = 0 := by
  rfl

/-- Pairwise characterization of `IsMutuallyOrthogonal g`. -/
@[simp, grind =]
theorem isMutuallyOrthogonal_iff [Mul R] [AddCommMonoid R] [Fintype ι] {g : κ → ι → R} :
    IsMutuallyOrthogonal g ↔ ∀ i j : κ, i ≠ j → g i ⬝ᵥ g j = 0 := by
  rfl

variable {F : Type*} [Field F] [Fintype ι]

/-- If the rows of `G : Matrix (Fin k) ι F` are mutually orthogonal, then the dot product of any
linear combination `a ᵥ* G` with the `i`-th row `G.row i` equals
`a i * (G.row i ⬝ᵥ G.row i)`. -/
theorem vecMul_dotProduct_row_of_isMutuallyOrthogonal {k : ℕ} {G : Matrix (Fin k) ι F}
    (horth : IsMutuallyOrthogonal G.row) (a : Fin k → F) (i : Fin k) :
    (a ᵥ* G) ⬝ᵥ G.row i = a i * (G.row i ⬝ᵥ G.row i) := by
  rw [vecMul_eq_sum, sum_dotProduct]
  rw [Finset.sum_eq_single i]
  · exact smul_dotProduct (a i) (G.row i) (G.row i)
  · intro j _ hji
    change (a j • G.row j) ⬝ᵥ G.row i = 0
    rw [smul_dotProduct, isMutuallyOrthogonal_iff.mp horth j i hji, smul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- **Membership in the hull of a diagonal-Gram code**: if the rows of `G : Matrix (Fin k) ι F`
are mutually orthogonal and their self-dot-products vanish precisely for indices `i.val < t`, then
`a ᵥ* G ∈ G.generatedBy.euclideanHull` if and only if `a i = 0` for all `t ≤ i.val`. -/
theorem mem_euclideanHull_generatedBy_iff_of_diagonal_gram {k : ℕ} {G : Matrix (Fin k) ι F}
    (horth : IsMutuallyOrthogonal G.row) {t : ℕ}
    (hdiag : ∀ i : Fin k, G.row i ⬝ᵥ G.row i = 0 ↔ i.val < t) (a : Fin k → F) :
    a ᵥ* G ∈ G.generatedBy.euclideanHull ↔ ∀ i : Fin k, t ≤ i.val → a i = 0 := by
  rw [Submodule.mem_euclideanHull, and_iff_right (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩),
    Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hdot : ∀ i : Fin k, G.row i ⬝ᵥ (a ᵥ* G) = a i * (G.row i ⬝ᵥ G.row i) := fun i ↦ by
    rw [dotProduct_comm, vecMul_dotProduct_row_of_isMutuallyOrthogonal horth a i]
  simp_rw [hdot, mul_eq_zero]
  constructor
  · intro h i hi
    have hnot : ¬ i.val < t := Nat.not_lt.mpr hi
    exact (h i).resolve_right (mt (hdiag i).mp hnot)
  · intro h i
    by_cases hi : i.val < t
    · exact Or.inr ((hdiag i).mpr hi)
    · exact Or.inl (h i (Nat.not_lt.mp hi))

/-- **Hull span of a diagonal-Gram code**: if the rows of `G : Matrix (Fin k) ι F` are mutually
orthogonal and their self-dot-products vanish precisely for indices `i.val < t` (with `t ≤ k`),
then `G.generatedBy.euclideanHull` equals the span of the first `t` rows of `G`. -/
theorem euclideanHull_generatedBy_eq_span_take_of_diagonal_gram {k : ℕ}
    {G : Matrix (Fin k) ι F} (horth : IsMutuallyOrthogonal G.row) {t : ℕ} (ht : t ≤ k)
    (hdiag : ∀ i : Fin k, G.row i ⬝ᵥ G.row i = 0 ↔ i.val < t) :
    G.generatedBy.euclideanHull =
      Submodule.span F (Set.range fun i : Fin t ↦ G.row (Fin.castLE ht i)) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (Submodule.euclideanHull_le_self _ hv)
    have ha := (mem_euclideanHull_generatedBy_iff_of_diagonal_gram horth hdiag a).mp hv
    rw [vecMul_eq_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.val < t
    · have hcast : Fin.castLE ht ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hcast]
      exact Submodule.smul_mem _ (a (Fin.castLE ht ⟨i.val, hi⟩))
        (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
    · rw [ha i (Nat.not_lt.mp hi), zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    have hrow : G.row (Fin.castLE ht i) = Pi.single (Fin.castLE ht i) (1 : F) ᵥ* G := by
      ext j
      simp [vecMul, Matrix.row]
    rw [SetLike.mem_coe, hrow, mem_euclideanHull_generatedBy_iff_of_diagonal_gram horth hdiag]
    intro j hj
    have hne : j ≠ Fin.castLE ht i := by
      intro heq
      have hlt : j.val < t := by
        rw [heq]
        exact i.isLt
      omega
    exact Pi.single_eq_of_ne hne 1

/-- **Diagonal-Gram Hull Dimension Theorem**: if the rows of `G : Matrix (Fin k) ι F` are
linearly independent and mutually orthogonal, and their self-dot-products vanish precisely for the
first `t ≤ k` rows, then `G.generatedBy.hullDim = t`. -/
theorem hullDim_generatedBy_of_diagonal_gram {k : ℕ} {G : Matrix (Fin k) ι F}
    (hli : LinearIndependent F G.row) (horth : IsMutuallyOrthogonal G.row) {t : ℕ} (ht : t ≤ k)
    (hdiag : ∀ i : Fin k, G.row i ⬝ᵥ G.row i = 0 ↔ i.val < t) :
    G.generatedBy.hullDim = t := by
  rw [Submodule.hullDim_def, euclideanHull_generatedBy_eq_span_take_of_diagonal_gram horth ht hdiag]
  have hli_take : LinearIndependent F (fun i : Fin t ↦ G.row (Fin.castLE ht i)) :=
    hli.comp (Fin.castLE ht) (Fin.castLE_injective ht)
  exact finrank_span_of_linearIndependent hli_take

end DiagonalGramHull

/-! ### Gilbert–Varshamov-type sum `hullTheta` -/

section HullTheta

/-- The Gilbert–Varshamov-type sum
$\theta(q, m, d) = \sum_{j=0}^{d-1} (q - 1)^{j+1} \binom{m}{j}$. -/
def hullTheta (q m d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, (q - 1) ^ (j + 1) * m.choose j

/-- Definitional expansion of `hullTheta`. -/
theorem hullTheta_def (q m d : ℕ) :
    hullTheta q m d = ∑ j ∈ Finset.range d, (q - 1) ^ (j + 1) * m.choose j := by
  rfl

/-- At `d = 0`, `hullTheta q m 0 = 0`. -/
@[simp, grind =]
theorem hullTheta_zero (q m : ℕ) : hullTheta q m 0 = 0 := by
  simp [hullTheta_def]

/-- One-step recursion for `hullTheta` in the distance parameter `d`. -/
theorem hullTheta_succ (q m d : ℕ) :
    hullTheta q m (d + 1) = hullTheta q m d + (q - 1) ^ (d + 1) * m.choose d :=
  Finset.sum_range_succ _ d

/-- For `d ≥ 1`, `hullTheta q m d = (q - 1) * TauCeti.hammingBallVolume q m (d - 1)`. -/
theorem hullTheta_eq_mul_hammingBallVolume {q m d : ℕ} (hd : 1 ≤ d) :
    hullTheta q m d = (q - 1) * TauCeti.hammingBallVolume q m (d - 1) := by
  rw [hullTheta_def, TauCeti.hammingBallVolume_def, Nat.sub_add_cancel hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', mul_assoc, mul_comm ((q - 1) ^ j)]

/-- For `d ≥ 1`, the `j = 0` term in `hullTheta q m d` gives `q ≤ 1 + hullTheta q m d`. -/
theorem le_one_add_hullTheta {q m d : ℕ} (hd : 1 ≤ d) :
    q ≤ 1 + hullTheta q m d := by
  rw [hullTheta_eq_mul_hammingBallVolume hd]
  have hpos : 1 ≤ TauCeti.hammingBallVolume q m (d - 1) :=
    TauCeti.hammingBallVolume_pos q m (d - 1)
  have hmul : q - 1 ≤ (q - 1) * TauCeti.hammingBallVolume q m (d - 1) := by
    simpa using Nat.mul_le_mul_left (q - 1) hpos
  omega

/-- The inequality `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)` with `2 ≤ q` and `1 ≤ d` forces
`2 * k ≤ m`. -/
theorem two_mul_le_of_one_add_hullTheta_lt {q m k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta q m d < q ^ (m + 2 - 2 * k)) :
    2 * k ≤ m := by
  by_contra hlt
  have hexp : m + 2 - 2 * k ≤ 1 := by omega
  have hpow : q ^ (m + 2 - 2 * k) ≤ q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hexp
  have hle : q ≤ 1 + hullTheta q m d := le_one_add_hullTheta hd
  omega

/-- Monotonicity across step indices `i ≤ k`: if `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`,
then `1 + hullTheta q m d < q ^ (m + 2 - 2 * i)` for every `i ≤ k`. -/
theorem one_add_hullTheta_lt_pow_sub_of_le {q m k d i : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hik : i ≤ k) (hcond : 1 + hullTheta q m d < q ^ (m + 2 - 2 * k)) :
    1 + hullTheta q m d < q ^ (m + 2 - 2 * i) := by
  have h2k : 2 * k ≤ m := two_mul_le_of_one_add_hullTheta_lt hq hd hcond
  have hexp : m + 2 - 2 * k ≤ m + 2 - 2 * i := by omega
  exact hcond.trans_le (Nat.pow_le_pow_right (by omega) hexp)

/-- Equivalence between the truncated-`ℕ` exponent inequality
`1 + hullTheta q m d < q ^ (m + 2 - 2 * k)` and the exact signed-integer exponent inequality
`(1 + hullTheta q m d : ℝ) < (q : ℝ) ^ ((m : ℤ) - 2 * k + 2)` when `2 ≤ q` and `1 ≤ d`. -/
theorem one_add_hullTheta_lt_zpow_iff {q m k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ((1 + hullTheta q m d : ℕ) : ℝ) < (q : ℝ) ^ ((m : ℤ) - 2 * k + 2) ↔
      1 + hullTheta q m d < q ^ (m + 2 - 2 * k) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  have h2 : (2 : ℝ) ≤ (1 + hullTheta q m d : ℕ) := by
    exact_mod_cast (hq.trans (le_one_add_hullTheta hd))
  constructor
  · intro hlt
    have hexp : (0 : ℤ) < (m : ℤ) - 2 * k + 2 := by
      by_contra hle
      have hz : (q : ℝ) ^ ((m : ℤ) - 2 * k + 2) ≤ 1 :=
        zpow_le_one_of_nonpos₀ hq1.le (not_lt.mp hle)
      linarith
    have hnat : 2 * k ≤ m + 2 := by omega
    have hcast : ((m : ℤ) - 2 * k + 2) = ((m + 2 - 2 * k : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast] at hlt
    exact_mod_cast hlt
  · intro hlt
    have h2k : 2 * k ≤ m := two_mul_le_of_one_add_hullTheta_lt hq hd hlt
    have hcast : ((m : ℤ) - 2 * k + 2) = ((m + 2 - 2 * k : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast]
    exact_mod_cast hlt

end HullTheta

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete witness for `hullDim = 0` (LCD code): the binary triple-repetition code
`TauCeti.repetitionCode (ZMod 2) (Fin 3)` has hull dimension `0`. -/
theorem hullDim_repetitionCode_zmod_two_fin_three :
    (TauCeti.repetitionCode (ZMod 2) (Fin 3)).hullDim = 0 := by
  rw [hullDim_eq_zero_iff_isLCD, TauCeti.isLCD_repetitionCode_iff, Fintype.card_fin]
  decide

/-- Concrete witness for `hullDim = 1` (self-orthogonal code): the ternary triple-repetition code
`TauCeti.repetitionCode (ZMod 3) (Fin 3)` has hull dimension `1`. -/
theorem hullDim_repetitionCode_zmod_three_fin_three :
    (TauCeti.repetitionCode (ZMod 3) (Fin 3)).hullDim = 1 := by
  have hSO : (TauCeti.repetitionCode (ZMod 3) (Fin 3)).IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, TauCeti.euclideanDual_repetitionCode]
    intro x hx
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 3) (Fin 3)).mp hx
    clear hx
    rw [TauCeti.mem_singleParityCheckCode]
    revert a
    decide
  rw [(hullDim_eq_finrank_iff_isSelfOrthogonal _).mpr hSO]
  have hcard := natCard_eq_pow_finrank (TauCeti.repetitionCode (ZMod 3) (Fin 3))
  rw [TauCeti.natCard_repetitionCode, Nat.card_eq_fintype_card, ZMod.card] at hcard
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) (hcard.symm.trans (pow_one 3).symm)

/-- Concrete witness for canonical minimum distance: the binary triple-repetition code has
`Set.hammingMinDist` equal to `3` (and hence `≥ 3` and not `≥ 4`). -/
theorem hammingMinDist_repetitionCode_zmod_two_fin_three :
    (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
  rw [TauCeti.hammingMinDist_repetitionCode, Fintype.card_fin]

/-- Positive witness for `IsMutuallyOrthogonal`: the rows of the `3 × 3` identity matrix over
`ZMod 2` are mutually orthogonal. -/
theorem isMutuallyOrthogonal_one_row :
    IsMutuallyOrthogonal ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).row) := by
  rw [isMutuallyOrthogonal_iff]
  decide

/-- Negative witness for `IsMutuallyOrthogonal`: two copies of the all-ones vector in
`(Fin 3 → ZMod 2)` are not mutually orthogonal. -/
theorem not_isMutuallyOrthogonal_const_one :
    ¬ IsMutuallyOrthogonal (fun _ : Fin 2 ↦ Function.const (Fin 3) (1 : ZMod 2)) := by
  rw [isMutuallyOrthogonal_iff]
  decide

end Witnesses

end Papers.arxiv_2305_07140

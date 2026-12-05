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

public import Mathlib.Geometry.Convex.Cone.Dual
public import Papers.arxiv_2306_05959.PythagorasNumber

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef

/-!
# Gram Spectrahedra and Dual Sum-of-Squares Cones

This module formalizes the Gram spectrahedron and dual SOS cone machinery from Subsections 1.1.2
and 1.1.3 of `arXiv:2306.05959v1`:

1. **Gram spectrahedra**: `homogeneousGramMap` and `gramSpectrahedron`, SOS and rank
   characterizations (`exists_mem_gramSpectrahedron_rank_le_iff`), convexity
   (`convex_gramSpectrahedron`), and compactness (`isCompact_gramSpectrahedron`).
2. **Dual SOS cone and bilinear forms**: `dualSOSCone` ($\Sigma_{\sigma, 2d}^*$) and
   `sosDualBilinForm` ($Q_\ell(p, q) = \ell(pq)$), positive semidefiniteness characterizations,
   geometric Hahn–Banach boundary support (`exists_mem_dualSOSCone_ne_zero_of_mem_frontier`) and
   converse (`mem_frontier_homogeneousSOSCone_of_mem_dualSOSCone`), and SOS summand kernel
   annihilation (`sosDualBilinForm_eq_zero_of_sum_sq_eq`,
   `toMatrix_sosDualBilinForm_mulVec_eq_zero_of_sum_sq_eq`).

## Main declarations

* `Papers.arxiv_2306_05959.homogeneousGramMap`,
  `Papers.arxiv_2306_05959.gramSpectrahedron`,
  `Papers.arxiv_2306_05959.exists_mem_gramSpectrahedron_rank_le_iff`,
  `Papers.arxiv_2306_05959.convex_gramSpectrahedron`,
  `Papers.arxiv_2306_05959.isCompact_gramSpectrahedron`.
* `Papers.arxiv_2306_05959.dualSOSCone`,
  `Papers.arxiv_2306_05959.sosDualBilinForm`,
  `Papers.arxiv_2306_05959.mem_dualSOSCone_iff_isPosSemidef`,
  `Papers.arxiv_2306_05959.mem_dualSOSCone_iff_posSemidef_toMatrix`,
  `Papers.arxiv_2306_05959.exists_mem_dualSOSCone_ne_zero_of_mem_frontier`,
  `Papers.arxiv_2306_05959.mem_frontier_homogeneousSOSCone_of_mem_dualSOSCone`,
  `Papers.arxiv_2306_05959.sosDualBilinForm_eq_zero_of_sum_sq_eq`,
  `Papers.arxiv_2306_05959.toMatrix_sosDualBilinForm_mulVec_eq_zero_of_sum_sq_eq`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Subsection 1.1.2 (lines 221–223): `homogeneousGramMap`, `homogeneousGramMap_def`,
  `coe_homogeneousGramMap_apply`, `eval_homogeneousGramMap`, `homogeneousGramMap_transpose`,
  `homogeneousGramMap_conjTranspose_mul_self`, `gramSpectrahedron`, `gramSpectrahedron_def`,
  `mem_gramSpectrahedron_iff`, `mem_homogeneousSOSCone_iff_exists_posSemidef`,
  `mem_homogeneousSOSCone_iff_gramSpectrahedron_nonempty`,
  `exists_mem_gramSpectrahedron_rank_le_iff`, `convex_gramSpectrahedron`,
  `isCompact_gramSpectrahedron`.
* Subsection 1.1.3 (`\label{section:bilineal}`, lines 225–232): `dualSOSCone`, `dualSOSCone_def`,
  `mem_dualSOSCone_iff`, `sosDualBilinForm`, `sosDualBilinForm_def`, `sosDualBilinForm_apply`,
  `isSymm_sosDualBilinForm`, `mem_dualSOSCone_iff_isPosSemidef`,
  `mem_dualSOSCone_iff_posSemidef_toMatrix`, `exists_mem_dualSOSCone_ne_zero_of_mem_frontier`,
  `mem_frontier_homogeneousSOSCone_of_mem_dualSOSCone`,
  `sosDualBilinForm_self_eq_zero_of_sum_sq_eq`, `sosDualBilinForm_eq_zero_of_sum_sq_eq`,
  `toMatrix_sosDualBilinForm_mulVec_eq_zero_of_sum_sq_eq`,
  `sosDualBilinForm_eq_zero_of_fin_sum_sq_eq`,
  `toMatrix_sosDualBilinForm_mulVec_eq_zero_of_fin_sum_sq_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

section PrivateHelpers

private lemma sum_sq_eq_zero_iff {σ ι : Type*} {s : Finset ι} {q : ι → MvPolynomial σ ℝ} :
    ∑ i ∈ s, q i ^ 2 = 0 ↔ ∀ i ∈ s, q i = 0 := by
  refine ⟨fun h i hi ↦ MvPolynomial.funext fun x ↦ ?_, fun h ↦ Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · have hev := congrArg (eval x) h
    simp only [map_sum, map_pow, map_zero] at hev
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hev i hi
    simpa only [map_zero] using sq_eq_zero_iff.mp hsq
  · rw [h i hi, sq, zero_mul]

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

end PrivateHelpers

/-! ### 1. The Gram spectrahedron -/

section GramSpectrahedron

section GeneralVariables

variable {σ ι : Type*} [Fintype ι] {d : ℕ}

/-- The linear Gram map sending a matrix `A : Matrix ι ι ℝ` to the degree-`2 * d` homogeneous
polynomial `∑ i, ∑ j, A i j • (b i * b j)` with respect to a basis `b` of
`homogeneousSubmodule σ ℝ d`. -/
noncomputable def homogeneousGramMap
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d)) :
    Matrix ι ι ℝ →ₗ[ℝ] homogeneousSubmodule σ ℝ (2 * d) where
  toFun A := ⟨∑ i : ι, ∑ j : ι, A i j • ((b i : MvPolynomial σ ℝ) * (b j : MvPolynomial σ ℝ)),
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (mul_mem_homogeneousSubmodule_two_mul (b i) (b j))⟩
  map_add' A₁ A₂ := Subtype.ext <| by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
  map_smul' c A := Subtype.ext <| by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply,
      Submodule.coe_smul_of_tower]

/-- Definitional formula for `homogeneousGramMap`. -/
theorem homogeneousGramMap_def (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (A : Matrix ι ι ℝ) :
    (homogeneousGramMap b A : MvPolynomial σ ℝ) =
      ∑ i : ι, ∑ j : ι, A i j • ((b i : MvPolynomial σ ℝ) * (b j : MvPolynomial σ ℝ)) := rfl

@[simp]
theorem coe_homogeneousGramMap_apply (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (A : Matrix ι ι ℝ) :
    (homogeneousGramMap b A : MvPolynomial σ ℝ) =
      ∑ i : ι, ∑ j : ι, A i j • ((b i : MvPolynomial σ ℝ) * (b j : MvPolynomial σ ℝ)) := rfl

/-- Pointwise evaluation of `homogeneousGramMap b A` at `x : σ → ℝ` equals the quadratic form
`(b(x))ᵀ A (b(x))`. -/
theorem eval_homogeneousGramMap (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (A : Matrix ι ι ℝ) (x : σ → ℝ) :
    eval x (homogeneousGramMap b A : MvPolynomial σ ℝ) =
      (fun i ↦ eval x (b i : MvPolynomial σ ℝ)) ⬝ᵥ
        A.mulVec (fun j ↦ eval x (b j : MvPolynomial σ ℝ)) := by
  simp only [coe_homogeneousGramMap_apply, map_sum, smul_eq_C_mul, map_mul, eval_C, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem homogeneousGramMap_transpose (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (A : Matrix ι ι ℝ) :
    homogeneousGramMap b Aᵀ = homogeneousGramMap b A := by
  apply Subtype.ext
  simp only [coe_homogeneousGramMap_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- Applying `homogeneousGramMap b` to a Gram matrix `Bᴴ * B` produces the sum of squares of the
row linear combinations `∑ i, B k i • b i`. -/
theorem homogeneousGramMap_conjTranspose_mul_self {κ : Type*} [Fintype κ]
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d)) (B : Matrix κ ι ℝ) :
    (homogeneousGramMap b (Bᴴ * B) : MvPolynomial σ ℝ) =
      ∑ k : κ, (∑ i : ι, B k i • (b i : MvPolynomial σ ℝ)) ^ 2 := by
  rw [coe_homogeneousGramMap_apply, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (sum_sq_linear_comb_eq_gram B _).symm

/-- The *Gram spectrahedron* of `f : homogeneousSubmodule σ ℝ (2 * d)` with respect to a basis `b`
of `homogeneousSubmodule σ ℝ d`, consisting of all positive semidefinite matrices `A` such that
`homogeneousGramMap b A = f`. -/
def gramSpectrahedron (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (f : homogeneousSubmodule σ ℝ (2 * d)) : Set (Matrix ι ι ℝ) :=
  {A | A.PosSemidef ∧ homogeneousGramMap b A = f}

/-- Definitional formula for `gramSpectrahedron`. -/
theorem gramSpectrahedron_def (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (f : homogeneousSubmodule σ ℝ (2 * d)) :
    gramSpectrahedron b f = {A | A.PosSemidef ∧ homogeneousGramMap b A = f} := rfl

@[simp, grind =]
theorem mem_gramSpectrahedron_iff {b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d)}
    {f : homogeneousSubmodule σ ℝ (2 * d)} {A : Matrix ι ι ℝ} :
    A ∈ gramSpectrahedron b f ↔ A.PosSemidef ∧ homogeneousGramMap b A = f := Iff.rfl

/-- Positive-semidefinite Gram-matrix characterization of homogeneous SOS polynomials:
`f ∈ homogeneousSOSCone σ d` if and only if `f = homogeneousGramMap b A` for some positive
semidefinite matrix `A : Matrix ι ι ℝ`. -/
theorem mem_homogeneousSOSCone_iff_exists_posSemidef
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    {f : homogeneousSubmodule σ ℝ (2 * d)} :
    f ∈ homogeneousSOSCone σ d ↔
      ∃ A : Matrix ι ι ℝ, A.PosSemidef ∧ homogeneousGramMap b A = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨A, hA, hAf⟩ ↦ ?_⟩
  · obtain ⟨r, p, hsum⟩ := mem_homogeneousSOSCone_iff_exists_homogeneous_sum_sq.mp hf
    let B : Matrix (Fin r) ι ℝ := Matrix.of fun k i ↦ b.repr (p k) i
    refine ⟨Bᴴ * B, Matrix.posSemidef_conjTranspose_mul_self B, Subtype.ext ?_⟩
    rw [homogeneousGramMap_conjTranspose_mul_self, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrepr := congrArg Subtype.val (b.sum_repr (p k))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
    rw [← hrepr]
    rfl
  · obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
    rw [mem_homogeneousSOSCone_iff, ← hAf, homogeneousGramMap_conjTranspose_mul_self]
    exact IsSumSq.sum_sq Finset.univ _

/-- `f ∈ homogeneousSOSCone σ d` if and only if its Gram spectrahedron is nonempty. -/
theorem mem_homogeneousSOSCone_iff_gramSpectrahedron_nonempty
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    {f : homogeneousSubmodule σ ℝ (2 * d)} :
    f ∈ homogeneousSOSCone σ d ↔ (gramSpectrahedron b f).Nonempty :=
  mem_homogeneousSOSCone_iff_exists_posSemidef b

/-- Rank characterization of SOS length on the Gram spectrahedron: `gramSpectrahedron b f` contains
a matrix of rank at most `r` if and only if `f` is a sum of `r` squares. -/
theorem exists_mem_gramSpectrahedron_rank_le_iff
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    {f : homogeneousSubmodule σ ℝ (2 * d)} {r : ℕ} :
    (∃ A ∈ gramSpectrahedron b f, A.rank ≤ r) ↔
      HasSOSLengthAtMost r (f : MvPolynomial σ ℝ) := by
  refine ⟨fun ⟨A, ⟨hA, hAf⟩, hr⟩ ↦ ?_, fun ⟨q, hsum⟩ ↦ ?_⟩
  · obtain ⟨B, rfl⟩ :=
      hA.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin r) (by simpa using hr)
    refine ⟨fun k ↦ ∑ i : ι, B k i • (b i : MvPolynomial σ ℝ), ?_⟩
    rw [← hAf, homogeneousGramMap_conjTranspose_mul_self]
  · have hq : ∀ k : Fin r, q k ∈ homogeneousSubmodule σ ℝ d := fun k ↦
      (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_fin_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum k)
    let B : Matrix (Fin r) ι ℝ := Matrix.of fun k i ↦ b.repr ⟨q k, hq k⟩ i
    obtain ⟨hpsd, hrank⟩ :=
      (Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self (m := Fin r)).mpr ⟨B, rfl⟩
    refine ⟨Bᴴ * B, ⟨hpsd, Subtype.ext ?_⟩, by simpa using hrank⟩
    rw [homogeneousGramMap_conjTranspose_mul_self, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨q k, hq k⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
    rw [← hrepr]
    rfl

/-- The Gram spectrahedron of any homogeneous polynomial `f` is convex. -/
theorem convex_gramSpectrahedron (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (f : homogeneousSubmodule σ ℝ (2 * d)) :
    Convex ℝ (gramSpectrahedron b f) := by
  intro A₁ hA₁ A₂ hA₂ u v hu hv huv
  refine ⟨(hA₁.1.smul hu).add (hA₂.1.smul hv), ?_⟩
  rw [map_add, map_smul, map_smul, hA₁.2, hA₂.2, ← add_smul, huv, one_smul]

end GeneralVariables

section CompactGramSpectrahedron

/-- In finitely many variables, the Gram spectrahedron of every homogeneous polynomial `f` of
degree `2 * d` is a compact subset of `Matrix ι ι ℝ`. -/
theorem isCompact_gramSpectrahedron {σ ι : Type*} [Finite σ] [Fintype ι] {d : ℕ}
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    (f : homogeneousSubmodule σ ℝ (2 * d)) :
    IsCompact (gramSpectrahedron b f) := by
  classical
  cases nonempty_fintype σ
  have hgram_cont : Continuous (homogeneousGramMap b) := by
    have heq : (homogeneousGramMap b : Matrix ι ι ℝ → homogeneousSubmodule σ ℝ (2 * d)) =
        fun A ↦ ∑ i : ι, ∑ j : ι, A i j •
          (⟨(b i : MvPolynomial σ ℝ) * (b j : MvPolynomial σ ℝ),
            mul_mem_homogeneousSubmodule_two_mul (b i) (b j)⟩ :
            homogeneousSubmodule σ ℝ (2 * d)) := by
      ext A : 1
      apply Subtype.ext
      simp [coe_homogeneousGramMap_apply]
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_id.matrix_elem i j).smul continuous_const
  have hclosed : IsClosed (gramSpectrahedron b f) :=
    isClosed_setOfPred_posSemidef.inter (isClosed_singleton.preimage hgram_cont)
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let Idx := {s : σ →₀ ℕ // s.degree = 2 * d}
    let Ψ : Matrix ι ι ℝ → homogeneousSubmodule σ ℝ (2 * d) :=
      fun B ↦ homogeneousGramMap b (Bᴴ * B)
    let φ : homogeneousSubmodule σ ℝ (2 * d) → ℝ :=
      fun g ↦ ∑ s : Idx, |TauCeti.homogeneousCoeffCLM (2 * d) s.1 g|
    have hΨ_cont : Continuous Ψ :=
      hgram_cont.comp ((continuous_id.matrix_transpose).matrix_mul continuous_id |>.congr fun B ↦
        by simp [Matrix.conjTranspose_eq_transpose_of_trivial])
    have hφ_cont : Continuous φ :=
      continuous_finsetSum _ fun s _ ↦ (TauCeti.homogeneousCoeffCLM (2 * d) s.1).continuous.abs
    let K : Set (Matrix ι ι ℝ) := {B | ∑ k : ι, ∑ i : ι, (B k i) ^ 2 = 1}
    have hK_closed : IsClosed K :=
      isClosed_eq
        (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun i _ ↦
          (continuous_id.matrix_elem k i).pow 2)
        continuous_const
    have hK_sub : K ⊆ (Set.Icc (-1 : ℝ) 1).matrix := by
      intro B hB k i
      have hle : (B k i) ^ 2 ≤ 1 := by
        rw [← hB]
        refine le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (B k j)) (Finset.mem_univ i)) ?_
        exact Finset.single_le_sum
          (fun k' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (B k' j))
          (Finset.mem_univ k)
      exact ⟨by nlinarith, by nlinarith⟩
    have hK_compact : IsCompact K := isCompact_Icc.matrix.of_isClosed_subset hK_closed hK_sub
    have hK_ne : K.Nonempty := by
      let E₀ : Matrix ι ι ℝ := Matrix.of fun k i ↦ if k = i₀ ∧ i = i₀ then 1 else 0
      refine ⟨E₀, ?_⟩
      change ∑ k : ι, ∑ i : ι, (E₀ k i) ^ 2 = 1
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · simp [E₀]
      · intro i _ hne; simp [E₀, hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro k _ hne; exact Finset.sum_eq_zero fun i _ ↦ by simp [E₀, hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    obtain ⟨B₀, hB₀K, hB₀_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (hφ_cont.comp hΨ_cont).continuousOn
    let m : ℝ := φ (Ψ B₀)
    have hm_pos : 0 < m := by
      have hm_nonneg : 0 ≤ m := Finset.sum_nonneg fun s _ ↦ abs_nonneg _
      refine lt_of_le_of_ne hm_nonneg fun hm0 ↦ ?_
      have hsum0 : ∑ s : Idx, |TauCeti.homogeneousCoeffCLM (2 * d) s.1 (Ψ B₀)| = 0 := hm0.symm
      have hcoeff0 : ∀ s : Idx, TauCeti.homogeneousCoeffEquiv (2 * d) (Ψ B₀) s = 0 := fun s ↦ by
        have habs0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 s
          (Finset.mem_univ s)
        simpa only [TauCeti.homogeneousCoeffEquiv_apply, TauCeti.homogeneousCoeffCLM_apply] using
          abs_eq_zero.mp habs0
      have hΨ0 : Ψ B₀ = 0 :=
        (TauCeti.homogeneousCoeffEquiv (2 * d)).map_eq_zero_iff.mp (_root_.funext hcoeff0)
      have hpoly0 : ∑ k : ι, (∑ i : ι, B₀ k i • (b i : MvPolynomial σ ℝ)) ^ 2 = 0 := by
        rw [← homogeneousGramMap_conjTranspose_mul_self]
        exact congrArg Subtype.val hΨ0
      have hB₀0 : ∀ k i : ι, B₀ k i = 0 := fun k i ↦ by
        have hk0 : ∑ j : ι, B₀ k j • b j = 0 :=
          Subtype.ext (by simpa using sum_sq_eq_zero_iff.mp hpoly0 k (Finset.mem_univ k))
        exact Fintype.linearIndependent_iff.mp b.linearIndependent (B₀ k) hk0 i
      have h10 : (1 : ℝ) = 0 := by
        rw [← hB₀K]
        exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hB₀0 k i]
      exact one_ne_zero h10
    let C : ℝ := φ f / m
    have hsub : gramSpectrahedron b f ⊆ (Set.Icc (-C) C).matrix := by
      intro A ⟨hA, hAf⟩ i j
      obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
      let S : ℝ := ∑ k : ι, ∑ l : ι, (B k l) ^ 2
      have hS_nonneg : 0 ≤ S :=
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _
      have hS_le : S ≤ C := by
        by_cases hS0 : S = 0
        · rw [hS0]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm_pos.le
        · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
          let r : ℝ := Real.sqrt S
          have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_nonneg
          have hrinv_sq : r⁻¹ ^ 2 = S⁻¹ := by rw [inv_pow, hr_sq]
          have hrBK : r⁻¹ • B ∈ K := by
            change ∑ k : ι, ∑ l : ι, (r⁻¹ * B k l) ^ 2 = 1
            have hpull : ∑ k : ι, ∑ l : ι, (r⁻¹ * B k l) ^ 2 = r⁻¹ ^ 2 * S := by
              simp only [S, mul_pow, Finset.mul_sum]
            rw [hpull, hrinv_sq, inv_mul_cancel₀ hS_pos.ne']
          have hmin : m ≤ φ (Ψ (r⁻¹ • B)) := hB₀_min hrBK
          have hΨ_smul : Ψ (r⁻¹ • B) = S⁻¹ • f := by
            change homogeneousGramMap b ((r⁻¹ • B)ᴴ * (r⁻¹ • B)) = S⁻¹ • f
            rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, ← sq, hrinv_sq, map_smul, hAf]
          have hφ_smul : φ (S⁻¹ • f) = S⁻¹ * φ f := by
            simp only [φ, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hS_pos),
              Finset.mul_sum]
          rw [hΨ_smul, hφ_smul] at hmin
          rw [le_div_iff₀ hm_pos]
          have hmul := mul_le_mul_of_nonneg_left hmin hS_nonneg
          rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
          linarith
      have hcol_le : ∀ l : ι, ∑ k : ι, (B k l) ^ 2 ≤ S := fun l ↦ by
        have hswap : S = ∑ l' : ι, ∑ k : ι, (B k l') ^ 2 := Finset.sum_comm
        rw [hswap]
        exact Finset.single_le_sum
          (fun l' _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (B k l')) (Finset.mem_univ l)
      have habs_le : |(Bᴴ * B) i j| ≤ S := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
        have htri : |∑ k : ι, Bᵀ i k * B k j| ≤ ∑ k : ι, |B k i * B k j| := by
          simpa only [Matrix.transpose_apply] using Finset.abs_sum_le_sum_abs _ Finset.univ
        have h2 : 2 * ∑ k : ι, |B k i * B k j| ≤
            ∑ k : ι, (B k i) ^ 2 + ∑ k : ι, (B k j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|B k i| - |B k j|), sq_abs (B k i), sq_abs (B k j)]
        linarith [hcol_le i, hcol_le j]
      exact abs_le.mp (habs_le.trans hS_le)
    exact isCompact_Icc.matrix.of_isClosed_subset hclosed hsub
  · rw [not_nonempty_iff] at hι
    exact isCompact_Icc (a := (0 : ℝ)) (b := 0) |>.matrix.of_isClosed_subset hclosed
      fun _ _ i ↦ IsEmpty.elim hι i

end CompactGramSpectrahedron

end GramSpectrahedron

/-! ### 2. The dual SOS cone and associated bilinear forms -/

section DualConeAndBilinForm

/-- The dual cone `Σ_{σ, 2d}^*` of linear functionals on `homogeneousSubmodule σ ℝ (2 * d)` that are
nonnegative on `homogeneousSOSCone σ d`. -/
noncomputable def dualSOSCone (σ : Type*) (d : ℕ) :
    PointedCone ℝ (Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))) :=
  PointedCone.dual (Module.Dual.eval ℝ (homogeneousSubmodule σ ℝ (2 * d)))
    (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d)))

/-- Definitional carrier formula for `dualSOSCone`. -/
theorem dualSOSCone_def (σ : Type*) (d : ℕ) :
    (dualSOSCone σ d : Set (Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d)))) =
      {ℓ | ∀ f ∈ homogeneousSOSCone σ d, 0 ≤ ℓ f} := rfl

@[simp, grind =]
theorem mem_dualSOSCone_iff {σ : Type*} {d : ℕ}
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} :
    ℓ ∈ dualSOSCone σ d ↔ ∀ f ∈ homogeneousSOSCone σ d, 0 ≤ ℓ f := Iff.rfl

/-- The symmetric bilinear form `Q_ℓ : H_{σ, d} × H_{σ, d} → ℝ` associated to a linear functional
`ℓ` on `homogeneousSubmodule σ ℝ (2 * d)`, given by `Q_ℓ(p, q) = ℓ(p * q)`. -/
noncomputable def sosDualBilinForm {σ : Type*} {d : ℕ}
    (ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))) :
    LinearMap.BilinForm ℝ (homogeneousSubmodule σ ℝ d) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ ℓ ⟨(p : MvPolynomial σ ℝ) * (q : MvPolynomial σ ℝ),
      mul_mem_homogeneousSubmodule_two_mul p q⟩)
    (fun p₁ p₂ q ↦ by rw [← ℓ.map_add]; exact congrArg ℓ (Subtype.ext (by simp [add_mul])))
    (fun c p q ↦ by rw [← ℓ.map_smul]; exact congrArg ℓ (Subtype.ext (by simp)))
    (fun p q₁ q₂ ↦ by rw [← ℓ.map_add]; exact congrArg ℓ (Subtype.ext (by simp [mul_add])))
    (fun c p q ↦ by rw [← ℓ.map_smul]; exact congrArg ℓ (Subtype.ext (by simp)))

/-- Definitional evaluation formula for `sosDualBilinForm`. -/
theorem sosDualBilinForm_def {σ : Type*} {d : ℕ}
    (ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d)))
    (p q : homogeneousSubmodule σ ℝ d) :
    sosDualBilinForm ℓ p q =
      ℓ ⟨(p : MvPolynomial σ ℝ) * (q : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul p q⟩ := rfl

@[simp, grind =]
theorem sosDualBilinForm_apply {σ : Type*} {d : ℕ}
    (ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d)))
    (p q : homogeneousSubmodule σ ℝ d) :
    sosDualBilinForm ℓ p q =
      ℓ ⟨(p : MvPolynomial σ ℝ) * (q : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul p q⟩ := rfl

/-- The bilinear form `sosDualBilinForm ℓ` is symmetric for every linear functional `ℓ`. -/
theorem isSymm_sosDualBilinForm {σ : Type*} {d : ℕ}
    (ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))) :
    (sosDualBilinForm ℓ).IsSymm :=
  ⟨fun p q ↦ by
    simp only [sosDualBilinForm_apply]
    exact congrArg ℓ (Subtype.ext (mul_comm _ _))⟩

/-- A linear functional `ℓ` belongs to `dualSOSCone σ d` if and only if its associated bilinear
form `sosDualBilinForm ℓ` is positive semidefinite. -/
theorem mem_dualSOSCone_iff_isPosSemidef {σ : Type*} {d : ℕ}
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} :
    ℓ ∈ dualSOSCone σ d ↔ (sosDualBilinForm ℓ).IsPosSemidef := by
  rw [LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ (isSymm_sosDualBilinForm ℓ),
    mem_dualSOSCone_iff]
  refine ⟨fun hℓ p ↦ ?_, fun hpsd f hf ↦ ?_⟩
  · rw [sosDualBilinForm_apply]
    exact hℓ _ (IsSumSq.mul_self _)
  · obtain ⟨k, p, hsum⟩ := mem_homogeneousSOSCone_iff_exists_homogeneous_sum_sq.mp hf
    have hf_eq : f = ∑ i : Fin k, ⟨(p i : MvPolynomial σ ℝ) * (p i : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul (p i) (p i)⟩ := by
      apply Subtype.ext
      rw [hsum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ sq _
    rw [hf_eq, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa only [sosDualBilinForm_apply] using hpsd (p i)

/-- Relative to any finite basis `b` of `homogeneousSubmodule σ ℝ d`, `ℓ ∈ dualSOSCone σ d` if and
only if `LinearMap.BilinForm.toMatrix b (sosDualBilinForm ℓ)` is positive semidefinite. -/
theorem mem_dualSOSCone_iff_posSemidef_toMatrix {σ ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} :
    ℓ ∈ dualSOSCone σ d ↔
      (LinearMap.BilinForm.toMatrix b (sosDualBilinForm ℓ)).PosSemidef := by
  rw [mem_dualSOSCone_iff_isPosSemidef,
    LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ (isSymm_sosDualBilinForm ℓ),
    Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (LinearMap.BilinForm.toMatrix b (sosDualBilinForm ℓ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr <|
      (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr (isSymm_sosDualBilinForm ℓ)
  refine ⟨fun h ↦ ⟨hHerm, fun x ↦ ?_⟩, fun ⟨_, h⟩ p ↦ ?_⟩
  · rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact h (b.equivFun.symm x)
  · have hx := h (b.equivFun p)
    rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec,
      LinearEquiv.symm_apply_apply] at hx
    exact hx

/-- Every polynomial `f` in the topological boundary (`frontier`) of `homogeneousSOSCone σ d` (in
finitely many variables) admits a nonzero supporting functional `ℓ ∈ dualSOSCone σ d` with
`ℓ f = 0`. -/
theorem exists_mem_dualSOSCone_ne_zero_of_mem_frontier {σ : Type*} [Finite σ] {d : ℕ}
    {f : homogeneousSubmodule σ ℝ (2 * d)}
    (hf : f ∈ frontier (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d)))) :
    ∃ ℓ ∈ dualSOSCone σ d, ℓ ≠ 0 ∧ ℓ f = 0 := by
  let C : Set (homogeneousSubmodule σ ℝ (2 * d)) := homogeneousSOSCone σ d
  have hC_conv : Convex ℝ C := fun _ hx _ hy _ _ ha hb _ ↦
    (homogeneousSOSCone σ d).add_mem
      ((homogeneousSOSCone σ d).smul_mem ha hx)
      ((homogeneousSOSCone σ d).smul_mem hb hy)
  obtain ⟨hf_cl, hf_nint⟩ := hf
  obtain ⟨L, hL⟩ :=
    geometric_hahn_banach_point_open hC_conv.interior isOpen_interior hf_nint
  obtain ⟨g₀, hg₀⟩ := interior_homogeneousSOSCone_nonempty σ d
  have hL_ne : L.toLinearMap ≠ 0 := by
    intro h0
    have heq : L f = L g₀ := by
      change L.toLinearMap f = L.toLinearMap g₀
      rw [h0]; rfl
    exact (hL g₀ hg₀).ne heq
  have hadd_int : ∀ g ∈ C, ∀ t : ℝ, 0 < t → g + t • g₀ ∈ interior C := by
    intro g hg t ht
    obtain ⟨U, hUC, hU_open, hg₀U⟩ := mem_interior.mp hg₀
    let W : Set (homogeneousSubmodule σ ℝ (2 * d)) := (fun x ↦ t⁻¹ • (x - g)) ⁻¹' U
    have hW_open : IsOpen W := hU_open.preimage (by fun_prop)
    have hmemW : g + t • g₀ ∈ W := by
      change t⁻¹ • (g + t • g₀ - g) ∈ U
      rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
      exact hg₀U
    have hWC : W ⊆ C := by
      intro x hx
      have hx_eq : x = g + t • (t⁻¹ • (x - g)) := by
        rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
      rw [hx_eq]
      exact (homogeneousSOSCone σ d).add_mem hg
        ((homogeneousSOSCone σ d).smul_mem ht.le (hUC hx))
    exact mem_interior.mpr ⟨W, hWC, hW_open, hmemW⟩
  have hL_nonneg : ∀ g ∈ C, 0 ≤ L g := by
    intro g hg
    by_contra hneg
    push Not at hneg
    let R : ℝ := (|L f - L g₀| + 1) / (-L g)
    have hR_pos : 0 < R := div_pos (by positivity) (neg_pos.mpr hneg)
    have hRg : R • g ∈ C := (homogeneousSOSCone σ d).smul_mem hR_pos.le hg
    have hlt := hL (R • g + (1 : ℝ) • g₀) (hadd_int (R • g) hRg 1 one_pos)
    rw [one_smul, map_add, map_smul, smul_eq_mul] at hlt
    have hprod : R * (-L g) = |L f - L g₀| + 1 := div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
    have habs : L g₀ - L f ≤ |L f - L g₀| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hLf_nonpos : L f ≤ 0 := by
    have hg₀_nonneg : 0 ≤ L g₀ := hL_nonneg g₀ (interior_subset hg₀)
    by_contra hpos
    push Not at hpos
    by_cases hg₀0 : L g₀ = 0
    · linarith [hL g₀ hg₀]
    · have hg₀_pos : 0 < L g₀ := lt_of_le_of_ne hg₀_nonneg (Ne.symm hg₀0)
      let t : ℝ := L f / (2 * L g₀)
      have ht_pos : 0 < t := div_pos hpos (by positivity)
      have hlt := hL (0 + t • g₀) (hadd_int 0 (homogeneousSOSCone σ d).zero_mem t ht_pos)
      rw [zero_add, map_smul, smul_eq_mul] at hlt
      have hprod : t * (2 * L g₀) = L f := div_mul_cancel₀ _ (by positivity)
      linarith
  have hLf_nonneg : 0 ≤ L f := by
    have hcl : IsClosed {x : homogeneousSubmodule σ ℝ (2 * d) | 0 ≤ L x} :=
      isClosed_le continuous_const L.continuous
    exact closure_minimal (fun g hg ↦ hL_nonneg g hg) hcl hf_cl
  exact ⟨L.toLinearMap, hL_nonneg, hL_ne, le_antisymm hLf_nonpos hLf_nonneg⟩

/-- Converse boundary criterion: if `f ∈ homogeneousSOSCone σ d` is annihilated by a nonzero dual
functional `ℓ ∈ dualSOSCone σ d`, then `f` lies in the topological boundary (`frontier`) of
`homogeneousSOSCone σ d`. -/
theorem mem_frontier_homogeneousSOSCone_of_mem_dualSOSCone {σ : Type*} {d : ℕ}
    {f : homogeneousSubmodule σ ℝ (2 * d)} (hf : f ∈ homogeneousSOSCone σ d)
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} (hℓ : ℓ ∈ dualSOSCone σ d)
    (hℓ_ne : ℓ ≠ 0) (hℓf : ℓ f = 0) :
    f ∈ frontier (homogeneousSOSCone σ d : Set (homogeneousSubmodule σ ℝ (2 * d))) := by
  refine ⟨subset_closure hf, fun hf_int ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! hall
    exact hℓ_ne (LinearMap.ext hall)
  obtain ⟨w, hw⟩ : ∃ w, ℓ w < 0 := by
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨v, hlt⟩
    · exact ⟨-v, by rw [map_neg]; linarith⟩
  let γ : ℝ → homogeneousSubmodule σ ℝ (2 * d) := fun t ↦ f + t • w
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen (γ ⁻¹' interior (homogeneousSOSCone σ d : Set _)) :=
    isOpen_interior.preimage hγ_cont
  have h0 : (0 : ℝ) ∈ γ ⁻¹' interior (homogeneousSOSCone σ d : Set _) := by
    simpa [γ] using hf_int
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_mem : γ δ ∈ (homogeneousSOSCone σ d : Set _) :=
    interior_subset <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact half_lt_self hr_pos
  have hnonneg := mem_dualSOSCone_iff.mp hℓ (γ δ) hδ_mem
  have hval : ℓ (γ δ) = δ * ℓ w := by
    simp [γ, map_add, map_smul, hℓf]
  nlinarith

/-- If `ℓ ∈ dualSOSCone σ d` vanishes at `f` and `(f : MvPolynomial σ ℝ) = ∑ i ∈ s, p i ^ 2`, then
the quadratic value `Q_ℓ(p i, p i)` vanishes on every summand `p i`. -/
theorem sosDualBilinForm_self_eq_zero_of_sum_sq_eq {σ α : Type*} {d : ℕ}
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} (hℓ : ℓ ∈ dualSOSCone σ d)
    {f : homogeneousSubmodule σ ℝ (2 * d)} (hℓf : ℓ f = 0)
    {s : Finset α} {p : α → MvPolynomial σ ℝ} (hsum : (f : MvPolynomial σ ℝ) = ∑ i ∈ s, p i ^ 2)
    {i : α} (hi : i ∈ s) :
    sosDualBilinForm ℓ
      ⟨p i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hi)⟩
      ⟨p i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hi)⟩ = 0 := by
  have hpsd := (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _
    (isSymm_sosDualBilinForm ℓ)).mp (mem_dualSOSCone_iff_isPosSemidef.mp hℓ)
  let pHom : ∀ j ∈ s, homogeneousSubmodule σ ℝ d :=
    fun j hj ↦ ⟨p j, (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hj)⟩
  have hf_eq : f = ∑ j ∈ s.attach,
      ⟨(pHom j.1 j.2 : MvPolynomial σ ℝ) * (pHom j.1 j.2 : MvPolynomial σ ℝ),
        mul_mem_homogeneousSubmodule_two_mul (pHom j.1 j.2) (pHom j.1 j.2)⟩ := by
    apply Subtype.ext
    rw [hsum, Submodule.coe_sum, ← Finset.sum_attach s (fun j ↦ p j ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ sq (p j.1)
  have hsum0 : ∑ j ∈ s.attach, sosDualBilinForm ℓ (pHom j.1 j.2) (pHom j.1 j.2) = 0 := by
    rw [← hℓf, hf_eq, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (sosDualBilinForm_apply ℓ _ _).symm
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpsd (pHom j.1 j.2)).mp hsum0
    ⟨i, hi⟩ (Finset.mem_attach s ⟨i, hi⟩)

/-- If `ℓ ∈ dualSOSCone σ d` vanishes at `f` and `(f : MvPolynomial σ ℝ) = ∑ i ∈ s, p i ^ 2`, then
`sosDualBilinForm ℓ` annihilates every SOS summand `p i` against all `q ∈ H_{σ, d}`. -/
theorem sosDualBilinForm_eq_zero_of_sum_sq_eq {σ α : Type*} {d : ℕ}
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} (hℓ : ℓ ∈ dualSOSCone σ d)
    {f : homogeneousSubmodule σ ℝ (2 * d)} (hℓf : ℓ f = 0)
    {s : Finset α} {p : α → MvPolynomial σ ℝ} (hsum : (f : MvPolynomial σ ℝ) = ∑ i ∈ s, p i ^ 2)
    {i : α} (hi : i ∈ s) (q : homogeneousSubmodule σ ℝ d) :
    sosDualBilinForm ℓ
      ⟨p i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hi)⟩
      q = 0 := by
  have hpsd := (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _
    (isSymm_sosDualBilinForm ℓ)).mp (mem_dualSOSCone_iff_isPosSemidef.mp hℓ)
  have hself := sosDualBilinForm_self_eq_zero_of_sum_sq_eq hℓ hℓf hsum hi
  have hcs := (sosDualBilinForm ℓ).apply_sq_le_of_symm hpsd ⟨(isSymm_sosDualBilinForm ℓ).eq⟩
    ⟨p i, (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hi)⟩ q
  rw [hself, zero_mul] at hcs
  exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- Coordinate kernel form of `sosDualBilinForm_eq_zero_of_sum_sq_eq`: if `ℓ ∈ dualSOSCone σ d`
vanishes at `f` and `(f : MvPolynomial σ ℝ) = ∑ i ∈ s, p i ^ 2`, then the coordinate vector
`b.repr ⟨p i, _⟩` lies in the matrix kernel of `toMatrix b (sosDualBilinForm ℓ)`. -/
theorem toMatrix_sosDualBilinForm_mulVec_eq_zero_of_sum_sq_eq {σ α ι : Type*}
    [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} (hℓ : ℓ ∈ dualSOSCone σ d)
    {f : homogeneousSubmodule σ ℝ (2 * d)} (hℓf : ℓ f = 0)
    {s : Finset α} {p : α → MvPolynomial σ ℝ} (hsum : (f : MvPolynomial σ ℝ) = ∑ i ∈ s, p i ^ 2)
    {i : α} (hi : i ∈ s) :
    (LinearMap.BilinForm.toMatrix b (sosDualBilinForm ℓ)).mulVec
      (b.repr ⟨p i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hi)⟩) = 0 := by
  let x : homogeneousSubmodule σ ℝ d :=
    ⟨p i, (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_of_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum hi)⟩
  ext j
  have happ := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b
    (sosDualBilinForm ℓ) (b j) x
  have hrepr_bj : (b.repr (b j) : ι → ℝ) = Pi.single j 1 := by
    ext k
    rw [Module.Basis.repr_self]
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hrepr_bj, single_dotProduct, one_mul] at happ
  rw [← happ, (isSymm_sosDualBilinForm ℓ).eq (b j) x]
  exact sosDualBilinForm_eq_zero_of_sum_sq_eq hℓ hℓf hsum hi (b j)

/-- `Fin`-indexed specialization of `sosDualBilinForm_eq_zero_of_sum_sq_eq`. -/
theorem sosDualBilinForm_eq_zero_of_fin_sum_sq_eq {σ : Type*} {d k : ℕ}
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} (hℓ : ℓ ∈ dualSOSCone σ d)
    {f : homogeneousSubmodule σ ℝ (2 * d)} (hℓf : ℓ f = 0)
    {p : Fin k → MvPolynomial σ ℝ} (hsum : (f : MvPolynomial σ ℝ) = ∑ i, p i ^ 2)
    (i : Fin k) (q : homogeneousSubmodule σ ℝ d) :
    sosDualBilinForm ℓ
      ⟨p i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_fin_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum i)⟩
      q = 0 :=
  sosDualBilinForm_eq_zero_of_sum_sq_eq hℓ hℓf hsum (Finset.mem_univ i) q

/-- `Fin`-indexed specialization of `toMatrix_sosDualBilinForm_mulVec_eq_zero_of_sum_sq_eq`. -/
theorem toMatrix_sosDualBilinForm_mulVec_eq_zero_of_fin_sum_sq_eq {σ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d k : ℕ}
    (b : Module.Basis ι ℝ (homogeneousSubmodule σ ℝ d))
    {ℓ : Module.Dual ℝ (homogeneousSubmodule σ ℝ (2 * d))} (hℓ : ℓ ∈ dualSOSCone σ d)
    {f : homogeneousSubmodule σ ℝ (2 * d)} (hℓf : ℓ f = 0)
    {p : Fin k → MvPolynomial σ ℝ} (hsum : (f : MvPolynomial σ ℝ) = ∑ i, p i ^ 2)
    (i : Fin k) :
    (LinearMap.BilinForm.toMatrix b (sosDualBilinForm ℓ)).mulVec
      (b.repr ⟨p i, (mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_of_fin_sum_sq_eq ((mem_homogeneousSubmodule _ _).mp f.2) hsum i)⟩) = 0 :=
  toMatrix_sosDualBilinForm_mulVec_eq_zero_of_sum_sq_eq b hℓ hℓf hsum (Finset.mem_univ i)

end DualConeAndBilinForm

end Papers.arxiv_2306_05959

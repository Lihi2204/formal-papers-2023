module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2301_12965.Objectives

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Quadratic Projection Subproblem and Surrogate Bounds

Formalization of the singular-value norm bounds, surrogate quadratic expansion, positive
definiteness of `Γ_η`, closed-form alternating updates, alternating minimization sequence
`\eqref{equ:21}`, threshold `\mathfrak{b}_0`, and slice norm bounds in Section 2.2 of Zhai, Chen,
and Sun, *Quadratic Matrix Factorization with Applications to Manifold Learning*
(`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `vecL2Norm_mulVec_le_singularValue_one`, `singularValue_one_le_of_vecL2Norm_mulVec_le`,
  `singularValue_mul_vecL2Norm_le_mulVec`: spectral singular-value bounds `σ_1(M)` and `σ_d(A)`.
* `surrogateObj_eq_quad_tau`, `gammaMat_eq_half_transpose_mul_add`, `gammaMat_quadForm_ge`,
  `posDef_gammaMat`, `isUnit_gammaMat`, `minSingularValue_gammaMat_ge`: quadratic surrogate
  expansion `\eqref{equ:25}`–`\eqref{equ:26}`, representation `\eqref{equ:34}`, and SPD lower
  bound `σ_min(Γ_η) ≥ σ_d(A)^2 / 2`.
* `altMinUpdate`, `surrogateObj_sub_altMinUpdate`, `altMinUpdate_isUniqueMin_left`,
  `altMinUpdate_isUniqueMin_right`, `existsUnique_altMinSeq`: closed-form coordinate minimizers
  and existence and uniqueness of the alternating minimization sequence `\eqref{equ:21}`.
* `sliceBoundThreshold`, `quadBound_iff_le_sliceBoundThreshold`,
  `singularValue_slice_le_sqrt_frobNormSq`, `singularValue_slice_le_rowL2Norm`,
  `tensorSliceMaxSV_le_sqrt_frobNormSq`: threshold `\mathfrak{b}_0` and the slice norm chain
  `σ_1(B_k) ≤ ‖B_k‖_F ≤ ‖Q_{k·}‖_2`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:2.2}` (`\eqref{equ:21}`,
  `\eqref{equ:25}`, `\eqref{equ:26}`, `\eqref{equ:34}`, `\eqref{equ:34b}`, threshold
  `\mathfrak{b}_0`, and slice bound via `\eqref{BQ}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Filter Matrix
open scoped InnerProductSpace Topology

/-! ### 1. Basic Euclidean & Singular Value Helpers -/

private lemma vecL2NormSq_sub {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2NormSq (u - v) = vecL2NormSq u - 2 * (u ⬝ᵥ v) + vecL2NormSq v := by
  simp only [vecL2NormSq_eq_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_comm v u]
  ring

private lemma abs_dotProduct_le_vecL2Norm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ vecL2Norm u * vecL2Norm v := by
  have h := abs_real_inner_le_norm
    (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm v u,
    ← vecL2Norm_eq_euclidean_norm] using h

private lemma vecL2Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma vecL2Norm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2Norm (u - v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm]
  exact norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma le_vecL2Norm_sub_add {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2Norm u - vecL2Norm v ≤ vecL2Norm (u + v) := by
  rw [vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm]
  have h := norm_add_le (WithLp.toLp 2 (u + v)) (WithLp.toLp 2 (-v))
  have heq : (WithLp.toLp 2 (u + v) + WithLp.toLp 2 (-v) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 u := by ext i; simp
  rw [heq] at h
  have hneg : ‖(WithLp.toLp 2 (-v) : EuclideanSpace ℝ ι)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
    rw [← vecL2Norm_eq_euclidean_norm, ← vecL2Norm_eq_euclidean_norm, vecL2Norm_neg]
  linarith

private lemma vecL2Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    vecL2Norm (c • u) = |c| * vecL2Norm u := by
  rw [vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm]
  exact norm_smul c (WithLp.toLp 2 u)

private lemma vecL1Norm_le_sqrt_card_mul_vecL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL1Norm v ≤ Real.sqrt (Fintype.card ι) * vecL2Norm v := by
  rw [vecL1Norm_def, vecL2Norm_def, vecL2NormSq_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

private lemma abs_apply_le_vecL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecL2Norm v := by
  rw [vecL2Norm_def, vecL2NormSq_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

private lemma vecL2Norm_sum_le {ι κ : Type*} [Fintype κ] (f : ι → κ → ℝ) (s : Finset ι) :
    vecL2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecL2Norm (f i) := by
  rw [vecL2Norm_eq_euclidean_norm]
  have h : (WithLp.toLp 2 (∑ i ∈ s, f i) : EuclideanSpace ℝ κ) =
      ∑ i ∈ s, (WithLp.toLp 2 (f i) : EuclideanSpace ℝ κ) := by
    ext k; simp [Finset.sum_apply]
  rw [h]
  refine (norm_sum_le s _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ (vecL2Norm_eq_euclidean_norm (f i)).symm

private lemma vecL2NormSq_sum_elim {d : ℕ} (u v : Fin d → ℝ) :
    vecL2NormSq (Sum.elim u v) = vecL2NormSq u + vecL2NormSq v := by
  simp [vecL2NormSq_def, Fintype.sum_sum_type]

private lemma matrix_rowL2L1Norm_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : M.rowL2L1Norm = ∑ i : ι, vecL2Norm (M i) := by
  simp only [Matrix.rowL2L1Norm_def, Matrix.rowL2Norm_def, vecL2Norm_def, vecL2NormSq_def]

/-- Singular value norm upper bound `‖M *ᵥ u‖_2 ≤ σ_1(M) * ‖u‖_2`. -/
theorem vecL2Norm_mulVec_le_singularValue_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (u : κ → ℝ) :
    vecL2Norm (M *ᵥ u) ≤ singularValue M 1 * vecL2Norm u := by
  let L := Matrix.toEuclideanLin M
  let x : EuclideanSpace ℝ κ := WithLp.toLp 2 u
  have hx : x ∈ L.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi; exfalso; exact hi (Nat.zero_le _)
  have h := L.norm_apply_le_singularValues_mul_norm (n := 0) hx
  change ‖L x‖ ≤ L.singularValues 0 * ‖x‖ at h
  have hLx : ‖L x‖ = vecL2Norm (M *ᵥ u) := by
    rw [vecL2Norm_eq_euclidean_norm]; rfl
  have hxnorm : ‖x‖ = vecL2Norm u := (vecL2Norm_eq_euclidean_norm u).symm
  rw [hLx, hxnorm, ← singularValue_def M 1] at h
  exact h

/-- Characterization of `σ_1(M) ≤ K` from `∀ u, ‖M u‖_2 ≤ K ‖u‖_2`. -/
theorem singularValue_one_le_of_vecL2Norm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {M : Matrix ι κ ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u : κ → ℝ, vecL2Norm (M *ᵥ u) ≤ K * vecL2Norm u) :
    singularValue M 1 ≤ K := by
  rw [singularValue_def, Nat.sub_self]
  refine (Matrix.toEuclideanLin M).singularValues_le_of_norm_apply_le hK (fun x ↦ ?_) 0
  have h' := h x.ofLp
  have hLx : ‖Matrix.toEuclideanLin M x‖ = vecL2Norm (M *ᵥ x.ofLp) := by
    rw [vecL2Norm_eq_euclidean_norm]; rfl
  have hxnorm : ‖x‖ = vecL2Norm x.ofLp := (vecL2Norm_eq_euclidean_norm x.ofLp).symm
  rw [hLx, hxnorm]
  exact h'

/-- Lower singular-value bound: if `0 < σ_d(A)`, then `σ_d(A) * ‖u‖_2 ≤ ‖A u‖_2` for all `u`. -/
theorem singularValue_mul_vecL2Norm_le_mulVec {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (hσ : 0 < singularValue A d) (u : Fin d → ℝ) :
    singularValue A d * vecL2Norm u ≤ vecL2Norm (A *ᵥ u) := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) ≤ 0 - 1 := by simp
    have hz : singularValue A 0 = 0 := by
      rw [singularValue_def]
      exact (Matrix.toEuclideanLin A).singularValues_of_finrank_le hfin
    linarith
  let L := Matrix.toEuclideanLin A
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  have hx : x ∈ L.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ d - 1} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exfalso
    have hi_le : (i : ℕ) ≤ d - 1 := by
      have : (i : ℕ) < d := by simpa [finrank_euclideanSpace_fin] using i.isLt
      omega
    exact hi hi_le
  have h := L.singularValues_mul_norm_le_norm_apply (n := d - 1) hx
  change L.singularValues (d - 1) * ‖x‖ ≤ ‖L x‖ at h
  have hLx : ‖L x‖ = vecL2Norm (A *ᵥ u) := by
    rw [vecL2Norm_eq_euclidean_norm]; rfl
  have hxnorm : ‖x‖ = vecL2Norm u := (vecL2Norm_eq_euclidean_norm u).symm
  rw [hLx, hxnorm, ← singularValue_def A d] at h
  exact h

private lemma posDef_and_minSingularValue_ge_of_quadForm_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hMsymm : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ u : ι → ℝ, c * vecL2NormSq u ≤ u ⬝ᵥ (M *ᵥ u)) :
    M.PosDef ∧ c ≤ minSingularValue M := by
  have hH : M.IsHermitian := by simpa only [isHermitian_iff_isSymm] using hMsymm
  have hpd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    have hpos : 0 < vecL2NormSq x := by
      rw [← not_le]
      intro hle
      exact hx ((vecL2NormSq_eq_zero_iff x).mp (le_antisymm hle (vecL2NormSq_nonneg x)))
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hc hpos) (hquad x)
  refine ⟨hpd, ?_⟩
  rw [minSingularValue_def, min_self]
  let L := Matrix.toEuclideanLin M
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let b := L.rightSingularBasis
  have hc_le : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)), c ≤ ‖L (b i)‖ := by
    intro i
    let u : ι → ℝ := (b i).ofLp
    have hu1 : vecL2NormSq u = 1 := by
      rw [vecL2NormSq_eq_euclidean_norm_sq]
      change ‖(b i : EuclideanSpace ℝ ι)‖ ^ 2 = 1
      rw [b.norm_eq_one i, one_pow]
    have hqu := hquad u
    rw [hu1, mul_one] at hqu
    have hinner : u ⬝ᵥ (M *ᵥ u) = ⟪b i, L (b i)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hinner] at hqu
    have hcs : ⟪b i, L (b i)⟫_ℝ ≤ ‖b i‖ * ‖L (b i)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    rw [b.norm_eq_one i, one_mul] at hcs
    exact hqu.trans hcs
  have hidx : Fintype.card ι - 1 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [hfin]; exact Nat.sub_lt Fintype.card_pos one_pos
  have hlast := hc_le ⟨Fintype.card ι - 1, hidx⟩
  rwa [L.norm_apply_rightSingularBasis] at hlast

/-! ### 2. Surrogate Quadratic Expansion, `gammaMat` SPD, and Alternating Minimization -/

/-- Quadratic expansion `\eqref{equ:25}`–`\eqref{equ:26}` of `surrogateObj x c A B tau eta` in
`tau`. -/
theorem surrogateObj_eq_quad_tau {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau eta : Fin d → ℝ) :
    surrogateObj x c A B tau eta =
      (1 / 2 : ℝ) * (tau ⬝ᵥ (gammaMat A B eta *ᵥ tau)) - zetaVec x c A B eta ⬝ᵥ tau +
        (1 / 2 : ℝ) * vecL2NormSq (x - c) +
        (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ eta) := by
  have h1 : x - c - A *ᵥ tau - tensorEval B tau eta =
      (x - c) - (A + tensorAction B eta) *ᵥ tau := by
    rw [Matrix.add_mulVec, tensorAction_mulVec]
    ext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have h2 : x - c - A *ᵥ eta - tensorEval B tau eta =
      (x - c - A *ᵥ eta) - tensorAction B eta *ᵥ tau := by
    rw [tensorAction_mulVec]
  rw [surrogateObj_def, h1, h2]
  have hd1 : vecL2NormSq ((A + tensorAction B eta) *ᵥ tau) =
      tau ⬝ᵥ (((A + tensorAction B eta)ᵀ * (A + tensorAction B eta)) *ᵥ tau) := by
    rw [vecL2NormSq_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have hd2 : vecL2NormSq (tensorAction B eta *ᵥ tau) =
      tau ⬝ᵥ (((tensorAction B eta)ᵀ * tensorAction B eta) *ᵥ tau) := by
    rw [vecL2NormSq_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have hc1 : (x - c) ⬝ᵥ ((A + tensorAction B eta) *ᵥ tau) =
      ((A + tensorAction B eta)ᵀ *ᵥ (x - c)) ⬝ᵥ tau := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hc2 : (x - c - A *ᵥ eta) ⬝ᵥ (tensorAction B eta *ᵥ tau) =
      ((tensorAction B eta)ᵀ *ᵥ (x - c - A *ᵥ eta)) ⬝ᵥ tau := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [vecL2NormSq_sub (x - c), vecL2NormSq_sub (x - c - A *ᵥ eta), hd1, hd2, hc1, hc2,
    gammaMat_def, zetaVec_def, Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- Identity `\eqref{equ:34}` expressing `Γ_η` as `(1 / 2) Aᵀ A + Sᵀ S`. -/
theorem gammaMat_eq_half_transpose_mul_add {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ) :
    gammaMat A B eta =
      (1 / 2 : ℝ) • (Aᵀ * A) +
        ((1 / Real.sqrt 2 : ℝ) • A + Real.sqrt 2 • tensorAction B eta)ᵀ *
          ((1 / Real.sqrt 2 : ℝ) • A + Real.sqrt 2 • tensorAction B eta) := by
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1s2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, hs2]
  have hcross : (1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 = 1 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
  ext i j
  simp only [gammaMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcalc : A k i * A k j + A k i * tensorAction B eta k j +
      tensorAction B eta k i * A k j + 2 * (tensorAction B eta k i * tensorAction B eta k j) =
      (1 / 2 : ℝ) * (A k i * A k j) +
        ((1 / Real.sqrt 2 : ℝ) * A k i + Real.sqrt 2 * tensorAction B eta k i) *
          ((1 / Real.sqrt 2 : ℝ) * A k j + Real.sqrt 2 * tensorAction B eta k j) := by
    linear_combination -(A k i * A k j) * h1s2 -
      (A k i * tensorAction B eta k j + tensorAction B eta k i * A k j) * hcross -
      (tensorAction B eta k i * tensorAction B eta k j) * hs2
  linear_combination hcalc

/-- Quadratic form lower bound `uᵀ Γ_η u ≥ (σ_d(A)^2 / 2) ‖u‖_2^2`. -/
theorem gammaMat_quadForm_ge {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ)
    (hσ : 0 < singularValue A d) (u : Fin d → ℝ) :
    (singularValue A d ^ 2 / 2) * vecL2NormSq u ≤ u ⬝ᵥ (gammaMat A B eta *ᵥ u) := by
  have hq : u ⬝ᵥ (gammaMat A B eta *ᵥ u) =
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ u) +
        vecL2NormSq (((1 / Real.sqrt 2 : ℝ) • A + Real.sqrt 2 • tensorAction B eta) *ᵥ u) := by
    rw [gammaMat_eq_half_transpose_mul_add, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose, ← vecL2NormSq_eq_dotProduct, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, Matrix.vecMul_transpose, ← vecL2NormSq_eq_dotProduct]
    rfl
  have hAu := singularValue_mul_vecL2Norm_le_mulVec A hσ u
  have hsq : (singularValue A d * vecL2Norm u) ^ 2 ≤ vecL2Norm (A *ᵥ u) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hσ.le (vecL2Norm_nonneg u)) hAu 2
  rw [mul_pow, sq_vecL2Norm, sq_vecL2Norm] at hsq
  have hnn := vecL2NormSq_nonneg
    (((1 / Real.sqrt 2 : ℝ) • A + Real.sqrt 2 • tensorAction B eta) *ᵥ u)
  rw [hq]
  nlinarith

private lemma pos_of_singularValue_pos {D d : ℕ} {A : Matrix (Fin D) (Fin d) ℝ}
    (hσ : 0 < singularValue A d) : 0 < d := by
  by_contra hd0
  have hd_eq : d = 0 := by omega
  subst hd_eq
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) ≤ 0 - 1 := by simp
  have hz : singularValue A 0 = 0 := by
    rw [singularValue_def]
    exact (Matrix.toEuclideanLin A).singularValues_of_finrank_le hfin
  linarith

/-- Positive definiteness of `Γ_η` when `0 < σ_d(A)`. -/
theorem posDef_gammaMat {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ)
    (hσ : 0 < singularValue A d) : (gammaMat A B eta).PosDef := by
  have : Nonempty (Fin d) := ⟨⟨0, pos_of_singularValue_pos hσ⟩⟩
  exact (posDef_and_minSingularValue_ge_of_quadForm_ge (isSymm_gammaMat A B eta)
    (by positivity) (gammaMat_quadForm_ge A B eta hσ)).1

/-- Invertibility of `Γ_η` when `0 < σ_d(A)`. -/
theorem isUnit_gammaMat {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ)
    (hσ : 0 < singularValue A d) : IsUnit (gammaMat A B eta) :=
  (posDef_gammaMat A B eta hσ).isUnit

/-- Minimum singular value lower bound `σ_d(A)^2 / 2 ≤ σ_min(Γ_η)`. -/
theorem minSingularValue_gammaMat_ge {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (eta : Fin d → ℝ)
    (hσ : 0 < singularValue A d) :
    singularValue A d ^ 2 / 2 ≤ minSingularValue (gammaMat A B eta) := by
  have : Nonempty (Fin d) := ⟨⟨0, pos_of_singularValue_pos hσ⟩⟩
  exact (posDef_and_minSingularValue_ge_of_quadForm_ge (isSymm_gammaMat A B eta)
    (by positivity) (gammaMat_quadForm_ge A B eta hσ)).2

/-- Closed-form alternating minimization update `Γ_v⁻¹ ζ_v`. -/
def altMinUpdate {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  (gammaMat A B v)⁻¹ *ᵥ zetaVec x c A B v

/-- Definitional expansion of `altMinUpdate`. -/
theorem altMinUpdate_def {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    altMinUpdate x c A B v = (gammaMat A B v)⁻¹ *ᵥ zetaVec x c A B v := by rfl

private lemma gammaMat_mulVec_altMinUpdate {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (hσ : 0 < singularValue A d) (v : Fin d → ℝ) :
    gammaMat A B v *ᵥ altMinUpdate x c A B v = zetaVec x c A B v := by
  rw [altMinUpdate_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gammaMat A B v hσ)),
    Matrix.one_mulVec]

/-- Exact completion-of-the-square identity for the surrogate subproblem. -/
theorem surrogateObj_sub_altMinUpdate {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (hσ : 0 < singularValue A d)
    (u eta : Fin d → ℝ) :
    surrogateObj x c A B u eta - surrogateObj x c A B (altMinUpdate x c A B eta) eta =
      (1 / 2 : ℝ) * ((u - altMinUpdate x c A B eta) ⬝ᵥ
        (gammaMat A B eta *ᵥ (u - altMinUpdate x c A B eta))) := by
  let t := altMinUpdate x c A B eta
  have ht : gammaMat A B eta *ᵥ t = zetaVec x c A B eta :=
    gammaMat_mulVec_altMinUpdate x c A B hσ eta
  have hsym : u ⬝ᵥ (gammaMat A B eta *ᵥ t) = t ⬝ᵥ (gammaMat A B eta *ᵥ u) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_gammaMat A B eta).eq,
      dotProduct_comm]
  rw [surrogateObj_eq_quad_tau, surrogateObj_eq_quad_tau, ← ht, Matrix.mulVec_sub,
    dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym,
    dotProduct_comm (gammaMat A B eta *ᵥ t) u, dotProduct_comm (gammaMat A B eta *ᵥ t) t]
  change (1 / 2 : ℝ) * (u ⬝ᵥ (gammaMat A B eta *ᵥ u)) - u ⬝ᵥ (gammaMat A B eta *ᵥ t) +
      (1 / 2 : ℝ) * vecL2NormSq (x - c) + (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ eta) -
      ((1 / 2 : ℝ) * (t ⬝ᵥ (gammaMat A B eta *ᵥ t)) - t ⬝ᵥ (gammaMat A B eta *ᵥ t) +
        (1 / 2 : ℝ) * vecL2NormSq (x - c) + (1 / 2 : ℝ) * vecL2NormSq (x - c - A *ᵥ eta)) =
      (1 / 2 : ℝ) * (u ⬝ᵥ (gammaMat A B eta *ᵥ u) - t ⬝ᵥ (gammaMat A B eta *ᵥ u) -
        (t ⬝ᵥ (gammaMat A B eta *ᵥ u) - t ⬝ᵥ (gammaMat A B eta *ᵥ t)))
  linarith [hsym]

/-- `altMinUpdate x c A B eta` is the unique global minimizer of `u ↦ g(u, eta)`. -/
theorem altMinUpdate_isUniqueMin_left {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (hσ : 0 < singularValue A d)
    (u eta : Fin d → ℝ) :
    surrogateObj x c A B (altMinUpdate x c A B eta) eta ≤ surrogateObj x c A B u eta ∧
      (surrogateObj x c A B u eta ≤ surrogateObj x c A B (altMinUpdate x c A B eta) eta →
        u = altMinUpdate x c A B eta) := by
  have hdiff := surrogateObj_sub_altMinUpdate x c A B hσ u eta
  have hquad := gammaMat_quadForm_ge A B eta hσ (u - altMinUpdate x c A B eta)
  have hnn : 0 ≤ vecL2NormSq (u - altMinUpdate x c A B eta) := vecL2NormSq_nonneg _
  constructor
  · have h0 : 0 ≤ (u - altMinUpdate x c A B eta) ⬝ᵥ
        (gammaMat A B eta *ᵥ (u - altMinUpdate x c A B eta)) :=
      le_trans (mul_nonneg (by positivity) hnn) hquad
    linarith
  · intro hle
    have hle0 : (singularValue A d ^ 2 / 4) * vecL2NormSq (u - altMinUpdate x c A B eta) ≤ 0 := by
      linarith
    have hc : 0 < singularValue A d ^ 2 / 4 := by positivity
    have h0 : vecL2NormSq (u - altMinUpdate x c A B eta) = 0 :=
      le_antisymm (le_of_mul_le_mul_left (by simpa using hle0) hc) hnn
    exact sub_eq_zero.mp ((vecL2NormSq_eq_zero_iff _).mp h0)

/-- By symmetry (`IsSymTensor B`), `altMinUpdate x c A B tau` is the unique global minimizer of
`v ↦ g(tau, v)`. -/
theorem altMinUpdate_isUniqueMin_right {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) (tau v : Fin d → ℝ) :
    surrogateObj x c A B tau (altMinUpdate x c A B tau) ≤ surrogateObj x c A B tau v ∧
      (surrogateObj x c A B tau v ≤ surrogateObj x c A B tau (altMinUpdate x c A B tau) →
        v = altMinUpdate x c A B tau) := by
  have h := altMinUpdate_isUniqueMin_left x c A B hσ v tau
  rw [surrogateObj_symm x c A hB tau (altMinUpdate x c A B tau),
    surrogateObj_symm x c A hB tau v]
  exact h

private noncomputable def altMinSeqPair {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (0, 0)
  | s + 1 =>
    let prev := altMinSeqPair x c A B s
    let tNext := altMinUpdate x c A B prev.2
    (tNext, altMinUpdate x c A B tNext)

/-- Existence, uniqueness, and recursive characterization of the alternating minimization sequence
`\eqref{equ:21}` when `IsSymTensor B` and `0 < σ_d(A)`. -/
theorem existsUnique_altMinSeq {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) :
    ∃! p : (ℕ → Fin d → ℝ) × (ℕ → Fin d → ℝ), IsAltMinSeq x c A B p.1 p.2 := by
  let seq := altMinSeqPair x c A B
  let tau0 : ℕ → Fin d → ℝ := fun s ↦ (seq s).1
  let eta0 : ℕ → Fin d → ℝ := fun s ↦ (seq s).2
  refine ⟨(tau0, eta0), ?_, ?_⟩
  · change IsAltMinSeq x c A B tau0 eta0
    rw [isAltMinSeq_iff]
    refine ⟨rfl, rfl, fun s ↦ ⟨fun u ↦ ?_, fun v ↦ ?_⟩⟩
    · exact (altMinUpdate_isUniqueMin_left x c A B hσ u (seq s).2).1
    · exact (altMinUpdate_isUniqueMin_right x c A hB hσ (seq (s + 1)).1 v).1
  · rintro ⟨tau, eta⟩ hseq
    change IsAltMinSeq x c A B tau eta at hseq
    rw [isAltMinSeq_iff] at hseq
    rcases hseq with ⟨ht0, he0, hstep⟩
    suffices h : ∀ s, (tau s, eta s) = seq s by
      ext1 <;> funext s
      · exact congrArg Prod.fst (h s)
      · exact congrArg Prod.snd (h s)
    intro s
    induction s with
    | zero => exact Prod.ext ht0 he0
    | succ s ih =>
      have hes : eta s = (seq s).2 := congrArg Prod.snd ih
      have ht_eq : tau (s + 1) = altMinUpdate x c A B (seq s).2 := by
        have hmin := (hstep s).1 (altMinUpdate x c A B (seq s).2)
        rw [hes] at hmin
        exact (altMinUpdate_isUniqueMin_left x c A B hσ (tau (s + 1)) (seq s).2).2 hmin
      have he_eq : eta (s + 1) = altMinUpdate x c A B (altMinUpdate x c A B (seq s).2) := by
        have hmin := (hstep s).2 (altMinUpdate x c A B (tau (s + 1)))
        have h2 := (altMinUpdate_isUniqueMin_right x c A hB hσ (tau (s + 1)) (eta (s + 1))).2 hmin
        rw [h2, ht_eq]
      exact Prod.ext ht_eq he_eq

/-! ### 3. Threshold `\mathfrak{b}_0` and Slice Norm Chain -/

/-- Quadratic bound threshold `\mathfrak{b}_0` solving
`(2 ‖x - c‖_1 + 4 α ‖A‖_{2,1}) b + 3 D α^2 b^2 = σ_d(A)^2 / 4` when `0 < D` and `0 < α`. -/
def sliceBoundThreshold {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (alpha : ℝ) : ℝ :=
  if (D : ℝ) * alpha ^ 2 = 0 then
    if 2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm = 0 then 0
    else (singularValue A d ^ 2 / 4) / (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm)
  else
    (-(vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) +
      Real.sqrt ((vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) ^ 2 +
        3 * (D : ℝ) * alpha ^ 2 * (singularValue A d ^ 2 / 4))) /
      (3 * (D : ℝ) * alpha ^ 2)

/-- Definitional expansion of `sliceBoundThreshold` when `0 < D` and `0 < α`. -/
theorem sliceBoundThreshold_eq_of_pos {D d : ℕ} (hD : 0 < D) (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {alpha : ℝ} (halpha : 0 < alpha) :
    sliceBoundThreshold x c A alpha =
      (-(vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) +
        Real.sqrt ((vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) ^ 2 +
          3 * (D : ℝ) * alpha ^ 2 * (singularValue A d ^ 2 / 4))) /
        (3 * (D : ℝ) * alpha ^ 2) := by
  have hne : (D : ℝ) * alpha ^ 2 ≠ 0 := by positivity
  simp [sliceBoundThreshold, hne]

/-- Nonnegativity of `sliceBoundThreshold`. -/
theorem sliceBoundThreshold_nonneg {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {alpha : ℝ} (halpha : 0 ≤ alpha) : 0 ≤ sliceBoundThreshold x c A alpha := by
  rw [sliceBoundThreshold]
  split_ifs with h0 h1
  · exact le_rfl
  · exact div_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by norm_num) (vecL1Norm_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) halpha) (Matrix.rowL2L1Norm_nonneg _)))
  · have hp : 0 ≤ vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm :=
      add_nonneg (vecL1Norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) halpha) (Matrix.rowL2L1Norm_nonneg _))
    have hD : 0 ≤ 3 * (D : ℝ) * alpha ^ 2 := by positivity
    have hsq : vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm ≤
        Real.sqrt ((vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) ^ 2 +
          3 * (D : ℝ) * alpha ^ 2 * (singularValue A d ^ 2 / 4)) := by
      calc vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm
          = Real.sqrt ((vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) ^ 2) :=
            (Real.sqrt_sq hp).symm
        _ ≤ Real.sqrt ((vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm) ^ 2 +
              3 * (D : ℝ) * alpha ^ 2 * (singularValue A d ^ 2 / 4)) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (singularValue A d)])
    exact div_nonneg (by linarith) hD

/-- Equivalence between the quadratic slice-norm condition `\eqref{equ:34b}` and `b ≤ b₀`. -/
theorem quadBound_iff_le_sliceBoundThreshold {D d : ℕ} (hD : 0 < D) (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {alpha b : ℝ} (halpha : 0 < alpha) (hb : 0 ≤ b) :
    (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * b +
        3 * (D : ℝ) * alpha ^ 2 * b ^ 2 ≤ singularValue A d ^ 2 / 4 ↔
      b ≤ sliceBoundThreshold x c A alpha := by
  rw [sliceBoundThreshold_eq_of_pos hD x c A halpha]
  let P : ℝ := vecL1Norm (x - c) + 2 * alpha * A.rowL2L1Norm
  let K : ℝ := 3 * (D : ℝ) * alpha ^ 2
  let S : ℝ := singularValue A d ^ 2 / 4
  let R : ℝ := Real.sqrt (P ^ 2 + K * S)
  have hK : 0 < K := by positivity
  have hP : 0 ≤ P :=
    add_nonneg (vecL1Norm_nonneg _) (mul_nonneg (by positivity) (Matrix.rowL2L1Norm_nonneg _))
  have hS : 0 ≤ S := by positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = P ^ 2 + K * S := Real.sq_sqrt (by positivity)
  have hPR : P ≤ R := by
    calc P = Real.sqrt (P ^ 2) := (Real.sqrt_sq hP).symm
      _ ≤ R := Real.sqrt_le_sqrt (by nlinarith)
  have h2P : 2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm = 2 * P := by
    dsimp [P]; ring
  rw [h2P]
  change 2 * P * b + K * b ^ 2 ≤ S ↔ b ≤ (-P + R) / K
  rw [le_div_iff₀ hK]
  have hfact : K * (2 * P * b + K * b ^ 2 - S) = (K * b + P - R) * (K * b + P + R) := by
    nlinarith [hR2]
  have hpos_sum : 0 ≤ K * b + P + R := by nlinarith
  constructor
  · intro hle
    have hmul_le : (K * b + P - R) * (K * b + P + R) ≤ 0 := by
      have hK_le : K * (2 * P * b + K * b ^ 2 - S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith)
      linarith [hfact]
    by_cases hsum0 : K * b + P + R = 0
    · have : R = 0 := by nlinarith
      have : K * b = 0 := by nlinarith
      linarith
    · have hlt : 0 < K * b + P + R := lt_of_le_of_ne hpos_sum (Ne.symm hsum0)
      have : K * b + P - R ≤ 0 := nonpos_of_mul_nonpos_left hmul_le hlt
      linarith
  · intro hle
    have h1 : K * b + P - R ≤ 0 := by linarith
    have h2 : (K * b + P - R) * (K * b + P + R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hpos_sum
    have h3 : K * (2 * P * b + K * b ^ 2 - S) ≤ 0 := by linarith [hfact]
    nlinarith [nonpos_of_mul_nonpos_right h3 hK]

/-- Slice spectral-Frobenius bound `σ_1(B_k) ≤ ‖B_k‖_F`. -/
theorem singularValue_slice_le_sqrt_frobNormSq {d : ℕ} (Bk : Matrix (Fin d) (Fin d) ℝ) :
    singularValue Bk 1 ≤ Real.sqrt (frobNormSq Bk) := by
  refine singularValue_one_le_of_vecL2Norm_mulVec_le (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq : vecL2NormSq (Bk *ᵥ u) ≤ frobNormSq Bk * vecL2NormSq u := by
    rw [vecL2NormSq_def, frobNormSq_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (Bk i) u
    simpa [mulVec, dotProduct, vecL2NormSq_def] using hcs
  have h2 : vecL2Norm (Bk *ᵥ u) ^ 2 ≤ (Real.sqrt (frobNormSq Bk) * vecL2Norm u) ^ 2 := by
    rw [sq_vecL2Norm, mul_pow, Real.sq_sqrt (frobNormSq_nonneg Bk), sq_vecL2Norm]
    exact hsq
  exact (sq_le_sq₀ (vecL2Norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp
    h2

/-- Slice norm chain `σ_1(B_k) ≤ ‖B_k‖_F ≤ ‖Q_{k·}‖_2` (`manuscript.tex` L1192). -/
theorem singularValue_slice_le_rowL2Norm {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ) (k : Fin D) :
    singularValue (quadMatToTensor Q k) 1 ≤ Real.sqrt (frobNormSq (quadMatToTensor Q k)) ∧
      Real.sqrt (frobNormSq (quadMatToTensor Q k)) ≤ Q.rowL2Norm k := by
  refine ⟨singularValue_slice_le_sqrt_frobNormSq (quadMatToTensor Q k), ?_⟩
  rw [← Real.sqrt_sq (Q.rowL2Norm_nonneg k)]
  exact Real.sqrt_le_sqrt (frobNormSq_slice_le_rowL2Norm_sq Q k)

/-- Global bound `max_k σ_1(B_k) ≤ ‖Q‖_F` showing `b` is small whenever `‖Q‖_F` is small. -/
theorem tensorSliceMaxSV_le_sqrt_frobNormSq {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ) :
    tensorSliceMaxSV (quadMatToTensor Q) ≤ Real.sqrt (frobNormSq Q) := by
  rw [tensorSliceMaxSV_def]
  split_ifs with hD
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk := singularValue_slice_le_rowL2Norm Q k
    have hQ : Q.rowL2Norm k ≤ Real.sqrt (frobNormSq Q) := by
      rw [← Real.sqrt_sq (Q.rowL2Norm_nonneg k)]
      refine Real.sqrt_le_sqrt ?_
      rw [Matrix.rowL2Norm_sq, frobNormSq_def]
      exact Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ k)
    exact hk.1.trans (hk.2.trans hQ)
  · exact Real.sqrt_nonneg _

end Papers.arxiv_2301_12965

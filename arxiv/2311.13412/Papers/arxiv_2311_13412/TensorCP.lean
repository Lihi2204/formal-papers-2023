module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiushi Bu, Hua Liang, Xinyu Zhang, Jiahui
   Zou, "Improving tensor regression by optimal model averaging", arXiv:2311.13412 (v1),
   https://arxiv.org/abs/2311.13412v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tensor Vectorization, Kruskal Operator, and Local Factor Lipschitz Geometry

Formalizes Section 2.1, the zero-padding construction of Section 2.3, the stacked factor vector
$\boldsymbol{\beta}_{\mathcal{B}} = \mathrm{vec}([\mathbf{B}_1, \dots, \mathbf{B}_D])$ of
Section 3, the gradient calculus of $\theta(\mathbf{F}) = \langle \llbracket \mathbf{F}
\rrbracket, \mathcal{X} \rangle$, and the Section 2.3 multilinearity counterexample for Bu,
Liang, Zhang, and Zou (2023), *Improving tensor regression by optimal model averaging*
(`arXiv:2311.13412v1`).

## Main declarations

* `vecEuclideanEquiv`, `norm_vecEuclideanEquiv_eq_frobeniusNorm`: isometric identification of
  column-major tensor vectorization $\mathrm{vec}(\mathcal{B})$ with Euclidean $\ell_2$ space.
* `kruskalTensor`, `isCPDecomp_kruskalTensor`, `cpRank_kruskalTensor_le`,
  `exists_kruskalTensor_of_isCPDecomp`: the $R$-term Kruskal operator
  $\llbracket \mathbf{B}_1, \dots, \mathbf{B}_D \rrbracket$ on `Matrix` factor families and its
  bridge to `Matrix.IsCPDecomp` and `Matrix.cpRank`.
* `zeroPadFactors`, `kruskalTensor_zeroPadFactors`: invariance of the Kruskal operator under
  zero-padding lower-rank factor matrices to the maximal candidate rank $r_S$.
* `factorVecEquiv`, `thetaGrad`, `hasFDerivAt_frobeniusInner_kruskalTensor`,
  `norm_thetaGrad_le`, `frobeniusNorm_kruskalTensor_sub_le`: stacked factor parameter space
  $\boldsymbol{\beta}_{\mathcal{B}}$, exact Fréchet derivative of
  $\langle \llbracket \cdot \rrbracket, \mathcal{X} \rangle$ via `Matrix.modeContract`, and the
  local Lipschitz bound linking factor convergence to tensor convergence (Remark 1).
* `kruskal_not_linear_in_factors`: explicit counterexample on $D = 2$ showing the Kruskal operator
  does not commute with convex combinations of factor matrices (Section 2.3 erratum).

## Source correspondence

* Section 2.1 (`Notation and preliminaries`): `vecEuclideanEquiv`, `kruskalTensor`,
  `Matrix.dotProduct_colMajorVecEquiv_eq_frobeniusInner`, `isCPDecomp_kruskalTensor`.
* Section 2.3 (`Model averaging estimation`, eq. on line 103 & line 107): `zeroPadFactors`,
  `kruskalTensor_zeroPadFactors`, `kruskal_not_linear_in_factors`.
* Section 3 (line 145, Remark 1, Condition 2): `factorVecEquiv`, `thetaGrad`,
  `hasFDerivAt_frobeniusInner_kruskalTensor`, `norm_thetaGrad_le`,
  `frobeniusNorm_kruskalTensor_sub_le`.

## Formalization Notes

* Section 2.3 (line 107 of `Tensor_OMA_HL.tex`) writes
  $\sum_{s=1}^S w_s \llbracket \widehat{\mathbf{B}}_{(s),1}, \dots,
  \widehat{\mathbf{B}}_{(s),D} \rrbracket = \llbracket \widehat{\mathbf{B}}_1(\mathbf{w}),
  \dots, \widehat{\mathbf{B}}_D(\mathbf{w}) \rrbracket$, which fails for $D \ge 2$ because the
  Kruskal operator is $D$-multilinear rather than linear (`kruskal_not_linear_in_factors`). All
  downstream equations and Theorems 1–3 use the linear combination
  $\widehat{\mathcal{B}}(\mathbf{w}) = \sum_{s=1}^S w_s \widehat{\mathcal{B}}_{(s)}$.
* Condition 2 (`\label{condition2}`, line 172 of `Tensor_OMA_HL.tex`) takes $\sup_{\mathbf{B} \in
  \mathbb{B}}$ over the ambient tensor space $\mathbb{B}$, whereas restricting only the Kruskal
  product `kruskalTensor B = 0` leaves `‖thetaGrad X B‖` unbounded
  (`kruskal_zero_unbounded_thetaGrad`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2311_13412

/-! ### 1. Column-Major Vectorization and Euclidean Norm -/

section Vectorization

/-- Linear isometry equivalence sending a `D`-way real coordinate tensor to its column-major
vectorization equipped with the Euclidean `ℓ₂` norm (`EuclideanSpace ℝ (Fin (∏ d, p d))`). -/
def vecEuclideanEquiv {D : ℕ} (p : Fin D → ℕ) :
    (((d : Fin D) → Fin (p d)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (∏ d, p d)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (∏ d, p d) → ℝ)).symm.toLinearMap.comp
    (Matrix.colMajorVecEquiv ℝ p).toLinearMap

/-- Definitional expansion of `vecEuclideanEquiv`. -/
theorem vecEuclideanEquiv_def {D : ℕ} (p : Fin D → ℕ) :
    vecEuclideanEquiv p =
      (WithLp.linearEquiv 2 ℝ (Fin (∏ d, p d) → ℝ)).symm.toLinearMap.comp
        (Matrix.colMajorVecEquiv ℝ p).toLinearMap := rfl

/-- Coordinate evaluation of `vecEuclideanEquiv p A`. -/
@[simp]
theorem ofLp_vecEuclideanEquiv {D : ℕ} (p : Fin D → ℕ)
    (A : ((d : Fin D) → Fin (p d)) → ℝ) (q : Fin (∏ d, p d)) :
    (vecEuclideanEquiv p A).ofLp q = Matrix.colMajorVecEquiv ℝ p A q := rfl

/-- The Euclidean `ℓ₂` norm of `vec(A)` equals `Matrix.frobeniusNorm A`. -/
@[simp]
theorem norm_vecEuclideanEquiv_eq_frobeniusNorm {D : ℕ} (p : Fin D → ℕ)
    (A : ((d : Fin D) → Fin (p d)) → ℝ) :
    ‖vecEuclideanEquiv p A‖ = Matrix.frobeniusNorm A := by
  have hsq : ‖vecEuclideanEquiv p A‖ ^ 2 = Matrix.frobeniusNorm A ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Matrix.sq_frobeniusNorm,
      ← Matrix.dotProduct_colMajorVecEquiv_eq_frobeniusInner p A A, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobeniusNorm_nonneg A)).mp hsq

/-- Euclidean inner product of `vec(A)` and `vec(B)` equals `Matrix.frobeniusInner A B`. -/
@[simp]
theorem inner_vecEuclideanEquiv {D : ℕ} (p : Fin D → ℕ)
    (A B : ((d : Fin D) → Fin (p d)) → ℝ) :
    ⟪vecEuclideanEquiv p A, vecEuclideanEquiv p B⟫_ℝ = Matrix.frobeniusInner A B := by
  rw [PiLp.inner_apply, ← Matrix.dotProduct_colMajorVecEquiv_eq_frobeniusInner p A B, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [mul_comm]

end Vectorization

/-! ### 2. The Kruskal Operator and Zero-Padding -/

section Kruskal

/-- The $R$-term Kruskal operator $\llbracket \mathbf{B}_1, \dots, \mathbf{B}_D \rrbracket$,
sending a mode-indexed family of `p d × R` factor matrices to the sum of rank-one outer products
of their corresponding columns. -/
def kruskalTensor {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    ((d : Fin D) → Fin (p d)) → ℝ :=
  ∑ r : Fin R, Matrix.outerProd (fun d i ↦ B d i r)

/-- Definitional expansion of `kruskalTensor`. -/
theorem kruskalTensor_def {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    kruskalTensor B = ∑ r : Fin R, Matrix.outerProd (fun d i ↦ B d i r) := rfl

/-- Coordinate evaluation of `kruskalTensor B` at multi-index `idx`. -/
@[simp]
theorem kruskalTensor_apply {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) (idx : (d : Fin D) → Fin (p d)) :
    kruskalTensor B idx = ∑ r : Fin R, ∏ d : Fin D, B d (idx d) r := by
  simp [kruskalTensor_def, Matrix.outerProd_apply]

/-- Every `kruskalTensor B` of `R` columns admits a CP decomposition of length `R`. -/
theorem isCPDecomp_kruskalTensor {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    Matrix.IsCPDecomp (kruskalTensor B) R :=
  ⟨fun _ ↦ 1, fun r d i ↦ B d i r, by simp [kruskalTensor_def]⟩

/-- The CP rank of `kruskalTensor B` is at most `R`. -/
theorem cpRank_kruskalTensor_le {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    Matrix.cpRank (kruskalTensor B) ≤ R :=
  Matrix.cpRank_le_of_isCPDecomp (isCPDecomp_kruskalTensor B)

/-- When `0 < D`, every tensor `A` of CP rank at most `R` is realized by `kruskalTensor B` for
some factor family `B`. -/
theorem exists_kruskalTensor_of_cpRank_le {D R : ℕ} (hD : 0 < D) {p : Fin D → ℕ}
    {A : ((d : Fin D) → Fin (p d)) → ℝ} (hA : Matrix.cpRank A ≤ R) :
    ∃ B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ, kruskalTensor B = A := by
  have hcp := Matrix.cpRank_le_iff.mp hA
  obtain ⟨u, hu⟩ := (Matrix.isCPDecomp_iff_unweighted hD).mp hcp
  refine ⟨fun d ↦ Matrix.of (fun i r ↦ u r d i), ?_⟩
  ext idx
  simpa [kruskalTensor_apply, Matrix.outerProd_apply] using (congr_fun hu idx).symm

/-- Zero-padding the columns of an `r`-column factor family to `R` columns (`r ≤ R`), matching
Section 2.3 of the paper. -/
def zeroPadFactors {D r R : ℕ} {p : Fin D → ℕ} (_hle : r ≤ R)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin r) ℝ) :
    (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ :=
  fun d ↦ Matrix.of fun i t ↦ if ht : t.1 < r then B d i ⟨t.1, ht⟩ else 0

/-- Definitional expansion of `zeroPadFactors`. -/
theorem zeroPadFactors_def {D r R : ℕ} {p : Fin D → ℕ} (hle : r ≤ R)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin r) ℝ) :
    zeroPadFactors hle B =
      fun d ↦ Matrix.of fun i t ↦ if ht : t.1 < r then B d i ⟨t.1, ht⟩ else 0 := rfl

/-- Entrywise evaluation of `zeroPadFactors`. -/
@[simp]
theorem zeroPadFactors_apply {D r R : ℕ} {p : Fin D → ℕ} (hle : r ≤ R)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin r) ℝ) (d : Fin D) (i : Fin (p d)) (t : Fin R) :
    zeroPadFactors hle B d i t = if ht : t.1 < r then B d i ⟨t.1, ht⟩ else 0 := rfl

/-- Zero-padding beyond rank `r` preserves the Kruskal tensor when `0 < D`. -/
theorem kruskalTensor_zeroPadFactors {D r R : ℕ} (hD : 0 < D) {p : Fin D → ℕ} (hle : r ≤ R)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin r) ℝ) :
    kruskalTensor (zeroPadFactors hle B) = kruskalTensor B := by
  ext idx
  simp only [kruskalTensor_apply, zeroPadFactors_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hle hab]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun d _ ↦ ?_
    simp [t.isLt]
  · intro t _ hnot
    have hge : ¬ t.1 < r := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    let d₀ : Fin D := ⟨0, hD⟩
    exact Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hge])

end Kruskal

/-! ### 3. Stacked Factor Space, Fréchet Gradient, and Local Lipschitz Bound -/

section FactorCalculus

/-- Linear equivalence identifying the `D` factor matrices `(B₁, …, B_D)` with the stacked
Euclidean parameter vector $\boldsymbol{\beta}_{\mathcal{B}}$ of size $R \sum_{d=1}^D p_d$. -/
def factorVecEquiv {D R : ℕ} (p : Fin D → ℕ) :
    ((d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R) where
  toFun B := (WithLp.linearEquiv 2 ℝ (((d : Fin D) × Fin (p d) × Fin R) → ℝ)).symm
    fun x ↦ B x.1 x.2.1 x.2.2
  invFun v d := Matrix.of fun i r ↦ v.ofLp ⟨d, i, r⟩
  map_add' B₁ B₂ := by ext x; simp
  map_smul' c B := by ext x; simp
  left_inv B := by ext d i r; simp
  right_inv v := by ext x; simp

/-- Definitional expansion of `factorVecEquiv`. -/
theorem factorVecEquiv_def {D R : ℕ} (p : Fin D → ℕ)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    factorVecEquiv p B =
      (WithLp.linearEquiv 2 ℝ (((d : Fin D) × Fin (p d) × Fin R) → ℝ)).symm
        fun x ↦ B x.1 x.2.1 x.2.2 := rfl

/-- Coordinate evaluation of `factorVecEquiv p B`. -/
@[simp]
theorem ofLp_factorVecEquiv {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) (d : Fin D) (i : Fin (p d)) (r : Fin R) :
    (factorVecEquiv p B).ofLp ⟨d, i, r⟩ = B d i r := rfl

/-- Inverse coordinate evaluation of `(factorVecEquiv p).symm v`. -/
@[simp]
theorem factorVecEquiv_symm_apply {D R : ℕ} {p : Fin D → ℕ}
    (v : EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R))
    (d : Fin D) (i : Fin (p d)) (r : Fin R) :
    ((factorVecEquiv p).symm v) d i r = v.ofLp ⟨d, i, r⟩ := rfl

private lemma col_norm_le_factorVecEquiv {D R : ℕ} {p : Fin D → ℕ}
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) (d : Fin D) (r : Fin R) :
    Real.sqrt ((fun i ↦ B d i r) ⬝ᵥ (fun i ↦ B d i r)) ≤ ‖factorVecEquiv p B‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, dotProduct]
  have hle_mode : ∑ i : Fin (p d), B d i r * B d i r ≤
      ∑ i : Fin (p d), ∑ s : Fin R, ‖(factorVecEquiv p B).ofLp ⟨d, i, s⟩‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsingle := Finset.single_le_sum
      (f := fun s : Fin R ↦ ‖(factorVecEquiv p B).ofLp ⟨d, i, s⟩‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    simpa [Real.norm_eq_abs, sq] using hsingle
  refine hle_mode.trans ?_
  rw [← Fintype.sum_prod_type']
  exact Finset.single_le_sum
    (f := fun k : Fin D ↦ ∑ x : Fin (p k) × Fin R, ‖(factorVecEquiv p B).ofLp ⟨k, x⟩‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)

private lemma outerProd_sub_telescope {D : ℕ} {p : Fin D → ℕ}
    (u v : (d : Fin D) → Fin (p d) → ℝ) :
    Matrix.outerProd u - Matrix.outerProd v =
      ∑ k : Fin D, Matrix.outerProd
        (Function.update (fun d ↦ if d < k then v d else u d) k (u k - v k)) := by
  induction D with
  | zero =>
    ext θ; simp [Matrix.outerProd_apply]
  | succ D ih =>
    let u' : (d : Fin D) → Fin (p d.castSucc) → ℝ := fun d ↦ u d.castSucc
    let v' : (d : Fin D) → Fin (p d.castSucc) → ℝ := fun d ↦ v d.castSucc
    have ih' := ih u' v'
    ext θ
    have hθ_split : Matrix.outerProd u θ - Matrix.outerProd v θ =
        (Matrix.outerProd u' (fun d ↦ θ d.castSucc) -
            Matrix.outerProd v' (fun d ↦ θ d.castSucc)) * u (Fin.last D) (θ (Fin.last D)) +
          Matrix.outerProd v' (fun d ↦ θ d.castSucc) *
            (u (Fin.last D) (θ (Fin.last D)) - v (Fin.last D) (θ (Fin.last D))) := by
      simp only [Matrix.outerProd_apply, Fin.prod_univ_castSucc, u', v']
      ring
    have hih_eval := congr_fun ih' (fun d ↦ θ d.castSucc)
    simp only [Pi.sub_apply, Finset.sum_apply] at hih_eval
    rw [hih_eval] at hθ_split
    simp only [Finset.sum_mul] at hθ_split
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [Fin.sum_univ_castSucc, hθ_split]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.outerProd_apply, Fin.prod_univ_castSucc]
      have hlast_ne : Fin.last D ≠ k.castSucc := fun heq ↦ by
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castSucc] at hval
        have := k.isLt; omega
      have hlast_not_lt : ¬ Fin.last D < k.castSucc := by
        rw [Fin.lt_def]; simp [Fin.val_last, Fin.val_castSucc]
      simp only [Function.update_of_ne hlast_ne, hlast_not_lt, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      by_cases hlt : d < k
      · have hlt' : d.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        have hne' : d.castSucc ≠ k.castSucc := ne_of_lt hlt'
        simp [hlt, hlt', Function.update_of_ne (ne_of_lt hlt), Function.update_of_ne hne', u', v']
      · by_cases heq : d = k
        · subst heq; simp [u', v']
        · have heq' : d.castSucc ≠ k.castSucc := fun h ↦ heq (Fin.castSucc_injective _ h)
          have hlt' : ¬ d.castSucc < k.castSucc := fun h ↦ hlt (Fin.castSucc_lt_castSucc_iff.mp h)
          simp [hlt, hlt', Function.update_of_ne heq, Function.update_of_ne heq', u', v']
    · simp only [Matrix.outerProd_apply, Fin.prod_univ_castSucc, Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      have hlt : d.castSucc < Fin.last D := Fin.castSucc_lt_last d
      simp [hlt, v']

private lemma prod_le_pow_card_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have haC := hfC a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul haC
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfC i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans haC)

private lemma frobeniusNorm_outerProd_sub_le {D : ℕ} {p : Fin D → ℕ}
    {u v : (d : Fin D) → Fin (p d) → ℝ} {M : ℝ}
    (hu : ∀ d, Real.sqrt (u d ⬝ᵥ u d) ≤ M) (hv : ∀ d, Real.sqrt (v d ⬝ᵥ v d) ≤ M) :
    Matrix.frobeniusNorm (Matrix.outerProd u - Matrix.outerProd v) ≤
      M ^ (D - 1) * ∑ k : Fin D, Real.sqrt ((u k - v k) ⬝ᵥ (u k - v k)) := by
  rw [outerProd_sub_telescope]
  have htri : ∀ (s : Finset (Fin D))
      (T : Fin D → ((d : Fin D) → Fin (p d)) → ℝ),
      Matrix.frobeniusNorm (∑ k ∈ s, T k) ≤ ∑ k ∈ s, Matrix.frobeniusNorm (T k) := by
    classical
    intro s T
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.frobeniusNorm_add_le _ _).trans (add_le_add_right ih _)
  refine (htri Finset.univ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Matrix.frobeniusNorm_outerProd]
  let wFam : (d : Fin D) → Fin (p d) → ℝ :=
    Function.update (fun d ↦ if d < k then v d else u d) k (u k - v k)
  have hsplit : (∏ d : Fin D, Real.sqrt (wFam d ⬝ᵥ wFam d)) =
      Real.sqrt ((u k - v k) ⬝ᵥ (u k - v k)) *
        ∏ d ∈ Finset.univ.erase k, Real.sqrt (wFam d ⬝ᵥ wFam d) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp [wFam]
  rw [hsplit, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hcard : (Finset.univ.erase k : Finset (Fin D)).card = D - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  rw [← hcard]
  refine prod_le_pow_card_of_nonneg (Finset.univ.erase k)
    (fun d ↦ Real.sqrt (wFam d ⬝ᵥ wFam d)) M (fun _ _ ↦ Real.sqrt_nonneg _) fun d hd ↦ ?_
  have hne : d ≠ k := (Finset.mem_erase.mp hd).1
  by_cases hlt : d < k
  · simp [wFam, Function.update_of_ne hne, hlt, hv d]
  · simp [wFam, Function.update_of_ne hne, hlt, hu d]

/-- **Local Lipschitz continuity of the Kruskal operator**: for any two factor families `B₁, B₂`
whose stacked factor norms satisfy `‖β(B₁)‖ ≤ M` and `‖β(B₂)‖ ≤ M`,
`‖kruskalTensor B₁ - kruskalTensor B₂‖_F ≤ D * √R * M ^ (D - 1) * ‖β(B₁) - β(B₂)‖`. -/
theorem frobeniusNorm_kruskalTensor_sub_le {D R : ℕ} {p : Fin D → ℕ}
    (B₁ B₂ : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) {M : ℝ}
    (hB₁ : ‖factorVecEquiv p B₁‖ ≤ M) (hB₂ : ‖factorVecEquiv p B₂‖ ≤ M) :
    Matrix.frobeniusNorm (kruskalTensor B₁ - kruskalTensor B₂) ≤
      (D : ℝ) * Real.sqrt R * M ^ (D - 1) * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖ := by
  have htri : ∀ (s : Finset (Fin R))
      (T : Fin R → ((d : Fin D) → Fin (p d)) → ℝ),
      Matrix.frobeniusNorm (∑ r ∈ s, T r) ≤ ∑ r ∈ s, Matrix.frobeniusNorm (T r) := by
    classical
    intro s T
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.frobeniusNorm_add_le _ _).trans (add_le_add_right ih _)
  have hsub_eq : kruskalTensor B₁ - kruskalTensor B₂ =
      ∑ r : Fin R, (Matrix.outerProd (fun d i ↦ B₁ d i r) -
        Matrix.outerProd (fun d i ↦ B₂ d i r)) := by
    ext idx; simp [kruskalTensor_def, Finset.sum_sub_distrib]
  rw [hsub_eq]
  have h1 : Matrix.frobeniusNorm (∑ r : Fin R,
      (Matrix.outerProd (fun d i ↦ B₁ d i r) - Matrix.outerProd (fun d i ↦ B₂ d i r))) ≤
      ∑ r : Fin R, M ^ (D - 1) * ∑ k : Fin D,
        Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r)) := by
    refine (htri Finset.univ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have h := frobeniusNorm_outerProd_sub_le
      (u := fun d i ↦ B₁ d i r) (v := fun d i ↦ B₂ d i r)
      (fun d ↦ (col_norm_le_factorVecEquiv B₁ d r).trans hB₁)
      (fun d ↦ (col_norm_le_factorVecEquiv B₂ d r).trans hB₂)
    simpa [Pi.sub_def] using h
  have hM : 0 ≤ M := (norm_nonneg _).trans hB₁
  have hsum_swap :
      (∑ r : Fin R, M ^ (D - 1) * ∑ k : Fin D,
          Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r))) =
        M ^ (D - 1) * ∑ k : Fin D, ∑ r : Fin R,
          Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hcs_mode : ∀ k : Fin D,
      (∑ r : Fin R,
          Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r))) ≤
        Real.sqrt R * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖ := fun k ↦ by
    have hsq_le :
        (∑ r : Fin R,
            Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ
              (fun i ↦ B₁ k i r - B₂ k i r))) ^ 2 ≤
          (Real.sqrt R * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R))
        (fun _ ↦ (1 : ℝ))
        (fun r ↦ Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsum_sq :
          (∑ r : Fin R,
              Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ
                (fun i ↦ B₁ k i r - B₂ k i r)) ^ 2) ≤
            ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖ ^ 2 := by
        have hr_eq : ∀ r : Fin R,
            Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r)) ^ 2 =
              ∑ i : Fin (p k), (B₁ k i r - B₂ k i r) ^ 2 := fun r ↦ by
          rw [dotProduct, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
          exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
        simp_rw [hr_eq]
        rw [Finset.sum_comm, ← map_sub, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
        have hk_le :
            (∑ i : Fin (p k), ∑ r : Fin R, (B₁ k i r - B₂ k i r) ^ 2) =
              ∑ x : Fin (p k) × Fin R, ‖(factorVecEquiv p (B₁ - B₂)).ofLp ⟨k, x⟩‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          simp [Real.norm_eq_abs, sq]
        rw [hk_le]
        exact Finset.single_le_sum
          (f := fun d : Fin D ↦
            ∑ x : Fin (p d) × Fin R, ‖(factorVecEquiv p (B₁ - B₂)).ofLp ⟨d, x⟩‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg R))
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  refine h1.trans ?_
  rw [hsum_swap]
  have hsum_k :
      (∑ k : Fin D, ∑ r : Fin R,
          Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r))) ≤
        (D : ℝ) * (Real.sqrt R * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖) := by
    calc (∑ k : Fin D, ∑ r : Fin R,
            Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r)))
        ≤ ∑ _k : Fin D, Real.sqrt R * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖ :=
          Finset.sum_le_sum fun k _ ↦ hcs_mode k
      _ = (D : ℝ) * (Real.sqrt R * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖) := by
          simp [nsmul_eq_mul]
  calc M ^ (D - 1) * ∑ k : Fin D, ∑ r : Fin R,
          Real.sqrt ((fun i ↦ B₁ k i r - B₂ k i r) ⬝ᵥ (fun i ↦ B₁ k i r - B₂ k i r))
      ≤ M ^ (D - 1) * ((D : ℝ) * (Real.sqrt R * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖)) :=
        mul_le_mul_of_nonneg_left hsum_k (pow_nonneg hM _)
    _ = (D : ℝ) * Real.sqrt R * M ^ (D - 1) * ‖factorVecEquiv p B₁ - factorVecEquiv p B₂‖ := by
        ring

/-- Gradient $\nabla_{\boldsymbol{\beta}} \langle \llbracket \mathbf{B} \rrbracket, \mathcal{X}
\rangle$ in the stacked Euclidean factor space `EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R)`,
computed coordinatewise via `Matrix.modeContract`. -/
def thetaGrad {D R : ℕ} {p : Fin D → ℕ} (X : ((d : Fin D) → Fin (p d)) → ℝ)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R) :=
  (WithLp.linearEquiv 2 ℝ (((d : Fin D) × Fin (p d) × Fin R) → ℝ)).symm
    fun x ↦ Matrix.modeContract x.1 (fun d i ↦ B d i x.2.2) X x.2.1

/-- Definitional expansion of `thetaGrad`. -/
theorem thetaGrad_def {D R : ℕ} {p : Fin D → ℕ} (X : ((d : Fin D) → Fin (p d)) → ℝ)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    thetaGrad X B =
      (WithLp.linearEquiv 2 ℝ (((d : Fin D) × Fin (p d) × Fin R) → ℝ)).symm
        fun x ↦ Matrix.modeContract x.1 (fun d i ↦ B d i x.2.2) X x.2.1 := rfl

/-- Coordinate evaluation of `thetaGrad X B`. -/
@[simp]
theorem ofLp_thetaGrad {D R : ℕ} {p : Fin D → ℕ} (X : ((d : Fin D) → Fin (p d)) → ℝ)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ)
    (d : Fin D) (i : Fin (p d)) (r : Fin R) :
    (thetaGrad X B).ofLp ⟨d, i, r⟩ = Matrix.modeContract d (fun k j ↦ B k j r) X i := rfl

private lemma outerProd_add_first_order {D : ℕ} {p : Fin D → ℕ}
    (u h : (d : Fin D) → Fin (p d) → ℝ) :
    ∃ (rem : ((d : Fin D) → Fin (p d)) → ℝ),
      Matrix.outerProd (u + h) - Matrix.outerProd u =
        (∑ k : Fin D, Matrix.outerProd (Function.update u k (h k))) + rem ∧
      (∀ M : ℝ, (∀ d, Real.sqrt (u d ⬝ᵥ u d) ≤ M) →
        (∀ d, Real.sqrt (h d ⬝ᵥ h d) ≤ M) →
        Matrix.frobeniusNorm rem ≤
          (D : ℝ) * (2 * M) ^ (D - 2) *
            (∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d)) ^ 2) := by
  classical
  let rem : ((d : Fin D) → Fin (p d)) → ℝ :=
    fun θ ↦ (Matrix.outerProd (u + h) θ - Matrix.outerProd u θ) -
      ∑ k : Fin D, Matrix.outerProd (Function.update u k (h k)) θ
  refine ⟨rem, ?_, ?_⟩
  · ext θ; simp [rem, Finset.sum_apply]
  · intro M hu hh
    let aFam : Fin D → (d : Fin D) → Fin (p d) → ℝ := fun k ↦
      Function.update (fun d ↦ if d < k then u d else u d + h d) k (h k)
    have hdecomp : rem = ∑ k : Fin D,
        (Matrix.outerProd (aFam k) - Matrix.outerProd (Function.update u k (h k))) := by
      ext θ
      have htele := congr_fun (outerProd_sub_telescope (u + h) u) θ
      simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left, Finset.sum_apply] at htele
      simp only [rem, htele, Finset.sum_apply, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
    rw [hdecomp]
    have htri : ∀ (s : Finset (Fin D))
        (T : Fin D → ((d : Fin D) → Fin (p d)) → ℝ),
        Matrix.frobeniusNorm (∑ k ∈ s, T k) ≤ ∑ k ∈ s, Matrix.frobeniusNorm (T k) := by
      intro s T
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Matrix.frobeniusNorm_add_le _ _).trans (add_le_add_right ih _)
    refine (htri Finset.univ _).trans ?_
    rcases Nat.lt_or_ge D 2 with hD2 | hD2
    · have hsub_zero : ∀ k : Fin D,
          Matrix.outerProd (aFam k) - Matrix.outerProd (Function.update u k (h k)) = 0 := fun k ↦ by
        rcases Nat.lt_trichotomy D 1 with h0 | rfl | hgt
        · exact absurd k.isLt (by omega)
        · ext θ; fin_cases k; simp [aFam, Matrix.outerProd_apply, Function.update]
        · omega
      simp_rw [hsub_zero, Matrix.frobeniusNorm_zero, Finset.sum_const_zero]
      have hD2_eq : D - 2 = 0 := by omega
      rw [hD2_eq, pow_zero]
      positivity
    · have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (hu ⟨0, by omega⟩)
      have hterm_le : ∀ k : Fin D,
          Matrix.frobeniusNorm
              (Matrix.outerProd (aFam k) - Matrix.outerProd (Function.update u k (h k))) ≤
            Real.sqrt (h k ⬝ᵥ h k) * (D : ℝ) * (2 * M) ^ (D - 2) *
              ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) := fun k ↦ by
        let a : (d : Fin D) → Fin (p d) → ℝ := aFam k
        let b : (d : Fin D) → Fin (p d) → ℝ := Function.update u k (h k)
        let cFam : Fin D → (d : Fin D) → Fin (p d) → ℝ := fun m ↦
          Function.update (fun d ↦ if d < m then b d else a d) m (a m - b m)
        have htele2 : Matrix.outerProd a - Matrix.outerProd b =
            ∑ m : Fin D, Matrix.outerProd (cFam m) := outerProd_sub_telescope a b
        rw [htele2]
        refine (htri Finset.univ _).trans ?_
        have hm_le : ∀ m : Fin D,
            Matrix.frobeniusNorm (Matrix.outerProd (cFam m)) ≤
              Real.sqrt (h k ⬝ᵥ h k) * (2 * M) ^ (D - 2) *
                ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) := fun m ↦ by
          by_cases hmk : m ≤ k
          · have ham : a m = b m := by
              by_cases hlt : m < k
              · have hne : m ≠ k := ne_of_lt hlt
                simp [a, aFam, b, hlt, Function.update_of_ne hne]
              · have heq : m = k := le_antisymm hmk (not_lt.mp hlt)
                subst heq; simp [a, aFam, b]
            have h0 : cFam m =
                Function.update (fun d ↦ if d < m then b d else a d) m 0 := by
              simp [cFam, ham]
            rw [h0, Matrix.outerProd_update_zero, Matrix.frobeniusNorm_zero]
            positivity
          · have hkm : k < m := not_le.mp hmk
            have hne_km : k ≠ m := ne_of_lt hkm
            have hne_mk : m ≠ k := hne_km.symm
            have ha_sub : a m - b m = h m := by
              simp [a, aFam, b, not_lt.mpr (le_of_lt hkm), Function.update_of_ne hne_mk]
            rw [Matrix.frobeniusNorm_outerProd]
            have hsplit : (∏ d : Fin D, Real.sqrt (cFam m d ⬝ᵥ cFam m d)) =
                Real.sqrt (h k ⬝ᵥ h k) * Real.sqrt (h m ⬝ᵥ h m) *
                  ∏ d ∈ (Finset.univ.erase k).erase m, Real.sqrt (cFam m d ⬝ᵥ cFam m d) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
              have hmem_k : k ∈ Finset.univ.erase m :=
                Finset.mem_erase.mpr ⟨hne_km, Finset.mem_univ k⟩
              rw [← Finset.mul_prod_erase (Finset.univ.erase m) _ hmem_k]
              have hk_val : cFam m k = h k := by
                simp [cFam, hkm, b, Function.update_of_ne hne_km]
              have hm_val : cFam m m = h m := by
                simp [cFam, ha_sub]
              rw [hk_val, hm_val, Finset.erase_right_comm]; ring
            rw [hsplit]
            have hprod_le :
                (∏ d ∈ (Finset.univ.erase k).erase m, Real.sqrt (cFam m d ⬝ᵥ cFam m d)) ≤
                  (2 * M) ^ (D - 2) := by
              have hcard : ((Finset.univ.erase k).erase m : Finset (Fin D)).card = D - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_mk, Finset.mem_univ m⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
                omega
              rw [← hcard]
              refine prod_le_pow_card_of_nonneg ((Finset.univ.erase k).erase m)
                (fun d ↦ Real.sqrt (cFam m d ⬝ᵥ cFam m d)) (2 * M)
                (fun _ _ ↦ Real.sqrt_nonneg _) fun d hd ↦ ?_
              have hdm : d ≠ m := (Finset.mem_erase.mp hd).1
              have hdk : d ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
              by_cases hd_lt : d < m
              · simp only [cFam, Function.update_of_ne hdm, hd_lt, ↓reduceIte, b,
                  Function.update_of_ne hdk]
                linarith [hu d]
              · have h_not_dk : ¬ d < k := fun hlt ↦ hd_lt (hlt.trans hkm)
                have h_add : Real.sqrt ((u d + h d) ⬝ᵥ (u d + h d)) ≤ 2 * M := by
                  have htri_d :
                      Real.sqrt ((u d + h d) ⬝ᵥ (u d + h d)) ≤
                        Real.sqrt (u d ⬝ᵥ u d) + Real.sqrt (h d ⬝ᵥ h d) := by
                    have hnorm1 : ∀ w : Fin (p d) → ℝ,
                        Real.sqrt (w ⬝ᵥ w) = ‖(WithLp.linearEquiv 2 ℝ (Fin (p d) → ℝ)).symm w‖ :=
                      fun w ↦ by
                        have hs : Real.sqrt (w ⬝ᵥ w) ^ 2 =
                            ‖(WithLp.linearEquiv 2 ℝ (Fin (p d) → ℝ)).symm w‖ ^ 2 := by
                          rw [dotProduct,
                            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _),
                            PiLp.norm_sq_eq_of_L2]
                          exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq]
                        exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp hs
                    rw [hnorm1, hnorm1, hnorm1, map_add]
                    exact norm_add_le _ _
                  linarith [hu d, hh d]
                simpa only [cFam, Function.update_of_ne hdm, hd_lt, ↓reduceIte, a, aFam,
                  Function.update_of_ne hdk, h_not_dk] using h_add
            have hhm_le : Real.sqrt (h m ⬝ᵥ h m) ≤ ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) :=
              Finset.single_le_sum (f := fun d : Fin D ↦ Real.sqrt (h d ⬝ᵥ h d))
                (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ m)
            calc Real.sqrt (h k ⬝ᵥ h k) * Real.sqrt (h m ⬝ᵥ h m) *
                  ∏ d ∈ (Finset.univ.erase k).erase m, Real.sqrt (cFam m d ⬝ᵥ cFam m d)
                ≤ Real.sqrt (h k ⬝ᵥ h k) * (∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d)) *
                    (2 * M) ^ (D - 2) := by
                  gcongr
              _ = Real.sqrt (h k ⬝ᵥ h k) * (2 * M) ^ (D - 2) *
                    ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) := by
                  ring
        calc ∑ m : Fin D, Matrix.frobeniusNorm (Matrix.outerProd (cFam m))
            ≤ ∑ _m : Fin D, Real.sqrt (h k ⬝ᵥ h k) * (2 * M) ^ (D - 2) *
                ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) :=
              Finset.sum_le_sum fun m _ ↦ hm_le m
          _ = Real.sqrt (h k ⬝ᵥ h k) * (D : ℝ) * (2 * M) ^ (D - 2) *
                ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) := by
              simp [nsmul_eq_mul]; ring
      calc ∑ k : Fin D,
            Matrix.frobeniusNorm
              (Matrix.outerProd (aFam k) - Matrix.outerProd (Function.update u k (h k)))
          ≤ ∑ k : Fin D, Real.sqrt (h k ⬝ᵥ h k) * (D : ℝ) * (2 * M) ^ (D - 2) *
              ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (∑ k : Fin D, Real.sqrt (h k ⬝ᵥ h k)) * (D : ℝ) * (2 * M) ^ (D - 2) *
              ∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = (D : ℝ) * (2 * M) ^ (D - 2) *
              (∑ d : Fin D, Real.sqrt (h d ⬝ᵥ h d)) ^ 2 := by
            ring

/-- **Fréchet differentiability of the systematic part**: at any factor family `B`, the map
`v ↦ ⟨⟦(factorVecEquiv p).symm v⟧, X⟩_F` on stacked factor space has Fréchet derivative given by
inner product against `thetaGrad X B`. -/
theorem hasFDerivAt_frobeniusInner_kruskalTensor {D R : ℕ} {p : Fin D → ℕ}
    (X : ((d : Fin D) → Fin (p d)) → ℝ)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R) ↦
        Matrix.frobeniusInner (kruskalTensor ((factorVecEquiv p).symm v)) X)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R))
        (thetaGrad X B))
      (factorVecEquiv p B) := by
  classical
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set M₀ : ℝ := ‖factorVecEquiv p B‖ + 1
  have hM₀ : 0 < M₀ := by positivity
  let C : ℝ := (R : ℝ) * (D : ℝ) * (2 * M₀) ^ (D - 2) *
    ((D : ℝ) ^ 2 * (R : ℝ)) * Matrix.frobeniusNorm X
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (Matrix.frobeniusNorm_nonneg X)
  have hbound : ∀ h : EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R),
      ‖h‖ ≤ 1 →
      ‖Matrix.frobeniusInner (kruskalTensor ((factorVecEquiv p).symm (factorVecEquiv p B + h))) X -
          Matrix.frobeniusInner (kruskalTensor ((factorVecEquiv p).symm (factorVecEquiv p B))) X -
          (InnerProductSpace.toDual ℝ _ (thetaGrad X B)) h‖ ≤
        C * ‖h‖ ^ 2 := fun h hh1 ↦ by
    let H : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ := (factorVecEquiv p).symm h
    have hBH : (factorVecEquiv p).symm (factorVecEquiv p B + h) = B + H := by
      rw [map_add, LinearEquiv.symm_apply_apply]
    have hBB : (factorVecEquiv p).symm (factorVecEquiv p B) = B :=
      LinearEquiv.symm_apply_apply (factorVecEquiv p) B
    rw [hBH, hBB, ← Matrix.frobeniusInner_sub_left]
    have hlin : (InnerProductSpace.toDual ℝ _ (thetaGrad X B)) h =
        Matrix.frobeniusInner
          (∑ r : Fin R, ∑ k : Fin D, Matrix.outerProd
            (Function.update (fun d i ↦ B d i r) k (fun i ↦ H k i r))) X := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_sigma,
        Matrix.frobeniusInner_sum_left]
      simp_rw [Matrix.frobeniusInner_sum_left, Matrix.frobeniusInner_eq_dotProduct,
        RCLike.inner_apply, conj_trivial]
      have hterm : ∀ d : Fin D,
          (∑ x : Fin (p d) × Fin R,
            h.ofLp ⟨d, x.1, x.2⟩ * (thetaGrad X B).ofLp ⟨d, x.1, x.2⟩) =
            ∑ s : Fin R, ∑ i : Fin (p d),
              h.ofLp ⟨d, i, s⟩ * (thetaGrad X B).ofLp ⟨d, i, s⟩ := fun _ ↦ by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hadj := Matrix.dotProduct_star_outerProd_update_eq_modeContract
        d (fun k i ↦ B k i r) (fun i ↦ H d i r) X
      simp only [star_trivial] at hadj
      rw [hadj, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [H]
    rw [hlin, ← Matrix.frobeniusInner_sub_left]
    have hsum_rem :
        kruskalTensor (B + H) - kruskalTensor B -
            ∑ r : Fin R, ∑ k : Fin D, Matrix.outerProd
              (Function.update (fun d i ↦ B d i r) k (fun i ↦ H k i r)) =
          ∑ r : Fin R, (Classical.choose (outerProd_add_first_order
            (fun d i ↦ B d i r) (fun d i ↦ H d i r))) := by
      ext θ
      simp only [kruskalTensor_def, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hspec := (Classical.choose_spec (outerProd_add_first_order
        (fun d i ↦ B d i r) (fun d i ↦ H d i r))).1
      have hspec_θ := congr_fun hspec θ
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hspec_θ
      change Matrix.outerProd ((fun d i ↦ B d i r) + fun d i ↦ H d i r) θ -
          Matrix.outerProd (fun d i ↦ B d i r) θ -
          ∑ c : Fin D,
            Matrix.outerProd (Function.update (fun d i ↦ B d i r) c (fun i ↦ H c i r)) θ =
        Classical.choose (outerProd_add_first_order (fun d i ↦ B d i r) (fun d i ↦ H d i r)) θ
      linarith
    rw [hsum_rem, Real.norm_eq_abs]
    refine (Matrix.abs_frobeniusInner_le_mul_frobeniusNorm _ X).trans ?_
    dsimp only [C]
    rw [mul_right_comm _ (Matrix.frobeniusNorm X) (‖h‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.frobeniusNorm_nonneg X)
    have htriR : ∀ (s : Finset (Fin R))
        (T : Fin R → ((d : Fin D) → Fin (p d)) → ℝ),
        Matrix.frobeniusNorm (∑ r ∈ s, T r) ≤ ∑ r ∈ s, Matrix.frobeniusNorm (T r) := by
      intro s T
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Matrix.frobeniusNorm_add_le _ _).trans (add_le_add_right ih _)
    refine (htriR Finset.univ _).trans ?_
    have hH_norm : ‖factorVecEquiv p H‖ = ‖h‖ := by
      simp [H]
    have hterm_r : ∀ r : Fin R,
        Matrix.frobeniusNorm (Classical.choose (outerProd_add_first_order
          (fun d i ↦ B d i r) (fun d i ↦ H d i r))) ≤
          (D : ℝ) * (2 * M₀) ^ (D - 2) *
            ((D : ℝ) ^ 2 * (R : ℝ)) * ‖h‖ ^ 2 := fun r ↦ by
      have hspec2 := (Classical.choose_spec (outerProd_add_first_order
        (fun d i ↦ B d i r) (fun d i ↦ H d i r))).2 M₀
        (fun d ↦ (col_norm_le_factorVecEquiv B d r).trans (by dsimp [M₀]; linarith))
        (fun d ↦ (col_norm_le_factorVecEquiv H d r).trans (by
          rw [hH_norm]; dsimp [M₀]; linarith [norm_nonneg (factorVecEquiv p B)]))
      have hsum_d :
          (∑ d : Fin D, Real.sqrt ((fun i ↦ H d i r) ⬝ᵥ (fun i ↦ H d i r))) ^ 2 ≤
            ((D : ℝ) ^ 2 * (R : ℝ)) * ‖h‖ ^ 2 := by
        have hcol_le : ∀ d : Fin D,
            Real.sqrt ((fun i ↦ H d i r) ⬝ᵥ (fun i ↦ H d i r)) ≤ ‖h‖ := fun d ↦
          (col_norm_le_factorVecEquiv H d r).trans_eq hH_norm
        have hsum_le :
            (∑ d : Fin D, Real.sqrt ((fun i ↦ H d i r) ⬝ᵥ (fun i ↦ H d i r))) ≤
              (D : ℝ) * ‖h‖ := by
          calc (∑ d : Fin D, Real.sqrt ((fun i ↦ H d i r) ⬝ᵥ (fun i ↦ H d i r)))
              ≤ ∑ _d : Fin D, ‖h‖ := Finset.sum_le_sum fun d _ ↦ hcol_le d
            _ = (D : ℝ) * ‖h‖ := by simp [nsmul_eq_mul]
        have hsq := pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
          rcases Nat.eq_zero_or_pos R with rfl | hRpos
          · exact Fin.elim0 r
          · exact Nat.one_le_cast.mpr hRpos
        calc (∑ d : Fin D, Real.sqrt ((fun i ↦ H d i r) ⬝ᵥ (fun i ↦ H d i r))) ^ 2
            ≤ ((D : ℝ) * ‖h‖) ^ 2 := hsq
          _ = (D : ℝ) ^ 2 * 1 * ‖h‖ ^ 2 := by ring
          _ ≤ (D : ℝ) ^ 2 * (R : ℝ) * ‖h‖ ^ 2 := by gcongr
      calc Matrix.frobeniusNorm (Classical.choose (outerProd_add_first_order
              (fun d i ↦ B d i r) (fun d i ↦ H d i r)))
          ≤ (D : ℝ) * (2 * M₀) ^ (D - 2) *
              (∑ d : Fin D, Real.sqrt ((fun i ↦ H d i r) ⬝ᵥ (fun i ↦ H d i r))) ^ 2 := hspec2
        _ ≤ (D : ℝ) * (2 * M₀) ^ (D - 2) *
              (((D : ℝ) ^ 2 * (R : ℝ)) * ‖h‖ ^ 2) := by
            gcongr
        _ = (D : ℝ) * (2 * M₀) ^ (D - 2) *
              ((D : ℝ) ^ 2 * (R : ℝ)) * ‖h‖ ^ 2 := by ring
    calc ∑ r : Fin R,
          Matrix.frobeniusNorm (Classical.choose (outerProd_add_first_order
            (fun d i ↦ B d i r) (fun d i ↦ H d i r)))
        ≤ ∑ _r : Fin R, (D : ℝ) * (2 * M₀) ^ (D - 2) *
            ((D : ℝ) ^ 2 * (R : ℝ)) * ‖h‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm_r r
      _ = (R : ℝ) * (D : ℝ) * (2 * M₀) ^ (D - 2) *
            ((D : ℝ) ^ 2 * (R : ℝ)) * ‖h‖ ^ 2 := by
          simp [nsmul_eq_mul]; ring
  have hbigO : (fun h : EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R) ↦
      Matrix.frobeniusInner (kruskalTensor ((factorVecEquiv p).symm (factorVecEquiv p B + h))) X -
        Matrix.frobeniusInner (kruskalTensor ((factorVecEquiv p).symm (factorVecEquiv p B))) X -
        (InnerProductSpace.toDual ℝ _ (thetaGrad X B)) h) =O[𝓝 0]
      fun h ↦ ‖h‖ ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ _) zero_lt_one] with h hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound h hh
  have hlittle : (fun h : EuclideanSpace ℝ ((d : Fin D) × Fin (p d) × Fin R) ↦ ‖h‖ ^ 2) =o[𝓝 0]
      fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ _) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  exact hbigO.trans_isLittleO hlittle

/-- **Uniform gradient norm bound (Condition 2 verification)**: the Euclidean norm of
`thetaGrad X B` is bounded by `√(card) * ‖β(B)‖^(D - 1) * ‖X‖_F`. -/
theorem norm_thetaGrad_le {D R : ℕ} {p : Fin D → ℕ}
    (X : ((d : Fin D) → Fin (p d)) → ℝ)
    (B : (d : Fin D) → Matrix (Fin (p d)) (Fin R) ℝ) :
    ‖thetaGrad X B‖ ≤
      Real.sqrt (Fintype.card ((d : Fin D) × Fin (p d) × Fin R)) *
        ‖factorVecEquiv p B‖ ^ (D - 1) * Matrix.frobeniusNorm X := by
  have hcoord : ∀ x : (d : Fin D) × Fin (p d) × Fin R,
      |(thetaGrad X B).ofLp x| ≤ ‖factorVecEquiv p B‖ ^ (D - 1) * Matrix.frobeniusNorm X := by
    rintro ⟨d, i, r⟩
    rw [ofLp_thetaGrad]
    have hmode_eq : Matrix.modeContract d (fun k j ↦ B k j r) X i =
        Matrix.frobeniusInner
          (Matrix.outerProd (Function.update (fun k j ↦ B k j r) d (Pi.single i 1))) X := by
      have hadj := Matrix.dotProduct_star_outerProd_update_eq_modeContract
        d (fun k j ↦ B k j r) (Pi.single i (1 : ℝ)) X
      simp only [star_trivial, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hadj
      rw [Matrix.frobeniusInner_eq_dotProduct, dotProduct, hadj]
    rw [hmode_eq]
    refine (Matrix.abs_frobeniusInner_le_mul_frobeniusNorm _ X).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.frobeniusNorm_nonneg X)
    rw [Matrix.frobeniusNorm_outerProd]
    have hsplit : (∏ k : Fin D, Real.sqrt
        (Function.update (fun k j ↦ B k j r) d (Pi.single i (1 : ℝ)) k ⬝ᵥ
         Function.update (fun k j ↦ B k j r) d (Pi.single i (1 : ℝ)) k)) =
        ∏ k ∈ Finset.univ.erase d, Real.sqrt ((fun j ↦ B k j r) ⬝ᵥ (fun j ↦ B k j r)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
      simp only [Function.update_self, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sqrt_one, one_mul]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hsplit]
    have hcard : (Finset.univ.erase d : Finset (Fin D)).card = D - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ d)]
    rw [← hcard]
    exact prod_le_pow_card_of_nonneg (Finset.univ.erase d)
      (fun k ↦ Real.sqrt ((fun j ↦ B k j r) ⬝ᵥ (fun j ↦ B k j r)))
      ‖factorVecEquiv p B‖ (fun _ _ ↦ Real.sqrt_nonneg _)
      fun k _ ↦ col_norm_le_factorVecEquiv B k r
  set M := ‖factorVecEquiv p B‖ ^ (D - 1) * Matrix.frobeniusNorm X
  have hsq : ‖thetaGrad X B‖ ^ 2 ≤
      (Real.sqrt (Fintype.card ((d : Fin D) × Fin (p d) × Fin R)) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
    calc ∑ x : (d : Fin D) × Fin (p d) × Fin R, ‖(thetaGrad X B).ofLp x‖ ^ 2
        ≤ ∑ _x : (d : Fin D) × Fin (p d) × Fin R, M ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord x) 2
      _ = (Fintype.card ((d : Fin D) × Fin (p d) × Fin R) : ℝ) * M ^ 2 := by
          simp [nsmul_eq_mul]
  have hle_M : ‖thetaGrad X B‖ ≤
      Real.sqrt (Fintype.card ((d : Fin D) × Fin (p d) × Fin R)) * M :=
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Matrix.frobeniusNorm_nonneg X))) hsq
  simpa only [M, mul_assoc] using hle_M

/-- **Section 2.3 multilinearity counterexample**: for $D = 2$, $R = 1$, and $p = (2, 2)$, the
Kruskal operator does not commute with convex combinations of factor matrices:
`1/2 • ⟦B₁⟧ + 1/2 • ⟦B₂⟧ ≠ ⟦1/2 • B₁ + 1/2 • B₂⟧`. -/
theorem kruskal_not_linear_in_factors :
    let B₁ : (d : Fin 2) → Matrix (Fin (![2, 2] d)) (Fin 1) ℝ :=
      fun d ↦ match d with | ⟨0, _⟩ => !![1; 0] | ⟨1, _⟩ => !![1; 0]
    let B₂ : (d : Fin 2) → Matrix (Fin (![2, 2] d)) (Fin 1) ℝ :=
      fun d ↦ match d with | ⟨0, _⟩ => !![0; 1] | ⟨1, _⟩ => !![0; 1]
    (1 / 2 : ℝ) • kruskalTensor B₁ + (1 / 2 : ℝ) • kruskalTensor B₂ ≠
      kruskalTensor ((1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂) := by
  dsimp only
  intro heq
  have h00 := congr_fun heq (fun d : Fin 2 ↦ (⟨0, by fin_cases d <;> decide⟩ : Fin (![2, 2] d)))
  simp [kruskalTensor_apply, Fin.prod_univ_two] at h00

/-- **Condition 2 domain counterexample**: for $D = 2$, $R = 2$, and $p = (2, 2)$, restricting
only the ambient Kruskal product `kruskalTensor B = 0` does not bound the factor Jacobian norm
`‖thetaGrad X B‖`: for every $c_0 : \mathbb{R}$, there exists a factor tuple `B` with
`kruskalTensor B = 0` and $c_0 < \|\mathrm{thetaGrad}\, X\, B\|$. -/
theorem kruskal_zero_unbounded_thetaGrad (c₀ : ℝ) :
    let X : ((d : Fin 2) → Fin ((fun _ : Fin 2 ↦ 2) d)) → ℝ := fun _ ↦ 1
    ∃ B : (d : Fin 2) → Matrix (Fin ((fun _ : Fin 2 ↦ 2) d)) (Fin 2) ℝ,
      kruskalTensor B = 0 ∧ c₀ < ‖thetaGrad X B‖ := by
  let M : ℝ := |c₀| + 1
  let B : (d : Fin 2) → Matrix (Fin ((fun _ : Fin 2 ↦ 2) d)) (Fin 2) ℝ :=
    fun d ↦ match d with
      | ⟨0, _⟩ => !![M, 0; 0, 0]
      | ⟨1, _⟩ => !![0, 0; 0, 1]
  refine ⟨B, ?_, ?_⟩
  · ext idx
    simp only [kruskalTensor_apply, Fin.sum_univ_two, Fin.prod_univ_two, Pi.zero_apply, B]
    obtain ⟨i₀, hi₀⟩ := idx 0
    obtain ⟨i₁, hi₁⟩ := idx 1
    interval_cases i₀ <;> interval_cases i₁ <;> norm_num
  · have hcoord :
        (thetaGrad (p := fun _ : Fin 2 ↦ 2) (fun _ ↦ (1 : ℝ)) B).ofLp
          ⟨(1 : Fin 2), (1 : Fin 2), (0 : Fin 2)⟩ = M := by
      rw [ofLp_thetaGrad, Matrix.modeContract_apply_ite]
      let e : (Fin 2 × Fin 2) ≃ ((d : Fin 2) → Fin ((fun _ : Fin 2 ↦ 2) d)) :=
        { toFun := fun q d ↦ match d with
            | ⟨0, _⟩ => q.1
            | ⟨1, _⟩ => q.2
          invFun := fun f ↦ (f 0, f 1)
          left_inv := fun q ↦ by ext <;> rfl
          right_inv := fun f ↦ by ext d; fin_cases d <;> rfl }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      simp [Fin.sum_univ_two, herase, B, e]
    have hnorm_ge :
        |M| ≤ ‖thetaGrad (p := fun _ : Fin 2 ↦ 2) (fun _ ↦ (1 : ℝ)) B‖ := by
      rw [← hcoord, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (thetaGrad (p := fun _ : Fin 2 ↦ 2) (fun _ ↦ (1 : ℝ)) B) _
    have hM_gt : c₀ < |M| := by
      have hc0 : c₀ ≤ |c₀| := le_abs_self c₀
      have hM_nonneg : 0 ≤ M := by positivity
      rw [abs_of_nonneg hM_nonneg]
      dsimp [M]
      linarith
    linarith

end FactorCalculus

end Papers.arxiv_2311_13412


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongrong Lin, Yingjia Yao, Yulan Liu,
   "Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss",
   arXiv:2306.13991 (v1), https://arxiv.org/abs/2306.13991. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13991.Optimality

/-!
# Support Vectors and Canonical Hyperplanes for $\ell_0$-KSVM

Formalization of Section 4.1 of Rongrong Lin, Yingjia Yao, and Yulan Liu,
"Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss"
(`arXiv:2306.13991v1`, `L01KSVM_IEEE.tex`).

## Main declarations

* `Papers.arxiv_2306_13991.supportVectorSet` and
  `Papers.arxiv_2306_13991.isSupportVector`: the active support vector index set
  $\Gamma_* = \{i \in \mathrm{Fin}\, m \mid u^*_i - \gamma \lambda^*_i \in (0, \sqrt{2\gamma C}]\}$
  and its coordinate predicate.
* `Papers.arxiv_2306_13991.eq_zero_of_mem_supportVectorSet`,
  `Papers.arxiv_2306_13991.lam_eq_zero_of_notMem_supportVectorSet`,
  `Papers.arxiv_2306_13991.lam_mem_Ico_of_mem_supportVectorSet`, and
  `Papers.arxiv_2306_13991.supportVectorSet_eq_filter_lam`: vanishing slack on support
  vectors, vanishing multipliers off support vectors, the dual multiplier interval bound
  $[-\sqrt{2C/\gamma}, 0)$, and multiplier-only characterization of $\Gamma_*$.
* `Papers.arxiv_2306_13991.cStar_eq_neg_mul_lam`,
  `Papers.arxiv_2306_13991.cStar_eq_neg_mul_lam_of_isStrictlyPosDef`,
  `Papers.arxiv_2306_13991.wStar_eq_sum_supportVectors`, and
  `Papers.arxiv_2306_13991.wStar_eq_sum_supportVectors_of_isStrictlyPosDef`: dual-multiplier
  coefficient identity and sparse support-vector feature weight expansion under positive
  definiteness.
* `Papers.arxiv_2306_13991.margin_eq_one_of_mem_supportVectorSet`,
  `Papers.arxiv_2306_13991.canonicalHyperplane_of_mem_supportVectorSet`, and
  `Papers.arxiv_2306_13991.canonicalHyperplane_feature_of_mem_supportVectorSet`: canonical
  supporting hyperplane equations at support vectors.

## Source correspondence

* `L01KSVM_IEEE.tex`:
  - Section 4.1:
    `supportVectorSet`, `isSupportVector`, `eq_zero_of_mem_supportVectorSet`,
    `lam_eq_zero_of_notMem_supportVectorSet`, `lam_mem_Ico_of_mem_supportVectorSet`,
    `supportVectorSet_eq_filter_lam`.
  - Section 4.1: `cStar_eq_neg_mul_lam`,
    `cStar_eq_neg_mul_lam_of_isStrictlyPosDef`, `wStar_eq_sum_supportVectors`,
    `wStar_eq_sum_supportVectors_of_isStrictlyPosDef`.
  - Section 4.1: `margin_eq_one_of_mem_supportVectorSet`,
    `canonicalHyperplane_of_mem_supportVectorSet`,
    `canonicalHyperplane_feature_of_mem_supportVectorSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13991

/-! ### Support vectors and canonical hyperplanes -/

section SupportVectors

/-- Active support vector index set
$\Gamma_* = \{i \in \mathrm{Fin}\, m \mid u^*_i - \gamma \lambda^*_i \in
(0, \sqrt{2\gamma C}]\}$. -/
@[expose] def supportVectorSet {m : ℕ} (γ C : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦
    0 < uStar i - γ * lamStar i ∧ uStar i - γ * lamStar i ≤ Real.sqrt (2 * γ * C)

/-- Definitional unfolding of `supportVectorSet`. -/
theorem supportVectorSet_def {m : ℕ} (γ C : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) :
    supportVectorSet γ C uStar lamStar =
      Finset.univ.filter fun i : Fin m ↦
        0 < uStar i - γ * lamStar i ∧ uStar i - γ * lamStar i ≤ Real.sqrt (2 * γ * C) :=
  rfl

/-- Membership characterization for `supportVectorSet`. -/
@[simp, grind =]
theorem mem_supportVectorSet_iff {m : ℕ} {γ C : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ supportVectorSet γ C uStar lamStar ↔
      0 < uStar i - γ * lamStar i ∧ uStar i - γ * lamStar i ≤ Real.sqrt (2 * γ * C) := by
  simp [supportVectorSet]

/-- Predicate asserting that sample index `i` is a support vector with respect to `(γ, C, uStar,
lamStar)`. -/
@[expose] def isSupportVector {m : ℕ} (γ C : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) (i : Fin m) : Prop :=
  i ∈ supportVectorSet γ C uStar lamStar

/-- Definitional unfolding of `isSupportVector`. -/
theorem isSupportVector_def {m : ℕ} (γ C : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    isSupportVector γ C uStar lamStar i = (i ∈ supportVectorSet γ C uStar lamStar) :=
  rfl

/-- Characterization of `isSupportVector`. -/
@[simp, grind =]
theorem isSupportVector_iff {m : ℕ} {γ C : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    isSupportVector γ C uStar lamStar i ↔
      0 < uStar i - γ * lamStar i ∧ uStar i - γ * lamStar i ≤ Real.sqrt (2 * γ * C) :=
  mem_supportVectorSet_iff

/-- For every support vector index `i ∈ supportVectorSet γ C uStar lamStar`, the slack variable
vanishes: `uStar i = 0`. -/
theorem eq_zero_of_mem_supportVectorSet {m : ℕ} {γ C : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar)
    {i : Fin m} (hi : i ∈ supportVectorSet γ C uStar lamStar) :
    uStar i = 0 := by
  rcases mem_supportVectorSet_iff.mp hi with ⟨hpos, hle⟩
  have hcoord : l01Prox γ C (uStar - γ • lamStar) i = 0 :=
    l01Prox_of_pos_le hpos hle
  have heq : l01Prox γ C (uStar - γ • lamStar) i = uStar i :=
    congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hprox
  exact heq.symm.trans hcoord

/-- For every non-support-vector index `i ∉ supportVectorSet γ C uStar lamStar`, the Lagrange
multiplier vanishes: `lamStar i = 0`. -/
theorem lam_eq_zero_of_notMem_supportVectorSet {m : ℕ} {γ C : ℝ} (hγ : 0 < γ)
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar)
    {i : Fin m} (hi : i ∉ supportVectorSet γ C uStar lamStar) :
    lamStar i = 0 := by
  have hnot : ¬ (0 < (uStar - γ • lamStar) i ∧
      (uStar - γ • lamStar) i ≤ Real.sqrt (2 * γ * C)) := by
    simpa [mem_supportVectorSet_iff] using hi
  have hcoord : l01Prox γ C (uStar - γ • lamStar) i = uStar i - γ * lamStar i :=
    l01Prox_of_not_pos_le hnot
  have heq : l01Prox γ C (uStar - γ • lamStar) i = uStar i :=
    congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hprox
  have hmul : γ * lamStar i = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hγ.ne'

/-- Dual multiplier interval bound: for every support vector
`i ∈ supportVectorSet γ C uStar lamStar`, `-Real.sqrt (2 * C / γ) ≤ lamStar i ∧ lamStar i < 0`. -/
theorem lam_mem_Ico_of_mem_supportVectorSet {m : ℕ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar)
    {i : Fin m} (hi : i ∈ supportVectorSet γ C uStar lamStar) :
    -Real.sqrt (2 * C / γ) ≤ lamStar i ∧ lamStar i < 0 := by
  have hu0 : uStar i = 0 := eq_zero_of_mem_supportVectorSet hprox hi
  rcases mem_supportVectorSet_iff.mp hi with ⟨hpos, hle⟩
  rw [hu0, zero_sub] at hpos hle
  have hneg_pos : 0 < -(γ * lamStar i) := hpos
  have hlam_neg : lamStar i < 0 := by
    by_contra hge
    have hle0 : 0 ≤ lamStar i := not_lt.mp hge
    have hmul : 0 ≤ γ * lamStar i := mul_nonneg hγ.le hle0
    linarith
  refine ⟨?_, hlam_neg⟩
  have hsq1 : (-(γ * lamStar i)) ^ 2 ≤ 2 * γ * C := by
    have h := pow_le_pow_left₀ hneg_pos.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hsq2 : γ * (γ * (lamStar i) ^ 2) ≤ γ * (2 * C) := by
    have heq : (-(γ * lamStar i)) ^ 2 = γ * (γ * (lamStar i) ^ 2) := by ring
    linarith
  have hsq3 : γ * (lamStar i) ^ 2 ≤ 2 * C := (mul_le_mul_iff_right₀ hγ).mp hsq2
  have hsq_lam : (lamStar i) ^ 2 ≤ 2 * C / γ := (le_div_iff₀ hγ).mpr (by linarith)
  have habs_le : |lamStar i| ≤ Real.sqrt (2 * C / γ) :=
    Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hsq_lam)
  linarith [neg_abs_le (lamStar i)]

/-- Multiplier-only characterization of `supportVectorSet`:
`supportVectorSet γ C uStar lamStar = Finset.univ.filter fun i ↦ -Real.sqrt (2 * C / γ) ≤ lamStar i
∧ lamStar i < 0`. -/
theorem supportVectorSet_eq_filter_lam {m : ℕ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar) :
    supportVectorSet γ C uStar lamStar =
      Finset.univ.filter fun i : Fin m ↦
        -Real.sqrt (2 * C / γ) ≤ lamStar i ∧ lamStar i < 0 := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hi ↦ lam_mem_Ico_of_mem_supportVectorSet hγ hC hprox hi, fun ⟨_, hneg⟩ ↦ ?_⟩
  by_contra hnmem
  exact hneg.ne (lam_eq_zero_of_notMem_supportVectorSet hγ hprox hnmem)

/-- For a strictly positive definite feature Gram matrix `(featureGramMatrix φ x).PosDef`,
every proximal stationary point satisfies `cStar i = -(y i * lamStar i)`. -/
theorem cStar_eq_neg_mul_lam {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} {φ : X → F} {x : Fin m → X}
    (hK : (featureGramMatrix φ x).PosDef) {y : Fin m → ℝ} {C : ℝ}
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hstat : IsProximalStationaryPointWith (featureGramMatrix φ x)
      y C cStar bStar uStar lamStar γ) :
    ∀ i : Fin m, cStar i = -(y i * lamStar i) := by
  rcases hstat with ⟨_, h1, _, _, _⟩
  let z : Fin m → ℝ := cStar.ofLp + fun i ↦ y i * lamStar i
  have hz_mul : (featureGramMatrix φ x) *ᵥ z = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_add]
    exact h1
  have hz0 : z = 0 := by
    by_contra hzne
    have hpos : 0 < star z ⬝ᵥ (featureGramMatrix φ x) *ᵥ z :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hzne
    rw [hz_mul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  intro i
  have hzi : z i = 0 := congrFun hz0 i
  dsimp [z] at hzi
  linarith

/-- For a strictly positive definite kernel `hK : Matrix.IsStrictlyPosDef K` and injective
sample points `hx : Function.Injective x`, every proximal stationary point satisfies
`cStar i = -(y i * lamStar i)`. -/
theorem cStar_eq_neg_mul_lam_of_isStrictlyPosDef {X : Type*} {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {m : ℕ} {x : Fin m → X} (hx : Function.Injective x)
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hstat : IsProximalStationaryPointWith (kernelMatrix K x) y C cStar bStar uStar lamStar γ) :
    ∀ i : Fin m, cStar i = -(y i * lamStar i) := by
  rcases hstat with ⟨_, h1, _, _, _⟩
  have hKpos : (kernelMatrix K x).PosDef := posDef_kernelMatrix_of_isStrictlyPosDef hK hx
  let z : Fin m → ℝ := cStar.ofLp + fun i ↦ y i * lamStar i
  have hz_mul : kernelMatrix K x *ᵥ z = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_add]
    exact h1
  have hz0 : z = 0 := by
    by_contra hzne
    have hpos : 0 < star z ⬝ᵥ kernelMatrix K x *ᵥ z :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hKpos).2 hzne
    rw [hz_mul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  intro i
  have hzi : z i = 0 := congrFun hz0 i
  dsimp [z] at hzi
  linarith

/-- Sparse support-vector feature weight expansion for a positive definite Gram matrix:
`∑ i, cStar i • φ (x i) =`
`∑ i ∈ supportVectorSet γ C uStar lamStar, (y i * (-lamStar i)) • φ (x i)`. -/
theorem wStar_eq_sum_supportVectors {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} {φ : X → F} {x : Fin m → X}
    (hK : (featureGramMatrix φ x).PosDef) {y : Fin m → ℝ} {C : ℝ}
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hstat : IsProximalStationaryPointWith (featureGramMatrix φ x)
      y C cStar bStar uStar lamStar γ) :
    (∑ i : Fin m, cStar i • φ (x i)) =
      ∑ i ∈ supportVectorSet γ C uStar lamStar, (y i * (-lamStar i)) • φ (x i) := by
  have hc := cStar_eq_neg_mul_lam hK hstat
  rcases hstat with ⟨hγ, _, _, _, hprox⟩
  have hrew : (∑ i : Fin m, cStar i • φ (x i)) =
      ∑ i : Fin m, (y i * (-lamStar i)) • φ (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i, show -(y i * lamStar i) = y i * (-lamStar i) by ring]
  rw [hrew]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [lam_eq_zero_of_notMem_supportVectorSet hγ hprox hi, neg_zero, mul_zero, zero_smul]

/-- Sparse support-vector feature weight expansion for a strictly positive definite
kernel `hK : Matrix.IsStrictlyPosDef K` induced by a feature map `φ : X → F` on injective
sample points `hx : Function.Injective x`. -/
theorem wStar_eq_sum_supportVectors_of_isStrictlyPosDef
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : X → X → ℝ} (hK : Matrix.IsStrictlyPosDef K)
    (φ : X → F) (hKφ : ∀ z z', ⟪φ z, φ z'⟫_ℝ = K z z')
    {m : ℕ} {x : Fin m → X} (hx : Function.Injective x)
    {y : Fin m → ℝ} {C : ℝ}
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hstat : IsProximalStationaryPointWith (kernelMatrix K x) y C cStar bStar uStar lamStar γ) :
    (∑ i : Fin m, cStar i • φ (x i)) =
      ∑ i ∈ supportVectorSet γ C uStar lamStar, (y i * (-lamStar i)) • φ (x i) := by
  have hmat : featureGramMatrix φ x = kernelMatrix K x := by
    ext i j
    rw [featureGramMatrix_apply, kernelMatrix_apply, hKφ]
  exact wStar_eq_sum_supportVectors (hmat ▸ posDef_kernelMatrix_of_isStrictlyPosDef hK hx)
    (hmat ▸ hstat)

/-- At every support vector `i ∈ supportVectorSet γ C uStar lamStar`, the functional margin
equals `1`: `y i * ((K *ᵥ cStar.ofLp) i + bStar) = 1`. -/
theorem margin_eq_one_of_mem_supportVectorSet {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {γ C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar)
    (hfeas : L0KsvmSplitFeasible K y cStar bStar uStar)
    {i : Fin m} (hi : i ∈ supportVectorSet γ C uStar lamStar) :
    y i * ((K *ᵥ cStar.ofLp) i + bStar) = 1 := by
  have hu0 : uStar i = 0 := eq_zero_of_mem_supportVectorSet hprox hi
  have hfi := L0KsvmSplitFeasible_iff.mp hfeas i
  rw [hu0, zero_add] at hfi
  linarith

/-- For binary labels `y j = 1 ∨ y j = -1`, every support vector lies on the canonical
supporting hyperplane `(K *ᵥ cStar.ofLp) i + bStar = y i` (so `±1`). -/
theorem canonicalHyperplane_of_mem_supportVectorSet {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} (hy : ∀ j : Fin m, y j = 1 ∨ y j = -1)
    {γ C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar)
    (hfeas : L0KsvmSplitFeasible K y cStar bStar uStar)
    {i : Fin m} (hi : i ∈ supportVectorSet γ C uStar lamStar) :
    (K *ᵥ cStar.ofLp) i + bStar = y i ∧
      ((K *ᵥ cStar.ofLp) i + bStar = 1 ∨ (K *ᵥ cStar.ofLp) i + bStar = -1) := by
  have hm := margin_eq_one_of_mem_supportVectorSet hprox hfeas hi
  rcases hy i with hy1 | hym1
  · rw [hy1, one_mul] at hm
    exact ⟨hm.trans hy1.symm, Or.inl hm⟩
  · rw [hym1] at hm ⊢
    have hval : (K *ᵥ cStar.ofLp) i + bStar = -1 := by linarith
    exact ⟨hval, Or.inr hval⟩

/-- Feature-space canonical supporting hyperplane identity at support vectors:
`⟪∑ j, cStar j • φ (x j), φ (x i)⟫_ℝ + bStar = y i`. -/
theorem canonicalHyperplane_feature_of_mem_supportVectorSet
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} {φ : X → F} {x : Fin m → X}
    {y : Fin m → ℝ} (hy : ∀ j : Fin m, y j = 1 ∨ y j = -1)
    {γ C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)}
    (hprox : l01Prox γ C (uStar - γ • lamStar) = uStar)
    (hfeas : L0KsvmSplitFeasible (featureGramMatrix φ x) y cStar bStar uStar)
    {i : Fin m} (hi : i ∈ supportVectorSet γ C uStar lamStar) :
    ⟪∑ j : Fin m, cStar j • φ (x j), φ (x i)⟫_ℝ + bStar = y i := by
  have hhyp := (canonicalHyperplane_of_mem_supportVectorSet hy hprox hfeas hi).1
  have hinner : ⟪∑ j : Fin m, cStar j • φ (x j), φ (x i)⟫_ℝ =
      (featureGramMatrix φ x *ᵥ cStar.ofLp) i := by
    rw [sum_inner]
    simp only [Matrix.mulVec, dotProduct, featureGramMatrix_apply, inner_smul_left,
      conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, mul_comm]
  rwa [hinner]

end SupportVectors

/-! ### Non-vacuity witness for support vectors and canonical hyperplanes -/

section Witnesses

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` verifying support vector membership,
multiplier interval bounds, feature weight expansion, and canonical supporting hyperplanes. -/
theorem supportVectors_witness_finTwo :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let y : Fin 2 → ℝ := ![1, -1]
    let cStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
    supportVectorSet 1 1 0 lamStar = Finset.univ ∧
      (∀ i : Fin 2, -Real.sqrt 2 ≤ lamStar i ∧ lamStar i < 0) ∧
      (∑ i : Fin 2, cStar i • φ i) =
        ∑ i ∈ supportVectorSet 1 1 0 lamStar, (y i * (-lamStar i)) • φ i ∧
      ∀ i : Fin 2, ⟪∑ j : Fin 2, cStar j • φ j, φ i⟫_ℝ + 0 = y i := by
  intro φ y cStar lamStar
  have hK_eq : featureGramMatrix φ id = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [featureGramMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [φ, PiLp.inner_apply]
  have hK_pd : (featureGramMatrix φ id).PosDef := hK_eq ▸ Matrix.PosDef.one
  have hy_bin : ∀ i : Fin 2, y i = 1 ∨ y i = -1 := fun i ↦ by fin_cases i <;> simp [y]
  have hfeas : L0KsvmSplitFeasible (featureGramMatrix φ id) y cStar 0 0 := by
    rw [L0KsvmSplitFeasible_iff]
    intro i
    rw [hK_eq]
    fin_cases i <;> simp [cStar, y]
  have hprox : l01Prox 1 1 ((0 : EuclideanSpace ℝ (Fin 2)) - (1 : ℝ) • lamStar) = 0 := by
    ext i
    fin_cases i <;> simp [lamStar, l01Prox_apply]
  have hstat : IsProximalStationaryPointWith (featureGramMatrix φ id) y 1 cStar 0 0 lamStar 1 := by
    refine ⟨zero_lt_one, ?_, ?_, hfeas, hprox⟩
    · ext i
      rw [hK_eq]
      fin_cases i <;> simp [cStar, y, lamStar]
    · simp [y, lamStar, PiLp.inner_apply]
  have hsv : supportVectorSet 1 1 0 lamStar = Finset.univ := by
    ext i
    simp only [mem_supportVectorSet_iff, PiLp.zero_apply, zero_sub, one_mul, Finset.mem_univ,
      iff_true]
    fin_cases i <;> simp [lamStar]
  refine ⟨hsv, fun i ↦ ?_, wStar_eq_sum_supportVectors hK_pd hstat, fun i ↦ ?_⟩
  · have h := lam_mem_Ico_of_mem_supportVectorSet zero_lt_one zero_lt_one hprox
      (hsv ▸ Finset.mem_univ i)
    simpa using h
  · exact canonicalHyperplane_feature_of_mem_supportVectorSet hy_bin hprox hfeas
      (hsv ▸ Finset.mem_univ i)

end Witnesses

end Papers.arxiv_2306_13991

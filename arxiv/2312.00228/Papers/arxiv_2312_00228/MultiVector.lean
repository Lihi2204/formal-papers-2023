module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Alan Freed, "Multi-Axis and
   Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate
   Gradients of Real Functions", arXiv:2312.00228, https://arxiv.org/abs/2312.00228v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00228.MultiAxis

/-!
# Hart's Multisample Estimator & Multi-Vector Gradient Estimation

This module formalizes Sections 2.2, 2.3, and 4.3 of Akleman and Freed (`arXiv:2312.00228`),
covering:

1. **Hart's Multisample Fractal Gradient Estimator & $O(n)$ Antialiasing Equivariance (Sections 2.2
   & 2.3)**:
   - `hartBlackBox` and `hartEstimator`: inside-outside binary indicator function ($a > b$) and
     multisample normal estimator $\sum_{k=0}^{K-1} F(\mathbf{p}_0 + \vec{\mathbf{n}}_k)
     \vec{\mathbf{n}}_k$.
   - `hartEstimator_blackBox_balanced`: exact tangential cancellation for symmetric sample sets
     ($\sum_k \vec{\mathbf{n}}_k = 0$), showing the estimator equals
     $(a - b)\sum_{\text{outside}} \vec{\mathbf{n}}_k$ (invariant in direction for all $a > b$).
   - `hartEstimator_orthogonal_equivariant`: norm preservation and $O(n)$ equivariance under
     random orthogonal rotations $\vec{\mathbf{n}}_k \leftarrow R \vec{\mathbf{n}}_k$ for
     antialiasing.
2. **Multi-Vector Gradient Estimators & Isotropic Unit Frames (Section 4.3)**:
   - `IsIsotropicFrame`: tight-frame / spherical $1$-design isotropy condition
     $\sum_{k=0}^{K-1} \langle v, \vec{\mathbf{n}}_k \rangle \vec{\mathbf{n}}_k = \frac{K}{n} v$.
   - `isIsotropicFrame_of_multiAxis`: every multi-axis collection formed by $K > 0$ orthogonal
     frames in $\mathbb{R}^n$ ($n > 0$) is an isotropic frame of size $K \cdot n$.
   - `multiVectorCentralDiff` and `multiVectorSquireTrapp` (normalized by $(K/n)^{-1}$), their
     convergence to $\nabla F(\mathbf{p}_0)$ as $h \to 0$, quadratic exactness, and $O(n)$
     equivariance (`isIsotropicFrame_orthogonal_map`).

## Main declarations

- `Papers.arxiv_2312_00228.hartBlackBox`, `Papers.arxiv_2312_00228.hartEstimator`,
  `Papers.arxiv_2312_00228.hartEstimator_blackBox_eq`,
  `Papers.arxiv_2312_00228.hartEstimator_blackBox_balanced`,
  `Papers.arxiv_2312_00228.hartEstimator_orthogonal_equivariant`
- `Papers.arxiv_2312_00228.IsIsotropicFrame`,
  `Papers.arxiv_2312_00228.isIsotropicFrame_of_multiAxis`,
  `Papers.arxiv_2312_00228.multiVectorCentralDiff`,
  `Papers.arxiv_2312_00228.multiVectorSquireTrapp`,
  `Papers.arxiv_2312_00228.tendsto_multiVectorCentralDiff`,
  `Papers.arxiv_2312_00228.tendsto_multiVectorSquireTrapp`,
  `Papers.arxiv_2312_00228.multiVectorSquireTrapp_quadratic`,
  `Papers.arxiv_2312_00228.isIsotropicFrame_orthogonal_map`

## Source correspondence

- `main.tex`:
  - Section 2.2, `\label{sec_hart}` (lines 103–153): `hartBlackBox`, `hartEstimator`,
    `hartEstimator_blackBox_eq`, `hartEstimator_blackBox_balanced`.
  - Section 2.3 (lines 155–162): `hartEstimator_orthogonal_equivariant`.
  - Section 4.3 (lines 293–303): `IsIsotropicFrame`, `isIsotropicFrame_of_multiAxis`,
    `multiVectorCentralDiff`, `multiVectorSquireTrapp`, `tendsto_multiVectorCentralDiff`,
    `tendsto_multiVectorSquireTrapp`, `multiVectorSquireTrapp_quadratic`,
    `isIsotropicFrame_orthogonal_map`.
-/

@[expose] public section

open Filter Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2312_00228

/-! ### 1. Hart's Multisample Fractal Gradient Estimator & Antialiasing (Sections 2.2 & 2.3) -/

section HartMultisample

/-- Inside-outside black-box indicator function for a region $S \subseteq \mathbb{R}^n$:
evaluates to $b$ if $\mathbf{p} \in S$ (inside) and $a$ if $\mathbf{p} \notin S$ (outside). -/
noncomputable def hartBlackBox {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if p ∈ S then b else a

/-- Evaluation of `hartBlackBox` at an inside point $\mathbf{p} \in S$. -/
@[simp, grind =]
theorem hartBlackBox_of_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (a b : ℝ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ S) :
    hartBlackBox S a b p = b := by
  classical
  simp only [hartBlackBox, hp, ↓reduceIte]

/-- Evaluation of `hartBlackBox` at an outside point $\mathbf{p} \notin S$. -/
@[simp, grind =]
theorem hartBlackBox_of_notMem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (a b : ℝ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∉ S) :
    hartBlackBox S a b p = a := by
  classical
  simp only [hartBlackBox, hp, ↓reduceIte]

/-- Hart's multisample gradient/normal estimator
$\sum_{k=0}^{K-1} F(\mathbf{p}_0 + \vec{\mathbf{n}}_k) \vec{\mathbf{n}}_k$. -/
noncomputable def hartEstimator {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ k : Fin K, F (p₀ + dirs k) • dirs k

/-- Pointwise evaluation of `hartEstimator`. -/
@[simp, grind =]
theorem hartEstimator_apply {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) :
    hartEstimator F p₀ dirs = ∑ k : Fin K, F (p₀ + dirs k) • dirs k :=
  rfl

/-- Decomposition of `hartEstimator (hartBlackBox S a b)` into outside and inside sample
contributions. -/
theorem hartEstimator_blackBox_eq {n K : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    [DecidablePred (· ∈ S)] (a b : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) :
    hartEstimator (hartBlackBox S a b) p₀ dirs =
      a • (∑ k ∈ Finset.univ.filter (fun k ↦ p₀ + dirs k ∉ S), dirs k) +
      b • (∑ k ∈ Finset.univ.filter (fun k ↦ p₀ + dirs k ∈ S), dirs k) := by
  rw [hartEstimator_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ p₀ + dirs k ∈ S)]
  rw [add_comm, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hartBlackBox_of_notMem a b (Finset.mem_filter.mp hk).2]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hartBlackBox_of_mem a b (Finset.mem_filter.mp hk).2]

/-- Tangential cancellation for balanced sample sets ($\sum_{k=0}^{K-1} \vec{\mathbf{n}}_k = 0$):
Hart's estimator on `hartBlackBox S a b` reduces to $(a - b)$ times the sum of outside sample
vectors, so its direction is independent of the choice of $a > b$. -/
theorem hartEstimator_blackBox_balanced {n K : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    [DecidablePred (· ∈ S)] (a b : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n))
    (hbal : ∑ k : Fin K, dirs k = 0) :
    hartEstimator (hartBlackBox S a b) p₀ dirs =
      (a - b) • (∑ k ∈ Finset.univ.filter (fun k ↦ p₀ + dirs k ∉ S), dirs k) := by
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ p₀ + dirs k ∈ S) dirs
  rw [hbal] at hpart
  have hin : ∑ k ∈ Finset.univ.filter (fun k ↦ p₀ + dirs k ∈ S), dirs k =
      -(∑ k ∈ Finset.univ.filter (fun k ↦ p₀ + dirs k ∉ S), dirs k) :=
    eq_neg_of_add_eq_zero_left hpart
  rw [hartEstimator_blackBox_eq S a b p₀ dirs, hin, smul_neg, sub_smul, sub_eq_add_neg]

/-- $O(n)$ antialiasing equivariance (Section 2.3): rotating all sample directions via
$\vec{\mathbf{n}}_k \leftarrow R \vec{\mathbf{n}}_k$ for $R \in O(n)$ preserves unit norms and
rotates Hart's estimator equivariantly. -/
theorem hartEstimator_orthogonal_equivariant {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∀ k : Fin K, ‖R (dirs k)‖ = ‖dirs k‖) ∧
    hartEstimator (fun p ↦ F (p₀ + R.symm (p - p₀))) p₀ (fun k ↦ R (dirs k)) =
      R (hartEstimator F p₀ dirs) := by
  refine ⟨fun k ↦ R.norm_map (dirs k), ?_⟩
  rw [hartEstimator_apply, hartEstimator_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : p₀ + R.symm ((p₀ + R (dirs k)) - p₀) = p₀ + dirs k := by
    simp only [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
  rw [harg, map_smul]

end HartMultisample

/-! ### 2. Multi-Vector Gradient Estimators & Isotropic Unit Frames (Section 4.3) -/

section MultiVector

/-- A finite family of $K$ vectors $\{\vec{\mathbf{n}}_k\}_{k=0}^{K-1}$ in $\mathbb{R}^n$ is
*isotropic* (a tight frame with frame constant $K/n$) if
$\sum_{k=0}^{K-1} \langle v, \vec{\mathbf{n}}_k \rangle \vec{\mathbf{n}}_k = \frac{K}{n} v$
for every $v \in \mathbb{R}^n$. -/
def IsIsotropicFrame {n K : ℕ} (dirs : Fin K → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n),
    ∑ k : Fin K, ⟪v, dirs k⟫ • dirs k = ((K : ℝ) / (n : ℝ)) • v

/-- Definitional unfolding of `IsIsotropicFrame`. -/
@[simp, grind =]
theorem isIsotropicFrame_iff {n K : ℕ} (dirs : Fin K → EuclideanSpace ℝ (Fin n)) :
    IsIsotropicFrame dirs ↔
      ∀ v : EuclideanSpace ℝ (Fin n),
        ∑ k : Fin K, ⟪v, dirs k⟫ • dirs k = ((K : ℝ) / (n : ℝ)) • v :=
  Iff.rfl

/-- Every multi-axis collection
$\{M_k(\vec{\mathbf{n}}_j)\}_{k \in \mathrm{Fin}\,K, j \in \mathrm{Fin}\,n}$
formed by $K > 0$ orthogonal frames in $\mathbb{R}^n$ ($n > 0$) is an isotropic frame of size
$K \cdot n$. -/
theorem isIsotropicFrame_of_multiAxis {n K : ℕ} (hn : 0 < n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) :
    IsIsotropicFrame (fun p : Fin (K * n) ↦
      let q := finProdFinEquiv.symm p
      M q.1 (b q.2)) := by
  intro v
  have hreindex :
      (∑ p : Fin (K * n),
        ⟪v, M (finProdFinEquiv.symm p).1 (b (finProdFinEquiv.symm p).2)⟫ •
          M (finProdFinEquiv.symm p).1 (b (finProdFinEquiv.symm p).2)) =
      ∑ k : Fin K, ∑ j : Fin n, ⟪v, M k (b j)⟫ • M k (b j) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [hreindex]
  have hframe : ∀ k : Fin K, ∑ j : Fin n, ⟪v, M k (b j)⟫ • M k (b j) = v := fun k ↦ by
    simpa only [OrthonormalBasis.map_apply] using gradient_eq_sum_orthonormalBasis (b.map (M k)) v
  simp only [hframe, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Unnormalized multi-vector central finite-difference gradient sum
$\sum_{k=0}^{K-1} D^{\mathrm{FD}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_k) \vec{\mathbf{n}}_k$. -/
noncomputable def multiVectorCentralDiffSum {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ k : Fin K, dirCentralDiff F p₀ (dirs k) h • dirs k

/-- Pointwise evaluation of `multiVectorCentralDiffSum`. -/
@[simp, grind =]
theorem multiVectorCentralDiffSum_apply {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    multiVectorCentralDiffSum F p₀ dirs h =
      ∑ k : Fin K, dirCentralDiff F p₀ (dirs k) h • dirs k :=
  rfl

/-- Normalized multi-vector central finite-difference gradient estimator
$\frac{n}{K}\sum_{k=0}^{K-1} D^{\mathrm{FD}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_k)
\vec{\mathbf{n}}_k$. -/
noncomputable def multiVectorCentralDiff {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ((K : ℝ) / (n : ℝ))⁻¹ • multiVectorCentralDiffSum F p₀ dirs h

/-- Pointwise evaluation of `multiVectorCentralDiff`. -/
@[simp, grind =]
theorem multiVectorCentralDiff_apply {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    multiVectorCentralDiff F p₀ dirs h =
      ((K : ℝ) / (n : ℝ))⁻¹ • multiVectorCentralDiffSum F p₀ dirs h :=
  rfl

/-- Unnormalized multi-vector Squire–Trapp complex-step gradient sum
$\sum_{k=0}^{K-1} D^{\mathrm{ST}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_k) \vec{\mathbf{n}}_k$. -/
noncomputable def multiVectorSquireTrappSum {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ k : Fin K, dirSquireTrapp F p₀ (dirs k) h • dirs k

/-- Pointwise evaluation of `multiVectorSquireTrappSum`. -/
@[simp, grind =]
theorem multiVectorSquireTrappSum_apply {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    multiVectorSquireTrappSum F p₀ dirs h =
      ∑ k : Fin K, dirSquireTrapp F p₀ (dirs k) h • dirs k :=
  rfl

/-- Normalized multi-vector Squire–Trapp complex-step gradient estimator
$\frac{n}{K}\sum_{k=0}^{K-1} D^{\mathrm{ST}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_k)
\vec{\mathbf{n}}_k$. -/
noncomputable def multiVectorSquireTrapp {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ((K : ℝ) / (n : ℝ))⁻¹ • multiVectorSquireTrappSum F p₀ dirs h

/-- Pointwise evaluation of `multiVectorSquireTrapp`. -/
@[simp, grind =]
theorem multiVectorSquireTrapp_apply {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n)) (dirs : Fin K → EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    multiVectorSquireTrapp F p₀ dirs h =
      ((K : ℝ) / (n : ℝ))⁻¹ • multiVectorSquireTrappSum F p₀ dirs h :=
  rfl

private lemma tendsto_sum_univ {ι α E : Type*} [Fintype ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {l : Filter α} {f : ι → α → E} {g : ι → E}
    (hf : ∀ i : ι, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i : ι, f i x) l (𝓝 (∑ i : ι, g i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

/-- Convergence of `multiVectorCentralDiff F p₀ dirs h` to $g = \nabla F(\mathbf{p}_0)$ as
$h \to 0$ ($h \ne 0$) for any isotropic frame `dirs` ($n > 0, K > 0$). -/
theorem tendsto_multiVectorCentralDiff {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {p₀ g : EuclideanSpace ℝ (Fin n)}
    {dirs : Fin K → EuclideanSpace ℝ (Fin n)} (hiso : IsIsotropicFrame dirs)
    (hF : HasGradientAt F g p₀) :
    Tendsto (multiVectorCentralDiff F p₀ dirs) (𝓝[≠] 0) (𝓝 g) := by
  have hsum : Tendsto (multiVectorCentralDiffSum F p₀ dirs) (𝓝[≠] 0)
      (𝓝 (∑ k : Fin K, ⟪g, dirs k⟫ • dirs k)) :=
    tendsto_sum_univ fun k ↦ (tendsto_dirCentralDiff hF).smul_const (dirs k)
  rw [hiso g] at hsum
  have hscaled := hsum.const_smul (((K : ℝ) / (n : ℝ))⁻¹)
  have hne : (K : ℝ) / (n : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hK.ne') (Nat.cast_ne_zero.mpr hn.ne')
  have hlim : ((K : ℝ) / (n : ℝ))⁻¹ • (((K : ℝ) / (n : ℝ)) • g) = g := by
    rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
  rwa [hlim] at hscaled

/-- Convergence of `multiVectorSquireTrapp F p₀ dirs h` to $g = \nabla F(\mathbf{p}_0)$ as
$h \to 0$ ($h \ne 0$) for any isotropic frame `dirs` ($n > 0, K > 0$). -/
theorem tendsto_multiVectorSquireTrapp {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {F : EuclideanSpace ℂ (Fin n) → ℂ} {p₀ g : EuclideanSpace ℝ (Fin n)}
    {dirs : Fin K → EuclideanSpace ℝ (Fin n)} (hiso : IsIsotropicFrame dirs)
    (hreal : (F (realToComplexVec p₀)).im = 0)
    (hF : HasGradientAt F (realToComplexVec g) (realToComplexVec p₀)) :
    Tendsto (multiVectorSquireTrapp F p₀ dirs) (𝓝[≠] 0) (𝓝 g) := by
  have hsum : Tendsto (multiVectorSquireTrappSum F p₀ dirs) (𝓝[≠] 0)
      (𝓝 (∑ k : Fin K, ⟪g, dirs k⟫ • dirs k)) :=
    tendsto_sum_univ fun k ↦ (tendsto_dirSquireTrapp hreal hF).smul_const (dirs k)
  rw [hiso g] at hsum
  have hscaled := hsum.const_smul (((K : ℝ) / (n : ℝ))⁻¹)
  have hne : (K : ℝ) / (n : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hK.ne') (Nat.cast_ne_zero.mpr hn.ne')
  have hlim : ((K : ℝ) / (n : ℝ))⁻¹ • (((K : ℝ) / (n : ℝ)) • g) = g := by
    rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
  rwa [hlim] at hscaled

/-- Exactness of `multiVectorSquireTrapp` on any general real quadratic form in $\mathbb{R}^n$
for any isotropic frame `dirs` ($n > 0, K > 0$) and any $h \ne 0$. -/
theorem multiVectorSquireTrapp_quadratic {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n)) {dirs : Fin K → EuclideanSpace ℝ (Fin n)}
    (hiso : IsIsotropicFrame dirs) (h : ℝ) (hh : h ≠ 0) :
    multiVectorSquireTrapp
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
        ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ dirs h =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * p₀ j + b i) := by
  let g : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * p₀ j + b i)
  have hdir : ∀ k : Fin K,
      dirSquireTrapp
        (fun z : EuclideanSpace ℂ (Fin n) ↦
          ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
          ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ (dirs k) h = ⟪g, dirs k⟫ := by
    intro k
    rw [dirSquireTrapp_quadratic A b c p₀ (dirs k) h hh, PiLp.inner_apply]
    have hg_apply : ∀ i : Fin n, g i = ∑ j : Fin n, (A i j + A j i) * p₀ j + b i := fun _ ↦ rfl
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hg_apply, mul_add,
      Finset.mul_sum, Finset.sum_add_distrib]
    simp_rw [mul_comm (b _)]
    congr 1
    rw [Finset.sum_comm (f := fun i j ↦ A i j * (p₀ i * dirs k j)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [multiVectorSquireTrapp_apply, multiVectorSquireTrappSum_apply]
  simp_rw [hdir]
  rw [hiso g, ← mul_smul]
  have hne : (K : ℝ) / (n : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hK.ne') (Nat.cast_ne_zero.mpr hn.ne')
  rw [inv_mul_cancel₀ hne, one_smul]

/-- $O(n)$ equivariance of `IsIsotropicFrame`: rotating an isotropic frame by any
$R : \mathbb{R}^n \simeqₗᵢ[\mathbb{R}] \mathbb{R}^n$ preserves isotropy. -/
theorem isIsotropicFrame_orthogonal_map {n K : ℕ}
    {dirs : Fin K → EuclideanSpace ℝ (Fin n)} (hiso : IsIsotropicFrame dirs)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsIsotropicFrame (fun k ↦ R (dirs k)) := by
  intro v
  have hinner : ∀ k : Fin K, ⟪v, R (dirs k)⟫ = ⟪R.symm v, dirs k⟫ := fun k ↦ by
    calc
      ⟪v, R (dirs k)⟫ = ⟪R (R.symm v), R (dirs k)⟫ := by rw [R.apply_symm_apply]
      _ = ⟪R.symm v, dirs k⟫ := R.inner_map_map (R.symm v) (dirs k)
  simp_rw [hinner, ← map_smul, ← map_sum]
  rw [hiso (R.symm v), map_smul, LinearIsometryEquiv.apply_symm_apply]

end MultiVector

end Papers.arxiv_2312_00228

end

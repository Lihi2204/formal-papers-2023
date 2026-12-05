module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06769.Model

/-!
# Multi-Battery Containment Conditions (Section IV-A)

This module formalizes Section IV-A (`\label{sec:approx_cont}`: Approximating the Containment
Condition $\mathbb{B} \subseteq \mathbb{U}$) of `arXiv:2304.06769v1`:

1. **Proposition 2**: sufficient condition for
   $\mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k \subseteq \mathbb{U}$ via individual
   affine containment constraints $\gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \mathbb{B}_k
   \subseteq \mathbb{U}_i$ with $\mu = \sum_{i \in \mathcal{N}} \gamma_i$ and
   $\sigma_k I_T = \sum_{i \in \mathcal{N}} \Gamma_{k,i}$
   (`multiBatterySet_subset_of_individual_containment`).
2. **Lemma 3**: necessary and sufficient dual linear
   feasibility conditions for AH-polytope containment (`Matrix.affineMatrixPolyhedron`) inside an
   H-polytope (`ahPolytope_subset_matrixPolyhedron_iff`,
   `singleton_add_mulVec_subset_matrixPolyhedron_iff`).
3. **Product base set & Theorem 4**: block-diagonal product base
   H-polytope $\bar{\mathbb{B}}$ (`productBaseSet`), horizontal matrix concatenation
   $\bar{\Gamma}_i = [\Gamma_{1,i} \dots \Gamma_{K,i}]$ (`horizStackMatrices`), the AH-polytope
   identity $\gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \mathbb{B}_k =
   \gamma_i + \bar{\Gamma}_i \bar{\mathbb{B}}$ (`vadd_sum_image_baseSet_eq_productBaseSet`),
   necessary-and-sufficient individual containment equivalence
   (`individual_containment_iff_exists_lambda`), and Theorem 4 sufficiency
   (`multiBatterySet_subset_of_linear_feasibility`).

## Main declarations

- `Papers.arxiv_2304_06769.multiBatterySet_subset_of_individual_containment`
- `Papers.arxiv_2304_06769.ahPolytope_subset_matrixPolyhedron_iff`
- `Papers.arxiv_2304_06769.horizStackMatrices`, `Papers.arxiv_2304_06769.productBaseSet`,
  `Papers.arxiv_2304_06769.vadd_sum_image_baseSet_eq_productBaseSet`,
  `Papers.arxiv_2304_06769.individual_containment_iff_exists_lambda`,
  `Papers.arxiv_2304_06769.multiBatterySet_subset_of_linear_feasibility`

## Source correspondence

- `Approximation.tex`: Section IV-A,
  Proposition 2 (`\label{prop:ind_cont}`,
  Eqs. `\label{eq:B_inclusion_1}`–`\label{eq:B_inclusion_3}`),
  Lemma 3 (`\label{lem:ah-polytope containment}`,
  Eqs. `\label{eq:inner cond 1}`–`\label{eq:inner cond 3}`), and
  Theorem 4 (`\label{thm:Bi_in_Ui}`, Eqs. `\label{eq:sum_AH_in_H_a}`–`\label{eq:sum_AH_in_H_3}`).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2304_06769

section Containment

/-- **Proposition 2.**
It holds that $\mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k \subseteq \mathbb{U}$ if there
exist $\gamma_i \in \mathbb{R}^T$ and $\Gamma_{k,i} \in \mathbb{R}^{T \times T}$ for
$i \in \mathcal{N}$ and $k \in \mathcal{K}$ such that:
1. $\mu = \sum_{i \in \mathcal{N}} \gamma_i$,
2. $\sigma_k I_T = \sum_{i \in \mathcal{N}} \Gamma_{k,i}$ for all $k \in \mathcal{K}$,
3. $\gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \mathbb{B}_k \subseteq \mathbb{U}_i$ for all
   $i \in \mathcal{N}$. -/
theorem multiBatterySet_subset_of_individual_containment {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} (δ : ℝ) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ) (γ : ι → Fin T → ℝ)
    (Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (hμ : μ = ∑ i : ι, γ i)
    (hσ : ∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i : ι, Γ k i)
    (hcont : ∀ i : ι,
      ({γ i} + ∑ k : κ, (Γ k i).mulVec '' flexibilityPolytope δ (b k)) ⊆
        flexibilityPolytope δ (h i)) :
    multiBatterySet δ b μ σ ⊆ aggregateFlexibilitySet δ h := by
  intro u hu
  rcases mem_multiBatterySet_iff.mp hu with ⟨uTilde, huTilde, rfl⟩
  rw [mem_aggregateFlexibilitySet_iff]
  refine ⟨fun i ↦ γ i + ∑ k : κ, Γ k i *ᵥ uTilde k, fun i ↦ ?_, ?_⟩
  · apply hcont i
    rw [Set.singleton_add, mem_image]
    refine ⟨∑ k : κ, Γ k i *ᵥ uTilde k, ?_, rfl⟩
    refine (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ (Γ k i).mulVec '' flexibilityPolytope δ (b k)) _).mpr ?_
    exact ⟨fun k ↦ Γ k i *ᵥ uTilde k, fun k _ ↦ ⟨uTilde k, huTilde k, rfl⟩, rfl⟩
  · rw [Finset.sum_add_distrib, ← hμ]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrArg (fun M : Matrix (Fin T) (Fin T) ℝ ↦ M *ᵥ uTilde k) (hσ k)
    simpa [smul_mulVec, one_mulVec, sum_mulVec] using hk.symm

/-- Equivalence between `{γ} + Γ.mulVec '' Matrix.matrixPolyhedron Hx hx` and the canonical
`Matrix.affineMatrixPolyhedron Hx hx Γ γ`. -/
theorem singleton_add_image_mulVec_eq_affineMatrixPolyhedron {mx nx ny : Type*}
    [Fintype nx] (Hx : Matrix mx nx ℝ) (hx : mx → ℝ)
    (γ : ny → ℝ) (Γ : Matrix ny nx ℝ) :
    {γ} + Γ.mulVec '' Matrix.matrixPolyhedron Hx hx =
      Matrix.affineMatrixPolyhedron Hx hx Γ γ := by
  ext y
  rw [Set.singleton_add, Matrix.affineMatrixPolyhedron_def]
  simp only [mem_image, Matrix.mem_matrixPolyhedron_iff]
  constructor
  · rintro ⟨w, ⟨x, hx_mem, rfl⟩, rfl⟩
    exact ⟨x, hx_mem, add_comm (Γ *ᵥ x) γ⟩
  · rintro ⟨x, hx_mem, rfl⟩
    exact ⟨Γ *ᵥ x, ⟨x, hx_mem, rfl⟩, add_comm γ (Γ *ᵥ x)⟩

/-- **Lemma 3.**
Let $\mathbb{X} = \{x \in \mathbb{R}^{n_x} \mid H_x x \le h_x\}$ and
$\mathbb{Y} = \{y \in \mathbb{R}^{n_y} \mid H_y y \le h_y\}$, where $\mathbb{X}$ is nonempty.
Given $\gamma \in \mathbb{R}^{n_y}$ and $\Gamma \in \mathbb{R}^{n_y \times n_x}$, the
AH-polytope `Matrix.affineMatrixPolyhedron Hx hx Γ γ` ($\gamma + \Gamma \mathbb{X}$) is
contained in $\mathbb{Y}$ if and only if there exists a matrix
$\Lambda \in \mathbb{R}^{m_y \times m_x}$ such that:
1. $\Lambda \ge 0$,
2. $\Lambda H_x = H_y \Gamma$,
3. $\Lambda h_x \le h_y - H_y \gamma$. -/
theorem ahPolytope_subset_matrixPolyhedron_iff {mx nx my ny : Type*}
    [Fintype mx] [Fintype nx] [Fintype ny]
    {Hx : Matrix mx nx ℝ} {hx : mx → ℝ} (hne : (Matrix.matrixPolyhedron Hx hx).Nonempty)
    (Hy : Matrix my ny ℝ) (hy : my → ℝ) (γ : ny → ℝ) (Γ : Matrix ny nx ℝ) :
    (Matrix.affineMatrixPolyhedron Hx hx Γ γ ⊆ Matrix.matrixPolyhedron Hy hy) ↔
      ∃ Λ : Matrix my mx ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * Hx = Hy * Γ ∧ Λ *ᵥ hx ≤ hy - Hy *ᵥ γ := by
  have hsub :
      (Matrix.affineMatrixPolyhedron Hx hx Γ γ ⊆ Matrix.matrixPolyhedron Hy hy) ↔
        ∀ x ∈ Matrix.matrixPolyhedron Hx hx, γ + Γ *ᵥ x ∈ Matrix.matrixPolyhedron Hy hy := by
    rw [Matrix.affineMatrixPolyhedron_def]
    constructor
    · intro h x hx_mem
      rw [add_comm]
      exact h ⟨x, hx_mem, rfl⟩
    · rintro h _ ⟨x, hx_mem, rfl⟩
      dsimp only
      rw [add_comm]
      exact h x hx_mem
  rw [hsub, Matrix.forall_mem_matrixPolyhedron_add_mulVec_mem_matrixPolyhedron_iff hne Hy hy γ Γ]
  refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [add_comm, ← le_sub_iff_add_le]

/-- Set-addition form of **Lemma 3**:
`{γ} + Γ.mulVec '' Matrix.matrixPolyhedron Hx hx ⊆ Matrix.matrixPolyhedron Hy hy`. -/
theorem singleton_add_mulVec_subset_matrixPolyhedron_iff {mx nx my ny : Type*}
    [Fintype mx] [Fintype nx] [Fintype ny]
    {Hx : Matrix mx nx ℝ} {hx : mx → ℝ} (hne : (Matrix.matrixPolyhedron Hx hx).Nonempty)
    (Hy : Matrix my ny ℝ) (hy : my → ℝ) (γ : ny → ℝ) (Γ : Matrix ny nx ℝ) :
    ({γ} + Γ.mulVec '' Matrix.matrixPolyhedron Hx hx ⊆ Matrix.matrixPolyhedron Hy hy) ↔
      ∃ Λ : Matrix my mx ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * Hx = Hy * Γ ∧ Λ *ᵥ hx ≤ hy - Hy *ᵥ γ := by
  rw [singleton_add_image_mulVec_eq_affineMatrixPolyhedron,
    ahPolytope_subset_matrixPolyhedron_iff hne]

/-- Horizontal block concatenation $\bar{\Gamma}_i := \begin{bmatrix} \Gamma_{1,i} & \dots &
\Gamma_{K,i} \end{bmatrix}$ from the proof of Theorem 4 (`Approximation.tex`, line 68). -/
def horizStackMatrices {κ m n R : Type*} (Γ : κ → Matrix m n R) : Matrix m (κ × n) R :=
  Matrix.of fun i p ↦ Γ p.1 i p.2

/-- Definitional equality for `horizStackMatrices`. -/
lemma horizStackMatrices_def {κ m n R : Type*} (Γ : κ → Matrix m n R) :
    horizStackMatrices Γ = Matrix.of fun i p ↦ Γ p.1 i p.2 := by
  rfl

@[simp, grind =]
lemma horizStackMatrices_apply {κ m n R : Type*} (Γ : κ → Matrix m n R) (i : m) (p : κ × n) :
    horizStackMatrices Γ i p = Γ p.1 i p.2 := by
  rfl

/-- Action of `horizStackMatrices Γ` on a stacked vector `Matrix.stackVec u`:
$\bar{\Gamma}_i \bar{u} = \sum_{k \in \mathcal{K}} \Gamma_{k,i} \tilde{u}_k$. -/
theorem horizStackMatrices_mulVec_stackVec {κ m n R : Type*} [CommSemiring R]
    [Fintype κ] [Fintype n] (Γ : κ → Matrix m n R) (u : κ → n → R) :
    horizStackMatrices Γ *ᵥ Matrix.stackVec u = ∑ k : κ, Γ k *ᵥ u k := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-- The block-diagonal product base H-polytope
$\bar{\mathbb{B}} := \{\bar{u} \in \mathbb{R}^{KT} \mid \mathrm{diag}(H, \dots, H)\bar{u} \le
(b_1, \dots, b_K)\}$ from the proof of Theorem 4 (`Approximation.tex`, line 68). -/
def productBaseSet {κ : Type*} [Fintype κ] [DecidableEq κ] {T : ℕ}
    (δ : ℝ) (b : κ → Fin 4 × Fin T → ℝ) : Set (κ × Fin T → ℝ) :=
  Matrix.matrixPolyhedron
    (Matrix.blockDiagRepeat (κ := κ) (batteryMatrix T δ))
    (Matrix.stackVec b)

/-- Definitional equality for `productBaseSet`. -/
lemma productBaseSet_def {κ : Type*} [Fintype κ] [DecidableEq κ] {T : ℕ}
    (δ : ℝ) (b : κ → Fin 4 × Fin T → ℝ) :
    productBaseSet δ b =
      Matrix.matrixPolyhedron
        (Matrix.blockDiagRepeat (κ := κ) (batteryMatrix T δ))
        (Matrix.stackVec b) := by
  rfl

/-- A stacked vector `Matrix.stackVec u` belongs to `productBaseSet δ b` if and only if each block
`u k` belongs to the base set $\mathbb{B}_k = \mathrm{flexibilityPolytope}\ \delta\ (b_k)$. -/
theorem stackVec_mem_productBaseSet_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {T : ℕ}
    {δ : ℝ} {b : κ → Fin 4 × Fin T → ℝ} {u : κ → Fin T → ℝ} :
    Matrix.stackVec u ∈ productBaseSet δ b ↔
      ∀ k : κ, u k ∈ flexibilityPolytope δ (b k) := by
  simp only [productBaseSet_def, mem_matrixPolyhedron_iff, mem_flexibilityPolytope_iff,
    Matrix.blockDiagRepeat_mulVec_stackVec, Pi.le_def, Prod.forall, Matrix.stackVec_apply]

/-- If every base set $\mathbb{B}_k$ is nonempty, then the product base set $\bar{\mathbb{B}}$ is
nonempty. -/
theorem productBaseSet_nonempty {κ : Type*} [Fintype κ] [DecidableEq κ] {T : ℕ}
    {δ : ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    (hne : ∀ k : κ, (flexibilityPolytope δ (b k)).Nonempty) :
    (productBaseSet δ b).Nonempty := by
  choose u hu using hne
  exact ⟨Matrix.stackVec u, stackVec_mem_productBaseSet_iff.mpr hu⟩

/-- **AH-polytope reformulation in the proof of Theorem 4 (`Approximation.tex`, lines 64–68):**
$$\gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \mathbb{B}_k =
\gamma_i + \bar{\Gamma}_i \bar{\mathbb{B}}.$$ -/
theorem vadd_sum_image_baseSet_eq_productBaseSet {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : ℕ} (δ : ℝ) (b : κ → Fin 4 × Fin T → ℝ) (γi : Fin T → ℝ)
    (Γi : κ → Matrix (Fin T) (Fin T) ℝ) :
    {γi} + (∑ k : κ, (Γi k).mulVec '' flexibilityPolytope δ (b k)) =
      {γi} + (horizStackMatrices Γi).mulVec '' productBaseSet δ b := by
  ext u
  simp only [Set.singleton_add, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ (Γi k).mulVec '' flexibilityPolytope δ (b k)) w).mp hw with ⟨g, hg, rfl⟩
    choose uTilde huTilde hgu using fun k ↦ hg k (Finset.mem_univ k)
    refine ⟨∑ k : κ, g k, ⟨Matrix.stackVec uTilde,
      stackVec_mem_productBaseSet_iff.mpr huTilde, ?_⟩, rfl⟩
    rw [horizStackMatrices_mulVec_stackVec]
    exact Finset.sum_congr rfl fun k _ ↦ hgu k
  · rintro ⟨w, ⟨uBar, huBar, rfl⟩, rfl⟩
    let uTilde : κ → Fin T → ℝ := (Matrix.stackVecLinearEquiv κ (Fin T) ℝ).symm uBar
    have huBar_eq : Matrix.stackVec uTilde = uBar :=
      (Matrix.stackVecLinearEquiv κ (Fin T) ℝ).apply_symm_apply uBar
    have huTilde : ∀ k : κ, uTilde k ∈ flexibilityPolytope δ (b k) :=
      stackVec_mem_productBaseSet_iff.mp (huBar_eq.symm ▸ huBar)
    rw [← huBar_eq, horizStackMatrices_mulVec_stackVec]
    refine ⟨∑ k : κ, Γi k *ᵥ uTilde k, ?_, rfl⟩
    refine (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ (Γi k).mulVec '' flexibilityPolytope δ (b k)) _).mpr ?_
    exact ⟨fun k ↦ Γi k *ᵥ uTilde k, fun k _ ↦ ⟨uTilde k, huTilde k, rfl⟩, rfl⟩

/-- Canonical `Matrix.affineMatrixPolyhedron` expression for
$\gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \mathbb{B}_k$. -/
theorem vadd_sum_image_baseSet_eq_affineMatrixPolyhedron {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : ℕ} (δ : ℝ) (b : κ → Fin 4 × Fin T → ℝ) (γi : Fin T → ℝ)
    (Γi : κ → Matrix (Fin T) (Fin T) ℝ) :
    {γi} + (∑ k : κ, (Γi k).mulVec '' flexibilityPolytope δ (b k)) =
      Matrix.affineMatrixPolyhedron
        (Matrix.blockDiagRepeat (κ := κ) (batteryMatrix T δ))
        (Matrix.stackVec b) (horizStackMatrices Γi) γi := by
  rw [vadd_sum_image_baseSet_eq_productBaseSet, productBaseSet_def,
    singleton_add_image_mulVec_eq_affineMatrixPolyhedron]

/-- **Necessary and sufficient individual containment characterization from the proof of
Theorem 4 (`Approximation.tex`, line 69).**
Assuming every base set $\mathbb{B}_k$ is nonempty, the containment
$\gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \mathbb{B}_k \subseteq \mathbb{U}_i$ holds if and
only if there exist nonnegative matrices $\Lambda_{k,i} \in \mathbb{R}^{4T \times 4T}$ for
$k \in \mathcal{K}$ satisfying $\Lambda_{k,i} H = H \Gamma_{k,i}$ and
$\sum_{k \in \mathcal{K}} \Lambda_{k,i} b_k \le h_i - H \gamma_i$. -/
theorem individual_containment_iff_exists_lambda {κ : Type*} [Fintype κ] {T : ℕ}
    (δ : ℝ) {b : κ → Fin 4 × Fin T → ℝ}
    (hne : ∀ k : κ, (flexibilityPolytope δ (b k)).Nonempty)
    (hi : Fin 4 × Fin T → ℝ) (γi : Fin T → ℝ) (Γi : κ → Matrix (Fin T) (Fin T) ℝ) :
    ({γi} + (∑ k : κ, (Γi k).mulVec '' flexibilityPolytope δ (b k)) ⊆
      flexibilityPolytope δ hi) ↔
      ∃ Λi : κ → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ,
        (∀ k p q, 0 ≤ Λi k p q) ∧
        (∀ k, Λi k * batteryMatrix T δ = batteryMatrix T δ * Γi k) ∧
        (∑ k : κ, Λi k *ᵥ b k) ≤ hi - batteryMatrix T δ *ᵥ γi := by
  classical
  rw [vadd_sum_image_baseSet_eq_productBaseSet, productBaseSet_def, flexibilityPolytope_def,
    singleton_add_mulVec_subset_matrixPolyhedron_iff (productBaseSet_nonempty hne)]
  constructor
  · rintro ⟨ΛBar, hΛ_nonneg, hΛ_eq, hΛ_le⟩
    refine ⟨fun k ↦ Matrix.of (fun p q ↦ ΛBar p (k, q)),
      fun k p q ↦ hΛ_nonneg p (k, q), fun k ↦ ?_, ?_⟩
    · ext p s
      have hps := congrFun (congrFun hΛ_eq p) (k, s)
      simp only [Matrix.mul_apply, Matrix.blockDiagRepeat_apply, mul_ite,
        mul_zero, horizStackMatrices_apply, of_apply] at hps ⊢
      rw [Fintype.sum_prod_type] at hps
      rw [← hps, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hk']
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    · intro p
      have hp := hΛ_le p
      simp only [Finset.sum_apply, mulVec, dotProduct, Matrix.stackVec_apply, of_apply] at hp ⊢
      rwa [Fintype.sum_prod_type] at hp
  · rintro ⟨Λi, hΛ_nonneg, hΛ_eq, hΛ_le⟩
    refine ⟨horizStackMatrices Λi, fun p q ↦ hΛ_nonneg q.1 p q.2, ?_, ?_⟩
    · ext p ⟨k, s⟩
      have hps := congrFun (congrFun (hΛ_eq k) p) s
      simp only [Matrix.mul_apply, horizStackMatrices_apply,
        Matrix.blockDiagRepeat_apply, mul_ite, mul_zero] at hps ⊢
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simpa using hps
      · intro k' _ hk'
        simp [hk']
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    · intro p
      have hp := hΛ_le p
      simpa only [horizStackMatrices_mulVec_stackVec, Finset.sum_apply] using hp

/-- **Theorem 4.**
It holds that $\mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k \subseteq \mathbb{U}$ if there
exist $\Lambda_{k,i} \in \mathbb{R}^{4T \times 4T}$, $\gamma_i \in \mathbb{R}^T$, and
$\Gamma_{k,i} \in \mathbb{R}^{T \times T}$ for $i \in \mathcal{N}$ and $k \in \mathcal{K}$ such
that:
1. $\mu = \sum_{i \in \mathcal{N}} \gamma_i$,
2. $\sigma_k I_T = \sum_{i \in \mathcal{N}} \Gamma_{k,i}$ for all $k \in \mathcal{K}$,
3. $\Lambda_{k,i} \ge 0$ for all $k \in \mathcal{K}, i \in \mathcal{N}$,
4. $\Lambda_{k,i} H = H \Gamma_{k,i}$ for all $k \in \mathcal{K}, i \in \mathcal{N}$,
5. $\sum_{k \in \mathcal{K}} \Lambda_{k,i} b_k \le h_i - H \gamma_i$ for all $i \in \mathcal{N}$. -/
theorem multiBatterySet_subset_of_linear_feasibility {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} (δ : ℝ) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ)
    (Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)
    (γ : ι → Fin T → ℝ) (Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (hμ : μ = ∑ i : ι, γ i)
    (hσ : ∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i : ι, Γ k i)
    (hΛ_nonneg : ∀ k i p q, 0 ≤ Λ k i p q)
    (hΛH : ∀ k i, Λ k i * batteryMatrix T δ = batteryMatrix T δ * Γ k i)
    (hΛb : ∀ i : ι, (∑ k : κ, Λ k i *ᵥ b k) ≤ h i - batteryMatrix T δ *ᵥ γ i) :
    multiBatterySet δ b μ σ ⊆ aggregateFlexibilitySet δ h := by
  refine multiBatterySet_subset_of_individual_containment δ h b μ σ γ Γ hμ hσ fun i ↦ ?_
  intro u hu
  rw [Set.singleton_add, mem_image] at hu
  rcases hu with ⟨w, hw, rfl⟩
  rcases (mem_finset_sum_set_iff Finset.univ
    (fun k ↦ (Γ k i).mulVec '' flexibilityPolytope δ (b k)) w).mp hw with ⟨g, hg, rfl⟩
  choose uTilde huTilde hgu using fun k ↦ hg k (Finset.mem_univ k)
  rw [mem_flexibilityPolytope_iff, mulVec_add, mulVec_sum]
  intro p
  have hterm : ∀ k : κ,
      (batteryMatrix T δ *ᵥ g k) p ≤ (Λ k i *ᵥ b k) p := by
    intro k
    rw [← hgu k, mulVec_mulVec, ← hΛH k i, ← mulVec_mulVec]
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun q _ ↦
      mul_le_mul_of_nonneg_left (mem_flexibilityPolytope_iff.mp (huTilde k) q) (hΛ_nonneg k i p q)
  have hsum_le :
      (∑ k : κ, (batteryMatrix T δ *ᵥ g k) p) ≤ ∑ k : κ, (Λ k i *ᵥ b k) p :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hbi := hΛb i p
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hbi ⊢
  linarith

end Containment

end Papers.arxiv_2304_06769

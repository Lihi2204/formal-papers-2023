module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2301_13177.UnivariateRKHS
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Tensor-Product Subspaces $H_{\mathbf{u}}$ and Product Weights

This module formalizes product weights $\boldsymbol{\gamma}$, active finite variable sets
$\mathcal{U}_{\boldsymbol{\gamma}}$, the finite-variate tensor-product RKHSs $H_{\mathbf{u}}$
and product eigenbases $\eta_{\mathbf{u}, \mathbf{j}}$, the solution operators
$S_{\mathbf{u}} : H_{\mathbf{u}} \to L^2(D^{\mathbf{u}}, \rho^{\mathbf{u}})$, and the spectral
decomposition and SVD of $S_{\mathbf{u}}$ and $W_{\mathbf{u}} = S_{\mathbf{u}}^* S_{\mathbf{u}}$
(`arXiv:2301.13177`, Sections 2.1 and 2.3).

## Main declarations

- `Papers.«arxiv-2301.13177».ProductWeights`, `weightSubset`, `ActiveSubsets`: decreasing product
  weights $1 \ge \gamma_1 \ge \gamma_2 \ge \dots \ge 0$ and $\mathcal{U}_{\boldsymbol{\gamma}}$.
- `Papers.«arxiv-2301.13177».prodKernel`, `SubspaceRKHS`, `subspaceLpEquiv`, `prodEtaBasis`:
  tensor-product kernel $k_{\mathbf{u}}$, RKHS $H_{\mathbf{u}}$, and product eigenbasis
  $\eta_{\mathbf{u}, \mathbf{j}}$.
- `Papers.«arxiv-2301.13177».subspaceSolOp`, `subspaceGramOp`, `barEta`: solution operator
  $S_{\mathbf{u}}$, Gram operator $W_{\mathbf{u}}$, and orthonormal $L^2$ basis
  $\bar{\eta}_{\mathbf{u}, \mathbf{j}}$.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.1
  (`subsed:weighted_fct_spaces`) and Section 2.3 (`\label{eq:ortho_Hu}`, `\label{eq:svd_Su}`,
  `\label{eq:etaBar}`).

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Product Weights and Active Finite Subsets -/

section ProductWeights

/-- Decreasing product weights $1 \ge \gamma_1 \ge \gamma_2 \ge \dots \ge 0$. -/
@[ext]
structure ProductWeights where
  /-- Univariate weight sequence $\gamma_j$. -/
  γ : ℕ+ → ℝ
  /-- Decreasing order $\gamma_i \ge \gamma_j$ for $i \le j$. -/
  γ_antitone : Antitone γ
  /-- Normalization $\gamma_1 \le 1$. -/
  γ_one_le : γ 1 ≤ 1
  /-- Non-negativity $0 \le \gamma_j$. -/
  γ_nonneg : ∀ j : ℕ+, 0 ≤ γ j

/-- Product weight $\gamma_{\mathbf{u}} = \prod_{j \in \mathbf{u}} \gamma_j$ of a finite subset. -/
def weightSubset (w : ProductWeights) (u : Finset ℕ+) : ℝ :=
  ∏ j ∈ u, w.γ j

theorem weightSubset_def (w : ProductWeights) (u : Finset ℕ+) :
    weightSubset w u = ∏ j ∈ u, w.γ j := by
  unfold weightSubset; rfl

@[simp]
theorem weightSubset_empty (w : ProductWeights) : weightSubset w ∅ = 1 := by
  simp [weightSubset_def]

@[simp]
theorem weightSubset_singleton (w : ProductWeights) (j : ℕ+) : weightSubset w {j} = w.γ j := by
  simp [weightSubset_def]

theorem weightSubset_nonneg (w : ProductWeights) (u : Finset ℕ+) : 0 ≤ weightSubset w u := by
  rw [weightSubset_def]
  exact Finset.prod_nonneg fun j _ ↦ w.γ_nonneg j

theorem weightSubset_le_one (w : ProductWeights) (u : Finset ℕ+) : weightSubset w u ≤ 1 := by
  rw [weightSubset_def]
  refine Finset.prod_le_one₀ (fun j _ ↦ w.γ_nonneg j) fun j _ ↦ ?_
  exact (w.γ_antitone one_le).trans w.γ_one_le

theorem weightSubset_union_of_disjoint (w : ProductWeights) {u v : Finset ℕ+}
    (huv : Disjoint u v) :
    weightSubset w (u ∪ v) = weightSubset w u * weightSubset w v := by
  simp only [weightSubset_def]
  exact Finset.prod_union huv

theorem weightSubset_anti_of_subset (w : ProductWeights) {u v : Finset ℕ+} (huv : u ⊆ v) :
    weightSubset w v ≤ weightSubset w u := by
  classical
  calc
    weightSubset w v = weightSubset w (u ∪ (v \ u)) := by rw [Finset.union_sdiff_of_subset huv]
    _ = weightSubset w u * weightSubset w (v \ u) :=
        weightSubset_union_of_disjoint w disjoint_sdiff_self_right
    _ ≤ weightSubset w u * 1 :=
        mul_le_mul_of_nonneg_left (weightSubset_le_one w (v \ u)) (weightSubset_nonneg w u)
    _ = weightSubset w u := mul_one _

/-- Active finite subsets $\mathcal{U}_{\boldsymbol{\gamma}} = \{\mathbf{u} \subset \mathbb{N}^+ :
|\mathbf{u}| < \infty,\, \gamma_{\mathbf{u}} > 0\}$. -/
abbrev ActiveSubsets (w : ProductWeights) :=
  {u : Finset ℕ+ // 0 < weightSubset w u}

/-- The empty set belongs to $\mathcal{U}_{\boldsymbol{\gamma}}$ with weight $1$. -/
def emptyActive (w : ProductWeights) : ActiveSubsets w :=
  ⟨∅, by simp⟩

@[simp]
theorem emptyActive_val (w : ProductWeights) : (emptyActive w).1 = ∅ := by
  unfold emptyActive; rfl

theorem active_subset_pos {w : ProductWeights} {u : ActiveSubsets w} {v : Finset ℕ+}
    (hv : v ⊆ u.1) : 0 < weightSubset w v :=
  lt_of_lt_of_le u.2 (weightSubset_anti_of_subset w hv)

end ProductWeights

/-! ### Product Kernel $k_{\mathbf{u}}$ and Tensor-Product RKHS $H_{\mathbf{u}}$ -/

section SubspaceKernel

private lemma posSemidef_ones_matrix (X : Type*) :
    (Matrix.of (fun _ _ : X ↦ (1 : ℝ))).PosSemidef := by
  refine ⟨by ext i j; simp, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.of_apply, mul_one]
  have hsq : (x.sum fun _ a ↦ x.sum fun _ b ↦ a * b) = (x.sum fun _ a ↦ a) ^ 2 := by
    simp only [Finsupp.sum, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsq]
  exact sq_nonneg _

private lemma posSemidef_univKernel_matrix {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ] :
    (Matrix.of (univKernel H₁)).PosSemidef := by
  refine ⟨by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, univKernel_def,
      scalarKernel_symm], fun vv ↦ ?_⟩
  simp only [star_trivial, Matrix.of_apply, univKernel_def, scalarKernel_eq_inner]
  have hsum : (vv.sum fun i xi ↦ vv.sum fun j xj ↦ xi *
      ⟪RKHS.kerFun H₁ j (1 : ℝ), RKHS.kerFun H₁ i (1 : ℝ)⟫ * xj) =
      ⟪∑ j ∈ vv.support, vv j • RKHS.kerFun H₁ j (1 : ℝ),
        ∑ i ∈ vv.support, vv i • RKHS.kerFun H₁ i (1 : ℝ)⟫ := by
    simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm]
    ring
  rw [hsum]
  exact real_inner_self_nonneg

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

variable (H₁) in
/-- Product reproducing kernel $k_{\mathbf{u}}(\mathbf{x}, \mathbf{y}) =
\prod_{j \in \mathbf{u}} k(x_j, y_j)$ on $D^{\mathbf{u}}$. -/
def prodKernel (u : Finset ℕ+) (x y : u → D) : ℝ :=
  ∏ j : u, univKernel H₁ (x j) (y j)

theorem prodKernel_def (u : Finset ℕ+) (x y : u → D) :
    prodKernel H₁ u x y = ∏ j : u, univKernel H₁ (x j) (y j) := by
  unfold prodKernel; rfl

@[simp]
theorem prodKernel_empty (x y : (∅ : Finset ℕ+) → D) : prodKernel H₁ ∅ x y = 1 := by
  simp [prodKernel_def]

theorem prodKernel_symm (u : Finset ℕ+) (x y : u → D) :
    prodKernel H₁ u y x = prodKernel H₁ u x y := by
  simp only [prodKernel_def, univKernel_def, scalarKernel_symm]

theorem prodKernel_diag_nonneg (u : Finset ℕ+) (x : u → D) : 0 ≤ prodKernel H₁ u x x := by
  rw [prodKernel_def]
  exact Finset.prod_nonneg fun j _ ↦ by
    rw [univKernel_def]
    exact scalarKernel_diag_nonneg (H := H₁) (x j)

variable (H₁) in
/-- Positive semidefiniteness of the product kernel matrix $k_{\mathbf{u}}$ via the Schur
product theorem. -/
theorem posSemidef_prodKernel (u : Finset ℕ+) :
    Matrix.PosSemidef (prodKernel H₁ u) := by
  classical
  have hmat : ∀ t : Finset u,
      (Matrix.of (fun x y : u → D ↦ ∏ j ∈ t, univKernel H₁ (x j) (y j))).PosSemidef := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa using posSemidef_ones_matrix (u → D)
    | insert a t' ha ih =>
      have heq : Matrix.of (fun x y : u → D ↦ ∏ j ∈ insert a t', univKernel H₁ (x j) (y j)) =
          ((Matrix.of (univKernel H₁)).submatrix (fun x : u → D ↦ x a)
            (fun y : u → D ↦ y a)).hadamard
            (Matrix.of (fun x y : u → D ↦ ∏ j ∈ t', univKernel H₁ (x j) (y j))) := by
        ext x y
        simp [Matrix.hadamard_apply, Finset.prod_insert ha]
      rw [heq]
      exact (posSemidef_univKernel_matrix.submatrix _).hadamard ih
  have hU := hmat Finset.univ
  refine ⟨?_, fun vv ↦ ?_⟩
  · exact Matrix.ext fun x y ↦ by
      change star (prodKernel H₁ u y x) = prodKernel H₁ u x y
      rw [star_trivial, prodKernel_symm]
  · simpa only [Matrix.of_apply, prodKernel_def] using hU.2 vv

instance instFactPosSemidefProdKernel (u : Finset ℕ+) :
    Fact (TauCeti.positiveDefiniteKernelOperator (prodKernel H₁ u)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_prodKernel H₁ u)⟩

variable (H₁) in
/-- Tensor-product RKHS $H_{\mathbf{u}} = H(k_{\mathbf{u}})$ on $D^{\mathbf{u}}$. -/
abbrev SubspaceRKHS (u : Finset ℕ+) :=
  (posSemidef_prodKernel H₁ u).KolmogorovSpace

@[simp]
theorem scalarKernel_subspaceRKHS (u : Finset ℕ+) (x y : u → D) :
    scalarKernel (SubspaceRKHS H₁ u) x y = prodKernel H₁ u x y := by
  rw [scalarKernel_def, RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
    mul_one]

/-- Product probability measure $\rho^{\mathbf{u}}$ on $D^{\mathbf{u}}$. -/
abbrev prodMeasure {D : Type*} [MeasurableSpace D] (ρ : Measure D) (u : Finset ℕ+) :
    Measure (u → D) :=
  Measure.pi (fun _ : u ↦ ρ)

theorem prodMeasure_def {D : Type*} [MeasurableSpace D] (ρ : Measure D) (u : Finset ℕ+) :
    prodMeasure ρ u = Measure.pi (fun _ : u ↦ ρ) :=
  rfl

theorem isProbabilityMeasure_prodMeasure {D : Type*} [MeasurableSpace D] (ρ : Measure D)
    [IsProbabilityMeasure ρ] (u : Finset ℕ+) : IsProbabilityMeasure (prodMeasure ρ u) :=
  inferInstance

/-- Product eigenvalue $\lambda_{\mathbf{u}, \mathbf{j}} = \prod_{i \in \mathbf{u}}
\lambda_{j_i}$. -/
def prodEigval (eigval : ℕ+ → ℝ) (u : Finset ℕ+) (j : u → ℕ+) : ℝ :=
  ∏ i : u, eigval (j i)

theorem prodEigval_def (eigval : ℕ+ → ℝ) (u : Finset ℕ+) (j : u → ℕ+) :
    prodEigval eigval u j = ∏ i : u, eigval (j i) := by
  unfold prodEigval; rfl

@[simp]
theorem prodEigval_empty (eigval : ℕ+ → ℝ) (j : (∅ : Finset ℕ+) → ℕ+) :
    prodEigval eigval ∅ j = 1 := by
  simp [prodEigval_def]

theorem prodEigval_pos [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) (j : u → ℕ+) :
    0 < prodEigval (univEigval hk) u j := by
  rw [prodEigval_def]
  exact Finset.prod_pos fun i _ ↦ univEigval_pos hk (j i)

theorem prodEigval_le_pow [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) (j : u → ℕ+) :
    prodEigval (univEigval hk) u j ≤ univEigval hk 1 ^ u.card := by
  rw [prodEigval_def]
  calc
    ∏ i : u, univEigval hk (j i) ≤ ∏ _i : u, univEigval hk 1 :=
      Finset.prod_le_prod₀ (fun i _ ↦ (univEigval_pos hk (j i)).le) fun i _ ↦
        univEigval_le_one hk (j i)
    _ = univEigval hk 1 ^ u.card := by simp

end SubspaceKernel

/-! ### Hilbert-Space Isomorphism $H_{\mathbf{u}} \cong \ell^2(\mathbb{N}^{\mathbf{u}})$ and Product
Eigenbasis -/

section SubspaceBasis

private def finSuccPiEquiv (κ : Type*) (n : ℕ) : (Fin (n + 1) → κ) ≃ κ × (Fin n → κ) where
  toFun j := (j 0, fun i ↦ j i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv j := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by ext <;> rfl

private lemma hasSum_fin_prod_of_summable_norm {κ : Type*} (n : ℕ) :
    ∀ (f : Fin n → κ → ℝ), (∀ i, Summable (fun k ↦ ‖f i k‖)) →
      Summable (fun j : Fin n → κ ↦ ‖∏ i, f i (j i)‖) ∧
        HasSum (fun j : Fin n → κ ↦ ∏ i, f i (j i)) (∏ i, ∑' k : κ, f i k) := by
  induction n with
  | zero =>
    intro f _
    have hhs : HasSum (fun j : Fin 0 → κ ↦ ∏ i, f i (j i))
        (∑ j : Fin 0 → κ, ∏ i, f i (j i)) := hasSum_fintype _
    have hsum1 : Summable (fun j : Fin 0 → κ ↦ ‖∏ i, f i (j i)‖) :=
      (hasSum_fintype _).summable
    refine ⟨hsum1, ?_⟩
    convert hhs using 1
    simp
  | succ n ih =>
    intro f hf
    let e := finSuccPiEquiv κ n
    have hih := ih (fun i ↦ f i.succ) fun i ↦ hf i.succ
    have hmul : Summable (fun p : κ × (Fin n → κ) ↦
        ‖f 0 p.1‖ * ‖∏ i : Fin n, f i.succ (p.2 i)‖) :=
      (hf 0).mul_of_nonneg hih.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hnorm_eq : (fun j : Fin (n + 1) → κ ↦ ‖∏ i, f i (j i)‖) =
        (fun p : κ × (Fin n → κ) ↦ ‖f 0 p.1‖ * ‖∏ i : Fin n, f i.succ (p.2 i)‖) ∘ e := by
      ext j
      change ‖∏ i : Fin (n + 1), f i (j i)‖ = ‖f 0 (j 0)‖ * ‖∏ i : Fin n, f i.succ (j i.succ)‖
      rw [Fin.prod_univ_succ, norm_mul]
    have hnorm : Summable (fun j : Fin (n + 1) → κ ↦ ‖∏ i, f i (j i)‖) := by
      rw [hnorm_eq]
      exact hmul.comp_injective e.injective
    have hprod_sum : Summable (fun p : κ × (Fin n → κ) ↦
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      Summable.of_norm (hmul.congr fun p ↦ by rw [norm_mul])
    have hhs : HasSum (fun p : κ × (Fin n → κ) ↦
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
        ((∑' k : κ, f 0 k) * ∏ i : Fin n, ∑' k : κ, f i.succ k) :=
      (hf 0).of_norm.hasSum.mul hih.2 hprod_sum
    have hval_eq : (fun j : Fin (n + 1) → κ ↦ ∏ i, f i (j i)) =
        (fun p : κ × (Fin n → κ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) ∘ e := by
      ext j
      change ∏ i : Fin (n + 1), f i (j i) = f 0 (j 0) * ∏ i : Fin n, f i.succ (j i.succ)
      rw [Fin.prod_univ_succ]
    refine ⟨hnorm, ?_⟩
    rw [Fin.prod_univ_succ, hval_eq]
    exact e.hasSum_iff.mpr hhs

private lemma hasSum_prod_of_summable_norm {ι : Type*} [Fintype ι] {κ : Type*}
    (f : ι → κ → ℝ) (hf : ∀ i, Summable (fun k ↦ ‖f i k‖)) :
    Summable (fun j : ι → κ ↦ ‖∏ i, f i (j i)‖) ∧
      HasSum (fun j : ι → κ ↦ ∏ i, f i (j i)) (∏ i, ∑' k : κ, f i k) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (Fin (Fintype.card ι) → κ) ≃ (ι → κ) := Equiv.piCongrLeft' (fun _ ↦ κ) e.symm
  have h := hasSum_fin_prod_of_summable_norm (Fintype.card ι) (fun a ↦ f (e.symm a))
    fun a ↦ hf (e.symm a)
  constructor
  · refine (ePi.summable_iff).mp ?_
    refine h.1.congr fun j ↦ ?_
    dsimp only [Function.comp_apply, ePi]
    rw [← e.symm.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [Equiv.piCongrLeft'_apply]
  · rw [← e.symm.prod_comp]
    refine (ePi.hasSum_iff).mp ?_
    refine h.2.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply, ePi]
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [Equiv.piCongrLeft'_apply]

private lemma memLp2_prod_of_lp {ι : Type*} [Fintype ι] {κ : Type*}
    (F : ι → lp (fun _ : κ ↦ ℝ) 2) :
    Memℓp (fun j : ι → κ ↦ ∏ i : ι, F i (j i)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hf : ∀ i : ι, Summable (fun k : κ ↦ ‖F i k ^ 2‖) := fun i ↦ by
    have hs := (lp.memℓp (F i)).summable hp
    refine hs.congr fun k ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsum := (hasSum_prod_of_summable_norm (fun i k ↦ F i k ^ 2) hf).1
  refine hsum.congr fun j ↦ ?_
  simp [Real.norm_eq_abs, Finset.prod_pow]

private def prodLp {ι : Type*} [Fintype ι] {κ : Type*}
    (F : ι → lp (fun _ : κ ↦ ℝ) 2) : lp (fun _ : ι → κ ↦ ℝ) 2 :=
  ⟨fun j : ι → κ ↦ ∏ i : ι, F i (j i), memLp2_prod_of_lp F⟩

@[simp]
private lemma prodLp_apply {ι : Type*} [Fintype ι] {κ : Type*}
    (F : ι → lp (fun _ : κ ↦ ℝ) 2) (j : ι → κ) :
    prodLp F j = ∏ i : ι, F i (j i) :=
  rfl

private lemma inner_prodLp {ι : Type*} [Fintype ι] {κ : Type*}
    (F G : ι → lp (fun _ : κ ↦ ℝ) 2) :
    ⟪prodLp F, prodLp G⟫ = ∏ i : ι, ⟪F i, G i⟫ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : ∀ i : ι, Summable (fun k : κ ↦ ‖F i k * G i k‖) := fun i ↦ by
    have hFi := (lp.memℓp (F i)).summable hp
    have hGi := (lp.memℓp (G i)).summable hp
    have hsum_add : Summable (fun k : κ ↦ (‖F i k‖ ^ 2 + ‖G i k‖ ^ 2) / 2) :=
      ((hFi.congr fun k ↦ by simp).add (hGi.congr fun k ↦ by simp)).div_const 2
    refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hsum_add
    rw [norm_mul]
    have hsq : 0 ≤ (‖F i k‖ - ‖G i k‖) ^ 2 := sq_nonneg _
    linarith
  have hhs := (hasSum_prod_of_summable_norm (fun i k ↦ F i k * G i k) hsum).2
  rw [lp.inner_eq_tsum]
  have heq : (∑' j : ι → κ, ⟪prodLp F j, prodLp G j⟫) =
      ∑' j : ι → κ, ∏ i : ι, F i (j i) * G i (j i) := by
    refine tsum_congr fun j ↦ ?_
    simp [prodLp_apply, RCLike.inner_apply, conj_trivial, Finset.prod_mul_distrib, mul_comm]
  rw [heq, hhs.tsum_eq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_prodLp {ι : Type*} [Fintype ι] {κ : Type*}
    (F : ι → lp (fun _ : κ ↦ ℝ) 2) :
    ‖prodLp F‖ = ∏ i : ι, ‖F i‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_prodLp, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact real_inner_self_eq_norm_sq _

private def prodLpSlot {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (a : ι) (F : ι → lp (fun _ : κ ↦ ℝ) 2) :
    lp (fun _ : κ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι → κ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ prodLp (Function.update F a v)
      map_add' := fun v w ↦ by
        ext j
        simp only [prodLp_apply, lp.coeFn_add, Pi.add_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [Function.update_self]
        have hrest : ∀ (u : lp (fun _ : κ ↦ ℝ) 2),
            ∏ i ∈ Finset.univ.erase a, Function.update F a u i (j i) =
              ∏ i ∈ Finset.univ.erase a, F i (j i) := fun u ↦
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest (v + w), hrest v, hrest w, lp.coeFn_add, Pi.add_apply, add_mul]
      map_smul' := fun c v ↦ by
        ext j
        simp only [prodLp_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [Function.update_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have hrest : ∀ (u : lp (fun _ : κ ↦ ℝ) 2),
            ∏ i ∈ Finset.univ.erase a, Function.update F a u i (j i) =
              ∏ i ∈ Finset.univ.erase a, F i (j i) := fun u ↦
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest (c • v), hrest v]
        ring }
    (∏ i ∈ Finset.univ.erase a, ‖F i‖)
    fun v ↦ by
      change ‖prodLp (Function.update F a v)‖ ≤ (∏ i ∈ Finset.univ.erase a, ‖F i‖) * ‖v‖
      rw [norm_prodLp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
      have hrest : ∏ i ∈ Finset.univ.erase a, ‖Function.update F a v i‖ =
          ∏ i ∈ Finset.univ.erase a, ‖F i‖ :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, mul_comm]

private lemma prodLpSlot_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (a : ι) (F : ι → lp (fun _ : κ ↦ ℝ) 2) (v : lp (fun _ : κ ↦ ℝ) 2) :
    prodLpSlot a F v = prodLp (Function.update F a v) :=
  rfl

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private def univLpFeature (hk : IsUnivariateKernel ρ H₁) (x : D) : lp (fun _ : ℕ+ ↦ ℝ) 2 :=
  (univEigfun hk).repr (RKHS.kerFun H₁ x (1 : ℝ))

private lemma univLpFeature_apply (hk : IsUnivariateKernel ρ H₁) (x : D) (k : ℕ+) :
    univLpFeature hk x k = univEigfun hk k x := by
  rw [univLpFeature, HilbertBasis.repr_apply_apply, real_inner_comm]
  simp

private lemma univLpFeature_dense (hk : IsUnivariateKernel ρ H₁) :
    (Submodule.span ℝ (Set.range (univLpFeature hk))).topologicalClosure = ⊤ := by
  have hker := RKHS.kerFun_dense (𝕜 := ℝ) (H := H₁) (X := D) (V := ℝ)
  let L : H₁ →ₗ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 := (univEigfun hk).repr.toLinearEquiv.toLinearMap
  have hrange : Set.range (univLpFeature hk) =
      L '' Set.range (fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ)) := by
    ext v
    simp [univLpFeature, L]
  have hspan_ker : (Submodule.span ℝ (Set.range (fun x : D ↦
      RKHS.kerFun H₁ x (1 : ℝ)))).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← hker]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, v, rfl⟩
    have hv : RKHS.kerFun H₁ x v = v • RKHS.kerFun H₁ x (1 : ℝ) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hv]
    exact Submodule.smul_mem (Submodule.span ℝ (Set.range fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ))) v
      (Submodule.subset_span (Set.mem_range_self x))
  rw [hrange, ← Submodule.map_span L]
  have heq : (Submodule.map L
      (Submodule.span ℝ (Set.range fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ)))).topologicalClosure =
      Submodule.map L
        (Submodule.span ℝ (Set.range fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ))).topologicalClosure := by
    apply SetLike.coe_injective
    simp only [Submodule.topologicalClosure_coe, Submodule.map_coe]
    exact (((univEigfun hk).repr.toHomeomorph).image_closure _).symm
  rw [heq, hspan_ker, Submodule.map_top, LinearEquiv.range]

private def prodFeature (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) (x : u → D) :
    lp (fun _ : u → ℕ+ ↦ ℝ) 2 :=
  prodLp fun i : u ↦ univLpFeature hk (x i)

private lemma inner_prodFeature (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (x y : u → D) :
    ⟪prodFeature hk u x, prodFeature hk u y⟫ = prodKernel H₁ u x y := by
  change ⟪prodLp fun i : u ↦ univLpFeature hk (x i),
    prodLp fun i : u ↦ univLpFeature hk (y i)⟫ = _
  rw [inner_prodLp, prodKernel_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [univLpFeature, univLpFeature, (univEigfun hk).repr.inner_map_map, univKernel_def,
    scalarKernel_eq_inner, real_inner_comm]

private lemma prodFeature_dense (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    (Submodule.span ℝ (Set.range (prodFeature hk u))).topologicalClosure = ⊤ := by
  classical
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro z hz
  have hcoord : ∀ (t : Finset u) (F : u → lp (fun _ : ℕ+ ↦ ℝ) 2),
      (∀ i ∉ t, ∃ x : D, F i = univLpFeature hk x) → ⟪prodLp F, z⟫ = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro F hF
      choose x hx using fun i : u ↦ hF i (Finset.notMem_empty i)
      have hF_eq : prodLp F = prodFeature hk u x := by
        ext j
        simp [prodLp_apply, prodFeature, hx]
      rw [hF_eq, real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hz _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩))
    | insert a t ha ih =>
      intro F hF
      let ell : lp (fun _ : ℕ+ ↦ ℝ) 2 →L[ℝ] ℝ :=
        (innerSL ℝ z).comp (prodLpSlot a F)
      have hell_apply : ∀ v, ell v = ⟪prodLp (Function.update F a v), z⟫ := fun v ↦ by
        simp [ell, prodLpSlot_apply, real_inner_comm]
      have hker : ∀ x : D, ell (univLpFeature hk x) = 0 := fun x ↦ by
        rw [hell_apply]
        refine ih (Function.update F a (univLpFeature hk x)) fun i hi ↦ ?_
        by_cases hia : i = a
        · subst hia
          exact ⟨x, Function.update_self _ _ _⟩
        · have hi' : i ∉ insert a t := fun hm ↦
            (Finset.mem_insert.mp hm).elim hia hi
          rcases hF i hi' with ⟨xi, hxi⟩
          exact ⟨xi, by rw [Function.update_of_ne hia, hxi]⟩
      have hsub : Submodule.span ℝ (Set.range (univLpFeature hk)) ≤
          LinearMap.ker (ell : lp (fun _ : ℕ+ ↦ ℝ) 2 →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        exact hker x
      have hclosed : IsClosed (LinearMap.ker (ell : lp (fun _ : ℕ+ ↦ ℝ) 2 →ₗ[ℝ] ℝ) :
          Set (lp (fun _ : ℕ+ ↦ ℝ) 2)) :=
        isClosed_singleton.preimage ell.continuous
      have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
      rw [univLpFeature_dense hk] at htop
      have hmem : F a ∈ LinearMap.ker (ell : lp (fun _ : ℕ+ ↦ ℝ) 2 →ₗ[ℝ] ℝ) := htop trivial
      change ell (F a) = 0 at hmem
      rw [hell_apply, Function.update_eq_self] at hmem
      exact hmem
  ext j
  have hj := hcoord Finset.univ (fun i : u ↦ lp.single 2 (j i) (1 : ℝ)) fun i hi ↦
    (hi (Finset.mem_univ i)).elim
  have hsingle : prodLp (fun i : u ↦ lp.single 2 (j i) (1 : ℝ)) =
      lp.single 2 j (1 : ℝ) := by
    ext j'
    rw [prodLp_apply, congrFun (lp.coeFn_single (E := fun _ : u → ℕ+ ↦ ℝ) 2 j (1 : ℝ)) j']
    by_cases hj' : j' = j
    · subst hj'
      simp only [Pi.single_eq_same]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [lp.single_apply, Pi.single_eq_same]
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : u, j' i₀ ≠ j i₀ := by
        by_contra! hall
        exact hj' (funext hall)
      rw [Pi.single_eq_of_ne hj', Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [lp.single_apply, Pi.single_eq_of_ne hi₀])]
  rw [hsingle, lp.inner_single_left] at hj
  simpa using hj

omit [MeasurableSpace D] in
private lemma subspace_kerFun_dense (u : Finset ℕ+) :
    DenseRange (Finsupp.linearCombination ℝ
      (fun x : u → D ↦ RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ))) := by
  change Dense (Set.range (Finsupp.linearCombination ℝ
    (fun x : u → D ↦ RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ))))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_
  rw [eq_top_iff, ← RKHS.kerFun_dense (𝕜 := ℝ) (H := SubspaceRKHS H₁ u) (X := u → D) (V := ℝ)]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, v, rfl⟩
  have hv : RKHS.kerFun (SubspaceRKHS H₁ u) x v =
      v • RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hv]
  exact Submodule.smul_mem (Submodule.span ℝ (Set.range fun x : u → D ↦
    RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ))) v (Submodule.subset_span (Set.mem_range_self x))

omit [MeasurableSpace D] in
private lemma inner_subspace_kerFun (u : Finset ℕ+) (x y : u → D) :
    ⟪RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ),
      RKHS.kerFun (SubspaceRKHS H₁ u) y (1 : ℝ)⟫ = prodKernel H₁ u x y := by
  rw [← scalarKernel_eq_inner, scalarKernel_subspaceRKHS, prodKernel_symm]

private lemma subspace_norm_linearCombination_eq (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (c : (u → D) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (prodFeature hk u) c‖ =
      ‖Finsupp.linearCombination ℝ
        (fun x : u → D ↦ RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)) c‖ :=
  c.norm_linearCombination_eq_of_inner_eq fun x y ↦
    (inner_prodFeature hk u x y).trans (inner_subspace_kerFun u x y).symm

private def subspaceIsometry (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    SubspaceRKHS H₁ u →ₗᵢ[ℝ] lp (fun _ : u → ℕ+ ↦ ℝ) 2 :=
  LinearIsometry.mk
    ((Finsupp.linearCombination ℝ (prodFeature hk u)).extendOfNorm
      (Finsupp.linearCombination ℝ
        (fun x : u → D ↦ RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)))).toLinearMap
    fun f ↦ by
      let canonical := Finsupp.linearCombination ℝ
        (fun x : u → D ↦ RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ))
      let target := Finsupp.linearCombination ℝ (prodFeature hk u)
      have hdense : DenseRange canonical := subspace_kerFun_dense u
      have hbound : ∃ C, ∀ g, ‖target g‖ ≤ C * ‖canonical g‖ :=
        ⟨1, fun g ↦ by rw [one_mul]; exact (subspace_norm_linearCombination_eq hk u g).le⟩
      refine hdense.induction_on f
        (isClosed_eq (target.extendOfNorm canonical).continuous.norm continuous_norm) ?_
      intro c
      exact calc
        ‖target.extendOfNorm canonical (canonical c)‖ = ‖target c‖ :=
          congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)
        _ = ‖canonical c‖ := subspace_norm_linearCombination_eq hk u c

private lemma subspaceIsometry_apply (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (x : u → D) :
    subspaceIsometry hk u (RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)) = prodFeature hk u x := by
  let canonical := Finsupp.linearCombination ℝ
    (fun y : u → D ↦ RKHS.kerFun (SubspaceRKHS H₁ u) y (1 : ℝ))
  let target := Finsupp.linearCombination ℝ (prodFeature hk u)
  have hdense : DenseRange canonical := subspace_kerFun_dense u
  have hbound : ∃ C, ∀ g, ‖target g‖ ≤ C * ‖canonical g‖ :=
    ⟨1, fun g ↦ by rw [one_mul]; exact (subspace_norm_linearCombination_eq hk u g).le⟩
  have happ := LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)
  change (target.extendOfNorm canonical) (RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)) =
    prodFeature hk u x
  simpa only [canonical, target, Finsupp.linearCombination_single, one_smul] using happ

private lemma subspaceIsometry_surjective (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    Function.Surjective (subspaceIsometry hk u) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← prodFeature_dense hk u]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ), subspaceIsometry_apply hk u x⟩
  · exact (subspaceIsometry hk u).isometry.isClosedEmbedding.isClosed_range

/-- Canonical linear isometry equivalence $H_{\mathbf{u}} \simeq \ell^2(\mathbb{N}^{\mathbf{u}})$
mapping the product eigenbasis to the standard orthonormal basis. -/
def subspaceLpEquiv (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    SubspaceRKHS H₁ u ≃ₗᵢ[ℝ] lp (fun _ : u → ℕ+ ↦ ℝ) 2 :=
  LinearIsometryEquiv.ofSurjective (subspaceIsometry hk u) (subspaceIsometry_surjective hk u)

private lemma subspaceLpEquiv_kerFun (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (x : u → D) :
    subspaceLpEquiv hk u (RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)) = prodFeature hk u x := by
  rw [subspaceLpEquiv, LinearIsometryEquiv.coe_ofSurjective]
  exact subspaceIsometry_apply hk u x

/-- Product orthonormal basis $\eta_{\mathbf{u}, \mathbf{j}}$ of $H_{\mathbf{u}}$ indexed by
$\mathbf{j} \in (\mathbb{N}^+)^{\mathbf{u}}$. -/
def prodEtaBasis (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    HilbertBasis (u → ℕ+) ℝ (SubspaceRKHS H₁ u) :=
  HilbertBasis.ofRepr (subspaceLpEquiv hk u)

theorem prodEtaBasis_apply_eval (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (j : u → ℕ+) (x : u → D) :
    prodEtaBasis hk u j x = ∏ i : u, univEigfun hk (j i) (x i) := by
  classical
  have heval : prodEtaBasis hk u j x =
      ⟪prodEtaBasis hk u j, RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)⟫ := by
    simp
  rw [heval, ← (subspaceLpEquiv hk u).inner_map_map]
  have h1 : subspaceLpEquiv hk u (prodEtaBasis hk u j) = lp.single 2 j (1 : ℝ) := by
    change (prodEtaBasis hk u).repr (prodEtaBasis hk u j) = lp.single 2 j (1 : ℝ)
    exact (prodEtaBasis hk u).repr_self j
  rw [h1, subspaceLpEquiv_kerFun hk u x, lp.inner_single_left]
  simp only [RCLike.inner_apply, conj_trivial, mul_one]
  exact Finset.prod_congr rfl fun i _ ↦ univLpFeature_apply hk (x i) (j i)

end SubspaceBasis

/-! ### Solution Operators $S_{\mathbf{u}}$, Gram Operators $W_{\mathbf{u}}$, and SVD -/

section SubspaceSolOp

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

theorem measurable_eval_subspace (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (f : SubspaceRKHS H₁ u) : Measurable (fun x : u → D ↦ f x) := by
  have hmem : f ∈ closure (Submodule.span ℝ (Set.range (prodEtaBasis hk u)) :
      Set (SubspaceRKHS H₁ u)) := by
    change f ∈ ((Submodule.span ℝ (Set.range (prodEtaBasis hk u))).topologicalClosure :
      Set (SubspaceRKHS H₁ u))
    rw [(prodEtaBasis hk u).dense_span]
    trivial
  obtain ⟨g, hg_mem, hg_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  have hg_meas : ∀ n : ℕ, Measurable (fun x : u → D ↦ g n x) := fun n ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hg_mem n)
    · rintro _ ⟨j, rfl⟩
      have heq : (fun x : u → D ↦ prodEtaBasis hk u j x) =
          fun x : u → D ↦ ∏ i : u, univEigfun hk (j i) (x i) :=
        funext fun x ↦ prodEtaBasis_apply_eval hk u j x
      rw [heq]
      exact Finset.measurable_prod Finset.univ fun i _ ↦
        (hk.measurable_eval (univEigfun hk (j i))).comp (measurable_pi_apply i)
    · convert measurable_const (a := (0 : ℝ)) using 1
      ext x
      simp
    · intro a b _ _ ha hb
      convert ha.add hb using 1
      ext x
      simp
    · intro c a _ ha
      convert ha.const_mul c using 1
      ext x
      simp
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n : ℕ, ‖g n x - f x‖ ≤ ‖g n - f‖ * Real.sqrt (prodKernel H₁ u x x) := fun n ↦ by
    have habs : |(g n - f) x| ≤ ‖g n - f‖ * Real.sqrt (scalarKernel (SubspaceRKHS H₁ u) x x) :=
      abs_apply_le (g n - f) x
    have hsub : (g n - f) x = g n x - f x := by simp
    rw [hsub, scalarKernel_subspaceRKHS] at habs
    simpa only [Real.norm_eq_abs] using habs
  have hzero : Tendsto (fun n : ℕ ↦ ‖g n - f‖ * Real.sqrt (prodKernel H₁ u x x))
      atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend).mul_const (Real.sqrt (prodKernel H₁ u x x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) hle

theorem integrable_prodKernel_diag [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) :
    Integrable (fun x : u → D ↦ prodKernel H₁ u x x) (prodMeasure ρ u) := by
  rw [prodMeasure_def]
  have heq : (fun x : u → D ↦ prodKernel H₁ u x x) =
      fun x : u → D ↦ ∏ i : u, univKernel H₁ (x i) (x i) :=
    funext fun x ↦ prodKernel_def u x x
  rw [heq]
  exact Integrable.fintype_prod fun _ : u ↦ hk.integrable_diag

theorem memLp_eval_subspace [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    MemLp (fun x : u → D ↦ f x) 2 (prodMeasure ρ u) := by
  rw [memLp_two_iff_integrable_sq (measurable_eval_subspace hk u f).aestronglyMeasurable]
  refine ((integrable_prodKernel_diag hk u).const_mul (‖f‖ ^ 2)).mono'
    ((measurable_eval_subspace hk u f).pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |f x| ≤ ‖f‖ * Real.sqrt (prodKernel H₁ u x x) := by
    simpa only [scalarKernel_subspaceRKHS] using abs_apply_le f x
  have hsq : |f x| ^ 2 ≤ (‖f‖ * Real.sqrt (prodKernel H₁ u x x)) ^ 2 := by gcongr
  rwa [sq_abs, mul_pow, Real.sq_sqrt (prodKernel_diag_nonneg u x)] at hsq

private lemma norm_toLp_subspace_sq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    ‖(memLp_eval_subspace hk u f).toLp (fun x : u → D ↦ f x)‖ ^ 2 =
      ∫ x : u → D, f x ^ 2 ∂(prodMeasure ρ u) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_eval_subspace hk u f).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private lemma integral_subspace_sq_le_diag [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    ∫ x : u → D, f x ^ 2 ∂(prodMeasure ρ u) ≤
      ‖f‖ ^ 2 * ∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u) := by
  have hint_sq : Integrable (fun x : u → D ↦ f x ^ 2) (prodMeasure ρ u) :=
    (memLp_two_iff_integrable_sq (measurable_eval_subspace hk u f).aestronglyMeasurable).mp
      (memLp_eval_subspace hk u f)
  calc
    ∫ x : u → D, f x ^ 2 ∂(prodMeasure ρ u)
      ≤ ∫ x : u → D, ‖f‖ ^ 2 * prodKernel H₁ u x x ∂(prodMeasure ρ u) := by
        refine integral_mono hint_sq ((integrable_prodKernel_diag hk u).const_mul (‖f‖ ^ 2))
          fun x ↦ ?_
        have habs : |f x| ≤ ‖f‖ * Real.sqrt (prodKernel H₁ u x x) := by
          simpa only [scalarKernel_subspaceRKHS] using abs_apply_le f x
        have hsq : |f x| ^ 2 ≤ (‖f‖ * Real.sqrt (prodKernel H₁ u x x)) ^ 2 := by gcongr
        rwa [sq_abs, mul_pow, Real.sq_sqrt (prodKernel_diag_nonneg u x)] at hsq
    _ = ‖f‖ ^ 2 * ∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u) := integral_const_mul _ _

/-- Finite-variate solution operator $S_{\mathbf{u}} : H_{\mathbf{u}} \to L^2(D^{\mathbf{u}},
\rho^{\mathbf{u}})$. -/
def subspaceSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    SubspaceRKHS H₁ u →L[ℝ] Lp ℝ 2 (prodMeasure ρ u) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_eval_subspace hk u f).toLp (fun x : u → D ↦ f x)
      map_add' := fun f g ↦ by
        have hcoe : (fun x : u → D ↦ (f + g) x) = (fun x ↦ f x) + (fun x ↦ g x) := by
          ext x; simp
        rw [← (memLp_eval_subspace hk u f).toLp_add (memLp_eval_subspace hk u g)]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hcoe))
      map_smul' := fun c f ↦ by
        have hcoe : (fun x : u → D ↦ (c • f) x) = c • (fun x ↦ f x) := by
          ext x; simp
        rw [RingHom.id_apply, ← (memLp_eval_subspace hk u f).toLp_const_smul c]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hcoe)) }
    (Real.sqrt (∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u)))
    fun f ↦ by
      have hint_nn : 0 ≤ ∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u) :=
        integral_nonneg fun x ↦ prodKernel_diag_nonneg u x
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      change ‖(memLp_eval_subspace hk u f).toLp (fun x : u → D ↦ f x)‖ ^ 2 ≤
        (Real.sqrt (∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u)) * ‖f‖) ^ 2
      rw [norm_toLp_subspace_sq hk u f, mul_pow, Real.sq_sqrt hint_nn, mul_comm]
      exact integral_subspace_sq_le_diag hk u f

theorem subspaceSolOp_ae_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    subspaceSolOp hk u f =ᵐ[prodMeasure ρ u] fun x : u → D ↦ f x := by
  unfold subspaceSolOp
  exact (memLp_eval_subspace hk u f).coeFn_toLp

theorem inner_subspaceSolOp_eq_integral [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f g : SubspaceRKHS H₁ u) :
    ⟪subspaceSolOp hk u f, subspaceSolOp hk u g⟫ =
      ∫ x : u → D, f x * g x ∂(prodMeasure ρ u) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [subspaceSolOp_ae_eq hk u f, subspaceSolOp_ae_eq hk u g] with x hf hg
  simp [hf, hg, mul_comm]

theorem norm_subspaceSolOp_sq_eq_integral [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    ‖subspaceSolOp hk u f‖ ^ 2 = ∫ x : u → D, f x ^ 2 ∂(prodMeasure ρ u) := by
  rw [← real_inner_self_eq_norm_sq, inner_subspaceSolOp_eq_integral hk u f f]
  simp only [sq]

theorem subspaceSolOp_prodEtaBasis [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (j : u → ℕ+) :
    subspaceSolOp hk u (prodEtaBasis hk u j) =
      TauCeti.L2piMul fun i : u ↦ univKerSolOp hk (univEigfun hk (j i)) := by
  refine Lp.ext ?_
  have hae_coord : ∀ i : u, ∀ᵐ x : u → D ∂(prodMeasure ρ u),
      (univKerSolOp hk (univEigfun hk (j i))) (x i) = univEigfun hk (j i) (x i) := fun i ↦
    (measurePreserving_eval (fun _ : u ↦ ρ) i).quasiMeasurePreserving.ae
      (univKerSolOp_ae_eq hk (univEigfun hk (j i)))
  have hae_all : ∀ᵐ x : u → D ∂(prodMeasure ρ u), ∀ i : u,
      (univKerSolOp hk (univEigfun hk (j i))) (x i) = univEigfun hk (j i) (x i) :=
    ae_all_iff.mpr hae_coord
  have hmul_ae : (TauCeti.L2piMul fun i : u ↦ univKerSolOp hk (univEigfun hk (j i)) :
      (u → D) → ℝ) =ᵐ[prodMeasure ρ u]
      fun x : u → D ↦ ∏ i : u, (univKerSolOp hk (univEigfun hk (j i))) (x i) :=
    TauCeti.coeFn_L2piMul _
  filter_upwards [subspaceSolOp_ae_eq hk u (prodEtaBasis hk u j), hmul_ae, hae_all]
    with x hx1 hx2 hx3
  rw [hx1, hx2, prodEtaBasis_apply_eval hk u j x]
  refine Finset.prod_congr rfl fun i _ ↦ (hx3 i).symm

theorem inner_subspaceSolOp_prodEtaBasis [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (j₁ j₂ : u → ℕ+) :
    ⟪subspaceSolOp hk u (prodEtaBasis hk u j₁), subspaceSolOp hk u (prodEtaBasis hk u j₂)⟫ =
      if j₁ = j₂ then prodEigval (univEigval hk) u j₁ else 0 := by
  classical
  rw [subspaceSolOp_prodEtaBasis, subspaceSolOp_prodEtaBasis, TauCeti.inner_L2piMul]
  by_cases hjj : j₁ = j₂
  · subst hjj
    simp only [ite_true, prodEigval_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [inner_univKerSolOp_univEigfun]
    simp
  · simp only [hjj, ite_false]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : u, j₁ i₀ ≠ j₂ i₀ := by
      by_contra! hall
      exact hjj (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [inner_univKerSolOp_univEigfun hk (j₁ i₀) (j₂ i₀), hi₀]

theorem ker_subspaceSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) :
    LinearMap.ker (subspaceSolOp hk u : SubspaceRKHS H₁ u →ₗ[ℝ] Lp ℝ 2 (prodMeasure ρ u)) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have hcoeff : ∀ j : u → ℕ+, (prodEtaBasis hk u).repr f j = 0 := fun j ↦ by
    have h0 : ⟪subspaceSolOp hk u f, subspaceSolOp hk u (prodEtaBasis hk u j)⟫ = 0 := by
      rw [hf, inner_zero_left]
    have hhas : HasSum (fun k : u → ℕ+ ↦
        (prodEtaBasis hk u).repr f k • subspaceSolOp hk u (prodEtaBasis hk u k))
        (subspaceSolOp hk u f) := by
      convert ((prodEtaBasis hk u).hasSum_repr f).map (subspaceSolOp hk u).toLinearMap
        (subspaceSolOp hk u).continuous using 1
      ext k
      simp
    have hinner_has : HasSum (fun k : u → ℕ+ ↦
        ⟪(prodEtaBasis hk u).repr f k • subspaceSolOp hk u (prodEtaBasis hk u k),
          subspaceSolOp hk u (prodEtaBasis hk u j)⟫)
        ⟪subspaceSolOp hk u f, subspaceSolOp hk u (prodEtaBasis hk u j)⟫ := by
      let ell := innerSL ℝ (subspaceSolOp hk u (prodEtaBasis hk u j))
      have hmap : HasSum (fun k : u → ℕ+ ↦
          ell ((prodEtaBasis hk u).repr f k • subspaceSolOp hk u (prodEtaBasis hk u k)))
          (ell (subspaceSolOp hk u f)) := hhas.map ell.toLinearMap ell.continuous
      simp only [ell, innerSL_apply_apply] at hmap
      simpa only [real_inner_comm] using hmap
    have hsingle : ∀ k : u → ℕ+,
        ⟪(prodEtaBasis hk u).repr f k • subspaceSolOp hk u (prodEtaBasis hk u k),
          subspaceSolOp hk u (prodEtaBasis hk u j)⟫ =
        if k = j then (prodEtaBasis hk u).repr f j * prodEigval (univEigval hk) u j else 0 := by
      intro k
      rw [inner_smul_left, RCLike.conj_to_real, inner_subspaceSolOp_prodEtaBasis]
      split_ifs with hkj
      · subst hkj; rfl
      · simp
    have hsum_eq : ∑' k : u → ℕ+,
        ⟪(prodEtaBasis hk u).repr f k • subspaceSolOp hk u (prodEtaBasis hk u k),
          subspaceSolOp hk u (prodEtaBasis hk u j)⟫ =
        (prodEtaBasis hk u).repr f j * prodEigval (univEigval hk) u j := by
      simp_rw [hsingle]
      exact tsum_ite_eq j _
    rw [hinner_has.tsum_eq, h0] at hsum_eq
    exact (mul_eq_zero.mp hsum_eq.symm).resolve_right (prodEigval_pos hk u j).ne'
  have hrep : (prodEtaBasis hk u).repr f = 0 := by
    ext j
    exact hcoeff j
  have hf0 : f = 0 := by
    rw [← (prodEtaBasis hk u).repr.symm_apply_apply f, hrep, map_zero]
  rw [hf0]
  exact Submodule.zero_mem ⊥

theorem subspaceSolOp_injective [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) : Function.Injective (subspaceSolOp hk u) := by
  change Function.Injective
    (subspaceSolOp hk u : SubspaceRKHS H₁ u →ₗ[ℝ] Lp ℝ 2 (prodMeasure ρ u))
  rw [← LinearMap.ker_eq_bot]
  exact ker_subspaceSolOp hk u

private lemma hilbertSchmidtEnergy_subspaceSolOp_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    (subspaceSolOp hk u).hilbertSchmidtEnergy (prodEtaBasis hk u) ≤
      ENNReal.ofReal (∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u)) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hterm : ∀ j : u → ℕ+, ‖subspaceSolOp hk u (prodEtaBasis hk u j)‖ₑ ^ 2 =
      ∫⁻ x : u → D, ENNReal.ofReal (prodEtaBasis hk u j x ^ 2) ∂(prodMeasure ρ u) := fun j ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_subspaceSolOp_sq_eq_integral hk u (prodEtaBasis hk u j)]
    refine ofReal_integral_eq_lintegral_ofReal ?_
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact (memLp_two_iff_integrable_sq
      (measurable_eval_subspace hk u (prodEtaBasis hk u j)).aestronglyMeasurable).mp
      (memLp_eval_subspace hk u (prodEtaBasis hk u j))
  have hsum_lint : ∑ j ∈ s,
      ∫⁻ x : u → D, ENNReal.ofReal (prodEtaBasis hk u j x ^ 2) ∂(prodMeasure ρ u) =
      ∫⁻ x : u → D, ∑ j ∈ s, ENNReal.ofReal (prodEtaBasis hk u j x ^ 2) ∂(prodMeasure ρ u) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← lintegral_add_left
        ((measurable_eval_subspace hk u (prodEtaBasis hk u a)).pow_const 2).ennreal_ofReal]
      refine lintegral_congr fun x ↦ ?_
      rw [Finset.sum_insert ha]
  calc
    ∑ j ∈ s, ‖subspaceSolOp hk u (prodEtaBasis hk u j)‖ₑ ^ 2
      = ∑ j ∈ s, ∫⁻ x : u → D, ENNReal.ofReal (prodEtaBasis hk u j x ^ 2) ∂(prodMeasure ρ u) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∫⁻ x : u → D, ∑ j ∈ s,
          ENNReal.ofReal (prodEtaBasis hk u j x ^ 2) ∂(prodMeasure ρ u) := hsum_lint
    _ = ∫⁻ x : u → D, ENNReal.ofReal (∑ j ∈ s, prodEtaBasis hk u j x ^ 2)
          ∂(prodMeasure ρ u) := by
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    _ ≤ ∫⁻ x : u → D, ENNReal.ofReal (prodKernel H₁ u x x) ∂(prodMeasure ρ u) := by
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        have hbessel : ∑ j ∈ s, prodEtaBasis hk u j x ^ 2 ≤
            ‖RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)‖ ^ 2 := by
          have hsum := (prodEtaBasis hk u).hasSum_inner_mul_inner
            (RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ))
            (RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ))
          have hle := sum_le_hasSum s (fun j _ ↦ by
            rw [real_inner_comm (prodEtaBasis hk u j)]
            exact mul_self_nonneg _) hsum
          simp only [real_inner_self_eq_norm_sq] at hle
          refine hle.trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
          have hj : ⟪prodEtaBasis hk u j, RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)⟫ =
              prodEtaBasis hk u j x := by
            simp
          rw [real_inner_comm, hj, sq]
        have hk_norm : ‖RKHS.kerFun (SubspaceRKHS H₁ u) x (1 : ℝ)‖ ^ 2 =
            prodKernel H₁ u x x := by
          rw [← real_inner_self_eq_norm_sq, ← scalarKernel_eq_inner, scalarKernel_subspaceRKHS]
        exact hk_norm ▸ hbessel
    _ = ENNReal.ofReal (∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u)) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_prodKernel_diag hk u)
          (Filter.Eventually.of_forall fun x ↦ prodKernel_diag_nonneg u x)).symm

theorem isCompactOperator_subspaceSolOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    IsCompactOperator (subspaceSolOp hk u) := by
  have hlt : (subspaceSolOp hk u).hilbertSchmidtEnergy (prodEtaBasis hk u) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := ∫ x : u → D, prodKernel H₁ u x x ∂(prodMeasure ρ u)))
      (hilbertSchmidtEnergy_subspaceSolOp_le hk u)
  have hsum : Summable fun n : ℕ ↦ ((subspaceSolOp hk u).singularValue n : ℝ) ^ 2 :=
    ((subspaceSolOp hk u).hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq
      (prodEtaBasis hk u)).mp hlt
  have htend_sq : Tendsto (fun n : ℕ ↦ ((subspaceSolOp hk u).singularValue n : ℝ) ^ 2)
      atTop (nhds 0) := hsum.tendsto_atTop_zero
  have htend_real : Tendsto (fun n : ℕ ↦ ((subspaceSolOp hk u).singularValue n : ℝ))
      atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦
        Real.sqrt (((subspaceSolOp hk u).singularValue n : ℝ) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa [Real.sqrt_sq (NNReal.coe_nonneg _)] using hsqrt
  exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue
    (NNReal.tendsto_coe.mp htend_real)

/-- Finite-variate Gram operator $W_{\mathbf{u}} = S_{\mathbf{u}}^* S_{\mathbf{u}}$. -/
def subspaceGramOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    SubspaceRKHS H₁ u →L[ℝ] SubspaceRKHS H₁ u :=
  ContinuousLinearMap.adjoint (subspaceSolOp hk u) ∘L subspaceSolOp hk u

theorem isCompactOperator_subspaceGramOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    IsCompactOperator (subspaceGramOp hk u) := by
  unfold subspaceGramOp
  exact (isCompactOperator_subspaceSolOp hk u).clm_comp
    (ContinuousLinearMap.adjoint (subspaceSolOp hk u))

theorem isSymmetric_subspaceGramOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    (subspaceGramOp hk u : SubspaceRKHS H₁ u →ₗ[ℝ] SubspaceRKHS H₁ u).IsSymmetric := by
  intro f g
  simp only [subspaceGramOp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Equation `eq:ortho_Hu`: $W_{\mathbf{u}}(\eta_{\mathbf{u}, \mathbf{j}}) =
\lambda_{\mathbf{u}, \mathbf{j}} \eta_{\mathbf{u}, \mathbf{j}}$. -/
theorem subspaceGramOp_prodEtaBasis [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) (j : u → ℕ+) :
    subspaceGramOp hk u (prodEtaBasis hk u j) =
      prodEigval (univEigval hk) u j • prodEtaBasis hk u j := by
  apply (prodEtaBasis hk u).repr.injective
  ext k
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  change ⟪prodEtaBasis hk u k,
      (ContinuousLinearMap.adjoint (subspaceSolOp hk u))
        (subspaceSolOp hk u (prodEtaBasis hk u j))⟫ =
    ⟪prodEtaBasis hk u k, prodEigval (univEigval hk) u j • prodEtaBasis hk u j⟫
  rw [ContinuousLinearMap.adjoint_inner_right, inner_subspaceSolOp_prodEtaBasis,
    inner_smul_right]
  by_cases hjk : k = j
  · subst hjk
    simp [(prodEtaBasis hk u).orthonormal.1 k]
  · simp [hjk, (prodEtaBasis hk u).orthonormal.2 hjk]

/-- Normalized $L^2$-singular functions $\bar{\eta}_{\mathbf{u}, \mathbf{j}} =
S_{\mathbf{u}}(\eta_{\mathbf{u}, \mathbf{j}}) / \sqrt{\lambda_{\mathbf{u}, \mathbf{j}}}$
(`eq:etaBar`). -/
def barEta [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (j : u → ℕ+) : Lp ℝ 2 (prodMeasure ρ u) :=
  (Real.sqrt (prodEigval (univEigval hk) u j))⁻¹ •
    subspaceSolOp hk u (prodEtaBasis hk u j)

theorem barEta_def [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+)
    (j : u → ℕ+) :
    barEta hk u j =
      (Real.sqrt (prodEigval (univEigval hk) u j))⁻¹ •
        subspaceSolOp hk u (prodEtaBasis hk u j) := by
  unfold barEta; rfl

theorem inner_barEta [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (j₁ j₂ : u → ℕ+) :
    ⟪barEta hk u j₁, barEta hk u j₂⟫ = if j₁ = j₂ then 1 else 0 := by
  rw [barEta_def, barEta_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_subspaceSolOp_prodEtaBasis]
  by_cases hjj : j₁ = j₂
  · subst hjj
    have hpos := prodEigval_pos hk u j₁
    simp only [ite_true]
    calc
      (Real.sqrt (prodEigval (univEigval hk) u j₁))⁻¹ *
          ((Real.sqrt (prodEigval (univEigval hk) u j₁))⁻¹ *
            prodEigval (univEigval hk) u j₁)
        = ((Real.sqrt (prodEigval (univEigval hk) u j₁))⁻¹ *
            (Real.sqrt (prodEigval (univEigval hk) u j₁))⁻¹) *
            (Real.sqrt (prodEigval (univEigval hk) u j₁) *
              Real.sqrt (prodEigval (univEigval hk) u j₁)) := by
            rw [Real.mul_self_sqrt hpos.le]; ring
      _ = 1 := by
            have hne : Real.sqrt (prodEigval (univEigval hk) u j₁) ≠ 0 :=
              (Real.sqrt_pos.mpr hpos).ne'
            field_simp
  · simp [hjj]

theorem orthonormal_barEta [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) : Orthonormal ℝ (barEta hk u) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  exact inner_barEta hk u j₁ j₂

/-- Equation `eq:svd_Su`: singular-value expansion of $S_{\mathbf{u}}$. -/
theorem hasSum_subspaceSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    HasSum (fun j : u → ℕ+ ↦
        (Real.sqrt (prodEigval (univEigval hk) u j) * ⟪f, prodEtaBasis hk u j⟫) •
          barEta hk u j)
      (subspaceSolOp hk u f) := by
  have hhas : HasSum (fun j : u → ℕ+ ↦
      (prodEtaBasis hk u).repr f j • subspaceSolOp hk u (prodEtaBasis hk u j))
      (subspaceSolOp hk u f) := by
    convert ((prodEtaBasis hk u).hasSum_repr f).map (subspaceSolOp hk u).toLinearMap
      (subspaceSolOp hk u).continuous using 1
    ext j
    simp
  refine hhas.congr_fun fun j ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt (prodEigval (univEigval hk) u j) :=
    Real.sqrt_pos.mpr (prodEigval_pos hk u j)
  rw [barEta_def, smul_smul, mul_right_comm, mul_inv_cancel₀ hsqrt_pos.ne', one_mul,
    HilbertBasis.repr_apply_apply, real_inner_comm]

theorem norm_subspaceSolOp_sq_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    ‖subspaceSolOp hk u f‖ ^ 2 ≤ univEigval hk 1 ^ u.card * ‖f‖ ^ 2 := by
  refine le_of_tendsto ((hasSum_subspaceSolOp hk u f).norm.pow 2) ?_
  filter_upwards with s
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have horth : ∀ i ∈ s,
      ⟪(Real.sqrt (prodEigval (univEigval hk) u i) * ⟪f, prodEtaBasis hk u i⟫) •
          barEta hk u i,
        ∑ j ∈ s, (Real.sqrt (prodEigval (univEigval hk) u j) * ⟪f, prodEtaBasis hk u j⟫) •
          barEta hk u j⟫ =
      prodEigval (univEigval hk) u i * ⟪f, prodEtaBasis hk u i⟫ ^ 2 := by
    intro i hi
    rw [inner_sum, Finset.sum_eq_single i]
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_barEta,
        ite_true, mul_one]
      have hsq : Real.sqrt (prodEigval (univEigval hk) u i) *
          Real.sqrt (prodEigval (univEigval hk) u i) = prodEigval (univEigval hk) u i :=
        Real.mul_self_sqrt (prodEigval_pos hk u i).le
      calc
        Real.sqrt (prodEigval (univEigval hk) u i) * ⟪f, prodEtaBasis hk u i⟫ *
            (Real.sqrt (prodEigval (univEigval hk) u i) * ⟪f, prodEtaBasis hk u i⟫)
          = (Real.sqrt (prodEigval (univEigval hk) u i) *
              Real.sqrt (prodEigval (univEigval hk) u i)) * ⟪f, prodEtaBasis hk u i⟫ ^ 2 := by
              ring
        _ = prodEigval (univEigval hk) u i * ⟪f, prodEtaBasis hk u i⟫ ^ 2 := by rw [hsq]
    · intro j _ hji
      simp [inner_smul_left, inner_smul_right, inner_barEta, hji.symm]
    · intro hnot
      exact (hnot hi).elim
  rw [Finset.sum_congr rfl horth]
  have hparseval : HasSum (fun i : u → ℕ+ ↦ ⟪f, prodEtaBasis hk u i⟫ ^ 2) (‖f‖ ^ 2) := by
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using
      (prodEtaBasis hk u).hasSum_inner_mul_inner f f
  calc
    ∑ i ∈ s, prodEigval (univEigval hk) u i * ⟪f, prodEtaBasis hk u i⟫ ^ 2
      ≤ ∑ i ∈ s, univEigval hk 1 ^ u.card * ⟪f, prodEtaBasis hk u i⟫ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (prodEigval_le_pow hk u i) (sq_nonneg _)
    _ = univEigval hk 1 ^ u.card * ∑ i ∈ s, ⟪f, prodEtaBasis hk u i⟫ ^ 2 := by
        simp [Finset.mul_sum]
    _ ≤ univEigval hk 1 ^ u.card * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum s (fun i _ ↦ sq_nonneg _) hparseval)
          (pow_nonneg (univEigval_pos hk 1).le _)

theorem opNorm_subspaceSolOp_sq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) :
    ‖subspaceSolOp hk u‖ ^ 2 = univEigval hk 1 ^ u.card := by
  have hpow_nn : 0 ≤ univEigval hk 1 ^ u.card := pow_nonneg (univEigval_pos hk 1).le _
  apply le_antisymm
  · have hbound : ‖subspaceSolOp hk u‖ ≤ Real.sqrt (univEigval hk 1 ^ u.card) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hpow_nn]
      exact norm_subspaceSolOp_sq_le hk u f
    calc
      ‖subspaceSolOp hk u‖ ^ 2 ≤ (Real.sqrt (univEigval hk 1 ^ u.card)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = univEigval hk 1 ^ u.card := Real.sq_sqrt hpow_nn
  · have h1 := (subspaceSolOp hk u).le_opNorm (prodEtaBasis hk u (fun _ ↦ 1))
    rw [(prodEtaBasis hk u).orthonormal.1 _, mul_one] at h1
    have hsq : ‖subspaceSolOp hk u (prodEtaBasis hk u (fun _ ↦ 1))‖ ^ 2 ≤
        ‖subspaceSolOp hk u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← real_inner_self_eq_norm_sq, inner_subspaceSolOp_prodEtaBasis] at hsq
    simp only [ite_true, prodEigval_def, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe] at hsq
    exact hsq

end SubspaceSolOp

end Papers.arxiv_2301_13177

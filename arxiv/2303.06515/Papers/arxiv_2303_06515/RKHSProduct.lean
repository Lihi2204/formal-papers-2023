module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Papers.arxiv_2303_06515.ProblemSetting
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
import PaperLib.Analysis.PositiveDefinite.Aronszajn

/-!
# Product Reproducing Kernel Hilbert Spaces and Universal Kernel Approximation

Formalizes the RKHS overview (Appendix A, Definition 1 `\label{rkhs}` and reproducing property
`\eqref{rep_prop}`), the multistage Cartesian product Hilbert space
$\mathcal{H} = \mathcal{H}_1^{r_1} \times \dots \times \mathcal{H}_T^{r_T}$ (Section 3), canonical
reproducing atoms and gradient feature atoms, and uniform approximation of continuous augmented
decision rules via universal stage kernels (`TauCeti.IsUniversalKernel`).

## Main declarations

* `Papers.arxiv_2303_06515.stageKernel`, `Papers.arxiv_2303_06515.stageKernel_symm`,
  `Papers.arxiv_2303_06515.posSemidef_stageKernel`,
  `Papers.arxiv_2303_06515.inner_sum_scalarKer_eq`,
  `Papers.arxiv_2303_06515.scalarKer_dense`: scalar stage kernel $K_t$, positive
  semidefiniteness, finite-combination inner-product formula (Definition 1), and density.
* `Papers.arxiv_2303_06515.ProductRKHS`, `Papers.arxiv_2303_06515.productRKHS_inner_eq`,
  `Papers.arxiv_2303_06515.productRKHS_norm_sq`,
  `Papers.arxiv_2303_06515.coordEmbed`, `Papers.arxiv_2303_06515.productAtom`,
  `Papers.arxiv_2303_06515.inner_productAtom_left`: Cartesian product Hilbert space
  $\mathcal{H}$ and coordinatewise reproducing atoms.
* `Papers.arxiv_2303_06515.evalStage`, `Papers.arxiv_2303_06515.evalDecision`,
  `Papers.arxiv_2303_06515.stageGradAtom`, `Papers.arxiv_2303_06515.fullGradAtom`,
  `Papers.arxiv_2303_06515.inner_fullGradAtom_left`,
  `Papers.arxiv_2303_06515.norm_fullGradAtom_sq`: evaluation operators and vector gradient
  feature liftings.
* `Papers.arxiv_2303_06515.toContinuousMapStage`, `Papers.arxiv_2303_06515.toAugmentedRule`,
  `Papers.arxiv_2303_06515.exists_productRKHS_dist_evalDecision_lt`: continuous embedding into
  `AugmentedRule` and uniform approximation under universal kernels.

## Source correspondence

* Section 3 (lines 251–260): `ProductRKHS`, `productRKHS_inner_eq`, `evalDecision`.
* Appendix A (lines 789–803, Definition 1 `\label{rkhs}`, `\eqref{rep_prop}`): `stageKernel`,
  `posSemidef_stageKernel`, `inner_sum_scalarKer_eq`, `scalarKer_dense`,
  `exists_productRKHS_dist_evalDecision_lt`.

## Formalization Notes

None in Definition 1, `\eqref{rep_prop}`, or Section 3's product inner product.
-/

public section

noncomputable section

open InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

section StageKernel

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

/-- Scalar reproducing kernel $K_t(\mathbf{z}_{0:t-1}, \mathbf{z}'_{0:t-1})$ associated with the
stage-$t$ Hilbert space $\mathcal{H}_t$. -/
def stageKernel (t : Fin T) (z₁ z₂ : PrefixData X W t) : ℝ :=
  RKHS.kernel (H t) z₁ z₂ 1

theorem stageKernel_def (t : Fin T) (z₁ z₂ : PrefixData X W t) :
    stageKernel H t z₁ z₂ = RKHS.kernel (H t) z₁ z₂ 1 := by
  rw [stageKernel]

/-- Exact reproducing inner-product formula
$\langle K_t(\mathbf{z}_1, \cdot), K_t(\mathbf{z}_2, \cdot) \rangle_{\mathcal{H}_t} =
K_t(\mathbf{z}_1, \mathbf{z}_2)$. -/
theorem inner_scalarKer_scalarKer_eq (t : Fin T) (z₁ z₂ : PrefixData X W t) :
    ⟪RKHS.scalarKer (H t) z₁, RKHS.scalarKer (H t) z₂⟫_ℝ = stageKernel H t z₁ z₂ := by
  have h := RKHS.kernel_inner (H t) z₁ z₂ (1 : ℝ) 1
  have h1 : ⟪RKHS.kernel (H t) z₁ z₂ (1 : ℝ), (1 : ℝ)⟫_ℝ = RKHS.kernel (H t) z₁ z₂ 1 := by simp
  rw [← RKHS.scalarKer_def, ← RKHS.scalarKer_def, h1, real_inner_comm] at h
  rw [stageKernel_def, ← h]

/-- Symmetry $K_t(\mathbf{z}_1, \mathbf{z}_2) = K_t(\mathbf{z}_2, \mathbf{z}_1)$ of the real
stage kernel. -/
theorem stageKernel_symm (t : Fin T) (z₁ z₂ : PrefixData X W t) :
    stageKernel H t z₁ z₂ = stageKernel H t z₂ z₁ := by
  rw [← inner_scalarKer_scalarKer_eq, real_inner_comm, inner_scalarKer_scalarKer_eq]

/-- Pointwise evaluation of `RKHS.scalarKer (H t) z₁` equals `stageKernel H t z₁`. -/
theorem scalarKer_apply_eq_stageKernel (t : Fin T) (z₁ z₂ : PrefixData X W t) :
    RKHS.scalarKer (H t) z₁ z₂ = stageKernel H t z₁ z₂ := by
  rw [RKHS.scalarKer_apply, ← stageKernel_def, stageKernel_symm]

/-- Squared Hilbert norm $\|K_t(\mathbf{z}, \cdot)\|_{\mathcal{H}_t}^2 = K_t(\mathbf{z},
\mathbf{z})$. -/
theorem norm_scalarKer_sq (t : Fin T) (z : PrefixData X W t) :
    ‖RKHS.scalarKer (H t) z‖ ^ 2 = stageKernel H t z z := by
  rw [← real_inner_self_eq_norm_sq, inner_scalarKer_scalarKer_eq]

/-- Nonnegativity $0 \le K_t(\mathbf{z}, \mathbf{z})$ on the kernel diagonal. -/
theorem stageKernel_nonneg_diag (t : Fin T) (z : PrefixData X W t) :
    0 ≤ stageKernel H t z z := by
  rw [← norm_scalarKer_sq]
  exact sq_nonneg _

/-- Positive semidefiniteness of the stage-$t$ kernel matrix (`Appendix A`). -/
theorem posSemidef_stageKernel (t : Fin T) :
    Matrix.PosSemidef (stageKernel (X := X) (W := W) H t) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H t) fun x y ↦
    (stageKernel_def H t x y).symm).1

/-- Bilinear inner-product formula (Appendix A, Definition 1 `\label{rkhs}`) for finite linear
combinations of kernel sections in $\mathcal{H}_t$. -/
theorem inner_sum_scalarKer_eq {L₁ L₂ : ℕ} (t : Fin T)
    (a : Fin L₁ → ℝ) (z₁ : Fin L₁ → PrefixData X W t)
    (b : Fin L₂ → ℝ) (z₂ : Fin L₂ → PrefixData X W t) :
    ⟪∑ i : Fin L₁, a i • RKHS.scalarKer (H t) (z₁ i),
      ∑ j : Fin L₂, b j • RKHS.scalarKer (H t) (z₂ j)⟫_ℝ =
      ∑ i : Fin L₁, ∑ j : Fin L₂, a i * b j * stageKernel H t (z₁ i) (z₂ j) := by
  rw [sum_inner (𝕜 := ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum (𝕜 := ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, conj_trivial, inner_scalarKer_scalarKer_eq]
  ring

/-- Density of finite linear combinations of scalar kernels in $\mathcal{H}_t$ (Appendix A,
Definition 1 `\label{rkhs}`). -/
theorem scalarKer_dense (t : Fin T) :
    (Submodule.span ℝ (Set.range (RKHS.scalarKer (H t)))).topologicalClosure = ⊤ := by
  have hsub : Submodule.span ℝ {RKHS.kerFun (H t) z v | (z : PrefixData X W t) (v : ℝ)} ≤
      Submodule.span ℝ (Set.range (RKHS.scalarKer (H t))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, v, rfl⟩
    rw [show RKHS.kerFun (H t) z v = v • RKHS.scalarKer (H t) z by
      rw [RKHS.scalarKer_def, ← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨z, rfl⟩)
  exact top_unique ((RKHS.kerFun_dense (H t)).symm ▸ Submodule.topologicalClosure_mono hsub)

/-- Continuity of the operator-valued kernel `RKHS.kernel (H t)` from joint continuity of the
scalar `stageKernel H t`. -/
theorem continuous_kernel_of_continuous_stageKernel [TopologicalSpace X]
    [∀ s, TopologicalSpace (W s)] (t : Fin T)
    (hk : Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2)) :
    Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ RKHS.kernel (H t) p.1 p.2) := by
  have hfac : (fun p : PrefixData X W t × PrefixData X W t ↦ RKHS.kernel (H t) p.1 p.2) =
      fun p ↦ stageKernel H t p.1 p.2 • ContinuousLinearMap.id ℝ ℝ := by
    funext p
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change RKHS.kernel (H t) p.1 p.2 x =
      (stageKernel H t p.1 p.2 • ContinuousLinearMap.id ℝ ℝ) x
    calc RKHS.kernel (H t) p.1 p.2 x
        = RKHS.kernel (H t) p.1 p.2 (x • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = x * stageKernel H t p.1 p.2 := by rw [map_smul, smul_eq_mul, stageKernel_def]
      _ = (stageKernel H t p.1 p.2 • ContinuousLinearMap.id ℝ ℝ) x := by
          simp [smul_eq_mul, mul_comm]
  rw [hfac]
  exact hk.smul continuous_const

/-- Continuity of every function $f \in \mathcal{H}_t$ when the scalar kernel `stageKernel H t`
is jointly continuous. -/
theorem continuous_stageFun_of_continuous_stageKernel [TopologicalSpace X]
    [∀ s, TopologicalSpace (W s)] (t : Fin T)
    (hk : Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2)) (f : H t) :
    Continuous (f : PrefixData X W t → ℝ) :=
  RKHS.continuous_of_continuous_kernel (continuous_kernel_of_continuous_stageKernel H t hk) f

end StageKernel

section ProductSpace

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] (r : Fin T → ℕ)

/-- Cartesian product Hilbert space
$\mathcal{H} = \mathcal{H}_1^{r_1} \times \dots \times \mathcal{H}_T^{r_T}$ with $\ell^2$ inner
product (`Section 3`). -/
abbrev ProductRKHS : Type _ :=
  PiLp 2 fun t : Fin T ↦ PiLp 2 fun _ : Fin (r t) ↦ H t

/-- Squared Hilbert norm $\| \mathbf{u} \|_{\mathcal{H}}^2 =
\sum_{t=1}^T \sum_{i=1}^{r_t} \| u_{t,i} \|_{\mathcal{H}_t}^2$. -/
theorem productRKHS_norm_sq (u : ProductRKHS H r) :
    ‖u‖ ^ 2 = ∑ t : Fin T, ∑ i : Fin (r t), ‖u t i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

/-- Explicit inner product formula on `ProductRKHS H r`:
$\langle \mathbf{u}, \mathbf{v} \rangle_{\mathcal{H}} =
\sum_{t=1}^T \sum_{i=1}^{r_t} \langle u_{t,i}, v_{t,i} \rangle_{\mathcal{H}_t}$. -/
theorem productRKHS_inner_eq [∀ t, InnerProductSpace ℝ (H t)] (u v : ProductRKHS H r) :
    ⟪u, v⟫_ℝ = ∑ t : Fin T, ∑ i : Fin (r t), ⟪u t i, v t i⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.inner_apply]

variable [∀ t, InnerProductSpace ℝ (H t)]

/-- Canonical isometric embedding of $\mathcal{H}_t$ into coordinate $(t, i)$ of
`ProductRKHS H r`. -/
def coordEmbed (t : Fin T) (i : Fin (r t)) : H t →ₗᵢ[ℝ] ProductRKHS H r where
  toFun f := WithLp.toLp 2
    (Pi.single (M := fun s ↦ PiLp 2 fun _ : Fin (r s) ↦ H s) t
      (WithLp.toLp 2 (Pi.single i f)))
  map_add' f g := by ext s j; simp [Pi.single_add]
  map_smul' c f := by ext s j; simp [Pi.single_smul]
  norm_map' f := by
    let v : ProductRKHS H r := WithLp.toLp 2
      (Pi.single (M := fun s ↦ PiLp 2 fun _ : Fin (r s) ↦ H s) t
        (WithLp.toLp 2 (Pi.single i f)))
    have hv_apply (s : Fin T) :
        v s = Pi.single (M := fun s ↦ PiLp 2 fun _ : Fin (r s) ↦ H s) t
          (WithLp.toLp 2 (Pi.single i f)) s := rfl
    have hsq : ‖v‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [productRKHS_norm_sq, Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single i]
        · rw [show v t i = f by rw [hv_apply, Pi.single_eq_same]; simp]
        · intro j _ hji
          rw [show v t j = 0 by rw [hv_apply, Pi.single_eq_same]; simp [hji],
            norm_zero, sq, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro s _ hst
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [show v s j = 0 by rw [hv_apply, Pi.single_eq_of_ne hst]; simp,
            norm_zero, sq, mul_zero]
      · intro ht; exact (ht (Finset.mem_univ t)).elim
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

theorem coordEmbed_apply_same (t : Fin T) (i : Fin (r t)) (f : H t) :
    coordEmbed H r t i f t i = f := by
  change (Pi.single (M := fun s ↦ PiLp 2 fun _ : Fin (r s) ↦ H s) t
    (WithLp.toLp 2 (Pi.single i f)) t).ofLp i = f
  rw [Pi.single_eq_same]; simp

theorem coordEmbed_apply_of_ne_coord (t : Fin T) {i j : Fin (r t)} (hij : j ≠ i) (f : H t) :
    coordEmbed H r t i f t j = 0 := by
  change (Pi.single (M := fun s ↦ PiLp 2 fun _ : Fin (r s) ↦ H s) t
    (WithLp.toLp 2 (Pi.single i f)) t).ofLp j = 0
  rw [Pi.single_eq_same]; simp [hij]

theorem coordEmbed_apply_of_ne_stage {t s : Fin T} (hst : s ≠ t) (i : Fin (r t))
    (j : Fin (r s)) (f : H t) :
    coordEmbed H r t i f s j = 0 := by
  change (Pi.single (M := fun s ↦ PiLp 2 fun _ : Fin (r s) ↦ H s) t
    (WithLp.toLp 2 (Pi.single i f)) s).ofLp j = 0
  rw [Pi.single_eq_of_ne hst]; simp

/-- Inner product of `coordEmbed H r t i f` with `u : ProductRKHS H r`. -/
@[simp, grind =]
theorem inner_coordEmbed_left (t : Fin T) (i : Fin (r t)) (f : H t) (u : ProductRKHS H r) :
    ⟪coordEmbed H r t i f, u⟫_ℝ = ⟪f, u t i⟫_ℝ := by
  rw [productRKHS_inner_eq, Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single i]
    · rw [coordEmbed_apply_same]
    · intro j _ hji; rw [coordEmbed_apply_of_ne_coord H r t hji, inner_zero_left]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro s _ hst
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [coordEmbed_apply_of_ne_stage H r hst, inner_zero_left]
  · intro ht; exact (ht (Finset.mem_univ t)).elim

/-- Inner product of `u : ProductRKHS H r` with `coordEmbed H r t i f`. -/
@[simp, grind =]
theorem inner_coordEmbed_right (t : Fin T) (i : Fin (r t)) (f : H t) (u : ProductRKHS H r) :
    ⟪u, coordEmbed H r t i f⟫_ℝ = ⟪u t i, f⟫_ℝ := by
  rw [real_inner_comm, inner_coordEmbed_left, real_inner_comm]

end ProductSpace

section EvaluationOperators

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) {r : Fin T → ℕ}

/-- Stage-$t$ vector evaluation $\mathbf{u}_t(\mathbf{z}_{0:t-1}) \in \mathbb{R}^{r_t}$. -/
def evalStage [∀ t, FunLike (H t) (PrefixData X W t) ℝ] (u : ProductRKHS H r) (t : Fin T)
    (zPref : PrefixData X W t) : EuclideanSpace ℝ (Fin (r t)) :=
  WithLp.toLp 2 fun i ↦ u t i zPref

theorem evalStage_def [∀ t, FunLike (H t) (PrefixData X W t) ℝ] (u : ProductRKHS H r)
    (t : Fin T) (zPref : PrefixData X W t) :
    evalStage H u t zPref = WithLp.toLp 2 fun i ↦ u t i zPref := by
  rw [evalStage]

@[simp, grind =]
theorem evalStage_apply [∀ t, FunLike (H t) (PrefixData X W t) ℝ] (u : ProductRKHS H r)
    (t : Fin T) (zPref : PrefixData X W t) (i : Fin (r t)) :
    evalStage H u t zPref i = u t i zPref := by
  rw [evalStage_def]

/-- Full multistage decision evaluation $\mathbf{u}(\mathbf{z}) =
(\mathbf{u}_1(\mathbf{z}_0), \dots, \mathbf{u}_T(\mathbf{z}_{0:T-1})) \in \text{DecisionVec}$. -/
def evalDecision [∀ t, FunLike (H t) (PrefixData X W t) ℝ] (u : ProductRKHS H r)
    (z : FullData X W) : DecisionVec T r :=
  WithLp.toLp 2 fun t ↦ evalStage H u t (prefixDataProj t z)

theorem evalDecision_def [∀ t, FunLike (H t) (PrefixData X W t) ℝ] (u : ProductRKHS H r)
    (z : FullData X W) :
    evalDecision H u z = WithLp.toLp 2 fun t ↦ evalStage H u t (prefixDataProj t z) := by
  rw [evalDecision]

@[simp, grind =]
theorem evalDecision_apply [∀ t, FunLike (H t) (PrefixData X W t) ℝ] (u : ProductRKHS H r)
    (z : FullData X W) (t : Fin T) :
    evalDecision H u z t = evalStage H u t (prefixDataProj t z) := by
  rw [evalDecision_def]

variable [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

@[simp, grind =]
theorem evalStage_zero (t : Fin T) (zPref : PrefixData X W t) :
    evalStage H (0 : ProductRKHS H r) t zPref = 0 := by
  ext i; simp [evalStage_apply]

@[simp, grind =]
theorem evalStage_add (u v : ProductRKHS H r) (t : Fin T) (zPref : PrefixData X W t) :
    evalStage H (u + v) t zPref = evalStage H u t zPref + evalStage H v t zPref := by
  ext i; simp [evalStage_apply]

@[simp, grind =]
theorem evalStage_sub (u v : ProductRKHS H r) (t : Fin T) (zPref : PrefixData X W t) :
    evalStage H (u - v) t zPref = evalStage H u t zPref - evalStage H v t zPref := by
  ext i; simp [evalStage_apply]

@[simp, grind =]
theorem evalStage_smul (c : ℝ) (u : ProductRKHS H r) (t : Fin T) (zPref : PrefixData X W t) :
    evalStage H (c • u) t zPref = c • evalStage H u t zPref := by
  ext i; simp [evalStage_apply]

@[simp, grind =]
theorem evalDecision_zero (z : FullData X W) :
    evalDecision H (0 : ProductRKHS H r) z = 0 := by
  ext t i; simp [evalDecision_apply]

@[simp, grind =]
theorem evalDecision_add (u v : ProductRKHS H r) (z : FullData X W) :
    evalDecision H (u + v) z = evalDecision H u z + evalDecision H v z := by
  ext t i; simp [evalDecision_apply]

@[simp, grind =]
theorem evalDecision_sub (u v : ProductRKHS H r) (z : FullData X W) :
    evalDecision H (u - v) z = evalDecision H u z - evalDecision H v z := by
  ext t i; simp [evalDecision_apply]

@[simp, grind =]
theorem evalDecision_smul (c : ℝ) (u : ProductRKHS H r) (z : FullData X W) :
    evalDecision H (c • u) z = c • evalDecision H u z := by
  ext t i; simp [evalDecision_apply]

@[simp, grind =]
theorem evalDecision_neg (u : ProductRKHS H r) (z : FullData X W) :
    evalDecision H (-u) z = -evalDecision H u z := by
  ext t i; simp [evalDecision_apply]

end EvaluationOperators

section AtomsAndEvaluation

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] (r : Fin T → ℕ)

/-- Reproducing basis atom at stage $t$, coordinate $i$, and prefix $\mathbf{z}_{0:t-1}$ inside
`ProductRKHS H r`. -/
def productAtom (t : Fin T) (i : Fin (r t)) (zPref : PrefixData X W t) : ProductRKHS H r :=
  coordEmbed H r t i (RKHS.scalarKer (H t) zPref)

theorem productAtom_def (t : Fin T) (i : Fin (r t)) (zPref : PrefixData X W t) :
    productAtom H r t i zPref = coordEmbed H r t i (RKHS.scalarKer (H t) zPref) := by
  rw [productAtom]

/-- Multistage reproducing property (`\eqref{rep_prop}`):
$\langle \text{atom}_{t,i}(\mathbf{z}_{0:t-1}), \mathbf{u} \rangle_{\mathcal{H}} =
u_{t,i}(\mathbf{z}_{0:t-1})$. -/
@[simp, grind =]
theorem inner_productAtom_left (t : Fin T) (i : Fin (r t)) (zPref : PrefixData X W t)
    (u : ProductRKHS H r) :
    ⟪productAtom H r t i zPref, u⟫_ℝ = u t i zPref := by
  rw [productAtom_def, inner_coordEmbed_left, RKHS.inner_scalarKer_left]

/-- Symmetric multistage reproducing property. -/
@[simp, grind =]
theorem inner_productAtom_right (t : Fin T) (i : Fin (r t)) (zPref : PrefixData X W t)
    (u : ProductRKHS H r) :
    ⟪u, productAtom H r t i zPref⟫_ℝ = u t i zPref := by
  rw [real_inner_comm, inner_productAtom_left]

/-- Squared norm of a coordinate reproducing atom equals $K_t(\mathbf{z}_{0:t-1},
\mathbf{z}_{0:t-1})$. -/
@[simp, grind =]
theorem norm_productAtom_sq (t : Fin T) (i : Fin (r t)) (zPref : PrefixData X W t) :
    ‖productAtom H r t i zPref‖ ^ 2 = stageKernel H t zPref zPref := by
  rw [productAtom_def, (coordEmbed H r t i).norm_map, norm_scalarKer_sq]

/-- Inner product between two atoms at the same stage and coordinate equals `stageKernel`. -/
theorem inner_productAtom_same (t : Fin T) (i : Fin (r t)) (z₁ z₂ : PrefixData X W t) :
    ⟪productAtom H r t i z₁, productAtom H r t i z₂⟫_ℝ = stageKernel H t z₁ z₂ := by
  rw [productAtom_def, productAtom_def, inner_coordEmbed_left, coordEmbed_apply_same,
    inner_scalarKer_scalarKer_eq]

/-- Orthogonality of atoms at distinct coordinates within the same stage. -/
theorem inner_productAtom_of_ne_coord (t : Fin T) {i j : Fin (r t)} (hij : i ≠ j)
    (z₁ z₂ : PrefixData X W t) :
    ⟪productAtom H r t i z₁, productAtom H r t j z₂⟫_ℝ = 0 := by
  rw [productAtom_def, productAtom_def, inner_coordEmbed_left,
    coordEmbed_apply_of_ne_coord H r t hij, inner_zero_right]

/-- Orthogonality of atoms at distinct stages. -/
theorem inner_productAtom_of_ne_stage {t s : Fin T} (hts : t ≠ s)
    (i : Fin (r t)) (j : Fin (r s)) (z₁ : PrefixData X W t) (z₂ : PrefixData X W s) :
    ⟪productAtom H r t i z₁, productAtom H r s j z₂⟫_ℝ = 0 := by
  rw [productAtom_def, productAtom_def, inner_coordEmbed_left,
    coordEmbed_apply_of_ne_stage H r hts, inner_zero_right]

variable {r}

/-- Stage-$t$ gradient feature lifting $\mathbf{v}_t \cdot K_t(\mathbf{z}_{0:t-1}, \cdot)$
(`Section 4.1`). -/
def stageGradAtom (t : Fin T) (v : EuclideanSpace ℝ (Fin (r t)))
    (zPref : PrefixData X W t) : ProductRKHS H r :=
  ∑ i : Fin (r t), v i • productAtom H r t i zPref

theorem stageGradAtom_def (t : Fin T) (v : EuclideanSpace ℝ (Fin (r t)))
    (zPref : PrefixData X W t) :
    stageGradAtom H t v zPref = ∑ i : Fin (r t), v i • productAtom H r t i zPref := by
  rw [stageGradAtom]

/-- Inner product of `stageGradAtom H t v zPref` with `u : ProductRKHS H r` equals
$\langle \mathbf{v}, \mathbf{u}_t(\mathbf{z}_{0:t-1}) \rangle_{\mathbb{R}^{r_t}}$. -/
@[simp, grind =]
theorem inner_stageGradAtom_left (t : Fin T) (v : EuclideanSpace ℝ (Fin (r t)))
    (zPref : PrefixData X W t) (u : ProductRKHS H r) :
    ⟪stageGradAtom H t v zPref, u⟫_ℝ = ⟪v, evalStage H u t zPref⟫_ℝ := by
  rw [stageGradAtom_def, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, conj_trivial, inner_productAtom_left, evalStage_apply,
    real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

private lemma evalStage_stageGradAtom (t : Fin T) (v : EuclideanSpace ℝ (Fin (r t)))
    (zPref : PrefixData X W t) (i : Fin (r t)) :
    evalStage H (stageGradAtom H t v zPref) t zPref i = stageKernel H t zPref zPref * v i := by
  rw [evalStage_apply, ← inner_productAtom_left, stageGradAtom_def, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right, inner_productAtom_same]; ring
  · intro j _ hji
    rw [inner_smul_right, inner_productAtom_of_ne_coord H r t hji.symm, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Squared Hilbert norm $\| \text{stageGradAtom} \|^2 = K_t(\mathbf{z}_{0:t-1}, \mathbf{z}_{0:t-1})
\| \mathbf{v} \|^2$. -/
theorem norm_stageGradAtom_sq (t : Fin T) (v : EuclideanSpace ℝ (Fin (r t)))
    (zPref : PrefixData X W t) :
    ‖stageGradAtom H t v zPref‖ ^ 2 = stageKernel H t zPref zPref * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stageGradAtom_left, PiLp.inner_apply,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalStage_stageGradAtom, RCLike.inner_apply, conj_trivial]
  ring

/-- Full multistage gradient feature lifting
$\sum_{t=1}^T \mathbf{v}_t K_t(\mathbf{z}_{0:t-1}, \cdot) \in \mathcal{H}$
(`\eqref{grad_computation}`). -/
def fullGradAtom (v : DecisionVec T r) (z : FullData X W) : ProductRKHS H r :=
  ∑ t : Fin T, stageGradAtom H t (v t) (prefixDataProj t z)

theorem fullGradAtom_def (v : DecisionVec T r) (z : FullData X W) :
    fullGradAtom H v z = ∑ t : Fin T, stageGradAtom H t (v t) (prefixDataProj t z) := by
  rw [fullGradAtom]

/-- Inner product of `fullGradAtom H v z` with `u : ProductRKHS H r` equals
$\langle \mathbf{v}, \mathbf{u}(\mathbf{z}) \rangle$. -/
@[simp, grind =]
theorem inner_fullGradAtom_left (v : DecisionVec T r) (z : FullData X W)
    (u : ProductRKHS H r) :
    ⟪fullGradAtom H v z, u⟫_ℝ = ⟪v, evalDecision H u z⟫_ℝ := by
  rw [fullGradAtom_def, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_stageGradAtom_left, evalDecision_apply]

/-- Orthogonality of `stageGradAtom` across distinct stages. -/
theorem inner_stageGradAtom_of_ne {t s : Fin T} (hts : t ≠ s)
    (v₁ : EuclideanSpace ℝ (Fin (r t))) (v₂ : EuclideanSpace ℝ (Fin (r s)))
    (z₁ : PrefixData X W t) (z₂ : PrefixData X W s) :
    ⟪stageGradAtom H t v₁ z₁, stageGradAtom H s v₂ z₂⟫_ℝ = 0 := by
  rw [stageGradAtom_def, stageGradAtom_def, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_left, conj_trivial, inner_sum]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by
    rw [inner_smul_right, inner_productAtom_of_ne_stage H r hts, mul_zero])

/-- Squared Hilbert norm $\| \text{fullGradAtom}(v, \mathbf{z}) \|^2 =
\sum_t K_t(\mathbf{z}_{0:t-1}, \mathbf{z}_{0:t-1}) \|v_t\|^2$. -/
theorem norm_fullGradAtom_sq (v : DecisionVec T r) (z : FullData X W) :
    ‖fullGradAtom H v z‖ ^ 2 =
      ∑ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) * ‖v t‖ ^ 2 := by
  let g : Fin T → ProductRKHS H r := fun t ↦ stageGradAtom H t (v t) (prefixDataProj t z)
  have hfg : fullGradAtom H v z = ∑ t : Fin T, g t := fullGradAtom_def H v z
  rw [← real_inner_self_eq_norm_sq, hfg, sum_inner]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single t]
  · dsimp only [g]
    rw [real_inner_self_eq_norm_sq, norm_stageGradAtom_sq]
  · intro s _ hst
    dsimp only [g]
    exact inner_stageGradAtom_of_ne H hst.symm (v t) (v s)
      (prefixDataProj t z) (prefixDataProj s z)
  · intro ht; exact (ht (Finset.mem_univ t)).elim

/-- Uniform Hilbert-space evaluation operator norm bound when
$K_t(\mathbf{z}_{0:t-1}, \mathbf{z}_{0:t-1}) \le K_{\max}$. -/
theorem norm_fullGradAtom_le_of_kernel_le (v : DecisionVec T r) (z : FullData X W)
    {Kmax : ℝ} (hKmax : 0 ≤ Kmax)
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ Kmax) :
    ‖fullGradAtom H v z‖ ≤ √Kmax * ‖v‖ := by
  have hsq : ‖fullGradAtom H v z‖ ^ 2 ≤ (√Kmax * ‖v‖) ^ 2 := by
    calc ‖fullGradAtom H v z‖ ^ 2
        = ∑ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) * ‖v t‖ ^ 2 :=
          norm_fullGradAtom_sq H v z
      _ ≤ ∑ t : Fin T, Kmax * ‖v t‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hk t) (sq_nonneg _)
      _ = Kmax * ∑ t : Fin T, ‖v t‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (√Kmax * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hKmax, PiLp.norm_sq_eq_of_L2]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Continuity of `u ↦ evalDecision H u z` as a linear map at any fixed $\mathbf{z}$. -/
def evalDecisionCLM (z : FullData X W) : ProductRKHS H r →L[ℝ] DecisionVec T r :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ evalDecision H u z
      map_add' := fun u v ↦ evalDecision_add H u v z
      map_smul' := fun c u ↦ evalDecision_smul H c u z }
    (√(∑ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z)))
    fun u ↦ by
      have hsq : ‖evalDecision H u z‖ ^ 2 ≤
          (√(∑ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z)) *
            ‖u‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hstage : ∀ t : Fin T,
            ‖evalStage H u t (prefixDataProj t z)‖ ^ 2 ≤
              stageKernel H t (prefixDataProj t z) (prefixDataProj t z) *
                ‖u‖ ^ 2 := fun t ↦ by
          rw [EuclideanSpace.real_norm_sq_eq]
          calc ∑ i : Fin (r t), (u t i (prefixDataProj t z)) ^ 2
              = ∑ i : Fin (r t), ⟪productAtom H r t i (prefixDataProj t z), u⟫_ℝ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_productAtom_left]
            _ ≤ ∑ i : Fin (r t),
                  (‖productAtom H r t i (prefixDataProj t z)‖ ^ 2) * ‖u t i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [productAtom_def, inner_coordEmbed_left]
                have hcs : ‖⟪RKHS.scalarKer (H t) (prefixDataProj t z), u t i⟫_ℝ‖ ≤
                    ‖RKHS.scalarKer (H t) (prefixDataProj t z)‖ * ‖u t i‖ :=
                  abs_real_inner_le_norm _ _
                have hpow : ⟪RKHS.scalarKer (H t) (prefixDataProj t z), u t i⟫_ℝ ^ 2 ≤
                    ‖coordEmbed H r t i (RKHS.scalarKer (H t) (prefixDataProj t z))‖ ^ 2 *
                      ‖u t i‖ ^ 2 := by
                  calc ⟪RKHS.scalarKer (H t) (prefixDataProj t z), u t i⟫_ℝ ^ 2
                      ≤ (‖RKHS.scalarKer (H t) (prefixDataProj t z)‖ * ‖u t i‖) ^ 2 := by
                        simpa [Real.norm_eq_abs, sq_abs] using
                          pow_le_pow_left₀ (norm_nonneg _) hcs 2
                    _ = ‖coordEmbed H r t i (RKHS.scalarKer (H t) (prefixDataProj t z))‖ ^ 2 *
                          ‖u t i‖ ^ 2 := by
                        rw [mul_pow, (coordEmbed H r t i).norm_map]
                exact hpow
            _ = stageKernel H t (prefixDataProj t z) (prefixDataProj t z) *
                  ∑ i : Fin (r t), ‖u t i‖ ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [productAtom_def, (coordEmbed H r t i).norm_map, norm_scalarKer_sq]
            _ ≤ stageKernel H t (prefixDataProj t z) (prefixDataProj t z) * ‖u‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (stageKernel_nonneg_diag H t _)
                change ∑ i : Fin (r t), ‖u t i‖ ^ 2 ≤ ‖u‖ ^ 2
                rw [productRKHS_norm_sq]
                exact Finset.single_le_sum
                  (f := fun s : Fin T ↦ ∑ i : Fin (r s), ‖u s i‖ ^ 2)
                  (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖u s j‖)
                  (Finset.mem_univ t)
        calc ∑ t : Fin T, ‖evalDecision H u z t‖ ^ 2
            = ∑ t : Fin T, ‖evalStage H u t (prefixDataProj t z)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [evalDecision_apply]
          _ ≤ ∑ t : Fin T,
                stageKernel H t (prefixDataProj t z) (prefixDataProj t z) * ‖u‖ ^ 2 :=
              Finset.sum_le_sum fun t _ ↦ hstage t
          _ = (√(∑ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z)) *
                ‖u‖) ^ 2 := by
              rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt
                (Finset.sum_nonneg fun t _ ↦ stageKernel_nonneg_diag H t _)]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

@[simp, grind =]
theorem evalDecisionCLM_apply (z : FullData X W) (u : ProductRKHS H r) :
    evalDecisionCLM H z u = evalDecision H u z := by
  rw [evalDecisionCLM]; rfl

end AtomsAndEvaluation

section ContinuousEmbeddingAndUniversality

variable {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

/-- View an element $f \in \mathcal{H}_t$ as a continuous function on `PrefixData X W t` when
`stageKernel H t` is jointly continuous. -/
def toContinuousMapStage (t : Fin T)
    (hk : Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    (f : H t) : C(PrefixData X W t, ℝ) :=
  ⟨f, continuous_stageFun_of_continuous_stageKernel H t hk f⟩

@[simp, grind =]
theorem toContinuousMapStage_apply (t : Fin T)
    (hk : Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2))
    (f : H t) (zPref : PrefixData X W t) :
    toContinuousMapStage H t hk f zPref = f zPref := by
  rw [toContinuousMapStage]; rfl

/-- Embed $\mathbf{u} \in \mathcal{H}$ as a continuous augmented decision rule
`AugmentedRule X W r` when every stage kernel is jointly continuous. -/
def toAugmentedRule {r : Fin T → ℕ}
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (u : ProductRKHS H r) : AugmentedRule X W r :=
  fun t ↦
    ⟨fun zPref ↦ evalStage H u t zPref,
      (PiLp.continuous_toLp 2 (fun _ : Fin (r t) ↦ ℝ)).comp
        (continuous_pi fun i ↦ continuous_stageFun_of_continuous_stageKernel H t (hk t) (u t i))⟩

@[simp, grind =]
theorem toAugmentedRule_apply {r : Fin T → ℕ}
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (u : ProductRKHS H r) (t : Fin T) (zPref : PrefixData X W t) :
    toAugmentedRule H hk u t zPref = evalStage H u t zPref := by
  rw [toAugmentedRule]; rfl

@[simp, grind =]
theorem evalAugmentedRule_toAugmentedRule {r : Fin T → ℕ}
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (u : ProductRKHS H r) (z : FullData X W) :
    evalAugmentedRule (toAugmentedRule H hk u) z = evalDecision H u z := by
  ext t i
  rw [evalAugmentedRule_apply, toAugmentedRule_apply, evalDecision_apply]

/-- Every element in the linear span of continuous kernel sections of `stageKernel H t` is
realized by an element of $\mathcal{H}_t$. -/
private lemma exists_stageFun_of_mem_span_kernel (t : Fin T)
    {g : C(PrefixData X W t, ℝ)}
    (hg : g ∈ Submodule.span ℝ {f : C(PrefixData X W t, ℝ) | ∃ y, ⇑f = stageKernel H t y}) :
    ∃ f : H t, ⇑f = ⇑g := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨y, hy⟩ := hf
      refine ⟨RKHS.scalarKer (H t) y, ?_⟩
      ext z
      rw [scalarKer_apply_eq_stageKernel, hy]
  | zero =>
      exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨fx, hfx⟩ := hx
      obtain ⟨fy, hfy⟩ := hy
      exact ⟨fx + fy, by ext z; simp [hfx, hfy]⟩
  | smul c x _ hx =>
      obtain ⟨fx, hfx⟩ := hx
      exact ⟨c • fx, by ext z; simp [hfx]⟩

/-- **Universal kernel density for `ProductRKHS H r`**: on compact covariate and disturbance sets,
when each stage kernel `stageKernel H t` is universal (`TauCeti.IsUniversalKernel`), every
continuous augmented decision rule $\bar{\mathbf{u}} \in \mathcal{F}$ can be uniformly
approximated arbitrarily closely by $\mathbf{u} \in \mathcal{H}$. -/
theorem exists_productRKHS_dist_evalDecision_lt [CompactSpace X] [∀ t, CompactSpace (W t)]
    (r : Fin T → ℕ)
    (huniv : ∀ t, TauCeti.IsUniversalKernel (stageKernel (X := X) (W := W) H t))
    (uBar : AugmentedRule X W r) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ProductRKHS H r, ∀ z : FullData X W,
      ‖evalDecision H u z - evalAugmentedRule uBar z‖ < ε := by
  let S_dim : ℝ := (∑ t : Fin T, (r t : ℝ)) + 1
  have hS_pos : 0 < S_dim := by dsimp [S_dim]; positivity
  let δ : ℝ := ε / √S_dim
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hS_pos)
  have hcoord : ∀ (t : Fin T) (i : Fin (r t)), ∃ f : H t,
      ∀ zPref : PrefixData X W t, |f zPref - uBar t zPref i| < δ := by
    intro t i
    let target : C(PrefixData X W t, ℝ) :=
      ⟨fun zPref ↦ uBar t zPref i,
        (PiLp.continuous_apply 2 (fun _ : Fin (r t) ↦ ℝ) i).comp (uBar t).continuous⟩
    have hdense := (TauCeti.isUniversalKernel_def _).mp (huniv t)
    obtain ⟨g, hg_mem, hg_dist⟩ :=
      Metric.mem_closure_iff.mp (hdense target) δ hδ
    obtain ⟨f, hf⟩ := exists_stageFun_of_mem_span_kernel H t hg_mem
    refine ⟨f, fun zPref ↦ ?_⟩
    rw [hf, ← Real.dist_eq, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist zPref).trans_lt hg_dist
  choose f hf using hcoord
  let u : ProductRKHS H r := WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦ f t i
  refine ⟨u, fun z ↦ ?_⟩
  have hsq : ‖evalDecision H u z - evalAugmentedRule uBar z‖ ^ 2 < ε ^ 2 := by
    have hnorm_sq : ‖evalDecision H u z - evalAugmentedRule uBar z‖ ^ 2 =
        ∑ t : Fin T, ∑ i : Fin (r t),
          (f t i (prefixDataProj t z) - uBar t (prefixDataProj t z) i) ^ 2 := by
      have hvec : evalDecision H u z - evalAugmentedRule uBar z =
          WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦
            f t i (prefixDataProj t z) - uBar t (prefixDataProj t z) i := by
        ext t i; simp [u]
      rw [hvec, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [hnorm_sq]
    calc ∑ t : Fin T, ∑ i : Fin (r t),
          (f t i (prefixDataProj t z) - uBar t (prefixDataProj t z) i) ^ 2
        ≤ ∑ t : Fin T, ∑ _i : Fin (r t), δ ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          exact sq_le_sq' (abs_lt.mp (hf t i _)).1.le (abs_lt.mp (hf t i _)).2.le
      _ = (∑ t : Fin T, (r t : ℝ)) * δ ^ 2 := by simp [Finset.sum_mul]
      _ < S_dim * δ ^ 2 := mul_lt_mul_of_pos_right (lt_add_one _) (sq_pos_of_pos hδ)
      _ = ε ^ 2 := by
          dsimp [δ]
          rw [div_pow, Real.sq_sqrt hS_pos.le]
          field_simp [hS_pos.ne']
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end ContinuousEmbeddingAndUniversality

end Papers.arxiv_2303_06515

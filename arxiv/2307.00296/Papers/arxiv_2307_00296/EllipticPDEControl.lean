module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v2), https://arxiv.org/abs/2307.00296v2.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_00296.BoxShrinkageProximal
public import Papers.arxiv_2307_00296.GlobalConvergence
public import TauCeti.Analysis.PDE.Spectrum.Basic

/-!
# Sparse and Box-Constrained Elliptic Optimal Control Instantiations

Concrete infinite-dimensional instantiations of the nonsmooth optimal control framework and
enlarged-step-size primal-dual / linearized ADMM convergence theory on weak $H^1_0(\Omega)$
Dirichlet elliptic state equations over open domains $\Omega \subset \mathbb{R}^d$, proved under
standard Lean axioms:

- **Essential-boundedness bridge for $L^2$ box constraints**: `memLp_top_of_mem_lpBoxAdmissibleSet`
  and `lpBoxAdmissibleSet_eq_inter_memLp_top` (showing that `lpBoxAdmissibleSet` coincides with its
  $L^\infty$-restricted counterpart whenever the bounds lie in $L^2 \cap L^\infty$).
- **Weak Dirichlet Laplacian solution operator ($-\Delta y = u$, $y \in H^1_0(\Omega)$)**:
  `isFiniteMeasure_restrict_of_isBounded`, `dirichletLaplacianSolOp`, unique $H^1_0(\Omega)$ weak
  solvability (`existsUnique_weakSolution_and_dirichletLaplacianSolOp_eq`), self-adjointness
  (`adjoint_dirichletLaplacianSolOp`), compactness (`isCompactOperator_dirichletLaplacianSolOp`),
  positivity (`inner_dirichletLaplacianSolOp_self_nonneg`), and non-degeneracy on nonempty bounded
  domains (`norm_dirichletLaplacianSolOp_pos`, `dirichletLaplacianSolOp_ne_zero`).
- **Sparse elliptic optimal control**: unique $H^1_0(\Omega)$-constrained optimal pair existence
  (`sparseElliptic_existsUnique_optimal_pair`), exact closed-form primal-dual step recursion
  (`pdIter_succ_sparseBoxPotential_selfAdjoint`, `sparseElliptic_pdIter_succ_eq`), and global
  strong $L^2(\Omega)$ convergence of both `pdIter` and `ladmmIter` under enlarged step sizes
  (`sparseElliptic_pdIter_tendsto_strong`, `sparseElliptic_pdIter_tendsto_strong_div`,
  `sparseElliptic_ladmmIter_tendsto_strong`, `sparseElliptic_ladmmIter_tendsto_strong_div`).
- **Reaction-diffusion box-constrained elliptic control ($-\kappa\Delta y + y = u + f$)**:
  `dirichletReactionDiffusionSolOp`, self-adjointness (`adjoint_dirichletReactionDiffusionSolOp`),
  inhomogeneous manufactured exact-solution optimality, and global strong $L^2(\Omega)$
  convergence (`reactionDiffusion_boxControl_affine_optimal_and_tendsto`).

## Main declarations

- `Papers.arxiv_2307_00296.memLp_top_of_mem_lpBoxAdmissibleSet`,
  `Papers.arxiv_2307_00296.lpBoxAdmissibleSet_eq_inter_memLp_top`.
- `Papers.arxiv_2307_00296.dirichletLaplacianSolOp`,
  `Papers.arxiv_2307_00296.existsUnique_weakSolution_and_dirichletLaplacianSolOp_eq`,
  `Papers.arxiv_2307_00296.adjoint_dirichletLaplacianSolOp`,
  `Papers.arxiv_2307_00296.norm_dirichletLaplacianSolOp_pos`,
  `Papers.arxiv_2307_00296.dirichletLaplacianSolOp_ne_zero`.
- `Papers.arxiv_2307_00296.IsDirichletPoissonState`,
  `Papers.arxiv_2307_00296.sparseEllipticObj`,
  `Papers.arxiv_2307_00296.sparseElliptic_existsUnique_optimal_pair`,
  `Papers.arxiv_2307_00296.sparseElliptic_optimal_control_eq_boxClamp_shrinkage`,
  `Papers.arxiv_2307_00296.pdIter_succ_sparseBoxPotential_selfAdjoint`,
  `Papers.arxiv_2307_00296.sparseElliptic_pdIter_succ_eq`,
  `Papers.arxiv_2307_00296.sparseElliptic_pdIter_tendsto_strong`,
  `Papers.arxiv_2307_00296.sparseElliptic_pdIter_tendsto_strong_div`,
  `Papers.arxiv_2307_00296.sparseElliptic_ladmmIter_tendsto_strong`,
  `Papers.arxiv_2307_00296.sparseElliptic_ladmmIter_tendsto_strong_div`.
- `Papers.arxiv_2307_00296.dirichletReactionDiffusionSolOp`,
  `Papers.arxiv_2307_00296.adjoint_dirichletReactionDiffusionSolOp`,
  `Papers.arxiv_2307_00296.reactionDiffusion_boxControl_affine_optimal_and_tendsto`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v2`, lines
852–897 and 1190–1220): `\label{modelproblem}`, `\label{state_1d_e0}`.

## Formalization Notes

- In `arXiv:2307.00296v2` (`PDOL_final_1.tex`, lines 867–869, 883, and 1202–1203), writing
  $U_{\mathrm{ad}} = \{u \in L^\infty(\Omega) \mid a \le u \le b \text{ a.e.}\}$ while assuming
  only $a, b \in L^2(\Omega)$ ($a < 0 < b$ a.e.) leaves
  $P_{U_{\mathrm{ad}}}(v) = \max\{a, \min\{v, b\}\}$ outside $L^\infty(\Omega)$ when
  $b \in L^2(\Omega) \setminus L^\infty(\Omega)$ (witnessed on $B(0, 1) \subset \mathbb{R}^2$ in
  `UnitDiskWitnesses`). Defining `lpBoxAdmissibleSet` directly in $L^2(\Omega)$ handles arbitrary
  $a, b \in L^2(\Omega)$ with $a \le b$ a.e. and coincides identically with the
  $L^\infty$-restricted set whenever $a, b \in L^2(\Omega) \cap L^\infty(\Omega)$
  (`lpBoxAdmissibleSet_eq_inter_memLp_top`).
-/

public section

namespace Papers.arxiv_2307_00296

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Essential-Boundedness Bridge for $L^2$ Box Admissible Sets -/

section BoundedBoxBridge

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Whenever the box bounds $a, b \in L^2(\nu)$ also belong to $L^\infty(\nu)$, every control
$u \in \mathrm{lpBoxAdmissibleSet}(\nu, a, b)$ automatically belongs to $L^\infty(\nu)$. -/
theorem memLp_top_of_mem_lpBoxAdmissibleSet {a b u : Lp ℝ 2 ν}
    (ha : MemLp a ⊤ ν) (hb : MemLp b ⊤ ν) (hu : u ∈ lpBoxAdmissibleSet ν a b) :
    MemLp u ⊤ ν := by
  refine MemLp.mono' (ha.abs.add hb.abs) (Lp.aestronglyMeasurable u) ?_
  filter_upwards [mem_lpBoxAdmissibleSet_iff.1 hu] with x hx
  rw [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply, Pi.abs_apply, abs_le]
  exact ⟨by linarith [neg_abs_le (a x), abs_nonneg (b x), hx.1],
    by linarith [le_abs_self (b x), abs_nonneg (a x), hx.2]⟩

/-- When $a, b \in L^2(\nu) \cap L^\infty(\nu)$, `lpBoxAdmissibleSet ν a b` is literally equal to
the $L^\infty(\nu)$-restricted box set $\{u \in L^2(\nu) \mid u \in L^\infty(\nu) \wedge
a \le u \le b \text{ a.e.}\}$. -/
theorem lpBoxAdmissibleSet_eq_inter_memLp_top {a b : Lp ℝ 2 ν}
    (ha : MemLp a ⊤ ν) (hb : MemLp b ⊤ ν) :
    {u : Lp ℝ 2 ν | MemLp u ⊤ ν ∧ ∀ᵐ x ∂ν, a x ≤ u x ∧ u x ≤ b x} =
      lpBoxAdmissibleSet ν a b := by
  ext u
  simp only [Set.mem_ofPred_eq, mem_lpBoxAdmissibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨memLp_top_of_mem_lpBoxAdmissibleSet ha hb
    (mem_lpBoxAdmissibleSet_iff.2 h), h⟩⟩

end BoundedBoxBridge

/-! ### Weak Dirichlet Laplacian Solution Operator on Bounded Open Domains -/

section DirichletLaplacian

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Finite Lebesgue volume of the restricted measure on any bounded open domain
$\Omega \subset \mathbb{R}^{n+1}$. -/
theorem isFiniteMeasure_restrict_of_isBounded
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  have hlt : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤ :=
    (measure_mono hball).trans_lt measure_ball_lt_top
  have : Fact (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤) := ⟨hlt⟩
  infer_instance

private lemma dirichletLaplacian_coeff_memLp
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma dirichletLaplacian_isCoercive
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (dirichletLaplacian_coeff_memLp Omega)) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  exact TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball
    (by simp) (dirichletLaplacian_coeff_memLp Omega)

private lemma dirichletLaplacian_energyFormH1_symm
    (u v : TauCeti.W1p0 volume Omega 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0
        (u : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p volume Omega 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0
        (v : TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2) :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
    (Eventually.of_forall fun _ ↦ Matrix.isSymm_one) _ _

/-- Bounded linear solution operator $S = (-\Delta)^{-1} : L^2(\Omega) \to L^2(\Omega)$ of the
homogeneous Dirichlet Poisson state equation $-\Delta y = u$ in $\Omega$, $y \in H^1_0(\Omega)$,
on any bounded open domain $\Omega \subset \mathbb{R}^{n+1}$. -/
noncomputable def dirichletLaplacianSolOp
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  TauCeti.PDE.dirichletSolutionOperator (dirichletLaplacian_coeff_memLp Omega)
    (dirichletLaplacian_isCoercive hOmega)

/-- Unique weak $H^1_0(\Omega)$ solvability of $-\Delta w = u$ and identification of
`dirichletLaplacianSolOp hOmega u` with the $L^2(\Omega)$ value trace of $w$. -/
theorem existsUnique_weakSolution_and_dirichletLaplacianSolOp_eq
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! w : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u w ∧
      dirichletLaplacianSolOp hOmega u =
        TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) := by
  let hcoeff := dirichletLaplacian_coeff_memLp Omega
  let hcoer := dirichletLaplacian_isCoercive hOmega
  refine ⟨TauCeti.PDE.weakSolutionDirichlet hcoeff hcoer u,
    ⟨TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoer u,
      TauCeti.PDE.dirichletSolutionOperator_apply hcoeff hcoer u⟩, ?_⟩
  rintro w ⟨hw, -⟩
  exact TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoer hw

/-- If $w \in H^1_0(\Omega)$ is a weak solution of $-\Delta w = u$, its $L^2(\Omega)$ value equals
`dirichletLaplacianSolOp hOmega u`. -/
theorem dirichletLaplacianSolOp_eq_value_of_isWeakSolutionDirichlet
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {w : TauCeti.W1p0 volume Omega 2}
    (hw : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u w) :
    dirichletLaplacianSolOp hOmega u =
      TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) := by
  obtain ⟨w₀, hw₀, -⟩ := existsUnique_weakSolution_and_dirichletLaplacianSolOp_eq hOmega u
  have heq : w = w₀ :=
    TauCeti.PDE.eq_weakSolutionDirichlet (dirichletLaplacian_coeff_memLp Omega)
      (dirichletLaplacian_isCoercive hOmega) hw |>.trans
      (TauCeti.PDE.eq_weakSolutionDirichlet (dirichletLaplacian_coeff_memLp Omega)
        (dirichletLaplacian_isCoercive hOmega) hw₀.1).symm
  rw [heq, hw₀.2]

/-- Self-adjointness $S^* = S$ of the Dirichlet Poisson solution operator on $L^2(\Omega)$,
identifying the adjoint state $q = S^* p$ with the weak solution of $-\Delta q = p$,
$q \in H^1_0(\Omega)$. -/
@[simp] theorem adjoint_dirichletLaplacianSolOp
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContinuousLinearMap.adjoint (dirichletLaplacianSolOp hOmega) =
      dirichletLaplacianSolOp hOmega := by
  have hsymm := TauCeti.PDE.isSymmetric_dirichletSolutionOperator
    (dirichletLaplacian_coeff_memLp Omega) (dirichletLaplacian_isCoercive hOmega)
    dirichletLaplacian_energyFormH1_symm
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hsymm v u

/-- Compactness of `dirichletLaplacianSolOp hOmega` on $L^2(\Omega)$. -/
theorem isCompactOperator_dirichletLaplacianSolOp
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCompactOperator (dirichletLaplacianSolOp hOmega) :=
  TauCeti.PDE.isCompactOperator_dirichletSolutionOperator
    (dirichletLaplacian_coeff_memLp Omega) (dirichletLaplacian_isCoercive hOmega) hOmega

/-- Positive semidefiniteness $\langle u, S u \rangle_{L^2(\Omega)} \ge 0$ of
`dirichletLaplacianSolOp hOmega`. -/
theorem inner_dirichletLaplacianSolOp_self_nonneg
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    0 ≤ ⟪u, dirichletLaplacianSolOp hOmega u⟫_ℝ :=
  TauCeti.PDE.inner_dirichletSolutionOperator_self_nonneg
    (dirichletLaplacian_coeff_memLp Omega) (dirichletLaplacian_isCoercive hOmega) u

/-- Strict positivity of the operator norm $\|S\| > 0$ of `dirichletLaplacianSolOp hOmega` on any
nonempty bounded open domain $\Omega \subset \mathbb{R}^{n+1}$. -/
theorem norm_dirichletLaplacianSolOp_pos
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hNonempty : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    0 < ‖dirichletLaplacianSolOp hOmega‖ := by
  have hpos := TauCeti.PDE.firstDirichletEigenvalue_pos
    (dirichletLaplacian_coeff_memLp Omega) (dirichletLaplacian_isCoercive hOmega)
    hOmega dirichletLaplacian_energyFormH1_symm hNonempty
  rw [TauCeti.PDE.firstDirichletEigenvalue_def] at hpos
  exact inv_pos.1 hpos

/-- Non-vanishing $S \ne 0$ of `dirichletLaplacianSolOp hOmega` on any nonempty bounded open
domain $\Omega \subset \mathbb{R}^{n+1}$. -/
theorem dirichletLaplacianSolOp_ne_zero
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hNonempty : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    dirichletLaplacianSolOp hOmega ≠ 0 :=
  norm_pos_iff.1 (norm_dirichletLaplacianSolOp_pos hOmega hNonempty)

end DirichletLaplacian

/-! ### Sparse Elliptic Optimal Control Problem and Enlarged-Step-Size Convergence -/

section SparseEllipticOptimalControl

private lemma sparseBox_optimal_fixedPoint {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (S : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    (hS_adj : ContinuousLinearMap.adjoint S = S) (y_d : Lp ℝ 2 ν)
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b)
    {uStar : Lp ℝ 2 ν}
    (huStar_min : IsMinOn (optimalControlReducedObj S y_d α (sparseBoxPotential ν μ a b))
      Set.univ uStar) :
    uStar = lpBoxClamp hab (lpShrinkage ν (μ / α) (-(α⁻¹ • S (S uStar - y_d)))) := by
  let θ := sparseBoxPotential ν μ a b
  have hθ_prop := isProperPotential_sparseBoxPotential μ hab
  have hθ_conv := convex_epigraph_sparseBoxPotential hμ a b
  have hθ_lsc := lowerSemicontinuous_sparseBoxPotential μ a b
  obtain ⟨u0, _, hu0_uniq⟩ :=
    existsUnique_isMinOn_optimalControlReducedObj S y_d hα hθ_prop hθ_conv hθ_lsc
  obtain ⟨⟨u', pStar⟩, hpd, -⟩ := existsUnique_isPdSaddlePoint S y_d hα hθ_prop hθ_conv hθ_lsc
  have hu'_eq : u' = uStar := (hu0_uniq u'
    ((isPdSaddlePoint_iff_isMinOn hα.le hθ_prop hθ_conv).1 hpd).2).trans
    (hu0_uniq uStar huStar_min).symm
  cases hu'_eq
  have hsad : IsControlSaddlePoint S y_d α θ uStar (S uStar) pStar :=
    (isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top).2 ⟨rfl, hpd⟩
  have hkkt := isControlKKTPoint_iff.1
    ((isControlSaddlePoint_iff_isControlKKTPoint hα.le hθ_prop hθ_conv).1 hsad)
  have hpStar : pStar = S uStar - y_d := (sub_eq_zero.1 hkkt.2.1).symm
  let x : Lp ℝ 2 ν := -(α⁻¹ • ContinuousLinearMap.adjoint S pStar)
  have hsub : ((Real.toNNReal α⁻¹ : ℝ))⁻¹ • (x - uStar) ∈
      TauCeti.subdifferential (innerₗ (Lp ℝ 2 ν)) θ uStar := by
    rw [Real.coe_toNNReal α⁻¹ (inv_nonneg.2 hα.le), inv_inv]
    have hgrad : α • (x - uStar) = -(α • uStar + ContinuousLinearMap.adjoint S pStar) := by
      dsimp only [x]
      rw [neg_sub_left, smul_neg, smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, add_comm]
    rw [hgrad]; exact hkkt.1
  have hprox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hθ_prop hθ_conv
    hθ_lsc (Real.toNNReal_pos.2 (inv_pos.2 hα))).2 hsub
  refine hprox.trans ?_
  rw [proximalOp_sparseBoxPotential hμ hab (inv_pos.2 hα), show α⁻¹ * μ = μ / α by ring]
  dsimp only [x]
  rw [hS_adj, hpStar]

/-- Closed-form primal-dual iteration step for any self-adjoint operator $S : L^2(\nu) \to L^2(\nu)$
on a finite measure space with sparse $L^1 + I_{U_{\mathrm{ad}}}$ regularization. -/
theorem pdIter_succ_sparseBoxPotential_selfAdjoint {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (S : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
    (hS_adj : ContinuousLinearMap.adjoint S = S) (y_d : Lp ℝ 2 ν)
    {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) {a b : Lp ℝ 2 ν} (hab : a ≤ᵐ[ν] b)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 p0 : Lp ℝ 2 ν) (k : ℕ) :
    let pd := pdIter S y_d α (sparseBoxPotential ν μ a b) r s u0 p0
    (pd (k + 1)).1 =
        lpBoxClamp hab (lpShrinkage ν (μ * r / (α * r + 1))
          ((α * r + 1)⁻¹ • ((pd k).1 - r • S (pd k).2))) ∧
      (pd (k + 1)).2 =
        (1 / (1 + 1 / s)) •
          (S ((2 : ℝ) • (pd (k + 1)).1 - (pd k).1) + (1 / s) • (pd k).2 - y_d) := by
  intro pd
  have hu : (pd (k + 1)).1 =
      lpBoxClamp hab (lpShrinkage ν (μ * r / (α * r + 1))
        ((α * r + 1)⁻¹ • ((pd k).1 - r • S (pd k).2))) := by
    dsimp only [pd]
    rw [pdIter_succ, pdPrimalStep_sparseBoxPotential S hα hμ hab hr, hS_adj]
  refine ⟨hu, ?_⟩
  dsimp only [pd]
  rw [pdIter_succ, pdDualStep_def, pdExtrapolate_def]

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Weak $H^1_0(\Omega)$ state-equation predicate $-\Delta w = u$ in $\Omega$,
$w \in H^1_0(\Omega)$, on an open domain $\Omega \subset \mathbb{R}^{n+1}$. -/
def IsDirichletPoissonState
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TauCeti.W1p0 volume Omega 2) : Prop :=
  TauCeti.PDE.IsWeakSolutionDirichlet
    (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u w

@[simp, grind =] theorem isDirichletPoissonState_iff
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TauCeti.W1p0 volume Omega 2) :
    IsDirichletPoissonState u w ↔
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u w := by rfl

/-- Objective functional $J(y, u) = \frac{1}{2}\|y - y_d\|_{L^2(\Omega)}^2 +
\frac{\alpha}{2}\|u\|_{L^2(\Omega)}^2 + \mu \|u\|_{L^1(\Omega)} + I_{U_{\mathrm{ad}}}(u)$ of the
sparse elliptic optimal control problem for $u \in L^2(\Omega)$ and $y \in H^1_0(\Omega)$. -/
noncomputable def sparseEllipticObj
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (α μ : ℝ)
    (a b u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TauCeti.W1p0 volume Omega 2) : EReal :=
  optimalControlConstrainedObj y_d α (sparseBoxPotential _ μ a b) u
    (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2))

theorem sparseEllipticObj_def
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (α μ : ℝ)
    (a b u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TauCeti.W1p0 volume Omega 2) :
    sparseEllipticObj y_d α μ a b u w =
      optimalControlConstrainedObj y_d α (sparseBoxPotential _ μ a b) u
        (TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)) := by rfl

private lemma sparseEllipticObj_eq_reduced
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (α μ : ℝ)
    (a b u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {w : TauCeti.W1p0 volume Omega 2}
    (hw : IsDirichletPoissonState u w) :
    sparseEllipticObj y_d α μ a b u w =
      optimalControlReducedObj (dirichletLaplacianSolOp hOmega) y_d α
        (sparseBoxPotential _ μ a b) u :=
  (sparseEllipticObj_def y_d α μ a b u w).trans <|
    (congrArg (optimalControlConstrainedObj y_d α (sparseBoxPotential _ μ a b) u)
      (dirichletLaplacianSolOp_eq_value_of_isWeakSolutionDirichlet hOmega
        ((isDirichletPoissonState_iff u w).1 hw)).symm).trans <|
    (optimalControlConstrainedObj_def y_d α (sparseBoxPotential _ μ a b) u _).trans
      (optimalControlReducedObj_def (dirichletLaplacianSolOp hOmega) y_d α
        (sparseBoxPotential _ μ a b) u).symm

/-- Unique existence of the optimal control–state pair $(u^\star, w^\star) \in L^2(\Omega) \times
H^1_0(\Omega)$ solving the sparse box-constrained Dirichlet Poisson optimal control problem. -/
theorem sparseElliptic_existsUnique_optimal_pair
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b) :
    ∃! p : _ × TauCeti.W1p0 volume Omega 2,
      IsDirichletPoissonState p.1 p.2 ∧
        IsMinOn (fun q ↦ sparseEllipticObj y_d α μ a b q.1 q.2)
          {q | IsDirichletPoissonState q.1 q.2} p := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  let S := dirichletLaplacianSolOp hOmega
  have hθ_prop := isProperPotential_sparseBoxPotential μ hab
  have hθ_conv := convex_epigraph_sparseBoxPotential hμ a b
  have hθ_lsc := lowerSemicontinuous_sparseBoxPotential μ a b
  refine (existsUnique_isMinOn_optimalControlReducedObj S y_d hα hθ_prop hθ_conv hθ_lsc).elim
    fun uStar huStar_min huStar_uniq ↦ ?_
  refine (existsUnique_weakSolution_and_dirichletLaplacianSolOp_eq hOmega uStar).elim
    fun wStar hwStar hwStar_uniq ↦ ?_
  have hwStar_state : IsDirichletPoissonState uStar wStar :=
    (isDirichletPoissonState_iff uStar wStar).2 hwStar.1
  have hmin_pair : IsMinOn (fun q ↦ sparseEllipticObj y_d α μ a b q.1 q.2)
      {q | IsDirichletPoissonState q.1 q.2} (uStar, wStar) :=
    isMinOn_iff.2 fun q hw ↦
      (sparseEllipticObj_eq_reduced hOmega y_d α μ a b uStar hwStar_state).trans_le <|
        (isMinOn_univ_iff.1 huStar_min q.1).trans_eq
          (sparseEllipticObj_eq_reduced hOmega y_d α μ a b q.1 hw).symm
  refine ⟨(uStar, wStar), ⟨hwStar_state, hmin_pair⟩, fun q hq ↦ ?_⟩
  have hu_red : IsMinOn (optimalControlReducedObj S y_d α (sparseBoxPotential _ μ a b))
      Set.univ q.1 :=
    isMinOn_univ_iff.2 fun u' ↦
      (existsUnique_weakSolution_and_dirichletLaplacianSolOp_eq hOmega u').elim fun w' hw' _ ↦
        have hw'_state : IsDirichletPoissonState u' w' :=
          (isDirichletPoissonState_iff u' w').2 hw'.1
        (sparseEllipticObj_eq_reduced hOmega y_d α μ a b q.1 hq.1).symm.trans_le <|
          (isMinOn_iff.1 hq.2 (u', w') hw'_state).trans_eq
            (sparseEllipticObj_eq_reduced hOmega y_d α μ a b u' hw'_state)
  have hu_eq : q.1 = uStar := huStar_uniq q.1 hu_red
  have hw_sol'' : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 uStar q.2 :=
    Eq.mp (congrArg (fun u ↦ TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 u q.2) hu_eq)
      ((isDirichletPoissonState_iff q.1 q.2).1 hq.1)
  have hw_val := dirichletLaplacianSolOp_eq_value_of_isWeakSolutionDirichlet hOmega hw_sol''
  exact Prod.ext hu_eq (hwStar_uniq q.2 ⟨hw_sol'', hw_val⟩)

/-- Shrinkage + box-clamping fixed-point characterization and admissibility of the optimal control
for the sparse Dirichlet Poisson optimal control problem. -/
theorem sparseElliptic_optimal_control_eq_boxClamp_shrinkage
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {a b uStar : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b)
    (huStar_min : IsMinOn (optimalControlReducedObj (dirichletLaplacianSolOp hOmega) y_d α
      (sparseBoxPotential _ μ a b)) Set.univ uStar) :
    uStar ∈ lpBoxAdmissibleSet _ a b ∧
      uStar = lpBoxClamp hab (lpShrinkage _ (μ / α)
        (-(α⁻¹ • dirichletLaplacianSolOp hOmega
          (dirichletLaplacianSolOp hOmega uStar - y_d)))) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  have hfp := sparseBox_optimal_fixedPoint (dirichletLaplacianSolOp hOmega)
    (adjoint_dirichletLaplacianSolOp hOmega) y_d hα hμ hab huStar_min
  exact ⟨hfp ▸ lpBoxClamp_mem hab _, hfp⟩

/-- Exact closed-form recursion for both coordinates $(u^{k+1}, p^{k+1})$ of the primal-dual
method `pdIter` applied to the sparse box-constrained Dirichlet Poisson control problem, where
both PDE evaluations apply $S = (-\Delta)^{-1}$ by self-adjointness. -/
theorem sparseElliptic_pdIter_succ_eq
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b)
    {r : ℝ} (hr : 0 < r) (s : ℝ)
    (u0 p0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) (k : ℕ) :
    let pd := pdIter (dirichletLaplacianSolOp hOmega) y_d α (sparseBoxPotential _ μ a b)
      r s u0 p0
    (pd (k + 1)).1 =
        lpBoxClamp hab (lpShrinkage _ (μ * r / (α * r + 1))
          ((α * r + 1)⁻¹ • ((pd k).1 - r • dirichletLaplacianSolOp hOmega (pd k).2))) ∧
      (pd (k + 1)).2 =
        (1 / (1 + 1 / s)) • (dirichletLaplacianSolOp hOmega
          ((2 : ℝ) • (pd (k + 1)).1 - (pd k).1) + (1 / s) • (pd k).2 - y_d) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  exact pdIter_succ_sparseBoxPotential_selfAdjoint (dirichletLaplacianSolOp hOmega)
    (adjoint_dirichletLaplacianSolOp hOmega) y_d hα hμ hab hr s u0 p0 k

/-- Global strong $L^2(\Omega)$ convergence of the primal-dual scheme `pdIter` for sparse
elliptic optimal control under $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem sparseElliptic_pdIter_tendsto_strong
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s * ‖dirichletLaplacianSolOp hOmega‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 p0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    let pd := pdIter (dirichletLaplacianSolOp hOmega) y_d α (sparseBoxPotential _ μ a b)
      r s u0 p0
    ∃! q : _ × _, IsPdSaddlePoint (dirichletLaplacianSolOp hOmega) y_d α
          (sparseBoxPotential _ μ a b) q.1 q.2 ∧
        Tendsto (fun k ↦ (pd k).1) atTop (𝓝 q.1) ∧
        Tendsto (fun k ↦ (pd k).2) atTop (𝓝 q.2) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  intro pd
  have hθ_prop := isProperPotential_sparseBoxPotential μ hab
  have hθ_conv := convex_epigraph_sparseBoxPotential hμ a b
  have hθ_lsc := lowerSemicontinuous_sparseBoxPotential μ a b
  obtain ⟨q, hq, huniq⟩ := existsUnique_isPdSaddlePoint
    (dirichletLaplacianSolOp hOmega) y_d hα hθ_prop hθ_conv hθ_lsc
  exact ⟨q, ⟨hq, pdIter_tendsto_strong (dirichletLaplacianSolOp hOmega) y_d hα hθ_prop hθ_conv
    hθ_lsc hr hs hrs u0 p0 hq⟩, fun q' hq' ↦ huniq q' hq'.1⟩

/-- Global strong $L^2(\Omega)$ convergence of `pdIter` for sparse elliptic optimal control under
the reciprocal-norm enlarged step-size bound
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$. -/
theorem sparseElliptic_pdIter_tendsto_strong_div
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s < ((4 + 2 * α * r) / 3) * (1 / ‖dirichletLaplacianSolOp hOmega‖ ^ 2))
    (u0 p0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    let pd := pdIter (dirichletLaplacianSolOp hOmega) y_d α (sparseBoxPotential _ μ a b)
      r s u0 p0
    ∃! q : _ × _, IsPdSaddlePoint (dirichletLaplacianSolOp hOmega) y_d α
          (sparseBoxPotential _ μ a b) q.1 q.2 ∧
        Tendsto (fun k ↦ (pd k).1) atTop (𝓝 q.1) ∧
        Tendsto (fun k ↦ (pd k).2) atTop (𝓝 q.2) :=
  sparseElliptic_pdIter_tendsto_strong hOmega y_d hα hμ hab hr hs
    (stepSize_mul_lt_of_lt_div hr hs hrs).2 u0 p0

/-- Global strong $L^2(\Omega)$ convergence of the linearized ADMM scheme `ladmmIter` for sparse
elliptic optimal control under $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$. -/
theorem sparseElliptic_ladmmIter_tendsto_strong
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s * ‖dirichletLaplacianSolOp hOmega‖ ^ 2 < (4 + 2 * α * r) / 3)
    (u0 y0 lam0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    let ad := ladmmIter (dirichletLaplacianSolOp hOmega) y_d α (sparseBoxPotential _ μ a b)
      r s u0 y0 lam0
    ∃! p : _ × _ × _, IsControlSaddlePoint (dirichletLaplacianSolOp hOmega) y_d α
          (sparseBoxPotential _ μ a b) p.1 p.2.1 p.2.2 ∧
        Tendsto (fun k ↦ (ad k).1) atTop (𝓝 p.1) ∧
        Tendsto (fun k ↦ (ad k).2.1) atTop (𝓝 p.2.1) ∧
        Tendsto (fun k ↦ (ad k).2.2) atTop (𝓝 p.2.2) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  intro ad
  have hθ_prop := isProperPotential_sparseBoxPotential μ hab
  have hθ_conv := convex_epigraph_sparseBoxPotential hμ a b
  have hθ_lsc := lowerSemicontinuous_sparseBoxPotential μ a b
  obtain ⟨p, hp, huniq⟩ := existsUnique_isControlSaddlePoint
    (dirichletLaplacianSolOp hOmega) y_d hα hθ_prop hθ_conv hθ_lsc
  exact ⟨p, ⟨hp, ladmmIter_tendsto_strong (dirichletLaplacianSolOp hOmega) y_d hα hθ_prop
    hθ_conv hθ_lsc hr hs hrs u0 y0 lam0 hp⟩, fun q hq ↦ huniq q hq.1⟩

/-- Global strong $L^2(\Omega)$ convergence of `ladmmIter` for sparse elliptic optimal control
under the reciprocal-norm enlarged step-size bound
$r s < \frac{4 + 2\alpha r}{3} \cdot \frac{1}{\|S\|^2}$. -/
theorem sparseElliptic_ladmmIter_tendsto_strong_div
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y_d : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] b)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s < ((4 + 2 * α * r) / 3) * (1 / ‖dirichletLaplacianSolOp hOmega‖ ^ 2))
    (u0 y0 lam0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    let ad := ladmmIter (dirichletLaplacianSolOp hOmega) y_d α (sparseBoxPotential _ μ a b)
      r s u0 y0 lam0
    ∃! p : _ × _ × _, IsControlSaddlePoint (dirichletLaplacianSolOp hOmega) y_d α
          (sparseBoxPotential _ μ a b) p.1 p.2.1 p.2.2 ∧
        Tendsto (fun k ↦ (ad k).1) atTop (𝓝 p.1) ∧
        Tendsto (fun k ↦ (ad k).2.1) atTop (𝓝 p.2.1) ∧
        Tendsto (fun k ↦ (ad k).2.2) atTop (𝓝 p.2.2) :=
  sparseElliptic_ladmmIter_tendsto_strong hOmega y_d hα hμ hab hr hs
    (stepSize_mul_lt_of_lt_div hr hs hrs).2 u0 y0 lam0

end SparseEllipticOptimalControl

/-! ### Weak Dirichlet Reaction-Diffusion Solution Operator and Control -/

section DirichletReactionDiffusion

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Omega : Opens (EuclideanSpace ℝ ι))

private lemma reactionDiffusion_coeff_memLp {κ : ℝ} (hκ : 0 < κ) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ κ • (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((fun _ ↦ (1 : ℝ)) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := ι)
    (Omega : Set (EuclideanSpace ℝ ι)) hκ
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := fun _ ↦ 1)
    (beta := 0) (gamma := 1) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma reactionDiffusion_isCoercive {κ : ℝ} (hκ : 0 < κ) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (reactionDiffusion_coeff_memLp Omega hκ)) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := ι)
    (Omega : Set (EuclideanSpace ℝ ι)) hκ
  exact TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 1) (fun _ _ ↦ by simp) (delta := 1)
    (fun _ _ ↦ le_rfl) (by nlinarith) (reactionDiffusion_coeff_memLp Omega hκ)

private lemma reactionDiffusion_energyFormH1_symm (κ : ℝ)
    (u v : TauCeti.W1p0 volume Omega 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ 1)
        (u : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p volume Omega 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ 1)
        (v : TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2) :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
    (Eventually.of_forall fun _ ↦ Matrix.isSymm_one.smul κ) _ _

/-- Bounded linear solution operator $\bar{S} = (-\kappa \Delta + I)^{-1} : L^2(\Omega) \to
L^2(\Omega)$ of the homogeneous Dirichlet reaction-diffusion state equation
$-\kappa \Delta y + y = u$ in $\Omega$, $y \in H^1_0(\Omega)$, for any $\kappa > 0$ and any open
domain $\Omega \subset \mathbb{R}^\iota$. -/
noncomputable def dirichletReactionDiffusionSolOp {κ : ℝ} (hκ : 0 < κ) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
  TauCeti.PDE.dirichletSolutionOperator (reactionDiffusion_coeff_memLp Omega hκ)
    (reactionDiffusion_isCoercive Omega hκ)

/-- Unique weak $H^1_0(\Omega)$ solvability of $-\kappa \Delta w + w = u$ and identification of
`dirichletReactionDiffusionSolOp Omega hκ u` with the $L^2(\Omega)$ value trace of $w$. -/
theorem existsUnique_weakSolution_and_dirichletReactionDiffusionSolOp_eq
    {κ : ℝ} (hκ : 0 < κ)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    ∃! w : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun _ ↦ κ • (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ 1) u w ∧
      dirichletReactionDiffusionSolOp Omega hκ u =
        TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) := by
  let hcoeff := reactionDiffusion_coeff_memLp Omega hκ
  let hcoer := reactionDiffusion_isCoercive Omega hκ
  refine ⟨TauCeti.PDE.weakSolutionDirichlet hcoeff hcoer u,
    ⟨TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoer u,
      TauCeti.PDE.dirichletSolutionOperator_apply hcoeff hcoer u⟩, ?_⟩
  rintro w ⟨hw, -⟩
  exact TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoer hw

/-- Self-adjointness $\bar{S}^* = \bar{S}$ of `dirichletReactionDiffusionSolOp Omega hκ` on
$L^2(\Omega)$, justifying the use of the same operator $\bar{S}$ for both state and adjoint
equations. -/
@[simp] theorem adjoint_dirichletReactionDiffusionSolOp {κ : ℝ} (hκ : 0 < κ) :
    ContinuousLinearMap.adjoint (dirichletReactionDiffusionSolOp Omega hκ) =
      dirichletReactionDiffusionSolOp Omega hκ := by
  have hsymm := TauCeti.PDE.isSymmetric_dirichletSolutionOperator
    (reactionDiffusion_coeff_memLp Omega hκ) (reactionDiffusion_isCoercive Omega hκ)
    (reactionDiffusion_energyFormH1_symm Omega κ)
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hsymm v u

/-- Inhomogeneous reaction-diffusion box-constrained optimal control
($-\kappa \Delta y + y = u + f$): global constrained optimality of a manufactured pair
$(u^\star, y^\star)$ satisfying $y^\star = \bar{S}(u^\star + f)$ and
$u^\star = P_{U_{\mathrm{ad}}}(-\alpha^{-1}\bar{S}(y^\star - y_d))$, together with strong
$L^2(\Omega)$ convergence of `pdIter` under enlarged step sizes. -/
theorem reactionDiffusion_boxControl_affine_optimal_and_tendsto
    {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (y_d f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))}
    (hab : a ≤ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ ι))] b)
    {uStar yStar : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))}
    (huStar : uStar = lpBoxClamp hab
      (-(α⁻¹ • dirichletReactionDiffusionSolOp Omega hκ (yStar - y_d))))
    (hyStar : yStar = dirichletReactionDiffusionSolOp Omega hκ (uStar + f))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s < ((4 + 2 * α * r) / 3) * (1 / ‖dirichletReactionDiffusionSolOp Omega hκ‖ ^ 2))
    (u0 p0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    let pd := pdIter (dirichletReactionDiffusionSolOp Omega hκ)
      (y_d - dirichletReactionDiffusionSolOp Omega hκ f) α
      (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet _ a b)) r s u0 p0
    IsMinOn (fun p ↦ optimalControlConstrainedObj y_d α
          (MonotoneOperator.indicatorEReal (lpBoxAdmissibleSet _ a b)) p.1 p.2)
      {p | p.2 = dirichletReactionDiffusionSolOp Omega hκ (p.1 + f)} (uStar, yStar) ∧
      Tendsto (fun k ↦ (pd k).1) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ (pd k).2) atTop (𝓝 (yStar - y_d)) := by
  intro pd
  let Sbar := dirichletReactionDiffusionSolOp Omega hκ
  have huStar' : uStar = lpBoxClamp hab
      (-(α⁻¹ • ContinuousLinearMap.adjoint Sbar (yStar - y_d))) := by
    dsimp only [Sbar]; rwa [adjoint_dirichletReactionDiffusionSolOp Omega hκ]
  have hyStar' : yStar = Sbar uStar + Sbar f := by dsimp only [Sbar]; rw [hyStar, map_add]
  obtain ⟨hsad, hmin⟩ := isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint
    Sbar y_d (Sbar f) hα hab huStar' hyStar'
  have hset : {p : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) ×
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) |
        p.2 = Sbar (p.1 + f)} =
      {p | p.2 = Sbar p.1 + Sbar f} := by
    ext p; simp only [Set.mem_ofPred_eq, map_add]
  have hθ_prop := isProperPotential_indicator_lpBoxAdmissibleSet hab
  have hpd_sad :=
    ((isControlSaddlePoint_iff_isPdSaddlePoint hθ_prop.ne_bot hθ_prop.exists_ne_top).1 hsad).2
  have hconv := pdIter_tendsto_strong_div Sbar (y_d - Sbar f) hα hθ_prop
    (convex_epigraph_indicator_lpBoxAdmissibleSet _ a b)
    (lowerSemicontinuous_indicator_lpBoxAdmissibleSet _ a b) hr hs hrs u0 p0 hpd_sad
  change IsMinOn _ {p | p.2 = Sbar (p.1 + f)} (uStar, yStar) ∧ _
  rw [hset]
  exact ⟨hmin, hconv.1, hconv.2⟩

end DirichletReactionDiffusion

end Papers.arxiv_2307_00296

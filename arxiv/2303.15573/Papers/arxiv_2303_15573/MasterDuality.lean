module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Lamothe, Alain Haït, Emmanuel
   Rachelson, Claudio Contardo, Bernard Gendron, "On the integration of Dantzig-Wolfe and
   Fenchel decompositions via directional normalizations", arXiv:2303.15573,
   https://arxiv.org/abs/2303.15573. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15573.Defs
public import PaperLib.Optimization.IntegerProgramming.ValidCutCone
public import PaperLib.Analysis.Convex.NormSubgradientAngle
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Dantzig–Wolfe and Fenchel Master Duality, Valid-Cut Cone, and Norm Separation

This module formalizes the geometric duality theory of the Dantzig–Wolfe and Fenchel master
problems, the Conforti–Wolsey valid-cut cone representation together with the exact necessity
characterization of its generators (including the unit-interval counterexample to unconditional
necessity of the trivial ray `(0, 1)`), and norm-normalized Fenchel separation on coordinate
space `n → ℝ` for Lamothe, Haït, Rachelson, Contardo, and Gendron (arXiv:2303.15573). All
theorems in this file are proved under standard Lean axioms.

## Source correspondence

- **Section 3.1.2 (Dantzig–Wolfe LP duality decomposition and subproblem)**:
  `dw_weak_duality`, `exists_isDWDualOptimal_of_isDWMasterOptimal`, `dw_bound_decomposition`,
  `dw_optimal_over_q2_of_dual_valid`, and `dw_subproblem_invalidation_of_strict_q2_gap`.
- **Section 3.1.3 (Degeneracy of Dantzig–Wolfe dual certificates)**:
  `exists_dw_degeneracy_partial_invalidation_fin2`.
- **Section 3.2 (Fenchel master optimality and cut separation)**:
  `fenchelMasterOptimal_over_q2_of_mem`, `exists_separating_cut_of_notMem_closed_convex`,
  `exists_fenchel_cut_refining_outerApprox`, and `milp_fenchel_stop_or_separate`.
- **Section 4 (Conforti–Wolsey valid-cut cone, necessity counterexample, and single-hyperplane
  facet generation)**: `validCutCone_eq_add_span_of_isConvexPolyhedron`,
  `exists_conforti_wolsey_necessity_counterexample`, `conforti_wolsey_exact_necessity`,
  `isFacet_of_mem_extremePoints_hyperplane_le`, and
  `isFacet_of_mem_extremePoints_hyperplane_le_of_sep`.
- **Section 4.1 (Norm-normalized separation `‖π‖ ≤ 1` and non-facet `ℓ₂` cut)**:
  `toEuclidSeminorm`, `coordDualNorm`, `coordL2Seminorm`, `coordDualNorm_coordL2Seminorm`,
  `normCut_weak_duality`, `normCut_strong_duality_coords`, and
  `exists_l2_norm_optimal_cut_not_facet_fin2`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_15573

open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

/-! ### 1. Dantzig–Wolfe LP duality decomposition and degeneracy -/

section DantzigWolfeDuality

variable {m₁ m₂ n I : Type*} [Fintype m₁] [Fintype n]

private lemma dotProduct_transpose_mulVec_le {P : MILPDecomp m₁ m₂ n} {u : m₁ → ℝ} {y : n → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hy : y ∈ P.lr1) : (P.A₁ᵀ *ᵥ u) ⬝ᵥ y ≤ u ⬝ᵥ P.b₁ := by
  have hy' : P.A₁ *ᵥ y ≤ P.b₁ := (MILPDecomp.mem_lr1_iff).mp hy
  calc (P.A₁ᵀ *ᵥ u) ⬝ᵥ y
      = (u ᵥ* P.A₁) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (P.A₁ *ᵥ y) := (Matrix.dotProduct_mulVec u P.A₁ y).symm
    _ ≤ u ⬝ᵥ P.b₁ := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy' k) (hu k)

private lemma dotProduct_le_of_mem_innerApprox {pts : I → (n → ℝ)} {π : n → ℝ} {π₀ : ℝ}
    (hπ : ∀ i, π ⬝ᵥ pts i ≤ π₀) {y : n → ℝ} (hy : y ∈ innerApprox pts) : π ⬝ᵥ y ≤ π₀ := by
  let cut : Optimization.LinearCut n := ⟨π, π₀⟩
  have hvalid : cut.ValidFor (Set.range pts) :=
    Optimization.LinearCut.validFor_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hπ i)
  rw [innerApprox_def] at hy
  exact Optimization.LinearCut.validFor_iff.mp hvalid.convexHull y hy

private lemma dw_dual_valid_bounds {P : MILPDecomp m₁ m₂ n} {pts : I → (n → ℝ)}
    {u : m₁ → ℝ} {π : n → ℝ} {π₀ : ℝ} (hd : P.IsDWDualFeasible pts u π π₀) :
    (∀ y ∈ P.lr1, (P.A₁ᵀ *ᵥ u) ⬝ᵥ y ≤ u ⬝ᵥ P.b₁) ∧
    (∀ y ∈ innerApprox pts, π ⬝ᵥ y ≤ π₀) ∧
    (∀ y ∈ P.lr1 ∩ innerApprox pts, P.obj ⬝ᵥ y ≤ P.dwDualObj u π₀) := by
  obtain ⟨hu, hdecomp, hπ⟩ := (MILPDecomp.isDWDualFeasible_iff).mp hd
  have h1 : ∀ y ∈ P.lr1, (P.A₁ᵀ *ᵥ u) ⬝ᵥ y ≤ u ⬝ᵥ P.b₁ :=
    fun y hy ↦ dotProduct_transpose_mulVec_le hu hy
  have h2 : ∀ y ∈ innerApprox pts, π ⬝ᵥ y ≤ π₀ :=
    fun y hy ↦ dotProduct_le_of_mem_innerApprox hπ hy
  refine ⟨h1, h2, fun y hy ↦ ?_⟩
  rw [MILPDecomp.dwDualObj_apply, ← hdecomp, add_dotProduct]
  exact add_le_add (h1 y hy.1) (h2 y hy.2)

/-- Weak duality and valid-inequality decomposition for the Dantzig–Wolfe master LP: every dual
feasible `(u, π, π₀)` yields valid upper bounds on `P.lr1` and `innerApprox pts` whose sum bounds
`P.obj ⬝ᵥ y` over `P.lr1 ∩ innerApprox pts` and in particular at any primal feasible `x`. -/
theorem dw_weak_duality [Fintype I] {P : MILPDecomp m₁ m₂ n} {pts : I → (n → ℝ)}
    {x : n → ℝ} {lam : I → ℝ} {u : m₁ → ℝ} {π : n → ℝ} {π₀ : ℝ}
    (hfeas : P.IsDWMasterFeasible pts x lam) (hd : P.IsDWDualFeasible pts u π π₀) :
    (∀ y ∈ P.lr1, (P.A₁ᵀ *ᵥ u) ⬝ᵥ y ≤ u ⬝ᵥ P.b₁) ∧
    (∀ y ∈ innerApprox pts, π ⬝ᵥ y ≤ π₀) ∧
    (∀ y ∈ P.lr1 ∩ innerApprox pts, P.obj ⬝ᵥ y ≤ P.dwDualObj u π₀) ∧
    P.obj ⬝ᵥ x ≤ P.dwDualObj u π₀ := by
  obtain ⟨h1, h2, h3⟩ := dw_dual_valid_bounds hd
  exact ⟨h1, h2, h3, h3 x ((P.mem_lr1_inter_innerApprox_iff_exists_dw pts x).mpr ⟨lam, hfeas⟩)⟩

omit [Fintype m₁] in
private lemma dotProduct_sum_smul (c : n → ℝ) [Fintype I] (pts : I → (n → ℝ)) (lam : I → ℝ) :
    c ⬝ᵥ (∑ i : I, lam i • pts i) = ∑ i : I, lam i * (c ⬝ᵥ pts i) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strong duality for the Dantzig–Wolfe master LP: every primal optimal `(x, lam)` admits a dual
optimal triple `(u, π, π₀)` with zero duality gap `P.dwDualObj u π₀ = P.obj ⬝ᵥ x`. -/
theorem exists_isDWDualOptimal_of_isDWMasterOptimal [Fintype I] {P : MILPDecomp m₁ m₂ n}
    {pts : I → (n → ℝ)} {x : n → ℝ} {lam : I → ℝ} (hopt : P.IsDWMasterOptimal pts x lam) :
    ∃ u π π₀, P.IsDWDualOptimal pts u π π₀ ∧ P.dwDualObj u π₀ = P.obj ⬝ᵥ x := by
  let val : I → ℝ := fun i ↦ P.obj ⬝ᵥ pts i
  let res : I → m₁ → ℝ := fun i k ↦ (P.A₁ *ᵥ pts i) k
  have hmulVec (lam' : I → ℝ) (k : m₁) :
      (P.A₁ *ᵥ (∑ i, lam' i • pts i)) k = ∑ i, lam' i * res i k :=
    dotProduct_sum_smul (fun j ↦ P.A₁ k j) pts lam'
  have hfeas_iff (lam' : I → ℝ) :
      LinearProgramming.IsDWMasterFeasible res P.b₁ lam' ↔
        P.IsDWMasterFeasible pts (∑ i, lam' i • pts i) lam' := by
    rw [LinearProgramming.isDWMasterFeasible_iff, LinearProgramming.isSimplexWeight_iff,
      MILPDecomp.isDWMasterFeasible_iff]
    refine ⟨fun ⟨⟨hnn, hsum⟩, huse⟩ ↦ ⟨fun k ↦ ?_, rfl, hsum, hnn⟩,
      fun ⟨hA, _, hsum, hnn⟩ ↦ ⟨⟨hnn, hsum⟩, fun k ↦ ?_⟩⟩
    · rw [hmulVec]; exact huse k
    · have hk := hA k; rwa [hmulVec] at hk
  obtain ⟨hfeas, hmax⟩ := (MILPDecomp.isDWMasterOptimal_iff).mp hopt
  obtain ⟨-, hx_eq, -, -⟩ := (MILPDecomp.isDWMasterFeasible_iff).mp hfeas
  have hLP_opt : LinearProgramming.IsDWMasterOptimal val res P.b₁ lam := by
    rw [LinearProgramming.isDWMasterOptimal_iff]
    refine ⟨(hfeas_iff lam).mpr (by rwa [← hx_eq]), fun lam' hlam' ↦ ?_⟩
    have hle := hmax (∑ i, lam' i • pts i) lam' ((hfeas_iff lam').mp hlam')
    simpa only [LinearProgramming.masterObj_apply, val, hx_eq, dotProduct_sum_smul] using hle
  obtain ⟨u, π₀, hdOpt, hgap⟩ :=
    LinearProgramming.exists_isDWDualOptimal_of_isDWMasterOptimal hLP_opt
  let π : n → ℝ := P.obj - P.A₁ᵀ *ᵥ u
  have hdLP := (LinearProgramming.isDWDualFeasible_iff).mp hdOpt.isDWDualFeasible
  have hdFeas : P.IsDWDualFeasible pts u π π₀ := by
    rw [MILPDecomp.isDWDualFeasible_iff]
    refine ⟨hdLP.1, by simp [π], fun i ↦ ?_⟩
    have hrc := hdLP.2 i
    rw [LinearProgramming.dwReducedCost_apply] at hrc
    have htrans : (P.A₁ᵀ *ᵥ u) ⬝ᵥ pts i = ∑ k : m₁, u k * res i k := by
      rw [Matrix.mulVec_transpose, (Matrix.dotProduct_mulVec u P.A₁ (pts i)).symm]; rfl
    rw [show π ⬝ᵥ pts i = P.obj ⬝ᵥ pts i - (P.A₁ᵀ *ᵥ u) ⬝ᵥ pts i by simp [π, sub_dotProduct],
      htrans]
    linarith
  have hobj_eq : P.dwDualObj u π₀ = P.obj ⬝ᵥ x := by
    rw [MILPDecomp.dwDualObj_apply, hx_eq, dotProduct_sum_smul]
    have hdObj : u ⬝ᵥ P.b₁ + π₀ = LinearProgramming.dwDualObj P.b₁ u π₀ := by
      rw [LinearProgramming.dwDualObj_apply]; rfl
    rw [hdObj, ← hgap, LinearProgramming.masterObj_apply]
  refine ⟨u, π, π₀, (MILPDecomp.isDWDualOptimal_iff).mpr ⟨hdFeas, fun u' π' π₀' hd' ↦ ?_⟩,
    hobj_eq⟩
  have hw := (dw_weak_duality hfeas hd').2.2.2
  rw [MILPDecomp.dwDualObj_apply] at hw hobj_eq
  linarith

/-- Explicit decomposition of the optimal Dantzig–Wolfe bound into a valid inequality for `P.lr1`
and a valid inequality for `innerApprox pts` summing to `P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ x`. -/
theorem dw_bound_decomposition [Fintype I] {P : MILPDecomp m₁ m₂ n} {pts : I → (n → ℝ)}
    {x : n → ℝ} {lam : I → ℝ} (hopt : P.IsDWMasterOptimal pts x lam) :
    ∃ u π π₀,
      P.IsDWDualOptimal pts u π π₀ ∧
      (∀ y ∈ P.lr1, (P.A₁ᵀ *ᵥ u) ⬝ᵥ y ≤ u ⬝ᵥ P.b₁) ∧
      (∀ y ∈ innerApprox pts, π ⬝ᵥ y ≤ π₀) ∧
      P.A₁ᵀ *ᵥ u + π = P.obj ∧
      u ⬝ᵥ P.b₁ + π₀ = P.obj ⬝ᵥ x := by
  obtain ⟨u, π, π₀, hdOpt, hgap⟩ := exists_isDWDualOptimal_of_isDWMasterOptimal hopt
  have hdFeas : P.IsDWDualFeasible pts u π π₀ := ((MILPDecomp.isDWDualOptimal_iff).mp hdOpt).1
  obtain ⟨h1, h2, -⟩ := dw_dual_valid_bounds hdFeas
  rw [MILPDecomp.dwDualObj_apply] at hgap
  exact ⟨u, π, π₀, hdOpt, h1, h2, ((MILPDecomp.isDWDualFeasible_iff).mp hdFeas).2.1, hgap⟩

/-- Optimality certificate for Dantzig–Wolfe decomposition: if `(x, lam)` and `(u, π, π₀)` form a
zero-gap primal-dual pair for `pts` in `P.q2` and `π ⬝ᵥ y ≤ π₀` holds for all subproblem integer
points `P.integerSubPts`, then `x` is optimal over the convexified relaxation `P.lr1 ∩ P.q2`. -/
theorem dw_optimal_over_q2_of_dual_valid [Fintype I] {P : MILPDecomp m₁ m₂ n}
    {pts : I → (n → ℝ)} {x : n → ℝ} {lam : I → ℝ} {u : m₁ → ℝ} {π : n → ℝ} {π₀ : ℝ}
    (hfeas : P.IsDWMasterFeasible pts x lam) (hpts : ∀ i, pts i ∈ P.q2)
    (hd : P.IsDWDualFeasible pts u π π₀) (hgap : P.dwDualObj u π₀ = P.obj ⬝ᵥ x)
    (hvalid : ∀ y ∈ P.integerSubPts, π ⬝ᵥ y ≤ π₀) :
    x ∈ P.lr1 ∩ P.q2 ∧ ∀ y ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ x := by
  have hx_in := (P.mem_lr1_inter_innerApprox_iff_exists_dw pts x).mpr ⟨lam, hfeas⟩
  have hsub := innerApprox_subset_of_convex P.convex_q2 hpts
  have hq2_valid := (P.forall_dotProduct_le_q2_iff π π₀).mpr hvalid
  obtain ⟨h1, -, -⟩ := dw_dual_valid_bounds hd
  have hdecomp := ((MILPDecomp.isDWDualFeasible_iff).mp hd).2.1
  refine ⟨⟨hx_in.1, hsub hx_in.2⟩, fun y hy ↦ ?_⟩
  rw [← hgap, MILPDecomp.dwDualObj_apply, ← hdecomp, add_dotProduct]
  exact add_le_add (h1 y hy.1) (hq2_valid y hy.2)

/-- Whenever `P.lr1 ∩ P.q2` strictly improves upon a zero-gap Dantzig–Wolfe dual certificate
`(u, π, π₀)` for value `P.obj ⬝ᵥ x`, there exists a subproblem integer point
`xNew ∈ P.integerSubPts` violating `π ⬝ᵥ xNew ≤ π₀`, so adding `xNew` to `pts` makes `(u, π, π₀)`
infeasible for the updated Dantzig–Wolfe dual. -/
theorem dw_subproblem_invalidation_of_strict_q2_gap {P : MILPDecomp m₁ m₂ n}
    {pts : I → (n → ℝ)} {x : n → ℝ} {u : m₁ → ℝ} {π : n → ℝ} {π₀ : ℝ}
    (hd : P.IsDWDualFeasible pts u π π₀) (hgap : P.dwDualObj u π₀ = P.obj ⬝ᵥ x)
    (hstrict : ∃ y₀ ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ x < P.obj ⬝ᵥ y₀) :
    ∃ xNew ∈ P.integerSubPts,
      π₀ < π ⬝ᵥ xNew ∧ ¬ P.IsDWDualFeasible (Sum.elim pts (fun _ : Unit ↦ xNew)) u π π₀ := by
  obtain ⟨y₀, hy₀, hlt⟩ := hstrict
  have hex : ∃ xNew ∈ P.integerSubPts, π₀ < π ⬝ᵥ xNew := by
    by_contra hno
    push Not at hno
    have hq2_valid := (P.forall_dotProduct_le_q2_iff π π₀).mpr hno
    obtain ⟨h1, -, -⟩ := dw_dual_valid_bounds hd
    have hdecomp := ((MILPDecomp.isDWDualFeasible_iff).mp hd).2.1
    have hle : P.obj ⬝ᵥ y₀ ≤ P.obj ⬝ᵥ x := by
      rw [← hgap, MILPDecomp.dwDualObj_apply, ← hdecomp, add_dotProduct]
      exact add_le_add (h1 y₀ hy₀.1) (hq2_valid y₀ hy₀.2)
    linarith
  obtain ⟨xNew, hxNew, hviol⟩ := hex
  refine ⟨xNew, hxNew, hviol, fun hd' ↦ ?_⟩
  have hle := ((MILPDecomp.isDWDualFeasible_iff).mp hd').2.2 (Sum.inr ())
  simp only [Sum.elim_inr] at hle
  linarith

/-- Concrete two-dimensional `MILPDecomp` witness of Dantzig–Wolfe degeneracy: two distinct dual
optimal certificates `(u₁, π₁, π₀₁)` and `(u₂, π₂, π₀₂)` certify the same master optimum, and
adding an improving subproblem point `xNew ∈ P.integerSubPts` invalidates `(u₁, π₁, π₀₁)` while
`(u₂, π₂, π₀₂)` remains dual optimal with unchanged objective value. -/
theorem exists_dw_degeneracy_partial_invalidation_fin2 :
    ∃ (P : MILPDecomp (Fin 2) (Fin 4) (Fin 2))
      (pts : Fin 2 → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (lam : Fin 2 → ℝ)
      (u₁ u₂ : Fin 2 → ℝ) (π₁ π₂ : Fin 2 → ℝ) (π₀₁ π₀₂ : ℝ) (xNew : Fin 2 → ℝ),
      (∀ i, pts i ∈ P.integerSubPts) ∧
      xNew ∈ P.integerSubPts ∧
      P.IsDWMasterOptimal pts x lam ∧
      P.IsDWDualOptimal pts u₁ π₁ π₀₁ ∧
      P.IsDWDualOptimal pts u₂ π₂ π₀₂ ∧
      u₁ ≠ u₂ ∧ π₁ ≠ π₂ ∧
      P.dwDualObj u₁ π₀₁ = P.obj ⬝ᵥ x ∧
      P.dwDualObj u₂ π₀₂ = P.obj ⬝ᵥ x ∧
      π₀₁ < π₁ ⬝ᵥ xNew ∧
      let pts' : Fin 3 → (Fin 2 → ℝ) := ![pts 0, pts 1, xNew]
      ¬ P.IsDWDualFeasible pts' u₁ π₁ π₀₁ ∧
      P.IsDWDualOptimal pts' u₂ π₂ π₀₂ ∧
      P.dwDualObj u₂ π₀₂ = P.obj ⬝ᵥ x := by
  let P : MILPDecomp (Fin 2) (Fin 4) (Fin 2) :=
    { obj := ![1, 1]
      A₁ := Matrix.of ![![1, 0], ![0, 1]]
      b₁ := ![1, 1]
      A₂ := Matrix.of ![![-1, 0], ![0, -1], ![1, 0], ![0, 1]]
      b₂ := ![0, 0, 2, 2]
      intVars := Set.univ }
  let pts : Fin 2 → (Fin 2 → ℝ) := ![![0, 0], ![1, 1]]
  let x : Fin 2 → ℝ := ![1, 1]
  let lam : Fin 2 → ℝ := ![0, 1]
  let u₁ : Fin 2 → ℝ := ![0, 2]
  let π₁ : Fin 2 → ℝ := ![1, -1]
  let u₂ : Fin 2 → ℝ := ![2, 0]
  let π₂ : Fin 2 → ℝ := ![-1, 1]
  let xNew : Fin 2 → ℝ := ![2, 0]
  let pts' : Fin 3 → (Fin 2 → ℝ) := ![pts 0, pts 1, xNew]
  have hA₁ (y : Fin 2 → ℝ) : P.A₁ *ᵥ y = y := by
    ext k; fin_cases k <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA₁T (u : Fin 2 → ℝ) : P.A₁ᵀ *ᵥ u = u := by
    ext k; fin_cases k <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlr2 (y : Fin 2 → ℝ) : y ∈ P.lr2 ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 ≤ 2 ∧ y 1 ≤ 2 := by
    rw [MILPDecomp.mem_lr2_iff, Pi.le_def]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, P, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, neg_mul, one_mul, zero_mul, add_zero, zero_add]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h2, h3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h2, h3⟩⟩
  have hpts_int : ∀ i, pts i ∈ P.integerSubPts := fun i ↦ by
    rw [MILPDecomp.mem_integerSubPts_iff, hlr2, mem_mixedIntPoints_iff]
    fin_cases i
    · exact ⟨by norm_num [pts], fun k _ ↦ by fin_cases k <;> exact ⟨0, by norm_num [pts]⟩⟩
    · exact ⟨by norm_num [pts], fun k _ ↦ by fin_cases k <;> exact ⟨1, by norm_num [pts]⟩⟩
  have hxNew_int : xNew ∈ P.integerSubPts := by
    rw [MILPDecomp.mem_integerSubPts_iff, hlr2, mem_mixedIntPoints_iff]
    refine ⟨by norm_num [xNew], fun k _ ↦ ?_⟩
    fin_cases k
    · exact ⟨2, by norm_num [xNew]⟩
    · exact ⟨0, by norm_num [xNew]⟩
  have hfeas : P.IsDWMasterFeasible pts x lam := by
    rw [MILPDecomp.isDWMasterFeasible_iff, hA₁]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [P, x], ?_, by norm_num [lam, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num [lam]⟩
    ext k; fin_cases k <;> norm_num [x, lam, pts, Fin.sum_univ_two]
  have hd₁ : P.IsDWDualFeasible pts u₁ π₁ 0 := by
    rw [MILPDecomp.isDWDualFeasible_iff, hA₁T]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [u₁],
      by ext k; fin_cases k <;> norm_num [P, u₁, π₁],
      fun i ↦ by fin_cases i <;> norm_num [pts, π₁, dotProduct, Fin.sum_univ_two]⟩
  have hd₂ : P.IsDWDualFeasible pts u₂ π₂ 0 := by
    rw [MILPDecomp.isDWDualFeasible_iff, hA₁T]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [u₂],
      by ext k; fin_cases k <;> norm_num [P, u₂, π₂],
      fun i ↦ by fin_cases i <;> norm_num [pts, π₂, dotProduct, Fin.sum_univ_two]⟩
  have hobj_x : P.obj ⬝ᵥ x = 2 := by norm_num [P, x, dotProduct, Fin.sum_univ_two]
  have hgap₁ : P.dwDualObj u₁ 0 = P.obj ⬝ᵥ x := by
    rw [MILPDecomp.dwDualObj_apply, hobj_x]; norm_num [P, u₁, dotProduct, Fin.sum_univ_two]
  have hgap₂ : P.dwDualObj u₂ 0 = P.obj ⬝ᵥ x := by
    rw [MILPDecomp.dwDualObj_apply, hobj_x]; norm_num [P, u₂, dotProduct, Fin.sum_univ_two]
  have mkDualOpt : ∀ {J : Type} [Fintype J] {q : J → (Fin 2 → ℝ)} {l : J → ℝ}
      {u π : Fin 2 → ℝ}, P.IsDWMasterFeasible q x l → P.IsDWDualFeasible q u π 0 →
      P.dwDualObj u 0 = P.obj ⬝ᵥ x → P.IsDWDualOptimal q u π 0 :=
    fun hf hd hg ↦ (MILPDecomp.isDWDualOptimal_iff).mpr ⟨hd, fun u' π' π₀' hd' ↦ by
      have hw := (dw_weak_duality hf hd').2.2.2
      rw [MILPDecomp.dwDualObj_apply] at hw hg; linarith⟩
  have hopt : P.IsDWMasterOptimal pts x lam := (MILPDecomp.isDWMasterOptimal_iff).mpr
    ⟨hfeas, fun x' lam' hf' ↦ by linarith [(dw_weak_duality hf' hd₁).2.2.2, hgap₁]⟩
  have hviol₁ : (0 : ℝ) < π₁ ⬝ᵥ xNew := by norm_num [π₁, xNew, dotProduct, Fin.sum_univ_two]
  have hnot_hd₁' : ¬ P.IsDWDualFeasible pts' u₁ π₁ 0 := fun h ↦ by
    have h2 : π₁ ⬝ᵥ pts' 2 ≤ 0 := ((MILPDecomp.isDWDualFeasible_iff).mp h).2.2 2
    have hpts2 : pts' 2 = xNew := rfl
    rw [hpts2] at h2; linarith
  have hfeas' : P.IsDWMasterFeasible pts' x ![0, 1, 0] := by
    rw [MILPDecomp.isDWMasterFeasible_iff, hA₁]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [P, x], ?_, by norm_num [Fin.sum_univ_three],
      fun i ↦ by fin_cases i <;> norm_num⟩
    ext k; fin_cases k <;> norm_num [x, pts', pts, Fin.sum_univ_three]
  have hd₂' : P.IsDWDualFeasible pts' u₂ π₂ 0 := by
    rw [MILPDecomp.isDWDualFeasible_iff, hA₁T]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [u₂],
      by ext k; fin_cases k <;> norm_num [P, u₂, π₂],
      fun i ↦ by fin_cases i <;> norm_num [pts', pts, xNew, π₂, dotProduct, Fin.sum_univ_two]⟩
  refine ⟨P, pts, x, lam, u₁, u₂, π₁, π₂, 0, 0, xNew, hpts_int, hxNew_int, hopt,
    mkDualOpt hfeas hd₁ hgap₁, mkDualOpt hfeas hd₂ hgap₂,
    fun h ↦ by have h0 := congrFun h 0; norm_num [u₁, u₂] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [π₁, π₂] at h0,
    hgap₁, hgap₂, hviol₁, hnot_hd₁', mkDualOpt hfeas' hd₂' hgap₂, hgap₂⟩

end DantzigWolfeDuality

/-! ### 2. Fenchel master optimality and strict cut separation -/

section FenchelMasterDuality

variable {m₁ m₂ n : Type*} [Fintype n]

/-- Stopping criterion for the Fenchel master LP: if `C` is a valid outer approximation of `P.q2`
and an optimal Fenchel master solution `xCheck` belongs to `P.q2`, then `xCheck` is optimal over
`P.lr1 ∩ P.q2`. -/
theorem fenchelMasterOptimal_over_q2_of_mem {P : MILPDecomp m₁ m₂ n}
    {C : Set (Optimization.LinearCut n)} {xCheck : n → ℝ}
    (hC : IsValidOuterApprox P.q2 C) (hopt : P.IsFenchelMasterOptimal C xCheck)
    (hx : xCheck ∈ P.q2) :
    xCheck ∈ P.lr1 ∩ P.q2 ∧ ∀ y ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ xCheck := by
  obtain ⟨hfeas, hmax⟩ := (MILPDecomp.isFenchelMasterOptimal_iff).mp hopt
  have hx_lr1 : xCheck ∈ P.lr1 := by
    rw [MILPDecomp.isFenchelMasterFeasible_def] at hfeas; exact hfeas.1
  have hsub := subset_outerApprox_of_isValidOuterApprox hC
  refine ⟨⟨hx_lr1, hx⟩, fun y hy ↦ hmax y ?_⟩
  rw [MILPDecomp.isFenchelMasterFeasible_def]; exact ⟨hy.1, hsub hy.2⟩

/-- Strict separation of an exterior point `xCheck ∉ Q₂` from a closed convex set `Q₂ ⊆ ℝⁿ` by a
valid coordinate linear cut `cut` with strictly positive violation `0 < sepObj xCheck cut`. -/
theorem exists_separating_cut_of_notMem_closed_convex {Q₂ : Set (n → ℝ)}
    (hQ_closed : IsClosed Q₂) (hQ_conv : Convex ℝ Q₂) {xCheck : n → ℝ} (hx : xCheck ∉ Q₂) :
    ∃ cut : Optimization.LinearCut n, IsSepCutFeasible Q₂ cut ∧ 0 < sepObj xCheck cut := by
  classical
  obtain ⟨f, u, hfu_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hQ_conv hQ_closed hx
  let π : n → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ y : n → ℝ, f y = π ⬝ᵥ y := fun y ↦ by
    have hy : y = ∑ i : n, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, π]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨⟨π, u⟩, (isSepCutFeasible_iff).mpr fun y hy ↦ ?_, ?_⟩
  · simpa only [← hf_eq y] using (hfu_lt y hy).le
  · rw [sepObj_apply]; simp only [← hf_eq xCheck]; linarith

/-- Adding a valid strictly separating cut for `xCheck ∉ P.q2` to a valid outer approximation `C`
preserves validity (`P.q2 ⊆ outerApprox (insert cut C)`) while strictly excluding `xCheck` from
`P.lr1 ∩ outerApprox (insert cut C)`. -/
theorem exists_fenchel_cut_refining_outerApprox {P : MILPDecomp m₁ m₂ n}
    {C : Set (Optimization.LinearCut n)} {xCheck : n → ℝ}
    (hC : IsValidOuterApprox P.q2 C) (hclosed : IsClosed P.q2) (hx : xCheck ∉ P.q2) :
    ∃ cut : Optimization.LinearCut n,
      IsSepCutFeasible P.q2 cut ∧
      0 < sepObj xCheck cut ∧
      IsValidOuterApprox P.q2 (insert cut C) ∧
      P.q2 ⊆ outerApprox (insert cut C) ∧
      xCheck ∉ P.lr1 ∩ outerApprox (insert cut C) := by
  obtain ⟨cut, hfeas, hpos⟩ :=
    exists_separating_cut_of_notMem_closed_convex hclosed P.convex_q2 hx
  have hvalid_ins : IsValidOuterApprox P.q2 (insert cut C) := by
    rw [isValidOuterApprox_def]
    rintro c (hc | hc)
    · subst hc; exact (isSepCutFeasible_def P.q2 c).mp hfeas
    · exact (isValidOuterApprox_def P.q2 C).mp hC c hc
  refine ⟨cut, hfeas, hpos, hvalid_ins, subset_outerApprox_of_isValidOuterApprox hvalid_ins,
    fun hx_in ↦ ?_⟩
  have hle := (mem_outerApprox_iff).mp hx_in.2 cut (Set.mem_insert cut C)
  rw [sepObj_apply] at hpos; linarith

/-- Fenchel decomposition dichotomy: for an optimal solution `xCheck` of the Fenchel master LP
over a valid outer approximation `C` of a closed `P.q2`, either `xCheck` is already optimal over
`P.lr1 ∩ P.q2`, or there exists a valid cut strictly separating `xCheck` from `P.q2` and refining
the outer approximation. -/
theorem milp_fenchel_stop_or_separate {P : MILPDecomp m₁ m₂ n}
    {C : Set (Optimization.LinearCut n)} {xCheck : n → ℝ}
    (hC : IsValidOuterApprox P.q2 C) (hopt : P.IsFenchelMasterOptimal C xCheck)
    (hclosed : IsClosed P.q2) :
    (xCheck ∈ P.lr1 ∩ P.q2 ∧ ∀ y ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ xCheck) ∨
    (∃ cut : Optimization.LinearCut n,
      IsSepCutFeasible P.q2 cut ∧
      0 < sepObj xCheck cut ∧
      IsValidOuterApprox P.q2 (insert cut C) ∧
      P.q2 ⊆ outerApprox (insert cut C) ∧
      xCheck ∉ P.lr1 ∩ outerApprox (insert cut C)) := by
  by_cases hx : xCheck ∈ P.q2
  · exact Or.inl (fenchelMasterOptimal_over_q2_of_mem hC hopt hx)
  · exact Or.inr (exists_fenchel_cut_refining_outerApprox hC hclosed hx)

end FenchelMasterDuality

/-! ### 3. Conforti–Wolsey valid-cut cone, necessity counterexample, and facets -/

section ValidCutConeSection

variable {n : Type*} [Fintype n]

/-- Specialization of the Conforti–Wolsey valid-cut cone representation to any nonempty convex
polyhedron `Q₂ ⊆ ℝⁿ`, bridged to coordinate-space cuts `Optimization.LinearCut n`. -/
theorem validCutCone_eq_add_span_of_isConvexPolyhedron {Q₂ : Set (n → ℝ)}
    (hQ : TauCeti.IsConvexPolyhedron Q₂) (hne : Q₂.Nonempty) :
    ∃ (t : ℕ)
      (πEq : Fin t → StrongDual ℝ (n → ℝ) × ℝ)
      (πLe : Fin (Optimization.IntegerProgramming.polyhedronFacetCount Q₂) →
        StrongDual ℝ (n → ℝ) × ℝ),
      Optimization.IntegerProgramming.IsIrredundantAffRep Q₂ πEq ∧
      Optimization.IntegerProgramming.IsIrredundantFacetRep Q₂ πLe ∧
      (Optimization.IntegerProgramming.validCutCone Q₂ : Set (StrongDual ℝ (n → ℝ) × ℝ)) =
        (PointedCone.hull ℝ (insert ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) (Set.range πLe)) :
          Set (StrongDual ℝ (n → ℝ) × ℝ)) +
        (Submodule.span ℝ (Set.range πEq) : Set (StrongDual ℝ (n → ℝ) × ℝ)) ∧
      ∀ cut : Optimization.LinearCut n, IsSepCutFeasible Q₂ cut ↔
        Optimization.IntegerProgramming.linearCutToCutPair cut ∈
          (PointedCone.hull ℝ (insert ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) (Set.range πLe)) :
            Set (StrongDual ℝ (n → ℝ) × ℝ)) +
          (Submodule.span ℝ (Set.range πEq) : Set (StrongDual ℝ (n → ℝ) × ℝ)) := by
  obtain ⟨t, πEq, hEq⟩ := Optimization.IntegerProgramming.exists_isIrredundantAffRep hne
  obtain ⟨πLe, hLe⟩ :=
    Optimization.IntegerProgramming.exists_isIrredundantFacetRep_of_isConvexPolyhedron hQ hne
  have hcone := Optimization.IntegerProgramming.validCutCone_eq_add_span hne hEq hLe
  refine ⟨t, πEq, πLe, hEq, hLe, hcone, fun cut ↦ ?_⟩
  rw [isSepCutFeasible_def, ← Optimization.IntegerProgramming.mem_validCutSet_linearCut_iff,
    ← Optimization.IntegerProgramming.mem_validCutCone_iff, ← SetLike.mem_coe, hcone]

/-- Counterexample refuting unconditional necessity of `(0, 1)` in the Conforti–Wolsey valid-cut
cone representation: on the unit interval `[0, 1] ⊂ ℝ¹`, `(0, 1)` lies in the cone generated by
the two facet inequalities alone. -/
theorem exists_conforti_wolsey_necessity_counterexample :
    ∃ (P : Set (Fin 1 → ℝ))
      (πEq : Fin 0 → StrongDual ℝ (Fin 1 → ℝ) × ℝ)
      (πLe : Fin 2 → StrongDual ℝ (Fin 1 → ℝ) × ℝ),
      P.Nonempty ∧
      Optimization.IntegerProgramming.IsIrredundantAffRep P πEq ∧
      Optimization.IntegerProgramming.IsIrredundantFacetRep P πLe ∧
      ((0 : StrongDual ℝ (Fin 1 → ℝ)), (1 : ℝ)) ∈
        (PointedCone.hull ℝ (Set.range πLe) : Set (StrongDual ℝ (Fin 1 → ℝ) × ℝ)) +
        (Submodule.span ℝ (Set.range πEq) : Set (StrongDual ℝ (Fin 1 → ℝ) × ℝ)) :=
  Optimization.IntegerProgramming.exists_trivial_cut_mem_cone_unitInterval

/-- Sharp necessity characterization for the Conforti–Wolsey generators: every facet generator
`πLe j₀` and affine-envelope generator `πEq k₀` is always strictly necessary, whereas `(0, 1)` is
strictly necessary if and only if the reversed facet inequalities are jointly feasible on
`affineSpan ℝ Q₂`. -/
theorem conforti_wolsey_exact_necessity {Jeq Jle : Type*} [Finite Jeq] [Finite Jle]
    {Q₂ : Set (n → ℝ)} {πEq : Jeq → StrongDual ℝ (n → ℝ) × ℝ}
    {πLe : Jle → StrongDual ℝ (n → ℝ) × ℝ}
    (hEq : Optimization.IntegerProgramming.IsIrredundantAffRep Q₂ πEq)
    (hLe : Optimization.IntegerProgramming.IsIrredundantFacetRep Q₂ πLe) :
    (∀ j₀ : Jle,
      πLe j₀ ∉
        (PointedCone.hull ℝ
            (insert ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) (πLe '' {j | j ≠ j₀})) :
          Set (StrongDual ℝ (n → ℝ) × ℝ)) +
        (Submodule.span ℝ (Set.range πEq) : Set (StrongDual ℝ (n → ℝ) × ℝ))) ∧
    (∀ k₀ : Jeq,
      πEq k₀ ∉
        (PointedCone.hull ℝ
            (insert ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) (Set.range πLe)) :
          Set (StrongDual ℝ (n → ℝ) × ℝ)) +
        (Submodule.span ℝ (πEq '' {k | k ≠ k₀}) : Set (StrongDual ℝ (n → ℝ) × ℝ))) ∧
    (((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) ∉
        (PointedCone.hull ℝ (Set.range πLe) : Set (StrongDual ℝ (n → ℝ) × ℝ)) +
        (Submodule.span ℝ (Set.range πEq) : Set (StrongDual ℝ (n → ℝ) × ℝ)) ↔
      ∃ y ∈ (affineSpan ℝ Q₂ : Set (n → ℝ)), ∀ j, (πLe j).2 ≤ (πLe j).1 y) :=
  ⟨fun j₀ ↦ Optimization.IntegerProgramming.facet_generator_not_mem_cone_erase hEq hLe j₀,
   fun k₀ ↦ Optimization.IntegerProgramming.affSpan_generator_not_mem_cone_erase hEq hLe k₀,
   Optimization.IntegerProgramming.trivial_cut_not_mem_cone_iff hEq⟩

private lemma linearCutToCutPair_eq_smul_zero_one_iff (cut : Optimization.LinearCut n) (r : ℝ) :
    Optimization.IntegerProgramming.linearCutToCutPair cut =
      r • ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) ↔ cut = ⟨0, r⟩ := by
  classical
  constructor
  · intro h
    have h1 : (Optimization.IntegerProgramming.linearCutToCutPair cut).1 = 0 := by
      simpa using congrArg Prod.fst h
    have h2 : (Optimization.IntegerProgramming.linearCutToCutPair cut).2 = r := by
      simpa using congrArg Prod.snd h
    cases cut with
    | mk coeff rhs =>
      simp only [Optimization.IntegerProgramming.linearCutToCutPair_snd] at h2
      have hcoeff : coeff = 0 := by
        ext i
        have hi := DFunLike.congr_fun h1 (Pi.single i (1 : ℝ))
        rw [Optimization.IntegerProgramming.linearCutToCutPair_fst_apply] at hi
        simpa [dotProduct, Pi.single_apply] using hi
      subst hcoeff; subst h2; rfl
  · rintro rfl
    ext x
    · rw [Optimization.IntegerProgramming.linearCutToCutPair_fst_apply]; simp
    · simp

/-- Single-hyperplane normalization yields facets on a full-dimensional nonempty convex polyhedron
`Q₂ ⊆ ℝⁿ`: if `φ` is strictly positive on nonzero valid cuts, then every nonzero, non-trivial
extreme point `cut` of the normalized valid-cut slice defines a facet of `Q₂`. -/
theorem isFacet_of_mem_extremePoints_hyperplane_le {Q₂ : Set (n → ℝ)}
    (hne : Q₂.Nonempty) (hQ : TauCeti.IsConvexPolyhedron Q₂) (htop : affineSpan ℝ Q₂ = ⊤)
    (φ : Module.Dual ℝ (StrongDual ℝ (n → ℝ) × ℝ))
    (hφ_pos : ∀ d ∈ Optimization.IntegerProgramming.validCutSet Q₂, d ≠ 0 → 0 < φ d)
    {cut : Optimization.LinearCut n}
    (hcut : Optimization.IntegerProgramming.linearCutToCutPair cut ∈
      Set.extremePoints ℝ {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | φ d ≤ 1})
    (hcut_ne : cut ≠ ⟨0, 0⟩) (hcut_nontriv : ∀ r : ℝ, 0 < r → cut ≠ ⟨0, r⟩) :
    Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} := by
  have hc_ne : Optimization.IntegerProgramming.linearCutToCutPair cut ≠ 0 := fun h ↦ by
    have h0 : Optimization.IntegerProgramming.linearCutToCutPair cut =
        (0 : ℝ) • ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) := by simpa using h
    exact hcut_ne ((linearCutToCutPair_eq_smul_zero_one_iff cut 0).mp h0)
  have hc_nontriv : ∀ r : ℝ, 0 < r →
      Optimization.IntegerProgramming.linearCutToCutPair cut ≠
        r • ((0 : StrongDual ℝ (n → ℝ)), (1 : ℝ)) :=
    fun r hr h ↦ hcut_nontriv r hr ((linearCutToCutPair_eq_smul_zero_one_iff cut r).mp h)
  have hext := Optimization.IntegerProgramming.isExtremeRay_of_mem_extremePoints_hyperplane_le
    φ hφ_pos hcut hc_ne
  have hfacet := Optimization.IntegerProgramming.isFacet_of_extremeRay_validCutCone
    hne hQ htop hcut.1.1 hc_ne hc_nontriv hext
  simpa only [Optimization.IntegerProgramming.linearCutToCutPair_fst_apply,
    Optimization.IntegerProgramming.linearCutToCutPair_snd] using hfacet

/-- Corollary of single-hyperplane normalization: strict separation (`0 < cut.violation xCheck`)
automatically excludes both the zero cut and positive multiples of the trivial cut `⟨0, 1⟩`, so
any strictly separating extreme point defines a facet of `Q₂`. -/
theorem isFacet_of_mem_extremePoints_hyperplane_le_of_sep {Q₂ : Set (n → ℝ)}
    (hne : Q₂.Nonempty) (hQ : TauCeti.IsConvexPolyhedron Q₂) (htop : affineSpan ℝ Q₂ = ⊤)
    (φ : Module.Dual ℝ (StrongDual ℝ (n → ℝ) × ℝ))
    (hφ_pos : ∀ d ∈ Optimization.IntegerProgramming.validCutSet Q₂, d ≠ 0 → 0 < φ d)
    {cut : Optimization.LinearCut n} {xCheck : n → ℝ}
    (hcut : Optimization.IntegerProgramming.linearCutToCutPair cut ∈
      Set.extremePoints ℝ {d ∈ Optimization.IntegerProgramming.validCutSet Q₂ | φ d ≤ 1})
    (hsep : 0 < cut.violation xCheck) :
    Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} := by
  rw [Optimization.LinearCut.violation_def] at hsep
  refine isFacet_of_mem_extremePoints_hyperplane_le hne hQ htop φ hφ_pos hcut ?_ ?_
  · rintro rfl; simp at hsep
  · intro r hr hEq; subst hEq; simp at hsep; linarith

end ValidCutConeSection

/-! ### 4. Norm-normalized separation `‖π‖ ≤ 1` and non-facet `ℓ₂` cut witness -/

section NormSeparation

/-- Pullback of a coordinate-space seminorm `p` on `n → ℝ` to `EuclideanSpace ℝ n`. -/
def toEuclidSeminorm {n : Type*} (p : Seminorm ℝ (n → ℝ)) : Seminorm ℝ (EuclideanSpace ℝ n) :=
  p.comp (EuclideanSpace.equiv n ℝ).toLinearMap
theorem toEuclidSeminorm_def {n : Type*} (p : Seminorm ℝ (n → ℝ)) :
    toEuclidSeminorm p = p.comp (EuclideanSpace.equiv n ℝ).toLinearMap := by rfl
@[simp, grind =] theorem toEuclidSeminorm_apply {n : Type*} (p : Seminorm ℝ (n → ℝ))
    (v : EuclideanSpace ℝ n) : toEuclidSeminorm p v = p (EuclideanSpace.equiv n ℝ v) := by rfl

/-- Definiteness transfers from `p` on `n → ℝ` to `toEuclidSeminorm p` on `EuclideanSpace ℝ n`. -/
theorem toEuclidSeminorm_definite {n : Type*} (p : Seminorm ℝ (n → ℝ))
    (hp : ∀ x, p x = 0 → x = 0) :
    ∀ v : EuclideanSpace ℝ n, toEuclidSeminorm p v = 0 → v = 0 := fun v hv ↦
  (EuclideanSpace.equiv n ℝ).injective (by simpa using hp _ hv)

/-- The Euclidean `ℓ₂` seminorm on coordinate space `n → ℝ`. -/
def coordL2Seminorm (n : Type*) [Fintype n] : Seminorm ℝ (n → ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ n)).comp (EuclideanSpace.equiv n ℝ).symm.toLinearMap
theorem coordL2Seminorm_def (n : Type*) [Fintype n] :
    coordL2Seminorm n =
      (normSeminorm ℝ (EuclideanSpace ℝ n)).comp (EuclideanSpace.equiv n ℝ).symm.toLinearMap := by
  rfl

variable {n : Type*} [Fintype n]

private lemma inner_symm_eq_dotProduct (u v : n → ℝ) :
    ⟪(EuclideanSpace.equiv n ℝ).symm u, (EuclideanSpace.equiv n ℝ).symm v⟫_ℝ = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  exact dotProduct_comm v u

/-- The dual norm `p_*` on coordinate space `n → ℝ` induced by a definite seminorm `p` via the
canonical identification with `EuclideanSpace ℝ n`. -/
def coordDualNorm (p : Seminorm ℝ (n → ℝ)) (hp : ∀ x, p x = 0 → x = 0) : Seminorm ℝ (n → ℝ) :=
  ((toEuclidSeminorm p).dualNorm (toEuclidSeminorm_definite p hp)).comp
    (EuclideanSpace.equiv n ℝ).symm.toLinearMap
theorem coordDualNorm_def (p : Seminorm ℝ (n → ℝ)) (hp : ∀ x, p x = 0 → x = 0) :
    coordDualNorm p hp =
      ((toEuclidSeminorm p).dualNorm (toEuclidSeminorm_definite p hp)).comp
        (EuclideanSpace.equiv n ℝ).symm.toLinearMap := by rfl
@[simp, grind =] theorem coordDualNorm_apply (p : Seminorm ℝ (n → ℝ)) (hp : ∀ x, p x = 0 → x = 0)
    (y : n → ℝ) :
    coordDualNorm p hp y =
      (toEuclidSeminorm p).dualNorm (toEuclidSeminorm_definite p hp)
        ((EuclideanSpace.equiv n ℝ).symm y) := by rfl

/-- The coordinate dual norm of a definite seminorm is definite. -/
theorem coordDualNorm_eq_zero_iff (p : Seminorm ℝ (n → ℝ)) (hp : ∀ x, p x = 0 → x = 0)
    (y : n → ℝ) : coordDualNorm p hp y = 0 ↔ y = 0 := by
  rw [coordDualNorm_apply, Seminorm.dualNorm_eq_zero_iff]
  exact ⟨fun h ↦ (EuclideanSpace.equiv n ℝ).symm.injective (by simpa using h),
    fun h ↦ by simp [h]⟩

@[simp, grind =] theorem coordL2Seminorm_apply (x : n → ℝ) :
    coordL2Seminorm n x = ‖(EuclideanSpace.equiv n ℝ).symm x‖ := by rfl

/-- Definiteness of `coordL2Seminorm`. -/
theorem coordL2Seminorm_eq_zero_iff (x : n → ℝ) : coordL2Seminorm n x = 0 ↔ x = 0 := by
  rw [coordL2Seminorm_apply, norm_eq_zero]
  exact ⟨fun h ↦ (EuclideanSpace.equiv n ℝ).symm.injective (by simpa using h),
    fun h ↦ by simp [h]⟩

/-- Self-duality of the Euclidean `ℓ₂` norm on `n → ℝ`: `coordDualNorm (coordL2Seminorm n) _ y =
coordL2Seminorm n y`. -/
theorem coordDualNorm_coordL2Seminorm (y : n → ℝ) :
    coordDualNorm (coordL2Seminorm n) (fun x hx ↦ (coordL2Seminorm_eq_zero_iff x).mp hx) y =
      coordL2Seminorm n y := by
  rw [coordDualNorm_apply, coordL2Seminorm_apply]
  have hcomp : toEuclidSeminorm (coordL2Seminorm n) = normSeminorm ℝ (EuclideanSpace ℝ n) := by
    ext v; simp [toEuclidSeminorm_apply, coordL2Seminorm_apply]
  have hdef := toEuclidSeminorm_definite (coordL2Seminorm n)
    (fun x hx ↦ (coordL2Seminorm_eq_zero_iff x).mp hx)
  calc (toEuclidSeminorm (coordL2Seminorm n)).dualNorm hdef ((EuclideanSpace.equiv n ℝ).symm y)
      = (normSeminorm ℝ (EuclideanSpace ℝ n)).dualNorm (fun _ hx ↦ norm_eq_zero.mp hx)
          ((EuclideanSpace.equiv n ℝ).symm y) := by
            simp only [Seminorm.dualNorm_apply, Seminorm.dualNormFun_def, hcomp]
    _ = ‖(EuclideanSpace.equiv n ℝ).symm y‖ :=
        Seminorm.dualNorm_normSeminorm ((EuclideanSpace.equiv n ℝ).symm y)

/-- Weak duality for norm-normalized separation on coordinate space `n → ℝ`: the violation of any
valid `p`-normalized separating cut at `xCheck` is bounded above by the dual-norm distance
`coordDualNorm p hp (xStar - xCheck)` to any point `xStar ∈ Q₂`. -/
theorem normCut_weak_duality (p : Seminorm ℝ (n → ℝ)) (hp : ∀ x, p x = 0 → x = 0)
    {Q₂ : Set (n → ℝ)} {xCheck xStar : n → ℝ} {cut : Optimization.LinearCut n}
    (hxStar : xStar ∈ Q₂) (hcut : IsNormCutFeasible Q₂ p cut) :
    sepObj xCheck cut ≤ coordDualNorm p hp (xStar - xCheck) := by
  obtain ⟨hvalid, hnorm⟩ := (isNormCutFeasible_iff).mp hcut
  let e := (EuclideanSpace.equiv n ℝ).symm
  have hp_le : toEuclidSeminorm p (e cut.coeff) ≤ 1 := by
    rw [toEuclidSeminorm_apply, (EuclideanSpace.equiv n ℝ).apply_symm_apply]
    exact hnorm
  have hmem : e xStar ∈ e '' Q₂ := ⟨xStar, hxStar, rfl⟩
  have hcutE : ∀ y ∈ e '' Q₂, ⟪e cut.coeff, y⟫_ℝ ≤ cut.rhs := by
    rintro _ ⟨y, hy, rfl⟩; rw [inner_symm_eq_dotProduct]; exact hvalid y hy
  have hweak := Convex.inner_sub_le_dualNorm_of_valid_cut (toEuclidSeminorm p)
    (toEuclidSeminorm_definite p hp) hmem hp_le hcutE (xCheck := e xCheck)
  rw [inner_symm_eq_dotProduct, ← map_sub] at hweak
  simpa only [sepObj_apply, coordDualNorm_apply, e] using hweak

/-- Strong duality for norm-normalized separation on coordinate space `n → ℝ`: for any nonempty
closed convex set `Q₂ ⊆ ℝⁿ`, exterior point `xCheck ∉ Q₂`, and definite seminorm `p`, there exist
a dual-norm closest point `xStar ∈ Q₂` and a `p`-normalized valid cut tight at `xStar` maximizing
`sepObj xCheck`, with common strictly positive optimal value
`coordDualNorm p hp (xStar - xCheck)`. -/
theorem normCut_strong_duality_coords (p : Seminorm ℝ (n → ℝ)) (hp : ∀ x, p x = 0 → x = 0)
    {Q₂ : Set (n → ℝ)} (hQ_ne : Q₂.Nonempty) (hQ_closed : IsClosed Q₂) (hQ_conv : Convex ℝ Q₂)
    {xCheck : n → ℝ} (hx : xCheck ∉ Q₂) :
    ∃ xStar ∈ Q₂, ∃ cut : Optimization.LinearCut n,
      (∀ y ∈ Q₂, coordDualNorm p hp (xStar - xCheck) ≤ coordDualNorm p hp (y - xCheck)) ∧
      IsNormCutFeasible Q₂ p cut ∧
      cut.coeff ⬝ᵥ xStar = cut.rhs ∧
      sepObj xCheck cut = coordDualNorm p hp (xStar - xCheck) ∧
      0 < sepObj xCheck cut ∧
      ∀ cut', IsNormCutFeasible Q₂ p cut' → sepObj xCheck cut' ≤ sepObj xCheck cut := by
  let e := (EuclideanSpace.equiv n ℝ).symm
  have hx' : e xCheck ∉ e '' Q₂ := fun ⟨y, hy, hyEq⟩ ↦ hx ((e.injective hyEq) ▸ hy)
  obtain ⟨xStarE, ⟨xStar, hxStarQ, rfl⟩, lamStarE, hminE, hnormE, hcutE, heqE, _⟩ :=
    Convex.normCut_strong_duality (toEuclidSeminorm p) (toEuclidSeminorm_definite p hp)
      (hQ_ne.image e) (e.toHomeomorph.isClosedMap Q₂ hQ_closed)
      (hQ_conv.linear_image e.toLinearMap) hx'
  let π : n → ℝ := EuclideanSpace.equiv n ℝ lamStarE
  have hlamE : e π = lamStarE := (EuclideanSpace.equiv n ℝ).symm_apply_apply lamStarE
  let cut : Optimization.LinearCut n := ⟨π, π ⬝ᵥ xStar⟩
  have hcutFeas : IsNormCutFeasible Q₂ p cut := by
    rw [isNormCutFeasible_iff]
    refine ⟨fun y hy ↦ ?_, by simpa [toEuclidSeminorm_apply, π] using hnormE⟩
    have hy' := hcutE (e y) ⟨y, hy, rfl⟩
    rwa [← hlamE, inner_symm_eq_dotProduct, inner_symm_eq_dotProduct] at hy'
  have hsep_eq : sepObj xCheck cut = coordDualNorm p hp (xStar - xCheck) := by
    rw [sepObj_apply, coordDualNorm_apply]
    change π ⬝ᵥ xCheck - π ⬝ᵥ xStar = _
    rw [← inner_symm_eq_dotProduct π xCheck, ← inner_symm_eq_dotProduct π xStar, hlamE, heqE,
      ← map_sub]
  have hpos : 0 < sepObj xCheck cut := by
    rw [hsep_eq]
    refine lt_of_le_of_ne (apply_nonneg (coordDualNorm p hp) _) fun h0 ↦ ?_
    exact hx ((sub_eq_zero.mp ((coordDualNorm_eq_zero_iff p hp _).mp h0.symm)) ▸ hxStarQ)
  refine ⟨xStar, hxStarQ, cut, fun y hy ↦ ?_, hcutFeas, rfl, hsep_eq, hpos, fun cut' hcut' ↦ ?_⟩
  · have hm := hminE (e y) ⟨y, hy, rfl⟩
    rw [← map_sub, ← map_sub] at hm
    simpa only [coordDualNorm_apply, e] using hm
  · rw [hsep_eq]; exact normCut_weak_duality p hp hxStarQ hcut'

/-- Concrete two-dimensional counterexample showing that an optimal `ℓ₂`-normalized separating cut
need not induce a facet of `Q₂`: for the hexagon with vertices `(2, 1), (4, 1), (4, 4), (2, 4),
(1, 3), (1, 2)` and exterior point `xCheck = (5, 0)`, the `ℓ₂`-optimal cut
`(1 / √2) • (1, -1) ⬝ᵥ x ≤ 3 / √2` intersects `Q₂` only at the singleton vertex `(4, 1)`, which is
not a facet of `Q₂`. -/
theorem exists_l2_norm_optimal_cut_not_facet_fin2 :
    let V : Set (Fin 2 → ℝ) := {![2, 1], ![4, 1], ![4, 4], ![2, 4], ![1, 3], ![1, 2]}
    let Q₂ : Set (Fin 2 → ℝ) := convexHull ℝ V
    let xCheck : Fin 2 → ℝ := ![5, 0]
    let p₂ : Seminorm ℝ (Fin 2 → ℝ) := coordL2Seminorm (Fin 2)
    let cut : Optimization.LinearCut (Fin 2) :=
      ⟨(1 / Real.sqrt 2) • ![1, -1], 3 / Real.sqrt 2⟩
    IsNormCutFeasible Q₂ p₂ cut ∧
    0 < sepObj xCheck cut ∧
    (∀ cut', IsNormCutFeasible Q₂ p₂ cut' → sepObj xCheck cut' ≤ sepObj xCheck cut) ∧
    {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} = {![4, 1]} ∧
    ¬ Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} := by
  intro V Q₂ xCheck p₂ cut
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
  have hp₂ : ∀ x : Fin 2 → ℝ, p₂ x = 0 → x = 0 :=
    fun x hx ↦ (coordL2Seminorm_eq_zero_iff x).mp hx
  have hnorm_vec (a b : ℝ) : p₂ ![a, b] = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [show p₂ ![a, b] = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]‖ from rfl,
      EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hvalidV : ∀ (a : Fin 2 → ℝ) (b : ℝ), (∀ v ∈ V, a ⬝ᵥ v ≤ b) → ∀ x ∈ Q₂, a ⬝ᵥ x ≤ b :=
    fun a b hv ↦ Optimization.LinearCut.validFor_iff.mp
      ((Optimization.LinearCut.validFor_iff (cut := ⟨a, b⟩)).mpr hv).convexHull
  have hbase_valid : ∀ x ∈ Q₂, (![1, -1] : Fin 2 → ℝ) ⬝ᵥ x ≤ 3 := hvalidV ![1, -1] 3 <| by
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num [dotProduct, Fin.sum_univ_two]
  have hx0_le : ∀ x ∈ Q₂, x 0 ≤ 4 := fun x hx ↦ by
    have h := hvalidV ![1, 0] 4 (by
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num [dotProduct, Fin.sum_univ_two]) x hx
    simpa [dotProduct, Fin.sum_univ_two] using h
  have hx1_ge : ∀ x ∈ Q₂, 1 ≤ x 1 := fun x hx ↦ by
    have h := hvalidV ![0, -1] (-1) (by
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num [dotProduct, Fin.sum_univ_two]) x hx
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      neg_mul, one_mul, zero_add] at h
    linarith
  have hcut_feas : IsNormCutFeasible Q₂ p₂ cut := by
    rw [isNormCutFeasible_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · change ((1 / Real.sqrt 2) • (![1, -1] : Fin 2 → ℝ)) ⬝ᵥ x ≤ 3 / Real.sqrt 2
      rw [smul_dotProduct, smul_eq_mul, one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hbase_valid x hx) hsq2_pos.le
    · change p₂ ((1 / Real.sqrt 2) • ![1, -1]) ≤ 1
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), hnorm_vec]
      norm_num [div_mul_cancel₀ _ hsq2_ne]
  have hsep_val : sepObj xCheck cut = Real.sqrt 2 := by
    rw [sepObj_apply]
    change ((1 / Real.sqrt 2) • (![1, -1] : Fin 2 → ℝ)) ⬝ᵥ ![5, 0] - 3 / Real.sqrt 2 = _
    rw [smul_dotProduct, smul_eq_mul,
      show (![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![5, 0] = 5 by norm_num [dotProduct, Fin.sum_univ_two]]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2_ne]; linarith
  have h41_mem : (![4, 1] : Fin 2 → ℝ) ∈ Q₂ := subset_convexHull ℝ V (by simp [V])
  have hdist_41 : coordDualNorm p₂ hp₂ ((![4, 1] : Fin 2 → ℝ) - xCheck) = Real.sqrt 2 := by
    rw [coordDualNorm_coordL2Seminorm,
      show (![4, 1] : Fin 2 → ℝ) - xCheck = ![-1, 1] by ext i; fin_cases i <;> norm_num [xCheck]]
    change p₂ ![-1, 1] = Real.sqrt 2
    rw [hnorm_vec]; norm_num
  have hopt : ∀ cut', IsNormCutFeasible Q₂ p₂ cut' → sepObj xCheck cut' ≤ sepObj xCheck cut :=
    fun cut' hcut' ↦ by rw [hsep_val, ← hdist_41]; exact normCut_weak_duality p₂ hp₂ h41_mem hcut'
  have hface_eq : {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} = {![4, 1]} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxQ, htight⟩ ↦ ?_, fun h ↦ by
      subst h; refine ⟨h41_mem, ?_⟩
      change ((1 / Real.sqrt 2) • (![1, -1] : Fin 2 → ℝ)) ⬝ᵥ ![4, 1] = 3 / Real.sqrt 2
      rw [smul_dotProduct, smul_eq_mul,
        show (![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![4, 1] = 3 by norm_num [dotProduct, Fin.sum_univ_two]]
      ring⟩
    change ((1 / Real.sqrt 2) • (![1, -1] : Fin 2 → ℝ)) ⬝ᵥ x = 3 / Real.sqrt 2 at htight
    rw [smul_dotProduct, smul_eq_mul, one_div, ← div_eq_inv_mul] at htight
    have hdiff : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ x = 3 := (div_left_inj₀ hsq2_ne).mp htight
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      neg_mul] at hdiff
    have h0 := hx0_le x hxQ; have h1 := hx1_ge x hxQ
    ext i; fin_cases i <;> simp <;> linarith
  have hnot_facet : ¬ Convex.IsFacet Q₂ {x ∈ Q₂ | cut.coeff ⬝ᵥ x = cut.rhs} := by
    rw [hface_eq, Convex.isFacet_iff]
    rintro ⟨-, -, -, hdim⟩
    have hdim0 := Convex.affineDim_singleton (![4, 1] : Fin 2 → ℝ)
    have htopQ : vectorSpan ℝ Q₂ = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv1 : (![4, 1] : Fin 2 → ℝ) - ![2, 1] ∈ vectorSpan ℝ Q₂ :=
        vsub_mem_vectorSpan ℝ h41_mem (subset_convexHull ℝ V (by simp [V]))
      have hv2 : (![4, 4] : Fin 2 → ℝ) - ![4, 1] ∈ vectorSpan ℝ Q₂ :=
        vsub_mem_vectorSpan ℝ (subset_convexHull ℝ V (by simp [V])) h41_mem
      have hv_eq : v = (v 0 / 2) • ((![4, 1] : Fin 2 → ℝ) - ![2, 1]) +
          (v 1 / 3) • ((![4, 4] : Fin 2 → ℝ) - ![4, 1]) := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)
    have hdimQ : Convex.affineDim Q₂ = 2 := by
      rw [Convex.affineDim_def, htopQ, finrank_top, Module.finrank_fin_fun]
    omega
  exact ⟨hcut_feas, hsep_val.symm ▸ hsq2_pos, hopt, hface_eq, hnot_facet⟩

end NormSeparation

end Papers.arxiv_2303_15573

end
end

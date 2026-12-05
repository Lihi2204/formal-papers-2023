module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06180.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variational Equivalence and Nonlinear Auxiliary Stability Transfer

Formalizes Section III-A (Proposition III.1 `\label{proposition1}` and the post-Proposition-1
reduced-system exponential decay property) together with the matrix-inverse derivative, canonical
implicit algebraic velocity, and nonlinear Lemma III.2 of Yin,
Jayawardhana, and Trenn (*Contraction analysis of time-varying DAE systems via auxiliary ODE
systems*, arXiv:2312.06180v1):

1. **Matrix inverse regularity, implicit algebraic velocity, and nonlinear Lemma III.2**:
`hasDerivAt_matrix_inv`,
   `continuousWithinAt_matrix_inv`, `TimeVaryingDAE.algVel`,
   `TimeVaryingDAE.hasDerivAt_alg_of_isSolution`, `TimeVaryingDAE.hasDerivAt_algVel_of_isSolution`,
   `isVariationalDAESolution_canon_alg`, and
   `TimeVaryingDAE.isVariationalUGES_of_auxiliaryODE_uges`.
2. **Contraction and variational UGES equivalence**:
   `TimeVaryingDAE.isVariationalSolutionAlong_of_flow_deriv`,
   `TimeVaryingDAE.isVariationalSolutionAlong_of_contDiff_flow`,
   `isVariationalDAESolution_eq_of_eq_init`, `TimeVaryingDAE.isVariationalUGES_of_isContracting`,
   `TimeVaryingDAE.norm_initial_algebraic_variation_le`,
   `TimeVaryingDAE.isContractingOn_of_isVariationalUGES`,
   `TimeVaryingDAE.isContracting_of_isVariationalUGES`,
   `TimeVaryingDAE.isContracting_iff_isVariationalUGES`, and
   `TimeVaryingDAE.reducedVariational_exp_decay_of_isVariationalUGES`.

All proofs rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06180.hasDerivAt_matrix_inv`,
  `Papers.arxiv_2312_06180.continuousWithinAt_matrix_inv`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.algVel`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.hasDerivAt_alg_of_isSolution`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.hasDerivAt_algVel_of_isSolution`,
  `Papers.arxiv_2312_06180.isVariationalDAESolution_canon_alg`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.isVariationalUGES_of_auxiliaryODE_uges`.
* `Papers.arxiv_2312_06180.TimeVaryingDAE.isVariationalSolutionAlong_of_flow_deriv`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.isVariationalSolutionAlong_of_contDiff_flow`,
  `Papers.arxiv_2312_06180.isVariationalDAESolution_eq_of_eq_init`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.isVariationalUGES_of_isContracting`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.norm_initial_algebraic_variation_le`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.isContractingOn_of_isVariationalUGES`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.isContracting_of_isVariationalUGES`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.isContracting_iff_isVariationalUGES`,
  `Papers.arxiv_2312_06180.TimeVaryingDAE.reducedVariational_exp_decay_of_isVariationalUGES`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Implicit algebraic derivative and Lemma III.2 (`\label{auxode}`, lines
    587–622) ↔ `hasDerivAt_matrix_inv`, `continuousWithinAt_matrix_inv`, `TimeVaryingDAE.algVel`,
    `TimeVaryingDAE.hasDerivAt_alg_of_isSolution`,
    `TimeVaryingDAE.hasDerivAt_algVel_of_isSolution`, `isVariationalDAESolution_canon_alg`,
    `TimeVaryingDAE.isVariationalUGES_of_auxiliaryODE_uges`.
  - Proposition III.1 (`\label{proposition1}`, lines 232–553; `\label{varitaj}`,
    `\label{pf13}`–`\label{pf16}`) ↔
    `TimeVaryingDAE.isVariationalSolutionAlong_of_flow_deriv`,
    `TimeVaryingDAE.isVariationalSolutionAlong_of_contDiff_flow`,
    `isVariationalDAESolution_eq_of_eq_init`, `TimeVaryingDAE.isVariationalUGES_of_isContracting`,
    `TimeVaryingDAE.norm_initial_algebraic_variation_le`,
    `TimeVaryingDAE.isContractingOn_of_isVariationalUGES`,
    `TimeVaryingDAE.isContracting_of_isVariationalUGES`,
    `TimeVaryingDAE.isContracting_iff_isVariationalUGES`.
  - Post-Proposition-1 reduced decay remark (`\label{eq:re}`, lines 557–558) ↔
    `TimeVaryingDAE.reducedVariational_exp_decay_of_isVariationalUGES`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2312_06180/Counterexamples.lean` for:
- Initial algebraic sensitivity bound $\|(\partial g / \partial z)^{-1}(\partial g / \partial w)\|_p
  \le K_0$ at $t_0$ in `UGES ⇒ Contracting` of Proposition III.1 (`\label{proposition1}`, lines
  232–234 and 468–552; counterexample `prop1CounterexampleDAE` when unbounded on $\mathbb{R}^n$),
  yielding prefactor $c(1 + K_0)$ in `isContracting_of_isVariationalUGES` and trajectory prefactor
  $c(1 + \|(\partial g / \partial z(t_0))^{-1}(\partial g / \partial w(t_0))\|_p)$ in
  `reducedVariational_exp_decay_of_isVariationalUGES` (lines 557–558).
- Exact total time derivatives `dE` and `dF` along base solutions in
  `TimeVaryingDAE.isVariationalUGES_of_auxiliaryODE_uges` (cf. line 596).
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Private calculus and linear-algebra helpers -/

private lemma hasFDerivAt_prod_state {n m k : Type*} [Finite n] [Finite m] [Finite k]
    {h : (n → ℝ) → (m → ℝ) → (k → ℝ)} {w₀ : n → ℝ} {z₀ : m → ℝ}
    (hjoint : DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2) (w₀, z₀)) :
    HasFDerivAt (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2)
      ((fderiv ℝ (fun w' ↦ h w' z₀) w₀).coprod (fderiv ℝ (fun z' ↦ h w₀ z') z₀)) (w₀, z₀) := by
  cases nonempty_fintype n; cases nonempty_fintype m; cases nonempty_fintype k
  have hj := hjoint.hasFDerivAt
  have h1 := hj.comp w₀ ((hasFDerivAt_id (𝕜 := ℝ) w₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) z₀ w₀))
  have h2 := hj.comp z₀ ((hasFDerivAt_const (𝕜 := ℝ) w₀ z₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) z₀))
  have hf1 : fderiv ℝ (fun w' ↦ h w' z₀) w₀ =
      (fderiv ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2) (w₀, z₀)).comp
        ((ContinuousLinearMap.id ℝ (n → ℝ)).prod 0) := h1.fderiv
  have hf2 : fderiv ℝ (fun z' ↦ h w₀ z') z₀ =
      (fderiv ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2) (w₀, z₀)).comp
        ((0 : (m → ℝ) →L[ℝ] (n → ℝ)).prod (ContinuousLinearMap.id ℝ (m → ℝ))) := h2.fderiv
  refine hj.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rcases p with ⟨u, v⟩
  rw [ContinuousLinearMap.coprod_apply, hf1, hf2]
  simp [← map_add]

private lemma hasDerivAt_comp_state {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Finite k]
    {h : (n → ℝ) → (m → ℝ) → (k → ℝ)} {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    {dw : n → ℝ} {dz : m → ℝ} {s : ℝ}
    (hw : HasDerivAt w dw s) (hz : HasDerivAt z dz s)
    (hjoint : DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2) (w s, z s)) :
    HasDerivAt (fun u ↦ h (w u) (z u))
      (LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h w' (z s)) (w s)).toLinearMap *ᵥ dw +
        LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h (w s) z') (z s)).toLinearMap *ᵥ dz) s := by
  cases nonempty_fintype k
  have hcomp := (hasFDerivAt_prod_state hjoint).comp_hasDerivAt s (hw.prodMk hz)
  exact hcomp.congr_deriv (by simp [ContinuousLinearMap.coprod_apply])

private lemma hasDerivAt_comp_time_state {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Finite k]
    {h : ℝ → (n → ℝ) → (m → ℝ) → (k → ℝ)} {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    {dw : n → ℝ} {dz : m → ℝ} {t : ℝ}
    (hw : HasDerivAt w dw t) (hz : HasDerivAt z dz t)
    (hjoint : DifferentiableAt ℝ
      (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ h q.1 q.2.1 q.2.2) (t, w t, z t)) :
    HasDerivAt (fun s ↦ h s (w s) (z s))
      (deriv (fun s ↦ h s (w t) (z t)) t +
        (LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h t w' (z t)) (w t)).toLinearMap *ᵥ dw +
          LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h t (w t) z') (z t)).toLinearMap *ᵥ dz)) t := by
  cases nonempty_fintype k
  let in1 : ℝ →L[ℝ] ℝ × (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inl ℝ ℝ ((n → ℝ) × (m → ℝ))
  let in2 : (n → ℝ) × (m → ℝ) →L[ℝ] ℝ × (n → ℝ) × (m → ℝ) :=
    ContinuousLinearMap.inr ℝ ℝ ((n → ℝ) × (m → ℝ))
  let df := fderiv ℝ (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ h q.1 q.2.1 q.2.2) (t, w t, z t)
  have hj : HasFDerivAt (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ h q.1 q.2.1 q.2.2) df (t, w t, z t) :=
    hjoint.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ h s (w t) (z t)) (df (in1 1)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, (w t, z t))) (in1 1) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (w t, z t))).congr_deriv (by ext <;> simp [in1])
    exact HasFDerivAt.comp_hasDerivAt t hj hp
  have hst_joint : DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ h t p.1 p.2) (w t, z t) :=
    hjoint.comp (w t, z t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have h2 : HasFDerivAt (fun p : (n → ℝ) × (m → ℝ) ↦ h t p.1 p.2) (df.comp in2) (w t, z t) :=
    (hj.comp (w t, z t)
      ((hasFDerivAt_const (𝕜 := ℝ) t (w t, z t)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (w t, z t)))).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [in2])
  have hcomp := HasFDerivAt.comp_hasDerivAt t hj ((hasDerivAt_id t).prodMk (hw.prodMk hz))
  refine hcomp.congr_deriv ?_
  have hsplit : (1, (dw, dz)) = in1 1 + in2 (dw, dz) := by ext <;> simp [in1, in2]
  rw [hsplit, map_add, h1.deriv]
  have h2_eq : df (in2 (dw, dz)) =
      LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h t w' (z t)) (w t)).toLinearMap *ᵥ dw +
        LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h t (w t) z') (z t)).toLinearMap *ᵥ dz := by
    have h2' := (hasFDerivAt_prod_state hst_joint).unique h2
    have happ := congrArg (fun L : (n → ℝ) × (m → ℝ) →L[ℝ] (k → ℝ) ↦ L (dw, dz)) h2'
    simpa [ContinuousLinearMap.coprod_apply] using happ.symm
  rw [h2_eq]

private lemma hasDerivAt_linear_ext_left {k : Type*} [NormedAddCommGroup k] [NormedSpace ℝ k]
    {ξ : ℝ → k} {t₀ : ℝ} {d₀ : k} (hright : HasDerivWithinAt ξ d₀ (Ici t₀) t₀) :
    HasDerivAt (fun t ↦ if t₀ ≤ t then ξ t else ξ t₀ + (t - t₀) • d₀) d₀ t₀ := by
  let ξ_ext : ℝ → k := fun t ↦ if t₀ ≤ t then ξ t else ξ t₀ + (t - t₀) • d₀
  have h_r : HasDerivWithinAt ξ_ext d₀ (Ici t₀) t₀ :=
    hright.congr (fun t (ht : t₀ ≤ t) ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)
      (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
  have h_l : HasDerivWithinAt ξ_ext d₀ (Iic t₀) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ξ t₀ + (t - t₀) • d₀) d₀ t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const d₀).const_add (ξ t₀)
    refine hlin.hasDerivWithinAt.congr (fun t (ht : t ≤ t₀) ↦ ?_) (by simp [ξ_ext])
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [ξ_ext]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
  have hu := h_r.union h_l
  rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hu

private lemma continuousOn_matrix_mulVec {α k l : Type*} [TopologicalSpace α] [Fintype l]
    {S : Set α} {M : α → Matrix k l ℝ} {v : α → l → ℝ}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) :
    ContinuousOn (fun t ↦ M t *ᵥ v t) S := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul ((continuousOn_pi.mp hv) j)

private lemma continuousOn_matrix_mul {α k l r : Type*} [TopologicalSpace α] [Fintype l]
    {S : Set α} {M : α → Matrix k l ℝ} {N : α → Matrix l r ℝ}
    (hM : ContinuousOn M S) (hN : ContinuousOn N S) :
    ContinuousOn (fun t ↦ M t * N t) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum Finset.univ fun u _ ↦
    ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) u).mul
      ((continuousOn_pi.mp ((continuousOn_pi.mp hN) u)) j)

private lemma hasDerivAt_matrix_mul {k l r : Type*} [Fintype l] [Finite r]
    {M : ℝ → Matrix k l ℝ} {dM : Matrix k l ℝ}
    {N : ℝ → Matrix l r ℝ} {dN : Matrix l r ℝ} {t : ℝ}
    (hM : HasDerivAt M dM t) (hN : HasDerivAt N dN t) :
    HasDerivAt (fun s ↦ M s * N s) (dM * N t + M t * dN) t := by
  cases nonempty_fintype r
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hM_ij := (hasDerivAt_pi).mp ((hasDerivAt_pi).mp hM i)
  have hN_j := fun u ↦ (hasDerivAt_pi).mp ((hasDerivAt_pi).mp hN u) j
  have hsum : HasDerivAt (fun s ↦ ∑ u : l, M s i u * N s u j)
      (∑ u : l, (dM i u * N t u j + M t i u * dN u j)) t :=
    HasDerivAt.fun_sum fun u _ ↦ (hM_ij u).mul (hN_j u)
  exact hsum.congr_deriv (by simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])

private lemma hasDerivAt_matrix_mulVec' {k l : Type*} [Fintype l]
    {M : ℝ → Matrix k l ℝ} {dM : Matrix k l ℝ} {v : ℝ → l → ℝ} {dv : l → ℝ} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (dM *ᵥ v t + M t *ᵥ dv) t := by
  rw [hasDerivAt_pi] at hv ⊢
  intro i
  have hM_row := (hasDerivAt_pi).mp ((hasDerivAt_pi).mp hM i)
  have hsum : HasDerivAt (fun s ↦ ∑ j : l, M s i j * v s j)
      (∑ j : l, (dM i j * v t j + M t i j * dv j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hM_row j).mul (hv j)
  exact hsum.congr_deriv (by simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib])

private lemma continuousOn_fderiv_partial_left {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] {h : ℝ → (n → ℝ) → (m → ℝ) → (k → ℝ)}
    {S : Set (ℝ × (n → ℝ) × (m → ℝ))} (hS : IsOpen S)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ h q.1 q.2.1 q.2.2) S) :
    ContinuousOn (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
      LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h q.1 w' q.2.2) q.2.1).toLinearMap) S := by
  have hdf := hh.continuousOn_fderiv_of_isOpen hS le_rfl
  let inW : (n → ℝ) →L[ℝ] ℝ × (n → ℝ) × (m → ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ((n → ℝ) × (m → ℝ))).comp
      (ContinuousLinearMap.inl ℝ (n → ℝ) (m → ℝ))
  have heq : EqOn (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
      fderiv ℝ (fun w' ↦ h q.1 w' q.2.2) q.2.1)
      (fun q ↦
        (fderiv ℝ (fun r : ℝ × (n → ℝ) × (m → ℝ) ↦ h r.1 r.2.1 r.2.2) q).comp inW) S := by
    intro q hq
    have hq_diff := (hh.differentiableOn one_ne_zero q hq).differentiableAt (hS.mem_nhds hq)
    have hcomp := hq_diff.hasFDerivAt.comp q.2.1
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.1).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) q.2.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2.2 q.2.1)))
    exact hcomp.fderiv.trans (by ext v; simp [inW])
  have hcomp_cont := ((ContinuousLinearMap.compL ℝ (n → ℝ)
    (ℝ × (n → ℝ) × (m → ℝ)) (k → ℝ)).flip inW).continuous.comp_continuousOn hdf
  let toMat : ((n → ℝ) →L[ℝ] (k → ℝ)) →ₗ[ℝ] Matrix k n ℝ :=
    LinearMap.toMatrix'.comp (ContinuousLinearMap.coeLM ℝ)
  exact (LinearMap.continuous_of_finiteDimensional toMat).comp_continuousOn (hcomp_cont.congr heq)

private lemma continuousOn_fderiv_partial_right {n m k : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype k] {h : ℝ → (n → ℝ) → (m → ℝ) → (k → ℝ)}
    {S : Set (ℝ × (n → ℝ) × (m → ℝ))} (hS : IsOpen S)
    (hh : ContDiffOn ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ h q.1 q.2.1 q.2.2) S) :
    ContinuousOn (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
      LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h q.1 q.2.1 z') q.2.2).toLinearMap) S := by
  have hdf := hh.continuousOn_fderiv_of_isOpen hS le_rfl
  let inZ : (m → ℝ) →L[ℝ] ℝ × (n → ℝ) × (m → ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ((n → ℝ) × (m → ℝ))).comp
      (ContinuousLinearMap.inr ℝ (n → ℝ) (m → ℝ))
  have heq : EqOn (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
      fderiv ℝ (fun z' ↦ h q.1 q.2.1 z') q.2.2)
      (fun q ↦
        (fderiv ℝ (fun r : ℝ × (n → ℝ) × (m → ℝ) ↦ h r.1 r.2.1 r.2.2) q).comp inZ) S := by
    intro q hq
    have hq_diff := (hh.differentiableOn one_ne_zero q hq).differentiableAt (hS.mem_nhds hq)
    have hcomp := hq_diff.hasFDerivAt.comp q.2.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2.2)))
    exact hcomp.fderiv.trans (by ext v; simp [inZ])
  have hcomp_cont := ((ContinuousLinearMap.compL ℝ (m → ℝ)
    (ℝ × (n → ℝ) × (m → ℝ)) (k → ℝ)).flip inZ).continuous.comp_continuousOn hdf
  let toMat : ((m → ℝ) →L[ℝ] (k → ℝ)) →ₗ[ℝ] Matrix k m ℝ :=
    LinearMap.toMatrix'.comp (ContinuousLinearMap.coeLM ℝ)
  exact (LinearMap.continuous_of_finiteDimensional toMat).comp_continuousOn (hcomp_cont.congr heq)

private lemma differentiableAt_flow_space {n k : Type*} [Fintype n] [Fintype k]
    {U : Set (n → ℝ)} (hU : IsOpen U) {φ : ℝ → (n → ℝ) → (k → ℝ)}
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ U))
    {t : ℝ} {w : n → ℝ} (hw : w ∈ U) :
    DifferentiableAt ℝ (φ t) w := by
  have hpt : (t, w) ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hw⟩
  have hd := (hφ_smooth.differentiableOn one_ne_zero (t, w) hpt).differentiableAt
    ((isOpen_univ.prod hU).mem_nhds hpt)
  exact hd.comp (g := Function.uncurry φ) (f := fun w' : n → ℝ ↦ (t, w')) w
    ((differentiableAt_const t).prodMk differentiableAt_id)

private lemma hasDerivAt_flow_line {n k : Type*} [Fintype n] [Fintype k]
    {U : Set (n → ℝ)} (hU : IsOpen U) {φ : ℝ → (n → ℝ) → (k → ℝ)}
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ U))
    {t : ℝ} {w d : n → ℝ} (hw : w ∈ U) :
    HasDerivAt (fun s : ℝ ↦ φ t (w + s • d)) (fderiv ℝ (φ t) w d) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • d) d 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w).congr_deriv (by simp)
  have h0 : w + (0 : ℝ) • d = w := by simp
  have hd : HasFDerivAt (φ t) (fderiv ℝ (φ t) w) (w + (0 : ℝ) • d) := by
    rw [h0]; exact (differentiableAt_flow_space hU hφ_smooth hw).hasFDerivAt
  exact hd.comp_hasDerivAt 0 hline

/-! ### 1. Matrix Inverse Derivative and Nonlinear Lemma III.2 -/

section MatrixInvAndLemma1
variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- **Derivative of a nonsingular matrix inverse**: if $F : \mathbb{R} \to \mathbb{R}^{m \times m}$
is differentiable at $t$ with derivative $\dot{F}(t)$ and $\det F(t)$ is invertible, then
$s \mapsto F(s)^{-1}$ is differentiable at $t$ with derivative
$-F(t)^{-1}\dot{F}(t)F(t)^{-1}$. -/
theorem hasDerivAt_matrix_inv {F : ℝ → Matrix m m ℝ} {dF : Matrix m m ℝ} {t : ℝ}
    (hF : HasDerivAt F dF t) (hunit : IsUnit (F t).det) :
    HasDerivAt (fun s ↦ (F s)⁻¹) (-(F t)⁻¹ * dF * (F t)⁻¹) t := by
  have hentry_diff : ∀ i j : m, DifferentiableAt ℝ (fun s ↦ F s i j) t := fun i j ↦
    (((hasDerivAt_pi).mp ((hasDerivAt_pi).mp hF i)) j).differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (F s).det) t := by
    have heq : (fun s ↦ (F s).det) =
        fun s ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℝ) * ∏ i : m, F s (σ i) i := by
      ext s; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      ((HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦
        (hentry_diff (σ i) i).hasFDerivAt).differentiableAt).const_mul _
  have hdet_ne : (F t).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have hdet_ev_ne : ∀ᶠ s in 𝓝 t, (F s).det ≠ 0 := hdet_diff.continuousAt.eventually_ne hdet_ne
  have hadj_diff : ∀ i j : m, DifferentiableAt ℝ (fun s ↦ (F s).adjugate i j) t := by
    intro i j
    have heq : (fun s ↦ (F s).adjugate i j) =
        fun s ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℝ) *
          ∏ k : m, if σ k = j then (Pi.single i (1 : ℝ) : m → ℝ) k else F s (σ k) k := by
      ext s; rw [Matrix.adjugate_apply, Matrix.det_apply]
      simp [Units.smul_def, zsmul_eq_mul, Matrix.updateRow_apply]
    have hfac : ∀ σ : Equiv.Perm m, ∀ k : m, DifferentiableAt ℝ
        (fun s ↦ if σ k = j then (Pi.single i (1 : ℝ) : m → ℝ) k else F s (σ k) k) t :=
      fun σ k ↦ by
        by_cases hσ : σ k = j <;> simp only [hσ, ↓reduceIte]
        · exact differentiableAt_const _
        · exact hentry_diff (σ k) k
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      ((HasFDerivAt.finsetProd (u := Finset.univ) fun k _ ↦
        (hfac σ k).hasFDerivAt).differentiableAt).const_mul _
  have hinv_entry : ∀ i j : m, DifferentiableAt ℝ (fun s ↦ (F s)⁻¹ i j) t := by
    intro i j
    have heq : (fun s ↦ (F s)⁻¹ i j) = fun s ↦ ((F s).det)⁻¹ * (F s).adjugate i j := by
      ext s; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [heq]
    exact (hdet_diff.inv hdet_ne).mul (hadj_diff i j)
  let D : Matrix m m ℝ := fun i j ↦ deriv (fun s ↦ (F s)⁻¹ i j) t
  have hinv_deriv : HasDerivAt (fun s ↦ (F s)⁻¹) D t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ (hinv_entry i j).hasDerivAt
  have hprod_ev : (fun s ↦ F s * (F s)⁻¹) =ᶠ[𝓝 t] (fun _ ↦ 1) := by
    filter_upwards [hdet_ev_ne] with s hs
    exact Matrix.mul_nonsing_inv (F s) (isUnit_iff_ne_zero.mpr hs)
  have hprod_deriv : HasDerivAt (fun s ↦ F s * (F s)⁻¹) (dF * (F t)⁻¹ + F t * D) t :=
    hasDerivAt_matrix_mul hF hinv_deriv
  have hzero : dF * (F t)⁻¹ + F t * D = 0 := by
    ext i j
    have hij_deriv : HasDerivAt (fun s ↦ (F s * (F s)⁻¹) i j)
        ((dF * (F t)⁻¹ + F t * D) i j) t :=
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hprod_deriv i)) j
    have hij_ev : (fun s ↦ (F s * (F s)⁻¹) i j) =ᶠ[𝓝 t] fun _ ↦ (1 : Matrix m m ℝ) i j :=
      hprod_ev.mono fun s hs ↦ congrFun (congrFun hs i) j
    exact (hij_deriv.congr_of_eventuallyEq hij_ev.symm).unique (hasDerivAt_const t _)
  have hF_deriv : F t * D = -(dF * (F t)⁻¹) := eq_neg_of_add_eq_zero_right hzero
  have hderiv_eq : D = -(F t)⁻¹ * dF * (F t)⁻¹ := by
    have hmul := congrArg ((F t)⁻¹ * ·) hF_deriv
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul,
      Matrix.mul_neg, ← Matrix.neg_mul, ← Matrix.mul_assoc] at hmul
    exact hmul
  exact hderiv_eq ▸ hinv_deriv

/-- **Within-set continuity of a nonsingular matrix inverse**: if
$F : \mathbb{R} \to \mathbb{R}^{m \times m}$ is continuous within $S$ at $t$ and $\det F(t)$ is
invertible, then $s \mapsto F(s)^{-1}$ is continuous within $S$ at $t$. -/
theorem continuousWithinAt_matrix_inv {F : ℝ → Matrix m m ℝ} {S : Set ℝ} {t : ℝ}
    (hF : ContinuousWithinAt F S t) (hunit : IsUnit (F t).det) :
    ContinuousWithinAt (fun s ↦ (F s)⁻¹) S t := by
  have hentry_cont : ∀ i j : m, ContinuousWithinAt (fun s ↦ F s i j) S t := fun i j ↦
    ((continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hF i)) j)
  have hdet_cont : ContinuousWithinAt (fun s ↦ (F s).det) S t := by
    have heq : (fun s ↦ (F s).det) =
        fun s ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℝ) * ∏ i : m, F s (σ i) i := by
      ext s; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact tendsto_finsetSum Finset.univ fun σ _ ↦
      continuousWithinAt_const.mul
        (tendsto_finsetProd Finset.univ fun i _ ↦ hentry_cont (σ i) i)
  have hdet_ne : (F t).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have hadj_cont : ∀ i j : m, ContinuousWithinAt (fun s ↦ (F s).adjugate i j) S t := by
    intro i j
    have heq : (fun s ↦ (F s).adjugate i j) =
        fun s ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℝ) *
          ∏ k : m, if σ k = j then (Pi.single i (1 : ℝ) : m → ℝ) k else F s (σ k) k := by
      ext s; rw [Matrix.adjugate_apply, Matrix.det_apply]
      simp [Units.smul_def, zsmul_eq_mul, Matrix.updateRow_apply]
    rw [heq]
    refine tendsto_finsetSum Finset.univ fun σ _ ↦
      continuousWithinAt_const.mul (tendsto_finsetProd Finset.univ fun k _ ↦ ?_)
    by_cases hσ : σ k = j <;> simp only [hσ, ↓reduceIte]
    · exact continuousWithinAt_const
    · exact hentry_cont (σ k) k
  refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
  have heq : (fun s ↦ (F s)⁻¹ i j) = fun s ↦ ((F s).det)⁻¹ * (F s).adjugate i j := by
    ext s; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [heq]
  exact (hdet_cont.inv₀ hdet_ne).mul (hadj_cont i j)

/-- Canonical implicit algebraic velocity
$-\left(\frac{\partial g}{\partial z}(t, w, z)\right)^{-1}
\left(\frac{\partial g}{\partial t}(t, w, z) +
\frac{\partial g}{\partial w}(t, w, z) f(t, w, z)\right)$
determined by differentiating $g(t, w(t), z(t)) = 0$ along an index-1 DAE trajectory. -/
noncomputable def TimeVaryingDAE.algVel [Fintype n] [DecidableEq n]
    (sys : TimeVaryingDAE n m) (t : ℝ) (w : n → ℝ) (z : m → ℝ) : m → ℝ :=
  -(sys.jacGz t w z)⁻¹ *ᵥ (sys.jacGt t w z + sys.jacGw t w z *ᵥ sys.f t w z)

/-- Definitional unfolding of `TimeVaryingDAE.algVel`. -/
theorem TimeVaryingDAE.algVel_def [Fintype n] [DecidableEq n]
    (sys : TimeVaryingDAE n m) :
    sys.algVel = fun t w z ↦
      -(sys.jacGz t w z)⁻¹ *ᵥ (sys.jacGt t w z + sys.jacGw t w z *ᵥ sys.f t w z) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.algVel_apply [Fintype n] [DecidableEq n]
    (sys : TimeVaryingDAE n m) (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.algVel t w z =
      -(sys.jacGz t w z)⁻¹ *ᵥ (sys.jacGt t w z + sys.jacGw t w z *ᵥ sys.f t w z) := by rfl

/-- **Implicit algebraic state derivative along a differentiable index-1 DAE solution**:
differentiating $g(t, w(t), z(t)) = 0$ along a solution $(w, z)$ yields
$\dot{z}(t) = -\left(\frac{\partial g}{\partial z}\right)^{-1}\left(\frac{\partial g}{\partial t} +
\frac{\partial g}{\partial w} f(t, w(t), z(t))\right)$. -/
theorem TimeVaryingDAE.hasDerivAt_alg_of_isSolution [Fintype n] [DecidableEq n]
    (sys : TimeVaryingDAE n m) {t₀ t : ℝ} {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (ht : t ≥ t₀) (hsol : sys.IsSolution t₀ w z)
    (hz_diff : DifferentiableAt ℝ z t)
    (hg_joint : DifferentiableAt ℝ
      (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2) (t, w t, z t))
    (hunit : IsUnit (sys.jacGz t (w t) (z t)).det) :
    HasDerivAt z
      (-(sys.jacGz t (w t) (z t))⁻¹ *ᵥ
        (sys.jacGt t (w t) (z t) + sys.jacGw t (w t) (z t) *ᵥ sys.f t (w t) (z t))) t := by
  have hsol_m := (TimeVaryingDAE.isSolution_iff sys t₀ w z).mp hsol
  have hcomp : HasDerivAt (fun s ↦ sys.g s (w s) (z s))
      (sys.jacGt t (w t) (z t) +
        (sys.jacGw t (w t) (z t) *ᵥ sys.f t (w t) (z t) +
          sys.jacGz t (w t) (z t) *ᵥ deriv z t)) t := by
    rw [TimeVaryingDAE.jacGt_def, TimeVaryingDAE.jacGw_def, TimeVaryingDAE.jacGz_def]
    exact hasDerivAt_comp_time_state (hsol_m t ht).1 hz_diff.hasDerivAt hg_joint
  have hzero_within : HasDerivWithinAt (fun s ↦ sys.g s (w s) (z s)) 0 (Ici t) t := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (0 : m → ℝ)) 0 (Ici t) t :=
      hasDerivWithinAt_const t (Ici t) (0 : m → ℝ)
    exact hconst.congr (fun s (hs : s ≥ t) ↦ (hsol_m s (ht.trans hs)).2) (hsol_m t ht).2
  have heq_zero : sys.jacGt t (w t) (z t) +
      (sys.jacGw t (w t) (z t) *ᵥ sys.f t (w t) (z t) +
        sys.jacGz t (w t) (z t) *ᵥ deriv z t) = 0 :=
    (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (hzero_within.derivWithin (uniqueDiffWithinAt_Ici t))
  have hGz_dz : sys.jacGz t (w t) (z t) *ᵥ deriv z t =
      -(sys.jacGt t (w t) (z t) + sys.jacGw t (w t) (z t) *ᵥ sys.f t (w t) (z t)) := by
    ext i
    have hi := congrFun heq_zero i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hdz_eq : deriv z t = -(sys.jacGz t (w t) (z t))⁻¹ *ᵥ
      (sys.jacGt t (w t) (z t) + sys.jacGw t (w t) (z t) *ᵥ sys.f t (w t) (z t)) := by
    have hmul := congrArg ((sys.jacGz t (w t) (z t))⁻¹ *ᵥ ·) hGz_dz
    rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, mulVec_neg, ← neg_mulVec] at hmul
    exact hmul
  exact hdz_eq ▸ hz_diff.hasDerivAt

/-- **Implicit algebraic velocity derivative along a differentiable index-1 DAE solution**:
differentiating $g(t, w(t), z(t)) = 0$ along $(w, z)$ gives $\dot{z}(t) = \mathrm{algVel}(t, w(t),
z(t))$. -/
theorem TimeVaryingDAE.hasDerivAt_algVel_of_isSolution [Fintype n] [DecidableEq n]
    (sys : TimeVaryingDAE n m) {t₀ t : ℝ} {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (ht : t ≥ t₀) (hsol : sys.IsSolution t₀ w z)
    (hz_diff : DifferentiableAt ℝ z t)
    (hg_joint : DifferentiableAt ℝ
      (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2) (t, w t, z t))
    (hunit : IsUnit (sys.jacGz t (w t) (z t)).det) :
    HasDerivAt z (sys.algVel t (w t) (z t)) t := by
  rw [TimeVaryingDAE.algVel_apply]
  exact sys.hasDerivAt_alg_of_isSolution ht hsol hz_diff hg_joint hunit

/-- **Automatic differentiability of the canonical algebraic variation**: along any variational DAE
solution $(\xi, \nu)$ on $[t_0, \infty)$ with differentiable invertible $F(t)$ and differentiable
$E(t)$, the canonical algebraic trajectory $\nu_{\mathrm{canon}}(t) = -F(t)^{-1} E(t) \xi(t)$
agrees with $\nu(t)$ on $[t_0, \infty)$, is differentiable at every $t \ge t_0$, and solves the
auxiliary ODE for every $\gamma \in \mathbb{R}$. -/
theorem isVariationalDAESolution_canon_alg [Fintype n]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hEF : ∀ t ≥ t₀, IsUnit (F t).det ∧ HasDerivAt E (dE t) t ∧ HasDerivAt F (dF t) t)
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν) :
    let ν_canon : ℝ → m → ℝ := fun s ↦ -(F s)⁻¹ *ᵥ (E s *ᵥ ξ s)
    (∀ t ≥ t₀, ν_canon t = ν t) ∧
    (∀ t ≥ t₀, DifferentiableAt ℝ ν_canon t) ∧
    ∀ γ : ℝ, IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν_canon := by
  intro ν_canon
  have hF_unit : ∀ t ≥ t₀, IsUnit (F t).det := fun t ht ↦ (hEF t ht).1
  have hν_eq : ∀ t ≥ t₀, ν_canon t = ν t := fun t ht ↦
    (algebraic_eq_of_isVariationalDAESolution hsol hF_unit t ht).symm
  have hν_diff : ∀ t ≥ t₀, DifferentiableAt ℝ ν_canon t := by
    intro t ht
    obtain ⟨hFt, hdEt, hdFt⟩ := hEF t ht
    have hξt := ((isVariationalDAESolution_iff A B E F t₀ ξ ν).mp hsol t ht).1
    have hprod := hasDerivAt_matrix_mulVec' (hasDerivAt_matrix_inv hdFt hFt)
      (hasDerivAt_matrix_mulVec' hdEt hξt)
    have hneg : (fun s ↦ -(F s)⁻¹ *ᵥ (E s *ᵥ ξ s)) = fun s ↦ -((F s)⁻¹ *ᵥ (E s *ᵥ ξ s)) := by
      ext s
      rw [neg_mulVec]
    rw [show ν_canon = fun s ↦ -(F s)⁻¹ *ᵥ (E s *ᵥ ξ s) from rfl, hneg]
    exact hprod.neg.differentiableAt
  have hsol_canon : IsVariationalDAESolution A B E F t₀ ξ ν_canon := by
    rw [isVariationalDAESolution_iff] at hsol ⊢
    intro t ht
    simpa [hν_eq t ht] using hsol t ht
  exact ⟨hν_eq, hν_diff, fun γ ↦
    isAuxiliaryODESolution_of_isVariationalDAESolution hEF hsol_canon hν_diff γ⟩

/-- **Uniform global exponential stability of the variational DAE from the auxiliary ODE**: if
there exists $\gamma \ge 0$ such that along every solution $(w, z)$ of `sys` on $[t_0, \infty)$
the auxiliary ODE system is uniformly exponentially stable with constants $(c, \alpha)$, then
`sys.IsVariationalUGES p t₀` holds with the same constants $(c, \alpha)$ without requiring any
prior differentiability hypothesis on the algebraic variation $\nu$. -/
theorem TimeVaryingDAE.isVariationalUGES_of_auxiliaryODE_uges [Fintype n] [DecidableEq n]
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) {t₀ : ℝ}
    {dE : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m n ℝ}
    {dF : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m m ℝ}
    (hEF : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      IsUnit (sys.jacGz t (w t) (z t)).det ∧
      HasDerivAt (fun s ↦ sys.jacGw s (w s) (z s)) (dE w z t) t ∧
      HasDerivAt (fun s ↦ sys.jacGz s (w s) (z s)) (dF w z t) t)
    (haux : ∃ γ ≥ 0, ∃ c > 0, ∃ α > 0, ∀ w z, sys.IsSolution t₀ w z →
      ∀ ξ_γ ν_γ,
        IsAuxiliaryODESolution
          (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
          (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s))
          (dE w z) (dF w z) γ t₀ ξ_γ ν_γ →
        ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (ξ_γ t) (ν_γ t))‖ ≤
            c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ_γ t₀) (ν_γ t₀))‖) :
    sys.IsVariationalUGES p t₀ := by
  obtain ⟨γ, _, c, hc, α, hα, haux_bd⟩ := haux
  rw [TimeVaryingDAE.isVariationalUGES_iff]
  refine ⟨c, hc, α, hα, fun w z hwz ξ ν hξν t ht ↦ ?_⟩
  rw [TimeVaryingDAE.isVariationalSolutionAlong_iff] at hξν
  obtain ⟨hν_eq, _, haux_sol⟩ := isVariationalDAESolution_canon_alg (hEF w z hwz) hξν
  have hbd := haux_bd w z hwz ξ _ (haux_sol γ) t ht
  simpa [hν_eq t ht, hν_eq t₀ le_rfl] using hbd

end MatrixInvAndLemma1

/-! ### 2. Contraction and Variational UGES Equivalence -/

private lemma continuousOn_reducedVariationalMatrix {n m : Type*} [Fintype m] [DecidableEq m]
    {S : Set ℝ} {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hE : ContinuousOn E S) (hF : ContinuousOn F S)
    (hunit : ∀ r ∈ S, IsUnit (F r).det) :
    ContinuousOn (reducedVariationalMatrix A B E F) S := by
  rw [reducedVariationalMatrix_def]
  have hFinv : ContinuousOn (fun r ↦ (F r)⁻¹) S :=
    fun r hr ↦ continuousWithinAt_matrix_inv (hF r hr) (hunit r hr)
  exact hA.sub (continuousOn_matrix_mul (continuousOn_matrix_mul hB hFinv) hE)

/-- **Uniqueness of linear variational DAE solutions from initial differential state**:
if $F(t)$ is nonsingular and $A_{\mathrm{red}}(t)$ is continuous on $[t_0, \infty)$, then any two
variational DAE solutions $(\xi_1, \nu_1)$ and $(\xi_2, \nu_2)$ with $\xi_1(t_0) = \xi_2(t_0)$
coincide for all $t \ge t_0$. -/
theorem isVariationalDAESolution_eq_of_eq_init {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {t₀ : ℝ} {ξ₁ ξ₂ : ℝ → n → ℝ} {ν₁ ν₂ : ℝ → m → ℝ}
    (hsol₁ : IsVariationalDAESolution A B E F t₀ ξ₁ ν₁)
    (hsol₂ : IsVariationalDAESolution A B E F t₀ ξ₂ ν₂)
    (hF : ∀ t ≥ t₀, IsUnit (F t).det)
    (hAred_cont : ContinuousOn (reducedVariationalMatrix A B E F) (Ici t₀))
    (hinit : ξ₁ t₀ = ξ₂ t₀) :
    ∀ t ≥ t₀, ξ₁ t = ξ₂ t ∧ ν₁ t = ν₂ t := by
  classical
  let A_clm : ℝ → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    fun s ↦ Matrix.toLpCLM 2 (reducedVariationalMatrix A B E F s)
  let δ : ℝ → EuclideanSpace ℝ n := fun s ↦ WithLp.toLp 2 (ξ₁ s - ξ₂ s)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm
  have hδ_deriv : ∀ s ≥ t₀, HasDerivAt δ (A_clm s (δ s)) s := fun s hs ↦ by
    have hd1 := hasDerivAt_reducedVariational_of_isVariationalDAESolution hsol₁ hF s hs
    have hd2 := hasDerivAt_reducedVariational_of_isVariationalDAESolution hsol₂ hF s hs
    have hsub : HasDerivAt (fun r ↦ ξ₁ r - ξ₂ r)
        (reducedVariationalMatrix A B E F s *ᵥ (ξ₁ s - ξ₂ s)) s :=
      (hd1.sub hd2).congr_deriv (by rw [mulVec_sub])
    exact (e.hasFDerivAt.comp_hasDerivAt s hsub).congr_deriv
      (Matrix.toLpCLM_apply 2 (reducedVariationalMatrix A B E F s) (δ s)).symm
  have hξ_eq : ∀ t ≥ t₀, ξ₁ t = ξ₂ t := by
    intro t ht
    have hA_icc : ContinuousOn A_clm (Icc t₀ t) :=
      (Matrix.continuous_toLpCLM 2).comp_continuousOn (hAred_cont.mono Icc_subset_Ici_self)
    have hA_cont : ContinuousOn A_clm (uIcc t₀ t) := by rwa [uIcc_of_le ht]
    have hA_meas : AEStronglyMeasurable A_clm (volume.restrict (uIcc t₀ t)) :=
      hA_cont.aestronglyMeasurable measurableSet_uIcc
    have hA_norm : IntegrableOn (fun s ↦ ‖A_clm s‖) (uIcc t₀ t) :=
      (continuous_norm.comp_continuousOn hA_cont).integrableOn_compact isCompact_uIcc
    have hδ_cont : ContinuousOn δ (Icc t₀ t) := fun s hs ↦
      (hδ_deriv s hs.1).continuousAt.continuousWithinAt
    have hδ'_cont : ContinuousOn (fun s ↦ A_clm s (δ s)) (Icc t₀ t) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA_icc.prodMk hδ_cont)
    have hδ_ac : AbsolutelyContinuousOnInterval δ t₀ t :=
      ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        (s := ∅) (by simpa only [uIcc_of_le ht] using hδ_cont) countable_empty
        (fun s hs ↦ hδ_deriv s ((min_eq_left ht ▸ hs.1.1).le))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
          (hδ'_cont.integrableOn_compact isCompact_Icc))
    have hδ_ae : ∀ᵐ s ∂volume.restrict (uIcc t₀ t), HasDerivAt δ (A_clm s (δ s)) s := by
      rw [uIcc_of_le ht]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hδ_deriv s hs.1
    have hprop := ODE.eq_l1LinearPropagator_apply_of_ae_hasDerivAt hA_meas hA_norm hδ_ac hδ_ae
    have hδ0 : δ t₀ = 0 := by ext i; simp [δ, hinit]
    rw [hδ0, map_zero] at hprop
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hprop
    simpa [δ] using sub_eq_zero.mp hi
  intro t ht
  refine ⟨hξ_eq t ht, ?_⟩
  rw [algebraic_eq_of_isVariationalDAESolution hsol₁ hF t ht,
    algebraic_eq_of_isVariationalDAESolution hsol₂ hF t ht, hξ_eq t ht]

section Proposition1
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Flow-derivative variational lemma**: given a $C^1$ parameter family
$(W(s, \cdot), Z(s, \cdot))$ ($s \in B(0, r)$) of solutions to `sys` on $[t_0, \infty)$, the
parameter derivatives $\xi(t) = \partial_s W(0, t)$ and $\nu(t) = \partial_s Z(0, t)$ form a
variational DAE solution along $(W(0, \cdot), Z(0, \cdot))$ on $[t_0, \infty)$. -/
theorem TimeVaryingDAE.isVariationalSolutionAlong_of_flow_deriv
    (sys : TimeVaryingDAE n m) {t₀ r : ℝ} (hr : 0 < r)
    {W : ℝ → ℝ → n → ℝ} {Z : ℝ → ℝ → m → ℝ}
    (hsol : ∀ s ∈ Metric.ball (0 : ℝ) r, sys.IsSolution t₀ (W s) (Z s))
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Metric.ball 0 r ×ˢ Ici t₀))
    (hZ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Z p.1 p.2) (Metric.ball 0 r ×ˢ Ici t₀))
    (hW_s_diff : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ t ≥ t₀, DifferentiableAt ℝ (fun u ↦ W u t) s)
    (hZ_s_diff : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ t ≥ t₀, DifferentiableAt ℝ (fun u ↦ Z u t) s)
    (hW_s_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ W u p.2) p.1)
      (Metric.ball 0 r ×ˢ Ici t₀))
    (hZ_s_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ Z u p.2) p.1)
      (Metric.ball 0 r ×ˢ Ici t₀))
    (hf_cont : Continuous (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2))
    (hf_joint : ∀ t ≥ t₀, ∀ w z,
      DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.f t p.1 p.2) (w, z))
    (hf_w_cont : ContinuousOn (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacFw q.1 q.2.1 q.2.2)
      (Ici t₀ ×ˢ univ))
    (hf_z_cont : ContinuousOn (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacFz q.1 q.2.1 q.2.2)
      (Ici t₀ ×ˢ univ))
    (hg_joint : ∀ t ≥ t₀,
      DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g t p.1 p.2) (W 0 t, Z 0 t)) :
    let ξ₀ : n → ℝ := deriv (fun u ↦ W u t₀) 0
    let ν₀ : m → ℝ := deriv (fun u ↦ Z u t₀) 0
    let d₀ : n → ℝ :=
      sys.jacFw t₀ (W 0 t₀) (Z 0 t₀) *ᵥ ξ₀ + sys.jacFz t₀ (W 0 t₀) (Z 0 t₀) *ᵥ ν₀
    let ξ : ℝ → n → ℝ := fun t ↦
      if t₀ ≤ t then deriv (fun u ↦ W u t) 0 else ξ₀ + (t - t₀) • d₀
    let ν : ℝ → m → ℝ := fun t ↦ deriv (fun u ↦ Z u t) 0
    sys.IsVariationalSolutionAlong t₀ (W 0) (Z 0) ξ ν := by
  intro ξ₀ ν₀ d₀ ξ ν
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
  let F : ℝ → ℝ → n → ℝ := fun s τ ↦ sys.f τ (W s τ) (Z s τ)
  let dF : ℝ → ℝ → n → ℝ := fun s τ ↦
    sys.jacFw τ (W s τ) (Z s τ) *ᵥ deriv (fun u ↦ W u τ) s +
      sys.jacFz τ (W s τ) (Z s τ) *ᵥ deriv (fun u ↦ Z u τ) s
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Metric.ball 0 r ×ˢ Ici t₀) :=
    hf_cont.comp_continuousOn (continuousOn_snd.prodMk (hW_cont.prodMk hZ_cont))
  have hdF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF p.1 p.2) (Metric.ball 0 r ×ˢ Ici t₀) := by
    have hfw : ContinuousOn (fun p : ℝ × ℝ ↦ sys.jacFw p.2 (W p.1 p.2) (Z p.1 p.2))
        (Metric.ball 0 r ×ˢ Ici t₀) :=
      hf_w_cont.comp (continuousOn_snd.prodMk (hW_cont.prodMk hZ_cont))
        (fun _ hp ↦ ⟨hp.2, trivial⟩)
    have hfz : ContinuousOn (fun p : ℝ × ℝ ↦ sys.jacFz p.2 (W p.1 p.2) (Z p.1 p.2))
        (Metric.ball 0 r ×ˢ Ici t₀) :=
      hf_z_cont.comp (continuousOn_snd.prodMk (hW_cont.prodMk hZ_cont))
        (fun _ hp ↦ ⟨hp.2, trivial⟩)
    exact (continuousOn_matrix_mulVec hfw hW_s_cont).add (continuousOn_matrix_mulVec hfz hZ_s_cont)
  have hF_deriv : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ τ ≥ t₀, HasDerivAt (fun u ↦ F u τ) (dF s τ) s := by
    intro s hs τ hτ
    dsimp only [F, dF]
    rw [TimeVaryingDAE.jacFw_def, TimeVaryingDAE.jacFz_def]
    exact hasDerivAt_comp_state (hW_s_diff s hs τ hτ).hasDerivAt
      (hZ_s_diff s hs τ hτ).hasDerivAt (hf_joint τ hτ _ _)
  have hW_int : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ t ≥ t₀,
      W s t = W s t₀ + ∫ τ in t₀..t, F s τ := by
    intro s hs t ht
    have hsol_s := (TimeVaryingDAE.isSolution_iff sys t₀ (W s) (Z s)).mp (hsol s hs)
    have hFs_c : ContinuousOn (F s) (Icc t₀ t) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ (hτ : τ ∈ Icc t₀ t) ↦ ⟨hs, hτ.1⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ (hsol_s τ ((uIcc_of_le ht ▸ hτ).1)).1) (hFs_c.intervalIntegrable_of_Icc ht)
    rw [hftc, add_sub_cancel]
  have hξ_int : ∀ t ≥ t₀, ξ t = ξ₀ + ∫ τ in t₀..t, dF 0 τ := by
    intro t ht
    have hξt_eq : ξ t = deriv (fun u ↦ W u t) 0 := by
      dsimp only [ξ]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hξt_eq]
    let r₁ := r / 2
    have hr₁ : 0 < r₁ := half_pos hr
    have hball_sub : Metric.closedBall (0 : ℝ) r₁ ⊆ Metric.ball (0 : ℝ) r :=
      Metric.closedBall_subset_ball (half_lt_self hr)
    have hdF_rect : ContinuousOn (fun p : ℝ × ℝ ↦ dF p.1 p.2)
        (Metric.closedBall (0 : ℝ) r₁ ×ˢ Icc t₀ t) :=
      hdF_cont.mono (Set.prod_mono hball_sub Icc_subset_Ici_self)
    obtain ⟨M_bd, hM_bd⟩ :=
      ((isCompact_closedBall 0 r₁).prod isCompact_Icc).exists_bound_of_continuousOn hdF_rect
    have hF0_Icc : ContinuousOn (F 0) (Icc t₀ t) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ (hτ : τ ∈ Icc t₀ t) ↦ ⟨h0_mem, hτ.1⟩)
    have hdF0_Icc : ContinuousOn (dF 0) (Icc t₀ t) :=
      hdF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ (hτ : τ ∈ Icc t₀ t) ↦ ⟨h0_mem, hτ.1⟩)
    have h_param := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := F) (F' := dF) (x₀ := 0) (a := t₀) (b := t)
      (s := Metric.ball (0 : ℝ) r₁) (bound := fun _ ↦ M_bd)
      (Metric.ball_mem_nhds 0 hr₁)
      (by
        filter_upwards [Metric.ball_mem_nhds 0 hr] with s hs
        have hFs_c : ContinuousOn (F s) (Icc t₀ t) :=
          hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun τ (hτ : τ ∈ Icc t₀ t) ↦ ⟨hs, hτ.1⟩)
        exact (intervalIntegrable_iff.mp (hFs_c.intervalIntegrable_of_Icc ht)).aestronglyMeasurable)
      (hF0_Icc.intervalIntegrable_of_Icc ht)
      (intervalIntegrable_iff.mp (hdF0_Icc.intervalIntegrable_of_Icc ht)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ (hτ : τ ∈ uIoc t₀ t) s hs ↦
        hM_bd (s, τ) ⟨Metric.ball_subset_closedBall hs, uIcc_of_le ht ▸ uIoc_subset_uIcc hτ⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun τ (hτ : τ ∈ uIoc t₀ t) s hs ↦
        hF_deriv s (hball_sub (Metric.ball_subset_closedBall hs)) τ
          (uIcc_of_le ht ▸ uIoc_subset_uIcc hτ).1)
    have hsum := (hW_s_diff 0 h0_mem t₀ le_rfl).hasDerivAt.add h_param.2
    have hcongr : (fun s ↦ W s t₀ + ∫ τ in t₀..t, F s τ) =ᶠ[𝓝 0] (fun s ↦ W s t) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr] with s hs
      exact (hW_int s hs t ht).symm
    exact ((hW_s_diff 0 h0_mem t ht).hasDerivAt).unique (hsum.congr_of_eventuallyEq hcongr.symm)
  have hdF0_cont : ContinuousOn (dF 0) (Ici t₀) :=
    hdF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun τ hτ ↦ ⟨h0_mem, hτ⟩)
  rw [TimeVaryingDAE.isVariationalSolutionAlong_iff, isVariationalDAESolution_iff]
  intro t ht
  have hξt_eq : ξ t = deriv (fun u ↦ W u t) 0 := by
    dsimp only [ξ]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hdF0_eq : dF 0 t =
      sys.jacFw t (W 0 t) (Z 0 t) *ᵥ ξ t + sys.jacFz t (W 0 t) (Z 0 t) *ᵥ ν t := by
    simp [dF, hξt_eq, ν]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | hlt
    · have hmeas0 : StronglyMeasurableAtFilter (dF 0) (𝓝[>] t₀) volume :=
        ⟨Ioi t₀, self_mem_nhdsWithin,
          (hdF0_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      have hftc0 : HasDerivWithinAt (fun u ↦ ∫ τ in t₀..u, dF 0 τ) (dF 0 t₀) (Ici t₀) t₀ :=
        intervalIntegral.integral_hasDerivWithinAt_right
          ((hdF0_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc le_rfl)
          hmeas0 ((hdF0_cont.continuousWithinAt le_rfl).mono Ioi_subset_Ici_self)
      have hright0 : HasDerivWithinAt ξ (dF 0 t₀) (Ici t₀) t₀ :=
        (((hasDerivWithinAt_const t₀ (Ici t₀) ξ₀).add hftc0).congr_deriv (zero_add _)).congr
          (fun r' (hr' : t₀ ≤ r') ↦ hξ_int r' hr') (by simp [hξ_int t₀ le_rfl])
      have h0_eq : dF 0 t₀ = d₀ := rfl
      have h_ext := hasDerivAt_linear_ext_left (h0_eq ▸ hright0)
      have hξ_def : (fun r ↦ if t₀ ≤ r then ξ r else ξ t₀ + (r - t₀) • d₀) = ξ := by
        ext r i
        by_cases hr_le : t₀ ≤ r <;> simp [ξ, ξ₀, hr_le]
      rw [hξ_def] at h_ext
      exact hdF0_eq ▸ (h0_eq ▸ h_ext)
    · have hmeas_t : StronglyMeasurableAtFilter (dF 0) (𝓝 t) volume :=
        ⟨Ici t₀, Ici_mem_nhds hlt, hdF0_cont.aestronglyMeasurable measurableSet_Ici⟩
      have hftc_t := intervalIntegral.integral_hasDerivAt_right
        ((hdF0_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
        hmeas_t (hdF0_cont.continuousAt (Ici_mem_nhds hlt))
      have hsum_t : HasDerivAt (fun r' ↦ ξ₀ + ∫ τ in t₀..r', dF 0 τ) (dF 0 t) t :=
        ((hasDerivAt_const t ξ₀).add hftc_t).congr_deriv (zero_add _)
      have hev_t : (fun r' ↦ ξ₀ + ∫ τ in t₀..r', dF 0 τ) =ᶠ[𝓝 t] ξ := by
        filter_upwards [Ici_mem_nhds hlt] with r' hr'
        exact (hξ_int r' hr').symm
      exact hdF0_eq ▸ (hsum_t.congr_of_eventuallyEq hev_t.symm)
  · have hg_zero : (fun s ↦ sys.g t (W s t) (Z s t)) =ᶠ[𝓝 0] (fun _ ↦ 0) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr] with s hs
      exact ((TimeVaryingDAE.isSolution_iff sys t₀ (W s) (Z s)).mp (hsol s hs) t ht).2
    have hg_deriv : HasDerivAt (fun s ↦ sys.g t (W s t) (Z s t))
        (sys.jacGw t (W 0 t) (Z 0 t) *ᵥ ξ t + sys.jacGz t (W 0 t) (Z 0 t) *ᵥ ν t) 0 := by
      rw [hξt_eq, TimeVaryingDAE.jacGw_def, TimeVaryingDAE.jacGz_def]
      exact hasDerivAt_comp_state (hW_s_diff 0 h0_mem t ht).hasDerivAt
        (hZ_s_diff 0 h0_mem t ht).hasDerivAt (hg_joint t ht)
    exact (hg_deriv.congr_of_eventuallyEq hg_zero.symm).unique (hasDerivAt_const 0 0)

private lemma continuousOn_deriv_param {k : Type*} [Fintype k] {r t₀ : ℝ} {G : ℝ → ℝ → (k → ℝ)}
    (hG_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ G p.1 p.2) (Metric.ball 0 r ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ G u p.2) p.1) (Metric.ball 0 r ×ˢ Ici t₀) := by
  have hopen_rect : IsOpen (Metric.ball (0 : ℝ) r ×ˢ (univ : Set ℝ)) :=
    Metric.isOpen_ball.prod isOpen_univ
  let in1 : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hdf := hG_cd.continuousOn_fderiv_of_isOpen hopen_rect le_rfl
  have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) p (in1 1)) (Metric.ball 0 r ×ˢ Ici t₀) :=
    ((ContinuousLinearMap.apply ℝ (k → ℝ) (in1 1)).continuous.comp_continuousOn hdf).mono
      (Set.prod_mono Subset.rfl (subset_univ _))
  refine hcomp_cont.congr fun p hp ↦ ?_
  have hpt : p ∈ Metric.ball (0 : ℝ) r ×ˢ (univ : Set ℝ) := ⟨hp.1, trivial⟩
  have hd := (hG_cd.differentiableOn one_ne_zero p hpt).differentiableAt (hopen_rect.mem_nhds hpt)
  have hp_line : HasDerivAt (fun u : ℝ ↦ (u, p.2)) (in1 1) p.1 :=
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).congr_deriv (by simp [in1])
  exact (HasFDerivAt.comp_hasDerivAt p.1 hd.hasFDerivAt hp_line).deriv

/-- Specialization of `TimeVaryingDAE.isVariationalSolutionAlong_of_flow_deriv` to a $C^1$ DAE flow
$(\varphi, \psi)$ along a line segment $s \mapsto w_0 + s \xi_0$ inside an open set $U$. -/
theorem TimeVaryingDAE.isVariationalSolutionAlong_of_contDiff_flow
    (sys : TimeVaryingDAE n m) {t₀ : ℝ} {U : Set (n → ℝ)} (hU : IsOpen U)
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_sol : ∀ w ∈ U, sys.IsSolution t₀ (fun t ↦ φ t w) (fun t ↦ ψ t w))
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ U))
    (hψ_smooth : ContDiffOn ℝ 1 (Function.uncurry ψ) (univ ×ˢ U))
    (hf_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2))
    (hg_diff : ∀ t ≥ t₀, Differentiable ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g t p.1 p.2))
    {w₀ : n → ℝ} (hw₀ : w₀ ∈ U) (ξ₀ : n → ℝ) :
    let W : ℝ → ℝ → n → ℝ := fun s t ↦ φ t (w₀ + s • ξ₀)
    let Z : ℝ → ℝ → m → ℝ := fun s t ↦ ψ t (w₀ + s • ξ₀)
    let ξ_init : n → ℝ := deriv (fun u ↦ W u t₀) 0
    let ν_init : m → ℝ := deriv (fun u ↦ Z u t₀) 0
    let d₀ : n → ℝ :=
      sys.jacFw t₀ (W 0 t₀) (Z 0 t₀) *ᵥ ξ_init + sys.jacFz t₀ (W 0 t₀) (Z 0 t₀) *ᵥ ν_init
    let ξ : ℝ → n → ℝ := fun t ↦
      if t₀ ≤ t then deriv (fun u ↦ W u t) 0 else ξ_init + (t - t₀) • d₀
    let ν : ℝ → m → ℝ := fun t ↦ deriv (fun u ↦ Z u t) 0
    sys.IsVariationalSolutionAlong t₀ (W 0) (Z 0) ξ ν := by
  have hline_cont : Continuous (fun s : ℝ ↦ w₀ + s • ξ₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp (hU.preimage hline_cont) 0 (by simpa using hw₀)
  have hline_smooth : ContDiff ℝ 1 (fun s : ℝ ↦ w₀ + s • ξ₀) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hW_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ φ p.2 (w₀ + p.1 • ξ₀)) (Metric.ball 0 r ×ˢ univ) :=
    hφ_smooth.comp (contDiff_snd.contDiffOn.prodMk (hline_smooth.comp contDiff_fst).contDiffOn)
      (fun p hp ↦ ⟨trivial, hball_sub hp.1⟩)
  have hZ_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.2 (w₀ + p.1 • ξ₀)) (Metric.ball 0 r ×ˢ univ) :=
    hψ_smooth.comp (contDiff_snd.contDiffOn.prodMk (hline_smooth.comp contDiff_fst).contDiffOn)
      (fun p hp ↦ ⟨trivial, hball_sub hp.1⟩)
  exact sys.isVariationalSolutionAlong_of_flow_deriv hr
    (fun s hs ↦ hφ_sol _ (hball_sub hs))
    (hW_cd.continuousOn.mono (Set.prod_mono Subset.rfl (subset_univ _)))
    (hZ_cd.continuousOn.mono (Set.prod_mono Subset.rfl (subset_univ _)))
    (fun s hs t _ ↦ (differentiableAt_flow_space hU hφ_smooth (hball_sub hs)).comp s
      (differentiableAt_const w₀ |>.add (differentiableAt_id.smul_const ξ₀)))
    (fun s hs t _ ↦ (differentiableAt_flow_space hU hψ_smooth (hball_sub hs)).comp s
      (differentiableAt_const w₀ |>.add (differentiableAt_id.smul_const ξ₀)))
    (continuousOn_deriv_param (G := fun s t ↦ φ t (w₀ + s • ξ₀)) hW_cd)
    (continuousOn_deriv_param (G := fun s t ↦ ψ t (w₀ + s • ξ₀)) hZ_cd)
    hf_smooth.continuous
    (fun t _ w z ↦ (hf_smooth.differentiable one_ne_zero (t, w, z)).comp (w, z)
      ((differentiableAt_const t).prodMk differentiableAt_id))
    (((continuousOn_fderiv_partial_left isOpen_univ hf_smooth.contDiffOn).congr
      fun q _ ↦ sys.jacFw_def q.1 q.2.1 q.2.2).mono (subset_univ _))
    (((continuousOn_fderiv_partial_right isOpen_univ hf_smooth.contDiffOn).congr
      fun q _ ↦ sys.jacFz_def q.1 q.2.1 q.2.2).mono (subset_univ _))
    (fun t ht ↦ hg_diff t ht _)

/-- **Variational UGES from $\ell^p$ contraction**: if a $C^1$ index-1 DAE system with a global
$C^1$ flow $(\varphi, \psi)$ from $t_0$ is $\ell^p$-contracting with constants $(c, \alpha)$, then
its variational DAE system is uniformly globally exponentially stable with the same constants
$(c, \alpha)$. -/
theorem TimeVaryingDAE.isVariationalUGES_of_isContracting
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t₀ : ℝ}
    (hcontr : sys.IsContracting p t₀)
    (hindex1 : ∀ t ≥ t₀, ∀ w z, IsUnit (sys.jacGz t w z).det)
    (hf_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2))
    (hg_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ)) :
    sys.IsVariationalUGES p t₀ := by
  rw [TimeVaryingDAE.isContracting_iff] at hcontr
  obtain ⟨c, hc, α, hα, hbound⟩ := hcontr
  rw [TimeVaryingDAE.isVariationalUGES_iff]
  refine ⟨c, hc, α, hα, fun w z hwz ξ ν hξν t ht ↦ ?_⟩
  rw [TimeVaryingDAE.isVariationalSolutionAlong_iff] at hξν
  let w₀ := w t₀
  let ξ₀ := ξ t₀
  let W : ℝ → ℝ → n → ℝ := fun s r ↦ φ r (w₀ + s • ξ₀)
  let Z : ℝ → ℝ → m → ℝ := fun s r ↦ ψ r (w₀ + s • ξ₀)
  have hvar_flow := sys.isVariationalSolutionAlong_of_contDiff_flow isOpen_univ
    (fun w' _ ↦ hφ_sol w') hφ_smooth.contDiffOn hψ_smooth.contDiffOn hf_smooth
    (fun r _ ↦ (hg_smooth.differentiable one_ne_zero).comp
      ((differentiable_const r).prodMk differentiable_id))
    (mem_univ w₀) ξ₀
  dsimp only at hvar_flow
  rw [TimeVaryingDAE.isVariationalSolutionAlong_iff] at hvar_flow
  let ξ_flow : ℝ → n → ℝ := fun r ↦
    if t₀ ≤ r then deriv (fun u ↦ W u r) 0
    else deriv (fun u ↦ W u t₀) 0 + (r - t₀) •
      (sys.jacFw t₀ (W 0 t₀) (Z 0 t₀) *ᵥ deriv (fun u ↦ W u t₀) 0 +
        sys.jacFz t₀ (W 0 t₀) (Z 0 t₀) *ᵥ deriv (fun u ↦ Z u t₀) 0)
  let ν_flow : ℝ → m → ℝ := fun r ↦ deriv (fun u ↦ Z u r) 0
  have hvar_along_wz : IsVariationalDAESolution
      (fun r ↦ sys.jacFw r (w r) (z r)) (fun r ↦ sys.jacFz r (w r) (z r))
      (fun r ↦ sys.jacGw r (w r) (z r)) (fun r ↦ sys.jacGz r (w r) (z r)) t₀ ξ_flow ν_flow := by
    rw [isVariationalDAESolution_iff] at hvar_flow ⊢
    intro r hr
    obtain ⟨hw_eq, hz_eq⟩ := hφ_uniq w z hwz r hr
    have hr_flow := hvar_flow r hr
    have hW0_r : φ r (w₀ + (0 : ℝ) • ξ₀) = w r := by simpa [W, w₀] using hw_eq.symm
    have hZ0_r : ψ r (w₀ + (0 : ℝ) • ξ₀) = z r := by simpa [Z, w₀] using hz_eq.symm
    simpa only [hW0_r, hZ0_r] using hr_flow
  have hξ_flow_init : ξ_flow t₀ = ξ t₀ := by
    dsimp only [ξ_flow]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hlin : HasDerivAt (fun u : ℝ ↦ φ t₀ (w₀ + u • ξ₀)) ξ₀ 0 := by
      have hid : (fun u : ℝ ↦ φ t₀ (w₀ + u • ξ₀)) = fun u ↦ w₀ + u • ξ₀ :=
        funext fun u ↦ hφ_init _
      rw [hid]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const ξ₀).const_add w₀).congr_deriv (by simp)
    exact hlin.deriv
  have hAred_cont : ContinuousOn (reducedVariationalMatrix
      (fun r ↦ sys.jacFw r (w r) (z r)) (fun r ↦ sys.jacFz r (w r) (z r))
      (fun r ↦ sys.jacGw r (w r) (z r)) (fun r ↦ sys.jacGz r (w r) (z r))) (Ici t₀) := by
    have hsol_m := (TimeVaryingDAE.isSolution_iff sys t₀ w z).mp hwz
    have hwz_cont : ContinuousOn (fun r ↦ (r, (w r, z r))) (Ici t₀) := by
      refine continuousOn_id.prodMk (ContinuousOn.prodMk ?_ ?_)
      · exact fun r hr ↦ (hsol_m r hr).1.continuousAt.continuousWithinAt
      · exact (hψ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.congr
          fun r hr ↦ (hφ_uniq w z hwz r hr).2
    exact continuousOn_reducedVariationalMatrix
      (ContinuousOn.comp (g := fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacFw q.1 q.2.1 q.2.2)
        ((continuousOn_fderiv_partial_left isOpen_univ hf_smooth.contDiffOn).congr
          fun q _ ↦ sys.jacFw_def q.1 q.2.1 q.2.2) hwz_cont (fun _ _ ↦ trivial))
      (ContinuousOn.comp (g := fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacFz q.1 q.2.1 q.2.2)
        ((continuousOn_fderiv_partial_right isOpen_univ hf_smooth.contDiffOn).congr
          fun q _ ↦ sys.jacFz_def q.1 q.2.1 q.2.2) hwz_cont (fun _ _ ↦ trivial))
      (ContinuousOn.comp (g := fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacGw q.1 q.2.1 q.2.2)
        ((continuousOn_fderiv_partial_left isOpen_univ hg_smooth.contDiffOn).congr
          fun q _ ↦ sys.jacGw_def q.1 q.2.1 q.2.2) hwz_cont (fun _ _ ↦ trivial))
      (ContinuousOn.comp (g := fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacGz q.1 q.2.1 q.2.2)
        ((continuousOn_fderiv_partial_right isOpen_univ hg_smooth.contDiffOn).congr
          fun q _ ↦ sys.jacGz_def q.1 q.2.1 q.2.2) hwz_cont (fun _ _ ↦ trivial))
      (fun r hr ↦ hindex1 r hr _ _)
  have huniq := isVariationalDAESolution_eq_of_eq_init hξν hvar_along_wz
    (fun r hr ↦ hindex1 r hr _ _) hAred_cont hξ_flow_init.symm
  have hW_diff : ∀ {r : ℝ} (hr : t₀ ≤ r), HasDerivAt (fun s ↦ W s r) (ξ r) 0 := by
    intro r hr
    rw [(huniq r hr).1]
    dsimp only [ξ_flow, W]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    have hlin := hasDerivAt_flow_line isOpen_univ hφ_smooth.contDiffOn (t := r) (d := ξ₀)
      (mem_univ w₀)
    rw [hlin.deriv]; exact hlin
  have hZ_diff : ∀ {r : ℝ} (hr : t₀ ≤ r), HasDerivAt (fun s ↦ Z s r) (ν r) 0 := by
    intro r hr
    rw [(huniq r hr).2]
    dsimp only [ν_flow, Z]
    have hlin := hasDerivAt_flow_line isOpen_univ hψ_smooth.contDiffOn (t := r) (d := ξ₀)
      (mem_univ w₀)
    rw [hlin.deriv]; exact hlin
  let e_lp := (PiLp.continuousLinearEquiv p ℝ (fun _ : n ⊕ m ↦ ℝ)).symm
  have hslope_lim : ∀ {r : ℝ} (hr : t₀ ≤ r),
      Tendsto (fun s : ℝ ↦ s⁻¹ * ‖WithLp.toLp p (Sum.elim (W s r - W 0 r) (Z s r - Z 0 r))‖)
        (𝓝[>] 0) (𝓝 ‖WithLp.toLp p (Sum.elim (ξ r) (ν r))‖) := by
    intro r hr
    have hpair : HasDerivAt (fun s ↦ Sum.elim (W s r) (Z s r)) (Sum.elim (ξ r) (ν r)) 0 := by
      refine hasDerivAt_pi.mpr ?_
      rintro (i | j)
      · exact (hasDerivAt_pi.mp (hW_diff hr)) i
      · exact (hasDerivAt_pi.mp (hZ_diff hr)) j
    have hlp : HasDerivAt (fun s ↦ e_lp (Sum.elim (W s r) (Z s r)))
        (e_lp (Sum.elim (ξ r) (ν r))) 0 :=
      e_lp.hasFDerivAt.comp_hasDerivAt 0 hpair
    have hmap : Tendsto (fun s : ℝ ↦
        ‖s⁻¹ • (e_lp (Sum.elim (W s r) (Z s r)) - e_lp (Sum.elim (W 0 r) (Z 0 r)))‖)
        (𝓝[≠] 0) (𝓝 ‖e_lp (Sum.elim (ξ r) (ν r))‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (by simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.mp hlp)
    refine (hmap.mono_left (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt hs)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hsub : e_lp (Sum.elim (W s r) (Z s r)) - e_lp (Sum.elim (W 0 r) (Z 0 r)) =
        WithLp.toLp p (Sum.elim (W s r - W 0 r) (Z s r - Z 0 r)) := by
      ext (i | j) <;> simp [e_lp]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  refine le_of_tendsto_of_tendsto (hslope_lim ht)
    (Tendsto.const_mul (c * Real.exp (-α * t)) (hslope_lim le_rfl)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hbd := hbound (W s) (Z s) (W 0) (Z 0) (hφ_sol _) (hφ_sol _) t ht
  calc s⁻¹ * ‖WithLp.toLp p (Sum.elim (W s t - W 0 t) (Z s t - Z 0 t))‖
    _ ≤ s⁻¹ * (c * Real.exp (-α * t) *
          ‖WithLp.toLp p (Sum.elim (W s t₀ - W 0 t₀) (Z s t₀ - Z 0 t₀))‖) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hs.le)
    _ = c * Real.exp (-α * t) *
          (s⁻¹ * ‖WithLp.toLp p (Sum.elim (W s t₀ - W 0 t₀) (Z s t₀ - Z 0 t₀))‖) := by ring

/-- **Initial algebraic sensitivity bound on the admissible manifold**: differentiating the
admissible initial manifold $g(t_0, w, z_0(w)) = 0$ gives
$\mathrm{d}z_0(w)(\xi_0) = -\left(\frac{\partial g}{\partial z}\right)^{-1}
\frac{\partial g}{\partial w}\xi_0$ and
$\|\begin{bmatrix} \xi_0 \\ \mathrm{d}z_0(w)(\xi_0) \end{bmatrix}\|_p \le
(1 + K_0)\|\xi_0\|_p$. -/
theorem TimeVaryingDAE.norm_initial_algebraic_variation_le
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t₀ K₀ : ℝ}
    {z₀ : (n → ℝ) → (m → ℝ)} {w : n → ℝ}
    (hz₀_diff : DifferentiableAt ℝ z₀ w)
    (hz₀_adm : ∀ᶠ w' in 𝓝 w, sys.g t₀ w' (z₀ w') = 0)
    (hg_joint : DifferentiableAt ℝ (fun q : (n → ℝ) × (m → ℝ) ↦ sys.g t₀ q.1 q.2) (w, z₀ w))
    (hunit : IsUnit (sys.jacGz t₀ w (z₀ w)).det)
    (hsens : ‖LinearMap.toContinuousLinearMap
      (Matrix.toLpLin p p ((sys.jacGz t₀ w (z₀ w))⁻¹ * sys.jacGw t₀ w (z₀ w)))‖ ≤ K₀)
    (ξ₀ : n → ℝ) :
    fderiv ℝ z₀ w ξ₀ =
      -((sys.jacGz t₀ w (z₀ w))⁻¹ * sys.jacGw t₀ w (z₀ w)) *ᵥ ξ₀ ∧
    ‖WithLp.toLp p (Sum.elim ξ₀ (fderiv ℝ z₀ w ξ₀))‖ ≤ (1 + K₀) * ‖WithLp.toLp p ξ₀‖ := by
  let γ : ℝ → n → ℝ := fun s ↦ w + s • ξ₀
  have hγ0 : γ 0 = w := by simp [γ]
  have hγ : HasDerivAt γ ξ₀ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const ξ₀).const_add w).congr_deriv (by simp)
  have hz₀_at : HasFDerivAt z₀ (fderiv ℝ z₀ w) (γ 0) := hγ0 ▸ hz₀_diff.hasFDerivAt
  have hzγ : HasDerivAt (fun s ↦ z₀ (γ s)) (fderiv ℝ z₀ w ξ₀) 0 :=
    hz₀_at.comp_hasDerivAt 0 hγ
  have hg_comp : HasDerivAt (fun s ↦ sys.g t₀ (γ s) (z₀ (γ s)))
      (sys.jacGw t₀ w (z₀ w) *ᵥ ξ₀ + sys.jacGz t₀ w (z₀ w) *ᵥ (fderiv ℝ z₀ w ξ₀)) 0 := by
    rw [TimeVaryingDAE.jacGw_def, TimeVaryingDAE.jacGz_def]
    simpa [hγ0] using hasDerivAt_comp_state hγ hzγ (by simpa [hγ0] using hg_joint)
  have hg_zero : (fun s ↦ sys.g t₀ (γ s) (z₀ (γ s))) =ᶠ[𝓝 0] (fun _ ↦ 0) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hγ0 ▸ hz₀_adm)] with s hs; exact hs
  have hlin_eq : sys.jacGw t₀ w (z₀ w) *ᵥ ξ₀ + sys.jacGz t₀ w (z₀ w) *ᵥ (fderiv ℝ z₀ w ξ₀) = 0 :=
    (hg_comp.congr_of_eventuallyEq hg_zero.symm).unique (hasDerivAt_const 0 0)
  have hGz_ν : sys.jacGz t₀ w (z₀ w) *ᵥ (fderiv ℝ z₀ w ξ₀) = -(sys.jacGw t₀ w (z₀ w) *ᵥ ξ₀) :=
    eq_neg_of_add_eq_zero_right hlin_eq
  have hν_eq : fderiv ℝ z₀ w ξ₀ =
      -((sys.jacGz t₀ w (z₀ w))⁻¹ * sys.jacGw t₀ w (z₀ w)) *ᵥ ξ₀ := by
    have hmul := congrArg ((sys.jacGz t₀ w (z₀ w))⁻¹ *ᵥ ·) hGz_ν
    rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, mulVec_neg, mulVec_mulVec,
      ← neg_mulVec] at hmul
    exact hmul
  refine ⟨hν_eq, ?_⟩
  let S_clm : WithLp p (n → ℝ) →L[ℝ] WithLp p (m → ℝ) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toLpLin p p ((sys.jacGz t₀ w (z₀ w))⁻¹ * sys.jacGw t₀ w (z₀ w)))
  have hν_norm : ‖WithLp.toLp p (fderiv ℝ z₀ w ξ₀)‖ ≤ K₀ * ‖WithLp.toLp p ξ₀‖ := by
    have heq : WithLp.toLp p (fderiv ℝ z₀ w ξ₀) = -S_clm (WithLp.toLp p ξ₀) := by
      ext j; simp [S_clm, hν_eq, neg_mulVec]
    rw [heq, norm_neg]
    exact (S_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_right hsens (norm_nonneg _))
  calc ‖WithLp.toLp p (Sum.elim ξ₀ (fderiv ℝ z₀ w ξ₀))‖
    _ ≤ ‖WithLp.toLp p ξ₀‖ + ‖WithLp.toLp p (fderiv ℝ z₀ w ξ₀)‖ :=
        norm_toLp_sumElim_le_add p ξ₀ _
    _ ≤ ‖WithLp.toLp p ξ₀‖ + K₀ * ‖WithLp.toLp p ξ₀‖ := by gcongr
    _ = (1 + K₀) * ‖WithLp.toLp p ξ₀‖ := by ring

/-- **Local contraction on a convex forward-invariant set from variational UGES**: if the
variational DAE system is UGES along trajectories in $W \times Z$, $W$ is convex, and the $C^1$
flow $(\varphi, \psi)$ leaves $W \times Z$ forward-invariant with initial algebraic sensitivity
bounded by $K_0$, then `sys.IsContractingOn p t₀ W Z` holds with prefactor $c(1 + K_0)$. -/
theorem TimeVaryingDAE.isContractingOn_of_isVariationalUGES
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t₀ K₀ : ℝ}
    {W U : Set (n → ℝ)} {Z : Set (m → ℝ)}
    (hW_conv : Convex ℝ W) (hU : IsOpen U) (hWU : W ⊆ U)
    (hvar_uges : ∃ c > 0, ∃ α > 0, ∀ w z,
      sys.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) →
      ∀ ξ ν, sys.IsVariationalSolutionAlong t₀ w z ξ ν → ∀ t ≥ t₀,
        ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
          c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖)
    (hf_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2))
    (hg_diff : ∀ t ≥ t₀, Differentiable ℝ (fun q : (n → ℝ) × (m → ℝ) ↦ sys.g t q.1 q.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀ ∈ U, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀ ∈ U, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_inv : ∀ w₀ ∈ W, ∀ t ≥ t₀, φ t w₀ ∈ W ∧ ψ t w₀ ∈ Z)
    (hφ_uniq : ∀ w z, sys.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) →
      ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ U))
    (hψ_smooth : ContDiffOn ℝ 1 (Function.uncurry ψ) (univ ×ˢ U))
    (hK₀ : 0 ≤ K₀)
    (hinit_sens : ∀ w₀ ∈ W, IsUnit (sys.jacGz t₀ w₀ (ψ t₀ w₀)).det ∧
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin p p ((sys.jacGz t₀ w₀ (ψ t₀ w₀))⁻¹ * sys.jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀) :
    sys.IsContractingOn p t₀ W Z := by
  obtain ⟨c, hc, α, hα, hvar⟩ := hvar_uges
  rw [TimeVaryingDAE.isContractingOn_iff]
  refine ⟨c * (1 + K₀), mul_pos hc (by linarith), α, hα,
    fun w₁ z₁ w₂ z₂ hsol₁ hinv₁ hsol₂ hinv₂ t ht ↦ ?_⟩
  let d := w₂ t₀ - w₁ t₀
  let ζ : ℝ → n → ℝ := fun θ ↦ w₁ t₀ + θ • d
  have hζ_mem : ∀ θ ∈ Icc (0 : ℝ) 1, ζ θ ∈ W := fun θ hθ ↦ by
    have hcomb := hW_conv (hinv₁ t₀ le_rfl).1 (hinv₂ t₀ le_rfl).1
      (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have heq : (1 - θ) • w₁ t₀ + θ • w₂ t₀ = ζ θ := by simp only [ζ, d]; module
    rwa [← heq]
  let Γ : ℝ → WithLp p (n ⊕ m → ℝ) := fun θ ↦
    WithLp.toLp p (Sum.elim (φ t (ζ θ)) (ψ t (ζ θ)))
  let Γ' : ℝ → WithLp p (n ⊕ m → ℝ) := fun θ ↦
    WithLp.toLp p (Sum.elim (fderiv ℝ (φ t) (ζ θ) d) (fderiv ℝ (ψ t) (ζ θ) d))
  let e_lp := (PiLp.continuousLinearEquiv p ℝ (fun _ : n ⊕ m ↦ ℝ)).symm
  have hΓ_step : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt Γ (Γ' θ) θ ∧
        ‖Γ' θ‖ ≤ c * (1 + K₀) * Real.exp (-α * t) * ‖WithLp.toLp p d‖ := by
    intro θ hθ
    have hζθ_W : ζ θ ∈ W := hζ_mem θ hθ
    have hζθ_U : ζ θ ∈ U := hWU hζθ_W
    let W_θ : ℝ → ℝ → n → ℝ := fun s r ↦ φ r (ζ θ + s • d)
    let Z_θ : ℝ → ℝ → m → ℝ := fun s r ↦ ψ r (ζ θ + s • d)
    let ξ₀ := deriv (fun u ↦ W_θ u t₀) 0
    let ν₀ := deriv (fun u ↦ Z_θ u t₀) 0
    let d₀ := sys.jacFw t₀ (W_θ 0 t₀) (Z_θ 0 t₀) *ᵥ ξ₀ +
      sys.jacFz t₀ (W_θ 0 t₀) (Z_θ 0 t₀) *ᵥ ν₀
    let ξ_θ : ℝ → n → ℝ := fun r ↦
      if t₀ ≤ r then deriv (fun u ↦ W_θ u r) 0 else ξ₀ + (r - t₀) • d₀
    let ν_θ : ℝ → m → ℝ := fun r ↦ deriv (fun u ↦ Z_θ u r) 0
    have hvar_θ := sys.isVariationalSolutionAlong_of_contDiff_flow hU
      (fun w' hw' ↦ hφ_sol w' hw') hφ_smooth hψ_smooth hf_smooth hg_diff hζθ_U d
    dsimp only at hvar_θ
    have hξ_θ_0 : ξ_θ t₀ = d := by
      dsimp only [ξ_θ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hlin : HasDerivAt (fun u : ℝ ↦ φ t₀ (ζ θ + u • d)) d 0 := by
        have hev : (fun u : ℝ ↦ φ t₀ (ζ θ + u • d)) =ᶠ[𝓝 0] (fun u ↦ ζ θ + u • d) := by
          have hcont_u : Continuous (fun u : ℝ ↦ ζ θ + u • d) :=
            continuous_const.add (continuous_id.smul continuous_const)
          filter_upwards [(hU.preimage hcont_u).mem_nhds (by simpa using hζθ_U)] with u hu
          exact hφ_init _ hu
        exact ((((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (ζ θ)).congr_deriv
          (by simp)).congr_of_eventuallyEq hev
      exact hlin.deriv
    have hν_θ_0 : ν_θ t₀ = fderiv ℝ (ψ t₀) (ζ θ) d :=
      (hasDerivAt_flow_line hU hψ_smooth hζθ_U).deriv
    have hψ_adm : ∀ᶠ w' in 𝓝 (ζ θ), sys.g t₀ w' (ψ t₀ w') = 0 := by
      filter_upwards [hU.mem_nhds hζθ_U] with w' hw'
      have h0 := ((TimeVaryingDAE.isSolution_iff sys t₀ _ _).mp (hφ_sol w' hw') t₀ le_rfl).2
      rwa [hφ_init w' hw'] at h0
    have hξ_θ_t_eq : ξ_θ t = fderiv ℝ (φ t) (ζ θ) d := by
      dsimp only [ξ_θ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact (hasDerivAt_flow_line hU hφ_smooth hζθ_U).deriv
    have hν_θ_t_eq : ν_θ t = fderiv ℝ (ψ t) (ζ θ) d :=
      (hasDerivAt_flow_line hU hψ_smooth hζθ_U).deriv
    refine ⟨?_, ?_⟩
    · have hζ_deriv : HasDerivAt ζ d θ :=
        (((hasDerivAt_id θ).smul_const d).const_add (w₁ t₀)).congr_deriv (by simp)
      have h1 := HasFDerivAt.comp_hasDerivAt θ
        (differentiableAt_flow_space (t := t) hU hφ_smooth hζθ_U).hasFDerivAt hζ_deriv
      have h2 := HasFDerivAt.comp_hasDerivAt θ
        (differentiableAt_flow_space (t := t) hU hψ_smooth hζθ_U).hasFDerivAt hζ_deriv
      have hpair : HasDerivAt (fun τ ↦ Sum.elim (φ t (ζ τ)) (ψ t (ζ τ)))
          (Sum.elim (fderiv ℝ (φ t) (ζ θ) d) (fderiv ℝ (ψ t) (ζ θ) d)) θ := by
        rw [hasDerivAt_pi]
        rintro (i | j)
        · exact ((hasDerivAt_pi).mp h1) i
        · exact ((hasDerivAt_pi).mp h2) j
      exact e_lp.hasFDerivAt.comp_hasDerivAt θ hpair
    · have hW0_u : ζ θ + (0 : ℝ) • d ∈ U := by simpa using hζθ_U
      have hW0_w : ζ θ + (0 : ℝ) • d ∈ W := by simpa using hζθ_W
      have hvar_bd := hvar (W_θ 0) (Z_θ 0) (hφ_sol _ hW0_u) (hφ_inv _ hW0_w) ξ_θ ν_θ hvar_θ t ht
      obtain ⟨hunit_θ, hsens_θ⟩ := hinit_sens (ζ θ) hζθ_W
      have hinit_bd := (sys.norm_initial_algebraic_variation_le p
        (differentiableAt_flow_space (t := t₀) hU hψ_smooth hζθ_U) hψ_adm
        (hg_diff t₀ le_rfl _) hunit_θ hsens_θ d).2
      rw [hξ_θ_t_eq, hν_θ_t_eq, hξ_θ_0, hν_θ_0] at hvar_bd
      calc ‖Γ' θ‖
        _ ≤ c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim d (fderiv ℝ (ψ t₀) (ζ θ) d))‖ :=
            hvar_bd
        _ ≤ c * Real.exp (-α * t) * ((1 + K₀) * ‖WithLp.toLp p d‖) :=
            mul_le_mul_of_nonneg_left hinit_bd (mul_nonneg hc.le (Real.exp_nonneg _))
        _ = c * (1 + K₀) * Real.exp (-α * t) * ‖WithLp.toLp p d‖ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Γ) (f' := Γ') (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
    (C := c * (1 + K₀) * Real.exp (-α * t) * ‖WithLp.toLp p d‖)
    (fun θ hθ ↦ (hΓ_step θ hθ).1.hasDerivWithinAt)
    (fun θ hθ ↦ (hΓ_step θ hθ).2)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, norm_one, mul_one] at hmv
  have hΓ1 : Γ 1 = WithLp.toLp p (Sum.elim (w₂ t) (z₂ t)) := by
    have hζ1 : ζ 1 = w₂ t₀ := by simp [ζ, d]
    obtain ⟨hw2, hz2⟩ := hφ_uniq w₂ z₂ hsol₂ hinv₂ t ht
    simp [Γ, hζ1, hw2, hz2]
  have hΓ0 : Γ 0 = WithLp.toLp p (Sum.elim (w₁ t) (z₁ t)) := by
    have hζ0 : ζ 0 = w₁ t₀ := by simp [ζ]
    obtain ⟨hw1, hz1⟩ := hφ_uniq w₁ z₁ hsol₁ hinv₁ t ht
    simp [Γ, hζ0, hw1, hz1]
  have hrev : ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ = ‖Γ 1 - Γ 0‖ := by
    have hneg : WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t)) = -(Γ 1 - Γ 0) := by
      rw [hΓ1, hΓ0]; ext (i | j) <;> simp
    rw [hneg, norm_neg]
  have hd_norm : ‖WithLp.toLp p d‖ ≤
      ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by
    have hrev0 : ‖WithLp.toLp p d‖ = ‖WithLp.toLp p (w₁ t₀ - w₂ t₀)‖ := by
      have hneg : WithLp.toLp p d = -WithLp.toLp p (w₁ t₀ - w₂ t₀) := by ext i; simp [d]
      rw [hneg, norm_neg]
    rw [hrev0]
    exact norm_toLp_left_le_norm_toLp_sumElim p (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀)
  calc ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖
    _ = ‖Γ 1 - Γ 0‖ := hrev
    _ ≤ c * (1 + K₀) * Real.exp (-α * t) * ‖WithLp.toLp p d‖ := hmv
    _ ≤ c * (1 + K₀) * Real.exp (-α * t) *
          ‖WithLp.toLp p (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ :=
        mul_le_mul_of_nonneg_left hd_norm
          (mul_nonneg (mul_nonneg hc.le (by linarith)) (Real.exp_nonneg _))

/-- **Global $\ell^p$ contraction from variational UGES**: if the variational DAE system is UGES
with constants $(c, \alpha)$ and the initial algebraic sensitivity
$(\frac{\partial g}{\partial z})^{-1}\frac{\partial g}{\partial w}$ at $t_0$ is bounded by $K_0$,
then `sys.IsContracting p t₀` holds with prefactor $c(1 + K_0)$. -/
theorem TimeVaryingDAE.isContracting_of_isVariationalUGES
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t₀ K₀ : ℝ}
    (hvar_uges : sys.IsVariationalUGES p t₀)
    (hf_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2))
    (hg_diff : ∀ t ≥ t₀, Differentiable ℝ (fun q : (n → ℝ) × (m → ℝ) ↦ sys.g t q.1 q.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ))
    (hK₀ : 0 ≤ K₀)
    (hinit_sens : ∀ w₀, IsUnit (sys.jacGz t₀ w₀ (ψ t₀ w₀)).det ∧
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin p p ((sys.jacGz t₀ w₀ (ψ t₀ w₀))⁻¹ * sys.jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀) :
    sys.IsContracting p t₀ := by
  rw [TimeVaryingDAE.isVariationalUGES_iff] at hvar_uges
  obtain ⟨c, hc, α, hα, hvar⟩ := hvar_uges
  have hloc := sys.isContractingOn_of_isVariationalUGES p (W := univ) (U := univ) (Z := univ)
    convex_univ isOpen_univ Subset.rfl
    ⟨c, hc, α, hα, fun w z hwz _ ξ ν hξν t ht ↦ hvar w z hwz ξ ν hξν t ht⟩
    hf_smooth hg_diff (fun w₀ _ ↦ hφ_init w₀) (fun w₀ _ ↦ hφ_sol w₀)
    (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) (fun w z hwz _ t ht ↦ hφ_uniq w z hwz t ht)
    hφ_smooth.contDiffOn hψ_smooth.contDiffOn hK₀ (fun w₀ _ ↦ hinit_sens w₀)
  rw [TimeVaryingDAE.isContractingOn_iff] at hloc
  rw [TimeVaryingDAE.isContracting_iff]
  obtain ⟨c', hc', α', hα', hbd⟩ := hloc
  exact ⟨c', hc', α', hα', fun w₁ z₁ w₂ z₂ h1 h2 t ht ↦
    hbd w₁ z₁ w₂ z₂ h1 (fun _ _ ↦ ⟨trivial, trivial⟩) h2 (fun _ _ ↦ ⟨trivial, trivial⟩) t ht⟩

/-- **Equivalence between $\ell^p$ contraction and variational UGES**: for a $C^1$ index-1 DAE
system with a global $C^1$ flow $(\varphi, \psi)$ from $t_0$ and bounded initial algebraic
sensitivity at $t_0$, `sys.IsContracting p t₀ ↔ sys.IsVariationalUGES p t₀`. -/
theorem TimeVaryingDAE.isContracting_iff_isVariationalUGES
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t₀ K₀ : ℝ}
    (hindex1 : ∀ t ≥ t₀, ∀ w z, IsUnit (sys.jacGz t w z).det)
    (hf_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2))
    (hg_smooth : ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ))
    (hK₀ : 0 ≤ K₀)
    (hinit_sens : ∀ w₀,
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin p p ((sys.jacGz t₀ w₀ (ψ t₀ w₀))⁻¹ * sys.jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀) :
    sys.IsContracting p t₀ ↔ sys.IsVariationalUGES p t₀ :=
  ⟨fun hcontr ↦ sys.isVariationalUGES_of_isContracting p hcontr hindex1 hf_smooth hg_smooth
      hφ_init hφ_sol hφ_uniq hφ_smooth hψ_smooth,
   fun huges ↦ sys.isContracting_of_isVariationalUGES p huges hf_smooth
      (fun r _ ↦ (hg_smooth.differentiable one_ne_zero).comp
        ((differentiable_const r).prodMk differentiable_id))
      hφ_init hφ_sol hφ_uniq hφ_smooth hψ_smooth hK₀
      fun w₀ ↦ ⟨hindex1 t₀ le_rfl w₀ (ψ t₀ w₀), hinit_sens w₀⟩⟩

/-- **Exponential decay of the reduced variational ODE from variational UGES**: if
`sys.IsVariationalUGES p t₀` holds with constants $(c, \alpha)$ and $(w, z)$ is any solution of
`sys` on $[t_0, \infty)$ along which $\frac{\partial g}{\partial z}(t, w(t), z(t))$ is invertible
for all $t \ge t_0$, then every solution $\xi$ of the reduced variational ODE
$\dot{\xi} = A_{\mathrm{red}}(t)\xi$ on $[t_0, \infty)$ satisfies
$\|\xi(t)\|_p \le c\left(1 + \left\|\left(\frac{\partial g}{\partial z}(t_0)\right)^{-1}
\frac{\partial g}{\partial w}(t_0)\right\|_p\right) e^{-\alpha t} \|\xi(t_0)\|_p$ for all
$t \ge t_0$. -/
theorem TimeVaryingDAE.reducedVariational_exp_decay_of_isVariationalUGES
    (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t₀ : ℝ}
    (huges : sys.IsVariationalUGES p t₀) :
    ∃ c > 0, ∃ α > 0, ∀ w z, sys.IsSolution t₀ w z →
      (∀ t ≥ t₀, IsUnit (sys.jacGz t (w t) (z t)).det) →
      ∀ ξ : ℝ → n → ℝ,
        (∀ t ≥ t₀, HasDerivAt ξ (reducedVariationalMatrix
          (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
          (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s)) t *ᵥ ξ t) t) →
        ∀ t ≥ t₀,
          ‖WithLp.toLp p (ξ t)‖ ≤
            c * (1 + ‖LinearMap.toContinuousLinearMap
              (Matrix.toLpLin p p
                ((sys.jacGz t₀ (w t₀) (z t₀))⁻¹ * sys.jacGw t₀ (w t₀) (z t₀)))‖) *
              Real.exp (-α * t) * ‖WithLp.toLp p (ξ t₀)‖ := by
  rw [TimeVaryingDAE.isVariationalUGES_iff] at huges
  obtain ⟨c, hc, α, hα, hbd⟩ := huges
  refine ⟨c, hc, α, hα, fun w z hwz hF ξ hξ_ode t ht ↦ ?_⟩
  let A : ℝ → Matrix n n ℝ := fun s ↦ sys.jacFw s (w s) (z s)
  let B : ℝ → Matrix n m ℝ := fun s ↦ sys.jacFz s (w s) (z s)
  let E : ℝ → Matrix m n ℝ := fun s ↦ sys.jacGw s (w s) (z s)
  let F : ℝ → Matrix m m ℝ := fun s ↦ sys.jacGz s (w s) (z s)
  let ν : ℝ → m → ℝ := fun s ↦ -(F s)⁻¹ *ᵥ (E s *ᵥ ξ s)
  have hvar : sys.IsVariationalSolutionAlong t₀ w z ξ ν := by
    rw [TimeVaryingDAE.isVariationalSolutionAlong_iff, isVariationalDAESolution_iff]
    intro s hs
    refine ⟨(hξ_ode s hs).congr_deriv ?_, ?_⟩
    · dsimp only [A, B, E, F, ν]
      rw [reducedVariationalMatrix_apply, sub_mulVec, neg_mulVec, mulVec_neg,
        mulVec_mulVec, mulVec_mulVec, sub_eq_add_neg]
    · dsimp only [E, F, ν]
      rw [neg_mulVec, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (hF s hs),
        one_mulVec, add_neg_cancel]
  let S_clm : WithLp p (n → ℝ) →L[ℝ] WithLp p (m → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t₀)⁻¹ * E t₀))
  have hν0_norm : ‖WithLp.toLp p (ν t₀)‖ ≤ ‖S_clm‖ * ‖WithLp.toLp p (ξ t₀)‖ := by
    have heq : WithLp.toLp p (ν t₀) = -S_clm (WithLp.toLp p (ξ t₀)) := by
      ext j; simp [ν, S_clm, mulVec_mulVec, neg_mulVec]
    rw [heq, norm_neg]
    exact S_clm.le_opNorm _
  have hinit_le : ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖ ≤
      (1 + ‖S_clm‖) * ‖WithLp.toLp p (ξ t₀)‖ := by
    calc ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖
      _ ≤ ‖WithLp.toLp p (ξ t₀)‖ + ‖WithLp.toLp p (ν t₀)‖ :=
          norm_toLp_sumElim_le_add p (ξ t₀) (ν t₀)
      _ ≤ ‖WithLp.toLp p (ξ t₀)‖ + ‖S_clm‖ * ‖WithLp.toLp p (ξ t₀)‖ := by gcongr
      _ = (1 + ‖S_clm‖) * ‖WithLp.toLp p (ξ t₀)‖ := by ring
  calc ‖WithLp.toLp p (ξ t)‖
    _ ≤ ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ :=
        norm_toLp_left_le_norm_toLp_sumElim p (ξ t) (ν t)
    _ ≤ c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖ :=
        hbd w z hwz ξ ν hvar t ht
    _ ≤ c * Real.exp (-α * t) * ((1 + ‖S_clm‖) * ‖WithLp.toLp p (ξ t₀)‖) :=
        mul_le_mul_of_nonneg_left hinit_le (mul_nonneg hc.le (Real.exp_nonneg _))
    _ = c * (1 + ‖S_clm‖) * Real.exp (-α * t) * ‖WithLp.toLp p (ξ t₀)‖ := by ring

end Proposition1

end Papers.arxiv_2312_06180

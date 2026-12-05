module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.Defs
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Nodal Polynomial Projections, Lebesgue Constants, and Quasi-Optimality

This module formalizes nodal complex polynomial projection operators on compact planar sets,
their Lebesgue functions and exact Lebesgue constant identities, Tietze and Dugundji extremal
attainment constructions, polynomial projection spanning and Lebesgue quasi-optimality, and
concrete positive and negative witnesses for `main.tex`
(`arXiv:2311.06511v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Nodal operators `nodalProjPoly` and `nodalProjCLM` on `C(K, ℂ)`, Lebesgue functions
  `lebesgueFunction`, discrete node sup-norms `nodeSupNorm`, pointwise nodal inequality chains,
  and uniform-norm bridges to `Set.supNormOn`.
* Unit-circle Tietze extension and closed-disk convex-hull Dugundji extension from finite distinct
  nodes, yielding `‖L_n‖ = sup_{f ≠ 0} (‖L_n f‖_K / ‖f‖_K) = ‖λ_n‖_K = ‖λ_n‖_{∂K_out}`.
* Polynomial projections `IsPolyProjectionOn`, norm lower bound `1 ≤ ‖L‖`, spanning criterion on
  polynomially determining sets, best uniform approximation `bestUniformApproxErr` and attainment,
  Lebesgue quasi-optimality, `IsNodalPolyProjection`, and positive/negative nodal witnesses.

## Main declarations

* `Papers.arxiv_2311_06511.nodalProjPoly`, `Papers.arxiv_2311_06511.nodalProjCLM`,
  `Papers.arxiv_2311_06511.lebesgueFunction`, `Papers.arxiv_2311_06511.nodeSupNorm`,
  `Papers.arxiv_2311_06511.norm_nodalProjPoly_eval_le_chain`,
  `Papers.arxiv_2311_06511.norm_nodalProjPoly_eval_le`,
  `Papers.arxiv_2311_06511.norm_continuousMap_eq_supNormOn`,
  `Papers.arxiv_2311_06511.norm_toContinuousMapOn_eq_supNormOn`
* `Papers.arxiv_2311_06511.exists_continuousMap_norm_eq_one_of_injOn`,
  `Papers.arxiv_2311_06511.exists_continuousMap_mem_closedBall_and_convexHull_of_injOn`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_eq_supNormOn`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_eq_supNormOn_outerBoundary`
* `Papers.arxiv_2311_06511.IsPolyProjectionOn`,
  `Papers.arxiv_2311_06511.one_le_norm_of_polyProjection`,
  `Papers.arxiv_2311_06511.span_eq_degreeLE_of_nodalProjPoly_reproduces`,
  `Papers.arxiv_2311_06511.bestUniformApproxErr`,
  `Papers.arxiv_2311_06511.exists_bestUniformApproximant`,
  `Papers.arxiv_2311_06511.lebesgue_quasi_optimality`
* `Papers.arxiv_2311_06511.IsNodalPolyProjection`,
  `Papers.arxiv_2311_06511.isNodalPolyProjection_of_reproduces`,
  `Papers.arxiv_2311_06511.bddAbove_and_nonempty_norm_div_set`,
  `Papers.arxiv_2311_06511.norm_clm_eq_sSup_div_nonzero`,
  `Papers.arxiv_2311_06511.exists_tietze_extremal_for_nodalProjCLM`,
  `Papers.arxiv_2311_06511.nodalProjCLM_norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary`,
  `Papers.arxiv_2311_06511.IsNodalPolyProjection.norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary`
* `Papers.arxiv_2311_06511.exists_dugundji_unitCircle_extension`,
  `Papers.arxiv_2311_06511.exists_dugundji_extremal_for_nodalProjCLM`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_const_closedBall`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_ne_supNormOn_of_not_injOn`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`):
* Lemma 2, eq. `\label{Ln}` (`main.tex:202-227`): `nodalProjPoly`, `nodalProjCLM`,
  `lebesgueFunction`, `nodeSupNorm`, `norm_nodalProjPoly_eval_le_chain`,
  `norm_nodalProjCLM_eq_supNormOn`, `norm_nodalProjCLM_eq_supNormOn_outerBoundary`,
  `IsPolyProjectionOn`, `one_le_norm_of_polyProjection`,
  `span_eq_degreeLE_of_nodalProjPoly_reproduces`, `bestUniformApproxErr`,
  `exists_bestUniformApproximant`, `lebesgue_quasi_optimality`, `IsNodalPolyProjection`,
  `isNodalPolyProjection_of_reproduces`, `bddAbove_and_nonempty_norm_div_set`,
  `norm_clm_eq_sSup_div_nonzero`, `exists_tietze_extremal_for_nodalProjCLM`,
  `nodalProjCLM_norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary`,
  `IsNodalPolyProjection.norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary`.
* Remark 2 (`main.tex:230-233`):
  `exists_continuousMap_mem_closedBall_and_convexHull_of_injOn`,
  `exists_dugundji_unitCircle_extension`, `exists_dugundji_extremal_for_nodalProjCLM`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology
open scoped Polynomial

/-! ### 1. Nodal Polynomial Operators, Lebesgue Functions, and Sup-Norm Bridge -/

section NodalOperator

/-- The nodal polynomial combination `∑ j ∈ s, C (f (ξ j)) * φ j` in `ℂ[X]` generated by
nodes `ξ : ι → K` and generator polynomials `φ : ι → ℂ[X]`. -/
noncomputable def nodalProjPoly {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (φ : ι → ℂ[X]) (f : C(K, ℂ)) : ℂ[X] :=
  ∑ j ∈ s, Polynomial.C (f (ξ j)) * φ j

/-- Definitional formula for `nodalProjPoly`. -/
theorem nodalProjPoly_def {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (φ : ι → ℂ[X]) (f : C(K, ℂ)) :
    nodalProjPoly s ξ φ f = ∑ j ∈ s, Polynomial.C (f (ξ j)) * φ j := by rfl

@[simp, grind =]
theorem nodalProjPoly_empty {ι : Type*} {K : Set ℂ} (ξ : ι → K) (φ : ι → ℂ[X]) (f : C(K, ℂ)) :
    nodalProjPoly (∅ : Finset ι) ξ φ f = 0 := by simp [nodalProjPoly]

@[simp, grind =]
theorem nodalProjPoly_zero {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) :
    nodalProjPoly s ξ φ 0 = 0 := by simp [nodalProjPoly]

theorem nodalProjPoly_add {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (φ : ι → ℂ[X]) (f g : C(K, ℂ)) :
    nodalProjPoly s ξ φ (f + g) = nodalProjPoly s ξ φ f + nodalProjPoly s ξ φ g := by
  simp [nodalProjPoly, add_mul, Finset.sum_add_distrib]

theorem nodalProjPoly_smul {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (φ : ι → ℂ[X]) (c : ℂ) (f : C(K, ℂ)) :
    nodalProjPoly s ξ φ (c • f) = c • nodalProjPoly s ξ φ f := by
  simp [nodalProjPoly, Polynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

@[simp, grind =]
theorem nodalProjPoly_eval {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (φ : ι → ℂ[X]) (f : C(K, ℂ)) (z : ℂ) :
    (nodalProjPoly s ξ φ f).eval z = ∑ j ∈ s, f (ξ j) * (φ j).eval z := by
  simp [nodalProjPoly, Polynomial.eval_finsetSum]

/-- If every generator `φ j` (`j ∈ s`) has degree at most `n`, then `nodalProjPoly s ξ φ f` lies
in `Polynomial.degreeLE ℂ n`. -/
theorem nodalProjPoly_mem_degreeLE {ι : Type*} {K : Set ℂ} {s : Finset ι} {ξ : ι → K}
    {φ : ι → ℂ[X]} {n : ℕ} (hφ : ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) (f : C(K, ℂ)) :
    nodalProjPoly s ξ φ f ∈ Polynomial.degreeLE ℂ n := by
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (hφ j hj)

/-- The continuous linear nodal polynomial operator `C(K, ℂ) →L[ℂ] C(K, ℂ)` sending `f` to the
restriction of `nodalProjPoly s ξ φ f` to `K`. -/
noncomputable def nodalProjCLM {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) : C(K, ℂ) →L[ℂ] C(K, ℂ) :=
  ∑ j ∈ s, (ContinuousMap.evalCLM ℂ (ξ j)).smulRight ((φ j).toContinuousMapOn K)

/-- Definitional formula identifying `nodalProjCLM` with the continuous restriction of
`nodalProjPoly`. -/
theorem nodalProjCLM_def {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) (f : C(K, ℂ)) :
    nodalProjCLM s ξ φ f = (nodalProjPoly s ξ φ f).toContinuousMapOn K := by
  ext z; simp [nodalProjCLM, nodalProjPoly, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem nodalProjCLM_apply {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) (f : C(K, ℂ)) (z : K) :
    nodalProjCLM s ξ φ f z = ∑ j ∈ s, f (ξ j) * (φ j).eval z.1 := by
  simp [nodalProjCLM_def]

@[simp, grind =]
theorem nodalProjCLM_empty {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (ξ : ι → K) (φ : ι → ℂ[X]) : nodalProjCLM (∅ : Finset ι) ξ φ = 0 := by simp [nodalProjCLM]

/-- The Lebesgue function `z ↦ ∑ j ∈ s, ‖(φ j).eval z‖` on `ℂ` associated with a finite family
of polynomials `φ : ι → ℂ[X]`. -/
noncomputable def lebesgueFunction {ι : Type*} (s : Finset ι) (φ : ι → ℂ[X]) (z : ℂ) : ℝ :=
  ∑ j ∈ s, ‖(φ j).eval z‖

/-- Definitional formula for `lebesgueFunction`. -/
theorem lebesgueFunction_def {ι : Type*} (s : Finset ι) (φ : ι → ℂ[X]) (z : ℂ) :
    lebesgueFunction s φ z = ∑ j ∈ s, ‖(φ j).eval z‖ := by rfl

@[simp, grind =]
theorem lebesgueFunction_empty {ι : Type*} (φ : ι → ℂ[X]) (z : ℂ) :
    lebesgueFunction (∅ : Finset ι) φ z = 0 := by simp [lebesgueFunction]

theorem lebesgueFunction_nonneg {ι : Type*} (s : Finset ι) (φ : ι → ℂ[X]) (z : ℂ) :
    0 ≤ lebesgueFunction s φ z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Continuity of `lebesgueFunction` on `ℂ`. -/
theorem lebesgueFunction_continuous {ι : Type*} (s : Finset ι) (φ : ι → ℂ[X]) :
    Continuous (lebesgueFunction s φ) := by
  rw [show lebesgueFunction s φ = fun z ↦ ∑ j ∈ s, ‖(φ j).eval z‖ from
    funext (lebesgueFunction_def s φ)]
  fun_prop

/-- Discrete maximum norm `‖f‖_Ξ = max_{j ∈ s} ‖f(ξ_j)‖` (`0` if `s = ∅`) of `f : C(K, ℂ)`. -/
noncomputable def nodeSupNorm {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (f : C(K, ℂ)) : ℝ := ((s.sup fun j ↦ ‖f (ξ j)‖₊) : NNReal)

/-- Definitional unfolding of `nodeSupNorm`. -/
theorem nodeSupNorm_def {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K) (f : C(K, ℂ)) :
    nodeSupNorm s ξ f = ((s.sup fun j ↦ ‖f (ξ j)‖₊) : NNReal) := by rfl

/-- Bridge from `nodeSupNorm s ξ f` to `Set.supNormOn` on `(Subtype.val ∘ ξ) '' s`. -/
theorem nodeSupNorm_eq_supNormOn {ι : Type*} {K : Set ℂ} (s : Finset ι) (ξ : ι → K)
    (f : C(K, ℂ)) {g : ℂ → ℂ} (hg : ∀ j ∈ s, g (ξ j).1 = f (ξ j)) :
    nodeSupNorm s ξ f = Set.supNormOn ((Subtype.val ∘ ξ) '' (s : Set ι)) g := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp [nodeSupNorm_def, Set.supNormOn_empty]
  · have hYne : ((Subtype.val ∘ ξ) '' (s : Set ι)).Nonempty := ⟨(ξ j₀).1, j₀, hj₀, rfl⟩
    have hbdd : BddAbove ((fun z ↦ ‖g z‖) '' ((Subtype.val ∘ ξ) '' (s : Set ι))) :=
      ((s.finite_toSet.image (Subtype.val ∘ ξ)).image (fun z ↦ ‖g z‖)).bddAbove
    refine le_antisymm ?_ (Set.supNormOn_le hYne ?_)
    · rw [nodeSupNorm_def]
      refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ Subtype.mk_le_mk.mpr ?_)).trans_eq
        (NNReal.coe_mk _ (Set.supNormOn_nonneg _ _))
      rw [← hg j hj]; exact Set.le_supNormOn hbdd ⟨j, hj, rfl⟩
    · rintro z ⟨j, hj, rfl⟩
      simp only [Function.comp_apply, hg j hj, nodeSupNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun i ↦ ‖f (ξ i)‖₊) hj

/-- Bound `nodeSupNorm s ξ f ≤ ‖f‖` on `C(K, ℂ)`. -/
theorem nodeSupNorm_le_norm {ι : Type*} {K : Set ℂ} [CompactSpace K] (s : Finset ι) (ξ : ι → K)
    (f : C(K, ℂ)) : nodeSupNorm s ξ f ≤ ‖f‖ :=
  (NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦
    Subtype.mk_le_mk.mpr (ContinuousMap.norm_coe_le_norm f (ξ j)))).trans_eq
      (NNReal.coe_mk ‖f‖ (norm_nonneg f))

/-- Pointwise nodal inequality chain
`‖(nodalProjPoly s ξ φ f).eval z‖ ≤ ∑ |f(ξ_j)| |φ_j(z)| ≤ ‖f‖_Ξ λ_n(z) ≤ ‖f‖_K λ_n(z)`. -/
theorem norm_nodalProjPoly_eval_le_chain {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) (f : C(K, ℂ)) (z : ℂ) :
    ‖(nodalProjPoly s ξ φ f).eval z‖ ≤ ∑ j ∈ s, ‖f (ξ j)‖ * ‖(φ j).eval z‖ ∧
      ∑ j ∈ s, ‖f (ξ j)‖ * ‖(φ j).eval z‖ ≤
        nodeSupNorm s ξ f * lebesgueFunction s φ z ∧
      nodeSupNorm s ξ f * lebesgueFunction s φ z ≤
        ‖f‖ * lebesgueFunction s φ z := by
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_right (nodeSupNorm_le_norm s ξ f)
    (lebesgueFunction_nonneg s φ z)⟩
  · rw [nodalProjPoly_eval]
    exact (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  · rw [lebesgueFunction_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    gcongr; rw [nodeSupNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i ↦ ‖f (ξ i)‖₊) hj

/-- Pointwise bound `‖(nodalProjPoly s ξ φ f).eval z‖ ≤ ‖f‖ * lebesgueFunction s φ z` on `ℂ`. -/
theorem norm_nodalProjPoly_eval_le {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) (f : C(K, ℂ)) (z : ℂ) :
    ‖(nodalProjPoly s ξ φ f).eval z‖ ≤ ‖f‖ * lebesgueFunction s φ z :=
  let ⟨h₁, h₂, h₃⟩ := norm_nodalProjPoly_eval_le_chain s ξ φ f z; (h₁.trans h₂).trans h₃

/-- Bridge between the norm on `C(K, ℂ)` (`CompactSpace K`) and `Set.supNormOn K` for any
extension `g : ℂ → ℂ` of `f` on `K`. -/
theorem norm_continuousMap_eq_supNormOn {K : Set ℂ} [CompactSpace K] (f : C(K, ℂ))
    {g : ℂ → ℂ} (hg : ∀ z (hz : z ∈ K), g z = f ⟨z, hz⟩) :
    ‖f‖ = Set.supNormOn K g := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [Subsingleton.elim f 0, norm_zero, Set.supNormOn_empty]
  · have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    have hg_cont : ContinuousOn g K := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : K.domRestrict g = f := by ext z; exact hg z.1 z.2
      rw [hres]; exact f.continuous
    have hbdd := Set.bddAbove_norm_image_of_isCompact hK hg_cont
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le f (Set.supNormOn_nonneg K g)).mpr fun z ↦ ?_
      rw [← hg z.1 z.2]; exact Set.le_supNormOn hbdd z.2
    · refine Set.supNormOn_le hKne fun z hz ↦ ?_
      rw [hg z hz]; exact ContinuousMap.norm_coe_le_norm f ⟨z, hz⟩

/-- The uniform norm of a polynomial restriction `p.toContinuousMapOn K` equals
`Set.supNormOn K p.eval`. -/
theorem norm_toContinuousMapOn_eq_supNormOn {K : Set ℂ} [CompactSpace K] (p : ℂ[X]) :
    ‖p.toContinuousMapOn K‖ = Set.supNormOn K p.eval :=
  norm_continuousMap_eq_supNormOn (p.toContinuousMapOn K) fun _ _ ↦ rfl

end NodalOperator

/-! ### 2. Tietze and Dugundji Extremal Extensions and Exact Operator Norm -/

section LebesgueNorm

private noncomputable def pickNode {ι : Type*} {K : Set ℂ} {s : Finset ι} {ξ : ι → K}
    (x : ξ '' (s : Set ι)) : ι :=
  Classical.choose x.2

private lemma pickNode_mem {ι : Type*} {K : Set ℂ} {s : Finset ι} {ξ : ι → K}
    (x : ξ '' (s : Set ι)) : pickNode x ∈ s :=
  (Classical.choose_spec x.2).1

private lemma pickNode_eq {ι : Type*} {K : Set ℂ} {s : Finset ι} {ξ : ι → K}
    (hξ : Set.InjOn ξ s) {j : ι} (hj : j ∈ s) :
    pickNode ⟨ξ j, j, hj, rfl⟩ = j :=
  hξ (pickNode_mem _) hj (Classical.choose_spec (⟨j, hj, rfl⟩ : ξ j ∈ ξ '' (s : Set ι))).2

/-- **Tietze-based unit-circle extremal extension**: given finite pairwise distinct nodes
`ξ : ι → K` (`Set.InjOn ξ s`) in `K : Set ℂ` and target unit-circle values `‖u j‖ = 1` for
`j ∈ s`, there exists `f : C(K, ℂ)` with `‖f z‖ = 1` everywhere on `K` and `f (ξ j) = u j` for
all `j ∈ s`. -/
theorem exists_continuousMap_norm_eq_one_of_injOn {ι : Type*} {K : Set ℂ}
    {s : Finset ι} {ξ : ι → K} (hξ : Set.InjOn ξ s) {u : ι → ℂ} (hu : ∀ j ∈ s, ‖u j‖ = 1) :
    ∃ f : C(K, ℂ), (∀ z : K, ‖f z‖ = 1) ∧ ∀ j ∈ s, f (ξ j) = u j := by
  classical
  let X : Set K := ξ '' (s : Set ι)
  have hX_fin : X.Finite := s.finite_toSet.image ξ
  have : Finite X := hX_fin.to_subtype
  have : DiscreteTopology X := Finite.instDiscreteTopology
  let θ₀ : C(X, ℝ) := ⟨fun x ↦ (u (pickNode x)).arg, continuous_of_discreteTopology⟩
  have hθ₀_mem : ∀ x : X, θ₀ x ∈ Set.Icc (-Real.pi) Real.pi := fun x ↦
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  obtain ⟨θ, _, hθ_ext⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    θ₀ hθ₀_mem ⟨0, by simp [Real.pi_nonneg]⟩ hX_fin.isClosed
  refine ⟨⟨fun z ↦ Complex.exp ((θ z : ℂ) * Complex.I), by fun_prop⟩,
    fun z ↦ Complex.norm_exp_ofReal_mul_I (θ z), fun j hj ↦ ?_⟩
  have hθj : θ (ξ j) = θ₀ ⟨ξ j, j, hj, rfl⟩ := DFunLike.congr_fun hθ_ext ⟨ξ j, j, hj, rfl⟩
  change Complex.exp ((θ (ξ j) : ℂ) * Complex.I) = u j
  rw [hθj]; simp only [θ₀, ContinuousMap.coe_mk, pickNode_eq hξ hj]
  have hexp := Complex.norm_mul_exp_arg_mul_I (u j)
  rwa [hu j hj, Complex.ofReal_one, one_mul] at hexp

/-- **Dugundji-based closed-disk convex-hull extremal extension**: using
`TopologicalSpace.dugundji_extension_of_convex` on `ℂ` as a real locally convex vector space with
convex closed unit disk `Metric.closedBall (0 : ℂ) 1`, any bounded target values `‖u j‖ ≤ 1` on
finite pairwise distinct nodes `ξ : ι → K` extend to `f : C(K, ℂ)` with `‖f z‖ ≤ 1` everywhere on
`K`, `f (ξ j) = u j` for `j ∈ s`, and `Set.range f ⊆ convexHull ℝ (u '' s)` when `s.Nonempty`. -/
theorem exists_continuousMap_mem_closedBall_and_convexHull_of_injOn {ι : Type*} (K : Set ℂ)
    {s : Finset ι} {ξ : ι → K} (hξ : Set.InjOn ξ s) {u : ι → ℂ} (hu : ∀ j ∈ s, ‖u j‖ ≤ 1) :
    ∃ f : C(K, ℂ), (∀ z : K, ‖f z‖ ≤ 1) ∧ (∀ j ∈ s, f (ξ j) = u j) ∧
      (s.Nonempty → Set.range f ⊆ convexHull ℝ (u '' (s : Set ι))) := by
  classical
  let X : Set K := ξ '' (s : Set ι)
  have hX_fin : X.Finite := s.finite_toSet.image ξ
  have : Finite X := hX_fin.to_subtype
  have : DiscreteTopology X := Finite.instDiscreteTopology
  let f₀ : C(X, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun x ↦ ⟨u (pickNode x), mem_closedBall_zero_iff.mpr (hu _ (pickNode_mem x))⟩,
      continuous_of_discreteTopology⟩
  obtain ⟨F, hF_res, hF_hull⟩ := TopologicalSpace.dugundji_extension_of_convex
    hX_fin.isClosed ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (convex_closedBall 0 1) f₀
  let f : C(K, ℂ) := ⟨fun z ↦ (F z).1, continuous_subtype_val.comp F.continuous⟩
  refine ⟨f, fun z ↦ mem_closedBall_zero_iff.mp (F z).2, fun j hj ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ ?_⟩
  · have hFj : F (ξ j) = f₀ ⟨ξ j, j, hj, rfl⟩ := DFunLike.congr_fun hF_res ⟨ξ j, j, hj, rfl⟩
    change (F (ξ j)).1 = u j
    rw [hFj]; simp [f₀, pickNode_eq hξ hj]
  · have himg : Subtype.val '' Set.range f₀ ⊆ u '' (s : Set ι) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨pickNode x, pickNode_mem x, rfl⟩
    have hrange_eq : Set.range f = Subtype.val '' Set.range F := by
      ext w; constructor
      · rintro ⟨z, rfl⟩; exact ⟨F z, ⟨z, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
    rw [hrange_eq]
    exact (hF_hull ⟨ξ j₀, j₀, hj₀, rfl⟩).trans (convexHull_mono himg)

private lemma exists_lebesgue_maximizer_and_unitTargets {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (hKne : K.Nonempty) (s : Finset ι) (φ : ι → ℂ[X]) :
    ∃ (zStar : ℂ) (u : ι → ℂ), zStar ∈ K ∧
      lebesgueFunction s φ zStar = Set.supNormOn K (lebesgueFunction s φ) ∧
      (∀ j ∈ s, ‖u j‖ = 1) ∧
      (∀ j ∈ s, (φ j).eval zStar ≠ 0 → u j = (‖(φ j).eval zStar‖ : ℂ) / (φ j).eval zStar) ∧
      ∀ j ∈ s, u j * (φ j).eval zStar = (‖(φ j).eval zStar‖ : ℂ) := by
  obtain ⟨zStar, hzStar, hzStar_eq⟩ := Set.exists_mem_norm_eq_supNormOn
    (isCompact_iff_compactSpace.mpr inferInstance) hKne
    (lebesgueFunction_continuous s φ).continuousOn
  rw [Real.norm_of_nonneg (lebesgueFunction_nonneg s φ zStar)] at hzStar_eq
  classical
  let u : ι → ℂ := fun j ↦
    if (φ j).eval zStar = 0 then 1 else (‖(φ j).eval zStar‖ : ℂ) / (φ j).eval zStar
  refine ⟨zStar, u, hzStar, hzStar_eq, fun j _ ↦ ?_, fun j _ hne ↦ by simp [u, hne], fun j _ ↦ ?_⟩
  · dsimp only [u]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  · dsimp only [u]; split_ifs with h0 <;> simp [h0]

private lemma supNormOn_le_nodalProjCLM_apply {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) {zStar : ℂ} (hzStar : zStar ∈ K)
    (hzStar_eq : lebesgueFunction s φ zStar = Set.supNormOn K (lebesgueFunction s φ))
    {u : ι → ℂ} (hmul : ∀ j ∈ s, u j * (φ j).eval zStar = (‖(φ j).eval zStar‖ : ℂ))
    {fStar : C(K, ℂ)} (hfStar_val : ∀ j ∈ s, fStar (ξ j) = u j) :
    (nodalProjPoly s ξ φ fStar).eval zStar = (lebesgueFunction s φ zStar : ℂ) ∧
      Set.supNormOn K (lebesgueFunction s φ) ≤ ‖nodalProjCLM s ξ φ fStar‖ := by
  have heval : (nodalProjPoly s ξ φ fStar).eval zStar = (lebesgueFunction s φ zStar : ℂ) := by
    rw [nodalProjPoly_eval, lebesgueFunction_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hfStar_val j hj, hmul j hj]
  refine ⟨heval, ?_⟩
  calc Set.supNormOn K (lebesgueFunction s φ)
      = ‖(lebesgueFunction s φ zStar : ℂ)‖ := by
        rw [← hzStar_eq, Complex.norm_real,
          Real.norm_of_nonneg (lebesgueFunction_nonneg s φ zStar)]
    _ = ‖nodalProjCLM s ξ φ fStar ⟨zStar, hzStar⟩‖ := by rw [← heval, nodalProjCLM_def]; rfl
    _ ≤ ‖nodalProjCLM s ξ φ fStar‖ :=
        ContinuousMap.norm_coe_le_norm (nodalProjCLM s ξ φ fStar) ⟨zStar, hzStar⟩

/-- **Exact operator norm of a nodal polynomial operator**: for compact `K : Set ℂ` and finite
pairwise distinct nodes `ξ : ι → K` (`Set.InjOn ξ s`), the operator norm of `nodalProjCLM s ξ φ`
on `C(K, ℂ)` equals `Set.supNormOn K (lebesgueFunction s φ)`. -/
theorem norm_nodalProjCLM_eq_supNormOn {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) {ξ : ι → K} (hξ : Set.InjOn ξ s) (φ : ι → ℂ[X]) :
    ‖nodalProjCLM s ξ φ‖ = Set.supNormOn K (lebesgueFunction s φ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hL0 : nodalProjCLM s ξ φ = 0 := by ext f z; exact False.elim z.2
    rw [hL0, norm_zero, Set.supNormOn_empty]
  · have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    have hbdd := Set.bddAbove_norm_image_of_isCompact hK
      (lebesgueFunction_continuous s φ).continuousOn
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Set.supNormOn_nonneg K (lebesgueFunction s φ))
        fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg
          (Set.supNormOn_nonneg K (lebesgueFunction s φ)) (norm_nonneg f))).mpr fun z ↦ ?_
      calc ‖nodalProjCLM s ξ φ f z‖
          = ‖(nodalProjPoly s ξ φ f).eval z.1‖ := by rw [nodalProjCLM_def]; rfl
        _ ≤ ‖f‖ * lebesgueFunction s φ z.1 := norm_nodalProjPoly_eval_le s ξ φ f z.1
        _ = ‖f‖ * ‖lebesgueFunction s φ z.1‖ := by
            rw [Real.norm_of_nonneg (lebesgueFunction_nonneg s φ z.1)]
        _ ≤ ‖f‖ * Set.supNormOn K (lebesgueFunction s φ) := by
            gcongr; exact Set.le_supNormOn hbdd z.2
        _ = Set.supNormOn K (lebesgueFunction s φ) * ‖f‖ := mul_comm _ _
    · obtain ⟨zStar, u, hzStar, hzStar_eq, hu, _, hmul⟩ :=
        exists_lebesgue_maximizer_and_unitTargets hKne s φ
      obtain ⟨fStar, hfStar_norm, hfStar_val⟩ :=
        exists_continuousMap_norm_eq_one_of_injOn hξ hu
      have hfStar_le : ‖fStar‖ ≤ 1 :=
        (ContinuousMap.norm_le fStar zero_le_one).mpr fun z ↦ (hfStar_norm z).le
      exact (supNormOn_le_nodalProjCLM_apply s ξ φ hzStar hzStar_eq hmul hfStar_val).2.trans
        (((nodalProjCLM s ξ φ).le_opNorm fStar).trans
          (mul_le_of_le_one_right (norm_nonneg _) hfStar_le))

/-- **Outer boundary reduction of the Lebesgue constant**: for compact `K : Set ℂ` and finite
pairwise distinct nodes `ξ : ι → K`, the operator norm of `nodalProjCLM s ξ φ` equals the
supremum norm of `lebesgueFunction s φ` on `Complex.outerBoundary K`. -/
theorem norm_nodalProjCLM_eq_supNormOn_outerBoundary {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) {ξ : ι → K} (hξ : Set.InjOn ξ s) (φ : ι → ℂ[X]) :
    ‖nodalProjCLM s ξ φ‖ = Set.supNormOn (Complex.outerBoundary K) (lebesgueFunction s φ) := by
  rw [norm_nodalProjCLM_eq_supNormOn s hξ φ]
  rcases K.eq_empty_or_nonempty with hKemp | hKne
  · rw [hKemp, Complex.outerBoundary_empty, Set.supNormOn_empty]
  · rw [show lebesgueFunction s φ = fun z ↦ ∑ j ∈ s, ‖(φ j).eval z‖ from
      funext (lebesgueFunction_def s φ)]
    exact Complex.supNormOn_sum_norm_eval_eq_outerBoundary
      (isCompact_iff_compactSpace.mpr inferInstance) hKne s φ

end LebesgueNorm

/-! ### 3. Polynomial Projections, Spanning, and Lebesgue Quasi-Optimality -/

section PolyProjection

/-- Predicate asserting that a bounded linear operator `L : C(K, ℂ) →L[ℂ] C(K, ℂ)` fixes every
polynomial of degree at most `n` restricted to `K`. -/
def IsPolyProjectionOn (K : Set ℂ) (n : ℕ)
    (L : C(K, ℂ) →L[ℂ] C(K, ℂ)) : Prop :=
  ∀ p ∈ Polynomial.degreeLE ℂ n, L (p.toContinuousMapOn K) = p.toContinuousMapOn K

/-- Definitional characterization of `IsPolyProjectionOn`. -/
theorem isPolyProjectionOn_def (K : Set ℂ) (n : ℕ)
    (L : C(K, ℂ) →L[ℂ] C(K, ℂ)) :
    IsPolyProjectionOn K n L ↔
      ∀ p ∈ Polynomial.degreeLE ℂ n, L (p.toContinuousMapOn K) = p.toContinuousMapOn K :=
  Iff.rfl

@[simp, grind =]
theorem isPolyProjectionOn_iff {K : Set ℂ} {n : ℕ}
    {L : C(K, ℂ) →L[ℂ] C(K, ℂ)} :
    IsPolyProjectionOn K n L ↔
      ∀ p ∈ Polynomial.degreeLE ℂ n, L (p.toContinuousMapOn K) = p.toContinuousMapOn K :=
  Iff.rfl

/-- Every polynomial projection on a nonempty compact set `K : Set ℂ` has operator norm at least
`1`. -/
theorem one_le_norm_of_polyProjection {K : Set ℂ} [CompactSpace K] (hKne : K.Nonempty)
    {n : ℕ} {L : C(K, ℂ) →L[ℂ] C(K, ℂ)} (hL : IsPolyProjectionOn K n L) :
    1 ≤ ‖L‖ := by
  have : Nonempty K := hKne.to_subtype
  have h1_mem : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ n := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_one]
    exact WithBot.coe_le_coe.mpr (Nat.zero_le n)
  have hL1 : L (1 : C(K, ℂ)) = 1 := by
    rw [← (Polynomial.toContinuousMapOnAlgHom K).map_one]; exact hL 1 h1_mem
  calc (1 : ℝ)
      = ‖(1 : C(K, ℂ))‖ := norm_one.symm
    _ = ‖L (1 : C(K, ℂ))‖ := by rw [hL1]
    _ ≤ ‖L‖ * ‖(1 : C(K, ℂ))‖ := L.le_opNorm 1
    _ = ‖L‖ := by rw [norm_one, mul_one]

/-- Every infinite subset `K : Set ℂ` is polynomially determining: a complex polynomial vanishing
on `K` is identically zero. -/
theorem polynomiallyDetermining_of_infinite {K : Set ℂ} (hK : K.Infinite) :
    ∀ p : ℂ[X], (∀ z ∈ K, p.eval z = 0) → p = 0 :=
  isPolynomiallyDetermining_iff.mp (isPolynomiallyDetermining_of_infinite hK)

/-- If generators `φ j` (`j ∈ s`) lie in `Polynomial.degreeLE ℂ n`, `K` is polynomially
determining, and `nodalProjPoly s ξ φ` reproduces `Polynomial.degreeLE ℂ n` pointwise on `K`,
then `φ '' s` spans `Polynomial.degreeLE ℂ n`. -/
theorem span_eq_degreeLE_of_nodalProjPoly_reproduces {ι : Type*} {K : Set ℂ}
    {s : Finset ι} {ξ : ι → K} {φ : ι → ℂ[X]} {n : ℕ}
    (hφ : ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n)
    (hdet : ∀ p : ℂ[X], (∀ z ∈ K, p.eval z = 0) → p = 0)
    (hrep : ∀ p ∈ Polynomial.degreeLE ℂ n, ∀ z ∈ K,
      (nodalProjPoly s ξ φ (p.toContinuousMapOn K)).eval z = p.eval z) :
    Submodule.span ℂ (φ '' (s : Set ι)) = Polynomial.degreeLE ℂ n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ ⟨j, hj, rfl⟩; exact hφ j hj
  · have hsub : nodalProjPoly s ξ φ (p.toContinuousMapOn K) - p = 0 :=
      hdet _ fun z hz ↦ by rw [Polynomial.eval_sub, hrep p hp z hz, sub_self]
    rw [(sub_eq_zero.mp hsub).symm, nodalProjPoly_def]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Degree-`n` best uniform polynomial approximation error `E_n(f; K)` on `C(K, ℂ)`. -/
noncomputable def bestUniformApproxErr (K : Set ℂ) [CompactSpace K] (n : ℕ)
    (f : C(K, ℂ)) : ℝ :=
  sInf (Set.range fun p : Polynomial.degreeLE ℂ n ↦ ‖f - p.1.toContinuousMapOn K‖)

/-- Definitional formula for `bestUniformApproxErr`. -/
theorem bestUniformApproxErr_def (K : Set ℂ) [CompactSpace K] (n : ℕ) (f : C(K, ℂ)) :
    bestUniformApproxErr K n f =
      sInf (Set.range fun p : Polynomial.degreeLE ℂ n ↦ ‖f - p.1.toContinuousMapOn K‖) := by rfl

/-- `bestUniformApproxErr` is always nonnegative. -/
theorem bestUniformApproxErr_nonneg (K : Set ℂ) [CompactSpace K] (n : ℕ) (f : C(K, ℂ)) :
    0 ≤ bestUniformApproxErr K n f :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

/-- Every polynomial `p ∈ Polynomial.degreeLE ℂ n` bounds `bestUniformApproxErr K n f` above by
`‖f - p.toContinuousMapOn K‖`. -/
theorem bestUniformApproxErr_le_of_mem_degreeLE {K : Set ℂ} [CompactSpace K] {n : ℕ}
    (f : C(K, ℂ)) {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    bestUniformApproxErr K n f ≤ ‖f - p.toContinuousMapOn K‖ :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩ ⟨⟨p, hp⟩, rfl⟩

@[simp, grind =]
theorem bestUniformApproxErr_zero (K : Set ℂ) [CompactSpace K] (n : ℕ) :
    bestUniformApproxErr K n 0 = 0 := by
  refine le_antisymm ?_ (bestUniformApproxErr_nonneg K n 0)
  have h0 := bestUniformApproxErr_le_of_mem_degreeLE (K := K) (n := n) 0 (zero_mem _)
  have hzero : (0 : ℂ[X]).toContinuousMapOn K = 0 :=
    (Polynomial.toContinuousMapOnAlgHom K).map_zero
  simpa [hzero] using h0

/-- Testing against the zero polynomial bounds `bestUniformApproxErr K n f` by `‖f‖`. -/
theorem bestUniformApproxErr_le_norm (K : Set ℂ) [CompactSpace K] (n : ℕ) (f : C(K, ℂ)) :
    bestUniformApproxErr K n f ≤ ‖f‖ := by
  have h0 := bestUniformApproxErr_le_of_mem_degreeLE (K := K) (n := n) f (zero_mem _)
  have hzero : (0 : ℂ[X]).toContinuousMapOn K = 0 :=
    (Polynomial.toContinuousMapOnAlgHom K).map_zero
  simpa [hzero] using h0

/-- **Existence of a best uniform complex polynomial approximant**: for compact `K : Set ℂ`,
`n : ℕ`, and `f : C(K, ℂ)`, there exists `p ∈ Polynomial.degreeLE ℂ n` attaining
`bestUniformApproxErr K n f`. -/
theorem exists_bestUniformApproximant (K : Set ℂ) [CompactSpace K] (n : ℕ) (f : C(K, ℂ)) :
    ∃ p ∈ Polynomial.degreeLE ℂ n,
      ‖f - p.toContinuousMapOn K‖ = bestUniformApproxErr K n f := by
  let φ : ℂ[X] →ₗ[ℂ] C(K, ℂ) := (Polynomial.toContinuousMapOnAlgHom K).toLinearMap
  let V : Submodule ℂ C(K, ℂ) := (Polynomial.degreeLE ℂ n).map φ
  have hfg : (Polynomial.degreeLE ℂ n).FG := ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩
  have : Module.Finite ℂ (Polynomial.degreeLE ℂ n) := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite ℂ V := Module.Finite.map (Polynomial.degreeLE ℂ n) φ
  let B : Set V := Metric.closedBall 0 (2 * ‖f‖)
  obtain ⟨v₀, -, hv₀_min⟩ := (isCompact_closedBall (0 : V) (2 * ‖f‖)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (by fun_prop : ContinuousOn (fun v : V ↦ ‖f - v.1‖) B)
  have hv₀_le_norm : ‖f - v₀.1‖ ≤ ‖f‖ := by
    simpa using hv₀_min (Metric.mem_closedBall_self (by positivity) : (0 : V) ∈ B)
  have hv₀_all : ∀ v : V, ‖f - v₀.1‖ ≤ ‖f - v.1‖ := fun v ↦ by
    by_cases hv : v ∈ B
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖f‖ < ‖v.1‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hv
      have htri : ‖v.1‖ - ‖f‖ ≤ ‖f - v.1‖ := (norm_sub_rev f v.1) ▸ norm_sub_norm_le v.1 f
      linarith
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp v₀.2
  refine ⟨p, hp, le_antisymm ?_ (bestUniformApproxErr_le_of_mem_degreeLE f hp)⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  simpa [φ, ← hpv] using hv₀_all ⟨φ q.1, Submodule.mem_map_of_mem q.2⟩

/-- Pointwise polynomial comparison form of Lebesgue quasi-optimality. -/
theorem lebesgue_quasi_optimality_of_mem_degreeLE {K : Set ℂ} [CompactSpace K] {n : ℕ}
    {L : C(K, ℂ) →L[ℂ] C(K, ℂ)} (hL : IsPolyProjectionOn K n L) (f : C(K, ℂ))
    {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    ‖f - L f‖ ≤ (1 + ‖L‖) * ‖f - p.toContinuousMapOn K‖ := by
  set q : C(K, ℂ) := p.toContinuousMapOn K
  calc ‖f - L f‖
      = ‖(f - q) - L (f - q)‖ := by rw [map_sub, hL p hp, sub_sub_sub_cancel_right]
    _ ≤ ‖f - q‖ + ‖L (f - q)‖ := norm_sub_le _ _
    _ ≤ ‖f - q‖ + ‖L‖ * ‖f - q‖ := by gcongr; exact L.le_opNorm (f - q)
    _ = (1 + ‖L‖) * ‖f - q‖ := by ring

/-- **Lebesgue quasi-optimality**: every polynomial projection `L` on `C(K, ℂ)` onto
`Polynomial.degreeLE ℂ n` satisfies `‖f - L f‖ ≤ (1 + ‖L‖) * bestUniformApproxErr K n f`. -/
theorem lebesgue_quasi_optimality {K : Set ℂ} [CompactSpace K] {n : ℕ}
    {L : C(K, ℂ) →L[ℂ] C(K, ℂ)} (hL : IsPolyProjectionOn K n L) (f : C(K, ℂ)) :
    ‖f - L f‖ ≤ (1 + ‖L‖) * bestUniformApproxErr K n f := by
  obtain ⟨p, hp, hp_err⟩ := exists_bestUniformApproximant K n f
  rw [← hp_err]
  exact lebesgue_quasi_optimality_of_mem_degreeLE hL f hp

end PolyProjection

/-! ### 4. Nodal Polynomial Projections, Four-Term Lebesgue Chain, and Witnesses -/

/-- A finite nodal operator `nodalProjCLM s ξ φ` on `C(K, ℂ)` is a **nodal polynomial
projection** onto `ℙ_n(ℂ)` (`Polynomial.degreeLE ℂ n`) if `ξ` is injective on `s`, the generators
`φ j` (`j ∈ s`) belong to and span `Polynomial.degreeLE ℂ n`, and the operator reproduces every
polynomial in `Polynomial.degreeLE ℂ n` on `K`. -/
def IsNodalPolyProjection {ι : Type*} (K : Set ℂ) [CompactSpace K] (n : ℕ)
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) : Prop :=
  Set.InjOn ξ s ∧ (∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) ∧
    Submodule.span ℂ (φ '' (s : Set ι)) = Polynomial.degreeLE ℂ n ∧
    IsPolyProjectionOn K n (nodalProjCLM s ξ φ)

/-- Definitional unfolding of `IsNodalPolyProjection`. -/
theorem isNodalPolyProjection_def {ι : Type*} (K : Set ℂ) [CompactSpace K] (n : ℕ)
    (s : Finset ι) (ξ : ι → K) (φ : ι → ℂ[X]) :
    IsNodalPolyProjection K n s ξ φ ↔
      Set.InjOn ξ s ∧ (∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) ∧
        Submodule.span ℂ (φ '' (s : Set ι)) = Polynomial.degreeLE ℂ n ∧
        IsPolyProjectionOn K n (nodalProjCLM s ξ φ) := Iff.rfl

@[simp, grind =]
theorem isNodalPolyProjection_iff {ι : Type*} {K : Set ℂ} [CompactSpace K] {n : ℕ}
    {s : Finset ι} {ξ : ι → K} {φ : ι → ℂ[X]} :
    IsNodalPolyProjection K n s ξ φ ↔
      Set.InjOn ξ s ∧ (∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) ∧
        Submodule.span ℂ (φ '' (s : Set ι)) = Polynomial.degreeLE ℂ n ∧
        IsPolyProjectionOn K n (nodalProjCLM s ξ φ) := Iff.rfl

section Projections
variable {ι : Type*} {K : Set ℂ} [CompactSpace K] {n : ℕ}
  {s : Finset ι} {ξ : ι → K} {φ : ι → ℂ[X]}

/-- Pairwise distinctness of the nodes of a nodal polynomial projection. -/
theorem IsNodalPolyProjection.injOn (h : IsNodalPolyProjection K n s ξ φ) : Set.InjOn ξ s := h.1

/-- Degree bound `φ j ∈ Polynomial.degreeLE ℂ n` for every generator `j ∈ s`. -/
theorem IsNodalPolyProjection.mem_degreeLE (h : IsNodalPolyProjection K n s ξ φ) :
    ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n := h.2.1

/-- Spanning property `span_ℂ(φ '' s) = Polynomial.degreeLE ℂ n` of the generators. -/
theorem IsNodalPolyProjection.span_eq (h : IsNodalPolyProjection K n s ξ φ) :
    Submodule.span ℂ (φ '' (s : Set ι)) = Polynomial.degreeLE ℂ n := h.2.2.1

/-- Polynomial reproduction property `IsPolyProjectionOn` on `K`. -/
theorem IsNodalPolyProjection.isPolyProjectionOn (h : IsNodalPolyProjection K n s ξ φ) :
    IsPolyProjectionOn K n (nodalProjCLM s ξ φ) := h.2.2.2

/-- Every output polynomial `nodalProjPoly s ξ φ f` lies in `Polynomial.degreeLE ℂ n`. -/
theorem IsNodalPolyProjection.nodalProjPoly_mem_degreeLE (h : IsNodalPolyProjection K n s ξ φ)
    (f : C(K, ℂ)) : nodalProjPoly s ξ φ f ∈ Polynomial.degreeLE ℂ n :=
  Papers.arxiv_2311_06511.nodalProjPoly_mem_degreeLE h.mem_degreeLE f

/-- The index set `s` of any nodal polynomial projection is nonempty. -/
theorem IsNodalPolyProjection.finset_nonempty (h : IsNodalPolyProjection K n s ξ φ) :
    s.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl
  have h1 : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ n := Polynomial.mem_degreeLE.mpr
    (by rw [Polynomial.degree_one]; exact WithBot.coe_le_coe.mpr n.zero_le)
  rw [← h.span_eq] at h1; simp at h1

/-- Any compact set `K` supporting a nodal polynomial projection is nonempty. -/
theorem IsNodalPolyProjection.domain_nonempty (h : IsNodalPolyProjection K n s ξ φ) :
    K.Nonempty := let ⟨j, _⟩ := h.finset_nonempty; ⟨(ξ j).1, (ξ j).2⟩

/-- Every nodal polynomial projection has operator norm at least `1`. -/
theorem IsNodalPolyProjection.one_le_norm (h : IsNodalPolyProjection K n s ξ φ) :
    1 ≤ ‖nodalProjCLM s ξ φ‖ :=
  one_le_norm_of_polyProjection h.domain_nonempty h.isPolyProjectionOn

/-- On a polynomially determining compact set `K`, polynomial reproduction on `K` together with
`φ j ∈ Polynomial.degreeLE ℂ n` automatically implies spanning of `Polynomial.degreeLE ℂ n`. -/
theorem isNodalPolyProjection_of_reproduces (hK : IsPolynomiallyDetermining K)
    (hξ : Set.InjOn ξ s) (hφ : ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n)
    (hproj : IsPolyProjectionOn K n (nodalProjCLM s ξ φ)) :
    IsNodalPolyProjection K n s ξ φ := by
  refine ⟨hξ, hφ, span_eq_degreeLE_of_nodalProjPoly_reproduces (ξ := ξ) hφ
    (isPolynomiallyDetermining_iff.mp hK) fun p hp z hz ↦ ?_, hproj⟩
  simpa [nodalProjCLM_def] using
    DFunLike.congr_fun (isPolyProjectionOn_iff.mp hproj p hp) ⟨z, hz⟩

end Projections

/-- On nonempty compact `K`, `{‖L f‖ / ‖f‖ : f ≠ 0}` is nonempty and bounded above. -/
theorem bddAbove_and_nonempty_norm_div_set {K : Set ℂ} [CompactSpace K] (hKne : K.Nonempty)
    (L : C(K, ℂ) →L[ℂ] C(K, ℂ)) :
    {r : ℝ | ∃ f : C(K, ℂ), f ≠ 0 ∧ r = ‖L f‖ / ‖f‖}.Nonempty ∧
      BddAbove {r : ℝ | ∃ f : C(K, ℂ), f ≠ 0 ∧ r = ‖L f‖ / ‖f‖} := by
  have : Nonempty K := hKne.to_subtype
  have h1_ne : (1 : C(K, ℂ)) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using (norm_one (α := C(K, ℂ))).symm)
  refine ⟨⟨‖L 1‖ / ‖(1 : C(K, ℂ))‖, 1, h1_ne, rfl⟩, ⟨‖L‖, ?_⟩⟩
  rintro r ⟨f, hf, rfl⟩; exact (div_le_iff₀ (norm_pos_iff.mpr hf)).mpr (L.le_opNorm f)

/-- On a nonempty compact planar set `K`, `‖L‖ = sup_{f ≠ 0} (‖L f‖ / ‖f‖)`. -/
theorem norm_clm_eq_sSup_div_nonzero {K : Set ℂ} [CompactSpace K] (hKne : K.Nonempty)
    (L : C(K, ℂ) →L[ℂ] C(K, ℂ)) :
    ‖L‖ = sSup {r : ℝ | ∃ f : C(K, ℂ), f ≠ 0 ∧ r = ‖L f‖ / ‖f‖} := by
  obtain ⟨⟨r₀, f₀, hf₀, rfl⟩, hbdd⟩ := bddAbove_and_nonempty_norm_div_set hKne L
  refine le_antisymm ?_ (csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_)
  · have hsSup_nn : 0 ≤ sSup {r : ℝ | ∃ f : C(K, ℂ), f ≠ 0 ∧ r = ‖L f‖ / ‖f‖} :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd ⟨f₀, hf₀, rfl⟩)
    refine ContinuousLinearMap.opNorm_le_bound L hsSup_nn fun f ↦ ?_
    by_cases hf : f = 0
    · simp [hf]
    · exact (div_le_iff₀ (norm_pos_iff.mpr hf)).mp (le_csSup hbdd ⟨f, hf, rfl⟩)
  · rintro r ⟨f, hf, rfl⟩; exact (div_le_iff₀ (norm_pos_iff.mpr hf)).mpr (L.le_opNorm f)

private lemma nodalProj_eval_and_norm_at_maximizer {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (s : Finset ι) {ξ : ι → K} (hξ : Set.InjOn ξ s) (φ : ι → ℂ[X])
    {zStar : ℂ} (hzStar : zStar ∈ K)
    (hzStar_eq : lebesgueFunction s φ zStar = Set.supNormOn K (lebesgueFunction s φ))
    {u : ι → ℂ} (hmul : ∀ j ∈ s, u j * (φ j).eval zStar = (‖(φ j).eval zStar‖ : ℂ))
    {fStar : C(K, ℂ)} (hfStar_val : ∀ j ∈ s, fStar (ξ j) = u j) (hfStar_norm : ‖fStar‖ = 1) :
    (nodalProjPoly s ξ φ fStar).eval zStar = (lebesgueFunction s φ zStar : ℂ) ∧
      ‖nodalProjCLM s ξ φ fStar‖ = Set.supNormOn K (lebesgueFunction s φ) := by
  obtain ⟨heval, hge⟩ := supNormOn_le_nodalProjCLM_apply s ξ φ hzStar hzStar_eq hmul hfStar_val
  refine ⟨heval, le_antisymm ?_ hge⟩
  exact ((nodalProjCLM s ξ φ).le_opNorm fStar).trans_eq
    (by rw [norm_nodalProjCLM_eq_supNormOn s hξ φ, hfStar_norm, mul_one])

/-- **Unit-circle Tietze extremal attainment**: for nonempty compact `K ⊆ ℂ` and pairwise distinct
nodes `ξ : ι → K`, there exist a maximizer `zStar ∈ K` of `lebesgueFunction s φ` and
`fStar : C(K, ℂ)` with `∀ z : K, ‖fStar z‖ = 1`, `‖fStar‖ = 1`,
`fStar(ξ_j) = ‖φ_j(zStar)‖ / φ_j(zStar)` whenever `φ_j(zStar) ≠ 0`, and
`‖nodalProjCLM s ξ φ fStar‖ = Set.supNormOn K (lebesgueFunction s φ)`. -/
theorem exists_tietze_extremal_for_nodalProjCLM {ι : Type*} {K : Set ℂ} [CompactSpace K]
    (hKne : K.Nonempty) (s : Finset ι) {ξ : ι → K} (hξ : Set.InjOn ξ s) (φ : ι → ℂ[X]) :
    ∃ (zStar : ℂ) (fStar : C(K, ℂ)), zStar ∈ K ∧
      lebesgueFunction s φ zStar = Set.supNormOn K (lebesgueFunction s φ) ∧
      (∀ z : K, ‖fStar z‖ = 1) ∧ ‖fStar‖ = 1 ∧
      (∀ j ∈ s, (φ j).eval zStar ≠ 0 →
        fStar (ξ j) = (‖(φ j).eval zStar‖ : ℂ) / (φ j).eval zStar) ∧
      (nodalProjPoly s ξ φ fStar).eval zStar = (lebesgueFunction s φ zStar : ℂ) ∧
      ‖nodalProjCLM s ξ φ fStar‖ = Set.supNormOn K (lebesgueFunction s φ) := by
  obtain ⟨zStar, u, hzStar, hzStar_eq, hu, hu_div, hmul⟩ :=
    exists_lebesgue_maximizer_and_unitTargets hKne s φ
  obtain ⟨fStar, hfStar_unit, hfStar_val⟩ := exists_continuousMap_norm_eq_one_of_injOn hξ hu
  obtain ⟨z₀, hz₀⟩ := hKne
  have hfStar_norm : ‖fStar‖ = 1 := le_antisymm
    ((ContinuousMap.norm_le fStar zero_le_one).mpr fun z ↦ (hfStar_unit z).le)
    ((hfStar_unit ⟨z₀, hz₀⟩).symm.trans_le (ContinuousMap.norm_coe_le_norm fStar ⟨z₀, hz₀⟩))
  obtain ⟨heval, hnorm_eq⟩ := nodalProj_eval_and_norm_at_maximizer s hξ φ hzStar hzStar_eq hmul
    hfStar_val hfStar_norm
  exact ⟨zStar, fStar, hzStar, hzStar_eq, hfStar_unit, hfStar_norm,
    fun j hj hne ↦ (hfStar_val j hj).trans (hu_div j hj hne), heval, hnorm_eq⟩

/-- **Full four-term Lebesgue constant chain**: on any nonempty compact set `K ⊆ ℂ` with pairwise
distinct nodes `ξ : ι → K`,
`‖L_n‖ = sup_{f ≠ 0} (‖L_n f‖_K / ‖f‖_K) = ‖λ_n‖_K = ‖λ_n‖_{∂K_out}`. -/
theorem nodalProjCLM_norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary {ι : Type*} {K : Set ℂ}
    [CompactSpace K] (hKne : K.Nonempty) (s : Finset ι) {ξ : ι → K} (hξ : Set.InjOn ξ s)
    (φ : ι → ℂ[X]) :
    ‖nodalProjCLM s ξ φ‖ =
        sSup {r : ℝ | ∃ f : C(K, ℂ), f ≠ 0 ∧
          r = Set.supNormOn K (nodalProjPoly s ξ φ f).eval / ‖f‖} ∧
      ‖nodalProjCLM s ξ φ‖ = Set.supNormOn K (lebesgueFunction s φ) ∧
      Set.supNormOn K (lebesgueFunction s φ) =
        Set.supNormOn (Complex.outerBoundary K) (lebesgueFunction s φ) := by
  refine ⟨?_, norm_nodalProjCLM_eq_supNormOn s hξ φ,
    (norm_nodalProjCLM_eq_supNormOn s hξ φ).symm.trans
      (norm_nodalProjCLM_eq_supNormOn_outerBoundary s hξ φ)⟩
  rw [norm_clm_eq_sSup_div_nonzero hKne (nodalProjCLM s ξ φ)]; congr 1; ext r
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
    rw [nodalProjCLM_def, norm_toContinuousMapOn_eq_supNormOn]

/-- Specialization of the four-term Lebesgue constant chain to any `IsNodalPolyProjection`. -/
theorem IsNodalPolyProjection.norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary {ι : Type*}
    {K : Set ℂ} [CompactSpace K] {n : ℕ} {s : Finset ι} {ξ : ι → K} {φ : ι → ℂ[X]}
    (h : IsNodalPolyProjection K n s ξ φ) :
    ‖nodalProjCLM s ξ φ‖ =
        sSup {r : ℝ | ∃ f : C(K, ℂ), f ≠ 0 ∧
          r = Set.supNormOn K (nodalProjPoly s ξ φ f).eval / ‖f‖} ∧
      ‖nodalProjCLM s ξ φ‖ = Set.supNormOn K (lebesgueFunction s φ) ∧
      Set.supNormOn K (lebesgueFunction s φ) =
        Set.supNormOn (Complex.outerBoundary K) (lebesgueFunction s φ) :=
  nodalProjCLM_norm_eq_sup_ratio_eq_lebesgue_eq_outerBoundary h.domain_nonempty s h.injOn φ

/-- **Dugundji convex-hull unit-circle extension**: given a nonempty finite set of pairwise
distinct nodes `ξ : ι → K` on compact `K ⊆ ℂ` and unit-circle values `∀ j ∈ s, ‖u j‖ = 1`, there
exists `fStar : C(K, ℂ)` interpolating `u` at `ξ` with
`range fStar ⊆ convexHull ℝ (u '' s) ⊆ closedBall 0 1` and exact uniform norm `‖fStar‖ = 1`. -/
theorem exists_dugundji_unitCircle_extension {ι : Type*} {K : Set ℂ} [CompactSpace K]
    {s : Finset ι} (hs : s.Nonempty) {ξ : ι → K} (hξ : Set.InjOn ξ s)
    {u : ι → ℂ} (hu : ∀ j ∈ s, ‖u j‖ = 1) :
    ∃ fStar : C(K, ℂ), (∀ j ∈ s, fStar (ξ j) = u j) ∧
      Set.range fStar ⊆ convexHull ℝ (u '' (s : Set ι)) ∧
      convexHull ℝ (u '' (s : Set ι)) ⊆ Metric.closedBall (0 : ℂ) 1 ∧ ‖fStar‖ = 1 := by
  obtain ⟨fStar, _, hfStar_val, hfStar_hull⟩ :=
    exists_continuousMap_mem_closedBall_and_convexHull_of_injOn K hξ fun j hj ↦ (hu j hj).le
  have hhull_sub : convexHull ℝ (u '' (s : Set ι)) ⊆ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min (by rintro _ ⟨j, hj, rfl⟩; exact mem_closedBall_zero_iff.mpr (hu j hj).le)
      (convex_closedBall (0 : ℂ) 1)
  have ⟨j₀, hj₀⟩ := hs
  refine ⟨fStar, hfStar_val, hfStar_hull hs, hhull_sub, le_antisymm
    ((ContinuousMap.norm_le fStar zero_le_one).mpr fun z ↦
      mem_closedBall_zero_iff.mp ((hfStar_hull hs).trans hhull_sub ⟨z, rfl⟩))
    ((hu j₀ hj₀).symm.trans_le
      ((hfStar_val j₀ hj₀) ▸ ContinuousMap.norm_coe_le_norm fStar (ξ j₀)))⟩

/-- **Dugundji extremal attainment of the Lebesgue constant**: for a nonempty finite set of
pairwise distinct nodes `ξ : ι → K` on compact `K ⊆ ℂ`, Dugundji's convex-hull extension yields
`fStar : C(K, ℂ)` with range in `convexHull ℝ (u '' s)`, `‖fStar‖ = 1`, and
`‖nodalProjCLM s ξ φ fStar‖ = Set.supNormOn K (lebesgueFunction s φ)`. -/
theorem exists_dugundji_extremal_for_nodalProjCLM {ι : Type*} {K : Set ℂ} [CompactSpace K]
    {s : Finset ι} (hs : s.Nonempty) {ξ : ι → K} (hξ : Set.InjOn ξ s) (φ : ι → ℂ[X]) :
    ∃ (zStar : ℂ) (u : ι → ℂ) (fStar : C(K, ℂ)), zStar ∈ K ∧
      lebesgueFunction s φ zStar = Set.supNormOn K (lebesgueFunction s φ) ∧
      (∀ j ∈ s, ‖u j‖ = 1) ∧ (∀ j ∈ s, fStar (ξ j) = u j) ∧
      Set.range fStar ⊆ convexHull ℝ (u '' (s : Set ι)) ∧ ‖fStar‖ = 1 ∧
      ‖nodalProjCLM s ξ φ fStar‖ = Set.supNormOn K (lebesgueFunction s φ) := by
  have ⟨j₀, _⟩ := hs
  obtain ⟨zStar, u, hzStar, hzStar_eq, hu, _, hmul⟩ :=
    exists_lebesgue_maximizer_and_unitTargets ⟨(ξ j₀).1, (ξ j₀).2⟩ s φ
  obtain ⟨fStar, hfStar_val, hfStar_hull, _, hfStar_norm⟩ :=
    exists_dugundji_unitCircle_extension hs hξ hu
  obtain ⟨_, hnorm_eq⟩ := nodalProj_eval_and_norm_at_maximizer s hξ φ hzStar hzStar_eq hmul
    hfStar_val hfStar_norm
  exact ⟨zStar, u, fStar, hzStar, hzStar_eq, hu, hfStar_val, hfStar_hull, hfStar_norm, hnorm_eq⟩

/-- Positive witness: constant degree-`0` nodal projection at node `0` on
`Metric.closedBall (0 : ℂ) 1` has operator norm `1`. -/
theorem norm_nodalProjCLM_const_closedBall :
    ‖nodalProjCLM (Finset.univ : Finset (Fin 1))
      (fun _ ↦ (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : Metric.closedBall (0 : ℂ) 1))
      (fun _ ↦ 1)‖ = 1 := by
  let ξ : Fin 1 → Metric.closedBall (0 : ℂ) 1 :=
    fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hξ : Set.InjOn ξ (Finset.univ : Finset (Fin 1)) := fun i _ j _ _ ↦ Subsingleton.elim i j
  rw [norm_nodalProjCLM_eq_supNormOn Finset.univ hξ (fun _ ↦ 1),
    show lebesgueFunction (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) = fun _ ↦ (1 : ℝ) from
      funext fun z ↦ by simp [lebesgueFunction_def],
    Set.supNormOn_const ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (1 : ℝ), norm_one]

/-- Negative witness: the operator norm `‖nodalProjCLM s ξ φ‖` strictly disagrees with
`Set.supNormOn K (lebesgueFunction s φ)` when `Set.InjOn ξ s` fails. -/
theorem norm_nodalProjCLM_ne_supNormOn_of_not_injOn :
    let K : Set ℂ := Metric.closedBall 0 1
    let ξ : Fin 2 → K := fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let φ : Fin 2 → ℂ[X] := fun i ↦ if i = 0 then 1 else -1
    ‖nodalProjCLM Finset.univ ξ φ‖ ≠ Set.supNormOn K (lebesgueFunction Finset.univ φ) := by
  intro K ξ φ
  have hL0 : nodalProjCLM Finset.univ ξ φ = 0 := by
    ext f z; simp [nodalProjCLM_apply, Fin.sum_univ_two, φ, ξ]
  have hsup : Set.supNormOn K (lebesgueFunction Finset.univ φ) = 2 := by
    rw [show lebesgueFunction (Finset.univ : Finset (Fin 2)) φ = fun _ ↦ (2 : ℝ) from
        funext fun z ↦ by simp [lebesgueFunction_def, Fin.sum_univ_two, φ]; norm_num,
      Set.supNormOn_const ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (2 : ℝ)]
    norm_num
  rw [hL0, norm_zero, hsup]; norm_num

end Papers.arxiv_2311_06511
end

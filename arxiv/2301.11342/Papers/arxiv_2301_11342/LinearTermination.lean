module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Stefan Leue, Tobias Sutter,
   "A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks",
   arXiv:2301.11342 (v1), https://arxiv.org/abs/2301.11342v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2301_11342.ProblemFormulation
public import TauCeti.Geometry.Neuromanifold.MLP.Linear

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Termination of Counterexample-Guided Repair for Linear Constraints

This module formalizes Sections 4.3, 5.3, and Appendix A.3 of Boetius, Leue, and Sutter
(`arXiv:2301.11342v1`) under standard Lean axioms, proving finite termination and optimality
of counterexample-guided repair (CGR) for robust optimisation problems with linear constraints.

## Main declarations

* Polyhedral extreme-point and linear-program minimiser lemmas:
  `Papers.arxiv_2301_11342.isCompact_iff_isBounded_of_isConvexPolyhedron`,
  `Papers.arxiv_2301_11342.finite_extremePoints_of_isConvexPolyhedron`,
  `Papers.arxiv_2301_11342.convexHull_extremePoints_eq_of_isCompact_of_isConvexPolyhedron`,
  `Papers.arxiv_2301_11342.exists_extremePoint_isMinOn_of_isAffineReal`,
  `Papers.arxiv_2301_11342.active_min_vertex_face_nonempty_and_mem_convexHull`.
* Termination and optimality for linear constraints:
  `Papers.arxiv_2301_11342.lin_term_step_bound`,
  `Papers.arxiv_2301_11342.lin_term_no_infinite_run`,
  `Papers.arxiv_2301_11342.lin_term_terminating_run_bound_and_optimality`,
  `Papers.arxiv_2301_11342.lin_term_exists_terminating_run`,
  `Papers.arxiv_2301_11342.lin_term_vertex_tiebreak_step_bound`.
* Model specializations:
  `Papers.arxiv_2301_11342.linearRegressionNet`, `Papers.arxiv_2301_11342.linearSvmNet`,
  `Papers.arxiv_2301_11342.deepLinearNet`, and their termination corollaries.
* Finite-vertex and 1D-interval reductions and quadratic-programming formulation:
  `Papers.arxiv_2301_11342.linear_verif_iff_forall_extremePoints`,
  `Papers.arxiv_2301_11342.linear_verif_Icc_iff_endpoints`,
  `Papers.arxiv_2301_11342.linear_repair_feasibleSet_eq_finite_vertices`,
  `Papers.arxiv_2301_11342.mseObjective`.

## Source correspondence

* Section 4.1, Proposition 4.1, Appendix A.1:
  `cgr_terminating_run_optimality`, `cgr_global_terminating_run_optimality`.
* Section 4.3, Theorem 4.3, Equation (12), Appendix A.3, Equation (24):
  `lin_term_step_bound` (establishing `< 2 ^ |vert(X)|` non-terminating steps for arbitrary global
  minimisers of `V_N` via pigeonhole on active minimising vertex faces, without requiring vertex
  tie-breaking), `lin_term_vertex_tiebreak_step_bound` (`≤ |vert(X)|` steps under vertex
  tie-breaking), `lin_term_no_infinite_run`, `lin_term_terminating_run_bound_and_optimality`,
  `lin_term_exists_terminating_run`, and specializations to linear regression, linear SVMs, and
  deep linear networks (`TauCeti.Neuromanifold.MLPSpec.linear`).
* Section 5.3: `linear_verif_iff_forall_extremePoints`,
  `linear_verif_Icc_iff_endpoints`, `linear_repair_feasibleSet_eq_finite_vertices`,
  `linear_repair_feasibleSet_Icc_eq_endpoints`, and `convexOn_mseObjective`.

## Formalization Notes

* Appendix A.3 (`main.tex:2089-2093`): the intermediate proof claim `x^{(N)} ∈ vert(X_φ)` fails
  without vertex tie-breaking (`README.md#formalization-notes` §2; counterexample in
  `SpecificationsAndErrata.lean`);
  Theorem 4.3 is proved unconditionally via `active_min_vertex_face_nonempty_and_mem_convexHull`.
* Section 4.3 (`main.tex:1092-1107`): `lin_term_exists_terminating_run` explicitly assumes
  non-emptiness of `X_φ`, feasibility of `R`, and existence of `CR_k` local minimisers on feasible
  steps (all implicitly assumed in Algorithm 1), whereas `lin_term_no_infinite_run` and
  `lin_term_terminating_run_bound_and_optimality` require none of these existence hypotheses
  (sharpness witnesses in `SpecificationsAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2301_11342

/-! ### Affine Functions and Convex Combinations -/

/-- The sum of two real-valued affine functions is affine. -/
theorem isAffineReal_add {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineReal f) (hg : IsAffineReal g) :
    IsAffineReal (fun x => f x + g x) := by
  obtain ⟨Lf, cf, hLf⟩ := isAffineReal_iff.mp hf
  obtain ⟨Lg, cg, hLg⟩ := isAffineReal_iff.mp hg
  refine isAffineReal_iff.mpr ⟨Lf + Lg, cf + cg, fun x => ?_⟩
  simp only [LinearMap.add_apply, hLf x, hLg x]
  ring

/-- A scalar multiple of a real-valued affine function is affine. -/
theorem isAffineReal_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) {f : E → ℝ}
    (hf : IsAffineReal f) :
    IsAffineReal (fun x => c * f x) := by
  obtain ⟨L, d, hL⟩ := isAffineReal_iff.mp hf
  refine isAffineReal_iff.mpr ⟨c • L, c * d, fun x => ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, hL x]
  ring

/-- A finite sum of real-valued affine functions is affine. -/
theorem isAffineReal_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsAffineReal (f i)) :
    IsAffineReal (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using IsAffineReal.const (0 : ℝ)
  | @insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact isAffineReal_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate projection `x ↦ x i` on `ℝ^n` is affine. -/
theorem isAffineReal_proj {n : ℕ} (i : Fin n) :
    IsAffineReal (fun x : Fin n → ℝ => x i) := by
  refine isAffineReal_iff.mpr ⟨LinearMap.proj i, 0, fun x => ?_⟩
  simp only [LinearMap.proj_apply, add_zero]

/-- Composing a coordinatewise affine map `E → ℝ^m` with an affine function `ℝ^m → ℝ` yields
an affine function `E → ℝ`. -/
theorem IsAffineReal.comp_pi {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {fSat : (Fin m → ℝ) → ℝ} {net : E → (Fin m → ℝ)}
    (hf : IsAffineReal fSat) (hnet : ∀ j : Fin m, IsAffineReal (fun x => net x j)) :
    IsAffineReal (fun x => fSat (net x)) := by
  classical
  obtain ⟨L, c, hL⟩ := isAffineReal_iff.mp hf
  let e : Fin m → (Fin m → ℝ) := fun j i => if j = i then 1 else 0
  have hfun : (fun x => fSat (net x)) =
      fun x => (∑ j : Fin m, L (e j) * net x j) + c := by
    funext x
    rw [hL (net x)]
    conv_lhs => rw [pi_eq_sum_univ (net x)]
    rw [map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hfun]
  exact isAffineReal_add
    (isAffineReal_sum Finset.univ fun j _ => isAffineReal_smul _ (hnet j))
    (IsAffineReal.const c)

/-- An affine real-valued function commutes with affine combinations of unit total weight. -/
theorem IsAffineReal.apply_sum_smul {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {h : E → ℝ} (hh : IsAffineReal h) (w : ι → ℝ) (hw : ∑ i : ι, w i = 1) (z : ι → E) :
    h (∑ i : ι, w i • z i) = ∑ i : ι, w i * h (z i) := by
  obtain ⟨L, c, hL⟩ := isAffineReal_iff.mp hh
  simp only [hL, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, one_mul]

/-- If an affine real-valued function takes a constant value on `S`, it takes the same value on
`convexHull ℝ S`. -/
theorem IsAffineReal.eq_of_eq_on_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hh : IsAffineReal h) {S : Set E} {c : ℝ}
    (hS : ∀ v ∈ S, h v = c) (x : E) (hx : x ∈ convexHull ℝ S) :
    h x = c := by
  obtain ⟨ι, _, w, z, _, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  rw [hh.apply_sum_smul w hw₁ z]
  simp only [fun i => hS (z i) (hz i), ← Finset.sum_mul, hw₁, one_mul]

/-- If an affine real-valued function is bounded below by `c` on `S`, it is bounded below by `c`
on `convexHull ℝ S`. -/
theorem IsAffineReal.le_of_le_on_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hh : IsAffineReal h) {S : Set E} {c : ℝ}
    (hS : ∀ v ∈ S, c ≤ h v) (x : E) (hx : x ∈ convexHull ℝ S) :
    c ≤ h x := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  rw [hh.apply_sum_smul w hw₁ z]
  calc
    c = (∑ i : ι, w i) * c := by rw [hw₁, one_mul]
    _ = ∑ i : ι, w i * c := Finset.sum_mul _ _ _
    _ ≤ ∑ i : ι, w i * h (z i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hS (z i) (hz i)) (hw₀ i)

/-- If an affine real-valued function is non-negative at a point `x ∈ convexHull ℝ S`, then it is
non-negative at some point `v ∈ S`. -/
theorem IsAffineReal.exists_mem_nonneg_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hh : IsAffineReal h) {S : Set E} {x : E}
    (hx : x ∈ convexHull ℝ S) (hnonneg : 0 ≤ h x) :
    ∃ v ∈ S, 0 ≤ h v := by
  by_contra! hneg
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hsum_ne : ∑ i : ι, w i ≠ 0 := by rw [hw₁]; exact one_ne_zero
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hi₀_pos : 0 < w i₀ := (hw₀ i₀).lt_of_ne' hi₀
  have hterm_nonpos : ∀ i : ι, w i * h (z i) ≤ 0 := fun i =>
    mul_nonpos_of_nonneg_of_nonpos (hw₀ i) (hneg (z i) (hz i)).le
  have hterm_neg : w i₀ * h (z i₀) < 0 :=
    mul_neg_of_pos_of_neg hi₀_pos (hneg (z i₀) (hz i₀))
  have hsum_neg : ∑ i : ι, w i * h (z i) < 0 := by
    have hle : -(w i₀ * h (z i₀)) ≤ ∑ i : ι, -(w i * h (z i)) :=
      Finset.single_le_sum (fun i _ => neg_nonneg.2 (hterm_nonpos i)) (Finset.mem_univ i₀)
    rw [Finset.sum_neg_distrib] at hle
    linarith
  rw [hh.apply_sum_smul w hw₁ z] at hnonneg
  linarith

/-! ### Polyhedral Extreme-Point and Linear-Program Minimiser Lemmas -/

/-- A convex polyhedron in a finite-dimensional real normed space is compact if and only if it is
bounded. -/
theorem isCompact_iff_isBounded_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hpoly : TauCeti.IsConvexPolyhedron X) :
    IsCompact X ↔ Bornology.IsBounded X := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  exact ⟨fun h => h.2, fun h => ⟨hpoly.isClosed, h⟩⟩

/-- Every convex polyhedron has finitely many extreme points, since extreme points are uniquely
determined by their active inequality sets. -/
theorem finite_extremePoints_of_isConvexPolyhedron {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {X : Set E} (hpoly : TauCeti.IsConvexPolyhedron X) :
    (Set.extremePoints ℝ X).Finite := by
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hpoly
  let f : Fin n → Module.Dual ℝ E := fun i => -(g i).contLinear.toLinearMap
  let c : Fin n → ℝ := fun i => g i 0
  have h_eq : {x : E | ∀ i, g i x ≤ 0} = TauCeti.polyhedron f c := by
    ext x
    rw [Set.mem_ofPred_eq, TauCeti.mem_polyhedron]
    refine forall_congr' fun i => ?_
    have hval : (g i).contLinear x = g i x - g i 0 := by
      simpa using (g i).contLinear_apply_vsub x 0
    have hfval : f i x = -((g i).contLinear x) := rfl
    have hcval : c i = g i 0 := rfl
    rw [hfval, hcval, hval]
    constructor <;> intro h <;> linarith
  rw [h_eq]
  let act : Set.extremePoints ℝ (TauCeti.polyhedron f c) → Set (Fin n) :=
    fun x => TauCeti.activeSet f c x.1
  have h_inj : Function.Injective act := by
    intro x₁ x₂ hact
    apply Subtype.ext
    have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp x₁.2).2
    have hsub : x₁.1 - x₂.1 = 0 := by
      refine hker (x₁.1 - x₂.1) fun j hj => ?_
      have hj₂ : j ∈ TauCeti.activeSet f c x₂.1 := by
        change j ∈ act x₂
        rw [← hact]
        exact hj
      rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hj₂, sub_self]
    exact sub_eq_zero.mp hsub
  have hfin_dom : Finite (Set.extremePoints ℝ (TauCeti.polyhedron f c)) :=
    Finite.of_injective act h_inj
  exact Set.toFinite _

/-- A compact convex polyhedron equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq_of_isCompact_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcomp : IsCompact X) (hpoly : TauCeti.IsConvexPolyhedron X) :
    convexHull ℝ (Set.extremePoints ℝ X) = X := by
  have hfin : (Set.extremePoints ℝ X).Finite := finite_extremePoints_of_isConvexPolyhedron hpoly
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ X)) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints hcomp hpoly.convex

/-- Every real-valued affine function on a non-empty compact convex polyhedron attains its global
minimum at an extreme point. -/
theorem exists_extremePoint_isMinOn_of_isAffineReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hne : X.Nonempty) (hcomp : IsCompact X)
    (hpoly : TauCeti.IsConvexPolyhedron X) {h : E → ℝ} (hh : IsAffineReal h) :
    ∃ v ∈ Set.extremePoints ℝ X, IsMinOn h X v := by
  have hfin : (Set.extremePoints ℝ X).Finite := finite_extremePoints_of_isConvexPolyhedron hpoly
  have hhull : convexHull ℝ (Set.extremePoints ℝ X) = X :=
    convexHull_extremePoints_eq_of_isCompact_of_isConvexPolyhedron hcomp hpoly
  have hvne : (Set.extremePoints ℝ X).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, convexHull_empty] at hhull
    exact hne.ne_empty hhull.symm
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image (Set.extremePoints ℝ X) h hfin hvne
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [← hhull] at hx
  exact hh.le_of_le_on_convexHull hmin x hx

/-- If an affine real-valued function `h` attains its global minimum on a compact convex polyhedron
`X` at `xStar ∈ X`, then the active minimising vertex face `{v ∈ extremePoints ℝ X | h v = h xStar}`
is non-empty and contains `xStar` in its convex hull. -/
theorem active_min_vertex_face_nonempty_and_mem_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcomp : IsCompact X) (hpoly : TauCeti.IsConvexPolyhedron X)
    {h : E → ℝ} (hh : IsAffineReal h) {xStar : E}
    (hx : xStar ∈ X) (hmin : IsMinOn h X xStar) :
    {v ∈ Set.extremePoints ℝ X | h v = h xStar}.Nonempty ∧
      xStar ∈ convexHull ℝ {v ∈ Set.extremePoints ℝ X | h v = h xStar} := by
  classical
  have hhull : convexHull ℝ (Set.extremePoints ℝ X) = X :=
    convexHull_extremePoints_eq_of_isCompact_of_isConvexPolyhedron hcomp hpoly
  have hx_hull : xStar ∈ convexHull ℝ {v ∈ Set.extremePoints ℝ X | h v = h xStar} := by
    rw [← hhull] at hx
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
    have hsum_eq : h (∑ i : ι, w i • z i) = ∑ i : ι, w i * h (z i) :=
      hh.apply_sum_smul w hw₁ z
    have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ w i * (h (z i) - h (∑ j : ι, w j • z j)) := fun i _ =>
      mul_nonneg (hw₀ i) (sub_nonneg.2 (hmin (extremePoints_subset (hz i))))
    have hdiff_sum : ∑ i ∈ (Finset.univ : Finset ι),
        w i * (h (z i) - h (∑ j : ι, w j • z j)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hsum_eq,
        sub_self]
    have hzero : ∀ i : ι, w i * (h (z i) - h (∑ j : ι, w j • z j)) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum i (Finset.mem_univ i)
    let ι' := {i : ι // w i ≠ 0}
    let w' : ι' → ℝ := fun i => w i.1
    let z' : ι' → E := fun i => z i.1
    have hw'₁ : ∑ i : ι', w' i = 1 := by
      have hsub : ∑ i : ι', w i.1 = ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i :=
        (Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) w).symm
      rw [hsub, Finset.sum_filter_ne_zero, hw₁]
    have hz' : ∀ i : ι', z' i ∈ {v ∈ Set.extremePoints ℝ X | h v = h (∑ j : ι, w j • z j)} :=
      fun i => ⟨hz i.1, sub_eq_zero.1 ((mul_eq_zero.1 (hzero i.1)).resolve_left i.2)⟩
    have hx' : ∑ i : ι', w' i • z' i = ∑ i : ι, w i • z i := by
      have hsub : ∑ i : ι', w i.1 • z i.1 =
          ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i • z i :=
        (Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _) (fun i => w i • z i)).symm
      rw [hsub]
      refine Finset.sum_filter_of_ne fun i _ hne => ?_
      intro hw0
      exact hne (by simp [hw0])
    exact mem_convexHull_of_exists_fintype w' z' (fun i => hw₀ i.1) hw'₁ hz' hx'
  refine ⟨?_, hx_hull⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, convexHull_empty] at hx_hull
  exact Set.notMem_empty xStar hx_hull

/-- Corollary of the active minimising vertex face lemma: if `xStar ∈ X` minimises `h` on `X`
and another affine function `h'` satisfies `0 ≤ h' xStar`, then some extreme point `v` of `X`
simultaneously satisfies `h v = h xStar` and `0 ≤ h' v`. -/
theorem exists_extremePoint_eq_min_and_nonneg_of_isMinOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcomp : IsCompact X) (hpoly : TauCeti.IsConvexPolyhedron X)
    {h h' : E → ℝ} (hh : IsAffineReal h) (hh' : IsAffineReal h') {xStar : E}
    (hx : xStar ∈ X) (hmin : IsMinOn h X xStar) (hnonneg : 0 ≤ h' xStar) :
    ∃ v ∈ Set.extremePoints ℝ X, h v = h xStar ∧ 0 ≤ h' v := by
  obtain ⟨_, hx_hull⟩ :=
    active_min_vertex_face_nonempty_and_mem_convexHull hcomp hpoly hh hx hmin
  obtain ⟨v, ⟨hv_ext, hv_eq⟩, hv_nonneg⟩ :=
    hh'.exists_mem_nonneg_of_mem_convexHull hx_hull hnonneg
  exact ⟨v, hv_ext, hv_eq, hv_nonneg⟩

/-! ### Optimality on Termination and Termination for Linear Constraints -/

/-- Whenever counterexample-guided repair terminates after `nBar` iterations, the final iterate
`θ (nBar - 1)` satisfies the property and is a local minimiser of the repair problem. -/
theorem cgr_terminating_run_optimality {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} (hf : IsSatisfactionFunction R.property R.fSat)
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  obtain ⟨hnBar, hstep, _, hstop⟩ := isCgrTerminatingRun_iff.mp hterm
  have hk_lt : nBar - 1 < nBar := by omega
  obtain ⟨hcr, hv⟩ := (isCgrStepSequence_iff.mp hstep) (nBar - 1) hk_lt
  have hmod : ModelsProperty (R.net (θ (nBar - 1))) R.property :=
    (modelsProperty_iff_isGlobalMinV_nonneg hf hv).mpr hstop
  have hfeas : θ (nBar - 1) ∈ repairFeasibleSet R :=
    (mem_repairFeasibleSet_iff_modelsProperty hf).mpr hmod
  have hxs : ∀ i : Fin (nBar - 1), x i.1 ∈ R.property.inputSet := fun i =>
    (isGlobalMinV_iff.mp ((isCgrStepSequence_iff.mp hstep) i.1 (by omega)).2).1
  have hsub : repairFeasibleSet R ⊆ crFeasibleSet R (fun i : Fin (nBar - 1) => x i.1) :=
    repairFeasibleSet_subset_crFeasibleSet R hxs
  have hloc : IsLocalMinOn R.objective (repairFeasibleSet R) (θ (nBar - 1)) :=
    (isLocalMinCR_iff.mp hcr).2.filter_mono (nhdsWithin_mono _ hsub)
  exact ⟨hmod, isRepairLocalMin_iff.mpr ⟨hfeas, hloc⟩⟩

/-- Whenever counterexample-guided repair with global `CR_k` minimisers terminates after `nBar`
iterations, the final iterate `θ (nBar - 1)` satisfies the property and is a global minimiser of
the repair problem. -/
theorem cgr_global_terminating_run_optimality {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} (hf : IsSatisfactionFunction R.property R.fSat)
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrGlobalTerminatingRun R θ x nBar) :
    ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairGlobalMin R (θ (nBar - 1)) := by
  obtain ⟨hnBar, hstep, _, hstop⟩ := hterm
  have hk_lt : nBar - 1 < nBar := by omega
  obtain ⟨hcr, hv⟩ := hstep (nBar - 1) hk_lt
  have hmod : ModelsProperty (R.net (θ (nBar - 1))) R.property :=
    (modelsProperty_iff_isGlobalMinV_nonneg hf hv).mpr hstop
  have hfeas : θ (nBar - 1) ∈ repairFeasibleSet R :=
    (mem_repairFeasibleSet_iff_modelsProperty hf).mpr hmod
  have hxs : ∀ i : Fin (nBar - 1), x i.1 ∈ R.property.inputSet := fun i =>
    (isGlobalMinV_iff.mp (hstep i.1 (by omega)).2).1
  have hsub : repairFeasibleSet R ⊆ crFeasibleSet R (fun i : Fin (nBar - 1) => x i.1) :=
    repairFeasibleSet_subset_crFeasibleSet R hxs
  have hglob : IsMinOn R.objective (repairFeasibleSet R) (θ (nBar - 1)) :=
    (isGlobalMinCR_iff.mp hcr).2.of_subset hsub
  exact ⟨hmod, isRepairGlobalMin_iff.mpr ⟨hfeas, hglob⟩⟩

private theorem lin_term_feasible_step_bound {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    (hfeas : ∀ k < K, θ k ∈ crFeasibleSet R (fun i : Fin k => x i.1))
    (hv : ∀ k < K, IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k))
    (hneg : ∀ k < K, R.fSat (R.net (θ k) (x k)) < 0) :
    K < 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card := by
  classical
  let hfin := finite_extremePoints_of_isConvexPolyhedron hpoly
  let V : Finset (Fin n → ℝ) := hfin.toFinset
  let F : Fin K → Finset (Fin n → ℝ) := fun k =>
    V.filter (fun v => R.fSat (R.net (θ k.1) v) = R.fSat (R.net (θ k.1) (x k.1)))
  have hF_nonempty : ∀ k : Fin K, (F k).Nonempty := by
    intro k
    obtain ⟨hx_in, hx_min⟩ := isGlobalMinV_iff.mp (hv k.1 k.2)
    obtain ⟨v, hv_ext, hv_eq⟩ :=
      (active_min_vertex_face_nonempty_and_mem_convexHull hcomp hpoly (haff (θ k.1))
        hx_in hx_min).1
    exact ⟨v, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hv_ext, hv_eq⟩⟩
  have hF_mem : ∀ k : Fin K, F k ∈ V.powerset.erase ∅ := by
    intro k
    refine Finset.mem_erase.mpr ⟨(hF_nonempty k).ne_empty, ?_⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ V)
  let F_sub : Fin K → {S : Finset (Fin n → ℝ) // S ∈ V.powerset.erase ∅} :=
    fun k => ⟨F k, hF_mem k⟩
  have hF_inj : Function.Injective F_sub := by
    intro a b hab
    have hFeq : F a = F b := congrArg Subtype.val hab
    have hlt_contra : ∀ {p q : Fin K}, p.1 < q.1 → F p = F q → False := by
      intro p q hpq hFpq
      have hq_feas : 0 ≤ R.fSat (R.net (θ q.1) (x p.1)) :=
        (mem_crFeasibleSet_iff.mp (hfeas q.1 q.2)) ⟨p.1, hpq⟩
      obtain ⟨hx_in, hx_min⟩ := isGlobalMinV_iff.mp (hv p.1 p.2)
      obtain ⟨v, hv_ext, hv_eq_p, hv_nonneg_q⟩ :=
        exists_extremePoint_eq_min_and_nonneg_of_isMinOn hcomp hpoly
          (haff (θ p.1)) (haff (θ q.1)) hx_in hx_min hq_feas
      have hv_mem_p : v ∈ F p :=
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hv_ext, hv_eq_p⟩
      have hv_mem_q : v ∈ F q := hFpq ▸ hv_mem_p
      have hv_eq_q : R.fSat (R.net (θ q.1) v) = R.fSat (R.net (θ q.1) (x q.1)) :=
        (Finset.mem_filter.mp hv_mem_q).2
      have hq_neg : R.fSat (R.net (θ q.1) (x q.1)) < 0 := hneg q.1 q.2
      linarith
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hlt_contra hlt hFeq)
    · exact Fin.ext heq
    · exact False.elim (hlt_contra hgt hFeq.symm)
  have hcard : K ≤ (V.powerset.erase ∅).card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective F_sub hF_inj
  have herase : (V.powerset.erase ∅).card = 2 ^ V.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset V), Finset.card_powerset]
  have hpow : 1 ≤ 2 ^ V.card := Nat.one_le_two_pow
  change K < 2 ^ V.card
  omega

/-- Strict upper bound `K < 2 ^ |vert(X_φ)|` on the number of non-terminating CGR steps for
linear constraints on a compact convex polyhedron, without assuming vertex tie-breaking. -/
theorem lin_term_step_bound {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    (hstep : IsCgrStepSequence R θ x K)
    (hneg : ∀ k < K, R.fSat (R.net (θ k) (x k)) < 0) :
    K < 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card :=
  lin_term_feasible_step_bound hcomp hpoly haff
    (fun k hk => (isLocalMinCR_iff.mp ((isCgrStepSequence_iff.mp hstep) k hk).1).1)
    (fun k hk => ((isCgrStepSequence_iff.mp hstep) k hk).2) hneg

/-- Strict upper bound `K < 2 ^ |vert(X_φ)|` on the number of non-terminating CGR steps when
using global minimisers of `CR_k`. -/
theorem lin_term_global_step_bound {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    (hstep : IsCgrGlobalStepSequence R θ x K)
    (hneg : ∀ k < K, R.fSat (R.net (θ k) (x k)) < 0) :
    K < 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card :=
  lin_term_feasible_step_bound hcomp hpoly haff
    (fun k hk => (isGlobalMinCR_iff.mp (hstep k hk).1).1)
    (fun k hk => (hstep k hk).2) hneg

/-- Counterexample-guided repair cannot run infinitely on a repair problem with affine constraints
over a compact convex polyhedron. -/
theorem lin_term_no_infinite_run {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x))) :
    ¬ ∃ θ x, IsCgrInfiniteRun R θ x := by
  rintro ⟨θ, x, hrun⟩
  let K := 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card
  have hlt := lin_term_step_bound hcomp hpoly haff (hrun.isCgrStepSequence K)
    (fun k _ => ((isCgrInfiniteRun_iff.mp hrun) k).2.2)
  exact lt_irrefl K hlt

/-- Counterexample-guided repair with global `CR_k` minimisers cannot run infinitely on a repair
problem with affine constraints over a compact convex polyhedron. -/
theorem lin_term_no_global_infinite_run {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x))) :
    ¬ ∃ θ x, IsCgrGlobalInfiniteRun R θ x := by
  rintro ⟨θ, x, hrun⟩
  let K := 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card
  have hlt := lin_term_global_step_bound hcomp hpoly haff (K := K)
    (fun k _ => ⟨(hrun k).1, (hrun k).2.1⟩) (fun k _ => (hrun k).2.2)
  exact lt_irrefl K hlt

/-- Any terminating CGR run for linear constraints on a compact convex polyhedron terminates in at
most `2 ^ |vert(X_φ)|` steps and returns a feasible local minimiser of `R`. -/
theorem lin_term_terminating_run_bound_and_optimality {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card ∧
      ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  obtain ⟨hnBar, hstep, hneg, _⟩ := isCgrTerminatingRun_iff.mp hterm
  have hstep' : IsCgrStepSequence R θ x (nBar - 1) :=
    isCgrStepSequence_iff.mpr fun k hk => (isCgrStepSequence_iff.mp hstep) k (by omega)
  have hbound : nBar - 1 < 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card :=
    lin_term_step_bound hcomp hpoly haff hstep' fun k hk => hneg k (by omega)
  obtain ⟨hmod, hopt⟩ := cgr_terminating_run_optimality hf hterm
  exact ⟨by omega, hmod, hopt⟩

/-- Any terminating CGR run with global `CR_k` minimisers for linear constraints on a compact
convex polyhedron terminates in at most `2 ^ |vert(X_φ)|` steps and returns a feasible global
minimiser of `R`. -/
theorem lin_term_global_terminating_run_bound_and_optimality {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrGlobalTerminatingRun R θ x nBar) :
    nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card ∧
      ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairGlobalMin R (θ (nBar - 1)) := by
  have hnBar : 1 ≤ nBar := hterm.1
  have hstep' : IsCgrGlobalStepSequence R θ x (nBar - 1) :=
    fun k hk => hterm.2.1 k (by omega)
  have hbound : nBar - 1 < 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card :=
    lin_term_global_step_bound hcomp hpoly haff hstep' fun k hk => hterm.2.2.1 k (by omega)
  obtain ⟨hmod, hopt⟩ := cgr_global_terminating_run_optimality hf hterm
  exact ⟨by omega, hmod, hopt⟩

/-- Existence of a terminating CGR run: if `X_φ` is a non-empty compact convex polyhedron, `R` is
feasible, and every feasible subproblem `CR_k` admits a local minimiser, then there exists a CGR
execution terminating in at most `2 ^ |vert(X_φ)|` steps with a verified network. -/
theorem lin_term_exists_terminating_run {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hne : R.property.inputSet.Nonempty)
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    (hfeas : (repairFeasibleSet R).Nonempty)
    (hmin_cr : ∀ (k : ℕ) (xs : Fin k → (Fin n → ℝ)),
      (∀ i, xs i ∈ R.property.inputSet) → (crFeasibleSet R xs).Nonempty →
      ∃ θ₀, IsLocalMinCR R xs θ₀) :
    ∃ nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card,
      ∃ θ x, IsCgrTerminatingRun R θ x nBar ∧
        ModelsProperty (R.net (θ (nBar - 1))) R.property := by
  classical
  let seq : ℕ → Θ × {z : Fin n → ℝ // z ∈ R.property.inputSet} :=
    WellFounded.fix Nat.lt_wfRel.wf fun k prev =>
      let xs : Fin k → (Fin n → ℝ) := fun i => (prev i.1 i.2).2.1
      have hxs : ∀ i : Fin k, xs i ∈ R.property.inputSet := fun i => (prev i.1 i.2).2.2
      have hcr_ne : (crFeasibleSet R xs).Nonempty :=
        hfeas.mono (repairFeasibleSet_subset_crFeasibleSet R hxs)
      have hθ_ex : ∃ θ₀, IsLocalMinCR R xs θ₀ := hmin_cr k xs hxs hcr_ne
      let θk : Θ := Classical.choose hθ_ex
      have hv_ex : ∃ v ∈ Set.extremePoints ℝ R.property.inputSet,
          IsMinOn (fun z => R.fSat (R.net θk z)) R.property.inputSet v :=
        exists_extremePoint_isMinOn_of_isAffineReal hne hcomp hpoly (haff θk)
      let vk : Fin n → ℝ := Classical.choose hv_ex
      have hvk_spec := Classical.choose_spec hv_ex
      ⟨θk, ⟨vk, extremePoints_subset hvk_spec.1⟩⟩
  let θ : ℕ → Θ := fun k => (seq k).1
  let x : ℕ → (Fin n → ℝ) := fun k => (seq k).2.1
  have hstep_all : ∀ k : ℕ, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) ∧
      IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k) := by
    intro k
    have hfix : seq k =
        (let xs : Fin k → (Fin n → ℝ) := fun i => (seq i.1).2.1
         have hxs : ∀ i : Fin k, xs i ∈ R.property.inputSet := fun i => (seq i.1).2.2
         have hcr_ne : (crFeasibleSet R xs).Nonempty :=
           hfeas.mono (repairFeasibleSet_subset_crFeasibleSet R hxs)
         have hθ_ex : ∃ θ₀, IsLocalMinCR R xs θ₀ := hmin_cr k xs hxs hcr_ne
         let θk : Θ := Classical.choose hθ_ex
         have hv_ex : ∃ v ∈ Set.extremePoints ℝ R.property.inputSet,
             IsMinOn (fun z => R.fSat (R.net θk z)) R.property.inputSet v :=
           exists_extremePoint_isMinOn_of_isAffineReal hne hcomp hpoly (haff θk)
         let vk : Fin n → ℝ := Classical.choose hv_ex
         have hvk_spec := Classical.choose_spec hv_ex
         ⟨θk, ⟨vk, extremePoints_subset hvk_spec.1⟩⟩) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf _ k
    have hθ_eq : θ k = Classical.choose (hmin_cr k (fun i : Fin k => x i.1)
        (fun i => (seq i.1).2.2)
        (hfeas.mono (repairFeasibleSet_subset_crFeasibleSet R (fun i => (seq i.1).2.2)))) :=
      congrArg Prod.fst hfix
    have hθ_spec : IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) := by
      rw [hθ_eq]
      exact Classical.choose_spec _
    have hx_eq : x k = Classical.choose
        (exists_extremePoint_isMinOn_of_isAffineReal hne hcomp hpoly (haff (θ k))) := by
      have h2 : (seq k).2 = _ := congrArg Prod.snd hfix
      have h3 := congrArg Subtype.val h2
      simpa only [x, θ, hθ_eq] using h3
    have hv_spec : IsGlobalMinV (R.net (θ k)) R.property R.fSat (x k) := by
      rw [hx_eq]
      have hspec := Classical.choose_spec
        (exists_extremePoint_isMinOn_of_isAffineReal hne hcomp hpoly (haff (θ k)))
      exact isGlobalMinV_iff.mpr ⟨extremePoints_subset hspec.1, hspec.2⟩
    exact ⟨hθ_spec, hv_spec⟩
  have hstop_ex : ∃ k : ℕ, 0 ≤ R.fSat (R.net (θ k) (x k)) := by
    by_contra! hneg
    exact lin_term_no_infinite_run hcomp hpoly haff
      ⟨θ, x, isCgrInfiniteRun_iff.mpr fun k => ⟨(hstep_all k).1, (hstep_all k).2, hneg k⟩⟩
  let k₀ := Nat.find hstop_ex
  let nBar := k₀ + 1
  have hterm : IsCgrTerminatingRun R θ x nBar := by
    refine isCgrTerminatingRun_iff.mpr ⟨Nat.le_add_left 1 k₀, ?_, ?_, ?_⟩
    · exact isCgrStepSequence_iff.mpr fun k _ => hstep_all k
    · intro k hk
      have hk_lt : k < k₀ := by omega
      exact lt_of_not_ge (Nat.find_min hstop_ex hk_lt)
    · simpa only [nBar, Nat.add_sub_cancel] using Nat.find_spec hstop_ex
  obtain ⟨hbound, hmod, _⟩ :=
    lin_term_terminating_run_bound_and_optimality hf hcomp hpoly haff hterm
  exact ⟨nBar, hbound, θ, x, hterm, hmod⟩

/-- Existence of a terminating CGR run under topological coercivity: if `R.objective` is
continuous, `θ ↦ R.fSat (R.net θ x)` is continuous for each `x ∈ X_φ`, and `R` admits a feasible
point with a compact objective sublevel set, then a terminating CGR run exists. -/
theorem lin_term_exists_terminating_run_of_compact_sublevel {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} {R : RepairProblem Θ n m}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hne : R.property.inputSet.Nonempty)
    (hcomp : IsCompact R.property.inputSet)
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    (haff : ∀ θ' : Θ, IsAffineReal (fun x => R.fSat (R.net θ' x)))
    (hobj_cont : Continuous R.objective)
    (hcon_cont : ∀ x ∈ R.property.inputSet, Continuous (fun θ => R.fSat (R.net θ x)))
    (hsub : ∃ θ₀ ∈ repairFeasibleSet R, IsCompact {θ | R.objective θ ≤ R.objective θ₀}) :
    ∃ nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card,
      ∃ θ x, IsCgrTerminatingRun R θ x nBar ∧
        ModelsProperty (R.net (θ (nBar - 1))) R.property := by
  obtain ⟨θ₀, hθ₀_feas, hsub_comp⟩ := hsub
  refine lin_term_exists_terminating_run hf hne hcomp hpoly haff ⟨θ₀, hθ₀_feas⟩ ?_
  intro k xs hxs _
  have hcr_closed : IsClosed (crFeasibleSet R xs) := by
    have heq : crFeasibleSet R xs = ⋂ i : Fin k, {θ | 0 ≤ R.fSat (R.net θ (xs i))} := by
      ext θ
      simp only [mem_crFeasibleSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hcon_cont (xs i) (hxs i))
  let S : Set Θ := crFeasibleSet R xs ∩ {θ | R.objective θ ≤ R.objective θ₀}
  have hS_comp : IsCompact S := hsub_comp.inter_left hcr_closed
  have hθ₀_S : θ₀ ∈ S := ⟨repairFeasibleSet_subset_crFeasibleSet R hxs hθ₀_feas,
    show R.objective θ₀ ≤ R.objective θ₀ from le_rfl⟩
  obtain ⟨θ_star, hθ_star_S, hθ_star_min⟩ :=
    hS_comp.exists_isMinOn ⟨θ₀, hθ₀_S⟩ hobj_cont.continuousOn
  have hglob : IsGlobalMinCR R xs θ_star := by
    refine isGlobalMinCR_iff.mpr ⟨hθ_star_S.1, fun θ hθ => ?_⟩
    by_cases hle : R.objective θ ≤ R.objective θ₀
    · exact hθ_star_min ⟨hθ, hle⟩
    · exact (hθ_star_min hθ₀_S).trans (lt_of_not_ge hle).le
  exact ⟨θ_star, hglob.isLocalMinCR⟩

/-- Under vertex tie-breaking (`∀ k < K, x k ∈ extremePoints ℝ X_φ`), the number of
non-terminating CGR steps is at most `|vert(X_φ)|`. -/
theorem lin_term_vertex_tiebreak_step_bound {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m}
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    (hstep : IsCgrStepSequence R θ x K)
    (hneg : ∀ k < K, R.fSat (R.net (θ k) (x k)) < 0)
    (hvert : ∀ k < K, x k ∈ Set.extremePoints ℝ R.property.inputSet) :
    K ≤ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card := by
  let hfin := finite_extremePoints_of_isConvexPolyhedron hpoly
  let V : Finset (Fin n → ℝ) := hfin.toFinset
  let f : Fin K → V := fun k => ⟨x k.1, hfin.mem_toFinset.mpr (hvert k.1 k.2)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hxeq : x a.1 = x b.1 := congrArg Subtype.val hab
    have hlt_contra : ∀ {p q : Fin K}, p.1 < q.1 → x p.1 = x q.1 → False := by
      intro p q hpq hpq_eq
      have hq_cr : θ q.1 ∈ crFeasibleSet R (fun i : Fin q.1 => x i.1) :=
        (isLocalMinCR_iff.mp ((isCgrStepSequence_iff.mp hstep) q.1 q.2).1).1
      have hq_nonneg : 0 ≤ R.fSat (R.net (θ q.1) (x p.1)) :=
        (mem_crFeasibleSet_iff.mp hq_cr) ⟨p.1, hpq⟩
      rw [hpq_eq] at hq_nonneg
      exact not_lt_of_ge hq_nonneg (hneg q.1 q.2)
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hlt_contra hlt hxeq)
    · exact Fin.ext heq
    · exact False.elim (hlt_contra hgt hxeq.symm)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj

/-- Under vertex tie-breaking, any terminating CGR run stops in at most `|vert(X_φ)| + 1` steps. -/
theorem lin_term_vertex_tiebreak_terminating_run_bound {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} {R : RepairProblem Θ n m}
    (hpoly : TauCeti.IsConvexPolyhedron R.property.inputSet)
    {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar)
    (hvert : ∀ k < nBar - 1, x k ∈ Set.extremePoints ℝ R.property.inputSet) :
    nBar ≤ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card + 1 := by
  obtain ⟨hnBar, hstep, hneg, _⟩ := isCgrTerminatingRun_iff.mp hterm
  have hstep' : IsCgrStepSequence R θ x (nBar - 1) :=
    isCgrStepSequence_iff.mpr fun k hk => (isCgrStepSequence_iff.mp hstep) k (by omega)
  have hbound : nBar - 1 ≤ (finite_extremePoints_of_isConvexPolyhedron hpoly).toFinset.card :=
    lin_term_vertex_tiebreak_step_bound hpoly hstep' (fun k hk => hneg k (by omega)) hvert
  omega

/-! ### Specializations to Linear Regression, Linear SVMs, and Deep Linear Networks -/

/-- A scalar linear regression model `x ↦ ∑ i, w_i x_i + b` as a network `ℝ^n → ℝ^1`. -/
def linearRegressionNet {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (x : Fin n → ℝ) : Fin 1 → ℝ :=
  fun _ => (∑ i, θ.1 i * x i) + θ.2

/-- Unfolding lemma for `linearRegressionNet`. -/
theorem linearRegressionNet_def {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (x : Fin n → ℝ) :
    linearRegressionNet θ x = fun _ => (∑ i, θ.1 i * x i) + θ.2 := by rfl

/-- Coordinate evaluation of `linearRegressionNet`. -/
@[simp]
theorem linearRegressionNet_apply {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (x : Fin n → ℝ) (j : Fin 1) :
    linearRegressionNet θ x j = (∑ i, θ.1 i * x i) + θ.2 := by rfl

/-- A binary linear support vector machine (SVM) decision-score model `x ↦ ∑ i, w_i x_i + b`
as a network `ℝ^n → ℝ^1`. -/
def linearSvmNet {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (x : Fin n → ℝ) : Fin 1 → ℝ :=
  fun _ => (∑ i, θ.1 i * x i) + θ.2

/-- Unfolding lemma for `linearSvmNet`. -/
theorem linearSvmNet_def {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (x : Fin n → ℝ) :
    linearSvmNet θ x = fun _ => (∑ i, θ.1 i * x i) + θ.2 := by rfl

/-- Coordinate evaluation of `linearSvmNet`. -/
@[simp]
theorem linearSvmNet_apply {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (x : Fin n → ℝ) (j : Fin 1) :
    linearSvmNet θ x j = (∑ i, θ.1 i * x i) + θ.2 := by rfl

/-- A general multi-output affine model `x ↦ W x + b` as a network `ℝ^n → ℝ^m`. -/
def linearAffineNet {n m : ℕ} (θ : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (x : Fin n → ℝ) : Fin m → ℝ :=
  Matrix.mulVec θ.1 x + θ.2

/-- Unfolding lemma for `linearAffineNet`. -/
theorem linearAffineNet_def {n m : ℕ} (θ : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (x : Fin n → ℝ) :
    linearAffineNet θ x = Matrix.mulVec θ.1 x + θ.2 := by rfl

/-- Coordinate evaluation of `linearAffineNet`. -/
@[simp]
theorem linearAffineNet_apply {n m : ℕ} (θ : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ))
    (x : Fin n → ℝ) (j : Fin m) :
    linearAffineNet θ x j = (∑ i, θ.1 j i * x i) + θ.2 j := by rfl

/-- Realization of a deep linear network `TauCeti.Neuromanifold.MLPSpec.linear d` with input
dimension `n = d 0` and output dimension `m = d (Fin.last L)`. -/
def deepLinearNet {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    (θ : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).realize θ
      (fun i => x (i.cast
        ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) 0).trans hd0))) ∘
    Fin.cast
      ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last L)).trans hdm).symm

/-- Unfolding lemma for `deepLinearNet`. -/
theorem deepLinearNet_def {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    (θ : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters)
    (x : Fin n → ℝ) :
    deepLinearNet d hd0 hdm θ x =
      (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).realize θ
        (fun i => x (i.cast
          ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) 0).trans hd0))) ∘
      Fin.cast
        ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last L)).trans
          hdm).symm := by
  rfl

/-- Coordinate evaluation of `deepLinearNet`. -/
@[simp]
theorem deepLinearNet_apply {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    (θ : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters)
    (x : Fin n → ℝ) (j : Fin m) :
    deepLinearNet d hd0 hdm θ x j =
      (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).realize θ
        (fun i => x (i.cast
          ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) 0).trans hd0)))
        (j.cast
          ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last L)).trans
            hdm).symm) := by
  rfl

/-- Each coordinate of `linearRegressionNet θ` is an affine function of the input. -/
theorem isAffineReal_linearRegressionNet_coord {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (j : Fin 1) :
    IsAffineReal (fun x => linearRegressionNet θ x j) := by
  have hcoord : (fun x => linearRegressionNet θ x j) =
      fun x => (∑ i : Fin n, θ.1 i * x i) + θ.2 := rfl
  rw [hcoord]
  exact isAffineReal_add
    (isAffineReal_sum Finset.univ fun i _ => isAffineReal_smul (θ.1 i) (isAffineReal_proj i))
    (IsAffineReal.const θ.2)

/-- For any linear property `(φ, fSat)`, `x ↦ fSat (linearRegressionNet θ x)` is affine. -/
theorem isAffineReal_fSat_linearRegressionNet {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} (hlin : IsLinearProperty φ fSat)
    (θ : (Fin n → ℝ) × ℝ) :
    IsAffineReal (fun x => fSat (linearRegressionNet θ x)) :=
  (isLinearProperty_iff.mp hlin).2.2.comp_pi (isAffineReal_linearRegressionNet_coord θ)

/-- Counterexample-guided repair terminates (cannot run infinitely) when repairing a linear
regression model against a linear property with compact input set. -/
theorem linearRegression_no_infinite_run {n : ℕ}
    {R : RepairProblem ((Fin n → ℝ) × ℝ) n 1}
    (hnet : R.net = linearRegressionNet)
    (hlin : IsLinearProperty R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet) :
    ¬ ∃ θ x, IsCgrInfiniteRun R θ x := by
  refine lin_term_no_infinite_run hcomp (isLinearProperty_iff.mp hlin).2.1 fun θ => ?_
  rw [hnet]
  exact isAffineReal_fSat_linearRegressionNet hlin θ

/-- Step bound and optimality on termination when repairing a linear regression model against a
linear property with compact input set. -/
theorem linearRegression_terminating_run_bound_and_optimality {n : ℕ}
    {R : RepairProblem ((Fin n → ℝ) × ℝ) n 1}
    (hnet : R.net = linearRegressionNet)
    (hlin : IsLinearProperty R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet)
    {θ : ℕ → (Fin n → ℝ) × ℝ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron
        (isLinearProperty_iff.mp hlin).2.1).toFinset.card ∧
      ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  refine lin_term_terminating_run_bound_and_optimality (isLinearProperty_iff.mp hlin).1
    hcomp (isLinearProperty_iff.mp hlin).2.1 (fun θ' => ?_) hterm
  rw [hnet]
  exact isAffineReal_fSat_linearRegressionNet hlin θ'

/-- Each coordinate of `linearSvmNet θ` is an affine function of the input. -/
theorem isAffineReal_linearSvmNet_coord {n : ℕ} (θ : (Fin n → ℝ) × ℝ) (j : Fin 1) :
    IsAffineReal (fun x => linearSvmNet θ x j) :=
  isAffineReal_linearRegressionNet_coord θ j

/-- For any linear property `(φ, fSat)`, `x ↦ fSat (linearSvmNet θ x)` is affine. -/
theorem isAffineReal_fSat_linearSvmNet {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} (hlin : IsLinearProperty φ fSat)
    (θ : (Fin n → ℝ) × ℝ) :
    IsAffineReal (fun x => fSat (linearSvmNet θ x)) :=
  (isLinearProperty_iff.mp hlin).2.2.comp_pi (isAffineReal_linearSvmNet_coord θ)

/-- Counterexample-guided repair cannot run infinitely when repairing a linear SVM score model
against a linear property with compact input set. -/
theorem linearSvm_no_infinite_run {n : ℕ}
    {R : RepairProblem ((Fin n → ℝ) × ℝ) n 1}
    (hnet : R.net = linearSvmNet)
    (hlin : IsLinearProperty R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet) :
    ¬ ∃ θ x, IsCgrInfiniteRun R θ x := by
  refine lin_term_no_infinite_run hcomp (isLinearProperty_iff.mp hlin).2.1 fun θ => ?_
  rw [hnet]
  exact isAffineReal_fSat_linearSvmNet hlin θ

/-- Step bound and optimality on termination when repairing a linear SVM score model against a
linear property with compact input set. -/
theorem linearSvm_terminating_run_bound_and_optimality {n : ℕ}
    {R : RepairProblem ((Fin n → ℝ) × ℝ) n 1}
    (hnet : R.net = linearSvmNet)
    (hlin : IsLinearProperty R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet)
    {θ : ℕ → (Fin n → ℝ) × ℝ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron
        (isLinearProperty_iff.mp hlin).2.1).toFinset.card ∧
      ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  refine lin_term_terminating_run_bound_and_optimality (isLinearProperty_iff.mp hlin).1
    hcomp (isLinearProperty_iff.mp hlin).2.1 (fun θ' => ?_) hterm
  rw [hnet]
  exact isAffineReal_fSat_linearSvmNet hlin θ'

/-- Each coordinate of `linearAffineNet θ` is an affine function of the input. -/
theorem isAffineReal_linearAffineNet_coord {n m : ℕ}
    (θ : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) (j : Fin m) :
    IsAffineReal (fun x => linearAffineNet θ x j) := by
  have hcoord : (fun x => linearAffineNet θ x j) =
      fun x => (∑ i : Fin n, θ.1 j i * x i) + θ.2 j := by
    funext x
    rw [linearAffineNet_apply]
  rw [hcoord]
  exact isAffineReal_add
    (isAffineReal_sum Finset.univ fun i _ => isAffineReal_smul (θ.1 j i) (isAffineReal_proj i))
    (IsAffineReal.const (θ.2 j))

/-- For any linear property `(φ, fSat)`, `x ↦ fSat (linearAffineNet θ x)` is affine. -/
theorem isAffineReal_fSat_linearAffineNet {n m : ℕ} {φ : Property n m}
    {fSat : (Fin m → ℝ) → ℝ} (hlin : IsLinearProperty φ fSat)
    (θ : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :
    IsAffineReal (fun x => fSat (linearAffineNet θ x)) :=
  (isLinearProperty_iff.mp hlin).2.2.comp_pi (isAffineReal_linearAffineNet_coord θ)

/-- Each output coordinate of a deep linear network `TauCeti.Neuromanifold.MLPSpec.linear d`
is an affine function of the input. -/
theorem isAffineReal_deepLinearNet_coord {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    (θ : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters) (j : Fin m) :
    IsAffineReal (fun x => deepLinearNet d hd0 hdm θ x j) := by
  let hw0 : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).width 0 = n :=
    (congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) 0).trans hd0
  let hwm : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).width (Fin.last L) = m :=
    (congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last L)).trans hdm
  let M := (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).weightProduct
    (fun k => (θ k).1) (Fin.last L)
  let b := (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).realize θ 0
  let j' : Fin ((TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).width (Fin.last L)) :=
    j.cast hwm.symm
  have hcoord : (fun x => deepLinearNet d hd0 hdm θ x j) =
      fun x => (∑ i, M j' i * x (i.cast hw0)) + b j' := by
    funext x
    rw [deepLinearNet_apply, TauCeti.Neuromanifold.MLPSpec.realize_linear,
      Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  exact isAffineReal_add
    (isAffineReal_sum Finset.univ fun i _ =>
      isAffineReal_smul (M j' i) (isAffineReal_proj (i.cast hw0)))
    (IsAffineReal.const (b j'))

/-- For any deep linear network `TauCeti.Neuromanifold.MLPSpec.linear d` and any linear property
`(φ, fSat)`, the composite satisfaction function is affine in the network input. -/
theorem isAffineReal_fSat_deepLinearNet {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    (θ : (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters)
    {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    (hlin : IsLinearProperty φ fSat) :
    IsAffineReal (fun x : Fin n → ℝ =>
      fSat ((TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).realize θ
        (fun i => x (i.cast
          ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) 0).trans hd0))) ∘
        Fin.cast
          ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last L)).trans
            hdm).symm)) :=
  (isLinearProperty_iff.mp hlin).2.2.comp_pi (isAffineReal_deepLinearNet_coord d hd0 hdm θ)

/-- Counterexample-guided repair cannot run infinitely when repairing a deep linear network
against a linear property with compact input set. -/
theorem deepLinearNet_no_infinite_run {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    {R : RepairProblem (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters n m}
    (hnet : R.net = deepLinearNet d hd0 hdm)
    (hlin : IsLinearProperty R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet) :
    ¬ ∃ θ x, IsCgrInfiniteRun R θ x := by
  refine lin_term_no_infinite_run hcomp (isLinearProperty_iff.mp hlin).2.1 fun θ => ?_
  rw [hnet]
  exact isAffineReal_fSat_deepLinearNet d hd0 hdm θ hlin

/-- Step bound and optimality on termination when repairing a deep linear network against a linear
property with compact input set. -/
theorem deepLinearNet_terminating_run_bound_and_optimality {L n m : ℕ} (d : Fin (L + 1) → ℕ)
    (hd0 : d 0 = n) (hdm : d (Fin.last L) = m)
    {R : RepairProblem (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters n m}
    (hnet : R.net = deepLinearNet d hd0 hdm)
    (hlin : IsLinearProperty R.property R.fSat)
    (hcomp : IsCompact R.property.inputSet)
    {θ : ℕ → (TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d).Parameters}
    {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron
        (isLinearProperty_iff.mp hlin).2.1).toFinset.card ∧
      ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  refine lin_term_terminating_run_bound_and_optimality (isLinearProperty_iff.mp hlin).1
    hcomp (isLinearProperty_iff.mp hlin).2.1 (fun θ' => ?_) hterm
  rw [hnet]
  exact isAffineReal_fSat_deepLinearNet d hd0 hdm θ' hlin

/-! ### Finite-Vertex and 1D-Interval Reductions and Quadratic Programming -/

/-- Verification equivalence at extreme points: for a linear property `(φ, fSat)` with compact
input set and an affine network `net`, `net ⊨ φ` holds if and only if `0 ≤ fSat (net v)` at
every extreme point `v` of `φ.inputSet`. -/
theorem linear_verif_iff_forall_extremePoints {n m : ℕ}
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    (hlin : IsLinearProperty φ fSat) (hcomp : IsCompact φ.inputSet)
    (hnet : ∀ j : Fin m, IsAffineReal (fun x => net x j)) :
    ModelsProperty net φ ↔ ∀ v ∈ Set.extremePoints ℝ φ.inputSet, 0 ≤ fSat (net v) := by
  obtain ⟨hf, hpoly, hf_aff⟩ := isLinearProperty_iff.mp hlin
  rw [modelsProperty_iff_forall_fSat_nonneg hf]
  have hhull : convexHull ℝ (Set.extremePoints ℝ φ.inputSet) = φ.inputSet :=
    convexHull_extremePoints_eq_of_isCompact_of_isConvexPolyhedron hcomp hpoly
  have hcomp_aff : IsAffineReal (fun x => fSat (net x)) := hf_aff.comp_pi hnet
  constructor
  · intro h v hv
    exact h v (extremePoints_subset hv)
  · intro hv x hx
    rw [← hhull] at hx
    exact hcomp_aff.le_of_le_on_convexHull hv x hx

/-- A 1D closed interval input set `{x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b}` is a convex polyhedron. -/
theorem isConvexPolyhedron_inputSet_Icc (a b : ℝ) :
    TauCeti.IsConvexPolyhedron {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} := by
  have heq : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} =
      Set.pi Set.univ (fun _ : Fin 1 => Set.Icc a b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx i => Subsingleton.elim i 0 ▸ hx, fun hx => hx 0⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_pi_Icc (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)

/-- A 1D closed interval input set `{x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b}` is compact. -/
theorem isCompact_inputSet_Icc (a b : ℝ) :
    IsCompact {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} := by
  have heq : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} =
      Set.pi Set.univ (fun _ : Fin 1 => Set.Icc a b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx i => Subsingleton.elim i 0 ▸ hx, fun hx => hx 0⟩
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- For `a ≤ b`, the extreme points of `{x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b}` are precisely the
two endpoints `fun _ => a` and `fun _ => b`. -/
theorem extremePoints_inputSet_Icc {a b : ℝ} (hab : a ≤ b) :
    Set.extremePoints ℝ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} =
      {fun _ => a, fun _ => b} := by
  let S : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b}
  let xa : Fin 1 → ℝ := fun _ => a
  let xb : Fin 1 → ℝ := fun _ => b
  change Set.extremePoints ℝ S = {xa, xb}
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hxS : x ∈ S := extremePoints_subset hx
    have hxIcc : x 0 ∈ Set.Icc a b := hxS
    rcases hxIcc.1.eq_or_lt with ha_eq | ha_lt
    · left
      ext i
      rw [Subsingleton.elim i 0, ← ha_eq]
    · rcases hxIcc.2.eq_or_lt with hb_eq | hb_lt
      · right
        ext i
        rw [Subsingleton.elim i 0, hb_eq]
      · exfalso
        have hba : 0 < b - a := sub_pos.2 (ha_lt.trans hb_lt)
        let t : ℝ := (x 0 - a) / (b - a)
        have ht0 : 0 < t := div_pos (sub_pos.2 ha_lt) hba
        have ht1 : 0 < 1 - t := by
          have : t < 1 := (div_lt_one hba).2 (sub_lt_sub_right hb_lt a)
          linarith
        have hseg : x ∈ openSegment ℝ xa xb := by
          refine ⟨1 - t, t, ht1, ht0, sub_add_cancel 1 t, ?_⟩
          ext i
          rw [Subsingleton.elim i 0]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xa, xb, t]
          field_simp [hba.ne']
          ring
        have hxa_mem : xa ∈ S := ⟨le_rfl, hab⟩
        have hxb_mem : xb ∈ S := ⟨hab, le_rfl⟩
        have heq := (mem_extremePoints_iff_left.mp hx).2 xa hxa_mem xb hxb_mem hseg
        have h0 := congrFun heq 0
        simp only [xa] at h0
        linarith
  · rintro (rfl | rfl)
    · refine mem_extremePoints_iff_left.mpr ⟨⟨le_rfl, hab⟩, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
      obtain ⟨u, v, hu, hv, huv, hmix⟩ := hseg
      have h0 : u * x₁ 0 + v * x₂ 0 = a := by
        simpa [xa] using congrFun hmix 0
      have hx₁_ge : a ≤ x₁ 0 := hx₁.1
      have hx₂_ge : a ≤ x₂ 0 := hx₂.1
      have hsum : u * (x₁ 0 - a) + v * (x₂ 0 - a) = 0 := by
        linear_combination h0 - a * huv
      have he₁ : u * (x₁ 0 - a) = 0 := by
        nlinarith [mul_nonneg hu.le (sub_nonneg.2 hx₁_ge), mul_nonneg hv.le (sub_nonneg.2 hx₂_ge)]
      have hx₁_eq : x₁ 0 = a := sub_eq_zero.1 ((mul_eq_zero.1 he₁).resolve_left hu.ne')
      ext i
      rw [Subsingleton.elim i 0, hx₁_eq]
    · refine mem_extremePoints_iff_left.mpr ⟨⟨hab, le_rfl⟩, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
      obtain ⟨u, v, hu, hv, huv, hmix⟩ := hseg
      have h0 : u * x₁ 0 + v * x₂ 0 = b := by
        simpa [xb] using congrFun hmix 0
      have hx₁_le : x₁ 0 ≤ b := hx₁.2
      have hx₂_le : x₂ 0 ≤ b := hx₂.2
      have hsum : u * (b - x₁ 0) + v * (b - x₂ 0) = 0 := by
        linear_combination b * huv - h0
      have he₁ : u * (b - x₁ 0) = 0 := by
        nlinarith [mul_nonneg hu.le (sub_nonneg.2 hx₁_le), mul_nonneg hv.le (sub_nonneg.2 hx₂_le)]
      have hx₁_eq : x₁ 0 = b :=
        (sub_eq_zero.1 ((mul_eq_zero.1 he₁).resolve_left hu.ne')).symm
      ext i
      rw [Subsingleton.elim i 0, hx₁_eq]

/-- In dimension `n = 1`, verifying an affine network `net` on a closed interval `[a, b]` (`a ≤ b`)
against an affine satisfaction function reduces to checking the two endpoints `a` and `b`. -/
theorem linear_verif_Icc_iff_endpoints {m : ℕ}
    {net : (Fin 1 → ℝ) → (Fin m → ℝ)} {φ : Property 1 m} {fSat : (Fin m → ℝ) → ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hx : φ.inputSet = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b})
    (hf : IsSatisfactionFunction φ fSat)
    (hf_aff : IsAffineReal fSat)
    (hnet : ∀ j : Fin m, IsAffineReal (fun x => net x j)) :
    ModelsProperty net φ ↔
      0 ≤ fSat (net (fun _ => a)) ∧ 0 ≤ fSat (net (fun _ => b)) := by
  have hpoly : TauCeti.IsConvexPolyhedron φ.inputSet := by
    rw [hx]
    exact isConvexPolyhedron_inputSet_Icc a b
  have hcomp : IsCompact φ.inputSet := by
    rw [hx]
    exact isCompact_inputSet_Icc a b
  have hlin : IsLinearProperty φ fSat := isLinearProperty_iff.mpr ⟨hf, hpoly, hf_aff⟩
  rw [linear_verif_iff_forall_extremePoints hlin hcomp hnet, hx, extremePoints_inputSet_Icc hab]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- Finite-vertex reduction of the repair feasible set: for a finite family of linear properties
`φ : Fin M → Property n m` with compact input sets and an affine parameterised network `net`,
satisfying all properties is equivalent to finitely many constraints at the extreme points of the
input polyhedra. -/
theorem linear_repair_feasibleSet_eq_finite_vertices {Θ : Type*} {M n m : ℕ}
    {net : Θ → (Fin n → ℝ) → (Fin m → ℝ)}
    {φ : Fin M → Property n m} {fSat : Fin M → (Fin m → ℝ) → ℝ}
    (hlin : ∀ j : Fin M, IsLinearProperty (φ j) (fSat j))
    (hcomp : ∀ j : Fin M, IsCompact (φ j).inputSet)
    (hnet : ∀ (θ : Θ) (k : Fin m), IsAffineReal (fun x => net θ x k)) :
    {θ : Θ | ∀ j : Fin M, ModelsProperty (net θ) (φ j)} =
      {θ : Θ | ∀ (j : Fin M)
        (v : (finite_extremePoints_of_isConvexPolyhedron (hlin j).2.1).toFinset),
        0 ≤ fSat j (net θ v.1)} := by
  ext θ
  simp only [Set.mem_ofPred_eq, Subtype.forall, Set.Finite.mem_toFinset]
  exact forall_congr' fun j =>
    linear_verif_iff_forall_extremePoints (hlin j) (hcomp j) (hnet θ)

/-- 1D-interval reduction of the repair feasible set: for `M` linear properties in dimension `1`
whose input sets are closed intervals `[a j, b j]` (`a j ≤ b j`), satisfying all properties is
equivalent to `2 * M` endpoint constraints at `a j` and `b j`. -/
theorem linear_repair_feasibleSet_Icc_eq_endpoints {Θ : Type*} {M m : ℕ}
    {net : Θ → (Fin 1 → ℝ) → (Fin m → ℝ)}
    {φ : Fin M → Property 1 m} {fSat : Fin M → (Fin m → ℝ) → ℝ}
    {a b : Fin M → ℝ} (hab : ∀ j : Fin M, a j ≤ b j)
    (hx : ∀ j : Fin M, (φ j).inputSet = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (a j) (b j)})
    (hf : ∀ j : Fin M, IsSatisfactionFunction (φ j) (fSat j))
    (hf_aff : ∀ j : Fin M, IsAffineReal (fSat j))
    (hnet : ∀ (θ : Θ) (k : Fin m), IsAffineReal (fun x => net θ x k)) :
    {θ : Θ | ∀ j : Fin M, ModelsProperty (net θ) (φ j)} =
      {θ : Θ | ∀ j : Fin M,
        0 ≤ fSat j (net θ (fun _ => a j)) ∧ 0 ≤ fSat j (net θ (fun _ => b j))} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun j =>
    linear_verif_Icc_iff_endpoints (hab j) (hx j) (hf j) (hf_aff j) (hnet θ)

/-- Mean squared error (MSE) training loss for a scalar linear regression model on `D`
input-target pairs `(xs d, ys d)`. -/
noncomputable def mseObjective {D n : ℕ} (xs : Fin D → (Fin n → ℝ)) (ys : Fin D → ℝ)
    (θ : (Fin n → ℝ) × ℝ) : ℝ :=
  (∑ d : Fin D, (linearRegressionNet θ (xs d) 0 - ys d) ^ 2) / (D : ℝ)

/-- Unfolding lemma for `mseObjective`. -/
theorem mseObjective_def {D n : ℕ} (xs : Fin D → (Fin n → ℝ)) (ys : Fin D → ℝ)
    (θ : (Fin n → ℝ) × ℝ) :
    mseObjective xs ys θ =
      (∑ d : Fin D, (linearRegressionNet θ (xs d) 0 - ys d) ^ 2) / (D : ℝ) := by
  rfl

/-- The MSE objective of a linear regression model is convex in the parameters `(w, b)`. -/
theorem convexOn_mseObjective {D n : ℕ} (xs : Fin D → (Fin n → ℝ)) (ys : Fin D → ℝ) :
    ConvexOn ℝ Set.univ (mseObjective xs ys) := by
  have hterm : ∀ d : Fin D,
      ConvexOn ℝ Set.univ (fun θ : (Fin n → ℝ) × ℝ =>
        (linearRegressionNet θ (xs d) 0 - ys d) ^ 2) := by
    intro d
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab => ?_⟩
    let res : (Fin n → ℝ) × ℝ → ℝ := fun θ => linearRegressionNet θ (xs d) 0 - ys d
    have hlin_res : res (a • θ₁ + b • θ₂) = a * res θ₁ + b * res θ₂ := by
      have hsum : (∑ i : Fin n, (a * θ₁.1 i + b * θ₂.1 i) * xs d i) =
          a * (∑ i : Fin n, θ₁.1 i * xs d i) + b * (∑ i : Fin n, θ₂.1 i * xs d i) := by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
      change (∑ i : Fin n, (a * θ₁.1 i + b * θ₂.1 i) * xs d i) + (a * θ₁.2 + b * θ₂.2) - ys d =
        a * ((∑ i : Fin n, θ₁.1 i * xs d i) + θ₁.2 - ys d) +
          b * ((∑ i : Fin n, θ₂.1 i * xs d i) + θ₂.2 - ys d)
      rw [hsum]
      linear_combination (ys d) * hab
    change (res (a • θ₁ + b • θ₂)) ^ 2 ≤ a * (res θ₁) ^ 2 + b * (res θ₂) ^ 2
    rw [hlin_res]
    calc
      (a * res θ₁ + b * res θ₂) ^ 2
        ≤ (a * res θ₁ + b * res θ₂) ^ 2 + a * b * (res θ₁ - res θ₂) ^ 2 :=
          le_add_of_nonneg_right (by positivity)
      _ = (a + b) * (a * (res θ₁) ^ 2 + b * (res θ₂) ^ 2) := by ring
      _ = a * (res θ₁) ^ 2 + b * (res θ₂) ^ 2 := by rw [hab, one_mul]
  have hsum : ConvexOn ℝ Set.univ
      (fun θ : (Fin n → ℝ) × ℝ => ∑ d : Fin D, (linearRegressionNet θ (xs d) 0 - ys d) ^ 2) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    simpa only [smul_eq_mul] using (hterm d).2 trivial trivial ha hb hab
  have hdiv : mseObjective xs ys =
      fun θ => (D : ℝ)⁻¹ • ∑ d : Fin D, (linearRegressionNet θ (xs d) 0 - ys d) ^ 2 := by
    funext θ
    rw [mseObjective_def, div_eq_inv_mul, smul_eq_mul]
  rw [hdiv]
  exact hsum.smul (inv_nonneg.2 (Nat.cast_nonneg D))

/-- For any fixed input `x₀` and affine satisfaction function `fSat`, the constraint function
`θ ↦ fSat (linearRegressionNet θ x₀)` is affine in the parameters `θ = (w, b)`. -/
theorem isAffineReal_fSat_linearRegressionNet_param {n : ℕ}
    {fSat : (Fin 1 → ℝ) → ℝ} (hf_aff : IsAffineReal fSat) (x₀ : Fin n → ℝ) :
    IsAffineReal (fun θ : (Fin n → ℝ) × ℝ => fSat (linearRegressionNet θ x₀)) := by
  refine hf_aff.comp_pi fun _ => ?_
  let L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (∑ i : Fin n, x₀ i • (LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → ℝ) ℝ)) +
      LinearMap.snd ℝ (Fin n → ℝ) ℝ
  refine isAffineReal_iff.mpr ⟨L, 0, fun θ => ?_⟩
  simp only [linearRegressionNet_apply, L, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply,
    LinearMap.snd_apply, smul_eq_mul, zero_add, mul_comm, add_comm]

/-- For a finite family of 1D interval linear properties `[a j, b j]` (`a j ≤ b j`), the set of
feasible linear regression parameters `(w, b)` is a convex polyhedron cut out by `2 * M`
affine inequalities. -/
theorem isConvexPolyhedron_linearRegression_feasibleSet_Icc {M : ℕ}
    {φ : Fin M → Property 1 1} {fSat : Fin M → (Fin 1 → ℝ) → ℝ}
    {a b : Fin M → ℝ} (hab : ∀ j : Fin M, a j ≤ b j)
    (hx : ∀ j : Fin M, (φ j).inputSet = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (a j) (b j)})
    (hf : ∀ j : Fin M, IsSatisfactionFunction (φ j) (fSat j))
    (hf_aff : ∀ j : Fin M, IsAffineReal (fSat j)) :
    TauCeti.IsConvexPolyhedron
      {θ : (Fin 1 → ℝ) × ℝ | ∀ j : Fin M, ModelsProperty (linearRegressionNet θ) (φ j)} := by
  rw [linear_repair_feasibleSet_Icc_eq_endpoints hab hx hf hf_aff
    (fun θ => isAffineReal_linearRegressionNet_coord θ)]
  let mkAff : (Fin M → ℝ) → Fin M → ((Fin 1 → ℝ) × ℝ) →ᴬ[ℝ] ℝ := fun pt j =>
    let haff := isAffineReal_fSat_linearRegressionNet_param (hf_aff j) (fun _ => pt j)
    let L : ((Fin 1 → ℝ) × ℝ) →ₗ[ℝ] ℝ := -(Classical.choose (isAffineReal_iff.mp haff))
    let c : ℝ := -(Classical.choose (Classical.choose_spec (isAffineReal_iff.mp haff)))
    (L.toContinuousLinearMap).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ((Fin 1 → ℝ) × ℝ) c
  have hmkAff : ∀ (pt : Fin M → ℝ) (j : Fin M) (θ : (Fin 1 → ℝ) × ℝ),
      mkAff pt j θ = -(fSat j (linearRegressionNet θ (fun _ => pt j))) := by
    intro pt j θ
    let haff := isAffineReal_fSat_linearRegressionNet_param (hf_aff j) (fun _ : Fin 1 => pt j)
    have hspec := Classical.choose_spec (Classical.choose_spec (isAffineReal_iff.mp haff)) θ
    change (-(Classical.choose (isAffineReal_iff.mp haff))) θ +
      -(Classical.choose (Classical.choose_spec (isAffineReal_iff.mp haff))) =
      -(fSat j (linearRegressionNet θ (fun _ => pt j)))
    rw [LinearMap.neg_apply, hspec]
    ring
  have heq : {θ : (Fin 1 → ℝ) × ℝ | ∀ j : Fin M,
        0 ≤ fSat j (linearRegressionNet θ (fun _ => a j)) ∧
          0 ≤ fSat j (linearRegressionNet θ (fun _ => b j))} =
      {θ : (Fin 1 → ℝ) × ℝ | ∀ idx : Fin M ⊕ Fin M, Sum.elim (mkAff a) (mkAff b) idx θ ≤ 0} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, hmkAff,
      Left.neg_nonpos_iff, forall_and]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim (mkAff a) (mkAff b))

/-- Benchmark sanity check on a 1D interval regression property `([0, 2], [1, ∞))`:
`linearRegressionNet (w, b)` models the property iff `1 ≤ b` and `1 ≤ 2 * w + b`, so
`(w, b) = (1, 1)` satisfies the property while `(w, b) = (1, 0)` violates it. -/
theorem rmiInterval_modelsProperty_iff (w b : ℝ) :
    let φ : Property 1 1 := ⟨{x : Fin 1 → ℝ | x 0 ∈ Set.Icc 0 2}, {y : Fin 1 → ℝ | 1 ≤ y 0}⟩
    ModelsProperty (linearRegressionNet (fun _ => w, b)) φ ↔ 1 ≤ b ∧ 1 ≤ 2 * w + b := by
  intro φ
  let fSat : (Fin 1 → ℝ) → ℝ := fun y => y 0 - 1
  have hf : IsSatisfactionFunction φ fSat := by
    intro y
    change 1 ≤ y 0 ↔ 0 ≤ y 0 - 1
    exact sub_nonneg.symm
  have hf_aff : IsAffineReal fSat :=
    isAffineReal_add (isAffineReal_proj 0) (IsAffineReal.const (-1))
  rw [linear_verif_Icc_iff_endpoints (by norm_num : (0 : ℝ) ≤ 2) rfl hf hf_aff
    (isAffineReal_linearRegressionNet_coord _)]
  simp only [fSat, linearRegressionNet_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, mul_zero, zero_add, mul_comm, sub_nonneg]

end Papers.arxiv_2301_11342

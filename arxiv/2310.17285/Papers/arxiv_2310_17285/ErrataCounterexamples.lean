module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v1), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_17285.Convergence
public import «Papers».arxiv_2310_17285.Examples
public import «Papers».arxiv_2310_17285.ProblemSetup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Disproofs of Unqualified Statements (`arXiv:2310.17285v1`)

This module formalizes explicit counterexamples and direct universal disproofs on canonical
Euclidean carriers clarifying the exact boundary hypotheses required for four statements in
Alberto De Marchi, *Mixed-integer linearity in nonlinear optimization: a trust region approach*
(`arXiv:2310.17285v1`), verified under standard Lean axioms. See `Papers/arxiv-2310.17285/README.md`
(`## Formalization Notes`) for full discussion and sharp repaired theorems:

1. **Trust-region criticality sandwich inequality (`lem:noncritical`, `\eqref{eq:sandwich}`,
   `manuscript.tex:405-419`)**: When $\mathcal{I} \neq \emptyset$, scaling a global subproblem step
   $d_\delta$ by $\Delta / \delta \in (0, 1)$ can violate integrality $\bar{x} + (\Delta / \delta)
   d_\delta \in \mathcal{X}$. On the convex polyhedron `sandwichExPbar` (`I = {2}`) at `x̄ = 0`, we
   have $\Psi(0; 1/2) = 1/2 < 21/2 = \frac{1/2}{1} \Psi(0; 1)$.
2. **Partial Taylor quadratic upper bound without convexity (`lem:partialTaylor`,
   `manuscript.tex:605-630`)**: Taking an arbitrary nonempty compact set $\Omega \subseteq \dom f$
   without assuming convexity (or segment containment between $(u_1, z_1)$ and $(u_2, z_1)$) allows
   $\Omega = \{0, 1\} \subset \mathbb{R}$ (`I = ∅`) with $f(x) = -x^3 + \frac{3}{2} x^2$, where
   $f'(0) = f'(1) = 0$ gives `partialLipConst = 0` while $f(1) = 1/2 > 0$.
3. **Complementarity corner criticality condition (`manuscript.tex:386`)**: For $f(x) = -x_0 + x_2$
   on `compSet 1` (with polyhedral relaxation `compPbar 1`), $-\nabla f(\bar{x}_0) = (1, 0, -1)
   \notin (-\infty, 0]^3$ yet $\bar{x}_0 = (0, 0, 0)$ is critical (with $\Delta = 1$).
4. **Unqualified bounded trust-region radius and accumulation-point criticality
   (`lem:noncriticalBoundedRadius`, `thm:convergence2critical`,
   `manuscript.tex:839-846, 877-891`)**:
   On the convex polyhedron `noncriticalExPbar` (`I = {1}`), $x^\infty = (1/2, 0)$ is noncritical
   ($\Psi(x^\infty; \Delta) = 1 > 0$ for all $\Delta > 0$), yet Algorithm 1 with $\varepsilon = 0$
   and the fixed-parameter three-branch radius update `\eqref{eq:TRupdate}` (without a positive
   $\Delta_{\min}$ reset) generates $x^k = (1/2 - 2^{-(k+2)}, 0) \to x^\infty$ with
   $\Delta_k = 2^{-(k+3)} \to 0$ and $f(x^k) \to 0$.

## Main declarations

- `Papers.«arxiv-2310.17285».sandwichExIntIdx`, `Papers.«arxiv-2310.17285».sandwichExPbar`,
  `Papers.«arxiv-2310.17285».sandwichExSet`, `Papers.«arxiv-2310.17285».sandwichExObj`,
  `Papers.«arxiv-2310.17285».isConvexPolyhedron_sandwichExPbar`,
  `Papers.«arxiv-2310.17285».counterexample_sandwich_ineq`,
  `Papers.«arxiv-2310.17285».disproof_unqualified_sandwich_ineq`.
- `Papers.«arxiv-2310.17285».taylorExDomain`, `Papers.«arxiv-2310.17285».taylorExObj`,
  `Papers.«arxiv-2310.17285».hasBoundedIntVars_taylorExDomain`,
  `Papers.«arxiv-2310.17285».partialLipConst_taylorExObj`,
  `Papers.«arxiv-2310.17285».counterexample_partialTaylor_nonconvex`,
  `Papers.«arxiv-2310.17285».disproof_unqualified_partialTaylor`.
- `Papers.«arxiv-2310.17285».compCounterObj`,
  `Papers.«arxiv-2310.17285».counterexample_compSet_xbar0_critical`.
- `Papers.«arxiv-2310.17285».noncriticalExIntIdx`, `Papers.«arxiv-2310.17285».noncriticalExPbar`,
  `Papers.«arxiv-2310.17285».noncriticalExSet`, `Papers.«arxiv-2310.17285».noncriticalExObj`,
  `Papers.«arxiv-2310.17285».isConvexPolyhedron_noncriticalExPbar`,
  `Papers.«arxiv-2310.17285».counterexample_noncritical_bounded_radius_and_convergence`,
  `Papers.«arxiv-2310.17285».disproof_unqualified_noncriticalBoundedRadius`,
  `Papers.«arxiv-2310.17285».disproof_unqualified_convergence_to_critical`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v1`),
Section 2.2 (`manuscript.tex:386`), Lemma `\label{lem:noncritical}` (`\eqref{eq:sandwich}`,
`manuscript.tex:405-419`), Lemma `\label{lem:partialTaylor}` (`manuscript.tex:605-630`),
Lemma `\label{lem:noncriticalBoundedRadius}` (`manuscript.tex:839-846`), and
Theorem `\label{thm:convergence2critical}` (`manuscript.tex:877-891`).
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

private noncomputable def affCoord {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toContinuousAffineMap

private noncomputable def affConst {n : ℕ} (c : ℝ) : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) c

private lemma isConvexPolyhedron_of_aff_le {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Prop}
    (f g : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) (hp : ∀ x, p x ↔ f x ≤ g x) :
    TauCeti.IsConvexPolyhedron {x | p x} := by
  have hEq : {x | p x} = {x | (f - g) x ≤ 0} := by
    ext x
    simp [hp]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_le (f - g)

/-! ### 1. Counterexample to the criticality sandwich inequality (`lem:noncritical`) -/

section SandwichCounterexample

/-- Integer-constrained index set `I = {2}` in `ℝ³`. -/
def sandwichExIntIdx : Finset (Fin 3) := {2}

/-- Continuous polyhedral relaxation `{x ∈ ℝ³ | 0 ≤ x₀ ≤ 1, x₁ = x₂, 0 ≤ x₂ ≤ 1}`. -/
def sandwichExPbar : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = x 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

/-- Mixed-integer feasible set `sandwichExSet = mixedIntSet sandwichExPbar {2}`. -/
def sandwichExSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  mixedIntSet sandwichExPbar sandwichExIntIdx

/-- Linear objective `f(x) = -x₀ - 10 x₁ - 10 x₂` on `ℝ³`. -/
def sandwichExObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -x 0 - 10 * x 1 - 10 * x 2

private lemma mem_sandwichExSet_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ sandwichExSet ↔
      0 ≤ w 0 ∧ w 0 ≤ 1 ∧ ((w 1 = 0 ∧ w 2 = 0) ∨ (w 1 = 1 ∧ w 2 = 1)) := by
  rw [sandwichExSet, mem_mixedIntSet_iff]
  simp only [sandwichExPbar, Set.mem_ofPred_eq, sandwichExIntIdx, Finset.mem_singleton, forall_eq]
  refine ⟨fun ⟨⟨hw0, hw01, hw12, hw20, hw21⟩, ⟨z, hz⟩⟩ ↦ ?_,
    fun ⟨hw0, hw01, hdisj⟩ ↦ ?_⟩
  · have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz.trans_ge hw20
    have hz1 : z ≤ 1 := by
      rw [← hz] at hw21
      exact_mod_cast hw21
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [Int.cast_zero] at hz
      exact ⟨hw0, hw01, Or.inl ⟨hw12.trans hz.symm, hz.symm⟩⟩
    · simp only [Int.cast_one] at hz
      exact ⟨hw0, hw01, Or.inr ⟨hw12.trans hz.symm, hz.symm⟩⟩
  · rcases hdisj with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · exact ⟨⟨hw0, hw01, by rw [hw1, hw2], by simp [hw2], by simp [hw2]⟩, ⟨0, by simp [hw2]⟩⟩
    · exact ⟨⟨hw0, hw01, by rw [hw1, hw2], by simp [hw2], by simp [hw2]⟩, ⟨1, by simp [hw2]⟩⟩

/-- `sandwichExPbar` is a convex polyhedron. -/
theorem isConvexPolyhedron_sandwichExPbar : TauCeti.IsConvexPolyhedron sandwichExPbar := by
  have hEq : sandwichExPbar =
      {x | 0 ≤ x 0} ∩ ({x | x 0 ≤ 1} ∩ (({x | x 1 ≤ x 2} ∩ {x | x 2 ≤ x 1}) ∩
        ({x | 0 ≤ x 2} ∩ {x | x 2 ≤ 1}))) := by
    ext x
    simp [sandwichExPbar, le_antisymm_iff, and_assoc]
  rw [hEq]
  refine (isConvexPolyhedron_of_aff_le (affConst 0) (affCoord 0)
    fun _ ↦ by simp [affCoord, affConst]).inter
    ((isConvexPolyhedron_of_aff_le (affCoord 0) (affConst 1)
      fun _ ↦ by simp [affCoord, affConst]).inter
      (((isConvexPolyhedron_of_aff_le (affCoord 1) (affCoord 2) fun _ ↦ by simp [affCoord]).inter
        (isConvexPolyhedron_of_aff_le (affCoord 2) (affCoord 1) fun _ ↦ by simp [affCoord])).inter
        ((isConvexPolyhedron_of_aff_le (affConst 0) (affCoord 2)
          fun _ ↦ by simp [affCoord, affConst]).inter
          (isConvexPolyhedron_of_aff_le (affCoord 2) (affConst 1)
            fun _ ↦ by simp [affCoord, affConst]))))

/-- `sandwichExPbar` is closed. -/
theorem isClosed_sandwichExPbar : IsClosed sandwichExPbar :=
  isConvexPolyhedron_sandwichExPbar.isClosed

/-- `sandwichExPbar` is convex. -/
theorem convex_sandwichExPbar : Convex ℝ sandwichExPbar :=
  isConvexPolyhedron_sandwichExPbar.convex

/-- `sandwichExSet` satisfies `(A3)` (`HasBoundedIntVars`). -/
theorem hasBoundedIntVars_sandwichExSet :
    HasBoundedIntVars sandwichExIntIdx sandwichExSet := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_l1Norm _).trans ?_
  rw [l1Norm_def, Fin.sum_univ_three]
  have hx0 := hx.1
  simp only [sandwichExPbar, Set.mem_ofPred_eq] at hx0
  have h0 : |intPart sandwichExIntIdx x 0| = 0 := by simp [sandwichExIntIdx]
  have h1 : |intPart sandwichExIntIdx x 1| = 0 := by simp [sandwichExIntIdx]
  have h2 : |intPart sandwichExIntIdx x 2| ≤ 1 := by
    simp only [intPart_apply, sandwichExIntIdx, Finset.mem_singleton, ↓reduceIte, abs_le]
    constructor <;> linarith
  linarith

private lemma gradient_sandwichExObj (x : EuclideanSpace ℝ (Fin 3)) :
    gradient sandwichExObj x = WithLp.toLp 2 ![-1, -10, -10] := by
  have hfd : HasFDerivAt sandwichExObj
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![-1, -10, -10])) x := by
    have h0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h1 :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)
    refine (((h0.neg).sub (h1.const_mul 10)).sub (h2.const_mul 10)).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three,
      FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change -(v 0) - 10 * v 1 - 10 * v 2 = v 0 * -1 + v 1 * -10 + v 2 * -10
    ring
  rw [hfd.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

/-- `sandwichExObj` satisfies `(A1)` (`IsC1LocLipGrad`). -/
theorem isC1LocLipGrad_sandwichExObj : IsC1LocLipGrad sandwichExObj := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hcd : ContDiff ℝ 1 sandwichExObj :=
    ContDiff.add (ContDiff.add (ContDiff.neg (hcoord 0))
      (ContDiff.neg (contDiff_const.mul (hcoord 1))))
      (ContDiff.neg (contDiff_const.mul (hcoord 2)))
  refine ⟨hcd, ?_⟩
  rw [show gradient sandwichExObj = fun _ ↦ WithLp.toLp 2 ![-1, -10, -10] from
    funext gradient_sandwichExObj]
  exact LipschitzWith.const _ |>.locallyLipschitz

/-- `sandwichExObj` satisfies `(A2)` (`IsLinearInIntVars sandwichExIntIdx`). -/
theorem isLinearInIntVars_sandwichExObj :
    IsLinearInIntVars sandwichExIntIdx sandwichExObj := by
  refine ⟨fun x ↦ -x 0 - 10 * x 1, WithLp.toLp 2 ![0, 0, -10], fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · simp [sandwichExIntIdx]
  · ext i; fin_cases i <;> simp [sandwichExIntIdx]
  · simp only [sandwichExObj, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

/-- `0 ∈ sandwichExSet`. -/
theorem zero_mem_sandwichExSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ sandwichExSet :=
  mem_sandwichExSet_iff.mpr ⟨le_rfl, zero_le_one, Or.inl ⟨rfl, rfl⟩⟩

private lemma inner_sandwichExObj_zero_sub (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradient sandwichExObj 0, 0 - w⟫_ℝ = w 0 + 10 * w 1 + 10 * w 2 := by
  rw [gradient_sandwichExObj, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [zero_sub, PiLp.neg_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- `0` is not critical for `sandwichExObj` over `sandwichExSet`. -/
theorem not_isCritical_sandwichEx :
    ¬ IsCritical (plNormLInf 3 sandwichExIntIdx) sandwichExSet sandwichExObj 0 := by
  rintro ⟨Δ, hΔ, _, _, hcrit⟩
  have hle := (critMeasure_eq_zero_iff isClosed_sandwichExPbar hasBoundedIntVars_sandwichExSet
    (plNormLInf 3 sandwichExIntIdx) sandwichExObj zero_mem_sandwichExSet hΔ.le).mp hcrit
  set t : ℝ := min 1 Δ
  have ht : 0 < t := lt_min zero_lt_one hΔ
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![t, 0, 0]
  have hw : w ∈ sandwichExSet ∩ plClosedBall (plNormLInf 3 sandwichExIntIdx) 0 Δ := by
    refine ⟨mem_sandwichExSet_iff.mpr ⟨ht.le, min_le_left 1 Δ, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rw [mem_plClosedBall_iff, plNormLInf_apply, sub_zero, realInfNorm_le_iff hΔ.le]
    intro i hi
    fin_cases i
    · change |t| ≤ Δ
      rw [abs_of_pos ht]
      exact min_le_right 1 Δ
    · simp [w, hΔ.le]
    · exact absurd (by simp [sandwichExIntIdx]) hi
  have h0 := hle w hw
  rw [inner_sandwichExObj_zero_sub] at h0
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0
  linarith

/-- At radius `Δ = 1 / 2`, `critMeasure ... 0 (1 / 2) = 1 / 2`. -/
theorem critMeasure_sandwichEx_half :
    critMeasure (plNormLInf 3 sandwichExIntIdx) sandwichExSet sandwichExObj 0 (1 / 2) = 1 / 2 := by
  set p := plNormLInf 3 sandwichExIntIdx
  let wHalf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
  have hwHalf : wHalf ∈ sandwichExSet ∩ plClosedBall p 0 (1 / 2) := by
    refine ⟨mem_sandwichExSet_iff.mpr
      ⟨by simp [wHalf], by simp [wHalf]; norm_num, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rw [mem_plClosedBall_iff, plNormLInf_apply, sub_zero, realInfNorm_le_iff (by norm_num)]
    intro i hi
    fin_cases i
    · simp [wHalf]
    · simp [wHalf]
    · exact absurd (by simp [sandwichExIntIdx]) hi
  refine le_antisymm ?_ ?_
  · obtain ⟨w, ⟨hwX, hwB⟩, heq, _⟩ := exists_mem_critMeasure_eq isClosed_sandwichExPbar
      hasBoundedIntVars_sandwichExSet p sandwichExObj zero_mem_sandwichExSet
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change critMeasure p (mixedIntSet sandwichExPbar sandwichExIntIdx) sandwichExObj 0 (1 / 2) ≤
      1 / 2
    rw [heq, inner_sandwichExObj_zero_sub]
    rw [mem_plClosedBall_iff, plNormLInf_apply, sub_zero, realInfNorm_le_iff (by norm_num)] at hwB
    have hw0_le : |w 0| ≤ 1 / 2 := hwB 0 (by simp [sandwichExIntIdx])
    have hw1_le : |w 1| ≤ 1 / 2 := hwB 1 (by simp [sandwichExIntIdx])
    rcases mem_sandwichExSet_iff.mp hwX with ⟨_, _, ⟨hw1, hw2⟩ | ⟨hw1, _⟩⟩
    · rw [hw1, hw2]; linarith [(abs_le.mp hw0_le).2]
    · rw [hw1] at hw1_le; norm_num at hw1_le
  · have hge := inner_sub_le_critMeasure isClosed_sandwichExPbar hasBoundedIntVars_sandwichExSet
      p sandwichExObj hwHalf
    change 1 / 2 ≤
      critMeasure p (mixedIntSet sandwichExPbar sandwichExIntIdx) sandwichExObj 0 (1 / 2)
    rw [inner_sandwichExObj_zero_sub] at hge
    simp only [wHalf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hge
    linarith

/-- At radius `δ = 1`, `critMeasure ... 0 1 = 21`. -/
theorem critMeasure_sandwichEx_one :
    critMeasure (plNormLInf 3 sandwichExIntIdx) sandwichExSet sandwichExObj 0 1 = 21 := by
  set p := plNormLInf 3 sandwichExIntIdx
  let wOne : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hwOne : wOne ∈ sandwichExSet ∩ plClosedBall p 0 1 := by
    refine ⟨mem_sandwichExSet_iff.mpr ⟨zero_le_one, le_rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    rw [mem_plClosedBall_iff, plNormLInf_apply, sub_zero, realInfNorm_le_iff zero_le_one]
    intro i hi
    fin_cases i <;> simp [wOne]
  refine le_antisymm ?_ ?_
  · obtain ⟨w, ⟨hwX, _⟩, heq, _⟩ := exists_mem_critMeasure_eq isClosed_sandwichExPbar
      hasBoundedIntVars_sandwichExSet p sandwichExObj zero_mem_sandwichExSet zero_le_one
    change critMeasure p (mixedIntSet sandwichExPbar sandwichExIntIdx) sandwichExObj 0 1 ≤ 21
    rw [heq, inner_sandwichExObj_zero_sub]
    rcases mem_sandwichExSet_iff.mp hwX with ⟨_, hw01, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩ <;>
      rw [hw1, hw2] <;> linarith
  · have hge := inner_sub_le_critMeasure isClosed_sandwichExPbar hasBoundedIntVars_sandwichExSet
      p sandwichExObj hwOne
    change 21 ≤ critMeasure p (mixedIntSet sandwichExPbar sandwichExIntIdx) sandwichExObj 0 1
    rw [inner_sandwichExObj_zero_sub] at hge
    simp only [wOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hge
    linarith

/-- Full counterexample to the lower sandwich inequality `\eqref{eq:sandwich}` in
`lem:noncritical`: all standing hypotheses `(A1)`–`(A3)`, polyhedrality, closedness, convexity,
and noncriticality hold at `x̄ = 0`, yet at `δ = 1` and `Δ = 1 / 2 ∈ [0, 1]`,
`critMeasure ... 0 (1 / 2) = 1 / 2 < 21 / 2 = ((1 / 2) / 1) * critMeasure ... 0 1`. -/
theorem counterexample_sandwich_ineq :
    TauCeti.IsConvexPolyhedron sandwichExPbar ∧
    IsClosed sandwichExPbar ∧
    Convex ℝ sandwichExPbar ∧
    IsC1LocLipGrad sandwichExObj ∧
    IsLinearInIntVars sandwichExIntIdx sandwichExObj ∧
    HasBoundedIntVars sandwichExIntIdx sandwichExSet ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ sandwichExSet ∧
    ¬ IsCritical (plNormLInf 3 sandwichExIntIdx) sandwichExSet sandwichExObj 0 ∧
    critMeasure (plNormLInf 3 sandwichExIntIdx) sandwichExSet sandwichExObj 0 (1 / 2) <
      ((1 / 2 : ℝ) / 1) *
        critMeasure (plNormLInf 3 sandwichExIntIdx) sandwichExSet sandwichExObj 0 1 := by
  refine ⟨isConvexPolyhedron_sandwichExPbar, isClosed_sandwichExPbar, convex_sandwichExPbar,
    isC1LocLipGrad_sandwichExObj, isLinearInIntVars_sandwichExObj, hasBoundedIntVars_sandwichExSet,
    zero_mem_sandwichExSet, not_isCritical_sandwichEx, ?_⟩
  rw [critMeasure_sandwichEx_half, critMeasure_sandwichEx_one]
  norm_num

/-- Direct universal disproof of the unqualified lower sandwich inequality `\eqref{eq:sandwich}`
in `lem:noncritical` under all standing assumptions (`TauCeti.IsConvexPolyhedron`, `(A1)`–`(A3)`,
and noncriticality). -/
theorem disproof_unqualified_sandwich_ineq :
    ¬ ∀ (n : ℕ) (Pbar : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) (p : PLNorm n I)
        (f : EuclideanSpace ℝ (Fin n) → ℝ) (xbar : EuclideanSpace ℝ (Fin n)),
      TauCeti.IsConvexPolyhedron Pbar →
      IsC1LocLipGrad f →
      IsLinearInIntVars I f →
      HasBoundedIntVars I (mixedIntSet Pbar I) →
      xbar ∈ mixedIntSet Pbar I →
      ¬ IsCritical p (mixedIntSet Pbar I) f xbar →
      ∀ δ > 0, ∀ Δ ∈ Set.Icc 0 δ,
        (Δ / δ) * critMeasure p (mixedIntSet Pbar I) f xbar δ ≤
          critMeasure p (mixedIntSet Pbar I) f xbar Δ := by
  intro h
  have hle := h 3 sandwichExPbar sandwichExIntIdx (plNormLInf 3 sandwichExIntIdx)
    sandwichExObj 0 isConvexPolyhedron_sandwichExPbar isC1LocLipGrad_sandwichExObj
    isLinearInIntVars_sandwichExObj hasBoundedIntVars_sandwichExSet zero_mem_sandwichExSet
    not_isCritical_sandwichEx 1 zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
  exact not_le_of_gt counterexample_sandwich_ineq.2.2.2.2.2.2.2.2 hle

end SandwichCounterexample

/-! ### 2. Counterexample to `lem:partialTaylor` on nonconvex compact domains -/

section PartialTaylorCounterexample

/-- Two-point compact domain `Ω = {0, 1}` in `EuclideanSpace ℝ (Fin 1)`. -/
def taylorExDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {0, WithLp.toLp 2 ![1]}

/-- Smooth cubic objective `f(x) = -x₀³ + (3 / 2) x₀²` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def taylorExObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(x 0) ^ 3 + (3 / 2 : ℝ) * (x 0) ^ 2

/-- `taylorExDomain` is compact. -/
theorem isCompact_taylorExDomain : IsCompact taylorExDomain :=
  isCompact_singleton.insert _

/-- `taylorExDomain` is nonempty. -/
theorem nonempty_taylorExDomain : taylorExDomain.Nonempty :=
  ⟨0, by simp [taylorExDomain]⟩

private noncomputable def taylorExGrad (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-3 * (x 0) ^ 2 + 3 * x 0]

private lemma hasFDerivAt_taylorExObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt taylorExObj
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (taylorExGrad x)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hpow3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 3)
      (((3 : ℝ) * (x 0) ^ 2) • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
    simpa [Nat.cast_ofNat] using hproj.pow 3
  have hpow2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2)
      (((2 : ℝ) * x 0) • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
    simpa [Nat.cast_ofNat] using hproj.pow 2
  have hcomb := (hpow3.neg).add (hpow2.const_mul (3 / 2 : ℝ))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [taylorExObj]
  · ext v
    simp only [taylorExGrad, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero]
    change -(3 * (x 0) ^ 2 * v 0) + (3 / 2) * (2 * x 0 * v 0) =
      v 0 * (-3 * (x 0) ^ 2 + 3 * x 0)
    ring

private lemma gradient_taylorExObj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient taylorExObj x = taylorExGrad x := by
  rw [(hasFDerivAt_taylorExObj x).hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

private lemma locallyLipschitz_taylorExGrad : LocallyLipschitz taylorExGrad := by
  intro x₀
  let R : ℝ := ‖x₀‖ + 1
  let K : ℝ≥0 := ⟨6 * R + 3, by positivity⟩
  refine ⟨K, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hR : ∀ z ∈ Metric.ball x₀ 1, |z 0| ≤ R := fun z hz ↦ by
    have h0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hb : ‖z - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have htri : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
    dsimp [R]; linarith
  have hxR : |x 0| ≤ R := hR x hx
  have hyR : |y 0| ≤ R := hR y hy
  have hdist_grad : dist (taylorExGrad x) (taylorExGrad y) =
      |(-3 * (x 0) ^ 2 + 3 * x 0) - (-3 * (y 0) ^ 2 + 3 * y 0)| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [taylorExGrad, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs _
  have hfac : (-3 * (x 0) ^ 2 + 3 * x 0) - (-3 * (y 0) ^ 2 + 3 * y 0) =
      (-3 * (x 0 + y 0) + 3) * (x 0 - y 0) := by ring
  have hcoef : |-3 * (x 0 + y 0) + 3| ≤ (K : ℝ) := by
    calc |-3 * (x 0 + y 0) + 3|
        ≤ |-3 * (x 0 + y 0)| + |(3 : ℝ)| := abs_add_le _ _
      _ = 3 * |x 0 + y 0| + 3 := by
          rw [abs_mul, show |(-3 : ℝ)| = 3 by norm_num, show |(3 : ℝ)| = 3 by norm_num]
      _ ≤ 3 * (|x 0| + |y 0|) + 3 := by gcongr; exact abs_add_le _ _
      _ ≤ 3 * (R + R) + 3 := by linarith
      _ = (K : ℝ) := by change 3 * (R + R) + 3 = 6 * R + 3; ring
  have hcoord : |x 0 - y 0| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  rw [hdist_grad, hfac, abs_mul]
  exact mul_le_mul hcoef hcoord (abs_nonneg _) (by positivity)

/-- `taylorExObj` satisfies `(A1)` (`IsC1LocLipGrad`). -/
theorem isC1LocLipGrad_taylorExObj : IsC1LocLipGrad taylorExObj := by
  have hcont : Continuous
      (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (taylorExGrad x)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).continuous.comp
      locallyLipschitz_taylorExGrad.continuous
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcont, hasFDerivAt_taylorExObj⟩, ?_⟩
  rw [show gradient taylorExObj = taylorExGrad from funext gradient_taylorExObj]
  exact locallyLipschitz_taylorExGrad

/-- `taylorExObj` satisfies `(A2)` (`IsLinearInIntVars ∅`). -/
theorem isLinearInIntVars_taylorExObj :
    IsLinearInIntVars (∅ : Finset (Fin 1)) taylorExObj :=
  ⟨taylorExObj, 0, fun x ↦ by simp, by simp, fun x ↦ by simp⟩

/-- `gradient taylorExObj 0 = 0`. -/
theorem gradient_taylorExObj_zero : gradient taylorExObj 0 = 0 := by
  rw [gradient_taylorExObj]
  ext i; fin_cases i
  simp [taylorExGrad]

/-- `gradient taylorExObj (WithLp.toLp 2 ![1]) = 0`. -/
theorem gradient_taylorExObj_one : gradient taylorExObj (WithLp.toLp 2 ![1]) = 0 := by
  rw [gradient_taylorExObj]
  ext i; fin_cases i
  simp [taylorExGrad]

/-- Every difference quotient in the definition of `L` in `lem:partialTaylor` vanishes on
`taylorExDomain`, so `L = 0`. -/
theorem taylorEx_quotient_eq_zero {x₁ x₂ : EuclideanSpace ℝ (Fin 1)}
    (hx₁ : x₁ ∈ taylorExDomain) (hx₂ : x₂ ∈ taylorExDomain) :
    l1Norm (gradient taylorExObj x₁ - gradient taylorExObj x₂) /
      realInfNorm (∅ : Finset (Fin 1)) (x₁ - x₂) = 0 := by
  have hgrad : ∀ x ∈ taylorExDomain, gradient taylorExObj x = 0 := by
    rintro x (rfl | h1)
    · exact gradient_taylorExObj_zero
    · rw [Set.mem_singleton_iff.mp h1]; exact gradient_taylorExObj_one
  simp [hgrad x₁ hx₁, hgrad x₂ hx₂, l1Norm_def]

/-- `taylorExDomain` satisfies `(A3)` (`HasBoundedIntVars`) vacuously since `I = ∅`. -/
theorem hasBoundedIntVars_taylorExDomain :
    HasBoundedIntVars (∅ : Finset (Fin 1)) taylorExDomain := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  simp [show intPart (∅ : Finset (Fin 1)) x = 0 by ext i; simp]

/-- The partial Lipschitz constant `partialLipConst taylorExObj ∅ taylorExDomain` vanishes. -/
theorem partialLipConst_taylorExObj :
    partialLipConst taylorExObj (∅ : Finset (Fin 1)) taylorExDomain = 0 := by
  rw [partialLipConst_def]
  have hEq : partialLipQuotients taylorExObj (∅ : Finset (Fin 1)) taylorExDomain = {0} := by
    ext r
    simp only [mem_partialLipQuotients_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x₁, hx₁, x₂, hx₂, _, hr⟩ ↦ hr.trans (taylorEx_quotient_eq_zero hx₁ hx₂), ?_⟩
    rintro rfl
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    refine ⟨0, by simp [taylorExDomain], e1, by simp [taylorExDomain, e1], ?_, ?_⟩
    · intro h0
      have hle : |((0 : EuclideanSpace ℝ (Fin 1)) - e1) 0| ≤
          realInfNorm (∅ : Finset (Fin 1)) (0 - e1) :=
        abs_le_realInfNorm (I := ∅) (i := 0) (by simp)
      rw [h0] at hle
      simp [e1] at hle
      linarith
    · exact (taylorEx_quotient_eq_zero (by simp [taylorExDomain])
        (by simp [taylorExDomain, e1])).symm
  rw [hEq, csSup_singleton]

/-- Full counterexample to `lem:partialTaylor` on nonconvex compact domains: `taylorExDomain` is
nonempty and compact, `taylorExObj` satisfies `(A1)`–`(A3)` with `I = ∅`, the partial Lipschitz
constant is `partialLipConst taylorExObj ∅ taylorExDomain = 0`, yet the quadratic Taylor upper
bound fails strictly between `x₁ = 0` and `x₂ = (1)`. -/
theorem counterexample_partialTaylor_nonconvex :
    IsCompact taylorExDomain ∧
    taylorExDomain.Nonempty ∧
    IsC1LocLipGrad taylorExObj ∧
    IsLinearInIntVars (∅ : Finset (Fin 1)) taylorExObj ∧
    HasBoundedIntVars (∅ : Finset (Fin 1)) taylorExDomain ∧
    gradient taylorExObj 0 = 0 ∧
    gradient taylorExObj (WithLp.toLp 2 ![1]) = 0 ∧
    (∀ x₁ ∈ taylorExDomain, ∀ x₂ ∈ taylorExDomain,
      l1Norm (gradient taylorExObj x₁ - gradient taylorExObj x₂) /
        realInfNorm (∅ : Finset (Fin 1)) (x₁ - x₂) = 0) ∧
    partialLipConst taylorExObj (∅ : Finset (Fin 1)) taylorExDomain = 0 ∧
    taylorExObj (WithLp.toLp 2 ![1]) >
      taylorExObj 0 +
        ⟪gradient taylorExObj 0, WithLp.toLp 2 ![1] - 0⟫_ℝ +
        (partialLipConst taylorExObj (∅ : Finset (Fin 1)) taylorExDomain / 2) *
          (realInfNorm (∅ : Finset (Fin 1)) (WithLp.toLp 2 ![1] - 0)) ^ 2 := by
  refine ⟨isCompact_taylorExDomain, nonempty_taylorExDomain, isC1LocLipGrad_taylorExObj,
    isLinearInIntVars_taylorExObj, hasBoundedIntVars_taylorExDomain, gradient_taylorExObj_zero,
    gradient_taylorExObj_one, fun x₁ hx₁ x₂ hx₂ ↦ taylorEx_quotient_eq_zero hx₁ hx₂,
    partialLipConst_taylorExObj, ?_⟩
  rw [gradient_taylorExObj_zero, partialLipConst_taylorExObj]
  simp only [taylorExObj, Matrix.cons_val_zero, PiLp.zero_apply, inner_zero_left]
  norm_num

/-- Direct universal disproof of the unqualified `lem:partialTaylor` quadratic upper bound on
arbitrary nonempty compact domains without convexity (or continuous-segment containment). -/
theorem disproof_unqualified_partialTaylor :
    ¬ ∀ (n : ℕ) (I : Finset (Fin n)) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (f : EuclideanSpace ℝ (Fin n) → ℝ),
      IsCompact Ω →
      Ω.Nonempty →
      IsC1LocLipGrad f →
      IsLinearInIntVars I f →
      HasBoundedIntVars I Ω →
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
        f x₂ ≤ f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ +
          (partialLipConst f I Ω / 2) * (realInfNorm I (x₂ - x₁)) ^ 2 := by
  intro h
  have hle := h 1 ∅ taylorExDomain taylorExObj isCompact_taylorExDomain nonempty_taylorExDomain
    isC1LocLipGrad_taylorExObj isLinearInIntVars_taylorExObj hasBoundedIntVars_taylorExDomain
    0 (by simp [taylorExDomain]) (WithLp.toLp 2 ![1]) (by simp [taylorExDomain])
  exact not_le_of_gt counterexample_partialTaylor_nonconvex.2.2.2.2.2.2.2.2.2 hle

end PartialTaylorCounterexample

/-! ### 3. Counterexample to the complementarity corner criticality equivalence -/

section ComplementarityCriticalCounterexample

/-- Linear objective `f(x) = -x₀ + x₂` for the complementarity corner criticality counterexample
(`manuscript.tex:386`). -/
def compCounterObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ := -x 0 + x 2

private lemma gradient_compCounterObj (x : EuclideanSpace ℝ (Fin 3)) :
    gradient compCounterObj x = WithLp.toLp 2 ![-1, 0, 1] := by
  have hfd : HasFDerivAt compCounterObj
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![-1, 0, 1])) x := by
    have h0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)
    refine ((h0.neg).add h2).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change -(v 0) + v 2 = v 0 * -1 + v 1 * 0 + v 2 * 1
    ring
  rw [hfd.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

private lemma isC1LocLipGrad_compCounterObj : IsC1LocLipGrad compCounterObj := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  refine ⟨ContDiff.add (ContDiff.neg (hcoord 0)) (hcoord 2), ?_⟩
  rw [show gradient compCounterObj = fun _ ↦ WithLp.toLp 2 ![-1, 0, 1] from
    funext gradient_compCounterObj]
  exact LipschitzWith.const _ |>.locallyLipschitz

private lemma isLinearInIntVars_compCounterObj :
    IsLinearInIntVars compIntIdx compCounterObj := by
  refine ⟨fun x ↦ -x 0, WithLp.toLp 2 ![0, 0, 1], fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · simp [compIntIdx]
  · ext i; fin_cases i <;> simp [compIntIdx]
  · simp only [compCounterObj, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

/-- Counterexample showing that `-∇f(x̄₀) ∈ (-∞, 0]³` is not necessary for criticality of
`x̄₀ = (0, 0, 0)` in `compSet 1`: all standing hypotheses (`TauCeti.IsConvexPolyhedron`, `(A1)`–
`(A3)`) hold for `f(x) = -x₀ + x₂`, `(-∇f(x̄₀))₀ = 1 > 0`, yet `x̄₀` is critical (with `Δ = 1`). -/
theorem counterexample_compSet_xbar0_critical :
    TauCeti.IsConvexPolyhedron (compPbar 1) ∧
    IsC1LocLipGrad compCounterObj ∧
    IsLinearInIntVars compIntIdx compCounterObj ∧
    HasBoundedIntVars compIntIdx (compSet 1) ∧
    compXbar0 ∈ compSet 1 ∧
    0 < -gradient compCounterObj compXbar0 0 ∧
    IsCritical (plNormLInf 3 compIntIdx) (compSet 1) compCounterObj compXbar0 := by
  refine ⟨isConvexPolyhedron_compPbar 1, isC1LocLipGrad_compCounterObj,
    isLinearInIntVars_compCounterObj, hasBoundedIntVars_compSet 1,
    compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inl ⟨rfl, rfl, zero_le_one⟩⟩, ?_, ?_⟩
  · rw [gradient_compCounterObj]; norm_num
  · rw [isCritical_compSet_xbar0_iff zero_lt_one, gradient_compCounterObj]
    norm_num

end ComplementarityCriticalCounterexample

/-! ### 4. Counterexample to unqualified bounded radii and accumulation-point criticality -/

section NoncriticalBoundedRadiusCounterexample

/-- Integer-constrained index set `I = {1}` in `ℝ²`. -/
def noncriticalExIntIdx : Finset (Fin 2) := {1}

/-- Continuous polyhedral relaxation `{x ∈ ℝ² | 0 ≤ x₀ ≤ 1, 0 ≤ x₁ ≤ 1, x₁ ≤ 2 x₀}`. -/
def noncriticalExPbar : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ 2 * x 0}

/-- Mixed-integer feasible set `noncriticalExSet = mixedIntSet noncriticalExPbar {1}`. -/
def noncriticalExSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  mixedIntSet noncriticalExPbar noncriticalExIntIdx

/-- Objective `f(x) = (x₀ - 1 / 2)² - x₁` on `ℝ²`. -/
noncomputable def noncriticalExObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 1 / 2) ^ 2 - x 1

private lemma mem_noncriticalExSet_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ noncriticalExSet ↔
      0 ≤ w 0 ∧ w 0 ≤ 1 ∧ (w 1 = 0 ∨ (w 1 = 1 ∧ 1 / 2 ≤ w 0)) := by
  rw [noncriticalExSet, mem_mixedIntSet_iff]
  simp only [noncriticalExPbar, Set.mem_ofPred_eq, noncriticalExIntIdx, Finset.mem_singleton,
    forall_eq]
  refine ⟨fun ⟨⟨hw0, hw01, hw10, hw11, hw12⟩, ⟨z, hz⟩⟩ ↦ ?_,
    fun ⟨hw0, hw01, hdisj⟩ ↦ ?_⟩
  · have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz.trans_ge hw10
    have hz1 : z ≤ 1 := by
      rw [← hz] at hw11
      exact_mod_cast hw11
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [Int.cast_zero] at hz
      exact ⟨hw0, hw01, Or.inl hz.symm⟩
    · simp only [Int.cast_one] at hz
      exact ⟨hw0, hw01, Or.inr ⟨hz.symm, by linarith⟩⟩
  · rcases hdisj with hw1 | ⟨hw1, hw0half⟩
    · exact ⟨⟨hw0, hw01, by linarith, by linarith, by linarith⟩, ⟨0, by simp [hw1]⟩⟩
    · exact ⟨⟨hw0, hw01, by linarith, by linarith, by linarith⟩, ⟨1, by simp [hw1]⟩⟩

/-- `noncriticalExPbar` is a convex polyhedron. -/
theorem isConvexPolyhedron_noncriticalExPbar : TauCeti.IsConvexPolyhedron noncriticalExPbar :=
  (isConvexPolyhedron_of_aff_le (affConst 0) (affCoord 0)
    fun _ ↦ by simp [affCoord, affConst]; rfl).inter
    ((isConvexPolyhedron_of_aff_le (affCoord 0) (affConst 1)
      fun _ ↦ by simp [affCoord, affConst]; rfl).inter
      ((isConvexPolyhedron_of_aff_le (affConst 0) (affCoord 1)
        fun _ ↦ by simp [affCoord, affConst]; rfl).inter
        ((isConvexPolyhedron_of_aff_le (affCoord 1) (affConst 1)
          fun _ ↦ by simp [affCoord, affConst]; rfl).inter
          (isConvexPolyhedron_of_aff_le (affCoord 1) ((2 : ℝ) • affCoord 0)
            fun _ ↦ by simp [affCoord]; rfl))))

private lemma isClosed_noncriticalExPbar : IsClosed noncriticalExPbar :=
  isConvexPolyhedron_noncriticalExPbar.isClosed

private lemma convex_noncriticalExPbar : Convex ℝ noncriticalExPbar :=
  isConvexPolyhedron_noncriticalExPbar.convex

private lemma hasBoundedIntVars_noncriticalExSet :
    HasBoundedIntVars noncriticalExIntIdx noncriticalExSet := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_l1Norm _).trans ?_
  rw [l1Norm_def, Fin.sum_univ_two]
  have hx0 := hx.1
  simp only [noncriticalExPbar, Set.mem_ofPred_eq] at hx0
  have h0 : |intPart noncriticalExIntIdx x 0| = 0 := by simp [noncriticalExIntIdx]
  have h1 : |intPart noncriticalExIntIdx x 1| ≤ 1 := by
    simp only [intPart_apply, noncriticalExIntIdx, Finset.mem_singleton, ↓reduceIte, abs_le]
    constructor <;> linarith
  linarith

private noncomputable def noncriticalExGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * (x 0 - 1 / 2), -1]

private lemma hasFDerivAt_noncriticalExObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt noncriticalExObj
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (noncriticalExGrad x)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 1 / 2)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.sub_const
      (1 / 2 : ℝ)
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1 / 2) ^ 2)
      (((2 : ℝ) * (x 0 - 1 / 2)) • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    simpa [Nat.cast_ofNat] using h0.pow 2
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  refine ((hpow.sub h1).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [noncriticalExObj]
  · ext v
    simp only [noncriticalExGrad, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    change 2 * (x 0 - 1 / 2) * v 0 - v 1 = v 0 * (2 * (x 0 - 1 / 2)) + v 1 * -1
    ring

private lemma gradient_noncriticalExObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient noncriticalExObj x = noncriticalExGrad x := by
  rw [(hasFDerivAt_noncriticalExObj x).hasGradientAt.gradient,
    LinearIsometryEquiv.symm_apply_apply]

private lemma locallyLipschitz_noncriticalExGrad : LocallyLipschitz noncriticalExGrad := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).locallyLipschitz
  have hdist : dist (noncriticalExGrad x) (noncriticalExGrad y) = 2 * |x 0 - y 0| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [noncriticalExGrad, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq_eq_abs, show 2 * (x 0 - 1 / 2) - 2 * (y 0 - 1 / 2) = 2 * (x 0 - y 0) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hcoord : |x 0 - y 0| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  rw [hdist]
  push_cast
  linarith

private lemma isC1LocLipGrad_noncriticalExObj : IsC1LocLipGrad noncriticalExObj := by
  have hcont : Continuous
      (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (noncriticalExGrad x)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp
      locallyLipschitz_noncriticalExGrad.continuous
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcont, hasFDerivAt_noncriticalExObj⟩, ?_⟩
  rw [show gradient noncriticalExObj = noncriticalExGrad from funext gradient_noncriticalExObj]
  exact locallyLipschitz_noncriticalExGrad

private lemma isLinearInIntVars_noncriticalExObj :
    IsLinearInIntVars noncriticalExIntIdx noncriticalExObj := by
  refine ⟨fun x ↦ (x 0 - 1 / 2) ^ 2, WithLp.toLp 2 ![0, -1], fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · simp [noncriticalExIntIdx]
  · ext i; fin_cases i <;> simp [noncriticalExIntIdx]
  · simp only [noncriticalExObj, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma not_isCritical_noncriticalEx :
    ¬ IsCritical (plNormLInf 2 noncriticalExIntIdx) noncriticalExSet noncriticalExObj
      (WithLp.toLp 2 ![1 / 2, 0]) := by
  let xinf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hxinf : xinf ∈ noncriticalExSet :=
    mem_noncriticalExSet_iff.mpr ⟨by norm_num [xinf], by norm_num [xinf], Or.inl (by simp [xinf])⟩
  rintro ⟨Δ, hΔ, _, _, hcrit⟩
  have hle := (critMeasure_eq_zero_iff isClosed_noncriticalExPbar hasBoundedIntVars_noncriticalExSet
    (plNormLInf 2 noncriticalExIntIdx) noncriticalExObj hxinf hΔ.le).mp hcrit
  let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  have hw₁ : w₁ ∈ noncriticalExSet ∩ plClosedBall (plNormLInf 2 noncriticalExIntIdx) xinf Δ := by
    refine ⟨mem_noncriticalExSet_iff.mpr
      ⟨by norm_num [w₁], by norm_num [w₁], Or.inr ⟨by simp [w₁], by norm_num [w₁]⟩⟩, ?_⟩
    rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_le_iff hΔ.le]
    intro i hi
    fin_cases i
    · simp [w₁, xinf, hΔ.le]
    · exact absurd (by simp [noncriticalExIntIdx]) hi
  have h0 := hle w₁ hw₁
  rw [gradient_noncriticalExObj, PiLp.inner_apply, Fin.sum_univ_two] at h0
  simp only [noncriticalExGrad, xinf, w₁, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at h0
  linarith

/-- Full counterexample to the unqualified bounded trust-region radius lemma
(`\label{lem:noncriticalBoundedRadius}`) and unqualified accumulation-point criticality in
`\label{thm:convergence2critical}`(iii): on `noncriticalExSet ⊂ ℝ²` (`I = {1}`), all standing
assumptions (`TauCeti.IsConvexPolyhedron`, `(A1)`–`(A3)`) hold, `xinf = (1 / 2, 0)` is
noncritical (`Ψ(xinf; Δ) = 1 > 0` for all `Δ > 0`), and Algorithm 1 with `ε = 0` and the
fixed-parameter three-branch radius update `\eqref{eq:TRupdate}` (without a positive `Δmin` reset)
generates `x k = (1 / 2 - 2 ^ (-(k + 2)), 0) → xinf` with `Δ k = 2 ^ (-(k + 3)) → 0`,
`0 < Ψ k`, and `f (x k) → 0` (whose tail enters every relative PL-neighborhood of `xinf`). -/
theorem counterexample_noncritical_bounded_radius_and_convergence :
    TauCeti.IsConvexPolyhedron noncriticalExPbar ∧
    IsClosed noncriticalExPbar ∧
    Convex ℝ noncriticalExPbar ∧
    IsC1LocLipGrad noncriticalExObj ∧
    IsLinearInIntVars noncriticalExIntIdx noncriticalExObj ∧
    HasBoundedIntVars noncriticalExIntIdx noncriticalExSet ∧
    (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ noncriticalExSet ∧
    ¬ IsCritical (plNormLInf 2 noncriticalExIntIdx) noncriticalExSet noncriticalExObj
      (WithLp.toLp 2 ![1 / 2, 0]) ∧
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (m Δ Ψ a : ℕ → ℝ),
      IsSMILAlgTrajectory (plNormLInf 2 noncriticalExIntIdx) noncriticalExSet noncriticalExObj
        (1 / 2) (1 / 2) 1 0 x m Δ Δ Ψ a ∧
      IsFixedThreeBranchRule (1 / 2) (1 / 2) (7 / 8) (15 / 16) Δ a Ψ Δ ∧
      (∀ k : ℕ, 0 < Ψ k) ∧
      Tendsto x atTop (𝓝 (WithLp.toLp 2 ![1 / 2, 0])) ∧
      Tendsto (fun k ↦ noncriticalExObj (x k)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k ↦ noncriticalExObj (x k)) atTop atBot ∧
      Tendsto Δ atTop (𝓝 0) ∧
      ∀ Ninf : Set (EuclideanSpace ℝ (Fin 2)),
        (∃ B, IsPLNhds (plNormLInf 2 noncriticalExIntIdx) (WithLp.toLp 2 ![1 / 2, 0]) B ∧
          Ninf = noncriticalExSet ∩ B) →
        ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → x k ∈ Ninf := by
  let p := plNormLInf 2 noncriticalExIntIdx
  let xinf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hxinf : xinf ∈ noncriticalExSet :=
    mem_noncriticalExSet_iff.mpr ⟨by norm_num [xinf], by norm_num [xinf], Or.inl (by simp [xinf])⟩
  refine ⟨isConvexPolyhedron_noncriticalExPbar, isClosed_noncriticalExPbar,
    convex_noncriticalExPbar, isC1LocLipGrad_noncriticalExObj, isLinearInIntVars_noncriticalExObj,
    hasBoundedIntVars_noncriticalExSet, hxinf, not_isCritical_noncriticalEx, ?_⟩
  let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ pow_pos (by norm_num) (k + 2)
  have hη_le : ∀ k : ℕ, η k ≤ 1 / 4 := by
    intro k
    have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  have hη_succ : ∀ k : ℕ, η (k + 1) = (1 / 2) * η k := by
    intro k
    dsimp [η]
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![1 / 2 - η k, 0]
  let Δ : ℕ → ℝ := fun k ↦ (1 / 2) * η k
  let m : ℕ → ℝ := fun k ↦ (η k) ^ 2
  let Ψ : ℕ → ℝ := fun k ↦ (η k) ^ 2
  let a : ℕ → ℝ := fun k ↦ (3 / 4 : ℝ) * (η k) ^ 2
  have hx_mem : ∀ k : ℕ, x k ∈ noncriticalExSet := by
    intro k
    refine mem_noncriticalExSet_iff.mpr ⟨?_, ?_, Or.inl (by simp [x])⟩
    · simp only [x, Matrix.cons_val_zero]; linarith [hη_le k]
    · simp only [x, Matrix.cons_val_zero]; linarith [hη_pos k]
  have hinner_xk : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin 2)),
      w 1 = 0 → ⟪gradient noncriticalExObj (x k), w⟫_ℝ = (-2 * η k) * w 0 := by
    intro k w hw1
    rw [gradient_noncriticalExObj, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [noncriticalExGrad, x, hw1, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hsol_k : ∀ k : ℕ,
      IsSubproblemSol p noncriticalExSet noncriticalExObj (x k) (Δ k) (x (k + 1)) := by
    intro k
    refine ⟨⟨hx_mem (k + 1), ?_⟩, ?_⟩
    · rw [mem_plClosedBall_iff, plNormLInf_apply,
        realInfNorm_le_iff (mul_pos (by norm_num) (hη_pos k)).le]
      intro i hi
      fin_cases i
      · change |(x (k + 1) - x k) 0| ≤ Δ k
        simp only [x, Δ, hη_succ, PiLp.sub_apply, Matrix.cons_val_zero]
        rw [show 1 / 2 - 1 / 2 * η k - (1 / 2 - η k) = (1 / 2) * η k by ring,
          abs_of_pos (mul_pos (by norm_num) (hη_pos k))]
      · exact absurd (by simp [noncriticalExIntIdx]) hi
    · intro w ⟨hwX, hwB⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply,
        realInfNorm_le_iff (mul_pos (by norm_num) (hη_pos k)).le] at hwB
      have hw0_abs : |w 0 - (1 / 2 - η k)| ≤ Δ k := by
        simpa [x, Δ] using hwB 0 (by simp [noncriticalExIntIdx])
      have hw0_ub : w 0 ≤ 1 / 2 - (1 / 2) * η k := by
        have h1 := (abs_le.mp hw0_abs).2
        dsimp [Δ] at h1
        linarith
      have hw1_zero : w 1 = 0 := by
        rcases (mem_noncriticalExSet_iff.mp hwX).2.2 with hw1 | ⟨_, hw0_lb⟩
        · exact hw1
        · linarith [hη_pos k]
      rw [hinner_xk k (x (k + 1)) (by simp [x]), hinner_xk k w hw1_zero]
      simp only [x, hη_succ, Matrix.cons_val_zero]
      nlinarith [hη_pos k]
  have hthree_k : ∀ k : ℕ,
      IsThreeBranchRadiusUpdate (1 / 2) (1 / 2) (7 / 8) (15 / 16)
        (Δ k) (a k / Ψ k) (Δ (k + 1)) := by
    intro k
    refine ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨?_, ?_⟩⟩
    · have hrat : a k / Ψ k = 3 / 4 := by
        dsimp [a, Ψ]
        exact mul_div_cancel_right₀ _ (sq_pos_of_pos (hη_pos k)).ne'
      rw [hrat]
      norm_num
    · dsimp [Δ]
      rw [hη_succ]
  have hstep_k : ∀ k : ℕ,
      IsAcceptedStep p noncriticalExSet noncriticalExObj (1 / 2) (1 / 2) 1 0
        (x k) (m k) (Δ k) (x (k + 1)) (m (k + 1)) (Δ k) (Ψ k) (a k) (Δ (k + 1)) := by
    intro k
    have hηk_sq : 0 < (η k) ^ 2 := sq_pos_of_pos (hη_pos k)
    refine ⟨⟨0, by simp⟩, hsol_k k, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨7 / 8, 15 / 16, hthree_k k⟩⟩
    · rw [inner_sub_right, hinner_xk k (x k) (by simp [x]), hinner_xk k (x (k + 1)) (by simp [x])]
      simp only [x, Ψ, hη_succ, Matrix.cons_val_zero]
      ring
    · simp only [a, m, noncriticalExObj, x, hη_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · dsimp [Ψ]; linarith
    · dsimp [Ψ, a]; linarith
    · simp only [m, noncriticalExObj, x, hη_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hη_tendsto : Tendsto η atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2) atTop
        (𝓝 (0 * (1 / 2 : ℝ) ^ 2)) :=
      hpow.mul_const ((1 / 2 : ℝ) ^ 2)
    simpa [η, pow_add] using hmul
  have hx_tendsto : Tendsto x atTop (𝓝 xinf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : (fun k : ℕ ↦ ‖x k - xinf‖) = η := by
      funext k
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [x, xinf, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq_eq_abs, show 1 / 2 - η k - 1 / 2 = -η k by ring, abs_neg,
        abs_of_pos (hη_pos k)]
    rw [hnorm]
    exact hη_tendsto
  have hf_tendsto : Tendsto (fun k ↦ noncriticalExObj (x k)) atTop (𝓝 0) := by
    have hfeq : (fun k ↦ noncriticalExObj (x k)) = fun k ↦ (η k) ^ 2 := by
      funext k
      simp only [noncriticalExObj, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hfeq]
    simpa using hη_tendsto.pow 2
  have hΔ_tendsto : Tendsto Δ atTop (𝓝 0) := by
    simpa [Δ] using hη_tendsto.const_mul (1 / 2 : ℝ)
  refine ⟨x, m, Δ, Ψ, a, ?_, ⟨by norm_num, by norm_num, by norm_num, hthree_k⟩,
    fun k ↦ sq_pos_of_pos (hη_pos k), hx_tendsto, hf_tendsto,
    fun hbot ↦ not_tendsto_nhds_of_tendsto_atBot hbot 0 hf_tendsto, hΔ_tendsto, ?_⟩
  · refine ⟨⟨hx_mem 0, ?_, mul_pos (by norm_num) (hη_pos 0), hstep_k⟩, ?_, ?_⟩
    · simp only [m, noncriticalExObj, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · exact fun k ↦ ⟨0, by simp, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · exact ⟨7 / 8, 15 / 16, 1 / 16, 1, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, fun k ↦ Or.inl (hthree_k k)⟩
  · intro Ninf ⟨B, ⟨δ, hδ_pos, hB_sub⟩, hNinf_eq⟩
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hη_tendsto.eventually (gt_mem_nhds hδ_pos))
    refine ⟨K₀, fun k hk ↦ ?_⟩
    rw [hNinf_eq]
    refine ⟨hx_mem k, hB_sub ?_⟩
    rw [mem_plOpenBall_iff]
    have hp_le : p (x k - xinf) ≤ η k := by
      rw [plNormLInf_apply, realInfNorm_le_iff (hη_pos k).le]
      intro i hi
      fin_cases i
      · change |(x k - xinf) 0| ≤ η k
        simp only [x, xinf, PiLp.sub_apply, Matrix.cons_val_zero]
        rw [show 1 / 2 - η k - 1 / 2 = -η k by ring, abs_neg, abs_of_pos (hη_pos k)]
      · exact absurd (by simp [noncriticalExIntIdx]) hi
    exact hp_le.trans_lt (hK₀ k hk)

private lemma shift_isSMILAlgTrajectory_of_κm_eq_one {n : ℕ} {I : Finset (Fin n)}
    {p : PLNorm n I} {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ϱ κ ε : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {m Δinit Δacc Ψ a : ℕ → ℝ}
    (hκ : 0 < κ) (htraj : IsSMILAlgTrajectory p X f ϱ κ 1 ε x m Δinit Δacc Ψ a) (K₀ : ℕ) :
    IsSMILAlgTrajectory p X f ϱ κ 1 ε (fun k ↦ x (k + K₀)) (fun k ↦ m (k + K₀))
      (fun k ↦ Δinit (k + K₀)) (fun k ↦ Δacc (k + K₀)) (fun k ↦ Ψ (k + K₀))
      (fun k ↦ a (k + K₀)) := by
  have hm0 : m K₀ = f (x K₀) := by
    cases K₀ with
    | zero => exact htraj.1.2.1
    | succ k =>
      have hmnext := (htraj.1.2.2.2 k).2.2.2.2.2.2.1
      linarith
  obtain ⟨ϱ₁, ϱ₂, Δmin, Δmax, h1, h2, h3, h4, h5, hupd⟩ := htraj.2.2
  refine ⟨⟨?_, ?_, ?_, fun k ↦ ?_⟩, fun k ↦ htraj.2.1 (k + K₀),
    ⟨ϱ₁, ϱ₂, Δmin, Δmax, h1, h2, h3, h4, h5, fun k ↦ ?_⟩⟩
  · simpa using htraj.1.mem_feasible K₀
  · simpa using hm0
  · simpa using htraj.1.deltaInit_pos hκ K₀
  · simpa [Nat.add_right_comm] using htraj.1.2.2.2 (k + K₀)
  · simpa [Nat.add_right_comm] using hupd (k + K₀)

private lemma shift_isFixedThreeBranchRule {ϱ κ ϱ₁ ϱ₂ : ℝ} {Δacc a Ψ Δinit : ℕ → ℝ}
    (hrule : IsFixedThreeBranchRule ϱ κ ϱ₁ ϱ₂ Δacc a Ψ Δinit) (K₀ : ℕ) :
    IsFixedThreeBranchRule ϱ κ ϱ₁ ϱ₂ (fun k ↦ Δacc (k + K₀)) (fun k ↦ a (k + K₀))
      (fun k ↦ Ψ (k + K₀)) (fun k ↦ Δinit (k + K₀)) :=
  ⟨hrule.1, hrule.2.1, hrule.2.2.1, fun k ↦ by simpa [Nat.add_right_comm] using hrule.2.2.2 (k +
    K₀)⟩

/-- Direct universal disproof of the unqualified bounded trust-region radius lemma
(`\label{lem:noncriticalBoundedRadius}`) under all standing assumptions
(`TauCeti.IsConvexPolyhedron`, `(A1)`–`(A3)`) and the fixed-parameter three-branch update rule
`IsFixedThreeBranchRule`: for any relative PL-neighborhood `Ninf` of `xinf = (1 / 2, 0)`, shifting
the counterexample trajectory into `Ninf` yields a valid Algorithm 1 trajectory remaining in `Ninf`
and converging to `xinf` whose accepted radii converge to `0`. -/
theorem disproof_unqualified_noncriticalBoundedRadius :
    ¬ ∀ (n : ℕ) (Pbar : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) (p : PLNorm n I)
        (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm ε ϱ₁ ϱ₂ : ℝ)
        (xinf : EuclideanSpace ℝ (Fin n)),
      TauCeti.IsConvexPolyhedron Pbar →
      IsC1LocLipGrad f →
      IsLinearInIntVars I f →
      HasBoundedIntVars I (mixedIntSet Pbar I) →
      0 < ϱ → ϱ < 1 → 0 < κ → κ < 1 → 0 < κm → κm ≤ 1 → 0 ≤ ε →
      xinf ∈ mixedIntSet Pbar I →
      ¬ IsCritical p (mixedIntSet Pbar I) f xinf →
      ∃ Ninf : Set (EuclideanSpace ℝ (Fin n)),
        (∃ B, IsPLNhds p xinf B ∧ Ninf = mixedIntSet Pbar I ∩ B) ∧
          ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
            IsSMILAlgTrajectory p (mixedIntSet Pbar I) f ϱ κ κm ε x m Δinit Δacc Ψ a →
            IsFixedThreeBranchRule ϱ κ ϱ₁ ϱ₂ Δacc a Ψ Δinit →
            (∀ k : ℕ, x k ∈ Ninf) →
            Tendsto x atTop (𝓝 xinf) →
            ∃ Δlb > 0, ∀ k : ℕ, Δlb ≤ Δacc k := by
  intro h
  obtain ⟨hpoly, _, _, hC1, hlin, hbdd, hxinf, hnc,
    x, m, Δ, Ψ, a, htraj, hrule, _, hx_tendsto, _, _, hΔ_tendsto, htail⟩ :=
    counterexample_noncritical_bounded_radius_and_convergence
  obtain ⟨Ninf, hNinf, hbound⟩ :=
    h 2 noncriticalExPbar noncriticalExIntIdx (plNormLInf 2 noncriticalExIntIdx) noncriticalExObj
      (1 / 2) (1 / 2) 1 0 (7 / 8) (15 / 16) (WithLp.toLp 2 ![1 / 2, 0]) hpoly hC1 hlin hbdd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      hxinf hnc
  obtain ⟨K₀, hK₀⟩ := htail Ninf hNinf
  have htraj' := shift_isSMILAlgTrajectory_of_κm_eq_one (by norm_num) htraj K₀
  have hrule' := shift_isFixedThreeBranchRule hrule K₀
  have hx_mem' : ∀ k : ℕ, x (k + K₀) ∈ Ninf := fun k ↦ hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hx_tendsto' : Tendsto (fun k ↦ x (k + K₀)) atTop (𝓝 (WithLp.toLp 2 ![1 / 2, 0])) :=
    hx_tendsto.comp (tendsto_add_atTop_nat K₀)
  obtain ⟨Δlb, hΔlb_pos, hΔlb⟩ :=
    hbound (fun k ↦ x (k + K₀)) (fun k ↦ m (k + K₀)) (fun k ↦ Δ (k + K₀)) (fun k ↦ Δ (k + K₀))
      (fun k ↦ Ψ (k + K₀)) (fun k ↦ a (k + K₀)) htraj' hrule' hx_mem' hx_tendsto'
  have hΔ_tendsto' : Tendsto (fun k ↦ Δ (k + K₀)) atTop (𝓝 0) :=
    hΔ_tendsto.comp (tendsto_add_atTop_nat K₀)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hΔ_tendsto'.eventually (gt_mem_nhds hΔlb_pos))
  exact not_le_of_gt (hK₁ K₁ le_rfl) (hΔlb K₁)

/-- Direct universal disproof of the unqualified global convergence theorem
(`\label{thm:convergence2critical}`(iii)) under all standing assumptions
(`TauCeti.IsConvexPolyhedron`, `(A1)`–`(A3)`) and the fixed-parameter three-branch update rule
`IsFixedThreeBranchRule`: an infinite Algorithm 1 trajectory with `ε = 0` can satisfy
`f (x k) → 0` (so not `atBot`) while converging to a noncritical accumulation point `xinf`. -/
theorem disproof_unqualified_convergence_to_critical :
    ¬ ∀ (n : ℕ) (Pbar : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) (p : PLNorm n I)
        (f : EuclideanSpace ℝ (Fin n) → ℝ) (ϱ κ κm ϱ₁ ϱ₂ : ℝ)
        (x : ℕ → EuclideanSpace ℝ (Fin n)) (m Δinit Δacc Ψ a : ℕ → ℝ),
      TauCeti.IsConvexPolyhedron Pbar →
      IsC1LocLipGrad f →
      IsLinearInIntVars I f →
      HasBoundedIntVars I (mixedIntSet Pbar I) →
      0 < ϱ → ϱ < 1 → 0 < κ → κ < 1 → 0 < κm → κm ≤ 1 →
      IsSMILAlgTrajectory p (mixedIntSet Pbar I) f ϱ κ κm 0 x m Δinit Δacc Ψ a →
      IsFixedThreeBranchRule ϱ κ ϱ₁ ϱ₂ Δacc a Ψ Δinit →
      Tendsto (fun k ↦ f (x k)) atTop atBot ∨
        ∀ xinf : EuclideanSpace ℝ (Fin n), MapClusterPt xinf atTop x →
          IsCritical p (mixedIntSet Pbar I) f xinf := by
  intro h
  obtain ⟨hpoly, _, _, hC1, hlin, hbdd, _, hnc,
    x, m, Δ, Ψ, a, htraj, hrule, _, hx_tendsto, _, hnot_bot, _, _⟩ :=
    counterexample_noncritical_bounded_radius_and_convergence
  rcases h 2 noncriticalExPbar noncriticalExIntIdx (plNormLInf 2 noncriticalExIntIdx)
      noncriticalExObj (1 / 2) (1 / 2) 1 (7 / 8) (15 / 16) x m Δ Δ Ψ a hpoly hC1 hlin hbdd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      htraj hrule with hbot | hcrit
  · exact hnot_bot hbot
  · exact hnc (hcrit (WithLp.toLp 2 ![1 / 2, 0]) hx_tendsto.mapClusterPt)

end NoncriticalBoundedRadiusCounterexample

end Papers.arxiv_2310_17285

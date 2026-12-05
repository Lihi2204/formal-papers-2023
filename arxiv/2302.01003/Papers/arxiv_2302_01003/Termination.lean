module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v1),
https://arxiv.org/abs/2302.01003v1. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.EffectiveAlgebra.Linear.RationalKernel
public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.Duality
public import Papers.arxiv_2302_01003.KernelModule
public import Papers.arxiv_2302_01003.LoopPrimitives
public import Papers.arxiv_2302_01003.PolySemiring
public import Papers.arxiv_2302_01003.QuotientReduction

import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Quotient.Basic
import Papers.arxiv_2302_01003.PositiveMembership
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# Termination of Linear Loops Under Commutative Updates

This module formalizes Section 3 Theorem 5 of Ruiwen Dong, *Termination of
linear loops under commutative updates* (`arXiv:2302.01003v1`), proving genuine `Computable` and
`ComputablePred` decidability of non-termination under standard Lean axioms together with the
allowlisted Einsiedler–Mouat–Tuncel decidability pillar used in
`Papers.arxiv_2302_01003.PositiveMembership`. The list-level computable primitives live in
`Papers.arxiv_2302_01003.LoopPrimitives`, and concrete 2D benchmarks live in
`Papers.arxiv_2302_01003.Benchmarks`.

## Main declarations

* Salience & decision: `evalDualPolyVec_eq_phiEval`,
  `not_isSalientSet_setOrbit_dualCone_iff_exists_kernelSubmodule`,
  `not_isSalientSet_setOrbit_dualCone_rat_iff_exists_rat_kernelSubmodule`,
  `exists_rat_line_in_coneHull_of_not_isSalientSet`, `exists_computable_salienceDeciderLists`.
* Dichotomy (Theorem 5): `containedInClosedHalfspace_setOrbit_dualCone_step_iff`,
  `containedInClosedHalfspace_setOrbit_dualCone_rat_step_iff`,
  `exists_nonzero_vectorOrbit_subset_polyhedralCone_rat_iff`.
* Theorem 5 deciders: `exists_computable_loopNonTerminationDecider`,
  `computablePred_validLoopNonTermination`, `exists_computable_loopNonTerminationDecider_fixed`,
  `computablePred_validLoopNonTermination_fixed`.
-/

public section

namespace Papers.arxiv_2302_01003

open BigOperators PointedCone
open Matrix hiding ratToRealVec ratToRealVec_def ratToRealVec_apply

/-! ### Section 1: Salience Characterization and Computable Salience Decision -/

/-- `evalDualPolyVec A c` coincides definitionally with `phiEval A c`. -/
theorem evalDualPolyVec_eq_phiEval {d k n : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin n → Fin d → ℝ) (f : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c f = phiEval A c f := by rw [evalDualPolyVec_def, phiEval_def]

/-- Under commutativity and invertibility of $A_1, \dots, A_k$ and $c_i \ne 0$, the dual orbit
is not salient iff `kernelSubmodule hA c` meets $(\mathbb{A}^+)^n \setminus \{0^n\}$. -/
theorem not_isSalientSet_setOrbit_dualCone_iff_exists_kernelSubmodule {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℝ} (hc : ∀ i, c i ≠ 0) :
    ¬ IsSalientSet (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ↔
      ∃ f ∈ kernelSubmodule hA c, IsNontrivialNonnegPolyTuple f := by
  rw [not_isSalientSet_setOrbit_dualCone_iff hA hInv hc]
  exact exists_congr fun f ↦ by rw [mem_kernelSubmodule, ← evalDualPolyVec_eq_phiEval, and_comm]

/-- Rational counterpart of `not_isSalientSet_setOrbit_dualCone_iff_exists_kernelSubmodule`. -/
theorem not_isSalientSet_setOrbit_dualCone_rat_iff_exists_rat_kernelSubmodule {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0) :
    ¬ IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ↔
      ∃ f_rat ∈ kernelSubmodule hA c, IsNontrivialNonnegPolyTuple (ratToRealPolyTuple f_rat) := by
  classical
  have hc_real : ∀ i, ratToRealVec (c i) ≠ 0 := fun i h0 ↦ hc i (ratToRealVec_eq_zero.mp h0)
  rw [not_isSalientSet_setOrbit_dualCone_iff_exists_kernelSubmodule
    hA.ratToRealMat hInv.ratToRealMat hc_real]
  let S := rationalKernelBasis A c
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let g : Fin (Fintype.card S) → Fin n → MvPolynomial (Fin k) ℚ := fun j ↦ (e j).1
  have hrange_rat : Set.range g = (S : Set (Fin n → MvPolynomial (Fin k) ℚ)) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hrange_real : Set.range (fun j ↦ ratToRealPolyTuple (g j)) =
      ratToRealPolyTuple '' (S : Set (Fin n → MvPolynomial (Fin k) ℚ)) := by
    rw [← hrange_rat, ← Set.range_comp]; rfl
  rw [show kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i)) =
      polySpan (fun j ↦ ratToRealPolyTuple (g j)) from by
        rw [polySpan_def, hrange_real]
        exact (span_ratToRealPolyTuple_rationalKernelBasis_eq_kernelSubmodule_real hA c).symm,
    show kernelSubmodule hA c = polySpan g from by
      rw [polySpan_def, hrange_rat]
      exact (span_rationalKernelBasis_eq_kernelSubmodule_rat hA c).symm]
  exact exists_rat_isNontrivialNonnegPolyTuple_mem_polySpan_iff g

/-- When the dual orbit is not salient under commuting invertible rational matrices and non-zero
constraints, there exists $w \in \mathbb{Q}^d \setminus \{0\}$ with $\pm w \in \mathbf{cone}(S)$. -/
theorem exists_rat_line_in_coneHull_of_not_isSalientSet {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0)
    (hns : ¬ IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ)))) :
    ∃ w : Fin d → ℚ, w ≠ 0 ∧
      ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
      -ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) := by
  obtain ⟨f_rat, hf_ker, hf_pos⟩ :=
    (not_isSalientSet_setOrbit_dualCone_rat_iff_exists_rat_kernelSubmodule hA hInv hc).mp hns
  have hf_eval_zero : evalDualPolyVec (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i))
      (ratToRealPolyTuple f_rat) = 0 := by
    rw [evalDualPolyVec_eq_phiEval]
    exact (mem_kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i))).mp
      ((ratToRealPolyTuple_mem_kernelSubmodule_iff hA c).mpr hf_ker)
  exact exists_rat_line_in_coneHull_of_evalDualPolyVec_eq_zero hInv hc hf_pos hf_eval_zero

/-- Total `Computable` boolean decider for salience of the dual orbit on list-encoded commuting
invertible rational matrices and non-zero constraint vectors. -/
theorem exists_computable_salienceDeciderLists :
    ∃ dec : ((ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ)) → Bool,
      Computable dec ∧
      ∀ (d k n : ℕ) (As : List (List (List ℚ))) (cs : List (List ℚ)),
        let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
        let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
        AreCommuting A → AreInvertible A → (∀ i : Fin n, c i ≠ 0) →
          (dec ((d, k, n), As, cs) = true ↔
            IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
              (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ)))) := by
  obtain ⟨decPos, hdecPos_comp, hdecPos_iff⟩ :=
    ComputablePred.computable_iff.mp computablePred_existsNontrivialNonnegPolyTupleInLists
  let arg : ((ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ)) →
      ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) :=
        fun p ↦ ((p.1.2.1, p.1.2.2), computeKernelBasisLists p)
  have harg_comp : Computable arg :=
    ((Computable.snd.comp Computable.fst).pair computable_computeKernelBasisLists).of_eq fun _ ↦ rfl
  let dec : ((ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ)) → Bool := fun p ↦ !(decPos (arg p))
  refine ⟨dec, (Primrec.not.to_comp.comp (hdecPos_comp.comp harg_comp)).of_eq fun _ ↦ rfl,
    fun d k n As cs hA hInv hc ↦ ?_⟩
  let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
  let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
  have hc_real : ∀ i : Fin n, ratToRealVec (c i) ≠ 0 :=
    fun i h0 ↦ hc i (ratToRealVec_eq_zero.mp h0)
  have hpos_iff : decPos (arg ((d, k, n), As, cs)) = true ↔
      ∃ f ∈ MvPolynomial.polySpanRealOfLists k n (computeKernelBasisLists ((d, k, n), As, cs)),
        IsNontrivialNonnegPolyTuple f := by
    simpa [arg, existsNontrivialNonnegPolyTupleInLists_def] using
      (congrFun hdecPos_iff (arg ((d, k, n), As, cs))).symm
  have hdec_eq : dec ((d, k, n), As, cs) = true ↔ decPos (arg ((d, k, n), As, cs)) ≠ true := by
    simp [dec]
  rw [hdec_eq, ne_eq, hpos_iff,
    polySpanRealOfLists_computeKernelBasisLists_eq_kernelSubmodule d k n As cs hA]
  change (¬ ∃ f ∈ kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i)),
    IsNontrivialNonnegPolyTuple f) ↔ _
  rw [← not_isSalientSet_setOrbit_dualCone_iff_exists_kernelSubmodule
    hA.ratToRealMat hInv.ratToRealMat hc_real, not_not]

/-! ### Section 2: Algebraic Inductive Dichotomy Theorems -/

/-- **Inductive Dichotomy Step of Theorem 5 (Real Form)**: for $d > 0$ and commuting $A$, the dual
orbit is in a closed halfspace iff it is salient or reduces via every quotient projection with
kernel `orbitSubspace A w`. -/
theorem containedInClosedHalfspace_setOrbit_dualCone_step_iff {d k n : ℕ} (hd : 0 < d)
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (c : Fin n → Fin d → ℝ) :
    ContainedInClosedHalfspace
      (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ↔
    IsSalientSet (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ∨
    (¬ IsSalientSet (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ∧
      ∀ (d' : ℕ) (w : Fin d → ℝ) (π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ))
        (B : Fin k → Matrix (Fin d') (Fin d') ℝ),
        w ≠ 0 →
        w ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) →
        -w ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) →
        Function.Surjective π → LinearMap.ker π = orbitSubspace A w →
        (∀ (j : Fin k) (x : Fin d → ℝ), π (((A j).transpose).mulVec x) = (B j).mulVec (π x)) →
        ContainedInClosedHalfspace
          (setOrbit B (dualCone (fun i ↦ π (c i)) : Set (Fin d' → ℝ)))) := by
  classical
  let S : Set (Fin d → ℝ) := setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))
  constructor
  · intro hH; by_cases hs : IsSalientSet S
    · exact Or.inl hs
    · refine Or.inr ⟨hs, fun d' w π B _ hw_pos hw_neg hπ_surj hker hπB ↦ ?_⟩
      have hker_sub : (LinearMap.ker π : Set (Fin d → ℝ)) ⊆ (coneHull S : Set (Fin d → ℝ)) := by
        rw [hker]; exact hA.orbitSubspace_subset_coneHull_setOrbit_dualCone hw_pos hw_neg
      exact (containedInClosedHalfspace_setOrbit_dualCone_iff_quotient
        hd hπ_surj hπB hker_sub).mp hH
  · rintro (hs | ⟨hns, hall⟩)
    · exact containedInClosedHalfspace_of_isSalientSet hd hs
    · obtain ⟨w, hw_ne, hw_pos, hw_neg⟩ := (not_isSalientSet_iff S).mp hns
      let W := orbitSubspace A w; let d' := Module.finrank ℝ ((Fin d → ℝ) ⧸ W)
      let e := (Module.finBasis ℝ ((Fin d → ℝ) ⧸ W)).equivFun
      let π : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ) := e.toLinearMap.comp W.mkQ
      let B : Fin k → Matrix (Fin d') (Fin d') ℝ := fun j ↦
        LinearMap.toMatrix' (e.toLinearMap.comp ((W.mapQ W (Matrix.toLin' (A j).transpose)
          (Submodule.map_le_iff_le_comap.mp (hA.orbitSubspace_invariant w j))).comp
          e.symm.toLinearMap))
      have hπ_surj : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective W)
      have hker : LinearMap.ker π = orbitSubspace A w := by
        rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
      have hπB : ∀ (j : Fin k) (x : Fin d → ℝ),
          π (((A j).transpose).mulVec x) = (B j).mulVec (π x) := fun j x ↦ by
        dsimp only [B, π]
        rw [← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix']
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
        rfl
      have hker_sub : (LinearMap.ker π : Set (Fin d → ℝ)) ⊆ (coneHull S : Set (Fin d → ℝ)) := by
        rw [hker]; exact hA.orbitSubspace_subset_coneHull_setOrbit_dualCone hw_pos hw_neg
      exact (containedInClosedHalfspace_setOrbit_dualCone_iff_quotient
        hd hπ_surj hπB hker_sub).mpr (hall d' w π B hw_ne hw_pos hw_neg hπ_surj hker hπB)

/-- **Inductive Dichotomy Step of Theorem 5 (Rational Form)**: for $d > 0$, commuting invertible
rational matrices $A$, and $c_i \ne 0$, the dual orbit is in a closed halfspace iff it is salient
or reduces via $w \ne 0$ to `ratQuotientMatrices A w` in dimension `quotientDim A w < d`. -/
theorem containedInClosedHalfspace_setOrbit_dualCone_rat_step_iff {d k n : ℕ} (hd : 0 < d)
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0) :
    ContainedInClosedHalfspace (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ↔
    IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∨
    (¬ IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
      ∃ w : Fin d → ℚ, w ≠ 0 ∧ quotientDim A w < d ∧
        ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
        -ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
        ContainedInClosedHalfspace (setOrbit (fun j ↦ ratToRealMat (ratQuotientMatrices A w j))
          (dualCone (fun i ↦ ratToRealVec (ratQuotientProj A w (c i))) :
            Set (Fin (quotientDim A w) → ℝ)))) := by
  classical
  let c_R : Fin n → Fin d → ℝ := fun i ↦ ratToRealVec (c i)
  let S := setOrbit (fun j ↦ (ratToRealMat (A j)).transpose) (dualCone c_R : Set (Fin d → ℝ))
  have hbridge (w : Fin d → ℚ)
      (hw_pos : ratToRealVec w ∈ coneHull S) (hw_neg : -ratToRealVec w ∈ coneHull S) :
      ContainedInClosedHalfspace S ↔
        ContainedInClosedHalfspace (setOrbit (fun j ↦ ratToRealMat (ratQuotientMatrices A w j))
          (dualCone (fun i ↦ ratToRealVec (ratQuotientProj A w (c i))) :
            Set (Fin (quotientDim A w) → ℝ))) := by
    have hker_sub : (LinearMap.ker (realQuotientProj A w) : Set (Fin d → ℝ)) ⊆
        (coneHull S : Set (Fin d → ℝ)) := by
      rw [ker_realQuotientProj]
      exact hA.ratToRealMat.orbitSubspace_subset_coneHull_setOrbit_dualCone hw_pos hw_neg
    have hq := containedInClosedHalfspace_setOrbit_dualCone_iff_quotient hd
      (realQuotientProj_surjective A w) (realQuotientProj_intertwine hA w) hker_sub (c := c_R)
    have hc_eq : (fun i ↦ realQuotientProj A w (c_R i)) =
        (fun i ↦ ratToRealVec (ratQuotientProj A w (c i))) :=
      funext fun i ↦ realQuotientProj_ratToRealVec A w (c i)
    rwa [hc_eq] at hq
  constructor
  · intro hH; by_cases hs : IsSalientSet S
    · exact Or.inl hs
    · obtain ⟨w, hw_ne, hw_pos, hw_neg⟩ :=
        exists_rat_line_in_coneHull_of_not_isSalientSet hA hInv hc hs
      exact Or.inr ⟨hs, w, hw_ne, quotientDim_lt_of_ne_zero A hw_ne, hw_pos, hw_neg,
        (hbridge w hw_pos hw_neg).mp hH⟩
  · rintro (hs | ⟨_, w, _, _, hw_pos, hw_neg, hq⟩)
    · exact containedInClosedHalfspace_of_isSalientSet hd hs
    · exact (hbridge w hw_pos hw_neg).mpr hq

/-- **Theorem 5 (Non-Termination Dichotomy for Rational Commuting Loops)**: for $d > 0$, commuting
invertible rational matrices $A$, and $c_i \ne 0$, non-termination holds iff the dual orbit is
salient or reduces via $w \ne 0$ to dimension `quotientDim A w < d`. -/
theorem exists_nonzero_vectorOrbit_subset_polyhedralCone_rat_iff {d k n : ℕ} (hd : 0 < d)
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0) :
    (∃ v : Fin d → ℝ, v ≠ 0 ∧ vectorOrbit (fun j ↦ ratToRealMat (A j)) v ⊆
        (polyhedralCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ↔
    IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
      (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∨
    (¬ IsSalientSet (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
      ∃ w : Fin d → ℚ, w ≠ 0 ∧ quotientDim A w < d ∧
        ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
        -ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
        ContainedInClosedHalfspace (setOrbit (fun j ↦ ratToRealMat (ratQuotientMatrices A w j))
          (dualCone (fun i ↦ ratToRealVec (ratQuotientProj A w (c i))) :
            Set (Fin (quotientDim A w) → ℝ)))) := by
  rw [exists_nonzero_vectorOrbit_subset_polyhedralCone_iff hA.ratToRealMat,
    containedInClosedHalfspace_setOrbit_dualCone_rat_step_iff hd hA hInv hc]

/-! ### Section 3: Genuine Computable Decision Procedure for Theorem 5 -/

/-! #### Iterative dimension-reduction transition `loopStep` and loop invariant -/

private abbrev LoopState := Bool ⊕ (ℕ × List RatMat × List (List ℚ))

private def quotBuildNextState
    (q : (ℕ × ℕ) × List (List ℚ) × (ℕ × List (List ℚ) × List RatMat)) : LoopState :=
  let k := q.1.1; let dim := q.1.2; let cs' := q.2.1; let res := q.2.2
  Sum.inr (res.1, (List.range k).map fun j ↦ listMatTranspose res.1 res.1 (res.2.2.getD j []),
    cs'.map (listMatMulVec res.1 dim res.2.1))

private theorem computable_quotBuildNextState : Computable quotBuildNextState := by
  let Q := (ℕ × ℕ) × List (List ℚ) × (ℕ × List (List ℚ) × List RatMat)
  have hk : Computable fun q : Q ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hdim : Computable fun q : Q ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hcs' : Computable fun q : Q ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hd' : Computable fun q : Q ↦ q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hPmat : Computable fun q : Q ↦ q.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hBs : Computable fun q : Q ↦ q.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hAs' := Computable.list_map (Primrec.list_range.to_comp.comp hk)
    (computable_listMatTranspose.comp
      (((hd'.comp Computable.fst).pair (hd'.comp Computable.fst)).pair
        ((Primrec.list_getD ([] : RatMat)).to_comp.comp
          (hBs.comp Computable.fst) Computable.snd))).to₂
  have hcs_next := Computable.list_map hcs' (computable_listMatMulVec.comp
    (((hd'.comp Computable.fst).pair (hdim.comp Computable.fst)).pair
      ((hPmat.comp Computable.fst).pair Computable.snd))).to₂
  exact (Primrec.sumInr.to_comp.comp (hd'.pair (hAs'.pair hcs_next))).of_eq fun _ ↦ rfl

private abbrev QuotBranchArgs :=
  (ℕ × ℕ) × List RatMat × List (List ℚ) × List (List (List ℕ × ℚ))

private noncomputable def loopQuotBranch (k dim : ℕ) (As : List RatMat) (cs' : List (List ℚ))
    (P : List (List (List ℕ × ℚ))) : LoopState :=
  quotBuildNextState ((k, dim), cs', computeQuotientReductionData
    (dim, As, extractRatLineWitnessLists dim k cs'.length As cs' P))

private theorem computable_loopQuotBranch :
    Computable fun q : QuotBranchArgs ↦ loopQuotBranch q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hk : Computable fun q : QuotBranchArgs ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hdim : Computable fun q : QuotBranchArgs ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hAs : Computable fun q : QuotBranchArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hcs' : Computable fun q : QuotBranchArgs ↦ q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw := computable_extractRatLineWitnessLists.comp
    ((hdim.pair (hk.pair (Computable.list_length.comp hcs'))).pair
      (hAs.pair (hcs'.pair (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  have hres := computable_computeQuotientReductionData.comp (hdim.pair (hAs.pair hw))
  exact (computable_quotBuildNextState.comp ((hk.pair hdim).pair (hcs'.pair hres))).of_eq
    fun _ ↦ rfl

private abbrev SuccStepArgs := (ℕ × ℕ) × List RatMat × List (List ℚ)

private noncomputable def loopNonemptyStep
    (find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))))
    (k dim : ℕ) (As : List RatMat) (cs' : List (List ℚ)) : LoopState :=
  cond cs'.isEmpty (Sum.inl true)
    (Option.casesOn (find ((k, cs'.length), computeKernelBasisLists ((dim, k, cs'.length), As,
      cs'))) (Sum.inl true) (loopQuotBranch k dim As cs'))

private theorem computable_loopNonemptyStep
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) :
    Computable fun q : SuccStepArgs ↦ loopNonemptyStep find q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hk : Computable fun q : SuccStepArgs ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hdim : Computable fun q : SuccStepArgs ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hAs : Computable fun q : SuccStepArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hcs' : Computable fun q : SuccStepArgs ↦ q.2.2 := Computable.snd.comp Computable.snd
  have hn' := Computable.list_length.comp hcs'
  have hempty : Computable fun q : SuccStepArgs ↦ q.2.2.isEmpty :=
    (Primrec.eq.decide.to_comp.comp hn' (Computable.const 0)).of_eq fun q ↦ by cases q.2.2 <;> rfl
  have hG := computable_computeKernelBasisLists.comp
    ((hdim.pair (hk.pair hn')).pair (hAs.pair hcs'))
  have hsome := computable_loopQuotBranch.comp
    (((hk.comp Computable.fst).pair (hdim.comp Computable.fst)).pair
      ((hAs.comp Computable.fst).pair ((hcs'.comp Computable.fst).pair Computable.snd)))
  have hcases := Computable.option_casesOn (hfind.comp ((hk.pair hn').pair hG))
    (Computable.const (Sum.inl true : LoopState)) hsome.to₂
  exact (Computable.cond hempty (Computable.const (Sum.inl true : LoopState)) hcases).of_eq
    fun _ ↦ rfl

private noncomputable def loopSuccStep
    (find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))))
    (k dim : ℕ) (As : List RatMat) (cs : List (List ℚ)) : LoopState :=
  loopNonemptyStep find k dim As (filterNonzeroVecLists dim cs)

private theorem computable_loopSuccStep
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) :
    Computable fun q : SuccStepArgs ↦ loopSuccStep find q.1.1 q.1.2 q.2.1 q.2.2 :=
  ((computable_loopNonemptyStep hfind).comp (Computable.fst.pair
    ((Computable.fst.comp Computable.snd).pair (computable_filterNonzeroVecLists.comp
      ((Computable.snd.comp Computable.fst).pair (Computable.snd.comp Computable.snd)))))).of_eq
    fun _ ↦ rfl

private noncomputable def loopStep
    (find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))))
    (k : ℕ) : LoopState → LoopState
  | Sum.inl b => Sum.inl b
  | Sum.inr (0, _, _) => Sum.inl false
  | Sum.inr (d + 1, As, cs) => loopSuccStep find k (d + 1) As cs

private theorem computable_loopStep
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) :
    Computable fun q : ℕ × LoopState ↦ loopStep find q.1 q.2 := by
  let Y := (ℕ × LoopState) × (ℕ × List RatMat × List (List ℚ))
  have harg : Computable fun x : Y ↦ ((x.1.1, x.2.1), x.2.2) :=
    ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)
  have hzero : Computable fun x : Y ↦ decide (x.2.1 = 0) :=
    Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 0)
  have hright := Computable.cond hzero (Computable.const (Sum.inl false : LoopState))
    ((computable_loopSuccStep hfind).comp harg)
  refine (Computable.sumCasesOn Computable.snd
    (Primrec.sumInl.to_comp.comp (Computable.snd (α := ℕ × LoopState))).to₂ hright.to₂).of_eq
    fun ⟨k, st⟩ ↦ ?_
  cases st with | inl _ => rfl | inr r => rcases r with ⟨d, _, _⟩; cases d <;> rfl

private def StateTruth (k : ℕ) : LoopState → Prop
  | Sum.inl b => b = true
  | Sum.inr (d, As, cs) =>
    ContainedInClosedHalfspace (setOrbit
      (fun j : Fin k ↦ (ratToRealMat (Matrix.matOfLists d d (As.getD j.1 []))).transpose)
      (dualCone (fun i : Fin cs.length ↦
        ratToRealVec (Matrix.vecOfList d (cs.getD i.1 []))) : Set (Fin d → ℝ)))

private def ValidStepState (k fuel : ℕ) : LoopState → Prop
  | Sum.inl _ => True
  | Sum.inr (d, As, _) =>
    let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
    d < fuel ∧ As.length = k ∧ As = matListOfFin A ∧ AreCommuting A ∧ AreInvertible A

private theorem containedInClosedHalfspace_zero_setOrbit_iff_false
    {k : ℕ} (B : Fin k → Matrix (Fin 0) (Fin 0) ℝ) (S : Set (Fin 0 → ℝ)) :
    ContainedInClosedHalfspace (setOrbit B S) ↔ False := by
  rw [containedInClosedHalfspace_def]
  exact ⟨fun ⟨v, hv, _⟩ ↦ hv (Subsingleton.elim v 0), False.elim⟩

private theorem containedInClosedHalfspace_setOrbit_dualCone_empty {d k : ℕ} (hd : 0 < d)
    (B : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin 0 → Fin d → ℝ) :
    ContainedInClosedHalfspace (setOrbit B (dualCone c : Set (Fin d → ℝ))) := by
  rw [containedInClosedHalfspace_def]
  refine ⟨Pi.single ⟨0, hd⟩ 1, fun h0 ↦ by have h1 := congrFun h0 ⟨0, hd⟩; simp at h1, ?_⟩
  rintro _ hw; rw [mem_setOrbit] at hw; obtain ⟨m, x, hx, rfl⟩ := hw
  obtain ⟨r, _, rfl⟩ := mem_dualCone_iff.mp hx; simp [Finset.univ_eq_empty]

private theorem quotBuildNextState_invariant {d k fuel : ℕ} (hd_lt : d + 1 < fuel + 1)
    {A : Fin k → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ} (hA : AreCommuting A)
    (hInv : AreInvertible A) (cs' : List (List ℚ)) {w : Fin (d + 1) → ℚ} (hw_ne : w ≠ 0)
    (hw_pos : ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
      (dualCone (fun i : Fin cs'.length ↦ ratToRealVec (Matrix.vecOfList (d +
        1) (cs'.getD i.1 []))) : Set (Fin (d + 1) → ℝ))))
    (hw_neg : -ratToRealVec w ∈ coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
      (dualCone (fun i : Fin cs'.length ↦ ratToRealVec (Matrix.vecOfList (d +
        1) (cs'.getD i.1 []))) : Set (Fin (d + 1) → ℝ))))
    (d' : ℕ) (Pmat : List (List ℚ)) (Bs : List RatMat)
    (hres : computeQuotientReductionData (d + 1, matListOfFin A, Matrix.listOfVec w) =
      (d', Pmat, Bs)) :
    ValidStepState k fuel (quotBuildNextState ((k, d + 1), cs', (d', Pmat, Bs))) ∧
      (StateTruth k (quotBuildNextState ((k, d + 1), cs', (d', Pmat, Bs))) ↔
        ContainedInClosedHalfspace (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i : Fin cs'.length ↦
            ratToRealVec (Matrix.vecOfList (d + 1) (cs'.getD i.1 []))) :
            Set (Fin (d + 1) → ℝ)))) := by
  have hd'_eq : d' = quotientDim A w := by rw [quotientDim_def, hres]
  subst hd'_eq; dsimp only [quotBuildNextState]
  let d' := quotientDim A w
  let As' := (List.range k).map fun j ↦ listMatTranspose d' d' (Bs.getD j [])
  let cs_next := cs'.map (listMatMulVec d' (d + 1) Pmat)
  let A' : Fin k → Matrix (Fin d') (Fin d') ℚ := fun j ↦ Matrix.matOfLists d' d' (As'.getD j.1 [])
  have hA'_eq : ∀ j : Fin k, A' j = (ratQuotientMatrices A w j).transpose := fun j ↦ by
    have hget : As'.getD j.1 [] = listMatTranspose d' d' (Bs.getD j.1 []) := by
      simp [As', List.getD_eq_getElem?_getD, j.2]
    dsimp only [A']; rw [hget, matOfLists_listMatTranspose, ratQuotientMatrices_def, hres]
  have hA'_fn : A' = fun j ↦ (ratQuotientMatrices A w j).transpose := funext hA'_eq
  have hAs'_norm : As' = matListOfFin A' := by
    rw [matListOfFin_def]; refine List.ext_getElem (by simp [As']) fun j hj₁ _ ↦ ?_
    have hj : j < k := by simpa [As'] using hj₁
    have hget : As'.getD j [] = listMatTranspose d' d' (Bs.getD j []) := by
      simp [As', List.getD_eq_getElem?_getD, hj]
    simp only [As', List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change listMatTranspose d' d' (Bs.getD j []) =
      Matrix.listsOfMat (Matrix.matOfLists d' d' (As'.getD j []))
    rw [hget, listsOfMat_matOfLists_listMatTranspose]
  have hA'_comm : AreCommuting A' := by
    rw [hA'_fn]; exact (areCommuting_ratQuotientMatrices hA w).transpose
  have hA'_inv : AreInvertible A' := by
    rw [hA'_fn]; exact (areInvertible_ratQuotientMatrices hA hInv w).transpose
  refine ⟨⟨Nat.lt_of_lt_of_le (quotientDim_lt_of_ne_zero A hw_ne) (Nat.lt_succ_iff.mp hd_lt),
    by simp, hAs'_norm, hA'_comm, hA'_inv⟩, ?_⟩
  change ContainedInClosedHalfspace (setOrbit (fun j : Fin k ↦ (ratToRealMat (A' j)).transpose)
    (dualCone (fun i : Fin cs_next.length ↦
      ratToRealVec (Matrix.vecOfList d' (cs_next.getD i.1 []))) : Set (Fin d' → ℝ))) ↔ _
  have hker_sub : (LinearMap.ker (realQuotientProj A w) : Set (Fin (d + 1) → ℝ)) ⊆
      (coneHull (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
        (dualCone (fun i : Fin cs'.length ↦
          ratToRealVec (Matrix.vecOfList (d + 1) (cs'.getD i.1 []))) :
          Set (Fin (d + 1) → ℝ))) : Set (Fin (d + 1) → ℝ)) := by
    rw [ker_realQuotientProj]
    exact hA.ratToRealMat.orbitSubspace_subset_coneHull_setOrbit_dualCone hw_pos hw_neg
  have hquot := (containedInClosedHalfspace_setOrbit_dualCone_iff_quotient
    (Nat.succ_pos d) (realQuotientProj_surjective A w)
    (realQuotientProj_intertwine hA w) hker_sub).symm
  have hcs_next_len : cs_next.length = cs'.length := by simp [cs_next]
  have hB_eq : (fun j : Fin k ↦ (ratToRealMat (A' j)).transpose) =
      fun j ↦ ratToRealMat (ratQuotientMatrices A w j) := funext fun j ↦ by
    rw [← ratToRealMat_transpose, hA'_eq j, Matrix.transpose_transpose]
  have hPmat_eq : Matrix.matOfLists d' (d + 1) Pmat = ratQuotientProjMat A w := by
    rw [ratQuotientProjMat_def, hres]
  have hmul_eq (i : ℕ) (hi : i < cs'.length) :
      ratToRealVec (Matrix.vecOfList d' (cs_next.getD i [])) =
        realQuotientProj A w (ratToRealVec (Matrix.vecOfList (d + 1) (cs'.getD i []))) := by
    have hget : cs_next.getD i [] = listMatMulVec d' (d + 1) Pmat (cs'.getD i []) := by
      simp [cs_next, List.getD_eq_getElem?_getD, hi]
    rw [hget, vecOfList_listMatMulVec, realQuotientProj_ratToRealVec, ratQuotientProj_def,
      Matrix.mulVecLin_apply, hPmat_eq]
  have hdual_eq :
      dualCone (fun i : Fin cs_next.length ↦
        ratToRealVec (Matrix.vecOfList d' (cs_next.getD i.1 []))) =
      dualCone (fun i : Fin cs'.length ↦
        realQuotientProj A w (ratToRealVec (Matrix.vecOfList (d + 1) (cs'.getD i.1 [])))) :=
    dualCone_congr_set
      (fun i ↦ by rw [hmul_eq i.1 (hcs_next_len ▸ i.2)]; exact generator_mem_dualCone _ ⟨i.1,
        hcs_next_len ▸ i.2⟩)
      (fun i ↦ by rw [← hmul_eq i.1 i.2]; exact generator_mem_dualCone _ ⟨i.1,
        hcs_next_len.symm ▸ i.2⟩)
  rw [hB_eq, hdual_eq]; exact hquot

private theorem loopStep_invariant
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind_some : ∀ k n G, (find ((k, n), G)).isSome ↔
      ∃ f ∈ MvPolynomial.polySpanRealOfLists k n G, IsNontrivialNonnegPolyTuple f)
    (hfind_spec : ∀ k n G P, find ((k, n), G) = some P →
      MvPolynomial.tupleOfMonomialLists k n P ∈
        MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
      IsNontrivialNonnegPolyTuple (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)))
    {k fuel : ℕ} {st : LoopState} (hst : ValidStepState k (fuel + 1) st) :
    ValidStepState k fuel (loopStep find k st) ∧
      (StateTruth k (loopStep find k st) ↔ StateTruth k st) := by
  cases st with
  | inl b => exact ⟨trivial, Iff.rfl⟩
  | inr r =>
    rcases r with ⟨d, As, cs⟩
    cases d with
    | zero =>
      refine ⟨trivial, ?_⟩; change (false = true) ↔ ContainedInClosedHalfspace (setOrbit _ _)
      rw [containedInClosedHalfspace_zero_setOrbit_iff_false]; simp
    | succ d =>
      let A : Fin k → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
        fun j ↦ Matrix.matOfLists (d + 1) (d + 1) (As.getD j.1 [])
      rcases hst with ⟨hd_lt, _, hAs_norm, hA, hInv⟩
      let cs' := filterNonzeroVecLists (d + 1) cs
      let c' : Fin cs'.length → Fin (d + 1) → ℚ :=
        fun i ↦ Matrix.vecOfList (d + 1) (cs'.getD i.1 [])
      have hc' : ∀ i : Fin cs'.length, c' i ≠ 0 := fun i ↦
        vecOfList_ne_zero_of_mem_filterNonzeroVecLists (cs := cs) <| by
          change cs'.getD i.1 [] ∈ cs'
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
          exact List.getElem_mem i.2
      have hc'_real : ∀ i : Fin cs'.length, ratToRealVec (c' i) ≠ 0 :=
        fun i h0 ↦ hc' i (ratToRealVec_eq_zero.mp h0)
      have htruth_eq : StateTruth k (Sum.inr (d + 1, As, cs)) ↔
          ContainedInClosedHalfspace (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
            (dualCone (fun i ↦ ratToRealVec (c' i)) : Set (Fin (d + 1) → ℝ))) := by
        change ContainedInClosedHalfspace (setOrbit _ _) ↔ _; rw [dualCone_filterNonzeroVecLists]
      dsimp only [loopStep, loopSuccStep, loopNonemptyStep]; rw [htruth_eq]
      cases hnil : cs'.isEmpty with
      | true =>
        dsimp only [cond]; refine ⟨trivial, ?_⟩; change (true = true) ↔ _
        have hlen0 : cs'.length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hnil)
        let c0 : Fin 0 → Fin (d + 1) → ℝ := Fin.elim0
        have hdc0 : dualCone (fun i : Fin cs'.length ↦ ratToRealVec (c' i)) = dualCone c0 :=
          dualCone_congr_set
            (fun i ↦ False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.2 hlen0)))
            (fun j ↦ Fin.elim0 j)
        refine iff_of_true rfl ?_
        rw [hdc0]; exact containedInClosedHalfspace_setOrbit_dualCone_empty (Nat.succ_pos d) _ c0
      | false =>
        dsimp only [cond]
        let G := computeKernelBasisLists ((d + 1, k, cs'.length), As, cs')
        cases hfind : find ((k, cs'.length), G) with
        | none =>
          refine ⟨trivial, ?_⟩; change (true = true) ↔ ContainedInClosedHalfspace (setOrbit _ _)
          have hnot_ex : ¬ ∃ f ∈ MvPolynomial.polySpanRealOfLists k cs'.length G,
              IsNontrivialNonnegPolyTuple f := by rw [← hfind_some k cs'.length G, hfind]; decide
          rw [polySpanRealOfLists_computeKernelBasisLists_eq_kernelSubmodule (d + 1) k cs'.length
            As cs' hA, ← not_isSalientSet_setOrbit_dualCone_iff_exists_kernelSubmodule
            hA.ratToRealMat hInv.ratToRealMat hc'_real, not_not] at hnot_ex
          exact iff_of_true rfl
            (containedInClosedHalfspace_of_isSalientSet (Nat.succ_pos d) hnot_ex)
        | some P =>
          dsimp only [Option.casesOn, loopQuotBranch]
          let w := extractRatLineWitnessLists (d + 1) k cs'.length As cs' P
          have hres_eq : computeQuotientReductionData (d + 1, matListOfFin A,
              Matrix.listOfVec (Matrix.vecOfList (d + 1) w)) =
              computeQuotientReductionData (d + 1, As, w) := by
            rw [← hAs_norm, listOfVec_vecOfList_eq_normVec,
              normVec_eq_self_of_length (length_extractRatLineWitnessLists _ _ _ _ _ _)]
          have hspecP := hfind_spec k cs'.length G P hfind
          have ht_eval : evalDualPolyVec (fun j ↦ ratToRealMat (A j))
              (fun i ↦ ratToRealVec (c' i))
              (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k cs'.length P)) = 0 := by
            rw [evalDualPolyVec_eq_phiEval, ← mem_kernelSubmodule hA.ratToRealMat,
              ratToRealPolyTuple_mem_kernelSubmodule_iff hA c',
              ← polySpanOfList_computeKernelBasisLists_eq_kernelSubmodule (d + 1) k cs'.length
              As cs' hA]
            exact hspecP.1
          obtain ⟨hw_ne, hw_pos, hw_neg⟩ := extractRatLineWitness_spec hInv hc' P hspecP.2 ht_eval
          rw [← vecOfList_extractRatLineWitnessLists (d + 1) k cs'.length As cs' P]
            at hw_ne hw_pos hw_neg
          exact quotBuildNextState_invariant hd_lt hA hInv cs' hw_ne hw_pos hw_neg
            (computeQuotientReductionData (d + 1, As, w)).1
            (computeQuotientReductionData (d + 1, As, w)).2.1
            (computeQuotientReductionData (d + 1, As, w)).2.2 hres_eq

private def loopInitState (p : (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) : LoopState :=
  Sum.inr (p.1.1, (List.range p.1.2.1).map fun j ↦ normMat p.1.1 (p.2.1.getD j []),
    (List.range p.1.2.2).map fun i ↦ p.2.2.getD i [])

private theorem computable_loopInitState : Computable loopInitState := by
  let P := (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)
  have hd : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hAs₀ := Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
    (computable_normMat.comp ((hd.comp (Computable.fst (α := P))).pair
      ((Primrec.list_getD ([] : RatMat)).to_comp.comp
        ((Computable.fst.comp Computable.snd).comp (Computable.fst (α := P))) Computable.snd))).to₂
  have hcs₀ := Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    ((Primrec.list_getD ([] : List ℚ)).to_comp.comp
      ((Computable.snd.comp Computable.snd).comp (Computable.fst (α := P))) Computable.snd).to₂
  exact (Primrec.sumInr.to_comp.comp (hd.pair (hAs₀.pair hcs₀))).of_eq fun _ ↦ rfl

private noncomputable def loopRun
    (find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))))
    (p : (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) : LoopState :=
  Nat.rec (loopInitState p) (fun _ st ↦ loopStep find p.1.2.1 st) (p.1.1 + 1)

private theorem computable_loopRun_step
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) :
    Computable₂ fun (x : ((ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) × ℕ)
        (ns : ℕ × LoopState) ↦ loopStep find x.1.1.2.1 ns.2 := by
  have hk : Computable fun p :
      (((ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) × ℕ) × (ℕ × LoopState) ↦
      p.1.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)))
  have hst : Computable fun p :
      (((ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) × ℕ) × (ℕ × LoopState) ↦ p.2.2 :=
    Computable.snd.comp Computable.snd
  have hcomp : Computable fun p :
      (((ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) × ℕ) × (ℕ × LoopState) ↦
      loopStep find p.1.1.1.2.1 p.2.2 :=
    ((computable_loopStep hfind).comp (hk.pair hst)).of_eq fun _ ↦ rfl
  exact Computable₂.mk hcomp

private theorem computable_loopRun_fuel
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) :
    Computable fun x : ((ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) × ℕ ↦
      Nat.rec (motive := fun _ ↦ LoopState)
        (loopInitState x.1) (fun _ st ↦ loopStep find x.1.1.2.1 st) x.2 := by
  refine (Computable.nat_rec Computable.snd (computable_loopInitState.comp Computable.fst)
    (computable_loopRun_step hfind)).of_eq fun ⟨p, e⟩ ↦ ?_
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg (loopStep find p.1.2.1) ih

private theorem computable_loopRun
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) : Computable (loopRun find) := by
  let P := (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)
  have hn : Computable fun p : P ↦ p.1.1 + 1 :=
    Computable.succ.comp (Computable.fst.comp Computable.fst)
  refine ((computable_loopRun_fuel hfind).comp (Computable.id.pair hn)).of_eq fun p ↦ ?_
  rfl

private noncomputable def loopDecide
    (find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ))))
    (p : (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)) : Bool :=
  Sum.elim id (fun _ ↦ false) (loopRun find p)

private theorem computable_loopDecide
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind : Computable find) : Computable (loopDecide find) :=
  (Computable.sumCasesOn (computable_loopRun hfind)
    (Computable.snd (α := (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ))).to₂
    (Computable.const false).to₂).of_eq fun p ↦ by
      dsimp only [loopDecide]; cases loopRun find p <;> rfl

private theorem nat_rec_iter_succ {α : Type*} (f : α → α) (m : ℕ) (p : α) :
    Nat.rec (motive := fun _ ↦ α) p (fun _ s ↦ f s) (m + 1) =
      Nat.rec (motive := fun _ ↦ α) (f p) (fun _ s ↦ f s) m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => exact congrArg f (ih p)

private theorem loopDecide_rec_iff
    {find : ((ℕ × ℕ) × List (List (List (List ℕ × ℚ)))) → Option (List (List (List ℕ × ℚ)))}
    (hfind_some : ∀ k n G, (find ((k, n), G)).isSome ↔
      ∃ f ∈ MvPolynomial.polySpanRealOfLists k n G, IsNontrivialNonnegPolyTuple f)
    (hfind_spec : ∀ k n G P, find ((k, n), G) = some P →
      MvPolynomial.tupleOfMonomialLists k n P ∈
        MvPolynomial.polySpanOfList (G.map (MvPolynomial.tupleOfMonomialLists k n)) ∧
      IsNontrivialNonnegPolyTuple (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n P)))
    (k fuel : ℕ) (st : LoopState) (hst : ValidStepState k fuel st) :
    Sum.elim id (fun _ ↦ false) (Nat.rec st (fun _ s ↦ loopStep find k s) fuel) = true ↔
      StateTruth k st := by
  induction fuel generalizing st with
  | zero => cases st with | inl _ => rfl | inr _ => exact (Nat.not_lt_zero _ hst.1).elim
  | succ fuel ih =>
    rw [nat_rec_iter_succ (loopStep find k) fuel st]
    have hinv := loopStep_invariant hfind_some hfind_spec hst
    exact (ih (loopStep find k st) hinv.1).trans hinv.2

/-! #### Flagship Theorem 5 Computable Deciders and `ComputablePred` Theorems -/

/-- **Theorem 5 (Uniform `Computable` Decider)**: there exists a total `Computable` boolean decider
over `((ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ))` deciding, for *all* commuting
invertible rational matrices $A_1, \dots, A_k \in \mathbb{Q}^{d \times d}$ and *all* rational
constraint vectors $c_1, \dots, c_n \in \mathbb{Q}^d$ (no restriction on $d$, $n$, or $c_i \ne 0$),
whether $\exists v \in \mathbb{R}^d \setminus \{0\}$ with
$\langle A_1, \dots, A_k \rangle \cdot v \subseteq \mathcal{C}$. -/
theorem exists_computable_loopNonTerminationDecider :
    ∃ dec : ((ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ)) → Bool,
      Computable dec ∧
      ∀ (d k n : ℕ) (As : List (List (List ℚ))) (cs : List (List ℚ)),
        let A : Fin k → Matrix (Fin d) (Fin d) ℚ :=
          fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
        let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
        AreCommuting A → AreInvertible A →
          (dec ((d, k, n), As, cs) = true ↔
            ∃ v : Fin d → ℝ, v ≠ 0 ∧
              vectorOrbit (fun j ↦ ratToRealMat (A j)) v ⊆
                (polyhedralCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) := by
  obtain ⟨find, hfind_comp, hfind_some, hfind_spec⟩ := exists_computable_findPositivePolyTupleLists
  refine ⟨loopDecide find, computable_loopDecide hfind_comp, fun d k n As cs hA hInv ↦ ?_⟩
  let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
  let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
  let As₀ : List RatMat := (List.range k).map fun j ↦ normMat d (As.getD j [])
  let cs₀ : List (List ℚ) := (List.range n).map fun i ↦ cs.getD i []
  let A₀ : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As₀.getD j.1 [])
  have hA₀_eq : A₀ = A := funext fun j ↦ by
    have hget : As₀.getD j.1 [] = normMat d (As.getD j.1 []) := by
      simp [As₀, List.getD_eq_getElem?_getD, j.2]
    dsimp only [A₀]; rw [hget, matOfLists_normMat]
  have hAs₀_norm : As₀ = matListOfFin A₀ := by
    rw [matListOfFin_def]; refine List.ext_getElem (by simp [As₀]) fun j hj₁ _ ↦ ?_
    have hj : j < k := by simpa [As₀] using hj₁
    simp only [As₀, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change normMat d (As.getD j []) = Matrix.listsOfMat (A₀ ⟨j, hj⟩)
    rw [hA₀_eq]; exact (listsOfMat_matOfLists_eq_normMat d (As.getD j [])).symm
  have hA₀_comm : AreCommuting A₀ := hA₀_eq ▸ hA
  have hA₀_inv : AreInvertible A₀ := hA₀_eq ▸ hInv
  have hvalid : ValidStepState k (d + 1) (Sum.inr (d, As₀, cs₀)) :=
    ⟨Nat.lt_succ_self d, by simp [As₀], hAs₀_norm, hA₀_comm, hA₀_inv⟩
  have hrec := loopDecide_rec_iff hfind_some hfind_spec k (d + 1) (Sum.inr (d, As₀, cs₀)) hvalid
  change loopDecide find ((d, k, n), As, cs) = true ↔ _
  rw [show loopDecide find ((d, k, n), As, cs) = Sum.elim id (fun _ ↦ false)
    (Nat.rec (Sum.inr (d, As₀, cs₀) : LoopState) (fun _ st ↦ loopStep find k st) (d + 1)) from
    rfl, hrec]
  dsimp only [StateTruth]
  have hA_eq' : (fun j : Fin k ↦ (ratToRealMat (A₀ j)).transpose) =
      fun j : Fin k ↦ (ratToRealMat (A j)).transpose := by rw [hA₀_eq]
  have hcs₀_len : cs₀.length = n := by simp [cs₀]
  have hget (i : ℕ) (hi : i < n) : cs₀.getD i [] = cs.getD i [] := by
    simp [cs₀, List.getD_eq_getElem?_getD, hi]
  have hdual_eq :
      dualCone (fun i : Fin cs₀.length ↦ ratToRealVec (Matrix.vecOfList d (cs₀.getD i.1 []))) =
      dualCone (fun i : Fin n ↦ ratToRealVec (c i)) :=
    dualCone_congr_set
      (fun i ↦ by
        rw [hget i.1 (hcs₀_len ▸ i.2)]; exact generator_mem_dualCone _ ⟨i.1, hcs₀_len ▸ i.2⟩)
      (fun i ↦ by
        dsimp only [c]; rw [← hget i.1 i.2]
        exact generator_mem_dualCone _ ⟨i.1, hcs₀_len.symm ▸ i.2⟩)
  rw [hA_eq', hdual_eq, exists_nonzero_vectorOrbit_subset_polyhedralCone_iff hA.ratToRealMat]

private def ratMatMulEntry (d : ℕ) (M₁ M₂ : RatMat) (r s : ℕ) : ℚ :=
  ((List.range d).map fun t ↦ listMatEntry M₁ r t * listMatEntry M₂ t s).sum

private theorem computable_ratMatMulEntry_aux :
    Computable fun x : (ℕ × RatMat × RatMat) × (ℕ × ℕ) ↦
      ratMatMulEntry x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  let X := (ℕ × RatMat × RatMat) × (ℕ × ℕ)
  have hterm : Computable fun p : X × ℕ ↦
      listMatEntry p.1.1.2.1 p.1.2.1 p.2 * listMatEntry p.1.1.2.2 p.2 p.1.2.2 :=
    (computable_listMatEntry (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp
      Computable.fst))) (Computable.fst.comp (Computable.snd.comp Computable.fst))
      Computable.snd).mul (computable_listMatEntry (Computable.snd.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst))) Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  exact (Computable.list_sum <| Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hterm.to₂).of_eq
    fun _ ↦ rfl

private abbrev CommQ := (ℕ × ℕ) × List RatMat

private theorem computablePred_comm_entry :
    ComputablePred fun x : (((CommQ × ℕ) × ℕ) × ℕ) × ℕ ↦
      ratMatMulEntry x.1.1.1.1.1.1 (x.1.1.1.1.2.getD x.1.1.1.2 [])
        (x.1.1.1.1.2.getD x.1.1.2 []) x.1.2 x.2 =
      ratMatMulEntry x.1.1.1.1.1.1 (x.1.1.1.1.2.getD x.1.1.2 [])
        (x.1.1.1.1.2.getD x.1.1.1.2 []) x.1.2 x.2 := by
  let X := (((CommQ × ℕ) × ℕ) × ℕ) × ℕ
  have hd : Computable fun x : X ↦ x.1.1.1.1.1.1 := Computable.fst.comp (Computable.fst.comp
    (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have hAs : Computable fun x : X ↦ x.1.1.1.1.2 := Computable.snd.comp
    (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
  have hAi : Computable fun x : X ↦ x.1.1.1.1.2.getD x.1.1.1.2 [] :=
    (Primrec.list_getD ([] : RatMat)).to_comp.comp hAs
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
  have hAj : Computable fun x : X ↦ x.1.1.1.1.2.getD x.1.1.2 [] :=
    (Primrec.list_getD ([] : RatMat)).to_comp.comp hAs
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hrs : Computable fun x : X ↦ (x.1.2, x.2) :=
    (Computable.snd.comp Computable.fst).pair Computable.snd
  have hl : Computable fun x : X ↦
      ratMatMulEntry x.1.1.1.1.1.1 (x.1.1.1.1.2.getD x.1.1.1.2 [])
        (x.1.1.1.1.2.getD x.1.1.2 []) x.1.2 x.2 :=
    (computable_ratMatMulEntry_aux.comp ((hd.pair (hAi.pair hAj)).pair hrs)).of_eq fun _ ↦ rfl
  have hr : Computable fun x : X ↦
      ratMatMulEntry x.1.1.1.1.1.1 (x.1.1.1.1.2.getD x.1.1.2 [])
        (x.1.1.1.1.2.getD x.1.1.1.2 []) x.1.2 x.2 :=
    (computable_ratMatMulEntry_aux.comp ((hd.pair (hAj.pair hAi)).pair hrs)).of_eq fun _ ↦ rfl
  exact hl.computablePred_eq hr

private theorem computablePred_comm_s :
    ComputablePred fun x : ((CommQ × ℕ) × ℕ) × ℕ ↦ ∀ s < x.1.1.1.1.1,
      ratMatMulEntry x.1.1.1.1.1 (x.1.1.1.2.getD x.1.1.2 [])
        (x.1.1.1.2.getD x.1.2 []) x.2 s =
      ratMatMulEntry x.1.1.1.1.1 (x.1.1.1.2.getD x.1.2 [])
        (x.1.1.1.2.getD x.1.1.2 []) x.2 s :=
  (computablePred_forall_lt (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
    (Computable.fst.comp Computable.fst)))) computablePred_comm_entry).of_eq fun _ ↦ Iff.rfl

private theorem computablePred_comm_rs :
    ComputablePred fun x : (CommQ × ℕ) × ℕ ↦ ∀ r < x.1.1.1.1, ∀ s < x.1.1.1.1,
      ratMatMulEntry x.1.1.1.1 (x.1.1.2.getD x.1.2 []) (x.1.1.2.getD x.2 []) r s =
      ratMatMulEntry x.1.1.1.1 (x.1.1.2.getD x.2 []) (x.1.1.2.getD x.1.2 []) r s :=
  (computablePred_forall_lt (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
    Computable.fst))) computablePred_comm_s).of_eq fun _ ↦ Iff.rfl

private theorem computablePred_comm_jrs :
    ComputablePred fun x : CommQ × ℕ ↦ ∀ j < x.1.1.2, ∀ r < x.1.1.1, ∀ s < x.1.1.1,
      ratMatMulEntry x.1.1.1 (x.1.2.getD x.2 []) (x.1.2.getD j []) r s =
      ratMatMulEntry x.1.1.1 (x.1.2.getD j []) (x.1.2.getD x.2 []) r s :=
  (computablePred_forall_lt (Computable.snd.comp (Computable.fst.comp Computable.fst))
    computablePred_comm_rs).of_eq fun _ ↦ Iff.rfl

private theorem computablePred_areCommutingLists :
    ComputablePred fun q : (ℕ × ℕ) × List RatMat ↦
      AreCommuting (fun j : Fin q.1.2 ↦ Matrix.matOfLists q.1.1 q.1.1 (q.2.getD j.1 [])) := by
  have hall := computablePred_forall_lt (Computable.snd.comp Computable.fst)
    computablePred_comm_jrs
  refine hall.of_eq fun ⟨⟨d, k⟩, As⟩ ↦ ?_; rw [areCommuting_def]
  constructor
  · intro h i j; ext r s
    simpa [Matrix.mul_apply, list_sum_map_range, ratMatMulEntry, listMatEntry_def] using
      h i.1 i.2 j.1 j.2 r.1 r.2 s.1 s.2
  · intro h i hi j hj r hr s hs
    simpa [Matrix.mul_apply, list_sum_map_range, ratMatMulEntry, listMatEntry_def] using
      congrFun (congrFun (h ⟨i, hi⟩ ⟨j, hj⟩) ⟨r, hr⟩) ⟨s, hs⟩

private theorem isUnit_matOfLists_iff_charpoly_zero_coeff_ne_zero (d : ℕ) (M : RatMat) :
    IsUnit (Matrix.matOfLists d d M) ↔ (Matrix.computeCharpolyRat (d, M)).getD 0 0 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff,
    Matrix.getD_computeCharpolyRat_eq_coeff, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), h⟩⟩

private theorem computablePred_areInvertibleLists :
    ComputablePred fun q : (ℕ × ℕ) × List RatMat ↦
      AreInvertible (fun j : Fin q.1.2 ↦ Matrix.matOfLists q.1.1 q.1.1 (q.2.getD j.1 [])) := by
  let X := ((ℕ × ℕ) × List RatMat) × ℕ
  have harg : Computable fun x : X ↦ (x.1.1.1, x.1.2.getD x.2 []) :=
    (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Primrec.list_getD ([] : RatMat)).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)
  have hne0 := (((Primrec.list_getD (0 : ℚ)).to_comp.comp
    (Matrix.computable_computeCharpolyRat.comp harg) (Computable.const 0)).computablePred_eq
    (Computable.const (0 : ℚ))).not
  refine (computablePred_forall_lt (Computable.snd.comp Computable.fst) hne0).of_eq
    fun ⟨⟨d, k⟩, As⟩ ↦ ?_; rw [areInvertible_def]
  exact ⟨fun h j ↦ (isUnit_matOfLists_iff_charpoly_zero_coeff_ne_zero d _).mpr (h j.1 j.2),
    fun h j hj ↦ (isUnit_matOfLists_iff_charpoly_zero_coeff_ne_zero d _).mp (h ⟨j, hj⟩)⟩

/-- **Theorem 5 (Uniform `ComputablePred`)**: deciding
`AreCommuting ∧ AreInvertible ∧ non-termination` over `((d, k, n), As, cs)` is a
`ComputablePred`. -/
theorem computablePred_validLoopNonTermination :
    ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ) ↦
      let d := x.1.1; let k := x.1.2.1; let n := x.1.2.2
      let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (x.2.1.getD j.1 [])
      let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (x.2.2.getD i.1 [])
      AreCommuting A ∧ AreInvertible A ∧
        ∃ v : Fin d → ℝ, v ≠ 0 ∧
          vectorOrbit (fun j ↦ ratToRealMat (A j)) v ⊆
            (polyhedralCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ)) := by
  obtain ⟨dec, hdec_comp, hdec_spec⟩ := exists_computable_loopNonTerminationDecider
  let P := (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ)
  have harg : Computable fun x : P ↦ ((x.1.1, x.1.2.1), x.2.1) :=
    ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp (Computable.snd.comp
      Computable.fst))).pair (Computable.fst.comp Computable.snd)
  refine ((computablePred_comp computablePred_areCommutingLists harg).and
    ((computablePred_comp computablePred_areInvertibleLists harg).and
      (hdec_comp.computablePred_eq (Computable.const true)))).of_eq fun ⟨⟨d, k, n⟩, As, cs⟩ ↦ ?_
  dsimp only
  exact and_congr_right fun hA ↦ and_congr_right fun hInv ↦ hdec_spec d k n As cs hA hInv

/-- Canonical `Primcodable` instance on finite matrices via `Matrix.of.symm`. -/
scoped instance instPrimcodableMatrix {m n : ℕ} {α : Type*} [Primcodable α] :
    Primcodable (Matrix (Fin m) (Fin n) α) :=
  Primcodable.ofEquiv (Fin m → Fin n → α) Matrix.of.symm

private def encodeLoopInput (d k n : ℕ)
    (x : (Fin k → Matrix (Fin d) (Fin d) ℚ) × (Fin n → Fin d → ℚ)) :
    (ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ) :=
  ((d, k, n), matListOfFin x.1, List.ofFn fun i ↦ Matrix.listOfVec (x.2 i))

private theorem computable_encodeLoopInput (d k n : ℕ) : Computable (encodeLoopInput d k n) := by
  have hlists : Primrec (Matrix.listsOfMat : Matrix (Fin d) (Fin d) ℚ → List (List ℚ)) :=
    (Primrec.list_ofFn fun i ↦ Primrec.list_ofFn fun j ↦ Primrec.fin_app.comp
      (Primrec.fin_app.comp (Primrec.of_equiv (e := Matrix.of.symm)) (Primrec.const i))
      (Primrec.const j)).of_eq fun M ↦ (Matrix.listsOfMat_def M).symm
  have hmatList : Primrec (matListOfFin : (Fin k → Matrix (Fin d) (Fin d) ℚ) → List RatMat) :=
    (Primrec.list_ofFn fun j ↦ hlists.comp (Primrec.fin_app.comp Primrec.id
      (Primrec.const j))).of_eq fun A ↦ (matListOfFin_def A).symm
  have hvec : Primrec (Matrix.listOfVec : (Fin d → ℚ) → List ℚ) :=
    (Primrec.list_ofFn fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const i)).of_eq
      fun v ↦ (Matrix.listOfVec_def v).symm
  have hcs : Primrec fun c : Fin n → Fin d → ℚ ↦ List.ofFn fun i ↦ Matrix.listOfVec (c i) :=
    Primrec.list_ofFn fun i ↦ hvec.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i))
  exact ((Computable.const (d, k, n)).pair
    ((hmatList.to_comp.comp Computable.fst).pair (hcs.to_comp.comp Computable.snd))).of_eq
    fun _ ↦ rfl

private theorem matOfLists_encodeLoopInput {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (j : Fin k) : Matrix.matOfLists d d ((matListOfFin A).getD j.1 []) = A j := by
  simp [matListOfFin_def, List.getD_eq_getElem?_getD, j.2]

private theorem vecOfList_encodeLoopInput {d n : ℕ} (c : Fin n → Fin d → ℚ) (i : Fin n) :
    Matrix.vecOfList d ((List.ofFn fun l ↦ Matrix.listOfVec (c l)).getD i.1 []) = c i := by
  simp [List.getD_eq_getElem?_getD, i.2]

/-- **Theorem 5 (Fixed-Dimension `Computable` Decider)** on
`(Fin k → Matrix (Fin d) (Fin d) ℚ) × (Fin n → Fin d → ℚ)`. -/
theorem exists_computable_loopNonTerminationDecider_fixed (d k n : ℕ) :
    ∃ dec : (Fin k → Matrix (Fin d) (Fin d) ℚ) × (Fin n → Fin d → ℚ) → Bool,
      Computable dec ∧
      ∀ (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ),
        AreCommuting A → AreInvertible A →
          (dec (A, c) = true ↔
            ∃ v : Fin d → ℝ, v ≠ 0 ∧
              vectorOrbit (fun j ↦ ratToRealMat (A j)) v ⊆
                (polyhedralCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) := by
  obtain ⟨dec, hdec_comp, hdec_spec⟩ := exists_computable_loopNonTerminationDecider
  refine ⟨fun x ↦ dec (encodeLoopInput d k n x), hdec_comp.comp (computable_encodeLoopInput d k n),
    fun A c hA hInv ↦ ?_⟩
  have hspec := hdec_spec d k n (matListOfFin A) (List.ofFn fun i ↦ Matrix.listOfVec (c i))
  simp only [matOfLists_encodeLoopInput, vecOfList_encodeLoopInput] at hspec; exact hspec hA hInv

/-- **Theorem 5 (Fixed-Dimension `ComputablePred`)** on
`(Fin k → Matrix (Fin d) (Fin d) ℚ) × (Fin n → Fin d → ℚ)`. -/
theorem computablePred_validLoopNonTermination_fixed (d k n : ℕ) :
    ComputablePred fun x : (Fin k → Matrix (Fin d) (Fin d) ℚ) × (Fin n → Fin d → ℚ) ↦
      AreCommuting x.1 ∧ AreInvertible x.1 ∧
        ∃ v : Fin d → ℝ, v ≠ 0 ∧
          vectorOrbit (fun j ↦ ratToRealMat (x.1 j)) v ⊆
            (polyhedralCone (fun i ↦ ratToRealVec (x.2 i)) : Set (Fin d → ℝ)) := by
  refine (computablePred_comp computablePred_validLoopNonTermination
    (computable_encodeLoopInput d k n)).of_eq fun ⟨A, c⟩ ↦ ?_
  dsimp only [encodeLoopInput]; simp only [matOfLists_encodeLoopInput, vecOfList_encodeLoopInput]

end Papers.arxiv_2302_01003

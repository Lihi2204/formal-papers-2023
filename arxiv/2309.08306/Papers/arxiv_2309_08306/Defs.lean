/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert.PaleyWiener
public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Hitt

import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Operator
import Mathlib.Topology.Separation.Hausdorff

/-!
# Foundational Definitions, Hitt Characterization, and Cyclic Semigroup Spans

Paper-wide definitions, Hitt's characterization, commutative semigroup diagrams, and cyclic
exponential spans from Section 1 and Section 3 of Y. Liang and J. R. Partington, *Cyclic nearly
invariant subspaces for semigroups of isometries* (`main.tex`,
lines 95–160 and 291–300, arXiv:2309.08306v1).

## Main declarations
- `Papers.arxiv_2309_08306.IsNearlyC0SemigroupInvariant`,
  `Papers.arxiv_2309_08306.cyclicNearlyC0SemigroupInvariant`: Definition 1.2 (`main.tex:145`).
- `Papers.arxiv_2309_08306.existsUnique_hitt_extremal_vanishing_zero`,
  `Papers.arxiv_2309_08306.hitt_characterization_of_ne_bot`,
  `Papers.arxiv_2309_08306.isNearlyBackwardShiftInvariant_iff_hitt`:
  Theorem 1.1 (`main.tex:97`).
- `halfLineLaplace_conj_halfLineShift`, `cayleyHardyEquiv_symm_conj_halfPlaneMul`,
  `cayleyHardyEquiv_conj_diskExpMul`: commutative shift/Laplace/Cayley semigroup diagram
  (`main.tex:132–138`).
- `Papers.arxiv_2309_08306.cyclicShiftSubspace`, `Papers.arxiv_2309_08306.halfPlaneSpanN`,
  `Papers.arxiv_2309_08306.diskSpanA`: cyclic spans (`main.tex:293–300`).

## Source correspondence
`main.tex` (arXiv:2309.08306v1): Theorem 1.1 (line 97, requiring $M \neq \bot$), commutative
diagram (lines 125–143), Definition 1.2 (line 145), and Section 3 notation $[f]_s$, $N(g)$, $A(h)$
(lines 293–300).
-/
public section
noncomputable section
open Filter MeasureTheory Metric Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped ENNReal InnerProductSpace NNReal Real
namespace Papers.arxiv_2309_08306

/-! ### Definition 1.2: Near $\{T(t)^*\}_{t \ge 0}$-Invariance for $C_0$-Semigroups -/
section C0SemigroupNearInvariance
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
/-- **Definition 1.2** (`main.tex:145`): near $\{T(t)^*\}$-invariance for a $C_0$-semigroup. -/
def IsNearlyC0SemigroupInvariant (T : Semigroups.StronglyContinuousSemigroup H)
    (hT : T.IsComplexLinear) (M : Submodule ℂ H) : Prop :=
  ∀ f : H, (∃ t : ℝ≥0, 0 < t ∧ T.complexLinearOperator hT t f ∈ M) → f ∈ M
/-- Definitional unfolding of `IsNearlyC0SemigroupInvariant`. -/
theorem isNearlyC0SemigroupInvariant_def (T : Semigroups.StronglyContinuousSemigroup H)
    (hT : T.IsComplexLinear) (M : Submodule ℂ H) : IsNearlyC0SemigroupInvariant T hT M =
      (∀ f : H, (∃ t : ℝ≥0, 0 < t ∧ T.complexLinearOperator hT t f ∈ M) → f ∈ M) := by rfl
/-- Explicit quantifier characterization of `IsNearlyC0SemigroupInvariant`. -/
theorem isNearlyC0SemigroupInvariant_iff {T : Semigroups.StronglyContinuousSemigroup H}
    {hT : T.IsComplexLinear} {M : Submodule ℂ H} : IsNearlyC0SemigroupInvariant T hT M ↔
      ∀ f : H, (∃ t : ℝ≥0, 0 < t ∧ T.complexLinearOperator hT t f ∈ M) → f ∈ M := Iff.rfl
/-- Equivalence between `IsNearlyC0SemigroupInvariant` and `IsNearlySemigroupInvariant`. -/
@[simp, grind =] theorem isNearlyC0SemigroupInvariant_iff_isNearlySemigroupInvariant
    {T : Semigroups.StronglyContinuousSemigroup H} {hT : T.IsComplexLinear} {M : Submodule ℂ H} :
    IsNearlyC0SemigroupInvariant T hT M ↔
      IsNearlySemigroupInvariant (T.complexLinearOperator hT) M := by
  rw [isNearlyC0SemigroupInvariant_def, isNearlySemigroupInvariant_def]
/-- The smallest closed nearly $\{T(t)^*\}_{t \ge 0}$-invariant subspace containing $f \in H$. -/
def cyclicNearlyC0SemigroupInvariant (T : Semigroups.StronglyContinuousSemigroup H)
    (hT : T.IsComplexLinear) (f : H) : Submodule ℂ H :=
  sInf {M : Submodule ℂ H | IsClosed (M : Set H) ∧ IsNearlyC0SemigroupInvariant T hT M ∧ f ∈ M}
/-- Definitional unfolding of `cyclicNearlyC0SemigroupInvariant`. -/
theorem cyclicNearlyC0SemigroupInvariant_def (T : Semigroups.StronglyContinuousSemigroup H)
    (hT : T.IsComplexLinear) (f : H) : cyclicNearlyC0SemigroupInvariant T hT f =
      sInf {M : Submodule ℂ H |
        IsClosed (M : Set H) ∧ IsNearlyC0SemigroupInvariant T hT M ∧ f ∈ M} := by rfl
/-- Identification of `cyclicNearlyC0SemigroupInvariant` with `cyclicNearlySemigroupInvariant`. -/
@[simp, grind =] theorem cyclicNearlyC0SemigroupInvariant_eq_cyclicNearlySemigroupInvariant
    (T : Semigroups.StronglyContinuousSemigroup H) (hT : T.IsComplexLinear) (f : H) :
    cyclicNearlyC0SemigroupInvariant T hT f =
      cyclicNearlySemigroupInvariant (T.complexLinearOperator hT) f := by
  simp only [cyclicNearlyC0SemigroupInvariant_def, cyclicNearlySemigroupInvariant_def,
    isNearlyC0SemigroupInvariant_iff_isNearlySemigroupInvariant]
/-- Every vector belongs to its cyclic nearly $\{T(t)^*\}_{t \ge 0}$-invariant subspace. -/
theorem mem_cyclicNearlyC0SemigroupInvariant_self (T : Semigroups.StronglyContinuousSemigroup H)
    (hT : T.IsComplexLinear) (f : H) : f ∈ cyclicNearlyC0SemigroupInvariant T hT f := by
  simp [mem_cyclicNearlySemigroupInvariant_self]
/-- `cyclicNearlyC0SemigroupInvariant T hT f` is closed. -/
theorem isClosed_cyclicNearlyC0SemigroupInvariant (T : Semigroups.StronglyContinuousSemigroup H)
    (hT : T.IsComplexLinear) (f : H) :
    IsClosed (cyclicNearlyC0SemigroupInvariant T hT f : Set H) := by
  simp [isClosed_cyclicNearlySemigroupInvariant]
/-- `cyclicNearlyC0SemigroupInvariant T hT f` satisfies `IsNearlyC0SemigroupInvariant`. -/
theorem isNearlyC0SemigroupInvariant_cyclicNearlyC0SemigroupInvariant
    (T : Semigroups.StronglyContinuousSemigroup H) (hT : T.IsComplexLinear) (f : H) :
    IsNearlyC0SemigroupInvariant T hT (cyclicNearlyC0SemigroupInvariant T hT f) := by
  rw [isNearlyC0SemigroupInvariant_iff_isNearlySemigroupInvariant,
    cyclicNearlyC0SemigroupInvariant_eq_cyclicNearlySemigroupInvariant]
  exact isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant _ f
/-- Minimality of `cyclicNearlyC0SemigroupInvariant`. -/
theorem cyclicNearlyC0SemigroupInvariant_le {T : Semigroups.StronglyContinuousSemigroup H}
    {hT : T.IsComplexLinear} {f : H} {M : Submodule ℂ H} (hM_closed : IsClosed (M : Set H))
    (hM_inv : IsNearlyC0SemigroupInvariant T hT M) (hf : f ∈ M) :
    cyclicNearlyC0SemigroupInvariant T hT f ≤ M := by
  simpa using cyclicNearlySemigroupInvariant_le hM_closed (by simpa using hM_inv) hf
/-- Specialization of `IsNearlyC0SemigroupInvariant` to `Hardy.halfLineShiftSemigroup`. -/
@[grind =] theorem isNearlyC0SemigroupInvariant_halfLineShiftSemigroup_iff
    (M : Submodule ℂ HalfLineL2) : IsNearlyC0SemigroupInvariant
      halfLineShiftSemigroup.toStronglyContinuousSemigroup
      isComplexLinear_halfLineShiftSemigroup M ↔ IsNearlySemigroupInvariant halfLineShift M := by
  rw [isNearlyC0SemigroupInvariant_iff_isNearlySemigroupInvariant,
    complexLinearOperator_halfLineShiftSemigroup]
/-- Specialization of `IsNearlyC0SemigroupInvariant` to `Hardy.halfPlaneMulSemigroup`. -/
@[grind =] theorem isNearlyC0SemigroupInvariant_halfPlaneMulSemigroup_iff
    (M : Submodule ℂ HalfPlaneHardy) : IsNearlyC0SemigroupInvariant
      halfPlaneMulSemigroup.toStronglyContinuousSemigroup
      isComplexLinear_halfPlaneMulSemigroup M ↔ IsNearlySemigroupInvariant halfPlaneMul M := by
  rw [isNearlyC0SemigroupInvariant_iff_isNearlySemigroupInvariant,
    complexLinearOperator_halfPlaneMulSemigroup]
/-- Specialization of `IsNearlyC0SemigroupInvariant` to `Hardy.diskExpMulSemigroup`. -/
@[grind =] theorem isNearlyC0SemigroupInvariant_diskExpMulSemigroup_iff
    (M : Submodule ℂ HardySpace) : IsNearlyC0SemigroupInvariant
      diskExpMulSemigroup.toStronglyContinuousSemigroup
      isComplexLinear_diskExpMulSemigroup M ↔ IsNearlySemigroupInvariant diskExpMul M := by
  rw [isNearlyC0SemigroupInvariant_iff_isNearlySemigroupInvariant,
    complexLinearOperator_diskExpMulSemigroup]
end C0SemigroupNearInvariance

/-! ### Theorem 1.1 (`\label{thm Hitt}`): Hitt's Characterization on $H^2(\mathbb{D})$ -/
section HittTheorem
private lemma orth_vanishing_zero_iff {M : Submodule ℂ HardySpace} {u : HardySpace} :
    (∀ f ∈ M, f.diskFunction 0 = 0 → ⟪u, f⟫_ℂ = 0) ↔
      ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0 :=
  ⟨fun h f ⟨hfM, hfR⟩ ↦ h f hfM ((mem_range_hardyShift_iff f).mp hfR),
   fun h f hfM hf0 ↦ h f ⟨hfM, (mem_range_hardyShift_iff f).mpr hf0⟩⟩
/-- Existence and uniqueness of Hitt's extremal unit vector $u \in M$ (`main.tex:97`). -/
theorem existsUnique_hitt_extremal_vanishing_zero {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace)) (hM_ne : M ≠ ⊥)
    (hM_inv : IsNearlyBackwardShiftInvariant M) :
    ∃! u : HardySpace, u ∈ M ∧ ‖u‖ = 1 ∧ 0 < (u.diskFunction 0).re ∧ (u.diskFunction 0).im = 0 ∧
      ∀ f ∈ M, f.diskFunction 0 = 0 → ⟪u, f⟫_ℂ = 0 := by
  simpa only [orth_vanishing_zero_iff] using existsUnique_hitt_extremal hM_closed hM_ne hM_inv
/-- **Theorem 1.1** (`\label{thm Hitt}`, `main.tex:97`, Hitt 1988): isometric multiplication
factorization $M = \mathrm{ran}\,\Phi$ over a closed $S^*$-invariant subspace $K$. -/
theorem hitt_characterization_of_ne_bot {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace)) (hM_ne : M ≠ ⊥)
    (hM_inv : IsNearlyBackwardShiftInvariant M) :
    ∃ (u : HardySpace) (K : Submodule ℂ HardySpace) (_ : IsClosed (K : Set HardySpace))
      (_ : ∀ k ∈ K, ContinuousLinearMap.adjoint hardyShift k ∈ K)
      (hK_e0 : hardyBasis 0 ∈ K) (Φ : K →ₗᵢ[ℂ] HardySpace),
      (u ∈ M ∧ ‖u‖ = 1 ∧ 0 < (u.diskFunction 0).re ∧ (u.diskFunction 0).im = 0 ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → ⟪u, f⟫_ℂ = 0) ∧
      LinearMap.range Φ.toLinearMap = M ∧
      (∀ (k : K) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
        (Φ k).diskFunction z = u.diskFunction z * (k : HardySpace).diskFunction z) ∧
      Φ ⟨hardyBasis 0, hK_e0⟩ = u ∧
      (K = ⊤ ∨ ∃ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier θ ∧ K = modelSpace θ) := by
  obtain ⟨u, ⟨huM, hu_norm, hu_re, hu_im, hu_orth⟩, _⟩ :=
    existsUnique_hitt_extremal hM_closed hM_ne hM_inv
  obtain ⟨K, hK_closed, hK_inv, hK_e0, Φ, hrange, hdisk, _, he0, hdich⟩ :=
    exists_hitt_factorization hM_closed hM_inv huM hu_norm hu_orth
  exact ⟨u, K, hK_closed, hK_inv, hK_e0, Φ,
    ⟨huM, hu_norm, hu_re, hu_im, orth_vanishing_zero_iff.mpr hu_orth⟩, hrange, hdisk, he0, hdich⟩
/-- Bidirectional Hitt characterization for nonzero closed subspaces of $H^2(\mathbb{D})$. -/
theorem isNearlyBackwardShiftInvariant_iff_hitt {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace)) (hM_ne : M ≠ ⊥) :
    IsNearlyBackwardShiftInvariant M ↔
      ∃ (u : HardySpace) (K : Submodule ℂ HardySpace) (_ : IsClosed (K : Set HardySpace))
        (_ : ∀ k ∈ K, ContinuousLinearMap.adjoint hardyShift k ∈ K) (Φ : K →ₗᵢ[ℂ] HardySpace),
        (u ∈ M ∧ ‖u‖ = 1 ∧ 0 < (u.diskFunction 0).re ∧ (u.diskFunction 0).im = 0 ∧
          ∀ f ∈ M, f.diskFunction 0 = 0 → ⟪u, f⟫_ℂ = 0) ∧
        LinearMap.range Φ.toLinearMap = M ∧
        ∀ (k : K) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
          (Φ k).diskFunction z = u.diskFunction z * (k : HardySpace).diskFunction z := by
  refine ⟨fun hinv ↦ ?_, ?_⟩
  · obtain ⟨u, K, hKc, hKi, _, Φ, hu, hrange, hdisk, _, _⟩ :=
      hitt_characterization_of_ne_bot hM_closed hM_ne hinv
    exact ⟨u, K, hKc, hKi, Φ, hu, hrange, hdisk⟩
  · rintro ⟨u, K, hKc, hKi, Φ, ⟨_, _, hu_re, _, _⟩, hrange, hdisk⟩
    have hu0 : u.diskFunction 0 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu_re; linarith
    exact hrange ▸ (isNearlyBackwardShiftInvariant_of_hitt_factorization hu0 hKc hKi Φ hdisk).2
end HittTheorem

/-! ### Commutative Semigroup Diagram (`main.tex:132–143`) and $[f]_s$ (`main.tex:293–296`) -/
section CommutativeDiagram
/-- Cyclic nearly $\{S(t)^*\}_{t \ge 0}$-invariant subspace $[f]_s$ (`main.tex:293–296`). -/
def cyclicShiftSubspace (f : HalfLineL2) : Submodule ℂ HalfLineL2 :=
  cyclicNearlySemigroupInvariant halfLineShift f
/-- Definitional unfolding of `cyclicShiftSubspace`. -/
theorem cyclicShiftSubspace_def (f : HalfLineL2) :
    cyclicShiftSubspace f = cyclicNearlySemigroupInvariant halfLineShift f := by rfl
/-- Generator membership $f \in [f]_s$. -/
theorem mem_cyclicShiftSubspace_self (f : HalfLineL2) : f ∈ cyclicShiftSubspace f :=
  mem_cyclicNearlySemigroupInvariant_self halfLineShift f
/-- Closedness of $[f]_s \subseteq L^2(0, \infty)$. -/
theorem isClosed_cyclicShiftSubspace (f : HalfLineL2) :
    IsClosed (cyclicShiftSubspace f : Set HalfLineL2) :=
  isClosed_cyclicNearlySemigroupInvariant _ f
/-- Near $\{S(t)^*\}_{t \ge 0}$-invariance of $[f]_s$. -/
theorem isNearlySemigroupInvariant_cyclicShiftSubspace (f : HalfLineL2) :
    IsNearlySemigroupInvariant halfLineShift (cyclicShiftSubspace f) :=
  isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant _ f
/-- Minimality of $[f]_s$ among closed nearly $\{S(t)^*\}_{t \ge 0}$-invariant subspaces. -/
theorem cyclicShiftSubspace_le {f : HalfLineL2} {M : Submodule ℂ HalfLineL2}
    (hM_closed : IsClosed (M : Set HalfLineL2))
    (hM_inv : IsNearlySemigroupInvariant halfLineShift M) (hf : f ∈ M) :
    cyclicShiftSubspace f ≤ M := cyclicNearlySemigroupInvariant_le hM_closed hM_inv hf
/-- Upper square (`main.tex:133–135`): $\mathcal{L} \circ S(t) \circ \mathcal{L}^{-1} = M(t)$. -/
theorem halfLineLaplace_conj_halfLineShift (t : ℝ≥0) :
    halfLineLaplace.toContinuousLinearMap ∘L halfLineShift t ∘L
      halfLineLaplace.symm.toContinuousLinearMap = halfPlaneMul t :=
  ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearMap.comp_apply]
/-- Lower square (`main.tex:135–138`): $V^{-1} \circ M(t) \circ V = T(t)$. -/
theorem cayleyHardyEquiv_symm_conj_halfPlaneMul (t : ℝ≥0) :
    cayleyHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L halfPlaneMul t ∘L
      cayleyHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap = diskExpMul t :=
  ContinuousLinearMap.ext fun h ↦ by
    change cayleyHardyEquiv.symm (halfPlaneMul t (cayleyHardyEquiv h)) = diskExpMul t h; simp
/-- Inverse lower square: $V \circ T(t) \circ V^{-1} = M(t)$. -/
theorem cayleyHardyEquiv_conj_diskExpMul (t : ℝ≥0) :
    cayleyHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L diskExpMul t ∘L
      cayleyHardyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap = halfPlaneMul t :=
  ContinuousLinearMap.ext fun g ↦ by
    change cayleyHardyEquiv (diskExpMul t (cayleyHardyEquiv.symm g)) = halfPlaneMul t g; simp
/-- Transfer of near semigroup invariance from $L^2(0, \infty)$ to $H^2(\mathbb{C}_+)$. -/
theorem isNearlySemigroupInvariant_halfLineShift_iff_map_halfLineLaplace
    (M : Submodule ℂ HalfLineL2) : IsNearlySemigroupInvariant halfLineShift M ↔
      IsNearlySemigroupInvariant halfPlaneMul (M.map halfLineLaplace.toLinearMap) :=
  isNearlySemigroupInvariant_map_iff_of_conj _ halfLineLaplace_conj_halfLineShift M
/-- Laplace image of $[f]_s$ (`main.tex:303, 311`). -/
theorem map_halfLineLaplace_cyclicShiftSubspace (f : HalfLineL2) :
    (cyclicShiftSubspace f).map halfLineLaplace.toLinearMap =
      cyclicNearlySemigroupInvariant halfPlaneMul (halfLineLaplace f) :=
  cyclicNearlySemigroupInvariant_map_of_conj _ halfLineLaplace_conj_halfLineShift f
/-- Transfer of near semigroup invariance from $H^2(\mathbb{C}_+)$ to $H^2(\mathbb{D})$. -/
theorem isNearlySemigroupInvariant_halfPlaneMul_iff_map_cayleyHardyEquiv_symm
    (M : Submodule ℂ HalfPlaneHardy) : IsNearlySemigroupInvariant halfPlaneMul M ↔
      IsNearlySemigroupInvariant diskExpMul (M.map cayleyHardyEquiv.symm.toLinearMap) :=
  isNearlySemigroupInvariant_map_iff_of_conj _ cayleyHardyEquiv_symm_conj_halfPlaneMul M
/-- Transfer of near semigroup invariance from $H^2(\mathbb{D})$ to $H^2(\mathbb{C}_+)$. -/
theorem isNearlySemigroupInvariant_diskExpMul_iff_map_cayleyHardyEquiv
    (M : Submodule ℂ HardySpace) : IsNearlySemigroupInvariant diskExpMul M ↔
      IsNearlySemigroupInvariant halfPlaneMul (M.map cayleyHardyEquiv.toLinearMap) :=
  isNearlySemigroupInvariant_map_iff_of_conj _ cayleyHardyEquiv_conj_diskExpMul M
/-- `cayleyHardyEquiv.symm` intertwines cyclic nearly semigroup-invariant hulls. -/
theorem map_cayleyHardyEquiv_symm_cyclicNearlySemigroupInvariant (g : HalfPlaneHardy) :
    (cyclicNearlySemigroupInvariant halfPlaneMul g).map cayleyHardyEquiv.symm.toLinearMap =
      cyclicNearlySemigroupInvariant diskExpMul (cayleyHardyEquiv.symm g) :=
  cyclicNearlySemigroupInvariant_map_of_conj _ cayleyHardyEquiv_symm_conj_halfPlaneMul g
/-- `cayleyHardyEquiv` intertwines cyclic nearly semigroup-invariant hulls. -/
theorem map_cayleyHardyEquiv_cyclicNearlySemigroupInvariant (h : HardySpace) :
    (cyclicNearlySemigroupInvariant diskExpMul h).map cayleyHardyEquiv.toLinearMap =
      cyclicNearlySemigroupInvariant halfPlaneMul (cayleyHardyEquiv h) :=
  cyclicNearlySemigroupInvariant_map_of_conj _ cayleyHardyEquiv_conj_diskExpMul h
end CommutativeDiagram

/-! ### Section 3 & 4 Cyclic Spans $N(g)$ and $A(h)$ (`main.tex:298–300`) -/
section CyclicSpans
/-- Closed span $N(g)$ (`main.tex:298`) over $0 \le \lambda \le \delta$. -/
def halfPlaneSpanN (δ : ℝ) (g : HalfPlaneHardy) : Submodule ℂ HalfPlaneHardy :=
  (Submodule.span ℂ {f | ∃ t : ℝ≥0, (t : ℝ) ≤ δ ∧ f = halfPlaneMul t g}).topologicalClosure
/-- Definitional unfolding of `halfPlaneSpanN`. -/
theorem halfPlaneSpanN_def (δ : ℝ) (g : HalfPlaneHardy) : halfPlaneSpanN δ g =
    (span ℂ {f | ∃ t : ℝ≥0, (t : ℝ) ≤ δ ∧ f = halfPlaneMul t g}).topologicalClosure := by rfl
/-- Closed span $A(h)$ (`main.tex:299`) over $0 \le \lambda \le \delta$. -/
def diskSpanA (δ : ℝ) (h : HardySpace) : Submodule ℂ HardySpace :=
  (span ℂ {f | ∃ t : ℝ≥0, (t : ℝ) ≤ δ ∧ f = diskExpMul t h}).topologicalClosure
/-- Definitional unfolding of `diskSpanA`. -/
theorem diskSpanA_def (δ : ℝ) (h : HardySpace) : diskSpanA δ h =
    (span ℂ {f | ∃ t : ℝ≥0, (t : ℝ) ≤ δ ∧ f = diskExpMul t h}).topologicalClosure := by rfl
/-- `halfPlaneSpanN δ g` is a closed subspace of `Hardy.HalfPlaneHardy`. -/
theorem isClosed_halfPlaneSpanN (δ : ℝ) (g : HalfPlaneHardy) :
    IsClosed (halfPlaneSpanN δ g : Set HalfPlaneHardy) := Submodule.isClosed_topologicalClosure _
/-- `diskSpanA δ h` is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_diskSpanA (δ : ℝ) (h : HardySpace) :
    IsClosed (diskSpanA δ h : Set HardySpace) := Submodule.isClosed_topologicalClosure _
/-- Every generator `halfPlaneMul t g` with `(t : ℝ) ≤ δ` lies in `halfPlaneSpanN δ g`. -/
theorem halfPlaneMul_mem_halfPlaneSpanN {δ : ℝ} {g : HalfPlaneHardy} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ δ) : halfPlaneMul t g ∈ halfPlaneSpanN δ g :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, ht, rfl⟩)
/-- For `0 ≤ δ`, the vector `g` itself belongs to `halfPlaneSpanN δ g` (at `t = 0`). -/
theorem self_mem_halfPlaneSpanN {δ : ℝ} (hδ : 0 ≤ δ) (g : HalfPlaneHardy) :
    g ∈ halfPlaneSpanN δ g := by
  simpa using halfPlaneMul_mem_halfPlaneSpanN (g := g) (t := 0) (by simpa using hδ)
/-- Every generator `diskExpMul t h` with `(t : ℝ) ≤ δ` lies in `diskSpanA δ h`. -/
theorem diskExpMul_mem_diskSpanA {δ : ℝ} {h : HardySpace} {t : ℝ≥0} (ht : (t : ℝ) ≤ δ) :
    diskExpMul t h ∈ diskSpanA δ h :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, ht, rfl⟩)
/-- For `0 ≤ δ`, the vector `h` itself belongs to `diskSpanA δ h` (at `t = 0`). -/
theorem self_mem_diskSpanA {δ : ℝ} (hδ : 0 ≤ δ) (h : HardySpace) : h ∈ diskSpanA δ h := by
  simpa using diskExpMul_mem_diskSpanA (h := h) (t := 0) (by simpa using hδ)
/-- Universal property of `halfPlaneSpanN` with respect to closed subspaces. -/
theorem halfPlaneSpanN_le_iff {δ : ℝ} {g : HalfPlaneHardy} {M : Submodule ℂ HalfPlaneHardy}
    (hM : IsClosed (M : Set HalfPlaneHardy)) :
    halfPlaneSpanN δ g ≤ M ↔ ∀ t : ℝ≥0, (t : ℝ) ≤ δ → halfPlaneMul t g ∈ M :=
  ⟨fun hle _ ht ↦ hle (halfPlaneMul_mem_halfPlaneSpanN ht), fun hgen ↦ by
    rw [halfPlaneSpanN_def]; exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by rintro _ ⟨t, ht, rfl⟩; exact hgen t ht) hM⟩
/-- Universal property of `diskSpanA` with respect to closed subspaces. -/
theorem diskSpanA_le_iff {δ : ℝ} {h : HardySpace} {M : Submodule ℂ HardySpace}
    (hM : IsClosed (M : Set HardySpace)) :
    diskSpanA δ h ≤ M ↔ ∀ t : ℝ≥0, (t : ℝ) ≤ δ → diskExpMul t h ∈ M :=
  ⟨fun hle _ ht ↦ hle (diskExpMul_mem_diskSpanA ht), fun hgen ↦ by
    rw [diskSpanA_def]; exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by rintro _ ⟨t, ht, rfl⟩; exact hgen t ht) hM⟩
/-- Monotonicity of `halfPlaneSpanN` in `δ`. -/
theorem halfPlaneSpanN_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (g : HalfPlaneHardy) :
    halfPlaneSpanN δ₁ g ≤ halfPlaneSpanN δ₂ g := (halfPlaneSpanN_le_iff
  (isClosed_halfPlaneSpanN δ₂ g)).mpr fun _ ht ↦ halfPlaneMul_mem_halfPlaneSpanN (ht.trans hδ)
/-- Monotonicity of `diskSpanA` in `δ`. -/
theorem diskSpanA_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (h : HardySpace) :
    diskSpanA δ₁ h ≤ diskSpanA δ₂ h := (diskSpanA_le_iff
  (isClosed_diskSpanA δ₂ h)).mpr fun _ ht ↦ diskExpMul_mem_diskSpanA (ht.trans hδ)
/-- At `g = 0`, `halfPlaneSpanN δ 0 = ⊥`. -/
@[simp, grind =] theorem halfPlaneSpanN_zero_right (δ : ℝ) : halfPlaneSpanN δ 0 = ⊥ :=
  le_bot_iff.mp <| (halfPlaneSpanN_le_iff isClosed_singleton).mpr fun _ _ ↦ by simp
/-- At `h = 0`, `diskSpanA δ 0 = ⊥`. -/
@[simp, grind =] theorem diskSpanA_zero_right (δ : ℝ) : diskSpanA δ 0 = ⊥ :=
  le_bot_iff.mp <| (diskSpanA_le_iff isClosed_singleton).mpr fun _ _ ↦ by simp
/-- Nonzero scalar multiples generate the same closed span `halfPlaneSpanN`. -/
theorem halfPlaneSpanN_smul {c : ℂ} (hc : c ≠ 0) (δ : ℝ) (g : HalfPlaneHardy) :
    halfPlaneSpanN δ (c • g) = halfPlaneSpanN δ g :=
  le_antisymm ((halfPlaneSpanN_le_iff (isClosed_halfPlaneSpanN δ g)).mpr fun _ ht ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ c (halfPlaneMul_mem_halfPlaneSpanN ht))
    ((halfPlaneSpanN_le_iff (isClosed_halfPlaneSpanN δ (c • g))).mpr fun _ ht ↦ by
      have hm := Submodule.smul_mem _ c⁻¹ (halfPlaneMul_mem_halfPlaneSpanN (g := c • g) ht)
      rwa [map_smul, inv_smul_smul₀ hc] at hm)
/-- Nonzero scalar multiples generate the same closed span `diskSpanA`. -/
theorem diskSpanA_smul {c : ℂ} (hc : c ≠ 0) (δ : ℝ) (h : HardySpace) :
    diskSpanA δ (c • h) = diskSpanA δ h :=
  le_antisymm ((diskSpanA_le_iff (isClosed_diskSpanA δ h)).mpr fun _ ht ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ c (diskExpMul_mem_diskSpanA ht))
    ((diskSpanA_le_iff (isClosed_diskSpanA δ (c • h))).mpr fun _ ht ↦ by
      have hm := Submodule.smul_mem _ c⁻¹ (diskExpMul_mem_diskSpanA (h := c • h) ht)
      rwa [map_smul, inv_smul_smul₀ hc] at hm)
private lemma topologicalClosure_map_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (L : E₁ →L[ℂ] E₂) (S : Submodule ℂ E₁) :
    (S.topologicalClosure.map L.toLinearMap).topologicalClosure =
      (S.map L.toLinearMap).topologicalClosure := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_
    (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono (Submodule.map_mono (Submodule.le_topologicalClosure S)))
  rw [Submodule.map_le_iff_le_comap]; exact Submodule.topologicalClosure_minimal _
    (Submodule.map_le_iff_le_comap.mp (Submodule.le_topologicalClosure _))
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
private lemma map_topologicalClosure_eq_of_isClosedEmbedding {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {L : E₁ →L[ℂ] E₂} (hL : IsClosedEmbedding L) (S : Submodule ℂ E₁) :
    S.topologicalClosure.map L.toLinearMap = (S.map L.toLinearMap).topologicalClosure := by
  have hcl : IsClosed ((S.topologicalClosure.map L.toLinearMap : Submodule ℂ E₂) : Set E₂) :=
    hL.isClosedMap _ (Submodule.isClosed_topologicalClosure S)
  rw [← hcl.submodule_topologicalClosure_eq]; exact topologicalClosure_map_clm L S
/-- `Hardy.cayleyHardyEquiv` maps `diskSpanA δ h` onto `halfPlaneSpanN δ (cayleyHardyEquiv h)`. -/
@[simp, grind =] theorem map_cayleyHardyEquiv_diskSpanA (δ : ℝ) (h : HardySpace) :
    (diskSpanA δ h).map cayleyHardyEquiv.toLinearMap = halfPlaneSpanN δ (cayleyHardyEquiv h) := by
  change (diskSpanA δ h).map
    cayleyHardyEquiv.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap = _
  rw [diskSpanA_def, map_topologicalClosure_eq_of_isClosedEmbedding
    cayleyHardyEquiv.isometry.isClosedEmbedding, halfPlaneSpanN_def, LinearMap.map_span]
  congr 2; ext f; simp only [Set.mem_image, ContinuousLinearMap.coe_coe]; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, cayleyHardyEquiv_diskExpMul t h⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨diskExpMul t h, ⟨t, ht, rfl⟩, cayleyHardyEquiv_diskExpMul t h⟩
/-- `cayleyHardyEquiv.symm` maps `halfPlaneSpanN` onto `diskSpanA`. -/
@[grind =] theorem map_cayleyHardyEquiv_symm_halfPlaneSpanN (δ : ℝ) (g : HalfPlaneHardy) :
    (halfPlaneSpanN δ g).map cayleyHardyEquiv.symm.toLinearMap =
      diskSpanA δ (cayleyHardyEquiv.symm g) := by
  apply Submodule.map_injective_of_injective cayleyHardyEquiv.injective
  rw [map_cayleyHardyEquiv_diskSpanA, cayleyHardyEquiv.apply_symm_apply]; ext x; simp
/-- Commutation of analytic half-plane Toeplitz operators with `Hardy.halfPlaneMul`. -/
theorem halfPlaneToeplitz_halfPlaneMul_comm {G : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra) (t : ℝ≥0) :
    halfPlaneToeplitz G ∘L halfPlaneMul t = halfPlaneMul t ∘L halfPlaneToeplitz G := by
  rw [halfPlaneMul_def, halfPlaneToeplitz_comp_of_mem G (((isHalfPlaneInnerMultiplier_def _).mp
      (isHalfPlaneInnerMultiplier_halfPlaneExpInner t.coe_nonneg)).1),
    halfPlaneToeplitz_comp_of_mem _ hG, mul_comm]
/-- Commutation of analytic disc Toeplitz operators with `Hardy.diskExpMul`. -/
theorem toeplitz_diskExpMul_comm {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (t : ℝ≥0) :
    toeplitz q ∘L diskExpMul t = diskExpMul t ∘L toeplitz q := by
  rw [diskExpMul_def, toeplitz_comp_of_analytic q _ ((mem_hardyMultiplierAlgebra_iff _).mp
    (diskExpInner_spec t.coe_nonneg).1.mem_hardyMultiplierAlgebra),
    toeplitz_comp_of_analytic _ q ((mem_hardyMultiplierAlgebra_iff q).mp hq), mul_comm]
/-- Topological-closure factoring of analytic half-plane multipliers out of `halfPlaneSpanN`. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_eq_topologicalClosure_map
    {G : Lp ℂ ∞ (volume : Measure ℝ)} (hG : G ∈ halfPlaneMultiplierAlgebra) (δ : ℝ)
    (g : HalfPlaneHardy) : halfPlaneSpanN δ (halfPlaneToeplitz G g) =
      ((halfPlaneSpanN δ g).map (halfPlaneToeplitz G).toLinearMap).topologicalClosure := by
  rw [halfPlaneSpanN_def, halfPlaneSpanN_def, topologicalClosure_map_clm (halfPlaneToeplitz G),
    LinearMap.map_span]
  have hcomm (t : ℝ≥0) : halfPlaneToeplitz G (halfPlaneMul t g) =
      halfPlaneMul t (halfPlaneToeplitz G g) :=
    DFunLike.congr_fun (halfPlaneToeplitz_halfPlaneMul_comm hG t) g
  congr 2; ext f; simp only [Set.mem_image, ContinuousLinearMap.coe_coe]; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨halfPlaneMul t g, ⟨t, ht, rfl⟩, hcomm t⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, hcomm t⟩
/-- Topological-closure factoring of analytic disc multipliers out of `diskSpanA`. -/
theorem diskSpanA_toeplitz_eq_topologicalClosure_map
    {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hq : q ∈ hardyMultiplierAlgebra) (δ : ℝ)
    (h : HardySpace) : diskSpanA δ (toeplitz q h) =
      ((diskSpanA δ h).map (toeplitz q).toLinearMap).topologicalClosure := by
  rw [diskSpanA_def, diskSpanA_def, topologicalClosure_map_clm (toeplitz q), LinearMap.map_span]
  have hcomm (t : ℝ≥0) : toeplitz q (diskExpMul t h) = diskExpMul t (toeplitz q h) :=
    DFunLike.congr_fun (toeplitz_diskExpMul_comm hq t) h
  congr 2; ext f; simp only [Set.mem_image, ContinuousLinearMap.coe_coe]; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨diskExpMul t h, ⟨t, ht, rfl⟩, hcomm t⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, hcomm t⟩
/-- Closed-embedding property of `halfPlaneToeplitz G` for units $G \in L^\infty(\mathbb{R})$. -/
theorem isClosedEmbedding_halfPlaneToeplitz_of_isUnit {G : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra) (hu : IsUnit G) :
    IsClosedEmbedding (halfPlaneToeplitz G) := by
  rcases hu with ⟨u, rfl⟩
  have hleft : Function.LeftInverse (halfPlaneToeplitz (↑u⁻¹)) (halfPlaneToeplitz (↑u)) :=
    fun f ↦ by simpa [ContinuousLinearMap.comp_apply, Units.inv_mul] using
      DFunLike.congr_fun (halfPlaneToeplitz_comp_of_mem (↑u⁻¹) hG) f
  exact hleft.isClosedEmbedding (halfPlaneToeplitz _).continuous (halfPlaneToeplitz _).continuous
/-- Exact factoring $N(G g) = T_G(N(g))$ for $G \in H^\infty \cap (L^\infty)^\times$. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_of_isUnit {G : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra) (hu : IsUnit G) (δ : ℝ) (g : HalfPlaneHardy) :
    halfPlaneSpanN δ (halfPlaneToeplitz G g) =
      (halfPlaneSpanN δ g).map (halfPlaneToeplitz G).toLinearMap := by
  rw [halfPlaneSpanN_halfPlaneToeplitz_eq_topologicalClosure_map hG]
  exact ((isClosedEmbedding_halfPlaneToeplitz_of_isUnit hG hu).isClosedMap _
    (isClosed_halfPlaneSpanN δ g)).submodule_topologicalClosure_eq
/-- Closed-embedding property of `toeplitz q` for units $q \in L^\infty(\mathbb{T})$. -/
theorem isClosedEmbedding_toeplitz_of_isUnit {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (hu : IsUnit q) : IsClosedEmbedding (toeplitz q) := by
  rcases hu with ⟨u, rfl⟩
  have h1 : toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      ContinuousLinearMap.id ℂ HardySpace :=
    (hardyMultiplierHom_apply 1).symm.trans hardyMultiplierHom.map_one
  have hleft : Function.LeftInverse (toeplitz (↑u⁻¹)) (toeplitz (↑u)) := fun f ↦ by
    simpa [ContinuousLinearMap.comp_apply, Units.inv_mul, h1] using DFunLike.congr_fun
      (toeplitz_comp_of_analytic (↑u⁻¹) (↑u) ((mem_hardyMultiplierAlgebra_iff _).mp hq)) f
  exact hleft.isClosedEmbedding (toeplitz _).continuous (toeplitz _).continuous
/-- Exact factoring $A(q h) = T_q(A(h))$ for $q \in H^\infty \cap (L^\infty)^\times$. -/
theorem diskSpanA_toeplitz_of_isUnit {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (hu : IsUnit q) (δ : ℝ) (h : HardySpace) :
    diskSpanA δ (toeplitz q h) = (diskSpanA δ h).map (toeplitz q).toLinearMap := by
  rw [diskSpanA_toeplitz_eq_topologicalClosure_map hq]
  exact ((isClosedEmbedding_toeplitz_of_isUnit hq hu).isClosedMap _
    (isClosed_diskSpanA δ h)).submodule_topologicalClosure_eq
/-- Inner-multiplier factoring $N(\theta g) = T_\theta(N(g))$ on `Hardy.HalfPlaneHardy`. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier
    {θ : Lp ℂ ∞ (volume : Measure ℝ)} (hθ : IsHalfPlaneInnerMultiplier θ) (δ : ℝ)
    (g : HalfPlaneHardy) : halfPlaneSpanN δ (halfPlaneToeplitz θ g) =
      (halfPlaneSpanN δ g).map (halfPlaneToeplitz θ).toLinearMap := by
  rw [halfPlaneSpanN_halfPlaneToeplitz_eq_topologicalClosure_map
    (((isHalfPlaneInnerMultiplier_def θ).mp hθ).1)]
  have hemb := (isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier hθ).isClosedEmbedding
  exact (hemb.isClosedMap _ (isClosed_halfPlaneSpanN δ g)).submodule_topologicalClosure_eq
/-- Inner-multiplier factoring $A(\theta h) = T_\theta(A(h))$ on `TauCeti.HardySpace`. -/
theorem diskSpanA_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) (δ : ℝ)
    (h : HardySpace) :
    diskSpanA δ (toeplitz θ h) = (diskSpanA δ h).map (toeplitz θ).toLinearMap := by
  rw [diskSpanA_toeplitz_eq_topologicalClosure_map hθ.mem_hardyMultiplierAlgebra]
  exact ((isometry_toeplitz_of_isInnerMultiplier hθ).isClosedEmbedding.isClosedMap _
    (isClosed_diskSpanA δ h)).submodule_topologicalClosure_eq
/-- For $\delta \ge 0$, `halfPlaneSpanN δ (halfPlaneRationalPower 0)` is nontrivial. -/
theorem halfPlaneSpanN_rational_zero_ne_bot {δ : ℝ} (hδ : 0 ≤ δ) :
    halfPlaneSpanN δ (halfPlaneRationalPower 0) ≠ ⊥ := fun hbot ↦
  halfPlaneRationalPower_zero_ne_zero <| (Submodule.mem_bot ℂ).mp
    (hbot ▸ self_mem_halfPlaneSpanN hδ (halfPlaneRationalPower 0))
/-- The cyclic shift subspace $[\ell_0]_s$ generated by `laguerreHalfLine 0` is nontrivial. -/
theorem cyclicShiftSubspace_laguerre_zero_ne_bot :
    cyclicShiftSubspace (laguerreHalfLine 0) ≠ ⊥ := fun hbot ↦ laguerreHalfLine_zero_ne_zero
  <| (Submodule.mem_bot ℂ).mp (hbot ▸ mem_cyclicShiftSubspace_self (laguerreHalfLine 0))
end CyclicSpans
end Papers.arxiv_2309_08306

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v2), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2306_12600.CompanionSystems
public import Papers.arxiv_2306_12600.ImplicitStabilityRegion

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Multi-Component Volterra IDE Solvers, Jacobians, and Eigenvalue Maps (Appendix A.2)

Formalization of the vector-system algorithms, Banach fixed-point well-posedness, coordinate
Jacobians, and eigenvalue stability coordinate maps in Appendix A of `arXiv:2306.12600` on top of
`Papers.arxiv_2306_12600.CompanionSystems` and `PaperLib.Dynamics.DiscreteStability.Basic`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Nat NNReal Topology

namespace Papers.arxiv_2306_12600

section SystemSolvers

/-- Vector-valued composite trapezium kernel sum for an `m`-component system. -/
def trapeziumKernelVecSum {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ h : ℝ) (k : ℕ) (xEval : ℝ) (Y : ℕ → Fin m → ℝ) : Fin m → ℝ :=
  (∑ j ∈ Finset.range (k + 1), (2 : ℝ) • KSys xEval (Y j) (gridNode x₀ h j)) -
    KSys xEval (Y 0) (gridNode x₀ h 0) - KSys xEval (Y k) (gridNode x₀ h k)
theorem trapeziumKernelVecSum_def {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ h : ℝ) (k : ℕ) (xEval : ℝ) (Y : ℕ → Fin m → ℝ) :
    trapeziumKernelVecSum KSys x₀ h k xEval Y =
      (∑ j ∈ Finset.range (k + 1), (2 : ℝ) • KSys xEval (Y j) (gridNode x₀ h j)) -
        KSys xEval (Y 0) (gridNode x₀ h 0) - KSys xEval (Y k) (gridNode x₀ h k) := by rfl
@[simp, grind =]
theorem trapeziumKernelVecSum_apply {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ h : ℝ) (k : ℕ) (xEval : ℝ) (Y : ℕ → Fin m → ℝ) (r : Fin m) :
    trapeziumKernelVecSum KSys x₀ h k xEval Y r =
      (∑ j ∈ Finset.range (k + 1), 2 * KSys xEval (Y j) (gridNode x₀ h j) r) -
        KSys xEval (Y 0) (gridNode x₀ h 0) r - KSys xEval (Y k) (gridNode x₀ h k) r := by
  simp [trapeziumKernelVecSum_def, Finset.sum_apply, smul_eq_mul]

/-- Increment vector `G` for the implicit vector Volterra algorithm `Y_{i+1} = Y_i + h • G`. -/
noncomputable def implicitSysG {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  fSys (gridNode x₀ h (i + 1)) (Y (i + 1)) +
    (h / 2) • trapeziumKernelVecSum KSys x₀ h (i + 1) (gridNode x₀ h (i + 1)) Y
theorem implicitSysG_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    implicitSysG fSys KSys x₀ h Y i = fSys (gridNode x₀ h (i + 1)) (Y (i + 1)) +
      (h / 2) • trapeziumKernelVecSum KSys x₀ h (i + 1) (gridNode x₀ h (i + 1)) Y := by rfl

/-- Increment vector `G` for the explicit vector Volterra algorithm `Y_{i+1} = Y_i + h • G`. -/
noncomputable def explicitSysG {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  fSys (gridNode x₀ h i) (Y i) + (h / 2) • trapeziumKernelVecSum KSys x₀ h i (gridNode x₀ h i) Y
theorem explicitSysG_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    explicitSysG fSys KSys x₀ h Y i = fSys (gridNode x₀ h i) (Y i) +
      (h / 2) • trapeziumKernelVecSum KSys x₀ h i (gridNode x₀ h i) Y := by rfl

/-- Implicit step equation `Y (i + 1) = Y i + h • implicitSysG ...`. -/
def IsImplicitVolterraSysStep {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) : Prop :=
  Y (i + 1) = Y i + h • implicitSysG fSys KSys x₀ h Y i
theorem isImplicitVolterraSysStep_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    IsImplicitVolterraSysStep fSys KSys x₀ h Y i =
      (Y (i + 1) = Y i + h • implicitSysG fSys KSys x₀ h Y i) := by rfl
@[simp, grind =]
theorem isImplicitVolterraSysStep_iff {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    IsImplicitVolterraSysStep fSys KSys x₀ h Y i ↔
      Y (i + 1) = Y i + h • implicitSysG fSys KSys x₀ h Y i := by rw [isImplicitVolterraSysStep_def]

/-- Implicit trajectory predicate for an `m`-component Volterra IDE system. -/
def IsImplicitVolterraSysTrajectory {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ)
    (Y : ℕ → Fin m → ℝ) : Prop :=
  Y 0 = y₀ ∧ ∀ i : ℕ, IsImplicitVolterraSysStep fSys KSys x₀ h Y i
theorem isImplicitVolterraSysTrajectory_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ)
    (Y : ℕ → Fin m → ℝ) :
    IsImplicitVolterraSysTrajectory fSys KSys x₀ y₀ h Y =
      (Y 0 = y₀ ∧ ∀ i : ℕ, IsImplicitVolterraSysStep fSys KSys x₀ h Y i) := by rfl
@[simp, grind =]
theorem isImplicitVolterraSysTrajectory_iff {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ)
    (Y : ℕ → Fin m → ℝ) :
    IsImplicitVolterraSysTrajectory fSys KSys x₀ y₀ h Y ↔
      Y 0 = y₀ ∧ ∀ i : ℕ, IsImplicitVolterraSysStep fSys KSys x₀ h Y i := by
  rw [isImplicitVolterraSysTrajectory_def]

/-- Explicit next-step update `Y_i + h • explicitSysG ...`. -/
noncomputable def explicitVolterraSysNext {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  Y i + h • explicitSysG fSys KSys x₀ h Y i
theorem explicitVolterraSysNext_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) :
    explicitVolterraSysNext fSys KSys x₀ h Y i =
      Y i + h • explicitSysG fSys KSys x₀ h Y i := by rfl

/-- Congruence of `trapeziumKernelVecSum` on `j ≤ k`. -/
theorem trapeziumKernelVecSum_congr {m : ℕ} {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x₀ h : ℝ} {k : ℕ} {xEval : ℝ} {Y₁ Y₂ : ℕ → Fin m → ℝ} (hY : ∀ j, j ≤ k → Y₁ j = Y₂ j) :
    trapeziumKernelVecSum KSys x₀ h k xEval Y₁ = trapeziumKernelVecSum KSys x₀ h k xEval Y₂ := by
  ext r; simp only [trapeziumKernelVecSum_apply]
  have hsum : ∑ j ∈ Finset.range (k + 1), 2 * KSys xEval (Y₁ j) (gridNode x₀ h j) r =
      ∑ j ∈ Finset.range (k + 1), 2 * KSys xEval (Y₂ j) (gridNode x₀ h j) r :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hY j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hsum, hY 0 (Nat.zero_le k), hY k le_rfl]

private lemma trapeziumKernelVecSum_update_succ {m : ℕ}
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ h : ℝ) (i : ℕ) (xEval : ℝ)
    (Y : ℕ → Fin m → ℝ) (u : Fin m → ℝ) :
    trapeziumKernelVecSum KSys x₀ h (i + 1) xEval (Function.update Y (i + 1) u) =
      trapeziumKernelVecSum KSys x₀ h i xEval Y + KSys xEval (Y i) (gridNode x₀ h i) +
        KSys xEval u (gridNode x₀ h (i + 1)) := by
  have hsucc : trapeziumKernelVecSum KSys x₀ h (i + 1) xEval (Function.update Y (i + 1) u) =
      trapeziumKernelVecSum KSys x₀ h i xEval (Function.update Y (i + 1) u) +
        KSys xEval (Function.update Y (i + 1) u i) (gridNode x₀ h i) +
        KSys xEval (Function.update Y (i + 1) u (i + 1)) (gridNode x₀ h (i + 1)) := by
    ext r; simp only [Pi.add_apply, trapeziumKernelVecSum_apply, Finset.sum_range_succ]; ring
  rw [hsucc, trapeziumKernelVecSum_congr (Y₁ := Function.update Y (i + 1) u) (Y₂ := Y)
    fun j hj ↦ Function.update_of_ne (by omega) u Y,
    Function.update_of_ne (by omega) u Y, Function.update_self]

/-- Congruence of `explicitVolterraSysNext` on prefixes `j ≤ i`. -/
theorem explicitVolterraSysNext_congr {m : ℕ} {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ h : ℝ} {Y₁ Y₂ : ℕ → Fin m → ℝ} {i : ℕ}
    (hY : ∀ j, j ≤ i → Y₁ j = Y₂ j) :
    explicitVolterraSysNext fSys KSys x₀ h Y₁ i = explicitVolterraSysNext fSys KSys x₀ h Y₂ i := by
  simp only [explicitVolterraSysNext_def, explicitSysG_def]
  rw [hY i le_rfl, trapeziumKernelVecSum_congr hY]

/-- Sequence of iterates produced by the explicit vector Volterra algorithm. -/
noncomputable def explicitVolterraSysSeq {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ)
    (i : ℕ) : Fin m → ℝ :=
  Nat.rec (motive := fun _ ↦ ℕ → Fin m → ℝ) (fun _ ↦ y₀)
    (fun n prev k ↦ if k ≤ n then prev k else explicitVolterraSysNext fSys KSys x₀ h prev n) i i
theorem explicitVolterraSysSeq_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ) (i : ℕ) :
    explicitVolterraSysSeq fSys KSys x₀ y₀ h i =
      Nat.rec (motive := fun _ ↦ ℕ → Fin m → ℝ) (fun _ ↦ y₀)
        (fun n prev k ↦
          if k ≤ n then prev k else explicitVolterraSysNext fSys KSys x₀ h prev n) i i := by rfl
private lemma explicitVolterraSysSeq_prefix_le {m : ℕ}
    (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    Nat.rec (motive := fun _ ↦ ℕ → Fin m → ℝ) (fun _ ↦ y₀)
        (fun p prev j ↦
          if j ≤ p then prev j else explicitVolterraSysNext fSys KSys x₀ h prev p) n k =
      explicitVolterraSysSeq fSys KSys x₀ y₀ h k := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hkn; rfl
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hkp := Nat.lt_succ_iff.mp hlt; change (if k ≤ p then _ else _) = _
      split_ifs; exact ih hkp
@[simp]
theorem explicitVolterraSysSeq_zero {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ) :
    explicitVolterraSysSeq fSys KSys x₀ y₀ h 0 = y₀ := by rfl
/-- Step recurrence for `explicitVolterraSysSeq`. -/
theorem explicitVolterraSysSeq_succ {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (h : ℝ) (i : ℕ) :
    explicitVolterraSysSeq fSys KSys x₀ y₀ h (i + 1) =
      explicitVolterraSysNext fSys KSys x₀ h (explicitVolterraSysSeq fSys KSys x₀ y₀ h) i := by
  rw [explicitVolterraSysSeq_def]; simp only [Nat.not_succ_le_self i, ↓reduceIte]
  exact explicitVolterraSysNext_congr fun j hj ↦
    explicitVolterraSysSeq_prefix_le fSys KSys x₀ y₀ h hj

/-- Specialization of `IsImplicitVolterraSysStep` to `m = 1` recovers `IsImplicitVolterraStep`. -/
theorem isImplicitVolterraSysStep_one_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Y : ℕ → Fin 1 → ℝ) (i : ℕ) :
    IsImplicitVolterraSysStep (fun x (v : Fin 1 → ℝ) (_ : Fin 1) ↦ f x (v 0))
        (fun x (v : Fin 1 → ℝ) t (_ : Fin 1) ↦ K x (v 0) t) x₀ h Y i ↔
      IsImplicitVolterraStep f K x₀ h (fun j ↦ Y j 0) i := by
  rw [isImplicitVolterraSysStep_def, isImplicitVolterraStep_iff]
  refine ⟨fun hY ↦ ?_, fun hy ↦ ?_⟩
  · have h0 := congrFun hY 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, implicitSysG_def,
      trapeziumKernelVecSum_apply] at h0
    rw [trapeziumKernelSum_def]; linarith
  · ext r; fin_cases r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, implicitSysG_def,
      trapeziumKernelVecSum_apply, Fin.zero_eta, Fin.isValue]
    rw [trapeziumKernelSum_def] at hy; linarith

/-- Specialization of `explicitVolterraSysSeq` to `m = 1` recovers `explicitVolterraSeq`. -/
theorem explicitVolterraSysSeq_one_eq (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ y₀ h : ℝ) (i : ℕ) :
    explicitVolterraSysSeq (fun x (v : Fin 1 → ℝ) (_ : Fin 1) ↦ f x (v 0))
        (fun x (v : Fin 1 → ℝ) t (_ : Fin 1) ↦ K x (v 0) t) x₀ (fun _ ↦ y₀) h i 0 =
      explicitVolterraSeq f K x₀ y₀ h i := by
  let f1 : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun x v _ ↦ f x (v 0)
  let K1 : ℝ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun x v t _ ↦ K x (v 0) t
  change explicitVolterraSysSeq f1 K1 x₀ (fun _ ↦ y₀) h i 0 = explicitVolterraSeq f K x₀ y₀ h i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | k
    · simp
    · rw [explicitVolterraSysSeq_succ, explicitVolterraSeq_succ]
      simp only [explicitVolterraSysNext_def, explicitSysG_def, explicitVolterraNext_def,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, trapeziumKernelVecSum_apply,
        trapeziumKernelSum_def, f1, K1]
      have hcongr : ∀ j ≤ k, explicitVolterraSysSeq f1 K1 x₀ (fun _ ↦ y₀) h j 0 =
          explicitVolterraSeq f K x₀ y₀ h j := fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
      rw [Finset.sum_congr rfl fun j hj ↦
          by rw [hcongr j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))],
        hcongr 0 (Nat.zero_le k), hcongr k le_rfl]; ring

private noncomputable def implicitSysStepFixedPointMap {m : ℕ}
    (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) (u : Fin m → ℝ) : Fin m → ℝ :=
  Y i + h • (fSys (gridNode x₀ h (i + 1)) u + (h / 2) • trapeziumKernelVecSum KSys x₀ h (i + 1)
    (gridNode x₀ h (i + 1)) (Function.update Y (i + 1) u))

private lemma isFixedPt_implicitSysStepFixedPointMap_iff {m : ℕ}
    (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ h : ℝ) (Y : ℕ → Fin m → ℝ) (i : ℕ) (u : Fin m → ℝ) :
    Function.IsFixedPt (implicitSysStepFixedPointMap fSys KSys x₀ h Y i) u ↔
      IsImplicitVolterraSysStep fSys KSys x₀ h (Function.update Y (i + 1) u) i := by
  rw [Function.IsFixedPt, implicitSysStepFixedPointMap, isImplicitVolterraSysStep_iff,
    implicitSysG_def, Function.update_self, Function.update_of_ne (by omega : i ≠
      i + 1) u Y]; exact eq_comm

private lemma contractingWith_implicitSysStepFixedPointMap {m : ℕ}
    {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)} {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x₀ h Lf LK : ℝ} (Y : ℕ → Fin m → ℝ) (i : ℕ)
    (hf : ∀ (u v : Fin m → ℝ) (r : Fin m),
      |fSys (gridNode x₀ h (i + 1)) u r - fSys (gridNode x₀ h (i + 1)) v r| ≤ Lf * ‖u - v‖)
    (hK : ∀ (u v : Fin m → ℝ) (r : Fin m),
      |KSys (gridNode x₀ h (i + 1)) u (gridNode x₀ h (i + 1)) r -
        KSys (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1)) r| ≤ LK * ‖u - v‖)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) :
    ContractingWith (Real.toNNReal (|h| * Lf + (h ^ 2 / 2) * LK))
      (implicitSysStepFixedPointMap fSys KSys x₀ h Y i) := by
  refine ⟨by rw [← NNReal.coe_lt_one]; exact max_lt hcontr zero_lt_one, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]; intro r
  have hLf : 0 ≤ Lf := by simpa using le_trans (abs_nonneg _) (hf 0 (Pi.single r 1) r)
  have hLK : 0 ≤ LK := by simpa using le_trans (abs_nonneg _) (hK 0 (Pi.single r 1) r)
  rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    implicitSysStepFixedPointMap, trapeziumKernelVecSum_update_succ]
  set x₁ := gridNode x₀ h (i + 1)
  rw [show (Y i r + h * (fSys x₁ u r + (h / 2) * (trapeziumKernelVecSum KSys x₀ h i x₁ Y r +
      KSys x₁ (Y i) (gridNode x₀ h i) r + KSys x₁ u x₁ r))) -
      (Y i r + h * (fSys x₁ v r + (h / 2) * (trapeziumKernelVecSum KSys x₀ h i x₁ Y r +
      KSys x₁ (Y i) (gridNode x₀ h i) r + KSys x₁ v x₁ r))) =
      h * (fSys x₁ u r - fSys x₁ v r) + (h ^ 2 / 2) * (KSys x₁ u x₁ r - KSys x₁ v x₁ r) by ring]
  calc |h * (fSys x₁ u r - fSys x₁ v r) + (h ^ 2 / 2) * (KSys x₁ u x₁ r - KSys x₁ v x₁ r)|
      ≤ |h * (fSys x₁ u r - fSys x₁ v r)| + |(h ^ 2 / 2) * (KSys x₁ u x₁ r - KSys x₁ v x₁ r)| :=
        abs_add_le _ _
    _ = |h| * |fSys x₁ u r - fSys x₁ v r| + (h ^ 2 / 2) * |KSys x₁ u x₁ r - KSys x₁ v x₁ r| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg h) zero_le_two)]
    _ ≤ |h| * (Lf * ‖u - v‖) + (h ^ 2 / 2) * (LK * ‖u - v‖) := by
      gcongr <;> [exact hf u v r; exact hK u v r]
    _ = (|h| * Lf + (h ^ 2 / 2) * LK) * ‖u - v‖ := by ring

/-- **Existence and uniqueness of a single implicit vector step** on `Fin m → ℝ` via Banach
contraction when `|h| * Lf + (h ^ 2 / 2) * LK < 1`. -/
theorem existsUnique_implicitVolterraSysStep {m : ℕ}
    {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)} {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x₀ h Lf LK : ℝ} (Y : ℕ → Fin m → ℝ) (i : ℕ)
    (hf : ∀ (u v : Fin m → ℝ) (r : Fin m),
      |fSys (gridNode x₀ h (i + 1)) u r - fSys (gridNode x₀ h (i + 1)) v r| ≤ Lf * ‖u - v‖)
    (hK : ∀ (u v : Fin m → ℝ) (r : Fin m),
      |KSys (gridNode x₀ h (i + 1)) u (gridNode x₀ h (i + 1)) r -
        KSys (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1)) r| ≤ LK * ‖u - v‖)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) :
    ∃! u : Fin m → ℝ,
      IsImplicitVolterraSysStep fSys KSys x₀ h (Function.update Y (i + 1) u) i := by
  have hc := contractingWith_implicitSysStepFixedPointMap Y i hf hK hcontr
  refine ⟨hc.fixedPoint _, ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [← isFixedPt_implicitSysStepFixedPointMap_iff]; exact hc.fixedPoint_isFixedPt
  · dsimp only at hu; rw [← isFixedPt_implicitSysStepFixedPointMap_iff] at hu
    exact hc.fixedPoint_unique hu

private noncomputable def implicitVolterraSysPrefixAux {m : ℕ}
    (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : ℝ) (y₀ : Fin m → ℝ) (h Lf LK : ℝ)
    (hf : ∀ (x : ℝ) (u v : Fin m → ℝ) (r : Fin m), |fSys x u r - fSys x v r| ≤ Lf * ‖u - v‖)
    (hK : ∀ (x : ℝ) (u v : Fin m → ℝ) (r : Fin m), |KSys x u x r - KSys x v x r| ≤ LK * ‖u - v‖)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) : ℕ → ℕ → Fin m → ℝ
  | 0 => fun _ ↦ y₀
  | n + 1 =>
    let prev := implicitVolterraSysPrefixAux fSys KSys x₀ y₀ h Lf LK hf hK hcontr n
    let hc := contractingWith_implicitSysStepFixedPointMap prev n
      (hf (gridNode x₀ h (n + 1))) (hK (gridNode x₀ h (n + 1))) hcontr
    fun k ↦ if k ≤ n then prev k else hc.fixedPoint _

private lemma implicitVolterraSysPrefixAux_le {m : ℕ}
    (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : ℝ) (y₀ : Fin m → ℝ) (h Lf LK : ℝ)
    (hf : ∀ (x : ℝ) (u v : Fin m → ℝ) (r : Fin m), |fSys x u r - fSys x v r| ≤ Lf * ‖u - v‖)
    (hK : ∀ (x : ℝ) (u v : Fin m → ℝ) (r : Fin m), |KSys x u x r - KSys x v x r| ≤ LK * ‖u - v‖)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) {k n : ℕ} (hkn : k ≤ n) :
    implicitVolterraSysPrefixAux fSys KSys x₀ y₀ h Lf LK hf hK hcontr n k =
      implicitVolterraSysPrefixAux fSys KSys x₀ y₀ h Lf LK hf hK hcontr k k := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hkn; rfl
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hkp := Nat.lt_succ_iff.mp hlt; simp [implicitVolterraSysPrefixAux, hkp, ih hkp]

/-- **Global existence and uniqueness of the implicit vector trajectory** on `Fin m → ℝ` under
uniform sup-norm Lipschitz bounds on `fSys` and `KSys x · x` with
`|h| * Lf + (h ^ 2 / 2) * LK < 1`. -/
theorem existsUnique_implicitVolterraSysTrajectory {m : ℕ}
    {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)} {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    (x₀ : ℝ) (y₀ : Fin m → ℝ) (h Lf LK : ℝ)
    (hf : ∀ (x : ℝ) (u v : Fin m → ℝ) (r : Fin m), |fSys x u r - fSys x v r| ≤ Lf * ‖u - v‖)
    (hK : ∀ (x : ℝ) (u v : Fin m → ℝ) (r : Fin m), |KSys x u x r - KSys x v x r| ≤ LK * ‖u - v‖)
    (hcontr : |h| * Lf + (h ^ 2 / 2) * LK < 1) :
    ∃! Y : ℕ → Fin m → ℝ, IsImplicitVolterraSysTrajectory fSys KSys x₀ y₀ h Y := by
  let seq := fun i ↦ implicitVolterraSysPrefixAux fSys KSys x₀ y₀ h Lf LK hf hK hcontr i i
  have hstep : ∀ i : ℕ, IsImplicitVolterraSysStep fSys KSys x₀ h seq i := fun i ↦ by
    let prev := implicitVolterraSysPrefixAux fSys KSys x₀ y₀ h Lf LK hf hK hcontr i
    let hc := contractingWith_implicitSysStepFixedPointMap prev i
      (hf (gridNode x₀ h (i + 1))) (hK (gridNode x₀ h (i + 1))) hcontr
    have hfp := (isFixedPt_implicitSysStepFixedPointMap_iff fSys KSys x₀ h prev i
      (hc.fixedPoint _)).mp hc.fixedPoint_isFixedPt
    have hagree : ∀ j ≤ i + 1, Function.update prev (i + 1) (hc.fixedPoint _) j = seq j := by
      intro j hj; rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hjlt)]
        exact implicitVolterraSysPrefixAux_le fSys KSys x₀ y₀ h Lf LK hf hK hcontr
          (Nat.lt_succ_iff.mp hjlt)
      · rw [Function.update_self]; simp [seq, implicitVolterraSysPrefixAux, prev]
    rw [isImplicitVolterraSysStep_iff, implicitSysG_def] at hfp ⊢
    rwa [← hagree (i + 1) le_rfl, ← hagree i (Nat.le_succ i), ← trapeziumKernelVecSum_congr hagree]
  refine ⟨seq, (isImplicitVolterraSysTrajectory_iff _ _ _ _ _ _).mpr ⟨rfl, hstep⟩, fun Y hY ↦ ?_⟩
  rcases (isImplicitVolterraSysTrajectory_iff _ _ _ _ _ _).mp hY with ⟨hY0, hYStep⟩
  ext n r; induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rcases n with _ | i
    · exact congrFun hY0 r
    · have hprev : ∀ j ≤ i, Y j = seq j := fun j hj ↦ funext fun s ↦ ih j (Nat.lt_succ_of_le hj) s
      have hu1 : IsImplicitVolterraSysStep fSys KSys x₀ h
          (Function.update seq (i + 1) (Y (i + 1))) i := by
        rw [isImplicitVolterraSysStep_iff, implicitSysG_def, Function.update_self,
          Function.update_of_ne (by omega : i ≠ i + 1) (Y (i + 1)) seq]
        have hcongr : trapeziumKernelVecSum KSys x₀ h (i + 1) (gridNode x₀ h (i + 1))
              (Function.update seq (i + 1) (Y (i + 1))) =
            trapeziumKernelVecSum KSys x₀ h (i + 1) (gridNode x₀ h (i + 1)) Y :=
          trapeziumKernelVecSum_congr fun j hj ↦ by
            rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
            · rw [Function.update_of_ne (Nat.ne_of_lt hjlt)]
              exact (hprev j (Nat.lt_succ_iff.mp hjlt)).symm
            · rw [Function.update_self]
        rw [hcongr, ← hprev i le_rfl]
        exact (isImplicitVolterraSysStep_iff _ _ _ _ _ _).mp (hYStep i)
      obtain ⟨_, _, huniq⟩ := existsUnique_implicitVolterraSysStep seq i
        (hf (gridNode x₀ h (i + 1))) (hK (gridNode x₀ h (i + 1))) hcontr
      exact congrFun ((huniq (Y (i + 1)) hu1).trans
        (huniq (seq (i + 1)) (by simpa [Function.update_eq_self] using hstep i)).symm) r

/-- Non-vacuity witness for `existsUnique_implicitVolterraSysTrajectory` on `m = 2` with
`fSys _ v = -(1 / 2) • v`, `KSys _ v _ = -(1 / 2) • v`, `x₀ = 0`, `y₀ = ![1, -1]`, and
`h = 1 / 2`, showing contraction constant `5 / 16 < 1`. -/
theorem existsUnique_implicitVolterraSysTrajectory_witness :
    let fSys : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ v ↦ -(1 / 2 : ℝ) • v
    let KSys : ℝ → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ v _ ↦ -(1 / 2 : ℝ) • v
    let h : ℝ := 1 / 2
    (|h| * (1 / 2) + (h ^ 2 / 2) * (1 / 2) = 5 / 16 ∧ |h| * (1 / 2) + (h ^ 2 / 2) * (1 / 2) < 1) ∧
      ∃! Y : ℕ → Fin 2 → ℝ, IsImplicitVolterraSysTrajectory fSys KSys 0 ![1, -1] h Y := by
  intro fSys KSys h
  have hcontr : |h| * (1 / 2) + (h ^ 2 / 2) * (1 / 2) < 1 := by norm_num [h]
  refine ⟨⟨by norm_num [h], hcontr⟩,
    existsUnique_implicitVolterraSysTrajectory 0 ![1, -1] h (1 / 2) (1 / 2)
      (fun _ u v r ↦ ?_) (fun _ u v r ↦ ?_) hcontr⟩
  · rw [show fSys 0 u r - fSys 0 v r = -(1 / 2 : ℝ) * (u r - v r) by simp [fSys]; ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) r) (by norm_num)
  · rw [show KSys 0 u 0 r - KSys 0 v 0 r = -(1 / 2 : ℝ) * (u r - v r) by simp [KSys]; ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) r) (by norm_num)

/-- Jacobian matrix `J_f(x, v)` with `(r, c)` entry `∂f_r / ∂y_c` via `Dynamics.jacobianMatrix`. -/
noncomputable def jacobianF {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℝ) (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Dynamics.jacobianMatrix (fSys x) v
theorem jacobianF_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (x : ℝ) (v : Fin m → ℝ) :
    jacobianF fSys x v = Dynamics.jacobianMatrix (fSys x) v := by rfl
@[simp, grind =]
theorem jacobianF_apply {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℝ) (v : Fin m → ℝ) (r c : Fin m) :
    jacobianF fSys x v r c = fderiv ℝ (fSys x) v (Pi.single c 1) r := by
  rw [jacobianF_def, Dynamics.jacobianMatrix_apply]

/-- Jacobian matrix `J_K(x, v, t)` with `(r, c)` entry `∂K_r / ∂y_c` via
`Dynamics.jacobianMatrix` (correcting the `∂fK_1 / ∂y_m` typographical slip in `J_K`). -/
noncomputable def jacobianK {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x : ℝ) (v : Fin m → ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Dynamics.jacobianMatrix (fun u ↦ KSys x u t) v
theorem jacobianK_def {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x : ℝ) (v : Fin m → ℝ) (t : ℝ) :
    jacobianK KSys x v t = Dynamics.jacobianMatrix (fun u ↦ KSys x u t) v := by rfl
@[simp, grind =]
theorem jacobianK_apply {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x : ℝ) (v : Fin m → ℝ) (t : ℝ) (r c : Fin m) :
    jacobianK KSys x v t r c = fderiv ℝ (fun u ↦ KSys x u t) v (Pi.single c 1) r := by
  rw [jacobianK_def, Dynamics.jacobianMatrix_apply]

/-- Partial-derivative representation of `jacobianF`. -/
theorem jacobianF_apply_eq_deriv {m : ℕ} {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℝ} {v : Fin m → ℝ} (hf : DifferentiableAt ℝ (fSys x) v) (r c : Fin m) :
    jacobianF fSys x v r c = deriv (fun s ↦ fSys x (Function.update v c s) r) (v c) := by
  rw [jacobianF_def]; exact Dynamics.jacobianMatrix_apply_eq_deriv hf r c

/-- Partial-derivative representation of `jacobianK`. -/
theorem jacobianK_apply_eq_deriv {m : ℕ} {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x : ℝ} {v : Fin m → ℝ} {t : ℝ} (hK : DifferentiableAt ℝ (fun u ↦ KSys x u t) v)
    (r c : Fin m) :
    jacobianK KSys x v t r c = deriv (fun s ↦ KSys x (Function.update v c s) t r) (v c) := by
  rw [jacobianK_def]; exact Dynamics.jacobianMatrix_apply_eq_deriv hK r c

/-- Action of `jacobianF fSys x v` on `w` equals `fderiv ℝ (fSys x) v w`. -/
theorem jacobianF_mulVec_eq_fderiv {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℝ) (v w : Fin m → ℝ) : jacobianF fSys x v *ᵥ w = fderiv ℝ (fSys x) v w := by
  rw [jacobianF_def, ← Matrix.toLin'_apply, Dynamics.toLin'_jacobianMatrix]; rfl

/-- Action of `jacobianK KSys x v t` on `w` equals `fderiv ℝ (K x · t) v w`. -/
theorem jacobianK_mulVec_eq_fderiv {m : ℕ} (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x : ℝ) (v : Fin m → ℝ) (t : ℝ) (w : Fin m → ℝ) :
    jacobianK KSys x v t *ᵥ w = fderiv ℝ (fun u ↦ KSys x u t) v w := by
  rw [jacobianK_def, ← Matrix.toLin'_apply, Dynamics.toLin'_jacobianMatrix]; rfl

/-- Complex stability coordinate pair `(h * λ, h^2 * γ)`. -/
def sysStabilityPair (h : ℝ) (lam gam : ℂ) : ℂ × ℂ :=
  ((h : ℂ) * lam, ((h ^ 2 : ℝ) : ℂ) * gam)
theorem sysStabilityPair_def (h : ℝ) (lam gam : ℂ) :
    sysStabilityPair h lam gam = ((h : ℂ) * lam, ((h ^ 2 : ℝ) : ℂ) * gam) := by rfl

/-- Real negative-modulus stability coordinate pair
`(-h * √((λ* λ).re), -h^2 * √((γ* γ).re))`. -/
noncomputable def sysNegModulusPair (h : ℝ) (lam gam : ℂ) : ℝ × ℝ :=
  (-h * Real.sqrt ((starRingEnd ℂ lam * lam).re),
    -(h ^ 2) * Real.sqrt ((starRingEnd ℂ gam * gam).re))
theorem sysNegModulusPair_def (h : ℝ) (lam gam : ℂ) :
    sysNegModulusPair h lam gam =
      (-h * Real.sqrt ((starRingEnd ℂ lam * lam).re),
        -(h ^ 2) * Real.sqrt ((starRingEnd ℂ gam * gam).re)) := by rfl

/-- Identity `Real.sqrt ((starRingEnd ℂ z * z).re) = ‖z‖`. -/
theorem sqrt_star_mul_self_re_eq_norm (z : ℂ) :
    Real.sqrt ((starRingEnd ℂ z * z).re) = ‖z‖ := by
  rw [show (starRingEnd ℂ z * z).re = Complex.normSq z by simp [Complex.normSq_apply],
    Complex.norm_def]

/-- For real nonpositive eigenvalues `λ = r ≤ 0`, `γ = s ≤ 0`, `(h * λ, h^2 * γ)` agrees with
`(-h * √((λ* λ).re), -h^2 * √((γ* γ).re))`. -/
theorem sysStabilityPair_eq_negModulusPair_of_nonpos (h : ℝ) {r s : ℝ}
    (hr : r ≤ 0) (hs : s ≤ 0) :
    sysStabilityPair h (r : ℂ) (s : ℂ) =
      (((sysNegModulusPair h (r : ℂ) (s : ℂ)).1 : ℂ),
        ((sysNegModulusPair h (r : ℂ) (s : ℂ)).2 : ℂ)) := by
  simp only [sysStabilityPair_def, sysNegModulusPair_def, sqrt_star_mul_self_re_eq_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hr, abs_of_nonpos hs]
  ext <;> simp

/-- Both coordinates of `sysNegModulusPair h lam gam` are nonpositive whenever `0 ≤ h`. -/
theorem sysNegModulusPair_nonpos (h : ℝ) (hh : 0 ≤ h) (lam gam : ℂ) :
    (sysNegModulusPair h lam gam).1 ≤ 0 ∧ (sysNegModulusPair h lam gam).2 ≤ 0 := by
  simp only [sysNegModulusPair_def]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (Real.sqrt_nonneg _),
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg h)) (Real.sqrt_nonneg _)⟩

/-- Coordinate Jacobian `J_f(x, v)` of an affine-linear system `fSys _ v = A *ᵥ v + b`
equals `A`. -/
theorem linearSys_jacobianF_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : ℝ) (v : Fin m → ℝ) :
    jacobianF (fun _ u ↦ A *ᵥ u + b) x v = A := by
  rw [jacobianF_def]
  exact Dynamics.jacobianMatrix_eq_of_hasFDerivAt
    ((Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt.add_const b)

private lemma linearSys_jacobianF_sub_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : ℝ) (v : Fin m → ℝ) :
    jacobianF (fun _ u ↦ A *ᵥ u - b) x v = A := by
  rw [show (fun _ u ↦ A *ᵥ u - b) = (fun _ u ↦ A *ᵥ u + -b) from
    funext fun _ ↦ funext fun u ↦ funext fun k ↦ sub_eq_add_neg ((A *ᵥ u) k) (b k)]
  exact linearSys_jacobianF_eq A (-b) x v

/-- Coordinate Jacobian `J_K(x, v, t)` of a linear kernel `KSys _ v _ = B *ᵥ v` equals `B`. -/
theorem linearSys_jacobianK_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ) (v : Fin m → ℝ) (t : ℝ) :
    jacobianK (fun _ u _ ↦ B *ᵥ u) x v t = B := by
  rw [jacobianK_def]
  exact Dynamics.jacobianMatrix_eq_of_hasFDerivAt
    (Matrix.toLin' B).toContinuousLinearMap.hasFDerivAt

/-- A real left eigenvalue `μ` of a real square matrix `M` (`w ᵥ* M = μ • w` with `w ≠ 0`) is
a complex eigenvalue `(μ : ℂ)` of the complexified endomorphism
`(Matrix.map M ((↑) : ℝ → ℂ)).toLin'`. -/
theorem hasEigenvalue_of_vecMul_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ)
    (hw : w ≠ 0) (μ : ℝ) (hM : w ᵥ* M = μ • w) :
    Module.End.HasEigenvalue (Matrix.map M ((↑) : ℝ → ℂ)).toLin' (μ : ℂ) := by
  let Mℂ : Matrix (Fin m) (Fin m) ℂ := Matrix.map M ((↑) : ℝ → ℂ)
  have hmulR : (Mᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_transpose, hM, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_self]
  have hdetR : (Mᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hmulR⟩
  have hmap : (Mℂ - (μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))ᵀ =
      Matrix.map (Mᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) ((↑) : ℝ → ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Mℂ]
    · simp [Mℂ, hij, Ne.symm hij]
  have hdetC : (Mℂ - (μ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
    rw [← Matrix.det_transpose, hmap]
    have hdetMap := (Complex.ofRealHom).map_det (Mᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ))
    rw [hdetR, map_zero] at hdetMap
    exact hdetMap.symm
  obtain ⟨u, hu0, hmulC⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
  have heig : (Matrix.map M ((↑) : ℝ → ℂ)).toLin' u = (μ : ℂ) • u := by
    change Mℂ *ᵥ u = (μ : ℂ) • u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmulC
    exact hmulC
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig, hu0⟩

/-- **Modal Jacobian implicit stability for multi-component Volterra IDE systems**:
for `fSys _ v = A *ᵥ v - A *ᵥ eqVec` and `KSys _ v _ = B *ᵥ v`, if `w ≠ 0` is a common left
eigenvector of `jacobianF fSys x₀ v₀` (eigenvalue `r ≤ 0`) and `jacobianK KSys x₀ v₀ t₀`
(eigenvalue `s ≤ 0`) with `(r, s) ≠ (0, 0)` and `w ⬝ᵥ eqVec = 1`, and `Y` is an implicit
trajectory starting from `2 • eqVec` with stepsize `h > 0`, then:
(a) `(r : ℂ)` and `(s : ℂ)` are eigenvalues of the complexified coordinate Jacobians;
(b) `sysStabilityPair h (r : ℂ) (s : ℂ)` agrees with `sysNegModulusPair h (r : ℂ) (s : ℂ)` and
    both coordinates are nonpositive;
(c) the modal projection `i ↦ w ⬝ᵥ Y i` coincides with `implicitStabilityFn (h * r) (h ^ 2 * s)`;
(d) `|w ⬝ᵥ Y i| < 2` for every step `i ≥ 1`. -/
theorem jacobian_modal_implicitStability {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} {eqVec w : Fin m → ℝ}
    {x₀ : ℝ} {v₀ : Fin m → ℝ} {t₀ h r s : ℝ} {Y : ℕ → Fin m → ℝ}
    (hA : w ᵥ* jacobianF (fun _ v ↦ A *ᵥ v - A *ᵥ eqVec) x₀ v₀ = r • w)
    (hB : w ᵥ* jacobianK (fun _ v _ ↦ B *ᵥ v) x₀ v₀ t₀ = s • w)
    (hwne : w ≠ 0) (hweq : w ⬝ᵥ eqVec = 1)
    (hh : 0 < h) (hr : r ≤ 0) (hs : s ≤ 0) (hne : r < 0 ∨ s < 0)
    (hY : IsImplicitVolterraSysTrajectory
      (fun _ v ↦ A *ᵥ v - A *ᵥ eqVec) (fun _ v _ ↦ B *ᵥ v) x₀ (2 • eqVec) h Y) :
    (Module.End.HasEigenvalue
        (Matrix.map (jacobianF (fun _ v ↦ A *ᵥ v - A *ᵥ eqVec) x₀ v₀) ((↑) : ℝ → ℂ)).toLin'
        (r : ℂ) ∧
      Module.End.HasEigenvalue
        (Matrix.map (jacobianK (fun _ v _ ↦ B *ᵥ v) x₀ v₀ t₀) ((↑) : ℝ → ℂ)).toLin'
        (s : ℂ)) ∧
    (sysStabilityPair h (r : ℂ) (s : ℂ) =
        (((sysNegModulusPair h (r : ℂ) (s : ℂ)).1 : ℂ),
          ((sysNegModulusPair h (r : ℂ) (s : ℂ)).2 : ℂ)) ∧
      (sysNegModulusPair h (r : ℂ) (s : ℂ)).1 ≤ 0 ∧
      (sysNegModulusPair h (r : ℂ) (s : ℂ)).2 ≤ 0) ∧
    (∀ i, w ⬝ᵥ Y i = implicitStabilityFn (h * r) (h ^ 2 * s) i) ∧
    (∀ i ≥ 1, |w ⬝ᵥ Y i| < 2) := by
  let fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun _ v ↦ A *ᵥ v - A *ᵥ eqVec
  let KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ) := fun _ v _ ↦ B *ᵥ v
  have hJF : jacobianF fSys x₀ v₀ = A := linearSys_jacobianF_sub_eq A (A *ᵥ eqVec) x₀ v₀
  have hJK : jacobianK KSys x₀ v₀ t₀ = B := linearSys_jacobianK_eq B x₀ v₀ t₀
  have hwA : w ᵥ* A = r • w := by rwa [← hJF]
  have hwB : w ᵥ* B = s • w := by rwa [← hJK]
  refine ⟨⟨hasEigenvalue_of_vecMul_eq _ w hwne r hA, hasEigenvalue_of_vecMul_eq _ w hwne s hB⟩,
    ⟨sysStabilityPair_eq_negModulusPair_of_nonpos h hr hs,
      sysNegModulusPair_nonpos h hh.le (r : ℂ) (s : ℂ)⟩, ?_⟩
  let y : ℕ → ℝ := fun i ↦ w ⬝ᵥ Y i
  rcases (isImplicitVolterraSysTrajectory_iff fSys KSys x₀ (2 • eqVec) h Y).mp hY with
    ⟨hY0, hYStep⟩
  have hy0 : y 0 = 2 := by
    dsimp only [y]
    rw [hY0, two_nsmul, dotProduct_add, hweq]
    norm_num
  have hdotA : ∀ v : Fin m → ℝ, w ⬝ᵥ (A *ᵥ v) = r * (w ⬝ᵥ v) := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, hwA, smul_dotProduct, smul_eq_mul]
  have hdotB : ∀ v : Fin m → ℝ, w ⬝ᵥ (B *ᵥ v) = s * (w ⬝ᵥ v) := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, hwB, smul_dotProduct, smul_eq_mul]
  have hstep : ∀ i : ℕ, IsImplicitTestStep r s h y i := fun i ↦ by
    have hi := congrArg (dotProduct w) ((isImplicitVolterraSysStep_iff fSys KSys x₀ h Y i).mp
      (hYStep i))
    change y (i + 1) = w ⬝ᵥ (Y i + h • implicitSysG fSys KSys x₀ h Y i) at hi
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, implicitSysG_def, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hi
    have hfDot : w ⬝ᵥ fSys (gridNode x₀ h (i + 1)) (Y (i + 1)) = r * (y (i + 1) - 1) := by
      dsimp only [fSys]
      rw [dotProduct_sub, hdotA (Y (i + 1)), hdotA eqVec, hweq]
      change r * y (i + 1) - r * 1 = r * (y (i + 1) - 1)
      ring
    have hKDot : w ⬝ᵥ trapeziumKernelVecSum KSys x₀ h (i + 1) (gridNode x₀ h (i + 1)) Y =
        s * ((∑ j ∈ Finset.range (i + 2), 2 * y j) - y 0 - y (i + 1)) := by
      rw [trapeziumKernelVecSum_def, dotProduct_sub, dotProduct_sub, dotProduct_sum]
      simp only [KSys, dotProduct_smul, smul_eq_mul, hdotB]
      change (∑ j ∈ Finset.range (i + 2), 2 * (s * y j)) - s * y 0 - s * y (i + 1) =
        s * ((∑ j ∈ Finset.range (i + 2), 2 * y j) - y 0 - y (i + 1))
      have hsum : ∑ j ∈ Finset.range (i + 2), 2 * (s * y j) =
          s * ∑ j ∈ Finset.range (i + 2), 2 * y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum]
      ring
    rw [isImplicitTestStep_def]
    nth_rw 1 [hi]
    rw [hfDot, hKDot]
    change y i + h * (r * (y (i + 1) - 1) +
        (h / 2) * (s * ((∑ j ∈ Finset.range (i + 2), 2 * y j) - y 0 - y (i + 1)))) =
      y i + h * (r * (y (i + 1) - 1)) +
        (s * h ^ 2 / 2) * ((∑ j ∈ Finset.range (i + 2), 2 * y j) - y 0 - y (i + 1))
    ring
  have hden : 2 - 2 * (h * r) - h ^ 2 * s ≠ 0 :=
    implicitDenom_ne_zero (mul_nonpos_of_nonneg_of_nonpos hh.le hr)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) hs)
  exact ⟨(isImplicitTestStep_iff_eq_implicitStabilityFn hden).mp ⟨hy0, hstep⟩,
    fun i hi ↦ abs_testStep_lt_two_of_nonpos hr hs hh hne hy0 hstep hi⟩

/-- **Counterexample to the Appendix A complex eigenvalue mapping**: for `fSys _ v = A *ᵥ v` with
`A = !![-1, -1; 1, -1]`, `J = A` has eigenvalue `λ = -1 + I` (`Re(λ) = -1 ≤ 0`), yet at `h = 1`,
`(h : ℂ) * λ ≠ ((-h * √((λ* λ).re) : ℝ) : ℂ)` and their real parts differ (`-1 ≠ -√2`). -/
theorem appendixA_complex_eigenvalue_mapping_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), -1; 1, -1]
    let fSys : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ v ↦ A *ᵥ v
    let J := jacobianF fSys 0 0; let lam : ℂ := -1 + Complex.I; let h : ℝ := 1
    J = A ∧ Module.End.HasEigenvalue (Matrix.map J ((↑) : ℝ → ℂ)).toLin' lam ∧ lam.re ≤ 0 ∧
      (h : ℂ) * lam ≠ ((-h * Real.sqrt ((starRingEnd ℂ lam * lam).re) : ℝ) : ℂ) ∧
      ((h : ℂ) * lam).re ≠ -h * Real.sqrt ((starRingEnd ℂ lam * lam).re) := by
  intro A fSys J lam h
  have hJA : J = A := by
    dsimp only [J]; rw [jacobianF_def]
    exact Dynamics.jacobianMatrix_eq_of_hasFDerivAt
      (Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt
  have heig : Module.End.HasEigenvalue (Matrix.map J ((↑) : ℝ → ℂ)).toLin' lam := by
    rw [hJA]; let v : Fin 2 → ℂ := ![1, -Complex.I]
    have hv0 : v ≠ 0 := fun hv ↦ by simpa [v] using congrFun hv 0
    have hmul : (Matrix.map A ((↑) : ℝ → ℂ)).toLin' v = lam • v := by
      ext i; fin_cases i
      · simp [A, v, lam, Matrix.mulVec, dotProduct]
      · simp [A, v, lam, Matrix.mulVec, dotProduct]; ring_nf; simp [Complex.I_sq]; ring
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hmul, hv0⟩
  have hneC : (h : ℂ) * lam ≠ ((-h * Real.sqrt ((starRingEnd ℂ lam * lam).re) : ℝ) : ℂ) :=
    fun heq ↦ by have him := congrArg Complex.im heq; simp [h, lam] at him
  have hneR : ((h : ℂ) * lam).re ≠ -h * Real.sqrt ((starRingEnd ℂ lam * lam).re) := by
    rw [show (starRingEnd ℂ lam * lam).re = 2 by simp [lam]; norm_num]
    simp only [h, lam, Complex.ofReal_one, one_mul, Complex.add_re, Complex.neg_re,
      Complex.one_re, Complex.I_re, add_zero, neg_mul]
    intro heq
    have hsq2 : (Real.sqrt 2) ^ 2 = 1 ^ 2 := by rw [show Real.sqrt 2 = 1 by linarith]
    rw [Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2
  exact ⟨hJA, heig, by norm_num [lam], hneC, hneR⟩

/-- Purely imaginary eigenvalue (`λ = i`, `Re(λ) = 0`) example for `J = !![0, -1; 1, 0]` showing
`Re(h λ) = 0 ≠ -1 = -h √((λ* λ).re)` at `h = 1`. -/
theorem appendixA_imag_eigenvalue_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]; let lam : ℂ := Complex.I
    Module.End.HasEigenvalue (Matrix.map J ((↑) : ℝ → ℂ)).toLin' lam ∧ lam.re ≤ 0 ∧
      ((1 : ℂ) * lam).re ≠ -(1 : ℝ) * Real.sqrt ((starRingEnd ℂ lam * lam).re) := by
  intro J lam; let v : Fin 2 → ℂ := ![1, -Complex.I]
  have hv0 : v ≠ 0 := fun hv ↦ by simpa [v] using congrFun hv 0
  have hmul : (Matrix.map J ((↑) : ℝ → ℂ)).toLin' v = lam • v := by
    ext i; fin_cases i <;> simp [J, v, lam, Matrix.mulVec, dotProduct]
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hmul, hv0⟩,
    by norm_num [lam], ?_⟩
  rw [show (starRingEnd ℂ lam * lam).re = 1 by simp [lam]]; simp [lam]

/-- Concrete `2 × 2` non-diagonal witness for `jacobian_modal_implicitStability` and
`existsUnique_implicitVolterraSysTrajectory` with `A = !![-2, 1; 0, -3]`,
`B = !![-1, 1; 0, -4]`, `w = ![0, 1]`, `eqVec = ![0, 1]`, `r = -3`, `s = -4`, and `h = 1 / 10`. -/
theorem systemModalStability_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 1; 0, -3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 1; 0, -4]
    let eqVec : Fin 2 → ℝ := ![0, 1]
    let w : Fin 2 → ℝ := ![0, 1]
    let fSys : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ v ↦ A *ᵥ v - A *ᵥ eqVec
    let KSys : ℝ → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ v _ ↦ B *ᵥ v
    let h : ℝ := 1 / 10
    let r : ℝ := -3
    let s : ℝ := -4
    A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧
      (∃! Y : ℕ → Fin 2 → ℝ, IsImplicitVolterraSysTrajectory fSys KSys 0 (2 • eqVec) h Y) ∧
      ∀ Y : ℕ → Fin 2 → ℝ, IsImplicitVolterraSysTrajectory fSys KSys 0 (2 • eqVec) h Y →
        Module.End.HasEigenvalue (Matrix.map (jacobianF fSys 0 0) ((↑) : ℝ → ℂ)).toLin' (r : ℂ) ∧
        Module.End.HasEigenvalue (Matrix.map (jacobianK KSys 0 0 0) ((↑) : ℝ → ℂ)).toLin'
          (s : ℂ) ∧
        sysStabilityPair h (r : ℂ) (s : ℂ) =
          (((sysNegModulusPair h (r : ℂ) (s : ℂ)).1 : ℂ),
            ((sysNegModulusPair h (r : ℂ) (s : ℂ)).2 : ℂ)) ∧
        (∀ i, w ⬝ᵥ Y i = implicitStabilityFn (h * r) (h ^ 2 * s) i) ∧
        (∀ i ≥ 1, |w ⬝ᵥ Y i| < 2) := by
  intro A B eqVec w fSys KSys h r s
  have hcontr : |h| * 3 + (h ^ 2 / 2) * 5 < 1 := by norm_num [h]
  have hfLip : ∀ (_ : ℝ) (u v : Fin 2 → ℝ) (k : Fin 2),
      |fSys 0 u k - fSys 0 v k| ≤ 3 * ‖u - v‖ := by
    intro _ u v k
    have h0 : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 0
    have h1 : |u 1 - v 1| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 1
    fin_cases k
    · change |fSys 0 u 0 - fSys 0 v 0| ≤ 3 * ‖u - v‖
      have hsub : fSys 0 u 0 - fSys 0 v 0 = -2 * (u 0 - v 0) + (u 1 - v 1) := by
        simp only [fSys, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hsub]
      calc |-2 * (u 0 - v 0) + (u 1 - v 1)|
          ≤ |-2 * (u 0 - v 0)| + |u 1 - v 1| := abs_add_le _ _
        _ = 2 * |u 0 - v 0| + |u 1 - v 1| := by
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
        _ ≤ 2 * ‖u - v‖ + ‖u - v‖ := add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num)) h1
        _ = 3 * ‖u - v‖ := by ring
    · change |fSys 0 u 1 - fSys 0 v 1| ≤ 3 * ‖u - v‖
      have hsub : fSys 0 u 1 - fSys 0 v 1 = -3 * (u 1 - v 1) := by
        simp only [fSys, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hKLip : ∀ (_ : ℝ) (u v : Fin 2 → ℝ) (k : Fin 2),
      |KSys 0 u 0 k - KSys 0 v 0 k| ≤ 5 * ‖u - v‖ := by
    intro _ u v k
    have h0 : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 0
    have h1 : |u 1 - v 1| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 1
    have hnn : 0 ≤ ‖u - v‖ := norm_nonneg (u - v)
    fin_cases k
    · change |KSys 0 u 0 0 - KSys 0 v 0 0| ≤ 5 * ‖u - v‖
      have hsub : KSys 0 u 0 0 - KSys 0 v 0 0 = -(u 0 - v 0) + (u 1 - v 1) := by
        simp only [KSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hsub]
      calc |-(u 0 - v 0) + (u 1 - v 1)|
          ≤ |-(u 0 - v 0)| + |u 1 - v 1| := abs_add_le _ _
        _ = |u 0 - v 0| + |u 1 - v 1| := by rw [abs_neg]
        _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add h0 h1
        _ ≤ 5 * ‖u - v‖ := by linarith
    · change |KSys 0 u 0 1 - KSys 0 v 0 1| ≤ 5 * ‖u - v‖
      have hsub : KSys 0 u 0 1 - KSys 0 v 0 1 = -4 * (u 1 - v 1) := by
        simp only [KSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      calc 4 * |u 1 - v 1| ≤ 4 * ‖u - v‖ := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 5 * ‖u - v‖ := by linarith
  have hEx : ∃! Y : ℕ → Fin 2 → ℝ, IsImplicitVolterraSysTrajectory fSys KSys 0 (2 • eqVec) h Y :=
    existsUnique_implicitVolterraSysTrajectory 0 (2 • eqVec) h 3 5 hfLip hKLip hcontr
  refine ⟨by norm_num [A], by norm_num [B], hEx, fun Y hY ↦ ?_⟩
  have hJF : jacobianF fSys 0 0 = A := linearSys_jacobianF_sub_eq A (A *ᵥ eqVec) 0 0
  have hJK : jacobianK KSys 0 0 0 = B := linearSys_jacobianK_eq B 0 0 0
  have hA : w ᵥ* jacobianF fSys 0 0 = r • w := by
    rw [hJF]
    ext k; fin_cases k <;> simp [A, w, r, Matrix.vecMul]
  have hB : w ᵥ* jacobianK KSys 0 0 0 = s • w := by
    rw [hJK]
    ext k; fin_cases k <;> simp [B, w, s, Matrix.vecMul]
  have hwne : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 1
  have hweq : w ⬝ᵥ eqVec = 1 := by simp [w, eqVec, dotProduct]
  obtain ⟨⟨hEigF, hEigK⟩, ⟨hPair, _, _⟩, hProj, hBnd⟩ :=
    jacobian_modal_implicitStability hA hB hwne hweq (by norm_num [h]) (by norm_num [r])
      (by norm_num [s]) (Or.inl (by norm_num [r])) hY
  exact ⟨hEigF, hEigK, hPair, hProj, hBnd⟩

end SystemSolvers

end Papers.arxiv_2306_12600

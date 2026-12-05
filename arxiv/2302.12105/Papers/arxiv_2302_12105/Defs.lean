module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Basic.Real.Sign

/-!
# Core Definitions for Constant-Step $\ell_1$-Composite Subgradient Optimization

Defines the minimal-norm subgradient operator `minNormSubgrad`, composite $\ell_1$ objective
`l1Composite`, coordinate subdifferential `coordSubdiff`, sign partition sets, admissible decrease
directions `IsAdmissibleDecreaseDir`, 1D oscillation sequence `absSubgradIter`, Algorithm 1
(`subgradStep`, `subgradIter`), linear contraction factor `subgradRate`, and Algorithm 2
(`accSubphase`, `accMomPhase`, `accDirDeriv`, `accStep`, `accIter`, `accPosIter`), together with
their `@[simp]` unfolding API.
-/

public section

namespace Papers.arxiv_2302_12105

open scoped InnerProductSpace

/-! ### 1. Minimal-norm subgradient and $\ell_1$-composite objective -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Minimal-norm subgradient operator $\partial^- f(x)$ on a complete real inner product space `E`,
defined as the metric projection of `0` onto `Optimization.hilbertSubdiff f x` when nonempty, and
`0` otherwise. -/
@[expose] noncomputable def minNormSubgrad (f : E → ℝ) (x : E) : E := by
  classical
  exact if h : (Optimization.hilbertSubdiff f x).Nonempty then
    GameTheory.hilbertProjection (Optimization.hilbertSubdiff f x) h
      (Optimization.isClosed_hilbertSubdiff f x).isComplete
      (Optimization.convex_hilbertSubdiff f x) 0
  else 0

theorem minNormSubgrad_def (f : E → ℝ) (x : E) :
    minNormSubgrad f x = by
      classical
      exact if h : (Optimization.hilbertSubdiff f x).Nonempty then
        GameTheory.hilbertProjection (Optimization.hilbertSubdiff f x) h
          (Optimization.isClosed_hilbertSubdiff f x).isComplete
          (Optimization.convex_hilbertSubdiff f x) 0
      else 0 := rfl

end CoreDefs

section FinDefs

variable {n : ℕ}

/-- Composite $\ell_1$-regularized objective $f(x) = g(x) + \gamma |x|_1$ on
`EuclideanSpace ℝ (Fin n)`, defined using `Optimization.weightedL1`. -/
@[expose] noncomputable def l1Composite (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g x + Optimization.weightedL1 γ x

theorem l1Composite_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ x = g x + Optimization.weightedL1 γ x := rfl

@[simp, grind =]
theorem l1Composite_apply (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ x = g x + γ * ∑ i : Fin n, |x i| := by
  rw [l1Composite_def, Optimization.weightedL1_def]

/-- The `i`-th coordinate projection $\partial_i f(x) = \{y_i \mid y \in \partial f(x)\}$ of the
Hilbert subdifferential of `f` at `x`. -/
@[expose] noncomputable def coordSubdiff (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' Optimization.hilbertSubdiff f x

theorem coordSubdiff_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordSubdiff f i x =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' Optimization.hilbertSubdiff f x := rfl

@[simp, grind =]
theorem mem_coordSubdiff_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    r ∈ coordSubdiff f i x ↔ ∃ y ∈ Optimization.hilbertSubdiff f x, y i = r := Iff.rfl

/-- Subset $\alpha_x^+ = \{i \in \mathrm{Fin}\, n \mid 0 < x_i\}$ of strictly positive coordinates.
-/
@[expose] noncomputable def posCoords (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ 0 < x i

/-- Subset $\alpha_x^- = \{i \in \mathrm{Fin}\, n \mid x_i < 0\}$ of strictly negative coordinates.
-/
@[expose] noncomputable def negCoords (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i < 0

/-- Subset $\beta_x = \{i \in \mathrm{Fin}\, n \mid x_i = 0\}$ of zero coordinates of `x`. -/
@[expose] noncomputable def zeroCoords (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i = 0

@[simp, grind =]
theorem mem_posCoords_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ posCoords x ↔ 0 < x i := by
  unfold posCoords; simp

@[simp, grind =]
theorem mem_negCoords_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ negCoords x ↔ x i < 0 := by
  unfold negCoords; simp

@[simp, grind =]
theorem mem_zeroCoords_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ zeroCoords x ↔ x i = 0 := by
  unfold zeroCoords; simp

/-- Admissibility condition on a displacement `v` from `x` for objective `f` (`\eqref{eq:hp_v}`).
-/
@[expose] def IsAdmissibleDecreaseDir (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i ∈ posCoords x, 0 ≤ x i + v i) ∧
  (∀ i ∈ negCoords x, x i + v i ≤ 0) ∧
  (∀ i ∈ zeroCoords x, minNormSubgrad f x i = 0 → v i = 0) ∧
  (∀ i ∈ zeroCoords x, minNormSubgrad f x i < 0 → 0 ≤ v i) ∧
  (∀ i ∈ zeroCoords x, 0 < minNormSubgrad f x i → v i ≤ 0)

theorem isAdmissibleDecreaseDir_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleDecreaseDir f x v =
      ((∀ i ∈ posCoords x, 0 ≤ x i + v i) ∧
        (∀ i ∈ negCoords x, x i + v i ≤ 0) ∧
        (∀ i ∈ zeroCoords x, minNormSubgrad f x i = 0 → v i = 0) ∧
        (∀ i ∈ zeroCoords x, minNormSubgrad f x i < 0 → 0 ≤ v i) ∧
        (∀ i ∈ zeroCoords x, 0 < minNormSubgrad f x i → v i ≤ 0)) := rfl

@[simp, grind =]
theorem isAdmissibleDecreaseDir_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    IsAdmissibleDecreaseDir f x v ↔
      (∀ i ∈ posCoords x, 0 ≤ x i + v i) ∧
        (∀ i ∈ negCoords x, x i + v i ≤ 0) ∧
        (∀ i ∈ zeroCoords x, minNormSubgrad f x i = 0 → v i = 0) ∧
        (∀ i ∈ zeroCoords x, minNormSubgrad f x i < 0 → 0 ≤ v i) ∧
        (∀ i ∈ zeroCoords x, 0 < minNormSubgrad f x i → v i ≤ 0) := Iff.rfl

/-! ### 2. 1D oscillation and Algorithm 1 definitions -/

/-- One step of the classical constant-step subgradient method on `x ↦ |x|`. -/
@[expose] noncomputable def absSubgradStep (h x : ℝ) : ℝ :=
  x - h * Real.sign x

theorem absSubgradStep_def (h x : ℝ) : absSubgradStep h x = x - h * Real.sign x := rfl

@[simp, grind =]
theorem absSubgradStep_apply (h x : ℝ) : absSubgradStep h x = x - h * Real.sign x := rfl

/-- Sequence of iterates generated by repeatedly applying `absSubgradStep h` from `x₀ : ℝ`. -/
@[expose] noncomputable def absSubgradIter (h x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => absSubgradStep h (absSubgradIter h x₀ k)

@[simp, grind =]
theorem absSubgradIter_zero (h x₀ : ℝ) : absSubgradIter h x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem absSubgradIter_succ (h x₀ : ℝ) (k : ℕ) :
    absSubgradIter h x₀ (k + 1) = absSubgradStep h (absSubgradIter h x₀ k) := rfl

/-- Provisional constant-step subgradient point `x - h • minNormSubgrad f x`. -/
@[expose] noncomputable def subgradTemp (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - h • minNormSubgrad f x

theorem subgradTemp_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subgradTemp f h x = x - h • minNormSubgrad f x := rfl

@[simp, grind =]
theorem subgradTemp_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subgradTemp f h x i = x i - h * minNormSubgrad f x i := by simp [subgradTemp_def]

/-- Index set `I = {i | sign(subgradTemp f h x i * x i) ≤ 0}` from line 8 of Algorithm 1,
containing strictly sign-crossing coordinates together with zero
coordinates `x i = 0` (which remain `0` under `subgradPhase1Pt`). -/
@[expose] noncomputable def signCrossCoords (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ Real.sign (subgradTemp f h x i * x i) ≤ 0

@[simp, grind =]
theorem mem_signCrossCoords_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ signCrossCoords f h x ↔ Real.sign (subgradTemp f h x i * x i) ≤ 0 := by
  unfold signCrossCoords; simp

/-- Phase 1 point projecting sign-crossing coordinates `i ∈ signCrossCoords f h x` to `0`. -/
@[expose] noncomputable def subgradPhase1Pt (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical exact WithLp.toLp 2 fun i ↦ if i ∈ signCrossCoords f h x then 0 else x i

@[simp, grind =]
theorem subgradPhase1Pt_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subgradPhase1Pt f h x i = if i ∈ signCrossCoords f h x then 0 else x i := by
  unfold subgradPhase1Pt; simp

/-- Phase 2 search direction using re-evaluated `minNormSubgrad` at `subgradPhase1Pt` on
`signCrossCoords f h x` and at `x` off it. -/
@[expose] noncomputable def subgradPhase2Dir (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 fun i ↦
    if i ∈ signCrossCoords f h x then -h * minNormSubgrad f (subgradPhase1Pt f h x) i
    else -h * minNormSubgrad f x i

@[simp, grind =]
theorem subgradPhase2Dir_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subgradPhase2Dir f h x i =
      if i ∈ signCrossCoords f h x then -h * minNormSubgrad f (subgradPhase1Pt f h x) i
      else -h * minNormSubgrad f x i := by
  unfold subgradPhase2Dir; simp

/-- Phase 2 candidate point `subgradPhase1Pt f h x + subgradPhase2Dir f h x`. -/
@[expose] noncomputable def subgradPhase2Pt (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  subgradPhase1Pt f h x + subgradPhase2Dir f h x

theorem subgradPhase2Pt_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subgradPhase2Pt f h x = subgradPhase1Pt f h x + subgradPhase2Dir f h x := rfl

@[simp, grind =]
theorem subgradPhase2Pt_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subgradPhase2Pt f h x i = subgradPhase1Pt f h x i + subgradPhase2Dir f h x i := rfl

/-- Single step of Algorithm 1 (constant-step subgradient method for $\ell_1$-composite
optimization). -/
@[expose] noncomputable def subgradStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i) then subgradTemp f h x
    else if f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x) then subgradPhase1Pt f h x
    else subgradPhase2Pt f h x

theorem subgradStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subgradStep f h x =
      if ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i) then subgradTemp f h x
      else if f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x) then subgradPhase1Pt f h x
      else subgradPhase2Pt f h x := rfl

/-- Sequence of iterates produced by `subgradStep f h` from initial guess `x₀`. -/
@[expose] noncomputable def subgradIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => subgradStep f h (subgradIter f h x₀ k)

@[simp, grind =]
theorem subgradIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : subgradIter f h x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem subgradIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    subgradIter f h x₀ (k + 1) = subgradStep f h (subgradIter f h x₀ k) := rfl

/-- Linear contraction factor `max (1 - μ / L) (1 + μ / L)⁻¹` at step size `1 / L`. -/
@[expose] noncomputable def subgradRate (L μ : ℝ) : ℝ :=
  max (1 - μ / L) (1 + μ / L)⁻¹

theorem subgradRate_def (L μ : ℝ) :
    subgradRate L μ = max (1 - μ / L) (1 + μ / L)⁻¹ := rfl

/-- Coordinate step fraction `η_i` realizing the Phase 1 displacement on sign-crossing
coordinates. -/
@[expose] noncomputable def phase1StepFrac (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if h = 0 ∨ minNormSubgrad f x i = 0 then 0 else x i / (h * minNormSubgrad f x i)

theorem phase1StepFrac_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phase1StepFrac f h x i =
      if h = 0 ∨ minNormSubgrad f x i = 0 then 0 else x i / (h * minNormSubgrad f x i) := rfl

/-! ### 3. Algorithm 2 (accelerated conservative subgradient method) definitions -/

/-- Subgradient subphase of Algorithm 2 returning `(qOld, q, pMid)` from `(x, p)`. -/
@[expose] noncomputable def accSubphase (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  exact if ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i) then
    (x, subgradTemp f h x, WithLp.toLp 2 fun i ↦ if subgradTemp f h x i = 0 then 0 else p i)
  else
    let x' := subgradPhase1Pt f h x
    let x'' := subgradPhase2Pt f h x
    let pI := WithLp.toLp 2 fun i ↦ if i ∈ signCrossCoords f h x then 0 else p i
    if f x' < f x'' then (x', x', 0) else (x', x'', pI)

theorem accSubphase_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    accSubphase f h x p =
      if ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i) then
        (x, subgradTemp f h x, WithLp.toLp 2 fun i ↦ if subgradTemp f h x i = 0 then 0 else p i)
      else
        let x' := subgradPhase1Pt f h x
        let x'' := subgradPhase2Pt f h x
        let pI := WithLp.toLp 2 fun i ↦ if i ∈ signCrossCoords f h x then 0 else p i
        if f x' < f x'' then (x', x', 0) else (x', x'', pI) := rfl

/-- Momentum phase of Algorithm 2 projecting sign-reversing coordinates of `q + √h • pMid` to `0`
and rescaling momentum accordingly. -/
@[expose] noncomputable def accMomPhase (h : ℝ) (q pMid : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  let qRaw : EuclideanSpace ℝ (Fin n) := q + Real.sqrt h • pMid
  exact if ∃ i : Fin n, Real.sign (qRaw i * q i) < 0 then
    let q' : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ if Real.sign (qRaw i * q i) < 0 then 0 else qRaw i
    (q', (Real.sqrt h)⁻¹ • (q' - q))
  else (qRaw, pMid)

theorem accMomPhase_def (h : ℝ) (q pMid : EuclideanSpace ℝ (Fin n)) :
    accMomPhase h q pMid =
      (let qRaw : EuclideanSpace ℝ (Fin n) := q + Real.sqrt h • pMid
      if ∃ i : Fin n, Real.sign (qRaw i * q i) < 0 then
        let q' : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 fun i ↦ if Real.sign (qRaw i * q i) < 0 then 0 else qRaw i
        (q', (Real.sqrt h)⁻¹ • (q' - q))
      else (qRaw, pMid)) := rfl

/-- Orthant-consistent composite directional derivative $\widetilde\partial f(q')$. -/
@[expose] noncomputable def accDirDeriv (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (q q' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 fun i ↦
    if 0 < q i ∨ 0 < q' i then gradient g q' i + γ
    else if q i < 0 ∨ q' i < 0 then gradient g q' i - γ
    else gradient g q' i

@[simp, grind =]
theorem accDirDeriv_apply (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (q q' : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    accDirDeriv g γ q q' i =
      if 0 < q i ∨ 0 < q' i then gradient g q' i + γ
      else if q i < 0 ∨ q' i < 0 then gradient g q' i - γ
      else gradient g q' i := by
  unfold accDirDeriv; simp

/-- Single iteration of Algorithm 2 (accelerated conservative subgradient method). -/
@[expose] noncomputable def accStep (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := by
  classical
  let sub := accSubphase (l1Composite g γ) h state.1 state.2
  let mom := accMomPhase h sub.2.1 sub.2.2
  exact if ⟪accDirDeriv g γ sub.2.1 mom.1, mom.2⟫_ℝ ≤ 0 then
    (mom.1, mom.2 + (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))
  else
    (sub.2.1, (Real.sqrt h)⁻¹ • (sub.2.1 - sub.1))

theorem accStep_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    accStep g γ h state =
      let (qOld, q, pMid) := accSubphase (l1Composite g γ) h state.1 state.2
      let (q', p₂) := accMomPhase h q pMid
      let r := ⟪accDirDeriv g γ q q', p₂⟫_ℝ
      if r ≤ 0 then (q', p₂ + (Real.sqrt h)⁻¹ • (q - qOld))
      else (q, (Real.sqrt h)⁻¹ • (q - qOld)) := rfl

/-- Sequence of position-momentum state pairs generated by `accStep g γ h` from `(x₀, 0)`. -/
@[expose] noncomputable def accIter (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, 0)
  | k + 1 => accStep g γ h (accIter g γ h x₀ k)

@[simp, grind =]
theorem accIter_zero (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : accIter g γ h x₀ 0 = (x₀, 0) := rfl

@[simp, grind =]
theorem accIter_succ (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    accIter g γ h x₀ (k + 1) = accStep g γ h (accIter g γ h x₀ k) := rfl

/-- Sequence of position iterates `(accIter g γ h x₀ k).1`. -/
@[expose] noncomputable def accPosIter (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (accIter g γ h x₀ k).1

theorem accPosIter_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    accPosIter g γ h x₀ k = (accIter g γ h x₀ k).1 := rfl

@[simp, grind =]
theorem accPosIter_zero (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : accPosIter g γ h x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem accPosIter_succ (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    accPosIter g γ h x₀ (k + 1) = (accStep g γ h (accIter g γ h x₀ k)).1 := rfl

end FinDefs

end Papers.arxiv_2302_12105

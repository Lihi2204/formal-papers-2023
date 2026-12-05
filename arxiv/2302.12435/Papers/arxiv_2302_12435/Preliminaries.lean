module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masako Kishida, "Greedy Synthesis of Event- and Self-Triggered Controls with Control
Lyapunov-Barrier Function", arXiv:2302.12435 (v1), https://arxiv.org/abs/2302.12435. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2302.12435/README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preliminaries: Control-Affine Systems, CLFs, CBFs, and Baseline CLF-CBF QP

Formalization of the system model, comparison functions, Control Lyapunov Functions (CLFs),
Control Barrier Functions (CBFs), and the baseline CLF-CBF quadratic program for control-affine
systems $\dot{x} = f(x) + g(x) u$:

1. **Lie derivatives and control-affine vector fields**: scalar Lie derivative
   `Papers.«arxiv-2302.12435».lieDeriv` (reusing `Dynamics.lieDeriv`), control-input Lie
   derivative vector `Papers.«arxiv-2302.12435».lieDerivVec`, matrix-column adapter
   `Papers.«arxiv-2302.12435».matrixCols`, and linearity identity
   `Papers.«arxiv-2302.12435».lieDeriv_add_lieDerivVec_dotProduct` linking
   `L_f V(x) + L_g V(x) u` to `ODE.controlAffineField`.
2. **Control-affine plant and safe set**: `Papers.«arxiv-2302.12435».ControlAffinePlant` (bounded
   domain $\mathcal{D} \subset \mathbb{R}^n$, Lipschitz drift $f$ and control fields $g$),
   superlevel safe set `Papers.«arxiv-2302.12435».safeSet`
   ($\mathcal{C} = \{x \in \mathcal{D} \mid h(x) \ge 0\}$), and bridge to `ODE.barrierSafeSet`.
3. **Control Lyapunov Functions and Control Barrier Functions**:
   `Papers.«arxiv-2302.12435».IsPosDefOn`, `Papers.«arxiv-2302.12435».IsCLFOn`,
   `Papers.«arxiv-2302.12435».IsCBFOn` using `EReal` extrema to guard unconstrained input sets
   $\mathcal{U} = \mathbb{R}^m$, exact unconstrained characterizations
   (`Papers.«arxiv-2302.12435».isCLFOn_univ_iff`,
   `Papers.«arxiv-2302.12435».isCBFOn_univ_iff`), and forward invariance of
   `Papers.«arxiv-2302.12435».safeSet`.
4. **Baseline CLF-CBF QP**: `Papers.«arxiv-2302.12435».bClf`, `Papers.«arxiv-2302.12435».bCbf`,
   `Papers.«arxiv-2302.12435».baselineQPMat`, `Papers.«arxiv-2302.12435».baselineQPRhs`,
   feasibility equivalence `Papers.«arxiv-2302.12435».isQPFeasible_baselineQP_iff`, and unique
   attainment `Papers.«arxiv-2302.12435».existsUnique_isQPPrimalOpt_baselineQP`.

## Main declarations

- `Papers.«arxiv-2302.12435».lieDeriv`, `Papers.«arxiv-2302.12435».lieDerivVec`,
  `Papers.«arxiv-2302.12435».matrixCols`,
  `Papers.«arxiv-2302.12435».lieDeriv_add_lieDerivVec_dotProduct`.
- `Papers.«arxiv-2302.12435».ControlAffinePlant`, `Papers.«arxiv-2302.12435».safeSet`,
  `Papers.«arxiv-2302.12435».safeSet_eq_inter_barrierSafeSet`.
- `Papers.«arxiv-2302.12435».IsPosDefOn`, `Papers.«arxiv-2302.12435».IsCLFOn`,
  `Papers.«arxiv-2302.12435».IsCBFOn`, `Papers.«arxiv-2302.12435».isCLFOn_univ_iff`,
  `Papers.«arxiv-2302.12435».isCBFOn_univ_iff`,
  `Papers.«arxiv-2302.12435».isForwardInvariantOn_safeSet_of_linear_cbf`.
- `Papers.«arxiv-2302.12435».bClf`, `Papers.«arxiv-2302.12435».bCbf`,
  `Papers.«arxiv-2302.12435».baselineQPMat`, `Papers.«arxiv-2302.12435».baselineQPRhs`,
  `Papers.«arxiv-2302.12435».isQPFeasible_baselineQP_iff`,
  `Papers.«arxiv-2302.12435».existsUnique_isQPPrimalOpt_baselineQP`,
  `Papers.«arxiv-2302.12435».clf_ineq_of_baselineQP_delta_nonpos`.

## Source correspondence

- Source preprint: `arXiv:2302.12435v1` (`arxiv.tex`,
  `\label{sec:pre}`).
- `\label{eq:sys}`: `Papers.«arxiv-2302.12435».ControlAffinePlant`, `ODE.controlAffineField`.
- `\label{defi:CLF}`, `\label{eq:CLF}`: `Papers.«arxiv-2302.12435».IsPosDefOn`,
  `Papers.«arxiv-2302.12435».IsCLFOn`, `Papers.«arxiv-2302.12435».isCLFOn_univ_iff`.
- `\label{defi:CBF}`, `\label{eq:CBF}`: `Papers.«arxiv-2302.12435».safeSet`,
  `Papers.«arxiv-2302.12435».IsCBFOn`, `Papers.«arxiv-2302.12435».isCBFOn_univ_iff`,
  `Papers.«arxiv-2302.12435».isForwardInvariantOn_safeSet_of_linear_cbf`.
- `\label{eq:CLF-CBF-QP}`, `\label{eq:b}`, `\label{eq:CLBF_constraints_L}`,
  `\label{eq:CLBF_constraints_S}`: `Papers.«arxiv-2302.12435».bClf`,
  `Papers.«arxiv-2302.12435».bCbf`, `Papers.«arxiv-2302.12435».baselineQPMat`,
  `Papers.«arxiv-2302.12435».baselineQPRhs`,
  `Papers.«arxiv-2302.12435».isQPFeasible_baselineQP_iff`,
  `Papers.«arxiv-2302.12435».existsUnique_isQPPrimalOpt_baselineQP`,
  `Papers.«arxiv-2302.12435».clf_ineq_of_baselineQP_delta_nonpos`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12435

open Filter Metric Set
open scoped BigOperators Matrix NNReal Topology

/-! ## 1. Lie Derivatives and Control-Affine Dynamics -/

section LieDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar Lie derivative $L_f V(x) = \mathrm{D}V(x)[f(x)]$ of `V` along `f` at `x`. -/
noncomputable abbrev lieDeriv (f : E → E) (V : E → ℝ) (x : E) : ℝ :=
  Dynamics.lieDeriv f V x

theorem lieDeriv_def (f : E → E) (V : E → ℝ) (x : E) :
    lieDeriv f V x = fderiv ℝ V x (f x) := rfl

theorem lieDeriv_apply (f : E → E) (V : E → ℝ) (x : E) :
    lieDeriv f V x = fderiv ℝ V x (f x) := rfl

/-- Control-input Lie derivative row vector $L_g V(x) \in \mathbb{R}^m$ whose `j`-th entry is
$\mathrm{D}V(x)[g_j(x)]$. -/
noncomputable def lieDerivVec {m : ℕ} (g : Fin m → E → E) (V : E → ℝ) (x : E) : Fin m → ℝ :=
  fun j ↦ fderiv ℝ V x (g j x)

theorem lieDerivVec_def {m : ℕ} (g : Fin m → E → E) (V : E → ℝ) (x : E) :
    lieDerivVec g V x = fun j ↦ fderiv ℝ V x (g j x) := rfl

@[simp, grind =]
theorem lieDerivVec_apply {m : ℕ} (g : Fin m → E → E) (V : E → ℝ) (x : E) (j : Fin m) :
    lieDerivVec g V x j = fderiv ℝ V x (g j x) := rfl

/-- Linearity identity $L_f V(x) + L_g V(x) \cdot u = \mathrm{D}V(x)[f(x) + \sum_j u_j g_j(x)]$
for the control-affine vector field `ODE.controlAffineField`. -/
theorem lieDeriv_add_lieDerivVec_dotProduct {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V : E → ℝ) (u : Fin m → ℝ) (x : E) :
    lieDeriv f V x + lieDerivVec g V x ⬝ᵥ u =
      fderiv ℝ V x (ODE.controlAffineField f g u x) := by
  rw [lieDeriv_apply, ODE.controlAffineField_apply, map_add, map_sum, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lieDerivVec_apply, map_smul, smul_eq_mul, mul_comm]

/-- Extracts the `m` column vector fields of a matrix-valued control gain
$G : \mathbb{R}^n \to \mathbb{R}^{n \times m}$ on `EuclideanSpace ℝ (Fin n)`. -/
def matrixCols {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun j x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ G x i j)

theorem matrixCols_def {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    matrixCols G = fun j x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ G x i j) := rfl

@[simp, grind =]
theorem matrixCols_apply {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixCols G j x i = G x i j := rfl

end LieDerivatives

/-! ## 2. Control-Affine Plant and Safe Set -/

section PlantAndSafeSet

/-- Control-affine dynamics $\dot{x} = f(x) + g(x) u$ on a bounded domain
$\mathcal{D} \subset \mathbb{R}^n$ with Lipschitz drift $f$ and control fields $g$. -/
@[ext]
structure ControlAffinePlant (n m : ℕ) where
  /-- Drift vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Control input vector fields $g_j : \mathbb{R}^n \to \mathbb{R}^n$ (`j : Fin m`). -/
  g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Operating state domain $\mathcal{D} \subset \mathbb{R}^n$. -/
  domain : Set (EuclideanSpace ℝ (Fin n))
  /-- Boundedness of the operating domain $\mathcal{D}$. -/
  bounded_domain : Bornology.IsBounded domain
  /-- Lipschitz continuity of the drift $f$ on $\mathcal{D}$. -/
  lipschitz_f : ∃ Lf : ℝ≥0, LipschitzOnWith Lf f domain
  /-- Lipschitz continuity of each control column $g_j$ on $\mathcal{D}$. -/
  lipschitz_g : ∀ j : Fin m, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) domain

/-- Safe set $\mathcal{C} = \{x \in \mathcal{D} \mid h(x) \ge 0\}$ defined as the nonnegative
superlevel set of `h` inside `D`. -/
def safeSet {E : Type*} (h : E → ℝ) (D : Set E) : Set E :=
  {x ∈ D | 0 ≤ h x}

theorem safeSet_def {E : Type*} (h : E → ℝ) (D : Set E) :
    safeSet h D = {x ∈ D | 0 ≤ h x} := rfl

@[simp, grind =]
theorem mem_safeSet_iff {E : Type*} {h : E → ℝ} {D : Set E} {x : E} :
    x ∈ safeSet h D ↔ x ∈ D ∧ 0 ≤ h x := Iff.rfl

/-- Every point of `Papers.«arxiv-2302.12435».safeSet h D` belongs to `D`. -/
theorem safeSet_subset_domain {E : Type*} (h : E → ℝ) (D : Set E) :
    safeSet h D ⊆ D := fun _ hx ↦ hx.1

/-- Equivalence between the superlevel safe set `Papers.«arxiv-2302.12435».safeSet h D` and the
intersection of `D` with `ODE.barrierSafeSet` for `-h`. -/
theorem safeSet_eq_inter_barrierSafeSet {E : Type*} (h : E → ℝ) (D : Set E) :
    safeSet h D =
      D ∩ ODE.barrierSafeSet (fun _ : Unit ↦ fun x ↦ -h x) (fun _ : Empty ↦ fun _ ↦ 0) := by
  ext x
  simp [ODE.mem_barrierSafeSet_iff]

end PlantAndSafeSet

/-! ## 3. Control Lyapunov Functions and Control Barrier Functions -/

section PosDef

variable {E : Type*} [Zero E]

/-- Positive definiteness of a scalar function `V : E → ℝ` on a domain `D` containing `0`:
`V 0 = 0`, `0 ≤ V x` on `D`, and `V x = 0 → x = 0` for `x ∈ D`. -/
def IsPosDefOn (V : E → ℝ) (D : Set E) : Prop :=
  (0 : E) ∈ D ∧ V 0 = 0 ∧ ∀ x ∈ D, 0 ≤ V x ∧ (V x = 0 → x = 0)

theorem isPosDefOn_def (V : E → ℝ) (D : Set E) :
    IsPosDefOn V D =
      ((0 : E) ∈ D ∧ V 0 = 0 ∧ ∀ x ∈ D, 0 ≤ V x ∧ (V x = 0 → x = 0)) := rfl

@[simp, grind =]
theorem isPosDefOn_iff {V : E → ℝ} {D : Set E} :
    IsPosDefOn V D ↔
      (0 : E) ∈ D ∧ V 0 = 0 ∧ ∀ x ∈ D, 0 ≤ V x ∧ (V x = 0 → x = 0) := Iff.rfl

/-- Strict positivity of a positive-definite function at nonzero points of `D`. -/
theorem IsPosDefOn.pos_of_ne_zero {V : E → ℝ} {D : Set E} (hV : IsPosDefOn V D)
    {x : E} (hx : x ∈ D) (hne : x ≠ 0) : 0 < V x :=
  lt_of_le_of_ne (hV.2.2 x hx).1 fun h0 ↦ hne ((hV.2.2 x hx).2 h0.symm)

end PosDef

section CLFAndCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Control Lyapunov Function (CLF) predicate on `D` with input constraint set `U` and class
$\mathcal{K}$ decay rate `γ`: `V` is positive definite and differentiable on `D`, `γ` is class
$\mathcal{K}$, and $\inf_{u \in U} (L_f V(x) + L_g V(x) u) \le -\gamma(V(x))$ in `EReal` for
every `x ∈ D`. -/
def IsCLFOn {m : ℕ} (f : E → E) (g : Fin m → E → E) (D : Set E)
    (U : Set (Fin m → ℝ)) (V : E → ℝ) (γ : ℝ → ℝ) : Prop :=
  IsPosDefOn V D ∧ (∀ x ∈ D, DifferentiableAt ℝ V x) ∧ ODE.IsClassK γ ∧
    ∀ x ∈ D,
      sInf ((fun u ↦ ((lieDeriv f V x + lieDerivVec g V x ⬝ᵥ u : ℝ) : EReal)) '' U) ≤
        ((-γ (V x) : ℝ) : EReal)

theorem isCLFOn_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (D : Set E)
    (U : Set (Fin m → ℝ)) (V : E → ℝ) (γ : ℝ → ℝ) :
    IsCLFOn f g D U V γ =
      (IsPosDefOn V D ∧ (∀ x ∈ D, DifferentiableAt ℝ V x) ∧ ODE.IsClassK γ ∧
        ∀ x ∈ D,
          sInf ((fun u ↦ ((lieDeriv f V x + lieDerivVec g V x ⬝ᵥ u : ℝ) : EReal)) '' U) ≤
            ((-γ (V x) : ℝ) : EReal)) := rfl

@[simp, grind =]
theorem isCLFOn_iff {m : ℕ} {f : E → E} {g : Fin m → E → E} {D : Set E}
    {U : Set (Fin m → ℝ)} {V : E → ℝ} {γ : ℝ → ℝ} :
    IsCLFOn f g D U V γ ↔
      IsPosDefOn V D ∧ (∀ x ∈ D, DifferentiableAt ℝ V x) ∧ ODE.IsClassK γ ∧
        ∀ x ∈ D,
          sInf ((fun u ↦ ((lieDeriv f V x + lieDerivVec g V x ⬝ᵥ u : ℝ) : EReal)) '' U) ≤
            ((-γ (V x) : ℝ) : EReal) := Iff.rfl

/-- Unconstrained-input (`U = Set.univ`) characterization of `Papers.«arxiv-2302.12435».IsCLFOn`:
the `EReal` infimum condition holds at `x` if and only if
`L_g V(x) = 0 → L_f V(x) ≤ -γ(V(x))`. -/
theorem isCLFOn_univ_iff {m : ℕ} {f : E → E} {g : Fin m → E → E} {D : Set E}
    {V : E → ℝ} {γ : ℝ → ℝ} :
    IsCLFOn f g D Set.univ V γ ↔
      IsPosDefOn V D ∧ (∀ x ∈ D, DifferentiableAt ℝ V x) ∧ ODE.IsClassK γ ∧
        ∀ x ∈ D, lieDerivVec g V x = 0 → lieDeriv f V x ≤ -γ (V x) := by
  rw [isCLFOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  by_cases hg : lieDerivVec g V x = 0
  · have himg :
        (fun u ↦ ((lieDeriv f V x + lieDerivVec g V x ⬝ᵥ u : ℝ) : EReal)) '' Set.univ =
          {((lieDeriv f V x : ℝ) : EReal)} := by
      ext y
      simp [hg]
    rw [himg, sInf_singleton, EReal.coe_le_coe_iff]
    exact ⟨fun h _ ↦ h, fun h ↦ h hg⟩
  · have hne : ∃ j : Fin m, lieDerivVec g V x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (funext hall)
    obtain ⟨j, hj⟩ := hne
    refine iff_of_true (sInf_le_iff.mpr fun b hb ↦ ?_) fun h0 ↦ (hg h0).elim
    cases b using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      let u : Fin m → ℝ := ((r - 1 - lieDeriv f V x) / lieDerivVec g V x j) • Pi.single j 1
      have hdot : lieDerivVec g V x ⬝ᵥ u = r - 1 - lieDeriv f V x := by
        simp only [u, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        exact div_mul_cancel₀ _ hj
      have hle := hb ⟨u, Set.mem_univ u, rfl⟩
      dsimp only at hle
      rw [hdot, add_sub_cancel, EReal.coe_le_coe_iff] at hle
      linarith
    | top =>
      have hle := hb ⟨0, Set.mem_univ 0, rfl⟩
      simp at hle

/-- Control Barrier Function (CBF) predicate on `D` with input constraint set `U` and class
$\mathcal{K}_\infty$ extended gain `α`: `h` is differentiable on `D`, `α` is class
$\mathcal{K}_\infty$, and $\sup_{u \in U} (L_f h(x) + L_g h(x) u) \ge -\alpha(h(x))$ in `EReal`
for every `x ∈ D`. -/
def IsCBFOn {m : ℕ} (f : E → E) (g : Fin m → E → E) (D : Set E)
    (U : Set (Fin m → ℝ)) (h : E → ℝ) (α : ℝ → ℝ) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ ODE.IsClassKInf α ∧
    ∀ x ∈ D,
      ((-α (h x) : ℝ) : EReal) ≤
        sSup ((fun u ↦ ((lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u : ℝ) : EReal)) '' U)

theorem isCBFOn_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (D : Set E)
    (U : Set (Fin m → ℝ)) (h : E → ℝ) (α : ℝ → ℝ) :
    IsCBFOn f g D U h α =
      ((∀ x ∈ D, DifferentiableAt ℝ h x) ∧ ODE.IsClassKInf α ∧
        ∀ x ∈ D,
          ((-α (h x) : ℝ) : EReal) ≤
            sSup ((fun u ↦ ((lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u : ℝ) : EReal)) '' U)) :=
  rfl

@[simp, grind =]
theorem isCBFOn_iff {m : ℕ} {f : E → E} {g : Fin m → E → E} {D : Set E}
    {U : Set (Fin m → ℝ)} {h : E → ℝ} {α : ℝ → ℝ} :
    IsCBFOn f g D U h α ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ ODE.IsClassKInf α ∧
        ∀ x ∈ D,
          ((-α (h x) : ℝ) : EReal) ≤
            sSup ((fun u ↦ ((lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u : ℝ) : EReal)) '' U) :=
  Iff.rfl

/-- Unconstrained-input (`U = Set.univ`) characterization of `Papers.«arxiv-2302.12435».IsCBFOn`:
the `EReal` supremum condition holds at `x` if and only if
`L_g h(x) = 0 → -α(h(x)) ≤ L_f h(x)`. -/
theorem isCBFOn_univ_iff {m : ℕ} {f : E → E} {g : Fin m → E → E} {D : Set E}
    {h : E → ℝ} {α : ℝ → ℝ} :
    IsCBFOn f g D Set.univ h α ↔
      (∀ x ∈ D, DifferentiableAt ℝ h x) ∧ ODE.IsClassKInf α ∧
        ∀ x ∈ D, lieDerivVec g h x = 0 → -α (h x) ≤ lieDeriv f h x := by
  rw [isCBFOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  by_cases hg : lieDerivVec g h x = 0
  · have himg :
        (fun u ↦ ((lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u : ℝ) : EReal)) '' Set.univ =
          {((lieDeriv f h x : ℝ) : EReal)} := by
      ext y
      simp [hg]
    rw [himg, sSup_singleton, EReal.coe_le_coe_iff]
    exact ⟨fun h0 _ ↦ h0, fun h0 ↦ h0 hg⟩
  · have hne : ∃ j : Fin m, lieDerivVec g h x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (funext hall)
    obtain ⟨j, hj⟩ := hne
    refine iff_of_true (le_sSup_iff.mpr fun b hb ↦ ?_) fun h0 ↦ (hg h0).elim
    cases b using EReal.rec with
    | top => exact le_top
    | coe r =>
      let u : Fin m → ℝ := ((r + 1 - lieDeriv f h x) / lieDerivVec g h x j) • Pi.single j 1
      have hdot : lieDerivVec g h x ⬝ᵥ u = r + 1 - lieDeriv f h x := by
        simp only [u, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        exact div_mul_cancel₀ _ hj
      have hle := hb ⟨u, Set.mem_univ u, rfl⟩
      dsimp only at hle
      rw [hdot, add_sub_cancel, EReal.coe_le_coe_iff] at hle
      linarith
    | bot =>
      have hle := hb ⟨0, Set.mem_univ 0, rfl⟩
      simp at hle

/-- Forward invariance of the safe set `Papers.«arxiv-2302.12435».safeSet h D` for linear extended
class $\mathcal{K}_\infty$ rate `r ↦ c * r` whenever a feedback controller `k` remains in `D` and
satisfies `L_f h(x) + L_g h(x) k(x) ≥ -c * h(x)` along the closed-loop trajectory. -/
theorem isForwardInvariantOn_safeSet_of_linear_cbf {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (D : Set E) (h : E → ℝ) {c : ℝ}
    (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x) (k : E → Fin m → ℝ)
    (hk : ∀ x ∈ D, -c * h x ≤ lieDeriv f h x + lieDerivVec g h x ⬝ᵥ k x) :
    ODE.IsForwardInvariantOn (fun x ↦ ODE.controlAffineField f g (k x) x) D (safeSet h D) := by
  intro x₀ hx₀ x hx t ht
  refine ⟨hx.mem_domain ht, ?_⟩
  have hinv := ODE.isForwardInvariantOn_barrierSafeSet_of_fderiv
    (v := fun z ↦ ODE.controlAffineField f g (k z) z) (X := D)
    (g := fun _ : Unit ↦ fun z ↦ -h z) (h := fun _ : Empty ↦ fun _ ↦ 0) (α := c)
    (fun z hz _ ↦ (hh_diff z hz).neg) (fun _ _ j ↦ Empty.elim j)
    (fun z hz _ ↦ by
      change (fderiv ℝ (-h) z) (ODE.controlAffineField f g (k z) z) ≤ -c * -h z
      rw [fderiv_neg, neg_apply]
      linarith [hk z hz, lieDeriv_add_lieDerivVec_dotProduct f g h (k z) z])
    (fun _ _ j ↦ Empty.elim j)
  have hx₀' : x₀ ∈ ODE.barrierSafeSet (fun _ : Unit ↦ fun z ↦ -h z)
      (fun _ : Empty ↦ fun _ ↦ 0) :=
    ⟨fun _ ↦ neg_nonpos.mpr hx₀.2, fun j ↦ Empty.elim j⟩
  have hxt := hinv x₀ hx₀' x hx t ht
  exact neg_nonpos.mp (hxt.1 ())

end CLFAndCBF

/-! ## 4. Baseline CLF-CBF Quadratic Program -/

section BaselineQP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- CLF right-hand side $b_{\mathrm{clf}}(x) = -L_f V(x) - \gamma(V(x))$. -/
noncomputable def bClf (f : E → E) (V : E → ℝ) (γ : ℝ → ℝ) (x : E) : ℝ :=
  -lieDeriv f V x - γ (V x)

theorem bClf_def (f : E → E) (V : E → ℝ) (γ : ℝ → ℝ) (x : E) :
    bClf f V γ x = -lieDeriv f V x - γ (V x) := rfl

@[simp, grind =]
theorem bClf_apply (f : E → E) (V : E → ℝ) (γ : ℝ → ℝ) (x : E) :
    bClf f V γ x = -lieDeriv f V x - γ (V x) := rfl

/-- CBF right-hand side $b_{\mathrm{cbf}}(x) = L_f h(x) + \alpha(h(x))$. -/
noncomputable def bCbf (f : E → E) (h : E → ℝ) (α : ℝ → ℝ) (x : E) : ℝ :=
  lieDeriv f h x + α (h x)

theorem bCbf_def (f : E → E) (h : E → ℝ) (α : ℝ → ℝ) (x : E) :
    bCbf f h α x = lieDeriv f h x + α (h x) := rfl

@[simp, grind =]
theorem bCbf_apply (f : E → E) (h : E → ℝ) (α : ℝ → ℝ) (x : E) :
    bCbf f h α x = lieDeriv f h x + α (h x) := rfl

/-- Inequality constraint matrix for the baseline CLF-CBF QP in decision variable
$\mathbf{v} = [u, \delta]^\top \in \mathbb{R}^{m + 1}$ (`Fin m ⊕ Unit`). -/
noncomputable def baselineQPMat {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    Matrix (Fin 2) (Fin m ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | ⟨0, _⟩, .inl j => lieDerivVec g V x j
    | ⟨0, _⟩, .inr () => -1
    | ⟨1, _⟩, .inl j => -lieDerivVec g h x j
    | ⟨1, _⟩, .inr () => 0

theorem baselineQPMat_def {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    baselineQPMat g V h x = Matrix.of fun row col ↦
      match row, col with
      | ⟨0, _⟩, .inl j => lieDerivVec g V x j
      | ⟨0, _⟩, .inr () => -1
      | ⟨1, _⟩, .inl j => -lieDerivVec g h x j
      | ⟨1, _⟩, .inr () => 0 := rfl

/-- Inequality constraint right-hand side $[b_{\mathrm{clf}}(x),\, b_{\mathrm{cbf}}(x)]^\top$ for
the baseline CLF-CBF QP. -/
noncomputable def baselineQPRhs (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (x : E) : Fin 2 → ℝ :=
  ![bClf f V γ x, bCbf f h α x]

theorem baselineQPRhs_def (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (x : E) :
    baselineQPRhs f V h γ α x = ![bClf f V γ x, bCbf f h α x] := rfl

@[grind =]
theorem isQPFeasible_baselineQP_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (x : E) (v : Fin m ⊕ Unit → ℝ) :
    Optimization.IsQPFeasible (baselineQPMat g V h x) (baselineQPRhs f V h γ α x) v ↔
      lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) - v (Sum.inr ()) ≤ bClf f V γ x ∧
        -(lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl)) ≤ bCbf f h α x := by
  rw [Optimization.isQPFeasible_iff, Fin.forall_fin_two]
  simp only [baselineQPMat, baselineQPRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib, one_mul, zero_mul, add_zero,
    Function.comp_apply, ← sub_eq_add_neg]

/-- Feasibility of the baseline CLF-CBF QP at `x` holds if and only if the CBF inequality admits at
least one control input `u : Fin m → ℝ`. -/
theorem exists_isQPFeasible_baselineQP_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (x : E) :
    (∃ v, Optimization.IsQPFeasible (baselineQPMat g V h x) (baselineQPRhs f V h γ α x) v) ↔
      ∃ u : Fin m → ℝ, -α (h x) ≤ lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u := by
  constructor
  · rintro ⟨v, hv⟩
    rw [isQPFeasible_baselineQP_iff] at hv
    refine ⟨v ∘ Sum.inl, ?_⟩
    rw [bCbf_apply] at hv
    linarith [hv.2]
  · rintro ⟨u, hu⟩
    refine ⟨Sum.elim u fun _ ↦ lieDerivVec g V x ⬝ᵥ u - bClf f V γ x, ?_⟩
    rw [isQPFeasible_baselineQP_iff]
    refine ⟨?_, ?_⟩
    · simp only [Sum.elim_comp_inl, Sum.elim_inr]
      linarith
    · simp only [Sum.elim_comp_inl, bCbf_apply]
      linarith

/-- Existence and uniqueness of the primal optimal solution of the baseline CLF-CBF QP when the
weight matrix `Q` is positive definite and the CBF constraint is feasible at `x`. -/
theorem existsUnique_isQPPrimalOpt_baselineQP {m : ℕ}
    (Q : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ) (c : Fin m ⊕ Unit → ℝ)
    (f : E → E) (g : Fin m → E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (x : E)
    (hQ : Q.PosDef)
    (hcbf : ∃ u : Fin m → ℝ, -α (h x) ≤ lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u) :
    ∃! v, Optimization.IsQPPrimalOpt Q c (baselineQPMat g V h x) (baselineQPRhs f V h γ α x) v := by
  obtain ⟨v₀, hv₀⟩ := (exists_isQPFeasible_baselineQP_iff f g V h γ α x).mpr hcbf
  exact Optimization.existsUnique_isQPPrimalOpt_of_posDef hQ c
    (baselineQPMat g V h x) (baselineQPRhs f V h γ α x) ⟨v₀, hv₀⟩

/-- Any feasible (in particular primal optimal) solution of the baseline CLF-CBF QP with
nonpositive relaxation variable `δ ≤ 0` satisfies the strict CLF decay inequality. -/
theorem clf_ineq_of_baselineQP_delta_nonpos {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (x : E) {v : Fin m ⊕ Unit → ℝ}
    (hv : Optimization.IsQPFeasible (baselineQPMat g V h x) (baselineQPRhs f V h γ α x) v)
    (hδ : v (Sum.inr ()) ≤ 0) :
    lieDeriv f V x + lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) ≤ -γ (V x) := by
  rw [isQPFeasible_baselineQP_iff] at hv
  rw [bClf_apply] at hv
  linarith [hv.1]

end BaselineQP

end Papers.arxiv_2302_12435

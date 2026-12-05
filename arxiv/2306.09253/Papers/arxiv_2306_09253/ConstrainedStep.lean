module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Discrete-Time Linearly Constrained Steps and Active Multipliers

This module formalizes the linear inequality constraints, active constraint sets (Definition 1),
constrained transitions, KKT projection equivalence, and
admissible Lagrange multipliers (Definition 2) from Section 2
of Lohmiller, Gassert, and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2306_09253.linearConstraintVal`, `IsFeasibleState`, `feasibleSet`,
  `isClosed_feasibleSet`, `convex_feasibleSet`, and `activeConstraints` (Definition 1).
- `Papers.arxiv_2306_09253.IsConstrainedStep`, `isConstrainedStep_inner_sub_nonneg`,
  `isConstrainedStep_eq_convexProj_variational`, `norm_sub_le_of_isConstrainedStep`,
  `isConstrainedStep_norm_sub_le`, `isConstrainedStep_unique_of_same_input`, and
  `exists_isConstrainedStep`.
- `Papers.arxiv_2306_09253.projectionNLP` and `isConstrainedStep_to_isKKTPoint`.
- `Papers.arxiv_2306_09253.IsAdmissibleMultiplier` (Definition 2), single-constraint and
  orthogonal-normal bridges, `def1_def2_inconsistent_nonorthogonal` showing that Definitions 1
  and 2 are jointly inconsistent for non-orthogonal active normals even when a unique constrained
  projection step exists, and `def1_def2_contraction_fails_nonorthogonal` showing that choosing
  LP-optimal multipliers (`IsAdmissibleMultiplier`) under non-orthogonal normals can violate
  Theorem 1's contraction rate even for globally contractive affine dynamics.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace

section Constraints

variable {ι κ : Type*}

/-- Linear inequality constraint functional $g_l({\bf x}, i) = \langle {\bf g}_l(i), {\bf x} \rangle
+ h_l(i)$ at discrete time index `i` and constraint index `l`. -/
noncomputable def linearConstraintVal [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x : EuclideanSpace ℝ ι) (l : κ) : ℝ :=
  ⟪g i l, x⟫ + h i l

@[simp]
theorem linearConstraintVal_apply [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι) (l : κ) :
    linearConstraintVal g h i x l = ⟪g i l, x⟫ + h i l := by
  rw [linearConstraintVal]

/-- A state `x` is feasible at time index `i` when $g_l({\bf x}, i) \le 0$ for all `l`. -/
def IsFeasibleState [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ l : κ, linearConstraintVal g h i x l ≤ 0

@[simp]
theorem isFeasibleState_iff [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι) :
    IsFeasibleState g h i x ↔ ∀ l : κ, ⟪g i l, x⟫ + h i l ≤ 0 :=
  Iff.rfl

/-- The polyhedral feasible set at time `i`. -/
def feasibleSet [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {x | IsFeasibleState g h i x}

@[simp]
theorem mem_feasibleSet_iff [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) {x : EuclideanSpace ℝ ι} :
    x ∈ feasibleSet g h i ↔ IsFeasibleState g h i x :=
  Iff.rfl

/-- The feasible set at time `i` is closed. -/
theorem isClosed_feasibleSet [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) : IsClosed (feasibleSet g h i) := by
  have hEq : feasibleSet g h i =
      ⋂ l : κ, (fun x : EuclideanSpace ℝ ι ↦ ⟪g i l, x⟫ + h i l) ⁻¹' Set.Iic 0 := by
    ext x; simp
  rw [hEq]
  exact isClosed_iInter fun l ↦
    isClosed_Iic.preimage ((continuous_const.inner continuous_id).add continuous_const)

/-- The feasible set at time `i` is convex. -/
theorem convex_feasibleSet [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) : Convex ℝ (feasibleSet g h i) := by
  intro x hx y hy a b ha hb hab l
  simp only [mem_feasibleSet_iff, isFeasibleState_iff] at hx hy ⊢
  calc
    ⟪g i l, a • x + b • y⟫ + h i l
        = a * (⟪g i l, x⟫ + h i l) + b * (⟪g i l, y⟫ + h i l) := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          linear_combination -h i l * hab
    _ ≤ a * 0 + b * 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx l) ha) (mul_le_mul_of_nonneg_left (hy l) hb)
    _ = 0 := by ring

/-- For finite constraint sets `κ`, `feasibleSet g h i` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_feasibleSet [Fintype ι] [Finite κ]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ) (i : ℕ) :
    TauCeti.IsConvexPolyhedron (feasibleSet g h i) := by
  have hEq : feasibleSet g h i =
      {x : EuclideanSpace ℝ ι | ∀ l : κ,
        ((innerSL ℝ (g i l)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ (EuclideanSpace ℝ ι) (h i l)) x ≤ 0} := by
    ext x
    simp
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- Active constraint set $\mathcal{A}({\bf x}, i) \subseteq \kappa$ consisting of indices `l`
where $g_l({\bf x}, i) = 0$. -/
noncomputable def activeConstraints [Fintype ι] [Fintype κ]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x : EuclideanSpace ℝ ι) : Finset κ :=
  Finset.univ.filter fun l ↦ linearConstraintVal g h i x l = 0

@[simp]
theorem mem_activeConstraints_iff [Fintype ι] [Fintype κ] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι) (l : κ) :
    l ∈ activeConstraints g h i x ↔ linearConstraintVal g h i x l = 0 := by
  simp only [activeConstraints, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Constrained transition ${\bf x}^{i+1} = {\bf f}({\bf x}^i, i) + \sum_{l \in \mathcal{A}}
\lambda_l {\bf g}_l(i+1)$ with feasibility, active-set equality, and $\lambda_l \le 0$. -/
def IsConstrainedStep [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x xNext : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) : Prop :=
  xNext = f x i + ∑ l ∈ A, lam l • g (i + 1) l ∧
  IsFeasibleState g h (i + 1) xNext ∧
  (∀ l ∈ A, l ∈ activeConstraints g h (i + 1) xNext) ∧
  (∀ l ∈ A, lam l ≤ 0) ∧
  (∀ l ∉ A, lam l = 0)

@[simp]
theorem isConstrainedStep_iff [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x xNext : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) :
    IsConstrainedStep f g h i x xNext A lam ↔
      xNext = f x i + ∑ l ∈ A, lam l • g (i + 1) l ∧
      IsFeasibleState g h (i + 1) xNext ∧
      (∀ l ∈ A, l ∈ activeConstraints g h (i + 1) xNext) ∧
      (∀ l ∈ A, lam l ≤ 0) ∧
      (∀ l ∉ A, lam l = 0) :=
  Iff.rfl

/-- Admissible Lagrange multipliers $\lambda_l \le 0$ for $l \in \mathcal{A}$ solving the linear
program maximizing $\sum_{l \in \mathcal{A}} \lambda_l$ subject to feasibility of
${\bf f}({\bf x}^i, i) + \sum_{l \in \mathcal{A}} \lambda_l {\bf g}_l(i+1)$ and
$\lambda_l \le 0$. -/
def IsAdmissibleMultiplier [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) : Prop :=
  (∀ l ∈ A, lam l ≤ 0) ∧
  (∀ l ∉ A, lam l = 0) ∧
  IsFeasibleState g h (i + 1) (f x i + ∑ l ∈ A, lam l • g (i + 1) l) ∧
  ∀ mu : κ → ℝ,
    (∀ l ∈ A, mu l ≤ 0) →
    (∀ l ∉ A, mu l = 0) →
    IsFeasibleState g h (i + 1) (f x i + ∑ l ∈ A, mu l • g (i + 1) l) →
    ∑ l ∈ A, mu l ≤ ∑ l ∈ A, lam l

@[simp]
theorem isAdmissibleMultiplier_iff [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x : EuclideanSpace ℝ ι) (A : Finset κ) (lam : κ → ℝ) :
    IsAdmissibleMultiplier f g h i x A lam ↔
      (∀ l ∈ A, lam l ≤ 0) ∧
      (∀ l ∉ A, lam l = 0) ∧
      IsFeasibleState g h (i + 1) (f x i + ∑ l ∈ A, lam l • g (i + 1) l) ∧
      ∀ mu : κ → ℝ,
        (∀ l ∈ A, mu l ≤ 0) →
        (∀ l ∉ A, mu l = 0) →
        IsFeasibleState g h (i + 1) (f x i + ∑ l ∈ A, mu l • g (i + 1) l) →
        ∑ l ∈ A, mu l ≤ ∑ l ∈ A, lam l :=
  Iff.rfl

section ConstraintTheorems

variable {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
  {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}

/-- Variational inequality of any constrained step: for every feasible state `z` at `i + 1`,
$\langle {\bf x}^{i+1} - {\bf f}({\bf x}^i, i), {\bf z} - {\bf x}^{i+1} \rangle \ge 0$. -/
theorem isConstrainedStep_inner_sub_nonneg [Fintype ι] [Fintype κ]
    {i : ℕ} {x xNext z : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    (hstep : IsConstrainedStep f g h i x xNext A lam) (hz : IsFeasibleState g h (i + 1) z) :
    0 ≤ ⟪xNext - f x i, z - xNext⟫ := by
  rcases hstep with ⟨hxNext, _, hact, hlam, _⟩
  have hdiff : xNext - f x i = ∑ l ∈ A, lam l • g (i + 1) l :=
    sub_eq_of_eq_add (hxNext.trans (add_comm _ _))
  rw [hdiff, sum_inner]
  refine Finset.sum_nonneg fun l hl ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real]
  have hact_l : ⟪g (i + 1) l, xNext⟫ + h (i + 1) l = 0 := by
    simpa [mem_activeConstraints_iff] using hact l hl
  have hz_l : ⟪g (i + 1) l, z⟫ + h (i + 1) l ≤ 0 := hz l
  have hinner : ⟪g (i + 1) l, z - xNext⟫ ≤ 0 := by rw [inner_sub_right]; linarith
  exact mul_nonneg_of_nonpos_of_nonpos (hlam l hl) hinner

/-- Convex projection variational characterization: `xNext` is a closest point in
`feasibleSet g h (i + 1)` to `f x i`. -/
theorem isConstrainedStep_eq_convexProj_variational [Fintype ι] [Fintype κ]
    {i : ℕ} {x xNext : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    (hstep : IsConstrainedStep f g h i x xNext A lam) :
    ‖f x i - xNext‖ = ⨅ w : feasibleSet g h (i + 1), ‖f x i - w‖ := by
  refine (norm_eq_iInf_iff_real_inner_le_zero (convex_feasibleSet g h (i + 1)) hstep.2.1).mpr ?_
  intro z hz
  have hvi := isConstrainedStep_inner_sub_nonneg hstep hz
  rw [← neg_sub xNext (f x i), inner_neg_left]
  linarith

/-- Any constrained step `xNext` minimizes Euclidean distance to `f x i` over all feasible
states at time `i + 1`. -/
theorem norm_sub_le_of_isConstrainedStep [Fintype ι] [Fintype κ]
    {i : ℕ} {x xNext z : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    (hstep : IsConstrainedStep f g h i x xNext A lam) (hz : IsFeasibleState g h (i + 1) z) :
    ‖f x i - xNext‖ ≤ ‖f x i - z‖ := by
  have hvi := isConstrainedStep_inner_sub_nonneg hstep hz
  have hsq : ‖f x i - z‖ ^ 2 =
      ‖f x i - xNext‖ ^ 2 + ‖xNext - z‖ ^ 2 + 2 * ⟪xNext - f x i, z - xNext⟫ := by
    have hvec : f x i - z = (f x i - xNext) + (xNext - z) := by abel
    rw [hvec, norm_add_sq_real, ← neg_sub xNext (f x i), ← neg_sub z xNext,
      inner_neg_left, inner_neg_right, neg_neg]
    ring
  have hle : ‖f x i - xNext‖ ^ 2 ≤ ‖f x i - z‖ ^ 2 := by nlinarith [sq_nonneg ‖xNext - z‖]
  nlinarith [norm_nonneg (f x i - xNext), norm_nonneg (f x i - z)]

/-- Firm non-expansiveness of the constrained projection step across any two states `x₁, x₂`:
$\|{\bf x}_1^{i+1} - {\bf x}_2^{i+1}\| \le
\|{\bf f}({\bf x}_1^i, i) - {\bf f}({\bf x}_2^i, i)\|$. -/
theorem isConstrainedStep_norm_sub_le [Fintype ι] [Fintype κ]
    {i : ℕ} {x₁ x₂ x₁Next x₂Next : EuclideanSpace ℝ ι} {A₁ A₂ : Finset κ} {lam₁ lam₂ : κ → ℝ}
    (hstep₁ : IsConstrainedStep f g h i x₁ x₁Next A₁ lam₁)
    (hstep₂ : IsConstrainedStep f g h i x₂ x₂Next A₂ lam₂) :
    ‖x₁Next - x₂Next‖ ≤ ‖f x₁ i - f x₂ i‖ := by
  have h1 := isConstrainedStep_inner_sub_nonneg hstep₁ hstep₂.2.1
  have h2 := isConstrainedStep_inner_sub_nonneg hstep₂ hstep₁.2.1
  have hsum : 0 ≤ ⟪(x₁Next - f x₁ i) - (x₂Next - f x₂ i), x₂Next - x₁Next⟫ := by
    have h2' : 0 ≤ ⟪-(x₂Next - f x₂ i), x₂Next - x₁Next⟫ := by
      rw [inner_neg_left, ← neg_sub x₁Next x₂Next, inner_neg_right, neg_neg]; exact h2
    rw [sub_eq_add_neg, inner_add_left]; linarith
  have hsq : ‖x₁Next - x₂Next‖ ^ 2 ≤ ⟪f x₁ i - f x₂ i, x₁Next - x₂Next⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hvec : (x₁Next - f x₁ i) - (x₂Next - f x₂ i) =
        (x₁Next - x₂Next) - (f x₁ i - f x₂ i) := by abel
    rw [hvec, ← neg_sub x₁Next x₂Next, inner_neg_right, inner_sub_left] at hsum
    linarith
  by_cases hzero : ‖x₁Next - x₂Next‖ = 0
  · rw [hzero]; exact norm_nonneg _
  · have hpos : 0 < ‖x₁Next - x₂Next‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hcs := real_inner_le_norm (f x₁ i - f x₂ i) (x₁Next - x₂Next)
    nlinarith

/-- Uniqueness of the constrained next state for a fixed input state `x`. -/
theorem isConstrainedStep_unique_of_same_input [Fintype ι] [Fintype κ]
    {i : ℕ} {x x₁Next x₂Next : EuclideanSpace ℝ ι} {A₁ A₂ : Finset κ} {lam₁ lam₂ : κ → ℝ}
    (hstep₁ : IsConstrainedStep f g h i x x₁Next A₁ lam₁)
    (hstep₂ : IsConstrainedStep f g h i x x₂Next A₂ lam₂) : x₁Next = x₂Next := by
  have hle := isConstrainedStep_norm_sub_le hstep₁ hstep₂
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Existence of a constrained step whenever `feasibleSet g h (i + 1)` is nonempty, proved via
Hilbert convex projection and Farkas' lemma. -/
theorem exists_isConstrainedStep [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ)
    (i : ℕ) (x : EuclideanSpace ℝ ι) (hne : (feasibleSet g h (i + 1)).Nonempty) :
    ∃ (xNext : EuclideanSpace ℝ ι) (lam : κ → ℝ),
      IsConstrainedStep f g h i x xNext (activeConstraints g h (i + 1) xNext) lam := by
  classical
  obtain ⟨xNext, hxNext_mem, hxNext_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_feasibleSet g h (i + 1)).isComplete (convex_feasibleSet g h (i + 1)) (f x i)
  have hvi : ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h (i + 1) z → 0 ≤ ⟪xNext - f x i, z - xNext⟫ := by
    intro z hz
    have hle := (norm_eq_iInf_iff_real_inner_le_zero
      (convex_feasibleSet g h (i + 1)) hxNext_mem).mp hxNext_inf z hz
    rw [← neg_sub xNext (f x i), inner_neg_left] at hle
    linarith
  let A : Finset κ := activeConstraints g h (i + 1) xNext
  have hfarkas_hyp : ∀ d : EuclideanSpace ℝ ι,
      (∀ l : {l : κ // l ∈ A}, 0 ≤ (-(innerSL ℝ (g (i + 1) l.1))) d) →
      0 ≤ (innerSL ℝ (xNext - f x i)) d := by
    intro d hd
    have hevt : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsFeasibleState g h (i + 1) (xNext + t • d) := by
      refine Filter.eventually_all.2 fun l ↦ ?_
      by_cases hl : l ∈ A
      · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        have hact_l : ⟪g (i + 1) l, xNext⟫ + h (i + 1) l = 0 := by
          simpa [A, mem_activeConstraints_iff] using hl
        have hdl : ⟪g (i + 1) l, d⟫ ≤ 0 := by simpa using hd ⟨l, hl⟩
        rw [linearConstraintVal_apply, inner_add_right, inner_smul_right]
        nlinarith [le_of_lt ht]
      · have hlt : linearConstraintVal g h (i + 1) xNext l < 0 :=
          lt_of_le_of_ne (hxNext_mem l) (by simpa [A, mem_activeConstraints_iff] using hl)
        have hcont : Continuous fun t : ℝ ↦ linearConstraintVal g h (i + 1) (xNext + t • d) l :=
          (continuous_const.inner (continuous_const.add
            (continuous_id.smul continuous_const))).add continuous_const
        exact ((hcont.continuousAt.eventually (isOpen_Iio.mem_nhds
          (by simpa using hlt))).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
    obtain ⟨t, ht_feas, ht_pos⟩ := (hevt.and self_mem_nhdsWithin).exists
    have hsmul : 0 ≤ t * ⟪xNext - f x i, d⟫ := by simpa [inner_smul_right] using hvi _ ht_feas
    exact (mul_nonneg_iff_of_pos_left ht_pos).mp hsmul
  obtain ⟨c, hc_nonneg, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
    (fun l : {l : κ // l ∈ A} ↦ -(innerSL ℝ (g (i + 1) l.1)))
    (innerSL ℝ (xNext - f x i)) hfarkas_hyp
  let lam : κ → ℝ := fun l ↦ if hl : l ∈ A then -c ⟨l, hl⟩ else 0
  have hdiff_eq : xNext - f x i = ∑ l ∈ A, lam l • g (i + 1) l := by
    have hall_inner : ∀ v : EuclideanSpace ℝ ι,
        ⟪xNext - f x i, v⟫ = ⟪∑ l ∈ A, lam l • g (i + 1) l, v⟫ := by
      intro v
      have hcongr := DFunLike.congr_fun hcsum v
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        neg_apply, innerSL_apply_apply, smul_eq_mul] at hcongr
      rw [sum_inner, ← Finset.sum_coe_sort A, ← hcongr]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      simp [lam, l.2, mul_neg]
    have hself : ⟪(xNext - f x i) - ∑ l ∈ A, lam l • g (i + 1) l,
        (xNext - f x i) - ∑ l ∈ A, lam l • g (i + 1) l⟫ = 0 := by
      rw [inner_sub_left, hall_inner, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  refine ⟨xNext, lam, ?_, hxNext_mem, fun _ hl ↦ hl, ?_, ?_⟩
  · rw [← hdiff_eq]; abel
  · intro l hl; dsimp only [lam]; split_ifs with h
    · exact neg_nonpos.mpr (hc_nonneg ⟨l, h⟩)
    · exact absurd hl h
  · intro l hl; dsimp only [lam]; split_ifs with h
    · exact absurd h hl
    · rfl

/-- Quadratic projection nonlinear program associated with a constrained step at `(i, x)`. -/
noncomputable def projectionNLP [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ ι) Empty κ where
  obj z := (1 / 2 : ℝ) * ‖z - f x i‖ ^ 2
  eqCon := Empty.elim
  ineqCon l z := -linearConstraintVal g h (i + 1) z l

@[simp]
theorem projectionNLP_obj [Fintype ι] (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ) (i : ℕ) (x z : EuclideanSpace ℝ ι) :
    (projectionNLP f g h i x).obj z = (1 / 2 : ℝ) * ‖z - f x i‖ ^ 2 := by
  rw [projectionNLP]

@[simp]
theorem projectionNLP_ineqCon [Fintype ι] (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι)
    (l : κ) (z : EuclideanSpace ℝ ι) :
    (projectionNLP f g h i x).ineqCon l z = -linearConstraintVal g h (i + 1) z l := by
  rw [projectionNLP]

private lemma fderiv_projectionNLP_obj [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ) (i : ℕ) (x z : EuclideanSpace ℝ ι) :
    fderiv ℝ (projectionNLP f g h i x).obj z = innerSL ℝ (z - f x i) := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ‖w - f x i‖ ^ 2)
      (2 • innerSL ℝ (z - f x i)) z := by
    simpa using ((hasFDerivAt_id z).sub_const (f x i)).norm_sq
  have h2 := (h1.const_mul (1 / 2 : ℝ)).fderiv
  have hobj : (projectionNLP f g h i x).obj = fun w ↦ (1 / 2 : ℝ) * ‖w - f x i‖ ^ 2 := rfl
  rw [hobj, h2]
  ext v
  simp [two_nsmul]
  ring

private lemma fderiv_projectionNLP_ineqCon [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (g : ℕ → κ → EuclideanSpace ℝ ι) (h : ℕ → κ → ℝ) (i : ℕ) (x : EuclideanSpace ℝ ι)
    (l : κ) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ ((projectionNLP f g h i x).ineqCon l) z = -(innerSL ℝ (g (i + 1) l)) :=
  ((innerSL ℝ (g (i + 1) l)).hasFDerivAt.add_const (h (i + 1) l)).neg.fderiv

/-- KKT bridge: every `IsConstrainedStep` satisfies `Optimization.NonlinearProgram.IsKKTPoint`
for `projectionNLP` with non-negative dual multipliers `-lam`. -/
theorem isConstrainedStep_to_isKKTPoint [Fintype ι] [Fintype κ]
    {i : ℕ} {x xNext : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    (hstep : IsConstrainedStep f g h i x xNext A lam) :
    (projectionNLP f g h i x).IsKKTPoint xNext Empty.elim (-lam) := by
  classical
  rcases hstep with ⟨hxNext, hfeas, hact, hlam, hzero⟩
  refine ⟨⟨fun e ↦ e.elim, fun l ↦ by
    rw [projectionNLP_ineqCon, neg_nonneg]; exact hfeas l⟩, ?_, ?_, ?_⟩
  · intro l; by_cases hl : l ∈ A <;> simp [hl, hlam, hzero]
  · intro l; by_cases hl : l ∈ A
    · have ha := (mem_activeConstraints_iff g h (i + 1) xNext l).mp (hact l hl)
      simp only [Pi.neg_apply, projectionNLP_ineqCon, ha, neg_zero, mul_zero]
    · simp [hzero l hl]
  · rw [fderiv_projectionNLP_obj]
    simp only [Fintype.sum_empty, sub_zero, fderiv_projectionNLP_ineqCon, Pi.neg_apply,
      smul_neg, neg_smul, neg_neg]
    have hstep_sub : xNext - f x i = ∑ l ∈ A, lam l • g (i + 1) l :=
      sub_eq_of_eq_add (hxNext.trans (add_comm _ _))
    ext v
    have hsum_A : (∑ l : κ, lam l * ⟪g (i + 1) l, v⟫) = ∑ l ∈ A, lam l * ⟪g (i + 1) l, v⟫ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
      have h0 : ∑ l ∈ Finset.univ.filter (· ∉ A), lam l * ⟪g (i + 1) l, v⟫ = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by rw [hzero l (Finset.mem_filter.mp hl).2, zero_mul]
      rw [h0, add_zero]
      exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    have hin : ⟪xNext - f x i, v⟫ = ∑ l ∈ A, lam l * ⟪g (i + 1) l, v⟫ := by
      rw [hstep_sub, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    simp only [sub_apply, innerSL_apply_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply]
    rw [hsum_A, hin, sub_self]

/-- Single-constraint bridge: any `IsConstrainedStep` with singleton active set `{l₀}` and
nonzero normal ${\bf g}_{l_0}(i+1) \ne {\bf 0}$ yields `IsAdmissibleMultiplier`. -/
theorem isConstrainedStep_implies_isAdmissibleMultiplier_of_single [Fintype ι] [Fintype κ]
    {i : ℕ} {x xNext : EuclideanSpace ℝ ι} {l₀ : κ} {lam : κ → ℝ}
    (hg0 : g (i + 1) l₀ ≠ 0) (hstep : IsConstrainedStep f g h i x xNext {l₀} lam) :
    IsAdmissibleMultiplier f g h i x {l₀} lam := by
  rcases hstep with ⟨hxNext, hfeas, hact, hlam, hzero⟩
  refine ⟨hlam, hzero, by rw [← hxNext]; exact hfeas, ?_⟩
  intro mu _ _ hmu_feas
  simp only [Finset.sum_singleton] at hxNext hmu_feas ⊢
  have hact0 : ⟪g (i + 1) l₀, f x i + lam l₀ • g (i + 1) l₀⟫ + h (i + 1) l₀ = 0 := by
    simpa [hxNext, mem_activeConstraints_iff] using hact l₀ (Finset.mem_singleton_self l₀)
  have hmu0 : ⟪g (i + 1) l₀, f x i + mu l₀ • g (i + 1) l₀⟫ + h (i + 1) l₀ ≤ 0 := hmu_feas l₀
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hact0 hmu0
  have hnorm_pos : 0 < ‖g (i + 1) l₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  nlinarith

/-- Single-constraint converse bridge: when `A = {l₀}` with nonzero normal, `f x i` violates
`l₀` while satisfying all `l ≠ l₀`, any `IsAdmissibleMultiplier` yields an `IsConstrainedStep`. -/
theorem isAdmissibleMultiplier_implies_isConstrainedStep_of_single [Fintype ι] [Fintype κ]
    {i : ℕ} {x : EuclideanSpace ℝ ι} {l₀ : κ} {lam : κ → ℝ}
    (hg0 : g (i + 1) l₀ ≠ 0) (hviol : 0 < linearConstraintVal g h (i + 1) (f x i) l₀)
    (hother : ∀ l : κ, l ≠ l₀ → linearConstraintVal g h (i + 1) (f x i) l ≤ 0)
    (hadm : IsAdmissibleMultiplier f g h i x {l₀} lam) :
    IsConstrainedStep f g h i x (f x i + lam l₀ • g (i + 1) l₀) {l₀} lam := by
  classical
  rcases hadm with ⟨hlam, hzero, hfeas, hopt⟩
  simp only [Finset.sum_singleton] at hfeas hopt
  refine ⟨by simp, hfeas, ?_, hlam, hzero⟩
  intro l hl
  rcases Finset.mem_singleton.mp hl with rfl
  rw [mem_activeConstraints_iff]
  by_contra hne
  have hlt := lt_of_le_of_ne (hfeas l) hne
  have hnorm_pos : 0 < ‖g (i + 1) l‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  have hexpand : linearConstraintVal g h (i + 1) (f x i + lam l • g (i + 1) l) l =
      linearConstraintVal g h (i + 1) (f x i) l + lam l * ‖g (i + 1) l‖ ^ 2 := by
    simp [inner_add_right, inner_smul_right]; ring
  rw [hexpand] at hlt
  let tStar : ℝ := -(linearConstraintVal g h (i + 1) (f x i) l) / ‖g (i + 1) l‖ ^ 2
  have htStar_neg : tStar < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hviol) hnorm_pos
  have htStar_eq : linearConstraintVal g h (i + 1) (f x i) l + tStar * ‖g (i + 1) l‖ ^ 2 = 0 := by
    dsimp [tStar]; rw [div_mul_cancel₀ _ hnorm_pos.ne']; ring
  have hlam_lt : lam l < tStar :=
    lt_of_mul_lt_mul_right (by linarith : lam l * ‖g (i + 1) l‖ ^ 2 < tStar * ‖g (i + 1) l‖ ^ 2)
      hnorm_pos.le
  have hlam_neg : lam l < 0 := hlam_lt.trans htStar_neg
  let theta : ℝ := tStar / lam l
  have htheta_pos : 0 < theta := div_pos_of_neg_of_neg htStar_neg hlam_neg
  have htheta_lt : theta < 1 := (div_lt_one_of_neg hlam_neg).mpr hlam_lt
  let mu : κ → ℝ := fun r ↦ if r = l then tStar else 0
  have hmu_feas : IsFeasibleState g h (i + 1) (f x i + mu l • g (i + 1) l) := by
    intro r
    have hm : mu l = tStar := by simp [mu]
    rw [hm]
    by_cases hr : r = l
    · subst hr
      simp only [linearConstraintVal_apply, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      rw [linearConstraintVal_apply] at htStar_eq
      linarith
    · have hcomb : f x i + tStar • g (i + 1) l =
          theta • (f x i + lam l • g (i + 1) l) + (1 - theta) • f x i := by
        rw [smul_add, smul_smul, div_mul_cancel₀ tStar hlam_neg.ne, add_assoc,
          add_comm (tStar • g (i + 1) l), ← add_assoc, ← add_smul, add_sub_cancel, one_smul]
      rw [hcomb, linearConstraintVal_apply, inner_add_right, inner_smul_right, inner_smul_right]
      have hid : theta * ⟪g (i + 1) r, f x i + lam l • g (i + 1) l⟫ +
          (1 - theta) * ⟪g (i + 1) r, f x i⟫ + h (i + 1) r =
          theta * linearConstraintVal g h (i + 1) (f x i + lam l • g (i + 1) l) r +
            (1 - theta) * linearConstraintVal g h (i + 1) (f x i) r := by simp; ring
      rw [hid]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos htheta_pos.le (hfeas r))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htheta_lt.le) (hother r hr))
  have hopt_mu := hopt mu (fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; simp [mu, htStar_neg.le])
    (fun r hr ↦ by
      dsimp [mu]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h (Finset.mem_singleton.not.mp hr))
    hmu_feas
  have hmu_val : mu l = tStar := by simp [mu]
  linarith

/-- Orthogonal-constraint bridge: when the active normals $\{{\bf g}_l(i+1) \mid l \in A\}$ are
pairwise orthogonal and nonzero, every `IsConstrainedStep` yields `IsAdmissibleMultiplier`. -/
theorem isAdmissibleMultiplier_of_orthogonal_isConstrainedStep [Fintype ι] [Fintype κ]
    {i : ℕ} {x xNext : EuclideanSpace ℝ ι} {A : Finset κ} {lam : κ → ℝ}
    (hstep : IsConstrainedStep f g h i x xNext A lam) (hnz : ∀ l ∈ A, g (i + 1) l ≠ 0)
    (horth : ∀ l₁ ∈ A, ∀ l₂ ∈ A, l₁ ≠ l₂ → ⟪g (i + 1) l₁, g (i + 1) l₂⟫ = 0) :
    IsAdmissibleMultiplier f g h i x A lam := by
  rcases hstep with ⟨hxNext, hfeas, hact, hlam, hzero⟩
  refine ⟨hlam, hzero, by simpa [← hxNext] using hfeas, ?_⟩
  intro mu _ _ hmu_feas
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hinner_sum : ∀ c : κ → ℝ,
      ⟪g (i + 1) l, ∑ r ∈ A, c r • g (i + 1) r⟫ = c l * ‖g (i + 1) l‖ ^ 2 := by
    intro c
    rw [inner_sum, Finset.sum_eq_single l]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    · intro r hr hne; rw [inner_smul_right, horth l hl r hr (Ne.symm hne), mul_zero]
    · intro hmem; exact absurd hl hmem
  have hact_l : ⟪g (i + 1) l, f x i + ∑ r ∈ A, lam r • g (i + 1) r⟫ + h (i + 1) l = 0 := by
    simpa [hxNext, mem_activeConstraints_iff] using hact l hl
  have hmu_l : ⟪g (i + 1) l, f x i + ∑ r ∈ A, mu r • g (i + 1) r⟫ + h (i + 1) l ≤ 0 := hmu_feas l
  rw [inner_add_right, hinner_sum lam] at hact_l
  rw [inner_add_right, hinner_sum mu] at hmu_l
  have hnorm_pos : 0 < ‖g (i + 1) l‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hnz l hl))
  nlinarith

/-- Non-orthogonal counterexample showing that the active-set fixed point of
`IsAdmissibleMultiplier` and `activeConstraints` can have no solution even when a unique
constrained projection step `IsConstrainedStep` exists: in $\mathbb{R}^2$ with
${\bf g}_0 = (1, 0)$, ${\bf g}_1 = (2, 2)$, $h = 0$, and ${\bf f}(0, 0) = (1, 1/2)$, the unique
constrained step is ${\bf x}^1 = (0, 0)$ with active set $\{0, 1\}$ and $\lambda = (-1/2, -1/4)$,
whereas no pair `(A, lam)` simultaneously satisfies `IsAdmissibleMultiplier` and
`A = activeConstraints`. -/
theorem def1_def2_inconsistent_nonorthogonal :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (h : ℕ → Fin 2 → ℝ),
      IsFeasibleState g h 0 0 ∧
      (∃ (A : Finset (Fin 2)) (lam : Fin 2 → ℝ),
        IsConstrainedStep f g h 0 0 0 A lam ∧
        ∀ (xNext : EuclideanSpace ℝ (Fin 2)) (A' : Finset (Fin 2)) (lam' : Fin 2 → ℝ),
          IsConstrainedStep f g h 0 0 xNext A' lam' → xNext = 0) ∧
      (¬ ∃ (A : Finset (Fin 2)) (lam : Fin 2 → ℝ),
        IsAdmissibleMultiplier f g h 0 0 A lam ∧
        A = activeConstraints g h 1 (f 0 0 + ∑ l ∈ A, lam l • g 1 l)) := by
  let g0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let g1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]
  let f0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 2]
  let f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ f0
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ ![g0, g1]
  let h : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hin0 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪g 1 0, v⟫ = v 0 := fun v ↦ by
    simp [g, g0, PiLp.inner_apply, Fin.sum_univ_two]
  have hin1 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪g 1 1, v⟫ = 2 * v 0 + 2 * v 1 := fun v ↦ by
    simp [g, g1, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hstep : IsConstrainedStep f g h 0 0 0 Finset.univ ![(-1 / 2 : ℝ), -1 / 4] := by
    refine ⟨?_, fun l ↦ by simp [h], fun l _ ↦ by simp [h], fun l _ ↦ ?_,
      fun l hl ↦ absurd (Finset.mem_univ l) hl⟩
    · ext j; fin_cases j <;> simp [f, f0, g, g0, g1, Fin.sum_univ_two] <;> norm_num
    · fin_cases l <;> norm_num
  refine ⟨f, g, h, fun l ↦ by simp [h],
    ⟨Finset.univ, ![(-1 / 2 : ℝ), -1 / 4], hstep,
      fun _ _ _ hs ↦ isConstrainedStep_unique_of_same_input hs hstep⟩, ?_⟩
  rintro ⟨A, lam, ⟨_, _, hfeas, hopt⟩, hA⟩
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · have hA_univ : A = Finset.univ := by ext l; fin_cases l <;> simp [h0, h1]
    subst hA_univ
    have hact0 : ⟪g 1 0, f 0 0 + ∑ l : Fin 2, lam l • g 1 l⟫ = 0 := by
      have hm : (0 : Fin 2) ∈ activeConstraints g h 1 (f 0 0 + ∑ l : Fin 2, lam l • g 1 l) := by
        rw [← hA]; exact Finset.mem_univ 0
      simpa [h] using hm
    have hact1 : ⟪g 1 1, f 0 0 + ∑ l : Fin 2, lam l • g 1 l⟫ = 0 := by
      have hm : (1 : Fin 2) ∈ activeConstraints g h 1 (f 0 0 + ∑ l : Fin 2, lam l • g 1 l) := by
        rw [← hA]; exact Finset.mem_univ 1
      simpa [h] using hm
    rw [hin0] at hact0; rw [hin1] at hact1
    simp only [f, f0, g, g0, g1, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hact0 hact1
    let mu : Fin 2 → ℝ := ![(0 : ℝ), -1 / 2]
    have hmu_feas : IsFeasibleState g h 1 (f 0 0 + ∑ l : Fin 2, mu l • g 1 l) := by
      intro l
      fin_cases l
      · change ⟪g 1 0, f 0 0 + ∑ l : Fin 2, mu l • g 1 l⟫ + h 1 0 ≤ 0
        rw [hin0]; simp [f, f0, g, g0, g1, h, mu, Fin.sum_univ_two]
      · change ⟪g 1 1, f 0 0 + ∑ l : Fin 2, mu l • g 1 l⟫ + h 1 1 ≤ 0
        rw [hin1]; simp [f, f0, g, g0, g1, h, mu, Fin.sum_univ_two]; norm_num
    have hle := hopt mu (fun l _ ↦ by fin_cases l <;> simp [mu]; norm_num)
      (fun l hl ↦ absurd (Finset.mem_univ l) hl) hmu_feas
    simp only [Fin.sum_univ_two, mu, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle
    linarith
  · have hA_eq : A = {0} := by ext l; fin_cases l <;> simp [h0, h1]
    subst hA_eq
    have hfeas1 : ⟪g 1 1, f 0 0 + lam 0 • g 1 0⟫ ≤ 0 := by simpa [h] using hfeas 1
    have hact0 : ⟪g 1 0, f 0 0 + lam 0 • g 1 0⟫ = 0 := by
      have hm : (0 : Fin 2) ∈ activeConstraints g h 1 (f 0 0 + ∑ l ∈ ({0} : Finset (Fin 2)),
          lam l • g 1 l) := by rw [← hA]; exact Finset.mem_singleton_self 0
      simpa [h] using hm
    rw [hin1] at hfeas1; rw [hin0] at hact0
    simp only [f, f0, g, g0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfeas1 hact0
    linarith
  · have hA_eq : A = {1} := by ext l; fin_cases l <;> simp [h0, h1]
    subst hA_eq
    have hfeas0 : ⟪g 1 0, f 0 0 + lam 1 • g 1 1⟫ ≤ 0 := by simpa [h] using hfeas 0
    have hact1 : ⟪g 1 1, f 0 0 + lam 1 • g 1 1⟫ = 0 := by
      have hm : (1 : Fin 2) ∈ activeConstraints g h 1 (f 0 0 + ∑ l ∈ ({1} : Finset (Fin 2)),
          lam l • g 1 l) := by rw [← hA]; exact Finset.mem_singleton_self 1
      simpa [h] using hm
    rw [hin0] at hfeas0; rw [hin1] at hact1
    simp only [f, f0, g, g1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfeas0 hact1
    linarith
  · have hA_eq : A = ∅ := by ext l; fin_cases l <;> simp [h0, h1]
    subst hA_eq
    have hfeas0 : ⟪g 1 0, f 0 0⟫ ≤ 0 := by simpa [h] using hfeas 0
    rw [hin0] at hfeas0
    simp only [f, f0, Matrix.cons_val_zero] at hfeas0
    linarith

/-- Non-orthogonal counterexample showing that choosing LP-optimal multipliers
(`IsAdmissibleMultiplier`, Definition 2) can violate Theorem 1's contraction rate even when the
unconstrained affine dynamics ${\bf f}({\bf x}, i) = \frac{1}{2}{\bf x} + (1, \frac{1}{20})$ is
globally contractive with rate $\sigma = \frac{1}{2}$: with ${\bf g}_0 = (1, 0)$,
${\bf g}_1 = (1, 10)$, and $h = 0$, the feasible initial states ${\bf x}_{1,0} = (0, 0)$ and
${\bf x}_{2,0} = (-2, -\frac{1}{10})$ step to ${\bf x}_{1,1} = (0, -\frac{199}{20})$ (via
LP-optimal $\lambda_1 = (0, -1)$) and ${\bf x}_{2,1} = (0, 0)$, expanding their distance from
$\sqrt{401}/10$ to $199/20$. -/
theorem def1_def2_contraction_fails_nonorthogonal :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (h : ℕ → Fin 2 → ℝ)
      (x₁₀ x₂₀ x₁₁ x₂₁ : EuclideanSpace ℝ (Fin 2)) (lam₁ lam₂ : Fin 2 → ℝ),
      (∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ (fun w ↦ f w i) z ∧ ‖fderiv ℝ (fun w ↦ f w i) z‖ ≤ (1 / 2 : ℝ)) ∧
      (IsFeasibleState g h 0 x₁₀ ∧ IsFeasibleState g h 0 x₂₀) ∧
      (x₁₁ = f x₁₀ 0 + ∑ l : Fin 2, lam₁ l • g 1 l ∧
        IsAdmissibleMultiplier f g h 0 x₁₀ Finset.univ lam₁ ∧
        0 ∈ activeConstraints g h 1 x₁₁) ∧
      (x₂₁ = f x₂₀ 0 ∧
        IsConstrainedStep f g h 0 x₂₀ x₂₁ ∅ lam₂ ∧
        IsAdmissibleMultiplier f g h 0 x₂₀ ∅ lam₂) ∧
      ((1 / 2 : ℝ) * ‖x₁₀ - x₂₀‖ < ‖x₁₁ - x₂₁‖ ∧ ‖x₁₀ - x₂₀‖ < ‖x₁₁ - x₂₁‖) := by
  let g0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let g1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 10]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 20]
  let f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun x _ ↦ (1 / 2 : ℝ) • x + c
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ ![g0, g1]
  let h : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let x₁₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₂₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), -(1 / 10 : ℝ)]
  let lam₁ : Fin 2 → ℝ := ![0, (-1 : ℝ)]
  let x₁₁ : EuclideanSpace ℝ (Fin 2) := f x₁₀ 0 + ∑ l : Fin 2, lam₁ l • g 1 l
  let lam₂ : Fin 2 → ℝ := 0
  let x₂₁ : EuclideanSpace ℝ (Fin 2) := f x₂₀ 0
  have hf_fderiv : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun w ↦ f w i) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) z := fun _ z ↦
    ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).add_const c
  have hin0 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪g 1 0, v⟫ = v 0 := fun v ↦ by
    simp [g, g0, PiLp.inner_apply, Fin.sum_univ_two]
  have hin1 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪g 1 1, v⟫ = v 0 + 10 * v 1 := fun v ↦ by
    simp [g, g1, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hx₁₁_coord : x₁₁ 0 = 0 ∧ x₁₁ 1 = -(199 / 20 : ℝ) := by
    constructor
    · simp [x₁₁, f, c, x₁₀, lam₁, g, g0, g1, Fin.sum_univ_two]
    · simp [x₁₁, f, c, x₁₀, lam₁, g, g0, g1, Fin.sum_univ_two]; norm_num
  have hx₂₁_zero : x₂₁ = 0 := by
    ext j; fin_cases j
    · simp [x₂₁, f, c, x₂₀]
    · simp [x₂₁, f, c, x₂₀]; norm_num
  have hnorm_sq_diff0 : ‖x₁₀ - x₂₀‖ ^ 2 = (401 / 100 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₁₀, x₂₀, Fin.sum_univ_two]
    norm_num
  have hnorm_sq_diff1 : ‖x₁₁ - x₂₁‖ ^ 2 = (199 / 20 : ℝ) ^ 2 := by
    rw [hx₂₁_zero, sub_zero, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hx₁₁_coord.1, hx₁₁_coord.2]
    norm_num
  have hlt_norm : ‖x₁₀ - x₂₀‖ < ‖x₁₁ - x₂₁‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (x₁₀ - x₂₀)), ← Real.sqrt_sq (norm_nonneg (x₁₁ - x₂₁)),
      hnorm_sq_diff0, hnorm_sq_diff1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨f, g, h, x₁₀, x₂₀, x₁₁, x₂₁, lam₁, lam₂, ?_, ⟨?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩,
    ?_, hlt_norm⟩
  · intro i z
    refine ⟨(hf_fderiv i z).differentiableAt, ?_⟩
    rw [(hf_fderiv i z).fderiv]
    calc
      ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖
          = |(1 / 2 : ℝ)| * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ := norm_smul _ _
      _ ≤ (1 / 2 : ℝ) * 1 := by
          gcongr
          · norm_num
          · exact ContinuousLinearMap.norm_id_le
      _ = 1 / 2 := mul_one _
  · intro l; simp [x₁₀, h]
  · intro l; fin_cases l
    · change ⟪g 0 0, x₂₀⟫ + h 0 0 ≤ 0
      have hin0' : ⟪g 0 0, x₂₀⟫ = x₂₀ 0 := by simpa [g] using hin0 x₂₀
      rw [hin0']; simp [h, x₂₀]
    · change ⟪g 0 1, x₂₀⟫ + h 0 1 ≤ 0
      have hin1' : ⟪g 0 1, x₂₀⟫ = x₂₀ 0 + 10 * x₂₀ 1 := by simpa [g] using hin1 x₂₀
      rw [hin1']; simp [h, x₂₀]; norm_num
  · refine ⟨fun l _ ↦ by
        fin_cases l
        · simp [lam₁]
        · simp [lam₁],
      fun l hl ↦ absurd (Finset.mem_univ l) hl, ?_, ?_⟩
    · intro l; fin_cases l
      · change ⟪g 1 0, x₁₁⟫ + h 1 0 ≤ 0
        rw [hin0, hx₁₁_coord.1]; simp [h]
      · change ⟪g 1 1, x₁₁⟫ + h 1 1 ≤ 0
        rw [hin1, hx₁₁_coord.1, hx₁₁_coord.2]; simp [h]; norm_num
    · intro mu _ _ hmu_feas
      have hfeas0 : ⟪g 1 0, f x₁₀ 0 + ∑ l : Fin 2, mu l • g 1 l⟫ ≤ 0 := by
        simpa [h] using hmu_feas 0
      rw [hin0] at hfeas0
      have hcoord : (f x₁₀ 0 + ∑ l : Fin 2, mu l • g 1 l) 0 = 1 + mu 0 + mu 1 := by
        simp [f, c, x₁₀, g, g0, g1, Fin.sum_univ_two]; ring
      rw [hcoord] at hfeas0
      have hsum_lam : ∑ l : Fin 2, lam₁ l = -1 := by
        simp [lam₁, Fin.sum_univ_two]
      have hsum_mu : ∑ l : Fin 2, mu l = mu 0 + mu 1 := by
        simp [Fin.sum_univ_two]
      linarith
  · rw [mem_activeConstraints_iff, linearConstraintVal_apply, hin0, hx₁₁_coord.1]
    simp [h]
  · refine (isConstrainedStep_iff ..).mpr ⟨by simp [x₂₁], ?_, fun l hl ↦ ?_, fun l hl ↦ ?_,
      fun _ _ ↦ rfl⟩
    · intro l; rw [hx₂₁_zero]; simp [h]
    · exact absurd hl (Finset.notMem_empty l)
    · exact absurd hl (Finset.notMem_empty l)
  · refine ⟨fun l hl ↦ absurd hl (Finset.notMem_empty l), fun _ _ ↦ rfl, ?_, fun mu _ _ _ ↦ ?_⟩
    · simp only [Finset.sum_empty, add_zero]
      intro l
      change ⟪g 1 l, x₂₁⟫ + h 1 l ≤ 0
      rw [hx₂₁_zero]; simp [h]
    · simp
  · have hnn : 0 ≤ ‖x₁₀ - x₂₀‖ := norm_nonneg _
    linarith

end ConstraintTheorems

end Constraints

end Papers.arxiv_2306_09253

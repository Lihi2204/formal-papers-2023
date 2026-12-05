module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Formulation, Smoothness Assumptions, and KKT Conditions for SZO-LP

Core mathematical definitions and API lemmas for the constrained optimization problem and
regularity conditions of Safe Zeroth-Order Optimization Using Linear Programs (`SZO-LP`):

1. **Constrained optimization problem and sets**: `feasibleSet` ($\Omega$), `IsStrictlyFeasible`,
   `sublevelSet` ($\mathcal{P}_\beta$), `nearActiveSet` ($\mathcal{A}(x, \epsilon)$), and the
   canonical nonlinear-program bridge `toNonlinearProgram`.
2. **Smoothness, sublevel boundedness, LICQ, and KKT pairs**: `HasLipValueOn`, `HasLipGradOn`,
   `IsTightLipValueOn`, `IsTightLipGradOn`, `IsSzoSmooth`, `IsBoundedSublevel`, `HasLICQAt`,
   `IsKKTPair`, and their equivalences with `Optimization.NonlinearProgram.IsKKTPoint` and
   `Optimization.NonlinearProgram.HasLICQ`.

## Main declarations

- `Papers.arxiv_2304_01797.feasibleSet`, `Papers.arxiv_2304_01797.IsStrictlyFeasible`,
  `Papers.arxiv_2304_01797.sublevelSet`, `Papers.arxiv_2304_01797.nearActiveSet`,
  `Papers.arxiv_2304_01797.toNonlinearProgram`.
- `Papers.arxiv_2304_01797.HasLipValueOn`, `Papers.arxiv_2304_01797.HasLipGradOn`,
  `Papers.arxiv_2304_01797.IsTightLipValueOn`, `Papers.arxiv_2304_01797.IsTightLipGradOn`,
  `Papers.arxiv_2304_01797.IsSzoSmooth`, `Papers.arxiv_2304_01797.IsBoundedSublevel`,
  `Papers.arxiv_2304_01797.HasLICQAt`, `Papers.arxiv_2304_01797.IsKKTPair`,
  `Papers.arxiv_2304_01797.isKKTPair_iff_isKKTPoint`,
  `Papers.arxiv_2304_01797.hasLICQAt_iff_hasLICQ`.

## Source correspondence

Corresponds to Section 2, Definition 1, Equation `(10)` (near-active set), and Assumption 4 of
Baiwei Guo, Yang Wang, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate,
*Safe Zeroth-Order Optimization Using Linear Programs* (`root.tex`,
`arXiv:2304.01797`):
- Problem `(1)`: `feasibleSet`, `sublevelSet`.
- Assumptions 1–3: `IsSzoSmooth`, `IsStrictlyFeasible`, `IsBoundedSublevel`.
- Definition 1: `IsKKTPair`, `isKKTPair_iff_isKKTPoint`.
- Near-active constraint index set: `nearActiveSet`.
- Assumption 4: `HasLICQAt`, `hasLICQAt_iff_hasLICQ`.

## Formalization Notes

None in this module; the $M_{\max}$ definition discrepancy in Section 2 is addressed in
`Papers.arxiv_2304_01797.Subproblems` (`mMax` vs `mMaxConstraints`).
-/

@[expose] public section

open Filter Set Metric
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2304_01797

/-! ### 1. Feasible Region, Sublevel Sets, and Nonlinear-Program Bridge -/

section ProblemSets

variable {d m : ℕ}

/-- The feasible set $\Omega = \{x \in \mathbb{R}^d : \forall i, f_i(x) \le 0\}$. -/
def feasibleSet (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin m, f i x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    feasibleSet f = {x | ∀ i : Fin m, f i x ≤ 0} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ feasibleSet f ↔ ∀ i : Fin m, f i x ≤ 0 := Iff.rfl

/-- Strict feasibility predicate: $f_i(x) < 0$ for every constraint index $i$. -/
def IsStrictlyFeasible (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin m, f i x < 0

/-- Definitional unfolding of `IsStrictlyFeasible`. -/
theorem isStrictlyFeasible_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsStrictlyFeasible f x = ∀ i : Fin m, f i x < 0 := rfl

@[simp, grind =]
theorem isStrictlyFeasible_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : IsStrictlyFeasible f x ↔ ∀ i : Fin m, f i x < 0 := Iff.rfl

/-- Every strictly feasible point belongs to `feasibleSet f`. -/
theorem IsStrictlyFeasible.mem_feasibleSet {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) : x ∈ feasibleSet f :=
  fun i ↦ (hx i).le

/-- The feasible set of continuous constraint functions is closed. -/
theorem isClosed_feasibleSet {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin m, Continuous (f i)) : IsClosed (feasibleSet f) := by
  have heq : feasibleSet f = ⋂ i : Fin m, {x | f i x ≤ 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (hf i) continuous_const

/-- The sublevel set $\mathcal{P}_\beta = \{x \in \Omega : f_0(x) \le \beta\}$. -/
def sublevelSet (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ feasibleSet f | f₀ x ≤ β}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    sublevelSet f₀ f β = {x ∈ feasibleSet f | f₀ x ≤ β} := rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sublevelSet f₀ f β ↔ x ∈ feasibleSet f ∧ f₀ x ≤ β := Iff.rfl

/-- The near-active constraint set $\mathcal{A}(x, \epsilon) = \{i : f_i(x) \ge -2\epsilon\}$. -/
def nearActiveSet (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Set (Fin m) :=
  {i : Fin m | -2 * ε ≤ f i x}

/-- Definitional unfolding of `nearActiveSet`. -/
theorem nearActiveSet_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    nearActiveSet f x ε = {i : Fin m | -2 * ε ≤ f i x} := rfl

@[simp, grind =]
theorem mem_nearActiveSet_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {i : Fin m} :
    i ∈ nearActiveSet f x ε ↔ -2 * ε ≤ f i x := Iff.rfl

/-- Monotonicity of `nearActiveSet` in $\epsilon$: $\epsilon_1 \le \epsilon_2$ implies
$\mathcal{A}(x, \epsilon_1) \subseteq \mathcal{A}(x, \epsilon_2)$. -/
theorem nearActiveSet_mono {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    nearActiveSet f x ε₁ ⊆ nearActiveSet f x ε₂ := fun _ hi ↦ by
  simp only [mem_nearActiveSet_iff] at hi ⊢
  linarith

/-- Rewrites an inequality-constrained problem as an `Optimization.NonlinearProgram` with
inequality constraints $g_i(x) = -f_i(x) \ge 0$. -/
noncomputable def toNonlinearProgram (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin d)) Empty (Fin m) where
  obj := f₀
  eqCon := Empty.elim
  ineqCon := fun i x ↦ -f i x

/-- Definitional unfolding of `toNonlinearProgram`. -/
theorem toNonlinearProgram_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    toNonlinearProgram f₀ f = ⟨f₀, Empty.elim, fun i x ↦ -f i x⟩ := rfl

@[simp, grind =]
theorem toNonlinearProgram_obj (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    (toNonlinearProgram f₀ f).obj = f₀ := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m) :
    (toNonlinearProgram f₀ f).ineqCon i = -f i := rfl

/-- Equivalence between `NonlinearProgram.IsFeasible` for `toNonlinearProgram` and
membership in `feasibleSet f`. -/
@[grind =]
theorem toNonlinearProgram_isFeasible_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    (toNonlinearProgram f₀ f).IsFeasible x ↔ x ∈ feasibleSet f := by
  simp [mem_feasibleSet_iff]

end ProblemSets

/-! ### 2. Smoothness, Bounded Sublevel, LICQ, and KKT Conditions -/

section AssumptionsAndKKT

variable {d m : ℕ}

/-- Value Lipschitz bound $|g(x_1) - g(x_2)| \le L \|x_1 - x_2\|$ on a set `S`. -/
def HasLipValueOn (g : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, |g x₁ - g x₂| ≤ L * ‖x₁ - x₂‖

/-- Definitional unfolding of `HasLipValueOn`. -/
theorem hasLipValueOn_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    HasLipValueOn g L S = ∀ x₁ ∈ S, ∀ x₂ ∈ S, |g x₁ - g x₂| ≤ L * ‖x₁ - x₂‖ := rfl

@[simp, grind =]
theorem hasLipValueOn_iff {g : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    HasLipValueOn g L S ↔ ∀ x₁ ∈ S, ∀ x₂ ∈ S, |g x₁ - g x₂| ≤ L * ‖x₁ - x₂‖ := Iff.rfl

/-- Gradient Lipschitz bound $\|\nabla g(x_1) - \nabla g(x_2)\| \le M \|x_1 - x_2\|$ on `S`. -/
def HasLipGradOn (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖∇ g x₁ - ∇ g x₂‖ ≤ M * ‖x₁ - x₂‖

/-- Definitional unfolding of `HasLipGradOn`. -/
theorem hasLipGradOn_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    HasLipGradOn g M S = ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖∇ g x₁ - ∇ g x₂‖ ≤ M * ‖x₁ - x₂‖ := rfl

@[simp, grind =]
theorem hasLipGradOn_iff {g : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    HasLipGradOn g M S ↔ ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖∇ g x₁ - ∇ g x₂‖ ≤ M * ‖x₁ - x₂‖ := Iff.rfl

/-- Strict-infimum value Lipschitz condition: $0 < L$ and
$\inf \{K : \mathrm{HasLipValueOn}\ g\ K\ S\} < L$. -/
def IsTightLipValueOn (g : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < L ∧ HasLipValueOn g L S ∧ sInf {K : ℝ | HasLipValueOn g K S} < L

/-- Definitional unfolding of `IsTightLipValueOn`. -/
theorem isTightLipValueOn_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsTightLipValueOn g L S =
      (0 < L ∧ HasLipValueOn g L S ∧ sInf {K : ℝ | HasLipValueOn g K S} < L) := rfl

@[simp, grind =]
theorem isTightLipValueOn_iff {g : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsTightLipValueOn g L S ↔
      0 < L ∧ HasLipValueOn g L S ∧ sInf {K : ℝ | HasLipValueOn g K S} < L := Iff.rfl

/-- Strict-infimum gradient Lipschitz condition: $0 < M$ and
$\inf \{K : \mathrm{HasLipGradOn}\ g\ K\ S\} < M$. -/
def IsTightLipGradOn (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < M ∧ HasLipGradOn g M S ∧ sInf {K : ℝ | HasLipGradOn g K S} < M

/-- Definitional unfolding of `IsTightLipGradOn`. -/
theorem isTightLipGradOn_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsTightLipGradOn g M S =
      (0 < M ∧ HasLipGradOn g M S ∧ sInf {K : ℝ | HasLipGradOn g K S} < M) := rfl

@[simp, grind =]
theorem isTightLipGradOn_iff {g : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsTightLipGradOn g M S ↔
      0 < M ∧ HasLipGradOn g M S ∧ sInf {K : ℝ | HasLipGradOn g K S} < M := Iff.rfl

/-- Joint $C^1$ smoothness and tight Lipschitz value and gradient condition on `feasibleSet f`:
$f_0$ and all constraints $f_i$ are $C^1$ on $\mathbb{R}^d$ with tight positive constants
$L_0, M_0, L_i, M_i$ on `feasibleSet f`. -/
def IsSzoSmooth (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L₀ M₀ : ℝ) (L M : Fin m → ℝ) : Prop :=
  ContDiff ℝ 1 f₀ ∧ (∀ i : Fin m, ContDiff ℝ 1 (f i)) ∧
  IsTightLipValueOn f₀ L₀ (feasibleSet f) ∧ IsTightLipGradOn f₀ M₀ (feasibleSet f) ∧
  (∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f)) ∧
  (∀ i : Fin m, IsTightLipGradOn (f i) (M i) (feasibleSet f))

/-- Definitional unfolding of `IsSzoSmooth`. -/
theorem isSzoSmooth_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L₀ M₀ : ℝ) (L M : Fin m → ℝ) :
    IsSzoSmooth f₀ f L₀ M₀ L M =
      (ContDiff ℝ 1 f₀ ∧ (∀ i : Fin m, ContDiff ℝ 1 (f i)) ∧
       IsTightLipValueOn f₀ L₀ (feasibleSet f) ∧ IsTightLipGradOn f₀ M₀ (feasibleSet f) ∧
       (∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f)) ∧
       (∀ i : Fin m, IsTightLipGradOn (f i) (M i) (feasibleSet f))) := rfl

@[simp, grind =]
theorem isSzoSmooth_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L₀ M₀ : ℝ} {L M : Fin m → ℝ} :
    IsSzoSmooth f₀ f L₀ M₀ L M ↔
      ContDiff ℝ 1 f₀ ∧ (∀ i : Fin m, ContDiff ℝ 1 (f i)) ∧
      IsTightLipValueOn f₀ L₀ (feasibleSet f) ∧ IsTightLipGradOn f₀ M₀ (feasibleSet f) ∧
      (∀ i : Fin m, IsTightLipValueOn (f i) (L i) (feasibleSet f)) ∧
      (∀ i : Fin m, IsTightLipGradOn (f i) (M i) (feasibleSet f)) := Iff.rfl

/-- On a set containing at least two distinct points, `{K | HasLipValueOn g K S}` is bounded
below by `0` and admits a nonnegative tighter constant `< L` whenever `IsTightLipValueOn g L S`. -/
theorem IsTightLipValueOn.exists_nonneg_lt {g : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : IsTightLipValueOn g L S)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ K : ℝ, 0 ≤ K ∧ K < L ∧ HasLipValueOn g K S := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbdd : BddBelow {K : ℝ | HasLipValueOn g K S} := by
    refine ⟨0, fun K hK ↦ ?_⟩
    have hle := hK x hx y hy
    nlinarith [abs_nonneg (g x - g y)]
  obtain ⟨K, hK_mem, hKL⟩ := exists_lt_of_csInf_lt ⟨L, h.2.1⟩ h.2.2
  have hK0 : 0 ≤ K := by
    have hle := hK_mem x hx y hy
    nlinarith [abs_nonneg (g x - g y)]
  exact ⟨K, hK0, hKL, hK_mem⟩

/-- Any strict upper bound `L` on a Lipschitz value constant `K ≤ L` over a set `S` containing
two distinct points satisfies `IsTightLipValueOn g L S`. -/
theorem IsTightLipValueOn.of_hasLipValueOn_lt {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K L : ℝ}
    (hL : 0 < L) (hK_le : K ≤ L) (hK : HasLipValueOn g K S) (hKL : K < L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsTightLipValueOn g L S := by
  refine ⟨hL, fun a ha b hb ↦ (hK a ha b hb).trans
    (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)), ?_⟩
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbdd : BddBelow {c : ℝ | HasLipValueOn g c S} := ⟨0, fun c hc ↦ by
    have hle := hc x hx y hy
    nlinarith [abs_nonneg (g x - g y)]⟩
  exact (csInf_le hbdd hK).trans_lt hKL

/-- Any strict upper bound `M` on a Lipschitz gradient constant `K ≤ M` over a set `S` containing
two distinct points satisfies `IsTightLipGradOn g M S`. -/
theorem IsTightLipGradOn.of_hasLipGradOn_lt {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {K M : ℝ}
    (hM : 0 < M) (hK_le : K ≤ M) (hK : HasLipGradOn g K S) (hKM : K < M)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsTightLipGradOn g M S := by
  refine ⟨hM, fun a ha b hb ↦ (hK a ha b hb).trans
    (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)), ?_⟩
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbdd : BddBelow {c : ℝ | HasLipGradOn g c S} := ⟨0, fun c hc ↦ by
    have hle := hc x hx y hy
    nlinarith [norm_nonneg (∇ g x - ∇ g y)]⟩
  exact (csInf_le hbdd hK).trans_lt hKM

/-- Bounded sublevel set condition: there exists $\beta \in \mathbb{R}$ such that the
sublevel set $\mathcal{P}_\beta = \{x \in \Omega : f_0(x) \le \beta\}$ is bounded and contains
$x_0$. -/
def IsBoundedSublevel (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ β : ℝ, x₀ ∈ sublevelSet f₀ f β ∧ Bornology.IsBounded (sublevelSet f₀ f β)

/-- Definitional unfolding of `IsBoundedSublevel`. -/
theorem isBoundedSublevel_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsBoundedSublevel f₀ f x₀ =
      ∃ β : ℝ, x₀ ∈ sublevelSet f₀ f β ∧ Bornology.IsBounded (sublevelSet f₀ f β) := rfl

@[simp, grind =]
theorem isBoundedSublevel_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsBoundedSublevel f₀ f x₀ ↔
      ∃ β : ℝ, x₀ ∈ sublevelSet f₀ f β ∧ Bornology.IsBounded (sublevelSet f₀ f β) := Iff.rfl

/-- Linear Independence Constraint Qualification (LICQ) at `x`: the gradients
$\{\nabla f_i(x) : i \in \mathcal{A}(x, 0)\}$ are linearly independent. -/
def HasLICQAt (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  LinearIndependent ℝ (fun i : {i : Fin m // i ∈ nearActiveSet f x 0} ↦ ∇ (f i.1) x)

/-- Definitional unfolding of `HasLICQAt`. -/
theorem hasLICQAt_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasLICQAt f x =
      LinearIndependent ℝ (fun i : {i : Fin m // i ∈ nearActiveSet f x 0} ↦ ∇ (f i.1) x) := rfl

@[simp, grind =]
theorem hasLICQAt_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    HasLICQAt f x ↔
      LinearIndependent ℝ (fun i : {i : Fin m // i ∈ nearActiveSet f x 0} ↦ ∇ (f i.1) x) :=
  Iff.rfl

/-- At a feasible point `x ∈ feasibleSet f`, `HasLICQAt f x` is equivalent to
`(toNonlinearProgram f₀ f).HasLICQ x`. -/
theorem hasLICQAt_iff_hasLICQ {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ feasibleSet f) :
    HasLICQAt f x ↔ (toNonlinearProgram f₀ f).HasLICQ x := by
  rw [hasLICQAt_iff, Optimization.NonlinearProgram.hasLICQ_iff_gradient]
  let A := {i : Fin m // i ∈ nearActiveSet f x 0}
  let B := Empty ⊕ {j : Fin m // (toNonlinearProgram f₀ f).ineqCon j x = 0}
  let e : A ≃ B :=
    { toFun := fun i ↦ Sum.inr ⟨i.1, by
        have hle : f i.1 x ≤ 0 := hx i.1
        have hge : 0 ≤ f i.1 x := by
          have hi := mem_nearActiveSet_iff.mp i.2
          linarith
        simp [le_antisymm hle hge]⟩
      invFun := fun k ↦ match k with
        | Sum.inl u => Empty.elim u
        | Sum.inr j => ⟨j.1, by
            have hj : f j.1 x = 0 := by simpa using j.2
            simp [mem_nearActiveSet_iff, hj]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun k ↦ match k with
        | Sum.inl u => Empty.elim u
        | Sum.inr ⟨_, _⟩ => rfl }
  have hcomp :
      (Sum.elim (fun i : Empty ↦ ∇ ((toNonlinearProgram f₀ f).eqCon i) x)
        (fun j : {j : Fin m // (toNonlinearProgram f₀ f).ineqCon j x = 0} ↦
          ∇ ((toNonlinearProgram f₀ f).ineqCon j.1) x)) ∘ e =
      fun i : A ↦ -∇ (f i.1) x := by
    funext i
    dsimp only [Function.comp_def, e]
    rw [Equiv.coe_fn_mk]
    simp
  constructor
  · intro hA
    have hneg : LinearIndependent ℝ (fun i : A ↦ -∇ (f i.1) x) := by
      simpa [Function.comp_def] using hA.map' (-LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
        (LinearMap.ker_eq_bot.mpr neg_injective)
    have he : LinearIndependent ℝ
        ((Sum.elim (fun i : Empty ↦ ∇ ((toNonlinearProgram f₀ f).eqCon i) x)
          (fun j : {j : Fin m // (toNonlinearProgram f₀ f).ineqCon j x = 0} ↦
            ∇ ((toNonlinearProgram f₀ f).ineqCon j.1) x)) ∘ e) := by
      rwa [hcomp]
    exact (linearIndependent_equiv e).mp he
  · intro hB
    have hneg : LinearIndependent ℝ (fun i : A ↦ -∇ (f i.1) x) := by
      rw [← hcomp]
      exact (linearIndependent_equiv e).mpr hB
    simpa [Function.comp_def] using hneg.map' (-LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
      (LinearMap.ker_eq_bot.mpr neg_injective)

/-- Karush–Kuhn–Tucker (KKT) pair predicate: $(x, \lambda)$ satisfies $x \in \Omega$,
$\lambda_i \ge 0$, $\|\nabla f_0(x) + \sum_{i=1}^m \lambda_i \nabla f_i(x)\| = 0$, and
$|\lambda_i f_i(x)| = 0$ for all $i$. -/
def IsKKTPair (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (lam : Fin m → ℝ) : Prop :=
  x ∈ feasibleSet f ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
  ‖∇ f₀ x + ∑ i : Fin m, lam i • ∇ (f i) x‖ = 0 ∧
  ∀ i : Fin m, |lam i * f i x| = 0

/-- Definitional unfolding of `IsKKTPair`. -/
theorem isKKTPair_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (lam : Fin m → ℝ) :
    IsKKTPair f₀ f x lam = (x ∈ feasibleSet f ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
      ‖∇ f₀ x + ∑ i : Fin m, lam i • ∇ (f i) x‖ = 0 ∧
      ∀ i : Fin m, |lam i * f i x| = 0) := rfl

@[simp, grind =]
theorem isKKTPair_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {lam : Fin m → ℝ} :
    IsKKTPair f₀ f x lam ↔ x ∈ feasibleSet f ∧ (∀ i : Fin m, 0 ≤ lam i) ∧
      ‖∇ f₀ x + ∑ i : Fin m, lam i • ∇ (f i) x‖ = 0 ∧
      ∀ i : Fin m, |lam i * f i x| = 0 := Iff.rfl

/-- Equivalence between `IsKKTPair` and `Optimization.NonlinearProgram.IsKKTPoint` for
`toNonlinearProgram`. -/
theorem isKKTPair_iff_isKKTPoint {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {lam : Fin m → ℝ} :
    IsKKTPair f₀ f x lam ↔ (toNonlinearProgram f₀ f).IsKKTPoint x Empty.elim lam := by
  rw [isKKTPair_iff, Optimization.NonlinearProgram.isKKTPoint_iff_gradient]
  simp only [toNonlinearProgram_isFeasible_iff, toNonlinearProgram_obj, Fintype.sum_empty,
    sub_zero, toNonlinearProgram_ineqCon, norm_eq_zero, abs_eq_zero, Pi.neg_apply,
    TauCeti.gradient_neg, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, mul_neg, neg_eq_zero]
  tauto

end AssumptionsAndKKT

end Papers.arxiv_2304_01797

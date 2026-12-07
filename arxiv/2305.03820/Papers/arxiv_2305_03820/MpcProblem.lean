module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Baike She, Matthew Hale, Evan
   Patterson, Matthew Klawonn, James Fairbanks, "Modeling Model Predictive Control: A Category
   Theoretic Framework for Multistage Control Problems", arXiv:2305.03820,
   https://arxiv.org/abs/2305.03820v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

/-!
# Multistage Model Predictive Control Problems

This module formalizes the discrete-time multistage model predictive control (MPC) optimization
problems from Section 2.1 of Hanks et al. (2023), together with their `Fin`-indexed finite-horizon
formulation, deterministic trajectory rollout, and single-stage subproblem decomposition.

Given state space $X = \mathbb{R}^n$, control space $U = \mathbb{R}^m$, discrete-time dynamics
$f_d : X \times U \to X$, stage cost $\ell : X \times U \to \mathbb{R}$, constraint map
$g : X \times U \to \mathbb{R}^p$, and initial state $x_{\mathrm{init}} \in X$, the extended-real
optimal values take values in `EReal`, returning `⊤` when infeasible and `⊥` when unbounded below.
All results in this module are proved under standard Lean axioms.

## Main declarations

- `recedingHorizonFeasible`, `recedingHorizonObjective`, `recedingHorizonValue`: the receding
  horizon MPC problem over timesteps `k, ..., N - 1`.
- `movingHorizonFeasible`, `movingHorizonObjective`, `movingHorizonValue`: the moving horizon
  MPC problem over timesteps `k, ..., k + N - 1`, with exact equivalence
  `recedingHorizonValue_eq_movingHorizonValue`.
- `mpcTrajectoryFeasible`, `mpcHorizonObjective`, `mpcHorizonValue`: the `Fin`-indexed
  finite-horizon MPC problem, with exact equivalences `movingHorizonValue_eq_mpcHorizonValue` and
  `recedingHorizonValue_eq_mpcHorizonValue`.
- `rolloutState`, `mpcHorizonValue_eq_iInf_controls`: deterministic state trajectory rollout and
  reduction of the joint `(x, u)` infimum to an infimum over controls `u : Fin N → U` alone.
- `mpcSubproblemFeasible`, `mpcSubproblemStepCost`, `mpcSubproblemValue`,
  `mpcHorizonValue_one`, `movingHorizonValue_one`: the single-stage MPC subproblem and its
  exact agreement with horizon `N = 1`.

## Source correspondence

Anchored to `main.tex`:

- `\label{def:mpc}` (`main.tex:368-384`): `recedingHorizonFeasible`,
  `recedingHorizonObjective`, `recedingHorizonValue`, `movingHorizonFeasible`,
  `movingHorizonObjective`, `movingHorizonValue`, `recedingHorizonValue_eq_movingHorizonValue`,
  `mpcTrajectoryFeasible`, `mpcHorizonObjective`, `mpcHorizonValue`,
  `movingHorizonValue_eq_mpcHorizonValue`, `rolloutState`, `mpcHorizonValue_eq_iInf_controls`.
- Eq. `(1)` (`main.tex:418-425`) and `\label{eq:onestepprob}` (`main.tex:976-983`):
  `mpcSubproblemFeasible`, `mpcSubproblemStepCost`, `mpcSubproblemValue`,
  `mpcSubproblemValue_eq_iInf_control`, `mpcHorizonValue_one`, `movingHorizonValue_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03820

private lemma iInf_prop_eq_ite {α β : Type*} [CompleteLattice β]
    (P : α → Prop) [DecidablePred P] (f : α → β) :
    (⨅ (x : α) (_ : P x), f x) = ⨅ x : α, if P x then f x else ⊤ := by
  refine iInf_congr fun x ↦ ?_
  by_cases hx : P x
  · rw [iInf_pos hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [iInf_neg hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

private lemma iInf_prop_eq_subtype {α β : Type*} [CompleteLattice β]
    (P : α → Prop) (f : α → β) :
    (⨅ (x : α) (_ : P x), f x) = ⨅ x : {x : α // P x}, f x.1 := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun ⟨x, hx⟩ ↦ iInf_le_of_le x (iInf_le _ hx)
  · exact le_iInf fun x ↦ le_iInf fun hx ↦ iInf_le (fun y : {y // P y} ↦ f y.1) ⟨x, hx⟩

private lemma iInf_prod_prop_eq_ite {α β γ : Type*} [CompleteLattice γ]
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] (f : α → β → γ) :
    (⨅ (x : α) (y : β) (_ : P x y), f x y) = ⨅ (x : α) (y : β), if P x y then f x y else ⊤ := by
  refine iInf_congr fun x ↦ iInf_congr fun y ↦ ?_
  by_cases hxy : P x y
  · rw [iInf_pos hxy, ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
  · rw [iInf_neg hxy, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]

private lemma iInf_prod_prop_eq_subtype {α β γ : Type*} [CompleteLattice γ]
    (P : α → β → Prop) (f : α → β → γ) :
    (⨅ (x : α) (y : β) (_ : P x y), f x y) =
      ⨅ q : {q : α × β // P q.1 q.2}, f q.1.1 q.1.2 := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun ⟨⟨x, y⟩, hxy⟩ ↦ iInf_le_of_le x (iInf_le_of_le y (iInf_le _ hxy))
  · exact le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun hxy ↦
      iInf_le (fun q : {q : α × β // P q.1 q.2} ↦ f q.1.1 q.1.2) ⟨(x, y), hxy⟩

section

variable {n m p : ℕ}
  (f_d : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))

/-! ### Receding horizon MPC problem -/

/-- Feasibility predicate for the receding horizon MPC optimization problem over timesteps
`k, ..., N - 1`. -/
def recedingHorizonFeasible (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  x k = x_init ∧ ∀ i ∈ Finset.Ico k N, x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0

/-- Definitional unfolding of `recedingHorizonFeasible`. -/
theorem recedingHorizonFeasible_def (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonFeasible f_d g k N x_init = fun x u ↦
      x k = x_init ∧ ∀ i ∈ Finset.Ico k N, x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0 :=
  (rfl)

/-- Characterization of `recedingHorizonFeasible` in simp-normal form. -/
@[simp]
theorem recedingHorizonFeasible_iff (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    recedingHorizonFeasible f_d g k N x_init x u ↔
      x k = x_init ∧ ∀ i, k ≤ i → i < N → x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0 := by
  simp [recedingHorizonFeasible, Finset.mem_Ico]

/-- When `0 < N`, `recedingHorizonFeasible` ranges over `k ≤ i ≤ N - 1`. -/
theorem recedingHorizonFeasible_iff_le_sub_one {k N : ℕ} (hN : 0 < N)
    (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    recedingHorizonFeasible f_d g k N x_init x u ↔
      x k = x_init ∧ ∀ i, k ≤ i → i ≤ N - 1 →
        x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0 := by
  rw [recedingHorizonFeasible_iff]
  constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, fun i hi₁ hi₂ ↦ h i hi₁ (by omega)⟩

/-- When `N ≤ k`, `Finset.Ico k N` is empty and feasibility reduces to `x k = x_init`. -/
theorem recedingHorizonFeasible_iff_of_le {k N : ℕ} (hkN : N ≤ k)
    (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    recedingHorizonFeasible f_d g k N x_init x u ↔ x k = x_init := by
  simp [Finset.Ico_eq_empty_of_le hkN, recedingHorizonFeasible]

/-- Objective sum `∑ i ∈ Finset.Ico k N, ℓ (x i, u i)` for the receding horizon MPC problem. -/
def recedingHorizonObjective (k N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i ∈ Finset.Ico k N, ℓ (x i, u i)

/-- Definitional unfolding of `recedingHorizonObjective`. -/
theorem recedingHorizonObjective_def (k N : ℕ) :
    recedingHorizonObjective ℓ k N = fun x u ↦ ∑ i ∈ Finset.Ico k N, ℓ (x i, u i) := (rfl)

/-- Pointwise evaluation of `recedingHorizonObjective`. -/
@[simp]
theorem recedingHorizonObjective_apply (k N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    recedingHorizonObjective ℓ k N x u = ∑ i ∈ Finset.Ico k N, ℓ (x i, u i) := (rfl)

/-- Extended-real optimal value of the receding horizon MPC optimization problem over timesteps
`k, ..., N - 1`, returning `⊤` when infeasible. -/
noncomputable def recedingHorizonValue (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (_ : recedingHorizonFeasible f_d g k N x_init x u),
    (recedingHorizonObjective ℓ k N x u : EReal)

/-- Definitional unfolding of `recedingHorizonValue`. -/
theorem recedingHorizonValue_def (k N : ℕ) :
    recedingHorizonValue f_d ℓ g k N = fun x_init ↦
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (_ : recedingHorizonFeasible f_d g k N x_init x u),
        (recedingHorizonObjective ℓ k N x u : EReal) := (rfl)

/-- Pointwise evaluation of `recedingHorizonValue`. -/
theorem recedingHorizonValue_apply (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k N x_init =
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (_ : recedingHorizonFeasible f_d g k N x_init x u),
        (recedingHorizonObjective ℓ k N x u : EReal) := (rfl)

/-- Equivalent `if ... then ... else ⊤` infimum formulation of `recedingHorizonValue`. -/
theorem recedingHorizonValue_eq_iInf_ite (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    [∀ x u, Decidable (recedingHorizonFeasible f_d g k N x_init x u)] :
    recedingHorizonValue f_d ℓ g k N x_init =
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)),
        if recedingHorizonFeasible f_d g k N x_init x u then
          (recedingHorizonObjective ℓ k N x u : EReal)
        else ⊤ :=
  iInf_prod_prop_eq_ite _ _

/-- Equivalent subtype-infimum formulation of `recedingHorizonValue`. -/
theorem recedingHorizonValue_eq_iInf_subtype (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k N x_init =
      ⨅ q : {q : (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → EuclideanSpace ℝ (Fin m)) //
          recedingHorizonFeasible f_d g k N x_init q.1 q.2},
        (recedingHorizonObjective ℓ k N q.1.1 q.1.2 : EReal) :=
  iInf_prod_prop_eq_subtype _ _

/-- Every feasible trajectory gives an upper bound on `recedingHorizonValue`. -/
theorem recedingHorizonValue_le_of_feasible {k N : ℕ} {x_init : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (h : recedingHorizonFeasible f_d g k N x_init x u) :
    recedingHorizonValue f_d ℓ g k N x_init ≤ (recedingHorizonObjective ℓ k N x u : EReal) :=
  iInf_le_of_le x (iInf_le_of_le u (iInf_le _ h))

/-- Lower-bound characterization for `recedingHorizonValue`. -/
theorem le_recedingHorizonValue_iff (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) (a : EReal) :
    a ≤ recedingHorizonValue f_d ℓ g k N x_init ↔
      ∀ x u, recedingHorizonFeasible f_d g k N x_init x u →
        a ≤ (recedingHorizonObjective ℓ k N x u : EReal) := by
  simp [recedingHorizonValue_apply, le_iInf_iff]

/-- `recedingHorizonValue` equals `⊤` if and only if no feasible trajectory exists. -/
theorem recedingHorizonValue_eq_top_iff (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k N x_init = ⊤ ↔
      ¬ ∃ x u, recedingHorizonFeasible f_d g k N x_init x u := by
  constructor
  · rintro htop ⟨x, u, hfeas⟩
    have hle := recedingHorizonValue_le_of_feasible f_d ℓ g hfeas
    rw [htop] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  · intro hno
    rw [recedingHorizonValue_apply]
    exact iInf_eq_top.mpr fun x ↦ iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun h ↦
      False.elim (hno ⟨x, u, h⟩)

/-- When `N ≤ k`, the receding horizon MPC problem is trivially feasible with optimal value `0`. -/
theorem recedingHorizonValue_of_le {k N : ℕ} (hkN : N ≤ k) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k N x_init = 0 := by
  refine le_antisymm ?_ ?_
  · have hfeas : recedingHorizonFeasible f_d g k N x_init (fun _ ↦ x_init) (fun _ ↦ 0) :=
      (recedingHorizonFeasible_iff_of_le f_d g hkN x_init _ _).mpr rfl
    simpa [Finset.Ico_eq_empty_of_le hkN] using recedingHorizonValue_le_of_feasible f_d ℓ g hfeas
  · rw [le_recedingHorizonValue_iff]
    intro x u _
    simp [Finset.Ico_eq_empty_of_le hkN]

/-! ### Moving horizon MPC problem -/

/-- Feasibility predicate for the moving horizon MPC optimization problem over timesteps
`k, ..., k + N - 1`. -/
def movingHorizonFeasible (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  x k = x_init ∧ ∀ i ∈ Finset.Ico k (k + N), x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0

/-- Definitional unfolding of `movingHorizonFeasible`. -/
theorem movingHorizonFeasible_def (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonFeasible f_d g k N x_init = fun x u ↦
      x k = x_init ∧
        ∀ i ∈ Finset.Ico k (k + N), x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0 :=
  (rfl)

/-- Characterization of `movingHorizonFeasible` in simp-normal form. -/
@[simp]
theorem movingHorizonFeasible_iff (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    movingHorizonFeasible f_d g k N x_init x u ↔
      x k = x_init ∧
        ∀ i, k ≤ i → i < k + N → x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0 := by
  simp [movingHorizonFeasible, Finset.mem_Ico]

/-- Equivalence between `movingHorizonFeasible` and `recedingHorizonFeasible` at endpoint
`k + N`. -/
theorem movingHorizonFeasible_iff_recedingHorizonFeasible (k N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    movingHorizonFeasible f_d g k N x_init x u ↔
      recedingHorizonFeasible f_d g k (k + N) x_init x u :=
  Iff.rfl

/-- When `0 < N`, `movingHorizonFeasible` ranges over `k ≤ i ≤ k + N - 1`. -/
theorem movingHorizonFeasible_iff_le_sub_one (k : ℕ) {N : ℕ} (hN : 0 < N)
    (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    movingHorizonFeasible f_d g k N x_init x u ↔
      x k = x_init ∧ ∀ i, k ≤ i → i ≤ k + N - 1 →
        x (i + 1) = f_d (x i, u i) ∧ g (x i, u i) ≤ 0 :=
  recedingHorizonFeasible_iff_le_sub_one f_d g (by omega) x_init x u

/-- Objective sum `∑ i ∈ Finset.Ico k (k + N), ℓ (x i, u i)` for the moving horizon MPC
problem. -/
def movingHorizonObjective (k N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i ∈ Finset.Ico k (k + N), ℓ (x i, u i)

/-- Definitional unfolding of `movingHorizonObjective`. -/
theorem movingHorizonObjective_def (k N : ℕ) :
    movingHorizonObjective ℓ k N = fun x u ↦ ∑ i ∈ Finset.Ico k (k + N), ℓ (x i, u i) := (rfl)

/-- Pointwise evaluation of `movingHorizonObjective`. -/
@[simp]
theorem movingHorizonObjective_apply (k N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    movingHorizonObjective ℓ k N x u = ∑ i ∈ Finset.Ico k (k + N), ℓ (x i, u i) := (rfl)

/-- Extended-real optimal value of the moving horizon MPC optimization problem over timesteps
`k, ..., k + N - 1`, returning `⊤` when infeasible. -/
noncomputable def movingHorizonValue (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (_ : movingHorizonFeasible f_d g k N x_init x u),
    (movingHorizonObjective ℓ k N x u : EReal)

/-- Definitional unfolding of `movingHorizonValue`. -/
theorem movingHorizonValue_def (k N : ℕ) :
    movingHorizonValue f_d ℓ g k N = fun x_init ↦
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (_ : movingHorizonFeasible f_d g k N x_init x u),
        (movingHorizonObjective ℓ k N x u : EReal) := (rfl)

/-- Pointwise evaluation of `movingHorizonValue`. -/
theorem movingHorizonValue_apply (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonValue f_d ℓ g k N x_init =
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (_ : movingHorizonFeasible f_d g k N x_init x u),
        (movingHorizonObjective ℓ k N x u : EReal) := (rfl)

/-- Equivalent `if ... then ... else ⊤` infimum formulation of `movingHorizonValue`. -/
theorem movingHorizonValue_eq_iInf_ite (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    [∀ x u, Decidable (movingHorizonFeasible f_d g k N x_init x u)] :
    movingHorizonValue f_d ℓ g k N x_init =
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)),
        if movingHorizonFeasible f_d g k N x_init x u then
          (movingHorizonObjective ℓ k N x u : EReal)
        else ⊤ :=
  iInf_prod_prop_eq_ite _ _

/-- Equivalent subtype-infimum formulation of `movingHorizonValue`. -/
theorem movingHorizonValue_eq_iInf_subtype (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonValue f_d ℓ g k N x_init =
      ⨅ q : {q : (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → EuclideanSpace ℝ (Fin m)) //
          movingHorizonFeasible f_d g k N x_init q.1 q.2},
        (movingHorizonObjective ℓ k N q.1.1 q.1.2 : EReal) :=
  iInf_prod_prop_eq_subtype _ _

/-- The receding horizon MPC value from `k` to `k + N` equals the moving horizon MPC value at
horizon `N` starting at timestep `k`. -/
theorem recedingHorizonValue_eq_movingHorizonValue (k N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k (k + N) x_init = movingHorizonValue f_d ℓ g k N x_init := by
  rw [recedingHorizonValue_apply, movingHorizonValue_apply]
  refine le_antisymm ?_ ?_ <;> refine le_iInf₂ fun x u ↦ le_iInf fun h ↦ ?_
  · exact iInf_le_of_le x (iInf_le_of_le u
      (iInf_le _ ((movingHorizonFeasible_iff_recedingHorizonFeasible f_d g k N x_init x u).mp h)))
  · exact iInf_le_of_le x (iInf_le_of_le u
      (iInf_le _ ((movingHorizonFeasible_iff_recedingHorizonFeasible f_d g k N x_init x u).mpr h)))

/-- Rephrasing `recedingHorizonValue_eq_movingHorizonValue` with `N_end = k + N`. -/
theorem recedingHorizonValue_eq_movingHorizonValue_of_eq {k N N_end : ℕ} (hN : N_end = k + N)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k N_end x_init = movingHorizonValue f_d ℓ g k N x_init := by
  subst hN
  exact recedingHorizonValue_eq_movingHorizonValue f_d ℓ g k N x_init

/-- For any `k ≤ N_end`, the receding horizon MPC value from `k` to `N_end` equals the moving
horizon MPC value with horizon `N_end - k`. -/
theorem recedingHorizonValue_eq_movingHorizonValue_of_le {k N_end : ℕ} (hkN : k ≤ N_end)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k N_end x_init =
      movingHorizonValue f_d ℓ g k (N_end - k) x_init :=
  recedingHorizonValue_eq_movingHorizonValue_of_eq f_d ℓ g (Nat.add_sub_of_le hkN).symm x_init

/-- A zero-step moving horizon MPC problem has optimal value `0`. -/
@[simp]
theorem movingHorizonValue_zero (k : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonValue f_d ℓ g k 0 x_init = 0 :=
  recedingHorizonValue_of_le f_d ℓ g (by omega) x_init

/-! ### Finite-horizon `Fin`-indexed MPC formulation and trajectory rollout -/

/-- Feasibility predicate for a `Fin`-indexed `N`-step MPC trajectory `(x, u)` starting at
`x_init`. -/
def mpcTrajectoryFeasible (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) : Prop :=
  x 0 = x_init ∧ ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i) ∧ g (x i.castSucc, u i) ≤ 0

/-- Definitional unfolding of `mpcTrajectoryFeasible`. -/
theorem mpcTrajectoryFeasible_def (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcTrajectoryFeasible f_d g N x_init = fun x u ↦
      x 0 = x_init ∧
        ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i) ∧ g (x i.castSucc, u i) ≤ 0 :=
  (rfl)

/-- Pointwise characterization of `mpcTrajectoryFeasible`. -/
@[simp]
theorem mpcTrajectoryFeasible_iff (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    mpcTrajectoryFeasible f_d g N x_init x u ↔
      x 0 = x_init ∧ ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i) ∧ g (x i.castSucc, u i) ≤ 0 :=
  Iff.rfl

/-- Objective sum `∑ i : Fin N, ℓ (x i.castSucc, u i)` for the `Fin`-indexed `N`-step MPC
problem. -/
def mpcHorizonObjective (N : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin N, ℓ (x i.castSucc, u i)

/-- Definitional unfolding of `mpcHorizonObjective`. -/
theorem mpcHorizonObjective_def (N : ℕ) :
    mpcHorizonObjective ℓ N = fun x u ↦ ∑ i : Fin N, ℓ (x i.castSucc, u i) := (rfl)

/-- Pointwise evaluation of `mpcHorizonObjective`. -/
@[simp]
theorem mpcHorizonObjective_apply (N : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    mpcHorizonObjective ℓ N x u = ∑ i : Fin N, ℓ (x i.castSucc, u i) := (rfl)

/-- Extended-real optimal value of the `Fin`-indexed `N`-step MPC problem starting at `x_init`. -/
noncomputable def mpcHorizonValue (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (_ : mpcTrajectoryFeasible f_d g N x_init x u),
    (mpcHorizonObjective ℓ N x u : EReal)

/-- Definitional unfolding of `mpcHorizonValue`. -/
theorem mpcHorizonValue_def (N : ℕ) :
    mpcHorizonValue f_d ℓ g N = fun x_init ↦
      ⨅ (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
        (_ : mpcTrajectoryFeasible f_d g N x_init x u),
        (mpcHorizonObjective ℓ N x u : EReal) := (rfl)

/-- Pointwise evaluation of `mpcHorizonValue`. -/
theorem mpcHorizonValue_apply (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcHorizonValue f_d ℓ g N x_init =
      ⨅ (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
        (_ : mpcTrajectoryFeasible f_d g N x_init x u),
        (mpcHorizonObjective ℓ N x u : EReal) := (rfl)

/-- Equivalent `if ... then ... else ⊤` infimum formulation of `mpcHorizonValue`. -/
theorem mpcHorizonValue_eq_iInf_ite (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    [∀ x u, Decidable (mpcTrajectoryFeasible f_d g N x_init x u)] :
    mpcHorizonValue f_d ℓ g N x_init =
      ⨅ (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)),
        if mpcTrajectoryFeasible f_d g N x_init x u then
          (mpcHorizonObjective ℓ N x u : EReal)
        else ⊤ :=
  iInf_prod_prop_eq_ite _ _

/-- Equivalent subtype-infimum formulation of `mpcHorizonValue`. -/
theorem mpcHorizonValue_eq_iInf_subtype (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcHorizonValue f_d ℓ g N x_init =
      ⨅ q : {q : (Fin (N + 1) → EuclideanSpace ℝ (Fin n)) ×
          (Fin N → EuclideanSpace ℝ (Fin m)) //
          mpcTrajectoryFeasible f_d g N x_init q.1 q.2},
        (mpcHorizonObjective ℓ N q.1.1 q.1.2 : EReal) :=
  iInf_prod_prop_eq_subtype _ _

/-- Every feasible `Fin`-indexed trajectory gives an upper bound on `mpcHorizonValue`. -/
theorem mpcHorizonValue_le_of_feasible {N : ℕ} {x_init : EuclideanSpace ℝ (Fin n)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {u : Fin N → EuclideanSpace ℝ (Fin m)}
    (h : mpcTrajectoryFeasible f_d g N x_init x u) :
    mpcHorizonValue f_d ℓ g N x_init ≤ (mpcHorizonObjective ℓ N x u : EReal) :=
  iInf_le_of_le x (iInf_le_of_le u (iInf_le _ h))

/-- Exact equivalence between the moving horizon `ℕ`-indexed MPC problem starting at `k` and the
`Fin`-indexed `N`-step MPC problem. -/
theorem movingHorizonValue_eq_mpcHorizonValue (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonValue f_d ℓ g k N x_init = mpcHorizonValue f_d ℓ g N x_init := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x u ↦ le_iInf fun hfeas ↦ ?_
    let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
      if hj : j - k < N + 1 then x ⟨j - k, hj⟩ else 0
    let u' : ℕ → EuclideanSpace ℝ (Fin m) := fun j ↦
      if hj : j - k < N then u ⟨j - k, hj⟩ else 0
    have hx' : movingHorizonFeasible f_d g k N x_init x' u' := by
      refine (movingHorizonFeasible_iff f_d g k N x_init x' u').mpr ⟨?_, fun i hik hiN ↦ ?_⟩
      · have h0 : k - k < N + 1 := by omega
        have hk0 : (⟨k - k, h0⟩ : Fin (N + 1)) = 0 := by ext; simp
        simp only [x', h0, ↓reduceDIte, hk0]
        exact hfeas.1
      · have hikN : i - k < N := by omega
        have hi1 : i + 1 - k < N + 1 := by omega
        have hi0 : i - k < N + 1 := by omega
        have hstep := hfeas.2 ⟨i - k, hikN⟩
        have hcast : (⟨i - k, hikN⟩ : Fin N).castSucc = ⟨i - k, hi0⟩ := rfl
        have hsucc : (⟨i - k, hikN⟩ : Fin N).succ = ⟨i + 1 - k, hi1⟩ := by
          ext; simp only [Fin.val_succ]; omega
        simp only [x', u', hi1, hi0, hikN, ↓reduceDIte]
        rw [← hcast, ← hsucc]
        exact hstep
    have hobj : movingHorizonObjective ℓ k N x' u' = mpcHorizonObjective ℓ N x u := by
      simp only [movingHorizonObjective_apply, mpcHorizonObjective_apply]
      refine Finset.sum_bij' (fun i hi ↦ ⟨i - k, by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun j _ ↦ k + j.1) (fun _ _ ↦ by simp) (fun j _ ↦ by rw [Finset.mem_Ico]; omega)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi; dsimp only; omega)
        (fun j _ ↦ by ext; simp) fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hi0 : i - k < N + 1 := by omega
      have hiN : i - k < N := by omega
      simp only [x', u', hi0, hiN, ↓reduceDIte]
      rfl
    calc
      movingHorizonValue f_d ℓ g k N x_init
          ≤ (movingHorizonObjective ℓ k N x' u' : EReal) :=
            iInf_le_of_le x' (iInf_le_of_le u' (iInf_le _ hx'))
      _ = (mpcHorizonObjective ℓ N x u : EReal) := by rw [hobj]
  · refine le_iInf₂ fun x u ↦ le_iInf fun hfeas ↦ ?_
    let x' : Fin (N + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ x (k + j.1)
    let u' : Fin N → EuclideanSpace ℝ (Fin m) := fun j ↦ u (k + j.1)
    have hx' : mpcTrajectoryFeasible f_d g N x_init x' u' := by
      refine ⟨by simpa [x'] using hfeas.1, fun j ↦ ?_⟩
      have hmem : k + j.1 ∈ Finset.Ico k (k + N) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simpa [x', u', Fin.val_succ, Fin.val_castSucc, add_assoc] using hfeas.2 (k + j.1) hmem
    have hobj : mpcHorizonObjective ℓ N x' u' = movingHorizonObjective ℓ k N x u := by
      simp only [mpcHorizonObjective_apply, movingHorizonObjective_apply]
      refine Finset.sum_bij' (fun j _ ↦ k + j.1)
        (fun i hi ↦ ⟨i - k, by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun j _ ↦ by rw [Finset.mem_Ico]; omega) (fun _ _ ↦ by simp)
        (fun j _ ↦ by ext; simp) (fun i hi ↦ by rw [Finset.mem_Ico] at hi; dsimp only; omega)
        fun j _ ↦ by simp [x', u']
    calc
      mpcHorizonValue f_d ℓ g N x_init
          ≤ (mpcHorizonObjective ℓ N x' u' : EReal) := mpcHorizonValue_le_of_feasible f_d ℓ g hx'
      _ = (movingHorizonObjective ℓ k N x u : EReal) := by rw [hobj]

/-- Exact equivalence between the receding horizon MPC problem from `k` to `k + N` and the
`Fin`-indexed `N`-step MPC problem. -/
theorem recedingHorizonValue_eq_mpcHorizonValue (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k (k + N) x_init = mpcHorizonValue f_d ℓ g N x_init :=
  (recedingHorizonValue_eq_movingHorizonValue f_d ℓ g k N x_init).trans
    (movingHorizonValue_eq_mpcHorizonValue f_d ℓ g k N x_init)

/-- Time-shift invariance of `movingHorizonValue`: the optimal value depends only on the horizon
length `N` and initial state `x_init`. -/
theorem movingHorizonValue_shift (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonValue f_d ℓ g k N x_init = movingHorizonValue f_d ℓ g 0 N x_init := by
  rw [movingHorizonValue_eq_mpcHorizonValue, movingHorizonValue_eq_mpcHorizonValue]

/-- A zero-step `Fin`-indexed MPC problem has optimal value `0`. -/
@[simp]
theorem mpcHorizonValue_zero (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcHorizonValue f_d ℓ g 0 x_init = 0 := by
  rw [← movingHorizonValue_eq_mpcHorizonValue f_d ℓ g 0 0 x_init, movingHorizonValue_zero]

/-- Deterministic state trajectory rolled out from initial state `x_init` under discrete dynamics
`f_d` and control sequence `u : Fin N → EuclideanSpace ℝ (Fin m)`. -/
def rolloutState {N : ℕ} (x_init : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) : Fin (N + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction x_init (fun i x_i ↦ f_d (x_i, u i))

/-- Definitional unfolding of `rolloutState`. -/
theorem rolloutState_def {N : ℕ} (x_init : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    rolloutState f_d x_init u = Fin.induction x_init (fun i x_i ↦ f_d (x_i, u i)) := (rfl)

/-- The initial state of `rolloutState f_d x_init u` at timestep `0` is `x_init`. -/
@[simp]
theorem rolloutState_zero {N : ℕ} (x_init : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    rolloutState f_d x_init u 0 = x_init :=
  Fin.induction_zero _ _

/-- The successor state of `rolloutState f_d x_init u` satisfies the discrete dynamics. -/
@[simp]
theorem rolloutState_succ {N : ℕ} (x_init : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    rolloutState f_d x_init u i.succ = f_d (rolloutState f_d x_init u i.castSucc, u i) :=
  Fin.induction_succ _ _ i

/-- Any state trajectory satisfying the initial condition and discrete dynamics agrees uniquely
with `rolloutState`. -/
theorem eq_rolloutState_of_dynamics {f_d : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)} {N : ℕ} {x_init : EuclideanSpace ℝ (Fin n)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {u : Fin N → EuclideanSpace ℝ (Fin m)}
    (hx0 : x 0 = x_init) (hstep : ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i)) :
    x = rolloutState f_d x_init u := by
  funext j
  induction j using Fin.induction with
  | zero => simpa using hx0
  | succ i ih => simp [hstep i, ih]

/-- Characterization of `mpcTrajectoryFeasible` via `rolloutState`: the state trajectory `x` is
uniquely determined by `u` and `x_init`. -/
theorem mpcTrajectoryFeasible_iff_eq_rolloutState {N : ℕ} (x_init : EuclideanSpace ℝ (Fin n))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    mpcTrajectoryFeasible f_d g N x_init x u ↔
      x = rolloutState f_d x_init u ∧
        ∀ i : Fin N, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0 := by
  constructor
  · rintro ⟨hx0, hstep⟩
    have hxeq := eq_rolloutState_of_dynamics hx0 fun i ↦ (hstep i).1
    exact ⟨hxeq, fun i ↦ by simpa [hxeq] using (hstep i).2⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨rolloutState_zero f_d x_init u, fun i ↦ ⟨rolloutState_succ f_d x_init u i, hg i⟩⟩

/-- Feasibility of the rolled-out trajectory reduces purely to stage constraints along the
rollout. -/
theorem mpcTrajectoryFeasible_rolloutState_iff {N : ℕ} (x_init : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    mpcTrajectoryFeasible f_d g N x_init (rolloutState f_d x_init u) u ↔
      ∀ i : Fin N, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0 := by
  rw [mpcTrajectoryFeasible_iff_eq_rolloutState]
  simp

/-- Reduction of the joint state-and-control infimum in `mpcHorizonValue` to an infimum over
control sequences `u : Fin N → EuclideanSpace ℝ (Fin m)` alone. -/
theorem mpcHorizonValue_eq_iInf_controls (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcHorizonValue f_d ℓ g N x_init =
      ⨅ (u : Fin N → EuclideanSpace ℝ (Fin m))
        (_ : ∀ i : Fin N, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0),
        (mpcHorizonObjective ℓ N (rolloutState f_d x_init u) u : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    exact mpcHorizonValue_le_of_feasible f_d ℓ g
      ((mpcTrajectoryFeasible_rolloutState_iff f_d g x_init u).mpr hu)
  · refine le_iInf₂ fun x u ↦ le_iInf fun hfeas ↦ ?_
    obtain ⟨rfl, hu⟩ := (mpcTrajectoryFeasible_iff_eq_rolloutState f_d g x_init x u).mp hfeas
    exact iInf_le_of_le u (iInf_le _ hu)

/-- Equivalent `if ... then ... else ⊤` control-infimum formulation of `mpcHorizonValue`. -/
theorem mpcHorizonValue_eq_iInf_controls_ite (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    [∀ u : Fin N → EuclideanSpace ℝ (Fin m),
      Decidable (∀ i : Fin N, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0)] :
    mpcHorizonValue f_d ℓ g N x_init =
      ⨅ u : Fin N → EuclideanSpace ℝ (Fin m),
        if ∀ i : Fin N, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0 then
          (mpcHorizonObjective ℓ N (rolloutState f_d x_init u) u : EReal)
        else ⊤ :=
  (mpcHorizonValue_eq_iInf_controls f_d ℓ g N x_init).trans (iInf_prop_eq_ite _ _)

/-- Equivalent subtype-infimum over feasible control sequences for `mpcHorizonValue`. -/
theorem mpcHorizonValue_eq_iInf_controls_subtype (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcHorizonValue f_d ℓ g N x_init =
      ⨅ u : {u : Fin N → EuclideanSpace ℝ (Fin m) //
          ∀ i : Fin N, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0},
        (mpcHorizonObjective ℓ N (rolloutState f_d x_init u.1) u.1 : EReal) :=
  (mpcHorizonValue_eq_iInf_controls f_d ℓ g N x_init).trans (iInf_prop_eq_subtype _ _)

/-! ### Single-stage MPC subproblem -/

/-- Feasibility predicate for the single-stage MPC subproblem at current state `x_i`, next state
`x_next`, and control input `u_i`. -/
def mpcSubproblemFeasible (x_i x_next : EuclideanSpace ℝ (Fin n))
    (u_i : EuclideanSpace ℝ (Fin m)) : Prop :=
  x_next = f_d (x_i, u_i) ∧ g (x_i, u_i) ≤ 0

/-- Definitional unfolding of `mpcSubproblemFeasible`. -/
theorem mpcSubproblemFeasible_def (x_i : EuclideanSpace ℝ (Fin n)) :
    mpcSubproblemFeasible f_d g x_i = fun x_next u_i ↦
      x_next = f_d (x_i, u_i) ∧ g (x_i, u_i) ≤ 0 := (rfl)

/-- Pointwise characterization of `mpcSubproblemFeasible`. -/
@[simp]
theorem mpcSubproblemFeasible_iff (x_i x_next : EuclideanSpace ℝ (Fin n))
    (u_i : EuclideanSpace ℝ (Fin m)) :
    mpcSubproblemFeasible f_d g x_i x_next u_i ↔
      x_next = f_d (x_i, u_i) ∧ g (x_i, u_i) ≤ 0 := Iff.rfl

/-- Extended-real step objective of the single-stage MPC subproblem as a function of control `u_i`,
current state `x_i`, and next state `x_next`. -/
noncomputable def mpcSubproblemStepCost (u_i : EuclideanSpace ℝ (Fin m))
    (x_i x_next : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ (_ : mpcSubproblemFeasible f_d g x_i x_next u_i), (ℓ (x_i, u_i) : EReal)

/-- Definitional unfolding of `mpcSubproblemStepCost`. -/
theorem mpcSubproblemStepCost_def (u_i : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    mpcSubproblemStepCost f_d ℓ g u_i x_i = fun x_next ↦
      ⨅ (_ : mpcSubproblemFeasible f_d g x_i x_next u_i), (ℓ (x_i, u_i) : EReal) := (rfl)

/-- Pointwise evaluation of `mpcSubproblemStepCost`. -/
theorem mpcSubproblemStepCost_apply (u_i : EuclideanSpace ℝ (Fin m))
    (x_i x_next : EuclideanSpace ℝ (Fin n)) :
    mpcSubproblemStepCost f_d ℓ g u_i x_i x_next =
      ⨅ (_ : mpcSubproblemFeasible f_d g x_i x_next u_i), (ℓ (x_i, u_i) : EReal) := (rfl)

/-- Evaluation of `mpcSubproblemStepCost` in `if ... then ... else ⊤` form. -/
theorem mpcSubproblemStepCost_eq_ite (u_i : EuclideanSpace ℝ (Fin m))
    (x_i x_next : EuclideanSpace ℝ (Fin n))
    [Decidable (mpcSubproblemFeasible f_d g x_i x_next u_i)] :
    mpcSubproblemStepCost f_d ℓ g u_i x_i x_next =
      if mpcSubproblemFeasible f_d g x_i x_next u_i then (ℓ (x_i, u_i) : EReal) else ⊤ := by
  by_cases h : mpcSubproblemFeasible f_d g x_i x_next u_i
  · rw [mpcSubproblemStepCost_apply, iInf_pos h, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · rw [mpcSubproblemStepCost_apply, iInf_neg h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Extended-real optimal value of the single-stage MPC subproblem parameterized by `x_i`. -/
noncomputable def mpcSubproblemValue (x_i : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ (x_next : EuclideanSpace ℝ (Fin n)) (u_i : EuclideanSpace ℝ (Fin m)),
    mpcSubproblemStepCost f_d ℓ g u_i x_i x_next

/-- Definitional unfolding of `mpcSubproblemValue`. -/
theorem mpcSubproblemValue_def :
    mpcSubproblemValue f_d ℓ g = fun x_i ↦
      ⨅ (x_next : EuclideanSpace ℝ (Fin n)) (u_i : EuclideanSpace ℝ (Fin m)),
        mpcSubproblemStepCost f_d ℓ g u_i x_i x_next := (rfl)

/-- Pointwise evaluation of `mpcSubproblemValue`. -/
theorem mpcSubproblemValue_apply (x_i : EuclideanSpace ℝ (Fin n)) :
    mpcSubproblemValue f_d ℓ g x_i =
      ⨅ (x_next : EuclideanSpace ℝ (Fin n)) (u_i : EuclideanSpace ℝ (Fin m))
        (_ : mpcSubproblemFeasible f_d g x_i x_next u_i), (ℓ (x_i, u_i) : EReal) := (rfl)

/-- Reduction of `mpcSubproblemValue` to an infimum over single-stage controls `u_i`. -/
theorem mpcSubproblemValue_eq_iInf_control (x_i : EuclideanSpace ℝ (Fin n)) :
    mpcSubproblemValue f_d ℓ g x_i =
      ⨅ (u_i : EuclideanSpace ℝ (Fin m)) (_ : g (x_i, u_i) ≤ 0), (ℓ (x_i, u_i) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u_i ↦ le_iInf fun hg ↦ ?_
    exact iInf_le_of_le (f_d (x_i, u_i)) (iInf_le_of_le u_i (iInf_le _ ⟨rfl, hg⟩))
  · refine le_iInf₂ fun x_next u_i ↦ le_iInf fun hfeas ↦ ?_
    exact iInf_le_of_le u_i (iInf_le _ hfeas.2)

/-- Equivalent `if ... then ... else ⊤` control-infimum formulation of `mpcSubproblemValue`. -/
theorem mpcSubproblemValue_eq_iInf_control_ite (x_i : EuclideanSpace ℝ (Fin n))
    [∀ u_i, Decidable (g (x_i, u_i) ≤ 0)] :
    mpcSubproblemValue f_d ℓ g x_i =
      ⨅ u_i : EuclideanSpace ℝ (Fin m),
        if g (x_i, u_i) ≤ 0 then (ℓ (x_i, u_i) : EReal) else ⊤ :=
  (mpcSubproblemValue_eq_iInf_control f_d ℓ g x_i).trans (iInf_prop_eq_ite _ _)

/-- A single-stage MPC subproblem is infeasible if and only if its optimal value is `⊤`. -/
theorem mpcSubproblemValue_eq_top_iff (x_i : EuclideanSpace ℝ (Fin n)) :
    mpcSubproblemValue f_d ℓ g x_i = ⊤ ↔ ¬ ∃ u_i, g (x_i, u_i) ≤ 0 := by
  rw [mpcSubproblemValue_eq_iInf_control]
  constructor
  · rintro htop ⟨u_i, hg⟩
    have hle : (⨅ (u_i : EuclideanSpace ℝ (Fin m)) (_ : g (x_i, u_i) ≤ 0),
        (ℓ (x_i, u_i) : EReal)) ≤ (ℓ (x_i, u_i) : EReal) :=
      iInf_le_of_le u_i (iInf_le _ hg)
    rw [htop] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  · intro hno
    exact iInf_eq_top.mpr fun u_i ↦ iInf_eq_top.mpr fun hg ↦ False.elim (hno ⟨u_i, hg⟩)

/-- A horizon-`1` `Fin`-indexed MPC problem equals the single-stage MPC subproblem. -/
theorem mpcHorizonValue_one (x_init : EuclideanSpace ℝ (Fin n)) :
    mpcHorizonValue f_d ℓ g 1 x_init = mpcSubproblemValue f_d ℓ g x_init := by
  rw [mpcHorizonValue_eq_iInf_controls, mpcSubproblemValue_eq_iInf_control]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u_i ↦ le_iInf fun hg ↦ ?_
    let u : Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ ↦ u_i
    have hcond : ∀ i : Fin 1, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0 := by
      intro i
      fin_cases i
      simpa [u] using hg
    have hle : (⨅ (u : Fin 1 → EuclideanSpace ℝ (Fin m))
        (_ : ∀ i : Fin 1, g (rolloutState f_d x_init u i.castSucc, u i) ≤ 0),
        (mpcHorizonObjective ℓ 1 (rolloutState f_d x_init u) u : EReal)) ≤
        (mpcHorizonObjective ℓ 1 (rolloutState f_d x_init u) u : EReal) :=
      iInf_le_of_le u (iInf_le _ hcond)
    simpa [u] using hle
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    have hg : g (x_init, u 0) ≤ 0 := by simpa using hu 0
    have hle : (⨅ (u_i : EuclideanSpace ℝ (Fin m)) (_ : g (x_init, u_i) ≤ 0),
        (ℓ (x_init, u_i) : EReal)) ≤ (ℓ (x_init, u 0) : EReal) :=
      iInf_le_of_le (u 0) (iInf_le _ hg)
    simpa using hle

/-- A horizon-`1` moving horizon MPC problem equals the single-stage MPC subproblem. -/
theorem movingHorizonValue_one (k : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    movingHorizonValue f_d ℓ g k 1 x_init = mpcSubproblemValue f_d ℓ g x_init :=
  (movingHorizonValue_eq_mpcHorizonValue f_d ℓ g k 1 x_init).trans
    (mpcHorizonValue_one f_d ℓ g x_init)

/-- A one-step receding horizon MPC problem from `k` to `k + 1` equals the single-stage MPC
subproblem. -/
theorem recedingHorizonValue_add_one (k : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    recedingHorizonValue f_d ℓ g k (k + 1) x_init = mpcSubproblemValue f_d ℓ g x_init :=
  (recedingHorizonValue_eq_movingHorizonValue f_d ℓ g k 1 x_init).trans
    (movingHorizonValue_one f_d ℓ g k x_init)

end

end Papers.arxiv_2305_03820

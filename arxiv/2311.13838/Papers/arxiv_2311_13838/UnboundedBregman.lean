module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.DualStep
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Unbounded-Domain Switching Scheme and First-Argument Bregman Convexity

First half of Section 9 (`\label{sc-NoBound}`, lines 1447–1557) of Yurii Nesterov, *Primal
subgradient methods with predefined stepsizes* (`arXiv:2311.13838v1`), formalized under standard
Lean axioms. When the feasible domain `Q` is not assumed bounded, the switching subgradient scheme
combines each iterate with the initial anchor `x_0`, solves an indirect dual step-size equation,
and relies on first-argument convexity of the anchor-first Bregman distance to control scaled
Bregman differences.

## Main declarations

- `Papers.arxiv_2311_13838.IsIncreasingNonnegSeq`: strictly increasing nonnegative scaling
  sequence condition `0 ≤ γ_k < γ_{k+1}`.
- `Papers.arxiv_2311_13838.existsUnique_dualStepVal_div_eq_iff`: unique solvability
  characterization of the indirect dual step-size equation
  `φ_{y}(a / γ_{k+1}) = (1 - γ_k / γ_{k+1}) D_0`.
- `Papers.arxiv_2311_13838.activeSubgrad`,
  `Papers.arxiv_2311_13838.IsMethodSGM5Traj`: active subgradient selector and trajectory
  predicate for the switching subgradient method on possibly unbounded sets, together with
  projection and domain-membership API lemmas.
- `Papers.arxiv_2311_13838.IsFirstArgBregmanConvex`,
  `Papers.arxiv_2311_13838.SelfAdjointPosDefOp.isFirstArgBregmanConvex_quadProx`,
  `Papers.arxiv_2311_13838.negEntropy`, `Papers.arxiv_2311_13838.posSimplex`,
  `Papers.arxiv_2311_13838.nesterovBregman_negEntropy_eq_klDiv`,
  `Papers.arxiv_2311_13838.isFirstArgBregmanConvex_posSimplex_negEntropy`: first-argument
  Bregman convexity and its verification for operator-induced quadratic prox-functions and
  negative Shannon entropy (Kullback–Leibler divergence) on the open probability simplex.
- `Papers.arxiv_2311_13838.bregmanDiffSeq`,
  `Papers.arxiv_2311_13838.bregmanDiffSeq_succ_le`,
  `Papers.arxiv_2311_13838.bregman_sum_le`: scaled Bregman difference sequence, one-step growth
  inequality, and telescopic Bregman bound.

## Source correspondence

- `main.tex`, Section 9 (lines 1447–1557):
  - `\label{eq-CondG}` `(9.1)`: `IsIncreasingNonnegSeq` and monotonicity/ratio helpers.
  - `\label{eq-NStep}` `(9.2)`: `existsUnique_dualStepVal_div_eq_iff`.
  - `\label{met-SGM5}` `(9.3)`: `activeSubgrad`, `IsMethodSGM5Traj`, `IsMethodSGM5Traj.x_mem`,
    `IsMethodSGM5Traj.y_mem`.
  - `\label{eq-BConv}` `(9.4)` and `\label{ex-BConv}` (Example 5, lines 1501–1509):
    `IsFirstArgBregmanConvex`, `SelfAdjointPosDefOp.isFirstArgBregmanConvex_quadProx`,
    `negEntropy`, `posSimplex`, `nesterovBregman_negEntropy_eq_klDiv`,
    `isFirstArgBregmanConvex_posSimplex_negEntropy`.
  - `\label{lm-Change}` (Lemma 6, `(9.5)` `\label{eq-Change}`) and `\label{eq-BSum}` `(9.6)`:
    `bregmanDiffSeq`, `bregmanDiffSeq_eq_affine`, `bregmanDiffSeq_succ_le`,
    `IsMethodSGM5Traj.bregmanDiffSeq_succ_le`, `bregman_sum_le`,
    `IsMethodSGM5Traj.bregman_sum_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace Topology

/-! ### Scaling sequence `(9.1)`, indirect step equation `(9.2)`, and Method `(9.3)` -/

/-- Strictly increasing nonnegative scaling sequence condition: `0 ≤ γ k` and `γ k < γ (k + 1)`
for every index `k : ℕ`. -/
def IsIncreasingNonnegSeq (γ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 ≤ γ k ∧ γ k < γ (k + 1)

/-- Definitional equality for `IsIncreasingNonnegSeq`. -/
theorem isIncreasingNonnegSeq_def (γ : ℕ → ℝ) :
    IsIncreasingNonnegSeq γ = ∀ k : ℕ, 0 ≤ γ k ∧ γ k < γ (k + 1) := by rfl

/-- Pointwise characterization of `IsIncreasingNonnegSeq`. -/
@[simp, grind =]
theorem isIncreasingNonnegSeq_iff {γ : ℕ → ℝ} :
    IsIncreasingNonnegSeq γ ↔ ∀ k : ℕ, 0 ≤ γ k ∧ γ k < γ (k + 1) := by rfl

/-- Nonnegativity `0 ≤ γ k` of every term of an `IsIncreasingNonnegSeq` sequence. -/
theorem IsIncreasingNonnegSeq.nonneg {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) (k : ℕ) :
    0 ≤ γ k := (hγ k).1

/-- One-step strict growth `γ k < γ (k + 1)` under `IsIncreasingNonnegSeq`. -/
theorem IsIncreasingNonnegSeq.lt_succ {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) (k : ℕ) :
    γ k < γ (k + 1) := (hγ k).2

/-- Strict positivity `0 < γ (k + 1)` of every successor term under `IsIncreasingNonnegSeq`. -/
theorem IsIncreasingNonnegSeq.succ_pos {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) (k : ℕ) :
    0 < γ (k + 1) := (hγ.nonneg k).trans_lt (hγ.lt_succ k)

/-- Strict positivity `0 < γ (k + 1) - γ k` of consecutive increments. -/
theorem IsIncreasingNonnegSeq.sub_pos {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) (k : ℕ) :
    0 < γ (k + 1) - γ k := _root_.sub_pos.mpr (hγ.lt_succ k)

/-- Global strict monotonicity `StrictMono γ` under `IsIncreasingNonnegSeq`. -/
theorem IsIncreasingNonnegSeq.strictMono {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) :
    StrictMono γ := strictMono_nat_of_lt_succ hγ.lt_succ

/-- Strict positivity `0 < γ N` for all `1 ≤ N` under `IsIncreasingNonnegSeq`. -/
theorem IsIncreasingNonnegSeq.pos_of_one_le {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) {N : ℕ}
    (hN : 1 ≤ N) : 0 < γ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact hγ.succ_pos k

/-- Ratio membership `γ k / γ (k + 1) ∈ Set.Ico 0 1` under `IsIncreasingNonnegSeq`. -/
theorem IsIncreasingNonnegSeq.div_mem_Ico {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ) (k : ℕ) :
    γ k / γ (k + 1) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (hγ.nonneg k) (hγ.succ_pos k).le, (div_lt_one (hγ.succ_pos k)).mpr (hγ.lt_succ k)⟩

/-- Strict positivity `0 < 1 - γ k / γ (k + 1)` of the anchor convex weight. -/
theorem IsIncreasingNonnegSeq.one_sub_div_pos {γ : ℕ → ℝ} (hγ : IsIncreasingNonnegSeq γ)
    (k : ℕ) : 0 < 1 - γ k / γ (k + 1) :=
  _root_.sub_pos.mpr (hγ.div_mem_Ico k).2

section MethodSGM5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unique solvability characterization of the scaled indirect dual step-size equation
`dualStepVal Q d g y (a / γ (k + 1)) = (1 - γ k / γ (k + 1)) * D0`. -/
theorem existsUnique_dualStepVal_div_eq_iff {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {y : E}
    {γ : ℕ → ℝ} {D0 : ℝ} (hd : StrongConvexOn Q 1 d) (hy : y ∈ Q)
    (hdiff : DifferentiableAt ℝ d y)
    (hex : ∀ lam : ℝ, 0 ≤ lam → ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 y) Q z)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 < D0) (k : ℕ) :
    (∃! a : ℝ, 0 ≤ a ∧
        dualStepVal Q d g y (a / γ (k + 1)) = (1 - γ k / γ (k + 1)) * D0) ↔
      ∃ z ∈ Q, 0 < g (y - z) := by
  have hγ_pos := hγ.succ_pos k
  have hc_pos : 0 < (1 - γ k / γ (k + 1)) * D0 := mul_pos (hγ.one_sub_div_pos k) hD0
  rw [← existsUnique_dualStepVal_eq_iff hd hy hdiff hex hc_pos]
  constructor
  · rintro ⟨a, ⟨ha, hval⟩, ha_uniq⟩
    refine ⟨a / γ (k + 1), ⟨div_nonneg ha hγ_pos.le, hval⟩, fun lam ⟨hlam, hlam_val⟩ ↦ ?_⟩
    have heq : lam * γ (k + 1) = a := ha_uniq (lam * γ (k + 1))
      ⟨mul_nonneg hlam hγ_pos.le, by rwa [mul_div_cancel_right₀ lam hγ_pos.ne']⟩
    exact (eq_div_iff hγ_pos.ne').mpr heq
  · rintro ⟨lam, ⟨hlam, hval⟩, hlam_uniq⟩
    refine ⟨lam * γ (k + 1),
      ⟨mul_nonneg hlam hγ_pos.le, by rwa [mul_div_cancel_right₀ lam hγ_pos.ne']⟩,
      fun a ⟨ha, ha_val⟩ ↦ ?_⟩
    have heq := hlam_uniq (a / γ (k + 1)) ⟨div_nonneg ha hγ_pos.le, ha_val⟩
    exact (div_eq_iff hγ_pos.ne').mp heq

/-- Selected subgradient at test point `y`: the objective subgradient `df0 y` when `idx = none`
and the `i`-th constraint subgradient `df i y` when `idx = some i`. -/
def activeSubgrad {m : ℕ} (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E)
    (idx : Option (Fin m)) (y : E) : StrongDual ℝ E :=
  match idx with
  | none => df0 y
  | some i => df i y

/-- Definitional unfolding of `activeSubgrad`. -/
theorem activeSubgrad_def {m : ℕ} (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E)
    (idx : Option (Fin m)) (y : E) :
    activeSubgrad df0 df idx y =
      match idx with
      | none => df0 y
      | some i => df i y := by rfl

/-- Objective-step evaluation of `activeSubgrad` at `none`. -/
@[simp, grind =]
theorem activeSubgrad_none {m : ℕ} (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E)
    (y : E) : activeSubgrad df0 df none y = df0 y := by rfl

/-- Constraint-step evaluation of `activeSubgrad` at `some i`. -/
@[simp, grind =]
theorem activeSubgrad_some {m : ℕ} (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E)
    (i : Fin m) (y : E) : activeSubgrad df0 df (some i) y = df i y := by rfl

/-- Trajectory predicate for the switching subgradient method on possibly unbounded sets,
encoding anchor convex combinations `y k`, `ε`-infeasibility switching `i_seq k`, proximal
attainment on `Q`, indirect dual step-size equation, and primal proximal update `x (k + 1)`. -/
def IsMethodSGM5Traj {m : ℕ} (Q : Set E) (d : E → ℝ) (f : Fin m → E → ℝ)
    (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E) (γ : ℕ → ℝ) (D0 ε : ℝ)
    (x y : ℕ → E) (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) : Prop :=
  x 0 ∈ Q ∧
    ∀ k : ℕ,
      y k = (1 - γ k / γ (k + 1)) • x 0 + (γ k / γ (k + 1)) • x k ∧
      ((∃ i : Fin m, ε ≤ f i (y k) ∧ i_seq k = some i) ∨
        ((∀ i : Fin m, f i (y k) < ε) ∧ i_seq k = none)) ∧
      0 ≤ a k ∧
      (∃ z ∈ Q, IsMinOn (bregmanProxObj d
        ((a k / γ (k + 1)) • activeSubgrad df0 df (i_seq k) (y k)) 1 (y k)) Q z) ∧
      dualStepVal Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k) (a k / γ (k + 1)) =
        (1 - γ k / γ (k + 1)) * D0 ∧
      x (k + 1) = dualStepPoint Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k)
        (a k / γ (k + 1))

/-- Definitional equality for `IsMethodSGM5Traj`. -/
theorem isMethodSGM5Traj_def {m : ℕ} (Q : Set E) (d : E → ℝ) (f : Fin m → E → ℝ)
    (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E) (γ : ℕ → ℝ) (D0 ε : ℝ)
    (x y : ℕ → E) (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) :
    IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a =
      (x 0 ∈ Q ∧
        ∀ k : ℕ,
          y k = (1 - γ k / γ (k + 1)) • x 0 + (γ k / γ (k + 1)) • x k ∧
          ((∃ i : Fin m, ε ≤ f i (y k) ∧ i_seq k = some i) ∨
            ((∀ i : Fin m, f i (y k) < ε) ∧ i_seq k = none)) ∧
          0 ≤ a k ∧
          (∃ z ∈ Q, IsMinOn (bregmanProxObj d
            ((a k / γ (k + 1)) • activeSubgrad df0 df (i_seq k) (y k)) 1 (y k)) Q z) ∧
          dualStepVal Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k) (a k / γ (k + 1)) =
            (1 - γ k / γ (k + 1)) * D0 ∧
          x (k + 1) = dualStepPoint Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k)
            (a k / γ (k + 1))) := by rfl

/-- Logical equivalence characterization of `IsMethodSGM5Traj`. -/
@[simp, grind =]
theorem isMethodSGM5Traj_iff {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ} :
    IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a ↔
      x 0 ∈ Q ∧
        ∀ k : ℕ,
          y k = (1 - γ k / γ (k + 1)) • x 0 + (γ k / γ (k + 1)) • x k ∧
          ((∃ i : Fin m, ε ≤ f i (y k) ∧ i_seq k = some i) ∨
            ((∀ i : Fin m, f i (y k) < ε) ∧ i_seq k = none)) ∧
          0 ≤ a k ∧
          (∃ z ∈ Q, IsMinOn (bregmanProxObj d
            ((a k / γ (k + 1)) • activeSubgrad df0 df (i_seq k) (y k)) 1 (y k)) Q z) ∧
          dualStepVal Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k) (a k / γ (k + 1)) =
            (1 - γ k / γ (k + 1)) * D0 ∧
          x (k + 1) = dualStepPoint Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k)
            (a k / γ (k + 1)) := by rfl

/-- Initial anchor membership `x 0 ∈ Q` along an `IsMethodSGM5Traj` trajectory. -/
theorem IsMethodSGM5Traj.x_zero_mem {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) :
    x 0 ∈ Q := htraj.1

/-- Anchor convex-combination formula for the test point `y k` along `IsMethodSGM5Traj`. -/
theorem IsMethodSGM5Traj.y_eq {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (k : ℕ) :
    y k = (1 - γ k / γ (k + 1)) • x 0 + (γ k / γ (k + 1)) • x k := (htraj.2 k).1

/-- Switching dichotomy at iteration `k` along `IsMethodSGM5Traj`. -/
theorem IsMethodSGM5Traj.switch_or {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (k : ℕ) :
    (∃ i : Fin m, ε ≤ f i (y k) ∧ i_seq k = some i) ∨
      ((∀ i : Fin m, f i (y k) < ε) ∧ i_seq k = none) := (htraj.2 k).2.1

/-- Nonnegativity `0 ≤ a k` of the step weight at iteration `k` along `IsMethodSGM5Traj`. -/
theorem IsMethodSGM5Traj.a_nonneg {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (k : ℕ) :
    0 ≤ a k := (htraj.2 k).2.2.1

/-- Proximal minimizer attainment on `Q` at iteration `k` along `IsMethodSGM5Traj`. -/
theorem IsMethodSGM5Traj.exists_isMinOn {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (k : ℕ) :
    ∃ z ∈ Q, IsMinOn (bregmanProxObj d
      ((a k / γ (k + 1)) • activeSubgrad df0 df (i_seq k) (y k)) 1 (y k)) Q z :=
  (htraj.2 k).2.2.2.1

/-- Indirect dual step-size equation at iteration `k` along `IsMethodSGM5Traj`. -/
theorem IsMethodSGM5Traj.dualStepVal_eq {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (k : ℕ) :
    dualStepVal Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k) (a k / γ (k + 1)) =
      (1 - γ k / γ (k + 1)) * D0 := (htraj.2 k).2.2.2.2.1

/-- Primal proximal update formula for `x (k + 1)` along `IsMethodSGM5Traj`. -/
theorem IsMethodSGM5Traj.x_succ_eq {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (k : ℕ) :
    x (k + 1) = dualStepPoint Q d (activeSubgrad df0 df (i_seq k) (y k)) (y k)
      (a k / γ (k + 1)) := (htraj.2 k).2.2.2.2.2

/-- Every primal iterate `x k` of an `IsMethodSGM5Traj` trajectory belongs to `Q`. -/
theorem IsMethodSGM5Traj.x_mem {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) :
    ∀ k : ℕ, x k ∈ Q
  | 0 => htraj.x_zero_mem
  | k + 1 => by
      rw [htraj.x_succ_eq k]
      exact dualStepPoint_mem_of_exists (htraj.exists_isMinOn k)

/-- Every convex-combination test point `y k` of an `IsMethodSGM5Traj` trajectory belongs to `Q`
when `Q` is convex and `γ` satisfies `IsIncreasingNonnegSeq`. -/
theorem IsMethodSGM5Traj.y_mem {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) (hQ : Convex ℝ Q)
    (hγ : IsIncreasingNonnegSeq γ) (k : ℕ) :
    y k ∈ Q := by
  rw [htraj.y_eq k]
  have hmem := hγ.div_mem_Ico k
  exact hQ htraj.x_zero_mem (htraj.x_mem k) (sub_nonneg.mpr hmem.2.le) hmem.1 (by ring)

/-! ### First-argument Bregman convexity `(9.4)` and Example 5 -/

/-- First-argument convexity of the anchor-first Bregman distance on `Q`: for every `z ∈ Q`,
the function `u ↦ nesterovBregman d u z` is convex on `Q`. -/
def IsFirstArgBregmanConvex (Q : Set E) (d : E → ℝ) : Prop :=
  ∀ z ∈ Q, ConvexOn ℝ Q (fun u ↦ nesterovBregman d u z)

/-- Definitional equality for `IsFirstArgBregmanConvex`. -/
theorem isFirstArgBregmanConvex_def (Q : Set E) (d : E → ℝ) :
    IsFirstArgBregmanConvex Q d = ∀ z ∈ Q, ConvexOn ℝ Q (fun u ↦ nesterovBregman d u z) := by rfl

/-- Pointwise characterization of `IsFirstArgBregmanConvex`. -/
@[simp, grind =]
theorem isFirstArgBregmanConvex_iff {Q : Set E} {d : E → ℝ} :
    IsFirstArgBregmanConvex Q d ↔ ∀ z ∈ Q, ConvexOn ℝ Q (fun u ↦ nesterovBregman d u z) := by rfl

/-- Explicit two-point convex-combination inequality in the first argument of `nesterovBregman`
under `IsFirstArgBregmanConvex`. -/
theorem IsFirstArgBregmanConvex.combo_le {Q : Set E} {d : E → ℝ}
    (hb : IsFirstArgBregmanConvex Q d) {u₁ u₂ z : E} (hu₁ : u₁ ∈ Q) (hu₂ : u₂ ∈ Q) (hz : z ∈ Q)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nesterovBregman d (α • u₁ + (1 - α) • u₂) z ≤
      α * nesterovBregman d u₁ z + (1 - α) * nesterovBregman d u₂ z :=
  (hb z hz).2 hu₁ hu₂ hα0 (sub_nonneg.mpr hα1) (by ring)

/-- For any self-adjoint positive-definite operator `B` and convex set `Q`, the quadratic
prox-function `B.quadProx` satisfies `IsFirstArgBregmanConvex Q B.quadProx`. -/
theorem SelfAdjointPosDefOp.isFirstArgBregmanConvex_quadProx (B : SelfAdjointPosDefOp E)
    {Q : Set E} (hQ : Convex ℝ Q) :
    IsFirstArgBregmanConvex Q B.quadProx :=
  fun z _ ↦ B.convexOn_nesterovBregman_quadProx_left hQ z

end MethodSGM5

section EntropySimplex

/-- Negative Shannon entropy `∑ i, x_i * log x_i` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def negEntropy {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x.ofLp i * Real.log (x.ofLp i)

/-- Unapplied definitional equality for `negEntropy`. -/
theorem negEntropy_def {n : ℕ} :
    negEntropy (n := n) = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, x.ofLp i * Real.log (x.ofLp i) := by rfl

/-- Pointwise evaluation of `negEntropy`. -/
@[simp, grind =]
theorem negEntropy_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    negEntropy x = ∑ i : Fin n, x.ofLp i * Real.log (x.ofLp i) := by rfl

/-- Strictly positive probability simplex `{x ∈ ℝ^n : (∀ i, 0 < x_i) ∧ ∑ i, x_i = 1}` in
`EuclideanSpace ℝ (Fin n)`. -/
def posSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | (∀ i : Fin n, 0 < x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = 1}

/-- Definitional equality for `posSimplex`. -/
theorem posSimplex_def (n : ℕ) :
    posSimplex n =
      {x : EuclideanSpace ℝ (Fin n) |
        (∀ i : Fin n, 0 < x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = 1} := by
  rfl

/-- Membership characterization for `posSimplex`. -/
@[simp, grind =]
theorem mem_posSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posSimplex n ↔ (∀ i : Fin n, 0 < x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = 1 := by rfl

/-- Convexity of the strictly positive probability simplex `posSimplex n`. -/
theorem convex_posSimplex (n : ℕ) : Convex ℝ (posSimplex n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_posSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith [hy.1 i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Nonemptiness of `posSimplex n` for `1 ≤ n`, witnessed by the uniform distribution. -/
theorem posSimplex_nonempty {n : ℕ} (hn : 1 ≤ n) : (posSimplex n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹), ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mem_posSimplex_iff]
  refine ⟨fun _ ↦ by simp [hn_pos], ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']

/-- Fréchet derivative of `negEntropy` at any point `x` in the positive orthant `0 < x_i`. -/
theorem hasFDerivAt_negEntropy {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x.ofLp i) :
    HasFDerivAt negEntropy
      (∑ i : Fin n, (Real.log (x.ofLp i) + 1) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  rw [negEntropy_def]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have h1d : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (x.ofLp i) + 1) (x.ofLp i) := by
    simpa [mul_inv_cancel₀ (hx i).ne'] using
      (hasDerivAt_id (x.ofLp i)).fun_mul (Real.hasDerivAt_log (hx i).ne')
  exact h1d.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- For `x ∈ posSimplex n` and any probability vector `y` (`∀ i, 0 ≤ y_i` and `∑ i, y_i = 1`),
the anchor-first Bregman distance of `negEntropy` equals the Kullback–Leibler divergence
`∑ i, y_i * log (y_i / x_i)`. -/
theorem nesterovBregman_negEntropy_eq_klDiv {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posSimplex n) (hy_nn : ∀ i : Fin n, 0 ≤ y.ofLp i)
    (hy_sum : ∑ i : Fin n, y.ofLp i = 1) :
    nesterovBregman negEntropy x y =
      ∑ i : Fin n, y.ofLp i * Real.log (y.ofLp i / x.ofLp i) := by
  rw [mem_posSimplex_iff] at hx
  rw [nesterovBregman_eq_of_hasFDerivAt (hasFDerivAt_negEntropy hx.1) y, negEntropy_apply,
    negEntropy_apply]
  have hfderiv : (∑ i : Fin n, (Real.log (x.ofLp i) + 1) • EuclideanSpace.proj (𝕜 := ℝ) i)
      (y - x) = ∑ i : Fin n, (Real.log (x.ofLp i) + 1) * (y.ofLp i - x.ofLp i) := by
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.proj]
  rw [hfderiv]
  have hzero : ∑ i : Fin n, (y.ofLp i - x.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, hy_sum, hx.2, sub_self]
  calc
    (∑ i : Fin n, y.ofLp i * Real.log (y.ofLp i)) -
        (∑ i : Fin n, x.ofLp i * Real.log (x.ofLp i)) -
        ∑ i : Fin n, (Real.log (x.ofLp i) + 1) * (y.ofLp i - x.ofLp i)
      = (∑ i : Fin n, (y.ofLp i * Real.log (y.ofLp i) - y.ofLp i * Real.log (x.ofLp i))) -
          ∑ i : Fin n, (y.ofLp i - x.ofLp i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, y.ofLp i * Real.log (y.ofLp i / x.ofLp i) := by
        rw [hzero, sub_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases eq_or_lt_of_le (hy_nn i) with hy0 | hy_pos
        · simp [← hy0]
        · rw [Real.log_div hy_pos.ne' (hx.1 i).ne']; ring

/-- Negative Shannon entropy `negEntropy` satisfies first-argument Bregman convexity on the open
probability simplex `posSimplex n`. -/
theorem isFirstArgBregmanConvex_posSimplex_negEntropy (n : ℕ) :
    IsFirstArgBregmanConvex (posSimplex n) negEntropy := by
  intro y hy
  have hy_mem := mem_posSimplex_iff.mp hy
  have hneg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hterm : ∀ i : Fin n, ConvexOn ℝ (posSimplex n)
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        y.ofLp i * Real.log (y.ofLp i) + y.ofLp i * (-Real.log (u.ofLp i))) := by
    intro i
    let L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ := (EuclideanSpace.projₗ (𝕜 := ℝ) i).toAffineMap
    have hcomp : ConvexOn ℝ (posSimplex n) (fun u ↦ -Real.log (u.ofLp i)) :=
      (hneg_log.comp_affineMap L).subset
        (fun u hu ↦ (mem_posSimplex_iff.mp hu).1 i) (convex_posSimplex n)
    exact (convexOn_const _ (convex_posSimplex n)).add (hcomp.smul (hy_mem.1 i).le)
  have hsum : ConvexOn ℝ (posSimplex n)
      (fun u ↦ ∑ i : Fin n,
        (y.ofLp i * Real.log (y.ofLp i) + y.ofLp i * (-Real.log (u.ofLp i)))) := by
    refine ⟨convex_posSimplex n, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hterm i).2 hu₁ hu₂ ha hb hab
  refine hsum.congr fun u hu ↦ ?_
  rw [nesterovBregman_negEntropy_eq_klDiv hu (fun i ↦ (hy_mem.1 i).le) hy_mem.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hy_mem.1 i).ne' ((mem_posSimplex_iff.mp hu).1 i).ne']
  ring

end EntropySimplex

/-! ### Lemma 6 (`\label{lm-Change}`, `(9.5)`) and Telescopic Bound `(9.6)` -/

section BregmanRecurrence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaled Bregman difference `γ k * (nesterovBregman d (x k) z - nesterovBregman d x0 z)`
comparing iterate `x k` against anchor `x0` at reference point `z`. -/
noncomputable def bregmanDiffSeq (γ : ℕ → ℝ) (d : E → ℝ) (x0 : E) (x : ℕ → E) (k : ℕ)
    (z : E) : ℝ :=
  γ k * (nesterovBregman d (x k) z - nesterovBregman d x0 z)

/-- Pointwise evaluation of `bregmanDiffSeq`. -/
theorem bregmanDiffSeq_def (γ : ℕ → ℝ) (d : E → ℝ) (x0 : E) (x : ℕ → E) (k : ℕ) (z : E) :
    bregmanDiffSeq γ d x0 x k z = γ k * (nesterovBregman d (x k) z - nesterovBregman d x0 z) := by
  rfl

/-- Initial scaled Bregman difference at `k = 0` vanishes when anchored at `x 0`. -/
@[simp, grind =]
theorem bregmanDiffSeq_zero (γ : ℕ → ℝ) (d : E → ℝ) (x : ℕ → E) (z : E) :
    bregmanDiffSeq γ d (x 0) x 0 z = 0 := by simp [bregmanDiffSeq_def]

/-- Affine representation of `z ↦ bregmanDiffSeq γ d x0 x k z` via cancellation of the nonlinear
term `d z`. -/
theorem bregmanDiffSeq_eq_affine (γ : ℕ → ℝ) (d : E → ℝ) (x0 : E) (x : ℕ → E) (k : ℕ) (z : E) :
    bregmanDiffSeq γ d x0 x k z =
      γ k * (d x0 - d (x k) + fderiv ℝ d x0 (z - x0) - fderiv ℝ d (x k) (z - x k)) := by
  rw [bregmanDiffSeq_def, nesterovBregman_def, nesterovBregman_def]; ring

/-- One-step growth inequality for `bregmanDiffSeq γ d (x 0) x k z` under first-argument Bregman
convexity and the scaled indirect dual step-size equation. -/
theorem bregmanDiffSeq_succ_le {Q : Set E} {d : E → ℝ} {γ : ℕ → ℝ} {D0 : ℝ} {x y : ℕ → E}
    {g : ℕ → StrongDual ℝ E} {a : ℕ → ℝ} {k : ℕ} {z : E}
    (hd : ConvexOn ℝ Q d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u) (hγ : IsIncreasingNonnegSeq γ)
    (hx0 : x 0 ∈ Q) (hxk : x k ∈ Q) (hz : z ∈ Q)
    (hy : y k = (1 - γ k / γ (k + 1)) • x 0 + (γ k / γ (k + 1)) • x k)
    (hex : ∃ u ∈ Q, IsMinOn (bregmanProxObj d ((a k / γ (k + 1)) • g k) 1 (y k)) Q u)
    (hstep : dualStepVal Q d (g k) (y k) (a k / γ (k + 1)) = (1 - γ k / γ (k + 1)) * D0)
    (hx_succ : x (k + 1) = dualStepPoint Q d (g k) (y k) (a k / γ (k + 1))) :
    bregmanDiffSeq γ d (x 0) x (k + 1) z ≤
      bregmanDiffSeq γ d (x 0) x k z + a k * g k (z - y k) + (γ (k + 1) - γ k) * D0 := by
  have hγ_pos := hγ.succ_pos k
  have hγ_ne := hγ_pos.ne'
  have hratio := hγ.div_mem_Ico k
  have hb_yk : nesterovBregman d (y k) z ≤
      (1 - γ k / γ (k + 1)) * nesterovBregman d (x 0) z +
        (γ k / γ (k + 1)) * nesterovBregman d (x k) z := by
    rw [hy, add_comm ((1 - γ k / γ (k + 1)) • x 0), add_comm ((1 - γ k / γ (k + 1)) * _)]
    exact hbconv.combo_le hxk hx0 hz hratio.1 hratio.2.le
  have hmul_yk := mul_le_mul_of_nonneg_left hb_yk hγ_pos.le
  have hcomb : γ (k + 1) * ((1 - γ k / γ (k + 1)) * nesterovBregman d (x 0) z +
      (γ k / γ (k + 1)) * nesterovBregman d (x k) z) =
      (γ (k + 1) - γ k) * nesterovBregman d (x 0) z + γ k * nesterovBregman d (x k) z := by
    field_simp
  rw [hcomb] at hmul_yk
  have hprox := nesterovBregman_dualStepPoint_le_of_exists hd hex
    (hdiff _ (dualStepPoint_mem_of_exists hex)) hz
  rw [← hx_succ, hstep] at hprox
  have hmul_prox := mul_le_mul_of_nonneg_left hprox hγ_pos.le
  have hg_neg : -(g k (y k - z)) = g k (z - y k) := by rw [← map_neg, neg_sub]
  have hrhs : γ (k + 1) * (nesterovBregman d (y k) z - (a k / γ (k + 1)) * g k (y k - z) +
      (1 - γ k / γ (k + 1)) * D0) =
      γ (k + 1) * nesterovBregman d (y k) z + a k * g k (z - y k) +
        (γ (k + 1) - γ k) * D0 := by
    rw [← hg_neg]; field_simp; ring
  rw [hrhs] at hmul_prox
  rw [bregmanDiffSeq_def, bregmanDiffSeq_def]
  linarith

/-- Specialization of the one-step `bregmanDiffSeq` inequality along an `IsMethodSGM5Traj`
trajectory. -/
theorem IsMethodSGM5Traj.bregmanDiffSeq_succ_le {m : ℕ} {Q : Set E} {d : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a)
    (hd : ConvexOn ℝ Q d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u) (hγ : IsIncreasingNonnegSeq γ)
    (k : ℕ) {z : E} (hz : z ∈ Q) :
    bregmanDiffSeq γ d (x 0) x (k + 1) z ≤
      bregmanDiffSeq γ d (x 0) x k z +
        a k * (activeSubgrad df0 df (i_seq k) (y k)) (z - y k) + (γ (k + 1) - γ k) * D0 :=
  Papers.arxiv_2311_13838.bregmanDiffSeq_succ_le
    (g := fun j ↦ activeSubgrad df0 df (i_seq j) (y j)) hd hbconv hdiff hγ
    htraj.x_zero_mem (htraj.x_mem k) hz (htraj.y_eq k) (htraj.exists_isMinOn k)
    (htraj.dualStepVal_eq k) (htraj.x_succ_eq k)

/-- Telescopic Bregman inequality obtained by summing the one-step growth bound over
`0 ≤ k < N`: `γ N * β_d(x N, z) + ∑ k < N, a k * g k (y k - z) ≤ γ N * (β_d(x 0, z) + D0)`. -/
theorem bregman_sum_le {Q : Set E} {d : E → ℝ} {γ : ℕ → ℝ} {D0 : ℝ} {x y : ℕ → E}
    {g : ℕ → StrongDual ℝ E} {a : ℕ → ℝ} (N : ℕ) {z : E}
    (hd : ConvexOn ℝ Q d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u) (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 ≤ D0)
    (hx0 : x 0 ∈ Q) (hz : z ∈ Q)
    (hstep : ∀ k < N,
      x k ∈ Q ∧
      y k = (1 - γ k / γ (k + 1)) • x 0 + (γ k / γ (k + 1)) • x k ∧
      (∃ u ∈ Q, IsMinOn (bregmanProxObj d ((a k / γ (k + 1)) • g k) 1 (y k)) Q u) ∧
      dualStepVal Q d (g k) (y k) (a k / γ (k + 1)) = (1 - γ k / γ (k + 1)) * D0 ∧
      x (k + 1) = dualStepPoint Q d (g k) (y k) (a k / γ (k + 1))) :
    γ N * nesterovBregman d (x N) z + ∑ k ∈ Finset.range N, a k * g k (y k - z) ≤
      γ N * (nesterovBregman d (x 0) z + D0) := by
  have htel : bregmanDiffSeq γ d (x 0) x N z + ∑ k ∈ Finset.range N, a k * g k (y k - z) ≤
      (γ N - γ 0) * D0 := by
    induction N with
    | zero => simp [bregmanDiffSeq_zero]
    | succ n ih =>
        have ih' := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
        obtain ⟨hxn, hyn, hexn, hstepn, hx_succ⟩ := hstep n (Nat.lt_succ_self n)
        have hlm := bregmanDiffSeq_succ_le hd hbconv hdiff hγ hx0 hxn hz hyn hexn hstepn hx_succ
        have hg_flip : g n (z - y n) = -g n (y n - z) := by rw [← map_neg, neg_sub]
        rw [Finset.sum_range_succ]
        rw [hg_flip] at hlm
        linarith
  have hγ0_D0 : 0 ≤ γ 0 * D0 := mul_nonneg (hγ.nonneg 0) hD0
  rw [bregmanDiffSeq_def] at htel
  linarith

/-- Specialization of the telescopic Bregman inequality along any `IsMethodSGM5Traj`
trajectory. -/
theorem IsMethodSGM5Traj.bregman_sum_le {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {γ : ℕ → ℝ} {D0 ε : ℝ}
    {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a)
    (hd : ConvexOn ℝ Q d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u) (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 ≤ D0)
    (N : ℕ) {z : E} (hz : z ∈ Q) :
    γ N * nesterovBregman d (x N) z +
        ∑ k ∈ Finset.range N, a k * (activeSubgrad df0 df (i_seq k) (y k)) (y k - z) ≤
      γ N * (nesterovBregman d (x 0) z + D0) :=
  Papers.arxiv_2311_13838.bregman_sum_le
    (g := fun k ↦ activeSubgrad df0 df (i_seq k) (y k)) N hd hbconv hdiff hγ hD0 htraj.x_zero_mem
    hz fun k _ ↦
      ⟨htraj.x_mem k, htraj.y_eq k, htraj.exists_isMinOn k, htraj.dualStepVal_eq k,
        htraj.x_succ_eq k⟩

end BregmanRecurrence

end Papers.arxiv_2311_13838

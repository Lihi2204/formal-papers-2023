module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Shuhao Yan, Eilyan Bitar, "A
   Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance",
   arXiv:2304.06783v2, https://arxiv.org/abs/2304.06783v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Abel

/-!
# LTV System Model, Disturbance Feedback, and State-Feedback Equivalence

Formalization of Sections II-A and II-B (`Formulation.tex`) of Al Taha, Yan, and Bitar, *A
Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance*
(`arXiv:2304.06783`), inside `namespace Papers.«arxiv-2304.06783»`:

1. **System Model (Section II-A)**: trajectory index types, packers, LTV rollout, state-transition
   matrix, stacked block matrices `F` and `G`, trajectory identity `x = F u + G w`, and explicit
   two-band inverse `G⁻¹`.
2. **Disturbance Feedback and State-Feedback Equivalence (Section II-B)**: causal controller set
   `\mathcal{K}` and linear submodule, time-slice identity, nilpotency of `K G⁻¹ F`, invertibility
   of `I + K G⁻¹ F` and `I - L F`, and equivalence between `K` and `L := (I + K G⁻¹ F)⁻¹ K G⁻¹`.

## Main declarations

- `Papers.«arxiv-2304.06783».StateTrajIdx`, `Papers.«arxiv-2304.06783».InputTrajIdx`,
  `Papers.«arxiv-2304.06783».ltvStateRollout`, `Papers.«arxiv-2304.06783».ltvTransition`,
  `Papers.«arxiv-2304.06783».ltvInputMatrix`, `Papers.«arxiv-2304.06783».ltvDisturbanceMatrix`,
  `Papers.«arxiv-2304.06783».packStateTraj_ltvStateRollout`,
  `Papers.«arxiv-2304.06783».ltvDisturbanceInvMatrix`.
- `Papers.«arxiv-2304.06783».causalControllerSet`,
  `Papers.«arxiv-2304.06783».causalControllerSubmodule`,
  `Papers.«arxiv-2304.06783».mulVec_packDisturbanceTraj_slice`,
  `Papers.«arxiv-2304.06783».inducedStateFeedback`,
  `Papers.«arxiv-2304.06783».inducedDisturbanceFeedback`,
  `Papers.«arxiv-2304.06783».stateDisturbanceFeedbackEquiv`,
  `Papers.«arxiv-2304.06783».inducedStateFeedback_mulVec_state`.

## Source correspondence

`Formulation.tex` (`\label{sec:formulation}`):
- Section II-A: `\label{eq:LTI}`, `\label{eq:state_traj}`.
- Section II-B: `\label{eq:DFcontroller}`, Footnote 2.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Papers.arxiv_2304_06783

/-! ### Section II-A: Discrete-time LTV system model and stacked trajectory representation -/

section SystemModel

/-- Stacked state/disturbance trajectory index type `Fin (T + 1) × Fin n` (`N_x = n (T + 1)`). -/
abbrev StateTrajIdx (T n : ℕ) : Type := Fin (T + 1) × Fin n

/-- Stacked control input trajectory index type `Fin T × Fin m` (`N_u = m T`). -/
abbrev InputTrajIdx (T m : ℕ) : Type := Fin T × Fin m

/-- Cardinality `N_x = n * (T + 1)` of `StateTrajIdx T n`. -/
theorem card_stateTrajIdx (T n : ℕ) : Fintype.card (StateTrajIdx T n) = n * (T + 1) := by
  simp [StateTrajIdx, Nat.mul_comm]

/-- Cardinality `N_u = m * T` of `InputTrajIdx T m`. -/
theorem card_inputTrajIdx (T m : ℕ) : Fintype.card (InputTrajIdx T m) = m * T := by
  simp [InputTrajIdx, Nat.mul_comm]

variable {T n m : ℕ}

/-- Pack a state trajectory `x : Fin (T + 1) → Fin n → ℝ` into `StateTrajIdx T n → ℝ`. -/
def packStateTraj (x : Fin (T + 1) → Fin n → ℝ) : StateTrajIdx T n → ℝ := fun p ↦ x p.1 p.2

theorem packStateTraj_def (x : Fin (T + 1) → Fin n → ℝ) : packStateTraj x = fun p ↦ x p.1 p.2 := rfl

@[simp, grind =] theorem packStateTraj_apply (x : Fin (T + 1) → Fin n → ℝ) (p : StateTrajIdx T n) :
    packStateTraj x p = x p.1 p.2 := rfl

/-- Pack an input trajectory `u : Fin T → Fin m → ℝ` into `InputTrajIdx T m → ℝ`. -/
def packInputTraj (u : Fin T → Fin m → ℝ) : InputTrajIdx T m → ℝ := fun p ↦ u p.1 p.2

theorem packInputTraj_def (u : Fin T → Fin m → ℝ) : packInputTraj u = fun p ↦ u p.1 p.2 := rfl

@[simp, grind =] theorem packInputTraj_apply (u : Fin T → Fin m → ℝ) (p : InputTrajIdx T m) :
    packInputTraj u p = u p.1 p.2 := rfl

/-- Pack initial state `x₀` and disturbances `w` into `(x₀, w_0, …, w_{T-1})`. -/
def packDisturbanceTraj (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) : StateTrajIdx T n → ℝ :=
  fun p ↦ Fin.cases x₀ w p.1 p.2

theorem packDisturbanceTraj_def (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) :
    packDisturbanceTraj x₀ w = fun p ↦ Fin.cases x₀ w p.1 p.2 := rfl

@[simp, grind =] theorem packDisturbanceTraj_zero (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ)
    (i : Fin n) : packDisturbanceTraj x₀ w (0, i) = x₀ i := rfl

@[simp, grind =] theorem packDisturbanceTraj_succ (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ)
    (t : Fin T) (i : Fin n) : packDisturbanceTraj x₀ w (t.succ, i) = w t i := rfl

@[simp] theorem packDisturbanceTraj_eta (v : StateTrajIdx T n → ℝ) :
    packDisturbanceTraj (fun i ↦ v (0, i)) (fun t i ↦ v (t.succ, i)) = v := by
  ext ⟨t, i⟩; exact Fin.cases rfl (fun _ ↦ rfl) t

section LTVMatrices
variable (A : Fin T → Matrix (Fin n) (Fin n) ℝ) (B : Fin T → Matrix (Fin n) (Fin m) ℝ)

/-- Finite-horizon LTV state trajectory `x_{t+1} = A_t x_t + B_t u_t + w_t` from `x_0 = x₀`. -/
def ltvStateRollout (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) (w : Fin T → Fin n → ℝ) :
    Fin (T + 1) → Fin n → ℝ := Fin.induction x₀ fun t xt ↦ A t *ᵥ xt + B t *ᵥ u t + w t

theorem ltvStateRollout_def (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) (w : Fin T → Fin n → ℝ) :
    ltvStateRollout A B x₀ u w = Fin.induction x₀ fun t xt ↦ A t *ᵥ xt + B t *ᵥ u t + w t := rfl

@[simp, grind =] theorem ltvStateRollout_zero (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ)
    (w : Fin T → Fin n → ℝ) : ltvStateRollout A B x₀ u w 0 = x₀ := rfl

@[simp, grind =] theorem ltvStateRollout_succ (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ)
    (w : Fin T → Fin n → ℝ) (t : Fin T) : ltvStateRollout A B x₀ u w t.succ =
      A t *ᵥ ltvStateRollout A B x₀ u w t.castSucc + B t *ᵥ u t + w t := Fin.induction_succ _ _ t

private lemma eq_ltvStateRollout_iff (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ)
    (w : Fin T → Fin n → ℝ) (x : Fin (T + 1) → Fin n → ℝ) : x = ltvStateRollout A B x₀ u w ↔
      x 0 = x₀ ∧ ∀ t : Fin T, x t.succ = A t *ᵥ x t.castSucc + B t *ᵥ u t + w t := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, ltvStateRollout_succ A B x₀ u w⟩, fun ⟨hx0, hstep⟩ ↦ funext fun t ↦ ?_⟩
  induction t using Fin.induction with
  | zero => rw [hx0, ltvStateRollout_zero]
  | succ t ih => rw [hstep t, ih, ltvStateRollout_succ]

/-- Discrete-time LTV state-transition matrix `Φ(t, s)` (`1` on `t = s`, `0` on `t < s`). -/
def ltvTransition (t s : Fin (T + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.induction (if (0 : Fin (T + 1)) = s then 1 else 0)
    (fun r prev ↦ if r.succ = s then 1 else A r * prev) t

theorem ltvTransition_def (t s : Fin (T + 1)) : ltvTransition A t s =
    Fin.induction (if (0 : Fin (T + 1)) = s then 1 else 0)
      (fun r prev ↦ if r.succ = s then 1 else A r * prev) t := rfl

@[simp, grind =] theorem ltvTransition_zero (s : Fin (T + 1)) :
    ltvTransition A 0 s = if (0 : Fin (T + 1)) = s then 1 else 0 := rfl

theorem ltvTransition_succ (r : Fin T) (s : Fin (T + 1)) :
    ltvTransition A r.succ s = if r.succ = s then 1 else A r * ltvTransition A r.castSucc s :=
  Fin.induction_succ _ _ r

@[simp, grind =] theorem ltvTransition_self (t : Fin (T + 1)) : ltvTransition A t t = 1 := by
  cases t using Fin.cases <;> simp [ltvTransition_zero, ltvTransition_succ]

/-- Above the diagonal (`t < s`), `ltvTransition A t s = 0`. -/
theorem ltvTransition_eq_zero_of_lt {t s : Fin (T + 1)} (h : t < s) : ltvTransition A t s = 0 := by
  induction t using Fin.induction with
  | zero => simp [ltvTransition_zero, h.ne]
  | succ r ih => simp [ltvTransition_succ, h.ne, ih (r.castSucc_lt_succ.trans h)]

/-- Forward recurrence `Φ(r + 1, s) = A_r Φ(r, s)` whenever `s ≤ r`. -/
theorem ltvTransition_succ_of_le (r : Fin T) {s : Fin (T + 1)} (h : s ≤ r.castSucc) :
    ltvTransition A r.succ s = A r * ltvTransition A r.castSucc s := by
  simp [ltvTransition_succ, (h.trans_lt r.castSucc_lt_succ).ne']

private lemma ltvTransition_succ_eq_add (r : Fin T) (s : Fin (T + 1)) :
    ltvTransition A r.succ s =
      A r * ltvTransition A r.castSucc s + if s = r.succ then 1 else 0 := by
  by_cases hs : s = r.succ
  · subst hs; rw [ltvTransition_eq_zero_of_lt A r.castSucc_lt_succ]; simp
  · simp [ltvTransition_succ, hs, Ne.symm hs]

/-- Stacked strictly block lower-triangular input matrix `F ∈ ℝ^{N_x × N_u}`. -/
def ltvInputMatrix : Matrix (StateTrajIdx T n) (InputTrajIdx T m) ℝ :=
  fun p q ↦ (ltvTransition A p.1 q.1.succ * B q.1) p.2 q.2

theorem ltvInputMatrix_def :
    ltvInputMatrix A B = fun p q ↦ (ltvTransition A p.1 q.1.succ * B q.1) p.2 q.2 := rfl

@[simp, grind =] theorem ltvInputMatrix_apply (p : StateTrajIdx T n) (q : InputTrajIdx T m) :
    ltvInputMatrix A B p q = (ltvTransition A p.1 q.1.succ * B q.1) p.2 q.2 := rfl

/-- `ltvInputMatrix A B` (`F`) is strictly block lower-triangular (`t ≤ k → entry = 0`). -/
theorem ltvInputMatrix_eq_zero_of_le {t : Fin (T + 1)} {k : Fin T} (i : Fin n) (j : Fin m)
    (h : t.val ≤ k.val) : ltvInputMatrix A B (t, i) (k, j) = 0 := by
  have htk : t < k.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le h)
  rw [ltvInputMatrix_apply, ltvTransition_eq_zero_of_lt A htk, Matrix.zero_mul, Matrix.zero_apply]

/-- Stacked block lower-triangular disturbance matrix `G ∈ ℝ^{N_x × N_x}`. -/
def ltvDisturbanceMatrix : Matrix (StateTrajIdx T n) (StateTrajIdx T n) ℝ :=
  fun p q ↦ ltvTransition A p.1 q.1 p.2 q.2

theorem ltvDisturbanceMatrix_def :
    ltvDisturbanceMatrix A = fun p q ↦ ltvTransition A p.1 q.1 p.2 q.2 := rfl

@[simp, grind =] theorem ltvDisturbanceMatrix_apply (p q : StateTrajIdx T n) :
    ltvDisturbanceMatrix A p q = ltvTransition A p.1 q.1 p.2 q.2 := rfl

/-- `ltvDisturbanceMatrix A` (`G`) is block lower-triangular (`t < s → entry = 0`). -/
theorem ltvDisturbanceMatrix_eq_zero_of_lt {t s : Fin (T + 1)} (i j : Fin n) (h : t.val < s.val) :
    ltvDisturbanceMatrix A (t, i) (s, j) = 0 := by
  simp [ltvDisturbanceMatrix_apply, ltvTransition_eq_zero_of_lt A (Fin.lt_def.mpr h)]

/-- Diagonal `(t, t)` blocks of `ltvDisturbanceMatrix A` (`G`) equal `1`. -/
theorem ltvDisturbanceMatrix_diag_block (t : Fin (T + 1)) (i j : Fin n) :
    ltvDisturbanceMatrix A (t, i) (t, j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [ltvDisturbanceMatrix_apply]

/-- Stacked trajectory identity `x = F u + G w` for `ltvStateRollout A B x₀ u w`. -/
theorem packStateTraj_ltvStateRollout (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ)
    (w : Fin T → Fin n → ℝ) : packStateTraj (ltvStateRollout A B x₀ u w) =
      ltvInputMatrix A B *ᵥ packInputTraj u +
        ltvDisturbanceMatrix A *ᵥ packDisturbanceTraj x₀ w := by
  set y : Fin (T + 1) → Fin n → ℝ := fun t i ↦
    (ltvInputMatrix A B *ᵥ packInputTraj u +
      ltvDisturbanceMatrix A *ᵥ packDisturbanceTraj x₀ w) (t, i)
  suffices hy : y = ltvStateRollout A B x₀ u w by
    ext ⟨t, i⟩; exact (congrFun (congrFun hy t) i).symm
  rw [eq_ltvStateRollout_iff]
  have hy_eq (t : Fin (T + 1)) : y t = (∑ k : Fin T, (ltvTransition A t k.succ * B k) *ᵥ u k) +
      (∑ s : Fin (T + 1), ltvTransition A t s *ᵥ Fin.cases x₀ w s) := by
    ext i; simp only [y, Pi.add_apply, Matrix.mulVec, dotProduct, ltvInputMatrix_apply,
      packInputTraj_apply, ltvDisturbanceMatrix_apply, packDisturbanceTraj_def,
      Fintype.sum_prod_type, Finset.sum_apply]
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [hy_eq 0, Finset.sum_eq_zero fun k _ ↦ by
        simp [ltvTransition_eq_zero_of_lt A (Fin.succ_pos k)], zero_add, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [ltvTransition_eq_zero_of_lt A (Fin.succ_pos k), Matrix.zero_mulVec],
      add_zero, ltvTransition_self, Fin.cases_zero, Matrix.one_mulVec]
  · rw [hy_eq r.succ, hy_eq r.castSucc, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hstep {α : Type} [Fintype α] (idx : α → Fin (T + 1)) (v : α → Fin n → ℝ) :
        (∑ a : α, ltvTransition A r.succ (idx a) *ᵥ v a) =
          (∑ a : α, A r *ᵥ (ltvTransition A r.castSucc (idx a) *ᵥ v a)) +
            ∑ a : α, if idx a = r.succ then v a else 0 := by
      have ht (a : α) : ltvTransition A r.succ (idx a) *ᵥ v a =
          A r *ᵥ (ltvTransition A r.castSucc (idx a) *ᵥ v a) +
            if idx a = r.succ then v a else 0 := by
        rw [ltvTransition_succ_eq_add A r (idx a), Matrix.add_mulVec, Matrix.mulVec_mulVec]
        by_cases ha : idx a = r.succ <;> simp [ha]
      simp_rw [ht, Finset.sum_add_distrib]
    have hF := hstep (Fin.succ : Fin T → Fin (T + 1)) fun k ↦ B k *ᵥ u k
    simp only [Matrix.mulVec_mulVec, Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hF
    have hG := hstep (id : Fin (T + 1) → Fin (T + 1)) (Fin.cases x₀ w)
    simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.cases_succ] at hG
    rw [hF, hG]; simp only [← Matrix.mulVec_mulVec]; abel

/-- Explicit two-band block lower-triangular inverse of `ltvDisturbanceMatrix A` (`G`). -/
def ltvDisturbanceInvMatrix : Matrix (StateTrajIdx T n) (StateTrajIdx T n) ℝ :=
  fun p q ↦ Fin.cases (if q.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 else 0)
    (fun r ↦ if q.1 = r.succ then (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2
      else if q.1 = r.castSucc then (-A r) p.2 q.2 else 0) p.1

theorem ltvDisturbanceInvMatrix_def : ltvDisturbanceInvMatrix A = fun p q ↦
    Fin.cases (if q.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 else 0)
      (fun r ↦ if q.1 = r.succ then (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2
        else if q.1 = r.castSucc then (-A r) p.2 q.2 else 0) p.1 := rfl

@[simp, grind =] theorem ltvDisturbanceInvMatrix_zero (i : Fin n) (q : StateTrajIdx T n) :
    ltvDisturbanceInvMatrix A (0, i) q =
      if q.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) i q.2 else 0 := rfl

@[simp, grind =] theorem ltvDisturbanceInvMatrix_succ (r : Fin T) (i : Fin n)
    (q : StateTrajIdx T n) : ltvDisturbanceInvMatrix A (r.succ, i) q =
      if q.1 = r.succ then (1 : Matrix (Fin n) (Fin n) ℝ) i q.2
      else if q.1 = r.castSucc then (-A r) i q.2 else 0 := rfl

/-- Diagonal `(t, t)` blocks of `ltvDisturbanceInvMatrix A` equal `1`. -/
theorem ltvDisturbanceInvMatrix_diag_block (t : Fin (T + 1)) (i j : Fin n) :
    ltvDisturbanceInvMatrix A (t, i) (t, j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  cases t using Fin.cases <;> simp

/-- Subdiagonal `(r.succ, r.castSucc)` blocks of `ltvDisturbanceInvMatrix A` equal `-A r`. -/
theorem ltvDisturbanceInvMatrix_subdiag_block (r : Fin T) (i j : Fin n) :
    ltvDisturbanceInvMatrix A (r.succ, i) (r.castSucc, j) = (-A r) i j := by
  simp [r.castSucc_lt_succ.ne]

/-- `ltvDisturbanceInvMatrix A` is block lower-triangular (`t < s → entry = 0`). -/
theorem ltvDisturbanceInvMatrix_eq_zero_of_lt {t s : Fin (T + 1)} (i j : Fin n)
    (h : t.val < s.val) : ltvDisturbanceInvMatrix A (t, i) (s, j) = 0 := by
  have hts : s ≠ t := (Fin.lt_def.mpr h).ne'
  cases t using Fin.cases with
  | zero => simp [ltvDisturbanceInvMatrix_zero, hts]
  | succ r =>
    simp [ltvDisturbanceInvMatrix_succ, hts, (r.castSucc_lt_succ.trans (Fin.lt_def.mpr h)).ne']

/-- Left-inverse identity `ltvDisturbanceInvMatrix A * ltvDisturbanceMatrix A = 1`. -/
@[simp] theorem ltvDisturbanceInvMatrix_mul :
    ltvDisturbanceInvMatrix A * ltvDisturbanceMatrix A = 1 := by
  ext ⟨t, i⟩ ⟨s, j⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases t using Fin.cases with
  | zero =>
    simp only [ltvDisturbanceInvMatrix_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ltvDisturbanceMatrix_apply, ltvTransition_zero]
    by_cases hs : (0 : Fin (T + 1)) = s <;> simp [hs, Matrix.one_apply, Prod.mk.injEq]
  | succ r =>
    set f : Fin (T + 1) → ℝ := fun u ↦ ∑ l : Fin n,
      ltvDisturbanceInvMatrix A (r.succ, i) (u, l) * ltvDisturbanceMatrix A (u, l) (s, j)
    have hne : r.castSucc ≠ r.succ := r.castSucc_lt_succ.ne
    have hf0 (u : Fin (T + 1)) (hu1 : u ≠ r.succ) (hu2 : u ≠ r.castSucc) : f u = 0 := by
      simp [f, ltvDisturbanceInvMatrix_succ, hu1, hu2]
    change ∑ u : Fin (T + 1), f u = _
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ r.succ),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r.castSucc⟩),
      Finset.sum_eq_zero fun u hu ↦ hf0 u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        (Finset.mem_erase.mp hu).1, add_zero,
      show f r.succ = ltvTransition A r.succ s i j by
        simp [f, ltvDisturbanceInvMatrix_succ, ltvDisturbanceMatrix_apply, Matrix.one_apply],
      show f r.castSucc = -(A r * ltvTransition A r.castSucc s) i j by
        simp [f, ltvDisturbanceInvMatrix_succ, hne, ltvDisturbanceMatrix_apply, Matrix.mul_apply],
      ← sub_eq_add_neg, ← Matrix.sub_apply, ltvTransition_succ_eq_add A r s, add_sub_cancel_left]
    by_cases hs : s = r.succ
    · subst hs; simp [Matrix.one_apply]
    · simp [hs, Ne.symm hs, Prod.mk.injEq]

/-- Right-inverse identity `ltvDisturbanceMatrix A * ltvDisturbanceInvMatrix A = 1`. -/
@[simp] theorem ltvDisturbanceMatrix_mul_inv :
    ltvDisturbanceMatrix A * ltvDisturbanceInvMatrix A = 1 :=
  mul_eq_one_comm.mp (ltvDisturbanceInvMatrix_mul A)

/-- `ltvDisturbanceMatrix A` (`G`) is invertible (`IsUnit`). -/
theorem isUnit_ltvDisturbanceMatrix : IsUnit (ltvDisturbanceMatrix A) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (ltvDisturbanceMatrix_mul_inv A))

/-- Explicit inverse formula `(ltvDisturbanceMatrix A)⁻¹ = ltvDisturbanceInvMatrix A`. -/
@[simp, grind =] theorem ltvDisturbanceMatrix_inv :
    (ltvDisturbanceMatrix A)⁻¹ = ltvDisturbanceInvMatrix A :=
  Matrix.inv_eq_right_inv (ltvDisturbanceMatrix_mul_inv A)

end LTVMatrices
end SystemModel

/-! ### Section II-B: Strictly causal disturbance feedback and state-feedback equivalence -/

section CausalControllers

/-- Set `\mathcal{K} ⊆ ℝ^{N_u × N_x}` of block lower-triangular causal controller matrices. -/
def causalControllerSet (T n m : ℕ) : Set (Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) :=
  {K | ∀ (t : Fin T) (i : Fin m) (s : Fin (T + 1)) (j : Fin n),
    t.val < s.val → K (t, i) (s, j) = 0}

theorem causalControllerSet_def (T n m : ℕ) :
    causalControllerSet T n m = {K | ∀ (t : Fin T) (i : Fin m) (s : Fin (T + 1)) (j : Fin n),
      t.val < s.val → K (t, i) (s, j) = 0} := rfl

@[simp, grind =] theorem mem_causalControllerSet_iff {T n m : ℕ}
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} :
    K ∈ causalControllerSet T n m ↔ ∀ (t : Fin T) (i : Fin m) (s : Fin (T + 1)) (j : Fin n),
      t.val < s.val → K (t, i) (s, j) = 0 := Iff.rfl

/-- `ℝ`-linear submodule of block lower-triangular causal controllers `\mathcal{K}`. -/
def causalControllerSubmodule (T n m : ℕ) :
    Submodule ℝ (Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) where
  carrier := causalControllerSet T n m
  zero_mem' _ _ _ _ _ := rfl
  add_mem' {K₁ K₂} h₁ h₂ t i s j hts := by simp [h₁ t i s j hts, h₂ t i s j hts]
  smul_mem' _ {K} hK t i s j hts := by simp [hK t i s j hts]

@[simp] theorem coe_causalControllerSubmodule (T n m : ℕ) :
    (causalControllerSubmodule T n m : Set (Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ)) =
      causalControllerSet T n m := rfl

@[simp, grind =] theorem mem_causalControllerSubmodule_iff {T n m : ℕ}
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} :
    K ∈ causalControllerSubmodule T n m ↔ K ∈ causalControllerSet T n m := Iff.rfl

/-- `0` belongs to `causalControllerSet T n m`. -/
theorem zero_mem_causalControllerSet (T n m : ℕ) :
    (0 : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) ∈ causalControllerSet T n m :=
  (causalControllerSubmodule T n m).zero_mem

/-- `causalControllerSet T n m` (`\mathcal{K}`) is convex over `ℝ`. -/
theorem convex_causalControllerSet (T n m : ℕ) : Convex ℝ (causalControllerSet T n m) :=
  (causalControllerSubmodule T n m).convex

variable {T n m : ℕ}

/-- The `(t, s)` block `K_{t, s} ∈ ℝ^{m × n}` of a controller matrix `K`. -/
def controllerBlock (K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ)
    (t : Fin T) (s : Fin (T + 1)) : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ K (t, i) (s, j)

theorem controllerBlock_def (K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ)
    (t : Fin T) (s : Fin (T + 1)) : controllerBlock K t s = fun i j ↦ K (t, i) (s, j) := rfl

@[simp, grind =] theorem controllerBlock_apply (K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ)
    (t : Fin T) (s : Fin (T + 1)) (i : Fin m) (j : Fin n) :
    controllerBlock K t s i j = K (t, i) (s, j) := rfl

/-- Time-slice formula `(K w)_t = \sum_{k=0}^t K_{t, k} w_{k-1}` (`w_{-1} := x₀`). -/
theorem mulVec_packDisturbanceTraj_slice
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m)
    (x₀ : Fin n → ℝ) (w : Fin T → Fin n → ℝ) (t : Fin T) :
    (fun i ↦ (K *ᵥ packDisturbanceTraj x₀ w) (t, i)) = ∑ k : Fin (t.val + 1),
      controllerBlock K t (Fin.castLE (Nat.add_le_add_right t.isLt.le 1) k) *ᵥ
        Fin.cases x₀ w (Fin.castLE (Nat.add_le_add_right t.isLt.le 1) k) := by
  set f : Fin (T + 1) → Fin m → ℝ := fun s ↦ controllerBlock K t s *ᵥ Fin.cases x₀ w s
  rw [show (fun i ↦ (K *ᵥ packDisturbanceTraj x₀ w) (t, i)) = ∑ s : Fin (T + 1), f s by
    ext i; simp [f, Matrix.mulVec, dotProduct, packDisturbanceTraj_def, Fintype.sum_prod_type,
      Finset.sum_apply, controllerBlock_apply]]
  set emb : Fin (t.val + 1) ↪ Fin (T + 1) := ⟨Fin.castLE (Nat.add_le_add_right t.isLt.le 1),
    fun a b hab ↦ Fin.ext (congrArg (Fin.val : Fin (T + 1) → ℕ) hab)⟩
  change ∑ s : Fin (T + 1), f s = ∑ k : Fin (t.val + 1), f (emb k)
  rw [← Finset.sum_map Finset.univ emb]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
  have hts : t.val < s.val := by
    by_contra hle; exact hs (Finset.mem_map.mpr
      ⟨⟨s.val, Nat.lt_succ_of_le (Nat.not_lt.mp hle)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  ext i; rw [Pi.zero_apply]; simp only [f, Matrix.mulVec, dotProduct, controllerBlock_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hK t i s j hts, zero_mul]

private lemma mul_blockLower_state
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m)
    {M : Matrix (StateTrajIdx T n) (StateTrajIdx T n) ℝ}
    (hM : ∀ {r s : Fin (T + 1)} (l j : Fin n), r.val < s.val → M (r, l) (s, j) = 0) :
    K * M ∈ causalControllerSet T n m := fun t i s j hts ↦ by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases htr : t.val < r.val
  · simp [hK t i r l htr]
  · simp [hM l j (lt_of_le_of_lt (Nat.not_lt.mp htr) hts)]

private lemma mul_blockLower_input {M : Matrix (InputTrajIdx T m) (InputTrajIdx T m) ℝ}
    (hM : ∀ {t q : Fin T} (i l : Fin m), t.val < q.val → M (t, i) (q, l) = 0)
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    M * K ∈ causalControllerSet T n m := fun t i s j hts ↦ by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases htq : t.val < q.val
  · simp [hM i l htq]
  · simp [hK q l s j (lt_of_le_of_lt (Nat.not_lt.mp htq) hts)]

private lemma pow_eq_zero_of_strictBlockLower {N : Matrix (InputTrajIdx T m) (InputTrajIdx T m) ℝ}
    (hN : ∀ {t q : Fin T} (i j : Fin m), t.val ≤ q.val → N (t, i) (q, j) = 0) :
    ∀ (d : ℕ) {t q : Fin T} (i j : Fin m), t.val < q.val + d → (N ^ d) (t, i) (q, j) = 0
  | 0, _, _, _, _, htq =>
    (pow_zero N).symm ▸ Matrix.one_apply_ne fun h ↦ htq.ne (congrArg (fun p ↦ p.1.val) h)
  | d + 1, _, q, i, j, htq => by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hrq : r.val ≤ q.val
    · rw [hN l j hrq, mul_zero]
    · rw [pow_eq_zero_of_strictBlockLower hN d i l (by omega), zero_mul]

private lemma pow_T_eq_zero_of_strictBlockLower {N : Matrix (InputTrajIdx T m) (InputTrajIdx T m) ℝ}
    (hN : ∀ {t q : Fin T} (i j : Fin m), t.val ≤ q.val → N (t, i) (q, j) = 0) : N ^ T = 0 := by
  ext ⟨t, i⟩ ⟨q, j⟩
  exact pow_eq_zero_of_strictBlockLower hN T i j (t.isLt.trans_le (Nat.le_add_left T q.val))

private lemma one_sub_geom_sum_eq_inv_of_strictBlockLower
    {N : Matrix (InputTrajIdx T m) (InputTrajIdx T m) ℝ}
    (hN : ∀ {t q : Fin T} (i j : Fin m), t.val ≤ q.val → N (t, i) (q, j) = 0) :
    (1 - N) * (∑ d ∈ Finset.range T, N ^ d) = 1 := by
  rw [Finset.mul_sum, show (∑ d ∈ Finset.range T, (1 - N) * N ^ d) =
      ∑ d ∈ Finset.range T, (N ^ d - N ^ (d + 1)) from
    Finset.sum_congr rfl fun d _ ↦ by rw [sub_mul, one_mul, ← pow_succ'],
    Finset.sum_range_sub' (fun d ↦ N ^ d) T, pow_zero, pow_T_eq_zero_of_strictBlockLower hN,
    sub_zero]

private lemma isUnit_one_sub_of_strictBlockLower
    {N : Matrix (InputTrajIdx T m) (InputTrajIdx T m) ℝ}
    (hN : ∀ {t q : Fin T} (i j : Fin m), t.val ≤ q.val → N (t, i) (q, j) = 0) : IsUnit (1 - N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (one_sub_geom_sum_eq_inv_of_strictBlockLower hN))

private lemma inv_one_sub_blockLower_of_strictBlockLower
    {N : Matrix (InputTrajIdx T m) (InputTrajIdx T m) ℝ}
    (hN : ∀ {t q : Fin T} (i j : Fin m), t.val ≤ q.val → N (t, i) (q, j) = 0)
    {t q : Fin T} (i j : Fin m) (htq : t.val < q.val) : (1 - N)⁻¹ (t, i) (q, j) = 0 := by
  rw [Matrix.inv_eq_right_inv (one_sub_geom_sum_eq_inv_of_strictBlockLower hN), Matrix.sum_apply]
  exact Finset.sum_eq_zero fun d _ ↦
    pow_eq_zero_of_strictBlockLower hN d i j (htq.trans_le (Nat.le_add_right q.val d))

section StateFeedbackEquiv
variable (A : Fin T → Matrix (Fin n) (Fin n) ℝ) (B : Fin T → Matrix (Fin n) (Fin m) ℝ)

private lemma mul_ltvInputMatrix_eq_zero_of_le
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m)
    {t q : Fin T} (i j : Fin m) (htq : t.val ≤ q.val) :
    (K * ltvInputMatrix A B) (t, i) (q, j) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hts : t.val < s.val
  · rw [hK t i s l hts, zero_mul]
  · rw [ltvInputMatrix_eq_zero_of_le A B l j ((Nat.not_lt.mp hts).trans htq), mul_zero]

private lemma mul_ltvDisturbanceMatrix_inv_mem_causalControllerSet
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    K * (ltvDisturbanceMatrix A)⁻¹ ∈ causalControllerSet T n m := by
  rw [ltvDisturbanceMatrix_inv]
  exact mul_blockLower_state hK fun l j hrs ↦ ltvDisturbanceInvMatrix_eq_zero_of_lt A l j hrs

/-- For `K ∈ causalControllerSet T n m`, `K * G⁻¹ * F` is strictly block lower-triangular. -/
theorem mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix_eq_zero_of_le
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m)
    {t q : Fin T} (i j : Fin m) (htq : t.val ≤ q.val) :
    (K * (ltvDisturbanceMatrix A)⁻¹ * ltvInputMatrix A B) (t, i) (q, j) = 0 :=
  mul_ltvInputMatrix_eq_zero_of_le A B
    (mul_ltvDisturbanceMatrix_inv_mem_causalControllerSet A hK) i j htq

/-- For `K ∈ causalControllerSet T n m`, `(K * G⁻¹ * F) ^ T = 0`. -/
theorem pow_mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix_eq_zero
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    (K * (ltvDisturbanceMatrix A)⁻¹ * ltvInputMatrix A B) ^ T = 0 :=
  pow_T_eq_zero_of_strictBlockLower fun i j htq ↦
    mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix_eq_zero_of_le A B hK i j htq

/-- For `K ∈ causalControllerSet T n m`, `1 + K * G⁻¹ * F` is invertible (`IsUnit`). -/
theorem isUnit_one_add_mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    IsUnit (1 + K * (ltvDisturbanceMatrix A)⁻¹ * ltvInputMatrix A B) := by
  rw [← sub_neg_eq_add]
  exact isUnit_one_sub_of_strictBlockLower fun i j htq ↦ by
    rw [Matrix.neg_apply,
      mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix_eq_zero_of_le A B hK i j htq, neg_zero]

/-- For causal state feedback `L ∈ causalControllerSet T n m`, `1 - L * F` is invertible. -/
theorem isUnit_one_sub_mul_ltvInputMatrix
    {L : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hL : L ∈ causalControllerSet T n m) :
    IsUnit (1 - L * ltvInputMatrix A B) :=
  isUnit_one_sub_of_strictBlockLower fun i j htq ↦ mul_ltvInputMatrix_eq_zero_of_le A B hL i j htq

/-- Causal linear state-feedback controller `L := (I + K G⁻¹ F)⁻¹ K G⁻¹` induced by `K`. -/
def inducedStateFeedback (K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) :
    Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ :=
  (1 + K * (ltvDisturbanceMatrix A)⁻¹ * ltvInputMatrix A B)⁻¹ * K * (ltvDisturbanceMatrix A)⁻¹

theorem inducedStateFeedback_def (K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) :
    inducedStateFeedback A B K = (1 + K * (ltvDisturbanceMatrix A)⁻¹ * ltvInputMatrix A B)⁻¹ *
      K * (ltvDisturbanceMatrix A)⁻¹ := rfl

/-- Strictly causal disturbance-feedback controller `K := (I - L F)⁻¹ L G` induced by `L`. -/
def inducedDisturbanceFeedback (L : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) :
    Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ :=
  (1 - L * ltvInputMatrix A B)⁻¹ * L * ltvDisturbanceMatrix A

theorem inducedDisturbanceFeedback_def (L : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) :
    inducedDisturbanceFeedback A B L =
      (1 - L * ltvInputMatrix A B)⁻¹ * L * ltvDisturbanceMatrix A := rfl

/-- `inducedStateFeedback A B K` lies in `causalControllerSet T n m` when `K` does. -/
theorem inducedStateFeedback_mem_causalControllerSet
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    inducedStateFeedback A B K ∈ causalControllerSet T n m := by
  rw [inducedStateFeedback_def, Matrix.mul_assoc]
  refine mul_blockLower_input (fun i l htq ↦ ?_)
    (mul_ltvDisturbanceMatrix_inv_mem_causalControllerSet A hK)
  rw [← sub_neg_eq_add]
  exact inv_one_sub_blockLower_of_strictBlockLower (fun a b hab ↦ by
    rw [Matrix.neg_apply,
      mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix_eq_zero_of_le A B hK a b hab, neg_zero])
    i l htq

/-- Entrywise causality (`t < s → L_{(t, i), (s, j)} = 0`) of `inducedStateFeedback A B K`. -/
theorem inducedStateFeedback_eq_zero_of_lt
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m)
    {t : Fin T} (i : Fin m) {s : Fin (T + 1)} (j : Fin n) (hts : t.val < s.val) :
    inducedStateFeedback A B K (t, i) (s, j) = 0 :=
  inducedStateFeedback_mem_causalControllerSet A B hK t i s j hts

/-- `inducedDisturbanceFeedback A B L` lies in `causalControllerSet T n m` when `L` does. -/
theorem inducedDisturbanceFeedback_mem_causalControllerSet
    {L : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hL : L ∈ causalControllerSet T n m) :
    inducedDisturbanceFeedback A B L ∈ causalControllerSet T n m := by
  rw [inducedDisturbanceFeedback_def]
  refine mul_blockLower_state (mul_blockLower_input (fun i l htq ↦ ?_) hL)
    fun l j hrs ↦ ltvDisturbanceMatrix_eq_zero_of_lt A l j hrs
  exact inv_one_sub_blockLower_of_strictBlockLower
    (fun a b hab ↦ mul_ltvInputMatrix_eq_zero_of_le A B hL a b hab) i l htq

private lemma inducedStateFeedback_mul_closedLoop
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    inducedStateFeedback A B K * (ltvInputMatrix A B * K + ltvDisturbanceMatrix A) = K := by
  set G := ltvDisturbanceMatrix A; set F := ltvInputMatrix A B; set N := K * G⁻¹ * F
  have hdet := (Matrix.isUnit_iff_isUnit_det (1 + N)).mp
    (isUnit_one_add_mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix A B hK)
  have hrhs : K * G⁻¹ * (F * K + G) = (1 + N) * K := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc (K * G⁻¹) F K, Matrix.mul_assoc K G⁻¹ G,
      show G⁻¹ * G = 1 by simp [G], Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, add_comm]
  rw [inducedStateFeedback_def, Matrix.mul_assoc (1 + N)⁻¹ K G⁻¹,
    Matrix.mul_assoc (1 + N)⁻¹ (K * G⁻¹) (F * K + G), hrhs, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Closed-loop trajectory equivalence `L x = K w` for all `w : StateTrajIdx T n → ℝ`. -/
theorem inducedStateFeedback_mulVec_state
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m)
    (w : StateTrajIdx T n → ℝ) : inducedStateFeedback A B K *ᵥ
      (ltvInputMatrix A B *ᵥ (K *ᵥ w) + ltvDisturbanceMatrix A *ᵥ w) = K *ᵥ w := by
  rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mulVec_mulVec,
    inducedStateFeedback_mul_closedLoop A B hK]

/-- Mutual inverse law `inducedDisturbanceFeedback A B (inducedStateFeedback A B K) = K`. -/
theorem inducedDisturbanceFeedback_inducedStateFeedback
    {K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hK : K ∈ causalControllerSet T n m) :
    inducedDisturbanceFeedback A B (inducedStateFeedback A B K) = K := by
  set G := ltvDisturbanceMatrix A; set F := ltvInputMatrix A B; set N := K * G⁻¹ * F
  have hdet := (Matrix.isUnit_iff_isUnit_det (1 + N)).mp
    (isUnit_one_add_mul_ltvDisturbanceMatrix_inv_mul_ltvInputMatrix A B hK)
  have hLF : 1 - inducedStateFeedback A B K * F = (1 + N)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.mul_sub, Matrix.mul_one, inducedStateFeedback_def,
      show (1 + N) * ((1 + N)⁻¹ * K * G⁻¹ * F) = ((1 + N) * (1 + N)⁻¹) * N by
        simp only [N, Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      add_sub_cancel_right]
  have hinv : (1 - inducedStateFeedback A B K * F)⁻¹ = 1 + N :=
    hLF ▸ Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hdet)
  rw [inducedDisturbanceFeedback_def, hinv, inducedStateFeedback_def,
    show (1 + N) * ((1 + N)⁻¹ * K * G⁻¹) * G = ((1 + N) * (1 + N)⁻¹) * K * (G⁻¹ * G) by
      simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, show G⁻¹ * G = 1 by simp [G], Matrix.mul_one]

/-- Mutual inverse law `inducedStateFeedback A B (inducedDisturbanceFeedback A B L) = L`. -/
theorem inducedStateFeedback_inducedDisturbanceFeedback
    {L : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ} (hL : L ∈ causalControllerSet T n m) :
    inducedStateFeedback A B (inducedDisturbanceFeedback A B L) = L := by
  set G := ltvDisturbanceMatrix A; set F := ltvInputMatrix A B; set N := L * F
  have hdet := (Matrix.isUnit_iff_isUnit_det (1 - N)).mp (isUnit_one_sub_mul_ltvInputMatrix A B hL)
  have hKGinv : inducedDisturbanceFeedback A B L * G⁻¹ = (1 - N)⁻¹ * L := by
    rw [inducedDisturbanceFeedback_def, Matrix.mul_assoc _ G G⁻¹, show G * G⁻¹ = 1 by simp [G],
      Matrix.mul_one]
  have h1add : 1 + inducedDisturbanceFeedback A B L * G⁻¹ * F = (1 - N)⁻¹ := by
    rw [hKGinv, Matrix.mul_assoc]; refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, sub_add_cancel]
  rw [inducedStateFeedback_def, Matrix.mul_assoc _ _ G⁻¹,
    show (1 + inducedDisturbanceFeedback A B L * G⁻¹ * F)⁻¹ = 1 - N from
      h1add ▸ Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hdet),
    hKGinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Bijective equivalence between strictly causal disturbance feedback and causal state feedback. -/
def stateDisturbanceFeedbackEquiv : causalControllerSet T n m ≃ causalControllerSet T n m where
  toFun K := ⟨inducedStateFeedback A B K.1, inducedStateFeedback_mem_causalControllerSet A B K.2⟩
  invFun L := ⟨inducedDisturbanceFeedback A B L.1,
    inducedDisturbanceFeedback_mem_causalControllerSet A B L.2⟩
  left_inv K := Subtype.ext (inducedDisturbanceFeedback_inducedStateFeedback A B K.2)
  right_inv L := Subtype.ext (inducedStateFeedback_inducedDisturbanceFeedback A B L.2)

@[simp, grind =] theorem stateDisturbanceFeedbackEquiv_apply_coe (K : causalControllerSet T n m) :
    (stateDisturbanceFeedbackEquiv A B K : Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) =
      inducedStateFeedback A B K.1 := rfl

@[simp, grind =] theorem stateDisturbanceFeedbackEquiv_symm_apply_coe
    (L : causalControllerSet T n m) : ((stateDisturbanceFeedbackEquiv A B).symm L :
      Matrix (InputTrajIdx T m) (StateTrajIdx T n) ℝ) = inducedDisturbanceFeedback A B L.1 := rfl

end StateFeedbackEquiv

end CausalControllers

end Papers.arxiv_2304_06783

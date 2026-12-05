module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Lin, Shaowei Cai, Mengchuan Zou, and Jinkun Lin, "New Characterizations and Efficient Local
Search for General Integer Linear Programming", arXiv:2305.00188v1,
https://arxiv.org/abs/2305.00188. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_00188.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Local Domain Reduction, Lift Move Operator, and Unit Incremental Move

This module formalizes the local domain reduction procedure, the lift move operator $lm(x_j, x)$,
the lift score $score_{lm}$, and the unit incremental fallback move in Improve mode from
Lin, Cai, Zou, and Lin, *New Characterizations and Efficient Local Search for General Integer
Linear Programming* (`arXiv:2305.00188v1`):

- **Local domain reduction** (`constraintLocalDomain`, `localFeasibleDomain`,
  `localFeasibleDomain_eq_biInter_ne_zero`, `localFeasibleLower`, `localFeasibleUpper`,
  `mem_localFeasibleDomain_iff_bounds`): exact characterization of the set of integer values
  for a single variable $x_j$ preserving feasibility of all constraints and global bounds, and its
  closed-form intersection formula over constraints with $A_{ij} \ne 0$.
- **Lift move operator and lift score** (`liftMoveVal`, `liftMove`,
  `localFeasibleUpper_ne_top_of_bddBelow`, `localFeasibleLower_ne_bot_of_bddBelow`,
  `liftMoveVal_mem_localFeasibleDomain`, `isFeasible_liftMove`,
  `obj_liftMove_le_of_mem_localFeasibleDomain`, `liftScore`, `liftScore_nonneg`,
  `liftScore_pos_iff_exists_feasible_better_single`): feasibility preservation, finiteness of the
  improving extreme point when the objective is bounded below, single-coordinate optimality over
  the local feasible domain, and strict positivity of the lift score.
- **Unit incremental move in Improve mode** (`unitIncMove`, `obj_unitIncMove_of_ne_zero`,
  `isOptimal_of_no_bound_respecting_unitInc`): strict objective decrease along nonzero objective
  coordinates and global optimality when every improving unit step violates a variable bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00188

open Optimization.IntegerProgramming

/-! ### Local domain reduction -/

/-- The constraint-level local domain $ldc(x_j, con_i, x)$ of variable `j` in linear constraint `i`
at integer assignment `x`: $[x_j + \lceil \Delta_i(x)/A_{ij} \rceil, +\infty)$ when $A_{ij} < 0$,
and $(-\infty, x_j + \lfloor \Delta_i(x)/A_{ij} \rfloor]$ otherwise. -/
noncomputable def constraintLocalDomain {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) : Set ℤ :=
  if Q.A i j < 0 then
    Set.Ici (x j + ⌈Q.slack i x / Q.A i j⌉)
  else
    Set.Iic (x j + ⌊Q.slack i x / Q.A i j⌋)

/-- Definitional equality for `constraintLocalDomain`. -/
lemma constraintLocalDomain_def {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) :
    constraintLocalDomain Q j i x =
      if Q.A i j < 0 then
        Set.Ici (x j + ⌈Q.slack i x / Q.A i j⌉)
      else
        Set.Iic (x j + ⌊Q.slack i x / Q.A i j⌋) :=
  rfl

/-- Membership characterization for `constraintLocalDomain`. -/
@[simp, grind =]
lemma mem_constraintLocalDomain_iff {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) (v : ℤ) :
    v ∈ constraintLocalDomain Q j i x ↔
      (Q.A i j < 0 → x j + ⌈Q.slack i x / Q.A i j⌉ ≤ v) ∧
        (¬ Q.A i j < 0 → v ≤ x j + ⌊Q.slack i x / Q.A i j⌋) := by
  rw [constraintLocalDomain_def]
  split_ifs with hneg <;> simp [hneg]

private lemma satisfiesConstraint_update_iff_mem_constraintLocalDomain {m n : Type*}
    [DecidableEq n] [Fintype n] (Q : BoundedILPInstance m n) (j : n) (i : m)
    (x : n → ℤ) (v : ℤ) (hij : Q.A i j ≠ 0) :
    Q.SatisfiesConstraint i (Function.update x j v) ↔ v ∈ constraintLocalDomain Q j i x := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg, Q.slack_update, sub_nonneg,
    mem_constraintLocalDomain_iff]
  by_cases hneg : Q.A i j < 0
  · simp only [hneg, forall_true_left, not_true_eq_false, IsEmpty.forall_iff, and_true]
    rw [← le_sub_iff_add_le', Int.ceil_le, Int.cast_sub, div_le_iff_of_neg hneg, mul_comm]
  · have hpos : 0 < Q.A i j := lt_of_le_of_ne (not_lt.mp hneg) hij.symm
    simp only [hneg, IsEmpty.forall_iff, not_false_eq_true, forall_true_left, true_and]
    rw [← sub_le_iff_le_add', Int.le_floor, Int.cast_sub, le_div_iff₀ hpos, mul_comm]

/-- The local feasible domain $lfd(x_j, x)$ of variable `j` at integer assignment `x`, consisting
of all integer values `v` for `x j` such that `Function.update x j v` is feasible for `Q`. -/
def localFeasibleDomain {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : Set ℤ :=
  {v : ℤ | Q.IsFeasible (Function.update x j v)}

/-- Definitional equality for `localFeasibleDomain`. -/
lemma localFeasibleDomain_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    localFeasibleDomain Q j x = {v : ℤ | Q.IsFeasible (Function.update x j v)} :=
  rfl

/-- Membership in `localFeasibleDomain Q j x` holds if and only if `Function.update x j v` is
feasible. -/
@[simp, grind =]
lemma mem_localFeasibleDomain_iff {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) (v : ℤ) :
    v ∈ localFeasibleDomain Q j x ↔ Q.IsFeasible (Function.update x j v) :=
  Iff.rfl

/-- If `x` is feasible, its current coordinate `x j` belongs to `localFeasibleDomain Q j x`. -/
lemma self_mem_localFeasibleDomain {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) :
    x j ∈ localFeasibleDomain Q j x := by
  simpa using hx

/-- Closed-form intersection representation of `localFeasibleDomain Q j x` at a feasible point `x`:
the intersection of `constraintLocalDomain Q j i x` over all constraints `i` containing `x j`
($A_{ij} \ne 0$) together with the global variable bounds $[x_j^l, x_j^u]$. -/
theorem localFeasibleDomain_eq_biInter_ne_zero {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) :
    localFeasibleDomain Q j x =
      (⋂ i ∈ {i : m | Q.A i j ≠ 0}, constraintLocalDomain Q j i x) ∩
        {v : ℤ | Q.SatisfiesVarBounds j v} := by
  ext v
  simp only [mem_localFeasibleDomain_iff, Q.isFeasible_def,
    ILPInstance.isFeasible_iff_forall_satisfiesConstraint, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · intro hv
    refine ⟨fun i hij ↦ ?_, ?_⟩
    · exact (satisfiesConstraint_update_iff_mem_constraintLocalDomain Q j i x v hij).mp (hv.1 i)
    · simpa using hv.2 j
  · rintro ⟨hcon, hbnd⟩
    refine ⟨fun i ↦ ?_, Q.satisfiesBounds_update hx.2 hbnd⟩
    by_cases hij : Q.A i j = 0
    · rw [Q.toILP.satisfiesConstraint_iff_slack_nonneg, Q.toILP.slack_update, Q.toILP_A, hij,
        zero_mul, sub_zero]
      exact (Q.toILP.satisfiesConstraint_iff_slack_nonneg i x).mp (hx.1 i)
    · exact (satisfiesConstraint_update_iff_mem_constraintLocalDomain Q j i x v hij).mpr
        (hcon i hij)

/-- The extended lower bound $\inf lfd(x_j, x) \in \mathbb{Z} \cup \{-\infty\}$ of the local
feasible domain of variable `j` at `x`. -/
noncomputable def localFeasibleLower {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : WithBot ℤ :=
  sInf ((fun v : ℤ ↦ (v : WithBot ℤ)) '' localFeasibleDomain Q j x)

/-- Definitional equality for `localFeasibleLower`. -/
lemma localFeasibleLower_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    localFeasibleLower Q j x =
      sInf ((fun v : ℤ ↦ (v : WithBot ℤ)) '' localFeasibleDomain Q j x) :=
  rfl

/-- The extended upper bound $\sup lfd(x_j, x) \in \mathbb{Z} \cup \{+\infty\}$ of the local
feasible domain of variable `j` at `x`. -/
noncomputable def localFeasibleUpper {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : WithTop ℤ :=
  sSup ((fun v : ℤ ↦ (v : WithTop ℤ)) '' localFeasibleDomain Q j x)

/-- Definitional equality for `localFeasibleUpper`. -/
lemma localFeasibleUpper_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    localFeasibleUpper Q j x =
      sSup ((fun v : ℤ ↦ (v : WithTop ℤ)) '' localFeasibleDomain Q j x) :=
  rfl

private lemma bddBelow_of_sInf_coe_image_eq_coe {S : Set ℤ} {l : ℤ}
    (h : sInf ((fun v : ℤ ↦ (v : WithBot ℤ)) '' S) = (l : WithBot ℤ)) :
    BddBelow S := by
  by_contra hnbdd
  have hnbdd' : ¬ BddBelow ((fun a : ℤ ↦ (a : WithBot ℤ)) ⁻¹' ((fun v : ℤ ↦ (v : WithBot ℤ)) '' S))
    := by rwa [Set.preimage_image_eq S WithBot.coe_injective]
  have hbot : sInf ((fun v : ℤ ↦ (v : WithBot ℤ)) '' S) = ⊥ := by
    dsimp only [sInf, WithBot.instInfSet]
    simp only [hnbdd', ↓reduceIte, ite_self]
  rw [h] at hbot
  exact WithBot.coe_ne_bot hbot

private lemma bddAbove_of_sSup_coe_image_eq_coe {S : Set ℤ} {u : ℤ}
    (h : sSup ((fun v : ℤ ↦ (v : WithTop ℤ)) '' S) = (u : WithTop ℤ)) :
    BddAbove S := by
  by_contra hnbdd
  have hnbdd' : ¬ BddAbove ((fun a : ℤ ↦ (a : WithTop ℤ)) ⁻¹' ((fun v : ℤ ↦ (v : WithTop ℤ)) '' S))
    := by rwa [Set.preimage_image_eq S WithTop.coe_injective]
  have htop : sSup ((fun v : ℤ ↦ (v : WithTop ℤ)) '' S) = ⊤ := by
    dsimp only [sSup, WithTop.instSupSet]
    simp only [hnbdd', ↓reduceIte, ite_self]
  rw [h] at htop
  exact WithTop.coe_ne_top htop

/-- At a feasible point `x`, `localFeasibleLower Q j x` equals a finite integer `l` if and only if
`l` is the least element of `localFeasibleDomain Q j x`. -/
lemma localFeasibleLower_eq_coe_iff {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) (l : ℤ) :
    localFeasibleLower Q j x = (l : WithBot ℤ) ↔ IsLeast (localFeasibleDomain Q j x) l := by
  set S := localFeasibleDomain Q j x
  have hne : S.Nonempty := ⟨x j, self_mem_localFeasibleDomain Q j hx⟩
  rw [localFeasibleLower_def]
  constructor
  · intro h
    have hbdd : BddBelow S := bddBelow_of_sInf_coe_image_eq_coe h
    have heq : sInf S = l := WithBot.coe_inj.mp ((WithBot.coe_sInf' hbdd).trans h)
    exact heq ▸ ⟨Int.csInf_mem hne hbdd, fun _ hv ↦ csInf_le hbdd hv⟩
  · intro h
    have hbdd : BddBelow S := ⟨l, h.2⟩
    exact (WithBot.coe_sInf' hbdd).symm.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) h.csInf_eq)

/-- At a feasible point `x`, `localFeasibleUpper Q j x` equals a finite integer `u` if and only if
`u` is the greatest element of `localFeasibleDomain Q j x`. -/
lemma localFeasibleUpper_eq_coe_iff {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) (u : ℤ) :
    localFeasibleUpper Q j x = (u : WithTop ℤ) ↔ IsGreatest (localFeasibleDomain Q j x) u := by
  set S := localFeasibleDomain Q j x
  have hne : S.Nonempty := ⟨x j, self_mem_localFeasibleDomain Q j hx⟩
  rw [localFeasibleUpper_def]
  constructor
  · intro h
    have hbdd : BddAbove S := bddAbove_of_sSup_coe_image_eq_coe h
    have heq : sSup S = u := WithTop.coe_inj.mp ((WithTop.coe_sSup' hbdd).trans h)
    exact heq ▸ ⟨Int.csSup_mem hne hbdd, fun _ hv ↦ le_csSup hbdd hv⟩
  · intro h
    have hbdd : BddAbove S := ⟨u, h.2⟩
    exact (WithTop.coe_sSup' hbdd).symm.trans (congrArg (fun z : ℤ ↦ (z : WithTop ℤ)) h.csSup_eq)

private lemma exists_mem_le_of_localFeasibleLower_le {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) {v : ℤ}
    (hl : localFeasibleLower Q j x ≤ (v : WithBot ℤ)) :
    ∃ w ∈ localFeasibleDomain Q j x, w ≤ v := by
  cases hlow : localFeasibleLower Q j x with
  | bot =>
    set S := localFeasibleDomain Q j x
    have hnbdd : ¬ BddBelow S := fun hbdd ↦ WithBot.bot_ne_coe <| hlow.symm.trans <|
      (localFeasibleLower_eq_coe_iff Q j hx (sInf S)).mpr
        ⟨Int.csInf_mem ⟨x j, self_mem_localFeasibleDomain Q j hx⟩ hbdd, fun _ hw ↦ csInf_le hbdd hw⟩
    simp only [BddBelow, lowerBounds, Set.Nonempty, Set.mem_ofPred_eq, not_exists, not_forall,
      not_le] at hnbdd
    rcases hnbdd v with ⟨w, hw, hwv⟩
    exact ⟨w, hw, hwv.le⟩
  | coe l =>
    rw [hlow, WithBot.coe_le_coe] at hl
    exact ⟨l, ((localFeasibleLower_eq_coe_iff Q j hx l).mp hlow).1, hl⟩

private lemma exists_mem_ge_of_le_localFeasibleUpper {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) {v : ℤ}
    (hu : (v : WithTop ℤ) ≤ localFeasibleUpper Q j x) :
    ∃ w ∈ localFeasibleDomain Q j x, v ≤ w := by
  cases hup : localFeasibleUpper Q j x with
  | top =>
    set S := localFeasibleDomain Q j x
    have hnbdd : ¬ BddAbove S := fun hbdd ↦ WithTop.top_ne_coe <| hup.symm.trans <|
      (localFeasibleUpper_eq_coe_iff Q j hx (sSup S)).mpr
        ⟨Int.csSup_mem ⟨x j, self_mem_localFeasibleDomain Q j hx⟩ hbdd, fun _ hw ↦ le_csSup hbdd hw⟩
    simp only [BddAbove, upperBounds, Set.Nonempty, Set.mem_ofPred_eq, not_exists, not_forall,
      not_le] at hnbdd
    rcases hnbdd v with ⟨w, hw, hvw⟩
    exact ⟨w, hw, hvw.le⟩
  | coe u =>
    rw [hup, WithTop.coe_le_coe] at hu
    exact ⟨u, ((localFeasibleUpper_eq_coe_iff Q j hx u).mp hup).1, hu⟩

private lemma update_eq_add_zsmul_single {n : Type*} [DecidableEq n]
    (x : n → ℤ) (j : n) (v : ℤ) :
    Function.update x j v = x + (v - x j) • Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]

/-- At a feasible point `x`, an integer `v` lies in `localFeasibleDomain Q j x` if and only if
`localFeasibleLower Q j x ≤ v ≤ localFeasibleUpper Q j x`. -/
theorem mem_localFeasibleDomain_iff_bounds {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) (v : ℤ) :
    v ∈ localFeasibleDomain Q j x ↔
      localFeasibleLower Q j x ≤ (v : WithBot ℤ) ∧
        (v : WithTop ℤ) ≤ localFeasibleUpper Q j x := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · cases hlow : localFeasibleLower Q j x with
      | bot => exact bot_le
      | coe l =>
        rw [WithBot.coe_le_coe]
        exact ((localFeasibleLower_eq_coe_iff Q j hx l).mp hlow).2 hv
    · cases hup : localFeasibleUpper Q j x with
      | top => exact le_top
      | coe u =>
        rw [WithTop.coe_le_coe]
        exact ((localFeasibleUpper_eq_coe_iff Q j hx u).mp hup).2 hv
  · rintro ⟨hl, hu⟩
    rcases lt_trichotomy v (x j) with hvx | rfl | hxv
    · rcases exists_mem_le_of_localFeasibleLower_le Q j hx hl with ⟨w, hw, hwv⟩
      rw [mem_localFeasibleDomain_iff] at hw ⊢
      have hx_eq : x = Function.update x j w + (x j - w) • Pi.single j 1 := by
        rw [update_eq_add_zsmul_single]; ext k; simp; ring
      have hv_eq : Function.update x j v = Function.update x j w + (v - w) • Pi.single j 1 := by
        rw [update_eq_add_zsmul_single, update_eq_add_zsmul_single]
        ext k; by_cases hk : k = j <;> simp [hk]
      rw [hv_eq]
      exact Q.isFeasible_add_smul_single_of_between (by omega) hx_eq hw hx (by omega) (by omega)
    · exact self_mem_localFeasibleDomain Q j hx
    · rcases exists_mem_ge_of_le_localFeasibleUpper Q j hx hu with ⟨w, hw, hvw⟩
      rw [mem_localFeasibleDomain_iff] at hw ⊢
      rw [update_eq_add_zsmul_single]
      exact Q.isFeasible_add_smul_single_of_between (by omega) (update_eq_add_zsmul_single x j w)
        hx hw (by omega) (by omega)

/-! ### Lift move operator and lift score -/

/-- The target value assigned to `x j` by the lift move operator $lm(x_j, x)$: the upper bound of
`localFeasibleDomain Q j x` when $c_j < 0$, the lower bound when $c_j > 0$, and `x j` otherwise
(or when the corresponding bound is infinite). -/
noncomputable def liftMoveVal {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : ℤ :=
  if Q.c j < 0 then
    match localFeasibleUpper Q j x with
    | (u : ℤ) => u
    | ⊤ => x j
  else if 0 < Q.c j then
    match localFeasibleLower Q j x with
    | (l : ℤ) => l
    | ⊥ => x j
  else
    x j

/-- Definitional equality for `liftMoveVal`. -/
lemma liftMoveVal_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    liftMoveVal Q j x =
      if Q.c j < 0 then
        match localFeasibleUpper Q j x with
        | (u : ℤ) => u
        | ⊤ => x j
      else if 0 < Q.c j then
        match localFeasibleLower Q j x with
        | (l : ℤ) => l
        | ⊥ => x j
      else
        x j :=
  rfl

/-- The lift move operator $lm(x_j, x)$ updating coordinate `j` of `x` to `liftMoveVal Q j x`. -/
noncomputable def liftMove {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : n → ℤ :=
  Function.update x j (liftMoveVal Q j x)

/-- Definitional equality for `liftMove`. -/
lemma liftMove_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    liftMove Q j x = Function.update x j (liftMoveVal Q j x) :=
  rfl

/-- Applying `liftMove Q j x` at coordinate `j` yields `liftMoveVal Q j x`. -/
@[simp]
lemma liftMove_apply_same {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    liftMove Q j x j = liftMoveVal Q j x := by
  rw [liftMove_def]
  exact Function.update_self j (liftMoveVal Q j x) x

/-- Applying `liftMove Q j x` at any coordinate `k ≠ j` leaves `x k` unchanged. -/
@[simp]
lemma liftMove_apply_ne {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) {k : n} (hk : k ≠ j) :
    liftMove Q j x k = x k := by
  rw [liftMove_def]
  exact Function.update_of_ne hk (liftMoveVal Q j x) x

/-- When the objective is bounded below on the feasible region and $c_j < 0$, the local feasible
domain at any feasible point `x` has a finite upper bound (`localFeasibleUpper Q j x ≠ ⊤`). -/
theorem localFeasibleUpper_ne_top_of_bddBelow {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hx : Q.IsFeasible x) (hc : Q.c j < 0) :
    localFeasibleUpper Q j x ≠ ⊤ := by
  intro htop
  rcases hbdd with ⟨B, hB⟩
  set N : ℤ := ⌈(B - Q.obj x) / Q.c j⌉ + x j + 1
  rcases exists_mem_ge_of_le_localFeasibleUpper Q j hx (by rw [htop]; exact le_top :
      ((N : ℤ) : WithTop ℤ) ≤ localFeasibleUpper Q j x) with ⟨w, hw, hNw⟩
  have hobj_ge : B ≤ Q.obj x + Q.c j * ((w : ℝ) - (x j : ℝ)) := by
    simpa [Q.obj_update] using hB ⟨Function.update x j w, hw, rfl⟩
  have hceil_lt : (⌈(B - Q.obj x) / Q.c j⌉ : ℝ) < (w : ℝ) - (x j : ℝ) := by
    simpa [Int.cast_sub] using (Int.cast_lt (R :=
      ℝ).mpr (by omega : ⌈(B - Q.obj x) / Q.c j⌉ < w - x j))
  have hmul_lt := (div_lt_iff_of_neg hc).mp (lt_of_le_of_lt (Int.le_ceil _) hceil_lt)
  linarith

/-- When the objective is bounded below on the feasible region and $c_j > 0$, the local feasible
domain at any feasible point `x` has a finite lower bound (`localFeasibleLower Q j x ≠ ⊥`). -/
theorem localFeasibleLower_ne_bot_of_bddBelow {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hx : Q.IsFeasible x) (hc : 0 < Q.c j) :
    localFeasibleLower Q j x ≠ ⊥ := by
  intro hbot
  rcases hbdd with ⟨B, hB⟩
  set N : ℤ := ⌊(B - Q.obj x) / Q.c j⌋ + x j - 1
  rcases exists_mem_le_of_localFeasibleLower_le Q j hx (by rw [hbot]; exact bot_le :
      localFeasibleLower Q j x ≤ ((N : ℤ) : WithBot ℤ)) with ⟨w, hw, hwN⟩
  have hobj_ge : B ≤ Q.obj x + Q.c j * ((w : ℝ) - (x j : ℝ)) := by
    simpa [Q.obj_update] using hB ⟨Function.update x j w, hw, rfl⟩
  have hfloor_gt : (w : ℝ) - (x j : ℝ) < (⌊(B - Q.obj x) / Q.c j⌋ : ℝ) := by
    simpa [Int.cast_sub] using (Int.cast_lt (R :=
      ℝ).mpr (by omega : w - x j < ⌊(B - Q.obj x) / Q.c j⌋))
  have hmul_lt := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hfloor_gt (Int.floor_le _))
  linarith

/-- At any feasible point `x`, `liftMoveVal Q j x` belongs to `localFeasibleDomain Q j x`. -/
theorem liftMoveVal_mem_localFeasibleDomain {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) :
    liftMoveVal Q j x ∈ localFeasibleDomain Q j x := by
  rw [liftMoveVal_def]
  split_ifs with hneg hpos
  · cases hup : localFeasibleUpper Q j x with
    | top => exact self_mem_localFeasibleDomain Q j hx
    | coe u => exact ((localFeasibleUpper_eq_coe_iff Q j hx u).mp hup).1
  · cases hlow : localFeasibleLower Q j x with
    | bot => exact self_mem_localFeasibleDomain Q j hx
    | coe l => exact ((localFeasibleLower_eq_coe_iff Q j hx l).mp hlow).1
  · exact self_mem_localFeasibleDomain Q j hx

/-- Every lift move applied to a feasible solution `x` produces a feasible solution. -/
theorem isFeasible_liftMove {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) :
    Q.IsFeasible (liftMove Q j x) :=
  liftMoveVal_mem_localFeasibleDomain Q j hx

/-- Single-coordinate optimality of `liftMove`: when the objective is bounded below on the
feasible set, `liftMove Q j x` achieves an objective value no worse than `Function.update x j v`
for every `v ∈ localFeasibleDomain Q j x`. -/
theorem obj_liftMove_le_of_mem_localFeasibleDomain {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hx : Q.IsFeasible x)
    {v : ℤ} (hv : v ∈ localFeasibleDomain Q j x) :
    Q.obj (liftMove Q j x) ≤ Q.obj (Function.update x j v) := by
  rw [liftMove_def, Q.obj_update, Q.obj_update, liftMoveVal_def]
  split_ifs with hneg hpos
  · have hntop := localFeasibleUpper_ne_top_of_bddBelow Q j hbdd hx hneg
    cases hup : localFeasibleUpper Q j x with
    | top => exact False.elim (hntop hup)
    | coe u =>
      have hvuR : (v : ℝ) ≤ (u : ℝ) :=
        Int.cast_le.mpr (((localFeasibleUpper_eq_coe_iff Q j hx u).mp hup).2 hv)
      nlinarith
  · have hnbot := localFeasibleLower_ne_bot_of_bddBelow Q j hbdd hx hpos
    cases hlow : localFeasibleLower Q j x with
    | bot => exact False.elim (hnbot hlow)
    | coe l =>
      have hlvR : (l : ℝ) ≤ (v : ℝ) :=
        Int.cast_le.mpr (((localFeasibleLower_eq_coe_iff Q j hx l).mp hlow).2 hv)
      nlinarith
  · have hc0 : Q.c j = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp [hc0]

/-- The lift score $score_{lm}(lm(x_j, x)) = obj(x) - obj(lm(x_j, x))$ measuring the objective
improvement achieved by performing a lift move on variable `j`. -/
noncomputable def liftScore {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : ℝ :=
  Q.obj x - Q.obj (liftMove Q j x)

/-- Definitional equality for `liftScore`. -/
lemma liftScore_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    liftScore Q j x = Q.obj x - Q.obj (liftMove Q j x) :=
  rfl

/-- At any feasible point `x`, the lift score of every variable `j` is nonnegative. -/
theorem liftScore_nonneg {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ} (hx : Q.IsFeasible x) :
    0 ≤ liftScore Q j x := by
  rw [liftScore_def, sub_nonneg, liftMove_def, Q.obj_update, liftMoveVal_def]
  split_ifs with hneg hpos
  · cases hup : localFeasibleUpper Q j x with
    | top => simp
    | coe u =>
      have hxuR : (x j : ℝ) ≤ (u : ℝ) := Int.cast_le.mpr <|
        ((localFeasibleUpper_eq_coe_iff Q j hx u).mp hup).2 (self_mem_localFeasibleDomain Q j hx)
      nlinarith
  · cases hlow : localFeasibleLower Q j x with
    | bot => simp
    | coe l =>
      have hlxR : (l : ℝ) ≤ (x j : ℝ) := Int.cast_le.mpr <|
        ((localFeasibleLower_eq_coe_iff Q j hx l).mp hlow).2 (self_mem_localFeasibleDomain Q j hx)
      nlinarith
  · simp

/-- When the objective is bounded below on the feasible set, the lift score of variable `j` at a
feasible solution `x` is strictly positive if and only if some single-coordinate update of `x j`
remains feasible and strictly decreases the objective. -/
theorem liftScore_pos_iff_exists_feasible_better_single {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hx : Q.IsFeasible x) :
    0 < liftScore Q j x ↔
      ∃ v : ℤ, Q.IsFeasible (Function.update x j v) ∧ Q.obj (Function.update x j v) < Q.obj x := by
  rw [liftScore_def, sub_pos]
  constructor
  · intro hlt
    exact ⟨liftMoveVal Q j x, liftMoveVal_mem_localFeasibleDomain Q j hx, hlt⟩
  · rintro ⟨v, hv_feas, hv_lt⟩
    exact lt_of_le_of_lt
      (obj_liftMove_le_of_mem_localFeasibleDomain Q j hbdd hx hv_feas) hv_lt

/-! ### Unit incremental move in Improve mode -/

/-- The unit incremental move in Improve mode: increments `x j` by `1` if $c_j < 0$ and decrements
`x j` by `1` otherwise. -/
noncomputable def unitIncMove {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) : n → ℤ :=
  if Q.c j < 0 then
    Function.update x j (x j + 1)
  else
    Function.update x j (x j - 1)

/-- Definitional equality for `unitIncMove`. -/
lemma unitIncMove_def {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) :
    unitIncMove Q j x =
      if Q.c j < 0 then
        Function.update x j (x j + 1)
      else
        Function.update x j (x j - 1) :=
  rfl

/-- For every variable `j` with nonzero objective coefficient $c_j \ne 0$, performing
`unitIncMove Q j x` decreases the objective value by $|c_j| > 0$. -/
theorem obj_unitIncMove_of_ne_zero {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) (hc : Q.c j ≠ 0) :
    Q.obj (unitIncMove Q j x) = Q.obj x - |Q.c j| ∧ Q.obj (unitIncMove Q j x) < Q.obj x := by
  rw [unitIncMove_def]
  split_ifs with hneg
  · rw [Q.obj_update, abs_of_neg hneg]; push_cast; exact ⟨by ring, by linarith⟩
  · have hpos : 0 < Q.c j := lt_of_le_of_ne (not_lt.mp hneg) hc.symm
    rw [Q.obj_update, abs_of_pos hpos]; push_cast; exact ⟨by ring, by linarith⟩

private lemma le_of_not_satisfiesVarBounds_add_one {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {a b : ℤ}
    (ha : Q.SatisfiesVarBounds j a) (ha1 : ¬ Q.SatisfiesVarBounds j (a + 1))
    (hb : Q.SatisfiesVarBounds j b) : b ≤ a := by
  rw [Q.satisfiesVarBounds_def] at ha ha1 hb
  have hnot_top : ¬ (((a + 1 : ℤ) : WithTop ℤ) ≤ Q.ub j) := fun htop ↦
    ha1 ⟨le_trans ha.1 (WithBot.coe_le_coe.mpr (by omega)), htop⟩
  cases hub : Q.ub j with
  | top => rw [hub] at hnot_top; exact False.elim (hnot_top le_top)
  | coe u =>
    rw [hub, WithTop.coe_le_coe] at hnot_top ha hb
    omega

private lemma ge_of_not_satisfiesVarBounds_sub_one {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {a b : ℤ}
    (ha : Q.SatisfiesVarBounds j a) (ha1 : ¬ Q.SatisfiesVarBounds j (a - 1))
    (hb : Q.SatisfiesVarBounds j b) : a ≤ b := by
  rw [Q.satisfiesVarBounds_def] at ha ha1 hb
  have hnot_bot : ¬ (Q.lb j ≤ ((a - 1 : ℤ) : WithBot ℤ)) := fun hbot ↦
    ha1 ⟨hbot, le_trans (WithTop.coe_le_coe.mpr (by omega)) ha.2⟩
  cases hlb : Q.lb j with
  | bot => rw [hlb] at hnot_bot; exact False.elim (hnot_bot bot_le)
  | coe l =>
    rw [hlb, WithBot.coe_le_coe] at hnot_bot ha hb
    omega

/-- Optimality criterion for Improve mode: if `x` is feasible and for every variable `j` appearing
in the objective ($c_j \ne 0$) the unit incremental move violates the global variable bounds,
then `x` is globally optimal for `Q`. -/
theorem isOptimal_of_no_bound_respecting_unitInc {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) {x : n → ℤ} (hx : Q.IsFeasible x)
    (hno : ∀ j : n, Q.c j ≠ 0 → ¬ Q.SatisfiesBounds (unitIncMove Q j x)) :
    Q.IsOptimal x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  simp only [BoundedILPInstance.obj_def, ILPInstance.obj_def, BoundedILPInstance.toILP_c,
    dotProduct, Pi.intCastAddMonoidHom_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases lt_trichotomy (Q.c j) 0 with hneg | hzero | hpos
  · have hnb : ¬ Q.SatisfiesBounds (Function.update x j (x j + 1)) := by
      simpa [unitIncMove_def, hneg] using hno j (ne_of_lt hneg)
    have hyx : y j ≤ x j := le_of_not_satisfiesVarBounds_add_one Q j (hx.2 j)
      (fun hok ↦ hnb (Q.satisfiesBounds_update hx.2 hok)) (hy.2 j)
    exact mul_le_mul_of_nonpos_left (Int.cast_le.mpr hyx) hneg.le
  · simp [hzero]
  · have hnb : ¬ Q.SatisfiesBounds (Function.update x j (x j - 1)) := by
      simpa [unitIncMove_def, not_lt.mpr hpos.le] using hno j (ne_of_gt hpos)
    have hxy : x j ≤ y j := ge_of_not_satisfiesVarBounds_sub_one Q j (hx.2 j)
      (fun hok ↦ hnb (Q.satisfiesBounds_update hx.2 hok)) (hy.2 j)
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hxy) hpos.le

end Papers.arxiv_2305_00188

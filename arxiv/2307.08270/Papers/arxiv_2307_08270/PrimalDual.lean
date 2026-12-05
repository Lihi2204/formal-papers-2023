module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Extending the primal-dual
   2-approximation algorithm beyond uncrossable set families", arXiv:2307.08270,
   https://arxiv.org/abs/2307.08270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2307_08270.CoreDegreeBound
public import Papers.arxiv_2307_08270.Uncrossing

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primal-Dual 2-Approximation Algorithm and Proof of Theorem 1

Formalizes the LP relaxation `(P)`, dual program `(D)`, weak LP duality, the two-phase
Williamson–Goemans–Mihail–Vazirani primal-dual algorithm (Phase 1 uniform dual raising on cores
and Phase 2 reverse delete), and Theorem 1 of Zeev Nutov, "Extending the
primal-dual 2-approximation algorithm beyond uncrossable set families" (`arXiv:2307.08270`).

## Main definitions

- `IsPrimalFeasible`, `IsDualFeasible`, `IsTightEdge`, `primalObj`, `dualObj`, `coverCost`:
  LP relaxation `(P)` and dual `(D)` for Set Family Edge Cover.
- `DualRaiseStep`, `PrimalDualOutput`: trace record and output of the primal-dual algorithm.
- `reverseDeleteAux`, `reverseDelete`: Phase 2 reverse-delete procedure.
- `primalDualRun`: full two-phase primal-dual algorithm (Phase 1 + Phase 2).

## Main results

- `dualObj_le_primalObj`, `dualObj_le_coverCost`: weak LP duality between `(P)` and `(D)`.
- `reverseDelete_prefix_isMinimalCover`: reverse-delete prefix minimality invariant.
- `primalDual_two_approx_edges` and `theorem_main` (Theorem `\label{t:main}`): for any finite
  graph `G` with nonnegative edge costs `c` and any semi-uncrossable set family `ℱ` covered by
  `G`, the primal-dual algorithm terminates in at most `|E(G)|` Phase-1 iterations, outputs a
  feasible cover `I ⊆ E(G)` and dual-feasible `y` with `cost(I) ≤ 2 · dualObj(y)`, and achieves
  approximation ratio `2` against both the LP relaxation `(P)` and every feasible edge cover.
- `theorem_main_nonvacuous`: concrete non-degenerate witness on a non-uncrossable semi-uncrossable
  family with non-uniform positive edge costs.
-/

public section

namespace Papers.arxiv_2307_08270

section LinearProgram

variable {V : Type*}

/-- Primal LP objective `∑ e ∈ E, c_e x_e` of `(P)` (`arXiv:2307.08270`, Section 3). -/
def primalObj (E : Finset (Sym2 V)) (c x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ E, c e * x e

/-- Dual LP objective `∑ S ∈ ℱ, y_S` of `(D)` (`arXiv:2307.08270`, Section 3). -/
def dualObj (ℱ : Finset (Finset V)) (y : Finset V → ℝ) : ℝ :=
  ∑ S ∈ ℱ, y S

/-- Total cost `∑ e ∈ I, c_e` of an edge set `I`. -/
def coverCost (I : Finset (Sym2 V)) (c : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ I, c e

/-- Dual load `∑_{S ∈ ℱ : e ∈ δ(S)} y_S` on an edge `e`. -/
def dualLoad [DecidableEq V] (ℱ : Finset (Finset V)) (y : Finset V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ S ∈ ℱ.filter fun S ↦ coversEdge e S, y S

/-- Feasibility of `x` for the primal LP relaxation `(P)` (`arXiv:2307.08270`, Section 3). -/
def IsPrimalFeasible [DecidableEq V] (E : Finset (Sym2 V)) (ℱ : Finset (Finset V))
    (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ x e) ∧ ∀ S ∈ ℱ, 1 ≤ ∑ e ∈ edgeCut E S, x e

/-- Feasibility of `y` for the dual LP `(D)` (`arXiv:2307.08270`, Section 3). -/
def IsDualFeasible [DecidableEq V] (E : Finset (Sym2 V)) (ℱ : Finset (Finset V))
    (c : Sym2 V → ℝ) (y : Finset V → ℝ) : Prop :=
  (∀ S ∈ ℱ, 0 ≤ y S) ∧ ∀ e ∈ E, dualLoad ℱ y e ≤ c e

/-- An edge `e` is tight for a dual solution `y` if its dual constraint holds with equality
(`arXiv:2307.08270`, Section 3). -/
def IsTightEdge [DecidableEq V] (ℱ : Finset (Finset V)) (c : Sym2 V → ℝ)
    (y : Finset V → ℝ) (e : Sym2 V) : Prop :=
  dualLoad ℱ y e = c e

/-- Double-counting identity `∑ e ∈ I, dualLoad ℱ y e = ∑ S ∈ ℱ, d_I(S) · y_S`. -/
theorem sum_dualLoad_eq_sum_cutDegree_mul [DecidableEq V] (I : Finset (Sym2 V))
    (ℱ : Finset (Finset V)) (y : Finset V → ℝ) :
    ∑ e ∈ I, dualLoad ℱ y e = ∑ S ∈ ℱ, (cutDegree I S : ℝ) * y S := by
  calc
    ∑ e ∈ I, dualLoad ℱ y e
      = ∑ e ∈ I, ∑ S ∈ ℱ, if coversEdge e S then y S else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [dualLoad, Finset.sum_filter]
    _ = ∑ S ∈ ℱ, ∑ e ∈ I, if coversEdge e S then y S else 0 := Finset.sum_comm
    _ = ∑ S ∈ ℱ, (cutDegree I S : ℝ) * y S := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl

/-- **Weak LP Duality** between `(P)` and `(D)` (`arXiv:2307.08270`, Section 3): for every
primal-feasible `x` and dual-feasible `y`, `∑ S ∈ ℱ, y_S ≤ ∑ e ∈ E, c_e x_e`. -/
theorem dualObj_le_primalObj [DecidableEq V] {E : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    {c x : Sym2 V → ℝ} {y : Finset V → ℝ}
    (hx : IsPrimalFeasible E ℱ x) (hy : IsDualFeasible E ℱ c y) :
    dualObj ℱ y ≤ primalObj E c x := by
  calc
    dualObj ℱ y
      = ∑ S ∈ ℱ, y S * 1 := by simp [dualObj]
    _ ≤ ∑ S ∈ ℱ, y S * ∑ e ∈ edgeCut E S, x e := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          exact mul_le_mul_of_nonneg_left (hx.2 S hS) (hy.1 S hS)
    _ = ∑ S ∈ ℱ, ∑ e ∈ E, if coversEdge e S then y S * x e else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hfilt : edgeCut E S = E.filter (fun e ↦ coversEdge e S) := by
            ext e; simp [mem_edgeCut]
          rw [Finset.mul_sum, hfilt, Finset.sum_filter]
    _ = ∑ e ∈ E, ∑ S ∈ ℱ, if coversEdge e S then y S * x e else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, dualLoad ℱ y e * x e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [dualLoad, Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ e ∈ E, c e * x e := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          exact mul_le_mul_of_nonneg_right (hy.2 e he) (hx.1 e he)
    _ = primalObj E c x := rfl

/-- The indicator vector of any feasible cover `J ⊆ E` is primal-feasible for `(P)`. -/
theorem isPrimalFeasible_indicator [DecidableEq V] {E J : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hJE : J ⊆ E) (hcov : IsCover J ℱ) :
    IsPrimalFeasible E ℱ (fun e ↦ if e ∈ J then 1 else 0) := by
  refine ⟨fun e _ ↦ by dsimp only; split_ifs <;> norm_num, fun S hS ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (cutDegree J S : ℝ) := by exact_mod_cast isCover_iff.mp hcov S hS
  have hsum : ∑ e ∈ edgeCut E S, (if e ∈ J then (1 : ℝ) else 0) = (cutDegree J S : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [cutDegree_eq_card]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_edgeCut]
    exact ⟨fun ⟨⟨_, hc⟩, heJ⟩ ↦ ⟨heJ, hc⟩, fun ⟨heJ, hc⟩ ↦ ⟨⟨hJE heJ, hc⟩, heJ⟩⟩
  linarith

/-- Weak duality specialized to integral edge covers: for any dual-feasible `y` and any feasible
cover `J ⊆ E` of `ℱ`, `dualObj ℱ y ≤ coverCost J c`. -/
theorem dualObj_le_coverCost [DecidableEq V] {E J : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    {c : Sym2 V → ℝ} {y : Finset V → ℝ} (hJE : J ⊆ E) (hcov : IsCover J ℱ)
    (hy : IsDualFeasible E ℱ c y) : dualObj ℱ y ≤ coverCost J c := by
  have hle := dualObj_le_primalObj (isPrimalFeasible_indicator hJE hcov) hy
  have hobj : primalObj E c (fun e ↦ if e ∈ J then 1 else 0) = coverCost J c := by
    unfold primalObj coverCost
    calc
      ∑ e ∈ E, c e * (if e ∈ J then (1 : ℝ) else 0)
        = ∑ e ∈ E, if e ∈ J then c e else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      _ = ∑ e ∈ E.filter (· ∈ J), c e := (Finset.sum_filter _ _).symm
      _ = ∑ e ∈ J, c e := by
            congr 1
            ext e
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun heJ ↦ hJE heJ
  rwa [hobj] at hle

end LinearProgram

section ReverseDelete

variable {V : Type*}

/-- Auxiliary recursion for Phase 2 (reverse delete): given the current edge set `J` and
remaining edges `rem` in reverse insertion order, remove each edge whose deletion preserves
coverage of `ℱ`. -/
def reverseDeleteAux [DecidableEq V] (ℱ : Finset (Finset V)) (J : Finset (Sym2 V)) :
    List (Sym2 V) → Finset (Sym2 V)
  | [] => J
  | e :: rest =>
    let J' := if IsCover (J.erase e) ℱ then J.erase e else J
    reverseDeleteAux ℱ J' rest

/-- Phase 2 (reverse delete) of the primal-dual algorithm (`arXiv:2307.08270`, Section 3):
given the list `added` of edges in Phase-1 insertion order, iterate in reverse order and delete
each edge whose removal still leaves a cover of `ℱ`. -/
def reverseDelete [DecidableEq V] (ℱ : Finset (Finset V)) (added : List (Sym2 V)) :
    Finset (Sym2 V) :=
  reverseDeleteAux ℱ added.toFinset added.reverse

/-- `reverseDeleteAux` decomposes over list concatenation. -/
theorem reverseDeleteAux_append [DecidableEq V] (ℱ : Finset (Finset V)) (J : Finset (Sym2 V))
    (l₁ l₂ : List (Sym2 V)) :
    reverseDeleteAux ℱ J (l₁ ++ l₂) = reverseDeleteAux ℱ (reverseDeleteAux ℱ J l₁) l₂ := by
  induction l₁ generalizing J with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, reverseDeleteAux]
    exact ih _

/-- `reverseDeleteAux` only deletes edges from `J`. -/
theorem reverseDeleteAux_subset [DecidableEq V] (ℱ : Finset (Finset V)) (J : Finset (Sym2 V))
    (rem : List (Sym2 V)) : reverseDeleteAux ℱ J rem ⊆ J := by
  induction rem generalizing J with
  | nil => exact Finset.Subset.rfl
  | cons e rest ih =>
    simp only [reverseDeleteAux]
    split_ifs
    · exact (ih _).trans (Finset.erase_subset e J)
    · exact ih _

/-- `reverseDeleteAux` preserves coverage of `ℱ`. -/
theorem reverseDeleteAux_isCover [DecidableEq V] {ℱ : Finset (Finset V)} {J : Finset (Sym2 V)}
    (hcov : IsCover J ℱ) (rem : List (Sym2 V)) : IsCover (reverseDeleteAux ℱ J rem) ℱ := by
  induction rem generalizing J with
  | nil => exact hcov
  | cons e rest ih =>
    simp only [reverseDeleteAux]
    split_ifs with h
    · exact ih h
    · exact ih hcov

/-- Any edge in `J` that does not appear in `rem` survives `reverseDeleteAux`. -/
theorem mem_reverseDeleteAux_of_notMem [DecidableEq V] (ℱ : Finset (Finset V))
    (J : Finset (Sym2 V)) (rem : List (Sym2 V)) {x : Sym2 V} (hxJ : x ∈ J) (hxrem : x ∉ rem) :
    x ∈ reverseDeleteAux ℱ J rem := by
  induction rem generalizing J with
  | nil => exact hxJ
  | cons e rest ih =>
    simp only [List.mem_cons, not_or] at hxrem
    simp only [reverseDeleteAux]
    split_ifs
    · exact ih _ (Finset.mem_erase.mpr ⟨hxrem.1, hxJ⟩) hxrem.2
    · exact ih _ hxJ hxrem.2

/-- Phase 2 (`reverseDelete`) outputs a subset of `added.toFinset`. -/
theorem reverseDelete_subset [DecidableEq V] (ℱ : Finset (Finset V)) (added : List (Sym2 V)) :
    reverseDelete ℱ added ⊆ added.toFinset :=
  reverseDeleteAux_subset ℱ added.toFinset added.reverse

/-- Phase 2 (`reverseDelete`) preserves coverage of `ℱ`. -/
theorem reverseDelete_isCover [DecidableEq V] {ℱ : Finset (Finset V)} {added : List (Sym2 V)}
    (hcov : IsCover added.toFinset ℱ) : IsCover (reverseDelete ℱ added) ℱ :=
  reverseDeleteAux_isCover hcov added.reverse

/-- **Prefix minimality invariant of reverse delete** (`arXiv:2307.08270`, Section 3): if `added`
is a duplicate-free list of edges whose underlying set covers `ℱ`, then for every prefix
`pre = added.take t`, the surviving edges `I' = reverseDelete ℱ added \ pre.toFinset` form an
inclusion-minimal cover of the residual family `ℱ^{pre}`. -/
theorem reverseDelete_prefix_isMinimalCover [DecidableEq V] {ℱ : Finset (Finset V)}
    {added : List (Sym2 V)} (hnodup : added.Nodup) (hcov : IsCover added.toFinset ℱ) (t : ℕ) :
    IsMinimalCover (reverseDelete ℱ added \ (added.take t).toFinset)
      (residual ℱ (added.take t).toFinset) := by
  let pre := added.take t
  let suf := added.drop t
  let I_out := reverseDelete ℱ added
  let I' := I_out \ pre.toFinset
  have hsplit : added = pre ++ suf := (List.take_append_drop t added).symm
  have hrev : added.reverse = suf.reverse ++ pre.reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append]
  have hdisj_ps : ∀ x, x ∈ pre → x ∉ suf := by
    have hnd := hnodup
    rw [hsplit, List.nodup_append] at hnd
    intro x hxpre hxsuf
    exact hnd.2.2 x hxpre x hxsuf rfl
  rw [isMinimalCover_iff]
  refine ⟨isCover_iff.mpr ?_, ?_⟩
  · -- I' covers residual ℱ pre.toFinset
    intro S hS
    obtain ⟨hSℱ, hSpre0⟩ := mem_residual.mp hS
    obtain ⟨e, heOut, hecov⟩ :=
      one_le_cutDegree_iff.mp (isCover_iff.mp (reverseDelete_isCover hcov) S hSℱ)
    have henotpre : e ∉ pre.toFinset := fun hpre ↦
      cutDegree_eq_zero_iff.mp hSpre0 e hpre hecov
    exact one_le_cutDegree_iff.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heOut, henotpre⟩, hecov⟩
  · -- Minimality: for any e ∈ I', I'.erase e does not cover residual ℱ pre.toFinset
    intro e heI' hcov_er
    obtain ⟨heOut, henotpre⟩ := Finset.mem_sdiff.mp heI'
    have heAdded : e ∈ added := List.mem_toFinset.mp (reverseDelete_subset ℱ added heOut)
    have heSuf : e ∈ suf := by
      rw [hsplit, List.mem_append] at heAdded
      exact heAdded.resolve_left (fun h ↦ henotpre (List.mem_toFinset.mpr h))
    have heSufRev : e ∈ suf.reverse := List.mem_reverse.mpr heSuf
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem heSufRev
    let J_at := reverseDeleteAux ℱ added.toFinset l₁
    have hIout_eq : I_out = reverseDeleteAux ℱ J_at (e :: (l₂ ++ pre.reverse)) := by
      change reverseDeleteAux ℱ added.toFinset added.reverse = _
      rw [hrev, hl, List.append_assoc, List.cons_append, reverseDeleteAux_append]
    have hnotcov_at : ¬ IsCover (J_at.erase e) ℱ := by
      intro hcov_at
      have hsub : I_out ⊆ J_at.erase e := by
        rw [hIout_eq]
        simp only [reverseDeleteAux, hcov_at, ↓reduceIte]
        exact reverseDeleteAux_subset ℱ (J_at.erase e) (l₂ ++ pre.reverse)
      exact (Finset.mem_erase.mp (hsub heOut)).1 rfl
    have hpre_sub_Jat : pre.toFinset ⊆ J_at := by
      intro x hx
      have hxpre : x ∈ pre := List.mem_toFinset.mp hx
      have hxAdded : x ∈ added.toFinset := List.mem_toFinset.mpr (by
        rw [hsplit]; exact List.mem_append_left suf hxpre)
      have hxnotl₁ : x ∉ l₁ := by
        intro hxl₁
        have hxSufRev : x ∈ suf.reverse := by
          rw [hl]; exact List.mem_append_left (e :: l₂) hxl₁
        exact hdisj_ps x hxpre (List.mem_reverse.mp hxSufRev)
      exact mem_reverseDeleteAux_of_notMem ℱ added.toFinset l₁ hxAdded hxnotl₁
    have hpre_sub_er : pre.toFinset ⊆ J_at.erase e :=
      Finset.subset_erase.mpr ⟨hpre_sub_Jat, henotpre⟩
    have hIout_sub_Jat : I_out ⊆ J_at := by
      rw [hIout_eq]
      exact reverseDeleteAux_subset ℱ J_at (e :: (l₂ ++ pre.reverse))
    have hI'er_sub_er : I'.erase e ⊆ J_at.erase e :=
      Finset.erase_subset_erase e (Finset.sdiff_subset.trans hIout_sub_Jat)
    apply hnotcov_at
    rw [isCover_iff]
    intro S hSℱ
    by_cases hSpre0 : cutDegree pre.toFinset S = 0
    · exact le_trans (isCover_iff.mp hcov_er S (mem_residual.mpr ⟨hSℱ, hSpre0⟩))
        (cutDegree_mono hI'er_sub_er S)
    · have h1 : 1 ≤ cutDegree pre.toFinset S := Nat.one_le_iff_ne_zero.mpr hSpre0
      exact le_trans h1 (cutDegree_mono hpre_sub_er S)

end ReverseDelete

section Phase1AndMainTheorem

variable {V : Type*}

/-- Record of a single Phase-1 iteration: the edges `prevEdges` already chosen before the step,
the uniform dual increment `eps ≥ 0` applied to `𝒞(ℱ^{prevEdges})`, and the newly tight edge
`addedEdge`. -/
@[ext]
structure DualRaiseStep (V : Type*) where
  /-- Edges present at the beginning of this Phase-1 iteration. -/
  prevEdges : Finset (Sym2 V)
  /-- Uniform dual increment raised on `𝒞(ℱ^{prevEdges})`. -/
  eps : ℝ
  /-- Newly tight edge added at the end of this iteration. -/
  addedEdge : Sym2 V

/-- Output bundle of the two-phase primal-dual algorithm (`arXiv:2307.08270`, Section 3). -/
@[ext]
structure PrimalDualOutput (V : Type*) where
  /-- Phase-1 edges in insertion order. -/
  phase1Edges : List (Sym2 V)
  /-- Phase-1 dual-raising trace. -/
  trace : List (DualRaiseStep V)
  /-- Final dual solution `y` produced by Phase 1. -/
  dual : Finset V → ℝ
  /-- Final edge cover `I` output after Phase 2 reverse delete. -/
  cover : Finset (Sym2 V)

/-- Number of active cores `C ∈ 𝒞` covered by an edge `e`. -/
private def coreHits [DecidableEq V] (𝒞 : Finset (Finset V)) (e : Sym2 V) : ℕ :=
  (𝒞.filter fun C ↦ coversEdge e C).card

/-- Maximum uniform dual increment allowed by edge `e` before becoming tight. -/
private noncomputable def edgeSlackRatio [DecidableEq V] (ℱ : Finset (Finset V))
    (c : Sym2 V → ℝ) (y : Finset V → ℝ) (𝒞 : Finset (Finset V)) (e : Sym2 V) : ℝ :=
  (c e - dualLoad ℱ y e) / (coreHits 𝒞 e : ℝ)

/-- One dual-raising step of Phase 1 (`arXiv:2307.08270`, Section 3): given dual-feasible `y`
tight on `I` and nonempty `𝒞 = 𝒞(ℱ^I)`, returns a new edge `e* ∈ E \ I` and increment `ε ≥ 0`
preserving dual feasibility and tightness on `insert e* I`. -/
private lemma phase1_single_step [DecidableEq V] {E : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    {c : Sym2 V → ℝ} {I : Finset (Sym2 V)} {y : Finset V → ℝ}
    (hcovE : IsCover E ℱ) (hy : IsDualFeasible E ℱ c y)
    (htight : ∀ e ∈ I, IsTightEdge ℱ c y e) (hne : (cores (residual ℱ I)).Nonempty) :
    let 𝒞 := cores (residual ℱ I)
    ∃ (eStar : Sym2 V) (ε : ℝ),
      eStar ∈ E ∧ eStar ∉ I ∧ 0 ≤ ε ∧
      let y' : Finset V → ℝ := fun S ↦ y S + if S ∈ 𝒞 then ε else 0
      IsDualFeasible E ℱ c y' ∧ ∀ e ∈ insert eStar I, IsTightEdge ℱ c y' e := by
  classical
  intro 𝒞
  let cand := (E \ I).filter fun e ↦ 1 ≤ coreHits 𝒞 e
  have hcand_ne : cand.Nonempty := by
    obtain ⟨C, hC𝒞⟩ := hne
    obtain ⟨hCℱ, hCI0⟩ := mem_residual.mp (cores_subset (residual ℱ I) hC𝒞)
    obtain ⟨e, heE, hecov⟩ := one_le_cutDegree_iff.mp (isCover_iff.mp hcovE C hCℱ)
    have henotI : e ∉ I := fun heI ↦ cutDegree_eq_zero_iff.mp hCI0 e heI hecov
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heE, henotI⟩, ?_⟩⟩
    exact Finset.one_le_card.mpr ⟨C, Finset.mem_filter.mpr ⟨hC𝒞, hecov⟩⟩
  obtain ⟨eStar, heStar_cand, heStar_min⟩ :=
    Finset.exists_min_image cand (edgeSlackRatio ℱ c y 𝒞) hcand_ne
  obtain ⟨heStar_sdiff, heStar_hits⟩ := Finset.mem_filter.mp heStar_cand
  obtain ⟨heStarE, heStarNotI⟩ := Finset.mem_sdiff.mp heStar_sdiff
  let ε := edgeSlackRatio ℱ c y 𝒞 eStar
  have heStar_pos : (0 : ℝ) < (coreHits 𝒞 eStar : ℝ) := by exact_mod_cast heStar_hits
  have hε_nonneg : 0 ≤ ε :=
    div_nonneg (sub_nonneg.mpr (hy.2 eStar heStarE)) heStar_pos.le
  let y' : Finset V → ℝ := fun S ↦ y S + if S ∈ 𝒞 then ε else 0
  have h𝒞sub : 𝒞 ⊆ ℱ := (cores_subset (residual ℱ I)).trans (residual_subset ℱ I)
  have hload_eq : ∀ e : Sym2 V,
      dualLoad ℱ y' e = dualLoad ℱ y e + (coreHits 𝒞 e : ℝ) * ε := by
    intro e
    unfold dualLoad
    simp only [y', Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold coreHits
    congr 1
    ext S
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨_, hc⟩, hS𝒞⟩ ↦ ⟨hS𝒞, hc⟩, fun ⟨hS𝒞, hc⟩ ↦ ⟨⟨h𝒞sub hS𝒞, hc⟩, hS𝒞⟩⟩
  have hhits_zero_I : ∀ e ∈ I, coreHits 𝒞 e = 0 := by
    intro e heI
    unfold coreHits
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC𝒞 hecov
    have hCI0 := (mem_residual.mp (cores_subset (residual ℱ I) hC𝒞)).2
    exact cutDegree_eq_zero_iff.mp hCI0 e heI hecov
  refine ⟨eStar, ε, heStarE, heStarNotI, hε_nonneg, ⟨?_, ?_⟩, ?_⟩
  · -- y' ≥ 0 on ℱ
    intro S hS
    dsimp [y']
    have h1 := hy.1 S hS
    split_ifs <;> linarith
  · -- dualLoad ℱ y' e ≤ c e for all e ∈ E
    intro e heE
    rw [hload_eq e]
    by_cases heI : e ∈ I
    · rw [hhits_zero_I e heI, Nat.cast_zero, zero_mul, add_zero]
      exact hy.2 e heE
    · by_cases hhits : 1 ≤ coreHits 𝒞 e
      · have he_cand : e ∈ cand :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heE, heI⟩, hhits⟩
        have hmin := heStar_min e he_cand
        have hpos : (0 : ℝ) < (coreHits 𝒞 e : ℝ) := by exact_mod_cast hhits
        have hmul : (coreHits 𝒞 e : ℝ) * ε ≤ c e - dualLoad ℱ y e := by
          have := (le_div_iff₀ hpos).mp hmin
          linarith
        linarith
      · have hzero : coreHits 𝒞 e = 0 := by omega
        rw [hzero, Nat.cast_zero, zero_mul, add_zero]
        exact hy.2 e heE
  · -- Tightness on insert eStar I
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heI
    · unfold IsTightEdge
      rw [hload_eq e]
      have hne0 : (coreHits 𝒞 e : ℝ) ≠ 0 := ne_of_gt heStar_pos
      dsimp [ε, edgeSlackRatio]
      rw [mul_div_cancel₀ _ hne0]
      ring
    · unfold IsTightEdge
      rw [hload_eq e, hhits_zero_I e heI, Nat.cast_zero, zero_mul, add_zero]
      exact htight e heI

/-- Existence and specification of Phase 1 of the primal-dual algorithm (`arXiv:2307.08270`,
Section 3), proved by induction on the number of remaining unused edges `|E \ I|`. -/
private lemma exists_phase1_run [DecidableEq V] {E : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    {c : Sym2 V → ℝ} (hcovE : IsCover E ℱ) (hc : ∀ e ∈ E, 0 ≤ c e) :
    ∃ (added : List (Sym2 V)) (trace : List (DualRaiseStep V)) (y : Finset V → ℝ),
      added.Nodup ∧ added.toFinset ⊆ E ∧ added.length ≤ E.card ∧
      IsCover added.toFinset ℱ ∧ IsDualFeasible E ℱ c y ∧
      (∀ e ∈ added.toFinset, IsTightEdge ℱ c y e) ∧
      (∀ st ∈ trace, 0 ≤ st.eps ∧ ∃ t < added.length, st.prevEdges = (added.take t).toFinset) ∧
      (∀ S ∈ ℱ, y S =
        (trace.map fun st ↦ if S ∈ cores (residual ℱ st.prevEdges) then st.eps else 0).sum) := by
  -- Generalize to starting from any valid partial state `(added₀, trace₀, y₀)`
  have hgen : ∀ k : ℕ, ∀ (added₀ : List (Sym2 V)) (trace₀ : List (DualRaiseStep V))
      (y₀ : Finset V → ℝ),
      added₀.Nodup → added₀.toFinset ⊆ E → (E \ added₀.toFinset).card ≤ k →
      IsDualFeasible E ℱ c y₀ → (∀ e ∈ added₀.toFinset, IsTightEdge ℱ c y₀ e) →
      (∀ st ∈ trace₀, 0 ≤ st.eps ∧ ∃ t < added₀.length, st.prevEdges = (added₀.take t).toFinset) →
      (∀ S ∈ ℱ, y₀ S =
        (trace₀.map fun st ↦ if S ∈ cores (residual ℱ st.prevEdges) then st.eps else 0).sum) →
      ∃ (added : List (Sym2 V)) (trace : List (DualRaiseStep V)) (y : Finset V → ℝ),
        added.Nodup ∧ added.toFinset ⊆ E ∧ added.length ≤ E.card ∧
        IsCover added.toFinset ℱ ∧ IsDualFeasible E ℱ c y ∧
        (∀ e ∈ added.toFinset, IsTightEdge ℱ c y e) ∧
        (∀ st ∈ trace, 0 ≤ st.eps ∧ ∃ t < added.length, st.prevEdges = (added.take t).toFinset) ∧
        (∀ S ∈ ℱ, y S =
          (trace.map fun st ↦ if S ∈ cores (residual ℱ st.prevEdges) then st.eps else 0).sum) := by
    intro k
    induction k with
    | zero =>
      intro added₀ trace₀ y₀ hnd hsub hrem hy₀ htight₀ htr₀ hy_eq₀
      have hdiff0 : E \ added₀.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
      have hEq : added₀.toFinset = E :=
        Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff0)
      have hlen : added₀.length ≤ E.card := by
        rw [← List.toFinset_card_of_nodup hnd, hEq]
      exact ⟨added₀, trace₀, y₀, hnd, hsub, hlen, hEq ▸ hcovE, hy₀, htight₀, htr₀, hy_eq₀⟩
    | succ k ih =>
      intro added₀ trace₀ y₀ hnd hsub hrem hy₀ htight₀ htr₀ hy_eq₀
      by_cases hne : (cores (residual ℱ added₀.toFinset)).Nonempty
      · obtain ⟨eStar, ε, heStarE, heStarNotI, hε, hy', htight'⟩ :=
          phase1_single_step hcovE hy₀ htight₀ hne
        let added₁ := added₀ ++ [eStar]
        let stNew : DualRaiseStep V := ⟨added₀.toFinset, ε, eStar⟩
        let trace₁ := trace₀ ++ [stNew]
        let y₁ : Finset V → ℝ := fun S ↦
          y₀ S + if S ∈ cores (residual ℱ added₀.toFinset) then ε else 0
        have heStarNotMem : eStar ∉ added₀ := fun h ↦ heStarNotI (List.mem_toFinset.mpr h)
        have hnd₁ : added₁.Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton eStar, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton] at hy
          subst hy; subst hxy
          exact heStarNotMem hx
        have htoFinset₁ : added₁.toFinset = insert eStar added₀.toFinset := by
          ext x
          simp only [added₁, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
          exact or_comm
        have hsub₁ : added₁.toFinset ⊆ E := by
          rw [htoFinset₁]; exact Finset.insert_subset heStarE hsub
        have hrem₁ : (E \ added₁.toFinset).card ≤ k := by
          have hssub : E \ added₁.toFinset ⊂ E \ added₀.toFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨eStar, Finset.mem_sdiff.mpr ⟨heStarE, heStarNotI⟩,
                fun h ↦ (Finset.mem_sdiff.mp h).2 (htoFinset₁ ▸ Finset.mem_insert_self _ _)⟩
            · intro x hx
              obtain ⟨hxE, hxnot⟩ := Finset.mem_sdiff.mp hx
              exact Finset.mem_sdiff.mpr ⟨hxE, fun h0 ↦
                hxnot (htoFinset₁ ▸ Finset.mem_insert_of_mem h0)⟩
          have hlt := Finset.card_lt_card hssub
          omega
        have htr₁ : ∀ st ∈ trace₁,
            0 ≤ st.eps ∧ ∃ t < added₁.length, st.prevEdges = (added₁.take t).toFinset := by
          intro st hst
          rcases List.mem_append.mp hst with hst0 | hstnew
          · obtain ⟨hε0, t, ht, hprev⟩ := htr₀ st hst0
            refine ⟨hε0, t, by simp [added₁]; omega, ?_⟩
            rw [hprev]
            have htake : added₁.take t = added₀.take t := List.take_append_of_le_length (by omega)
            rw [htake]
          · rw [List.mem_singleton] at hstnew
            subst hstnew
            refine ⟨hε, added₀.length, by simp [added₁], ?_⟩
            have htake : added₁.take added₀.length = added₀ := by
              simp [added₁]
            rw [htake]
        have hy_eq₁ : ∀ S ∈ ℱ, y₁ S =
            (trace₁.map fun st ↦
              if S ∈ cores (residual ℱ st.prevEdges) then st.eps else 0).sum := by
          intro S hS
          simp only [trace₁, List.map_append, List.map_cons, List.map_nil, List.sum_append,
            List.sum_cons, List.sum_nil, add_zero, y₁, stNew]
          rw [hy_eq₀ S hS]
        exact ih added₁ trace₁ y₁ hnd₁ hsub₁ hrem₁ hy' (htoFinset₁ ▸ htight') htr₁ hy_eq₁
      · have hres0 : residual ℱ added₀.toFinset = ∅ :=
          cores_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
        have hcov₀ : IsCover added₀.toFinset ℱ := isCover_iff_residual_eq_empty.mpr hres0
        have hlen : added₀.length ≤ E.card := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_card hsub
        exact ⟨added₀, trace₀, y₀, hnd, hsub, hlen, hcov₀, hy₀, htight₀, htr₀, hy_eq₀⟩
  have hy0_feas : IsDualFeasible E ℱ c (fun _ ↦ 0) :=
    ⟨fun _ _ ↦ le_refl 0, fun e he ↦ by simp [dualLoad, hc e he]⟩
  exact hgen E.card [] [] (fun _ ↦ 0) List.nodup_nil (Finset.empty_subset E)
    (by simp) hy0_feas (fun e he ↦ absurd he (by simp))
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ _ ↦ by simp)

/-- The two-phase primal-dual algorithm (`arXiv:2307.08270`, Section 3): runs Phase 1 (uniform
dual raising on cores until `ℱ` is covered) followed by Phase 2 (`reverseDelete`). -/
noncomputable def primalDualRun [DecidableEq V] {E : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    {c : Sym2 V → ℝ} (hcovE : IsCover E ℱ) (hc : ∀ e ∈ E, 0 ≤ c e) : PrimalDualOutput V :=
  let h := exists_phase1_run hcovE hc
  let added := h.choose
  let trace := h.choose_spec.choose
  let y := h.choose_spec.choose_spec.choose
  ⟨added, trace, y, reverseDelete ℱ added⟩

/-- **Primal-dual 2-approximation guarantee on an arbitrary edge set `E`** (`arXiv:2307.08270`,
Theorem `\label{t:main}`): for a semi-uncrossable set family `ℱ` covered by `E` with nonnegative
edge costs `c`, `primalDualRun` terminates in at most `|E|` Phase-1 iterations, produces a
feasible cover `I ⊆ E` and dual-feasible `y`, and satisfies
`coverCost I c ≤ 2 · dualObj ℱ y ≤ 2 · primalObj E c x` (and `≤ 2 · coverCost J c` for every
feasible cover `J ⊆ E`). -/
theorem primalDual_two_approx_edges [DecidableEq V] {E : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} {c : Sym2 V → ℝ}
    (hℱ : IsSemiUncrossable ℱ) (hcovE : IsCover E ℱ) (hc : ∀ e ∈ E, 0 ≤ c e) :
    let out := primalDualRun hcovE hc
    out.cover ⊆ E ∧
    IsCover out.cover ℱ ∧
    IsDualFeasible E ℱ c out.dual ∧
    out.phase1Edges.length ≤ E.card ∧
    coverCost out.cover c ≤ 2 * dualObj ℱ out.dual ∧
    (∀ x : Sym2 V → ℝ, IsPrimalFeasible E ℱ x → coverCost out.cover c ≤ 2 * primalObj E c x) ∧
    (∀ J ⊆ E, IsCover J ℱ → coverCost out.cover c ≤ 2 * coverCost J c) := by
  classical
  dsimp only [primalDualRun]
  set h := exists_phase1_run hcovE hc
  set added := h.choose
  set trace := h.choose_spec.choose
  set y := h.choose_spec.choose_spec.choose
  obtain ⟨hnd, hsubE, hlen, hcov1, hyfeas, htight1, htr, hy_eq⟩ :=
    h.choose_spec.choose_spec.choose_spec
  change ∀ S ∈ ℱ, y S =
    (trace.map fun st ↦ if S ∈ cores (residual ℱ st.prevEdges) then st.eps else 0).sum at hy_eq
  change ∀ st ∈ trace, 0 ≤ st.eps ∧ ∃ t < added.length, st.prevEdges = (added.take t).toFinset
    at htr
  set I_out := reverseDelete ℱ added
  have hI_sub1 : I_out ⊆ added.toFinset := reverseDelete_subset ℱ added
  have hI_subE : I_out ⊆ E := hI_sub1.trans hsubE
  have hI_cov : IsCover I_out ℱ := reverseDelete_isCover hcov1
  -- Key primal-dual inequality: coverCost I_out c ≤ 2 * dualObj ℱ y
  have htwo_dual : coverCost I_out c ≤ 2 * dualObj ℱ y := by
    have hcost_eq : coverCost I_out c = ∑ S ∈ ℱ, (cutDegree I_out S : ℝ) * y S := by
      calc
        coverCost I_out c = ∑ e ∈ I_out, dualLoad ℱ y e := by
          refine Finset.sum_congr rfl fun e he ↦ (htight1 e (hI_sub1 he)).symm
        _ = ∑ S ∈ ℱ, (cutDegree I_out S : ℝ) * y S :=
          sum_dualLoad_eq_sum_cutDegree_mul I_out ℱ y
    -- Expand y S as the sum of Phase-1 step increments
    have hstep_sum : ∀ (f : Finset V → ℝ),
        ∑ S ∈ ℱ, f S * y S =
          (trace.map fun st ↦
            st.eps * ∑ C ∈ cores (residual ℱ st.prevEdges), f C).sum := by
      intro f
      have hmul_list : ∀ (a : ℝ) (l : List ℝ), a * l.sum = (l.map (a * ·)).sum := by
        intro a l
        induction l with
        | nil => simp
        | cons x xs ih => simp [mul_add, ih]
      have h1 : ∑ S ∈ ℱ, f S * y S =
          ∑ S ∈ ℱ, (trace.map fun st ↦
            if S ∈ cores (residual ℱ st.prevEdges) then f S * st.eps else 0).sum := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [hy_eq S hS, hmul_list, List.map_map]
        congr 1
        refine List.map_congr_left fun st _ ↦ ?_
        dsimp only [Function.comp_apply]
        split_ifs <;> ring
      rw [h1]
      clear h1
      induction trace with
      | nil => simp
      | cons st rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
        congr 1
        have hCsub : cores (residual ℱ st.prevEdges) ⊆ ℱ :=
          (cores_subset _).trans (residual_subset _ _)
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hfilt : ℱ.filter (fun S ↦ S ∈ cores (residual ℱ st.prevEdges)) =
            cores (residual ℱ st.prevEdges) := by
          ext S
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hS ↦ hCsub hS
        rw [hfilt]
        refine Finset.sum_congr rfl fun C _ ↦ mul_comm _ _
    -- Step-by-step comparison via Corollary c:res, reverse-delete minimality, and local ratio
    have hstep_le : ∀ st ∈ trace,
        st.eps * ∑ C ∈ cores (residual ℱ st.prevEdges), (cutDegree I_out C : ℝ) ≤
          st.eps * (2 * ((cores (residual ℱ st.prevEdges)).card : ℝ)) := by
      intro st hst
      obtain ⟨hε, t, _, hprev⟩ := htr st hst
      refine mul_le_mul_of_nonneg_left ?_ hε
      let pre := (added.take t).toFinset
      rw [hprev]
      let ℱ' := residual ℱ pre
      let I' := I_out \ pre
      have hℱ'_semi : IsSemiUncrossable ℱ' := isSemiUncrossable_residual hℱ pre
      have hI'_min : IsMinimalCover I' ℱ' := reverseDelete_prefix_isMinimalCover hnd hcov1 t
      have hdeg_eq : ∀ C ∈ cores ℱ', cutDegree I_out C = cutDegree I' C := by
        intro C hC
        have hCpre0 : cutDegree pre C = 0 := (mem_residual.mp (cores_subset ℱ' hC)).2
        rw [cutDegree_eq_card, cutDegree_eq_card]
        congr 1
        ext e
        simp only [mem_edgeCut, I', Finset.mem_sdiff]
        constructor
        · rintro ⟨heOut, hecov⟩
          exact ⟨⟨heOut, fun hpre ↦ cutDegree_eq_zero_iff.mp hCpre0 e hpre hecov⟩, hecov⟩
        · rintro ⟨⟨heOut, _⟩, hecov⟩
          exact ⟨heOut, hecov⟩
      have hnat : ∑ C ∈ cores ℱ', cutDegree I_out C ≤ 2 * (cores ℱ').card := by
        calc
          ∑ C ∈ cores ℱ', cutDegree I_out C
            = ∑ C ∈ cores ℱ', cutDegree I' C := Finset.sum_congr rfl hdeg_eq
          _ ≤ 2 * (cores ℱ').card := sum_cutDegree_cores_le_two_card hℱ'_semi hI'_min
      have hreal : (∑ C ∈ cores ℱ', (cutDegree I_out C : ℝ)) ≤ 2 * ((cores ℱ').card : ℝ) := by
        exact_mod_cast hnat
      exact hreal
    -- Sum step-by-step inequalities over trace
    have hlist_le : ∀ (l : List (DualRaiseStep V)),
        (∀ st ∈ l,
          st.eps * ∑ C ∈ cores (residual ℱ st.prevEdges), (cutDegree I_out C : ℝ) ≤
            st.eps * (2 * ((cores (residual ℱ st.prevEdges)).card : ℝ))) →
        (l.map fun st ↦
          st.eps * ∑ C ∈ cores (residual ℱ st.prevEdges), (cutDegree I_out C : ℝ)).sum ≤
        (l.map fun st ↦
          st.eps * (2 * ((cores (residual ℱ st.prevEdges)).card : ℝ))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons st rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hl st List.mem_cons_self)
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    have hdual_eq : 2 * dualObj ℱ y =
        (trace.map fun st ↦
          st.eps * (2 * ((cores (residual ℱ st.prevEdges)).card : ℝ))).sum := by
      have h1 := hstep_sum (fun _ ↦ (1 : ℝ))
      simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      change 2 * ∑ S ∈ ℱ, y S = _
      rw [h1]
      clear h1
      induction trace with
      | nil => simp
      | cons st rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih]
        ring
    rw [hcost_eq, hstep_sum (fun S ↦ (cutDegree I_out S : ℝ)), hdual_eq]
    exact hlist_le trace hstep_le
  refine ⟨hI_subE, hI_cov, hyfeas, hlen, htwo_dual, ?_, ?_⟩
  · intro x hx
    linarith [dualObj_le_primalObj hx hyfeas]
  · intro J hJE hJcov
    linarith [dualObj_le_coverCost hJE hJcov hyfeas]

/-- **Theorem 1** (`arXiv:2307.08270`, Section 1 and Section 3):
`Set Family Edge Cover` on a finite graph `G = (V, E)` with nonnegative edge costs `c` and a
semi-uncrossable set family `ℱ` (admitting a feasible cover in `G`) admits a primal-dual
`2`-approximation algorithm running in at most `|E|` Phase-1 iterations. -/
theorem theorem_main [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℱ : Finset (Finset V)} {c : Sym2 V → ℝ}
    (hℱ : IsSemiUncrossable ℱ) (hcovG : IsCover G.edgeFinset ℱ)
    (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    let out := primalDualRun hcovG hc
    out.cover ⊆ G.edgeFinset ∧
    IsCover out.cover ℱ ∧
    IsDualFeasible G.edgeFinset ℱ c out.dual ∧
    out.phase1Edges.length ≤ G.edgeFinset.card ∧
    coverCost out.cover c ≤ 2 * dualObj ℱ out.dual ∧
    (∀ x : Sym2 V → ℝ, IsPrimalFeasible G.edgeFinset ℱ x →
      coverCost out.cover c ≤ 2 * primalObj G.edgeFinset c x) ∧
    (∀ J ⊆ G.edgeFinset, IsCover J ℱ → coverCost out.cover c ≤ 2 * coverCost J c) :=
  primalDual_two_approx_edges hℱ hcovG hc

/-- Joint-hypothesis non-vacuity witness for Theorem `\label{t:main}` on a concrete non-uncrossable
semi-uncrossable family (Example 1 on `Fin 4`) over the complete graph `K₄` with non-uniform
positive edge costs. -/
theorem theorem_main_nonvacuous :
    let G : SimpleGraph (Fin 4) := ⊤
    let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {2, 0}, {0}, {1}}
    let c : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 1) then 1 else if e = s(0, 2) then 3 else 5
    IsSemiUncrossable ℱ ∧ ¬ IsUncrossable ℱ ∧
      IsCover G.edgeFinset ℱ ∧ (∀ e ∈ G.edgeFinset, 0 ≤ c e) ∧
      ∃ I ⊆ G.edgeFinset, IsCover I ℱ ∧
        ∀ J ⊆ G.edgeFinset, IsCover J ℱ → coverCost I c ≤ 2 * coverCost J c := by
  intro G ℱ c
  have hsemi : IsSemiUncrossable ℱ := by decide
  have hnotunc : ¬ IsUncrossable ℱ := by decide
  have hcov : IsCover G.edgeFinset ℱ := by decide
  have hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e := by
    intro e _
    dsimp [c]
    split_ifs <;> norm_num
  have hmain := theorem_main G hsemi hcov hc
  exact ⟨hsemi, hnotunc, hcov, hc, (primalDualRun hcov hc).cover, hmain.1, hmain.2.1,
    hmain.2.2.2.2.2.2⟩

end Phase1AndMainTheorem

end Papers.arxiv_2307_08270

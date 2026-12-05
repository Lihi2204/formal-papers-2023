module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Julien Portier, "Bounds for the
   competition-independence game on trees", arXiv:2303.09993, https://arxiv.org/abs/2303.09993,
   DOI: https://doi.org/10.1016/j.disc.2023.113827. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09993.Defs
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Round Play Traces and Telescoping Identities (`arXiv:2303.09993`, §§3.1, 3.3)

Formalizes complete Competition-Independence play traces, round-indexed residual forests and move
quantities, greedy Sweller play traces, the vertex/edge/isolated-vertex telescoping identities,
and existence of a greedy Sweller play trace lasting at most $I_s(F)$ moves from Sections 3.1 and
3.3 of Jan Petr and Julien Portier, *Bounds for the Competition-Independence game on trees*
(`arXiv:2303.09993`, *Discrete Mathematics* 2024), under standard Lean axioms.

## Main declarations (in `namespace Papers.«arxiv-2303.09993»`)

- **Play traces and step transitions**: `CompIndepPlay`, `CompIndepPlay.prefixSet`,
  `CompIndepPlay.residualVerts`, `CompIndepPlay.residualGraph`, `CompIndepPlay.stepMove`,
  `CompIndepPlay.residualGraphZeroIso`, `CompIndepPlay.isEmpty_residualVerts_numMoves`,
  `CompIndepPlay.residualStepIso`.
- **Round-indexed forests, moves, and greedy plays**: `CompIndepPlay.diminisherRounds`,
  `CompIndepPlay.swellerRounds`, `CompIndepPlay.forestAfterDiminisher`,
  `CompIndepPlay.forestAfterSweller`, `CompIndepPlay.swellerMove`, `CompIndepPlay.diminisherMove`,
  `CompIndepPlay.swellerV`, `CompIndepPlay.swellerE`, `CompIndepPlay.swellerK`,
  `CompIndepPlay.swellerScore`, `CompIndepPlay.diminisherV`, `CompIndepPlay.diminisherE`,
  `CompIndepPlay.diminisherK`, `CompIndepPlay.diminisherScore`, `CompIndepPlay.roundV`,
  `CompIndepPlay.roundE`, `CompIndepPlay.roundK`, `CompIndepPlay.roundScore`,
  `CompIndepPlay.IsGreedySwellerPlay`.
- **Telescoping identities and saddle-point play witness**:
  `CompIndepPlay.sum_removedVertices_eq_nat_card`,
  `CompIndepPlay.sum_removedEdges_eq_sub_connectedComponent`,
  `CompIndepPlay.sum_isolatedIncrement_le_zero`,
  `exists_isGreedySwellerPlay_le_compIndepSweller`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.09993`), Section 3.1
(lines 150–183) and Section 3.3 (lines 287–311), including `\label{eq:EqVertices}`,
`\label{eq:EqEdges}`, and `\label{eq:IneqIso}`.
-/

public section

namespace Papers.arxiv_2303_09993

open SimpleGraph

/-! ### 1. Multi-Round Play Traces and Residual Graphs -/

/-- Complete play trace of the Competition-Independence game on a simple graph `F`, recording the
total number of moves `numMoves`, the sequence of chosen vertices `move`, legality of every move
outside the closed neighborhood of all earlier moves, and termination when the chosen vertices
dominate `F`. -/
structure CompIndepPlay {V : Type*} (F : SimpleGraph V) where
  /-- Total number of moves played until the residual graph becomes empty. -/
  numMoves : ℕ
  /-- Sequence of vertices chosen at steps `0, ..., numMoves - 1`. -/
  move : Fin numMoves → V
  /-- Every move lies outside the closed neighborhood of the set of strictly earlier moves. -/
  move_notMem : ∀ t : Fin numMoves,
    move t ∉ F.setClosedNeighborSet {v : V | ∃ s : Fin numMoves, s < t ∧ move s = v}
  /-- At the end of the game, the set of played vertices dominates `F`. -/
  dominating : F.IsDominatingSet (Set.range move)

namespace CompIndepPlay

section BasicTrace
variable {V : Type*} {F : SimpleGraph V}

/-- Set of vertices played strictly before step `t`. -/
def prefixSet (P : CompIndepPlay F) (t : ℕ) : Set V :=
  {v : V | ∃ s : Fin P.numMoves, s.1 < t ∧ P.move s = v}
lemma prefixSet_def (P : CompIndepPlay F) (t : ℕ) :
    P.prefixSet t = {v : V | ∃ s : Fin P.numMoves, s.1 < t ∧ P.move s = v} := by rfl
@[simp, grind =] lemma mem_prefixSet_iff (P : CompIndepPlay F) (t : ℕ) (v : V) :
    v ∈ P.prefixSet t ↔ ∃ s : Fin P.numMoves, s.1 < t ∧ P.move s = v := by rfl
@[simp] lemma prefixSet_zero (P : CompIndepPlay F) : P.prefixSet 0 = ∅ := by ext v; simp

lemma prefixSet_succ_of_lt (P : CompIndepPlay F) {t : ℕ} (ht : t < P.numMoves) :
    P.prefixSet (t + 1) = insert (P.move ⟨t, ht⟩) (P.prefixSet t) := by
  ext v; simp only [mem_prefixSet_iff, Set.mem_insert_iff]
  refine ⟨fun ⟨s, hs, hv⟩ ↦ ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · exact Or.inr ⟨s, hlt, hv⟩
    · exact Or.inl (hv ▸ congrArg P.move (Fin.ext heq))
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, rfl⟩
    · exact ⟨s, Nat.lt_succ_of_lt hs, rfl⟩

lemma prefixSet_of_ge (P : CompIndepPlay F) {t : ℕ} (ht : P.numMoves ≤ t) :
    P.prefixSet t = Set.range P.move := by
  ext v; simp only [mem_prefixSet_iff, Set.mem_range]
  exact ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, s.2.trans_le ht, hs⟩⟩

/-- Set of residual vertices remaining in `F` after `t` moves. -/
def residualVerts (P : CompIndepPlay F) (t : ℕ) : Set V :=
  (F.setClosedNeighborSet (P.prefixSet t))ᶜ
lemma residualVerts_def (P : CompIndepPlay F) (t : ℕ) :
    P.residualVerts t = (F.setClosedNeighborSet (P.prefixSet t))ᶜ := by rfl
@[simp, grind =] lemma mem_residualVerts_iff (P : CompIndepPlay F) (t : ℕ) (v : V) :
    v ∈ P.residualVerts t ↔ v ∉ F.setClosedNeighborSet (P.prefixSet t) := by rfl

/-- Residual induced subgraph remaining after `t` moves. -/
def residualGraph (P : CompIndepPlay F) (t : ℕ) : SimpleGraph (P.residualVerts t) :=
  F.induce (P.residualVerts t)
lemma residualGraph_def (P : CompIndepPlay F) (t : ℕ) :
    P.residualGraph t = F.induce (P.residualVerts t) := by rfl
@[simp] lemma residualGraph_adj (P : CompIndepPlay F) (t : ℕ) (x y : P.residualVerts t) :
    (P.residualGraph t).Adj x y ↔ F.Adj x.1 y.1 := by rfl

private def residualCongrIso (P : CompIndepPlay F) {t₁ t₂ : ℕ} (h : t₁ = t₂) :
    P.residualGraph t₁ ≃g P.residualGraph t₂ where
  toEquiv := ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

/-- Canonical graph isomorphism between the initial residual graph `P.residualGraph 0` and `F`. -/
def residualGraphZeroIso (P : CompIndepPlay F) : P.residualGraph 0 ≃g F where
  toEquiv := ⟨Subtype.val, fun v ↦ ⟨v, by simp [residualVerts]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

@[simp] lemma residualGraphZeroIso_apply (P : CompIndepPlay F) (x : P.residualVerts 0) :
    P.residualGraphZeroIso x = x.1 := by rfl

/-- Once `t ≥ P.numMoves`, the residual vertex set `P.residualVerts t` is empty. -/
theorem isEmpty_residualVerts_of_ge (P : CompIndepPlay F) {t : ℕ} (ht : P.numMoves ≤ t) :
    IsEmpty (P.residualVerts t) := by
  refine ⟨fun ⟨v, hv⟩ ↦ hv ?_⟩
  rw [P.prefixSet_of_ge ht,
    (F.isDominatingSet_iff_setClosedNeighborSet_eq_univ _).mp P.dominating]
  exact Set.mem_univ v

/-- At game termination `t = P.numMoves`, no residual vertices remain. -/
theorem isEmpty_residualVerts_numMoves (P : CompIndepPlay F) :
    IsEmpty (P.residualVerts P.numMoves) := by exact P.isEmpty_residualVerts_of_ge le_rfl

/-- The move chosen at step `t < P.numMoves`, viewed as a vertex of `P.residualGraph t`. -/
def stepMove (P : CompIndepPlay F) {t : ℕ} (ht : t < P.numMoves) : P.residualVerts t :=
  ⟨P.move ⟨t, ht⟩, P.move_notMem ⟨t, ht⟩⟩
@[simp] lemma coe_stepMove (P : CompIndepPlay F) {t : ℕ} (ht : t < P.numMoves) :
    (P.stepMove ht).1 = P.move ⟨t, ht⟩ := by rfl
theorem nonempty_residualVerts_of_lt (P : CompIndepPlay F) {t : ℕ} (ht : t < P.numMoves) :
    Nonempty (P.residualVerts t) := by exact ⟨P.stepMove ht⟩

/-- Every residual graph along a play trace on a forest is acyclic. -/
theorem isAcyclic_residualGraph (P : CompIndepPlay F) (hF : F.IsAcyclic) (t : ℕ) :
    (P.residualGraph t).IsAcyclic := by
  exact hF.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective

/-- Deleting the closed neighborhood of `P.stepMove ht` in `P.residualGraph t` is canonically
isomorphic to `P.residualGraph (t + 1)`. -/
def residualStepIso (P : CompIndepPlay F) {t : ℕ} (ht : t < P.numMoves) :
    (P.residualGraph t).deleteClosedNeighborhood (P.stepMove ht) ≃g P.residualGraph (t + 1) :=
  (F.induceComplClosedNeighborDeleteIso (P.prefixSet t) (P.stepMove ht)).trans
    { toEquiv := ⟨fun x ↦ ⟨x.1, by
          rw [mem_residualVerts_iff, P.prefixSet_succ_of_lt ht]; exact x.2⟩,
        fun y ↦ ⟨y.1, by
          have hy := y.2; rw [mem_residualVerts_iff, P.prefixSet_succ_of_lt ht] at hy; exact hy⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_rel_iff' := Iff.rfl }
end BasicTrace

/-! ### 2. Round-Indexed Forests, Moves, Scores, and Greedy Sweller Plays -/

section RoundIndexed
variable {V : Type*} {F : SimpleGraph V}

/-- Number of moves $r = \lfloor N / 2 \rfloor$ played by Diminisher. -/
def diminisherRounds (P : CompIndepPlay F) : ℕ := P.numMoves / 2
lemma diminisherRounds_def (P : CompIndepPlay F) : P.diminisherRounds = P.numMoves / 2 := by rfl

/-- Number of moves $\lceil N / 2 \rceil$ played by Sweller. -/
def swellerRounds (P : CompIndepPlay F) : ℕ := (P.numMoves + 1) / 2
lemma swellerRounds_def (P : CompIndepPlay F) : P.swellerRounds = (P.numMoves + 1) / 2 := by rfl

lemma diminisherRounds_le_swellerRounds (P : CompIndepPlay F) :
    P.diminisherRounds ≤ P.swellerRounds := by
  rw [diminisherRounds_def, swellerRounds_def]; omega

lemma swellerRounds_eq_of_even (P : CompIndepPlay F) (h : Even P.numMoves) :
    P.swellerRounds = P.diminisherRounds := by
  obtain ⟨k, hk⟩ := h; rw [swellerRounds_def, diminisherRounds_def, hk]; omega

lemma swellerRounds_eq_of_odd (P : CompIndepPlay F) (h : Odd P.numMoves) :
    P.swellerRounds = P.diminisherRounds + 1 := by
  obtain ⟨k, hk⟩ := h; rw [swellerRounds_def, diminisherRounds_def, hk]; omega

lemma two_mul_pred_lt_of_le_swellerRounds (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.swellerRounds) : 2 * (i - 1) < P.numMoves := by
  rw [swellerRounds_def] at hi₂; omega

lemma two_mul_le_of_le_diminisherRounds (P : CompIndepPlay F) {i : ℕ}
    (hi : i ≤ P.diminisherRounds) : 2 * i ≤ P.numMoves := by
  rw [diminisherRounds_def] at hi; omega

lemma numMoves_eq_sum_diminisherRounds (P : CompIndepPlay F) :
    P.numMoves = (∑ _i ∈ Finset.Icc 1 P.diminisherRounds, 2) +
      if Odd P.numMoves then 1 else 0 := by
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
    diminisherRounds_def]
  split_ifs with hodd
  · obtain ⟨k, hk⟩ := hodd; omega
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd; omega

/-- Residual graph $F_i^D$ after Diminisher's `i`-th move (with $F_0^D \cong F$). -/
def forestAfterDiminisher (P : CompIndepPlay F) (i : ℕ) : SimpleGraph (P.residualVerts (2 * i)) :=
  P.residualGraph (2 * i)
lemma forestAfterDiminisher_def (P : CompIndepPlay F) (i : ℕ) :
    P.forestAfterDiminisher i = P.residualGraph (2 * i) := by rfl
/-- Canonical isomorphism $F_0^D \cong F$. -/
def forestAfterDiminisherZeroIso (P : CompIndepPlay F) : P.forestAfterDiminisher 0 ≃g F :=
  P.residualGraphZeroIso
theorem isAcyclic_forestAfterDiminisher (P : CompIndepPlay F) (hF : F.IsAcyclic) (i : ℕ) :
    (P.forestAfterDiminisher i).IsAcyclic := by exact P.isAcyclic_residualGraph hF (2 * i)

/-- Residual graph $F_i^S$ after Sweller's `i`-th move ($i \ge 1$). -/
def forestAfterSweller (P : CompIndepPlay F) (i : ℕ) :
    SimpleGraph (P.residualVerts (2 * i - 1)) := P.residualGraph (2 * i - 1)
lemma forestAfterSweller_def (P : CompIndepPlay F) (i : ℕ) :
    P.forestAfterSweller i = P.residualGraph (2 * i - 1) := by rfl
theorem isAcyclic_forestAfterSweller (P : CompIndepPlay F) (hF : F.IsAcyclic) (i : ℕ) :
    (P.forestAfterSweller i).IsAcyclic := by exact P.isAcyclic_residualGraph hF (2 * i - 1)

/-- Sweller's `i`-th move $w_i^S \in V(F_{i-1}^D)$ for $1 \le i \le \lceil N / 2 \rceil$. -/
def swellerMove (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.swellerRounds) :
    P.residualVerts (2 * (i - 1)) := P.stepMove (P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂)
@[simp] lemma coe_swellerMove (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.swellerRounds) :
    (P.swellerMove hi₁ hi₂).1 =
      P.move ⟨2 * (i - 1), P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂⟩ := by rfl

/-- Canonical isomorphism $F_{i-1}^D - N[w_i^S] \cong F_i^S$ for
$1 \le i \le \lceil N / 2 \rceil$. -/
def swellerStepIso (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.swellerRounds) :
    (P.forestAfterDiminisher (i - 1)).deleteClosedNeighborhood (P.swellerMove hi₁ hi₂) ≃g
      P.forestAfterSweller i :=
  (P.residualStepIso (P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂)).trans
    (P.residualCongrIso (by omega))

/-- Diminisher's `i`-th move $w_i^D \in V(F_{i-1}^D - N[w_i^S])$ for $1 \le i \le r$. -/
def diminisherMove (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.diminisherRounds) :
    {v : P.residualVerts (2 * (i - 1)) //
      v ∉ (P.forestAfterDiminisher (i - 1)).closedNeighborSet
        (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds))} :=
  (P.swellerStepIso hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds)).symm
    (P.stepMove (by have := P.two_mul_le_of_le_diminisherRounds hi₂; omega))

private lemma swellerStepIso_diminisherMove (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) :
    P.swellerStepIso hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds)
        (P.diminisherMove hi₁ hi₂) =
      P.stepMove (by have := P.two_mul_le_of_le_diminisherRounds hi₂; omega) :=
  RelIso.apply_symm_apply _ _

private noncomputable def stepV (P : CompIndepPlay F) (t : ℕ) : ℕ :=
  if ht : t < P.numMoves then removedVertices (P.residualGraph t) (P.stepMove ht) else 0
private noncomputable def stepE (P : CompIndepPlay F) (t : ℕ) : ℕ :=
  if ht : t < P.numMoves then removedEdges (P.residualGraph t) (P.stepMove ht) else 0
private noncomputable def stepK (P : CompIndepPlay F) (t : ℕ) : ℤ :=
  if ht : t < P.numMoves then isolatedIncrement (P.residualGraph t) (P.stepMove ht) else 0
private noncomputable def stepScore (P : CompIndepPlay F) (t : ℕ) : ℝ :=
  if ht : t < P.numMoves then moveScore (P.residualGraph t) (P.stepMove ht) else 0

/-- Vertices $v_i^S(w_i^S)$ removed on Sweller's `i`-th move (`0` out of range). -/
noncomputable def swellerV (P : CompIndepPlay F) (i : ℕ) : ℕ :=
  if 1 ≤ i then P.stepV (2 * (i - 1)) else 0
/-- Edges $e_i^S(w_i^S)$ removed on Sweller's `i`-th move (`0` out of range). -/
noncomputable def swellerE (P : CompIndepPlay F) (i : ℕ) : ℕ :=
  if 1 ≤ i then P.stepE (2 * (i - 1)) else 0
/-- Isolated-vertex increment $k_i^S(w_i^S)$ on Sweller's `i`-th move (`0` out of range). -/
noncomputable def swellerK (P : CompIndepPlay F) (i : ℕ) : ℤ :=
  if 1 ≤ i then P.stepK (2 * (i - 1)) else 0
/-- Move score $m_i^S(w_i^S)$ on Sweller's `i`-th move (`0` out of range). -/
noncomputable def swellerScore (P : CompIndepPlay F) (i : ℕ) : ℝ :=
  if 1 ≤ i then P.stepScore (2 * (i - 1)) else 0

/-- Vertices $v_i^D(w_i^D)$ removed on Diminisher's `i`-th move (`0` out of range). -/
noncomputable def diminisherV (P : CompIndepPlay F) (i : ℕ) : ℕ :=
  if 1 ≤ i then P.stepV (2 * i - 1) else 0
/-- Edges $e_i^D(w_i^D)$ removed on Diminisher's `i`-th move (`0` out of range). -/
noncomputable def diminisherE (P : CompIndepPlay F) (i : ℕ) : ℕ :=
  if 1 ≤ i then P.stepE (2 * i - 1) else 0
/-- Isolated-vertex increment $k_i^D(w_i^D)$ on Diminisher's `i`-th move (`0` out of range). -/
noncomputable def diminisherK (P : CompIndepPlay F) (i : ℕ) : ℤ :=
  if 1 ≤ i then P.stepK (2 * i - 1) else 0
/-- Move score $m_i^D(w_i^D)$ on Diminisher's `i`-th move (`0` out of range). -/
noncomputable def diminisherScore (P : CompIndepPlay F) (i : ℕ) : ℝ :=
  if 1 ≤ i then P.stepScore (2 * i - 1) else 0

/-- Combined vertices $v_i$ removed in two-player round `i` (`0` out of range). -/
noncomputable def roundV (P : CompIndepPlay F) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ P.diminisherRounds then P.swellerV i + P.diminisherV i else 0
/-- Combined edges $e_i$ removed in two-player round `i` (`0` out of range). -/
noncomputable def roundE (P : CompIndepPlay F) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ P.diminisherRounds then P.swellerE i + P.diminisherE i else 0
/-- Combined isolated-vertex increment $k_i$ in two-player round `i` (`0` out of range). -/
noncomputable def roundK (P : CompIndepPlay F) (i : ℕ) : ℤ :=
  if 1 ≤ i ∧ i ≤ P.diminisherRounds then P.swellerK i + P.diminisherK i else 0
/-- Combined score $m_i$ in two-player round `i` (`0` out of range). -/
noncomputable def roundScore (P : CompIndepPlay F) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ P.diminisherRounds then P.swellerScore i + P.diminisherScore i else 0

lemma swellerV_eq_removedVertices (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.swellerRounds) :
    P.swellerV i = removedVertices (P.forestAfterDiminisher (i - 1)) (P.swellerMove hi₁ hi₂) := by
  simp [swellerV, hi₁, stepV, P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂,
    forestAfterDiminisher, swellerMove]
lemma swellerE_eq_removedEdges (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.swellerRounds) :
    P.swellerE i = removedEdges (P.forestAfterDiminisher (i - 1)) (P.swellerMove hi₁ hi₂) := by
  simp [swellerE, hi₁, stepE, P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂,
    forestAfterDiminisher, swellerMove]
lemma swellerK_eq_isolatedIncrement (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.swellerRounds) :
    P.swellerK i =
      isolatedIncrement (P.forestAfterDiminisher (i - 1)) (P.swellerMove hi₁ hi₂) := by
  simp [swellerK, hi₁, stepK, P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂,
    forestAfterDiminisher, swellerMove]
lemma swellerScore_eq_moveScore (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.swellerRounds) :
    P.swellerScore i = moveScore (P.forestAfterDiminisher (i - 1)) (P.swellerMove hi₁ hi₂) := by
  simp [swellerScore, hi₁, stepScore, P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂,
    forestAfterDiminisher, swellerMove]

lemma swellerScore_eq_linear (P : CompIndepPlay F) (i : ℕ) :
    P.swellerScore i = (1 - swellerBeta) * (P.swellerK i : ℝ) + (P.swellerV i : ℝ) -
      swellerAlpha * (P.swellerE i : ℝ) := by
  by_cases hi : 1 ≤ i
  · by_cases ht : 2 * (i - 1) < P.numMoves <;>
      simp [swellerScore, swellerK, swellerV, swellerE, hi, stepScore, stepK, stepV, stepE, ht,
        moveScore_def]
  · simp [swellerScore, swellerK, swellerV, swellerE, hi]

lemma diminisherV_eq_removedVertices (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) : P.diminisherV i =
      removedVertices ((P.forestAfterDiminisher (i - 1)).deleteClosedNeighborhood
        (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds)))
        (P.diminisherMove hi₁ hi₂) := by
  have ht : 2 * i - 1 < P.numMoves := by have := P.two_mul_le_of_le_diminisherRounds hi₂; omega
  rw [removedVertices_congr (P.swellerStepIso hi₁ _), P.swellerStepIso_diminisherMove hi₁ hi₂]
  simp [diminisherV, hi₁, stepV, ht, forestAfterSweller]
lemma diminisherE_eq_removedEdges (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) : P.diminisherE i =
      removedEdges ((P.forestAfterDiminisher (i - 1)).deleteClosedNeighborhood
        (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds)))
        (P.diminisherMove hi₁ hi₂) := by
  have ht : 2 * i - 1 < P.numMoves := by have := P.two_mul_le_of_le_diminisherRounds hi₂; omega
  rw [removedEdges_congr (P.swellerStepIso hi₁ _), P.swellerStepIso_diminisherMove hi₁ hi₂]
  simp [diminisherE, hi₁, stepE, ht, forestAfterSweller]
lemma diminisherK_eq_isolatedIncrement (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) : P.diminisherK i =
      isolatedIncrement ((P.forestAfterDiminisher (i - 1)).deleteClosedNeighborhood
        (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds)))
        (P.diminisherMove hi₁ hi₂) := by
  have ht : 2 * i - 1 < P.numMoves := by have := P.two_mul_le_of_le_diminisherRounds hi₂; omega
  rw [isolatedIncrement_congr (P.swellerStepIso hi₁ _), P.swellerStepIso_diminisherMove hi₁ hi₂]
  simp [diminisherK, hi₁, stepK, ht, forestAfterSweller]
lemma diminisherScore_eq_moveScore (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) : P.diminisherScore i =
      moveScore ((P.forestAfterDiminisher (i - 1)).deleteClosedNeighborhood
        (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds)))
        (P.diminisherMove hi₁ hi₂) := by
  have ht : 2 * i - 1 < P.numMoves := by have := P.two_mul_le_of_le_diminisherRounds hi₂; omega
  rw [moveScore_congr (P.swellerStepIso hi₁ _), P.swellerStepIso_diminisherMove hi₁ hi₂]
  simp [diminisherScore, hi₁, stepScore, ht, forestAfterSweller]

lemma roundV_eq_add (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.diminisherRounds) :
    P.roundV i = P.swellerV i + P.diminisherV i := by simp [roundV, hi₁, hi₂]
lemma roundE_eq_add (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.diminisherRounds) :
    P.roundE i = P.swellerE i + P.diminisherE i := by simp [roundE, hi₁, hi₂]
lemma roundK_eq_add (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.diminisherRounds) :
    P.roundK i = P.swellerK i + P.diminisherK i := by simp [roundK, hi₁, hi₂]
lemma roundScore_eq_add (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) :
    P.roundScore i = P.swellerScore i + P.diminisherScore i := by simp [roundScore, hi₁, hi₂]

/-- Exact bridge from two-player round `i` (`1 ≤ i ≤ P.diminisherRounds`) to the two-ply round
quantities on `P.forestAfterDiminisher (i - 1)`. -/
theorem roundV_eq_roundRemovedVertices [Finite V] (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) :
    P.roundV i = roundRemovedVertices (P.forestAfterDiminisher (i - 1))
      (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds))
      (P.diminisherMove hi₁ hi₂) := by
  rw [P.roundV_eq_add hi₁ hi₂, P.swellerV_eq_removedVertices hi₁ _,
    P.diminisherV_eq_removedVertices hi₁ hi₂, ← roundRemovedVertices_eq_add]
theorem roundE_eq_roundRemovedEdges [Finite V] (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) :
    P.roundE i = roundRemovedEdges (P.forestAfterDiminisher (i - 1))
      (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds))
      (P.diminisherMove hi₁ hi₂) := by
  rw [P.roundE_eq_add hi₁ hi₂, P.swellerE_eq_removedEdges hi₁ _,
    P.diminisherE_eq_removedEdges hi₁ hi₂, ← roundRemovedEdges_eq_add]
theorem roundK_eq_roundIsolatedIncrement (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) :
    P.roundK i = roundIsolatedIncrement (P.forestAfterDiminisher (i - 1))
      (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds))
      (P.diminisherMove hi₁ hi₂) := by
  rw [P.roundK_eq_add hi₁ hi₂, P.swellerK_eq_isolatedIncrement hi₁ _,
    P.diminisherK_eq_isolatedIncrement hi₁ hi₂, ← roundIsolatedIncrement_eq_add]
theorem roundScore_eq_roundMoveScore [Finite V] (P : CompIndepPlay F) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ P.diminisherRounds) :
    P.roundScore i = roundMoveScore (P.forestAfterDiminisher (i - 1))
      (P.swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds))
      (P.diminisherMove hi₁ hi₂) := by
  rw [P.roundScore_eq_add hi₁ hi₂, P.swellerScore_eq_moveScore hi₁ _,
    P.diminisherScore_eq_moveScore hi₁ hi₂, ← roundMoveScore_eq_add]

lemma roundScore_eq_linear [Finite V] (P : CompIndepPlay F) (i : ℕ) :
    P.roundScore i = (1 - swellerBeta) * (P.roundK i : ℝ) + (P.roundV i : ℝ) -
      swellerAlpha * (P.roundE i : ℝ) := by
  by_cases hi : 1 ≤ i ∧ i ≤ P.diminisherRounds
  · rw [P.roundScore_eq_roundMoveScore hi.1 hi.2, P.roundK_eq_roundIsolatedIncrement hi.1 hi.2,
      P.roundV_eq_roundRemovedVertices hi.1 hi.2, P.roundE_eq_roundRemovedEdges hi.1 hi.2,
      roundMoveScore_def]
  · simp [roundScore, roundK, roundV, roundE, hi]

lemma two_mul_diminisherRounds_lt_of_odd (P : CompIndepPlay F) (hodd : Odd P.numMoves) :
    2 * P.diminisherRounds < P.numMoves := by
  obtain ⟨k, hk⟩ := hodd; rw [diminisherRounds_def, hk]; omega

theorem nonempty_forestAfterDiminisher_of_odd (P : CompIndepPlay F) (hodd : Odd P.numMoves) :
    Nonempty (P.residualVerts (2 * P.diminisherRounds)) := by
  exact P.nonempty_residualVerts_of_lt (P.two_mul_diminisherRounds_lt_of_odd hodd)

/-- When `P.numMoves` is odd, the final Sweller score at round `P.diminisherRounds + 1` equals
`moveScore` of the final step move in `P.forestAfterDiminisher P.diminisherRounds`. -/
theorem swellerScore_succ_diminisherRounds_of_odd (P : CompIndepPlay F) (hodd : Odd P.numMoves) :
    P.swellerScore (P.diminisherRounds + 1) =
      moveScore (P.forestAfterDiminisher P.diminisherRounds)
        (P.stepMove (P.two_mul_diminisherRounds_lt_of_odd hodd)) := by
  have hi₂ : P.diminisherRounds + 1 ≤ P.swellerRounds := by rw [P.swellerRounds_eq_of_odd hodd]
  simpa [swellerMove] using P.swellerScore_eq_moveScore (Nat.le_add_left 1 _) hi₂

/-- A play trace `P` is a greedy Sweller play if at every even step `t` (Sweller's turns),
Sweller's chosen vertex minimizes `moveScore` in the current residual graph. -/
def IsGreedySwellerPlay (P : CompIndepPlay F) : Prop :=
  ∀ t : Fin P.numMoves, Even t.1 → IsGreedySwellerMove (P.residualGraph t.1) (P.stepMove t.2)
lemma isGreedySwellerPlay_def (P : CompIndepPlay F) : P.IsGreedySwellerPlay =
    ∀ t : Fin P.numMoves, Even t.1 → IsGreedySwellerMove (P.residualGraph t.1) (P.stepMove t.2) :=
  by exact propext Iff.rfl
@[simp, grind =] lemma isGreedySwellerPlay_iff (P : CompIndepPlay F) : P.IsGreedySwellerPlay ↔
    ∀ t : Fin P.numMoves, Even t.1 → IsGreedySwellerMove (P.residualGraph t.1) (P.stepMove t.2) :=
  by rfl

/-- Every Sweller move `P.swellerMove hi₁ hi₂` along a greedy Sweller play is greedy in
`P.forestAfterDiminisher (i - 1)`. -/
theorem IsGreedySwellerPlay.isGreedySwellerMove_swellerMove {P : CompIndepPlay F}
    (hP : P.IsGreedySwellerPlay) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.swellerRounds) :
    IsGreedySwellerMove (P.forestAfterDiminisher (i - 1)) (P.swellerMove hi₁ hi₂) := by
  exact hP ⟨2 * (i - 1), P.two_mul_pred_lt_of_le_swellerRounds hi₁ hi₂⟩ ⟨i - 1, by ring⟩

theorem IsGreedySwellerPlay.isGreedySwellerMove_final_of_odd {P : CompIndepPlay F}
    (hP : P.IsGreedySwellerPlay) (hodd : Odd P.numMoves) :
    IsGreedySwellerMove (P.forestAfterDiminisher P.diminisherRounds)
      (P.stepMove (P.two_mul_diminisherRounds_lt_of_odd hodd)) := by
  exact hP ⟨2 * P.diminisherRounds, P.two_mul_diminisherRounds_lt_of_odd hodd⟩
    ⟨P.diminisherRounds, by ring⟩
end RoundIndexed

/-! ### 3. Telescoping Conservation Identities -/

section Telescoping
variable {V : Type*} {F : SimpleGraph V}

private lemma sum_range_even_add_odd {M : Type*} [AddCommMonoid M] :
    ∀ (N : ℕ) (f : ℕ → M),
      ∑ t ∈ Finset.range N, f t =
        (∑ i ∈ Finset.Icc 1 ((N + 1) / 2), f (2 * (i - 1))) +
          ∑ i ∈ Finset.Icc 1 (N / 2), f (2 * i - 1)
  | 0, _ => by simp
  | N + 1, f => by
    rw [Finset.sum_range_succ, sum_range_even_add_odd N f]
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show (N + 1 + 1) / 2 = k + 1 by omega, show (N + 1) / 2 = k by omega,
        show N / 2 = k by omega,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) (f := fun i ↦ f (2 * (i - 1))),
        show 2 * (k + 1 - 1) = N by omega, add_right_comm]
    · rw [show (N + 1 + 1) / 2 = k + 1 by omega, show (N + 1) / 2 = k + 1 by omega,
        show N / 2 = k by omega,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) (f := fun i ↦ f (2 * i - 1)),
        show 2 * (k + 1) - 1 = N by omega, add_assoc]

private lemma sum_range_step_decomp {M : Type*} [AddCommMonoid M] (N : ℕ) (g fS fD fR : ℕ → M)
    (hfS : ∀ i, 1 ≤ i → fS i = g (2 * (i - 1)))
    (hfD : ∀ i, 1 ≤ i → fD i = g (2 * i - 1))
    (hfR : ∀ i, 1 ≤ i → i ≤ N / 2 → fR i = fS i + fD i) :
    (∑ t ∈ Finset.range N, g t =
        (∑ i ∈ Finset.Icc 1 ((N + 1) / 2), fS i) + ∑ i ∈ Finset.Icc 1 (N / 2), fD i) ∧
      ((∑ i ∈ Finset.Icc 1 ((N + 1) / 2), fS i) + (∑ i ∈ Finset.Icc 1 (N / 2), fD i) =
        (∑ i ∈ Finset.Icc 1 (N / 2), fR i) + if Odd N then fS (N / 2 + 1) else 0) := by
  have hS : ∑ i ∈ Finset.Icc 1 ((N + 1) / 2), g (2 * (i - 1)) =
      ∑ i ∈ Finset.Icc 1 ((N + 1) / 2), fS i :=
    Finset.sum_congr rfl fun i hi ↦ (hfS i (Finset.mem_Icc.mp hi).1).symm
  have hD : ∑ i ∈ Finset.Icc 1 (N / 2), g (2 * i - 1) = ∑ i ∈ Finset.Icc 1 (N / 2), fD i :=
    Finset.sum_congr rfl fun i hi ↦ (hfD i (Finset.mem_Icc.mp hi).1).symm
  have hR : ∑ i ∈ Finset.Icc 1 (N / 2), (fS i + fD i) = ∑ i ∈ Finset.Icc 1 (N / 2), fR i :=
    Finset.sum_congr rfl fun i hi ↦ (hfR i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).symm
  refine ⟨by rw [sum_range_even_add_odd, hS, hD], ?_⟩
  split_ifs with hodd
  · obtain ⟨k, hk⟩ := hodd
    rw [show (N + 1) / 2 = N / 2 + 1 by omega, Finset.sum_Icc_succ_top (Nat.le_add_left 1 _),
      add_right_comm, ← Finset.sum_add_distrib, hR]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
    rw [show (N + 1) / 2 = N / 2 by omega, ← Finset.sum_add_distrib, hR, add_zero]

private lemma sum_range_add_eq (d r : ℕ → ℕ) :
    ∀ k, (∀ t < k, d t + r (t + 1) = r t) → (∑ t ∈ Finset.range k, d t) + r k = r 0
  | 0, _ => by simp
  | k + 1, h => by
    have ih := sum_range_add_eq d r k fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    have hk := h k (Nat.lt_succ_self k); rw [Finset.sum_range_succ]; omega

/-- **Isolated-vertex telescoping inequality**: the total signed increment in isolated vertices
over the entire play equals `-(isolatedCount F : ℤ)` and is therefore nonpositive. -/
theorem sum_isolatedIncrement_le_zero (P : CompIndepPlay F) :
    ((∑ i ∈ Finset.Icc 1 P.swellerRounds, P.swellerK i) +
        (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.diminisherK i) =
      (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundK i) +
        if Odd P.numMoves then P.swellerK (P.diminisherRounds + 1) else 0) ∧
    (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundK i) +
      (if Odd P.numMoves then P.swellerK (P.diminisherRounds + 1) else 0) ≤ 0 := by
  have htel : ∑ t ∈ Finset.range P.numMoves, P.stepK t =
      (isolatedCount (P.residualGraph P.numMoves) : ℤ) -
        (isolatedCount (P.residualGraph 0) : ℤ) := by
    rw [← Finset.sum_range_sub (fun t ↦ (isolatedCount (P.residualGraph t) : ℤ))]
    exact Finset.sum_congr rfl fun t ht ↦ by
      have hlt := Finset.mem_range.mp ht
      simp [stepK, hlt, isolatedIncrement_def, isolatedCount_congr (P.residualStepIso hlt)]
  have _ := P.isEmpty_residualVerts_numMoves
  rw [isolatedCount_of_isEmpty, isolatedCount_congr P.residualGraphZeroIso] at htel
  obtain ⟨h1, h2⟩ := sum_range_step_decomp P.numMoves P.stepK P.swellerK P.diminisherK P.roundK
    (fun i hi ↦ by simp [swellerK, hi]) (fun i hi ↦ by simp [diminisherK, hi])
    (fun i hi₁ hi₂ ↦ P.roundK_eq_add hi₁ hi₂)
  rw [← swellerRounds_def, ← diminisherRounds_def] at h1 h2
  have hsum := htel.symm.trans (h1.trans h2); exact ⟨h2, by omega⟩

private lemma ncard_edgeSet_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (φ : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map φ '' G₁.edgeSet = G₂.edgeSet := by
    ext d; induction d using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨?_, fun h ↦ ⟨s(φ.symm a, φ.symm b), φ.map_adj_iff.mp (by simpa using h), by simp⟩⟩
      rintro ⟨c, hc, heq⟩; induction c using Sym2.ind with | _ x y =>
        rcases Sym2.eq_iff.mp (show s(φ x, φ y) = s(a, b) from heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact φ.map_adj_iff.mpr hc
        · exact (φ.map_adj_iff.mpr hc).symm
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

variable [Finite V]

/-- **Vertex conservation**: the vertices removed over all Sweller and Diminisher moves (and over
all complete two-player rounds plus any final odd move) sum to `Nat.card V`. -/
theorem sum_removedVertices_eq_nat_card (P : CompIndepPlay F) :
    Nat.card V = (∑ i ∈ Finset.Icc 1 P.swellerRounds, P.swellerV i) +
        (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.diminisherV i) ∧
      Nat.card V = (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundV i) +
        if Odd P.numMoves then P.swellerV (P.diminisherRounds + 1) else 0 := by
  have htel := sum_range_add_eq P.stepV (fun t ↦ Nat.card (P.residualVerts t)) P.numMoves
    fun t ht ↦ by
      simp only [stepV, ht, ↓reduceDIte, ← Nat.card_congr (P.residualStepIso ht).toEquiv]
      exact removedVertices_add_nat_card_deleteClosedNeighborhood _ _
  rw [Nat.card_eq_zero.mpr (Or.inl P.isEmpty_residualVerts_numMoves), Nat.add_zero,
    Nat.card_congr P.residualGraphZeroIso.toEquiv] at htel
  obtain ⟨h1, h2⟩ := sum_range_step_decomp P.numMoves P.stepV P.swellerV P.diminisherV P.roundV
    (fun i hi ↦ by simp [swellerV, hi]) (fun i hi ↦ by simp [diminisherV, hi])
    (fun i hi₁ hi₂ ↦ P.roundV_eq_add hi₁ hi₂)
  rw [← swellerRounds_def, ← diminisherRounds_def] at h1 h2
  exact ⟨htel.symm.trans h1, htel.symm.trans (h1.trans h2)⟩

/-- **Edge conservation on forests**: on an acyclic graph `F`, the edges removed throughout `P`
sum to `Nat.card V - Nat.card F.ConnectedComponent`. -/
theorem sum_removedEdges_eq_sub_connectedComponent (P : CompIndepPlay F) (hF : F.IsAcyclic) :
    Nat.card V - Nat.card F.ConnectedComponent =
        (∑ i ∈ Finset.Icc 1 P.swellerRounds, P.swellerE i) +
          (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.diminisherE i) ∧
      Nat.card V - Nat.card F.ConnectedComponent =
        (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundE i) +
          if Odd P.numMoves then P.swellerE (P.diminisherRounds + 1) else 0 := by
  have htel := sum_range_add_eq P.stepE (fun t ↦ (P.residualGraph t).edgeSet.ncard) P.numMoves
    fun t ht ↦ by
      simp only [stepE, ht, ↓reduceDIte, ← ncard_edgeSet_iso (P.residualStepIso ht)]
      exact removedEdges_add_ncard_edgeSet_deleteClosedNeighborhood _ _
  have _ := P.isEmpty_residualVerts_numMoves
  have hempty : (P.residualGraph P.numMoves).edgeSet = ∅ := Set.eq_empty_of_isEmpty _
  have hacyc := hF.ncard_edgeSet_add_card_connectedComponent
  rw [hempty, Set.ncard_empty, Nat.add_zero, ncard_edgeSet_iso P.residualGraphZeroIso,
    show F.edgeSet.ncard = Nat.card V - Nat.card F.ConnectedComponent by omega] at htel
  obtain ⟨h1, h2⟩ := sum_range_step_decomp P.numMoves P.stepE P.swellerE P.diminisherE P.roundE
    (fun i hi ↦ by simp [swellerE, hi]) (fun i hi ↦ by simp [diminisherE, hi])
    (fun i hi₁ hi₂ ↦ P.roundE_eq_add hi₁ hi₂)
  rw [← swellerRounds_def, ← diminisherRounds_def] at h1 h2
  exact ⟨htel.symm.trans h1, htel.symm.trans (h1.trans h2)⟩

/-- Linear score combination over all Diminisher rounds and any final odd Sweller move. -/
theorem sum_roundScore_eq_linear (P : CompIndepPlay F) :
    (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundScore i) +
        (if Odd P.numMoves then P.swellerScore (P.diminisherRounds + 1) else 0) =
      (1 - swellerBeta) *
          (((∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundK i) +
            if Odd P.numMoves then P.swellerK (P.diminisherRounds + 1) else 0 : ℤ) : ℝ) +
        (((∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundV i) +
          if Odd P.numMoves then P.swellerV (P.diminisherRounds + 1) else 0 : ℕ) : ℝ) -
        swellerAlpha *
          (((∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundE i) +
            if Odd P.numMoves then P.swellerE (P.diminisherRounds + 1) else 0 : ℕ) : ℝ) := by
  have hsum : ∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundScore i =
      ∑ i ∈ Finset.Icc 1 P.diminisherRounds,
        ((1 - swellerBeta) * (P.roundK i : ℝ) + (P.roundV i : ℝ) -
          swellerAlpha * (P.roundE i : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ P.roundScore_eq_linear i
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  split_ifs with hodd
  · rw [P.swellerScore_eq_linear]; push_cast; ring
  · push_cast; ring
end Telescoping

end CompIndepPlay

/-! ### 4. Saddle-Point Witness Play for Greedy Sweller Strategy -/

section SaddlePoint
variable {V : Type*}

private def emptyPlay [IsEmpty V] (F : SimpleGraph V) : CompIndepPlay F where
  numMoves := 0
  move := Fin.elim0
  move_notMem := fun t ↦ t.elim0
  dominating := by rw [Set.range_eq_empty]; exact F.isDominatingSet_empty_iff.mpr ‹IsEmpty V›

private lemma notMem_setClosedNeighborSet_insert_image_iff {F : SimpleGraph V} {u : V}
    (S : Set {v : V // v ∉ F.closedNeighborSet u}) {w : V} (hw : w ∉ F.closedNeighborSet u) :
    ⟨w, hw⟩ ∉ (F.deleteClosedNeighborhood u).setClosedNeighborSet S ↔
      w ∉ F.setClosedNeighborSet (insert u (Subtype.val '' S)) := by
  rw [F.setClosedNeighborSet_insert u (Subtype.val '' S), Set.mem_union, not_or]
  refine ⟨fun hnot ↦ ⟨hw, fun hmem ↦ hnot ?_⟩, fun ⟨_, hnot⟩ hmem ↦ hnot ?_⟩
  · rw [F.mem_setClosedNeighborSet] at hmem
    rw [(F.deleteClosedNeighborhood u).mem_setClosedNeighborSet]
    rcases hmem with ⟨x, hxS, hxw⟩ | ⟨_, ⟨x, hxS, rfl⟩, hadj⟩
    · exact Or.inl ((Subtype.ext hxw : x = ⟨w, hw⟩) ▸ hxS)
    · exact Or.inr ⟨x, hxS, (F.deleteClosedNeighborhood_adj u x ⟨w, hw⟩).mpr hadj⟩
  · rw [(F.deleteClosedNeighborhood u).mem_setClosedNeighborSet] at hmem
    rw [F.mem_setClosedNeighborSet]
    rcases hmem with hxS | ⟨x, hxS, hadj⟩
    · exact Or.inl ⟨⟨w, hw⟩, hxS, rfl⟩
    · exact Or.inr ⟨x.1, ⟨x, hxS, rfl⟩, (F.deleteClosedNeighborhood_adj u x ⟨w, hw⟩).mp hadj⟩

private lemma finCases_prefixSet_eq {F : SimpleGraph V} {u : V}
    (P' : CompIndepPlay (F.deleteClosedNeighborhood u)) (t : ℕ) :
    {v : V | ∃ r : Fin (P'.numMoves + 1), r.1 < t + 1 ∧
      Fin.cases u (fun s ↦ (P'.move s).1) r = v} =
      insert u (Subtype.val '' P'.prefixSet t) := by
  ext v; simp only [Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.val_zero, Nat.zero_lt_succ,
    Fin.cases_zero, true_and, Fin.val_succ, add_lt_add_iff_right, Fin.cases_succ,
    Set.mem_insert_iff, Set.mem_image, CompIndepPlay.mem_prefixSet_iff]
  exact ⟨fun h ↦ h.imp Eq.symm fun ⟨s, hs, hv⟩ ↦ ⟨P'.move s, ⟨s, hs, rfl⟩, hv⟩,
    fun h ↦ h.imp Eq.symm fun ⟨_, ⟨s, hs, rfl⟩, hv⟩ ↦ ⟨s, hs, hv⟩⟩

private def consPlay (F : SimpleGraph V) (u : V)
    (P' : CompIndepPlay (F.deleteClosedNeighborhood u)) : CompIndepPlay F where
  numMoves := P'.numMoves + 1
  move := Fin.cases u (fun s ↦ (P'.move s).1)
  move_notMem := fun r ↦ by
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
    · have hempty : {v : V | ∃ s : Fin (P'.numMoves + 1), s < 0 ∧
          Fin.cases u (fun s' ↦ (P'.move s').1) s = v} = ∅ := by ext v; simp
      rw [hempty, F.setClosedNeighborSet_empty]; exact Set.notMem_empty u
    · change (P'.move s).1 ∉ F.setClosedNeighborSet
        {v : V | ∃ r' : Fin (P'.numMoves + 1), r'.1 < s.1 + 1 ∧
          Fin.cases u (fun s' ↦ (P'.move s').1) r' = v}
      rw [finCases_prefixSet_eq]
      exact (notMem_setClosedNeighborSet_insert_image_iff (P'.prefixSet s.1) (P'.move s).2).mp
        (P'.move_notMem s)
  dominating := by
    rw [F.isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
    intro w
    have hrange : Set.range (Fin.cases u (fun s ↦ (P'.move s).1)) =
        insert u (Subtype.val '' Set.range P'.move) := by
      rw [← Set.range_comp]
      ext v; simp [Set.mem_range, Function.comp_def, Fin.exists_fin_succ, eq_comm]
    rw [hrange]
    by_cases hw : w ∈ F.closedNeighborSet u
    · rw [F.setClosedNeighborSet_insert]; exact Or.inl hw
    · by_contra hnot
      have hnot' := (notMem_setClosedNeighborSet_insert_image_iff _ hw).mpr hnot
      rw [((F.deleteClosedNeighborhood u).isDominatingSet_iff_setClosedNeighborSet_eq_univ _).mp
        P'.dominating] at hnot'
      exact hnot' (Set.mem_univ _)

private lemma consPlay_prefixSet_succ (F : SimpleGraph V) (u : V)
    (P' : CompIndepPlay (F.deleteClosedNeighborhood u)) (t : ℕ) :
    (consPlay F u P').prefixSet (t + 1) = insert u (Subtype.val '' P'.prefixSet t) :=
  finCases_prefixSet_eq P' t

private def consPlayResidualIso (F : SimpleGraph V) (u : V)
    (P' : CompIndepPlay (F.deleteClosedNeighborhood u)) (t : ℕ) :
    (consPlay F u P').residualGraph (t + 1) ≃g P'.residualGraph t where
  toEquiv := ⟨fun x ↦ by
      have hx := x.2; rw [CompIndepPlay.mem_residualVerts_iff, consPlay_prefixSet_succ] at hx
      have hxu : x.1 ∉ F.closedNeighborSet u := fun hu ↦
        hx ((F.setClosedNeighborSet_insert u _).symm.subset (Or.inl hu))
      exact ⟨⟨x.1, hxu⟩, (notMem_setClosedNeighborSet_insert_image_iff _ hxu).mpr hx⟩,
    fun y ↦ ⟨y.1.1, by
      rw [CompIndepPlay.mem_residualVerts_iff, consPlay_prefixSet_succ]
      exact (notMem_setClosedNeighborSet_insert_image_iff _ y.1.2).mp y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := by intro a b; exact (F.deleteClosedNeighborhood_adj u _ _).symm

private lemma consPlayResidualIso_stepMove (F : SimpleGraph V) (u : V)
    (P' : CompIndepPlay (F.deleteClosedNeighborhood u)) {t : ℕ} (ht : t < P'.numMoves) :
    consPlayResidualIso F u P' t ((consPlay F u P').stepMove (Nat.succ_lt_succ ht)) =
      P'.stepMove ht := by
  apply Subtype.ext; apply Subtype.ext; rfl

private lemma exists_greedyPlay_aux :
    ∀ (n : ℕ) {U : Type*} [Finite U] (F : SimpleGraph U), Nat.card U ≤ n →
      ∃ P : CompIndepPlay F, P.IsGreedySwellerPlay ∧ P.numMoves ≤ F.compIndepSweller
  | 0, U, _, F, hn => by
    have : IsEmpty U := Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn) |>.resolve_right
      (not_infinite_iff_finite.mpr ‹Finite U›)
    exact ⟨emptyPlay F, fun t ↦ t.elim0, by simp [emptyPlay]⟩
  | n + 1, U, _, F, hn => by
    rcases isEmpty_or_nonempty U with hE | hNE
    · exact ⟨emptyPlay F, fun t ↦ t.elim0, by simp [emptyPlay]⟩
    · let w₁ := greedySwellerMove F
      have hw₁ : IsGreedySwellerMove F w₁ := isGreedySwellerMove_greedySwellerMove F
      let F₁ := F.deleteClosedNeighborhood w₁
      have hcard₁ : Nat.card {v : U // v ∉ F.closedNeighborSet w₁} < Nat.card U := by
        have := one_le_removedVertices F w₁
        have := removedVertices_add_nat_card_deleteClosedNeighborhood F w₁; omega
      rcases isEmpty_or_nonempty {v : U // v ∉ F.closedNeighborSet w₁} with hE₁ | hNE₁
      · let P := consPlay F w₁ (emptyPlay F₁)
        refine ⟨P, fun t _ ↦ ?_, F.one_le_compIndepSweller_of_nonempty⟩
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨s, _⟩
        · exact (isGreedySwellerMove_congr P.residualGraphZeroIso (P.stepMove _)).mpr hw₁
        · exact s.elim0
      · let _ := Fintype.ofFinite {v : U // v ∉ F.closedNeighborSet w₁}
        obtain ⟨w₂, _, hw₂⟩ := Finset.exists_min_image Finset.univ
          (fun w ↦ 1 + (F₁.deleteClosedNeighborhood w).compIndepSweller) Finset.univ_nonempty
        let F₂ := F₁.deleteClosedNeighborhood w₂
        have hcard₂ : Nat.card {x // x ∉ F₁.closedNeighborSet w₂} <
            Nat.card {v : U // v ∉ F.closedNeighborSet w₁} := by
          have := one_le_removedVertices F₁ w₂
          have := removedVertices_add_nat_card_deleteClosedNeighborhood F₁ w₂; omega
        obtain ⟨P₂, hP₂, hle₂⟩ := exists_greedyPlay_aux n F₂ (by omega)
        let P := consPlay F w₁ (consPlay F₁ w₂ P₂)
        refine ⟨P, ?_, ?_⟩
        · intro t ht
          rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
          · exact (isGreedySwellerMove_congr P.residualGraphZeroIso (P.stepMove _)).mpr hw₁
          · rcases Fin.eq_zero_or_eq_succ t' with rfl | ⟨s, rfl⟩
            · obtain ⟨k, hk⟩ := ht; change 1 = k + k at hk; omega
            · have hs_even : Even s.1 := by
                obtain ⟨k, hk⟩ := ht; change s.1 + 2 = k + k at hk; exact ⟨k - 1, by omega⟩
              have hstep₁ := consPlayResidualIso_stepMove F w₁ (consPlay F₁ w₂ P₂) s.succ.2
              have hstep₂ := consPlayResidualIso_stepMove F₁ w₂ P₂ s.2
              have hgreedy₂ := (isGreedySwellerMove_congr (consPlayResidualIso F₁ w₂ P₂ s.1)
                ((consPlay F₁ w₂ P₂).stepMove s.succ.2)).mpr (hstep₂.symm ▸ hP₂ s hs_even)
              exact (isGreedySwellerMove_congr
                (consPlayResidualIso F w₁ (consPlay F₁ w₂ P₂) (s.1 + 1))
                (P.stepMove s.succ.succ.2)).mpr (hstep₁.symm ▸ hgreedy₂)
        · have hdim : 1 + F₂.compIndepSweller ≤ F₁.compIndepDiminisher :=
            F₁.le_compIndepDiminisher_of_forall_move fun u ↦ hw₂ u (Finset.mem_univ u)
          have hsw : 1 + F₁.compIndepDiminisher ≤ F.compIndepSweller :=
            F.one_add_compIndepDiminisher_le_compIndepSweller w₁
          change P₂.numMoves + 2 ≤ F.compIndepSweller
          omega

/-- **Saddle-point witness play**: on every finite simple graph `F`, when Sweller plays
`greedySwellerMove` and Diminisher replies optimally, the resulting greedy Sweller play trace `P`
lasts at most `F.compIndepSweller` moves ($N \le I_s(F)$). -/
theorem exists_isGreedySwellerPlay_le_compIndepSweller [Finite V] (F : SimpleGraph V) :
    ∃ P : CompIndepPlay F, P.IsGreedySwellerPlay ∧ P.numMoves ≤ F.compIndepSweller := by
  exact exists_greedyPlay_aux (Nat.card V) F le_rfl
end SaddlePoint

end Papers.arxiv_2303_09993

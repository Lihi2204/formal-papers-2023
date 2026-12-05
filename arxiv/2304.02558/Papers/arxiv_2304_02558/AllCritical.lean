module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.Defs
public import Papers.arxiv_2304_02558.GaleShapley

import Papers.arxiv_2304_02558.Combinatorics
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# The All-Critical-Edges Case $E_c = E$ (`arXiv:2304.02558`, Section 3.1)

This module formalizes Section 3.1 of Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a
Wide Range of Max-SMTI Problems* (`arXiv:2304.02558`), covering the case where every edge is
critical ($E_c = E$).

## Main definitions

- `LexKey`: lexicographic preference key `(tier, score, tieCopy, tieEdge)` with strict ordering
  `LexKey.better` (smaller `tier`, larger `score`, smaller `tieCopy`, smaller `tieEdge`).
- `AllCritCopy`: the parallel copy labels $a, b_0, b_1, c, x_1, \dots, x_t, z_1, \dots, z_s$.
- `ExtEdgeAllCrit`: edges of the extended strict-preference instance $I'$.
- `allCritExtendedInstance`: the extended `StrictMultigraphInstance` $I'$ with strict preferences
  following the value-and-tiebreaking rule of Section 3.1.
- `allCritApproxMatching`: projection $M$ of the Gale-Shapley output $M'$ in $I'$.

## Main results

- `card_extEdgeAllCrit_le`: $|E'| \le (s + t + 4) |E|$.
- `allCritApproxMatching_isCritical` (Claim 1, `main.tex:240-242`): $M$ is critical.
- `allCritApproxMatching_isCGStable` (Claim 2, `main.tex:253-256`): $M$ is $c\gamma$-stable.
- `two_mul_card_le_three_mul_allCritApproxMatching` (Claim 3, `main.tex:268-270`): for any
  $c\gamma$-stable (hence any $c\gamma$-min stable) matching $N$, $2 |N| \le 3 |M|$.
- `theorem_allCritical_three_halves_approx` (Theorem 1, `main.tex:233-235`): combined
  $\frac{3}{2}$-approximation and $\mathcal{O}((s + t) |E|)$ step-count guarantee for $E_c = E$.
-/

public section

namespace Papers.arxiv_2304_02558

open Set
open scoped BigOperators

/-! ### 1. Reusable Lexicographic Preference Key -/

/-- A 4-component preference key `(tier, score, tieCopy, tieEdge)` used to build strict total
preference orders on duplicated edges: smaller `tier` is better, then larger `score`, then smaller
`tieCopy`, then smaller `tieEdge`. -/
@[ext]
structure LexKey where
  /-- Major tier index (smaller is strictly preferred). -/
  tier : ℕ
  /-- Real preference score within the tier (larger is strictly preferred). -/
  score : ℝ
  /-- Copy tie-breaking rank at equal `(tier, score)` (smaller is strictly preferred). -/
  tieCopy : ℕ
  /-- Edge tie-breaking index at equal `(tier, score, tieCopy)` (smaller is strictly preferred). -/
  tieEdge : ℕ

namespace LexKey

/-- Strict preference relation on `LexKey`: `better k₁ k₂` iff `k₁` beats `k₂` lexicographically. -/
def better (k₁ k₂ : LexKey) : Prop :=
  k₁.tier < k₂.tier ∨
    (k₁.tier = k₂.tier ∧
      (k₂.score < k₁.score ∨
        (k₁.score = k₂.score ∧
          (k₁.tieCopy < k₂.tieCopy ∨
            (k₁.tieCopy = k₂.tieCopy ∧ k₁.tieEdge < k₂.tieEdge)))))

/-- Characterization of `LexKey.better`. -/
theorem better_iff {k₁ k₂ : LexKey} :
    k₁.better k₂ ↔
      k₁.tier < k₂.tier ∨
        (k₁.tier = k₂.tier ∧
          (k₂.score < k₁.score ∨
            (k₁.score = k₂.score ∧
              (k₁.tieCopy < k₂.tieCopy ∨
                (k₁.tieCopy = k₂.tieCopy ∧ k₁.tieEdge < k₂.tieEdge))))) :=
  Iff.rfl

/-- Irreflexivity of `LexKey.better`. -/
theorem better_irrefl (k : LexKey) : ¬ k.better k := by
  simp [better]

/-- Transitivity of `LexKey.better`. -/
theorem better_trans {k₁ k₂ k₃ : LexKey} (h₁₂ : k₁.better k₂) (h₂₃ : k₂.better k₃) :
    k₁.better k₃ := by
  simp only [better] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ht₁ | ⟨ht₁, hs₁ | ⟨hs₁, hc₁ | ⟨hc₁, he₁⟩⟩⟩ <;>
    rcases h₂₃ with ht₂ | ⟨ht₂, hs₂ | ⟨hs₂, hc₂ | ⟨hc₂, he₂⟩⟩⟩
  · exact Or.inl (ht₁.trans ht₂)
  · exact Or.inl (ht₂ ▸ ht₁)
  · exact Or.inl (ht₂ ▸ ht₁)
  · exact Or.inl (ht₂ ▸ ht₁)
  · exact Or.inl (ht₁.symm ▸ ht₂)
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inl (hs₂.trans hs₁)⟩
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inl (hs₂ ▸ hs₁)⟩
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inl (hs₂ ▸ hs₁)⟩
  · exact Or.inl (ht₁.symm ▸ ht₂)
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inl (hs₁.symm ▸ hs₂)⟩
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inr ⟨hs₁.trans hs₂, Or.inl (hc₁.trans hc₂)⟩⟩
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inr ⟨hs₁.trans hs₂, Or.inl (hc₂ ▸ hc₁)⟩⟩
  · exact Or.inl (ht₁.symm ▸ ht₂)
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inl (hs₁.symm ▸ hs₂)⟩
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inr ⟨hs₁.trans hs₂, Or.inl (hc₁.symm ▸ hc₂)⟩⟩
  · exact Or.inr ⟨ht₁.trans ht₂, Or.inr ⟨hs₁.trans hs₂, Or.inr ⟨hc₁.trans hc₂, he₁.trans he₂⟩⟩⟩

/-- Trichotomy / totality of `LexKey.better` on distinct keys. -/
theorem better_total {k₁ k₂ : LexKey} (hne : k₁ ≠ k₂) : k₁.better k₂ ∨ k₂.better k₁ := by
  rcases lt_trichotomy k₁.tier k₂.tier with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy k₂.score k₁.score with hs | hs | hs
    · exact Or.inl (Or.inr ⟨h, Or.inl hs⟩)
    · rcases lt_trichotomy k₁.tieCopy k₂.tieCopy with hc | hc | hc
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hs.symm, Or.inl hc⟩⟩)
      · rcases lt_trichotomy k₁.tieEdge k₂.tieEdge with he | he | he
        · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hs.symm, Or.inr ⟨hc, he⟩⟩⟩)
        · exact absurd (LexKey.ext h hs.symm hc he) hne
        · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hs, Or.inr ⟨hc.symm, he⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hs, Or.inl hc⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl hs⟩)
  · exact Or.inr (Or.inl h)

/-- Strictly smaller tier implies `better`. -/
theorem better_of_tier_lt {k₁ k₂ : LexKey} (h : k₁.tier < k₂.tier) : k₁.better k₂ :=
  Or.inl h

/-- Equal tier and strictly larger score implies `better`. -/
theorem better_of_score_gt {k₁ k₂ : LexKey} (ht : k₁.tier = k₂.tier) (hs : k₂.score < k₁.score) :
    k₁.better k₂ :=
  Or.inr ⟨ht, Or.inl hs⟩

/-- Equal tier, weak score advantage, and strictly smaller `tieCopy` implies `better`. -/
theorem better_of_score_ge_of_tieCopy_lt {k₁ k₂ : LexKey} (ht : k₁.tier = k₂.tier)
    (hs : k₂.score ≤ k₁.score) (hc : k₁.tieCopy < k₂.tieCopy) : k₁.better k₂ := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact Or.inr ⟨ht, Or.inl hlt⟩
  · exact Or.inr ⟨ht, Or.inr ⟨heq.symm, Or.inl hc⟩⟩

/-- If `k₁.better k₂`, then `k₁.tier ≤ k₂.tier`. -/
theorem tier_le_of_better {k₁ k₂ : LexKey} (h : k₁.better k₂) : k₁.tier ≤ k₂.tier := by
  rcases h with ht | ⟨ht, _⟩
  · exact ht.le
  · exact ht.le

/-- If `k₁.better k₂` and `k₁.tier = k₂.tier`, then `k₂.score ≤ k₁.score`. -/
theorem score_ge_of_better {k₁ k₂ : LexKey} (h : k₁.better k₂) (ht : k₁.tier = k₂.tier) :
    k₂.score ≤ k₁.score := by
  rcases h with hlt | ⟨_, hs | ⟨hs, _⟩⟩
  · exact absurd ht (ne_of_lt hlt)
  · exact hs.le
  · exact hs.ge

end LexKey

/-! ### 2. Extended Instance Construction for $E_c = E$ -/

/-- Copy labels for Section 3.1 ($E_c = E$): `a`, `b0`, `b1`, `c`, `x i` ($i \in [t]$), and
`z j` ($j \in [s]$). -/
inductive AllCritCopy (s t : ℕ) : Type
  | a
  | b0
  | b1
  | c
  | x (i : Fin t)
  | z (j : Fin s)
  deriving DecidableEq

namespace AllCritCopy

/-- Equivalence between `AllCritCopy s t` and `Fin 4 ⊕ Fin t ⊕ Fin s`. -/
def toSum (s t : ℕ) : AllCritCopy s t ≃ Fin 4 ⊕ Fin t ⊕ Fin s where
  toFun
    | .a => Sum.inl 0
    | .b0 => Sum.inl 1
    | .b1 => Sum.inl 2
    | .c => Sum.inl 3
    | .x i => Sum.inr (Sum.inl i)
    | .z j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl ⟨0, _⟩ => .a
    | Sum.inl ⟨1, _⟩ => .b0
    | Sum.inl ⟨2, _⟩ => .b1
    | Sum.inl ⟨3, _⟩ => .c
    | Sum.inr (Sum.inl i) => .x i
    | Sum.inr (Sum.inr j) => .z j
  left_inv c₀ := by cases c₀ <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | i | j
    · match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · rfl
    · rfl

instance instFintype (s t : ℕ) : Fintype (AllCritCopy s t) :=
  Fintype.ofEquiv _ (toSum s t).symm

/-- Exact cardinality of `AllCritCopy s t`. -/
theorem card_eq (s t : ℕ) : Fintype.card (AllCritCopy s t) = s + t + 4 := by
  rw [Fintype.card_congr (toSum s t), Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Existence predicate for a copy of edge `e` in the $E_c = E$ construction:
`a, b0, b1, c` always exist; `x i` exists iff `right e ∈ critW`; `z j` exists iff
`left e ∈ critU`. -/
@[expose] def valid {U W E : Type*} {s t : ℕ} (I : MaxCGSMTIInstance U W E) (e : E) :
    AllCritCopy s t → Prop
  | .a | .b0 | .b1 | .c => True
  | .x _ => I.graph.right e ∈ I.critW
  | .z _ => I.graph.left e ∈ I.critU

end AllCritCopy

section AllCriticalModel

variable {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]

/-- Number of critical vertices in `U` ($s = |C \cap U|$). -/
noncomputable def numCritU (I : MaxCGSMTIInstance U W E) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : U ↦ u ∈ I.critU).card

/-- Number of critical vertices in `W` ($t = |C \cap W|$). -/
noncomputable def numCritW (I : MaxCGSMTIInstance U W E) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : W ↦ w ∈ I.critW).card

omit [Fintype W] [Fintype E] in
/-- Cardinality characterization of `numCritU`. -/
theorem numCritU_eq_card (I : MaxCGSMTIInstance U W E) [DecidablePred (· ∈ I.critU)] :
    numCritU I = (Finset.univ.filter fun u : U ↦ u ∈ I.critU).card := by
  classical
  simp only [numCritU]
  congr 1; ext u; simp

omit [Fintype U] [Fintype E] in
/-- Cardinality characterization of `numCritW`. -/
theorem numCritW_eq_card (I : MaxCGSMTIInstance U W E) [DecidablePred (· ∈ I.critW)] :
    numCritW I = (Finset.univ.filter fun w : W ↦ w ∈ I.critW).card := by
  classical
  simp only [numCritW]
  congr 1; ext w; simp

/-- An edge in the extended instance $I'$ for the $E_c = E$ algorithm. -/
@[ext]
structure ExtEdgeAllCrit (I : MaxCGSMTIInstance U W E) where
  /-- Original edge in $E$. -/
  edge : E
  /-- Copy label in `AllCritCopy (numCritU I) (numCritW I)`. -/
  copy : AllCritCopy (numCritU I) (numCritW I)
  /-- Proof that this copy is created for `edge`. -/
  valid : copy.valid I edge

/-- Canonical equivalence for `Fintype (ExtEdgeAllCrit I)`. -/
noncomputable def extEdgeAllCritEquiv (I : MaxCGSMTIInstance U W E) :
    ExtEdgeAllCrit I ≃ {p : E × AllCritCopy (numCritU I) (numCritW I) // p.2.valid I p.1} where
  toFun e' := ⟨(e'.edge, e'.copy), e'.valid⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeExtEdgeAllCrit (I : MaxCGSMTIInstance U W E) :
    Fintype (ExtEdgeAllCrit I) := by
  classical
  exact Fintype.ofEquiv _ (extEdgeAllCritEquiv I).symm

/-- Size bound on the extended edge set: $|E'| \le (s + t + 4) |E|$. -/
theorem card_extEdgeAllCrit_le (I : MaxCGSMTIInstance U W E) :
    Fintype.card (ExtEdgeAllCrit I) ≤ (numCritU I + numCritW I + 4) * Fintype.card E := by
  classical
  rw [Fintype.card_congr (extEdgeAllCritEquiv I)]
  calc
    Fintype.card {p : E × AllCritCopy (numCritU I) (numCritW I) // p.2.valid I p.1}
        ≤ Fintype.card (E × AllCritCopy (numCritU I) (numCritW I)) := Fintype.card_subtype_le _
    _ = Fintype.card E * Fintype.card (AllCritCopy (numCritU I) (numCritW I)) :=
      Fintype.card_prod _ _
    _ = (numCritU I + numCritW I + 4) * Fintype.card E := by
      rw [AllCritCopy.card_eq, Nat.mul_comm]

/-- Arbitrary fixed injective tie-breaking index on `E`. -/
private noncomputable def edgeTieIndex (e : E) : ℕ :=
  (Fintype.equivFin E e).val

private lemma edgeTieIndex_injective : Function.Injective (edgeTieIndex (E := E)) := fun _ _ h ↦
  (Fintype.equivFin E).injective (Fin.ext h)

/-- $U$-side preference key for `ExtEdgeAllCrit I`, implementing
$x_1 \succ \dots \succ x_t \succ a \succeq^\gamma b_0 \succeq^{\delta - \gamma} b_1 \succ c \succ
z_s \succ \dots \succ z_1$. -/
noncomputable def allCritKeyU (I : MaxCGSMTIInstance U W E) (e' : ExtEdgeAllCrit I) : LexKey :=
  let s := numCritU I
  let t := numCritW I
  let e := e'.edge
  let idx := edgeTieIndex e
  match e'.copy with
  | .x i => ⟨i.val, I.prefU e, 0, idx⟩
  | .a => ⟨t, I.prefU e, 2, idx⟩
  | .b0 => ⟨t, I.prefU e - I.gammaU e, 1, idx⟩
  | .b1 => ⟨t, I.prefU e - I.deltaU e, 0, idx⟩
  | .c => ⟨t + 1, I.prefU e, 0, idx⟩
  | .z j => ⟨t + 2 + (s - 1 - j.val), I.prefU e, 0, idx⟩

/-- $W$-side preference key for `ExtEdgeAllCrit I`, implementing
$z_1 \succ \dots \succ z_s \succ c \succeq^\gamma b_1 \succeq^{\delta - \gamma} b_0 \succ a \succ
x_t \succ \dots \succ x_1$. -/
noncomputable def allCritKeyW (I : MaxCGSMTIInstance U W E) (e' : ExtEdgeAllCrit I) : LexKey :=
  let s := numCritU I
  let t := numCritW I
  let e := e'.edge
  let idx := edgeTieIndex e
  match e'.copy with
  | .z j => ⟨j.val, I.prefW e, 0, idx⟩
  | .c => ⟨s, I.prefW e, 2, idx⟩
  | .b1 => ⟨s, I.prefW e - I.gammaW e, 1, idx⟩
  | .b0 => ⟨s, I.prefW e - I.deltaW e, 0, idx⟩
  | .a => ⟨s + 1, I.prefW e, 0, idx⟩
  | .x i => ⟨s + 2 + (t - 1 - i.val), I.prefW e, 0, idx⟩

private lemma allCritKeyU_injective (I : MaxCGSMTIInstance U W E) :
    Function.Injective (allCritKeyU I) := by
  intro e₁ e₂ h
  have htier : (allCritKeyU I e₁).tier = (allCritKeyU I e₂).tier := congrArg LexKey.tier h
  have htie : (allCritKeyU I e₁).tieCopy = (allCritKeyU I e₂).tieCopy := congrArg LexKey.tieCopy h
  have hedge : (allCritKeyU I e₁).tieEdge = (allCritKeyU I e₂).tieEdge := congrArg LexKey.tieEdge h
  have heq_edge : e₁.edge = e₂.edge := by
    apply edgeTieIndex_injective
    cases hc₁ : e₁.copy <;> cases hc₂ : e₂.copy <;> simp only [allCritKeyU, hc₁, hc₂] at hedge <;>
      exact hedge
  have heq_copy : e₁.copy = e₂.copy := by
    cases hc₁ : e₁.copy <;> cases hc₂ : e₂.copy <;>
      simp only [allCritKeyU, hc₁, hc₂] at htier htie <;>
      first | rfl | omega | (congr 1; apply Fin.ext; omega)
  exact ExtEdgeAllCrit.ext heq_edge heq_copy

private lemma allCritKeyW_injective (I : MaxCGSMTIInstance U W E) :
    Function.Injective (allCritKeyW I) := by
  intro e₁ e₂ h
  have htier : (allCritKeyW I e₁).tier = (allCritKeyW I e₂).tier := congrArg LexKey.tier h
  have htie : (allCritKeyW I e₁).tieCopy = (allCritKeyW I e₂).tieCopy := congrArg LexKey.tieCopy h
  have hedge : (allCritKeyW I e₁).tieEdge = (allCritKeyW I e₂).tieEdge := congrArg LexKey.tieEdge h
  have heq_edge : e₁.edge = e₂.edge := by
    apply edgeTieIndex_injective
    cases hc₁ : e₁.copy <;> cases hc₂ : e₂.copy <;> simp only [allCritKeyW, hc₁, hc₂] at hedge <;>
      exact hedge
  have heq_copy : e₁.copy = e₂.copy := by
    cases hc₁ : e₁.copy <;> cases hc₂ : e₂.copy <;>
      simp only [allCritKeyW, hc₁, hc₂] at htier htie <;>
      first | rfl | omega | (congr 1; apply Fin.ext; omega)
  exact ExtEdgeAllCrit.ext heq_edge heq_copy

/-- The extended strict-preference bipartite multigraph instance $I'$ for Section 3.1
($E_c = E$). -/
noncomputable def allCritExtendedInstance (I : MaxCGSMTIInstance U W E) :
    StrictMultigraphInstance U W (ExtEdgeAllCrit I) where
  graph := ⟨fun e' ↦ I.graph.left e'.edge, fun e' ↦ I.graph.right e'.edge⟩
  betterU e₁ e₂ := (allCritKeyU I e₁).better (allCritKeyU I e₂)
  betterW e₁ e₂ := (allCritKeyW I e₁).better (allCritKeyW I e₂)
  betterU_irrefl _ := LexKey.better_irrefl _
  betterU_trans h₁ h₂ := LexKey.better_trans h₁ h₂
  betterU_total _ hne := LexKey.better_total fun h ↦ hne (allCritKeyU_injective I h)
  betterW_irrefl _ := LexKey.better_irrefl _
  betterW_trans h₁ h₂ := LexKey.better_trans h₁ h₂
  betterW_total _ hne := LexKey.better_total fun h ↦ hne (allCritKeyW_injective I h)

/-- The preimage stable matching $M'$ in $I'$ obtained by Gale-Shapley. -/
noncomputable def allCritPreimageMatching (I : MaxCGSMTIInstance U W E) :
    Finset (ExtEdgeAllCrit I) :=
  (allCritExtendedInstance I).gsMatching

/-- The projected matching $M$ in $I$ output by the Section 3.1 algorithm. -/
noncomputable def allCritApproxMatching (I : MaxCGSMTIInstance U W E) : Finset E := by
  classical
  exact (allCritPreimageMatching I).image ExtEdgeAllCrit.edge

/-- Number of Gale-Shapley rounds executed by the Section 3.1 algorithm. -/
noncomputable def allCritApproxSteps (I : MaxCGSMTIInstance U W E) : ℕ :=
  (allCritExtendedInstance I).gsSteps

/-- The Section 3.1 algorithm terminates in at most $(s + t + 4) |E|$ rounds. -/
theorem allCritApproxSteps_le (I : MaxCGSMTIInstance U W E) :
    allCritApproxSteps I ≤ (numCritU I + numCritW I + 4) * Fintype.card E :=
  ((allCritExtendedInstance I).gsSteps_le_card).trans (card_extEdgeAllCrit_le I)

private lemma proj_isMatching_and_card (I : MaxCGSMTIInstance U W E)
    {M' : Finset (ExtEdgeAllCrit I)}
    (hM' : (allCritExtendedInstance I).graph.IsMatching M') :
    I.graph.IsMatching (by classical exact M'.image ExtEdgeAllCrit.edge) ∧
      ((by classical exact M'.image ExtEdgeAllCrit.edge : Finset E)).card = M'.card := by
  classical
  have hinj : Set.InjOn ExtEdgeAllCrit.edge (M' : Set (ExtEdgeAllCrit I)) := by
    intro e₁ h₁ e₂ h₂ heq
    exact hM'.left_inj h₁ h₂ (congrArg I.graph.left heq)
  refine ⟨BipartiteMultigraph.isMatching_iff.mpr ⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro e₁ h₁ e₂ h₂ heq
    obtain ⟨e₁', he₁'M', rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨e₂', he₂'M', rfl⟩ := Finset.mem_image.mp h₂
    exact congrArg ExtEdgeAllCrit.edge (hM'.left_inj he₁'M' he₂'M' heq)
  · intro e₁ h₁ e₂ h₂ heq
    obtain ⟨e₁', he₁'M', rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨e₂', he₂'M', rfl⟩ := Finset.mem_image.mp h₂
    exact congrArg ExtEdgeAllCrit.edge (hM'.right_inj he₁'M' he₂'M' heq)

/-- The output `allCritApproxMatching I` is a valid matching in $I$. -/
theorem allCritApproxMatching_isMatching (I : MaxCGSMTIInstance U W E) :
    I.graph.IsMatching (allCritApproxMatching I) :=
  (proj_isMatching_and_card I (allCritExtendedInstance I).gsMatching_isMatching).1

/-! ### 3. Key Order Lemmas for `allCritExtendedInstance` -/

/-- Characterization of `betterU` on `allCritExtendedInstance` in terms of `allCritKeyU`. -/
theorem allCritExtendedInstance_betterU_iff (I : MaxCGSMTIInstance U W E)
    (e₁ e₂ : ExtEdgeAllCrit I) :
    (allCritExtendedInstance I).betterU e₁ e₂ ↔ (allCritKeyU I e₁).better (allCritKeyU I e₂) :=
  Iff.rfl

/-- Explicit `(tier, score, tieCopy)` triple of `allCritKeyU` on each copy kind. -/
theorem allCritKeyU_spec (I : MaxCGSMTIInstance U W E) (e' : ExtEdgeAllCrit I) :
    ((allCritKeyU I e').tier, (allCritKeyU I e').score, (allCritKeyU I e').tieCopy) =
      match e'.copy with
      | .x i => (i.val, I.prefU e'.edge, 0)
      | .a => (numCritW I, I.prefU e'.edge, 2)
      | .b0 => (numCritW I, I.prefU e'.edge - I.gammaU e'.edge, 1)
      | .b1 => (numCritW I, I.prefU e'.edge - I.deltaU e'.edge, 0)
      | .c => (numCritW I + 1, I.prefU e'.edge, 0)
      | .z j => (numCritW I + 2 + (numCritU I - 1 - j.val), I.prefU e'.edge, 0) := by
  cases hc : e'.copy <;> simp [allCritKeyU, hc]

/-- Exact characterization of `b0(e) ≻_u a(f)` in Section 3.1. -/
theorem allCrit_b0_betterU_a_iff (I : MaxCGSMTIInstance U W E) (e f : E) :
    (allCritExtendedInstance I).betterU
      (⟨e, .b0, trivial⟩ : ExtEdgeAllCrit I) (⟨f, .a, trivial⟩ : ExtEdgeAllCrit I) ↔
      I.prefU f + I.gammaU e ≤ I.prefU e := by
  change (allCritKeyU I ⟨e, .b0, trivial⟩).better (allCritKeyU I ⟨f, .a, trivial⟩) ↔ _
  simp only [allCritKeyU, LexKey.better, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro (hlt | ⟨heq, _⟩) <;> linarith
  · intro hle
    rcases lt_or_eq_of_le (show I.prefU f ≤ I.prefU e - I.gammaU e by linarith) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, Or.inl (by omega)⟩

/-- Exact characterization of `b1(e) ≻_u a(f)` in Section 3.1. -/
theorem allCrit_b1_betterU_a_iff (I : MaxCGSMTIInstance U W E) (e f : E) :
    (allCritExtendedInstance I).betterU
      (⟨e, .b1, trivial⟩ : ExtEdgeAllCrit I) (⟨f, .a, trivial⟩ : ExtEdgeAllCrit I) ↔
      I.prefU f + I.deltaU e ≤ I.prefU e := by
  change (allCritKeyU I ⟨e, .b1, trivial⟩).better (allCritKeyU I ⟨f, .a, trivial⟩) ↔ _
  simp only [allCritKeyU, LexKey.better, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro (hlt | ⟨heq, _⟩) <;> linarith
  · intro hle
    rcases lt_or_eq_of_le (show I.prefU f ≤ I.prefU e - I.deltaU e by linarith) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, Or.inl (by omega)⟩

/-- Exact characterization of `b1(e) ≻_w c(g)` in Section 3.1. -/
theorem allCrit_b1_betterW_c_iff (I : MaxCGSMTIInstance U W E) (e g : E) :
    (allCritExtendedInstance I).betterW
      (⟨e, .b1, trivial⟩ : ExtEdgeAllCrit I) (⟨g, .c, trivial⟩ : ExtEdgeAllCrit I) ↔
      I.prefW g + I.gammaW e ≤ I.prefW e := by
  change (allCritKeyW I ⟨e, .b1, trivial⟩).better (allCritKeyW I ⟨g, .c, trivial⟩) ↔ _
  simp only [allCritKeyW, LexKey.better, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro (hlt | ⟨heq, _⟩) <;> linarith
  · intro hle
    rcases lt_or_eq_of_le (show I.prefW g ≤ I.prefW e - I.gammaW e by linarith) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, Or.inl (by omega)⟩

/-- Exact characterization of `b0(e) ≻_w c(g)` in Section 3.1. -/
theorem allCrit_b0_betterW_c_iff (I : MaxCGSMTIInstance U W E) (e g : E) :
    (allCritExtendedInstance I).betterW
      (⟨e, .b0, trivial⟩ : ExtEdgeAllCrit I) (⟨g, .c, trivial⟩ : ExtEdgeAllCrit I) ↔
      I.prefW g + I.deltaW e ≤ I.prefW e := by
  change (allCritKeyW I ⟨e, .b0, trivial⟩).better (allCritKeyW I ⟨g, .c, trivial⟩) ↔ _
  simp only [allCritKeyW, LexKey.better, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro (hlt | ⟨heq, _⟩) <;> linarith
  · intro hle
    rcases lt_or_eq_of_le (show I.prefW g ≤ I.prefW e - I.deltaW e by linarith) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, Or.inl (by omega)⟩

private lemma allCrit_betterU_of_nonX_b0 (I : MaxCGSMTIInstance U W E)
    {e : E} {f' : ExtEdgeAllCrit I} (hnotx : ∀ i, f'.copy ≠ .x i)
    (hpref : I.prefU f'.edge + I.gammaU e ≤ I.prefU e) :
    (allCritExtendedInstance I).betterU ⟨e, .b0, trivial⟩ f' := by
  change (allCritKeyU I ⟨e, .b0, trivial⟩).better (allCritKeyU I f')
  cases hc : f'.copy with
  | x i => exact absurd hc (hnotx i)
  | a => exact LexKey.better_of_score_ge_of_tieCopy_lt (by simp [allCritKeyU, hc])
          (by simp only [allCritKeyU, hc]; linarith) (by simp [allCritKeyU, hc])
  | b0 => exact LexKey.better_of_score_gt (by simp [allCritKeyU, hc])
           (by simp only [allCritKeyU, hc]; linarith [I.gammaU_pos f'.edge])
  | b1 => exact LexKey.better_of_score_gt (by simp [allCritKeyU, hc])
           (by simp only [allCritKeyU, hc]; linarith [I.deltaU_pos f'.edge])
  | c => exact LexKey.better_of_tier_lt (by simp [allCritKeyU, hc])
  | z j => exact LexKey.better_of_tier_lt (by simp [allCritKeyU, hc]; omega)

private lemma allCrit_betterU_of_nonX_b1 (I : MaxCGSMTIInstance U W E)
    {e : E} {f' : ExtEdgeAllCrit I} (hnotx : ∀ i, f'.copy ≠ .x i)
    (hpref : I.prefU f'.edge + I.deltaU e ≤ I.prefU e) :
    (allCritExtendedInstance I).betterU ⟨e, .b1, trivial⟩ f' := by
  change (allCritKeyU I ⟨e, .b1, trivial⟩).better (allCritKeyU I f')
  cases hc : f'.copy with
  | x i => exact absurd hc (hnotx i)
  | a => exact LexKey.better_of_score_ge_of_tieCopy_lt (by simp [allCritKeyU, hc])
          (by simp only [allCritKeyU, hc]; linarith) (by simp [allCritKeyU, hc])
  | b0 => exact LexKey.better_of_score_gt (by simp [allCritKeyU, hc])
           (by simp only [allCritKeyU, hc]; linarith [I.gammaU_pos f'.edge])
  | b1 => exact LexKey.better_of_score_gt (by simp [allCritKeyU, hc])
           (by simp only [allCritKeyU, hc]; linarith [I.deltaU_pos f'.edge])
  | c => exact LexKey.better_of_tier_lt (by simp [allCritKeyU, hc])
  | z j => exact LexKey.better_of_tier_lt (by simp [allCritKeyU, hc]; omega)

private lemma allCrit_betterW_of_nonZ_b1 (I : MaxCGSMTIInstance U W E)
    {e : E} {g' : ExtEdgeAllCrit I} (hnotz : ∀ j, g'.copy ≠ .z j)
    (hpref : I.prefW g'.edge + I.gammaW e ≤ I.prefW e) :
    (allCritExtendedInstance I).betterW ⟨e, .b1, trivial⟩ g' := by
  change (allCritKeyW I ⟨e, .b1, trivial⟩).better (allCritKeyW I g')
  cases hc : g'.copy with
  | z j => exact absurd hc (hnotz j)
  | c => exact LexKey.better_of_score_ge_of_tieCopy_lt (by simp [allCritKeyW, hc])
          (by simp only [allCritKeyW, hc]; linarith) (by simp [allCritKeyW, hc])
  | b1 => exact LexKey.better_of_score_gt (by simp [allCritKeyW, hc])
           (by simp only [allCritKeyW, hc]; linarith [I.gammaW_pos g'.edge])
  | b0 => exact LexKey.better_of_score_gt (by simp [allCritKeyW, hc])
           (by simp only [allCritKeyW, hc]; linarith [I.deltaW_pos g'.edge])
  | a => exact LexKey.better_of_tier_lt (by simp [allCritKeyW, hc])
  | x i => exact LexKey.better_of_tier_lt (by simp [allCritKeyW, hc]; omega)

private lemma allCrit_betterW_of_nonZ_b0 (I : MaxCGSMTIInstance U W E)
    {e : E} {g' : ExtEdgeAllCrit I} (hnotz : ∀ j, g'.copy ≠ .z j)
    (hpref : I.prefW g'.edge + I.deltaW e ≤ I.prefW e) :
    (allCritExtendedInstance I).betterW ⟨e, .b0, trivial⟩ g' := by
  change (allCritKeyW I ⟨e, .b0, trivial⟩).better (allCritKeyW I g')
  cases hc : g'.copy with
  | z j => exact absurd hc (hnotz j)
  | c => exact LexKey.better_of_score_ge_of_tieCopy_lt (by simp [allCritKeyW, hc])
          (by simp only [allCritKeyW, hc]; linarith) (by simp [allCritKeyW, hc])
  | b1 => exact LexKey.better_of_score_gt (by simp [allCritKeyW, hc])
           (by simp only [allCritKeyW, hc]; linarith [I.gammaW_pos g'.edge])
  | b0 => exact LexKey.better_of_score_gt (by simp [allCritKeyW, hc])
           (by simp only [allCritKeyW, hc]; linarith [I.deltaW_pos g'.edge])
  | a => exact LexKey.better_of_tier_lt (by simp [allCritKeyW, hc])
  | x i => exact LexKey.better_of_tier_lt (by simp [allCritKeyW, hc]; omega)

/-! ### 4. Claim 1 (L240–242): Criticality of $M$ when $E_c = E$ -/

/-- **Claim 1 (`main.tex:240-242`)**: When $E_c = E$, the output matching $M$ of the Section 3.1
algorithm is critical (every matching $N$ covers at most as many critical vertices as $M$). -/
theorem allCritApproxMatching_isCritical (I : MaxCGSMTIInstance U W E)
    (hEc : I.critEdge = Set.univ) :
    I.IsCriticalMatching (allCritApproxMatching I) := by
  classical
  have hM'st := (allCritExtendedInstance I).gsMatching_isStrictStable
  have hM'm := (allCritExtendedInstance I).gsMatching_isMatching
  have hM := allCritApproxMatching_isMatching I
  set M' := allCritPreimageMatching I
  set M := allCritApproxMatching I
  refine MaxCGSMTIInstance.isCriticalMatching_iff.mpr ⟨hM, fun N hN ↦ ?_⟩
  rw [I.critCount_eq_coveredCrit_card hN, I.critCount_eq_coveredCrit_card hM]
  -- Helper: from `e ∈ M`, recover its unique copy `e' ∈ M'`.
  have hex_pre : ∀ e ∈ M, ∃ e' ∈ M', e'.edge = e := fun e heM ↦ Finset.mem_image.mp heM
  -- U-side criticality: `(coveredCritU N).ncard ≤ (coveredCritU M).ncard`.
  have hU_le : (I.coveredCritU N).ncard ≤ (I.coveredCritU M).ncard := by
    let NU : Finset E := N.filter fun e ↦ I.graph.left e ∈ I.critU
    let MU : Finset E := M.filter fun e ↦ I.graph.left e ∈ I.critU
    let A : Finset E := (N \ M).filter fun e ↦ I.graph.left e ∈ I.critU
    let B : Finset E := (M \ N).filter fun e ↦ I.graph.left e ∈ I.critU
    have hNU_card : (I.coveredCritU N).ncard = NU.card := by
      have heq : I.coveredCritU N = (NU.image I.graph.left : Set U) := by
        ext u
        simp only [MaxCGSMTIInstance.mem_coveredCritU_iff, hEc, mem_univ, true_and,
          Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter, NU]
        exact ⟨fun ⟨hu, e, heN, hfl⟩ ↦ ⟨e, ⟨heN, hfl ▸ hu⟩, hfl⟩,
          fun ⟨e, ⟨heN, hu⟩, hfl⟩ ↦ ⟨hfl ▸ hu, e, heN, hfl⟩⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro e₁ h₁ e₂ h₂ hleft
      exact hN.left_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hleft
    have hMU_card : (I.coveredCritU M).ncard = MU.card := by
      have heq : I.coveredCritU M = (MU.image I.graph.left : Set U) := by
        ext u
        simp only [MaxCGSMTIInstance.mem_coveredCritU_iff, hEc, mem_univ, true_and,
          Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter, MU]
        exact ⟨fun ⟨hu, e, heM, hfl⟩ ↦ ⟨e, ⟨heM, hfl ▸ hu⟩, hfl⟩,
          fun ⟨e, ⟨heM, hu⟩, hfl⟩ ↦ ⟨hfl ▸ hu, e, heM, hfl⟩⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro e₁ h₁ e₂ h₂ hleft
      exact hM.left_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hleft
    rw [hNU_card, hMU_card]
    have hA_eq : NU \ MU = A := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, NU, MU, A]; tauto
    have hB_eq : MU \ NU = B := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, NU, MU, B]; tauto
    have hNU_split : (NU \ MU).card + (NU ∩ MU).card = NU.card :=
      Finset.card_sdiff_add_card_inter NU MU
    have hMU_split : (MU \ NU).card + (MU ∩ NU).card = MU.card :=
      Finset.card_sdiff_add_card_inter MU NU
    rw [hA_eq] at hNU_split
    rw [hB_eq, Finset.inter_comm] at hMU_split
    suffices hAB : A.card ≤ B.card by omega
    let F : E → Option E := fun e ↦
      if h : e ∈ N \ M ∧ ∃ f ∈ M \ N, I.graph.right f = I.graph.right e then
        some h.2.choose
      else none
    let G : E → Option E := fun f ↦
      if h : f ∈ M \ N ∧ ∃ e ∈ N \ M, I.graph.left e = I.graph.left f then
        some h.2.choose
      else none
    have hF_of : ∀ {e f}, e ∈ N \ M → f ∈ M \ N → I.graph.right f = I.graph.right e →
        F e = some f := by
      intro e f he hf hfr
      have hex : e ∈ N \ M ∧ ∃ f₀ ∈ M \ N, I.graph.right f₀ = I.graph.right e := ⟨he, f, hf, hfr⟩
      dsimp only [F]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg some (hM.right_inj (Finset.mem_sdiff.mp hex.2.choose_spec.1).1
        (Finset.mem_sdiff.mp hf).1 (hex.2.choose_spec.2.trans hfr.symm))
    have hG_of : ∀ {f e}, f ∈ M \ N → e ∈ N \ M → I.graph.left e = I.graph.left f →
        G f = some e := by
      intro f e hf he hel
      have hex : f ∈ M \ N ∧ ∃ e₀ ∈ N \ M, I.graph.left e₀ = I.graph.left f := ⟨hf, e, he, hel⟩
      dsimp only [G]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg some (hN.left_inj (Finset.mem_sdiff.mp hex.2.choose_spec.1).1
        (Finset.mem_sdiff.mp he).1 (hex.2.choose_spec.2.trans hel.symm))
    have hFinj : ∀ {a₁ a₂ b}, F a₁ = some b → F a₂ = some b → a₁ = a₂ := by
      intro a₁ a₂ b h₁ h₂
      dsimp only [F] at h₁ h₂
      split_ifs at h₁ with hc₁
      split_ifs at h₂ with hc₂
      have hb₁ : hc₁.2.choose = b := Option.some.inj h₁
      have hb₂ : hc₂.2.choose = b := Option.some.inj h₂
      have hr₁ := hc₁.2.choose_spec.2
      have hr₂ := hc₂.2.choose_spec.2
      rw [hb₁] at hr₁; rw [hb₂] at hr₂
      exact hN.right_inj (Finset.mem_sdiff.mp hc₁.1).1 (Finset.mem_sdiff.mp hc₂.1).1
        (hr₁.symm.trans hr₂)
    have hGinj : ∀ {b₁ b₂ a}, G b₁ = some a → G b₂ = some a → b₁ = b₂ := by
      intro b₁ b₂ a h₁ h₂
      dsimp only [G] at h₁ h₂
      split_ifs at h₁ with hc₁
      split_ifs at h₂ with hc₂
      have ha₁ : hc₁.2.choose = a := Option.some.inj h₁
      have ha₂ : hc₂.2.choose = a := Option.some.inj h₂
      have hl₁ := hc₁.2.choose_spec.2
      have hl₂ := hc₂.2.choose_spec.2
      rw [ha₁] at hl₁; rw [ha₂] at hl₂
      exact hM.left_inj (Finset.mem_sdiff.mp hc₁.1).1 (Finset.mem_sdiff.mp hc₂.1).1
        (hl₁.symm.trans hl₂)
    have hGmem : ∀ {b a}, G b = some a → (b ∈ B ↔ a ∈ A) := by
      intro b a hG
      dsimp only [G] at hG
      split_ifs at hG with hc
      have ha : hc.2.choose = a := Option.some.inj hG
      have hspec := hc.2.choose_spec
      rw [ha] at hspec
      simp only [A, B, Finset.mem_filter, hc.1, hspec.1, hspec.2, true_and]
    have huncov_of_root : ∀ {a}, a ∈ A → (∀ b ∈ B, G b ≠ some a) →
        ¬ I.graph.CoversU M (I.graph.left a) := by
      intro a haA haroot hcov
      have haSdiff : a ∈ N \ M := (Finset.mem_filter.mp haA).1
      have haCrit : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp haA).2
      obtain ⟨f, hfM, hfl⟩ := BipartiteMultigraph.coversU_iff.mp hcov
      have hfNotN : f ∉ N := fun hfN ↦
        (Finset.mem_sdiff.mp haSdiff).2
          (hN.left_inj (Finset.mem_sdiff.mp haSdiff).1 hfN hfl.symm ▸ hfM)
      have hfB : f ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩, hfl.symm ▸ haCrit⟩
      exact haroot f hfB (hG_of (Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩) haSdiff hfl.symm)
    by_cases hroot : ∃ a₀ ∈ A, ∀ b ∈ B, G b ≠ some a₀
    · obtain ⟨a₀, ha₀A, ha₀root⟩ := hroot
      have ha₀crit : I.graph.left a₀ ∈ I.critU := (Finset.mem_filter.mp ha₀A).2
      have ha₀_uncov := huncov_of_root ha₀A ha₀root
      have hB_lt_s : B.card < numCritU I := by
        have hsub : insert (I.graph.left a₀) (B.image I.graph.left) ⊆
            Finset.univ.filter (fun u : U ↦ u ∈ I.critU) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀crit⟩
          · obtain ⟨f, hfB, rfl⟩ := Finset.mem_image.mp hu'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfB).2⟩
        have hnotmem : I.graph.left a₀ ∉ B.image I.graph.left := by
          intro hm
          obtain ⟨f, hfB, hfl⟩ := Finset.mem_image.mp hm
          exact ha₀_uncov (BipartiteMultigraph.coversU_iff.mpr
            ⟨f, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hfB).1).1, hfl⟩)
        have hcard_img : (B.image I.graph.left).card = B.card := by
          refine Finset.card_image_of_injOn fun f₁ h₁ f₂ h₂ hleft ↦ ?_
          exact hM.left_inj (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1 hleft
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem, hcard_img] at hle
        exact Nat.lt_of_succ_le hle
      let P : ℕ → E → Prop := fun k b ↦
        ∃ b' ∈ M', b'.edge = b ∧ ∃ j : Fin (numCritU I), b'.copy = .z j ∧ j.val ≤ k
      refine card_le_of_alternating_chain F G hFinj hGinj hGmem P ?_ ?_
      · intro a haA haroot
        have haSdiff : a ∈ N \ M := (Finset.mem_filter.mp haA).1
        have haCrit : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp haA).2
        have ha_uncov := huncov_of_root haA haroot
        have hs_pos : 0 < numCritU I := by omega
        let z0 : ExtEdgeAllCrit I := ⟨a, .z ⟨0, hs_pos⟩, haCrit⟩
        have hz0_notM' : z0 ∉ M' := fun hm ↦
          (Finset.mem_sdiff.mp haSdiff).2 (Finset.mem_image.mpr ⟨z0, hm, rfl⟩)
        rcases hM'st.dominated hz0_notM' with ⟨f', hf'M', hfl, _⟩ | ⟨g', hg'M', hgr, hbetW⟩
        · exact absurd (BipartiteMultigraph.coversU_iff.mpr
            ⟨f'.edge, Finset.mem_image.mpr ⟨f', hf'M', rfl⟩, hfl⟩) ha_uncov
        · have htier := LexKey.tier_le_of_better hbetW
          cases hc : g'.copy with
          | a | b0 | b1 | c | x _ =>
            simp only [allCritKeyW, hc, z0] at htier
            omega
          | z j =>
            simp only [allCritKeyW, hc, z0] at htier
            have hj0 : j.val = 0 := by omega
            have hgM : g'.edge ∈ M := Finset.mem_image.mpr ⟨g', hg'M', rfl⟩
            have hgNotN : g'.edge ∉ N := fun hgN ↦
              (Finset.mem_sdiff.mp haSdiff).2
                (hN.right_inj (Finset.mem_sdiff.mp haSdiff).1 hgN hgr.symm ▸ hgM)
            have hgCrit : I.graph.left g'.edge ∈ I.critU := by
              have hv := g'.valid; rw [hc] at hv; exact hv
            have hgB : g'.edge ∈ B :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgM, hgNotN⟩, hgCrit⟩
            exact ⟨g'.edge, hgB, hF_of haSdiff (Finset.mem_sdiff.mpr ⟨hgM, hgNotN⟩) hgr,
              g', hg'M', rfl, j, hc, hj0.le⟩
      · intro k hk b _ a haA ⟨b', hb'M', hb'e, jb, hjb_copy, hjb_le⟩ hGb
        have haSdiff : a ∈ N \ M := (Finset.mem_filter.mp haA).1
        have haCrit : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp haA).2
        have hleft_eq : I.graph.left a = I.graph.left b := by
          dsimp only [G] at hGb
          split_ifs at hGb with hc
          have ha_eq : hc.2.choose = a := Option.some.inj hGb
          exact ha_eq ▸ hc.2.choose_spec.2
        have hk1_lt : k + 1 < numCritU I := by omega
        let zk : ExtEdgeAllCrit I := ⟨a, .z ⟨k + 1, hk1_lt⟩, haCrit⟩
        have hzk_notM' : zk ∉ M' := fun hm ↦
          (Finset.mem_sdiff.mp haSdiff).2 (Finset.mem_image.mpr ⟨zk, hm, rfl⟩)
        rcases hM'st.dominated hzk_notM' with ⟨f', hf'M', hfl, hbetU⟩ | ⟨g', hg'M', hgr, hbetW⟩
        · have hf'b' : f' = b' := hM'm.left_inj hf'M' hb'M' (hfl.trans (hleft_eq.trans
            (congrArg I.graph.left hb'e.symm)))
          rcases hf'b' with rfl
          have htier := LexKey.tier_le_of_better hbetU
          simp only [allCritKeyU, hjb_copy, zk] at htier
          omega
        · have htier := LexKey.tier_le_of_better hbetW
          cases hc : g'.copy with
          | a | b0 | b1 | c | x _ =>
            simp only [allCritKeyW, hc, zk] at htier
            omega
          | z j =>
            simp only [allCritKeyW, hc, zk] at htier
            have hgM : g'.edge ∈ M := Finset.mem_image.mpr ⟨g', hg'M', rfl⟩
            have hgNotN : g'.edge ∉ N := fun hgN ↦
              (Finset.mem_sdiff.mp haSdiff).2
                (hN.right_inj (Finset.mem_sdiff.mp haSdiff).1 hgN hgr.symm ▸ hgM)
            have hgCrit : I.graph.left g'.edge ∈ I.critU := by
              have hv := g'.valid; rw [hc] at hv; exact hv
            have hgB : g'.edge ∈ B :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgM, hgNotN⟩, hgCrit⟩
            exact ⟨g'.edge, hgB, hF_of haSdiff (Finset.mem_sdiff.mpr ⟨hgM, hgNotN⟩) hgr,
              g', hg'M', rfl, j, hc, htier⟩
    · push Not at hroot
      have hcard_att : A.attach.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn
          (fun x : {a // a ∈ A} ↦ (hroot x.1 x.2).choose)
          (fun x _ ↦ (hroot x.1 x.2).choose_spec.1)
          (fun x₁ _ x₂ _ heq ↦ ?_)
        have h₁ : G (hroot x₁.1 x₁.2).choose = some x₁.1 := (hroot x₁.1 x₁.2).choose_spec.2
        have h₂ : G (hroot x₂.1 x₂.2).choose = some x₂.1 := (hroot x₂.1 x₂.2).choose_spec.2
        dsimp only at heq
        rw [heq] at h₁
        exact Subtype.ext (Option.some.inj (h₁.symm.trans h₂))
      simpa only [Finset.card_attach] using hcard_att
  -- W-side criticality: `(coveredCritW N).ncard ≤ (coveredCritW M).ncard` (symmetric via `x i`).
  have hW_le : (I.coveredCritW N).ncard ≤ (I.coveredCritW M).ncard := by
    let NW : Finset E := N.filter fun e ↦ I.graph.right e ∈ I.critW
    let MW : Finset E := M.filter fun e ↦ I.graph.right e ∈ I.critW
    let A : Finset E := (N \ M).filter fun e ↦ I.graph.right e ∈ I.critW
    let B : Finset E := (M \ N).filter fun e ↦ I.graph.right e ∈ I.critW
    have hNW_card : (I.coveredCritW N).ncard = NW.card := by
      have heq : I.coveredCritW N = (NW.image I.graph.right : Set W) := by
        ext w
        simp only [MaxCGSMTIInstance.mem_coveredCritW_iff, hEc, mem_univ, true_and,
          Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter, NW]
        exact ⟨fun ⟨hw, e, heN, hfr⟩ ↦ ⟨e, ⟨heN, hfr ▸ hw⟩, hfr⟩,
          fun ⟨e, ⟨heN, hw⟩, hfr⟩ ↦ ⟨hfr ▸ hw, e, heN, hfr⟩⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro e₁ h₁ e₂ h₂ hright
      exact hN.right_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hright
    have hMW_card : (I.coveredCritW M).ncard = MW.card := by
      have heq : I.coveredCritW M = (MW.image I.graph.right : Set W) := by
        ext w
        simp only [MaxCGSMTIInstance.mem_coveredCritW_iff, hEc, mem_univ, true_and,
          Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter, MW]
        exact ⟨fun ⟨hw, e, heM, hfr⟩ ↦ ⟨e, ⟨heM, hfr ▸ hw⟩, hfr⟩,
          fun ⟨e, ⟨heM, hw⟩, hfr⟩ ↦ ⟨hfr ▸ hw, e, heM, hfr⟩⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro e₁ h₁ e₂ h₂ hright
      exact hM.right_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hright
    rw [hNW_card, hMW_card]
    have hA_eq : NW \ MW = A := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, NW, MW, A]; tauto
    have hB_eq : MW \ NW = B := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, NW, MW, B]; tauto
    have hNW_split : (NW \ MW).card + (NW ∩ MW).card = NW.card :=
      Finset.card_sdiff_add_card_inter NW MW
    have hMW_split : (MW \ NW).card + (MW ∩ NW).card = MW.card :=
      Finset.card_sdiff_add_card_inter MW NW
    rw [hA_eq] at hNW_split
    rw [hB_eq, Finset.inter_comm] at hMW_split
    suffices hAB : A.card ≤ B.card by omega
    let F : E → Option E := fun e ↦
      if h : e ∈ N \ M ∧ ∃ f ∈ M \ N, I.graph.left f = I.graph.left e then
        some h.2.choose
      else none
    let G : E → Option E := fun f ↦
      if h : f ∈ M \ N ∧ ∃ e ∈ N \ M, I.graph.right e = I.graph.right f then
        some h.2.choose
      else none
    have hF_of : ∀ {e f}, e ∈ N \ M → f ∈ M \ N → I.graph.left f = I.graph.left e →
        F e = some f := by
      intro e f he hf hfl
      have hex : e ∈ N \ M ∧ ∃ f₀ ∈ M \ N, I.graph.left f₀ = I.graph.left e := ⟨he, f, hf, hfl⟩
      dsimp only [F]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg some (hM.left_inj (Finset.mem_sdiff.mp hex.2.choose_spec.1).1
        (Finset.mem_sdiff.mp hf).1 (hex.2.choose_spec.2.trans hfl.symm))
    have hG_of : ∀ {f e}, f ∈ M \ N → e ∈ N \ M → I.graph.right e = I.graph.right f →
        G f = some e := by
      intro f e hf he her
      have hex : f ∈ M \ N ∧ ∃ e₀ ∈ N \ M, I.graph.right e₀ = I.graph.right f := ⟨hf, e, he, her⟩
      dsimp only [G]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg some (hN.right_inj (Finset.mem_sdiff.mp hex.2.choose_spec.1).1
        (Finset.mem_sdiff.mp he).1 (hex.2.choose_spec.2.trans her.symm))
    have hFinj : ∀ {a₁ a₂ b}, F a₁ = some b → F a₂ = some b → a₁ = a₂ := by
      intro a₁ a₂ b h₁ h₂
      dsimp only [F] at h₁ h₂
      split_ifs at h₁ with hc₁
      split_ifs at h₂ with hc₂
      have hb₁ : hc₁.2.choose = b := Option.some.inj h₁
      have hb₂ : hc₂.2.choose = b := Option.some.inj h₂
      have hl₁ := hc₁.2.choose_spec.2
      have hl₂ := hc₂.2.choose_spec.2
      rw [hb₁] at hl₁; rw [hb₂] at hl₂
      exact hN.left_inj (Finset.mem_sdiff.mp hc₁.1).1 (Finset.mem_sdiff.mp hc₂.1).1
        (hl₁.symm.trans hl₂)
    have hGinj : ∀ {b₁ b₂ a}, G b₁ = some a → G b₂ = some a → b₁ = b₂ := by
      intro b₁ b₂ a h₁ h₂
      dsimp only [G] at h₁ h₂
      split_ifs at h₁ with hc₁
      split_ifs at h₂ with hc₂
      have ha₁ : hc₁.2.choose = a := Option.some.inj h₁
      have ha₂ : hc₂.2.choose = a := Option.some.inj h₂
      have hr₁ := hc₁.2.choose_spec.2
      have hr₂ := hc₂.2.choose_spec.2
      rw [ha₁] at hr₁; rw [ha₂] at hr₂
      exact hM.right_inj (Finset.mem_sdiff.mp hc₁.1).1 (Finset.mem_sdiff.mp hc₂.1).1
        (hr₁.symm.trans hr₂)
    have hGmem : ∀ {b a}, G b = some a → (b ∈ B ↔ a ∈ A) := by
      intro b a hG
      dsimp only [G] at hG
      split_ifs at hG with hc
      have ha : hc.2.choose = a := Option.some.inj hG
      have hspec := hc.2.choose_spec
      rw [ha] at hspec
      simp only [A, B, Finset.mem_filter, hc.1, hspec.1, hspec.2, true_and]
    have huncov_of_root : ∀ {a}, a ∈ A → (∀ b ∈ B, G b ≠ some a) →
        ¬ I.graph.CoversW M (I.graph.right a) := by
      intro a haA haroot hcov
      have haSdiff : a ∈ N \ M := (Finset.mem_filter.mp haA).1
      have haCrit : I.graph.right a ∈ I.critW := (Finset.mem_filter.mp haA).2
      obtain ⟨f, hfM, hfr⟩ := BipartiteMultigraph.coversW_iff.mp hcov
      have hfNotN : f ∉ N := fun hfN ↦
        (Finset.mem_sdiff.mp haSdiff).2
          (hN.right_inj (Finset.mem_sdiff.mp haSdiff).1 hfN hfr.symm ▸ hfM)
      have hfB : f ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩, hfr.symm ▸ haCrit⟩
      exact haroot f hfB (hG_of (Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩) haSdiff hfr.symm)
    by_cases hroot : ∃ a₀ ∈ A, ∀ b ∈ B, G b ≠ some a₀
    · obtain ⟨a₀, ha₀A, ha₀root⟩ := hroot
      have ha₀crit : I.graph.right a₀ ∈ I.critW := (Finset.mem_filter.mp ha₀A).2
      have ha₀_uncov := huncov_of_root ha₀A ha₀root
      have hB_lt_t : B.card < numCritW I := by
        have hsub : insert (I.graph.right a₀) (B.image I.graph.right) ⊆
            Finset.univ.filter (fun w : W ↦ w ∈ I.critW) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀crit⟩
          · obtain ⟨f, hfB, rfl⟩ := Finset.mem_image.mp hw'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfB).2⟩
        have hnotmem : I.graph.right a₀ ∉ B.image I.graph.right := by
          intro hm
          obtain ⟨f, hfB, hfr⟩ := Finset.mem_image.mp hm
          exact ha₀_uncov (BipartiteMultigraph.coversW_iff.mpr
            ⟨f, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hfB).1).1, hfr⟩)
        have hcard_img : (B.image I.graph.right).card = B.card := by
          refine Finset.card_image_of_injOn fun f₁ h₁ f₂ h₂ hright ↦ ?_
          exact hM.right_inj (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1 hright
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem, hcard_img] at hle
        exact Nat.lt_of_succ_le hle
      let P : ℕ → E → Prop := fun k b ↦
        ∃ b' ∈ M', b'.edge = b ∧ ∃ i : Fin (numCritW I), b'.copy = .x i ∧ i.val ≤ k
      refine card_le_of_alternating_chain F G hFinj hGinj hGmem P ?_ ?_
      · intro a haA haroot
        have haSdiff : a ∈ N \ M := (Finset.mem_filter.mp haA).1
        have haCrit : I.graph.right a ∈ I.critW := (Finset.mem_filter.mp haA).2
        have ha_uncov := huncov_of_root haA haroot
        have ht_pos : 0 < numCritW I := by omega
        let x0 : ExtEdgeAllCrit I := ⟨a, .x ⟨0, ht_pos⟩, haCrit⟩
        have hx0_notM' : x0 ∉ M' := fun hm ↦
          (Finset.mem_sdiff.mp haSdiff).2 (Finset.mem_image.mpr ⟨x0, hm, rfl⟩)
        rcases hM'st.dominated hx0_notM' with ⟨f', hf'M', hfl, hbetU⟩ | ⟨g', hg'M', hgr, _⟩
        · have htier := LexKey.tier_le_of_better hbetU
          cases hc : f'.copy with
          | a | b0 | b1 | c | z _ =>
            simp only [allCritKeyU, hc, x0] at htier
            omega
          | x i =>
            simp only [allCritKeyU, hc, x0] at htier
            have hi0 : i.val = 0 := by omega
            have hfM : f'.edge ∈ M := Finset.mem_image.mpr ⟨f', hf'M', rfl⟩
            have hfNotN : f'.edge ∉ N := fun hfN ↦
              (Finset.mem_sdiff.mp haSdiff).2
                (hN.left_inj (Finset.mem_sdiff.mp haSdiff).1 hfN hfl.symm ▸ hfM)
            have hfCrit : I.graph.right f'.edge ∈ I.critW := by
              have hv := f'.valid; rw [hc] at hv; exact hv
            have hfB : f'.edge ∈ B :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩, hfCrit⟩
            exact ⟨f'.edge, hfB, hF_of haSdiff (Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩) hfl,
              f', hf'M', rfl, i, hc, hi0.le⟩
        · exact absurd (BipartiteMultigraph.coversW_iff.mpr
            ⟨g'.edge, Finset.mem_image.mpr ⟨g', hg'M', rfl⟩, hgr⟩) ha_uncov
      · intro k hk b _ a haA ⟨b', hb'M', hb'e, ib, hib_copy, hib_le⟩ hGb
        have haSdiff : a ∈ N \ M := (Finset.mem_filter.mp haA).1
        have haCrit : I.graph.right a ∈ I.critW := (Finset.mem_filter.mp haA).2
        have hright_eq : I.graph.right a = I.graph.right b := by
          dsimp only [G] at hGb
          split_ifs at hGb with hc
          have ha_eq : hc.2.choose = a := Option.some.inj hGb
          exact ha_eq ▸ hc.2.choose_spec.2
        have hk1_lt : k + 1 < numCritW I := by omega
        let xk : ExtEdgeAllCrit I := ⟨a, .x ⟨k + 1, hk1_lt⟩, haCrit⟩
        have hxk_notM' : xk ∉ M' := fun hm ↦
          (Finset.mem_sdiff.mp haSdiff).2 (Finset.mem_image.mpr ⟨xk, hm, rfl⟩)
        rcases hM'st.dominated hxk_notM' with ⟨f', hf'M', hfl, hbetU⟩ | ⟨g', hg'M', hgr, hbetW⟩
        · have htier := LexKey.tier_le_of_better hbetU
          cases hc : f'.copy with
          | a | b0 | b1 | c | z _ =>
            simp only [allCritKeyU, hc, xk] at htier
            omega
          | x i =>
            simp only [allCritKeyU, hc, xk] at htier
            have hfM : f'.edge ∈ M := Finset.mem_image.mpr ⟨f', hf'M', rfl⟩
            have hfNotN : f'.edge ∉ N := fun hfN ↦
              (Finset.mem_sdiff.mp haSdiff).2
                (hN.left_inj (Finset.mem_sdiff.mp haSdiff).1 hfN hfl.symm ▸ hfM)
            have hfCrit : I.graph.right f'.edge ∈ I.critW := by
              have hv := f'.valid; rw [hc] at hv; exact hv
            have hfB : f'.edge ∈ B :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩, hfCrit⟩
            exact ⟨f'.edge, hfB, hF_of haSdiff (Finset.mem_sdiff.mpr ⟨hfM, hfNotN⟩) hfl,
              f', hf'M', rfl, i, hc, htier⟩
        · have hg'b' : g' = b' := hM'm.right_inj hg'M' hb'M' (hgr.trans (hright_eq.trans
            (congrArg I.graph.right hb'e.symm)))
          rcases hg'b' with rfl
          have htier := LexKey.tier_le_of_better hbetW
          simp only [allCritKeyW, hib_copy, xk] at htier
          omega
    · push Not at hroot
      have hcard_att : A.attach.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn
          (fun x : {a // a ∈ A} ↦ (hroot x.1 x.2).choose)
          (fun x _ ↦ (hroot x.1 x.2).choose_spec.1)
          (fun x₁ _ x₂ _ heq ↦ ?_)
        have h₁ : G (hroot x₁.1 x₁.2).choose = some x₁.1 := (hroot x₁.1 x₁.2).choose_spec.2
        have h₂ : G (hroot x₂.1 x₂.2).choose = some x₂.1 := (hroot x₂.1 x₂.2).choose_spec.2
        dsimp only at heq
        rw [heq] at h₁
        exact Subtype.ext (Option.some.inj (h₁.symm.trans h₂))
      simpa only [Finset.card_attach] using hcard_att
  omega

/-! ### 5. Claim 2 (L253–256): $c\gamma$-Stability of $M$ when $E_c = E$ -/

/-- **Claim 2 (`main.tex:253-256`)**: When $E_c = E$, the output matching $M$ of the Section 3.1
algorithm is $c\gamma$-stable. -/
theorem allCritApproxMatching_isCGStable (I : MaxCGSMTIInstance U W E)
    (hEc : I.critEdge = Set.univ) :
    I.IsCGStable (allCritApproxMatching I) := by
  classical
  have hcrit := allCritApproxMatching_isCritical I hEc
  have hM := allCritApproxMatching_isMatching I
  have hM'st := (allCritExtendedInstance I).gsMatching_isStrictStable
  have hM'm := (allCritExtendedInstance I).gsMatching_isMatching
  set M' := allCritPreimageMatching I
  set M := allCritApproxMatching I
  refine MaxCGSMTIInstance.isCGStable_iff.mpr ⟨hcrit, fun e hb ↦ ?_⟩
  have hblk := MaxCGSMTIInstance.blocks_iff.mp (hb.blocks hM)
  have heNotM : e ∉ M := hblk.1
  have hswapCrit : I.IsCriticalMatching (I.graph.swapMatch M e) :=
    (MaxCGSMTIInstance.cgBlocks_iff.mp hb).1
  have hswap_eq : I.critCount (I.graph.swapMatch M e) = I.critCount M :=
    le_antisymm ((MaxCGSMTIInstance.isCriticalMatching_iff.mp hcrit).2 _
        (MaxCGSMTIInstance.isCriticalMatching_iff.mp hswapCrit).1)
      ((MaxCGSMTIInstance.isCriticalMatching_iff.mp hswapCrit).2 _ hM)
  have hNotMemM' : ∀ c : ExtEdgeAllCrit I, c.edge = e → c ∉ M' := fun c hce hcM' ↦
    heNotM (Finset.mem_image.mpr ⟨c, hcM', hce⟩)
  -- Case 1: `left e` is unmatched in `M`.
  by_cases hcovU : I.graph.CoversU M (I.graph.left e)
  · -- Case 2: `left e` is matched, `right e` is unmatched in `M`.
    by_cases hcovW : I.graph.CoversW M (I.graph.right e)
    · -- Both endpoints are matched in `M`: `f ∈ M` at `left e`, `g ∈ M` at `right e`.
      obtain ⟨f, hfM, hfl⟩ := BipartiteMultigraph.coversU_iff.mp hcovU
      obtain ⟨g, hgM, hgr⟩ := BipartiteMultigraph.coversW_iff.mp hcovW
      obtain ⟨f', hf'M', hf'e⟩ := Finset.mem_image.mp hfM
      obtain ⟨g', hg'M', hg'e⟩ := Finset.mem_image.mp hgM
      have hvalU : I.matchValU M (I.graph.left e) = I.prefU f := by
        rw [← hfl, I.matchValU_eq_of_mem hM hfM]
      have hvalW : I.matchValW M (I.graph.right e) = I.prefW g := by
        rw [← hgr, I.matchValW_eq_of_mem hM hgM]
      have hineq := (MaxCGSMTIInstance.cgBlocks_iff.mp hb).2
      rw [hvalU, hvalW] at hineq
      by_cases hfg : f = g
      · -- Subcase 2a: parallel edge `f = g` between `left e` and `right e`.
        subst hfg
        have hg'f' : g' = f' := hM'm.left_inj hg'M' hf'M'
          (congrArg I.graph.left (hg'e.trans hf'e.symm))
        rcases hg'f'.symm with rfl
        have hgtU : I.prefU f < I.prefU e := by
          rcases hineq with ⟨hU, _⟩ | ⟨hU, _⟩ <;> linarith [I.gammaU_pos e, I.deltaU_pos e]
        have hgtW : I.prefW f < I.prefW e := by
          rcases hineq with ⟨_, hW⟩ | ⟨_, hW⟩ <;> linarith [I.gammaW_pos e, I.deltaW_pos e]
        -- Block `M'` using `x i(e)`, `z j(e)`, `b0(e)`, or `b1(e)` matching `f'.copy`.
        cases hc : f'.copy with
        | x i =>
          have hval : (AllCritCopy.x i : AllCritCopy (numCritU I) (numCritW I)).valid I e := by
            have hv := f'.valid
            rw [hc, hf'e] at hv
            simpa only [AllCritCopy.valid, hgr] using hv
          let cand : ExtEdgeAllCrit I := ⟨e, .x i, hval⟩
          rcases hM'st.dominated (hNotMemM' cand rfl) with
            ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
          · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
              (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
            subst hh'f'
            have hle := LexKey.score_ge_of_better hbetU (by simp [allCritKeyU, hc, cand])
            simp only [allCritKeyU, hc, cand, hf'e] at hle
            linarith
          · have hh'f' : h' = f' := hM'm.right_inj hh'M' hf'M'
              (hhr.trans (hgr.symm.trans (congrArg I.graph.right hf'e.symm)))
            subst hh'f'
            have hle := LexKey.score_ge_of_better hbetW (by simp [allCritKeyW, hc, cand])
            simp only [allCritKeyW, hc, cand, hf'e] at hle
            linarith
        | z j =>
          have hval : (AllCritCopy.z j : AllCritCopy (numCritU I) (numCritW I)).valid I e := by
            have hv := f'.valid
            rw [hc, hf'e] at hv
            simpa only [AllCritCopy.valid, hfl] using hv
          let cand : ExtEdgeAllCrit I := ⟨e, .z j, hval⟩
          rcases hM'st.dominated (hNotMemM' cand rfl) with
            ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
          · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
              (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
            subst hh'f'
            have hle := LexKey.score_ge_of_better hbetU (by simp [allCritKeyU, hc, cand])
            simp only [allCritKeyU, hc, cand, hf'e] at hle
            linarith
          · have hh'f' : h' = f' := hM'm.right_inj hh'M' hf'M'
              (hhr.trans (hgr.symm.trans (congrArg I.graph.right hf'e.symm)))
            subst hh'f'
            have hle := LexKey.score_ge_of_better hbetW (by simp [allCritKeyW, hc, cand])
            simp only [allCritKeyW, hc, cand, hf'e] at hle
            linarith
        | a | b0 | b1 | c =>
          have hnotx : ∀ i, f'.copy ≠ .x i := by rw [hc]; intro i; simp
          have hnotz : ∀ j, f'.copy ≠ .z j := by rw [hc]; intro j; simp
          rcases hineq with ⟨hU, hW⟩ | ⟨hU, hW⟩
          · let cand : ExtEdgeAllCrit I := ⟨e, .b0, trivial⟩
            rcases hM'st.dominated (hNotMemM' cand rfl) with
              ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
            · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
                (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
              subst hh'f'
              exact (allCritExtendedInstance I).betterU_asymm hbetU
                (allCrit_betterU_of_nonX_b0 I hnotx (by rw [hf'e]; linarith))
            · have hh'f' : h' = f' := hM'm.right_inj hh'M' hf'M'
                (hhr.trans (hgr.symm.trans (congrArg I.graph.right hf'e.symm)))
              subst hh'f'
              exact (allCritExtendedInstance I).betterW_asymm hbetW
                (allCrit_betterW_of_nonZ_b0 I hnotz (by rw [hf'e]; linarith))
          · let cand : ExtEdgeAllCrit I := ⟨e, .b1, trivial⟩
            rcases hM'st.dominated (hNotMemM' cand rfl) with
              ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
            · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
                (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
              subst hh'f'
              exact (allCritExtendedInstance I).betterU_asymm hbetU
                (allCrit_betterU_of_nonX_b1 I hnotx (by rw [hf'e]; linarith))
            · have hh'f' : h' = f' := hM'm.right_inj hh'M' hf'M'
                (hhr.trans (hgr.symm.trans (congrArg I.graph.right hf'e.symm)))
              subst hh'f'
              exact (allCritExtendedInstance I).betterW_asymm hbetW
                (allCrit_betterW_of_nonZ_b1 I hnotz (by rw [hf'e]; linarith))
      · -- Subcase 2b: `f ≠ g`. Criticality forces `right f ∉ critW` and `left g ∉ critU`.
        have hcw := I.critCount_swapMatch_of_both_matched_ne hM hfM hfl hgM hgr hfg
        rw [hswap_eq] at hcw
        have hcw_eq : I.critWeight f + I.critWeight g = I.critWeight e := by omega
        have he_mem : e ∈ I.critEdge := hEc ▸ Set.mem_univ e
        have hf_mem : f ∈ I.critEdge := hEc ▸ Set.mem_univ f
        have hg_mem : g ∈ I.critEdge := hEc ▸ Set.mem_univ g
        rw [I.critWeight_of_mem_critEdge hf_mem, I.critWeight_of_mem_critEdge hg_mem,
          I.critWeight_of_mem_critEdge he_mem, hfl, hgr] at hcw_eq
        have hnotW' : I.graph.right f ∉ I.critW := by
          by_contra hmem; simp [hmem] at hcw_eq; split_ifs at hcw_eq <;> omega
        have hnotU' : I.graph.left g ∉ I.critU := by
          by_contra hmem; simp [hmem] at hcw_eq; split_ifs at hcw_eq <;> omega
        have hnotx : ∀ i, f'.copy ≠ .x i := fun i hxi ↦ by
          have hv := f'.valid; rw [hxi, hf'e] at hv; exact hnotW' hv
        have hnotz : ∀ j, g'.copy ≠ .z j := fun j hzj ↦ by
          have hv := g'.valid; rw [hzj, hg'e] at hv; exact hnotU' hv
        rcases hineq with ⟨hU, hW⟩ | ⟨hU, hW⟩
        · let cand : ExtEdgeAllCrit I := ⟨e, .b0, trivial⟩
          rcases hM'st.dominated (hNotMemM' cand rfl) with
            ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
          · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
              (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
            subst hh'f'
            exact (allCritExtendedInstance I).betterU_asymm hbetU
              (allCrit_betterU_of_nonX_b0 I hnotx (by rw [hf'e]; linarith))
          · have hh'g' : h' = g' := hM'm.right_inj hh'M' hg'M'
              (hhr.trans (hgr.symm.trans (congrArg I.graph.right hg'e.symm)))
            subst hh'g'
            exact (allCritExtendedInstance I).betterW_asymm hbetW
              (allCrit_betterW_of_nonZ_b0 I hnotz (by rw [hg'e]; linarith))
        · let cand : ExtEdgeAllCrit I := ⟨e, .b1, trivial⟩
          rcases hM'st.dominated (hNotMemM' cand rfl) with
            ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
          · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
              (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
            subst hh'f'
            exact (allCritExtendedInstance I).betterU_asymm hbetU
              (allCrit_betterU_of_nonX_b1 I hnotx (by rw [hf'e]; linarith))
          · have hh'g' : h' = g' := hM'm.right_inj hh'M' hg'M'
              (hhr.trans (hgr.symm.trans (congrArg I.graph.right hg'e.symm)))
            subst hh'g'
            exact (allCritExtendedInstance I).betterW_asymm hbetW
              (allCrit_betterW_of_nonZ_b1 I hnotz (by rw [hg'e]; linarith))
    · -- `left e` matched by `f ∈ M`, `right e` unmatched in `M`.
      obtain ⟨f, hfM, hfl⟩ := BipartiteMultigraph.coversU_iff.mp hcovU
      obtain ⟨f', hf'M', hf'e⟩ := Finset.mem_image.mp hfM
      have hcw := I.critCount_swapMatch_of_right_unmatched hM hcovW hfM hfl
      rw [hswap_eq] at hcw
      have hcw_eq : I.critWeight f = I.critWeight e := by omega
      have he_mem : e ∈ I.critEdge := hEc ▸ Set.mem_univ e
      have hf_mem : f ∈ I.critEdge := hEc ▸ Set.mem_univ f
      rw [I.critWeight_of_mem_critEdge hf_mem, I.critWeight_of_mem_critEdge he_mem, hfl] at hcw_eq
      have hcritW_iff : I.graph.right f ∈ I.critW ↔ I.graph.right e ∈ I.critW := by
        split_ifs at hcw_eq <;> simp_all
      have hgtU : I.prefU f < I.prefU e := by
        have hvalU : I.matchValU M (I.graph.left e) = I.prefU f := by
          rw [← hfl, I.matchValU_eq_of_mem hM hfM]
        rw [hvalU] at hblk
        exact hblk.2.1
      by_cases hwe : I.graph.right e ∈ I.critW
      · have ht_pos : 0 < numCritW I := Finset.card_pos.mpr
          ⟨I.graph.right e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe⟩⟩
        let cand : ExtEdgeAllCrit I := ⟨e, .x ⟨0, ht_pos⟩, hwe⟩
        rcases hM'st.dominated (hNotMemM' cand rfl) with
          ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, _⟩
        · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
            (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
          rcases hh'f'.symm with rfl
          have htier := LexKey.tier_le_of_better hbetU
          cases hc : f'.copy with
          | a | b0 | b1 | c | z _ =>
            simp only [allCritKeyU, hc, cand] at htier; omega
          | x i =>
            simp only [allCritKeyU, hc, cand] at htier
            have hi0 : i.val = 0 := by omega
            have hle := LexKey.score_ge_of_better hbetU (by simp [allCritKeyU, hc, cand, hi0])
            simp only [allCritKeyU, hc, cand, hf'e] at hle
            linarith
        · exact hcovW (BipartiteMultigraph.coversW_iff.mpr
            ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhr⟩)
      · have hnotwf : I.graph.right f ∉ I.critW := fun hm ↦ hwe (hcritW_iff.mp hm)
        let cand : ExtEdgeAllCrit I := ⟨e, .a, trivial⟩
        rcases hM'st.dominated (hNotMemM' cand rfl) with
          ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, _⟩
        · have hh'f' : h' = f' := hM'm.left_inj hh'M' hf'M'
            (hhl.trans (hfl.symm.trans (congrArg I.graph.left hf'e.symm)))
          rcases hh'f'.symm with rfl
          cases hc : f'.copy with
          | x i =>
            have hv := f'.valid; rw [hc, hf'e] at hv; exact hnotwf hv
          | a =>
            have hle := LexKey.score_ge_of_better hbetU (by simp [allCritKeyU, hc, cand])
            simp only [allCritKeyU, hc, cand, hf'e] at hle
            linarith
          | b0 =>
            have hle := LexKey.score_ge_of_better hbetU (by simp [allCritKeyU, hc, cand])
            simp only [allCritKeyU, hc, cand, hf'e] at hle
            linarith [I.gammaU_pos f]
          | b1 =>
            have hle := LexKey.score_ge_of_better hbetU (by simp [allCritKeyU, hc, cand])
            simp only [allCritKeyU, hc, cand, hf'e] at hle
            linarith [I.deltaU_pos f]
          | c | z _ =>
            have htier := LexKey.tier_le_of_better hbetU
            simp only [allCritKeyU, hc, cand] at htier; omega
        · exact hcovW (BipartiteMultigraph.coversW_iff.mpr
            ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhr⟩)
  · -- `left e` is unmatched in `M`: `right e` must be matched by some `g ∈ M` (by maximality).
    have hcovW : I.graph.CoversW M (I.graph.right e) := by
      rcases hM'st.maximal (hNotMemM' ⟨e, .a, trivial⟩ rfl) with hL | hR
      · obtain ⟨h', hh'M', hhl⟩ := BipartiteMultigraph.coversU_iff.mp hL
        exact absurd (BipartiteMultigraph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhl⟩) hcovU
      · obtain ⟨h', hh'M', hhr⟩ := BipartiteMultigraph.coversW_iff.mp hR
        exact BipartiteMultigraph.coversW_iff.mpr
          ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhr⟩
    obtain ⟨g, hgM, hgr⟩ := BipartiteMultigraph.coversW_iff.mp hcovW
    obtain ⟨g', hg'M', hg'e⟩ := Finset.mem_image.mp hgM
    have hcw := I.critCount_swapMatch_of_left_unmatched hM hcovU hgM hgr
    rw [hswap_eq] at hcw
    have hcw_eq : I.critWeight g = I.critWeight e := by omega
    have he_mem : e ∈ I.critEdge := hEc ▸ Set.mem_univ e
    have hg_mem : g ∈ I.critEdge := hEc ▸ Set.mem_univ g
    rw [I.critWeight_of_mem_critEdge hg_mem, I.critWeight_of_mem_critEdge he_mem, hgr] at hcw_eq
    have hcritU_iff : I.graph.left g ∈ I.critU ↔ I.graph.left e ∈ I.critU := by
      split_ifs at hcw_eq <;> simp_all
    have hgtW : I.prefW g < I.prefW e := by
      have hvalW : I.matchValW M (I.graph.right e) = I.prefW g := by
        rw [← hgr, I.matchValW_eq_of_mem hM hgM]
      rw [hvalW] at hblk
      exact hblk.2.2
    by_cases hue : I.graph.left e ∈ I.critU
    · have hs_pos : 0 < numCritU I := Finset.card_pos.mpr
        ⟨I.graph.left e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩⟩
      let cand : ExtEdgeAllCrit I := ⟨e, .z ⟨0, hs_pos⟩, hue⟩
      rcases hM'st.dominated (hNotMemM' cand rfl) with
        ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, hbetW⟩
      · exact hcovU (BipartiteMultigraph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhl⟩)
      · have hh'g' : h' = g' := hM'm.right_inj hh'M' hg'M'
          (hhr.trans (hgr.symm.trans (congrArg I.graph.right hg'e.symm)))
        rcases hh'g'.symm with rfl
        have htier := LexKey.tier_le_of_better hbetW
        cases hc : g'.copy with
        | a | b0 | b1 | c | x _ =>
          simp only [allCritKeyW, hc, cand] at htier; omega
        | z j =>
          simp only [allCritKeyW, hc, cand] at htier
          have hj0 : j.val = 0 := by omega
          have hle := LexKey.score_ge_of_better hbetW (by simp [allCritKeyW, hc, cand, hj0])
          simp only [allCritKeyW, hc, cand, hg'e] at hle
          linarith
    · have hnotug : I.graph.left g ∉ I.critU := fun hm ↦ hue (hcritU_iff.mp hm)
      let cand : ExtEdgeAllCrit I := ⟨e, .c, trivial⟩
      rcases hM'st.dominated (hNotMemM' cand rfl) with
        ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, hbetW⟩
      · exact hcovU (BipartiteMultigraph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhl⟩)
      · have hh'g' : h' = g' := hM'm.right_inj hh'M' hg'M'
          (hhr.trans (hgr.symm.trans (congrArg I.graph.right hg'e.symm)))
        rcases hh'g'.symm with rfl
        cases hc : g'.copy with
        | z j =>
          have hv := g'.valid; rw [hc, hg'e] at hv; exact hnotug hv
        | c =>
          have hle := LexKey.score_ge_of_better hbetW (by simp [allCritKeyW, hc, cand])
          simp only [allCritKeyW, hc, cand, hg'e] at hle
          linarith
        | b1 =>
          have hle := LexKey.score_ge_of_better hbetW (by simp [allCritKeyW, hc, cand])
          simp only [allCritKeyW, hc, cand, hg'e] at hle
          linarith [I.gammaW_pos g]
        | b0 =>
          have hle := LexKey.score_ge_of_better hbetW (by simp [allCritKeyW, hc, cand])
          simp only [allCritKeyW, hc, cand, hg'e] at hle
          linarith [I.deltaW_pos g]
        | a | x _ =>
          have htier := LexKey.tier_le_of_better hbetW
          simp only [allCritKeyW, hc, cand] at htier; omega

/-! ### 6. Claim 3 (L268–270) and Theorem 1 (L233–235) -/

/-- **Claim 3 (`main.tex:268-270`)**: When $E_c = E$, for any $c\gamma$-stable matching $N$,
$2 |N| \le 3 |M|$ (equivalently $|N| \le \frac{3}{2} |M|$). -/
theorem two_mul_card_le_three_mul_allCritApproxMatching (I : MaxCGSMTIInstance U W E)
    (hEc : I.critEdge = Set.univ) {N : Finset E} (hNst : I.IsCGStable N) :
    2 * N.card ≤ 3 * (allCritApproxMatching I).card := by
  classical
  have hMcrit := allCritApproxMatching_isCritical I hEc
  have hM := allCritApproxMatching_isMatching I
  have hNcrit := (MaxCGSMTIInstance.isCGStable_iff.mp hNst).1
  have hN := (MaxCGSMTIInstance.isCriticalMatching_iff.mp hNcrit).1
  have hM'st := (allCritExtendedInstance I).gsMatching_isStrictStable
  have hM'm := (allCritExtendedInstance I).gsMatching_isMatching
  set M' := allCritPreimageMatching I
  set M := allCritApproxMatching I
  refine two_mul_card_le_three_mul_of_no_three_edge_component hM hN ?_ ?_
  · -- Maximality of `M`: every `h ∈ N \ M` shares an endpoint with `M`.
    intro h _ hhNotM
    have hnot : (⟨h, .a, trivial⟩ : ExtEdgeAllCrit I) ∉ M' := fun hm ↦
      hhNotM (Finset.mem_image.mpr ⟨⟨h, .a, trivial⟩, hm, rfl⟩)
    rcases hM'st.maximal hnot with hL | hR
    · obtain ⟨e', he'M', hhl⟩ := BipartiteMultigraph.coversU_iff.mp hL
      exact Or.inl (BipartiteMultigraph.coversU_iff.mpr
        ⟨e'.edge, Finset.mem_image.mpr ⟨e', he'M', rfl⟩, hhl⟩)
    · obtain ⟨e', he'M', hhr⟩ := BipartiteMultigraph.coversW_iff.mp hR
      exact Or.inr (BipartiteMultigraph.coversW_iff.mpr
        ⟨e'.edge, Finset.mem_image.mpr ⟨e', he'M', rfl⟩, hhr⟩)
  · -- No 3-edge component `f - e - g` with `e ∈ M \ N`, `f, g ∈ N \ M`, `right f` and `left g`
    -- uncovered by `M`.
    intro e heM heNotN f hfN hfNotM hfl hfnc g hgN hgNotM hgr hgnc
    have hfg : f ≠ g := fun heq ↦
      hfnc (BipartiteMultigraph.coversW_iff.mpr ⟨e, heM, hgr.symm.trans (congrArg I.graph.right
        heq.symm)⟩)
    -- Step 1: Replacing `{e}` by `{f, g}` in `M` gives a valid matching `M₁`, so
    -- `critWeight f + critWeight g ≤ critWeight e`.
    let M₁ : Finset E := insert f (insert g (M.erase e))
    have hM₁_match : I.graph.IsMatching M₁ := by
      rw [BipartiteMultigraph.isMatching_iff]
      have hneq_lr : I.graph.left f ≠ I.graph.left g := fun heq ↦ hfg (hN.left_inj hfN hgN heq)
      have hneq_rl : I.graph.right f ≠ I.graph.right g := fun heq ↦ hfg (hN.right_inj hfN hgN heq)
      constructor
      · intro x hx y hy hxy
        simp only [M₁, Finset.mem_insert, Finset.mem_erase] at hx hy
        rcases hx with rfl | rfl | ⟨hxne, hxM⟩ <;> rcases hy with rfl | rfl | ⟨hyne, hyM⟩
        · rfl
        · exact absurd hxy hneq_lr
        · exact absurd (hM.left_inj hyM heM (hxy.symm.trans hfl)) hyne
        · exact absurd hxy.symm hneq_lr
        · rfl
        · exact absurd (BipartiteMultigraph.coversU_iff.mpr ⟨y, hyM, hxy.symm⟩) hgnc
        · exact absurd (hM.left_inj hxM heM (hxy.trans hfl)) hxne
        · exact absurd (BipartiteMultigraph.coversU_iff.mpr ⟨x, hxM, hxy⟩) hgnc
        · exact hM.left_inj hxM hyM hxy
      · intro x hx y hy hxy
        simp only [M₁, Finset.mem_insert, Finset.mem_erase] at hx hy
        rcases hx with rfl | rfl | ⟨hxne, hxM⟩ <;> rcases hy with rfl | rfl | ⟨hyne, hyM⟩
        · rfl
        · exact absurd hxy hneq_rl
        · exact absurd (BipartiteMultigraph.coversW_iff.mpr ⟨y, hyM, hxy.symm⟩) hfnc
        · exact absurd hxy.symm hneq_rl
        · rfl
        · exact absurd (hM.right_inj hyM heM (hxy.symm.trans hgr)) hyne
        · exact absurd (BipartiteMultigraph.coversW_iff.mpr ⟨x, hxM, hxy⟩) hfnc
        · exact absurd (hM.right_inj hxM heM (hxy.trans hgr)) hxne
        · exact hM.right_inj hxM hyM hxy
    have hM₁_crit_le : I.critCount M₁ ≤ I.critCount M :=
      (MaxCGSMTIInstance.isCriticalMatching_iff.mp hMcrit).2 M₁ hM₁_match
    have hfNotEr : f ∉ insert g (M.erase e) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hfg, fun _ hfM' ↦ hfNotM hfM'⟩
    have hgNotEr : g ∉ M.erase e := fun hm ↦ hgNotM (Finset.mem_erase.mp hm).2
    have hM₁_sum : I.critCount M₁ + I.critWeight e =
        I.critCount M + I.critWeight f + I.critWeight g := by
      rw [I.critCount_eq_sum, I.critCount_eq_sum]
      simp only [M₁]
      rw [Finset.sum_insert hfNotEr, Finset.sum_insert hgNotEr]
      have hsum := Finset.sum_erase_add M I.critWeight heM
      omega
    -- Step 2: `swapMatch N e` replaces `{f, g}` by `{e}` in `N`, so
    -- `critWeight e ≤ critWeight f + critWeight g`; hence equality and `swapMatch N e` is critical!
    have hNswap_match : I.graph.IsMatching (I.graph.swapMatch N e) := hN.swapMatch e
    have hNswap_le : I.critCount (I.graph.swapMatch N e) ≤ I.critCount N :=
      (MaxCGSMTIInstance.isCriticalMatching_iff.mp hNcrit).2 _ hNswap_match
    have hNswap_sum := I.critCount_swapMatch_of_both_matched_ne hN hfN hfl hgN hgr hfg
    have hcw_eq : I.critWeight e = I.critWeight f + I.critWeight g := by omega
    have hNswap_crit : I.IsCriticalMatching (I.graph.swapMatch N e) := by
      refine MaxCGSMTIInstance.isCriticalMatching_iff.mpr ⟨hNswap_match, fun K hK ↦ ?_⟩
      have hKle := (MaxCGSMTIInstance.isCriticalMatching_iff.mp hNcrit).2 K hK
      omega
    -- Step 3: Deduce `e' ∈ M'` must be `b0(e)` or `b1(e)` from `a(f)` and `c(g)` not blocking `M'`.
    obtain ⟨e', he'M', he'e⟩ := Finset.mem_image.mp heM
    have haf_notM' : (⟨f, .a, trivial⟩ : ExtEdgeAllCrit I) ∉ M' := fun hm ↦
      hfNotM (Finset.mem_image.mpr ⟨⟨f, .a, trivial⟩, hm, rfl⟩)
    have hcg_notM' : (⟨g, .c, trivial⟩ : ExtEdgeAllCrit I) ∉ M' := fun hm ↦
      hgNotM (Finset.mem_image.mpr ⟨⟨g, .c, trivial⟩, hm, rfl⟩)
    have he'_betU_af : (allCritExtendedInstance I).betterU e' ⟨f, .a, trivial⟩ := by
      rcases hM'st.dominated haf_notM' with ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, _⟩
      · have hh'e' : h' = e' := hM'm.left_inj hh'M' he'M'
          (hhl.trans (hfl.trans (congrArg I.graph.left he'e.symm)))
        exact hh'e' ▸ hbetU
      · exact absurd (BipartiteMultigraph.coversW_iff.mpr
          ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhr⟩) hfnc
    have he'_betW_cg : (allCritExtendedInstance I).betterW e' ⟨g, .c, trivial⟩ := by
      rcases hM'st.dominated hcg_notM' with ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, hbetW⟩
      · exact absurd (BipartiteMultigraph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image.mpr ⟨h', hh'M', rfl⟩, hhl⟩) hgnc
      · have hh'e' : h' = e' := hM'm.right_inj hh'M' he'M'
          (hhr.trans (hgr.trans (congrArg I.graph.right he'e.symm)))
        exact hh'e' ▸ hbetW
    have htierU := LexKey.tier_le_of_better he'_betU_af
    have htierW := LexKey.tier_le_of_better he'_betW_cg
    have hvalU_N : I.matchValU N (I.graph.left e) = I.prefU f := by
      rw [← hfl, I.matchValU_eq_of_mem hN hfN]
    have hvalW_N : I.matchValW N (I.graph.right e) = I.prefW g := by
      rw [← hgr, I.matchValW_eq_of_mem hN hgN]
    cases hc : e'.copy with
    | a =>
      simp only [allCritKeyW, hc] at htierW; omega
    | c =>
      simp only [allCritKeyU, hc] at htierU; omega
    | x i =>
      simp only [allCritKeyW, hc] at htierW; omega
    | z j =>
      simp only [allCritKeyU, hc] at htierU; omega
    | b0 =>
      have hU : I.prefU f + I.gammaU e ≤ I.prefU e := by
        have h := (allCrit_b0_betterU_a_iff I e f).mp
        have he'_eq : e' = ⟨e, .b0, trivial⟩ := ExtEdgeAllCrit.ext he'e hc
        exact h (he'_eq ▸ he'_betU_af)
      have hW : I.prefW g + I.deltaW e ≤ I.prefW e := by
        have h := (allCrit_b0_betterW_c_iff I e g).mp
        have he'_eq : e' = ⟨e, .b0, trivial⟩ := ExtEdgeAllCrit.ext he'e hc
        exact h (he'_eq ▸ he'_betW_cg)
      exact (MaxCGSMTIInstance.isCGStable_iff.mp hNst).2 e
        (MaxCGSMTIInstance.cgBlocks_iff.mpr ⟨hNswap_crit, Or.inl ⟨by linarith, by linarith⟩⟩)
    | b1 =>
      have hU : I.prefU f + I.deltaU e ≤ I.prefU e := by
        have h := (allCrit_b1_betterU_a_iff I e f).mp
        have he'_eq : e' = ⟨e, .b1, trivial⟩ := ExtEdgeAllCrit.ext he'e hc
        exact h (he'_eq ▸ he'_betU_af)
      have hW : I.prefW g + I.gammaW e ≤ I.prefW e := by
        have h := (allCrit_b1_betterW_c_iff I e g).mp
        have he'_eq : e' = ⟨e, .b1, trivial⟩ := ExtEdgeAllCrit.ext he'e hc
        exact h (he'_eq ▸ he'_betW_cg)
      exact (MaxCGSMTIInstance.isCGStable_iff.mp hNst).2 e
        (MaxCGSMTIInstance.cgBlocks_iff.mpr ⟨hNswap_crit, Or.inr ⟨by linarith, by linarith⟩⟩)

/-- Corollary for Claim 3 as literally worded in `main.tex:268-270` (for any $c\gamma$-min stable
matching $N$, $|N| \le \frac{3}{2} |M|$). -/
theorem two_mul_card_le_three_mul_allCritApproxMatching_of_cgMinStable
    (I : MaxCGSMTIInstance U W E) (hEc : I.critEdge = Set.univ)
    {N : Finset E} (hN : I.IsCGMinStable N) :
    2 * N.card ≤ 3 * (allCritApproxMatching I).card :=
  two_mul_card_le_three_mul_allCritApproxMatching I hEc hN.isCGStable

/-- **Theorem 1 (`main.tex:233-235`)**: When $E_c = E$, `allCritApproxMatching I` computes a
critical $c\gamma$-stable matching $M$ in at most $(s + t + 4) |E|$ Gale-Shapley rounds such that
every $c\gamma$-stable matching $N$ satisfies $|N| \le \frac{3}{2} |M|$ (in both integer form
`2 * N.card ≤ 3 * M.card` and real form `(N.card : ℝ) ≤ (3 / 2 : ℝ) * M.card`). -/
theorem theorem_allCritical_three_halves_approx (I : MaxCGSMTIInstance U W E)
    (hEc : I.critEdge = Set.univ) :
    I.IsCriticalMatching (allCritApproxMatching I) ∧
      I.IsCGStable (allCritApproxMatching I) ∧
      (∀ N : Finset E, I.IsCGStable N →
        2 * N.card ≤ 3 * (allCritApproxMatching I).card ∧
          (N.card : ℝ) ≤ (3 / 2 : ℝ) * ((allCritApproxMatching I).card : ℝ)) ∧
      allCritApproxSteps I ≤ (numCritU I + numCritW I + 4) * Fintype.card E := by
  refine ⟨allCritApproxMatching_isCritical I hEc, allCritApproxMatching_isCGStable I hEc,
    fun N hN ↦ ?_, allCritApproxSteps_le I⟩
  have h23 := two_mul_card_le_three_mul_allCritApproxMatching I hEc hN
  refine ⟨h23, ?_⟩
  have hreal : (2 : ℝ) * (N.card : ℝ) ≤ (3 : ℝ) * ((allCritApproxMatching I).card : ℝ) := by
    exact_mod_cast h23
  linarith

end AllCriticalModel

end Papers.arxiv_2304_02558

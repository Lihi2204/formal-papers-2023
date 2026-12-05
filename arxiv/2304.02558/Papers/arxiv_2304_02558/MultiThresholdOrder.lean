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

public import Papers.arxiv_2304_02558.MultiThresholdDefs
public import Papers.arxiv_2304_02558.AllCritical
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Extended Copy Order and Blocking Lemmas for $k$-Threshold Stability (`arXiv:2304.02558`, Remark 1)

This module constructs the $6k + s + t + 8$ semantic parallel edge copies (`MultiCopy k s t`),
strict total preference orders (`multiBetterU`, `multiBetterW`) with exact $U \leftrightarrow W$
duality, criticality-chain dominance lemmas, blocking-copy existence lemmas, and the
$\frac{3}{2}$-approximation blocking extraction lemma powering Remark 1 (`main.tex:391-394`).

## Main definitions

* `Papers.arxiv_2304_02558.MultiCopy`: the $6k + s + t + 8$ copy labels for $k$-threshold
  edge duplication.
* `Papers.arxiv_2304_02558.ExtEdgeMulti`: valid parallel edge copies `(edge, copy)` in $I'$.
* `Papers.arxiv_2304_02558.multiKeyU`, `multiKeyW`, `multiBetterU`, `multiBetterW`:
  strict lexicographic preference keys and orders on `ExtEdgeMulti`.
* `Papers.arxiv_2304_02558.bestMultiEdgeU`, `bestMultiEdgeW`: best valid $U$- and $W$-side
  copies of an edge.

## Main results

* `Papers.arxiv_2304_02558.ExtEdgeMulti.card_le`: $|E'| \le (6k + s + t + 8) |E|$.
* `Papers.arxiv_2304_02558.exists_multiCopy_blocking_parallel`,
  `exists_multiCopy_blocking_pair`: existence of a strictly dominating copy of a $k$-threshold
  blocking edge.
* `Papers.arxiv_2304_02558.multi_three_halves_blocking`: $\frac{3}{2}$-approximation blocking
  extraction for arbitrary $k$-threshold instances.

## References

* Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems*,
  `arXiv:2304.02558`, Remark 1 (`main.tex:391-394`).
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-! ### 1. General $k$-Threshold Copy Type and Extended Edges (`main.tex:393`) -/

/-- Semantic parallel copy labels for the $k$-threshold extended instance $I'$ with parameters
`(k, s, t)` (`arXiv:2304.02558`, Remark 1, `main.tex:393`). Total copy count is
`6 * k + s + t + 8`. -/
inductive MultiCopy (k s t : ℕ) where
  | a
  | b (r : Fin k)
  | c
  | y (r : Fin k)
  | xTop
  | xHi (r : Fin k)
  | xChain (i : Fin (t + 1))
  | xMid (r : Fin k)
  | xBot
  | zBot
  | zMid (r : Fin k)
  | zChain (j : Fin (s + 1))
  | zHi (r : Fin k)
  | zTop
  deriving DecidableEq

namespace MultiCopy

/-- Exact $U \leftrightarrow W$ duality involution on `MultiCopy k s t`. -/
@[expose]
def swap {k s t : ℕ} : MultiCopy k s t → MultiCopy k t s
  | .a => .c
  | .b r => .b r.rev
  | .c => .a
  | .y r => .y r.rev
  | .xTop => .zBot
  | .xHi r => .zMid r.rev
  | .xChain i => .zChain i
  | .xMid r => .zHi r.rev
  | .xBot => .zTop
  | .zBot => .xTop
  | .zMid r => .xHi r.rev
  | .zChain j => .xChain j
  | .zHi r => .xMid r.rev
  | .zTop => .xBot

/-- `MultiCopy.swap` is an involution. -/
@[simp]
theorem swap_swap {k s t : ℕ} (cp : MultiCopy k s t) : cp.swap.swap = cp := by
  cases cp <;> simp [swap, Fin.rev_rev]

/-- Injectivity of `MultiCopy.swap`. -/
theorem swap_injective {k s t : ℕ} :
    Function.Injective (MultiCopy.swap (k := k) (s := s) (t := t)) :=
  Function.LeftInverse.injective swap_swap

/-- Equivalence identifying `MultiCopy k s t` with a finite sum of `Fin` types. -/
def equivSum (k s t : ℕ) :
    MultiCopy k s t ≃ (Fin 6 ⊕ (Fin 6 × Fin k)) ⊕ (Fin (t + 1) ⊕ Fin (s + 1)) where
  toFun
    | .a => Sum.inl (Sum.inl 0)
    | .c => Sum.inl (Sum.inl 1)
    | .xTop => Sum.inl (Sum.inl 2)
    | .xBot => Sum.inl (Sum.inl 3)
    | .zBot => Sum.inl (Sum.inl 4)
    | .zTop => Sum.inl (Sum.inl 5)
    | .b r => Sum.inl (Sum.inr (0, r))
    | .y r => Sum.inl (Sum.inr (1, r))
    | .xHi r => Sum.inl (Sum.inr (2, r))
    | .xMid r => Sum.inl (Sum.inr (3, r))
    | .zMid r => Sum.inl (Sum.inr (4, r))
    | .zHi r => Sum.inl (Sum.inr (5, r))
    | .xChain i => Sum.inr (Sum.inl i)
    | .zChain j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl ⟨0, _⟩) => .a
    | Sum.inl (Sum.inl ⟨1, _⟩) => .c
    | Sum.inl (Sum.inl ⟨2, _⟩) => .xTop
    | Sum.inl (Sum.inl ⟨3, _⟩) => .xBot
    | Sum.inl (Sum.inl ⟨4, _⟩) => .zBot
    | Sum.inl (Sum.inl ⟨5, _⟩) => .zTop
    | Sum.inl (Sum.inr (⟨0, _⟩, r)) => .b r
    | Sum.inl (Sum.inr (⟨1, _⟩, r)) => .y r
    | Sum.inl (Sum.inr (⟨2, _⟩, r)) => .xHi r
    | Sum.inl (Sum.inr (⟨3, _⟩, r)) => .xMid r
    | Sum.inl (Sum.inr (⟨4, _⟩, r)) => .zMid r
    | Sum.inl (Sum.inr (⟨5, _⟩, r)) => .zHi r
    | Sum.inr (Sum.inl i) => .xChain i
    | Sum.inr (Sum.inr j) => .zChain j
  left_inv cp := by cases cp <;> rfl
  right_inv x := by
    rcases x with (⟨m, hm⟩ | ⟨⟨m, hm⟩, r⟩) | (i | j)
    · match m, hm with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    · match m, hm with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    · rfl
    · rfl

instance instFintype (k s t : ℕ) : Fintype (MultiCopy k s t) :=
  Fintype.ofEquiv _ (equivSum k s t).symm

/-- Exact copy count `Fintype.card (MultiCopy k s t) = 6 * k + s + t + 8`. -/
theorem card_eq (k s t : ℕ) : Fintype.card (MultiCopy k s t) = 6 * k + s + t + 8 := by
  rw [Fintype.card_congr (equivSum k s t)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Validity predicate determining which copies of edge `e` exist in the $k$-threshold extended
instance $I'$. -/
@[expose]
def valid {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k) (e : E) {s t : ℕ} :
    MultiCopy k s t → Prop
  | .a | .b _ | .c => True
  | .xTop | .xHi _ | .xChain _ | .xMid _ | .xBot => e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW
  | .zBot | .zMid _ | .zChain _ | .zHi _ | .zTop => e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU
  | .y _ => e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU ∧ I.graph.right e ∈ I.critW

/-- Validity is invariant under `(I, cp) ↦ (I.swap, cp.swap)`. -/
theorem valid_swap_iff {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k) (e : E)
    {s t : ℕ} (cp : MultiCopy k s t) :
    cp.swap.valid I.swap e ↔ cp.valid I e := by
  cases cp with
  | y _ =>
    simp only [swap, valid, BipartiteMultigraph.swap_left, BipartiteMultigraph.swap_right]; tauto
  | a | b _ | c | xTop | xHi _ | xChain _ | xMid _ | xBot | zBot | zMid _ | zChain _ | zHi _
    | zTop => simp [swap, valid]

/-- If `e` is not effectively critical, its valid copies are restricted to `{a, b r, c}`. -/
theorem not_effCrit_copy_cases {U W E : Type*} {k : ℕ} {I : MultiThresholdInstance U W E k}
    {e : E} {s t : ℕ} {cp : MultiCopy k s t} (hval : cp.valid I e) (hne : ¬ I.IsEffCritEdge e) :
    cp = .a ∨ (∃ r : Fin k, cp = .b r) ∨ cp = .c := by
  rw [MultiThresholdInstance.isEffCritEdge_iff] at hne
  cases cp with
  | a => exact Or.inl rfl
  | b r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | c => exact Or.inr (Or.inr rfl)
  | xTop | xHi _ | xChain _ | xMid _ | xBot => exact absurd ⟨hval.1, Or.inr hval.2⟩ hne
  | zBot | zMid _ | zChain _ | zHi _ | zTop => exact absurd ⟨hval.1, Or.inl hval.2⟩ hne
  | y _ => exact absurd ⟨hval.1, Or.inl hval.2.1⟩ hne

end MultiCopy

/-- An edge of the $k$-threshold extended instance $I'$ with parameters `(s, t)`: a valid pair
`(edge, copy)`. -/
@[ext]
structure ExtEdgeMulti {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k) (s t : ℕ) where
  /-- Original edge in `E`. -/
  edge : E
  /-- Copy label in `MultiCopy k s t`. -/
  copy : MultiCopy k s t
  /-- Validity proof for this copy on `edge`. -/
  valid : copy.valid I edge

namespace ExtEdgeMulti

variable {U W E : Type*} {k : ℕ} {I : MultiThresholdInstance U W E k} {s t : ℕ}

instance instDecidableEq [DecidableEq E] : DecidableEq (ExtEdgeMulti I s t) :=
  fun e₁ e₂ ↦
    if h₁ : e₁.edge = e₂.edge then
      if h₂ : e₁.copy = e₂.copy then isTrue (ExtEdgeMulti.ext h₁ h₂)
      else isFalse (fun h ↦ h₂ (congrArg ExtEdgeMulti.copy h))
    else isFalse (fun h ↦ h₁ (congrArg ExtEdgeMulti.edge h))

/-- Equivalence of `ExtEdgeMulti I s t` with a subtype of `E × MultiCopy k s t`. -/
def equivSubtype (I : MultiThresholdInstance U W E k) (s t : ℕ) :
    ExtEdgeMulti I s t ≃ { p : E × MultiCopy k s t // p.2.valid I p.1 } where
  toFun x := ⟨(x.edge, x.copy), x.valid⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintype [Fintype E] : Fintype (ExtEdgeMulti I s t) := by
  classical
  exact Fintype.ofEquiv _ (equivSubtype I s t).symm

/-- Size bound `|E'| ≤ (6 * k + s + t + 8) * |E|`. -/
theorem card_le [Fintype E] (I : MultiThresholdInstance U W E k) (s t : ℕ) :
    Fintype.card (ExtEdgeMulti I s t) ≤ (6 * k + s + t + 8) * Fintype.card E := by
  classical
  rw [Fintype.card_congr (equivSubtype I s t)]
  calc
    Fintype.card { p : E × MultiCopy k s t // p.2.valid I p.1 }
        ≤ Fintype.card (E × MultiCopy k s t) := Fintype.card_subtype_le _
    _ = Fintype.card E * Fintype.card (MultiCopy k s t) := Fintype.card_prod _ _
    _ = (6 * k + s + t + 8) * Fintype.card E := by rw [MultiCopy.card_eq, mul_comm]

/-- Exact $U \leftrightarrow W$ duality map on `ExtEdgeMulti`. -/
@[expose]
def swap (e' : ExtEdgeMulti I s t) : ExtEdgeMulti I.swap t s :=
  ⟨e'.edge, e'.copy.swap, (MultiCopy.valid_swap_iff I e'.edge e'.copy).mpr e'.valid⟩

/-- `ExtEdgeMulti.swap` is an involution. -/
@[simp]
theorem swap_swap (e' : ExtEdgeMulti I s t) : e'.swap.swap = e' :=
  ExtEdgeMulti.ext rfl (MultiCopy.swap_swap e'.copy)

/-- `ExtEdgeMulti.swap` preserves `.edge`. -/
@[simp]
theorem swap_edge (e' : ExtEdgeMulti I s t) : e'.swap.edge = e'.edge := by rfl

/-- `ExtEdgeMulti.swap` applies `MultiCopy.swap` to `.copy`. -/
@[simp]
theorem swap_copy (e' : ExtEdgeMulti I s t) : e'.swap.copy = e'.copy.swap := by rfl

end ExtEdgeMulti

/-! ### 2. $k$-Threshold Strict Preference Order and Duality -/

/-- Major $U$-side tier for `MultiCopy k s t` (smaller is strictly preferred). -/
@[expose]
def multiTierU (k s t : ℕ) : MultiCopy k s t → ℕ
  | .xTop | .xHi _ => 0
  | .xChain i => i.1 + 1
  | .y _ | .zHi _ | .zTop => t + 2
  | .zChain j => t + 3 + (s - j.1)
  | .b _ | .zMid _ | .xMid _ | .a => t + s + 4
  | .zBot => t + s + 5
  | .xBot => t + s + 6
  | .c => t + s + 7

/-- Real $U$-side score for `MultiCopy k s t` (larger is strictly preferred within tier). -/
@[expose]
def multiScoreU {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k) (s t : ℕ) (e : E) :
    MultiCopy k s t → ℝ
  | .b r | .y r | .xHi r | .xMid r | .zMid r | .zHi r => I.prefU e - I.threshU e r
  | .a | .c | .xTop | .xChain _ | .xBot | .zBot | .zChain _ | .zTop => I.prefU e

/-- Within-tier copy tie-break rank on the $U$-side (smaller is strictly preferred at equal
`(tier, score)`). -/
@[expose]
def multiTieCopyU (k s t : ℕ) : MultiCopy k s t → ℕ
  | .xHi r => r.1
  | .xTop => k
  | .y r => 2 * r.1
  | .zHi r => 2 * r.1 + 1
  | .zTop => 2 * k
  | .b r => 3 * r.1
  | .zMid r => 3 * r.1 + 1
  | .xMid r => 3 * r.1 + 2
  | .a => 3 * k
  | .xChain _ | .zChain _ | .zBot | .xBot | .c => 0

/-- Injectivity of `cp ↦ (multiTierU k s t cp, multiTieCopyU k s t cp)`. -/
theorem multiTierTie_injective (k s t : ℕ) {c₁ c₂ : MultiCopy k s t}
    (ht : multiTierU k s t c₁ = multiTierU k s t c₂)
    (hc : multiTieCopyU k s t c₁ = multiTieCopyU k s t c₂) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp only [multiTierU, multiTieCopyU] at ht hc
  all_goals try rfl
  all_goals try (congr 1; ext; omega)
  all_goals omega

/-- Lexicographic $U$-side preference key on `ExtEdgeMulti I s t`. -/
@[expose]
noncomputable def multiKeyU {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) (e' : ExtEdgeMulti I s t) : LexKey where
  tier := multiTierU k s t e'.copy
  score := multiScoreU I s t e'.edge e'.copy
  tieCopy := multiTieCopyU k s t e'.copy
  tieEdge := (Fintype.equivFin E e'.edge).1

/-- Lexicographic $W$-side preference key defined by exact `swap` duality. -/
@[expose]
noncomputable def multiKeyW {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) (e' : ExtEdgeMulti I s t) : LexKey :=
  multiKeyU I.swap t s e'.swap

/-- Strict $U$-side preference relation on `ExtEdgeMulti I s t`. -/
@[expose]
def multiBetterU {U W E : Type*} [Fintype E] {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e₁ e₂ : ExtEdgeMulti I s t) : Prop :=
  (multiKeyU I s t e₁).better (multiKeyU I s t e₂)

/-- Strict $W$-side preference relation on `ExtEdgeMulti I s t`. -/
@[expose]
def multiBetterW {U W E : Type*} [Fintype E] {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e₁ e₂ : ExtEdgeMulti I s t) : Prop :=
  (multiKeyW I s t e₁).better (multiKeyW I s t e₂)

/-- Exact duality between `multiBetterW` and `multiBetterU` under `swap`. -/
theorem multiBetterW_iff_swap {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) (e₁ e₂ : ExtEdgeMulti I s t) :
    multiBetterW I s t e₁ e₂ ↔ multiBetterU I.swap t s e₁.swap e₂.swap := Iff.rfl

/-- Dual direction: `multiBetterU` equals `multiBetterW` on `swap`. -/
theorem multiBetterU_iff_swap {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) (e₁ e₂ : ExtEdgeMulti I s t) :
    multiBetterU I s t e₁ e₂ ↔ multiBetterW I.swap t s e₁.swap e₂.swap := by
  simp only [multiBetterU, multiBetterW, multiKeyW, ExtEdgeMulti.swap_swap]
  rfl

/-- `multiKeyU` is injective on `ExtEdgeMulti I s t`. -/
theorem multiKeyU_injective {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) :
    Function.Injective (multiKeyU I s t) := by
  intro e₁ e₂ h
  have ht : multiTierU k s t e₁.copy = multiTierU k s t e₂.copy := congrArg LexKey.tier h
  have hc : multiTieCopyU k s t e₁.copy = multiTieCopyU k s t e₂.copy := congrArg LexKey.tieCopy h
  have he : (Fintype.equivFin E e₁.edge).1 = (Fintype.equivFin E e₂.edge).1 :=
    congrArg LexKey.tieEdge h
  exact ExtEdgeMulti.ext ((Fintype.equivFin E).injective (Fin.ext he))
    (multiTierTie_injective k s t ht hc)

/-- `multiKeyW` is injective on `ExtEdgeMulti I s t`. -/
theorem multiKeyW_injective {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) :
    Function.Injective (multiKeyW I s t) := fun _ _ h ↦ by
  have hs := multiKeyU_injective I.swap t s h
  exact ExtEdgeMulti.ext (congrArg (fun x : ExtEdgeMulti I.swap t s ↦ x.edge) hs)
    (MultiCopy.swap_injective (congrArg (fun x : ExtEdgeMulti I.swap t s ↦ x.copy) hs))

/-- Irreflexivity of `multiBetterU`. -/
theorem multiBetterU_irrefl {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) (e' : ExtEdgeMulti I s t) :
    ¬ multiBetterU I s t e' e' := LexKey.better_irrefl _

/-- Transitivity of `multiBetterU`. -/
theorem multiBetterU_trans {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {e₁ e₂ e₃ : ExtEdgeMulti I s t}
    (h₁₂ : multiBetterU I s t e₁ e₂) (h₂₃ : multiBetterU I s t e₂ e₃) :
    multiBetterU I s t e₁ e₃ := LexKey.better_trans h₁₂ h₂₃

/-- Totality of `multiBetterU`. -/
theorem multiBetterU_total {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {e₁ e₂ : ExtEdgeMulti I s t}
    (hne : e₁ ≠ e₂) : multiBetterU I s t e₁ e₂ ∨ multiBetterU I s t e₂ e₁ :=
  LexKey.better_total fun h ↦ hne (multiKeyU_injective I s t h)

/-- Asymmetry of `multiBetterU`. -/
theorem multiBetterU_asymm {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {e₁ e₂ : ExtEdgeMulti I s t}
    (h : multiBetterU I s t e₁ e₂) : ¬ multiBetterU I s t e₂ e₁ :=
  fun h' ↦ multiBetterU_irrefl I s t e₁ (multiBetterU_trans h h')

/-- Asymmetry of `multiBetterW`. -/
theorem multiBetterW_asymm {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {e₁ e₂ : ExtEdgeMulti I s t}
    (h : multiBetterW I s t e₁ e₂) : ¬ multiBetterW I s t e₂ e₁ :=
  multiBetterU_asymm h

/-- Best valid $U$-side copy of edge `e`: `xTop` if `e ∈ E_c, w ∈ C_W`, else `zTop` if
`e ∈ E_c, u ∈ C_U`, else `a`. -/
noncomputable def bestMultiEdgeU {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e : E) : ExtEdgeMulti I s t := by
  classical
  exact if hW : e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW then ⟨e, .xTop, hW⟩
    else if hU : e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU then ⟨e, .zTop, hU⟩
    else ⟨e, .a, trivial⟩

/-- Best valid $W$-side copy of edge `e` (exact dual of `bestMultiEdgeU`). -/
noncomputable def bestMultiEdgeW {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e : E) : ExtEdgeMulti I s t :=
  (bestMultiEdgeU I.swap t s e).swap

/-- Underlying edge of `bestMultiEdgeU`. -/
@[simp]
theorem bestMultiEdgeU_edge {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e : E) : (bestMultiEdgeU I s t e).edge = e := by
  classical
  dsimp only [bestMultiEdgeU]
  split_ifs <;> rfl

/-- Underlying edge of `bestMultiEdgeW`. -/
@[simp]
theorem bestMultiEdgeW_edge {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e : E) : (bestMultiEdgeW I s t e).edge = e := by
  simp [bestMultiEdgeW]

/-- `swap` duality between `bestMultiEdgeW` and `bestMultiEdgeU`. -/
theorem bestMultiEdgeW_swap {U W E : Type*} {k : ℕ} (I : MultiThresholdInstance U W E k)
    (s t : ℕ) (e : E) : (bestMultiEdgeW I s t e).swap = bestMultiEdgeU I.swap t s e := by
  dsimp only [bestMultiEdgeW]
  exact ExtEdgeMulti.swap_swap _

/-! ### 3. Criticality-Chain and Blocking-Copy Lemmas for `MultiCopy` -/

/-- Criticality-chain $U$-side dominance: `zChain 0` beats every `{a, b r, c}` copy on $U$. -/
theorem multiBetterU_zChain_of_nonCrit {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} (e' f' : ExtEdgeMulti I s t)
    (he' : e'.copy = .zChain ⟨0, Nat.zero_lt_succ s⟩)
    (hf' : f'.copy = .a ∨ (∃ r, f'.copy = .b r) ∨ f'.copy = .c) :
    multiBetterU I s t e' f' := by
  apply LexKey.better_of_tier_lt
  simp only [multiKeyU, he']
  rcases hf' with h | ⟨r, h⟩ | h <;> rw [h] <;> simp only [multiTierU] <;> omega

/-- Criticality-chain $U$-side step: `zChain j₂` strictly beats `zBot`, `zMid r`, and any
`zChain j₁` with `j₁ < j₂`. -/
theorem multiBetterU_zChain_step {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} (e' f' : ExtEdgeMulti I s t)
    (j₂ : Fin (s + 1)) (he' : e'.copy = .zChain j₂)
    (hf' : f'.copy = .zBot ∨ (∃ r, f'.copy = .zMid r) ∨
      ∃ j₁ : Fin (s + 1), f'.copy = .zChain j₁ ∧ j₁.1 < j₂.1) :
    multiBetterU I s t e' f' := by
  apply LexKey.better_of_tier_lt
  simp only [multiKeyU, he']
  rcases hf' with h | ⟨r, h⟩ | ⟨j₁, h, hlt⟩ <;> rw [h] <;> simp only [multiTierU] <;> omega

/-- Criticality-chain $W$-side elimination: any copy `f'` strictly beating `zChain j` on $W$ is
either `zBot`, `zMid r`, or `zChain j'` with `j' ≤ j`. -/
theorem multiBetterW_zChain_elim {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {e' f' : ExtEdgeMulti I s t}
    {j : Fin (s + 1)} (he' : e'.copy = .zChain j) (hbet : multiBetterW I s t f' e') :
    f'.copy = .zBot ∨ (∃ r, f'.copy = .zMid r) ∨
      ∃ j' : Fin (s + 1), f'.copy = .zChain j' ∧ j'.1 ≤ j.1 := by
  have hle : (multiKeyW I s t f').tier ≤ (multiKeyW I s t e').tier := by
    rcases LexKey.better_iff.mp hbet with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have htf : (multiKeyW I s t f').tier = multiTierU k t s f'.copy.swap := rfl
  have hte : (multiKeyW I s t e').tier = j.1 + 1 := by
    simp [multiKeyW, multiKeyU, he', MultiCopy.swap, multiTierU]
  rw [htf, hte] at hle
  cases hc : f'.copy with
  | zBot => exact Or.inl rfl
  | zMid r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | zChain j' =>
    rw [hc] at hle
    simp only [MultiCopy.swap, multiTierU] at hle
    exact Or.inr (Or.inr ⟨j', rfl, by omega⟩)
  | a | b _ | c | y _ | xTop | xHi _ | xChain _ | xMid _ | xBot | zHi _ | zTop =>
    rw [hc] at hle
    simp only [MultiCopy.swap, multiTierU] at hle
    omega

/-- Helper: if `e'` has tier `≤ f'`, score `prefU e - threshU e r ≥ prefU f`, and strictly better
tie-break whenever `f'` has unshifted score `prefU f` at the same tier, then `e'` beats `f'` on
$U$. -/
private theorem multiBetterU_of_tier_le_thresh {U W E : Type*} [Fintype E] {k : ℕ}
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {e' f' : ExtEdgeMulti I s t} {r : Fin k}
    (htier : multiTierU k s t e'.copy ≤ multiTierU k s t f'.copy)
    (he_score : multiScoreU I s t e'.edge e'.copy = I.prefU e'.edge - I.threshU e'.edge r)
    (htie : multiTierU k s t e'.copy = multiTierU k s t f'.copy →
      multiScoreU I s t f'.edge f'.copy = I.prefU f'.edge →
      multiTieCopyU k s t e'.copy < multiTieCopyU k s t f'.copy)
    (himp : I.threshU e'.edge r ≤ I.prefU e'.edge - I.prefU f'.edge) :
    multiBetterU I s t e' f' := by
  rcases lt_or_eq_of_le htier with hlt | heq
  · exact LexKey.better_of_tier_lt hlt
  · have hf_le : multiScoreU I s t f'.edge f'.copy ≤ I.prefU f'.edge := by
      cases f'.copy with
      | b r' | y r' | xHi r' | xMid r' | zMid r' | zHi r' =>
        simp only [multiScoreU]; linarith [I.threshU_pos f'.edge r']
      | a | c | xTop | xChain _ | xBot | zBot | zChain _ | zTop =>
        simp only [multiScoreU]; exact le_rfl
    rcases lt_or_eq_of_le hf_le with hf_lt | hf_eq
    · exact LexKey.better_of_score_gt heq (by dsimp only [multiKeyU]; linarith)
    · have hsc_le : multiScoreU I s t f'.edge f'.copy ≤ multiScoreU I s t e'.edge e'.copy := by
        linarith
      rcases lt_or_eq_of_le hsc_le with hgt | hsc_eq
      · exact LexKey.better_of_score_gt heq hgt
      · exact LexKey.better_iff.mpr (Or.inr ⟨heq, Or.inr ⟨hsc_eq.symm, Or.inl (htie heq hf_eq)⟩⟩)

/-- Single-side dominance of `bestMultiEdgeU` when `critWeight e = critWeight f` and
`prefU e > prefU f`. -/
theorem multiBetterU_bestMultiEdgeU_of_eq_crit {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) {e : E} (f' : ExtEdgeMulti I s t)
    (hfl : I.graph.left f'.edge = I.graph.left e)
    (hcrit : I.critWeight e = I.critWeight f'.edge)
    (hpref : I.prefU f'.edge < I.prefU e) :
    multiBetterU I s t (bestMultiEdgeU I s t e) f' := by
  classical
  have hscore_le : multiScoreU I s t f'.edge f'.copy ≤ I.prefU f'.edge := by
    cases f'.copy with
    | b r' | y r' | xHi r' | xMid r' | zMid r' | zHi r' =>
      simp only [multiScoreU]; linarith [I.threshU_pos f'.edge r']
    | a | c | xTop | xChain _ | xBot | zBot | zChain _ | zTop =>
      simp only [multiScoreU]; exact le_rfl
  have htier_le_and_score : ∀ (h1 : multiTierU k s t (bestMultiEdgeU I s t e).copy ≤
      multiTierU k s t f'.copy),
      multiScoreU I s t (bestMultiEdgeU I s t e).edge (bestMultiEdgeU I s t e).copy = I.prefU e →
      multiBetterU I s t (bestMultiEdgeU I s t e) f' := fun h1 h2 ↦ by
    rcases lt_or_eq_of_le h1 with hlt | heq
    · exact LexKey.better_of_tier_lt hlt
    · exact LexKey.better_of_score_gt heq (by dsimp only [multiKeyU]; linarith)
  have hbest_score : multiScoreU I s t (bestMultiEdgeU I s t e).edge
      (bestMultiEdgeU I s t e).copy = I.prefU e := by
    dsimp only [bestMultiEdgeU]; split_ifs <;> rfl
  refine htier_le_and_score ?_ hbest_score
  simp only [MultiThresholdInstance.critWeight_eq_ite, hfl] at hcrit
  dsimp only [bestMultiEdgeU]
  split_ifs with hW hU
  · simp [multiTierU]
  · have hnoW : ¬ (f'.edge ∈ I.critEdge ∧ I.graph.right f'.edge ∈ I.critW) := by
      rintro ⟨hf1, hf2⟩
      by_cases hle : I.graph.left e ∈ I.critU
      · simp only [hU.1, hle, show I.graph.right e ∉ I.critW from fun h ↦ hW ⟨hU.1, h⟩,
          hf1, hf2, ↓reduceIte] at hcrit
        omega
      · exact hle hU.2
    have hval := f'.valid
    cases hc : f'.copy with
    | xTop | xHi _ | xChain _ | xMid _ | xBot =>
      rw [hc] at hval; exact absurd hval hnoW
    | y _ | zHi _ | zTop | zChain _ | b _ | zMid _ | a | zBot | c =>
      simp only [multiTierU]; omega
  · have hnoEff : ¬ I.IsEffCritEdge f'.edge := by
      rw [MultiThresholdInstance.isEffCritEdge_iff]
      rintro ⟨hf1, hlu | hrw⟩
      · have hle : I.graph.left e ∈ I.critU := hfl ▸ hlu
        simp only [hf1, hle, ↓reduceIte] at hcrit
        by_cases hec : e ∈ I.critEdge
        · exact hU ⟨hec, hle⟩
        · simp only [hec, ↓reduceIte] at hcrit; split_ifs at hcrit; omega
      · simp only [hf1, hrw, ↓reduceIte] at hcrit
        by_cases hec : e ∈ I.critEdge
        · by_cases hle : I.graph.left e ∈ I.critU
          · exact hU ⟨hec, hle⟩
          · by_cases hre : I.graph.right e ∈ I.critW
            · exact hW ⟨hec, hre⟩
            · simp only [hec, hle, hre, ↓reduceIte] at hcrit; omega
        · simp only [hec, ↓reduceIte] at hcrit; split_ifs at hcrit
    rcases MultiCopy.not_effCrit_copy_cases f'.valid hnoEff with h | ⟨r, h⟩ | h <;>
      rw [h] <;> simp only [multiTierU] <;> omega

/-- Dual of `multiBetterU_bestMultiEdgeU_of_eq_crit` on the $W$-side. -/
theorem multiBetterW_bestMultiEdgeW_of_eq_crit {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) {e : E} (g' : ExtEdgeMulti I s t)
    (hgr : I.graph.right g'.edge = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight g'.edge)
    (hpref : I.prefW g'.edge < I.prefW e) :
    multiBetterW I s t (bestMultiEdgeW I s t e) g' := by
  rw [multiBetterW_iff_swap, bestMultiEdgeW_swap]
  exact multiBetterU_bestMultiEdgeU_of_eq_crit I.swap t s g'.swap hgr
    (by rw [I.swap_critWeight, I.swap_critWeight]; exact hcrit) hpref

/-- Blocking copy for a parallel edge (`f = g`, `critWeight e = critWeight f`): given a
$k$-threshold improvement at index `r : Fin k`, there exists a valid copy `cand` of `e` that
strictly beats `f'` on both $U$ and $W$. -/
theorem exists_multiCopy_blocking_parallel {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) {e : E} (f' : ExtEdgeMulti I s t)
    (hfl : I.graph.left f'.edge = I.graph.left e)
    (hgr : I.graph.right f'.edge = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f'.edge)
    {r : Fin k}
    (hU : I.threshU e r ≤ I.prefU e - I.prefU f'.edge)
    (hW : I.threshW e r.rev ≤ I.prefW e - I.prefW f'.edge) :
    ∃ cand : ExtEdgeMulti I s t, cand.edge = e ∧
      multiBetterU I s t cand f' ∧ multiBetterW I s t cand f' := by
  classical
  have hval_e : ∀ cp : MultiCopy k s t, cp.valid I f'.edge → cp.valid I e := by
    intro cp hv
    simp only [MultiThresholdInstance.critWeight_eq_ite, hfl, hgr] at hcrit
    cases cp with
    | a | b _ | c => trivial
    | xTop | xHi _ | xChain _ | xMid _ | xBot =>
      simp only [MultiCopy.valid, hgr] at hv ⊢
      refine ⟨?_, hv.2⟩
      by_contra he; simp only [he, hv.1, hv.2, ↓reduceIte] at hcrit; split_ifs at hcrit
    | zBot | zMid _ | zChain _ | zHi _ | zTop =>
      simp only [MultiCopy.valid, hfl] at hv ⊢
      refine ⟨?_, hv.2⟩
      by_contra he; simp only [he, hv.1, hv.2, ↓reduceIte] at hcrit; split_ifs at hcrit; omega
    | y _ =>
      simp only [MultiCopy.valid, hfl, hgr] at hv ⊢
      refine ⟨?_, hv.2.1, hv.2.2⟩
      by_contra he; simp only [he, hv.1, hv.2.1, hv.2.2, ↓reduceIte] at hcrit; omega
  have hpU : I.prefU f'.edge < I.prefU e := by linarith [I.threshU_pos e r]
  have hpW : I.prefW f'.edge < I.prefW e := by linarith [I.threshW_pos e r.rev]
  cases hc : f'.copy with
  | a =>
    refine ⟨⟨e, .b r, trivial⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ _ ↦ by rw [hc]; simp only [multiTieCopyU]; have := r.2; omega) hU
    · rw [multiBetterW_iff_swap]
      exact LexKey.better_of_tier_lt (by simp [multiKeyU, hc, MultiCopy.swap, multiTierU])
  | b r' =>
    refine ⟨⟨e, .b r, trivial⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ hf_eq ↦ by
          rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [I.threshU_pos f'.edge r'])
        hU
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ hf_eq ↦ by
          simp only [ExtEdgeMulti.swap_copy, ExtEdgeMulti.swap_edge, hc, MultiCopy.swap,
            multiScoreU] at hf_eq
          linarith [I.threshW_pos f'.edge r'.rev]) hW
  | c =>
    refine ⟨⟨e, .b r, trivial⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_tier_lt (by simp [multiKeyU, hc, multiTierU])
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ _ ↦ by
          simp only [ExtEdgeMulti.swap_copy, hc, MultiCopy.swap, multiTieCopyU]
          have := r.rev.2; omega) hW
  | xTop =>
    have hv : (MultiCopy.xHi r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .xHi r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ _ ↦ by rw [hc]; simp only [multiTieCopyU]; exact r.2) hU
    · rw [multiBetterW_iff_swap]
      exact LexKey.better_of_tier_lt (by simp [multiKeyU, hc, MultiCopy.swap, multiTierU])
  | xHi r' =>
    have hv : (MultiCopy.xHi r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .xHi r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ hf_eq ↦ by
          rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [I.threshU_pos f'.edge r'])
        hU
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ hf_eq ↦ by
          simp only [ExtEdgeMulti.swap_copy, ExtEdgeMulti.swap_edge, hc, MultiCopy.swap,
            multiScoreU] at hf_eq
          linarith [I.threshW_pos f'.edge r'.rev]) hW
  | zBot =>
    have hv : (MultiCopy.zMid r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .zMid r, hv⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_tier_lt (by simp [multiKeyU, hc, multiTierU])
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ _ ↦ by
          simp only [ExtEdgeMulti.swap_copy, hc, MultiCopy.swap, multiTieCopyU]; exact r.rev.2) hW
  | zMid r' =>
    have hv : (MultiCopy.zMid r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .zMid r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ hf_eq ↦ by
          rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [I.threshU_pos f'.edge r'])
        hU
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ hf_eq ↦ by
          simp only [ExtEdgeMulti.swap_copy, ExtEdgeMulti.swap_edge, hc, MultiCopy.swap,
            multiScoreU] at hf_eq
          linarith [I.threshW_pos f'.edge r'.rev]) hW
  | xChain i =>
    have hv : (MultiCopy.xChain i : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .xChain i, hv⟩, rfl,
      LexKey.better_of_score_gt (by simp [multiKeyU, hc])
        (by simp [multiKeyU, hc, multiScoreU, hpU]),
      LexKey.better_of_score_gt (by simp [multiKeyW, multiKeyU, hc, MultiCopy.swap])
        (by simp [multiKeyW, multiKeyU, hc, MultiCopy.swap, multiScoreU, hpW])⟩
  | zChain j =>
    have hv : (MultiCopy.zChain j : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .zChain j, hv⟩, rfl,
      LexKey.better_of_score_gt (by simp [multiKeyU, hc])
        (by simp [multiKeyU, hc, multiScoreU, hpU]),
      LexKey.better_of_score_gt (by simp [multiKeyW, multiKeyU, hc, MultiCopy.swap])
        (by simp [multiKeyW, multiKeyU, hc, MultiCopy.swap, multiScoreU, hpW])⟩
  | y r' =>
    have hv : (MultiCopy.y r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .y r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ hf_eq ↦ by
          rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [I.threshU_pos f'.edge r'])
        hU
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ hf_eq ↦ by
          simp only [ExtEdgeMulti.swap_copy, ExtEdgeMulti.swap_edge, hc, MultiCopy.swap,
            multiScoreU] at hf_eq
          linarith [I.threshW_pos f'.edge r'.rev]) hW
  | xMid r' =>
    have hv : (MultiCopy.xMid r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .xMid r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ hf_eq ↦ by
          rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [I.threshU_pos f'.edge r'])
        hU
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ hf_eq ↦ by
          simp only [ExtEdgeMulti.swap_copy, ExtEdgeMulti.swap_edge, hc, MultiCopy.swap,
            multiScoreU] at hf_eq
          linarith [I.threshW_pos f'.edge r'.rev]) hW
  | xBot =>
    have hv : (MultiCopy.xMid r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .xMid r, hv⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_tier_lt (by simp [multiKeyU, hc, multiTierU])
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev) (by simp [hc, MultiCopy.swap, multiTierU])
        rfl (fun _ _ ↦ by
          simp only [ExtEdgeMulti.swap_copy, hc, MultiCopy.swap, multiTieCopyU]
          have := r.rev.2; omega) hW
  | zHi r' =>
    have hv : (MultiCopy.zHi r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .zHi r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ hf_eq ↦ by
          rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [I.threshU_pos f'.edge r'])
        hU
    · rw [multiBetterW_iff_swap]
      exact multiBetterU_of_tier_le_thresh (r := r.rev)
        (by simp [hc, MultiCopy.swap, multiTierU]) rfl
        (fun _ hf_eq ↦ by
          simp only [ExtEdgeMulti.swap_copy, ExtEdgeMulti.swap_edge, hc, MultiCopy.swap,
            multiScoreU] at hf_eq
          linarith [I.threshW_pos f'.edge r'.rev]) hW
  | zTop =>
    have hv : (MultiCopy.zHi r : MultiCopy k s t).valid I e := by
      have := hval_e f'.copy f'.valid; rw [hc] at this; exact this
    refine ⟨⟨e, .zHi r, hv⟩, rfl, ?_, ?_⟩
    · exact multiBetterU_of_tier_le_thresh (r := r) (by rw [hc]; simp [multiTierU]) rfl
        (fun _ _ ↦ by rw [hc]; simp only [multiTieCopyU]; have := r.2; omega) hU
    · rw [multiBetterW_iff_swap]
      exact LexKey.better_of_tier_lt (by simp [multiKeyU, hc, MultiCopy.swap, multiTierU])

/-- Helper: a non-critical copy at tier `t + s + 4` beats any copy of a non-effectively-critical
edge `x'` on $U$ when its threshold-shifted score beats `prefU x'`. -/
private theorem multiBeatU_nonCrit {U W E : Type*} [Fintype E] {k : ℕ}
    (J : MultiThresholdInstance U W E k) (s' t' : ℕ) (r₀ : Fin k)
    (cand x' : ExtEdgeMulti J s' t')
    (ht : multiTierU k s' t' cand.copy = t' + s' + 4)
    (hsc : multiScoreU J s' t' cand.edge cand.copy = J.prefU cand.edge - J.threshU cand.edge r₀)
    (htie : multiTieCopyU k s' t' cand.copy < 3 * k)
    (hne : ¬ J.IsEffCritEdge x'.edge)
    (himp : J.threshU cand.edge r₀ ≤ J.prefU cand.edge - J.prefU x'.edge) :
    multiBetterU J s' t' cand x' := by
  rcases MultiCopy.not_effCrit_copy_cases x'.valid hne with h | ⟨r', h⟩ | h
  · exact multiBetterU_of_tier_le_thresh (r := r₀) (by rw [ht, h]; simp [multiTierU]) hsc
      (fun _ _ ↦ by rw [h]; simpa [multiTieCopyU] using htie) himp
  · exact multiBetterU_of_tier_le_thresh (r := r₀) (by rw [ht, h]; simp [multiTierU]) hsc
      (fun _ hf_eq ↦ by
        rw [h] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [J.threshU_pos x'.edge r'])
      himp
  · exact LexKey.better_of_tier_lt (by dsimp only [multiKeyU]; rw [ht, h]; simp [multiTierU])

/-- Helper: a top-tier copy (tier `0`, tie `< k`) beats any copy `x'` on $U$ when its
threshold-shifted score beats `prefU x'`. -/
private theorem multiBeatU_top {U W E : Type*} [Fintype E] {k : ℕ}
    (J : MultiThresholdInstance U W E k) (s' t' : ℕ) (r₀ : Fin k)
    (cand x' : ExtEdgeMulti J s' t')
    (ht : multiTierU k s' t' cand.copy = 0)
    (hsc : multiScoreU J s' t' cand.edge cand.copy = J.prefU cand.edge - J.threshU cand.edge r₀)
    (htie : multiTieCopyU k s' t' cand.copy < k)
    (himp : J.threshU cand.edge r₀ ≤ J.prefU cand.edge - J.prefU x'.edge) :
    multiBetterU J s' t' cand x' := by
  apply multiBetterU_of_tier_le_thresh (r := r₀) (by rw [ht]; exact Nat.zero_le _) hsc _ himp
  intro heq hf_eq
  cases hc : x'.copy with
  | xTop => simpa [multiTieCopyU] using htie
  | xHi r' =>
    rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [J.threshU_pos x'.edge r']
  | a | b _ | c | y _ | xChain _ | xMid _ | xBot | zBot | zMid _ | zChain _ | zHi _ | zTop =>
    rw [ht, hc] at heq; simp only [multiTierU] at heq; omega

/-- Helper: a middle-tier copy (tier `t' + 2`, tie `< 2 * k`) beats any copy `x'` lacking a
critical right endpoint on $U$ when its threshold-shifted score beats `prefU x'`. -/
private theorem multiBeatU_mid {U W E : Type*} [Fintype E] {k : ℕ}
    (J : MultiThresholdInstance U W E k) (s' t' : ℕ) (r₀ : Fin k)
    (cand x' : ExtEdgeMulti J s' t')
    (ht : multiTierU k s' t' cand.copy = t' + 2)
    (hsc : multiScoreU J s' t' cand.edge cand.copy = J.prefU cand.edge - J.threshU cand.edge r₀)
    (htie : multiTieCopyU k s' t' cand.copy < 2 * k)
    (hnoW : ¬ (x'.edge ∈ J.critEdge ∧ J.graph.right x'.edge ∈ J.critW))
    (himp : J.threshU cand.edge r₀ ≤ J.prefU cand.edge - J.prefU x'.edge) :
    multiBetterU J s' t' cand x' := by
  have hval := x'.valid
  cases hc : x'.copy with
  | xTop | xHi _ | xChain _ | xMid _ | xBot =>
    rw [hc] at hval; exact absurd hval hnoW
  | y r' | zHi r' =>
    exact multiBetterU_of_tier_le_thresh (r := r₀) (by rw [ht, hc]; simp [multiTierU]) hsc
      (fun _ hf_eq ↦ by
        rw [hc] at hf_eq; simp only [multiScoreU] at hf_eq; linarith [J.threshU_pos x'.edge r'])
      himp
  | zTop =>
    exact multiBetterU_of_tier_le_thresh (r := r₀) (by rw [ht, hc]; simp [multiTierU]) hsc
      (fun _ _ ↦ by simpa [hc, multiTieCopyU] using htie) himp
  | zChain _ | b _ | zMid _ | a | zBot | c =>
    exact LexKey.better_of_tier_lt
      (by dsimp only [multiKeyU]; rw [ht, hc]; simp [multiTierU]; omega)

/-- Blocking copy for a distinct pair `(f', g')` with `critWeight e = critWeight f + critWeight g`:
given a $k$-threshold improvement at index `r : Fin k`, there exists a valid copy `cand` of `e`
that strictly beats `f'` on $U$ and strictly beats `g'` on $W$. -/
theorem exists_multiCopy_blocking_pair {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ) {e : E} (f' g' : ExtEdgeMulti I s t)
    (hfl : I.graph.left f'.edge = I.graph.left e)
    (hgr : I.graph.right g'.edge = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f'.edge + I.critWeight g'.edge)
    {r : Fin k}
    (hU : I.threshU e r ≤ I.prefU e - I.prefU f'.edge)
    (hW : I.threshW e r.rev ≤ I.prefW e - I.prefW g'.edge) :
    ∃ cand : ExtEdgeMulti I s t, cand.edge = e ∧
      multiBetterU I s t cand f' ∧ multiBetterW I s t cand g' := by
  classical
  have hcrit0_notEff : ∀ x : E, I.critWeight x = 0 → ¬ I.IsEffCritEdge x := fun x hx h ↦ by
    rw [MultiThresholdInstance.critWeight_eq_ite] at hx
    rw [MultiThresholdInstance.isEffCritEdge_iff] at h
    rcases h with ⟨h1, h2 | h2⟩ <;> simp only [h1, h2, ↓reduceIte] at hx <;>
      split_ifs at hx; omega
  have hnotEff_swap : ∀ x : E, ¬ I.IsEffCritEdge x → ¬ I.swap.IsEffCritEdge x := fun x hx h ↦
    hx (by
      simp only [MultiThresholdInstance.isEffCritEdge_iff, BipartiteMultigraph.swap_left,
        BipartiteMultigraph.swap_right] at h ⊢
      tauto)
  have hr_lt : r.1 < k := r.2
  have hrr_lt : r.rev.1 < k := r.rev.2
  have hcw_e := I.critWeight_eq_ite e
  have hcw_f := I.critWeight_eq_ite f'.edge
  have hcw_g := I.critWeight_eq_ite g'.edge
  by_cases he0 : I.critWeight e = 0
  · have hf0 : I.critWeight f'.edge = 0 := by omega
    have hg0 : I.critWeight g'.edge = 0 := by omega
    refine ⟨⟨e, .b r, trivial⟩, rfl, ?_, ?_⟩
    · exact multiBeatU_nonCrit I s t r ⟨e, .b r, trivial⟩ f' rfl rfl
        (by simp only [multiTieCopyU]; omega) (hcrit0_notEff _ hf0) hU
    · rw [multiBetterW_iff_swap]
      exact multiBeatU_nonCrit I.swap t s r.rev (⟨e, .b r, trivial⟩ : ExtEdgeMulti I s t).swap
        g'.swap rfl rfl
        (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega)
        (hnotEff_swap _ (hcrit0_notEff _ hg0)) hW
  · by_cases he1 : I.critWeight e = 1
    · by_cases heU : e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU
      · by_cases hf1 : I.critWeight f'.edge = 1
        · have hg0 : I.critWeight g'.edge = 0 := by omega
          have hfNotW : ¬ (f'.edge ∈ I.critEdge ∧ I.graph.right f'.edge ∈ I.critW) := by
            rintro ⟨hf1', hfw⟩
            simp only [hf1', hfl ▸ heU.2, hfw, ↓reduceIte] at hcw_f; omega
          refine ⟨⟨e, .zHi r, heU⟩, rfl, ?_, ?_⟩
          · exact multiBeatU_mid I s t r ⟨e, .zHi r, heU⟩ f' rfl rfl
              (by simp only [multiTieCopyU]; omega) hfNotW hU
          · rw [multiBetterW_iff_swap]
            exact multiBeatU_nonCrit I.swap t s r.rev (⟨e, .zHi r, heU⟩ : ExtEdgeMulti I s t).swap
              g'.swap rfl rfl
              (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega)
              (hnotEff_swap _ (hcrit0_notEff _ hg0)) hW
        · have hf0 : I.critWeight f'.edge = 0 := by omega
          refine ⟨⟨e, .zMid r, heU⟩, rfl, ?_, ?_⟩
          · exact multiBeatU_nonCrit I s t r ⟨e, .zMid r, heU⟩ f' rfl rfl
              (by simp only [multiTieCopyU]; omega) (hcrit0_notEff _ hf0) hU
          · rw [multiBetterW_iff_swap]
            exact multiBeatU_top I.swap t s r.rev (⟨e, .zMid r, heU⟩ : ExtEdgeMulti I s t).swap
              g'.swap rfl rfl
              (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega) hW
      · have heW : e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW := by
          by_cases hec : e ∈ I.critEdge
          · by_cases hre : I.graph.right e ∈ I.critW
            · exact ⟨hec, hre⟩
            · by_cases hle : I.graph.left e ∈ I.critU
              · exact absurd ⟨hec, hle⟩ heU
              · simp only [hec, hle, hre, ↓reduceIte] at hcw_e; omega
          · simp only [hec, ↓reduceIte] at hcw_e; omega
        by_cases hf1 : I.critWeight f'.edge = 1
        · have hg0 : I.critWeight g'.edge = 0 := by omega
          refine ⟨⟨e, .xHi r, heW⟩, rfl, ?_, ?_⟩
          · exact multiBeatU_top I s t r ⟨e, .xHi r, heW⟩ f' rfl rfl
              (by simp only [multiTieCopyU]; omega) hU
          · rw [multiBetterW_iff_swap]
            exact multiBeatU_nonCrit I.swap t s r.rev (⟨e, .xHi r, heW⟩ : ExtEdgeMulti I s t).swap
              g'.swap rfl rfl
              (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega)
              (hnotEff_swap _ (hcrit0_notEff _ hg0)) hW
        · have hf0 : I.critWeight f'.edge = 0 := by omega
          have hg1 : I.critWeight g'.edge = 1 := by omega
          have hgNotU : ¬ (g'.edge ∈ I.critEdge ∧ I.graph.left g'.edge ∈ I.critU) := by
            rintro ⟨hg1', hgu⟩
            simp only [hg1', hgu, hgr ▸ heW.2, ↓reduceIte] at hcw_g; omega
          refine ⟨⟨e, .xMid r, heW⟩, rfl, ?_, ?_⟩
          · exact multiBeatU_nonCrit I s t r ⟨e, .xMid r, heW⟩ f' rfl rfl
              (by simp only [multiTieCopyU]; omega) (hcrit0_notEff _ hf0) hU
          · rw [multiBetterW_iff_swap]
            exact multiBeatU_mid I.swap t s r.rev (⟨e, .xMid r, heW⟩ : ExtEdgeMulti I s t).swap
              g'.swap rfl rfl
              (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega)
              hgNotU hW
    · have he2 : I.critWeight e = 2 := by
        split_ifs at hcw_e <;> omega
      have heUW : e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU ∧ I.graph.right e ∈ I.critW := by
        by_cases hec : e ∈ I.critEdge <;> by_cases hle : I.graph.left e ∈ I.critU <;>
          by_cases hre : I.graph.right e ∈ I.critW <;>
          simp only [hec, hle, hre, ↓reduceIte] at hcw_e
        · exact ⟨hec, hle, hre⟩
        all_goals omega
      by_cases hf0 : I.critWeight f'.edge = 0
      · refine ⟨⟨e, .zMid r, ⟨heUW.1, heUW.2.1⟩⟩, rfl, ?_, ?_⟩
        · exact multiBeatU_nonCrit I s t r ⟨e, .zMid r, ⟨heUW.1, heUW.2.1⟩⟩ f' rfl rfl
            (by simp only [multiTieCopyU]; omega) (hcrit0_notEff _ hf0) hU
        · rw [multiBetterW_iff_swap]
          exact multiBeatU_top I.swap t s r.rev
            (⟨e, .zMid r, ⟨heUW.1, heUW.2.1⟩⟩ : ExtEdgeMulti I s t).swap g'.swap
            rfl rfl (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega) hW
      · by_cases hg0 : I.critWeight g'.edge = 0
        · refine ⟨⟨e, .xHi r, ⟨heUW.1, heUW.2.2⟩⟩, rfl, ?_, ?_⟩
          · exact multiBeatU_top I s t r ⟨e, .xHi r, ⟨heUW.1, heUW.2.2⟩⟩ f' rfl rfl
              (by simp only [multiTieCopyU]; omega) hU
          · rw [multiBetterW_iff_swap]
            exact multiBeatU_nonCrit I.swap t s r.rev
              (⟨e, .xHi r, ⟨heUW.1, heUW.2.2⟩⟩ : ExtEdgeMulti I s t).swap g'.swap
              rfl rfl (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega)
              (hnotEff_swap _ (hcrit0_notEff _ hg0)) hW
        · have hf1 : I.critWeight f'.edge = 1 := by omega
          have hg1 : I.critWeight g'.edge = 1 := by omega
          have hfNotW : ¬ (f'.edge ∈ I.critEdge ∧ I.graph.right f'.edge ∈ I.critW) := by
            rintro ⟨hf1', hfw⟩; simp only [hf1', hfl ▸ heUW.2.1, hfw, ↓reduceIte] at hcw_f; omega
          have hgNotU : ¬ (g'.edge ∈ I.critEdge ∧ I.graph.left g'.edge ∈ I.critU) := by
            rintro ⟨hg1', hgu⟩; simp only [hg1', hgu, hgr ▸ heUW.2.2, ↓reduceIte] at hcw_g; omega
          refine ⟨⟨e, .y r, heUW⟩, rfl, ?_, ?_⟩
          · exact multiBeatU_mid I s t r ⟨e, .y r, heUW⟩ f' rfl rfl
              (by simp only [multiTieCopyU]; omega) hfNotW hU
          · rw [multiBetterW_iff_swap]
            exact multiBeatU_mid I.swap t s r.rev (⟨e, .y r, heUW⟩ : ExtEdgeMulti I s t).swap
              g'.swap rfl rfl
              (by simp only [ExtEdgeMulti.swap_copy, MultiCopy.swap, multiTieCopyU]; omega)
              hgNotU hW

/-- Core $\frac{3}{2}$-approximation blocking extraction for `MultiCopy`: if `e'` beats
`bestMultiEdgeU f` on $U$ and `bestMultiEdgeW g` on $W$ with
`critWeight e ≤ critWeight f + critWeight g`, then `critWeight e = critWeight f + critWeight g`
and `e` $k$-threshold improves on `(f, g)` at some index `r : Fin k`. -/
theorem multi_three_halves_blocking {U W E : Type*} [Fintype E] {k : ℕ}
    (I : MultiThresholdInstance U W E k) (s t : ℕ)
    (e' : ExtEdgeMulti I s t) {f g : E}
    (hfl : I.graph.left f = I.graph.left e'.edge)
    (hgr : I.graph.right g = I.graph.right e'.edge)
    (hcrit_le : I.critWeight e'.edge ≤ I.critWeight f + I.critWeight g)
    (hU : multiBetterU I s t e' (bestMultiEdgeU I s t f))
    (hW : multiBetterW I s t e' (bestMultiEdgeW I s t g)) :
    I.critWeight e'.edge = I.critWeight f + I.critWeight g ∧
      ∃ r : Fin k,
        I.threshU e'.edge r ≤ I.prefU e'.edge - I.prefU f ∧
        I.threshW e'.edge r.rev ≤ I.prefW e'.edge - I.prefW g := by
  classical
  have htierU_le : (multiKeyU I s t e').tier ≤ (multiKeyU I s t (bestMultiEdgeU I s t f)).tier := by
    rcases LexKey.better_iff.mp hU with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have htierW_le : (multiKeyW I s t e').tier ≤ (multiKeyW I s t (bestMultiEdgeW I s t g)).tier := by
    rcases LexKey.better_iff.mp hW with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have hscoreU_ge : (multiKeyU I s t e').tier = (multiKeyU I s t (bestMultiEdgeU I s t f)).tier →
      (multiKeyU I s t (bestMultiEdgeU I s t f)).score ≤ (multiKeyU I s t e').score := fun heq ↦ by
    rcases LexKey.better_iff.mp hU with hlt | ⟨_, hgt | ⟨hsc, _⟩⟩
    · exact absurd heq (ne_of_lt hlt)
    · exact le_of_lt hgt
    · exact le_of_eq hsc.symm
  have hscoreW_ge : (multiKeyW I s t e').tier = (multiKeyW I s t (bestMultiEdgeW I s t g)).tier →
      (multiKeyW I s t (bestMultiEdgeW I s t g)).score ≤ (multiKeyW I s t e').score := fun heq ↦ by
    rcases LexKey.better_iff.mp hW with hlt | ⟨_, hgt | ⟨hsc, _⟩⟩
    · exact absurd heq (ne_of_lt hlt)
    · exact le_of_lt hgt
    · exact le_of_eq hsc.symm
  have hbestU_tier_le : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier ≤ t + s + 4 := by
    dsimp only [multiKeyU, bestMultiEdgeU]; split_ifs <;> simp [multiTierU]; omega
  have hbestW_tier_le : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier ≤ s + t + 4 := by
    dsimp only [multiKeyW]; rw [bestMultiEdgeW_swap]; dsimp only [multiKeyU]
    dsimp only [bestMultiEdgeU]; split_ifs <;> simp [multiTierU]; omega
  have hbestU_score : (multiKeyU I s t (bestMultiEdgeU I s t f)).score = I.prefU f := by
    dsimp only [multiKeyU, bestMultiEdgeU]; split_ifs <;> rfl
  have hbestW_score : (multiKeyW I s t (bestMultiEdgeW I s t g)).score = I.prefW g := by
    dsimp only [multiKeyW]; rw [bestMultiEdgeW_swap]; dsimp only [multiKeyU]
    dsimp only [bestMultiEdgeU]; split_ifs <;> rfl
  have hcw_f_of_tier :
      ((multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + s + 4 → I.critWeight f = 0) ∧
      ((multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + 2 →
        I.critWeight f = 1 ∧ f ∈ I.critEdge ∧ I.graph.left f ∈ I.critU) ∧
      ((multiKeyU I s t (bestMultiEdgeU I s t f)).tier = 0 →
        f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW) := by
    dsimp only [multiKeyU, bestMultiEdgeU]
    split_ifs with h1 h2
    · refine ⟨fun h ↦ by simp [multiTierU] at h, fun h ↦ by simp [multiTierU] at h, fun _ ↦ h1⟩
    · refine ⟨fun h ↦ by simp [multiTierU] at h; omega, fun _ ↦ ?_,
        fun h ↦ by simp [multiTierU] at h⟩
      have hnotW : I.graph.right f ∉ I.critW := fun hw ↦ h1 ⟨h2.1, hw⟩
      rw [I.critWeight_eq_ite]; simp [h2.1, h2.2, hnotW]
    · refine ⟨fun _ ↦ ?_, fun h ↦ by simp [multiTierU] at h; omega,
        fun h ↦ by simp [multiTierU] at h⟩
      rw [I.critWeight_eq_ite]
      by_cases hfc : f ∈ I.critEdge
      · have hnotW : I.graph.right f ∉ I.critW := fun hw ↦ h1 ⟨hfc, hw⟩
        have hnotU : I.graph.left f ∉ I.critU := fun hu ↦ h2 ⟨hfc, hu⟩
        simp [hfc, hnotU, hnotW]
      · simp [hfc]
  have hcw_g_of_tier :
      ((multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + t + 4 → I.critWeight g = 0) ∧
      ((multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + 2 →
        I.critWeight g = 1 ∧ g ∈ I.critEdge ∧ I.graph.right g ∈ I.critW) ∧
      ((multiKeyW I s t (bestMultiEdgeW I s t g)).tier = 0 →
        g ∈ I.critEdge ∧ I.graph.left g ∈ I.critU) := by
    dsimp only [multiKeyW]; rw [bestMultiEdgeW_swap]; dsimp only [multiKeyU]
    dsimp only [bestMultiEdgeU]
    split_ifs with h1 h2
    · refine ⟨fun h ↦ by simp [multiTierU] at h, fun h ↦ by simp [multiTierU] at h, fun _ ↦ h1⟩
    · refine ⟨fun h ↦ by simp [multiTierU] at h; omega, fun _ ↦ ?_,
        fun h ↦ by simp [multiTierU] at h⟩
      have hnotU : I.graph.left g ∉ I.critU := fun hu ↦ h1 ⟨h2.1, hu⟩
      have hgw : I.graph.right g ∈ I.critW := h2.2
      rw [I.critWeight_eq_ite]; simp [h2.1, hgw, hnotU]
    · refine ⟨fun _ ↦ ?_, fun h ↦ by simp [multiTierU] at h; omega,
        fun h ↦ by simp [multiTierU] at h⟩
      rw [I.critWeight_eq_ite]
      by_cases hgc : g ∈ I.critEdge
      · have hnotU : I.graph.left g ∉ I.critU := fun hu ↦ h1 ⟨hgc, hu⟩
        have hnotW : I.graph.right g ∉ I.critW := fun hw ↦ h2 ⟨hgc, hw⟩
        simp [hgc, hnotU, hnotW]
      · simp [hgc]
  have hbestU_cases :
      (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = 0 ∨
      (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + 2 ∨
      (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + s + 4 := by
    dsimp only [multiKeyU, bestMultiEdgeU]; split_ifs <;> simp [multiTierU]
  have hbestW_cases :
      (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = 0 ∨
      (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + 2 ∨
      (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + t + 4 := by
    dsimp only [multiKeyW]; rw [bestMultiEdgeW_swap]; dsimp only [multiKeyU]
    dsimp only [bestMultiEdgeU]; split_ifs <;> simp [multiTierU]
  have htU_eq : (multiKeyU I s t e').tier = multiTierU k s t e'.copy := rfl
  have htW_eq : (multiKeyW I s t e').tier = multiTierU k t s e'.copy.swap := rfl
  have hsU_eq : (multiKeyU I s t e').score = multiScoreU I s t e'.edge e'.copy := rfl
  have hsW_eq : (multiKeyW I s t e').score = multiScoreU I.swap t s e'.edge e'.copy.swap := rfl
  rw [htU_eq] at htierU_le hscoreU_ge
  rw [htW_eq] at htierW_le hscoreW_ge
  rw [hsU_eq, hbestU_score] at hscoreU_ge
  rw [hsW_eq, hbestW_score] at hscoreW_ge
  have hval := e'.valid
  cases hc : e'.copy with
  | a =>
    rw [hc] at htierW_le; simp only [MultiCopy.swap, multiTierU] at htierW_le; omega
  | c | zBot | xBot =>
    rw [hc] at htierU_le; simp only [multiTierU] at htierU_le; omega
  | xTop | zTop =>
    rw [hc] at htierW_le; simp only [MultiCopy.swap, multiTierU] at htierW_le; omega
  | xChain i =>
    rw [hc] at hval htierU_le htierW_le
    simp only [multiTierU] at htierU_le
    simp only [MultiCopy.swap, multiTierU] at htierW_le
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + t + 4 := by
      rcases hbestW_cases with h | h | h <;> omega
    have hg0 := hcw_g_of_tier.1 hgt
    rcases hbestU_cases with h | h | h
    · omega
    · have ⟨hf1, _, hfu⟩ := hcw_f_of_tier.2.1 h
      have he2 : I.critWeight e'.edge = 2 := by
        rw [I.critWeight_eq_ite]; simp [hval.1, hval.2, hfl ▸ hfu]
      omega
    · have hf0 := hcw_f_of_tier.1 h
      have he1 : 1 ≤ I.critWeight e'.edge := by
        rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
      omega
  | zChain j =>
    rw [hc] at hval htierU_le htierW_le
    simp only [multiTierU] at htierU_le
    simp only [MultiCopy.swap, multiTierU] at htierW_le
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + s + 4 := by
      rcases hbestU_cases with h | h | h <;> omega
    have hf0 := hcw_f_of_tier.1 hft
    rcases hbestW_cases with h | h | h
    · omega
    · have ⟨hg1, _, hgw⟩ := hcw_g_of_tier.2.1 h
      have he2 : I.critWeight e'.edge = 2 := by
        rw [I.critWeight_eq_ite]; simp [hval.1, hval.2, hgr ▸ hgw]
      omega
    · have hg0 := hcw_g_of_tier.1 h
      have he1 : 1 ≤ I.critWeight e'.edge := by
        rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
      omega
  | b r =>
    rw [hc] at htierU_le htierW_le hscoreU_ge hscoreW_ge
    simp only [multiTierU, MultiCopy.swap, multiScoreU] at htierU_le htierW_le hscoreU_ge hscoreW_ge
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + s + 4 := by omega
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + t + 4 := by omega
    have hf0 := hcw_f_of_tier.1 hft
    have hg0 := hcw_g_of_tier.1 hgt
    exact ⟨by omega, r, by linarith [hscoreU_ge hft.symm], by linarith [hscoreW_ge hgt.symm]⟩
  | y r =>
    rw [hc] at hval htierU_le htierW_le hscoreU_ge hscoreW_ge
    simp only [multiTierU, MultiCopy.swap, multiScoreU] at htierU_le htierW_le hscoreU_ge hscoreW_ge
    have he2 : I.critWeight e'.edge = 2 := by
      rw [I.critWeight_eq_ite]; simp [hval.1, hval.2.1, hval.2.2]
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + 2 := by
      rcases hbestU_cases with h | h | h
      · omega
      · exact h
      · have hf0 := hcw_f_of_tier.1 h
        rcases hbestW_cases with hw | hw | hw
        · omega
        · have ⟨hg1, _, _⟩ := hcw_g_of_tier.2.1 hw; omega
        · have hg0 := hcw_g_of_tier.1 hw; omega
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + 2 := by
      rcases hbestW_cases with h | h | h
      · omega
      · exact h
      · have hg0 := hcw_g_of_tier.1 h
        have ⟨hf1, _, _⟩ := hcw_f_of_tier.2.1 hft; omega
    have ⟨hf1, _, _⟩ := hcw_f_of_tier.2.1 hft
    have ⟨hg1, _, _⟩ := hcw_g_of_tier.2.1 hgt
    exact ⟨by omega, r, by linarith [hscoreU_ge hft.symm], by linarith [hscoreW_ge hgt.symm]⟩
  | xHi r =>
    rw [hc] at hval htierW_le hscoreU_ge hscoreW_ge
    simp only [multiTierU, MultiCopy.swap, multiScoreU] at htierW_le hscoreU_ge hscoreW_ge
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + t + 4 := by omega
    have hg0 := hcw_g_of_tier.1 hgt
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = 0 := by
      rcases hbestU_cases with h | h | h
      · exact h
      · have ⟨hf1, _, hfu⟩ := hcw_f_of_tier.2.1 h
        have he2 : I.critWeight e'.edge = 2 := by
          rw [I.critWeight_eq_ite]; simp [hval.1, hval.2, hfl ▸ hfu]
        omega
      · have hf0 := hcw_f_of_tier.1 h
        have he1 : 1 ≤ I.critWeight e'.edge := by
          rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
        omega
    have ⟨hfc, hfw⟩ := hcw_f_of_tier.2.2 hft
    have heq_cw : I.critWeight e'.edge = I.critWeight f := by
      rw [I.critWeight_eq_ite, I.critWeight_eq_ite, hfl]
      simp [hval.1, hval.2, hfc, hfw]
    exact ⟨by omega, r, by linarith [hscoreU_ge hft.symm], by linarith [hscoreW_ge hgt.symm]⟩
  | xMid r =>
    rw [hc] at hval htierU_le htierW_le hscoreU_ge hscoreW_ge
    simp only [multiTierU, MultiCopy.swap, multiScoreU] at htierU_le htierW_le hscoreU_ge hscoreW_ge
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + s + 4 := by omega
    have hf0 := hcw_f_of_tier.1 hft
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + 2 := by
      rcases hbestW_cases with h | h | h
      · omega
      · exact h
      · have hg0 := hcw_g_of_tier.1 h
        have he1 : 1 ≤ I.critWeight e'.edge := by
          rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
        omega
    have ⟨hg1, _, _⟩ := hcw_g_of_tier.2.1 hgt
    have he1 : 1 ≤ I.critWeight e'.edge := by
      rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
    exact ⟨by omega, r, by linarith [hscoreU_ge hft.symm], by linarith [hscoreW_ge hgt.symm]⟩
  | zMid r =>
    rw [hc] at hval htierU_le hscoreU_ge hscoreW_ge
    simp only [multiTierU, MultiCopy.swap, multiScoreU] at htierU_le hscoreU_ge hscoreW_ge
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + s + 4 := by omega
    have hf0 := hcw_f_of_tier.1 hft
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = 0 := by
      rcases hbestW_cases with h | h | h
      · exact h
      · have ⟨hg1, _, hgw⟩ := hcw_g_of_tier.2.1 h
        have he2 : I.critWeight e'.edge = 2 := by
          rw [I.critWeight_eq_ite]; simp [hval.1, hval.2, hgr ▸ hgw]
        omega
      · have hg0 := hcw_g_of_tier.1 h
        have he1 : 1 ≤ I.critWeight e'.edge := by
          rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
        omega
    have ⟨hgc, hgu⟩ := hcw_g_of_tier.2.2 hgt
    have heq_cw : I.critWeight e'.edge = I.critWeight g := by
      rw [I.critWeight_eq_ite, I.critWeight_eq_ite, hgr]
      simp [hval.1, hval.2, hgc, hgu]
    exact ⟨by omega, r, by linarith [hscoreU_ge hft.symm], by linarith [hscoreW_ge hgt.symm]⟩
  | zHi r =>
    rw [hc] at hval htierU_le htierW_le hscoreU_ge hscoreW_ge
    simp only [multiTierU, MultiCopy.swap, multiScoreU] at htierU_le htierW_le hscoreU_ge hscoreW_ge
    have hgt : (multiKeyW I s t (bestMultiEdgeW I s t g)).tier = s + t + 4 := by omega
    have hg0 := hcw_g_of_tier.1 hgt
    have hft : (multiKeyU I s t (bestMultiEdgeU I s t f)).tier = t + 2 := by
      rcases hbestU_cases with h | h | h
      · omega
      · exact h
      · have hf0 := hcw_f_of_tier.1 h
        have he1 : 1 ≤ I.critWeight e'.edge := by
          rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
        omega
    have ⟨hf1, _, _⟩ := hcw_f_of_tier.2.1 hft
    have he1 : 1 ≤ I.critWeight e'.edge := by
      rw [I.critWeight_eq_ite]; simp [hval.1, hval.2]
    exact ⟨by omega, r, by linarith [hscoreU_ge hft.symm], by linarith [hscoreW_ge hgt.symm]⟩

end Papers.arxiv_2304_02558

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

/-!
# Semigraph Edges (Ordered Vertex Tuples Modulo Reversal)

This module defines `SemigraphEdge V`, representing ordered tuples `(v₁, v₂, ..., vₚ)` of at least
two distinct vertices identified with their reversals `(vₚ, ..., v₂, v₁)` (Definition 1.1,
Condition 2 in Pralhad M. Shinde, *Laplacian Spectra of Semigraphs*, `arXiv:2307.03209`), together
with vertex membership, edge length, end/middle vertex predicates, path distance `d_e(u, v)`, and
consecutive adjacency.
-/

namespace Papers.arxiv_2307_03209

public section

/-- A raw ordered edge on vertex type `V`: a duplicate-free list of length at least `2`. -/
abbrev RawEdge (V : Type*) := { l : List V // 2 ≤ l.length ∧ l.Nodup }

/-- Reversal equivalence on raw edges: two ordered tuples represent the same semigraph edge iff
they are equal or reverses of each other. -/
@[expose] def rawEdgeRel (V : Type*) (a b : RawEdge V) : Prop :=
  a.1 = b.1 ∨ a.1 = b.1.reverse

lemma rawEdgeRel_iff {V : Type*} (a b : RawEdge V) :
    rawEdgeRel V a b ↔ a.1 = b.1 ∨ a.1 = b.1.reverse :=
  Iff.rfl

lemma rawEdgeRel_equivalence (V : Type*) : Equivalence (rawEdgeRel V) where
  refl _ := Or.inl rfl
  symm := fun
    | Or.inl h => Or.inl h.symm
    | Or.inr h => Or.inr (by rw [h, List.reverse_reverse])
  trans := fun
    | Or.inl h₁, Or.inl h₂ => Or.inl (h₁.trans h₂)
    | Or.inl h₁, Or.inr h₂ => Or.inr (h₁.trans h₂)
    | Or.inr h₁, Or.inl h₂ => Or.inr (by rw [h₁, h₂])
    | Or.inr h₁, Or.inr h₂ => Or.inl (by rw [h₁, h₂, List.reverse_reverse])

/-- Setoid identifying ordered vertex tuples up to reversal. -/
@[expose] def rawEdgeSetoid (V : Type*) : Setoid (RawEdge V) where
  r := rawEdgeRel V
  iseqv := rawEdgeRel_equivalence V

/-- A semigraph edge on vertex type `V`: an ordered tuple of at least two distinct vertices
identified with its reversal. -/
@[expose] def SemigraphEdge (V : Type*) := Quotient (rawEdgeSetoid V)

namespace SemigraphEdge

variable {V : Type*}

/-- Construct a semigraph edge from a duplicate-free list of length at least `2`. -/
@[expose] def mk (l : List V) (hlen : 2 ≤ l.length) (hnodup : l.Nodup) : SemigraphEdge V :=
  Quotient.mk (rawEdgeSetoid V) ⟨l, hlen, hnodup⟩

lemma mk_eq_mk_iff {l₁ l₂ : List V} {h₁ : 2 ≤ l₁.length} {hn₁ : l₁.Nodup}
    {h₂ : 2 ≤ l₂.length} {hn₂ : l₂.Nodup} :
    mk l₁ h₁ hn₁ = mk l₂ h₂ hn₂ ↔ l₁ = l₂ ∨ l₁ = l₂.reverse :=
  Quotient.eq (r := rawEdgeSetoid V)

@[simp]
lemma mk_reverse (l : List V) (hlen : 2 ≤ l.length) (hnodup : l.Nodup) :
    mk l.reverse (by simpa using hlen) (by simpa using hnodup) = mk l hlen hnodup :=
  mk_eq_mk_iff.mpr (Or.inr rfl)

instance [DecidableEq V] : DecidableEq (SemigraphEdge V) :=
  @Quotient.decidableEq _ (rawEdgeSetoid V) fun a b ↦
    inferInstanceAs (Decidable (a.1 = b.1 ∨ a.1 = b.1.reverse))

/-- Induction principle for `SemigraphEdge V`. -/
@[elab_as_elim]
lemma ind {motive : SemigraphEdge V → Prop}
    (h : ∀ (l : List V) (hlen : 2 ≤ l.length) (hnodup : l.Nodup), motive (mk l hlen hnodup))
    (e : SemigraphEdge V) : motive e :=
  Quotient.ind (fun ⟨l, hl, hn⟩ ↦ h l hl hn) e

/-- Vertex membership in a semigraph edge. -/
def Mem (v : V) (e : SemigraphEdge V) : Prop :=
  Quotient.lift (fun a : RawEdge V ↦ v ∈ a.1) (fun a b h ↦ by
    rcases h with h | h <;> simp [h]) e

instance : Membership V (SemigraphEdge V) := ⟨fun e v ↦ Mem v e⟩

@[simp]
lemma mem_mk {v : V} {l : List V} {hl : 2 ≤ l.length} {hn : l.Nodup} :
    v ∈ mk l hl hn ↔ v ∈ l := by
  rfl

instance [DecidableEq V] (v : V) (e : SemigraphEdge V) : Decidable (v ∈ e) :=
  Quotient.recOnSubsingleton e (fun a ↦ inferInstanceAs (Decidable (v ∈ a.1)))

/-- Number of vertices in a semigraph edge. -/
def length (e : SemigraphEdge V) : ℕ :=
  Quotient.lift (fun a : RawEdge V ↦ a.1.length) (fun a b h ↦ by
    rcases h with h | h <;> simp [h]) e

@[simp]
lemma length_mk (l : List V) (hl : 2 ≤ l.length) (hn : l.Nodup) :
    (mk l hl hn).length = l.length := by
  rfl

lemma two_le_length (e : SemigraphEdge V) : 2 ≤ e.length := by
  induction e using SemigraphEdge.ind with
  | h l hl hn => simpa using hl

/-- The finite set of vertices belonging to a semigraph edge. -/
def toFinset [DecidableEq V] (e : SemigraphEdge V) : Finset V :=
  Quotient.lift (fun a : RawEdge V ↦ a.1.toFinset) (fun a b h ↦ by
    rcases h with h | h
    · simp [h]
    · ext x; simp [h]) e

@[simp]
lemma toFinset_mk [DecidableEq V] (l : List V) (hl : 2 ≤ l.length) (hn : l.Nodup) :
    (mk l hl hn).toFinset = l.toFinset := by
  rfl

@[simp]
lemma mem_toFinset [DecidableEq V] {v : V} {e : SemigraphEdge V} :
    v ∈ e.toFinset ↔ v ∈ e := by
  induction e using SemigraphEdge.ind with
  | h l hl hn => simp [List.mem_toFinset]

lemma card_toFinset [DecidableEq V] (e : SemigraphEdge V) :
    e.toFinset.card = e.length := by
  induction e using SemigraphEdge.ind with
  | h l hl hn => simp [List.toFinset_card_of_nodup hn]

lemma raw_head_ne_nil (a : RawEdge V) : a.1 ≠ [] := by
  intro h; have := a.2.1; simp [h] at this

/-- Predicate that `v` is an end vertex (`v₁` or `vₚ`) of a semigraph edge `e`. -/
def IsEnd (e : SemigraphEdge V) (v : V) : Prop :=
  Quotient.lift
    (fun a : RawEdge V ↦ v = a.1.head (raw_head_ne_nil a) ∨ v = a.1.getLast (raw_head_ne_nil a))
    (fun a b h ↦ by
      rcases h with h | h
      · have : a = b := Subtype.ext h
        subst this; rfl
      · apply propext
        have hhead : a.1.head (raw_head_ne_nil a) = b.1.getLast (raw_head_ne_nil b) := by
          simp [h, List.head_reverse]
        have hlast : a.1.getLast (raw_head_ne_nil a) = b.1.head (raw_head_ne_nil b) := by
          simp [h, List.getLast_reverse]
        rw [hhead, hlast, or_comm]) e

@[simp]
lemma isEnd_mk {l : List V} {hl : 2 ≤ l.length} {hn : l.Nodup} {v : V} :
    (mk l hl hn).IsEnd v ↔
      v = l.head (by intro h; simp [h] at hl) ∨ v = l.getLast (by intro h; simp [h] at hl) := by
  rfl

instance [DecidableEq V] (e : SemigraphEdge V) (v : V) : Decidable (e.IsEnd v) :=
  Quotient.recOnSubsingleton e (fun a ↦
    inferInstanceAs (Decidable
      (v = a.1.head (raw_head_ne_nil a) ∨ v = a.1.getLast (raw_head_ne_nil a))))

lemma IsEnd.mem {e : SemigraphEdge V} {v : V} (hv : e.IsEnd v) : v ∈ e := by
  induction e using SemigraphEdge.ind with
  | h l hl hn =>
    rcases isEnd_mk.mp hv with rfl | rfl
    · exact mem_mk.mpr (List.head_mem _)
    · exact mem_mk.mpr (List.getLast_mem _)

/-- Predicate that `v` is a middle vertex (`v₂, ..., v_{p-1}`) of a semigraph edge `e`. -/
def IsMiddle (e : SemigraphEdge V) (v : V) : Prop :=
  v ∈ e ∧ ¬ e.IsEnd v

lemma isMiddle_iff (e : SemigraphEdge V) (v : V) :
    e.IsMiddle v ↔ v ∈ e ∧ ¬ e.IsEnd v := by
  rfl

instance [DecidableEq V] (e : SemigraphEdge V) (v : V) : Decidable (e.IsMiddle v) :=
  inferInstanceAs (Decidable (v ∈ e ∧ ¬ e.IsEnd v))

lemma IsMiddle.mem {e : SemigraphEdge V} {v : V} (hv : e.IsMiddle v) : v ∈ e := hv.1

lemma IsMiddle.not_isEnd {e : SemigraphEdge V} {v : V} (hv : e.IsMiddle v) : ¬ e.IsEnd v := hv.2

lemma isEnd_of_length_two {e : SemigraphEdge V} (hl : e.length = 2) {v : V} (hv : v ∈ e) :
    e.IsEnd v := by
  induction e using SemigraphEdge.ind with
  | h l hlen hn =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all [isEnd_mk, mem_mk]

lemma not_isMiddle_of_length_two {e : SemigraphEdge V} (hl : e.length = 2) (v : V) :
    ¬ e.IsMiddle v :=
  fun hm ↦ hm.2 (isEnd_of_length_two hl hm.1)

private lemma list_idxOf_reverse [DecidableEq V] {l : List V} (hn : l.Nodup) {v : V}
    (hv : v ∈ l) : l.reverse.idxOf v = l.length - 1 - l.idxOf v := by
  have hlt : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
  have hlt' : l.length - 1 - l.idxOf v < l.reverse.length := by
    rw [List.length_reverse]; omega
  have hget : l.reverse[l.length - 1 - l.idxOf v]'hlt' = v := by
    rw [List.getElem_reverse]
    have hidx : l.length - 1 - (l.length - 1 - l.idxOf v) = l.idxOf v := by omega
    simp [hidx]
  have hnodup_rev : l.reverse.Nodup := List.nodup_reverse.mpr hn
  have h := List.Nodup.idxOf_getElem hnodup_rev (l.length - 1 - l.idxOf v) hlt'
  rw [hget] at h
  exact h

private lemma listDist_reverse [DecidableEq V] {l : List V} (hn : l.Nodup) (u v : V) :
    (if u ∈ l.reverse ∧ v ∈ l.reverse then
      ((l.reverse.idxOf u : ℤ) - (l.reverse.idxOf v : ℤ)).natAbs else 0) =
    (if u ∈ l ∧ v ∈ l then ((l.idxOf u : ℤ) - (l.idxOf v : ℤ)).natAbs else 0) := by
  by_cases huv : u ∈ l ∧ v ∈ l
  · rcases huv with ⟨hu, hv⟩
    have hu' : u ∈ l.reverse := List.mem_reverse.mpr hu
    have hv' : v ∈ l.reverse := List.mem_reverse.mpr hv
    simp only [hu, hv, hu', hv', and_self, ↓reduceIte]
    rw [list_idxOf_reverse hn hu, list_idxOf_reverse hn hv]
    have hlu : l.idxOf u < l.length := List.idxOf_lt_length_iff.mpr hu
    have hlv : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
    have hcast :
        (((l.length - 1 - l.idxOf u : ℕ) : ℤ) - ((l.length - 1 - l.idxOf v : ℕ) : ℤ)) =
        -(((l.idxOf u : ℤ) - (l.idxOf v : ℤ))) := by omega
    rw [hcast, Int.natAbs_neg]
  · simp [huv]

/-- Distance `d_e(u, v)` between vertices `u` and `v` along the path skeleton of edge `e`
(`0` if either vertex does not lie in `e` or `u = v`). -/
def edgeDist [DecidableEq V] (e : SemigraphEdge V) (u v : V) : ℕ :=
  Quotient.lift
    (fun a : RawEdge V ↦
      if u ∈ a.1 ∧ v ∈ a.1 then ((a.1.idxOf u : ℤ) - (a.1.idxOf v : ℤ)).natAbs else 0)
    (fun a b h ↦ by
      rcases h with h | h
      · have : a = b := Subtype.ext h
        subst this; rfl
      · rw [h]; exact listDist_reverse b.2.2 u v) e

@[simp]
lemma edgeDist_mk [DecidableEq V] (l : List V) (hl : 2 ≤ l.length) (hn : l.Nodup) (u v : V) :
    (mk l hl hn).edgeDist u v =
      if u ∈ l ∧ v ∈ l then ((l.idxOf u : ℤ) - (l.idxOf v : ℤ)).natAbs else 0 := by
  rfl

lemma edgeDist_symm [DecidableEq V] (e : SemigraphEdge V) (u v : V) :
    e.edgeDist u v = e.edgeDist v u := by
  induction e using SemigraphEdge.ind with
  | h l hl hn =>
    simp only [edgeDist_mk]
    by_cases huv : u ∈ l ∧ v ∈ l
    · simp only [huv.1, huv.2, and_self, ↓reduceIte]
      have hneg : ((l.idxOf u : ℤ) - (l.idxOf v : ℤ)) = -((l.idxOf v : ℤ) - (l.idxOf u : ℤ)) := by
        omega
      rw [hneg, Int.natAbs_neg]
    · have hvu : ¬ (v ∈ l ∧ u ∈ l) := fun h ↦ huv ⟨h.2, h.1⟩
      simp [huv, hvu]

@[simp]
lemma edgeDist_self [DecidableEq V] (e : SemigraphEdge V) (u : V) :
    e.edgeDist u u = 0 := by
  induction e using SemigraphEdge.ind with
  | h l hl hn => simp [edgeDist_mk]

lemma edgeDist_pos_iff [DecidableEq V] {e : SemigraphEdge V} {u v : V} :
    0 < e.edgeDist u v ↔ u ∈ e ∧ v ∈ e ∧ u ≠ v := by
  induction e using SemigraphEdge.ind with
  | h l hl hn =>
    simp only [edgeDist_mk, mem_mk]
    by_cases huv : u ∈ l ∧ v ∈ l
    · simp only [huv, ↓reduceIte, Int.natAbs_pos, true_and]
      constructor
      · intro hne heq
        exact hne (by subst heq; omega)
      · intro hne heq
        have heq_nat : l.idxOf u = l.idxOf v := by omega
        have hu := List.idxOf_lt_length_iff.mpr huv.1
        have hv := List.idxOf_lt_length_iff.mpr huv.2
        have hget : l[l.idxOf u]'hu = l[l.idxOf v]'hv := by simp [heq_nat]
        simp only [List.getElem_idxOf] at hget
        exact hne hget
    · simp only [huv, ↓reduceIte, lt_self_iff_false, false_iff]
      tauto

lemma edgeDist_eq_one_of_length_two [DecidableEq V] {e : SemigraphEdge V} (hl : e.length = 2)
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) :
    e.edgeDist u v = 1 := by
  induction e using SemigraphEdge.ind with
  | h l hlen hn =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hl
    · simp at hl
    · simp only [mem_mk, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      have hab : a ≠ b := by
        intro h; subst h; simp at hn
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · simp [edgeDist_mk, hab]
      · simp [edgeDist_mk, hab]
      · exact absurd rfl hne
    · simp at hl

/-- Two vertices are consecutively adjacent in `e` iff their distance along `e` is `1`. -/
def ConsecAdj [DecidableEq V] (e : SemigraphEdge V) (u v : V) : Prop :=
  e.edgeDist u v = 1

lemma consecAdj_iff [DecidableEq V] (e : SemigraphEdge V) (u v : V) :
    e.ConsecAdj u v ↔ e.edgeDist u v = 1 := by
  rfl

instance [DecidableEq V] (e : SemigraphEdge V) (u v : V) : Decidable (e.ConsecAdj u v) :=
  inferInstanceAs (Decidable (e.edgeDist u v = 1))

lemma ConsecAdj.symm [DecidableEq V] {e : SemigraphEdge V} {u v : V} (h : e.ConsecAdj u v) :
    e.ConsecAdj v u := by
  simpa [consecAdj_iff, edgeDist_symm] using h

lemma ConsecAdj.mem_left [DecidableEq V] {e : SemigraphEdge V} {u v : V} (h : e.ConsecAdj u v) :
    u ∈ e :=
  (edgeDist_pos_iff.mp (by rw [consecAdj_iff] at h; rw [h]; decide)).1

lemma ConsecAdj.mem_right [DecidableEq V] {e : SemigraphEdge V} {u v : V} (h : e.ConsecAdj u v) :
    v ∈ e :=
  (edgeDist_pos_iff.mp (by rw [consecAdj_iff] at h; rw [h]; decide)).2.1

lemma ConsecAdj.ne [DecidableEq V] {e : SemigraphEdge V} {u v : V} (h : e.ConsecAdj u v) :
    u ≠ v :=
  (edgeDist_pos_iff.mp (by rw [consecAdj_iff] at h; rw [h]; decide)).2.2

end SemigraphEdge

end

end Papers.arxiv_2307_03209

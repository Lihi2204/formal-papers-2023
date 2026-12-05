module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.PolyTimeCombinators
public import Papers.arxiv_2311_17010.WeightedMatchingDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Papers.arxiv_2311_17010.WeightedMatchingInv

/-!
# Encodings and List-Indexing Helpers for Edmonds' Weighted Matching

Provides documented `Turing.MultiTapeTM` encodings (`encBlossom`, `encEdmondsState`), field
projection and constructor polynomial-time certificates, encoding-length bounds, and shared
`List.set`/`List.getD` helpers used across `PolyTimeMatchingStepsA`, `PolyTimeMatchingStepsB`,
and `PolyTimeMatching`.

## Main definitions

* `Papers.arxiv_2311_17010.encBlossom`, `Papers.arxiv_2311_17010.encEdmondsState`: framed tuple
  encodings for `Blossom` and `EdmondsState`.

## Main results

* `Papers.arxiv_2311_17010.encBlossom_mk_polyTime`, `encEdmondsState_mk_polyTime`, and field
  projection/length lemmas.
* `Papers.arxiv_2311_17010.mem_set_or`, `getD_eq_default_of_le`, `getD_mem_or_default`,
  `length_encBlossom_rotate`, `length_encList_set_eq_of_eq`, `computableInPolyTime_listGetDSelf`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### `Blossom` Encoding and Projection / Constructor Rules -/

/-- Tuple encoding for the fields of `Blossom`. -/
abbrev encBlossomFields :
    (List ℕ × List (ℕ × ℕ) × List ℕ × ℤ × Bool) ↪ List Bool :=
  encPair (encList encUnary)
    (encPair encEdgeList (encPair (encList encUnary) (encPair encIntBin encBool)))

/-- Encoding of `Blossom` as the framed tuple of its fields. -/
@[expose] def encBlossom : Blossom ↪ List Bool :=
  (⟨fun B => (B.subs, B.edges, B.verts, B.dual, B.active), fun B₁ B₂ h => by
    cases B₁; cases B₂; simp_all⟩ :
    Blossom ↪ List ℕ × List (ℕ × ℕ) × List ℕ × ℤ × Bool).trans encBlossomFields

/-- Unfolding lemma for `encBlossom`. -/
theorem encBlossom_apply (B : Blossom) :
    encBlossom B = encBlossomFields (B.subs, B.edges, B.verts, B.dual, B.active) := rfl

theorem encBlossom_length_eq (B : Blossom) :
    (encBlossom B).length =
      2 * (encList encUnary B.subs).length + 1 +
        (2 * (encEdgeList B.edges).length + 1 +
          (2 * (encList encUnary B.verts).length + 1 +
            (2 * (encIntBin B.dual).length + 1 + (encBool B.active).length))) := by
  simp only [encBlossom_apply, encBlossomFields, length_encPair]

/-- Polynomial-time unpacking of a `Blossom` into its field tuple. -/
theorem encBlossom_fields_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Blossom}
    (hf : ComputableInPolyTime f encIn encBlossom) :
    ComputableInPolyTime (fun x => ((f x).subs, (f x).edges, (f x).verts, (f x).dual, (f x).active))
      encIn encBlossomFields :=
  ComputableInPolyTime.of_enc_eq hf fun _ => rfl

/-- Polynomial-time projection `Blossom.subs`. -/
theorem encBlossom_subs_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Blossom}
    (hf : ComputableInPolyTime f encIn encBlossom) :
    ComputableInPolyTime (fun x => (f x).subs) encIn (encList encUnary) :=
  (encBlossom_fields_polyTime hf).fst'

/-- Polynomial-time projection `Blossom.edges`. -/
theorem encBlossom_edges_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Blossom}
    (hf : ComputableInPolyTime f encIn encBlossom) :
    ComputableInPolyTime (fun x => (f x).edges) encIn encEdgeList :=
  (encBlossom_fields_polyTime hf).snd'.fst'

/-- Polynomial-time projection `Blossom.verts`. -/
theorem encBlossom_verts_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Blossom}
    (hf : ComputableInPolyTime f encIn encBlossom) :
    ComputableInPolyTime (fun x => (f x).verts) encIn (encList encUnary) :=
  (encBlossom_fields_polyTime hf).snd'.snd'.fst'

/-- Polynomial-time projection `Blossom.dual`. -/
theorem encBlossom_dual_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Blossom}
    (hf : ComputableInPolyTime f encIn encBlossom) :
    ComputableInPolyTime (fun x => (f x).dual) encIn encIntBin :=
  (encBlossom_fields_polyTime hf).snd'.snd'.snd'.fst'

/-- Polynomial-time projection `Blossom.active`. -/
theorem encBlossom_active_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Blossom}
    (hf : ComputableInPolyTime f encIn encBlossom) :
    ComputableInPolyTime (fun x => (f x).active) encIn encBool :=
  (encBlossom_fields_polyTime hf).snd'.snd'.snd'.snd'

/-- Polynomial-time constructor `Blossom.mk`. -/
theorem encBlossom_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {subs : γ → List ℕ} {edges : γ → List (ℕ × ℕ)} {verts : γ → List ℕ}
    {dual : γ → ℤ} {active : γ → Bool}
    (h1 : ComputableInPolyTime subs encIn (encList encUnary))
    (h2 : ComputableInPolyTime edges encIn encEdgeList)
    (h3 : ComputableInPolyTime verts encIn (encList encUnary))
    (h4 : ComputableInPolyTime dual encIn encIntBin)
    (h5 : ComputableInPolyTime active encIn encBool) :
    ComputableInPolyTime (fun x => Blossom.mk (subs x) (edges x) (verts x) (dual x) (active x))
      encIn encBlossom :=
  ComputableInPolyTime.of_enc_eq (h1.prod (h2.prod (h3.prod (h4.prod h5)))) fun _ => rfl

/-- Field length bound for `Blossom.subs`. -/
theorem encBlossom_subs_length_le (B : Blossom) :
    (encList encUnary B.subs).length ≤ (encBlossom B).length := by
  simp only [encBlossom_apply, encBlossomFields, length_encPair]; omega

/-- Field length bound for `Blossom.edges`. -/
theorem encBlossom_edges_length_le (B : Blossom) :
    (encEdgeList B.edges).length ≤ (encBlossom B).length := by
  simp only [encBlossom_apply, encBlossomFields, length_encPair]; omega

/-- Field length bound for `Blossom.verts`. -/
theorem encBlossom_verts_length_le (B : Blossom) :
    (encList encUnary B.verts).length ≤ (encBlossom B).length := by
  simp only [encBlossom_apply, encBlossomFields, length_encPair]; omega

/-- Field length bound for `Blossom.dual`. -/
theorem encBlossom_dual_length_le (B : Blossom) :
    (encIntBin B.dual).length ≤ (encBlossom B).length := by
  simp only [encBlossom_apply, encBlossomFields, length_encPair]; omega

/-! ### `EdmondsState` Encoding and Projection / Constructor Rules -/

/-- Tuple encoding for the fields of `EdmondsState`. -/
abbrev encEdmondsStateFields :
    (List (Option ℕ) × List ℤ × List Blossom × List ℕ × List ℕ ×
      List (Option (ℕ × ℕ)) × Bool) ↪ List Bool :=
  encPair (encList (encOption encUnary))
    (encPair (encList encIntBin)
      (encPair (encList encBlossom)
        (encPair (encList encUnary)
          (encPair (encList encUnary)
            (encPair (encList (encOption encEdge)) encBool)))))

/-- Encoding of `EdmondsState` as the framed tuple of its fields. -/
@[expose] def encEdmondsState : EdmondsState ↪ List Bool :=
  (⟨fun s => (s.mate, s.y, s.blossoms, s.top, s.label, s.treeEdge, s.augmented),
    fun s₁ s₂ h => by cases s₁; cases s₂; simp_all⟩ :
    EdmondsState ↪ List (Option ℕ) × List ℤ × List Blossom × List ℕ × List ℕ ×
      List (Option (ℕ × ℕ)) × Bool).trans encEdmondsStateFields

/-- Unfolding lemma for `encEdmondsState`. -/
theorem encEdmondsState_apply (s : EdmondsState) :
    encEdmondsState s =
      encEdmondsStateFields (s.mate, s.y, s.blossoms, s.top, s.label, s.treeEdge, s.augmented) :=
  rfl

theorem encEdmondsState_length_eq (s : EdmondsState) :
    (encEdmondsState s).length =
      2 * (encList (encOption encUnary) s.mate).length + 1 +
        (2 * (encList encIntBin s.y).length + 1 +
          (2 * (encList encBlossom s.blossoms).length + 1 +
            (2 * (encList encUnary s.top).length + 1 +
              (2 * (encList encUnary s.label).length + 1 +
                (2 * (encList (encOption encEdge) s.treeEdge).length + 1 +
                  (encBool s.augmented).length))))) := by
  simp only [encEdmondsState_apply, encEdmondsStateFields, length_encPair]

/-- Polynomial-time unpacking of an `EdmondsState` into its field tuple. -/
theorem encEdmondsState_fields_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x =>
      ((f x).mate, (f x).y, (f x).blossoms, (f x).top, (f x).label, (f x).treeEdge,
        (f x).augmented))
      encIn encEdmondsStateFields :=
  ComputableInPolyTime.of_enc_eq hf fun _ => rfl

/-- Polynomial-time projection `EdmondsState.mate`. -/
theorem encEdmondsState_mate_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).mate) encIn (encList (encOption encUnary)) :=
  (encEdmondsState_fields_polyTime hf).fst'

/-- Polynomial-time projection `EdmondsState.y`. -/
theorem encEdmondsState_y_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).y) encIn (encList encIntBin) :=
  (encEdmondsState_fields_polyTime hf).snd'.fst'

/-- Polynomial-time projection `EdmondsState.blossoms`. -/
theorem encEdmondsState_blossoms_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).blossoms) encIn (encList encBlossom) :=
  (encEdmondsState_fields_polyTime hf).snd'.snd'.fst'

/-- Polynomial-time projection `EdmondsState.top`. -/
theorem encEdmondsState_top_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).top) encIn (encList encUnary) :=
  (encEdmondsState_fields_polyTime hf).snd'.snd'.snd'.fst'

/-- Polynomial-time projection `EdmondsState.label`. -/
theorem encEdmondsState_label_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).label) encIn (encList encUnary) :=
  (encEdmondsState_fields_polyTime hf).snd'.snd'.snd'.snd'.fst'

/-- Polynomial-time projection `EdmondsState.treeEdge`. -/
theorem encEdmondsState_treeEdge_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).treeEdge) encIn (encList (encOption encEdge)) :=
  (encEdmondsState_fields_polyTime hf).snd'.snd'.snd'.snd'.snd'.fst'

/-- Polynomial-time projection `EdmondsState.augmented`. -/
theorem encEdmondsState_augmented_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → EdmondsState} (hf : ComputableInPolyTime f encIn encEdmondsState) :
    ComputableInPolyTime (fun x => (f x).augmented) encIn encBool :=
  (encEdmondsState_fields_polyTime hf).snd'.snd'.snd'.snd'.snd'.snd'

/-- Polynomial-time constructor `EdmondsState.mk`. -/
theorem encEdmondsState_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {mate : γ → List (Option ℕ)} {y : γ → List ℤ} {blossoms : γ → List Blossom}
    {top : γ → List ℕ} {label : γ → List ℕ} {treeEdge : γ → List (Option (ℕ × ℕ))}
    {augmented : γ → Bool}
    (h1 : ComputableInPolyTime mate encIn (encList (encOption encUnary)))
    (h2 : ComputableInPolyTime y encIn (encList encIntBin))
    (h3 : ComputableInPolyTime blossoms encIn (encList encBlossom))
    (h4 : ComputableInPolyTime top encIn (encList encUnary))
    (h5 : ComputableInPolyTime label encIn (encList encUnary))
    (h6 : ComputableInPolyTime treeEdge encIn (encList (encOption encEdge)))
    (h7 : ComputableInPolyTime augmented encIn encBool) :
    ComputableInPolyTime (fun x =>
      EdmondsState.mk (mate x) (y x) (blossoms x) (top x) (label x) (treeEdge x) (augmented x))
      encIn encEdmondsState :=
  ComputableInPolyTime.of_enc_eq
    (h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod h7)))))) fun _ => rfl

/-- Field length bound for `EdmondsState.y`. -/
theorem encEdmondsState_y_length_le (s : EdmondsState) :
    (encList encIntBin s.y).length ≤ (encEdmondsState s).length := by
  simp only [encEdmondsState_apply, encEdmondsStateFields, length_encPair]; omega

/-- Field length bound for `EdmondsState.blossoms`. -/
theorem encEdmondsState_blossoms_length_le (s : EdmondsState) :
    (encList encBlossom s.blossoms).length ≤ (encEdmondsState s).length := by
  simp only [encEdmondsState_apply, encEdmondsStateFields, length_encPair]; omega

/-- Field length bound for `EdmondsState.treeEdge`. -/
theorem encEdmondsState_treeEdge_length_le (s : EdmondsState) :
    (encList (encOption encEdge) s.treeEdge).length ≤ (encEdmondsState s).length := by
  simp only [encEdmondsState_apply, encEdmondsStateFields, length_encPair]; omega

/-! ### Shared `List.set`, `List.getD`, and Rotation Length Helpers -/

/-- Any element of `l.set i v` either belonged to `l` or equals `v`. -/
theorem mem_set_or {α : Type*} {l : List α} {i : ℕ} {v x : α} (hx : x ∈ l.set i v) :
    x ∈ l ∨ x = v := by
  induction l generalizing i with
  | nil => simp at hx
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a ht)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact Or.inl List.mem_cons_self
      · rcases ih ht with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem a h1)
        · exact Or.inr h2

/-- Out-of-bounds `List.getD` returns the fallback `d`. -/
theorem getD_eq_default_of_le {α : Type*} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- Every `l.getD i d` either belongs to `l` or equals `d`. -/
theorem getD_mem_or_default {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases h : i < l.length
  · left; rw [getD_eq_getElem_of_lt _ _ _ h]; exact List.getElem_mem _
  · right; exact getD_eq_default_of_le l i d (Nat.le_of_not_lt h)

/-- Rotating `B.subs` and `B.edges` preserves `(encBlossom B).length`. -/
theorem length_encBlossom_rotate (B : Blossom) (j : ℕ) :
    (encBlossom { B with subs := rotateLeft B.subs j, edges := rotateLeft B.edges j }).length =
      (encBlossom B).length := by
  simp only [encBlossom_apply, encBlossomFields, length_encPair, length_encList_rotateLeft]

/-- Replacing an element by another of equal encoded length preserves `encList` length. -/
theorem length_encList_set_eq_of_eq {α : Type} (encA : α ↪ List Bool) (l : List α)
    (i : ℕ) (v : α) (h : ∀ hi : i < l.length, (encA v).length = (encA l[i]).length) :
    (encList encA (l.set i v)).length = (encList encA l).length := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, encList_cons, List.length_append, length_frame]
      have h0 := h (by simp); simp only [List.getElem_cons_zero] at h0; omega
    | succ k =>
      simp only [List.set_cons_succ, encList_cons, List.length_append]
      rw [ih k (fun hk => h (by simp; omega))]

/-- Self-fallback list lookup `fun x => (l x).getD (i x) (i x)` is computable in polynomial
time. -/
theorem computableInPolyTime_listGetDSelf {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {i : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) (i x)) encIn encUnary := by
  have h := ite (unary_lt' hi ((length_list encUnary).comp hl)) (listGetDWithInput hl hi 0) hi
  dsimp only [Function.comp_def] at h
  have hEq : (fun x => if decide (i x < (l x).length) = true then (l x).getD (i x) 0 else i x) =
      fun x => (l x).getD (i x) (i x) := by
    funext x
    by_cases hlt : i x < (l x).length
    · simp only [hlt, decide_true, ↓reduceIte, getD_eq_getElem_of_lt _ _ _ hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        getD_eq_default_of_le _ _ _ (Nat.le_of_not_lt hlt)]
  rwa [hEq] at h

end Papers.arxiv_2311_17010

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.FOInterpretation
public import Papers.arxiv_2301_09234.MacroTree
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Sublists

/-!
# The Engelfriet–Maneth Bridge Theorem (`Theorem thm:bridge`)

This module proves Theorem `thm:bridge` (`main.tex:1005-1009`; Engelfriet–Maneth 1999,
Theorem 18, combined with Claim `clm:clarification-mtt`): for every `k ≥ 1` and string languages
`L ⊆ Ω*` and `L' ⊆ (Ω ⊕ Θ)*`, if `L' ∈ Image(SO(MTT^{k+1}))` and `L'` is `d`-complete for `L`,
then `L ∈ Image(SO(MTT^k))`.

The proof runs a deterministic bottom-up tree automaton over the finite 3-tier monoid
`Tier n := zero | one (c : Fin n) | fat` tracking, for each MTT state `q` and parameter-tier
vector `ρ`, both the output tier and whether any `fat` parameter (`≥ 2` letters from `Ω`) is
copied twice on a live branch. Whenever a `fat` parameter is duplicated, the output word contains
a duplicate inner separator block (`¬ (innerBlocks w).Nodup`), which cannot appear among the
`δ`-complete witnesses for `L`. On the complementary regular tree language where every `fat`
parameter is used at most once, `eraseRight ∘ treeYield label ∘ M.run` is realized by a `TDTT_R`,
yielding a unified proof for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2301_09234

universe u v w

/-! ## Inner separator blocks and sublist monotonicity -/

/-- Splits `w : List (Ω ⊕ Θ)` at every `Sum.inl` letter into `|eraseRight w| + 1` separator
blocks in `List Θ`. -/
private def splitLeftBlocks {Ω Θ : Type*} : List (Ω ⊕ Θ) → List (List Θ)
  | [] => [ [] ]
  | .inl _ :: rest => [] :: splitLeftBlocks rest
  | .inr d :: rest =>
    match splitLeftBlocks rest with
    | [] => [ [d] ]
    | b :: bs => (d :: b) :: bs

private theorem splitLeftBlocks_ne_nil {Ω Θ : Type*} (w : List (Ω ⊕ Θ)) :
    splitLeftBlocks w ≠ [] := by
  induction w with
  | nil => simp [splitLeftBlocks]
  | cons x rest ih =>
    cases x with
    | inl _ => simp [splitLeftBlocks]
    | inr d =>
      cases h : splitLeftBlocks rest with
      | nil => exact absurd h ih
      | cons b bs => simp [splitLeftBlocks, h]

private theorem splitLeftBlocks_length {Ω Θ : Type*} (w : List (Ω ⊕ Θ)) :
    (splitLeftBlocks w).length = (eraseRight w).length + 1 := by
  induction w with
  | nil => simp [splitLeftBlocks]
  | cons x rest ih =>
    cases x with
    | inl c => simp [splitLeftBlocks, ih]
    | inr d =>
      cases h : splitLeftBlocks rest with
      | nil => exact absurd h (splitLeftBlocks_ne_nil rest)
      | cons b bs =>
        simp only [splitLeftBlocks, h, List.length_cons, eraseRight_cons_inr]
        rw [h] at ih
        simpa using ih

private theorem splitLeftBlocks_map_inr {Ω Θ : Type*} (b : List Θ) :
    splitLeftBlocks (b.map (Sum.inr : Θ → Ω ⊕ Θ)) = [b] := by
  induction b with
  | nil => rfl
  | cons d rest ih => simp [splitLeftBlocks, ih]

private theorem splitLeftBlocks_inr_append_inl {Ω Θ : Type*} (b : List Θ) (c : Ω)
    (rest : List (Ω ⊕ Θ)) :
    splitLeftBlocks (b.map Sum.inr ++ .inl c :: rest) = b :: splitLeftBlocks rest := by
  induction b with
  | nil => rfl
  | cons d bs ih =>
    simp only [List.map_cons, List.cons_append, splitLeftBlocks, ih]

private theorem splitLeftBlocks_interleaveSep {Ω Θ : Type*} (u : List Ω)
    (ws : Fin (u.length + 1) → List Θ) :
    splitLeftBlocks (interleaveSep u ws) = (List.finRange (u.length + 1)).map ws := by
  induction u with
  | nil =>
    rw [interleaveSep_eq]
    simp [List.finRange_succ, splitLeftBlocks_map_inr]
  | cons c rest ih =>
    have h0 : interleaveSep (c :: rest) ws =
        (ws 0).map Sum.inr ++ .inl c :: interleaveSep rest (fun j => ws j.succ) := by
      rw [interleaveSep_eq, interleaveSep_eq]
      simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        List.append_assoc, List.singleton_append]
      rfl
    rw [h0, splitLeftBlocks_inr_append_inl, ih (fun j => ws j.succ)]
    simp [List.finRange_succ, List.map_map, Function.comp_def]

/-- The interior separator blocks `w₁, …, w_{n-1}` of `w : List (Ω ⊕ Θ)`. -/
private def innerBlocks {Ω Θ : Type*} (w : List (Ω ⊕ Θ)) : List (List Θ) :=
  (splitLeftBlocks w).tail.dropLast

private theorem innerBlocks_length {Ω Θ : Type*} (w : List (Ω ⊕ Θ)) :
    (innerBlocks w).length = (eraseRight w).length - 1 := by
  simp only [innerBlocks, List.length_dropLast, List.length_tail, splitLeftBlocks_length]
  omega

private theorem splitLeftBlocks_append {Ω Θ : Type*} (w₁ w₂ : List (Ω ⊕ Θ)) :
    ∀ a₀ as b₀ bs, splitLeftBlocks w₁ = a₀ :: as → splitLeftBlocks w₂ = b₀ :: bs →
      splitLeftBlocks (w₁ ++ w₂) =
        ((a₀ :: as).dropLast ++ [(a₀ :: as).getLast (List.cons_ne_nil _ _) ++ b₀]) ++ bs := by
  induction w₁ with
  | nil =>
    intro a₀ as b₀ bs h1 h2
    simp only [splitLeftBlocks, List.cons.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simp [h2]
  | cons x rest ih =>
    intro a₀ as b₀ bs h1 h2
    cases x with
    | inl c =>
      simp only [splitLeftBlocks, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      cases hrest : splitLeftBlocks rest with
      | nil => exact absurd hrest (splitLeftBlocks_ne_nil rest)
      | cons r rs =>
        have hrec := ih r rs b₀ bs hrest h2
        simp only [List.cons_append, splitLeftBlocks, hrec,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil r rs),
          List.getLast_cons (List.cons_ne_nil r rs)]
    | inr d =>
      cases hrest : splitLeftBlocks rest with
      | nil => exact absurd hrest (splitLeftBlocks_ne_nil rest)
      | cons r rs =>
        simp only [splitLeftBlocks, hrest, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        have hrec := ih r rs b₀ bs hrest h2
        simp only [List.cons_append, splitLeftBlocks, hrec]
        cases rs with
        | nil => simp
        | cons r' rs' =>
          simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r' rs'),
            List.getLast_cons (List.cons_ne_nil r' rs')]

private theorem innerBlocks_append_sublist {Ω Θ : Type*} (w₁ w₂ : List (Ω ⊕ Θ)) :
    List.Sublist (innerBlocks w₁ ++ innerBlocks w₂) (innerBlocks (w₁ ++ w₂)) := by
  cases h1 : splitLeftBlocks w₁ with
  | nil => exact absurd h1 (splitLeftBlocks_ne_nil w₁)
  | cons a₀ as =>
    cases h2 : splitLeftBlocks w₂ with
    | nil => exact absurd h2 (splitLeftBlocks_ne_nil w₂)
    | cons b₀ bs =>
      have happ := splitLeftBlocks_append w₁ w₂ a₀ as b₀ bs h1 h2
      simp only [innerBlocks, h1, h2, happ, List.tail_cons]
      cases as with
      | nil =>
        cases bs with
        | nil => simp
        | cons b₁ bs' => simp
      | cons a₁ as' =>
        have hne_a : a₁ :: as' ≠ [] := List.cons_ne_nil _ _
        simp only [List.dropLast_cons_of_ne_nil hne_a, List.getLast_cons hne_a,
          List.cons_append, List.tail_cons]
        cases bs with
        | nil => simp
        | cons b₁ bs' =>
          have hne_b : b₁ :: bs' ≠ [] := List.cons_ne_nil _ _
          rw [List.dropLast_append_of_ne_nil hne_b, List.append_assoc, List.singleton_append]
          refine List.Sublist.append_left ?_ _
          exact List.sublist_cons_self _ _

/-- A word in `(Ω ⊕ Θ)*` has a duplicate interior separator block. -/
private def HasDupInnerBlock {Ω Θ : Type*} (w : List (Ω ⊕ Θ)) : Prop :=
  ¬ (innerBlocks w).Nodup

private theorem hasDupInnerBlock_append_left {Ω Θ : Type*} {w₁ w₂ : List (Ω ⊕ Θ)}
    (h : HasDupInnerBlock w₁) : HasDupInnerBlock (w₁ ++ w₂) := by
  intro hnd
  have hsub : List.Sublist (innerBlocks w₁) (innerBlocks (w₁ ++ w₂)) :=
    (List.sublist_append_left _ _).trans (innerBlocks_append_sublist w₁ w₂)
  exact h (hnd.sublist hsub)

private theorem hasDupInnerBlock_append_right {Ω Θ : Type*} {w₁ w₂ : List (Ω ⊕ Θ)}
    (h : HasDupInnerBlock w₂) : HasDupInnerBlock (w₁ ++ w₂) := by
  intro hnd
  have hsub : List.Sublist (innerBlocks w₂) (innerBlocks (w₁ ++ w₂)) :=
    (List.sublist_append_right _ _).trans (innerBlocks_append_sublist w₁ w₂)
  exact h (hnd.sublist hsub)

private theorem not_hasDupInnerBlock_interleaveSep {Ω Θ : Type*} (u : List Ω)
    (ws : Fin (u.length + 1) → List Θ)
    (hdist : ∀ i j : Fin (u.length + 1),
      0 < i.1 → i.1 < u.length → 0 < j.1 → j.1 < u.length → i ≠ j → ws i ≠ ws j) :
    ¬ HasDupInnerBlock (interleaveSep u ws) := by
  rw [HasDupInnerBlock, not_not, innerBlocks, splitLeftBlocks_interleaveSep]
  have hlen : ((List.finRange (u.length + 1)).map ws).tail.dropLast.length = u.length - 1 := by
    simp
  rw [List.nodup_iff_injective_getElem]
  intro a b heq
  have ha : a.1 < ((List.finRange (u.length + 1)).map ws).tail.dropLast.length := a.2
  have hb : b.1 < ((List.finRange (u.length + 1)).map ws).tail.dropLast.length := b.2
  have hlt_tail : ∀ k (hk : k < ((List.finRange (u.length + 1)).map ws).tail.dropLast.length),
      (((List.finRange (u.length + 1)).map ws).tail.dropLast)[k] =
        ws ⟨k + 1, by simp at hk; omega⟩ := by
    intro k hk
    rw [List.getElem_dropLast, List.getElem_tail, List.getElem_map, List.getElem_finRange]
    rfl
  change (((List.finRange (u.length + 1)).map ws).tail.dropLast)[a.1] =
    (((List.finRange (u.length + 1)).map ws).tail.dropLast)[b.1] at heq
  rw [hlt_tail a.1 ha, hlt_tail b.1 hb] at heq
  have ha' : a.1 < u.length - 1 := hlen ▸ a.2
  have hb' : b.1 < u.length - 1 := hlen ▸ b.2
  let i : Fin (u.length + 1) := ⟨a.1 + 1, by omega⟩
  let j : Fin (u.length + 1) := ⟨b.1 + 1, by omega⟩
  by_contra hne
  have hfin_ne : i ≠ j := by
    intro h; apply hne
    exact Fin.ext (by have := congrArg Fin.val h; dsimp [i, j] at this; omega)
  exact hdist i j (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by dsimp [j]; omega) (by dsimp [j]; omega) hfin_ne heq

/-! ## The 3-tier finite monoid `Tier n` (`Type 0`) and `Nodup` list finiteness -/

/-- Three-tier abstraction of the `Ω`-content of a word in `(Ω ⊕ Θ)*` indexed by `Fin n`
(`n = Fintype.card Ω`): zero `Ω`-letters, a single `Ω`-letter `i : Fin n`, or at least two
`Ω`-letters (`fat`). Lives in `Type 0` regardless of the universe of `Ω`. -/
private inductive Tier (n : ℕ) : Type
  | zero
  | one (c : Fin n)
  | fat
  deriving DecidableEq

private def tierEquiv (n : ℕ) : Tier n ≃ Option (Option (Fin n)) where
  toFun
    | .zero => none
    | .one c => some (some c)
    | .fat => some none
  invFun
    | none => .zero
    | some (some c) => .one c
    | some none => .fat
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

private noncomputable instance instFintypeTier (n : ℕ) : Fintype (Tier n) :=
  Fintype.ofEquiv _ (tierEquiv n).symm

private def Tier.mul {n : ℕ} : Tier n → Tier n → Tier n
  | .zero, y => y
  | x, .zero => x
  | _, _ => .fat

private def tierOfList {Ω : Type u} {Θ : Type w} {n : ℕ} (eΩ : Ω ≃ Fin n)
    (w : List (Ω ⊕ Θ)) : Tier n :=
  match eraseRight w with
  | [] => .zero
  | [c] => .one (eΩ c)
  | _ :: _ :: _ => .fat

private theorem tierOfList_nil {Ω : Type u} {Θ : Type w} {n : ℕ} (eΩ : Ω ≃ Fin n) :
    tierOfList eΩ ([] : List (Ω ⊕ Θ)) = .zero := by
  simp [tierOfList]

private theorem tierOfList_append {Ω : Type u} {Θ : Type w} {n : ℕ} (eΩ : Ω ≃ Fin n)
    (w₁ w₂ : List (Ω ⊕ Θ)) :
    tierOfList eΩ (w₁ ++ w₂) = (tierOfList eΩ w₁).mul (tierOfList eΩ w₂) := by
  simp only [tierOfList, eraseRight_append]
  cases eraseRight w₁ with
  | nil => simp [Tier.mul]
  | cons a l₁ =>
    cases l₁ with
    | nil =>
      cases eraseRight w₂ with
      | nil => simp [Tier.mul]
      | cons b l₂ => cases l₂ <;> simp [Tier.mul]
    | cons a' l₁' =>
      cases eraseRight w₂ with
      | nil => simp [Tier.mul]
      | cons b l₂ => cases l₂ <;> simp [Tier.mul]

private theorem eraseRight_eq_nil_of_tier_zero {Ω : Type u} {Θ : Type w} {n : ℕ}
    {eΩ : Ω ≃ Fin n} {w : List (Ω ⊕ Θ)} (h : tierOfList eΩ w = .zero) : eraseRight w = [] := by
  unfold tierOfList at h
  cases he : eraseRight w with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rw [he] at h; cases h
    | cons b l' => rw [he] at h; cases h

private theorem eraseRight_eq_singleton_of_tier_one {Ω : Type u} {Θ : Type w} {n : ℕ}
    {eΩ : Ω ≃ Fin n} {w : List (Ω ⊕ Θ)} {c : Fin n} (h : tierOfList eΩ w = .one c) :
    eraseRight w = [eΩ.symm c] := by
  unfold tierOfList at h
  cases he : eraseRight w with
  | nil => rw [he] at h; cases h
  | cons a l =>
    cases l with
    | nil =>
      rw [he] at h
      have hc : eΩ a = c := Tier.one.inj h
      rw [← hc, Equiv.symm_apply_apply]
    | cons b l' => rw [he] at h; cases h

private theorem innerBlocks_nonempty_of_tier_fat {Ω : Type u} {Θ : Type w} {n : ℕ}
    {eΩ : Ω ≃ Fin n} {w : List (Ω ⊕ Θ)} (h : tierOfList eΩ w = .fat) :
    ∃ b, b ∈ innerBlocks w := by
  have hlen : 2 ≤ (eraseRight w).length := by
    unfold tierOfList at h
    cases he : eraseRight w with
    | nil => rw [he] at h; cases h
    | cons a l =>
      cases l with
      | nil => rw [he] at h; cases h
      | cons b l' => simp
  have hpos : 0 < (innerBlocks w).length := by rw [innerBlocks_length]; omega
  exact ⟨(innerBlocks w)[0], List.getElem_mem hpos⟩

/-- Finiteness of duplicate-free lists over `Fin m`. -/
private noncomputable instance instFintypeNodupList (m : ℕ) :
    Fintype { l : List (Fin m) // l.Nodup } := by
  let toFun : { l : List (Fin m) // l.Nodup } → (Fin m → Option (Fin m)) :=
    fun ⟨l, _⟩ i => l[i.1]?
  refine Fintype.ofInjective toFun ?_
  rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ heq
  apply Subtype.ext
  have hl₁ : l₁.length ≤ m := by simpa using h₁.length_le_card
  have hl₂ : l₂.length ≤ m := by simpa using h₂.length_le_card
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < m
  · exact congrFun heq ⟨i, hi⟩
  · rw [List.getElem?_eq_none (l := l₁) (by omega),
      List.getElem?_eq_none (l := l₂) (by omega)]

/-! ## Interleaving words and concatenating binary-yield piece expressions -/

/-- Interleaves `vs = [v₀, …, vₙ]` around `xs = [x₀, …, x_{n-1}]` (`vs.length = xs.length + 1`):
`v₀ ++ x₀ ++ v₁ ++ … ++ x_{n-1} ++ vₙ`. -/
private def intercalateWords {α : Type*} : List (List α) → List (List α) → List α
  | [], _ => []
  | [v], [] => v
  | v :: vs, x :: xs => v ++ x ++ intercalateWords vs xs
  | v :: _, [] => v

/-- Concatenates two non-empty lists of words by joining the last element of the first with the
first element of the second. -/
private def concatWordLists {α : Type*} : List (List α) → List (List α) → List (List α)
  | [], ws₂ => ws₂
  | [v], [] => [v]
  | [v], w :: ws => (v ++ w) :: ws
  | v :: v' :: vs, ws₂ => v :: concatWordLists (v' :: vs) ws₂

private theorem concatWordLists_length {α : Type*} :
    ∀ (vs₁ vs₂ : List (List α)), vs₁ ≠ [] → vs₂ ≠ [] →
      (concatWordLists vs₁ vs₂).length + 1 = vs₁.length + vs₂.length
  | [], _, h1, _ => absurd rfl h1
  | [_], [], _, h2 => absurd rfl h2
  | [_], _ :: _, _, _ => by simp only [concatWordLists, List.length_cons, List.length_nil]; omega
  | _ :: v' :: vs, ws₂, _, h2 => by
    have ih := concatWordLists_length (v' :: vs) ws₂ (List.cons_ne_nil _ _) h2
    simp only [concatWordLists, List.length_cons] at ih ⊢
    omega

private theorem intercalateWords_concat {α : Type*} :
    ∀ (vs₁ xs₁ vs₂ xs₂ : List (List α)),
      vs₁.length = xs₁.length + 1 → vs₂.length = xs₂.length + 1 →
      intercalateWords (concatWordLists vs₁ vs₂) (xs₁ ++ xs₂) =
        intercalateWords vs₁ xs₁ ++ intercalateWords vs₂ xs₂
  | [], _, _, _, h1, _ => by simp at h1
  | [v], [], [], _, _, h2 => by simp at h2
  | [v], [], [w], [], _, _ => by simp [concatWordLists, intercalateWords]
  | [v], [], w :: w' :: ws, x :: xs, _, _ => by
    simp [concatWordLists, intercalateWords, List.append_assoc]
  | [v], [], _ :: _ :: _, [], _, h2 => by simp at h2
  | [v], [], [_], _ :: _, _, h2 => by simp at h2
  | [v], _ :: _, _, _, h1, _ => by simp at h1
  | _ :: _ :: _, [], _, _, h1, _ => by simp at h1
  | v :: v' :: vs, x :: xs, vs₂, xs₂, h1, h2 => by
    have h1' : (v' :: vs).length = xs.length + 1 := by simp at h1 ⊢; omega
    have ih := intercalateWords_concat (v' :: vs) xs vs₂ xs₂ h1' h2
    simp only [concatWordLists, List.cons_append, intercalateWords, ih, List.append_assoc]

private theorem innerBlocks_sublist_intercalateWords {Ω Θ : Type*} :
    ∀ (vs xs : List (List (Ω ⊕ Θ))), vs.length = xs.length + 1 →
      List.Sublist (xs.map innerBlocks).flatten (innerBlocks (intercalateWords vs xs))
  | [], _, h => by simp at h
  | [_], [], _ => List.nil_sublist _
  | [_], _ :: _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h
  | v :: v' :: vs, x :: xs, h => by
    have h' : (v' :: vs).length = xs.length + 1 := by simp at h ⊢; omega
    have ih := innerBlocks_sublist_intercalateWords (v' :: vs) xs h'
    simp only [intercalateWords, List.map_cons, List.flatten_cons]
    have h1 : List.Sublist (innerBlocks x ++ (xs.map innerBlocks).flatten)
        (innerBlocks (v ++ x) ++ innerBlocks (intercalateWords (v' :: vs) xs)) :=
      List.Sublist.append
        ((List.sublist_append_right (innerBlocks v) _).trans (innerBlocks_append_sublist v x)) ih
    exact h1.trans (innerBlocks_append_sublist (v ++ x) (intercalateWords (v' :: vs) xs))

private noncomputable def dtBin {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (a b : DtExpr Q (binYieldAlphabet Ω) k) : DtExpr Q (binYieldAlphabet Ω) k :=
  .node none (fun i => if i.1 = 0 then a else b)

private noncomputable def dtEps {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω] {k : ℕ} :
    DtExpr Q (binYieldAlphabet Ω) k :=
  .node (some none) Fin.elim0

private noncomputable def dtLeaf {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (c : Ω) : DtExpr Q (binYieldAlphabet Ω) k :=
  .node (some (some c)) Fin.elim0

private theorem treeYield_dtBin {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (sub : Q → Fin k → RankedTree (binYieldAlphabet Ω))
    (a b : DtExpr Q (binYieldAlphabet Ω) k) :
    treeYield binYieldLabel ((dtBin a b).eval sub) =
      treeYield binYieldLabel (a.eval sub) ++ treeYield binYieldLabel (b.eval sub) := by
  have hev : (dtBin a b).eval sub =
      RankedTree.node (Γ := binYieldAlphabet Ω) none
        (fun i => (if i.1 = 0 then a else b).eval sub) :=
    DtExpr.eval_node (Δ := binYieldAlphabet Ω) sub (none : (binYieldAlphabet Ω).Sym) _
  rw [hev]
  have h := treeYield_binYield_bin (fun i : Fin 2 => (if i.1 = 0 then a else b).eval sub)
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h
  exact h

private theorem treeYield_dtEps {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (sub : Q → Fin k → RankedTree (binYieldAlphabet Ω)) :
    treeYield binYieldLabel ((dtEps (Q := Q) (Ω := Ω) (k := k)).eval sub) = [] := by
  have hev : (dtEps (Q := Q) (Ω := Ω) (k := k)).eval sub =
      RankedTree.node (Γ := binYieldAlphabet Ω) (some none)
        (fun i => (Fin.elim0 i : DtExpr Q (binYieldAlphabet Ω) k).eval sub) :=
    DtExpr.eval_node (Δ := binYieldAlphabet Ω) sub (some none : (binYieldAlphabet Ω).Sym) _
  rw [hev]
  exact treeYield_binYield_eps _

private theorem treeYield_dtLeaf {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (sub : Q → Fin k → RankedTree (binYieldAlphabet Ω)) (c : Ω) :
    treeYield binYieldLabel ((dtLeaf (Q := Q) (Ω := Ω) (k := k) c).eval sub) = [c] := by
  have hev : (dtLeaf (Q := Q) (Ω := Ω) (k := k) c).eval sub =
      RankedTree.node (Γ := binYieldAlphabet Ω) (some (some c))
        (fun i => (Fin.elim0 i : DtExpr Q (binYieldAlphabet Ω) k).eval sub) :=
    DtExpr.eval_node (Δ := binYieldAlphabet Ω) sub (some (some c) : (binYieldAlphabet Ω).Sym) _
  rw [hev]
  exact treeYield_binYield_leaf c _

private noncomputable def concatPieces {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    {k : ℕ} : List (DtExpr Q (binYieldAlphabet Ω) k) →
    List (DtExpr Q (binYieldAlphabet Ω) k) → List (DtExpr Q (binYieldAlphabet Ω) k)
  | [], ps₂ => ps₂
  | [p], [] => [p]
  | [p], q :: qs => dtBin p q :: qs
  | p :: p' :: ps, ps₂ => p :: concatPieces (p' :: ps) ps₂

private theorem concatPieces_map_yield {Q : Type} {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    {k : ℕ} (sub : Q → Fin k → RankedTree (binYieldAlphabet Ω))
    (ps₁ ps₂ : List (DtExpr Q (binYieldAlphabet Ω) k)) :
    (concatPieces ps₁ ps₂).map (fun p => treeYield binYieldLabel (p.eval sub)) =
      concatWordLists
        (ps₁.map (fun p => treeYield binYieldLabel (p.eval sub)))
        (ps₂.map (fun p => treeYield binYieldLabel (p.eval sub))) := by
  induction ps₁ with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases ps₂ with
      | nil => rfl
      | cons q qs => simp [concatPieces, concatWordLists, treeYield_dtBin]
    | cons p' ps' =>
      simp only [concatPieces, List.map_cons, concatWordLists, ih]

private theorem concatWordLists_map_eraseRight {Ω Θ : Type*} :
    ∀ (vs₁ vs₂ : List (List (Ω ⊕ Θ))),
      (concatWordLists vs₁ vs₂).map eraseRight =
        concatWordLists (vs₁.map eraseRight) (vs₂.map eraseRight)
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _ :: _ => by simp [concatWordLists]
  | _ :: v' :: vs, ws₂ => by
    simp [concatWordLists, concatWordLists_map_eraseRight (v' :: vs) ws₂]

/-! ## The 3-tier / linear-fat-use bottom-up automaton and extracted `TDTT_R` -/

private def appendNodup {m : ℕ}
    (a b : Option { l : List (Fin m) // l.Nodup }) : Option { l : List (Fin m) // l.Nodup } :=
  match a, b with
  | some ⟨l₁, h₁⟩, some ⟨l₂, h₂⟩ =>
    if hdisj : ∀ x ∈ l₁, x ∉ l₂ then
      some ⟨l₁ ++ l₂, List.nodup_append.2 ⟨h₁, h₂, fun a ha _ hb hab => hdisj a ha (hab ▸ hb)⟩⟩
    else
      none
  | _, _ => none

/-- State of the `TDTT_R` extracted from `M` on the linear-fat-use regular language (`Type 0`). -/
private abbrev BridgeQ {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (M : MTT Γ Δ) (n : ℕ) : Type :=
  (q : M.Q) × (Fin (M.paramRank q) → Tier n) × Fin (M.paramRank q + 1)

/-- Summary state type of the bottom-up automaton `bridgeBTA` (`Type 0`). -/
private abbrev BridgeBTAQ {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (M : MTT Γ Δ) (n : ℕ) : Type :=
  (q : M.Q) → (Fin (M.paramRank q) → Tier n) →
    Tier n × Option { l : List (Fin (M.paramRank q)) // l.Nodup }

private noncomputable def exprTier {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} {Θ : Type*} {n : ℕ} (M : MTT Γ Δ) (label : Δ.Sym → Option (Ω ⊕ Θ))
    (eΩ : Ω ≃ Fin n) {k m : ℕ} (lk : Fin k → BridgeBTAQ M n) (ρ : Fin m → Tier n) :
    MttExpr M.Q M.paramRank Δ k m → Tier n :=
  MttExpr.rec
    ρ
    (fun q' i _ ih => (lk i q' ih).1)
    (fun d _ ih =>
      if Δ.rank d = 0 then
        match label d with
        | some (.inl c) => .one (eΩ c)
        | _ => .zero
      else
        (List.finRange (Δ.rank d)).foldr (fun c acc => (ih c).mul acc) .zero)

private noncomputable def exprLive {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} {Θ : Type*} {n : ℕ} (M : MTT Γ Δ) (label : Δ.Sym → Option (Ω ⊕ Θ))
    (eΩ : Ω ≃ Fin n) {k m : ℕ} (lk : Fin k → BridgeBTAQ M n) (ρ : Fin m → Tier n) :
    MttExpr M.Q M.paramRank Δ k m → Option { l : List (Fin m) // l.Nodup } :=
  MttExpr.rec
    (fun j =>
      match ρ j with
      | .fat => some ⟨[j], List.nodup_singleton j⟩
      | _ => some ⟨[], List.nodup_nil⟩)
    (fun q' i args ih =>
      let ρ' : Fin (M.paramRank q') → Tier n := fun j' => exprTier M label eΩ lk ρ (args j')
      Option.elim' none
        (fun ord' => ord'.1.foldr (fun j' acc => appendNodup (ih j') acc)
          (some ⟨[], List.nodup_nil⟩))
        (lk i q' ρ').2)
    (fun d _ ih =>
      if Δ.rank d = 0 then some ⟨[], List.nodup_nil⟩
      else (List.finRange (Δ.rank d)).foldr (fun c acc => appendNodup (ih c) acc)
        (some ⟨[], List.nodup_nil⟩))

/-- Bottom-up automaton `B_M` recording `(tier, liveUse)` for each state and parameter-tier
vector. -/
private noncomputable def bridgeBTA {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} {Θ : Type*} {n : ℕ} (M : MTT Γ Δ)
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n) : BTA Γ where
  Q := BridgeBTAQ M n
  decEq := Classical.decEq _
  step s lk q ρ :=
    (exprTier M label eΩ lk ρ (M.rule q s), exprLive M label eΩ lk ρ (M.rule q s))

private noncomputable def foldCallPieces {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {n : ℕ} {M : MTT Γ Δ} {k : ℕ}
    (q' : M.Q) (ρ' : Fin (M.paramRank q') → Tier n) (i : Fin k)
    (argPieces : Fin (M.paramRank q') → List (DtExpr (BridgeQ M n) (binYieldAlphabet Ω) k)) :
    (idx : ℕ) → (ord : List (Fin (M.paramRank q'))) → idx + ord.length ≤ M.paramRank q' →
    List (DtExpr (BridgeQ M n) (binYieldAlphabet Ω) k)
  | idx, [], h =>
    [.call ⟨q', ρ', ⟨idx, Nat.lt_succ_of_le (by simpa using h)⟩⟩ i]
  | idx, j' :: rest, h =>
    concatPieces
      [.call ⟨q', ρ', ⟨idx, by simp at h; omega⟩⟩ i]
      (concatPieces (argPieces j')
        (foldCallPieces q' ρ' i argPieces (idx + 1) rest (by simp at h; omega)))

private noncomputable def exprPieces {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {Θ : Type*} {n : ℕ} (M : MTT Γ Δ)
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n) {k m : ℕ}
    (lk : Fin k → BridgeBTAQ M n) (ρ : Fin m → Tier n) :
    MttExpr M.Q M.paramRank Δ k m → List (DtExpr (BridgeQ M n) (binYieldAlphabet Ω) k) :=
  MttExpr.rec
    (fun j =>
      match ρ j with
      | .zero => [dtEps]
      | .one c => [dtLeaf (eΩ.symm c)]
      | .fat => [dtEps, dtEps])
    (fun q' i args ih =>
      let ρ' : Fin (M.paramRank q') → Tier n := fun j' => exprTier M label eΩ lk ρ (args j')
      Option.elim' [dtEps]
        (fun ord' =>
          foldCallPieces q' ρ' i ih 0 ord'.1 (by simpa using ord'.2.length_le_card))
        (lk i q' ρ').2)
    (fun d _ ih =>
      if Δ.rank d = 0 then
        match label d with
        | some (.inl c) => [dtLeaf c]
        | _ => [dtEps]
      else
        (List.finRange (Δ.rank d)).foldr (fun c acc => concatPieces (ih c) acc) [dtEps])

/-- The `TDTT_R` extracted from `(M, label)` computing `eraseRight ∘ treeYield label ∘ M.run` on
every tree whose root `liveUse` is not `none`. -/
private noncomputable def bridgeTDTTR {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {Θ : Type*} {n : ℕ} (M : MTT Γ Δ)
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n) : TDTT_R Γ (binYieldAlphabet Ω) where
  Q := BridgeQ M n
  decEq := Classical.decEq _
  q₀ := ⟨M.q₀, fun j => Fin.elim0 (M.hinit ▸ j), ⟨0, Nat.zero_lt_succ _⟩⟩
  lookahead := bridgeBTA M label eΩ
  rule st s lk := ((exprPieces M label eΩ lk st.2.1 (M.rule st.1 s))[st.2.2.1]?).getD dtEps

/-! ## Correctness of `bridgeBTA` and `bridgeTDTTR` -/

private theorem exprTier_correct {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} {Θ : Type*} {n : ℕ} (M : MTT Γ Δ)
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n) {k m : ℕ}
    (sub : Fin k → (q : M.Q) → (Fin (M.paramRank q) → RankedTree Δ) → RankedTree Δ)
    (lk : Fin k → BridgeBTAQ M n)
    (hsub : ∀ i q env, (lk i q (fun j => tierOfList eΩ (treeYield label (env j)))).1 =
      tierOfList eΩ (treeYield label (sub i q env)))
    (env : Fin m → RankedTree Δ)
    (e : MttExpr M.Q M.paramRank Δ k m) :
    exprTier M label eΩ lk (fun j => tierOfList eΩ (treeYield label (env j))) e =
      tierOfList eΩ (treeYield label (e.eval sub env)) := by
  induction e with
  | param j => rw [MttExpr.eval_param]; rfl
  | call q' i args ih =>
    rw [MttExpr.eval_call]
    change (lk i q' (fun j' => exprTier M label eΩ lk _ (args j'))).1 = _
    have hfun : (fun j' => exprTier M label eΩ lk
        (fun j => tierOfList eΩ (treeYield label (env j))) (args j')) =
        fun j' => tierOfList eΩ (treeYield label ((args j').eval sub env)) := funext ih
    rw [hfun, hsub]
  | node d args ih =>
    rw [MttExpr.eval_node, treeYield_node]
    change (if Δ.rank d = 0 then _ else _) = _
    split_ifs with h0
    · cases label d with
      | none => exact (tierOfList_nil eΩ).symm
      | some x => cases x <;> simp [tierOfList]
    · suffices ∀ l : List (Fin (Δ.rank d)),
          l.foldr (fun c acc =>
            (exprTier M label eΩ lk (fun j => tierOfList eΩ (treeYield label (env j)))
              (args c)).mul acc) .zero =
          tierOfList eΩ (l.flatMap fun c => treeYield label ((args c).eval sub env)) from
        this (List.finRange (Δ.rank d))
      intro l
      induction l with
      | nil => exact (tierOfList_nil eΩ).symm
      | cons c cs ihcs =>
        simp only [List.foldr_cons, List.flatMap_cons, tierOfList_append, ih c, ihcs]

/-- Semantic invariant for a single expression (or list of expressions) in `bridgeTDTTR`. -/
private def PieceSound {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {Θ : Type*} {n : ℕ} {M : MTT Γ Δ} {k m : ℕ}
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n)
    (subD : BridgeQ M n → Fin k → RankedTree (binYieldAlphabet Ω))
    (env : Fin m → RankedTree Δ)
    (out : List (Ω ⊕ Θ))
    (live : Option { l : List (Fin m) // l.Nodup })
    (ps : List (DtExpr (BridgeQ M n) (binYieldAlphabet Ω) k)) : Prop :=
  match live with
  | none => HasDupInnerBlock out
  | some ⟨ord, _⟩ =>
    (∀ j ∈ ord, tierOfList eΩ (treeYield label (env j)) = .fat) ∧
    ∃ vs : List (List (Ω ⊕ Θ)), vs.length = ord.length + 1 ∧
      out = intercalateWords vs (ord.map fun j => treeYield label (env j)) ∧
      vs.map eraseRight = ps.map (fun p => treeYield binYieldLabel (p.eval subD))

private theorem pieceSound_concat {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {Θ : Type*} {n : ℕ} {M : MTT Γ Δ} {k m : ℕ}
    {label : Δ.Sym → Option (Ω ⊕ Θ)} {eΩ : Ω ≃ Fin n}
    {subD : BridgeQ M n → Fin k → RankedTree (binYieldAlphabet Ω)}
    {env : Fin m → RankedTree Δ}
    {out₁ out₂ : List (Ω ⊕ Θ)}
    {l₁ l₂ : Option { l : List (Fin m) // l.Nodup }}
    {ps₁ ps₂ : List (DtExpr (BridgeQ M n) (binYieldAlphabet Ω) k)}
    (h1 : PieceSound label eΩ subD env out₁ l₁ ps₁)
    (h2 : PieceSound label eΩ subD env out₂ l₂ ps₂) :
    PieceSound label eΩ subD env (out₁ ++ out₂) (appendNodup l₁ l₂) (concatPieces ps₁ ps₂) := by
  cases l₁ with
  | none =>
    exact hasDupInnerBlock_append_left h1
  | some a =>
    cases l₂ with
    | none =>
      exact hasDupInnerBlock_append_right h2
    | some b =>
      rcases a with ⟨ord₁, hnd₁⟩
      rcases b with ⟨ord₂, hnd₂⟩
      rcases h1 with ⟨hfat₁, vs₁, hvlen₁, hout₁, hmap₁⟩
      rcases h2 with ⟨hfat₂, vs₂, hvlen₂, hout₂, hmap₂⟩
      simp only [appendNodup]
      split_ifs with hdisj
      · unfold PieceSound
        refine ⟨fun j hj => ?_, concatWordLists vs₁ vs₂, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hj with hj₁ | hj₂
          · exact hfat₁ j hj₁
          · exact hfat₂ j hj₂
        · have hne₁ : vs₁ ≠ [] := by intro h; simp [h] at hvlen₁
          have hne₂ : vs₂ ≠ [] := by intro h; simp [h] at hvlen₂
          have hl := concatWordLists_length vs₁ vs₂ hne₁ hne₂
          simp only [List.length_append]
          omega
        · rw [List.map_append, intercalateWords_concat vs₁ _ vs₂ _ (by simpa using hvlen₁)
            (by simpa using hvlen₂), hout₁, hout₂]
        · rw [concatWordLists_map_eraseRight, hmap₁, hmap₂, ← concatPieces_map_yield]
      · unfold PieceSound
        simp only [not_forall, Classical.not_not] at hdisj
        rcases hdisj with ⟨j, hj₁, hj₂⟩
        rcases innerBlocks_nonempty_of_tier_fat (hfat₁ j hj₁) with ⟨blk, hblk⟩
        have hsub₁ : List.Sublist (innerBlocks (treeYield label (env j))) (innerBlocks out₁) := by
          rw [hout₁]
          have hmem : innerBlocks (treeYield label (env j)) ∈
              (ord₁.map fun x => treeYield label (env x)).map innerBlocks :=
            List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, hj₁, rfl⟩, rfl⟩
          exact (List.sublist_flatten_of_mem hmem).trans
            (innerBlocks_sublist_intercalateWords vs₁ _ (by simpa using hvlen₁))
        have hsub₂ : List.Sublist (innerBlocks (treeYield label (env j))) (innerBlocks out₂) := by
          rw [hout₂]
          have hmem : innerBlocks (treeYield label (env j)) ∈
              (ord₂.map fun x => treeYield label (env x)).map innerBlocks :=
            List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, hj₂, rfl⟩, rfl⟩
          exact (List.sublist_flatten_of_mem hmem).trans
            (innerBlocks_sublist_intercalateWords vs₂ _ (by simpa using hvlen₂))
        have hdup : ¬ (innerBlocks (treeYield label (env j)) ++
            innerBlocks (treeYield label (env j))).Nodup := by
          rw [List.nodup_append]
          intro h; exact h.2.2 blk hblk blk hblk rfl
        intro hnd
        exact hdup (hnd.sublist ((List.Sublist.append hsub₁ hsub₂).trans
          (innerBlocks_append_sublist out₁ out₂)))

private theorem pieceSound_const {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {Θ : Type*} {n : ℕ} {M : MTT Γ Δ} {k m : ℕ}
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n)
    (subD : BridgeQ M n → Fin k → RankedTree (binYieldAlphabet Ω))
    (env : Fin m → RankedTree Δ)
    (w : List (Ω ⊕ Θ)) (p : DtExpr (BridgeQ M n) (binYieldAlphabet Ω) k)
    (hp : eraseRight w = treeYield binYieldLabel (p.eval subD)) :
    PieceSound label eΩ subD env w (some ⟨[], List.nodup_nil⟩) [p] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), [w], rfl, rfl, by simp [hp]⟩

private theorem bridge_main {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    {Ω : Type w} [Fintype Ω] [DecidableEq Ω] {Θ : Type*} {n : ℕ} (M : MTT Γ Δ)
    (label : Δ.Sym → Option (Ω ⊕ Θ)) (eΩ : Ω ≃ Fin n) (t : RankedTree Γ) :
    ∀ (q : M.Q) (env : Fin (M.paramRank q) → RankedTree Δ),
      let ρ := fun j => tierOfList eΩ (treeYield label (env j))
      let res : Tier n × Option { l : List (Fin (M.paramRank q)) // l.Nodup } :=
        (bridgeBTA M label eΩ).run t q ρ
      res.1 = tierOfList eΩ (treeYield label (M.eval t q env)) ∧
      match res.2 with
      | none => HasDupInnerBlock (treeYield label (M.eval t q env))
      | some ⟨ord, hnd⟩ =>
        (∀ j ∈ ord, ρ j = .fat) ∧
        ∃ (vs : List (List (Ω ⊕ Θ))) (hvlen : vs.length = ord.length + 1),
          treeYield label (M.eval t q env) =
            intercalateWords vs (ord.map fun j => treeYield label (env j)) ∧
          ∀ (idx : ℕ) (hidx : idx < vs.length),
            eraseRight vs[idx] =
              treeYield binYieldLabel ((bridgeTDTTR M label eΩ).eval t
                ⟨q, ρ, ⟨idx, by have := hnd.length_le_card; simp at this; omega⟩⟩) := by
  let B := bridgeBTA M label eΩ
  let D := bridgeTDTTR M label eΩ
  induction t with
  | node s ch ih =>
    intro q env
    let lk : Fin (Γ.rank s) → BridgeBTAQ M n := fun i => B.run (ch i)
    let subD : BridgeQ M n → Fin (Γ.rank s) → RankedTree (binYieldAlphabet Ω) :=
      fun st i => D.eval (ch i) st
    let ρ : Fin (M.paramRank q) → Tier n := fun j => tierOfList eΩ (treeYield label (env j))
    have htier : ∀ e : MttExpr M.Q M.paramRank Δ (Γ.rank s) (M.paramRank q),
        exprTier M label eΩ lk ρ e =
          tierOfList eΩ (treeYield label (e.eval (fun i => M.eval (ch i)) env)) :=
      fun e => exprTier_correct M label eΩ (fun i => M.eval (ch i)) lk
        (fun i q' env' => (ih i q' env').1) env e
    have hsound : ∀ e : MttExpr M.Q M.paramRank Δ (Γ.rank s) (M.paramRank q),
        PieceSound label eΩ subD env
          (treeYield label (e.eval (fun i => M.eval (ch i)) env))
          (exprLive M label eΩ lk ρ e)
          (exprPieces M label eΩ lk ρ e) := by
      intro e
      induction e with
      | param j =>
        rw [MttExpr.eval_param]
        dsimp only [exprLive, exprPieces]
        cases hρj : ρ j with
        | zero =>
          exact pieceSound_const label eΩ subD env (treeYield label (env j)) dtEps
            (by rw [eraseRight_eq_nil_of_tier_zero hρj, treeYield_dtEps])
        | one c =>
          exact pieceSound_const label eΩ subD env (treeYield label (env j)) (dtLeaf (eΩ.symm c))
            (by rw [eraseRight_eq_singleton_of_tier_one hρj, treeYield_dtLeaf])
        | fat =>
          refine ⟨fun j' hj' => by simp only [List.mem_singleton] at hj'; rw [hj']; exact hρj,
            [ [], [] ], rfl, ?_, ?_⟩
          · simp [intercalateWords]
          · simp [treeYield_dtEps]
      | node d args iha =>
        rw [MttExpr.eval_node, treeYield_node]
        change PieceSound label eΩ subD env _
          (if Δ.rank d = 0 then some ⟨[], List.nodup_nil⟩
            else (List.finRange (Δ.rank d)).foldr
              (fun c acc => appendNodup (exprLive M label eΩ lk ρ (args c)) acc)
              (some ⟨[], List.nodup_nil⟩))
          (if Δ.rank d = 0 then
              match label d with | some (.inl c) => [dtLeaf c] | _ => [dtEps]
            else (List.finRange (Δ.rank d)).foldr
              (fun c acc => concatPieces (exprPieces M label eΩ lk ρ (args c)) acc) [dtEps])
        split_ifs with h0
        · cases label d with
          | none => exact pieceSound_const label eΩ subD env [] dtEps (by simp [treeYield_dtEps])
          | some x =>
            cases x with
            | inl c =>
              exact pieceSound_const label eΩ subD env [.inl c] (dtLeaf c)
                (by simp [treeYield_dtLeaf])
            | inr t =>
              exact pieceSound_const label eΩ subD env [.inr t] dtEps
                (by simp [treeYield_dtEps])
        · suffices ∀ l : List (Fin (Δ.rank d)),
              PieceSound label eΩ subD env
                (l.flatMap fun c => treeYield label ((args c).eval (fun i => M.eval (ch i)) env))
                (l.foldr (fun c acc => appendNodup (exprLive M label eΩ lk ρ (args c)) acc)
                  (some ⟨[], List.nodup_nil⟩))
                (l.foldr (fun c acc => concatPieces (exprPieces M label eΩ lk ρ (args c)) acc)
                  [dtEps]) from this (List.finRange (Δ.rank d))
          intro l
          induction l with
          | nil => exact pieceSound_const label eΩ subD env [] dtEps (by simp [treeYield_dtEps])
          | cons c cs ihcs =>
            exact pieceSound_concat (iha c) ihcs
      | call q' i args iha =>
        rw [MttExpr.eval_call]
        let env' : Fin (M.paramRank q') → RankedTree Δ :=
          fun j' => (args j').eval (fun i => M.eval (ch i)) env
        let ρ' : Fin (M.paramRank q') → Tier n := fun j' => exprTier M label eΩ lk ρ (args j')
        have hρ'_eq : ρ' = fun j' => tierOfList eΩ (treeYield label (env' j')) :=
          funext fun j' => htier (args j')
        have hch := (ih i q' env').2
        have hlk_eq : (lk i q' ρ').2 = ((bridgeBTA M label eΩ).run (ch i) q'
            (fun j' => tierOfList eΩ (treeYield label (env' j')))).2 := by
          rw [hρ'_eq]
        change PieceSound label eΩ subD env (treeYield label (M.eval (ch i) q' env'))
          (Option.elim' none
            (fun ord' => ord'.1.foldr
              (fun j' acc => appendNodup (exprLive M label eΩ lk ρ (args j')) acc)
              (some ⟨[], List.nodup_nil⟩))
            (lk i q' ρ').2)
          (Option.elim' [dtEps]
            (fun ord' => foldCallPieces q' ρ' i (fun j' => exprPieces M label eΩ lk ρ (args j'))
              0 ord'.1 (by simpa using ord'.2.length_le_card))
            (lk i q' ρ').2)
        rw [hlk_eq]
        cases hopt : ((bridgeBTA M label eΩ).run (ch i) q'
            (fun j' => tierOfList eΩ (treeYield label (env' j')))).2 with
        | none =>
          rw [hopt] at hch
          exact hch
        | some ord' =>
          rw [hopt] at hch
          rcases ord' with ⟨ordList, hnd'⟩
          rcases hch with ⟨_, vs', hvlen', hout', hvs_eq⟩
          rw [hout']
          have hfold : ∀ (idx : ℕ) (rest : List (Fin (M.paramRank q')))
              (ws : List (List (Ω ⊕ Θ))) (hidx : idx + rest.length ≤ M.paramRank q')
              (hwlen : ws.length = rest.length + 1),
              (∀ k (hk : k < ws.length),
                eraseRight ws[k] = treeYield binYieldLabel
                  (subD ⟨q', ρ', ⟨idx + k, by omega⟩⟩ i)) →
              PieceSound label eΩ subD env
                (intercalateWords ws (rest.map fun j' => treeYield label (env' j')))
                (rest.foldr (fun j' acc => appendNodup (exprLive M label eΩ lk ρ (args j')) acc)
                  (some ⟨[], List.nodup_nil⟩))
                (foldCallPieces q' ρ' i (fun j' => exprPieces M label eΩ lk ρ (args j'))
                  idx rest hidx) := by
            intro idx rest
            induction rest generalizing idx with
            | nil =>
              intro ws hidx hwlen hws
              cases ws with
              | nil => simp at hwlen
              | cons w ws' =>
                cases ws' with
                | nil =>
                  simpa [foldCallPieces, intercalateWords] using
                    pieceSound_const label eΩ subD env w
                      (.call ⟨q', ρ', ⟨idx, Nat.lt_succ_of_le (by simpa using hidx)⟩⟩ i)
                      (by simpa [DtExpr.eval_call] using hws 0 (by simp))
                | cons _ _ => simp at hwlen
            | cons j' rest ihrest =>
              intro ws hidx hwlen hws
              cases ws with
              | nil => simp at hwlen
              | cons w ws' =>
                have hwlen' : ws'.length = rest.length + 1 := by simp at hwlen ⊢; omega
                have hws0 : eraseRight w = treeYield binYieldLabel
                    ((DtExpr.call ⟨q', ρ', ⟨idx, by simp at hidx; omega⟩⟩ i).eval subD) := by
                  have h := hws 0 (by simp)
                  simpa only [List.getElem_cons_zero, Nat.add_zero, DtExpr.eval_call] using h
                have hstep1 := pieceSound_const label eΩ subD env w
                  (.call ⟨q', ρ', ⟨idx, by simp at hidx; omega⟩⟩ i) hws0
                have hstep_rest := ihrest (idx + 1) ws' (by simp at hidx; omega) hwlen'
                  (fun k hk => by
                    have h := hws (k + 1) (by simp; omega)
                    simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
                have hcomb := pieceSound_concat hstep1 (pieceSound_concat (iha j') hstep_rest)
                have hlive_eq : appendNodup (some ⟨[], List.nodup_nil⟩)
                    (appendNodup (exprLive M label eΩ lk ρ (args j'))
                      (rest.foldr
                        (fun x acc => appendNodup (exprLive M label eΩ lk ρ (args x)) acc)
                        (some ⟨[], List.nodup_nil⟩))) =
                    appendNodup (exprLive M label eΩ lk ρ (args j'))
                      (rest.foldr
                        (fun x acc => appendNodup (exprLive M label eΩ lk ρ (args x)) acc)
                        (some ⟨[], List.nodup_nil⟩)) := by
                  cases appendNodup (exprLive M label eΩ lk ρ (args j'))
                      (rest.foldr
                        (fun x acc => appendNodup (exprLive M label eΩ lk ρ (args x)) acc)
                        (some ⟨[], List.nodup_nil⟩)) with
                  | none => rfl
                  | some a =>
                    rcases a with ⟨l, hl⟩
                    simp [appendNodup]
                rw [hlive_eq] at hcomb
                simpa [intercalateWords, foldCallPieces, List.append_assoc] using hcomb
          refine hfold 0 ordList vs' (by simpa using hnd'.length_le_card) hvlen' (fun k hk => ?_)
          have h := hvs_eq k hk
          dsimp only [subD, D]
          simpa only [Nat.zero_add, hρ'_eq] using h
    refine ⟨?_, ?_⟩
    · rw [MTT.eval_node, BTA.run_node]
      exact htier (M.rule q s)
    · rw [MTT.eval_node]
      have hstep : ((bridgeBTA M label eΩ).run (.node s ch) q ρ).2 =
          exprLive M label eΩ lk ρ (M.rule q s) := by
        rw [BTA.run_node]; rfl
      rw [hstep]
      have hroot := hsound (M.rule q s)
      cases hlive : exprLive M label eΩ lk ρ (M.rule q s) with
      | none =>
        rw [hlive] at hroot
        exact hroot
      | some ord =>
        rw [hlive] at hroot
        rcases ord with ⟨ordList, hnd⟩
        rcases hroot with ⟨hfat, vs, hvlen, hout, hmap⟩
        refine ⟨hfat, vs, hvlen, hout, fun idx hidx => ?_⟩
        have hlen_p : vs.length = (exprPieces M label eΩ lk ρ (M.rule q s)).length := by
          have := congrArg List.length hmap
          simpa using this
        have hget : (vs.map eraseRight)[idx]'(by simpa using hidx) =
            ((exprPieces M label eΩ lk ρ (M.rule q s)).map
              (fun p => treeYield binYieldLabel (p.eval subD)))[idx]'(by
                simpa [← hlen_p] using hidx) := by
          simp only [hmap]
        simp only [List.getElem_map] at hget
        rw [hget]
        have hidx_p : idx < (exprPieces M label eΩ lk ρ (M.rule q s)).length := hlen_p ▸ hidx
        have hrule : D.eval (.node s ch)
            ⟨q, ρ, ⟨idx, by have := hnd.length_le_card; simp at this; omega⟩⟩ =
            ((exprPieces M label eΩ lk ρ (M.rule q s))[idx]).eval subD := by
          refine (TDTT_R.eval_node D s ch
            ⟨q, ρ, ⟨idx, by have := hnd.length_le_card; simp at this; omega⟩⟩).trans ?_
          dsimp only [D, bridgeTDTTR, lk, B, subD]
          rw [List.getElem?_eq_getElem hidx_p]
          rfl
        rw [hrule]

/-! ## Theorem `thm:bridge` (`main.tex:1005-1009`) -/

/-- Theorem `thm:bridge` (`main.tex:1005-1009`; Engelfriet–Maneth 1999, Theorem 18 + Claim
`clm:clarification-mtt`): for every `k ≥ 1`, if `L' ∈ Image(SO(MTT^{k+1}))` and `L'` is
`d`-complete for `L`, then `L ∈ Image(SO(MTT^k))`. -/
theorem bridge_theorem {k : ℕ} (hk : 1 ≤ k) {Ω : Type u} {Θ : Type w}
    [Fintype Ω] [DecidableEq Ω] [Fintype Θ] [DecidableEq Θ]
    {L : Set (List Ω)} {L' : Set (List (Ω ⊕ Θ))}
    (hL' : L' ∈ ImageSOMTTPow (k + 1) (Ω ⊕ Θ)) (hdc : IsDComplete L L') :
    L ∈ ImageSOMTTPow k Ω := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let eΩ := Fintype.equivFin Ω
  rcases Set.eq_empty_or_nonempty L with rfl | ⟨v₀, hv₀⟩
  · let φ : RankedTree emptyRankedAlphabet → List Ω := fun t => by
      cases t with | node s _ => exact PEmpty.elim s
    let idEmpty : MTT emptyRankedAlphabet emptyRankedAlphabet :=
      { Q := Unit, paramRank := fun _ => 0, q₀ := (), hinit := rfl
        rule := fun _ s => PEmpty.elim s }
    let toEmpty : MTT emptyRankedAlphabet (stringRankedAlphabet Ω) :=
      { Q := Unit, paramRank := fun _ => 0, q₀ := (), hinit := rfl
        rule := fun _ s => PEmpty.elim s }
    have hpow : ∀ m : ℕ, IsSOMTTPow (m + 1) φ := by
      intro m
      rw [isSOMTTPow_iff]
      induction m with
      | zero =>
        rw [isMTTPow_one_iff, isMTT_iff]
        exact ⟨toEmpty, funext fun t => by cases t with | node s _ => exact PEmpty.elim s⟩
      | succ m ih =>
        have hid : IsMTTPow 1 idEmpty.run := by
          rw [isMTTPow_one_iff, isMTT_iff]; exact ⟨idEmpty, rfl⟩
        have hcomp := isMTTPow_comp (j := 0) (k := m) hid ih
        have heq : (stringToTree ∘ φ) ∘ idEmpty.run = stringToTree ∘ φ :=
          funext fun t => by cases t with | node s _ => exact PEmpty.elim s
        simpa [heq] using hcomp
    rw [mem_imageSOMTTPow_iff]
    refine ⟨emptyRankedAlphabet, φ, hpow k', ?_⟩
    ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro t
    cases t with | node s _ => exact PEmpty.elim s
  · rcases (mem_imageSOMTTPow_iff L').1 hL' with ⟨Γ, φ', hφ', hrange'⟩
    rcases (isSOMTTPow_succ_succ_iff k' φ').1 hφ' with ⟨Δ, label, f, hf, hφ'_eq⟩
    have hroot_spec : ∀ {Ξ : RankedAlphabet.{0}} (M : MTT Ξ Δ) (s : RankedTree Ξ),
        let B := bridgeBTA M label eΩ
        let D := bridgeTDTTR M label eΩ
        let acc : B.Q → Bool := fun st => (st M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2.isSome
        let Dstar := D.guard B acc (wordToBinTree v₀)
        (acc (B.run s) = true →
          treeYield binYieldLabel (Dstar.run s) = eraseRight (treeYield label (M.run s))) ∧
        (acc (B.run s) = false →
          HasDupInnerBlock (treeYield label (M.run s)) ∧
          treeYield binYieldLabel (Dstar.run s) = v₀) := by
      intro Ξ M s B D acc Dstar
      have hm := (bridge_main M label eΩ s M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2
      have hρ0 : (fun j : Fin (M.paramRank M.q₀) =>
          tierOfList eΩ (treeYield label (Fin.elim0 (M.hinit ▸ j)))) =
          fun j => Fin.elim0 (M.hinit ▸ j) := funext fun j => Fin.elim0 (M.hinit ▸ j)
      have hguard := D.guard_run B acc (wordToBinTree v₀) s
      constructor
      · intro hacc
        rw [hguard]
        simp only [hacc, ↓reduceIte]
        cases hopt : (B.run s M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2 with
        | none => simp [acc, hopt] at hacc
        | some ord =>
          rcases ord with ⟨ordList, hnd⟩
          have hnil : ordList = [] := by
            cases ordList with
            | nil => rfl
            | cons j _ => exact Fin.elim0 (M.hinit ▸ j)
          subst hnil
          have h1 := hm
          simp only [hρ0, ← MTT.run_eq] at h1
          rw [hopt] at h1
          rcases h1.2 with ⟨vs, hvlen, hout, hvs⟩
          cases vs with
          | nil => simp at hvlen
          | cons v vs' =>
            cases vs' with
            | nil =>
              have h0 := hvs 0 (by simp)
              rw [TDTT_R.run_eq]
              dsimp only [D, bridgeTDTTR]
              rw [hout, List.map_nil, intercalateWords]
              exact h0.symm
            | cons _ _ => simp at hvlen
      · intro hacc
        rw [hguard]
        simp only [hacc, Bool.false_eq_true, ↓reduceIte, treeYield_wordToBinTree, and_true]
        cases hopt : (B.run s M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2 with
        | some ord => simp [acc, hopt] at hacc
        | none =>
          have h1 := hm
          simp only [hρ0, ← MTT.run_eq] at h1
          rw [hopt] at h1
          exact h1
    have hrange_eq : ∀ {Ξ : RankedAlphabet.{0}} (M : MTT Ξ Δ) (g : RankedTree Γ → RankedTree Ξ),
        f = M.run ∘ g →
        let B := bridgeBTA M label eΩ
        let D := bridgeTDTTR M label eΩ
        let acc : B.Q → Bool := fun st => (st M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2.isSome
        let Dstar := D.guard B acc (wordToBinTree v₀)
        Set.range (treeYield binYieldLabel ∘ Dstar.run ∘ g) = L := by
      intro Ξ M g hfg B D acc Dstar
      ext u
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨t, rfl⟩
        have hs := hroot_spec M (g t)
        cases hacc : acc (B.run (g t)) with
        | true =>
          rw [hs.1 hacc]
          have hmem' : treeYield label (M.run (g t)) ∈ L' := by
            rw [← hrange']
            refine ⟨t, ?_⟩
            rw [hφ'_eq, Function.comp_apply, hfg, Function.comp_apply]
          rw [← ((isDComplete_iff L L').1 hdc).2]
          exact Set.mem_image_of_mem eraseRight hmem'
        | false =>
          rw [(hs.2 hacc).2]
          exact hv₀
      · intro hu
        rcases (isDeltaComplete_iff L L').1 ((isDComplete_iff L L').1 hdc).1 u hu with
          ⟨ws, hdist, hmem'⟩
        rw [← hrange'] at hmem'
        rcases hmem' with ⟨t, ht⟩
        have hnodup := not_hasDupInnerBlock_interleaveSep u ws hdist
        have hmt : treeYield label (M.run (g t)) = interleaveSep u ws := by
          rw [← ht, hφ'_eq, Function.comp_apply, hfg, Function.comp_apply]
        have hs := hroot_spec M (g t)
        have hacc : acc (B.run (g t)) = true := by
          cases h : acc (B.run (g t)) with
          | true => rfl
          | false => exact absurd (hmt ▸ (hs.2 h).1) hnodup
        refine ⟨t, ?_⟩
        rw [hs.1 hacc, hmt, eraseRight_interleaveSep]
    rw [mem_imageSOMTTPow_iff]
    cases k' with
    | zero =>
      rcases (isMTT_iff f).1 ((isMTTPow_one_iff f).1 hf) with ⟨M, rfl⟩
      let B := bridgeBTA M label eΩ
      let D := bridgeTDTTR M label eΩ
      let acc : B.Q → Bool := fun st => (st M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2.isSome
      let Dstar := D.guard B acc (wordToBinTree v₀)
      refine ⟨Γ, treeYield binYieldLabel ∘ Dstar.run, ?_, hrange_eq M id rfl⟩
      rw [isSOMTTPow_iff, isMTTPow_one_iff, isMTT_iff]
      refine ⟨yieldTDTTRToMTT binYieldLabel Dstar, ?_⟩
      funext t
      calc (yieldTDTTRToMTT binYieldLabel Dstar).run t
          = stringToTree (treeToString ((yieldTDTTRToMTT binYieldLabel Dstar).run t)) :=
            (stringToTree_treeToString _).symm
        _ = stringToTree (treeYield binYieldLabel (Dstar.run t)) :=
            congrArg stringToTree (yieldTDTTRToMTT_run binYieldLabel Dstar t)
    | succ k'' =>
      rcases (isMTTPow_succ_succ_iff f).1 hf with ⟨Ξ, g, h, hg, hh, rfl⟩
      rcases (isMTT_iff h).1 hh with ⟨M, rfl⟩
      let B := bridgeBTA M label eΩ
      let D := bridgeTDTTR M label eΩ
      let acc : B.Q → Bool := fun st => (st M.q₀ (fun j => Fin.elim0 (M.hinit ▸ j))).2.isSome
      let Dstar := D.guard B acc (wordToBinTree v₀)
      have hdg : IsMTTPow (k'' + 1) (Dstar.run ∘ g) := isMTTPow_comp_tdttR hg Dstar
      let My := yieldTDTTRToMTT binYieldLabel (TDTT_R.id (binYieldAlphabet Ω))
      have hMy : My.run = stringToTree ∘ treeYield binYieldLabel := by
        funext t
        calc My.run t = stringToTree (treeToString (My.run t)) :=
              (stringToTree_treeToString _).symm
          _ = stringToTree (treeYield binYieldLabel (TDTT_R.id (binYieldAlphabet Ω) |>.run t)) :=
              congrArg stringToTree (yieldTDTTRToMTT_run binYieldLabel _ t)
          _ = stringToTree (treeYield binYieldLabel t) := by rw [TDTT_R.id_run]
      have hMy_pow : IsMTTPow 1 My.run := by
        rw [isMTTPow_one_iff, isMTT_iff]; exact ⟨My, rfl⟩
      have hcomp : IsMTTPow (k'' + 2) (My.run ∘ (Dstar.run ∘ g)) := by
        have h := isMTTPow_comp (j := k'') (k := 0) hdg hMy_pow
        simpa [Nat.add_zero] using h
      have heq : My.run ∘ (Dstar.run ∘ g) =
          stringToTree ∘ (treeYield binYieldLabel ∘ Dstar.run ∘ g) := by
        rw [hMy]; rfl
      rw [heq] at hcomp
      exact ⟨Γ, treeYield binYieldLabel ∘ Dstar.run ∘ g, (isSOMTTPow_iff _).2 hcomp,
        hrange_eq M g rfl⟩

end Papers.arxiv_2301_09234

end

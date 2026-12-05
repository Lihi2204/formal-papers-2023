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

public import Papers.arxiv_2301_09234.FOPlanFormulas
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Rectangle Word Well-Formedness, Sorted Evaluation, and Base-Case Characterization

This module defines `ValidRectWord`, the sorted output evaluator `evalDomSet` / `evalRects` over
`DomElem I u`, proves that `evalDomSet` commutes with strictly ordered partitions, bridges full
rectangles (`R = 1`) back to `TwoDimFOInterp.eval`, and proves the exact `N = 0` base-case
equivalence `wfSat_wfExactOutput_iff`.

## Main definitions

* `Papers.arxiv_2301_09234.wordConMap`, `ValidRectWord`: canonical `wordCon` morphism and
  rectangle-word well-formedness invariant.
* `Papers.arxiv_2301_09234.domElemLetter`, `evalDomSet`, `rectDomSet`, `evalRects`: sorted
  output evaluation on subsets of `DomElem I u`.

## Main results

* `Papers.arxiv_2301_09234.evalDomSet_union_lt`, `evalDomSet_biUnion_list`: sorted evaluation
  commutes with strictly ordered partitions.
* `Papers.arxiv_2301_09234.evalRects_full_eq_eval`: full-word evaluation coincides with `I.eval`.
* `Papers.arxiv_2301_09234.wfSat_wfExactOutput_iff`: exact finite-output FO sentence equivalence
  for base case `N = 0`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO

private theorem snoc2_0 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 0 = a := by simp [Fin.snoc]

private theorem snoc2_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 1 = b := by simp [Fin.snoc]

private theorem snoc4_0 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 0 = a := by
  simp [Fin.snoc]

private theorem snoc4_1 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 1 = b := by
  simp [Fin.snoc]

private theorem snoc4_2 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 2 = c := by
  simp [Fin.snoc]

private theorem snoc4_3 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 3 = d := by
  simp [Fin.snoc]

/-! ## Canonical `wordCon` morphism, `ValidRectWord`, and `evalRects` -/

/-- Canonical morphism `Γ → (wordCon Γ n).Quotient`. -/
@[expose] def wordConMap (Γ : Type*) (n : ℕ) : Γ → (wordCon Γ n).Quotient :=
  fun c => (wordCon Γ n).mk' (FreeMonoid.of c)

/-- `FullCol M` is finite whenever `M` is a finite type. -/
theorem finite_fullCol {M : Type*} [Fintype M] : Finite (FullCol M) := by
  have _ : Finite (WithBot (FwdCol (RevMonoid M))) :=
    Finite.of_equiv (Option (FwdCol (RevMonoid M))) (Equiv.refl _)
  exact Finite.of_equiv (FwdCol M × WithBot (FwdCol (RevMonoid M))) toLex

/-- `FullCol M` is nonempty for any finite monoid `M`. -/
theorem nonempty_fullCol {M : Type*} [Monoid M] [Fintype M] : Nonempty (FullCol M) :=
  ⟨toLex (⟨⟨0, Fintype.card_pos_iff.2 ⟨1⟩⟩, 1⟩, ⊥)⟩

/-- Well-formedness invariant on annotated rectangle words `w : List (RectAlpha Γ H R)`. -/
@[expose] def ValidRectWord {Γ Ω : Type*} [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (C : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R)) : Prop :=
  let u := w.map Prod.fst
  let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
  (∃ v, I.Represents u v) ∧
  (∀ i : Fin w.length,
    colIso (colcombetFull (wordConMap Γ (I.qRank + 2)) u (castP i)) = w[i].2.1) ∧
  (∀ r : Fin R,
    (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
    (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2)) ∧
  (∀ r : Fin R,
    finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
    finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C) ∧
  (hasLo = true →
    (∃! l₁ : Fin w.length, w[l₁].2.2.2 0 = true) ∧
    (∃! l₂ : Fin w.length, w[l₂].2.2.2 1 = true) ∧
    ∀ l₁ l₂ : Fin w.length, w[l₁].2.2.2 0 = true → w[l₂].2.2.2 1 = true →
      (castP l₁, castP l₂) ∈ I.dom u) ∧
  (hasLo = false → ∀ z : Fin w.length, w[z].2.2.2 0 = false ∧ w[z].2.2.2 1 = false) ∧
  (hasHi = true →
    (∃! h₁ : Fin w.length, w[h₁].2.2.2 2 = true) ∧
    (∃! h₂ : Fin w.length, w[h₂].2.2.2 3 = true) ∧
    ∀ h₁ h₂ : Fin w.length, w[h₁].2.2.2 2 = true → w[h₂].2.2.2 3 = true →
      (castP h₁, castP h₂) ∈ I.dom u) ∧
  (hasHi = false → ∀ z : Fin w.length, w[z].2.2.2 2 = false ∧ w[z].2.2.2 3 = false)

/-- Unique output letter assigned to `d : DomElem I u` when `I.Represents u v`. -/
noncomputable def domElemLetter {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (d : DomElem I u) : Ω :=
  Classical.choose ((TwoDimFOInterp.mem_dom_iff I u d.val).1 d.mem)

theorem domElemLetter_spec {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (d : DomElem I u) : I.relLetter u (domElemLetter I d) d.val :=
  Classical.choose_spec ((TwoDimFOInterp.mem_dom_iff I u d.val).1 d.mem)

theorem domElemLetter_eq_of_relLetter {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) {d : DomElem I u} {c : Ω}
    (hc : I.relLetter u c d.val) : domElemLetter I d = c := by
  rcases hvalid with ⟨v, hv⟩
  rcases (TwoDimFOInterp.represents_iff I u v).1 hv with ⟨e, hlet, _⟩
  have h1 := (hlet ⟨d.val, d.mem⟩ (domElemLetter I d)).1 (domElemLetter_spec I d)
  have h2 := (hlet ⟨d.val, d.mem⟩ c).1 hc
  exact h1.symm.trans h2

/-- Sorted output string emitted by `S : Finset (DomElem I u)` under `domElemLinearOrder`. -/
noncomputable def evalDomSet {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) (S : Finset (DomElem I u)) : List Ω :=
  let _ := domElemLinearOrder I hvalid
  (S.sort (· ≤ ·)).map (domElemLetter I)

theorem evalDomSet_empty {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) : evalDomSet I hvalid ∅ = [] := by
  simp [evalDomSet]

theorem evalDomSet_length {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) (S : Finset (DomElem I u)) :
    (evalDomSet I hvalid S).length = S.card := by
  let _ := domElemLinearOrder I hvalid
  simp [evalDomSet]

/-- Pairwise strictly ordered union splits `Finset.sort` as list append. -/
private theorem finset_sort_union_lt {α : Type*} [LinearOrder α] [DecidableEq α]
    (S₁ S₂ : Finset α) (hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun a ha1 ha2 =>
    lt_irrefl a (hlt a ha1 a ha2)
  have hnd1 : (S₁.sort (· ≤ ·)).Nodup := S₁.sort_nodup (· ≤ ·)
  have hnd2 : (S₂.sort (· ≤ ·)).Nodup := S₂.sort_nodup (· ≤ ·)
  have hnd_app : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Nodup :=
    List.nodup_append.2 ⟨hnd1, hnd2, fun a ha1 b hb2 hab => by
      subst hab
      exact Finset.disjoint_left.1 hdisj ((Finset.mem_sort _).1 ha1) ((Finset.mem_sort _).1 hb2)⟩
  have hperm : ((S₁ ∪ S₂).sort (· ≤ ·)).Perm (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd_app).2 fun a => by
      simp only [Finset.mem_sort, Finset.mem_union, List.mem_append]
  have hpw : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_append.2 ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun a ha b hb => le_of_lt (hlt a ((Finset.mem_sort _).1 ha) b ((Finset.mem_sort _).1 hb))⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hpw

theorem evalDomSet_union_lt {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) (S₁ S₂ : Finset (DomElem I u))
    (hlt : let _ := domElemLinearOrder I hvalid; ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    let _ := domElemDecEq I u
    evalDomSet I hvalid (S₁ ∪ S₂) = evalDomSet I hvalid S₁ ++ evalDomSet I hvalid S₂ := by
  let _ := domElemLinearOrder I hvalid
  let _ := domElemDecEq I u
  have h1 : (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) :=
    finset_sort_union_lt S₁ S₂ hlt
  change ((S₁ ∪ S₂).sort (· ≤ ·)).map (domElemLetter I) = _
  rw [h1, List.map_append]; rfl

theorem evalDomSet_biUnion_list {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) (Ss : List (Finset (DomElem I u)))
    (hlt : let _ := domElemLinearOrder I hvalid
      ∀ (i j : ℕ) (hi : i < Ss.length) (hj : j < Ss.length), i < j →
        ∀ a ∈ Ss[i], ∀ b ∈ Ss[j], a < b) :
    let _ := domElemDecEq I u
    Ss.flatMap (evalDomSet I hvalid) = evalDomSet I hvalid (Ss.foldr (· ∪ ·) ∅) := by
  let _ := domElemLinearOrder I hvalid
  let _ := domElemDecEq I u
  induction Ss with
  | nil => simp [evalDomSet_empty]
  | cons S rest ih =>
    simp only [List.flatMap_cons, List.foldr_cons]
    have hrest : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length), i < j →
        ∀ a ∈ rest[i], ∀ b ∈ rest[j], a < b := fun i j hi hj hij =>
      hlt (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    rw [ih hrest]
    symm
    refine evalDomSet_union_lt I hvalid S (rest.foldr (· ∪ ·) ∅) fun a ha b hb => ?_
    have hex : ∃ (j : ℕ) (hj : j < rest.length), b ∈ rest[j] := by
      clear ih hrest hlt
      induction rest with
      | nil => simp at hb
      | cons T ts iht =>
        simp only [List.foldr_cons, Finset.mem_union] at hb
        rcases hb with hT | hts
        · exact ⟨0, Nat.succ_pos _, hT⟩
        · obtain ⟨j, hj, hbj⟩ := iht hts
          exact ⟨j + 1, Nat.succ_lt_succ hj, hbj⟩
    obtain ⟨j, hj, hbj⟩ := hex
    exact hlt 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos _) a ha b hbj

/-- Active domain subset of `DomElem I (w.map Prod.fst)` cut out by `InRectDom`. -/
noncomputable def rectDomSet {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R)) :
    Finset (DomElem I (w.map Prod.fst)) := by
  classical
  let _ := domElemFintype I (w.map Prod.fst)
  exact Finset.univ.filter fun d =>
    InRectDom I loStrict hiStrict hasLo hasHi w
      (d.val.1.cast (List.length_map Prod.fst)) (d.val.2.cast (List.length_map Prod.fst))

theorem mem_rectDomSet {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R))
    (d : DomElem I (w.map Prod.fst)) :
    d ∈ rectDomSet I loStrict hiStrict hasLo hasHi w ↔
      InRectDom I loStrict hiStrict hasLo hasHi w
        (d.val.1.cast (List.length_map Prod.fst)) (d.val.2.cast (List.length_map Prod.fst)) := by
  classical
  let _ := domElemFintype I (w.map Prod.fst)
  simp [rectDomSet]

/-- Target output word of an annotated rectangle word `w`. -/
noncomputable def evalRects {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R)) : List Ω := by
  classical
  exact if hvalid : ∃ v, I.Represents (w.map Prod.fst) v then
    evalDomSet I hvalid (rectDomSet I loStrict hiStrict hasLo hasHi w)
  else []

theorem evalRects_eq_of_valid {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R))
    (hvalid : ∃ v, I.Represents (w.map Prod.fst) v) :
    evalRects I loStrict hiStrict hasLo hasHi w =
      evalDomSet I hvalid (rectDomSet I loStrict hiStrict hasLo hasHi w) := by
  classical
  unfold evalRects
  exact dite_eq_left hvalid

theorem evalRects_eq_nil_of_invalid {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R))
    (hinv : ¬ ∃ v, I.Represents (w.map Prod.fst) v) :
    evalRects I loStrict hiStrict hasLo hasHi w = [] := by
  classical
  unfold evalRects
  exact dite_eq_right hinv

/-- When `R = 1` covers all pairs with no interval bounds, `evalRects` equals `I.eval`. -/
theorem evalRects_full_eq_eval {Γ Ω : Type*} {H : ℕ} (I : TwoDimFOInterp Γ Ω)
    (w : List (RectAlpha Γ H 1))
    (hall : ∀ i : Fin w.length, (w[i].2.2.1 0).1 = true ∧ (w[i].2.2.1 0).2 = true) :
    evalRects I false false false false w = I.eval (w.map Prod.fst) := by
  by_cases hvalid : ∃ v, I.Represents (w.map Prod.fst) v
  · rw [evalRects_eq_of_valid I false false false false w hvalid]
    rcases hvalid with ⟨v, hv⟩
    rw [I.eval_eq_of_represents hv]
    rcases (TwoDimFOInterp.represents_iff I (w.map Prod.fst) v).1 hv with ⟨e, hlet, hle⟩
    let _ := domElemLinearOrder I ⟨v, hv⟩
    let _ := domElemFintype I (w.map Prod.fst)
    have hfull : rectDomSet I false false false false w = Finset.univ := by
      ext d
      simp only [mem_rectDomSet, Finset.mem_univ, iff_true, inRectDom_iff, inCurInt_iff,
        Bool.false_eq_true, false_implies, true_and]
      refine ⟨by simpa using d.mem, 0, (hall _).1, (hall _).2⟩
    rw [hfull]
    let iso : DomElem I (w.map Prod.fst) ≃o Fin v.length :=
      { toFun := fun d => e ⟨d.val, d.mem⟩
        invFun := fun i => ⟨(e.symm i).1, (e.symm i).2⟩
        left_inv := fun d => by apply DomElem.ext; exact congrArg Subtype.val (e.symm_apply_apply _)
        right_inv := fun i => by simp
        map_rel_iff' := fun {a b} => (hle ⟨a.val, a.mem⟩ ⟨b.val, b.mem⟩).symm }
    have hsort : (Finset.univ : Finset (DomElem I (w.map Prod.fst))).sort (· ≤ ·) =
        (List.finRange v.length).map iso.symm := by
      have hperm : ((Finset.univ : Finset (DomElem I (w.map Prod.fst))).sort (· ≤ ·)).Perm
          ((List.finRange v.length).map iso.symm) :=
        (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
          ((List.nodup_finRange _).map iso.symm.injective)).2 fun d => by
            simp only [Finset.mem_sort, Finset.mem_univ, List.mem_map, List.mem_finRange, true_and,
              true_iff]
            exact ⟨iso d, iso.symm_apply_apply d⟩
      have hpw : ((List.finRange v.length).map iso.symm).Pairwise (· ≤ ·) :=
        List.pairwise_map.2 <|
          (List.pairwise_lt_finRange _).imp fun {a b} hab => iso.symm.monotone (le_of_lt hab)
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) hpw
    change ((Finset.univ : Finset (DomElem I (w.map Prod.fst))).sort (· ≤ ·)).map
      (domElemLetter I) = v
    rw [hsort, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
    refine domElemLetter_eq_of_relLetter I ⟨v, hv⟩ ?_
    exact (hlet ⟨(iso.symm ⟨i, hi2⟩).val, (iso.symm ⟨i, hi2⟩).mem⟩ _).2 (by
      have heq : e ⟨(iso.symm ⟨i, hi2⟩).val, (iso.symm ⟨i, hi2⟩).mem⟩ = ⟨i, hi2⟩ :=
        iso.apply_symm_apply ⟨i, hi2⟩
      exact congrArg (fun j : Fin v.length => v[j]) heq)
  · rw [evalRects_eq_nil_of_invalid I false false false false w hvalid,
      I.eval_eq_nil_of_not_represents hvalid]

/-- `wfExactOutputFrom` characterizes the sorted suffix of a `DomElem` subset above `lo`. -/
private theorem wfSat_wfExactOutputFrom_iff {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (P : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2))
    (w : List (RectAlpha Γ H R)) (hvalid : ∃ v, I.Represents (w.map Prod.fst) v)
    (hPdom : ∀ x y : Fin w.length, wfSat w P ![x, y] →
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
        I.dom (w.map Prod.fst)) :
    ∀ {k : ℕ} (v : Fin k → Ω) (lo₁ lo₂ : Fin w.length)
      (hlo : (lo₁.cast (List.length_map Prod.fst).symm, lo₂.cast (List.length_map Prod.fst).symm) ∈
        I.dom (w.map Prod.fst)),
      let _ := domElemLinearOrder I hvalid
      let _ := domElemFintype I (w.map Prod.fst)
      let lo : DomElem I (w.map Prod.fst) := ⟨(_, _), hlo⟩
      let S : Finset (DomElem I (w.map Prod.fst)) := by
        classical
        exact Finset.univ.filter fun d =>
          wfSat w P ![d.val.1.cast (List.length_map Prod.fst),
            d.val.2.cast (List.length_map Prod.fst)] ∧ lo < d
      wfSat w (wfExactOutputFrom I P v) ![lo₁, lo₂] ↔ evalDomSet I hvalid S = List.ofFn v
  | 0, v, lo₁, lo₂, hlo => by
    let _ := domElemLinearOrder I hvalid
    let _ := domElemFintype I (w.map Prod.fst)
    let _ := domElemDecEq I (w.map Prod.fst)
    classical
    intro _ _ lo S
    rw [wfSat_iff_wfEval]
    simp only [wfExactOutputFrom_zero, wfEval_all, wfEval_imp, wfEval_not, wfEval_wfCall2,
      wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
      Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfInterpLt, List.ofFn_zero]
    constructor
    · intro h
      have hSe : S = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.2 fun d hd => ?_
        rcases (Finset.mem_filter.1 hd).2 with ⟨hPd, hlod⟩
        have hlt : I.relLt (w.map Prod.fst) lo.val d.val := hlod
        exact h (d.val.1.cast (List.length_map Prod.fst)) (d.val.2.cast (List.length_map Prod.fst))
          hPd (by simpa [lo] using hlt)
      rw [hSe, evalDomSet_empty]
    · intro h x y hP hlt
      let d : DomElem I (w.map Prod.fst) := ⟨(_, _), hPdom x y hP⟩
      have hdS : d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d] using hP, hlt⟩
      have hlen := evalDomSet_length I hvalid S
      rw [h] at hlen
      exact absurd (Finset.card_pos.2 ⟨d, hdS⟩) (by simp at hlen; omega)
  | k + 1, v, lo₁, lo₂, hlo => by
    let _ := domElemLinearOrder I hvalid
    let _ := domElemFintype I (w.map Prod.fst)
    let _ := domElemDecEq I (w.map Prod.fst)
    classical
    intro _ _ lo S
    rw [wfSat_iff_wfEval]
    simp only [wfExactOutputFrom_succ, wfEval_ex, wfEval_inf, wfEval_all, wfEval_imp,
      wfEval_wfCall2, wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar,
      snoc2_0, snoc2_1, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfInterpLt, wfSat_wfInterpLe,
      wfSat_wfInterpLetter, List.ofFn_succ]
    constructor
    · rintro ⟨x, y, ⟨⟨⟨⟨hPxy, hlolt⟩, hlet⟩, hmin⟩, htail⟩⟩
      let d₀ : DomElem I (w.map Prod.fst) := ⟨(_, _), hPdom x y hPxy⟩
      let S' : Finset (DomElem I (w.map Prod.fst)) := Finset.univ.filter fun d =>
        wfSat w P ![d.val.1.cast (List.length_map Prod.fst),
          d.val.2.cast (List.length_map Prod.fst)] ∧ d₀ < d
      have htail' :=
        (wfSat_wfExactOutputFrom_iff I P w hvalid hPdom (v ∘ Fin.succ) x y d₀.mem).1 htail
      have hS_eq : S = ({d₀} : Finset _) ∪ S' := by
        ext d
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hPd, hlod⟩
          have hlt' : I.relLt (w.map Prod.fst) lo.val d.val := hlod
          have hle : d₀ ≤ d :=
            hmin (d.val.1.cast (List.length_map Prod.fst)) (d.val.2.cast (List.length_map Prod.fst))
              ⟨hPd, by simpa [lo] using hlt'⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hPd, hlt⟩
        · rintro (rfl | ⟨hPd, hd0d⟩)
          · exact ⟨by simpa [d₀] using hPxy, hlolt⟩
          · exact ⟨hPd, lt_trans hlolt hd0d⟩
      have hunion := evalDomSet_union_lt I hvalid {d₀} S' (fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha]; exact (Finset.mem_filter.1 hb).2.2)
      rw [hS_eq, hunion]
      have hsing : evalDomSet I hvalid {d₀} = [v 0] := by
        simp [evalDomSet, domElemLetter_eq_of_relLetter I hvalid (d := d₀) hlet]
      rw [hsing, List.singleton_append]
      exact congrArg (v 0 :: ·) htail'
    · intro heval
      have hne : S.Nonempty := Finset.card_pos.1 (by
        have hlen := evalDomSet_length I hvalid S; rw [heval] at hlen; simp at hlen; omega)
      let d₀ := S.min' hne
      have hd₀_mem : d₀ ∈ S := Finset.min'_mem S hne
      rcases (Finset.mem_filter.1 hd₀_mem).2 with ⟨hPd₀, hlod₀⟩
      let x := d₀.val.1.cast (List.length_map Prod.fst)
      let y := d₀.val.2.cast (List.length_map Prod.fst)
      let S' : Finset (DomElem I (w.map Prod.fst)) := Finset.univ.filter fun d =>
        wfSat w P ![d.val.1.cast (List.length_map Prod.fst),
          d.val.2.cast (List.length_map Prod.fst)] ∧ d₀ < d
      have hS_eq : S = ({d₀} : Finset _) ∪ S' := by
        ext d
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · intro hd
          rcases eq_or_lt_of_le (Finset.min'_le S d (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩))
            with heq | hlt
          · exact Or.inl heq.symm
          · exact Or.inr ⟨hd.1, hlt⟩
        · rintro (rfl | ⟨hPd, hd0d⟩)
          · exact ⟨hPd₀, hlod₀⟩
          · exact ⟨hPd, lt_trans hlod₀ hd0d⟩
      have hunion := evalDomSet_union_lt I hvalid {d₀} S' (fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha]; exact (Finset.mem_filter.1 hb).2.2)
      rw [hS_eq, hunion] at heval
      have hsing : evalDomSet I hvalid {d₀} = [domElemLetter I d₀] := by simp [evalDomSet]
      rw [hsing, List.singleton_append, List.cons.injEq] at heval
      refine ⟨x, y, ⟨⟨⟨⟨hPd₀, hlod₀⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [← heval.1]; exact domElemLetter_spec I d₀
      · intro x' y' ⟨hPx', hlox'⟩
        let d' : DomElem I (w.map Prod.fst) := ⟨(_, _), hPdom x' y' hPx'⟩
        have hd'S : d' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [d'] using hPx',
          hlox'⟩
        exact Finset.min'_le S d' hd'S
      · exact (wfSat_wfExactOutputFrom_iff I P w hvalid hPdom (v ∘ Fin.succ) x y d₀.mem).2 heval.2

/-- Exact output characterization of `wfExactOutput` for base case `N = 0`. -/
theorem wfSat_wfExactOutput_iff {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R k : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool)
    (v : Fin k → Ω) (w : List (RectAlpha Γ H R))
    (hvalid : ∃ out, I.Represents (w.map Prod.fst) out) :
    wfSat w (wfExactOutput I loStrict hiStrict hasLo hasHi v) Empty.elim ↔
      evalRects I loStrict hiStrict hasLo hasHi w = List.ofFn v := by
  let _ := domElemLinearOrder I hvalid
  let _ := domElemFintype I (w.map Prod.fst)
  let _ := domElemDecEq I (w.map Prod.fst)
  classical
  rw [evalRects_eq_of_valid I loStrict hiStrict hasLo hasHi w hvalid]
  let P := wfInRectDom (H := H) (R := R) I loStrict hiStrict hasLo hasHi
  have hPdom : ∀ x y : Fin w.length, wfSat w P ![x, y] →
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
        I.dom (w.map Prod.fst) := fun x y h => ((wfSat_wfInRectDom ..).1 h).1
  cases k with
  | zero =>
    rw [wfSat_iff_wfEval]
    simp only [wfExactOutput_zero, wfEval_all, wfEval_not, wfEval_wfCall2, wfTermEval_wfBVar,
      snoc2_0, snoc2_1, wfSat_wfInRectDom, List.ofFn_zero]
    constructor
    · intro h
      have hem : rectDomSet I loStrict hiStrict hasLo hasHi w = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun d hd =>
          h _ _ ((mem_rectDomSet ..).1 hd)
      rw [hem, evalDomSet_empty]
    · intro h x y hxy
      let d : DomElem I (w.map Prod.fst) := ⟨(_, _), hxy.1⟩
      have hd : d ∈ rectDomSet I loStrict hiStrict hasLo hasHi w :=
        (mem_rectDomSet ..).2 (by simpa [d] using hxy)
      have hlen := evalDomSet_length I hvalid (rectDomSet I loStrict hiStrict hasLo hasHi w)
      rw [h] at hlen
      exact absurd (Finset.card_pos.2 ⟨d, hd⟩) (by simp at hlen; omega)
  | succ k =>
    rw [wfSat_iff_wfEval]
    simp only [wfExactOutput_succ, wfEval_ex, wfEval_inf, wfEval_all, wfEval_imp, wfEval_wfCall2,
      wfEval_wfCall4, wfTermEval_wfBVar, snoc2_0, snoc2_1, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
      wfSat_wfInterpLetter, wfSat_wfInterpLe, List.ofFn_succ]
    constructor
    · rintro ⟨x, y, ⟨⟨⟨hPxy, hlet⟩, hmin⟩, htail⟩⟩
      let d₀ : DomElem I (w.map Prod.fst) := ⟨(_, _), hPdom x y hPxy⟩
      let S' : Finset (DomElem I (w.map Prod.fst)) := Finset.univ.filter fun d =>
        wfSat w P ![d.val.1.cast (List.length_map Prod.fst),
          d.val.2.cast (List.length_map Prod.fst)] ∧ d₀ < d
      have htail' :=
        (wfSat_wfExactOutputFrom_iff I P w hvalid hPdom (v ∘ Fin.succ) x y d₀.mem).1 htail
      have hS_eq : rectDomSet I loStrict hiStrict hasLo hasHi w = ({d₀} : Finset _) ∪ S' := by
        ext d
        simp only [mem_rectDomSet, S', P, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, wfSat_wfInRectDom]
        constructor
        · intro hd
          have hle : d₀ ≤ d := hmin _ _ ((wfSat_wfInRectDom ..).2 hd)
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hd, hlt⟩
        · rintro (rfl | ⟨hd, _⟩)
          · simpa [d₀] using (wfSat_wfInRectDom ..).1 hPxy
          · exact hd
      have hunion := evalDomSet_union_lt I hvalid {d₀} S' (fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha]; exact (Finset.mem_filter.1 hb).2.2)
      rw [hS_eq, hunion]
      have hsing : evalDomSet I hvalid {d₀} = [v 0] := by
        simp [evalDomSet, domElemLetter_eq_of_relLetter I hvalid (d := d₀) hlet]
      rw [hsing, List.singleton_append]
      exact congrArg (v 0 :: ·) htail'
    · intro heval
      let S := rectDomSet I loStrict hiStrict hasLo hasHi w
      have hne : S.Nonempty := Finset.card_pos.1 (by
        have hlen := evalDomSet_length I hvalid S; rw [heval] at hlen; simp at hlen; omega)
      let d₀ := S.min' hne
      have hd₀ : d₀ ∈ S := Finset.min'_mem S hne
      let x := d₀.val.1.cast (List.length_map Prod.fst)
      let y := d₀.val.2.cast (List.length_map Prod.fst)
      let S' : Finset (DomElem I (w.map Prod.fst)) := Finset.univ.filter fun d =>
        wfSat w P ![d.val.1.cast (List.length_map Prod.fst),
          d.val.2.cast (List.length_map Prod.fst)] ∧ d₀ < d
      have hS_eq : S = ({d₀} : Finset _) ∪ S' := by
        ext d
        simp only [S, S', P, mem_rectDomSet, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and, wfSat_wfInRectDom]
        constructor
        · intro hd
          rcases eq_or_lt_of_le (Finset.min'_le S d ((mem_rectDomSet ..).2 hd)) with heq | hlt
          · exact Or.inl heq.symm
          · exact Or.inr ⟨hd, hlt⟩
        · rintro (rfl | ⟨hd, _⟩)
          · exact (mem_rectDomSet ..).1 hd₀
          · exact hd
      have hunion := evalDomSet_union_lt I hvalid {d₀} S' (fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha]; exact (Finset.mem_filter.1 hb).2.2)
      rw [show rectDomSet I loStrict hiStrict hasLo hasHi w = S from rfl, hS_eq, hunion] at heval
      have hsing : evalDomSet I hvalid {d₀} = [domElemLetter I d₀] := by simp [evalDomSet]
      rw [hsing, List.singleton_append, List.cons.injEq] at heval
      refine ⟨x, y, ⟨⟨⟨(wfSat_wfInRectDom ..).2 ((mem_rectDomSet ..).1 hd₀), ?_⟩, ?_⟩, ?_⟩⟩
      · rw [← heval.1]; exact domElemLetter_spec I d₀
      · intro x' y' hPx'
        let d' : DomElem I (w.map Prod.fst) := ⟨(_, _), hPdom x' y' hPx'⟩
        have hd'S : d' ∈ S :=
          (mem_rectDomSet ..).2 (by simpa [d'] using (wfSat_wfInRectDom ..).1 hPx')
        exact Finset.min'_le S d' hd'S
      · exact (wfSat_wfExactOutputFrom_iff I P w hvalid hPdom (v ∘ Fin.succ) x y d₀.mem).2 heval.2

end Papers.arxiv_2301_09234

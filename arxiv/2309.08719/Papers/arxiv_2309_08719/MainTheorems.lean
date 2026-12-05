module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08719.EvenPalindromeSimulation
public import Papers.arxiv_2309_08719.QueueFromRE
public import Papers.arxiv_2309_08719.RegularFinalization

import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Main Theorems: Palindrome Finalization Characterizes $\mathbf{RE}$

This module establishes the converse recursive-enumerability inclusion for computable finalizers
and combines Lemmas 1–3 (`QueueFromRE`, `QueueNormalForm`, `PalindromeSimulation`,
`EvenPalindromeSimulation`) to prove the main theorems and corollaries of the paper
(`main.tex:471-492`).

## Main results

* `Papers.arxiv_2309_08719.isRecursivelyEnumerable_finalizedLanguage_of_isPalindromial`:
  every language $L(G, F)$ with $F \in \mathbf{PAL}$ over a finite alphabet is recursively
  enumerable.
* `Papers.arxiv_2309_08719.theorem_re_iff_propagating_centerPalindrome`: Theorem 9
  (`theorem:RE`, `main.tex:471-475`), $L \in \mathbf{RE}$ iff $L = L(G, \{w\#w^R \mid w \in
  \{0, 1\}^*\})$ for a propagating CFG $G$.
* `Papers.arxiv_2309_08719.corollary_re_eq_cfPal`: Corollary 10 (`corollary:re`,
  `main.tex:481-484`), $\mathbf{RE} = \mathbf{CF_{PAL}}$.
* `Papers.arxiv_2309_08719.corollary_re_iff_propagating_evenPalindrome`: Corollary 11
  (`main.tex:487-492`), $L \in \mathbf{RE}$ iff $L = L(G, \{ww^R \mid w \in \{0, 1\}^*\})$
  for a propagating CFG $G$.
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Active nonterminals and finite reindexing of a context-free grammar -/

section ConverseRE

/-- Active nonterminals of a CFG: the start symbol plus all nonterminals appearing in rule heads
or right-hand sides. -/
private noncomputable def activeNT {T : Type*} (g : ContextFreeGrammar T) : Finset g.NT := by
  classical
  exact insert g.initial
    (g.rules.image (·.input) ∪
     g.rules.biUnion fun r =>
       (r.output.filterMap fun | .nonterminal A => some A | .terminal _ => none).toFinset)

private theorem mem_activeNT_initial {T : Type*} (g : ContextFreeGrammar T) :
    g.initial ∈ activeNT g := by
  classical
  simp [activeNT]

private theorem mem_activeNT_of_rule_input {T : Type*} {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) : r.input ∈ activeNT g := by
  classical
  simp only [activeNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨r, hr, rfl⟩)

private theorem mem_activeNT_of_rule_output {T : Type*} {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {A : g.NT}
    (hA : Symbol.nonterminal A ∈ r.output) : A ∈ activeNT g := by
  classical
  simp only [activeNT, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_filterMap]
  exact Or.inr (Or.inr ⟨r, hr, .nonterminal A, hA, rfl⟩)

private theorem produces_mem_activeNT {T : Type*} {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (hp : g.Produces u v)
    (hu : ∀ A : g.NT, Symbol.nonterminal A ∈ u → A ∈ activeNT g) :
    ∀ A : g.NT, Symbol.nonterminal A ∈ v → A ∈ activeNT g := by
  rcases hp with ⟨r, hr, hrw⟩
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  intro A hA
  simp only [List.mem_append] at hA
  rcases hA with (hA | hA) | hA
  · exact hu A (by simp [hA])
  · exact mem_activeNT_of_rule_output hr hA
  · exact hu A (by simp [hA])

private theorem derives_mem_activeNT {T : Type*} {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (hd : g.Derives u v)
    (hu : ∀ A : g.NT, Symbol.nonterminal A ∈ u → A ∈ activeNT g) :
    ∀ A : g.NT, Symbol.nonterminal A ∈ v → A ∈ activeNT g := by
  induction hd with
  | refl => exact hu
  | tail _ hp ih => exact produces_mem_activeNT hp ih

/-- Equivalence `Symbol T N ≃ T ⊕ N`. -/
private def symbolEquivSum (T N : Type) : Symbol T N ≃ T ⊕ N where
  toFun
    | .terminal t => .inl t
    | .nonterminal A => .inr A
  invFun
    | .inl t => .terminal t
    | .inr A => .nonterminal A
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Local `Primcodable` instance on `Symbol T (Fin m)` via `T ⊕ Fin m`. -/
@[instance_reducible]
private def instPrimcodableSymbolFin (T : Type) [Primcodable T] (m : ℕ) :
    Primcodable (Symbol T (Fin m)) :=
  Primcodable.ofEquiv (T ⊕ Fin m) (symbolEquivSum T (Fin m))

/-- Local `Fintype` instance on `Symbol T (Fin m)` when `[Fintype T]`. -/
@[instance_reducible]
private def instFintypeSymbolFin (T : Type) [Fintype T] (m : ℕ) :
    Fintype (Symbol T (Fin m)) :=
  Fintype.ofEquiv (T ⊕ Fin m) (symbolEquivSum T (Fin m)).symm

/-- Equality of two computable functions is a computable predicate. -/
private theorem computablePred_eq {α β : Type} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a = g a := by
  classical
  exact (Primrec.eq.decide.to_comp.comp hf hg).computablePred

/-- Indexed characterization of a single CFG rewriting step `u = p ++ [A] ++ q`,
`v = p ++ out ++ q` using only `List.getElem?` and `List.length`. -/
private theorem rewrites_iff_indexed {T N : Type} (r : ContextFreeRule T N)
    (u v : List (Symbol T N)) :
    r.Rewrites u v ↔
      ∃ i < u.length,
        u[i]? = some (.nonterminal r.input) ∧
        v.length + 1 = u.length + r.output.length ∧
        (∀ j < i, v[j]? = u[j]?) ∧
        (∀ j < r.output.length, v[i + j]? = r.output[j]?) ∧
        (∀ j < u.length - (i + 1), v[i + r.output.length + j]? = u[i + 1 + j]?) := by
  constructor
  · intro hrw
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    refine ⟨p.length, by simp, ?_, by simp; omega, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
      simp
    · intro j hj
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hj,
        List.getElem?_append_left hj]
    · intro j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left hj]
    · intro j hj
      have hsub : p.length + r.output.length + j - (p.length + r.output.length) = j := by omega
      have hsub2 : p.length + 1 + j - (p.length + 1) = j := by omega
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
      simp only [List.length_append, List.length_singleton, hsub, hsub2]
  · rintro ⟨i, hi, hui, hlen, hpre, hmid, hsuf⟩
    have hu_eq : u = u.take i ++ [.nonterminal r.input] ++ u.drop (i + 1) := by
      refine List.ext_getElem? fun k => ?_
      by_cases hk1 : k < i
      · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_take_of_lt hk1]
      · by_cases hk2 : k = i
        · subst hk2
          rw [List.append_assoc, List.getElem?_append_right (by simp)]
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.sub_self,
            List.cons_append, List.getElem?_cons_zero]
          exact hui
        · have hk3 : i + 1 ≤ k := by omega
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
          have hidx : i + 1 + (k - (min i u.length + 1)) = k := by omega
          simp only [List.length_append, List.length_take, List.length_singleton, hidx]
    have hv_eq : v = u.take i ++ r.output ++ u.drop (i + 1) := by
      refine List.ext_getElem? fun k => ?_
      by_cases hk1 : k < i
      · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_take_of_lt hk1]
        exact hpre k hk1
      · by_cases hk2 : k < i + r.output.length
        · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega)]
          have hsub : k - min i u.length = k - i := by omega
          rw [List.length_take, hsub]
          have hk_eq : i + (k - i) = k := by omega
          simpa [hk_eq] using hmid (k - i) (by omega)
        · by_cases hk3 : k < v.length
          · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
            have hmin : min i u.length = i := Nat.min_eq_left (Nat.le_of_lt hi)
            simp only [List.length_append, List.length_take, hmin]
            have hj : k - (i + r.output.length) < u.length - (i + 1) := by omega
            have hkeq : i + r.output.length + (k - (i + r.output.length)) = k := by omega
            simpa [hkeq] using hsuf (k - (i + r.output.length)) hj
          · have hge_rhs : (u.take i ++ r.output ++ u.drop (i + 1)).length ≤ k := by
              simp only [List.length_append, List.length_take, List.length_drop]
              omega
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hk3), List.getElem?_eq_none hge_rhs]
    rw [hu_eq, hv_eq]
    exact ContextFreeRule.rewrites_of_exists_parts r (u.take i) (u.drop (i + 1))

/-- Generic converse RE theorem: if `F` induces a computable predicate on finite-alphabet
reindexed sentential forms of `g`, then `finalizedLanguage g W F` is recursively enumerable. -/
private theorem isRecursivelyEnumerable_finalizedLanguage_of_computable_reindexed
    {T : Type} [Finite T] [Primcodable T] (g : ContextFreeGrammar T)
    (W : Set (Symbol T g.NT)) (F : Language W) :
    let A := activeNT g
    let e : ↥A ≃ Fin A.card := A.equivFin
    let liftSym : Symbol T (Fin A.card) → Symbol T g.NT := fun
      | .terminal t => .terminal t
      | .nonterminal k => .nonterminal (e.symm k).1
    let : Primcodable (Symbol T (Fin A.card)) := instPrimcodableSymbolFin T A.card
    ComputablePred (fun xs : List (Symbol T (Fin A.card)) => weakId W (xs.map liftSym) ∈ F) →
    IsRecursivelyEnumerable (finalizedLanguage g W F) := by
  classical
  intro A e liftSym _ hF
  have : Fintype T := Fintype.ofFinite T
  let : Fintype (Symbol T (Fin A.card)) := instFintypeSymbolFin T A.card
  let m := A.card
  let initIdx : Fin m := e ⟨g.initial, mem_activeNT_initial g⟩
  let lowerSym : ∀ s : Symbol T g.NT, (∀ X, s = .nonterminal X → X ∈ A) → Symbol T (Fin m) :=
    fun s hs => match s with
      | .terminal t => .terminal t
      | .nonterminal X => .nonterminal (e ⟨X, hs X rfl⟩)
  have hlift_inj : Function.Injective liftSym := by
    intro x y h
    cases x <;> cases y <;> simp only [liftSym] at h
    · cases h; rfl
    · cases h
    · cases h
    · injection h with hX
      exact congrArg Symbol.nonterminal (e.symm.injective (Subtype.ext hX))
  have hlift_lower : ∀ (s : Symbol T g.NT) (hs : ∀ X, s = .nonterminal X → X ∈ A),
      liftSym (lowerSym s hs) = s := by
    intro s hs
    cases s with
    | terminal t => rfl
    | nonterminal X => simp [lowerSym, liftSym]
  have hpmap_lift : ∀ (p : Symbol T g.NT → Prop) (f : ∀ s, p s → Symbol T (Fin m))
      (xs : List (Symbol T g.NT)) (hxs : ∀ s ∈ xs, p s),
      (∀ s hs, liftSym (f s hs) = s) →
      (xs.pmap f hxs).map liftSym = xs := by
    intro p f xs hxs hf
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      simp only [List.pmap, List.map_cons, hf]
      exact congrArg (s :: ·) (ih _)
  -- Finite list of reindexed rules `(input, output)`.
  let rulesList : List (ContextFreeRule T (Fin m)) :=
    (g.rules.attach.image fun ⟨r, hr⟩ =>
      ⟨e ⟨r.input, mem_activeNT_of_rule_input hr⟩,
       r.output.pmap (fun s hs => lowerSym s fun X hX =>
         mem_activeNT_of_rule_output hr (hX ▸ hs)) (fun _ h => h)⟩).toList
  have hrules_mem : ∀ r' : ContextFreeRule T (Fin m),
      r' ∈ rulesList ↔
        ∃ r ∈ g.rules, r.input = (e.symm r'.input).1 ∧ r.output = r'.output.map liftSym := by
    intro r'
    simp only [rulesList, Finset.mem_toList, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, hr, by simp, ?_⟩
      exact (hpmap_lift _ _ r.output _ fun s _ => hlift_lower s _).symm
    · rintro ⟨r, hr, hin, hout⟩
      refine ⟨r, hr, ?_⟩
      cases r' with | mk i' o' =>
      simp only [ContextFreeRule.mk.injEq]
      refine ⟨?_, ?_⟩
      · apply e.symm.injective
        apply Subtype.ext
        simpa using hin
      · apply List.map_injective_iff.mpr hlift_inj
        rw [hpmap_lift _ _ r.output _ fun s _ => hlift_lower s _, hout]
  let g' : ContextFreeGrammar T :=
    { NT := Fin m
      initial := initIdx
      rules := rulesList.toFinset }
  have hprod_iff : ∀ u v : List (Symbol T (Fin m)),
      g'.Produces u v ↔ g.Produces (u.map liftSym) (v.map liftSym) := by
    intro u v
    constructor
    · rintro ⟨r', hr', hrw⟩
      have hr'L : r' ∈ rulesList := List.mem_toFinset.mp hr'
      obtain ⟨r, hr, hin, hout⟩ := (hrules_mem r').mp hr'L
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ⟨r, hr, ?_⟩
      have h1 : (p ++ [Symbol.nonterminal r'.input] ++ q).map liftSym =
          p.map liftSym ++ [Symbol.nonterminal r.input] ++ q.map liftSym := by
        simp [liftSym, hin]
      have h2 : (p ++ r'.output ++ q).map liftSym =
          p.map liftSym ++ r.output ++ q.map liftSym := by
        simp [hout]
      rw [h1, h2]
      exact ContextFreeRule.rewrites_of_exists_parts r (p.map liftSym) (q.map liftSym)
    · rintro ⟨r, hr, hrw⟩
      obtain ⟨p, q, hpq, hvq⟩ := hrw.exists_parts
      let r' : ContextFreeRule T (Fin m) :=
        ⟨e ⟨r.input, mem_activeNT_of_rule_input hr⟩,
         r.output.pmap (fun s hs => lowerSym s fun X hX =>
           mem_activeNT_of_rule_output hr (hX ▸ hs)) (fun _ h => h)⟩
      have hr'_out : r'.output.map liftSym = r.output :=
        hpmap_lift _ _ r.output _ fun s _ => hlift_lower s _
      have hr' : r' ∈ g'.rules := by
        change r' ∈ rulesList.toFinset
        rw [List.mem_toFinset, hrules_mem]
        exact ⟨r, hr, by simp [r'], hr'_out.symm⟩
      have hu_eq :
          u = u.take p.length ++ [Symbol.nonterminal r'.input] ++ u.drop (p.length + 1) := by
        apply List.map_injective_iff.mpr hlift_inj
        simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil,
          hpq]
        have h1 : (p ++ [Symbol.nonterminal r.input] ++ q).take p.length = p := by
          rw [List.append_assoc, List.take_left]
        have h2 : (p ++ [Symbol.nonterminal r.input] ++ q).drop (p.length + 1) = q := by
          have : p.length + 1 = (p ++ [Symbol.nonterminal r.input]).length := by simp
          rw [this, List.drop_left]
        rw [h1, h2]
        simp [r', liftSym]
      have hv_eq : v = u.take p.length ++ r'.output ++ u.drop (p.length + 1) := by
        apply List.map_injective_iff.mpr hlift_inj
        simp only [List.map_append, List.map_take, List.map_drop, hpq, hvq, hr'_out]
        have h1 : (p ++ [Symbol.nonterminal r.input] ++ q).take p.length = p := by
          rw [List.append_assoc, List.take_left]
        have h2 : (p ++ [Symbol.nonterminal r.input] ++ q).drop (p.length + 1) = q := by
          have : p.length + 1 = (p ++ [Symbol.nonterminal r.input]).length := by simp
          rw [this, List.drop_left]
        rw [h1, h2]
      refine ⟨r', hr', ?_⟩
      rw [hu_eq, hv_eq]
      exact ContextFreeRule.rewrites_of_exists_parts r' (u.take p.length) (u.drop (p.length + 1))
  -- Equivalence between `g.Generates y` and a finite derivation trace `D` in `g'`.
  let Sym := Symbol T (Fin m)
  let okSym : Sym → Bool := fun
    | .terminal _ => true
    | .nonterminal k => decide (Symbol.nonterminal (T := T) (e.symm k).1 ∈ W)
  let termOf : Sym → Option T := fun
    | .terminal t => some t
    | .nonterminal _ => none
  let projT : List Sym → List T := fun xs =>
    xs.foldr (fun s acc => Option.casesOn (termOf s) acc (· :: acc)) []
  have hprojT : ∀ xs : List Sym, projT xs = weakIdT (xs.map liftSym) := by
    intro xs
    induction xs with
    | nil => simp [projT]
    | cons s xs ih =>
      cases s with
      | terminal t => simp [projT, termOf, liftSym, ih]
      | nonterminal k => simp [projT, termOf, liftSym, ih]
  have hnw_iff : ∀ xs : List Sym,
      (∀ i < xs.length, (xs[i]?.map okSym) = some true) ↔ weakIdNonW W (xs.map liftSym) = [] := by
    intro xs
    rw [weakIdNonW_eq_nil_iff]
    constructor
    · intro h X hX
      rcases List.mem_map.mp hX with ⟨s, hs, hEq⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have hok := h i hi
      rw [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hok
      cases hs' : xs[i] with
      | terminal t => rw [hs'] at hEq; cases hEq
      | nonterminal k =>
        rw [hs'] at hok hEq
        simp only [okSym, decide_eq_true_eq] at hok
        simp only [liftSym, Symbol.nonterminal.injEq] at hEq
        exact hEq ▸ hok
    · intro h i hi
      rw [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq]
      cases hs' : xs[i] with
      | terminal t => rfl
      | nonterminal k =>
        simp only [okSym, decide_eq_true_eq]
        apply h
        exact List.mem_map.mpr ⟨xs[i], List.getElem_mem hi, by simp [hs', liftSym]⟩
  -- Define the computable trace-verification predicate `ValidTrace (w, D)`.
  let StepOk (u v : List Sym) : Prop :=
    ∃ r' ∈ rulesList,
      ∃ i < u.length,
        u[i]? = some (.nonterminal r'.input) ∧
        v.length + 1 = u.length + r'.output.length ∧
        (∀ j < i, v[j]? = u[j]?) ∧
        (∀ j < r'.output.length, v[i + j]? = r'.output[j]?) ∧
        (∀ j < u.length - (i + 1), v[i + r'.output.length + j]? = u[i + 1 + j]?)
  have hStepOk_iff : ∀ u v : List Sym, StepOk u v ↔ g'.Produces u v := by
    intro u v
    constructor
    · rintro ⟨r', hr', hidx⟩
      exact ⟨r', List.mem_toFinset.mpr hr', (rewrites_iff_indexed r' u v).mpr hidx⟩
    · rintro ⟨r', hr', hrw⟩
      exact ⟨r', List.mem_toFinset.mp hr', (rewrites_iff_indexed r' u v).mp hrw⟩
  let lastOf (D : List (List Sym)) : List Sym := (D[D.length - 1]?).getD []
  let ValidTrace (w : List T) (D : List (List Sym)) : Prop :=
    0 < D.length ∧
    D[0]? = some [.nonterminal initIdx] ∧
    (∀ i < D.length - 1, StepOk ((D[i]?).getD []) ((D[i + 1]?).getD [])) ∧
    (∀ j < (lastOf D).length, ((lastOf D)[j]?.map okSym) = some true) ∧
    projT (lastOf D) = w ∧
    weakId W ((lastOf D).map liftSym) ∈ F
  have hmem_iff : ∀ w : List T,
      w ∈ finalizedLanguage g W F ↔ ∃ D : List (List Sym), ValidTrace w D := by
    intro w
    rw [mem_finalizedLanguage_iff]
    constructor
    · rintro ⟨y, hgen, hmemF, hnw, rfl⟩
      -- Lift derivation `g.Derives [.nonterminal g.initial] y` to a trace in `g'`.
      have htrace : ∀ z, g.Generates z →
          ∃ D : List (List Sym), 0 < D.length ∧ D[0]? = some [.nonterminal initIdx] ∧
            (∀ i < D.length - 1, g'.Produces ((D[i]?).getD []) ((D[i + 1]?).getD [])) ∧
            (lastOf D).map liftSym = z := by
        intro z hz
        induction hz with
        | refl =>
          refine ⟨[[.nonterminal initIdx]], by simp, by simp, fun i hi => by simp at hi, ?_⟩
          simp [lastOf, initIdx, liftSym]
        | @tail z₁ z₂ hprev hprod ih =>
          obtain ⟨D, hpos, h0, hsteps, hlast⟩ := ih
          let z₂' : List Sym := z₂.pmap (fun s hs => lowerSym s fun X hX =>
            derives_mem_activeNT (hprev.tail hprod)
              (fun B hB => by simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hB
                              exact hB ▸ mem_activeNT_initial g) X (hX ▸ hs)) (fun _ h => h)
          have hz₂'_map : z₂'.map liftSym = z₂ :=
            hpmap_lift _ _ z₂ _ fun s _ => hlift_lower s _
          have hprod' : g'.Produces (lastOf D) z₂' :=
            (hprod_iff (lastOf D) z₂').mpr (by rw [hlast, hz₂'_map]; exact hprod)
          refine ⟨D ++ [z₂'], by simp, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left hpos]; exact h0
          · intro i hi
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi
            by_cases hlt : i + 1 < D.length
            · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]
              exact hsteps i (by omega)
            · have hi_eq : i = D.length - 1 := by omega
              subst hi_eq
              rw [List.getElem?_append_left (by omega)]
              have hi1 : D.length - 1 + 1 = D.length := by omega
              rw [hi1, List.getElem?_append_right (le_refl _)]
              simpa [lastOf] using hprod'
          · simp only [lastOf, List.length_append, List.length_singleton, Nat.add_sub_cancel]
            rw [List.getElem?_append_right (le_refl _)]
            simpa using hz₂'_map
      obtain ⟨D, hpos, h0, hsteps, hlast⟩ := htrace y hgen
      refine ⟨D, hpos, h0, fun i hi => (hStepOk_iff _ _).mpr (hsteps i hi), ?_, ?_, ?_⟩
      · exact (hnw_iff (lastOf D)).mpr (hlast ▸ hnw)
      · rw [hprojT, hlast]
      · rw [hlast]; exact hmemF
    · rintro ⟨D, hpos, h0, hsteps, hok, hT, hF_mem⟩
      have hgen_idx : ∀ k (hk : k < D.length),
          g.Generates (((D[k]?).getD []).map liftSym) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [h0]
          change g.Derives _ _
          simpa [initIdx, liftSym] using ContextFreeGrammar.Derives.refl _
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hstep := (hStepOk_iff _ _).mp (hsteps k (by omega))
          exact hprev.tail ((hprod_iff _ _).mp hstep)
      refine ⟨(lastOf D).map liftSym, hgen_idx (D.length - 1) (by omega), hF_mem,
        (hnw_iff (lastOf D)).mp hok, ?_⟩
      rw [← hprojT, hT]
  -- Prove `ComputablePred (Function.uncurry ValidTrace)` and apply `ComputablePred.rePred_exists`.
  have hStepOk_comp : ∀ r' : ContextFreeRule T (Fin m),
      ComputablePred fun p : List Sym × List Sym =>
        ∃ i < p.1.length,
          p.1[i]? = some (.nonterminal r'.input) ∧
          p.2.length + 1 = p.1.length + r'.output.length ∧
          (∀ j < i, p.2[j]? = p.1[j]?) ∧
          (∀ j < r'.output.length, p.2[i + j]? = r'.output[j]?) ∧
          (∀ j < p.1.length - (i + 1), p.2[i + r'.output.length + j]? = p.1[i + 1 + j]?) := by
    intro r'
    let P := List Sym × List Sym
    have hc1 : ComputablePred (Function.uncurry fun (p : P) (i : ℕ) =>
        p.1[i]? = some (Symbol.nonterminal r'.input)) :=
      computablePred_eq
        (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.const (some (Symbol.nonterminal r'.input)))
    have hc2 : ComputablePred (Function.uncurry fun (p : P) (_ : ℕ) =>
        p.2.length + 1 = p.1.length + r'.output.length) :=
      computablePred_eq
        (Primrec.succ.to_comp.comp (Computable.list_length.comp
          (Computable.snd.comp Computable.fst)))
        (Primrec.nat_add.to_comp.comp
          (Computable.list_length.comp (Computable.fst.comp Computable.fst))
          (Computable.const r'.output.length))
    have hc3_inner : ComputablePred (Function.uncurry fun (q : P × ℕ) (j : ℕ) =>
        q.1.2[j]? = q.1.1[j]?) :=
      computablePred_eq
        (Computable.list_getElem?.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
        (Computable.list_getElem?.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
    have hc3 : ComputablePred (Function.uncurry fun (p : P) (i : ℕ) =>
        ∀ j < i, p.2[j]? = p.1[j]?) :=
      ComputablePred.forall_lt hc3_inner Computable.snd
    have hc4_inner : ComputablePred (Function.uncurry fun (q : P × ℕ) (j : ℕ) =>
        q.1.2[q.2 + j]? = r'.output[j]?) :=
      computablePred_eq
        (Computable.list_getElem?.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
        (Computable.list_getElem?.comp (Computable.const r'.output) Computable.snd)
    have hc4 : ComputablePred (Function.uncurry fun (p : P) (i : ℕ) =>
        ∀ j < r'.output.length, p.2[i + j]? = r'.output[j]?) :=
      ComputablePred.forall_lt hc4_inner (Computable.const r'.output.length)
    have hc5_inner : ComputablePred (Function.uncurry fun (q : P × ℕ) (j : ℕ) =>
        q.1.2[q.2 + r'.output.length + j]? = q.1.1[q.2 + 1 + j]?) :=
      computablePred_eq
        (Computable.list_getElem?.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
              (Computable.const r'.output.length))
            Computable.snd))
        (Computable.list_getElem?.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Primrec.nat_add.to_comp.comp
            (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))
            Computable.snd))
    have hc5 : ComputablePred (Function.uncurry fun (p : P) (i : ℕ) =>
        ∀ j < p.1.length - (i + 1), p.2[i + r'.output.length + j]? = p.1[i + 1 + j]?) :=
      ComputablePred.forall_lt hc5_inner
        (Primrec.nat_sub.to_comp.comp
          (Computable.list_length.comp (Computable.fst.comp Computable.fst))
          (Primrec.succ.to_comp.comp Computable.snd))
    exact ComputablePred.exists_lt
      (hc1.and (hc2.and (hc3.and (hc4.and hc5))))
      (Computable.list_length.comp Computable.fst)
  -- Finite disjunction over `rulesList` is computable.
  have hStepOk_all : ∀ rs : List (ContextFreeRule T (Fin m)),
      ComputablePred fun p : List Sym × List Sym =>
        ∃ r' ∈ rs,
          ∃ i < p.1.length,
            p.1[i]? = some (.nonterminal r'.input) ∧
            p.2.length + 1 = p.1.length + r'.output.length ∧
            (∀ j < i, p.2[j]? = p.1[j]?) ∧
            (∀ j < r'.output.length, p.2[i + j]? = r'.output[j]?) ∧
            (∀ j < p.1.length - (i + 1), p.2[i + r'.output.length + j]? = p.1[i + 1 + j]?) := by
    intro rs
    induction rs with
    | nil =>
      exact (Computable.computablePred (p := fun _ : List Sym × List Sym => False)
        (Computable.const false)).of_eq fun _ => by simp
    | cons r' rs ih =>
      exact ((hStepOk_comp r').or ih).of_eq fun p => by simp
  have hStepOk_pred : ComputablePred (Function.uncurry StepOk) := hStepOk_all rulesList
  have hlast_comp : Computable lastOf :=
    Computable.option_getD
      (Computable.list_getElem?.comp Computable.id
        (Primrec.nat_sub.to_comp.comp Computable.list_length (Computable.const 1)))
      (Computable.const [])
  have htermOf_prim : Primrec termOf := Primrec.dom_finite _
  have hokSym_prim : Primrec okSym := Primrec.dom_finite _
  have hprojT_comp : Computable projT :=
    (Primrec.list_foldr Primrec.id (Primrec.const [])
      (Primrec.option_casesOn (htermOf_prim.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp Primrec.snd
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂).to₂).to_comp
  have hV1 : ComputablePred (Function.uncurry fun (_ : List T) (D : List (List Sym)) =>
      0 < D.length) :=
    ComputablePred.nat_lt (Computable.const 0) (Computable.list_length.comp Computable.snd)
  have hV2 : ComputablePred (Function.uncurry fun (_ : List T) (D : List (List Sym)) =>
      D[0]? = some [Symbol.nonterminal initIdx]) :=
    computablePred_eq
      (Computable.list_getElem?.comp Computable.snd (Computable.const 0))
      (Computable.const (some [Symbol.nonterminal initIdx]))
  have hV3_inner : ComputablePred (Function.uncurry fun (x : List T × List (List Sym)) (i : ℕ) =>
      StepOk ((x.2[i]?).getD []) ((x.2[i + 1]?).getD [])) :=
    hStepOk_pred.comp
      (Computable.pair
        (Computable.option_getD
          (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst) Computable.snd)
          (Computable.const []))
        (Computable.option_getD
          (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
            (Primrec.succ.to_comp.comp Computable.snd))
          (Computable.const [])))
  have hV3 : ComputablePred (Function.uncurry fun (_ : List T) (D : List (List Sym)) =>
      ∀ i < D.length - 1, StepOk ((D[i]?).getD []) ((D[i + 1]?).getD [])) :=
    ComputablePred.forall_lt hV3_inner
      (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp Computable.snd)
        (Computable.const 1))
  have hV4_inner : ComputablePred (Function.uncurry fun (x : List T × List (List Sym)) (j : ℕ) =>
      ((lastOf x.2)[j]?.map okSym) = some true) :=
    computablePred_eq
      (Computable.option_map
        (Computable.list_getElem?.comp
          (hlast_comp.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (hokSym_prim.to_comp.comp Computable.snd).to₂)
      (Computable.const (some true))
  have hV4 : ComputablePred (Function.uncurry fun (_ : List T) (D : List (List Sym)) =>
      ∀ j < (lastOf D).length, ((lastOf D)[j]?.map okSym) = some true) :=
    ComputablePred.forall_lt hV4_inner
      (Computable.list_length.comp (hlast_comp.comp Computable.snd))
  have hV5 : ComputablePred (Function.uncurry fun (w : List T) (D : List (List Sym)) =>
      projT (lastOf D) = w) :=
    computablePred_eq
      (hprojT_comp.comp (hlast_comp.comp Computable.snd))
      Computable.fst
  have hV6 : ComputablePred (Function.uncurry fun (_ : List T) (D : List (List Sym)) =>
      weakId W ((lastOf D).map liftSym) ∈ F) :=
    hF.comp (hlast_comp.comp Computable.snd)
  have hValid : ComputablePred (Function.uncurry ValidTrace) :=
    hV1.and (hV2.and (hV3.and (hV4.and (hV5.and hV6))))
  exact isRecursivelyEnumerable_iff.mpr
    ((ComputablePred.rePred_exists hValid).of_eq fun w => (hmem_iff w).symm)

/-- Palindrome characterization of `palLangOf hash S`: a word belongs to `palLangOf hash S` iff
its length is `2k + 1`, its center symbol is `hash`, its first `k` symbols lie in `S`, and it
equals its reversal. -/
private theorem mem_palLangOf_iff_length_rev {α : Type*} (hash : α) (S : Finset α)
    (ys : List α) :
    ys ∈ palLangOf hash S ↔
      ∃ k < ys.length + 1,
        ys.length = k + k + 1 ∧
        ys[k]? = some hash ∧
        (∀ i < k, ∃ a ∈ ys[i]?, a ∈ S) ∧
        ys.reverse = ys := by
  rw [mem_palLangOf_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.length, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
      simp
    · intro i hi
      rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      exact ⟨u[i]'hi, rfl, hu _ (List.getElem_mem hi)⟩
    · simp [List.reverse_append, List.append_assoc]
  · rintro ⟨k, _, hlen, hmid, hpre, hrev⟩
    let u := ys.take k
    have hulen : u.length = k := by simp [u, hlen]; omega
    have hsplit : ys = u ++ [hash] ++ ys.drop (k + 1) := by
      refine List.ext_getElem? fun j => ?_
      by_cases hj1 : j < k
      · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj1]
      · by_cases hj2 : j = k
        · subst hj2
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          simpa [hulen] using hmid
        · rw [List.getElem?_append_right (by simp [hulen]; omega), List.getElem?_drop]
          have hidx : k + 1 + (j - (u.length + 1)) = j := by omega
          simp only [List.length_append, List.length_singleton, hidx]
    have hdrop_eq : ys.drop (k + 1) = u.reverse := by
      have hrev_eq : (ys.drop (k + 1)).reverse ++ [hash] ++ u.reverse =
          u ++ [hash] ++ ys.drop (k + 1) := by
        have h1 : ys.reverse = (ys.drop (k + 1)).reverse ++ [hash] ++ u.reverse := by
          conv_lhs => rw [hsplit]
          simp [List.reverse_append, List.append_assoc]
        rw [← h1, hrev, ← hsplit]
      have htake := congrArg (List.take k) hrev_eq
      have hdlen : (ys.drop (k + 1)).length = k := by simp [hlen]
      rw [List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by simp [hdlen]),
        List.take_append_of_le_length (by omega),
        List.take_of_length_le (by simp [hdlen]),
        List.take_of_length_le (by omega)] at htake
      have := congrArg List.reverse htake
      simpa using this
    refine ⟨u, ?_, by rw [hsplit, hdrop_eq]⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hik : i < k := by omega
    obtain ⟨b, hb, hbS⟩ := hpre i hik
    have hget : u[i]'hi = ys[i]'(by omega) := List.getElem_take
    rw [List.getElem?_eq_getElem (by omega), Option.mem_def, Option.some.injEq] at hb
    rw [hget, hb]
    exact hbS

/-- Even-palindrome characterization: a word belongs to `evenPalindromeLang` iff its length is
even and it equals its reversal. -/
private theorem mem_evenPalindromeLang_iff_length_rev (ys : List Bool) :
    ys ∈ evenPalindromeLang ↔
      ∃ k < ys.length + 1, ys.length = k + k ∧ ys.reverse = ys := by
  rw [mem_evenPalindromeLang_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.length, by simp; omega, by simp, by simp [List.reverse_append]⟩
  · rintro ⟨k, _, hlen, hrev⟩
    let u := ys.take k
    have hulen : u.length = k := by simp [u, hlen]
    have hdrop : ys.drop k = u.reverse := by
      have h1 : ys = u ++ ys.drop k := (List.take_append_drop k ys).symm
      have hrev_eq : (ys.drop k).reverse ++ u.reverse = u ++ ys.drop k := by
        have h2 : ys.reverse = (ys.drop k).reverse ++ u.reverse := by
          conv_lhs => rw [h1]; simp [List.reverse_append]
        rw [← h2, hrev, ← h1]
      have htake := congrArg (List.take k) hrev_eq
      have hdlen : (ys.drop k).length = k := by simp [hlen]
      rw [List.take_append_of_le_length (by simp [hdlen]),
        List.take_append_of_le_length (by omega),
        List.take_of_length_le (by simp [hdlen]),
        List.take_of_length_le (by omega)] at htake
      have := congrArg List.reverse htake
      simpa using this
    exact ⟨u, by conv_lhs => rw [← List.take_append_drop k ys, hdrop]⟩

/-- Every language $L(G, F)$ finalized by a palindromial language $F \in \mathbf{PAL}$ over a
finite primcodable alphabet $T$ is recursively enumerable. -/
theorem isRecursivelyEnumerable_finalizedLanguage_of_isPalindromial
    {T : Type} [Finite T] [Primcodable T] (g : ContextFreeGrammar T)
    (W : Set (Symbol T g.NT)) {F : Language W} (hF : IsPalindromial F) :
    IsRecursivelyEnumerable (finalizedLanguage g W F) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let A := activeNT g
  let e : ↥A ≃ Fin A.card := A.equivFin
  let Sym := Symbol T (Fin A.card)
  let : Primcodable Sym := instPrimcodableSymbolFin T A.card
  let : Fintype Sym := instFintypeSymbolFin T A.card
  let liftSym : Sym → Symbol T g.NT := fun
    | .terminal t => .terminal t
    | .nonterminal k => .nonterminal (e.symm k).1
  have hlift_inj : Function.Injective liftSym := by
    intro x y h
    cases x <;> cases y <;> simp only [liftSym] at h
    · cases h; rfl
    · cases h
    · cases h
    · injection h with hX
      exact congrArg Symbol.nonterminal (e.symm.injective (Subtype.ext hX))
  obtain ⟨hash, S, _, _, rfl⟩ := isPalindromial_iff.mp hF
  refine isRecursivelyEnumerable_finalizedLanguage_of_computable_reindexed g W (palLangOf hash S) ?_
  let inW : Sym → Bool := fun s => decide (liftSym s ∈ W)
  let isHash : Sym → Bool := fun s => decide (liftSym s = hash.1)
  let isInS : Sym → Bool := fun s => decide (∃ h : liftSym s ∈ W, (⟨liftSym s, h⟩ : W) ∈ S)
  let filtW : List Sym → List Sym := fun xs =>
    xs.foldr (fun s acc => cond (inW s) (s :: acc) acc) []
  have hfiltW_mem : ∀ xs : List Sym, ∀ s ∈ filtW xs, liftSym s ∈ W := by
    intro xs s hs
    induction xs with
    | nil => simp [filtW] at hs
    | cons x xs ih =>
      simp only [filtW, List.foldr_cons] at hs
      cases h : inW x
      · simp only [h, Bool.cond_false] at hs; exact ih hs
      · simp only [h, Bool.cond_true, List.mem_cons] at hs
        rcases hs with rfl | hs
        · simpa [inW] using h
        · exact ih hs
  have hweakId_filt : ∀ xs : List Sym,
      (weakId W (xs.map liftSym)).map Subtype.val = (filtW xs).map liftSym := by
    intro xs
    induction xs with
    | nil => simp [filtW]
    | cons x xs ih =>
      by_cases hx : liftSym x ∈ W
      · have hin : inW x = true := by simp [inW, hx]
        simp [filtW, hin, weakId_cons_of_mem hx, ih]
      · have hin : inW x = false := by simp [inW, hx]
        simp [filtW, hin, weakId_cons_of_notMem hx, ih]
  have hpred_iff : ∀ xs : List Sym,
      weakId W (xs.map liftSym) ∈ palLangOf hash S ↔
        ∃ k < (filtW xs).length + 1,
          (filtW xs).length = k + k + 1 ∧
          ((filtW xs)[k]?.map isHash) = some true ∧
          (∀ i < k, ((filtW xs)[i]?.map isInS) = some true) ∧
          (filtW xs).reverse = filtW xs := by
    intro xs
    rw [mem_palLangOf_iff_length_rev]
    have hlen_eq : (weakId W (xs.map liftSym)).length = (filtW xs).length := by
      have := congrArg List.length (hweakId_filt xs)
      simpa using this
    have hget_eq : ∀ j : ℕ,
        ((weakId W (xs.map liftSym))[j]?).map Subtype.val = ((filtW xs)[j]?).map liftSym := by
      intro j
      have := congrArg (fun l => l[j]?) (hweakId_filt xs)
      simpa [List.getElem?_map] using this
    have hrev_iff : (weakId W (xs.map liftSym)).reverse = weakId W (xs.map liftSym) ↔
        (filtW xs).reverse = filtW xs := by
      constructor
      · intro hr
        apply List.map_injective_iff.mpr hlift_inj
        rw [List.map_reverse, ← hweakId_filt xs, ← List.map_reverse, hr]
      · intro hr
        apply List.map_injective_iff.mpr Subtype.val_injective
        rw [List.map_reverse, hweakId_filt xs, ← List.map_reverse, hr]
    constructor
    · rintro ⟨k, hk, hlen, hmid, hpre, hrev⟩
      refine ⟨k, hlen_eq ▸ hk, hlen_eq ▸ hlen, ?_, ?_, hrev_iff.mp hrev⟩
      · have hg := hget_eq k
        rw [hmid, Option.map_some] at hg
        have hklt : k < (filtW xs).length := by omega
        rw [List.getElem?_eq_getElem hklt, Option.map_some, Option.some.injEq] at hg ⊢
        simp [isHash, hg]
      · intro i hi
        obtain ⟨a, ha, haS⟩ := hpre i hi
        have hg := hget_eq i
        rw [Option.mem_def.mp ha, Option.map_some] at hg
        have hilt : i < (filtW xs).length := by omega
        rw [List.getElem?_eq_getElem hilt, Option.map_some, Option.some.injEq] at hg ⊢
        have hmemW : liftSym ((filtW xs)[i]'hilt) ∈ W := by rw [← hg]; exact a.2
        have hsub : (⟨liftSym ((filtW xs)[i]'hilt), hmemW⟩ : W) = a := Subtype.ext hg.symm
        simp only [isInS, decide_eq_true_eq]
        exact ⟨hmemW, hsub ▸ haS⟩
    · rintro ⟨k, hk, hlen, hmid, hpre, hrev⟩
      refine ⟨k, hlen_eq.symm ▸ hk, hlen_eq.symm ▸ hlen, ?_, ?_, hrev_iff.mpr hrev⟩
      · have hklt : k < (filtW xs).length := by omega
        rw [List.getElem?_eq_getElem hklt, Option.map_some, Option.some.injEq] at hmid
        simp only [isHash, decide_eq_true_eq] at hmid
        have hg := hget_eq k
        have hklt' : k < (weakId W (xs.map liftSym)).length := by omega
        rw [List.getElem?_eq_getElem hklt', List.getElem?_eq_getElem hklt,
          Option.map_some, Option.map_some, Option.some.injEq] at hg
        rw [List.getElem?_eq_getElem hklt', Option.some.injEq]
        exact Subtype.ext (hg.trans hmid)
      · intro i hi
        have hilt : i < (filtW xs).length := by omega
        have hpi := hpre i hi
        rw [List.getElem?_eq_getElem hilt, Option.map_some, Option.some.injEq] at hpi
        simp only [isInS, decide_eq_true_eq] at hpi
        rcases hpi with ⟨hmemW, hS⟩
        have hg := hget_eq i
        have hilt' : i < (weakId W (xs.map liftSym)).length := by omega
        rw [List.getElem?_eq_getElem hilt', List.getElem?_eq_getElem hilt,
          Option.map_some, Option.map_some, Option.some.injEq] at hg
        refine ⟨(weakId W (xs.map liftSym))[i]'hilt', List.getElem?_eq_getElem hilt', ?_⟩
        have hsub : (weakId W (xs.map liftSym))[i]'hilt' = ⟨liftSym ((filtW xs)[i]'hilt), hmemW⟩ :=
          Subtype.ext hg
        exact hsub ▸ hS
  have hinW_prim : Primrec inW := Primrec.dom_finite _
  have hisHash_prim : Primrec isHash := Primrec.dom_finite _
  have hisInS_prim : Primrec isInS := Primrec.dom_finite _
  have hfiltW_comp : Computable filtW :=
    (Primrec.list_foldr Primrec.id (Primrec.const [])
      (Primrec.cond (hinW_prim.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).to_comp
  have hc1 : ComputablePred (Function.uncurry fun (xs : List Sym) (k : ℕ) =>
      (filtW xs).length = k + k + 1) :=
    computablePred_eq
      (Computable.list_length.comp (hfiltW_comp.comp Computable.fst))
      (Primrec.succ.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.snd Computable.snd))
  have hc2 : ComputablePred (Function.uncurry fun (xs : List Sym) (k : ℕ) =>
      ((filtW xs)[k]?.map isHash) = some true) :=
    computablePred_eq
      (Computable.option_map
        (Computable.list_getElem?.comp (hfiltW_comp.comp Computable.fst) Computable.snd)
        (hisHash_prim.to_comp.comp Computable.snd).to₂)
      (Computable.const (some true))
  have hc3_inner : ComputablePred (Function.uncurry fun (q : List Sym × ℕ) (i : ℕ) =>
      ((filtW q.1)[i]?.map isInS) = some true) :=
    computablePred_eq
      (Computable.option_map
        (Computable.list_getElem?.comp
          (hfiltW_comp.comp (Computable.fst.comp Computable.fst)) Computable.snd)
        (hisInS_prim.to_comp.comp Computable.snd).to₂)
      (Computable.const (some true))
  have hc3 : ComputablePred (Function.uncurry fun (xs : List Sym) (k : ℕ) =>
      ∀ i < k, ((filtW xs)[i]?.map isInS) = some true) :=
    ComputablePred.forall_lt hc3_inner Computable.snd
  have hc4 : ComputablePred (Function.uncurry fun (xs : List Sym) (_ : ℕ) =>
      (filtW xs).reverse = filtW xs) :=
    computablePred_eq
      (Primrec.list_reverse.to_comp.comp (hfiltW_comp.comp Computable.fst))
      (hfiltW_comp.comp Computable.fst)
  exact (ComputablePred.exists_lt (hc1.and (hc2.and (hc3.and hc4)))
    (Primrec.succ.to_comp.comp (Computable.list_length.comp hfiltW_comp))).of_eq fun xs =>
      (hpred_iff xs).symm

/-- Every language finalized by the purely binary even-palindrome language $\{ww^R\}$ over a
finite primcodable alphabet $T$ is recursively enumerable. -/
theorem isRecursivelyEnumerable_finalizedLanguage_evenPalindrome
    {T : Type} [Finite T] [Primcodable T] (g : ContextFreeGrammar T)
    (ι : Bool ↪ Symbol T g.NT) :
    IsRecursivelyEnumerable (finalizedLanguage g (Set.range ι)
      (Language.map (Equiv.ofInjective ι ι.injective) evenPalindromeLang)) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let W : Set (Symbol T g.NT) := Set.range ι
  let eqι := Equiv.ofInjective ι ι.injective
  let A := activeNT g
  let e : ↥A ≃ Fin A.card := A.equivFin
  let Sym := Symbol T (Fin A.card)
  let : Primcodable Sym := instPrimcodableSymbolFin T A.card
  let : Fintype Sym := instFintypeSymbolFin T A.card
  let liftSym : Sym → Symbol T g.NT := fun
    | .terminal t => .terminal t
    | .nonterminal k => .nonterminal (e.symm k).1
  have hlift_inj : Function.Injective liftSym := by
    intro x y h
    cases x <;> cases y <;> simp only [liftSym] at h
    · cases h; rfl
    · cases h
    · cases h
    · injection h with hX
      exact congrArg Symbol.nonterminal (e.symm.injective (Subtype.ext hX))
  refine isRecursivelyEnumerable_finalizedLanguage_of_computable_reindexed g W
    (Language.map eqι evenPalindromeLang) ?_
  let inW : Sym → Bool := fun s => decide (liftSym s ∈ W)
  let filtW : List Sym → List Sym := fun xs =>
    xs.foldr (fun s acc => cond (inW s) (s :: acc) acc) []
  have hweakId_filt : ∀ xs : List Sym,
      (weakId W (xs.map liftSym)).map Subtype.val = (filtW xs).map liftSym := by
    intro xs
    induction xs with
    | nil => simp [filtW]
    | cons x xs ih =>
      by_cases hx : liftSym x ∈ W
      · have hin : inW x = true := by simp [inW, hx]
        simp [filtW, hin, weakId_cons_of_mem hx, ih]
      · have hin : inW x = false := by simp [inW, hx]
        simp [filtW, hin, weakId_cons_of_notMem hx, ih]
  have hpred_iff : ∀ xs : List Sym,
      weakId W (xs.map liftSym) ∈ Language.map eqι evenPalindromeLang ↔
        ∃ k < (filtW xs).length + 1,
          (filtW xs).length = k + k ∧ (filtW xs).reverse = filtW xs := by
    intro xs
    have hmem_map : weakId W (xs.map liftSym) ∈ Language.map eqι evenPalindromeLang ↔
        (weakId W (xs.map liftSym)).map eqι.symm ∈ evenPalindromeLang := by
      simp only [Language.map]
      constructor
      · rintro ⟨bs, hbs, heq⟩
        have hmap := congrArg (List.map eqι.symm) heq
        simp only [List.map_map, Function.comp_def, Equiv.symm_apply_apply, List.map_id'] at hmap
        exact hmap ▸ hbs
      · intro h
        refine ⟨(weakId W (xs.map liftSym)).map eqι.symm, h, ?_⟩
        simp [List.map_map, Function.comp_def]
    rw [hmem_map, mem_evenPalindromeLang_iff_length_rev]
    have hlen_eq : ((weakId W (xs.map liftSym)).map eqι.symm).length = (filtW xs).length := by
      have := congrArg List.length (hweakId_filt xs)
      simpa using this
    have hrev_iff : ((weakId W (xs.map liftSym)).map eqι.symm).reverse =
        (weakId W (xs.map liftSym)).map eqι.symm ↔ (filtW xs).reverse = filtW xs := by
      rw [← List.map_reverse]
      have h1 : (weakId W (xs.map liftSym)).reverse.map eqι.symm =
          (weakId W (xs.map liftSym)).map eqι.symm ↔
          (weakId W (xs.map liftSym)).reverse = weakId W (xs.map liftSym) :=
        ⟨fun h => List.map_injective_iff.mpr eqι.symm.injective h, congrArg _⟩
      rw [h1]
      constructor
      · intro hr
        apply List.map_injective_iff.mpr hlift_inj
        rw [List.map_reverse, ← hweakId_filt xs, ← List.map_reverse, hr]
      · intro hr
        apply List.map_injective_iff.mpr Subtype.val_injective
        rw [List.map_reverse, hweakId_filt xs, ← List.map_reverse, hr]
    simp only [hlen_eq, hrev_iff]
  have hinW_prim : Primrec inW := Primrec.dom_finite _
  have hfiltW_comp : Computable filtW :=
    (Primrec.list_foldr Primrec.id (Primrec.const [])
      (Primrec.cond (hinW_prim.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).to_comp
  have hc1 : ComputablePred (Function.uncurry fun (xs : List Sym) (k : ℕ) =>
      (filtW xs).length = k + k) :=
    computablePred_eq
      (Computable.list_length.comp (hfiltW_comp.comp Computable.fst))
      (Primrec.nat_add.to_comp.comp Computable.snd Computable.snd)
  have hc2 : ComputablePred (Function.uncurry fun (xs : List Sym) (_ : ℕ) =>
      (filtW xs).reverse = filtW xs) :=
    computablePred_eq
      (Primrec.list_reverse.to_comp.comp (hfiltW_comp.comp Computable.fst))
      (hfiltW_comp.comp Computable.fst)
  exact (ComputablePred.exists_lt (hc1.and hc2)
    (Primrec.succ.to_comp.comp (Computable.list_length.comp hfiltW_comp))).of_eq fun xs =>
      (hpred_iff xs).symm

end ConverseRE

/-! ### Main theorems and corollaries (`main.tex:471-492`) -/

/-- Helper: transport `IsPalindromial` along an equivalence of alphabets. -/
private theorem isPalindromial_map_equiv {α β : Type*} (e : α ≃ β) {F : Language α}
    (hF : IsPalindromial F) : IsPalindromial (Language.map e F) := by
  classical
  obtain ⟨hash, S, hSne, hhash, rfl⟩ := isPalindromial_iff.mp hF
  refine isPalindromial_iff.mpr ⟨e hash, S.image e, hSne.image e, ?_, ?_⟩
  · simp only [Finset.mem_image, not_exists, not_and]
    intro x hx hEq
    exact hhash (e.injective hEq ▸ hx)
  · ext ys
    simp only [Language.map, mem_palLangOf_iff]
    constructor
    · rintro ⟨xs, hxs, rfl⟩
      rcases mem_palLangOf_iff.mp hxs with ⟨u, hu, rfl⟩
      refine ⟨u.map e, fun b hb => ?_, by simp [List.map_reverse]⟩
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact Finset.mem_image_of_mem e (hu a ha)
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.map e.symm ++ [hash] ++ (v.map e.symm).reverse,
        (mem_palLangOf_iff).mpr ⟨v.map e.symm, ?_, rfl⟩, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.mp (hv b hb) with ⟨x, hx, rfl⟩
        simpa using hx
      · simp [List.map_reverse, List.map_map, Function.comp_def]

/-- **Theorem 9 (`theorem:RE`, `main.tex:471-479`)**: A language $L$ over a finite primcodable
alphabet $T$ is recursively enumerable if and only if $L = L(G, \{w\#w^R \mid w \in \{0, 1\}^*\})$
for a propagating context-free grammar $G$ and an embedding $\iota : \{0, 1, \#\} \hookrightarrow
V_G$. -/
theorem theorem_re_iff_propagating_centerPalindrome {T : Type} [Finite T] [Primcodable T]
    (L : Language T) :
    IsRecursivelyEnumerable L ↔
      ∃ (g : ContextFreeGrammar T) (ι : Ternary ↪ Symbol T g.NT),
        IsPropagating g ∧
        L = finalizedLanguage g (Set.range ι)
          (Language.map (Equiv.ofInjective ι ι.injective) centerPalindromeLang) := by
  constructor
  · intro hL
    obtain ⟨Q, hQ⟩ := lemma1_re_exists_leftExtendedQueueGrammar hL
    obtain ⟨g, ι, hprop, hEq⟩ := lemma3_leftExtendedQueueGrammar_eq_finalized Q
    exact ⟨g, ι, hprop, hQ.symm.trans hEq⟩
  · rintro ⟨g, ι, _, rfl⟩
    exact isRecursivelyEnumerable_finalizedLanguage_of_isPalindromial g (Set.range ι)
      (isPalindromial_map_equiv (Equiv.ofInjective ι ι.injective)
        isPalindromial_centerPalindromeLang)

/-- Membership form of **Corollary 10 (`corollary:re`, `main.tex:481-484`)**:
$L \in \mathbf{RE} \iff L \in \mathbf{CF_{PAL}}$. -/
theorem isRecursivelyEnumerable_iff_isCFPal {T : Type} [Finite T] [Primcodable T]
    (L : Language T) :
    IsRecursivelyEnumerable L ↔ IsCFPal L := by
  rw [isCFPal_iff]
  constructor
  · intro hL
    obtain ⟨g, ι, _, hEq⟩ := (theorem_re_iff_propagating_centerPalindrome L).mp hL
    exact ⟨g, Set.range ι,
      Language.map (Equiv.ofInjective ι ι.injective) centerPalindromeLang,
      isPalindromial_map_equiv (Equiv.ofInjective ι ι.injective)
        isPalindromial_centerPalindromeLang,
      hEq.symm⟩
  · rintro ⟨g, W, F, hF, rfl⟩
    exact isRecursivelyEnumerable_finalizedLanguage_of_isPalindromial g W hF

/-- **Corollary 10 (`corollary:re`, `main.tex:481-484`)**: $\mathbf{RE} = \mathbf{CF_{PAL}}$. -/
theorem corollary_re_eq_cfPal (T : Type) [Finite T] [Primcodable T] :
    {L : Language T | IsRecursivelyEnumerable L} = {L : Language T | IsCFPal L} := by
  ext L
  exact isRecursivelyEnumerable_iff_isCFPal L

/-- **Corollary 11 (`main.tex:487-492`)**: A language $L$ over a finite primcodable alphabet $T$
is recursively enumerable if and only if $L = L(G, \{ww^R \mid w \in \{0, 1\}^*\})$ for a
propagating context-free grammar $G$ and an embedding $\iota : \{0, 1\} \hookrightarrow V_G$. -/
theorem corollary_re_iff_propagating_evenPalindrome {T : Type} [Finite T] [Primcodable T]
    (L : Language T) :
    IsRecursivelyEnumerable L ↔
      ∃ (g : ContextFreeGrammar T) (ι : Bool ↪ Symbol T g.NT),
        IsPropagating g ∧
        L = finalizedLanguage g (Set.range ι)
          (Language.map (Equiv.ofInjective ι ι.injective) evenPalindromeLang) := by
  constructor
  · intro hL
    obtain ⟨Q, hQ⟩ := lemma1_re_exists_leftExtendedQueueGrammar hL
    obtain ⟨g, ι, hprop, hEq⟩ := lemma3_evenPalindrome_eq_finalized Q
    exact ⟨g, ι, hprop, hQ.symm.trans hEq⟩
  · rintro ⟨g, ι, _, rfl⟩
    exact isRecursivelyEnumerable_finalizedLanguage_evenPalindrome g ι

end Papers.arxiv_2309_08719

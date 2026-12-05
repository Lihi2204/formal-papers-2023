module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2310_03817.Defs

import Cslib.Computability.Circuit.Composition
import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_03817.BarringtonAC0
import Papers.arxiv_2310_03817.ParikhTrees
import Papers.arxiv_2310_03817.UHATExpressivity

/-!
# Parikh's Theorem and Parikh-Equivalence for UHAT (Propositions 4 and 5)

This module proves unconditionally under standard Lean axioms:

- `parikh_theorem_contextFree` and `parikh_theorem_regular`: **Proposition 4**
  (`main.tex:461-463`, Parikh 1966): over any finite alphabet `α`, the Parikh images of context-free
  languages and of regular languages both coincide with the semilinear sets in `α → ℕ`.
- `exists_parikhEquiv_uhat_of_isRegular` and `exists_uhat_no_parikhEquiv_regular`:
  **Proposition 5** (`\label{prop:parikh_uhat}`, `main.tex:467-470`): every regular language has a
  Parikh-equivalent language accepted by a `UHAT` (realized via finite unions of
  `w_0 · w_1^* ⋯ w_r^*` in `Regular ∩ AC^0` and Corollary 1), while `{a^k | k prime}` is accepted
  by a `UHAT` and has no Parikh-equivalent regular language.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open scoped Pointwise

/-! ### 1. Semilinear Sets to Regular Languages -/

/-- Canonical word over `α` with exact Parikh vector `v : α → ℕ`. -/
private noncomputable def canonicalWord {α : Type*} [Fintype α] (v : α → ℕ) : List α :=
  (Finset.univ : Finset α).toList.flatMap fun a ↦ List.replicate (v a) a

private theorem parikhVec_canonicalWord {α : Type*} [Fintype α] (v : α → ℕ) :
    parikhVec (canonicalWord v) = v := by
  classical
  ext b
  rw [parikhVec_apply]
  have hcount : ∀ l : List α, l.Nodup →
      (l.flatMap fun a ↦ List.replicate (v a) a).count b = if b ∈ l then v b else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hnd.2]
      by_cases hba : b = a
      · subst hba; simp [hnd.1]
      · simp [hba, Ne.symm hba]
  simpa [canonicalWord] using hcount (Finset.univ : Finset α).toList (Finset.nodup_toList _)

/-- Regular language `w_0 · w_1^* ⋯ w_r^*` realizing the linear set `a +ᵥ closure(ps)`. -/
private noncomputable def linearLang {α : Type*} [Fintype α] (a : α → ℕ) :
    List (α → ℕ) → _root_.Language α
  | [] => {canonicalWord a}
  | p :: ps => linearLang a ps * KStar.kstar ({canonicalWord p} : _root_.Language α)

private theorem isRegular_singleton_word {α : Type*} (w : List α) :
    ({w} : _root_.Language α).IsRegular := by
  induction w with
  | nil =>
    have h1 : ({[]} : _root_.Language α) = 1 := rfl
    rw [h1]
    exact Cslib.Language.IsRegular.one
  | cons a ws ih =>
    have hmul : ({a :: ws} : _root_.Language α) =
        ({[a]} : _root_.Language α) * ({ws} : _root_.Language α) := by
      ext u
      simp only [Language.mem_mul]
      constructor
      · rintro rfl; exact ⟨[a], rfl, ws, rfl, rfl⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hx' : x = [a] := hx
        have hy' : y = ws := hy
        subst hx'; subst hy'; rfl
    rw [hmul]
    exact (Cslib.Language.IsRegular.char a).mul ih

private theorem isRegular_linearLang {α : Type*} [Fintype α] (a : α → ℕ) (ps : List (α → ℕ)) :
    (linearLang a ps).IsRegular := by
  induction ps with
  | nil => exact isRegular_singleton_word (canonicalWord a)
  | cons p ps ih => exact ih.mul (isRegular_singleton_word (canonicalWord p)).kstar

private theorem parikhImage_kstar_singleton {α : Type*} (w : List α) :
    parikhImage (KStar.kstar ({w} : _root_.Language α)) =
      { v | ∃ n : ℕ, v = n • parikhVec w } := by
  ext v
  simp only [mem_parikhImage_iff, Language.mem_kstar, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨ls, rfl, hls⟩, rfl⟩
    refine ⟨ls.length, ?_⟩
    induction ls with
    | nil => simp
    | cons s ss ih =>
      have hs : s = w := hls s List.mem_cons_self
      have hss : ∀ t ∈ ss, t ∈ ({w} : _root_.Language α) :=
        fun t ht ↦ hls t (List.mem_cons_of_mem _ ht)
      rw [List.flatten_cons, parikhVec_append, hs, ih hss, List.length_cons, add_smul, one_smul,
        add_comm]
  · rintro ⟨n, rfl⟩
    refine ⟨(List.replicate n w).flatten, ⟨List.replicate n w, rfl, fun s hs ↦ ?_⟩, ?_⟩
    · exact (List.mem_replicate.mp hs).2
    · induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, parikhVec_append, ih, add_smul, one_smul,
          add_comm]

private theorem parikhImage_linearLang {α : Type*} [Fintype α] (a : α → ℕ) (ps : List (α → ℕ)) :
    parikhImage (linearLang a ps) =
      a +ᵥ (AddSubmonoid.closure ({ p | p ∈ ps } : Set (α → ℕ)) : Set (α → ℕ)) := by
  induction ps with
  | nil =>
    ext v
    simp [linearLang, mem_parikhImage_iff, parikhVec_canonicalWord, eq_comm]
  | cons p ps ih =>
    ext v
    simp only [linearLang, mem_parikhImage_iff, Language.mem_mul]
    have hset : ({ q | q ∈ p :: ps } : Set (α → ℕ)) = {p} ∪ { q | q ∈ ps } := by
      ext q; simp
    rw [hset, AddSubmonoid.closure_union]
    constructor
    · rintro ⟨w, ⟨u, hu, z, hz, rfl⟩, rfl⟩
      rw [parikhVec_append]
      have hu_mem : parikhVec u ∈ a +ᵥ (AddSubmonoid.closure { q | q ∈ ps } : Set (α → ℕ)) := by
        rw [← ih, mem_parikhImage_iff]; exact ⟨u, hu, rfl⟩
      obtain ⟨y, hy, huy⟩ := hu_mem
      have hz_mem : parikhVec z ∈
          parikhImage (KStar.kstar ({canonicalWord p} : _root_.Language α)) :=
        (mem_parikhImage_iff).mpr ⟨z, hz, rfl⟩
      rw [parikhImage_kstar_singleton, parikhVec_canonicalWord] at hz_mem
      obtain ⟨n, hn⟩ := hz_mem
      refine ⟨n • p + y, AddSubmonoid.mem_sup.mpr
        ⟨n • p, AddSubmonoid.mem_closure_singleton.mpr ⟨n, rfl⟩, y, hy, rfl⟩, ?_⟩
      simp only [vadd_eq_add] at huy ⊢
      rw [← huy, hn]
      abel
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := AddSubmonoid.mem_sup.mp hm
      obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hm₁
      have hm₂_mem : a +ᵥ m₂ ∈ parikhImage (linearLang a ps) := by
        rw [ih]; exact ⟨m₂, hm₂, rfl⟩
      rw [mem_parikhImage_iff] at hm₂_mem
      obtain ⟨u, hu, hpu⟩ := hm₂_mem
      have hz_mem : n • p ∈ parikhImage (KStar.kstar ({canonicalWord p} : _root_.Language α)) := by
        rw [parikhImage_kstar_singleton, parikhVec_canonicalWord]
        exact ⟨n, rfl⟩
      rw [mem_parikhImage_iff] at hz_mem
      obtain ⟨z, hz, hpz⟩ := hz_mem
      refine ⟨u ++ z, ⟨u, hu, z, hz, rfl⟩, ?_⟩
      rw [parikhVec_append, hpu, hpz]
      simp only [vadd_eq_add]
      abel

private theorem semilinear_implies_regular {α : Type*} [Finite α] {S : Set (α → ℕ)}
    (hS : IsSemilinearSet S) :
    ∃ L : _root_.Language α, L.IsRegular ∧ parikhImage L = S := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨F, hFlin, rfl⟩ := isSemilinearSet_iff.mp hS
  have hlin : ∀ t ∈ F, ∃ L : _root_.Language α, L.IsRegular ∧ parikhImage L = t := by
    intro t ht
    obtain ⟨a, P, rfl⟩ := isLinearSet_iff.mp (hFlin t ht)
    refine ⟨linearLang a P.toList, isRegular_linearLang a P.toList, ?_⟩
    rw [parikhImage_linearLang]
    congr 2
    ext x
    simp
  have hrec : ∀ G : Finset (Set (α → ℕ)),
      (∀ t ∈ G, ∃ L : _root_.Language α, L.IsRegular ∧ parikhImage L = t) →
        ∃ L : _root_.Language α, L.IsRegular ∧ parikhImage L = ⋃₀ (G : Set (Set (α → ℕ))) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, Cslib.Language.IsRegular.zero, ?_⟩
      ext v
      simp [mem_parikhImage_iff]
    | insert t G' ht ih =>
      intro hG
      obtain ⟨L₁, hreg₁, hpar₁⟩ := hG t (Finset.mem_insert_self t G')
      obtain ⟨L₂, hreg₂, hpar₂⟩ := ih fun s hs ↦ hG s (Finset.mem_insert_of_mem hs)
      refine ⟨L₁ + L₂, hreg₁.add hreg₂, ?_⟩
      ext v
      simp only [mem_parikhImage_iff, Language.mem_add, Finset.coe_insert, Set.sUnion_insert,
        Set.mem_union, ← hpar₁, ← hpar₂]
      constructor
      · rintro ⟨w, hw | hw, rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨w, hw, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨w, Or.inl hw, rfl⟩
        · exact ⟨w, Or.inr hw, rfl⟩
  exact hrec F hlin

/-! ### 2. Every Regular Language is Context-Free -/

/-- Right-linear CFG constructed directly from a Mathlib `DFA α State`. -/
private def dfaToCFG {α : Type*} {State : Type} [Fintype α] [Fintype State]
    [DecidableEq α] [DecidableEq State] (M : DFA α State)
    [DecidablePred (· ∈ M.accept)] : ContextFreeGrammar α where
  NT := State
  initial := M.start
  rules :=
    (Finset.univ.biUnion fun q : State ↦
      Finset.univ.image fun a : α ↦
        ContextFreeRule.mk q [.terminal a, .nonterminal (M.step q a)]) ∪
    ((Finset.univ.filter fun q : State ↦ q ∈ M.accept).image fun q ↦ ContextFreeRule.mk q [])

private theorem mem_dfaToCFG_rules {α : Type*} {State : Type} [Fintype α] [Fintype State]
    [DecidableEq α] [DecidableEq State] (M : DFA α State) [DecidablePred (· ∈ M.accept)]
    (r : ContextFreeRule α State) :
    r ∈ (dfaToCFG M).rules ↔
      (∃ (q : State) (a : α), ContextFreeRule.mk q [.terminal a, .nonterminal (M.step q a)] = r) ∨
      (∃ q : State, q ∈ M.accept ∧ ContextFreeRule.mk q [] = r) := by
  change r ∈ (Finset.univ.biUnion fun q : State ↦
      Finset.univ.image fun a : α ↦
        ContextFreeRule.mk q [.terminal a, .nonterminal (M.step q a)]) ∪
    ((Finset.univ.filter fun q : State ↦ q ∈ M.accept).image fun q ↦ ContextFreeRule.mk q []) ↔ _
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

private theorem dfaToCFG_derives_of_accept {α : Type*} {State : Type} [Fintype α] [Fintype State]
    [DecidableEq α] [DecidableEq State] (M : DFA α State) [DecidablePred (· ∈ M.accept)] :
    ∀ (w : List α) (q : State), M.evalFrom q w ∈ M.accept →
      (dfaToCFG M).Derives [.nonterminal q] (w.map Symbol.terminal) := by
  intro w
  induction w with
  | nil =>
    intro q hacc
    have hr : ContextFreeRule.mk q [] ∈ (dfaToCFG M).rules :=
      (mem_dfaToCFG_rules M _).mpr (Or.inr ⟨q, hacc, rfl⟩)
    exact ContextFreeGrammar.Produces.single ⟨ContextFreeRule.mk q [], hr,
      ContextFreeRule.Rewrites.input_output⟩
  | cons a ws ih =>
    intro q hacc
    have hacc' : M.evalFrom (M.step q a) ws ∈ M.accept := by
      simpa [DFA.evalFrom_cons] using hacc
    have hr : ContextFreeRule.mk q [.terminal a, .nonterminal (M.step q a)] ∈
        (dfaToCFG M).rules :=
      (mem_dfaToCFG_rules M _).mpr (Or.inl ⟨q, a, rfl⟩)
    have hstep : (dfaToCFG M).Produces [.nonterminal q] [.terminal a, .nonterminal (M.step q a)] :=
      ⟨ContextFreeRule.mk q [.terminal a, .nonterminal (M.step q a)], hr,
        ContextFreeRule.Rewrites.input_output⟩
    have htail : (dfaToCFG M).Derives ([.terminal a] ++ [.nonterminal (M.step q a)])
        ([.terminal a] ++ ws.map Symbol.terminal) :=
      (ih (M.step q a) hacc').append_left [.terminal a]
    exact hstep.trans_derives htail

private theorem dfaToCFG_accept_of_derives {α : Type*} {State : Type} [Fintype α] [Fintype State]
    [DecidableEq α] [DecidableEq State] (M : DFA α State) [DecidablePred (· ∈ M.accept)] :
    ∀ {u v : List (Symbol α State)}, (dfaToCFG M).Derives u v →
      ∀ (q₀ : State) (p w : List α),
        u = p.map Symbol.terminal ++ [.nonterminal (M.evalFrom q₀ p)] →
        v = w.map Symbol.terminal → M.evalFrom q₀ w ∈ M.accept := by
  intro u v hder
  induction hder using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q₀ p w hu hv
    rw [hv] at hu
    have hmem : Symbol.nonterminal (M.evalFrom q₀ p) ∈ w.map Symbol.terminal := by
      rw [hu]; simp
    simp at hmem
  | @head u₁ u₂ hprod hrest ih =>
    intro q₀ p w hu hv
    obtain ⟨r, hr_mem, hrew⟩ := hprod
    obtain ⟨pre, suf, hu₁, hu₂⟩ := hrew.exists_parts
    rw [hu] at hu₁
    let r' : ContextFreeRule α State := r
    let pre' : List (Symbol α State) := pre
    let suf' : List (Symbol α State) := suf
    have hu₁' : p.map Symbol.terminal ++ [Symbol.nonterminal (M.evalFrom q₀ p)] =
        pre' ++ [Symbol.nonterminal r'.input] ++ suf' := hu₁
    have hpre_eq : pre' = p.map Symbol.terminal ∧ suf' = [] ∧ r'.input = M.evalFrom q₀ p := by
      have hno_nt : ∀ s ∈ p.map Symbol.terminal, s ≠ Symbol.nonterminal r'.input := by
        intro s hs; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs; simp
      have hlen_pre : pre'.length = p.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hidx : pre'.length < (p.map (Symbol.terminal (N := State))).length := by simp [hlt]
          have hget := congrArg (fun l : List (Symbol α State) ↦ l[pre'.length]?) hu₁'
          rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx,
            List.append_assoc, List.getElem?_append_right (le_refl pre'.length),
            Nat.sub_self] at hget
          simp only [List.cons_append, List.getElem?_cons_zero] at hget
          exact hno_nt _ (List.getElem_mem hidx) (Option.some.inj hget)
        · have hidx : p.length < pre'.length := hgt
          have hlen_map : (p.map (Symbol.terminal (N := State))).length = p.length := by simp
          have hdrop := congrArg (List.drop p.length) hu₁'
          rw [List.drop_left' hlen_map, List.append_assoc,
            List.drop_append_of_le_length (le_of_lt hidx)] at hdrop
          have hlen_drop := congrArg List.length hdrop
          simp only [List.length_append, List.length_drop,
            List.length_cons] at hlen_drop
          omega
      have hlen_map : (p.map (Symbol.terminal (N := State))).length = pre'.length := by
        simp [hlen_pre]
      have hpre : p.map Symbol.terminal = pre' := by
        have h1 := congrArg (List.take pre'.length) hu₁'
        rw [List.take_left' hlen_map, List.append_assoc, List.take_left] at h1
        exact h1
      have htail := congrArg (List.drop pre'.length) hu₁'
      rw [List.drop_left' hlen_map, List.append_assoc, List.drop_left] at htail
      simp only [List.cons_append, List.cons.injEq] at htail
      exact ⟨hpre.symm, htail.2.symm, (Symbol.nonterminal.inj htail.1).symm⟩
    obtain ⟨hpre_eq', hsuf_eq', hr_in⟩ := hpre_eq
    have hu₂' : u₂ = p.map Symbol.terminal ++ r'.output := by
      have : u₂ = pre' ++ r'.output ++ suf' := hu₂
      rw [this, hpre_eq', hsuf_eq', List.append_nil]
    have hr_cases := (mem_dfaToCFG_rules M r').mp hr_mem
    rcases hr_cases with ⟨q, a, hreq⟩ | ⟨q, hq_acc, hreq⟩
    · have hq : q = M.evalFrom q₀ p := by rw [← hr_in, ← hreq]
      have hout : r'.output = [.terminal a, .nonterminal (M.step q a)] := by rw [← hreq]
      subst hq
      have hu₂'' : u₂ = (p ++ [a]).map Symbol.terminal ++
          [.nonterminal (M.evalFrom q₀ (p ++ [a]))] := by
        rw [hu₂', hout]
        simp [DFA.evalFrom_of_append]
      exact ih q₀ (p ++ [a]) w hu₂'' hv
    · have hq : q = M.evalFrom q₀ p := by rw [← hr_in, ← hreq]
      have hout : r'.output = [] := by rw [← hreq]
      subst hq
      have hu₂_term : u₂ = p.map Symbol.terminal := by simpa [hout] using hu₂'
      have hv_eq : v = p.map Symbol.terminal := by
        have hno_nt : ∀ u' : List (Symbol α State),
            (dfaToCFG M).Derives (p.map Symbol.terminal) u' → u' = p.map Symbol.terminal := by
          intro u' hdu
          cases hdu using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | @head _ _ hp' _ =>
            obtain ⟨r'', _, hr''⟩ := hp'
            have hmem := hr''.nonterminal_input_mem
            simp at hmem
        exact hno_nt v (hu₂_term ▸ hrest)
      have hwp : w = p := by
        have heq : w.map Symbol.terminal = p.map Symbol.terminal := hv.symm.trans hv_eq
        exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) heq
      rwa [hwp]

private theorem isContextFree_of_isRegular {α : Type*} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) : L.IsContextFree := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨State, _, M, rfl⟩ := hreg
  refine ⟨dfaToCFG M, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (dfaToCFG M).Derives [.nonterminal M.start] (w.map Symbol.terminal) ↔
    M.evalFrom M.start w ∈ M.accept
  exact ⟨fun h ↦ dfaToCFG_accept_of_derives M h M.start [] w rfl rfl,
    dfaToCFG_derives_of_accept M w M.start⟩

/-! ### 3. Proposition 4 (Parikh's Theorem) -/

/-- **Proposition 4 (`main.tex:461-463`, Parikh 1966 — context-free)**: over any finite alphabet
`α`, the Parikh images of context-free languages coincide with the semilinear sets in `α → ℕ`. -/
theorem parikh_theorem_contextFree {α : Type*} [Finite α] (S : Set (α → ℕ)) :
    (∃ L : _root_.Language α, L.IsContextFree ∧ parikhImage L = S) ↔ IsSemilinearSet S := by
  constructor
  · rintro ⟨L, hcf, rfl⟩
    exact contextFree_implies_semilinear hcf
  · intro hS
    obtain ⟨L, hreg, hpar⟩ := semilinear_implies_regular hS
    exact ⟨L, isContextFree_of_isRegular hreg, hpar⟩

/-- **Proposition 4 (`main.tex:461-463`, Parikh 1966 — regular)**: over any finite alphabet `α`,
the Parikh images of regular languages coincide with the semilinear sets in `α → ℕ`. -/
theorem parikh_theorem_regular {α : Type*} [Finite α] (S : Set (α → ℕ)) :
    (∃ L : _root_.Language α, L.IsRegular ∧ parikhImage L = S) ↔ IsSemilinearSet S := by
  constructor
  · rintro ⟨L, hreg, rfl⟩
    exact contextFree_implies_semilinear (isContextFree_of_isRegular hreg)
  · exact semilinear_implies_regular

/-! ### 4. `AC^0` Circuits for `linearLang` and Proposition 5 -/

/-- Circuit matching a fixed bitstring `bits : Fin N → Bool` via a single `AND` over literals. -/
private def matchBitsCircuit {N : ℕ} (bits : Fin N → Bool) : Circuit Unbounded.signature N 1 :=
  let lit : Fin N → Circuit Unbounded.signature N 1 := fun j ↦
    if bits j then Circuit.wiring Unbounded.signature (fun _ ↦ j)
    else Unbounded.notCircuit (Signature.Hom.id Unbounded.signature)
      (Circuit.wiring Unbounded.signature (fun _ ↦ j))
  (Circuit.oneGate (σ := Unbounded.signature) (.and N) id).comp (Circuit.pi lit)

private theorem eval_matchBitsCircuit {N : ℕ} (bits : Fin N → Bool) (x : BitString N) :
    (matchBitsCircuit bits).eval Unbounded.interpretation x 0 = decide (x = bits) := by
  simp only [matchBitsCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
    Unbounded.interpretation_and, id_eq]
  have hiff : (∀ j : Fin N, (if bits j = true then Circuit.wiring Unbounded.signature (fun _ ↦ j)
      else Unbounded.notCircuit (Signature.Hom.id Unbounded.signature)
        (Circuit.wiring Unbounded.signature (fun _ ↦ j))).eval Unbounded.interpretation x 0 =
        true) ↔ x = bits := by
    rw [funext_iff]
    refine forall_congr' fun j ↦ ?_
    cases h : bits j <;> simp [Circuit.eval_wiring, Unbounded.eval_notCircuit]
  simp [hiff]

private theorem depth_matchBitsCircuit_le {N : ℕ} (bits : Fin N → Bool) :
    (matchBitsCircuit bits).depth ≤ 2 := by
  have hlit : ∀ j : Fin N,
      (if bits j then Circuit.wiring Unbounded.signature (fun _ ↦ j)
       else Unbounded.notCircuit (Signature.Hom.id Unbounded.signature)
         (Circuit.wiring Unbounded.signature (fun _ ↦ j))).depth ≤ 1 := by
    intro j
    split_ifs
    · simp [Circuit.depth_wiring]
    · exact (Unbounded.depth_notCircuit_le _).trans (by simp [Circuit.depth_wiring])
  exact (Circuit.depth_comp_le _ _).trans
    (by
      rw [Circuit.depth_oneGate]
      exact Nat.add_le_add_left (Circuit.depth_pi_le _ hlit) 1)

private theorem size_matchBitsCircuit_le {N : ℕ} (bits : Fin N → Bool) :
    (matchBitsCircuit bits).size ≤ N + 1 := by
  rw [matchBitsCircuit, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  have hsum : (∑ j : Fin N, (if bits j = true then Circuit.wiring Unbounded.signature (fun _ ↦ j)
      else Unbounded.notCircuit (Signature.Hom.id Unbounded.signature)
        (Circuit.wiring Unbounded.signature (fun _ ↦ j))).size) ≤ N := by
    calc _ ≤ ∑ _ : Fin N, 1 := Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · simp [Circuit.size_wiring]
            · simp [Unbounded.size_notCircuit, Circuit.size_wiring]
      _ = N := by simp
  exact Nat.add_le_add_right hsum 1

private theorem encodeLang_singleton_mem_AC0 {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool))
    (u : List α) : encodeLang enc ({u} : _root_.Language α) ∈ AC0 := by
  refine ConstDepth.mem_iff.mpr ⟨2, fun N ↦ N + 1,
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun N ↦ by simp⟩, fun N ↦ ?_⟩
  let eu := encodeWord enc u
  by_cases hlen : N = eu.length
  · subst hlen
    let bits : Fin eu.length → Bool := fun j ↦ eu[j]
    refine ⟨matchBitsCircuit bits, fun x ↦ ?_, depth_matchBitsCircuit_le bits,
      size_matchBitsCircuit_le bits⟩
    funext idx; fin_cases idx
    change (matchBitsCircuit bits).eval Unbounded.interpretation x 0 =
      (encodeLang enc ({u} : _root_.Language α)).slice eu.length x
    rw [eval_matchBitsCircuit]
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨u, rfl, (List.ofFn_getElem (xs := eu)).symm⟩
    · rintro ⟨w, hw, heq⟩
      have hwu : w = u := hw
      subst hwu
      funext j
      have h := congrArg (fun l : List Bool ↦ l[j.val]?) heq
      rw [List.getElem?_eq_getElem j.isLt, List.getElem?_ofFn] at h
      simp only [j.isLt, ↓reduceDIte] at h
      exact (Option.some.inj h).symm
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false, fun x ↦ ?_,
      (Unbounded.depth_constCircuit_le false).trans (by norm_num : 1 ≤ 2),
      by simp only [Unbounded.size_constCircuit]; omega⟩
    funext idx; fin_cases idx
    change (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false).eval
      Unbounded.interpretation x 0 = (encodeLang enc ({u} : _root_.Language α)).slice N x
    rw [Unbounded.eval_constCircuit]
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w hw heq
    have hwu : w = u := hw
    subst hwu
    exact hlen (by simpa [eu] using (congrArg List.length heq).symm)

private theorem encodeWord_replicate_flatten {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool))
    (q : ℕ) (u : List α) :
    encodeWord enc (List.replicate q u).flatten =
      (List.replicate q (encodeWord enc u)).flatten := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, List.flatten_cons, encodeWord_append, ih, List.replicate_succ,
      List.flatten_cons]

private theorem getElem_replicate_flatten {β : Type*} (l : List β) (hl : 0 < l.length) :
    ∀ (m j : ℕ) (hj : j < (List.replicate m l).flatten.length),
      (List.replicate m l).flatten[j]'hj = l[j % l.length]'(Nat.mod_lt _ hl) := by
  intro m
  induction m with
  | zero => intro j hj; simp at hj
  | succ m ihm =>
    intro j hj
    have hcongr : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1 : i₁ < l.length) (h2 : i₂ < l.length),
        l[i₁]'h1 = l[i₂]'h2 := by rintro _ _ rfl _ _; rfl
    have heq_list : (List.replicate (m + 1) l).flatten = l ++ (List.replicate m l).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    have hstep : (List.replicate (m + 1) l).flatten[j]'hj =
        (l ++ (List.replicate m l).flatten)[j]'(by rwa [← heq_list]) := by
      have hc : ∀ {l₁ l₂ : List β} (heq : l₁ = l₂) (h1 : j < l₁.length) (h2 : j < l₂.length),
          l₁[j]'h1 = l₂[j]'h2 := by rintro _ _ rfl _ _; rfl
      exact hc heq_list _ _
    rw [hstep]
    by_cases hjlt : j < l.length
    · rw [List.getElem_append_left hjlt]
      exact hcongr (Nat.mod_eq_of_lt hjlt).symm _ _
    · rw [List.getElem_append_right (not_lt.mp hjlt)]
      have hsub : (j - l.length) % l.length = j % l.length := by
        have h1 := Nat.add_mod_left l.length (j - l.length)
        rw [Nat.add_sub_of_le (not_lt.mp hjlt)] at h1
        exact h1.symm
      have hj' : j - l.length < (List.replicate m l).flatten.length := by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
          smul_eq_mul] at hj ⊢
        rw [Nat.add_mul, one_mul] at hj
        omega
      rw [ihm (j - l.length) hj']
      exact hcongr hsub _ _

private theorem encodeLang_kstar_singleton_mem_AC0 {α : Type*} {k : ℕ} (hk : 0 < k)
    (enc : α ↪ (Fin k → Bool)) (u : List α) :
    encodeLang enc (KStar.kstar ({u} : _root_.Language α)) ∈ AC0 := by
  by_cases hu : u = []
  · subst hu
    have heq : KStar.kstar ({[]} : _root_.Language α) = {[]} := by
      ext w
      simp only [Language.mem_kstar]
      constructor
      · rintro ⟨ls, rfl, hls⟩
        induction ls with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatten_cons, hls x List.mem_cons_self, List.nil_append]
          exact ih fun y hy ↦ hls y (List.mem_cons_of_mem _ hy)
      · rintro rfl; exact ⟨[], rfl, fun _ h ↦ by simp at h⟩
    rw [heq]
    exact encodeLang_singleton_mem_AC0 enc []
  · let eu := encodeWord enc u
    have heu_pos : 0 < eu.length := by
      rw [encodeWord_length]
      exact Nat.mul_pos (List.length_pos_of_ne_nil hu) hk
    refine ConstDepth.mem_iff.mpr ⟨2, fun N ↦ N + 1,
      polynomiallyBounded_iff_le.mpr ⟨1, 1, fun N ↦ by simp⟩, fun N ↦ ?_⟩
    by_cases hdvd : eu.length ∣ N
    · let bits : Fin N → Bool := fun j ↦ eu[j.val % eu.length]'(Nat.mod_lt _ heu_pos)
      refine ⟨matchBitsCircuit bits, fun x ↦ ?_, depth_matchBitsCircuit_le bits,
        size_matchBitsCircuit_le bits⟩
      funext idx; fin_cases idx
      change (matchBitsCircuit bits).eval Unbounded.interpretation x 0 =
        (encodeLang enc (KStar.kstar ({u} : _root_.Language α))).slice N x
      rw [eval_matchBitsCircuit]
      apply Bool.eq_iff_iff.mpr
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff, decide_eq_true_eq]
      constructor
      · rintro rfl
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(List.replicate q u).flatten,
          ⟨List.replicate q u, rfl, fun s hs ↦ (List.mem_replicate.mp hs).2⟩, ?_⟩
        rw [encodeWord_replicate_flatten]
        refine List.ext_getElem (by simp [eu, hq, mul_comm]) fun j hj1 hj2 ↦ ?_
        rw [List.getElem_ofFn]
        exact getElem_replicate_flatten eu heu_pos q j hj1
      · rintro ⟨w, ⟨ls, rfl, hls⟩, henc⟩
        have hls_eq : ls = List.replicate ls.length u := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          rw [List.getElem_replicate]
          exact hls _ (List.getElem_mem hi1)
        rw [hls_eq, encodeWord_replicate_flatten] at henc
        funext j
        have hget := congrArg (fun l : List Bool ↦ l[j.val]?) henc
        rw [List.getElem?_ofFn] at hget
        simp only [j.isLt, ↓reduceDIte] at hget
        have hj_lt : j.val < (List.replicate ls.length eu).flatten.length := by
          have := congrArg List.length henc; simp [eu] at this ⊢; omega
        rw [List.getElem?_eq_getElem hj_lt] at hget
        exact (Option.some.inj hget).symm.trans
          (getElem_replicate_flatten eu heu_pos ls.length j.val hj_lt)
    · refine ⟨Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false, fun x ↦ ?_,
        (Unbounded.depth_constCircuit_le false).trans (by norm_num : 1 ≤ 2),
        by simp only [Unbounded.size_constCircuit]; omega⟩
      funext idx; fin_cases idx
      change (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false).eval
        Unbounded.interpretation x 0 =
          (encodeLang enc (KStar.kstar ({u} : _root_.Language α))).slice N x
      rw [Unbounded.eval_constCircuit]
      apply Bool.eq_iff_iff.mpr
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      rintro w ⟨ls, rfl, hls⟩ henc
      have hls_eq : ls = List.replicate ls.length u := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        rw [List.getElem_replicate]
        exact hls _ (List.getElem_mem hi1)
      have hlen := congrArg List.length henc
      rw [encodeWord_length, hls_eq, List.length_flatten, List.map_replicate,
        List.sum_replicate, smul_eq_mul, List.length_ofFn] at hlen
      have hlen2 : ls.length * eu.length = N := by
        dsimp only [eu]; rw [encodeWord_length]; linarith
      exact hdvd ⟨ls.length, by linarith⟩

private theorem encodeLang_mul_mem_AC0 {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool))
    {L₁ L₂ : _root_.Language α}
    (h₁ : encodeLang enc L₁ ∈ AC0) (h₂ : encodeLang enc L₂ ∈ AC0) :
    encodeLang enc (L₁ * L₂) ∈ AC0 := by
  obtain ⟨d₁, s₁, hs₁, hC₁⟩ := ConstDepth.mem_iff.mp h₁
  obtain ⟨d₂, s₂, hs₂, hC₂⟩ := ConstDepth.mem_iff.mp h₂
  obtain ⟨c₁, e₁, hc₁⟩ := polynomiallyBounded_iff_le.mp hs₁
  obtain ⟨c₂, e₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hs₂
  let E := max e₁ e₂
  let bound : ℕ → ℕ := fun N ↦ (c₁ + c₂ + 2) * (N + 1) ^ (E + 1)
  have hpoly : PolynomiallyBounded bound :=
    polynomiallyBounded_iff_le.mpr ⟨c₁ + c₂ + 2, E + 1, fun _ ↦ le_rfl⟩
  refine ConstDepth.mem_iff.mpr ⟨max d₁ d₂ + 2, bound, hpoly, fun N ↦ ?_⟩
  let C₁of : (m : Fin (N + 1)) → Circuit Unbounded.signature m.val 1 := fun m ↦ (hC₁ m.val).choose
  let C₂of : (m : Fin (N + 1)) → Circuit Unbounded.signature (N - m.val) 1 :=
    fun m ↦ (hC₂ (N - m.val)).choose
  let wL : (m : Fin (N + 1)) → Circuit Unbounded.signature N m.val :=
    fun m ↦ Circuit.wiring Unbounded.signature fun i : Fin m.val ↦ ⟨i.val, by omega⟩
  let wR : (m : Fin (N + 1)) → Circuit Unbounded.signature N (N - m.val) :=
    fun m ↦ Circuit.wiring Unbounded.signature fun i : Fin (N - m.val) ↦ ⟨m.val + i.val, by omega⟩
  let branch : Fin (N + 1) → Circuit Unbounded.signature N 1 := fun m ↦
    Unbounded.binCircuit (Signature.Hom.id Unbounded.signature) (.and 2) rfl
      ((C₁of m).comp (wL m)) ((C₂of m).comp (wR m))
  let C : Circuit Unbounded.signature N 1 :=
    (Circuit.oneGate (σ := Unbounded.signature) (.or (N + 1)) id).comp (Circuit.pi branch)
  refine ⟨C, fun x ↦ ?_, ?_, ?_⟩
  · funext idx; fin_cases idx
    change C.eval Unbounded.interpretation x 0 = (encodeLang enc (L₁ * L₂)).slice N x
    simp only [C, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      Unbounded.interpretation_or, id_eq]
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff, decide_eq_true_eq]
    have hbranch : ∀ m : Fin (N + 1),
        (branch m).eval Unbounded.interpretation x 0 = true ↔
          (List.ofFn fun i : Fin m.val ↦ x ⟨i.val, by omega⟩) ∈ encodeLang enc L₁ ∧
          (List.ofFn fun i : Fin (N - m.val) ↦ x ⟨m.val + i.val, by omega⟩) ∈
            encodeLang enc L₂ := by
      intro m
      simp only [branch, Unbounded.eval_binCircuit_and, Bool.and_eq_true, Circuit.eval_comp]
      have h1 := congrFun ((hC₁ m.val).choose_spec.1 (fun i : Fin m.val ↦ x ⟨i.val, by omega⟩)) 0
      have h2 := congrFun ((hC₂ (N - m.val)).choose_spec.1
        (fun i : Fin (N - m.val) ↦ x ⟨m.val + i.val, by omega⟩)) 0
      have hwL : (wL m).eval Unbounded.interpretation x =
          fun i : Fin m.val ↦ x ⟨i.val, by omega⟩ :=
        Circuit.eval_wiring _ _ _
      have hwR : (wR m).eval Unbounded.interpretation x =
          fun i : Fin (N - m.val) ↦ x ⟨m.val + i.val, by omega⟩ :=
        Circuit.eval_wiring _ _ _
      rw [hwL, hwR, h1, h2]
      simp only [single_apply, Language.slice_eq_true_iff]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨hL1, hL2⟩ := (hbranch m).mp hm
      rw [mem_encodeLang_iff] at hL1 hL2
      obtain ⟨u, hu, heu⟩ := hL1
      obtain ⟨v, hv, hev⟩ := hL2
      refine ⟨u ++ v, Language.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
      rw [encodeWord_append, heu, hev]
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
      rw [List.getElem_ofFn]
      by_cases hj : j < m.val
      · rw [List.getElem_append_left (by simp [hj]), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        congr 1; ext; simp; omega
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, henc⟩
      rw [encodeWord_append] at henc
      have hlen : (encodeWord enc u).length + (encodeWord enc v).length = N := by
        simpa using congrArg List.length henc
      let m : Fin (N + 1) := ⟨(encodeWord enc u).length, by omega⟩
      refine ⟨m, (hbranch m).mpr ⟨?_, ?_⟩⟩
      · rw [mem_encodeLang_iff]
        refine ⟨u, hu, List.ext_getElem (by simp [m]) fun j hj1 hj2 ↦ ?_⟩
        rw [List.getElem_ofFn]
        have hget := congrArg (fun l : List Bool ↦ l[j]?) henc
        rw [List.getElem?_append_left hj1, List.getElem?_eq_getElem hj1, List.getElem?_ofFn] at hget
        have hjN : j < N := by omega
        simp only [hjN, ↓reduceDIte] at hget
        exact Option.some.inj hget
      · rw [mem_encodeLang_iff]
        refine ⟨v, hv, List.ext_getElem (by simp [m]; omega) fun j hj1 hj2 ↦ ?_⟩
        rw [List.getElem_ofFn]
        have hget := congrArg (fun l : List Bool ↦ l[m.val + j]?) henc
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj1, List.getElem?_ofFn] at hget
        have hjN : m.val + j < N := by dsimp only [m]; omega
        simp only [hjN, ↓reduceDIte] at hget
        exact Option.some.inj hget
  · have hbr_depth : ∀ m : Fin (N + 1), (branch m).depth ≤ max d₁ d₂ + 1 := fun m ↦ by
      have hdL : ((C₁of m).comp (wL m)).depth ≤ d₁ :=
        (Circuit.depth_comp_le _ _).trans (by
          rw [Circuit.depth_wiring, add_zero]; exact (hC₁ m.val).choose_spec.2.1)
      have hdR : ((C₂of m).comp (wR m)).depth ≤ d₂ :=
        (Circuit.depth_comp_le _ _).trans (by
          rw [Circuit.depth_wiring, add_zero]; exact (hC₂ (N - m.val)).choose_spec.2.1)
      exact (Unbounded.depth_binCircuit_le _ _ _ _).trans
        (Nat.add_le_add_right (max_le_max hdL hdR) 1)
    exact (Circuit.depth_comp_le _ _).trans (by
      rw [Circuit.depth_oneGate]
      have hpi := Circuit.depth_pi_le branch hbr_depth
      omega)
  · rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
    have hbr_size : ∀ m : Fin (N + 1), (branch m).size ≤ (c₁ + c₂ + 1) * (N + 1) ^ E := fun m ↦ by
      rw [Unbounded.size_binCircuit, Circuit.size_comp, Circuit.size_comp,
        Circuit.size_wiring, Circuit.size_wiring, zero_add, zero_add]
      have hsL : (C₁of m).size ≤ c₁ * (N + 1) ^ E := by
        calc (C₁of m).size ≤ s₁ m.val := (hC₁ m.val).choose_spec.2.2
          _ ≤ c₁ * (m.val + 1) ^ e₁ := hc₁ m.val
          _ ≤ c₁ * (N + 1) ^ e₁ :=
            Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) e₁)
          _ ≤ c₁ * (N + 1) ^ E :=
            Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_left _ _))
      have hsR : (C₂of m).size ≤ c₂ * (N + 1) ^ E := by
        calc (C₂of m).size ≤ s₂ (N - m.val) := (hC₂ (N - m.val)).choose_spec.2.2
          _ ≤ c₂ * (N - m.val + 1) ^ e₂ := hc₂ (N - m.val)
          _ ≤ c₂ * (N + 1) ^ e₂ :=
            Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) e₂)
          _ ≤ c₂ * (N + 1) ^ E :=
            Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_right _ _))
      have hpow_pos : 1 ≤ (N + 1) ^ E := Nat.one_le_pow E (N + 1) (Nat.succ_pos N)
      have hmul : (c₁ + c₂ + 1) * (N + 1) ^ E =
          c₁ * (N + 1) ^ E + c₂ * (N + 1) ^ E + (N + 1) ^ E := by ring
      omega
    have hsum : (∑ m : Fin (N + 1), (branch m).size) ≤
        (N + 1) * ((c₁ + c₂ + 1) * (N + 1) ^ E) := by
      calc _ ≤ ∑ _ : Fin (N + 1), (c₁ + c₂ + 1) * (N + 1) ^ E :=
              Finset.sum_le_sum fun m _ ↦ hbr_size m
        _ = (N + 1) * ((c₁ + c₂ + 1) * (N + 1) ^ E) := by simp
    have hpow_pos : 1 ≤ (N + 1) ^ (E + 1) := Nat.one_le_pow (E + 1) (N + 1) (Nat.succ_pos N)
    have hbd : bound N = (N + 1) * ((c₁ + c₂ + 1) * (N + 1) ^ E) + (N + 1) ^ (E + 1) := by
      dsimp only [bound]; ring
    linarith

private theorem encodeLang_linearLang_mem_AC0 {α : Type*} [Fintype α] {k : ℕ} (hk : 0 < k)
    (enc : α ↪ (Fin k → Bool)) (a : α → ℕ) (ps : List (α → ℕ)) :
    encodeLang enc (linearLang a ps) ∈ AC0 := by
  induction ps with
  | nil => exact encodeLang_singleton_mem_AC0 enc (canonicalWord a)
  | cons p ps ih =>
    exact encodeLang_mul_mem_AC0 enc ih
      (encodeLang_kstar_singleton_mem_AC0 hk enc (canonicalWord p))

private theorem encodeLang_add {α : Type*} {k : ℕ} (enc : α ↪ (Fin k → Bool))
    (L₁ L₂ : _root_.Language α) :
    encodeLang enc (L₁ + L₂) = encodeLang enc L₁ ⊔ encodeLang enc L₂ := by
  ext bs
  change bs ∈ encodeLang enc (L₁ + L₂) ↔ bs ∈ encodeLang enc L₁ ∨ bs ∈ encodeLang enc L₂
  simp only [mem_encodeLang_iff, Language.mem_add]
  constructor
  · rintro ⟨w, h1 | h2, rfl⟩
    · exact Or.inl ⟨w, h1, rfl⟩
    · exact Or.inr ⟨w, h2, rfl⟩
  · rintro (⟨w, h1, rfl⟩ | ⟨w, h2, rfl⟩)
    · exact ⟨w, Or.inl h1, rfl⟩
    · exact ⟨w, Or.inr h2, rfl⟩

/-- **Proposition 5, Part 1 (`\label{prop:parikh_uhat}`, `main.tex:467-470`)**: every regular
language `L` over a finite alphabet `α` has a Parikh-equivalent language accepted by a `UHAT`. -/
theorem exists_parikhEquiv_uhat_of_isRegular {α : Type*} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) :
    ∃ L' : _root_.Language α, ParikhEquiv L L' ∧ IsUHATLanguage L' := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsemi : IsSemilinearSet (parikhImage L) :=
    (parikh_theorem_regular (parikhImage L)).mp ⟨L, hreg, rfl⟩
  obtain ⟨F, hFlin, hFunion⟩ := isSemilinearSet_iff.mp hsemi
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let k : ℕ := Fintype.card α + 1
  have hk : 0 < k := Nat.succ_pos _
  let enc : α ↪ (Fin k → Bool) :=
    ⟨fun a j ↦ decide (j.val = (eα a).val), fun a b h ↦ by
      have hj := congrFun h ⟨(eα a).val, by have := (eα a).isLt; omega⟩
      simp only [decide_true] at hj
      exact eα.injective (Fin.ext (of_decide_eq_true hj.symm))⟩
  have hlin : ∀ t ∈ F,
      ∃ Lt : _root_.Language α, Lt.IsRegular ∧ encodeLang enc Lt ∈ AC0 ∧ parikhImage Lt = t := by
    intro t ht
    obtain ⟨a, P, rfl⟩ := isLinearSet_iff.mp (hFlin t ht)
    refine ⟨linearLang a P.toList, isRegular_linearLang a P.toList,
      encodeLang_linearLang_mem_AC0 hk enc a P.toList, ?_⟩
    rw [parikhImage_linearLang]
    congr 2; ext x; simp
  have hrec : ∀ G : Finset (Set (α → ℕ)),
      (∀ t ∈ G, ∃ Lt : _root_.Language α,
        Lt.IsRegular ∧ encodeLang enc Lt ∈ AC0 ∧ parikhImage Lt = t) →
      ∃ LG : _root_.Language α,
        LG.IsRegular ∧ encodeLang enc LG ∈ AC0 ∧ parikhImage LG = ⋃₀ (G : Set (Set (α → ℕ))) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, Cslib.Language.IsRegular.zero, ?_, ?_⟩
      · have hempty : encodeLang enc (0 : _root_.Language α) = ⊥ := by
          ext bs
          change bs ∈ encodeLang enc (0 : _root_.Language α) ↔ False
          simp [mem_encodeLang_iff]
        rw [hempty]
        exact ConstDepth.bot_mem (Signature.Hom.id Unbounded.signature)
      · ext v; simp [mem_parikhImage_iff]
    | insert t G' ht ih =>
      intro hG
      obtain ⟨L₁, hreg₁, hac₁, hpar₁⟩ := hG t (Finset.mem_insert_self t G')
      obtain ⟨L₂, hreg₂, hac₂, hpar₂⟩ := ih fun s hs ↦ hG s (Finset.mem_insert_of_mem hs)
      refine ⟨L₁ + L₂, hreg₁.add hreg₂, ?_, ?_⟩
      · rw [encodeLang_add]
        exact ConstDepth.sup (Signature.Hom.id Unbounded.signature) hac₁ hac₂
      · ext v
        simp only [mem_parikhImage_iff, Language.mem_add, Finset.coe_insert, Set.sUnion_insert,
          Set.mem_union, ← hpar₁, ← hpar₂]
        constructor
        · rintro ⟨w, hw | hw, rfl⟩
          · exact Or.inl ⟨w, hw, rfl⟩
          · exact Or.inr ⟨w, hw, rfl⟩
        · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
          · exact ⟨w, Or.inl hw, rfl⟩
          · exact ⟨w, Or.inr hw, rfl⟩
  obtain ⟨L', hreg', hac0', hpar'⟩ := hrec F hlin
  refine ⟨L', ?_, regular_ac0_uhat_accepted hreg' (inAC0_iff.mpr ⟨k, hk, enc, hac0'⟩)⟩
  rw [parikhEquiv_iff, hpar', hFunion]

/-- **Proposition 5, Part 2 (`\label{prop:parikh_uhat}`, `main.tex:467-470`)**: over any nonempty
finite alphabet `α`, there is a `UHAT`-accepted language `L ⊆ α^+` (specifically `{a^k | k prime}`)
with no Parikh-equivalent regular language. -/
theorem exists_uhat_no_parikhEquiv_regular {α : Type*} [Finite α] [Nonempty α] :
    ∃ L : _root_.Language α,
      [] ∉ L ∧ IsUHATLanguage L ∧ ∀ R : _root_.Language α, R.IsRegular → ¬ParikhEquiv L R := by
  let _ : DecidableEq α := Classical.decEq α
  let a₀ : α := Classical.arbitrary α
  let primePred : UnaryNumPred := ⟨fun _ _ i ↦ decide (Nat.Prime (i.val + 1))⟩
  let isLast : LTLMon α := .not (.next .top)
  let allA : LTLMon α := .not (.untilOp .top (.not (.letter a₀)))
  let hasPrimeLen : LTLMon α := .untilOp .top (.and isLast (.numPred primePred))
  let φ : LTLMon α := .and allA hasPrimeLen
  have hmem_φ : ∀ w : List α,
      w ∈ φ.lang ↔ (∀ x ∈ w, x = a₀) ∧ Nat.Prime w.length := by
    intro w
    rw [mem_ltlMonLang_iff]
    constructor
    · rintro ⟨hw, hsat⟩
      simp only [φ, LTLMon.sat_and, allA, hasPrimeLen, LTLMon.sat_not, LTLMon.sat_untilOp,
        LTLMon.sat_top, implies_true, and_true, LTLMon.sat_letter, isLast, LTLMon.sat_next,
        LTLMon.sat_numPred, primePred, decide_eq_true_eq] at hsat
      obtain ⟨hall, j, _, hjlast, hjprime⟩ := hsat
      have hlast_val : j.val + 1 = w.length := by
        have h1 := j.isLt
        have h2 : ¬ j.val + 1 < w.length := fun h ↦ hjlast ⟨h, trivial⟩
        omega
      refine ⟨fun x hx ↦ ?_, by simpa [hlast_val] using hjprime⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      by_contra hne
      exact hall ⟨⟨idx, hidx⟩, Nat.zero_le _, hne⟩
    · rintro ⟨hall, hprime⟩
      have hw : w ≠ [] := by
        intro hnil; subst hnil; exact Nat.not_prime_zero hprime
      refine ⟨hw, ?_⟩
      simp only [φ, LTLMon.sat_and, allA, hasPrimeLen, LTLMon.sat_not, LTLMon.sat_untilOp,
        LTLMon.sat_top, implies_true, and_true, LTLMon.sat_letter, isLast, LTLMon.sat_next,
        LTLMon.sat_numPred, primePred, decide_eq_true_eq]
      refine ⟨?_, ⟨w.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.one_pos⟩,
        Nat.zero_le _, ?_, ?_⟩
      · rintro ⟨j, _, hjne⟩
        exact hjne (hall w[j] (List.getElem_mem j.isLt))
      · rintro ⟨h, _⟩
        dsimp only at h
        have := List.length_pos_of_ne_nil hw; omega
      · simp only [Fin.val_castSucc]
        have := List.length_pos_of_ne_nil hw
        have heq : w.length - 1 + 1 = w.length := by omega
        rwa [heq]
  refine ⟨φ.lang, nil_notMem_ltlMonLang φ, ltlMon_uhat_accepted φ, fun R hR hpeq ↦ ?_⟩
  have hsemiR : IsSemilinearSet (parikhImage φ.lang) := by
    rw [parikhEquiv_iff.mp hpeq]
    exact (parikh_theorem_regular (parikhImage R)).mp ⟨R, hR, rfl⟩
  let evalA : (α → ℕ) →+ ℕ := Pi.evalAddMonoidHom (fun _ : α ↦ ℕ) a₀
  have hsemiP : IsSemilinearSet { n : ℕ | Nat.Prime n } := by
    have himg : evalA '' parikhImage φ.lang = { n : ℕ | Nat.Prime n } := by
      ext n
      simp only [Set.mem_image, mem_parikhImage_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        obtain ⟨hall, hprime⟩ := (hmem_φ w).mp hw
        have hcnt : w.count a₀ = w.length :=
          List.count_eq_length.mpr fun b hb ↦ (hall b hb).symm
        simpa [evalA, parikhVec_apply, hcnt] using hprime
      · intro hprime
        refine ⟨parikhVec (List.replicate n a₀),
          ⟨List.replicate n a₀, (hmem_φ _).mpr ⟨fun x hx ↦ (List.mem_replicate.mp hx).2,
            by simpa using hprime⟩, rfl⟩, ?_⟩
        simp [evalA, parikhVec_apply]
    rw [← himg]
    exact hsemiR.image evalA
  obtain ⟨k, p, hp_pos, hper⟩ := Nat.isSemilinearSet_iff_ultimately_periodic.mp hsemiP
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max k 2)
  have hstep : ∀ t : ℕ, Nat.Prime (q + t * p) := by
    intro t
    induction t with
    | zero => simpa using hq_prime
    | succ t ih =>
      have hge : k ≤ q + t * p := le_trans (le_max_left k 2) (le_trans hq_ge (Nat.le_add_right _ _))
      have hnext := (hper (q + t * p) hge).mp ih
      have heq : q + t * p + p = q + (t + 1) * p := by ring
      rwa [← heq]
  have hqmul : Nat.Prime (q * (1 + p)) := by
    have heq : q + q * p = q * (1 + p) := by ring
    rw [← heq]
    exact hstep q
  have hq2 : 2 ≤ q := le_trans (le_max_right k 2) hq_ge
  exact Nat.not_prime_mul (by omega : q ≠ 1) (by omega : 1 + p ≠ 1) hqmul

end Papers.arxiv_2310_03817

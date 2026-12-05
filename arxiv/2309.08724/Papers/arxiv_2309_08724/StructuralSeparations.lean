module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08724.Defs
public import PaperLib.Computability.Automata.Subregular.Separations

import Papers.arxiv_2309_08724.PowerWitness
import Papers.arxiv_2309_08724.RuleWitnesses

/-!
# Monoidal, Combinational, Nilpotent, and Suffix-Closed `cIC(F)` Relations

This module establishes the inclusion `cIC(MON) ⊆ cIC(COMB)` and the strict separation witnesses
`cIC(FIN) \ cIC(COMB)`, `cIC(COMB) \ cIC(NIL)`, and `cIC(SUF) \ cIC(MON)` needed for Figures 2
and 3 (`\label{ic-fig-sep}`, **Theorem 3.15** `\label{th-ec-comp}`) of
`arXiv:2309.08724`.
-/

public section

open scoped Computability List
open PaperLib

namespace Papers.arxiv_2309_08724

/-! ## 1. `cIC(MON) ⊆ cIC(COMB)` -/

/-- Inclusion `\mathcal{IC}(\mathit{MON}) ⊆ \mathcal{IC}(\mathit{COMB})` depicted in Figures 2 and 3
(`ic-hier-comp-rev.tex`, lines 545 and 1155). -/
theorem cIC_mon_subset_cIC_comb : cIC .mon ⊆ cIC .comb := by
  classical
  rintro V _ L ⟨G, rfl⟩
  -- For each `sp ∈ G.pairs`:
  -- (A) nonempty subwords in `sp.subalphabet^+` (`⊤ * Set.univ` over `sp.subalphabet`)
  -- (B_a) for each `a : V`, `{a}^+` with contexts `([], u ++ v)` and `(u ++ v, [])` simulating
  --     `x₂ = []` on nonempty words.
  let mkPosPair (sp : SelectionPair V .mon) : SelectionPair V .comb :=
    { subalphabet := sp.subalphabet
      selLang := ⊤ * (show Language _ from { w | ∃ x ∈ (Set.univ : Set _), w = [x] })
      sel_mem := ⟨Set.univ, rfl⟩
      contexts := sp.contexts
      contexts_nonempty := sp.contexts_nonempty }
  let mkLetterPair (sp : SelectionPair V .mon) (a : V) : SelectionPair V .comb :=
    { subalphabet := {a}
      selLang := ⊤ * (show Language _ from { w | ∃ x ∈ (Set.univ : Set _), w = [x] })
      sel_mem := ⟨Set.univ, rfl⟩
      contexts :=
        (sp.contexts.image fun uv ↦ ([], uv.1 ++ uv.2)) ∪
          (sp.contexts.image fun uv ↦ (uv.1 ++ uv.2, []))
      contexts_nonempty := fun pq hpq ↦ by
        rcases Finset.mem_union.mp hpq with h1 | h2
        · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h1
          right
          rcases sp.contexts_nonempty uv huv with h | h <;> simp [h]
        · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
          left
          rcases sp.contexts_nonempty uv huv with h | h <;> simp [h] }
  let newPairs : List (SelectionPair V .comb) :=
    G.pairs.flatMap fun sp ↦
      mkPosPair sp :: (Finset.univ : Finset V).toList.map (mkLetterPair sp)
  let extraAxioms : Finset (List V) :=
    if ([] : List V) ∈ G.axioms then
      G.axioms ∪ G.pairs.toFinset.biUnion fun sp ↦ sp.contexts.image fun uv ↦ uv.1 ++ uv.2
    else
      G.axioms
  let G' : ContextualGrammar V .comb := ⟨newPairs, extraAxioms⟩
  refine ⟨G', ?_⟩
  -- Every `G'` step is a valid `G` step!
  have hstep_sound : ∀ x y, G'.InternalStep x y → G.InternalStep x y := by
    rintro x y ⟨sp', hsp', x₁, x₂, x₃, pq, hpq, rfl, hx₂, rfl⟩
    simp only [G', newPairs, List.mem_flatMap, List.mem_cons, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and] at hsp'
    obtain ⟨sp, hsp, rfl | ⟨a, rfl⟩⟩ := hsp'
    · obtain ⟨u, _, rfl⟩ := hx₂
      exact ⟨sp, hsp, x₁, u.map Subtype.val, x₃, pq, hpq, rfl,
        ⟨u, sp.sel_mem.symm ▸ trivial, rfl⟩, rfl⟩
    · have hnil_lift : ([] : List V) ∈ sp.liftLang := ⟨[], sp.sel_mem.symm ▸ trivial, rfl⟩
      rcases Finset.mem_union.mp hpq with h1 | h2
      · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨sp, hsp, x₁ ++ x₂, [], x₃, uv, huv, by simp [List.append_assoc], hnil_lift,
          by simp [List.append_assoc]⟩
      · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨sp, hsp, x₁, [], x₂ ++ x₃, uv, huv, by simp [List.append_assoc], hnil_lift,
          by simp [List.append_assoc]⟩
  -- Every `G` step on a NONEMPTY word `x ≠ []` is simulated by a `G'` step!
  have hstep_complete_ne : ∀ x y, x ≠ [] → G.InternalStep x y → G'.InternalStep x y := by
    rintro x y hx_ne ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩
    by_cases hx₂_nil : x₂ = []
    · subst hx₂_nil
      simp only [List.append_nil] at hx_ne ⊢
      by_cases hx₁_nil : x₁ = []
      · subst hx₁_nil
        rcases x₃ with _ | ⟨a, q⟩
        · exact absurd rfl hx_ne
        · refine ⟨mkLetterPair sp a, ?_, [], [a], q, (uv.1 ++ uv.2, []), ?_, rfl, ?_,
            by simp [List.append_assoc]⟩
          · simp only [G', newPairs, List.mem_flatMap, List.mem_cons, List.mem_map,
              Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨sp, hsp, Or.inr ⟨a, rfl⟩⟩
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨uv, huv, rfl⟩)
          · refine ⟨[⟨a, Finset.mem_singleton_self a⟩], ?_, rfl⟩
            exact Language.append_mem_mul (a := []) (b := [_]) trivial ⟨_, trivial, rfl⟩
      · obtain ⟨q, a, rfl⟩ := List.eq_nil_or_concat x₁ |>.resolve_left hx₁_nil
        rw [List.concat_eq_append]
        refine ⟨mkLetterPair sp a, ?_, q, [a], x₃, ([], uv.1 ++ uv.2), ?_,
          by simp [List.append_assoc], ?_, by simp [List.append_assoc]⟩
        · simp only [G', newPairs, List.mem_flatMap, List.mem_cons, List.mem_map,
            Finset.mem_toList, Finset.mem_univ, true_and]
          exact ⟨sp, hsp, Or.inr ⟨a, rfl⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨uv, huv, rfl⟩)
        · refine ⟨[⟨a, Finset.mem_singleton_self a⟩], ?_, rfl⟩
          exact Language.append_mem_mul (a := []) (b := [_]) trivial ⟨_, trivial, rfl⟩
    · obtain ⟨u, _, hu_eq⟩ := hx₂
      have hu_ne : u ≠ [] := fun h ↦ hx₂_nil (by simp [← hu_eq, h])
      obtain ⟨p_u, c_u, hu_concat⟩ := List.eq_nil_or_concat u |>.resolve_left hu_ne
      rw [List.concat_eq_append] at hu_concat
      refine ⟨mkPosPair sp, ?_, x₁, x₂, x₃, uv, huv, rfl, ?_, rfl⟩
      · simp only [G', newPairs, List.mem_flatMap, List.mem_cons]
        exact ⟨sp, hsp, Or.inl rfl⟩
      · refine ⟨u, ?_, hu_eq⟩
        rw [hu_concat]
        exact Language.append_mem_mul trivial ⟨c_u, trivial, rfl⟩
  apply le_antisymm
  · rintro z ⟨x, hx, hder⟩
    have hx_G : x ∈ G.internalLanguage := by
      by_cases hnil_ax : ([] : List V) ∈ G.axioms
      · simp only [G', extraAxioms, hnil_ax, ↓reduceIte, Finset.mem_union,
          Finset.mem_biUnion, List.mem_toFinset] at hx
        rcases hx with hx0 | ⟨sp, hsp, huv_im⟩
        · exact G.axiom_mem_internalLanguage hx0
        · obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp huv_im
          exact G.step_mem_internalLanguage (G.axiom_mem_internalLanguage hnil_ax)
            ⟨sp, hsp, [], [], [], uv, huv, rfl, ⟨[], sp.sel_mem.symm ▸ trivial, rfl⟩,
              by simp⟩
      · simp only [G', extraAxioms, hnil_ax, ↓reduceIte] at hx
        exact G.axiom_mem_internalLanguage hx
    clear hx
    induction hder with
    | refl => exact hx_G
    | tail _ hs ih => exact G.step_mem_internalLanguage ih (hstep_sound _ _ hs)
  · rintro z ⟨x, hx, hder⟩
    have hlen_mono : ∀ {a b : List V}, G.InternalDerives a b → a.length ≤ b.length := by
      intro a b hd'
      induction hd' with
      | refl => exact le_rfl
      | tail _ hs ihl =>
        obtain ⟨_, _, x₁, x₂, x₃, uv, _, rfl, _, rfl⟩ := hs
        simp only [List.length_append] at ihl ⊢; omega
    have hder_ne : ∀ u w, u ≠ [] → u ∈ G'.internalLanguage → G.InternalDerives u w →
        w ∈ G'.internalLanguage := by
      intro u w hu_ne hu_mem hd
      induction hd with
      | refl => exact hu_mem
      | @tail m w' h1 hs ih =>
        have hm_pos : 1 ≤ m.length :=
          Nat.le_trans (List.length_pos_iff.mpr hu_ne) (hlen_mono h1)
        exact G'.step_mem_internalLanguage ih
          (hstep_complete_ne m w' (List.length_pos_iff.mp hm_pos) hs)
    by_cases hx_nil : x = []
    · subst hx_nil
      cases hder using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact G'.axiom_mem_internalLanguage (by simp [G', extraAxioms, hx])
      | @head _ w₁ hs₁ hrest =>
        obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, hnil_eq, _, hw₁_eq⟩ := hs₁
        have hx123 : x₁ = [] ∧ x₂ = [] ∧ x₃ = [] := by
          have hnil_eq' := hnil_eq.symm
          simp only [List.append_eq_nil_iff] at hnil_eq'
          exact ⟨hnil_eq'.1.1, hnil_eq'.1.2, hnil_eq'.2⟩
        obtain ⟨rfl, rfl, rfl⟩ := hx123
        simp only [List.nil_append, List.append_nil] at hw₁_eq
        have hw₁_ne : w₁ ≠ [] := by
          rw [hw₁_eq]
          rcases sp.contexts_nonempty uv huv with h | h <;> simp [h]
        have hw₁_ax : w₁ ∈ G'.internalLanguage := by
          refine G'.axiom_mem_internalLanguage ?_
          simp only [G', extraAxioms, hx, ↓reduceIte, Finset.mem_union]
          exact Or.inr (Finset.mem_biUnion.mpr
            ⟨sp, List.mem_toFinset.mpr hsp, Finset.mem_image.mpr ⟨uv, huv, hw₁_eq.symm⟩⟩)
        exact hder_ne w₁ z hw₁_ne hw₁_ax hrest
    · have hx_ax : x ∈ G'.internalLanguage := by
        refine G'.axiom_mem_internalLanguage ?_
        by_cases hnil_ax : ([] : List V) ∈ G.axioms <;> simp [G', extraAxioms, hnil_ax, hx]
      exact hder_ne x z hx_nil hx_ax hder

/-! ## 2. `cIC(FIN) \ cIC(COMB)` (`{c^n d b e^n} ∪ {f b}`) -/

/-- Five-letter alphabet `{b, c, d, e, f}` for `cIC(FIN) \ cIC(COMB)`. -/
inductive AlphaFinComb : Type
  | b | c | d | e | f
deriving DecidableEq, Repr

namespace AlphaFinComb

instance instFintype : Fintype AlphaFinComb where
  elems := {.b, .c, .d, .e, .f}
  complete x := by cases x <;> simp

end AlphaFinComb

/-- Witness showing `¬ cIC(FIN) ⊆ cIC(COMB)`. -/
theorem not_cIC_fin_subset_cIC_comb : ¬ cIC .fin ⊆ cIC .comb := by
  intro hsub
  let L : Language AlphaFinComb :=
    { w | (∃ n : ℕ, w = List.replicate n .c ++ [.d, .b] ++ List.replicate n .e) ∨ w = [.f, .b] }
  -- `L ∈ cIC .fin` via axioms `{[.d, .b], [.f, .b]}` and pair `({[.d, .b]}, {([.c], [.e])})`
  have hL_fin : (cIC .fin).mem AlphaFinComb L := by
    let dbU : List { x : AlphaFinComb // x ∈ (Finset.univ : Finset AlphaFinComb) } :=
      [⟨.d, Finset.mem_univ _⟩, ⟨.b, Finset.mem_univ _⟩]
    let G : ContextualGrammar AlphaFinComb .fin :=
      { pairs := [{ subalphabet := Finset.univ, selLang := {dbU},
                    sel_mem := Set.finite_singleton dbU,
                    contexts := {([.c], [.e])},
                    contexts_nonempty := fun _ h ↦ by
                      rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }]
        axioms := {[.d, .b], [.f, .b]} }
    refine ⟨G, le_antisymm ?_ ?_⟩
    · rintro z ⟨x, hx, hder⟩
      have hx_L : x ∈ L := by
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr rfl
      clear hx
      induction hder with
      | refl => exact hx_L
      | @tail w y _ hstep ih =>
        obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, ⟨u, hu, rfl⟩, rfl⟩ := hstep
        simp only [G, List.mem_singleton] at hsp; subst hsp
        simp only [Finset.mem_singleton] at huv; subst huv
        change u = dbU at hu; subst hu
        change (x₁ ++ [.c] ++ [.d, .b] ++ [.e] ++ x₃) ∈ L
        rcases ih with ⟨n, hw_eq⟩ | hw_fb
        · obtain ⟨hl, hr⟩ := unique_split_single
            (a := AlphaFinComb.d)
            (l₁ := x₁) (r₁ := [.b] ++ x₃) (l₂ := List.replicate n .c)
            (r₂ := [.b] ++ List.replicate n .e)
            (by simpa [dbU, List.append_assoc] using hw_eq)
            (by
              intro hm
              have hw_eq' : x₁ ++ [AlphaFinComb.d, .b] ++ x₃ =
                  List.replicate n .c ++ [.d, .b] ++ List.replicate n .e := by
                simpa [dbU] using hw_eq
              have hc : (x₁ ++ [AlphaFinComb.d, .b] ++ x₃).count AlphaFinComb.d = 1 := by
                rw [hw_eq']; simp [List.count_append, List.count_replicate]
              have := List.count_pos_iff.mpr hm
              simp only [List.count_append, List.count_cons_self] at this hc; omega)
            (by simp)
          have hx₃ : x₃ = List.replicate n .e := by simpa using hr
          subst hl hx₃
          refine Or.inl ⟨n + 1, ?_⟩
          have hc1 : List.replicate n AlphaFinComb.c ++ [.c] = List.replicate (n + 1) .c := by
            rw [List.replicate_succ']
          have he1 : [.e] ++ List.replicate n AlphaFinComb.e = List.replicate (n + 1) .e := by
            rw [List.replicate_succ]; rfl
          calc List.replicate n AlphaFinComb.c ++ [.c] ++ [.d, .b] ++ [.e] ++ List.replicate n .e
              = (List.replicate n .c ++ [.c]) ++ [.d, .b] ++ ([.e] ++ List.replicate n .e) := by
                simp [List.append_assoc]
            _ = _ := by rw [hc1, he1]
        · exfalso
          have hd_mem : AlphaFinComb.d ∈ [AlphaFinComb.f, .b] := by
            rw [← hw_fb]; simp [dbU]
          simp at hd_mem
    · rintro w (⟨n, rfl⟩ | rfl)
      · induction n with
        | zero => exact G.axiom_mem_internalLanguage (by simp [G])
        | succ n ih =>
          refine G.step_mem_internalLanguage ih
            ⟨G.pairs[0]'(by simp [G]), by simp [G], List.replicate n .c, [.d, .b],
              List.replicate n .e, ([.c], [.e]), by simp [G], by simp [List.append_assoc],
              ⟨dbU, rfl, rfl⟩, ?_⟩
          have hc1 : List.replicate n AlphaFinComb.c ++ [.c] = List.replicate (n + 1) .c := by
            rw [List.replicate_succ']
          have he1 : [.e] ++ List.replicate n AlphaFinComb.e = List.replicate (n + 1) .e := by
            rw [List.replicate_succ]; rfl
          symm
          calc List.replicate n AlphaFinComb.c ++ [.c] ++ [.d, .b] ++
                  [.e] ++ List.replicate n .e
              = (List.replicate n .c ++ [.c]) ++ [.d, .b] ++ ([.e] ++ List.replicate n .e) := by
                simp [List.append_assoc]
            _ = _ := by rw [hc1, he1]
      · exact G.axiom_mem_internalLanguage (by simp [G])
  -- Assume `L ∈ cIC .comb`:
  obtain ⟨G', hG'⟩ := hsub AlphaFinComb L hL_fin
  let K : ℕ := G'.maxAxiomLen + G'.maxContextLen + 3
  let z : List AlphaFinComb := List.replicate K .c ++ [.d, .b] ++ List.replicate K .e
  have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ Or.inl ⟨K, rfl⟩
  have hz_not_ax : z ∉ G'.axioms := fun hax ↦ by
    have := G'.length_le_maxAxiomLen hax
    simp only [z, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at this; omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
  dsimp only at hz_eq
  have huv_le : u.length + v.length ≤ G'.maxContextLen := G'.context_length_le_maxContextLen hsp huv
  have hw'_L : x₁ ++ x₂ ++ x₃ ∈ L := hG' ▸ hw'_mem
  have hw'_form : ∃ m : ℕ, x₁ ++ x₂ ++ x₃ =
      List.replicate m .c ++ [.d, .b] ++ List.replicate m .e := by
    rcases hw'_L with ⟨m, hm⟩ | hfb
    · exact ⟨m, hm⟩
    · exfalso
      have hlen := congrArg List.length hz_eq
      have hfb_len := congrArg List.length hfb
      simp only [z, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hlen hfb_len
      omega
  obtain ⟨m, hw'_eq⟩ := hw'_form
  -- Counts of `.d`, `.b`, `.f` in `w'` and `z` agree (`1, 1, 0`), and `.c = .e`, so `u, v ∈ {c,
  -- e}^*`
  -- with `u = c^p, v = e^p, p = K - m ≥ 1`, and `x₂` ends in either `.b` or `.e`!
  have hd_uv : u.count .d = 0 ∧ v.count .d = 0 ∧ u.count .b = 0 ∧ v.count .b = 0 ∧
      u.count .f = 0 ∧ v.count .f = 0 := by
    have hcd : z.count .d = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.d + u.count .d + v.count .d := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hcb : z.count .b = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.b + u.count .b + v.count .b := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hcf : z.count .f = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.f + u.count .f + v.count .f := by
      rw [hz_eq]; simp [List.count_append]; omega
    have h1 : z.count .d = 1 ∧ (x₁ ++ x₂ ++ x₃).count AlphaFinComb.d = 1 := by
      rw [hw'_eq]; simp [z, List.count_append, List.count_replicate]
    have h2 : z.count .b = 1 ∧ (x₁ ++ x₂ ++ x₃).count AlphaFinComb.b = 1 := by
      rw [hw'_eq]; simp [z, List.count_append, List.count_replicate]
    have h3 : z.count .f = 0 ∧ (x₁ ++ x₂ ++ x₃).count AlphaFinComb.f = 0 := by
      rw [hw'_eq]; simp [z, List.count_append, List.count_replicate]
    omega
  have hc_uv_pos : 1 ≤ u.count .c + v.count .c := by
    have hcc : z.count .c = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.c + u.count .c + v.count .c := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hce : z.count .e = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.e + u.count .e + v.count .e := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hzce : z.count .c = K ∧ z.count .e = K := by
      simp [z, List.count_append, List.count_replicate]
    have hw'ce : (x₁ ++ x₂ ++ x₃).count AlphaFinComb.c = m ∧
        (x₁ ++ x₂ ++ x₃).count AlphaFinComb.e = m := by
      rw [hw'_eq]; simp [List.count_append, List.count_replicate]
    have hall : ∀ l : List AlphaFinComb,
        l.length = l.count .b + l.count .c + l.count .d + l.count .e + l.count .f := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => cases x <;> (simp; omega)
    have hul := hall u; have hvl := hall v
    have hpq : 1 ≤ u.length + v.length := by
      rcases sp.contexts_nonempty (u, v) huv with h | h
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_right _ _)
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_left _ _)
    omega
  -- Notice `.c` ONLY occurs before `.d` in `z`, so `v` (Wait: could `v` have `.c`? Only if `x₂` is
  -- entirely before `.d`! Wait: let's check what the LAST letter of `x₂` can be!)
  -- Since `sp.sel_mem : IsCombinational sp.selLang`, `x₂` is nonempty (`x₂ = p_x ++ [last_x]`), and
  -- `[last_x] ∈ sp.liftLang`!!
  obtain ⟨X_set, hX_eq⟩ := sp.sel_mem
  obtain ⟨u_sel, hu_sel, hu_map⟩ := hx₂
  rw [hX_eq] at hu_sel
  obtain ⟨p_sel, last_sel, hlast_X, rfl⟩ :=
    (Language.mem_univ_mul_singletons_iff X_set u_sel).mp hu_sel
  have hsingle_lift : [last_sel.1] ∈ sp.liftLang := by
    refine ⟨[last_sel], ?_, rfl⟩
    rw [hX_eq]
    exact (Language.mem_univ_mul_singletons_iff X_set [last_sel]).mpr ⟨[], last_sel, hlast_X, rfl⟩
  -- What is `last_sel.1 : AlphaFinComb`? Since `last_sel.1 ∈ x₂` and `x₂` is a subword of
  -- `c^m ++ [.d, .b] ++ e^m`, `last_sel.1 ∈ {.c, .d, .b, .e}`!
  -- Check each of the 4 cases by a 4-line test!
  have hlast_mem : last_sel.1 ∈ x₁ ++ x₂ ++ x₃ := by
    rw [← hu_map]; simp
  rw [hw'_eq] at hlast_mem
  have hcases : last_sel.1 = .c ∨ last_sel.1 = .d ∨ last_sel.1 = .b ∨ last_sel.1 = .e := by
    rcases x : last_sel.1 <;> simp [x] at hlast_mem ⊢
  -- Wait: if `u.count .c ≥ 1` vs `v.count .c ≥ 1`: actually in `z = c^K ++ [.d, .b] ++ e^K`,
  -- ALL `.c`s are at indices `< K` and ALL `.e`s are at indices `≥ K + 2`, AND `u.count .e +
  -- v.count .e = K - m ≥ 1`!
  have he_uv_pos : 1 ≤ u.count .e + v.count .e := by
    have hcc : z.count .c = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.c + u.count .c + v.count .c := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hce : z.count .e = (x₁ ++ x₂ ++ x₃).count AlphaFinComb.e + u.count .e + v.count .e := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hzce : z.count .c = K ∧ z.count .e = K := by
      simp [z, List.count_append, List.count_replicate]
    have hw'ce : (x₁ ++ x₂ ++ x₃).count AlphaFinComb.c = m ∧
        (x₁ ++ x₂ ++ x₃).count AlphaFinComb.e = m := by
      rw [hw'_eq]; simp [List.count_append, List.count_replicate]
    omega
  -- Notice: if `[.b] ∈ sp.liftLang`, wrap `(u, v)` around `[.b]` in `[.f, .b] ∈ L` -> has `.f` AND
  -- `.c`, `∉ L`!
  -- What if `last_sel.1 = .c` or `.d`? If `last_sel.1 = .c` or `.d`, then `x₁ ++ x₂` ends at or
  -- before `.d`,
  -- so `v` starts BEFORE `.b` (`x₃` contains `.b`), which means BOTH `u` AND `v` sit BEFORE `.b` in
  -- `z`,
  -- contradicting `1 ≤ u.count .e + v.count .e` (since NO `.e` sits before `.b` in `z`!!)!
  rcases hcases with hlast_c | hlast_d | hlast_b | hlast_e
  · -- `last_sel.1 = .c`: in `c^m ++ [.d, .b] ++ e^m`, every `.c`
    -- is strictly before `.d` and `.b`, so since `x₂` ends in `.c`, `.b ∈ x₃`, hence `u` and `v`
    -- are
    -- BOTH before `.b` in `z`, where `.e` count is `0`!
    have hx₂_end : x₂ = p_sel.map Subtype.val ++ [.c] := by
      simpa [hlast_c] using hu_map.symm
    have hb_in_x₃ : AlphaFinComb.b ∈ x₃ := by
      have hb_all : AlphaFinComb.b ∈ x₁ ++ x₂ ++ x₃ := by rw [hw'_eq]; simp
      rcases List.mem_append.mp hb_all with h12 | h3
      · exfalso
        -- If `.b ∈ x₁ ++ p_sel.map val ++ [.c]`, then `[.b, .c]` is a sublist of `w' = c^m d b
        -- e^m`!
        have hsub : [AlphaFinComb.b, .c] <+ x₁ ++ x₂ ++ x₃ := by
          rw [hx₂_end] at h12 ⊢
          have hb_left : AlphaFinComb.b ∈ x₁ ++ p_sel.map Subtype.val := by
            simpa using h12
          obtain ⟨q₁, q₂, hq⟩ := List.append_of_mem hb_left
          have h1 : [AlphaFinComb.b] <+ x₁ ++ p_sel.map Subtype.val := by
            rw [hq]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons_cons AlphaFinComb.b (List.nil_sublist _))
          have h2 : [AlphaFinComb.c] <+ [.c] ++ x₃ := List.sublist_append_left _ _
          simpa [List.append_assoc] using h1.append h2
        rw [hw'_eq] at hsub
        rw [show List.replicate m AlphaFinComb.c ++ [.d, .b] ++ List.replicate m .e =
            (List.replicate m .c ++ [.d]) ++ (.b :: List.replicate m .e) from
            by simp [List.append_assoc]] at hsub
        obtain ⟨s₁, s₂, hs_eq, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsub
        rcases s₁ with _ | ⟨y, _⟩
        · simp only [List.nil_append] at hs_eq; subst hs_eq
          cases hs₂ with
          | cons _ h' => have := h'.subset (by simp : AlphaFinComb.c ∈ _); simp at this
          | cons_cons _ h' => have := h'.subset (by simp : AlphaFinComb.c ∈ _); simp at this
        · have hy : y = .b := by have := congrArg List.head? hs_eq; simpa using this.symm
          have := hs₁.subset (by simp [hy] : AlphaFinComb.b ∈ _)
          simp at this
      · exact h3
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb_in_x₃
    have hb_not : AlphaFinComb.b ∉ x₁ ++ u ++ x₂ ++ v ++ q₁ := by
      intro hm; have := List.count_pos_iff.mpr hm
      have hzb : z.count .b = 1 := by simp [z, List.count_append, List.count_replicate]
      rw [hz_eq] at hzb
      simp only [List.count_append, List.count_cons_self] at this hzb; omega
    obtain ⟨hl_z, _⟩ := unique_split_single
      (a := AlphaFinComb.b)
      (l₁ := x₁ ++ u ++ x₂ ++ v ++ q₁) (r₁ := q₂)
      (l₂ := List.replicate K .c ++ [.d]) (r₂ := List.replicate K .e)
      (by simpa [z, List.append_assoc] using hz_eq.symm) hb_not (by simp)
    have hcnt_e := congrArg (fun l : List AlphaFinComb ↦ l.count .e) hl_z
    simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      List.count_singleton] at hcnt_e
    omega
  · -- `last_sel.1 = .d`: identical! `x₂` ends in `.d`, which is strictly before `.b`, so `.b ∈ x₃`!
    have hx₂_end : x₂ = p_sel.map Subtype.val ++ [.d] := by simpa [hlast_d] using hu_map.symm
    have hb_in_x₃ : AlphaFinComb.b ∈ x₃ := by
      have hb_all : AlphaFinComb.b ∈ x₁ ++ x₂ ++ x₃ := by rw [hw'_eq]; simp
      rcases List.mem_append.mp hb_all with h12 | h3
      · exfalso
        rw [hx₂_end] at h12
        have hb_left : AlphaFinComb.b ∈ x₁ ++ p_sel.map Subtype.val := by simpa using h12
        -- Then `[.b, .d]` is a sublist of `w' = c^m d b e^m`, impossible!
        obtain ⟨q₁, q₂, hq⟩ := List.append_of_mem hb_left
        have hsub : [AlphaFinComb.b, .d] <+ x₁ ++ x₂ ++ x₃ := by
          rw [hx₂_end]
          have h1 : [AlphaFinComb.b] <+ x₁ ++ p_sel.map Subtype.val := by
            rw [hq]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons_cons AlphaFinComb.b (List.nil_sublist _))
          have h2 : [AlphaFinComb.d] <+ [.d] ++ x₃ := List.sublist_append_left _ _
          simpa [List.append_assoc] using h1.append h2
        rw [hw'_eq, show List.replicate m AlphaFinComb.c ++ [.d, .b] ++ List.replicate m .e =
            (List.replicate m .c ++ [.d]) ++ (.b :: List.replicate m .e) from
            by simp [List.append_assoc]] at hsub
        obtain ⟨s₁, s₂, hs_eq, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsub
        rcases s₁ with _ | ⟨y, _⟩
        · simp only [List.nil_append] at hs_eq; subst hs_eq
          cases hs₂ with
          | cons _ h' => have := h'.subset (by simp : AlphaFinComb.d ∈ _); simp at this
          | cons_cons _ h' => have := h'.subset (by simp : AlphaFinComb.d ∈ _); simp at this
        · have hy : y = .b := by have := congrArg List.head? hs_eq; simpa using this.symm
          have := hs₁.subset (by simp [hy] : AlphaFinComb.b ∈ _)
          simp at this
      · exact h3
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb_in_x₃
    have hb_not : AlphaFinComb.b ∉ x₁ ++ u ++ x₂ ++ v ++ q₁ := by
      intro hm; have := List.count_pos_iff.mpr hm
      have hzb : z.count .b = 1 := by simp [z, List.count_append, List.count_replicate]
      rw [hz_eq] at hzb
      simp only [List.count_append, List.count_cons_self] at this hzb; omega
    obtain ⟨hl_z, _⟩ := unique_split_single
      (a := AlphaFinComb.b)
      (l₁ := x₁ ++ u ++ x₂ ++ v ++ q₁) (r₁ := q₂)
      (l₂ := List.replicate K .c ++ [.d]) (r₂ := List.replicate K .e)
      (by simpa [z, List.append_assoc] using hz_eq.symm) hb_not (by simp)
    have hcnt_e := congrArg (fun l : List AlphaFinComb ↦ l.count .e) hl_z
    simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      List.count_singleton] at hcnt_e
    omega
  · -- `last_sel.1 = .b`: `[.b] ∈ sp.liftLang`! Wrap `(u, v)` around `[.b]` in `[.f, .b] ∈ L`!
    rw [hlast_b] at hsingle_lift
    have hfb_mem : ([.f, .b] : List AlphaFinComb) ∈ G'.internalLanguage :=
      hG'.symm ▸ Or.inr rfl
    have hbad : [.f] ++ u ++ [.b] ++ v ∈ L := by
      rw [← hG']
      simpa [List.append_assoc] using G'.step_mem_internalLanguage hfb_mem
        ⟨sp, hsp, [.f], [.b], [], (u, v), huv, rfl, hsingle_lift, rfl⟩
    rcases hbad with ⟨n, hn⟩ | hfb_eq
    · have hf_cnt := congrArg (fun l : List AlphaFinComb ↦ l.count .f) hn
      simp [List.count_append, List.count_replicate] at hf_cnt
    · have hc_cnt := congrArg (fun l : List AlphaFinComb ↦ l.count .c) hfb_eq
      simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq,
        reduceCtorEq, ↓reduceIte] at hc_cnt
      omega
  · -- `last_sel.1 = .e`: `[.e] ∈ sp.liftLang`; wrap `(u, v)` around `[.e]` in `[.c, .d, .b, .e]`:
    -- `[.c, .d, .b] ++ u ++ [.e] ++ v ∈ L`, so after `.b` there is `u ++ [.e] ++ v` (`= e^n`),
    -- forcing `u.count .c = 0`, AND before `.d` is `[.c]` (`n = 1`), whereas `e`-count is `1 + u.e
    -- + v.e ≥ 2`!
    rw [hlast_e] at hsingle_lift
    have h1_mem : ([.c, .d, .b, .e] : List AlphaFinComb) ∈ G'.internalLanguage :=
      hG'.symm ▸ Or.inl ⟨1, rfl⟩
    have hbad : [.c, .d, .b] ++ u ++ [.e] ++ v ∈ L := by
      rw [← hG']
      simpa [List.append_assoc] using G'.step_mem_internalLanguage h1_mem
        ⟨sp, hsp, [.c, .d, .b], [.e], [], (u, v), huv, rfl, hsingle_lift, rfl⟩
    rcases hbad with ⟨n, hn⟩ | hfb_eq
    · have hc_cnt := congrArg (fun l : List AlphaFinComb ↦ l.count .c) hn
      have he_cnt := congrArg (fun l : List AlphaFinComb ↦ l.count .e) hn
      simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate,
        beq_iff_eq, reduceCtorEq, ↓reduceIte] at hc_cnt he_cnt
      -- Wait: `1 + u.c + v.c = n` AND `1 + u.e + v.e = n`! Instead check `.c` after `.b`!
      obtain ⟨_, hr_b⟩ := unique_split_single
        (a := AlphaFinComb.b)
        (l₁ := [.c, .d]) (r₁ := u ++ [.e] ++ v)
        (l₂ := List.replicate n .c ++ [.d]) (r₂ := List.replicate n .e)
        (by simpa [List.append_assoc] using hn) (by decide) (by simp)
      have hc_after := congrArg (fun l : List AlphaFinComb ↦ l.count .c) hr_b
      simp only [List.count_append, List.count_singleton, List.count_replicate,
        beq_iff_eq, reduceCtorEq, ↓reduceIte] at hc_after
      omega
    · have hd_cnt := congrArg (fun l : List AlphaFinComb ↦ l.count .d) hfb_eq
      simp [List.count_append] at hd_cnt

/-! ## 3. `cIC(COMB) \ cIC(NIL)` -/

/-- Witness showing `¬ cIC(COMB) ⊆ cIC(NIL)` via `G` over `AlphaL1 = {a, b, c, d, e}` with axiom
`[a, d, b]` and combinational pairs `({a, d}^* {d}, {(e, d)})` and `({a, d, b}^* {b}, {(c, c)})`. -/
theorem not_cIC_comb_subset_cIC_nil : ¬ cIC .comb ⊆ cIC .nil := by
  classical
  intro hsub
  let U1 : Finset AlphaL1 := {.a, .d}
  let d1 : { x : AlphaL1 // x ∈ U1 } := ⟨.d, by simp [U1]⟩
  let S1 : Language { x : AlphaL1 // x ∈ U1 } :=
    ⊤ * (show Language _ from { w | ∃ x ∈ ({d1} : Set _), w = [x] })
  let U2 : Finset AlphaL1 := {.a, .d, .b}
  let b2 : { x : AlphaL1 // x ∈ U2 } := ⟨.b, by simp [U2]⟩
  let S2 : Language { x : AlphaL1 // x ∈ U2 } :=
    ⊤ * (show Language _ from { w | ∃ x ∈ ({b2} : Set _), w = [x] })
  let G : ContextualGrammar AlphaL1 .comb :=
    { pairs :=
        [ { subalphabet := U1, selLang := S1, sel_mem := ⟨{d1}, rfl⟩,
            contexts := {([.e], [.d])},
            contexts_nonempty :=
              fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) },
          { subalphabet := U2, selLang := S2, sel_mem := ⟨{b2}, rfl⟩,
            contexts := {([.c], [.c])},
            contexts_nonempty :=
              fun _ h ↦ by rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) } ]
      axioms := {[.a, .d, .b]} }
  -- Invariants (K1) & (K2) on `z ∈ G.internalLanguage`:
  have hinv : ∀ z ∈ G.internalLanguage,
      z.count .a = 1 ∧ z.count .b = 1 ∧ z.count .d = z.count .e + 1 ∧
      ∃ Lb : List AlphaL1, .b ∉ Lb ∧ z = Lb ++ [.b] ++ List.replicate (Lb.count .c) .c := by
    rintro z ⟨x, hx, hder⟩
    simp only [G, Finset.mem_singleton] at hx; subst hx
    induction hder with
    | refl =>
      exact ⟨rfl, rfl, rfl, [.a, .d], by decide, rfl⟩
    | @tail w y _ hstep ih =>
      obtain ⟨ha, hb, hde, Lb, hbLb, hw_eq⟩ := ih
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, hx₂, rfl⟩ := hstep
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl
      · simp only [Finset.mem_singleton] at huv; subst huv
        obtain ⟨u_sel, hu_sel, rfl⟩ := hx₂
        obtain ⟨p_u, d_u, hd_u, rfl⟩ :=
          (Language.mem_univ_mul_singletons_iff {d1} u_sel).mp hu_sel
        simp only [Set.mem_singleton_iff] at hd_u; subst hd_u
        -- `x₂ = p_u.map val ++ [.d]` contains no `.b`, and `.d ∉ replicate _ .c`, so `.b ∈ x₃`!
        have hb_not_x2 : AlphaL1.b ∉ (p_u ++ [d1]).map Subtype.val := by
          intro hm; obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hm
          simp [U1] at hv
        have hb_x3 : AlphaL1.b ∈ x₃ := by
          have hball : AlphaL1.b ∈ x₁ ++ (p_u ++ [d1]).map Subtype.val ++ x₃ := by
            rw [hw_eq]; simp
          rcases List.mem_append.mp hball with h12 | h3
          · exfalso
            have hb_x1 : AlphaL1.b ∈ x₁ := (List.mem_append.mp h12).resolve_right hb_not_x2
            obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb_x1
            have hnot_q1 : AlphaL1.b ∉ q₁ := by
              intro hm; have := List.count_pos_iff.mpr hm
              simp only [List.count_append, List.count_cons_self] at this hb; omega
            obtain ⟨_, hr_b⟩ := unique_split_single
              (l₁ := q₁) (r₁ := q₂ ++ (p_u ++ [d1]).map Subtype.val ++ x₃)
              (l₂ := Lb) (r₂ := List.replicate (Lb.count .c) .c)
              (by simpa [List.append_assoc] using hw_eq) hnot_q1 hbLb
            have hd_in : AlphaL1.d ∈ List.replicate (Lb.count .c) AlphaL1.c := by
              rw [← hr_b]; simp [d1]
            simp at hd_in
          · exact h3
        obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hb_x3
        have hb_not_left : AlphaL1.b ∉ x₁ ++ (p_u ++ [d1]).map Subtype.val ++ q₁ := by
          intro hm; have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_cons_self] at this hb; omega
        obtain ⟨hLb_eq, hq₂⟩ := unique_split_single
          (l₁ := x₁ ++ (p_u ++ [d1]).map Subtype.val ++ q₁) (r₁ := q₂)
          (l₂ := Lb) (r₂ := List.replicate (Lb.count .c) .c)
          (by simpa [List.append_assoc] using hw_eq) hb_not_left hbLb
        refine ⟨?_, ?_, ?_, x₁ ++ [.e] ++ (p_u ++ [d1]).map Subtype.val ++ [.d] ++ q₁, ?_, ?_⟩
        · simp only [List.count_append, List.count_singleton, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] at ha ⊢; omega
        · simp only [List.count_append, List.count_singleton, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] at hb ⊢; omega
        · simp only [List.count_append, List.count_singleton, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] at hde ⊢; omega
        · intro hm; apply hb_not_left
          simp only [List.mem_append, List.mem_singleton] at hm ⊢
          rcases hm with (((h1 | hb1) | h2) | hb2) | h3
          · exact Or.inl (Or.inl h1)
          · cases hb1
          · exact Or.inl (Or.inr h2)
          · cases hb2
          · exact Or.inr h3
        · have hc_eq :
              (x₁ ++ [AlphaL1.e] ++ (p_u ++ [d1]).map Subtype.val ++ [AlphaL1.d] ++ q₁).count
                AlphaL1.c = Lb.count .c := by
            rw [← hLb_eq]; simp [List.count_append]
          rw [hc_eq, ← hq₂]; simp [List.append_assoc]
      · simp only [Finset.mem_singleton] at huv; subst huv
        obtain ⟨u_sel, hu_sel, rfl⟩ := hx₂
        obtain ⟨p_u, b_u, hb_u, rfl⟩ :=
          (Language.mem_univ_mul_singletons_iff {b2} u_sel).mp hu_sel
        simp only [Set.mem_singleton_iff] at hb_u; subst hb_u
        have hb_not_left : AlphaL1.b ∉ x₁ ++ p_u.map Subtype.val := by
          intro hm; have := List.count_pos_iff.mpr hm
          simp only [List.map_append, List.map_singleton, List.count_append,
            List.count_singleton_self, b2] at this hb; omega
        obtain ⟨hLb_eq, rfl⟩ := unique_split_single
          (l₁ := x₁ ++ p_u.map Subtype.val) (r₁ := x₃)
          (l₂ := Lb) (r₂ := List.replicate (Lb.count .c) .c)
          (by simpa [b2, List.append_assoc] using hw_eq) hb_not_left hbLb
        refine ⟨?_, ?_, ?_, x₁ ++ [.c] ++ p_u.map Subtype.val, ?_, ?_⟩
        · simp only [List.count_append, List.count_singleton, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] at ha ⊢; omega
        · simp only [List.count_append, List.count_singleton, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] at hb ⊢; omega
        · simp only [List.count_append, List.count_singleton, beq_iff_eq,
            reduceCtorEq, ↓reduceIte] at hde ⊢; omega
        · intro hm; apply hb_not_left
          simp only [List.mem_append, List.mem_singleton] at hm ⊢
          rcases hm with (h1 | hc1) | h2
          · exact Or.inl h1
          · cases hc1
          · exact Or.inr h2
        · have hc_eq : (x₁ ++ [AlphaL1.c] ++ p_u.map Subtype.val).count AlphaL1.c =
              Lb.count .c + 1 := by
            rw [← hLb_eq]; simp [List.count_append]; omega
          rw [hc_eq, List.replicate_succ]
          simp [b2, List.append_assoc]
  -- Forward generation of `e^k c^m a d^{k+1} b c^m ∈ G.internalLanguage` for all `k, m : ℕ`:
  have hgen_km : ∀ k m : ℕ,
      List.replicate k .e ++ List.replicate m .c ++ [.a] ++ List.replicate (k + 1) .d ++
        [.b] ++ List.replicate m .c ∈ G.internalLanguage := by
    intro k
    have hm0 : List.replicate k .e ++ [.a] ++ List.replicate (k + 1) .d ++ [.b] ∈
        G.internalLanguage := by
      induction k with
      | zero => exact G.axiom_mem_internalLanguage (by simp [G])
      | succ k ih =>
        refine G.step_mem_internalLanguage ih
          ⟨G.pairs[0]'(by simp [G]), by simp [G], List.replicate k .e,
            [.a] ++ List.replicate (k + 1) .d, [.b], ([.e], [.d]), by simp [G],
            by simp [List.append_assoc], ?_, ?_⟩
        · let u_ad : List { x : AlphaL1 // x ∈ U1 } := ⟨.a, by simp [U1]⟩ :: List.replicate k d1
          refine ⟨u_ad ++ [d1],
            (Language.mem_univ_mul_singletons_iff {d1} _).mpr ⟨u_ad, d1, rfl, rfl⟩, ?_⟩
          simp [u_ad, d1, List.map_replicate, List.replicate_succ']
        · have he1 : List.replicate k AlphaL1.e ++ [.e] = List.replicate (k + 1) .e :=
            List.replicate_succ'.symm
          have hd1' : List.replicate (k + 1) AlphaL1.d ++ [.d] =
              List.replicate (k + 1 + 1) .d :=
            List.replicate_succ'.symm
          symm
          calc List.replicate k AlphaL1.e ++ [.e] ++ ([.a] ++ List.replicate (k + 1) .d) ++
                  [.d] ++ [.b]
              = (List.replicate k .e ++ [.e]) ++ [.a] ++ (List.replicate (k + 1) .d ++ [.d]) ++
                  [.b] := by simp [List.append_assoc]
            _ = _ := by rw [he1, hd1']
    intro m
    induction m with
    | zero => simpa using hm0
    | succ m ihm =>
      refine G.step_mem_internalLanguage ihm
        ⟨G.pairs[1]'(by simp [G]), by simp [G], List.replicate k .e ++ List.replicate m .c,
          [.a] ++ List.replicate (k + 1) .d ++ [.b], List.replicate m .c,
          ([.c], [.c]), by simp [G], by simp [List.append_assoc], ?_, ?_⟩
      · let u_adb : List { x : AlphaL1 // x ∈ U2 } :=
          ⟨.a, by simp [U2]⟩ :: List.replicate (k + 1) ⟨.d, by simp [U2]⟩
        refine ⟨u_adb ++ [b2],
          (Language.mem_univ_mul_singletons_iff {b2} _).mpr ⟨u_adb, b2, rfl, rfl⟩, ?_⟩
        simp [u_adb, b2, List.map_replicate]
      · have hc1 : List.replicate m AlphaL1.c ++ [.c] = List.replicate (m + 1) .c := by
          rw [List.replicate_succ']
        have hc2 : [.c] ++ List.replicate m AlphaL1.c = List.replicate (m + 1) .c := by
          rw [List.replicate_succ]; rfl
        symm
        calc (List.replicate k AlphaL1.e ++ List.replicate m .c) ++ [.c] ++
                ([.a] ++ List.replicate (k + 1) .d ++ [.b]) ++ [.c] ++ List.replicate m .c
            = List.replicate k .e ++ (List.replicate m .c ++ [.c]) ++ [.a] ++
                List.replicate (k + 1) .d ++ [.b] ++ ([.c] ++ List.replicate m .c) := by
              simp [List.append_assoc]
          _ = _ := by rw [hc1, hc2]
  -- Now assume `G.internalLanguage ∈ cIC .nil`:
  obtain ⟨G', hG'⟩ := hsub AlphaL1 G.internalLanguage ⟨G, rfl⟩
  let M : ℕ := max G'.maxAxiomLen G'.maxContextLen
  -- Compute uniform finiteness / cofiniteness length threshold `B_nil` across `G'.pairs`:
  let pairBound (sp : SelectionPair AlphaL1 .nil) : ℕ :=
    if hfin : (sp.selLang : Set _).Finite then
      hfin.toFinset.sup List.length + 1
    else
      have hcof : (sp.selLangᶜ : Set _).Finite := sp.sel_mem.resolve_left hfin
      hcof.toFinset.sup List.length + 1
  let B_nil : ℕ := (G'.pairs.map pairBound).foldr max 1
  have hfold_mem : ∀ (ns : List ℕ) (x : ℕ), x ∈ ns → x ≤ ns.foldr max 1 := by
    intro ns x hx; induction ns with
    | nil => cases hx
    | cons _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact (ih hx').trans (le_max_right _ _)
  have hB_ge : ∀ sp ∈ G'.pairs, pairBound sp ≤ B_nil := fun sp hsp ↦
    hfold_mem _ _ (List.mem_map.mpr ⟨sp, hsp, rfl⟩)
  have hsp_cof_of_long : ∀ sp ∈ G'.pairs, ∀ w ∈ sp.liftLang, B_nil ≤ w.length →
      ∀ ch ∈ w, List.replicate B_nil ch ∈ sp.liftLang := by
    rintro sp hsp w ⟨u, hu, rfl⟩ hlen ch hc
    have hpb_le := hB_ge sp hsp
    by_cases hfin : (sp.selLang : Set _).Finite
    · exfalso
      have hlt : u.length < pairBound sp := by
        simp only [pairBound, hfin, ↓reduceDIte]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu))
      simp only [List.length_map] at hlen; omega
    · have hc_sub : ch ∈ sp.subalphabet := by
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hc; exact hx
      let u_rep := List.replicate B_nil (⟨ch, hc_sub⟩ : { x : AlphaL1 // x ∈ sp.subalphabet })
      refine ⟨u_rep, ?_, by simp [u_rep, List.map_replicate]⟩
      by_contra hnot_mem
      have hcof : (sp.selLangᶜ : Set _).Finite := sp.sel_mem.resolve_left hfin
      have hlt : u_rep.length < pairBound sp := by
        simp only [pairBound, hfin, ↓reduceDIte]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hcof.mem_toFinset.mpr hnot_mem))
      simp only [u_rep, List.length_replicate] at hlt; omega
  let K : ℕ := B_nil + 2 * M + 3
  let z := List.replicate K AlphaL1.e ++ List.replicate K .c ++ [.a] ++ List.replicate (K + 1) .d ++
    [.b] ++ List.replicate K .c
  have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ hgen_km K K
  have hz_not_ax : z ∉ G'.axioms := fun hax ↦ by
    have := G'.length_le_maxAxiomLen hax
    have hMa : G'.maxAxiomLen ≤ M := le_max_left _ _
    simp only [z, List.length_append, List.length_replicate, List.length_singleton] at this
    omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
  dsimp only at hz_eq
  have huv_le : u.length + v.length ≤ M :=
    (G'.context_length_le_maxContextLen hsp huv).trans (le_max_right _ _)
  have huv_pos : 1 ≤ u.length + v.length := by
    rcases sp.contexts_nonempty (u, v) huv with h | h
    · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_right _ _)
    · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_left _ _)
  obtain ⟨hw'a, hw'b, hw'de, Lb', hbLb', hw'_split⟩ := hinv _ (hG' ▸ hw'_mem)
  have hu_ab : u.count .a = 0 ∧ v.count .a = 0 ∧ u.count .b = 0 ∧ v.count .b = 0 := by
    have hsa : z.count .a = (x₁ ++ x₂ ++ x₃).count AlphaL1.a + u.count .a + v.count .a := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hsb : z.count .b = (x₁ ++ x₂ ++ x₃).count AlphaL1.b + u.count .b + v.count .b := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hza : z.count .a = 1 := by simp [z, List.count_append, List.count_replicate]
    have hzb : z.count .b = 1 := by simp [z, List.count_append, List.count_replicate]
    omega
  have hde_bal : u.count .d + v.count .d = u.count .e + v.count .e := by
    have hsd : z.count .d = (x₁ ++ x₂ ++ x₃).count AlphaL1.d + u.count .d + v.count .d := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hse : z.count .e = (x₁ ++ x₂ ++ x₃).count AlphaL1.e + u.count .e + v.count .e := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hzd : z.count .d = K + 1 := by simp [z, List.count_append, List.count_replicate]
    have hze : z.count .e = K := by simp [z, List.count_append, List.count_replicate]
    omega
  by_cases hde_pos : 1 ≤ u.count .d + v.count .d
  · -- Case 1: `u ++ v` contains `.d` AND `.e`!
    have hx₁_lt : x₁.length < K := by
      by_contra hge
      have hdrop := congrArg (List.drop K) hz_eq
      have hlhs : z.drop K = List.replicate K .c ++ [.a] ++ List.replicate (K + 1) .d ++
          [.b] ++ List.replicate K .c := by
        simp only [z, List.append_assoc]; rw [List.drop_left' (by simp)]
      have he_rhs : 1 ≤ (z.drop K).count AlphaL1.e := by
        rw [hdrop, List.append_assoc, List.append_assoc, List.append_assoc,
          List.drop_append_of_le_length (by omega)]
        simp only [List.count_append]; omega
      rw [hlhs] at he_rhs; simp [List.count_replicate, beq_iff_eq] at he_rhs
    have hpref_gt : 2 * K + 1 < (x₁ ++ u ++ x₂ ++ v).length := by
      by_contra hle
      have htake := congrArg (List.take (2 * K + 1)) hz_eq
      have hlhs : z.take (2 * K + 1) = List.replicate K .e ++ List.replicate K .c ++ [.a] := by
        rw [show z = (List.replicate K .e ++ List.replicate K .c ++ [.a]) ++
              (List.replicate (K + 1) .d ++ [.b] ++ List.replicate K .c) from
              by simp [z, List.append_assoc],
          List.take_left' (by simp; omega)]
      have hd_rhs : 1 ≤ (z.take (2 * K + 1)).count AlphaL1.d := by
        rw [htake, List.take_append, List.take_of_length_le (by omega)]
        simp only [List.count_append]; omega
      rw [hlhs] at hd_rhs; simp [List.count_replicate, beq_iff_eq] at hd_rhs
    have hx₂_long : B_nil ≤ x₂.length := by
      simp only [List.length_append] at hpref_gt; omega
    -- Check `z[K + M]? = some .c` lies inside `x₂`!
    have hc_in_x₂ : AlphaL1.c ∈ x₂ := by
      have hget := congrArg (fun l : List AlphaL1 ↦ l[K + M]?) hz_eq
      have hM_lt_K : M < K := by dsimp only [K]; omega
      have hlhs : z[K + M]? = some .c := by
        have hz_sp : z = List.replicate K .e ++
            (List.replicate K .c ++ ([.a] ++ List.replicate (K + 1) .d ++ [.b] ++
              List.replicate K .c)) := by simp [z, List.append_assoc]
        rw [hz_sp, List.getElem?_append_right (by simp),
          List.getElem?_append_left (by simp; omega)]
        simp [hM_lt_K]
      have hrhs_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K + M]? ∈ x₂.map some := by
        have hrw_app : x₁ ++ u ++ x₂ ++ v ++ x₃ = (x₁ ++ u) ++ (x₂ ++ (v ++ x₃)) := by
          simp [List.append_assoc]
        have hge1 : (x₁ ++ u).length ≤ K + M := by
          simp only [List.length_append]; omega
        have hlt2 : (K + M) - (x₁ ++ u).length < x₂.length := by
          simp only [List.length_append] at hpref_gt ⊢
          dsimp only [K] at hpref_gt ⊢
          omega
        rw [hrw_app, List.getElem?_append_right hge1,
          List.getElem?_append_left hlt2, List.getElem?_eq_getElem hlt2]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt2, rfl⟩
      rw [← hget, hlhs] at hrhs_mem
      simpa using hrhs_mem
    have hc_lift : List.replicate B_nil .c ∈ sp.liftLang :=
      hsp_cof_of_long sp hsp x₂ hx₂ hx₂_long .c hc_in_x₂
    -- Wrap `(u, v)` around `replicate B_nil .c` AFTER `.b` in `w_host = c^{B_nil} a d b c^{B_nil}`!
    have hhost := hgen_km 0 B_nil
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at hhost
    have hbad_G : List.replicate B_nil .c ++ [.a, .d, .b] ++
        (u ++ List.replicate B_nil .c ++ v) ∈ G.internalLanguage := by
      rw [← hG']
      refine G'.step_mem_internalLanguage (hG'.symm ▸ hhost)
        ⟨sp, hsp, List.replicate B_nil .c ++ [.a, .d, .b], List.replicate B_nil .c, [],
          (u, v), huv, by simp [List.append_assoc], hc_lift, by simp [List.append_assoc]⟩
    obtain ⟨_, _, _, Lb_bad, hb_bad, hbad_eq⟩ := hinv _ hbad_G
    obtain ⟨_, hr_bad⟩ := unique_split_single
      (a := AlphaL1.b)
      (l₁ := List.replicate B_nil .c ++ [.a, .d])
      (r₁ := u ++ List.replicate B_nil .c ++ v)
      (l₂ := Lb_bad) (r₂ := List.replicate (Lb_bad.count .c) .c)
      (by simpa [List.append_assoc] using hbad_eq) (by simp) hb_bad
    have hd_bad := congrArg (fun l : List AlphaL1 ↦ l.count .d) hr_bad
    simp only [List.count_append, List.count_replicate, beq_iff_eq,
      reduceCtorEq, ↓reduceIte] at hd_bad
    omega
  · -- Case 2: `u, v` contain NO `.d`, `.e`, `.a`, `.b`, so `u = c^p` and `v = c^q` (`p = q ≥ 1`)!
    have hde0 : u.count .d = 0 ∧ v.count .d = 0 ∧ u.count .e = 0 ∧ v.count .e = 0 := by omega
    have hu_rep : u = List.replicate u.length .c :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by
        cases x <;> first | rfl | exact absurd (List.count_pos_iff.mpr hx) (by omega)⟩
    have hv_rep : v = List.replicate v.length .c :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by
        cases x <;> first | rfl | exact absurd (List.count_pos_iff.mpr hx) (by omega)⟩
    have huc : u.count AlphaL1.c = u.length := by
      conv_lhs => rw [hu_rep]
      simp
    have hvc : v.count AlphaL1.c = v.length := by
      conv_lhs => rw [hv_rep]
      simp
    -- Locate `.b` in `x₁ ++ x₂ ++ x₃`: by (K2), `Lb'.count .c = Rb'.count .c`, while `z` has `K`
    -- `.c`s before `.b` and `K` `.c`s after `.b`! So `.b ∈ x₂` and `u.length = v.length ≥ 1`!
    have hb_in_x₂ : AlphaL1.b ∈ x₂ := by
      have hball : AlphaL1.b ∈ x₁ ++ x₂ ++ x₃ := List.count_pos_iff.mp (by omega)
      rcases List.mem_append.mp hball with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exfalso
          obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem h1
          have hnq1 : AlphaL1.b ∉ q₁ := by
            intro hm; have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hw'b; omega
          obtain ⟨hl1, hr1⟩ := unique_split_single
            (l₁ := q₁) (r₁ := q₂ ++ x₂ ++ x₃)
            (l₂ := Lb') (r₂ := List.replicate (Lb'.count .c) .c)
            (by simpa [List.append_assoc] using hw'_split) hnq1 hbLb'
          obtain ⟨hl2, hr2⟩ := unique_split_single
            (l₁ := q₁) (r₁ := q₂ ++ u ++ x₂ ++ v ++ x₃)
            (l₂ := List.replicate K .e ++ List.replicate K .c ++ [.a] ++ List.replicate (K + 1) .d)
            (r₂ := List.replicate K .c)
            (by simpa [z, List.append_assoc] using hz_eq.symm) hnq1 (by simp)
          have hc1 := congrArg (fun l : List AlphaL1 ↦ l.count .c) (hl1.symm.trans hl2)
          have hc2 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hr1
          have hc3 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hr2
          simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
            List.count_singleton, huc, hvc] at hc1 hc2 hc3
          omega
        · exact h2
      · exfalso
        obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem h3
        have hnleft : AlphaL1.b ∉ x₁ ++ x₂ ++ q₁ := by
          intro hm; have := List.count_pos_iff.mpr hm
          simp only [List.count_append, List.count_cons_self] at this hw'b; omega
        have hnuvleft : AlphaL1.b ∉ x₁ ++ u ++ x₂ ++ v ++ q₁ := by
          intro hm; have := List.count_pos_iff.mpr hm
          have h0 : (x₁ ++ x₂ ++ q₁).count AlphaL1.b = 0 := List.count_eq_zero.mpr hnleft
          simp only [List.count_append] at this h0; omega
        obtain ⟨hl1, hr1⟩ := unique_split_single
          (l₁ := x₁ ++ x₂ ++ q₁) (r₁ := q₂)
          (l₂ := Lb') (r₂ := List.replicate (Lb'.count .c) .c)
          (by simpa [List.append_assoc] using hw'_split) hnleft hbLb'
        obtain ⟨hl2, hr2⟩ := unique_split_single
          (l₁ := x₁ ++ u ++ x₂ ++ v ++ q₁) (r₁ := q₂)
          (l₂ := List.replicate K .e ++ List.replicate K .c ++ [.a] ++ List.replicate (K + 1) .d)
          (r₂ := List.replicate K .c)
          (by simpa [z, List.append_assoc] using hz_eq.symm) hnuvleft (by simp)
        have hc1 := congrArg (fun l : List AlphaL1 ↦ l.count .c) (hr1.symm.trans hr2)
        have hc2 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hl1
        have hc3 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hl2
        simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
          List.count_singleton, huc, hvc] at hc1 hc2 hc3
        omega
    -- Moreover `u = c^p` (`p ≥ 1`) sits BEFORE `.a` (inside `e^K ++ c^K`) because no `.c` sits
    -- between `.a` and `.b` in `z`! Hence ALL `K + 1` `.d`s sit inside `x₂`!
    obtain ⟨p₂, q₂, rfl⟩ := List.append_of_mem hb_in_x₂
    have hnleft : AlphaL1.b ∉ x₁ ++ p₂ := by
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons_self] at this hw'b; omega
    have hnuleft : AlphaL1.b ∉ x₁ ++ u ++ p₂ := by
      intro hm; have := List.count_pos_iff.mpr hm
      have h0 : (x₁ ++ p₂).count AlphaL1.b = 0 := List.count_eq_zero.mpr hnleft
      simp only [List.count_append] at this h0; omega
    obtain ⟨hl2, _⟩ := unique_split_single
      (l₁ := x₁ ++ u ++ p₂) (r₁ := q₂ ++ v ++ x₃)
      (l₂ := List.replicate K .e ++ List.replicate K .c ++ [.a] ++ List.replicate (K + 1) .d)
      (r₂ := List.replicate K .c)
      (by simpa [z, List.append_assoc] using hz_eq.symm) hnuleft (by simp)
    -- Check `u.length ≥ 1`:
    obtain ⟨hl1, hr1⟩ := unique_split_single
      (l₁ := x₁ ++ p₂) (r₁ := q₂ ++ x₃)
      (l₂ := Lb') (r₂ := List.replicate (Lb'.count .c) .c)
      (by simpa [List.append_assoc] using hw'_split) hnleft hbLb'
    obtain ⟨_, hr2⟩ := unique_split_single
      (l₁ := x₁ ++ u ++ p₂) (r₁ := q₂ ++ v ++ x₃)
      (l₂ := List.replicate K .e ++ List.replicate K .c ++ [.a] ++ List.replicate (K + 1) .d)
      (r₂ := List.replicate K .c)
      (by simpa [z, List.append_assoc] using hz_eq.symm) hnuleft (by simp)
    have hpu_pos : 1 ≤ u.length := by
      have hc1 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hl1
      have hc2 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hr1
      have hc3 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hl2
      have hc4 := congrArg (fun l : List AlphaL1 ↦ l.count .c) hr2
      simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        List.count_singleton, huc, hvc] at hc1 hc2 hc3 hc4
      omega
    -- Since `u = c^(u.length)` with `u.length ≥ 1`, `x₁ ++ u` cannot cross index `2 * K` (where
    -- `.a`
    -- is followed only by `.d`s): `(x₁ ++ u).length ≤ 2 * K`, while `(x₁ ++ u ++ p₂).length = 3 * K
    -- + 2`,
    -- so `p₂.length ≥ K + 2 ≥ B_nil` AND `.d ∈ p₂`!
    have hx₁u_le : (x₁ ++ u).length ≤ 2 * K := by
      by_contra hgt
      -- Then the last element of `u` (at index `(x₁ ++ u).length - 1 ≥ 2 * K`), which is `.c`,
      -- sits inside `[.a] ++ replicate (K + 1) .d`!
      have hdrop := congrArg (List.drop (2 * K)) hl2
      have hrhs_d : (List.replicate K AlphaL1.e ++ List.replicate K AlphaL1.c ++ [AlphaL1.a] ++
          List.replicate (K + 1) AlphaL1.d).drop (2 * K) =
          [AlphaL1.a] ++ List.replicate (K + 1) AlphaL1.d := by
        have hsp_d : List.replicate K AlphaL1.e ++ List.replicate K AlphaL1.c ++ [AlphaL1.a] ++
            List.replicate (K + 1) AlphaL1.d =
            (List.replicate K AlphaL1.e ++ List.replicate K AlphaL1.c) ++
              ([AlphaL1.a] ++ List.replicate (K + 1) AlphaL1.d) := by simp [List.append_assoc]
        rw [hsp_d, List.drop_left' (by simp; omega)]
      obtain ⟨r_u, hr_u⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u.length ≠ 0)
      have hc_in_drop : AlphaL1.c ∈ (x₁ ++ u ++ p₂).drop (2 * K) := by
        have hlast_u : u = List.replicate r_u .c ++ [.c] :=
          hu_rep.trans (hr_u ▸ List.replicate_succ')
        rw [hlast_u, show x₁ ++ (List.replicate r_u .c ++ [.c]) ++ p₂ =
            (x₁ ++ List.replicate r_u .c) ++ (.c :: p₂) from by simp [List.append_assoc],
          List.drop_append_of_le_length (by
            simp only [List.length_append] at hgt ⊢
            rw [hr_u] at hgt; simp; omega)]
        exact List.mem_append_right _ List.mem_cons_self
      rw [hdrop, hrhs_d] at hc_in_drop
      simp at hc_in_drop
    have hp₂_len : K + 2 ≤ p₂.length := by
      have htot := congrArg List.length hl2
      simp only [List.length_append, List.length_replicate, List.length_singleton] at htot hx₁u_le
      omega
    have hd_in_p₂ : AlphaL1.d ∈ p₂ := by
      have hd_cnt := congrArg (fun l : List AlphaL1 ↦ l.count .d) hl2
      have hx₁u_no_d : (x₁ ++ u).count AlphaL1.d = 0 := by
        have h1 : x₁ ++ u = (x₁ ++ u ++ p₂).take (x₁ ++ u).length := by
          rw [List.take_left]
        rw [h1, hl2]
        have hrw : List.replicate K AlphaL1.e ++ List.replicate K .c ++ [.a] ++
            List.replicate (K + 1) .d =
            (List.replicate K .e ++ List.replicate K .c) ++
              ([.a] ++ List.replicate (K + 1) .d) := by simp [List.append_assoc]
        rw [hrw, List.take_append_of_le_length (by
          simp only [List.length_append, List.length_replicate] at hx₁u_le ⊢; omega)]
        rw [List.count_eq_zero]
        intro hm
        have := List.mem_of_mem_take hm
        simp at this
      simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        List.count_singleton] at hd_cnt hx₁u_no_d
      exact List.count_pos_iff.mp (by omega)
    have hd_lift : List.replicate B_nil .d ∈ sp.liftLang :=
      hsp_cof_of_long sp hsp (p₂ ++ .b :: q₂) hx₂
        (by simp; omega) .d (List.mem_append_left _ hd_in_p₂)
    -- Wrap `(u, v) = (c^p, c^q)` (`p ≥ 1`) around `replicate B_nil .d` BEFORE `.b` in
    -- `e^{B_nil} a d^{B_nil + 1} b ∈ G.internalLanguage`!
    have hhost := hgen_km B_nil 0
    simp only [List.replicate_zero, List.append_nil] at hhost
    have hbad_G : List.replicate B_nil .e ++ [.a] ++ u ++ List.replicate B_nil .d ++ v ++
        [.d, .b] ∈ G.internalLanguage := by
      rw [← hG']
      refine G'.step_mem_internalLanguage (hG'.symm ▸ hhost)
        ⟨sp, hsp, List.replicate B_nil .e ++ [.a], List.replicate B_nil .d, [.d, .b],
          (u, v), huv, ?_, hd_lift, by simp [List.append_assoc]⟩
      rw [List.replicate_succ']
      simp [List.append_assoc]
    obtain ⟨_, _, _, Lb_bad, hb_bad, hbad_eq⟩ := hinv _ hbad_G
    obtain ⟨hl_bad, hr_bad⟩ := unique_split_single
      (a := AlphaL1.b)
      (l₁ := List.replicate B_nil .e ++ [.a] ++ u ++ List.replicate B_nil .d ++ v ++ [.d])
      (r₁ := [])
      (l₂ := Lb_bad) (r₂ := List.replicate (Lb_bad.count .c) .c)
      (by simpa [List.append_assoc] using hbad_eq)
      (by simp [List.count_eq_zero.mp hu_ab.2.2.1, List.count_eq_zero.mp hu_ab.2.2.2])
      hb_bad
    have hc_bad := congrArg (fun l : List AlphaL1 ↦ l.count .c) hl_bad
    have hr_len := congrArg List.length hr_bad
    rw [hu_rep] at hc_bad
    simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      List.count_singleton, List.length_nil, List.length_replicate] at hc_bad hr_len
    omega

/-! ## 4. `cIC(SUF) \ cIC(MON)` (`S = {[], [a]}`, `C = {([c], [d])}`, axiom `[a, a]`) -/

/-- Witness showing `¬ cIC(SUF) ⊆ cIC(MON)`. -/
theorem not_cIC_suf_subset_cIC_mon : ¬ cIC .suf ⊆ cIC .mon := by
  intro hsub
  -- Use `AlphaL2 = {a, b, c}` where `.b` plays the role of `d`!
  let aU : { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) } := ⟨.a, Finset.mem_univ _⟩
  let S_suf : Language { x : AlphaL2 // x ∈ (Finset.univ : Finset AlphaL2) } :=
    ({[], [aU]} : Set _)
  have hS_fin : (S_suf : Set _).Finite := (Set.finite_singleton [aU]).insert []
  have hS_suf : Language.IsSuffixClosed S_suf := by
    intro x y hxy
    rcases hxy with h0 | h1
    · obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp h0; exact Or.inl rfl
    · rcases x with _ | ⟨_, _ | _⟩
      · exact Or.inr (by simpa using h1)
      · cases h1; exact Or.inl rfl
      · cases h1
  let G : ContextualGrammar AlphaL2 .suf :=
    { pairs := [{ subalphabet := Finset.univ, selLang := S_suf,
                  sel_mem := ⟨(Language.HasRightLinearVarBound.of_finite hS_fin).isRegular,
                    hS_suf⟩,
                  contexts := {([.c], [.b])},
                  contexts_nonempty := fun _ h ↦ by
                    rw [Finset.mem_singleton] at h; subst h; exact Or.inl (by decide) }]
      axioms := {[.a, .a]} }
  -- Invariant on `z ∈ G.internalLanguage`: `z = L₁ ++ [.a] ++ M₁₂ ++ [.a] ++ R₂` with
  -- `.a ∉ L₁, M₁₂, R₂`, `z.count .c = z.count .b`, and `L₁.count .c ≤ L₁.count .b + M₁₂.count .b`!
  have hinv : ∀ z ∈ G.internalLanguage,
      z.count .c = z.count .b ∧
      ∃ L₁ M₁₂ R₂ : List AlphaL2,
        z = L₁ ++ [.a] ++ M₁₂ ++ [.a] ++ R₂ ∧
        .a ∉ L₁ ∧ .a ∉ M₁₂ ∧ .a ∉ R₂ ∧
        L₁.count .c ≤ L₁.count .b + M₁₂.count .b := by
    rintro z ⟨x, hx, hder⟩
    simp only [G, Finset.mem_singleton] at hx; subst hx
    induction hder with
    | refl => exact ⟨rfl, [], [], [], rfl, by simp, by simp, by simp, le_rfl⟩
    | @tail w y _ hstep ih =>
      obtain ⟨hcb, L₁, M₁₂, R₂, hw_eq, haL, haM, haR, hineq⟩ := ih
      obtain ⟨sp, hsp, x₁, x₂, x₃, uv, huv, rfl, ⟨u, hu, rfl⟩, rfl⟩ := hstep
      simp only [G, List.mem_singleton] at hsp; subst hsp
      simp only [Finset.mem_singleton] at huv; subst huv
      refine ⟨by
        simp only [List.count_append, List.count_singleton, beq_iff_eq, reduceCtorEq,
          ↓reduceIte] at hcb ⊢; omega, ?_⟩
      rcases hu with rfl | rfl
      · -- `x₂ = []`: inserting `[.c, .b]` at position `x₁` inside `L₁ ++ [.a] ++ M₁₂ ++ [.a] ++ R₂`
        simp only [List.map_nil, List.append_nil] at hw_eq ⊢
        by_cases hx₁_a : AlphaL2.a ∈ x₁
        · -- First `.a` is in `x₁`, so `[.c, .b]` lands AFTER first `.a` (`L₁` is unchanged!)
          obtain ⟨p₁, q₁, hx₁_eq⟩ := List.append_of_mem hx₁_a
          have hL₁_lt : L₁.length < x₁.length := by
            by_contra hge
            have htake := congrArg (List.take L₁.length) hw_eq
            rw [List.take_append, List.take_of_length_le (by omega),
              List.append_assoc L₁, List.append_assoc L₁, List.append_assoc L₁,
              List.take_left] at htake
            have ha_in_L₁ : AlphaL2.a ∈ L₁ := by
              rw [← htake, hx₁_eq]
              simp
            exact haL ha_in_L₁
          have hx₁_split : x₁ = L₁ ++ [.a] ++ (x₁.drop (L₁.length + 1)) := by
            have ht := congrArg (List.take (L₁.length + 1)) hw_eq
            rw [List.take_append_of_le_length (by omega),
              show L₁ ++ [.a] ++ M₁₂ ++ [.a] ++ R₂ = (L₁ ++ [.a]) ++ (M₁₂ ++ [.a] ++ R₂)
                from by simp [List.append_assoc],
              List.take_left' (by simp)] at ht
            conv_lhs => rw [← List.take_append_drop (L₁.length + 1) x₁, ht]
          let rem₁ := x₁.drop (L₁.length + 1)
          have hrem_eq : rem₁ ++ x₃ = M₁₂ ++ [.a] ++ R₂ := by
            have h' := hw_eq
            rw [hx₁_split] at h'
            simpa [rem₁, List.append_assoc] using h'
          -- Now split `rem₁ ++ x₃ = M₁₂ ++ [.a] ++ R₂` at the second `.a`!
          by_cases hM_lt : M₁₂.length < rem₁.length
          · have hrem_sp : rem₁ = M₁₂ ++ [.a] ++ rem₁.drop (M₁₂.length + 1) := by
              have ht := congrArg (List.take (M₁₂.length + 1)) hrem_eq
              rw [List.take_append_of_le_length (by omega),
                List.take_left' (by simp)] at ht
              conv_lhs => rw [← List.take_append_drop (M₁₂.length + 1) rem₁, ht]
            let rem₂ := rem₁.drop (M₁₂.length + 1)
            have hR₂_eq : rem₂ ++ x₃ = R₂ := by
              have h' := hrem_eq
              rw [hrem_sp] at h'
              simpa [rem₂, List.append_assoc] using h'
            refine ⟨L₁, M₁₂, rem₂ ++ [.c, .b] ++ x₃, ?_, haL, haM, ?_, hineq⟩
            · dsimp only [rem₁] at hrem_sp
              rw [hx₁_split, hrem_sp]
              simp [rem₂, rem₁, List.append_assoc]
            · intro hm; apply haR; rw [← hR₂_eq]
              simp only [List.mem_append, List.mem_cons] at hm ⊢
              rcases hm with (h1 | (hc | hb | hf)) | h2
              · exact Or.inl h1
              · cases hc
              · cases hb
              · cases hf
              · exact Or.inr h2
          · have hx₃_sp : M₁₂ = rem₁ ++ x₃.take (M₁₂.length - rem₁.length) ∧
                x₃ = x₃.take (M₁₂.length - rem₁.length) ++ [.a] ++ R₂ := by
              have ht := congrArg (List.take M₁₂.length) hrem_eq
              rw [List.take_append, List.take_of_length_le (by omega),
                List.append_assoc, List.take_left] at ht
              refine ⟨ht.symm, ?_⟩
              have hd := congrArg (List.drop M₁₂.length) hrem_eq
              rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
                List.append_assoc, List.drop_left] at hd
              conv_lhs => rw [← List.take_append_drop (M₁₂.length - rem₁.length) x₃, hd]
              simp [List.append_assoc]
            refine ⟨L₁, rem₁ ++ [.c, .b] ++ x₃.take (M₁₂.length - rem₁.length), R₂,
              ?_, haL, ?_, haR, ?_⟩
            · rw [hx₁_split]; conv_lhs => rw [hx₃_sp.2]
              simp [rem₁, List.append_assoc]
            · intro hm; apply haM; rw [hx₃_sp.1]
              simp only [List.mem_append, List.mem_cons] at hm ⊢
              rcases hm with (h1 | (hc | hb | hf)) | h2
              · exact Or.inl h1
              · cases hc
              · cases hb
              · cases hf
              · exact Or.inr h2
            · have hcb_M :
                  (rem₁ ++ [AlphaL2.c, .b] ++ x₃.take (M₁₂.length - rem₁.length)).count
                    AlphaL2.b = M₁₂.count .b + 1 := by
                conv_rhs => rw [hx₃_sp.1]
                simp [List.count_append]; omega
              omega
        · -- `.a ∉ x₁`, so `x₁` is a prefix of `L₁`!
          have hx₁_le : x₁.length ≤ L₁.length := by
            by_contra hgt
            have ht := congrArg (List.take (L₁.length + 1)) hw_eq
            rw [List.take_append_of_le_length (by omega),
              show L₁ ++ [.a] ++ M₁₂ ++ [.a] ++ R₂ = (L₁ ++ [.a]) ++ (M₁₂ ++ [.a] ++ R₂)
                from by simp [List.append_assoc],
              List.take_left' (by simp)] at ht
            have ha_mem_take : AlphaL2.a ∈ x₁.take (L₁.length + 1) := by
              rw [ht]; simp
            exact hx₁_a (List.mem_of_mem_take ha_mem_take)
          have hL₁_sp : L₁ = x₁ ++ x₃.take (L₁.length - x₁.length) ∧
              x₃ = x₃.take (L₁.length - x₁.length) ++ [.a] ++ M₁₂ ++ [.a] ++ R₂ := by
            have ht := congrArg (List.take L₁.length) hw_eq
            rw [List.take_append, List.take_of_length_le hx₁_le,
              List.append_assoc L₁, List.append_assoc L₁, List.append_assoc L₁,
              List.take_left] at ht
            have hd := congrArg (List.drop L₁.length) hw_eq
            rw [List.drop_append, List.drop_of_length_le hx₁_le, List.nil_append,
              List.append_assoc L₁, List.append_assoc L₁, List.append_assoc L₁,
              List.drop_left] at hd
            refine ⟨ht.symm, ?_⟩
            conv_lhs => rw [← List.take_append_drop (L₁.length - x₁.length) x₃, hd]
            simp [List.append_assoc]
          refine ⟨x₁ ++ [.c, .b] ++ x₃.take (L₁.length - x₁.length), M₁₂, R₂,
            ?_, ?_, haM, haR, ?_⟩
          · conv_lhs => rw [hL₁_sp.2]
            simp [List.append_assoc]
          · intro hm; apply haL; rw [hL₁_sp.1]
            simp only [List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with (h1 | (hc | hb | hf)) | h2
            · exact Or.inl h1
            · cases hc
            · cases hb
            · cases hf
            · exact Or.inr h2
          · have h1 : (x₁ ++ [AlphaL2.c, .b] ++ x₃.take (L₁.length - x₁.length)).count
                AlphaL2.c = L₁.count .c + 1 := by
              conv_rhs => rw [hL₁_sp.1]
              simp [List.count_append]; omega
            have h2 : (x₁ ++ [AlphaL2.c, .b] ++ x₃.take (L₁.length - x₁.length)).count
                AlphaL2.b = L₁.count .b + 1 := by
              conv_rhs => rw [hL₁_sp.1]
              simp [List.count_append]; omega
            omega
      · -- `x₂ = [.a]`: either the FIRST `.a` (`x₁ = L₁, x₃ = M₁₂ ++ [.a] ++ R₂`) or the SECOND `.a`
        -- (`x₁ = L₁ ++ [.a] ++ M₁₂, x₃ = R₂`)!
        simp only [List.map_singleton, aU] at hw_eq ⊢
        by_cases ha_x1 : AlphaL2.a ∈ x₁
        · -- `.a ∈ x₁`, so `x₂ = [.a]` is the SECOND `.a`, and `.a ∉ x₃`!
          have ha_not_x3 : AlphaL2.a ∉ x₃ := by
            intro hm
            have hcnt : (x₁ ++ [AlphaL2.a] ++ x₃).count AlphaL2.a = 2 := by
              rw [hw_eq, List.count_append, List.count_append, List.count_append,
                List.count_append, List.count_eq_zero.mpr haL, List.count_eq_zero.mpr haM,
                List.count_eq_zero.mpr haR]; rfl
            have h1 := List.count_pos_iff.mpr ha_x1
            have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_singleton_self] at hcnt; omega
          -- Split `x₁ = p₁ ++ [.a] ++ q₁` at the unique `.a` in `x₁`!
          obtain ⟨p₁, q₁, rfl⟩ := List.append_of_mem ha_x1
          have ha_not_p1 : AlphaL2.a ∉ p₁ := by
            intro hm
            have hcnt : ((p₁ ++ AlphaL2.a :: q₁) ++ [AlphaL2.a] ++ x₃).count AlphaL2.a = 2 := by
              rw [hw_eq, List.count_append, List.count_append, List.count_append,
                List.count_append, List.count_eq_zero.mpr haL, List.count_eq_zero.mpr haM,
                List.count_eq_zero.mpr haR]; rfl
            have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hcnt
            omega
          have ha_not_q1 : AlphaL2.a ∉ q₁ := by
            intro hm
            have hcnt : ((p₁ ++ AlphaL2.a :: q₁) ++ [AlphaL2.a] ++ x₃).count AlphaL2.a = 2 := by
              rw [hw_eq, List.count_append, List.count_append, List.count_append,
                List.count_append, List.count_eq_zero.mpr haL, List.count_eq_zero.mpr haM,
                List.count_eq_zero.mpr haR]; rfl
            have := List.count_pos_iff.mpr hm
            simp only [List.count_append, List.count_cons_self] at this hcnt
            omega
          obtain ⟨rfl, hrest⟩ := unique_split_single
            (l₁ := p₁) (r₁ := q₁ ++ [.a] ++ x₃)
            (l₂ := L₁) (r₂ := M₁₂ ++ [.a] ++ R₂)
            (by simpa [List.append_assoc] using hw_eq) ha_not_p1 haL
          obtain ⟨rfl, rfl⟩ := unique_split_single hrest ha_not_q1 haM
          refine ⟨p₁, q₁ ++ [.c], [.b] ++ x₃, by simp [List.append_assoc],
            ha_not_p1, by simp [ha_not_q1], by simp [ha_not_x3], ?_⟩
          simp [List.count_append]; omega
        · -- `.a ∉ x₁`, so `x₁ = L₁` and `x₃ = M₁₂ ++ [.a] ++ R₂`!
          obtain ⟨rfl, rfl⟩ := unique_split_single
            (l₁ := x₁) (r₁ := x₃) (l₂ := L₁) (r₂ := M₁₂ ++ [.a] ++ R₂)
            (by simpa [List.append_assoc] using hw_eq) ha_x1 haL
          refine ⟨x₁ ++ [.c], [.b] ++ M₁₂, R₂, by simp [List.append_assoc],
            by simp [ha_x1], by simp [haM], haR, ?_⟩
          simp [List.count_append]; omega
  -- Forward generation: `c^m ++ [.a] ++ b^m ++ [.a] ∈ G.internalLanguage` for all `m`!
  have hgen_m : ∀ m : ℕ,
      List.replicate m .c ++ [.a] ++ List.replicate m .b ++ [.a] ∈ G.internalLanguage := by
    intro m; induction m with
    | zero => exact G.axiom_mem_internalLanguage (by simp [G])
    | succ m ih =>
      refine G.step_mem_internalLanguage ih
        ⟨G.pairs[0]'(by simp [G]), by simp [G], List.replicate m .c, [.a],
          List.replicate m .b ++ [.a], ([.c], [.b]), by simp [G], by simp [List.append_assoc],
          ⟨[aU], Or.inr rfl, rfl⟩, ?_⟩
      have hc1 : List.replicate m AlphaL2.c ++ [.c] = List.replicate (m + 1) .c := by
        rw [List.replicate_succ']
      have hb1 : [.b] ++ List.replicate m AlphaL2.b = List.replicate (m + 1) .b := by
        rw [List.replicate_succ]; rfl
      symm
      calc List.replicate m AlphaL2.c ++ [.c] ++ [.a] ++ [.b] ++
              (List.replicate m .b ++ [.a])
          = (List.replicate m .c ++ [.c]) ++ [.a] ++ ([.b] ++ List.replicate m .b) ++ [.a] := by
            simp [List.append_assoc]
        _ = _ := by rw [hc1, hb1]
  -- Now assume `G.internalLanguage ∈ cIC .mon`:
  obtain ⟨G', hG'⟩ := hsub AlphaL2 G.internalLanguage ⟨G, rfl⟩
  let K : ℕ := G'.maxAxiomLen + G'.maxContextLen + 2
  let z := List.replicate K AlphaL2.c ++ [.a] ++ List.replicate K .b ++ [.a]
  have hz_mem : z ∈ G'.internalLanguage := hG'.symm ▸ hgen_m K
  have hz_not_ax : z ∉ G'.axioms := fun hax ↦ by
    have := G'.length_le_maxAxiomLen hax
    simp only [z, List.length_append, List.length_replicate, List.length_singleton] at this
    omega
  obtain ⟨w', hw'_mem, sp, hsp, x₁, x₂, x₃, ⟨u, v⟩, huv, rfl, hx₂, hz_eq⟩ :=
    G'.exists_prev_of_mem_internalLanguage hz_mem hz_not_ax
  dsimp only at hz_eq
  obtain ⟨hw'_cb, L₁', M₁₂', R₂', hw'_sp, haL', haM', haR', _⟩ := hinv _ (hG' ▸ hw'_mem)
  have hw'_a : (x₁ ++ x₂ ++ x₃).count AlphaL2.a = 2 := by
    rw [hw'_sp, List.count_append, List.count_append, List.count_append, List.count_append,
      List.count_eq_zero.mpr haL', List.count_eq_zero.mpr haM', List.count_eq_zero.mpr haR']
    rfl
  have hza : z.count .a = 2 := by simp [z, List.count_append, List.count_replicate]
  have hu_a : u.count .a = 0 ∧ v.count .a = 0 := by
    have hsa : z.count .a = (x₁ ++ x₂ ++ x₃).count AlphaL2.a + u.count .a + v.count .a := by
      rw [hz_eq]; simp [List.count_append]; omega
    omega
  have hcb_pos : 1 ≤ u.count .c + v.count .c ∧
    u.count .c + v.count .c = u.count .b + v.count .b := by
    have hsc : z.count .c = (x₁ ++ x₂ ++ x₃).count AlphaL2.c + u.count .c + v.count .c := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hsb : z.count .b = (x₁ ++ x₂ ++ x₃).count AlphaL2.b + u.count .b + v.count .b := by
      rw [hz_eq]; simp [List.count_append]; omega
    have hzc : z.count .c = K := by simp [z, List.count_append, List.count_replicate]
    have hzb : z.count .b = K := by simp [z, List.count_append, List.count_replicate]
    have hall : ∀ l : List AlphaL2, l.length = l.count .a + l.count .b + l.count .c := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => cases x <;> (simp; omega)
    have hpq : 1 ≤ u.length + v.length := by
      rcases sp.contexts_nonempty (u, v) huv with h | h
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_right _ _)
      · exact Nat.le_trans (List.length_pos_iff.mpr h) (Nat.le_add_left _ _)
    have := hall u; have := hall v
    omega
  -- In `z = c^K ++ [.a] ++ b^K ++ [.a]`, all `.c`s sit at `< K`, `.a` sits at `K`, and all `.b`s
  -- sit at `≥ K + 1`! Since `.a ∉ u` and `.a ∉ v`, `.a` at index `K` MUST belong to `x₂`!
  have hx₁_lt : x₁.length < K := by
    by_contra hge
    have hd := congrArg (List.drop K) hz_eq
    have hlhs : z.drop K = [.a] ++ List.replicate K .b ++ [.a] := by
      simp only [z, List.append_assoc]; rw [List.drop_left' (by simp)]
    have hc_in : 1 ≤ (z.drop K).count AlphaL2.c := by
      rw [hd, List.append_assoc, List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (by omega)]
      simp only [List.count_append]; omega
    rw [hlhs] at hc_in; simp [List.count_replicate, beq_iff_eq] at hc_in
  have hpref_gt : K + 1 < (x₁ ++ u ++ x₂ ++ v).length := by
    by_contra hle
    have ht := congrArg (List.take (K + 1)) hz_eq
    have hlhs : z.take (K + 1) = List.replicate K .c ++ [.a] := by
      rw [show z = (List.replicate K .c ++ [.a]) ++ (List.replicate K .b ++ [.a]) from
            by simp [z, List.append_assoc],
        List.take_left' (by simp)]
    have hb_in : 1 ≤ (z.take (K + 1)).count AlphaL2.b := by
      rw [ht, List.take_append, List.take_of_length_le (by omega)]
      simp only [List.count_append]; omega
    rw [hlhs] at hb_in; simp [List.count_replicate, beq_iff_eq] at hb_in
  have ha_in_x₂ : AlphaL2.a ∈ x₂ := by
    have hget := congrArg (fun l : List AlphaL2 ↦ l[K]?) hz_eq
    have hlhs : z[K]? = some .a := by
      rw [show z = List.replicate K .c ++ ([.a] ++ List.replicate K .b ++ [.a]) from
            by simp [z, List.append_assoc],
        List.getElem?_append_right (by simp),
        show K - (List.replicate K AlphaL2.c).length = 0 from by simp]
      rfl
    -- `(x₁ ++ u)` cannot cross `K` because `.a ∉ u` and if `(x₁ ++ u).length ≥ K + 1`, then `z[K] =
    -- .a ∈ u`!
    have hx₁u_le : (x₁ ++ u).length ≤ K := by
      by_contra hgt
      have hu_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K]? ∈ u.map some := by
        rw [List.append_assoc (x₁ ++ u), List.append_assoc (x₁ ++ u),
          List.getElem?_append_left (by omega),
          List.getElem?_append_right (by omega)]
        have hlt_u : K - x₁.length < u.length := by simp at hgt; omega
        rw [List.getElem?_eq_getElem hlt_u]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_u, rfl⟩
      rw [← hget, hlhs] at hu_mem
      have ha_u : AlphaL2.a ∈ u := by simpa using hu_mem
      exact absurd (List.count_pos_iff.mpr ha_u) (by omega)
    have hx₁ux₂_gt : K < (x₁ ++ u ++ x₂).length := by
      by_contra hle
      have hv_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K]? ∈ v.map some := by
        rw [List.append_assoc (x₁ ++ u ++ x₂),
          List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp only [List.length_append] at hle hpref_gt ⊢; omega)]
        have hlt_v : K - (x₁ ++ u ++ x₂).length < v.length := by
          simp only [List.length_append] at hle hpref_gt ⊢; omega
        rw [List.getElem?_eq_getElem hlt_v]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_v, rfl⟩
      rw [← hget, hlhs] at hv_mem
      have ha_v : AlphaL2.a ∈ v := by simpa using hv_mem
      exact absurd (List.count_pos_iff.mpr ha_v) (by omega)
    have hx₂_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K]? ∈ x₂.map some := by
      have hrw_app : x₁ ++ u ++ x₂ ++ v ++ x₃ = (x₁ ++ u) ++ (x₂ ++ (v ++ x₃)) := by
        simp [List.append_assoc]
      have hlt2 : K - (x₁ ++ u).length < x₂.length := by
        simp only [List.length_append] at hx₁u_le hx₁ux₂_gt ⊢; omega
      rw [hrw_app, List.getElem?_append_right hx₁u_le,
        List.getElem?_append_left hlt2, List.getElem?_eq_getElem hlt2]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hlt2, rfl⟩
    rw [← hget, hlhs] at hx₂_mem
    simpa using hx₂_mem
  -- Also `u` sits inside `z.take K = c^K` and `v` sits inside `b^K` (`v.count .c = 0`, so `u.count
  -- .c ≥ 1` and `u.count .b = 0`)!
  have hu_only_c : u.count .b = 0 ∧ 1 ≤ u.count .c := by
    have hx₁u_le : (x₁ ++ u).length ≤ K := by
      by_contra hgt
      have hget := congrArg (fun l : List AlphaL2 ↦ l[K]?) hz_eq
      have hlhs : z[K]? = some .a := by
        rw [show z = List.replicate K .c ++ ([.a] ++ List.replicate K .b ++ [.a]) from
              by simp [z, List.append_assoc],
          List.getElem?_append_right (by simp),
          show K - (List.replicate K AlphaL2.c).length = 0 from by simp]; rfl
      have hu_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K]? ∈ u.map some := by
        rw [List.append_assoc (x₁ ++ u), List.append_assoc (x₁ ++ u),
          List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
        have hlt_u : K - x₁.length < u.length := by simp at hgt; omega
        rw [List.getElem?_eq_getElem hlt_u]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_u, rfl⟩
      rw [← hget, hlhs] at hu_mem
      exact absurd (List.count_pos_iff.mpr (by simpa using hu_mem : AlphaL2.a ∈ u)) (by omega)
    have hx₁ux₂_gt : K < (x₁ ++ u ++ x₂).length := by
      by_contra hle
      have hget := congrArg (fun l : List AlphaL2 ↦ l[K]?) hz_eq
      have hlhs : z[K]? = some .a := by
        rw [show z = List.replicate K .c ++ ([.a] ++ List.replicate K .b ++ [.a]) from
              by simp [z, List.append_assoc],
          List.getElem?_append_right (by simp),
          show K - (List.replicate K AlphaL2.c).length = 0 from by simp]; rfl
      have hv_mem : (x₁ ++ u ++ x₂ ++ v ++ x₃)[K]? ∈ v.map some := by
        rw [List.append_assoc (x₁ ++ u ++ x₂), List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp only [List.length_append] at hle hpref_gt ⊢; omega)]
        have hlt_v : K - (x₁ ++ u ++ x₂).length < v.length := by
          simp only [List.length_append] at hle hpref_gt ⊢; omega
        rw [List.getElem?_eq_getElem hlt_v]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_v, rfl⟩
      rw [← hget, hlhs] at hv_mem
      exact absurd (List.count_pos_iff.mpr (by simpa using hv_mem : AlphaL2.a ∈ v)) (by omega)
    have hub0 : u.count .b = 0 := by
      have ht := congrArg (List.take K) hz_eq
      have hlhs : z.take K = List.replicate K .c := by
        simp only [z, List.append_assoc]; rw [List.take_left' (by simp)]
      have h1 : (z.take K).count AlphaL2.b = 0 := by rw [hlhs]; simp [List.count_replicate]
      rw [ht, show x₁ ++ u ++ x₂ ++ v ++ x₃ = (x₁ ++ u) ++ (x₂ ++ v ++ x₃) from
            by simp [List.append_assoc],
        List.take_append, List.take_of_length_le hx₁u_le] at h1
      simp only [List.count_append] at h1; omega
    have hvc0 : v.count .c = 0 := by
      have hd := congrArg (List.drop (K + 1)) hz_eq
      have hlhs : z.drop (K + 1) = List.replicate K .b ++ [.a] := by
        rw [show z = (List.replicate K .c ++ [.a]) ++ (List.replicate K .b ++ [.a]) from
              by simp [z, List.append_assoc],
          List.drop_left' (by simp)]
      have h1 : (z.drop (K + 1)).count AlphaL2.c = 0 := by
        rw [hlhs]; simp [List.count_append, List.count_replicate]
      rw [hd, List.append_assoc (x₁ ++ u ++ x₂),
        List.drop_append_of_le_length (by omega)] at h1
      simp only [List.count_append] at h1; omega
    exact ⟨hub0, by omega⟩
  -- Since `.a ∈ x₂` and `sp` is monoidal (`sp.selLang = ⊤`), `[.a, .a] ∈ sp.liftLang`!
  have ha_sub : AlphaL2.a ∈ sp.subalphabet :=
    sp.subset_subalphabet_of_mem_liftLang hx₂ .a ha_in_x₂
  have haa_lift : ([.a, .a] : List AlphaL2) ∈ sp.liftLang :=
    ⟨[⟨.a, ha_sub⟩, ⟨.a, ha_sub⟩], sp.sel_mem.symm ▸ trivial, rfl⟩
  have haa_G' : ([.a, .a] : List AlphaL2) ∈ G'.internalLanguage :=
    hG'.symm ▸ G.axiom_mem_internalLanguage (by simp [G])
  have hbad_G : u ++ [.a, .a] ++ v ∈ G.internalLanguage := by
    rw [← hG']
    simpa [List.append_assoc] using G'.step_mem_internalLanguage haa_G'
      ⟨sp, hsp, [], [.a, .a], [], (u, v), huv, rfl, haa_lift, rfl⟩
  obtain ⟨_, L₁_b, M₁₂_b, R₂_b, hbad_sp, haL_b, haM_b, _, hineq_b⟩ := hinv _ hbad_G
  obtain ⟨hL₁_eq, hrest_b⟩ := unique_split_single
    (l₁ := u) (r₁ := [.a] ++ v)
    (l₂ := L₁_b) (r₂ := M₁₂_b ++ [.a] ++ R₂_b)
    (by simpa [List.append_assoc] using hbad_sp)
    (List.count_eq_zero.mp hu_a.1) haL_b
  obtain ⟨hM₁₂_eq, _⟩ := unique_split_single
    (l₁ := []) (r₁ := v)
    (l₂ := M₁₂_b) (r₂ := R₂_b)
    (by simpa using hrest_b) (by simp) haM_b
  subst hL₁_eq
  rw [← hM₁₂_eq] at hineq_b
  simp only [List.count_nil, Nat.add_zero] at hineq_b
  omega

end Papers.arxiv_2309_08724

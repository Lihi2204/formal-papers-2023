module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles K. Assaad, Emilie Devijver, Eric
   Gaussier, Gregor Gössler, Anouar Meynaoui, "Identifiability of total effects from
   abstractions of time series causal graphs", arXiv:2310.14691,
   https://arxiv.org/abs/2310.14691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14691.ProblemSetup

/-!
# Ambiguous Paths, Compatible Paths, and SCG Backdoor Walk Structure

Formalizes the path-theoretic foundation for SCG total-effect identifiability from Assaad,
Devijver, Gaussier, Gössler, and Meynaoui (`arXiv:2310.14691`, UAI 2024 camera-ready source
`Identification_Summary_UAI24_Camera_Ready.tex` and `supplement_Camera_Ready.tex`) under standard
Lean axioms.

## Main declarations

- Simple active walk bridge: `exists_nodup_isActive_signedWalk`,
  `isBackdoorPath_of_nodup_signedWalk_deleteOutEdges`, `isSigmaActiveEmpty_of_nodup_isActive_empty`.
- Adjustment sets and ambiguity: `adjustmentSetA`, `adjustmentSetA'`, `IsAmbiguousVertex`,
  `IsAmbiguousPath`, `IsCompatiblePath`, `property_one_non_ambiguous_blocked`.
- Property 2 discrepancy and walk structure: `property_two_standing_nonvacuous`,
  `property_two_literal_false_lag_one`, `property_two_literal_false_lag_zero`,
  `active_ambiguous_walk_structure`, `no_active_ambiguous_walk_of_lemma2`,
  `property_two_repaired_of_isActive`, `no_active_ambiguous_walk_of_lemma3`.

## Source correspondence

- Section 4.1 (`Identification_Summary_UAI24_Camera_Ready.tex:419-469`, `508-515`,
  `supplement_Camera_Ready.tex:31-109`): `\label{AgammaSCG}`, and the walk-structure reductions
  used in `\label{lemma:2}`
  and `\label{lemma:3}`.

## Formalization Notes

- Property `\label{property:compatible_paths}` (`460-469`): implication `(i) => (ii)` does not hold
  as stated for general ambiguous paths in `IsBackdoorPath` (`property_two_literal_false_lag_one`,
  `property_two_literal_false_lag_zero`), while the standing hypotheses are jointly inhabited
  (`property_two_standing_nonvacuous`). Restricting to active ambiguous walks restores the
  conclusion (`property_two_repaired_of_isActive`) and suffices for downstream identifiability.
-/

public section

open Relation

namespace Papers.arxiv_2310_14691

/-! ### Section 1: Simple Active Signed Walks and Path Bridge -/

section SignedWalkBridge

private def SignedWalk.isBwdStart {U : Type*} {D : Digraph U} :
    ∀ {u v : U}, D.SignedWalk u v → Prop
  | _, _, .consBwd _ _ => True
  | _, _, _ => False

private lemma signedWalk_split_of_mem_support {U : Type*} {D : Digraph U} :
    ∀ {a b : U} (w : D.SignedWalk a b) {x : U}, x ∈ w.support →
      ∃ (p : D.SignedWalk a x) (q : D.SignedWalk x b),
        p.append q = w ∧ q.support ⊆ w.support ∧ (w.support.Nodup → q.support.Nodup)
  | _, _, .nil, _, hx => by
    obtain rfl := List.mem_singleton.mp hx; exact ⟨.nil, .nil, rfl, fun _ h ↦ h, id⟩
  | a, _, .consFwd h rest, x, hx => by
    classical by_cases hxa : x = a
    · subst hxa; exact ⟨.nil, .consFwd h rest, rfl, fun _ h ↦ h, id⟩
    · obtain ⟨p, q, hpq, hsub, hnd⟩ :=
        signedWalk_split_of_mem_support rest ((List.mem_cons.mp hx).resolve_left hxa)
      exact ⟨.consFwd h p, q, by simp [hpq], List.Subset.trans hsub (List.subset_cons_self _ _),
        fun hn ↦ hnd (List.nodup_cons.mp hn).2⟩
  | a, _, .consBwd h rest, x, hx => by
    classical by_cases hxa : x = a
    · subst hxa; exact ⟨.nil, .consBwd h rest, rfl, fun _ h ↦ h, id⟩
    · obtain ⟨p, q, hpq, hsub, hnd⟩ :=
        signedWalk_split_of_mem_support rest ((List.mem_cons.mp hx).resolve_left hxa)
      exact ⟨.consBwd h p, q, by simp [hpq], List.Subset.trans hsub (List.subset_cons_self _ _),
        fun hn ↦ hnd (List.nodup_cons.mp hn).2⟩

private lemma isActive_right_of_append_consFwd {U : Type*} {D : Digraph U} {Z : Set U} :
    ∀ {a m x b : U} (p : D.SignedWalk a x) (h : D.Adj x m) (r : D.SignedWalk m b),
      (p.append (.consFwd h r)).IsActive Z → (Digraph.SignedWalk.consFwd h r).IsActive Z
  | _, _, _, _, .nil, _, _, hw => hw
  | _, _, _, _, .consFwd _ p', h, r, hw => by
    cases p' with
    | nil => exact hw.2
    | consFwd h₁ p'' => exact isActive_right_of_append_consFwd (.consFwd h₁ p'') h r hw.2
    | consBwd _ p'' => exact isActive_right_of_append_consFwd p'' h r hw.2.2
  | _, _, _, _, .consBwd _ p', h, r, hw => isActive_right_of_append_consFwd p' h r hw.2

private lemma isActive_tail_of_append_consBwd {U : Type*} {D : Digraph U} {Z : Set U} :
    ∀ {a m x b : U} (p : D.SignedWalk a x) (h : D.Adj m x) (r : D.SignedWalk m b),
      (p.append (.consBwd h r)).IsActive Z → r.IsActive Z
  | _, _, _, _, .nil, _, _, hw => hw.2
  | _, _, _, _, .consFwd _ p', h, r, hw => by
    cases p' with
    | nil => exact hw.2.2
    | consFwd h₁ p'' => exact isActive_tail_of_append_consBwd (.consFwd h₁ p'') h r hw.2
    | consBwd _ p'' => exact isActive_tail_of_append_consBwd p'' h r hw.2.2
  | _, _, _, _, .consBwd _ p', h, r, hw => isActive_tail_of_append_consBwd p' h r hw.2

private lemma isActive_right_of_append {U : Type*} {D : Digraph U} {Z : Set U}
    {a x b : U} (p : D.SignedWalk a x) (q : D.SignedWalk x b)
    (hpq : (p.append q).IsActive Z) (hxZ : x ∉ Z) : q.IsActive Z := by
  cases q with
  | nil => exact hxZ
  | consFwd h r => exact isActive_right_of_append_consFwd p h r hpq
  | consBwd h r => exact ⟨hxZ, isActive_tail_of_append_consBwd p h r hpq⟩

private lemma start_mem_ancestorSet_of_consFwd_append_consBwd {U : Type*} {D : Digraph U}
    {Z : Set U} :
    ∀ {u m k x b : U} (h : D.Adj u m) (p : D.SignedWalk m x)
      (h₂ : D.Adj k x) (r : D.SignedWalk k b),
      ((Digraph.SignedWalk.consFwd h p).append (.consBwd h₂ r)).IsActive Z → u ∈ D.ancestorSet Z
  | _, _, _, _, _, h, .nil, _, _, hw => D.isAncestralSet_ancestorSet Z h hw.2.1
  | _, _, _, _, _, h, .consFwd h₁ p₁, h₂, r, hw => D.isAncestralSet_ancestorSet Z h
      (start_mem_ancestorSet_of_consFwd_append_consBwd h₁ p₁ h₂ r hw.2)
  | _, _, _, _, _, h, .consBwd _ _, _, _, hw => D.isAncestralSet_ancestorSet Z h hw.2.1

private lemma exists_nodup_isActive_signedWalk_aux {U : Type*} {D : Digraph U} {Z : Set U} :
    ∀ (n : ℕ) {u v : U} (w : D.SignedWalk u v), w.length ≤ n → w.IsActive Z →
      ∃ w' : D.SignedWalk u v,
        w'.IsActive Z ∧ w'.support.Nodup ∧ w'.length ≤ w.length ∧ w'.support ⊆ w.support ∧
        (SignedWalk.isBwdStart w' → SignedWalk.isBwdStart w ∨ u ∈ D.ancestorSet Z) := by
  classical
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro u v w hlen hw
  by_cases hnd : w.support.Nodup
  · exact ⟨w, hw, hnd, le_rfl, fun _ h ↦ h, fun hb ↦ .inl hb⟩
  · cases w with
    | nil => exact (hnd (List.nodup_singleton u)).elim
    | @consBwd _ m _ h rest =>
      by_cases hu : u ∈ rest.support
      · obtain ⟨p, q, hpq, hqsub, _⟩ := signedWalk_split_of_mem_support rest hu
        have hqact := isActive_right_of_append (.consBwd h p) q (by simpa [hpq] using hw)
          hw.start_notMem
        have hql : q.length < (Digraph.SignedWalk.consBwd h rest).length := by
          have := congrArg Digraph.SignedWalk.length hpq
          simp only [Digraph.SignedWalk.length_append, Digraph.SignedWalk.length_consBwd] at this ⊢
          omega
        obtain ⟨w', ha, hn, hl, hs, _⟩ := ih q.length (by omega) q le_rfl hqact
        exact ⟨w', ha, hn, hl.trans hql.le,
          List.Subset.trans hs (List.Subset.trans hqsub (List.subset_cons_self _ _)),
          fun _ ↦ .inl trivial⟩
      · obtain ⟨r', ha, hn, hl, hs, _⟩ :=
          ih rest.length (by simp at hlen; omega) rest le_rfl hw.2
        exact ⟨.consBwd h r', ⟨hw.1, ha⟩, List.nodup_cons.mpr ⟨fun hm ↦ hu (hs hm), hn⟩,
          by simpa using hl, List.cons_subset_cons u hs, fun _ ↦ .inl trivial⟩
    | @consFwd _ m _ h rest =>
      by_cases hu : u ∈ rest.support
      · obtain ⟨p, q, hpq, hqsub, _⟩ := signedWalk_split_of_mem_support rest hu
        have hqact := isActive_right_of_append (.consFwd h p) q (by simpa [hpq] using hw)
          hw.start_notMem
        have hql : q.length < (Digraph.SignedWalk.consFwd h rest).length := by
          have := congrArg Digraph.SignedWalk.length hpq
          simp only [Digraph.SignedWalk.length_append, Digraph.SignedWalk.length_consFwd] at this ⊢
          omega
        obtain ⟨w', ha, hn, hl, hs, hb⟩ := ih q.length (by omega) q le_rfl hqact
        refine ⟨w', ha, hn, hl.trans hql.le,
          List.Subset.trans hs (List.Subset.trans hqsub (List.subset_cons_self _ _)),
          fun hw' ↦ .inr ?_⟩
        rcases hb hw' with hqb | hanc
        · cases q with
          | nil | consFwd _ _ => exact hqb.elim
          | consBwd h₂ r =>
            exact start_mem_ancestorSet_of_consFwd_append_consBwd h p h₂ r (by simpa [hpq] using hw)
        · exact hanc
      · cases rest with
        | nil => exact (hnd (List.nodup_cons.mpr ⟨fun hm ↦ hu hm, List.nodup_singleton _⟩)).elim
        | @consFwd _ k _ h₂ r =>
          have hr_lt : (Digraph.SignedWalk.consFwd h₂ r).length < n := by
            simp only [Digraph.SignedWalk.length_consFwd] at hlen ⊢; omega
          obtain ⟨r', ha, hn, hl, hs, hb⟩ :=
            ih (Digraph.SignedWalk.consFwd h₂ r).length hr_lt (.consFwd h₂ r) le_rfl hw.2
          have hact' : (Digraph.SignedWalk.consFwd h r').IsActive Z := by
            cases r' with
            | nil | consFwd _ _ => exact ⟨hw.1, ha⟩
            | consBwd _ _ => exact ⟨hw.1, (hb trivial).resolve_left (fun x ↦ x.elim), ha.2⟩
          exact ⟨.consFwd h r', hact', List.nodup_cons.mpr ⟨fun hm ↦ hu (hs hm), hn⟩,
            by simpa using hl, List.cons_subset_cons u hs, fun x ↦ x.elim⟩
        | @consBwd _ k _ h₂ r =>
          have hr_lt : r.length < n := by
            simp only [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_consBwd] at hlen
            omega
          obtain ⟨r', ha, hn, hl, hs, _⟩ := ih r.length hr_lt r le_rfl hw.2.2
          by_cases hm : m ∈ r'.support
          · obtain ⟨p, q, hpq, hqsub, hqnd⟩ := signedWalk_split_of_mem_support r' hm
            have hql : q.length ≤ r'.length := by
              have := congrArg Digraph.SignedWalk.length hpq
              simp only [Digraph.SignedWalk.length_append] at this; omega
            cases q with
            | nil =>
              refine ⟨.consFwd h .nil, ⟨hw.1, ha.end_notMem⟩,
                List.nodup_cons.mpr ⟨fun hm' ↦ hu (List.mem_singleton.mp hm' ▸
                  List.mem_cons_of_mem v (hs r'.end_mem_support)), List.nodup_singleton v⟩,
                by simp only [Digraph.SignedWalk.length_consFwd, Digraph.SignedWalk.length_nil,
                  Digraph.SignedWalk.length_consBwd]; omega,
                fun z hz ↦ by
                  simp only [Digraph.SignedWalk.support_consFwd, Digraph.SignedWalk.support_nil,
                    Digraph.SignedWalk.support_consBwd, List.mem_cons] at hz ⊢
                  rcases hz with rfl | rfl | hnil
                  exacts [.inl rfl, .inr (.inl rfl), (List.not_mem_nil hnil).elim],
                fun x ↦ x.elim⟩
            | consFwd h₃ q₀ =>
              refine ⟨.consFwd h (.consFwd h₃ q₀),
                ⟨hw.1, isActive_right_of_append_consFwd p h₃ q₀ (by simpa [hpq] using ha)⟩,
                List.nodup_cons.mpr
                  ⟨fun hmem ↦ hu (List.mem_cons_of_mem _ (hs (hqsub hmem))), hqnd hn⟩,
                by simp only [Digraph.SignedWalk.length_consFwd,
                  Digraph.SignedWalk.length_consBwd] at hql ⊢; omega,
                List.cons_subset_cons u (List.Subset.trans
                  (List.Subset.trans hqsub hs) (List.subset_cons_self _ _)), fun x ↦ x.elim⟩
            | consBwd h₃ q₀ =>
              refine ⟨.consFwd h (.consBwd h₃ q₀),
                ⟨hw.1, hw.2.1, isActive_tail_of_append_consBwd p h₃ q₀ (by simpa [hpq] using ha)⟩,
                List.nodup_cons.mpr
                  ⟨fun hmem ↦ hu (List.mem_cons_of_mem _ (hs (hqsub hmem))), hqnd hn⟩,
                by simp only [Digraph.SignedWalk.length_consFwd,
                  Digraph.SignedWalk.length_consBwd] at hql ⊢; omega,
                List.cons_subset_cons u (List.Subset.trans
                  (List.Subset.trans hqsub hs) (List.subset_cons_self _ _)), fun x ↦ x.elim⟩
          · refine ⟨.consFwd h (.consBwd h₂ r'), ⟨hw.1, hw.2.1, ha⟩,
              List.nodup_cons.mpr ⟨fun hmem ↦ hu ?_, List.nodup_cons.mpr ⟨hm, hn⟩⟩,
              by simpa using hl, List.cons_subset_cons u (List.cons_subset_cons m hs),
              fun x ↦ x.elim⟩
            rcases List.mem_cons.mp hmem with rfl | hmem'
            exacts [List.mem_cons_self, List.mem_cons_of_mem m (hs hmem')]

private lemma exists_nodup_isActive_signedWalk_subset {U : Type*} {D : Digraph U} {Z : Set U}
    {u v : U} (w : D.SignedWalk u v) (hw : w.IsActive Z) :
    ∃ w' : D.SignedWalk u v,
      w'.IsActive Z ∧ w'.support.Nodup ∧ w'.length ≤ w.length ∧ w'.support ⊆ w.support := by
  obtain ⟨w', h1, h2, h3, h4, _⟩ := exists_nodup_isActive_signedWalk_aux w.length w le_rfl hw
  exact ⟨w', h1, h2, h3, h4⟩

/-- Every `Z`-active signed walk in `D` between `u` and `v` can be shortened to a simple (`Nodup`)
`Z`-active signed walk from `u` to `v` of no greater length, proven under standard Lean axioms. -/
theorem exists_nodup_isActive_signedWalk {U : Type*} {D : Digraph U} {Z : Set U} {u v : U}
    (w : D.SignedWalk u v) (hw : w.IsActive Z) :
    ∃ w' : D.SignedWalk u v, w'.IsActive Z ∧ w'.support.Nodup ∧ w'.length ≤ w.length := by
  obtain ⟨w', h1, h2, h3, _⟩ := exists_nodup_isActive_signedWalk_subset w hw
  exact ⟨w', h1, h2, h3⟩

private lemma signedWalk_getLast?_eq {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v), w.support.getLast? = some v
  | _, _, .nil => rfl
  | _, _, .consFwd _ rest | _, _, .consBwd _ rest => by
    have hne : rest.support ≠ [] := by cases rest <;> simp
    simpa [List.getLast?_cons_of_ne_nil hne] using signedWalk_getLast?_eq rest

private lemma signedWalk_isChain {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v), w.support.IsChain (fun a b ↦ D.Adj a b ∨ D.Adj b a)
  | u, _, .nil => List.isChain_singleton u
  | _, _, .consFwd h rest => by
    cases rest with
    | nil => exact List.isChain_cons_cons.mpr ⟨.inl h, List.isChain_singleton _⟩
    | consFwd h₂ r₂ =>
      exact List.isChain_cons_cons.mpr ⟨.inl h, signedWalk_isChain (.consFwd h₂ r₂)⟩
    | consBwd h₂ r₂ =>
      exact List.isChain_cons_cons.mpr ⟨.inl h, signedWalk_isChain (.consBwd h₂ r₂)⟩
  | _, _, .consBwd h rest => by
    cases rest with
    | nil => exact List.isChain_cons_cons.mpr ⟨.inr h, List.isChain_singleton _⟩
    | consFwd h₂ r₂ =>
      exact List.isChain_cons_cons.mpr ⟨.inr h, signedWalk_isChain (.consFwd h₂ r₂)⟩
    | consBwd h₂ r₂ =>
      exact List.isChain_cons_cons.mpr ⟨.inr h, signedWalk_isChain (.consBwd h₂ r₂)⟩

/-- Any simple (`Nodup`) signed walk from `x` to `y` (`x ≠ y`) in `D.deleteOutEdges {x}` begins
with a backward step `consBwd` and has support forming an `IsBackdoorPath D x y`, proven under
standard Lean axioms. -/
theorem isBackdoorPath_of_nodup_signedWalk_deleteOutEdges {U : Type*} {D : Digraph U} {x y : U}
    (hne : x ≠ y) (w : (D.deleteOutEdges {x}).SignedWalk x y) (hnd : w.support.Nodup) :
    (∃ (m : U) (h : (D.deleteOutEdges {x}).Adj m x)
        (rest : (D.deleteOutEdges {x}).SignedWalk m y), w = .consBwd h rest) ∧
      IsBackdoorPath D x y w.support := by
  cases w with
  | nil => exact (hne rfl).elim
  | consFwd h _ => exact (h.1 rfl).elim
  | @consBwd _ m _ h rest =>
    refine ⟨⟨m, h, rest, rfl⟩, ?_⟩
    rw [isBackdoorPath_iff, isVertexPath_iff]
    refine ⟨⟨hnd, rfl, signedWalk_getLast?_eq (.consBwd h rest),
      (signedWalk_isChain (.consBwd h rest)).imp fun _ _ hor ↦ hor.imp (·.2) (·.2)⟩, ?_⟩
    cases rest with
    | nil => exact ⟨y, [], rfl, h.2⟩
    | consFwd _ r₂ | consBwd _ r₂ => exact ⟨m, r₂.support, rfl, h.2⟩

private lemma isActive_empty_getElem_adj {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v) (i : ℕ), w.IsActive ∅ → (hi : i + 2 < w.support.length) →
      D.Adj (w.support[i + 1]'(by omega)) (w.support[i]'(by omega)) ∨
        D.Adj (w.support[i + 1]'(by omega)) (w.support[i + 2]'hi)
  | _, _, .nil, _, _, hi => by simp at hi
  | _, _, .consBwd h rest, 0, _, hi => by cases rest <;> [simp at hi; exact .inl h; exact .inl h]
  | _, _, .consBwd _ rest, i + 1, hw, hi => by
    simp only [Digraph.SignedWalk.support_consBwd, List.length_cons] at hi
    simpa [Digraph.SignedWalk.support_consBwd] using
      isActive_empty_getElem_adj rest i hw.2 (by omega)
  | _, _, .consFwd _ rest, 0, hw, hi => by
    cases rest with
    | nil => simp at hi
    | consFwd h₂ r₂ => cases r₂ <;> exact .inr h₂
    | consBwd _ _ => exact ((Digraph.mem_ancestorSet_iff.mp hw.2.1).choose_spec.1).elim
  | _, _, .consFwd _ rest, i + 1, hw, hi => by
    cases rest with
    | nil => simp at hi
    | consFwd h₂ r₂ =>
      have hi' : i + 2 < (Digraph.SignedWalk.consFwd h₂ r₂).support.length := by
        simp only [Digraph.SignedWalk.support_consFwd, List.length_cons] at hi ⊢; omega
      simpa [Digraph.SignedWalk.support_consFwd] using
        isActive_empty_getElem_adj (.consFwd h₂ r₂) i hw.2 hi'
    | consBwd _ _ => exact ((Digraph.mem_ancestorSet_iff.mp hw.2.1).choose_spec.1).elim

/-- Any signed walk in `D` that is `∅`-active induces a $\sigma$-active path given
$\emptyset$ on its support, proven under standard Lean axioms. -/
theorem isSigmaActiveEmpty_of_nodup_isActive_empty {U : Type*} {D : Digraph U} {u v : U}
    (w : D.SignedWalk u v) (hw : w.IsActive ∅) :
    IsSigmaActiveEmpty D w.support := by
  rw [isSigmaActiveEmpty_iff, isSigmaBlockedEmpty_iff]
  rintro ⟨i, hi, _, h2, _, h4⟩; exact (isActive_empty_getElem_adj w i hw hi).elim h2 h4

end SignedWalkBridge

/-! ### Section 2: Ambiguous Vertices, Ambiguous Paths, Compatible Paths, and Blocking -/

section SectionFourDefs

/-- Candidate-FTCG backdoor adjustment set $\mathcal{A}_\gamma$ relative to `(x, t - γ)`. -/
noncomputable def adjustmentSetA {V : Type*} [Fintype V] (Gs : Digraph V) (γmax : ℕ) (x : V)
    (t : ℤ) (γ : ℕ) : Finset (V × ℤ) := by
  classical exact ((Finset.univ : Finset V) ×ˢ
    Finset.Icc (t - (γ : ℤ) - (γmax : ℤ)) (t - (γ : ℤ))).filter fun v ↦
      v.1 ∉ descSet Gs x ∨ v.2 < t - (γ : ℤ)

/-- Definitional unfolding of `adjustmentSetA`. -/
theorem adjustmentSetA_def {V : Type*} [Fintype V] (Gs : Digraph V) (γmax : ℕ) (x : V)
    (t : ℤ) (γ : ℕ) : adjustmentSetA Gs γmax x t γ = by
      classical exact ((Finset.univ : Finset V) ×ˢ
        Finset.Icc (t - (γ : ℤ) - (γmax : ℤ)) (t - (γ : ℤ))).filter fun v ↦
          v.1 ∉ descSet Gs x ∨ v.2 < t - (γ : ℤ) := by rfl

/-- Membership characterization for `adjustmentSetA`. -/
@[simp, grind =] theorem mem_adjustmentSetA_iff {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x : V} {t : ℤ} {γ : ℕ} {v : V × ℤ} :
    v ∈ adjustmentSetA Gs γmax x t γ ↔ t - (γ : ℤ) - (γmax : ℤ) ≤ v.2 ∧ v.2 ≤ t - (γ : ℤ) ∧
      (v.1 ∉ descSet Gs x ∨ v.2 < t - (γ : ℤ)) := by
  classical rw [adjustmentSetA_def]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and,
    and_assoc]

/-- The intervened vertex `(x, t - γ)` never belongs to `adjustmentSetA`. -/
theorem notMem_adjustmentSetA_self {V : Type*} [Fintype V] (Gs : Digraph V) (γmax : ℕ)
    (x : V) (t : ℤ) (γ : ℕ) : (x, t - (γ : ℤ)) ∉ adjustmentSetA Gs γmax x t γ := by
  simp [mem_adjustmentSetA_iff, mem_descSet_iff, ReflTransGen.refl]

/-- `adjustmentSetA` is disjoint from the descendant set of `(x, t - γ)` in every candidate FTCG
of `(Gs, γmax)`, proven under standard Lean axioms. -/
theorem disjoint_adjustmentSetA_descendantSet {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x : V} {t : ℤ} {γ : ℕ} {Gf : FTCG V}
    (hGf : IsCandidateFTCGOfSCG Gs γmax Gf) :
    Disjoint (adjustmentSetA Gs γmax x t γ : Set (V × ℤ))
      (Gf.graph.descendantSet {(x, t - (γ : ℤ))}) := by
  rw [Set.disjoint_left]; rintro v hvA ⟨w, hw, hwv⟩
  rw [Set.mem_singleton_iff] at hw; subst hw; rw [Finset.mem_coe, mem_adjustmentSetA_iff] at hvA
  have hle := Gf.reachable_temporal hwv
  exact (hvA.2.2.resolve_right (by omega))
    (mem_descSet_iff.mpr ((isCandidateFTCGOfSCG_iff.mp hGf).2 ▸ Gf.descendant_proj hwv))

/-- Ancestor-restricted adjustment set $\mathcal{A}'_\gamma$ in `ancSet Gs x ∪ ancSet Gs y`. -/
noncomputable def adjustmentSetA' {V : Type*} [Fintype V] (Gs : Digraph V) (γmax : ℕ)
    (x y : V) (t : ℤ) (γ : ℕ) : Finset (V × ℤ) := by
  classical
  exact (adjustmentSetA Gs γmax x t γ).filter fun v ↦ v.1 ∈ ancSet Gs x ∨ v.1 ∈ ancSet Gs y

/-- Definitional unfolding of `adjustmentSetA'`. -/
theorem adjustmentSetA'_def {V : Type*} [Fintype V] (Gs : Digraph V) (γmax : ℕ)
    (x y : V) (t : ℤ) (γ : ℕ) : adjustmentSetA' Gs γmax x y t γ = by
      classical exact (adjustmentSetA Gs γmax x t γ).filter fun v ↦
        v.1 ∈ ancSet Gs x ∨ v.1 ∈ ancSet Gs y := by rfl

/-- Membership characterization for `adjustmentSetA'`. -/
@[simp, grind =] theorem mem_adjustmentSetA'_iff {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x y : V} {t : ℤ} {γ : ℕ} {v : V × ℤ} :
    v ∈ adjustmentSetA' Gs γmax x y t γ ↔
      v ∈ adjustmentSetA Gs γmax x t γ ∧ (v.1 ∈ ancSet Gs x ∨ v.1 ∈ ancSet Gs y) := by
  classical rw [adjustmentSetA'_def, Finset.mem_filter]

/-- `adjustmentSetA'` is a subset of `adjustmentSetA`. -/
theorem adjustmentSetA'_subset_adjustmentSetA {V : Type*} [Fintype V] (Gs : Digraph V) (γmax : ℕ)
    (x y : V) (t : ℤ) (γ : ℕ) :
    adjustmentSetA' Gs γmax x y t γ ⊆ adjustmentSetA Gs γmax x t γ := by
  classical rw [adjustmentSetA'_def]; exact Finset.filter_subset _ _

/-- A vertex `v` is ambiguous if it lies on a $\sigma$-active backdoor path from `(x, t - γ)` to
`(y, t)` in some candidate FTCG and is a descendant of `(x, t - γ)` in some candidate FTCG. -/
def IsAmbiguousVertex {V : Type*} (Gs : Digraph V) (γmax : ℕ) (x y : V) (t : ℤ) (γ : ℕ)
    (v : V × ℤ) : Prop :=
  (∃ (Gf₁ : FTCG V) (π : List (V × ℤ)), IsCandidateFTCGOfSCG Gs γmax Gf₁ ∧
      IsBackdoorPath Gf₁.graph (x, t - (γ : ℤ)) (y, t) π ∧
      IsSigmaActiveEmpty Gf₁.graph π ∧ v ∈ π) ∧
    ∃ Gf₂ : FTCG V, IsCandidateFTCGOfSCG Gs γmax Gf₂ ∧
      v ∈ Gf₂.graph.descendantSet {(x, t - (γ : ℤ))}

/-- Definitional unfolding of `IsAmbiguousVertex`. -/
theorem isAmbiguousVertex_def {V : Type*} (Gs : Digraph V) (γmax : ℕ) (x y : V) (t : ℤ)
    (γ : ℕ) (v : V × ℤ) : IsAmbiguousVertex Gs γmax x y t γ v =
      ((∃ (Gf₁ : FTCG V) (π : List (V × ℤ)), IsCandidateFTCGOfSCG Gs γmax Gf₁ ∧
          IsBackdoorPath Gf₁.graph (x, t - (γ : ℤ)) (y, t) π ∧
          IsSigmaActiveEmpty Gf₁.graph π ∧ v ∈ π) ∧
        ∃ Gf₂ : FTCG V, IsCandidateFTCGOfSCG Gs γmax Gf₂ ∧
          v ∈ Gf₂.graph.descendantSet {(x, t - (γ : ℤ))}) := by rfl

/-- Characterization of `IsAmbiguousVertex`. -/
@[simp, grind =] theorem isAmbiguousVertex_iff {V : Type*} {Gs : Digraph V} {γmax : ℕ}
    {x y : V} {t : ℤ} {γ : ℕ} {v : V × ℤ} :
    IsAmbiguousVertex Gs γmax x y t γ v ↔
      (∃ (Gf₁ : FTCG V) (π : List (V × ℤ)), IsCandidateFTCGOfSCG Gs γmax Gf₁ ∧
          IsBackdoorPath Gf₁.graph (x, t - (γ : ℤ)) (y, t) π ∧
          IsSigmaActiveEmpty Gf₁.graph π ∧ v ∈ π) ∧
        ∃ Gf₂ : FTCG V, IsCandidateFTCGOfSCG Gs γmax Gf₂ ∧
          v ∈ Gf₂.graph.descendantSet {(x, t - (γ : ℤ))} := .rfl

/-- Any vertex strictly earlier than `t - γ` cannot be ambiguous. -/
theorem not_isAmbiguousVertex_of_lt {V : Type*} {Gs : Digraph V} {γmax : ℕ}
    {x y : V} {t : ℤ} {γ : ℕ} {v : V × ℤ} (hv : v.2 < t - (γ : ℤ)) :
    ¬ IsAmbiguousVertex Gs γmax x y t γ v := by
  rintro ⟨_, Gf₂, _, w, hw, hwv⟩; rw [Set.mem_singleton_iff] at hw; subst hw
  exact absurd (Gf₂.reachable_temporal hwv) (not_le_of_gt hv)

/-- An FTCG path `π` is an ambiguous path relative to `(t, γ)` if all vertices have time
`≥ t - γ`. -/
def IsAmbiguousPath {V : Type*} (_ : V) (t : ℤ) (γ : ℕ) (π : List (V × ℤ)) : Prop :=
  ∀ v ∈ π, t - (γ : ℤ) ≤ v.2

/-- Definitional unfolding of `IsAmbiguousPath`. -/
theorem isAmbiguousPath_def {V : Type*} (x : V) (t : ℤ) (γ : ℕ) (π : List (V × ℤ)) :
    IsAmbiguousPath x t γ π = ∀ v ∈ π, t - (γ : ℤ) ≤ v.2 := by rfl

/-- Characterization of `IsAmbiguousPath`. -/
@[simp, grind =] theorem isAmbiguousPath_iff {V : Type*} {x : V} {t : ℤ} {γ : ℕ}
    {π : List (V × ℤ)} : IsAmbiguousPath x t γ π ↔ ∀ v ∈ π, t - (γ : ℤ) ≤ v.2 := .rfl

/-- An FTCG path `πf` is compatible with an SCG path `πs` from `x` to `y` in `Gs` if every
interior vertex `w` of `πf` has `w.1` in the interior of `πs` or on a cycle through an interior
vertex of `πs` without lying on any directed cycle through `x`. -/
def IsCompatiblePath {V : Type*} (Gs : Digraph V) (x _ : V)
    (πf : List (V × ℤ)) (πs : List V) : Prop :=
  ∀ w ∈ πf.tail.dropLast, w.1 ∈ πs.tail.dropLast ∨ ∃ v ∈ πs.tail.dropLast,
    (∃ c, IsDirectedCycleThrough Gs v c ∧ w.1 ∈ c) ∧ ¬ ∃ c, IsDirectedCycleThrough Gs x c ∧ w.1 ∈ c

/-- Definitional unfolding of `IsCompatiblePath`. -/
theorem isCompatiblePath_def {V : Type*} (Gs : Digraph V) (x y : V)
    (πf : List (V × ℤ)) (πs : List V) : IsCompatiblePath Gs x y πf πs =
      (∀ w ∈ πf.tail.dropLast, w.1 ∈ πs.tail.dropLast ∨ ∃ v ∈ πs.tail.dropLast,
        (∃ c, IsDirectedCycleThrough Gs v c ∧ w.1 ∈ c) ∧
        ¬ ∃ c, IsDirectedCycleThrough Gs x c ∧ w.1 ∈ c) := by rfl

/-- Characterization of `IsCompatiblePath`. -/
@[simp, grind =] theorem isCompatiblePath_iff {V : Type*} {Gs : Digraph V} {x y : V}
    {πf : List (V × ℤ)} {πs : List V} : IsCompatiblePath Gs x y πf πs ↔
      (∀ w ∈ πf.tail.dropLast, w.1 ∈ πs.tail.dropLast ∨ ∃ v ∈ πs.tail.dropLast,
        (∃ c, IsDirectedCycleThrough Gs v c ∧ w.1 ∈ c) ∧
        ¬ ∃ c, IsDirectedCycleThrough Gs x c ∧ w.1 ∈ c) := .rfl

private lemma exists_first_past_in_signedWalk {U : Type*} {D : Digraph (U × ℤ)}
    (htemp : ∀ ⦃a b : U × ℤ⦄, D.Adj a b → a.2 ≤ b.2) {t₀ : ℤ} :
    ∀ {u v : U × ℤ} (w : D.SignedWalk u v), t₀ ≤ u.2 → (∃ z ∈ w.support, z.2 < t₀) →
      ∃ (prev z : U × ℤ) (p : D.SignedWalk u prev) (h : D.Adj z prev)
        (q : D.SignedWalk z v), t₀ ≤ prev.2 ∧ z.2 < t₀ ∧ w = p.append (.consBwd h q)
  | u, _, .nil, hu, ⟨z, hz, hlt⟩ => by
    rw [Digraph.SignedWalk.support_nil, List.mem_singleton] at hz; subst hz
    exact (not_le_of_gt hlt hu).elim
  | u, _, .consFwd h rest, hu, ⟨z, hz, hlt⟩ => by
    obtain ⟨prev, z', p, h', q, hp, hz', hEq⟩ := exists_first_past_in_signedWalk htemp rest
      (hu.trans (htemp h))
      ⟨z, (List.mem_cons.mp hz).resolve_left (fun heq ↦ not_le_of_gt hlt (heq ▸ hu)), hlt⟩
    exact ⟨prev, z', .consFwd h p, h', q, hp, hz', by simp [hEq]⟩
  | u, _, Digraph.SignedWalk.consBwd (v := m) h rest, hu, ⟨z, hz, hlt⟩ => by
    by_cases hm : m.2 < t₀
    · exact ⟨u, m, .nil, h, rest, hu, hm, rfl⟩
    · obtain ⟨prev, z', p, h', q, hp, hz', hEq⟩ := exists_first_past_in_signedWalk htemp rest
        (le_of_not_gt hm)
        ⟨z, (List.mem_cons.mp hz).resolve_left (fun heq ↦ not_le_of_gt hlt (heq ▸ hu)), hlt⟩
      exact ⟨prev, z', .consBwd h p, h', q, hp, hz', by simp [hEq]⟩

/-- Any non-ambiguous signed backdoor walk from `(x, t - γ)` to `(y, t)` in a candidate FTCG
contains a non-ambiguous vertex `v ∈ adjustmentSetA` (the first vertex with time `< t - γ`)
that blocks the walk individually and renders it inactive given `adjustmentSetA`, proven under
standard Lean axioms. -/
theorem property_one_non_ambiguous_blocked {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {Gf : FTCG V} {x y : V} {t : ℤ} {γ : ℕ}
    (hGf : IsCandidateFTCGOfSCG Gs γmax Gf)
    (w : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).SignedWalk (x, t - (γ : ℤ)) (y, t))
    (hna : ¬ IsAmbiguousPath x t γ w.support) :
    ∃ v : V × ℤ, v ∈ (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) ∧
      ¬ IsAmbiguousVertex Gs γmax x y t γ v ∧ ¬ w.IsActive {v} ∧
      ¬ w.IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) := by
  have hex : ∃ z ∈ w.support, z.2 < t - (γ : ℤ) := by by_contra h; push Not at h; exact hna h
  have htemp : ∀ ⦃a b : V × ℤ⦄, (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).Adj a b →
      a.2 ≤ b.2 := fun _ _ hab ↦ Gf.temporal_priority hab.2
  obtain ⟨prev, v, p, h, q, hprev, hvlt, hw⟩ := exists_first_past_in_signedWalk htemp w le_rfl hex
  have hlag : prev.2 - v.2 ≤ (γmax : ℤ) := (isCandidateFTCGOfSCG_iff.mp hGf).1 ▸ Gf.lag_le h.2
  have hvA : v ∈ (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) := by
    rw [Finset.mem_coe, mem_adjustmentSetA_iff]; exact ⟨by omega, hvlt.le, .inr hvlt⟩
  refine ⟨v, hvA, not_isAmbiguousVertex_of_lt hvlt, fun hact ↦ ?_, fun hact ↦ ?_⟩
  · exact (isActive_tail_of_append_consBwd p h q (by simpa [hw] using hact)).start_notMem rfl
  · exact (isActive_tail_of_append_consBwd p h q (by simpa [hw] using hact)).start_notMem hvA

end SectionFourDefs

/-! ### Section 3: Compatibility Counterexamples, Walk Structure, and Exclusions -/

section CompatibilityAndStructure

private def chainThreeSCG : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

private def chainThreeFTCG : FTCG (Fin 3) where
  graph := ⟨fun a b ↦
    (a.1 = 0 ∧ b.1 = 1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) ∨ (a.1 = 1 ∧ b.1 = 2 ∧ b.2 = a.2)⟩
  maxLag := 1
  acyclic := fun v hv ↦ by
    suffices h : ∀ {a b : Fin 3 × ℤ}, TransGen (fun a b : Fin 3 × ℤ ↦
        (a.1 = 0 ∧ b.1 = 1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) ∨ (a.1 = 1 ∧ b.1 = 2 ∧ b.2 = a.2)) a b →
        3 * a.2 + (a.1 : ℤ) < 3 * b.2 + (b.1 : ℤ) from lt_irrefl _ (h hv)
    intro a b hab; induction hab with
    | single h => rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2] <;> omega
    | tail _ h ih =>
      refine ih.trans ?_; rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2] <;> omega
  temporal_priority := by rintro u v t₁ t₂ (⟨_, _, h | h⟩ | ⟨_, _, h⟩) <;> omega
  lag_le := by rintro u v t₁ t₂ (⟨_, _, h | h⟩ | ⟨_, _, h⟩) <;> omega
  time_consistent := by
    intro u v t₁ t₂ δ; constructor <;> rintro (⟨h1, h2, h | h⟩ | ⟨h1, h2, h⟩) <;>
      first | exact .inl ⟨h1, h2, by omega⟩ | exact .inr ⟨h1, h2, by omega⟩

private def loopSinkSCG : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 2)

private def loopSinkFTCG : FTCG (Fin 3) where
  graph := ⟨fun a b ↦ (a.1 = 0 ∧ b.1 = 1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) ∨
    (a.1 = 1 ∧ b.1 = 2 ∧ b.2 = a.2) ∨ (a.1 = 2 ∧ b.1 = 2 ∧ b.2 = a.2 + 1)⟩
  maxLag := 1
  acyclic := fun v hv ↦ by
    suffices h : ∀ {a b : Fin 3 × ℤ}, TransGen (fun a b : Fin 3 × ℤ ↦
        (a.1 = 0 ∧ b.1 = 1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) ∨
        (a.1 = 1 ∧ b.1 = 2 ∧ b.2 = a.2) ∨ (a.1 = 2 ∧ b.1 = 2 ∧ b.2 = a.2 + 1)) a b →
        4 * a.2 + (a.1 : ℤ) < 4 * b.2 + (b.1 : ℤ) from lt_irrefl _ (h hv)
    intro a b hab; induction hab with
    | single h =>
      rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2] <;> omega
    | tail _ h ih =>
      refine ih.trans ?_
      rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2] <;> omega
  temporal_priority := by rintro u v t₁ t₂ (⟨_, _, h | h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  lag_le := by rintro u v t₁ t₂ (⟨_, _, h | h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  time_consistent := by
    intro u v t₁ t₂ δ; constructor <;>
      rintro (⟨h1, h2, h | h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩) <;>
      first | exact .inl ⟨h1, h2, by omega⟩ | exact .inr (.inl ⟨h1, h2, by omega⟩) |
        exact .inr (.inr ⟨h1, h2, by omega⟩)

private lemma chainThree_cand : IsCandidateFTCGOfSCG chainThreeSCG 1 chainThreeFTCG := by
  rw [isCandidateFTCGOfSCG_iff]; refine ⟨rfl, ?_⟩; ext u v
  simp only [derivedSCG_adj, chainThreeFTCG, chainThreeSCG]; constructor
  · rintro ⟨ℓ, _, (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)⟩ <;>
      [exact .inl ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, Nat.zero_le 1, .inl ⟨rfl, rfl, .inl rfl⟩⟩
    · exact ⟨0, Nat.zero_le 1, .inr ⟨rfl, rfl, rfl⟩⟩

private lemma loopSink_cand : IsCandidateFTCGOfSCG loopSinkSCG 1 loopSinkFTCG := by
  rw [isCandidateFTCGOfSCG_iff]; refine ⟨rfl, ?_⟩; ext u v
  simp only [derivedSCG_adj, loopSinkFTCG, loopSinkSCG]; constructor
  · rintro ⟨ℓ, _, (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)⟩ <;>
      [exact .inl ⟨rfl, rfl⟩; exact .inr (.inl ⟨rfl, rfl⟩); exact .inr (.inr ⟨rfl, rfl⟩)]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, Nat.zero_le 1, .inl ⟨rfl, rfl, .inl rfl⟩⟩
    · exact ⟨0, Nat.zero_le 1, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨1, le_rfl, .inr (.inr ⟨rfl, rfl, by simp⟩)⟩

private lemma no_backdoor_fin3 {G : Digraph (Fin 3)}
    (hin1 : ∀ u, G.Adj u 1 → u = 0) (hnbr0 : ∀ v, G.Adj 0 v ∨ G.Adj v 0 → v = 1) :
    ¬ ∃ πs : List (Fin 3), IsBackdoorPath G 1 2 πs := by
  rintro ⟨πs, hbd⟩; rw [isBackdoorPath_iff, isVertexPath_iff] at hbd
  rcases hbd with ⟨⟨hnd, _, hlast, hch⟩, u, l', rfl, hu1⟩; obtain rfl := hin1 u hu1
  cases l' with | nil => simp at hlast | cons v _ =>
    obtain rfl : v = 1 := hnbr0 v (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    simp at hnd

private lemma chainThree_no_cycle :
    ¬ HasCycleGtThrough (chainThreeSCG.induce {v | v ≠ 2}) ⟨1, by decide⟩ := by
  rw [hasCycleGtThrough_iff_exists_ne_transGen]; rintro ⟨w, _, h1w, hw1⟩
  have hlt : ∀ {a b : {v : Fin 3 // v ≠ 2}},
      TransGen (chainThreeSCG.induce {v | v ≠ 2}).Adj a b → a.1.val < b.1.val := by
    intro a b hab; induction hab with
    | single h => rcases Digraph.induce_adj.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    | tail _ h ih =>
      refine ih.trans ?_; rcases Digraph.induce_adj.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  exact lt_irrefl _ (hlt (h1w.trans hw1))

private lemma chainThree_no_bd : ¬ ∃ πs : List (Fin 3), IsBackdoorPath chainThreeSCG 1 2 πs :=
  no_backdoor_fin3
    (fun u h ↦ by rcases h with ⟨rfl, _⟩ | ⟨_, h21⟩ <;> first | rfl | exact absurd h21 (by decide))
    (fun v h ↦ by rcases h with (⟨_, rfl⟩ | ⟨h01, _⟩) | (⟨_, h10⟩ | ⟨_, h10⟩) <;>
      first | rfl | exact absurd h01 (by decide) | exact absurd h10 (by decide))

/-- Non-vacuity witness showing that all standing hypotheses of the SCG compatibility property
are jointly inhabited on `0 → 1 → 2`, proven under standard Lean axioms. -/
theorem property_two_standing_nonvacuous :
    ∃ (Gs : Digraph (Fin 3)) (Gf : FTCG (Fin 3)) (x y : Fin 3) (γ γmax : ℕ) (hxy : x ≠ y),
      IsCandidateFTCGOfSCG Gs γmax Gf ∧ x ∈ ancSet Gs y ∧
      (γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩) ∧
      ¬ ∃ πs : List (Fin 3), IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x :=
  ⟨chainThreeSCG, chainThreeFTCG, 1, 2, 1, 1, by decide, chainThree_cand,
    mem_ancSet_iff.mpr (.single (.inr ⟨rfl, rfl⟩)), .inr chainThree_no_cycle,
    fun ⟨πs, hbd, _⟩ ↦ chainThree_no_bd ⟨πs, hbd⟩⟩

/-- Explicit lag-`1` counterexample (under standard Lean axioms only) refuting the literal SCG
compatibility implication on `0 → 1 → 2`. -/
theorem property_two_literal_false_lag_one (t : ℤ) :
    ∃ (Gs : Digraph (Fin 3)) (Gf : FTCG (Fin 3)) (x y : Fin 3) (γmax : ℕ) (hxy : x ≠ y)
      (πf : List (Fin 3 × ℤ)),
      IsCandidateFTCGOfSCG Gs γmax Gf ∧ x ∈ ancSet Gs y ∧
      ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧
      (¬ ∃ πs : List (Fin 3), IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧
      IsBackdoorPath Gf.graph (x, t - (1 : ℕ)) (y, t) πf ∧
      IsSigmaActiveEmpty Gf.graph πf ∧ IsAmbiguousPath x t 1 πf ∧
      ¬ ∃ πs : List (Fin 3), IsBackdoorPath Gs x y πs ∧ IsCompatiblePath Gs x y πf πs := by
  let πf : List (Fin 3 × ℤ) := [(1, t - 1), (0, t - 1), (1, t), (2, t)]
  refine ⟨chainThreeSCG, chainThreeFTCG, 1, 2, 1, by decide, πf, chainThree_cand,
    mem_ancSet_iff.mpr (.single (.inr ⟨rfl, rfl⟩)), chainThree_no_cycle,
    fun ⟨πs, hbd, _⟩ ↦ chainThree_no_bd ⟨πs, hbd⟩, ?_, ?_, ?_,
    fun ⟨πs, hbd, _⟩ ↦ chainThree_no_bd ⟨πs, hbd⟩⟩
  · simp only [Nat.cast_one]; rw [isBackdoorPath_iff, isVertexPath_iff]
    have e01 : chainThreeFTCG.graph.Adj (0, t - 1) (1, t - 1) := .inl ⟨rfl, rfl, .inl rfl⟩
    have e01' : chainThreeFTCG.graph.Adj (0, t - 1) (1, t) := .inl ⟨rfl, rfl, .inr (by omega)⟩
    have e12 : chainThreeFTCG.graph.Adj (1, t) (2, t) := .inr ⟨rfl, rfl, rfl⟩
    refine ⟨⟨by simp [πf], rfl, rfl, ?_⟩, (0, t - 1), [(1, t), (2, t)], rfl, e01⟩
    exact List.isChain_cons_cons.mpr ⟨.inr e01, List.isChain_cons_cons.mpr ⟨.inl e01',
      List.isChain_cons_cons.mpr ⟨.inl e12, List.isChain_singleton _⟩⟩⟩
  · rw [isSigmaActiveEmpty_iff, isSigmaBlockedEmpty_iff]
    rintro ⟨i, hi, _, h2, _, h4⟩
    rcases (show i = 0 ∨ i = 1 by simp [πf] at hi; omega) with rfl | rfl
    · exact h2 (.inl ⟨rfl, rfl, .inl rfl⟩)
    · exact h4 (.inr ⟨rfl, rfl, rfl⟩)
  · simp [isAmbiguousPath_iff, πf]

/-- Explicit lag-`0` counterexample (under standard Lean axioms only) refuting the literal SCG
compatibility implication on `0 → 1 → 2 → 2`. -/
theorem property_two_literal_false_lag_zero (t : ℤ) :
    ∃ (Gs : Digraph (Fin 3)) (Gf : FTCG (Fin 3)) (x y : Fin 3) (γ γmax : ℕ) (hxy : x ≠ y)
      (πf : List (Fin 3 × ℤ)),
      γ = 0 ∧ IsCandidateFTCGOfSCG Gs γmax Gf ∧ x ∈ ancSet Gs y ∧
      (γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩) ∧
      (¬ ∃ πs : List (Fin 3), IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧
      IsBackdoorPath Gf.graph (x, t - (γ : ℤ)) (y, t) πf ∧
      IsAmbiguousPath x t γ πf ∧
      ¬ ∃ πs : List (Fin 3), IsBackdoorPath Gs x y πs ∧ IsCompatiblePath Gs x y πf πs := by
  let πf : List (Fin 3 × ℤ) := [(1, t), (0, t), (1, t + 1), (2, t + 1), (2, t)]
  have hnbd : ¬ ∃ πs : List (Fin 3), IsBackdoorPath loopSinkSCG 1 2 πs :=
    no_backdoor_fin3
      (fun u h ↦ by rcases h with ⟨rfl, _⟩ | ⟨_, h21⟩ | ⟨_, h21⟩ <;>
        first | rfl | exact absurd h21 (by decide))
      (fun v h ↦ by rcases h with (⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩) |
        (⟨_, h10⟩ | ⟨_, h10⟩ | ⟨_, h10⟩) <;>
        first | rfl | exact absurd h01 (by decide) | exact absurd h02 (by decide) |
          exact absurd h10 (by decide))
  refine ⟨loopSinkSCG, loopSinkFTCG, 1, 2, 0, 1, by decide, πf, rfl, loopSink_cand,
    mem_ancSet_iff.mpr (.single (.inr (.inl ⟨rfl, rfl⟩))), .inl rfl,
    fun ⟨πs, hbd, _⟩ ↦ hnbd ⟨πs, hbd⟩, ?_, ?_, fun ⟨πs, hbd, _⟩ ↦ hnbd ⟨πs, hbd⟩⟩
  · simp only [Nat.cast_zero, sub_zero]; rw [isBackdoorPath_iff, isVertexPath_iff]
    have e01 : loopSinkFTCG.graph.Adj (0, t) (1, t) := .inl ⟨rfl, rfl, .inl rfl⟩
    have e01' : loopSinkFTCG.graph.Adj (0, t) (1, t + 1) := .inl ⟨rfl, rfl, .inr rfl⟩
    have e12 : loopSinkFTCG.graph.Adj (1, t + 1) (2, t + 1) := .inr (.inl ⟨rfl, rfl, rfl⟩)
    have e22 : loopSinkFTCG.graph.Adj (2, t) (2, t + 1) := .inr (.inr ⟨rfl, rfl, rfl⟩)
    refine ⟨⟨by simp [πf], rfl, rfl, ?_⟩, (0, t), [(1, t + 1), (2, t + 1), (2, t)],
      rfl, e01⟩
    exact List.isChain_cons_cons.mpr ⟨.inr e01, List.isChain_cons_cons.mpr ⟨.inl e01',
      List.isChain_cons_cons.mpr ⟨.inl e12,
        List.isChain_cons_cons.mpr ⟨.inr e22, List.isChain_singleton _⟩⟩⟩⟩
  · simp [isAmbiguousPath_iff, πf]

private def isAllBwd {U : Type*} {D : Digraph U} : ∀ {u v : U}, D.SignedWalk u v → Prop
  | _, _, .nil => True
  | _, _, .consBwd _ r => isAllBwd r
  | _, _, .consFwd _ _ => False

private def isAllFwd {U : Type*} {D : Digraph U} : ∀ {u v : U}, D.SignedWalk u v → Prop
  | _, _, .nil => True
  | _, _, .consFwd _ r => isAllFwd r
  | _, _, .consBwd _ _ => False

private lemma mem_support_append {U : Type*} {D : Digraph U} :
    ∀ {a b c : U} (p : D.SignedWalk a b) (q : D.SignedWalk b c) {z : U},
      z ∈ (p.append q).support → z ∈ p.support ∨ z ∈ q.support
  | _, _, _, .nil, _, _, hz => .inr hz
  | a, _, _, .consFwd _ r, q, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact .inl List.mem_cons_self
    · exact (mem_support_append r q hzr).imp (List.mem_cons_of_mem a) id
  | a, _, _, .consBwd _ r, q, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact .inl List.mem_cons_self
    · exact (mem_support_append r q hzr).imp (List.mem_cons_of_mem a) id

private lemma isActive_empty_of_isAllFwd {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v), isAllFwd w → w.IsActive ∅
  | _, _, .nil, _ => by simp
  | _, _, .consFwd _ r, hf => by
    cases r with
    | nil => simp
    | consFwd h₂ r₂ => exact ⟨by simp, isActive_empty_of_isAllFwd (.consFwd h₂ r₂) hf⟩
    | consBwd _ _ => exact hf.elim

private lemma isActive_empty_of_isAllBwd_append_isAllFwd {U : Type*} {D : Digraph U} :
    ∀ {a b c : U} (p : D.SignedWalk a b) (q : D.SignedWalk b c),
      isAllBwd p → isAllFwd q → (p.append q).IsActive ∅
  | _, _, _, .nil, q, _, hq => isActive_empty_of_isAllFwd q hq
  | _, _, _, .consBwd _ r, q, hp, hq =>
    ⟨by simp, isActive_empty_of_isAllBwd_append_isAllFwd r q hp hq⟩

private lemma isAllFwd_mem_reachable {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v), isAllFwd w →
      ∀ z ∈ w.support, ReflTransGen D.Adj u z ∧ ReflTransGen D.Adj z v
  | _, _, .nil, _, z, hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨.refl, .refl⟩
  | u, _, .consFwd h rest, hf, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact ⟨.refl, .head h (isAllFwd_mem_reachable rest hf _ rest.start_mem_support).2⟩
    · obtain ⟨h1, h2⟩ := isAllFwd_mem_reachable rest hf z hzr; exact ⟨.head h h1, h2⟩

private lemma scg_adj_of_ftcg_adj {V : Type*} {Gs : Digraph V} {Gf : FTCG V}
    (hscg : derivedSCG Gf = Gs) {a b : V × ℤ} (h : Gf.graph.Adj a b) : Gs.Adj a.1 b.1 := by
  obtain ⟨ℓ, hle, _, hadj⟩ := Gf.exists_lag_of_adj h
  exact hscg ▸ (derivedSCG_adj Gf a.1 b.1).mpr ⟨ℓ, hle, hadj⟩

private lemma isAllFwd_of_consFwd_active_ambiguous {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {Gf : FTCG V} (hscg : derivedSCG Gf = Gs) {x y : V} {t : ℤ} {γ : ℕ}
    {S : Set (V × ℤ)} :
    ∀ {u m : V × ℤ} (h : (Gf.graph.deleteOutEdges S).Adj u m)
      (rest : (Gf.graph.deleteOutEdges S).SignedWalk m (y, t)),
      (Digraph.SignedWalk.consFwd h rest).IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) →
      (∀ v ∈ (Digraph.SignedWalk.consFwd h rest).support, t - (γ : ℤ) ≤ v.2) →
      u.1 ∈ descSet Gs x →
      isAllFwd (Digraph.SignedWalk.consFwd h rest) ∧
        ∀ v ∈ (Digraph.SignedWalk.consFwd h rest).support, v.1 ∈ descSet Gs x
  | u, m, h, rest, hr_act, hr_amb, hu => by
    have hm_desc : m.1 ∈ descSet Gs x := mem_descSet_iff.mpr
      ((mem_descSet_iff.mp hu).tail (scg_adj_of_ftcg_adj hscg h.2))
    cases rest with
    | nil =>
      refine ⟨trivial, fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hu
      · obtain rfl := List.mem_singleton.mp hv'; exact hm_desc
    | consFwd h₂ r₂ =>
      have hr2_amb : ∀ v ∈ (Digraph.SignedWalk.consFwd h₂ r₂).support, t - (γ : ℤ) ≤ v.2 :=
        fun v hv ↦ hr_amb v (List.mem_cons_of_mem u hv)
      obtain ⟨hf, hdesc⟩ := isAllFwd_of_consFwd_active_ambiguous hscg (x := x) (t := t) (γ := γ)
        h₂ r₂ hr_act.2 hr2_amb hm_desc
      exact ⟨hf, fun v hv ↦ (List.mem_cons.mp hv).elim (fun hve ↦ hve ▸ hu) (hdesc v)⟩
    | consBwd h₂ r₂ =>
      obtain ⟨d, hdA, hmd⟩ := Digraph.mem_ancestorSet_iff.mp hr_act.2.1
      have hmd' : ReflTransGen Gf.graph.Adj m d :=
        ReflTransGen.mono (fun _ _ hadj ↦ hadj.2) _ _ hmd
      have hm_le := Gf.reachable_temporal hmd'
      have hm_amb : t - (γ : ℤ) ≤ m.2 := hr_amb m (List.mem_cons_of_mem u List.mem_cons_self)
      rw [Finset.mem_coe, mem_adjustmentSetA_iff] at hdA
      have hd_nd : d.1 ∉ descSet Gs x := hdA.2.2.resolve_right (by omega)
      exact (hd_nd (mem_descSet_iff.mpr
        ((mem_descSet_iff.mp hm_desc).trans (hscg ▸ Gf.descendant_proj hmd')))).elim

private lemma active_ambiguous_bwd_fwd_split {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {Gf : FTCG V} (hscg : derivedSCG Gf = Gs) {x y : V} {t : ℤ} {γ : ℕ}
    {S : Set (V × ℤ)} :
    ∀ {u : V × ℤ} (r : (Gf.graph.deleteOutEdges S).SignedWalk u (y, t)),
      r.IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) →
      (∀ v ∈ r.support, t - (γ : ℤ) ≤ v.2) → u.2 ≤ t - (γ : ℤ) → u.1 ∈ descSet Gs x →
      ∃ (uk : V × ℤ) (bwd : (Gf.graph.deleteOutEdges S).SignedWalk u uk)
        (fwd : (Gf.graph.deleteOutEdges S).SignedWalk uk (y, t)),
        bwd.append fwd = r ∧ isAllBwd bwd ∧ isAllFwd fwd ∧
        (∀ v ∈ bwd.support, v.2 = t - (γ : ℤ)) ∧ (∀ v ∈ r.support, v.1 ∈ descSet Gs x)
  | _, .nil, _, hr_amb, hu_t, hu_d =>
    ⟨(y, t), .nil, .nil, rfl, trivial, trivial, fun v hv ↦ by
      obtain rfl := List.mem_singleton.mp hv
      exact le_antisymm hu_t (hr_amb _ List.mem_cons_self),
      fun v hv ↦ (List.mem_singleton.mp hv).symm ▸ hu_d⟩
  | u, .consFwd h rest, hr_act, hr_amb, hu_t, hu_d => by
    obtain ⟨hf, hd⟩ := isAllFwd_of_consFwd_active_ambiguous hscg (x := x) (t := t) (γ := γ)
      h rest hr_act hr_amb hu_d
    exact ⟨u, .nil, .consFwd h rest, rfl, trivial, hf, fun v hv ↦ by
      obtain rfl := List.mem_singleton.mp hv
      exact le_antisymm hu_t (hr_amb v List.mem_cons_self), hd⟩
  | _, Digraph.SignedWalk.consBwd (u := u) (v := m) h rest, hr_act, hr_amb, hu_t, hu_d => by
    have hm_le : m.2 ≤ t - (γ : ℤ) := (Gf.temporal_priority h.2).trans hu_t
    have hm_ge : t - (γ : ℤ) ≤ m.2 := hr_amb m (List.mem_cons_of_mem u rest.start_mem_support)
    have hm_eq : m.2 = t - (γ : ℤ) := le_antisymm hm_le hm_ge
    have hm_desc : m.1 ∈ descSet Gs x := by
      by_contra hm_nd
      exact hr_act.2.start_notMem (Finset.mem_coe.mpr (mem_adjustmentSetA_iff.mpr
        ⟨by omega, hm_eq.le, .inl hm_nd⟩))
    obtain ⟨uk, bwd, fwd, happ, hb, hf, hbt, hd⟩ := active_ambiguous_bwd_fwd_split hscg rest
      hr_act.2 (fun v hv ↦ hr_amb v (List.mem_cons_of_mem u hv)) hm_le hm_desc
    refine ⟨uk, .consBwd h bwd, fwd, by simp [happ], hb, hf, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact le_antisymm hu_t (hr_amb v List.mem_cons_self)
      · exact hbt v hv'
    · rcases List.mem_cons.mp hv with rfl | hv'; exacts [hu_d, hd v hv']

private lemma exists_isDirectedPathFromTo_of_reflTransGen {V : Type*} {G : Digraph V} {a b : V}
    (h : ReflTransGen G.Adj a b) : ∃ P : List V, G.IsDirectedPathFromTo P a b := by
  classical
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], G.isDirectedPath_singleton b, rfl, rfl⟩
  | @head u c huc _ ih =>
    obtain ⟨P, hP⟩ := ih
    by_cases hu : u ∈ P
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      refine ⟨P.drop i, hP.1.drop hi, by rw [List.drop_eq_getElem_cons hi]; rfl, ?_⟩
      rw [← List.getLast?_append_of_ne_nil (P.take i) (by simp; omega), List.take_append_drop]
      exact hP.2.2
    · refine ⟨u :: P, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hP.1.nodup⟩, ?_⟩, rfl,
        by rw [List.getLast?_cons_of_ne_nil hP.1.ne_nil]; exact hP.2.2⟩
      rcases P with _ | ⟨p₀, ps⟩; · exact (hP.1.ne_nil rfl).elim
      have hp₀ : p₀ = c := (by simpa using hP.2.1); subst p₀
      exact List.isChain_cons_cons.mpr ⟨huc, hP.1.isChain⟩

private lemma exists_split_first_mem {α : Type*} (S : α → Prop) :
    ∀ (L : List α), (∃ z ∈ L, S z) →
      ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ (∀ u ∈ L₁, ¬ S u) ∧ S z
  | [], ⟨_, hm, _⟩ => (List.not_mem_nil hm).elim
  | a :: t, ⟨z, hz, hSz⟩ => by
    classical by_cases ha : S a
    · exact ⟨[], a, t, rfl, fun _ hm ↦ (List.not_mem_nil hm).elim, ha⟩
    · obtain ⟨L₁, z', L₂, rfl, hL₁, hSz'⟩ := exists_split_first_mem S t
        ⟨z, (List.mem_cons.mp hz).resolve_left (fun hza ↦ ha (hza ▸ hSz)), hSz⟩
      exact ⟨a :: L₁, z', L₂, rfl,
        fun u hu ↦ (List.mem_cons.mp hu).elim (fun hua ↦ hua ▸ ha) (hL₁ u), hSz'⟩

private lemma reflTransGen_induce_of_isDirectedPath {V : Type*} {G : Digraph V} {S : Set V}
    {P : List V} (hP : G.IsDirectedPath P) (hPS : ∀ v ∈ P, v ∈ S) {a b : V}
    (ha : P.head? = some a) (hb : P.getLast? = some b) :
    ReflTransGen (G.induce S).Adj ⟨a, hPS a (List.mem_of_head? ha)⟩
      ⟨b, hPS b (List.mem_of_getLast? hb)⟩ := by
  have hsub : ∀ {L : List V} (hL : L ≠ []), L.IsChain G.Adj → (hLS : ∀ v ∈ L, v ∈ S) →
      ReflTransGen (G.induce S).Adj ⟨L.head hL, hLS (L.head hL) (List.head_mem hL)⟩
        ⟨L.getLast hL, hLS (L.getLast hL) (List.getLast_mem hL)⟩ := by
    intro L hL hch hLS; induction L with
    | nil => exact (hL rfl).elim
    | cons u t ih => cases t with
      | nil => exact .refl
      | cons v r =>
        obtain ⟨huv, hvr⟩ := List.isChain_cons_cons.mp hch
        simpa using ReflTransGen.head
          (a := ⟨u, hLS u List.mem_cons_self⟩)
          (b := ⟨v, hLS v (List.mem_cons_of_mem u List.mem_cons_self)⟩)
          (Digraph.induce_adj.mpr huv)
          (ih (List.cons_ne_nil v r) hvr fun z hz ↦ hLS z (List.mem_cons_of_mem u hz))
  have ha' : P.head hP.ne_nil = a := by simpa [List.head?_eq_some_head hP.ne_nil] using ha
  have hb' : P.getLast hP.ne_nil = b := by
    simpa [List.getLast?_eq_some_getLast hP.ne_nil] using hb
  have hr := hsub hP.ne_nil hP.isChain hPS; subst ha' hb'; exact hr

private lemma isDirectedPathFromTo_suffix_of_mem {V : Type*} {G : Digraph V} {P : List V}
    {u v w : V} (hP : G.IsDirectedPathFromTo P u v) (hw : w ∈ P) :
    ∃ Q : List V, G.IsDirectedPathFromTo Q w v ∧ Q ⊆ P ∧ (w ≠ u → u ∉ Q) := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  refine ⟨P.drop i, ⟨hP.1.drop hi, by rw [List.drop_eq_getElem_cons hi]; rfl, ?_⟩,
    fun z hz ↦ List.mem_of_mem_drop hz, fun hne hmem ↦ ?_⟩
  · rw [← List.getLast?_append_of_ne_nil (P.take i) (by simp; omega), List.take_append_drop]
    exact hP.2.2
  · have hu : P[0]'hP.1.length_pos = u := by
      have := hP.2.1; rw [List.head?_eq_some_head hP.1.ne_nil, List.head_eq_getElem] at this
      exact Option.some.inj this
    cases i with
    | zero => exact hne hu
    | succ k =>
      obtain ⟨j, hj, hju⟩ := List.getElem_of_mem (hu ▸ hmem)
      rw [List.getElem_drop] at hju
      have := hP.1.nodup.getElem_inj_iff.mp hju; omega

private lemma isDirectedPathFromTo_prefix_of_mem {V : Type*} {G : Digraph V} {P : List V}
    {u v w : V} (hP : G.IsDirectedPathFromTo P u v) (hw : w ∈ P) :
    ∃ Q : List V, G.IsDirectedPathFromTo Q u w ∧ Q ⊆ P ∧ (w ≠ v → v ∉ Q) := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  refine ⟨P.take (i + 1), ⟨hP.1.take (Nat.succ_pos i), ?_, ?_⟩,
    fun z hz ↦ List.mem_of_mem_take hz, fun hne hmem ↦ ?_⟩
  · rcases P with _ | ⟨a, t⟩; · exact (hP.1.ne_nil rfl).elim
    simpa using hP.2.1
  · have hnt : P.take (i + 1) ≠ [] := by simp [hP.1.ne_nil]
    rw [List.getLast?_eq_some_getLast hnt, List.getLast_take]; simp [hi]
  · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
    have hlt : j < P.length := by have := List.length_take (i := i + 1) (l := P); omega
    have hjv' : P[j]'hlt = P[P.length - 1]'(by have := hP.1.length_pos; omega) := by
      have hv : P[P.length - 1]'(by have := hP.1.length_pos; omega) = v := by
        have := hP.2.2; rw [List.getLast?_eq_some_getLast hP.1.ne_nil,
          List.getLast_eq_getElem] at this
        exact Option.some.inj this
      rw [hv, ← hjv, List.getElem_take]
    have hjeq := hP.1.nodup.getElem_inj_iff.mp hjv'
    have hji : j < i + 1 := by have := List.length_take (i := i + 1) (l := P); omega
    have hi_end : i = P.length - 1 := by omega
    apply hne; subst hi_end
    have := hP.2.2; rw [List.getLast?_eq_some_getLast hP.1.ne_nil, List.getLast_eq_getElem] at this
    exact Option.some.inj this

private lemma descSet_of_isDirectedPathFromTo {V : Type*} {G : Digraph V} {x u : V} {P : List V}
    (hP : G.IsDirectedPathFromTo P x u) : ∀ v ∈ P, v ∈ descSet G x := by
  intro v hv; obtain ⟨Q, hQ, _⟩ := isDirectedPathFromTo_prefix_of_mem hP hv
  rw [mem_descSet_iff]
  have hsub : ∀ {L : List V} (hL : L ≠ []), L.IsChain G.Adj →
      ReflTransGen G.Adj (L.head hL) (L.getLast hL) := by
    intro L hL hch; induction L with
    | nil => exact (hL rfl).elim
    | cons a t ih => cases t with
      | nil => exact .refl
      | cons b r =>
        obtain ⟨hab, hbr⟩ := List.isChain_cons_cons.mp hch
        exact .head hab (ih (List.cons_ne_nil b r) hbr)
  have h0 : Q.head hQ.1.ne_nil = x := by
    simpa [List.head?_eq_some_head hQ.1.ne_nil] using hQ.2.1
  have h1 : Q.getLast hQ.1.ne_nil = v := by
    simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil] using hQ.2.2
  simpa [h0, h1] using hsub hQ.1.ne_nil hQ.1.isChain

private lemma mem_support_append_left {U : Type*} {D : Digraph U} :
    ∀ {a b c : U} (p : D.SignedWalk a b) (q : D.SignedWalk b c) {z : U},
      z ∈ p.support → z ∈ (p.append q).support
  | _, _, _, .nil, q, _, hz => (List.mem_singleton.mp hz) ▸ q.start_mem_support
  | a, _, _, .consFwd _ r, q, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_support_append_left r q hzr)
  | a, _, _, .consBwd _ r, q, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_support_append_left r q hzr)

private lemma bwd_induce_descSet {V : Type*} {Gs : Digraph V} {Gf : FTCG V}
    (hscg : derivedSCG Gf = Gs) {x : V} {S : Set (V × ℤ)} :
    ∀ {a c : V × ℤ} (b : (Gf.graph.deleteOutEdges S).SignedWalk a c),
      isAllBwd b → (∀ v ∈ b.support, v.1 ∈ descSet Gs x) →
      ∃ (ha : a.1 ∈ descSet Gs x) (hc : c.1 ∈ descSet Gs x),
        ReflTransGen (Gs.induce (descSet Gs x)).Adj ⟨c.1, hc⟩ ⟨a.1, ha⟩
  | a, _, .nil, _, hdesc => ⟨hdesc a List.mem_cons_self, hdesc a List.mem_cons_self, .refl⟩
  | a, _, .consBwd h rest, hb, hdesc => by
    obtain ⟨_, hc, hr⟩ := bwd_induce_descSet hscg rest hb
      fun v hv ↦ hdesc v (List.mem_cons_of_mem a hv)
    exact ⟨hdesc a List.mem_cons_self, hc,
      hr.tail (Digraph.induce_adj.mpr (scg_adj_of_ftcg_adj hscg h.2))⟩

private lemma bwd_split_y {V : Type*} {Gs : Digraph V} {Gf : FTCG V} (hscg : derivedSCG Gf = Gs)
    {x y : V} (hy : y ∈ descSet Gs x) {S : Set (V × ℤ)} :
    ∀ {a c : V × ℤ} (b : (Gf.graph.deleteOutEdges S).SignedWalk a c),
      isAllBwd b → (hdesc : ∀ v ∈ b.support, v.1 ∈ descSet Gs x) → (ha : a.1 ≠ y) →
      ReflTransGen (Gs.induce (descSet Gs x)).Adj ⟨y, hy⟩ ⟨a.1, hdesc a b.start_mem_support⟩ ∨
        ∃ hc : c.1 ≠ y, ReflTransGen (Gs.induce {v | v ≠ y}).Adj ⟨c.1, hc⟩ ⟨a.1, ha⟩
  | a, _, .nil, _, _, ha => .inr ⟨ha, .refl⟩
  | _, _, Digraph.SignedWalk.consBwd (u := a) (v := m) h rest, hb, hdesc, ha => by
    have hrest_desc : ∀ v ∈ rest.support, v.1 ∈ descSet Gs x :=
      fun v hv ↦ hdesc v (List.mem_cons_of_mem a hv)
    by_cases hm : m.1 = y
    · exact .inl (.single (Digraph.induce_adj.mpr (hm ▸ scg_adj_of_ftcg_adj hscg h.2)))
    · rcases bwd_split_y hscg hy rest hb hrest_desc hm with hy_m | ⟨hc, hcm⟩
      · exact .inl (hy_m.tail (Digraph.induce_adj.mpr (scg_adj_of_ftcg_adj hscg h.2)))
      · exact .inr ⟨hc, hcm.tail (Digraph.induce_adj.mpr (scg_adj_of_ftcg_adj hscg h.2))⟩

private lemma transGen_of_reflTransGen_ne {α : Type*} {R : α → α → Prop} {a b : α}
    (hne : a ≠ b) (h : ReflTransGen R a b) : TransGen R a b :=
  (ReflTransGen.cases_head h).elim (fun heq ↦ (hne heq).elim) fun ⟨_, h1, h2⟩ ↦ .head' h1 h2

private lemma exists_backdoor_of_y_to_v1 {V : Type*} {Gs : Digraph V} {x y v₁ : V}
    {hy : y ∈ descSet Gs x} {hv : v₁ ∈ descSet Gs x}
    (hxy : x ≠ y) (hvy : v₁ ≠ y) (hvx_ne : v₁ ≠ x) (hvx : Gs.Adj v₁ x)
    (hcyc : ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hyv : ReflTransGen (Gs.induce (descSet Gs x)).Adj ⟨y, hy⟩ ⟨v₁, hv⟩) :
    ∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
      (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ 2 < πs.length := by
  obtain ⟨Q, hQ⟩ := exists_isDirectedPathFromTo_of_reflTransGen hyv
  let Qv := Q.map Subtype.val
  have hQv : Gs.IsDirectedPathFromTo Qv y v₁ := hQ.map_subtypeVal
  have hQv_desc : ∀ z ∈ Qv, z ∈ descSet Gs x := by
    rintro z hz; obtain ⟨⟨z', hz'⟩, _, rfl⟩ := List.mem_map.mp hz; exact hz'
  have hx_notMem : x ∉ Qv := by
    intro hxQ
    obtain ⟨R, hR, _, hRy⟩ := isDirectedPathFromTo_suffix_of_mem hQv hxQ
    exact hcyc (hasCycleGtThrough_iff_exists_ne_transGen.mpr ⟨⟨v₁, hvy⟩,
      fun h ↦ hvx_ne (congrArg Subtype.val h),
      transGen_of_reflTransGen_ne (fun h ↦ hvx_ne (congrArg Subtype.val h).symm)
        (reflTransGen_induce_of_isDirectedPath (S := {v | v ≠ y}) hR.1
          (fun w hw hwy ↦ hRy hxy (hwy ▸ hw)) hR.2.1 hR.2.2),
      .single (Digraph.induce_adj.mpr hvx)⟩)
  let Qx := Qv ++ [x]
  have hQx_nd : Qx.Nodup := List.nodup_append.mpr
    ⟨hQv.1.nodup, List.nodup_singleton x, fun a ha b hb ↦ by
      obtain rfl := List.mem_singleton.mp hb; exact fun hax ↦ hx_notMem (hax ▸ ha)⟩
  have hQx_ch : Qx.IsChain Gs.Adj := by
    refine List.isChain_append.mpr ⟨hQv.1.isChain, List.isChain_singleton x, ?_⟩
    intro a ha b hb; obtain rfl := Option.some.inj hb
    exact (Option.some.inj (ha.symm.trans hQv.2.2)) ▸ hvx
  let πs := Qx.reverse
  have hπs_nd : πs.Nodup := List.nodup_reverse.mpr hQx_nd
  have hπs_ch_bwd : πs.IsChain (fun a b ↦ Gs.Adj b a) := by
    simpa [πs] using List.isChain_reverse.mpr hQx_ch
  have hπs_len : 2 < πs.length := by
    have h2 : 2 ≤ Qv.length := by
      rcases Qv with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact (hQv.1.ne_nil rfl).elim
      · have hy' : a = y := by simpa using hQv.2.1
        have hv' : a = v₁ := by simpa using hQv.2.2
        exact (hvy (hv'.symm.trans hy')).elim
      · simp
    simp [πs, Qx]; omega
  refine ⟨πs, ?_, ?_, ?_, hπs_len⟩
  · rw [isBackdoorPath_iff, isVertexPath_iff]
    have hlast_Qx : Qx.getLast? = some x := List.getLast?_concat
    have hhead_Qx : Qx.head? = some y := by
      rcases Qv with _ | ⟨a, t⟩; · exact (hQv.1.ne_nil rfl).elim
      simpa [Qx] using hQv.2.1
    refine ⟨⟨hπs_nd, by simpa [πs, List.head?_reverse] using hlast_Qx,
      by simpa [πs, List.getLast?_reverse] using hhead_Qx,
      hπs_ch_bwd.imp fun _ _ h ↦ .inr h⟩, ?_⟩
    rcases hπ : πs with _ | ⟨p0, _ | ⟨p1, pt⟩⟩
    · simp [πs, Qx] at hπ
    · have h1 : πs.length = 1 := by simp [hπ]
      exact absurd hπs_len (by omega)
    · have hp0 : p0 = x := by
        have := (by simpa [πs, List.head?_reverse] using hlast_Qx : πs.head? = some x)
        simpa [hπ] using this
      rcases hp0.symm with rfl
      have hch' : (x :: p1 :: pt).IsChain (fun a b ↦ Gs.Adj b a) := hπ ▸ hπs_ch_bwd
      exact ⟨p1, pt, rfl, (List.isChain_cons_cons.mp hch').1⟩
  · rw [isSigmaActiveEmpty_iff, isSigmaBlockedEmpty_iff]
    rintro ⟨i, hi, _, h2, _, _⟩
    exact h2 ((List.isChain_iff_getElem.mp hπs_ch_bwd) i (by omega))
  · intro z hz
    have hzQx : z ∈ Qx :=
      List.mem_reverse.mp (List.mem_of_mem_tail (List.mem_of_mem_dropLast hz))
    rcases List.mem_append.mp hzQx with hzQv | hzx
    · exact hQv_desc z hzQv
    · obtain rfl := List.mem_singleton.mp hzx; exact mem_descSet_iff.mpr .refl

private lemma exists_cycle_of_two_paths {V : Type*} {G : Digraph V} {y z : V} (hyz : y ≠ z)
    {P Q : List V} (hP : G.IsDirectedPathFromTo P y z) (hQ : G.IsDirectedPathFromTo Q z y) :
    ∃ C : List V, IsDirectedCycleThrough G y C ∧ ∃ w ∈ C, w ≠ y ∧ w ∈ P.tail ∧ w ∈ Q.dropLast := by
  classical
  rcases P with _ | ⟨p₀, Pt⟩; · exact (hP.1.ne_nil rfl).elim
  have hp₀ : p₀ = y := (by simpa using hP.2.1); subst p₀
  have hQl : Q.getLast hQ.1.ne_nil = y := by
    simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil] using hQ.2.2
  have hQsplit : Q.dropLast ++ [y] = Q := hQl ▸ List.dropLast_append_getLast hQ.1.ne_nil
  have hzM : z ∈ Q.dropLast := by
    have hzQ := List.mem_of_head? hQ.2.1; rw [← hQsplit] at hzQ; simpa [hyz.symm] using hzQ
  obtain ⟨L₁, w, L₂, hPt, hL₁, hwM⟩ := exists_split_first_mem (· ∈ Q.dropLast) Pt
    ⟨z, (List.mem_cons.mp (List.mem_of_getLast? hP.2.2)).resolve_left hyz.symm, hzM⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwM
  let Pseg := (y :: L₁) ++ [Q.dropLast[i]]
  have hPseg : G.IsDirectedPathFromTo Pseg y Q.dropLast[i] :=
    ⟨(by simp [Pseg, hPt, List.take_succ_cons, List.take_append] :
        Pseg = (y :: Pt).take (L₁.length + 2)) ▸ hP.1.take (Nat.le_add_left 1 _),
      rfl, List.getLast?_concat⟩
  let M := Q.dropLast.drop i
  have hMcons : M = Q.dropLast[i] :: Q.dropLast.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hMne : M ≠ [] := hMcons ▸ List.cons_ne_nil _ _
  have hiQ : i < Q.length := by have := List.length_dropLast (xs := Q); omega
  have hdrop_eq : Q.drop i = M ++ [y] := by
    have := List.drop_append_of_le_length hi.le (l₂ := [y]); rwa [hQsplit] at this
  have hM : G.IsDirectedPathFromTo M Q.dropLast[i] (M.getLast hMne) :=
    ⟨(by simp [hdrop_eq] : (Q.drop i).take M.length = M) ▸
      (hQ.1.drop hiQ).take (List.length_pos_iff.mpr hMne), by rw [hMcons]; rfl,
      List.getLast?_eq_some_getLast hMne⟩
  have hMy : y ∉ M := by
    have hnd := hQ.1.nodup; rw [← hQsplit] at hnd
    exact fun hy ↦ (List.nodup_append.mp hnd).2.2 y (List.mem_of_mem_drop hy) y
      (List.mem_singleton_self y) rfl
  have hdisj : List.Disjoint Pseg M.tail := by
    intro u huP huM
    simp only [Pseg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at huP
    rcases huP with (rfl | huL₁) | rfl
    · exact hMy (List.mem_of_mem_tail huM)
    · exact hL₁ u huL₁ (List.mem_of_mem_drop (List.mem_of_mem_tail huM))
    · have hMnd := hM.1.nodup; rw [hMcons] at hMnd huM; exact (List.nodup_cons.mp hMnd).1 huM
  have hC := hPseg.append_tail hM hdisj
  refine ⟨Pseg ++ M.tail, isDirectedCycleThrough_iff.mpr
      ⟨⟨hC.1.ne_nil, hC.1.nodup, hC.1.isChain, ?_⟩, List.mem_of_head? hC.2.1⟩,
    Q.dropLast[i], ?_, fun hwy ↦ hMy (hwy ▸ (hMcons ▸ List.mem_cons_self)), ?_, List.getElem_mem hi⟩
  · rw [show (Pseg ++ M.tail).getLast hC.1.ne_nil = M.getLast hMne by
        simpa [List.getLast?_eq_some_getLast hC.1.ne_nil] using hC.2.2,
      show (Pseg ++ M.tail).head hC.1.ne_nil = y by
        simpa [List.head?_eq_some_head hC.1.ne_nil] using hC.2.1]
    exact (List.isChain_append.mp (hdrop_eq ▸ (hQ.1.drop hiQ).isChain)).2.2 _
      (List.getLast?_eq_some_getLast hMne) _ rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · simp [hPt]

private lemma eq_of_mutual_transGen_of_no_cycles {V : Type*} {Gs : Digraph V} {x y z : V}
    (hxy : x ≠ y) (hcyc : ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hnonpair : ¬ HasCycleThroughNonPair Gs x y)
    (hyz : ReflTransGen Gs.Adj y z) (hzy : ReflTransGen Gs.Adj z y) : z = x ∨ z = y := by
  classical by_contra hne; push Not at hne; rcases hne with ⟨hzx, hzy'⟩
  obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hyz
  obtain ⟨Q, hQ⟩ := exists_isDirectedPathFromTo_of_reflTransGen hzy
  by_cases hxp : x ∈ P <;> by_cases hxq : x ∈ Q
  · obtain ⟨P', hP', _, hP'y⟩ := isDirectedPathFromTo_suffix_of_mem hP hxp
    obtain ⟨Q', hQ', _, hQ'y⟩ := isDirectedPathFromTo_prefix_of_mem hQ hxq
    exact hcyc (hasCycleGtThrough_iff_exists_ne_transGen.mpr ⟨⟨z, hzy'⟩,
      fun h ↦ hzx (congrArg Subtype.val h),
      transGen_of_reflTransGen_ne (fun h ↦ hzx (congrArg Subtype.val h).symm)
        (reflTransGen_induce_of_isDirectedPath (S := {v | v ≠ y}) hP'.1
          (fun w hw hwy ↦ hP'y hxy (hwy ▸ hw)) hP'.2.1 hP'.2.2),
      transGen_of_reflTransGen_ne (fun h ↦ hzx (congrArg Subtype.val h))
        (reflTransGen_induce_of_isDirectedPath (S := {v | v ≠ y}) hQ'.1
          (fun w hw hwy ↦ hQ'y hxy (hwy ▸ hw)) hQ'.2.1 hQ'.2.2)⟩)
  all_goals
    obtain ⟨C, hC, w, hwC, hwy, hwP, hwQ⟩ := exists_cycle_of_two_paths hzy'.symm hP hQ
    have hwx : w ≠ x := by
      first
      | exact fun h ↦ hxp (h ▸ List.mem_of_mem_tail hwP)
      | exact fun h ↦ hxq (h ▸ List.mem_of_mem_dropLast hwQ)
    exact hnonpair (hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr
      (.inr ⟨C, hC, w, hwC, hwx, hwy⟩))

private lemma nodup_map_fst_of_snd_eq {α β : Type*} {t : β} :
    ∀ {l : List (α × β)}, l.Nodup → (∀ v ∈ l, v.2 = t) → (l.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | (a, b) :: rest, hnd, hsnd => by
    obtain ⟨hmem, hrest⟩ := List.nodup_cons.mp hnd
    have hbt : b = t := hsnd (a, b) List.mem_cons_self
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_,
      nodup_map_fst_of_snd_eq hrest fun v hv ↦ hsnd v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨⟨a', b'⟩, hab', rfl⟩ := List.mem_map.mp ha
    have hb' : b' = t := hsnd (a', b') (List.mem_cons_of_mem _ hab')
    exact hmem (by simpa [hbt, hb'] using hab')

private lemma signedWalk_head?_eq {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v), w.support.head? = some u
  | _, _, .nil => rfl
  | _, _, .consFwd _ _ => rfl
  | _, _, .consBwd _ _ => rfl

private lemma signedWalk_support_length_pos {U : Type*} {D : Digraph U} {u v : U}
    (w : D.SignedWalk u v) : 0 < w.support.length := by cases w <;> simp

private lemma isChain_map {α β : Type*} {f : α → β} {R : α → α → Prop} {S : β → β → Prop}
    (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: _, h => List.isChain_cons_cons.mpr
      ⟨hf a b (List.isChain_cons_cons.mp h).1, isChain_map hf (List.isChain_cons_cons.mp h).2⟩

private lemma consFwd_of_isAllFwd_ne {U : Type*} {D : Digraph U} :
    ∀ {u v : U} (w : D.SignedWalk u v), isAllFwd w → u ≠ v →
      ∃ (m : U) (h : D.Adj u m) (r : D.SignedWalk m v), w = .consFwd h r
  | _, _, .nil, _, hne => (hne rfl).elim
  | _, _, .consFwd h r, _, _ => ⟨_, h, r, rfl⟩
  | _, _, .consBwd _ _, hf, _ => hf.elim

/-- Structure theorem for simple active ambiguous walks in a candidate FTCG: any simple
`adjustmentSetA`-active ambiguous signed backdoor walk from `(x, t - γ)` to `(y, t)` has no
colliders, lies in `descSet Gs x`, and (when `x ≠ y`, `x ∈ ancSet Gs y`, and `γ = 0` or no
`≥ 2`-cycle through `x` avoids `y`) projects to a $\sigma$-active backdoor path in `Gs` of length
`> 2` inside `descSet Gs x` or begins `(x, t - γ) :: (y, t - γ) :: rest`, proven under standard Lean
axioms. -/
theorem active_ambiguous_walk_structure {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ}
    {Gf : FTCG V} {x y : V} {t : ℤ} {γ : ℕ} (hGf : IsCandidateFTCGOfSCG Gs γmax Gf)
    (w : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).SignedWalk (x, t - (γ : ℤ)) (y, t))
    (hnd : w.support.Nodup)
    (hwact : w.IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)))
    (hwamb : IsAmbiguousPath x t γ w.support) :
    (w.IsActive ∅ ∧ ∀ v ∈ w.support, v.1 ∈ descSet Gs x) ∧
      (∀ (hxy : x ≠ y), x ∈ ancSet Gs y →
        (γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩) →
        (∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
          (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ 2 < πs.length) ∨
        (∃ rest : List (V × ℤ), w.support = (x, t - (γ : ℤ)) :: (y, t - (γ : ℤ)) :: rest ∧
          IsBackdoorPath Gs x y [x, y] ∧ IsSigmaActiveEmpty Gs [x, y])) := by
  have hscg : derivedSCG Gf = Gs := (isCandidateFTCGOfSCG_iff.mp hGf).2
  have hxm : x ∈ descSet Gs x := mem_descSet_iff.mpr .refl
  obtain ⟨uk, bwd, fwd, happ, hb, hf, hbt, hdesc⟩ :=
    active_ambiguous_bwd_fwd_split hscg w hwact (isAmbiguousPath_iff.mp hwamb) le_rfl hxm
  have hw0 : w.IsActive ∅ := happ ▸ isActive_empty_of_isAllBwd_append_isAllFwd bwd fwd hb hf
  refine ⟨⟨hw0, hdesc⟩, fun hxy hxanc hcyc ↦ ?_⟩
  have hne : (x, t - (γ : ℤ)) ≠ (y, t) := fun h ↦ hxy (congrArg Prod.fst h)
  obtain ⟨⟨v₁, h₀, rest, hw_eq⟩, _⟩ := isBackdoorPath_of_nodup_signedWalk_deleteOutEdges hne w hnd
  cases bwd with
  | nil =>
    simp only [Digraph.SignedWalk.nil_append] at happ
    rw [happ, hw_eq] at hf; exact hf.elim
  | consFwd _ _ => exact hb.elim
  | @consBwd _ v₁' _ h₀' bwd' =>
    have hv₁_eq : v₁' = v₁ := by
      have h1 := congrArg (fun p ↦ p.support.drop 1 |>.head?) (hw_eq.symm.trans happ.symm)
      simp only [Digraph.SignedWalk.consBwd_append, Digraph.SignedWalk.support_consBwd,
        List.drop_succ_cons, List.drop_zero, signedWalk_head?_eq] at h1
      exact (Option.some.inj h1).symm
    rcases hv₁_eq with rfl
    have hv₁_t : v₁'.2 = t - (γ : ℤ) := hbt v₁' (List.mem_cons_of_mem _ bwd'.start_mem_support)
    have hv₁_x : v₁'.1 ≠ x := fun hvx ↦ by
      have hnd' : ((x, t - (γ : ℤ)) :: (bwd'.append fwd).support).Nodup := by
        simpa [← happ] using hnd
      have hv₁_pt : v₁' = (x, t - (γ : ℤ)) := Prod.ext hvx hv₁_t
      exact (List.nodup_cons.mp hnd').1 (hv₁_pt ▸ (bwd'.append fwd).start_mem_support)
    have hadj_v1x : Gs.Adj v₁'.1 x := scg_adj_of_ftcg_adj hscg h₀'.2
    by_cases hv₁_y : v₁'.1 = y
    · refine .inr ?_
      have hv₁_pt : v₁' = (y, t - (γ : ℤ)) := Prod.ext hv₁_y hv₁_t
      have hs : (bwd'.append fwd).support = (y, t - (γ : ℤ)) :: (bwd'.append fwd).support.tail := by
        cases hbw : bwd'.append fwd <;> simp [← hv₁_pt]
      refine ⟨(bwd'.append fwd).support.tail, ?_,
        isSigmaActiveEmpty_pair.mpr ⟨hxy, hv₁_y ▸ hadj_v1x⟩⟩
      rw [← happ, Digraph.SignedWalk.consBwd_append, Digraph.SignedWalk.support_consBwd, hs]
      simp only [List.tail_cons]
    · rcases hcyc with rfl | hnoCyc
      · simp only [Nat.cast_zero, sub_zero] at *
        have hts : ∀ v ∈ w.support, v.2 = t := fun v hv ↦ by
          rcases mem_support_append (.consBwd h₀' bwd') fwd (happ.symm ▸ hv) with hbv | hfv
          · exact hbt v hbv
          · obtain ⟨h1, h2⟩ := isAllFwd_mem_reachable fwd hf v hfv
            have huk_t : uk.2 = t := hbt uk (List.mem_cons_of_mem _ bwd'.end_mem_support)
            have h1' := Gf.reachable_temporal (ReflTransGen.mono (fun _ _ a ↦ a.2) _ _ h1)
            have h2' := Gf.reachable_temporal (ReflTransGen.mono (fun _ _ a ↦ a.2) _ _ h2)
            omega
        let πs := w.support.map Prod.fst
        have hπs_nd : πs.Nodup := nodup_map_fst_of_snd_eq hnd hts
        have hπs_len : 2 < πs.length := by
          cases rest with
          | nil => exact (hv₁_y rfl).elim
          | consFwd _ r₂ | consBwd _ r₂ =>
            have hpos := signedWalk_support_length_pos r₂
            simp [πs, hw_eq]; omega
        refine .inl ⟨πs, ?_, ?_, fun v hv ↦ ?_, hπs_len⟩
        · rw [isBackdoorPath_iff, isVertexPath_iff]
          have hlast : πs.getLast? = some y := by
            simp only [πs, List.getLast?_map, signedWalk_getLast?_eq]; rfl
          refine ⟨⟨hπs_nd, by simp [πs, hw_eq], hlast, ?_⟩, ?_⟩
          · exact isChain_map (fun _ _ h ↦ h.imp (fun a ↦ scg_adj_of_ftcg_adj hscg a.2)
              (fun a ↦ scg_adj_of_ftcg_adj hscg a.2)) (signedWalk_isChain w)
          · cases rest with
            | nil => exact (hv₁_y rfl).elim
            | consFwd _ r₂ | consBwd _ r₂ =>
              exact ⟨v₁'.1, r₂.support.map Prod.fst, by simp [πs, hw_eq], hadj_v1x⟩
        · rw [isSigmaActiveEmpty_iff, isSigmaBlockedEmpty_iff]
          rintro ⟨i, hi, h1, h2, h3, h4⟩
          have hi' : i + 2 < w.support.length := by simpa [πs] using hi
          rcases isActive_empty_getElem_adj w i hw0 hi' with ha | hb'
          · exact h2 (by simpa [πs] using scg_adj_of_ftcg_adj hscg ha.2)
          · exact h4 (by simpa [πs] using scg_adj_of_ftcg_adj hscg hb'.2)
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
          exact hdesc u ‹_›
      · refine .inl ?_
        have hy_desc : y ∈ descSet Gs x := mem_descSet_iff.mpr (mem_ancSet_iff.mp hxanc)
        have hb'_desc : ∀ v ∈ bwd'.support, v.1 ∈ descSet Gs x := fun v hv ↦
          hdesc v (happ ▸ List.mem_cons_of_mem _ (mem_support_append_left bwd' fwd hv))
        have hv₁_desc : v₁'.1 ∈ descSet Gs x := hb'_desc v₁' bwd'.start_mem_support
        have huk_desc : uk.1 ∈ descSet Gs x := hb'_desc uk bwd'.end_mem_support
        rcases bwd_split_y hscg hy_desc bwd' hb hb'_desc hv₁_y with hy_v1 | ⟨huky, h_uk_v1⟩
        · exact exists_backdoor_of_y_to_v1 hxy hv₁_y hv₁_x hadj_v1x hnoCyc hy_v1
        · obtain ⟨P, hP⟩ :=
            exists_isDirectedPathFromTo_of_reflTransGen (mem_descSet_iff.mp huk_desc)
          classical by_cases hyP : y ∈ P
          · obtain ⟨Py, hPy, hPysub, _⟩ := isDirectedPathFromTo_suffix_of_mem hP hyP
            have hPy_desc : ∀ z ∈ Py, z ∈ descSet Gs x :=
              fun z hz ↦ descSet_of_isDirectedPathFromTo hP z (hPysub hz)
            obtain ⟨_, _, hb'_reach⟩ := bwd_induce_descSet hscg bwd' hb hb'_desc
            have hy_v1 : ReflTransGen (Gs.induce (descSet Gs x)).Adj
                ⟨y, hy_desc⟩ ⟨v₁'.1, hv₁_desc⟩ :=
              (reflTransGen_induce_of_isDirectedPath hPy.1 hPy_desc hPy.2.1 hPy.2.2).trans
                hb'_reach
            exact exists_backdoor_of_y_to_v1 hxy hv₁_y hv₁_x hadj_v1x hnoCyc hy_v1
          · exfalso
            have hx_uk : ReflTransGen (Gs.induce {v | v ≠ y}).Adj ⟨x, hxy⟩ ⟨uk.1, huky⟩ :=
              reflTransGen_induce_of_isDirectedPath (S := {v | v ≠ y}) hP.1
                (fun z hz hzy ↦ hyP (hzy ▸ hz)) hP.2.1 hP.2.2
            exact hnoCyc (hasCycleGtThrough_iff_exists_ne_transGen.mpr ⟨⟨v₁'.1, hv₁_y⟩,
              fun h ↦ hv₁_x (congrArg Subtype.val h),
              transGen_of_reflTransGen_ne (fun h ↦ hv₁_x (congrArg Subtype.val h).symm)
                (hx_uk.trans h_uk_v1),
              .single (Digraph.induce_adj.mpr hadj_v1x)⟩)

/-- Under the repaired SCG compatibility hypotheses (`x ≠ y`, `x ∈ ancSet Gs y`, `γ = 0` or no
`≥ 2`-cycle through `x` in `Gs \ {y}`, and no $\sigma$-active backdoor path from `x` to `y` with
interior in `descSet Gs x`), no `adjustmentSetA`-active ambiguous signed backdoor walk from
`(x, t - γ)` to `(y, t)` exists in any candidate FTCG, proven under standard Lean axioms. -/
theorem no_active_ambiguous_walk_of_lemma2 {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ}
    {Gf : FTCG V} {x y : V} {t : ℤ} {γ : ℕ} (hGf : IsCandidateFTCGOfSCG Gs γmax Gf)
    (hxy : x ≠ y) (hxanc : x ∈ ancSet Gs y)
    (hcyc : γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hnobd : ¬ ∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
      ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x)
    (w : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).SignedWalk (x, t - (γ : ℤ)) (y, t))
    (hwact : w.IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)))
    (hwamb : IsAmbiguousPath x t γ w.support) : False := by
  obtain ⟨w', hw'act, hw'nd, _, hw'sub⟩ := exists_nodup_isActive_signedWalk_subset w hwact
  have hw'amb : IsAmbiguousPath x t γ w'.support := fun v hv ↦ hwamb v (hw'sub hv)
  rcases (active_ambiguous_walk_structure hGf w' hw'nd hw'act hw'amb).2 hxy hxanc hcyc with
    ⟨πs, hbd, hsa, hdesc, _⟩ | ⟨_, _, hbd, hsa⟩
  · exact hnobd ⟨πs, hbd, hsa, hdesc⟩
  · exact hnobd ⟨[x, y], hbd, hsa, fun v hv ↦ by simp at hv⟩

/-- Repaired SCG compatibility theorem: under the non-cyclic and no-active-descendant-path
hypotheses, every `adjustmentSetA`-active ambiguous signed backdoor walk is compatible with a
backdoor path in `Gs`, proven under standard Lean axioms. -/
theorem property_two_repaired_of_isActive {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ}
    {Gf : FTCG V} {x y : V} {t : ℤ} {γ : ℕ} (hGf : IsCandidateFTCGOfSCG Gs γmax Gf)
    (hxy : x ≠ y) (hxanc : x ∈ ancSet Gs y)
    (hcyc : γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hnobd : ¬ ∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
      ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x)
    (w : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).SignedWalk (x, t - (γ : ℤ)) (y, t))
    (hwact : w.IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)))
    (hwamb : IsAmbiguousPath x t γ w.support) :
    ∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsCompatiblePath Gs x y w.support πs :=
  (no_active_ambiguous_walk_of_lemma2 hGf hxy hxanc hcyc hnobd w hwact hwamb).elim

/-- Bidirected lag-`1` exclusion: if `x ⇄ y` is bidirected, no `≥ 2`-cycle through `x` avoids `y`,
no cycle through `y` differs from `[y, x]`, and `[x, y]` is the unique $\sigma$-active backdoor
path from `x` to `y` with interior in `descSet Gs x`, then no `adjustmentSetA`-active ambiguous
signed backdoor walk from `(x, t - 1)` to `(y, t)` exists, proven under standard Lean axioms. -/
theorem no_active_ambiguous_walk_of_lemma3 {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ}
    {Gf : FTCG V} {x y : V} {t : ℤ} (hGf : IsCandidateFTCGOfSCG Gs γmax Gf)
    (hbid : IsBidirected Gs x y)
    (hcyc : ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, (isBidirected_iff.mp hbid).1⟩)
    (hnonpair : ¬ HasCycleThroughNonPair Gs x y)
    (huniq : ∀ πs : List V, IsBackdoorPath Gs x y πs → IsSigmaActiveEmpty Gs πs →
      (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) → πs = [x, y])
    (w : (Gf.graph.deleteOutEdges {(x, t - (1 : ℕ))}).SignedWalk (x, t - (1 : ℕ)) (y, t))
    (hwact : w.IsActive (adjustmentSetA Gs γmax x t 1 : Set (V × ℤ)))
    (hwamb : IsAmbiguousPath x t 1 w.support) : False := by
  obtain ⟨hxy, hxy_adj, hyx_adj⟩ := isBidirected_iff.mp hbid
  have hscg : derivedSCG Gf = Gs := (isCandidateFTCGOfSCG_iff.mp hGf).2
  have hxanc : x ∈ ancSet Gs y := mem_ancSet_iff.mpr (.single hxy_adj)
  obtain ⟨w', hw'act, hw'nd, _, hw'sub⟩ := exists_nodup_isActive_signedWalk_subset w hwact
  have hw'amb : IsAmbiguousPath x t 1 w'.support := fun v hv ↦ hwamb v (hw'sub hv)
  rcases (active_ambiguous_walk_structure hGf w' hw'nd hw'act hw'amb).2 hxy hxanc (.inr hcyc) with
    ⟨πs, hbd, hsa, hdesc, hlen⟩ | ⟨rest, hsup, _, _⟩
  · have := huniq πs hbd hsa hdesc; subst this; simp at hlen
  · obtain ⟨uk, bwd, fwd, happ, hb, hf, hbt, hdesc⟩ :=
      active_ambiguous_bwd_fwd_split hscg w' hw'act (isAmbiguousPath_iff.mp hw'amb) le_rfl
        (mem_descSet_iff.mpr .refl)
    have hne : (x, t - ((1 : ℕ) : ℤ)) ≠ (y, t) := fun h ↦ hxy (congrArg Prod.fst h)
    obtain ⟨⟨_, _, _, hw_eq⟩, _⟩ := isBackdoorPath_of_nodup_signedWalk_deleteOutEdges hne w' hw'nd
    cases bwd with
    | nil =>
      simp only [Digraph.SignedWalk.nil_append] at happ
      rw [happ, hw_eq] at hf; exact hf.elim
    | consFwd _ _ => exact hb.elim
    | @consBwd _ v₁ _ h₀ bwd' =>
      have hv₁_eq : v₁ = (y, t - ((1 : ℕ) : ℤ)) := by
        have h2 := congrArg (fun l : List (V × ℤ) ↦ l.drop 1 |>.head?)
          ((congrArg Digraph.SignedWalk.support happ).trans hsup)
        simp only [Digraph.SignedWalk.consBwd_append, Digraph.SignedWalk.support_consBwd,
          List.drop_succ_cons, List.drop_zero, signedWalk_head?_eq] at h2
        exact Option.some.inj h2
      subst hv₁_eq
      cases bwd' with
      | consFwd _ _ => exact hb.elim
      | @consBwd _ v₂ _ h₁ bwd'' =>
        have hv₂_t : v₂.2 = t - ((1 : ℕ) : ℤ) :=
          hbt v₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bwd''.start_mem_support))
        have hv₂_x : v₂.1 ≠ x := fun hvx ↦ by
          have hnd' : ((x, t - ((1 : ℕ) : ℤ)) :: (y, t - ((1 : ℕ) : ℤ)) ::
              (bwd''.append fwd).support).Nodup := by simpa [← happ] using hw'nd
          have hv₂_pt : v₂ = (x, t - ((1 : ℕ) : ℤ)) := Prod.ext hvx hv₂_t
          exact (List.nodup_cons.mp hnd').1
            (List.mem_cons_of_mem _ (hv₂_pt ▸ (bwd''.append fwd).start_mem_support))
        have hv₂_y : v₂.1 ≠ y := fun hvy ↦ by
          have hnd' : ((x, t - ((1 : ℕ) : ℤ)) :: (y, t - ((1 : ℕ) : ℤ)) ::
              (bwd''.append fwd).support).Nodup := by simpa [← happ] using hw'nd
          have hv₂_pt : v₂ = (y, t - ((1 : ℕ) : ℤ)) := Prod.ext hvy hv₂_t
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
            (hv₂_pt ▸ (bwd''.append fwd).start_mem_support)
        have hv₂_desc : v₂.1 ∈ descSet Gs x :=
          hdesc v₂ (happ ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (mem_support_append_left bwd'' fwd bwd''.start_mem_support)))
        have hy_v2 : ReflTransGen Gs.Adj y v₂.1 :=
          .head hyx_adj (mem_descSet_iff.mp hv₂_desc)
        obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hy_v2
        have hclose : Gs.Adj (P.getLast hP.1.ne_nil) (P.head hP.1.ne_nil) := by
          rw [show P.getLast hP.1.ne_nil = v₂.1 by
              simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2,
            show P.head hP.1.ne_nil = y by
              simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1]
          exact scg_adj_of_ftcg_adj hscg h₁.2
        exact hnonpair (hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr
          (.inr ⟨P, isDirectedCycleThrough_iff.mpr
            ⟨⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, hclose⟩, List.mem_of_head? hP.2.1⟩,
            v₂.1, List.mem_of_getLast? hP.2.2, hv₂_x, hv₂_y⟩))
      | nil =>
        have hfwd_series : ∀ z ∈ fwd.support, z.1 = x ∨ z.1 = y := fun z hz ↦ by
          obtain ⟨h1, h2⟩ := isAllFwd_mem_reachable fwd hf z hz
          have hyz : ReflTransGen Gs.Adj y z.1 :=
            hscg ▸ Gf.descendant_proj (ReflTransGen.mono (fun _ _ a ↦ a.2) _ _ h1)
          have hzy : ReflTransGen Gs.Adj z.1 y :=
            hscg ▸ Gf.descendant_proj (ReflTransGen.mono (fun _ _ a ↦ a.2) _ _ h2)
          exact eq_of_mutual_transGen_of_no_cycles hxy hcyc hnonpair hyz hzy
        obtain ⟨z₁, h₁, fwd₁, hfwd⟩ := consFwd_of_isAllFwd_ne fwd hf
          (fun h ↦ by have hs := congrArg Prod.snd h; simp only [Nat.cast_one] at hs; omega)
        subst hfwd
        have hz₁_mem : z₁ ∈ (Digraph.SignedWalk.consFwd h₁ fwd₁).support :=
          List.mem_cons_of_mem _ fwd₁.start_mem_support
        have hz₁_ne_y : z₁.1 ≠ y := fun hzy ↦ by
          have hy_z1 : Gs.Adj y z₁.1 := scg_adj_of_ftcg_adj hscg h₁.2
          exact hnonpair (hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr
            (.inl (by rwa [hzy] at hy_z1)))
        have hz₁_x : z₁.1 = x := (hfwd_series z₁ hz₁_mem).resolve_right hz₁_ne_y
        have hz₁_ge : t - ((1 : ℕ) : ℤ) ≤ z₁.2 := Gf.temporal_priority h₁.2
        have hz₁_le : z₁.2 ≤ t := Gf.reachable_temporal
          (ReflTransGen.mono (fun _ _ a ↦ a.2) _ _
            (isAllFwd_mem_reachable fwd₁ hf z₁ fwd₁.start_mem_support).2)
        have hz₁_ne_t1 : z₁.2 ≠ t - ((1 : ℕ) : ℤ) := fun hzt ↦ by
          have hnd' : ((x, t - ((1 : ℕ) : ℤ)) ::
              (Digraph.SignedWalk.consFwd h₁ fwd₁).support).Nodup := by
            simpa [← happ] using hw'nd
          have hz₁_pt : z₁ = (x, t - ((1 : ℕ) : ℤ)) := Prod.ext hz₁_x hzt
          exact (List.nodup_cons.mp hnd').1 (hz₁_pt ▸ hz₁_mem)
        have hz₁_pt : z₁ = (x, t) := Prod.ext hz₁_x (by omega)
        obtain ⟨z₂, h₂, fwd₂, hfwd₁⟩ := consFwd_of_isAllFwd_ne fwd₁ hf
          (fun h ↦ hxy (congrArg Prod.fst (hz₁_pt.symm.trans h)))
        subst hfwd₁
        have hz₂_mem : z₂ ∈ (Digraph.SignedWalk.consFwd h₁
            (Digraph.SignedWalk.consFwd h₂ fwd₂)).support :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ fwd₂.start_mem_support)
        have hz₁_t : z₁.2 = t := congrArg Prod.snd hz₁_pt
        have hz₂_ge : t ≤ z₂.2 := hz₁_t ▸ Gf.temporal_priority h₂.2
        have hz₂_le : z₂.2 ≤ t := Gf.reachable_temporal
          (ReflTransGen.mono (fun _ _ a ↦ a.2) _ _
            (isAllFwd_mem_reachable fwd₂ hf z₂ fwd₂.start_mem_support).2)
        have hz₂_t : z₂.2 = t := by omega
        have h2_adj : Gf.graph.Adj (x, t) z₂ := hz₁_pt ▸ h₂.2
        have hz₂_ne_x : z₂.1 ≠ x := fun hzx ↦
          Gf.instantaneous_ne ((Prod.ext hzx hz₂_t : z₂ = (x, t)) ▸ h2_adj) rfl
        have hz₂_y : z₂.1 = y := (hfwd_series z₂ hz₂_mem).resolve_left hz₂_ne_x
        have hz₂_pt : z₂ = (y, t) := Prod.ext hz₂_y hz₂_t
        have hxy_t : Gf.graph.Adj (x, t) (y, t) := hz₂_pt ▸ h2_adj
        have hyx_t : Gf.graph.Adj (y, t) (x, t) := by
          have hshift := (Gf.time_consistent (u := y) (v := x)
            (t₁ := t - ((1 : ℕ) : ℤ)) (t₂ := t - ((1 : ℕ) : ℤ)) (δ := 1)).mp h₀.2
          simpa using hshift
        exact Gf.acyclic (x, t) (.tail (.single hxy_t) hyx_t)

end CompatibilityAndStructure

end Papers.arxiv_2310_14691

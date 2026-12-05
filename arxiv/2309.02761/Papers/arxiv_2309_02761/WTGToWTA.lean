module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.WTAh
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Equivalence of Weighted Tree Grammars (`WTG`) and Classical `WTA`

This file formalizes the translation from weighted tree grammars (`WTG`, linear rules of
arbitrary left-hand side height) to classical depth-one weighted tree automata (`WTA`)
referenced in Section 2 (`main.tex:316-317`) and Section 3 (`main.tex:715`) of
Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*
(`arXiv:2309.02761`).

## Main results

* `Papers.arxiv_2309_02761.WTAh.isRegularSeries_of_isWTG`: Every weighted tree grammar
  recognizes a regular tree series.
* `Papers.arxiv_2309_02761.TAHom.isRegular_of_isWTG`: Every unconstrained `TAHom`
  recognizes a regular tree language.
-/

public section

namespace Papers.arxiv_2309_02761

universe u v w

namespace WTAh

variable {S : Type w} [CommSemiring S] {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

section WTGToWTA

private def wtgAllSubterms [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q) :
    Finset (RankedTree rk Q) :=
  (A.rules.biUnion fun r ↦ r.lhs.subtrees).filter fun u ↦ u.isVar = false

private abbrev WTGState [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q) :=
  Q ⊕ { u : RankedTree rk Q // u ∈ wtgAllSubterms A }

private def wtgChildState [DecidableEq Γ] [DecidableEq Q] {A : WTAh S rk Q}
    (u : RankedTree rk Q) (hu : u.isVar = false → u ∈ wtgAllSubterms A) : WTGState A :=
  match u with
  | .var q => .inl q
  | .node σ ch => .inr ⟨.node σ ch, hu rfl⟩

private theorem wtgChildState_inj [DecidableEq Γ] [DecidableEq Q] {A : WTAh S rk Q}
    {u₁ u₂ : RankedTree rk Q}
    {hu₁ : u₁.isVar = false → u₁ ∈ wtgAllSubterms A}
    {hu₂ : u₂.isVar = false → u₂ ∈ wtgAllSubterms A}
    (h : wtgChildState u₁ hu₁ = wtgChildState u₂ hu₂) : u₁ = u₂ := by
  cases u₁ <;> cases u₂ <;> simp only [wtgChildState] at h
  · exact congrArg RankedTree.var (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Subtype.val (Sum.inr.inj h)

private theorem wtgChildState_mem [DecidableEq Γ] [DecidableEq Q] {A : WTAh S rk Q}
    {r : Rule rk Q} (hr : r ∈ A.rules) {σ : Γ} {ch : Fin (rk σ) → RankedTree rk Q}
    (hl : r.lhs = .node σ ch) (i : Fin (rk σ)) (hnv : (ch i).isVar = false) :
    ch i ∈ wtgAllSubterms A := by
  simp only [wtgAllSubterms, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨⟨r, hr, ?_⟩, hnv⟩
  rw [hl]
  exact RankedTree.child_mem_subtrees σ ch i

private theorem wtgSubterm_child_mem [DecidableEq Γ] [DecidableEq Q] {A : WTAh S rk Q}
    {u : { u : RankedTree rk Q // u ∈ wtgAllSubterms A }}
    {σ : Γ} {ch : Fin (rk σ) → RankedTree rk Q}
    (hl : u.1 = .node σ ch) (i : Fin (rk σ)) (hnv : (ch i).isVar = false) :
    ch i ∈ wtgAllSubterms A := by
  have hu := u.2
  simp only [wtgAllSubterms, Finset.mem_filter, Finset.mem_biUnion] at hu ⊢
  obtain ⟨⟨r, hr, hsub⟩, _⟩ := hu
  refine ⟨⟨r, hr, RankedTree.subtrees_subset_of_mem hsub ?_⟩, hnv⟩
  rw [hl]
  exact RankedTree.child_mem_subtrees σ ch i

private def wtgTopRule [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (r : Rule rk Q) (hr : r ∈ A.rules) : Rule rk (WTGState A) :=
  match hl : r.lhs with
  | .var _ =>
    (by have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv)
  | .node σ ch =>
    Rule.mkWTA σ (fun i ↦ wtgChildState (ch i) (wtgChildState_mem hr hl i)) (.inl r.target)

private theorem wtgTopRule_eq [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    {r : Rule rk Q} (hr : r ∈ A.rules) {σ : Γ} {ch : Fin (rk σ) → RankedTree rk Q}
    (hl : r.lhs = .node σ ch) :
    wtgTopRule A r hr =
      Rule.mkWTA σ (fun i ↦ wtgChildState (ch i) (wtgChildState_mem hr hl i)) (.inl r.target) := by
  unfold wtgTopRule
  split
  · rename_i z hz; rw [hl] at hz; cases hz
  · rename_i σ' ch' hl'
    have hσ : σ = σ' := by injection (hl.symm.trans hl')
    subst hσ
    have hch : ch = ch' := by injection (hl.symm.trans hl')
    subst hch
    rfl

private theorem wtgTopRule_target [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (r : Rule rk Q) (hr : r ∈ A.rules) :
    (wtgTopRule A r hr).target = .inl r.target := by
  cases hl : r.lhs with
  | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
  | node σ ch => rw [wtgTopRule_eq A hr hl]; rfl

private theorem wtgTopRule_isWTA [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (r : Rule rk Q) (hr : r ∈ A.rules) :
    (wtgTopRule A r hr).IsLinear ∧ (wtgTopRule A r hr).IsDepthOne := by
  cases hl : r.lhs with
  | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
  | node σ ch =>
    rw [wtgTopRule_eq A hr hl]
    exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩

private theorem wtgTopRule_injective [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} (hWTG : A.IsWTG)
    {r₁ r₂ : Rule rk Q} (hr₁ : r₁ ∈ A.rules) (hr₂ : r₂ ∈ A.rules)
    (heq : wtgTopRule A r₁ hr₁ = wtgTopRule A r₂ hr₂) : r₁ = r₂ := by
  cases hl₁ : r₁.lhs with
  | var _ => have hv := r₁.lhs_not_var; rw [hl₁, RankedTree.isVar_var] at hv; cases hv
  | node σ₁ ch₁ =>
    cases hl₂ : r₂.lhs with
    | var _ => have hv := r₂.lhs_not_var; rw [hl₂, RankedTree.isVar_var] at hv; cases hv
    | node σ₂ ch₂ =>
      rw [wtgTopRule_eq A hr₁ hl₁, wtgTopRule_eq A hr₂ hl₂] at heq
      have htg : r₁.target = r₂.target := Sum.inl.inj (congrArg Rule.target heq)
      have hlhs_eq := congrArg Rule.lhs heq
      rw [Rule.mkWTA_lhs, Rule.mkWTA_lhs] at hlhs_eq
      have hσ : σ₁ = σ₂ := by injection hlhs_eq
      subst hσ
      have hch_fn : (fun i ↦ RankedTree.var (rk := rk)
          (wtgChildState (A := A) (ch₁ i) (wtgChildState_mem hr₁ hl₁ i))) =
          fun i ↦ RankedTree.var (rk := rk)
          (wtgChildState (A := A) (ch₂ i) (wtgChildState_mem hr₂ hl₂ i)) := by
        injection hlhs_eq
      have hch : ch₁ = ch₂ := by
        funext i
        exact wtgChildState_inj (RankedTree.var.inj (congrFun hch_fn i))
      have hlhs : r₁.lhs = r₂.lhs := by rw [hl₁, hl₂, hch]
      refine Rule.ext hlhs htg ?_
      ext ⟨p₁, p₂⟩
      constructor
      · intro hp
        have hp12 : p₁ = p₂ :=
          ((Rule.isLinear_iff r₁).mp ((isWTG_iff A).mp hWTG r₁ hr₁)) (p₁, p₂) hp
        subst hp12
        exact r₂.equiv_refl p₁ (hlhs ▸ (r₁.equiv_mem (p₁, p₁) hp).1)
      · intro hp
        have hp12 : p₁ = p₂ :=
          ((Rule.isLinear_iff r₂).mp ((isWTG_iff A).mp hWTG r₂ hr₂)) (p₁, p₂) hp
        subst hp12
        exact r₁.equiv_refl p₁ (hlhs.symm ▸ (r₂.equiv_mem (p₁, p₁) hp).1)

private def wtgSubRule [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (u : { u : RankedTree rk Q // u ∈ wtgAllSubterms A }) : Rule rk (WTGState A) :=
  match hl : u.1 with
  | .var _ =>
    (by
      have hnv := (Finset.mem_filter.mp u.2).2
      rw [hl, RankedTree.isVar_var] at hnv
      cases hnv)
  | .node σ ch =>
    Rule.mkWTA σ (fun i ↦ wtgChildState (ch i) (wtgSubterm_child_mem hl i)) (.inr u)

private theorem wtgSubRule_eq [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (u : { u : RankedTree rk Q // u ∈ wtgAllSubterms A })
    {σ : Γ} {ch : Fin (rk σ) → RankedTree rk Q} (hl : u.1 = .node σ ch) :
    wtgSubRule A u =
      Rule.mkWTA σ (fun i ↦ wtgChildState (ch i) (wtgSubterm_child_mem hl i)) (.inr u) := by
  unfold wtgSubRule
  split
  · rename_i z hz; rw [hl] at hz; cases hz
  · rename_i σ' ch' hl'
    have hσ : σ = σ' := by injection (hl.symm.trans hl')
    subst hσ
    have hch : ch = ch' := by injection (hl.symm.trans hl')
    subst hch
    rfl

private theorem wtgSubRule_target [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (u : { u : RankedTree rk Q // u ∈ wtgAllSubterms A }) :
    (wtgSubRule A u).target = .inr u := by
  cases hl : u.1 with
  | var _ =>
    have hnv := (Finset.mem_filter.mp u.2).2
    rw [hl, RankedTree.isVar_var] at hnv
    cases hnv
  | node σ ch => rw [wtgSubRule_eq A u hl]; rfl

private theorem wtgSubRule_isWTA [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q)
    (u : { u : RankedTree rk Q // u ∈ wtgAllSubterms A }) :
    (wtgSubRule A u).IsLinear ∧ (wtgSubRule A u).IsDepthOne := by
  cases hl : u.1 with
  | var _ =>
    have hnv := (Finset.mem_filter.mp u.2).2
    rw [hl, RankedTree.isVar_var] at hnv
    cases hnv
  | node σ ch =>
    rw [wtgSubRule_eq A u hl]
    exact ⟨Rule.isLinear_mkLinear _ _ _, Rule.isDepthOne_mkWTA _ _ _⟩

private def wtgToWTA [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q) :
    WTAh S rk (WTGState A) where
  final := A.final.image Sum.inl
  rules :=
    (A.rules.attach.image fun ⟨r, hr⟩ ↦ wtgTopRule A r hr) ∪
      (wtgAllSubterms A).attach.image (wtgSubRule A)
  wt := fun r' ↦
    match r'.target with
    | .inl _ => ∑ r ∈ A.rules.attach.filter (fun ⟨r, hr⟩ ↦ wtgTopRule A r hr = r'), A.wt r.1
    | .inr _ => 1

private theorem isWTA_wtgToWTA [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q) :
    (wtgToWTA A).IsWTA := by
  rw [isWTA_iff]
  intro r' hr'
  simp only [wtgToWTA, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists] at hr'
  rcases hr' with ⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩
  · exact wtgTopRule_isWTA A r hr
  · exact wtgSubRule_isWTA A ⟨u, hu⟩

private theorem wtState_wtgToWTA_both [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} (hWTG : A.IsWTG) :
    ∀ t : GroundTree rk,
      (∀ (u : { u : RankedTree rk Q // u ∈ wtgAllSubterms A }),
        (wtgToWTA A).wtState (.inr u) t =
          if u.1.Matches t then
            ∏ p ∈ u.1.posVar.attach,
              match t.subtree p.1, u.1.varAt p.1 with
              | some t_p, some q_p => A.wtState q_p t_p
              | _, _ => 0
          else 0) ∧
      (∀ q : Q, (wtgToWTA A).wtState (.inl q) t = A.wtState q t) := by
  intro t
  induction hsz : t.size using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    have hchild : ∀ {σ : Γ} {ch_t : Fin (rk σ) → GroundTree rk}
        (ht : t = .node σ ch_t) (i : Fin (rk σ))
        (v : RankedTree rk Q) (hv : v.isVar = false → v ∈ wtgAllSubterms A),
        (wtgToWTA A).wtState (wtgChildState v hv) (ch_t i) =
          if v.Matches (ch_t i) then
            ∏ p ∈ v.posVar.attach,
              match (ch_t i).subtree p.1, v.varAt p.1 with
              | some t_p, some q_p => A.wtState q_p t_p
              | _, _ => 0
          else 0 := by
      intro σ ch_t ht i v hv
      have hlt : (ch_t i).size < n := by
        rw [← hsz, ht]
        exact RankedTree.size_child_lt σ ch_t i
      obtain ⟨ih_inr, ih_inl⟩ := ih (ch_t i).size hlt (ch_t i) rfl
      cases v with
      | var q' =>
        simp only [wtgChildState, RankedTree.matches_var, ↓reduceIte, ih_inl]
        have hsing : (RankedTree.var (rk := rk) q').posVar.attach =
            {⟨[], Finset.mem_singleton_self []⟩} := by
          ext ⟨p, hp⟩
          simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
          exact Subtype.ext (Finset.mem_singleton.mp hp)
        rw [hsing, Finset.prod_singleton]
        simp
      | node τ ch_v =>
        exact ih_inr ⟨.node τ ch_v, hv rfl⟩
    have hprod_node_eq : ∀ {σ : Γ} {ch_t : Fin (rk σ) → GroundTree rk}
        (ht : t = .node σ ch_t)
        (ch : Fin (rk σ) → RankedTree rk Q)
        (hch : ∀ i, (ch i).isVar = false → ch i ∈ wtgAllSubterms A),
        (∏ i : Fin (rk σ), (wtgToWTA A).wtState (wtgChildState (ch i) (hch i)) (ch_t i)) =
          if (RankedTree.node σ ch).Matches (.node σ ch_t) then
            ∏ p ∈ (RankedTree.node σ ch).posVar.attach,
              match (RankedTree.node σ ch_t).subtree p.1, (RankedTree.node σ ch).varAt p.1 with
              | some t_p, some q_p => A.wtState q_p t_p
              | _, _ => 0
          else 0 := by
      intro σ ch_t ht ch hch
      by_cases hm : (RankedTree.node σ ch).Matches (.node σ ch_t)
      · simp only [hm, ↓reduceIte]
        obtain ⟨_, hmi⟩ := hm
        have hpn := prod_posVar_node σ ch (fun p _ ↦
          match (RankedTree.node σ ch_t).subtree p, (RankedTree.node σ ch).varAt p with
          | some t_p, some q_p => A.wtState q_p t_p
          | _, _ => 0)
        refine Eq.trans ?_ hpn.symm
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hchild ht i (ch i) (hch i)]
        simp only [hmi i, ↓reduceIte]
        refine Finset.prod_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
        simp [i.isLt]
      · simp only [hm, ↓reduceIte]
        have hex : ∃ i : Fin (rk σ), ¬(ch i).Matches (ch_t i) := by
          by_contra hall
          push Not at hall
          exact hm ⟨rfl, hall⟩
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hchild ht i (ch i) (hch i)]
        simp [hi]
    constructor
    · intro u
      rw [wtState_eq_sum_rules]
      cases hl : u.1 with
      | var _ =>
        have hnv := (Finset.mem_filter.mp u.2).2
        rw [hl, RankedTree.isVar_var] at hnv
        cases hnv
      | node σ ch =>
        cases t with
        | var e => exact Empty.elim e
        | node τ ch_t =>
          by_cases hστ : σ = τ
          · subst hστ
            have hfilt : (wtgToWTA A).rules.filter (fun r' ↦
                r'.target = .inr u ∧ r'.lhs.Matches (.node σ ch_t) ∧
                ∀ pair ∈ r'.equiv,
                  (RankedTree.node σ ch_t).subtree pair.1 =
                    (RankedTree.node σ ch_t).subtree pair.2) = {wtgSubRule A u} := by
              ext r'
              simp only [Finset.mem_filter, Finset.mem_singleton, wtgToWTA, Finset.mem_union,
                Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              constructor
              · rintro ⟨⟨r, hr, rfl⟩ | ⟨v, hv, rfl⟩, htg, _, _⟩
                · rw [wtgTopRule_target] at htg; cases htg
                · rw [wtgSubRule_target] at htg
                  have huv : (⟨v, hv⟩ : { u // u ∈ wtgAllSubterms A }) = u := Sum.inr.inj htg
                  rw [huv]
              · rintro rfl
                refine ⟨Or.inr ⟨u.1, u.2, rfl⟩, wtgSubRule_target A u, ?_, ?_⟩
                · rw [wtgSubRule_eq A u hl]
                  exact ⟨rfl, fun _ ↦ trivial⟩
                · intro pair hp
                  have hlin := (Rule.isLinear_iff _).mp (wtgSubRule_isWTA A u).1
                  rw [hlin pair hp]
            rw [hfilt, Finset.sum_singleton]
            have hwt_one : (wtgToWTA A).wt (wtgSubRule A u) = 1 := by
              dsimp only [wtgToWTA]
              rw [wtgSubRule_target]
            rw [hwt_one, one_mul, wtgSubRule_eq A u hl]
            let r_u := Rule.mkWTA σ
              (fun i ↦ wtgChildState (ch i) (wtgSubterm_child_mem hl i)) (.inr u)
            refine (Finset.prod_congr rfl fun ⟨p, _⟩ _ ↦ ?_).trans
              ((prod_posVar_mkWTA (S := S) σ
                (fun i ↦ wtgChildState (ch i) (wtgSubterm_child_mem hl i)) (.inr u)
                (fun p _ ↦ match (RankedTree.node σ ch_t).subtree p, r_u.lhs.varAt p with
                  | some t_p, some q_p => (wtgToWTA A).wtState q_p t_p
                  | _, _ => 0)).trans ?_)
            · cases (RankedTree.node σ ch_t).subtree p <;> cases r_u.lhs.varAt p <;> rfl
            · exact (Finset.prod_congr rfl fun i _ ↦ by
                simp [r_u, Rule.mkWTA_lhs, i.isLt]).trans
                (hprod_node_eq rfl ch (wtgSubterm_child_mem hl))
          · have hnotm : ¬(RankedTree.node σ ch).Matches (.node τ ch_t) := fun ⟨h, _⟩ ↦ hστ h
            simp only [hnotm, ↓reduceIte]
            refine Finset.sum_eq_zero fun r' hr' ↦ ?_
            exfalso
            simp only [Finset.mem_filter, wtgToWTA, Finset.mem_union, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists] at hr'
            rcases hr'.1 with ⟨r, hr, rfl⟩ | ⟨v, hv, rfl⟩
            · have htg := hr'.2.1
              rw [wtgTopRule_target] at htg
              cases htg
            · have htg := hr'.2.1
              rw [wtgSubRule_target] at htg
              have huv : (⟨v, hv⟩ : { u // u ∈ wtgAllSubterms A }) = u := Sum.inr.inj htg
              have hm := hr'.2.2.1
              rw [huv, wtgSubRule_eq A u hl] at hm
              exact hστ hm.1
    · intro q
      rw [wtState_eq_sum_rules, wtState_eq_sum_rules]
      cases t with
      | var e => exact Empty.elim e
      | node τ ch_t =>
        let S_B := (wtgToWTA A).rules.filter fun r' ↦
          r'.target = .inl q ∧ r'.lhs.Matches (.node τ ch_t) ∧
          ∀ pair ∈ r'.equiv,
            (RankedTree.node τ ch_t).subtree pair.1 = (RankedTree.node τ ch_t).subtree pair.2
        let S_A := A.rules.filter fun r ↦
          r.target = q ∧ r.lhs.Matches (.node τ ch_t) ∧
          ∀ pair ∈ r.equiv,
            (RankedTree.node τ ch_t).subtree pair.1 = (RankedTree.node τ ch_t).subtree pair.2
        change ∑ r' ∈ S_B, _ = ∑ r ∈ S_A, _
        have hS_B : S_B =
            (A.rules.attach.filter fun x ↦ x.1.target = q ∧ x.1.lhs.symAt [] = some τ).image
              (fun x ↦ wtgTopRule A x.1 x.2) := by
          ext r'
          simp only [S_B, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, wtgToWTA, Finset.mem_union]
          constructor
          · rintro ⟨⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩, htg, hmatch, _⟩
            · cases hl : r.lhs with
              | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
              | node σ ch =>
                rw [wtgTopRule_target] at htg
                rw [wtgTopRule_eq A hr hl] at hmatch
                exact ⟨r, hr, ⟨Sum.inl.inj htg, by simp [hl, hmatch.1]⟩, rfl⟩
            · rw [wtgSubRule_target] at htg; cases htg
          · rintro ⟨r, hr, ⟨htg, hroot⟩, rfl⟩
            cases hl : r.lhs with
            | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
            | node σ ch =>
              simp only [hl, RankedTree.symAt_node_nil, Option.some.injEq] at hroot
              subst hroot
              refine ⟨Or.inl ⟨r, hr, rfl⟩, by rw [wtgTopRule_target, htg], ?_, ?_⟩
              · rw [wtgTopRule_eq A hr hl]
                exact ⟨rfl, fun _ ↦ trivial⟩
              · intro pair hp
                have hlin := (Rule.isLinear_iff _).mp (wtgTopRule_isWTA A r hr).1
                rw [hlin pair hp]
        rw [hS_B, Finset.sum_image]
        · trans (∑ x ∈ A.rules.attach.filter (fun x ↦ x.1.target = q ∧ x.1.lhs.symAt [] = some τ),
            if x.1.lhs.Matches (.node τ ch_t) then
              A.wt x.1 * ∏ p ∈ x.1.lhs.posVar.attach,
                match (RankedTree.node τ ch_t).subtree p.1, x.1.lhs.varAt p.1 with
                | some t_p, some q_p => A.wtState q_p t_p
                | _, _ => 0
            else 0)
          · refine Finset.sum_congr rfl fun ⟨r, hr⟩ hx ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
            have hwt_eq : (wtgToWTA A).wt (wtgTopRule A r hr) = A.wt r := by
              have hfilt : A.rules.attach.filter
                  (fun ⟨r₀, hr₀⟩ ↦ wtgTopRule A r₀ hr₀ = wtgTopRule A r hr) = {⟨r, hr⟩} := by
                ext ⟨r₀, hr₀⟩
                simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
                  Subtype.mk.injEq]
                exact ⟨fun heq ↦ wtgTopRule_injective hWTG hr₀ hr heq, fun h ↦ by subst h; rfl⟩
              dsimp only [wtgToWTA]
              rw [wtgTopRule_target, hfilt, Finset.sum_singleton]
            rw [hwt_eq]
            cases hl : r.lhs with
            | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
            | node σ ch =>
              simp only [hl, RankedTree.symAt_node_nil, Option.some.injEq] at hx
              have hστ : σ = τ := hx.2
              subst hστ
              rw [wtgTopRule_eq A hr hl]
              let r_t := Rule.mkWTA σ
                (fun i ↦ wtgChildState (ch i) (wtgChildState_mem hr hl i)) (.inl r.target)
              have hprod_tot :
                  (∏ p ∈ r_t.lhs.posVar.attach,
                    match (RankedTree.node σ ch_t).subtree p.1, r_t.lhs.varAt p.1 with
                    | some t_p, some q_p => (wtgToWTA A).wtState q_p t_p
                    | _, _ => 0) =
                  if (RankedTree.node σ ch).Matches (.node σ ch_t) then
                    ∏ p ∈ (RankedTree.node σ ch).posVar.attach,
                      match (RankedTree.node σ ch_t).subtree p.1,
                        (RankedTree.node σ ch).varAt p.1 with
                      | some t_p, some q_p => A.wtState q_p t_p
                      | _, _ => 0
                  else 0 := by
                refine (prod_posVar_mkWTA (S := S) σ
                  (fun i ↦ wtgChildState (ch i) (wtgChildState_mem hr hl i))
                  (.inl r.target) (fun p _ ↦
                    match (RankedTree.node σ ch_t).subtree p, r_t.lhs.varAt p with
                    | some t_p, some q_p => (wtgToWTA A).wtState q_p t_p
                    | _, _ => 0)).trans ?_
                exact (Finset.prod_congr rfl fun i _ ↦ by
                  simp [r_t, Rule.mkWTA_lhs, i.isLt]).trans
                  (hprod_node_eq rfl ch (wtgChildState_mem hr hl))
              have hprod_goal :
                  (∏ p ∈ r_t.lhs.posVar.attach,
                    match (RankedTree.node σ ch_t).subtree p.1, r_t.lhs.varAt p.1 with
                    | some t_p, some q_p => (wtgToWTA A).wtState q_p t_p
                    | _, _ => 0) =
                  if (RankedTree.node σ ch).Matches (.node σ ch_t) then
                    ∏ p ∈ (RankedTree.node σ ch).posVar.attach,
                      match (RankedTree.node σ ch_t).subtree p.1,
                        (RankedTree.node σ ch).varAt p.1 with
                      | some t_p, some q_p => A.wtState q_p t_p
                      | _, _ => 0
                  else 0 := hprod_tot
              refine (congrArg (A.wt r * ·)
                ((Finset.prod_congr rfl fun ⟨p, _⟩ _ ↦ by
                  cases (RankedTree.node σ ch_t).subtree p <;> cases r_t.lhs.varAt p <;> rfl).trans
                hprod_goal)).trans ?_
              by_cases hm : (RankedTree.node σ ch).Matches (.node σ ch_t)
              · simp only [hm, ↓reduceIte]
              · simp only [hm, ↓reduceIte, mul_zero]
          · rw [← Finset.sum_filter, ← Finset.sum_attach (s := S_A)]
            refine Finset.sum_bij (fun x hx ↦ ⟨x.1, ?_⟩) ?_ ?_ ?_ ?_
            · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
              exact Finset.mem_filter.mpr ⟨x.2, hx.1.1, hx.2,
                fun pair hp ↦ by
                  have hlin := (Rule.isLinear_iff x.1).mp ((isWTG_iff A).mp hWTG x.1 x.2)
                  rw [hlin pair hp]⟩
            · intro _ _; exact Finset.mem_attach _ _
            · intro a _ b _ h
              exact Subtype.ext (by injection h)
            · intro ⟨r, hr⟩ _
              have hrf := Finset.mem_filter.mp hr
              have hroot : r.lhs.symAt [] = some τ := by
                cases hl : r.lhs with
                | var _ => have hv := r.lhs_not_var; rw [hl, RankedTree.isVar_var] at hv; cases hv
                | node σ ch =>
                  have hm := hrf.2.2.1
                  rw [hl] at hm
                  simp [hm.1]
              refine ⟨⟨r, hrf.1⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_attach, true_and]
              exact ⟨⟨hrf.2.1, hroot⟩, hrf.2.2.1⟩
            · intro ⟨r, _⟩ _
              refine congrArg (A.wt r * ·) (Finset.prod_congr rfl fun ⟨p, _⟩ _ ↦ ?_)
              cases (RankedTree.node τ ch_t).subtree p <;> cases r.lhs.varAt p <;> rfl
        · intro ⟨r₁, hr₁⟩ _ ⟨r₂, hr₂⟩ _ heq
          exact Subtype.ext (wtgTopRule_injective hWTG hr₁ hr₂ heq)

/-- Every weighted tree grammar (`WTG`) recognizes a regular tree series
(Section 2, `main.tex:316-317`). -/
theorem isRegularSeries_of_isWTG [DecidableEq Γ] [Finite Q] [DecidableEq Q]
    {A : WTAh S rk Q} (hWTG : A.IsWTG) :
    IsRegularSeries A.series := by
  have : Fintype Q := Fintype.ofFinite Q
  have hser : (wtgToWTA A).series = A.series := by
    funext t
    rw [series_eq_sum, series_eq_sum]
    change ∑ s ∈ A.final.image Sum.inl, (wtgToWTA A).wtState s t = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    refine Finset.sum_congr rfl fun q _ ↦ (wtState_wtgToWTA_both hWTG t).2 q
  rw [← hser]
  exact isRegularSeries_of_isWTA (isWTA_wtgToWTA A)

end WTGToWTA

end WTAh

namespace TAHom

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- Every unconstrained `TAHom` (`WTG` over booleans) recognizes a regular tree language. -/
theorem isRegular_of_isWTG [Finite Q] {U : TAHom rk Q} (hWTG : U.IsWTG) :
    IsRegular U.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let A : WTAh ℕ rk Q := { final := U.final, rules := U.rules, wt := fun _ ↦ 1 }
  have hA_WTG : A.IsWTG := (WTAh.isWTG_iff A).mpr ((isWTG_iff U).mp hWTG)
  have hwt_one : ∀ ρ : PreRun rk Q, A.runWeight ρ = 1 := by
    intro ρ
    induction ρ with
    | mk r sub ih =>
      simp only [WTAh.runWeight_mk, A, one_mul]
      exact Finset.prod_eq_one fun p _ ↦ ih p.1 p.2
  obtain ⟨n, B, hB_WTA, hB_ser⟩ :=
    (isRegularSeries_iff A.series).mp (WTAh.isRegularSeries_of_isWTG hA_WTG)
  let U' : TAHom rk (Fin n) :=
    { final := B.final
      rules := B.rules.filter fun r ↦ B.wt r ≠ 0
      hom_cond := fun r hr p₁ p₂ hrel ↦ by
        have hlin := (Rule.isLinear_iff r).mp
          ((WTAh.isWTA_iff B).mp hB_WTA r (Finset.mem_filter.mp hr).1).1
        have h12 : p₁ = p₂ := hlin (p₁, p₂) hrel
        rw [h12] }
  rw [isRegular_iff]
  refine ⟨n, U', (isTA_iff U').mpr fun r hr ↦
    (WTAh.isWTA_iff B).mp hB_WTA r (Finset.mem_filter.mp hr).1, ?_⟩
  ext t
  have hsupp_A : t ∈ U.language ↔ A.series t ≠ 0 := by
    rw [mem_language_iff_exists_run]
    constructor
    · rintro ⟨ρ, hval, hy, hfin⟩
      have hacc : A.IsAcceptingRun ρ :=
        (WTAh.isAcceptingRun_iff A ρ).mpr ⟨hval, by rw [hwt_one]; exact one_ne_zero, hfin⟩
      exact WTAh.series_ne_zero_of_isAcceptingRun_of_zeroSumFree hacc hy
    · intro hne
      obtain ⟨ρ, hacc, hy⟩ := WTAh.exists_acceptingRun_of_series_ne_zero hne
      obtain ⟨hval, _, hfin⟩ := (WTAh.isAcceptingRun_iff A ρ).mp hacc
      exact ⟨ρ, hval, hy, hfin⟩
  rw [hsupp_A, ← hB_ser, mem_language_iff_exists_run]
  constructor
  · rintro ⟨ρ, hval, hy, hfin⟩
    have hvalB : ∀ ρ₀ : PreRun rk (Fin n), PreRun.IsValidRun U'.rules ρ₀ →
        PreRun.IsValidRun B.rules ρ₀ ∧ B.runWeight ρ₀ ≠ 0 := by
      intro ρ₀
      induction ρ₀ with
      | mk r sub ih =>
        intro hv
        obtain ⟨hr, hvar, heq, hsub⟩ := (PreRun.isValidRun_mk _ _ _).mp hv
        obtain ⟨hrB, hwt_ne⟩ := Finset.mem_filter.mp hr
        refine ⟨(PreRun.isValidRun_mk _ _ _).mpr
          ⟨hrB, hvar, heq, fun p hp ↦ (ih p hp (hsub p hp)).1⟩, ?_⟩
        rw [WTAh.runWeight_mk]
        exact mul_ne_zero hwt_ne
          (Finset.prod_ne_zero_iff.mpr fun p _ ↦ (ih p.1 p.2 (hsub p.1 p.2)).2)
    have haccB : B.IsAcceptingRun ρ :=
      (WTAh.isAcceptingRun_iff B ρ).mpr ⟨(hvalB ρ hval).1, (hvalB ρ hval).2, hfin⟩
    exact WTAh.series_ne_zero_of_isAcceptingRun_of_zeroSumFree haccB hy
  · intro hne
    obtain ⟨ρ, hacc, hy⟩ := WTAh.exists_acceptingRun_of_series_ne_zero hne
    obtain ⟨hvalB, hneB, hfinB⟩ := (WTAh.isAcceptingRun_iff B ρ).mp hacc
    have hvalU' : ∀ ρ₀ : PreRun rk (Fin n),
        PreRun.IsValidRun B.rules ρ₀ → B.runWeight ρ₀ ≠ 0 → PreRun.IsValidRun U'.rules ρ₀ := by
      intro ρ₀
      induction ρ₀ with
      | mk r sub ih =>
        intro hv hne_w
        obtain ⟨hr, hvar, heq, hsub⟩ := (PreRun.isValidRun_mk _ _ _).mp hv
        rw [WTAh.runWeight_mk] at hne_w
        have hwt_ne : B.wt r ≠ 0 := left_ne_zero_of_mul hne_w
        have hprod_ne : ∏ p ∈ r.lhs.posVar.attach, B.runWeight (sub p.1 p.2) ≠ 0 :=
          right_ne_zero_of_mul hne_w
        refine (PreRun.isValidRun_mk _ _ _).mpr ⟨Finset.mem_filter.mpr ⟨hr, hwt_ne⟩, hvar, heq, ?_⟩
        intro p hp
        have hp_ne : B.runWeight (sub p hp) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hprod_ne ⟨p, hp⟩ (Finset.mem_attach _ _)
        exact ih p hp (hsub p hp) hp_ne
    exact ⟨ρ, hvalU' ρ hvalB hneB, hy, hfinB⟩

end TAHom

end Papers.arxiv_2309_02761

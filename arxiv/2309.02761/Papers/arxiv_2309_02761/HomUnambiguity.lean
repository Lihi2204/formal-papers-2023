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

public import Papers.arxiv_2309_02761.HomImage

/-!
# `h`-Unambiguity and Unambiguity of Homomorphic-Image `WTAh`

This file formalizes Section 4 of Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With
the Help of Unambiguity* (`arXiv:2309.02761`):

* `PreRun.stateAt` and `WTAh.IsHomUnambiguous` (`main.tex:939-946`).
* Remark `rm:tetris-free and h-unamb` (`WTAh.isUnambiguous_of_isHomUnambiguous`,
  `main.tex:948-954`): every `h`-unambiguous `WTA` is unambiguous.
* Proposition `prop:tetris and unamb` (`isUnambiguous_homImageWTAh`, `main.tex:959-976`):
  for a nonerasing, nondeleting, tetris-free tree homomorphism `h` and an `h`-unambiguous `WTA`
  `A`, the eq-restricted `WTAh` `homImageWTAh A hWTA h hne` recognizing `h_⟦A⟧` is unambiguous.

## Main definitions

* `Papers.arxiv_2309_02761.PreRun.stateAt`
* `Papers.arxiv_2309_02761.WTAh.IsHomUnambiguous`

## Main results

* `Papers.arxiv_2309_02761.WTAh.isUnambiguous_of_isHomUnambiguous`
* `Papers.arxiv_2309_02761.isUnambiguous_homImageWTAh`
-/

public section

namespace Papers.arxiv_2309_02761

universe u v w z

section HomUnambiguity

variable {S : Type w} [CommSemiring S]
variable {Γ : Type u} {Δ : Type v} {rk₁ : Γ → ℕ} {rk₂ : Δ → ℕ} {Q : Type z}

/-- Target state of the rule applied in a WTA run `ρ` at position `p ∈ pos(yield ρ)`. -/
@[expose]
def PreRun.stateAt : PreRun rk₁ Q → Pos → Option Q
  | .mk r _, [] => some r.target
  | .mk r sub, a :: p =>
    if h : [a] ∈ r.lhs.posVar then (sub [a] h).stateAt p else none

@[simp]
theorem PreRun.stateAt_nil (ρ : PreRun rk₁ Q) :
    ρ.stateAt [] = some ρ.target := by
  cases ρ; rfl

theorem PreRun.stateAt_cons (r : Rule rk₁ Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk₁ Q)
    (a : ℕ) (p : Pos) :
    (PreRun.mk r sub).stateAt (a :: p) =
      if h : [a] ∈ r.lhs.posVar then (sub [a] h).stateAt p else none := rfl

/-- Definition (Section 4, `main.tex:939-946`): a `WTA` `A` is *$h$-unambiguous* if for all trees
`s₁, s₂` with `h(s₁) = h(s₂)`, all accepting runs `ρ₁, ρ₂` of `A` on `s₁, s₂`, and all
`p ∈ pos(s₁)`, the target states applied in `ρ₁` and `ρ₂` at `p` coincide. -/
def WTAh.IsHomUnambiguous (A : WTAh S rk₁ Q) (h : TreeHom rk₁ rk₂) : Prop :=
  ∀ (s₁ s₂ : GroundTree rk₁), h.eval s₁ = h.eval s₂ →
    ∀ (ρ₁ ρ₂ : PreRun rk₁ Q), A.IsAcceptingRun ρ₁ → A.IsAcceptingRun ρ₂ →
      ρ₁.yield = s₁ → ρ₂.yield = s₂ →
      ∀ p ∈ s₁.pos, ρ₁.stateAt p = ρ₂.stateAt p

theorem WTAh.isHomUnambiguous_iff (A : WTAh S rk₁ Q) (h : TreeHom rk₁ rk₂) :
    A.IsHomUnambiguous h ↔
      ∀ (s₁ s₂ : GroundTree rk₁), h.eval s₁ = h.eval s₂ →
        ∀ (ρ₁ ρ₂ : PreRun rk₁ Q), A.IsAcceptingRun ρ₁ → A.IsAcceptingRun ρ₂ →
          ρ₁.yield = s₁ → ρ₂.yield = s₂ →
          ∀ p ∈ s₁.pos, ρ₁.stateAt p = ρ₂.stateAt p := Iff.rfl

private theorem preRun_eq_of_yield_eq_of_stateAt_eq
    {A : WTAh S rk₁ Q} (hWTA : A.IsWTA) :
    ∀ (ρ₁ ρ₂ : PreRun rk₁ Q),
      PreRun.IsValidRun A.rules ρ₁ → PreRun.IsValidRun A.rules ρ₂ →
      ρ₁.yield = ρ₂.yield →
      (∀ p ∈ ρ₁.yield.pos, ρ₁.stateAt p = ρ₂.stateAt p) →
      ρ₁ = ρ₂
  | .mk r₁ sub₁, .mk r₂ sub₂, hval₁, hval₂, hy, hst => by
    have hmk₁ := (PreRun.isValidRun_mk A.rules r₁ sub₁).mp hval₁
    have hmk₂ := (PreRun.isValidRun_mk A.rules r₂ sub₂).mp hval₂
    have hw₁ := (WTAh.isWTA_iff A).mp hWTA r₁ hmk₁.1
    have hw₂ := (WTAh.isWTA_iff A).mp hWTA r₂ hmk₂.1
    cases hl₁ : r₁.lhs with
    | var _ => have hv := r₁.lhs_not_var; rw [hl₁, RankedTree.isVar_var] at hv; cases hv
    | node σ₁ ch₁ =>
      cases hl₂ : r₂.lhs with
      | var _ => have hv := r₂.lhs_not_var; rw [hl₂, RankedTree.isVar_var] at hv; cases hv
      | node σ₂ ch₂ =>
        have hlw₁ := Rule.lhs_eq_mkWTA_of_isDepthOne hw₁.2 hl₁
        have hlw₂ := Rule.lhs_eq_mkWTA_of_isDepthOne hw₂.2 hl₂
        have hy₁ := yield_mk_of_lhs_wta (sub := sub₁) hlw₁
        have hy₂ := yield_mk_of_lhs_wta (sub := sub₂) hlw₂
        have hy' := hy₁.symm.trans (hy.trans hy₂)
        have hσ : σ₁ = σ₂ := by injection hy'
        subst hσ
        have hch_y : (fun i : Fin (rk₁ σ₁) ↦
            (sub₁ [i.val] (by
              rw [hlw₁]
              exact (RankedTree.cons_mem_posVar_node_iff σ₁ _ i.val []).mpr
                ⟨i.isLt, by simp⟩)).yield) =
            fun i : Fin (rk₁ σ₁) ↦
            (sub₂ [i.val] (by
              rw [hlw₂]
              exact (RankedTree.cons_mem_posVar_node_iff σ₁ _ i.val []).mpr
                ⟨i.isLt, by simp⟩)).yield := by
          injection hy'
        have htg : r₁.target = r₂.target :=
          Option.some.inj (hst [] (RankedTree.nil_mem_pos _))
        have hqs : Rule.wtaChildState hw₁.2 hl₁ = Rule.wtaChildState hw₂.2 hl₂ := by
          funext i
          have hp_mem : [i.val] ∈ (PreRun.mk r₁ sub₁).yield.pos := by
            rw [hy₁]
            exact (RankedTree.cons_mem_pos_node_iff σ₁ _ i.val []).mpr
              ⟨i.isLt, RankedTree.nil_mem_pos _⟩
          have hi₁ : [i.val] ∈ r₁.lhs.posVar := by
            rw [hlw₁]
            exact (RankedTree.cons_mem_posVar_node_iff σ₁ _ i.val []).mpr ⟨i.isLt, by simp⟩
          have hi₂ : [i.val] ∈ r₂.lhs.posVar := by
            rw [hlw₂]
            exact (RankedTree.cons_mem_posVar_node_iff σ₁ _ i.val []).mpr ⟨i.isLt, by simp⟩
          have hs := hst [i.val] hp_mem
          simp only [PreRun.stateAt_cons, hi₁, hi₂, ↓reduceDIte, PreRun.stateAt_nil] at hs
          have ht₁ : (sub₁ [i.val] hi₁).target = Rule.wtaChildState hw₁.2 hl₁ i := by
            have hv := hmk₁.2.1 [i.val] hi₁
            rw [hlw₁] at hv
            exact Option.some.inj (by simpa [i.isLt] using hv.symm)
          have ht₂ : (sub₂ [i.val] hi₂).target = Rule.wtaChildState hw₂.2 hl₂ i := by
            have hv := hmk₂.2.1 [i.val] hi₂
            rw [hlw₂] at hv
            exact Option.some.inj (by simpa [i.isLt] using hv.symm)
          rw [ht₁, ht₂] at hs
          exact Option.some.inj hs
        have hr_eq : r₁ = r₂ := by
          rw [Rule.eq_mkWTA_of_isWTA hw₁.1 hw₁.2 hl₁, Rule.eq_mkWTA_of_isWTA hw₂.1 hw₂.2 hl₂,
            hqs, htg]
        refine PreRun.mk_eq_of_eq hr_eq fun p hp₁ hp₂ ↦ ?_
        have hp' : p ∈ (RankedTree.node σ₁ fun i ↦
            RankedTree.var (Rule.wtaChildState hw₁.2 hl₁ i)).posVar := hlw₁ ▸ hp₁
        cases p with
        | nil => simp at hp'
        | cons a q' =>
          obtain ⟨ha, hq'⟩ := (RankedTree.cons_mem_posVar_node_iff σ₁ _ a q').mp hp'
          have hq_nil : q' = [] := Finset.mem_singleton.mp hq'
          subst hq_nil
          refine preRun_eq_of_yield_eq_of_stateAt_eq hWTA (sub₁ [a] hp₁) (sub₂ [a] hp₂)
            (hmk₁.2.2.2 [a] hp₁) (hmk₂.2.2.2 [a] hp₂) (congrFun hch_y ⟨a, ha⟩) fun q hq ↦ ?_
          have hq_mem : a :: q ∈ (PreRun.mk r₁ sub₁).yield.pos := by
            rw [hy₁]
            exact (RankedTree.cons_mem_pos_node_iff σ₁ _ a q).mpr ⟨ha, hq⟩
          have hs := hst (a :: q) hq_mem
          simpa [PreRun.stateAt_cons, hp₁, hp₂] using hs

/-- Remark (`rm:tetris-free and h-unamb`, `main.tex:948-954`): every `h`-unambiguous `WTA` is
unambiguous. -/
theorem WTAh.isUnambiguous_of_isHomUnambiguous {A : WTAh S rk₁ Q} (hWTA : A.IsWTA)
    {h : TreeHom rk₁ rk₂} (hhunamb : A.IsHomUnambiguous h) :
    A.IsUnambiguous := by
  rw [WTAh.isUnambiguous_iff]
  intro s ρ₁ ρ₂ hacc₁ hacc₂ hy₁ hy₂
  have hval₁ := ((WTAh.isAcceptingRun_iff A ρ₁).mp hacc₁).1
  have hval₂ := ((WTAh.isAcceptingRun_iff A ρ₂).mp hacc₂).1
  have hst := hhunamb s s rfl ρ₁ ρ₂ hacc₁ hacc₂ hy₁ hy₂
  exact preRun_eq_of_yield_eq_of_stateAt_eq hWTA ρ₁ ρ₂ hval₁ hval₂ (hy₁.trans hy₂.symm)
    (hy₁ ▸ hst)

private theorem homRun_eq_of_tetrisFree_of_stateAt_eq [Fintype Δ]
    [DecidableEq Γ] [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting) (htf : h.IsTetrisFree) :
    ∀ (ρ₁ ρ₂ : PreRun rk₁ Q) (hval₁ : PreRun.IsValidRun A.rules ρ₁)
      (hval₂ : PreRun.IsValidRun A.rules ρ₂),
      h.eval ρ₁.yield = h.eval ρ₂.yield →
      (∀ p ∈ ρ₁.yield.pos, ρ₁.stateAt p = ρ₂.stateAt p) →
      homRun A hWTA h hne ρ₁ hval₁ = homRun A hWTA h hne ρ₂ hval₂
  | .mk r₁ sub₁, .mk r₂ sub₂, hval₁, hval₂, heval, hst => by
    have hmk₁ := (PreRun.isValidRun_mk A.rules r₁ sub₁).mp hval₁
    have hmk₂ := (PreRun.isValidRun_mk A.rules r₂ sub₂).mp hval₂
    have hw₁ := (WTAh.isWTA_iff A).mp hWTA r₁ hmk₁.1
    have hw₂ := (WTAh.isWTA_iff A).mp hWTA r₂ hmk₂.1
    cases hl₁ : r₁.lhs with
    | var _ => have hv := r₁.lhs_not_var; rw [hl₁, RankedTree.isVar_var] at hv; cases hv
    | node σ₁ ch₁ =>
      cases hl₂ : r₂.lhs with
      | var _ => have hv := r₂.lhs_not_var; rw [hl₂, RankedTree.isVar_var] at hv; cases hv
      | node σ₂ ch₂ =>
        have hlw₁ := Rule.lhs_eq_mkWTA_of_isDepthOne hw₁.2 hl₁
        have hlw₂ := Rule.lhs_eq_mkWTA_of_isDepthOne hw₂.2 hl₂
        have hy₁ := yield_mk_of_lhs_wta (sub := sub₁) hlw₁
        have hy₂ := yield_mk_of_lhs_wta (sub := sub₂) hlw₂
        rw [hy₁, hy₂] at heval
        obtain ⟨hrk, hmap, hch_eval⟩ := TreeHom.eval_child_eq_of_tetrisFree hnd htf heval
        have htg : r₁.target = r₂.target :=
          Option.some.inj (hst [] (RankedTree.nil_mem_pos _))
        have hqs : ∀ i : Fin (rk₁ σ₁),
            Rule.wtaChildState hw₁.2 hl₁ i =
              Rule.wtaChildState hw₂.2 hl₂ (Fin.cast hrk i) := by
          intro i
          have hp_mem : [i.val] ∈ (PreRun.mk r₁ sub₁).yield.pos := by
            rw [hy₁]
            exact (RankedTree.cons_mem_pos_node_iff σ₁ _ i.val []).mpr
              ⟨i.isLt, RankedTree.nil_mem_pos _⟩
          have hi₁ : [i.val] ∈ r₁.lhs.posVar := by
            rw [hlw₁]
            exact (RankedTree.cons_mem_posVar_node_iff σ₁ _ i.val []).mpr ⟨i.isLt, by simp⟩
          have hlt₂ : i.val < rk₁ σ₂ := (Fin.cast hrk i).isLt
          have hi₂ : [i.val] ∈ r₂.lhs.posVar := by
            rw [hlw₂]
            exact (RankedTree.cons_mem_posVar_node_iff σ₂ _ i.val []).mpr ⟨hlt₂, by simp⟩
          have hs := hst [i.val] hp_mem
          simp only [PreRun.stateAt_cons, hi₁, hi₂, ↓reduceDIte, PreRun.stateAt_nil] at hs
          have ht₁ : (sub₁ [i.val] hi₁).target = Rule.wtaChildState hw₁.2 hl₁ i := by
            have hv := hmk₁.2.1 [i.val] hi₁
            rw [hlw₁] at hv
            exact Option.some.inj (by simpa [i.isLt] using hv.symm)
          have ht₂ : (sub₂ [i.val] hi₂).target =
              Rule.wtaChildState hw₂.2 hl₂ (Fin.cast hrk i) := by
            have hv := hmk₂.2.1 [i.val] hi₂
            rw [hlw₂] at hv
            simp only [RankedTree.varAt_node_cons, hlt₂, ↓reduceDIte, RankedTree.varAt_var_nil,
              Option.some.injEq] at hv
            exact hv.symm
          rw [ht₁, ht₂] at hs
          exact Option.some.inj hs
        have hrr_eq : homRunRule h hne r₁ hw₁.2 = homRunRule h hne r₂ hw₂.2 := by
          rw [homRunRule_eq h hne hw₁.2 hl₁, homRunRule_eq h hne hw₂.2 hl₂, htg]
          exact homRuleOfSym_eq_of_mapSymNat_eq hrk hmap hqs
        have hm := TreeHom.mapSym_eq_of_mapSymNat_eq hrk hmap
        have hcast_inj : Function.Injective (Fin.cast hrk.symm) :=
          (Fin.castOrderIso hrk.symm).injective
        rw [homRun_eq_mk_child A hWTA h hne hval₁, homRun_eq_mk_child A hWTA h hne hval₂]
        refine PreRun.mk_eq_of_eq hrr_eq fun p hp₁ hp₂ ↦ ?_
        have hp_u₁ : p ∈ (h.mapSym σ₁).posVar := by
          rw [homRunRule_eq h hne hw₁.2 hl₁, posVar_homRuleOfSym] at hp₁
          exact hp₁
        obtain ⟨i, hi₁⟩ := Option.isSome_iff_exists.mp
          ((RankedTree.mem_posVar_iff_isSome_varAt (h.mapSym σ₁) p).mp hp_u₁)
        have hi₂ : (h.mapSym σ₂).varAt p = some (Fin.cast hrk i) := by
          have hv := congrArg (fun t : RankedTree rk₂ (Fin (rk₁ σ₁)) ↦ t.varAt p) hm
          rw [hi₁, RankedTree.varAt_mapVar] at hv
          cases h2 : (h.mapSym σ₂).varAt p with
          | none => simp [h2] at hv
          | some j =>
            simp only [h2, Option.map_some, Option.some.injEq] at hv
            congr 1
            exact Fin.ext (by simpa using congrArg Fin.val hv.symm)
        have hfp_eq : firstPosOfVar (h.mapSym σ₁) i =
            firstPosOfVar (h.mapSym σ₂) (Fin.cast hrk i) := by
          rw [hm]
          have h1 := firstPosOfVar_mapVar_of_injective hcast_inj (h.mapSym σ₂) (Fin.cast hrk i)
          simpa using h1
        rw [child_homRun_mk A hWTA h hne hval₁ hl₁ _ hi₁,
          child_homRun_mk A hWTA h hne hval₂ hl₂ _ hi₂]
        simp only [hfp_eq]
        split_ifs
        · refine homRun_eq_of_tetrisFree_of_stateAt_eq A hWTA h hne hnd htf _ _ _ _
            (hch_eval i) fun q hq ↦ ?_
          have hq_mem : i.val :: q ∈ (PreRun.mk r₁ sub₁).yield.pos := by
            rw [hy₁]
            exact (RankedTree.cons_mem_pos_node_iff σ₁ _ i.val q).mpr ⟨i.isLt, hq⟩
          have hi₁_p : [i.val] ∈ r₁.lhs.posVar := by
            rw [hlw₁]
            exact (RankedTree.cons_mem_posVar_node_iff σ₁ _ i.val []).mpr ⟨i.isLt, by simp⟩
          have hi₂_p : [(Fin.cast hrk i).val] ∈ r₂.lhs.posVar := by
            rw [hlw₂]
            exact (RankedTree.cons_mem_posVar_node_iff σ₂ _ (Fin.cast hrk i).val []).mpr
              ⟨(Fin.cast hrk i).isLt, by simp⟩
          have hs := hst (i.val :: q) hq_mem
          have hv_eq : (Fin.cast hrk i).val = i.val := rfl
          simpa [PreRun.stateAt_cons, hi₁_p, hv_eq ▸ hi₂_p] using hs
        · exact congrArg (WTAh.sinkRun none) (hch_eval i)

/-- Proposition (`prop:tetris and unamb`, `main.tex:959-964`): if `h` is a nonerasing,
nondeleting, tetris-free tree homomorphism and `A` is an `h`-unambiguous `WTA`, then the
eq-restricted `WTAh` `homImageWTAh A hWTA h hne` recognizing `h_⟦A⟧` is unambiguous. -/
theorem isUnambiguous_homImageWTAh [Finite Γ] [Fintype Δ]
    [DecidableEq Δ] [DecidableEq Q]
    (A : WTAh S rk₁ Q) (hWTA : A.IsWTA)
    (h : TreeHom rk₁ rk₂) (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (htf : h.IsTetrisFree) (hhunamb : A.IsHomUnambiguous h) :
    (homImageWTAh A hWTA h hne).IsUnambiguous := by
  classical
  rw [WTAh.isUnambiguous_iff]
  intro t ϑ₁ ϑ₂ hacc₁ hacc₂ hy₁ hy₂
  obtain ⟨ρ₁, hval₁, hρ₁, hhom₁, hev₁⟩ :=
    exists_acceptingRun_homRun_eq A hWTA h hne hnd hacc₁
  obtain ⟨ρ₂, hval₂, hρ₂, hhom₂, hev₂⟩ :=
    exists_acceptingRun_homRun_eq A hWTA h hne hnd hacc₂
  have hev : h.eval ρ₁.yield = h.eval ρ₂.yield :=
    hev₁.trans (hy₁.trans (hy₂.symm.trans hev₂.symm))
  have hst := hhunamb ρ₁.yield ρ₂.yield hev ρ₁ ρ₂ hρ₁ hρ₂ rfl rfl
  rw [← hhom₁, ← hhom₂]
  exact homRun_eq_of_tetrisFree_of_stateAt_eq A hWTA h hne hnd htf ρ₁ ρ₂ hval₁ hval₂ hev hst

end HomUnambiguity

end Papers.arxiv_2309_02761

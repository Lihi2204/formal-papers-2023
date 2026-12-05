module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "View-Based
   Axiomatic Reasoning for PSO (Extended Version)", arXiv:2301.07967,
   https://arxiv.org/abs/2301.07967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07967.Axioms
public import Papers.arxiv_2301_07967.Simulation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Prophetic PSO Axiom Verification (Theorem `th:psoaxioms`)

This module formalizes Theorem `th:psoaxioms` and Appendix A.2 of Lara Bargmann and Heike Wehrheim,
*View-Based Axiomatic Reasoning for PSO (Extended Version)* (`arXiv:2301.07967`):

- `flPP_le_vps`, `flPPWf_le_vps`: `FL_{PP} ⊆ β` (`main.tex:666`).
- Verification of all 14 axioms of levels `Core` (**C1**–**C4**), `SharedVars`
  (**SV1**–**SV2**, **RW1**–**RW7**), and `Fences` (**FNC**) for the well-formed Prophetic PSO
  transition system `tsPPWf` (which is trace-equivalent to `tsPSO` by `traceEquiv_pso_ppWf`)
  using `vmaxPPWf` and the repaired interference relation `interfPPWf` (`ppso_satisfies_fences`).
- Disproof of **MP** (`ppso_not_satisfies_msgPassing`, `main.tex:673-674`) for every nonempty
  compatible synchronization relation `sync`, and the combined Theorem `th:psoaxioms`
  (`pso_axioms_theorem`).

Counterexample witnesses for the literal Figure 9 interference relation (`interfPPLiteral`) and
raw `tsPP` **C2** are placed in `Papers.arxiv_2301_07967.PPSOCounterexamples`.
-/

public section

namespace Papers.arxiv_2301_07967

universe u v w z

private theorem getLast_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) : l₁.getLast h1 = l₂.getLast h2 := by
  subst h; rfl

section FlushInvariants

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Single-step PPSO flushes preserve `maxTS t x`. -/
private theorem ppFlushStep_preserves_maxTS [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t t₀ : Tid} {x : VarG}
    (hmax : σ ∈ maxTS t x) (hstep : PPFlushStep σ t₀ σ') :
    σ' ∈ maxTS t x := by
  rw [mem_maxTS_iff] at hmax ⊢
  cases hstep with
  | @flush x₀ v₀ q₀ w₀ hwb_eq hnf =>
    let τ : PPState Tid VarG Val := ⟨Function.update σ.s x₀ v₀, updateBuf σ.wb t₀ x₀ w₀⟩
    change (∃ hne : τ.wb t x ≠ [],
      ∀ t' v' q', (v', q') ∈ τ.wb t' x → q' ≤ ((τ.wb t x).getLast hne).2) ∨
      (∀ t', τ.wb t' x = [])
    rcases hmax with ⟨hne, hle⟩ | hall_empty
    · by_cases htx : t₀ = t ∧ x₀ = x
      · rcases htx with ⟨rfl, rfl⟩
        cases w₀ with
        | nil =>
          right
          intro t'
          by_cases ht' : t' = t₀
          · subst ht'; simp [τ]
          · simp only [τ, updateBuf_of_ne _ _ (Or.inl ht')]
            by_contra hne'
            obtain ⟨⟨v', q'⟩, hmem'⟩ := List.exists_mem_of_ne_nil _ hne'
            have hlast_eq : ((σ.wb t₀ x₀).getLast hne).2 = q₀ := by
              simp [hwb_eq]
            have hle' : q' ≤ q₀ := hlast_eq ▸ hle t' v' q' hmem'
            obtain ⟨v₁, q₁, w₁, hwb₁, hlt₁⟩ := nextFlush_iff.mp hnf
            rw [hwb_eq] at hwb₁
            have hq₁ : q₁ = q₀ := (Prod.mk.inj (List.cons.inj hwb₁).1).2.symm
            have hlt' : q₀ < q' := hq₁ ▸ hlt₁ t' x₀ v' q' hmem' (Or.inl ht')
            linarith
        | cons hd tl =>
          left
          have hne' : τ.wb t₀ x₀ ≠ [] := by simp [τ]
          refine ⟨hne', fun t' v' q' hmem' ↦ ?_⟩
          have hlast_eq : (τ.wb t₀ x₀).getLast hne' = (σ.wb t₀ x₀).getLast hne := by
            simp [τ, hwb_eq]
          rw [hlast_eq]
          by_cases ht' : t' = t₀
          · subst ht'
            simp only [τ, updateBuf_self] at hmem'
            exact hle t' v' q' (by rw [hwb_eq]; exact List.mem_cons_of_mem _ hmem')
          · simp only [τ, updateBuf_of_ne _ _ (Or.inl ht')] at hmem'
            exact hle t' v' q' hmem'
      · left
        have hne_tx : t ≠ t₀ ∨ x ≠ x₀ := by
          rcases not_and_or.mp htx with h | h
          · exact Or.inl (Ne.symm h)
          · exact Or.inr (Ne.symm h)
        have hwb_same : τ.wb t x = σ.wb t x := updateBuf_of_ne _ _ hne_tx
        have hne' : τ.wb t x ≠ [] := by rw [hwb_same]; exact hne
        refine ⟨hne', fun t' v' q' hmem' ↦ ?_⟩
        rw [getLast_congr hwb_same hne' hne]
        by_cases htx' : t' = t₀ ∧ x = x₀
        · rcases htx' with ⟨rfl, rfl⟩
          simp only [τ, updateBuf_self] at hmem'
          exact hle t' v' q' (by rw [hwb_eq]; exact List.mem_cons_of_mem _ hmem')
        · simp only [τ, updateBuf_of_ne _ _ (not_and_or.mp htx')] at hmem'
          exact hle t' v' q' hmem'
    · right
      intro t'
      by_cases htx : t' = t₀ ∧ x = x₀
      · rcases htx with ⟨rfl, rfl⟩
        rw [hall_empty t'] at hwb_eq
        cases hwb_eq
      · simp only [τ, updateBuf_of_ne _ _ (not_and_or.mp htx)]
        exact hall_empty t'

/-- Reflexive-transitive PPSO flushes `FL_{PP}` preserve `maxTS t x`. -/
theorem flPP_preserves_maxTS [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid} {x : VarG}
    (hmax : σ ∈ maxTS t x) (hfl : flPP σ σ') :
    σ' ∈ maxTS t x := by
  rw [flPP_iff] at hfl
  induction hfl with
  | refl => exact hmax
  | tail _ hstep ih =>
    obtain ⟨_, hflush⟩ := hstep
    exact ppFlushStep_preserves_maxTS ih hflush

/-- Reflexive-transitive PPSO flushes `FL_{PP}` preserve `vmaxPP t a`. -/
theorem flPP_preserves_vmaxPP [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid} {a : Act VarG VarL Val}
    (hvm : σ ∈ vmaxPP t a) (hfl : flPP σ σ') :
    σ' ∈ vmaxPP t a := by
  cases a with
  | rd x r v =>
    rw [vmaxPP_rd] at hvm ⊢
    exact flPP_preserves_maxTS hvm hfl
  | wr x v =>
    rw [vmaxPP_wr] at hvm ⊢
    exact flPP_preserves_maxTS hvm hfl
  | fence =>
    rw [vmaxPP_fence]
    trivial

/-- `FL_{PP} ⊆ β_{PP}` on raw `tsPP` (`main.tex:666`). -/
theorem flPP_le_vps [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    (flPP : PPState Tid VarG Val → PPState Tid VarG Val → Prop) ≤
      vps (tsPP Tid VarG VarL Val) vmaxPP := by
  refine le_vps_of_isVpsCandidate ⟨?_, ?_⟩
  · intro t a
    rintro σ σ₂ ⟨σ₁, hfl₁, hT⟩
    obtain ⟨σ₁', hfl₂, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT
    exact ⟨σ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ⟨σ₁', flPP_trans hfl₁ hfl₂, hact⟩, flPP_refl σ₂⟩
  · intro t a σ hσ
    rw [mem_wlp_iff]
    intro σ' hfl
    exact flPP_preserves_vmaxPP hσ hfl

/-- Well-formed restriction of `flPP` is contained in `vps (tsPPWf ...) vmaxPPWf`. -/
theorem flPPWf_le_vps [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    (fun σ σ' : PPWfState Tid VarG Val ↦ flPP σ.val σ'.val) ≤
      vps (tsPPWf Tid VarG VarL Val) vmaxPPWf := by
  refine le_vps_of_isVpsCandidate ⟨?_, ?_⟩
  · intro t a
    rintro σ σ₂ ⟨σ₁, hfl₁, hT⟩
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁', hfl₂, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    refine ⟨σ₂, ?_, flPP_refl σ₂.val⟩
    exact (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
        ⟨σ₁', flPP_trans hfl₁ hfl₂, hact⟩)
  · intro t a σ hσ
    rw [mem_wlp_iff]
    intro σ' hfl
    rw [mem_vmaxPPWf_iff] at hσ ⊢
    exact flPP_preserves_vmaxPP hσ hfl

/-- Single-step PPSO flushes preserve `ppVal σ t x` when `σ ∈ maxTS t x`. -/
private theorem ppFlushStep_preserves_ppVal_of_maxTS [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t t₀ : Tid} {x : VarG}
    (hmax : σ ∈ maxTS t x) (hstep : PPFlushStep σ t₀ σ') :
    ppVal σ' t x = ppVal σ t x := by
  rw [mem_maxTS_iff] at hmax
  cases hstep with
  | @flush x₀ v₀ q₀ w₀ hwb_eq _ =>
    let τ : PPState Tid VarG Val := ⟨Function.update σ.s x₀ v₀, updateBuf σ.wb t₀ x₀ w₀⟩
    change ppVal τ t x = ppVal σ t x
    rcases hmax with ⟨hne, _⟩ | hall_empty
    · by_cases htx : t₀ = t ∧ x₀ = x
      · rcases htx with ⟨rfl, rfl⟩
        cases w₀ with
        | nil =>
          have h1 : τ.wb t₀ x₀ = [] := updateBuf_self _ _ _ _
          rw [ppVal_of_nil h1, ppVal_of_append_singleton (l := []) (by simpa using hwb_eq)]
          simp [τ]
        | cons hd tl =>
          have hne' : τ.wb t₀ x₀ ≠ [] := by simp [τ]
          rw [ppVal_of_ne_nil hne', ppVal_of_ne_nil hne]
          simp [τ, hwb_eq]
      · have hne_tx : t ≠ t₀ ∨ x ≠ x₀ := by
          rcases not_and_or.mp htx with h | h
          · exact Or.inl (Ne.symm h)
          · exact Or.inr (Ne.symm h)
        have hwb_same : τ.wb t x = σ.wb t x := updateBuf_of_ne _ _ hne_tx
        have hne' : τ.wb t x ≠ [] := by rw [hwb_same]; exact hne
        rw [ppVal_of_ne_nil hne', ppVal_of_ne_nil hne, getLast_congr hwb_same hne' hne]
    · have hx_ne : x ≠ x₀ := by
        rintro rfl
        rw [hall_empty t₀] at hwb_eq
        cases hwb_eq
      have hwb' : τ.wb t x = [] := by
        simp only [τ, updateBuf_of_ne _ _ (Or.inr hx_ne)]
        exact hall_empty t
      rw [ppVal_of_nil hwb', ppVal_of_nil (hall_empty t)]
      simp [τ, Function.update_of_ne hx_ne]

/-- Reflexive-transitive flushes preserve `ppVal σ t x` when `σ ∈ maxTS t x`. -/
theorem flPP_preserves_ppVal_of_maxTS [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid} {x : VarG}
    (hmax : σ ∈ maxTS t x) (hfl : flPP σ σ') :
    ppVal σ' t x = ppVal σ t x := by
  rw [flPP_iff] at hfl
  induction hfl with
  | refl => rfl
  | @tail b c hfl_b hstep ih =>
    obtain ⟨_, hflush⟩ := hstep
    have hmax_b : b ∈ maxTS t x := flPP_preserves_maxTS hmax ((flPP_iff).mpr hfl_b)
    exact (ppFlushStep_preserves_ppVal_of_maxTS hmax_b hflush).trans ih

end FlushInvariants

/-! ### Flush Reordering and Well-Formed Drain Lemmas -/

section FlushReordering

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Helper: flushing preserves a shared-memory overwrite `(σ₁.wb = σ.wb ∧ σ₁.s = update σ.s x v)`
up to becoming identical once any flush to `x` occurs. -/
private theorem flPP_comm_memOverwrite [DecidableEq Tid] [DecidableEq VarG]
    {σ σ₁ σ₂ : PPState Tid VarG Val} {x : VarG} {v : Val}
    (hwb : σ₁.wb = σ.wb) (hs : σ₁.s = Function.update σ.s x v)
    (hfl : flPP σ₁ σ₂) :
    ∃ τ₂, flPP σ τ₂ ∧ τ₂.wb = σ₂.wb ∧
      (∀ y, y ≠ x → τ₂.s y = σ₂.s y) ∧ (τ₂.s x = σ₂.s x ∨ σ₂.s x = v) := by
  rw [flPP_iff] at hfl
  induction hfl with
  | refl =>
    refine ⟨σ, flPP_refl σ, hwb.symm, ?_, Or.inr (by rw [hs]; simp)⟩
    intro y hy
    rw [hs, Function.update_of_ne hy]
  | @tail b c _ hstep ih =>
    obtain ⟨τb, hfl_τ, hwb_τ, hs_ne, hs_x⟩ := ih
    obtain ⟨t₀, hflush⟩ := hstep
    cases hflush with
    | @flush x₀ v₀ q₀ w₀ hwb_eq hnf =>
      have hwb_τ_eq : τb.wb t₀ x₀ = (v₀, q₀) :: w₀ := by rw [hwb_τ, hwb_eq]
      have hnf_τ : nextFlush τb t₀ x₀ := by
        rw [nextFlush_iff] at hnf ⊢
        simpa only [hwb_τ] using hnf
      let τc : PPState Tid VarG Val := ⟨Function.update τb.s x₀ v₀, updateBuf τb.wb t₀ x₀ w₀⟩
      have hstep_τ : PPFlushStep τb t₀ τc := PPFlushStep.flush hwb_τ_eq hnf_τ
      refine ⟨τc, flPP_trans hfl_τ (flPP_single hstep_τ), by simp [τc, hwb_τ], ?_, ?_⟩
      · intro y hy
        by_cases hy0 : y = x₀
        · subst hy0; simp [τc]
        · simp only [τc, Function.update_of_ne hy0]
          exact hs_ne y hy
      · by_cases hx0 : x = x₀
        · subst hx0; left; simp [τc]
        · simp only [τc, Function.update_of_ne hx0]
          exact hs_x

/-- Key flush-reordering lemma (**Lemma A**): given a `PP-Write` `σ ⇝^{wr(x,v), t'} σ₁` appending
`(v, q)` with `fresh σ t' x q` and a flush sequence `flPP σ₁ σ₂`, either `(v, q)` was not flushed
(so `flPP σ τ₂` and `τ₂ ⇝^{wr(x,v), t'} σ₂` with the same timestamp `q`), or `(v, q)` was flushed
(so `flPP σ τ₂` with `τ₂.wb = σ₂.wb`, `τ₂.s` agreeing with `σ₂.s` off `x`, and either
`τ₂.s x = σ₂.s x` or `σ₂.s x = v`). Moreover, if every entry for `x` in `σ` has timestamp `< q`,
then in the flushed case all buffers for `x` in `σ₂` are empty and `σ₂.s x = v`. -/
private theorem flPP_remove_appended_entry [DecidableEq Tid] [DecidableEq VarG]
    {σ σ₁ σ₂ : PPState Tid VarG Val} {t' : Tid} {x : VarG} {v : Val} {q : ℚ}
    (hfresh : fresh σ t' x q)
    (hσ₁ : σ₁ = ⟨σ.s, updateBuf σ.wb t' x (σ.wb t' x ++ [(v, q)])⟩)
    (hfl : flPP σ₁ σ₂) :
    (∃ τ₂, flPP σ τ₂ ∧ fresh τ₂ t' x q ∧
      σ₂ = ⟨τ₂.s, updateBuf τ₂.wb t' x (τ₂.wb t' x ++ [(v, q)])⟩ ∧
      (∀ t'' v' q', (v', q') ∈ τ₂.wb t'' x → (v', q') ∈ σ.wb t'' x)) ∨
    (∃ τ₂, flPP σ τ₂ ∧ τ₂.wb = σ₂.wb ∧
      (∀ y, y ≠ x → τ₂.s y = σ₂.s y) ∧ (τ₂.s x = σ₂.s x ∨ σ₂.s x = v) ∧
      ((∀ t'' v' q', (v', q') ∈ σ.wb t'' x → q' < q) →
        (∀ t'', σ₂.wb t'' x = []) ∧ σ₂.s x = v)) := by
  rw [flPP_iff] at hfl
  induction hfl with
  | refl =>
    left
    exact ⟨σ, flPP_refl σ, hfresh, hσ₁, fun _ _ _ h ↦ h⟩
  | @tail b c _ hstep ih =>
    obtain ⟨t₀, hflush⟩ := hstep
    cases hflush with
    | @flush x₀ v₀ q₀ w₀ hwb_eq hnf =>
      rcases ih with ⟨τb, hfl_τ, hfresh_τ, hb_eq, hsub_x⟩ |
        ⟨τb, hfl_τ, hwb_τ, hs_ne, hs_x, hmax_bonus⟩
      · -- Case 1: `(v, q)` has not been flushed yet in `b`.
        by_cases htx : t₀ = t' ∧ x₀ = x
        · rcases htx with ⟨rfl, rfl⟩
          have hwb_b : b.wb t₀ x₀ = τb.wb t₀ x₀ ++ [(v, q)] := by
            rw [hb_eq]; simp
          cases hτbuf : τb.wb t₀ x₀ with
          | nil =>
            -- `(v, q)` itself is being flushed now! Transition to Case 2.
            rw [hτbuf, List.nil_append] at hwb_b
            rw [hwb_b] at hwb_eq
            rcases List.cons.inj hwb_eq with ⟨hpair, hw0⟩
            rcases Prod.mk.inj hpair with ⟨hv0, hq0⟩
            have hv_eq : v₀ = v := hv0.symm
            have hq_eq : q₀ = q := hq0.symm
            have hw_eq : w₀ = [] := hw0.symm
            subst hv_eq; subst hq_eq; subst hw_eq
            right
            refine ⟨τb, hfl_τ, ?_, ?_, Or.inr (by simp), ?_⟩
            · funext t₁ x₁
              by_cases htx1 : t₁ = t₀ ∧ x₁ = x₀
              · rcases htx1 with ⟨rfl, rfl⟩
                simp [hτbuf]
              · have hne1 := not_and_or.mp htx1
                simp only [updateBuf_of_ne _ _ hne1]
                rw [hb_eq]
                simp [updateBuf_of_ne _ _ hne1]
            · intro y hy
              rw [hb_eq]
              simp [Function.update_of_ne hy]
            · intro hlt_all
              refine ⟨fun t'' ↦ ?_, by simp⟩
              by_cases ht'' : t'' = t₀
              · subst ht''; simp
              · simp only [updateBuf_of_ne _ _ (Or.inl ht'')]
                rw [hb_eq]
                simp only [updateBuf_of_ne _ _ (Or.inl ht'')]
                by_contra hne''
                obtain ⟨⟨v', q'⟩, hmem'⟩ := List.exists_mem_of_ne_nil _ hne''
                have hlt1 : q' < q₀ := hlt_all t'' v' q' (hsub_x t'' v' q' hmem')
                obtain ⟨v₁, q₁, w₁, hwb₁, hlt₂⟩ := nextFlush_iff.mp hnf
                rw [hwb_b] at hwb₁
                have hq₁ : q₁ = q₀ := (Prod.mk.inj (List.cons.inj hwb₁).1).2.symm
                have hmem_b : (v', q') ∈ b.wb t'' x₀ := by
                  rw [hb_eq]
                  simp only [updateBuf_of_ne _ _ (Or.inl ht'')]
                  exact hmem'
                have hlt2 : q₀ < q' := hq₁ ▸ hlt₂ t'' x₀ v' q' hmem_b (Or.inl ht'')
                linarith
          | cons hd tl =>
            -- Flushing an earlier entry `hd = (v₀, q₀)` from `τb.wb t₀ x₀`, keeping `(v, q)`.
            rw [hτbuf, List.cons_append] at hwb_b
            rw [hwb_b] at hwb_eq
            rcases List.cons.inj hwb_eq with ⟨hhd, hw0⟩
            have hw_eq : w₀ = tl ++ [(v, q)] := hw0.symm
            subst hhd; subst hw_eq
            have hnf_τ : nextFlush τb t₀ x₀ := by
              rw [nextFlush_iff] at hnf ⊢
              obtain ⟨v₁, q₁, w₁, hwb₁, hlt₁⟩ := hnf
              rw [hwb_b] at hwb₁
              have hq₁ : q₁ = q₀ := (Prod.mk.inj (List.cons.inj hwb₁).1).2.symm
              refine ⟨v₀, q₀, tl, hτbuf, fun t₁ x₁ v' q' hmem' hne1 ↦ ?_⟩
              have hmem_b : (v', q') ∈ b.wb t₁ x₁ := by
                rw [hb_eq]; simp only [updateBuf_of_ne _ _ hne1]; exact hmem'
              exact hq₁ ▸ hlt₁ t₁ x₁ v' q' hmem_b hne1
            let τc : PPState Tid VarG Val :=
              ⟨Function.update τb.s x₀ v₀, updateBuf τb.wb t₀ x₀ tl⟩
            have hstep_τ : PPFlushStep τb t₀ τc := PPFlushStep.flush hτbuf hnf_τ
            have hfresh_c : fresh τc t₀ x₀ q := by
              obtain ⟨hall, hgt⟩ := fresh_iff.mp hfresh_τ
              rw [fresh_iff]
              refine ⟨fun t₁ x₁ v' hmem' ↦ ?_, fun v' q' hmem' ↦ ?_⟩
              · by_cases htx1 : t₁ = t₀ ∧ x₁ = x₀
                · rcases htx1 with ⟨rfl, rfl⟩
                  simp only [τc, updateBuf_self] at hmem'
                  exact hall t₁ x₁ v' (by rw [hτbuf]; exact List.mem_cons_of_mem _ hmem')
                · simp only [τc, updateBuf_of_ne _ _ (not_and_or.mp htx1)] at hmem'
                  exact hall t₁ x₁ v' hmem'
              · simp only [τc, updateBuf_self] at hmem'
                exact hgt v' q' (by rw [hτbuf]; exact List.mem_cons_of_mem _ hmem')
            left
            refine ⟨τc, flPP_trans hfl_τ (flPP_single hstep_τ), hfresh_c, ?_, ?_⟩
            · refine PPState.ext (by rw [hb_eq]) (funext fun t₁ ↦ funext fun x₁ ↦ ?_)
              by_cases htx1 : t₁ = t₀ ∧ x₁ = x₀
              · rcases htx1 with ⟨rfl, rfl⟩; simp [τc]
              · have hne1 := not_and_or.mp htx1
                simp only [τc, updateBuf_of_ne _ _ hne1]
                rw [hb_eq]; simp [updateBuf_of_ne _ _ hne1]
            · intro t'' v' q' hmem'
              by_cases ht'' : t'' = t₀
              · subst ht''
                simp only [τc, updateBuf_self] at hmem'
                exact hsub_x t'' v' q' (by rw [hτbuf]; exact List.mem_cons_of_mem _ hmem')
              · simp only [τc, updateBuf_of_ne _ _ (Or.inl ht'')] at hmem'
                exact hsub_x t'' v' q' hmem'
        · -- Flushing a different buffer `(t₀, x₀) ≠ (t', x)`.
          have hne_tx : t₀ ≠ t' ∨ x₀ ≠ x := not_and_or.mp htx
          have hwb_τ_eq : τb.wb t₀ x₀ = (v₀, q₀) :: w₀ := by
            rw [hb_eq] at hwb_eq
            simpa only [updateBuf_of_ne _ _ hne_tx] using hwb_eq
          have hnf_τ : nextFlush τb t₀ x₀ := by
            rw [nextFlush_iff] at hnf ⊢
            obtain ⟨v₁, q₁, w₁, hwb₁, hlt₁⟩ := hnf
            rw [hwb_eq] at hwb₁
            have hq₁ : q₁ = q₀ := (Prod.mk.inj (List.cons.inj hwb₁).1).2.symm
            refine ⟨v₀, q₀, w₀, hwb_τ_eq, fun t₁ x₁ v' q' hmem' hne1 ↦ ?_⟩
            have hmem_b : (v', q') ∈ b.wb t₁ x₁ := by
              rw [hb_eq]
              by_cases htx1 : t₁ = t' ∧ x₁ = x
              · rcases htx1 with ⟨rfl, rfl⟩
                simp only [updateBuf_self]
                exact List.mem_append_left _ hmem'
              · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx1)]
                exact hmem'
            exact hq₁ ▸ hlt₁ t₁ x₁ v' q' hmem_b hne1
          let τc : PPState Tid VarG Val :=
            ⟨Function.update τb.s x₀ v₀, updateBuf τb.wb t₀ x₀ w₀⟩
          have hstep_τ : PPFlushStep τb t₀ τc := PPFlushStep.flush hwb_τ_eq hnf_τ
          have hfresh_c : fresh τc t' x q := by
            obtain ⟨hall, hgt⟩ := fresh_iff.mp hfresh_τ
            rw [fresh_iff]
            refine ⟨fun t₁ x₁ v' hmem' ↦ ?_, fun v' q' hmem' ↦ ?_⟩
            · by_cases htx1 : t₁ = t₀ ∧ x₁ = x₀
              · rcases htx1 with ⟨rfl, rfl⟩
                simp only [τc, updateBuf_self] at hmem'
                exact hall t₁ x₁ v' (by rw [hwb_τ_eq]; exact List.mem_cons_of_mem _ hmem')
              · simp only [τc, updateBuf_of_ne _ _ (not_and_or.mp htx1)] at hmem'
                exact hall t₁ x₁ v' hmem'
            · have hne_sym : t' ≠ t₀ ∨ x ≠ x₀ := hne_tx.imp Ne.symm Ne.symm
              simp only [τc, updateBuf_of_ne _ _ hne_sym] at hmem'
              exact hgt v' q' hmem'
          left
          refine ⟨τc, flPP_trans hfl_τ (flPP_single hstep_τ), hfresh_c, ?_, ?_⟩
          · refine PPState.ext (by rw [hb_eq]) (funext fun t₁ ↦ funext fun x₁ ↦ ?_)
            by_cases htx1 : t₁ = t₀ ∧ x₁ = x₀
            · rcases htx1 with ⟨rfl, rfl⟩
              simp [τc, updateBuf_of_ne _ _ hne_tx]
            · have hne1 := not_and_or.mp htx1
              by_cases htx2 : t₁ = t' ∧ x₁ = x
              · rcases htx2 with ⟨rfl, rfl⟩
                simp only [τc, updateBuf_self, updateBuf_of_ne _ _ hne1]
                rw [hb_eq]; simp
              · have hne2 := not_and_or.mp htx2
                simp only [τc, updateBuf_of_ne _ _ hne1, updateBuf_of_ne _ _ hne2]
                rw [hb_eq]; simp [updateBuf_of_ne _ _ hne2]
          · intro t'' v' q' hmem'
            by_cases htx1 : t'' = t₀ ∧ x = x₀
            · rcases htx1 with ⟨rfl, rfl⟩
              simp only [τc, updateBuf_self] at hmem'
              exact hsub_x t'' v' q' (by rw [hwb_τ_eq]; exact List.mem_cons_of_mem _ hmem')
            · simp only [τc, updateBuf_of_ne _ _ (not_and_or.mp htx1)] at hmem'
              exact hsub_x t'' v' q' hmem'
      · -- Case 2: `(v, q)` was already flushed before `b`.
        have hwb_τ_eq : τb.wb t₀ x₀ = (v₀, q₀) :: w₀ := by rw [hwb_τ, hwb_eq]
        have hnf_τ : nextFlush τb t₀ x₀ := by
          rw [nextFlush_iff] at hnf ⊢
          simpa only [hwb_τ] using hnf
        let τc : PPState Tid VarG Val :=
          ⟨Function.update τb.s x₀ v₀, updateBuf τb.wb t₀ x₀ w₀⟩
        have hstep_τ : PPFlushStep τb t₀ τc := PPFlushStep.flush hwb_τ_eq hnf_τ
        right
        refine ⟨τc, flPP_trans hfl_τ (flPP_single hstep_τ), by simp [τc, hwb_τ], ?_, ?_, ?_⟩
        · intro y hy
          by_cases hy0 : y = x₀
          · subst hy0; simp [τc]
          · simp only [τc, Function.update_of_ne hy0]
            exact hs_ne y hy
        · by_cases hx0 : x = x₀
          · subst hx0; left; simp [τc]
          · simp only [τc, Function.update_of_ne hx0]
            exact hs_x
        · intro hlt_all
          obtain ⟨hempty_b, hsb_x⟩ := hmax_bonus hlt_all
          have hx0 : x ≠ x₀ := by
            rintro rfl
            rw [hempty_b t₀] at hwb_eq
            cases hwb_eq
          refine ⟨fun t'' ↦ ?_, by simp [Function.update_of_ne hx0, hsb_x]⟩
          simp only [updateBuf_of_ne _ _ (Or.inr hx0)]
          exact hempty_b t''

/-- In a well-formed PPSO state, if any buffer contains an entry with timestamp `≤ q`, there is a
flushable buffer whose head has timestamp `≤ q`. -/
private theorem exists_flush_le_of_wellFormed
    {σ : PPState Tid VarG Val} (hwf : PPWellFormed σ) (q : ℚ)
    (hex : ∃ t x v' q', (v', q') ∈ σ.wb t x ∧ q' ≤ q) :
    ∃ t₀ x₀ v₀ q₀ w₀, σ.wb t₀ x₀ = (v₀, q₀) :: w₀ ∧ q₀ ≤ q ∧ nextFlush σ t₀ x₀ := by
  classical
  let supp : Finset (Tid × VarG) := hwf.finite_support.toFinset
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨t, x, v', q', hmem, _⟩ := hex
    refine ⟨(t, x), hwf.finite_support.mem_toFinset.mpr ?_⟩
    intro hempty; rw [hempty] at hmem; cases hmem
  let headTS : Tid × VarG → ℚ := fun p ↦
    match σ.wb p.1 p.2 with
    | [] => 0
    | (_, q') :: _ => q'
  obtain ⟨⟨t₀, x₀⟩, hmem₀, hmin₀⟩ := Finset.exists_min_image supp headTS hsupp_ne
  have hne₀ : σ.wb t₀ x₀ ≠ [] := hwf.finite_support.mem_toFinset.mp hmem₀
  cases hbuf₀ : σ.wb t₀ x₀ with
  | nil => exact absurd hbuf₀ hne₀
  | cons e₀ w₀ =>
    rcases e₀ with ⟨v₀, q₀⟩
    have hq₀_le_all : ∀ t' x' v' q', (v', q') ∈ σ.wb t' x' → q₀ ≤ q' := by
      intro t' x' v' q' hmem'
      have hne' : σ.wb t' x' ≠ [] := by intro h; rw [h] at hmem'; cases hmem'
      have hm' : (t', x') ∈ supp := hwf.finite_support.mem_toFinset.mpr hne'
      cases hbuf' : σ.wb t' x' with
      | nil => exact absurd hbuf' hne'
      | cons e₁ w₁ =>
        rcases e₁ with ⟨v₁, q₁⟩
        have hle1 : q₀ ≤ q₁ := by
          have := hmin₀ (t', x') hm'
          simpa [headTS, hbuf₀, hbuf'] using this
        rw [hbuf', List.mem_cons] at hmem'
        rcases hmem' with heq | htl
        · exact (Prod.mk.inj heq).2 ▸ hle1
        · have hp := hwf.pairwise_lt t' x'
          rw [hbuf', List.map_cons, List.pairwise_cons] at hp
          have hlt := hp.1 q' (List.mem_map_of_mem htl)
          linarith
    obtain ⟨t, x, v', q', hmem, hq'le⟩ := hex
    have hq₀_le : q₀ ≤ q := le_trans (hq₀_le_all t x v' q' hmem) hq'le
    refine ⟨t₀, x₀, v₀, q₀, w₀, hbuf₀, hq₀_le, ?_⟩
    rw [nextFlush_iff]
    refine ⟨v₀, q₀, w₀, hbuf₀, fun t' x' v' q' hmem' hne_tx ↦ ?_⟩
    have hle := hq₀_le_all t' x' v' q' hmem'
    refine lt_of_le_of_ne hle ?_
    intro heq
    subst heq
    have hmem₀_buf : (v₀, q₀) ∈ σ.wb t₀ x₀ := by rw [hbuf₀]; simp
    have ⟨ht, hx⟩ := hwf.disjoint_ts t' x' t₀ x₀ v' v₀ q₀ hmem' hmem₀_buf
    rcases hne_tx with hne_t | hne_x
    · exact hne_t ht
    · exact hne_x hx

/-- Total number of buffered entries across all buffers of a well-formed PPSO state. -/
private noncomputable def totalBufLen (σ : PPState Tid VarG Val) (hwf : PPWellFormed σ) : ℕ :=
  ∑ p ∈ hwf.finite_support.toFinset, (σ.wb p.1 p.2).length

private theorem totalBufLen_flush_lt [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid}
    (hwf : PPWellFormed σ) (hstep : PPFlushStep σ t σ') (hwf' : PPWellFormed σ') :
    totalBufLen σ' hwf' < totalBufLen σ hwf := by
  classical
  cases hstep with
  | @flush x v q w hwb_eq _ =>
    let τ : PPState Tid VarG Val := ⟨Function.update σ.s x v, updateBuf σ.wb t x w⟩
    change totalBufLen τ hwf' < totalBufLen σ hwf
    let s := hwf.finite_support.toFinset
    let s' := hwf'.finite_support.toFinset
    have hsub : s' ⊆ s := by
      rintro ⟨t', x'⟩ hp
      simp only [s, s', Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
      by_cases htx : t' = t ∧ x' = x
      · rcases htx with ⟨rfl, rfl⟩
        rw [hwb_eq]; simp
      · simpa only [τ, updateBuf_of_ne _ _ (not_and_or.mp htx)] using hp
    have hmem_tx : (t, x) ∈ s := by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [hwb_eq]; simp
    have hsum_s' : ∑ p ∈ s', (τ.wb p.1 p.2).length = ∑ p ∈ s, (τ.wb p.1 p.2).length := by
      refine Finset.sum_subset hsub ?_
      intro p _ hp'
      have hnil : τ.wb p.1 p.2 = [] := by
        by_contra hne
        exact hp' (hwf'.finite_support.mem_toFinset.mpr hne)
      rw [hnil]; rfl
    rw [totalBufLen, totalBufLen, hsum_s']
    refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(t, x), hmem_tx, ?_⟩
    · by_cases htx : p.1 = t ∧ p.2 = x
      · rcases p with ⟨t', x'⟩
        rcases htx with ⟨rfl, rfl⟩
        simp [τ, hwb_eq]
      · simp [τ, updateBuf_of_ne _ _ (not_and_or.mp htx)]
    · simp [τ, hwb_eq]

private theorem length_le_totalBufLen {σ : PPState Tid VarG Val} (hwf : PPWellFormed σ)
    {t : Tid} {x : VarG} (hne : σ.wb t x ≠ []) :
    (σ.wb t x).length ≤ totalBufLen σ hwf := by
  have hm : (t, x) ∈ hwf.finite_support.toFinset := hwf.finite_support.mem_toFinset.mpr hne
  exact Finset.single_le_sum (f := fun p : Tid × VarG ↦ (σ.wb p.1 p.2).length)
    (fun _ _ ↦ Nat.zero_le _) hm

/-- In any well-formed PPSO state `σ`, we can flush all entries with timestamp `≤ q`. -/
private theorem exists_flPP_all_gt [DecidableEq Tid] [DecidableEq VarG]
    {σ : PPState Tid VarG Val} (hwf : PPWellFormed σ) (q : ℚ) :
    ∃ τ, flPP σ τ ∧ ∀ t x v' q', (v', q') ∈ τ.wb t x → q < q' := by
  suffices h : ∀ n : ℕ, ∀ σ : PPState Tid VarG Val, (hwf : PPWellFormed σ) →
      totalBufLen σ hwf ≤ n →
      ∃ τ, flPP σ τ ∧ ∀ t x v' q', (v', q') ∈ τ.wb t x → q < q' from
    h (totalBufLen σ hwf) σ hwf le_rfl
  intro n; induction n with
  | zero =>
    intro σ hwf hlen
    refine ⟨σ, flPP_refl σ, fun t x v' q' hmem ↦ ?_⟩
    have hne : σ.wb t x ≠ [] := fun he ↦ by rw [he] at hmem; cases hmem
    have := List.length_pos_of_ne_nil hne; have := length_le_totalBufLen hwf hne; omega
  | succ k ih =>
    intro σ hwf hlen
    by_cases hex : ∃ t x v' q', (v', q') ∈ σ.wb t x ∧ q' ≤ q
    · obtain ⟨t₀, x₀, v₀, q₀, w₀, hwb_eq, _, hnf⟩ := exists_flush_le_of_wellFormed hwf q hex
      let σ₁ : PPState Tid VarG Val := ⟨Function.update σ.s x₀ v₀, updateBuf σ.wb t₀ x₀ w₀⟩
      have hstep : PPFlushStep σ t₀ σ₁ := PPFlushStep.flush hwb_eq hnf
      have hwf₁ := ppWellFormed_of_flush hwf hstep
      have hlt := totalBufLen_flush_lt hwf hstep hwf₁
      obtain ⟨τ, hfl, hgt⟩ := ih σ₁ hwf₁ (by omega)
      exact ⟨τ, flPP_trans (flPP_single hstep) hfl, hgt⟩
    · push Not at hex; exact ⟨σ, flPP_refl σ, hex⟩

/-- In any well-formed PPSO state `σ`, we can flush until every write buffer is empty. -/
private theorem exists_flPP_all_empty [DecidableEq Tid] [DecidableEq VarG]
    {σ : PPState Tid VarG Val} (hwf : PPWellFormed σ) :
    ∃ τ, flPP σ τ ∧ ∀ t x, τ.wb t x = [] := by
  suffices h : ∀ n : ℕ, ∀ σ : PPState Tid VarG Val, (hwf : PPWellFormed σ) →
      totalBufLen σ hwf ≤ n → ∃ τ, flPP σ τ ∧ ∀ t x, τ.wb t x = [] from
    h (totalBufLen σ hwf) σ hwf le_rfl
  intro n; induction n with
  | zero =>
    intro σ hwf hlen
    refine ⟨σ, flPP_refl σ, fun t x ↦ ?_⟩
    by_contra hne
    have := List.length_pos_of_ne_nil hne; have := length_le_totalBufLen hwf hne; omega
  | succ k ih =>
    intro σ hwf hlen
    by_cases hex : ∃ t x, σ.wb t x ≠ []
    · obtain ⟨t, x, hne⟩ := hex
      obtain ⟨⟨v', q'⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨t₀, x₀, v₀, q₀, w₀, hwb_eq, _, hnf⟩ :=
        exists_flush_le_of_wellFormed hwf q' ⟨t, x, v', q', hmem, le_rfl⟩
      let σ₁ : PPState Tid VarG Val := ⟨Function.update σ.s x₀ v₀, updateBuf σ.wb t₀ x₀ w₀⟩
      have hstep : PPFlushStep σ t₀ σ₁ := PPFlushStep.flush hwb_eq hnf
      have hwf₁ := ppWellFormed_of_flush hwf hstep
      have hlt := totalBufLen_flush_lt hwf hstep hwf₁
      obtain ⟨τ, hfl, hempty⟩ := ih σ₁ hwf₁ (by omega)
      exact ⟨τ, flPP_trans (flPP_single hstep) hfl, hempty⟩
    · push Not at hex; exact ⟨σ, flPP_refl σ, hex⟩

end FlushReordering

/-! ### Proof of Core, SharedVars, and Fences Axioms for PPSO (Theorem `th:psoaxioms`) -/

section PPSOAxioms

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Helper: `PP-Write` preserves `maxTS t y` for the writing thread `t`. -/
private theorem ppWrite_preserves_maxTS_self [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid} {x y : VarG} {v : Val}
    (hmax : σ ∈ maxTS t y) (hstep : PPActStep (VarL := VarL) σ t (.wr x v) σ') :
    σ' ∈ maxTS t y := by
  cases hstep with
  | @write _ _ q hfresh =>
    let τ : PPState Tid VarG Val := ⟨σ.s, updateBuf σ.wb t x (σ.wb t x ++ [(v, q)])⟩
    change τ ∈ maxTS t y
    rw [mem_maxTS_iff] at hmax ⊢
    by_cases hxy : y = x
    · subst hxy
      left
      have hne' : τ.wb t y ≠ [] := by simp [τ]
      refine ⟨hne', fun t' v' q' hmem' ↦ ?_⟩
      have hlast : (τ.wb t y).getLast hne' = (v, q) := by simp [τ]
      rw [hlast]
      by_cases ht' : t' = t
      · subst ht'
        simp only [τ, updateBuf_self, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem'
        rcases hmem' with hmem' | ⟨_, rfl⟩
        · exact le_of_lt ((fresh_iff.mp hfresh).2 v' q' hmem')
        · exact le_rfl
      · simp only [τ, updateBuf_of_ne _ _ (Or.inl ht')] at hmem'
        rcases hmax with ⟨hne, hle⟩ | hall_empty
        · have h1 := hle t' v' q' hmem'
          have h2 : ((σ.wb t y).getLast hne).2 < q :=
            (fresh_iff.mp hfresh).2 _ _ (List.getLast_mem hne)
          exact le_of_lt (lt_of_le_of_lt h1 h2)
        · rw [hall_empty t'] at hmem'; cases hmem'
    · rcases hmax with ⟨hne, hle⟩ | hall_empty
      · left
        have hwb_same : τ.wb t y = σ.wb t y := updateBuf_of_ne _ _ (Or.inr hxy)
        have hne' : τ.wb t y ≠ [] := by rw [hwb_same]; exact hne
        refine ⟨hne', fun t' v' q' hmem' ↦ ?_⟩
        rw [getLast_congr hwb_same hne' hne]
        simp only [τ, updateBuf_of_ne _ _ (Or.inr hxy)] at hmem'
        exact hle t' v' q' hmem'
      · right
        intro t'
        simp only [τ, updateBuf_of_ne _ _ (Or.inr hxy)]
        exact hall_empty t'

/-- Helper: `PP-Write` to `x` preserves `maxTS t y` for any thread `t` when `y ≠ x`. -/
private theorem ppWrite_preserves_maxTS_disjoint [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t t' : Tid} {x y : VarG} {v : Val}
    (hxy : y ≠ x) (hmax : σ ∈ maxTS t y) (hstep : PPActStep (VarL := VarL) σ t' (.wr x v) σ') :
    σ' ∈ maxTS t y := by
  cases hstep with
  | @write _ _ q _ =>
    let τ : PPState Tid VarG Val := ⟨σ.s, updateBuf σ.wb t' x (σ.wb t' x ++ [(v, q)])⟩
    change τ ∈ maxTS t y
    rw [mem_maxTS_iff] at hmax ⊢
    rcases hmax with ⟨hne, hle⟩ | hall_empty
    · left
      have hwb_same : τ.wb t y = σ.wb t y := updateBuf_of_ne _ _ (Or.inr hxy)
      have hne' : τ.wb t y ≠ [] := by rw [hwb_same]; exact hne
      refine ⟨hne', fun t'' v' q' hmem' ↦ ?_⟩
      rw [getLast_congr hwb_same hne' hne]
      simp only [τ, updateBuf_of_ne _ _ (Or.inr hxy)] at hmem'
      exact hle t'' v' q' hmem'
    · right
      intro t''
      simp only [τ, updateBuf_of_ne _ _ (Or.inr hxy)]
      exact hall_empty t''

/-- Helper: build `interfPP t' (wr x v) τ σ` when `τ` matches `σ` on `wb` and `s` off `x`. -/
private theorem interfPP_wr_of_mem_match [DecidableEq Tid] [DecidableEq VarG]
    {t' : Tid} {x : VarG} {v : Val} {τ σ : PPState Tid VarG Val}
    (hwb : τ.wb = σ.wb) (hs_ne : ∀ y, y ≠ x → τ.s y = σ.s y)
    (hs_x : τ.s x = σ.s x ∨ σ.s x = v) :
    interfPP (VarL := VarL) t' (.wr x v) τ σ := by
  rw [interfPP_wr_iff]
  rcases hs_x with hx_eq | hx_v
  · left
    exact PPState.ext (funext fun y' ↦ if h : y' = x then h ▸ hx_eq.symm else (hs_ne y' h).symm)
      hwb.symm
  · right; right
    refine ⟨hwb.symm, funext fun y' ↦ ?_⟩
    by_cases h : y' = x
    · subst h; simp [hx_v]
    · simp [Function.update_of_ne h, hs_ne y' h]

/-- Helper for **SV1** Case 2b / Disjunct 3: lift an action step when `τ₁` matches `σ₁'` on `wb` and
`s` off `x`. -/
private theorem ppso_sv1_mem_match [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {a : Act VarG VarL Val} {t t' : Tid} {x : VarG} {v : Val}
    (hdisj : a.disjointVar (.wr x v))
    {σ σ₁' σ₂ τ₁ : PPState Tid VarG Val}
    (hfl_τ : flPP σ τ₁) (hact : PPActStep σ₁' t a σ₂)
    (hwb_τ : τ₁.wb = σ₁'.wb)
    (hs_ne : ∀ y, y ≠ x → τ₁.s y = σ₁'.s y)
    (hs_x : τ₁.s x = σ₁'.s x ∨ σ₁'.s x = v) :
    Relation.Comp ((tsPP Tid VarG VarL Val).T t a)
      (interfPP (VarL := VarL) t' (.wr x v)) σ σ₂ := by
  cases hact with
  | @read y r u hv =>
    have hyx : y ≠ x := fun h ↦ by
      subst h
      exact (Act.disjointVar_iff _ _).mp hdisj y (Act.var_rd y r u) (Act.var_wr y v)
    have hval_eq : ppVal τ₁ t y = ppVal σ₁' t y :=
      ppVal_congr (hs_ne y hyx) (by rw [hwb_τ])
    refine ⟨τ₁, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mpr ⟨τ₁, hfl_τ, PPActStep.read (hv.trans hval_eq.symm)⟩,
      interfPP_wr_of_mem_match hwb_τ hs_ne hs_x⟩
  | fence hempty =>
    have hempty_τ : ∀ y, τ₁.wb t y = [] := fun y ↦ hwb_τ.symm ▸ hempty y
    refine ⟨τ₁, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mpr ⟨τ₁, hfl_τ, PPActStep.fence hempty_τ⟩,
      interfPP_wr_of_mem_match hwb_τ hs_ne hs_x⟩
  | @write y u qy hfresh_y =>
    have hfresh_y_τ : fresh τ₁ t y qy := by
      rw [fresh_iff] at hfresh_y ⊢; simpa only [hwb_τ] using hfresh_y
    let τ₂ : PPState Tid VarG Val :=
      ⟨τ₁.s, updateBuf τ₁.wb t y (τ₁.wb t y ++ [(u, qy)])⟩
    refine ⟨τ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mpr ⟨τ₁, hfl_τ, PPActStep.write hfresh_y_τ⟩,
      interfPP_wr_of_mem_match (by simp [τ₂, hwb_τ]) hs_ne hs_x⟩

/-- Helper: **SV1** on raw `PPState` using repaired `interfPP`. -/
private theorem ppso_sv1_raw [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    (a b : Act VarG VarL Val) (t t' : Tid) (hdisj : a.disjointVar b) :
    Relation.Comp (interfPP t' b) ((tsPP Tid VarG VarL Val).T t a) ≤
      Relation.Comp ((tsPP Tid VarG VarL Val).T t a) (interfPP t' b) := by
  cases b with
  | rd _ _ _ =>
    rintro σ σ₂ ⟨σ₁, hEq, hT⟩
    rw [interfPP_rd] at hEq
    subst hEq
    exact ⟨σ₂, hT, by rw [interfPP_rd]⟩
  | fence =>
    rintro σ σ₂ ⟨σ₁, hEq, hT⟩
    rw [interfPP_fence] at hEq
    subst hEq
    exact ⟨σ₂, hT, by rw [interfPP_fence]⟩
  | wr x v =>
    rintro σ σ₂ ⟨σ₁, hI, hT⟩
    obtain ⟨σ₁', hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT
    rcases (interfPP_wr_iff (VarL := VarL)).mp hI with rfl | hwr | ⟨hwb_eq, hs_eq⟩
    · exact ⟨σ₂, hT, (interfPP_wr_iff (VarL := VarL)).mpr (Or.inl rfl)⟩
    · cases hwr with
      | @write _ _ q hfresh =>
        rcases flPP_remove_appended_entry hfresh rfl hfl with
          ⟨τ₁, hfl_τ, hfresh_τ, hσ₁'_eq, _⟩ | ⟨τ₁, hfl_τ, hwb_τ, hs_ne, hs_x, _⟩
        · -- Subcase 2a: `(v, q)` was NOT flushed during `flPP σ₁ σ₁'`.
          cases hact with
          | @read y r u hv =>
            have hyx : y ≠ x := fun h ↦ by
              subst h
              exact (Act.disjointVar_iff _ _).mp hdisj y (Act.var_rd y r u) (Act.var_wr y v)
            have hval_eq : ppVal τ₁ t y = ppVal σ₂ t y :=
              ppVal_congr (by rw [hσ₁'_eq])
                (by rw [hσ₁'_eq]; exact (updateBuf_of_ne _ _ (Or.inr hyx)).symm)
            refine ⟨τ₁, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
              (Val := Val)).mpr ⟨τ₁, hfl_τ, PPActStep.read (hv.trans hval_eq.symm)⟩, ?_⟩
            rw [interfPP_wr_iff]
            exact Or.inr (Or.inl (hσ₁'_eq ▸ PPActStep.write hfresh_τ))
          | fence hempty =>
            have ht_ne : t ≠ t' := by
              rintro rfl
              have h := hempty x
              rw [hσ₁'_eq] at h
              simp at h
            have hempty_τ : ∀ y, τ₁.wb t y = [] := by
              intro y
              have h := hempty y
              rw [hσ₁'_eq] at h
              simpa only [updateBuf_of_ne _ _ (Or.inl ht_ne)] using h
            refine ⟨τ₁, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
              (Val := Val)).mpr ⟨τ₁, hfl_τ, PPActStep.fence hempty_τ⟩, ?_⟩
            rw [interfPP_wr_iff]
            exact Or.inr (Or.inl (hσ₁'_eq ▸ PPActStep.write hfresh_τ))
          | @write y u qy hfresh_y =>
            have hyx : y ≠ x := fun h ↦ by
              subst h
              exact (Act.disjointVar_iff _ _).mp hdisj y (Act.var_wr y u) (Act.var_wr y v)
            have hq_ne : qy ≠ q := by
              rintro rfl
              exact (fresh_iff.mp hfresh_y).1 t' x v (by rw [hσ₁'_eq]; simp)
            have hfresh_y_τ : fresh τ₁ t y qy := by
              obtain ⟨hall, hgt⟩ := fresh_iff.mp hfresh_y
              rw [fresh_iff]
              refine ⟨fun t₁ x₁ v' hmem' ↦ hall t₁ x₁ v' ?_, fun v' q' hmem' ↦ hgt v' q' ?_⟩
              · rw [hσ₁'_eq]
                by_cases htx1 : t₁ = t' ∧ x₁ = x
                · rcases htx1 with ⟨rfl, rfl⟩
                  simp only [updateBuf_self]
                  exact List.mem_append_left _ hmem'
                · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx1)]
                  exact hmem'
              · rw [hσ₁'_eq]
                simp only [updateBuf_of_ne _ _ (Or.inr hyx)]
                exact hmem'
            let τ₂ : PPState Tid VarG Val :=
              ⟨τ₁.s, updateBuf τ₁.wb t y (τ₁.wb t y ++ [(u, qy)])⟩
            have hfresh_q_τ₂ : fresh τ₂ t' x q := by
              obtain ⟨hall, hgt⟩ := fresh_iff.mp hfresh_τ
              rw [fresh_iff]
              refine ⟨fun t₁ x₁ v' hmem' ↦ ?_, fun v' q' hmem' ↦ ?_⟩
              · by_cases htx1 : t₁ = t ∧ x₁ = y
                · rcases htx1 with ⟨rfl, rfl⟩
                  simp only [τ₂, updateBuf_self, List.mem_append, List.mem_singleton,
                    Prod.mk.injEq] at hmem'
                  rcases hmem' with hmem' | ⟨_, hEq⟩
                  · exact hall t₁ x₁ v' hmem'
                  · exact hq_ne hEq.symm
                · simp only [τ₂, updateBuf_of_ne _ _ (not_and_or.mp htx1)] at hmem'
                  exact hall t₁ x₁ v' hmem'
              · simp only [τ₂, updateBuf_of_ne _ _ (Or.inr hyx.symm)] at hmem'
                exact hgt v' q' hmem'
            have hstep_y : PPActStep (VarL := VarL) τ₁ t (.wr y u) τ₂ :=
              PPActStep.write hfresh_y_τ
            have hstep_x : PPActStep (VarL := VarL) τ₂ t' (.wr x v)
                ⟨σ₁'.s, updateBuf σ₁'.wb t y (σ₁'.wb t y ++ [(u, qy)])⟩ := by
              have hcomm : (⟨τ₂.s, updateBuf τ₂.wb t' x (τ₂.wb t' x ++ [(v, q)])⟩ :
                  PPState Tid VarG Val) =
                  ⟨σ₁'.s, updateBuf σ₁'.wb t y (σ₁'.wb t y ++ [(u, qy)])⟩ := by
                refine PPState.ext (by rw [hσ₁'_eq]) (funext fun t₁ ↦ funext fun x₁ ↦ ?_)
                by_cases htx1 : t₁ = t' ∧ x₁ = x
                · rcases htx1 with ⟨rfl, rfl⟩
                  simp only [τ₂, updateBuf_self, updateBuf_of_ne _ _ (Or.inr hyx.symm)]
                  rw [hσ₁'_eq]; simp
                · have hne1 := not_and_or.mp htx1
                  by_cases htx2 : t₁ = t ∧ x₁ = y
                  · rcases htx2 with ⟨rfl, rfl⟩
                    simp only [τ₂, updateBuf_of_ne _ _ hne1, updateBuf_self]
                    rw [hσ₁'_eq]; simp [updateBuf_of_ne _ _ (Or.inr hyx)]
                  · have hne2 := not_and_or.mp htx2
                    simp only [τ₂, updateBuf_of_ne _ _ hne1, updateBuf_of_ne _ _ hne2]
                    rw [hσ₁'_eq]; simp [updateBuf_of_ne _ _ hne1]
              rw [← hcomm]
              exact PPActStep.write hfresh_q_τ₂
            refine ⟨τ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
              (Val := Val)).mpr ⟨τ₁, hfl_τ, hstep_y⟩, ?_⟩
            rw [interfPP_wr_iff]
            exact Or.inr (Or.inl hstep_x)
        · exact ppso_sv1_mem_match hdisj hfl_τ hact hwb_τ hs_ne hs_x
    · obtain ⟨τ₁, hfl_τ, hwb_τ, hs_ne, hs_x⟩ := flPP_comm_memOverwrite hwb_eq hs_eq hfl
      exact ppso_sv1_mem_match hdisj hfl_τ hact hwb_τ hs_ne hs_x

/-- Helper for **RW1** Case 2b / Disjunct 3. -/
private theorem ppso_rw1_mem_match [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {t t' : Tid} {x : VarG} {r : VarL} {u v : Val} (huv : u ≠ v)
    {σ σ₂ τ₂ : PPState Tid VarG Val} (hv : u = ppVal σ₂ t x)
    (hfl_τ : flPP σ τ₂) (hwb_τ : τ₂.wb = σ₂.wb)
    (hs_ne : ∀ y, y ≠ x → τ₂.s y = σ₂.s y) (hs_x : τ₂.s x = σ₂.s x ∨ σ₂.s x = v) :
    Relation.Comp ((tsPP Tid VarG VarL Val).T t (.rd x r u))
      (interfPP (VarL := VarL) t' (.wr x v)) σ σ₂ := by
  rcases hs_x with hx_eq | hx_v
  · have hσ_eq : τ₂ = σ₂ :=
      PPState.ext (funext fun y' ↦ if h : y' = x then h ▸ hx_eq else hs_ne y' h) hwb_τ
    subst hσ_eq
    exact ⟨τ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mpr ⟨τ₂, hfl_τ, PPActStep.read hv⟩,
      interfPP_wr_of_mem_match rfl (fun _ _ ↦ rfl) (Or.inl rfl)⟩
  · have hne_buf : σ₂.wb t x ≠ [] := fun hempty ↦ by
      rw [ppVal_of_nil hempty, hx_v] at hv; exact huv hv
    have hne_τ : τ₂.wb t x ≠ [] := by rw [hwb_τ]; exact hne_buf
    have hval_eq : ppVal τ₂ t x = ppVal σ₂ t x := by
      rw [ppVal_of_ne_nil hne_τ, ppVal_of_ne_nil hne_buf,
        getLast_congr (by rw [hwb_τ]) hne_τ hne_buf]
    exact ⟨τ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mpr ⟨τ₂, hfl_τ, PPActStep.read (hv.trans hval_eq.symm)⟩,
      interfPP_wr_of_mem_match hwb_τ hs_ne (Or.inr hx_v)⟩

/-- Helper: **RW1** on raw `PPState` using repaired `interfPP`. -/
private theorem ppso_rw1_raw [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    (t t' : Tid) (x : VarG) (a_r a_w : Act VarG VarL Val)
    (hrd : a_r ∈ Act.rdOn x) (hwr : a_w ∈ Act.wrOn x) (hne_val : a_r.rdval ≠ a_w.wrval) :
    Relation.Comp (interfPP t' a_w) ((tsPP Tid VarG VarL Val).T t a_r) ≤
      Relation.Comp ((tsPP Tid VarG VarL Val).T t a_r) (interfPP t' a_w) := by
  obtain ⟨r, u, rfl⟩ := Act.mem_rdOn_iff.mp hrd
  obtain ⟨v, rfl⟩ := Act.mem_wrOn_iff.mp hwr
  have huv : u ≠ v := fun h ↦ hne_val (by simp [h])
  rintro σ σ₂ ⟨σ₁, hI, hT⟩
  obtain ⟨σ₁', hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
    (Val := Val)).mp hT
  cases hact with
  | read hv =>
    rcases (interfPP_wr_iff (VarL := VarL)).mp hI with rfl | hstep_wr | ⟨hwb_eq, hs_eq⟩
    · exact ⟨σ₂, hT, (interfPP_wr_iff (VarL := VarL)).mpr (Or.inl rfl)⟩
    · cases hstep_wr with
      | @write _ _ q hfresh =>
        rcases flPP_remove_appended_entry hfresh rfl hfl with
          ⟨τ₂, hfl_τ, hfresh_τ, hσ₂_eq, _⟩ | ⟨τ₂, hfl_τ, hwb_τ, hs_ne, hs_x, _⟩
        · have htt' : t ≠ t' := by
            rintro rfl
            have hbuf : σ₂.wb t x = τ₂.wb t x ++ [(v, q)] := by rw [hσ₂_eq]; simp
            exact huv (hv.trans (ppVal_of_append_singleton hbuf))
          have hval_eq : ppVal τ₂ t x = ppVal σ₂ t x :=
            ppVal_congr (by rw [hσ₂_eq])
              (by rw [hσ₂_eq]; exact (updateBuf_of_ne _ _ (Or.inl htt')).symm)
          refine ⟨τ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
            (Val := Val)).mpr ⟨τ₂, hfl_τ, PPActStep.read (hv.trans hval_eq.symm)⟩, ?_⟩
          rw [interfPP_wr_iff]
          exact Or.inr (Or.inl (hσ₂_eq ▸ PPActStep.write hfresh_τ))
        · exact ppso_rw1_mem_match huv hv hfl_τ hwb_τ hs_ne hs_x
    · obtain ⟨τ₂, hfl_τ, hwb_τ, hs_ne, hs_x⟩ := flPP_comm_memOverwrite hwb_eq hs_eq hfl
      exact ppso_rw1_mem_match huv hv hfl_τ hwb_τ hs_ne hs_x

/-- Helper: **RW7** on raw `PPState`. -/
private theorem ppso_rw7_raw [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    (x : VarG) (a_w a_r a : Act VarG VarL Val) (t t' : Tid) (v : Val)
    (haw : a_w ∈ Act.wrOnVal x v) (har : a_r ∈ Act.rdOnVal x v)
    (ha : a ∈ Act.actOn x) (htt' : t ≠ t') :
    vmaxPP t a_w ∩ dis ((tsPP Tid VarG VarL Val).T t' a_r) ⊆
      wlp ((tsPP Tid VarG VarL Val).T t a_w)
        (wlp ((tsPP Tid VarG VarL Val).T t' a_r) (vmaxPP t' a)) := by
  obtain rfl := Act.mem_wrOnVal_iff.mp haw
  obtain ⟨r, rfl⟩ := Act.mem_rdOnVal_iff.mp har
  rintro σ ⟨hmax, hdis⟩
  rw [vmaxPP_wr] at hmax
  rw [mem_dis_iff] at hdis
  rw [mem_wlp_iff]
  intro σ' hTw
  rw [mem_wlp_iff]
  intro σ'' hTr
  obtain ⟨σ₁, hfl₁, hact_w⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
    (Val := Val)).mp hTw
  obtain ⟨σ₂, hfl₂, hact_r⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
    (Val := Val)).mp hTr
  cases hact_r with
  | read hv =>
    cases hact_w with
    | @write _ _ q hfresh =>
      have hmax₁ : σ₁ ∈ maxTS t x := flPP_preserves_maxTS hmax hfl₁
      have hlt_all : ∀ t'' v' q', (v', q') ∈ σ₁.wb t'' x → q' < q := by
        intro t'' v' q' hmem'
        rcases (mem_maxTS_iff.mp hmax₁) with ⟨hne, hle⟩ | hall_empty
        · exact lt_of_le_of_lt (hle t'' v' q' hmem')
            ((fresh_iff.mp hfresh).2 _ _ (List.getLast_mem hne))
        · rw [hall_empty t''] at hmem'; cases hmem'
      rcases flPP_remove_appended_entry hfresh rfl hfl₂ with
        ⟨τ₂, hfl_τ, _, hσ''_eq, _⟩ | ⟨_, _, _, _, _, hbonus⟩
      · exfalso
        have hval_eq : ppVal τ₂ t' x = ppVal σ'' t' x :=
          ppVal_congr (by rw [hσ''_eq])
            (by rw [hσ''_eq]; exact (updateBuf_of_ne _ _ (Or.inl htt'.symm)).symm)
        exact hdis τ₂ ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
          (Val := Val)).mpr ⟨τ₂, flPP_trans hfl₁ hfl_τ,
            PPActStep.read (hv.trans hval_eq.symm)⟩)
      · obtain ⟨hempty_x, _⟩ := hbonus hlt_all
        have hmax_t' : σ'' ∈ maxTS t' x := (mem_maxTS_iff).mpr (Or.inr hempty_x)
        cases a with
        | rd y r' u =>
          rw [Act.mem_actOn_iff, Act.var_rd, Option.some.injEq] at ha
          subst ha; rw [vmaxPP_rd]; exact hmax_t'
        | wr y u =>
          rw [Act.mem_actOn_iff, Act.var_wr, Option.some.injEq] at ha
          subst ha; rw [vmaxPP_wr]; exact hmax_t'
        | fence =>
          rw [Act.mem_actOn_iff, Act.var_fence] at ha
          cases ha

private theorem mem_vmaxPP_of_wb_eq {t : Tid} {a : Act VarG VarL Val}
    {σ σ' : PPState Tid VarG Val} (hwb : σ'.wb = σ.wb) (hσ : σ ∈ vmaxPP t a) :
    σ' ∈ vmaxPP t a := by
  cases a with
  | fence => rw [vmaxPP_fence]; trivial
  | rd y _ _ => rw [vmaxPP_rd, mem_maxTS_iff] at hσ ⊢; simpa only [hwb] using hσ
  | wr y _ => rw [vmaxPP_wr, mem_maxTS_iff] at hσ ⊢; simpa only [hwb] using hσ

/-- **Positive half of Theorem `th:psoaxioms`** (`main.tex:668-670, 892-976`):
The well-formed Prophetic PSO transition system `tsPPWf` (trace-equivalent to `tsPSO` by
`traceEquiv_pso_ppWf`) satisfies all axioms of levels `Core`, `SharedVars`, and `Fences`
with `vmaxPPWf` and repaired `interfPPWf`. -/
theorem ppso_satisfies_fences [DecidableEq Tid] [DecidableEq VarG] [Zero Val] [Nonempty VarL] :
    SatisfiesFences (tsPPWf Tid VarG VarL Val) vmaxPPWf interfPPWf where
  c1 t a := by
    intro σ hσ
    have hinit : σ.val ∈ PPInit :=
      (tsPPWf_init_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hσ
    rw [mem_vmaxPPWf_iff]
    cases a with
    | fence => rw [vmaxPP_fence]; trivial
    | rd x r v =>
      rw [vmaxPP_rd, mem_maxTS_iff]
      exact Or.inr fun t' ↦ (mem_ppInit_iff.mp hinit).2 t' x
    | wr x v =>
      rw [vmaxPP_wr, mem_maxTS_iff]
      exact Or.inr fun t' ↦ (mem_ppInit_iff.mp hinit).2 t' x
  c2 σ σ' t t' a hvm hT := by
    rw [mem_vmaxPPWf_iff] at hvm
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    generalize hs' : σ'.val = s' at hact
    cases hact with
    | @read x r v hv =>
      rw [vmaxPP_rd] at hvm
      have hmax' : σ'.val ∈ maxTS t x := hs'.symm ▸ flPP_preserves_maxTS hvm hfl
      rcases mem_maxTS_iff.mp hmax' with ⟨hne, hle⟩ | hall_empty
      · set q := ((σ'.val.wb t x).getLast hne).2
        obtain ⟨τ_raw, hfl_τ, hgt_τ⟩ := exists_flPP_all_gt σ'.property q
        have hwf_τ : PPWellFormed τ_raw := ppWellFormed_of_flPP σ'.property hfl_τ
        let τ : PPWfState Tid VarG Val := ⟨τ_raw, hwf_τ⟩
        have hempty_x : ∀ t'', τ_raw.wb t'' x = [] := by
          intro t''
          by_contra hne''
          obtain ⟨⟨v', q'⟩, hmem'⟩ := List.exists_mem_of_ne_nil _ hne''
          have h1 : q < q' := hgt_τ t'' x v' q' hmem'
          have hsub : ∀ {a b : PPState Tid VarG Val}, flPP a b →
              ∀ t'' x' e, e ∈ b.wb t'' x' → e ∈ a.wb t'' x' := by
            intro a b h
            rw [flPP_iff] at h
            induction h with
            | refl => intro _ _ _ hm; exact hm
            | tail _ hs ih =>
              intro t₁ x₁ e hm
              obtain ⟨t₀, hflush⟩ := hs
              cases hflush with
              | @flush x₀ _ _ _ hwb_e _ =>
                by_cases htx : t₁ = t₀ ∧ x₁ = x₀
                · rcases htx with ⟨rfl, rfl⟩
                  simp only [updateBuf_self] at hm
                  exact ih t₁ x₁ e (by rw [hwb_e]; exact List.mem_cons_of_mem _ hm)
                · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx)] at hm
                  exact ih t₁ x₁ e hm
          have h2 : q' ≤ q := hle t'' v' q' (hsub hfl_τ t'' x (v', q') hmem')
          linarith
        have hv_τ : v = ppVal τ_raw t' x := by
          have h1 := flPP_preserves_ppVal_of_maxTS hmax' hfl_τ
          rw [ppVal_of_nil (hempty_x t'), ← ppVal_of_nil (hempty_x t), h1]
          exact hs' ▸ hv
        refine ⟨τ, flPPWf_le_vps σ' τ hfl_τ, τ, ?_, vps_refl τ⟩
        exact (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
          ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
            ⟨τ_raw, flPP_trans (hs'.symm ▸ hfl) hfl_τ, PPActStep.read hv_τ⟩)
      · have hv_t' : v = ppVal σ'.val t' x := by
          rw [ppVal_of_nil (hall_empty t'), ← ppVal_of_nil (hall_empty t)]
          exact hs' ▸ hv
        refine ⟨σ', vps_refl σ', σ', ?_, vps_refl σ'⟩
        exact (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
          ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
            ⟨σ'.val, hs'.symm ▸ hfl, PPActStep.read hv_t'⟩)
    | fence _ =>
      obtain ⟨τ_raw, hfl_τ, hall_empty⟩ := exists_flPP_all_empty σ'.property
      have hwf_τ : PPWellFormed τ_raw := ppWellFormed_of_flPP σ'.property hfl_τ
      let τ : PPWfState Tid VarG Val := ⟨τ_raw, hwf_τ⟩
      refine ⟨τ, flPPWf_le_vps σ' τ hfl_τ, τ, ?_, vps_refl τ⟩
      exact (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
        ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
          ⟨τ_raw, flPP_trans (hs'.symm ▸ hfl) hfl_τ, PPActStep.fence (hall_empty t')⟩)
    | @write x v q hfresh =>
      rw [vmaxPP_wr] at hvm
      have hmax₁ : σ₁ ∈ maxTS t x := flPP_preserves_maxTS hvm hfl
      have hlt_all : ∀ t'' v' q', (v', q') ∈ σ₁.wb t'' x → q' < q := by
        intro t'' v' q' hmem'
        rcases mem_maxTS_iff.mp hmax₁ with ⟨hne, hle⟩ | hall_empty
        · exact lt_of_le_of_lt (hle t'' v' q' hmem')
            ((fresh_iff.mp hfresh).2 _ _ (List.getLast_mem hne))
        · rw [hall_empty t''] at hmem'; cases hmem'
      obtain ⟨τ_raw, hfl_τ, hgt_τ⟩ := exists_flPP_all_gt σ'.property q
      have hwf_τ : PPWellFormed τ_raw := ppWellFormed_of_flPP σ'.property hfl_τ
      let τ : PPWfState Tid VarG Val := ⟨τ_raw, hwf_τ⟩
      rcases flPP_remove_appended_entry hfresh hs' hfl_τ with
        ⟨τ₂, _, _, hτ_eq, _⟩ | ⟨τ₂, hfl_τ₂, hwb_τ₂, hs_ne, _, hbonus⟩
      · exfalso
        have hmem_q : (v, q) ∈ τ_raw.wb t x := by rw [hτ_eq]; simp
        exact lt_irrefl q (hgt_τ t x v q hmem_q)
      · obtain ⟨hempty_x, hτ_sx⟩ := hbonus hlt_all
        have hfresh_τ₂ : fresh τ₂ t' x q := by
          rw [fresh_iff]
          refine ⟨fun t'' x'' v'' hmem'' ↦ ?_, fun v'' q'' hmem'' ↦ ?_⟩
          · rw [hwb_τ₂] at hmem''
            exact lt_irrefl q (hgt_τ t'' x'' v'' q hmem'')
          · rw [hwb_τ₂, hempty_x t'] at hmem''
            cases hmem''
        let τ₃_raw : PPState Tid VarG Val :=
          ⟨τ₂.s, updateBuf τ₂.wb t' x (τ₂.wb t' x ++ [(v, q)])⟩
        have hact₃ : PPActStep (VarL := VarL) τ₂ t' (.wr x v) τ₃_raw :=
          PPActStep.write hfresh_τ₂
        have hwf_τ₂ : PPWellFormed τ₂ := ppWellFormed_of_flPP (ppWellFormed_of_flPP σ.property hfl)
          hfl_τ₂
        have hwf_τ₃ : PPWellFormed τ₃_raw := ppWellFormed_of_actStep hwf_τ₂ hact₃
        let τ₃ : PPWfState Tid VarG Val := ⟨τ₃_raw, hwf_τ₃⟩
        have hwb₃_tx : τ₃_raw.wb t' x = [(v, q)] := by
          simp [τ₃_raw, hwb_τ₂, hempty_x t']
        have hnf₃ : nextFlush τ₃_raw t' x := by
          rw [nextFlush_iff]
          refine ⟨v, q, [], hwb₃_tx, fun t'' x'' v'' q'' hmem'' hne'' ↦ ?_⟩
          simp only [τ₃_raw, updateBuf_of_ne _ _ hne''] at hmem''
          rw [hwb_τ₂] at hmem''
          exact hgt_τ t'' x'' v'' q'' hmem''
        have hflush₃ : PPFlushStep τ₃_raw t' τ_raw := by
          have hupd : (⟨Function.update τ₃_raw.s x v, updateBuf τ₃_raw.wb t' x []⟩ :
              PPState Tid VarG Val) = τ_raw := by
            refine PPState.ext (funext fun y ↦ ?_) (funext fun t'' ↦ funext fun x'' ↦ ?_)
            · by_cases hy : y = x
              · subst hy; simp [hτ_sx]
              · simp [τ₃_raw, Function.update_of_ne hy, hs_ne y hy]
            · by_cases htx : t'' = t' ∧ x'' = x
              · rcases htx with ⟨rfl, rfl⟩
                simp [hempty_x t'']
              · simp [τ₃_raw, updateBuf_of_ne _ _ (not_and_or.mp htx), hwb_τ₂]
          rw [← hupd]
          exact PPFlushStep.flush hwb₃_tx hnf₃
        refine ⟨τ, flPPWf_le_vps σ' τ hfl_τ, τ₃, ?_, flPPWf_le_vps τ₃ τ (flPP_single hflush₃)⟩
        exact (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
          ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
            ⟨τ₂, flPP_trans hfl hfl_τ₂, hact₃⟩)
  c3 t a := by
    rintro σ σ' hT
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    have hwf₁ : PPWellFormed σ₁ := ppWellFormed_of_flPP σ.property hfl
    let σ₁wf : PPWfState Tid VarG Val := ⟨σ₁, hwf₁⟩
    generalize hs' : σ'.val = s' at hact
    cases hact with
    | read _ =>
      exact ⟨σ', flPPWf_le_vps σ σ' (by dsimp only; rw [hs']; exact hfl), σ',
        (interfPPWf_iff.mpr (by rw [interfPP_rd])), vps_refl σ'⟩
    | fence _ =>
      exact ⟨σ', flPPWf_le_vps σ σ' (by dsimp only; rw [hs']; exact hfl), σ',
        (interfPPWf_iff.mpr (by rw [interfPP_fence])), vps_refl σ'⟩
    | @write x v q hfresh =>
      refine ⟨σ₁wf, flPPWf_le_vps σ σ₁wf hfl, σ', ?_, vps_refl σ'⟩
      rw [interfPPWf_iff, interfPP_wr_iff]
      exact Or.inr (Or.inl (hs'.symm ▸ PPActStep.write hfresh))
  c4 t a b := by
    intro σ hσ; rw [mem_wlp_iff]; intro σ' hI
    rw [mem_vmaxPPWf_iff] at hσ ⊢; rw [interfPPWf_iff] at hI
    cases b with
    | rd _ _ _ => rw [interfPP_rd] at hI; exact hI ▸ hσ
    | fence => rw [interfPP_fence] at hI; exact hI ▸ hσ
    | wr x v =>
      rcases (interfPP_wr_iff (VarL := VarL)).mp hI with hEq | hwr | ⟨hwb_eq, _⟩
      · exact hEq ▸ hσ
      · cases a with
        | fence => rw [vmaxPP_fence]; trivial
        | rd _ _ _ => rw [vmaxPP_rd] at hσ ⊢; exact ppWrite_preserves_maxTS_self hσ hwr
        | wr _ _ => rw [vmaxPP_wr] at hσ ⊢; exact ppWrite_preserves_maxTS_self hσ hwr
      · exact mem_vmaxPP_of_wb_eq hwb_eq hσ
  sv1 a b t t' hdisj := by
    rintro σ σ₂ ⟨σ₁, hI, hT⟩
    have hT_raw := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨τ, hT_τ, hI_τ⟩ := ppso_sv1_raw a b t t' hdisj σ.val σ₂.val
      ⟨σ₁.val, interfPPWf_iff.mp hI, hT_raw⟩
    exact ⟨⟨τ, ppWellFormed_of_T σ.property hT_τ⟩,
      (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr hT_τ,
      interfPPWf_iff.mpr hI_τ⟩
  sv2 a b t t' hdisj := by
    intro σ hσ; rw [mem_wlp_iff]; intro σ' hI
    rw [mem_vmaxPPWf_iff] at hσ ⊢; rw [interfPPWf_iff] at hI
    cases b with
    | rd _ _ _ => rw [interfPP_rd] at hI; exact hI ▸ hσ
    | fence => rw [interfPP_fence] at hI; exact hI ▸ hσ
    | wr x v =>
      rcases (interfPP_wr_iff (VarL := VarL)).mp hI with hEq | hwr | ⟨hwb_eq, _⟩
      · exact hEq ▸ hσ
      · cases a with
        | fence => rw [vmaxPP_fence]; trivial
        | rd y r u =>
          have hyx : y ≠ x := fun h ↦ by
            subst h; exact (Act.disjointVar_iff _ _).mp hdisj y (Act.var_rd y r u) (Act.var_wr y v)
          rw [vmaxPP_rd] at hσ ⊢; exact ppWrite_preserves_maxTS_disjoint hyx hσ hwr
        | wr y u =>
          have hyx : y ≠ x := fun h ↦ by
            subst h; exact (Act.disjointVar_iff _ _).mp hdisj y (Act.var_wr y u) (Act.var_wr y v)
          rw [vmaxPP_wr] at hσ ⊢; exact ppWrite_preserves_maxTS_disjoint hyx hσ hwr
      · exact mem_vmaxPP_of_wb_eq hwb_eq hσ
  rw1 t t' x a_r a_w hrd hwr hne_val := by
    rintro σ σ₂ ⟨σ₁, hI, hT⟩
    have hT_raw := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨τ, hT_τ, hI_τ⟩ := ppso_rw1_raw t t' x a_r a_w hrd hwr hne_val σ.val σ₂.val
      ⟨σ₁.val, interfPPWf_iff.mp hI, hT_raw⟩
    exact ⟨⟨τ, ppWellFormed_of_T σ.property hT_τ⟩,
      (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr hT_τ,
      interfPPWf_iff.mpr hI_τ⟩
  rw2 a t t' a_r hrd _ := by
    obtain ⟨x, r, v, rfl⟩ := (Act.isRd_iff a_r).mp hrd
    rintro σ σ₂ ⟨σ₁, hI, hT⟩
    rw [interfPPWf_iff, interfPP_rd] at hI
    have hEq : σ₁ = σ := Subtype.ext hI.symm
    subst hEq; exact ⟨σ₂, hT, interfPPWf_iff.mpr (by rw [interfPP_rd])⟩
  rw3 a t t' a_r hrd _ := by
    obtain ⟨x, r, v, rfl⟩ := (Act.isRd_iff a_r).mp hrd
    intro σ hσ; rw [mem_wlp_iff]; intro σ' hI
    rw [interfPPWf_iff, interfPP_rd] at hI
    exact (Subtype.ext hI.symm : σ' = σ) ▸ hσ
  rw4 x t := by
    intro σ _; obtain ⟨r⟩ := ‹Nonempty VarL›; rw [Relation.mem_dom]
    refine ⟨σ, ((tsPPWf Tid VarG VarL Val).TSet_iff t (Act.rdOn x) σ σ).mpr
      ⟨.rd x r (ppVal σ.val t x), Act.rd_mem_rdOn x r _,
        (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
          ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
            ⟨σ.val, flPP_refl σ.val, PPActStep.read rfl⟩)⟩⟩
  rw5 x t a_w v haw := by
    obtain rfl := Act.mem_wrOnVal_iff.mp haw
    intro σ _; rw [mem_wlp_iff]; intro σ' hT; obtain ⟨r⟩ := ‹Nonempty VarL›
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁, _, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    generalize hs' : σ'.val = s' at hact
    cases hact with
    | @write _ _ q _ =>
      have hbuf : σ'.val.wb t x = σ₁.wb t x ++ [(v, q)] := by rw [hs']; simp
      have hv_eq : ppVal σ'.val t x = v := ppVal_of_append_singleton hbuf
      rw [Relation.mem_dom]
      exact ⟨σ', ((tsPPWf Tid VarG VarL Val).TSet_iff t (Act.rdOnVal x v) σ' σ').mpr
        ⟨.rd x r v, Act.rd_mem_rdOnVal x r v,
          (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
            ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
              ⟨σ'.val, flPP_refl σ'.val, PPActStep.read hv_eq.symm⟩)⟩⟩
  rw6 x t := by
    intro σ hmax
    have hmax_raw : σ.val ∈ maxTS t x := by
      have h := (mem_maxView_iff vmaxPPWf t x σ).mp hmax (.wr x 0) (Act.var_wr x 0)
      rwa [mem_vmaxPPWf_iff, vmaxPP_wr] at h
    rw [Set.mem_iUnion]; refine ⟨ppVal σ.val t x, (mem_definiteVal_iff ..).mpr fun u hu ↦ ?_⟩
    rw [mem_impossibleVal_iff]; intro r σ' hT
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    cases hact with
    | read hv => exact hu (hv.trans (flPP_preserves_ppVal_of_maxTS hmax_raw hfl))
  rw7 x a_w a_r a t t' v haw har ha htt' := by
    rintro σ ⟨hmax, hdis⟩; rw [mem_wlp_iff]; intro σ' hTw; rw [mem_wlp_iff]; intro σ'' hTr
    have hdis_raw : σ.val ∈ dis ((tsPP Tid VarG VarL Val).T t' a_r) := by
      rw [mem_dis_iff] at hdis ⊢; intro σ₁ hT1
      exact hdis ⟨σ₁, ppWellFormed_of_T σ.property hT1⟩
        ((tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr hT1)
    have hstep := ppso_rw7_raw x a_w a_r a t t' v haw har ha htt'
      ⟨mem_vmaxPPWf_iff.mp hmax, hdis_raw⟩
    rw [mem_vmaxPPWf_iff]
    exact mem_wlp_iff.mp (mem_wlp_iff.mp hstep σ'.val
      ((tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hTw)) σ''.val
      ((tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hTr)
  fnc := by
    rw [satisfiesFNC_iff]; intro a t t' σ hσ; rw [mem_wlp_iff]; intro σ' hT
    rw [mem_vmaxPPWf_iff] at hσ ⊢
    have hT' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    obtain ⟨σ₁, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT'
    cases hact with
    | fence hempty =>
      have hclear : ∀ x, σ.val ∈ maxTS t x → σ'.val ∈ maxTS t' x := fun x hx ↦ by
        rcases mem_maxTS_iff.mp (flPP_preserves_maxTS hx hfl) with ⟨hne, _⟩ | hall_empty
        · exact absurd (hempty x) hne
        · exact mem_maxTS_iff.mpr (Or.inr hall_empty)
      cases a with
      | fence => rw [vmaxPP_fence]; trivial
      | rd x _ _ => rw [vmaxPP_rd] at hσ ⊢; exact hclear x hσ
      | wr x _ => rw [vmaxPP_wr] at hσ ⊢; exact hclear x hσ

/-- **Negative half of Theorem `th:psoaxioms`** (`main.tex:668-674`):
For any synchronization relation `sync` containing at least one matching write-read pair
`(wr(y, v), rd(y, r, v))`, and any distinct threads `t ≠ t'`, distinct variables `x ≠ y`, and
distinct values `v₀ ≠ v`, Prophetic PSO (`tsPPWf`) fails the **MP** axiom. -/
theorem ppso_not_satisfies_msgPassing [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {sync : Act VarG VarL Val → Act VarG VarL Val → Prop}
    {t t' : Tid} {x y : VarG} {r : VarL} {v v₀ : Val}
    (htt' : t ≠ t') (hxy : x ≠ y) (hvv₀ : v ≠ v₀)
    (hsync : sync (.wr y v) (.rd y r v)) :
    ¬ SatisfiesMP (tsPPWf Tid VarG VarL Val) vmaxPPWf sync := by
  intro hmp
  rw [satisfiesMP_iff] at hmp
  let σ_raw : PPState Tid VarG Val :=
    ⟨fun _ ↦ v₀, updateBuf (fun _ _ ↦ []) t x [(v, 2)]⟩
  have hwf_σ : PPWellFormed σ_raw := by
    refine ⟨?_, ?_, ?_⟩
    · refine (Set.finite_singleton (t, x)).subset ?_
      rintro ⟨t₁, x₁⟩ hne
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hne ⊢
      by_contra h
      simp only [σ_raw, updateBuf_of_ne _ _ (not_and_or.mp h)] at hne
      exact hne rfl
    · intro t₁ x₁
      by_cases htx : t₁ = t ∧ x₁ = x
      · rcases htx with ⟨rfl, rfl⟩; simp [σ_raw]
      · simp [σ_raw, updateBuf_of_ne _ _ (not_and_or.mp htx)]
    · intro t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
      have h1' : t₁ = t ∧ x₁ = x := by
        by_contra h
        simp only [σ_raw, updateBuf_of_ne _ _ (not_and_or.mp h)] at h1
        cases h1
      have h2' : t₂ = t ∧ x₂ = x := by
        by_contra h
        simp only [σ_raw, updateBuf_of_ne _ _ (not_and_or.mp h)] at h2
        cases h2
      exact ⟨h1'.1.trans h2'.1.symm, h1'.2.trans h2'.2.symm⟩
  let σ : PPWfState Tid VarG Val := ⟨σ_raw, hwf_σ⟩
  have hvm_t : σ ∈ vmaxPPWf t (.wr x v : Act VarG VarL Val) := by
    rw [mem_vmaxPPWf_iff, vmaxPP_wr, mem_maxTS_iff]
    left
    have hne : σ_raw.wb t x ≠ [] := by simp [σ_raw]
    refine ⟨hne, fun t₁ v₁ q₁ hmem₁ ↦ ?_⟩
    by_cases ht₁ : t₁ = t
    · subst ht₁
      simp only [σ, σ_raw, updateBuf_self, List.mem_singleton, Prod.mk.injEq] at hmem₁
      simp [σ, σ_raw, hmem₁.2]
    · simp only [σ, σ_raw, updateBuf_of_ne _ _ (Or.inl ht₁)] at hmem₁
      cases hmem₁
  have hwlp_r : σ ∈ wlp ((tsPPWf Tid VarG VarL Val).T t' (.rd y r v))
      (vmaxPPWf t' (.wr x v : Act VarG VarL Val)) := by
    rw [mem_wlp_iff]
    intro σ₁ hTr
    exfalso
    have hTr' := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hTr
    obtain ⟨σm, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hTr'
    have hinv : ∀ {a b : PPState Tid VarG Val}, flPP a b →
        (a.s y = v₀ ∧ ∀ t₁, a.wb t₁ y = []) → (b.s y = v₀ ∧ ∀ t₁, b.wb t₁ y = []) := by
      intro a b h
      rw [flPP_iff] at h
      induction h with
      | refl => intro ha; exact ha
      | tail _ hs ih =>
        intro ha
        obtain ⟨hb_s, hb_wb⟩ := ih ha
        obtain ⟨t₀, hflush⟩ := hs
        cases hflush with
        | @flush x₀ _ _ _ hwb_e _ =>
          have hyx₀ : y ≠ x₀ := by
            rintro rfl; rw [hb_wb t₀] at hwb_e; cases hwb_e
          exact ⟨by simp [Function.update_of_ne hyx₀, hb_s],
            fun t₁ ↦ by simp [updateBuf_of_ne _ _ (Or.inr hyx₀), hb_wb t₁]⟩
    have hσm := hinv hfl ⟨rfl, fun t₁ ↦ by simp [σ, σ_raw, updateBuf_of_ne _ _ (Or.inr hxy.symm)]⟩
    cases hact with
    | read hv =>
      rw [ppVal_of_nil (hσm.2 t'), hσm.1] at hv
      exact hvv₀ hv
  have hfresh₁ : fresh σ_raw t y 1 := by
    rw [fresh_iff]
    refine ⟨fun t₁ x₁ v₁ hmem₁ ↦ ?_, fun v₁ q₁ hmem₁ ↦ ?_⟩
    · by_cases htx : t₁ = t ∧ x₁ = x
      · rcases htx with ⟨rfl, rfl⟩
        simp only [σ_raw, updateBuf_self, List.mem_singleton, Prod.mk.injEq] at hmem₁
        norm_num at hmem₁
      · simp only [σ_raw, updateBuf_of_ne _ _ (not_and_or.mp htx)] at hmem₁
        cases hmem₁
    · simp only [σ_raw, updateBuf_of_ne _ _ (Or.inr hxy.symm)] at hmem₁
      cases hmem₁
  let σ'_raw : PPState Tid VarG Val :=
    ⟨σ_raw.s, updateBuf σ_raw.wb t y (σ_raw.wb t y ++ [(v, 1)])⟩
  have hact_w : PPActStep (VarL := VarL) σ_raw t (.wr y v) σ'_raw := PPActStep.write hfresh₁
  have hwf_σ' : PPWellFormed σ'_raw := ppWellFormed_of_actStep hwf_σ hact_w
  let σ' : PPWfState Tid VarG Val := ⟨σ'_raw, hwf_σ'⟩
  have hTw : (tsPPWf Tid VarG VarL Val).T t (.wr y v) σ σ' :=
    (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
        ⟨σ_raw, flPP_refl σ_raw, hact_w⟩)
  have hwb'_ty : σ'_raw.wb t y = [(v, 1)] := by
    simp [σ'_raw, σ_raw, updateBuf_of_ne _ _ (Or.inr hxy.symm)]
  have hnf_ty : nextFlush σ'_raw t y := by
    rw [nextFlush_iff]
    refine ⟨v, 1, [], hwb'_ty, fun t₁ x₁ v₁ q₁ hmem₁ hne₁ ↦ ?_⟩
    simp only [σ'_raw, updateBuf_of_ne _ _ hne₁] at hmem₁
    by_cases htx : t₁ = t ∧ x₁ = x
    · rcases htx with ⟨rfl, rfl⟩
      simp only [σ_raw, updateBuf_self, List.mem_singleton, Prod.mk.injEq] at hmem₁
      rw [hmem₁.2]; norm_num
    · simp only [σ_raw, updateBuf_of_ne _ _ (not_and_or.mp htx)] at hmem₁
      cases hmem₁
  let σ''_raw : PPState Tid VarG Val :=
    ⟨Function.update σ'_raw.s y v, updateBuf σ'_raw.wb t y []⟩
  have hflush_ty : PPFlushStep σ'_raw t σ''_raw := PPFlushStep.flush hwb'_ty hnf_ty
  have hwf_σ'' : PPWellFormed σ''_raw := ppWellFormed_of_flush hwf_σ' hflush_ty
  let σ'' : PPWfState Tid VarG Val := ⟨σ''_raw, hwf_σ''⟩
  have hwb''_t'y : σ''_raw.wb t' y = [] := by
    simp [σ''_raw, σ'_raw, σ_raw, updateBuf_of_ne _ _ (Or.inl htt'.symm),
      updateBuf_of_ne _ _ (Or.inr hxy.symm)]
  have hv_σ'' : v = ppVal σ''_raw t' y := by
    rw [ppVal_of_nil hwb''_t'y]; simp [σ''_raw]
  have hTr : (tsPPWf Tid VarG VarL Val).T t' (.rd y r v) σ' σ'' :=
    (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
      ((tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr
        ⟨σ''_raw, flPP_single hflush_ty, PPActStep.read hv_σ''⟩)
  have hdisj : (Act.wr x v : Act VarG VarL Val).disjointVar (.wr y v) := by
    rw [Act.disjointVar_iff]
    intro z hz hEq
    simp only [Act.var_wr, Option.some.injEq] at hz hEq
    exact hxy (hz.trans hEq.symm)
  have hres := mem_wlp_iff.mp (mem_wlp_iff.mp
    (hmp (.wr y v) (.rd y r v) (.wr x v) t t' y v hsync (Act.wr_mem_wrOnVal y v)
      (Act.rd_mem_rdOnVal y r v) hdisj htt' ⟨hvm_t, hwlp_r⟩) σ' hTw) σ'' hTr
  rw [mem_vmaxPPWf_iff, vmaxPP_wr, mem_maxTS_iff] at hres
  have hwb''_t'x : σ''_raw.wb t' x = [] := by
    simp [σ''_raw, σ'_raw, σ_raw, updateBuf_of_ne _ _ (Or.inl htt'.symm)]
  have hwb''_tx : σ''_raw.wb t x = [(v, 2)] := by
    simp [σ''_raw, σ'_raw, σ_raw, updateBuf_of_ne _ _ (Or.inr hxy)]
  rcases hres with ⟨hne, _⟩ | hall_empty
  · exact hne hwb''_t'x
  · have h := hall_empty t
    rw [hwb''_tx] at h
    cases h

/-- **Theorem `th:psoaxioms`** (`main.tex:668-670`):
PSO (via its trace-equivalent view-based semantics `tsPPWf`) satisfies the axioms of
`Core`, `SharedVars`, and `Fences`, and fails `MsgPassing` for every nonempty compatible `sync`. -/
theorem pso_axioms_theorem [DecidableEq Tid] [DecidableEq VarG] [Zero Val] [Nonempty VarL] :
    TraceEquiv (tsPSO Tid VarG VarL Val) (tsPPWf Tid VarG VarL Val) ∧
    SatisfiesFences (tsPPWf Tid VarG VarL Val) vmaxPPWf interfPPWf ∧
    (∀ (sync : Act VarG VarL Val → Act VarG VarL Val → Prop)
      {t t' : Tid} {x y : VarG} {r : VarL} {v v₀ : Val},
      t ≠ t' → x ≠ y → v ≠ v₀ → sync (.wr y v) (.rd y r v) →
      ¬ SatisfiesMP (tsPPWf Tid VarG VarL Val) vmaxPPWf sync) :=
  ⟨traceEquiv_pso_ppWf, ppso_satisfies_fences,
    fun _ _ _ _ _ _ _ _ htt' hxy hvv₀ hsync ↦ ppso_not_satisfies_msgPassing htt' hxy hvv₀ hsync⟩

end PPSOAxioms

end Papers.arxiv_2301_07967

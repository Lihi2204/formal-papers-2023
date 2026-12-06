module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01004.RecSwitchingFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 1c): Unique Decrement Lemma (Lemma 4.2) and Value Uniqueness

Formalizes **Lemma 4.2** (`lem:unique-dec-rsf`, `unique_dec_rsf`), showing every non-zero run-like
recursive switching flow `X ∈ 𝒳` admits a unique edge decrement `X - U_{i, e} ∈ 𝒳`, and deduces
uniqueness of `X ∈ 𝒳` for each total flow value `Val(X)` (`isRunLikeRSF_eq_of_flowVal_eq`).
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

universe u

namespace RecArrivalGraph

section Flows

variable {k : ℕ} (G : RecArrivalGraph.{u} k)

private theorem trMono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b)
    {x y : α} (hxy : Relation.TransGen r x y) : Relation.TransGen s x y := by
  induction hxy with
  | single hab => exact .single (h _ _ hab)
  | tail _ hab ih => exact ih.tail (h _ _ hab)

/-- **Existence half of Lemma 4.2 (`lem:unique-dec-rsf`):** for non-zero `X ∈ 𝒳`, constructs
`(i, e)` with `e ∈ E_i ∪ F_i`, `0 < X i e`, and `X - U_{i, e} ∈ 𝒳`. -/
private theorem dec_exists [NeZero k] {X : G.RecFlow} (hX : G.IsRunLikeRSF X)
    (hnz : X ≠ G.zeroFlow) :
    ∃ p : Σ i : Fin k, G.Vertex i × G.Vertex i,
      p.2 ∈ G.flowEdges p.1 ∧ 0 < X p.1 p.2 ∧ G.IsRunLikeRSF (G.subUnitFlow X p.1 p.2) := by
  obtain ⟨j, hj⟩ := hX.pendingChain
  generalize hr_def : (G.pendingComps X).card = r at j hj
  set c := j (Fin.last r)
  have hact_c : G.activeComp X = c := hj.activeComp_eq
  by_cases hcase : c ∉ G.pendingComps X ∧ X c ≠ G.zeroCompFlow c ∧ G.completedCallCount X c = 0
  · -- Case 1: decrement inside the active component `c = j_{r_X + 1}`.
    obtain ⟨hc_npen, hc_nz, hc_cc0⟩ := hcase
    set w := G.currVertex c (X c)
    have hsf_c : G.IsCompSwitchingFlowTo c (X c) w := (hX.rsf.comp c).spec
    obtain ⟨u, hpred, -⟩ := hsf_c.existsUnique_lastUsedPred (hX.compLue c) hc_nz
    obtain ⟨hmem, hpos, hsf', hlue'⟩ := hsf_c.dec_lastUsedPred (hX.compLue c) hpred
    let e : G.Vertex c × G.Vertex c := (u, w)
    let X' := G.subUnitFlow X c e
    have hcurr_c' : G.currVertex c (X' c) = u := by
      simpa only [X', subUnitFlow_apply, unitFlow_self] using hsf'.currVertex_eq
    have hother : ∀ l ≠ c, X' l = X l := fun l hl => by
      funext e'; simp only [X', subUnitFlow_apply, G.unitFlow_of_ne _ hl, subCompFlow_apply,
        zeroCompFlow_apply,
        Nat.sub_zero]
    have hrsf' : G.IsRecSwitchingFlow X' := by
      refine ⟨fun l => ?_, fun l b d hp => ?_⟩
      · by_cases hl : l = c
        · subst hl; exact ⟨u, by simpa only [X', subUnitFlow_apply, unitFlow_self] using hsf'⟩
        · rw [hother l hl]; exact hX.rsf.comp l
      · have hp_old : 0 < X l (.callPort b, .retPort b d) :=
          lt_of_lt_of_le hp (Nat.sub_le _ _)
        have hne_c : G.boxLabel l b ≠ c := fun h => by
          have hcc : 0 < G.completedCallCount X c :=
            G.completedCallCount_pos_iff.mpr
              ⟨l, b, h, _, G.boxEdge_mem_boxEdges l b d, hp_old⟩
          omega
        rw [hother _ hne_c]; exact hX.rsf.boxConsistent l b d hp_old
    have hcom_sub : ∀ a z, G.completedEdge X' a z → G.completedEdge X a z := by
      rintro a z ⟨b, rfl, f, hf, hp⟩
      exact ⟨b, rfl, f, hf, lt_of_lt_of_le hp (Nat.sub_le _ _)⟩
    rcases G.mem_flowEdges_iff.mp hmem with hint | hpot
    · have hu_src : u.IsSource := by
        obtain ⟨us, heq | heq⟩ := G.mem_internalEdges_iff.mp hint <;>
          exact (Prod.mk.inj heq).1 ▸ us.2
      have hu_ncall : ¬u.IsCall := CompVertex.not_isCall_of_isSource hu_src
      have hnext_eq : G.pendingNext X' = G.pendingNext X := by
        funext l
        by_cases hl : l = c
        · subst hl
          have h1 : G.pendingNext X' c = none :=
            Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp
              (mt G.mem_pendingComps_iff.mp (hcurr_c'.symm ▸ hu_ncall)))
          have h2 : G.pendingNext X c = none :=
            Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp hc_npen)
          exact h1.trans h2.symm
        · simp only [pendingNext_apply, hother l hl]
      have hJ' : G.pendingComps X' = G.pendingComps X := by
        ext l; simp only [← G.pendingNext_isSome_iff, hnext_eq]
      have hj' : G.IsPendingChain X' j :=
        ⟨by rw [hJ', hr_def], hj.2.1, hj.2.2.1, fun l => hJ' ▸ hj.2.2.2.1 l,
          fun a z => by change G.pendingNext X' a = _ ↔ _; rw [hnext_eq]; exact hj.2.2.2.2 a z⟩
      obtain ⟨j', hj'c, hlast'⟩ := G.exists_pendingChain_of_chain hj'
      have hcom_eq : G.completedEdge X' = G.completedEdge X := by
        funext a z; apply propext; refine ⟨hcom_sub a z, ?_⟩
        rintro ⟨b, rfl, f, hf, hp⟩
        refine ⟨b, rfl, f, hf, ?_⟩
        by_cases ha : a = c
        · cases ha
          have hne : f ≠ e := fun h => by
            obtain ⟨d', hd'⟩ := G.mem_boxEdges_iff.mp hf
            have he_pot : e ∈ G.potentialEdges c := by
              rw [← h]; exact G.mem_potentialEdges_iff.mpr ⟨b, d', hd'⟩
            exact Finset.disjoint_left.mp (G.disjoint_internalEdges_potentialEdges c) hint he_pot
          simpa only [X', subUnitFlow_apply, unitFlow_self, subCompFlow_apply, unitCompFlow_apply,
            hne, ↓reduceIte,
            Nat.sub_zero] using hp
        · rwa [hother a ha]
      refine ⟨⟨c, e⟩, hmem, hpos, show G.IsRunLikeRSF X' from
        ⟨hrsf', fun l => ?_, ⟨j', hj'c⟩, fun l => ?_,
          fun l hl => hX.comAcyclic l (trMono hcom_sub hl), fun l hl_nz => ?_⟩⟩
      · by_cases hl : l = c
        · subst hl; rw [hcurr_c']; simpa only [X', subUnitFlow_apply, unitFlow_self] using hlue'
        · rw [hother l hl]; exact hX.compLue l
      · by_cases hl : l = c
        · exact .inr (.inr (.inr (hl.trans (hlast'.symm.trans hj'c.activeComp_eq.symm))))
        · rcases hX.compStatus l with hp | hc' | hz | ha
          · exact .inl (hJ' ▸ hp)
          · exact .inr (.inl (by
              rw [mem_completeComps_iff, hother l hl]
              exact G.mem_completeComps_iff.mp hc'))
          · exact .inr (.inr (.inl (by rw [hother l hl, hz])))
          · exact (hl (ha.trans hact_c)).elim
      · have hl_nz0 : X l ≠ G.zeroCompFlow l := fun hz =>
          hl_nz (funext fun e' => Nat.eq_zero_of_le_zero (by
            have : X' l e' ≤ X l e' := Nat.sub_le _ _; rw [hz] at this; exact this))
        have hdep_eq : G.callDepEdge X' = G.callDepEdge X := by
          funext a z; simp only [callDepEdge_iff, pendingEdge_iff, hnext_eq, hcom_eq]
        rw [hdep_eq]; exact hX.reachable l hl_nz0
    · -- Box edge `e = (.callPort b, .retPort b d)` in `c`: `J_{X'} = insert c J_X`.
      obtain ⟨b, d, heqb⟩ := G.mem_potentialEdges_iff.mp hpot
      have hu_eq : u = .callPort b := (Prod.mk.inj heqb).1
      have hupd_p : G.pendingNext X' =
          Function.update (G.pendingNext X) c (some (G.boxLabel c b)) := by
        funext l
        by_cases hl : l = c
        · subst hl; simp only [Function.update_self, pendingNext_apply, hcurr_c', hu_eq]
        · simp only [Function.update_of_ne hl, pendingNext_apply, hother l hl]
      obtain ⟨hJ', j', hj', -⟩ := G.isPendingChain_extend hj hc_npen (G.boxLabel c b) hupd_p
      have hdep_sub : ∀ a z, G.callDepEdge X a z → G.callDepEdge X' a z := by
        intro a z h
        rcases h with hp | ⟨b', rfl, f, hf, hpf⟩
        · have ha_pen : a ∈ G.pendingComps X := G.pendingNext_isSome_iff.mp (by rw [hp]; rfl)
          have hac : a ≠ c := fun h => hc_npen (h ▸ ha_pen)
          exact .inl (by
            change G.pendingNext X' a = _; rw [hupd_p, Function.update_of_ne hac]; exact hp)
        · by_cases ha : a = c
          · cases ha
            by_cases hbb : G.boxLabel c b' = G.boxLabel c b
            · exact .inl (by
                change G.pendingNext X' c = _; rw [hupd_p, Function.update_self, hbb])
            · have hne : f ≠ e := fun h => by
                have h1 : (u, w) ∈ G.boxEdges c b' := by change e ∈ _; rwa [← h]
                have hf' : (CompVertex.callPort b, CompVertex.retPort b d) ∈ G.boxEdges c b' := by
                  rwa [heqb] at h1
                exact hbb (congrArg (G.boxLabel c) (by
                  by_contra hbn
                  exact Finset.disjoint_left.mp (G.disjoint_boxEdges c hbn) hf'
                    (G.boxEdge_mem_boxEdges c b d)))
              refine .inr ⟨b', rfl, f, hf, ?_⟩
              simpa only [X', subUnitFlow_apply, unitFlow_self, subCompFlow_apply,
                unitCompFlow_apply, hne,
                ↓reduceIte, Nat.sub_zero] using hpf
          · exact .inr ⟨b', rfl, f, hf, by rwa [hother a ha]⟩
      refine ⟨⟨c, e⟩, hmem, hpos, show G.IsRunLikeRSF X' from
        ⟨hrsf', fun l => ?_, ⟨j', hj'⟩, fun l => ?_,
          fun l hl => hX.comAcyclic l (trMono hcom_sub hl), fun l hl_nz => ?_⟩⟩
      · by_cases hl : l = c
        · subst hl; rw [hcurr_c']; simpa only [X', subUnitFlow_apply, unitFlow_self] using hlue'
        · rw [hother l hl]; exact hX.compLue l
      · by_cases hl : l = c
        · exact .inl (hl ▸ hJ' ▸ Finset.mem_insert_self c _)
        · rcases hX.compStatus l with hp | hc' | hz | ha
          · exact .inl (hJ' ▸ Finset.mem_insert_of_mem hp)
          · exact .inr (.inl (by
              rw [mem_completeComps_iff, hother l hl]
              exact G.mem_completeComps_iff.mp hc'))
          · exact .inr (.inr (.inl (by rw [hother l hl, hz])))
          · exact (hl (ha.trans hact_c)).elim
      · have hl_nz0 : X l ≠ G.zeroCompFlow l := fun hz =>
          hl_nz (funext fun e' => Nat.eq_zero_of_le_zero (by
            have : X' l e' ≤ X l e' := Nat.sub_le _ _; rw [hz] at this; exact this))
        exact rtMono hdep_sub (hX.reachable l hl_nz0)
  · -- Case 2: `c ∈ J_X ∨ X c = 0 ∨ CC(X, c) > 0`; show `r ≥ 1` and decrement in `i = j (r - 1)`.
    have hcase' : c ∈ G.pendingComps X ∨ X c = G.zeroCompFlow c ∨ 0 < G.completedCallCount X c := by
      by_cases h1 : c ∈ G.pendingComps X
      · exact .inl h1
      · by_cases h2 : X c = G.zeroCompFlow c
        · exact .inr (.inl h2)
        · exact .inr (.inr (Nat.pos_of_ne_zero fun h3 => hcase ⟨h1, h2, h3⟩))
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hp
      · exfalso
        have hJ_empty : G.pendingComps X = ∅ := Finset.card_eq_zero.mp (hr_def.trans h0)
        have hc0 : c = 0 := by rw [← hj.2.1]; dsimp only [c]; congr 1; exact Fin.ext h0
        have hno_pen : ∀ a z, ¬G.pendingEdge X a z := fun a z h => by
          have : a ∈ G.pendingComps X := G.pendingNext_isSome_iff.mp (by rw [h]; rfl)
          rw [hJ_empty] at this; cases this
        rcases hcase' with hp | hz0 | hcc0
        · rw [hJ_empty] at hp; cases hp
        · rw [hc0] at hz0
          apply hnz; funext l
          by_contra hl_nz
          have hreach := hX.reachable l hl_nz
          cases hreach with
          | refl => exact hl_nz hz0
          | _ =>
            have h0_only : ∀ z, Relation.ReflTransGen (G.callDepEdge X) 0 z → z = 0 := by
              intro z hz
              induction hz with
              | refl => rfl
              | @tail a b _ hab ih =>
                subst ih
                rcases hab with hp | ⟨b', -, f, -, hpf⟩
                · exact (hno_pen 0 b hp).elim
                · rw [hz0] at hpf; exact (lt_irrefl 0 hpf).elim
            exact hl_nz (h0_only l (hX.reachable l hl_nz) ▸ hz0)
        · rw [hc0] at hcc0
          obtain ⟨a, ha0⟩ := G.completedCallCount_pos_iff_exists_completedEdge.mp hcc0
          have ha_nz : X a ≠ G.zeroCompFlow a := by
            obtain ⟨b, -, f, -, hpf⟩ := ha0
            intro hz; rw [hz] at hpf; exact lt_irrefl 0 hpf
          have h0a_com : Relation.ReflTransGen (G.completedEdge X) 0 a :=
            rtMono (fun x y h => h.resolve_left (hno_pen x y)) (hX.reachable a ha_nz)
          exact hX.comAcyclic 0 (Relation.TransGen.tail'_iff.mpr ⟨a, h0a_com, ha0⟩)
      · exact hp
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
    let j₀ : Fin (r₀ + 2) → Fin k := j
    have hj₀ : G.IsPendingChain X j₀ := hj
    have hc_eq : c = j₀ (Fin.last (r₀ + 1)) := rfl
    set i := j₀ (Fin.last r₀).castSucc
    have hi_step : G.pendingNext X i = some c := by rw [hc_eq]; exact hj₀.step_eq (Fin.last r₀)
    have hi_pen : i ∈ G.pendingComps X := (hj₀.2.2.2.1 i).mpr ⟨Fin.last r₀, rfl⟩
    have hi_ncomp : i ∉ G.completeComps X :=
      Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X) hi_pen
    have hi_cc0 : G.completedCallCount X i = 0 := by
      by_contra h
      exact hi_ncomp (hX.rsf.mem_completeComps_of_cc_pos (Nat.pos_of_ne_zero h))
    simp only [pendingNext_apply] at hi_step
    rcases hcurr_i : G.currVertex i (X i) with _ | b | _ <;> rw [hcurr_i] at hi_step
    · cases hi_step
    · simp only [Option.some.injEq] at hi_step
      have hsf_i : G.IsCompSwitchingFlowTo i (X i) (.callPort b) :=
        hcurr_i ▸ (hX.rsf.comp i).spec
      have hi_nz : X i ≠ G.zeroCompFlow i := fun hz => by
        rw [hz, G.currVertex_zeroCompFlow] at hcurr_i; cases hcurr_i
      obtain ⟨u, hpred, -⟩ := hsf_i.existsUnique_lastUsedPred (hcurr_i ▸ hX.compLue i) hi_nz
      obtain ⟨hmem, hpos, hsf', hlue'⟩ :=
        hsf_i.dec_lastUsedPred (hcurr_i ▸ hX.compLue i) hpred
      let e : G.Vertex i × G.Vertex i := (u, .callPort b)
      let X' := G.subUnitFlow X i e
      have hint : e ∈ G.internalEdges i := G.mem_internalEdges_of_snd_eq_callPort hmem rfl
      have hu_src : u.IsSource := by
        obtain ⟨us, h | h⟩ := G.mem_internalEdges_iff.mp hint <;>
          exact (Prod.mk.inj h).1 ▸ us.2
      have hcurr_i' : G.currVertex i (X' i) = u := by
        simpa only [X', subUnitFlow_apply, unitFlow_self] using hsf'.currVertex_eq
      have hother : ∀ l ≠ i, X' l = X l := fun l hl => by
        funext e'; simp only [X', subUnitFlow_apply, G.unitFlow_of_ne _ hl, subCompFlow_apply,
          zeroCompFlow_apply,
          Nat.sub_zero]
      have hrsf' : G.IsRecSwitchingFlow X' := by
        refine ⟨fun l => ?_, fun l b' d' hp => ?_⟩
        · by_cases hl : l = i
          · subst hl; exact ⟨u, by simpa only [X', subUnitFlow_apply, unitFlow_self] using hsf'⟩
          · rw [hother l hl]; exact hX.rsf.comp l
        · have hp_old : 0 < X l (.callPort b', .retPort b' d') :=
            lt_of_lt_of_le hp (Nat.sub_le _ _)
          have hne_i : G.boxLabel l b' ≠ i := fun h => by
            have hcc := G.completedCallCount_pos_iff.mpr
              ⟨l, b', h, _, G.boxEdge_mem_boxEdges l b' d', hp_old⟩
            omega
          rw [hother _ hne_i]; exact hX.rsf.boxConsistent l b' d' hp_old
      have hupd_p : G.pendingNext X' = Function.update (G.pendingNext X) i none := by
        funext l
        by_cases hl : l = i
        · subst hl
          rw [Function.update_self]
          exact Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp
            (mt G.mem_pendingComps_iff.mp
              (hcurr_i'.symm ▸ CompVertex.not_isCall_of_isSource hu_src)))
        · simp only [Function.update_of_ne hl, pendingNext_apply, hother l hl]
      obtain ⟨hJ', j', hj', hlast'⟩ := G.isPendingChain_shrink hj₀ hupd_p
      have hact' : G.activeComp X' = i := hj'.activeComp_eq.trans hlast'
      have hcom_eq : G.completedEdge X' = G.completedEdge X := by
        funext a z; apply propext
        simp only [completedEdge_iff]
        refine exists_congr fun b' => and_congr_right fun _ => exists_congr fun f =>
          and_congr_right fun hf => ?_
        by_cases ha : a = i
        · cases ha
          have hne : f ≠ e := fun h => by
            obtain ⟨d', hd'⟩ := G.mem_boxEdges_iff.mp hf
            exact Finset.disjoint_left.mp (G.disjoint_internalEdges_potentialEdges i) hint
              (h ▸ G.mem_potentialEdges_iff.mpr ⟨b', d', hd'⟩)
          simp only [X', subUnitFlow_apply, unitFlow_self, subCompFlow_apply, unitCompFlow_apply,
            hne, ↓reduceIte,
            Nat.sub_zero]
        · rw [hother a ha]
      have hstatus' : ∀ l, l ∈ G.pendingComps X' ∨ l ∈ G.completeComps X' ∨
          X' l = G.zeroCompFlow l ∨ l = G.activeComp X' := by
        intro l
        by_cases hl : l = i
        · exact .inr (.inr (.inr (hl.trans hact'.symm)))
        · by_cases hlc : l = c
          · cases hlc
            rcases hcase' with hcp | hcz | hccc
            · exact .inl (hJ' ▸ Finset.mem_erase.mpr ⟨hl, hcp⟩)
            · exact .inr (.inr (.inl (by rw [hother c hl, hcz])))
            · exact .inr (.inl (by
                rw [mem_completeComps_iff, hother c hl]
                exact G.mem_completeComps_iff.mp (hX.rsf.mem_completeComps_of_cc_pos hccc)))
          · rcases hX.compStatus l with hp | hc' | hz | ha
            · exact .inl (hJ' ▸ Finset.mem_erase.mpr ⟨hl, hp⟩)
            · exact .inr (.inl (by
                rw [mem_completeComps_iff, hother l hl]
                exact G.mem_completeComps_iff.mp hc'))
            · exact .inr (.inr (.inl (by rw [hother l hl, hz])))
            · exact (hlc (ha.trans hact_c)).elim
      have hpen_in_R : ∀ l ∈ G.pendingComps X, Relation.ReflTransGen (G.callDepEdge X') 0 l := by
        have hiter : ∀ (t : ℕ) (ht : t ≤ r₀),
            FuncDigraph.iter (G.pendingNext X') t 0 = some (j₀ ⟨t, by omega⟩) := by
          intro t ht; induction t with
          | zero => simp only [FuncDigraph.iter_zero, ← hj₀.2.1]; rfl
          | succ t ih =>
            rw [FuncDigraph.iter_succ, ih (Nat.le_of_succ_le ht), Option.bind_some, hupd_p]
            have hne : j₀ ⟨t, by omega⟩ ≠ i := fun h => by
              have hcs : (fun m : Fin (r₀ + 1) => j₀ m.castSucc) ⟨t, Nat.lt_succ_of_lt ht⟩ =
                (fun m : Fin (r₀ + 1) => j₀ m.castSucc) (Fin.last r₀) := h
              have := congrArg Fin.val (hj₀.2.2.1 hcs)
              dsimp only [Fin.last] at this; omega
            rw [Function.update_of_ne hne]
            exact hj₀.step_eq ⟨t, Nat.lt_succ_of_lt ht⟩
        intro l hl
        obtain ⟨m, rfl⟩ := (hj₀.2.2.2.1 l).mp hl
        exact rtMono (fun _ _ h => Or.inl h)
          (FuncDigraph.reflTransGen_iff_exists_iter.mpr
            ⟨m.val, hiter m.val (by have := m.isLt; omega)⟩)
      have hreach_from_c : Relation.ReflTransGen (G.callDepEdge X') 0 c →
          ∀ z, Relation.ReflTransGen (G.callDepEdge X) 0 z →
            Relation.ReflTransGen (G.callDepEdge X') 0 z := by
        intro h0c z hz
        induction hz with
        | refl => exact .refl
        | @tail a y _ hay ih =>
          rcases hay with hp | hc'
          · by_cases ha : a = i
            · subst ha
              have hyc : y = c := Option.some_injective _ (hp.symm.trans (by
                simp only [pendingNext_apply, hcurr_i, hi_step]))
              exact hyc ▸ h0c
            · exact ih.tail (.inl (by
                change G.pendingNext X' a = _; rw [hupd_p, Function.update_of_ne ha]; exact hp))
          · exact ih.tail (.inr (hcom_eq ▸ hc'))
      have hreach' : ∀ l, X' l ≠ G.zeroCompFlow l →
          Relation.ReflTransGen (G.callDepEdge X') 0 l := by
        rcases hcase' with hcp | hcz | hccc
        · intro l hl_nz
          have hl_nz0 : X l ≠ G.zeroCompFlow l := fun hz =>
            hl_nz (funext fun e' => Nat.eq_zero_of_le_zero (by
              have : X' l e' ≤ X l e' := Nat.sub_le _ _; rw [hz] at this; exact this))
          exact hreach_from_c (hpen_in_R c hcp) l (hX.reachable l hl_nz0)
        · have hc_npen : c ∉ G.pendingComps X := by
            rw [mem_pendingComps_iff, hcz, currVertex_zeroCompFlow, entryVertex_eq_node]; exact id
          intro l hl_nz
          have hl_nz0 : X l ≠ G.zeroCompFlow l := fun hz =>
            hl_nz (funext fun e' => Nat.eq_zero_of_le_zero (by
              have : X' l e' ≤ X l e' := Nat.sub_le _ _; rw [hz] at this; exact this))
          have hwalk : ∀ z, Relation.ReflTransGen (G.callDepEdge X) 0 z → z ≠ c →
              Relation.ReflTransGen (G.callDepEdge X') 0 z := by
            intro z hz
            induction hz with
            | refl => intro _; exact .refl
            | @tail a y _ hay ih =>
              intro hyc
              have hac : a ≠ c := by
                rintro rfl
                rcases hay with hp | ⟨b', -, f, -, hpf⟩
                · exact hc_npen (G.pendingNext_isSome_iff.mp (by rw [hp]; rfl))
                · rw [hcz] at hpf; exact lt_irrefl 0 hpf
              rcases hay with hp | hc'
              · have hai : a ≠ i := by
                  rintro rfl
                  exact hyc (Option.some_injective _ (hp.symm.trans (by
                    simp only [pendingNext_apply, hcurr_i, hi_step])))
                exact (ih hac).tail (.inl (by
                  change G.pendingNext X' a = _; rw [hupd_p, Function.update_of_ne hai]; exact hp))
              · exact (ih hac).tail (.inr (hcom_eq ▸ hc'))
          exact hwalk l (hX.reachable l hl_nz0) (fun h => hl_nz0 (h ▸ hcz))
        · intro l₀ hl₀_nz
          by_contra hl₀_nr
          let Bad (l : Fin k) : Prop :=
            X' l ≠ G.zeroCompFlow l ∧ ¬Relation.ReflTransGen (G.callDepEdge X') 0 l
          have hpred_bad : ∀ l, Bad l → ∃ a, Bad a ∧ G.completedEdge X a l := by
            intro l ⟨hl_nz, hl_nr⟩
            have hl_npen : l ∉ G.pendingComps X := fun hp => hl_nr (hpen_in_R l hp)
            have hl0 : l ≠ 0 := fun h => hl_nr (h ▸ .refl)
            have hcom_in : ∃ a, G.completedEdge X a l := by
              by_cases hlc : l = c
              · exact hlc ▸ G.completedCallCount_pos_iff_exists_completedEdge.mp hccc
              · have hl_nz0 : X l ≠ G.zeroCompFlow l := fun hz =>
                  hl_nz (funext fun e' => Nat.eq_zero_of_le_zero (by
                    have : X' l e' ≤ X l e' := Nat.sub_le _ _; rw [hz] at this; exact this))
                cases hX.reachable l hl_nz0 with
                | refl => exact (hl0 rfl).elim
                | @tail a _ _ hal =>
                  rcases hal with hp | hc'
                  · exfalso
                    obtain ⟨m, rfl, hm_eq⟩ := (hj₀.2.2.2.2 _ _).mp hp
                    by_cases hm : m = Fin.last r₀
                    · subst hm
                      exact hlc (hm_eq.trans hc_eq.symm)
                    · obtain ⟨m₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hm
                      exact hl_npen ((hj₀.2.2.2.1 _).mpr ⟨m₀.succ, by
                        rw [Fin.castSucc_succ]; exact hm_eq.symm⟩)
                  · exact ⟨a, hc'⟩
            obtain ⟨a, hal⟩ := hcom_in
            have ha_nr : ¬Relation.ReflTransGen (G.callDepEdge X') 0 a := fun hr =>
              hl_nr (hr.tail (.inr (hcom_eq ▸ hal)))
            have hai : a ≠ i := fun h => ha_nr (h ▸ hpen_in_R i hi_pen)
            have ha_nz : X' a ≠ G.zeroCompFlow a := by
              rw [hother a hai]
              obtain ⟨b', -, f, -, hpf⟩ := hal
              intro hz; rw [hz] at hpf; exact lt_irrefl 0 hpf
            exact ⟨a, ⟨ha_nz, ha_nr⟩, hal⟩
          choose prev hprev using fun x : {z : Fin k // Bad z} => hpred_bad x.1 x.2
          let chain : ℕ → {z : Fin k // Bad z} := fun n =>
            (fun x => ⟨prev x, (hprev x).1⟩)^[n] ⟨l₀, hl₀_nz, hl₀_nr⟩
          have hchain_step : ∀ a d : ℕ,
              Relation.TransGen (G.completedEdge X) (chain (a + (d + 1))).1 (chain a).1 := by
            intro a d; induction d with
            | zero =>
              exact .single (by simp only [chain, Function.iterate_succ_apply']; exact (hprev _).2)
            | succ d ih =>
              refine Relation.TransGen.head ?_ ih
              simp only [chain, show a + (d + 2) = (a + (d + 1)) + 1 by omega,
                Function.iterate_succ_apply']
              exact (hprev _).2
          have hchain_trans : ∀ a b : ℕ, a < b →
              Relation.TransGen (G.completedEdge X) (chain b).1 (chain a).1 := fun a b hab =>
            (show a + (b - a - 1 + 1) = b by omega) ▸ hchain_step a (b - a - 1)
          have : Finite {z : Fin k // Bad z} := Subtype.finite
          obtain ⟨m₁, m₂, hne_m, heq_m⟩ := Finite.exists_ne_map_eq_of_infinite chain
          rcases Nat.lt_or_gt_of_ne hne_m with hlt | hgt
          · have hcyc := hchain_trans m₁ m₂ hlt
            rw [heq_m] at hcyc
            exact hX.comAcyclic _ hcyc
          · have hcyc := hchain_trans m₂ m₁ hgt
            rw [heq_m] at hcyc
            exact hX.comAcyclic _ hcyc
      refine ⟨⟨i, e⟩, hmem, hpos, show G.IsRunLikeRSF X' from
        ⟨hrsf', fun l => ?_, ⟨j', hj'⟩, hstatus',
          by rw [hcom_eq]; exact hX.comAcyclic, hreach'⟩⟩
      · by_cases hl : l = i
        · subst hl; rw [hcurr_i']; simpa only [X', subUnitFlow_apply, unitFlow_self] using hlue'
        · rw [hother l hl]; exact hX.compLue l
    · cases hi_step

/-- **Lemma 4.2 (`lem:unique-dec-rsf`, `local-rec-arrival.tex:318-320`):** let `X ∈ 𝒳` be a
run-like recursive switching flow on `G`.
1. If `X ≠ 0`, there exists a unique `(i, e)` with `e ∈ E_i ∪ F_i`, `0 < X i e`, and
   `X - U_{i, e} ∈ 𝒳`.
2. If `X = 0`, no such `(i, e)` exists. -/
theorem unique_dec_rsf [NeZero k] {X : G.RecFlow} (hX : G.IsRunLikeRSF X) :
    (X ≠ G.zeroFlow →
      ∃! p : Σ i : Fin k, G.Vertex i × G.Vertex i,
        p.2 ∈ G.flowEdges p.1 ∧ 0 < X p.1 p.2 ∧
          G.IsRunLikeRSF (G.subUnitFlow X p.1 p.2)) ∧
    (X = G.zeroFlow →
      ¬∃ p : Σ i : Fin k, G.Vertex i × G.Vertex i,
        p.2 ∈ G.flowEdges p.1 ∧ 0 < X p.1 p.2 ∧
          G.IsRunLikeRSF (G.subUnitFlow X p.1 p.2)) := by
  refine ⟨fun hnz => ?_, fun hz ⟨⟨i, e⟩, h⟩ => by
    have hp := h.2.1; rw [hz] at hp; exact lt_irrefl 0 hp⟩
  have hwhich_comp : ∀ (i : Fin k) (e : G.Vertex i × G.Vertex i),
      e ∈ G.flowEdges i → 0 < X i e → G.IsRunLikeRSF (G.subUnitFlow X i e) →
        (if G.activeComp X ∉ G.pendingComps X ∧ X (G.activeComp X) ≠ G.zeroCompFlow (G.activeComp X)
            ∧ G.completedCallCount X (G.activeComp X) = 0
         then i = G.activeComp X
         else G.pendingEdge X i (G.activeComp X)) ∧
        e.2 = G.currVertex i (X i) ∧
        G.IsCompLastUsedPred i (X i) (G.currVertex i (X i)) e.1 := by
    intro i e he hpos hX'
    set X' := G.subUnitFlow X i e
    have hadd : G.addFlow X' (G.unitFlow i e) = X := G.addFlow_subUnitFlow_cancel hpos
    have hadd_c : G.addCompFlow (X' i) (G.unitCompFlow i e) = X i := by
      have := congrFun hadd i
      simpa only [addFlow_apply, unitFlow_self] using this
    have hother : ∀ l ≠ i, X' l = X l := fun l hl => by
      funext e'; simp only [X', subUnitFlow_apply, G.unitFlow_of_ne _ hl, subCompFlow_apply,
        zeroCompFlow_apply,
        Nat.sub_zero]
    have hsf' : G.IsCompSwitchingFlowTo i (X' i) (G.currVertex i (X' i)) := (hX'.rsf.comp i).spec
    have hsf : G.IsCompSwitchingFlowTo i (X i) (G.currVertex i (X i)) := (hX.rsf.comp i).spec
    obtain ⟨he1, he2_raw, -, -⟩ := hsf'.inc_inversion he (hadd_c ▸ hsf) (hadd_c ▸ hX.compLue i)
    have he2 : e.2 = G.currVertex i (X i) := by rwa [hadd_c] at he2_raw
    have hpred : G.IsCompLastUsedPred i (X i) (G.currVertex i (X i)) e.1 := by
      have he_eq : (e.1, G.currVertex i (X i)) = e := Prod.ext rfl he2.symm
      have hsf'_u : G.IsCompSwitchingFlowTo i (X' i) e.1 := he1.symm ▸ hsf'
      have hlue'_u : FuncDigraph.IsLueValid (G.compLueNext i (X' i)) e.1 :=
        he1.symm ▸ hX'.compLue i
      have he_p : (e.1, G.currVertex i (X i)) ∈ G.flowEdges i := he_eq.symm ▸ he
      have hadd_p : G.addCompFlow (X' i) (G.unitCompFlow i (e.1, G.currVertex i (X i))) = X i :=
        he_eq.symm ▸ hadd_c
      have hsf_p : G.IsCompSwitchingFlowTo i
          (G.addCompFlow (X' i) (G.unitCompFlow i (e.1, G.currVertex i (X i))))
          (G.currVertex i (X i)) := hadd_p.symm ▸ hsf
      have hlue_p : FuncDigraph.IsLueValid
          (G.compLueNext i (G.addCompFlow (X' i) (G.unitCompFlow i (e.1, G.currVertex i (X i)))))
          (G.currVertex i (X i)) := hadd_p.symm ▸ hX.compLue i
      have hp := hsf'_u.isCompLastUsedPred_of_inc he_p hlue'_u hsf_p hlue_p
      rwa [hadd_p] at hp
    refine ⟨?_, he2, hpred⟩
    obtain ⟨-, hnl', hinv⟩ := G.inc_inversion_rsf hX' he (hadd ▸ hX)
    obtain ⟨j', hj'⟩ := hX'.pendingChain
    generalize hr'_def : (G.pendingComps X').card = r' at j' hj'
    have hact' : G.activeComp X' = j' (Fin.last r') := hj'.activeComp_eq
    rcases hinv with ⟨hs', hi_act', -⟩ | ⟨hc', hpen', b, d, hci', hcd', rfl⟩
    · have hi_npen' : i ∉ G.pendingComps X' := hi_act' ▸ hnl'
      have hi_ncomp' : i ∉ G.completeComps X' := fun hc =>
        CompVertex.not_isExit_of_isSource (hi_act' ▸ hs') (G.mem_completeComps_iff.mp hc)
      have he_int : e ∈ G.internalEdges i :=
        G.mem_internalEdges_of_isSource he (he1 ▸ hi_act' ▸ hs')
      have hcc_pos : ∀ l, 0 < G.completedCallCount X l ↔ 0 < G.completedCallCount X' l := by
        intro l
        simp only [completedCallCount_pos_iff, ← hadd]
        refine exists_congr fun a => exists_congr fun b => and_congr_right fun _ =>
          exists_congr fun f => and_congr_right fun hf => ?_
        by_cases ha : a = i
        · cases ha
          have hne : f ≠ e := fun h => by
            obtain ⟨d', hd'⟩ := G.mem_boxEdges_iff.mp hf
            have he_pot : e ∈ G.potentialEdges i := by
              rw [← h]; exact G.mem_potentialEdges_iff.mpr ⟨b, d', hd'⟩
            exact Finset.disjoint_left.mp (G.disjoint_internalEdges_potentialEdges i) he_int he_pot
          simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply, hne,
            ↓reduceIte, add_zero]
        · rw [addFlow_apply, G.unitFlow_of_ne _ ha, addCompFlow_apply, zeroCompFlow_apply, add_zero]
      rcases hci : G.currVertex i (X i) with n | b | ⟨b, d⟩
      · have hnext_eq : G.pendingNext X = G.pendingNext X' := by
          funext l
          by_cases hl : l = i
          · subst hl
            have hn2 : G.pendingNext X' l = none :=
              Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp hi_npen')
            rw [hn2]; simp only [pendingNext_apply, hci]
          · simp only [pendingNext_apply, hother l hl]
        have hJ_eq : G.pendingComps X = G.pendingComps X' := by
          ext l; simp only [← G.pendingNext_isSome_iff, hnext_eq]
        have hj_new : G.IsPendingChain X j' :=
          ⟨by rw [hJ_eq, hr'_def], hj'.2.1, hj'.2.2.1, fun l => hJ_eq ▸ hj'.2.2.2.1 l,
            fun a z => by change G.pendingNext X a = _ ↔ _; rw [hnext_eq]; exact hj'.2.2.2.2 a z⟩
        have hact_eq : G.activeComp X = i :=
          hj_new.activeComp_eq.trans (hact'.symm.trans hi_act'.symm)
        have hi_npen : i ∉ G.pendingComps X := hJ_eq ▸ hi_npen'
        have hi_nz : X i ≠ G.zeroCompFlow i := fun hz => by rw [hz] at hpos; exact lt_irrefl 0 hpos
        have hi_cc0 : G.completedCallCount X i = 0 := by
          by_contra h
          exact hi_ncomp' (hX'.rsf.mem_completeComps_of_cc_pos
            ((hcc_pos i).mp (Nat.pos_of_ne_zero h)))
        rw [ite_eq_left ⟨hact_eq.symm ▸ hi_npen, hact_eq.symm ▸ hi_nz, hact_eq.symm ▸ hi_cc0⟩,
          hact_eq]
      · have hli : i = j' (Fin.last r') := hi_act'.trans hact'
        have hupd_p : G.pendingNext X =
            Function.update (G.pendingNext X') (j' (Fin.last r')) (some (G.boxLabel i b)) := by
          funext l
          by_cases hl : l = i
          · subst hl; simp only [← hli, Function.update_self, pendingNext_apply, hci]
          · have hl' : l ≠ j' (Fin.last r') := hli ▸ hl
            simp only [Function.update_of_ne hl', pendingNext_apply, hother l hl]
        have hnp_last : j' (Fin.last r') ∉ G.pendingComps X' := hli ▸ hi_npen'
        obtain ⟨hJ_eq, j, hj, hlast⟩ :=
          G.isPendingChain_extend hj' hnp_last (G.boxLabel i b) hupd_p
        rw [← hli] at hJ_eq
        have hact_eq : G.activeComp X = G.boxLabel i b := hj.activeComp_eq.trans hlast
        have hcond_false : ¬(G.activeComp X ∉ G.pendingComps X ∧
            X (G.activeComp X) ≠ G.zeroCompFlow (G.activeComp X) ∧
            G.completedCallCount X (G.activeComp X) = 0) := by
          rintro ⟨hc_np, hc_nz, hc_cc⟩
          rw [hact_eq] at hc_np hc_nz hc_cc
          have hne_i : G.boxLabel i b ≠ i := fun h => by
            rw [h, hJ_eq] at hc_np; exact hc_np (Finset.mem_insert_self i _)
          have hc_np' : G.boxLabel i b ∉ G.pendingComps X' := fun hp =>
            hc_np (hJ_eq ▸ Finset.mem_insert_of_mem hp)
          have hc_nz' : X' (G.boxLabel i b) ≠ G.zeroCompFlow _ := by rwa [hother _ hne_i]
          have hc_na' : G.boxLabel i b ≠ G.activeComp X' := hi_act' ▸ hne_i
          have hc_comp' : G.boxLabel i b ∈ G.completeComps X' := by
            rcases hX'.compStatus (G.boxLabel i b) with hp | hc | hz | ha
            · exact (hc_np' hp).elim
            · exact hc
            · exact (hc_nz' hz).elim
            · exact (hc_na' ha).elim
          have hpos_cc := (hcc_pos _).mpr (hX'.cc_pos_of_complete_ne_active hc_comp' hc_nz' hc_na')
          omega
        rw [ite_eq_right hcond_false, hact_eq]
        simp only [pendingEdge_iff, pendingNext_apply, hci]
      · have he2' : e.2 = G.currVertex i (X i) := he2
        have hdest : (CompVertex.retPort b d : G.Vertex i).IsDest (G.entry i) := by
          obtain ⟨us, h | h⟩ := G.mem_internalEdges_iff.mp he_int
          · have hw : (G.s0 i us).1 = .retPort b d := (Prod.mk.inj h).2.symm.trans (he2'.trans hci)
            exact hw ▸ (G.s0 i us).2
          · have hw : (G.s1 i us).1 = .retPort b d := (Prod.mk.inj h).2.symm.trans (he2'.trans hci)
            exact hw ▸ (G.s1 i us).2
        exact (CompVertex.not_isReturn_of_isDest hdest trivial).elim
    · -- Way B: `e = (.callPort b, .retPort b d)` popped a completed call from `i`.
      have he2' : G.currVertex i (X i) = .retPort b d := he2.symm
      obtain ⟨m, rfl, hm_s⟩ := (hj'.2.2.2.2 _ _).mp hpen'
      have hc_npen' : G.activeComp X' ∉ G.pendingComps X' :=
        Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X') hc'
      have hm_last : m.succ = Fin.last r' := by
        by_contra hne
        obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hne
        exact hc_npen' ((hj'.2.2.2.1 _).mpr ⟨m', (congrArg j' hm').trans hm_s.symm⟩)
      obtain ⟨r₀, rfl⟩ : ∃ r₀, r' = r₀ + 1 := ⟨r' - 1, by have := m.isLt; omega⟩
      have hm_eq_last : m = Fin.last r₀ := by
        have h1 := congrArg Fin.val hm_last
        rw [Fin.val_succ, Fin.val_last] at h1
        exact Fin.ext (show m.val = r₀ by omega)
      have hi_eq : j' m.castSucc = j' (Fin.last r₀).castSucc := by rw [hm_eq_last]
      have hupd_p : G.pendingNext X =
          Function.update (G.pendingNext X') (j' (Fin.last r₀).castSucc) none := by
        funext l
        by_cases hl : l = j' m.castSucc
        · subst hl; simp only [← hi_eq, Function.update_self, pendingNext_apply, he2']
        · have hl' : l ≠ j' (Fin.last r₀).castSucc := hi_eq ▸ hl
          simp only [Function.update_of_ne hl', pendingNext_apply, hother l hl]
      obtain ⟨hJ_eq, j, hj, hlast⟩ := G.isPendingChain_shrink hj' hupd_p
      rw [← hi_eq] at hJ_eq hlast
      have hact_eq : G.activeComp X = j' m.castSucc := hj.activeComp_eq.trans hlast
      have hi_npen : j' m.castSucc ∉ G.pendingComps X := by
        rw [hJ_eq]; exact Finset.notMem_erase _ _
      have hi_nz : X (j' m.castSucc) ≠ G.zeroCompFlow _ := fun hz => by
        rw [hz] at hpos; exact lt_irrefl 0 hpos
      have hi_ncomp' : j' m.castSucc ∉ G.completeComps X' :=
        Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X')
          (G.mem_pendingComps_iff.mpr (by rw [hci']; trivial))
      have hcal_ne : G.boxLabel (j' m.castSucc) b ≠ j' m.castSucc := fun h =>
        hi_ncomp' (G.mem_completeComps_iff.mpr (by rw [← h, hcd']; exact d.2))
      have hi_cc0 : G.completedCallCount X (j' m.castSucc) = 0 := by
        by_contra hnz_cc
        obtain ⟨a, b', hab', f, hf, hpf⟩ :=
          G.completedCallCount_pos_iff.mp (Nat.pos_of_ne_zero hnz_cc)
        have hpf' : 0 < X' a f := by
          rw [← hadd] at hpf
          by_cases ha : a = j' m.castSucc
          · cases ha
            have hne_f : f ≠ (.callPort b, .retPort b d) := fun h => by
              have hbb : b' = b := by
                by_contra hbn
                have hf' : (CompVertex.callPort b, CompVertex.retPort b d) ∈
                    G.boxEdges (j' m.castSucc) b' := by rwa [← h]
                exact Finset.disjoint_left.mp (G.disjoint_boxEdges (j' m.castSucc) hbn) hf'
                  (G.boxEdge_mem_boxEdges (j' m.castSucc) b d)
              exact hcal_ne (hbb ▸ hab')
            simpa only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply, hne_f,
              ↓reduceIte,
              add_zero] using hpf
          · simpa only [addFlow_apply, G.unitFlow_of_ne _ ha, addCompFlow_apply, zeroCompFlow_apply,
            add_zero]
              using hpf
        exact hi_ncomp' (hab' ▸ hX'.rsf.mem_completeComps_of_boxPos hf hpf')
      rw [ite_eq_left ⟨hact_eq.symm ▸ hi_npen, hact_eq.symm ▸ hi_nz, hact_eq.symm ▸ hi_cc0⟩,
        hact_eq]
  obtain ⟨p₀, hm₀, hp₀, hr₀⟩ := G.dec_exists hX hnz
  refine ⟨p₀, ⟨hm₀, hp₀, hr₀⟩, fun p₁ ⟨hm₁, hp₁, hr₁⟩ => ?_⟩
  rcases p₀ with ⟨i₀, e₀⟩; rcases p₁ with ⟨i₁, e₁⟩
  obtain ⟨hc₀, hs₀, hpr₀⟩ := hwhich_comp i₀ e₀ hm₀ hp₀ hr₀
  obtain ⟨hc₁, hs₁, hpr₁⟩ := hwhich_comp i₁ e₁ hm₁ hp₁ hr₁
  have hi_eq : i₁ = i₀ := by
    split_ifs at hc₀ hc₁ with hcond
    · exact hc₁.trans hc₀.symm
    · obtain ⟨j, hj⟩ := hX.pendingChain
      generalize hr_x : (G.pendingComps X).card = rx at j hj
      obtain ⟨m₀, rfl, -⟩ := (hj.2.2.2.2 _ _).mp hc₀
      obtain ⟨m₁, rfl, -⟩ := (hj.2.2.2.2 _ _).mp hc₁
      have htrunc : ∀ (m : Fin rx)
          (ex : G.Vertex (j m.castSucc) × G.Vertex (j m.castSucc)),
          ex ∈ G.flowEdges (j m.castSucc) → 0 < X (j m.castSucc) ex →
          G.IsRunLikeRSF (G.subUnitFlow X (j m.castSucc) ex) →
          m.succ = Fin.last rx := by
        intro m ex hex hpx hrl
        by_contra hne
        let i := j m.castSucc
        let Y := G.subUnitFlow X i ex
        have hm_lt : m.val + 1 ≤ rx - 1 := by
          have := m.isLt
          have hne_v : m.val + 1 ≠ rx := fun h => hne (Fin.ext h)
          omega
        have hadd : G.addCompFlow (Y i) (G.unitCompFlow i ex) = X i := by
          have hc := congrFun (G.addFlow_subUnitFlow_cancel (i := i) hpx) i
          change G.addCompFlow (Y i) (G.unitFlow i ex i) = X i at hc
          rwa [G.unitFlow_self] at hc
        have hsf_x : G.IsCompSwitchingFlowTo i
            (G.addCompFlow (Y i) (G.unitCompFlow i ex)) (G.currVertex i (X i)) :=
          hadd.symm ▸ (hX.rsf.comp i).spec
        have hlue_x : FuncDigraph.IsLueValid
            (G.compLueNext i (G.addCompFlow (Y i) (G.unitCompFlow i ex)))
            (G.currVertex i (X i)) :=
          hadd.symm ▸ hX.compLue i
        obtain ⟨hex1, hex2, -, -⟩ := (hrl.rsf.comp i).spec.inc_inversion hex hsf_x hlue_x
        have hi_call : (G.currVertex i (X i)).IsCall :=
          G.mem_pendingComps_iff.mp ((hj.2.2.2.1 i).mpr ⟨m, rfl⟩)
        have hex1_src : ex.1.IsSource := by
          rcases hci : G.currVertex i (X i) with _ | b | _
          · rw [hci] at hi_call; exact hi_call.elim
          · obtain ⟨us, h | h⟩ := G.mem_internalEdges_iff.mp
              (G.mem_internalEdges_of_snd_eq_callPort hex (hex2.trans hci))
            · exact (Prod.mk.inj h).1.symm ▸ us.2
            · exact (Prod.mk.inj h).1.symm ▸ us.2
          · rw [hci] at hi_call; exact hi_call.elim
        have hupd : G.pendingNext Y = Function.update (G.pendingNext X) i none := by
          funext l
          by_cases hl : l = i
          · subst hl
            rw [Function.update_self]
            have hnc : ¬(G.currVertex i (Y i)).IsCall := by
              rw [← hex1]; exact CompVertex.not_isCall_of_isSource hex1_src
            exact Option.not_isSome_iff_eq_none.mp (mt G.pendingNext_isSome_iff.mp
              (mt G.mem_pendingComps_iff.mp hnc))
          · have hoth : Y l = X l := by
              funext e'; simp only [Y, subUnitFlow_apply, G.unitFlow_of_ne _ hl, subCompFlow_apply,
                zeroCompFlow_apply, Nat.sub_zero]
            simp only [pendingNext_apply, hoth, Function.update_of_ne hl]
        have hcardY : (G.pendingComps Y).card = rx - 1 := by
          have hJY : G.pendingComps Y = (G.pendingComps X).erase i := by
            ext l; rw [← G.pendingNext_isSome_iff, hupd, Finset.mem_erase,
              ← G.pendingNext_isSome_iff]
            by_cases hl : l = i
            · subst hl; simp only [Function.update_self, Option.isSome_none, Bool.false_eq_true,
                ne_eq, not_true_eq_false, false_and]
            · simp only [Function.update_of_ne hl, ne_eq, hl, not_false_eq_true, true_and]
          rw [hJY, Finset.card_erase_of_mem ((hj.2.2.2.1 i).mpr ⟨m, rfl⟩), hr_x]
        obtain ⟨jY, hjY⟩ := hrl.pendingChain
        have hit_m : ∀ (n : ℕ) (hn : n ≤ m.val),
            FuncDigraph.iter (G.pendingNext Y) n 0 =
              some (j ⟨n, lt_of_le_of_lt hn (Nat.lt_succ_of_lt m.isLt)⟩) := by
          intro n hn
          induction n with
          | zero => simp only [FuncDigraph.iter_zero, ← hj.2.1]; rfl
          | succ n ih =>
            have hnm : n < m.val := hn
            have hnr : n < rx := lt_trans hnm m.isLt
            rw [FuncDigraph.iter_succ, ih (Nat.le_of_lt hnm), Option.bind_some, hupd]
            have hne_n : j ⟨n, Nat.lt_succ_of_lt hnr⟩ ≠ i := fun h => by
              have hcs : (fun q : Fin rx => j q.castSucc) ⟨n, hnr⟩ =
                (fun q : Fin rx => j q.castSucc) m := h
              have hv := congrArg Fin.val (hj.2.2.1 hcs)
              dsimp only at hv; omega
            rw [Function.update_of_ne hne_n]
            exact hj.step_eq ⟨n, hnr⟩
        have hit_none : FuncDigraph.iter (G.pendingNext Y) (m.val + 1) 0 = none := by
          rw [FuncDigraph.iter_succ, hit_m m.val le_rfl, Option.bind_some, hupd]
          exact Function.update_self i none (G.pendingNext X)
        have hcardY' : (G.pendingComps (G.subUnitFlow X i ex)).card = rx - 1 := hcardY
        have := hjY.iter_eq (m.val + 1) (by rw [hcardY']; exact hm_lt)
        rw [hit_none] at this; cases this
      have hm_eq : m₁ = m₀ := Fin.succ_inj.mp
        ((htrunc m₁ e₁ hm₁ hp₁ hr₁).trans (htrunc m₀ e₀ hm₀ hp₀ hr₀).symm)
      rw [hm_eq]
  subst hi_eq
  have hi_nz : X i₁ ≠ G.zeroCompFlow i₁ := fun hz => by rw [hz] at hp₁; exact lt_irrefl 0 hp₁
  obtain ⟨u, -, huniq_u⟩ :=
    (hX.rsf.comp i₁).spec.existsUnique_lastUsedPred (hX.compLue i₁) hi_nz
  have he1 : e₁.1 = e₀.1 := (huniq_u e₁.1 hpr₁).trans (huniq_u e₀.1 hpr₀).symm
  have he2 : e₁.2 = e₀.2 := hs₁.trans hs₀.symm
  exact Sigma.ext rfl (heq_of_eq (Prod.ext he1 he2))

/-- A run-like flow `X ∈ 𝒳` equals `0` iff `Val(X) = 0`. -/
theorem IsRunLikeRSF.eq_zeroFlow_iff_flowVal_eq_zero {G : RecArrivalGraph.{u} k} [NeZero k]
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) :
    X = G.zeroFlow ↔ G.flowVal X = 0 := by
  refine ⟨fun h => h ▸ G.flowVal_zeroFlow, fun h0 => ?_⟩
  have hall := Finset.sum_eq_zero_iff.mp h0
  funext l
  exact ((hX.rsf.comp l).spec.eq_zeroCompFlow_iff_compFlowVal_eq_zero).mpr
    (hall l (Finset.mem_univ l))

/-- **Uniqueness of run-like RSFs by `Val`:** any two `X₁, X₂ ∈ 𝒳` with `Val(X₁) = Val(X₂)` are
equal (`local-rec-arrival.tex:334`). -/
theorem isRunLikeRSF_eq_of_flowVal_eq [NeZero k] {X₁ X₂ : G.RecFlow}
    (h₁ : G.IsRunLikeRSF X₁) (h₂ : G.IsRunLikeRSF X₂) (hv : G.flowVal X₁ = G.flowVal X₂) :
    X₁ = X₂ := by
  suffices ∀ (m : ℕ) {Y₁ Y₂ : G.RecFlow}, G.IsRunLikeRSF Y₁ → G.IsRunLikeRSF Y₂ →
      G.flowVal Y₁ = m → G.flowVal Y₂ = m → Y₁ = Y₂ from
    this (G.flowVal X₁) h₁ h₂ rfl hv.symm
  intro m
  induction m with
  | zero =>
    intro Y₁ Y₂ hY₁ hY₂ hv₁ hv₂
    rw [hY₁.eq_zeroFlow_iff_flowVal_eq_zero.mpr hv₁,
        hY₂.eq_zeroFlow_iff_flowVal_eq_zero.mpr hv₂]
  | succ m ih =>
    intro Y₁ Y₂ hY₁ hY₂ hv₁ hv₂
    have hnz₁ : Y₁ ≠ G.zeroFlow := fun h => by rw [h, G.flowVal_zeroFlow] at hv₁; omega
    have hnz₂ : Y₂ ≠ G.zeroFlow := fun h => by rw [h, G.flowVal_zeroFlow] at hv₂; omega
    obtain ⟨⟨i₁, e₁⟩, h₁, -⟩ := (G.unique_dec_rsf hY₁).1 hnz₁
    obtain ⟨⟨i₂, e₂⟩, h₂, -⟩ := (G.unique_dec_rsf hY₂).1 hnz₂
    obtain ⟨hm₁, hp₁, hr₁⟩ : e₁ ∈ G.flowEdges i₁ ∧ 0 < Y₁ i₁ e₁ ∧
      G.IsRunLikeRSF (G.subUnitFlow Y₁ i₁ e₁) := h₁
    obtain ⟨hm₂, hp₂, hr₂⟩ : e₂ ∈ G.flowEdges i₂ ∧ 0 < Y₂ i₂ e₂ ∧
      G.IsRunLikeRSF (G.subUnitFlow Y₂ i₂ e₂) := h₂
    have hv₁' : G.flowVal (G.subUnitFlow Y₁ i₁ e₁) = m := by
      have := G.flowVal_sub_unit Y₁ hm₁ hp₁; omega
    have hv₂' : G.flowVal (G.subUnitFlow Y₂ i₂ e₂) = m := by
      have := G.flowVal_sub_unit Y₂ hm₂ hp₂; omega
    have hprev_eq := ih hr₁ hr₂ hv₁' hv₂'
    set Z := G.subUnitFlow Y₁ i₁ e₁
    have hadd₁ : G.addFlow Z (G.unitFlow i₁ e₁) = Y₁ := G.addFlow_subUnitFlow_cancel hp₁
    have hadd₂ : G.addFlow Z (G.unitFlow i₂ e₂) = Y₂ := by
      rw [hprev_eq]; exact G.addFlow_subUnitFlow_cancel hp₂
    obtain ⟨hnc, hnl, -⟩ := G.inc_inversion_rsf hr₁ hm₁ (hadd₁ ▸ hY₁)
    obtain ⟨p, -, huniq⟩ := (G.unique_inc_rsf hr₁).1 ⟨hnc, hnl⟩
    have hp_eq : (⟨i₁, e₁⟩ : Σ i, G.Vertex i × G.Vertex i) = ⟨i₂, e₂⟩ :=
      (huniq ⟨i₁, e₁⟩ ⟨hm₁, hadd₁ ▸ hY₁⟩).trans (huniq ⟨i₂, e₂⟩ ⟨hm₂, hadd₂ ▸ hY₂⟩).symm
    injection hp_eq with hi he
    subst hi; cases eq_of_heq he
    exact hadd₁.symm.trans hadd₂

end Flows

/-! ### 6. Figure 3 Example (`fig:non-term`) and Empty-Exit Box-Condition Witness -/

/-- The 2-component mutually recursive instance of **Figure 3** (`fig:non-term`,
`local-rec-arrival.tex:201-220`): each component `G^l` (`l ∈ {0, 1}`) has entry `0`, exit `1`, and a
single box calling `G^{1 - l}`, stepping `o_l → call → ret → d_l`. -/
@[expose] def fig3Graph : RecArrivalGraph 2 where
  Node _ := Fin 2
  Box _ := Unit
  boxLabel i _ := 1 - i
  entry _ := 0
  exits _ := {1}
  s0 _ u := match u.1 with
    | .node _ => ⟨.callPort (), trivial⟩
    | .callPort _ => ⟨.callPort (), trivial⟩
    | .retPort _ _ => ⟨.node (1 : Fin 2), fun h => by cases h⟩
  s1 _ u := match u.1 with
    | .node _ => ⟨.callPort (), trivial⟩
    | .callPort _ => ⟨.callPort (), trivial⟩
    | .retPort _ _ => ⟨.node (1 : Fin 2), fun h => by cases h⟩

/-- **Figure 3 pathology (`local-rec-arrival.tex:199-220`):** `fig3Graph` admits a recursive
switching flow `X = ((1, 1, 1), (1, 1, 1)) ∈ ℛ` whose current vertex in both components is the exit
`d_l = 1`, even though the run on `fig3Graph` alternates recursive calls forever and never
terminates (and `X ∉ 𝒳` because `C^Com_X` contains the 2-cycle `0 ↔ 1`). -/
theorem fig3_rsf_does_not_certify_termination :
    ∃ X : fig3Graph.RecFlow,
      fig3Graph.IsRecSwitchingFlow X ∧
      (∀ l : Fin 2, fig3Graph.currVertex l (X l) = .node (1 : Fin 2) ∧
        fig3Graph.IsCompComplete l (X l)) ∧
      ¬fig3Graph.IsRunLikeRSF X ∧
      ¬fig3Graph.Terminates := by
  let X0 : ∀ l : Fin 2, fig3Graph.CompFlow l := fun l =>
    let x1 := fig3Graph.addCompFlow (fig3Graph.zeroCompFlow l)
      (fig3Graph.unitCompFlow l (.node (0 : Fin 2), .callPort ()))
    let x2 := fig3Graph.addCompFlow x1
      (fig3Graph.unitCompFlow l (.callPort (),
        .retPort () ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩))
    fig3Graph.addCompFlow x2
      (fig3Graph.unitCompFlow l (.retPort () ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩,
        .node (1 : Fin 2)))
  let X : fig3Graph.RecFlow := X0
  have hsf : ∀ l : Fin 2, fig3Graph.IsCompSwitchingFlowTo l (X l) (.node (1 : Fin 2)) := by
    intro l
    have h0 := fig3Graph.zeroCompFlow_isCompSwitchingFlowTo l
    have hl0 := fig3Graph.zeroFlow_isRunLikeRSF.compLue l
    rw [zeroFlow_apply, fig3Graph.currVertex_zeroCompFlow] at hl0
    let src0 : fig3Graph.Source l := ⟨.node (0 : Fin 2), fun h => by
      have : (0 : Fin 2) = 1 := Finset.mem_singleton.mp h; cases this⟩
    have h0' : fig3Graph.IsCompSwitchingFlowTo l (fig3Graph.zeroCompFlow l) src0.1 := h0
    have hl0' : FuncDigraph.IsLueValid
        (fig3Graph.compLueNext l (fig3Graph.zeroCompFlow l)) src0.1 := hl0
    obtain ⟨h1, hl1⟩ := h0'.inc_source hl0'
    have hns0 : fig3Graph.nextSwitchDest l (fig3Graph.zeroCompFlow l) src0 = .callPort () := rfl
    rw [hns0] at h1 hl1
    let ex1 : fig3Graph.ExitNode (fig3Graph.boxLabel l ()) :=
      ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩
    obtain ⟨h2, hl2⟩ := h1.inc_box ex1 hl1 (fun f hf _ => by
      obtain ⟨⟨dn, hdn⟩, rfl⟩ := fig3Graph.mem_boxEdges_iff.mp hf
      cases Finset.mem_singleton.mp hdn; rfl)
    let srcR : fig3Graph.Source l := ⟨.retPort () ex1, trivial⟩
    let x2 := fig3Graph.addCompFlow
      (fig3Graph.addCompFlow (fig3Graph.zeroCompFlow l)
        (fig3Graph.unitCompFlow l (src0.1, .callPort ())))
      (fig3Graph.unitCompFlow l (.callPort (), .retPort () ex1))
    have h2' : fig3Graph.IsCompSwitchingFlowTo l x2 srcR.1 := h2
    have hl2' : FuncDigraph.IsLueValid (fig3Graph.compLueNext l x2) srcR.1 := hl2
    obtain ⟨h3, -⟩ := h2'.inc_source hl2'
    have hnsR : fig3Graph.nextSwitchDest l x2 srcR = .node (1 : Fin 2) := by
      simp only [nextSwitchDest_apply]; split_ifs <;> rfl
    rwa [hnsR] at h3
  have hpos_box : ∀ l : Fin 2,
      0 < X l (.callPort (), .retPort () ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩) := by
    intro l
    simp only [X, X0, addCompFlow_apply, unitCompFlow_apply, ↓reduceIte]
    omega
  have hrsf : fig3Graph.IsRecSwitchingFlow X :=
    ⟨fun l => ⟨.node (1 : Fin 2), hsf l⟩, fun l b ⟨d, hd⟩ _ => by
      have hd1 : d = (1 : Fin 2) := Finset.mem_singleton.mp hd
      subst hd1; exact (hsf _).currVertex_eq⟩
  have hcyc : Relation.TransGen (fig3Graph.completedEdge X) 0 0 := by
    have h01 : fig3Graph.completedEdge X 0 1 :=
      ⟨(), rfl, _, fig3Graph.boxEdge_mem_boxEdges 0 () ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩,
        hpos_box 0⟩
    have h10 : fig3Graph.completedEdge X 1 0 :=
      ⟨(), rfl, _, fig3Graph.boxEdge_mem_boxEdges 1 () ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩,
        hpos_box 1⟩
    exact .tail (.single h01) h10
  have hdepth : (fig3Graph.mainRun 4).stack.depth = 2 := rfl
  exact ⟨X, hrsf, fun l => ⟨(hsf l).currVertex_eq, by
      rw [isCompComplete_iff, (hsf l).currVertex_eq]
      exact Finset.mem_singleton_self (1 : Fin 2)⟩,
    fun hrl => hrl.comAcyclic 0 hcyc,
    fig3Graph.rec_depth_bound ⟨4, rfl⟩ (by rw [hdepth])⟩

/-- Empty-exit witness for the Box Condition (`local-rec-arrival.tex:165` vs. `183, 196`): a
2-component instance where `Ex_2 = ∅` so `F_{b, 1} = ∅`, hence the literal existential formula
`∃ fb ∈ F_{b, 1}, …` is false even for the zero flow `0¹`, whereas `0¹` satisfies
`IsCompSwitchingFlowTo`. -/
theorem empty_exit_box_condition_witness :
    ∃ (G : RecArrivalGraph.{0} 2) (b : G.Box 0),
      G.exits (G.boxLabel 0 b) = ∅ ∧
      G.boxEdges 0 b = ∅ ∧
      G.IsCompSwitchingFlowTo 0 (G.zeroCompFlow 0) (G.entryVertex 0) ∧
      ¬∃ fb ∈ G.boxEdges 0 b, ∀ f ∈ G.boxEdges 0 b, f ≠ fb → G.zeroCompFlow 0 f = 0 := by
  let G : RecArrivalGraph 2 :=
    { Node := fun _ => Fin 2
      Box := fun i => Fin (if i = 0 then 1 else 0)
      boxLabel := fun i _ => if i = 0 then 1 else 0
      entry := fun _ => (0 : Fin 2)
      exits := fun i => if i = 0 then {(1 : Fin 2)} else ∅
      s0 := fun _ _ => ⟨.node (1 : Fin 2), fun h => by cases h⟩
      s1 := fun _ _ => ⟨.node (1 : Fin 2), fun h => by cases h⟩ }
  let b : G.Box 0 := ⟨0, Nat.zero_lt_one⟩
  have hex : G.exits (G.boxLabel 0 b) = ∅ := rfl
  have hbe : G.boxEdges 0 b = ∅ := by
    ext e
    simp only [G.mem_boxEdges_iff, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hd⟩, -⟩
    rw [hex] at hd; cases hd
  exact ⟨G, b, hex, hbe, G.zeroCompFlow_isCompSwitchingFlowTo 0,
    by rw [hbe]; rintro ⟨_, h, -⟩; cases h⟩

attribute [nolint defsWithUnderscore] fig3Graph

end RecArrivalGraph

end Papers.arxiv_2310_01004

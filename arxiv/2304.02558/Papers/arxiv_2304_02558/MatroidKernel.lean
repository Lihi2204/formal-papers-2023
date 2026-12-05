module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.MatroidKernelDefs
public import Papers.arxiv_2304_02558.CopyBlocking
import Papers.arxiv_2304_02558.Combinatorics
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# $\frac{3}{2}$-Approximation for $\textsc{Max-}c\gamma\textsc{-kernel}$ (Sections 4.2–4.3)

This module proves Claims 7, 8, 9, and Theorem 3 of `arXiv:2304.02558` (`main.tex:482-573`) on top
of the definitions, laminar matroid lift, Fleiner kernel construction, and master dominance lemmas
in `MatroidKernelDefs.lean`.

## Main results

* `Papers.arxiv_2304_02558.MaxCGKernelInstance.matKernelApproxSet_isCritical` (Claim 7):
  the projected common independent set `I.matKernelApproxSet` maximizes critical coverage among all
  common independent sets, proved via per-vertex Hall injections from `matroidfact` and an
  alternating-chain bound on `z_4, ..., z_{s+4}`.
* `Papers.arxiv_2304_02558.MaxCGKernelInstance.matKernelApproxSet_isCGStable` (Claim 8):
  `I.matKernelApproxSet` is $c\gamma$-stable, proved via fundamental-circuit dominance and the
  blocking-copy lemmas of `CopyBlocking.lean`.
* `Papers.arxiv_2304_02558.MaxCGKernelInstance.two_mul_card_le_three_mul_matKernelApproxSet`
  and `two_mul_card_le_three_mul_matKernelApproxSet_of_minStable` (Claim 9):
  `2 * N.card ≤ 3 * I.matKernelApproxSet.card` for every $c\gamma$-stable (and hence every
  $c\gamma$-min stable) common independent set `N`, proved via vertex-by-vertex contractions and
  Theorem `thm:matching` (`exists_optimalBase_exchange_injection`).
* `Papers.arxiv_2304_02558.MaxCGKernelInstance.theorem_matroidKernel_three_halves_approx`
  (Theorem 3): combined criticality, $c\gamma$-stability, $\frac{3}{2}$-approximation, polynomial
  oracle-query and rejection bounds, and laminar-matroid preservation.

## References

* Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems*,
  `arXiv:2304.02558`, Sections 4.2–4.3 (`main.tex:482-573`).
-/

public section

namespace Papers.arxiv_2304_02558

namespace MaxCGKernelInstance

variable {U W E : Type*}

/-! ### 1. Claim 7: Criticality of `matKernelApproxSet` (`main.tex:489-517`) -/

/-- One-sided critical-places dominance (Claim 7 core): for any matroid kernel `M'` on
`(I.extMatU s t, I.extMatW s t)` with `I.sumRankCritU ≤ s` and any common independent set `N`,
`projEdges M'` covers at least as many $U$-side critical places as `N`. -/
private theorem critPlacesU_le_of_matroidKernel [Fintype U] [Fintype E]
    (I : MaxCGKernelInstance U W E) (s t : ℕ) (hs : I.sumRankCritU ≤ s)
    {M' : Finset (ExtEdgeGen I.toSMTI s t)}
    (hker : Matroid.IsMatroidKernel (I.extMatU s t) (I.extMatW s t)
      (genBetterU I.toSMTI s t) (genBetterW I.toSMTI s t) (M' : Set _))
    {N : Finset E} (hN : I.IsCommonIndep N) :
    (by classical exact ((N.filter (· ∈ I.toSMTI.critEdge)).filter
      (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card) ≤
    (by classical exact (((projEdges M').filter (· ∈ I.toSMTI.critEdge)).filter
      (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card) := by
  classical
  set M : Finset E := projEdges M'
  have hker' := Matroid.isMatroidKernel_iff.mp hker
  have hM'U := hker'.2.1
  have hM'W := hker'.2.2.1
  have hMU : I.matroidU.Indep (M : Set E) := by
    dsimp only [M]; rw [coe_projEdges]; exact (extMatU_indep_iff.mp hM'U).1
  have hMW : I.matroidW.Indep (M : Set E) := by
    dsimp only [M]; rw [coe_projEdges]; exact (extMatW_indep_iff.mp hM'W).1
  obtain ⟨hNU_full, hNW_full⟩ := isCommonIndep_iff.mp hN
  let Mc : Finset E := M.filter (· ∈ I.toSMTI.critEdge)
  let Nc : Finset E := N.filter (· ∈ I.toSMTI.critEdge)
  let A : Finset E := (Nc \ Mc).filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)
  let B : Finset E := (Mc \ Nc).filter (fun f ↦ I.toSMTI.graph.left f ∈ I.toSMTI.critU)
  suffices hAB : A.card ≤ B.card by
    let C : Finset E := (Nc ∩ Mc).filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)
    have hN_eq : Nc.filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU) = C ∪ A := by
      ext e; simp only [C, A, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_sdiff]; tauto
    have hM_eq : Mc.filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU) = C ∪ B := by
      ext e; simp only [C, B, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_sdiff]; tauto
    have hCA : Disjoint C A := Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
      simp only [C, A, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at h₁ h₂
      exact h₂.1.2 h₁.1.2
    have hCB : Disjoint C B := Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
      simp only [C, B, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at h₁ h₂
      exact h₂.1.2 h₁.1.1
    change (Nc.filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card ≤
      (Mc.filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card
    rw [hN_eq, hM_eq, Finset.card_union_of_disjoint hCA, Finset.card_union_of_disjoint hCB]
    omega
  -- Bound `B.card ≤ I.sumRankCritU ≤ s`.
  have hB_le_s : B.card ≤ s := by
    refine (I.card_le_sumRankCritU (hMU.subset fun f hf ↦ ?_) fun f hf ↦
      (Finset.mem_filter.mp hf).2).trans hs
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).1).1
  -- Non-dependent per-vertex Hall injections on `W` (`φ`) and `U` (`ψ`).
  have hNu_ind : ∀ u : U, (I.matU u).Indep (I.incU Nc u : Set E) := fun u ↦ by
    rw [I.coe_incU]
    exact (matroidU_indep_iff.mp hNU_full u).subset
      (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.filter_subset _ N)))
  have hMu_ind : ∀ u : U, (I.matU u).Indep (I.incU Mc u : Set E) := fun u ↦ by
    rw [I.coe_incU]
    exact (matroidU_indep_iff.mp hMU u).subset
      (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.filter_subset _ M)))
  have hNw_ind : ∀ w : W, (I.matW w).Indep (I.incW Nc w : Set E) := fun w ↦ by
    rw [I.coe_incW]
    exact (matroidW_indep_iff.mp hNW_full w).subset
      (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.filter_subset _ N)))
  have hMw_ind : ∀ w : W, (I.matW w).Indep (I.incW Mc w : Set E) := fun w ↦ by
    rw [I.coe_incW]
    exact (matroidW_indep_iff.mp hMW w).subset
      (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.filter_subset _ M)))
  let DW (w : W) : Finset E :=
    (I.incW Nc w \ I.incW Mc w).filter fun e ↦ ¬ (I.matW w).Indep (insert e (I.incW Mc w : Set E))
  let DU (u : U) : Finset E :=
    (I.incU Nc u \ I.incU Mc u).filter fun e ↦ ¬ (I.matU u).Indep (insert e (I.incU Mc u : Set E))
  have hHallW : ∀ w : W, ∃ φ : E → E,
      (∀ e ∈ DW w, φ e ∈ I.incW Mc w \ I.incW Nc w ∧
        φ e ∈ (I.matW w).fundCircuit e (I.incW Mc w : Set E)) ∧
      (∀ e₁ ∈ DW w, ∀ e₂ ∈ DW w, φ e₁ = φ e₂ → e₁ = e₂) := fun w ↦ by
    obtain ⟨φ₀, hinj, hprop⟩ := exists_hall_injection_fundCircuit_sdiff (hNw_ind w) (hMw_ind w)
    refine ⟨fun e ↦ if h : e ∈ DW w then (φ₀ ⟨e, h⟩).1 else e, fun e he ↦ ?_,
      fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    · simp only [he, ↓reduceDIte]
      exact ⟨(φ₀ ⟨e, he⟩).2, (hprop ⟨e, he⟩).1⟩
    · simp only [he₁, he₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hinj (Subtype.ext heq))
  have hHallU : ∀ u : U, ∃ ψ : E → E,
      (∀ e ∈ DU u, ψ e ∈ I.incU Mc u \ I.incU Nc u ∧
        ψ e ∈ (I.matU u).fundCircuit e (I.incU Mc u : Set E)) ∧
      (∀ e₁ ∈ DU u, ∀ e₂ ∈ DU u, ψ e₁ = ψ e₂ → e₁ = e₂) := fun u ↦ by
    obtain ⟨ψ₀, hinj, hprop⟩ := exists_hall_injection_fundCircuit_sdiff (hNu_ind u) (hMu_ind u)
    refine ⟨fun e ↦ if h : e ∈ DU u then (ψ₀ ⟨e, h⟩).1 else e, fun e he ↦ ?_,
      fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    · simp only [he, ↓reduceDIte]
      exact ⟨(ψ₀ ⟨e, he⟩).2, (hprop ⟨e, he⟩).1⟩
    · simp only [he₁, he₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hinj (Subtype.ext heq))
  choose φ hφ_prop hφ_inj using hHallW
  choose ψ hψ_prop hψ_inj using hHallU
  -- Partial injection `F : Nc \ Mc ⇀ Mc \ Nc` via `φ (right e)`.
  let F : E → Option E := fun e ↦
    if e ∈ DW (I.toSMTI.graph.right e) then some (φ (I.toSMTI.graph.right e) e) else none
  -- Partial injection `G : Mc \ Nc ⇀ Nc \ Mc` as partial inverse of `ψ (left b)`.
  let G : E → Option E := fun b ↦
    if h : ∃ e ∈ DU (I.toSMTI.graph.left b), ψ (I.toSMTI.graph.left b) e = b then
      some h.choose
    else none
  have hFinj : ∀ {a₁ a₂ b}, F a₁ = some b → F a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b h₁ h₂
    dsimp only [F] at h₁ h₂
    split_ifs at h₁ with hc₁
    split_ifs at h₂ with hc₂
    have hb₁ : φ (I.toSMTI.graph.right a₁) a₁ = b := Option.some.inj h₁
    have hb₂ : φ (I.toSMTI.graph.right a₂) a₂ = b := Option.some.inj h₂
    have hr₁ : I.toSMTI.graph.right b = I.toSMTI.graph.right a₁ := by
      have hm := (Finset.mem_sdiff.mp (hφ_prop _ a₁ hc₁).1).1
      rw [hb₁] at hm; exact (I.mem_incW_iff.mp hm).2
    have hr₂ : I.toSMTI.graph.right b = I.toSMTI.graph.right a₂ := by
      have hm := (Finset.mem_sdiff.mp (hφ_prop _ a₂ hc₂).1).1
      rw [hb₂] at hm; exact (I.mem_incW_iff.mp hm).2
    have hr : I.toSMTI.graph.right a₂ = I.toSMTI.graph.right a₁ := hr₂.symm.trans hr₁
    rw [hr] at hc₂ hb₂
    exact hφ_inj (I.toSMTI.graph.right a₁) a₁ hc₁ a₂ hc₂ (hb₁.trans hb₂.symm)
  have hGinj : ∀ {b₁ b₂ a}, G b₁ = some a → G b₂ = some a → b₁ = b₂ := by
    intro b₁ b₂ a h₁ h₂
    dsimp only [G] at h₁ h₂
    split_ifs at h₁ with hc₁
    split_ifs at h₂ with hc₂
    have ha₁ : hc₁.choose = a := Option.some.inj h₁
    have ha₂ : hc₂.choose = a := Option.some.inj h₂
    have hmem₁ : a ∈ DU (I.toSMTI.graph.left b₁) := ha₁ ▸ hc₁.choose_spec.1
    have hmem₂ : a ∈ DU (I.toSMTI.graph.left b₂) := ha₂ ▸ hc₂.choose_spec.1
    have heq₁ : ψ (I.toSMTI.graph.left b₁) a = b₁ := ha₁ ▸ hc₁.choose_spec.2
    have heq₂ : ψ (I.toSMTI.graph.left b₂) a = b₂ := ha₂ ▸ hc₂.choose_spec.2
    have hl₁ : I.toSMTI.graph.left a = I.toSMTI.graph.left b₁ :=
      (I.mem_incU_iff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem₁).1).1).2
    have hl₂ : I.toSMTI.graph.left a = I.toSMTI.graph.left b₂ :=
      (I.mem_incU_iff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem₂).1).1).2
    have hl : I.toSMTI.graph.left b₁ = I.toSMTI.graph.left b₂ := hl₁.symm.trans hl₂
    rw [← heq₁, ← heq₂, hl]
  have hGmem : ∀ {b a}, G b = some a → (b ∈ B ↔ a ∈ A) := by
    intro b a hG
    dsimp only [G] at hG
    split_ifs at hG with hc
    have ha : hc.choose = a := Option.some.inj hG
    have haDU : a ∈ DU (I.toSMTI.graph.left b) := ha ▸ hc.choose_spec.1
    have hψa : ψ (I.toSMTI.graph.left b) a = b := ha ▸ hc.choose_spec.2
    have ha_sdiff_u := (Finset.mem_filter.mp haDU).1
    have ha_Nc : a ∈ Nc := (I.mem_incU_iff.mp (Finset.mem_sdiff.mp ha_sdiff_u).1).1
    have hal : I.toSMTI.graph.left a = I.toSMTI.graph.left b :=
      (I.mem_incU_iff.mp (Finset.mem_sdiff.mp ha_sdiff_u).1).2
    have ha_notMc : a ∉ Mc := fun h ↦
      (Finset.mem_sdiff.mp ha_sdiff_u).2 (I.mem_incU_iff.mpr ⟨h, hal⟩)
    have hb_sdiff_u :
        b ∈ I.incU Mc (I.toSMTI.graph.left b) \ I.incU Nc (I.toSMTI.graph.left b) := by
      have htmp := (hψ_prop (I.toSMTI.graph.left b) a haDU).1
      rw [hψa] at htmp
      exact htmp
    have hb_Mc : b ∈ Mc := (I.mem_incU_iff.mp (Finset.mem_sdiff.mp hb_sdiff_u).1).1
    have hb_notNc : b ∉ Nc := fun h ↦
      (Finset.mem_sdiff.mp hb_sdiff_u).2 (I.mem_incU_iff.mpr ⟨h, rfl⟩)
    simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, ha_Nc, ha_notMc, hb_Mc, hb_notNc, hal,
      true_and, not_false_eq_true]
  -- Helper: from `cand = z ck(a) ∈ extMatW.domSet M'`, extract `F a = some b` with `b ∈ B` and `P`.
  have hW_step : ∀ (a : E) (k : ℕ) (ck : Fin (s + 7)) (haA : a ∈ A)
      (hck_lo : 3 ≤ ck.1) (hck_hi : ck.1 ≤ s + 3) (hck_le : ck.1 ≤ k + 3)
      (hdomW : (⟨a, .z ck,
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).1).1).2,
           (Finset.mem_filter.mp haA).2⟩⟩ : ExtEdgeGen I.toSMTI s t) ∈
        (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _)),
      ∃ b ∈ B, F a = some b ∧
        ∃ b' ∈ M', b'.edge = b ∧ ∃ j : Fin (s + 7), b'.copy = .z j ∧ j.1 ≤ k + 3 := by
    intro a k ck haA hck_lo hck_hi hck_le hdomW
    have ha_sdiff := (Finset.mem_filter.mp haA).1
    have ha_u : I.toSMTI.graph.left a ∈ I.toSMTI.critU := (Finset.mem_filter.mp haA).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_crit : a ∈ I.toSMTI.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    let cand : ExtEdgeGen I.toSMTI s t := ⟨a, .z ck, ⟨ha_crit, ha_u⟩⟩
    obtain ⟨hdepW, hfcW⟩ := (mem_extMatW_domSet_iff_of_notMem hM'W ha_notM).mp hdomW
    set w := I.toSMTI.graph.right a
    have hMw_full : (I.matW w).Indep (I.incW M w : Set E) := by
      rw [I.coe_incW]; exact matroidW_indep_iff.mp hMW w
    have ha_notMw : a ∉ (I.incW M w : Set E) := fun h ↦ ha_notM (I.mem_incW_iff.mp h).1
    have ha_clMw : a ∈ (I.matW w).closure (I.incW M w : Set E) := by
      by_contra hnot
      exact hdepW ((hMw_full.insert_indep_iff_of_notMem ha_notMw).mpr
        ⟨by rw [I.matW_ground w, BipartiteMultigraph.mem_incW_iff], hnot⟩)
    have hcircW : (I.matW w).IsCircuit ((I.matW w).fundCircuit a (I.incW M w : Set E)) :=
      hMw_full.fundCircuit_isCircuit ha_clMw ha_notMw
    have hcirc_sub_Mc : (I.matW w).fundCircuit a (I.incW M w : Set E) ⊆
        insert a (I.incW Mc w : Set E) := by
      intro x hxC
      by_cases hxa : x = a
      · exact Set.mem_insert_iff.mpr (Or.inl hxa)
      · refine Set.mem_insert_of_mem a ?_
        have hxMw : x ∈ I.incW M w := (Set.mem_insert_iff.mp
          ((I.matW w).fundCircuit_subset_insert a (I.incW M w : Set E) hxC)).resolve_left hxa
        rcases I.mem_incW_iff.mp hxMw with ⟨hxM, hxw⟩
        rcases mem_projEdges_iff.mp hxM with ⟨b', hb'M', rfl⟩
        have hbetW := hfcW b' hb'M' hxC
        rcases genBetterW_z_elim (e' := cand) (f' := b') (k := ck) rfl hck_lo hck_hi hbetW with
          ⟨j, hbc, _⟩
        have hval := b'.valid; rw [hbc] at hval
        exact I.mem_incW_iff.mpr ⟨Finset.mem_filter.mpr ⟨hxM, hval.1⟩, hxw⟩
    have ha_depMc : ¬ (I.matW w).Indep (insert a (I.incW Mc w : Set E)) := fun hind ↦
      hcircW.not_indep (hind.subset hcirc_sub_Mc)
    have haDW : a ∈ DW w := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨I.mem_incW_iff.mpr ⟨ha_Nc, rfl⟩,
        fun h ↦ ha_notMc (I.mem_incW_iff.mp h).1⟩, ha_depMc⟩
    let b : E := φ w a
    have hb_sdiff : b ∈ I.incW Mc w \ I.incW Nc w := (hφ_prop w a haDW).1
    have hb_fc_Mc : b ∈ (I.matW w).fundCircuit a (I.incW Mc w : Set E) := (hφ_prop w a haDW).2
    have hfc_eq : (I.matW w).fundCircuit a (I.incW M w : Set E) =
        (I.matW w).fundCircuit a (I.incW Mc w : Set E) :=
      hcircW.eq_fundCircuit_of_subset (hMw_ind w) hcirc_sub_Mc
    have hb_fc_M : b ∈ (I.matW w).fundCircuit a (I.incW M w : Set E) := hfc_eq.symm ▸ hb_fc_Mc
    have hb_Mc : b ∈ Mc := (I.mem_incW_iff.mp (Finset.mem_sdiff.mp hb_sdiff).1).1
    have hb_notNc : b ∉ Nc := fun h ↦
      (Finset.mem_sdiff.mp hb_sdiff).2 (I.mem_incW_iff.mpr ⟨h, (I.mem_incW_iff.mp
        (Finset.mem_sdiff.mp hb_sdiff).1).2⟩)
    rcases mem_projEdges_iff.mp (Finset.mem_filter.mp hb_Mc).1 with ⟨b', hb'M', hb'e⟩
    have hbetW := hfcW b' hb'M' (hb'e.symm ▸ hb_fc_M)
    rcases genBetterW_z_elim (e' := cand) (f' := b') (k := ck) rfl hck_lo hck_hi hbetW with
      ⟨j, hbc, hjle⟩
    have hval := b'.valid; rw [hbc] at hval
    have hbB : b ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hb_Mc, hb_notNc⟩, hb'e ▸ hval.2⟩
    have hFa : F a = some b := by
      dsimp only [F]; exact ite_eq_left_iff.mpr fun h ↦ absurd haDW h
    exact ⟨b, hbB, hFa, b', hb'M', hb'e, j, hbc, hjle.trans hck_le⟩
  -- Chain invariant `P k b`: `b` is matched in `M'` via a `z j` copy with `j ≤ k + 3`.
  let P : ℕ → E → Prop := fun k b ↦
    ∃ b' ∈ M', b'.edge = b ∧ ∃ j : Fin (s + 7), b'.copy = .z j ∧ j.1 ≤ k + 3
  apply card_le_of_alternating_chain F G hFinj hGinj hGmem P
  · -- Base case: `a ∈ A` outside `im G` ⇒ `a ∉ DU (left a)` ⇒ `Mc(u) + a ∈ I_u`.
    intro a haA hroot
    have ha_sdiff := (Finset.mem_filter.mp haA).1
    have ha_u : I.toSMTI.graph.left a ∈ I.toSMTI.critU := (Finset.mem_filter.mp haA).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_crit : a ∈ I.toSMTI.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    set u := I.toSMTI.graph.left a
    have ha_notDU : a ∉ DU u := by
      intro haDU
      let b := ψ u a
      have hb_sdiff := (hψ_prop u a haDU).1
      have hb_Mc : b ∈ Mc := (I.mem_incU_iff.mp (Finset.mem_sdiff.mp hb_sdiff).1).1
      have hbl : I.toSMTI.graph.left b = u := (I.mem_incU_iff.mp (Finset.mem_sdiff.mp hb_sdiff).1).2
      have hb_notNc : b ∉ Nc := fun h ↦
        (Finset.mem_sdiff.mp hb_sdiff).2 (I.mem_incU_iff.mpr ⟨h, hbl⟩)
      have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_Mc, hb_notNc⟩, hbl ▸ ha_u⟩
      have hGb : G b = some a := by
        have hex : ∃ e ∈ DU (I.toSMTI.graph.left b), ψ (I.toSMTI.graph.left b) e = b :=
          ⟨a, hbl.symm ▸ haDU, hbl.symm ▸ rfl⟩
        dsimp only [G]
        simp only [hex, ↓reduceDIte]
        exact congrArg some (hψ_inj (I.toSMTI.graph.left b) hex.choose hex.choose_spec.1 a
          (hbl.symm ▸ haDU) (hex.choose_spec.2.trans (hbl.symm ▸ rfl)))
      exact hroot b hbB hGb
    have ha_indMc : (I.matU u).Indep (insert a (I.incU Mc u : Set E)) := by
      by_contra hdep
      exact ha_notDU (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨I.mem_incU_iff.mpr ⟨ha_Nc, rfl⟩,
          fun h ↦ ha_notMc (I.mem_incU_iff.mp h).1⟩, hdep⟩)
    let ck : Fin (s + 7) := ⟨3, by omega⟩
    let cand : ExtEdgeGen I.toSMTI s t := ⟨a, .z ck, ⟨ha_crit, ha_u⟩⟩
    have hcov : cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∪
        (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := by
      rw [hker'.2.2.2]; simp
    rcases hcov with hdomU | hdomW
    · exfalso
      obtain ⟨hdepU, hfcU⟩ := (mem_extMatU_domSet_iff_of_notMem hM'U ha_notM).mp hdomU
      have hMu_full : (I.matU u).Indep (I.incU M u : Set E) := by
        rw [I.coe_incU]; exact matroidU_indep_iff.mp hMU u
      have ha_notMu : a ∉ (I.incU M u : Set E) := fun h ↦ ha_notM (I.mem_incU_iff.mp h).1
      have ha_clMu : a ∈ (I.matU u).closure (I.incU M u : Set E) := by
        by_contra hnot
        exact hdepU ((hMu_full.insert_indep_iff_of_notMem ha_notMu).mpr
          ⟨by rw [I.matU_ground u, BipartiteMultigraph.mem_incU_iff], hnot⟩)
      have hcircU : (I.matU u).IsCircuit ((I.matU u).fundCircuit a (I.incU M u : Set E)) :=
        hMu_full.fundCircuit_isCircuit ha_clMu ha_notMu
      have hex_nonCrit : ∃ h ∈ (I.matU u).fundCircuit a (I.incU M u : Set E),
          h ≠ a ∧ h ∉ I.toSMTI.critEdge := by
        by_contra hall
        push Not at hall
        refine hcircU.not_indep (ha_indMc.subset fun x hxC ↦ ?_)
        by_cases hxa : x = a
        · exact Set.mem_insert_iff.mpr (Or.inl hxa)
        · have hxMu : x ∈ I.incU M u := (Set.mem_insert_iff.mp
            ((I.matU u).fundCircuit_subset_insert a (I.incU M u : Set E) hxC)).resolve_left hxa
          rcases I.mem_incU_iff.mp hxMu with ⟨hxM, hxu⟩
          exact Set.mem_insert_of_mem a
            (I.mem_incU_iff.mpr ⟨Finset.mem_filter.mpr ⟨hxM, hall x hxC hxa⟩, hxu⟩)
      obtain ⟨h, hhC, hha, hhNotCrit⟩ := hex_nonCrit
      have hhMu : h ∈ I.incU M u := (Set.mem_insert_iff.mp
        ((I.matU u).fundCircuit_subset_insert a (I.incU M u : Set E) hhC)).resolve_left hha
      rcases mem_projEdges_iff.mp (I.mem_incU_iff.mp hhMu).1 with ⟨h', hh'M', rfl⟩
      have hbetU := hfcU h' hh'M' hhC
      have hh'_notEff : ¬ I.toSMTI.IsEffCritEdge h'.edge := by
        rw [MaxCGSMTIInstance.isEffCritEdge_iff]; exact fun hc ↦ hhNotCrit hc.1
      have hbet' := genBetterU_z_of_nonCrit cand h' (j := ck) rfl (by simp [ck])
        (by dsimp [ck]; omega) (GenCopy.not_effCrit_copy_cases h'.valid hh'_notEff)
      exact genBetterU_asymm hbetU hbet'
    · exact hW_step a 0 ck haA (by simp [ck]) (by dsimp [ck]; omega) (by dsimp [ck]; omega) hdomW
  · -- Inductive step: `b ∈ B` matched as `z j` (`j ≤ k + 3`), `G b = some a`, use `z (k + 4)(a)`.
    intro k hk b _ a haA hPb hG
    have hk_lt_s : k < s := lt_of_lt_of_le hk hB_le_s
    rcases hPb with ⟨b', hb'M', hb'e, j, hbc, hjle⟩
    have ha_sdiff := (Finset.mem_filter.mp haA).1
    have ha_u : I.toSMTI.graph.left a ∈ I.toSMTI.critU := (Finset.mem_filter.mp haA).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_crit : a ∈ I.toSMTI.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    -- Extract `b ∈ fundCircuit a M(u)` from `G b = some a`.
    have hb_fc_M : b ∈ (I.matU (I.toSMTI.graph.left a)).fundCircuit a
        (I.incU M (I.toSMTI.graph.left a) : Set E) := by
      dsimp only [G] at hG
      split_ifs at hG with hc
      have ha_eq : hc.choose = a := Option.some.inj hG
      have haDU : a ∈ DU (I.toSMTI.graph.left b) := ha_eq ▸ hc.choose_spec.1
      have hψa : ψ (I.toSMTI.graph.left b) a = b := ha_eq ▸ hc.choose_spec.2
      have hbl : I.toSMTI.graph.left a = I.toSMTI.graph.left b :=
        (I.mem_incU_iff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp haDU).1).1).2
      have hfc_Mc : b ∈ (I.matU (I.toSMTI.graph.left b)).fundCircuit a
          (I.incU Mc (I.toSMTI.graph.left b) : Set E) := by
        have htmp := (hψ_prop (I.toSMTI.graph.left b) a haDU).2
        rw [hψa] at htmp
        exact htmp
      rw [hbl]
      have hMu_full : (I.matU (I.toSMTI.graph.left b)).Indep
          (I.incU M (I.toSMTI.graph.left b) : Set E) := by
        rw [I.coe_incU]; exact matroidU_indep_iff.mp hMU _
      have ha_depMc : ¬ (I.matU (I.toSMTI.graph.left b)).Indep
          (insert a (I.incU Mc (I.toSMTI.graph.left b) : Set E)) :=
        (Finset.mem_filter.mp haDU).2
      have ha_notMc_u : a ∉ (I.incU Mc (I.toSMTI.graph.left b) : Set E) :=
        fun h ↦ ha_notMc (I.mem_incU_iff.mp h).1
      have ha_clMc : a ∈ (I.matU (I.toSMTI.graph.left b)).closure
          (I.incU Mc (I.toSMTI.graph.left b) : Set E) := by
        by_contra hnot
        exact ha_depMc (((hMu_ind _).insert_indep_iff_of_notMem ha_notMc_u).mpr
          ⟨by rw [I.matU_ground, BipartiteMultigraph.mem_incU_iff]; exact hbl, hnot⟩)
      have hcircMc : (I.matU (I.toSMTI.graph.left b)).IsCircuit
          ((I.matU (I.toSMTI.graph.left b)).fundCircuit a
            (I.incU Mc (I.toSMTI.graph.left b) : Set E)) :=
        (hMu_ind _).fundCircuit_isCircuit ha_clMc ha_notMc_u
      have hsub : (I.matU (I.toSMTI.graph.left b)).fundCircuit a
            (I.incU Mc (I.toSMTI.graph.left b) : Set E) ⊆
          insert a (I.incU M (I.toSMTI.graph.left b) : Set E) :=
        ((I.matU _).fundCircuit_subset_insert _ _).trans
          (Set.insert_subset_insert fun x hx ↦
            I.mem_incU_iff.mpr ⟨(Finset.mem_filter.mp (I.mem_incU_iff.mp hx).1).1,
              (I.mem_incU_iff.mp hx).2⟩)
      rwa [← hcircMc.eq_fundCircuit_of_subset hMu_full hsub]
    let ck : Fin (s + 7) := ⟨k + 4, by omega⟩
    have hck : ck.1 = k + 4 := rfl
    let cand : ExtEdgeGen I.toSMTI s t := ⟨a, .z ck, ⟨ha_crit, ha_u⟩⟩
    have hcov : cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∪
        (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := by
      rw [hker'.2.2.2]; simp
    rcases hcov with hdomU | hdomW
    · exfalso
      obtain ⟨_, hfcU⟩ := (mem_extMatU_domSet_iff_of_notMem hM'U ha_notM).mp hdomU
      have hbetU := hfcU b' hb'M' (hb'e.symm ▸ hb_fc_M)
      have hbet' := genBetterU_z_of_lt cand b' (j := j) (k := ck)
        rfl hbc (by omega) (by omega) (by omega)
      exact genBetterU_asymm hbetU hbet'
    · exact hW_step a (k + 1) ck haA (by omega) (by omega) (by omega) hdomW

/-- **Claim 7 (`arXiv:2304.02558`, `main.tex:489-517`)**: The projected common independent set
`I.matKernelApproxSet` is critical. -/
theorem matKernelApproxSet_isCritical [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    I.IsCriticalCommonIndep I.matKernelApproxSet := by
  classical
  rw [isCriticalCommonIndep_iff]
  refine ⟨I.matKernelApproxSet_isCommonIndep, fun N hN ↦ ?_⟩
  rw [I.critCount_eq_card_critU_add_critW N,
    I.critCount_eq_card_critU_add_critW I.matKernelApproxSet]
  have hU : (by classical exact ((N.filter (· ∈ I.toSMTI.critEdge)).filter
        (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card) ≤
      (by classical exact ((I.matKernelApproxSet.filter (· ∈ I.toSMTI.critEdge)).filter
        (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card) := by
    rw [I.matKernelApproxSet_eq_projEdges]
    exact critPlacesU_le_of_matroidKernel I I.sumRankCritU I.sumRankCritW le_rfl
      I.matKernelPreimage_isMatroidKernel hN
  have hW : (by classical exact ((N.filter (· ∈ I.toSMTI.critEdge)).filter
        (fun e ↦ I.toSMTI.graph.right e ∈ I.toSMTI.critW)).card) ≤
      (by classical exact ((I.matKernelApproxSet.filter (· ∈ I.toSMTI.critEdge)).filter
        (fun e ↦ I.toSMTI.graph.right e ∈ I.toSMTI.critW)).card) := by
    have hkers := isMatroidKernel_image_swap I.matKernelPreimage_isMatroidKernel
    have hNs : I.swap.IsCommonIndep N := swap_isCommonIndep_iff.mpr hN
    have h1 := critPlacesU_le_of_matroidKernel I.swap I.sumRankCritW I.sumRankCritU
      (le_of_eq I.sumRankCritU_swap) hkers hNs
    have himg : projEdges (I.matKernelPreimage.image ExtEdgeGen.swap) = I.matKernelApproxSet := by
      rw [I.matKernelApproxSet_eq_projEdges]; exact projEdges_image_swap I.matKernelPreimage
    simpa only [himg, MaxCGSMTIInstance.swap_critEdge, MaxCGSMTIInstance.swap_left,
      MaxCGSMTIInstance.swap_critU] using h1
  exact Nat.add_le_add hU hW

/-! ### 2. Claim 8: Matroid $c\gamma$-Stability (`main.tex:519-538`) -/

/-- **Claim 8 (`arXiv:2304.02558`, `main.tex:519-538`)**: The projected common independent set
`I.matKernelApproxSet` is $c\gamma$-stable. -/
theorem matKernelApproxSet_isCGStable [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    I.IsMatCGStable I.matKernelApproxSet := by
  classical
  have hcrit := I.matKernelApproxSet_isCritical
  have hcrit' := isCriticalCommonIndep_iff.mp hcrit
  have hM := hcrit'.1
  obtain ⟨hMU_ci, hMW_ci⟩ := isCommonIndep_iff.mp hM
  have hker := I.matKernelPreimage_isMatroidKernel
  have hker' := Matroid.isMatroidKernel_iff.mp hker
  have hM'U := hker'.2.1
  have hM'W := hker'.2.2.1
  set s := I.sumRankCritU
  set t := I.sumRankCritW
  set M' := I.matKernelPreimage
  set M := I.matKernelApproxSet
  have hM_proj : M = projEdges M' := I.matKernelApproxSet_eq_projEdges
  rw [isMatCGStable_iff]
  refine ⟨hcrit, fun e hb ↦ ?_⟩
  rcases I.matCGBlocks_iff.mp hb with ⟨heNotM, f, g, hf, hg, hswapCrit, hswapU, hswapW, hineq⟩
  have hswapCrit' := isCriticalCommonIndep_iff.mp hswapCrit
  have hswap_eq : I.toSMTI.critCount (matSwap M e f g) = I.toSMTI.critCount M :=
    le_antisymm (hcrit'.2 _ hswapCrit'.1) (hswapCrit'.2 M hM)
  have hdom : ∀ cand : ExtEdgeGen I.toSMTI s t, cand.edge = e →
      cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∨
        cand ∈ (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := fun cand _ ↦ by
    have : cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∪
        (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := by
      rw [hker'.2.2.2]; simp
    exact this
  have hpref_imp :
      I.toSMTI.prefU e > optValU I.toSMTI (I.toSMTI.graph.left e) f ∧
      I.toSMTI.prefW e > optValW I.toSMTI (I.toSMTI.graph.right e) g := by
    have hgu := I.toSMTI.gammaU_pos e
    have hgw := I.toSMTI.gammaW_pos e
    have hdu := I.toSMTI.deltaU_pos e
    have hdw := I.toSMTI.deltaW_pos e
    rcases hineq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hdepU : ¬ (I.matU (I.toSMTI.graph.left e)).Indep
      (insert e (I.incU M (I.toSMTI.graph.left e) : Set E))
  · by_cases hdepW : ¬ (I.matW (I.toSMTI.graph.right e)).Indep
        (insert e (I.incW M (I.toSMTI.graph.right e) : Set E))
    · -- Both `M(u) + e ∉ I_u` and `M(w) + e ∉ I_w`, so `f = some f₀` and `g = some g₀`.
      cases f with
      | none =>
        rw [optErase_none] at hswapU
        have h1 := matroidU_indep_iff.mp hswapU (I.toSMTI.graph.left e)
        have heq : insert e (I.incU M (I.toSMTI.graph.left e) : Set E) =
            insert e (M : Set E) ∩ I.toSMTI.graph.incU (I.toSMTI.graph.left e) := by
          ext x
          simp only [Set.mem_insert_iff, Finset.mem_coe, mem_incU_iff, Set.mem_inter_iff,
            BipartiteMultigraph.mem_incU_iff]
          exact ⟨fun h ↦ h.elim (fun hxe ↦ ⟨Or.inl hxe, hxe ▸ rfl⟩)
            (fun ⟨hxM, hxu⟩ ↦ ⟨Or.inr hxM, hxu⟩),
            fun ⟨hx, hxu⟩ ↦ hx.imp_right fun hxM ↦ ⟨hxM, hxu⟩⟩
        exact hdepU (heq ▸ h1)
      | some f₀ =>
        cases g with
        | none =>
          rw [optErase_none] at hswapW
          have h1 := matroidW_indep_iff.mp hswapW (I.toSMTI.graph.right e)
          have heq : insert e (I.incW M (I.toSMTI.graph.right e) : Set E) =
              insert e (M : Set E) ∩ I.toSMTI.graph.incW (I.toSMTI.graph.right e) := by
            ext x
            simp only [Set.mem_insert_iff, Finset.mem_coe, mem_incW_iff, Set.mem_inter_iff,
              BipartiteMultigraph.mem_incW_iff]
            exact ⟨fun h ↦ h.elim (fun hxe ↦ ⟨Or.inl hxe, hxe ▸ rfl⟩)
              (fun ⟨hxM, hxw⟩ ↦ ⟨Or.inr hxM, hxw⟩),
              fun ⟨hx, hxw⟩ ↦ hx.imp_right fun hxM ↦ ⟨hxM, hxw⟩⟩
          exact hdepW (heq ▸ h1)
        | some g₀ =>
          rcases hf f₀ rfl with ⟨hfM, hfl⟩
          rcases hg g₀ rfl with ⟨hgM, hgr⟩
          rcases mem_projEdges_iff.mp (hM_proj ▸ hfM) with ⟨f', hf'M', hf'e⟩
          rcases mem_projEdges_iff.mp (hM_proj ▸ hgM) with ⟨g', hg'M', hg'e⟩
          have hf_fc : f₀ ∈ (I.matU (I.toSMTI.graph.left e)).fundCircuit e
              (I.incU M (I.toSMTI.graph.left e) : Set E) :=
            mem_fundCircuit_of_swap_indepU hMU_ci heNotM hfM hdepU hswapU
          have hg_fc : g₀ ∈ (I.matW (I.toSMTI.graph.right e)).fundCircuit e
              (I.incW M (I.toSMTI.graph.right e) : Set E) :=
            mem_fundCircuit_of_swap_indepW hMW_ci heNotM hgM hdepW hswapW
          have hcm := critCount_matSwap_eq I.toSMTI heNotM (some f₀) (some g₀)
            (fun x h ↦ (hf x h).1) (fun y h ↦ (hg y h).1)
          by_cases hfg : f₀ = g₀
          · subst hfg
            have hce : I.toSMTI.critWeight e = I.toSMTI.critWeight f₀ := by
              have := hcm.1 rfl; omega
            rcases exists_genCopy_blocking_parallel I.toSMTI s t f' hf'e hfl hgr hce hineq with
              ⟨cand, hce_eq, hbU, hbW⟩
            have hcand_not : cand.edge ∉ projEdges M' := by rw [hce_eq, ← hM_proj]; exact heNotM
            rcases hdom cand hce_eq with hdomU | hdomW
            · have hfcU := ((mem_extMatU_domSet_iff_of_notMem hM'U hcand_not).mp hdomU).2
              exact genBetterU_asymm hbU
                (hfcU f' hf'M' (by simpa [hce_eq, hf'e, ← hM_proj] using hf_fc))
            · have hfcW := ((mem_extMatW_domSet_iff_of_notMem hM'W hcand_not).mp hdomW).2
              exact genBetterW_asymm hbW
                (hfcW f' hf'M' (by simpa [hce_eq, hf'e, ← hM_proj] using hg_fc))
          · have hce : I.toSMTI.critWeight e = I.toSMTI.critWeight f₀ + I.toSMTI.critWeight g₀ := by
              have := hcm.2 hfg; omega
            rcases exists_genCopy_blocking_pair I.toSMTI s t f' g' hf'e hg'e hfl hgr hce hineq with
              ⟨cand, hce_eq, hbU, hbW⟩
            have hcand_not : cand.edge ∉ projEdges M' := by rw [hce_eq, ← hM_proj]; exact heNotM
            rcases hdom cand hce_eq with hdomU | hdomW
            · have hfcU := ((mem_extMatU_domSet_iff_of_notMem hM'U hcand_not).mp hdomU).2
              exact genBetterU_asymm hbU
                (hfcU f' hf'M' (by simpa [hce_eq, hf'e, ← hM_proj] using hf_fc))
            · have hfcW := ((mem_extMatW_domSet_iff_of_notMem hM'W hcand_not).mp hdomW).2
              exact genBetterW_asymm hbW
                (hfcW g' hg'M' (by simpa [hce_eq, hg'e, ← hM_proj] using hg_fc))
    · -- `M(u) + e ∉ I_u` and `M(w) + e ∈ I_w` ⇒ `bestExtEdgeU e` blocks `M'`.
      push Not at hdepW
      cases f with
      | none =>
        rw [optErase_none] at hswapU
        have h1 := matroidU_indep_iff.mp hswapU (I.toSMTI.graph.left e)
        have heq : insert e (I.incU M (I.toSMTI.graph.left e) : Set E) =
            insert e (M : Set E) ∩ I.toSMTI.graph.incU (I.toSMTI.graph.left e) := by
          ext x
          simp only [Set.mem_insert_iff, Finset.mem_coe, mem_incU_iff, Set.mem_inter_iff,
            BipartiteMultigraph.mem_incU_iff]
          exact ⟨fun h ↦ h.elim (fun hxe ↦ ⟨Or.inl hxe, hxe ▸ rfl⟩)
            (fun ⟨hxM, hxu⟩ ↦ ⟨Or.inr hxM, hxu⟩),
            fun ⟨hx, hxu⟩ ↦ hx.imp_right fun hxM ↦ ⟨hxM, hxu⟩⟩
        exact hdepU (heq ▸ h1)
      | some f₀ =>
        rcases hf f₀ rfl with ⟨hfM, hfl⟩
        rcases mem_projEdges_iff.mp (hM_proj ▸ hfM) with ⟨f', hf'M', hf'e⟩
        have hf_fc : f₀ ∈ (I.matU (I.toSMTI.graph.left e)).fundCircuit e
            (I.incU M (I.toSMTI.graph.left e) : Set E) :=
          mem_fundCircuit_of_swap_indepU hMU_ci heNotM hfM hdepU hswapU
        have hswap1_ci : I.IsCommonIndep (matSwap M e (some f₀) none) := by
          have heq1 : (matSwap M e (some f₀) none : Set E) =
              insert e (optErase M (some f₀) : Set E) := by
            ext x; simp [mem_matSwap_iff, optErase_some, ne_comm]
          rw [isCommonIndep_iff]
          refine ⟨heq1 ▸ hswapU, ?_⟩
          rw [matroidW_indep_iff]
          intro w
          by_cases hwr : w = I.toSMTI.graph.right e
          · subst hwr
            refine hdepW.subset fun x hx ↦ ?_
            rcases hx with ⟨hxins, hxw⟩
            rcases mem_matSwap_iff.mp hxins with rfl | ⟨hxM, _, _⟩
            · exact Set.mem_insert_iff.mpr (Or.inl rfl)
            · exact Set.mem_insert_of_mem e
                (I.mem_incW_iff.mpr ⟨hxM, BipartiteMultigraph.mem_incW_iff.mp hxw⟩)
          · refine (matroidW_indep_iff.mp hMW_ci w).subset fun x hx ↦ ?_
            rcases hx with ⟨hxins, hxw⟩
            rcases mem_matSwap_iff.mp hxins with rfl | ⟨hxM, _, _⟩
            · exact absurd (BipartiteMultigraph.mem_incW_iff.mp hxw).symm hwr
            · exact ⟨hxM, hxw⟩
        have hce_le : I.toSMTI.critWeight e ≤ I.toSMTI.critWeight f₀ := by
          have h1 := hcrit'.2 (matSwap M e (some f₀) none) hswap1_ci
          have hcm := critCount_matSwap_eq I.toSMTI heNotM (some f₀) none (fun x h ↦ (hf x h).1)
            (fun _ h ↦ nomatch h)
          omega
        have hce_ge : I.toSMTI.critWeight f₀ ≤ I.toSMTI.critWeight e := by
          have hcm := critCount_matSwap_eq I.toSMTI heNotM (some f₀) g (fun x h ↦ (hf x h).1)
            (fun y h ↦ (hg y h).1)
          cases g with
          | none => omega
          | some g₀ =>
            by_cases hfg : f₀ = g₀
            · have := hcm.1 hfg; omega
            · have := hcm.2 hfg; omega
        have hce : I.toSMTI.critWeight e = I.toSMTI.critWeight f₀ := le_antisymm hce_le hce_ge
        let cand := bestExtEdgeU I.toSMTI s t e
        have hcand_not : cand.edge ∉ projEdges M' := by
          rw [bestExtEdgeU_edge, ← hM_proj]; exact heNotM
        rcases hdom cand (bestExtEdgeU_edge I.toSMTI s t e) with hdomU | hdomW
        · have hfcU := ((mem_extMatU_domSet_iff_of_notMem hM'U hcand_not).mp hdomU).2
          have hbU := genBetterU_bestExtEdgeU_of_eq_crit I.toSMTI s t f' hf'e hfl hce hpref_imp.1
          exact genBetterU_asymm hbU (hfcU f' hf'M' (by simpa [cand, hf'e, ← hM_proj] using hf_fc))
        · have hdepW' := ((mem_extMatW_domSet_iff_of_notMem hM'W hcand_not).mp hdomW).1
          exact hdepW' (by simpa [cand, ← hM_proj] using hdepW)
  · push Not at hdepU
    by_cases hdepW : ¬ (I.matW (I.toSMTI.graph.right e)).Indep
        (insert e (I.incW M (I.toSMTI.graph.right e) : Set E))
    · -- `M(u) + e ∈ I_u` and `M(w) + e ∉ I_w` ⇒ `bestExtEdgeW e` blocks `M'`.
      cases g with
      | none =>
        rw [optErase_none] at hswapW
        have h1 := matroidW_indep_iff.mp hswapW (I.toSMTI.graph.right e)
        have heq : insert e (I.incW M (I.toSMTI.graph.right e) : Set E) =
            insert e (M : Set E) ∩ I.toSMTI.graph.incW (I.toSMTI.graph.right e) := by
          ext x
          simp only [Set.mem_insert_iff, Finset.mem_coe, mem_incW_iff, Set.mem_inter_iff,
            BipartiteMultigraph.mem_incW_iff]
          exact ⟨fun h ↦ h.elim (fun hxe ↦ ⟨Or.inl hxe, hxe ▸ rfl⟩)
            (fun ⟨hxM, hxw⟩ ↦ ⟨Or.inr hxM, hxw⟩),
            fun ⟨hx, hxw⟩ ↦ hx.imp_right fun hxM ↦ ⟨hxM, hxw⟩⟩
        exact hdepW (heq ▸ h1)
      | some g₀ =>
        rcases hg g₀ rfl with ⟨hgM, hgr⟩
        rcases mem_projEdges_iff.mp (hM_proj ▸ hgM) with ⟨g', hg'M', hg'e⟩
        have hg_fc : g₀ ∈ (I.matW (I.toSMTI.graph.right e)).fundCircuit e
            (I.incW M (I.toSMTI.graph.right e) : Set E) :=
          mem_fundCircuit_of_swap_indepW hMW_ci heNotM hgM hdepW hswapW
        have hswap1_ci : I.IsCommonIndep (matSwap M e none (some g₀)) := by
          have heq1 : (matSwap M e none (some g₀) : Set E) =
              insert e (optErase M (some g₀) : Set E) := by
            ext x; simp [mem_matSwap_iff, optErase_some, ne_comm]
          rw [isCommonIndep_iff]
          refine ⟨?_, heq1 ▸ hswapW⟩
          rw [matroidU_indep_iff]
          intro u
          by_cases hul : u = I.toSMTI.graph.left e
          · subst hul
            refine hdepU.subset fun x hx ↦ ?_
            rcases hx with ⟨hxins, hxu⟩
            rcases mem_matSwap_iff.mp hxins with rfl | ⟨hxM, _, _⟩
            · exact Set.mem_insert_iff.mpr (Or.inl rfl)
            · exact Set.mem_insert_of_mem e
                (I.mem_incU_iff.mpr ⟨hxM, BipartiteMultigraph.mem_incU_iff.mp hxu⟩)
          · refine (matroidU_indep_iff.mp hMU_ci u).subset fun x hx ↦ ?_
            rcases hx with ⟨hxins, hxu⟩
            rcases mem_matSwap_iff.mp hxins with rfl | ⟨hxM, _, _⟩
            · exact absurd (BipartiteMultigraph.mem_incU_iff.mp hxu).symm hul
            · exact ⟨hxM, hxu⟩
        have hce_le : I.toSMTI.critWeight e ≤ I.toSMTI.critWeight g₀ := by
          have h1 := hcrit'.2 (matSwap M e none (some g₀)) hswap1_ci
          have hcm := critCount_matSwap_eq I.toSMTI heNotM none (some g₀)
            (fun _ h ↦ nomatch h) (fun y h ↦ (hg y h).1)
          omega
        have hce_ge : I.toSMTI.critWeight g₀ ≤ I.toSMTI.critWeight e := by
          have hcm := critCount_matSwap_eq I.toSMTI heNotM f (some g₀) (fun x h ↦ (hf x h).1)
            (fun y h ↦ (hg y h).1)
          cases f with
          | none => omega
          | some f₀ =>
            by_cases hfg : f₀ = g₀
            · subst hfg; have := hcm.1 rfl; omega
            · have := hcm.2 hfg; omega
        have hce : I.toSMTI.critWeight e = I.toSMTI.critWeight g₀ := le_antisymm hce_le hce_ge
        let cand := bestExtEdgeW I.toSMTI s t e
        have hcand_not : cand.edge ∉ projEdges M' := by
          rw [bestExtEdgeW_edge, ← hM_proj]; exact heNotM
        rcases hdom cand (bestExtEdgeW_edge I.toSMTI s t e) with hdomU | hdomW
        · have hdepU' := ((mem_extMatU_domSet_iff_of_notMem hM'U hcand_not).mp hdomU).1
          exact hdepU' (by simpa [cand, ← hM_proj] using hdepU)
        · have hfcW := ((mem_extMatW_domSet_iff_of_notMem hM'W hcand_not).mp hdomW).2
          have hbW := genBetterW_bestExtEdgeW_of_eq_crit I.toSMTI s t g' hg'e hgr hce hpref_imp.2
          exact genBetterW_asymm hbW (hfcW g' hg'M' (by simpa [cand, hg'e, ← hM_proj] using hg_fc))
    · -- Both `M(u) + e ∈ I_u` and `M(w) + e ∈ I_w` ⇒ `⟨e, .a, trivial⟩` cannot be dominated.
      push Not at hdepW
      let cand : ExtEdgeGen I.toSMTI s t := ⟨e, .a, trivial⟩
      have hcand_not : cand.edge ∉ projEdges M' := hM_proj ▸ heNotM
      rcases hdom cand rfl with hdomU | hdomW
      · exact ((mem_extMatU_domSet_iff_of_notMem hM'U hcand_not).mp hdomU).1
          (by simpa [cand, ← hM_proj] using hdepU)
      · exact ((mem_extMatW_domSet_iff_of_notMem hM'W hcand_not).mp hdomW).1
          (by simpa [cand, ← hM_proj] using hdepW)

/-! ### 3. Claim 9 and Theorem 3: $\frac{3}{2}$-Approximation (`main.tex:482-484, 540-573`) -/

/-- One-sided vertex-by-vertex exchange extraction (powers Claim 9 without global truncation):
given `M'` a matroid kernel on `(extMatU, extMatW)`, common independent set `N`, `N_U ⊆ N \ M`
such that `M ∪ N_U` is a basis of `M ∪ N` in `matroidU`, and `N_W ⊆ N \ M` disjoint from `N_U`
such that `M ∪ N_W` is independent in `matroidW`, there is a subset `A_U ⊆ M \ N` of cardinality
`N_W.card` where each `e ∈ A_U` has a partner `f ∈ N_W` with `left f = left e`,
`genBetterU e' (bestExtEdgeU f)` for `e' ∈ M'` with `e'.edge = e`, and
`I.matroidU.Indep (insert e (optErase N (some f)))`. -/
private theorem exists_exchange_subset_U [Finite U] [Fintype E] [DecidableEq E]
    (I : MaxCGKernelInstance U W E) (s t : ℕ)
    {M' : Finset (ExtEdgeGen I.toSMTI s t)}
    (hker : Matroid.IsMatroidKernel (I.extMatU s t) (I.extMatW s t)
      (genBetterU I.toSMTI s t) (genBetterW I.toSMTI s t) (M' : Set _))
    {N N_U N_W : Finset E}
    (hN : I.IsCommonIndep N)
    (hNU_sub : N_U ⊆ N \ projEdges M')
    (hNW_sub : N_W ⊆ N \ projEdges M')
    (hdisj_UW : Disjoint N_U N_W)
    (hbasisU : I.matroidU.IsBasis
      ((projEdges M' ∪ N_U : Finset E) : Set E)
      ((projEdges M' ∪ N : Finset E) : Set E))
    (hMW_NW : I.matroidW.Indep
      ((projEdges M' ∪ N_W : Finset E) : Set E)) :
    ∃ A_U ⊆ projEdges M' \ N,
      A_U.card = N_W.card ∧
      ∀ e ∈ A_U, ∃ f ∈ N_W, I.toSMTI.graph.left f = I.toSMTI.graph.left e ∧
        (∀ e' ∈ M', e'.edge = e → genBetterU I.toSMTI s t e' (bestExtEdgeU I.toSMTI s t f)) ∧
        I.matroidU.Indep (insert e (optErase N (some f) : Set E)) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  set M : Finset E := projEdges M'
  obtain ⟨hNU_ci, _⟩ := isCommonIndep_iff.mp hN
  have hker' := Matroid.isMatroidKernel_iff.mp hker
  have hM'U := hker'.2.1
  have hM'W := hker'.2.2.1
  obtain ⟨hMU, hinj⟩ := extMatU_indep_iff.mp hM'U
  have hMU' : I.matroidU.Indep (M : Set E) := by
    dsimp only [M]; rw [coe_projEdges]; exact hMU
  -- Per-vertex exchange injection `ι_u : NWu → Mu \ Nu`.
  have hvertex : ∀ u : U,
      ∃ img : Finset E, img ⊆ I.incU M u \ I.incU N u ∧ img.card = (I.incU N_W u).card ∧
        ∀ e ∈ img, ∃ f ∈ I.incU N_W u,
          (∀ e' ∈ M', e'.edge = e → genBetterU I.toSMTI s t e' (bestExtEdgeU I.toSMTI s t f)) ∧
          (I.matU u).Indep (insert e ((I.incU N u \ {f} : Finset E) : Set E)) := by
    intro u
    set Mu := I.incU M u
    set Nu := I.incU N u
    set NUu := I.incU N_U u
    set NWu := I.incU N_W u
    let Au : Finset E := Mu \ Nu
    let Cu : Finset E := (Mu ∩ Nu) ∪ NUu
    let Du : Finset E := Nu \ Cu
    let Qu : Matroid E := ((I.matU u).restrict ((Mu ∪ Nu : Finset E) : Set E)).contract (Cu : Set E)
    have hbasis_u : (I.matU u).IsBasis ((Mu ∪ NUu : Finset E) : Set E)
        ((Mu ∪ Nu : Finset E) : Set E) := by
      have hb := (matroidU_isBasis_iff.mp hbasisU).1 u
      have h1 : (((M ∪ N_U : Finset E) : Set E) ∩ I.toSMTI.graph.incU u) =
          ((Mu ∪ NUu : Finset E) : Set E) := by
        ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union,
          BipartiteMultigraph.mem_incU_iff, Mu, NUu, mem_incU_iff]; tauto
      have h2 : (((M ∪ N : Finset E) : Set E) ∩ I.toSMTI.graph.incU u) =
          ((Mu ∪ Nu : Finset E) : Set E) := by
        ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union,
          BipartiteMultigraph.mem_incU_iff, Mu, Nu, mem_incU_iff]; tauto
      rwa [h1, h2] at hb
    have hNu_ind : (I.matU u).Indep (Nu : Set E) := by
      rw [I.coe_incU]; exact matroidU_indep_iff.mp hNU_ci u
    have hMuNu_E : ((Mu ∪ Nu : Finset E) : Set E) ⊆ (I.matU u).E := by
      rw [I.matU_ground u]
      intro x hx
      rcases Finset.mem_union.mp hx with hxM | hxN
      · exact BipartiteMultigraph.mem_incU_iff.mpr (I.mem_incU_iff.mp hxM).2
      · exact BipartiteMultigraph.mem_incU_iff.mpr (I.mem_incU_iff.mp hxN).2
    have hCu_sub_Nu : Cu ⊆ Nu := Finset.union_subset Finset.inter_subset_right
      (fun x hx ↦ I.mem_incU_iff.mpr
        ⟨(Finset.mem_sdiff.mp (hNU_sub (I.mem_incU_iff.mp hx).1)).1, (I.mem_incU_iff.mp hx).2⟩)
    have hCu_ind : ((I.matU u).restrict ((Mu ∪ Nu : Finset E) : Set E)).Indep (Cu : Set E) := by
      rw [Matroid.restrict_indep_iff]
      exact ⟨hNu_ind.subset (Finset.coe_subset.mpr hCu_sub_Nu),
        Finset.coe_subset.mpr (hCu_sub_Nu.trans Finset.subset_union_right)⟩
    have hAu_union_Cu : Au ∪ Cu = Mu ∪ NUu := by
      ext x; simp only [Au, Cu, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj_AuCu : Disjoint Au Cu := Finset.disjoint_left.mpr fun x hxA hxC ↦
      (Finset.mem_sdiff.mp hxA).2 (hCu_sub_Nu hxC)
    have hAu_base : Qu.IsBase (Au : Set E) := by
      rw [hCu_ind.contract_isBase_iff]
      refine ⟨?_, Finset.disjoint_coe.mpr hdisj_AuCu⟩
      rw [← Finset.coe_union, hAu_union_Cu]
      exact hbasis_u.isBase_restrict
    have hDu_union_Cu : Du ∪ Cu = Nu := Finset.sdiff_union_of_subset hCu_sub_Nu
    have hDu_ind : Qu.Indep (Du : Set E) := by
      rw [hCu_ind.contract_indep_iff]
      refine ⟨Finset.disjoint_coe.mpr Finset.sdiff_disjoint, ?_⟩
      rw [← Finset.coe_union, hDu_union_Cu, Matroid.restrict_indep_iff]
      exact ⟨hNu_ind, Finset.coe_subset.mpr Finset.subset_union_right⟩
    have hdisj_AuDu : Disjoint Au Du := Finset.disjoint_left.mpr fun x hxA hxD ↦
      (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxD).1
    have hNWu_sub_Du : NWu ⊆ Du := fun f hf ↦ by
      rcases I.mem_incU_iff.mp hf with ⟨hfNW, hfu⟩
      rcases Finset.mem_sdiff.mp (hNW_sub hfNW) with ⟨hfN, hfNotM⟩
      refine Finset.mem_sdiff.mpr ⟨I.mem_incU_iff.mpr ⟨hfN, hfu⟩, fun hC ↦ ?_⟩
      rcases Finset.mem_union.mp hC with hMN | hNU
      · exact hfNotM (I.mem_incU_iff.mp (Finset.mem_inter.mp hMN).1).1
      · exact Finset.disjoint_right.mp hdisj_UW hfNW (I.mem_incU_iff.mp hNU).1
    -- Define representative extended edge for `x ∈ Au ∪ NWu` and strict total order `ltQu` on `E`.
    let rep : E → ExtEdgeGen I.toSMTI s t := fun x ↦
      if h : ∃ e' ∈ M', e'.edge = x then h.choose else bestExtEdgeU I.toSMTI s t x
    have hrep_M' : ∀ {e' : ExtEdgeGen I.toSMTI s t}, e' ∈ M' → rep e'.edge = e' := by
      intro e' he'M'
      have hex : ∃ x ∈ M', x.edge = e'.edge := ⟨e', he'M', rfl⟩
      dsimp only [rep]
      simp only [hex, ↓reduceDIte]
      exact hinj hex.choose_spec.1 he'M' hex.choose_spec.2
    have hrep_notM : ∀ {f : E}, f ∉ M → rep f = bestExtEdgeU I.toSMTI s t f := by
      intro f hfNotM
      have hnot : ¬ ∃ x ∈ M', x.edge = f := fun ⟨x, hxM', hxe⟩ ↦
        hfNotM (mem_projEdges_iff.mpr ⟨x, hxM', hxe⟩)
      dsimp only [rep]
      simp only [hnot, ↓reduceDIte]
    have hrep_edge : ∀ x : E, (rep x).edge = x := fun x ↦ by
      dsimp only [rep]
      split_ifs with h
      · exact h.choose_spec.2
      · exact bestExtEdgeU_edge I.toSMTI s t x
    let ltQu : E → E → Prop := fun x y ↦
      (x ∈ Au ∪ NWu ∧ y ∉ Au ∪ NWu) ∨
      (x ∈ Au ∪ NWu ∧ y ∈ Au ∪ NWu ∧ genBetterU I.toSMTI s t (rep x) (rep y)) ∨
      (x ∉ Au ∪ NWu ∧ y ∉ Au ∪ NWu ∧ Fintype.equivFin E x < Fintype.equivFin E y)
    have hsto : IsStrictTotalOrder E ltQu :=
      { irrefl := fun x h ↦ by
          rcases h with ⟨h1, h2⟩ | ⟨_, _, hbu⟩ | ⟨_, _, hlt⟩
          · exact h2 h1
          · exact genBetterU_irrefl I.toSMTI s t _ hbu
          · exact lt_irrefl _ hlt
        trans := fun x y z hxy hyz ↦ by
          rcases hxy with ⟨hx, hny⟩ | ⟨hx, hy, h1⟩ | ⟨hnx, hny, h1⟩ <;>
            rcases hyz with ⟨hy', hnz⟩ | ⟨hy', hz, h2⟩ | ⟨hny', hnz, h2⟩
          · exact absurd hy' hny
          · exact absurd hy' hny
          · exact Or.inl ⟨hx, hnz⟩
          · exact Or.inl ⟨hx, hnz⟩
          · exact Or.inr (Or.inl ⟨hx, hz, genBetterU_trans h1 h2⟩)
          · exact absurd hy hny'
          · exact absurd hy' hny
          · exact absurd hy' hny
          · exact Or.inr (Or.inr ⟨hnx, hnz, h1.trans h2⟩)
        trichotomous := fun x y hxy hyx ↦ by
          by_contra hne
          by_cases hx : x ∈ Au ∪ NWu <;> by_cases hy : y ∈ Au ∪ NWu
          · have hne_rep : rep x ≠ rep y := fun h ↦
              hne (by rw [← hrep_edge x, ← hrep_edge y, h])
            rcases genBetterU_total hne_rep with h | h
            · exact hxy (Or.inr (Or.inl ⟨hx, hy, h⟩))
            · exact hyx (Or.inr (Or.inl ⟨hy, hx, h⟩))
          · exact hxy (Or.inl ⟨hx, hy⟩)
          · exact hyx (Or.inl ⟨hy, hx⟩)
          · have hne_fin : Fintype.equivFin E x ≠ Fintype.equivFin E y :=
              fun h ↦ hne ((Fintype.equivFin E).injective h)
            rcases lt_or_gt_of_ne hne_fin with h | h
            · exact hxy (Or.inr (Or.inr ⟨hx, hy, h⟩))
            · exact hyx (Or.inr (Or.inr ⟨hy, hx, h⟩)) }
    -- Prove `IsOptimalBase Qu ltQu (Au : Set E)`.
    have hAu_opt : IsOptimalBase Qu ltQu (Au : Set E) := by
      rw [isOptimalBase_iff]
      refine ⟨hAu_base, fun f hfE ↦ Matroid.mem_domSet_iff.mpr ⟨hfE, ?_⟩⟩
      by_cases hfA : f ∈ Au
      · exact Or.inl hfA
      · right
        rw [Matroid.contract_ground, Matroid.restrict_ground_eq] at hfE
        have hf_notCu : f ∉ (Cu : Set E) := hfE.2
        by_cases hfNW : f ∈ NWu
        · have hfNotM : f ∉ M := (Finset.mem_sdiff.mp (hNW_sub (I.mem_incU_iff.mp hfNW).1)).2
          let cand := bestExtEdgeU I.toSMTI s t f
          have hcov : cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∪
              (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := by
            rw [hker'.2.2.2]; simp
          have hdomU : cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) := by
            refine hcov.resolve_right fun hdomW ↦ ?_
            have hdepW := ((mem_extMatW_domSet_iff_of_notMem hM'W
              (by simpa [cand] using hfNotM)).mp hdomW).1
            have hindW : (I.matW (I.toSMTI.graph.right f)).Indep
                (insert f (I.incW M (I.toSMTI.graph.right f) : Set E)) := by
              refine (matroidW_indep_iff.mp hMW_NW (I.toSMTI.graph.right f)).subset ?_
              rintro x (rfl | hxM)
              · exact ⟨Finset.mem_union_right _ (I.mem_incU_iff.mp hfNW).1,
                  BipartiteMultigraph.mem_incW_iff.mpr rfl⟩
              · rcases I.mem_incW_iff.mp hxM with ⟨hxM', hxw⟩
                exact ⟨Finset.mem_union_left _ hxM', BipartiteMultigraph.mem_incW_iff.mpr hxw⟩
            exact hdepW (by simpa [cand] using hindW)
          obtain ⟨hdepU, hfcU⟩ := (mem_extMatU_domSet_iff_of_notMem hM'U
            (by simpa [cand] using hfNotM)).mp hdomU
          have hfu : I.toSMTI.graph.left f = u := (I.mem_incU_iff.mp hfNW).2
          have hMu_ind : (I.matU u).Indep (Mu : Set E) := by
            rw [I.coe_incU]; exact matroidU_indep_iff.mp hMU' u
          have hf_notMu : f ∉ (Mu : Set E) := fun h ↦ hfNotM (I.mem_incU_iff.mp h).1
          have hf_clMu : f ∈ (I.matU u).closure (Mu : Set E) := by
            by_contra hnot
            have hdepU' : ¬ (I.matU u).Indep (insert f (Mu : Set E)) := by
              simpa [cand, hfu, Mu] using hdepU
            exact hdepU' ((hMu_ind.insert_indep_iff_of_notMem hf_notMu).mpr
              ⟨by rw [I.matU_ground u, BipartiteMultigraph.mem_incU_iff]; exact hfu, hnot⟩)
          have hcircU : (I.matU u).IsCircuit ((I.matU u).fundCircuit f (Mu : Set E)) :=
            hMu_ind.fundCircuit_isCircuit hf_clMu hf_notMu
          have hf_clC : f ∈ (I.matU u).closure ((I.matU u).fundCircuit f (Mu : Set E) \ {f}) :=
            hcircU.mem_closure_sdiff_singleton_of_mem ((I.matU u).mem_fundCircuit f (Mu : Set E))
          have hcl_sub : f ∈ (I.matU u).closure
              ({e ∈ (Au : Set E) | ltQu e f} ∪ (Cu : Set E)) := by
            refine (I.matU u).closure_mono ?_ hf_clC
            rintro e ⟨heC, hef⟩
            have heMu : e ∈ Mu := (Set.mem_insert_iff.mp
              ((I.matU u).fundCircuit_subset_insert f (Mu : Set E) heC)).resolve_left hef
            by_cases heNu : e ∈ Nu
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heMu, heNu⟩))
            · left
              have heAu : e ∈ Au := Finset.mem_sdiff.mpr ⟨heMu, heNu⟩
              refine ⟨heAu, Or.inr (Or.inl ⟨Finset.mem_union_left _ heAu,
                Finset.mem_union_right _ hfNW, ?_⟩)⟩
              rcases mem_projEdges_iff.mp (I.mem_incU_iff.mp heMu).1 with ⟨e', he'M', rfl⟩
              rw [hrep_M' he'M', hrep_notM hfNotM]
              exact hfcU e' he'M' (by simpa [cand, hfu, Mu] using heC)
          have hsub_MuNu : ({e ∈ (Au : Set E) | ltQu e f} ∪ (Cu : Set E)) ⊆
              ((Mu ∪ Nu : Finset E) : Set E) :=
            Set.union_subset (fun e he ↦ Finset.mem_union_left _ (Finset.mem_sdiff.mp he.1).1)
              (Finset.coe_subset.mpr (hCu_sub_Nu.trans Finset.subset_union_right))
          rw [Matroid.contract_closure_eq, Matroid.restrict_closure_eq _ hsub_MuNu hMuNu_E]
          exact ⟨⟨hcl_sub, hfE.1⟩, hf_notCu⟩
        · have hall_lt : {e ∈ (Au : Set E) | ltQu e f} = (Au : Set E) := by
            ext e; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
            intro heA
            have hf_not : f ∉ Au ∪ NWu := fun h ↦ (Finset.mem_union.mp h).elim hfA hfNW
            exact Or.inl ⟨Finset.mem_union_left _ heA, hf_not⟩
          rw [hall_lt, hAu_base.closure_eq, Matroid.contract_ground, Matroid.restrict_ground_eq]
          exact hfE
    -- Apply `exists_optimalBase_exchange_injection` on `Qu` with optimal base `Au` and indep `Du`.
    obtain ⟨ι, hι_inj, hι_prop⟩ :=
      @exists_optimalBase_exchange_injection E Qu ltQu hsto Au Du hAu_opt hDu_ind hdisj_AuDu
    let ιW : {f // f ∈ NWu} → E := fun f ↦ (ι ⟨f.1, hNWu_sub_Du f.2⟩).1
    have hιW_inj : Function.Injective ιW := fun f₁ f₂ heq ↦ by
      have h1 := hι_inj (Subtype.ext heq)
      exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ Du))) h1)
    let img : Finset E := Finset.univ.image ιW
    refine ⟨img, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
      exact (ι ⟨f.1, hNWu_sub_Du f.2⟩).2
    · rw [Finset.card_image_of_injective _ hιW_inj, Finset.card_univ, Fintype.card_coe]
    · intro e he
      rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
      refine ⟨f.1, f.2, ?_, ?_⟩
      · intro e' he'M' he'e
        have hlt := (hι_prop ⟨f.1, hNWu_sub_Du f.2⟩).1
        have heAu : ιW f ∈ Au := (ι ⟨f.1, hNWu_sub_Du f.2⟩).2
        have hfNotM : f.1 ∉ M := (Finset.mem_sdiff.mp (hNW_sub (I.mem_incU_iff.mp f.2).1)).2
        have hbu : genBetterU I.toSMTI s t (rep (ιW f)) (rep f.1) := by
          rcases hlt with ⟨_, hnf⟩ | ⟨_, _, hbu⟩ | ⟨hne, _, _⟩
          · exact absurd (Finset.mem_union_right _ f.2) hnf
          · exact hbu
          · exact absurd (Finset.mem_union_left _ heAu) hne
        rw [← he'e, hrep_M' he'M', hrep_notM hfNotM] at hbu
        exact hbu
      · have hindQ := (hι_prop ⟨f.1, hNWu_sub_Du f.2⟩).2
        have hindU := (Matroid.restrict_indep_iff.mp (hCu_ind.contract_indep_iff.mp hindQ).2).1
        have heq_set : (insert (ιW f) ((Du : Set E) \ {f.1})) ∪ (Cu : Set E) =
            insert (ιW f) ((Nu \ {f.1} : Finset E) : Set E) := by
          have hf_notCu : f.1 ∉ (Cu : Set E) := (Finset.mem_sdiff.mp (hNWu_sub_Du f.2)).2
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe,
            Set.mem_singleton_iff, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ((rfl | ⟨hxD, hxf⟩) | hxC)
            · exact Or.inl rfl
            · exact Or.inr ⟨(Finset.mem_sdiff.mp hxD).1, hxf⟩
            · exact Or.inr ⟨hCu_sub_Nu hxC, fun h ↦ hf_notCu (h ▸ hxC)⟩
          · rintro (rfl | ⟨hxN, hxf⟩)
            · exact Or.inl (Or.inl rfl)
            · by_cases hxC : x ∈ Cu
              · exact Or.inr hxC
              · exact Or.inl (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hxN, hxC⟩, hxf⟩)
        rwa [heq_set] at hindU
  choose img himg_sub himg_card himg_prop using hvertex
  let A_U : Finset E := Finset.univ.biUnion img
  refine ⟨A_U, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨u, _, he_img⟩
    rcases Finset.mem_sdiff.mp (himg_sub u he_img) with ⟨heM, heNotN⟩
    exact Finset.mem_sdiff.mpr ⟨(I.mem_incU_iff.mp heM).1,
      fun hN' ↦ heNotN (I.mem_incU_iff.mpr ⟨hN', (I.mem_incU_iff.mp heM).2⟩)⟩
  · rw [Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦
      hne ((I.mem_incU_iff.mp (Finset.mem_sdiff.mp (himg_sub u₁ h₁)).1).2.symm.trans
        (I.mem_incU_iff.mp (Finset.mem_sdiff.mp (himg_sub u₂ h₂)).1).2)]
    simp_rw [himg_card]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := I.toSMTI.graph.left) (f := fun _ ↦ (1 : ℕ)) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]; congr 1; ext e; simp [mem_incU_iff]
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨u, _, he_img⟩
    have hel : I.toSMTI.graph.left e = u :=
      (I.mem_incU_iff.mp (Finset.mem_sdiff.mp (himg_sub u he_img)).1).2
    rcases himg_prop u e he_img with ⟨f, hfNWu, hbet, hind_u⟩
    rcases I.mem_incU_iff.mp hfNWu with ⟨hfNW, hfu⟩
    refine ⟨f, hfNW, hfu.trans hel.symm, hbet, ?_⟩
    rw [optErase_some, matroidU_indep_iff]
    intro v
    by_cases hvu : v = u
    · rcases hvu with rfl
      have heq : (insert e ((N.erase f : Finset E) : Set E)) ∩ I.toSMTI.graph.incU v =
          insert e ((I.incU N v \ {f} : Finset E) : Set E) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
          BipartiteMultigraph.mem_incU_iff, Finset.mem_sdiff, mem_incU_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨hxf, hxN⟩, hxu⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hxN, hxu⟩, hxf⟩
        · rintro (rfl | ⟨⟨hxN, hxu⟩, hxf⟩)
          · exact ⟨Or.inl rfl, hel⟩
          · exact ⟨Or.inr ⟨hxf, hxN⟩, hxu⟩
      rwa [heq]
    · refine (matroidU_indep_iff.mp hNU_ci v).subset fun x hx ↦ ?_
      rcases hx with ⟨rfl | hxer, hxv⟩
      · exact absurd (hel.symm.trans (BipartiteMultigraph.mem_incU_iff.mp hxv)) (Ne.symm hvu)
      · exact ⟨Finset.mem_of_mem_erase hxer, hxv⟩

/-- **Claim 9 (strong form, `arXiv:2304.02558`, `main.tex:540-569`)**: For any $c\gamma$-stable
common independent set `N`, `2 * N.card ≤ 3 * I.matKernelApproxSet.card`. -/
theorem two_mul_card_le_three_mul_matKernelApproxSet [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E)
    {N : Finset E} (hN_stab : I.IsMatCGStable N) :
    2 * N.card ≤ 3 * I.matKernelApproxSet.card := by
  classical
  by_contra hlt
  push Not at hlt
  have hN_stab' := isMatCGStable_iff.mp hN_stab
  have hN_crit := isCriticalCommonIndep_iff.mp hN_stab'.1
  have hN := hN_crit.1
  obtain ⟨hNU_ci, hNW_ci⟩ := isCommonIndep_iff.mp hN
  have hker := I.matKernelPreimage_isMatroidKernel
  have hker' := Matroid.isMatroidKernel_iff.mp hker
  have hM'U := hker'.2.1
  have hM'W := hker'.2.2.1
  set s := I.sumRankCritU
  set t := I.sumRankCritW
  set M' := I.matKernelPreimage
  set M := I.matKernelApproxSet
  have hM_proj : M = projEdges M' := I.matKernelApproxSet_eq_projEdges
  have hM := I.matKernelApproxSet_isCommonIndep
  obtain ⟨hMU_ci, hMW_ci⟩ := isCommonIndep_iff.mp hM
  -- Extend `M` inside `M ∪ N` to bases `M ∪ N_U` in `matroidU` and `M ∪ N_W` in `matroidW`.
  obtain ⟨BU, hBU_basis, hM_BU⟩ := hMU_ci.subset_isBasis_of_subset
    (Finset.coe_subset.mpr Finset.subset_union_left) (by simp)
  obtain ⟨BW, hBW_basis, hM_BW⟩ := hMW_ci.subset_isBasis_of_subset
    (Finset.coe_subset.mpr Finset.subset_union_left) (by simp)
  let N_U : Finset E := (N \ M).filter (· ∈ BU)
  let N_W : Finset E := (N \ M).filter (· ∈ BW)
  have hNU_sub : N_U ⊆ N \ M := Finset.filter_subset _ _
  have hNW_sub : N_W ⊆ N \ M := Finset.filter_subset _ _
  have hBU_eq : ((M ∪ N_U : Finset E) : Set E) = BU := by
    ext x
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, N_U, Finset.mem_filter,
      Finset.mem_sdiff]
    constructor
    · rintro (hxM | ⟨_, hxB⟩)
      · exact hM_BU hxM
      · exact hxB
    · intro hxB
      by_cases hxM : x ∈ M
      · exact Or.inl hxM
      · have hxMN := hBU_basis.subset hxB
        rcases Finset.mem_union.mp hxMN with hxM' | hxN
        · exact absurd hxM' hxM
        · exact Or.inr ⟨⟨hxN, hxM⟩, hxB⟩
  have hBW_eq : ((M ∪ N_W : Finset E) : Set E) = BW := by
    ext x
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, N_W, Finset.mem_filter,
      Finset.mem_sdiff]
    constructor
    · rintro (hxM | ⟨_, hxB⟩)
      · exact hM_BW hxM
      · exact hxB
    · intro hxB
      by_cases hxM : x ∈ M
      · exact Or.inl hxM
      · have hxMN := hBW_basis.subset hxB
        rcases Finset.mem_union.mp hxMN with hxM' | hxN
        · exact absurd hxM' hxM
        · exact Or.inr ⟨⟨hxN, hxM⟩, hxB⟩
  -- `N_U` and `N_W` are disjoint by maximality of `M'` in `(extMatU, extMatW)`.
  have hdisj_UW : Disjoint N_U N_W := by
    refine Finset.disjoint_left.mpr fun h hU hW ↦ ?_
    have hhNotM : h ∉ M := (Finset.mem_sdiff.mp (hNU_sub hU)).2
    have hU_ins : (I.matU (I.toSMTI.graph.left h)).Indep
        (insert h (I.incU M (I.toSMTI.graph.left h) : Set E)) := by
      have hBU_ind : I.matroidU.Indep ((M ∪ N_U : Finset E) : Set E) := hBU_eq ▸ hBU_basis.indep
      refine (matroidU_indep_iff.mp hBU_ind (I.toSMTI.graph.left h)).subset ?_
      rintro x (rfl | hx)
      · exact ⟨Finset.mem_union_right _ hU, BipartiteMultigraph.mem_incU_iff.mpr rfl⟩
      · exact ⟨Finset.mem_union_left _ (I.mem_incU_iff.mp hx).1,
          BipartiteMultigraph.mem_incU_iff.mpr (I.mem_incU_iff.mp hx).2⟩
    have hW_ins : (I.matW (I.toSMTI.graph.right h)).Indep
        (insert h (I.incW M (I.toSMTI.graph.right h) : Set E)) := by
      have hBW_ind : I.matroidW.Indep ((M ∪ N_W : Finset E) : Set E) := hBW_eq ▸ hBW_basis.indep
      refine (matroidW_indep_iff.mp hBW_ind (I.toSMTI.graph.right h)).subset ?_
      rintro x (rfl | hx)
      · exact ⟨Finset.mem_union_right _ hW, BipartiteMultigraph.mem_incW_iff.mpr rfl⟩
      · exact ⟨Finset.mem_union_left _ (I.mem_incW_iff.mp hx).1,
          BipartiteMultigraph.mem_incW_iff.mpr (I.mem_incW_iff.mp hx).2⟩
    let cand : ExtEdgeGen I.toSMTI s t := ⟨h, .a, trivial⟩
    have hcov : cand ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∪
        (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := by
      rw [hker'.2.2.2]; simp
    have hcand_not : cand.edge ∉ projEdges M' := hM_proj ▸ hhNotM
    rcases hcov with hdomU | hdomW
    · exact ((mem_extMatU_domSet_iff_of_notMem hM'U hcand_not).mp hdomU).1
        (by simpa [cand, ← hM_proj] using hU_ins)
    · exact ((mem_extMatW_domSet_iff_of_notMem hM'W hcand_not).mp hdomW).1
        (by simpa [cand, ← hM_proj] using hW_ins)
  -- Cardinality lower bounds `N.card ≤ M.card + N_U.card` and `N.card ≤ M.card + N_W.card`.
  have hNU_card : N.card ≤ M.card + N_U.card := by
    have hnc : (N : Set E).ncard ≤ ((M ∪ N_U : Finset E) : Set E).ncard := by
      refine ncard_le_ncard_of_indep_subset_closure hNU_ci (M ∪ N_U).finite_toSet ?_
      rw [hBU_eq, hBU_basis.closure_eq_closure]
      exact (Finset.coe_subset.mpr Finset.subset_union_right).trans
        (I.matroidU.subset_closure _ (by simp))
    simp only [Set.ncard_coe_finset] at hnc
    exact hnc.trans (Finset.card_union_le M N_U)
  have hNW_card : N.card ≤ M.card + N_W.card := by
    have hnc : (N : Set E).ncard ≤ ((M ∪ N_W : Finset E) : Set E).ncard := by
      refine ncard_le_ncard_of_indep_subset_closure hNW_ci (M ∪ N_W).finite_toSet ?_
      rw [hBW_eq, hBW_basis.closure_eq_closure]
      exact (Finset.coe_subset.mpr Finset.subset_union_right).trans
        (I.matroidW.subset_closure _ (by simp))
    simp only [Set.ncard_coe_finset] at hnc
    exact hnc.trans (Finset.card_union_le M N_W)
  -- Extract `A_U ⊆ M \ N` (size `N_W.card`) and symmetrically `A_W ⊆ M \ N` (size `N_U.card`).
  obtain ⟨A_U, hAU_sub, hAU_card, hAU_prop⟩ :=
    exists_exchange_subset_U I s t hker hN (hM_proj ▸ hNU_sub) (hM_proj ▸ hNW_sub) hdisj_UW
      (hM_proj ▸ (hBU_eq ▸ hBU_basis)) (hM_proj ▸ (hBW_eq ▸ hBW_basis.indep))
  rw [← hM_proj] at hAU_sub
  have hkers := isMatroidKernel_image_swap hker
  have himg_sw : projEdges (M'.image ExtEdgeGen.swap) = M := by
    rw [hM_proj]; exact projEdges_image_swap M'
  obtain ⟨A_W, hAW_sub, hAW_card, hAW_prop⟩ :=
    exists_exchange_subset_U I.swap t s hkers (swap_isCommonIndep_iff.mpr hN)
      (by simpa [himg_sw] using hNW_sub) (by simpa [himg_sw] using hNU_sub) hdisj_UW.symm
      (by rw [swap_matroidU, himg_sw]; exact hBW_eq ▸ hBW_basis)
      (by rw [swap_matroidW, himg_sw]; exact hBU_eq ▸ hBU_basis.indep)
  rw [himg_sw] at hAW_sub
  -- Pigeonhole in `M \ N`: `A_U.card + A_W.card > (M \ N).card` ⇒ `∃ e ∈ A_U ∩ A_W`.
  have hMN_le : (M \ N).card ≤ M.card := Finset.card_le_card Finset.sdiff_subset
  have hinter_pos : 0 < (A_U ∩ A_W).card := by
    have hu_le : (A_U ∪ A_W).card ≤ (M \ N).card :=
      Finset.card_le_card (Finset.union_subset hAU_sub hAW_sub)
    have hadd := Finset.card_union_add_card_inter A_U A_W
    omega
  obtain ⟨e, he_inter⟩ := Finset.card_pos.mp hinter_pos
  rcases Finset.mem_inter.mp he_inter with ⟨heAU, heAW⟩
  rcases Finset.mem_sdiff.mp (hAU_sub heAU) with ⟨heM, heNotN⟩
  rcases mem_projEdges_iff.mp (hM_proj ▸ heM) with ⟨e', he'M', he'e⟩
  obtain ⟨f, hfNW, hfl, hbetU_fn, hindU_swap⟩ := hAU_prop e heAU
  obtain ⟨g, hgNU, hgr_sw, hbetW_fn, hindW_swap_sw⟩ := hAW_prop e heAW
  have hgr : I.toSMTI.graph.right g = I.toSMTI.graph.right e := hgr_sw
  have hbetU : genBetterU I.toSMTI s t e' (bestExtEdgeU I.toSMTI s t f) := hbetU_fn e' he'M' he'e
  have hbetW : genBetterW I.toSMTI s t e' (bestExtEdgeW I.toSMTI s t g) := by
    have h1 := hbetW_fn e'.swap (Finset.mem_image_of_mem ExtEdgeGen.swap he'M') he'e
    rw [← bestExtEdgeW_swap I.toSMTI s t g] at h1
    exact (genBetterW_iff_swap I.toSMTI s t e' (bestExtEdgeW I.toSMTI s t g)).mpr h1
  have hindW_swap : I.matroidW.Indep (insert e (optErase N (some g) : Set E)) := by
    rwa [swap_matroidU] at hindW_swap_sw
  have hfN : f ∈ N := (Finset.mem_sdiff.mp (hNW_sub hfNW)).1
  have hgN : g ∈ N := (Finset.mem_sdiff.mp (hNU_sub hgNU)).1
  have hfg : f ≠ g := fun h ↦ Finset.disjoint_right.mp hdisj_UW hfNW (h ▸ hgNU)
  -- `matSwap N e (some f) (some g)` is a common independent set of `I`.
  have hswapN_ci : I.IsCommonIndep (matSwap N e (some f) (some g)) := by
    rw [isCommonIndep_iff]
    refine ⟨hindU_swap.subset ?_, hindW_swap.subset ?_⟩
    · intro x hx
      rcases mem_matSwap_iff.mp hx with rfl | ⟨hxN, hxf, _⟩
      · exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · exact Set.mem_insert_of_mem e (by
          rw [optErase_some]; exact Finset.mem_erase.mpr ⟨fun h ↦ hxf (congrArg some h.symm), hxN⟩)
    · intro x hx
      rcases mem_matSwap_iff.mp hx with rfl | ⟨hxN, _, hxg⟩
      · exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · exact Set.mem_insert_of_mem e (by
          rw [optErase_some]; exact Finset.mem_erase.mpr ⟨fun h ↦ hxg (congrArg some h.symm), hxN⟩)
  -- Criticality of `N` gives `critWeight e ≤ critWeight f + critWeight g`.
  have hcm := (critCount_matSwap_eq I.toSMTI heNotN (some f) (some g)
    (fun _ h ↦ Option.some.inj h ▸ hfN) (fun _ h ↦ Option.some.inj h ▸ hgN)).2 hfg
  have hcrit_le : I.toSMTI.critWeight e ≤ I.toSMTI.critWeight f + I.toSMTI.critWeight g := by
    have := hN_crit.2 _ hswapN_ci
    omega
  -- Apply `CopyBlocking.gen_three_halves_blocking` to derive `I.MatCGBlocks N e`.
  obtain ⟨hcrit_eq, hineq⟩ := gen_three_halves_blocking I.toSMTI s t e' he'e hfl hgr hcrit_le
    hbetU hbetW
  have hswapN_crit : I.IsCriticalCommonIndep (matSwap N e (some f) (some g)) := by
    rw [isCriticalCommonIndep_iff]
    refine ⟨hswapN_ci, fun K hK ↦ ?_⟩
    have := hN_crit.2 K hK
    omega
  exact hN_stab'.2 e (I.matCGBlocks_iff.mpr ⟨heNotN, some f, some g,
    fun x h ↦ ⟨Option.some.inj h ▸ hfN, Option.some.inj h ▸ hfl⟩,
    fun y h ↦ ⟨Option.some.inj h ▸ hgN, Option.some.inj h ▸ hgr⟩,
    hswapN_crit, hindU_swap, hindW_swap, hineq⟩)

/-- **Claim 9 ($c\gamma$-min stable corollary, `arXiv:2304.02558`, `main.tex:540-542`)**:
For any $c\gamma$-min stable common independent set `N`,
`2 * N.card ≤ 3 * I.matKernelApproxSet.card`. -/
theorem two_mul_card_le_three_mul_matKernelApproxSet_of_minStable
    [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E)
    {N : Finset E} (hN_min : I.IsMatCGMinStable N) :
    2 * N.card ≤ 3 * I.matKernelApproxSet.card :=
  two_mul_card_le_three_mul_matKernelApproxSet I hN_min.isMatCGStable

/-- **Theorem 3 (`arXiv:2304.02558`, `main.tex:482-484, 571-573`)**:
$\textsc{Max-}c\gamma\textsc{-kernel}$ admits a $\frac{3}{2}$-approximation for arbitrary
two-sided matroid constraints:
1. `I.matKernelApproxSet` is critical and $c\gamma$-stable;
2. `2 * N.card ≤ 3 * I.matKernelApproxSet.card` for every $c\gamma$-stable common independent set
   `N`;
3. Fleiner's algorithm performs at most
   `2 * ((s + t + 20) * |E|) * ((s + t + 20) * |E| + 1)` independence-oracle queries
   (`O((s + t)^2 |E|^2)`) and at most `(s + t + 20) * |E|` permanent rejections (`O((s + t) |E|)`);
4. Whenever every per-vertex matroid $\mathcal{M}_u, \mathcal{M}_w$ is laminar, every extended
   per-vertex matroid $\mathcal{M}'_u, \mathcal{M}'_w$ in $I'$ is laminar. -/
theorem theorem_matroidKernel_three_halves_approx [Fintype U] [Fintype W] [Fintype E]
    [DecidableEq E] (I : MaxCGKernelInstance U W E) :
    I.IsCriticalCommonIndep I.matKernelApproxSet ∧
    I.IsMatCGStable I.matKernelApproxSet ∧
    (∀ N : Finset E, I.IsMatCGStable N → 2 * N.card ≤ 3 * I.matKernelApproxSet.card) ∧
    I.matKernelOracleQueries ≤
      2 * ((I.sumRankCritU + I.sumRankCritW + 20) * Fintype.card E) *
        ((I.sumRankCritU + I.sumRankCritW + 20) * Fintype.card E + 1) ∧
    I.matKernelRejections ≤ (I.sumRankCritU + I.sumRankCritW + 20) * Fintype.card E ∧
    ((∀ u : U, IsLaminarMatroid (I.matU u)) →
      ∀ u : U, IsLaminarMatroid (I.extMatUAt I.sumRankCritU I.sumRankCritW u)) ∧
    ((∀ w : W, IsLaminarMatroid (I.matW w)) →
      ∀ w : W, IsLaminarMatroid (I.extMatWAt I.sumRankCritU I.sumRankCritW w)) :=
  ⟨I.matKernelApproxSet_isCritical,
   I.matKernelApproxSet_isCGStable,
   fun _ hN ↦ I.two_mul_card_le_three_mul_matKernelApproxSet hN,
   I.matKernelOracleQueries_le,
   I.matKernelRejections_le,
   fun h u ↦ I.extMatUAt_isLaminar _ _ u (h u),
   fun h w ↦ I.extMatWAt_isLaminar _ _ w (h w)⟩

end MaxCGKernelInstance

end Papers.arxiv_2304_02558

end

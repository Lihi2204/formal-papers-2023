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

public import Papers.arxiv_2304_02558.MultiThresholdOrder
public import Papers.arxiv_2304_02558.GaleShapley
import Papers.arxiv_2304_02558.Combinatorics
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# $\frac{3}{2}$-Approximation for $k$-Threshold and $\gamma$-Sum Stability (Remark 1)

This module proves the full $\frac{3}{2}$-approximation algorithm of Remark 1 (`arXiv:2304.02558`,
`main.tex:391-394`) for arbitrary $k$-threshold stability instances (`MultiThresholdInstance`) and
deduces the corresponding $\frac{3}{2}$-approximation for $\gamma$-sum stability
(`GammaSumInstance`) via the constructive reduction in `MultiThresholdDefs.lean`.

## Main definitions

* `Papers.arxiv_2304_02558.MultiThresholdInstance.multiExtendedInstanceST`: extended
  strict-preference multigraph instance $I'$ with $6k + s + t + 8$ parallel copies.
* `Papers.arxiv_2304_02558.MultiThresholdInstance.multiApproxMatching`: projected matching
  produced by Gale–Shapley on $I'$.
* `Papers.arxiv_2304_02558.GammaSumInstance.gammaSumApproxMatching`: induced
  $\frac{3}{2}$-approximation matching for $\gamma$-sum stability.

## Main results

* `Papers.arxiv_2304_02558.MultiThresholdInstance.multiApproxMatching_isCritical`,
  `multiApproxMatching_isMultiThresholdStable`, `two_mul_card_le_three_mul_multiApproxMatching`:
  generalizations of Claims 4–6 to $k$ thresholds.
* `Papers.arxiv_2304_02558.MultiThresholdInstance.theorem_multiThreshold_three_halves_approx`:
  $\frac{3}{2}$-approximation for $k$-threshold stability in $\mathcal{O}((k + s + t)|E|)$ steps.
* `Papers.arxiv_2304_02558.GammaSumInstance.theorem_gammaSum_three_halves_approx`:
  $\frac{3}{2}$-approximation for $\gamma$-sum stability with $k \le 2|E| + 3$.

## References

* Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems*,
  `arXiv:2304.02558`, Remark 1 (`main.tex:391-394`).
-/

public section

namespace Papers.arxiv_2304_02558

open Set

namespace MultiThresholdInstance

variable {U W E : Type*} {k : ℕ}

/-- Extended strict-preference multigraph instance $I'$ with parameters `(s, t)` for
`MultiThresholdInstance`. -/
noncomputable def multiExtendedInstanceST [Fintype E]
    (I : MultiThresholdInstance U W E k) (s t : ℕ) :
    StrictMultigraphInstance U W (ExtEdgeMulti I s t) where
  graph :=
    { left := fun e' ↦ I.graph.left e'.edge
      right := fun e' ↦ I.graph.right e'.edge }
  betterU e₁ e₂ := multiBetterU I s t e₁ e₂
  betterW e₁ e₂ := multiBetterW I s t e₁ e₂
  betterU_irrefl e' := multiBetterU_irrefl I s t e'
  betterU_trans h₁ h₂ := multiBetterU_trans h₁ h₂
  betterU_total _ hne := multiBetterU_total hne
  betterW_irrefl e' := multiBetterU_irrefl I.swap t s e'.swap
  betterW_trans h₁ h₂ := multiBetterU_trans h₁ h₂
  betterW_total {a b} _ hne :=
    multiBetterU_total (fun h ↦ hne (ExtEdgeMulti.ext
      (show a.edge = b.edge from congrArg (ExtEdgeMulti.edge (I := I.swap)) h) (by
        have hc := congrArg (ExtEdgeMulti.copy (I := I.swap)) h
        simp only [ExtEdgeMulti.swap_copy] at hc
        have hss := congrArg MultiCopy.swap hc
        simpa only [MultiCopy.swap_swap] using hss)))

/-- Helper: left-endpoint injectivity for a matching in `multiExtendedInstanceST`. -/
private theorem extEdgeMulti_left_inj [Fintype E] {I : MultiThresholdInstance U W E k} {s t : ℕ}
    {M' : Finset (ExtEdgeMulti I s t)}
    (hM' : (I.multiExtendedInstanceST s t).graph.IsMatching M')
    {x₁ x₂ : ExtEdgeMulti I s t} (h₁ : x₁ ∈ M') (h₂ : x₂ ∈ M')
    (hl : I.graph.left x₁.edge = I.graph.left x₂.edge) : x₁ = x₂ :=
  hM'.left_inj h₁ h₂ hl

/-- Helper: right-endpoint injectivity for a matching in `multiExtendedInstanceST`. -/
private theorem extEdgeMulti_right_inj [Fintype E] {I : MultiThresholdInstance U W E k} {s t : ℕ}
    {M' : Finset (ExtEdgeMulti I s t)}
    (hM' : (I.multiExtendedInstanceST s t).graph.IsMatching M')
    {x₁ x₂ : ExtEdgeMulti I s t} (h₁ : x₁ ∈ M') (h₂ : x₂ ∈ M')
    (hr : I.graph.right x₁.edge = I.graph.right x₂.edge) : x₁ = x₂ :=
  hM'.right_inj h₁ h₂ hr

/-- Stable matching $M'$ computed by Gale–Shapley on `multiExtendedInstanceST I s t` with
`s = I.numCritU`, `t = I.numCritW`. -/
noncomputable def multiApproxPreimage [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    Finset (ExtEdgeMulti I I.numCritU I.numCritW) := by
  classical
  exact (I.multiExtendedInstanceST I.numCritU I.numCritW).gsMatching

/-- Projected output matching $M$ in $I$ (`arXiv:2304.02558`, Remark 1, `main.tex:393`). -/
noncomputable def multiApproxMatching [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) : Finset E := by
  classical
  exact I.multiApproxPreimage.image ExtEdgeMulti.edge

/-- Number of Gale–Shapley proposal steps executed by `multiApproxMatching I`. -/
noncomputable def multiApproxSteps [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) : ℕ := by
  classical
  exact (I.multiExtendedInstanceST I.numCritU I.numCritW).gsSteps

/-- Proposal-step bound `I.multiApproxSteps ≤ (6 * k + numCritU + numCritW + 8) * |E|`
(`O((k + s + t) |E|)`). -/
theorem multiApproxSteps_le [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    I.multiApproxSteps ≤ (6 * k + I.numCritU + I.numCritW + 8) * Fintype.card E := by
  classical
  exact (I.multiExtendedInstanceST I.numCritU I.numCritW).gsSteps_le_card.trans
    (ExtEdgeMulti.card_le I I.numCritU I.numCritW)

/-- `I.multiApproxPreimage` is strictly stable in `multiExtendedInstanceST`. -/
theorem multiApproxPreimage_isStrictStable [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    (I.multiExtendedInstanceST I.numCritU I.numCritW).IsStrictStable I.multiApproxPreimage := by
  classical
  exact (I.multiExtendedInstanceST I.numCritU I.numCritW).gsMatching_isStrictStable

/-- `I.multiApproxMatching` is a valid matching in `I.graph`. -/
theorem multiApproxMatching_isMatching [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    I.graph.IsMatching I.multiApproxMatching := by
  classical
  have hM' := (StrictMultigraphInstance.isStrictStable_iff.mp
    I.multiApproxPreimage_isStrictStable).1
  rw [BipartiteMultigraph.isMatching_iff]
  constructor
  · intro e₁ he₁ e₂ he₂ hl
    rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
    exact congrArg ExtEdgeMulti.edge (hM'.left_inj hx₁ hx₂ hl)
  · intro e₁ he₁ e₂ he₂ hr
    rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
    exact congrArg ExtEdgeMulti.edge (hM'.right_inj hx₁ hx₂ hr)

/-- Helper: if `M'` is strictly stable on `multiExtendedInstanceST I s t`, every extended edge
`e'` is dominated on $U$ or $W$ by some edge of `M'`. -/
private theorem multiExtendedInstanceST_dominated [Fintype E]
    {I : MultiThresholdInstance U W E k} {s t : ℕ} {M' : Finset (ExtEdgeMulti I s t)}
    (hstab : (I.multiExtendedInstanceST s t).IsStrictStable M') (e' : ExtEdgeMulti I s t) :
    (∃ f' ∈ M', I.graph.left f'.edge = I.graph.left e'.edge ∧
        (f' = e' ∨ multiBetterU I s t f' e')) ∨
    (∃ g' ∈ M', I.graph.right g'.edge = I.graph.right e'.edge ∧
        (g' = e' ∨ multiBetterW I s t g' e')) := by
  by_cases heM : e' ∈ M'
  · exact Or.inl ⟨e', heM, rfl, Or.inl rfl⟩
  · rcases hstab.dominated heM with ⟨f', hf', hfl, hbet⟩ | ⟨g', hg', hgr, hbet⟩
    · exact Or.inl ⟨f', hf', hfl, Or.inr hbet⟩
    · exact Or.inr ⟨g', hg', hgr, Or.inr hbet⟩

/-- One-sided criticality dominance for `MultiThresholdInstance` (generalizing Claim 4):
any strictly stable matching `M'` on `multiExtendedInstanceST I s t` with `I.numCritU ≤ s` covers
at least as many $U$-side critical vertices via critical edges as any matching `N`. -/
private theorem coveredCritU_le_of_multiStrictStable [Fintype U] [Fintype E]
    (I : MultiThresholdInstance U W E k) (s t : ℕ) (hs : I.numCritU ≤ s)
    {M' : Finset (ExtEdgeMulti I s t)}
    (hstab : (I.multiExtendedInstanceST s t).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) :
    (by classical exact ((N.filter (· ∈ I.critEdge)).filter
      (fun e ↦ I.graph.left e ∈ I.critU)).card) ≤
    (by classical exact (((M'.image ExtEdgeMulti.edge).filter (· ∈ I.critEdge)).filter
      (fun e ↦ I.graph.left e ∈ I.critU)).card) := by
  classical
  set M : Finset E := M'.image ExtEdgeMulti.edge
  have hM'm := (StrictMultigraphInstance.isStrictStable_iff.mp hstab).1
  have hM : I.graph.IsMatching M := by
    rw [BipartiteMultigraph.isMatching_iff]
    constructor
    · intro e₁ he₁ e₂ he₂ hl
      rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
      exact congrArg ExtEdgeMulti.edge (hM'm.left_inj hx₁ hx₂ hl)
    · intro e₁ he₁ e₂ he₂ hr
      rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
      exact congrArg ExtEdgeMulti.edge (hM'm.right_inj hx₁ hx₂ hr)
  let Mc := M.filter (· ∈ I.critEdge)
  let Nc := N.filter (· ∈ I.critEdge)
  let A : Finset E := (Nc \ Mc).filter (fun e ↦ I.graph.left e ∈ I.critU)
  let B : Finset E := (Mc \ Nc).filter (fun f ↦ I.graph.left f ∈ I.critU)
  suffices hAB : A.card ≤ B.card by
    let C := (Nc ∩ Mc).filter (fun e ↦ I.graph.left e ∈ I.critU)
    have hN_eq : Nc.filter (fun e ↦ I.graph.left e ∈ I.critU) = C ∪ A := by
      ext e; simp only [C, A, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_sdiff]; tauto
    have hM_eq : Mc.filter (fun e ↦ I.graph.left e ∈ I.critU) = C ∪ B := by
      ext e; simp only [C, B, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_sdiff]; tauto
    have hCA : Disjoint C A := Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
      simp only [C, A, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at h₁ h₂
      exact h₂.1.2 h₁.1.2
    have hCB : Disjoint C B := Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
      simp only [C, B, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at h₁ h₂
      exact h₂.1.2 h₁.1.1
    change (Nc.filter (fun e ↦ I.graph.left e ∈ I.critU)).card ≤
      (Mc.filter (fun e ↦ I.graph.left e ∈ I.critU)).card
    rw [hN_eq, hM_eq, Finset.card_union_of_disjoint hCA, Finset.card_union_of_disjoint hCB]
    omega
  have hB_le_s : B.card ≤ s := by
    have hinj : Set.InjOn I.graph.left (B : Set E) := fun e₁ he₁ e₂ he₂ hl ↦
      hM.left_inj (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₁).1).1).1
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₂).1).1).1 hl
    calc
      B.card = (B.image I.graph.left).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (· ∈ I.critU)).card := Finset.card_le_card fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨e, heB, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heB).2⟩
      _ = I.numCritU := by rw [I.numCritU_eq_card]
      _ ≤ s := hs
  let F : E → Option E := fun a ↦
    match I.graph.matchEdgeW M (I.graph.right a) with
    | some b => if b ∈ Mc \ Nc then some b else none
    | none => none
  let G : E → Option E := fun b ↦
    match I.graph.matchEdgeU N (I.graph.left b) with
    | some a => if a ∈ Nc \ Mc then some a else none
    | none => none
  let FA : E → Option E := fun a ↦ if a ∈ A then F a else none
  let GB : E → Option E := fun b ↦ if b ∈ B then G b else none
  have hFA_inj : ∀ {a₁ a₂ b}, FA a₁ = some b → FA a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b h₁ h₂
    dsimp only [FA, F] at h₁ h₂
    split_ifs at h₁ with ha₁; split_ifs at h₂ with ha₂
    cases hm₁ : I.graph.matchEdgeW M (I.graph.right a₁) with
    | none => simp [hm₁] at h₁
    | some b₁ =>
      cases hm₂ : I.graph.matchEdgeW M (I.graph.right a₂) with
      | none => simp [hm₂] at h₂
      | some b₂ =>
        simp only [hm₁, hm₂] at h₁ h₂
        split_ifs at h₁ with hb₁; split_ifs at h₂ with hb₂
        have heq₁ : b₁ = b := Option.some.inj h₁
        have heq₂ : b₂ = b := Option.some.inj h₂
        have hr₁ := ((I.graph.matchEdgeW_eq_some_iff hM).mp hm₁).2
        have hr₂ := ((I.graph.matchEdgeW_eq_some_iff hM).mp hm₂).2
        exact hN.right_inj
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₁).1).1).1
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₂).1).1).1
          (by rw [← hr₁, heq₁, ← heq₂, hr₂])
  have hGB_inj : ∀ {b₁ b₂ a}, GB b₁ = some a → GB b₂ = some a → b₁ = b₂ := by
    intro b₁ b₂ a h₁ h₂
    dsimp only [GB, G] at h₁ h₂
    split_ifs at h₁ with hb₁; split_ifs at h₂ with hb₂
    cases hm₁ : I.graph.matchEdgeU N (I.graph.left b₁) with
    | none => simp [hm₁] at h₁
    | some a₁ =>
      cases hm₂ : I.graph.matchEdgeU N (I.graph.left b₂) with
      | none => simp [hm₂] at h₂
      | some a₂ =>
        simp only [hm₁, hm₂] at h₁ h₂
        split_ifs at h₁ with ha₁; split_ifs at h₂ with ha₂
        have heq₁ : a₁ = a := Option.some.inj h₁
        have heq₂ : a₂ = a := Option.some.inj h₂
        have hl₁ := ((I.graph.matchEdgeU_eq_some_iff hN).mp hm₁).2
        have hl₂ := ((I.graph.matchEdgeU_eq_some_iff hN).mp hm₂).2
        exact hM.left_inj
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₁).1).1).1
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₂).1).1).1
          (by rw [← hl₁, heq₁, ← heq₂, hl₂])
  have hGB_mem : ∀ {b a}, GB b = some a → (b ∈ B ↔ a ∈ A) := by
    intro b a h
    dsimp only [GB, G] at h
    split_ifs at h with hb
    cases hm : I.graph.matchEdgeU N (I.graph.left b) with
    | none => simp [hm] at h
    | some a₀ =>
      simp only [hm] at h
      split_ifs at h with ha₀
      have ha_eq : a₀ = a := Option.some.inj h
      subst ha_eq
      have hl := ((I.graph.matchEdgeU_eq_some_iff hN).mp hm).2
      have haA : a₀ ∈ A := Finset.mem_filter.mpr ⟨ha₀, hl.symm ▸ (Finset.mem_filter.mp hb).2⟩
      exact ⟨fun _ ↦ haA, fun _ ↦ hb⟩
  let P : ℕ → E → Prop := fun k' b ↦
    ∃ b' ∈ M', b'.edge = b ∧
      (b'.copy = .zBot ∨ (∃ r, b'.copy = .zMid r) ∨
        ∃ j : Fin (s + 1), b'.copy = .zChain j ∧ j.1 ≤ k')
  have hW_step : ∀ (a : E) (k' : ℕ) (ck : Fin (s + 1)) (haA : a ∈ A) (hck : ck.1 ≤ k')
      (hdomW : ∃ g' ∈ M', I.graph.right g'.edge = I.graph.right a ∧
        (g' = ⟨a, .zChain ck,
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).1).1).2,
           (Finset.mem_filter.mp haA).2⟩⟩ ∨
         multiBetterW I s t g' ⟨a, .zChain ck,
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).1).1).2,
           (Finset.mem_filter.mp haA).2⟩⟩)),
      ∃ b ∈ B, FA a = some b ∧ P k' b := by
    intro a k' ck haA hck ⟨b', hb'M', hb'r, hord⟩
    have ha_sdiff := (Finset.mem_filter.mp haA).1
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_crit : a ∈ I.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    have hbetW : multiBetterW I s t b' ⟨a, .zChain ck, ⟨ha_crit, (Finset.mem_filter.mp haA).2⟩⟩ :=
      hord.resolve_left fun heq ↦ by
        subst heq; exact ha_notM (Finset.mem_image_of_mem ExtEdgeMulti.edge hb'M')
    have hcopy := multiBetterW_zChain_elim (j := ck) rfl hbetW
    have hb_crit_u : b'.edge ∈ I.critEdge ∧ I.graph.left b'.edge ∈ I.critU := by
      have hv := b'.valid
      rcases hcopy with h | ⟨r, h⟩ | ⟨j', h, _⟩ <;> rw [h] at hv <;> exact hv
    have hbM : b'.edge ∈ M := Finset.mem_image_of_mem ExtEdgeMulti.edge hb'M'
    have hbMc : b'.edge ∈ Mc := Finset.mem_filter.mpr ⟨hbM, hb_crit_u.1⟩
    have hbNotNc : b'.edge ∉ Nc := fun h ↦ by
      have haN : a ∈ N := (Finset.mem_filter.mp ha_Nc).1
      have hbN : b'.edge ∈ N := (Finset.mem_filter.mp h).1
      have heq : b'.edge = a := hN.right_inj hbN haN hb'r
      exact ha_notM (heq ▸ hbM)
    have hbB : b'.edge ∈ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbMc, hbNotNc⟩, hb_crit_u.2⟩
    have hFA : FA a = some b'.edge := by
      dsimp only [FA, F]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd haA h,
        (I.graph.matchEdgeW_eq_some_iff hM).mpr ⟨hbM, hb'r⟩]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_sdiff.mpr ⟨hbMc, hbNotNc⟩) h
    refine ⟨b'.edge, hbB, hFA, b', hb'M', rfl, ?_⟩
    rcases hcopy with h | ⟨r, h⟩ | ⟨j', h, hjle⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨r, h⟩)
    · exact Or.inr (Or.inr ⟨j', h, hjle.trans hck⟩)
  apply card_le_of_alternating_chain FA GB hFA_inj hGB_inj hGB_mem P
  · intro a haA hroot
    have ha_sdiff := (Finset.mem_filter.mp haA).1
    have ha_u : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp haA).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_crit : a ∈ I.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    let ck : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
    let cand : ExtEdgeMulti I s t := ⟨a, .zChain ck, ⟨ha_crit, ha_u⟩⟩
    rcases multiExtendedInstanceST_dominated hstab cand with hU | hW
    · exfalso
      rcases hU with ⟨f', hf'M', hf'l, hord⟩
      have hfM : f'.edge ∈ M := Finset.mem_image_of_mem ExtEdgeMulti.edge hf'M'
      have hbetU : multiBetterU I s t f' cand :=
        hord.resolve_left fun heq ↦ by subst heq; exact ha_notM hfM
      by_cases hfCrit : f'.edge ∈ I.critEdge
      · have hfMc : f'.edge ∈ Mc := Finset.mem_filter.mpr ⟨hfM, hfCrit⟩
        have hfNotNc : f'.edge ∉ Nc := fun h ↦
          ha_notM ((hN.left_inj (Finset.mem_filter.mp h).1
            (Finset.mem_filter.mp ha_Nc).1 hf'l) ▸ hfM)
        have hfB : f'.edge ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hfMc, hfNotNc⟩, hf'l.symm ▸ ha_u⟩
        have hGB : GB f'.edge = some a := by
          dsimp only [GB, G]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hfB h,
            (I.graph.matchEdgeU_eq_some_iff hN).mpr ⟨(Finset.mem_filter.mp ha_Nc).1, hf'l.symm⟩]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ha_sdiff h
        exact hroot f'.edge hfB hGB
      · have hne : ¬ I.IsEffCritEdge f'.edge := fun h ↦
          hfCrit ((I.isEffCritEdge_iff f'.edge).mp h).1
        have hbet' := multiBetterU_zChain_of_nonCrit cand f' rfl
          (MultiCopy.not_effCrit_copy_cases f'.valid hne)
        exact multiBetterU_asymm hbetU hbet'
    · exact hW_step a 0 ck haA le_rfl hW
  · intro k' hk b _ a haA hPb hGB
    have hk_lt_s : k' < s := lt_of_lt_of_le hk hB_le_s
    rcases hPb with ⟨b', hb'M', hb'e, hcopy_b⟩
    have ha_sdiff := (Finset.mem_filter.mp haA).1
    have ha_u : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp haA).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_crit : a ∈ I.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    have hbl : I.graph.left b'.edge = I.graph.left a := by
      dsimp only [GB, G] at hGB
      split_ifs at hGB
      cases hm : I.graph.matchEdgeU N (I.graph.left b) with
      | none => simp [hm] at hGB
      | some a₀ =>
        simp only [hm] at hGB; split_ifs at hGB with ha₀
        have heq : a₀ = a := Option.some.inj hGB
        rw [hb'e, ← ((I.graph.matchEdgeU_eq_some_iff hN).mp hm).2, heq]
    let ck : Fin (s + 1) := ⟨k' + 1, by omega⟩
    let cand : ExtEdgeMulti I s t := ⟨a, .zChain ck, ⟨ha_crit, ha_u⟩⟩
    rcases multiExtendedInstanceST_dominated hstab cand with hU | hW
    · exfalso
      rcases hU with ⟨f', hf'M', hf'l, hord⟩
      have hf_eq_b : f' = b' := extEdgeMulti_left_inj hM'm hf'M' hb'M' (hf'l.trans hbl.symm)
      subst hf_eq_b
      have hbetU : multiBetterU I s t f' cand :=
        hord.resolve_left fun heq ↦ by
          subst heq; exact ha_notM (Finset.mem_image_of_mem ExtEdgeMulti.edge hf'M')
      have hbet' : multiBetterU I s t cand f' := by
        apply multiBetterU_zChain_step cand f' ck rfl
        rcases hcopy_b with h | ⟨r, h⟩ | ⟨j, h, hjle⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨r, h⟩)
        · exact Or.inr (Or.inr ⟨j, h, by change j.1 < k' + 1; omega⟩)
      exact multiBetterU_asymm hbetU hbet'
    · exact hW_step a (k' + 1) ck haA le_rfl hW

/-- Inverse swap `ExtEdgeMulti I.swap t s → ExtEdgeMulti I s t` avoiding `I.swap.swap`. -/
private def extEdgeMultiSwapBack {I : MultiThresholdInstance U W E k} {s t : ℕ}
    (x : ExtEdgeMulti I.swap t s) : ExtEdgeMulti I s t where
  edge := x.edge
  copy := x.copy.swap
  valid := by
    have hv := x.valid
    cases hc : x.copy with
    | a | b _ | c => trivial
    | xTop | xHi _ | xChain _ | xMid _ | xBot | zBot | zMid _ | zChain _ | zHi _ | zTop =>
      rw [hc] at hv; exact hv
    | y _ =>
      rw [hc] at hv; exact ⟨hv.1, hv.2.2, hv.2.1⟩

private theorem extEdgeMultiSwapBack_swap {I : MultiThresholdInstance U W E k} {s t : ℕ}
    (x : ExtEdgeMulti I.swap t s) : (extEdgeMultiSwapBack x).swap = x :=
  ExtEdgeMulti.ext rfl (MultiCopy.swap_swap x.copy)

/-- Exact $U \leftrightarrow W$ swap of strict stability on `multiExtendedInstanceST`. -/
private theorem isStrictStable_image_swap [Fintype E] {I : MultiThresholdInstance U W E k}
    {s t : ℕ} {M' : Finset (ExtEdgeMulti I s t)}
    (hstab : (I.multiExtendedInstanceST s t).IsStrictStable M') :
    (I.swap.multiExtendedInstanceST t s).IsStrictStable
      (by classical exact M'.image ExtEdgeMulti.swap) := by
  classical
  set M's := M'.image ExtEdgeMulti.swap
  have hstab' := StrictMultigraphInstance.isStrictStable_iff.mp hstab
  rw [StrictMultigraphInstance.isStrictStable_iff]
  constructor
  · rw [BipartiteMultigraph.isMatching_iff]
    constructor
    · intro x₁ hx₁ x₂ hx₂ hl
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
      exact congrArg ExtEdgeMulti.swap (extEdgeMulti_right_inj hstab'.1 hy₁ hy₂ hl)
    · intro x₁ hx₁ x₂ hx₂ hr
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
      exact congrArg ExtEdgeMulti.swap (extEdgeMulti_left_inj hstab'.1 hy₁ hy₂ hr)
  · intro x hb
    rcases StrictMultigraphInstance.strictBlocks_iff.mp hb with ⟨hxNot, hbU, hbW⟩
    let xb := extEdgeMultiSwapBack x
    have hxb_swap : xb.swap = x := extEdgeMultiSwapBack_swap x
    have hxbNot : xb ∉ M' := fun h ↦
      hxNot (hxb_swap ▸ Finset.mem_image_of_mem ExtEdgeMulti.swap h)
    refine hstab'.2 xb (StrictMultigraphInstance.strictBlocks_iff.mpr ⟨hxbNot, ?_, ?_⟩)
    · intro f' hf' hfl
      have h1 : multiBetterW I.swap t s x f'.swap :=
        hbW f'.swap (Finset.mem_image_of_mem ExtEdgeMulti.swap hf') hfl
      rw [← hxb_swap] at h1
      exact (multiBetterU_iff_swap I s t xb f').mpr h1
    · intro g' hg' hgr
      have h1 : multiBetterU I.swap t s x g'.swap :=
        hbU g'.swap (Finset.mem_image_of_mem ExtEdgeMulti.swap hg') hgr
      rw [← hxb_swap] at h1
      exact (multiBetterW_iff_swap I s t xb g').mpr h1

/-- Criticality of `I.multiApproxMatching` (Remark 1 generalization of Claim 4). -/
theorem multiApproxMatching_isCritical [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    I.IsCriticalMatching I.multiApproxMatching := by
  classical
  rw [isCriticalMatching_iff]
  refine ⟨I.multiApproxMatching_isMatching, fun N hN ↦ ?_⟩
  have hdecomp : ∀ K : Finset E, I.critCount K =
      ((K.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.left e ∈ I.critU)).card +
      ((K.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.right e ∈ I.critW)).card := fun K ↦ by
    have h1 : ((K.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.left e ∈ I.critU)).card =
        ∑ e ∈ K, if e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext e; simp [Finset.mem_filter, and_assoc]
    have h2 : ((K.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.right e ∈ I.critW)).card =
        ∑ e ∈ K, if e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext e; simp [Finset.mem_filter, and_assoc]
    rw [critCount_eq_sum, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [critWeight_eq_ite]
    by_cases hc : e ∈ I.critEdge <;> by_cases hu : I.graph.left e ∈ I.critU <;>
      by_cases hw : I.graph.right e ∈ I.critW <;> simp [hc, hu, hw]
  rw [hdecomp N, hdecomp I.multiApproxMatching]
  have hU : ((N.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.left e ∈ I.critU)).card ≤
      ((I.multiApproxMatching.filter (· ∈ I.critEdge)).filter
        (fun e ↦ I.graph.left e ∈ I.critU)).card := by
    have h0 := coveredCritU_le_of_multiStrictStable I I.numCritU I.numCritW le_rfl
      I.multiApproxPreimage_isStrictStable hN
    convert h0 using 2
    ext e; simp [multiApproxMatching]
  have hW : ((N.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.right e ∈ I.critW)).card ≤
      ((I.multiApproxMatching.filter (· ∈ I.critEdge)).filter
        (fun e ↦ I.graph.right e ∈ I.critW)).card := by
    have hstabs := isStrictStable_image_swap I.multiApproxPreimage_isStrictStable
    have hNs : I.swap.graph.IsMatching N :=
      BipartiteMultigraph.isMatching_iff.mpr
        ⟨(BipartiteMultigraph.isMatching_iff.mp hN).2, (BipartiteMultigraph.isMatching_iff.mp hN).1⟩
    have h1 := coveredCritU_le_of_multiStrictStable I.swap I.numCritW I.numCritU
      (le_of_eq I.numCritU_swap) hstabs hNs
    convert h1 using 2
    · ext e; simp [Finset.mem_filter]
    · ext e
      simp only [Finset.mem_filter, Finset.mem_image, multiApproxMatching,
        BipartiteMultigraph.swap_left]
      constructor
      · rintro ⟨⟨⟨x, hx, rfl⟩, hc⟩, hw⟩
        exact ⟨⟨⟨x.swap, ⟨x, hx, rfl⟩, rfl⟩, hc⟩, hw⟩
      · rintro ⟨⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hc⟩, hw⟩
        exact ⟨⟨⟨x, hx, rfl⟩, hc⟩, hw⟩
  exact Nat.add_le_add hU hW

/-- Helper: `critCount` arithmetic for `I.graph.swapMatch M e`. -/
private theorem critCount_swapMatch_eq (I : MultiThresholdInstance U W E k)
    {M : Finset E} (hM : I.graph.IsMatching M) {e : E} (heNotM : e ∉ M) :
    match I.graph.matchEdgeU M (I.graph.left e), I.graph.matchEdgeW M (I.graph.right e) with
    | none, none => I.critCount (I.graph.swapMatch M e) = I.critCount M + I.critWeight e
    | some f, none =>
        I.critCount (I.graph.swapMatch M e) + I.critWeight f = I.critCount M + I.critWeight e
    | none, some g =>
        I.critCount (I.graph.swapMatch M e) + I.critWeight g = I.critCount M + I.critWeight e
    | some f, some g =>
        (f = g → I.critCount (I.graph.swapMatch M e) + I.critWeight f =
            I.critCount M + I.critWeight e) ∧
        (f ≠ g → I.critCount (I.graph.swapMatch M e) + I.critWeight f + I.critWeight g =
            I.critCount M + I.critWeight e) := by
  classical
  cases hU : I.graph.matchEdgeU M (I.graph.left e) with
  | none =>
    cases hW : I.graph.matchEdgeW M (I.graph.right e) with
    | none =>
      have hset : I.graph.swapMatch M e = insert e M := by
        ext z; rw [I.graph.mem_swapMatch_iff, Finset.mem_insert]
        refine or_congr_right ⟨fun h ↦ h.1, fun hzM ↦ ⟨hzM, fun hl ↦ ?_, fun hr ↦ ?_⟩⟩
        · have := (I.graph.matchEdgeU_eq_some_iff hM).mpr ⟨hzM, hl⟩; rw [hU] at this; cases this
        · have := (I.graph.matchEdgeW_eq_some_iff hM).mpr ⟨hzM, hr⟩; rw [hW] at this; cases this
      rw [hset, critCount_eq_sum, critCount_eq_sum, Finset.sum_insert heNotM, add_comm]
    | some g =>
      have ⟨hgM, hgr⟩ := (I.graph.matchEdgeW_eq_some_iff hM).mp hW
      have hset : I.graph.swapMatch M e = insert e (M.erase g) := by
        ext z; rw [I.graph.mem_swapMatch_iff, Finset.mem_insert, Finset.mem_erase]
        refine or_congr_right ⟨fun ⟨hzM, _, hzr⟩ ↦ ⟨fun hzg ↦ hzr (hzg ▸ hgr), hzM⟩,
          fun ⟨hzg, hzM⟩ ↦ ⟨hzM, fun hl ↦ ?_,
            fun hr ↦ hzg (hM.right_inj hzM hgM (hr.trans hgr.symm))⟩⟩
        have := (I.graph.matchEdgeU_eq_some_iff hM).mpr ⟨hzM, hl⟩; rw [hU] at this; cases this
      have he_not : e ∉ M.erase g := fun h ↦ heNotM (Finset.mem_of_mem_erase h)
      dsimp only
      rw [hset, critCount_eq_sum, critCount_eq_sum, Finset.sum_insert he_not]
      have h1 : ∑ x ∈ M.erase g, I.critWeight x + I.critWeight g = ∑ x ∈ M, I.critWeight x :=
        Finset.sum_erase_add _ _ hgM
      omega
  | some f =>
    have ⟨hfM, hfl⟩ := (I.graph.matchEdgeU_eq_some_iff hM).mp hU
    cases hW : I.graph.matchEdgeW M (I.graph.right e) with
    | none =>
      have hset : I.graph.swapMatch M e = insert e (M.erase f) := by
        ext z; rw [I.graph.mem_swapMatch_iff, Finset.mem_insert, Finset.mem_erase]
        refine or_congr_right ⟨fun ⟨hzM, hzl, _⟩ ↦ ⟨fun hzf ↦ hzl (hzf ▸ hfl), hzM⟩,
          fun ⟨hzf, hzM⟩ ↦ ⟨hzM, fun hl ↦ hzf (hM.left_inj hzM hfM (hl.trans hfl.symm)),
            fun hr ↦ ?_⟩⟩
        have := (I.graph.matchEdgeW_eq_some_iff hM).mpr ⟨hzM, hr⟩; rw [hW] at this; cases this
      have he_not : e ∉ M.erase f := fun h ↦ heNotM (Finset.mem_of_mem_erase h)
      dsimp only
      rw [hset, critCount_eq_sum, critCount_eq_sum, Finset.sum_insert he_not]
      have h1 : ∑ x ∈ M.erase f, I.critWeight x + I.critWeight f = ∑ x ∈ M, I.critWeight x :=
        Finset.sum_erase_add _ _ hfM
      omega
    | some g =>
      have ⟨hgM, hgr⟩ := (I.graph.matchEdgeW_eq_some_iff hM).mp hW
      have hset : I.graph.swapMatch M e = insert e ((M.erase f).erase g) := by
        ext z; rw [I.graph.mem_swapMatch_iff, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
        refine or_congr_right ⟨fun ⟨hzM, hzl, hzr⟩ ↦
            ⟨fun hzg ↦ hzr (hzg ▸ hgr), fun hzf ↦ hzl (hzf ▸ hfl), hzM⟩,
          fun ⟨hzg, hzf, hzM⟩ ↦ ⟨hzM, fun hl ↦ hzf (hM.left_inj hzM hfM (hl.trans hfl.symm)),
            fun hr ↦ hzg (hM.right_inj hzM hgM (hr.trans hgr.symm))⟩⟩
      constructor
      · rintro rfl
        have he_not : e ∉ M.erase f := fun h ↦ heNotM (Finset.mem_of_mem_erase h)
        rw [hset, Finset.erase_idem, critCount_eq_sum, critCount_eq_sum, Finset.sum_insert he_not]
        have h1 : ∑ x ∈ M.erase f, I.critWeight x + I.critWeight f = ∑ x ∈ M, I.critWeight x :=
          Finset.sum_erase_add _ _ hfM
        omega
      · intro hfg
        have hg_in : g ∈ M.erase f := Finset.mem_erase.mpr ⟨Ne.symm hfg, hgM⟩
        have he_not : e ∉ (M.erase f).erase g :=
          fun h ↦ heNotM (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        rw [hset, critCount_eq_sum, critCount_eq_sum, Finset.sum_insert he_not]
        have h1 : ∑ z ∈ (M.erase f).erase g, I.critWeight z + I.critWeight g =
            ∑ z ∈ M.erase f, I.critWeight z := Finset.sum_erase_add _ _ hg_in
        have h2 : ∑ z ∈ M.erase f, I.critWeight z + I.critWeight f =
            ∑ z ∈ M, I.critWeight z := Finset.sum_erase_add _ _ hfM
        omega

/-- $k$-threshold stability of `I.multiApproxMatching` (Remark 1 generalization of Claim 5). -/
theorem multiApproxMatching_isMultiThresholdStable [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    I.IsMultiThresholdStable I.multiApproxMatching := by
  classical
  have hcrit := I.multiApproxMatching_isCritical
  have hcrit' := isCriticalMatching_iff.mp hcrit
  have hM := hcrit'.1
  have hstab := I.multiApproxPreimage_isStrictStable
  have hM'm := (StrictMultigraphInstance.isStrictStable_iff.mp hstab).1
  set s := I.numCritU
  set t := I.numCritW
  set M' := I.multiApproxPreimage
  set M := I.multiApproxMatching
  rw [isMultiThresholdStable_iff]
  refine ⟨hcrit, fun e hb ↦ ?_⟩
  rcases multiThresholdBlocks_iff.mp hb with ⟨heNotM, hswapCrit, r, hU, hW⟩
  have hswapCrit' := isCriticalMatching_iff.mp hswapCrit
  have hswap_eq : I.critCount (I.graph.swapMatch M e) = I.critCount M :=
    le_antisymm (hcrit'.2 _ hswapCrit'.1) (hswapCrit'.2 M hM)
  have hcm := critCount_swapMatch_eq I hM heNotM
  cases hmU : I.graph.matchEdgeU M (I.graph.left e) with
  | none =>
    cases hmW : I.graph.matchEdgeW M (I.graph.right e) with
    | none =>
      let cand : ExtEdgeMulti I s t := ⟨e, .a, trivial⟩
      rcases multiExtendedInstanceST_dominated hstab cand with
          ⟨f', hf'M', hf'l, _⟩ | ⟨g', hg'M', hg'r, _⟩
      · have := (I.graph.matchEdgeU_eq_some_iff hM).mpr
          ⟨Finset.mem_image_of_mem ExtEdgeMulti.edge hf'M', hf'l⟩
        rw [hmU] at this; cases this
      · have := (I.graph.matchEdgeW_eq_some_iff hM).mpr
          ⟨Finset.mem_image_of_mem ExtEdgeMulti.edge hg'M', hg'r⟩
        rw [hmW] at this; cases this
    | some g =>
      simp only [hmU, hmW] at hcm
      have ⟨hgM, hgr⟩ := (I.graph.matchEdgeW_eq_some_iff hM).mp hmW
      rcases Finset.mem_image.mp hgM with ⟨g', hg'M', rfl⟩
      have hce : I.critWeight e = I.critWeight g'.edge := by omega
      have hpw : I.prefW g'.edge < I.prefW e := by
        rw [I.matchValW_eq_of_mem hM hgM hgr] at hW; linarith [I.threshW_pos e r.rev]
      let cand := bestMultiEdgeW I s t e
      rcases multiExtendedInstanceST_dominated hstab cand with
          ⟨f', hf'M', hf'l, _⟩ | ⟨g'', hg''M', hg''r, hord⟩
      · have := (I.graph.matchEdgeU_eq_some_iff hM).mpr
          ⟨Finset.mem_image_of_mem ExtEdgeMulti.edge hf'M', by simpa [cand] using hf'l⟩
        rw [hmU] at this; cases this
      · have hgeq : g'' = g' :=
          extEdgeMulti_right_inj hM'm hg''M' hg'M'
            (hg''r.trans ((congrArg I.graph.right (bestMultiEdgeW_edge I s t e)).trans hgr.symm))
        subst hgeq
        have hbetW : multiBetterW I s t g'' cand :=
          hord.resolve_left fun heq ↦ heNotM (by simpa [cand, heq] using hgM)
        exact multiBetterW_asymm hbetW
          (multiBetterW_bestMultiEdgeW_of_eq_crit I s t g'' hgr hce hpw)
  | some f =>
    have ⟨hfM, hfl⟩ := (I.graph.matchEdgeU_eq_some_iff hM).mp hmU
    rcases Finset.mem_image.mp hfM with ⟨f', hf'M', rfl⟩
    cases hmW : I.graph.matchEdgeW M (I.graph.right e) with
    | none =>
      simp only [hmU, hmW] at hcm
      have hce : I.critWeight e = I.critWeight f'.edge := by omega
      have hpu : I.prefU f'.edge < I.prefU e := by
        rw [I.matchValU_eq_of_mem hM hfM hfl] at hU; linarith [I.threshU_pos e r]
      let cand := bestMultiEdgeU I s t e
      rcases multiExtendedInstanceST_dominated hstab cand with
          ⟨f'', hf''M', hf''l, hord⟩ | ⟨g', hg'M', hg'r, _⟩
      · have hfeq : f'' = f' :=
          extEdgeMulti_left_inj hM'm hf''M' hf'M'
            (hf''l.trans ((congrArg I.graph.left (bestMultiEdgeU_edge I s t e)).trans hfl.symm))
        subst hfeq
        have hbetU : multiBetterU I s t f'' cand :=
          hord.resolve_left fun heq ↦ heNotM (by simpa [cand, heq] using hfM)
        exact multiBetterU_asymm hbetU
          (multiBetterU_bestMultiEdgeU_of_eq_crit I s t f'' hfl hce hpu)
      · have := (I.graph.matchEdgeW_eq_some_iff hM).mpr
          ⟨Finset.mem_image_of_mem ExtEdgeMulti.edge hg'M', by simpa [cand] using hg'r⟩
        rw [hmW] at this; cases this
    | some g =>
      simp only [hmU, hmW] at hcm
      have ⟨hgM, hgr⟩ := (I.graph.matchEdgeW_eq_some_iff hM).mp hmW
      rcases Finset.mem_image.mp hgM with ⟨g', hg'M', rfl⟩
      rw [I.matchValU_eq_of_mem hM hfM hfl] at hU
      rw [I.matchValW_eq_of_mem hM hgM hgr] at hW
      by_cases hfg : f'.edge = g'.edge
      · have hfg' : f' = g' := extEdgeMulti_left_inj hM'm hf'M' hg'M' (by rw [hfg])
        subst hfg'
        have hce : I.critWeight e = I.critWeight f'.edge := by have := hcm.1 rfl; omega
        obtain ⟨cand, hce_eq, hbU, hbW⟩ :=
          exists_multiCopy_blocking_parallel I s t f' hfl hgr hce hU hW
        rcases multiExtendedInstanceST_dominated hstab cand with
            ⟨f'', hf''M', hf''l, hord⟩ | ⟨g'', hg''M', hg''r, hord⟩
        · have hfeq : f'' = f' :=
            extEdgeMulti_left_inj hM'm hf''M' hf'M' (by rw [hf''l, hce_eq, hfl])
          subst hfeq
          exact multiBetterU_asymm hbU
            (hord.resolve_left fun heq ↦ heNotM (by simpa [hce_eq, heq] using hfM))
        · have hgeq : g'' = f' :=
            extEdgeMulti_right_inj hM'm hg''M' hf'M' (by rw [hg''r, hce_eq, hgr])
          subst hgeq
          exact multiBetterW_asymm hbW
            (hord.resolve_left fun heq ↦ heNotM (by simpa [hce_eq, heq] using hgM))
      · have hce : I.critWeight e = I.critWeight f'.edge + I.critWeight g'.edge := by
          have := hcm.2 hfg; omega
        obtain ⟨cand, hce_eq, hbU, hbW⟩ :=
          exists_multiCopy_blocking_pair I s t f' g' hfl hgr hce hU hW
        rcases multiExtendedInstanceST_dominated hstab cand with
            ⟨f'', hf''M', hf''l, hord⟩ | ⟨g'', hg''M', hg''r, hord⟩
        · have hfeq : f'' = f' :=
            extEdgeMulti_left_inj hM'm hf''M' hf'M' (by rw [hf''l, hce_eq, hfl])
          subst hfeq
          exact multiBetterU_asymm hbU
            (hord.resolve_left fun heq ↦ heNotM (by simpa [hce_eq, heq] using hfM))
        · have hgeq : g'' = g' :=
            extEdgeMulti_right_inj hM'm hg''M' hg'M' (by rw [hg''r, hce_eq, hgr])
          subst hgeq
          exact multiBetterW_asymm hbW
            (hord.resolve_left fun heq ↦ heNotM (by simpa [hce_eq, heq] using hgM))

/-- $\frac{3}{2}$-approximation for $k$-threshold stability (Remark 1 generalization of Claim 6):
for every $k$-threshold stable matching `N`, `2 * N.card ≤ 3 * I.multiApproxMatching.card`. -/
theorem two_mul_card_le_three_mul_multiApproxMatching [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k)
    {N : Finset E} (hN_stab : I.IsMultiThresholdStable N) :
    2 * N.card ≤ 3 * I.multiApproxMatching.card := by
  classical
  have hN_stab' := isMultiThresholdStable_iff.mp hN_stab
  have hN_crit := isCriticalMatching_iff.mp hN_stab'.1
  have hN := hN_crit.1
  have hM := I.multiApproxMatching_isMatching
  have hstab := I.multiApproxPreimage_isStrictStable
  have hM'm := (StrictMultigraphInstance.isStrictStable_iff.mp hstab).1
  set s := I.numCritU
  set t := I.numCritW
  set M' := I.multiApproxPreimage
  set M := I.multiApproxMatching
  apply two_mul_card_le_three_mul_of_no_three_edge_component hM hN
  · intro h _ hhNotM
    let cand : ExtEdgeMulti I s t := ⟨h, .a, trivial⟩
    rcases multiExtendedInstanceST_dominated hstab cand with
        ⟨f', hf'M', hf'l, _⟩ | ⟨g', hg'M', hg'r, _⟩
    · exact Or.inl (I.graph.coversU_iff.mpr
        ⟨f'.edge, Finset.mem_image_of_mem ExtEdgeMulti.edge hf'M', hf'l⟩)
    · exact Or.inr (I.graph.coversW_iff.mpr
        ⟨g'.edge, Finset.mem_image_of_mem ExtEdgeMulti.edge hg'M', hg'r⟩)
  · intro e heM heNotN f hfN hfNotM hfl hfrUncov g hgN hgNotM hgr hglUncov
    rcases Finset.mem_image.mp heM with ⟨e', he'M', rfl⟩
    have hbetU : multiBetterU I s t e' (bestMultiEdgeU I s t f) := by
      rcases multiExtendedInstanceST_dominated hstab (bestMultiEdgeU I s t f) with
          ⟨f'', hf''M', hf''l, hord⟩ | ⟨g'', hg''M', hg''r, _⟩
      · have hfeq : f'' = e' :=
          extEdgeMulti_left_inj hM'm hf''M' he'M'
            (hf''l.trans ((congrArg I.graph.left (bestMultiEdgeU_edge I s t f)).trans hfl))
        subst hfeq
        exact hord.resolve_left fun heq ↦ hfNotM (by simpa [heq] using heM)
      · exact absurd (I.graph.coversW_iff.mpr
          ⟨g''.edge, Finset.mem_image_of_mem ExtEdgeMulti.edge hg''M', by simpa using hg''r⟩)
          hfrUncov
    have hbetW : multiBetterW I s t e' (bestMultiEdgeW I s t g) := by
      rcases multiExtendedInstanceST_dominated hstab (bestMultiEdgeW I s t g) with
          ⟨f'', hf''M', hf''l, _⟩ | ⟨g'', hg''M', hg''r, hord⟩
      · exact absurd (I.graph.coversU_iff.mpr
          ⟨f''.edge, Finset.mem_image_of_mem ExtEdgeMulti.edge hf''M', by simpa using hf''l⟩)
          hglUncov
      · have hgeq : g'' = e' :=
          extEdgeMulti_right_inj hM'm hg''M' he'M'
            (hg''r.trans ((congrArg I.graph.right (bestMultiEdgeW_edge I s t g)).trans hgr))
        subst hgeq
        exact hord.resolve_left fun heq ↦ hgNotM (by simpa [heq] using heM)
    have hfg : f ≠ g := fun h ↦
      hfrUncov (I.graph.coversW_iff.mpr ⟨e'.edge, heM, h ▸ hgr.symm⟩)
    have hmU_N : I.graph.matchEdgeU N (I.graph.left e'.edge) = some f :=
      (I.graph.matchEdgeU_eq_some_iff hN).mpr ⟨hfN, hfl⟩
    have hmW_N : I.graph.matchEdgeW N (I.graph.right e'.edge) = some g :=
      (I.graph.matchEdgeW_eq_some_iff hN).mpr ⟨hgN, hgr⟩
    have hcm := critCount_swapMatch_eq I hN heNotN
    simp only [hmU_N, hmW_N] at hcm
    have hcm2 := hcm.2 hfg
    have hcrit_le : I.critWeight e'.edge ≤ I.critWeight f + I.critWeight g := by
      have := hN_crit.2 _ (hN.swapMatch e'.edge)
      omega
    obtain ⟨hcrit_eq, r, hU_imp, hW_imp⟩ :=
      multi_three_halves_blocking I s t e' hfl hgr hcrit_le hbetU hbetW
    have hswapN_crit : I.IsCriticalMatching (I.graph.swapMatch N e'.edge) := by
      rw [isCriticalMatching_iff]
      refine ⟨hN.swapMatch e'.edge, fun K hK ↦ ?_⟩
      have := hN_crit.2 K hK
      omega
    refine hN_stab'.2 e'.edge (multiThresholdBlocks_iff.mpr ⟨heNotN, hswapN_crit, r, ?_, ?_⟩)
    · rwa [I.matchValU_eq_of_mem hN hfN hfl]
    · rwa [I.matchValW_eq_of_mem hN hgN hgr]

/-- **Remark 1 ($k$-threshold $\frac{3}{2}$-approximation, `arXiv:2304.02558`,
`main.tex:391-394`)**: For any $k$-threshold critical-edge SMTI instance `I`,
`I.multiApproxMatching` is critical, $k$-threshold stable, satisfies
`2 * N.card ≤ 3 * I.multiApproxMatching.card` for every $k$-threshold stable matching `N`, and runs
in at most `(6 * k + numCritU + numCritW + 8) * |E|` Gale–Shapley proposal steps
(`O((k + s + t) |E|)`). -/
theorem theorem_multiThreshold_three_halves_approx [Fintype U] [Fintype W] [Fintype E]
    (I : MultiThresholdInstance U W E k) :
    I.IsCriticalMatching I.multiApproxMatching ∧
    I.IsMultiThresholdStable I.multiApproxMatching ∧
    (∀ N : Finset E, I.IsMultiThresholdStable N → 2 * N.card ≤ 3 * I.multiApproxMatching.card) ∧
    I.multiApproxSteps ≤ (6 * k + I.numCritU + I.numCritW + 8) * Fintype.card E :=
  ⟨I.multiApproxMatching_isCritical,
   I.multiApproxMatching_isMultiThresholdStable,
   fun _ hN ↦ I.two_mul_card_le_three_mul_multiApproxMatching hN,
   I.multiApproxSteps_le⟩

end MultiThresholdInstance

namespace GammaSumInstance

variable {U W E : Type*}

/-- Output matching of the Remark 1 $\frac{3}{2}$-approximation algorithm for $\gamma$-sum
stability, obtained via `gammaSumToMultiThreshold` and `multiApproxMatching`. -/
noncomputable def gammaSumApproxMatching [Fintype U] [Fintype W] [Fintype E]
    (I : GammaSumInstance U W E) : Finset E :=
  I.gammaSumToMultiThreshold.multiApproxMatching

/-- **Remark 1 ($\gamma$-sum stability $\frac{3}{2}$-approximation, `arXiv:2304.02558`,
`main.tex:392-394`)**: For any $\gamma$-sum instance `I`, `I.gammaSumApproxMatching` is critical,
$\gamma$-sum stable, and satisfies `2 * N.card ≤ 3 * I.gammaSumApproxMatching.card` for every
$\gamma$-sum stable matching `N`, using `k = I.gammaSumK ≤ 2 * |E| + 3` threshold copies. -/
theorem theorem_gammaSum_three_halves_approx [Fintype U] [Fintype W] [Fintype E]
    (I : GammaSumInstance U W E) :
    I.IsCriticalMatching I.gammaSumApproxMatching ∧
    I.IsGammaSumStable I.gammaSumApproxMatching ∧
    (∀ N : Finset E, I.IsGammaSumStable N → 2 * N.card ≤ 3 * I.gammaSumApproxMatching.card) ∧
    I.gammaSumK ≤ 2 * Fintype.card E + 3 := by
  have hmain := I.gammaSumToMultiThreshold.theorem_multiThreshold_three_halves_approx
  have hstab : I.IsGammaSumStable I.gammaSumApproxMatching :=
    (I.isGammaSumStable_iff_isMultiThresholdStable _).mpr hmain.2.1
  refine ⟨(isGammaSumStable_iff.mp hstab).1, hstab,
    fun N hN ↦ hmain.2.2.1 N ((I.isGammaSumStable_iff_isMultiThresholdStable N).mp hN),
    I.gammaSumK_le⟩

end GammaSumInstance

end Papers.arxiv_2304_02558

end

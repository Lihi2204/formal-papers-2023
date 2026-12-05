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

public import Papers.arxiv_2304_02558.Defs
public import Papers.arxiv_2304_02558.GaleShapley
public import Papers.arxiv_2304_02558.CopyOrder

import Papers.arxiv_2304_02558.CopyBlocking
import Papers.arxiv_2304_02558.Combinatorics
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# General One-to-One Max-$c\gamma$-SMTI (`arXiv:2304.02558`, Section 3.2)

This module formalizes Section 3.2 of Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a
Wide Range of Max-SMTI Problems* (`arXiv:2304.02558`), covering one-to-one matchings with an
arbitrary subset of critical edges $E_c \subseteq E$.

Note that our formalization does not require the WLOG assumption of `main.tex:295` ("every edge
$e \in E_c$ has at least one critical endpoint"): `GenCopy.valid` automatically restricts critical
copies to effectively critical edges, so Theorem 2 holds unconditionally for arbitrary
`I.critEdge : Set E`.

## Main definitions

- `genExtendedInstanceST`, `genExtendedInstance`: the extended strict-preference instance $I'$
  with $s = |U \cap C|$ and $t = |W \cap C|$.
- `genPreimageMatching`, `genApproxMatching`, `genApproxSteps`: the Gale-Shapley output $M'$ in
  $I'$, its projection $M$ to $I$, and its proposal step count.

## Main results

- `genApproxSteps_le`: the algorithm executes at most $(s + t + 20) |E|$ Gale-Shapley steps.
- `genApproxMatching_isCritical` (Claim 4, `main.tex:328-330`): $M$ is critical.
- `genApproxMatching_isCGStable` (Claim 5, `main.tex:341-343`): $M$ is $c\gamma$-stable.
- `two_mul_card_le_three_mul_genApproxMatching` (Claim 6, `main.tex:363-365`): for any
  $c\gamma$-stable (hence any $c\gamma$-min stable) matching $N$, $2 |N| \le 3 |M|$.
- `theorem_general_three_halves_approx` (Theorem 2, `main.tex:321-323`): combined
  $\frac{3}{2}$-approximation and $\mathcal{O}((s + t) |E|)$ step-count guarantee for general
  $\textsc{Max-}c\gamma\textsc{-smti}$.
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-! ### 1. Extended Strict-Preference Instance and Algorithm Output -/

section ExtendedInstance

/-- Parameterized extended strict-preference instance $I'_{s,t}$ on `ExtEdgeGen I s t`. -/
noncomputable def genExtendedInstanceST {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    StrictMultigraphInstance U W (ExtEdgeGen I s t) where
  graph := ExtEdgeGen.graph I s t
  betterU := genBetterU I s t
  betterW := genBetterW I s t
  betterU_irrefl := genBetterU_irrefl I s t
  betterU_trans := genBetterU_trans
  betterU_total := fun _ hne ↦ genBetterU_total hne
  betterW_irrefl := genBetterW_irrefl I s t
  betterW_trans := genBetterW_trans
  betterW_total := fun _ hne ↦ genBetterW_total hne

/-- The extended strict-preference instance $I'$ of Section 3.2 with $s = |U \cap C|$ and
$t = |W \cap C|$. -/
noncomputable def genExtendedInstance {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    StrictMultigraphInstance U W (ExtEdgeGen I (numCritU I) (numCritW I)) :=
  genExtendedInstanceST I (numCritU I) (numCritW I)

/-- Preimage matching $M'$ returned by Gale-Shapley on `genExtendedInstance I`. -/
noncomputable def genPreimageMatching {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    Finset (ExtEdgeGen I (numCritU I) (numCritW I)) :=
  (genExtendedInstance I).gsMatching

/-- Output matching $M$ in $I$, obtained by projecting $M'$ to original edges (`main.tex:325`). -/
noncomputable def genApproxMatching {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) : Finset E := by
  classical
  exact (genPreimageMatching I).image ExtEdgeGen.edge

/-- Number of Gale-Shapley proposal steps executed on `genExtendedInstance I`. -/
noncomputable def genApproxSteps {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) : ℕ :=
  (genExtendedInstance I).gsSteps

/-- Projection of a matching in `ExtEdgeGen.graph I s t` is a matching in `I.graph`. -/
private theorem image_edge_isMatching {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I s t)} (hM' : (ExtEdgeGen.graph I s t).IsMatching M') :
    I.graph.IsMatching (by classical exact M'.image ExtEdgeGen.edge) := by
  classical
  rw [BipartiteMultigraph.isMatching_iff]
  refine ⟨?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ heq
    rcases Finset.mem_image.mp h₁ with ⟨e₁', he₁'M', rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨e₂', he₂'M', rfl⟩
    have hl : (ExtEdgeGen.graph I s t).left e₁' = (ExtEdgeGen.graph I s t).left e₂' := by
      simpa only [ExtEdgeGen.graph_left] using heq
    exact congrArg ExtEdgeGen.edge (hM'.left_inj he₁'M' he₂'M' hl)
  · intro e₁ h₁ e₂ h₂ heq
    rcases Finset.mem_image.mp h₁ with ⟨e₁', he₁'M', rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨e₂', he₂'M', rfl⟩
    have hr : (ExtEdgeGen.graph I s t).right e₁' = (ExtEdgeGen.graph I s t).right e₂' := by
      simpa only [ExtEdgeGen.graph_right] using heq
    exact congrArg ExtEdgeGen.edge (hM'.right_inj he₁'M' he₂'M' hr)

/-- Unpacked domination lemma for strict stability in `genExtendedInstanceST`. -/
private lemma genExtendedInstanceST_dominated {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {M' : Finset (ExtEdgeGen I s t)}
    (hM' : (genExtendedInstanceST I s t).IsStrictStable M')
    {e : ExtEdgeGen I s t} (he : e ∉ M') :
    (∃ f ∈ M', I.graph.left f.edge = I.graph.left e.edge ∧ genBetterU I s t f e) ∨
      (∃ g ∈ M', I.graph.right g.edge = I.graph.right e.edge ∧ genBetterW I s t g e) := by
  rcases hM'.dominated he with ⟨f, hf, hfl, hbu⟩ | ⟨g, hg, hgr, hbw⟩
  · exact Or.inl ⟨f, hf,
      by simpa only [genExtendedInstanceST, ExtEdgeGen.graph_left] using hfl, hbu⟩
  · exact Or.inr ⟨g, hg,
      by simpa only [genExtendedInstanceST, ExtEdgeGen.graph_right] using hgr, hbw⟩

/-- Left injectivity on `M'` stated directly on `I.graph.left`. -/
private lemma extEdgeGen_left_inj {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I s t)} (hM' : (ExtEdgeGen.graph I s t).IsMatching M')
    {a b : ExtEdgeGen I s t} (ha : a ∈ M') (hb : b ∈ M')
    (h : I.graph.left a.edge = I.graph.left b.edge) : a = b :=
  hM'.left_inj ha hb (by simpa only [ExtEdgeGen.graph_left] using h)

/-- Right injectivity on `M'` stated directly on `I.graph.right`. -/
private lemma extEdgeGen_right_inj {U W E : Type*} {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I s t)} (hM' : (ExtEdgeGen.graph I s t).IsMatching M')
    {a b : ExtEdgeGen I s t} (ha : a ∈ M') (hb : b ∈ M')
    (h : I.graph.right a.edge = I.graph.right b.edge) : a = b :=
  hM'.right_inj ha hb (by simpa only [ExtEdgeGen.graph_right] using h)

/-- The projected matching $M$ is a valid matching in `I.graph`. -/
theorem genApproxMatching_isMatching {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    I.graph.IsMatching (genApproxMatching I) := by
  have h : (ExtEdgeGen.graph I (numCritU I) (numCritW I)).IsMatching (genPreimageMatching I) :=
    (genExtendedInstance I).gsMatching_isMatching
  exact image_edge_isMatching h

/-- Running-time step bound: `genApproxSteps I ≤ (s + t + 20) * |E|` (`main.tex:385`). -/
theorem genApproxSteps_le {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    genApproxSteps I ≤ (numCritU I + numCritW I + 20) * Fintype.card E :=
  ((genExtendedInstance I).gsSteps_le_card).trans (ExtEdgeGen.card_le I (numCritU I) (numCritW I))

/-- Exact $U \leftrightarrow W$ duality of strict stability in `genExtendedInstanceST`. -/
private theorem isStrictStable_image_swap {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I s t)}
    (hM' : (genExtendedInstanceST I s t).IsStrictStable M') :
    (genExtendedInstanceST I.swap t s).IsStrictStable (by
      classical exact M'.image ExtEdgeGen.swap) := by
  classical
  have hM'm : (ExtEdgeGen.graph I s t).IsMatching M' :=
    (StrictMultigraphInstance.isStrictStable_iff.mp hM').1
  rw [StrictMultigraphInstance.isStrictStable_iff]
  refine ⟨?_, ?_⟩
  · rw [BipartiteMultigraph.isMatching_iff]
    refine ⟨?_, ?_⟩
    · intro e₁ h₁ e₂ h₂ heq
      rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
      simp only [genExtendedInstanceST, ExtEdgeGen.graph_left, ExtEdgeGen.swap_edge,
        MaxCGSMTIInstance.swap_left] at heq
      exact congrArg ExtEdgeGen.swap (extEdgeGen_right_inj hM'm ha₁ ha₂ heq)
    · intro e₁ h₁ e₂ h₂ heq
      rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
      simp only [genExtendedInstanceST, ExtEdgeGen.graph_right, ExtEdgeGen.swap_edge,
        MaxCGSMTIInstance.swap_right] at heq
      exact congrArg ExtEdgeGen.swap (extEdgeGen_left_inj hM'm ha₁ ha₂ heq)
  · intro c hblk
    rw [StrictMultigraphInstance.strictBlocks_iff] at hblk
    rcases hblk with ⟨hc, hblkU, hblkW⟩
    have hcs : c.swap ∉ M' := by
      intro hm
      have hmem : c.swap.swap ∈ M'.image ExtEdgeGen.swap := Finset.mem_image_of_mem _ hm
      have hss : c.swap.swap = c := ExtEdgeGen.swap_swap c
      exact hc (hss ▸ hmem)
    rcases genExtendedInstanceST_dominated hM' hcs with ⟨h', hh', hhl, hbu⟩ | ⟨h', hh', hhr, hbw⟩
    · have hhr' : (genExtendedInstanceST I.swap t s).graph.right h'.swap =
          (genExtendedInstanceST I.swap t s).graph.right c := by
        simp only [genExtendedInstanceST, ExtEdgeGen.graph_right, ExtEdgeGen.swap_edge,
          MaxCGSMTIInstance.swap_right]
        exact hhl
      have hbetW : genBetterW I.swap t s h'.swap c :=
        (genBetterW_iff_swap I.swap t s h'.swap c).mpr (by rw [ExtEdgeGen.swap_swap]; exact hbu)
      exact genBetterW_asymm hbetW (hblkW h'.swap (Finset.mem_image_of_mem _ hh') hhr')
    · have hhl' : (genExtendedInstanceST I.swap t s).graph.left h'.swap =
          (genExtendedInstanceST I.swap t s).graph.left c := by
        simp only [genExtendedInstanceST, ExtEdgeGen.graph_left, ExtEdgeGen.swap_edge,
          MaxCGSMTIInstance.swap_left]
        exact hhr
      have hbetU : genBetterU I.swap t s h'.swap c :=
        (genBetterU_iff_swap I.swap t s h'.swap c).mpr (by rw [ExtEdgeGen.swap_swap]; exact hbw)
      exact genBetterU_asymm hbetU (hblkU h'.swap (Finset.mem_image_of_mem _ hh') hhl')

/-! ### 2. Claim 4: Criticality (`main.tex:328-339`) -/

/-- One-sided criticality: if `M'` is strictly stable in `genExtendedInstanceST I s t` with
`numCritU I ≤ s`, then its projection `M` covers at least as many critical $U$-vertices (via
critical edges) as any matching `N`. -/
private theorem coveredCritU_ncard_le_of_strictStable {U W E : Type*}
    [Fintype U] [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) (hs : numCritU I ≤ s)
    {M' : Finset (ExtEdgeGen I s t)}
    (hM'st : (genExtendedInstanceST I s t).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) :
    (I.coveredCritU N).ncard ≤
      (I.coveredCritU (by classical exact M'.image ExtEdgeGen.edge)).ncard := by
  classical
  set M : Finset E := M'.image ExtEdgeGen.edge
  have hM'm : (ExtEdgeGen.graph I s t).IsMatching M' :=
    (StrictMultigraphInstance.isStrictStable_iff.mp hM'st).1
  have hM : I.graph.IsMatching M := image_edge_isMatching hM'm
  let Mc : Finset E := M.filter (· ∈ I.critEdge)
  let Nc : Finset E := N.filter (· ∈ I.critEdge)
  let A : Finset E := (Nc \ Mc).filter (fun e ↦ I.graph.left e ∈ I.critU)
  let B : Finset E := (Mc \ Nc).filter (fun f ↦ I.graph.left f ∈ I.critU)
  -- Express `(coveredCritU K).ncard` via filtered critical edges.
  have hcov_card : ∀ {K : Finset E}, I.graph.IsMatching K →
      (I.coveredCritU K).ncard =
        ((K.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.left e ∈ I.critU)).card := by
    intro K hK
    let KU : Finset E := (K.filter (· ∈ I.critEdge)).filter (fun e ↦ I.graph.left e ∈ I.critU)
    have himg : I.coveredCritU K = (KU.image I.graph.left : Set U) := by
      ext u
      simp only [MaxCGSMTIInstance.mem_coveredCritU_iff, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter, KU]
      constructor
      · rintro ⟨hu, e, heK, hec, rfl⟩
        exact ⟨e, ⟨⟨heK, hec⟩, hu⟩, rfl⟩
      · rintro ⟨e, ⟨⟨heK, hec⟩, hu⟩, rfl⟩
        exact ⟨hu, e, heK, hec, rfl⟩
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro e₁ h₁ e₂ h₂ heq
    exact hK.left_inj (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 heq
  -- Reduce `(coveredCritU N).ncard ≤ (coveredCritU M).ncard` to `A.card ≤ B.card`.
  suffices hAB : A.card ≤ B.card by
    rw [hcov_card hN, hcov_card hM]
    let C : Finset E := (Nc ∩ Mc).filter (fun e ↦ I.graph.left e ∈ I.critU)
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
  -- Bound `B.card ≤ s`.
  have hB_le_s : B.card ≤ s := by
    have hinj : Set.InjOn I.graph.left B := fun b₁ hb₁ b₂ hb₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₁).1).1).1
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₂).1).1).1
      exact hM.left_inj h1 h2 heq
    have hsub : B.image I.graph.left ⊆ Finset.univ.filter (· ∈ I.critU) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    calc
      B.card = (B.image I.graph.left).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (· ∈ I.critU)).card := Finset.card_le_card hsub
      _ = numCritU I := (numCritU_eq_card I).symm
      _ ≤ s := hs
  -- Define alternating partial injections `F : Nc \ Mc → Option (Mc \ Nc)` (by shared right)
  -- and `G : Mc \ Nc → Option (Nc \ Mc)` (by shared left).
  let F : E → Option E := fun e ↦
    if h : e ∈ Nc \ Mc ∧ ∃ f ∈ Mc \ Nc, I.graph.right f = I.graph.right e then
      some h.2.choose
    else none
  let G : E → Option E := fun f ↦
    if h : f ∈ Mc \ Nc ∧ ∃ e ∈ Nc \ Mc, I.graph.left e = I.graph.left f then
      some h.2.choose
    else none
  have hF_of : ∀ {e f}, e ∈ Nc \ Mc → f ∈ Mc \ Nc → I.graph.right f = I.graph.right e →
      F e = some f := by
    intro e f he hf hfr
    have hex : e ∈ Nc \ Mc ∧ ∃ f₀ ∈ Mc \ Nc, I.graph.right f₀ = I.graph.right e := ⟨he, f, hf, hfr⟩
    dsimp only [F]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (hM.right_inj
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hex.2.choose_spec.1).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1
      (hex.2.choose_spec.2.trans hfr.symm))
  have hG_of : ∀ {f e}, f ∈ Mc \ Nc → e ∈ Nc \ Mc → I.graph.left e = I.graph.left f →
      G f = some e := by
    intro f e hf he hel
    have hex : f ∈ Mc \ Nc ∧ ∃ e₀ ∈ Nc \ Mc, I.graph.left e₀ = I.graph.left f := ⟨hf, e, he, hel⟩
    dsimp only [G]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (hN.left_inj
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hex.2.choose_spec.1).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
      (hex.2.choose_spec.2.trans hel.symm))
  have hFinj : ∀ {a₁ a₂ b}, F a₁ = some b → F a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b h₁ h₂
    dsimp only [F] at h₁ h₂
    split_ifs at h₁ with hc₁
    split_ifs at h₂ with hc₂
    have hb₁ : hc₁.2.choose = b := Option.some.inj h₁
    have hb₂ : hc₂.2.choose = b := Option.some.inj h₂
    have hr₁ := hc₁.2.choose_spec.2; rw [hb₁] at hr₁
    have hr₂ := hc₂.2.choose_spec.2; rw [hb₂] at hr₂
    exact hN.right_inj
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc₁.1).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc₂.1).1).1
      (hr₁.symm.trans hr₂)
  have hGinj : ∀ {b₁ b₂ a}, G b₁ = some a → G b₂ = some a → b₁ = b₂ := by
    intro b₁ b₂ a h₁ h₂
    dsimp only [G] at h₁ h₂
    split_ifs at h₁ with hc₁
    split_ifs at h₂ with hc₂
    have ha₁ : hc₁.2.choose = a := Option.some.inj h₁
    have ha₂ : hc₂.2.choose = a := Option.some.inj h₂
    have hl₁ := hc₁.2.choose_spec.2; rw [ha₁] at hl₁
    have hl₂ := hc₂.2.choose_spec.2; rw [ha₂] at hl₂
    exact hM.left_inj
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc₁.1).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc₂.1).1).1
      (hl₁.symm.trans hl₂)
  have hGmem : ∀ {b a}, G b = some a → (b ∈ B ↔ a ∈ A) := by
    intro b a hG
    dsimp only [G] at hG
    split_ifs at hG with hc
    have ha : hc.2.choose = a := Option.some.inj hG
    have ha_sdiff := hc.2.choose_spec.1; rw [ha] at ha_sdiff
    have hal := hc.2.choose_spec.2; rw [ha] at hal
    simp only [A, B, Finset.mem_filter, hc.1, ha_sdiff, hal, true_and]
  -- Chain invariant `P k b`: `b` is matched in `M'` via a `z j` copy with `j ≤ k + 3`.
  let P : ℕ → E → Prop := fun k b ↦
    ∃ b' ∈ M', b'.edge = b ∧ ∃ j : Fin (s + 7), b'.copy = .z j ∧ j.1 ≤ k + 3
  apply card_le_of_alternating_chain F G hFinj hGinj hGmem P
  · -- Base case: `a ∈ A` outside `im G` is not covered by `Mc`, so `z 3(a)` forces `b' = z j`.
    intro a ha hroot
    have ha_sdiff := (Finset.mem_filter.mp ha).1
    have ha_u : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp ha).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_N : a ∈ N := (Finset.mem_filter.mp ha_Nc).1
    have ha_crit : a ∈ I.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    let cand : ExtEdgeGen I s t := ⟨a, .z ⟨3, by omega⟩, ⟨ha_crit, ha_u⟩⟩
    have hcand_notM' : cand ∉ M' := fun h ↦ ha_notM (Finset.mem_image_of_mem ExtEdgeGen.edge h)
    rcases genExtendedInstanceST_dominated hM'st hcand_notM' with
      ⟨h', hh'M', hhl, hbetU⟩ | ⟨b', hb'M', hbr, hbetW⟩
    · -- Left endpoint `left a` cannot be covered by any edge in `Mc`, so `h'` is non-critical.
      have hh'_notCrit : h'.edge ∉ I.critEdge := by
        intro hh'_c
        have hh'_Mc : h'.edge ∈ Mc :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ExtEdgeGen.edge hh'M', hh'_c⟩
        have hh'_notNc : h'.edge ∉ Nc := by
          intro hh'_Nc
          have heq : h'.edge = a := hN.left_inj (Finset.mem_filter.mp hh'_Nc).1 ha_N hhl
          exact ha_notMc (heq ▸ hh'_Mc)
        have hh'_B : h'.edge ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh'_Mc, hh'_notNc⟩, hhl.symm ▸ ha_u⟩
        exact hroot h'.edge hh'_B
          (hG_of (Finset.mem_sdiff.mpr ⟨hh'_Mc, hh'_notNc⟩) ha_sdiff hhl.symm)
      have hh'_notEff : ¬ I.IsEffCritEdge h'.edge := by
        rw [MaxCGSMTIInstance.isEffCritEdge_iff]; exact fun h ↦ hh'_notCrit h.1
      have hbet' := genBetterU_z_of_nonCrit cand h' (j := ⟨3, by omega⟩) rfl (by simp)
        (by dsimp; omega) (GenCopy.not_effCrit_copy_cases h'.valid hh'_notEff)
      exact absurd hbet' (genBetterU_asymm hbetU)
    · rcases genBetterW_z_elim (e' := cand) (f' := b') (k := ⟨3, by omega⟩) rfl (by simp)
        (by dsimp; omega) hbetW with ⟨j, hbc, hjle⟩
      have hval := b'.valid; rw [hbc] at hval
      have hb_Mc : b'.edge ∈ Mc :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ExtEdgeGen.edge hb'M', hval.1⟩
      have hb_notNc : b'.edge ∉ Nc := by
        intro hb_Nc
        have heq : b'.edge = a := hN.right_inj (Finset.mem_filter.mp hb_Nc).1 ha_N hbr
        exact ha_notMc (heq ▸ hb_Mc)
      have hb_sdiff : b'.edge ∈ Mc \ Nc := Finset.mem_sdiff.mpr ⟨hb_Mc, hb_notNc⟩
      have hb_B : b'.edge ∈ B := Finset.mem_filter.mpr ⟨hb_sdiff, hval.2⟩
      exact ⟨b'.edge, hb_B, hF_of ha_sdiff hb_sdiff hbr, b', hb'M', rfl, j, hbc, hjle⟩
  · -- Inductive step: `b ∈ B` matched as `z j` (`j ≤ k + 3`), `G b = some a`, use `z (k + 4)(a)`.
    intro k hk b _ a ha hPb hG
    have hk_lt_s : k < s := lt_of_lt_of_le hk hB_le_s
    rcases hPb with ⟨b', hb'M', hb'e, j, hbc, hjle⟩
    have ha_sdiff := (Finset.mem_filter.mp ha).1
    have ha_u : I.graph.left a ∈ I.critU := (Finset.mem_filter.mp ha).2
    have ha_Nc := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_notMc := (Finset.mem_sdiff.mp ha_sdiff).2
    have ha_N : a ∈ N := (Finset.mem_filter.mp ha_Nc).1
    have ha_crit : a ∈ I.critEdge := (Finset.mem_filter.mp ha_Nc).2
    have ha_notM : a ∉ M := fun h ↦ ha_notMc (Finset.mem_filter.mpr ⟨h, ha_crit⟩)
    have hal : I.graph.left a = I.graph.left b := by
      dsimp only [G] at hG
      split_ifs at hG with hc
      have heq : hc.2.choose = a := Option.some.inj hG
      exact heq ▸ hc.2.choose_spec.2
    let ck : Fin (s + 7) := ⟨k + 4, by omega⟩
    have hck : ck.1 = k + 4 := rfl
    let cand : ExtEdgeGen I s t := ⟨a, .z ck, ⟨ha_crit, ha_u⟩⟩
    have hcand_notM' : cand ∉ M' := fun h ↦ ha_notM (Finset.mem_image_of_mem ExtEdgeGen.edge h)
    rcases genExtendedInstanceST_dominated hM'st hcand_notM' with
      ⟨h', hh'M', hhl, hbetU⟩ | ⟨b'', hb''M', hbr, hbetW⟩
    · have hh'b' : h' = b' := extEdgeGen_left_inj hM'm hh'M' hb'M'
        (hhl.trans (hal.trans (congrArg I.graph.left hb'e.symm)))
      have hbet' := genBetterU_z_of_lt cand b' (j := j) (k := ck)
        rfl hbc (by omega) (by omega) (by omega)
      exact absurd hbet' (genBetterU_asymm (hh'b' ▸ hbetU))
    · rcases genBetterW_z_elim (e' := cand) (f' := b'') (k := ck) rfl (by omega) (by omega)
        hbetW with ⟨j', hbc', hj'le⟩
      have hval := b''.valid; rw [hbc'] at hval
      have hb_Mc : b''.edge ∈ Mc :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ExtEdgeGen.edge hb''M', hval.1⟩
      have hb_notNc : b''.edge ∉ Nc := by
        intro hb_Nc
        have heq : b''.edge = a := hN.right_inj (Finset.mem_filter.mp hb_Nc).1 ha_N hbr
        exact ha_notMc (heq ▸ hb_Mc)
      have hb_sdiff : b''.edge ∈ Mc \ Nc := Finset.mem_sdiff.mpr ⟨hb_Mc, hb_notNc⟩
      have hb_B : b''.edge ∈ B := Finset.mem_filter.mpr ⟨hb_sdiff, hval.2⟩
      exact ⟨b''.edge, hb_B, hF_of ha_sdiff hb_sdiff hbr, b'', hb''M', rfl, j', hbc', by omega⟩

/-- **Claim 4 (`arXiv:2304.02558`, `main.tex:328-330`)**: The projected matching
`genApproxMatching I` is critical. -/
theorem genApproxMatching_isCritical {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    I.IsCriticalMatching (genApproxMatching I) := by
  classical
  rw [MaxCGSMTIInstance.isCriticalMatching_iff]
  refine ⟨genApproxMatching_isMatching I, fun N hN ↦ ?_⟩
  rw [I.critCount_eq_coveredCrit_card hN,
    I.critCount_eq_coveredCrit_card (genApproxMatching_isMatching I)]
  have hU : (I.coveredCritU N).ncard ≤ (I.coveredCritU (genApproxMatching I)).ncard :=
    coveredCritU_ncard_le_of_strictStable I (numCritU I) (numCritW I) le_rfl
      (genExtendedInstance I).gsMatching_isStrictStable hN
  have hW : (I.coveredCritW N).ncard ≤ (I.coveredCritW (genApproxMatching I)).ncard := by
    have hnum_swap : numCritU I.swap = numCritW I := by
      rw [numCritU_eq_card, numCritW_eq_card]; rfl
    have hM'swap := isStrictStable_image_swap (genExtendedInstance I).gsMatching_isStrictStable
    have hNswap : I.swap.graph.IsMatching N := by
      rw [BipartiteMultigraph.isMatching_iff] at hN ⊢
      exact ⟨hN.2, hN.1⟩
    have himg : ((genPreimageMatching I).image ExtEdgeGen.swap).image ExtEdgeGen.edge =
        genApproxMatching I := by
      ext e
      simp only [genApproxMatching, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.swap, ⟨x, hx, rfl⟩, rfl⟩
    have h1 := coveredCritU_ncard_le_of_strictStable I.swap (numCritW I) (numCritU I)
      (le_of_eq hnum_swap) hM'swap hNswap
    change (I.swap.coveredCritU N).ncard ≤
      (I.swap.coveredCritU
        (((genPreimageMatching I).image ExtEdgeGen.swap).image ExtEdgeGen.edge)).ncard at h1
    rw [himg] at h1
    have hcov_eq : ∀ K : Finset E, I.swap.coveredCritU K = I.coveredCritW K := fun K ↦ by
      ext w
      simp only [MaxCGSMTIInstance.mem_coveredCritU_iff, MaxCGSMTIInstance.mem_coveredCritW_iff,
        MaxCGSMTIInstance.swap_critU, MaxCGSMTIInstance.swap_critEdge, MaxCGSMTIInstance.swap_left]
    simpa only [hcov_eq] using h1
  omega

/-! ### 3. Claim 5: $c\gamma$-Stability (`main.tex:341-361`) -/

/-- **Claim 5 (`arXiv:2304.02558`, `main.tex:341-343`)**: The projected matching
`genApproxMatching I` is $c\gamma$-stable. -/
theorem genApproxMatching_isCGStable {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    I.IsCGStable (genApproxMatching I) := by
  classical
  have hcrit := genApproxMatching_isCritical I
  have hcrit' := I.isCriticalMatching_iff.mp hcrit
  have hM := hcrit'.1
  have hM'st := (genExtendedInstance I).gsMatching_isStrictStable
  have hM'm : (ExtEdgeGen.graph I (numCritU I) (numCritW I)).IsMatching (genPreimageMatching I) :=
    (StrictMultigraphInstance.isStrictStable_iff.mp hM'st).1
  set M' := genPreimageMatching I
  set M := genApproxMatching I
  rw [MaxCGSMTIInstance.isCGStable_iff]
  refine ⟨hcrit, fun e hb ↦ ?_⟩
  have hblk := I.blocks_iff.mp (hb.blocks hM)
  have hb' := I.cgBlocks_iff.mp hb
  have heNotM : e ∉ M := hblk.1
  have hswapCrit := I.isCriticalMatching_iff.mp hb'.1
  have hswap_eq : I.critCount (I.graph.swapMatch M e) = I.critCount M :=
    le_antisymm (hcrit'.2 _ (hM.swapMatch e)) (hswapCrit.2 M hM)
  have hNotMemM' : ∀ c : ExtEdgeGen I (numCritU I) (numCritW I), c.edge = e → c ∉ M' :=
    fun c hce hcM' ↦ heNotM (hce ▸ Finset.mem_image_of_mem ExtEdgeGen.edge hcM')
  by_cases hcovU : I.graph.CoversU M (I.graph.left e)
  · by_cases hcovW : I.graph.CoversW M (I.graph.right e)
    · -- Both endpoints covered in `M`: `f = M(u)`, `g = M(w)`.
      rcases I.graph.coversU_iff.mp hcovU with ⟨f, hfM, hfl⟩
      rcases I.graph.coversW_iff.mp hcovW with ⟨g, hgM, hgr⟩
      rcases Finset.mem_image.mp hfM with ⟨f', hf'M', hf'e⟩
      rcases Finset.mem_image.mp hgM with ⟨g', hg'M', hg'e⟩
      have hvalU : I.matchValU M (I.graph.left e) = I.prefU f := by
        rw [← hfl]; exact I.matchValU_eq_of_mem hM hfM
      have hvalW : I.matchValW M (I.graph.right e) = I.prefW g := by
        rw [← hgr]; exact I.matchValW_eq_of_mem hM hgM
      have hineq :
          (I.gammaU e ≤ I.prefU e - I.prefU f ∧ I.deltaW e ≤ I.prefW e - I.prefW g) ∨
          (I.deltaU e ≤ I.prefU e - I.prefU f ∧ I.gammaW e ≤ I.prefW e - I.prefW g) := by
        simpa [hvalU, hvalW] using hb'.2
      by_cases hfg : f = g
      · -- Parallel edge case `f = g` (`f' = g'`).
        subst hfg
        have hef : e ≠ f := fun h ↦ heNotM (h ▸ hfM)
        have hce : I.critWeight e = I.critWeight f := by
          have h := I.critCount_swapMatch_of_parallel hM hfM hfl hgr hef
          omega
        rcases exists_genCopy_blocking_parallel I (numCritU I) (numCritW I) f' hf'e hfl hgr hce
            hineq with ⟨cand, hce_eq, hbU, hbW⟩
        rcases genExtendedInstanceST_dominated hM'st (hNotMemM' cand hce_eq) with
          ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
        · have hh'f' : h' = f' := extEdgeGen_left_inj hM'm hh'M' hf'M'
            (hhl.trans ((congrArg I.graph.left hce_eq).trans
              (hfl.symm.trans (congrArg I.graph.left hf'e.symm))))
          exact genBetterU_asymm hbU (hh'f' ▸ hbetU)
        · have hh'f' : h' = f' := extEdgeGen_right_inj hM'm hh'M' hf'M'
            (hhr.trans ((congrArg I.graph.right hce_eq).trans
              (hgr.symm.trans (congrArg I.graph.right hf'e.symm))))
          exact genBetterW_asymm hbW (hh'f' ▸ hbetW)
      · -- Distinct edges `f ≠ g`.
        have hce : I.critWeight e = I.critWeight f + I.critWeight g := by
          have h := I.critCount_swapMatch_of_both_matched_ne hM hfM hfl hgM hgr hfg
          omega
        rcases exists_genCopy_blocking_pair I (numCritU I) (numCritW I) f' g' hf'e hg'e hfl hgr
            hce hineq with ⟨cand, hce_eq, hbU, hbW⟩
        rcases genExtendedInstanceST_dominated hM'st (hNotMemM' cand hce_eq) with
          ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, hbetW⟩
        · have hh'f' : h' = f' := extEdgeGen_left_inj hM'm hh'M' hf'M'
            (hhl.trans ((congrArg I.graph.left hce_eq).trans
              (hfl.symm.trans (congrArg I.graph.left hf'e.symm))))
          exact genBetterU_asymm hbU (hh'f' ▸ hbetU)
        · have hh'g' : h' = g' := extEdgeGen_right_inj hM'm hh'M' hg'M'
            (hhr.trans ((congrArg I.graph.right hce_eq).trans
              (hgr.symm.trans (congrArg I.graph.right hg'e.symm))))
          exact genBetterW_asymm hbW (hh'g' ▸ hbetW)
    · -- `u` covered by `f`, `w` uncovered ⇒ `bestExtEdgeU e` blocks `M'`.
      rcases I.graph.coversU_iff.mp hcovU with ⟨f, hfM, hfl⟩
      rcases Finset.mem_image.mp hfM with ⟨f', hf'M', hf'e⟩
      have hce : I.critWeight e = I.critWeight f := by
        have h := I.critCount_swapMatch_of_right_unmatched hM hcovW hfM hfl
        omega
      have hvalU : I.matchValU M (I.graph.left e) = I.prefU f := by
        rw [← hfl]; exact I.matchValU_eq_of_mem hM hfM
      have hprefU : I.prefU f < I.prefU e := hvalU ▸ hblk.2.1
      let cand := bestExtEdgeU I (numCritU I) (numCritW I) e
      rcases genExtendedInstanceST_dominated hM'st
          (hNotMemM' cand (bestExtEdgeU_edge I _ _ e)) with
        ⟨h', hh'M', hhl, hbetU⟩ | ⟨h', hh'M', hhr, _⟩
      · have hh'f' : h' = f' := extEdgeGen_left_inj hM'm hh'M' hf'M'
          (hhl.trans ((congrArg I.graph.left (bestExtEdgeU_edge I _ _ e)).trans
            (hfl.symm.trans (congrArg I.graph.left hf'e.symm))))
        have hbU := genBetterU_bestExtEdgeU_of_eq_crit I (numCritU I) (numCritW I) f' hf'e hfl
          hce hprefU
        exact genBetterU_asymm hbU (hh'f' ▸ hbetU)
      · exact hcovW (I.graph.coversW_iff.mpr
          ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M',
            hhr.trans (congrArg I.graph.right (bestExtEdgeU_edge I _ _ e))⟩)
  · by_cases hcovW : I.graph.CoversW M (I.graph.right e)
    · -- `u` uncovered, `w` covered by `g` ⇒ `bestExtEdgeW e` blocks `M'`.
      rcases I.graph.coversW_iff.mp hcovW with ⟨g, hgM, hgr⟩
      rcases Finset.mem_image.mp hgM with ⟨g', hg'M', hg'e⟩
      have hce : I.critWeight e = I.critWeight g := by
        have h := I.critCount_swapMatch_of_left_unmatched hM hcovU hgM hgr
        omega
      have hvalW : I.matchValW M (I.graph.right e) = I.prefW g := by
        rw [← hgr]; exact I.matchValW_eq_of_mem hM hgM
      have hprefW : I.prefW g < I.prefW e := hvalW ▸ hblk.2.2
      let cand := bestExtEdgeW I (numCritU I) (numCritW I) e
      rcases genExtendedInstanceST_dominated hM'st
          (hNotMemM' cand (bestExtEdgeW_edge I _ _ e)) with
        ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, hbetW⟩
      · exact hcovU (I.graph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M',
            hhl.trans (congrArg I.graph.left (bestExtEdgeW_edge I _ _ e))⟩)
      · have hh'g' : h' = g' := extEdgeGen_right_inj hM'm hh'M' hg'M'
          (hhr.trans ((congrArg I.graph.right (bestExtEdgeW_edge I _ _ e)).trans
            (hgr.symm.trans (congrArg I.graph.right hg'e.symm))))
        have hbW := genBetterW_bestExtEdgeW_of_eq_crit I (numCritU I) (numCritW I) g' hg'e hgr
          hce hprefW
        exact genBetterW_asymm hbW (hh'g' ▸ hbetW)
    · -- Both `u, w` uncovered ⇒ `⟨e, .a, trivial⟩` blocks `M'`.
      let cand : ExtEdgeGen I (numCritU I) (numCritW I) := ⟨e, .a, trivial⟩
      rcases genExtendedInstanceST_dominated hM'st (hNotMemM' cand rfl) with
        ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, _⟩
      · exact hcovU (I.graph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M', hhl⟩)
      · exact hcovW (I.graph.coversW_iff.mpr
          ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M', hhr⟩)

/-! ### 4. Claim 6 and Theorem 2: 3/2-Approximation (`main.tex:321-386`) -/

/-- **Claim 6 (strong form, `arXiv:2304.02558`, `main.tex:363-383`)**: For any $c\gamma$-stable
matching `N`, `2 * N.card ≤ 3 * (genApproxMatching I).card`. -/
theorem two_mul_card_le_three_mul_genApproxMatching {U W E : Type*}
    [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E)
    {N : Finset E} (hN_stab : I.IsCGStable N) :
    2 * N.card ≤ 3 * (genApproxMatching I).card := by
  classical
  have hM := genApproxMatching_isMatching I
  have hN_stab' := I.isCGStable_iff.mp hN_stab
  have hN_crit := I.isCriticalMatching_iff.mp hN_stab'.1
  have hN := hN_crit.1
  have hM'st := (genExtendedInstance I).gsMatching_isStrictStable
  have hM'm : (ExtEdgeGen.graph I (numCritU I) (numCritW I)).IsMatching (genPreimageMatching I) :=
    (StrictMultigraphInstance.isStrictStable_iff.mp hM'st).1
  set M' := genPreimageMatching I
  set M := genApproxMatching I
  apply two_mul_card_le_three_mul_of_no_three_edge_component hM hN
  · -- No isolated 1-edge `N`-component (maximality of `M`).
    intro h _ hhNotM
    let cand : ExtEdgeGen I (numCritU I) (numCritW I) := ⟨h, .a, trivial⟩
    have hc : cand ∉ M' := fun hm ↦ hhNotM (Finset.mem_image_of_mem ExtEdgeGen.edge hm)
    rcases genExtendedInstanceST_dominated hM'st hc with ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, _⟩
    · exact Or.inl (I.graph.coversU_iff.mpr
        ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M', hhl⟩)
    · exact Or.inr (I.graph.coversW_iff.mpr
        ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M', hhr⟩)
  · -- No isolated 3-edge `N-M-N` component `f - e - g`.
    intro e heM heNotN f hfN hfNotM hfl hfrUncov g hgN hgNotM hgr hglUncov
    rcases Finset.mem_image.mp heM with ⟨e', he'M', he'e⟩
    have hfg : f ≠ g := fun h ↦
      hfrUncov (I.graph.coversW_iff.mpr ⟨e, heM, h ▸ hgr.symm⟩)
    -- `bestExtEdgeU f ∉ M'` is dominated on the $U$-side by `e'`.
    have hbetU : genBetterU I (numCritU I) (numCritW I) e'
        (bestExtEdgeU I (numCritU I) (numCritW I) f) := by
      have hbf : bestExtEdgeU I (numCritU I) (numCritW I) f ∉ M' := fun hm ↦
        hfNotM ((bestExtEdgeU_edge I _ _ f) ▸ Finset.mem_image_of_mem ExtEdgeGen.edge hm)
      rcases genExtendedInstanceST_dominated hM'st hbf with
        ⟨h', hh'M', hhl, hbet⟩ | ⟨h', hh'M', hhr, _⟩
      · have hh'e' : h' = e' := extEdgeGen_left_inj hM'm hh'M' he'M'
          (hhl.trans ((congrArg I.graph.left (bestExtEdgeU_edge I _ _ f)).trans
            (hfl.trans (congrArg I.graph.left he'e.symm))))
        exact hh'e' ▸ hbet
      · exact absurd (I.graph.coversW_iff.mpr
          ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M',
            hhr.trans (congrArg I.graph.right (bestExtEdgeU_edge I _ _ f))⟩) hfrUncov
    -- `bestExtEdgeW g ∉ M'` is dominated on the $W$-side by `e'`.
    have hbetW : genBetterW I (numCritU I) (numCritW I) e'
        (bestExtEdgeW I (numCritU I) (numCritW I) g) := by
      have hbg : bestExtEdgeW I (numCritU I) (numCritW I) g ∉ M' := fun hm ↦
        hgNotM ((bestExtEdgeW_edge I _ _ g) ▸ Finset.mem_image_of_mem ExtEdgeGen.edge hm)
      rcases genExtendedInstanceST_dominated hM'st hbg with
        ⟨h', hh'M', hhl, _⟩ | ⟨h', hh'M', hhr, hbet⟩
      · exact absurd (I.graph.coversU_iff.mpr
          ⟨h'.edge, Finset.mem_image_of_mem ExtEdgeGen.edge hh'M',
            hhl.trans (congrArg I.graph.left (bestExtEdgeW_edge I _ _ g))⟩) hglUncov
      · have hh'e' : h' = e' := extEdgeGen_right_inj hM'm hh'M' he'M'
          (hhr.trans ((congrArg I.graph.right (bestExtEdgeW_edge I _ _ g)).trans
            (hgr.trans (congrArg I.graph.right he'e.symm))))
        exact hh'e' ▸ hbet
    -- Criticality of `N` gives `critWeight e ≤ critWeight f + critWeight g`.
    have hswapN := I.critCount_swapMatch_of_both_matched_ne hN hfN hfl hgN hgr hfg
    have hcrit_le : I.critWeight e ≤ I.critWeight f + I.critWeight g := by
      have := hN_crit.2 _ (hN.swapMatch e)
      omega
    -- Apply unified 3/2 blocking lemma from `CopyBlocking.lean`.
    have ⟨hcrit_eq, hineq⟩ := gen_three_halves_blocking I (numCritU I) (numCritW I)
      e' he'e hfl hgr hcrit_le hbetU hbetW
    have hswapCrit : I.IsCriticalMatching (I.graph.swapMatch N e) := by
      rw [MaxCGSMTIInstance.isCriticalMatching_iff]
      exact ⟨hN.swapMatch e, fun K hK ↦ by have := hN_crit.2 K hK; omega⟩
    have hvalU : I.matchValU N (I.graph.left e) = I.prefU f := by
      rw [← hfl]; exact I.matchValU_eq_of_mem hN hfN
    have hvalW : I.matchValW N (I.graph.right e) = I.prefW g := by
      rw [← hgr]; exact I.matchValW_eq_of_mem hN hgN
    exact hN_stab'.2 e (I.cgBlocks_iff.mpr ⟨hswapCrit, by simpa [hvalU, hvalW] using hineq⟩)

/-- **Claim 6 (`c\gamma`-min stable corollary, `arXiv:2304.02558`, `main.tex:363-365`)**:
For any $c\gamma$-min stable matching `N`, `2 * N.card ≤ 3 * (genApproxMatching I).card`. -/
theorem two_mul_card_le_three_mul_genApproxMatching_of_minStable {U W E : Type*}
    [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E)
    {N : Finset E} (hN_min : I.IsCGMinStable N) :
    2 * N.card ≤ 3 * (genApproxMatching I).card :=
  two_mul_card_le_three_mul_genApproxMatching I hN_min.isCGStable

/-- **Theorem 2 (`arXiv:2304.02558`, `main.tex:321-323`)**: $\textsc{Max-}c\gamma\textsc{-smti}$
admits a $\frac{3}{2}$-approximation in $\mathcal{O}((s + t) |E|)$ Gale-Shapley steps:
`genApproxMatching I` is critical and $c\gamma$-stable, satisfies `2 * N.card ≤ 3 * M.card`
against every $c\gamma$-stable matching `N`, and terminates in at most
`(numCritU I + numCritW I + 20) * Fintype.card E` steps. -/
theorem theorem_general_three_halves_approx {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGSMTIInstance U W E) :
    I.IsCriticalMatching (genApproxMatching I) ∧
      I.IsCGStable (genApproxMatching I) ∧
      (∀ N : Finset E, I.IsCGStable N → 2 * N.card ≤ 3 * (genApproxMatching I).card) ∧
      genApproxSteps I ≤ (numCritU I + numCritW I + 20) * Fintype.card E :=
  ⟨genApproxMatching_isCritical I, genApproxMatching_isCGStable I,
    fun _ hN ↦ two_mul_card_le_three_mul_genApproxMatching I hN, genApproxSteps_le I⟩

end ExtendedInstance

end Papers.arxiv_2304_02558

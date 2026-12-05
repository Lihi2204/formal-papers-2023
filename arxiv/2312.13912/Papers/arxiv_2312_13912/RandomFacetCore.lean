module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.SubexpBounds
public import Cslib.Probability.PMF

/-!
# `PMF`-Modeled Random-Facet Algorithm and Probability-1 Optimality

This module defines the `PMF`-modeled Random-Facet randomized strategy improvement algorithm
`randomFacetRun` directly on `PurePosMaxPolicy G`, establishes exact `PMF` expectation identities
for `expectedMinMDPCalls`, and proves probability-1 optimality (`randomFacetRun_prob_one_optimal`).
-/

public section

open Finset Matrix
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)
open scoped Nat

namespace Papers.arxiv_2312_13912

section RandomFacet

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- A valid Max-action mask `M : S → Finset A` restricts only Player Max's available actions to
nonempty subsets of `G.avail s` while keeping Player Min's actions unchanged. -/
@[expose] def IsValidMask (G : TBSG S A) (M : S → Finset A) : Prop :=
  ∀ s, (G.isMax s = true → (M s).Nonempty ∧ M s ⊆ G.avail s) ∧
    (G.isMax s = false → M s = G.avail s)

/-- Subgame `G|_M` obtained by restricting Max's available actions to mask `M`. -/
@[expose] def restrictMaxTBSG (G : TBSG S A) (M : S → Finset A) (hM : IsValidMask G M) :
    TBSG S A where
  isMax := G.isMax
  avail := M
  avail_nonempty s := by
    by_cases hm : G.isMax s = true
    · exact ((hM s).1 hm).1
    · rw [(hM s).2 (Bool.eq_false_iff.mpr hm)]; exact G.avail_nonempty s
  trans := G.trans
  reward := G.reward
  init := G.init

/-- A pure positional Max policy `σ` is feasible in mask `M` if `σ(s) ∈ M s` at all Max states. -/
@[expose] def IsFeasibleInMask (G : TBSG S A) (M : S → Finset A) (σ : PurePosMaxPolicy G) : Prop :=
  ∀ s (hs : G.isMax s = true), σ.act s hs ∈ M s

/-- Non-basis Max action facets `{(s, a) | G.isMax s = true ∧ a ∈ M s ∧ a ≠ σ(s)}`. -/
def nonBasisFacets (G : TBSG S A) (M : S → Finset A) (σ : PurePosMaxPolicy G) :
    Finset (S × A) :=
  Finset.univ.filter fun p ↦ ∃ hs : G.isMax p.1 = true, p.2 ∈ M p.1 ∧ p.2 ≠ σ.act p.1 hs

omit [DecidableEq S] in
lemma mem_nonBasisFacets {G : TBSG S A} {M : S → Finset A} {σ : PurePosMaxPolicy G} {e : S × A} :
    e ∈ nonBasisFacets G M σ ↔ ∃ hs : G.isMax e.1 = true, e.2 ∈ M e.1 ∧ e.2 ≠ σ.act e.1 hs := by
  simp [nonBasisFacets]

/-- Single-state policy switch `σ[s₀ ↦ a₀]`. -/
@[expose] def switchMaxPolicy (G : TBSG S A) (σ : PurePosMaxPolicy G) (s₀ : S) (a₀ : A)
    (ha₀ : a₀ ∈ G.avail s₀) : PurePosMaxPolicy G where
  act s hs := if s = s₀ then a₀ else σ.act s hs
  mem_avail s hs := by
    split_ifs with h
    · subst h; exact ha₀
    · exact σ.mem_avail s hs

omit [DecidableEq A] in
/-- Action chosen by `switchMaxPolicy G σ s₀ a₀ ha₀` at state `s`. -/
lemma switchMaxPolicy_act (G : TBSG S A) (σ : PurePosMaxPolicy G) (s₀ : S) (a₀ : A)
    (ha₀ : a₀ ∈ G.avail s₀) (s : S) (hs : G.isMax s = true) :
    (switchMaxPolicy G σ s₀ a₀ ha₀).act s hs = if s = s₀ then a₀ else σ.act s hs := by rfl

/-- Erase a single facet `(s₀, a₀)` from mask `M`. -/
@[expose] def eraseFacet (M : S → Finset A) (e : S × A) : S → Finset A :=
  fun s ↦ if s = e.1 then (M s).erase e.2 else M s

omit [Fintype S] [Fintype A] in
/-- Pointwise evaluation of `eraseFacet M e`. -/
lemma eraseFacet_apply (M : S → Finset A) (e : S × A) (s : S) :
    eraseFacet M e s = if s = e.1 then (M s).erase e.2 else M s := by rfl

/-- Lock Max state `s₀` to singleton action `{a₀}` in mask `M`. -/
@[expose] def lockMaxState (M : S → Finset A) (s₀ : S) (a₀ : A) : S → Finset A :=
  fun s ↦ if s = s₀ then {a₀} else M s

omit [Fintype S] [Fintype A] [DecidableEq A] in
/-- Pointwise evaluation of `lockMaxState M s₀ a₀`. -/
lemma lockMaxState_apply (M : S → Finset A) (s₀ : S) (a₀ : A) (s : S) :
    lockMaxState M s₀ a₀ s = if s = s₀ then {a₀} else M s := by rfl

omit [DecidableEq S] [DecidableEq A] in
private lemma tbsg_eq_of_fields {G₁ G₂ : TBSG S A}
    (h1 : G₁.isMax = G₂.isMax) (h2 : G₁.avail = G₂.avail)
    (h3 : G₁.trans = G₂.trans) (h4 : G₁.reward = G₂.reward) (h5 : G₁.init = G₂.init) :
    G₁ = G₂ := by
  cases G₁; cases G₂; simp only [TBSG.mk.injEq]; exact ⟨h1, h2, h3, h4, h5⟩

omit [DecidableEq S] [DecidableEq A] in
lemma restrictMaxTBSG_avail (G : TBSG S A) (hM : IsValidMask G G.avail) :
    restrictMaxTBSG G G.avail hM = G :=
  tbsg_eq_of_fields rfl rfl rfl rfl rfl

omit [DecidableEq S] in
lemma facet_mem_avail {G : TBSG S A} {M : S → Finset A} (hM : IsValidMask G M)
    {σ : PurePosMaxPolicy G} {e : S × A} (he : e ∈ nonBasisFacets G M σ) :
    e.2 ∈ G.avail e.1 := by
  obtain ⟨he_max, he_mem, _⟩ := (Finset.mem_filter.mp he).2
  exact ((hM e.1).1 he_max).2 he_mem

lemma isValidMask_eraseFacet {G : TBSG S A} {M : S → Finset A} (hM : IsValidMask G M)
    {σ : PurePosMaxPolicy G} (hσ : IsFeasibleInMask G M σ) {e : S × A}
    (he : e ∈ nonBasisFacets G M σ) :
    IsValidMask G (eraseFacet M e) ∧ IsFeasibleInMask G (eraseFacet M e) σ := by
  obtain ⟨he_max, _, he_ne⟩ := (Finset.mem_filter.mp he).2
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, fun s hs ↦ ?_⟩
  · simp only [eraseFacet]
    split_ifs with h
    · subst h
      exact ⟨⟨σ.act e.1 hs, Finset.mem_erase.mpr ⟨he_ne.symm, hσ e.1 hs⟩⟩,
        (Finset.erase_subset _ _).trans ((hM e.1).1 hs).2⟩
    · exact (hM s).1 hs
  · simp only [eraseFacet]
    split_ifs with h
    · subst h; rw [he_max] at hs; cases hs
    · exact (hM s).2 hs
  · simp only [eraseFacet]
    split_ifs with h
    · subst h; exact Finset.mem_erase.mpr ⟨he_ne.symm, hσ e.1 hs⟩
    · exact hσ s hs

lemma isValidMask_lockMaxState {G : TBSG S A} {M : S → Finset A} (hM : IsValidMask G M)
    {σ : PurePosMaxPolicy G} (hσ : IsFeasibleInMask G M σ) {e : S × A}
    (he : e ∈ nonBasisFacets G M σ) :
    IsValidMask G (lockMaxState M e.1 e.2) ∧
      IsFeasibleInMask G (lockMaxState M e.1 e.2)
        (switchMaxPolicy G σ e.1 e.2 (facet_mem_avail hM he)) := by
  obtain ⟨he_max, _, _⟩ := (Finset.mem_filter.mp he).2
  have haG : e.2 ∈ G.avail e.1 := facet_mem_avail hM he
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, fun s hs ↦ ?_⟩
  · simp only [lockMaxState]
    split_ifs with h
    · subst h; exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr haG⟩
    · exact (hM s).1 hs
  · simp only [lockMaxState]
    split_ifs with h
    · subst h; rw [he_max] at hs; cases hs
    · exact (hM s).2 hs
  · simp only [lockMaxState, switchMaxPolicy]
    split_ifs with h
    · exact Finset.mem_singleton_self _
    · exact hσ s hs

lemma card_nonBasisFacets_eraseFacet {G : TBSG S A} {M : S → Finset A}
    {σ : PurePosMaxPolicy G} {e : S × A} (he : e ∈ nonBasisFacets G M σ) :
    (nonBasisFacets G (eraseFacet M e) σ).card = (nonBasisFacets G M σ).card - 1 := by
  have heq : nonBasisFacets G (eraseFacet M e) σ = (nonBasisFacets G M σ).erase e := by
    ext p
    rw [Finset.mem_erase, nonBasisFacets, nonBasisFacets, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, eraseFacet]
    constructor
    · rintro ⟨hs, hmem, hne⟩
      split_ifs at hmem with h
      · obtain ⟨hpe2, hpm⟩ := Finset.mem_erase.mp hmem
        exact ⟨fun heq ↦ hpe2 (congrArg Prod.snd heq), hs, hpm, hne⟩
      · exact ⟨fun heq ↦ h (congrArg Prod.fst heq), hs, hmem, hne⟩
    · rintro ⟨hpne, hs, hpm, hne⟩
      refine ⟨hs, ?_, hne⟩
      split_ifs with h
      · refine Finset.mem_erase.mpr ⟨?_, hpm⟩
        intro he2; exact hpne (Prod.ext h he2)
      · exact hpm
  rw [heq, Finset.card_erase_of_mem he]

omit [DecidableEq S] in
lemma card_nonBasisFacets_eq_sum {G : TBSG S A} {M : S → Finset A}
    {τ : PurePosMaxPolicy G} (hτ : IsFeasibleInMask G M τ) :
    (nonBasisFacets G M τ).card =
      ∑ s ∈ Finset.univ.filter (fun s ↦ G.isMax s = true), ((M s).card - 1) := by
  classical
  have hbi : nonBasisFacets G M τ =
      (Finset.univ.filter fun s ↦ G.isMax s = true).biUnion fun s ↦
        if hs : G.isMax s = true then ((M s).erase (τ.act s hs)).map
          ⟨fun a ↦ (s, a), fun _ _ h ↦ (Prod.mk.inj h).2⟩ else ∅ := by
    ext ⟨s, a⟩
    simp only [nonBasisFacets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hs, haM, hane⟩
      refine ⟨s, hs, ?_⟩
      simp only [hs, ↓reduceDIte, Finset.mem_map, Finset.mem_erase]
      exact ⟨a, ⟨hane, haM⟩, rfl⟩
    · rintro ⟨s', hs', hmem⟩
      simp only [hs', ↓reduceDIte, Finset.mem_map, Finset.mem_erase] at hmem
      obtain ⟨a', ⟨hane, haM⟩, heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hs', haM, hane⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsm : G.isMax s = true := (Finset.mem_filter.mp hs).2
    simp only [hsm, ↓reduceDIte, Finset.card_map, Finset.card_erase_of_mem (hτ s hsm)]
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    dsimp only at hp1 hp2
    split_ifs at hp1 with h1
    · simp only [Finset.mem_map] at hp1
      obtain ⟨_, _, rfl⟩ := hp1
      split_ifs at hp2 with h2
      · simp only [Finset.mem_map] at hp2
        obtain ⟨_, _, heq⟩ := hp2
        exact hne (congrArg Prod.fst heq).symm
      · exact Finset.notMem_empty _ hp2
    · exact Finset.notMem_empty _ hp1

lemma card_nonBasisFacets_lockMaxState_lt {G : TBSG S A} {M : S → Finset A}
    (hM : IsValidMask G M) {σ σ₁ : PurePosMaxPolicy G}
    (hσ : IsFeasibleInMask G M σ) (hσ₁ : IsFeasibleInMask G M σ₁) {e : S × A}
    (he : e ∈ nonBasisFacets G M σ) :
    (nonBasisFacets G (lockMaxState M e.1 e.2)
      (switchMaxPolicy G σ₁ e.1 e.2 (facet_mem_avail hM he))).card <
      (nonBasisFacets G M σ).card := by
  obtain ⟨he_max, he_mem, he_ne⟩ := (Finset.mem_filter.mp he).2
  have haG : e.2 ∈ G.avail e.1 := facet_mem_avail hM he
  have hfeas2' : IsFeasibleInMask G (lockMaxState M e.1 e.2) (switchMaxPolicy G σ₁ e.1 e.2 haG)
    := by
    intro s hs
    simp only [lockMaxState, switchMaxPolicy]
    split_ifs
    · exact Finset.mem_singleton_self _
    · exact hσ₁ s hs
  rw [card_nonBasisFacets_eq_sum hfeas2', card_nonBasisFacets_eq_sum hσ]
  refine Finset.sum_lt_sum (fun s hs ↦ ?_) ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_max⟩,
    ?_⟩
  · simp only [lockMaxState]
    split_ifs
    · simp
    · exact le_rfl
  · simp only [lockMaxState, ↓reduceIte, Finset.card_singleton, Nat.sub_self]
    have h2 : 2 ≤ (M e.1).card := Finset.one_lt_card.mpr ⟨e.2, he_mem, σ.act e.1 he_max,
      hσ e.1 he_max, he_ne⟩
    omega

/-- **`PMF`-Modeled Random-Facet Randomized Strategy Improvement**:
on active Max-action mask `M` and starting feasible policy `σ`, picks a uniformly random non-basis
facet `e = (s, a)` from `nonBasisFacets G M σ`, recursively solves `M \ {e}`, and if action `a`
strictly improves the resulting Min-MDP value at `s`, switches `s` to `a`, locks `s` to `{a}`,
and recurses. Returns the joint `PMF (PurePosMaxPolicy G × ℕ)` of the output policy and exact
count of leaf Min-MDP evaluations. -/
noncomputable def randomFacetRun (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (d : ℕ) → (M : S → Finset A) → IsValidMask G M →
    (σ : PurePosMaxPolicy G) → IsFeasibleInMask G M σ → PMF (PurePosMaxPolicy G × ℕ)
  | 0, _, _, σ, _ => PMF.pure (σ, 1)
  | d + 1, M, hM, σ, hσ =>
      let F := nonBasisFacets G M σ
      if hF : F.Nonempty then
        (uniformOfFinset F hF).bind fun e ↦
          if he : e ∈ F then
            let hM' := isValidMask_eraseFacet hM hσ he
            (randomFacetRun G hγ0 hγ1 d (eraseFacet M e) hM'.1 σ hM'.2).bind fun res ↦
              let σ₁ := res.1
              let c₁ := res.2
              let v₁ := tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1
              @dite _ (v₁ e.1 < bellmanStep G γ v₁ e.1 e.2 ∧ IsFeasibleInMask G M σ₁)
                (Classical.propDecidable _)
                (fun h_imp ↦
                  let σ₂ := switchMaxPolicy G σ₁ e.1 e.2 (facet_mem_avail hM he)
                  let hM'' : IsValidMask G (lockMaxState M e.1 e.2) :=
                    (isValidMask_lockMaxState hM hσ he).1
                  let hσ₂ : IsFeasibleInMask G (lockMaxState M e.1 e.2) σ₂ := fun s hs ↦ by
                    simp only [lockMaxState, σ₂, switchMaxPolicy]
                    split_ifs
                    · exact Finset.mem_singleton_self _
                    · exact h_imp.2 s hs
                  (randomFacetRun G hγ0 hγ1 d (lockMaxState M e.1 e.2) hM'' σ₂ hσ₂).map
                    fun res₂ ↦ (res₂.1, c₁ + res₂.2))
                (fun _ ↦ PMF.pure (σ₁, c₁))
          else
            PMF.pure (σ, 1)
      else
        PMF.pure (σ, 1)

lemma randomFacetRun_zero (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (M : S → Finset A) (hM : IsValidMask G M) (σ : PurePosMaxPolicy G)
    (hσ : IsFeasibleInMask G M σ) :
    randomFacetRun G hγ0 hγ1 0 M hM σ hσ = PMF.pure (σ, 1) := by rfl

lemma randomFacetRun_succ (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (d : ℕ) (M : S → Finset A) (hM : IsValidMask G M) (σ : PurePosMaxPolicy G)
    (hσ : IsFeasibleInMask G M σ) :
    randomFacetRun G hγ0 hγ1 (d + 1) M hM σ hσ =
      let F := nonBasisFacets G M σ
      if hF : F.Nonempty then
        (uniformOfFinset F hF).bind fun e ↦
          if he : e ∈ F then
            let hM' := isValidMask_eraseFacet hM hσ he
            (randomFacetRun G hγ0 hγ1 d (eraseFacet M e) hM'.1 σ hM'.2).bind fun res ↦
              let σ₁ := res.1
              let c₁ := res.2
              let v₁ := tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1
              @dite _ (v₁ e.1 < bellmanStep G γ v₁ e.1 e.2 ∧ IsFeasibleInMask G M σ₁)
                (Classical.propDecidable _)
                (fun h_imp ↦
                  let σ₂ := switchMaxPolicy G σ₁ e.1 e.2 (facet_mem_avail hM he)
                  let hM'' : IsValidMask G (lockMaxState M e.1 e.2) :=
                    (isValidMask_lockMaxState hM hσ he).1
                  let hσ₂ : IsFeasibleInMask G (lockMaxState M e.1 e.2) σ₂ := fun s hs ↦ by
                    simp only [lockMaxState, σ₂, switchMaxPolicy]
                    split_ifs
                    · exact Finset.mem_singleton_self _
                    · exact h_imp.2 s hs
                  (randomFacetRun G hγ0 hγ1 d (lockMaxState M e.1 e.2) hM'' σ₂ hσ₂).map
                    fun res₂ ↦ (res₂.1, c₁ + res₂.2))
                (fun _ ↦ PMF.pure (σ₁, c₁))
          else
            PMF.pure (σ, 1)
      else
        PMF.pure (σ, 1) := by rfl

omit [DecidableEq S] [DecidableEq A] in
/-- Expected number of leaf discounted Min-MDP evaluations performed by a `PMF`-modeled randomized
policy-iteration run. -/
noncomputable def expectedMinMDPCalls {G : TBSG S A} (p : PMF (PurePosMaxPolicy G × ℕ)) : ℝ :=
  ∑' x : PurePosMaxPolicy G × ℕ, (p x).toReal * (x.2 : ℝ)

lemma randomFacetRun_support_calls_le (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ (d : ℕ) (M : S → Finset A) (hM : IsValidMask G M)
      (σ : PurePosMaxPolicy G) (hσ : IsFeasibleInMask G M σ)
      (x : PurePosMaxPolicy G × ℕ),
      x ∈ (randomFacetRun G hγ0 hγ1 d M hM σ hσ).support → x.2 ≤ 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro M hM σ hσ x hx
    simp only [randomFacetRun, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; norm_num
  | succ d ih =>
    intro M hM σ hσ x hx
    simp only [randomFacetRun] at hx
    split_ifs at hx with hF
    · rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨e, he_supp, hx⟩ := hx
      have he : e ∈ nonBasisFacets G M σ := (mem_support_uniformOfFinset_iff hF e).mp he_supp
      simp only [he, ↓reduceDIte] at hx
      rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨res, hres_supp, hx⟩ := hx
      have hc1 : res.2 ≤ 2 ^ d := ih _ _ _ _ res hres_supp
      split_ifs at hx with himp
      · rw [PMF.mem_support_map_iff] at hx
        obtain ⟨res₂, hres₂_supp, rfl⟩ := hx
        have hc2 : res₂.2 ≤ 2 ^ d := ih _ _ _ _ res₂ hres₂_supp
        simp only [pow_succ, mul_two]; omega
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
        omega
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact Nat.one_le_two_pow

omit [DecidableEq S] [DecidableEq A] in
lemma expectedMinMDPCalls_pure {G : TBSG S A} (σ : PurePosMaxPolicy G) (c : ℕ) :
    expectedMinMDPCalls (PMF.pure (σ, c)) = (c : ℝ) := by
  unfold expectedMinMDPCalls
  rw [tsum_eq_single (σ, c)]
  · simp
  · intro x hx; simp [PMF.pure_apply_of_ne _ _ hx]

omit [DecidableEq S] [DecidableEq A] in
lemma expectedMinMDPCalls_eq_sum {G : TBSG S A} {p : PMF (PurePosMaxPolicy G × ℕ)} {B : ℕ}
    (hB : ∀ x ∈ p.support, x.2 ≤ B) :
    expectedMinMDPCalls p =
      ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (B + 1),
        (p x).toReal * (x.2 : ℝ) := by
  unfold expectedMinMDPCalls
  refine tsum_eq_sum fun x hx ↦ ?_
  have hnot : x ∉ p.support := fun hmem ↦ by
    apply hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hB x hmem))⟩
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

omit [DecidableEq S] [DecidableEq A] in
lemma sum_pmf_toReal_eq_one {G : TBSG S A} {p : PMF (PurePosMaxPolicy G × ℕ)} {B : ℕ}
    (hB : ∀ x ∈ p.support, x.2 ≤ B) :
    ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (B + 1),
      (p x).toReal = 1 := by
  let Sbox := (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (B + 1)
  have hsum_enn : ∑ x ∈ Sbox, p x = 1 := by
    have hts : (∑' x : PurePosMaxPolicy G × ℕ, p x) = ∑ x ∈ Sbox, p x := by
      refine tsum_eq_sum fun x hx ↦ ?_
      by_contra hne
      apply hx
      have hmem : x ∈ p.support := by rwa [PMF.mem_support_iff]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hB x hmem))⟩
    rw [← hts]
    exact p.tsum_coe
  calc ∑ x ∈ Sbox, (p x).toReal
      = (∑ x ∈ Sbox, p x).toReal :=
        (ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x).symm
    _ = (1 : ENNReal).toReal := by rw [hsum_enn]
    _ = 1 := ENNReal.toReal_one

omit [DecidableEq S] [DecidableEq A] in
lemma expectedMinMDPCalls_map_add {G : TBSG S A} {p : PMF (PurePosMaxPolicy G × ℕ)} {B c₁ : ℕ}
    (hB : ∀ x ∈ p.support, x.2 ≤ B) :
    expectedMinMDPCalls (p.map fun res ↦ (res.1, c₁ + res.2)) =
      (c₁ : ℝ) + expectedMinMDPCalls p := by
  classical
  have hB' : ∀ y ∈ (p.map fun res ↦ (res.1, c₁ + res.2)).support, y.2 ≤ c₁ + B := by
    intro y hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hB x hx; omega
  rw [expectedMinMDPCalls_eq_sum hB', expectedMinMDPCalls_eq_sum hB]
  let S₁ := (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (B + 1)
  let S₂ := (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (c₁ + B + 1)
  have hmap_apply : ∀ y, ((p.map fun res ↦ (res.1, c₁ + res.2)) y).toReal =
      ∑ x ∈ S₁, if (x.1, c₁ + x.2) = y then (p x).toReal else 0 := by
    intro y
    rw [PMF.map_apply]
    trans (∑ x ∈ S₁, if (x.1, c₁ + x.2) = y then p x else 0).toReal
    · congr 1
      rw [tsum_eq_sum (s := S₁)]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : (x.1, c₁ + x.2) = y
        · simp [h]
        · simp [h, Ne.symm h]
      · intro x hx
        split_ifs
        · by_contra hne
          apply hx
          have hmem : x ∈ p.support := by rwa [PMF.mem_support_iff]
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hB x hmem))⟩
        · rfl
    · rw [ENNReal.toReal_sum fun x _ ↦ by
        split_ifs
        · exact p.apply_ne_top x
        · exact ENNReal.zero_ne_top]
      refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  simp_rw [hmap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ S₁,
      ∑ y ∈ S₂, (if (x.1, c₁ + x.2) = y then (p x).toReal else 0) * (y.2 : ℝ) =
        (p x).toReal * ((c₁ : ℝ) + (x.2 : ℝ)) := by
    intro x hx
    have hmem : (x.1, c₁ + x.2) ∈ S₂ := by
      obtain ⟨_, hx2⟩ := Finset.mem_product.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (by rw [Finset.mem_range] at hx2; omega)⟩
    rw [Finset.sum_eq_single (x.1, c₁ + x.2)]
    · simp [Nat.cast_add]
    · intro y _ hne; simp [hne.symm]
    · intro h; exact absurd hmem h
  rw [Finset.sum_congr rfl hinner]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one hB, one_mul]

omit [DecidableEq S] [DecidableEq A] in
lemma expectedMinMDPCalls_bind_fin {G : TBSG S A} {α : Type*} (s : Finset α) (p : PMF α)
    (hp : ∀ a ∈ p.support, a ∈ s)
    (f : α → PMF (PurePosMaxPolicy G × ℕ)) {B : ℕ}
    (hf : ∀ a ∈ s, ∀ x ∈ (f a).support, x.2 ≤ B) :
    expectedMinMDPCalls (p.bind f) = ∑ a ∈ s, (p a).toReal * expectedMinMDPCalls (f a) := by
  have hB : ∀ x ∈ (p.bind f).support, x.2 ≤ B := by
    intro x hx
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    exact hf a (hp a ha) x hxa
  rw [expectedMinMDPCalls_eq_sum hB]
  let Sbox := (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (B + 1)
  have hbind_apply : ∀ x, ((p.bind f) x).toReal = ∑ a ∈ s, (p a).toReal * (f a x).toReal := by
    intro x
    rw [PMF.bind_apply, tsum_eq_sum (s := s)]
    · rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top x)]
      refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    · intro a ha
      have h0 : p a = 0 := by
        by_contra hne
        have hmem : a ∈ p.support := by rwa [PMF.mem_support_iff]
        exact ha (hp a hmem)
      simp [h0]
  simp_rw [hbind_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [expectedMinMDPCalls_eq_sum (hf a ha), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

omit [DecidableEq A] in
lemma switchMaxPolicy_strict_sum (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ₁ : PurePosMaxPolicy G) {s₀ : S} (hs₀ : G.isMax s₀ = true) {a₀ : A}
    (ha₀ : a₀ ∈ G.avail s₀)
    (himp : tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 s₀ <
      bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1) s₀ a₀) :
    let σ₂ := switchMaxPolicy G σ₁ s₀ a₀ ha₀
    (∀ s, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 s ≤
      tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 s) ∧
    tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 s₀ <
      tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 s₀ ∧
    (∑ s : S, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 s <
      ∑ s : S, tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 s) := by
  let σ₂ := switchMaxPolicy G σ₁ s₀ a₀ ha₀
  let v₁ := tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1
  let v₂ := tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1
  have hv1_fix := shapleyOp_tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1
  have hv2_fix := shapleyOp_tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1
  have hbell_le : ∀ s, ∀ a ∈ (fixMaxTBSG G σ₂).avail s, v₁ s ≤ bellmanStep G γ v₁ s a := by
    intro s a ha
    by_cases hm : G.isMax s = true
    · have hsing : (fixMaxTBSG G σ₂).avail s = {σ₂.act s hm} := fixMaxTBSG_avail_max G σ₂ s hm
      rw [hsing, Finset.mem_singleton] at ha
      subst ha
      by_cases hs : s = s₀
      · subst hs
        have hact : σ₂.act s hm = a₀ := by simp [σ₂, switchMaxPolicy]
        rw [hact]; exact himp.le
      · have hact : σ₂.act s hm = σ₁.act s hm := by simp [σ₂, switchMaxPolicy, hs]
        rw [hact]
        have h1 := congrFun hv1_fix s
        rw [shapleyOp_of_isMax (fixMaxTBSG G σ₁) γ v₁ s hm] at h1
        have hsing1 : (fixMaxTBSG G σ₁).avail s = {σ₁.act s hm} := fixMaxTBSG_avail_max G σ₁ s hm
        have hmem1 : σ₁.act s hm ∈ (fixMaxTBSG G σ₁).avail s := by rw [hsing1]; simp
        have h2 : bellmanStep (fixMaxTBSG G σ₁) γ v₁ s (σ₁.act s hm) =
            bellmanStep G γ v₁ s (σ₁.act s hm) := by rw [bellmanStep_eq, bellmanStep_eq]; rfl
        have h3 : ((fixMaxTBSG G σ₁).avail s).sup' ((fixMaxTBSG G σ₁).avail_nonempty s)
            (bellmanStep (fixMaxTBSG G σ₁) γ v₁ s) =
            bellmanStep (fixMaxTBSG G σ₁) γ v₁ s (σ₁.act s hm) := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun b hb ↦ ?_
            rw [hsing1, Finset.mem_singleton] at hb; rw [hb]
          · exact Finset.le_sup' (bellmanStep (fixMaxTBSG G σ₁) γ v₁ s) hmem1
        rw [h3, h2] at h1
        exact h1.symm.le
    · have hmf := Bool.eq_false_iff.mpr hm
      have hav : (fixMaxTBSG G σ₂).avail s = G.avail s := fixMaxTBSG_avail_min G σ₂ s hmf
      have hav1 : (fixMaxTBSG G σ₁).avail s = G.avail s := fixMaxTBSG_avail_min G σ₁ s hmf
      rw [hav] at ha
      have h1 := congrFun hv1_fix s
      rw [shapleyOp_of_isMin (fixMaxTBSG G σ₁) γ v₁ s hmf] at h1
      have h2 := Finset.inf'_le (bellmanStep (fixMaxTBSG G σ₁) γ v₁ s) (hav1.symm ▸ ha)
      have h3 : bellmanStep (fixMaxTBSG G σ₁) γ v₁ s a = bellmanStep G γ v₁ s a := by
        rw [bellmanStep_eq, bellmanStep_eq]; rfl
      linarith
  have hle_v2 : ∀ s, v₁ s ≤ v₂ s := le_tbsgDiscValue_of_bellman_minMDP G σ₂ hγ0 hγ1 hbell_le
  have hlt_s0 : v₁ s₀ < v₂ s₀ := by
    have hstep_le : bellmanStep G γ v₁ s₀ a₀ ≤ bellmanStep G γ v₂ s₀ a₀ := by
      rw [bellmanStep_eq, bellmanStep_eq]
      gcongr with s'
      · exact pmfToReal_nonneg _ _
      · exact hle_v2 s'
    have h2 : bellmanStep G γ v₂ s₀ a₀ = v₂ s₀ := by
      have hfix := congrFun hv2_fix s₀
      rw [shapleyOp_of_isMax (fixMaxTBSG G σ₂) γ v₂ s₀ hs₀] at hfix
      have hsing : (fixMaxTBSG G σ₂).avail s₀ = {a₀} := by
        have hact : σ₂.act s₀ hs₀ = a₀ := by simp [σ₂, switchMaxPolicy]
        rw [fixMaxTBSG_avail_max G σ₂ s₀ hs₀, hact]
      have hsup : ((fixMaxTBSG G σ₂).avail s₀).sup' ((fixMaxTBSG G σ₂).avail_nonempty s₀)
          (bellmanStep (fixMaxTBSG G σ₂) γ v₂ s₀) =
          bellmanStep (fixMaxTBSG G σ₂) γ v₂ s₀ a₀ := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun b hb ↦ ?_
          rw [hsing, Finset.mem_singleton] at hb; rw [hb]
        · exact Finset.le_sup' (bellmanStep (fixMaxTBSG G σ₂) γ v₂ s₀) (by rw [hsing]; simp)
      have hb : bellmanStep (fixMaxTBSG G σ₂) γ v₂ s₀ a₀ = bellmanStep G γ v₂ s₀ a₀ := by
        rw [bellmanStep_eq, bellmanStep_eq]; rfl
      linarith
    linarith
  exact ⟨hle_v2, hlt_s0, Finset.sum_lt_sum (fun s _ ↦ hle_v2 s) ⟨s₀, Finset.mem_univ s₀, hlt_s0⟩⟩

omit [DecidableEq S] [DecidableEq A] in
lemma fixMax_le_restrictMax (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : S → Finset A} (hM : IsValidMask G M) {σ : PurePosMaxPolicy G}
    (hσ : IsFeasibleInMask G M σ) (s : S) :
    tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s ≤
      tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1 s := by
  let v := tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1
  have hle_T : ∀ t, v t ≤ shapleyOp (restrictMaxTBSG G M hM) γ v t := by
    intro t
    have hfix := congrFun (shapleyOp_tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1) t
    by_cases hm : G.isMax t = true
    · rw [shapleyOp_of_isMax (restrictMaxTBSG G M hM) γ v t hm]
      rw [shapleyOp_of_isMax (fixMaxTBSG G σ) γ v t hm] at hfix
      have hsing : (fixMaxTBSG G σ).avail t = {σ.act t hm} := fixMaxTBSG_avail_max G σ t hm
      have heq : ((fixMaxTBSG G σ).avail t).sup' ((fixMaxTBSG G σ).avail_nonempty t)
          (bellmanStep (fixMaxTBSG G σ) γ v t) =
          bellmanStep (restrictMaxTBSG G M hM) γ v t (σ.act t hm) := by
        have hb : bellmanStep (fixMaxTBSG G σ) γ v t (σ.act t hm) =
            bellmanStep (restrictMaxTBSG G M hM) γ v t (σ.act t hm) := by
          rw [bellmanStep_eq, bellmanStep_eq]; rfl
        rw [← hb]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun b hb' ↦ ?_
          rw [hsing, Finset.mem_singleton] at hb'; rw [hb']
        · exact Finset.le_sup' (bellmanStep (fixMaxTBSG G σ) γ v t) (by rw [hsing]; simp)
      rw [heq] at hfix
      dsimp only [v]
      rw [← hfix]
      exact Finset.le_sup' (bellmanStep (restrictMaxTBSG G M hM) γ v t) (hσ t hm)
    · have hmf := Bool.eq_false_iff.mpr hm
      rw [shapleyOp_of_isMin (restrictMaxTBSG G M hM) γ v t hmf]
      rw [shapleyOp_of_isMin (fixMaxTBSG G σ) γ v t hmf] at hfix
      dsimp only [v]
      rw [← hfix]
      refine Finset.le_inf' _ _ fun b hb ↦ ?_
      have hbG : b ∈ G.avail t := by
        have : (restrictMaxTBSG G M hM).avail t = G.avail t := (hM t).2 hmf
        rwa [this] at hb
      have hb1 : b ∈ (fixMaxTBSG G σ).avail t := by rw [fixMaxTBSG_avail_min G σ t hmf]; exact hbG
      have h2 : bellmanStep (fixMaxTBSG G σ) γ v t b =
          bellmanStep (restrictMaxTBSG G M hM) γ v t b := by
        rw [bellmanStep_eq, bellmanStep_eq]; rfl
      rw [← h2]
      exact Finset.inf'_le (bellmanStep (fixMaxTBSG G σ) γ v t) hb1
  have hiter : ∀ k : ℕ, ∀ t, v t ≤ (shapleyOp (restrictMaxTBSG G M hM) γ)^[k] v t := by
    intro k; induction k with
    | zero => intro t; exact le_rfl
    | succ k ihk =>
      intro t; rw [Function.iterate_succ_apply']
      exact (hle_T t).trans (shapleyOp_mono (restrictMaxTBSG G M hM) hγ0 ihk t)
  have htend :=
    (tendsto_pi_nhds.mp (tendsto_iterate_shapleyOp (restrictMaxTBSG G M hM) hγ0 hγ1 v)) s
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ hiter k s)

omit [DecidableEq S] [DecidableEq A] in
lemma tbsgDiscValue_fixMax_eq_restrictMax_of_opt (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : S → Finset A} (hM : IsValidMask G M)
    (σ₁ : PurePosMaxPolicy (restrictMaxTBSG G M hM))
    (hσ₁_opt : ∀ s (π : MinPolicy (restrictMaxTBSG G M hM)),
      tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1 s ≤
        tbsgValDiscFrom (restrictMaxTBSG G M hM) γ s σ₁.toMaxPolicy π) :
    let σG : PurePosMaxPolicy G :=
      { act := σ₁.act, mem_avail := fun t ht ↦ ((hM t).1 ht).2 (σ₁.mem_avail t ht) }
    ∀ t, tbsgDiscValue (fixMaxTBSG G σG) hγ0 hγ1 t =
      tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1 t := by
  classical
  intro σG t
  have hσG_feas : IsFeasibleInMask G M σG := fun u hu ↦ σ₁.mem_avail u hu
  apply le_antisymm (fixMax_le_restrictMax G hγ0 hγ1 hM hσG_feas t)
  obtain ⟨_, πf, _, hπf_opt, _, _, _, _⟩ :=
    tbsg_disc_pure_positional_determinacy (fixMaxTBSG G σG) hγ0 hγ1
  let σf : PurePosMaxPolicy (fixMaxTBSG G σG) :=
    { act := fun u hu ↦ σG.act u hu
      mem_avail := fun u hu ↦ by
        have huG : G.isMax u = true := hu
        rw [fixMaxTBSG_avail_max G σG u huG]
        exact Finset.mem_singleton_self _ }
  let π₁ : PurePosMinPolicy (restrictMaxTBSG G M hM) :=
    { act := πf.act
      mem_avail := fun u hu ↦ by
        have ha := πf.mem_avail u hu
        have huG : G.isMax u = false := hu
        have h1 : (fixMaxTBSG G σG).avail u = G.avail u := fixMaxTBSG_avail_min G σG u huG
        have h2 : (restrictMaxTBSG G M hM).avail u = G.avail u := (hM u).2 huG
        rw [h2]; rwa [h1] at ha }
  have hval_eq : tbsgValDiscFrom (restrictMaxTBSG G M hM) γ t σ₁.toMaxPolicy π₁.toMinPolicy =
      tbsgValDiscFrom (fixMaxTBSG G σG) γ t σf.toMaxPolicy πf.toMinPolicy := by
    refine tbsgValDiscFrom_eq_of_bellman (restrictMaxTBSG G M hM) hγ0 hγ1 t
      σ₁.toMaxPolicy π₁.toMinPolicy
      (fun u ↦ tbsgValDiscFrom (fixMaxTBSG G σG) γ u σf.toMaxPolicy πf.toMinPolicy)
      fun _ u a ha ↦ ?_
    rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    have hlin := congrFun (purePos_discValue_linear_eq (fixMaxTBSG G σG) hγ0 hγ1 σf πf) u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      purePosTransMatrix_apply, purePosRewardVec_apply] at hlin
    have hact_eq : tbsgPureAction (restrictMaxTBSG G M hM) σ₁ π₁ u =
        tbsgPureAction (fixMaxTBSG G σG) σf πf u := by
      by_cases hm : G.isMax u = true
      · rw [tbsgPureAction_of_isMax (restrictMaxTBSG G M hM) σ₁ π₁ u hm,
          tbsgPureAction_of_isMax (fixMaxTBSG G σG) σf πf u hm]
      · have hmf := Bool.eq_false_iff.mpr hm
        rw [tbsgPureAction_of_isMin (restrictMaxTBSG G M hM) σ₁ π₁ u hmf,
          tbsgPureAction_of_isMin (fixMaxTBSG G σG) σf πf u hmf]
    rw [hact_eq, bellmanStep_eq]
    change (fixMaxTBSG G σG).reward u _ +
      γ * ∑ u', pmfToReal ((fixMaxTBSG G σG).trans u _) u' * _ = _
    linarith
  exact (hσ₁_opt t π₁.toMinPolicy).trans (hval_eq.le.trans (hπf_opt t _))

omit [DecidableEq S] [DecidableEq A] in
lemma restrictMax_mono (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M₁ M₂ : S → Finset A} (hM₁ : IsValidMask G M₁) (hM₂ : IsValidMask G M₂)
    (hsub : ∀ s, M₁ s ⊆ M₂ s) (s : S) :
    tbsgDiscValue (restrictMaxTBSG G M₁ hM₁) hγ0 hγ1 s ≤
      tbsgDiscValue (restrictMaxTBSG G M₂ hM₂) hγ0 hγ1 s := by
  obtain ⟨σ₁, _, hσ₁_opt, _, _, _, _, _⟩ :=
    tbsg_disc_pure_positional_determinacy (restrictMaxTBSG G M₁ hM₁) hγ0 hγ1
  let σG : PurePosMaxPolicy G :=
    { act := σ₁.act
      mem_avail := fun t ht ↦ ((hM₁ t).1 ht).2 (σ₁.mem_avail t ht) }
  have hσG_feas2 : IsFeasibleInMask G M₂ σG := fun t ht ↦ hsub t (σ₁.mem_avail t ht)
  rw [← tbsgDiscValue_fixMax_eq_restrictMax_of_opt G hγ0 hγ1 hM₁ σ₁ hσ₁_opt s]
  exact fixMax_le_restrictMax G hγ0 hγ1 hM₂ hσG_feas2 s

/-- **Probability-1 Optimality of `randomFacetRun`**: every policy `(σ_out, c)` in the support of
`randomFacetRun G hγ0 hγ1 d M hM σ hσ` (with `(nonBasisFacets G M σ).card ≤ d`) is feasible in `M`
and achieves the exact optimal discounted value `tbsgDiscValue (restrictMaxTBSG G M hM)`. -/
theorem randomFacetRun_prob_one_optimal (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ (d : ℕ) (M : S → Finset A) (hM : IsValidMask G M)
      (σ : PurePosMaxPolicy G) (hσ : IsFeasibleInMask G M σ)
      (_hd : (nonBasisFacets G M σ).card ≤ d)
      (σ_out : PurePosMaxPolicy G) (c : ℕ),
      (σ_out, c) ∈ (randomFacetRun G hγ0 hγ1 d M hM σ hσ).support →
      IsFeasibleInMask G M σ_out ∧
      ∀ s, tbsgDiscValue (fixMaxTBSG G σ_out) hγ0 hγ1 s =
        tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1 s := by
  intro d
  induction d with
  | zero =>
    intro M hM σ hσ hd σ_out c hmem
    simp only [randomFacetRun, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    refine ⟨hσ, fun s ↦ ?_⟩
    have hF0 : nonBasisFacets G M σ_out = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hd)
    have heq_game : fixMaxTBSG G σ_out = restrictMaxTBSG G M hM := by
      refine tbsg_eq_of_fields rfl ?_ rfl rfl rfl
      funext t
      by_cases hm : G.isMax t = true
      · rw [fixMaxTBSG_avail_max G σ_out t hm]
        change {σ_out.act t hm} = M t
        ext a
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact hσ t hm
        · intro ha
          by_contra hne
          have hmemF : (t, a) ∈ nonBasisFacets G M σ_out :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hm, ha, hne⟩⟩
          rw [hF0] at hmemF; exact Finset.notMem_empty _ hmemF
      · have hmf := Bool.eq_false_iff.mpr hm
        rw [fixMaxTBSG_avail_min G σ_out t hmf]
        exact ((hM t).2 hmf).symm
    rw [heq_game]
  | succ d ih =>
    intro M hM σ hσ hd σ_out c hmem
    simp only [randomFacetRun] at hmem
    split_ifs at hmem with hF
    · rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨e, he_supp, hmem⟩ := hmem
      have he : e ∈ nonBasisFacets G M σ := (mem_support_uniformOfFinset_iff hF e).mp he_supp
      simp only [he, ↓reduceDIte] at hmem
      rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨σ₁, c₁⟩, h1_supp, hmem⟩ := hmem
      have hM' := isValidMask_eraseFacet hM hσ he
      have hd' : (nonBasisFacets G (eraseFacet M e) σ).card ≤ d := by
        rw [card_nonBasisFacets_eraseFacet he]
        have hpos : 0 < (nonBasisFacets G M σ).card := Finset.card_pos.mpr hF
        omega
      obtain ⟨hσ₁_feas', hσ₁_opt'⟩ := ih (eraseFacet M e) hM'.1 σ hM'.2 hd' σ₁ c₁ h1_supp
      have hσ₁_feas : IsFeasibleInMask G M σ₁ := fun s hs ↦ by
        have h1 := hσ₁_feas' s hs
        simp only [eraseFacet] at h1
        split_ifs at h1
        · exact Finset.erase_subset _ _ h1
        · exact h1
      split_ifs at hmem with himp
      · rw [PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨σ₂_out, c₂⟩, h2_supp, hpair⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨he_max, he_mem, _⟩ := (Finset.mem_filter.mp he).2
        have haG : e.2 ∈ G.avail e.1 := facet_mem_avail hM he
        let σ₂ := switchMaxPolicy G σ₁ e.1 e.2 haG
        have hM'' := (isValidMask_lockMaxState hM hσ he).1
        have hσ₂_feas : IsFeasibleInMask G (lockMaxState M e.1 e.2) σ₂ := fun s hs ↦ by
          simp only [lockMaxState, σ₂, switchMaxPolicy]
          split_ifs
          · exact Finset.mem_singleton_self _
          · exact hσ₁_feas s hs
        have hd'' : (nonBasisFacets G (lockMaxState M e.1 e.2) σ₂).card ≤ d := by
          have hlt := card_nonBasisFacets_lockMaxState_lt hM hσ hσ₁_feas he
          dsimp only [σ₂]
          omega
        obtain ⟨hout_feas'', hout_opt''⟩ := ih (lockMaxState M e.1 e.2) hM'' σ₂ hσ₂_feas hd''
          σ₂_out c₂ h2_supp
        have hout_feas : IsFeasibleInMask G M σ₂_out := fun s hs ↦ by
          have h1 := hout_feas'' s hs
          simp only [lockMaxState] at h1
          split_ifs at h1 with h
          · subst h; rw [Finset.mem_singleton] at h1; rwa [h1]
          · exact h1
        refine ⟨hout_feas, fun s ↦ ?_⟩
        rw [hout_opt'' s]
        apply le_antisymm
        · refine restrictMax_mono G hγ0 hγ1 hM'' hM (fun t ↦ ?_) s
          simp only [lockMaxState]
          split_ifs with h
          · subst h; exact Finset.singleton_subset_iff.mpr he_mem
          · exact Finset.Subset.refl _
        · -- Show every optimal policy `σ*` of `G|_M` must play `e.2` at `e.1`!
          obtain ⟨σs, _, hσs_opt, _, _, _, _, _⟩ :=
            tbsg_disc_pure_positional_determinacy (restrictMaxTBSG G M hM) hγ0 hγ1
          let σsG : PurePosMaxPolicy G :=
            { act := σs.act, mem_avail := fun t ht ↦ ((hM t).1 ht).2 (σs.mem_avail t ht) }
          have hσs_feas : IsFeasibleInMask G M σsG := fun t ht ↦ σs.mem_avail t ht
          have hσs_val : ∀ t, tbsgDiscValue (fixMaxTBSG G σsG) hγ0 hγ1 t =
              tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1 t :=
            tbsgDiscValue_fixMax_eq_restrictMax_of_opt G hγ0 hγ1 hM σs hσs_opt
          have hσs_eq_e2 : σsG.act e.1 he_max = e.2 := by
            by_contra hne
            have hfeas' : IsFeasibleInMask G (eraseFacet M e) σsG := fun t ht ↦ by
              simp only [eraseFacet]
              split_ifs with h
              · subst h; exact Finset.mem_erase.mpr ⟨hne, hσs_feas e.1 ht⟩
              · exact hσs_feas t ht
            have h1 := fixMax_le_restrictMax G hγ0 hγ1 hM'.1 hfeas' e.1
            have h2 := (switchMaxPolicy_strict_sum G hγ0 hγ1 σ₁ he_max haG himp.1).2.1
            have hσ₂_feasM : IsFeasibleInMask G M σ₂ := fun t ht ↦ by
              simp only [σ₂, switchMaxPolicy]
              split_ifs with h
              · subst h; exact he_mem
              · exact hσ₁_feas t ht
            have h3 := fixMax_le_restrictMax G hγ0 hγ1 hM hσ₂_feasM e.1
            rw [hσs_val e.1] at h1
            rw [hσ₁_opt' e.1] at h2
            linarith
          have hσs_feas'' : IsFeasibleInMask G (lockMaxState M e.1 e.2) σsG := fun t ht ↦ by
            simp only [lockMaxState]
            split_ifs with h
            · subst h; rw [Finset.mem_singleton]; exact hσs_eq_e2
            · exact hσs_feas t ht
          rw [← hσs_val s]
          exact fixMax_le_restrictMax G hγ0 hγ1 hM'' hσs_feas'' s
      · rw [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        have hnot_imp : bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G σ_out) hγ0 hγ1) e.1 e.2 ≤
            tbsgDiscValue (fixMaxTBSG G σ_out) hγ0 hγ1 e.1 := by
          by_contra hgt
          push Not at hgt
          exact himp ⟨hgt, hσ₁_feas⟩
        refine ⟨hσ₁_feas, fun s ↦ ?_⟩
        -- Show `v₁ = tbsgDiscValue (restrictMaxTBSG G M' hM'.1)` is already a fixed point of
        -- `shapleyOp (G|_M)`!
        let v₁ := tbsgDiscValue (fixMaxTBSG G σ_out) hγ0 hγ1
        have hv1_eq' : v₁ = tbsgDiscValue (restrictMaxTBSG G (eraseFacet M e) hM'.1) hγ0 hγ1 :=
          funext hσ₁_opt'
        have hfp : Function.IsFixedPt (shapleyOp (restrictMaxTBSG G M hM) γ) v₁ := by
          ext t
          have hfix' := congrFun (shapleyOp_tbsgDiscValue (restrictMaxTBSG G (eraseFacet M e) hM'.1)
            hγ0 hγ1) t
          rw [← hv1_eq'] at hfix'
          by_cases hm : G.isMax t = true
          · rw [shapleyOp_of_isMax (restrictMaxTBSG G M hM) γ v₁ t hm]
            rw [shapleyOp_of_isMax (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t hm] at hfix'
            apply le_antisymm
            · refine Finset.sup'_le _ _ fun a ha ↦ ?_
              by_cases hte : t = e.1 ∧ a = e.2
              · obtain ⟨rfl, rfl⟩ := hte
                have hb : bellmanStep (restrictMaxTBSG G M hM) γ v₁ e.1 e.2 =
                    bellmanStep G γ v₁ e.1 e.2 := by
                  rw [bellmanStep_eq, bellmanStep_eq]; rfl
                rw [hb]; exact hnot_imp
              · have ha' : a ∈ (restrictMaxTBSG G (eraseFacet M e) hM'.1).avail t := by
                  simp only [restrictMaxTBSG, eraseFacet]
                  split_ifs with ht1
                  · exact Finset.mem_erase.mpr ⟨fun ha2 ↦ hte ⟨ht1, ha2⟩, ha⟩
                  · exact ha
                have hb : bellmanStep (restrictMaxTBSG G M hM) γ v₁ t a =
                    bellmanStep (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t a := by
                  rw [bellmanStep_eq, bellmanStep_eq]; rfl
                rw [hb, ← hfix']
                exact Finset.le_sup'
                  (bellmanStep (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t) ha'
            · rw [← hfix']
              refine Finset.sup'_le _ _ fun a ha' ↦ ?_
              have ha : a ∈ (restrictMaxTBSG G M hM).avail t := by
                simp only [restrictMaxTBSG, eraseFacet] at ha' ⊢
                split_ifs at ha'
                · exact Finset.erase_subset _ _ ha'
                · exact ha'
              have hb : bellmanStep (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t a =
                  bellmanStep (restrictMaxTBSG G M hM) γ v₁ t a := by
                rw [bellmanStep_eq, bellmanStep_eq]; rfl
              rw [hb]
              exact Finset.le_sup' (bellmanStep (restrictMaxTBSG G M hM) γ v₁ t) ha
          · have hmf := Bool.eq_false_iff.mpr hm
            rw [shapleyOp_of_isMin (restrictMaxTBSG G M hM) γ v₁ t hmf]
            rw [shapleyOp_of_isMin (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t hmf] at hfix'
            have hav : (restrictMaxTBSG G M hM).avail t =
                (restrictMaxTBSG G (eraseFacet M e) hM'.1).avail t := by
              simp only [restrictMaxTBSG, (hM t).2 hmf, (hM'.1 t).2 hmf]
            rw [← hfix']
            apply le_antisymm
            · refine Finset.le_inf' _ _ fun b hb' ↦ ?_
              have hb : b ∈ (restrictMaxTBSG G M hM).avail t := hav.symm ▸ hb'
              have h2 : bellmanStep (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t b =
                  bellmanStep (restrictMaxTBSG G M hM) γ v₁ t b := by
                rw [bellmanStep_eq, bellmanStep_eq]; rfl
              rw [h2]; exact Finset.inf'_le _ hb
            · refine Finset.le_inf' _ _ fun b hb ↦ ?_
              have hb' : b ∈ (restrictMaxTBSG G (eraseFacet M e) hM'.1).avail t := hav ▸ hb
              have h2 : bellmanStep (restrictMaxTBSG G M hM) γ v₁ t b =
                  bellmanStep (restrictMaxTBSG G (eraseFacet M e) hM'.1) γ v₁ t b := by
                rw [bellmanStep_eq, bellmanStep_eq]; rfl
              rw [h2]; exact Finset.inf'_le _ hb'
        have hdist : dist v₁ (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1) ≤
            γ * dist v₁ (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1) := by
          calc dist v₁ (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1)
              = dist (shapleyOp (restrictMaxTBSG G M hM) γ v₁)
                  (shapleyOp (restrictMaxTBSG G M hM) γ
                    (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1)) := by
                rw [hfp, shapleyOp_tbsgDiscValue]
            _ ≤ γ * dist v₁ (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1) :=
                (shapleyOp_contracting (restrictMaxTBSG G M hM) hγ0 hγ1).2.dist_le_mul
                  v₁ (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1)
        have h0 : dist v₁ (tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1) = 0 := by
          nlinarith [dist_nonneg (x := v₁) (y := tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1)]
        exact congrFun (dist_eq_zero.mp h0) s
    · rw [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      have hF0 : nonBasisFacets G M σ_out = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      refine ⟨hσ, fun s ↦ ?_⟩
      have heq_game : fixMaxTBSG G σ_out = restrictMaxTBSG G M hM := by
        refine tbsg_eq_of_fields rfl ?_ rfl rfl rfl
        funext t
        by_cases hm : G.isMax t = true
        · rw [fixMaxTBSG_avail_max G σ_out t hm]
          change {σ_out.act t hm} = M t
          ext a
          simp only [Finset.mem_singleton]
          constructor
          · rintro rfl; exact hσ t hm
          · intro ha
            by_contra hne
            have hmemF : (t, a) ∈ nonBasisFacets G M σ_out :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hm, ha, hne⟩⟩
            rw [hF0] at hmemF; exact Finset.notMem_empty _ hmemF
        · have hmf := Bool.eq_false_iff.mpr hm
          rw [fixMaxTBSG_avail_min G σ_out t hmf]
          exact ((hM t).2 hmf).symm
      rw [heq_game]


end RandomFacet

end Papers.arxiv_2312_13912

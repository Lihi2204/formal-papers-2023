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

public import Papers.arxiv_2312_13912.RandomFacetCore

/-!
# Sub-Exponential Randomized Algorithm for Polytopic RMDPs (Corollary 3 & Remark 1)

This module proves the Halman/Ludwig expected Min-MDP solve bounds for `randomFacetRun`
(`randomFacetRun_expectedCalls_bounds`) and derives Corollary 3 (`\label{cor:subexp}`,
`main.tex:368-371`: `rmdp_subexp_randomized_solver`) together with its discounted-sum counterpart
from Remark 1 & Appendix C (`rmdp_disc_subexp_randomized_solver`).
-/

public section

open Finset Matrix
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)
open scoped Nat

namespace Papers.arxiv_2312_13912

section RandomFacetAnalysis

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Free Max states: Max states with at least 2 available actions in mask `M`. -/
def freeMaxStates (G : TBSG S A) (M : S → Finset A) : Finset S :=
  Finset.univ.filter fun s ↦ G.isMax s = true ∧ 2 ≤ (M s).card

private lemma isValidMask_eraseFacet_of_two {G : TBSG S A} {M : S → Finset A}
    (hM : IsValidMask G M) {s : S} (hs : G.isMax s = true) (h2 : 2 ≤ (M s).card) (a : A) :
    IsValidMask G (eraseFacet M (s, a)) := fun t ↦
  ⟨fun ht ↦ by
    simp only [eraseFacet_apply]
    split_ifs with h
    · rw [h]
      have hcard : 1 ≤ ((M s).erase a).card := by
        have hge := Finset.pred_card_le_card_erase (s := M s) (a := a)
        omega
      exact ⟨Finset.card_pos.mp (by omega), (Finset.erase_subset _ _).trans ((hM s).1 hs).2⟩
    · exact (hM t).1 ht,
   fun ht ↦ by
    simp only [eraseFacet_apply]
    split_ifs with h
    · rw [h, hs] at ht; cases ht
    · exact (hM t).2 ht⟩

/-- A free Max state `s` is *hidden-locked* for `(M, σ)` if forcing Max to avoid `σ(s)` yields a
strictly smaller optimal value sum than `σ` itself. -/
def isHiddenLocked (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (M : S → Finset A) (hM : IsValidMask G M) (σ : PurePosMaxPolicy G) (s : S) : Prop :=
  ∃ (hs : G.isMax s = true) (h2 : 2 ≤ (M s).card),
    ∑ t : S, tbsgDiscValue (restrictMaxTBSG G (eraseFacet M (s, σ.act s hs))
      (isValidMask_eraseFacet_of_two hM hs h2 (σ.act s hs))) hγ0 hγ1 t <
      ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 t

/-- Live (non-hidden-locked) free Max states of `(M, σ)`. -/
noncomputable def liveMaxStates (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (M : S → Finset A) (hM : IsValidMask G M) (σ : PurePosMaxPolicy G) : Finset S := by
  classical
  exact (freeMaxStates G M).filter fun s ↦ ¬ isHiddenLocked G hγ0 hγ1 M hM σ s

private lemma liveMaxStates_subset_of_improved (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M₁ M : S → Finset A} (hM₁ : IsValidMask G M₁) (hM : IsValidMask G M)
    (hsub : ∀ s, M₁ s ⊆ M s)
    {σ σ₁ : PurePosMaxPolicy G} (hσ₁ : IsFeasibleInMask G M₁ σ₁)
    (himp : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 t ≤
      ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 t) :
    liveMaxStates G hγ0 hγ1 M₁ hM₁ σ₁ ⊆ liveMaxStates G hγ0 hγ1 M hM σ := by
  classical
  intro s hs
  simp only [liveMaxStates, freeMaxStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  obtain ⟨⟨hmax, hcard1⟩, hnotlock1⟩ := hs
  have hcard : 2 ≤ (M s).card := hcard1.trans (Finset.card_le_card (hsub s))
  refine ⟨⟨hmax, hcard⟩, fun hlock ↦ hnotlock1 ?_⟩
  obtain ⟨hs', hcard', hlt⟩ := hlock
  have hMer := isValidMask_eraseFacet_of_two hM hs' hcard' (σ.act s hs')
  have hact_eq : σ₁.act s hmax = σ.act s hs' := by
    by_contra hne
    have hfeas_er : IsFeasibleInMask G (eraseFacet M (s, σ.act s hs')) σ₁ := fun t ht ↦ by
      simp only [eraseFacet_apply]
      split_ifs with h
      · subst h; exact Finset.mem_erase.mpr ⟨hne, hsub t (hσ₁ t ht)⟩
      · exact hsub t (hσ₁ t ht)
    have hle : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 t ≤
        ∑ t : S, tbsgDiscValue (restrictMaxTBSG G (eraseFacet M (s, σ.act s hs')) hMer)
          hγ0 hγ1 t :=
      Finset.sum_le_sum fun t _ ↦ fixMax_le_restrictMax G hγ0 hγ1 hMer hfeas_er t
    linarith
  refine ⟨hmax, hcard1, ?_⟩
  have hM1er := isValidMask_eraseFacet_of_two hM₁ hmax hcard1 (σ₁.act s hmax)
  have hsub_er : ∀ t, eraseFacet M₁ (s, σ₁.act s hmax) t ⊆ eraseFacet M (s, σ.act s hs') t := by
    intro t
    simp only [eraseFacet_apply]
    split_ifs with h
    · rw [hact_eq]; exact Finset.erase_subset_erase _ (hsub t)
    · exact hsub t
  have hmono : ∑ t : S, tbsgDiscValue (restrictMaxTBSG G (eraseFacet M₁ (s,
      σ₁.act s hmax)) hM1er) hγ0 hγ1 t ≤
      ∑ t : S, tbsgDiscValue (restrictMaxTBSG G (eraseFacet M (s, σ.act s hs')) hMer) hγ0 hγ1 t :=
    Finset.sum_le_sum fun t _ ↦ restrictMax_mono G hγ0 hγ1 hM1er hMer hsub_er t
  linarith

/-- **Expected Min-MDP Solve Count of `randomFacetRun` (Halman / MSW & Ludwig Bounds)**:
starting from mask `M` and feasible policy `σ` with `d = (nonBasisFacets G M σ).card` and
`k = (liveMaxStates G hγ0 hγ1 M hM σ).card`:
1. In general, `expectedMinMDPCalls ≤ halmanBound d k`.
2. When every Max state has at most 2 actions (`∀ s, G.isMax s = true → (M s).card ≤ 2`),
   `expectedMinMDPCalls ≤ ludwigBound k`. -/
theorem randomFacetRun_expectedCalls_bounds (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ (d : ℕ) (M : S → Finset A) (hM : IsValidMask G M)
      (σ : PurePosMaxPolicy G) (hσ : IsFeasibleInMask G M σ)
      (_hd : (nonBasisFacets G M σ).card ≤ d),
      expectedMinMDPCalls (randomFacetRun G hγ0 hγ1 d M hM σ hσ) ≤
        halmanBound (nonBasisFacets G M σ).card (liveMaxStates G hγ0 hγ1 M hM σ).card ∧
      ((∀ s, G.isMax s = true → (M s).card ≤ 2) →
        expectedMinMDPCalls (randomFacetRun G hγ0 hγ1 d M hM σ hσ) ≤
          ludwigBound (liveMaxStates G hγ0 hγ1 M hM σ).card) := by
  classical
  intro d
  induction d with
  | zero =>
    intro M hM σ hσ hd
    have hF0 : (nonBasisFacets G M σ).card = 0 := Nat.le_zero.mp hd
    simp only [randomFacetRun_zero, expectedMinMDPCalls_pure, Nat.cast_one, hF0,
      halmanBound_zero_left]
    exact ⟨le_rfl, fun _ ↦ one_le_ludwigBound _⟩
  | succ d ih =>
    intro M hM σ hσ hd
    let F := nonBasisFacets G M σ
    let L := liveMaxStates G hγ0 hγ1 M hM σ
    by_cases hF : F.Nonempty
    · have hFpos : 0 < F.card := Finset.card_pos.mpr hF
      -- Fix a single optimal pure positional Max policy `σ*` of `G|_M`
      obtain ⟨σs, _, hσs_opt, _, _, _, _, _⟩ :=
        tbsg_disc_pure_positional_determinacy (restrictMaxTBSG G M hM) hγ0 hγ1
      let σsG : PurePosMaxPolicy G :=
        { act := σs.act, mem_avail := fun t ht ↦ ((hM t).1 ht).2 (σs.mem_avail t ht) }
      have hσs_feas : IsFeasibleInMask G M σsG := fun t ht ↦ σs.mem_avail t ht
      have hσs_val : ∀ t, tbsgDiscValue (fixMaxTBSG G σsG) hγ0 hγ1 t =
          tbsgDiscValue (restrictMaxTBSG G M hM) hγ0 hγ1 t :=
        tbsgDiscValue_fixMax_eq_restrictMax_of_opt G hγ0 hγ1 hM σs hσs_opt
      -- Triggerable facets: `T_trig = {e ∈ F | e.1 ∈ L ∧ e.2 = σ*(e.1)}`, card `≤ L.card`
      let score : S × A → ℝ := fun e ↦
        if he : e ∈ F then
          ∑ t : S, tbsgDiscValue (restrictMaxTBSG G (eraseFacet M e)
            (isValidMask_eraseFacet hM hσ he).1) hγ0 hγ1 t
        else 0
      let Ttrig : Finset (S × A) :=
        F.filter fun e ↦ e.1 ∈ L ∧ ∃ hs : G.isMax e.1 = true, e.2 = σsG.act e.1 hs
      -- Show `Ttrig.card ≤ L.card` via injectivity of `Prod.fst` on `Ttrig`
      have hTtrig_inj : Set.InjOn Prod.fst (Ttrig : Set (S × A)) := by
        rintro ⟨s₁, a₁⟩ he1 ⟨s₂, a₂⟩ he2 hfst
        obtain ⟨_, _, hs1, ha1⟩ := Finset.mem_filter.mp he1
        obtain ⟨_, _, hs2, ha2⟩ := Finset.mem_filter.mp he2
        dsimp only at hfst hs1 ha1 hs2 ha2
        subst hfst
        ext
        · rfl
        · rw [ha1, ha2]
      have hTtrig_sub : Ttrig.image Prod.fst ⊆ L := by
        intro s hs
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_filter.mp he).2.1
      have hTtrig_card : Ttrig.card ≤ L.card := by
        rw [← Finset.card_image_of_injOn hTtrig_inj]
        exact Finset.card_le_card hTtrig_sub
      -- Key lemma: if `e ∈ F` and `e ∉ Ttrig`, Call 2 NEVER fires for any `(σ₁, c₁)` from Call 1!
      have hno_call2 : ∀ (e : S × A) (he : e ∈ F), e ∉ Ttrig →
          ∀ (σ₁ : PurePosMaxPolicy G) (c₁ : ℕ),
            (σ₁, c₁) ∈ (randomFacetRun G hγ0 hγ1 d (eraseFacet M e)
              (isValidMask_eraseFacet hM hσ he).1 σ (isValidMask_eraseFacet hM hσ he).2).support →
            ¬ (tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 e.1 <
              bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1) e.1 e.2 ∧
              IsFeasibleInMask G M σ₁) := by
        intro e he henot σ₁ c₁ h1_supp ⟨himp, hfeas1⟩
        have hM' := isValidMask_eraseFacet hM hσ he
        have hd' : (nonBasisFacets G (eraseFacet M e) σ).card ≤ d := by
          rw [card_nonBasisFacets_eraseFacet he]; omega
        obtain ⟨_, hσ₁_opt'⟩ := randomFacetRun_prob_one_optimal G hγ0 hγ1 d _ hM'.1 σ hM'.2 hd'
          σ₁ c₁ h1_supp
        obtain ⟨he_max, he_mem, he_ne⟩ := mem_nonBasisFacets.mp he
        have haG : e.2 ∈ G.avail e.1 := ((hM e.1).1 he_max).2 he_mem
        have hσ₂_strict := switchMaxPolicy_strict_sum G hγ0 hγ1 σ₁ he_max haG himp
        let σ₂ := switchMaxPolicy G σ₁ e.1 e.2 haG
        have hσ₂_feas : IsFeasibleInMask G M σ₂ := fun t ht ↦ by
          simp only [σ₂, switchMaxPolicy_act]; split_ifs with h
          · subst h; exact he_mem
          · exact hfeas1 t ht
        -- Case 1: `e.2 ≠ σsG.act e.1 he_max` -> `σsG` feasible in `eraseFacet M e` ->
        -- contradiction!
        by_cases ha_eq : e.2 = σsG.act e.1 he_max
        · -- Then `e.1 ∉ L`, so `e.1` is hidden-locked in `(M, σ)`!
          have he1_notL : e.1 ∉ L := fun hL ↦ henot (Finset.mem_filter.mpr ⟨he, hL, he_max, ha_eq⟩)
          have hcard2 : 2 ≤ (M e.1).card :=
            Finset.one_lt_card.mpr ⟨e.2, he_mem, σ.act e.1 he_max, hσ e.1 he_max, he_ne⟩
          have hlock : isHiddenLocked G hγ0 hγ1 M hM σ e.1 := by
            by_contra hnl
            exact he1_notL (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_max, hcard2⟩, hnl⟩)
          obtain ⟨hs', hcard', hlt_lock⟩ := hlock
          have hMer := isValidMask_eraseFacet_of_two hM hs' hcard' (σ.act e.1 hs')
          have hσ₂_er : IsFeasibleInMask G (eraseFacet M (e.1, σ.act e.1 hs')) σ₂ := fun t ht ↦ by
            simp only [eraseFacet_apply, σ₂, switchMaxPolicy_act]
            split_ifs with h
            · subst h; exact Finset.mem_erase.mpr ⟨he_ne, he_mem⟩
            · exact hfeas1 t ht
          have hle_er : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 t ≤
              ∑ t : S, tbsgDiscValue (restrictMaxTBSG G (eraseFacet M (e.1,
                σ.act e.1 hs')) hMer) hγ0 hγ1 t :=
            Finset.sum_le_sum fun t _ ↦ fixMax_le_restrictMax G hγ0 hγ1 hMer hσ₂_er t
          have hσ_le_σ1 : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 t ≤
              ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 t :=
            Finset.sum_le_sum fun t _ ↦ by
              rw [hσ₁_opt' t]; exact fixMax_le_restrictMax G hγ0 hγ1 hM'.1 hM'.2 t
          linarith [hσ₂_strict.2.2]
        · have hσs_er : IsFeasibleInMask G (eraseFacet M e) σsG := fun t ht ↦ by
            simp only [eraseFacet_apply]
            split_ifs with h
            · subst h; exact Finset.mem_erase.mpr ⟨Ne.symm ha_eq, hσs_feas e.1 ht⟩
            · exact hσs_feas t ht
          have h1 := fixMax_le_restrictMax G hγ0 hγ1 hM'.1 hσs_er e.1
          have h2 := fixMax_le_restrictMax G hγ0 hγ1 hM hσ₂_feas e.1
          rw [hσs_val e.1] at h1
          rw [hσ₁_opt' e.1] at hσ₂_strict
          linarith [hσ₂_strict.2.1]
      -- Key lemma for `e ∈ Ttrig`: rank `rank e = |{e' ∈ Ttrig | score e' < score e}|` (even
      -- simpler:
      -- sort `Ttrig` as an injection `Fin Ttrig.card ↪ S × A` with monotone `score`!)
      -- Actually `Ttrig.sort (fun e₁ e₂ ↦ score e₁ ≤ score e₂)` gives a `Nodup` list of `Ttrig`
      -- sorted by `score`!
      -- Even simpler without `Finset.sort`: define strict-or-tie rank using any linear order on `S
      -- × A`,
      -- OR count `behind e := {e' ∈ Ttrig | score e' < score e ∨ (score e' = score e ∧ ...)}` using
      -- `Fintype.equivFin (S × A)`!
      let eIdx := Fintype.equivFin (S × A)
      let prec (e₁ e₂ : S × A) : Prop :=
        score e₁ < score e₂ ∨ (score e₁ = score e₂ ∧ (eIdx e₁).1 < (eIdx e₂).1)
      let rank (e : S × A) : ℕ := (Ttrig.filter fun e' ↦ prec e' e).card
      -- Show `rank` maps `Ttrig` injectively into `Finset.range Ttrig.card`!
      have hrank_lt : ∀ e ∈ Ttrig, rank e < Ttrig.card := fun e he ↦ by
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
          ⟨e, he, ?_⟩)
        simp only [Finset.mem_filter, prec, lt_irrefl, and_false, or_self, and_false,
          not_false_eq_true]
      have hrank_inj : Set.InjOn rank (Ttrig : Set (S × A)) := by
        intro e₁ he1 e₂ he2 hr
        by_contra hne
        have htot : prec e₁ e₂ ∨ prec e₂ e₁ := by
          rcases lt_trichotomy (score e₁) (score e₂) with h | h | h
          · exact Or.inl (Or.inl h)
          · have hi : (eIdx e₁).1 ≠ (eIdx e₂).1 := fun heq ↦
              hne (eIdx.injective (Fin.ext heq))
            rcases lt_or_gt_of_ne hi with hlt | hgt
            · exact Or.inl (Or.inr ⟨h, hlt⟩)
            · exact Or.inr (Or.inr ⟨h.symm, hgt⟩)
          · exact Or.inr (Or.inl h)
        have htrans : ∀ a b c, prec a b → prec b c → prec a c := by
          intro a b c hab hbc
          rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
          · exact Or.inl (h1.trans h2)
          · exact Or.inl (h2 ▸ h1)
          · exact Or.inl (h1 ▸ h2)
          · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩
        rcases htot with h12 | h21
        · have hlt : rank e₁ < rank e₂ := Finset.card_lt_card
            (Finset.ssubset_iff_of_subset
              (fun x hx ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hx).1, htrans x e₁ e₂ (Finset.mem_filter.mp hx).2 h12⟩)
              |>.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he1, h12⟩, by simp [prec]⟩)
          omega
        · have hlt : rank e₂ < rank e₁ := Finset.card_lt_card
            (Finset.ssubset_iff_of_subset
              (fun x hx ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hx).1, htrans x e₂ e₁ (Finset.mem_filter.mp hx).2 h21⟩)
              |>.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he2, h21⟩, by simp [prec]⟩)
          omega
      -- Key lemma for Call 2 on `e ∈ Ttrig`: `(liveMaxStates M'' σ₂).card + (rank e + 1) ≤ L.card`!
      have hcall2_live : ∀ (e : S × A) (he : e ∈ Ttrig) (σ₁ : PurePosMaxPolicy G) (c₁ : ℕ),
          (σ₁, c₁) ∈ (randomFacetRun G hγ0 hγ1 d (eraseFacet M e)
            (isValidMask_eraseFacet hM hσ (Finset.mem_filter.mp he).1).1 σ
            (isValidMask_eraseFacet hM hσ (Finset.mem_filter.mp he).1).2).support →
          ∀ (_himp : tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 e.1 <
              bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1) e.1 e.2 ∧
              IsFeasibleInMask G M σ₁),
            let σ₂ := switchMaxPolicy G σ₁ e.1 e.2
              (facet_mem_avail hM (Finset.mem_filter.mp he).1)
            let hM'' := (isValidMask_lockMaxState hM hσ (Finset.mem_filter.mp he).1).1
            (liveMaxStates G hγ0 hγ1 (lockMaxState M e.1 e.2) hM'' σ₂).card ≤
              L.card - (rank e + 1) := by
        intro e he σ₁ c₁ h1_supp ⟨himp, hfeas1⟩
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        obtain ⟨he_max, he_mem, _⟩ := mem_nonBasisFacets.mp heF
        have haG : e.2 ∈ G.avail e.1 := facet_mem_avail hM heF
        let σ₂ := switchMaxPolicy G σ₁ e.1 e.2 haG
        let M'' := lockMaxState M e.1 e.2
        have hM'' := (isValidMask_lockMaxState hM hσ heF).1
        have hM' := isValidMask_eraseFacet hM hσ heF
        have hd' : (nonBasisFacets G (eraseFacet M e) σ).card ≤ d := by
          rw [card_nonBasisFacets_eraseFacet heF]; omega
        obtain ⟨_, hσ₁_opt'⟩ := randomFacetRun_prob_one_optimal G hγ0 hγ1 d _ hM'.1 σ hM'.2 hd'
          σ₁ c₁ h1_supp
        have hσ₂_strict := switchMaxPolicy_strict_sum G hγ0 hγ1 σ₁ he_max haG himp
        have hσ₂_feas'' : IsFeasibleInMask G M'' σ₂ := fun t ht ↦ by
          simp only [M'', lockMaxState_apply, σ₂, switchMaxPolicy_act]
          split_ifs
          · exact Finset.mem_singleton_self _
          · exact hfeas1 t ht
        have hsub'' : ∀ t, M'' t ⊆ M t := fun t ↦ by
          simp only [M'', lockMaxState_apply]; split_ifs with h
          · subst h; exact Finset.singleton_subset_iff.mpr he_mem
          · exact Finset.Subset.refl _
        have hσ_le_σ2 : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 t ≤
            ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 t := by
          have h1 : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 t ≤
              ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 t :=
            Finset.sum_le_sum fun t _ ↦ by
              rw [hσ₁_opt' t]; exact fixMax_le_restrictMax G hγ0 hγ1 hM'.1 hM'.2 t
          linarith [hσ₂_strict.2.2]
        have hsubL : liveMaxStates G hγ0 hγ1 M'' hM'' σ₂ ⊆ L :=
          liveMaxStates_subset_of_improved G hγ0 hγ1 hM'' hM hsub'' hσ₂_feas'' hσ_le_σ2
        -- Build the excluded subset `Excl := (Ttrig.filter (prec · e) ∪ {e}).image Prod.fst ⊆ L`
        let Sprec := (Ttrig.filter fun e' ↦ prec e' e) ∪ {e}
        have he_not_prec : e ∉ Ttrig.filter fun e' ↦ prec e' e := by simp [prec]
        have hSprec_sub : Sprec ⊆ Ttrig := Finset.union_subset (Finset.filter_subset _ _)
          (Finset.singleton_subset_iff.mpr he)
        have hSprec_card : Sprec.card = rank e + 1 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr he_not_prec),
            Finset.card_singleton]
        let Excl := Sprec.image Prod.fst
        have hExcl_card : Excl.card = rank e + 1 := by
          rw [Finset.card_image_of_injOn (hTtrig_inj.mono (by exact_mod_cast hSprec_sub)),
            hSprec_card]
        have hExcl_sub : Excl ⊆ L :=
          (Finset.image_subset_image hSprec_sub).trans hTtrig_sub
        have hdisj : Disjoint (liveMaxStates G hγ0 hγ1 M'' hM'' σ₂) Excl := by
          rw [Finset.disjoint_left]
          intro s hs_live hs_excl
          obtain ⟨e', he'_mem, rfl⟩ := Finset.mem_image.mp hs_excl
          rw [Finset.mem_union, Finset.mem_singleton] at he'_mem
          rcases he'_mem with he'_prec | rfl
          · obtain ⟨he'_T, hprec⟩ := Finset.mem_filter.mp he'_prec
            have he'F : e' ∈ F := (Finset.mem_filter.mp he'_T).1
            have hscore_le : score e' ≤ score e := by
              rcases hprec with hlt | ⟨heq, _⟩
              · exact hlt.le
              · exact heq.le
            have hscore_lt_σ2 : score e' < ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 t := by
              have hsc_e : score e = ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₁) hγ0 hγ1 t := by
                simp only [score, heF, ↓reduceDIte]
                exact Finset.sum_congr rfl fun t _ ↦ (hσ₁_opt' t).symm
              linarith [hσ₂_strict.2.2]
            -- So `σ₂` MUST play `e'.2` at `e'.1` and `e'.1` MUST be hidden-locked in `(M'', σ₂)`!
            simp only [liveMaxStates, freeMaxStates, Finset.mem_filter, Finset.mem_univ,
              true_and] at hs_live
            obtain ⟨⟨hmax', hcard''⟩, hnotlock''⟩ := hs_live
            have hσ2_act : σ₂.act e'.1 hmax' = e'.2 := by
              by_contra hne
              have hfeas_er : IsFeasibleInMask G (eraseFacet M e') σ₂ := fun t ht ↦ by
                simp only [eraseFacet_apply]
                split_ifs with h
                · subst h; exact Finset.mem_erase.mpr ⟨hne, hsub'' e'.1 (hσ₂_feas'' e'.1 ht)⟩
                · exact hsub'' t (hσ₂_feas'' t ht)
              have hle : ∑ t : S, tbsgDiscValue (fixMaxTBSG G σ₂) hγ0 hγ1 t ≤ score e' := by
                simp only [score, he'F, ↓reduceDIte]
                exact Finset.sum_le_sum fun t _ ↦
                  fixMax_le_restrictMax G hγ0 hγ1 (isValidMask_eraseFacet hM hσ he'F).1 hfeas_er t
              linarith
            apply hnotlock''
            refine ⟨hmax', hcard'', ?_⟩
            have hM''er := isValidMask_eraseFacet_of_two hM'' hmax' hcard'' (σ₂.act e'.1 hmax')
            have hsub_er : ∀ t, eraseFacet M'' (e'.1, σ₂.act e'.1 hmax') t ⊆ eraseFacet M e' t := by
              intro t
              simp only [eraseFacet_apply]
              split_ifs with h
              · rw [hσ2_act]; exact Finset.erase_subset_erase _ (hsub'' t)
              · exact hsub'' t
            have hle_sc : ∑ t : S, tbsgDiscValue (restrictMaxTBSG G
                (eraseFacet M'' (e'.1, σ₂.act e'.1 hmax')) hM''er) hγ0 hγ1 t ≤ score e' := by
              simp only [score, he'F, ↓reduceDIte]
              exact Finset.sum_le_sum fun t _ ↦
                restrictMax_mono G hγ0 hγ1 hM''er (isValidMask_eraseFacet hM hσ he'F).1 hsub_er t
            linarith
          · -- `e.1` is locked to singleton `{e.2}` in `M''`, so `e.1 ∉ freeMaxStates G M''`!
            simp only [liveMaxStates, freeMaxStates, Finset.mem_filter, Finset.mem_univ,
              true_and, M'', lockMaxState_apply, ↓reduceIte, Finset.card_singleton] at hs_live
            omega
        have hcard_union := Finset.card_le_card (Finset.union_subset hsubL hExcl_sub)
        rw [Finset.card_union_of_disjoint hdisj, hExcl_card] at hcard_union
        dsimp only [M'', σ₂] at hcard_union
        omega
      -- Compute exact `expectedMinMDPCalls` of `randomFacetRun G hγ0 hγ1 (d + 1) M hM σ hσ`!
      let branchCalls : S × A → ℝ := fun e ↦
        if he : e ∈ F then
          let p₁ := randomFacetRun G hγ0 hγ1 d (eraseFacet M e)
            (isValidMask_eraseFacet hM hσ he).1 σ (isValidMask_eraseFacet hM hσ he).2
          expectedMinMDPCalls p₁ +
            ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1),
              (p₁ x).toReal *
                if himp : tbsgDiscValue (fixMaxTBSG G x.1) hγ0 hγ1 e.1 <
                    bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G x.1) hγ0 hγ1) e.1 e.2 ∧
                    IsFeasibleInMask G M x.1 then
                  expectedMinMDPCalls (randomFacetRun G hγ0 hγ1 d (lockMaxState M e.1 e.2)
                    (isValidMask_lockMaxState hM hσ he).1
                    (switchMaxPolicy G x.1 e.1 e.2 (facet_mem_avail hM he))
                    (fun s hs ↦ by
                      simp only [lockMaxState_apply, switchMaxPolicy_act]
                      split_ifs
                      · exact Finset.mem_singleton_self _
                      · exact himp.2 s hs))
                else 0
        else 0
      have hrec_eq : expectedMinMDPCalls (randomFacetRun G hγ0 hγ1 (d + 1) M hM σ hσ) =
          (1 / (F.card : ℝ)) * ∑ e ∈ F, branchCalls e := by
        rw [randomFacetRun_succ]
        have hFn : (nonBasisFacets G M σ).Nonempty := hF
        simp only [hFn, ↓reduceDIte]
        rw [expectedMinMDPCalls_bind_fin F (uniformOfFinset F hF)
          (fun a ha ↦ (mem_support_uniformOfFinset_iff hF a).mp ha) _ (B := 2 ^ (d + 1))]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have he' : e ∈ nonBasisFacets G M σ := he
          simp only [branchCalls, he', ↓reduceDIte, uniformOfFinset_apply F hF e, he, ↓reduceIte,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
          congr 1
          let p₁ := randomFacetRun G hγ0 hγ1 d (eraseFacet M e)
            (isValidMask_eraseFacet hM hσ he).1 σ (isValidMask_eraseFacet hM hσ he).2
          have hp1_sub : ∀ x ∈ p₁.support,
              x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1) :=
            fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
              (Nat.lt_succ_of_le (randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _ x hx))⟩
          rw [expectedMinMDPCalls_bind_fin _ p₁ hp1_sub _ (B := 2 ^ (d + 1))]
          · have hsplit :
                ∀ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1),
                (p₁ x).toReal * expectedMinMDPCalls (
                  if himp : tbsgDiscValue (fixMaxTBSG G x.1) hγ0 hγ1 e.1 <
                      bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G x.1) hγ0 hγ1) e.1 e.2 ∧
                      IsFeasibleInMask G M x.1 then
                    (randomFacetRun G hγ0 hγ1 d (lockMaxState M e.1 e.2)
                      (isValidMask_lockMaxState hM hσ he).1
                      (switchMaxPolicy G x.1 e.1 e.2 (facet_mem_avail hM he))
                      (fun s hs ↦ by
                        simp only [lockMaxState_apply, switchMaxPolicy_act]
                        split_ifs
                        · exact Finset.mem_singleton_self _
                        · exact himp.2 s hs)).map
                      fun res₂ ↦ (res₂.1, x.2 + res₂.2)
                  else PMF.pure (x.1, x.2)) =
                (p₁ x).toReal * (x.2 : ℝ) +
                  (p₁ x).toReal *
                    if himp : tbsgDiscValue (fixMaxTBSG G x.1) hγ0 hγ1 e.1 <
                        bellmanStep G γ (tbsgDiscValue (fixMaxTBSG G x.1) hγ0 hγ1) e.1 e.2 ∧
                        IsFeasibleInMask G M x.1 then
                      expectedMinMDPCalls (randomFacetRun G hγ0 hγ1 d (lockMaxState M e.1 e.2)
                        (isValidMask_lockMaxState hM hσ he).1
                        (switchMaxPolicy G x.1 e.1 e.2 (facet_mem_avail hM he))
                        (fun s hs ↦ by
                          simp only [lockMaxState_apply, switchMaxPolicy_act]
                          split_ifs
                          · exact Finset.mem_singleton_self _
                          · exact himp.2 s hs))
                    else 0 := by
              intro x _
              split_ifs with himp
              · rw [← mul_add]; congr 1
                exact expectedMinMDPCalls_map_add
                  (randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _)
              · rw [expectedMinMDPCalls_pure]; ring
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
              ← expectedMinMDPCalls_eq_sum (randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _)]
          · intro x hx y hy
            split_ifs at hy with himp
            · rw [PMF.mem_support_map_iff] at hy
              obtain ⟨z, hz, rfl⟩ := hy
              have h1 : x.2 ≤ 2 ^ d :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
              have h2 : z.2 ≤ 2 ^ d := randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _ z hz
              simp only [pow_succ, mul_two]; omega
            · rw [PMF.support_pure, Set.mem_singleton_iff] at hy
              subst hy
              have h1 : x.2 ≤ 2 ^ d :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).2)
              have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
              omega
        · intro e he y hy
          have he' : e ∈ nonBasisFacets G M σ := he
          simp only [he', ↓reduceDIte] at hy
          rw [PMF.mem_support_bind_iff] at hy
          obtain ⟨x, hx, hy⟩ := hy
          have h1 : x.2 ≤ 2 ^ d := randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _ x hx
          split_ifs at hy with himp
          · rw [PMF.mem_support_map_iff] at hy
            obtain ⟨z, hz, rfl⟩ := hy
            have h2 : z.2 ≤ 2 ^ d := randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _ z hz
            simp only [pow_succ, mul_two]; omega
          · rw [PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
            omega
      -- Now prove BOTH bounds (general `halmanBound` AND binary `ludwigBound`)!
      constructor
      · -- (1) General bound: `expectedMinMDPCalls ≤ halmanBound F.card L.card`
        rw [hrec_eq]
        have hterm_le : ∀ e ∈ F, branchCalls e ≤
            halmanBound (F.card - 1) L.card +
              if e ∈ Ttrig then halmanBound (F.card - 1) (L.card - (rank e + 1)) else 0 := by
          intro e he
          simp only [branchCalls, he, ↓reduceDIte]
          have hM' := isValidMask_eraseFacet hM hσ he
          have hd' : (nonBasisFacets G (eraseFacet M e) σ).card ≤ d := by
            rw [card_nonBasisFacets_eraseFacet he]; omega
          have hsub' : ∀ s, eraseFacet M e s ⊆ M s := fun s ↦ by
            simp only [eraseFacet_apply]
            split_ifs
            · exact Finset.erase_subset _ _
            · exact Finset.Subset.refl _
          have hL' : (liveMaxStates G hγ0 hγ1 (eraseFacet M e) hM'.1 σ).card ≤ L.card :=
            Finset.card_le_card
              (liveMaxStates_subset_of_improved G hγ0 hγ1 hM'.1 hM hsub' hM'.2 le_rfl)
          have h1 :
              expectedMinMDPCalls
                (randomFacetRun G hγ0 hγ1 d (eraseFacet M e) hM'.1 σ hM'.2) ≤
              halmanBound (F.card - 1) L.card := by
            have hih := (ih (eraseFacet M e) hM'.1 σ hM'.2 hd').1
            rw [card_nonBasisFacets_eraseFacet he] at hih
            exact hih.trans (halmanBound_mono_right (F.card - 1) hL')
          refine add_le_add h1 ?_
          let p₁ := randomFacetRun G hγ0 hγ1 d (eraseFacet M e) hM'.1 σ hM'.2
          by_cases heT : e ∈ Ttrig
          · simp only [heT, ↓reduceIte]
            calc ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1),
                  (p₁ x).toReal * _
                ≤ ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1),
                    (p₁ x).toReal * halmanBound (F.card - 1) (L.card - (rank e + 1)) := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  by_cases hx_supp : x ∈ p₁.support
                  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    split_ifs with himp
                    · let σ₂ := switchMaxPolicy G x.1 e.1 e.2 (facet_mem_avail hM he)
                      have hM'' := (isValidMask_lockMaxState hM hσ he).1
                      have hσ₂ : IsFeasibleInMask G (lockMaxState M e.1 e.2) σ₂ := fun s hs ↦ by
                        simp only [lockMaxState_apply, σ₂, switchMaxPolicy_act]
                        split_ifs
                        · exact Finset.mem_singleton_self _
                        · exact himp.2 s hs
                      have hcard_lt : (nonBasisFacets G (lockMaxState M e.1 e.2) σ₂).card ≤
                          F.card - 1 := by
                        have := card_nonBasisFacets_lockMaxState_lt hM hσ himp.2 he
                        dsimp only [F, σ₂]; omega
                      have hd'' : (nonBasisFacets G (lockMaxState M e.1 e.2) σ₂).card ≤ d := by
                        have := card_nonBasisFacets_lockMaxState_lt hM hσ himp.2 he
                        dsimp only [σ₂]; omega
                      have hih2 := (ih (lockMaxState M e.1 e.2) hM'' σ₂ hσ₂ hd'').1
                      have hlive2 := hcall2_live e heT x.1 x.2 hx_supp himp
                      exact hih2.trans ((halmanBound_mono_left hcard_lt _).trans
                        (halmanBound_mono_right (F.card - 1) hlive2))
                    · exact halmanBound_nonneg _ _
                  · rw [PMF.mem_support_iff, not_not] at hx_supp
                    change (p₁ x).toReal * _ ≤ (p₁ x).toReal * _
                    rw [hx_supp]; simp
              _ = halmanBound (F.card - 1) (L.card - (rank e + 1)) := by
                  rw [← Finset.sum_mul, sum_pmf_toReal_eq_one
                    (randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _), one_mul]
          · simp only [heT, ↓reduceIte]
            refine Finset.sum_nonpos fun x _ ↦ ?_
            by_cases hx_supp : x ∈ p₁.support
            · have hno := hno_call2 e he heT x.1 x.2 hx_supp
              simp [hno]
            · rw [PMF.mem_support_iff, not_not] at hx_supp
              change (p₁ x).toReal * _ ≤ 0
              rw [hx_supp]; simp
        have hsum_le : ∑ e ∈ F, branchCalls e ≤
            (F.card : ℝ) * halmanBound (F.card - 1) L.card +
              ∑ j ∈ Finset.range L.card, halmanBound (F.card - 1) j := by
          calc ∑ e ∈ F, branchCalls e
              ≤ ∑ e ∈ F, (halmanBound (F.card - 1) L.card +
                  if e ∈ Ttrig then halmanBound (F.card - 1) (L.card - (rank e + 1)) else 0) :=
                Finset.sum_le_sum hterm_le
            _ = (F.card : ℝ) * halmanBound (F.card - 1) L.card +
                  ∑ e ∈ Ttrig, halmanBound (F.card - 1) (L.card - (rank e + 1)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                  ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            _ ≤ (F.card : ℝ) * halmanBound (F.card - 1) L.card +
                  ∑ j ∈ Finset.range L.card, halmanBound (F.card - 1) j := by
                refine add_le_add le_rfl ?_
                let g : S × A → ℕ := fun e ↦ L.card - (rank e + 1)
                have hg_inj : Set.InjOn g (Ttrig : Set (S × A)) := by
                  intro e₁ he1 e₂ he2 hge
                  have h1 : rank e₁ < L.card := (hrank_lt e₁ he1).trans_le hTtrig_card
                  have h2 : rank e₂ < L.card := (hrank_lt e₂ he2).trans_le hTtrig_card
                  exact hrank_inj he1 he2 (by dsimp only [g] at hge; omega)
                have hg_sub : Ttrig.image g ⊆ Finset.range L.card := by
                  intro j hj
                  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
                  have h1 : rank e < L.card := (hrank_lt e he).trans_le hTtrig_card
                  exact Finset.mem_range.mpr (by dsimp only [g]; omega)
                calc ∑ e ∈ Ttrig, halmanBound (F.card - 1) (g e)
                    = ∑ j ∈ Ttrig.image g, halmanBound (F.card - 1) j :=
                      (Finset.sum_image hg_inj).symm
                  _ ≤ ∑ j ∈ Finset.range L.card, halmanBound (F.card - 1) j :=
                      Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun j _ _ ↦
                        halmanBound_nonneg _ _
        have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
        calc (1 / (F.card : ℝ)) * ∑ e ∈ F, branchCalls e
            ≤ (1 / (F.card : ℝ)) * ((F.card : ℝ) * halmanBound (F.card - 1) L.card +
                ∑ j ∈ Finset.range L.card, halmanBound (F.card - 1) j) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = halmanBound (F.card - 1) L.card +
                (1 / (((F.card - 1 : ℕ) : ℝ) + 1)) *
                  ∑ j ∈ Finset.range L.card, halmanBound (F.card - 1) j := by
              have hFcast : (((F.card - 1 : ℕ) : ℝ) + 1) = (F.card : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hFpos
              rw [hFcast, mul_add, ← mul_assoc, one_div_mul_cancel hF_ne, one_mul]
          _ ≤ halmanBound ((F.card - 1) + 1) L.card := halmanBound_step (F.card - 1) L.card
          _ = halmanBound F.card L.card := by rw [Nat.sub_add_cancel hFpos]
      · -- (2) Binary bound (`∀ s, G.isMax s = true → (M s).card ≤ 2`): `≤ ludwigBound L.card`
        intro hbin
        rw [hrec_eq]
        -- When `|M s| ≤ 2`, EVERY `e ∈ F` belongs to a distinct `s ∈ freeMaxStates`, and erasing
        -- `e`
        -- drops `M e.1` to size `1`, so `e.1 ∉ freeMaxStates (eraseFacet M e)`!
        have hF_bin_inj : Set.InjOn Prod.fst (F : Set (S × A)) := by
          rintro ⟨s₁, a₁⟩ he1 ⟨s₂, a₂⟩ he2 hfst
          obtain ⟨hs1, hm1, hne1⟩ := mem_nonBasisFacets.mp he1
          obtain ⟨hs2, hm2, hne2⟩ := mem_nonBasisFacets.mp he2
          dsimp only at hfst hs1 hm1 hne1 hs2 hm2 hne2
          subst hfst
          ext
          · rfl
          · have hle2 := hbin s₁ hs1
            have hcard_er : ((M s₁).erase (σ.act s₁ hs1)).card ≤ 1 := by
              rw [Finset.card_erase_of_mem (hσ s₁ hs1)]; omega
            have hm1' : a₁ ∈ (M s₁).erase (σ.act s₁ hs1) := Finset.mem_erase.mpr ⟨hne1, hm1⟩
            have hm2' : a₂ ∈ (M s₁).erase (σ.act s₁ hs1) := Finset.mem_erase.mpr ⟨hne2, hm2⟩
            exact Finset.card_le_one.mp hcard_er a₁ hm1' a₂ hm2'
        let FL := F.filter fun e ↦ e.1 ∈ L
        have hFL_card : FL.card = L.card := by
          rw [← Finset.card_image_of_injOn
            (hF_bin_inj.mono (by exact_mod_cast Finset.filter_subset _ _))]
          congr 1
          ext s
          simp only [FL, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨e, ⟨_, hsL⟩, rfl⟩; exact hsL
          · intro hsL
            have hs_free := (Finset.mem_filter.mp hsL).1
            obtain ⟨hm, h2⟩ := (Finset.mem_filter.mp hs_free).2
            obtain ⟨a, haM, hane⟩ : ∃ a ∈ M s, a ≠ σ.act s hm := by
              have hne : ((M s).erase (σ.act s hm)).Nonempty :=
                Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (hσ s hm)]; omega)
              obtain ⟨a, ha⟩ := hne
              exact ⟨a, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1⟩
            exact ⟨(s, a), ⟨mem_nonBasisFacets.mpr ⟨hm, haM, hane⟩, hsL⟩, rfl⟩
        have hTtrig_sub_FL : Ttrig ⊆ FL := fun e he ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
        have hterm_bin : ∀ e ∈ F, branchCalls e ≤
            (if e ∈ FL then ludwigBound (L.card - 1) else ludwigBound L.card) +
              (if e ∈ Ttrig then ludwigBound (L.card - (rank e + 1)) else 0) := by
          intro e he
          simp only [branchCalls, he, ↓reduceDIte]
          have hM' := isValidMask_eraseFacet hM hσ he
          have hd' : (nonBasisFacets G (eraseFacet M e) σ).card ≤ d := by
            rw [card_nonBasisFacets_eraseFacet he]; omega
          have hbin' : ∀ s, G.isMax s = true → (eraseFacet M e s).card ≤ 2 := fun s hs ↦ by
            simp only [eraseFacet_apply]; split_ifs
            · exact (Finset.card_erase_le).trans (hbin s hs)
            · exact hbin s hs
          have hsub' : ∀ s, eraseFacet M e s ⊆ M s := fun s ↦ by
            simp only [eraseFacet_apply]
            split_ifs
            · exact Finset.erase_subset _ _
            · exact Finset.Subset.refl _
          have hL'_sub : liveMaxStates G hγ0 hγ1 (eraseFacet M e) hM'.1 σ ⊆ L :=
            liveMaxStates_subset_of_improved G hγ0 hγ1 hM'.1 hM hsub' hM'.2 le_rfl
          have h1 :
              expectedMinMDPCalls
                (randomFacetRun G hγ0 hγ1 d (eraseFacet M e) hM'.1 σ hM'.2) ≤
              if e ∈ FL then ludwigBound (L.card - 1) else ludwigBound L.card := by
            have hih := (ih (eraseFacet M e) hM'.1 σ hM'.2 hd').2 hbin'
            split_ifs with heFL
            · have he1_L : e.1 ∈ L := (Finset.mem_filter.mp heFL).2
              have he1_not : e.1 ∉ liveMaxStates G hγ0 hγ1 (eraseFacet M e) hM'.1 σ := by
                intro hmem
                have hfree := (Finset.mem_filter.mp hmem).1
                have ⟨hm, hc2⟩ := (Finset.mem_filter.mp hfree).2
                simp only [eraseFacet_apply, ↓reduceIte] at hc2
                have hle2 := hbin e.1 hm
                obtain ⟨_, he_mem, _⟩ := mem_nonBasisFacets.mp he
                rw [Finset.card_erase_of_mem he_mem] at hc2
                omega
              have hcard_lt : (liveMaxStates G hγ0 hγ1 (eraseFacet M e) hM'.1 σ).card ≤
                L.card - 1 := by
                have hsub_er : liveMaxStates G hγ0 hγ1 (eraseFacet M e) hM'.1 σ ⊆ L.erase e.1 :=
                  Finset.subset_erase.mpr ⟨hL'_sub, he1_not⟩
                have := Finset.card_le_card hsub_er
                rwa [Finset.card_erase_of_mem he1_L] at this
              exact hih.trans (ludwigBound_mono hcard_lt)
            · exact hih.trans (ludwigBound_mono (Finset.card_le_card hL'_sub))
          refine add_le_add h1 ?_
          let p₁ := randomFacetRun G hγ0 hγ1 d (eraseFacet M e) hM'.1 σ hM'.2
          by_cases heT : e ∈ Ttrig
          · simp only [heT, ↓reduceIte]
            calc ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1),
                  (p₁ x).toReal * _
                ≤ ∑ x ∈ (Finset.univ : Finset (PurePosMaxPolicy G)) ×ˢ Finset.range (2 ^ d + 1),
                    (p₁ x).toReal * ludwigBound (L.card - (rank e + 1)) := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  by_cases hx_supp : x ∈ p₁.support
                  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    split_ifs with himp
                    · let σ₂ := switchMaxPolicy G x.1 e.1 e.2 (facet_mem_avail hM he)
                      have hM'' := (isValidMask_lockMaxState hM hσ he).1
                      have hσ₂ : IsFeasibleInMask G (lockMaxState M e.1 e.2) σ₂ := fun s hs ↦ by
                        simp only [lockMaxState_apply, σ₂, switchMaxPolicy_act]
                        split_ifs
                        · exact Finset.mem_singleton_self _
                        · exact himp.2 s hs
                      have hd'' : (nonBasisFacets G (lockMaxState M e.1 e.2) σ₂).card ≤ d := by
                        have := card_nonBasisFacets_lockMaxState_lt hM hσ himp.2 he
                        dsimp only [σ₂]; omega
                      have hbin'' : ∀ s, G.isMax s = true → (lockMaxState M e.1 e.2 s).card ≤ 2 :=
                        fun s hs ↦ by
                          simp only [lockMaxState_apply]
                          split_ifs
                          · simp
                          · exact hbin s hs
                      have hih2 := (ih (lockMaxState M e.1 e.2) hM'' σ₂ hσ₂ hd'').2 hbin''
                      exact hih2.trans (ludwigBound_mono (hcall2_live e heT x.1 x.2 hx_supp himp))
                    · exact ludwigBound_nonneg _
                  · rw [PMF.mem_support_iff, not_not] at hx_supp
                    change (p₁ x).toReal * _ ≤ (p₁ x).toReal * _
                    rw [hx_supp]; simp
              _ = ludwigBound (L.card - (rank e + 1)) := by
                  rw [← Finset.sum_mul, sum_pmf_toReal_eq_one
                    (randomFacetRun_support_calls_le G hγ0 hγ1 d _ _ _ _), one_mul]
          · simp only [heT, ↓reduceIte]
            refine Finset.sum_nonpos fun x _ ↦ ?_
            by_cases hx_supp : x ∈ p₁.support
            · simp [hno_call2 e he heT x.1 x.2 hx_supp]
            · rw [PMF.mem_support_iff, not_not] at hx_supp
              change (p₁ x).toReal * _ ≤ 0
              rw [hx_supp]; simp
        -- Case split on `L.card = 0` vs `L.card ≥ 1`
        by_cases hL0 : L.card = 0
        · have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (hFL_card.trans hL0)
          have hT0 : Ttrig = ∅ := Finset.subset_empty.mp (hTtrig_sub_FL.trans hFL0.subset)
          have hsum_le : ∑ e ∈ F, branchCalls e ≤ (F.card : ℝ) * ludwigBound L.card := by
            calc ∑ e ∈ F, branchCalls e
                ≤ ∑ e ∈ F, ((if e ∈ FL then ludwigBound (L.card - 1) else ludwigBound L.card) +
                    (if e ∈ Ttrig then ludwigBound (L.card - (rank e + 1)) else 0)) :=
                  Finset.sum_le_sum hterm_bin
              _ = (F.card : ℝ) * ludwigBound L.card := by
                  simp [hFL0, hT0]
          have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
          calc (1 / (F.card : ℝ)) * ∑ e ∈ F, branchCalls e
              ≤ (1 / (F.card : ℝ)) * ((F.card : ℝ) * ludwigBound L.card) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = ludwigBound L.card := by
                rw [← mul_assoc, one_div_mul_cancel hF_ne, one_mul]
        · have hLpos : 0 < L.card := Nat.pos_of_ne_zero hL0
          have hFL_sub : FL ⊆ F := Finset.filter_subset _ _
          have hF_split : ∑ e ∈ F, (if e ∈ FL then ludwigBound (L.card -
            1) else ludwigBound L.card) =
              (L.card : ℝ) * ludwigBound (L.card - 1) +
                ((F.card - L.card : ℕ) : ℝ) * ludwigBound L.card := by
            have h1 : (F.filter fun e ↦ e ∈ FL) = FL := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFL_sub]
            have h2 : (F.filter fun e ↦ e ∉ FL).card = F.card - L.card := by
              have := Finset.card_filter_add_card_filter_not (s := F) (p := fun e ↦ e ∈ FL)
              rw [h1, hFL_card] at this; omega
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1, hFL_card, h2,
              nsmul_eq_mul, nsmul_eq_mul]
          have hTtrig_sum : ∑ e ∈ F, (if e ∈ Ttrig then ludwigBound (L.card - (rank e +
            1)) else 0) ≤
              ∑ j ∈ Finset.range L.card, ludwigBound j := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            let g : S × A → ℕ := fun e ↦ L.card - (rank e + 1)
            have hg_inj : Set.InjOn g (Ttrig : Set (S × A)) := by
              intro e₁ he1 e₂ he2 hge
              have h1 : rank e₁ < L.card := (hrank_lt e₁ he1).trans_le hTtrig_card
              have h2 : rank e₂ < L.card := (hrank_lt e₂ he2).trans_le hTtrig_card
              exact hrank_inj he1 he2 (by dsimp only [g] at hge; omega)
            have hg_sub : Ttrig.image g ⊆ Finset.range L.card := by
              intro j hj
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
              have h1 : rank e < L.card := (hrank_lt e he).trans_le hTtrig_card
              exact Finset.mem_range.mpr (by dsimp only [g]; omega)
            calc ∑ e ∈ Ttrig, ludwigBound (g e)
                = ∑ j ∈ Ttrig.image g, ludwigBound j := (Finset.sum_image hg_inj).symm
              _ ≤ ∑ j ∈ Finset.range L.card, ludwigBound j :=
                  Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun j _ _ ↦ ludwigBound_nonneg j
          have hlud_rec := ludwigBound_step (L.card - 1)
          rw [Nat.sub_add_cancel hLpos] at hlud_rec
          have hL_cast : (((L.card - 1 : ℕ) : ℝ) + 1) = (L.card : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hLpos
          rw [hL_cast] at hlud_rec
          have hL_ne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
          have hL_mul : (L.card : ℝ) * ludwigBound (L.card - 1) +
              ∑ j ∈ Finset.range L.card, ludwigBound j = (L.card : ℝ) * ludwigBound L.card := by
            have := congrArg ((L.card : ℝ) * ·) hlud_rec
            simp only [mul_add] at this
            rw [← mul_assoc, mul_one_div_cancel hL_ne, one_mul] at this
            exact this
          have hL_le_F : L.card ≤ F.card := hFL_card ▸ Finset.card_le_card hFL_sub
          have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
          have hsum_le : ∑ e ∈ F, branchCalls e ≤ (F.card : ℝ) * ludwigBound L.card := by
            calc ∑ e ∈ F, branchCalls e
                ≤ ∑ e ∈ F, ((if e ∈ FL then ludwigBound (L.card - 1) else ludwigBound L.card) +
                    (if e ∈ Ttrig then ludwigBound (L.card - (rank e + 1)) else 0)) :=
                  Finset.sum_le_sum hterm_bin
              _ ≤ (L.card : ℝ) * ludwigBound (L.card - 1) +
                    ((F.card - L.card : ℕ) : ℝ) * ludwigBound L.card +
                    ∑ j ∈ Finset.range L.card, ludwigBound j := by
                  rw [Finset.sum_add_distrib, hF_split]
                  exact add_le_add le_rfl hTtrig_sum
              _ = ((L.card : ℝ) * ludwigBound (L.card - 1) +
                    ∑ j ∈ Finset.range L.card, ludwigBound j) +
                    ((F.card - L.card : ℕ) : ℝ) * ludwigBound L.card := by ring
              _ = (L.card : ℝ) * ludwigBound L.card +
                    ((F.card - L.card : ℕ) : ℝ) * ludwigBound L.card := by rw [hL_mul]
              _ = (F.card : ℝ) * ludwigBound L.card := by
                  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hL_le_F]
          calc (1 / (F.card : ℝ)) * ∑ e ∈ F, branchCalls e
              ≤ (1 / (F.card : ℝ)) * ((F.card : ℝ) * ludwigBound L.card) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = ludwigBound L.card := by
                rw [← mul_assoc, one_div_mul_cancel hF_ne, one_mul]
    · have hFn : ¬ (nonBasisFacets G M σ).Nonempty := hF
      simp only [randomFacetRun_succ, hFn, ↓reduceDIte, expectedMinMDPCalls_pure, Nat.cast_one]
      have hF0 : F.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hF)
      exact ⟨by rw [hF0, halmanBound_zero_left], fun _ ↦ one_le_ludwigBound _⟩

end RandomFacetAnalysis

section Corollary3

private lemma tbsgDiscValue_fixMax_le_valDiscFrom {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) (u : S) (π : MinPolicy G) :
    tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 u ≤ tbsgValDiscFrom G γ u σ.toMaxPolicy π := by
  classical
  refine tbsgValDiscFrom_ge_of_bellman G hγ0 hγ1 u σ.toMaxPolicy π
    (tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1) fun h s a ha ↦ ?_
  have hfp := (congrFun (shapleyOp_tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1) s).symm
  by_cases hm : G.isMax s = true
  · rw [tbsgActionDist_of_isMax G σ.toMaxPolicy π h s hm, PurePosMaxPolicy.toMaxPolicy_choose,
      PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    have hm' : (fixMaxTBSG G σ).isMax s = true := hm
    rw [hfp, shapleyOp_of_isMax _ _ _ s hm']
    refine Finset.sup'_le _ _ fun b hb ↦ ?_
    have hbeq : b = σ.act s hm := by
      have hsing : (fixMaxTBSG G σ).avail s = {σ.act s hm} := fixMaxTBSG_avail_max G σ s hm
      rwa [hsing, Finset.mem_singleton] at hb
    subst hbeq
    simp only [bellmanStep_eq]
    exact le_rfl
  · have hmf : G.isMax s = false := Bool.eq_false_iff.mpr hm
    rw [tbsgActionDist_of_isMin G σ.toMaxPolicy π h s hmf] at ha
    have ha_av : a ∈ G.avail s := π.support_subset h s hmf ha
    have ha_av' : a ∈ (fixMaxTBSG G σ).avail s := by
      rw [fixMaxTBSG_avail_min G σ s hmf]; exact ha_av
    have hmf' : (fixMaxTBSG G σ).isMax s = false := hmf
    rw [hfp, shapleyOp_of_isMin _ _ _ s hmf']
    refine (Finset.inf'_le _ ha_av').trans ?_
    simp only [bellmanStep_eq]
    exact le_rfl

/-- **Corollary 3 (Sub-Exponential Randomized Algorithm for Long-Run Average Polytopic RMDPs)**
(`arXiv:2312.13912`, Section 3.3, `main.tex:368-371`):
for any valid rational polytopic RMDP `M` with `n = M.nStates` states and `m = M.nActions` actions,
running `randomFacetRun` on `G = inducedTBSG (M.toPolytopicRMDP hM)` at the explicit quantitative
Blackwell discount `γ* = M.quantBlackwellGamma` produces a distribution
`p : PMF (PurePosMaxPolicy G × ℕ)` such that:
1. **Probability-1 optimality**: for every `(σ, c) ∈ p.support`, `unphiPureMax _ σ` is a pure
   positional long-run average optimal agent policy for `M.toPolytopicRMDP hM`.
2. **Sub-exponential expected Min-MDP solves**:
   - General `m`: `expectedMinMDPCalls p ≤ exp(2 * √(n * (1 + log(n * m + 1))))`.
   - Binary actions (`m ≤ 2`): `expectedMinMDPCalls p ≤ exp(2 * √n)`. -/
theorem rmdp_subexp_randomized_solver (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let Mr := M.toPolytopicRMDP hM
    let G := inducedTBSG Mr
    ∃ p : PMF (PurePosMaxPolicy G × ℕ),
      (∀ σ c, (σ, c) ∈ p.support →
        ∀ π : EnvPolicy Mr,
          rmdpOptValLimAvg Mr ≤ rmdpValLimAvg Mr (purePosAgentPolicy (unphiPureMax Mr σ)) π) ∧
      expectedMinMDPCalls p ≤
        Real.exp (2 * Real.sqrt ((M.nStates : ℝ) * (1 + Real.log ((M.nStates * M.nActions : ℝ) +
          1)))) ∧
      (M.nActions ≤ 2 → expectedMinMDPCalls p ≤ Real.exp (2 * Real.sqrt (M.nStates : ℝ))) := by
  classical
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let Mr := M.toPolytopicRMDP hM
  let G := inducedTBSG Mr
  let γ := M.quantBlackwellGamma
  have hγ0 : 0 ≤ γ := M.quantBlackwellGamma_mem.1
  have hγ1 : γ < 1 := M.quantBlackwellGamma_mem.2
  have hMfull : IsValidMask G G.avail :=
    fun s ↦ ⟨fun _ ↦ ⟨G.avail_nonempty s, Finset.Subset.refl _⟩, fun _ ↦ rfl⟩
  let σ₀ : PurePosMaxPolicy G := phiPureMax Mr (fun _ ↦ ⟨0, M.nActions_pos hM⟩)
  have hσ₀ : IsFeasibleInMask G G.avail σ₀ := fun s hs ↦ σ₀.mem_avail s hs
  let d := (nonBasisFacets G G.avail σ₀).card
  let p := randomFacetRun G hγ0 hγ1 d G.avail hMfull σ₀ hσ₀
  have hmax_card : (Finset.univ.filter fun s : InducedState (Fin M.nStates) (Fin M.nActions) ↦
      G.isMax s = true).card = M.nStates := by
    have heq : (Finset.univ.filter fun s : InducedState (Fin M.nStates) (Fin M.nActions) ↦
        G.isMax s = true) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext s; cases s <;> simp [G, inducedTBSG_isMax_inl, inducedTBSG_isMax_inr]
    rw [heq, Finset.card_map, Finset.card_fin]
  have hL_le : (liveMaxStates G hγ0 hγ1 G.avail hMfull σ₀).card ≤ M.nStates := by
    calc (liveMaxStates G hγ0 hγ1 G.avail hMfull σ₀).card
        ≤ (Finset.univ.filter fun s : InducedState (Fin M.nStates) (Fin M.nActions) ↦
            G.isMax s = true).card := by
          refine Finset.card_le_card fun s hs ↦ ?_
          have hfree := (Finset.mem_filter.mp hs).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfree).2.1⟩
      _ = M.nStates := hmax_card
  have hd_le : d ≤ M.nStates * M.nActions := by
    dsimp only [d]
    rw [card_nonBasisFacets_eq_sum hσ₀]
    calc ∑ s ∈ Finset.univ.filter (fun s ↦ G.isMax s = true), ((G.avail s).card - 1)
        ≤ ∑ _s ∈ Finset.univ.filter (fun s ↦ G.isMax s = true), M.nActions := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          cases s with
          | inl v =>
            have h1 : (G.avail (Sum.inl v)).card = M.nActions := by
              simp [G, inducedTBSG_avail_inl]
            omega
          | inr va =>
            have h2 := (Finset.mem_filter.mp hs).2
            simp [G, inducedTBSG_isMax_inr] at h2
      _ = M.nStates * M.nActions := by rw [Finset.sum_const, hmax_card, smul_eq_mul]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro σ c hmem π
    obtain ⟨_, hopt⟩ := randomFacetRun_prob_one_optimal G hγ0 hγ1 d G.avail hMfull σ₀ hσ₀ le_rfl
      σ c hmem
    rw [restrictMaxTBSG_avail] at hopt
    have hσ_opt_γ : ∀ u (π' : PurePosMinPolicy G),
        tbsgDiscValue G hγ0 hγ1 u ≤ tbsgValDiscFrom G γ u σ.toMaxPolicy π'.toMinPolicy :=
      fun u π' ↦ (hopt u) ▸ tbsgDiscValue_fixMax_le_valDiscFrom G hγ0 hγ1 σ u π'.toMinPolicy
    -- Apply `tbsg_quant_blackwell_optimality` since `γ* = 1 - 1 / (16 * K^4) > 1 - 1 / (2 * K^2)`!
    have hγlo : 1 - 1 / (2 * (M.blackwellPolyBound : ℝ) ^ 2) < γ := by
      have hK : (1 : ℝ) ≤ (M.blackwellPolyBound : ℝ) := by
        exact_mod_cast M.one_le_blackwellPolyBound
      have hK2 : (1 : ℝ) ≤ (M.blackwellPolyBound : ℝ) ^ 2 := one_le_pow₀ hK
      have h1 : 2 * (M.blackwellPolyBound : ℝ) ^ 2 < 16 * (M.blackwellPolyBound : ℝ) ^ 4 := by
        have hK4 : (M.blackwellPolyBound : ℝ) ^ 2 ≤ (M.blackwellPolyBound : ℝ) ^ 4 := by
          calc (M.blackwellPolyBound : ℝ) ^ 2
              = (M.blackwellPolyBound : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (M.blackwellPolyBound : ℝ) ^ 2 * (M.blackwellPolyBound : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hK2 (by positivity)
            _ = (M.blackwellPolyBound : ℝ) ^ 4 := by ring
        nlinarith
      have h2 := one_div_lt_one_div_of_lt (by positivity) h1
      have hsub := M.one_sub_quantBlackwellGamma
      dsimp only [γ]
      linarith
    exact (tbsg_quant_blackwell_optimality M hM hγ0 hγ1 hγlo σ hσ_opt_γ).2 π
  · have h1 := (randomFacetRun_expectedCalls_bounds G hγ0 hγ1 d G.avail hMfull σ₀ hσ₀ le_rfl).1
    have h2 := halmanBound_le_exp d (liveMaxStates G hγ0 hγ1 G.avail hMfull σ₀).card
    refine (h1.trans h2).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    refine Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hL_le) ?_ (harmonicReal_nonneg _)
      (Nat.cast_nonneg _))
    calc harmonicReal d ≤ 1 + Real.log ((d : ℝ) + 1) := harmonicReal_le_one_add_log d
      _ ≤ 1 + Real.log ((M.nStates * M.nActions : ℝ) + 1) := by
          gcongr; exact_mod_cast hd_le
  · intro hm2
    have hbin : ∀ s, G.isMax s = true → (G.avail s).card ≤ 2 := by
      rintro (v | va) hs
      · have h1 : (G.avail (Sum.inl v)).card = M.nActions := by simp [G, inducedTBSG_avail_inl]
        omega
      · simp [G, inducedTBSG_isMax_inr] at hs
    have h1 := (randomFacetRun_expectedCalls_bounds G hγ0 hγ1 d G.avail hMfull σ₀ hσ₀ le_rfl).2 hbin
    have h2 := ludwigBound_le_exp (liveMaxStates G hγ0 hγ1 G.avail hMfull σ₀).card
    refine (h1.trans h2).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact Real.sqrt_le_sqrt (by exact_mod_cast hL_le)

/-- **Discounted Corollary 3** (`arXiv:2312.13912`, Remark 1 & Appendix C, `main.tex:373-376,
818-823`): for any polytopic RMDP `M` and discount factor `γ ∈ [0, 1)`, running `randomFacetRun`
on `inducedDiscTBSG M` at `√γ` computes a pure positional `γ`-discounted optimal agent policy with
probability 1 in sub-exponential expected Min-MDP solves (`≤ exp(2 * √|S|)` for `|A| ≤ 2`, and
`≤ exp(2 * √(|S| * (1 + log(|S| * |A| + 1))))` for general `|A|`). -/
theorem rmdp_disc_subexp_randomized_solver {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let Gd := inducedDiscTBSG M
    ∃ p : PMF (PurePosMaxPolicy Gd × ℕ),
      (∀ σ c, (σ, c) ∈ p.support →
        ∀ π : EnvPolicy M,
          rmdpOptValDisc M γ ≤
            rmdpValDisc M γ (purePosAgentPolicy (unphiPureMax M (fromDiscPureMax M σ))) π) ∧
      expectedMinMDPCalls p ≤
        Real.exp (2 * Real.sqrt ((Fintype.card S : ℝ) *
          (1 + Real.log ((Fintype.card S * Fintype.card A : ℝ) + 1)))) ∧
      (Fintype.card A ≤ 2 →
        expectedMinMDPCalls p ≤ Real.exp (2 * Real.sqrt (Fintype.card S : ℝ))) := by
  classical
  let Gd := inducedDiscTBSG M
  let β := Real.sqrt γ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg γ
  have hβ1 : β < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ0 hγ1
  have hMfull : IsValidMask Gd Gd.avail :=
    fun s ↦ ⟨fun _ ↦ ⟨Gd.avail_nonempty s, Finset.Subset.refl _⟩, fun _ ↦ rfl⟩
  let σ₀ : PurePosMaxPolicy Gd :=
    { act := fun s hs ↦
        match s with
        | Sum.inl _ => Sum.inl (Classical.arbitrary A)
        | Sum.inr _ =>
          False.elim (by simp [Gd, inducedDiscTBSG_isMax, inducedTBSG_isMax_inr] at hs)
      mem_avail := fun s hs ↦ by
        cases s with
        | inl v => simp [Gd, inducedDiscTBSG_avail, inducedTBSG_avail_inl]
        | inr va => simp [Gd, inducedDiscTBSG_isMax, inducedTBSG_isMax_inr] at hs }
  have hσ₀ : IsFeasibleInMask Gd Gd.avail σ₀ := fun s hs ↦ σ₀.mem_avail s hs
  let d := (nonBasisFacets Gd Gd.avail σ₀).card
  let p := randomFacetRun Gd hβ0 hβ1 d Gd.avail hMfull σ₀ hσ₀
  have hmax_card : (Finset.univ.filter fun s : InducedState S A ↦ Gd.isMax s = true).card =
      Fintype.card S := by
    have heq : (Finset.univ.filter fun s : InducedState S A ↦ Gd.isMax s = true) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext s; cases s <;>
        simp [Gd, inducedDiscTBSG_isMax, inducedTBSG_isMax_inl, inducedTBSG_isMax_inr]
    rw [heq, Finset.card_map, Finset.card_univ]
  have hL_le : (liveMaxStates Gd hβ0 hβ1 Gd.avail hMfull σ₀).card ≤ Fintype.card S := by
    calc (liveMaxStates Gd hβ0 hβ1 Gd.avail hMfull σ₀).card
        ≤ (Finset.univ.filter fun s : InducedState S A ↦ Gd.isMax s = true).card := by
          refine Finset.card_le_card fun s hs ↦ ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1⟩
      _ = Fintype.card S := hmax_card
  have hd_le : d ≤ Fintype.card S * Fintype.card A := by
    dsimp only [d]
    rw [card_nonBasisFacets_eq_sum hσ₀]
    calc ∑ s ∈ Finset.univ.filter (fun s ↦ Gd.isMax s = true), ((Gd.avail s).card - 1)
        ≤ ∑ _s ∈ Finset.univ.filter (fun s ↦ Gd.isMax s = true), Fintype.card A := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          cases s with
          | inl v =>
            have h1 : (Gd.avail (Sum.inl v)).card = Fintype.card A := by
              simp [Gd, inducedDiscTBSG_avail, inducedTBSG_avail_inl]
            omega
          | inr va =>
            have h2 := (Finset.mem_filter.mp hs).2
            simp [Gd, inducedDiscTBSG_isMax, inducedTBSG_isMax_inr] at h2
      _ = Fintype.card S * Fintype.card A := by rw [Finset.sum_const, hmax_card, smul_eq_mul]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro σ c hmem π
    obtain ⟨_, hopt⟩ := randomFacetRun_prob_one_optimal Gd hβ0 hβ1 d Gd.avail hMfull σ₀ hσ₀ le_rfl
      σ c hmem
    rw [restrictMaxTBSG_avail] at hopt
    have hopt_eq := (rmdp_disc_soundness_and_determinacy M hγ0 hγ1).1
    obtain ⟨_, _, _, _, hoptD, _, _, _⟩ := tbsg_disc_pure_positional_determinacy Gd hβ0 hβ1
    have hσ_eq :
        toDiscMaxPolicy M
          (phiAgentPolicy M (purePosAgentPolicy (unphiPureMax M (fromDiscPureMax M σ)))) =
        σ.toMaxPolicy := by
      rw [phiAgentPolicy_purePosAgentPolicy, phiPureMax_unphiPureMax,
        toDiscMaxPolicy_fromDiscPureMax]
    have hmap := tbsgValDiscFrom_inducedDiscTBSG_eq M hγ0 hγ1 M.init
      (purePosAgentPolicy (unphiPureMax M (fromDiscPureMax M σ))) π
    rw [hσ_eq] at hmap
    rw [hopt_eq, rmdpValDisc_eq_from, ← hmap, hoptD, inducedDiscTBSG_init M,
      ← hopt (Sum.inl M.init)]
    exact tbsgDiscValue_fixMax_le_valDiscFrom Gd hβ0 hβ1 σ (Sum.inl M.init)
      (toDiscMinPolicy M (psiEnvPolicy M π))
  · have h1 := (randomFacetRun_expectedCalls_bounds Gd hβ0 hβ1 d Gd.avail hMfull σ₀ hσ₀ le_rfl).1
    have h2 := halmanBound_le_exp d (liveMaxStates Gd hβ0 hβ1 Gd.avail hMfull σ₀).card
    refine (h1.trans h2).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    refine Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hL_le) ?_ (harmonicReal_nonneg _)
      (Nat.cast_nonneg _))
    calc harmonicReal d ≤ 1 + Real.log ((d : ℝ) + 1) := harmonicReal_le_one_add_log d
      _ ≤ 1 + Real.log ((Fintype.card S * Fintype.card A : ℝ) + 1) := by
          gcongr; exact_mod_cast hd_le
  · intro hm2
    have hbin : ∀ s, Gd.isMax s = true → (Gd.avail s).card ≤ 2 := by
      rintro (v | va) hs
      · have h1 : (Gd.avail (Sum.inl v)).card = Fintype.card A := by
          simp [Gd, inducedDiscTBSG_avail, inducedTBSG_avail_inl]
        omega
      · simp [Gd, inducedDiscTBSG_isMax, inducedTBSG_isMax_inr] at hs
    have h1 :=
      (randomFacetRun_expectedCalls_bounds Gd hβ0 hβ1 d Gd.avail hMfull σ₀ hσ₀ le_rfl).2 hbin
    have h2 := ludwigBound_le_exp (liveMaxStates Gd hβ0 hβ1 Gd.avail hMfull σ₀).card
    refine (h1.trans h2).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact Real.sqrt_le_sqrt (by exact_mod_cast hL_le)

end Corollary3

end Papers.arxiv_2312_13912

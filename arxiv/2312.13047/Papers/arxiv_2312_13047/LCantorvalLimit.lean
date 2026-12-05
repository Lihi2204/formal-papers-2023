module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.LCantorvalIter

import TauCeti.Topology.ConnectedComponents

/-!
# Initial Left-Orientation and Uniform Limit for Theorem 9 (`arXiv:2312.13047`, Section 3)

This module formalizes the preprocessing and uniform-limit stages of Theorem 9 (`\label{thm11}`) in
Section 3 of Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`):
1. `exists_leftOriented_intervalMin_of_hasArcOpenComponents`: orienting nontrivial components in
   `ℝ` and correcting the left-unbounded gap if `min` is trivial.
2. `gapCorrection_barrier_stay`: persistence of active gap right endpoints and shifted intervals.
3. `exists_uniformLimit_homeomorph_of_correctionSeq`: uniform convergence, injectivity, and
   preservation of left-orientation and clopen structure for `h x := ⨅ n, g n x`.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, Theorem 9 (`\label{thm11}`, lines 345, 360--368):
  `exists_leftOriented_intervalMin_of_hasArcOpenComponents`,
  `exists_uniformLimit_homeomorph_of_correctionSeq`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Initial left-orientation and uniform-limit homeomorphism -/

section LimitHelpers

/-- Every nonempty compact metric space satisfying condition $(\star)$ whose nonempty clopen
subsets each contain a nontrivial component with a unique free endpoint is homeomorphic to a
nonempty compact left-oriented subset `X₁ ⊆ ℝ` satisfying the same clopen property whose minimum
lies in an `X₁`-interval `I_min`. -/
theorem exists_leftOriented_intervalMin_of_hasArcOpenComponents {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (hX : HasArcOpenComponents X)
    (hclopen : ∀ W : Set X, W.Nonempty → IsClopen W →
      ∃ x : X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : X, IsFreeEndpoint (connectedComponent x) e) :
    ∃ (X₁ I_min : Set ℝ) (_e : X ≃ₜ ↥X₁),
      X₁.Nonempty ∧ IsCompact X₁ ∧ IsLeftOriented X₁ ∧
      (∀ W : Set ↥X₁, W.Nonempty → IsClopen W →
        ∃ x : ↥X₁, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
          ∃! a : ↥X₁, IsFreeEndpoint (connectedComponent x) a) ∧
      I_min ∈ intervalsOf X₁ ∧ sInf X₁ ∈ I_min := by
  classical
  have hcomp_uniq : ∀ x : X, (connectedComponent x).Nontrivial →
      ∀ e₁ e₂ : X, IsFreeEndpoint (connectedComponent x) e₁ →
        IsFreeEndpoint (connectedComponent x) e₂ → e₁ = e₂ := by
    intro x hnt e₁ e₂ he₁ he₂
    by_contra hne
    have he₁' := isFreeEndpoint_iff.mp he₁
    have he₂' := isFreeEndpoint_iff.mp he₂
    obtain ⟨a₀, b₀, hab₀, hopen₀⟩ := (hasArcOpenComponents_iff_exists_isArcBetween.mp hX) x hnt
    have he₁_in : e₁ = a₀ ∨ e₁ = b₀ := by
      simpa [hab₀.subEndPoints_eq] using he₁'.2.2.2.1
    have he₂_in : e₂ = a₀ ∨ e₂ = b₀ := by
      simpa [hab₀.subEndPoints_eq] using he₂'.2.2.2.1
    have ha₀_int : a₀ ∈ interior (connectedComponent x) := by
      rcases he₁_in with rfl | rfl <;> rcases he₂_in with rfl | rfl
      exacts [absurd rfl hne, he₁'.2.2.2.2, he₂'.2.2.2.2, absurd rfl hne]
    have hb₀_int : b₀ ∈ interior (connectedComponent x) := by
      rcases he₁_in with rfl | rfl <;> rcases he₂_in with rfl | rfl
      exacts [absurd rfl hne, he₂'.2.2.2.2, he₁'.2.2.2.2, absurd rfl hne]
    have hopen : IsOpen (connectedComponent x) := by
      have hunion : connectedComponent x =
          (connectedComponent x \ {a₀, b₀}) ∪ interior (connectedComponent x) := by
        refine Subset.antisymm (fun z hz ↦ ?_) (union_subset sdiff_subset interior_subset)
        by_cases hze : z ∈ ({a₀, b₀} : Set X)
        · exact Or.inr (by rcases hze with rfl | rfl; exacts [ha₀_int, hb₀_int])
        · exact Or.inl ⟨hz, hze⟩
      rw [hunion]
      exact hopen₀.union isOpen_interior
    obtain ⟨y, hy_sub, _, ⟨e₀, _, he₀_u⟩⟩ :=
      hclopen (connectedComponent x) ⟨x, mem_connectedComponent⟩
        ⟨isClosed_connectedComponent, hopen⟩
    have hy_eq : connectedComponent y = connectedComponent x :=
      (connectedComponent_eq (hy_sub mem_connectedComponent)).symm
    rw [hy_eq] at he₀_u
    exact hne ((he₀_u e₁ he₁).trans (he₀_u e₂ he₂).symm)
  have hend_ex : ∀ C : {C : ComponentSpace X // C.toSet.Nontrivial},
      ∃ ab : X × X, IsArcBetween C.1.toSet ab.1 ab.2 ∧
        ∀ e : X, IsFreeEndpoint C.1.toSet e → ab.1 = e := by
    intro C
    obtain ⟨x, hx⟩ := C.1.exists_eq_connectedComponent
    obtain ⟨a', b', hab', _⟩ := (hasArcOpenComponents_iff_exists_isArcBetween.mp hX) x (hx ▸ C.2)
    rw [← hx] at hab'
    by_cases hfree : ∃ e : X, IsFreeEndpoint C.1.toSet e
    · obtain ⟨e, he⟩ := hfree
      have he_sub : e ∈ ({a', b'} : Set X) :=
        hab'.subEndPoints_eq ▸ (isFreeEndpoint_iff.mp he).2.2.2.1
      rcases he_sub with rfl | rfl
      · refine ⟨(e, b'), hab', fun e' he' ↦ (hcomp_uniq x (hx ▸ C.2) e' e ?_ ?_).symm⟩
        exacts [hx ▸ he', hx ▸ he]
      · refine ⟨(e, a'), hab'.symm, fun e' he' ↦ (hcomp_uniq x (hx ▸ C.2) e' e ?_ ?_).symm⟩
        exacts [hx ▸ he', hx ▸ he]
    · exact ⟨(a', b'), hab', fun e he ↦ absurd ⟨e, he⟩ hfree⟩
  let a : {C : ComponentSpace X // C.toSet.Nontrivial} → X := fun C ↦ (hend_ex C).choose.1
  let b : {C : ComponentSpace X // C.toSet.Nontrivial} → X := fun C ↦ (hend_ex C).choose.2
  have hab : ∀ C, IsArcBetween C.1.toSet (a C) (b C) := fun C ↦ (hend_ex C).choose_spec.1
  have ha_free : ∀ C e, IsFreeEndpoint C.1.toSet e → a C = e :=
    fun C ↦ (hend_ex C).choose_spec.2
  obtain ⟨φ, hφ_emb, hφ_lt⟩ :=
    exists_isEmbedding_real_of_endpoints_of_hasArcOpenComponents hX a b hab
  let X₀ : Set ℝ := range φ
  let e₀ : X ≃ₜ ↥X₀ := hφ_emb.toHomeomorph
  have hX₀ne : X₀.Nonempty := let ⟨x⟩ := ‹Nonempty X›; ⟨φ x, mem_range_self x⟩
  have hX₀c : IsCompact X₀ := isCompact_range hφ_emb.continuous
  have hX₀clopen := exists_clopen_unique_free_transport e₀ hclopen
  have hX₀left : IsLeftOriented X₀ := by
    intro I hI ⟨r₀, hr₀, _⟩
    have hI' := mem_intervalsOf_iff.mp hI
    obtain ⟨⟨y, hy, rfl⟩, hnt⟩ := isIntervalOf_iff.mp hI'
    obtain ⟨x₀, rfl⟩ := hy
    let C₀ : ComponentSpace X := ComponentSpace.ofPoint x₀
    have hC₀_img : φ '' C₀.toSet = connectedComponentIn X₀ (φ x₀) := by
      ext z
      rw [connectedComponentIn_eq_image (mem_range_self x₀), ComponentSpace.toSet_ofPoint x₀]
      rw [show (⟨φ x₀, mem_range_self x₀⟩ : ↥X₀) = e₀ x₀ from rfl, ← e₀.image_connectedComponent]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨e₀ w, mem_image_of_mem e₀ hw, rfl⟩
      · rintro ⟨w, ⟨w', hw', rfl⟩, rfl⟩; exact ⟨w', hw', rfl⟩
    have hC₀_nt : C₀.toSet.Nontrivial := by
      obtain ⟨u, hu, v, hv, huv⟩ := hnt
      rw [← hC₀_img] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact ⟨u', hu', v', hv', fun h ↦ huv (congrArg φ h)⟩
    let C : {C : ComponentSpace X // C.toSet.Nontrivial} := ⟨C₀, hC₀_nt⟩
    obtain ⟨ef, hef_eq⟩ : ∃ ef : X, φ ef = r₀ := hr₀.1
    have hr₀_free : IsFreeEndpoint C.1.toSet ef := by
      have hfree' : IsRealFreeEndpoint X₀ (φ '' C.1.toSet) (φ ef) := by
        change IsRealFreeEndpoint X₀ (φ '' C₀.toSet) (φ ef)
        rwa [hC₀_img, hef_eq]
      have hpre_eq : e₀ '' C.1.toSet = Subtype.val ⁻¹' (φ '' C.1.toSet) := by
        ext z; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨w, hw, congrArg Subtype.val hwz⟩,
          fun ⟨w, hw, hwz⟩ ↦ ⟨w, hw, Subtype.ext hwz⟩⟩
      have hf' : IsFreeEndpoint (e₀ '' C.1.toSet) (e₀ ef) := by
        rw [hpre_eq]
        have hpt : e₀ ef = ⟨φ ef, mem_range_self ef⟩ := rfl
        exact hpt ▸ (isRealFreeEndpoint_iff.mp hfree').2
      exact (homeomorph_isFreeEndpoint_iff e₀).mp hf'
    have ha_eq : a C = ef := ha_free C ef hr₀_free
    have hlt_b : r₀ < φ (b C) := by rw [← hef_eq, ← ha_eq]; exact hφ_lt C
    have hb_mem : φ (b C) ∈ connectedComponentIn X₀ (φ x₀) :=
      hC₀_img ▸ mem_image_of_mem φ (hab C).snd_mem
    have hle_sup : φ (b C) ≤ sSup (connectedComponentIn X₀ (φ x₀)) :=
      le_csSup (hI'.isCompact hX₀c).bddAbove hb_mem
    rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hX₀c hI r₀).mp hr₀ with
      ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hr₀
    · exact absurd (hlt_b.trans_le hle_sup) (lt_irrefl _)
  have hX₁_ex : ∃ (X₁ I_min : Set ℝ) (e₁ : ↥X₀ ≃ₜ ↥X₁),
      X₁.Nonempty ∧ IsCompact X₁ ∧ IsLeftOriented X₁ ∧
      (∀ W : Set ↥X₁, W.Nonempty → IsClopen W →
        ∃ x : ↥X₁, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
          ∃! e : ↥X₁, IsFreeEndpoint (connectedComponent x) e) ∧
      I_min ∈ intervalsOf X₁ ∧ sInf X₁ ∈ I_min := by
    by_cases htriv_min : connectedComponentIn X₀ (sInf X₀) = {sInf X₀}
    · have hgap0 : Iio (sInf X₀) ∈ gapsOf X₀ := Iio_sInf_mem_gapsOf hX₀c hX₀ne
      have hacc0 : AccPt (sInf X₀) (𝓟 (freeLeftEndpoints X₀)) := by
        have h1 := accPt_freeLeftEndpoints_of_isGap_right hX₀c hX₀ne hX₀left hX₀clopen hgap0
          bddAbove_Iio
        rw [csSup_Iio] at h1
        exact h1 htriv_min
      obtain ⟨f₀, V₀, η₀, hη₀0, _, _, hU₀, hcorr₀⟩ :=
        exists_isRightGapCorrection (ε := 1) (bound := 1) hX₀c
          (show sInf X₀ - 1 < sInf X₀ by linarith)
          (fun _ hy ↦ (mem_gapsOf_iff.mp (Iio_sInf_mem_gapsOf hX₀c hX₀ne)).subset_compl hy.2)
          (hX₀c.sInf_mem hX₀ne) hacc0 zero_lt_one zero_lt_one
      obtain ⟨hleft_eqs, _, hI_blk, _⟩ := hcorr₀.left_image_block
      obtain ⟨I₀, _, _, _, hfI₀_int, _, hmem₀, _⟩ := hI_blk zero_lt_one
      have hsInf_eq : sInf (f₀ '' X₀) = f₀ (sInf (V₀ 1)) := by
        have hfX₀c : IsCompact (f₀ '' X₀) := hX₀c.image_of_continuousOn hcorr₀.continuousOn
        have hV₀1_mem : sInf (V₀ 1) ∈ X₀ :=
          (isSegmentLike_iff.mp ((isRightGapCorrection_iff.mp hcorr₀).2.2.2.2.2.2.1 1)).2.1
            (hcorr₀.bdd_blocks.1 1).2.1
        have hV₀_ne : (f₀ '' X₀).Nonempty := ⟨f₀ (sInf (V₀ 1)), mem_image_of_mem f₀ hV₀1_mem⟩
        refine le_antisymm (csInf_le hfX₀c.bddBelow (mem_image_of_mem f₀ hV₀1_mem))
          (le_csInf hV₀_ne ?_)
        rintro _ ⟨x, hxX₀, rfl⟩
        by_cases hxU : x ∈ ⋃ k > 0, V₀ k
        · simp only [mem_iUnion, exists_prop] at hxU
          obtain ⟨k, hk0, hxVk⟩ := hxU
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with rfl | h1k
          · rw [(isRightGapCorrection_iff.mp hcorr₀).2.2.2.2.2.2.2.2.2.1 1 hk0 x hxVk,
              (isRightGapCorrection_iff.mp hcorr₀).2.2.2.2.2.2.2.2.2.1 1 hk0 _
                (hcorr₀.bdd_blocks.1 1).2.1]
            exact sub_le_sub_right (csInf_le (hcorr₀.bdd_blocks.1 1).1.bddBelow hxVk) _
          · have h1 := (hcorr₀.bdd_blocks.1 k).2.1
            have hfx_ge : f₀ (sInf (V₀ k)) ≤ f₀ x := by
              rw [(isRightGapCorrection_iff.mp hcorr₀).2.2.2.2.2.2.2.2.2.1 k hk0 x hxVk,
                (isRightGapCorrection_iff.mp hcorr₀).2.2.2.2.2.2.2.2.2.1 k hk0 _ h1]
              exact sub_le_sub_right (csInf_le (hcorr₀.bdd_blocks.1 k).1.bddBelow hxVk) _
            exact ((hleft_eqs zero_lt_one).2.1.trans
              (hcorr₀.left_image_block.2.1 zero_lt_one h1k).le).trans hfx_ge
        · rw [(isRightGapCorrection_iff.mp hcorr₀).2.2.2.2.2.2.2.2.2.2 x ⟨hxX₀, hxU⟩]
          exact (hleft_eqs zero_lt_one).2.1.trans
            ((hleft_eqs zero_lt_one).2.2.1.le.trans (csInf_le hX₀c.bddBelow hxX₀))
      refine ⟨f₀ '' X₀, f₀ '' I₀, hcorr₀.homeomorph,
        ⟨f₀ (sInf (V₀ 1)), (mem_intervalsOf_iff.mp hfI₀_int).subset hmem₀⟩,
        hX₀c.image_of_continuousOn hcorr₀.continuousOn, hcorr₀.isLeftOriented hX₀left,
        exists_clopen_unique_free_transport hcorr₀.homeomorph hX₀clopen,
        hfI₀_int, hsInf_eq ▸ hmem₀⟩
    · have hnt : (connectedComponentIn X₀ (sInf X₀)).Nontrivial :=
        (Set.nontrivial_iff_ne_singleton (mem_connectedComponentIn (hX₀c.sInf_mem hX₀ne))).mpr
          htriv_min
      exact ⟨X₀, connectedComponentIn X₀ (sInf X₀), Homeomorph.refl _, hX₀ne, hX₀c, hX₀left,
        hX₀clopen, mem_intervalsOf_iff.mpr ⟨⟨sInf X₀, hX₀c.sInf_mem hX₀ne, rfl⟩, hnt⟩,
        mem_connectedComponentIn (hX₀c.sInf_mem hX₀ne)⟩
  obtain ⟨X₁, I_min, e₁, hX₁ne, hX₁c, hX₁left, hX₁clopen, hI_min_int, hsInf_min⟩ := hX₁_ex
  exact ⟨X₁, I_min, e₀.trans e₁, hX₁ne, hX₁c, hX₁left, hX₁clopen, hI_min_int, hsInf_min⟩

/-- Persistence of barrier points (`q i` and `aSeq i k`) under all subsequent correction maps. -/
lemma gapCorrection_barrier_stay {X₁ : Set ℝ} {g : ℕ → ℝ → ℝ} {act : ℕ → Bool}
    {f : ℕ → ℝ → ℝ} {V : ℕ → ℕ → Set ℝ} {p q : ℕ → ℝ} {aSeq : ℕ → ℕ → ℝ} {iSeq : ℕ → ℕ → Set ℝ}
    (hg_succ : ∀ n : ℕ, g (n + 1) = f n ∘ g n)
    (hact_false : ∀ i : ℕ, act i = false → f i = id)
    (hact_true : ∀ i : ℕ, act i = true →
      p i < q i ∧
      IsRightGapCorrection (g i '' X₁) (p i) (q i) ((1 / 2 : ℝ) ^ (i + 2)) (f i) (V i) ∧
      (∃ η : ℝ, 0 < η ∧ η < min (q i - p i) ((1 / 2 : ℝ) ^ (i + 2)) ∧
        (⋃ k : ℕ, V i k) = (g i '' X₁) ∩ Ioo (q i) (q i + η)) ∧
      q i ∈ g (i + 1) '' X₁ ∧
      connectedComponentIn (g (i + 1) '' X₁) (q i) = {q i} ∧
      (∀ k : ℕ, 0 < k → aSeq i k ∈ iSeq i k ∧ iSeq i k ∈ intervalsOf (g (i + 1) '' X₁) ∧
        sInf (iSeq i k) = aSeq i k ∧ aSeq i k < q i ∧
        f i (sInf (V i k)) = aSeq i k ∧ iSeq i k ⊆ Ioo (p i) (q i)) ∧
      (∀ {j k : ℕ}, 0 < j → j < k → aSeq i j < aSeq i k) ∧
      (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k))
    (hbar_step : ∀ {i j : ℕ}, i < j → act i = true → act j = true →
      ∀ c : ℝ, (c = q i ∨ ∃ k > 0, c = aSeq i k) → c ≠ q j ∧ c ∉ ⋃ l > 0, V j l)
    {i m : ℕ} (him : i + 1 ≤ m) (hi : act i = true)
    {c : ℝ} (hc : c = q i ∨ ∃ k > 0, c = aSeq i k) :
    c ∈ g m '' X₁ ∧ ∀ z ∈ X₁, c ≤ g (i + 1) z → c ≤ g m z := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le him with heq | hlt
    · obtain rfl : m = i := by omega
      refine ⟨?_, fun _ _ hz ↦ hz⟩
      rcases hc with rfl | ⟨k, hk0, rfl⟩
      · exact (hact_true m hi).2.2.2.1
      · have hk_spec := (hact_true m hi).2.2.2.2.2.1 k hk0
        exact (mem_intervalsOf_iff.mp hk_spec.2.1).subset hk_spec.1
    · obtain ⟨hcYm, hcm⟩ := ih (Nat.lt_succ_iff.mp hlt)
      by_cases hm_act : act m = true
      · obtain ⟨_, hcorr_m, _⟩ := hact_true m hm_act
        obtain ⟨hc_ne, hc_notin⟩ := hbar_step (by omega) hi hm_act c hc
        have hnc := hcorr_m.nonCrossing hcYm hc_ne hc_notin
        refine ⟨?_, fun z hz hcz ↦ ?_⟩
        · rw [hg_succ m, image_comp]
          exact ⟨c, hcYm, hnc.1⟩
        · rw [hg_succ m, comp_apply]
          exact (hnc.2.2.1 (g m z) (mem_image_of_mem (g m) hz)).mp (hcm z hz hcz)
      · have hf_id : f m = id := hact_false m (Bool.eq_false_iff.mpr hm_act)
        rw [hg_succ m, hf_id, id_comp]
        exact ⟨hcYm, hcm⟩

private lemma gapCorrection_limit_injOn {X₁ : Set ℝ} {g : ℕ → ℝ → ℝ} {act : ℕ → Bool}
    {f : ℕ → ℝ → ℝ} {V : ℕ → ℕ → Set ℝ} {p q : ℕ → ℝ} {aSeq : ℕ → ℕ → ℝ} {iSeq : ℕ → ℕ → Set ℝ}
    (hg0 : g 0 = id) (hg_succ : ∀ n : ℕ, g (n + 1) = f n ∘ g n)
    (hg_step_bound : ∀ n : ℕ, ∀ x ∈ X₁,
      0 ≤ g n x - g (n + 1) x ∧ g n x - g (n + 1) x < (1 / 2 : ℝ) ^ (n + 1))
    (hact_false : ∀ i : ℕ, act i = false → f i = id)
    (hact_true : ∀ i : ℕ, act i = true →
      p i < q i ∧
      IsRightGapCorrection (g i '' X₁) (p i) (q i) ((1 / 2 : ℝ) ^ (i + 2)) (f i) (V i) ∧
      (∃ η : ℝ, 0 < η ∧ η < min (q i - p i) ((1 / 2 : ℝ) ^ (i + 2)) ∧
        (⋃ k : ℕ, V i k) = (g i '' X₁) ∩ Ioo (q i) (q i + η)) ∧
      q i ∈ g (i + 1) '' X₁ ∧
      connectedComponentIn (g (i + 1) '' X₁) (q i) = {q i} ∧
      (∀ k : ℕ, 0 < k → aSeq i k ∈ iSeq i k ∧ iSeq i k ∈ intervalsOf (g (i + 1) '' X₁) ∧
        sInf (iSeq i k) = aSeq i k ∧ aSeq i k < q i ∧
        f i (sInf (V i k)) = aSeq i k ∧ iSeq i k ⊆ Ioo (p i) (q i)) ∧
      (∀ {j k : ℕ}, 0 < j → j < k → aSeq i j < aSeq i k) ∧
      (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k))
    (hbar_stay : ∀ {i m : ℕ}, i + 1 ≤ m → act i = true →
      ∀ {c : ℝ}, (c = q i ∨ ∃ k > 0, c = aSeq i k) →
        c ∈ g m '' X₁ ∧ ∀ z ∈ X₁, c ≤ g (i + 1) z → c ≤ g m z) :
    InjOn (fun x ↦ ⨅ n : ℕ, g n x) X₁ := by
  let h : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, g n x
  have hg_anti : ∀ x ∈ X₁, Antitone (fun n ↦ g n x) := fun x hx ↦
    antitone_nat_of_succ_le fun n ↦ by linarith [hg_step_bound n x hx]
  have hg_diff_le : ∀ x ∈ X₁, ∀ m n : ℕ, m ≤ n →
      g m x - g n x ≤ (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n := fun x hx m n hmn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hg_step_bound (m + k) x hx
      have hpow : (1 / 2 : ℝ) ^ (m + k + 1) = (1 / 2 : ℝ) ^ (m + k) / 2 := by ring
      rw [← add_assoc]
      linarith [ih (Nat.le_add_right m k), hpow]
  have hh_bdd : ∀ x ∈ X₁, BddBelow (range fun n ↦ g n x) := fun x hx ↦
    ⟨x - 1, by
      rintro _ ⟨n, rfl⟩
      have h1 := hg_diff_le x hx 0 n (Nat.zero_le n)
      have hg0x : g 0 x = x := congrFun hg0 x
      rw [hg0x] at h1
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      linarith⟩
  have hh_approx : ∀ x ∈ X₁, ∀ n : ℕ, 0 ≤ g n x - h x ∧ g n x - h x ≤ (1 / 2 : ℝ) ^ n := by
    intro x hx n
    refine ⟨sub_nonneg.mpr (ciInf_le (hh_bdd x hx) n), ?_⟩
    have hle : g n x - (1 / 2 : ℝ) ^ n ≤ h x := le_ciInf fun m ↦ by
      rcases le_or_gt n m with hnm | hmn
      · have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        linarith [hg_diff_le x hx n m hnm, hpow]
      · have hanti : g n x ≤ g m x := hg_anti x hx hmn.le
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        linarith
    linarith
  change InjOn h X₁
  intro x₀ hx₀ x₁ hx₁ hh_eq
  by_contra hne
  have hdiff_ex : ∃ i : ℕ, g (i + 1) x₁ - g (i + 1) x₀ ≠ g i x₁ - g i x₀ := by
    by_contra hall; push Not at hall
    have hconst : ∀ n : ℕ, g n x₁ - g n x₀ = x₁ - x₀ := by
      intro n; induction n with
      | zero =>
        have hg0' : g 0 = id := hg0
        simp [hg0']
      | succ n ih => exact (hall n).trans ih
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < |x₁ - x₀| / 4 by
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) (by norm_num))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hh_approx x₀ hx₀ N
    have h2 := hh_approx x₁ hx₁ N
    have h3 := hconst N
    rw [hh_eq] at h1
    have habs : |x₁ - x₀| ≤ (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N := by
      rw [← h3, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  obtain ⟨i, hi_diff⟩ := hdiff_ex
  have hi_act : act i = true := by
    by_contra hnot
    have hf_id := hact_false i (Bool.eq_false_iff.mpr hnot)
    apply hi_diff
    simp [hg_succ i, hf_id]
  have hi_inj : InjOn (f i) (g i '' X₁) := by
    obtain ⟨_, hcorr_i, _⟩ := hact_true i hi_act
    exact hcorr_i.injOn
  have hv_ne : g (i + 1) x₀ ≠ g (i + 1) x₁ := fun heq ↦ by
    apply hi_diff
    have hu_eq : g i x₀ = g i x₁ := hi_inj (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hx₁) <|
      by simpa [hg_succ i] using heq
    rw [heq, hu_eq, sub_self, sub_self]
  have hsplit : ∀ {y₀ y₁ : ℝ}, y₀ ∈ X₁ → y₁ ∈ X₁ → g (i + 1) y₀ < g (i + 1) y₁ →
      g (i + 1) y₁ - g (i + 1) y₀ ≠ g i y₁ - g i y₀ → h y₀ < h y₁ := by
    intro y₀ y₁ hy₀ hy₁ hv_lt hdiff
    obtain ⟨_, hcorr_i, _, _, _, hseq_i, _⟩ := hact_true i hi_act
    obtain ⟨hXc_i, _, hcompl_i, _, _, _, _, _, _, hfV_i, hfOff_i⟩ :=
      isRightGapCorrection_iff.mp hcorr_i
    have hleft_i := hcorr_i.left_image_block
    have hf_eq : ∀ z, f i (g i z) = g (i + 1) z := fun z ↦ by
      simp [hg_succ i]
    have hbar_ex : ∃ c : ℝ, (c = q i ∨ ∃ k > 0, c = aSeq i k) ∧
        g (i + 1) y₀ < c ∧ c ≤ g (i + 1) y₁ := by
      by_cases hu0 : g i y₀ ∈ ⋃ j > 0, V i j <;>
        by_cases hu1 : g i y₁ ∈ ⋃ k > 0, V i k
      · simp only [mem_iUnion, exists_prop] at hu0 hu1
        obtain ⟨j, hj0, hVj⟩ := hu0
        obtain ⟨k, hk0, hVk⟩ := hu1
        rcases lt_trichotomy j k with hjk | rfl | hkj
        · refine ⟨aSeq i k, Or.inr ⟨k, hk0, rfl⟩, ?_, ?_⟩
          · have hv0_le : g (i + 1) y₀ ≤ f i (sSup (V i j)) := by
              rw [← hf_eq, hfV_i j hj0 _ hVj, hfV_i j hj0 _ (hcorr_i.bdd_blocks.1 j).2.2.1]
              exact sub_le_sub_right (le_csSup (hcorr_i.bdd_blocks.1 j).1.bddAbove hVj) _
            exact hv0_le.trans_lt ((hseq_i k hk0).2.2.2.2.1 ▸ hleft_i.2.1 hj0 hjk)
          · rw [← hf_eq, hfV_i k hk0 _ hVk, ← (hseq_i k hk0).2.2.2.2.1,
              hfV_i k hk0 _ (hcorr_i.bdd_blocks.1 k).2.1]
            exact sub_le_sub_right (csInf_le (hcorr_i.bdd_blocks.1 k).1.bddBelow hVk) _
        · exfalso; apply hdiff
          rw [← hf_eq, ← hf_eq, hfV_i j hj0 _ hVj, hfV_i j hj0 _ hVk]
          ring
        · have hv1_le : g (i + 1) y₁ ≤ f i (sSup (V i k)) := by
            rw [← hf_eq, hfV_i k hk0 _ hVk, hfV_i k hk0 _ (hcorr_i.bdd_blocks.1 k).2.2.1]
            exact sub_le_sub_right (le_csSup (hcorr_i.bdd_blocks.1 k).1.bddAbove hVk) _
          have hv0_ge : f i (sInf (V i j)) ≤ g (i + 1) y₀ := by
            rw [← hf_eq, hfV_i j hj0 _ hVj, hfV_i j hj0 _ (hcorr_i.bdd_blocks.1 j).2.1]
            exact sub_le_sub_right (csInf_le (hcorr_i.bdd_blocks.1 j).1.bddBelow hVj) _
          exact absurd (hv_lt.trans_le (hv1_le.trans ((hleft_i.2.1 hk0 hkj).le.trans hv0_ge)))
            (lt_irrefl _)
      · simp only [mem_iUnion, exists_prop] at hu0
        obtain ⟨j, hj0, hVj⟩ := hu0
        have hv0_oo : g (i + 1) y₀ ∈ Ioo (p i) (q i) := by
          rw [← hf_eq, hfV_i j hj0 _ hVj]
          have hlo := (hleft_i.1 hj0).1
          have hhi := (hleft_i.1 hj0).2.2.1
          rw [(hleft_i.1 hj0).2.2.2.1] at hlo
          rw [(hleft_i.1 hj0).2.2.2.2] at hhi
          exact ⟨hlo.trans_le (by linarith [csInf_le (hcorr_i.bdd_blocks.1 j).1.bddBelow hVj]),
            lt_of_le_of_lt (by linarith [le_csSup (hcorr_i.bdd_blocks.1 j).1.bddAbove hVj]) hhi⟩
        have hv1_eq : g (i + 1) y₁ = g i y₁ := by
          rw [← hf_eq]; exact hfOff_i _ ⟨mem_image_of_mem _ hy₁, hu1⟩
        have hq_le : q i ≤ g (i + 1) y₁ := by_contra fun hlt1 ↦ by
          have hmem : g i y₁ ∈ Ioo (p i) (q i) :=
            ⟨hv0_oo.1.trans (hv1_eq ▸ hv_lt), hv1_eq ▸ not_le.mp hlt1⟩
          exact hcompl_i hmem (mem_image_of_mem _ hy₁)
        exact ⟨q i, Or.inl rfl, hv0_oo.2, hq_le⟩
      · simp only [mem_iUnion, exists_prop] at hu1
        obtain ⟨k, hk0, hVk⟩ := hu1
        have hv0_eq : g (i + 1) y₀ = g i y₀ := by
          rw [← hf_eq]; exact hfOff_i _ ⟨mem_image_of_mem _ hy₀, hu0⟩
        have hv1_oo : g (i + 1) y₁ ∈ Ioo (p i) (q i) := by
          rw [← hf_eq, hfV_i k hk0 _ hVk]
          have hlo := (hleft_i.1 hk0).1
          have hhi := (hleft_i.1 hk0).2.2.1
          rw [(hleft_i.1 hk0).2.2.2.1] at hlo
          rw [(hleft_i.1 hk0).2.2.2.2] at hhi
          exact ⟨hlo.trans_le (by linarith [csInf_le (hcorr_i.bdd_blocks.1 k).1.bddBelow hVk]),
            lt_of_le_of_lt (by linarith [le_csSup (hcorr_i.bdd_blocks.1 k).1.bddAbove hVk]) hhi⟩
        have hp_ge : g (i + 1) y₀ ≤ p i := by_contra fun hgt1 ↦ by
          have hmem : g i y₀ ∈ Ioo (p i) (q i) :=
            ⟨hv0_eq ▸ not_le.mp hgt1, (hv0_eq ▸ hv_lt).trans hv1_oo.2⟩
          exact hcompl_i hmem (mem_image_of_mem _ hy₀)
        have ha_lt : aSeq i k ≤ g (i + 1) y₁ := by
          rw [← hf_eq, hfV_i k hk0 _ hVk, ← (hseq_i k hk0).2.2.2.2.1,
            hfV_i k hk0 _ (hcorr_i.bdd_blocks.1 k).2.1]
          exact sub_le_sub_right (csInf_le (hcorr_i.bdd_blocks.1 k).1.bddBelow hVk) _
        have hp_lt_a : p i < aSeq i k :=
          (hseq_i k hk0).2.2.2.2.1 ▸ (hleft_i.1 hk0).1
        exact ⟨aSeq i k, Or.inr ⟨k, hk0, rfl⟩, hp_ge.trans_lt hp_lt_a, ha_lt⟩
      · exfalso; apply hdiff
        rw [← hf_eq, ← hf_eq, hfOff_i _ ⟨mem_image_of_mem _ hy₀, hu0⟩,
          hfOff_i _ ⟨mem_image_of_mem _ hy₁, hu1⟩]
    obtain ⟨c, hc, hv0_c, hc_v1⟩ := hbar_ex
    have hc_le : c ≤ h y₁ := le_ciInf fun m ↦ by
      rcases le_or_gt (i + 1) m with him | hmi
      · exact (hbar_stay him hi_act hc).2 y₁ hy₁ hc_v1
      · exact hc_v1.trans (hg_anti y₁ hy₁ hmi.le)
    exact (ciInf_le (hh_bdd y₀ hy₀) (i + 1)).trans_lt (hv0_c.trans_le hc_le)
  rcases lt_or_gt_of_ne hv_ne with hlt | hgt
  · exact absurd hh_eq (hsplit hx₀ hx₁ hlt hi_diff).ne
  · exact absurd hh_eq.symm (hsplit hx₁ hx₀ hgt (fun h ↦ hi_diff (by linarith))).ne

private lemma gapCorrection_limit_isLeftOriented {X₁ : Set ℝ} (hX₁c : IsCompact X₁)
    (hX₁left : IsLeftOriented X₁)
    {g : ℕ → ℝ → ℝ} {act : ℕ → Bool} {f : ℕ → ℝ → ℝ} {V : ℕ → ℕ → Set ℝ}
    {p q : ℕ → ℝ} {aSeq : ℕ → ℕ → ℝ} {iSeq : ℕ → ℕ → Set ℝ}
    (hg0 : g 0 = id) (hg_succ : ∀ n : ℕ, g (n + 1) = f n ∘ g n)
    (hg_homeo : ∀ n : ℕ, ∃ e : ↥X₁ ≃ₜ ↥(g n '' X₁), ∀ x : ↥X₁, (e x : ℝ) = g n x.1)
    (hact_false : ∀ i : ℕ, act i = false → f i = id)
    (hact_true : ∀ i : ℕ, act i = true →
      p i < q i ∧
      IsRightGapCorrection (g i '' X₁) (p i) (q i) ((1 / 2 : ℝ) ^ (i + 2)) (f i) (V i) ∧
      (∃ η : ℝ, 0 < η ∧ η < min (q i - p i) ((1 / 2 : ℝ) ^ (i + 2)) ∧
        (⋃ k : ℕ, V i k) = (g i '' X₁) ∩ Ioo (q i) (q i + η)) ∧
      q i ∈ g (i + 1) '' X₁ ∧
      connectedComponentIn (g (i + 1) '' X₁) (q i) = {q i} ∧
      (∀ k : ℕ, 0 < k → aSeq i k ∈ iSeq i k ∧ iSeq i k ∈ intervalsOf (g (i + 1) '' X₁) ∧
        sInf (iSeq i k) = aSeq i k ∧ aSeq i k < q i ∧
        f i (sInf (V i k)) = aSeq i k ∧ iSeq i k ⊆ Ioo (p i) (q i)) ∧
      (∀ {j k : ℕ}, 0 < j → j < k → aSeq i j < aSeq i k) ∧
      (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k))
    {h : ℝ → ℝ} (hh_approx : ∀ x ∈ X₁, ∀ n : ℕ, 0 ≤ g n x - h x ∧ g n x - h x ≤ (1 / 2 : ℝ) ^ n)
    (hh_inj : InjOn h X₁)
    (hX_inf_c : IsCompact (h '' X₁))
    (e_inf : ↥X₁ ≃ₜ ↥(h '' X₁)) (he_inf_app : ∀ x : ↥X₁, (e_inf x : ℝ) = h x.1) :
    IsLeftOriented (h '' X₁) := by
  let X_inf : Set ℝ := h '' X₁
  intro J hJ hJ_uniq
  have hJ' := mem_intervalsOf_iff.mp hJ
  obtain ⟨⟨y₀, hy₀, hJ_eq⟩, _⟩ := isIntervalOf_iff.mp hJ'
  obtain ⟨x₀, hx₀, rfl⟩ := hy₀
  let I₁ : Set ℝ := connectedComponentIn X₁ x₀
  have hI₁_sub : I₁ ⊆ X₁ := connectedComponentIn_subset X₁ x₀
  have hJ_img : h '' I₁ = J := by
    rw [hJ_eq]
    exact image_connectedComponentIn_of_homeomorph e_inf he_inf_app hx₀
  have hI₁_mem : I₁ ∈ intervalsOf X₁ :=
    (intervalsOf_image_homeomorph_iff e_inf he_inf_app hI₁_sub).mp (hJ_img ▸ hJ)
  have hI₁' := mem_intervalsOf_iff.mp hI₁_mem
  have hg_shift : ∀ n : ℕ, ∀ x ∈ I₁, g n x - g n x₀ = x - x₀ := by
    intro n
    induction n with
    | zero =>
      intro x _
      have hg0' : g 0 = id := hg0
      simp [hg0']
    | succ n ih =>
      intro x hxI₁
      by_cases hn_act : act n = true
      · obtain ⟨_, hcorr_n, _⟩ := hact_true n hn_act
        obtain ⟨e_n, he_n⟩ := hg_homeo n
        have hg_cont : ContinuousOn (g n) X₁ := continuousOn_of_homeomorph e_n he_n
        have hconn_img : IsPreconnected (g n '' I₁) :=
          isPreconnected_connectedComponentIn.image (g n) (hg_cont.mono hI₁_sub)
        obtain ⟨c, hc⟩ := hcorr_n.eq_sub_const_on_connectedComponentIn hconn_img
          (image_mono hI₁_sub)
        have h1 := hc (g n x) (mem_image_of_mem _ hxI₁)
        have h0 := hc (g n x₀) (mem_image_of_mem _ (mem_connectedComponentIn hx₀))
        rw [hg_succ n, comp_apply, comp_apply, h1, h0]
        linarith [ih x hxI₁]
      · have hf_id : f n = id := hact_false n (Bool.eq_false_iff.mpr hn_act)
        rw [hg_succ n, hf_id, id_comp]
        exact ih x hxI₁
  have hh_shift : ∀ x ∈ I₁, h x = x + (h x₀ - x₀) := fun x hxI₁ ↦ by
    have hdiff_zero : h x - h x₀ - (x - x₀) = 0 := by
      by_contra hne
      have hpos : 0 < |h x - h x₀ - (x - x₀)| / 2 := div_pos (abs_pos.mpr hne) two_pos
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have h1 := hh_approx x (hI₁_sub hxI₁) N
      have h0 := hh_approx x₀ hx₀ N
      have hs := hg_shift N x hxI₁
      have habs : |h x - h x₀ - (x - x₀)| ≤ (1 / 2 : ℝ) ^ N := by
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
      linarith
    linarith
  obtain ⟨hltI₁, hI₁cc⟩ := IsIntervalOf.eq_Icc hX₁c hI₁_mem
  have hsInf_I₁_mem : sInf I₁ ∈ I₁ := hI₁cc.symm.subset (left_mem_Icc.mpr hltI₁.le)
  have hJ_sInf : sInf J = h (sInf I₁) := by
    refine le_antisymm (csInf_le (hJ'.isCompact hX_inf_c).bddBelow
      (hJ_img ▸ mem_image_of_mem h hsInf_I₁_mem)) (hJ_img ▸ le_csInf (hI₁'.nonempty.image h) ?_)
    rintro _ ⟨x, hxI₁, rfl⟩
    rw [hh_shift x hxI₁, hh_shift (sInf I₁) hsInf_I₁_mem]
    exact add_le_add_left (csInf_le (hI₁'.isCompact hX₁c).bddBelow hxI₁) _
  have hI₁_uniq : ∃! a : ℝ, IsRealFreeEndpoint X₁ I₁ a := by
    obtain ⟨z₀, hz₀, hz₀_u⟩ := hJ_uniq
    have hz₀_J : z₀ ∈ J := by
      obtain ⟨hltJ, hJcc⟩ := IsIntervalOf.eq_Icc hX_inf_c hJ
      rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hX_inf_c hJ z₀).mp hz₀ with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hJcc.symm.subset (left_mem_Icc.mpr hltJ.le)
      · exact hJcc.symm.subset (right_mem_Icc.mpr hltJ.le)
    obtain ⟨a₀, ha₀I, rfl⟩ := hJ_img ▸ hz₀_J
    refine ⟨a₀, (isRealFreeEndpoint_of_homeomorph_iff e_inf he_inf_app hI₁_sub
      (hI₁_sub ha₀I)).mp (hJ_img ▸ hz₀), fun a₁ ha₁ ↦ ?_⟩
    have ha₁_I : a₁ ∈ I₁ := by
      rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hX₁c hI₁_mem a₁).mp ha₁ with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [hsInf_I₁_mem, hI₁cc.symm.subset (right_mem_Icc.mpr hltI₁.le)]
    have hha₁ := (isRealFreeEndpoint_of_homeomorph_iff e_inf he_inf_app hI₁_sub
      (hI₁_sub ha₁_I)).mpr ha₁
    exact hh_inj (hI₁_sub ha₁_I) (hI₁_sub ha₀I) (hz₀_u (h a₁) (hJ_img ▸ hha₁))
  rw [hJ_sInf, ← hJ_img]
  exact (isRealFreeEndpoint_of_homeomorph_iff e_inf he_inf_app hI₁_sub
    (hI₁_sub hsInf_I₁_mem)).mpr (hX₁left I₁ hI₁_mem hI₁_uniq)

/-- Uniform convergence, homeomorphic embedding, and preservation of left-orientation, clopen
unique-free-endpoint property, and minimum interval for the limit `h x := ⨅ n, g n x`. -/
theorem exists_uniformLimit_homeomorph_of_correctionSeq {X₁ I_min : Set ℝ}
    (hX₁ne : X₁.Nonempty) (hX₁c : IsCompact X₁) (hX₁left : IsLeftOriented X₁)
    (hX₁clopen : ∀ W : Set ↥X₁, W.Nonempty → IsClopen W →
      ∃ x : ↥X₁, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥X₁, IsFreeEndpoint (connectedComponent x) e)
    (hI_min_int : I_min ∈ intervalsOf X₁) (hsInf_min : sInf X₁ ∈ I_min)
    {g : ℕ → ℝ → ℝ} {act : ℕ → Bool} {f : ℕ → ℝ → ℝ} {V : ℕ → ℕ → Set ℝ}
    {p q : ℕ → ℝ} {aSeq : ℕ → ℕ → ℝ} {iSeq : ℕ → ℕ → Set ℝ}
    (hg0 : g 0 = id) (hg_succ : ∀ n : ℕ, g (n + 1) = f n ∘ g n)
    (hg_homeo : ∀ n : ℕ, ∃ e : ↥X₁ ≃ₜ ↥(g n '' X₁), ∀ x : ↥X₁, (e x : ℝ) = g n x.1)
    (hsInf_g : ∀ n : ℕ, sInf (g n '' X₁) = sInf X₁)
    (hg_fix : ∀ n : ℕ, ∀ x ∈ I_min, g n x = x)
    (hg_step_bound : ∀ n : ℕ, ∀ x ∈ X₁,
      0 ≤ g n x - g (n + 1) x ∧ g n x - g (n + 1) x < (1 / 2 : ℝ) ^ (n + 1))
    (hact_false : ∀ i : ℕ, act i = false → f i = id)
    (hact_true : ∀ i : ℕ, act i = true →
      p i < q i ∧
      IsRightGapCorrection (g i '' X₁) (p i) (q i) ((1 / 2 : ℝ) ^ (i + 2)) (f i) (V i) ∧
      (∃ η : ℝ, 0 < η ∧ η < min (q i - p i) ((1 / 2 : ℝ) ^ (i + 2)) ∧
        (⋃ k : ℕ, V i k) = (g i '' X₁) ∩ Ioo (q i) (q i + η)) ∧
      q i ∈ g (i + 1) '' X₁ ∧
      connectedComponentIn (g (i + 1) '' X₁) (q i) = {q i} ∧
      (∀ k : ℕ, 0 < k → aSeq i k ∈ iSeq i k ∧ iSeq i k ∈ intervalsOf (g (i + 1) '' X₁) ∧
        sInf (iSeq i k) = aSeq i k ∧ aSeq i k < q i ∧
        f i (sInf (V i k)) = aSeq i k ∧ iSeq i k ⊆ Ioo (p i) (q i)) ∧
      (∀ {j k : ℕ}, 0 < j → j < k → aSeq i j < aSeq i k) ∧
      (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k))
    (hbar_step : ∀ {i j : ℕ}, i < j → act i = true → act j = true →
      ∀ c : ℝ, (c = q i ∨ ∃ k > 0, c = aSeq i k) → c ≠ q j ∧ c ∉ ⋃ l > 0, V j l) :
    let h : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, g n x
    ∃ e_inf : ↥X₁ ≃ₜ ↥(h '' X₁),
      (∀ x : ↥X₁, (e_inf x : ℝ) = h x.1) ∧
      (h '' X₁).Nonempty ∧ IsCompact (h '' X₁) ∧ IsLeftOriented (h '' X₁) ∧
      (∀ W : Set ↥(h '' X₁), W.Nonempty → IsClopen W →
        ∃ x : ↥(h '' X₁), connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
          ∃! e : ↥(h '' X₁), IsFreeEndpoint (connectedComponent x) e) ∧
      I_min ∈ intervalsOf (h '' X₁) ∧ sInf (h '' X₁) = sInf X₁ ∧
      InjOn h X₁ ∧
      (∀ x ∈ X₁, Antitone (fun n ↦ g n x)) ∧
      (∀ x ∈ X₁, BddBelow (range fun n ↦ g n x)) ∧
      (∀ x ∈ X₁, ∀ n : ℕ, 0 ≤ g n x - h x ∧ g n x - h x ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ {i m : ℕ}, i + 1 ≤ m → act i = true →
        ∀ {c : ℝ}, (c = q i ∨ ∃ k > 0, c = aSeq i k) →
          c ∈ g m '' X₁ ∧ ∀ z ∈ X₁, c ≤ g (i + 1) z → c ≤ g m z) := by
  let h : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, g n x
  have hg_anti : ∀ x ∈ X₁, Antitone (fun n ↦ g n x) := fun x hx ↦
    antitone_nat_of_succ_le fun n ↦ by linarith [hg_step_bound n x hx]
  have hg_diff_le : ∀ x ∈ X₁, ∀ m n : ℕ, m ≤ n →
      g m x - g n x ≤ (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n := fun x hx m n hmn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hg_step_bound (m + k) x hx
      have hpow : (1 / 2 : ℝ) ^ (m + k + 1) = (1 / 2 : ℝ) ^ (m + k) / 2 := by ring
      rw [← add_assoc]
      linarith [ih (Nat.le_add_right m k), hpow]
  let h : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, g n x
  have hh_bdd : ∀ x ∈ X₁, BddBelow (range fun n ↦ g n x) := fun x hx ↦
    ⟨x - 1, by
      rintro _ ⟨n, rfl⟩
      have h1 := hg_diff_le x hx 0 n (Nat.zero_le n)
      have hg0 : g 0 x = x := congrFun hg0 x
      rw [hg0] at h1
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      linarith⟩
  have hh_approx : ∀ x ∈ X₁, ∀ n : ℕ, 0 ≤ g n x - h x ∧ g n x - h x ≤ (1 / 2 : ℝ) ^ n := by
    intro x hx n
    refine ⟨sub_nonneg.mpr (ciInf_le (hh_bdd x hx) n), ?_⟩
    have hle : g n x - (1 / 2 : ℝ) ^ n ≤ h x := le_ciInf fun m ↦ by
      rcases le_or_gt n m with hnm | hmn
      · have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        linarith [hg_diff_le x hx n m hnm, hpow]
      · have hanti : g n x ≤ g m x := hg_anti x hx hmn.le
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        linarith
    linarith
  have hh_cont : ContinuousOn h X₁ := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 3)
      (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨e_N, he_N⟩ := hg_homeo N
    have hgN_cont : ContinuousOn (g N) X₁ := continuousOn_of_homeomorph e_N he_N
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousOn_iff.mp hgN_cont x hx (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    have h1 := hh_approx x hx N
    have h2 := hh_approx y hy N
    have h3 := hδ_lt y hy hdist
    rw [Real.dist_eq, abs_lt] at h3 ⊢
    constructor <;> linarith
  have hbar_stay : ∀ {i m : ℕ}, i + 1 ≤ m → act i = true →
      ∀ {c : ℝ}, (c = q i ∨ ∃ k > 0, c = aSeq i k) →
        c ∈ g m '' X₁ ∧ ∀ z ∈ X₁, c ≤ g (i + 1) z → c ≤ g m z :=
    fun {i m} him hi {c} hc ↦
      gapCorrection_barrier_stay hg_succ hact_false hact_true hbar_step him hi hc
  have hh_inj : InjOn h X₁ :=
    gapCorrection_limit_injOn hg0 hg_succ hg_step_bound hact_false hact_true hbar_stay
  let X_inf : Set ℝ := h '' X₁
  have hX_inf_c : IsCompact X_inf := hX₁c.image_of_continuousOn hh_cont
  have hX_inf_ne : X_inf.Nonempty := ⟨h (sInf X₁), mem_image_of_mem h (hX₁c.sInf_mem hX₁ne)⟩
  let e_inf : ↥X₁ ≃ₜ ↥X_inf := by
    have _ : CompactSpace ↥X₁ := isCompact_iff_compactSpace.mp hX₁c
    let f_sub : ↥X₁ → ↥X_inf := fun x ↦ ⟨h x.1, mem_image_of_mem h x.2⟩
    have hf_cont : Continuous f_sub :=
      (hh_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
    have hf_bij : Bijective f_sub :=
      ⟨fun _ _ eq ↦ Subtype.ext (hh_inj (Subtype.prop _) (Subtype.prop _)
          (congrArg (Subtype.val : ↥X_inf → ℝ) eq)),
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_sub hf_bij)
  have he_inf_app : ∀ x : ↥X₁, (e_inf x : ℝ) = h x.1 := fun _ ↦ rfl
  have hX_inf_clopen := exists_clopen_unique_free_transport e_inf hX₁clopen
  have hX_inf_left : IsLeftOriented X_inf :=
    gapCorrection_limit_isLeftOriented hX₁c hX₁left hg0 hg_succ hg_homeo hact_false hact_true
      hh_approx hh_inj hX_inf_c e_inf he_inf_app
  have hI_min_fix : ∀ x ∈ I_min, h x = x := fun x hxI ↦ by
    have hconst : ∀ n : ℕ, g n x = x := fun n ↦ hg_fix n x hxI
    change (⨅ n : ℕ, g n x) = x
    simp [hconst]
  have hI_min_img : h '' I_min = I_min := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; rw [hI_min_fix x hx]; exact hx,
      fun hy ↦ ⟨y, hy, hI_min_fix y hy⟩⟩
  have hI_min_inf : I_min ∈ intervalsOf X_inf := by
    rw [← hI_min_img]
    exact (intervalsOf_image_homeomorph_iff e_inf he_inf_app
      (mem_intervalsOf_iff.mp hI_min_int).subset).mpr hI_min_int
  have hsInf_inf_eq : sInf X_inf = sInf X₁ := by
    have hsInf_mem_inf : sInf X₁ ∈ X_inf :=
      (mem_intervalsOf_iff.mp hI_min_inf).subset hsInf_min
    refine le_antisymm (csInf_le hX_inf_c.bddBelow hsInf_mem_inf) (le_csInf hX_inf_ne ?_)
    rintro _ ⟨x, hxX₁, rfl⟩
    refine le_ciInf fun n ↦ ?_
    have hsInf_n := hsInf_g n
    obtain ⟨e_n, he_n⟩ := hg_homeo n
    have hgn_c : IsCompact (g n '' X₁) :=
      hX₁c.image_of_continuousOn (continuousOn_of_homeomorph e_n he_n)
    exact hsInf_n ▸ csInf_le hgn_c.bddBelow (mem_image_of_mem _ hxX₁)
  exact ⟨e_inf, he_inf_app, hX_inf_ne, hX_inf_c, hX_inf_left, hX_inf_clopen, hI_min_inf,
    hsInf_inf_eq, hh_inj, hg_anti, hh_bdd, hh_approx, hbar_stay⟩

end LimitHelpers

end Papers.arxiv_2312_13047

end

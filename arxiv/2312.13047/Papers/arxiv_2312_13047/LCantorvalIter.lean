module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.LCantorvalCriterion

import TauCeti.Topology.ConnectedComponents

/-!
# Inductive Gap-Correction Sequence for Theorem 9 (`arXiv:2312.13047`, Section 3)

This module constructs the inductive sequence of right-half gap corrections used in the proof of
Theorem 9 (`\label{thm11}`) in Section 3 of Wojciech Bielas, Mateusz Kula, and Szymon Plewik,
*On compact subsets of the reals* (`arXiv:2312.13047v1`).

## Main declarations (in `Papers.«arxiv-2312.13047»`)

- `continuousOn_of_homeomorph`: continuity on `X` from agreement with `↥X ≃ₜ ↥Y`.
- `exists_clopen_unique_free_transport`: transport of the clopen unique-free-endpoint condition
  across homeomorphisms.
- `exists_gapCorrection_sequence`: existence of the inductive sequence `(g n)` of homeomorphic
  gap-corrected embeddings starting from a left-oriented compact `X₁ ⊆ ℝ` with interval minimum.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, Theorem 9 (`\label{thm11}`, lines 346--360): `exists_gapCorrection_sequence`.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Inductive gap-correction sequence -/

section GapCorrectionSequence
/-- A map `f : ℝ → ℝ` agreeing on `X` with a homeomorphism `↥X ≃ₜ ↥Y` is continuous on `X`. -/
lemma continuousOn_of_homeomorph {X Y : Set ℝ} {f : ℝ → ℝ}
    (e : ↥X ≃ₜ ↥Y) (he : ∀ x : ↥X, (e x : ℝ) = f x.1) : ContinuousOn f X :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp e.continuous).congr fun x ↦ he x)

/-- Transport of the nonempty-clopen unique-free-endpoint property along a homeomorphism. -/
lemma exists_clopen_unique_free_transport {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hclopen : ∀ W : Set X, W.Nonempty → IsClopen W →
      ∃ x : X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! a : X, IsFreeEndpoint (connectedComponent x) a) :
    ∀ W : Set Y, W.Nonempty → IsClopen W →
      ∃ y : Y, connectedComponent y ⊆ W ∧ (connectedComponent y).Nontrivial ∧
        ∃! b : Y, IsFreeEndpoint (connectedComponent y) b := by
  intro W ⟨y₀, hy₀⟩ hW
  obtain ⟨x, hxW, hx_nt, a, ha, ha_u⟩ :=
    hclopen (e ⁻¹' W) ⟨e.symm y₀, by simpa using hy₀⟩ (hW.preimage e.continuous)
  refine ⟨e x, ?_, ?_, e a, ?_, ?_⟩
  · rw [← e.image_connectedComponent]
    exact image_subset_iff.mpr hxW
  · obtain ⟨u, hu, v, hv, huv⟩ := hx_nt
    rw [← e.image_connectedComponent]
    exact ⟨e u, mem_image_of_mem e hu, e v, mem_image_of_mem e hv, fun h ↦ huv (e.injective h)⟩
  · rw [← e.image_connectedComponent]
    exact (homeomorph_isFreeEndpoint_iff e).mpr ha
  · intro b hb
    rw [← e.image_connectedComponent] at hb
    obtain ⟨a', rfl⟩ := (Equiv.surjective e.toEquiv) b
    exact congrArg e (ha_u a' ((homeomorph_isFreeEndpoint_iff e).mp hb))

private structure IterStep where
  active : Bool
  gBefore : ℝ → ℝ
  f : ℝ → ℝ
  V : ℕ → Set ℝ
  η : ℝ
  p : ℝ
  q : ℝ
  aSeq : ℕ → ℝ
  iSeq : ℕ → Set ℝ

private def StepActiveSpec (X₁ : Set ℝ) (G_enum : ℕ → ↥(gapsOf X₁)) (n : ℕ) : Prop :=
  (∀ j : ℕ, j < n → G_enum j ≠ G_enum n) ∧
    ∃ p₀ q₀ : ℝ, p₀ < q₀ ∧ (G_enum n).1 = Ioo p₀ q₀ ∧ connectedComponentIn X₁ q₀ = {q₀}

private def IsGoodStep (X₁ : Set ℝ) (G_enum : ℕ → ↥(gapsOf X₁)) (g : ℝ → ℝ)
    (i : ℕ) (s : IterStep) : Prop :=
  (s.active = true ↔ StepActiveSpec X₁ G_enum i) ∧
  (s.active = false → s.f = id) ∧
  (s.active = true →
    (∃ e : ↥X₁ ≃ₜ ↥(s.gBefore '' X₁), ∀ x : ↥X₁, (e x : ℝ) = s.gBefore x.1) ∧
    (∃ p₀ q₀ : ℝ, p₀ < q₀ ∧ (G_enum i).1 = Ioo p₀ q₀ ∧ connectedComponentIn X₁ q₀ = {q₀} ∧
      s.q = g q₀ ∧ s.q = s.gBefore q₀) ∧
    s.p < s.q ∧
    IsRightGapCorrection (s.gBefore '' X₁) s.p s.q ((1 / 2 : ℝ) ^ (i + 2)) s.f s.V ∧
    0 < s.η ∧ s.η < min (s.q - s.p) ((1 / 2 : ℝ) ^ (i + 2)) ∧
    (⋃ k : ℕ, s.V k) = (s.gBefore '' X₁) ∩ Ioo s.q (s.q + s.η) ∧
    s.q ∈ g '' X₁ ∧ connectedComponentIn (g '' X₁) s.q = {s.q} ∧
    (∀ k : ℕ, 0 < k → s.aSeq k ∈ s.iSeq k ∧ s.iSeq k ∈ intervalsOf (g '' X₁) ∧
      sInf (s.iSeq k) = s.aSeq k ∧ s.aSeq k < s.q ∧ s.f (sInf (s.V k)) = s.aSeq k ∧
      s.iSeq k ⊆ Ioo s.p s.q) ∧
    (∀ {j k : ℕ}, 0 < j → j < k → s.aSeq j < s.aSeq k) ∧
    (∀ r < s.q, ∃ k : ℕ, 0 < k ∧ r < s.aSeq k))

private def IterInv (X₁ I_min : Set ℝ) (G_enum : ℕ → ↥(gapsOf X₁))
    (n : ℕ) (g : ℝ → ℝ) (steps : Fin n → IterStep) : Prop :=
  IsLeftOriented (g '' X₁) ∧
  (∀ W : Set ↥(g '' X₁), W.Nonempty → IsClopen W →
    ∃ x : ↥(g '' X₁), connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
      ∃! e : ↥(g '' X₁), IsFreeEndpoint (connectedComponent x) e) ∧
  (∃ e : ↥X₁ ≃ₜ ↥(g '' X₁), ∀ x : ↥X₁, (e x : ℝ) = g x.1) ∧
  I_min ∈ intervalsOf (g '' X₁) ∧ sInf X₁ ∈ I_min ∧ sInf (g '' X₁) = sInf X₁ ∧
  (∀ x ∈ I_min, g x = x) ∧
  (n = 0 → g = id) ∧
  (∀ h : 0 < n, (steps ⟨0, h⟩).gBefore = id) ∧
  (∀ i : Fin n, ∀ hi : i.1 + 1 < n,
    (steps ⟨i.1 + 1, hi⟩).gBefore = (steps i).f ∘ (steps i).gBefore) ∧
  (∀ h : 0 < n, g = (steps ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).f ∘
    (steps ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).gBefore) ∧
  (∀ i : Fin n, IsGoodStep X₁ G_enum g i.1 (steps i)) ∧
  (∀ i j : Fin n, i < j → (steps i).active = true → (steps j).active = true →
    ∀ c : ℝ, (c = (steps i).q ∨ ∃ k > 0, c = (steps i).aSeq k) →
      c ≠ (steps j).q ∧ c ∉ ⋃ l > 0, (steps j).V l)

private lemma IterInv.homeo_ex {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {n : ℕ}
    {g : ℝ → ℝ} {steps : Fin n → IterStep} (h : IterInv X₁ I_min G_enum n g steps) :
    ∃ e : ↥X₁ ≃ₜ ↥(g '' X₁), ∀ x : ↥X₁, (e x : ℝ) = g x.1 := h.2.2.1

private lemma IterInv.sInf_eq {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {n : ℕ}
    {g : ℝ → ℝ} {steps : Fin n → IterStep} (h : IterInv X₁ I_min G_enum n g steps) :
    sInf (g '' X₁) = sInf X₁ := h.2.2.2.2.2.1

private lemma IterInv.fix_min {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {n : ℕ}
    {g : ℝ → ℝ} {steps : Fin n → IterStep} (h : IterInv X₁ I_min G_enum n g steps) :
    ∀ x ∈ I_min, g x = x := h.2.2.2.2.2.2.1

private lemma IterInv.zero_eq {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {n : ℕ}
    {g : ℝ → ℝ} {steps : Fin n → IterStep} (h : IterInv X₁ I_min G_enum n g steps)
    (hn : n = 0) : g = id := h.2.2.2.2.2.2.2.1 hn

private lemma IterInv.good_step {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {n : ℕ}
    {g : ℝ → ℝ} {steps : Fin n → IterStep} (h : IterInv X₁ I_min G_enum n g steps) (i : Fin n) :
    IsGoodStep X₁ G_enum g i.1 (steps i) := h.2.2.2.2.2.2.2.2.2.2.2.1 i

private lemma IterInv.bar_step {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {n : ℕ}
    {g : ℝ → ℝ} {steps : Fin n → IterStep} (h : IterInv X₁ I_min G_enum n g steps) :
    ∀ i j : Fin n, i < j → (steps i).active = true → (steps j).active = true →
      ∀ c : ℝ, (c = (steps i).q ∨ ∃ k > 0, c = (steps i).aSeq k) →
        c ≠ (steps j).q ∧ c ∉ ⋃ l > 0, (steps j).V l := h.2.2.2.2.2.2.2.2.2.2.2.2

private lemma IsGoodStep.aSeq_lt_q_conv {X₁ : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)} {g : ℝ → ℝ}
    {i : ℕ} {s : IterStep} (h : IsGoodStep X₁ G_enum g i s) (hi : s.active = true) :
    ∀ r < s.q, ∃ k : ℕ, 0 < k ∧ r < s.aSeq k := (h.2.2 hi).2.2.2.2.2.2.2.2.2.2.2

private lemma push_gap_along_steps {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)}
    (hX₁c : IsCompact X₁) (hX₁ne : X₁.Nonempty)
    {n : ℕ} {g : ℝ → ℝ} {steps : Fin n → IterStep} (hinv : IterInv X₁ I_min G_enum n g steps)
    {p₀ q₀ : ℝ} (hpq₀ : p₀ < q₀) (hgap₀ : Ioo p₀ q₀ ∈ gapsOf X₁)
    (htriv₀ : connectedComponentIn X₁ q₀ = {q₀})
    (hne_all : ∀ i : Fin n, (steps i).active = true → G_enum i.1 ≠ ⟨Ioo p₀ q₀, hgap₀⟩) :
    g p₀ < g q₀ ∧ Ioo (g p₀) (g q₀) ∈ gapsOf (g '' X₁) ∧
      connectedComponentIn (g '' X₁) (g q₀) = {g q₀} := by
  classical
  have ⟨_, _, _, _, _, _, _, hn0, hfirst, hstep, hlast, hgood, _⟩ := hinv
  let gAt : ℕ → ℝ → ℝ := fun m ↦ if hm : m < n then (steps ⟨m, hm⟩).gBefore else g
  have hpush : ∀ m : ℕ, m ≤ n →
      gAt m p₀ < gAt m q₀ ∧ Ioo (gAt m p₀) (gAt m q₀) ∈ gapsOf (gAt m '' X₁) ∧
        connectedComponentIn (gAt m '' X₁) (gAt m q₀) = {gAt m q₀} := by
    intro m hm
    induction m with
    | zero =>
      by_cases hn_pos : 0 < n
      · have hg0 : gAt 0 = id := by
          dsimp only [gAt]; rw [dite_eq_left hn_pos]; exact hfirst hn_pos
        simpa [hg0] using And.intro hpq₀ (And.intro hgap₀ htriv₀)
      · have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn_pos
        have hg0 : gAt 0 = id := by
          dsimp only [gAt]; rw [dite_eq_right hn_pos]; exact hn0 hn_eq
        simpa [hg0] using And.intro hpq₀ (And.intro hgap₀ htriv₀)
    | succ m ih =>
      have hm_lt : m < n := hm
      obtain ⟨hpm_qm, hgap_m, htriv_m⟩ := ih (Nat.le_of_lt hm_lt)
      have hgm_eq : gAt m = (steps ⟨m, hm_lt⟩).gBefore := by
        dsimp only [gAt]; rw [dite_eq_left hm_lt]
      have hgm1_eq : gAt (m + 1) = (steps ⟨m, hm_lt⟩).f ∘ (steps ⟨m, hm_lt⟩).gBefore := by
        by_cases hm1 : m + 1 < n
        · dsimp only [gAt]; rw [dite_eq_left hm1]; exact hstep ⟨m, hm_lt⟩ hm1
        · have hn_eq : m = n - 1 := by omega
          have hn_pos : 0 < n := Nat.zero_lt_of_lt hm_lt
          dsimp only [gAt]; rw [dite_eq_right hm1, hlast hn_pos]
          congr 1 <;> simp [hn_eq]
      rw [hgm_eq] at hpm_qm hgap_m htriv_m
      have hgm := hgood ⟨m, hm_lt⟩
      by_cases hact : (steps ⟨m, hm_lt⟩).active = true
      · obtain ⟨⟨e_m, he_m⟩, ⟨p₁, q₁, hpq₁, hG₁, _, _, hq₁_bef⟩, _, hcorr_m, _⟩ :=
          hgm.2.2 hact
        have hq₀_ne_q₁ : q₀ ≠ q₁ := by
          intro heq; subst heq
          have hGeq : (G_enum m).1 = Ioo p₀ q₀ := by
            by_contra hne_G
            have hlt_max : max p₀ p₁ < q₀ := max_lt hpq₀ hpq₁
            have hy₁ : (max p₀ p₁ + q₀) / 2 ∈ (G_enum m).1 :=
              hG₁ ▸ ⟨by linarith [le_max_right p₀ p₁], by linarith⟩
            have hy₀ : (max p₀ p₁ + q₀) / 2 ∈ Ioo p₀ q₀ :=
              ⟨by linarith [le_max_left p₀ p₁], by linarith⟩
            exact (gapsOf_pairwiseDisjoint X₁ (G_enum m).2 hgap₀ hne_G).notMem_of_mem_left hy₁ hy₀
          exact hne_all ⟨m, hm_lt⟩ hact (Subtype.ext hGeq)
        have hq₀X : q₀ ∈ X₁ := by
          simpa [csSup_Ioo hpq₀] using
            (IsGapOf.bddAbove_endpoints hX₁c hX₁ne hgap₀ bddAbove_Ioo).1
        have hq₁X : q₁ ∈ X₁ := by
          have hG₁_mem : Ioo p₁ q₁ ∈ gapsOf X₁ := hG₁ ▸ (G_enum m).2
          simpa [csSup_Ioo hpq₁] using
            (IsGapOf.bddAbove_endpoints hX₁c hX₁ne hG₁_mem bddAbove_Ioo).1
        have hinj : InjOn (steps ⟨m, hm_lt⟩).gBefore X₁ := fun x₁ hx₁ x₂ hx₂ hf ↦
          congrArg Subtype.val (e_m.injective (Subtype.ext ((he_m ⟨x₁, hx₁⟩).trans
            (hf.trans (he_m ⟨x₂, hx₂⟩).symm))))
        have hne_q : (steps ⟨m, hm_lt⟩).gBefore q₀ ≠ (steps ⟨m, hm_lt⟩).q := by
          rw [hq₁_bef]
          exact fun h ↦ hq₀_ne_q₁ (hinj hq₀X hq₁X h)
        obtain ⟨hlt_next, hgap_next⟩ :=
          hcorr_m.gap_pushforward hpm_qm hgap_m htriv_m hne_q
        have htriv_next : connectedComponentIn
            ((steps ⟨m, hm_lt⟩).f '' ((steps ⟨m, hm_lt⟩).gBefore '' X₁))
            ((steps ⟨m, hm_lt⟩).f ((steps ⟨m, hm_lt⟩).gBefore q₀)) =
            {(steps ⟨m, hm_lt⟩).f ((steps ⟨m, hm_lt⟩).gBefore q₀)} := by
          have hmem : (steps ⟨m, hm_lt⟩).gBefore q₀ ∈ (steps ⟨m, hm_lt⟩).gBefore '' X₁ :=
            mem_image_of_mem _ hq₀X
          rw [← image_connectedComponentIn_of_homeomorph hcorr_m.homeomorph
              hcorr_m.homeomorph_apply hmem, htriv_m, image_singleton]
        simpa [hgm1_eq, image_image] using And.intro hlt_next (And.intro hgap_next htriv_next)
      · have hact_f : (steps ⟨m, hm_lt⟩).active = false := Bool.eq_false_iff.mpr hact
        have hf_id : (steps ⟨m, hm_lt⟩).f = id := hgm.2.1 hact_f
        simpa [hgm1_eq, hf_id] using And.intro hpm_qm (And.intro hgap_m htriv_m)
  simpa [gAt] using hpush n le_rfl

private lemma step_iterInv {X₁ I_min : Set ℝ} {G_enum : ℕ → ↥(gapsOf X₁)}
    (hX₁ne : X₁.Nonempty) (hX₁c : IsCompact X₁) (hsInf_min : sInf X₁ ∈ I_min)
    (n : ℕ) (g : ℝ → ℝ) (steps : Fin n → IterStep)
    (hinv : IterInv X₁ I_min G_enum n g steps) :
    ∃ (g' : ℝ → ℝ) (s : IterStep), s.gBefore = g ∧ g' = s.f ∘ g ∧
      IterInv X₁ I_min G_enum (n + 1) g' (Fin.snoc steps s) ∧
      ∀ x ∈ X₁, 0 ≤ g x - g' x ∧ g x - g' x < (1 / 2 : ℝ) ^ (n + 1) := by
  classical
  let Y := g '' X₁
  have ⟨hY_left, hY_clopen, ⟨e_Y, he_Y⟩, hI_min_Y, hsInf_min_Y, hsInf_Y_eq, hg_Imin,
    hn0, hfirst, hstep, hlast, hgood, hbar⟩ := hinv
  have hYc : IsCompact Y := hX₁c.image_of_continuousOn (continuousOn_of_homeomorph e_Y he_Y)
  have hYne : Y.Nonempty := ⟨g (sInf X₁), mem_image_of_mem g (hX₁c.sInf_mem hX₁ne)⟩
  by_cases hact_prop : StepActiveSpec X₁ G_enum n
  · have ⟨hG_fresh, p₀, q₀, hpq₀, hG₀_eq, htriv₀⟩ := hact_prop
    have hgap₀ : Ioo p₀ q₀ ∈ gapsOf X₁ := hG₀_eq ▸ (G_enum n).2
    have hne_all : ∀ i : Fin n, (steps i).active = true → G_enum i.1 ≠ ⟨Ioo p₀ q₀, hgap₀⟩ :=
      fun i _ h ↦ hG_fresh i.1 i.2 (Subtype.ext ((congrArg Subtype.val h).trans hG₀_eq.symm))
    obtain ⟨hpq_n, hgap_n, htriv_n⟩ :=
      push_gap_along_steps hX₁c hX₁ne hinv hpq₀ hgap₀ htriv₀ hne_all
    let p_n := g p₀
    let q_n := g q₀
    have hq_n_Y : q_n ∈ Y := by
      have hsub := connectedComponentIn_subset Y q_n
      rw [htriv_n] at hsub
      exact hsub rfl
    have hinapp : IsInappropriateGap Y p_n q_n :=
      isInappropriateGap_of_isLeftOriented hYc hY_left hY_clopen hpq_n hgap_n htriv_n
    have hK_ex : ∀ i : Fin n, (steps i).active = true → q_n < (steps i).q →
        ∃ k : ℕ, 0 < k ∧ q_n < (steps i).aSeq k := fun i hi hqi ↦
      (hgood i).aSeq_lt_q_conv hi q_n hqi
    let S_idx : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ (steps i).active = true ∧ q_n < (steps i).q
    let bdOf : Fin n → ℝ := fun i ↦
      if h : (steps i).active = true ∧ q_n < (steps i).q then
        (steps i).aSeq (Nat.find (hK_ex i h.1 h.2)) - q_n
      else 1
    let bdSet : Finset ℝ := insert 1 (S_idx.image bdOf)
    have hbd_ne : bdSet.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let bound : ℝ := bdSet.min' hbd_ne
    have hbound_pos : 0 < bound := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · exact zero_lt_one
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hr_img
        obtain ⟨hi_act, hqi⟩ := (Finset.mem_filter.mp hiS).2
        have hspec := Nat.find_spec (hK_ex i hi_act hqi)
        dsimp only [bdOf]
        rw [dite_eq_left ⟨hi_act, hqi⟩]
        exact sub_pos.mpr hspec.2
    have hbound_le : ∀ i : Fin n, (hi : (steps i).active = true) → (hqi : q_n < (steps i).q) →
        bound ≤ (steps i).aSeq (Nat.find (hK_ex i hi hqi)) - q_n := fun i hi hqi ↦ by
      have hiS : i ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hqi⟩
      have hmem : bdOf i ∈ bdSet := Finset.mem_insert_of_mem (Finset.mem_image_of_mem bdOf hiS)
      have hle := Finset.min'_le bdSet (bdOf i) hmem
      dsimp only [bdOf] at hle
      rwa [dite_eq_left ⟨hi, hqi⟩] at hle
    have hε_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    obtain ⟨f_n, V_n, η_n, hη_pos, hη_lt, hη_bound, hUnion_n, hcorr_n⟩ :=
      exists_isRightGapCorrection hYc hpq_n (mem_gapsOf_iff.mp hgap_n).subset_compl hq_n_Y
        hinapp.2.2 hε_pos hbound_pos
    let aSeq_n : ℕ → ℝ := fun k ↦ f_n (sInf (V_n k))
    have hiSeq_ex : ∀ k : ℕ, 0 < k → ∃ I ∈ intervalsOf Y,
        I ⊆ V_n k ∧ sInf I = sInf (V_n k) ∧ f_n '' I ∈ intervalsOf (f_n '' Y) ∧
        sInf (f_n '' I) = f_n (sInf (V_n k)) ∧ f_n (sInf (V_n k)) ∈ f_n '' I ∧
        f_n '' I ⊆ Ioo p_n q_n := fun k hk ↦ hcorr_n.left_image_block.2.2.1 hk
    let iSeq_n : ℕ → Set ℝ := fun k ↦
      if hk : 0 < k then f_n '' (hiSeq_ex k hk).choose else ∅
    let s : IterStep :=
      { active := true
        gBefore := g
        f := f_n
        V := V_n
        η := η_n
        p := p_n
        q := q_n
        aSeq := aSeq_n
        iSeq := iSeq_n }
    let g' := f_n ∘ g
    have hY'_eq : g' '' X₁ = f_n '' Y := by simp [Y, g', image_image]
    have hq_n_notin : q_n ∉ ⋃ l > 0, V_n l := by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro l _ hql
      exact ((hUnion_n ▸ subset_iUnion V_n l) hql).2.1.ne rfl
    have hfq_n : f_n q_n = q_n :=
      (isRightGapCorrection_iff.mp hcorr_n).2.2.2.2.2.2.2.2.2.2 q_n ⟨hq_n_Y, hq_n_notin⟩
    have hq_n_triv' : connectedComponentIn (g' '' X₁) q_n = {q_n} := by
      rw [hY'_eq]
      have himg := image_connectedComponentIn_of_homeomorph hcorr_n.homeomorph
        hcorr_n.homeomorph_apply hq_n_Y
      rw [show connectedComponentIn Y q_n = {q_n} from htriv_n, image_singleton, hfq_n] at himg
      exact himg.symm
    have hbar_new : ∀ i : Fin n, (steps i).active = true → ∀ c : ℝ,
        (c = (steps i).q ∨ ∃ k > 0, c = (steps i).aSeq k) →
        c ≠ q_n ∧ c ∉ ⋃ l > 0, V_n l := by
      intro i hi c hc
      have hsi := (hgood i).2.2 hi
      obtain ⟨pᵢ, qᵢ, hpqᵢ, hGᵢ, _, hqᵢ_g, _⟩ := hsi.2.1
      have hne_q : (steps i).q ≠ q_n := by
        have hq₀_ne : q₀ ≠ qᵢ := by
          intro heq
          have hGeq : (G_enum i.1).1 = Ioo p₀ q₀ := by
            by_contra hne_G
            have hlt_max : max p₀ pᵢ < q₀ := max_lt hpq₀ (heq ▸ hpqᵢ)
            have hy₁ : (max p₀ pᵢ + q₀) / 2 ∈ (G_enum i.1).1 :=
              hGᵢ ▸ ⟨by linarith [le_max_right p₀ pᵢ], by linarith [heq]⟩
            have hy₀ : (max p₀ pᵢ + q₀) / 2 ∈ Ioo p₀ q₀ :=
              ⟨by linarith [le_max_left p₀ pᵢ], by linarith⟩
            exact (gapsOf_pairwiseDisjoint X₁ (G_enum i.1).2 hgap₀ hne_G).notMem_of_mem_left hy₁ hy₀
          exact hG_fresh i.1 i.2 (Subtype.ext (hGeq.trans hG₀_eq.symm))
        have hq₀X : q₀ ∈ X₁ := by
          simpa [csSup_Ioo hpq₀] using
            (IsGapOf.bddAbove_endpoints hX₁c hX₁ne hgap₀ bddAbove_Ioo).1
        have hqᵢX : qᵢ ∈ X₁ := by
          have hGᵢ_mem : Ioo pᵢ qᵢ ∈ gapsOf X₁ := hGᵢ ▸ (G_enum i.1).2
          simpa [csSup_Ioo hpqᵢ] using
            (IsGapOf.bddAbove_endpoints hX₁c hX₁ne hGᵢ_mem bddAbove_Ioo).1
        have hinj : InjOn g X₁ := fun x₁ hx₁ x₂ hx₂ hf ↦
          congrArg Subtype.val (e_Y.injective (Subtype.ext ((he_Y ⟨x₁, hx₁⟩).trans
            (hf.trans (he_Y ⟨x₂, hx₂⟩).symm))))
        rw [hqᵢ_g]
        exact fun heq ↦ hq₀_ne (hinj hq₀X hqᵢX heq.symm)
      rcases hc with rfl | ⟨k, hk0, rfl⟩
      · refine ⟨hne_q, fun hcU ↦ ?_⟩
        simp only [mem_iUnion, exists_prop] at hcU
        obtain ⟨l, _, hcl⟩ := hcU
        have hc_oo := ((hUnion_n ▸ subset_iUnion V_n l) hcl).2
        have hqi : q_n < (steps i).q := hc_oo.1
        let K := Nat.find (hK_ex i hi hqi)
        have haK_lt := (hsi.2.2.2.2.2.2.2.2.2.1 K (Nat.find_spec (hK_ex i hi hqi)).1).2.2.2.1
        linarith [hc_oo.2, hη_bound, hbound_le i hi hqi]
      · have hmem_seq := hsi.2.2.2.2.2.2.2.2.2.1 k hk0
        have hc_int := hmem_seq.2.1
        have hc_mem := hmem_seq.1
        have hne_a : (steps i).aSeq k ≠ q_n := by
          intro heq
          obtain ⟨⟨x, _, hIeq⟩, hnt⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hc_int)
          rw [heq, hIeq] at hc_mem
          have h1 : connectedComponentIn (g '' X₁) q_n = connectedComponentIn (g '' X₁) x :=
            (connectedComponentIn_eq hc_mem).symm
          change connectedComponentIn (g '' X₁) (g q₀) = _ at h1
          rw [htriv_n, ← hIeq] at h1
          exact hnt.ne_singleton h1.symm
        refine ⟨hne_a, fun hcU ↦ ?_⟩
        simp only [mem_iUnion, exists_prop] at hcU
        obtain ⟨l, _, hcl⟩ := hcU
        have hc_oo := ((hUnion_n ▸ subset_iUnion V_n l) hcl).2
        have hqi : q_n < (steps i).q := hc_oo.1.trans hmem_seq.2.2.2.1
        let K := Nat.find (hK_ex i hi hqi)
        have hK_le : K ≤ k := Nat.find_le ⟨hk0, hc_oo.1⟩
        have haK_le : (steps i).aSeq K ≤ (steps i).aSeq k :=
          (eq_or_lt_of_le hK_le).elim (fun h ↦ h ▸ le_rfl) fun hlt1 ↦
            (hsi.2.2.2.2.2.2.2.2.2.2.1 (Nat.find_spec (hK_ex i hi hqi)).1 hlt1).le
        linarith [hc_oo.2, hη_bound, hbound_le i hi hqi]
    have hsInf_X₁_mem : sInf X₁ ∈ Y := hsInf_Y_eq ▸ hYc.sInf_mem hYne
    have hsInf_ne : sInf X₁ ≠ q_n := by
      intro heq
      obtain ⟨⟨x, _, hIeq⟩, hnt⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hI_min_Y)
      have hmem : q_n ∈ connectedComponentIn (g '' X₁) x := hIeq.symm ▸ (heq ▸ hsInf_min)
      have h1 : connectedComponentIn (g '' X₁) (g q₀) = connectedComponentIn (g '' X₁) x :=
        (connectedComponentIn_eq hmem).symm
      rw [htriv_n, ← hIeq] at h1
      exact hnt.ne_singleton h1.symm
    have hsInf_notin : sInf X₁ ∉ ⋃ l > 0, V_n l := by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro l _ hsl
      have h1 := ((hUnion_n ▸ subset_iUnion V_n l) hsl).2.1
      have h2 : sInf Y ≤ q_n := csInf_le hYc.bddBelow hq_n_Y
      linarith [hsInf_Y_eq]
    have hImin_pres := hcorr_n.preserve_interval_mem hI_min_Y hsInf_min hsInf_notin
    have hnonCross_sInf := hcorr_n.nonCrossing hsInf_X₁_mem hsInf_ne hsInf_notin
    let e_Y' : ↥X₁ ≃ₜ ↥(g' '' X₁) :=
      e_Y.trans (hcorr_n.homeomorph.trans (Homeomorph.setCongr hY'_eq.symm))
    have he_Y' : ∀ x : ↥X₁, (e_Y' x : ℝ) = g' x.1 := fun x ↦
      (hcorr_n.homeomorph_apply (e_Y x)).trans (congrArg f_n (he_Y x))
    refine ⟨g', s, rfl, rfl, ?_, fun x hxX₁ ↦ ?_⟩
    · refine ⟨?_, ?_, ⟨e_Y', he_Y'⟩, ?_, hsInf_min, ?_, ?_, fun h ↦ by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hY'_eq]; exact hcorr_n.isLeftOriented hY_left
      · rw [hY'_eq]; exact exists_clopen_unique_free_transport hcorr_n.homeomorph hY_clopen
      · rw [hY'_eq]; exact hImin_pres.2.2.2
      · rw [hY'_eq]
        refine le_antisymm (csInf_le (hYc.image_of_continuousOn hcorr_n.continuousOn).bddBelow
            ⟨sInf X₁, hsInf_X₁_mem, hnonCross_sInf.1⟩) (le_csInf ?_ ?_)
        · exact ⟨f_n q_n, mem_image_of_mem f_n hq_n_Y⟩
        · rintro _ ⟨y, hyY, rfl⟩
          exact (hnonCross_sInf.2.2.1 y hyY).mp (hsInf_Y_eq ▸ csInf_le hYc.bddBelow hyY)
      · intro x hxI
        simp only [g', comp_apply]
        rw [hg_Imin x hxI, hImin_pres.2.1 x hxI]
      · intro hpos
        by_cases hn0' : n = 0
        · subst hn0'
          simpa [Fin.snoc, s] using hn0 rfl
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0'
          rw [show (⟨0, hpos⟩ : Fin (n + 1)) = (⟨0, hn_pos⟩ : Fin n).castSucc from rfl,
            Fin.snoc_castSucc]
          exact hfirst hn_pos
      · intro i hi
        have hi_lt : i.1 < n := Nat.lt_of_succ_lt_succ hi
        have h_rhs : @Fin.snoc n (fun _ ↦ IterStep) steps s i = steps ⟨i.1, hi_lt⟩ := by
          conv_lhs => rw [show i = (⟨i.1, hi_lt⟩ : Fin n).castSucc from rfl]
          simp only [Fin.snoc_castSucc]
        rw [h_rhs]
        by_cases hi1 : i.1 + 1 < n
        · rw [show (⟨i.1 + 1, hi⟩ : Fin (n + 1)) = (⟨i.1 + 1, hi1⟩ : Fin n).castSucc from rfl,
            Fin.snoc_castSucc]
          exact hstep ⟨i.1, hi_lt⟩ hi1
        · have hn_eq : i.1 = n - 1 := by omega
          have hn_pos : 0 < n := Nat.zero_lt_of_lt hi_lt
          rw [show (⟨i.1 + 1, hi⟩ : Fin (n + 1)) = Fin.last n from by ext; simp; omega,
            Fin.snoc_last]
          change g = (steps ⟨i.1, hi_lt⟩).f ∘ (steps ⟨i.1, hi_lt⟩).gBefore
          rw [hlast hn_pos]
          congr 1 <;> simp [hn_eq]
      · intro _
        rw [show (⟨n + 1 - 1, _⟩ : Fin (n + 1)) = Fin.last n from by ext; simp, Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]
          refine ⟨iff_of_true rfl hact_prop, fun h ↦ absurd h Bool.false_ne_true.symm, fun _ ↦ ?_⟩
          refine ⟨⟨e_Y, he_Y⟩, ⟨p₀, q₀, hpq₀, hG₀_eq, htriv₀, hfq_n.symm, rfl⟩, hpq_n, hcorr_n,
            hη_pos, hη_lt, hUnion_n, ?_, hq_n_triv', ?_, ?_, ?_⟩
          · rw [hY'_eq]; change q_n ∈ f_n '' Y; exact hfq_n ▸ mem_image_of_mem f_n hq_n_Y
          · intro k hk0
            have hspec := (hiSeq_ex k hk0).choose_spec
            have hi_eq : iSeq_n k = f_n '' (hiSeq_ex k hk0).choose := by simp [iSeq_n, hk0]
            have ha_lt := (hcorr_n.left_image_block.1 hk0).2.1.trans_lt
              (hcorr_n.left_image_block.1 hk0).2.2.1
            dsimp only [s, aSeq_n]
            refine ⟨?_, ?_, ?_, ha_lt, rfl, ?_⟩
            · rw [hi_eq]; exact hspec.2.2.2.2.2.1
            · rw [hi_eq, hY'_eq]; exact hspec.2.2.2.1
            · rw [hi_eq]; exact hspec.2.2.2.2.1
            · rw [hi_eq]; exact hspec.2.2.2.2.2.2
          · intro j k hj0 hjk
            exact (hcorr_n.left_image_block.1 hj0).2.1.trans_lt
              (hcorr_n.left_image_block.2.1 hj0 hjk)
          · exact hcorr_n.left_image_block.2.2.2
        · rw [Fin.snoc_castSucc]
          obtain ⟨h1, h2, h3⟩ := hgood j
          refine ⟨h1, h2, fun hj ↦ ?_⟩
          obtain ⟨hbef, ⟨pⱼ, qⱼ, hpqⱼ, hGⱼ, htrivⱼ, hqg, hqb⟩, hpq_j, hcorrⱼ, hηj0, hηj_lt,
            hUj, hqjY, hqj_triv, hseq, hinc, hconv⟩ := h3 hj
          obtain ⟨hqj_ne, hqj_notin⟩ := hbar_new j hj (steps j).q (Or.inl rfl)
          have hfqj : f_n (steps j).q = (steps j).q :=
            (hcorr_n.nonCrossing hqjY hqj_ne hqj_notin).1
          have hqjY' : (steps j).q ∈ g' '' X₁ := hY'_eq ▸ hfqj ▸ mem_image_of_mem f_n hqjY
          have hqj_triv' : connectedComponentIn (g' '' X₁) (steps j).q = {(steps j).q} := by
            rw [hY'_eq]
            have himg := image_connectedComponentIn_of_homeomorph hcorr_n.homeomorph
              hcorr_n.homeomorph_apply hqjY
            rw [show connectedComponentIn Y (steps j).q = {(steps j).q} from hqj_triv,
              image_singleton, hfqj] at himg
            exact himg.symm
          have hg'qj : g' qⱼ = (steps j).q := by
            change f_n (g qⱼ) = (steps j).q
            rw [← hqg, hfqj]
          refine ⟨hbef, ⟨pⱼ, qⱼ, hpqⱼ, hGⱼ, htrivⱼ, hg'qj.symm, hqb⟩, hpq_j, hcorrⱼ,
            hηj0, hηj_lt, hUj, hqjY', hqj_triv', fun k hk0 ↦ ?_, hinc, hconv⟩
          obtain ⟨ha_mem, hi_int, hinf_eq, ha_lt, ha_f, hi_sub⟩ := hseq k hk0
          obtain ⟨_, ha_notin⟩ := hbar_new j hj ((steps j).aSeq k) (Or.inr ⟨k, hk0, rfl⟩)
          have hi_pres := hcorr_n.preserve_interval_mem hi_int ha_mem ha_notin
          exact ⟨ha_mem, hY'_eq ▸ hi_pres.2.2.2, hinf_eq, ha_lt, ha_f, hi_sub⟩
      · intro i j
        refine Fin.lastCases ?_ (fun j₀ hij hi hj c hc ↦ ?_) j
        · intro hij hi hj c hc
          rw [Fin.snoc_last]
          rcases Fin.exists_castSucc_eq.mpr (Fin.lt_last_iff_ne_last.mp hij) with ⟨i₀, rfl⟩
          rw [Fin.snoc_castSucc] at hi hc
          exact hbar_new i₀ hi c hc
        · have hi_lt : i.1 < j₀.1 := hij
          have hi_eq : i = (⟨i.1, hi_lt.trans j₀.2⟩ : Fin n).castSucc := rfl
          rw [hi_eq, Fin.snoc_castSucc] at hi hc
          rw [Fin.snoc_castSucc] at hj
          rw [Fin.snoc_castSucc]
          exact hbar ⟨i.1, hi_lt.trans j₀.2⟩ j₀ hi_lt hi hj c hc
    · have hb := hcorr_n.bounds (g x) (mem_image_of_mem g hxX₁)
      have heq_p : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
      exact ⟨hb.1, heq_p ▸ hb.2⟩
  · let s : IterStep :=
      { active := false, gBefore := g, f := id, V := fun _ ↦ ∅, η := 1, p := 0, q := 0,
        aSeq := fun _ ↦ 0, iSeq := fun _ ↦ ∅ }
    refine ⟨g, s, rfl, rfl, ?_, fun x _ ↦ ⟨sub_nonneg.mpr le_rfl, by rw [sub_self]; positivity⟩⟩
    refine ⟨hY_left, hY_clopen, ⟨e_Y, he_Y⟩, hI_min_Y, hsInf_min_Y, hsInf_Y_eq, hg_Imin,
      fun h ↦ by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpos
      by_cases hn0' : n = 0
      · subst hn0'
        simpa [Fin.snoc, s] using hn0 rfl
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0'
        rw [show (⟨0, hpos⟩ : Fin (n + 1)) = (⟨0, hn_pos⟩ : Fin n).castSucc from rfl,
          Fin.snoc_castSucc]
        exact hfirst hn_pos
    · intro i hi
      have hi_lt : i.1 < n := Nat.lt_of_succ_lt_succ hi
      have h_rhs : @Fin.snoc n (fun _ ↦ IterStep) steps s i = steps ⟨i.1, hi_lt⟩ := by
        conv_lhs => rw [show i = (⟨i.1, hi_lt⟩ : Fin n).castSucc from rfl]
        simp only [Fin.snoc_castSucc]
      rw [h_rhs]
      by_cases hi1 : i.1 + 1 < n
      · rw [show (⟨i.1 + 1, hi⟩ : Fin (n + 1)) = (⟨i.1 + 1, hi1⟩ : Fin n).castSucc from rfl,
          Fin.snoc_castSucc]
        exact hstep ⟨i.1, hi_lt⟩ hi1
      · have hn_eq : i.1 = n - 1 := by omega
        have hn_pos : 0 < n := Nat.zero_lt_of_lt hi_lt
        rw [show (⟨i.1 + 1, hi⟩ : Fin (n + 1)) = Fin.last n from by ext; simp; omega,
          Fin.snoc_last]
        change g = (steps ⟨i.1, hi_lt⟩).f ∘ (steps ⟨i.1, hi_lt⟩).gBefore
        rw [hlast hn_pos]
        congr 1 <;> simp [hn_eq]
    · intro _
      rw [show (⟨n + 1 - 1, _⟩ : Fin (n + 1)) = Fin.last n from by ext; simp, Fin.snoc_last]
      rfl
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact ⟨⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h hact_prop⟩, fun _ ↦ rfl,
          fun h ↦ absurd h Bool.false_ne_true⟩
      · rw [Fin.snoc_castSucc]; exact hgood j
    · intro i j
      refine Fin.lastCases ?_ (fun j₀ hij hi hj c hc ↦ ?_) j
      · intro _ _ hj _ _
        rw [Fin.snoc_last] at hj
        exact False.elim (Bool.false_ne_true hj)
      · have hi_lt : i.1 < j₀.1 := hij
        have hi_eq : i = (⟨i.1, hi_lt.trans j₀.2⟩ : Fin n).castSucc := rfl
        rw [hi_eq, Fin.snoc_castSucc] at hi hc
        rw [Fin.snoc_castSucc] at hj
        rw [Fin.snoc_castSucc]
        exact hbar ⟨i.1, hi_lt.trans j₀.2⟩ j₀ hi_lt hi hj c hc

/-- Given a nonempty compact left-oriented set `X₁ ⊆ ℝ` satisfying the clopen unique-free-endpoint
condition, an initial interval `I_min ∈ intervalsOf X₁` containing `sInf X₁`, and an enumeration
`G_enum` of `gapsOf X₁`, there exists an inductive sequence `g n : ℝ → ℝ` of right-half gap
corrections satisfying uniform Cauchy bounds, disjointness from previous barrier points, and
tracking of all right-trivial gaps. -/
theorem exists_gapCorrection_sequence {X₁ I_min : Set ℝ}
    (G_enum : ℕ → ↥(gapsOf X₁)) (hX₁ne : X₁.Nonempty) (hX₁c : IsCompact X₁)
    (hX₁left : IsLeftOriented X₁)
    (hX₁clopen : ∀ W : Set ↥X₁, W.Nonempty → IsClopen W →
      ∃ x : ↥X₁, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥X₁, IsFreeEndpoint (connectedComponent x) e)
    (hI_min_int : I_min ∈ intervalsOf X₁) (hsInf_min : sInf X₁ ∈ I_min) :
    ∃ (g : ℕ → ℝ → ℝ) (act : ℕ → Bool) (f : ℕ → ℝ → ℝ) (V : ℕ → ℕ → Set ℝ)
      (p q : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (iSeq : ℕ → ℕ → Set ℝ),
      g 0 = id ∧
      (∀ n : ℕ, g (n + 1) = f n ∘ g n) ∧
      (∀ n : ℕ, ∃ e : ↥X₁ ≃ₜ ↥(g n '' X₁), ∀ x : ↥X₁, (e x : ℝ) = g n x.1) ∧
      (∀ n : ℕ, sInf (g n '' X₁) = sInf X₁) ∧
      (∀ n : ℕ, ∀ x ∈ I_min, g n x = x) ∧
      (∀ n : ℕ, ∀ x ∈ X₁,
        0 ≤ g n x - g (n + 1) x ∧ g n x - g (n + 1) x < (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ i : ℕ, act i = true ↔
        (∀ j : ℕ, j < i → G_enum j ≠ G_enum i) ∧
          ∃ p₀ q₀ : ℝ, p₀ < q₀ ∧ (G_enum i).1 = Ioo p₀ q₀ ∧
            connectedComponentIn X₁ q₀ = {q₀}) ∧
      (∀ i : ℕ, act i = false → f i = id) ∧
      (∀ i : ℕ, act i = true →
        (∃ p₀ q₀ : ℝ, p₀ < q₀ ∧ (G_enum i).1 = Ioo p₀ q₀ ∧
          connectedComponentIn X₁ q₀ = {q₀} ∧ q i = g (i + 1) q₀ ∧ q i = g i q₀) ∧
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
        (∀ r < q i, ∃ k : ℕ, 0 < k ∧ r < aSeq i k)) ∧
      (∀ {i j : ℕ}, i < j → act i = true → act j = true →
        ∀ c : ℝ, (c = q i ∨ ∃ k > 0, c = aSeq i k) →
          c ≠ q j ∧ c ∉ ⋃ l > 0, V j l) := by
  classical
  have hbase_inv : IterInv X₁ I_min G_enum 0 id Fin.elim0 := by
    refine ⟨by simpa using hX₁left, ?_, ⟨Homeomorph.setCongr (image_id X₁).symm, fun _ ↦ rfl⟩,
      by simpa using hI_min_int, hsInf_min, by simp, fun _ _ ↦ rfl, fun _ ↦ rfl,
      fun h ↦ by omega, fun i ↦ Fin.elim0 i, fun h ↦ by omega,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    let e_id : ↥X₁ ≃ₜ ↥(id '' X₁) := Homeomorph.setCongr (image_id X₁).symm
    exact exists_clopen_unique_free_transport e_id hX₁clopen
  let iter : ∀ n : ℕ, {st : (ℝ → ℝ) × (Fin n → IterStep) //
      IterInv X₁ I_min G_enum n st.1 st.2} :=
    Nat.rec ⟨(id, Fin.elim0), hbase_inv⟩ fun n ih ↦
      let ex := step_iterInv hX₁ne hX₁c hsInf_min n ih.1.1 ih.1.2 ih.2
      ⟨(ex.choose, Fin.snoc ih.1.2 ex.choose_spec.choose), ex.choose_spec.choose_spec.2.2.1⟩
  let g : ℕ → ℝ → ℝ := fun n ↦ (iter n).1.1
  let step : ℕ → IterStep := fun n ↦ (iter (n + 1)).1.2 (Fin.last n)
  have hstep_rel : ∀ n : ℕ,
      (step n).gBefore = g n ∧ g (n + 1) = (step n).f ∘ g n ∧
      ∀ x ∈ X₁, 0 ≤ g n x - g (n + 1) x ∧ g n x - g (n + 1) x < (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    let ex := step_iterInv hX₁ne hX₁c hsInf_min n (iter n).1.1 (iter n).1.2 (iter n).2
    have hspec := ex.choose_spec.choose_spec
    have h1 : (iter (n + 1)).1.1 = ex.choose := rfl
    have h2 : (iter (n + 1)).1.2 = Fin.snoc (iter n).1.2 ex.choose_spec.choose := rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa [step, h2] using hspec.1
    · simpa [g, step, h1, h2] using hspec.2.1
    · simpa [g, h1] using hspec.2.2.2
  have hiter_step : ∀ {m i : ℕ} (hi : i < m), (iter m).1.2 ⟨i, hi⟩ = step i := by
    intro m i hi
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
      · have hsnoc : (iter (m + 1)).1.2 ⟨i, hi⟩ = (iter m).1.2 ⟨i, him⟩ := by
          let ex := step_iterInv hX₁ne hX₁c hsInf_min m (iter m).1.1 (iter m).1.2 (iter m).2
          have h2 : (iter (m + 1)).1.2 = Fin.snoc (iter m).1.2 ex.choose_spec.choose := rfl
          have heq : (⟨i, hi⟩ : Fin (m + 1)) = (⟨i, him⟩ : Fin m).castSucc := rfl
          rw [h2, heq, Fin.snoc_castSucc]
        exact hsnoc.trans (ih him)
      · rfl
  refine ⟨g, fun n ↦ (step n).active, fun n ↦ (step n).f, fun n ↦ (step n).V,
    fun n ↦ (step n).p, fun n ↦ (step n).q, fun n ↦ (step n).aSeq, fun n ↦ (step n).iSeq,
    (iter 0).2.zero_eq rfl, fun n ↦ (hstep_rel n).2.1, fun n ↦ (iter n).2.homeo_ex,
    fun n ↦ (iter n).2.sInf_eq, fun n ↦ (iter n).2.fix_min, fun n ↦ (hstep_rel n).2.2,
    fun i ↦ ((iter (i + 1)).2.good_step (Fin.last i)).1,
    fun i ↦ ((iter (i + 1)).2.good_step (Fin.last i)).2.1,
    fun i hi ↦ ?_, fun {i j} hij hi hj c hc ↦ ?_⟩
  · obtain ⟨_, hq_ex, hpq, hcorr, hη0, hη_lt, hU, hq_mem, hq_triv, hseq, hinc, hconv⟩ :=
      ((iter (i + 1)).2.good_step (Fin.last i)).2.2 hi
    rw [(hstep_rel i).1] at hcorr hU hq_ex
    exact ⟨hq_ex, hpq, hcorr, ⟨(step i).η, hη0, hη_lt, hU⟩, hq_mem, hq_triv, hseq, hinc, hconv⟩
  · have hbar := (iter (j + 1)).2.bar_step ⟨i, hij.trans (Nat.lt_succ_self j)⟩ (Fin.last j) hij
    rw [hiter_step (hij.trans (Nat.lt_succ_self j))] at hbar
    exact hbar hi hj c hc

end GapCorrectionSequence

end Papers.arxiv_2312_13047

end

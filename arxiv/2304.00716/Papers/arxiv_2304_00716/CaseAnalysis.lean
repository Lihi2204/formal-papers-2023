module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.LocalStructure
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_00716.CaseHelpers
import Papers.arxiv_2304_00716.ExtremalBounds
import Papers.arxiv_2304_00716.ExtremalPoly
import Papers.arxiv_2304_00716.ForbiddenDefs
import Papers.arxiv_2304_00716.ForbiddenL3

/-!
# Section 4, Case 2 Elimination (Distance-2 Vertex Impossible)

This module formalizes Case 2 of Section 4 in `arXiv:2304.00716v2`: given a spectral extremal
triangle-free non-bipartite graph $G$ of even size $m \ge 258$ and its connected non-isolated core
$H = \mathrm{nonIsolatedInduce}\; G$ with an induced $5$-cycle $S = \mathrm{im}(f)$, no vertex of
$H$ can lie at distance $2$ from $S$. Any such vertex $w_2$ forces $H \simeq_g G_2$, contradicting
$\rho(G_2) < \rho(L_m) \le \rho(G)$.

## Source correspondence

* Section 4, Case 2 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 1320–1372):
  `case2_impossible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

/-- A spectral extremal triangle-free non-bipartite graph `G` of even size `m ≥ 258` has no vertex
at distance `2` from an induced `5`-cycle `f` in `nonIsolatedInduce G`. -/
theorem case2_impossible {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G)
    (f : SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G)
    (w₂ : nonIsolatedSet G) (hw₂_f : ∀ i : Fin 5, f i ≠ w₂)
    (hw₂S : ∀ i : Fin 5, ¬ (nonIsolatedInduce G).Adj w₂ (f i)) : False := by
  classical
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  have hH_conn : H.Connected :=
    nonIsolatedInduce_connected_of_isSpectralExtremal hm_even (by omega) hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hcf, _, hm_eq⟩
  obtain ⟨_, hH2, hH3⟩ := lem_H123 hm_even hm hH_ext
  obtain ⟨hT1, hT2, hT3, hT4⟩ := lem_T1234 hm_even hm hH_ext
  obtain ⟨hJ1, _, _, _⟩ := lem_J1234 hm_even hm hH_ext
  obtain ⟨hL1, hL2, _, hL4⟩ := lem_L1234 hm_even hm hH_ext
  obtain ⟨_, hdist2, hatmost1⟩ := claim_4_2_dist_le_two_and_at_most_one_dist_two hm_even hm hG f
  obtain h1 | ⟨w₁, hw₁_f, hw₁_ex, hw₂w₁⟩ := hdist2 w₂ hw₂_f
  · obtain ⟨i, hi⟩ := h1; exact hw₂S i hi
  obtain ⟨k₀, hk₀⟩ := c5_dist_two_neighbor_deg2 hcf hJ1 f hw₂_f hw₁_f hw₂S hw₂w₁ hw₁_ex
  obtain ⟨f₀, hf₀⟩ := c5_shift_emb f k₀
  have hw₂_f₀ : ∀ i : Fin 5, f₀ i ≠ w₂ := fun i ↦ by rw [hf₀]; exact hw₂_f _
  have hw₁_f₀ : ∀ i : Fin 5, f₀ i ≠ w₁ := fun i ↦ by rw [hf₀]; exact hw₁_f _
  have hw₂S₀ : ∀ i : Fin 5, ¬ H.Adj w₂ (f₀ i) := fun i ↦ by rw [hf₀]; exact hw₂S _
  have hw₁S₀ : ∀ i : Fin 5, H.Adj w₁ (f₀ i) ↔ i = 0 ∨ i = 2 := fun i ↦ by rw [hf₀]; exact hk₀ i
  have hw₂_nb : ∀ z, H.Adj w₂ z ↔ z = w₁ := fun z ↦ ⟨fun hz ↦ by
    by_contra hzw₁
    have hz_f : ∀ i : Fin 5, f i ≠ z := fun i h ↦ hw₂S i (h ▸ hz)
    by_cases hzS : ∃ i : Fin 5, H.Adj z (f₀ i)
    · exact c5_dist_two_unique_neighbor hcf hH2 hH3 hJ1 hL1 f₀ hw₂_f₀ hw₁_f₀ hw₂S₀ hw₁S₀
        hw₂w₁ hz hzw₁ hzS
    · push Not at hzS
      have hzS' : ∀ i : Fin 5, ¬ H.Adj z (f i) := fun i h ↦ by
        have := hzS (i - k₀); rw [hf₀, sub_add_cancel] at this; exact this h
      exact hz.ne (hatmost1 w₂ z hw₂_f hw₂S hz_f hzS'),
    fun h ↦ h ▸ hw₂w₁⟩
  have hno_other_d0 : ∀ z, (∀ i : Fin 5, f₀ i ≠ z) → z ≠ w₂ → ∃ i : Fin 5, H.Adj z (f₀ i) :=
    fun z hzf hzw₂ ↦ by
      by_contra! h0
      have hzf' : ∀ i : Fin 5, f i ≠ z :=
        fun i h ↦ hzf (i - k₀) (by rw [hf₀, sub_add_cancel]; exact h)
      have hzS' : ∀ i : Fin 5, ¬ H.Adj z (f i) :=
        fun i h ↦ h0 (i - k₀) (by rw [hf₀, sub_add_cancel]; exact h)
      exact hzw₂ (hatmost1 w₂ z hw₂_f hw₂S hzf' hzS').symm
  have hno_V1 : ∀ z, (∀ i : Fin 5, f₀ i ≠ z) → ∀ c : Fin 5,
      (∀ i : Fin 5, H.Adj z (f₀ i) ↔ i = c) → False := fun z hzf c hzS ↦ by
    have hzw₁ : z ≠ w₁ := fun h ↦ by
      subst h
      have h0 := (hw₁S₀ 0).mpr (.inl rfl); have h2 := (hw₁S₀ 2).mpr (.inr rfl)
      have e0 := (hzS 0).mp h0; have e2 := (hzS 2).mp h2
      exact absurd (e0.trans e2.symm) (by decide)
    have hzw₂ : z ≠ w₂ := fun h ↦ by subst h; exact hw₂S₀ c ((hzS c).mpr rfl)
    have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by
      fin_cases c
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact absurd (not_T34_of_two_one hT3 hT4 f₀ hw₁_f₀ hzf hzw₁.symm hw₁S₀ hzS) False.elim
      · obtain ⟨f', hf'⟩ := c5_rev_emb f₀ 2
        exact absurd (not_T34_of_two_one hT3 hT4 f' (fun i ↦ by rw [hf']; exact hw₁_f₀ _)
          (fun i ↦ by rw [hf']; exact hzf _) hzw₁.symm
          (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)
          (fun i ↦ by rw [hf', hzS]; fin_cases i <;> decide)) False.elim
    have hnzw₁ : ¬ H.Adj z w₁ := fun hadj ↦ by
      rcases hc012 with rfl | rfl | rfl
      · exact not_tri hcf ((hzS 0).mpr rfl) ((hw₁S₀ 0).mpr (.inl rfl)).symm hadj
      · obtain ⟨g, hg⟩ := c5_rot_emb f₀ (fun i h ↦ hw₁_f₀ i h.symm) hw₁S₀
        obtain ⟨f', hf'⟩ := c5_rev_emb g 1
        have hfv : ∀ i : Fin 5, f' i = ![f₀ 0, w₁, f₀ 2, f₀ 3, f₀ 4] i := fun i ↦ by
          fin_cases i <;> simp [hf', hg]
        refine not_L2_of_mixed_pendants hL2 hcf f'
          (fun i h ↦ by rw [hfv] at h; fin_cases i <;> dsimp at h <;> first
            | exact hw₁_f₀ 1 h.symm | exact absurd (f₀.injective h) (by decide))
          (fun i h ↦ by rw [hfv] at h; fin_cases i <;> dsimp at h <;> first
            | exact hzw₁ h.symm | exact hzf _ h)
          (fun i h ↦ by rw [hfv] at h; fin_cases i <;> dsimp at h <;> first
            | exact hw₂w₁.ne' h | exact hw₂_f₀ _ h)
          (hzf 1) (hw₂_f₀ 1) hzw₂
          (fun i ↦ by rw [hfv]; fin_cases i <;> dsimp <;> first
            | exact iff_of_true (f₀.map_rel_iff.mpr (by decide)) (by decide)
            | exact iff_of_false (fun h ↦ absurd ((hw₁S₀ 1).mp h.symm) (by decide)) (by decide)
            | exact iff_of_false (fun h ↦ absurd (f₀.map_rel_iff.mp h) (by decide)) (by decide))
          (fun i ↦ by rw [hfv]; fin_cases i <;> dsimp <;> first
            | exact iff_of_true hadj rfl
            | exact iff_of_false (fun h ↦ absurd ((hzS _).mp h) (by decide)) (by decide))
          (fun i ↦ by rw [hfv]; fin_cases i <;> dsimp <;> first
            | exact iff_of_true hw₂w₁ rfl
            | exact iff_of_false (hw₂S₀ _) (by decide))
          ((hzS 1).mpr rfl).symm (fun h ↦ hw₂S₀ 1 h.symm)
      · exact not_tri hcf ((hzS 2).mpr rfl) ((hw₁S₀ 2).mpr (.inr rfl)).symm hadj
    have hz_nb : ∀ y, H.Adj z y ↔ y = f₀ c := fun y ↦ ⟨fun hzy ↦ by
      by_cases hyS : ∃ i : Fin 5, f₀ i = y
      · obtain ⟨i, rfl⟩ := hyS; exact congrArg f₀ ((hzS i).mp hzy)
      · push Not at hyS; exfalso
        have hyw₂ : y ≠ w₂ := fun h ↦ hzw₁ ((hw₂_nb z).mp (h ▸ hzy.symm))
        have hyw₁ : y ≠ w₁ := fun h ↦ hnzw₁ (h ▸ hzy)
        rcases c5_nbr_class hcf f₀ (v := y) with hy0 | ⟨ky, hky⟩ | ⟨ky, hky⟩
        · obtain ⟨i, hi⟩ := hno_other_d0 y hyS hyw₂; exact hy0 i hi
        · have hky' : ∀ i : Fin 5, H.Adj y (f₀ i) ↔ i = ky := fun i ↦ by
            have := hky (i - ky); simpa [sub_eq_zero] using this
          have hcy : c ≠ ky := fun h ↦
            not_tri hcf ((hzS c).mpr rfl) ((hky' c).mpr h).symm hzy
          have hky012 : ky = 0 ∨ ky = 1 ∨ ky = 2 := by
            fin_cases ky
            · exact .inl rfl
            · exact .inr (.inl rfl)
            · exact .inr (.inr rfl)
            · exact absurd
                (not_T34_of_two_one hT3 hT4 f₀ hw₁_f₀ hyS hyw₁.symm hw₁S₀ hky') False.elim
            · obtain ⟨f', hf'⟩ := c5_rev_emb f₀ 2
              exact absurd (not_T34_of_two_one hT3 hT4 f' (fun i ↦ by rw [hf']; exact hw₁_f₀ _)
                (fun i ↦ by rw [hf']; exact hyS _) hyw₁.symm
                (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)
                (fun i ↦ by rw [hf', hky']; fin_cases i <;> decide)) False.elim
          rcases hc012 with rfl | rfl | rfl <;> rcases hky012 with rfl | rfl | rfl
          · exact hcy rfl
          · exact not_T1_of_adj_pendants hT1 f₀ hzf hyS hzy.ne hzS hky' hzy
          · exact not_T2_of_adj_pendants hT2 f₀ hzf hyS hzy.ne hzS hky' hzy
          · exact not_T1_of_adj_pendants hT1 f₀ hyS hzf hzy.ne' hky' hzS hzy.symm
          · exact hcy rfl
          · obtain ⟨f', hf'⟩ := c5_shift_emb f₀ 1
            exact not_T1_of_adj_pendants hT1 f' (fun i ↦ by rw [hf']; exact hzf _)
              (fun i ↦ by rw [hf']; exact hyS _) hzy.ne
              (fun i ↦ by rw [hf', hzS]; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hky']; fin_cases i <;> decide) hzy
          · exact not_T2_of_adj_pendants hT2 f₀ hyS hzf hzy.ne' hky' hzS hzy.symm
          · obtain ⟨f', hf'⟩ := c5_shift_emb f₀ 1
            exact not_T1_of_adj_pendants hT1 f' (fun i ↦ by rw [hf']; exact hyS _)
              (fun i ↦ by rw [hf']; exact hzf _) hzy.ne'
              (fun i ↦ by rw [hf', hky']; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hzS]; fin_cases i <;> decide) hzy.symm
          · exact hcy rfl
        · have hky' : ∀ i : Fin 5, H.Adj y (f₀ i) ↔ i - ky = 0 ∨ i - ky = 2 := fun i ↦ by
            simpa using hky (i - ky)
          fin_cases ky
          · have hyS02 : ∀ i : Fin 5, H.Adj y (f₀ i) ↔ i = 0 ∨ i = 2 := fun i ↦ by
              rw [hky']; fin_cases i <;> decide
            rcases hc012 with rfl | rfl | rfl
            · exact not_tri hcf ((hzS 0).mpr rfl) ((hyS02 0).mpr (.inl rfl)).symm hzy
            · exact not_L1_of_partial_adj hL1 hcf f₀ hyS hw₁_f₀ hzf hyw₁ hzy.ne' hzw₁.symm
                hyS02 hw₁S₀ hzS hzy.symm (fun h ↦ hnzw₁ h.symm)
            · exact not_tri hcf ((hzS 2).mpr rfl) ((hyS02 2).mpr (.inr rfl)).symm hzy
          · obtain ⟨f', hf'⟩ := c5_rev_emb f₀ 3
            exact not_S13_dist2 hcf hH2 hL4 f' (fun i ↦ by rw [hf']; exact hyS _)
              (fun i ↦ by rw [hf']; exact hw₁_f₀ _) (fun i ↦ by rw [hf']; exact hw₂_f₀ _)
              (fun i ↦ by rw [hf']; exact hw₂S₀ _) hyw₁ hw₂w₁
              (fun i ↦ by rw [hf', hky']; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)
          · exact not_H3_of_two hH3 hcf f₀ hw₁_f₀ hyS hyw₁.symm hw₁S₀
              (fun i ↦ by rw [hky']; fin_cases i <;> decide)
          · obtain ⟨f', hf'⟩ := c5_rev_emb f₀ 2
            exact not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hw₁_f₀ _)
              (fun i ↦ by rw [hf']; exact hyS _) hyw₁.symm
              (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hky']; fin_cases i <;> decide)
          · obtain ⟨f', hf'⟩ := c5_shift_emb f₀ 4
            exact not_S13_dist2 hcf hH2 hL4 f' (fun i ↦ by rw [hf']; exact hyS _)
              (fun i ↦ by rw [hf']; exact hw₁_f₀ _) (fun i ↦ by rw [hf']; exact hw₂_f₀ _)
              (fun i ↦ by rw [hf']; exact hw₂S₀ _) hyw₁ hw₂w₁
              (fun i ↦ by rw [hf', hky']; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide),
      fun h ↦ h ▸ (hzS c).mpr rfl⟩
    exact not_two_pendant_hosts hH_conn hH_ext f₀ (hw₁_f₀ c).symm hw₂_f₀ hzf hw₂_nb hz_nb
      (hw₂_f₀ c).symm hzw₁
  let u : Fin 4 → nonIsolatedSet G := ![f₀ 0, f₀ 2, f₀ 3, f₀ 4]
  have hu : Function.Injective u := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [u] at hab <;> first
      | rfl | exact absurd (f₀.injective hab) (by decide)
  let B : Finset (nonIsolatedSet G) := Finset.univ.filter fun x ↦
    (∀ a : Fin 4, u a ≠ x) ∧ x ≠ w₂
  let P : Finset (nonIsolatedSet G) := {w₂}
  have hw₁B : w₁ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ by
    fin_cases a <;> exact hw₁_f₀ _, hw₂w₁.ne'⟩
  have hB_S : ∀ x ∈ B, ∀ a : Fin 4, H.Adj x (u a) ↔ a = 0 ∨ a = 1 := fun x hx a ↦ by
    have hx' := (Finset.mem_filter.mp hx).2
    by_cases hx1 : x = f₀ 1
    · subst hx1; fin_cases a <;> dsimp [u] <;> rw [f₀.map_rel_iff] <;> decide
    · have hxf : ∀ i : Fin 5, f₀ i ≠ x := fun i h ↦ by
        fin_cases i
        · exact hx'.1 0 h
        · exact hx1 h.symm
        · exact hx'.1 1 h
        · exact hx'.1 2 h
        · exact hx'.1 3 h
      have hx02 : ∀ i : Fin 5, H.Adj x (f₀ i) ↔ i = 0 ∨ i = 2 := by
        rcases c5_nbr_class hcf f₀ (v := x) with h0 | ⟨kx, hkx⟩ | ⟨kx, hkx⟩
        · obtain ⟨i, hi⟩ := hno_other_d0 x hxf hx'.2; exact absurd hi (h0 i)
        · exact absurd (hno_V1 x hxf kx fun i ↦ by
            have := hkx (i - kx); simpa [sub_eq_zero] using this) False.elim
        · have hkx' : ∀ i : Fin 5, H.Adj x (f₀ i) ↔ i - kx = 0 ∨ i - kx = 2 := fun i ↦ by
            simpa using hkx (i - kx)
          fin_cases kx
          · exact fun i ↦ by rw [hkx']; fin_cases i <;> decide
          · obtain ⟨f', hf'⟩ := c5_rev_emb f₀ 3
            exact absurd (not_S13_dist2 hcf hH2 hL4 f' (fun i ↦ by rw [hf']; exact hxf _)
              (fun i ↦ by rw [hf']; exact hw₁_f₀ _) (fun i ↦ by rw [hf']; exact hw₂_f₀ _)
              (fun i ↦ by rw [hf']; exact hw₂S₀ _) (fun h ↦ by
                subst h; exact absurd ((hw₁S₀ 1).mp ((hkx' 1).mpr (.inl (by decide)))) (by decide))
              hw₂w₁ (fun i ↦ by rw [hf', hkx']; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)) False.elim
          · exact absurd (not_H3_of_two hH3 hcf f₀ hw₁_f₀ hxf (fun h ↦ by
              subst h; exact absurd ((hw₁S₀ 4).mp ((hkx' 4).mpr (.inr (by decide)))) (by decide))
              hw₁S₀ (fun i ↦ by rw [hkx']; fin_cases i <;> decide)) False.elim
          · obtain ⟨f', hf'⟩ := c5_rev_emb f₀ 2
            exact absurd (not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hw₁_f₀ _)
              (fun i ↦ by rw [hf']; exact hxf _) (fun h ↦ by
                subst h; exact absurd ((hw₁S₀ 3).mp ((hkx' 3).mpr (.inl (by decide)))) (by decide))
              (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hkx']; fin_cases i <;> decide)) False.elim
          · obtain ⟨f', hf'⟩ := c5_shift_emb f₀ 4
            exact absurd (not_S13_dist2 hcf hH2 hL4 f' (fun i ↦ by rw [hf']; exact hxf _)
              (fun i ↦ by rw [hf']; exact hw₁_f₀ _) (fun i ↦ by rw [hf']; exact hw₂_f₀ _)
              (fun i ↦ by rw [hf']; exact hw₂S₀ _) (fun h ↦ by
                subst h; exact absurd ((hw₁S₀ 4).mp ((hkx' 4).mpr (.inl (by decide)))) (by decide))
              hw₂w₁ (fun i ↦ by rw [hf', hkx']; fin_cases i <;> decide)
              (fun i ↦ by rw [hf', hw₁S₀]; fin_cases i <;> decide)) False.elim
      fin_cases a <;> dsimp [u] <;> rw [hx02] <;> decide
  have hBB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := fun x hx y hy hadj ↦
    not_tri hcf ((hB_S x hx 0).mpr (.inl rfl)) ((hB_S y hy 0).mpr (.inl rfl)).symm hadj
  have hdis_uB : ∀ a, u a ∉ B := fun a h ↦ (Finset.mem_filter.mp h).2.1 a rfl
  have hdis_uP : ∀ a, u a ∉ P := fun a h ↦ by
    rw [Finset.mem_singleton] at h; fin_cases a <;> exact hw₂_f₀ _ h
  have hdis_BP : Disjoint B P := Finset.disjoint_singleton_right.mpr fun h ↦
    (Finset.mem_filter.mp h).2.2 rfl
  have hcov : ∀ w, (∃ a : Fin 4, u a = w) ∨ w ∈ B ∨ w ∈ P := fun w ↦ by
    by_cases hwU : ∃ a : Fin 4, u a = w
    · exact .inl hwU
    · push Not at hwU
      by_cases hww₂ : w = w₂
      · exact .inr (.inr (Finset.mem_singleton.mpr hww₂))
      · exact .inr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, hww₂⟩))
  have hdeg_w₂ : H.degree w₂ = 1 := by
    rw [← H.card_neighborFinset_eq_degree]
    have : H.neighborFinset w₂ = {w₁} := by ext z; simp [H.mem_neighborFinset, hw₂_nb]
    rw [this, Finset.card_singleton]
  have hdeg_u : ∀ a : Fin 4, H.degree (u a) = if a = 0 ∨ a = 1 then B.card + 1 else 2 := by
    have h0 : H.degree (u 0) = B.card + 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hne : u 3 ∉ B := hdis_uB 3
      have hset : H.neighborFinset (u 0) = insert (u 3) B := by
        ext z; rw [H.mem_neighborFinset, Finset.mem_insert]; constructor
        · intro hz; rcases hcov z with ⟨b, rfl⟩ | hzB | hzP
          · fin_cases b <;> dsimp [u] at hz ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hz) (by decide) | exact .inl rfl
          · exact .inr hzB
          · rw [Finset.mem_singleton] at hzP; subst hzP; exact absurd hz.symm (hw₂S₀ 0)
        · rintro (rfl | hzB)
          · exact f₀.map_rel_iff.mpr (by decide)
          · exact ((hB_S z hzB 0).mpr (.inl rfl)).symm
      rw [hset, Finset.card_insert_of_notMem hne]
    have h1 : H.degree (u 1) = B.card + 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hne : u 2 ∉ B := hdis_uB 2
      have hset : H.neighborFinset (u 1) = insert (u 2) B := by
        ext z; rw [H.mem_neighborFinset, Finset.mem_insert]; constructor
        · intro hz; rcases hcov z with ⟨b, rfl⟩ | hzB | hzP
          · fin_cases b <;> dsimp [u] at hz ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hz) (by decide) | exact .inl rfl
          · exact .inr hzB
          · rw [Finset.mem_singleton] at hzP; subst hzP; exact absurd hz.symm (hw₂S₀ 2)
        · rintro (rfl | hzB)
          · exact f₀.map_rel_iff.mpr (by decide)
          · exact ((hB_S z hzB 1).mpr (.inr rfl)).symm
      rw [hset, Finset.card_insert_of_notMem hne]
    have h2 : H.degree (u 2) = 2 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (u 2) = {u 1, u 3} := by
        ext z; rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hz; rcases hcov z with ⟨b, rfl⟩ | hzB | hzP
          · fin_cases b <;> dsimp [u] at hz ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hz) (by decide) | exact .inl rfl | exact .inr rfl
          · exact absurd ((hB_S z hzB 2).mp hz.symm) (by decide)
          · rw [Finset.mem_singleton] at hzP; subst hzP; exact absurd hz.symm (hw₂S₀ 3)
        · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
      rw [hset, Finset.card_pair (hu.ne (by decide))]
    have h3 : H.degree (u 3) = 2 := by
      rw [← H.card_neighborFinset_eq_degree]
      have hset : H.neighborFinset (u 3) = {u 0, u 2} := by
        ext z; rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hz; rcases hcov z with ⟨b, rfl⟩ | hzB | hzP
          · fin_cases b <;> dsimp [u] at hz ⊢ <;> first
              | exact absurd (f₀.map_rel_iff.mp hz) (by decide) | exact .inl rfl | exact .inr rfl
          · exact absurd ((hB_S z hzB 3).mp hz.symm) (by decide)
          · rw [Finset.mem_singleton] at hzP; subst hzP; exact absurd hz.symm (hw₂S₀ 4)
        · rintro (rfl | rfl) <;> exact f₀.map_rel_iff.mpr (by decide)
      rw [hset, Finset.card_pair (hu.ne (by decide))]
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hdeg_B : ∀ x ∈ B, H.degree x = if x = w₁ then 3 else 2 := fun x hx ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    split_ifs with hxw₁
    · rw [hxw₁]
      have hset : H.neighborFinset w₁ = {u 0, u 1, w₂} := by
        ext z; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; rcases hcov z with ⟨b, rfl⟩ | hzB | hzP
          · rcases (hB_S w₁ hw₁B b).mp hz with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]
          · exact absurd hz (hBB w₁ hw₁B z hzB)
          · rw [Finset.mem_singleton] at hzP; exact .inr (.inr hzP)
        · rintro (rfl | rfl | rfl)
          · exact (hB_S w₁ hw₁B 0).mpr (.inl rfl)
          · exact (hB_S w₁ hw₁B 1).mpr (.inr rfl)
          · exact hw₂w₁.symm
      rw [hset, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu.ne (by decide), hw₂_f₀ 0⟩),
        Finset.card_pair (show u 1 ≠ w₂ from hw₂_f₀ 2)]
    · have hset : H.neighborFinset x = {u 0, u 1} := by
        ext z; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; rcases hcov z with ⟨b, rfl⟩ | hzB | hzP
          · rcases (hB_S x hx b).mp hz with rfl | rfl; exacts [.inl rfl, .inr rfl]
          · exact absurd hz (hBB x hx z hzB)
          · rw [Finset.mem_singleton] at hzP; subst hzP; exact absurd ((hw₂_nb x).mp hz.symm) hxw₁
        · rintro (rfl | rfl)
          · exact (hB_S x hx 0).mpr (.inl rfl)
          · exact (hB_S x hx 1).mpr (.inr rfl)
      rw [hset, Finset.card_pair (hu.ne (by decide))]
  have hB_sum : ∑ x ∈ B, H.degree x = 2 * B.card + ∑ p ∈ P, H.degree p := by
    rw [Finset.sum_congr rfl hdeg_B, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      Finset.filter_eq' B w₁, ite_eq_left_iff.mpr (fun h ↦ absurd hw₁B h), Finset.card_singleton,
      Finset.filter_ne', Finset.card_erase_of_mem hw₁B, Finset.sum_singleton, hdeg_w₂]
    have hBp : 1 ≤ B.card := Finset.card_pos.mpr ⟨w₁, hw₁B⟩
    simp only [smul_eq_mul]; omega
  have hm_card := card_edgeFinset_of_blowup_pendant u hu hdis_uB hdis_uP hdis_BP hcov hdeg_u hB_sum
  rw [hm_eq, Finset.sum_singleton, hdeg_w₂] at hm_card
  have hB_card : B.card = (m - 4) / 2 := by omega
  obtain ⟨eB, heB0⟩ := equivFinZeroOfMem hB_card hw₁B
  let eP : P ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨w₂, Finset.mem_singleton_self _⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hz).symm
      right_inv := fun ⟨⟩ ↦ rfl }
  have hiso : H ≃g graphG2 m := isoBlowupC5 u hu eB eP hdis_uB hdis_uP hdis_BP hcov
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [u] <;>
        rw [f₀.map_rel_iff, graphG2_adj] <;> dsimp only <;> decide)
    (fun a b ↦ by rw [H.adj_comm, hB_S b.1 b.2 a]; simp)
    (fun a p ↦ by
      have hp : p.1 = w₂ := Finset.mem_singleton.mp p.2
      rw [hp, H.adj_comm]; fin_cases a <;> simp [u, hw₂S₀])
    (fun b₁ b₂ ↦ by simp [hBB b₁.1 b₁.2 b₂.1 b₂.2])
    (fun b p ↦ by
      have hp : p.1 = w₂ := Finset.mem_singleton.mp p.2
      rw [hp, H.adj_comm, hw₂_nb, graphG2_adj]; dsimp only
      constructor
      · intro hb; have hbe : b = ⟨w₁, hw₁B⟩ := Subtype.ext hb; rw [hbe, heB0]
      · intro h0
        have heq : eB b = eB ⟨w₁, hw₁B⟩ := Fin.ext (by rw [heB0]; exact h0)
        exact congrArg Subtype.val (eB.injective heq))
    (fun p₁ p₂ ↦ by
      have h1 : p₁.1 = w₂ := Finset.mem_singleton.mp p₁.2
      have h2 : p₂.1 = w₂ := Finset.mem_singleton.mp p₂.2
      rw [h1, h2]; simp)
  have hlt := adjSpectralRadius_graphG2_lt_graphLm hm_even (by omega)
  rw [← hiso.adjSpectralRadius_eq] at hlt
  exact hlt.not_ge (hH_ext.adjSpectralRadius_le (graphLm m)
    (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))

end Papers.arxiv_2304_00716

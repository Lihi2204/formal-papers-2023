module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01223.PolygonOuterRegions

/-!
# Upper Outer Saturation for the Polygon Construction

Proves that every generic point in $\mathbf{O}_{UL} \cup \mathbf{O}_{UR}$ (`gonOuterUpper`) is
good (`main.tex:1105`).
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section OuterUpper

private noncomputable def outerRightCupSeq {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    (m : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  have hn := cfg.hn
  if hm : m.1 < n - 3 then rep ⟨m.1, by omega⟩
  else if m.1 = n - 3 then dL
  else if m.1 = n - 2 then pn
  else q

private lemma outerRightCupSeq_at_sub3 {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = n - 3) :
    outerRightCupSeq cfg dL pn q rep m = dL := by
  have hn := cfg.hn; unfold outerRightCupSeq; split_ifs <;> first | rfl | omega

private lemma outerRightCupSeq_at_sub2 {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = n - 2) :
    outerRightCupSeq cfg dL pn q rep m = pn := by
  have hn := cfg.hn; unfold outerRightCupSeq; split_ifs <;> first | rfl | omega

private lemma outerRightCupSeq_at_last {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = n - 1) :
    outerRightCupSeq cfg dL pn q rep m = q := by
  have hn := cfg.hn; unfold outerRightCupSeq; split_ifs <;> first | rfl | omega

private lemma isCupSeq_strictAboveLine_of_lt_snd {k : ℕ} {d : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hd : IsCupSeq d) {u v r : Fin k} (huv : u < v) (hvr : v < r) :
    StrictAboveLine (d u) (d v) (d r) := by
  have huv0 : d u 0 < d v 0 := hd.1 huv
  have hvr0 : d v 0 < d r 0 := hd.1 hvr
  have hslp : planarSlope (d u) (d v) < planarSlope (d v) (d r) :=
    hd.planarSlope_lt_of_le huv hvr huv.le hvr.le (fun h ↦ huv.ne (congrArg Prod.fst h))
  rw [strictAboveLine_iff_areaForm_pos huv0, areaForm_pos_iff_planarSlope_lt huv0 hvr0]
  exact hslp

private lemma isCupSeq_planarSlope_le_last {k : ℕ} (hk : 2 ≤ k)
    {d : Fin k → EuclideanSpace ℝ (Fin 2)} (hd : IsCupSeq d) {u : Fin k} (hu : u.1 < k - 1) :
    planarSlope (d u) (d ⟨k - 1, by omega⟩) ≤
      planarSlope (d ⟨k - 2, by omega⟩) (d ⟨k - 1, by omega⟩) := by
  by_cases hum : u.1 = k - 2
  · have heq : u = ⟨k - 2, by omega⟩ := Fin.ext hum; rw [heq]
  · have hu2 : u < ⟨k - 2, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    have h12 : d u 0 < d ⟨k - 2, by omega⟩ 0 := hd.1 hu2
    have h23 : d ⟨k - 2, by omega⟩ 0 < d ⟨k - 1, by omega⟩ 0 :=
      hd.1 (Fin.mk_lt_mk.mpr (by omega))
    have hslp : planarSlope (d u) (d ⟨k - 2, by omega⟩) <
        planarSlope (d ⟨k - 2, by omega⟩) (d ⟨k - 1, by omega⟩) :=
      hd.planarSlope_lt_of_le hu2 (Fin.mk_lt_mk.mpr (by omega))
        hu2.le (Fin.le_of_lt (Fin.mk_lt_mk.mpr (by omega)))
        (fun h ↦ hu2.ne (congrArg Prod.fst h))
    have hid : (d ⟨k - 1, by omega⟩ 0 - d u 0) *
        (planarSlope (d u) (d ⟨k - 1, by omega⟩) -
          planarSlope (d ⟨k - 2, by omega⟩) (d ⟨k - 1, by omega⟩)) =
        (d ⟨k - 2, by omega⟩ 0 - d u 0) *
          (planarSlope (d u) (d ⟨k - 2, by omega⟩) -
            planarSlope (d ⟨k - 2, by omega⟩) (d ⟨k - 1, by omega⟩)) := by
      have hu3 : d u 0 < d ⟨k - 1, by omega⟩ 0 := h12.trans h23
      rw [planarSlope_def, planarSlope_def, planarSlope_def]
      field_simp [(sub_pos.mpr hu3).ne', (sub_pos.mpr h12).ne', (sub_pos.mpr h23).ne']; ring
    have hneg : (d ⟨k - 1, by omega⟩ 0 - d u 0) *
        (planarSlope (d u) (d ⟨k - 1, by omega⟩) -
          planarSlope (d ⟨k - 2, by omega⟩) (d ⟨k - 1, by omega⟩)) < 0 := by
      rw [hid]; exact mul_neg_of_pos_of_neg (sub_pos.mpr h12) (sub_neg.mpr hslp)
    exact (sub_neg.mp (neg_of_mul_neg_right hneg (sub_pos.mpr (h12.trans h23)).le)).le

private lemma mem_convexHull_triple_of_pos_areaForms {a b c q : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 < stdPlaneOrientation.areaForm (b - a) (c - a))
    (h1 : 0 < stdPlaneOrientation.areaForm (c - b) (q - b))
    (h2 : 0 < stdPlaneOrientation.areaForm (a - c) (q - c))
    (h3 : 0 < stdPlaneOrientation.areaForm (b - a) (q - a)) :
    q ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
  interior_subset ((mem_interior_convexHull_triple_iff_areaForm
    ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hD.ne')).mpr
      (Or.inl ⟨hD, h1, h2, h3⟩))

private lemma gonUpperY_right_planarSlope_lt {n : ℕ} (cfg : GonConfig n)
    {q : EuclideanSpace ℝ (Fin 2)} (hq_up : gonUpperY cfg (q 0) < q 1)
    (hdRq : cfg.cup_open_up.choose ⟨n - 3, by have := cfg.hn; omega⟩ 0 < q 0) :
    let hn := cfg.hn
    let d := cfg.cup_open_up.choose
    planarSlope (d ⟨n - 4, by omega⟩) (d ⟨n - 3, by omega⟩) <
      planarSlope (d ⟨n - 3, by omega⟩) q := by
  have hn := cfg.hn
  let d := cfg.cup_open_up.choose
  have hd := cfg.cup_open_up.choose_spec
  let dₘ := d ⟨n - 4, by omega⟩
  let dR := d ⟨n - 3, by omega⟩
  have hdₘ_lt_dR : dₘ 0 < dR 0 := hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
  have hdR_line : gonUpperY cfg (q 0) = dR 1 + planarSlope dₘ dR * (q 0 - dR 0) := by
    rw [gonUpperY_def]; dsimp only
    split_ifs with hx1 hx2
    · exact absurd hx1 (not_le.mpr
        ((hd.2.1.1.monotone (Fin.mk_le_mk.mpr (by omega : 1 ≤ n - 3))).trans_lt hdRq))
    · exact absurd hx2 (not_le.mpr (hdₘ_lt_dR.trans hdRq))
    · change dₘ 1 + planarSlope dₘ dR * (q 0 - dₘ 0) = dR 1 + planarSlope dₘ dR * (q 0 - dR 0)
      rw [planarSlope_def]; field_simp [(sub_pos.mpr hdₘ_lt_dR).ne']; ring
  have hlt : dR 1 + planarSlope dₘ dR * (q 0 - dR 0) < q 1 := hdR_line ▸ hq_up
  dsimp only
  change planarSlope dₘ dR < planarSlope dR q
  rw [planarSlope_def dR q, lt_div_iff₀ (sub_pos.mpr hdRq)]; linarith only [hlt]

private lemma mem_blocks_last_of_cup {n : ℕ} (cfg : GonConfig n) (k : Fin (n - 2)) :
    cfg.cup_open_up.choose k ∈ cfg.blocks ⟨n - 3, by have := cfg.hn; omega⟩ := by
  have h := Set.mem_range_self (f := cfg.cup_open_up.choose) k
  rwa [cfg.cup_open_up.choose_spec.1, Finset.mem_coe] at h

private lemma gonCenter_mem_right_block {n : ℕ} (cfg : GonConfig n) :
    gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩ ∈
      cfg.blocks ⟨n - 2, by have := cfg.hn; omega⟩ := by
  rw [cfg.singleton_right ⟨n - 2, by have := cfg.hn; omega⟩ rfl]
  exact Finset.mem_singleton_self _

private lemma exists_good_outer_upper_right {n : ℕ} (cfg : GonConfig n)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion)
    (hq_up : gonUpperY cfg (q 0) < q 1)
    (hq_gt_pn : gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩ 0 < q 0)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn
  let i₁ : Fin (n - 1) := ⟨n - 3, by omega⟩
  let i₂ : Fin (n - 1) := ⟨n - 2, by omega⟩
  let pn := gonCenter (n := n) i₂
  let d := cfg.cup_open_up.choose
  have hd_spec := cfg.cup_open_up.choose_spec
  let dL := d ⟨0, by omega⟩
  let dₘ := d ⟨n - 4, by omega⟩
  let dR := d ⟨n - 3, by omega⟩
  have hpn_mem : pn ∈ cfg.blocks i₂ := gonCenter_mem_right_block cfg
  have hd_mem : ∀ k : Fin (n - 2), d k ∈ cfg.blocks i₁ := mem_blocks_last_of_cup cfg
  have hdL_mem := hd_mem ⟨0, by omega⟩
  have hdR_mem := hd_mem ⟨n - 3, by omega⟩
  have hpn_ball : dist pn (gonCenter i₂) < cfg.eps :=
    lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt
  have hdL_ball : dist dL (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ dL hdL_mem) cfg.hdelta_lt
  have hdR_ball : dist dR (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ dR hdR_mem) cfg.hdelta_lt
  have hdLpn : dL 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hdL_ball hpn_ball
  have hdRpn : dR 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hdR_ball hpn_ball
  have hdLR : dL 0 < dR 0 := hd_spec.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
  have hD_pos : 0 < stdPlaneOrientation.areaForm (dR - dL) (pn - dL) := by
    have hslp_dLR : |planarSlope dL dR| < cfg.eps :=
      cfg.slope_bound i₁ dL hdL_mem dR hdR_mem (ne_of_apply_ne (· 0) hdLR.ne)
    have hslp_dRpn := abs_lt.mp (planarSlope_ball_near cfg i₁ i₂ (Fin.mk_lt_mk.mpr (by omega))
      hdR_ball hpn_ball)
    have hlt_s : planarSlope dL dR < planarSlope dR pn := by
      have heps_q := eps_lt_quarter cfg
      have ha1 := (abs_lt.mp hslp_dLR).2
      have ha2 := hslp_dRpn.1
      have hid : (3 : ℝ) ≤ ((i₁.1 : ℝ) + 1) + ((i₂.1 : ℝ) + 1) := by
        have h1 : (3 : ℕ) ≤ i₁.1 + 1 + (i₂.1 + 1) := by dsimp [i₁, i₂]; omega
        exact_mod_cast h1
      linarith only [ha1, ha2, heps_q, hid]
    have hmul : 0 < (dR 0 - dL 0) * (pn 0 - dR 0) * (planarSlope dR pn - planarSlope dL dR) :=
      mul_pos (mul_pos (sub_pos.mpr hdLR) (sub_pos.mpr hdRpn)) (sub_pos.mpr hlt_s)
    rwa [← areaForm_eq_mul_planarSlope_sub hdLR.ne hdRpn.ne] at hmul
  let D : ℝ := stdPlaneOrientation.areaForm (pn - dL) (pn - dR)
  have hD_eq : D = stdPlaneOrientation.areaForm (dR - dL) (pn - dL) := by
    dsimp [D]; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hD_gt : 0 < D := hD_eq ▸ hD_pos
  let t₂ : ℝ := stdPlaneOrientation.areaForm (pn - dL) (q - pn) / D
  have hq_ne_pn : q ≠ pn := fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₂, h ▸ hpn_mem⟩)
  have harea_nz : stdPlaneOrientation.areaForm (pn - dL) (q - dL) ≠ 0 :=
    (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hdL_mem))
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hpn_mem))
      (Set.mem_insert q _) (fun h ↦ hdLpn.ne (congrArg (· 0) h))
      (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h.symm ▸ hdL_mem⟩)) hq_ne_pn.symm
  have harea_swap : stdPlaneOrientation.areaForm (pn - dL) (q - dL) =
      stdPlaneOrientation.areaForm (pn - dL) (q - pn) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have ht₂_eq : stdPlaneOrientation.areaForm (pn - dL) (q - pn) = t₂ * D := by
    dsimp [t₂]; rw [div_mul_cancel₀ _ hD_gt.ne']
  have ht₂_nz : t₂ ≠ 0 := fun h0 ↦ harea_nz (by rw [harea_swap, ht₂_eq, h0, zero_mul])
  rcases lt_or_gt_of_ne ht₂_nz with ht₂_neg | ht₂_pos
  · have harea_neg : stdPlaneOrientation.areaForm (pn - dL) (q - dL) < 0 := by
      rw [harea_swap, ht₂_eq]; exact mul_neg_of_neg_of_pos ht₂_neg hD_gt
    have hslp_pnq_dLpn : planarSlope pn q < planarSlope dL pn :=
      (areaForm_neg_iff_planarSlope_lt hdLpn hq_gt_pn).mp harea_neg
    have hdRq : dR 0 < q 0 := hdRpn.trans hq_gt_pn
    have hslp_dₘR_dRq : planarSlope dₘ dR < planarSlope dR q :=
      gonUpperY_right_planarSlope_lt cfg hq_up hdRq
    have hcup : IsCupSeq (Fin.snoc d q) := isCupSeq_snoc (by omega) hd_spec.2.1 hdRq (fun _ ↦ by
      change planarSlope dₘ dR < planarSlope dR q; exact hslp_dₘR_dRq)
    let p : Fin (n - 3 + 2) → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ (Fin.snoc d q : Fin (n - 2 + 1) → EuclideanSpace ℝ (Fin 2))
        ⟨m.1, by have := m.2; omega⟩
    have hp_cup : IsCupSeq p :=
      ⟨fun a b hab ↦ hcup.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)),
        fun j hj ↦ hcup.2 j (by omega)⟩
    let cap3 : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![dL, pn, q]
    have hcap3 : IsCapSeq cap3 := by
      refine ⟨fun a b hab ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact hdLpn | exact hdLpn.trans hq_gt_pn |
            exact hq_gt_pn
      · have hj0 : j = 0 := by omega
        subst hj0; exact hslp_pnq_dLpn
    have hp0 : p 0 = cap3 0 := by
      have h0 : (0 : Fin (n - 2 + 1)) = (⟨0, by omega⟩ : Fin (n - 2)).castSucc := rfl
      dsimp [p]; rw [h0, Fin.snoc_castSucc]; rfl
    have hplast : p (Fin.last (n - 3 + 1)) = cap3 (Fin.last 2) := by
      have hl : (⟨n - 3 + 1, by omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) :=
        Fin.ext (by simp; omega)
      dsimp [p]; rw [hl, Fin.snoc_last]; rfl
    have hconv := isInPlanarConvexPosition_cupCap_union (k := n - 3) (l := 1) (by omega)
      hp_cup hcap3 hp0 hplast
    let G : Finset (EuclideanSpace ℝ (Fin 2)) := insert q (insert pn (Finset.univ.image d))
    have hG_coe : (G : Set (EuclideanSpace ℝ (Fin 2))) =
        Set.range p ∪ Set.range cap3 := by
      ext x
      simp only [G, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_union, Set.mem_range]
      constructor
      · rintro (rfl | rfl | ⟨k, rfl⟩)
        · right; exact ⟨2, rfl⟩
        · right; exact ⟨1, rfl⟩
        · left; refine ⟨⟨k.1, by omega⟩, ?_⟩
          have hc : (⟨k.1, by omega⟩ : Fin (n - 2 + 1)) = k.castSucc := rfl
          dsimp [p]; rw [hc, Fin.snoc_castSucc]
      · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
        · have hm : (⟨m.1, by have := m.2; omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) ∨
              ∃ k : Fin (n - 2),
                (⟨m.1, by have := m.2; omega⟩ : Fin (n - 2 + 1)) = k.castSucc := by
            by_cases hml : m.1 = n - 2
            · left; exact Fin.ext (by simp [hml])
            · right; exact ⟨⟨m.1, by have := m.2; omega⟩, rfl⟩
          rcases hm with hm | ⟨k, hk⟩
          · left; dsimp [p]; rw [hm, Fin.snoc_last]
          · right; right; exact ⟨k, by dsimp [p]; rw [hk, Fin.snoc_castSucc]⟩
        · fin_cases m
          · right; right; exact ⟨⟨0, by omega⟩, rfl⟩
          · right; left; rfl
          · left; rfl
    have hq_G : q ∈ G := Finset.mem_insert_self _ _
    have hG_sub : (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        insert q (cfg.blocksUnion : Set _) := by
      intro x hx
      simp only [G, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hx
      rcases hx with rfl | rfl | ⟨k, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hpn_mem)
      · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hd_mem k))
    have hpn_not_d : pn ∉ Finset.univ.image d := by
      intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
      exact (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega) : i₁ < i₂)
        (lt_trans (cfg.in_ball i₁ (d k) (hd_mem k)) cfg.hdelta_lt) hpn_ball).ne
        (congrArg (· 0) hk)
    have hq_not_pd : q ∉ insert pn (Finset.univ.image d) := by
      intro h
      rcases Finset.mem_insert.mp h with rfl | hdm
      · exact lt_irrefl _ hq_gt_pn
      · rcases Finset.mem_image.mp hdm with ⟨k, _, rfl⟩
        exact hqP (mem_blocksUnion_of_block cfg (hd_mem k))
    have hG_card : G.card = n := by
      rw [Finset.card_insert_of_notMem hq_not_pd, Finset.card_insert_of_notMem hpn_not_d,
        Finset.card_image_of_injective _ (fun a b h ↦ hd_spec.2.1.1.injective (congrArg (· 0) h)),
        Finset.card_fin]
      omega
    exact isGoodPoint_iff.mpr ⟨G, hq_G, hG_sub, hG_card, hG_coe ▸ hconv⟩
  · have harea_pos : 0 < stdPlaneOrientation.areaForm (pn - dL) (q - dL) := by
      rw [harea_swap, ht₂_eq]; exact mul_pos ht₂_pos hD_gt
    have hslp_dLpnq : planarSlope dL pn < planarSlope pn q :=
      (areaForm_pos_iff_planarSlope_lt hdLpn hq_gt_pn).mp harea_pos
    choose rep hrep_mem using block_nonempty cfg
    let seq := outerRightCupSeq cfg dL pn q rep
    have hseq_sub : ∀ m : Fin n, seq m ∈ insert q (cfg.blocksUnion : Set _) := fun m ↦ by
      dsimp only [seq, outerRightCupSeq]; split_ifs
      exacts [Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hrep_mem _)),
        Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hdL_mem),
        Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hpn_mem), Set.mem_insert _ _]
    have hseq_ball : ∀ (m : Fin n) (hm : m.1 ≤ n - 2),
        dist (seq m) (gonCenter (n := n) ⟨m.1, by omega⟩) < cfg.eps := fun m hm ↦ by
      dsimp only [seq, outerRightCupSeq]; split_ifs with h0 h1 h2
      · exact lt_trans (cfg.in_ball _ _ (hrep_mem _)) cfg.hdelta_lt
      · have hidx : (⟨m.1, by omega⟩ : Fin (n - 1)) = i₁ := Fin.ext (by dsimp [i₁]; omega)
        rw [hidx]; exact hdL_ball
      · have hidx : (⟨m.1, by omega⟩ : Fin (n - 1)) = i₂ := Fin.ext (by dsimp [i₂]; omega)
        rw [hidx]; exact hpn_ball
      · omega
    have hseq_mono : StrictMono (fun m ↦ seq m 0) := by
      refine strictMono_fin_of_lt_succ fun m hm ↦ ?_
      by_cases hml : m = n - 2
      · subst hml
        have h0 : seq ⟨n - 2, by omega⟩ = pn := outerRightCupSeq_at_sub2 cfg dL pn q rep rfl
        have h1 : seq ⟨n - 2 + 1, hm⟩ = q :=
          outerRightCupSeq_at_last cfg dL pn q rep (by dsimp; omega)
        rw [h0, h1]; exact hq_gt_pn
      · exact ball_fst_lt cfg (i := ⟨m, by omega⟩) (j := ⟨m + 1, by omega⟩)
          (Fin.mk_lt_mk.mpr (by omega)) (hseq_ball ⟨m, by omega⟩ (by dsimp; omega))
          (hseq_ball ⟨m + 1, hm⟩ (by dsimp; omega))
    have hseq_cup : IsCupSeq seq := by
      refine ⟨hseq_mono, fun j hj ↦ ?_⟩
      by_cases hjl : j + 2 = n - 1
      · have h0 : seq ⟨j, by omega⟩ = dL :=
          outerRightCupSeq_at_sub3 cfg dL pn q rep (by dsimp; omega)
        have h1 : seq ⟨j + 1, by omega⟩ = pn :=
          outerRightCupSeq_at_sub2 cfg dL pn q rep (by dsimp; omega)
        have h2 : seq ⟨j + 2, hj⟩ = q :=
          outerRightCupSeq_at_last cfg dL pn q rep (by dsimp; omega)
        rw [h0, h1, h2]; exact hslp_dLpnq
      · have hs1 := abs_lt.mp (planarSlope_ball_near cfg _ _
          (Fin.mk_lt_mk.mpr (by dsimp; omega :
            (⟨j, by omega⟩ : Fin n).1 < (⟨j + 1, by omega⟩ : Fin n).1))
          (hseq_ball ⟨j, by omega⟩ (by dsimp; omega))
          (hseq_ball ⟨j + 1, by omega⟩ (by dsimp; omega)))
        have hs2 := abs_lt.mp (planarSlope_ball_near cfg _ _
          (Fin.mk_lt_mk.mpr (by dsimp; omega :
            (⟨j + 1, by omega⟩ : Fin n).1 < (⟨j + 2, hj⟩ : Fin n).1))
          (hseq_ball ⟨j + 1, by omega⟩ (by dsimp; omega))
          (hseq_ball ⟨j + 2, hj⟩ (by dsimp; omega)))
        have hgap : (((j : ℝ) + 1) + (((j + 1 : ℕ) : ℝ) + 1)) + 1 ≤
            ((((j + 1 : ℕ) : ℝ) + 1) + (((j + 2 : ℕ) : ℝ) + 1)) := by
          exact_mod_cast (by omega : (j + 1) + ((j + 1) + 1) + 1 ≤ ((j + 1) + 1) + ((j + 2) + 1))
        dsimp at hs1 hs2
        linarith only [hs1.2, hs2.1, hgap]
    have hq_G : q ∈ Finset.univ.image seq :=
      Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _,
        outerRightCupSeq_at_last cfg dL pn q rep rfl⟩
    rw [isGoodPoint_iff]
    refine ⟨Finset.univ.image seq, hq_G, ?_, ?_, hseq_cup.isCup_image.isInPlanarConvexPosition⟩
    · intro x hx
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      rcases hx with ⟨m, rfl⟩; exact hseq_sub m
    · rw [Finset.card_image_of_injective _ hseq_cup.injective, Finset.card_fin]

private lemma outer_upper_mid_above {n : ℕ} (cfg : GonConfig n)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hq_up : gonUpperY cfg (q 0) < q 1)
    (hdL_lt_q : cfg.cup_open_up.choose ⟨0, by have := cfg.hn; omega⟩ 0 < q 0)
    (hq_lt_pn : q 0 < gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩ 0)
    (hnot_bot : ¬ (cfg.cup_open_up.choose ⟨n - 3, by have := cfg.hn; omega⟩ 0 < q 0 ∧
      StrictBelowLine (cfg.cup_open_up.choose ⟨n - 3, by have := cfg.hn; omega⟩)
        (gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩) q))
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    (∀ r : Fin (n - 2), StrictAboveLine (cfg.cup_open_up.choose r)
      (gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩) q) ∧
    (∀ u v : Fin (n - 2), u < v →
      StrictAboveLine (cfg.cup_open_up.choose u) (cfg.cup_open_up.choose v) q) := by
  have hn := cfg.hn
  let i₁ : Fin (n - 1) := ⟨n - 3, by omega⟩
  let i₂ : Fin (n - 1) := ⟨n - 2, by omega⟩
  let pn := gonCenter (n := n) i₂
  let d := cfg.cup_open_up.choose
  have hd := cfg.cup_open_up.choose_spec
  let dₘ := d ⟨n - 4, by omega⟩
  let dR := d ⟨n - 3, by omega⟩
  have hpn_mem : pn ∈ cfg.blocks i₂ := gonCenter_mem_right_block cfg
  have hd_mem : ∀ k : Fin (n - 2), d k ∈ cfg.blocks i₁ := mem_blocks_last_of_cup cfg
  have hpn_ball : dist pn (gonCenter i₂) < cfg.eps :=
    lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt
  have hd_ball : ∀ k : Fin (n - 2), dist (d k) (gonCenter i₁) < cfg.eps :=
    fun k ↦ lt_trans (cfg.in_ball i₁ (d k) (hd_mem k)) cfg.hdelta_lt
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hnot_D1 : q ∉ gonDisk cfg i₁ := fun h ↦ (mem_gonOuter_iff cfg).mp hqO |>.1
    ((mem_gonDisksUnion_iff cfg).mpr ⟨i₁, by dsimp [i₁]; omega, by dsimp [i₁]; omega, h⟩)
  have hnot_T : q ∉ gonTube cfg ⟨n - 3, by omega⟩ := fun h ↦
    (mem_gonOuter_iff cfg).mp hqO |>.2 (by
      rw [gonTubesUnion_def]
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨n - 3, by omega⟩, h⟩)))
  have hnot_conv : q ∉ convexHull ℝ
      ((cfg.blocks i₁ : Set (EuclideanSpace ℝ (Fin 2))) ∪ (cfg.blocks i₂ : Set _)) := by
    intro h
    refine hnot_T ((mem_gonTube_iff cfg ⟨n - 3, by omega⟩).mpr
      ⟨?_, (mem_gonOuter_iff cfg).mp hqO |>.1⟩)
    have hi1 : (⟨(⟨n - 3, by omega⟩ : Fin (n - 2)).1, by dsimp; omega⟩ : Fin (n - 1)) = i₁ := rfl
    have hi2 : (⟨(⟨n - 3, by omega⟩ : Fin (n - 2)).1 + 1, by dsimp; omega⟩ : Fin (n - 1)) =
        i₂ := Fin.ext (by simp [i₂]; omega)
    rw [hi1, hi2]; exact h
  have hdpn : ∀ k : Fin (n - 2), d k 0 < pn 0 :=
    fun k ↦ ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) (hd_ball k) hpn_ball
  by_cases hdRq : dR 0 < q 0
  · have hslp_dₘR_dRq : planarSlope dₘ dR < planarSlope dR q :=
      gonUpperY_right_planarSlope_lt cfg hq_up hdRq
    have habove_dRpn : StrictAboveLine dR pn q := by
      by_contra hna
      rw [strictAboveLine_iff] at hna; push Not at hna
      have hne_eq : q 1 ≠ dR 1 + planarSlope dR pn * (q 0 - dR 0) := fun heq ↦ by
        have harea : stdPlaneOrientation.areaForm (pn - dR) (q - dR) = 0 := by
          have hne : pn 0 - dR 0 ≠ 0 := (sub_pos.mpr (hdpn ⟨n - 3, by omega⟩)).ne'
          simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
          rw [heq, planarSlope_def]; field_simp [hne]; ring
        have hqdR : q ≠ dR := fun h ↦ hdRq.ne' (congrArg (· 0) h)
        have hqpn : q ≠ pn := fun h ↦ hq_lt_pn.ne (congrArg (· 0) h)
        exact hgen.areaForm_ne_zero
          (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hd_mem ⟨n - 3, by omega⟩)))
          (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hpn_mem))
          (Set.mem_insert q _) (ne_of_apply_ne (· 0) (hdpn ⟨n - 3, by omega⟩).ne)
          hqdR.symm hqpn.symm harea
      exact hnot_bot ⟨hdRq, strictBelowLine_iff.mpr ⟨(hdpn ⟨n - 3, by omega⟩).ne,
        lt_of_le_of_ne (hna (hdpn ⟨n - 3, by omega⟩).ne) hne_eq⟩⟩
    have hidx1 : (⟨n - 2 - 2, by omega⟩ : Fin (n - 2)) = ⟨n - 4, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨n - 2 - 1, by omega⟩ : Fin (n - 2)) = ⟨n - 3, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have habove_all_r : ∀ r : Fin (n - 2), StrictAboveLine (d r) pn q := fun r ↦ by
      by_cases hrl : r.1 = n - 3
      · have hr_eq : r = ⟨n - 3, by omega⟩ := Fin.ext hrl; rw [hr_eq]; exact habove_dRpn
      · have hdrR : d r 0 < dR 0 := hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
        by_contra hna
        have hbelow_r : StrictBelowLine (d r) pn q := by
          have hne_eq : q 1 ≠ d r 1 + planarSlope (d r) pn * (q 0 - d r 0) := fun heq ↦ by
            have harea : stdPlaneOrientation.areaForm (pn - d r) (q - d r) = 0 := by
              have hne : pn 0 - d r 0 ≠ 0 := (sub_pos.mpr (hdpn r)).ne'
              simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
              rw [heq, planarSlope_def]; field_simp [hne]; ring
            have hqdr : q ≠ d r := fun h ↦ (hdrR.trans hdRq).ne' (congrArg (· 0) h)
            have hqpn : q ≠ pn := fun h ↦ hq_lt_pn.ne (congrArg (· 0) h)
            exact hgen.areaForm_ne_zero
              (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hd_mem r)))
              (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hpn_mem))
              (Set.mem_insert q _) (ne_of_apply_ne (· 0) (hdpn r).ne)
              hqdr.symm hqpn.symm harea
          rw [strictAboveLine_iff] at hna; push Not at hna
          exact strictBelowLine_iff.mpr ⟨(hdpn r).ne, lt_of_le_of_ne (hna (hdpn r).ne) hne_eq⟩
        have hD_pos : 0 < stdPlaneOrientation.areaForm (dR - d r) (pn - d r) := by
          have hs1 := abs_lt.mp (cfg.slope_bound i₁ (d r) (hd_mem r) dR
            (hd_mem ⟨n - 3, by omega⟩) (ne_of_apply_ne (· 0) hdrR.ne))
          have hs2 := abs_lt.mp (planarSlope_ball_near cfg i₁ i₂ (Fin.mk_lt_mk.mpr (by omega))
            (hd_ball ⟨n - 3, by omega⟩) hpn_ball)
          have heps_q := eps_lt_quarter cfg
          have hid : (3 : ℝ) ≤ ((i₁.1 : ℝ) + 1) + ((i₂.1 : ℝ) + 1) := by
            exact_mod_cast (by dsimp [i₁, i₂]; omega : 3 ≤ i₁.1 + 1 + (i₂.1 + 1))
          have hlt_s : planarSlope (d r) dR < planarSlope dR pn := by
            linarith only [hs1.2, hs2.1, heps_q, hid]
          have hmul : 0 < (dR 0 - d r 0) * (pn 0 - dR 0) *
              (planarSlope dR pn - planarSlope (d r) dR) :=
            mul_pos (mul_pos (sub_pos.mpr hdrR) (sub_pos.mpr (hdpn ⟨n - 3, by omega⟩)))
              (sub_pos.mpr hlt_s)
          rwa [← areaForm_eq_mul_planarSlope_sub hdrR.ne (hdpn ⟨n - 3, by omega⟩).ne] at hmul
        have h1 : 0 < stdPlaneOrientation.areaForm (pn - dR) (q - dR) :=
          (strictAboveLine_iff_areaForm_pos (hdpn ⟨n - 3, by omega⟩)).mp habove_dRpn
        have h2 : 0 < stdPlaneOrientation.areaForm (d r - pn) (q - pn) := by
          have heq : stdPlaneOrientation.areaForm (d r - pn) (q - pn) =
              -(stdPlaneOrientation.areaForm (pn - d r) (q - d r)) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [heq]; exact neg_pos.mpr ((strictBelowLine_iff_areaForm_neg (hdpn r)).mp hbelow_r)
        have h3 : 0 < stdPlaneOrientation.areaForm (dR - d r) (q - d r) := by
          have hle := isCupSeq_planarSlope_le_last (by omega) hd.2.1 (u := r) (by omega)
          rw [hidx1, hidx2] at hle
          have hslp_lt : planarSlope (d r) dR < planarSlope dR q := hle.trans_lt hslp_dₘR_dRq
          rwa [areaForm_pos_iff_planarSlope_lt hdrR hdRq]
        have hsub_tr : ({d r, dR, pn} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            (cfg.blocks i₁ : Set _) ∪ (cfg.blocks i₂ : Set _) := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          exacts [Or.inl (hd_mem r), Or.inl (hd_mem ⟨n - 3, by omega⟩), Or.inr hpn_mem]
        exact hnot_conv (convexHull_mono hsub_tr
          (mem_convexHull_triple_of_pos_areaForms hD_pos h1 h2 h3))
    refine ⟨habove_all_r, fun u v huv ↦ ?_⟩
    have huv0 : d u 0 < d v 0 := hd.2.1.1 huv
    by_cases hv : v.1 = n - 3
    · have hdv : d v = dR := congrArg d (Fin.ext hv)
      have hu_lt : u.1 < n - 3 := by have := Fin.lt_def.mp huv; omega
      have huv0' : d u 0 < dR 0 := hdv ▸ huv0
      have hle := isCupSeq_planarSlope_le_last (by omega) hd.2.1 (u := u) hu_lt
      rw [hidx1, hidx2] at hle
      have hslp : planarSlope (d u) dR < planarSlope dR q := hle.trans_lt hslp_dₘR_dRq
      change StrictAboveLine (d u) (d v) q
      rw [hdv, strictAboveLine_iff_areaForm_pos huv0', areaForm_pos_iff_planarSlope_lt huv0' hdRq]
      exact hslp
    · have hv_lt : v < ⟨n - 3, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hdR_above : StrictAboveLine (d u) (d v) dR :=
        isCupSeq_strictAboveLine_of_lt_snd hd.2.1 huv hv_lt
      have hslp_uv_mR : planarSlope (d u) (d v) < planarSlope dₘ dR := by
        have hlt := hd.2.1.planarSlope_lt_of_le huv
          (Fin.mk_lt_mk.mpr (by omega) :
            (⟨n - 4, by omega⟩ : Fin (n - 2)) < ⟨n - 3, by omega⟩)
          (Fin.mk_le_mk.mpr (by have := Fin.lt_def.mp huv; have := Fin.lt_def.mp hv_lt; omega))
          (Fin.mk_le_mk.mpr (by have := Fin.lt_def.mp hv_lt; omega))
          (fun h ↦ hv (congrArg (fun p : Fin (n - 2) × Fin (n - 2) ↦ p.2.1) h))
        exact hlt
      have hslp_uv_dRq : planarSlope (d u) (d v) < planarSlope dR q :=
        hslp_uv_mR.trans hslp_dₘR_dRq
      have hline1 := (strictAboveLine_iff.mp hdR_above).2
      have hline2 : dR 1 + planarSlope (d u) (d v) * (q 0 - dR 0) < q 1 := by
        have hmul : planarSlope (d u) (d v) * (q 0 - dR 0) < q 1 - dR 1 := by
          rw [planarSlope_def dR q, lt_div_iff₀ (sub_pos.mpr hdRq)] at hslp_uv_dRq
          exact hslp_uv_dRq
        linarith only [hmul]
      have hlin_eq : d u 1 + planarSlope (d u) (d v) * (q 0 - d u 0) =
          (d u 1 + planarSlope (d u) (d v) * (dR 0 - d u 0)) +
            planarSlope (d u) (d v) * (q 0 - dR 0) := by ring
      exact strictAboveLine_iff.mpr ⟨huv0.ne, by linarith only [hline1, hline2, hlin_eq]⟩
  · have hq0_lt : q 0 < dR 0 := lt_of_le_of_ne (le_of_not_gt hdRq)
      (hgen.fst_ne (Set.mem_insert q _)
        (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hd_mem ⟨n - 3, by omega⟩)))
        (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hd_mem ⟨n - 3, by omega⟩⟩)))
    have hdb : ∀ k : Fin (n - 2), |d k 0 - ((n - 2 : ℕ) : ℝ)| < cfg.delta ∧
        |d k 1 - ((n - 2 : ℕ) : ℝ) ^ 2| < cfg.delta := fun k ↦ by
      have hb := block_coord_bounds_delta cfg i₁ (hd_mem k)
      have hidx : (i₁.1 : ℝ) + 1 = ((n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [i₁]; omega : i₁.1 + 1 = n - 2)
      rwa [hidx] at hb
    have hq0_ball : |q 0 - ((n - 2 : ℕ) : ℝ)| < cfg.delta := by
      have hd0_l := (abs_lt.mp (hdb ⟨0, by omega⟩).1).1
      have hdR_u := (abs_lt.mp (hdb ⟨n - 3, by omega⟩).1).2
      rw [abs_lt]; exact ⟨by linarith only [hd0_l, hdL_lt_q], by linarith only [hdR_u, hq0_lt]⟩
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h4n1_delta : (4 * (n : ℝ) + 1) * cfg.delta ≤ cfg.eps / 2 := by
      have hle_sq : 4 * (n : ℝ) + 1 ≤ 32 * (n : ℝ) ^ 2 := by nlinarith only [hn5]
      have hmul := mul_le_mul_of_nonneg_right hle_sq cfg.hdelta_pos.le
      linarith only [hmul, cfg.hdelta_small]
    have hq1_gt_up : ((n - 2 : ℕ) : ℝ) ^ 2 + cfg.eps / 2 < q 1 := by
      have hup_b := bound_lt_gonUpperY cfg (q 0)
      have hq1_dn : ((n - 2 : ℕ) : ℝ) ^ 2 - 2 * cfg.delta < q 1 := hup_b.trans hq_up
      have hdist_ge : cfg.eps ^ 2 ≤
          (q 0 - ((n - 2 : ℕ) : ℝ)) ^ 2 + (q 1 - ((n - 2 : ℕ) : ℝ) ^ 2) ^ 2 := by
        have hle := (mem_gonDisk_iff cfg i₁).not.mp hnot_D1
        push Not at hle
        have hsq := pow_le_pow_left₀ cfg.heps_pos.le hle 2
        rw [dist_sq_eq] at hsq
        have hidx : ((i₁.1 + 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [i₁]; omega : i₁.1 + 1 = n - 2)
        simpa [i₁, gonCenter_apply_zero, gonCenter_apply_one, hidx] using hsq
      have hdx_sq : (q 0 - ((n - 2 : ℕ) : ℝ)) ^ 2 < (cfg.eps / 2) ^ 2 := by
        rw [← sq_abs]
        have h1 : |q 0 - ((n - 2 : ℕ) : ℝ)| < cfg.eps / 2 := by
          have hn1 : cfg.delta ≤ (4 * (n : ℝ) + 1) * cfg.delta :=
            le_mul_of_one_le_left cfg.hdelta_pos.le (by linarith only [hn5])
          linarith only [hq0_ball, hn1, h4n1_delta]
        exact sq_lt_sq' (by linarith only [abs_nonneg (q 0 - ((n - 2 : ℕ) : ℝ)), h1]) h1
      have hdy_sq : (cfg.eps / 2) ^ 2 < (q 1 - ((n - 2 : ℕ) : ℝ) ^ 2) ^ 2 := by
        nlinarith only [hdist_ge, hdx_sq, cfg.heps_pos]
      have hdy_abs : cfg.eps / 2 < |q 1 - ((n - 2 : ℕ) : ℝ) ^ 2| := by
        by_contra hle; push Not at hle
        have := sq_le_sq' (by linarith only [abs_nonneg (q 1 - ((n - 2 : ℕ) : ℝ) ^ 2),
          cfg.heps_pos]) hle
        rw [sq_abs] at this; linarith only [hdy_sq, this]
      have hdy_ne : q 1 - ((n - 2 : ℕ) : ℝ) ^ 2 ≠ 0 := fun h0 ↦ by
        have hab0 : (0 : ℝ) < |q 1 - ((n - 2 : ℕ) : ℝ) ^ 2| := by
          linarith only [hdy_abs, cfg.heps_pos]
        rw [h0, abs_zero] at hab0; exact (lt_irrefl 0) hab0
      rcases lt_or_gt_of_ne hdy_ne with hy_neg | hy_pos
      · rw [abs_of_neg hy_neg] at hdy_abs
        have hn2 : 2 * cfg.delta ≤ (4 * (n : ℝ) + 1) * cfg.delta :=
          mul_le_mul_of_nonneg_right (by linarith only [hn5]) cfg.hdelta_pos.le
        linarith only [hdy_abs, hq1_dn, hn2, h4n1_delta]
      · rw [abs_of_pos hy_pos] at hdy_abs; linarith only [hdy_abs]
    constructor
    · intro r
      have hslp_b := abs_lt.mp (planarSlope_ball_near cfg i₁ i₂ (Fin.mk_lt_mk.mpr (by omega))
        (hd_ball r) hpn_ball)
      have hid : (((i₁.1 : ℝ) + 1) + ((i₂.1 : ℝ) + 1)) = 2 * (n : ℝ) - 3 := by
        have h1 : (i₁.1 + 1) + (i₂.1 + 1) + 3 = 2 * n := by dsimp [i₁, i₂]; omega
        have h2 : (((i₁.1 : ℝ) + 1) + ((i₂.1 : ℝ) + 1)) + 3 = 2 * (n : ℝ) := by exact_mod_cast h1
        linarith only [h2]
      rw [hid] at hslp_b
      have hdx : |q 0 - d r 0| < 2 * cfg.delta := by
        have hdr0 := abs_lt.mp (hdb r).1; have hq0' := abs_lt.mp hq0_ball
        rw [abs_lt]; exact ⟨by linarith only [hdr0.2, hq0'.1], by linarith only [hdr0.1, hq0'.2]⟩
      have hmul : |planarSlope (d r) pn * (q 0 - d r 0)| < 4 * (n : ℝ) * cfg.delta := by
        rw [abs_mul]
        have h2n_nn : (0 : ℝ) ≤ 2 * n := by positivity
        calc |planarSlope (d r) pn| * |q 0 - d r 0| ≤ (2 * n) * |q 0 - d r 0| :=
              mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hslp_b.1, hn5],
                by linarith only [hslp_b.2]⟩) (abs_nonneg _)
          _ < (2 * n) * (2 * cfg.delta) := mul_lt_mul_of_pos_left hdx (by positivity)
          _ = 4 * (n : ℝ) * cfg.delta := by ring
      have hdr1 := (abs_lt.mp (hdb r).2).2
      refine strictAboveLine_iff.mpr ⟨(hdpn r).ne, ?_⟩
      linarith only [hq1_gt_up, hdr1, (abs_lt.mp hmul).2, h4n1_delta]
    · intro u v huv
      have huv0 : d u 0 < d v 0 := hd.2.1.1 huv
      have hslp_b := abs_lt.mp (cfg.slope_bound i₁ (d u) (hd_mem u) (d v) (hd_mem v)
        (ne_of_apply_ne (· 0) huv0.ne))
      have hdx : |q 0 - d u 0| < 2 * cfg.delta := by
        have hdu0 := abs_lt.mp (hdb u).1; have hq0' := abs_lt.mp hq0_ball
        rw [abs_lt]; exact ⟨by linarith only [hdu0.2, hq0'.1], by linarith only [hdu0.1, hq0'.2]⟩
      have hmul : |planarSlope (d u) (d v) * (q 0 - d u 0)| < 2 * cfg.delta := by
        rw [abs_mul]
        have heps1 : cfg.eps < 1 := lt_trans (eps_lt_quarter cfg) (by norm_num)
        calc |planarSlope (d u) (d v)| * |q 0 - d u 0| ≤ 1 * |q 0 - d u 0| :=
              mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hslp_b.1, heps1],
                by linarith only [hslp_b.2, heps1]⟩) (abs_nonneg _)
          _ < 2 * cfg.delta := by linarith only [hdx]
      have hdu1 := (abs_lt.mp (hdb u).2).2
      have h3_le : 3 * cfg.delta ≤ (4 * (n : ℝ) + 1) * cfg.delta :=
        mul_le_mul_of_nonneg_right (by linarith only [hn5]) cfg.hdelta_pos.le
      refine strictAboveLine_iff.mpr ⟨huv0.ne, ?_⟩
      linarith only [hq1_gt_up, hdu1, (abs_lt.mp hmul).2, h3_le, h4n1_delta]

/-- Every generic point in `gonOuterUpper cfg` ($\mathbf{O}_{UL} \cup \mathbf{O}_{UR}$) is good
(`main.tex:1105`). -/
theorem exists_good_outer_upper {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqU : q ∈ gonOuterUpper cfg)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn
  rcases (mem_gonOuterUpper_iff cfg).mp hqU with ⟨hqO, hq_up⟩
  let i₁ : Fin (n - 1) := ⟨n - 3, by omega⟩
  let i₂ : Fin (n - 1) := ⟨n - 2, by omega⟩
  let pn := gonCenter (n := n) i₂
  let d := cfg.cup_open_up.choose
  have hd := cfg.cup_open_up.choose_spec
  let dL := d ⟨0, by omega⟩
  let d₁ := d ⟨1, by omega⟩
  let dₘ := d ⟨n - 4, by omega⟩
  let dR := d ⟨n - 3, by omega⟩
  have hpn_mem : pn ∈ cfg.blocks i₂ := gonCenter_mem_right_block cfg
  have hd_mem : ∀ k : Fin (n - 2), d k ∈ cfg.blocks i₁ := mem_blocks_last_of_cup cfg
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hqpn_x : q 0 ≠ pn 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hpn_mem))
    (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₂, h ▸ hpn_mem⟩))
  have hqdL_x : q 0 ≠ dL 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hd_mem ⟨0, by omega⟩)))
    (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hd_mem ⟨0, by omega⟩⟩))
  rcases lt_or_gt_of_ne hqpn_x with hq_lt_pn | hpn_lt_q
  · have hdRpn : dR 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
      (lt_trans (cfg.in_ball i₁ dR (hd_mem ⟨n - 3, by omega⟩)) cfg.hdelta_lt)
      (lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt)
    have hslp_mR_Rpn : planarSlope dₘ dR < planarSlope dR pn := by
      have h1 := abs_lt.mp (cfg.slope_bound i₁ dₘ (hd_mem ⟨n - 4, by omega⟩) dR
        (hd_mem ⟨n - 3, by omega⟩)
        (ne_of_apply_ne (· 0) (hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega))).ne))
      have h2 := abs_lt.mp (planarSlope_ball_near cfg i₁ i₂ (Fin.mk_lt_mk.mpr (by omega))
        (lt_trans (cfg.in_ball i₁ dR (hd_mem ⟨n - 3, by omega⟩)) cfg.hdelta_lt)
        (lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt))
      have heps_q := eps_lt_quarter cfg
      have hid : (3 : ℝ) ≤ ((i₁.1 : ℝ) + 1) + ((i₂.1 : ℝ) + 1) := by
        exact_mod_cast (by dsimp [i₁, i₂]; omega : 3 ≤ i₁.1 + 1 + (i₂.1 + 1))
      linarith only [h1.2, h2.1, heps_q, hid]
    have hcup1 : IsCupSeq (Fin.snoc d pn) := isCupSeq_snoc (by omega) hd.2.1 hdRpn (fun _ ↦ by
      have hidx1 : (⟨n - 2 - 2, by omega⟩ : Fin (n - 2)) = ⟨n - 4, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨n - 2 - 1, by omega⟩ : Fin (n - 2)) = ⟨n - 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]; exact hslp_mR_Rpn)
    rcases lt_or_gt_of_ne hqdL_x with hq_lt_dL | hdL_lt_q
    · have hdL1 : dL 0 < d₁ 0 := hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
      have hdL1_line : gonUpperY cfg (q 0) = dL 1 + planarSlope dL d₁ * (q 0 - dL 0) := by
        rw [gonUpperY_def]; dsimp only
        split_ifs with hx1 hx2
        · change d₁ 1 + planarSlope dL d₁ * (q 0 - d₁ 0) = dL 1 + planarSlope dL d₁ * (q 0 - dL 0)
          rw [planarSlope_def]; field_simp [(sub_pos.mpr hdL1).ne']; ring
        · exact absurd (hq_lt_dL.le.trans hdL1.le) hx1
        · exact absurd (hq_lt_dL.le.trans hdL1.le) hx1
      have hslp_qdL_dL1 : planarSlope q dL < planarSlope dL d₁ := by
        have hlt : dL 1 + planarSlope dL d₁ * (q 0 - dL 0) < q 1 := hdL1_line ▸ hq_up
        rw [planarSlope_def q dL, div_lt_iff₀ (sub_pos.mpr hq_lt_dL)]; linarith only [hlt]
      have hcup2 : IsCupSeq (Fin.cons q (Fin.snoc d pn)) :=
        isCupSeq_cons (by omega) hcup1
          (by rw [show (⟨0, by omega⟩ : Fin (n - 2 + 1)) = (⟨0, by omega⟩ : Fin (n - 2)).castSucc
              from rfl, Fin.snoc_castSucc]; exact hq_lt_dL)
          (fun _ ↦ by
            have hc0 : (⟨0, by omega⟩ : Fin (n - 2 + 1)) =
                (⟨0, by omega⟩ : Fin (n - 2)).castSucc := rfl
            have hc1 : (⟨1, by omega⟩ : Fin (n - 2 + 1)) =
                (⟨1, by omega⟩ : Fin (n - 2)).castSucc := rfl
            rw [hc0, hc1, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hslp_qdL_dL1)
      let seq : Fin (n - 2 + 1 + 1) → EuclideanSpace ℝ (Fin 2) := Fin.cons q (Fin.snoc d pn)
      have hq_mem : q ∈ Finset.univ.image seq := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      rw [isGoodPoint_iff]
      refine ⟨Finset.univ.image seq, hq_mem, ?_, ?_, hcup2.isCup_image.isInPlanarConvexPosition⟩
      · intro x hx
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        rcases hx with ⟨m, rfl⟩
        refine Fin.cases (by dsimp only [seq]; rw [Fin.cons_zero]; exact Set.mem_insert _ _)
          (fun m' ↦ by
            dsimp only [seq]; rw [Fin.cons_succ]
            refine Fin.lastCases
              (by rw [Fin.snoc_last]
                  exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hpn_mem))
              (fun k ↦ by
                rw [Fin.snoc_castSucc]
                exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hd_mem k))) m') m
      · rw [Finset.card_image_of_injective _ hcup2.injective, Finset.card_fin]; omega
    · by_cases hbot : dR 0 < q 0 ∧ StrictBelowLine dR pn q
      · have hslp_mR_dRq : planarSlope dₘ dR < planarSlope dR q :=
          gonUpperY_right_planarSlope_lt cfg hq_up hbot.1
        have hslp_dRq_qpn : planarSlope dR q < planarSlope q pn :=
          (planarSlope_lt_iff_strictBelowLine_mid hbot.1 hq_lt_pn).mpr hbot.2
        have hcup1' : IsCupSeq (Fin.snoc d q) := isCupSeq_snoc (by omega) hd.2.1 hbot.1 (fun _ ↦ by
          have hidx1 : (⟨n - 2 - 2, by omega⟩ : Fin (n - 2)) = ⟨n - 4, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨n - 2 - 1, by omega⟩ : Fin (n - 2)) = ⟨n - 3, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]; exact hslp_mR_dRq)
        have hcup2 : IsCupSeq (Fin.snoc (Fin.snoc d q) pn) :=
          isCupSeq_snoc (by omega) hcup1'
            (by
              have hl : (⟨n - 2 + 1 - 1, by omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) :=
                Fin.ext (by simp)
              rw [hl, Fin.snoc_last]; exact hq_lt_pn)
            (fun _ ↦ by
              have hidx1 : (⟨n - 2 + 1 - 2, by omega⟩ : Fin (n - 2 + 1)) =
                  (⟨n - 3, by omega⟩ : Fin (n - 2)).castSucc := Fin.ext (by simp; omega)
              have hidx2 : (⟨n - 2 + 1 - 1, by omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) :=
                Fin.ext (by simp)
              rw [hidx1, hidx2, Fin.snoc_castSucc, Fin.snoc_last]; exact hslp_dRq_qpn)
        let seq : Fin (n - 2 + 1 + 1) → EuclideanSpace ℝ (Fin 2) :=
          Fin.snoc (Fin.snoc d q) pn
        have hq_mem : q ∈ Finset.univ.image seq := Finset.mem_image.mpr
          ⟨(Fin.last (n - 2)).castSucc, Finset.mem_univ _, by
            simp only [seq, Fin.snoc_castSucc, Fin.snoc_last]⟩
        rw [isGoodPoint_iff]
        refine ⟨Finset.univ.image seq, hq_mem, ?_, ?_, hcup2.isCup_image.isInPlanarConvexPosition⟩
        · intro x hx
          rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
          rcases hx with ⟨m, rfl⟩
          refine Fin.lastCases
            (by dsimp only [seq]; rw [Fin.snoc_last]
                exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hpn_mem))
            (fun m' ↦ by
              dsimp only [seq]; rw [Fin.snoc_castSucc]
              refine Fin.lastCases (by rw [Fin.snoc_last]; exact Set.mem_insert _ _)
                (fun k ↦ by
                  rw [Fin.snoc_castSucc]
                  exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hd_mem k))) m') m
        · rw [Finset.card_image_of_injective _ hcup2.injective, Finset.card_fin]; omega
      · obtain ⟨habove_r, habove_uv⟩ :=
          outer_upper_mid_above cfg hqP hqO hq_up hdL_lt_q hq_lt_pn hbot hqgen
        let pseq : Fin (n - 3) → EuclideanSpace ℝ (Fin 2) := fun k ↦ d ⟨k.1 + 1, by omega⟩
        let qseq : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![q, pn]
        have hpseq_cup : IsCupSeq pseq :=
          ⟨fun a b hab ↦ hd.2.1.1 (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega)),
            fun j hj ↦ hd.2.1.2 (j + 1) (by omega)⟩
        have hqseq_cap : IsCapSeq qseq := ⟨fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hq_lt_pn,
          fun j hj ↦ absurd hj (by omega)⟩
        have hsep_above : ∀ u v : Fin (n - 3), u < v → ∀ r : Fin 2,
            StrictAboveLine (pseq u) (pseq v) (qseq r) := fun u v huv r ↦ by
          fin_cases r
          · exact habove_uv ⟨u.1 + 1, by omega⟩ ⟨v.1 + 1, by omega⟩
              (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp huv; omega))
          · exact cfg.height_above i₁ i₂ (Fin.mk_lt_mk.mpr (by omega))
              (pseq u) (hd_mem ⟨u.1 + 1, by omega⟩) (pseq v) (hd_mem ⟨v.1 + 1, by omega⟩)
              (ne_of_apply_ne (· 0)
                (hd.2.1.1 (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp huv; omega))).ne)
              pn hpn_mem
        have hsep_below : ∀ a b : Fin 2, a < b → ∀ r : Fin (n - 3),
            StrictBelowLine (qseq a) (qseq b) (pseq r) := fun a b hab r ↦ by
          fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
          have har := habove_r ⟨r.1 + 1, by omega⟩
          have hdrpn : pseq r 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
            (lt_trans (cfg.in_ball i₁ (d ⟨r.1 + 1, by omega⟩) (hd_mem ⟨r.1 + 1, by omega⟩))
              cfg.hdelta_lt)
            (lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt)
          change StrictBelowLine q pn (d ⟨r.1 + 1, by omega⟩)
          rw [strictBelowLine_iff_areaForm_neg hq_lt_pn]
          have heq : stdPlaneOrientation.areaForm (pn - q) (d ⟨r.1 + 1, by omega⟩ - q) =
              -(stdPlaneOrientation.areaForm (pn - d ⟨r.1 + 1, by omega⟩)
                (q - d ⟨r.1 + 1, by omega⟩)) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [heq]
          exact neg_lt_zero.mpr ((strictAboveLine_iff_areaForm_pos hdrpn).mp har)
        have hsepX : ∀ r : Fin (n - 3), ∀ s : Fin 2, pseq r 0 ≠ qseq s 0 := fun r s ↦ by
          fin_cases s
          · have hq0 : qseq 0 = q := rfl
            change pseq r 0 ≠ qseq 0 0
            rw [hq0]
            exact hgen.fst_ne (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg
              (hd_mem ⟨r.1 + 1, by omega⟩))) (Set.mem_insert q _)
              (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr
                ⟨i₁, h.symm ▸ hd_mem ⟨r.1 + 1, by omega⟩⟩))
          · exact (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
              (lt_trans (cfg.in_ball i₁ (d ⟨r.1 + 1, by omega⟩) (hd_mem ⟨r.1 + 1, by omega⟩))
                cfg.hdelta_lt)
              (lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt)).ne
        have hpoly := isStrictlyPosConvex_separatedCupCapPolygon (by omega : 2 ≤ n - 3)
          (by omega : 2 ≤ 2) hpseq_cup hqseq_cap hsep_above hsep_below hsepX
        have hpqlast : pseq ⟨n - 3 - 1, by omega⟩ 0 ≠ qseq ⟨2 - 1, by omega⟩ 0 :=
          hsepX ⟨n - 3 - 1, by omega⟩ ⟨2 - 1, by omega⟩
        have hcons_cup : IsCupSeq (Fin.cons dL pseq) :=
          isCupSeq_cons (by omega) hpseq_cup (hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega)))
            (fun _ ↦ hd.2.1.2 0 (by omega))
        have hcons_cap : IsCapSeq (Fin.cons dL qseq) := by
          refine isCapSeq_cons (by omega) hqseq_cap (by change dL 0 < q 0; exact hdL_lt_q)
            (fun _ ↦ ?_)
          change planarSlope q pn < planarSlope dL q
          have hdLpn : dL 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
            (lt_trans (cfg.in_ball i₁ dL (hd_mem ⟨0, by omega⟩)) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt)
          have ha_pos := (strictAboveLine_iff_areaForm_pos hdLpn).mp (habove_r ⟨0, by omega⟩)
          have ha_neg : stdPlaneOrientation.areaForm (q - dL) (pn - dL) < 0 := by
            rw [stdPlaneOrientation.areaForm_swap]; exact neg_lt_zero.mpr ha_pos
          exact (areaForm_neg_iff_planarSlope_lt hdL_lt_q hq_lt_pn).mp ha_neg
        have hconv := isInPlanarConvexPosition_cupCap_common_left (by omega : 2 ≤ n - 3)
          (by omega : 2 ≤ 2) hpoly hpqlast hcons_cup hcons_cap
        let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
          insert q (insert pn (Finset.univ.image d))
        have hG_coe : (G : Set (EuclideanSpace ℝ (Fin 2))) =
            insert dL (Set.range pseq ∪ Set.range qseq) := by
          ext x
          simp only [G, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.mem_insert_iff, Set.mem_union, Set.mem_range]
          constructor
          · rintro (rfl | rfl | ⟨k, rfl⟩)
            · right; right; exact ⟨⟨0, by omega⟩, rfl⟩
            · right; right; exact ⟨⟨1, by omega⟩, rfl⟩
            · by_cases hk0 : k.1 = 0
              · left; exact congrArg d (Fin.ext hk0)
              · right; left; exact ⟨⟨k.1 - 1, by omega⟩, congrArg d (Fin.ext (by simp; omega))⟩
          · rintro (rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩)
            · right; right; exact ⟨⟨0, by omega⟩, rfl⟩
            · right; right; exact ⟨⟨a.1 + 1, by omega⟩, rfl⟩
            · fin_cases b
              · left; rfl
              · right; left; rfl
        have hq_G : q ∈ G := Finset.mem_insert_self _ _
        have hG_sub : (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            insert q (cfg.blocksUnion : Set _) := by
          intro x hx
          simp only [G, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.mem_insert_iff, Set.mem_range] at hx
          rcases hx with rfl | rfl | ⟨k, rfl⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hpn_mem)
          · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hd_mem k))
        have hpn_not_d : pn ∉ Finset.univ.image d := by
          intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
          exact (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega) : i₁ < i₂)
            (lt_trans (cfg.in_ball i₁ (d k) (hd_mem k)) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt)).ne
            (congrArg (· 0) hk)
        have hq_not_pd : q ∉ insert pn (Finset.univ.image d) := by
          intro h
          rcases Finset.mem_insert.mp h with rfl | hdm
          · exact lt_irrefl _ hq_lt_pn
          · rcases Finset.mem_image.mp hdm with ⟨k, _, rfl⟩
            exact hqP (mem_blocksUnion_of_block cfg (hd_mem k))
        have hG_card : G.card = n := by
          rw [Finset.card_insert_of_notMem hq_not_pd, Finset.card_insert_of_notMem hpn_not_d,
            Finset.card_image_of_injective _ (fun a b h ↦ hd.2.1.1.injective (congrArg (· 0) h)),
            Finset.card_fin]
          omega
        exact isGoodPoint_iff.mpr ⟨G, hq_G, hG_sub, hG_card, hG_coe ▸ hconv⟩
  · exact exists_good_outer_upper_right cfg hqP hq_up hpn_lt_q hqgen

end OuterUpper

end Papers.arxiv_2312_01223

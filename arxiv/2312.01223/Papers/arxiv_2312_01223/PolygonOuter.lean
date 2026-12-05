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

public import Papers.arxiv_2312_01223.PolygonOuterLower
public import Papers.arxiv_2312_01223.PolygonOuterUpper

/-!
# Middle Outer Saturation and Proposition `\label{prop:outer}`

Formalizes the middle outer region saturation (`exists_good_outer_middle`) and combines the
lower, upper, and middle outer cases to prove Proposition `\label{prop:outer}`
(`prop_outer_good`, `main.tex:1101-1119`), showing that every generic point in `gonOuter cfg`
is good, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_01223.exists_good_outer_middle`
- `Papers.arxiv_2312_01223.prop_outer_good`
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section OuterMiddle

private lemma dist_le_abs_sub_add' (u c : EuclideanSpace ℝ (Fin 2)) :
    dist u c ≤ |u 0 - c 0| + |u 1 - c 1| := by
  have hsq : dist u c ^ 2 ≤ (|u 0 - c 0| + |u 1 - c 1|) ^ 2 := by
    rw [dist_sq_eq, ← sq_abs (u 0 - c 0), ← sq_abs (u 1 - c 1)]
    nlinarith only [abs_nonneg (u 0 - c 0), abs_nonneg (u 1 - c 1)]
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma not_hasCap_blocks_one {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hq_low : gonLowerY cfg (q 0) < q 1)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    ¬ HasCap (insert q (cfg.blocks ⟨1, by have := cfg.hn; omega⟩ : Set _)) (n - 1) := by
  classical
  have hn := cfg.hn
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  rintro ⟨D, hDsub, hDcard, hDcap⟩
  have hqD_union : q ∉ gonDisksUnion cfg := (mem_gonOuter_iff cfg).mp hqO |>.1
  have hnot_D1 : q ∉ gonDisk cfg i₁ := fun h ↦
    hqD_union ((mem_gonDisksUnion_iff cfg).mpr ⟨i₁, by dsimp [i₁]; omega, by dsimp [i₁]; omega, h⟩)
  let c := cfg.cap_open_down.choose
  have hc := cfg.cap_open_down.choose_spec
  have hbc : cfg.blocks i₁ = Finset.univ.image c := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hc.1.symm
  have hbcard : (cfg.blocks i₁).card = n - 2 := by
    rw [hbc, Finset.card_image_of_injective _ hc.2.1.injective, Finset.card_fin]
  have hq_not_b : q ∉ cfg.blocks i₁ := fun h ↦ hqP (mem_blocksUnion_of_block cfg h)
  have hq_in_D : q ∈ D := by
    by_contra hqD
    have hD_b : (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cfg.blocks i₁ : Set _) :=
      fun z hz ↦ (Set.mem_insert_iff.mp (hDsub hz)).resolve_left fun h ↦ hqD (h ▸ hz)
    have hfree := ((cfg.sat_angle i₁).isCupCapSaturated (by positivity)).isCupCapFree.2
    refine hfree ⟨D, hD_b, ?_, hDcap⟩
    rw [hDcard]
  have hD_fin : D ⊆ insert q (cfg.blocks i₁) :=
    Finset.coe_subset.mp (by simpa only [← Finset.coe_insert] using hDsub)
  have hD_eq : D = insert q (cfg.blocks i₁) := by
    refine Finset.eq_of_subset_of_card_le hD_fin ?_
    rw [Finset.card_insert_of_notMem hq_not_b, hbcard, hDcard]; omega
  let c₀ := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cₘ := c ⟨n - 4, by omega⟩
  let cₙ := c ⟨n - 3, by omega⟩
  have hc_mem : ∀ k : Fin (n - 2), c k ∈ cfg.blocks i₁ := fun k ↦ by
    rw [hbc]; exact Finset.mem_image_of_mem c (Finset.mem_univ k)
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hq_c₀ : q 0 ≠ c₀ 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (mem_blocksUnion_of_block cfg (hc_mem _))))
    (fun h ↦ hq_not_b (h ▸ hc_mem _))
  have hq_cₙ : q 0 ≠ cₙ 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (mem_blocksUnion_of_block cfg (hc_mem _))))
    (fun h ↦ hq_not_b (h ▸ hc_mem _))
  rcases lt_or_gt_of_ne hq_c₀ with hq_lt_c₀ | hc₀_lt_q
  · obtain ⟨s, hs_range, hs_cap⟩ := isCap_iff.mp hDcap
    have hmem_s : ∀ z ∈ D, ∃ k : Fin D.card, s k = z := fun z hz ↦ by
      have hz' : z ∈ (D : Set _) := hz
      rwa [← hs_range, Set.mem_range] at hz'
    obtain ⟨iq, hiq⟩ := hmem_s q hq_in_D
    obtain ⟨i0, hi0⟩ := hmem_s c₀ (hD_eq ▸ Finset.mem_insert_of_mem (hc_mem _))
    obtain ⟨i1, hi1⟩ := hmem_s c₁ (hD_eq ▸ Finset.mem_insert_of_mem (hc_mem _))
    have hc01 : c₀ 0 < c₁ 0 := hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
    have hiq0 : iq < i0 := by
      by_contra hle
      exact hq_lt_c₀.not_ge (hiq ▸ hi0 ▸ hs_cap.1.monotone (not_lt.mp hle))
    have hi01 : i0 < i1 := by
      by_contra hle
      exact hc01.not_ge (hi0 ▸ hi1 ▸ hs_cap.1.monotone (not_lt.mp hle))
    have hslp := hs_cap.planarSlope_lt_of_le hiq0 hi01 hiq0.le hi01.le
      (fun h ↦ hiq0.ne (congrArg Prod.fst h))
    rw [hiq, hi0, hi1] at hslp
    have hc₀_line : gonLowerY cfg (q 0) = c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0) := by
      rw [gonLowerY_def]; dsimp only
      split_ifs with h1
      · change c₁ 1 + planarSlope c₀ c₁ * (q 0 - c₁ 0) = _
        rw [planarSlope_def c₀ c₁]; field_simp [(sub_pos.mpr hc01).ne']; ring
      · exact absurd (hq_lt_c₀.trans hc01).le h1
      · exact absurd (hq_lt_c₀.trans hc01).le h1
    have hlt : q 1 < gonLowerY cfg (q 0) := by
      rw [planarSlope_def q c₀, lt_div_iff₀ (sub_pos.mpr hq_lt_c₀)] at hslp
      linarith only [hslp, hc₀_line]
    exact hlt.not_gt hq_low
  · rcases lt_or_gt_of_ne hq_cₙ with hq_lt_cₙ | hcₙ_lt_q
    · have hC'_cap : IsCap (cfg.blocks i₁) := by rw [hbc]; exact hc.2.1.isCap_image
      have hdist := cfg.ext_in_ball i₁ (cfg.blocks i₁) Subset.rfl (by omega)
        (Or.inr hC'_cap) q ⟨c₀, hc_mem _, hc₀_lt_q⟩ ⟨cₙ, hc_mem _, hq_lt_cₙ⟩
        (Or.inr (hD_eq ▸ hDcap))
      exact hnot_D1 ((mem_gonDisk_iff cfg i₁).mpr (lt_trans hdist cfg.hdelta_lt))
    · obtain ⟨s, hs_range, hs_cap⟩ := isCap_iff.mp hDcap
      have hmem_s : ∀ z ∈ D, ∃ k : Fin D.card, s k = z := fun z hz ↦ by
        have hz' : z ∈ (D : Set _) := hz
        rwa [← hs_range, Set.mem_range] at hz'
      obtain ⟨im, him⟩ := hmem_s cₘ (hD_eq ▸ Finset.mem_insert_of_mem (hc_mem _))
      obtain ⟨in_, hin⟩ := hmem_s cₙ (hD_eq ▸ Finset.mem_insert_of_mem (hc_mem _))
      obtain ⟨iq, hiq⟩ := hmem_s q hq_in_D
      have hcmn : cₘ 0 < cₙ 0 := hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
      have hc1m : c₁ 0 ≤ cₘ 0 := hc.2.1.1.monotone (Fin.mk_le_mk.mpr (by omega))
      have himn : im < in_ := by
        by_contra hle
        exact hcmn.not_ge (him ▸ hin ▸ hs_cap.1.monotone (not_lt.mp hle))
      have hinq : in_ < iq := by
        by_contra hle
        exact hcₙ_lt_q.not_ge (hin ▸ hiq ▸ hs_cap.1.monotone (not_lt.mp hle))
      have hslp := hs_cap.planarSlope_lt_of_le himn hinq himn.le hinq.le
        (fun h ↦ himn.ne (congrArg Prod.fst h))
      rw [him, hin, hiq] at hslp
      have hcₙ_line : gonLowerY cfg (q 0) = cₙ 1 + planarSlope cₘ cₙ * (q 0 - cₙ 0) := by
        rw [gonLowerY_def]; dsimp only
        split_ifs with h1 h2
        · exact absurd h1 (not_le.mpr (hc1m.trans_lt (hcmn.trans hcₙ_lt_q)))
        · exact absurd h2 (not_le.mpr (hcmn.trans hcₙ_lt_q))
        · change cₘ 1 + planarSlope cₘ cₙ * (q 0 - cₘ 0) = _
          rw [planarSlope_def cₘ cₙ]; field_simp [(sub_pos.mpr hcmn).ne']; ring
      have hlt : q 1 < gonLowerY cfg (q 0) := by
        rw [planarSlope_def cₙ q, div_lt_iff₀ (sub_pos.mpr hcₙ_lt_q)] at hslp
        linarith only [hslp, hcₙ_line]
      exact hlt.not_gt hq_low

private lemma not_hasCup_blocks_last {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hq_up : q 1 < gonUpperY cfg (q 0))
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    ¬ HasCup (insert q (cfg.blocks ⟨n - 3, by have := cfg.hn; omega⟩ : Set _)) (n - 1) := by
  classical
  have hn := cfg.hn
  let i₁ : Fin (n - 1) := ⟨n - 3, by omega⟩
  rintro ⟨C, hCsub, hCcard, hCcup⟩
  have hqD_union : q ∉ gonDisksUnion cfg := (mem_gonOuter_iff cfg).mp hqO |>.1
  have hnot_D1 : q ∉ gonDisk cfg i₁ := fun h ↦
    hqD_union ((mem_gonDisksUnion_iff cfg).mpr ⟨i₁, by dsimp [i₁]; omega, by dsimp [i₁]; omega, h⟩)
  let d := cfg.cup_open_up.choose
  have hd := cfg.cup_open_up.choose_spec
  have hbd : cfg.blocks i₁ = Finset.univ.image d := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hd.1.symm
  have hbcard : (cfg.blocks i₁).card = n - 2 := by
    rw [hbd, Finset.card_image_of_injective _ hd.2.1.injective, Finset.card_fin]
  have hq_not_b : q ∉ cfg.blocks i₁ := fun h ↦ hqP (mem_blocksUnion_of_block cfg h)
  have hq_in_C : q ∈ C := by
    by_contra hqC
    have hC_b : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cfg.blocks i₁ : Set _) :=
      fun z hz ↦ (Set.mem_insert_iff.mp (hCsub hz)).resolve_left fun h ↦ hqC (h ▸ hz)
    have hfree := ((cfg.sat_angle i₁).isCupCapSaturated (by positivity)).isCupCapFree.1
    refine hfree ⟨C, hC_b, ?_, hCcup⟩
    rw [hCcard]; dsimp [i₁]; omega
  have hC_fin : C ⊆ insert q (cfg.blocks i₁) :=
    Finset.coe_subset.mp (by simpa only [← Finset.coe_insert] using hCsub)
  have hC_eq : C = insert q (cfg.blocks i₁) := by
    refine Finset.eq_of_subset_of_card_le hC_fin ?_
    rw [Finset.card_insert_of_notMem hq_not_b, hbcard, hCcard]; omega
  let d₀ := d ⟨0, by omega⟩
  let d₁ := d ⟨1, by omega⟩
  let dₘ := d ⟨n - 4, by omega⟩
  let dₙ := d ⟨n - 3, by omega⟩
  have hd_mem : ∀ k : Fin (n - 2), d k ∈ cfg.blocks i₁ := fun k ↦ by
    rw [hbd]; exact Finset.mem_image_of_mem d (Finset.mem_univ k)
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hq_d₀ : q 0 ≠ d₀ 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (mem_blocksUnion_of_block cfg (hd_mem _))))
    (fun h ↦ hq_not_b (h ▸ hd_mem _))
  have hq_dₙ : q 0 ≠ dₙ 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (mem_blocksUnion_of_block cfg (hd_mem _))))
    (fun h ↦ hq_not_b (h ▸ hd_mem _))
  rcases lt_or_gt_of_ne hq_d₀ with hq_lt_d₀ | hd₀_lt_q
  · obtain ⟨s, hs_range, hs_cup⟩ := isCup_iff.mp hCcup
    have hmem_s : ∀ z ∈ C, ∃ k : Fin C.card, s k = z := fun z hz ↦ by
      have hz' : z ∈ (C : Set _) := hz
      rwa [← hs_range, Set.mem_range] at hz'
    obtain ⟨iq, hiq⟩ := hmem_s q hq_in_C
    obtain ⟨i0, hi0⟩ := hmem_s d₀ (hC_eq ▸ Finset.mem_insert_of_mem (hd_mem _))
    obtain ⟨i1, hi1⟩ := hmem_s d₁ (hC_eq ▸ Finset.mem_insert_of_mem (hd_mem _))
    have hd01 : d₀ 0 < d₁ 0 := hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
    have hiq0 : iq < i0 := by
      by_contra hle
      exact hq_lt_d₀.not_ge (hiq ▸ hi0 ▸ hs_cup.1.monotone (not_lt.mp hle))
    have hi01 : i0 < i1 := by
      by_contra hle
      exact hd01.not_ge (hi0 ▸ hi1 ▸ hs_cup.1.monotone (not_lt.mp hle))
    have hslp := hs_cup.planarSlope_lt_of_le hiq0 hi01 hiq0.le hi01.le
      (fun h ↦ hiq0.ne (congrArg Prod.fst h))
    rw [hiq, hi0, hi1] at hslp
    have hd₀_line : gonUpperY cfg (q 0) = d₀ 1 + planarSlope d₀ d₁ * (q 0 - d₀ 0) := by
      rw [gonUpperY_def]; dsimp only
      split_ifs with h1
      · change d₁ 1 + planarSlope d₀ d₁ * (q 0 - d₁ 0) = _
        rw [planarSlope_def d₀ d₁]; field_simp [(sub_pos.mpr hd01).ne']; ring
      · exact absurd (hq_lt_d₀.trans hd01).le h1
      · exact absurd (hq_lt_d₀.trans hd01).le h1
    have hgt : gonUpperY cfg (q 0) < q 1 := by
      rw [planarSlope_def q d₀, div_lt_iff₀ (sub_pos.mpr hq_lt_d₀)] at hslp
      linarith only [hslp, hd₀_line]
    exact hgt.not_gt hq_up
  · rcases lt_or_gt_of_ne hq_dₙ with hq_lt_dₙ | hdₙ_lt_q
    · have hC'_cup : IsCup (cfg.blocks i₁) := by rw [hbd]; exact hd.2.1.isCup_image
      have hdist := cfg.ext_in_ball i₁ (cfg.blocks i₁) Subset.rfl (by omega)
        (Or.inl hC'_cup) q ⟨d₀, hd_mem _, hd₀_lt_q⟩ ⟨dₙ, hd_mem _, hq_lt_dₙ⟩
        (Or.inl (hC_eq ▸ hCcup))
      exact hnot_D1 ((mem_gonDisk_iff cfg i₁).mpr (lt_trans hdist cfg.hdelta_lt))
    · obtain ⟨s, hs_range, hs_cup⟩ := isCup_iff.mp hCcup
      have hmem_s : ∀ z ∈ C, ∃ k : Fin C.card, s k = z := fun z hz ↦ by
        have hz' : z ∈ (C : Set _) := hz
        rwa [← hs_range, Set.mem_range] at hz'
      obtain ⟨im, him⟩ := hmem_s dₘ (hC_eq ▸ Finset.mem_insert_of_mem (hd_mem _))
      obtain ⟨in_, hin⟩ := hmem_s dₙ (hC_eq ▸ Finset.mem_insert_of_mem (hd_mem _))
      obtain ⟨iq, hiq⟩ := hmem_s q hq_in_C
      have hdmn : dₘ 0 < dₙ 0 := hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
      have hd1m : d₁ 0 ≤ dₘ 0 := hd.2.1.1.monotone (Fin.mk_le_mk.mpr (by omega))
      have himn : im < in_ := by
        by_contra hle
        exact hdmn.not_ge (him ▸ hin ▸ hs_cup.1.monotone (not_lt.mp hle))
      have hinq : in_ < iq := by
        by_contra hle
        exact hdₙ_lt_q.not_ge (hin ▸ hiq ▸ hs_cup.1.monotone (not_lt.mp hle))
      have hslp := hs_cup.planarSlope_lt_of_le himn hinq himn.le hinq.le
        (fun h ↦ himn.ne (congrArg Prod.fst h))
      rw [him, hin, hiq] at hslp
      have hdₙ_line : gonUpperY cfg (q 0) = dₙ 1 + planarSlope dₘ dₙ * (q 0 - dₙ 0) := by
        rw [gonUpperY_def]; dsimp only
        split_ifs with h1 h2
        · exact absurd h1 (not_le.mpr (hd1m.trans_lt (hdmn.trans hdₙ_lt_q)))
        · exact absurd h2 (not_le.mpr (hdmn.trans hdₙ_lt_q))
        · change dₘ 1 + planarSlope dₘ dₙ * (q 0 - dₘ 0) = _
          rw [planarSlope_def dₘ dₙ]; field_simp [(sub_pos.mpr hdmn).ne']; ring
      have hgt : gonUpperY cfg (q 0) < q 1 := by
        rw [planarSlope_def dₙ q, lt_div_iff₀ (sub_pos.mpr hdₙ_lt_q)] at hslp
        linarith only [hslp, hdₙ_line]
      exact hgt.not_gt hq_up

private lemma bound_lt_gonLowerY_near {n : ℕ} (cfg : GonConfig n) {x : ℝ}
    (hx : |x - 2| < cfg.delta) : 4 - 2 * cfg.delta < gonLowerY cfg x := by
  have hn := cfg.hn
  let c := cfg.cap_open_down.choose
  have hc := cfg.cap_open_down.choose_spec
  let c₀ := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cₘ := c ⟨n - 4, by omega⟩
  let cₙ := c ⟨n - 3, by omega⟩
  have hmem : ∀ k : Fin (n - 2), c k ∈ cfg.blocks ⟨1, by omega⟩ := fun k ↦ by
    have h := Set.mem_range_self (f := c) k
    rwa [hc.1, Finset.mem_coe] at h
  have hcb : ∀ k : Fin (n - 2), |c k 0 - 2| < cfg.delta ∧ |c k 1 - 4| < cfg.delta := fun k ↦ by
    have hb := block_coord_bounds_delta cfg ⟨1, by omega⟩ (hmem k)
    dsimp only at hb; norm_num at hb; exact hb
  have hdel_le : 2 * cfg.delta * cfg.eps < cfg.delta := by
    have h1 := mul_lt_mul_of_pos_left (eps_lt_quarter cfg)
      (mul_pos (by norm_num : (0 : ℝ) < 2) cfg.hdelta_pos)
    linarith only [h1, cfg.hdelta_pos]
  have hslp_mul : ∀ {a b : Fin (n - 2)}, a ≠ b →
      |planarSlope (c a) (c b) * (x - c a 0)| ≤ cfg.eps * (2 * cfg.delta) := fun {a b} hab ↦ by
    have ha0 := abs_lt.mp (hcb a).1
    have hx0 := abs_lt.mp hx
    have hdx : |x - c a 0| ≤ 2 * cfg.delta := by
      rw [abs_le]; exact ⟨by linarith only [ha0.2, hx0.1], by linarith only [ha0.1, hx0.2]⟩
    have hne : c a ≠ c b := fun h ↦ hab (hc.2.1.injective h)
    have hslp := (cfg.slope_bound ⟨1, by omega⟩ (c a) (hmem a) (c b) (hmem b) hne).le
    rw [abs_mul]
    exact mul_le_mul hslp hdx (abs_nonneg _) cfg.heps_pos.le
  rw [gonLowerY_def]; dsimp only
  split_ifs with hx1 hx2
  · have hm := abs_le.mp (hslp_mul (a := ⟨1, by omega⟩) (b := ⟨0, by omega⟩) (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega))
    rw [planarSlope_comm] at hm
    have hc1 := (abs_lt.mp (hcb ⟨1, by omega⟩).2).1
    linarith only [hm.1, hc1, hdel_le]
  · have h1m : (⟨1, by omega⟩ : Fin (n - 2)) ≠ ⟨n - 4, by omega⟩ := fun h ↦
      hx1 (congrArg (fun k ↦ c k 0) h ▸ hx2)
    have hm := abs_le.mp (hslp_mul h1m)
    have hc1 := (abs_lt.mp (hcb ⟨1, by omega⟩).2).1
    linarith only [hm.1, hc1, hdel_le]
  · have hm := abs_le.mp (hslp_mul (a := ⟨n - 4, by omega⟩) (b := ⟨n - 3, by omega⟩) (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega))
    have hcm := (abs_lt.mp (hcb ⟨n - 4, by omega⟩).2).1
    linarith only [hm.1, hcm, hdel_le]

private lemma gonUpperY_lt_bound_near {n : ℕ} (cfg : GonConfig n) {x : ℝ}
    (hx : |x - ((n - 2 : ℕ) : ℝ)| < cfg.delta) :
    gonUpperY cfg x < ((n - 2 : ℕ) : ℝ) ^ 2 + 2 * cfg.delta := by
  have hn := cfg.hn
  let d := cfg.cup_open_up.choose
  have hd := cfg.cup_open_up.choose_spec
  let d₀ := d ⟨0, by omega⟩
  let d₁ := d ⟨1, by omega⟩
  let dₘ := d ⟨n - 4, by omega⟩
  let dₙ := d ⟨n - 3, by omega⟩
  have hmem : ∀ k : Fin (n - 2), d k ∈ cfg.blocks ⟨n - 3, by omega⟩ := fun k ↦ by
    have h := Set.mem_range_self (f := d) k
    rwa [hd.1, Finset.mem_coe] at h
  have hdb : ∀ k : Fin (n - 2),
      |d k 0 - ((n - 2 : ℕ) : ℝ)| < cfg.delta ∧
        |d k 1 - ((n - 2 : ℕ) : ℝ) ^ 2| < cfg.delta := fun k ↦ by
    have hb := block_coord_bounds_delta cfg ⟨n - 3, by omega⟩ (hmem k)
    have hidx : (((⟨n - 3, by omega⟩ : Fin (n - 1)).1 : ℝ) + 1) = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 3 + 1 = n - 2)
    rwa [hidx] at hb
  have hdel_le : 2 * cfg.delta * cfg.eps < cfg.delta := by
    have h1 := mul_lt_mul_of_pos_left (eps_lt_quarter cfg)
      (mul_pos (by norm_num : (0 : ℝ) < 2) cfg.hdelta_pos)
    linarith only [h1, cfg.hdelta_pos]
  have hslp_mul : ∀ {a b : Fin (n - 2)}, a ≠ b →
      |planarSlope (d a) (d b) * (x - d a 0)| ≤ cfg.eps * (2 * cfg.delta) := fun {a b} hab ↦ by
    have ha0 := abs_lt.mp (hdb a).1
    have hx0 := abs_lt.mp hx
    have hdx : |x - d a 0| ≤ 2 * cfg.delta := by
      rw [abs_le]; exact ⟨by linarith only [ha0.2, hx0.1], by linarith only [ha0.1, hx0.2]⟩
    have hne : d a ≠ d b := fun h ↦ hab (hd.2.1.injective h)
    have hslp := (cfg.slope_bound ⟨n - 3, by omega⟩ (d a) (hmem a) (d b) (hmem b) hne).le
    rw [abs_mul]
    exact mul_le_mul hslp hdx (abs_nonneg _) cfg.heps_pos.le
  rw [gonUpperY_def]; dsimp only
  split_ifs with hx1 hx2
  · have hm := abs_le.mp (hslp_mul (a := ⟨1, by omega⟩) (b := ⟨0, by omega⟩) (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega))
    rw [planarSlope_comm] at hm
    have hd1 := (abs_lt.mp (hdb ⟨1, by omega⟩).2).2
    linarith only [hm.2, hd1, hdel_le]
  · have h1m : (⟨1, by omega⟩ : Fin (n - 2)) ≠ ⟨n - 4, by omega⟩ := fun h ↦
      hx1 (congrArg (fun k ↦ d k 0) h ▸ hx2)
    have hm := abs_le.mp (hslp_mul h1m)
    have hd1 := (abs_lt.mp (hdb ⟨1, by omega⟩).2).2
    linarith only [hm.2, hd1, hdel_le]
  · have hm := abs_le.mp (hslp_mul (a := ⟨n - 4, by omega⟩) (b := ⟨n - 3, by omega⟩) (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega))
    have hdm := (abs_lt.mp (hdb ⟨n - 4, by omega⟩).2).2
    linarith only [hm.2, hdm, hdel_le]

private lemma endpoint_of_cup_blocks {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hq_low : gonLowerY cfg (q 0) < q 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ n - 4)
    {seq : Fin (j + 2) → EuclideanSpace ℝ (Fin 2)} (hcup : IsCupSeq seq)
    (hrange : Set.range seq ⊆ insert q (cfg.blocks ⟨j, by have := cfg.hn; omega⟩ : Set _))
    {iq : Fin (j + 2)} (hiq : seq iq = q) :
    iq = 0 ∨ iq = Fin.last (j + 1) := by
  classical
  have hn := cfg.hn
  let i₁ : Fin (n - 1) := ⟨j, by omega⟩
  have hqD_union : q ∉ gonDisksUnion cfg := (mem_gonOuter_iff cfg).mp hqO |>.1
  have hnot_D : q ∉ gonDisk cfg i₁ := fun h ↦
    hqD_union ((mem_gonDisksUnion_iff cfg).mpr ⟨i₁, by dsimp [i₁]; omega, by dsimp [i₁]; omega, h⟩)
  by_contra hnot
  push Not at hnot
  have hiq_pos : 0 < iq.1 := Nat.pos_of_ne_zero (fun h ↦ hnot.1 (Fin.ext h))
  have hiq_lt : iq.1 < j + 1 :=
    lt_of_le_of_ne (by omega : iq.1 ≤ j + 1) (fun h ↦ hnot.2 (Fin.ext h))
  let seq' : Fin (j + 1) → EuclideanSpace ℝ (Fin 2) := seq ∘ iq.succAboveOrderEmb
  have hcup' : IsCupSeq seq' := hcup.comp_orderEmbedding iq.succAboveOrderEmb
  let C' : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image seq'
  have hC'_sub : (C' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cfg.blocks i₁ : Set _) := by
    rintro z hz
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    rcases hz with ⟨k, rfl⟩
    have hmem := hrange (Set.mem_range_self (iq.succAbove k))
    have hne : iq.succAbove k ≠ iq := iq.succAbove_ne k
    have hzne : seq (iq.succAbove k) ≠ q := fun h ↦ hne (hcup.injective (h.trans hiq.symm))
    exact (Set.mem_insert_iff.mp hmem).resolve_left hzne
  have hC'_card : C'.card = j + 1 := by
    rw [Finset.card_image_of_injective _ hcup'.injective, Finset.card_fin]
  have ha_mem : seq 0 ∈ C' := by
    have h0_mem : (0 : Fin (j + 2)) ∈ Set.range iq.succAboveOrderEmb := by
      rw [Fin.range_succAboveOrderEmb]
      exact fun h ↦ absurd h (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hiq_pos : (0 : Fin (j + 2)) < iq))
    rcases h0_mem with ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, congrArg seq hk⟩
  have hb_mem : seq (Fin.last (j + 1)) ∈ C' := by
    have hl_mem : Fin.last (j + 1) ∈ Set.range iq.succAboveOrderEmb := by
      rw [Fin.range_succAboveOrderEmb]
      exact fun h ↦ absurd h (Fin.ne_of_gt (Fin.mk_lt_mk.mpr hiq_lt : iq < Fin.last (j + 1)))
    rcases hl_mem with ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, congrArg seq hk⟩
  have ha_lt : seq 0 0 < q 0 := hiq ▸ hcup.1 (Fin.mk_lt_mk.mpr hiq_pos)
  have hq_lt_b : q 0 < seq (Fin.last (j + 1)) 0 := hiq ▸ hcup.1 (Fin.mk_lt_mk.mpr hiq_lt)
  by_cases hj2 : 2 ≤ j
  · have hC'_cup : IsCup C' := hcup'.isCup_image
    have hC_cup : IsCup (insert q C') := by
      have hins_eq : insert q C' = Finset.univ.image seq := by
        ext z
        simp only [Finset.mem_insert, C', Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨k, rfl⟩)
          exacts [⟨iq, hiq⟩, ⟨iq.succAbove k, rfl⟩]
        · rintro ⟨m, rfl⟩
          by_cases hm : m = iq
          · left; exact (congrArg seq hm).trans hiq
          · right
            have hmem : m ∈ Set.range iq.succAboveOrderEmb := by
              rw [Fin.range_succAboveOrderEmb]; exact hm
            rcases hmem with ⟨k, hk⟩
            exact ⟨k, congrArg seq hk⟩
      rw [hins_eq]; exact hcup.isCup_image
    have hdist := cfg.ext_in_ball i₁ C' hC'_sub (by omega) (Or.inl hC'_cup) q
      ⟨seq 0, ha_mem, ha_lt⟩ ⟨seq (Fin.last (j + 1)), hb_mem, hq_lt_b⟩ (Or.inl hC_cup)
    exact hnot_D ((mem_gonDisk_iff cfg i₁).mpr (lt_trans hdist cfg.hdelta_lt))
  · have hj_eq : j = 1 := by omega
    subst hj_eq
    let a := seq 0
    let b := seq (Fin.last 2)
    have ha_b : a ∈ cfg.blocks i₁ := hC'_sub ha_mem
    have hb_b : b ∈ cfg.blocks i₁ := hC'_sub hb_mem
    have hab_ne : a ≠ b := hcup.injective.ne (by decide)
    have hbelow : StrictBelowLine a b q :=
      hiq ▸ hcup.strictBelowLine_between (Fin.mk_lt_mk.mpr hiq_pos) (Fin.mk_lt_mk.mpr hiq_lt)
    have ha_del := block_coord_bounds_delta cfg i₁ ha_b
    have hb_del := block_coord_bounds_delta cfg i₁ hb_b
    dsimp [i₁] at ha_del hb_del; norm_num at ha_del hb_del
    have hq0_del : |q 0 - 2| < cfg.delta := by
      have ha0 := abs_lt.mp ha_del.1; have hb0 := abs_lt.mp hb_del.1
      rw [abs_lt]; exact ⟨by linarith only [ha0.1, ha_lt], by linarith only [hb0.2, hq_lt_b]⟩
    have hq1_up : q 1 < 4 + 2 * cfg.delta := by
      have hline := (strictBelowLine_iff.mp hbelow).2
      have hslp_b := abs_lt.mp (cfg.slope_bound i₁ a ha_b b hb_b hab_ne)
      have ha0 := abs_lt.mp ha_del.1; have hq0 := abs_lt.mp hq0_del
      have ha1 := (abs_lt.mp ha_del.2).2
      have hdx : 0 < q 0 - a 0 := sub_pos.mpr ha_lt
      have hdx2 : q 0 - a 0 ≤ 2 * cfg.delta := by linarith only [ha0.1, hq0.2]
      have heps4 := eps_lt_quarter cfg
      have hmul : |planarSlope a b * (q 0 - a 0)| ≤ cfg.eps * (2 * cfg.delta) := by
        rw [abs_mul, abs_of_pos hdx]
        exact mul_le_mul (abs_le.mpr ⟨hslp_b.1.le, hslp_b.2.le⟩) hdx2 hdx.le cfg.heps_pos.le
      have hdel_le : 2 * cfg.delta * cfg.eps < cfg.delta := by
        have h1 := mul_lt_mul_of_pos_left heps4 (mul_pos (by norm_num : (0 : ℝ) < 2) cfg.hdelta_pos)
        linarith only [h1, cfg.hdelta_pos]
      linarith only [hline, ha1, (abs_le.mp hmul).2, hdel_le]
    have hlow_b : 4 - 2 * cfg.delta < gonLowerY cfg (q 0) := bound_lt_gonLowerY_near cfg hq0_del
    have hdel_eps : 4 * cfg.delta ≤ cfg.eps := by
      have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have h4_le : (4 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith only [hn5]
      have hmul := mul_le_mul_of_nonneg_right h4_le cfg.hdelta_pos.le
      linarith only [hmul, cfg.hdelta_small]
    have hq1_del : |q 1 - 4| < cfg.eps / 2 := by
      rw [abs_lt]; constructor <;> linarith only [hlow_b, hq_low, hq1_up, hdel_eps]
    have hdist_lt : dist q (gonCenter i₁) < cfg.eps := by
      have hle := dist_le_abs_sub_add' q (gonCenter i₁)
      have hc0 : gonCenter (n := n) i₁ 0 = 2 := by
        dsimp [i₁]; rw [gonCenter_apply_zero]; norm_num
      have hc1 : gonCenter (n := n) i₁ 1 = 4 := by
        dsimp [i₁]; rw [gonCenter_apply_one]; norm_num
      rw [hc0, hc1] at hle
      linarith only [hle, hq0_del, hq1_del, hdel_eps, cfg.hdelta_pos]
    exact hnot_D ((mem_gonDisk_iff cfg i₁).mpr hdist_lt)

private lemma endpoint_of_cap_blocks {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hq_up : q 1 < gonUpperY cfg (q 0))
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ n - 4)
    {seq : Fin (n - (j + 1)) → EuclideanSpace ℝ (Fin 2)} (hcap : IsCapSeq seq)
    (hrange : Set.range seq ⊆ insert q (cfg.blocks ⟨j + 1, by have := cfg.hn; omega⟩ : Set _))
    {iq : Fin (n - (j + 1))} (hiq : seq iq = q) :
    iq.1 = 0 ∨ iq.1 = n - (j + 1) - 1 := by
  classical
  have hn := cfg.hn
  let i₂ : Fin (n - 1) := ⟨j + 1, by omega⟩
  have hqD_union : q ∉ gonDisksUnion cfg := (mem_gonOuter_iff cfg).mp hqO |>.1
  have hnot_D : q ∉ gonDisk cfg i₂ := fun h ↦
    hqD_union ((mem_gonDisksUnion_iff cfg).mpr ⟨i₂, by dsimp [i₂]; omega, by dsimp [i₂]; omega, h⟩)
  by_contra hnot
  push Not at hnot
  have hiq_pos : 0 < iq.1 := Nat.pos_of_ne_zero hnot.1
  have hiq_lt : iq.1 < n - (j + 1) - 1 :=
    lt_of_le_of_ne (by omega : iq.1 ≤ n - (j + 1) - 1) hnot.2
  let l₂ : ℕ := n - (j + 1) - 1
  have hl₂ : n - (j + 1) = l₂ + 1 := by omega
  let iq' : Fin (l₂ + 1) := ⟨iq.1, by omega⟩
  let seq0 : Fin (l₂ + 1) → EuclideanSpace ℝ (Fin 2) := fun k ↦ seq ⟨k.1, by omega⟩
  have hcap0 : IsCapSeq seq0 :=
    ⟨fun a b hab ↦ hcap.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)),
      fun m hm ↦ hcap.2 m (by omega)⟩
  let seq' : Fin l₂ → EuclideanSpace ℝ (Fin 2) := seq0 ∘ iq'.succAboveOrderEmb
  have hcap' : IsCapSeq seq' := hcap0.comp_orderEmbedding iq'.succAboveOrderEmb
  let C' : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image seq'
  have hC'_sub : (C' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cfg.blocks i₂ : Set _) := by
    rintro z hz
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    rcases hz with ⟨k, rfl⟩
    have hmem := hrange (Set.mem_range_self ⟨(iq'.succAbove k).1, by omega⟩)
    have hne : iq'.succAbove k ≠ iq' := iq'.succAbove_ne k
    have hne' : (⟨(iq'.succAbove k).1, by omega⟩ : Fin (n - (j + 1))) ≠ iq := fun h ↦ by
      have hv : (iq'.succAbove k).1 = iq.1 := congrArg Fin.val h
      exact hne (Fin.ext hv)
    have hzne : seq0 (iq'.succAbove k) ≠ q := fun h ↦ hne' (hcap.injective (h.trans hiq.symm))
    exact (Set.mem_insert_iff.mp hmem).resolve_left hzne
  have hC'_card : C'.card = l₂ := by
    rw [Finset.card_image_of_injective _ hcap'.injective, Finset.card_fin]
  have ha_mem : seq ⟨0, by omega⟩ ∈ C' := by
    have h0_mem : (0 : Fin (l₂ + 1)) ∈ Set.range iq'.succAboveOrderEmb := by
      rw [Fin.range_succAboveOrderEmb]
      exact fun h ↦ absurd h (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hiq_pos : (0 : Fin (l₂ + 1)) < iq'))
    rcases h0_mem with ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, congrArg seq0 hk⟩
  have hb_mem : seq ⟨l₂, by omega⟩ ∈ C' := by
    have hl_mem : Fin.last l₂ ∈ Set.range iq'.succAboveOrderEmb := by
      rw [Fin.range_succAboveOrderEmb]
      exact fun h ↦ absurd h (Fin.ne_of_gt (Fin.mk_lt_mk.mpr hiq_lt : iq' < Fin.last l₂))
    rcases hl_mem with ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, congrArg seq0 hk⟩
  have ha_lt : seq ⟨0, by omega⟩ 0 < q 0 := hiq ▸ hcap.1 (Fin.mk_lt_mk.mpr hiq_pos)
  have hq_lt_b : q 0 < seq ⟨l₂, by omega⟩ 0 := hiq ▸ hcap.1 (Fin.mk_lt_mk.mpr hiq_lt)
  by_cases hj5 : j ≤ n - 5
  · have hC'_cap : IsCap C' := hcap'.isCap_image
    have hC_cap : IsCap (insert q C') := by
      have hins_eq : insert q C' = Finset.univ.image seq0 := by
        ext z
        simp only [Finset.mem_insert, C', Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨k, rfl⟩)
          exacts [⟨iq', hiq⟩, ⟨iq'.succAbove k, rfl⟩]
        · rintro ⟨m, rfl⟩
          by_cases hm : m = iq'
          · left; exact (congrArg seq0 hm).trans hiq
          · right
            have hmem : m ∈ Set.range iq'.succAboveOrderEmb := by
              rw [Fin.range_succAboveOrderEmb]; exact hm
            rcases hmem with ⟨k, hk⟩
            exact ⟨k, congrArg seq0 hk⟩
      rw [hins_eq]; exact hcap0.isCap_image
    have hdist := cfg.ext_in_ball i₂ C' hC'_sub (by omega) (Or.inr hC'_cap) q
      ⟨seq ⟨0, by omega⟩, ha_mem, ha_lt⟩ ⟨seq ⟨l₂, by omega⟩, hb_mem, hq_lt_b⟩ (Or.inr hC_cap)
    exact hnot_D ((mem_gonDisk_iff cfg i₂).mpr (lt_trans hdist cfg.hdelta_lt))
  · have hj_eq : j = n - 4 := by omega
    let a := seq ⟨0, by omega⟩
    let b := seq ⟨l₂, by omega⟩
    have ha_b : a ∈ cfg.blocks i₂ := hC'_sub ha_mem
    have hb_b : b ∈ cfg.blocks i₂ := hC'_sub hb_mem
    have hab_ne : a ≠ b := hcap.injective.ne (by
      intro h; have := congrArg Fin.val h; dsimp [l₂] at this; omega)
    have habove : StrictAboveLine a b q :=
      hiq ▸ hcap.strictAboveLine_between (Fin.mk_lt_mk.mpr hiq_pos) (Fin.mk_lt_mk.mpr hiq_lt)
    have ha_del := block_coord_bounds_delta cfg i₂ ha_b
    have hb_del := block_coord_bounds_delta cfg i₂ hb_b
    have hidx : (i₂.1 : ℝ) + 1 = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [i₂]; omega : i₂.1 + 1 = n - 2)
    rw [hidx] at ha_del hb_del
    have hq0_del : |q 0 - ((n - 2 : ℕ) : ℝ)| < cfg.delta := by
      have ha0 := abs_lt.mp ha_del.1; have hb0 := abs_lt.mp hb_del.1
      rw [abs_lt]; exact ⟨by linarith only [ha0.1, ha_lt], by linarith only [hb0.2, hq_lt_b]⟩
    have hq1_low : ((n - 2 : ℕ) : ℝ) ^ 2 - 2 * cfg.delta < q 1 := by
      have hline := (strictAboveLine_iff.mp habove).2
      have hslp_b := abs_lt.mp (cfg.slope_bound i₂ a ha_b b hb_b hab_ne)
      have ha0 := abs_lt.mp ha_del.1; have hq0 := abs_lt.mp hq0_del
      have ha1 := (abs_lt.mp ha_del.2).1
      have hdx : 0 < q 0 - a 0 := sub_pos.mpr ha_lt
      have hdx2 : q 0 - a 0 ≤ 2 * cfg.delta := by linarith only [ha0.1, hq0.2]
      have heps4 := eps_lt_quarter cfg
      have hmul : |planarSlope a b * (q 0 - a 0)| ≤ cfg.eps * (2 * cfg.delta) := by
        rw [abs_mul, abs_of_pos hdx]
        exact mul_le_mul (abs_le.mpr ⟨hslp_b.1.le, hslp_b.2.le⟩) hdx2 hdx.le cfg.heps_pos.le
      have hdel_le : 2 * cfg.delta * cfg.eps < cfg.delta := by
        have h1 := mul_lt_mul_of_pos_left heps4 (mul_pos (by norm_num : (0 : ℝ) < 2) cfg.hdelta_pos)
        linarith only [h1, cfg.hdelta_pos]
      linarith only [hline, ha1, (abs_le.mp hmul).1, hdel_le]
    have hup_b : gonUpperY cfg (q 0) < ((n - 2 : ℕ) : ℝ) ^ 2 + 2 * cfg.delta :=
      gonUpperY_lt_bound_near cfg hq0_del
    have hdel_eps : 4 * cfg.delta ≤ cfg.eps := by
      have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have h4_le : (4 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith only [hn5]
      have hmul := mul_le_mul_of_nonneg_right h4_le cfg.hdelta_pos.le
      linarith only [hmul, cfg.hdelta_small]
    have hq1_del : |q 1 - ((n - 2 : ℕ) : ℝ) ^ 2| < cfg.eps / 2 := by
      rw [abs_lt]; constructor <;> linarith only [hq1_low, hq_up, hup_b, hdel_eps]
    have hdist_lt : dist q (gonCenter i₂) < cfg.eps := by
      have hle := dist_le_abs_sub_add' q (gonCenter i₂)
      have hc0 : gonCenter (n := n) i₂ 0 = ((n - 2 : ℕ) : ℝ) := by
        rw [gonCenter_apply_zero]; exact_mod_cast (by dsimp [i₂]; omega : i₂.1 + 1 = n - 2)
      have hc1 : gonCenter (n := n) i₂ 1 = ((n - 2 : ℕ) : ℝ) ^ 2 := by
        rw [gonCenter_apply_one]
        have h1 : ((i₂.1 + 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [i₂]; omega : i₂.1 + 1 = n - 2)
        rw [h1]
      rw [hc0, hc1] at hle
      linarith only [hle, hq0_del, hq1_del, hdel_eps, cfg.hdelta_pos]
    exact hnot_D ((mem_gonDisk_iff cfg i₂).mpr hdist_lt)

private lemma mem_convexHull_of_above_and_below {n : ℕ} (cfg : GonConfig n)
    {j : ℕ} (hj4 : j ≤ n - 4)
    {q a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : a₁ ∈ cfg.blocks ⟨j, by have := cfg.hn; omega⟩)
    (ha₂ : a₂ ∈ cfg.blocks ⟨j, by have := cfg.hn; omega⟩)
    (hb₁ : b₁ ∈ cfg.blocks ⟨j + 1, by have := cfg.hn; omega⟩)
    (hb₂ : b₂ ∈ cfg.blocks ⟨j + 1, by have := cfg.hn; omega⟩)
    (ha₁q : a₁ 0 < q 0) (hqb₁ : q 0 < b₁ 0)
    (ha₂q : a₂ 0 < q 0) (hqb₂ : q 0 < b₂ 0)
    (hab₁ : StrictAboveLine a₁ b₁ q) (hab₂ : StrictBelowLine a₂ b₂ q) :
    q ∈ convexHull ℝ
      ((cfg.blocks ⟨j, by have := cfg.hn; omega⟩ : Set _) ∪
        (cfg.blocks ⟨j + 1, by have := cfg.hn; omega⟩ : Set _)) := by
  have hn := cfg.hn
  let i₁ : Fin (n - 1) := ⟨j, by omega⟩
  let i₂ : Fin (n - 1) := ⟨j + 1, by omega⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (cfg.blocks i₁ : Set _) ∪ (cfg.blocks i₂ : Set _)
  have ht₁_pos : 0 < b₁ 0 - a₁ 0 := sub_pos.mpr (ha₁q.trans hqb₁)
  let t₁ : ℝ := (q 0 - a₁ 0) / (b₁ 0 - a₁ 0)
  have ht₁_bounds : 0 ≤ t₁ ∧ t₁ ≤ 1 := by
    dsimp [t₁]; constructor
    · exact div_nonneg (sub_pos.mpr ha₁q).le ht₁_pos.le
    · rw [div_le_one ht₁_pos]; linarith only [hqb₁]
  let y₁ : EuclideanSpace ℝ (Fin 2) := (1 - t₁) • a₁ + t₁ • b₁
  have hy₁_mem : y₁ ∈ convexHull ℝ S := by
    have hy_seg : y₁ ∈ segment ℝ a₁ b₁ := ⟨1 - t₁, t₁, sub_nonneg.mpr ht₁_bounds.2,
      ht₁_bounds.1, sub_add_cancel 1 t₁, rfl⟩
    exact (convex_convexHull ℝ S).segment_subset
      (subset_convexHull ℝ S (Or.inl ha₁)) (subset_convexHull ℝ S (Or.inr hb₁)) hy_seg
  have hy₁_0 : y₁ 0 = q 0 := by
    simp only [y₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁]
    field_simp [ht₁_pos.ne']; ring
  have hy₁_1 : y₁ 1 < q 1 := by
    have hlt := (strictAboveLine_iff.mp hab₁).2
    have heq : y₁ 1 = a₁ 1 + planarSlope a₁ b₁ * (q 0 - a₁ 0) := by
      simp only [y₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, planarSlope_def]
      field_simp [ht₁_pos.ne']; ring
    linarith only [hlt, heq]
  have ht₂_pos : 0 < b₂ 0 - a₂ 0 := sub_pos.mpr (ha₂q.trans hqb₂)
  let t₂ : ℝ := (q 0 - a₂ 0) / (b₂ 0 - a₂ 0)
  have ht₂_bounds : 0 ≤ t₂ ∧ t₂ ≤ 1 := by
    dsimp [t₂]; constructor
    · exact div_nonneg (sub_pos.mpr ha₂q).le ht₂_pos.le
    · rw [div_le_one ht₂_pos]; linarith only [hqb₂]
  let y₂ : EuclideanSpace ℝ (Fin 2) := (1 - t₂) • a₂ + t₂ • b₂
  have hy₂_mem : y₂ ∈ convexHull ℝ S := by
    have hy_seg : y₂ ∈ segment ℝ a₂ b₂ := ⟨1 - t₂, t₂, sub_nonneg.mpr ht₂_bounds.2,
      ht₂_bounds.1, sub_add_cancel 1 t₂, rfl⟩
    exact (convex_convexHull ℝ S).segment_subset
      (subset_convexHull ℝ S (Or.inl ha₂)) (subset_convexHull ℝ S (Or.inr hb₂)) hy_seg
  have hy₂_0 : y₂ 0 = q 0 := by
    simp only [y₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₂]
    field_simp [ht₂_pos.ne']; ring
  have hy₂_1 : q 1 < y₂ 1 := by
    have hlt := (strictBelowLine_iff.mp hab₂).2
    have heq : y₂ 1 = a₂ 1 + planarSlope a₂ b₂ * (q 0 - a₂ 0) := by
      simp only [y₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₂, planarSlope_def]
      field_simp [ht₂_pos.ne']; ring
    linarith only [hlt, heq]
  have hs_pos : 0 < y₂ 1 - y₁ 1 := sub_pos.mpr (hy₁_1.trans hy₂_1)
  let s : ℝ := (q 1 - y₁ 1) / (y₂ 1 - y₁ 1)
  have hs_bounds : 0 ≤ s ∧ s ≤ 1 := by
    dsimp [s]; constructor
    · exact div_nonneg (sub_pos.mpr hy₁_1).le hs_pos.le
    · rw [div_le_one hs_pos]; linarith only [hy₂_1]
  have hq_eq : (1 - s) • y₁ + s • y₂ = q := by
    apply ext_fin_two.mpr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · rw [hy₁_0, hy₂_0]; ring
    · dsimp [s]; field_simp [hs_pos.ne']; ring
  exact (convex_convexHull ℝ S).segment_subset hy₁_mem hy₂_mem
    ⟨1 - s, s, sub_nonneg.mpr hs_bounds.2, hs_bounds.1, sub_add_cancel 1 s, hq_eq⟩

private lemma isGoodPoint_insert_cupCap_union {n k₁ k₂ : ℕ} (cfg : GonConfig n)
    {i₁ i₂ : Fin (n - 1)} (hi12 : i₁ < i₂)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion)
    {pseq : Fin k₁ → EuclideanSpace ℝ (Fin 2)} {qseq : Fin k₂ → EuclideanSpace ℝ (Fin 2)}
    (hp_inj : Function.Injective pseq) (hq_inj : Function.Injective qseq)
    (hp_mem : ∀ r, pseq r ∈ cfg.blocks i₁) (hq_mem : ∀ s, qseq s ∈ cfg.blocks i₂)
    (hcard : 1 + k₁ + k₂ = n)
    (hconv : IsInPlanarConvexPosition (insert q (Set.range pseq ∪ Set.range qseq))) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
    insert q (Finset.univ.image pseq ∪ Finset.univ.image qseq)
  have hG_coe : (G : Set (EuclideanSpace ℝ (Fin 2))) =
      insert q (Set.range pseq ∪ Set.range qseq) := by
    ext z; simp [G]
  have hdisj : Disjoint (Finset.univ.image pseq) (Finset.univ.image qseq) := by
    rw [Finset.disjoint_left]
    intro z hzp hzq
    rcases Finset.mem_image.mp hzp with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hzq with ⟨v, _, hv⟩
    exact (cfg.height_hierarchy.1 hi12 (pseq u) (hp_mem u) (qseq v) (hq_mem v)).ne
      (congrArg (· 0) hv).symm
  have hq_not_pq : q ∉ Finset.univ.image pseq ∪ Finset.univ.image qseq := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, _, hu⟩
      exact hqP (hu ▸ mem_blocksUnion_of_block cfg (hp_mem u))
    · rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
      exact hqP (hv ▸ mem_blocksUnion_of_block cfg (hq_mem v))
  have hG_card : G.card = n := by
    rw [Finset.card_insert_of_notMem hq_not_pq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hp_inj, Finset.card_image_of_injective _ hq_inj,
      Finset.card_fin, Finset.card_fin]
    omega
  refine isGoodPoint_iff.mpr ⟨G, Finset.mem_insert_self _ _, ?_, hG_card, hG_coe ▸ hconv⟩
  intro z hz
  rcases Finset.mem_coe.mp hz |> Finset.mem_insert.mp with rfl | h1
  · exact Set.mem_insert _ _
  · rcases Finset.mem_union.mp h1 with hp | hq'
    · rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩
      exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hp_mem u))
    · rcases Finset.mem_image.mp hq' with ⟨v, _, rfl⟩
      exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hq_mem v))

private lemma isGoodPoint_cupCap_union {n k₁ k₂ : ℕ} (cfg : GonConfig n)
    {q : EuclideanSpace ℝ (Fin 2)}
    {pseq : Fin k₁ → EuclideanSpace ℝ (Fin 2)} {qseq : Fin k₂ → EuclideanSpace ℝ (Fin 2)}
    (hp_inj : Function.Injective pseq) (hq_inj : Function.Injective qseq)
    (hsep : ∀ r s, pseq r 0 ≠ qseq s 0)
    (hp_mem : ∀ r, (pseq r : EuclideanSpace ℝ (Fin 2)) ∈ insert q (cfg.blocksUnion : Set _))
    (hq_mem : ∀ s, (qseq s : EuclideanSpace ℝ (Fin 2)) ∈ insert q (cfg.blocksUnion : Set _))
    (hq_in : q ∈ Set.range pseq ∪ Set.range qseq) (hcard : k₁ + k₂ = n)
    (hconv : IsInPlanarConvexPosition (Set.range pseq ∪ Set.range qseq)) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.image pseq ∪ Finset.univ.image qseq
  have hG_coe : (G : Set (EuclideanSpace ℝ (Fin 2))) = Set.range pseq ∪ Set.range qseq := by
    ext z; simp [G]
  have hq_G : q ∈ G := by
    rw [← Finset.mem_coe, hG_coe]; exact hq_in
  have hdisj : Disjoint (Finset.univ.image pseq) (Finset.univ.image qseq) := by
    rw [Finset.disjoint_left]
    intro z hzp hzq
    rcases Finset.mem_image.mp hzp with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hzq with ⟨v, _, hv⟩
    exact hsep u v (congrArg (· 0) hv).symm
  have hG_card : G.card = n := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hp_inj, Finset.card_image_of_injective _ hq_inj,
      Finset.card_fin, Finset.card_fin]
    exact hcard
  refine isGoodPoint_iff.mpr ⟨G, hq_G, ?_, hG_card, hG_coe ▸ hconv⟩
  intro z hz
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hp | hq'
  · rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩; exact hp_mem u
  · rcases Finset.mem_image.mp hq' with ⟨v, _, rfl⟩; exact hq_mem v

/-- Every generic point in `gonOuterMiddle cfg` ($\mathbf{O}_{L} \cup \mathbf{O}_{R}$) is good
(`main.tex:1105-1119`). -/
theorem exists_good_outer_middle {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqM : q ∈ gonOuterMiddle cfg)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn
  rcases (mem_gonOuterMiddle_iff cfg).mp hqM with ⟨hqO, hq_low, hq_up⟩
  have hqD_union : q ∉ gonDisksUnion cfg := (mem_gonOuter_iff cfg).mp hqO |>.1
  have hqT_union : q ∉ gonTubesUnion cfg := (mem_gonOuter_iff cfg).mp hqO |>.2
  have hnot_cap1 := not_hasCap_blocks_one cfg hqP hqO hq_low hqgen
  have hnot_cup_last := not_hasCup_blocks_last cfg hqP hqO hq_up hqgen
  have hsat_ins : ∀ i : Fin (n - 1),
      HasCup (insert q (cfg.blocks i : Set _)) (i.1 + 2) ∨
        HasCap (insert q (cfg.blocks i : Set _)) (n - i.1) := fun i ↦ by
    have hsat := (cfg.sat_angle i).isCupCapSaturated (by positivity)
    have hq_bi : q ∉ cfg.blocks i := fun h ↦ hqP (mem_blocksUnion_of_block cfg h)
    have hgen_bi : IsPlanarGeneric (insert q (cfg.blocks i : Set _)) :=
      (isGenericWithRespectTo_iff.mp hqgen).subset
        (Set.insert_subset_insert (fun z hz ↦ mem_blocksUnion_of_block cfg hz))
    exact hsat.hasCup_or_hasCap_insert hq_bi hgen_bi
  have hcap_last : HasCap (insert q (cfg.blocks ⟨n - 3, by omega⟩ : Set _)) (n - (n - 3)) := by
    have hs := hsat_ins ⟨n - 3, by omega⟩
    dsimp only at hs
    rw [show n - 3 + 2 = n - 1 by omega] at hs
    exact hs.resolve_left hnot_cup_last
  let P_cap : ℕ → Prop := fun k ↦
    1 ≤ k ∧ ∃ hk : k < n - 1, HasCap (insert q (cfg.blocks ⟨k, hk⟩ : Set _)) (n - k)
  have hex_cap : ∃ k : ℕ, P_cap k := ⟨n - 3, by omega, by omega, hcap_last⟩
  let m : ℕ := Nat.find hex_cap
  have hm_spec : P_cap m := Nat.find_spec hex_cap
  have hm_le : m ≤ n - 3 := Nat.find_le (p := P_cap) ⟨by omega, by omega, hcap_last⟩
  have hm_ne_1 : m ≠ 1 := by
    intro hm1
    rcases hm_spec.2 with ⟨hm_lt, hm_cap⟩
    have heq : (⟨m, hm_lt⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := Fin.ext hm1
    rw [heq, hm1] at hm_cap
    exact hnot_cap1 hm_cap
  have hm2 : 2 ≤ m := by omega
  let j : ℕ := m - 1
  have hj1 : 1 ≤ j := by omega
  have hj4 : j ≤ n - 4 := by omega
  have hj_not_cap : ¬ HasCap (insert q (cfg.blocks ⟨j, by omega⟩ : Set _)) (n - j) := fun hc ↦
    Nat.find_min hex_cap (by omega : j < m) ⟨hj1, by omega, hc⟩
  have hj_cup : HasCup (insert q (cfg.blocks ⟨j, by omega⟩ : Set _)) (j + 2) :=
    (hsat_ins ⟨j, by omega⟩).resolve_right hj_not_cap
  have hj1_cap : HasCap (insert q (cfg.blocks ⟨j + 1, by omega⟩ : Set _)) (n - (j + 1)) := by
    rcases hm_spec.2 with ⟨hm_lt, hm_cap⟩
    have heq : (⟨m, hm_lt⟩ : Fin (n - 1)) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [heq, show m = j + 1 by omega] at hm_cap
    exact hm_cap
  let i₁ : Fin (n - 1) := ⟨j, by omega⟩
  let i₂ : Fin (n - 1) := ⟨j + 1, by omega⟩
  obtain ⟨Cm, hCm_sub, hCm_card, hCm_cup⟩ := hasCup_iff.mp hj_cup
  obtain ⟨Cp, hCp_sub, hCp_card, hCp_cap⟩ := hasCap_iff.mp hj1_cap
  have hqm_in : q ∈ Cm := by
    by_contra hnot
    have hsub : (Cm : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cfg.blocks i₁ : Set _) :=
      fun z hz ↦ (Set.mem_insert_iff.mp (hCm_sub hz)).resolve_left fun h ↦ hnot (h ▸ hz)
    exact ((cfg.sat_angle i₁).isCupCapSaturated (by positivity)).isCupCapFree.1
      ⟨Cm, hsub, hCm_card, hCm_cup⟩
  have hqp_in : q ∈ Cp := by
    by_contra hnot
    have hsub : (Cp : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (cfg.blocks i₂ : Set _) :=
      fun z hz ↦ (Set.mem_insert_iff.mp (hCp_sub hz)).resolve_left fun h ↦ hnot (h ▸ hz)
    exact ((cfg.sat_angle i₂).isCupCapSaturated (by positivity)).isCupCapFree.2
      ⟨Cp, hsub, hCp_card, hCp_cap⟩
  obtain ⟨sm0, hsm0_range, hsm0_cup⟩ := isCup_iff.mp hCm_cup
  obtain ⟨sp0, hsp0_range, hsp0_cap⟩ := isCap_iff.mp hCp_cap
  let sm : Fin (j + 2) → EuclideanSpace ℝ (Fin 2) := fun k ↦ sm0 ⟨k.1, by omega⟩
  let l₂ : ℕ := n - (j + 1) - 1
  have hl₂_ge : 2 ≤ l₂ := by dsimp [l₂]; omega
  let sp : Fin (l₂ + 1) → EuclideanSpace ℝ (Fin 2) := fun k ↦ sp0 ⟨k.1, by omega⟩
  have hsm_cup : IsCupSeq sm :=
    ⟨fun a b hab ↦ hsm0_cup.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)),
      fun m hm ↦ hsm0_cup.2 m (by omega)⟩
  have hsp_cap : IsCapSeq sp :=
    ⟨fun a b hab ↦ hsp0_cap.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)),
      fun m hm ↦ hsp0_cap.2 m (by omega)⟩
  have hsm_range : Set.range sm = (Cm : Set _) := by
    rw [← hsm0_range]; ext z; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩⟩
  have hsp_range : Set.range sp = (Cp : Set _) := by
    rw [← hsp0_range]; ext z; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩⟩
  obtain ⟨iqm, hiqm⟩ : q ∈ Set.range sm := hsm_range.symm ▸ hqm_in
  obtain ⟨iqp, hiqp⟩ : q ∈ Set.range sp := hsp_range.symm ▸ hqp_in
  have hm_end := endpoint_of_cup_blocks cfg hqP hqO hq_low hj1 hj4 hsm_cup
    (hsm_range ▸ hCm_sub) hiqm
  have hp_end := endpoint_of_cap_blocks cfg hqP hqO hq_up hj1 hj4
    (seq := fun k ↦ sp ⟨k.1, by omega⟩)
    ⟨fun a b hab ↦ hsp_cap.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)),
      fun m hm ↦ hsp_cap.2 m (by omega)⟩
    (by
      have hr : Set.range (fun k : Fin (n - (j + 1)) ↦ sp ⟨k.1, by omega⟩) = Set.range sp := by
        ext z; simp only [Set.mem_range]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩⟩
      rw [hr, hsp_range]; exact hCp_sub)
    (iq := ⟨iqp.1, by omega⟩) hiqp
  have hp_end' : iqp = 0 ∨ iqp = Fin.last l₂ := by
    rcases hp_end with h0 | hl
    · left; exact Fin.ext h0
    · right; exact Fin.ext hl
  have hh := cfg.height_hierarchy
  have hi12 : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  have hp_mem : ∀ k : Fin (j + 2), k ≠ iqm → sm k ∈ cfg.blocks i₁ := fun k hk ↦ by
    have h1 := hCm_sub (hsm_range ▸ Set.mem_range_self k)
    have hne : sm k ≠ q := fun h ↦ hk (hsm_cup.injective (h.trans hiqm.symm))
    exact (Set.mem_insert_iff.mp h1).resolve_left hne
  have hq_mem : ∀ k : Fin (l₂ + 1), k ≠ iqp → sp k ∈ cfg.blocks i₂ := fun k hk ↦ by
    have h1 := hCp_sub (hsp_range ▸ Set.mem_range_self k)
    have hne : sp k ≠ q := fun h ↦ hk (hsp_cap.injective (h.trans hiqp.symm))
    exact (Set.mem_insert_iff.mp h1).resolve_left hne
  rcases hm_end with hiqm0 | hiqml <;> rcases hp_end' with hiqp0 | hiqpl
  · have hiqm' : sm 0 = q := by rw [← hiqm0]; exact hiqm
    have hiqp' : sp 0 = q := by rw [← hiqp0]; exact hiqp
    let pseq : Fin (j + 1) → EuclideanSpace ℝ (Fin 2) := Fin.tail sm
    let qseq : Fin l₂ → EuclideanSpace ℝ (Fin 2) := Fin.tail sp
    have hpseq_mem : ∀ r : Fin (j + 1), pseq r ∈ cfg.blocks i₁ := fun r ↦
      hp_mem r.succ (by rw [hiqm0]; exact Fin.succ_ne_zero r)
    have hqseq_mem : ∀ s : Fin l₂, qseq s ∈ cfg.blocks i₂ := fun s ↦
      hq_mem s.succ (by rw [hiqp0]; exact Fin.succ_ne_zero s)
    have hpseq_cup : IsCupSeq pseq :=
      ⟨fun a b hab ↦ hsm_cup.1 (Fin.succ_lt_succ_iff.mpr hab),
        fun m hm ↦ hsm_cup.2 (m + 1) (by omega)⟩
    have hqseq_cap : IsCapSeq qseq :=
      ⟨fun a b hab ↦ hsp_cap.1 (Fin.succ_lt_succ_iff.mpr hab),
        fun m hm ↦ hsp_cap.2 (m + 1) (by omega)⟩
    have hpoly := isStrictlyPosConvex_separatedCupCapPolygon (by omega : 2 ≤ j + 1) hl₂_ge
      hpseq_cup hqseq_cap
      (fun u v huv r ↦ hh.2.1 hi12 (pseq u) (hpseq_mem u) (pseq v) (hpseq_mem v)
        (hpseq_cup.injective.ne huv.ne) (qseq r) (hqseq_mem r))
      (fun u v huv r ↦ hh.2.2.1 hi12 (qseq u) (hqseq_mem u) (qseq v) (hqseq_mem v)
        (hqseq_cap.injective.ne huv.ne) (pseq r) (hpseq_mem r))
      (fun u v ↦ (hh.1 hi12 (pseq u) (hpseq_mem u) (qseq v) (hqseq_mem v)).ne)
    have hpqlast : pseq ⟨j + 1 - 1, by omega⟩ 0 ≠ qseq ⟨l₂ - 1, by omega⟩ 0 :=
      (hh.1 hi12 _ (hpseq_mem _) _ (hqseq_mem _)).ne
    have hcons_p : Fin.cons q pseq = sm := by
      funext k; refine Fin.cases (by simp [hiqm']) (fun _ ↦ rfl) k
    have hcons_q : Fin.cons q qseq = sp := by
      funext k; refine Fin.cases (by simp [hiqp']) (fun _ ↦ rfl) k
    have hconv := isInPlanarConvexPosition_cupCap_common_left (by omega : 2 ≤ j + 1) hl₂_ge hpoly
      hpqlast (by rw [hcons_p]; exact hsm_cup) (by rw [hcons_q]; exact hsp_cap)
    exact isGoodPoint_insert_cupCap_union cfg hi12 hqP hpseq_cup.injective hqseq_cap.injective
      hpseq_mem hqseq_mem (by dsimp [l₂]; omega) hconv
  · have hiqm' : sm 0 = q := by rw [← hiqm0]; exact hiqm
    have hiqp' : sp (Fin.last l₂) = q := by rw [← hiqpl]; exact hiqp
    have hk1 : (0 : Fin (j + 2)) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
    have hk0 : (⟨0, by omega⟩ : Fin (l₂ + 1)) < Fin.last l₂ :=
      Fin.lt_def.mpr (by dsimp [Fin.last, l₂]; omega)
    have h1 : q 0 < sm ⟨1, by omega⟩ 0 := by
      have h := hsm_cup.1 hk1; dsimp only at h; rwa [hiqm'] at h
    have h2 : sp ⟨0, by omega⟩ 0 < q 0 := by
      have h := hsp_cap.1 hk0; dsimp only at h; rwa [hiqp'] at h
    have hsm1_mem : sm ⟨1, by omega⟩ ∈ cfg.blocks i₁ :=
      hp_mem _ (by rw [hiqm0]; exact hk1.ne')
    have hsp0_mem : sp ⟨0, by omega⟩ ∈ cfg.blocks i₂ :=
      hq_mem _ (by rw [hiqpl]; exact hk0.ne)
    have h12 := hh.1 hi12 _ hsm1_mem _ hsp0_mem
    linarith only [h1, h2, h12]
  · have hiqm' : sm (Fin.last (j + 1)) = q := by rw [← hiqml]; exact hiqm
    have hiqp' : sp 0 = q := by rw [← hiqp0]; exact hiqp
    let pseq : Fin (j + 1) → EuclideanSpace ℝ (Fin 2) := Fin.init sm
    let qseq : Fin l₂ → EuclideanSpace ℝ (Fin 2) := Fin.tail sp
    have hpseq_mem : ∀ r : Fin (j + 1), pseq r ∈ cfg.blocks i₁ := fun r ↦
      hp_mem r.castSucc (by rw [hiqml]; exact Fin.ne_of_lt r.castSucc_lt_last)
    have hqseq_mem : ∀ s : Fin l₂, qseq s ∈ cfg.blocks i₂ := fun s ↦
      hq_mem s.succ (by rw [hiqp0]; exact Fin.succ_ne_zero s)
    have hpseq_cup : IsCupSeq pseq :=
      ⟨fun a b hab ↦ hsm_cup.1 (Fin.castSucc_lt_castSucc_iff.mpr hab),
        fun m hm ↦ hsm_cup.2 m (by omega)⟩
    have hqseq_cap : IsCapSeq qseq :=
      ⟨fun a b hab ↦ hsp_cap.1 (Fin.succ_lt_succ_iff.mpr hab),
        fun m hm ↦ hsp_cap.2 (m + 1) (by omega)⟩
    have haqb : ∀ r : Fin (j + 1), ∀ s : Fin l₂, pseq r 0 < q 0 ∧ q 0 < qseq s 0 := fun r s ↦ by
      refine ⟨?_, ?_⟩
      · have h := hsm_cup.1 r.castSucc_lt_last; dsimp only at h; rwa [hiqm'] at h
      · have h := hsp_cap.1 (Fin.succ_pos s); dsimp only at h; rwa [hiqp'] at h
    have hnot_both : ¬ ((∃ r₁ s₁, StrictAboveLine (pseq r₁) (qseq s₁) q) ∧
        (∃ r₂ s₂, StrictBelowLine (pseq r₂) (qseq s₂) q)) := by
      rintro ⟨⟨r₁, s₁, hab₁⟩, ⟨r₂, s₂, hab₂⟩⟩
      have hconv := mem_convexHull_of_above_and_below cfg hj4 (hpseq_mem r₁) (hpseq_mem r₂)
        (hqseq_mem s₁) (hqseq_mem s₂) (haqb r₁ s₁).1 (haqb r₁ s₁).2 (haqb r₂ s₂).1
        (haqb r₂ s₂).2 hab₁ hab₂
      refine hqT_union ?_
      rw [gonTubesUnion_def]
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, by omega⟩,
        (mem_gonTube_iff cfg ⟨j, by omega⟩).mpr ⟨hconv, hqD_union⟩⟩))
    have harea_nz : ∀ r : Fin (j + 1), ∀ s : Fin l₂,
        stdPlaneOrientation.areaForm (qseq s - pseq r) (q - pseq r) ≠ 0 := fun r s ↦
      (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero
        (Set.mem_insert_of_mem q
          (Finset.mem_coe.mpr (mem_blocksUnion_of_block cfg (hpseq_mem r))))
        (Set.mem_insert_of_mem q
          (Finset.mem_coe.mpr (mem_blocksUnion_of_block cfg (hqseq_mem s))))
        (Set.mem_insert q _)
        (ne_of_apply_ne (· 0) (hh.1 hi12 _ (hpseq_mem r) _ (hqseq_mem s)).ne)
        (fun h ↦ hqP (h ▸ mem_blocksUnion_of_block cfg (hpseq_mem r)))
        (fun h ↦ hqP (h ▸ mem_blocksUnion_of_block cfg (hqseq_mem s)))
    have hdir : (∀ r : Fin (j + 1), ∀ s : Fin l₂, StrictAboveLine (pseq r) (qseq s) q) ∨
        (∀ r : Fin (j + 1), ∀ s : Fin l₂, StrictBelowLine (pseq r) (qseq s) q) := by
      by_cases hex : ∃ r₁ : Fin (j + 1), ∃ s₁ : Fin l₂, StrictAboveLine (pseq r₁) (qseq s₁) q
      · left; intro r s
        have hlt : pseq r 0 < qseq s 0 := hh.1 hi12 _ (hpseq_mem r) _ (hqseq_mem s)
        rw [strictAboveLine_iff_areaForm_pos hlt]
        rcases lt_or_gt_of_ne (harea_nz r s) with hneg | hpos
        · exact absurd ⟨hex, ⟨r, s, (strictBelowLine_iff_areaForm_neg hlt).mpr hneg⟩⟩ hnot_both
        · exact hpos
      · right; intro r s
        have hlt : pseq r 0 < qseq s 0 := hh.1 hi12 _ (hpseq_mem r) _ (hqseq_mem s)
        rw [strictBelowLine_iff_areaForm_neg hlt]
        rcases lt_or_gt_of_ne (harea_nz r s) with hneg | hpos
        · exact hneg
        · exact absurd ⟨r, s, (strictAboveLine_iff_areaForm_pos hlt).mpr hpos⟩ hex
    rcases hdir with h_above | h_below
    · have hq_above_p : ∀ a b : Fin (j + 1), a < b → ∀ r : Fin (l₂ + 1),
          StrictAboveLine (pseq a) (pseq b) (sp r) := fun a b hab r ↦ by
        refine Fin.cases ?_ ?_ r
        · have hab_q : a.castSucc < b.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hab
          have h := hsm_cup.strictAboveLine_right hab_q b.castSucc_lt_last
          rw [hiqm', ← hiqp'] at h; exact h
        · intro s
          exact hh.2.1 hi12 (pseq a) (hpseq_mem a) (pseq b) (hpseq_mem b)
            (hpseq_cup.injective.ne hab.ne) (qseq s) (hqseq_mem s)
      have hq_below_q : ∀ u v : Fin (l₂ + 1), u < v → ∀ r : Fin (j + 1),
          StrictBelowLine (sp u) (sp v) (pseq r) := fun u v huv r ↦ by
        by_cases hu0 : u.1 = 0
        · have hueq : u = 0 := Fin.ext hu0
          obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (hueq ▸ huv))
          have hqb : q 0 < qseq s 0 := (haqb r s).2
          rw [hueq, show sp 0 = q from hiqp']
          change StrictBelowLine q (qseq s) (pseq r)
          rw [strictBelowLine_iff_areaForm_neg hqb]
          have harea := (strictAboveLine_iff_areaForm_pos
            (hh.1 hi12 _ (hpseq_mem r) _ (hqseq_mem s))).mp (h_above r s)
          have heq : stdPlaneOrientation.areaForm (qseq s - q) (pseq r - q) =
              -(stdPlaneOrientation.areaForm (qseq s - pseq r) (q - pseq r)) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          change stdPlaneOrientation.areaForm (qseq s - q) (pseq r - q) < 0
          rw [heq]; linarith only [harea]
        · obtain ⟨u', rfl⟩ := Fin.eq_succ_of_ne_zero (fun h ↦ hu0 (congrArg Fin.val h))
          obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt ((Fin.succ_pos u').trans huv))
          exact hh.2.2.1 hi12 (qseq u') (hqseq_mem u') (qseq s') (hqseq_mem s')
            (hqseq_cap.injective.ne (Fin.succ_lt_succ_iff.mp huv).ne) (pseq r) (hpseq_mem r)
      have hsepX : ∀ r : Fin (j + 1), ∀ s : Fin (l₂ + 1), pseq r 0 ≠ sp s 0 := fun r s ↦ by
        refine Fin.cases (by rw [hiqp']; exact (haqb r ⟨0, by omega⟩).1.ne)
          (fun s' ↦ (hh.1 hi12 (pseq r) (hpseq_mem r) (qseq s') (hqseq_mem s')).ne) s
      have hconv := isInPlanarConvexPosition_cupCap_separated_union (by omega : 2 ≤ j + 1)
        (by omega : 2 ≤ l₂ + 1) hpseq_cup hsp_cap hq_above_p hq_below_q hsepX
      refine isGoodPoint_cupCap_union cfg hpseq_cup.injective hsp_cap.injective hsepX
        (fun r ↦ Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hpseq_mem r)))
        (fun s ↦ by
          by_cases hs0 : s = 0
          · rw [hs0, hiqp']; exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (mem_blocksUnion_of_block cfg (hq_mem s (by rw [hiqp0]; exact hs0))))
        (Or.inr ⟨0, hiqp'⟩) (by dsimp [l₂]; omega) hconv
    · have hq_above_p : ∀ a b : Fin (j + 2), a < b → ∀ r : Fin l₂,
          StrictAboveLine (sm a) (sm b) (qseq r) := fun a b hab r ↦ by
        by_cases hb_last : b.1 = j + 1
        · have hbeq : b = Fin.last (j + 1) := Fin.ext hb_last
          have ha_lt : a.1 < j + 1 := Fin.lt_def.mp (hbeq ▸ hab)
          let a' : Fin (j + 1) := ⟨a.1, ha_lt⟩
          have ha_eq : sm a = pseq a' := rfl
          have hlt := (haqb a' r).1
          rw [hbeq, ha_eq, hiqm', strictAboveLine_iff_areaForm_pos hlt]
          have harea := (strictBelowLine_iff_areaForm_neg
            (hh.1 hi12 _ (hpseq_mem a') _ (hqseq_mem r))).mp (h_below a' r)
          have heq : stdPlaneOrientation.areaForm (q - pseq a') (qseq r - pseq a') =
              -(stdPlaneOrientation.areaForm (qseq r - pseq a') (q - pseq a')) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [heq]; linarith only [harea]
        · have hb_lt : b.1 < j + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) hb_last
          let b' : Fin (j + 1) := ⟨b.1, hb_lt⟩
          let a' : Fin (j + 1) := ⟨a.1, (Fin.lt_def.mp hab).trans hb_lt⟩
          have ha_eq : sm a = pseq a' := rfl
          have hb_eq : sm b = pseq b' := rfl
          rw [ha_eq, hb_eq]
          exact hh.2.1 hi12 (pseq a') (hpseq_mem a') (pseq b') (hpseq_mem b')
            (hpseq_cup.injective.ne (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)).ne)
            (qseq r) (hqseq_mem r)
      have hq_below_q : ∀ u v : Fin l₂, u < v → ∀ r : Fin (j + 2),
          StrictBelowLine (qseq u) (qseq v) (sm r) := fun u v huv r ↦ by
        refine Fin.lastCases ?_ ?_ r
        · have hu_pos : (0 : Fin (l₂ + 1)) < u.succ := Fin.succ_pos u
          have huv' : u.succ < v.succ := Fin.succ_lt_succ_iff.mpr huv
          have h := hsp_cap.strictBelowLine_left hu_pos huv'
          rw [hiqp', ← hiqm'] at h; exact h
        · intro r'
          exact hh.2.2.1 hi12 (qseq u) (hqseq_mem u) (qseq v) (hqseq_mem v)
            (hqseq_cap.injective.ne huv.ne) (pseq r') (hpseq_mem r')
      have hsepX : ∀ r : Fin (j + 2), ∀ s : Fin l₂, sm r 0 ≠ qseq s 0 := fun r s ↦ by
        refine Fin.lastCases (by rw [hiqm']; exact (haqb ⟨0, by omega⟩ s).2.ne)
          (fun r' ↦ (hh.1 hi12 (pseq r') (hpseq_mem r') (qseq s) (hqseq_mem s)).ne) r
      have hconv := isInPlanarConvexPosition_cupCap_separated_union (by omega : 2 ≤ j + 2) hl₂_ge
        hsm_cup hqseq_cap hq_above_p hq_below_q hsepX
      refine isGoodPoint_cupCap_union cfg hsm_cup.injective hqseq_cap.injective hsepX
        (fun r ↦ by
          by_cases hr : r = Fin.last (j + 1)
          · rw [hr, hiqm']; exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (mem_blocksUnion_of_block cfg (hp_mem r (by rw [hiqml]; exact hr))))
        (fun s ↦ Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hqseq_mem s)))
        (Or.inl ⟨Fin.last (j + 1), hiqm'⟩) (by dsimp [l₂]; omega) hconv
  · have hiqm' : sm (Fin.last (j + 1)) = q := by rw [← hiqml]; exact hiqm
    have hiqp' : sp (Fin.last l₂) = q := by rw [← hiqpl]; exact hiqp
    let pseq : Fin (j + 1) → EuclideanSpace ℝ (Fin 2) := Fin.init sm
    let qseq : Fin l₂ → EuclideanSpace ℝ (Fin 2) := Fin.init sp
    have hpseq_mem : ∀ r : Fin (j + 1), pseq r ∈ cfg.blocks i₁ := fun r ↦
      hp_mem r.castSucc (by rw [hiqml]; exact Fin.ne_of_lt r.castSucc_lt_last)
    have hqseq_mem : ∀ s : Fin l₂, qseq s ∈ cfg.blocks i₂ := fun s ↦
      hq_mem s.castSucc (by rw [hiqpl]; exact Fin.ne_of_lt s.castSucc_lt_last)
    have hpseq_cup : IsCupSeq pseq :=
      ⟨fun a b hab ↦ hsm_cup.1 (Fin.castSucc_lt_castSucc_iff.mpr hab),
        fun m hm ↦ hsm_cup.2 m (by omega)⟩
    have hqseq_cap : IsCapSeq qseq :=
      ⟨fun a b hab ↦ hsp_cap.1 (Fin.castSucc_lt_castSucc_iff.mpr hab),
        fun m hm ↦ hsp_cap.2 m (by omega)⟩
    have hpoly := isStrictlyPosConvex_separatedCupCapPolygon (by omega : 2 ≤ j + 1) hl₂_ge
      hpseq_cup hqseq_cap
      (fun u v huv r ↦ hh.2.1 hi12 (pseq u) (hpseq_mem u) (pseq v) (hpseq_mem v)
        (hpseq_cup.injective.ne huv.ne) (qseq r) (hqseq_mem r))
      (fun u v huv r ↦ hh.2.2.1 hi12 (qseq u) (hqseq_mem u) (qseq v) (hqseq_mem v)
        (hqseq_cap.injective.ne huv.ne) (pseq r) (hpseq_mem r))
      (fun u v ↦ (hh.1 hi12 (pseq u) (hpseq_mem u) (qseq v) (hqseq_mem v)).ne)
    have hpq0 : pseq ⟨0, by omega⟩ 0 ≠ qseq ⟨0, by omega⟩ 0 :=
      (hh.1 hi12 _ (hpseq_mem _) _ (hqseq_mem _)).ne
    have hsnoc_p : Fin.snoc pseq q = sm := by
      funext k; refine Fin.lastCases (by simp [hiqm']) (fun r ↦ Fin.snoc_castSucc _ _ _) k
    have hsnoc_q : Fin.snoc qseq q = sp := by
      funext k; refine Fin.lastCases (by simp [hiqp']) (fun s ↦ Fin.snoc_castSucc _ _ _) k
    have hconv := isInPlanarConvexPosition_cupCap_common_right (by omega : 2 ≤ j + 1) hl₂_ge hpoly
      hpq0 (by rw [hsnoc_p]; exact hsm_cup) (by rw [hsnoc_q]; exact hsp_cap)
    exact isGoodPoint_insert_cupCap_union cfg hi12 hqP hpseq_cup.injective hqseq_cap.injective
      hpseq_mem hqseq_mem (by dsimp [l₂]; omega) hconv

end OuterMiddle

section PropOuter

/-- **Outer saturation (`\label{prop:outer}`, `main.tex:1101-1119`)**: every generic point `q ∉
cfg.blocksUnion` in `gonOuter cfg` is good. -/
theorem prop_outer_good {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  have hpart := mem_gonOuter_partition_six cfg hqP hqO hqgen
  rcases hpart with (((((hdl | hdr) | hul) | hur) | hl) | hr)
  · exact exists_good_outer_lower cfg hqP ((mem_gonOuterDL_iff cfg).mp hdl).1 hqgen
  · exact exists_good_outer_lower cfg hqP ((mem_gonOuterDR_iff cfg).mp hdr).1 hqgen
  · exact exists_good_outer_upper cfg hqP ((mem_gonOuterUL_iff cfg).mp hul).1 hqgen
  · exact exists_good_outer_upper cfg hqP ((mem_gonOuterUR_iff cfg).mp hur).1 hqgen
  · exact exists_good_outer_middle cfg hqP ((mem_gonOuterL_iff cfg).mp hl).1 hqgen
  · exact exists_good_outer_middle cfg hqP ((mem_gonOuterR_iff cfg).mp hr).1 hqgen

end PropOuter

end Papers.arxiv_2312_01223

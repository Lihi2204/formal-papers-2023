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
# Lower and Upper Outer Saturation for the Polygon Construction

Proves that every generic point in $\mathbf{O}_{DL} \cup \mathbf{O}_{DR}$ (`gonOuterLower`) or
$\mathbf{O}_{UL} \cup \mathbf{O}_{UR}$ (`gonOuterUpper`) is good (`main.tex:1105`).
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section OuterLowerUpper

private noncomputable def outerLeftCupSeq {n : ℕ} (cfg : GonConfig n)
    (q p₁ cL : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    (m : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  have hn := cfg.hn
  if m.1 = 0 then q
  else if m.1 = 1 then p₁
  else if m.1 = 2 then cL
  else rep ⟨m.1 - 1, by have := m.2; omega⟩

private lemma isCapSeq_strictBelowLine_of_lt_fst {k : ℕ} {c : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hc : IsCapSeq c) {u v r : Fin k} (hru : r < u) (huv : u < v) :
    StrictBelowLine (c u) (c v) (c r) := by
  have hru0 : c r 0 < c u 0 := hc.1 hru
  have huv0 : c u 0 < c v 0 := hc.1 huv
  have hslp : planarSlope (c u) (c v) < planarSlope (c r) (c u) :=
    hc.planarSlope_lt_of_le hru huv hru.le huv.le (by intro h; cases h; exact huv.ne rfl)
  rw [strictBelowLine_iff_areaForm_neg huv0, ← areaForm_vsub_cyclic (c r) (c u) (c v),
    areaForm_neg_iff_planarSlope_lt hru0 huv0]
  exact hslp

private lemma isCapSeq_planarSlope_zero_le {k : ℕ} (hk : 2 ≤ k)
    {c : Fin k → EuclideanSpace ℝ (Fin 2)} (hc : IsCapSeq c) {v : Fin k} (hv : 0 < v.1) :
    planarSlope (c ⟨0, by omega⟩) (c v) ≤
      planarSlope (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) := by
  by_cases hv1 : v.1 = 1
  · have heq : v = ⟨1, by omega⟩ := Fin.ext hv1; rw [heq]
  · have h1v : (⟨1, by omega⟩ : Fin k) < v := Fin.mk_lt_mk.mpr (by omega)
    have h01 : c ⟨0, by omega⟩ 0 < c ⟨1, by omega⟩ 0 := hc.1 (Fin.mk_lt_mk.mpr (by omega))
    have h1v0 : c ⟨1, by omega⟩ 0 < c v 0 := hc.1 h1v
    have hslp : planarSlope (c ⟨1, by omega⟩) (c v) <
        planarSlope (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) :=
      hc.planarSlope_lt_of_le (Fin.mk_lt_mk.mpr (by omega)) h1v
        (Fin.mk_le_mk.mpr (by omega)) h1v.le (by intro h; cases h)
    have hid : (c v 0 - c ⟨0, by omega⟩ 0) *
        (planarSlope (c ⟨0, by omega⟩) (c v) -
          planarSlope (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) =
        (c v 0 - c ⟨1, by omega⟩ 0) *
          (planarSlope (c ⟨1, by omega⟩) (c v) -
            planarSlope (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) := by
      have h0v0 : c ⟨0, by omega⟩ 0 < c v 0 := h01.trans h1v0
      rw [planarSlope_def, planarSlope_def, planarSlope_def]
      field_simp [(sub_pos.mpr h0v0).ne', (sub_pos.mpr h01).ne', (sub_pos.mpr h1v0).ne']; ring
    have hneg : (c v 0 - c ⟨0, by omega⟩ 0) *
        (planarSlope (c ⟨0, by omega⟩) (c v) -
          planarSlope (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) < 0 := by
      rw [hid]; exact mul_neg_of_pos_of_neg (sub_pos.mpr h1v0) (sub_neg.mpr hslp)
    exact (sub_neg.mp (neg_of_mul_neg_right hneg (sub_pos.mpr (h01.trans h1v0)).le)).le

private lemma mem_convexHull_triple_of_neg_areaForms {a b c q : EuclideanSpace ℝ (Fin 2)}
    (hD : stdPlaneOrientation.areaForm (b - a) (c - a) < 0)
    (h1 : stdPlaneOrientation.areaForm (c - b) (q - b) < 0)
    (h2 : stdPlaneOrientation.areaForm (a - c) (q - c) < 0)
    (h3 : stdPlaneOrientation.areaForm (b - a) (q - a) < 0) :
    q ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
  interior_subset ((mem_interior_convexHull_triple_iff_areaForm
    ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hD.ne)).mpr
      (Or.inr ⟨hD, h1, h2, h3⟩))

private lemma exists_good_outer_lower_left {n : ℕ} (cfg : GonConfig n)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion)
    (hq_lt_p₁ : q 0 < gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩ 0)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  let p₁ := gonCenter (n := n) i₀
  let c := cfg.cap_open_down.choose
  have hc_spec := cfg.cap_open_down.choose_spec
  let cL := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cR := c ⟨n - 3, by omega⟩
  have hp₁_mem : p₁ ∈ cfg.blocks i₀ := by
    rw [cfg.singleton_left i₀ rfl]; exact Finset.mem_singleton_self p₁
  have hc_mem : ∀ k : Fin (n - 2), c k ∈ cfg.blocks i₁ := fun k ↦ by
    have h := Set.mem_range_self (f := c) k; rwa [hc_spec.1, Finset.mem_coe] at h
  have hcL_mem := hc_mem ⟨0, by omega⟩
  have hcR_mem := hc_mem ⟨n - 3, by omega⟩
  have hp₁_ball : dist p₁ (gonCenter i₀) < cfg.eps :=
    lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt
  have hcL_ball : dist cL (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ cL hcL_mem) cfg.hdelta_lt
  have hcR_ball : dist cR (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ cR hcR_mem) cfg.hdelta_lt
  have hp₁cL : p₁ 0 < cL 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hp₁_ball hcL_ball
  have hp₁cR : p₁ 0 < cR 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hp₁_ball hcR_ball
  have hcLR : cL 0 < cR 0 := hc_spec.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
  have hD_neg : stdPlaneOrientation.areaForm (cL - p₁) (cR - p₁) < 0 := by
    have hslp_cLR : |planarSlope cL cR| < cfg.eps :=
      cfg.slope_bound i₁ cL hcL_mem cR hcR_mem (ne_of_apply_ne (· 0) hcLR.ne)
    have hslp_p₁cL := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
      hp₁_ball hcL_ball)
    have hlt_s : planarSlope cL cR < planarSlope p₁ cL := by
      have heps_q := eps_lt_quarter cfg
      have ha1 := (abs_lt.mp hslp_cLR).2
      have ha2 := hslp_p₁cL.1
      have hid : (((i₀.1 : ℝ) + 1) + ((i₁.1 : ℝ) + 1)) = 3 := by dsimp [i₀, i₁]; norm_num
      rw [hid] at ha2; linarith only [ha1, ha2, heps_q]
    have hmul : (cL 0 - p₁ 0) * (cR 0 - cL 0) * (planarSlope cL cR - planarSlope p₁ cL) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp₁cL) (sub_pos.mpr hcLR)) (sub_neg.mpr hlt_s)
    rwa [← areaForm_eq_mul_planarSlope_sub hp₁cL.ne hcLR.ne] at hmul
  let D : ℝ := stdPlaneOrientation.areaForm (p₁ - cL) (p₁ - cR)
  have hD_eq : D = stdPlaneOrientation.areaForm (cL - p₁) (cR - p₁) := by
    dsimp [D]; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hD_lt : D < 0 := hD_eq ▸ hD_neg
  let t₂ : ℝ := stdPlaneOrientation.areaForm (p₁ - cL) (q - p₁) / D
  have hq_ne_p₁ : q ≠ p₁ := fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₀, h ▸ hp₁_mem⟩)
  have harea_nz : stdPlaneOrientation.areaForm (p₁ - q) (cL - q) ≠ 0 :=
    (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero (Set.mem_insert q _)
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hp₁_mem))
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hcL_mem))
      hq_ne_p₁ (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hcL_mem⟩))
      (fun h ↦ hp₁cL.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h))
  have harea_swap : stdPlaneOrientation.areaForm (p₁ - q) (cL - q) =
      -(stdPlaneOrientation.areaForm (p₁ - cL) (q - p₁)) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have ht₂_eq : stdPlaneOrientation.areaForm (p₁ - cL) (q - p₁) = t₂ * D := by
    dsimp [t₂]; rw [div_mul_cancel₀ _ hD_lt.ne]
  have ht₂_nz : t₂ ≠ 0 := fun h0 ↦ harea_nz (by rw [harea_swap, ht₂_eq, h0, zero_mul, neg_zero])
  rcases lt_or_gt_of_ne ht₂_nz with ht₂_neg | ht₂_pos
  · have harea_neg : stdPlaneOrientation.areaForm (p₁ - q) (cL - q) < 0 := by
      rw [harea_swap, ht₂_eq]
      exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg ht₂_neg hD_lt)
    have hslp_p₁cL_qp₁ : planarSlope p₁ cL < planarSlope q p₁ :=
      (areaForm_neg_iff_planarSlope_lt hq_lt_p₁ hp₁cL).mp harea_neg
    have hslp_cL1_p₁cL : planarSlope cL c₁ < planarSlope p₁ cL := by
      have h1 := abs_lt.mp (cfg.slope_bound i₁ cL hcL_mem c₁ (hc_mem ⟨1, by omega⟩)
        (ne_of_apply_ne (· 0) (hc_spec.2.1.1 (Fin.mk_lt_mk.mpr (by omega))).ne))
      have h2 := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
        hp₁_ball hcL_ball)
      have heps_q := eps_lt_quarter cfg
      have hid : (((i₀.1 : ℝ) + 1) + ((i₁.1 : ℝ) + 1)) = 3 := by dsimp [i₀, i₁]; norm_num
      rw [hid] at h2; linarith only [h1.2, h2.1, heps_q]
    have hcap1 : IsCapSeq (Fin.cons p₁ c) := isCapSeq_cons (by omega) hc_spec.2.1 hp₁cL
      (fun _ ↦ by simpa [cL] using hslp_cL1_p₁cL)
    have hcap2 : IsCapSeq (Fin.cons q (Fin.cons p₁ c)) :=
      isCapSeq_cons (by omega) hcap1
        (by rw [show (⟨0, by omega⟩ : Fin (n - 2 + 1)) = 0 from rfl, Fin.cons_zero]; exact hq_lt_p₁)
        (fun _ ↦ by
          have h0 : (⟨0, by omega⟩ : Fin (n - 2 + 1)) = 0 := rfl
          have h1 : (⟨1, by omega⟩ : Fin (n - 2 + 1)) =
              (⟨0, by omega⟩ : Fin (n - 2)).succ := rfl
          rw [h0, h1, Fin.cons_zero, Fin.cons_succ]; exact hslp_p₁cL_qp₁)
    let seq : Fin (n - 2 + 1 + 1) → EuclideanSpace ℝ (Fin 2) := Fin.cons q (Fin.cons p₁ c)
    have hq_mem : q ∈ Finset.univ.image seq := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    rw [isGoodPoint_iff]
    refine ⟨Finset.univ.image seq, hq_mem, ?_, ?_, hcap2.isCap_image.isInPlanarConvexPosition⟩
    · intro x hx
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      rcases hx with ⟨m, rfl⟩
      refine Fin.cases (Set.mem_insert _ _) (fun m' ↦ Fin.cases ?_ ?_ m') m
      · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hp₁_mem)
      · intro k; exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hc_mem k))
    · rw [Finset.card_image_of_injective _ hcap2.injective, Finset.card_fin]
      omega
  · have harea_pos : 0 < stdPlaneOrientation.areaForm (p₁ - q) (cL - q) := by
      rw [harea_swap, ht₂_eq]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg ht₂_pos hD_lt)
    have hslp_qp₁cL : planarSlope q p₁ < planarSlope p₁ cL :=
      (areaForm_pos_iff_planarSlope_lt hq_lt_p₁ hp₁cL).mp harea_pos
    choose rep hrep_mem using block_nonempty cfg
    let seq := outerLeftCupSeq cfg q p₁ cL rep
    have hseq_sub : ∀ m : Fin n, seq m ∈ insert q (cfg.blocksUnion : Set _) := fun m ↦ by
      dsimp only [seq, outerLeftCupSeq]; split_ifs
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hp₁_mem),
        Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hcL_mem),
        Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hrep_mem _))]
    have hseq_ball : ∀ (m : Fin n) (hm : 1 ≤ m.1),
        dist (seq m) (gonCenter (n := n) ⟨m.1 - 1, by have := m.2; omega⟩) < cfg.eps :=
      fun m hm ↦ by
      have hm2 := m.2
      dsimp only [seq, outerLeftCupSeq]; split_ifs with h0 h1 h2
      · omega
      · have hidx : (⟨m.1 - 1, by omega⟩ : Fin (n - 1)) = i₀ := Fin.ext (by dsimp [i₀]; omega)
        rw [hidx]; exact hp₁_ball
      · have hidx : (⟨m.1 - 1, by omega⟩ : Fin (n - 1)) = i₁ := Fin.ext (by dsimp [i₁]; omega)
        rw [hidx]; exact hcL_ball
      · exact lt_trans (cfg.in_ball _ _ (hrep_mem _)) cfg.hdelta_lt
    have hseq_mono : StrictMono (fun m ↦ seq m 0) := by
      refine strictMono_fin_of_lt_succ fun m hm ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : seq ⟨0, by omega⟩ = q := rfl
        have h1 : seq ⟨1, hm⟩ = p₁ := rfl
        rw [h0, h1]; exact hq_lt_p₁
      · exact ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by dsimp; omega))
          (hseq_ball ⟨m, by omega⟩ (by dsimp; omega))
          (hseq_ball ⟨m + 1, hm⟩ (by dsimp; omega))
    have hseq_cup : IsCupSeq seq := by
      refine ⟨hseq_mono, fun j hj ↦ ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : seq ⟨0, by omega⟩ = q := rfl
        have h1 : seq ⟨1, by omega⟩ = p₁ := rfl
        have h2 : seq ⟨2, hj⟩ = cL := rfl
        rw [h0, h1, h2]; exact hslp_qp₁cL
      · have hs1 := abs_lt.mp (planarSlope_ball_near cfg _ _
          (Fin.mk_lt_mk.mpr (by dsimp; omega :
            (⟨j, by omega⟩ : Fin n).1 - 1 < (⟨j + 1, by omega⟩ : Fin n).1 - 1))
          (hseq_ball ⟨j, by omega⟩ (by dsimp; omega))
          (hseq_ball ⟨j + 1, by omega⟩ (by dsimp; omega)))
        have hs2 := abs_lt.mp (planarSlope_ball_near cfg _ _
          (Fin.mk_lt_mk.mpr (by dsimp; omega :
            (⟨j + 1, by omega⟩ : Fin n).1 - 1 < (⟨j + 2, hj⟩ : Fin n).1 - 1))
          (hseq_ball ⟨j + 1, by omega⟩ (by dsimp; omega))
          (hseq_ball ⟨j + 2, hj⟩ (by dsimp; omega)))
        have hgap : ((((j - 1 : ℕ) : ℝ) + 1) + ((j : ℝ) + 1)) + 1 ≤
            (((j : ℝ) + 1) + (((j + 1 : ℕ) : ℝ) + 1)) := by
          exact_mod_cast (by omega : ((j - 1) + 1) + (j + 1) + 1 ≤ (j + 1) + ((j + 1) + 1))
        dsimp at hs1 hs2
        linarith only [hs1.2, hs2.1, hgap]
    have hq_G : q ∈ Finset.univ.image seq :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    rw [isGoodPoint_iff]
    refine ⟨Finset.univ.image seq, hq_G, ?_, ?_, hseq_cup.isCup_image.isInPlanarConvexPosition⟩
    · intro x hx
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      rcases hx with ⟨m, rfl⟩; exact hseq_sub m
    · rw [Finset.card_image_of_injective _ hseq_cup.injective, Finset.card_fin]

private lemma outer_lower_mid_below {n : ℕ} (cfg : GonConfig n)
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hq_low : q 1 < gonLowerY cfg (q 0))
    (hp₁q : gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩ 0 < q 0)
    (hq_lt_cR : q 0 < cfg.cap_open_down.choose ⟨n - 3, by have := cfg.hn; omega⟩ 0)
    (hnot_top : ¬ (q 0 < cfg.cap_open_down.choose ⟨0, by have := cfg.hn; omega⟩ 0 ∧
      StrictAboveLine (gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩)
        (cfg.cap_open_down.choose ⟨0, by have := cfg.hn; omega⟩) q))
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    (∀ r : Fin (n - 2), StrictBelowLine (gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩)
      (cfg.cap_open_down.choose r) q) ∧
    (∀ u v : Fin (n - 2), u < v →
      StrictBelowLine (cfg.cap_open_down.choose u) (cfg.cap_open_down.choose v) q) := by
  have hn := cfg.hn
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  let p₁ := gonCenter (n := n) i₀
  let c := cfg.cap_open_down.choose
  have hc := cfg.cap_open_down.choose_spec
  let c₀ := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cₘ := c ⟨n - 4, by omega⟩
  let cₙ := c ⟨n - 3, by omega⟩
  have hp₁_mem : p₁ ∈ cfg.blocks i₀ := by
    rw [cfg.singleton_left i₀ rfl]; exact Finset.mem_singleton_self p₁
  have hc_mem : ∀ k : Fin (n - 2), c k ∈ cfg.blocks i₁ := fun k ↦ by
    have h := Set.mem_range_self (f := c) k; rwa [hc.1, Finset.mem_coe] at h
  have hp₁_ball : dist p₁ (gonCenter i₀) < cfg.eps :=
    lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt
  have hc_ball : ∀ k : Fin (n - 2), dist (c k) (gonCenter i₁) < cfg.eps :=
    fun k ↦ lt_trans (cfg.in_ball i₁ (c k) (hc_mem k)) cfg.hdelta_lt
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hnot_D1 : q ∉ gonDisk cfg i₁ := fun h ↦ (mem_gonOuter_iff cfg).mp hqO |>.1
    ((mem_gonDisksUnion_iff cfg).mpr ⟨i₁, by dsimp [i₁]; omega, by dsimp [i₁]; omega, h⟩)
  have hnot_T0 : q ∉ gonTube cfg ⟨0, by omega⟩ := fun h ↦ (mem_gonOuter_iff cfg).mp hqO |>.2
    (by rw [gonTubesUnion_def]; exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, h⟩)))
  have hnot_conv : q ∉ convexHull ℝ
      ((cfg.blocks i₀ : Set (EuclideanSpace ℝ (Fin 2))) ∪ (cfg.blocks i₁ : Set _)) :=
    fun h ↦ hnot_T0 ((mem_gonTube_iff cfg ⟨0, by omega⟩).mpr
      ⟨h, (mem_gonOuter_iff cfg).mp hqO |>.1⟩)
  have hp₁c : ∀ k : Fin (n - 2), p₁ 0 < c k 0 :=
    fun k ↦ ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hp₁_ball (hc_ball k)
  by_cases hqc₀ : q 0 < c₀ 0
  · have hc₀_lt_c₁ : c₀ 0 < c₁ 0 := hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
    have hc₀₁_line : gonLowerY cfg (q 0) = c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0) := by
      rw [gonLowerY_def]; dsimp only
      split_ifs with hx1 hx2
      · change c₁ 1 + planarSlope c₀ c₁ * (q 0 - c₁ 0) = c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0)
        rw [planarSlope_def]; field_simp [(sub_pos.mpr hc₀_lt_c₁).ne']; ring
      · exact absurd (hqc₀.le.trans hc₀_lt_c₁.le) hx1
      · exact absurd (hqc₀.le.trans hc₀_lt_c₁.le) hx1
    have hslp_c₀₁_qc₀ : planarSlope c₀ c₁ < planarSlope q c₀ := by
      have hlt : q 1 < c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0) := hc₀₁_line ▸ hq_low
      rw [planarSlope_def q c₀, lt_div_iff₀ (sub_pos.mpr hqc₀)]; linarith only [hlt]
    have hbelow_p₁c₀ : StrictBelowLine p₁ c₀ q := by
      by_contra hnb
      rw [strictBelowLine_iff] at hnb; push Not at hnb
      have hne_eq : q 1 ≠ p₁ 1 + planarSlope p₁ c₀ * (q 0 - p₁ 0) := fun heq ↦ by
        have harea : stdPlaneOrientation.areaForm (c₀ - p₁) (q - p₁) = 0 := by
          have hne : c₀ 0 - p₁ 0 ≠ 0 := (sub_pos.mpr (hp₁c ⟨0, by omega⟩)).ne'
          simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
          rw [heq, planarSlope_def]; field_simp [hne]; ring
        have hqp₁ : q ≠ p₁ := fun h ↦ hp₁q.ne' (congrArg (· 0) h)
        have hqc₀' : q ≠ c₀ := fun h ↦ hqc₀.ne (congrArg (· 0) h)
        exact hgen.areaForm_ne_zero (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hp₁_mem))
          (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hc_mem ⟨0, by omega⟩)))
          (Set.mem_insert q _) (ne_of_apply_ne (· 0) (hp₁c ⟨0, by omega⟩).ne)
          hqp₁.symm hqc₀'.symm harea
      exact hnot_top ⟨hqc₀, strictAboveLine_iff.mpr ⟨(hp₁c ⟨0, by omega⟩).ne,
        lt_of_le_of_ne (hnb (hp₁c ⟨0, by omega⟩).ne) hne_eq.symm⟩⟩
    have hbelow_all_r : ∀ r : Fin (n - 2), StrictBelowLine p₁ (c r) q := fun r ↦ by
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hr_eq]; exact hbelow_p₁c₀
      · have hc₀r : c₀ 0 < c r 0 := hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
        by_contra hnb
        have habove_r : StrictAboveLine p₁ (c r) q := by
          have hne_eq : q 1 ≠ p₁ 1 + planarSlope p₁ (c r) * (q 0 - p₁ 0) := fun heq ↦ by
            have harea : stdPlaneOrientation.areaForm (c r - p₁) (q - p₁) = 0 := by
              have hne : c r 0 - p₁ 0 ≠ 0 := (sub_pos.mpr (hp₁c r)).ne'
              simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
              rw [heq, planarSlope_def]; field_simp [hne]; ring
            have hqp₁ : q ≠ p₁ := fun h ↦ hp₁q.ne' (congrArg (· 0) h)
            have hqcr : q ≠ c r := fun h ↦ (hqc₀.trans hc₀r).ne (congrArg (· 0) h)
            exact hgen.areaForm_ne_zero
              (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hp₁_mem))
              (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hc_mem r)))
              (Set.mem_insert q _) (ne_of_apply_ne (· 0) (hp₁c r).ne)
              hqp₁.symm hqcr.symm harea
          rw [strictBelowLine_iff] at hnb; push Not at hnb
          exact strictAboveLine_iff.mpr ⟨(hp₁c r).ne,
            lt_of_le_of_ne (hnb (hp₁c r).ne) hne_eq.symm⟩
        have hD_neg : stdPlaneOrientation.areaForm (c₀ - p₁) (c r - p₁) < 0 := by
          have hs1 := abs_lt.mp (cfg.slope_bound i₁ c₀ (hc_mem ⟨0, by omega⟩) (c r) (hc_mem r)
            (ne_of_apply_ne (· 0) hc₀r.ne))
          have hs2 := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
            hp₁_ball (hc_ball ⟨0, by omega⟩))
          have heps_q := eps_lt_quarter cfg
          have hid : (((i₀.1 : ℝ) + 1) + ((i₁.1 : ℝ) + 1)) = 3 := by dsimp [i₀, i₁]; norm_num
          rw [hid] at hs2
          have hlt_s : planarSlope c₀ (c r) < planarSlope p₁ c₀ := by
            linarith only [hs1.2, hs2.1, heps_q]
          have hmul : (c₀ 0 - p₁ 0) * (c r 0 - c₀ 0) *
              (planarSlope c₀ (c r) - planarSlope p₁ c₀) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (hp₁c ⟨0, by omega⟩)) (sub_pos.mpr hc₀r))
              (sub_neg.mpr hlt_s)
          rwa [← areaForm_eq_mul_planarSlope_sub (hp₁c ⟨0, by omega⟩).ne hc₀r.ne] at hmul
        have h1 : stdPlaneOrientation.areaForm (c r - c₀) (q - c₀) < 0 := by
          have hslp_lt : planarSlope c₀ (c r) < planarSlope q c₀ :=
            lt_of_le_of_lt (isCapSeq_planarSlope_zero_le (by omega) hc.2.1 (by omega))
              hslp_c₀₁_qc₀
          rw [← areaForm_vsub_cyclic q c₀ (c r), areaForm_neg_iff_planarSlope_lt hqc₀ hc₀r]
          exact hslp_lt
        have h2 : stdPlaneOrientation.areaForm (p₁ - c r) (q - c r) < 0 := by
          have heq : stdPlaneOrientation.areaForm (p₁ - c r) (q - c r) =
              -(stdPlaneOrientation.areaForm (c r - p₁) (q - p₁)) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [heq]; exact neg_lt_zero.mpr ((strictAboveLine_iff_areaForm_pos (hp₁c r)).mp habove_r)
        have h3 : stdPlaneOrientation.areaForm (c₀ - p₁) (q - p₁) < 0 :=
          (strictBelowLine_iff_areaForm_neg (hp₁c ⟨0, by omega⟩)).mp hbelow_p₁c₀
        have hsub_tr : ({p₁, c₀, c r} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            (cfg.blocks i₀ : Set _) ∪ (cfg.blocks i₁ : Set _) := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          exacts [Or.inl hp₁_mem, Or.inr (hc_mem ⟨0, by omega⟩), Or.inr (hc_mem r)]
        exact hnot_conv (convexHull_mono hsub_tr
          (mem_convexHull_triple_of_neg_areaForms hD_neg h1 h2 h3))
    refine ⟨hbelow_all_r, fun u v huv ↦ ?_⟩
    have huv0 : c u 0 < c v 0 := hc.2.1.1 huv
    by_cases hu0 : u.1 = 0
    · have hcu : c u = c₀ := congrArg c (Fin.ext hu0)
      have hv_pos : 0 < v.1 := by have := Fin.lt_def.mp huv; omega
      have hc₀v : c₀ 0 < c v 0 := hcu ▸ huv0
      have hslp : planarSlope c₀ (c v) < planarSlope q c₀ :=
        lt_of_le_of_lt (isCapSeq_planarSlope_zero_le (by omega) hc.2.1 hv_pos) hslp_c₀₁_qc₀
      change StrictBelowLine (c u) (c v) q
      rw [hcu, strictBelowLine_iff_areaForm_neg hc₀v, ← areaForm_vsub_cyclic q c₀ (c v),
        areaForm_neg_iff_planarSlope_lt hqc₀ hc₀v]
      exact hslp
    · have hc₀_below : StrictBelowLine (c u) (c v) c₀ :=
        isCapSeq_strictBelowLine_of_lt_fst hc.2.1 (Fin.mk_lt_mk.mpr (by omega)) huv
      have hslp_uv_c₀₁ : planarSlope (c u) (c v) < planarSlope c₀ c₁ :=
        hc.2.1.planarSlope_lt_of_le (Fin.mk_lt_mk.mpr (by omega)) huv
          (Fin.mk_le_mk.mpr (by omega))
          (Fin.mk_le_mk.mpr (by have := Fin.lt_def.mp huv; omega)) (fun h ↦ by
            have := congrArg (fun p : Fin (n - 2) × Fin (n - 2) ↦ p.1.1) h
            simp at this; omega)
      have hslp_uv_qc₀ : planarSlope (c u) (c v) < planarSlope q c₀ :=
        hslp_uv_c₀₁.trans hslp_c₀₁_qc₀
      have hline1 := (strictBelowLine_iff.mp hc₀_below).2
      have hline2 : q 1 < c₀ 1 + planarSlope (c u) (c v) * (q 0 - c₀ 0) := by
        have hmul : planarSlope (c u) (c v) * (c₀ 0 - q 0) < c₀ 1 - q 1 := by
          rw [planarSlope_def q c₀, lt_div_iff₀ (sub_pos.mpr hqc₀)] at hslp_uv_qc₀
          exact hslp_uv_qc₀
        linarith only [hmul]
      have hlin_eq : c u 1 + planarSlope (c u) (c v) * (q 0 - c u 0) =
          (c u 1 + planarSlope (c u) (c v) * (c₀ 0 - c u 0)) +
            planarSlope (c u) (c v) * (q 0 - c₀ 0) := by ring
      exact strictBelowLine_iff.mpr ⟨huv0.ne, by linarith only [hline1, hline2, hlin_eq]⟩
  · have hq0_ge : c₀ 0 < q 0 := lt_of_le_of_ne (le_of_not_gt hqc₀)
      (hgen.fst_ne (Set.mem_insert q _)
        (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hc_mem ⟨0, by omega⟩)))
        (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hc_mem ⟨0, by omega⟩⟩))).symm
    have hcb : ∀ k : Fin (n - 2), |c k 0 - 2| < cfg.delta ∧ |c k 1 - 4| < cfg.delta := fun k ↦ by
      have hb := block_coord_bounds_delta cfg i₁ (hc_mem k)
      dsimp only [i₁] at hb; norm_num at hb; exact hb
    have hq0_ball : |q 0 - 2| < cfg.delta := by
      have hc0_l := (abs_lt.mp (hcb ⟨0, by omega⟩).1).1
      have hcR_u := (abs_lt.mp (hcb ⟨n - 3, by omega⟩).1).2
      rw [abs_lt]; exact ⟨by linarith only [hc0_l, hq0_ge], by linarith only [hcR_u, hq_lt_cR]⟩
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hdelta_le_eps : 1600 * cfg.delta ≤ cfg.eps := by
      have h1 : (1600 : ℝ) * cfg.delta ≤ 64 * (n : ℝ) ^ 2 * cfg.delta :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hn5]) cfg.hdelta_pos.le
      exact h1.trans cfg.hdelta_small
    have hq1_lt_low : q 1 < 4 - cfg.eps / 2 := by
      have hlow_b := gonLowerY_lt_bound cfg (q 0)
      have hq1_up : q 1 < 4 + 2 * cfg.delta := hq_low.trans hlow_b
      have hdist_ge : cfg.eps ^ 2 ≤ (q 0 - 2) ^ 2 + (q 1 - 4) ^ 2 := by
        have hle := (mem_gonDisk_iff cfg i₁).not.mp hnot_D1
        push Not at hle
        have hsq := pow_le_pow_left₀ cfg.heps_pos.le hle 2
        rw [dist_sq_eq] at hsq
        simp only [i₁, gonCenter_apply_zero, gonCenter_apply_one, Nat.cast_add, Nat.cast_one]
          at hsq
        norm_num at hsq; exact hsq
      have hdx_sq : (q 0 - 2) ^ 2 < (cfg.eps / 2) ^ 2 := by
        rw [← sq_abs]
        have h1 : |q 0 - 2| < cfg.eps / 2 := by
          linarith only [hq0_ball, hdelta_le_eps, cfg.hdelta_pos]
        exact sq_lt_sq' (by linarith only [abs_nonneg (q 0 - 2), h1]) h1
      have hdy_sq : (cfg.eps / 2) ^ 2 < (q 1 - 4) ^ 2 := by
        nlinarith only [hdist_ge, hdx_sq, cfg.heps_pos]
      have hdy_abs : cfg.eps / 2 < |q 1 - 4| := by
        by_contra hle; push Not at hle
        have := sq_le_sq' (by linarith only [abs_nonneg (q 1 - 4), cfg.heps_pos]) hle
        rw [sq_abs] at this; linarith only [hdy_sq, this]
      have hdy_ne : q 1 - 4 ≠ 0 := fun h0 ↦ by
        have hab0 : (0 : ℝ) < |q 1 - 4| := by linarith only [hdy_abs, cfg.heps_pos]
        rw [h0, abs_zero] at hab0; exact (lt_irrefl 0) hab0
      rcases lt_or_gt_of_ne hdy_ne with hy_neg | hy_pos
      · rw [abs_of_neg hy_neg] at hdy_abs; linarith only [hdy_abs]
      · rw [abs_of_pos hy_pos] at hdy_abs
        linarith only [hdy_abs, hq1_up, hdelta_le_eps, cfg.hdelta_pos]
    constructor
    · intro r
      have hslp_b := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
        hp₁_ball (hc_ball r))
      have hid : (((i₀.1 : ℝ) + 1) + ((i₁.1 : ℝ) + 1)) = 3 := by dsimp [i₀, i₁]; norm_num
      rw [hid] at hslp_b
      have hdx : |q 0 - c r 0| < 2 * cfg.delta := by
        have hcr0 := abs_lt.mp (hcb r).1; have hq0' := abs_lt.mp hq0_ball
        rw [abs_lt]; exact ⟨by linarith only [hcr0.2, hq0'.1], by linarith only [hcr0.1, hq0'.2]⟩
      have hmul : |planarSlope p₁ (c r) * (q 0 - c r 0)| < 8 * cfg.delta := by
        rw [abs_mul]
        calc |planarSlope p₁ (c r)| * |q 0 - c r 0| ≤ 4 * |q 0 - c r 0| :=
              mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hslp_b.1],
                by linarith only [hslp_b.2]⟩) (abs_nonneg _)
          _ < 4 * (2 * cfg.delta) := mul_lt_mul_of_pos_left hdx (by norm_num)
          _ = 8 * cfg.delta := by ring
      have hcr1 := (abs_lt.mp (hcb r).2).1
      have hline_eq : p₁ 1 + planarSlope p₁ (c r) * (q 0 - p₁ 0) =
          c r 1 + planarSlope p₁ (c r) * (q 0 - c r 0) := by
        rw [planarSlope_def]; field_simp [(sub_pos.mpr (hp₁c r)).ne']; ring
      refine strictBelowLine_iff.mpr ⟨(hp₁c r).ne, ?_⟩
      rw [hline_eq]
      linarith only [hq1_lt_low, hcr1, (abs_lt.mp hmul).1, hdelta_le_eps, cfg.hdelta_pos]
    · intro u v huv
      have huv0 : c u 0 < c v 0 := hc.2.1.1 huv
      have hslp_b := abs_lt.mp (cfg.slope_bound i₁ (c u) (hc_mem u) (c v) (hc_mem v)
        (ne_of_apply_ne (· 0) huv0.ne))
      have hdx : |q 0 - c u 0| < 2 * cfg.delta := by
        have hcu0 := abs_lt.mp (hcb u).1; have hq0' := abs_lt.mp hq0_ball
        rw [abs_lt]; exact ⟨by linarith only [hcu0.2, hq0'.1], by linarith only [hcu0.1, hq0'.2]⟩
      have hmul : |planarSlope (c u) (c v) * (q 0 - c u 0)| < 2 * cfg.delta := by
        rw [abs_mul]
        have heps1 : cfg.eps < 1 := lt_trans (eps_lt_quarter cfg) (by norm_num)
        calc |planarSlope (c u) (c v)| * |q 0 - c u 0| ≤ 1 * |q 0 - c u 0| :=
              mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hslp_b.1, heps1],
                by linarith only [hslp_b.2, heps1]⟩) (abs_nonneg _)
          _ < 2 * cfg.delta := by linarith only [hdx]
      have hcu1 := (abs_lt.mp (hcb u).2).1
      refine strictBelowLine_iff.mpr ⟨huv0.ne, ?_⟩
      linarith only [hq1_lt_low, hcu1, (abs_lt.mp hmul).1, hdelta_le_eps, cfg.hdelta_pos]

/-- Every generic point in `gonOuterLower cfg` ($\mathbf{O}_{DL} \cup \mathbf{O}_{DR}$) is good
(`main.tex:1105`). -/
theorem exists_good_outer_lower {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqL : q ∈ gonOuterLower cfg)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn
  rcases (mem_gonOuterLower_iff cfg).mp hqL with ⟨hqO, hq_low⟩
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  let p₁ := gonCenter (n := n) i₀
  let c := cfg.cap_open_down.choose
  have hc := cfg.cap_open_down.choose_spec
  let c₀ := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cₘ := c ⟨n - 4, by omega⟩
  let cR := c ⟨n - 3, by omega⟩
  have hp₁_mem : p₁ ∈ cfg.blocks i₀ := by
    rw [cfg.singleton_left i₀ rfl]; exact Finset.mem_singleton_self p₁
  have hc_mem : ∀ k : Fin (n - 2), c k ∈ cfg.blocks i₁ := fun k ↦ by
    have h := Set.mem_range_self (f := c) k; rwa [hc.1, Finset.mem_coe] at h
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hqp₁_x : q 0 ≠ p₁ 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hp₁_mem))
    (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₀, h ▸ hp₁_mem⟩))
  have hqcR_x : q 0 ≠ cR 0 := hgen.fst_ne (Set.mem_insert q _)
    (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hc_mem ⟨n - 3, by omega⟩)))
    (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hc_mem ⟨n - 3, by omega⟩⟩))
  rcases lt_or_gt_of_ne hqp₁_x with hqp₁ | hp₁q
  · exact exists_good_outer_lower_left cfg hqP hqp₁ hqgen
  · have hp₁c₀ : p₁ 0 < c₀ 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
      (lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt)
      (lt_trans (cfg.in_ball i₁ c₀ (hc_mem ⟨0, by omega⟩)) cfg.hdelta_lt)
    have hslp_c₀₁_p₁c₀ : planarSlope c₀ c₁ < planarSlope p₁ c₀ := by
      have h1 := abs_lt.mp (cfg.slope_bound i₁ c₀ (hc_mem ⟨0, by omega⟩) c₁
        (hc_mem ⟨1, by omega⟩) (ne_of_apply_ne (· 0) (hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))).ne))
      have h2 := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
        (lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt)
        (lt_trans (cfg.in_ball i₁ c₀ (hc_mem ⟨0, by omega⟩)) cfg.hdelta_lt))
      have heps_q := eps_lt_quarter cfg
      have hid : (((i₀.1 : ℝ) + 1) + ((i₁.1 : ℝ) + 1)) = 3 := by dsimp [i₀, i₁]; norm_num
      rw [hid] at h2; linarith only [h1.2, h2.1, heps_q]
    rcases lt_or_gt_of_ne hqcR_x with hqcR | hcRq
    · by_cases htop : q 0 < c₀ 0 ∧ StrictAboveLine p₁ c₀ q
      · have hc₀_lt_c₁ : c₀ 0 < c₁ 0 := hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
        have hc₀₁_line : gonLowerY cfg (q 0) = c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0) := by
          rw [gonLowerY_def]; dsimp only
          split_ifs with hx1 hx2
          · change c₁ 1 + planarSlope c₀ c₁ * (q 0 - c₁ 0) = c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0)
            rw [planarSlope_def]; field_simp [(sub_pos.mpr hc₀_lt_c₁).ne']; ring
          · exact absurd (htop.1.le.trans hc₀_lt_c₁.le) hx1
          · exact absurd (htop.1.le.trans hc₀_lt_c₁.le) hx1
        have hslp_c₀₁_qc₀ : planarSlope c₀ c₁ < planarSlope q c₀ := by
          have hlt : q 1 < c₀ 1 + planarSlope c₀ c₁ * (q 0 - c₀ 0) := hc₀₁_line ▸ hq_low
          rw [planarSlope_def q c₀, lt_div_iff₀ (sub_pos.mpr htop.1)]; linarith only [hlt]
        have hslp_qc₀_p₁q : planarSlope q c₀ < planarSlope p₁ q := by
          have hab := (strictAboveLine_iff.mp htop.2).2
          have hab' : (c₀ 1 - p₁ 1) / (c₀ 0 - p₁ 0) * (q 0 - p₁ 0) < q 1 - p₁ 1 := by
            rw [planarSlope_def] at hab; linarith only [hab]
          rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr hp₁c₀)] at hab'
          have hlt' : (c₀ 1 - p₁ 1) * (q 0 - p₁ 0) < (q 1 - p₁ 1) * (c₀ 0 - p₁ 0) := by
            linarith only [hab']
          have hmul : (c₀ 1 - q 1) * (q 0 - p₁ 0) < (q 1 - p₁ 1) * (c₀ 0 - q 0) := by
            linarith only [hlt']
          rw [planarSlope_def q c₀, planarSlope_def p₁ q,
            div_lt_div_iff₀ (sub_pos.mpr htop.1) (sub_pos.mpr hp₁q)]
          exact hmul
        have hcap1 : IsCapSeq (Fin.cons q c) :=
          isCapSeq_cons (by omega) hc.2.1 htop.1 (fun _ ↦ hslp_c₀₁_qc₀)
        have hcap2 : IsCapSeq (Fin.cons p₁ (Fin.cons q c)) :=
          isCapSeq_cons (by omega) hcap1
            (by rw [show (⟨0, by omega⟩ : Fin (n - 2 + 1)) = 0 from rfl, Fin.cons_zero]; exact hp₁q)
            (fun _ ↦ by
              have h0 : (⟨0, by omega⟩ : Fin (n - 2 + 1)) = 0 := rfl
              have h1 : (⟨1, by omega⟩ : Fin (n - 2 + 1)) =
                  (⟨0, by omega⟩ : Fin (n - 2)).succ := rfl
              rw [h0, h1, Fin.cons_zero, Fin.cons_succ]; exact hslp_qc₀_p₁q)
        let seq : Fin (n - 2 + 1 + 1) → EuclideanSpace ℝ (Fin 2) := Fin.cons p₁ (Fin.cons q c)
        have hq_mem : q ∈ Finset.univ.image seq :=
          Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
        rw [isGoodPoint_iff]
        refine ⟨Finset.univ.image seq, hq_mem, ?_, ?_, hcap2.isCap_image.isInPlanarConvexPosition⟩
        · intro x hx
          rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
          rcases hx with ⟨m, rfl⟩
          refine Fin.cases ?_ (fun m' ↦ Fin.cases (Set.mem_insert _ _) ?_ m') m
          · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hp₁_mem)
          · intro k; exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hc_mem k))
        · rw [Finset.card_image_of_injective _ hcap2.injective, Finset.card_fin]; omega
      · obtain ⟨hbelow_r, hbelow_uv⟩ :=
          outer_lower_mid_below cfg hqP hqO hq_low hp₁q hqcR htop hqgen
        let pseq : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p₁, q]
        let qseq : Fin (n - 3) → EuclideanSpace ℝ (Fin 2) := fun k ↦ c ⟨k.1, by omega⟩
        have hpseq_cup : IsCupSeq pseq := ⟨fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hp₁q,
          fun j hj ↦ absurd hj (by omega)⟩
        have hqseq_cap : IsCapSeq qseq :=
          ⟨fun a b hab ↦ hc.2.1.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab)),
            fun j hj ↦ hc.2.1.2 j (by omega)⟩
        have hsep_above : ∀ a b : Fin 2, a < b → ∀ r : Fin (n - 3),
            StrictAboveLine (pseq a) (pseq b) (qseq r) := fun a b hab r ↦ by
          fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
          have hbr := hbelow_r ⟨r.1, by omega⟩
          have hp₁cr : p₁ 0 < qseq r 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
            (lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball i₁ (c ⟨r.1, by omega⟩) (hc_mem ⟨r.1, by omega⟩)) cfg.hdelta_lt)
          change StrictAboveLine p₁ q (c ⟨r.1, by omega⟩)
          rw [strictAboveLine_iff_areaForm_pos hp₁q]
          have heq : stdPlaneOrientation.areaForm (q - p₁) (c ⟨r.1, by omega⟩ - p₁) =
              -(stdPlaneOrientation.areaForm (c ⟨r.1, by omega⟩ - p₁) (q - p₁)) := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
          rw [heq]
          exact neg_pos.mpr ((strictBelowLine_iff_areaForm_neg hp₁cr).mp hbr)
        have hsep_below : ∀ u v : Fin (n - 3), u < v → ∀ r : Fin 2,
            StrictBelowLine (qseq u) (qseq v) (pseq r) := fun u v huv r ↦ by
          fin_cases r
          · exact cfg.height_below i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
              (qseq u) (hc_mem ⟨u.1, by omega⟩) (qseq v) (hc_mem ⟨v.1, by omega⟩)
              (ne_of_apply_ne (· 0) (hc.2.1.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp huv))).ne)
              p₁ hp₁_mem
          · exact hbelow_uv ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ (Fin.mk_lt_mk.mpr (Fin.lt_def.mp huv))
        have hsepX : ∀ r : Fin 2, ∀ s : Fin (n - 3), pseq r 0 ≠ qseq s 0 := fun r s ↦ by
          fin_cases r
          · exact (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
              (lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt)
              (lt_trans (cfg.in_ball i₁ (c ⟨s.1, by omega⟩) (hc_mem ⟨s.1, by omega⟩))
                cfg.hdelta_lt)).ne
          · have hp1 : pseq 1 = q := rfl
            change pseq 1 0 ≠ qseq s 0
            rw [hp1]
            exact hgen.fst_ne (Set.mem_insert q _)
              (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg (hc_mem ⟨s.1, by omega⟩)))
              (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hc_mem ⟨s.1, by omega⟩⟩))
        have hpoly := isStrictlyPosConvex_separatedCupCapPolygon (by omega : 2 ≤ 2)
          (by omega : 2 ≤ n - 3) hpseq_cup hqseq_cap hsep_above hsep_below hsepX
        have hpq0 : pseq ⟨0, by omega⟩ 0 ≠ qseq ⟨0, by omega⟩ 0 :=
          hsepX ⟨0, by omega⟩ ⟨0, by omega⟩
        have hsnoc_cup : IsCupSeq (Fin.snoc pseq cR) := by
          refine isCupSeq_snoc (by omega) hpseq_cup (by change q 0 < cR 0; exact hqcR) (fun _ ↦ ?_)
          change planarSlope p₁ q < planarSlope q cR
          exact (planarSlope_lt_iff_strictBelowLine_mid hp₁q hqcR).mpr (hbelow_r ⟨n - 3, by omega⟩)
        have hsnoc_cap : IsCapSeq (Fin.snoc qseq cR) := by
          refine isCapSeq_snoc (by omega) hqseq_cap
            (hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))) (fun _ ↦ ?_)
          have h2 := hc.2.1.2 (n - 5) (by omega)
          have h5 : (⟨n - 3 - 2, by omega⟩ : Fin (n - 3)) = ⟨n - 5, by omega⟩ :=
            Fin.ext (by simp; omega)
          have h4 : (⟨n - 3 - 1, by omega⟩ : Fin (n - 3)) = ⟨n - 4, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h5, h4]
          simpa only [qseq, cR, show n - 5 + 1 = n - 4 by omega,
            show n - 5 + 2 = n - 3 by omega] using h2
        have hconv := isInPlanarConvexPosition_cupCap_common_right (by omega : 2 ≤ 2)
          (by omega : 2 ≤ n - 3) hpoly hpq0 hsnoc_cup hsnoc_cap
        let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
          insert q ({p₁} ∪ Finset.univ.image c)
        have hG_coe : (G : Set (EuclideanSpace ℝ (Fin 2))) =
            insert cR (Set.range pseq ∪ Set.range qseq) := by
          ext x
          simp only [G, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
            Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_insert_iff,
            Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
          constructor
          · rintro (rfl | rfl | ⟨k, rfl⟩)
            · right; left; exact ⟨⟨1, by omega⟩, rfl⟩
            · right; left; exact ⟨⟨0, by omega⟩, rfl⟩
            · by_cases hk : k.1 = n - 3
              · left; exact congrArg c (Fin.ext (by dsimp; exact hk))
              · right; right; exact ⟨⟨k.1, by omega⟩, rfl⟩
          · rintro (rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩)
            · right; right; exact ⟨⟨n - 3, by omega⟩, rfl⟩
            · fin_cases a
              · right; left; rfl
              · left; rfl
            · right; right; exact ⟨⟨b.1, by omega⟩, rfl⟩
        have hq_G : q ∈ G := Finset.mem_insert_self _ _
        have hG_sub : (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            insert q (cfg.blocksUnion : Set _) := by
          intro x hx
          simp only [G, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
            Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_insert_iff,
            Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hx
          rcases hx with rfl | rfl | ⟨k, rfl⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hp₁_mem)
          · exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hc_mem k))
        have hp₁_not_c : p₁ ∉ Finset.univ.image c := by
          intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
          exact (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega) : i₀ < i₁)
            (lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball i₁ (c k) (hc_mem k)) cfg.hdelta_lt)).ne
            (congrArg (· 0) hk).symm
        have hq_not_uc : q ∉ ({p₁} ∪ Finset.univ.image c : Finset _) := by
          intro h
          rcases Finset.mem_union.mp h with hp1 | hc_m
          · rw [Finset.mem_singleton] at hp1; exact hp₁q.ne' (congrArg (· 0) hp1)
          · rcases Finset.mem_image.mp hc_m with ⟨k, _, rfl⟩
            exact hqP (mem_blocksUnion_of_block cfg (hc_mem k))
        have hG_card : G.card = n := by
          rw [Finset.card_insert_of_notMem hq_not_uc,
            Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hp₁_not_c),
            Finset.card_singleton,
            Finset.card_image_of_injective _ (fun a b h ↦ hc.2.1.1.injective (congrArg (· 0) h)),
            Finset.card_fin]
          omega
        exact isGoodPoint_iff.mpr ⟨G, hq_G, hG_sub, hG_card, hG_coe ▸ hconv⟩
    · have hcₘ_lt_cR : cₘ 0 < cR 0 := hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
      have hcR_line : gonLowerY cfg (q 0) = cR 1 + planarSlope cₘ cR * (q 0 - cR 0) := by
        rw [gonLowerY_def]; dsimp only
        split_ifs with hx1 hx2
        · exact absurd hx1 (not_le.mpr
            ((hc.2.1.1.monotone (Fin.mk_le_mk.mpr (by omega : 1 ≤ n - 3))).trans_lt hcRq))
        · exact absurd hx2 (not_le.mpr (hcₘ_lt_cR.trans hcRq))
        · change cₘ 1 + planarSlope cₘ cR * (q 0 - cₘ 0) =
            cR 1 + planarSlope cₘ cR * (q 0 - cR 0)
          rw [planarSlope_def]; field_simp [(sub_pos.mpr hcₘ_lt_cR).ne']; ring
      have hslp_cRq_cₘR : planarSlope cR q < planarSlope cₘ cR := by
        have hlt : q 1 < cR 1 + planarSlope cₘ cR * (q 0 - cR 0) := hcR_line ▸ hq_low
        rw [planarSlope_def cR q, div_lt_iff₀ (sub_pos.mpr hcRq)]; linarith only [hlt]
      have hcap1 : IsCapSeq (Fin.cons p₁ c) :=
        isCapSeq_cons (by omega) hc.2.1 hp₁c₀ (fun _ ↦ hslp_c₀₁_p₁c₀)
      have hcap2 : IsCapSeq (Fin.snoc (Fin.cons p₁ c) q) :=
        isCapSeq_snoc (by omega) hcap1
          (by
            have hlast : (⟨n - 2 + 1 - 1, by omega⟩ : Fin (n - 2 + 1)) =
                (⟨n - 3, by omega⟩ : Fin (n - 2)).succ := Fin.ext (by simp; omega)
            rw [hlast, Fin.cons_succ]; exact hcRq)
          (fun _ ↦ by
            have hidx1 : (⟨n - 2 + 1 - 2, by omega⟩ : Fin (n - 2 + 1)) =
                (⟨n - 4, by omega⟩ : Fin (n - 2)).succ := Fin.ext (by simp; omega)
            have hidx2 : (⟨n - 2 + 1 - 1, by omega⟩ : Fin (n - 2 + 1)) =
                (⟨n - 3, by omega⟩ : Fin (n - 2)).succ := Fin.ext (by simp; omega)
            rw [hidx1, hidx2, Fin.cons_succ, Fin.cons_succ]; exact hslp_cRq_cₘR)
      let seq : Fin (n - 2 + 1 + 1) → EuclideanSpace ℝ (Fin 2) :=
        Fin.snoc (Fin.cons p₁ c) q
      have hq_mem : q ∈ Finset.univ.image seq :=
        Finset.mem_image.mpr ⟨Fin.last (n - 2 + 1), Finset.mem_univ _, Fin.snoc_last _ _⟩
      rw [isGoodPoint_iff]
      refine ⟨Finset.univ.image seq, hq_mem, ?_, ?_, hcap2.isCap_image.isInPlanarConvexPosition⟩
      · intro x hx
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        rcases hx with ⟨m, rfl⟩
        refine Fin.lastCases (by dsimp only [seq]; rw [Fin.snoc_last]; exact Set.mem_insert _ _)
          (fun m' ↦ by
            dsimp only [seq]; rw [Fin.snoc_castSucc]
            refine Fin.cases ?_ ?_ m'
            · rw [Fin.cons_zero]
              exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hp₁_mem)
            · intro k; rw [Fin.cons_succ]
              exact Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hc_mem k))) m
      · rw [Finset.card_image_of_injective _ hcap2.injective, Finset.card_fin]; omega

end OuterLowerUpper

end Papers.arxiv_2312_01223

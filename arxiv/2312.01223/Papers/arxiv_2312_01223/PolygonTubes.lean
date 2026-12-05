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

public import Papers.arxiv_2312_01223.PolygonRegions

/-!
# Tube Saturation for the Polygon Construction

Formalizes Observation `\label{lem:tubetriangle}` (`main.tex:996-998`) and Proposition
`\label{prop:tube}` (`main.tex:1000-1024`) from Section 5 of Damásdi, Dong, Scheucher, and Zeng,
*Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), showing that every generic new point in any of the
$n$ tube regions `gonLeftCone cfg`, `gonTube cfg i` (`i : Fin (n - 2)`), and `gonRightCone cfg` is
good, all under standard Lean axioms.

## Main declarations

- **Tube triangle observation (`\label{lem:tubetriangle}`, `main.tex:996-998`)**:
  `obs_tube_triangle`.
- **Tube saturation (`\label{prop:tube}`, `main.tex:1000-1024`)**: `prop_tube_good`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section Tubes

private lemma mem_blocksUnion_of_block {n : ℕ} (cfg : GonConfig n) {k : Fin (n - 1)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cfg.blocks k) :
    x ∈ (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) :=
  Finset.mem_coe.mpr ((mem_blocksUnion_iff cfg).mpr ⟨k, hx⟩)

private lemma notMem_convexHull_block_of_tube {n : ℕ} (cfg : GonConfig n) (k : Fin (n - 1))
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion)
    (hqD : q ∉ gonDisksUnion cfg) :
    q ∉ convexHull ℝ (cfg.blocks k : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hn := cfg.hn; have hk := k.2
  by_cases hk0 : k.1 = 0
  · rw [cfg.singleton_left k hk0, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
    rintro rfl
    exact hqP ((mem_blocksUnion_iff cfg).mpr
      ⟨k, by rw [cfg.singleton_left k hk0]; exact Finset.mem_singleton_self _⟩)
  · by_cases hkl : k.1 = n - 2
    · rw [cfg.singleton_right k hkl, Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff]
      rintro rfl
      exact hqP ((mem_blocksUnion_iff cfg).mpr
        ⟨k, by rw [cfg.singleton_right k hkl]; exact Finset.mem_singleton_self _⟩)
    · have hsub : convexHull ℝ (cfg.blocks k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ gonDisk cfg k :=
        (convex_gonDisk cfg k).convexHull_subset_iff.mpr (blocks_subset_gonDisk cfg k)
      intro hmem
      exact hqD ((mem_gonDisksUnion_iff cfg).mpr ⟨k, by omega, by omega, hsub hmem⟩)

/-- **Tube triangle observation (`\label{lem:tubetriangle}`, `main.tex:996-998`)**: every new
generic point `q ∈ gonTube cfg i` (`i : Fin (n - 2)`) lies in the interior of the triangle spanned
by three points `a, b, c ∈ cfg.blocks i ∪ cfg.blocks (i + 1)` (`a 0 < b 0 < c 0`) that are not all
in `cfg.blocks i` and not all in `cfg.blocks (i + 1)`. -/
theorem obs_tube_triangle {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ cfg.blocksUnion) (hqT : q ∈ gonTube cfg i)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      a ∈ (cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set _) ∪
          (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set _) ∧
      b ∈ (cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set _) ∪
          (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set _) ∧
      c ∈ (cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set _) ∪
          (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set _) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a 0 < b 0 ∧ b 0 < c 0 ∧
      (StrictAboveLine a b c ∨ StrictBelowLine a b c) ∧
      ¬ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set _)) ∧
      ¬ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set _)) ∧
      q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • a + w₁ • b + w₂ • c := by
  have hn := cfg.hn; have hi2 := i.2
  rw [mem_gonTube_iff] at hqT
  let A : Set (EuclideanSpace ℝ (Fin 2)) := (cfg.blocks ⟨i.1, by omega⟩ : Set _)
  let B : Set (EuclideanSpace ℝ (Fin 2)) := (cfg.blocks ⟨i.1 + 1, by omega⟩ : Set _)
  have hAB_sub : A ∪ B ⊆ (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro z (hz | hz)
    exacts [mem_blocksUnion_of_block cfg hz, mem_blocksUnion_of_block cfg hz]
  have hinj : Set.InjOn (fun p ↦ p 0) (A ∪ B) := cfg.isPlanarGeneric_blocksUnion.2.mono hAB_sub
  have hqA : q ∉ convexHull ℝ A := notMem_convexHull_block_of_tube cfg _ hqP hqT.2
  have hqB : q ∉ convexHull ℝ B := notMem_convexHull_block_of_tube cfg _ hqP hqT.2
  have hgen : EuclideanSpace.InAffineGeneralPosition (insert q (A ∪ B)) :=
    (isGenericWithRespectTo_iff.mp hqgen).inAffineGeneralPosition.subset
      (Set.insert_subset_insert hAB_sub)
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hline, hnA, hnB, hint, w₀, w₁, w₂,
      hw₀, hw₁, hw₂, hsum, hq_eq⟩ :=
    exists_sorted_triangle_of_mem_convexHull_union hinj hqT.1 hqA hqB hgen
  exact ⟨a, b, c, ha, hb, hc, ne_of_apply_ne (· 0) hab.ne,
    ne_of_apply_ne (· 0) (hab.trans hbc).ne, ne_of_apply_ne (· 0) hbc.ne,
    hab, hbc, hline, hnA, hnB, hint, w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hq_eq⟩

private noncomputable def tubeLeftConeSeq {n : ℕ} (cfg : GonConfig n)
    (q p₁ cL : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    (m : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  let _ := cfg.hn; let _ := m.2
  if m.1 = 0 then q
  else if m.1 = 1 then p₁
  else if m.1 = 2 then cL
  else rep ⟨m.1 - 1, by omega⟩

private lemma exists_good_leftCone {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqL : q ∈ gonLeftCone cfg)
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
  let cR := c ⟨n - 3, by omega⟩
  have hp₁_mem : p₁ ∈ cfg.blocks i₀ := by
    rw [cfg.singleton_left i₀ rfl]; exact Finset.mem_singleton_self p₁
  have hcL_mem : cL ∈ cfg.blocks i₁ := by
    have hmem : cL ∈ Set.range c := Set.mem_range_self _
    rwa [hc_spec.1, Finset.mem_coe] at hmem
  have hcR_mem : cR ∈ cfg.blocks i₁ := by
    have hmem : cR ∈ Set.range c := Set.mem_range_self _
    rwa [hc_spec.1, Finset.mem_coe] at hmem
  have hp₁_ball : dist p₁ (gonCenter i₀) < cfg.eps :=
    lt_trans (cfg.in_ball i₀ p₁ hp₁_mem) cfg.hdelta_lt
  have hcL_ball : dist cL (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ cL hcL_mem) cfg.hdelta_lt
  have hcR_ball : dist cR (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ cR hcR_mem) cfg.hdelta_lt
  have hp₁cL : p₁ 0 < cL 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hp₁_ball hcL_ball
  have hp₁cR : p₁ 0 < cR 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hp₁_ball hcR_ball
  have hcLR : cL 0 < cR 0 := hc_spec.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
  rw [mem_gonLeftCone_iff] at hqL
  rcases hqL with ⟨t₁, t₂, ht₁, ht₂, hq_eq⟩
  have hq_ne_p₁ : q ≠ p₁ := fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₀, h ▸ hp₁_mem⟩)
  have ht12_nz : t₁ ≠ 0 ∨ t₂ ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hq_ne_p₁ (by rw [hq_eq, hnot.1, hnot.2, zero_smul, zero_smul, add_zero, add_zero])
  have hq_lt_p₁ : q 0 < p₁ 0 := by
    have hq0 : q 0 - p₁ 0 = t₁ * (p₁ 0 - cL 0) + t₂ * (p₁ 0 - cR 0) := by
      rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rcases ht12_nz with h1 | h2
    · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁ h1.symm
      nlinarith only [hq0, ht1_pos, ht₂, hp₁cL, hp₁cR]
    · have ht2_pos : 0 < t₂ := lt_of_le_of_ne ht₂ h2.symm
      nlinarith only [hq0, ht₁, ht2_pos, hp₁cL, hp₁cR]
  have harea_swap : stdPlaneOrientation.areaForm (p₁ - q) (cL - q) =
      stdPlaneOrientation.areaForm (cL - p₁) (q - p₁) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have harea_nz : stdPlaneOrientation.areaForm (cL - p₁) (q - p₁) ≠ 0 := by
    rw [← harea_swap]
    exact (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero (Set.mem_insert q _)
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hp₁_mem))
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hcL_mem))
      hq_ne_p₁ (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h ▸ hcL_mem⟩))
      (fun h ↦ hp₁cL.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h))
  have harea_eq : stdPlaneOrientation.areaForm (cL - p₁) (q - p₁) =
      -t₂ * stdPlaneOrientation.areaForm (cL - p₁) (cR - p₁) := by
    have hqp : q - p₁ = t₁ • (p₁ - cL) + t₂ • (p₁ - cR) := by rw [hq_eq]; abel
    rw [hqp]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ fun h0 ↦
    harea_nz (by rw [harea_eq, ← h0, neg_zero, zero_mul])
  have harea_cLR_neg : stdPlaneOrientation.areaForm (cL - p₁) (cR - p₁) < 0 := by
    have hslp_cLR : |planarSlope cL cR| < cfg.eps :=
      cfg.slope_bound i₁ cL hcL_mem cR hcR_mem (ne_of_apply_ne (· 0) hcLR.ne)
    have hslp_p₁cL := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))
      hp₁_ball hcL_ball)
    have hlt_s : planarSlope cL cR < planarSlope p₁ cL := by
      have heps_q := eps_lt_quarter cfg
      have ha1 := (abs_lt.mp hslp_cLR).2
      have ha2 := hslp_p₁cL.1
      have hid : (((i₀.1 : ℝ) + 1) + ((i₁.1 : ℝ) + 1)) = 3 := by
        dsimp [i₀, i₁]; norm_num
      rw [hid] at ha2; linarith only [ha1, ha2, heps_q]
    have hmul : (cL 0 - p₁ 0) * (cR 0 - cL 0) * (planarSlope cL cR - planarSlope p₁ cL) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp₁cL) (sub_pos.mpr hcLR)) (sub_neg.mpr hlt_s)
    rwa [← areaForm_eq_mul_planarSlope_sub hp₁cL.ne hcLR.ne] at hmul
  have harea_pos : 0 < stdPlaneOrientation.areaForm (cL - p₁) (q - p₁) := by
    rw [harea_eq]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht₂_pos) harea_cLR_neg
  have hslp_qp₁cL : planarSlope q p₁ < planarSlope p₁ cL :=
    (areaForm_pos_iff_planarSlope_lt hq_lt_p₁ hp₁cL).mp (harea_swap ▸ harea_pos)
  choose rep hrep_mem using block_nonempty cfg
  let seq := tubeLeftConeSeq cfg q p₁ cL rep
  have hseq_sub : ∀ m : Fin n, seq m ∈ insert q (cfg.blocksUnion : Set _) := fun m ↦ by
    dsimp only [seq, tubeLeftConeSeq]; split_ifs
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hp₁_mem),
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hcL_mem),
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hrep_mem _))]
  have hseq_ball : ∀ (m : Fin n) (hm : 1 ≤ m.1),
      dist (seq m) (gonCenter (n := n) ⟨m.1 - 1, by have := m.2; omega⟩) < cfg.eps :=
    fun m hm ↦ by
    have hm2 := m.2
    dsimp only [seq, tubeLeftConeSeq]; split_ifs with h0 h1 h2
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

private noncomputable def tubeRightConeSeq {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    (m : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  have hn := cfg.hn
  have hm2 := m.2
  if hlt : m.1 < n - 3 then rep ⟨m.1, by omega⟩
  else if m.1 = n - 3 then dL
  else if m.1 = n - 2 then pn
  else q

private lemma tubeRightConeSeq_at_sub3 {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = n - 3) :
    tubeRightConeSeq cfg dL pn q rep m = dL := by
  have hn := cfg.hn; unfold tubeRightConeSeq; split_ifs <;> first | rfl | omega

private lemma tubeRightConeSeq_at_sub2 {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = n - 2) :
    tubeRightConeSeq cfg dL pn q rep m = pn := by
  have hn := cfg.hn; unfold tubeRightConeSeq; split_ifs <;> first | rfl | omega

private lemma tubeRightConeSeq_at_last {n : ℕ} (cfg : GonConfig n)
    (dL pn q : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = n - 1) :
    tubeRightConeSeq cfg dL pn q rep m = q := by
  have hn := cfg.hn; unfold tubeRightConeSeq; split_ifs <;> first | rfl | omega

private lemma exists_good_rightCone {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqR : q ∈ gonRightCone cfg)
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
  let dR := d ⟨n - 3, by omega⟩
  have hpn_mem : pn ∈ cfg.blocks i₂ := by
    rw [cfg.singleton_right i₂ rfl]; exact Finset.mem_singleton_self pn
  have hdL_mem : dL ∈ cfg.blocks i₁ := by
    have hmem : dL ∈ Set.range d := Set.mem_range_self _
    rwa [hd_spec.1, Finset.mem_coe] at hmem
  have hdR_mem : dR ∈ cfg.blocks i₁ := by
    have hmem : dR ∈ Set.range d := Set.mem_range_self _
    rwa [hd_spec.1, Finset.mem_coe] at hmem
  have hpn_ball : dist pn (gonCenter i₂) < cfg.eps :=
    lt_trans (cfg.in_ball i₂ pn hpn_mem) cfg.hdelta_lt
  have hdL_ball : dist dL (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ dL hdL_mem) cfg.hdelta_lt
  have hdR_ball : dist dR (gonCenter i₁) < cfg.eps :=
    lt_trans (cfg.in_ball i₁ dR hdR_mem) cfg.hdelta_lt
  have hdLpn : dL 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hdL_ball hpn_ball
  have hdRpn : dR 0 < pn 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hdR_ball hpn_ball
  have hdLR : dL 0 < dR 0 := hd_spec.2.1.1 (Fin.mk_lt_mk.mpr (by omega))
  rw [mem_gonRightCone_iff] at hqR
  rcases hqR with ⟨t₁, t₂, ht₁, ht₂, hq_eq⟩
  have hq_ne_pn : q ≠ pn := fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₂, h ▸ hpn_mem⟩)
  have ht12_nz : t₁ ≠ 0 ∨ t₂ ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hq_ne_pn (by rw [hq_eq, hnot.1, hnot.2, zero_smul, zero_smul, add_zero, add_zero])
  have hpn_lt_q : pn 0 < q 0 := by
    have hq0 : q 0 - pn 0 = t₁ * (pn 0 - dL 0) + t₂ * (pn 0 - dR 0) := by
      rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rcases ht12_nz with h1 | h2
    · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁ h1.symm
      nlinarith only [hq0, ht1_pos, ht₂, hdLpn, hdRpn]
    · have ht2_pos : 0 < t₂ := lt_of_le_of_ne ht₂ h2.symm
      nlinarith only [hq0, ht₁, ht2_pos, hdLpn, hdRpn]
  have harea_nz : stdPlaneOrientation.areaForm (pn - dL) (q - dL) ≠ 0 :=
    (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hdL_mem))
      (Set.mem_insert_of_mem q (mem_blocksUnion_of_block cfg hpn_mem))
      (Set.mem_insert q _) (fun h ↦ hdLpn.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h))
      (fun h ↦ hqP ((mem_blocksUnion_iff cfg).mpr ⟨i₁, h.symm ▸ hdL_mem⟩)) hq_ne_pn.symm
  have harea_swap_q : stdPlaneOrientation.areaForm (pn - dL) (q - dL) =
      stdPlaneOrientation.areaForm (pn - dL) (q - pn) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have harea_eq : stdPlaneOrientation.areaForm (pn - dL) (q - pn) =
      t₂ * stdPlaneOrientation.areaForm (dR - dL) (pn - dL) := by
    have hqp : q - pn = t₁ • (pn - dL) + t₂ • (pn - dR) := by rw [hq_eq]; abel
    rw [hqp]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ fun h0 ↦
    harea_nz (by rw [harea_swap_q, harea_eq, ← h0, zero_mul])
  have harea_dLR_pos : 0 < stdPlaneOrientation.areaForm (dR - dL) (pn - dL) := by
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
  have harea_pos : 0 < stdPlaneOrientation.areaForm (pn - dL) (q - dL) := by
    rw [harea_swap_q, harea_eq]; exact mul_pos ht₂_pos harea_dLR_pos
  have hslp_dLpnq : planarSlope dL pn < planarSlope pn q :=
    (areaForm_pos_iff_planarSlope_lt hdLpn hpn_lt_q).mp harea_pos
  choose rep hrep_mem using block_nonempty cfg
  let seq := tubeRightConeSeq cfg dL pn q rep
  have hseq_sub : ∀ m : Fin n, seq m ∈ insert q (cfg.blocksUnion : Set _) := fun m ↦ by
    dsimp only [seq, tubeRightConeSeq]; split_ifs
    exacts [Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hrep_mem _)),
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hdL_mem),
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hpn_mem), Set.mem_insert _ _]
  have hseq_ball : ∀ (m : Fin n) (hm : m.1 ≤ n - 2),
      dist (seq m) (gonCenter (n := n) ⟨m.1, by omega⟩) < cfg.eps := fun m hm ↦ by
    dsimp only [seq, tubeRightConeSeq]; split_ifs with h0 h1 h2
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
      have h0 : seq ⟨n - 2, by omega⟩ = pn :=
        tubeRightConeSeq_at_sub2 cfg dL pn q rep rfl
      have h1 : seq ⟨n - 2 + 1, hm⟩ = q :=
        tubeRightConeSeq_at_last cfg dL pn q rep (by dsimp; omega)
      rw [h0, h1]; exact hpn_lt_q
    · exact ball_fst_lt cfg (i := ⟨m, by omega⟩) (j := ⟨m + 1, by omega⟩)
        (Fin.mk_lt_mk.mpr (by omega))
        (hseq_ball ⟨m, by omega⟩ (by dsimp; omega))
        (hseq_ball ⟨m + 1, hm⟩ (by dsimp; omega))
  have hseq_cup : IsCupSeq seq := by
    refine ⟨hseq_mono, fun j hj ↦ ?_⟩
    by_cases hjl : j + 2 = n - 1
    · have h0 : seq ⟨j, by omega⟩ = dL :=
        tubeRightConeSeq_at_sub3 cfg dL pn q rep (by dsimp; omega)
      have h1 : seq ⟨j + 1, by omega⟩ = pn :=
        tubeRightConeSeq_at_sub2 cfg dL pn q rep (by dsimp; omega)
      have h2 : seq ⟨j + 2, hj⟩ = q :=
        tubeRightConeSeq_at_last cfg dL pn q rep (by dsimp; omega)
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
      tubeRightConeSeq_at_last cfg dL pn q rep rfl⟩
  rw [isGoodPoint_iff]
  refine ⟨Finset.univ.image seq, hq_G, ?_, ?_, hseq_cup.isCup_image.isInPlanarConvexPosition⟩
  · intro x hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    rcases hx with ⟨m, rfl⟩; exact hseq_sub m
  · rw [Finset.card_image_of_injective _ hseq_cup.injective, Finset.card_fin]

private noncomputable def tubeInteriorSeq {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (u q v : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    (m : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  have hn := cfg.hn
  have hi2 := i.2
  have hm2 := m.2
  if hlt : m.1 < i.1 then rep ⟨m.1, by omega⟩
  else if m.1 = i.1 then u
  else if m.1 = i.1 + 1 then q
  else if m.1 = i.1 + 2 then v
  else rep ⟨m.1 - 1, by omega⟩

private lemma tubeInteriorSeq_lt {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (u q v : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 < i.1) :
    tubeInteriorSeq cfg i u q v rep m = rep ⟨m.1, by have := cfg.hn; have := i.2; omega⟩ := by
  unfold tubeInteriorSeq; split_ifs; rfl

private lemma tubeInteriorSeq_eq {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (u q v : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = i.1) :
    tubeInteriorSeq cfg i u q v rep m = u := by
  unfold tubeInteriorSeq; split_ifs <;> first | rfl | omega

private lemma tubeInteriorSeq_succ1 {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (u q v : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = i.1 + 1) :
    tubeInteriorSeq cfg i u q v rep m = q := by
  unfold tubeInteriorSeq; split_ifs <;> first | rfl | omega

private lemma tubeInteriorSeq_succ2 {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (u q v : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : m.1 = i.1 + 2) :
    tubeInteriorSeq cfg i u q v rep m = v := by
  unfold tubeInteriorSeq; split_ifs <;> first | rfl | omega

private lemma tubeInteriorSeq_gt {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (u q v : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    {m : Fin n} (hm : i.1 + 2 < m.1) :
    tubeInteriorSeq cfg i u q v rep m =
      rep ⟨m.1 - 1, by have := cfg.hn; have := m.2; omega⟩ := by
  unfold tubeInteriorSeq; split_ifs <;> first | rfl | omega

private def tubeInteriorIdx (n : ℕ) (i : Fin (n - 2)) (m : Fin n) : Fin (n - 1) :=
  ⟨if m.1 ≤ i.1 then m.1 else m.1 - 1, by
    have hm := m.2; have hi := i.2; split_ifs <;> omega⟩

private lemma exists_good_tube_of_cup_step {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    {q u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hv : v ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (huq : u 0 < q 0) (hqv : q 0 < v 0) (hslp_mid : planarSlope u q < planarSlope q v)
    (hslp_left : ∀ _ : 1 ≤ i.1,
      ∀ e₀ ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; have := cfg.hn; omega⟩,
      planarSlope e₀ u < planarSlope u q)
    (hslp_right : ∀ hi_lt : i.1 + 2 < n - 1, ∀ d ∈ cfg.blocks ⟨i.1 + 2, hi_lt⟩,
      planarSlope q v < planarSlope v d) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn; have hi2 := i.2
  choose rep hrep_mem using block_nonempty cfg
  let seq := tubeInteriorSeq cfg i u q v rep
  have hseq_sub : ∀ m : Fin n, seq m ∈ insert q (cfg.blocksUnion : Set _) := fun m ↦ by
    dsimp only [seq, tubeInteriorSeq]; split_ifs
    exacts [Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hrep_mem _)),
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hu), Set.mem_insert _ _,
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg hv),
      Set.mem_insert_of_mem _ (mem_blocksUnion_of_block cfg (hrep_mem _))]
  have hseq_ball : ∀ (m : Fin n) (hm : m.1 ≠ i.1 + 1),
      dist (seq m) (gonCenter (n := n) (tubeInteriorIdx n i m)) < cfg.eps := fun m hm ↦ by
    have hm2 := m.2
    by_cases h0 : m.1 < i.1
    · rw [show seq m = rep ⟨m.1, by omega⟩ from tubeInteriorSeq_lt cfg i u q v rep h0]
      have hidx : (⟨m.1, by omega⟩ : Fin (n - 1)) = tubeInteriorIdx n i m :=
        Fin.ext (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
      rw [← hidx]; exact lt_trans (cfg.in_ball _ _ (hrep_mem _)) cfg.hdelta_lt
    · by_cases h1 : m.1 = i.1
      · rw [show seq m = u from tubeInteriorSeq_eq cfg i u q v rep h1]
        have hidx : (⟨i.1, by omega⟩ : Fin (n - 1)) = tubeInteriorIdx n i m :=
          Fin.ext (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
        rw [← hidx]; exact lt_trans (cfg.in_ball _ _ hu) cfg.hdelta_lt
      · by_cases h3 : m.1 = i.1 + 2
        · rw [show seq m = v from tubeInteriorSeq_succ2 cfg i u q v rep h3]
          have hidx : (⟨i.1 + 1, by omega⟩ : Fin (n - 1)) = tubeInteriorIdx n i m :=
            Fin.ext (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
          rw [← hidx]; exact lt_trans (cfg.in_ball _ _ hv) cfg.hdelta_lt
        · have hgt : i.1 + 2 < m.1 := by omega
          rw [show seq m = rep ⟨m.1 - 1, by omega⟩ from
            tubeInteriorSeq_gt cfg i u q v rep hgt]
          have hidx : (⟨m.1 - 1, by omega⟩ : Fin (n - 1)) = tubeInteriorIdx n i m :=
            Fin.ext (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
          rw [← hidx]; exact lt_trans (cfg.in_ball _ _ (hrep_mem _)) cfg.hdelta_lt
  have hseq_mono : StrictMono (fun m ↦ seq m 0) := by
    refine strictMono_fin_of_lt_succ fun m hm ↦ ?_
    by_cases hmi : m = i.1
    · subst hmi
      have h0 : seq ⟨i.1, by omega⟩ = u :=
        tubeInteriorSeq_eq cfg i u q v rep rfl
      have h1 : seq ⟨i.1 + 1, hm⟩ = q :=
        tubeInteriorSeq_succ1 cfg i u q v rep rfl
      rw [h0, h1]; exact huq
    · by_cases hmi1 : m = i.1 + 1
      · subst hmi1
        have h0 : seq ⟨i.1 + 1, by omega⟩ = q :=
          tubeInteriorSeq_succ1 cfg i u q v rep rfl
        have h1 : seq ⟨(i.1 + 1) + 1, hm⟩ = v :=
          tubeInteriorSeq_succ2 cfg i u q v rep rfl
        rw [h0, h1]; exact hqv
      · have hidx : tubeInteriorIdx n i ⟨m, by omega⟩ < tubeInteriorIdx n i ⟨m + 1, hm⟩ :=
          Fin.mk_lt_mk.mpr (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
        exact ball_fst_lt cfg hidx (hseq_ball ⟨m, by omega⟩ (by dsimp; exact hmi1))
          (hseq_ball ⟨m + 1, hm⟩ (by dsimp; omega))
  have hseq_cup : IsCupSeq seq := by
    refine ⟨hseq_mono, fun j hj ↦ ?_⟩
    by_cases hj1 : j + 1 = i.1
    · have h0 : seq ⟨j, by omega⟩ = rep ⟨i.1 - 1, by omega⟩ := by
        have hlt : (⟨j, by omega⟩ : Fin n).1 < i.1 := by dsimp; omega
        dsimp only [seq]; rw [tubeInteriorSeq_lt cfg i u q v rep hlt]
        congr 1; exact Fin.ext (by dsimp; omega)
      have h1 : seq ⟨j + 1, by omega⟩ = u :=
        tubeInteriorSeq_eq cfg i u q v rep (by dsimp; omega)
      have h2 : seq ⟨j + 2, hj⟩ = q :=
        tubeInteriorSeq_succ1 cfg i u q v rep (by dsimp; omega)
      rw [h0, h1, h2]; exact hslp_left (by omega) _ (hrep_mem _)
    · by_cases hj2 : j = i.1
      · have h0 : seq ⟨j, by omega⟩ = u :=
          tubeInteriorSeq_eq cfg i u q v rep (by dsimp; omega)
        have h1 : seq ⟨j + 1, by omega⟩ = q :=
          tubeInteriorSeq_succ1 cfg i u q v rep (by dsimp; omega)
        have h2 : seq ⟨j + 2, hj⟩ = v :=
          tubeInteriorSeq_succ2 cfg i u q v rep (by dsimp; omega)
        rw [h0, h1, h2]; exact hslp_mid
      · by_cases hj3 : j = i.1 + 1
        · have h0 : seq ⟨j, by omega⟩ = q :=
            tubeInteriorSeq_succ1 cfg i u q v rep (by dsimp; omega)
          have h1 : seq ⟨j + 1, by omega⟩ = v :=
            tubeInteriorSeq_succ2 cfg i u q v rep (by dsimp; omega)
          have h2 : seq ⟨j + 2, hj⟩ = rep ⟨i.1 + 2, by omega⟩ := by
            have hgt : i.1 + 2 < (⟨j + 2, hj⟩ : Fin n).1 := by dsimp; omega
            dsimp only [seq]; rw [tubeInteriorSeq_gt cfg i u q v rep hgt]
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [h0, h1, h2]; exact hslp_right (by omega) _ (hrep_mem _)
        · have hidx01 : tubeInteriorIdx n i ⟨j, by omega⟩ <
              tubeInteriorIdx n i ⟨j + 1, by omega⟩ :=
            Fin.mk_lt_mk.mpr (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
          have hidx12 : tubeInteriorIdx n i ⟨j + 1, by omega⟩ <
              tubeInteriorIdx n i ⟨j + 2, hj⟩ :=
            Fin.mk_lt_mk.mpr (by dsimp [tubeInteriorIdx]; split_ifs <;> omega)
          have hs1 := abs_lt.mp (planarSlope_ball_near cfg _ _ hidx01
            (hseq_ball ⟨j, by omega⟩ (by dsimp; exact hj3))
            (hseq_ball ⟨j + 1, by omega⟩ (by dsimp; omega)))
          have hs2 := abs_lt.mp (planarSlope_ball_near cfg _ _ hidx12
            (hseq_ball ⟨j + 1, by omega⟩ (by dsimp; omega))
            (hseq_ball ⟨j + 2, hj⟩ (by dsimp; omega)))
          have hgap : ((((tubeInteriorIdx n i ⟨j, by omega⟩).1 : ℝ) + 1) +
              (((tubeInteriorIdx n i ⟨j + 1, by omega⟩).1 : ℝ) + 1)) + 1 ≤
              ((((tubeInteriorIdx n i ⟨j + 1, by omega⟩).1 : ℝ) + 1) +
              (((tubeInteriorIdx n i ⟨j + 2, hj⟩).1 : ℝ) + 1)) := by
            exact_mod_cast (by
              dsimp [tubeInteriorIdx]; split_ifs <;> omega :
                ((tubeInteriorIdx n i ⟨j, by omega⟩).1 + 1) +
                  ((tubeInteriorIdx n i ⟨j + 1, by omega⟩).1 + 1) + 1 ≤
                ((tubeInteriorIdx n i ⟨j + 1, by omega⟩).1 + 1) +
                  ((tubeInteriorIdx n i ⟨j + 2, hj⟩).1 + 1))
          linarith only [hs1.2, hs2.1, hgap]
  have hq_G : q ∈ Finset.univ.image seq := by
    refine Finset.mem_image.mpr ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact tubeInteriorSeq_succ1 cfg i u q v rep rfl
  rw [isGoodPoint_iff]
  refine ⟨Finset.univ.image seq, hq_G, ?_, ?_, hseq_cup.isCup_image.isInPlanarConvexPosition⟩
  · intro x hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    rcases hx with ⟨m, rfl⟩; exact hseq_sub m
  · rw [Finset.card_image_of_injective _ hseq_cup.injective, Finset.card_fin]

private lemma tube_left_pair_left_step {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (hi1 : 1 ≤ i.1) {q a b c e₀ : EuclideanSpace ℝ (Fin 2)} (hqD : q ∉ gonDisksUnion cfg)
    (ha : a ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hc : c ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (he₀ : e₀ ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; have := cfg.hn; omega⟩)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (haq : a 0 < q 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hq_eq : q = w₀ • a + w₁ • b + w₂ • c) :
    planarSlope e₀ a < planarSlope a q := by
  have hn := cfg.hn; have hi2 := i.2
  let m : ℝ := planarSlope e₀ a
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1 - (a 1 + m * (z 0 - a 0))
  have hf_aff : f q = w₀ * f a + w₁ * f b + w₂ * f c := by
    dsimp [f]; rw [hq_eq]
    have hwsum : w₀ + w₁ + w₂ = 1 := hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (a 1 - m * a 0) * hwsum
  have hfa : f a = 0 := by dsimp [f]; ring
  have he₀_ball : dist e₀ (gonCenter (n := n) ⟨i.1 - 1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ e₀ he₀) cfg.hdelta_lt
  have ha_ball : dist a (gonCenter (n := n) ⟨i.1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt
  have hb_ball : dist b (gonCenter (n := n) ⟨i.1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt
  have hc_ball : dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ c hc) cfg.hdelta_lt
  have he₀a : e₀ 0 < a 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) he₀_ball ha_ball
  have hac : a 0 < c 0 := hab.trans hbc
  have hslp_e₀a : planarSlope e₀ a < planarSlope a c := by
    have h1 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) he₀_ball ha_ball)
    have h2 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) ha_ball hc_ball)
    have hgap : ((((i.1 - 1 : ℕ) : ℝ) + 1) + ((i.1 : ℝ) + 1)) + 1 ≤
        (((i.1 : ℝ) + 1) + (((i.1 + 1 : ℕ) : ℝ) + 1)) := by
      exact_mod_cast (by omega : ((i.1 - 1) + 1) + (i.1 + 1) + 1 ≤ (i.1 + 1) + ((i.1 + 1) + 1))
    linarith only [h1.2, h2.1, hgap]
  have hfc : 0 < f c := by
    have hid : f c = (c 0 - a 0) * (planarSlope a c - planarSlope e₀ a) := by
      dsimp [f, m]; rw [planarSlope_def a c]; field_simp [(sub_pos.mpr hac).ne']; ring
    rw [hid]; exact mul_pos (sub_pos.mpr hac) (sub_pos.mpr hslp_e₀a)
  have hfq : 0 < f q := by
    by_contra hle; push Not at hle
    have hfb_neg : f b < 0 := by nlinarith only [hf_aff, hfa, hfc, hle, hw₁, hw₂]
    let t : ℝ := (-f b) / (f c - f b)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hfb_neg) (sub_pos.mpr (hfb_neg.trans hfc))
    let x := (1 - t) • b + t • c
    have hfx : f x = 0 := by
      have hx0 : x 0 = (1 - t) * b 0 + t * c 0 := rfl
      have hx1 : x 1 = (1 - t) * b 1 + t * c 1 := rfl
      have hfx' : f x = (1 - t) * f b + t * f c := by
        dsimp [f]; rw [hx0, hx1]; ring
      rw [hfx']; dsimp [t]; field_simp [(sub_pos.mpr (hfb_neg.trans hfc)).ne']; ring
    have hxe₀a : x ∈ line[ℝ, e₀, a] := by
      rw [mem_spannedLine_iff_of_ne he₀a.ne]
      have hm' : e₀ 1 + m * (a 0 - e₀ 0) = a 1 := by
        dsimp [m]; rw [planarSlope_def]; field_simp [(sub_pos.mpr he₀a).ne']; ring
      have hfx0 : x 1 = a 1 + m * (x 0 - a 0) := by dsimp [f] at hfx; linarith only [hfx]
      rw [hfx0, ← hm']; dsimp [m]; ring
    have hxbc : x ∈ line[ℝ, b, c] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨t, ext_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp [x, AffineMap.lineMap_apply]; ring
      · simp [x, AffineMap.lineMap_apply]; ring
    have hidx_i : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx_i1 : (⟨i.1 - 1 + 2, by omega⟩ : Fin (n - 1)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hx_disk : x ∈ gonDisk cfg ⟨i.1, by omega⟩ :=
      (mem_gonDisk_iff cfg _).mpr (by
        rw [← hidx_i]
        exact cfg.inter_in_ball (i.1 - 1) (by omega) e₀ he₀
          a (hidx_i.symm ▸ ha) b (hidx_i.symm ▸ hb) c (hidx_i1.symm ▸ hc) x hxe₀a hxbc)
    let α₀ : ℝ := w₀
    let α₁ : ℝ := w₁ - w₂ * (1 - t) / t
    let α₂ : ℝ := w₂ / t
    have hα₁ : 0 ≤ α₁ := by
      dsimp [α₁, t]
      have hmul : w₂ * (f c / (-f b)) ≤ w₁ := by
        rw [mul_div_assoc', div_le_iff₀ (neg_pos.mpr hfb_neg)]
        nlinarith only [hf_aff, hfa, hle]
      have heq : w₂ * (1 - -f b / (f c - f b)) / (-f b / (f c - f b)) =
          w₂ * (f c / (-f b)) := by
        field_simp [(sub_pos.mpr (hfb_neg.trans hfc)).ne', (neg_pos.mpr hfb_neg).ne']; ring
      linarith only [hmul, heq]
    have hα_sum : α₀ + α₁ + α₂ = 1 := by
      rw [show α₀ + α₁ + α₂ = w₀ + w₁ + w₂ by
        dsimp [α₀, α₁, α₂]; field_simp [ht_pos.ne']; ring, hsum]
    have hq_comb : q = α₀ • a + α₁ • b + α₂ • x := by
      dsimp [α₀, α₁, α₂, x]
      apply ext_fin_two.mpr; constructor
      · rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']; ring
      · rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']; ring
    have hq_conv : q ∈ convexHull ℝ ({a, b, x} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hcomb : Finset.univ.affineCombination ℝ ![a, b, x] ![α₀, α₁, α₂] = q := by
        have hs : ∑ m : Fin 3, ![α₀, α₁, α₂] m = 1 := by
          simpa [Fin.sum_univ_three] using hα_sum
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hs, Fin.sum_univ_three]
        simpa [add_assoc] using hq_comb.symm
      rw [← hcomb]
      refine convexHull_mono (Set.range_subset_iff.mpr fun m ↦ by fin_cases m <;> simp)
        (affineCombination_mem_convexHull
          (fun m _ ↦ by fin_cases m <;> [exact hw₀.le; exact hα₁; exact (div_pos hw₂ ht_pos).le])
          (by simpa [Fin.sum_univ_three] using hα_sum))
    have hsub_disk : convexHull ℝ ({a, b, x} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        gonDisk cfg ⟨i.1, by omega⟩ :=
      (convex_gonDisk cfg _).convexHull_subset_iff.mpr fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      exacts [(mem_gonDisk_iff cfg _).mpr ha_ball, (mem_gonDisk_iff cfg _).mpr hb_ball, hx_disk]
    exact hqD ((mem_gonDisksUnion_iff cfg).mpr
      ⟨⟨i.1, by omega⟩, hi1, by dsimp; omega, hsub_disk hq_conv⟩)
  have habove : StrictAboveLine e₀ a q :=
    strictAboveLine_iff.mpr ⟨he₀a.ne, by
      have hid : e₀ 1 + planarSlope e₀ a * (q 0 - e₀ 0) = a 1 + m * (q 0 - a 0) := by
        dsimp [m]; rw [planarSlope_def]; field_simp [(sub_pos.mpr he₀a).ne']; ring
      rw [hid]; dsimp [f] at hfq; linarith only [hfq]⟩
  exact (areaForm_pos_iff_planarSlope_lt he₀a haq).mp
    ((strictAboveLine_iff_areaForm_pos he₀a).mp habove)

private lemma exists_good_tube_left_pair {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    {q a b c : EuclideanSpace ℝ (Fin 2)} (hqD : q ∉ gonDisksUnion cfg)
    (ha : a ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hc : c ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hab : a 0 < b 0) (hbc : b 0 < c 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hq_eq : q = w₀ • a + w₁ • b + w₂ • c) :
    IsGoodPoint cfg.blocksUnion n q := by
  have hn := cfg.hn; have hi2 := i.2
  have habc : StrictAboveLine a b c :=
    cfg.height_above ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      a ha b hb (ne_of_apply_ne (· 0) hab.ne) c hc
  obtain ⟨haq, hqc, hslp_aq_ac, hslp_ac_qc, hslp_qc_bc⟩ :=
    slope_chain_of_mem_pos_barycentric_triangle hab hbc habc hw₀ hw₁ hw₂ hsum hq_eq
  have hslp_aq_qc := hslp_aq_ac.trans hslp_ac_qc
  refine exists_good_tube_of_cup_step cfg i ha hc haq hqc hslp_aq_qc ?_ ?_
  · intro hi1 e₀ he₀
    exact tube_left_pair_left_step cfg i hi1 hqD ha hb hc he₀ hab hbc haq hw₀ hw₁ hw₂ hsum hq_eq
  · intro hid d hd
    have hb_ball : dist b (gonCenter (n := n) ⟨i.1, by omega⟩) < cfg.eps :=
      lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt
    have hc_ball : dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps :=
      lt_trans (cfg.in_ball _ c hc) cfg.hdelta_lt
    have hd_ball : dist d (gonCenter (n := n) ⟨i.1 + 2, hid⟩) < cfg.eps :=
      lt_trans (cfg.in_ball _ d hd) cfg.hdelta_lt
    have h1 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) hb_ball hc_ball)
    have h2 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1 + 1, by omega⟩ ⟨i.1 + 2, hid⟩
      (Fin.mk_lt_mk.mpr (by omega)) hc_ball hd_ball)
    have hgap : (((i.1 : ℝ) + 1) + (((i.1 + 1 : ℕ) : ℝ) + 1)) + 1 ≤
        ((((i.1 + 1 : ℕ) : ℝ) + 1) + (((i.1 + 2 : ℕ) : ℝ) + 1)) := by
      exact_mod_cast (by
        omega : (i.1 + 1) + ((i.1 + 1) + 1) + 1 ≤ ((i.1 + 1) + 1) + ((i.1 + 2) + 1))
    exact lt_trans hslp_qc_bc (by linarith only [h1.2, h2.1, hgap])

private lemma tube_right_pair_qb {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    {q a b c : EuclideanSpace ℝ (Fin 2)} (hqD : q ∉ gonDisksUnion cfg)
    (ha : a ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hc : c ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hbc : b 0 < c 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hq_eq : q = w₀ • a + w₁ • b + w₂ • c) :
    q 0 < b 0 := by
  have hn := cfg.hn; have hi2 := i.2
  have ha_ball : dist a (gonCenter (n := n) ⟨i.1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt
  have hb_ball : dist b (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt
  have hq_not_disk : ¬ dist q (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps := fun hmem ↦ by
    by_cases hlast : i.1 + 1 = n - 2
    · have hceq := cfg.singleton_right ⟨i.1 + 1, by omega⟩ hlast
      have hbeq : b = gonCenter (n := n) ⟨i.1 + 1, by omega⟩ := by
        rw [hceq, Finset.mem_singleton] at hb; exact hb
      have hceq' : c = gonCenter (n := n) ⟨i.1 + 1, by omega⟩ := by
        rw [hceq, Finset.mem_singleton] at hc; exact hc
      exact hbc.ne (by rw [hbeq, hceq'])
    · exact hqD ((mem_gonDisksUnion_iff cfg).mpr
        ⟨⟨i.1 + 1, by omega⟩, by dsimp; omega, by dsimp; omega, (mem_gonDisk_iff cfg _).mpr hmem⟩)
  have hda : dist a (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) ≤ 2 * (n : ℝ) + 1 := by
    have ha_d := abs_lt.mp (block_coord_bounds cfg ⟨i.1, by omega⟩ ha_ball).1
    have ha_d1 := abs_lt.mp (block_coord_bounds cfg ⟨i.1, by omega⟩ ha_ball).2
    have hc0 : gonCenter (n := n) ⟨i.1 + 1, by omega⟩ 0 = ((i.1 : ℝ) + 2) := by
      simp [gonCenter_apply_zero]; ring
    have hc1 : gonCenter (n := n) ⟨i.1 + 1, by omega⟩ 1 = ((i.1 : ℝ) + 2) ^ 2 := by
      simp [gonCenter_apply_one]; ring
    have hle_sum : dist a (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) ≤
        |a 0 - ((i.1 : ℝ) + 2)| + |a 1 - ((i.1 : ℝ) + 2) ^ 2| := by
      have hsq : dist a (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) ^ 2 ≤
          (|a 0 - ((i.1 : ℝ) + 2)| + |a 1 - ((i.1 : ℝ) + 2) ^ 2|) ^ 2 := by
        rw [dist_sq_eq, hc0, hc1, ← sq_abs (a 0 - ((i.1 : ℝ) + 2)),
          ← sq_abs (a 1 - ((i.1 : ℝ) + 2) ^ 2)]
        nlinarith only [abs_nonneg (a 0 - ((i.1 : ℝ) + 2)),
          abs_nonneg (a 1 - ((i.1 : ℝ) + 2) ^ 2)]
      rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    have hin : (i.1 : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i.1 + 2 ≤ n)
    have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    have heps_h : cfg.eps < 1 / 4 := eps_lt_quarter cfg
    have h0b : |a 0 - ((i.1 : ℝ) + 2)| < 1 + cfg.eps := by
      rw [abs_lt]; constructor <;> linarith only [ha_d.1, ha_d.2]
    have h1b : |a 1 - ((i.1 : ℝ) + 2) ^ 2| < 2 * (n : ℝ) - 1 + cfg.eps := by
      rw [abs_lt]; constructor <;> nlinarith only [ha_d1.1, ha_d1.2, hin, hi0]
    linarith only [hle_sum, h0b, h1b, heps_h]
  have hdb : dist b (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.delta := cfg.in_ball _ b hb
  have hdc : dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.delta := cfg.in_ball _ c hc
  have hq_dist : dist q (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) ≤
      w₀ * dist a (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
        w₁ * dist b (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
        w₂ * dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) := by
    have hdiff : q - gonCenter (n := n) ⟨i.1 + 1, by omega⟩ =
        w₀ • (a - gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
        w₁ • (b - gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
        w₂ • (c - gonCenter (n := n) ⟨i.1 + 1, by omega⟩) := by
      ext m
      have hq' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z m) hq_eq
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hq' ⊢
      rw [hq']
      linear_combination (gonCenter (n := n) ⟨i.1 + 1, by omega⟩ m) * hsum
    rw [dist_eq_norm, hdiff]
    calc ‖w₀ • (a - gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
            w₁ • (b - gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
            w₂ • (c - gonCenter (n := n) ⟨i.1 + 1, by omega⟩)‖
        ≤ ‖w₀ • (a - gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
            w₁ • (b - gonCenter (n := n) ⟨i.1 + 1, by omega⟩)‖ +
            ‖w₂ • (c - gonCenter (n := n) ⟨i.1 + 1, by omega⟩)‖ := norm_add_le _ _
      _ ≤ (‖w₀ • (a - gonCenter (n := n) ⟨i.1 + 1, by omega⟩)‖ +
            ‖w₁ • (b - gonCenter (n := n) ⟨i.1 + 1, by omega⟩)‖) +
            ‖w₂ • (c - gonCenter (n := n) ⟨i.1 + 1, by omega⟩)‖ := by gcongr; exact norm_add_le _ _
      _ = w₀ * dist a (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
            w₁ * dist b (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) +
            w₂ * dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) := by
          simp only [norm_smul, Real.norm_of_nonneg hw₀.le, Real.norm_of_nonneg hw₁.le,
            Real.norm_of_nonneg hw₂.le, dist_eq_norm]
  have heps_le := not_lt.mp hq_not_disk
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hw₀_lb : cfg.eps < (4 * (n : ℝ) + 2) * w₀ := by
    have h1 : cfg.eps ≤ w₀ * (2 * (n : ℝ) + 1) + (w₁ + w₂) * cfg.delta := by
      nlinarith only [heps_le, hq_dist, hda, hdb, hdc, hw₀, hw₁, hw₂]
    have h2 : (w₁ + w₂) * cfg.delta ≤ cfg.delta :=
      mul_le_of_le_one_left cfg.hdelta_pos.le (by linarith only [hsum, hw₀])
    have h3 : 64 * 25 * cfg.delta ≤ cfg.eps := by
      have h25 : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn5]
      nlinarith only [cfg.hdelta_small, cfg.hdelta_pos, h25]
    linarith only [h1, h2, h3, cfg.heps_pos]
  have hba0 : 1 / 2 < b 0 - a 0 := by
    have ha0 := abs_lt.mp (block_coord_bounds cfg ⟨i.1, by omega⟩ ha_ball).1
    have hb0 := abs_lt.mp (block_coord_bounds cfg ⟨i.1 + 1, by omega⟩ hb_ball).1
    have heps_q := eps_lt_quarter cfg
    have hid : ((i.1 + 1 : ℕ) : ℝ) + 1 = ((i.1 : ℝ) + 1) + 1 := by push_cast; ring
    linarith only [ha0.2, hb0.1, heps_q, hid]
  have hbc0 : b 0 - c 0 > -2 * cfg.delta := by
    have hfst : ∀ u v : EuclideanSpace ℝ (Fin 2), |u 0 - v 0| ≤ dist u v := fun u v ↦ by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hdb0 := (abs_lt.mp ((hfst b _).trans_lt hdb)).1
    have hdc0 := (abs_lt.mp ((hfst c _).trans_lt hdc)).2
    linarith only [hdb0, hdc0]
  have hbq_eq : b 0 - q 0 = w₀ * (b 0 - a 0) + w₂ * (b 0 - c 0) := by
    rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(b 0) * hsum
  have hmul_w2 : w₂ * (b 0 - c 0) ≥ -2 * cfg.delta := by
    have hle1 : w₂ ≤ 1 := by linarith only [hsum, hw₀, hw₁]
    nlinarith only [hbc0, hw₂, hle1, cfg.hdelta_pos]
  have h1 : 1 / 2 * w₀ > 2 * cfg.delta := by
    have hsq : 16 * (n : ℝ) * (n : ℝ) ≥ 4 * (n : ℝ) + 2 := by nlinarith only [hn5]
    have h64 : 64 * (n : ℝ) ^ 2 * cfg.delta ≤ cfg.eps := cfg.hdelta_small
    nlinarith only [hw₀_lb, hsq, h64, cfg.hdelta_pos]
  nlinarith only [hbq_eq, hba0, hw₀, hmul_w2, h1]

private lemma tube_right_pair_right_step {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    (hid : i.1 + 2 < n - 1) {q a b c d : EuclideanSpace ℝ (Fin 2)} (hqD : q ∉ gonDisksUnion cfg)
    (ha : a ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hc : c ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hd : d ∈ cfg.blocks ⟨i.1 + 2, hid⟩)
    (hab : a 0 < b 0) (hqb : q 0 < b 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hq_eq : q = w₀ • a + w₁ • b + w₂ • c) :
    planarSlope q b < planarSlope b d := by
  have hn := cfg.hn; have hi2 := i.2
  have ha_ball : dist a (gonCenter (n := n) ⟨i.1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt
  have hb_ball : dist b (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt
  have hc_ball : dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ c hc) cfg.hdelta_lt
  have hd_ball : dist d (gonCenter (n := n) ⟨i.1 + 2, hid⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ d hd) cfg.hdelta_lt
  let m : ℝ := planarSlope b d
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1 - (b 1 + m * (z 0 - b 0))
  have hg_aff : g q = w₀ * g a + w₁ * g b + w₂ * g c := by
    dsimp [g]; rw [hq_eq]
    have hwsum : w₀ + w₁ + w₂ = 1 := hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (b 1 - m * b 0) * hwsum
  have hgb : g b = 0 := by dsimp [g]; ring
  have hbd : b 0 < d 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hb_ball hd_ball
  have hslp_ab_bd : planarSlope a b < planarSlope b d := by
    have h1 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) ha_ball hb_ball)
    have h2 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1 + 1, by omega⟩ ⟨i.1 + 2, hid⟩
      (Fin.mk_lt_mk.mpr (by omega)) hb_ball hd_ball)
    have hgap : (((i.1 : ℝ) + 1) + (((i.1 + 1 : ℕ) : ℝ) + 1)) + 1 ≤
        ((((i.1 + 1 : ℕ) : ℝ) + 1) + (((i.1 + 2 : ℕ) : ℝ) + 1)) := by
      exact_mod_cast (by
        omega : (i.1 + 1) + ((i.1 + 1) + 1) + 1 ≤ ((i.1 + 1) + 1) + ((i.1 + 2) + 1))
    linarith only [h1.2, h2.1, hgap]
  have hga : 0 < g a := by
    have hid' : g a = (b 0 - a 0) * (planarSlope b d - planarSlope a b) := by
      dsimp [g, m]; rw [planarSlope_def a b]; field_simp [(sub_pos.mpr hab).ne']; ring
    rw [hid']; exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hslp_ab_bd)
  have hgq : 0 < g q := by
    by_contra hle; push Not at hle
    have hgc_neg : g c < 0 := by nlinarith only [hg_aff, hgb, hga, hle, hw₀, hw₂]
    let t : ℝ := (-g c) / (g a - g c)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hgc_neg) (sub_pos.mpr (hgc_neg.trans hga))
    let y := t • a + (1 - t) • c
    have hgy : g y = 0 := by
      have hy0 : y 0 = t * a 0 + (1 - t) * c 0 := rfl
      have hy1 : y 1 = t * a 1 + (1 - t) * c 1 := rfl
      have hgy' : g y = t * g a + (1 - t) * g c := by
        dsimp [g]; rw [hy0, hy1]; ring
      rw [hgy']; dsimp [t]; field_simp [(sub_pos.mpr (hgc_neg.trans hga)).ne']; ring
    have hyac : y ∈ line[ℝ, a, c] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨1 - t, ext_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp [y, AffineMap.lineMap_apply]; ring
      · simp [y, AffineMap.lineMap_apply]; ring
    have hybd : y ∈ line[ℝ, b, d] := by
      rw [mem_spannedLine_iff_of_ne hbd.ne]
      dsimp [g, m] at hgy; linarith only [hgy]
    have hy_disk : y ∈ gonDisk cfg ⟨i.1 + 1, by omega⟩ :=
      (mem_gonDisk_iff cfg _).mpr (cfg.inter_in_ball i.1 hid a ha c hc b hb d hd y hyac hybd)
    let β₀ : ℝ := w₀ / t
    let β₁ : ℝ := w₁
    let β₂ : ℝ := w₂ - w₀ * (1 - t) / t
    have hβ₂ : 0 ≤ β₂ := by
      dsimp [β₂, t]
      have hmul : w₀ * (g a / (-g c)) ≤ w₂ := by
        rw [mul_div_assoc', div_le_iff₀ (neg_pos.mpr hgc_neg)]
        nlinarith only [hg_aff, hgb, hle]
      have heq : w₀ * (1 - -g c / (g a - g c)) / (-g c / (g a - g c)) =
          w₀ * (g a / (-g c)) := by
        field_simp [(sub_pos.mpr (hgc_neg.trans hga)).ne', (neg_pos.mpr hgc_neg).ne']; ring
      linarith only [hmul, heq]
    have hβ_sum : β₀ + β₁ + β₂ = 1 := by
      rw [show β₀ + β₁ + β₂ = w₀ + w₁ + w₂ by
        dsimp [β₀, β₁, β₂]; field_simp [ht_pos.ne']; ring, hsum]
    have hq_comb : q = β₀ • y + β₁ • b + β₂ • c := by
      dsimp [β₀, β₁, β₂, y]
      apply ext_fin_two.mpr; constructor
      · rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']; ring
      · rw [hq_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']; ring
    have hq_conv : q ∈ convexHull ℝ ({y, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hcomb : Finset.univ.affineCombination ℝ ![y, b, c] ![β₀, β₁, β₂] = q := by
        have hs : ∑ m : Fin 3, ![β₀, β₁, β₂] m = 1 := by
          simpa [Fin.sum_univ_three] using hβ_sum
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hs, Fin.sum_univ_three]
        simpa [add_assoc] using hq_comb.symm
      rw [← hcomb]
      refine convexHull_mono (Set.range_subset_iff.mpr fun m ↦ by fin_cases m <;> simp)
        (affineCombination_mem_convexHull
          (fun m _ ↦ by fin_cases m <;> [exact (div_pos hw₀ ht_pos).le; exact hw₁.le; exact hβ₂])
          (by simpa [Fin.sum_univ_three] using hβ_sum))
    have hsub_disk : convexHull ℝ ({y, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        gonDisk cfg ⟨i.1 + 1, by omega⟩ :=
      (convex_gonDisk cfg _).convexHull_subset_iff.mpr fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      exacts [hy_disk, (mem_gonDisk_iff cfg _).mpr hb_ball, (mem_gonDisk_iff cfg _).mpr hc_ball]
    exact hqD ((mem_gonDisksUnion_iff cfg).mpr
      ⟨⟨i.1 + 1, by omega⟩, by dsimp; omega, by dsimp; omega, hsub_disk hq_conv⟩)
  have hid' : g q = (b 0 - q 0) * (planarSlope b d - planarSlope q b) := by
    dsimp [g, m]; rw [planarSlope_def q b]; field_simp [(sub_pos.mpr hqb).ne']; ring
  rw [hid'] at hgq
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hqb)).mp hgq)

private lemma exists_good_tube_right_pair {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    {q a b c : EuclideanSpace ℝ (Fin 2)} (hqD : q ∉ gonDisksUnion cfg)
    (ha : a ∈ cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hc : c ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hab : a 0 < b 0) (hbc : b 0 < c 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hq_eq : q = w₀ • a + w₁ • b + w₂ • c) :
    IsGoodPoint cfg.blocksUnion n q := by
  have hn := cfg.hn; have hi2 := i.2
  have hbca : StrictBelowLine b c a :=
    cfg.height_below ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      b hb c hc (ne_of_apply_ne (· 0) hbc.ne) a ha
  have habc : StrictBelowLine a b c := by
    rw [strictBelowLine_iff_areaForm_neg hab, areaForm_vsub_cyclic]
    exact (strictBelowLine_iff_areaForm_neg hbc).mp hbca
  obtain ⟨_, hqc, hbelow_abq, _⟩ :=
    strictLineSides_of_mem_pos_barycentric_below hab hbc habc hw₀ hw₁ hw₂ hsum hq_eq
  obtain ⟨haq, _, _, hslp_ac_aq, _⟩ :=
    slope_chain_of_mem_pos_barycentric_triangle_below hab hbc habc hw₀ hw₁ hw₂ hsum hq_eq
  have ha_ball : dist a (gonCenter (n := n) ⟨i.1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt
  have hc_ball : dist c (gonCenter (n := n) ⟨i.1 + 1, by omega⟩) < cfg.eps :=
    lt_trans (cfg.in_ball _ c hc) cfg.hdelta_lt
  have hqb : q 0 < b 0 :=
    tube_right_pair_qb cfg i hqD ha hb hc hbc hw₀ hw₁ hw₂ hsum hq_eq
  have hslp_aq_qb : planarSlope a q < planarSlope q b :=
    (planarSlope_lt_iff_strictBelowLine_mid haq hqb).mpr hbelow_abq
  refine exists_good_tube_of_cup_step cfg i ha hb haq hqb hslp_aq_qb ?_ ?_
  · intro hi1 e₀ he₀
    have he₀_ball : dist e₀ (gonCenter (n := n) ⟨i.1 - 1, by omega⟩) < cfg.eps :=
      lt_trans (cfg.in_ball _ e₀ he₀) cfg.hdelta_lt
    have h1 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) he₀_ball ha_ball)
    have h2 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) ha_ball hc_ball)
    have hgap : ((((i.1 - 1 : ℕ) : ℝ) + 1) + ((i.1 : ℝ) + 1)) + 1 ≤
        (((i.1 : ℝ) + 1) + (((i.1 + 1 : ℕ) : ℝ) + 1)) := by
      exact_mod_cast (by omega : ((i.1 - 1) + 1) + (i.1 + 1) + 1 ≤ (i.1 + 1) + ((i.1 + 1) + 1))
    exact lt_trans (by linarith only [h1.2, h2.1, hgap]) hslp_ac_aq
  · intro hid d hd
    exact tube_right_pair_right_step cfg i hid hqD ha hb hc hd hab hqb hw₀ hw₁ hw₂ hsum hq_eq

/-- **Tube saturation (`\label{prop:tube}`, `main.tex:1000-1024`)**: every generic new point
`q ∉ cfg.blocksUnion` inside the union of the `n` tube regions `gonTubesUnion cfg` is good. -/
theorem prop_tube_good {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqT : q ∈ gonTubesUnion cfg)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  have hn := cfg.hn
  rw [gonTubesUnion_def] at hqT
  rcases hqT with (hqL | hq_mid) | hqR
  · exact exists_good_leftCone cfg hqP hqL hqgen
  · rw [Set.mem_iUnion] at hq_mid
    rcases hq_mid with ⟨i, hqTi⟩
    have hqD : q ∉ gonDisksUnion cfg := (mem_gonTube_iff cfg i).mp hqTi |>.2
    obtain ⟨a, b, c, ha, hb, hc, _, _, _, hab, hbc, _, hnA, hnB, _, w₀, w₁, w₂,
        hw₀, hw₁, hw₂, hsum, hq_eq⟩ := obs_tube_triangle cfg i hqP hqTi hqgen
    have hnot_ai1 : a ∉ cfg.blocks ⟨i.1 + 1, by omega⟩ := fun ha1 ↦ hnB fun z hz ↦ by
      simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact ha1
      · rcases hb with hb0 | hb1
        · exact absurd (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
            (lt_trans (cfg.in_ball _ _ hb0) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball _ _ ha1) cfg.hdelta_lt)) hab.not_gt
        · exact hb1
      · rcases hc with hc0 | hc1
        · exact absurd (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
            (lt_trans (cfg.in_ball _ _ hc0) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball _ _ ha1) cfg.hdelta_lt)) (hab.trans hbc).not_gt
        · exact hc1
    have ha0 : a ∈ cfg.blocks ⟨i.1, by omega⟩ := by
      rcases ha with ha0 | ha1
      exacts [ha0, absurd ha1 hnot_ai1]
    have hnot_ci0 : c ∉ cfg.blocks ⟨i.1, by omega⟩ := fun hc0 ↦ hnA fun z hz ↦ by
      simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact ha0
      · rcases hb with hb0 | hb1
        · exact hb0
        · exact absurd (ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega))
            (lt_trans (cfg.in_ball _ _ hc0) cfg.hdelta_lt)
            (lt_trans (cfg.in_ball _ _ hb1) cfg.hdelta_lt)) hbc.not_gt
      · exact hc0
    have hc1 : c ∈ cfg.blocks ⟨i.1 + 1, by omega⟩ := by
      rcases hc with hc0 | hc1
      exacts [absurd hc0 hnot_ci0, hc1]
    rcases hb with hb0 | hb1
    · exact exists_good_tube_left_pair cfg i hqD ha0 hb0 hc1 hab hbc hw₀ hw₁ hw₂ hsum hq_eq
    · exact exists_good_tube_right_pair cfg i hqD ha0 hb1 hc1 hab hbc hw₀ hw₁ hw₂ hsum hq_eq
  · exact exists_good_rightCone cfg hqP hqR hqgen

end Tubes

end Papers.arxiv_2312_01223

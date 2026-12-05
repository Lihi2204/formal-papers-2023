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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Disk Saturation for the Polygon Construction

Formalizes Proposition `\label{prop:disk}` (`main.tex:825-844`) from Section 5 of Damásdi, Dong,
Scheucher, and Zeng, *Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), showing that every generic point `q ∉ cfg.blocksUnion`
inside an interior disk `gonDisk cfg i` (`1 ≤ i.1 ≤ n - 3`) is good, under standard Lean axioms.

## Main declarations

- **Disk saturation (`\label{prop:disk}`, `main.tex:825-844`)**: `prop_disk_good`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section PropDisk

private noncomputable def rotateAroundAffineEquiv (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (AffineEquiv.vaddConst ℝ (-c)).trans
    ((planarRotateAffineEquiv θ).trans (AffineEquiv.vaddConst ℝ c))

private lemma rotateAroundAffineEquiv_apply (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    rotateAroundAffineEquiv c θ z = planarRotate θ (z - c) + c := by
  simp only [rotateAroundAffineEquiv, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
    planarRotateAffineEquiv_apply, vadd_eq_add, sub_eq_add_neg]

private def diskSameSideIdx (n : ℕ) (i : Fin (n - 1)) (m : Fin n) : Fin (n - 1) :=
  ⟨if m.1 ≤ i.1 then m.1 else m.1 - 1, by
    have hm := m.2; have hi := i.2; split_ifs <;> omega⟩

private noncomputable def diskSameSideSeq {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (a b m₀ m₁ : EuclideanSpace ℝ (Fin 2)) (rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2))
    (m : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  have hn := cfg.hn
  have hi2 := i.2
  have hm2 := m.2
  if hm_lt : m.1 < i.1 - 1 then rep ⟨m.1, by omega⟩
  else if m.1 = i.1 - 1 then a
  else if m.1 = i.1 then m₀
  else if m.1 = i.1 + 1 then m₁
  else if m.1 = i.1 + 2 then b
  else rep ⟨m.1 - 1, by omega⟩

private lemma diskSameSideSeq_ball {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {a b m₀ m₁ : EuclideanSpace ℝ (Fin 2)}
    (hm₀_ball : dist m₀ (gonCenter i) < cfg.eps) (hm₁_ball : dist m₁ (gonCenter i) < cfg.eps)
    (ha : a ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    {rep : Fin (n - 1) → EuclideanSpace ℝ (Fin 2)} (hrep : ∀ k, rep k ∈ cfg.blocks k) (m : Fin n) :
    dist (diskSameSideSeq cfg i a b m₀ m₁ rep m) (gonCenter (diskSameSideIdx n i m)) < cfg.eps := by
  have hn := cfg.hn; have hi2 := i.2; have hm2 := m.2
  have hind : ∀ k₁ k₂ : Fin (n - 1), k₁ = k₂ → dist (rep k₁) (gonCenter k₂) < cfg.eps :=
    fun k₁ k₂ hk ↦ hk ▸ lt_trans (cfg.in_ball _ _ (hrep _)) cfg.hdelta_lt
  dsimp only [diskSameSideSeq]
  split_ifs with h1 h2 h3 h4 h5
  · exact hind _ _ (Fin.ext (by dsimp [diskSameSideIdx]; split_ifs <;> omega))
  · have hidx : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) = diskSameSideIdx n i m :=
      Fin.ext (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
    rw [← hidx]; exact lt_trans (cfg.in_ball _ _ ha) cfg.hdelta_lt
  · have hidx : i = diskSameSideIdx n i m :=
      Fin.ext (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
    rw [← hidx]; exact hm₀_ball
  · have hidx : i = diskSameSideIdx n i m :=
      Fin.ext (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
    rw [← hidx]; exact hm₁_ball
  · have hidx : (⟨i.1 + 1, by omega⟩ : Fin (n - 1)) = diskSameSideIdx n i m :=
      Fin.ext (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
    rw [← hidx]; exact lt_trans (cfg.in_ball _ _ hb) cfg.hdelta_lt
  · exact hind _ _ (Fin.ext (by dsimp [diskSameSideIdx]; split_ifs <;> omega))

private lemma exists_good_disk_same_side_aux {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {q a b m₀ m₁ : EuclideanSpace ℝ (Fin 2)}
    (hq_eq : q = m₀ ∨ q = m₁)
    (hm₀_mem : m₀ ∈ insert q (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))))
    (hm₁_mem : m₁ ∈ insert q (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))))
    (hm₀_ball : dist m₀ (gonCenter i) < cfg.eps) (hm₁_ball : dist m₁ (gonCenter i) < cfg.eps)
    (hm01 : m₀ 0 < m₁ 0)
    (ha : a ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (hslp1 : planarSlope a m₀ < planarSlope m₀ m₁)
    (hslp2 : planarSlope m₀ m₁ < planarSlope m₁ b) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn; have hi2 := i.2
  have hq_mem_ins : ∀ {k : Fin (n - 1)} {z : EuclideanSpace ℝ (Fin 2)},
      z ∈ cfg.blocks k → z ∈ insert q (cfg.blocksUnion : Set _) :=
    fun {k} {z} hz ↦ Set.mem_insert_of_mem q (Finset.mem_coe.mpr
      ((mem_blocksUnion_iff cfg).mpr ⟨k, hz⟩))
  choose rep hrep_mem using block_nonempty cfg
  let seq := diskSameSideSeq cfg i a b m₀ m₁ rep
  have hseq_sub : ∀ m : Fin n, seq m ∈ insert q (cfg.blocksUnion : Set _) := fun m ↦ by
    dsimp only [seq, diskSameSideSeq]; split_ifs
    exacts [hq_mem_ins (hrep_mem _), hq_mem_ins ha, hm₀_mem, hm₁_mem, hq_mem_ins hb,
      hq_mem_ins (hrep_mem _)]
  have hseq_ball := diskSameSideSeq_ball cfg i hi1 hi3 hm₀_ball hm₁_ball ha hb hrep_mem
  have hseq_mono : StrictMono (fun m ↦ seq m 0) := by
    refine strictMono_fin_of_lt_succ fun m hm ↦ ?_
    by_cases hmi : m = i.1
    · have h0 : seq ⟨m, by omega⟩ = m₀ := by
        dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
      have h1 : seq ⟨m + 1, hm⟩ = m₁ := by
        dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
      rw [h0, h1]; exact hm01
    · have hidx : diskSameSideIdx n i ⟨m, by omega⟩ < diskSameSideIdx n i ⟨m + 1, hm⟩ :=
        Fin.mk_lt_mk.mpr (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
      exact ball_fst_lt cfg hidx (hseq_ball ⟨m, by omega⟩) (hseq_ball ⟨m + 1, hm⟩)
  have hseq_cup : IsCupSeq seq := by
    refine ⟨hseq_mono, fun j hj ↦ ?_⟩
    by_cases hj1 : j + 1 = i.1
    · have h0 : seq ⟨j, by omega⟩ = a := by
        dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
      have h1 : seq ⟨j + 1, by omega⟩ = m₀ := by
        dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
      have h2 : seq ⟨j + 2, hj⟩ = m₁ := by
        dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
      rw [h0, h1, h2]; exact hslp1
    · by_cases hj2 : j = i.1
      · have h0 : seq ⟨j, by omega⟩ = m₀ := by
          dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
        have h1 : seq ⟨j + 1, by omega⟩ = m₁ := by
          dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
        have h2 : seq ⟨j + 2, hj⟩ = b := by
          dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
        rw [h0, h1, h2]; exact hslp2
      · have hidx01 : diskSameSideIdx n i ⟨j, by omega⟩ <
            diskSameSideIdx n i ⟨j + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
        have hidx12 : diskSameSideIdx n i ⟨j + 1, by omega⟩ <
            diskSameSideIdx n i ⟨j + 2, hj⟩ :=
          Fin.mk_lt_mk.mpr (by dsimp [diskSameSideIdx]; split_ifs <;> omega)
        have hs1 := abs_lt.mp (planarSlope_ball_near cfg _ _ hidx01
          (hseq_ball ⟨j, by omega⟩) (hseq_ball ⟨j + 1, by omega⟩))
        have hs2 := abs_lt.mp (planarSlope_ball_near cfg _ _ hidx12
          (hseq_ball ⟨j + 1, by omega⟩) (hseq_ball ⟨j + 2, hj⟩))
        have hgap : ((((diskSameSideIdx n i ⟨j, by omega⟩).1 : ℝ) + 1) +
            (((diskSameSideIdx n i ⟨j + 1, by omega⟩).1 : ℝ) + 1)) + 1 ≤
            ((((diskSameSideIdx n i ⟨j + 1, by omega⟩).1 : ℝ) + 1) +
            (((diskSameSideIdx n i ⟨j + 2, hj⟩).1 : ℝ) + 1)) := by
          exact_mod_cast (by
            dsimp [diskSameSideIdx]; split_ifs <;> omega :
              ((diskSameSideIdx n i ⟨j, by omega⟩).1 + 1) +
                ((diskSameSideIdx n i ⟨j + 1, by omega⟩).1 + 1) + 1 ≤
              ((diskSameSideIdx n i ⟨j + 1, by omega⟩).1 + 1) +
                ((diskSameSideIdx n i ⟨j + 2, hj⟩).1 + 1))
        linarith only [hs1.2, hs2.1, hgap]
  have hq_range : q ∈ Finset.univ.image seq := by
    rcases hq_eq with rfl | rfl
    · refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
    · refine Finset.mem_image.mpr ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [seq, diskSameSideSeq]; split_ifs <;> first | rfl | omega
  rw [isGoodPoint_iff]
  refine ⟨Finset.univ.image seq, hq_range, ?_, ?_, hseq_cup.isCup_image.isInPlanarConvexPosition⟩
  · intro x hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    rcases hx with ⟨m, rfl⟩; exact hseq_sub m
  · rw [Finset.card_image_of_injective _ hseq_cup.injective, Finset.card_fin]

private lemma exists_good_disk_same_side {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqD : q ∈ gonDisk cfg i)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q)
    {a p b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ cfg.blocks ⟨i.1 - 1, by omega⟩)
    (hp : p ∈ cfg.blocks i) (hb : b ∈ cfg.blocks ⟨i.1 + 1, by omega⟩)
    (hsame : 0 < stdPlaneOrientation.areaForm (p - q) (a - q) *
      stdPlaneOrientation.areaForm (p - q) (b - q)) :
    IsGoodPoint cfg.blocksUnion n q := by
  have hq_ball : dist q (gonCenter i) < cfg.eps := (mem_gonDisk_iff cfg i).mp hqD
  have hp_mem : p ∈ insert q (cfg.blocksUnion : Set _) :=
    Set.mem_insert_of_mem q (Finset.mem_coe.mpr ((mem_blocksUnion_iff cfg).mpr ⟨i, hp⟩))
  have hp_q_ne : p ≠ q := fun h ↦ hqP (h ▸ (mem_blocksUnion_iff cfg).mpr ⟨i, hp⟩)
  have hpq0 : p 0 ≠ q 0 :=
    (isGenericWithRespectTo_iff.mp hqgen).fst_ne hp_mem (Set.mem_insert q _) hp_q_ne
  have ha_q : a 0 < q 0 :=
    ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1))
      (lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt) hq_ball
  have hq_b : q 0 < b 0 :=
    ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))
      hq_ball (lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt)
  have ha_p : a 0 < p 0 :=
    ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1))
      (lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt)
      (lt_trans (cfg.in_ball _ p hp) cfg.hdelta_lt)
  have hp_b : p 0 < b 0 :=
    ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))
      (lt_trans (cfg.in_ball _ p hp) cfg.hdelta_lt)
      (lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt)
  have hslp_ab : planarSlope a q < planarSlope q b := by
    have h1 := abs_lt.mp (planarSlope_ball_near cfg ⟨i.1 - 1, by omega⟩ i
      (Fin.mk_lt_mk.mpr (by omega)) (lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt) hq_ball)
    have h2 := abs_lt.mp (planarSlope_ball_near cfg i ⟨i.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) hq_ball (lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt))
    have hidx1 : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by
      exact_mod_cast (by omega : (i.1 - 1) + 1 = i.1)
    have hidx2 : ((i.1 + 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) + 2 := by
      exact_mod_cast (by omega : (i.1 + 1) + 1 = i.1 + 2)
    rw [hidx1] at h1; rw [hidx2] at h2; linarith only [h1.2, h2.1]
  have harea_a : stdPlaneOrientation.areaForm (p - q) (a - q) =
      (p 0 - q 0) * (a 0 - q 0) * (planarSlope a q - planarSlope p q) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
    field_simp [sub_ne_zero.mpr hpq0, sub_ne_zero.mpr ha_q.ne]; ring
  have harea_b : stdPlaneOrientation.areaForm (p - q) (b - q) =
      (p 0 - q 0) * (b 0 - q 0) * (planarSlope q b - planarSlope p q) := by
    rw [planarSlope_comm p q]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
    field_simp [sub_ne_zero.mpr hpq0, sub_ne_zero.mpr hq_b.ne']
  rw [harea_a, harea_b] at hsame
  have hmul_eq : ((p 0 - q 0) * (a 0 - q 0) * (planarSlope a q - planarSlope p q)) *
      ((p 0 - q 0) * (b 0 - q 0) * (planarSlope q b - planarSlope p q)) =
      ((p 0 - q 0) ^ 2 * ((a 0 - q 0) * (b 0 - q 0))) *
      ((planarSlope a q - planarSlope p q) * (planarSlope q b - planarSlope p q)) := by ring
  rw [hmul_eq] at hsame
  have hpref_neg : (p 0 - q 0) ^ 2 * ((a 0 - q 0) * (b 0 - q 0)) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hpq0))
      (mul_neg_of_neg_of_pos (sub_neg.mpr ha_q) (sub_pos.mpr hq_b))
  have hmul_neg : (planarSlope a q - planarSlope p q) * (planarSlope q b - planarSlope p q) < 0 :=
    (mul_pos_iff.mp hsame).elim (fun h ↦ absurd h.1 hpref_neg.not_gt) (·.2)
  have hslopes : planarSlope a q < planarSlope p q ∧ planarSlope p q < planarSlope q b := by
    rcases mul_neg_iff.mp hmul_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (by linarith only [h1, h2] : planarSlope q b < planarSlope a q) hslp_ab.not_gt
    · exact ⟨by linarith only [h1], by linarith only [h2]⟩
  rcases lt_or_gt_of_ne hpq0 with hpq | qpq
  · exact exists_good_disk_same_side_aux cfg i hi1 hi3 (Or.inr rfl) hp_mem (Set.mem_insert q _)
      (lt_trans (cfg.in_ball _ p hp) cfg.hdelta_lt) hq_ball hpq ha hb
      ((planarSlope_lt_iff_right ha_p hpq).mpr hslopes.1) hslopes.2
  · have hsl1 : planarSlope a q < planarSlope q p := by
      simpa only [planarSlope_comm q p] using hslopes.1
    have hsl2 : planarSlope q p < planarSlope q b := by
      simpa only [planarSlope_comm q p] using hslopes.2
    exact exists_good_disk_same_side_aux cfg i hi1 hi3 (Or.inl rfl) (Set.mem_insert q _) hp_mem
      hq_ball (lt_trans (cfg.in_ball _ p hp) cfg.hdelta_lt) qpq ha hb hsl1
      ((planarSlope_lt_iff_left qpq hp_b).mpr hsl2)

private lemma exists_disk_rot_angle {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (q : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      0 < Real.cos θ ∧ 0 < Real.sin θ ∧
      0 < Real.cos θ - cfg.eps * |Real.sin θ| ∧
      0 < Real.cos θ * (1 - 2 * cfg.eps) -
        Real.sin θ * (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps) ∧
      0 < Real.sin θ * (((2 * i.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps) -
        Real.cos θ * (1 + 2 * cfg.eps) ∧
      0 < Real.sin θ * (1 - 2 * cfg.eps) +
        Real.cos θ * (((2 * i.1 + 1 : ℕ) : ℝ) - 2 * cfg.eps) ∧
      (∀ u ∈ insert q cfg.blocksUnion, ∀ v ∈ insert q cfg.blocksUnion, u ≠ v →
        planarRotate θ (u - q) 0 ≠
          planarRotate θ (v - q) 0) := by
  classical
  let θ₀ : ℝ := Real.arctan (1 / ((2 * i.1 + 2 : ℕ) : ℝ))
  have hcos_pos : 0 < Real.cos θ₀ := Real.cos_arctan_pos _
  have hθ₀_pos : 0 < θ₀ := Real.arctan_pos.mpr (by positivity)
  have hθ₀_lt : θ₀ < Real.pi / 3 := by
    have hlt4 : θ₀ < Real.pi / 4 := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega))
    exact lt_trans hlt4 (by linarith only [Real.pi_pos])
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast cfg.hn
  have heps_tiny : cfg.eps < 1 / (8 * (n : ℝ)) := by
    refine lt_trans cfg.heps_small (one_div_lt_one_div_of_lt (by positivity) ?_)
    nlinarith only [hn5]
  have hsin_eq : Real.sin θ₀ = Real.cos θ₀ / ((2 * i.1 + 2 : ℕ) : ℝ) := by
    have htan : Real.tan θ₀ = 1 / ((2 * i.1 + 2 : ℕ) : ℝ) :=
      Real.tan_arctan (1 / ((2 * i.1 + 2 : ℕ) : ℝ))
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_pos.ne'] at htan
    rw [htan]; ring
  have hcos_at : 0 < Real.cos θ₀ - cfg.eps * |Real.sin θ₀| := by
    have hsin_nn : 0 ≤ Real.sin θ₀ := by rw [hsin_eq]; positivity
    have hden : (0 : ℝ) < ((2 * i.1 + 2 : ℕ) : ℝ) := by positivity
    have hden1 : (1 : ℝ) ≤ ((2 * i.1 + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * i.1 + 2)
    have hsub1 : 0 < 1 - cfg.eps / ((2 * i.1 + 2 : ℕ) : ℝ) := by
      have heps1 : cfg.eps < 1 :=
        lt_trans heps_tiny (by rw [div_lt_one (by positivity)]; linarith)
      exact sub_pos.mpr ((div_lt_one hden).mpr (lt_of_lt_of_le heps1 hden1))
    rw [abs_of_nonneg hsin_nn, hsin_eq]
    have hid : Real.cos θ₀ - cfg.eps * (Real.cos θ₀ / ((2 * i.1 + 2 : ℕ) : ℝ)) =
        Real.cos θ₀ * (1 - cfg.eps / ((2 * i.1 + 2 : ℕ) : ℝ)) := by ring
    rw [hid]; exact mul_pos hcos_pos hsub1
  have hnum_pos : 0 < 1 - 2 * cfg.eps * (((2 * i.1 + 2 : ℕ) : ℝ) + 1) := by
    have hden_le : ((2 * i.1 + 2 : ℕ) : ℝ) + 1 ≤ 3 * n := by
      exact_mod_cast (by omega : 2 * i.1 + 3 ≤ 3 * n)
    have h6n : 6 * (n : ℝ) * cfg.eps < 3 / 4 := by
      have h1 := mul_lt_mul_of_pos_left heps_tiny (by positivity : (0 : ℝ) < 6 * n)
      have heq : 6 * (n : ℝ) * (1 / (8 * (n : ℝ))) = 3 / 4 := by
        field_simp [(by linarith only [hn5] : (n : ℝ) ≠ 0)]; ring
      linarith only [h1, heq]
    nlinarith only [cfg.heps_pos, hden_le, h6n]
  have hf1_at : 0 < Real.cos θ₀ * (1 - 2 * cfg.eps) -
      Real.sin θ₀ * (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps) := by
    rw [hsin_eq]
    have hden : (0 : ℝ) < ((2 * i.1 + 2 : ℕ) : ℝ) := by positivity
    have hcast : ((2 * i.1 + 2 : ℕ) : ℝ) - ((2 * i.1 + 1 : ℕ) : ℝ) = 1 := by
      exact_mod_cast (by omega : (2 * i.1 + 2 : ℤ) - (2 * i.1 + 1) = 1)
    have hid : 1 - 2 * cfg.eps - (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps) /
        ((2 * i.1 + 2 : ℕ) : ℝ) =
        (1 - 2 * cfg.eps * (((2 * i.1 + 2 : ℕ) : ℝ) + 1)) / ((2 * i.1 + 2 : ℕ) : ℝ) := by
      field_simp [hden.ne']; linarith only [hcast]
    have hmul : 0 < Real.cos θ₀ * ((1 - 2 * cfg.eps * (((2 * i.1 + 2 : ℕ) : ℝ) + 1)) /
        ((2 * i.1 + 2 : ℕ) : ℝ)) := mul_pos hcos_pos (div_pos hnum_pos hden)
    rw [← hid] at hmul; linarith only [hmul, show Real.cos θ₀ * (1 - 2 * cfg.eps -
      (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps) / ((2 * i.1 + 2 : ℕ) : ℝ)) =
      Real.cos θ₀ * (1 - 2 * cfg.eps) -
      Real.cos θ₀ / ((2 * i.1 + 2 : ℕ) : ℝ) * (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps) by ring]
  have hf2_at : 0 < Real.sin θ₀ * (((2 * i.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps) -
      Real.cos θ₀ * (1 + 2 * cfg.eps) := by
    rw [hsin_eq]
    have hden : (0 : ℝ) < ((2 * i.1 + 2 : ℕ) : ℝ) := by positivity
    have hcast : ((2 * i.1 + 3 : ℕ) : ℝ) - ((2 * i.1 + 2 : ℕ) : ℝ) = 1 := by
      exact_mod_cast (by omega : (2 * i.1 + 3 : ℤ) - (2 * i.1 + 2) = 1)
    have hid : (((2 * i.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps) / ((2 * i.1 + 2 : ℕ) : ℝ) -
        (1 + 2 * cfg.eps) =
        (1 - 2 * cfg.eps * (((2 * i.1 + 2 : ℕ) : ℝ) + 1)) / ((2 * i.1 + 2 : ℕ) : ℝ) := by
      field_simp [hden.ne']; linarith only [hcast]
    have hmul : 0 < Real.cos θ₀ * ((1 - 2 * cfg.eps * (((2 * i.1 + 2 : ℕ) : ℝ) + 1)) /
        ((2 * i.1 + 2 : ℕ) : ℝ)) := mul_pos hcos_pos (div_pos hnum_pos hden)
    rw [← hid] at hmul; linarith only [hmul, show Real.cos θ₀ * ((((2 * i.1 + 3 : ℕ) : ℝ) -
      2 * cfg.eps) / ((2 * i.1 + 2 : ℕ) : ℝ) - (1 + 2 * cfg.eps)) =
      Real.cos θ₀ / ((2 * i.1 + 2 : ℕ) : ℝ) * (((2 * i.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps) -
      Real.cos θ₀ * (1 + 2 * cfg.eps) by ring]
  have hf3_at : 0 < Real.sin θ₀ * (1 - 2 * cfg.eps) +
      Real.cos θ₀ * (((2 * i.1 + 1 : ℕ) : ℝ) - 2 * cfg.eps) := by
    have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos
      (lt_trans hθ₀_lt (by linarith [Real.pi_pos]))
    have h1 : 0 < 1 - 2 * cfg.eps := by
      have heps_h : cfg.eps < 1 / 4 := eps_lt_quarter cfg; linarith only [heps_h]
    have h2 : 0 < ((2 * i.1 + 1 : ℕ) : ℝ) - 2 * cfg.eps := by
      have h3 : (3 : ℝ) ≤ ((2 * i.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ 2 * i.1 + 1)
      have heps_h : cfg.eps < 1 / 4 := eps_lt_quarter cfg; linarith only [h3, heps_h]
    positivity
  have hev : ∀ᶠ θ in nhds θ₀,
      θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ 0 < Real.cos θ ∧ 0 < Real.sin θ ∧
      0 < Real.cos θ - cfg.eps * |Real.sin θ| ∧
      0 < Real.cos θ * (1 - 2 * cfg.eps) -
        Real.sin θ * (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps) ∧
      0 < Real.sin θ * (((2 * i.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps) -
        Real.cos θ * (1 + 2 * cfg.eps) ∧
      0 < Real.sin θ * (1 - 2 * cfg.eps) +
        Real.cos θ * (((2 * i.1 + 1 : ℕ) : ℝ) - 2 * cfg.eps) := by
    refine (((isOpen_Ioo.eventually_mem ⟨hθ₀_pos, hθ₀_lt⟩).and
      (Real.continuous_cos.continuousAt.eventually (Ioi_mem_nhds hcos_pos))).and
      ((Real.continuous_sin.continuousAt.eventually (Ioi_mem_nhds
        (Real.sin_pos_of_pos_of_lt_pi hθ₀_pos
          (lt_trans hθ₀_lt (by linarith [Real.pi_pos]))))).and
      (((Real.continuous_cos.sub (continuous_const.mul
        Real.continuous_sin.abs)).continuousAt.eventually (Ioi_mem_nhds hcos_at)).and
      ((((Real.continuous_cos.mul continuous_const).sub
        (Real.continuous_sin.mul continuous_const)).continuousAt.eventually
          (Ioi_mem_nhds hf1_at)).and
      ((((Real.continuous_sin.mul continuous_const).sub
        (Real.continuous_cos.mul continuous_const)).continuousAt.eventually
          (Ioi_mem_nhds hf2_at)).and
      (((Real.continuous_sin.mul continuous_const).add
        (Real.continuous_cos.mul continuous_const)).continuousAt.eventually
          (Ioi_mem_nhds hf3_at))))))).mono fun θ h ↦
      ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp hev
  let S₀ := insert q cfg.blocksUnion
  let bad : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Set ℝ := fun uv ↦
    if uv.1 ≠ uv.2 then {θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) |
      planarRotate θ (uv.1 - q) 0 =
        planarRotate θ (uv.2 - q) 0}
    else ∅
  have hbad_fin : (⋃ uv ∈ S₀ ×ˢ S₀, bad uv).Finite :=
    (S₀ ×ˢ S₀).finite_toSet.biUnion fun uv _ ↦ by
      dsimp only [bad]; split_ifs with hne
      exacts [(subsingleton_planarRotate_fst_eq (sub_left_injective.ne hne)).finite,
        Set.finite_empty]
  obtain ⟨θ, hθ_ball, hθ_not⟩ :=
    (Set.Ioo_infinite (by linarith : θ₀ - δ < θ₀ + δ)).exists_notMem_finite hbad_fin
  have hθ_dist : θ ∈ Metric.ball θ₀ δ := Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hθ_ball.1], by linarith only [hθ_ball.2]⟩)
  obtain ⟨hθ_pi3, hcosθ, hsinθ, hcos_eps, hf1, hf2, hf3⟩ := hδ hθ_dist
  refine ⟨θ, hθ_pi3, hcosθ, hsinθ, hcos_eps, hf1, hf2, hf3, fun u hu v hv huv heq0 ↦ ?_⟩
  apply hθ_not
  refine Set.mem_iUnion₂.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
  simp only [bad, huv, ne_eq, not_false_eq_true, ↓reduceIte]
  exact ⟨⟨by linarith [hθ_pi3.1, Real.pi_pos], by linarith [hθ_pi3.2, Real.pi_pos]⟩, heq0⟩

private lemma exists_good_disk_opposite_cup {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi3 : i.1 ≤ n - 3) {q : EuclideanSpace ℝ (Fin 2)} (hqD : q ∈ gonDisk cfg i)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (he_q : e q = q)
    (P' : Finset (EuclideanSpace ℝ (Fin 2)))
    (B' : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hB'_eq : ∀ k, B' k = (cfg.blocks k).image e)
    (hP'_mem : ∀ {k : Fin (n - 1)} {z : EuclideanSpace ℝ (Fin 2)}, z ∈ B' k → z ∈ P')
    (hB'_sat : ∀ k : Fin (n - 1), IsCupCapSaturated (k.1 + 2) (n - k.1) (B' k))
    (hx_lt_p1 : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩, e y 0 < q 0)
    (hsep_ib : ∀ p ∈ cfg.blocks i, ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩,
      e y 0 < e p 0)
    (hord_block : ∀ (k : Fin (n - 1)) {u v : EuclideanSpace ℝ (Fin 2)},
      u ∈ cfg.blocks k → v ∈ cfg.blocks k → u 0 < v 0 → e u 0 < e v 0)
    (harea_e : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (e v - e u) (e w - e u) =
        stdPlaneOrientation.areaForm (v - u) (w - u))
    (habove_qp_p1 : ∀ p ∈ cfg.blocks i, ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩,
      StrictAboveLine (e p) q (e y))
    {C₁ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC₁sub : (C₁ : Set _) ⊆ insert q (B' i : Set _)) (hC₁card : C₁.card = i.1 + 2)
    (hC₁cup : IsCup C₁) :
    IsGoodPoint P' n q := by
  classical
  have hn := cfg.hn
  have hq_ball : dist q (gonCenter i) < cfg.eps := (mem_gonDisk_iff cfg i).mp hqD
  have hqC₁ : q ∈ C₁ := by_contra fun hqnot ↦
    (hB'_sat i).isCupCapFree.1 ⟨C₁, fun z hz ↦
      (Set.mem_insert_iff.mp (hC₁sub hz)).resolve_left fun h ↦ hqnot (h ▸ hz), hC₁card, hC₁cup⟩
  have hC₁_mem : ∀ z ∈ C₁, z = q ∨ ∃ p ∈ cfg.blocks i, e p = z := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp (hC₁sub hz) with rfl | hzB
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_image.mp (hB'_eq i ▸ hzB))
  have hC₁_sub_P : (C₁ : Set _) ⊆ insert q (P' : Set _) :=
    Set.Subset.trans hC₁sub (Set.insert_subset_insert fun _ hz ↦ Finset.mem_coe.mpr (hP'_mem hz))
  have habove_C₁ : ∀ u ∈ C₁, ∀ v ∈ C₁, u ≠ v →
      ∀ y ∈ cfg.blocks ⟨i.1 + 1, by omega⟩, StrictAboveLine u v (e y) := by
    intro u hu v hv huv y hy
    rcases hC₁_mem u hu with rfl | ⟨u₀, hu₀, rfl⟩
    · rcases hC₁_mem v hv with rfl | ⟨v₀, hv₀, rfl⟩
      exacts [absurd rfl huv, strictAboveLine_comm.mpr (habove_qp_p1 v₀ hv₀ y hy)]
    · rcases hC₁_mem v hv with rfl | ⟨v₀, hv₀, rfl⟩
      · exact habove_qp_p1 u₀ hu₀ y hy
      · have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ huv (congrArg e h)
        rcases lt_or_gt_of_ne ((cfg.isPlanarGeneric_block i).fst_ne hu₀ hv₀ hu₀v₀) with hlt | hlt
        · rw [strictAboveLine_iff_areaForm_pos (hord_block i hu₀ hv₀ hlt), harea_e,
            ← strictAboveLine_iff_areaForm_pos hlt]
          exact cfg.height_above i ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            u₀ hu₀ v₀ hv₀ hu₀v₀ y hy
        · rw [strictAboveLine_comm, strictAboveLine_iff_areaForm_pos (hord_block i hv₀ hu₀ hlt),
            harea_e, ← strictAboveLine_iff_areaForm_pos hlt, strictAboveLine_comm]
          exact cfg.height_above i ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            u₀ hu₀ v₀ hv₀ hu₀v₀ y hy
  by_cases hi_last : i.1 = n - 3
  · obtain ⟨y₀, hy₀⟩ := block_nonempty cfg ⟨i.1 + 1, by omega⟩
    obtain ⟨p_cup, hp_range, hp_seq⟩ := isCup_iff.mp hC₁cup
    have hcard_n1 : C₁.card = n - 1 := by omega
    let q_cup := p_cup ∘ Fin.cast hcard_n1.symm
    have hq_range : Set.range q_cup = (C₁ : Set _) := by
      have hrc : Set.range (Fin.cast hcard_n1.symm) = Set.univ :=
        Set.eq_univ_of_forall fun m ↦ ⟨Fin.cast hcard_n1 m, by simp⟩
      rw [Set.range_comp, hrc, Set.image_univ, hp_range]
    have hq_seq : IsCupSeq q_cup :=
      hp_seq.comp_orderEmbedding (Fin.castOrderIso hcard_n1.symm).toOrderEmbedding
    have hy_lt_q0 : e y₀ 0 < q_cup ⟨0, by omega⟩ 0 := by
      have h0 : q_cup ⟨0, by omega⟩ ∈ C₁ := Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self _)
      rcases hC₁_mem _ h0 with heq | ⟨u₀, hu₀, heq⟩
      · rw [heq]; exact hx_lt_p1 y₀ hy₀
      · rw [← heq]; exact hsep_ib u₀ hu₀ y₀ hy₀
    have hcons_seq : IsCupSeq (Fin.cons (e y₀) q_cup) := by
      refine isCupSeq_cons (by omega) hq_seq hy_lt_q0 fun _ ↦ ?_
      have hmem0 : q_cup ⟨0, by omega⟩ ∈ C₁ :=
        Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self _)
      have hmem1 : q_cup ⟨1, by omega⟩ ∈ C₁ :=
        Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self _)
      have h01 := hq_seq.1
        (Fin.mk_lt_mk.mpr (by omega : (0 : ℕ) < 1) : (⟨0, by omega⟩ : Fin (n - 1)) < ⟨1, by omega⟩)
      exact (planarSlope_lt_iff_strictAboveLine_left hy_lt_q0 h01).mpr
        (habove_C₁ _ hmem0 _ hmem1 (hq_seq.injective.ne (Fin.ne_of_val_ne (by simp))) y₀ hy₀)
    let G := Finset.univ.image (Fin.cons (e y₀) q_cup)
    have hq_G : q ∈ G := by
      obtain ⟨m, hm⟩ := (hq_range.symm ▸ Finset.mem_coe.mpr hqC₁ : q ∈ Set.range q_cup)
      exact Finset.mem_image.mpr ⟨m.succ, Finset.mem_univ _, by simpa using hm⟩
    rw [isGoodPoint_iff]
    refine ⟨G, hq_G, ?_, ?_, hcons_seq.isCup_image.isInPlanarConvexPosition⟩
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
      refine Fin.cases ?_
        (fun k ↦ hC₁_sub_P (Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self k))) m
      exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (hP'_mem (hB'_eq _ ▸
        Finset.mem_image_of_mem e hy₀)))
    · rw [Finset.card_image_of_injective _ hcons_seq.injective, Finset.card_fin]; omega
  · obtain ⟨C₂, hC₂B, hC₂card, hC₂cap⟩ :=
      (hB'_sat ⟨i.1 + 1, by omega⟩).hasCap_pred (by omega : 3 ≤ (i.1 + 1) + 2)
        (by omega : 2 ≤ n - (i.1 + 1))
    obtain ⟨p_cup, hp_range, hp_seq⟩ := isCup_iff.mp hC₁cup
    obtain ⟨p_cap, hq_range, hq_seq⟩ := isCap_iff.mp hC₂cap
    have hsepX : ∀ a : Fin C₁.card, ∀ b : Fin C₂.card, p_cup a 0 ≠ p_cap b 0 := fun a b ↦ by
      have hbB := hB'_eq ⟨i.1 + 1, by omega⟩ ▸ hC₂B (hq_range ▸ Set.mem_range_self b)
      rcases Finset.mem_image.mp hbB with ⟨y₀, hy₀, hy₀_eq⟩
      rw [← hy₀_eq]
      have ha1 : p_cup a ∈ C₁ := Finset.mem_coe.mp (hp_range ▸ Set.mem_range_self a)
      rcases hC₁_mem _ ha1 with heq | ⟨u₀, hu₀, heq⟩
      · rw [heq]; exact (hx_lt_p1 y₀ hy₀).ne'
      · rw [← heq]; exact (hsep_ib u₀ hu₀ y₀ hy₀).ne'
    have h_above : ∀ a b : Fin C₁.card, a < b → ∀ r : Fin C₂.card,
        StrictAboveLine (p_cup a) (p_cup b) (p_cap r) := fun a b hab r ↦ by
      have hrB := hB'_eq ⟨i.1 + 1, by omega⟩ ▸ hC₂B (hq_range ▸ Set.mem_range_self r)
      rcases Finset.mem_image.mp hrB with ⟨y₀, hy₀, hy₀_eq⟩
      rw [← hy₀_eq]
      exact habove_C₁ _ (Finset.mem_coe.mp (hp_range ▸ Set.mem_range_self a))
        _ (Finset.mem_coe.mp (hp_range ▸ Set.mem_range_self b))
        (hp_seq.injective.ne hab.ne) y₀ hy₀
    have h_below : ∀ a b : Fin C₂.card, a < b → ∀ r : Fin C₁.card,
        StrictBelowLine (p_cap a) (p_cap b) (p_cup r) := fun a b hab r ↦ by
      have haB := hB'_eq ⟨i.1 + 1, by omega⟩ ▸ hC₂B (hq_range ▸ Set.mem_range_self a)
      have hbB := hB'_eq ⟨i.1 + 1, by omega⟩ ▸ hC₂B (hq_range ▸ Set.mem_range_self b)
      rcases Finset.mem_image.mp haB with ⟨y₁, hy₁, hy₁_eq⟩
      rcases Finset.mem_image.mp hbB with ⟨y₂, hy₂, hy₂_eq⟩
      rw [← hy₁_eq, ← hy₂_eq]
      have hy₁₂ : y₁ ≠ y₂ :=
        fun h ↦ hab.ne (hq_seq.injective (hy₁_eq.symm.trans (by rw [h, hy₂_eq])))
      have hy₁₂_lt : y₁ 0 < y₂ 0 := by
        rcases lt_or_gt_of_ne
            ((cfg.isPlanarGeneric_block ⟨i.1 + 1, by omega⟩).fst_ne hy₁ hy₂ hy₁₂) with hlt | hlt
        · exact hlt
        · have hlt' := hord_block ⟨i.1 + 1, by omega⟩ hy₂ hy₁ hlt
          rw [hy₁_eq, hy₂_eq] at hlt'; exact absurd hlt' (hq_seq.1 hab).not_gt
      have h0' := hord_block ⟨i.1 + 1, by omega⟩ hy₁ hy₂ hy₁₂_lt
      have hr1 : p_cup r ∈ C₁ := Finset.mem_coe.mp (hp_range ▸ Set.mem_range_self r)
      rcases hC₁_mem _ hr1 with hr_eq | ⟨u₀, hu₀, hu_eq⟩
      · rw [hr_eq, strictBelowLine_iff_areaForm_neg h0', ← he_q, harea_e,
          ← strictBelowLine_iff_areaForm_neg hy₁₂_lt]
        exact height_below_ball cfg i ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          hy₁ hy₂ hy₁₂ hq_ball
      · rw [← hu_eq, strictBelowLine_iff_areaForm_neg h0', harea_e,
          ← strictBelowLine_iff_areaForm_neg hy₁₂_lt]
        exact cfg.height_below i ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          y₁ hy₁ y₂ hy₂ hy₁₂ u₀ hu₀
    have hconv := isInPlanarConvexPosition_cupCap_separated_union (by omega : 2 ≤ C₁.card)
      (by omega : 2 ≤ C₂.card) hp_seq hq_seq h_above h_below hsepX
    rw [hp_range, hq_range, ← Finset.coe_union] at hconv
    have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hz1' : z ∈ Set.range p_cup := by rwa [hp_range]
      have hz2' : z ∈ Set.range p_cap := by rwa [hq_range]
      rcases hz1' with ⟨a, rfl⟩
      rcases hz2' with ⟨b, hb⟩
      exact hsepX a b (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hb.symm)
    rw [isGoodPoint_iff]
    refine ⟨C₁ ∪ C₂, Finset.mem_union_left C₂ hqC₁, ?_, ?_, hconv⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hC₁_sub_P
        (fun z hz ↦ Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (hC₂B hz))))
    · rw [Finset.card_union_of_disjoint hdisj, hC₁card, hC₂card]; omega

private lemma exists_good_disk_opposite_cap {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {q : EuclideanSpace ℝ (Fin 2)} (hqD : q ∈ gonDisk cfg i)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (he_q : e q = q)
    (P' : Finset (EuclideanSpace ℝ (Fin 2)))
    (B' : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hB'_eq : ∀ k, B' k = (cfg.blocks k).image e)
    (hP'_mem : ∀ {k : Fin (n - 1)} {z : EuclideanSpace ℝ (Fin 2)}, z ∈ B' k → z ∈ P')
    (hB'_sat : ∀ k : Fin (n - 1), IsCupCapSaturated (k.1 + 2) (n - k.1) (B' k))
    (hx_lt_m1 : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := cfg.hn; omega⟩, e x 0 < q 0)
    (hsep_bi : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := cfg.hn; omega⟩, ∀ p ∈ cfg.blocks i,
      e x 0 < e p 0)
    (hord_block : ∀ (k : Fin (n - 1)) {u v : EuclideanSpace ℝ (Fin 2)},
      u ∈ cfg.blocks k → v ∈ cfg.blocks k → u 0 < v 0 → e u 0 < e v 0)
    (harea_e : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (e v - e u) (e w - e u) =
        stdPlaneOrientation.areaForm (v - u) (w - u))
    (hbelow_qp_m1 : ∀ p ∈ cfg.blocks i, ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := cfg.hn; omega⟩,
      StrictBelowLine (e p) q (e x))
    {C₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC₂sub : (C₂ : Set _) ⊆ insert q (B' i : Set _)) (hC₂card : C₂.card = n - i.1)
    (hC₂cap : IsCap C₂) :
    IsGoodPoint P' n q := by
  classical
  have hn := cfg.hn; have hi2 := i.2
  have hq_ball : dist q (gonCenter i) < cfg.eps := (mem_gonDisk_iff cfg i).mp hqD
  have hqC₂ : q ∈ C₂ := by_contra fun hqnot ↦
    (hB'_sat i).isCupCapFree.2 ⟨C₂, fun z hz ↦
      (Set.mem_insert_iff.mp (hC₂sub hz)).resolve_left fun h ↦ hqnot (h ▸ hz), hC₂card, hC₂cap⟩
  have hC₂_mem : ∀ z ∈ C₂, z = q ∨ ∃ p ∈ cfg.blocks i, e p = z := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp (hC₂sub hz) with rfl | hzB
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_image.mp (hB'_eq i ▸ hzB))
  have hC₂_sub_P : (C₂ : Set _) ⊆ insert q (P' : Set _) :=
    Set.Subset.trans hC₂sub (Set.insert_subset_insert fun _ hz ↦ Finset.mem_coe.mpr (hP'_mem hz))
  have hbelow_C₂ : ∀ u ∈ C₂, ∀ v ∈ C₂, u ≠ v →
      ∀ x ∈ cfg.blocks ⟨i.1 - 1, by omega⟩, StrictBelowLine u v (e x) := by
    intro u hu v hv huv x hx
    rcases hC₂_mem u hu with rfl | ⟨u₀, hu₀, rfl⟩
    · rcases hC₂_mem v hv with rfl | ⟨v₀, hv₀, rfl⟩
      exacts [absurd rfl huv, strictBelowLine_comm.mpr (hbelow_qp_m1 v₀ hv₀ x hx)]
    · rcases hC₂_mem v hv with rfl | ⟨v₀, hv₀, rfl⟩
      · exact hbelow_qp_m1 u₀ hu₀ x hx
      · have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ huv (congrArg e h)
        rcases lt_or_gt_of_ne ((cfg.isPlanarGeneric_block i).fst_ne hu₀ hv₀ hu₀v₀) with hlt | hlt
        · rw [strictBelowLine_iff_areaForm_neg (hord_block i hu₀ hv₀ hlt), harea_e,
            ← strictBelowLine_iff_areaForm_neg hlt]
          exact cfg.height_below ⟨i.1 - 1, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
            u₀ hu₀ v₀ hv₀ hu₀v₀ x hx
        · rw [strictBelowLine_comm, strictBelowLine_iff_areaForm_neg (hord_block i hv₀ hu₀ hlt),
            harea_e, ← strictBelowLine_iff_areaForm_neg hlt, strictBelowLine_comm]
          exact cfg.height_below ⟨i.1 - 1, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
            u₀ hu₀ v₀ hv₀ hu₀v₀ x hx
  by_cases hi_first : i.1 = 1
  · obtain ⟨x₀, hx₀⟩ := block_nonempty cfg ⟨i.1 - 1, by omega⟩
    obtain ⟨p_cap, hp_range, hp_seq⟩ := isCap_iff.mp hC₂cap
    have hcard_n1 : C₂.card = n - 1 := by omega
    let q_cap := p_cap ∘ Fin.cast hcard_n1.symm
    have hq_range : Set.range q_cap = (C₂ : Set _) := by
      have hrc : Set.range (Fin.cast hcard_n1.symm) = Set.univ :=
        Set.eq_univ_of_forall fun m ↦ ⟨Fin.cast hcard_n1 m, by simp⟩
      rw [Set.range_comp, hrc, Set.image_univ, hp_range]
    have hq_seq : IsCapSeq q_cap :=
      hp_seq.comp_orderEmbedding (Fin.castOrderIso hcard_n1.symm).toOrderEmbedding
    have hx_lt_q0 : e x₀ 0 < q_cap ⟨0, by omega⟩ 0 := by
      have h0 : q_cap ⟨0, by omega⟩ ∈ C₂ := Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self _)
      rcases hC₂_mem _ h0 with heq | ⟨u₀, hu₀, heq⟩
      · rw [heq]; exact hx_lt_m1 x₀ hx₀
      · rw [← heq]; exact hsep_bi x₀ hx₀ u₀ hu₀
    have hcons_seq : IsCapSeq (Fin.cons (e x₀) q_cap) := by
      refine isCapSeq_cons (by omega) hq_seq hx_lt_q0 fun _ ↦ ?_
      have hmem0 : q_cap ⟨0, by omega⟩ ∈ C₂ :=
        Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self _)
      have hmem1 : q_cap ⟨1, by omega⟩ ∈ C₂ :=
        Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self _)
      have h01 : q_cap ⟨0, by omega⟩ 0 < q_cap ⟨1, by omega⟩ 0 :=
        hq_seq.1 (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin (n - 1)) < ⟨1, by omega⟩)
      have hneg1 := (strictBelowLine_iff_areaForm_neg h01).mp
        (hbelow_C₂ _ hmem0 _ hmem1 (hq_seq.injective.ne (Fin.ne_of_val_ne (by simp))) x₀ hx₀)
      have heq_af : stdPlaneOrientation.areaForm (q_cap ⟨0, by omega⟩ - e x₀)
          (q_cap ⟨1, by omega⟩ - e x₀) =
          stdPlaneOrientation.areaForm (q_cap ⟨1, by omega⟩ - q_cap ⟨0, by omega⟩)
            (e x₀ - q_cap ⟨0, by omega⟩) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      exact (areaForm_neg_iff_planarSlope_lt hx_lt_q0 h01).mp (heq_af ▸ hneg1)
    let G := Finset.univ.image (Fin.cons (e x₀) q_cap)
    have hq_G : q ∈ G := by
      obtain ⟨m, hm⟩ := (hq_range.symm ▸ Finset.mem_coe.mpr hqC₂ : q ∈ Set.range q_cap)
      exact Finset.mem_image.mpr ⟨m.succ, Finset.mem_univ _, by simpa using hm⟩
    rw [isGoodPoint_iff]
    refine ⟨G, hq_G, ?_, ?_, hcons_seq.isCap_image.isInPlanarConvexPosition⟩
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
      refine Fin.cases ?_
        (fun k ↦ hC₂_sub_P (Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self k))) m
      exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (hP'_mem (hB'_eq _ ▸
        Finset.mem_image_of_mem e hx₀)))
    · rw [Finset.card_image_of_injective _ hcons_seq.injective, Finset.card_fin]; omega
  · obtain ⟨C₁, hC₁B, hC₁card, hC₁cup⟩ :=
      (hB'_sat ⟨i.1 - 1, by omega⟩).hasCup_pred (by omega : 2 ≤ (i.1 - 1) + 2)
        (by omega : 3 ≤ n - (i.1 - 1))
    obtain ⟨p_cup, hp_range, hp_seq⟩ := isCup_iff.mp hC₁cup
    obtain ⟨p_cap, hq_range, hq_seq⟩ := isCap_iff.mp hC₂cap
    have hsepX : ∀ a : Fin C₁.card, ∀ b : Fin C₂.card, p_cup a 0 ≠ p_cap b 0 := fun a b ↦ by
      have haB := hB'_eq ⟨i.1 - 1, by omega⟩ ▸ hC₁B (hp_range ▸ Set.mem_range_self a)
      rcases Finset.mem_image.mp haB with ⟨x₀, hx₀, hx₀_eq⟩
      rw [← hx₀_eq]
      have hb1 : p_cap b ∈ C₂ := Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self b)
      rcases hC₂_mem _ hb1 with heq | ⟨u₀, hu₀, heq⟩
      · rw [heq]; exact (hx_lt_m1 x₀ hx₀).ne
      · rw [← heq]; exact (hsep_bi x₀ hx₀ u₀ hu₀).ne
    have h_above : ∀ a b : Fin C₁.card, a < b → ∀ r : Fin C₂.card,
        StrictAboveLine (p_cup a) (p_cup b) (p_cap r) := fun a b hab r ↦ by
      have haB := hB'_eq ⟨i.1 - 1, by omega⟩ ▸ hC₁B (hp_range ▸ Set.mem_range_self a)
      have hbB := hB'_eq ⟨i.1 - 1, by omega⟩ ▸ hC₁B (hp_range ▸ Set.mem_range_self b)
      rcases Finset.mem_image.mp haB with ⟨x₁, hx₁, hx₁_eq⟩
      rcases Finset.mem_image.mp hbB with ⟨x₂, hx₂, hx₂_eq⟩
      rw [← hx₁_eq, ← hx₂_eq]
      have hx₁₂ : x₁ ≠ x₂ :=
        fun h ↦ hab.ne (hp_seq.injective (hx₁_eq.symm.trans (by rw [h, hx₂_eq])))
      have hx₁₂_lt : x₁ 0 < x₂ 0 := by
        rcases lt_or_gt_of_ne
            ((cfg.isPlanarGeneric_block ⟨i.1 - 1, by omega⟩).fst_ne hx₁ hx₂ hx₁₂) with hlt | hlt
        · exact hlt
        · have hlt' := hord_block ⟨i.1 - 1, by omega⟩ hx₂ hx₁ hlt
          rw [hx₁_eq, hx₂_eq] at hlt'; exact absurd hlt' (hp_seq.1 hab).not_gt
      have h0' := hord_block ⟨i.1 - 1, by omega⟩ hx₁ hx₂ hx₁₂_lt
      have hr1 : p_cap r ∈ C₂ := Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self r)
      rcases hC₂_mem _ hr1 with hr_eq | ⟨u₀, hu₀, hu_eq⟩
      · rw [hr_eq, strictAboveLine_iff_areaForm_pos h0', ← he_q, harea_e,
          ← strictAboveLine_iff_areaForm_pos hx₁₂_lt]
        exact height_above_ball cfg ⟨i.1 - 1, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
          hx₁ hx₂ hx₁₂ hq_ball
      · rw [← hu_eq, strictAboveLine_iff_areaForm_pos h0', harea_e,
          ← strictAboveLine_iff_areaForm_pos hx₁₂_lt]
        exact cfg.height_above ⟨i.1 - 1, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
          x₁ hx₁ x₂ hx₂ hx₁₂ u₀ hu₀
    have h_below : ∀ a b : Fin C₂.card, a < b → ∀ r : Fin C₁.card,
        StrictBelowLine (p_cap a) (p_cap b) (p_cup r) := fun a b hab r ↦ by
      have hrB := hB'_eq ⟨i.1 - 1, by omega⟩ ▸ hC₁B (hp_range ▸ Set.mem_range_self r)
      rcases Finset.mem_image.mp hrB with ⟨x₀, hx₀, hx₀_eq⟩
      rw [← hx₀_eq]
      exact hbelow_C₂ _ (Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self a))
        _ (Finset.mem_coe.mp (hq_range ▸ Set.mem_range_self b))
        (hq_seq.injective.ne hab.ne) x₀ hx₀
    have hconv := isInPlanarConvexPosition_cupCap_separated_union (by omega : 2 ≤ C₁.card)
      (by omega : 2 ≤ C₂.card) hp_seq hq_seq h_above h_below hsepX
    rw [hp_range, hq_range, ← Finset.coe_union] at hconv
    have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hz1' : z ∈ Set.range p_cup := by rwa [hp_range]
      have hz2' : z ∈ Set.range p_cap := by rwa [hq_range]
      rcases hz1' with ⟨a, rfl⟩
      rcases hz2' with ⟨b, hb⟩
      exact hsepX a b (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hb.symm)
    rw [isGoodPoint_iff]
    refine ⟨C₁ ∪ C₂, Finset.mem_union_right C₁ hqC₂, ?_, ?_, hconv⟩
    · rw [Finset.coe_union]
      exact Set.union_subset
        (fun z hz ↦ Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (hC₁B hz)))) hC₂_sub_P
    · rw [Finset.card_union_of_disjoint hdisj, hC₁card, hC₂card]; omega

private lemma rotateAroundAffineEquiv_sub (q : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    rotateAroundAffineEquiv q θ z₁ - rotateAroundAffineEquiv q θ z₂ =
      planarRotate θ (z₁ - z₂) := by
  rw [rotateAroundAffineEquiv_apply, rotateAroundAffineEquiv_apply,
    add_sub_add_right_eq_sub, planarRotate_sub, sub_sub_sub_cancel_right]

private lemma rotateAroundAffineEquiv_areaForm (q : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm
        (rotateAroundAffineEquiv q θ v - rotateAroundAffineEquiv q θ u)
        (rotateAroundAffineEquiv q θ w - rotateAroundAffineEquiv q θ u) =
      stdPlaneOrientation.areaForm (v - u) (w - u) := by
  rw [rotateAroundAffineEquiv_sub, rotateAroundAffineEquiv_sub, areaForm_planarRotate]

private lemma diskRot_sep_left {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (q : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hcosθ : 0 < Real.cos θ) (hsinθ : 0 < Real.sin θ)
    (hf1 : 0 < Real.cos θ * (1 - 2 * cfg.eps) -
      Real.sin θ * (((2 * i.1 + 1 : ℕ) : ℝ) + 2 * cfg.eps))
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : dist u (gonCenter (n := n) ⟨i.1 - 1, by have := i.2; omega⟩) < cfg.eps)
    (hv : dist v (gonCenter (n := n) i) < cfg.eps) :
    rotateAroundAffineEquiv q θ u 0 < rotateAroundAffineEquiv q θ v 0 := by
  have hi2 := i.2
  have ⟨hdx, _, _, hdy⟩ := consecutive_ball_diffs cfg (a := ⟨i.1 - 1, by omega⟩) (b := i)
    (by dsimp; omega) hu hv
  have hidx : 2 * (i.1 - 1) + 3 = 2 * i.1 + 1 := by omega
  rw [hidx] at hdy
  have hrot : rotateAroundAffineEquiv q θ v 0 - rotateAroundAffineEquiv q θ u 0 =
      Real.cos θ * (v 0 - u 0) - Real.sin θ * (v 1 - u 1) := by
    rw [← PiLp.sub_apply, rotateAroundAffineEquiv_sub,
      planarRotate_apply_zero, PiLp.sub_apply, PiLp.sub_apply]
  nlinarith only [hrot, mul_lt_mul_of_pos_left hdx hcosθ, mul_lt_mul_of_pos_left hdy hsinθ, hf1]

private lemma diskRot_sep_right {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi3 : i.1 ≤ n - 3) (q : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hcosθ : 0 < Real.cos θ) (hsinθ : 0 < Real.sin θ)
    (hf2 : 0 < Real.sin θ * (((2 * i.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps) -
      Real.cos θ * (1 + 2 * cfg.eps))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : dist u (gonCenter (n := n) i) < cfg.eps)
    (hv : dist v (gonCenter (n := n) ⟨i.1 + 1, by have := cfg.hn; omega⟩) < cfg.eps) :
    rotateAroundAffineEquiv q θ v 0 < rotateAroundAffineEquiv q θ u 0 := by
  have hn := cfg.hn
  have ⟨_, hdx, hdy, _⟩ := consecutive_ball_diffs cfg (a := i) (b := ⟨i.1 + 1, by omega⟩)
    rfl hu hv
  have hrot : rotateAroundAffineEquiv q θ u 0 - rotateAroundAffineEquiv q θ v 0 =
      Real.sin θ * (v 1 - u 1) - Real.cos θ * (v 0 - u 0) := by
    rw [← PiLp.sub_apply, rotateAroundAffineEquiv_sub,
      planarRotate_apply_zero, PiLp.sub_apply, PiLp.sub_apply]
    ring
  nlinarith only [hrot, mul_lt_mul_of_pos_left hdy hsinθ, mul_lt_mul_of_pos_left hdx hcosθ, hf2]

private lemma diskRot_ord_block {n : ℕ} (cfg : GonConfig n) (q : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hcos_eps : 0 < Real.cos θ - cfg.eps * |Real.sin θ|) (k : Fin (n - 1))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ cfg.blocks k) (hv : v ∈ cfg.blocks k)
    (huv : u 0 < v 0) :
    rotateAroundAffineEquiv q θ u 0 < rotateAroundAffineEquiv q θ v 0 := by
  have hslp : |v 1 - u 1| < cfg.eps * (v 0 - u 0) := by
    have h := cfg.slope_bound k u hu v hv
      (fun h ↦ huv.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h))
    rwa [planarSlope_def, abs_div, abs_of_pos (sub_pos.mpr huv),
      div_lt_iff₀ (sub_pos.mpr huv)] at h
  have hsin_b : |Real.sin θ * (v 1 - u 1)| ≤ (cfg.eps * |Real.sin θ|) * (v 0 - u 0) := by
    rw [abs_mul, mul_comm cfg.eps, mul_assoc]
    exact mul_le_mul_of_nonneg_left hslp.le (abs_nonneg _)
  have hsin_b2 := (abs_lt.mp (lt_of_le_of_lt hsin_b
    (mul_lt_mul_of_pos_right (sub_pos.mp hcos_eps) (sub_pos.mpr huv)))).2
  have hrot : rotateAroundAffineEquiv q θ v 0 - rotateAroundAffineEquiv q θ u 0 =
      Real.cos θ * (v 0 - u 0) - Real.sin θ * (v 1 - u 1) := by
    rw [← PiLp.sub_apply, rotateAroundAffineEquiv_sub,
      planarRotate_apply_zero, PiLp.sub_apply, PiLp.sub_apply]
  linarith only [hrot, hsin_b2]

private lemma diskRot_opp_slopes {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {q a b : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqD : q ∈ gonDisk cfg i)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (he_q : e q = q)
    (P' : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP'_mem : ∀ {k : Fin (n - 1)} {z : EuclideanSpace ℝ (Fin 2)},
      z ∈ (cfg.blocks k).image e → z ∈ P')
    (hP'gen : IsPlanarGeneric (insert q (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    (harea_e : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (e v - e u) (e w - e u) =
        stdPlaneOrientation.areaForm (v - u) (w - u))
    (ha : a ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (ha_ext : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩, x ≠ a → StrictBelowLine a q x)
    (hb_ext : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩, y ≠ b → StrictBelowLine q b y)
    (hx_lt_m1 : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩, e x 0 < q 0)
    (hx_lt_p1 : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩, e y 0 < q 0)
    (hsep_bi : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩, ∀ p ∈ cfg.blocks i,
      e x 0 < e p 0)
    (hsep_ib : ∀ p ∈ cfg.blocks i, ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩,
      e y 0 < e p 0)
    (hslope_ea : 0 < planarSlope (e a) q) (hslope_eb : planarSlope (e b) q < 0)
    (hopp : ∀ p ∈ cfg.blocks i,
      stdPlaneOrientation.areaForm (p - q) (a - q) *
        stdPlaneOrientation.areaForm (p - q) (b - q) ≤ 0) :
    (∀ p ∈ cfg.blocks i, ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩,
      StrictBelowLine (e p) q (e x)) ∧
    (∀ p ∈ cfg.blocks i, ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩,
      StrictAboveLine (e p) q (e y)) := by
  have hn := cfg.hn; have hi2 := i.2
  have hq_ball : dist q (gonCenter i) < cfg.eps := (mem_gonDisk_iff cfg i).mp hqD
  have hq_not_Bi : q ∉ (cfg.blocks i).image e := fun hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨r, hr, hreq⟩
    exact hqP ((e.injective (hreq.trans he_q.symm)) ▸ (mem_blocksUnion_iff cfg).mpr ⟨i, hr⟩)
  have hq_m1 : ∀ x' ∈ cfg.blocks ⟨i.1 - 1, by omega⟩,
      0 ≤ stdPlaneOrientation.areaForm (e a - q) (e x' - q) := fun x' hx' ↦ by
    rw [← he_q, harea_e]
    by_cases hxa : x' = a
    · subst hxa; exact le_of_eq (stdPlaneOrientation.areaForm_apply_self _).symm
    · have haq0 : a 0 < q 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1))
        (lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt) hq_ball
      have hneg := (strictBelowLine_iff_areaForm_neg haq0).mp (ha_ext x' hx' hxa)
      have heq_af : stdPlaneOrientation.areaForm (a - q) (x' - q) =
          -stdPlaneOrientation.areaForm (q - a) (x' - a) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      linarith only [heq_af, hneg]
  have hq_p1 : ∀ y' ∈ cfg.blocks ⟨i.1 + 1, by omega⟩,
      stdPlaneOrientation.areaForm (e b - q) (e y' - q) ≤ 0 := fun y' hy' ↦ by
    rw [← he_q, harea_e]
    by_cases hyb : y' = b
    · subst hyb; exact le_of_eq (stdPlaneOrientation.areaForm_apply_self _)
    · have hqb0 : q 0 < b 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))
        hq_ball (lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt)
      exact ((strictBelowLine_iff_areaForm_neg hqb0).mp (hb_ext y' hy' hyb)).le
  have hslp_qp_range : ∀ p ∈ cfg.blocks i,
      planarSlope (e b) q < planarSlope (e p) q ∧ planarSlope (e p) q < planarSlope (e a) q := by
    intro p hp
    have hep_ne : e p ≠ q := fun h ↦ hq_not_Bi (h ▸ Finset.mem_image_of_mem e hp)
    have hep0 : e p 0 ≠ q 0 := hP'gen.fst_ne
      (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e hp))))
      (Set.mem_insert q _) hep_ne
    have hea_ne : e a ≠ q :=
      (hx_lt_m1 a ha).ne ∘ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    have heb_ne : e b ≠ q :=
      (hx_lt_p1 b hb).ne ∘ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    have hea_p_ne : e p ≠ e a := fun h ↦ lt_irrefl _ (h ▸ hsep_bi a ha p hp)
    have heb_p_ne : e p ≠ e b := fun h ↦ lt_irrefl _ (h ▸ hsep_ib p hp b hb)
    have hnz_a : stdPlaneOrientation.areaForm (e p - q) (e a - q) ≠ 0 := by
      simpa only [stdPlaneOrientation.areaForm_swap (e p - q) (e a - q)] using
        hP'gen.areaForm_ne_zero (Set.mem_insert q _)
          (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e hp))))
          (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e ha))))
          hep_ne.symm hea_ne.symm hea_p_ne
    have hnz_b : stdPlaneOrientation.areaForm (e p - q) (e b - q) ≠ 0 := by
      simpa only [stdPlaneOrientation.areaForm_swap (e p - q) (e b - q)] using
        hP'gen.areaForm_ne_zero (Set.mem_insert q _)
          (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e hp))))
          (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e hb))))
          hep_ne.symm heb_ne.symm heb_p_ne
    have hlt_0 : stdPlaneOrientation.areaForm (e p - q) (e a - q) *
        stdPlaneOrientation.areaForm (e p - q) (e b - q) < 0 := by
      have hle := hopp p hp
      rw [← harea_e q p a, ← harea_e q p b, he_q] at hle
      exact lt_of_le_of_ne hle (mul_ne_zero hnz_a hnz_b)
    have hfa : stdPlaneOrientation.areaForm (e p - q) (e a - q) =
        (e p 0 - q 0) * (e a 0 - q 0) * (planarSlope (e a) q - planarSlope (e p) q) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
      field_simp [sub_ne_zero.mpr hep0, (sub_pos.mpr (hx_lt_m1 a ha)).ne']; ring
    have hfb : stdPlaneOrientation.areaForm (e p - q) (e b - q) =
        (e p 0 - q 0) * (e b 0 - q 0) * (planarSlope (e b) q - planarSlope (e p) q) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
      field_simp [sub_ne_zero.mpr hep0, (sub_pos.mpr (hx_lt_p1 b hb)).ne']; ring
    rw [hfa, hfb] at hlt_0
    have hmul_eq :
        ((e p 0 - q 0) * (e a 0 - q 0) * (planarSlope (e a) q - planarSlope (e p) q)) *
        ((e p 0 - q 0) * (e b 0 - q 0) * (planarSlope (e b) q - planarSlope (e p) q)) =
        ((e p 0 - q 0) ^ 2 * ((e a 0 - q 0) * (e b 0 - q 0))) *
        ((planarSlope (e a) q - planarSlope (e p) q) *
          (planarSlope (e b) q - planarSlope (e p) q)) := by ring
    rw [hmul_eq] at hlt_0
    have hpref : 0 < (e p 0 - q 0) ^ 2 * ((e a 0 - q 0) * (e b 0 - q 0)) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hep0))
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hx_lt_m1 a ha)) (sub_neg.mpr (hx_lt_p1 b hb)))
    have hmul_neg : (planarSlope (e a) q - planarSlope (e p) q) *
        (planarSlope (e b) q - planarSlope (e p) q) < 0 :=
      (mul_neg_iff.mp hlt_0).elim (·.2) (fun h ↦ absurd hpref h.1.not_gt)
    rcases mul_neg_iff.mp hmul_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith only [h2], by linarith only [h1]⟩
    · exact absurd (by linarith only [h1, h2] : planarSlope (e a) q < planarSlope (e b) q)
        (by linarith only [hslope_ea, hslope_eb])
  refine ⟨fun p hp x hx ↦ ?_, fun p hp y hy ↦ ?_⟩
  · have hp0 : e p 0 ≠ q 0 := hP'gen.fst_ne
      (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e hp))))
      (Set.mem_insert q _) (fun h ↦ hq_not_Bi (h ▸ Finset.mem_image_of_mem e hp))
    have hslp_le : planarSlope (e a) q ≤ planarSlope (e x) q := by
      have hm := hq_m1 x hx
      have hfx : stdPlaneOrientation.areaForm (e a - q) (e x - q) =
          (e a 0 - q 0) * (e x 0 - q 0) * (planarSlope (e x) q - planarSlope (e a) q) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
        field_simp [(sub_pos.mpr (hx_lt_m1 a ha)).ne', (sub_pos.mpr (hx_lt_m1 x hx)).ne']; ring
      rw [hfx] at hm
      have hpos : 0 < (e a 0 - q 0) * (e x 0 - q 0) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr (hx_lt_m1 a ha)) (sub_neg.mpr (hx_lt_m1 x hx))
      rcases mul_nonneg_iff.mp hm with h1 | h1
      · linarith only [h1.2]
      · exact absurd hpos (not_lt.mpr h1.1)
    have hx_sub : e x 0 - q 0 < 0 := sub_neg.mpr (hx_lt_m1 x hx)
    have hmul := mul_lt_mul_of_neg_right (lt_of_lt_of_le (hslp_qp_range p hp).2 hslp_le) hx_sub
    have heq : planarSlope (e x) q * (e x 0 - q 0) = e x 1 - q 1 := by
      rw [planarSlope_comm (e x) q, planarSlope_def, div_mul_cancel₀ _ hx_sub.ne]
    rw [heq] at hmul
    rw [strictBelowLine_comm, strictBelowLine_iff, planarSlope_comm q (e p)]
    exact ⟨hp0.symm, by linarith only [hmul]⟩
  · have hp0 : e p 0 ≠ q 0 := hP'gen.fst_ne
      (Set.mem_insert_of_mem q (Finset.mem_coe.mpr (hP'_mem (Finset.mem_image_of_mem e hp))))
      (Set.mem_insert q _) (fun h ↦ hq_not_Bi (h ▸ Finset.mem_image_of_mem e hp))
    have hslp_le : planarSlope (e y) q ≤ planarSlope (e b) q := by
      have hm := hq_p1 y hy
      have hfy : stdPlaneOrientation.areaForm (e b - q) (e y - q) =
          (e b 0 - q 0) * (e y 0 - q 0) * (planarSlope (e y) q - planarSlope (e b) q) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
        field_simp [(sub_pos.mpr (hx_lt_p1 b hb)).ne', (sub_pos.mpr (hx_lt_p1 y hy)).ne']; ring
      rw [hfy] at hm
      have hpos : 0 < (e b 0 - q 0) * (e y 0 - q 0) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr (hx_lt_p1 b hb)) (sub_neg.mpr (hx_lt_p1 y hy))
      rcases mul_nonpos_iff.mp hm with h1 | h1
      · linarith only [h1.2]
      · exact absurd hpos (not_lt.mpr h1.1)
    have hy_sub : e y 0 - q 0 < 0 := sub_neg.mpr (hx_lt_p1 y hy)
    have hmul := mul_lt_mul_of_neg_right (lt_of_le_of_lt hslp_le (hslp_qp_range p hp).1) hy_sub
    have heq : planarSlope (e y) q * (e y 0 - q 0) = e y 1 - q 1 := by
      rw [planarSlope_comm (e y) q, planarSlope_def, div_mul_cancel₀ _ hy_sub.ne]
    rw [heq] at hmul
    rw [strictAboveLine_comm, strictAboveLine_iff, planarSlope_comm q (e p)]
    exact ⟨hp0.symm, by linarith only [hmul]⟩

private lemma diskRot_isPlanarGeneric {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q)
    (θ : ℝ)
    (hθ_rot : ∀ u ∈ insert q cfg.blocksUnion, ∀ v ∈ insert q cfg.blocksUnion, u ≠ v →
      planarRotate θ (u - q) 0 ≠
        planarRotate θ (v - q) 0) :
    let e := rotateAroundAffineEquiv q θ
    IsPlanarGeneric
      (insert q ((cfg.blocksUnion.image e : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro e
  have he_apply := rotateAroundAffineEquiv_apply q θ
  have he_q : e q = q := by
    rw [he_apply, sub_self, (show planarRotate θ 0 = 0 from ext_fin_two.mpr ⟨by simp, by simp⟩),
      zero_add]
  have harea_e := rotateAroundAffineEquiv_areaForm q θ
  have himg : insert q ((cfg.blocksUnion.image e : Finset _) : Set _) =
      e '' insert q (cfg.blocksUnion : Set _) := by
    ext z; simp only [Finset.coe_image, Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      exacts [⟨_, Or.inl rfl, he_q⟩, ⟨w, Or.inr hw, rfl⟩]
    · rintro ⟨w, rfl | hw, rfl⟩
      exacts [Or.inl he_q, Or.inr ⟨w, hw, rfl⟩]
  rw [himg, isPlanarGeneric_iff]
  refine ⟨(inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mpr ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ huv huw hvw
    rw [harea_e]
    exact (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero
      (by simpa [Finset.coe_insert] using hu) (by simpa [Finset.coe_insert] using hv)
      (by simpa [Finset.coe_insert] using hw)
      (fun h ↦ huv (congrArg e h)) (fun h ↦ huw (congrArg e h)) (fun h ↦ hvw (congrArg e h))
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h0
    by_contra huv
    have h0' : planarRotate θ (u - q) 0 =
        planarRotate θ (v - q) 0 := by
      have he0 : ∀ z, e z 0 = planarRotate θ (z - q) 0 + q 0 :=
        fun z ↦ by rw [he_apply]; simp
      dsimp only at h0; rw [he0, he0] at h0; linarith only [h0]
    exact hθ_rot u (by simpa [Finset.coe_insert] using hu)
      v (by simpa [Finset.coe_insert] using hv) (fun h ↦ huv (congrArg e h)) h0'

private lemma exists_good_disk_opposite_sides {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqD : q ∈ gonDisk cfg i)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩)
    (hb : b ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩)
    (ha_ext : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by have := i.2; omega⟩, x ≠ a → StrictBelowLine a q x)
    (hb_ext : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩, y ≠ b → StrictBelowLine q b y)
    (hopp : ∀ p ∈ cfg.blocks i,
      stdPlaneOrientation.areaForm (p - q) (a - q) *
        stdPlaneOrientation.areaForm (p - q) (b - q) ≤ 0) :
    IsGoodPoint cfg.blocksUnion n q := by
  classical
  have hn := cfg.hn; have hi2 := i.2
  have hq_ball : dist q (gonCenter i) < cfg.eps := (mem_gonDisk_iff cfg i).mp hqD
  obtain ⟨θ, hθ_pi3, hcosθ, hsinθ, hcos_eps, hf1, hf2, hf3, hθ_rot⟩ :=
    exists_disk_rot_angle cfg i hi1 q
  let e := rotateAroundAffineEquiv q θ
  have he_apply := rotateAroundAffineEquiv_apply q θ
  have he_q : e q = q := by
    rw [he_apply, sub_self, (show planarRotate θ 0 = 0 from ext_fin_two.mpr ⟨by simp, by simp⟩),
      zero_add]
  rw [← isGoodPoint_image_affineEquiv_iff e, he_q]
  let P' := cfg.blocksUnion.image e
  let B' := fun k : Fin (n - 1) ↦ (cfg.blocks k).image e
  have harea_e : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (e v - e u) (e w - e u) =
        stdPlaneOrientation.areaForm (v - u) (w - u) := rotateAroundAffineEquiv_areaForm q θ
  have hP'gen : IsPlanarGeneric (insert q (P' : Set (EuclideanSpace ℝ (Fin 2)))) :=
    diskRot_isPlanarGeneric cfg hqgen θ hθ_rot
  have hrot_m1 := fun {u v} ↦ diskRot_sep_left cfg i hi1 q θ hcosθ hsinθ hf1 (u := u) (v := v)
  have hrot_p1 := fun {u v} ↦ diskRot_sep_right cfg i hi3 q θ hcosθ hsinθ hf2 (u := u) (v := v)
  have hq_dist_m1_y : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by omega⟩, e x 1 < q 1 := fun x hx ↦ by
    have ⟨hdx, _, hdy, _⟩ := consecutive_ball_diffs cfg (a := ⟨i.1 - 1, by omega⟩) (b := i)
      (by dsimp; omega) (lt_trans (cfg.in_ball _ x hx) cfg.hdelta_lt) hq_ball
    have hidx : 2 * (i.1 - 1) + 3 = 2 * i.1 + 1 := by omega
    rw [hidx] at hdy
    have hrot : q 1 - e x 1 = Real.sin θ * (q 0 - x 0) + Real.cos θ * (q 1 - x 1) := by
      rw [he_apply]; simp only [PiLp.add_apply,
        planarRotate_apply_one, PiLp.sub_apply]; ring
    nlinarith only [hrot, mul_lt_mul_of_pos_left hdx hsinθ, mul_lt_mul_of_pos_left hdy hcosθ, hf3]
  have hq_dist_p1_y : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by omega⟩, q 1 < e y 1 := fun y hy ↦ by
    have ⟨hdx, _, hdy, _⟩ := consecutive_ball_diffs cfg (a := i) (b := ⟨i.1 + 1, by omega⟩)
      rfl hq_ball (lt_trans (cfg.in_ball _ y hy) cfg.hdelta_lt)
    have hle2 : ((2 * i.1 + 1 : ℕ) : ℝ) ≤ ((2 * i.1 + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * i.1 + 1 ≤ 2 * i.1 + 3)
    have hdy' : ((2 * i.1 + 1 : ℕ) : ℝ) - 2 * cfg.eps < y 1 - q 1 := by
      linarith only [hle2, hdy]
    have hrot : e y 1 - q 1 = Real.sin θ * (y 0 - q 0) + Real.cos θ * (y 1 - q 1) := by
      rw [he_apply]; simp only [PiLp.add_apply,
        planarRotate_apply_one, PiLp.sub_apply]; ring
    nlinarith only [hrot, mul_lt_mul_of_pos_left hdx hsinθ, mul_lt_mul_of_pos_left hdy' hcosθ, hf3]
  have hx_lt_m1 : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by omega⟩, e x 0 < q 0 := fun x hx ↦
    he_q ▸ hrot_m1 (lt_trans (cfg.in_ball _ x hx) cfg.hdelta_lt) hq_ball
  have hx_lt_p1 : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by omega⟩, e y 0 < q 0 := fun y hy ↦
    he_q ▸ hrot_p1 hq_ball (lt_trans (cfg.in_ball _ y hy) cfg.hdelta_lt)
  have hsep_bi : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by omega⟩, ∀ p ∈ cfg.blocks i, e x 0 < e p 0 :=
    fun x hx p hp ↦ hrot_m1 (lt_trans (cfg.in_ball _ x hx) cfg.hdelta_lt)
      (lt_trans (cfg.in_ball _ p hp) cfg.hdelta_lt)
  have hsep_ib : ∀ p ∈ cfg.blocks i, ∀ y ∈ cfg.blocks ⟨i.1 + 1, by omega⟩, e y 0 < e p 0 :=
    fun p hp y hy ↦ hrot_p1 (lt_trans (cfg.in_ball _ p hp) cfg.hdelta_lt)
      (lt_trans (cfg.in_ball _ y hy) cfg.hdelta_lt)
  have hord_block := fun k {u v} ↦ diskRot_ord_block cfg q θ hcos_eps k (u := u) (v := v)
  have hq_not_B' : ∀ k : Fin (n - 1), q ∉ B' k := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨r, hr, hreq⟩
    exact hqP ((e.injective (hreq.trans he_q.symm)) ▸ (mem_blocksUnion_iff cfg).mpr ⟨k, hr⟩)
  have hP'_mem : ∀ {k : Fin (n - 1)} {z : EuclideanSpace ℝ (Fin 2)},
      z ∈ B' k → z ∈ P' := fun {k} {z} hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact Finset.mem_image_of_mem e ((mem_blocksUnion_iff cfg).mpr ⟨k, hw⟩)
  have hslope_e_ea : 0 < planarSlope (e a) q := by
    rw [planarSlope_def]
    exact div_pos (sub_pos.mpr (hq_dist_m1_y a ha)) (sub_pos.mpr (hx_lt_m1 a ha))
  have hslope_e_eb : planarSlope (e b) q < 0 := by
    rw [planarSlope_def]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hq_dist_p1_y b hb)) (sub_pos.mpr (hx_lt_p1 b hb))
  obtain ⟨hbelow_qp_m1, habove_qp_p1⟩ := diskRot_opp_slopes cfg i hi1 hi3 hqP hqD e he_q P'
    hP'_mem hP'gen harea_e ha hb ha_ext hb_ext hx_lt_m1 hx_lt_p1 hsep_bi hsep_ib
    hslope_e_ea hslope_e_eb hopp
  have hB'_sat : ∀ k : Fin (n - 1), IsCupCapSaturated (k.1 + 2) (n - k.1) (B' k) := fun k ↦ by
    have hsat := isAngleCupCapSaturated_iff.mp (cfg.sat_angle k) θ
      ⟨by linarith [hθ_pi3.1, Real.pi_pos], hθ_pi3.2⟩ q
    have himg : (cfg.blocks k).image
        (fun p ↦ planarRotate θ (p - q) + q) = B' k := by
      ext z
      simp only [B', Finset.mem_image]
      exact exists_congr fun p ↦ and_congr_right fun _ ↦ by rw [← he_apply p]
    rwa [himg] at hsat
  have hB'i_gen : IsPlanarGeneric (insert q (B' i : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hP'gen.subset (Set.insert_subset_insert fun _ hz ↦ Finset.mem_coe.mpr (hP'_mem hz))
  rcases (hB'_sat i).hasCup_or_hasCap_insert (hq_not_B' i) hB'i_gen with
      ⟨C₁, hC₁sub, hC₁card, hC₁cup⟩ | ⟨C₂, hC₂sub, hC₂card, hC₂cap⟩
  · exact exists_good_disk_opposite_cup cfg i hi3 hqD e he_q P' B' (fun _ ↦ rfl) hP'_mem
      hB'_sat hx_lt_p1 hsep_ib hord_block harea_e habove_qp_p1 hC₁sub hC₁card hC₁cup
  · exact exists_good_disk_opposite_cap cfg i hi1 hi3 hqD e he_q P' B' (fun _ ↦ rfl) hP'_mem
      hB'_sat hx_lt_m1 hsep_bi hord_block harea_e hbelow_qp_m1 hC₂sub hC₂card hC₂cap

/-- **Disk saturation (`\label{prop:disk}`, `main.tex:825-844`)**: for every interior disk index
`1 ≤ i.1 ≤ n - 3`, every generic new point `q ∉ cfg.blocksUnion` inside `gonDisk cfg i` is good.
-/
theorem prop_disk_good {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    (hi1 : 1 ≤ i.1) (hi3 : i.1 ≤ n - 3) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqD : q ∈ gonDisk cfg i)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    IsGoodPoint cfg.blocksUnion n q := by
  have hn := cfg.hn
  have hq_ball : dist q (gonCenter i) < cfg.eps := (mem_gonDisk_iff cfg i).mp hqD
  obtain ⟨a, ha, ha_min⟩ :=
    (cfg.blocks ⟨i.1 - 1, by omega⟩).exists_min_image (fun x ↦ planarSlope x q)
      (block_nonempty cfg _)
  obtain ⟨b, hb, hb_max⟩ :=
    (cfg.blocks ⟨i.1 + 1, by omega⟩).exists_max_image (fun y ↦ planarSlope q y)
      (block_nonempty cfg _)
  have hq_mem_ins : ∀ {k : Fin (n - 1)} {z : EuclideanSpace ℝ (Fin 2)},
      z ∈ cfg.blocks k → z ∈ insert q (cfg.blocksUnion : Set _) :=
    fun {k} {z} hz ↦ Set.mem_insert_of_mem q (Finset.mem_coe.mpr
      ((mem_blocksUnion_iff cfg).mpr ⟨k, hz⟩))
  have ha_ext : ∀ x ∈ cfg.blocks ⟨i.1 - 1, by omega⟩, x ≠ a → StrictBelowLine a q x := by
    intro x hx hxa
    have haq : a 0 < q 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1))
      (lt_trans (cfg.in_ball _ a ha) cfg.hdelta_lt) hq_ball
    have hxq : x 0 < q 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1))
      (lt_trans (cfg.in_ball _ x hx) cfg.hdelta_lt) hq_ball
    have hne_slp : planarSlope a q ≠ planarSlope x q := fun heq ↦ by
      have h1 : stdPlaneOrientation.areaForm (q - a) (x - a) =
          -(q 0 - a 0) * (q 0 - x 0) * (planarSlope x q - planarSlope a q) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
        field_simp [sub_ne_zero.mpr haq.ne', sub_ne_zero.mpr hxq.ne']; ring
      have hq_a : q ≠ a := fun h ↦ hqP (h ▸ (mem_blocksUnion_iff cfg).mpr ⟨_, ha⟩)
      have hq_x : q ≠ x := fun h ↦ hqP (h ▸ (mem_blocksUnion_iff cfg).mpr ⟨_, hx⟩)
      exact (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero (hq_mem_ins ha)
        (Set.mem_insert q _) (hq_mem_ins hx) hq_a.symm hxa.symm hq_x
        (by rw [h1, ← heq, sub_self, mul_zero])
    have hx_sub : x 0 - q 0 < 0 := sub_neg.mpr hxq
    have hmul := mul_lt_mul_of_neg_right (lt_of_le_of_ne (ha_min x hx) hne_slp) hx_sub
    have heq : planarSlope x q * (x 0 - q 0) = x 1 - q 1 := by
      rw [planarSlope_comm x q, planarSlope_def, div_mul_cancel₀ _ hx_sub.ne]
    have hline : planarSlope a q * (x 0 - a 0) =
        planarSlope a q * (x 0 - q 0) + (q 1 - a 1) := by
      rw [planarSlope_def]; field_simp [(sub_pos.mpr haq).ne']; ring
    exact strictBelowLine_iff.mpr ⟨haq.ne, by linarith only [hmul, heq, hline]⟩
  have hb_ext : ∀ y ∈ cfg.blocks ⟨i.1 + 1, by omega⟩, y ≠ b → StrictBelowLine q b y := by
    intro y hy hyb
    have hqb : q 0 < b 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))
      hq_ball (lt_trans (cfg.in_ball _ b hb) cfg.hdelta_lt)
    have hqy : q 0 < y 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))
      hq_ball (lt_trans (cfg.in_ball _ y hy) cfg.hdelta_lt)
    have hne_slp : planarSlope q y ≠ planarSlope q b := fun heq ↦ by
      have h1 : stdPlaneOrientation.areaForm (b - q) (y - q) =
          (b 0 - q 0) * (y 0 - q 0) * (planarSlope q y - planarSlope q b) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, planarSlope_def]
        field_simp [sub_ne_zero.mpr hqb.ne', sub_ne_zero.mpr hqy.ne']
      have hq_b_ne : q ≠ b := fun h ↦ hqP (h ▸ (mem_blocksUnion_iff cfg).mpr ⟨_, hb⟩)
      have hq_y_ne : q ≠ y := fun h ↦ hqP (h ▸ (mem_blocksUnion_iff cfg).mpr ⟨_, hy⟩)
      exact (isGenericWithRespectTo_iff.mp hqgen).areaForm_ne_zero (Set.mem_insert q _)
        (hq_mem_ins hb) (hq_mem_ins hy) hq_b_ne hq_y_ne hyb.symm
        (by rw [h1, heq, sub_self, mul_zero])
    have hy_sub : 0 < y 0 - q 0 := sub_pos.mpr hqy
    have hmul := mul_lt_mul_of_pos_right (lt_of_le_of_ne (hb_max y hy) hne_slp) hy_sub
    have heq : planarSlope q y * (y 0 - q 0) = y 1 - q 1 := by
      rw [planarSlope_def, div_mul_cancel₀ _ hy_sub.ne']
    exact strictBelowLine_iff.mpr ⟨hqb.ne, by linarith only [hmul, heq]⟩
  by_cases hsame : ∃ p ∈ cfg.blocks i,
      0 < stdPlaneOrientation.areaForm (p - q) (a - q) *
        stdPlaneOrientation.areaForm (p - q) (b - q)
  · rcases hsame with ⟨p, hp, hpos⟩
    exact exists_good_disk_same_side cfg i hi1 hi3 hqP hqD hqgen ha hp hb hpos
  · push Not at hsame
    exact exists_good_disk_opposite_sides cfg i hi1 hi3 hqP hqD hqgen ha hb ha_ext hb_ext hsame

end PropDisk

end Papers.arxiv_2312_01223

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.PolylineBuild

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Simultaneous Multi-Path RAC Polyline Extension (Repaired Lemma 2)

Completes the repaired simultaneous multi-path version of Lemma 2 (`lemma:polyline_construction`,
`main.tex:402`) used in Section 4 of arXiv:2308.10600. Builds on `PolylineBuild.lean` to prove
that all old-new and new-new segment intersections are strict right-angle crossings with no
vertex lying on any open segment.

## Main results

* `exists_multi_rac_polyline_extension`: simultaneous multi-path RAC polyline extension with
  exact segment count `p j` whenever `3 * (S₀.card + 2 * t) + 2 ≤ p j`.
-/

public section

namespace Papers.arxiv_2308_10600

open scoped BigOperators

section Helpers

variable {V₀ : Finset ℂ} {S₀ : Finset (ℂ × ℂ)} {t : ℕ} {ends : Fin t → ℂ × ℂ}

/-- No point of `prevPts V₀ S₀ G.m t` lies in the open interior of any segment of `extPts`. -/
private theorem extPts_seg_not_allPts (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (i : Fin (p j))
    (v : ℂ) (hv : v ∈ prevPts V₀ S₀ G.m t) :
    ¬ OnOpenSeg (extPts G hp j i.castSucc) (extPts G hp j i.succ) v := by
  intro hon
  obtain ⟨u, hu, huv⟩ := (onOpenSeg_iff _ _ _).mp hon
  rcases extPts_seg_class G hp j i with ⟨_, α, β, hα0, hαβ, hβ1, ha, hb⟩ |
      ⟨α, β, hα0, hαβ, hβ1, ha, hb, _, _⟩ | ⟨q, ha, hb⟩ | ⟨q, ha, hb⟩
  · rw [ha, hb, segPt_subseg] at huv
    set τ := α + u * (β - α)
    have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := subseg_param_mem_Ioo hα0 hαβ hβ1 hu
    have hv_ne_s : v ≠ (ends j).1 := fun h => by
      linarith [segPt_inj_of_ne (G.m_ne_ends j).1.symm
        ((huv.trans h).trans (segPt_zero _ _).symm), hτ.1]
    have hcol : cross2 (v - (ends j).1) (G.m j - (ends j).1) = 0 := by
      rw [← huv, segPt_eq, add_sub_cancel_left, cross2_smul_left, cross2_self, mul_zero]
    rcases (mem_prevPts_iff _ _ _ _ _).mp hv with hV | hS1 | hS2 | ⟨r, _, hmr⟩
    · exact G.L1 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl hV)) hv_ne_s hcol
    · exact G.L1 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inl hS1))) hv_ne_s hcol
    · exact G.L1 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl hS2)))) hv_ne_s hcol
    · exact extStub_ne_m G j r hτ (huv.trans hmr.symm)
  · rw [ha, hb, segPt_subseg] at huv
    set τ := α + u * (β - α)
    have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := subseg_param_mem_Ioo hα0 hαβ hβ1 hu
    have hv_ne_t : v ≠ (ends j).2 := fun h => by
      linarith [segPt_inj_of_ne (G.m_ne_ends j).2
        ((huv.trans h).trans (segPt_one _ _).symm), hτ.2]
    have hcol : cross2 (v - (ends j).2) (G.m j - (ends j).2) = 0 := by
      have hsub : v - (ends j).2 = (1 - τ) • (G.m j - (ends j).2) := by
        rw [← huv, segPt_eq]; simp only [Complex.real_smul]; push_cast; ring
      rw [hsub, cross2_smul_left, cross2_self, mul_zero]
    rcases (mem_prevPts_iff _ _ _ _ _).mp hv with hV | hS1 | hS2 | ⟨r, _, hmr⟩
    · exact G.L2 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl hV)) hv_ne_t hcol
    · exact G.L2 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inl hS1))) hv_ne_t hcol
    · exact G.L2 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl hS2)))) hv_ne_t hcol
    · rcases lt_trichotomy r.val j.val with hlt | heq | hgt
      · exact G.L2 j v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨r, hlt, hmr⟩))))
          hv_ne_t hcol
      · have hrj : r = j := Fin.ext heq; rw [hrj] at hmr
        linarith [segPt_inj_of_ne (G.m_ne_ends j).2
          ((huv.trans hmr.symm).trans (segPt_zero _ _).symm), hτ.1]
      · exact G.stub_avoid r (G.m j, (ends j).2)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j, hgt, rfl⟩))) 1 ⟨zero_lt_one, le_rfl⟩
          ((onClosedSeg_iff _ _ _).mpr ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, by rw [segPt_one, hmr, huv]⟩)
  · have hsp := extPts_jog_spec G j q
    have hle : ‖v - extCrossPt G j (G.sortedSegs j)[q]‖ ≤ G.r := by
      rw [← huv, ha, hb]
      exact norm_segPt_sub_le hsp.1.le hsp.2.1.le ⟨hu.1.le, hu.2.le⟩
    exact extBall_avoid_pt G j (G.sortedSegs j)[q] (List.getElem_mem _) v hv v
      (by linarith [G.r_pos]) rfl
  · have hsp := extPts_jog_spec G j q
    have hle : ‖v - extCrossPt G j (G.sortedSegs j)[q]‖ ≤ G.r := by
      rw [← huv, ha, hb]
      exact norm_segPt_sub_le hsp.2.1.le hsp.2.2.1.le ⟨hu.1.le, hu.2.le⟩
    exact extBall_avoid_pt G j (G.sortedSegs j)[q] (List.getElem_mem _) v hv v
      (by linarith [G.r_pos]) rfl

/-- A `chordPiece` of `j` never meets any `e ∈ prevSegs S₀ ends G.m j.val` in open interiors. -/
private theorem extChordPiece_disj_prev (G : GenericPathSetup V₀ S₀ ends) (j : Fin t)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (havoid : ∀ q : Fin (G.sortedSegs j).length,
      let τ := crossParam (G.m j) (ends j).2 ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2
      β ≤ τ - G.r / ‖(ends j).2 - G.m j‖ ∨ τ + G.r / ‖(ends j).2 - G.m j‖ ≤ α)
    {e : ℂ × ℂ} (he : e ∈ prevSegs S₀ ends G.m j.val)
    {u w : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    segPt (segPt (G.m j) (ends j).2 α) (segPt (G.m j) (ends j).2 β) u ≠ segPt e.1 e.2 w := by
  intro heq
  rw [segPt_subseg] at heq
  have hτ := subseg_param_mem_Ioo hα0 hαβ hβ1 hu
  have hcr : SegProperCrosses (G.m j) (ends j).2 e.1 e.2 :=
    (segProperCrosses_iff _ _ _ _).mpr ⟨_, hτ, w, hw, heq⟩
  have he_sorted : e ∈ G.sortedSegs j := (G.mem_sortedSegs j e).mpr ⟨he, hcr⟩
  obtain ⟨qv, hqv, hget⟩ := List.mem_iff_getElem.mp he_sorted
  let q : Fin (G.sortedSegs j).length := ⟨qv, hqv⟩
  have hnp : cross2 ((ends j).2 - G.m j) (e.2 - e.1) ≠ 0 := by
    rw [cross2_antisymm]; exact neg_ne_zero.mpr (G.nonpar j e he).1
  have hpeq : α + u * (β - α) = crossParam (G.m j) (ends j).2 e.1 e.2 :=
    param_eq_crossParam hnp heq
  have hδ_pos : 0 < G.r / ‖(ends j).2 - G.m j‖ :=
    div_pos G.r_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (G.m_ne_ends j).2.symm))
  have hav := havoid q
  have hget' : (G.sortedSegs j)[q] = e := hget
  rw [hget'] at hav
  rcases hav with hL | hR <;> nlinarith [hu.1, hu.2]

/-- A `jogPar` segment never meets any `e ∈ prevSegs S₀ ends G.m t` in its open interior. -/
private theorem extJogPar_disj_all (G : GenericPathSetup V₀ S₀ ends) (j : Fin t)
    (q : Fin (G.sortedSegs j).length) {e : ℂ × ℂ} (he : e ∈ prevSegs S₀ ends G.m t)
    {s w : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let e_q := (G.sortedSegs j)[q]
    let x := extCrossPt G j e_q
    let u := unitVec ((ends j).2 - G.m j)
    let d := unitVec (e_q.2 - e_q.1)
    segPt (x - G.r • u) (reflJogPt x u d G.r) s ≠ segPt e.1 e.2 w := by
  dsimp only; intro heq
  have hsp := extPts_jog_spec G j q
  set e_q := (G.sortedSegs j)[q]
  set x := extCrossPt G j e_q
  set u := unitVec ((ends j).2 - G.m j)
  set d := unitVec (e_q.2 - e_q.1)
  by_cases hch : e = (G.m j, (ends j).2)
  · rw [hch] at heq
    have hcol : cross2 u (segPt (x - G.r • u) (reflJogPt x u d G.r) s - x) = 0 := by
      rw [heq]
      have hsub : segPt (G.m j) (ends j).2 w - x =
          (w - crossParam (G.m j) (ends j).2 e_q.1 e_q.2) • ((ends j).2 - G.m j) := by
        dsimp only [x]; rw [extCrossPt_eq, segPt_eq, segPt_eq]
        simp only [Complex.real_smul]; push_cast; ring
      dsimp only [u]
      rw [hsub, unitVec_eq, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
    exact hsp.2.2.2.2.2.2.2.1 s hs.1.ne' hcol
  · by_cases hsame : e = e_q
    · rw [hsame] at heq
      have hcol : cross2 d (segPt (x - G.r • u) (reflJogPt x u d G.r) s - x) = 0 := by
        obtain ⟨w₀, _, hw₀⟩ := (onOpenSeg_iff _ _ _).mp (G.cross_spec j e_q (List.getElem_mem _)).2
        rw [heq]
        have hsub : segPt e_q.1 e_q.2 w - x = (w - w₀) • (e_q.2 - e_q.1) := by
          dsimp only [x]; rw [extCrossPt_eq, ← hw₀, segPt_eq, segPt_eq]
          simp only [Complex.real_smul]; push_cast; ring
        dsimp only [d]
        rw [hsub, unitVec_eq, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
      exact mul_ne_zero G.r_pos.ne' hsp.2.2.2.2.2.2.2.2.2.2.1
        ((hsp.2.2.2.2.2.2.1 s).symm.trans hcol)
    · have hle : ‖segPt (x - G.r • u) (reflJogPt x u d G.r) s - x‖ ≤ G.r :=
        norm_segPt_sub_le hsp.1.le hsp.2.1.le ⟨hs.1.le, hs.2.le⟩
      exact G.ball_avoid_seg j e_q (List.getElem_mem _) e he hch hsame _
        (by rw [← extCrossPt_eq]; linarith [G.r_pos])
        ((onClosedSeg_iff _ _ _).mpr ⟨w, hw, heq.symm⟩)

/-- A `jogCross` segment meets `e ∈ prevSegs S₀ ends G.m t` in its open interior only when
`e = (G.sortedSegs j)[q]`, in which case it is orthogonal to `e.2 - e.1`. -/
private theorem extJogCross_inter_all (G : GenericPathSetup V₀ S₀ ends) (j : Fin t)
    (q : Fin (G.sortedSegs j).length) {e : ℂ × ℂ} (he : e ∈ prevSegs S₀ ends G.m t)
    {s w : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPt (reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
        (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r)
      (extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j)) s =
      segPt e.1 e.2 w) :
    e = (G.sortedSegs j)[q] ∧
    Orthogonal ((extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j)) -
      reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
        (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r) (e.2 - e.1) := by
  have hsp := extPts_jog_spec G j q
  set e_q := (G.sortedSegs j)[q]
  set x := extCrossPt G j e_q
  set u := unitVec ((ends j).2 - G.m j)
  set d := unitVec (e_q.2 - e_q.1)
  by_cases hch : e = (G.m j, (ends j).2)
  · exfalso; rw [hch] at heq
    have hcol : cross2 u (segPt (reflJogPt x u d G.r) (x + G.r • u) s - x) = 0 := by
      rw [heq]
      have hsub : segPt (G.m j) (ends j).2 w - x =
          (w - crossParam (G.m j) (ends j).2 e_q.1 e_q.2) • ((ends j).2 - G.m j) := by
        dsimp only [x]; rw [extCrossPt_eq, segPt_eq, segPt_eq]
        simp only [Complex.real_smul]; push_cast; ring
      dsimp only [u]
      rw [hsub, unitVec_eq, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
    exact hsp.2.2.2.2.2.2.2.2.1 s hs.2.ne hcol
  · by_cases hsame : e = e_q
    · refine ⟨hsame, ?_⟩
      rw [hsame, orthogonal_iff]
      have horth : dot2 (x + G.r • u - reflJogPt x u d G.r) (unitVec (e_q.2 - e_q.1)) = 0 :=
        (orthogonal_iff _ _).mp hsp.2.2.2.1
      rw [unitVec_eq, dot2_smul_right] at horth
      have hne : ‖e_q.2 - e_q.1‖⁻¹ ≠ 0 :=
        inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (G.allSegs_ne e_q (hsame ▸ he)).symm))
      exact (mul_eq_zero.mp horth).resolve_left hne
    · exfalso
      have hle : ‖segPt (reflJogPt x u d G.r) (x + G.r • u) s - x‖ ≤ G.r :=
        norm_segPt_sub_le hsp.2.1.le hsp.2.2.1.le ⟨hs.1.le, hs.2.le⟩
      exact G.ball_avoid_seg j e_q (List.getElem_mem _) e he hch hsame _
        (by rw [← extCrossPt_eq]; linarith [G.r_pos])
        ((onClosedSeg_iff _ _ _).mpr ⟨w, hw, heq.symm⟩)

/-- No vertex `extPts G hp j₂ k₂` lies in the open interior of any segment
`(extPts G hp j₁ i₁.castSucc, extPts G hp j₁ i₁.succ)`. -/
private theorem extPts_no_vert_on_open (G : GenericPathSetup V₀ S₀ ends)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    {p : Fin t → ℕ} (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j)
    (j₁ j₂ : Fin t) (i₁ : Fin (p j₁)) (k₂ : Fin (p j₂ + 1)) :
    ¬ OnOpenSeg (extPts G hp j₁ i₁.castSucc) (extPts G hp j₁ i₁.succ) (extPts G hp j₂ k₂) := by
  intro hon
  have hallPts_s : ∀ j, (ends j).1 ∈ prevPts V₀ S₀ G.m t := fun j =>
    (mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j).1)
  have hallPts_t : ∀ j, (ends j).2 ∈ prevPts V₀ S₀ G.m t := fun j =>
    (mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j).2)
  have hallPts_m : ∀ j, G.m j ∈ prevPts V₀ S₀ G.m t := fun j =>
    (mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨j, j.isLt, rfl⟩)))
  by_cases hk0 : k₂.val = 0
  · have hk' : extPts G hp j₂ k₂ = (ends j₂).1 :=
      (congrArg (extPts G hp j₂) (Fin.ext hk0)).trans (extPts_zero G hp j₂)
    exact extPts_seg_not_allPts G hp j₁ i₁ _ (hallPts_s j₂) (hk' ▸ hon)
  · by_cases hkl : k₂.val = p j₂
    · have hk' : extPts G hp j₂ k₂ = (ends j₂).2 :=
        (congrArg (extPts G hp j₂) (Fin.ext hkl)).trans (extPts_last G hp j₂)
      exact extPts_seg_not_allPts G hp j₁ i₁ _ (hallPts_t j₂) (hk' ▸ hon)
    · obtain ⟨u, hu, huv⟩ := (onOpenSeg_iff _ _ _).mp hon
      rcases extPts_vert_zone G hp j₂ k₂ (by omega) (by omega) with
          ⟨hk2d, hk2eq, hτ2⟩ | ⟨_, hk2eq⟩ | ⟨q₂, o₂, _, hn2, ha2, hb2, hc2⟩
      · have hτ2' : _ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨hτ2.1, hτ2.2.trans ((extEps_lt_half G j₂).trans (by norm_num))⟩
        rcases extPts_seg_class G hp j₁ i₁ with ⟨hi1d, α, β, hα0, hαβ, hβ1, ha, hb⟩ |
            ⟨α, β, hα0, hαβ, hβ1, ha, hb, havoid, _⟩ | ⟨q₁, ha, hb⟩ | ⟨q₁, ha, hb⟩
        · rw [ha, hb, segPt_subseg] at huv
          set τ₁ := α + u * (β - α)
          have hτ1 : τ₁ ∈ Set.Ioo (0 : ℝ) 1 := subseg_param_mem_Ioo hα0 hαβ hβ1 hu
          by_cases hj : j₁ = j₂
          · subst hj
            have hpeq := segPt_inj_of_ne (G.m_ne_ends j₁).1.symm (huv.trans hk2eq)
            have ha' := extPts_stub_eq G hp j₁ i₁.val (by omega)
            have hα_eq : α = ((i₁.val : ℝ) / (extD G p j₁ + 1 : ℝ)) * extEps G j₁ := by
              have h1 : extPts G hp j₁ i₁.castSucc = segPt (ends j₁).1 (G.m j₁)
                  (((i₁.val : ℝ) / (extD G p j₁ + 1 : ℝ)) * extEps G j₁) := by
                change extPts G hp j₁ ⟨i₁.val, _⟩ = _; rw [ha']
                by_cases h0 : i₁.val = 0
                · simp [h0, segPt_zero]
                · have hne : i₁.val ≠ extD G p j₁ + 1 := by omega
                  simp [h0, hne]
              exact segPt_inj_of_ne (G.m_ne_ends j₁).1.symm (ha.symm.trans h1)
            have hgt_a : α < ((k₂.val : ℝ) / (extD G p j₁ + 1 : ℝ)) * extEps G j₁ := by
              rw [← hpeq]; nlinarith [hu.1]
            have hk2_gt : i₁.val < k₂.val := by
              rw [hα_eq] at hgt_a
              have hdiv := lt_of_mul_lt_mul_right hgt_a (extEps_pos G j₁).le
              have hcast : (i₁.val : ℝ) < (k₂.val : ℝ) :=
                (div_lt_div_iff_of_pos_right (by positivity)).mp hdiv
              exact_mod_cast hcast
            have hlt_d : i₁.val < extD G p j₁ := by omega
            have hb' := extPts_stub_eq G hp j₁ (i₁.val + 1) (by omega)
            have hne0 : i₁.val + 1 ≠ 0 := Nat.succ_ne_zero _
            have hned : i₁.val + 1 ≠ extD G p j₁ + 1 := by omega
            simp only [hne0, hned, ↓reduceIte] at hb'
            have hβ_eq : β = (((i₁.val + 1 : ℕ) : ℝ) / (extD G p j₁ + 1 : ℝ)) * extEps G j₁ :=
              segPt_inj_of_ne (G.m_ne_ends j₁).1.symm (hb.symm.trans hb')
            have hlt_b : ((k₂.val : ℝ) / (extD G p j₁ + 1 : ℝ)) * extEps G j₁ < β := by
              rw [← hpeq]; nlinarith [hu.2]
            rw [hβ_eq] at hlt_b
            have hdiv := lt_of_mul_lt_mul_right hlt_b (extEps_pos G j₁).le
            have hcast : (k₂.val : ℝ) < ((i₁.val + 1 : ℕ) : ℝ) :=
              (div_lt_div_iff_of_pos_right (by positivity)).mp hdiv
            have : k₂.val < i₁.val + 1 := by exact_mod_cast hcast
            omega
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
            · exact G.stub_avoid j₂ ((ends j₁).1, G.m j₁)
                ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, hlt, rfl⟩))) _
                ⟨hτ2'.1, hτ2'.2.le⟩ ((onClosedSeg_iff _ _ _).mpr
                  ⟨τ₁, ⟨hτ1.1.le, hτ1.2.le⟩, huv.trans hk2eq⟩)
            · exact G.stub_avoid j₁ ((ends j₂).1, G.m j₂)
                ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, hgt, rfl⟩))) _
                ⟨hτ1.1, hτ1.2.le⟩ ((onClosedSeg_iff _ _ _).mpr
                  ⟨_, ⟨hτ2'.1.le, hτ2'.2.le⟩, (huv.trans hk2eq).symm⟩)
        · rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
          · exact G.stub_avoid j₂ (G.m j₁, (ends j₁).2)
              ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₁, hlt, rfl⟩))) _
              ⟨hτ2'.1, hτ2'.2.le⟩ ((onClosedSeg_iff _ _ _).mpr
                ⟨α + u * (β - α), subseg_param_mem_Icc hα0 hαβ hβ1 ⟨hu.1.le, hu.2.le⟩,
                  by rw [← segPt_subseg, ← ha, ← hb]; exact huv.trans hk2eq⟩)
          · have hj : j₁ = j₂ := Fin.ext heq; subst hj
            rw [ha, hb, segPt_subseg] at huv
            have hτ1 : α + u * (β - α) ∈ Set.Ioo (0 : ℝ) 1 := subseg_param_mem_Ioo hα0 hαβ hβ1 hu
            have hsub : segPt (G.m j₁) (ends j₁).2 (α + u * (β - α)) - (ends j₁).1 =
                (1 - (α + u * (β - α))) • (G.m j₁ - (ends j₁).1) +
                (α + u * (β - α)) • ((ends j₁).2 - (ends j₁).1) := by
              rw [segPt_eq]; simp only [Complex.real_smul]; push_cast; ring
            have h1 : cross2 ((ends j₁).2 - (ends j₁).1) (G.m j₁ - (ends j₁).1) = 0 := by
              have hc := congrArg (fun z => cross2 (z - (ends j₁).1) (G.m j₁ - (ends j₁).1))
                (huv.trans hk2eq)
              rw [hsub, segPt_eq, add_sub_cancel_left, cross2_add_left, cross2_smul_left,
                cross2_smul_left, cross2_smul_left, cross2_self, mul_zero, zero_add,
                mul_zero] at hc
              exact (mul_eq_zero.mp hc).resolve_left hτ1.1.ne'
            exact G.noncol j₁ h1
          · exact extChordPiece_disj_prev G j₁ hα0 hαβ hβ1 havoid
              ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, hgt, rfl⟩)))
              hu hτ2' (by rw [← ha, ← hb]; exact huv.trans hk2eq)
        · have hsp := extPts_jog_spec G j₁ q₁
          have hle : ‖extPts G hp j₂ k₂ - extCrossPt G j₁ (G.sortedSegs j₁)[q₁]‖ ≤ G.r := by
            rw [← huv, ha, hb]; exact norm_segPt_sub_le hsp.1.le hsp.2.1.le ⟨hu.1.le, hu.2.le⟩
          exact extJog_not_near_allPts G j₁ (G.sortedSegs j₁)[q₁] (List.getElem_mem _) (ends j₂).1
            (hallPts_s j₂) (extPts G hp j₂ k₂) hle (hk2eq ▸ extStub_near G j₂ hτ2)
        · have hsp := extPts_jog_spec G j₁ q₁
          have hle : ‖extPts G hp j₂ k₂ - extCrossPt G j₁ (G.sortedSegs j₁)[q₁]‖ ≤ G.r := by
            rw [← huv, ha, hb]; exact norm_segPt_sub_le hsp.2.1.le hsp.2.2.1.le ⟨hu.1.le, hu.2.le⟩
          exact extJog_not_near_allPts G j₁ (G.sortedSegs j₁)[q₁] (List.getElem_mem _) (ends j₂).1
            (hallPts_s j₂) (extPts G hp j₂ k₂) hle (hk2eq ▸ extStub_near G j₂ hτ2)
      · exact extPts_seg_not_allPts G hp j₁ i₁ (G.m j₂) (hallPts_m j₂) (hk2eq ▸ hon)
      · set e₂ := (G.sortedSegs j₂)[q₂]
        have hnot_e2 : ¬ OnClosedSeg e₂.1 e₂.2 (extPts G hp j₂ k₂) :=
          extJog_vert_not_on_crossed G j₂ q₂ o₂ ha2 hb2 hc2
        rcases extPts_seg_class G hp j₁ i₁ with ⟨_, α, β, hα0, hαβ, hβ1, ha, hb⟩ |
            ⟨α, β, hα0, hαβ, hβ1, ha, hb, _, hgt_r⟩ | ⟨q₁, ha, hb⟩ | ⟨q₁, ha, hb⟩
        · have hon_stub : OnClosedSeg (ends j₁).1 (G.m j₁) (extPts G hp j₂ k₂) :=
            (onClosedSeg_iff _ _ _).mpr ⟨α + u * (β - α),
              subseg_param_mem_Icc hα0 hαβ hβ1 ⟨hu.1.le, hu.2.le⟩,
              by rw [← segPt_subseg, ← ha, ← hb]; exact huv⟩
          by_cases hsame : ((ends j₁).1, G.m j₁) = e₂
          · exact hnot_e2 (hsame ▸ hon_stub)
          · have hne_ch : ((ends j₁).1, G.m j₁) ≠ (G.m j₂, (ends j₂).2) := fun h =>
              G.m_notV j₂ ((show G.m j₂ = (ends j₁).1 from (congrArg Prod.fst h).symm) ▸
                (hends_mem j₁).1)
            exact G.ball_avoid_seg j₂ e₂ (List.getElem_mem _) ((ends j₁).1, G.m j₁)
              ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, j₁.isLt, rfl⟩)))
              hne_ch hsame (extPts G hp j₂ k₂) (by rw [← extCrossPt_eq]; linarith [G.r_pos])
              hon_stub
        · have hon_ch : OnClosedSeg (G.m j₁) (ends j₁).2 (extPts G hp j₂ k₂) :=
            (onClosedSeg_iff _ _ _).mpr ⟨α + u * (β - α),
              subseg_param_mem_Icc hα0 hαβ hβ1 ⟨hu.1.le, hu.2.le⟩,
              by rw [← segPt_subseg, ← ha, ← hb]; exact huv⟩
          by_cases hj : j₁ = j₂
          · subst hj; linarith [hgt_r (extPts G hp j₁ k₂) hon q₂]
          · by_cases hsame : (G.m j₁, (ends j₁).2) = e₂
            · exact hnot_e2 (hsame ▸ hon_ch)
            · have hne_ch : (G.m j₁, (ends j₁).2) ≠ (G.m j₂, (ends j₂).2) := fun h =>
                G.m_inj j₁ j₂ hj (congrArg Prod.fst h)
              exact G.ball_avoid_seg j₂ e₂ (List.getElem_mem _) (G.m j₁, (ends j₁).2)
                ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₁, j₁.isLt, rfl⟩)))
                hne_ch hsame (extPts G hp j₂ k₂) (by rw [← extCrossPt_eq]; linarith [G.r_pos])
                hon_ch
        · have hsp1 := extPts_jog_spec G j₁ q₁
          have hle1 : ‖extPts G hp j₂ k₂ - extCrossPt G j₁ (G.sortedSegs j₁)[q₁]‖ ≤ G.r := by
            rw [← huv, ha, hb]; exact norm_segPt_sub_le hsp1.1.le hsp1.2.1.le ⟨hu.1.le, hu.2.le⟩
          have hj : j₁ = j₂ := by
            by_contra hne
            exact G.ball_disj j₁ j₂ (G.sortedSegs j₁)[q₁] e₂ (List.getElem_mem _)
              (List.getElem_mem _) (Or.inl hne) (extPts G hp j₂ k₂)
              (by rw [← extCrossPt_eq]; exact hle1) (by rw [← extCrossPt_eq]; exact hn2.le)
          subst hj
          have hq : q₁ = q₂ := by
            by_contra hne
            have he_ne : (G.sortedSegs j₁)[q₁] ≠ (G.sortedSegs j₁)[q₂] := fun h =>
              hne ((List.nodup_iff_injective_getElem.mp (G.nodup_sortedSegs j₁)) h)
            exact G.ball_disj j₁ j₁ (G.sortedSegs j₁)[q₁] e₂ (List.getElem_mem _)
              (List.getElem_mem _) (Or.inr he_ne) (extPts G hp j₁ k₂)
              (by rw [← extCrossPt_eq]; exact hle1) (by rw [← extCrossPt_eq]; exact hn2.le)
          subst hq
          have hv12 := extPts_seg_ne G hends_mem hp j₁ i₁
          fin_cases o₂
          · linarith [segPt_inj_of_ne hv12
              ((huv.trans (ha2 rfl)).trans (ha.symm.trans (segPt_zero _ _).symm)), hu.1]
          · linarith [segPt_inj_of_ne hv12
              ((huv.trans (hb2 rfl)).trans (hb.symm.trans (segPt_one _ _).symm)), hu.2]
          · have hsub : extPts G hp j₁ k₂ - extPts G hp j₁ i₁.succ =
                (u - 1) • (extPts G hp j₁ i₁.succ - extPts G hp j₁ i₁.castSucc) := by
              rw [← huv, segPt_eq]; simp only [Complex.real_smul]; push_cast; ring
            have hc : cross2 (extPts G hp j₁ i₁.succ - extPts G hp j₁ i₁.castSucc)
                (extPts G hp j₁ k₂ - extPts G hp j₁ i₁.succ) = 0 := by
              rw [hsub, cross2_smul_right, cross2_self, mul_zero]
            rw [ha, hb, hc2 rfl] at hc; exact hsp1.2.2.2.2.2.2.2.2.2.1 hc
        · have hsp1 := extPts_jog_spec G j₁ q₁
          have hle1 : ‖extPts G hp j₂ k₂ - extCrossPt G j₁ (G.sortedSegs j₁)[q₁]‖ ≤ G.r := by
            rw [← huv, ha, hb]; exact norm_segPt_sub_le hsp1.2.1.le hsp1.2.2.1.le ⟨hu.1.le, hu.2.le⟩
          have hj : j₁ = j₂ := by
            by_contra hne
            exact G.ball_disj j₁ j₂ (G.sortedSegs j₁)[q₁] e₂ (List.getElem_mem _)
              (List.getElem_mem _) (Or.inl hne) (extPts G hp j₂ k₂)
              (by rw [← extCrossPt_eq]; exact hle1) (by rw [← extCrossPt_eq]; exact hn2.le)
          subst hj
          have hq : q₁ = q₂ := by
            by_contra hne
            have he_ne : (G.sortedSegs j₁)[q₁] ≠ (G.sortedSegs j₁)[q₂] := fun h =>
              hne ((List.nodup_iff_injective_getElem.mp (G.nodup_sortedSegs j₁)) h)
            exact G.ball_disj j₁ j₁ (G.sortedSegs j₁)[q₁] e₂ (List.getElem_mem _)
              (List.getElem_mem _) (Or.inr he_ne) (extPts G hp j₁ k₂)
              (by rw [← extCrossPt_eq]; exact hle1) (by rw [← extCrossPt_eq]; exact hn2.le)
          subst hq
          have hv23 := extPts_seg_ne G hends_mem hp j₁ i₁
          fin_cases o₂
          · have hsub : extPts G hp j₁ i₁.castSucc - extPts G hp j₁ k₂ =
                (-u) • (extPts G hp j₁ i₁.succ - extPts G hp j₁ i₁.castSucc) := by
              rw [← huv, segPt_eq]; simp only [Complex.real_smul]; push_cast; ring
            have hc : cross2 (extPts G hp j₁ i₁.castSucc - extPts G hp j₁ k₂)
                (extPts G hp j₁ i₁.succ - extPts G hp j₁ i₁.castSucc) = 0 := by
              rw [hsub, cross2_smul_left, cross2_self, mul_zero]
            rw [ha, hb, ha2 rfl] at hc; exact hsp1.2.2.2.2.2.2.2.2.2.1 hc
          · linarith [segPt_inj_of_ne hv23
              ((huv.trans (hb2 rfl)).trans (ha.symm.trans (segPt_zero _ _).symm)), hu.1]
          · linarith [segPt_inj_of_ne hv23
              ((huv.trans (hc2 rfl)).trans (hb.symm.trans (segPt_one _ _).symm)), hu.2]

/-- Two distinct stub subsegments of the same path `j` have disjoint open interiors. -/
private theorem extStub_same_disj (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (a b : Fin (p j))
    (hab : a.val ≠ b.val) (ha_le : a.val ≤ extD G p j) (hb_le : b.val ≤ extD G p j)
    {u w : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    segPt (extPts G hp j a.castSucc) (extPts G hp j a.succ) u ≠
      segPt (extPts G hp j b.castSucc) (extPts G hp j b.succ) w := by
  intro h
  have hparam : ∀ (c : Fin (p j)), c.val ≤ extD G p j →
      extPts G hp j c.castSucc = segPt (ends j).1 (G.m j)
        (((c.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) ∧
      extPts G hp j c.succ = segPt (ends j).1 (G.m j)
        (if c.val = extD G p j then 1
          else (((c.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) := by
    intro c hc
    have h1 := extPts_stub_eq G hp j c.val (by omega)
    have h2 := extPts_stub_eq G hp j (c.val + 1) (by omega)
    constructor
    · change extPts G hp j ⟨c.val, _⟩ = _; rw [h1]
      by_cases hc0 : c.val = 0
      · simp [hc0, segPt_zero]
      · have : c.val ≠ extD G p j + 1 := by omega
        simp [hc0, this]
    · change extPts G hp j ⟨c.val + 1, _⟩ = _; rw [h2]
      have hne0 : c.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hne0, ↓reduceIte]
      by_cases hcd : c.val = extD G p j
      · simp [hcd, segPt_one]
      · simp [hcd]
  obtain ⟨ha1, ha2⟩ := hparam a ha_le
  obtain ⟨hb1, hb2⟩ := hparam b hb_le
  rw [ha1, ha2, hb1, hb2, segPt_subseg, segPt_subseg] at h
  have hpeq := segPt_inj_of_ne (G.m_ne_ends j).1.symm h
  have hlt_cases : ∀ (x y : Fin (p j)) (ux uy : ℝ), x.val < y.val → y.val ≤ extD G p j →
      ux ∈ Set.Ioo (0 : ℝ) 1 → uy ∈ Set.Ioo (0 : ℝ) 1 →
      ((x.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j + ux *
        ((if x.val = extD G p j then 1
            else (((x.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) -
          ((x.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) <
      ((y.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j + uy *
        ((if y.val = extD G p j then 1
            else (((y.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) -
          ((y.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) := by
    intro x y ux uy hxy hy hux huy
    have hxd : x.val ≠ extD G p j := by omega
    simp only [hxd, ↓reduceIte]
    have h1 : ((x.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j <
        (((x.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j :=
      mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self x.val) (by positivity))
        (extEps_pos G j)
    have h2 : (((x.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j ≤
        ((y.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by positivity)) (extEps_pos G j).le
    have h3 : ((y.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j <
        (if y.val = extD G p j then 1
          else (((y.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) := by
      split_ifs with hyd
      · have hf : (y.val : ℝ) / (extD G p j + 1 : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast (show y.val < extD G p j + 1 by omega)
        have := extEps_lt_half G j; nlinarith [extEps_pos G j]
      · exact mul_lt_mul_of_pos_right
          (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self y.val) (by positivity))
          (extEps_pos G j)
    nlinarith [hux.1, hux.2, huy.1, huy.2]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · linarith [hlt_cases a b u w hlt hb_le hu hw]
  · linarith [hlt_cases b a w u hgt ha_le hw hu]

/-- Two distinct `chordPiece` segments on the same chord `j` have disjoint open interiors. -/
private theorem extChord_same_disj (G : GenericPathSetup V₀ S₀ ends)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    {p : Fin t → ℕ} (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j)
    (j : Fin t) (a b : Fin (p j)) (hab : a.val ≠ b.val)
    {α₁ β₁ α₂ β₂ : ℝ} (hα10 : 0 ≤ α₁) (hαβ1 : α₁ < β₁) (_hβ11 : β₁ ≤ 1)
    (_hα20 : 0 ≤ α₂) (hαβ2 : α₂ < β₂) (_hβ21 : β₂ ≤ 1)
    (ha1 : extPts G hp j a.castSucc = segPt (G.m j) (ends j).2 α₁)
    (hb1 : extPts G hp j a.succ = segPt (G.m j) (ends j).2 β₁)
    (ha2 : extPts G hp j b.castSucc = segPt (G.m j) (ends j).2 α₂)
    (hb2 : extPts G hp j b.succ = segPt (G.m j) (ends j).2 β₂)
    {u w : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    segPt (extPts G hp j a.castSucc) (extPts G hp j a.succ) u ≠
      segPt (extPts G hp j b.castSucc) (extPts G hp j b.succ) w := by
  intro h
  rw [ha1, hb1, ha2, hb2, segPt_subseg, segPt_subseg] at h
  have hpeq := segPt_inj_of_ne (G.m_ne_ends j).2 h
  by_cases h1 : α₂ < α₁ ∧ α₁ < β₂
  · exact extPts_no_vert_on_open G hends_mem hp j j b a.castSucc ((onOpenSeg_iff _ _ _).mpr
      ⟨(α₁ - α₂) / (β₂ - α₂), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩, by
        rw [ha2, hb2, segPt_subseg, div_mul_cancel₀ _ (by linarith : β₂ - α₂ ≠ 0), ha1]
        congr 1; ring⟩)
  · by_cases h2 : α₁ < α₂ ∧ α₂ < β₁
    · exact extPts_no_vert_on_open G hends_mem hp j j a b.castSucc ((onOpenSeg_iff _ _ _).mpr
        ⟨(α₂ - α₁) / (β₁ - α₁), ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩, by
          rw [ha1, hb1, segPt_subseg, div_mul_cancel₀ _ (by linarith : β₁ - α₁ ≠ 0), ha2]
          congr 1; ring⟩)
    · have hαeq : α₁ = α₂ := by
        have h1' : α₁ < α₁ + u * (β₁ - α₁) := by nlinarith [hu.1]
        have h2' : α₁ + u * (β₁ - α₁) < β₁ := by nlinarith [hu.2]
        have h3' : α₂ < α₂ + w * (β₂ - α₂) := by nlinarith [hw.1]
        have h4' : α₂ + w * (β₂ - α₂) < β₂ := by nlinarith [hw.2]
        by_contra hne_a
        rcases lt_or_gt_of_ne hne_a with hlt | hgt
        · exact h2 ⟨hlt, by linarith⟩
        · exact h1 ⟨hgt, by linarith⟩
      have hne0_of_chord : ∀ (c : Fin (p j)),
          extPts G hp j c.castSucc = segPt (G.m j) (ends j).2 α₁ → 0 < c.val := by
        intro c hc
        by_contra h0; push Not at h0
        have hc0 : c.val = 0 := Nat.eq_zero_of_le_zero h0
        have hpt0 : extPts G hp j c.castSucc = (ends j).1 :=
          (congrArg (extPts G hp j) (Fin.ext hc0)).trans (extPts_zero G hp j)
        rw [hc] at hpt0
        rcases eq_or_lt_of_le hα10 with rfl | hpos
        · rw [segPt_zero] at hpt0; exact (G.m_ne_ends j).1 hpt0
        · have hsub : segPt (G.m j) (ends j).2 α₁ - (ends j).1 =
              (1 - α₁) • (G.m j - (ends j).1) + α₁ • ((ends j).2 - (ends j).1) := by
            rw [segPt_eq]; simp only [Complex.real_smul]; push_cast; ring
          have h0' :
              cross2 (segPt (G.m j) (ends j).2 α₁ - (ends j).1) (G.m j - (ends j).1) = 0 := by
            rw [hpt0, sub_self, cross2_eq]; simp
          rw [hsub, cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self, mul_zero,
            zero_add] at h0'
          exact G.noncol j ((mul_eq_zero.mp h0').resolve_left hpos.ne')
      have ha_pos := hne0_of_chord a ha1
      have hb_pos := hne0_of_chord b (ha2.trans (by rw [hαeq]))
      exact hab (extPts_inj G hends_mem hp j j a.castSucc b.castSucc ha_pos a.isLt hb_pos b.isLt
        (by rw [ha1, ha2, hαeq])).2

/-- A stub subsegment and chord subsegment of the same path `j` have disjoint open interiors. -/
private theorem extStub_chord_same_disj (G : GenericPathSetup V₀ S₀ ends) (j : Fin t)
    {α₁ β₁ α₂ β₂ : ℝ} (_hα10 : 0 ≤ α₁) (_hαβ1 : α₁ < β₁) (_hβ11 : β₁ ≤ 1)
    (hα20 : 0 ≤ α₂) (hαβ2 : α₂ < β₂) (hβ21 : β₂ ≤ 1)
    {u w : ℝ} (_hu : u ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    segPt (segPt (ends j).1 (G.m j) α₁) (segPt (ends j).1 (G.m j) β₁) u ≠
      segPt (segPt (G.m j) (ends j).2 α₂) (segPt (G.m j) (ends j).2 β₂) w := by
  intro h
  rw [segPt_subseg, segPt_subseg] at h
  have hτ2 := subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw
  have hsub : segPt (G.m j) (ends j).2 (α₂ + w * (β₂ - α₂)) - (ends j).1 =
      (1 - (α₂ + w * (β₂ - α₂))) • (G.m j - (ends j).1) +
      (α₂ + w * (β₂ - α₂)) • ((ends j).2 - (ends j).1) := by
    rw [segPt_eq]; simp only [Complex.real_smul]; push_cast; ring
  have hc := congrArg (fun z => cross2 (z - (ends j).1) (G.m j - (ends j).1)) h
  rw [hsub, segPt_eq, add_sub_cancel_left, cross2_smul_left, cross2_self, mul_zero,
    cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self, mul_zero, zero_add] at hc
  exact G.noncol j ((mul_eq_zero.mp hc.symm).resolve_left hτ2.1.ne')

/-- Lift orthogonality to subsegment direction `(β - α) • (b - a)`. -/
private theorem orthogonal_subseg {v a b : ℂ} {α β : ℝ} (h : Orthogonal v (b - a)) :
    Orthogonal v (segPt a b β - segPt a b α) := by
  rw [segPt_sub_segPt_eq, orthogonal_iff, dot2_smul_right, (orthogonal_iff _ _).mp h, mul_zero]

/-- Two distinct jog legs (each either `jogPar` or `jogCross`) never meet in their open
interiors. -/
private theorem extJog_vs_jog_disj (G : GenericPathSetup V₀ S₀ ends)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    {p : Fin t → ℕ} (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j)
    (j₁ j₂ : Fin t) (i₁ : Fin (p j₁)) (i₂ : Fin (p j₂))
    (hne : j₁ ≠ j₂ ∨ i₁.val ≠ i₂.val)
    (q₁ : Fin (G.sortedSegs j₁).length) (q₂ : Fin (G.sortedSegs j₂).length)
    (h1 : (extPts G hp j₁ i₁.castSucc =
            extCrossPt G j₁ (G.sortedSegs j₁)[q₁] - G.r • unitVec ((ends j₁).2 - G.m j₁) ∧
           extPts G hp j₁ i₁.succ =
            reflJogPt (extCrossPt G j₁ (G.sortedSegs j₁)[q₁]) (unitVec ((ends j₁).2 - G.m j₁))
              (unitVec (((G.sortedSegs j₁)[q₁]).2 - ((G.sortedSegs j₁)[q₁]).1)) G.r) ∨
          (extPts G hp j₁ i₁.castSucc =
            reflJogPt (extCrossPt G j₁ (G.sortedSegs j₁)[q₁]) (unitVec ((ends j₁).2 - G.m j₁))
              (unitVec (((G.sortedSegs j₁)[q₁]).2 - ((G.sortedSegs j₁)[q₁]).1)) G.r ∧
           extPts G hp j₁ i₁.succ =
            extCrossPt G j₁ (G.sortedSegs j₁)[q₁] + G.r • unitVec ((ends j₁).2 - G.m j₁)))
    (h2 : (extPts G hp j₂ i₂.castSucc =
            extCrossPt G j₂ (G.sortedSegs j₂)[q₂] - G.r • unitVec ((ends j₂).2 - G.m j₂) ∧
           extPts G hp j₂ i₂.succ =
            reflJogPt (extCrossPt G j₂ (G.sortedSegs j₂)[q₂]) (unitVec ((ends j₂).2 - G.m j₂))
              (unitVec (((G.sortedSegs j₂)[q₂]).2 - ((G.sortedSegs j₂)[q₂]).1)) G.r) ∨
          (extPts G hp j₂ i₂.castSucc =
            reflJogPt (extCrossPt G j₂ (G.sortedSegs j₂)[q₂]) (unitVec ((ends j₂).2 - G.m j₂))
              (unitVec (((G.sortedSegs j₂)[q₂]).2 - ((G.sortedSegs j₂)[q₂]).1)) G.r ∧
           extPts G hp j₂ i₂.succ =
            extCrossPt G j₂ (G.sortedSegs j₂)[q₂] + G.r • unitVec ((ends j₂).2 - G.m j₂)))
    {u w : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    segPt (extPts G hp j₁ i₁.castSucc) (extPts G hp j₁ i₁.succ) u ≠
      segPt (extPts G hp j₂ i₂.castSucc) (extPts G hp j₂ i₂.succ) w := by
  intro heq
  have hsp1 := extPts_jog_spec G j₁ q₁
  have hsp2 := extPts_jog_spec G j₂ q₂
  have hle1 : ‖segPt (extPts G hp j₁ i₁.castSucc) (extPts G hp j₁ i₁.succ) u -
      extCrossPt G j₁ (G.sortedSegs j₁)[q₁]‖ ≤ G.r := by
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · exact norm_segPt_sub_le hsp1.1.le hsp1.2.1.le ⟨hu.1.le, hu.2.le⟩
    · exact norm_segPt_sub_le hsp1.2.1.le hsp1.2.2.1.le ⟨hu.1.le, hu.2.le⟩
  have hle2 : ‖segPt (extPts G hp j₁ i₁.castSucc) (extPts G hp j₁ i₁.succ) u -
      extCrossPt G j₂ (G.sortedSegs j₂)[q₂]‖ ≤ G.r := by
    rw [heq]
    rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · exact norm_segPt_sub_le hsp2.1.le hsp2.2.1.le ⟨hw.1.le, hw.2.le⟩
    · exact norm_segPt_sub_le hsp2.2.1.le hsp2.2.2.1.le ⟨hw.1.le, hw.2.le⟩
  have hj : j₁ = j₂ := by
    by_contra h
    exact G.ball_disj j₁ j₂ (G.sortedSegs j₁)[q₁] (G.sortedSegs j₂)[q₂]
      (List.getElem_mem _) (List.getElem_mem _) (Or.inl h) _
      (by rwa [← extCrossPt_eq]) (by rwa [← extCrossPt_eq])
  subst hj
  have hq : q₁ = q₂ := by
    by_contra h
    have he_ne : (G.sortedSegs j₁)[q₁] ≠ (G.sortedSegs j₁)[q₂] := fun h' =>
      h ((List.nodup_iff_injective_getElem.mp (G.nodup_sortedSegs j₁)) h')
    exact G.ball_disj j₁ j₁ (G.sortedSegs j₁)[q₁] (G.sortedSegs j₁)[q₂]
      (List.getElem_mem _) (List.getElem_mem _) (Or.inr he_ne) _
      (by rwa [← extCrossPt_eq]) (by rwa [← extCrossPt_eq])
  subst hq
  have hne_i : i₁.val ≠ i₂.val := hne.resolve_left (not_not.mpr rfl)
  have hpos_of_norm : ∀ (c : Fin (p j₁)),
      ‖extPts G hp j₁ c.castSucc - extCrossPt G j₁ (G.sortedSegs j₁)[q₁]‖ = G.r → 0 < c.val := by
    intro c hc
    by_contra h0; push Not at h0
    have hpt0 : extPts G hp j₁ c.castSucc = (ends j₁).1 :=
      (congrArg (extPts G hp j₁) (Fin.ext (Nat.eq_zero_of_le_zero h0))).trans (extPts_zero G hp j₁)
    exact extBall_avoid_pt G j₁ (G.sortedSegs j₁)[q₁] (List.getElem_mem _) (ends j₁).1
      ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j₁).1))
      (extPts G hp j₁ c.castSucc) (by linarith [G.r_pos]) hpt0
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · exact hne_i (extPts_inj G hends_mem hp j₁ j₁ i₁.castSucc i₂.castSucc
      (hpos_of_norm i₁ (by rw [ha1]; exact hsp1.1)) i₁.isLt
      (hpos_of_norm i₂ (by rw [ha2]; exact hsp1.1)) i₂.isLt (ha1.trans ha2.symm)).2
  · rw [ha1, hb1, ha2, hb2] at heq
    set v₁ := extCrossPt G j₁ (G.sortedSegs j₁)[q₁] - G.r • unitVec ((ends j₁).2 - G.m j₁)
    set v₂ := reflJogPt (extCrossPt G j₁ (G.sortedSegs j₁)[q₁]) (unitVec ((ends j₁).2 - G.m j₁))
      (unitVec (((G.sortedSegs j₁)[q₁]).2 - ((G.sortedSegs j₁)[q₁]).1)) G.r
    set v₃ := extCrossPt G j₁ (G.sortedSegs j₁)[q₁] + G.r • unitVec ((ends j₁).2 - G.m j₁)
    have hsub : (u - 1) • (v₂ - v₁) = w • (v₃ - v₂) := by
      have h' : segPt v₁ v₂ u - v₂ = segPt v₂ v₃ w - v₂ := by rw [heq]
      rw [segPt_eq, segPt_eq] at h'
      simp only [Complex.real_smul] at h' ⊢; push_cast; linear_combination h'
    have hc := congrArg (fun z => cross2 z (v₃ - v₂)) hsub
    rw [cross2_smul_left, cross2_smul_left, cross2_self, mul_zero] at hc
    exact hsp1.2.2.2.2.2.2.2.2.2.1 ((mul_eq_zero.mp hc).resolve_left (by linarith [hu.2]))
  · rw [ha1, hb1, ha2, hb2] at heq
    set v₁ := extCrossPt G j₁ (G.sortedSegs j₁)[q₁] - G.r • unitVec ((ends j₁).2 - G.m j₁)
    set v₂ := reflJogPt (extCrossPt G j₁ (G.sortedSegs j₁)[q₁]) (unitVec ((ends j₁).2 - G.m j₁))
      (unitVec (((G.sortedSegs j₁)[q₁]).2 - ((G.sortedSegs j₁)[q₁]).1)) G.r
    set v₃ := extCrossPt G j₁ (G.sortedSegs j₁)[q₁] + G.r • unitVec ((ends j₁).2 - G.m j₁)
    have hsub : (w - 1) • (v₂ - v₁) = u • (v₃ - v₂) := by
      have h' : segPt v₁ v₂ w - v₂ = segPt v₂ v₃ u - v₂ := by rw [heq]
      rw [segPt_eq, segPt_eq] at h'
      simp only [Complex.real_smul] at h' ⊢; push_cast; linear_combination h'
    have hc := congrArg (fun z => cross2 z (v₃ - v₂)) hsub
    rw [cross2_smul_left, cross2_smul_left, cross2_self, mul_zero] at hc
    exact hsp1.2.2.2.2.2.2.2.2.2.1 ((mul_eq_zero.mp hc).resolve_left (by linarith [hw.2]))
  · exact hne_i (extPts_inj G hends_mem hp j₁ j₁ i₁.castSucc i₂.castSucc
      (hpos_of_norm i₁ (by rw [ha1]; exact hsp1.2.1)) i₁.isLt
      (hpos_of_norm i₂ (by rw [ha2]; exact hsp1.2.1)) i₂.isLt (ha1.trans ha2.symm)).2

end Helpers

/-! ### Main Repaired Lemma 2 Theorem -/

/-- Main repaired Lemma 2 (simultaneous multi-path RAC polyline extension):
Given a finite vertex set `V₀`, a finite set of non-degenerate closed segments `S₀` whose
open-interior intersections are pairwise non-parallel, `t` endpoint pairs `ends : Fin t → ℂ × ℂ`
in `V₀` with `(ends j).1 ≠ (ends j).2`, and target segment counts `p : Fin t → ℕ` with
`3 * (S₀.card + 2 * t) + 2 ≤ p j`, there exist `t` polylines `pts j : Fin (p j + 1) → ℂ`
connecting `(ends j).1` to `(ends j).2` in `p j` straight segments such that all interior
vertices are pairwise distinct and disjoint from `V₀` and `S₀`, every segment is non-degenerate
and avoids `V₀` in its open interior, and every open-interior intersection between segments
(old-new or new-new) is a strict right-angle crossing with no endpoint lying in any open
segment. -/
theorem exists_multi_rac_polyline_extension
    (V₀ : Finset ℂ) (S₀ : Finset (ℂ × ℂ))
    (hS₀_ne : ∀ e ∈ S₀, e.1 ≠ e.2)
    (hS₀_nonpar : ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, e₁ ≠ e₂ →
      ∀ z : ℂ, OnOpenSeg e₁.1 e₁.2 z → OnOpenSeg e₂.1 e₂.2 z →
        cross2 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0)
    {t : ℕ} (ends : Fin t → ℂ × ℂ)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    (hends_ne : ∀ j, (ends j).1 ≠ (ends j).2)
    (p : Fin t → ℕ) (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) :
    ∃ pts : (j : Fin t) → Fin (p j + 1) → ℂ,
      (∀ j, pts j 0 = (ends j).1 ∧ pts j (Fin.last (p j)) = (ends j).2) ∧
      (∀ j (k : Fin (p j + 1)), 0 < k.val → k.val < p j → pts j k ∉ V₀) ∧
      (∀ j₁ j₂ (k₁ : Fin (p j₁ + 1)) (k₂ : Fin (p j₂ + 1)),
        0 < k₁.val → k₁.val < p j₁ → 0 < k₂.val → k₂.val < p j₂ →
        pts j₁ k₁ = pts j₂ k₂ → j₁ = j₂ ∧ k₁.val = k₂.val) ∧
      (∀ j (i : Fin (p j)), pts j i.castSucc ≠ pts j i.succ) ∧
      (∀ j (k : Fin (p j + 1)), 0 < k.val → k.val < p j →
        ∀ e ∈ S₀, ¬ OnClosedSeg e.1 e.2 (pts j k)) ∧
      (∀ j (i : Fin (p j)), ∀ v ∈ V₀, ¬ OnOpenSeg (pts j i.castSucc) (pts j i.succ) v) ∧
      (∀ j (i : Fin (p j)), ∀ e ∈ S₀,
        ¬ OnOpenSeg (pts j i.castSucc) (pts j i.succ) e.1 ∧
        ¬ OnOpenSeg (pts j i.castSucc) (pts j i.succ) e.2 ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
          segPt (pts j i.castSucc) (pts j i.succ) u = segPt e.1 e.2 w →
          SegRightAngleCrosses (pts j i.castSucc) (pts j i.succ) e.1 e.2)) ∧
      (∀ j₁ j₂ (i₁ : Fin (p j₁)) (i₂ : Fin (p j₂)),
        (j₁ ≠ j₂ ∨ i₁.val ≠ i₂.val) →
        let a₁ := pts j₁ i₁.castSucc; let b₁ := pts j₁ i₁.succ
        let a₂ := pts j₂ i₂.castSucc; let b₂ := pts j₂ i₂.succ
        ¬ OnOpenSeg a₁ b₁ a₂ ∧ ¬ OnOpenSeg a₁ b₁ b₂ ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
          segPt a₁ b₁ u = segPt a₂ b₂ w → SegRightAngleCrosses a₁ b₁ a₂ b₂)) := by
  obtain ⟨G⟩ := exists_generic_path_setup V₀ S₀ hS₀_ne hS₀_nonpar ends hends_mem hends_ne
  refine ⟨extPts G hp, fun j => ⟨extPts_zero G hp j, extPts_last G hp j⟩,
    extPts_not_V₀ G hp, extPts_inj G hends_mem hp, extPts_seg_ne G hends_mem hp,
    fun j k hk0 hkp e heS => extPts_not_S₀ G hp j k hk0 hkp heS,
    fun j i v hv => extPts_seg_not_allPts G hp j i v ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl hv)),
    ?_, ?_⟩
  · intro j i e heS
    have he_prev : e ∈ prevSegs S₀ ends G.m j.val := (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl heS)
    have he_all : e ∈ prevSegs S₀ ends G.m t := (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl heS)
    refine ⟨extPts_seg_not_allPts G hp j i e.1
        ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨e, heS, rfl⟩))),
      extPts_seg_not_allPts G hp j i e.2
        ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨e, heS, rfl⟩)))),
      fun u hu w hw heq => ?_⟩
    rcases extPts_seg_class G hp j i with ⟨_, α, β, hα0, hαβ, hβ1, ha, hb⟩ |
        ⟨α, β, hα0, hαβ, hβ1, ha, hb, havoid, _⟩ | ⟨q, ha, hb⟩ | ⟨q, ha, hb⟩
    · exfalso; rw [ha, hb, segPt_subseg] at heq
      have hτ := subseg_param_mem_Ioo hα0 hαβ hβ1 hu
      exact G.stub_avoid j e he_prev _ ⟨hτ.1, hτ.2.le⟩
        ((onClosedSeg_iff _ _ _).mpr ⟨w, ⟨hw.1.le, hw.2.le⟩, heq.symm⟩)
    · exfalso
      exact extChordPiece_disj_prev G j hα0 hαβ hβ1 havoid he_prev hu hw
        (by rw [← ha, ← hb]; exact heq)
    · exfalso
      exact extJogPar_disj_all G j q he_all hu ⟨hw.1.le, hw.2.le⟩ (by rw [← ha, ← hb]; exact heq)
    · have horth := (extJogCross_inter_all G j q he_all hu ⟨hw.1.le, hw.2.le⟩
        (by rw [← ha, ← hb]; exact heq)).2
      exact (segRightAngleCrosses_iff _ _ _ _).mpr
        ⟨(segProperCrosses_iff _ _ _ _).mpr ⟨u, hu, w, hw, heq⟩, by rw [ha, hb]; exact horth⟩
  · intro j₁ j₂ i₁ i₂ hne
    refine ⟨extPts_no_vert_on_open G hends_mem hp j₁ j₂ i₁ i₂.castSucc,
      extPts_no_vert_on_open G hends_mem hp j₁ j₂ i₁ i₂.succ, fun u hu w hw heq => ?_⟩
    rcases extPts_seg_class G hp j₁ i₁ with ⟨hi1d, α₁, β₁, hα10, hαβ1, hβ11, ha1, hb1⟩ |
        ⟨α₁, β₁, hα10, hαβ1, hβ11, ha1, hb1, hav1, _⟩ | ⟨q₁, ha1, hb1⟩ | ⟨q₁, ha1, hb1⟩ <;>
      rcases extPts_seg_class G hp j₂ i₂ with ⟨hi2d, α₂, β₂, hα20, hαβ2, hβ21, ha2, hb2⟩ |
          ⟨α₂, β₂, hα20, hαβ2, hβ21, ha2, hb2, hav2, _⟩ | ⟨q₂, ha2, hb2⟩ | ⟨q₂, ha2, hb2⟩
    · exfalso
      rcases lt_trichotomy j₁.val j₂.val with hlt | hjeq | hgt
      · rw [ha1, hb1, ha2, hb2, segPt_subseg, segPt_subseg] at heq
        have hτ1 := subseg_param_mem_Ioo hα10 hαβ1 hβ11 hu
        have hτ2 := subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw
        exact G.stub_avoid j₂ ((ends j₁).1, G.m j₁)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, hlt, rfl⟩))) _
          ⟨hτ2.1, hτ2.2.le⟩ ((onClosedSeg_iff _ _ _).mpr ⟨_, ⟨hτ1.1.le, hτ1.2.le⟩, heq⟩)
      · have hj : j₁ = j₂ := Fin.ext hjeq; subst hj
        exact extStub_same_disj G hp j₁ i₁ i₂ (hne.resolve_left (not_not.mpr rfl)) hi1d hi2d
          hu hw heq
      · rw [ha1, hb1, ha2, hb2, segPt_subseg, segPt_subseg] at heq
        have hτ1 := subseg_param_mem_Ioo hα10 hαβ1 hβ11 hu
        have hτ2 := subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw
        exact G.stub_avoid j₁ ((ends j₂).1, G.m j₂)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, hgt, rfl⟩))) _
          ⟨hτ1.1, hτ1.2.le⟩ ((onClosedSeg_iff _ _ _).mpr ⟨_, ⟨hτ2.1.le, hτ2.2.le⟩, heq.symm⟩)
    · exfalso
      rcases lt_trichotomy j₁.val j₂.val with hlt | hjeq | hgt
      · rw [ha1, hb1, segPt_subseg] at heq
        exact extChordPiece_disj_prev G j₂ hα20 hαβ2 hβ21 hav2
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, hlt, rfl⟩)))
          hw (subseg_param_mem_Ioo hα10 hαβ1 hβ11 hu) (by rw [← ha2, ← hb2]; exact heq.symm)
      · have hj : j₁ = j₂ := Fin.ext hjeq; subst hj
        exact extStub_chord_same_disj G j₁ hα10 hαβ1 hβ11 hα20 hαβ2 hβ21 hu hw
          (by rw [← ha1, ← hb1, ← ha2, ← hb2]; exact heq)
      · rw [ha1, hb1, ha2, hb2, segPt_subseg, segPt_subseg] at heq
        have hτ1 := subseg_param_mem_Ioo hα10 hαβ1 hβ11 hu
        have hτ2 := subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw
        exact G.stub_avoid j₁ (G.m j₂, (ends j₂).2)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₂, hgt, rfl⟩))) _
          ⟨hτ1.1, hτ1.2.le⟩ ((onClosedSeg_iff _ _ _).mpr ⟨_, ⟨hτ2.1.le, hτ2.2.le⟩, heq.symm⟩)
    · exfalso; rw [ha1, hb1, segPt_subseg] at heq
      exact extJogPar_disj_all G j₂ q₂
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, j₁.isLt, rfl⟩)))
        hw (subseg_param_mem_Icc hα10 hαβ1 hβ11 ⟨hu.1.le, hu.2.le⟩)
        (by rw [← ha2, ← hb2]; exact heq.symm)
    · rw [ha1, hb1, segPt_subseg] at heq
      have horth := (extJogCross_inter_all G j₂ q₂
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, j₁.isLt, rfl⟩)))
        hw (subseg_param_mem_Icc hα10 hαβ1 hβ11 ⟨hu.1.le, hu.2.le⟩)
        (by rw [← ha2, ← hb2]; exact heq.symm)).2
      rw [← segPt_subseg, ← ha1, ← hb1] at heq
      refine (segRightAngleCrosses_iff _ _ _ _).mpr
        ⟨(segProperCrosses_iff _ _ _ _).mpr ⟨u, hu, w, hw, heq⟩, ?_⟩
      rw [ha1, hb1, ha2, hb2, orthogonal_iff, dot2_comm, ← orthogonal_iff]
      exact orthogonal_subseg horth
    · exfalso
      rcases lt_trichotomy j₁.val j₂.val with hlt | hjeq | hgt
      · rw [ha1, hb1, ha2, hb2, segPt_subseg, segPt_subseg] at heq
        have hτ1 := subseg_param_mem_Ioo hα10 hαβ1 hβ11 hu
        have hτ2 := subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw
        exact G.stub_avoid j₂ (G.m j₁, (ends j₁).2)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₁, hlt, rfl⟩))) _
          ⟨hτ2.1, hτ2.2.le⟩ ((onClosedSeg_iff _ _ _).mpr ⟨_, ⟨hτ1.1.le, hτ1.2.le⟩, heq⟩)
      · have hj : j₁ = j₂ := Fin.ext hjeq; subst hj
        exact extStub_chord_same_disj G j₁ hα20 hαβ2 hβ21 hα10 hαβ1 hβ11 hw hu
          (by rw [← ha1, ← hb1, ← ha2, ← hb2]; exact heq.symm)
      · rw [ha2, hb2, segPt_subseg] at heq
        exact extChordPiece_disj_prev G j₁ hα10 hαβ1 hβ11 hav1
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, hgt, rfl⟩)))
          hu (subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw) (by rw [← ha1, ← hb1]; exact heq)
    · exfalso
      rcases lt_trichotomy j₁.val j₂.val with hlt | hjeq | hgt
      · rw [ha1, hb1, segPt_subseg] at heq
        exact extChordPiece_disj_prev G j₂ hα20 hαβ2 hβ21 hav2
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₁, hlt, rfl⟩)))
          hw (subseg_param_mem_Ioo hα10 hαβ1 hβ11 hu) (by rw [← ha2, ← hb2]; exact heq.symm)
      · have hj : j₁ = j₂ := Fin.ext hjeq; subst hj
        exact extChord_same_disj G hends_mem hp j₁ i₁ i₂ (hne.resolve_left (not_not.mpr rfl))
          hα10 hαβ1 hβ11 hα20 hαβ2 hβ21 ha1 hb1 ha2 hb2 hu hw heq
      · rw [ha2, hb2, segPt_subseg] at heq
        exact extChordPiece_disj_prev G j₁ hα10 hαβ1 hβ11 hav1
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₂, hgt, rfl⟩)))
          hu (subseg_param_mem_Ioo hα20 hαβ2 hβ21 hw) (by rw [← ha1, ← hb1]; exact heq)
    · exfalso; rw [ha1, hb1, segPt_subseg] at heq
      exact extJogPar_disj_all G j₂ q₂
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₁, j₁.isLt, rfl⟩)))
        hw (subseg_param_mem_Icc hα10 hαβ1 hβ11 ⟨hu.1.le, hu.2.le⟩)
        (by rw [← ha2, ← hb2]; exact heq.symm)
    · rw [ha1, hb1, segPt_subseg] at heq
      have horth := (extJogCross_inter_all G j₂ q₂
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₁, j₁.isLt, rfl⟩)))
        hw (subseg_param_mem_Icc hα10 hαβ1 hβ11 ⟨hu.1.le, hu.2.le⟩)
        (by rw [← ha2, ← hb2]; exact heq.symm)).2
      rw [← segPt_subseg, ← ha1, ← hb1] at heq
      refine (segRightAngleCrosses_iff _ _ _ _).mpr
        ⟨(segProperCrosses_iff _ _ _ _).mpr ⟨u, hu, w, hw, heq⟩, ?_⟩
      rw [ha1, hb1, ha2, hb2, orthogonal_iff, dot2_comm, ← orthogonal_iff]
      exact orthogonal_subseg horth
    · exfalso; rw [ha2, hb2, segPt_subseg] at heq
      exact extJogPar_disj_all G j₁ q₁
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, j₂.isLt, rfl⟩)))
        hu (subseg_param_mem_Icc hα20 hαβ2 hβ21 ⟨hw.1.le, hw.2.le⟩)
        (by rw [← ha1, ← hb1]; exact heq)
    · exfalso; rw [ha2, hb2, segPt_subseg] at heq
      exact extJogPar_disj_all G j₁ q₁
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₂, j₂.isLt, rfl⟩)))
        hu (subseg_param_mem_Icc hα20 hαβ2 hβ21 ⟨hw.1.le, hw.2.le⟩)
        (by rw [← ha1, ← hb1]; exact heq)
    · exact (extJog_vs_jog_disj G hends_mem hp j₁ j₂ i₁ i₂ hne q₁ q₂
        (Or.inl ⟨ha1, hb1⟩) (Or.inl ⟨ha2, hb2⟩) hu hw heq).elim
    · exact (extJog_vs_jog_disj G hends_mem hp j₁ j₂ i₁ i₂ hne q₁ q₂
        (Or.inl ⟨ha1, hb1⟩) (Or.inr ⟨ha2, hb2⟩) hu hw heq).elim
    · rw [ha2, hb2, segPt_subseg] at heq
      have horth := (extJogCross_inter_all G j₁ q₁
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, j₂.isLt, rfl⟩)))
        hu (subseg_param_mem_Icc hα20 hαβ2 hβ21 ⟨hw.1.le, hw.2.le⟩)
        (by rw [← ha1, ← hb1]; exact heq)).2
      rw [← segPt_subseg, ← ha2, ← hb2] at heq
      refine (segRightAngleCrosses_iff _ _ _ _).mpr
        ⟨(segProperCrosses_iff _ _ _ _).mpr ⟨u, hu, w, hw, heq⟩, ?_⟩
      rw [ha1, hb1, ha2, hb2]; exact orthogonal_subseg horth
    · rw [ha2, hb2, segPt_subseg] at heq
      have horth := (extJogCross_inter_all G j₁ q₁
        ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j₂, j₂.isLt, rfl⟩)))
        hu (subseg_param_mem_Icc hα20 hαβ2 hβ21 ⟨hw.1.le, hw.2.le⟩)
        (by rw [← ha1, ← hb1]; exact heq)).2
      rw [← segPt_subseg, ← ha2, ← hb2] at heq
      refine (segRightAngleCrosses_iff _ _ _ _).mpr
        ⟨(segProperCrosses_iff _ _ _ _).mpr ⟨u, hu, w, hw, heq⟩, ?_⟩
      rw [ha1, hb1, ha2, hb2]; exact orthogonal_subseg horth
    · exact (extJog_vs_jog_disj G hends_mem hp j₁ j₂ i₁ i₂ hne q₁ q₂
        (Or.inr ⟨ha1, hb1⟩) (Or.inl ⟨ha2, hb2⟩) hu hw heq).elim
    · exact (extJog_vs_jog_disj G hends_mem hp j₁ j₂ i₁ i₂ hne q₁ q₂
        (Or.inr ⟨ha1, hb1⟩) (Or.inr ⟨ha2, hb2⟩) hu hw heq).elim

end Papers.arxiv_2308_10600

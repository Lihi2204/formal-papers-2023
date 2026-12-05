module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import PaperLib.Topology.Metrizable.Join
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.MrozikCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Deformation Negligibility and Approaching Object for Mrozik's Cylinder

This module formalizes the first part of the compact-case Appendix equivalence from Vladislav
Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex:2290-2296`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Deformation negligibility of $C(\varphi, H)$**: when `M` is compact, `mrozikSubSet` is
   deformation-negligible in `MrozikAmbientCylinder` (`isDeformationNegligible_mrozikSubSet`).
2. **`ApproachingCat` object and canonical morphisms**: `mrozikApproachingObj`,
   `mrozikInclCodHom`, `mrozikRetractionHom`, and the one-sided retraction
   `mrozikInclCodHom_comp_mrozikRetractionHom`.

## Main declarations

- `Papers.arxiv_2311_11624.isDeformationNegligible_mrozikSubSet`,
  `Papers.arxiv_2311_11624.mrozikApproachingObj`,
  `Papers.arxiv_2311_11624.mrozikApproachingObj_def`,
  `Papers.arxiv_2311_11624.mrozikInclCodHom`,
  `Papers.arxiv_2311_11624.coe_mrozikInclCodHom`,
  `Papers.arxiv_2311_11624.mrozikRetractionHom`,
  `Papers.arxiv_2311_11624.mrozikRetractionHom_apply`,
  `Papers.arxiv_2311_11624.mrozikInclCodHom_comp_mrozikRetractionHom`.

## Source correspondence

- `fSh_frac.tex:2290-2296`: `isDeformationNegligible_mrozikSubSet`, `mrozikApproachingObj`,
  `mrozikInclCodHom`, `mrozikRetractionHom`, `mrozikInclCodHom_comp_mrozikRetractionHom`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

/-! ### 1. Deformation Negligibility of $C(\varphi, H)$ in the Compact Case -/

section NegligibleMrozik

section PushHelpers

/-- Scale `(z.coord + 1) / 2` in `(0, 1]` on the upper half `-1 < z.coord` of `MetrizableJoin`. -/
@[expose] noncomputable def mrozikScale {M N : Type*} (z : MetrizableJoin M N) (hz : -1 < z.coord) :
    Ioc (0 : ℝ) 1 :=
  ⟨(z.coord + 1) / 2, by linarith, by linarith [MetrizableJoin.coord_le_one z]⟩

/-- Coercion of `mrozikScale z hz` to `ℝ`. -/
theorem coe_mrozikScale {M N : Type*} (z : MetrizableJoin M N) (hz : -1 < z.coord) :
    (mrozikScale z hz : ℝ) = (z.coord + 1) / 2 := rfl

/-- A point of `MetrizableJoin M N` at coordinate `-1` lies in the right summand `N`. -/
lemma right_of_mrozik_coord_eq_neg_one {M N : Type*} {z : MetrizableJoin M N}
    (hc : z.coord = -1) : ∃ n : N, z = .right n := by
  cases z with
  | left _ => rw [MetrizableJoin.coord_left] at hc; norm_num at hc
  | right n => exact ⟨n, rfl⟩
  | mid _ r _ => rw [MetrizableJoin.coord_mid] at hc; linarith [r.2.1]

/-- A point of `MetrizableJoin M N` with `-1 < z.coord` witnesses `Nonempty M`. -/
lemma exists_mrozik_mem_of_neg_one_lt {M N : Type*} {z : MetrizableJoin M N}
    (hz : -1 < z.coord) : Nonempty M := by
  cases z with
  | left m | mid m _ _ => exact ⟨m⟩
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hz

private lemma leftProj_self_leftProj {M N : Type*} {z : MetrizableJoin M N} (hc : -1 < z.coord)
    (m₀ : M) : z.leftProj (z.leftProj m₀) = z.leftProj m₀ := by
  cases z with
  | left _ => simp [MetrizableJoin.leftProj_left]
  | mid _ _ _ => simp [MetrizableJoin.leftProj_mid]
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hc

private lemma rightProj_eq_of_coord_lt_one {M N : Type*} {z : MetrizableJoin M N}
    (hz : z.coord < 1) (n₀ n₁ : N) : z.rightProj n₀ = z.rightProj n₁ := by
  cases z with
  | left _ => simp only [MetrizableJoin.coord_left, lt_self_iff_false] at hz
  | right _ => simp [MetrizableJoin.rightProj_right]
  | mid _ _ _ => simp [MetrizableJoin.rightProj_mid]

/-- Sequential convergence data on the upper half `-1 < z₀.coord` of `MetrizableJoin M N`. -/
lemma mrozik_upper_tendsto_data {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {uSeq : ℕ → MetrizableJoin M N}
    {tSeq : ℕ → unitInterval} {z₀ : MetrizableJoin M N} {t₀ : unitInterval} (hc : -1 < z₀.coord)
    (m₀ : M) (hu : Tendsto uSeq atTop (𝓝 z₀))
    (ht : Tendsto (fun k ↦ (tSeq k : ℝ)) atTop (𝓝 (t₀ : ℝ))) :
    (∀ᶠ k in atTop, -1 < (uSeq k).coord) ∧
      ((z₀.coord + 1) / 2 ≤ (t₀ : ℝ) → ∀ᶠ k in atTop, (uSeq k).coord < 1 ∨ 0 < (tSeq k : ℝ)) ∧
      Tendsto (fun k ↦ (uSeq k).leftProj (z₀.leftProj m₀)) atTop (𝓝 (z₀.leftProj m₀)) ∧
      Tendsto (fun k ↦ ((uSeq k).coord + 1) / 2) atTop (𝓝 ((z₀.coord + 1) / 2)) := by
  cases z₀ with
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hc
  | left m =>
      rw [MetrizableJoin.tendsto_left_iff_seq] at hu
      simp only [MetrizableJoin.leftProj_left, MetrizableJoin.coord_left]
      exact ⟨hu.1.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)), fun h1 ↦ (ht.eventually
        (Ioi_mem_nhds (by norm_num at h1; linarith : (0 : ℝ) < t₀.1))).mono fun _ hk ↦ Or.inr hk,
        hu.2, by simpa using (hu.1.add_const 1).div_const 2⟩
  | mid m r n =>
      rw [MetrizableJoin.tendsto_mid_iff_seq] at hu
      simp only [MetrizableJoin.leftProj_mid, MetrizableJoin.coord_mid]
      exact ⟨hu.1.eventually (Ioi_mem_nhds r.2.1), fun _ ↦ (hu.1.eventually
        (Iio_mem_nhds r.2.2)).mono fun _ hk ↦ Or.inl hk, hu.2.1, (hu.1.add_const 1).div_const 2⟩

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {X : Set M} {Y : Set N}

/-- Join coordinate of `mrozikCylinderInsert`. -/
lemma coe_mrozikCylinderInsert_coord (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (p : M × Ioc (0 : ℝ) 1) :
    (mrozikCylinderInsert φ H hH_pos p : MetrizableJoin M N).coord = 2 * (p.2 : ℝ) - 1 := by
  by_cases hs : (p.2 : ℝ) = 1
  · rw [show p = (p.1, ⟨1, zero_lt_one, le_rfl⟩) from Prod.ext rfl (Subtype.ext hs),
      mrozikCylinderInsert_one, coe_mrozikLeft, MetrizableJoin.coord_left]; norm_num
  · rw [mrozikCylinderInsert_of_ne_one φ H hH_pos p.1 p.2 hs, coe_mrozikMid,
      MetrizableJoin.coord_mid, coe_mrozikToJoinCoord]

private lemma coe_mrozikCylinderInsert_leftProj (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (p : M × Ioc (0 : ℝ) 1) (m₀ : M) :
    (mrozikCylinderInsert φ H hH_pos p : MetrizableJoin M N).leftProj m₀ = p.1 := by
  by_cases hs : (p.2 : ℝ) = 1
  · rw [show p = (p.1, ⟨1, zero_lt_one, le_rfl⟩) from Prod.ext rfl (Subtype.ext hs),
      mrozikCylinderInsert_one, coe_mrozikLeft, MetrizableJoin.leftProj_left]
  · rw [mrozikCylinderInsert_of_ne_one φ H hH_pos p.1 p.2 hs, coe_mrozikMid,
      MetrizableJoin.leftProj_mid]

/-- Continuity of `mrozikCylinderInsert` on metrizable spaces. -/
lemma continuous_mrozikCylinderInsert [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :
    Continuous (mrozikCylinderInsert φ H hH_pos) := by
  refine SeqContinuous.continuous fun u p hu ↦ ?_
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]; rw [nhds_prod_eq, tendsto_prod_iff'] at hu
  have hu2 : Tendsto (fun k ↦ ((u k).2 : ℝ)) atTop (𝓝 (p.2 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu.2
  have hcoord : Tendsto (fun k ↦ 2 * ((u k).2 : ℝ) - 1) atTop (𝓝 (2 * (p.2 : ℝ) - 1)) :=
    (tendsto_const_nhds.mul hu2).sub tendsto_const_nhds
  by_cases hp1 : (p.2 : ℝ) = 1
  · rw [show p = (p.1, ⟨1, zero_lt_one, le_rfl⟩) from Prod.ext rfl (Subtype.ext hp1),
      mrozikCylinderInsert_one, coe_mrozikLeft, MetrizableJoin.tendsto_left_iff_seq]
    rw [hp1] at hcoord; norm_num at hcoord
    exact ⟨hcoord.congr fun k ↦ (coe_mrozikCylinderInsert_coord φ H hH_pos (u k)).symm,
      hu.1.congr fun k ↦ (coe_mrozikCylinderInsert_leftProj φ H hH_pos (u k) p.1).symm⟩
  · have hlt : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 hp1
    rw [mrozikCylinderInsert_of_ne_one φ H hH_pos p.1 p.2 hp1, coe_mrozikMid,
      MetrizableJoin.tendsto_mid_iff_seq]
    have hx_lim : Tendsto (fun k ↦ (⟨H ((u k).1, ⟨(u k).2.1, (u k).2.2.1.le, (u k).2.2.2⟩),
        hH_pos (u k).1 _ (u k).2.2.1⟩ : ↥(Xᶜ))) atTop
        (𝓝 ⟨H (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2⟩), hH_pos p.1 _ p.2.2.1⟩) :=
      tendsto_subtype_rng.mpr (H.continuous.continuousAt.tendsto.comp
        (by rw [nhds_prod_eq]; exact hu.1.prodMk (tendsto_subtype_rng.mpr hu2)))
    refine ⟨by rw [coe_mrozikToJoinCoord]; exact hcoord.congr fun k ↦
          (coe_mrozikCylinderInsert_coord φ H hH_pos (u k)).symm,
      hu.1.congr fun k ↦ (coe_mrozikCylinderInsert_leftProj φ H hH_pos (u k) p.1).symm,
      ((continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp hx_lim).congr'
        ((hu2.eventually (Iio_mem_nhds hlt)).mono fun k hk ↦ ?_)⟩
    dsimp only [Function.comp_apply]
    rw [mrozikCylinderInsert_of_ne_one φ H hH_pos (u k).1 (u k).2 hk.ne, coe_mrozikMid,
      MetrizableJoin.rightProj_mid]

/-- Representation of upper-half points `-1 < z.1.coord` via `mrozikCylinderInsert`. -/
lemma eq_mrozikCylinderInsert_of_neg_one_lt_coord (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : MrozikAmbientCylinder φ H hH_pos) (hcoord : -1 < z.1.coord) (m₀ : M)
    (s : Ioc (0 : ℝ) 1) (hs : (s : ℝ) = (z.1.coord + 1) / 2) :
    z = mrozikCylinderInsert φ H hH_pos (z.1.leftProj m₀, s) := by
  rcases z with ⟨z₀, hz₀⟩; cases z₀ with
  | left m =>
      rw [MetrizableJoin.leftProj_left, show s = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext
        (by rw [hs, MetrizableJoin.coord_left]; norm_num), mrozikCylinderInsert_one]
      exact Subtype.ext (coe_mrozikLeft φ H hH_pos m).symm
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hcoord
  | mid m r n =>
      rw [mid_mem_mrozikAmbientSet_iff] at hz₀
      rw [MetrizableJoin.leftProj_mid, show s = ⟨(mrozikJoinScale r : ℝ), mrozikJoinScale_pos r,
          (mrozikJoinScale_lt_one r).le⟩ from Subtype.ext (by
          rw [hs, MetrizableJoin.coord_mid, coe_mrozikJoinScale]),
        mrozikCylinderInsert_of_ne_one φ H hH_pos m _ (mrozikJoinScale_lt_one r).ne]
      apply Subtype.ext; rw [coe_mrozikMid]
      refine congrArg₂ (MetrizableJoin.mid m) ?_ hz₀
      ext; simp [coe_mrozikToJoinCoord, coe_mrozikJoinScale]; ring

private noncomputable def mrozikPushUpperFun (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) (G : C(N × unitInterval, N)) (m : M)
    (s : Ioc (0 : ℝ) 1) (t : unitInterval) :
    MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos := by classical
  exact if hts : (t : ℝ) < s.1 then mrozikCylinderInsert φ w.homotopy w.notMem_of_pos
    (w.homotopy (m, t), ⟨s.1 - t.1, sub_pos.mpr hts, by linarith [s.2.2, t.2.1]⟩)
  else mrozikRight φ w.homotopy w.notMem_of_pos
    (G ((φ ⟨w.homotopy (m, ⟨s.1, s.2.1.le, s.2.2⟩), w.notMem_of_pos m _ s.2.1⟩).1,
      ⟨t.1 - s.1, sub_nonneg.mpr (le_of_not_gt hts), by linarith [s.2.1, t.2.2]⟩))

private lemma mrozikPushUpperFun_of_lt (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) {m : M} {s : Ioc (0 : ℝ) 1} {t : unitInterval}
    (hts : (t : ℝ) < s.1) : mrozikPushUpperFun φ w G m s t =
      mrozikCylinderInsert φ w.homotopy w.notMem_of_pos
        (w.homotopy (m, t), ⟨s.1 - t.1, sub_pos.mpr hts, by linarith [s.2.2, t.2.1]⟩) := by
  classical
  exact dite_eq_left hts

private lemma mrozikPushUpperFun_of_le (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) {m : M} {s : Ioc (0 : ℝ) 1} {t : unitInterval}
    (hst : s.1 ≤ (t : ℝ)) : mrozikPushUpperFun φ w G m s t =
      mrozikRight φ w.homotopy w.notMem_of_pos
        (G ((φ ⟨w.homotopy (m, ⟨s.1, s.2.1.le, s.2.2⟩), w.notMem_of_pos m _ s.2.1⟩).1,
          ⟨t.1 - s.1, sub_nonneg.mpr hst, by linarith [s.2.1, t.2.2]⟩)) := by classical
  exact dite_eq_right (not_lt_of_ge hst)

private noncomputable def mrozikPushFun (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N))
    (p : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos × unitInterval) :
    MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos :=
  match p.1.1 with
  | .right n => mrozikRight φ w.homotopy w.notMem_of_pos (G (n, p.2))
  | .left m => mrozikPushUpperFun φ w G m ⟨1, zero_lt_one, le_rfl⟩ p.2
  | .mid m r _ => mrozikPushUpperFun φ w G m
      ⟨(mrozikJoinScale r : ℝ), mrozikJoinScale_pos r, (mrozikJoinScale_lt_one r).le⟩ p.2

private lemma mrozikPushFun_eq_upper_of_neg_one_lt (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) (G : C(N × unitInterval, N))
    {z : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos} (hz : -1 < z.1.coord)
    (m₀ : M) (t : unitInterval) : mrozikPushFun φ w G (z, t) =
      mrozikPushUpperFun φ w G (z.1.leftProj m₀) (mrozikScale z.1 hz) t := by
  rcases z with ⟨z₀, hz₀⟩; cases z₀ with
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hz
  | left m =>
      dsimp [mrozikPushFun]; congr 1
      · exact (MetrizableJoin.leftProj_left m₀ m).symm
      · ext; dsimp [mrozikScale]; rw [MetrizableJoin.coord_left]; norm_num
  | mid m r n =>
      dsimp [mrozikPushFun]; congr 1
      · exact (MetrizableJoin.leftProj_mid m₀ m r n).symm
      · ext; dsimp [mrozikScale]; rw [MetrizableJoin.coord_mid, coe_mrozikJoinScale]

private lemma mrozikPushFun_coord (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) (z : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos)
    (t : unitInterval) :
    (mrozikPushFun φ w G (z, t) : MetrizableJoin M N).coord =
      2 * max ((z.1.coord + 1) / 2 - t.1) 0 - 1 := by
  have upper_coord (m : M) (s : Ioc (0 : ℝ) 1) :
      (mrozikPushUpperFun φ w G m s t : MetrizableJoin M N).coord = 2 * max (s.1 - t.1) 0 - 1 := by
    by_cases hts : (t : ℝ) < s.1
    · rw [mrozikPushUpperFun_of_lt φ w G hts, coe_mrozikCylinderInsert_coord,
        max_eq_left (sub_nonneg.mpr hts.le)]
    · rw [mrozikPushUpperFun_of_le φ w G (le_of_not_gt hts), coe_mrozikRight,
        MetrizableJoin.coord_right, max_eq_right (sub_nonpos.mpr (le_of_not_gt hts))]; norm_num
  rcases z with ⟨z₀, hz₀⟩; cases z₀ with
  | right n => simp [mrozikPushFun, coe_mrozikRight, max_eq_right (by linarith [t.2.1] : -t.1 ≤ 0)]
  | left m => dsimp [mrozikPushFun]; rw [upper_coord]; simp [MetrizableJoin.coord_left]
  | mid m r n => dsimp [mrozikPushFun]; rw [upper_coord]; simp [MetrizableJoin.coord_mid]

private lemma mrozikPushUpperFun_rightProj (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n) (m : M) (s : Ioc (0 : ℝ) 1)
    (t : unitInterval) (hnot : ¬ (s.1 = 1 ∧ t.1 = 0)) (n₀ : N) :
    (mrozikPushUpperFun φ w G m s t : MetrizableJoin M N).rightProj n₀ =
      G ((φ ⟨w.homotopy (m, ⟨s.1, s.2.1.le, s.2.2⟩), w.notMem_of_pos m _ s.2.1⟩).1,
        ⟨max (t.1 - s.1) 0, le_max_right _ _,
          max_le (by linarith [t.2.2, s.2.1]) zero_le_one⟩) := by
  by_cases hts : (t : ℝ) < s.1
  · have hne1 : s.1 - t.1 ≠ 1 :=
      fun _ ↦ hnot ⟨by linarith [s.2.2, t.2.1], by linarith [s.2.2, t.2.1]⟩
    have hτ0 : (⟨max (t.1 - s.1) 0, le_max_right _ _,
        max_le (by linarith [t.2.2, s.2.1]) zero_le_one⟩ : unitInterval) = 0 :=
      Subtype.ext (max_eq_right (by linarith))
    rw [mrozikPushUpperFun_of_lt φ w G hts,
      mrozikCylinderInsert_of_ne_one φ w.homotopy w.notMem_of_pos _ _ hne1, coe_mrozikMid,
      MetrizableJoin.rightProj_mid, hτ0, hG0]
    have hadd := (isAdditiveHomotopy_iff w.homotopy).mp w.additive m
      ⟨s.1 - t.1, sub_nonneg.mpr hts.le, by linarith [s.2.2, t.2.1]⟩ t
    refine congrArg (fun x : ↥(Xᶜ) ↦ (φ x).1) (Subtype.ext (hadd.trans <|
      congrArg (fun τ ↦ w.homotopy (m, τ))
        (Subtype.ext (by dsimp; rw [sub_add_cancel, min_eq_left s.2.2]))))
  · rw [mrozikPushUpperFun_of_le φ w G (le_of_not_gt hts), coe_mrozikRight,
      MetrizableJoin.rightProj_right]
    congr 2; ext; simp [max_eq_left (sub_nonneg.mpr (le_of_not_gt hts))]

private lemma mrozikPushFun_rightProj_of_lt_one (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    {z : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos} (hlt : z.1.coord < 1)
    (n₀ : N) (t : unitInterval) :
    (mrozikPushFun φ w G (z, t) : MetrizableJoin M N).rightProj n₀ =
      G (z.1.rightProj n₀, ⟨max (t.1 - (z.1.coord + 1) / 2) 0, le_max_right _ _,
        max_le (by linarith [t.2.2, MetrizableJoin.neg_one_le_coord z.1]) zero_le_one⟩) := by
  rcases z with ⟨z₀, hz₀⟩; cases z₀ with
  | left _ => simp only [MetrizableJoin.coord_left, lt_self_iff_false] at hlt
  | right n =>
      simp only [mrozikPushFun, coe_mrozikRight, MetrizableJoin.rightProj_right]
      congr 2; ext; simp [MetrizableJoin.coord_right, max_eq_left t.2.1]
  | mid m r n =>
      rw [mid_mem_mrozikAmbientSet_iff] at hz₀; dsimp only [mrozikPushFun]
      rw [mrozikPushUpperFun_rightProj φ w G hG0 m _ t
          (fun h ↦ (mrozikJoinScale_lt_one r).ne h.1) n₀, MetrizableJoin.rightProj_mid]
      refine congrArg₂ (fun x y ↦ G (x, y)) hz₀.symm ?_
      ext; simp [coe_mrozikJoinScale, MetrizableJoin.coord_mid]

private lemma tendsto_push_coord_neg_one {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hab : a ≤ b) :
    Tendsto (fun k ↦ 2 * max (f k - g k) 0 - 1) atTop (𝓝 (-1)) := by
  have hmax := ((tendsto_const_nhds (x := (2 : ℝ))).mul ((hf.sub hg).max
    (tendsto_const_nhds (x := (0 : ℝ))))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [max_eq_right (sub_nonpos.mpr hab)] at hmax; norm_num at hmax; exact hmax

private lemma tendsto_mrozikPushFun_upper [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) {u : ℕ → MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos}
    {t : ℕ → unitInterval} {m : M} {s₀ : Ioc (0 : ℝ) 1} {t₀ : unitInterval}
    (hgt : ∀ᶠ k in atTop, -1 < (u k).1.coord)
    (hnot : s₀.1 ≤ (t₀ : ℝ) → ∀ᶠ k in atTop, (u k).1.coord < 1 ∨ 0 < (t k : ℝ))
    (hm_lim : Tendsto (fun k ↦ (u k).1.leftProj m) atTop (𝓝 m))
    (hs_lim : Tendsto (fun k ↦ ((u k).1.coord + 1) / 2) atTop (𝓝 s₀.1))
    (ht_real : Tendsto (fun k ↦ (t k : ℝ)) atTop (𝓝 (t₀ : ℝ))) (ht_lim : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun k ↦ (mrozikPushFun φ w G (u k, t k) : MetrizableJoin M N)) atTop
      (𝓝 (mrozikPushUpperFun φ w G m s₀ t₀ : MetrizableJoin M N)) := by classical
  let sSeq : ℕ → Ioc (0 : ℝ) 1 := fun k ↦
    if hk : -1 < (u k).1.coord then mrozikScale (u k).1 hk else s₀
  have hsSeq_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 s₀.1) :=
    hs_lim.congr' (hgt.mono fun k hk ↦ by dsimp [sSeq]; rw [dite_eq_left hk]; rfl)
  have hs_eq : ∀ k (hk : -1 < (u k).1.coord), mrozikScale (u k).1 hk = sSeq k :=
    fun k hk ↦ Subtype.ext (by dsimp [sSeq]; rw [dite_eq_left hk])
  rcases lt_or_ge (t₀ : ℝ) s₀.1 with hlt | hle
  · have hts_ev : ∀ᶠ k in atTop, ((t k : unitInterval) : ℝ) < (sSeq k : ℝ) :=
      ((hsSeq_lim.sub ht_real).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
        fun _ hk ↦ sub_pos.mp hk
    let rSeq : ℕ → Ioc (0 : ℝ) 1 := fun k ↦ if hk : (t k : ℝ) < (sSeq k : ℝ) then
        ⟨(sSeq k : ℝ) - (t k : ℝ), sub_pos.mpr hk, by linarith [(sSeq k).2.2, (t k).2.1]⟩
      else ⟨s₀.1 - t₀.1, sub_pos.mpr hlt, by linarith [s₀.2.2, t₀.2.1]⟩
    have hr_lim : Tendsto rSeq atTop
        (𝓝 ⟨s₀.1 - t₀.1, sub_pos.mpr hlt, by linarith [s₀.2.2, t₀.2.1]⟩) :=
      tendsto_subtype_rng.mpr ((hsSeq_lim.sub ht_real).congr'
        (hts_ev.mono fun k hk ↦ by dsimp [rSeq]; rw [dite_eq_left hk]))
    rw [mrozikPushUpperFun_of_lt φ w G hlt]
    refine ((continuous_subtype_val.comp (continuous_mrozikCylinderInsert φ w.homotopy
        w.notMem_of_pos)).continuousAt.tendsto.comp
        ((w.homotopy.continuous.continuousAt.tendsto.comp
        (hm_lim.prodMk_nhds ht_lim)).prodMk_nhds hr_lim)).congr'
      ((hgt.and hts_ev).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mrozikPushFun_eq_upper_of_neg_one_lt φ w G hk1 m (t k), hs_eq k hk1,
      mrozikPushUpperFun_of_lt φ w G hk2]
    exact congrArg (fun p ↦ (mrozikCylinderInsert φ w.homotopy w.notMem_of_pos p :
      MetrizableJoin M N)) (Prod.ext rfl (Subtype.ext (by dsimp [rSeq]; rw [dite_eq_left hk2])))
  · rw [mrozikPushUpperFun_of_le φ w G hle, coe_mrozikRight, MetrizableJoin.tendsto_right_iff_seq]
    have hcoord := (tendsto_push_coord_neg_one hs_lim ht_real hle).congr fun k ↦
      (mrozikPushFun_coord φ w G (u k) (t k)).symm
    let τSeq : ℕ → unitInterval := fun k ↦ ⟨max ((t k : ℝ) - (sSeq k : ℝ)) 0,
      le_max_right _ _, max_le (by linarith [(t k).2.2, (sSeq k).2.1]) zero_le_one⟩
    have hτ_lim : Tendsto τSeq atTop
        (𝓝 ⟨t₀.1 - s₀.1, sub_nonneg.mpr hle, by linarith [s₀.2.1, t₀.2.2]⟩) := by
      rw [tendsto_subtype_rng]; simpa [τSeq, max_eq_left (sub_nonneg.mpr hle)] using
        (ht_real.sub hsSeq_lim).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hφ_lim : Tendsto (fun k ↦ (φ ⟨w.homotopy ((u k).1.leftProj m,
        ⟨(sSeq k : ℝ), (sSeq k).2.1.le, (sSeq k).2.2⟩), w.notMem_of_pos _ _ (sSeq k).2.1⟩ : N))
        atTop (𝓝 (φ ⟨w.homotopy (m, ⟨s₀.1, s₀.2.1.le, s₀.2.2⟩),
          w.notMem_of_pos m _ s₀.2.1⟩ : N)) :=
      (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (w.homotopy.continuous.continuousAt.tendsto.comp
          (hm_lim.prodMk_nhds (tendsto_subtype_rng.mpr hsSeq_lim))))
    refine ⟨hcoord, (G.continuous.continuousAt.tendsto.comp (hφ_lim.prodMk_nhds hτ_lim)).congr'
      ((hgt.and (hnot hle)).mono fun k ⟨hk1, hk2⟩ ↦ ?_)⟩
    have hnot' : ¬ ((sSeq k : ℝ) = 1 ∧ (t k : ℝ) = 0) := fun ⟨hs1, ht0⟩ ↦ hk2.elim
      (fun h1 ↦ by dsimp [sSeq, mrozikScale] at hs1; rw [dite_eq_left hk1] at hs1; linarith)
      (fun h2 ↦ h2.ne' ht0)
    dsimp only [Function.comp_apply, τSeq]
    rw [mrozikPushFun_eq_upper_of_neg_one_lt φ w G hk1 m (t k), hs_eq k hk1,
      mrozikPushUpperFun_rightProj φ w G hG0 ((u k).1.leftProj m) (sSeq k) (t k) hnot']

private lemma continuous_mrozikPushFun [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n) : Continuous (mrozikPushFun φ w G) := by
  refine SeqContinuous.continuous fun u ⟨z, t⟩ hu ↦ ?_
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]; rw [nhds_prod_eq, tendsto_prod_iff'] at hu
  have hz_join : Tendsto (fun k ↦ ((u k).1 : MetrizableJoin M N)) atTop (𝓝 z.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu.1
  have ht_real : Tendsto (fun k ↦ ((u k).2 : ℝ)) atTop (𝓝 (t : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu.2
  rcases eq_or_lt_of_le (MetrizableJoin.neg_one_le_coord z.1) with hc | hc
  · obtain ⟨n, hn⟩ := right_of_mrozik_coord_eq_neg_one hc.symm
    have hz_eq : z = mrozikRight φ w.homotopy w.notMem_of_pos n :=
      Subtype.ext (hn.trans (coe_mrozikRight φ w.homotopy w.notMem_of_pos n).symm)
    rw [hz_eq, mrozikPushFun, coe_mrozikRight, coe_mrozikRight,
      MetrizableJoin.tendsto_right_iff_seq]
    rw [hn, MetrizableJoin.tendsto_right_iff_seq] at hz_join
    have hlt1 := hz_join.1.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))
    have hcoord := (tendsto_push_coord_neg_one ((hz_join.1.add_const 1).div_const 2) ht_real
      (by norm_num; exact t.2.1)).congr fun k ↦ (mrozikPushFun_coord φ w G (u k).1 (u k).2).symm
    have hτ_lim : Tendsto (fun k ↦ (⟨max ((u k).2.1 - ((u k).1.1.coord + 1) / 2) 0,
        le_max_right _ _, max_le (by linarith [(u k).2.2.2,
          MetrizableJoin.neg_one_le_coord (u k).1.1]) zero_le_one⟩ : unitInterval)) atTop
        (𝓝 t) := by
      rw [tendsto_subtype_rng]; simpa [max_eq_left t.2.1] using
        (ht_real.sub ((hz_join.1.add_const 1).div_const 2)).max (tendsto_const_nhds (x := (0 : ℝ)))
    refine ⟨hcoord, (G.continuous.continuousAt.tendsto.comp
        (hz_join.2.prodMk_nhds hτ_lim)).congr' (hlt1.mono fun k hk ↦ ?_)⟩
    dsimp only [Function.comp_apply]
    rw [mrozikPushFun_rightProj_of_lt_one φ w G hG0 hk (G (n, t)),
      rightProj_eq_of_coord_lt_one hk (G (n, t)) n]
  · obtain ⟨m₀⟩ := exists_mrozik_mem_of_neg_one_lt hc
    obtain ⟨hgt, hnot, hm_lim, hs_lim⟩ := mrozik_upper_tendsto_data hc m₀ hz_join ht_real
    rw [mrozikPushFun_eq_upper_of_neg_one_lt φ w G hc m₀ t]
    exact tendsto_mrozikPushFun_upper φ w G hG0 (s₀ := mrozikScale z.1 hc)
      hgt hnot hm_lim hs_lim ht_real hu.2

private lemma mrozikPushFun_zero (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (z : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos) : mrozikPushFun φ w G (z, 0) = z := by
  rcases z with ⟨z₀, hz₀⟩; cases z₀ with
  | right n => apply Subtype.ext; simp [mrozikPushFun, coe_mrozikRight, hG0 n]
  | left m =>
      dsimp only [mrozikPushFun]
      rw [mrozikPushUpperFun_of_lt φ w G (zero_lt_one : ((0 : unitInterval) : ℝ) < 1), w.apply_zero,
        show (⟨1 - ((0 : unitInterval) : ℝ), sub_pos.mpr zero_lt_one, by norm_num⟩ :
          Ioc (0 : ℝ) 1) = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext (by norm_num),
        mrozikCylinderInsert_one]; exact Subtype.ext (coe_mrozikLeft _ _ _ m)
  | mid m r n =>
      rw [mid_mem_mrozikAmbientSet_iff] at hz₀; dsimp only [mrozikPushFun]
      rw [mrozikPushUpperFun_of_lt φ w G (mrozikJoinScale_pos r), mrozikCylinderInsert_of_ne_one
        φ w.homotopy w.notMem_of_pos _ _ (by simpa using (mrozikJoinScale_lt_one r).ne)]
      apply Subtype.ext; rw [coe_mrozikMid]; change _ = MetrizableJoin.mid m r n; congr 1
      · exact w.apply_zero m
      · ext; simp; ring
      · rw [hz₀]; exact congrArg (fun x : ↥(Xᶜ) ↦ (φ x).1) (Subtype.ext <| by
          rw [w.apply_zero]; exact congrArg (fun τ ↦ w.homotopy (m, τ)) (Subtype.ext (by simp)))

private lemma mrozikPushFun_notMem_of_pos (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (z : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos) (t : unitInterval) (ht : 0 < (t : ℝ)) :
    mrozikPushFun φ w G (z, t) ∉ mrozikSubSet φ w.homotopy w.notMem_of_pos := by
  have upper_notMem (m : M) (s : Ioc (0 : ℝ) 1) :
      mrozikPushUpperFun φ w G m s t ∉ mrozikSubSet φ w.homotopy w.notMem_of_pos := by
    by_cases hts : (t : ℝ) < s.1
    · rw [mrozikPushUpperFun_of_lt φ w G hts]
      exact mrozikCylinderInsert_mem_compl _ _ _ ⟨w.homotopy (m, t), w.notMem_of_pos m t ht⟩ _
    · have hst := le_of_not_gt hts
      rw [mrozikPushUpperFun_of_le φ w G hst, mrozikRight_mem_mrozikSubSet_iff]
      rcases eq_or_lt_of_le hst with heq | hlt
      · rw [show (⟨t.1 - s.1, sub_nonneg.mpr hst, by linarith [s.2.1, t.2.2]⟩ : unitInterval) = 0
          from Subtype.ext (by simp [heq]), hG0]
        exact (φ ⟨w.homotopy (m, ⟨s.1, s.2.1.le, s.2.2⟩), w.notMem_of_pos m _ s.2.1⟩).2
      · exact hGpos _ _ (sub_pos.mpr hlt)
  rcases z with ⟨z₀, _⟩; cases z₀ with
  | right n => dsimp [mrozikPushFun]; rw [mrozikRight_mem_mrozikSubSet_iff]; exact hGpos n t ht
  | left m => exact upper_notMem m ⟨1, zero_lt_one, le_rfl⟩
  | mid m _ _ => exact upper_notMem m _

end PushHelpers

/-- When `M` is compact and `M, N` are metrizable, `mrozikSubSet φ w.homotopy w.notMem_of_pos`
($C(\varphi, H)$) is deformation-negligible in `MrozikAmbientCylinder` ($D(\varphi, H)$). -/
theorem isDeformationNegligible_mrozikSubSet {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [CompactSpace M] [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsClosed X) (hY : IsDeformationNegligible Y)
    (w : AdditiveNegligibleWitness X) (φ : C(↥(Xᶜ), ↥(Yᶜ))) (hφ : IsApproachingMap X Y φ) :
    IsDeformationNegligible (mrozikSubSet φ w.homotopy w.notMem_of_pos) := by
  obtain ⟨G, hG0, hGpos⟩ := hY.exists_homotopy
  exact (isDeformationNegligible_iff _).mpr
    ⟨isClosed_mrozikSubSet_of_compactSpace w.apply_zero w.notMem_of_pos hX hY.isClosed hφ,
      ⟨mrozikPushFun φ w G, continuous_mrozikPushFun φ w G hG0⟩,
      mrozikPushFun_zero φ w G hG0, mrozikPushFun_notMem_of_pos φ w G hG0 hGpos⟩

end NegligibleMrozik

/-! ### 2. `ApproachingCat` Object and Canonical Morphisms for $(D(\varphi, H), C(\varphi, H))$ -/

section MrozikObjectsAndMorphisms

private lemma continuous_mrozikRight {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) :
    Continuous (mrozikRight φ H hH_pos) :=
  Topology.IsEmbedding.subtypeVal.continuous_iff.mpr <| by
    rw [show (Subtype.val ∘ mrozikRight φ H hH_pos) =
      (MetrizableJoin.right : N → MetrizableJoin M N) from funext (coe_mrozikRight φ H hH_pos)]
    exact MetrizableJoin.isClosedEmbedding_right.continuous

/-- Bundle Mrozik's pair `(D(φ, w.homotopy), C(φ, w.homotopy))` as an object of `ApproachingCat`
when `A.ambient` is compact. -/
@[expose] noncomputable def mrozikApproachingObj {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) : ApproachingCat.{u} where
  ambient := MrozikAmbientCylinder φ.toContinuousMap w.homotopy w.notMem_of_pos
  sub := mrozikSubSet φ.toContinuousMap w.homotopy w.notMem_of_pos
  negligible := isDeformationNegligible_mrozikSubSet A.isClosed_sub B.negligible w
    φ.toContinuousMap φ.approaching

/-- Unapplied definitional equation for `mrozikApproachingObj`. -/
theorem mrozikApproachingObj_def {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    mrozikApproachingObj φ w =
      ⟨MrozikAmbientCylinder φ.toContinuousMap w.homotopy w.notMem_of_pos,
        mrozikSubSet φ.toContinuousMap w.homotopy w.notMem_of_pos,
        isDeformationNegligible_mrozikSubSet A.isClosed_sub B.negligible w
          φ.toContinuousMap φ.approaching⟩ := by rfl

/-- Canonical inclusion morphism `B ⟶ mrozikApproachingObj φ w` in `ApproachingCat`
restricting `mrozikRight` to `B.compl`. -/
noncomputable def mrozikInclCodHom {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    B ⟶ mrozikApproachingObj φ w where
  toContinuousMap :=
    ⟨fun n ↦ ⟨mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos n.1, by
        change mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos n.1 ∉
          mrozikSubSet φ.toContinuousMap w.homotopy w.notMem_of_pos
        rw [mrozikRight_mem_mrozikSubSet_iff]; exact n.2⟩,
      ((continuous_mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos).comp
        continuous_subtype_val).subtype_mk _⟩
  approaching := isApproachingMap_of_ambient_extension
    ⟨mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos,
      continuous_mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos⟩
    (fun _ ↦ rfl) (fun n hn ↦ (mrozikRight_mem_mrozikSubSet_iff φ.toContinuousMap
      w.homotopy w.notMem_of_pos n).mpr hn)

/-- Ambient coercion of `mrozikInclCodHom φ w n`. -/
theorem coe_mrozikInclCodHom {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) (n : B.compl) :
    ((mrozikInclCodHom φ w n : (mrozikApproachingObj φ w).ambient)) =
      mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos n.1 := by rfl

/-- Mrozik's retraction `mrozikRetraction` packaged as a morphism
`mrozikApproachingObj φ w ⟶ B` in `ApproachingCat`. -/
def mrozikRetractionHom {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    mrozikApproachingObj φ w ⟶ B where
  toContinuousMap :=
    mrozikRetraction φ.toContinuousMap w.homotopy w.apply_zero w.notMem_of_pos φ.approaching
  approaching :=
    isApproachingMap_mrozikRetraction_of_compactSpace φ.toContinuousMap w.homotopy
      w.apply_zero w.notMem_of_pos φ.approaching

/-- Pointwise evaluation of `mrozikRetractionHom`. -/
theorem mrozikRetractionHom_apply {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) (z : (mrozikApproachingObj φ w).compl) :
    mrozikRetractionHom φ w z =
      mrozikRetraction φ.toContinuousMap w.homotopy w.apply_zero w.notMem_of_pos φ.approaching z :=
  by rfl

/-- `mrozikRetractionHom` is a one-sided retraction of `mrozikInclCodHom` in `ApproachingCat`. -/
@[simp] theorem mrozikInclCodHom_comp_mrozikRetractionHom {A B : ApproachingObj.{u}}
    [CompactSpace A.ambient] (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    mrozikInclCodHom φ w ≫ mrozikRetractionHom φ w = 𝟙 B := by
  apply ApproachingHom.ext; ext n
  rw [ApproachingObj.comp_apply, ApproachingObj.id_apply, mrozikRetractionHom_apply,
    coe_mrozikRetraction]
  have hmem : mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos n.1 ∈
      (mrozikSubSet φ.toContinuousMap w.homotopy w.notMem_of_pos)ᶜ := by
    rw [mem_compl_iff, mrozikRight_mem_mrozikSubSet_iff]; exact n.2
  rw [show (mrozikInclCodHom φ w n :
      ↥((mrozikSubSet φ.toContinuousMap w.homotopy w.notMem_of_pos)ᶜ)) =
      ⟨mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos n.1, hmem⟩ from
    Subtype.ext (coe_mrozikInclCodHom φ w n)]
  exact congrArg Subtype.val
    (mrozikRetractionFun_right φ.toContinuousMap w.homotopy w.notMem_of_pos hmem)

end MrozikObjectsAndMorphisms

end Papers.arxiv_2311_11624

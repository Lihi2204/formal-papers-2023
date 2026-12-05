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
public import Papers.arxiv_2311_11624.MrozikCompactNegligible
public import Papers.arxiv_2311_11624.MrozikCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Homotopy Equivalence of Mrozik's Cylinder with the Base Object in `hMAppr`

This module formalizes the second part of the compact-case Appendix equivalence from Vladislav
Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex:2290-2296`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `mrozikRetractHomotopy`: approaching homotopy on `(mrozikApproachingObj φ w).compl` deforming
  the identity onto `mrozikRetractionHom φ w ≫ mrozikInclCodHom φ w`.
- `mrozikApproachingObj_iso_base`: isomorphism `(D(φ, w.homotopy), C(φ, w.homotopy)) ≅ B` in
  `ApproachingHomotopyCat` ($\mathrm{hMAppr}$) when `A.ambient` is compact.

## Source correspondence

- `fSh_frac.tex:2290-2296`: `mrozikRetractHomotopy`, `mrozikApproachingObj_iso_base`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

/-! ### Homotopy Equivalence $(D(\varphi), C(\varphi)) \simeq (N, Y)$ in $\mathrm{hMAppr}$ -/

section HomotopyMrozik

section DeformHelpers

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {X : Set M} {Y : Set N}

private lemma one_sub_mul_le_one {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 - a) * b ≤ 1 := by nlinarith

private lemma mrozikSubSet_leftProj_mem_iff {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    {z : MrozikAmbientCylinder φ H hH_pos} (hcoord : -1 < z.1.coord) (m₀ : M) :
    z.1.leftProj m₀ ∈ X ↔ z ∈ mrozikSubSet φ H hH_pos := by
  rcases z with ⟨z₀, hz₀⟩; cases z₀ with
  | left m =>
      rw [MetrizableJoin.leftProj_left]
      exact (mem_mrozikSubSet_iff φ H hH_pos ⟨.left m, hz₀⟩).symm
  | mid m r n =>
      rw [MetrizableJoin.leftProj_mid]
      exact (mem_mrozikSubSet_iff φ H hH_pos ⟨.mid m r n, hz₀⟩).symm
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hcoord

private lemma mrozik_rightProj_mid_eq {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    (z : MrozikAmbientCylinder φ H hH_pos) (hgt : -1 < z.1.coord) (hlt : z.1.coord < 1)
    (m₀ : M) (n₀ : N) :
    let s : unitInterval := ⟨(z.1.coord + 1) / 2,
      by linarith [MetrizableJoin.neg_one_le_coord z.1],
      by linarith [MetrizableJoin.coord_le_one z.1]⟩
    ∃ hs : 0 < (s : ℝ), z.1.rightProj n₀ = (φ ⟨H (z.1.leftProj m₀, s), hH_pos _ s hs⟩).1 := by
  intro s; refine ⟨by dsimp [s]; linarith, ?_⟩
  rcases z with ⟨w, hw⟩; cases w with
  | left _ => simp only [MetrizableJoin.coord_left, lt_self_iff_false] at hlt
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hgt
  | mid m r n =>
      rw [mid_mem_mrozikAmbientSet_iff] at hw
      have hsr : s = mrozikJoinScale r := by ext; simp [s, MetrizableJoin.coord_mid]
      simp only [MetrizableJoin.rightProj_mid, MetrizableJoin.leftProj_mid, hsr]; exact hw

private noncomputable def mrozikRetractDeformUpperFun (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioc (0 : ℝ) 1) (t : unitInterval) :
    ↥((mrozikSubSet φ H hH_pos)ᶜ) := by classical
  exact if ht1 : (t : ℝ) = 1 then ⟨mrozikRight φ H hH_pos (φ m).1,
      by rw [mem_compl_iff, mrozikRight_mem_mrozikSubSet_iff]; exact (φ m).2⟩
  else ⟨mrozikCylinderInsert φ H hH_pos (m.1, ⟨(1 - t.1) * s.1,
      mul_pos (sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)) s.2.1,
      one_sub_mul_le_one t.2.1 s.2.1.le s.2.2⟩),
    mrozikCylinderInsert_mem_compl φ H hH_pos m _⟩

private lemma mrozikRetractDeformUpperFun_of_eq_one (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioc (0 : ℝ) 1) {t : unitInterval} (ht1 : (t : ℝ) = 1) :
    (mrozikRetractDeformUpperFun φ H hH_pos m s t : MrozikAmbientCylinder φ H hH_pos) =
      mrozikRight φ H hH_pos (φ m).1 := by
  classical
  exact congrArg Subtype.val (dite_eq_left ht1)

private lemma mrozikRetractDeformUpperFun_of_lt_one (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioc (0 : ℝ) 1) {t : unitInterval} (ht1 : (t : ℝ) < 1)
    (r : Ioc (0 : ℝ) 1) (hr : (r : ℝ) = (1 - t.1) * s.1) :
    (mrozikRetractDeformUpperFun φ H hH_pos m s t : MrozikAmbientCylinder φ H hH_pos) =
      mrozikCylinderInsert φ H hH_pos (m.1, r) := by classical
  dsimp only [mrozikRetractDeformUpperFun]; rw [congrArg Subtype.val (dite_eq_right ht1.ne)]
  exact congrArg (fun r' ↦ mrozikCylinderInsert φ H hH_pos (m.1, r')) (Subtype.ext hr.symm)

private lemma mrozikRetractDeformUpperFun_rightProj (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (m : ↥(Xᶜ)) (s : Ioc (0 : ℝ) 1) (t : unitInterval) (hlt : s.1 < 1 ∨ 0 < (t : ℝ))
    (n₀ : N) (τ : unitInterval) (hτ : (τ : ℝ) = (1 - t.1) * s.1) (hHτ : H (m.1, τ) ∉ X) :
    ((mrozikRetractDeformUpperFun φ H hH_pos m s t : MrozikAmbientCylinder φ H hH_pos) :
        MetrizableJoin M N).rightProj n₀ = (φ ⟨H (m.1, τ), hHτ⟩).1 := by
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · rw [mrozikRetractDeformUpperFun_of_eq_one φ H hH_pos m s ht1, coe_mrozikRight,
      MetrizableJoin.rightProj_right]
    refine congrArg (fun x : ↥(Xᶜ) ↦ (φ x).1) (Subtype.ext ?_)
    change m.1 = H (m.1, τ); rw [show τ = 0 from Subtype.ext (by simp [hτ, ht1]), hH₀]
  · have hprod_lt : (1 - t.1) * s.1 < 1 := hlt.elim
      (fun hs1 ↦ lt_of_le_of_lt (mul_le_of_le_one_left s.2.1.le (sub_le_self 1 t.2.1)) hs1)
      (fun ht0 ↦ lt_of_le_of_lt (mul_le_of_le_one_right (sub_nonneg.mpr t.2.2) s.2.2)
        (by linarith))
    let r : Ioc (0 : ℝ) 1 := ⟨(1 - t.1) * s.1, mul_pos (sub_pos.mpr ht1) s.2.1, hprod_lt.le⟩
    rw [mrozikRetractDeformUpperFun_of_lt_one φ H hH_pos m s ht1 r rfl,
      mrozikCylinderInsert_of_ne_one φ H hH_pos m.1 r hprod_lt.ne, coe_mrozikMid,
      MetrizableJoin.rightProj_mid]
    exact congrArg (fun x : ↥(Xᶜ) ↦ (φ x).1)
      (Subtype.ext (congrArg (fun u ↦ H (m.1, u)) (Subtype.ext hτ.symm)))

private noncomputable def mrozikRetractDeformFun (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (p : ↥((mrozikSubSet φ H hH_pos)ᶜ) × unitInterval) : ↥((mrozikSubSet φ H hH_pos)ᶜ) :=
  match hz : p.1.1.1 with
  | .right n => ⟨mrozikRight φ H hH_pos n, by
      have hp := p.1.2; rw [mem_compl_iff, mem_mrozikSubSet_iff, hz] at hp
      rw [mem_compl_iff, mrozikRight_mem_mrozikSubSet_iff]; exact hp⟩
  | .left m => mrozikRetractDeformUpperFun φ H hH_pos
      ⟨m, fun hm ↦ p.1.2 ((mem_mrozikSubSet_iff φ H hH_pos p.1.1).mpr (by rw [hz]; exact hm))⟩
      ⟨1, zero_lt_one, le_rfl⟩ p.2
  | .mid m r _ => mrozikRetractDeformUpperFun φ H hH_pos
      ⟨m, fun hm ↦ p.1.2 ((mem_mrozikSubSet_iff φ H hH_pos p.1.1).mpr (by rw [hz]; exact hm))⟩
      ⟨(mrozikJoinScale r : ℝ), mrozikJoinScale_pos r, (mrozikJoinScale_lt_one r).le⟩ p.2

private lemma mrozikRetractDeformFun_right (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {z : ↥((mrozikSubSet φ H hH_pos)ᶜ)} {n : N} (hz : z.1.1 = .right n) (t : unitInterval) :
    mrozikRetractDeformFun φ H hH_pos (z, t) = z := by
  rcases z with ⟨⟨w, hw⟩, hzc⟩; dsimp at hz; subst hz
  exact Subtype.ext (Subtype.ext (coe_mrozikRight φ H hH_pos n))

private lemma mrozikRetractDeformFun_eq_upper_of_neg_one_lt (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {z : ↥((mrozikSubSet φ H hH_pos)ᶜ)} (hz : -1 < z.1.1.coord) (m₀ : M)
    (hm : z.1.1.leftProj m₀ ∉ X) (t : unitInterval) :
    mrozikRetractDeformFun φ H hH_pos (z, t) =
      mrozikRetractDeformUpperFun φ H hH_pos ⟨z.1.1.leftProj m₀, hm⟩ (mrozikScale z.1.1 hz) t := by
  rcases z with ⟨⟨z₀, hz₀⟩, hz_c⟩; cases z₀ with
  | right _ => simp only [MetrizableJoin.coord_right, lt_self_iff_false] at hz
  | left m =>
      dsimp [mrozikRetractDeformFun]; congr 1
      · ext; exact (MetrizableJoin.leftProj_left m₀ m).symm
      · ext; rw [coe_mrozikScale, MetrizableJoin.coord_left]; norm_num
  | mid m r n =>
      dsimp [mrozikRetractDeformFun]; congr 1
      · ext; exact (MetrizableJoin.leftProj_mid m₀ m r n).symm
      · ext; rw [coe_mrozikScale, MetrizableJoin.coord_mid, coe_mrozikJoinScale]

private lemma mrozikRetractDeformFun_coord (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : ↥((mrozikSubSet φ H hH_pos)ᶜ)) (t : unitInterval) :
    ((mrozikRetractDeformFun φ H hH_pos (z, t) : MrozikAmbientCylinder φ H hH_pos) :
        MetrizableJoin M N).coord = 2 * ((1 - t.1) * ((z.1.1.coord + 1) / 2)) - 1 := by
  rcases eq_or_lt_of_le (MetrizableJoin.neg_one_le_coord z.1.1) with hc | hgt
  · obtain ⟨n, hn⟩ := right_of_mrozik_coord_eq_neg_one hc.symm
    rw [mrozikRetractDeformFun_right φ H hH_pos hn t, hn, MetrizableJoin.coord_right]; ring
  · obtain ⟨m₀⟩ := exists_mrozik_mem_of_neg_one_lt hgt
    let s := mrozikScale z.1.1 hgt
    rw [mrozikRetractDeformFun_eq_upper_of_neg_one_lt φ H hH_pos hgt m₀
      ((mrozikSubSet_leftProj_mem_iff hgt m₀).not.mpr z.2) t]
    rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · rw [mrozikRetractDeformUpperFun_of_eq_one φ H hH_pos _ _ ht1, coe_mrozikRight,
        MetrizableJoin.coord_right, ht1]; ring
    · rw [mrozikRetractDeformUpperFun_of_lt_one φ H hH_pos _ _ ht1 ⟨(1 - t.1) * s.1,
        mul_pos (sub_pos.mpr ht1) s.2.1, one_sub_mul_le_one t.2.1 s.2.1.le s.2.2⟩ rfl,
        coe_mrozikCylinderInsert_coord]; rfl

private lemma mrozikRetractDeformFun_zero (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : ↥((mrozikSubSet φ H hH_pos)ᶜ)) : mrozikRetractDeformFun φ H hH_pos (z, 0) = z := by
  rcases eq_or_lt_of_le (MetrizableJoin.neg_one_le_coord z.1.1) with hc | hgt
  · exact mrozikRetractDeformFun_right φ H hH_pos
      (right_of_mrozik_coord_eq_neg_one hc.symm).choose_spec 0
  · obtain ⟨m₀⟩ := exists_mrozik_mem_of_neg_one_lt hgt
    rw [mrozikRetractDeformFun_eq_upper_of_neg_one_lt φ H hH_pos hgt m₀
      ((mrozikSubSet_leftProj_mem_iff hgt m₀).not.mpr z.2) 0]; apply Subtype.ext
    rw [mrozikRetractDeformUpperFun_of_lt_one φ H hH_pos _ _ zero_lt_one
      (mrozikScale z.1.1 hgt) (by simp)]
    exact (eq_mrozikCylinderInsert_of_neg_one_lt_coord φ H hH_pos z.1 hgt m₀
      (mrozikScale z.1.1 hgt) rfl).symm

private lemma mrozikRetractDeformFun_one (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (z : ↥((mrozikSubSet φ H hH_pos)ᶜ)) :
    (mrozikRetractDeformFun φ H hH_pos (z, 1) : MrozikAmbientCylinder φ H hH_pos) =
      mrozikRight φ H hH_pos (mrozikRetractionFun φ H hH_pos z).1 := by
  rcases eq_or_lt_of_le (MetrizableJoin.neg_one_le_coord z.1.1) with hc | hgt
  · obtain ⟨n, hn⟩ := right_of_mrozik_coord_eq_neg_one hc.symm
    have hsub : z = ⟨mrozikRight φ H hH_pos n, by
        rw [mem_compl_iff, mrozikRight_mem_mrozikSubSet_iff]
        exact fun h ↦ z.2 ((mem_mrozikSubSet_iff φ H hH_pos z.1).mpr (by rw [hn]; exact h))⟩ :=
      Subtype.ext (Subtype.ext ((coe_mrozikRight φ H hH_pos n).trans hn.symm).symm)
    rw [mrozikRetractDeformFun_right φ H hH_pos hn 1, hsub, mrozikRetractionFun_right]
  · obtain ⟨m₀⟩ := exists_mrozik_mem_of_neg_one_lt hgt
    rw [mrozikRetractDeformFun_eq_upper_of_neg_one_lt φ H hH_pos hgt m₀
        ((mrozikSubSet_leftProj_mem_iff hgt m₀).not.mpr z.2) 1,
      mrozikRetractDeformUpperFun_of_eq_one φ H hH_pos _ _ rfl]
    exact congrArg (fun y : ↥(Yᶜ) ↦ mrozikRight φ H hH_pos y.1)
      (mrozikRetractionFun_eq_of_neg_one_lt_coord z hgt m₀).choose_spec.symm

private lemma extract_mrozik_mid_subseq [MetrizableSpace M] [CompactSpace M]
    {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)} (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (zSeq : ℕ → MrozikAmbientCylinder φ H hH_pos) (n₀ : N)
    (hmid : ∀ j, -1 < (zSeq j).1.coord ∧ (zSeq j).1.coord < 1)
    (hc_lim : Tendsto (fun j ↦ (zSeq j).1.coord) atTop (𝓝 (-1)))
    (hr_lim : Tendsto (fun j ↦ (zSeq j).1.rightProj n₀) atTop (𝓝 n₀)) :
    ∃ (m_def m₀ : M) (θ : ℕ → ℕ) (v : ℕ → ↥(Xᶜ)), StrictMono θ ∧
      Tendsto (fun j ↦ (zSeq (θ j)).1.leftProj m_def) atTop (𝓝 m₀) ∧
      Tendsto (fun j ↦ (v j : M)) atTop (𝓝 m₀) ∧ Tendsto (fun j ↦ (φ (v j) : N)) atTop (𝓝 n₀) := by
  let m_def : M := Classical.choice (exists_mrozik_mem_of_neg_one_lt (hmid 0).1)
  obtain ⟨m₀, _, θ, hθ, hm_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun j ↦ (zSeq j).1.leftProj m_def) (fun _ ↦ mem_univ _)
  let sSeq : ℕ → unitInterval := fun j ↦ ⟨((zSeq (θ j)).1.coord + 1) / 2,
    by linarith [(hmid (θ j)).1], by linarith [(hmid (θ j)).2]⟩
  have hs_lim : Tendsto sSeq atTop (𝓝 (0 : unitInterval)) := tendsto_subtype_rng.mpr <| by
    rw [Set.Icc.coe_zero]; simpa using ((hc_lim.comp hθ.tendsto_atTop).add_const 1).div_const 2
  refine ⟨m_def, m₀, θ, fun j ↦ ⟨H ((zSeq (θ j)).1.leftProj m_def, sSeq j), hH_pos _ (sSeq j)
      (mrozik_rightProj_mid_eq (zSeq (θ j)) (hmid (θ j)).1 (hmid (θ j)).2 m_def n₀).choose⟩,
    hθ, hm_lim, ?_, (hr_lim.comp hθ.tendsto_atTop).congr fun j ↦
      (mrozik_rightProj_mid_eq (zSeq (θ j)) (hmid (θ j)).1 (hmid (θ j)).2 m_def n₀).choose_spec⟩
  rw [← hH₀ m₀]; exact H.continuous.continuousAt.tendsto.comp (hm_lim.prodMk_nhds hs_lim)

private lemma tendsto_one_sub_mul_zero {φ : C(↥(Xᶜ), ↥(Yᶜ))} {H : C(M × unitInterval, M)}
    {hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X}
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} (t : ℕ → unitInterval)
    (hgt : ∀ j, -1 < (u j).1.1.coord) (hc_lim : Tendsto (fun j ↦ (u j).1.1.coord) atTop (𝓝 (-1))) :
    Tendsto (fun j ↦ (1 - (t j : ℝ)) * (((u j).1.1.coord + 1) / 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (by simpa using (hc_lim.add_const 1).div_const 2)
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (t j).2.2) (by linarith [hgt j]))]
  exact mul_le_of_le_one_left (by linarith [hgt j]) (sub_le_self 1 (t j).2.1)

private lemma tendsto_retractDeform_rightProj_seq (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (H : C(M × unitInterval, M)) (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {t : ℕ → unitInterval} {m_def m₀ : M}
    (hgt : ∀ j, -1 < (u j).1.1.coord) (hlt : ∀ j, (u j).1.1.coord < 1 ∨ 0 < (t j : ℝ))
    (hm_lim : Tendsto (fun j ↦ (u j).1.1.leftProj m_def) atTop (𝓝 m₀))
    (hprod : Tendsto (fun j ↦ (1 - (t j : ℝ)) * (((u j).1.1.coord + 1) / 2)) atTop (𝓝 0)) :
    ∃ v : ℕ → ↥(Xᶜ), Tendsto (fun j ↦ (v j : M)) atTop (𝓝 m₀) ∧ ∀ n₀ j,
      ((mrozikRetractDeformFun φ H hH_pos (u j, t j) : MrozikAmbientCylinder φ H hH_pos) :
        MetrizableJoin M N).rightProj n₀ = (φ (v j) : N) := by
  let τ : ℕ → unitInterval := fun j ↦ ⟨(1 - (t j : ℝ)) * (((u j).1.1.coord + 1) / 2),
    mul_nonneg (sub_nonneg.mpr (t j).2.2) (by linarith [hgt j]), one_sub_mul_le_one (t j).2.1
      (by linarith [hgt j]) (by linarith [MetrizableJoin.coord_le_one (u j).1.1])⟩
  have hHτ : ∀ j, H ((u j).1.1.leftProj m_def, τ j) ∉ X := fun j ↦ by
    rcases eq_or_lt_of_le (t j).2.2 with ht1 | ht1
    · rw [show τ j = 0 from Subtype.ext (by simp [τ, ht1]), hH₀]
      exact (mrozikSubSet_leftProj_mem_iff (hgt j) m_def).not.mpr (u j).2
    · exact hH_pos _ _ (mul_pos (sub_pos.mpr ht1) (by linarith [hgt j]))
  refine ⟨fun j ↦ ⟨H ((u j).1.1.leftProj m_def, τ j), hHτ j⟩, ?_, fun n₀ j ↦ ?_⟩
  · rw [← hH₀ m₀]; exact H.continuous.continuousAt.tendsto.comp
      (hm_lim.prodMk_nhds (tendsto_subtype_rng.mpr (by rw [Set.Icc.coe_zero]; exact hprod)))
  · rw [mrozikRetractDeformFun_eq_upper_of_neg_one_lt φ H hH_pos (hgt j) m_def
        ((mrozikSubSet_leftProj_mem_iff (hgt j) m_def).not.mpr (u j).2) (t j),
      mrozikRetractDeformUpperFun_rightProj φ H hH₀ hH_pos _ (mrozikScale (u j).1.1 (hgt j)) (t j)
        ((hlt j).elim (fun h ↦ Or.inl (by rw [coe_mrozikScale]; linarith)) Or.inr) n₀ (τ j) rfl
        (hHτ j)]

private lemma tendsto_retractDeform_of_insert [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {t : ℕ → unitInterval}
    {m_def m₀ : M} {r₀ : Ioc (0 : ℝ) 1} (hcoord : ∀ᶠ k in atTop, -1 < (u k).1.1.coord)
    (ht_lt : ∀ᶠ k in atTop, (t k : ℝ) < 1)
    (hm_lim : Tendsto (fun k ↦ (u k).1.1.leftProj m_def) atTop (𝓝 m₀))
    (hr_lim : Tendsto (fun k ↦ (1 - (t k : ℝ)) * (((u k).1.1.coord + 1) / 2)) atTop (𝓝 r₀.1)) :
    Tendsto (fun k ↦ (mrozikRetractDeformFun φ H hH_pos (u k, t k) :
        MrozikAmbientCylinder φ H hH_pos)) atTop
      (𝓝 (mrozikCylinderInsert φ H hH_pos (m₀, r₀))) := by classical
  let rSeq : ℕ → Ioc (0 : ℝ) 1 := fun k ↦ if hk : -1 < (u k).1.1.coord ∧ (t k : ℝ) < 1 then
      ⟨(1 - (t k : ℝ)) * (((u k).1.1.coord + 1) / 2),
        mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1]), one_sub_mul_le_one (t k).2.1
          (by linarith [hk.1]) (by linarith [MetrizableJoin.coord_le_one (u k).1.1])⟩
    else r₀
  have hr_eq : ∀ᶠ k in atTop, (rSeq k : ℝ) = (1 - (t k : ℝ)) * (((u k).1.1.coord + 1) / 2) :=
    (hcoord.and ht_lt).mono fun _ hk ↦ congrArg Subtype.val (dite_eq_left hk)
  refine ((continuous_mrozikCylinderInsert φ H hH_pos).continuousAt.tendsto.comp
    (hm_lim.prodMk_nhds (tendsto_subtype_rng.mpr (hr_lim.congr'
      (hr_eq.mono fun _ hk ↦ hk.symm))))).congr' ((hcoord.and ht_lt).mono fun k ⟨h1, h2⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mrozikRetractDeformFun_eq_upper_of_neg_one_lt φ H hH_pos h1 m_def
      ((mrozikSubSet_leftProj_mem_iff h1 m_def).not.mpr (u k).2) (t k),
    mrozikRetractDeformUpperFun_of_lt_one φ H hH_pos _ _ h2 (rSeq k)
      (congrArg Subtype.val (dite_eq_left ⟨h1, h2⟩))]

private lemma tendsto_retractDeform_of_right_subseq [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M)) (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (hφ : IsApproachingMap X Y φ)
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {t : ℕ → unitInterval} {m_def x₀ : M} (hx₀ : x₀ ∈ X)
    (hgt : ∀ j, -1 < (u j).1.1.coord) (hlt : ∀ j, (u j).1.1.coord < 1 ∨ 0 < (t j : ℝ))
    (hm_lim : Tendsto (fun j ↦ (u j).1.1.leftProj m_def) atTop (𝓝 x₀))
    (hprod : Tendsto (fun j ↦ (1 - (t j : ℝ)) * (((u j).1.1.coord + 1) / 2)) atTop (𝓝 0)) :
    ∃ y ∈ Y, ∃ η : ℕ → ℕ, StrictMono η ∧
      Tendsto (fun i ↦ (mrozikRetractDeformFun φ H hH_pos (u (η i), t (η i)) :
        MrozikAmbientCylinder φ H hH_pos)) atTop (𝓝 (mrozikRight φ H hH_pos y)) := by
  obtain ⟨v, hv_lim, hv_right⟩ :=
    tendsto_retractDeform_rightProj_seq φ H hH₀ hH_pos hgt hlt hm_lim hprod
  obtain ⟨y, hy, η, hη, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ v x₀ hx₀ hv_lim
  refine ⟨y, hy, η, hη, ?_⟩
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, coe_mrozikRight,
    MetrizableJoin.tendsto_right_iff_seq]
  exact ⟨by simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul
      (hprod.comp hη.tendsto_atTop)).sub (tendsto_const_nhds (x := (1 : ℝ)))).congr fun i ↦
      (mrozikRetractDeformFun_coord φ H hH_pos _ _).symm,
    hy_lim.congr fun i ↦ (hv_right y (η i)).symm⟩

private lemma tendsto_retractDeform_of_upper_cont [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M)) (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {t : ℕ → unitInterval}
    {z : ↥((mrozikSubSet φ H hH_pos)ᶜ)} {t₀ : unitInterval} (hc : -1 < z.1.1.coord)
    (hu_join : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 z.1.1))
    (ht_real : Tendsto (fun k ↦ (t k : ℝ)) atTop (𝓝 (t₀ : ℝ))) :
    Tendsto (fun k ↦ (mrozikRetractDeformFun φ H hH_pos (u k, t k) :
      MrozikAmbientCylinder φ H hH_pos)) atTop
      (𝓝 (mrozikRetractDeformFun φ H hH_pos (z, t₀) : MrozikAmbientCylinder φ H hH_pos)) := by
  obtain ⟨m₀⟩ := exists_mrozik_mem_of_neg_one_lt hc
  have hm : z.1.1.leftProj m₀ ∉ X := (mrozikSubSet_leftProj_mem_iff hc m₀).not.mpr z.2
  let s₀ := mrozikScale z.1.1 hc
  obtain ⟨hgt, hlt, hm_lim, hs_lim⟩ := mrozik_upper_tendsto_data hc m₀ hu_join ht_real
  rw [mrozikRetractDeformFun_eq_upper_of_neg_one_lt φ H hH_pos hc m₀ hm t₀]
  rcases eq_or_lt_of_le t₀.2.2 with ht1 | ht1
  · rw [mrozikRetractDeformUpperFun_of_eq_one φ H hH_pos _ _ ht1,
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff, coe_mrozikRight,
      MetrizableJoin.tendsto_right_iff_seq]
    have hprod : Tendsto (fun k ↦ (1 - (t k : ℝ)) * (((u k).1.1.coord + 1) / 2)) atTop (𝓝 0) := by
      simpa [ht1] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_real).mul hs_lim
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hgt.and (hlt (by rw [ht1]; linarith [MetrizableJoin.coord_le_one z.1.1])))
    refine ⟨by simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul hprod).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).congr fun k ↦
        (mrozikRetractDeformFun_coord φ H hH_pos (u k) (t k)).symm, ?_⟩
    rw [← tendsto_add_atTop_iff_nat K]
    obtain ⟨v, hv_lim, hv_right⟩ := tendsto_retractDeform_rightProj_seq φ H hH₀ hH_pos
      (u := fun j ↦ u (j + K)) (t := fun j ↦ t (j + K))
      (fun j ↦ (hK _ (Nat.le_add_left K j)).1) (fun j ↦ (hK _ (Nat.le_add_left K j)).2)
      (hm_lim.comp (tendsto_add_atTop_nat K)) (hprod.comp (tendsto_add_atTop_nat K))
    exact ((continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
      (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hv_lim :
        Tendsto v atTop (𝓝 ⟨z.1.1.leftProj m₀, hm⟩))).congr fun j ↦ (hv_right _ j).symm
  · let r₀ : Ioc (0 : ℝ) 1 := ⟨(1 - t₀.1) * s₀.1, mul_pos (sub_pos.mpr ht1) s₀.2.1,
      one_sub_mul_le_one t₀.2.1 s₀.2.1.le s₀.2.2⟩
    rw [mrozikRetractDeformUpperFun_of_lt_one φ H hH_pos _ _ ht1 r₀ rfl]
    exact tendsto_retractDeform_of_insert φ H hH_pos (r₀ := r₀) hgt
      (ht_real.eventually (Iio_mem_nhds ht1)) hm_lim
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_real).mul hs_lim)

private lemma continuous_mrozikRetractDeformFun [MetrizableSpace M] [MetrizableSpace N]
    [CompactSpace M] (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH₀ : ∀ m, H (m, 0) = m) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hφ : IsApproachingMap X Y φ) : Continuous (mrozikRetractDeformFun φ H hH_pos) := by
  refine SeqContinuous.continuous fun p ⟨z, t₀⟩ hp ↦ ?_
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]; rw [nhds_prod_eq, tendsto_prod_iff'] at hp
  let u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ) := fun k ↦ (p k).1
  let t : ℕ → unitInterval := fun k ↦ (p k).2
  have hu_join : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 z.1.1) :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp hp.1
  have ht_real : Tendsto (fun k ↦ (t k : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hp.2
  rcases eq_or_lt_of_le (MetrizableJoin.neg_one_le_coord z.1.1) with hc | hc
  · obtain ⟨n, hn⟩ := right_of_mrozik_coord_eq_neg_one hc.symm
    have hn_not : n ∉ Y := by
      have hz := z.2; rw [mem_compl_iff, mem_mrozikSubSet_iff, hn] at hz; exact hz
    rw [hn, MetrizableJoin.tendsto_right_iff_seq] at hu_join
    rw [mrozikRetractDeformFun_right φ H hH_pos hn t₀,
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff, hn, MetrizableJoin.tendsto_right_iff_seq]
    refine ⟨?_, ?_⟩
    · have hs0 : Tendsto (fun k ↦ ((u k).1.1.coord + 1) / 2) atTop (𝓝 0) := by
        simpa using (hu_join.1.add_const 1).div_const 2
      simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_real).mul hs0)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).congr fun k ↦
        (mrozikRetractDeformFun_coord φ H hH_pos (u k) (t k)).symm
    · by_contra hnot; rw [(nhds_basis_opens n).tendsto_right_iff] at hnot; push Not at hnot
      obtain ⟨U, ⟨hnU, hU_open⟩, hfreq⟩ := hnot
      have h_right_in : ∀ᶠ k in atTop, (u k).1.1.coord = -1 → ((mrozikRetractDeformFun φ H hH_pos
          (u k, t k) : MrozikAmbientCylinder φ H hH_pos) : MetrizableJoin M N).rightProj n ∈ U := by
        refine (hu_join.2.eventually (hU_open.mem_nhds hnU)).mono fun k hk hc' ↦ ?_
        rw [mrozikRetractDeformFun_right φ H hH_pos
          (right_of_mrozik_coord_eq_neg_one hc').choose_spec (t k)]; exact hk
      have h_freq_mid : ∃ᶠ k in atTop, ((mrozikRetractDeformFun φ H hH_pos (u k, t k) :
            MrozikAmbientCylinder φ H hH_pos) : MetrizableJoin M N).rightProj n ∉ U ∧
          -1 < (u k).1.1.coord ∧ (u k).1.1.coord < 1 :=
        (hfreq.and_eventually (h_right_in.and (hu_join.1.eventually (gt_mem_nhds
          (by norm_num : (-1 : ℝ) < 1))))).mono fun _ ⟨hkU, hk_imp, hk1⟩ ↦ ⟨hkU,
            lt_of_le_of_ne (MetrizableJoin.neg_one_le_coord _) (fun hc' ↦ hkU (hk_imp hc'.symm)),
            hk1⟩
      obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop h_freq_mid
      obtain ⟨m_def, m₀, θ, v, hθ, hm_lim, hv_lim, hv_n⟩ :=
        extract_mrozik_mid_subseq hH₀ hH_pos (fun j ↦ (u (ns j)).1) n (fun j ↦ (hbad j).2)
          (hu_join.1.comp hns.tendsto_atTop) (hu_join.2.comp hns.tendsto_atTop)
      have hm₀ : m₀ ∉ X := fun hm₀ ↦ by
        obtain ⟨y, hy, η, hη, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ v m₀ hm₀ hv_lim
        exact hn_not ((tendsto_nhds_unique (hv_n.comp hη.tendsto_atTop) hy_lim) ▸ hy)
      have hφ_m₀ : (φ ⟨m₀, hm₀⟩ : N) = n := tendsto_nhds_unique ((continuous_subtype_val.comp
        φ.continuous).continuousAt.tendsto.comp
        (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hv_lim)) hv_n
      obtain ⟨wSeq, hw_lim, hw_right⟩ := tendsto_retractDeform_rightProj_seq φ H hH₀ hH_pos
        (u := fun j ↦ u (ns (θ j))) (t := fun j ↦ t (ns (θ j))) (fun j ↦ (hbad (θ j)).2.1)
        (fun j ↦ Or.inl (hbad (θ j)).2.2) hm_lim (tendsto_one_sub_mul_zero
          (fun j ↦ t (ns (θ j))) (fun j ↦ (hbad (θ j)).2.1)
          (hu_join.1.comp (hns.comp hθ).tendsto_atTop))
      have hwφ : Tendsto (fun j ↦ (φ (wSeq j) : N)) atTop (𝓝 n) := by
        rw [← hφ_m₀]; exact (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
          (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hw_lim)
      obtain ⟨J, hJ⟩ := ((hwφ.congr fun j ↦ (hw_right n j).symm).eventually
        (hU_open.mem_nhds hnU)).exists
      exact (hbad (θ J)).1 hJ
  · exact tendsto_retractDeform_of_upper_cont φ H hH₀ hH_pos hc hu_join ht_real

private lemma tendsto_retractDeform_of_upper_appr [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M)) (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) (hφ : IsApproachingMap X Y φ)
    {u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)} {t : ℕ → unitInterval}
    {ns₀ : ℕ → ℕ} (hns₀ : StrictMono ns₀) {t₀ : unitInterval}
    (ht_real : Tendsto (fun k ↦ (t (ns₀ k) : ℝ)) atTop (𝓝 (t₀ : ℝ)))
    {z₀ : MrozikAmbientCylinder φ H hH_pos} (hz₀ : z₀ ∈ mrozikSubSet φ H hH_pos)
    (hc : -1 < z₀.1.coord) (hjoin : Tendsto (fun k ↦ (u (ns₀ k)).1.1) atTop (𝓝 z₀.1)) :
    ∃ z₁ ∈ mrozikSubSet φ H hH_pos, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k ↦ (mrozikRetractDeformFun φ H hH_pos (u (ns k), t (ns k)) :
        MrozikAmbientCylinder φ H hH_pos)) atTop (𝓝 z₁) := by
  obtain ⟨m₀⟩ := exists_mrozik_mem_of_neg_one_lt hc
  have hx : z₀.1.leftProj m₀ ∈ X := (mrozikSubSet_leftProj_mem_iff hc m₀).mpr hz₀
  let s₀ := mrozikScale z₀.1 hc
  obtain ⟨hgt, hlt, hm_lim, hs_lim⟩ := mrozik_upper_tendsto_data hc m₀ hjoin ht_real
  rcases eq_or_lt_of_le t₀.2.2 with ht1 | ht1
  · obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hgt.and (hlt (by rw [ht1]; linarith [MetrizableJoin.coord_le_one z₀.1])))
    let sh : ℕ → ℕ := fun j ↦ j + K; have hsh : StrictMono sh := strictMono_id.add_const K
    have hprod : Tendsto (fun j ↦ (1 - (t (ns₀ (sh j)) : ℝ)) *
        (((u (ns₀ (sh j))).1.1.coord + 1) / 2)) atTop (𝓝 0) := by
      simpa [ht1] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (ht_real.comp hsh.tendsto_atTop)).mul (hs_lim.comp hsh.tendsto_atTop)
    obtain ⟨y, hy, η, hη, hy_lim⟩ := tendsto_retractDeform_of_right_subseq φ H hH₀ hH_pos
      hφ hx (fun j ↦ (hK (sh j) (Nat.le_add_left K j)).1)
      (fun j ↦ (hK (sh j) (Nat.le_add_left K j)).2) (hm_lim.comp hsh.tendsto_atTop) hprod
    exact ⟨mrozikRight φ H hH_pos y, (mrozikRight_mem_mrozikSubSet_iff φ H hH_pos y).mpr hy,
      fun i ↦ ns₀ (sh (η i)), hns₀.comp (hsh.comp hη), hy_lim⟩
  · let r₀ : Ioc (0 : ℝ) 1 := ⟨(1 - t₀.1) * s₀.1, mul_pos (sub_pos.mpr ht1) s₀.2.1,
      one_sub_mul_le_one t₀.2.1 s₀.2.1.le s₀.2.2⟩
    refine ⟨mrozikCylinderInsert φ H hH_pos (_, r₀), ?_, ns₀, hns₀,
      tendsto_retractDeform_of_insert φ H hH_pos (r₀ := r₀) hgt
        (ht_real.eventually (Iio_mem_nhds ht1)) hm_lim
        (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_real).mul hs_lim)⟩
    by_cases hr1 : (r₀ : ℝ) = 1
    · rw [show r₀ = ⟨1, zero_lt_one, le_rfl⟩ from Subtype.ext hr1, mrozikCylinderInsert_one,
        mrozikLeft_mem_mrozikSubSet_iff]; exact hx
    · rw [mrozikCylinderInsert_of_ne_one φ H hH_pos _ r₀ hr1,
        mrozikMid_mem_mrozikSubSet_iff]; exact hx

private lemma approaching_mrozikRetractDeformFun [MetrizableSpace M] [MetrizableSpace N]
    [CompactSpace M] (φ : C(↥(Xᶜ), ↥(Yᶜ))) (H : C(M × unitInterval, M))
    (hH₀ : ∀ m, H (m, 0) = m) (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hφ : IsApproachingMap X Y φ)
    (u : ℕ → ↥((mrozikSubSet φ H hH_pos)ᶜ)) (t : ℕ → unitInterval)
    (z₀ : MrozikAmbientCylinder φ H hH_pos) (hz₀ : z₀ ∈ mrozikSubSet φ H hH_pos)
    (hu : Tendsto (fun k ↦ (u k : MrozikAmbientCylinder φ H hH_pos)) atTop (𝓝 z₀)) :
    ∃ z₁ ∈ mrozikSubSet φ H hH_pos, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k ↦ (mrozikRetractDeformFun φ H hH_pos (u (ns k), t (ns k)) :
        MrozikAmbientCylinder φ H hH_pos)) atTop (𝓝 z₁) := by
  obtain ⟨t₀, _, ns₀, hns₀, ht₀⟩ := isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (t k))
  have hjoin : Tendsto (fun k ↦ (u (ns₀ k)).1.1) atTop (𝓝 z₀.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hu.comp hns₀.tendsto_atTop)
  have ht_real : Tendsto (fun k ↦ (t (ns₀ k) : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht₀
  rcases eq_or_lt_of_le (MetrizableJoin.neg_one_le_coord z₀.1) with hc | hc
  · obtain ⟨y, hy_eq⟩ := right_of_mrozik_coord_eq_neg_one hc.symm
    have hy : y ∈ Y := by rwa [mem_mrozikSubSet_iff, hy_eq] at hz₀
    rw [hy_eq, MetrizableJoin.tendsto_right_iff_seq] at hjoin
    by_cases h_inf : ∃ᶠ k in atTop, (u (ns₀ k)).1.1.coord = -1
    · obtain ⟨ns₁, hns₁, hcoord_eq⟩ := extraction_of_frequently_atTop h_inf
      have heq : ∀ j, mrozikRetractDeformFun φ H hH_pos (u (ns₀ (ns₁ j)), t (ns₀ (ns₁ j))) =
          u (ns₀ (ns₁ j)) := fun j ↦ mrozikRetractDeformFun_right φ H hH_pos
        (right_of_mrozik_coord_eq_neg_one (hcoord_eq j)).choose_spec _
      refine ⟨mrozikRight φ H hH_pos y, (mrozikRight_mem_mrozikSubSet_iff φ H hH_pos y).mpr hy,
        fun j ↦ ns₀ (ns₁ j), hns₀.comp hns₁, ?_⟩
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, coe_mrozikRight,
        MetrizableJoin.tendsto_right_iff_seq]
      exact ⟨(hjoin.1.comp hns₁.tendsto_atTop).congr fun j ↦ by simp [heq j],
        (hjoin.2.comp hns₁.tendsto_atTop).congr fun j ↦ by simp [heq j]⟩
    · obtain ⟨K, hK⟩ := eventually_atTop.mp ((not_frequently.mp h_inf).and
        (hjoin.1.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 1))))
      have hmid_j : ∀ j, -1 < (u (ns₀ (j + K))).1.1.coord ∧ (u (ns₀ (j + K))).1.1.coord < 1 :=
        fun j ↦ ⟨lt_of_le_of_ne (MetrizableJoin.neg_one_le_coord _)
          (Ne.symm (hK (j + K) (Nat.le_add_left K j)).1), (hK (j + K) (Nat.le_add_left K j)).2⟩
      obtain ⟨m_def, m₀, θ, v, hθ, hm_lim, hv_lim, hv_y⟩ := extract_mrozik_mid_subseq hH₀ hH_pos
        (fun j ↦ (u (ns₀ (j + K))).1) y hmid_j (hjoin.1.comp (tendsto_add_atTop_nat K))
        (hjoin.2.comp (tendsto_add_atTop_nat K))
      have hm₀ : m₀ ∈ X := by
        by_contra hm₀
        have hv_phi : Tendsto (fun j ↦ (φ (v j) : N)) atTop (𝓝 (φ ⟨m₀, hm₀⟩ : N)) :=
          (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
            (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hv_lim)
        exact (φ ⟨m₀, hm₀⟩).2 ((tendsto_nhds_unique hv_phi hv_y) ▸ hy)
      obtain ⟨y', hy', η, hη, hy'_lim⟩ := tendsto_retractDeform_of_right_subseq φ H hH₀ hH_pos
        hφ hm₀ (fun j ↦ (hmid_j (θ j)).1) (fun j ↦ Or.inl (hmid_j (θ j)).2) hm_lim
        (tendsto_one_sub_mul_zero (fun j ↦ t (ns₀ (θ j + K))) (fun j ↦ (hmid_j (θ j)).1)
          ((hjoin.1.comp (tendsto_add_atTop_nat K)).comp hθ.tendsto_atTop))
      exact ⟨mrozikRight φ H hH_pos y', (mrozikRight_mem_mrozikSubSet_iff φ H hH_pos y').mpr hy',
        (fun j ↦ ns₀ (θ j + K)) ∘ η,
        (hns₀.comp (fun a b hab ↦ Nat.add_lt_add_right (hθ hab) K)).comp hη, hy'_lim⟩
  · exact tendsto_retractDeform_of_upper_appr φ H hH₀ hH_pos hφ hns₀ ht_real hz₀ hc hjoin

end DeformHelpers

/-- Approaching homotopy on `(mrozikApproachingObj φ w).compl` deforming the identity onto
`mrozikRetractionHom φ w ≫ mrozikInclCodHom φ w`. -/
noncomputable def mrozikRetractHomotopy {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    ApproachingHomotopy (ContinuousMap.id (mrozikApproachingObj φ w).compl)
      ((mrozikInclCodHom φ w).toContinuousMap.comp
        (mrozikRetractionHom φ w).toContinuousMap) :=
  ApproachingHomotopy.ofProd
    ⟨mrozikRetractDeformFun φ.toContinuousMap w.homotopy w.notMem_of_pos,
      continuous_mrozikRetractDeformFun φ.toContinuousMap w.homotopy w.apply_zero
        w.notMem_of_pos φ.approaching⟩
    (fun u t z₀ hz₀ hu ↦ approaching_mrozikRetractDeformFun φ.toContinuousMap w.homotopy
      w.apply_zero w.notMem_of_pos φ.approaching u t z₀ hz₀ hu)
    (fun z ↦ mrozikRetractDeformFun_zero φ.toContinuousMap w.homotopy w.notMem_of_pos z)
    (fun z ↦ Subtype.ext <| by
      let z' : ↥((mrozikSubSet φ.toContinuousMap w.homotopy w.notMem_of_pos)ᶜ) := z
      have h1 := mrozikRetractDeformFun_one φ.toContinuousMap w.homotopy w.notMem_of_pos z'
      have h2 := coe_mrozikInclCodHom φ w ((mrozikRetractionHom φ w) z)
      refine h1.trans ((congrArg (mrozikRight φ.toContinuousMap w.homotopy w.notMem_of_pos)
        ?_).symm.trans h2.symm)
      rw [mrozikRetractionHom_apply, coe_mrozikRetraction])

/-- Isomorphism in `ApproachingHomotopyCat` ($\mathrm{hMAppr}$) between
`(D(φ, w.homotopy), C(φ, w.homotopy))` and `B = (N, Y)` when `A.ambient` is compact. -/
@[expose] noncomputable def mrozikApproachingObj_iso_base {A B : ApproachingObj.{u}}
    [CompactSpace A.ambient] (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    toApproachingHomotopyCat.obj (mrozikApproachingObj φ w) ≅
      toApproachingHomotopyCat.obj B where
  hom := toApproachingHomotopyCat.map (mrozikRetractionHom φ w)
  inv := toApproachingHomotopyCat.map (mrozikInclCodHom φ w)
  hom_inv_id := by
    rw [← toApproachingHomotopyCat.map_comp, ← toApproachingHomotopyCat.map_id,
      toApproachingHomotopyCat_map_eq_iff, ApproachingObj.comp_toContinuousMap,
      ApproachingObj.id_toContinuousMap]
    exact (approachingHomotopic_iff _ _).mpr ⟨(mrozikRetractHomotopy φ w).symm⟩
  inv_hom_id := by
    rw [← toApproachingHomotopyCat.map_comp, mrozikInclCodHom_comp_mrozikRetractionHom,
      toApproachingHomotopyCat.map_id]

/-- Forward morphism of `mrozikApproachingObj_iso_base`. -/
@[simp] theorem mrozikApproachingObj_iso_base_hom {A B : ApproachingObj.{u}}
    [CompactSpace A.ambient] (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    (mrozikApproachingObj_iso_base φ w).hom =
      toApproachingHomotopyCat.map (mrozikRetractionHom φ w) := rfl

/-- Inverse morphism of `mrozikApproachingObj_iso_base`. -/
@[simp] theorem mrozikApproachingObj_iso_base_inv {A B : ApproachingObj.{u}}
    [CompactSpace A.ambient] (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    (mrozikApproachingObj_iso_base φ w).inv =
      toApproachingHomotopyCat.map (mrozikInclCodHom φ w) := rfl

end HomotopyMrozik

end Papers.arxiv_2311_11624

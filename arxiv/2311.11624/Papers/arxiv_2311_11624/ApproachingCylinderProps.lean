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

public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.ApproachingCylinderGluing
public import Papers.arxiv_2311_11624.FineShape

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Deformation Negligibility of the Approaching Cylinder (Proposition 6.3(2))

Formalization of Proposition 6.3(2) and the unrescaled homotopy
non-additivity counterexample of Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left
fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex:1634-1636, 1668-1716`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `isClosed_fineShapeSub`: $FC(\phi, H)$ is closed in $AC(\phi, H)$ when $Y$ is closed.
- `pushCylinderHomotopy` and `isDeformationNegligible_fineShapeSub` (**Proposition 6.3(2a)**).
- `pushCylinder_not_additive`: the unrescaled homotopy `F` fails additivity even when both `H`
  and `G` are additive.
- `isAdditiveDeformationNegligible_fineShapeSub` (**Proposition 6.3(2b)**): speed-2 rescaled
  pushing homotopy yields additive deformation negligibility of $FC(\phi, H)$.

Proposition 6.3(3)–(4) (`approachingCylinderObj`, `approachingCylinderHomeomorphCompl`,
`approachingCylinderIso`, `isAbsoluteRetract_approachingCylinder`, `fineShapeCylinderIso`) are
formalized in `Papers.arxiv_2311_11624.ApproachingCylinderIso`.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u v

/-! ### 1. Closedness and (Additive) Deformation Negligibility of $FC(\phi, H)$ (Prop. 6.3(2)) -/

section Prop62Part2

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

/-- Proposition 6.3(2a): $FC(\phi, H)$ is closed in $AC(\phi, H)$ whenever `M` and `N` are
metrizable and `Y` is closed in `N`. -/
theorem isClosed_fineShapeSub [MetrizableSpace M] [MetrizableSpace N] (hY : IsClosed Y) :
    IsClosed (fineShapeSub φ w) := by
  refine IsSeqClosed.isClosed fun u z hu hzu ↦ ?_
  have huz := ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp hzu
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, (⟨hm, _⟩ | ⟨hx, _⟩), h⟩
  · rw [h] at huz
    have hseq := MetrizableJoin.tendsto_left_iff_seq.mp huz
    have hpos : ∀ᶠ k in atTop, 0 < (u k).toJoin.coord := hseq.1 (Ioi_mem_nhds zero_lt_one)
    have hx_mem : ∀ᶠ k in atTop, (u k).toJoin.leftProj m ∈ X := by
      filter_upwards [hpos] with k hk
      rcases (mem_fineShapeSub_iff φ w).mp (hu k) with
        ⟨x, hx, h1⟩ | ⟨_, _, h1⟩ | ⟨x, _, h1⟩ | ⟨x, _, _, h1⟩
      · rw [h1, MetrizableJoin.leftProj_left]; exact hx
      · exfalso; rw [h1, MetrizableJoin.coord_right] at hk; linarith
      · rw [h1, MetrizableJoin.leftProj_mid]; exact x.2
      · rw [h1, MetrizableJoin.leftProj_mid]; exact x.2
    exact (mem_fineShapeSub_of_toJoin_left φ w h).mpr (w.isClosed.mem_of_tendsto hseq.2 hx_mem)
  · rw [h] at huz
    have hseq := MetrizableJoin.tendsto_right_iff_seq.mp huz
    have hneg : ∀ᶠ k in atTop, (u k).toJoin.coord < 0 :=
      hseq.1 (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    have hy_mem : ∀ᶠ k in atTop, (u k).toJoin.rightProj n ∈ Y := by
      filter_upwards [hneg] with k hk
      rcases (mem_fineShapeSub_iff φ w).mp (hu k) with
        ⟨_, _, h1⟩ | ⟨y, hy, h1⟩ | ⟨_, s', h1⟩ | ⟨_, _, y, h1⟩
      · exfalso; rw [h1, MetrizableJoin.coord_left] at hk; linarith
      · rw [h1, MetrizableJoin.rightProj_right]; exact hy
      · exfalso; rw [h1, MetrizableJoin.coord_mid] at hk
        have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s').1 := (mem_Ioo.mp s'.2).1
        linarith
      · rw [h1, MetrizableJoin.rightProj_mid]; exact y.2
    exact (mem_fineShapeSub_of_toJoin_right φ w h).mpr (hY.mem_of_tendsto hseq.2 hy_mem)
  · rw [h] at huz
    have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp huz
    have hIoo : ∀ᶠ k in atTop, (u k).toJoin.coord ∈ Set.Ioo (-1 : ℝ) 1 :=
      hseq.1 (isOpen_Ioo.mem_nhds (iooPosToIoo (by norm_num) le_rfl s).2)
    have hx_mem : ∀ᶠ k in atTop, (u k).toJoin.leftProj m ∈ X := by
      filter_upwards [hIoo] with k hk
      rcases (mem_fineShapeSub_iff φ w).mp (hu k) with
        ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨x, _, h1⟩ | ⟨x, _, _, h1⟩
      · exfalso; rw [h1, MetrizableJoin.coord_left] at hk; linarith [hk.2]
      · exfalso; rw [h1, MetrizableJoin.coord_right] at hk; linarith [hk.1]
      · rw [h1, MetrizableJoin.leftProj_mid]; exact x.2
      · rw [h1, MetrizableJoin.leftProj_mid]; exact x.2
    exact (mem_fineShapeSub_of_toJoin_mid φ w h).mpr (w.isClosed.mem_of_tendsto hseq.2.1 hx_mem)
  · exfalso
    rw [h] at huz
    have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp huz
    have hIoo : ∀ᶠ k in atTop, (u k).toJoin.coord ∈ Set.Ioo (-1 : ℝ) 1 :=
      hseq.1 (isOpen_Ioo.mem_nhds (iocNegToIoo s).2)
    have hx_mem : ∀ᶠ k in atTop, (u k).toJoin.leftProj m ∈ X := by
      filter_upwards [hIoo] with k hk
      rcases (mem_fineShapeSub_iff φ w).mp (hu k) with
        ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨x, _, h1⟩ | ⟨x, _, _, h1⟩
      · exfalso; rw [h1, MetrizableJoin.coord_left] at hk; linarith [hk.2]
      · exfalso; rw [h1, MetrizableJoin.coord_right] at hk; linarith [hk.1]
      · rw [h1, MetrizableJoin.leftProj_mid]; exact x.2
      · rw [h1, MetrizableJoin.leftProj_mid]; exact x.2
    exact hm (w.isClosed.mem_of_tendsto hseq.2.1 hx_mem)
  · exact (mem_fineShapeSub_of_toJoin_mid φ w h).mpr hx

private lemma homotopy_add_apply (m : M) (s t : unitInterval) :
    w.homotopy (w.homotopy (m, t), s) = w.homotopy (m,
      ⟨min ((s : ℝ) + t) 1, le_min (add_nonneg s.2.1 t.2.1) zero_le_one, min_le_right _ _⟩) :=
  (isAdditiveHomotopy_iff w.homotopy).mp w.additive m s t

private noncomputable def scaleTime (c : ℝ) (hc : 1 ≤ c) (t : unitInterval) : unitInterval :=
  ⟨min (c * t.1) 1, le_min (mul_nonneg (zero_le_one.trans hc) t.2.1) zero_le_one, min_le_right _ _⟩

private lemma coe_scaleTime (c : ℝ) (hc : 1 ≤ c) (t : unitInterval) :
    (scaleTime c hc t : ℝ) = min (c * t.1) 1 := rfl

private lemma scaleTime_zero (c : ℝ) (hc : 1 ≤ c) : scaleTime c hc 0 = 0 :=
  Subtype.ext (by simp [scaleTime])

private lemma scaleTime_pos (c : ℝ) (hc : 1 ≤ c) {t : unitInterval} (ht : 0 < (t : ℝ)) :
    0 < (scaleTime c hc t : ℝ) :=
  lt_min (mul_pos (lt_of_lt_of_le zero_lt_one hc) ht) zero_lt_one

private lemma scaleTime_one_eq (t : unitInterval) : scaleTime 1 le_rfl t = t :=
  Subtype.ext (by simp [scaleTime, t.2.2])

private lemma min_min_add_eq {a b : ℝ} (hb : 0 ≤ b) :
    min (min a 1 + b) 1 = min (a + b) 1 := by
  rcases le_total a 1 with ha1 | ha1
  · rw [min_eq_left ha1]
  · rw [min_eq_right ha1, min_eq_right (by linarith), min_eq_right (by linarith)]

private lemma min_add_min_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (min a 1 + min b 1) 1 = min (a + b) 1 := by
  rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
  · rw [min_eq_left ha1, min_eq_left hb1]
  · rw [min_eq_left ha1, min_eq_right hb1, min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right ha1, min_eq_left hb1, min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right ha1, min_eq_right hb1, min_eq_right (by linarith), min_eq_right (by linarith)]

private lemma min_scaleTime_add (c : ℝ) (hc : 1 ≤ c) (s t : unitInterval) :
    min ((scaleTime c hc s : ℝ) + (scaleTime c hc t : ℝ)) 1 =
      (scaleTime c hc ⟨min ((s : ℝ) + t) 1,
        le_min (add_nonneg s.2.1 t.2.1) zero_le_one, min_le_right _ _⟩ : ℝ) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  simp only [coe_scaleTime]
  rw [min_add_min_eq (mul_nonneg hc0 s.2.1) (mul_nonneg hc0 t.2.1)]
  rcases le_total (s.1 + t.1) 1 with hst | hst
  · rw [min_eq_left hst, mul_add]
  · rw [min_eq_right hst, mul_one, min_eq_right hc, min_eq_right]
    rw [← mul_add]; exact le_trans (le_mul_of_one_le_left zero_le_one hc)
      (mul_le_mul_of_nonneg_left hst hc0)

private noncomputable def scaledPushUpperFun (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m : M) (s : Set.Ioc (0 : ℝ) 1) (t : unitInterval) : ApproachingCylinder φ w := by
  classical
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  exact if hts : c * (t : ℝ) < s.1 then
    mkUpperAC φ w (w.homotopy (m, scaleTime c hc t))
      ⟨s.1 - c * t.1, sub_pos.mpr hts, by linarith [(mem_Ioc.mp s.2).2, mul_nonneg hc0 t.2.1]⟩
  else
    let tms : unitInterval := ⟨min (c * t.1 - s.1) 1,
      le_min (sub_nonneg.mpr (le_of_not_gt hts)) zero_le_one, min_le_right _ _⟩
    let Hm : M := w.homotopy (m, iocPosToIcc s)
    have hHm : Hm ∈ Xᶜ := w.notMem_of_pos m _ (mem_Ioc.mp s.2).1
    mkLowerAC φ w (w.homotopy (Hm, tms)) ⟨0, by norm_num, le_rfl⟩
      (G ((φ ⟨Hm, hHm⟩).1, tms)) (by
        by_cases h0 : (tms : ℝ) = 0
        · have h0' : tms = 0 := Subtype.ext h0
          rw [h0', w.apply_zero, hG0]
          exact Or.inl ⟨hHm, (φ ⟨Hm, hHm⟩).2⟩
        · have hpos : 0 < (tms : ℝ) := lt_of_le_of_ne tms.2.1 (Ne.symm h0)
          exact Or.inl ⟨w.notMem_of_pos Hm tms hpos, hGpos _ tms hpos⟩)

private lemma scaledPushUpperFun_of_lt (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {m : M} {s : Set.Ioc (0 : ℝ) 1} {t : unitInterval} (hts : c * (t : ℝ) < s.1) :
    scaledPushUpperFun φ w c hc G hG0 hGpos m s t =
      mkUpperAC φ w (w.homotopy (m, scaleTime c hc t))
        ⟨s.1 - c * t.1, sub_pos.mpr hts,
          by linarith [(mem_Ioc.mp s.2).2, mul_nonneg (zero_le_one.trans hc) t.2.1]⟩ := by
  classical
  exact dite_eq_left hts

private lemma scaledPushUpperFun_of_le (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {m : M} {s : Set.Ioc (0 : ℝ) 1} {t : unitInterval} (hst : s.1 ≤ c * (t : ℝ)) :
    (scaledPushUpperFun φ w c hc G hG0 hGpos m s t).toJoin = MetrizableJoin.mid
      (w.homotopy (m, scaleTime c hc t)) (iocNegToIoo ⟨0, by norm_num, le_rfl⟩)
      (G ((φ ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩).1,
        ⟨min (c * t.1 - s.1) 1, le_min (sub_nonneg.mpr hst) zero_le_one, min_le_right _ _⟩)) := by
  classical
  have hnot : ¬ c * (t : ℝ) < s.1 := not_lt_of_ge hst
  dsimp [scaledPushUpperFun]
  rw [dite_eq_right hnot, toJoin_mkLowerAC]
  have hadd : w.homotopy (w.homotopy (m, iocPosToIcc s),
      ⟨min (c * t.1 - s.1) 1, le_min (sub_nonneg.mpr hst) zero_le_one, min_le_right _ _⟩) =
      w.homotopy (m, scaleTime c hc t) := by
    rw [homotopy_add_apply]; congr 2; ext
    · simp only [coe_iocPosToIcc, coe_scaleTime]
      rw [min_min_add_eq (mem_Ioc.mp s.2).1.le, sub_add_cancel]
  rw [hadd]

private lemma scaledPushUpperFun_toJoin_coord_of_lt (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {m : M} {s : Set.Ioc (0 : ℝ) 1} {t : unitInterval} (hts : c * (t : ℝ) < s.1) :
    (scaledPushUpperFun φ w c hc G hG0 hGpos m s t).toJoin.coord = s.1 - c * t.1 := by
  rw [scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hts, toJoin_mkUpperAC_coord]

private lemma scaledPushUpperFun_toJoin_leftProj (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m m₀ : M) (s : Set.Ioc (0 : ℝ) 1) (t : unitInterval) :
    (scaledPushUpperFun φ w c hc G hG0 hGpos m s t).toJoin.leftProj m₀ =
      w.homotopy (m, scaleTime c hc t) := by
  by_cases hts : c * (t : ℝ) < s.1
  · rw [scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hts, toJoin_mkUpperAC_leftProj]
  · rw [scaledPushUpperFun_of_le φ w c hc G hG0 hGpos (le_of_not_gt hts),
      MetrizableJoin.leftProj_mid]

private lemma scaledPushUpperFun_toJoin_rightProj_of_lt (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m : M) (s : Set.Ioc (0 : ℝ) 1) {t : unitInterval} (hts : c * (t : ℝ) < s.1)
    (hnot : ¬ (s.1 = 1 ∧ t.1 = 0)) (n₀ : N) :
    (scaledPushUpperFun φ w c hc G hG0 hGpos m s t).toJoin.rightProj n₀ =
      (φ ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩).1 := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hlt1 : s.1 - c * t.1 < 1 := by
    by_contra hge
    push Not at hge
    have hct0 : c * t.1 = 0 := by linarith [(mem_Ioc.mp s.2).2, mul_nonneg hc0 t.2.1]
    have ht0 : t.1 = 0 := (mul_eq_zero.mp hct0).resolve_left hc_pos.ne'
    exact hnot ⟨le_antisymm (mem_Ioc.mp s.2).2 (by linarith [mul_nonneg hc0 t.2.1]), ht0⟩
  rw [scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hts, toJoin_mkUpperAC_of_lt φ w _ hlt1,
    MetrizableJoin.rightProj_mid]
  have hct_lt1 : c * t.1 < 1 := lt_of_lt_of_le hts (mem_Ioc.mp s.2).2
  have hadd : w.homotopy (w.homotopy (m, scaleTime c hc t), iocPosToIcc
      ⟨s.1 - c * t.1, sub_pos.mpr hts, by linarith [(mem_Ioc.mp s.2).2, mul_nonneg hc0 t.2.1]⟩) =
      w.homotopy (m, iocPosToIcc s) := by
    rw [homotopy_add_apply]; congr 2; ext
    · simp only [coe_iocPosToIcc, coe_scaleTime]
      rw [min_eq_left hct_lt1.le, sub_add_cancel, min_eq_left (mem_Ioc.mp s.2).2]
  have hsub : (⟨w.homotopy (w.homotopy (m, scaleTime c hc t), iocPosToIcc
      ⟨s.1 - c * t.1, sub_pos.mpr hts, by linarith [(mem_Ioc.mp s.2).2, mul_nonneg hc0 t.2.1]⟩),
      w.notMem_of_pos _ _ (sub_pos.mpr hts)⟩ : ↥(Xᶜ)) =
      ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩ :=
    Subtype.ext hadd
  exact congrArg (fun x : ↥(Xᶜ) ↦ (φ x).1) hsub

private lemma scaledPushUpperFun_toJoin_rightProj_of_le (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m : M) (s : Set.Ioc (0 : ℝ) 1) {t : unitInterval} (hst : s.1 ≤ c * (t : ℝ)) (n₀ : N) :
    (scaledPushUpperFun φ w c hc G hG0 hGpos m s t).toJoin.rightProj n₀ =
      G ((φ ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩).1,
        ⟨min (c * t.1 - s.1) 1, le_min (sub_nonneg.mpr hst) zero_le_one, min_le_right _ _⟩) := by
  rw [scaledPushUpperFun_of_le φ w c hc G hG0 hGpos hst, MetrizableJoin.rightProj_mid]

private noncomputable def scaledPushLowerFun (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (z : ApproachingCylinder φ w) (t : unitInterval) : ApproachingCylinder φ w :=
  match hz : z.toJoin with
  | MetrizableJoin.right n =>
    ⟨MetrizableJoin.right (G (n, scaleTime c hc t)),
      (mem_approachingCylinderSet_iff φ w).mpr (Or.inr (Or.inl ⟨G (n, scaleTime c hc t), rfl⟩))⟩
  | MetrizableJoin.left m =>
    scaledPushUpperFun φ w c hc G hG0 hGpos m ⟨1, zero_lt_one, le_rfl⟩ t
  | MetrizableJoin.mid m s n =>
    if hs : s.1 ≤ 0 then
      let s' : Set.Ioc (-1 : ℝ) 0 := ⟨s.1, (mem_Ioo.mp s.2).1, hs⟩
      let u := scaleTime c hc t
      let hmn : (w.homotopy (m, u) ∈ Xᶜ ∧ G (n, u) ∈ Yᶜ) ∨
          (w.homotopy (m, u) ∈ X ∧ G (n, u) ∈ Y) := by
        rcases (mem_approachingCylinderSet_iff φ w).mp (hz ▸ z.toJoin_mem) with
          ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, s0, h1⟩ | ⟨m0, _, n0, hmn0, h1⟩
        · exact False.elim (MetrizableJoin.left_ne_mid _ _ _ _ h1.symm)
        · exact False.elim (MetrizableJoin.right_ne_mid _ _ _ _ h1.symm)
        · exfalso; have hs' := congrArg Subtype.val (MetrizableJoin.mid_inj.mp h1).2.1
          have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s0).1 := (mem_Ioo.mp s0.2).1
          linarith
        · obtain ⟨rfl, _, rfl⟩ := MetrizableJoin.mid_inj.mp h1
          by_cases ht : (u : ℝ) = 0
          · have ht0 : u = 0 := Subtype.ext ht; rw [ht0, w.apply_zero, hG0]; exact hmn0
          · have ht_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm ht)
            exact Or.inl ⟨w.notMem_of_pos m u ht_pos, hGpos n u ht_pos⟩
      mkLowerAC φ w (w.homotopy (m, u)) s' (G (n, u)) hmn
    else
      scaledPushUpperFun φ w c hc G hG0 hGpos m ⟨s.1, lt_of_not_ge hs, (mem_Ioo.mp s.2).2.le⟩ t

private lemma scaledPushLowerFun_of_right (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} {n : N} (h : z.toJoin = MetrizableJoin.right n)
    (t : unitInterval) :
    (scaledPushLowerFun φ w c hc G hG0 hGpos z t).toJoin =
      MetrizableJoin.right (G (n, scaleTime c hc t)) :=
  ((ApproachingCylinder.ext h : z = ⟨MetrizableJoin.right n, h ▸ z.toJoin_mem⟩) ▸ rfl)

private lemma scaledPushLowerFun_of_left (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} {m : M} (h : z.toJoin = MetrizableJoin.left m)
    (t : unitInterval) :
    scaledPushLowerFun φ w c hc G hG0 hGpos z t =
      scaledPushUpperFun φ w c hc G hG0 hGpos m ⟨1, zero_lt_one, le_rfl⟩ t :=
  ((ApproachingCylinder.ext h : z = ⟨MetrizableJoin.left m, h ▸ z.toJoin_mem⟩) ▸ rfl)

private lemma scaledPushLowerFun_of_mid_le (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} {m : M} {s : Set.Ioo (-1 : ℝ) 1} {n : N}
    (h : z.toJoin = MetrizableJoin.mid m s n) (hs : s.1 ≤ 0) (t : unitInterval) :
    (scaledPushLowerFun φ w c hc G hG0 hGpos z t).toJoin =
      MetrizableJoin.mid (w.homotopy (m, scaleTime c hc t)) s (G (n, scaleTime c hc t)) := by
  have hz' : z = ⟨MetrizableJoin.mid m s n, h ▸ z.toJoin_mem⟩ := ApproachingCylinder.ext h
  rw [hz']
  change (if hs' : s.1 ≤ 0 then mkLowerAC φ w (w.homotopy (m, scaleTime c hc t))
      ⟨s.1, (mem_Ioo.mp s.2).1, hs'⟩ (G (n, scaleTime c hc t)) _
    else scaledPushUpperFun φ w c hc G hG0 hGpos m
      ⟨s.1, lt_of_not_ge hs', (mem_Ioo.mp s.2).2.le⟩ t).toJoin = _
  rw [dite_eq_left hs, toJoin_mkLowerAC]; rfl

private lemma scaledPushLowerFun_of_mid_pos (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} {m : M} {s : Set.Ioo (-1 : ℝ) 1} {n : N}
    (h : z.toJoin = MetrizableJoin.mid m s n) (hs : 0 < s.1) (t : unitInterval) :
    scaledPushLowerFun φ w c hc G hG0 hGpos z t =
      scaledPushUpperFun φ w c hc G hG0 hGpos m ⟨s.1, hs, (mem_Ioo.mp s.2).2.le⟩ t := by
  have hz' : z = ⟨MetrizableJoin.mid m s n, h ▸ z.toJoin_mem⟩ := ApproachingCylinder.ext h
  rw [hz']
  change (if hs' : s.1 ≤ 0 then mkLowerAC φ w (w.homotopy (m, scaleTime c hc t))
      ⟨s.1, (mem_Ioo.mp s.2).1, hs'⟩ (G (n, scaleTime c hc t)) _
    else scaledPushUpperFun φ w c hc G hG0 hGpos m
      ⟨s.1, lt_of_not_ge hs', (mem_Ioo.mp s.2).2.le⟩ t) = _
  rw [dite_eq_right (not_le_of_gt hs)]

private noncomputable def scaledPushCylinderFun (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (p : ApproachingCylinder φ w × unitInterval) : ApproachingCylinder φ w :=
  scaledPushLowerFun φ w c hc G hG0 hGpos p.1 p.2

private lemma scaledPushCylinderFun_mkUpperAC (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m : M) (s : Set.Ioc (0 : ℝ) 1) (t : unitInterval) :
    scaledPushCylinderFun φ w c hc G hG0 hGpos (mkUpperAC φ w m s, t) =
      scaledPushUpperFun φ w c hc G hG0 hGpos m s t := by
  by_cases hs1 : s.1 = 1
  · have hs_eq : s = ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext hs1
    rw [hs_eq]
    exact scaledPushLowerFun_of_left φ w c hc G hG0 hGpos (toJoin_mkUpperAC_one φ w m) t
  · have hlt : s.1 < 1 := lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs1
    have hpos : 0 < (iooPosToIoo (by norm_num) le_rfl
        ⟨s.1, (mem_Ioc.mp s.2).1, hlt⟩).1 := (mem_Ioc.mp s.2).1
    have h := scaledPushLowerFun_of_mid_pos φ w c hc G hG0 hGpos
      (toJoin_mkUpperAC_of_lt φ w m hlt) hpos t
    rw [show (⟨(iooPosToIoo (by norm_num) le_rfl ⟨s.1, (mem_Ioc.mp s.2).1, hlt⟩).1,
        hpos, (mem_Ioc.mp s.2).2⟩ : Set.Ioc (0 : ℝ) 1) = s from Subtype.ext rfl] at h
    exact h

private lemma scaledPushCylinderFun_mkLowerAC (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m : M) (s : Set.Ioc (-1 : ℝ) 0) (n : N)
    (hmn : (m ∈ Xᶜ ∧ n ∈ Yᶜ) ∨ (m ∈ X ∧ n ∈ Y)) (t : unitInterval) :
    (scaledPushCylinderFun φ w c hc G hG0 hGpos (mkLowerAC φ w m s n hmn, t)).toJoin =
      MetrizableJoin.mid (w.homotopy (m, scaleTime c hc t)) (iocNegToIoo s)
        (G (n, scaleTime c hc t)) :=
  scaledPushLowerFun_of_mid_le φ w c hc G hG0 hGpos
    (toJoin_mkLowerAC φ w m s n hmn) (mem_Ioc.mp s.2).2 t

private lemma scaledPushCylinderFun_right (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N))
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} {n : N} (hz_eq : z.toJoin = MetrizableJoin.right n)
    (t : unitInterval) :
    (scaledPushCylinderFun φ w c hc G hG0 hGpos (z, t)).toJoin =
      MetrizableJoin.right (G (n, scaleTime c hc t)) :=
  scaledPushLowerFun_of_right φ w c hc G hG0 hGpos hz_eq t

private lemma scaledPushCylinderFun_apply_zero (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (z : ApproachingCylinder φ w) :
    scaledPushCylinderFun φ w c hc G hG0 hGpos (z, 0) = z := by
  have hcz0 : c * ((0 : unitInterval) : ℝ) = 0 := by simp
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · have hze : z = mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩ :=
      ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h])
    rw [hze, scaledPushCylinderFun_mkUpperAC,
      scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos (by rw [hcz0]; exact zero_lt_one)]
    apply ApproachingCylinder.ext
    rw [scaleTime_zero, w.apply_zero]; congr 2; exact Subtype.ext (by simp)
  · apply ApproachingCylinder.ext
    rw [scaledPushCylinderFun_right φ w c hc G hG0 hGpos h, scaleTime_zero, hG0, h]
  · let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩
    have hze : z = mkUpperAC φ w m s' := ApproachingCylinder.ext
      (by rw [toJoin_mkUpperAC_of_lt φ w m (mem_Ioo.mp s.2).2, h]; rfl)
    rw [hze, scaledPushCylinderFun_mkUpperAC,
      scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos (by rw [hcz0]; exact (mem_Ioo.mp s.2).1)]
    apply ApproachingCylinder.ext
    rw [scaleTime_zero, w.apply_zero]; congr 2; exact Subtype.ext (by simp)
  · have hze : z = mkLowerAC φ w m s n hmn := ApproachingCylinder.ext (by rw [toJoin_mkLowerAC, h])
    apply ApproachingCylinder.ext
    rw [hze, scaledPushCylinderFun_mkLowerAC, scaleTime_zero, w.apply_zero, hG0, toJoin_mkLowerAC]

private lemma scaledPushCylinderFun_notMem_of_pos (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (z : ApproachingCylinder φ w) (t : unitInterval) (ht : 0 < (t : ℝ)) :
    scaledPushCylinderFun φ w c hc G hG0 hGpos (z, t) ∉ fineShapeSub φ w := by
  have hut : 0 < (scaleTime c hc t : ℝ) := scaleTime_pos c hc ht
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · have hze : z = mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩ :=
      ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h])
    rw [hze, scaledPushCylinderFun_mkUpperAC]
    by_cases hts : c * (t : ℝ) < 1
    · rw [scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hts, mkUpperAC_mem_fineShapeSub_iff]
      exact w.notMem_of_pos m _ hut
    · have hle : (1 : ℝ) ≤ c * t.1 := le_of_not_gt hts
      intro hmem
      have hjoin := scaledPushUpperFun_of_le φ w c hc G hG0 hGpos
        (m := m) (s := ⟨1, zero_lt_one, le_rfl⟩) hle
      rw [mem_fineShapeSub_of_toJoin_mid φ w hjoin] at hmem
      exact w.notMem_of_pos m _ hut hmem
  · intro hmem
    have hjoin := scaledPushCylinderFun_right φ w c hc G hG0 hGpos h t
    rw [mem_fineShapeSub_of_toJoin_right φ w hjoin] at hmem
    exact hGpos n _ hut hmem
  · let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩
    have hze : z = mkUpperAC φ w m s' := ApproachingCylinder.ext
      (by rw [toJoin_mkUpperAC_of_lt φ w m (mem_Ioo.mp s.2).2, h]; rfl)
    rw [hze, scaledPushCylinderFun_mkUpperAC]
    by_cases hts : c * (t : ℝ) < s'.1
    · rw [scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hts, mkUpperAC_mem_fineShapeSub_iff]
      exact w.notMem_of_pos m _ hut
    · intro hmem
      have hjoin := scaledPushUpperFun_of_le φ w c hc G hG0 hGpos
        (m := m) (s := s') (le_of_not_gt hts)
      rw [mem_fineShapeSub_of_toJoin_mid φ w hjoin] at hmem
      exact w.notMem_of_pos m _ hut hmem
  · have hze : z = mkLowerAC φ w m s n hmn := ApproachingCylinder.ext (by rw [toJoin_mkLowerAC, h])
    rw [hze]; intro hmem
    have hjoin := scaledPushCylinderFun_mkLowerAC φ w c hc G hG0 hGpos m s n hmn t
    rw [mem_fineShapeSub_of_toJoin_mid φ w hjoin] at hmem
    exact w.notMem_of_pos m _ hut hmem

private lemma scaledPushLowerFun_toJoin_coord (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} (hz : z.toJoin.coord ≤ 0) (t : unitInterval) :
    (scaledPushLowerFun φ w c hc G hG0 hGpos z t).toJoin.coord = z.toJoin.coord := by
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · exfalso; rw [h, MetrizableJoin.coord_left] at hz; linarith
  · rw [scaledPushLowerFun_of_right φ w c hc G hG0 hGpos h t, h, MetrizableJoin.coord_right,
      MetrizableJoin.coord_right]
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · rw [scaledPushLowerFun_of_mid_le φ w c hc G hG0 hGpos h (mem_Ioc.mp s.2).2 t, h,
      MetrizableJoin.coord_mid, MetrizableJoin.coord_mid]

private lemma scaledPushLowerFun_toJoin_leftProj (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} (hz : -1 < z.toJoin.coord) (hz0 : z.toJoin.coord ≤ 0)
    (m₀ : M) (t : unitInterval) :
    (scaledPushLowerFun φ w c hc G hG0 hGpos z t).toJoin.leftProj m₀ =
      w.homotopy (z.toJoin.leftProj m₀, scaleTime c hc t) := by
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · exfalso; rw [h, MetrizableJoin.coord_left] at hz0; linarith
  · exfalso; rw [h, MetrizableJoin.coord_right] at hz; linarith
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz0
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · rw [scaledPushLowerFun_of_mid_le φ w c hc G hG0 hGpos h (mem_Ioc.mp s.2).2 t, h,
      MetrizableJoin.leftProj_mid, MetrizableJoin.leftProj_mid]

private lemma scaledPushLowerFun_toJoin_rightProj (c : ℝ) (hc : 1 ≤ c)
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {z : ApproachingCylinder φ w} (hz0 : z.toJoin.coord ≤ 0) (n₀ : N) (t : unitInterval) :
    (scaledPushLowerFun φ w c hc G hG0 hGpos z t).toJoin.rightProj n₀ =
      G (z.toJoin.rightProj n₀, scaleTime c hc t) := by
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · exfalso; rw [h, MetrizableJoin.coord_left] at hz0; linarith
  · rw [scaledPushLowerFun_of_right φ w c hc G hG0 hGpos h t, h, MetrizableJoin.rightProj_right,
      MetrizableJoin.rightProj_right]
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz0
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · rw [scaledPushLowerFun_of_mid_le φ w c hc G hG0 hGpos h (mem_Ioc.mp s.2).2 t, h,
      MetrizableJoin.rightProj_mid, MetrizableJoin.rightProj_mid]

omit [TopologicalSpace M] [TopologicalSpace N] in
private lemma leftProj_eq_of_neg_one_lt {m₀ m₁ : M} {p : MetrizableJoin M N} (hp : -1 < p.coord) :
    p.leftProj m₀ = p.leftProj m₁ := by
  cases p <;> simp at hp ⊢

omit [TopologicalSpace M] [TopologicalSpace N] in
private lemma rightProj_eq_of_coord_lt_one {n₀ n₁ : N} {p : MetrizableJoin M N} (hp : p.coord < 1) :
    p.rightProj n₀ = p.rightProj n₁ := by
  cases p <;> simp at hp ⊢

private lemma continuous_scaleTime (c : ℝ) (hc : 1 ≤ c) : Continuous (scaleTime c hc) :=
  ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

private lemma continuous_scaledPushCylinderFun_nonpos [MetrizableSpace M] [MetrizableSpace N]
    (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y) :
    Continuous (fun q : { z : ApproachingCylinder φ w // z.toJoin.coord ≤ 0 } × unitInterval ↦
      scaledPushCylinderFun φ w c hc G hG0 hGpos (q.1.1, q.2)) := by
  have : FirstCountableTopology { z : ApproachingCylinder φ w // z.toJoin.coord ≤ 0 } :=
    IsEmbedding.subtypeVal.firstCountableTopology
  refine SeqContinuous.continuous fun u q hu ↦ ?_
  rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff]
  rw [nhds_prod_eq, tendsto_prod_iff'] at hu
  have hz_join : Tendsto (fun k ↦ (u k).1.1.toJoin) atTop (𝓝 q.1.1.toJoin) :=
    ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu.1)
  have ht_lim : Tendsto (fun k ↦ scaleTime c hc (u k).2) atTop (𝓝 (scaleTime c hc q.2)) :=
    (continuous_scaleTime c hc).continuousAt.tendsto.comp hu.2
  rcases (mem_approachingCylinderSet_iff φ w).mp q.1.1.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · exfalso; have hle := q.1.2; rw [h, MetrizableJoin.coord_left] at hle; linarith
  · have hseq := MetrizableJoin.tendsto_right_iff_seq.mp (h ▸ hz_join)
    rw [scaledPushCylinderFun_right φ w c hc G hG0 hGpos h q.2,
      MetrizableJoin.tendsto_right_iff_seq]
    have hG_lim : Tendsto (fun k ↦ G ((u k).1.1.toJoin.rightProj n, scaleTime c hc (u k).2))
        atTop (𝓝 (G (n, scaleTime c hc q.2))) :=
      G.continuous.continuousAt.tendsto.comp (by rw [nhds_prod_eq]; exact hseq.2.prodMk ht_lim)
    refine ⟨?_, ?_⟩
    · refine hseq.1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      change _ = (scaledPushLowerFun φ w c hc G hG0 hGpos (u k).1.1 (u k).2).toJoin.coord
      rw [scaledPushLowerFun_toJoin_coord φ w c hc G hG0 hGpos (u k).1.2 (u k).2]
    · refine hG_lim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      change G ((u k).1.1.toJoin.rightProj n, scaleTime c hc (u k).2) =
        (scaledPushLowerFun φ w c hc G hG0 hGpos (u k).1.1 (u k).2).toJoin.rightProj
          (G (n, scaleTime c hc q.2))
      rw [scaledPushLowerFun_toJoin_rightProj φ w c hc G hG0 hGpos (u k).1.2,
        rightProj_eq_of_coord_lt_one (lt_of_le_of_lt (u k).1.2 zero_lt_one)]
  · exfalso; have hle := q.1.2; rw [h, MetrizableJoin.coord_mid] at hle
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp (h ▸ hz_join)
    have hq_eq : q.1.1 = mkLowerAC φ w m s n hmn :=
      ApproachingCylinder.ext (h.trans (toJoin_mkLowerAC φ w m s n hmn).symm)
    rw [hq_eq, scaledPushCylinderFun_mkLowerAC, MetrizableJoin.tendsto_mid_iff_seq]
    have hgt : ∀ᶠ k in atTop, (-1 : ℝ) < (u k).1.1.toJoin.coord :=
      hseq.1 (Ioi_mem_nhds (by rw [coe_iocNegToIoo]; exact (mem_Ioc.mp s.2).1))
    have hH_lim : Tendsto
        (fun k ↦ w.homotopy ((u k).1.1.toJoin.leftProj m, scaleTime c hc (u k).2)) atTop
        (𝓝 (w.homotopy (m, scaleTime c hc q.2))) :=
      w.homotopy.continuous.continuousAt.tendsto.comp
        (by rw [nhds_prod_eq]; exact hseq.2.1.prodMk ht_lim)
    have hG_lim : Tendsto
        (fun k ↦ G ((u k).1.1.toJoin.rightProj n, scaleTime c hc (u k).2)) atTop
        (𝓝 (G (n, scaleTime c hc q.2))) :=
      G.continuous.continuousAt.tendsto.comp
        (by rw [nhds_prod_eq]; exact hseq.2.2.prodMk ht_lim)
    refine ⟨?_, ?_, ?_⟩
    · refine hseq.1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      change _ = (scaledPushLowerFun φ w c hc G hG0 hGpos (u k).1.1 (u k).2).toJoin.coord
      rw [scaledPushLowerFun_toJoin_coord φ w c hc G hG0 hGpos (u k).1.2 (u k).2]
    · refine hH_lim.congr' (hgt.mono fun k hk ↦ ?_)
      dsimp only [Function.comp_apply]
      change w.homotopy _ =
        (scaledPushLowerFun φ w c hc G hG0 hGpos (u k).1.1 (u k).2).toJoin.leftProj _
      rw [scaledPushLowerFun_toJoin_leftProj φ w c hc G hG0 hGpos hk (u k).1.2,
        leftProj_eq_of_neg_one_lt hk]
    · refine hG_lim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      change G _ =
        (scaledPushLowerFun φ w c hc G hG0 hGpos (u k).1.1 (u k).2).toJoin.rightProj _
      rw [scaledPushLowerFun_toJoin_rightProj φ w c hc G hG0 hGpos (u k).1.2,
        rightProj_eq_of_coord_lt_one (lt_of_le_of_lt (u k).1.2 zero_lt_one)]

private lemma scaledPushUpperFun_tendsto_of_seq [MetrizableSpace M] [MetrizableSpace N]
    (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    {mSeq : ℕ → M} {sSeq : ℕ → Set.Ioc (0 : ℝ) 1} {tSeq : ℕ → unitInterval}
    {m₀ : M} {n₀ : N} {t : unitInterval} {z₀ : ApproachingCylinder φ w}
    (hz₀ : z₀.toJoin = MetrizableJoin.mid m₀ (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) n₀)
    (hm : Tendsto mSeq atTop (𝓝 m₀)) (hs : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 0))
    (hφ_lim : Tendsto (fun k ↦
      (φ ⟨w.homotopy (mSeq k, iocPosToIcc (sSeq k)),
        w.notMem_of_pos (mSeq k) _ (mem_Ioc.mp (sSeq k).2).1⟩ : N)) atTop (𝓝 n₀))
    (ht : Tendsto tSeq atTop (𝓝 t)) :
    Tendsto (fun k ↦ scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (tSeq k)) atTop
      (𝓝 (scaledPushLowerFun φ w c hc G hG0 hGpos z₀ t)) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have ht_real : Tendsto (fun k ↦ c * (tSeq k : ℝ)) atTop (𝓝 (c * (t : ℝ))) :=
    (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.comp ht
  have hut : Tendsto (fun k ↦ scaleTime c hc (tSeq k)) atTop (𝓝 (scaleTime c hc t)) :=
    (continuous_scaleTime c hc).continuousAt.tendsto.comp ht
  have hsub_zero : Tendsto (fun k ↦ c * (tSeq k : ℝ) - (sSeq k : ℝ)) atTop (𝓝 (c * (t : ℝ))) := by
    simpa using ht_real.sub hs
  have hs_lt1 : ∀ᶠ k in atTop, (sSeq k : ℝ) < 1 := hs.eventually (Iio_mem_nhds zero_lt_one)
  rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff,
    scaledPushLowerFun_of_mid_le φ w c hc G hG0 hGpos hz₀ le_rfl t,
    MetrizableJoin.tendsto_mid_iff_seq]
  have hleft : Tendsto (fun k ↦
      (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (tSeq k)).toJoin.leftProj
        (w.homotopy (m₀, scaleTime c hc t))) atTop (𝓝 (w.homotopy (m₀, scaleTime c hc t))) :=
    (w.homotopy.continuous.continuousAt.tendsto.comp
      (by rw [nhds_prod_eq]; exact hm.prodMk hut)).congr fun k ↦
      (scaledPushUpperFun_toJoin_leftProj φ w c hc G hG0 hGpos _ _ _ _).symm
  have hcoord : Tendsto (fun k ↦
      (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (tSeq k)).toJoin.coord)
      atTop (𝓝 (0 : ℝ)) := by
    have hmax : Tendsto (fun k ↦ max ((sSeq k : ℝ) - c * (tSeq k : ℝ)) 0) atTop (𝓝 0) :=
      tendsto_nhds.mpr fun U hU h0 ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
        exact (hs.eventually (Metric.ball_mem_nhds 0 hε)).mono fun k hk ↦ hball <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
          refine max_lt ?_ hε
          rw [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioc.mp (sSeq k).2).1] at hk
          linarith [mul_nonneg hc0 (tSeq k).2.1]
    refine hmax.congr fun k ↦ ?_
    by_cases hts : c * (tSeq k : ℝ) < (sSeq k : ℝ)
    · rw [scaledPushUpperFun_toJoin_coord_of_lt φ w c hc G hG0 hGpos hts,
        max_eq_left (sub_nonneg.mpr hts.le)]
    · rw [scaledPushUpperFun_of_le φ w c hc G hG0 hGpos (le_of_not_gt hts),
        MetrizableJoin.coord_mid, coe_iocNegToIoo, max_eq_right (sub_nonpos.mpr (le_of_not_gt hts))]
  refine ⟨hcoord, hleft, ?_⟩
  let nSeq : ℕ → N := fun k ↦
    (φ ⟨w.homotopy (mSeq k, iocPosToIcc (sSeq k)),
      w.notMem_of_pos (mSeq k) _ (mem_Ioc.mp (sSeq k).2).1⟩).1
  let tmsSeq : ℕ → unitInterval := fun k ↦
    ⟨min (max (c * (tSeq k : ℝ) - (sSeq k : ℝ)) 0) 1,
      le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have htms : Tendsto tmsSeq atTop (𝓝 (scaleTime c hc t)) := tendsto_subtype_rng.mpr <| by
    have hmax : Tendsto (fun k ↦ max (c * (tSeq k : ℝ) - (sSeq k : ℝ)) 0) atTop (𝓝 (c * t.1)) := by
      simpa [max_eq_left (mul_nonneg hc0 t.2.1)] using
        hsub_zero.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [coe_scaleTime] using hmax.min (tendsto_const_nhds (x := (1 : ℝ)))
  have hG_lim : Tendsto (fun k ↦ G (nSeq k, tmsSeq k)) atTop (𝓝 (G (n₀, scaleTime c hc t))) :=
    G.continuous.continuousAt.tendsto.comp (by rw [nhds_prod_eq]; exact hφ_lim.prodMk htms)
  refine hG_lim.congr' (hs_lt1.mono fun k hk1 ↦ ?_)
  dsimp only [Function.comp_apply, nSeq, tmsSeq]
  by_cases hts : c * (tSeq k : ℝ) < (sSeq k : ℝ)
  · have hmax0 : (⟨min (max (c * (tSeq k : ℝ) - (sSeq k : ℝ)) 0) 1,
        le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩ : unitInterval) = 0 :=
      Subtype.ext (by simp [max_eq_right (sub_nonpos.mpr hts.le)])
    have hnot : ¬ ((sSeq k : ℝ) = 1 ∧ (tSeq k : ℝ) = 0) := fun h ↦ absurd h.1 hk1.ne
    change G _ =
      (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (tSeq k)).toJoin.rightProj _
    rw [hmax0, hG0, scaledPushUpperFun_toJoin_rightProj_of_lt φ w c hc G hG0 hGpos _ _ hts hnot]
  · have hle := le_of_not_gt hts
    change G _ =
      (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (tSeq k)).toJoin.rightProj _
    rw [scaledPushUpperFun_toJoin_rightProj_of_le φ w c hc G hG0 hGpos _ _ hle]
    exact congrArg (fun u ↦ G (nSeq k, u))
      (Subtype.ext (by simp [max_eq_left (sub_nonneg.mpr hle)]))

private lemma continuous_scaledPushCylinderFun_nonneg [MetrizableSpace M] [MetrizableSpace N]
    (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y) :
    Continuous (fun q : { z : ApproachingCylinder φ w // 0 ≤ z.toJoin.coord } × unitInterval ↦
      scaledPushCylinderFun φ w c hc G hG0 hGpos (q.1.1, q.2)) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have : FirstCountableTopology { z : ApproachingCylinder φ w // 0 ≤ z.toJoin.coord } :=
    IsEmbedding.subtypeVal.firstCountableTopology
  refine SeqContinuous.continuous fun u q hu ↦ ?_
  rw [nhds_prod_eq, tendsto_prod_iff'] at hu
  have hz_ac : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 q.1.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu.1
  have hz_join : Tendsto (fun k ↦ (u k).1.1.toJoin) atTop (𝓝 q.1.1.toJoin) :=
    ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp hz_ac
  have ht_lim : Tendsto (fun k ↦ (u k).2) atTop (𝓝 q.2) := hu.2
  have hut : Tendsto (fun k ↦ scaleTime c hc (u k).2) atTop (𝓝 (scaleTime c hc q.2)) :=
    (continuous_scaleTime c hc).continuousAt.tendsto.comp ht_lim
  have hz_nonneg : ∀ k, 0 ≤ (u k).1.1.toJoin.coord := fun k ↦ (u k).1.2
  by_cases hpos : 0 < q.1.1.toJoin.coord
  · have hpos_ev : ∀ᶠ k in atTop, 0 < (u k).1.1.toJoin.coord :=
      (MetrizableJoin.continuous_coord.continuousAt.tendsto.comp hz_join).eventually
        (Ioi_mem_nhds hpos)
    let pSeq : ℕ → { z : ApproachingCylinder φ w // 0 < z.toJoin.coord } := fun k ↦
      if hk : 0 < (u k).1.1.toJoin.coord then ⟨(u k).1.1, hk⟩ else ⟨q.1.1, hpos⟩
    have hp_lim : Tendsto pSeq atTop (𝓝 ⟨q.1.1, hpos⟩) := tendsto_subtype_rng.mpr
      (hz_ac.congr' (hpos_ev.mono fun k hk ↦ by dsimp [pSeq]; rw [dite_eq_left hk]))
    have hus := (upperHalfHomeomorph φ w).continuous.continuousAt.tendsto.comp hp_lim
    let m0 := (upperHalfHomeomorph φ w ⟨q.1.1, hpos⟩).1
    let s0 := (upperHalfHomeomorph φ w ⟨q.1.1, hpos⟩).2
    have hq_eq : q.1.1 = mkUpperAC φ w m0 s0 := by
      have hsym := congrArg Subtype.val ((upperHalfHomeomorph φ w).symm_apply_apply ⟨q.1.1, hpos⟩)
      exact hsym.symm.trans (coe_upperHalfHomeomorph_symm_apply φ w m0 s0)
    let mSeq : ℕ → M := fun k ↦ (upperHalfHomeomorph φ w (pSeq k)).1
    let sSeq : ℕ → Set.Ioc (0 : ℝ) 1 := fun k ↦ (upperHalfHomeomorph φ w (pSeq k)).2
    have hm_lim : Tendsto mSeq atTop (𝓝 m0) := continuous_fst.continuousAt.tendsto.comp hus
    have hs_lim : Tendsto sSeq atTop (𝓝 s0) := continuous_snd.continuousAt.tendsto.comp hus
    have hs_real : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 s0.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hs_lim
    have hu_eq : ∀ᶠ k in atTop,
        scaledPushCylinderFun φ w c hc G hG0 hGpos ((u k).1.1, (u k).2) =
          scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (u k).2 :=
      hpos_ev.mono fun k hk ↦ by
        have hpk : pSeq k = ⟨(u k).1.1, hk⟩ := dite_eq_left hk
        have huk : (u k).1.1 = mkUpperAC φ w (mSeq k) (sSeq k) := by
          have h1 : (pSeq k).1 = (u k).1.1 := congrArg Subtype.val hpk
          have hsym := congrArg (fun z : { a : ApproachingCylinder φ w // 0 < a.toJoin.coord } ↦
            z.1) ((upperHalfHomeomorph φ w).symm_apply_apply (pSeq k))
          exact h1.symm.trans (hsym.symm.trans (coe_upperHalfHomeomorph_symm_apply φ w _ _))
        rw [huk, scaledPushCylinderFun_mkUpperAC]
    rw [hq_eq, scaledPushCylinderFun_mkUpperAC]
    refine Filter.Tendsto.congr' (hu_eq.mono fun k hk ↦ hk.symm) ?_
    have ht_real : Tendsto (fun k ↦ c * ((u k).2 : ℝ)) atTop (𝓝 (c * (q.2 : ℝ))) :=
      (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.comp ht_lim
    have hH_s : Tendsto (fun k ↦ w.homotopy (mSeq k, iocPosToIcc (sSeq k))) atTop
        (𝓝 (w.homotopy (m0, iocPosToIcc s0))) :=
      w.homotopy.continuous.continuousAt.tendsto.comp
        (by rw [nhds_prod_eq]; exact hm_lim.prodMk (tendsto_subtype_rng.mpr hs_real))
    have hφ_lim : Tendsto (fun k ↦
        (φ ⟨w.homotopy (mSeq k, iocPosToIcc (sSeq k)),
          w.notMem_of_pos (mSeq k) _ (mem_Ioc.mp (sSeq k).2).1⟩ : N)) atTop
        (𝓝 (φ ⟨w.homotopy (m0, iocPosToIcc s0),
          w.notMem_of_pos m0 _ (mem_Ioc.mp s0.2).1⟩ : N)) :=
      (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr hH_s)
    rcases lt_trichotomy (c * (q.2 : ℝ)) s0.1 with hlt | heq | hgt
    · have hts_ev' : ∀ᶠ k in atTop, c * ((u k).2 : ℝ) < (sSeq k : ℝ) :=
        ((hs_real.sub ht_real).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
          fun k hk ↦ sub_pos.mp hk
      let dSeq : ℕ → Set.Ioc (0 : ℝ) 1 := fun k ↦
        if hk : c * ((u k).2 : ℝ) < (sSeq k : ℝ) then
          ⟨(sSeq k : ℝ) - c * ((u k).2 : ℝ), sub_pos.mpr hk,
            by linarith [(mem_Ioc.mp (sSeq k).2).2, mul_nonneg hc0 (u k).2.2.1]⟩
        else
          ⟨s0.1 - c * q.2.1, sub_pos.mpr hlt,
            by linarith [(mem_Ioc.mp s0.2).2, mul_nonneg hc0 q.2.2.1]⟩
      have hd_lim : Tendsto dSeq atTop
          (𝓝 ⟨s0.1 - c * q.2.1, sub_pos.mpr hlt,
            by linarith [(mem_Ioc.mp s0.2).2, mul_nonneg hc0 q.2.2.1]⟩) :=
        tendsto_subtype_rng.mpr ((hs_real.sub ht_real).congr'
          (hts_ev'.mono fun k hk ↦ by dsimp [dSeq]; rw [dite_eq_left hk]))
      have hm_hom : Tendsto (fun k ↦ w.homotopy (mSeq k, scaleTime c hc (u k).2)) atTop
          (𝓝 (w.homotopy (m0, scaleTime c hc q.2))) :=
        w.homotopy.continuous.continuousAt.tendsto.comp
          (by rw [nhds_prod_eq]; exact hm_lim.prodMk hut)
      have hup' := (continuous_subtype_val.comp
        ((upperHalfHomeomorph φ w).symm.continuous)).continuousAt.tendsto.comp
        (by rw [nhds_prod_eq]; exact hm_hom.prodMk hd_lim)
      have hup'' : Tendsto (fun k ↦
          mkUpperAC φ w (w.homotopy (mSeq k, scaleTime c hc (u k).2)) (dSeq k)) atTop
          (𝓝 (mkUpperAC φ w (w.homotopy (m0, scaleTime c hc q.2))
            ⟨s0.1 - c * q.2.1, sub_pos.mpr hlt,
              by linarith [(mem_Ioc.mp s0.2).2, mul_nonneg hc0 q.2.2.1]⟩)) := by
        simpa [Function.comp_def, coe_upperHalfHomeomorph_symm_apply] using hup'
      rw [scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hlt]
      refine hup''.congr' (hts_ev'.mono fun k hk ↦ ?_)
      dsimp only [dSeq]
      rw [dite_eq_left hk, scaledPushUpperFun_of_lt φ w c hc G hG0 hGpos hk]
    · rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff,
        scaledPushUpperFun_of_le φ w c hc G hG0 hGpos heq.symm.le,
        MetrizableJoin.tendsto_mid_iff_seq]
      have hcoord : Tendsto (fun k ↦
          (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (u k).2).toJoin.coord)
          atTop (𝓝 (0 : ℝ)) := by
        have hmax : Tendsto (fun k ↦ max ((sSeq k : ℝ) - c * ((u k).2 : ℝ)) 0) atTop (𝓝 0) := by
          simpa [heq, max_self] using (hs_real.sub ht_real).max (tendsto_const_nhds (x := (0 : ℝ)))
        refine hmax.congr fun k ↦ ?_
        by_cases hts : c * ((u k).2 : ℝ) < (sSeq k : ℝ)
        · rw [scaledPushUpperFun_toJoin_coord_of_lt φ w c hc G hG0 hGpos hts,
            max_eq_left (sub_nonneg.mpr hts.le)]
        · rw [scaledPushUpperFun_of_le φ w c hc G hG0 hGpos (le_of_not_gt hts),
            MetrizableJoin.coord_mid, coe_iocNegToIoo,
            max_eq_right (sub_nonpos.mpr (le_of_not_gt hts))]
      have hleft : Tendsto (fun k ↦
          (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (u k).2).toJoin.leftProj
            (w.homotopy (m0, scaleTime c hc q.2))) atTop
          (𝓝 (w.homotopy (m0, scaleTime c hc q.2))) :=
        (w.homotopy.continuous.continuousAt.tendsto.comp
          (by rw [nhds_prod_eq]; exact hm_lim.prodMk hut)).congr fun k ↦
          (scaledPushUpperFun_toJoin_leftProj φ w c hc G hG0 hGpos _ _ _ _).symm
      let tmsSeq : ℕ → unitInterval := fun k ↦
        ⟨min (max (c * ((u k).2 : ℝ) - (sSeq k : ℝ)) 0) 1,
          le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
      have htms : Tendsto tmsSeq atTop (𝓝 0) := tendsto_subtype_rng.mpr <| by
        have hmax : Tendsto (fun k ↦ max (c * ((u k).2 : ℝ) - (sSeq k : ℝ)) 0) atTop (𝓝 0) := by
          simpa [heq, max_self] using (ht_real.sub hs_real).max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa using hmax.min (tendsto_const_nhds (x := (1 : ℝ)))
      have hG_lim : Tendsto (fun k ↦
          G ((φ ⟨w.homotopy (mSeq k, iocPosToIcc (sSeq k)),
            w.notMem_of_pos (mSeq k) _ (mem_Ioc.mp (sSeq k).2).1⟩).1, tmsSeq k))
          atTop (𝓝 (G ((φ ⟨w.homotopy (m0, iocPosToIcc s0),
            w.notMem_of_pos m0 _ (mem_Ioc.mp s0.2).1⟩).1, 0))) :=
        G.continuous.continuousAt.tendsto.comp (by rw [nhds_prod_eq]; exact hφ_lim.prodMk htms)
      have hG_lim' : Tendsto (fun k ↦
          G ((φ ⟨w.homotopy (mSeq k, iocPosToIcc (sSeq k)),
            w.notMem_of_pos (mSeq k) _ (mem_Ioc.mp (sSeq k).2).1⟩).1, tmsSeq k))
          atTop (𝓝 (G ((φ ⟨w.homotopy (m0, iocPosToIcc s0),
            w.notMem_of_pos m0 _ (mem_Ioc.mp s0.2).1⟩).1,
            ⟨min (c * q.2.1 - s0.1) 1, le_min (sub_nonneg.mpr heq.symm.le) zero_le_one,
              min_le_right _ _⟩))) := by
        simpa [show (⟨min (c * q.2.1 - s0.1) 1, le_min (sub_nonneg.mpr heq.symm.le) zero_le_one,
          min_le_right _ _⟩ : unitInterval) = 0 from Subtype.ext (by simp [heq])] using hG_lim
      have ht_pos_ev : ∀ᶠ k in atTop, (0 : ℝ) < c * ((u k).2 : ℝ) :=
        ht_real.eventually (Ioi_mem_nhds (heq ▸ (mem_Ioc.mp s0.2).1))
      refine ⟨hcoord, hleft, hG_lim'.congr' (ht_pos_ev.mono fun k htk ↦ ?_)⟩
      dsimp only [Function.comp_apply, tmsSeq]
      by_cases hts : c * ((u k).2 : ℝ) < (sSeq k : ℝ)
      · have hmax0 : (⟨min (max (c * ((u k).2 : ℝ) - (sSeq k : ℝ)) 0) 1,
            le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩ : unitInterval) = 0 :=
          Subtype.ext (by simp [max_eq_right (sub_nonpos.mpr hts.le)])
        have hnot : ¬ ((sSeq k : ℝ) = 1 ∧ ((u k).2 : ℝ) = 0) := fun h ↦ by
          have : c * ((u k).2 : ℝ) = 0 := by rw [h.2, mul_zero]
          exact htk.ne' this
        change G _ =
          (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (u k).2).toJoin.rightProj _
        rw [hmax0, hG0, scaledPushUpperFun_toJoin_rightProj_of_lt φ w c hc G hG0 hGpos _ _ hts hnot]
      · have hle := le_of_not_gt hts
        change G _ =
          (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (u k).2).toJoin.rightProj _
        rw [scaledPushUpperFun_toJoin_rightProj_of_le φ w c hc G hG0 hGpos _ _ hle]
        exact congrArg (fun x ↦ G (_, x))
          (Subtype.ext (by simp [max_eq_left (sub_nonneg.mpr hle)]))
    · have hst_ev : ∀ᶠ k in atTop, (sSeq k : ℝ) ≤ c * ((u k).2 : ℝ) :=
        ((ht_real.sub hs_real).eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).mono fun k hk ↦
          (sub_pos.mp hk).le
      let tmsSeq : ℕ → unitInterval := fun k ↦
        if hk : (sSeq k : ℝ) ≤ c * ((u k).2 : ℝ) then
          ⟨min (c * ((u k).2 : ℝ) - (sSeq k : ℝ)) 1, le_min (sub_nonneg.mpr hk) zero_le_one,
            min_le_right _ _⟩
        else 0
      have htms : Tendsto tmsSeq atTop
          (𝓝 ⟨min (c * q.2.1 - s0.1) 1, le_min (sub_nonneg.mpr hgt.le) zero_le_one,
            min_le_right _ _⟩) :=
        tendsto_subtype_rng.mpr (((ht_real.sub hs_real).min tendsto_const_nhds).congr'
          (hst_ev.mono fun k hk ↦ by dsimp [tmsSeq]; rw [dite_eq_left hk]))
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff,
        scaledPushUpperFun_of_le φ w c hc G hG0 hGpos hgt.le, MetrizableJoin.tendsto_mid_iff_seq]
      refine ⟨tendsto_const_nhds.congr' (hst_ev.mono fun k hk ↦ by
          dsimp only [Function.comp_apply]
          change (0 : ℝ) =
            (scaledPushUpperFun φ w c hc G hG0 hGpos (mSeq k) (sSeq k) (u k).2).toJoin.coord
          rw [scaledPushUpperFun_of_le φ w c hc G hG0 hGpos hk,
            MetrizableJoin.coord_mid, coe_iocNegToIoo]),
        (w.homotopy.continuous.continuousAt.tendsto.comp
          (by rw [nhds_prod_eq]; exact hm_lim.prodMk hut)).congr fun k ↦
          (scaledPushUpperFun_toJoin_leftProj φ w c hc G hG0 hGpos _ _ _ _).symm,
        (G.continuous.continuousAt.tendsto.comp
          (by rw [nhds_prod_eq]; exact hφ_lim.prodMk htms)).congr' (hst_ev.mono fun k hk ↦ by
          dsimp only [Function.comp_apply, tmsSeq]
          rw [dite_eq_left hk,
            scaledPushUpperFun_toJoin_rightProj_of_le φ w c hc G hG0 hGpos _ _ hk])⟩
  · have hcoord0 : q.1.1.toJoin.coord = 0 := le_antisymm (le_of_not_gt hpos) q.1.2
    rcases (mem_approachingCylinderSet_iff φ w).mp q.1.1.toJoin_mem with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, s, h⟩ | ⟨m₀, s, n₀, hmn₀, h⟩
    · exfalso; rw [h, MetrizableJoin.coord_left] at hcoord0; linarith
    · exfalso; rw [h, MetrizableJoin.coord_right] at hcoord0; linarith
    · exfalso; rw [h, MetrizableJoin.coord_mid] at hcoord0
      have hspos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
      linarith
    · have hs0 : s = ⟨0, by norm_num, le_rfl⟩ := by
        rw [h, MetrizableJoin.coord_mid] at hcoord0; exact Subtype.ext hcoord0
      have hz₀ : q.1.1.toJoin =
          MetrizableJoin.mid m₀ (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) n₀ := by
        rw [h, hs0]
      have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp (hz₀ ▸ hz_join)
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      have h_sub_pos : (∀ᶠ k in atTop, 0 < (u (ns k)).1.1.toJoin.coord) ∨
          (∃ φ' : ℕ → ℕ, StrictMono φ' ∧
            ∀ k, (u (ns (φ' k))).1.1.toJoin.coord = 0) := by
        by_cases hfreq : ∃ᶠ k in atTop, (u (ns k)).1.1.toJoin.coord = 0
        · obtain ⟨φ', hφ', h0⟩ := extraction_of_frequently_atTop hfreq
          exact Or.inr ⟨φ', hφ', h0⟩
        · rw [not_frequently] at hfreq
          exact Or.inl (hfreq.mono fun k hk ↦
            lt_of_le_of_ne (hz_nonneg (ns k)) (Ne.symm hk))
      rcases h_sub_pos with h_all_pos | ⟨φ', hφ', h_all_zero⟩
      · obtain ⟨K, hK⟩ := eventually_atTop.mp h_all_pos
        let shift : ℕ → ℕ := fun k ↦ ns (k + K)
        have hshift_pos : ∀ k, 0 < (u (shift k)).1.1.toJoin.coord :=
          fun k ↦ hK _ (Nat.le_add_left K k)
        have hshift_tendsto : Tendsto shift atTop atTop :=
          hns.comp (tendsto_add_atTop_nat K)
        let mSub : ℕ → M := fun k ↦
          (upperHalfHomeomorph φ w ⟨(u (shift k)).1.1, hshift_pos k⟩).1
        let sSub : ℕ → Set.Ioc (0 : ℝ) 1 := fun k ↦
          (upperHalfHomeomorph φ w ⟨(u (shift k)).1.1, hshift_pos k⟩).2
        have hsub_eq (k : ℕ) : (u (shift k)).1.1 = mkUpperAC φ w (mSub k) (sSub k) :=
          ((congrArg Subtype.val ((upperHalfHomeomorph φ w).symm_apply_apply
            ⟨(u (shift k)).1.1, hshift_pos k⟩)).symm).trans
            (coe_upperHalfHomeomorph_symm_apply φ w (mSub k) (sSub k))
        have hm_sub : Tendsto mSub atTop (𝓝 m₀) :=
          (hseq.2.1.comp hshift_tendsto).congr fun k ↦ by
            dsimp only [Function.comp_apply, mSub]
            conv_lhs => rw [hsub_eq k, toJoin_mkUpperAC_leftProj]
        have hs_sub : Tendsto (fun k ↦ (sSub k : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ (u (shift k)).1.1.toJoin.coord) atTop (𝓝 0) := by
            change Tendsto ((fun k ↦ (u k).1.1.toJoin.coord) ∘ shift) atTop (𝓝 0)
            simpa only [coe_iocNegToIoo] using (hseq.1.comp hshift_tendsto)
          exact h1.congr fun k ↦ by
            dsimp only [Function.comp_apply, sSub]
            conv_lhs => rw [hsub_eq k, toJoin_mkUpperAC_coord]
        have hlt1_ev : ∀ᶠ k in atTop, (sSub k : ℝ) < 1 :=
          hs_sub.eventually (Iio_mem_nhds zero_lt_one)
        have hφ_sub : Tendsto (fun k ↦
            (φ ⟨w.homotopy (mSub k, iocPosToIcc (sSub k)),
              w.notMem_of_pos _ _ (mem_Ioc.mp (sSub k).2).1⟩ : N)) atTop (𝓝 n₀) :=
          (hseq.2.2.comp hshift_tendsto).congr' (hlt1_ev.mono fun k hk1 ↦ by
            dsimp only [Function.comp_apply]
            conv_lhs =>
              rw [hsub_eq k, toJoin_mkUpperAC_of_lt φ w _ hk1, MetrizableJoin.rightProj_mid])
        have ht_sub := ht_lim.comp hshift_tendsto
        have htend := scaledPushUpperFun_tendsto_of_seq φ w c hc G hG0 hGpos hz₀
          hm_sub hs_sub hφ_sub ht_sub
        refine ⟨fun k ↦ k + K, ?_⟩
        exact htend.congr fun k ↦ by
          dsimp only [Function.comp_apply]
          change scaledPushUpperFun φ w c hc G hG0 hGpos (mSub k) (sSub k) (u (shift k)).2 =
            scaledPushCylinderFun φ w c hc G hG0 hGpos ((u (shift k)).1.1, (u (shift k)).2)
          rw [hsub_eq k, scaledPushCylinderFun_mkUpperAC]
      · let hnp : ∀ k, (u (ns (φ' k))).1.1.toJoin.coord ≤ 0 := fun k ↦ (h_all_zero k).le
        have hq0_le : q.1.1.toJoin.coord ≤ 0 := hcoord0.le
        let q0 : { z : ApproachingCylinder φ w // z.toJoin.coord ≤ 0 } := ⟨q.1.1, hq0_le⟩
        have hnonpos := ((continuous_scaledPushCylinderFun_nonpos φ w c hc G hG0 hGpos).continuousAt
          (x := (q0, q.2))).tendsto
        have hsub1 : Tendsto (fun k ↦ (⟨(u (ns (φ' k))).1.1, hnp k⟩ :
            { z : ApproachingCylinder φ w // z.toJoin.coord ≤ 0 })) atTop (𝓝 q0) :=
          tendsto_subtype_rng.mpr (hz_ac.comp (hns.comp hφ'.tendsto_atTop))
        have hsub : Tendsto (fun k ↦ (⟨(u (ns (φ' k))).1.1, hnp k⟩, (u (ns (φ' k))).2))
            atTop (𝓝 (q0, q.2)) := by
          rw [nhds_prod_eq]
          exact hsub1.prodMk (ht_lim.comp (hns.comp hφ'.tendsto_atTop))
        exact ⟨φ', hnonpos.comp hsub⟩

private lemma continuous_scaledPushCylinderFun [MetrizableSpace M] [MetrizableSpace N]
    (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y) :
    Continuous (scaledPushCylinderFun φ w c hc G hG0 hGpos) := by
  have hc_cont : Continuous (fun p : ApproachingCylinder φ w × unitInterval ↦ p.1.toJoin.coord) :=
    MetrizableJoin.continuous_coord.comp
      (ApproachingCylinder.isEmbedding_toJoin.continuous.comp continuous_fst)
  let A : Set (ApproachingCylinder φ w × unitInterval) := { p | 0 ≤ p.1.toJoin.coord }
  let B : Set (ApproachingCylinder φ w × unitInterval) := { p | p.1.toJoin.coord ≤ 0 }
  have hA : IsClosed A := isClosed_le continuous_const hc_cont
  have hB : IsClosed B := isClosed_le hc_cont continuous_const
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p ↦ le_total 0 p.1.toJoin.coord
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;> rw [continuousOn_iff_continuous_domRestrict]
  · let eA : ↥A ≃ₜ { z : ApproachingCylinder φ w // 0 ≤ z.toJoin.coord } × unitInterval :=
      { toFun := fun q ↦ (⟨q.1.1, q.2⟩, q.1.2)
        invFun := fun q ↦ ⟨(q.1.1, q.2), q.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
        continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _ }
    exact (continuous_scaledPushCylinderFun_nonneg φ w c hc G hG0 hGpos).comp eA.continuous
  · let eB : ↥B ≃ₜ { z : ApproachingCylinder φ w // z.toJoin.coord ≤ 0 } × unitInterval :=
      { toFun := fun q ↦ (⟨q.1.1, q.2⟩, q.1.2)
        invFun := fun q ↦ ⟨(q.1.1, q.2), q.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
        continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _ }
    exact (continuous_scaledPushCylinderFun_nonpos φ w c hc G hG0 hGpos).comp eB.continuous

private noncomputable def scaledPushCylinderHomotopy [MetrizableSpace M] [MetrizableSpace N]
    (c : ℝ) (hc : 1 ≤ c) (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y) :
    C(ApproachingCylinder φ w × unitInterval, ApproachingCylinder φ w) :=
  ⟨scaledPushCylinderFun φ w c hc G hG0 hGpos,
    continuous_scaledPushCylinderFun φ w c hc G hG0 hGpos⟩

/-- Zemlyanoy's pushing homotopy `F : C(AC(φ, w) × [0, 1], AC(φ, w))` (`fSh_frac.tex:1671-1684`)
built from a pushing homotopy `G` on `(N, Y)`. -/
noncomputable def pushCylinderHomotopy [MetrizableSpace M] [MetrizableSpace N]
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y) :
    C(ApproachingCylinder φ w × unitInterval, ApproachingCylinder φ w) :=
  scaledPushCylinderHomotopy φ w 1 le_rfl G hG0 hGpos

private lemma pushCylinderHomotopy_apply [MetrizableSpace M] [MetrizableSpace N]
    (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (p : ApproachingCylinder φ w × unitInterval) :
    pushCylinderHomotopy φ w G hG0 hGpos p =
      scaledPushCylinderFun φ w 1 le_rfl G hG0 hGpos p := rfl

/-- **Proposition 6.3(2a)** (`fSh_frac.tex:1634-1636, 1668-1714`): if `M` and `N` are metrizable
and `Y` is deformation-negligible in `N`, then `fineShapeSub φ w` is deformation-negligible in
`ApproachingCylinder φ w`. -/
theorem isDeformationNegligible_fineShapeSub [MetrizableSpace M] [MetrizableSpace N]
    (hY : IsDeformationNegligible Y) : IsDeformationNegligible (fineShapeSub φ w) := by
  obtain ⟨G, hG0, hGpos⟩ := hY.exists_homotopy
  refine (isDeformationNegligible_iff _).mpr
    ⟨isClosed_fineShapeSub φ w hY.isClosed, pushCylinderHomotopy φ w G hG0 hGpos,
      scaledPushCylinderFun_apply_zero φ w 1 le_rfl G hG0 hGpos,
      scaledPushCylinderFun_notMem_of_pos φ w 1 le_rfl G hG0 hGpos⟩

end Prop62Part2

section NonAdditivePushCounterexample

private lemma unitIntervalShiftHomotopy_apply_zero (m : unitInterval) :
    unitIntervalShiftHomotopy (m, 0) = m :=
  Subtype.ext (by simp [m.2.2])

private lemma unitIntervalShiftHomotopy_notMem_zero (m : unitInterval) (t : unitInterval)
    (ht : 0 < (t : ℝ)) : unitIntervalShiftHomotopy (m, t) ∉ ({0} : Set unitInterval) := by
  intro h0
  have h0' : (unitIntervalShiftHomotopy (m, t) : ℝ) = 0 := congrArg Subtype.val h0
  rw [coe_unitIntervalShiftHomotopy_apply] at h0'
  rcases min_eq_iff.mp h0' with ⟨hadd, _⟩ | ⟨h1, _⟩ <;> linarith [m.2.1, ht]

/-- **Unrescaled homotopy counterexample** (`fSh_frac.tex:1671-1684, 1715-1716`): the piecewise
homotopy `F` written in the proof of Proposition 6.3(2) is generally *not* additive even when both
`H` and `G` are additive. Specifically, for $M = N = [0,1]$, $X = Y = \{0\}$, $\phi(m) = m/2$,
and $H = G = \mathrm{shift}$ ($x \mapsto \min(x + t, 1)$), at $z = (0, 1/2, 1/4) \in C_{+,0}$,
$F_{3/4}(F_{1/2}(z)) = (1, 0, 1)$ whereas $F_1(z) = (1, 0, 3/4)$. -/
theorem pushCylinder_not_additive :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : MetrizableSpace M) (X : Set M)
      (N : Type) (_ : TopologicalSpace N) (_ : MetrizableSpace N) (Y : Set N)
      (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
      (G : C(N × unitInterval, N)) (hG0 : ∀ n, G (n, 0) = n)
      (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y),
      IsAdditiveHomotopy G ∧
        ¬ IsAdditiveHomotopy (pushCylinderHomotopy φ w G hG0 hGpos) := by
  let M := unitInterval
  let X : Set M := {0}
  let N := unitInterval
  let Y : Set N := {0}
  let φ : C(↥(Xᶜ), ↥(Yᶜ)) :=
    ⟨fun m ↦ ⟨⟨m.1.1 / 2, by linarith [m.1.2.1], by linarith [m.1.2.2]⟩,
      fun h ↦ m.2 (Subtype.ext (by
        have h0 := congrArg (fun k : N ↦ (k : ℝ)) h
        change (m.1 : ℝ) / 2 = 0 at h0; change (m.1 : ℝ) = 0; linarith) : m.1 = 0)⟩,
      (((continuous_subtype_val.comp continuous_subtype_val).div_const 2).subtype_mk _).subtype_mk
        _⟩
  let w : AdditiveNegligibleWitness X :=
    ⟨isClosed_singleton, unitIntervalShiftHomotopy, isAdditiveHomotopy_unitIntervalShiftHomotopy,
      unitIntervalShiftHomotopy_apply_zero, unitIntervalShiftHomotopy_notMem_zero⟩
  refine ⟨M, inferInstance, inferInstance, X, N, inferInstance, inferInstance, Y, φ, w,
    unitIntervalShiftHomotopy, unitIntervalShiftHomotopy_apply_zero,
    unitIntervalShiftHomotopy_notMem_zero, isAdditiveHomotopy_unitIntervalShiftHomotopy,
    fun hadd ↦ ?_⟩
  let s : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let z : ApproachingCylinder φ w := mkUpperAC φ w 0 s
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let threeQuarter : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have heq := congrArg ApproachingCylinder.toJoin
    ((isAdditiveHomotopy_iff _).mp hadd z threeQuarter half)
  change (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
      unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero
      (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
        unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero (z, half),
      threeQuarter)).toJoin =
    (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
      unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero (z,
        ⟨min ((threeQuarter : ℝ) + half) 1,
          le_min (add_nonneg threeQuarter.2.1 half.2.1) zero_le_one, min_le_right _ _⟩)).toJoin
    at heq
  have h1 : (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
      unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero (z, half)).toJoin =
      MetrizableJoin.mid half (iocNegToIoo ⟨0, by norm_num, le_rfl⟩) quarter := by
    dsimp only [z]
    rw [scaledPushCylinderFun_mkUpperAC,
      scaledPushUpperFun_of_le φ w 1 le_rfl unitIntervalShiftHomotopy
        unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero
        (by dsimp [s, half]; norm_num : s.1 ≤ 1 * (half : ℝ))]
    have hm_eq : w.homotopy (0, scaleTime 1 le_rfl half) = half := Subtype.ext <| by
      rw [scaleTime_one_eq]
      change (unitIntervalShiftHomotopy (0, half) : ℝ) = (half : ℝ)
      rw [coe_unitIntervalShiftHomotopy_apply]; dsimp [half]; norm_num
    have h0_eq : (⟨min (1 * (half : ℝ) - s.1) 1,
        le_min (sub_nonneg.mpr (by dsimp [s, half]; norm_num)) zero_le_one,
        min_le_right _ _⟩ : unitInterval) = 0 :=
      Subtype.ext (by dsimp [s, half]; norm_num)
    have hn_eq : (φ ⟨w.homotopy (0, iocPosToIcc s),
        w.notMem_of_pos 0 _ (mem_Ioc.mp s.2).1⟩).1 = quarter := Subtype.ext <| by
      change (unitIntervalShiftHomotopy (0, iocPosToIcc s) : ℝ) / 2 = (quarter : ℝ)
      rw [coe_unitIntervalShiftHomotopy_apply, coe_iocPosToIcc]
      dsimp [s, quarter]; norm_num
    rw [hm_eq, h0_eq, unitIntervalShiftHomotopy_apply_zero, hn_eq]
  have hL : (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
      unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero
      (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
        unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero (z, half),
        threeQuarter)).toJoin =
      MetrizableJoin.mid (1 : unitInterval) (iocNegToIoo ⟨0, by norm_num, le_rfl⟩)
        (1 : unitInterval) := by
    change (scaledPushLowerFun φ w 1 le_rfl unitIntervalShiftHomotopy
        unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero
        _ threeQuarter).toJoin = _
    rw [scaledPushLowerFun_of_mid_le _ _ _ _ _ _ _ h1 le_rfl, scaleTime_one_eq]
    have hm_eq : w.homotopy (half, threeQuarter) = (1 : unitInterval) := Subtype.ext <| by
      change (unitIntervalShiftHomotopy (half, threeQuarter) : ℝ) = ((1 : unitInterval) : ℝ)
      rw [coe_unitIntervalShiftHomotopy_apply]; dsimp [half, threeQuarter]; norm_num
    have hn_eq : unitIntervalShiftHomotopy (quarter, threeQuarter) = (1 : unitInterval) :=
      Subtype.ext <| by
        rw [coe_unitIntervalShiftHomotopy_apply]; dsimp [quarter, threeQuarter]; norm_num
    rw [hm_eq, hn_eq]
  have hsum_eq : (⟨min ((threeQuarter : ℝ) + half) 1,
      le_min (add_nonneg threeQuarter.2.1 half.2.1) zero_le_one,
      min_le_right _ _⟩ : unitInterval) = 1 :=
    Subtype.ext (by dsimp [threeQuarter, half]; norm_num)
  have hR : (scaledPushCylinderFun φ w 1 le_rfl unitIntervalShiftHomotopy
      unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero
      (z, ⟨min ((threeQuarter : ℝ) + half) 1,
        le_min (add_nonneg threeQuarter.2.1 half.2.1) zero_le_one,
        min_le_right _ _⟩)).toJoin =
      MetrizableJoin.mid (1 : unitInterval) (iocNegToIoo ⟨0, by norm_num, le_rfl⟩)
        threeQuarter := by
    rw [hsum_eq]; dsimp only [z]
    rw [scaledPushCylinderFun_mkUpperAC,
      scaledPushUpperFun_of_le φ w 1 le_rfl unitIntervalShiftHomotopy
        unitIntervalShiftHomotopy_apply_zero unitIntervalShiftHomotopy_notMem_zero
        (by dsimp [s]; norm_num : s.1 ≤ 1 * ((1 : unitInterval) : ℝ))]
    have hm_eq : w.homotopy (0, scaleTime 1 le_rfl 1) = (1 : unitInterval) := Subtype.ext <| by
      rw [scaleTime_one_eq]
      change (unitIntervalShiftHomotopy (0, 1) : ℝ) = ((1 : unitInterval) : ℝ)
      rw [coe_unitIntervalShiftHomotopy_apply]; norm_num
    have hn_eq : unitIntervalShiftHomotopy
        ((φ ⟨w.homotopy (0, iocPosToIcc s),
          w.notMem_of_pos 0 _ (mem_Ioc.mp s.2).1⟩).1,
          ⟨min (1 * ((1 : unitInterval) : ℝ) - s.1) 1,
            le_min (sub_nonneg.mpr (by dsimp [s]; norm_num)) zero_le_one,
            min_le_right _ _⟩) = threeQuarter :=
      Subtype.ext <| by
        rw [coe_unitIntervalShiftHomotopy_apply]
        change min ((unitIntervalShiftHomotopy (0, iocPosToIcc s) : ℝ) / 2 +
          min (1 * ((1 : unitInterval) : ℝ) - s.1) 1) 1 = (threeQuarter : ℝ)
        rw [coe_unitIntervalShiftHomotopy_apply, coe_iocPosToIcc]
        dsimp [s, threeQuarter]; norm_num
    rw [hm_eq, hn_eq]
  rw [hL, hR] at heq
  have hr_eq := congrArg (fun k : N ↦ (k : ℝ)) (MetrizableJoin.mid_inj.mp heq).2.2
  dsimp [threeQuarter] at hr_eq; norm_num at hr_eq

end NonAdditivePushCounterexample

section Prop62Part2Additive

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

private lemma min_two_mul_sub_eq {a b s : ℝ} (hs : s ≤ 1) :
    min (2 * a + 2 * b - s) 1 = min (2 * min (a + b) 1 - s) 1 := by
  rcases le_total (a + b) 1 with hab | hab
  · rw [min_eq_left hab, mul_add]
  · rw [min_eq_right hab, mul_one, min_eq_right (by linarith), min_eq_right (by linarith)]

private lemma scaledPushUpperFun_two_add (G : C(N × unitInterval, N))
    (hGadd : IsAdditiveHomotopy G) (hG0 : ∀ n, G (n, 0) = n)
    (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y)
    (m : M) (s : Set.Ioc (0 : ℝ) 1) (r t : unitInterval) :
    scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos
        (scaledPushUpperFun φ w 2 (by norm_num) G hG0 hGpos m s t) r =
      scaledPushUpperFun φ w 2 (by norm_num) G hG0 hGpos m s
        ⟨min ((r : ℝ) + t) 1, le_min (add_nonneg r.2.1 t.2.1) zero_le_one, min_le_right _ _⟩ := by
  let sumRT : unitInterval := ⟨min ((r : ℝ) + t) 1,
    le_min (add_nonneg r.2.1 t.2.1) zero_le_one, min_le_right _ _⟩
  let uR := scaleTime 2 (by norm_num) r
  let uT := scaleTime 2 (by norm_num) t
  let uSum := scaleTime 2 (by norm_num) sumRT
  have hu_add : ∀ m' : M, w.homotopy (w.homotopy (m', uT), uR) = w.homotopy (m', uSum) :=
    fun m' ↦ by
      rw [homotopy_add_apply]; congr 2; exact Subtype.ext (min_scaleTime_add 2 (by norm_num) r t)
  have hG_add_val : ∀ (n' : N) (a b : unitInterval),
      G (G (n', b), a) = G (n',
        ⟨min ((a : ℝ) + b) 1, le_min (add_nonneg a.2.1 b.2.1) zero_le_one, min_le_right _ _⟩) :=
    fun n' a b ↦ (isAdditiveHomotopy_iff G).mp hGadd n' a b
  by_cases h2t : 2 * (t : ℝ) < s.1
  · have h2t_lt1 : 2 * t.1 < 1 := lt_of_lt_of_le h2t (mem_Ioc.mp s.2).2
    have huT_eq : (uT : ℝ) = 2 * t.1 := by dsimp [uT, scaleTime]; exact min_eq_left h2t_lt1.le
    let s' : Set.Ioc (0 : ℝ) 1 :=
      ⟨s.1 - 2 * t.1, sub_pos.mpr h2t, by linarith [(mem_Ioc.mp s.2).2, t.2.1]⟩
    have hfirst := scaledPushUpperFun_of_lt φ w 2 (by norm_num) G hG0 hGpos h2t (m := m)
    have hlow : scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos
        (mkUpperAC φ w (w.homotopy (m, uT)) s') r =
        scaledPushUpperFun φ w 2 (by norm_num) G hG0 hGpos (w.homotopy (m, uT)) s' r :=
      scaledPushCylinderFun_mkUpperAC φ w 2 (by norm_num) G hG0 hGpos _ s' r
    rw [hfirst, hlow]
    by_cases h2r : 2 * (r : ℝ) < s'.1
    · have h2rt_lt : 2 * ((r : ℝ) + t) < s.1 := by dsimp [s'] at h2r; linarith
      have hrt_lt1 : (r : ℝ) + t < 1 := by linarith [(mem_Ioc.mp s.2).2]
      have hsum_eq : (sumRT : ℝ) = r.1 + t.1 := by dsimp [sumRT]; exact min_eq_left hrt_lt1.le
      rw [scaledPushUpperFun_of_lt φ w 2 (by norm_num) G hG0 hGpos h2r,
        scaledPushUpperFun_of_lt φ w 2 (by norm_num) G hG0 hGpos (by rw [hsum_eq]; exact h2rt_lt),
        hu_add]
      congr 1; exact Subtype.ext (by dsimp [s']; rw [min_eq_left hrt_lt1.le]; ring)
    · have hle_r : s'.1 ≤ 2 * (r : ℝ) := le_of_not_gt h2r
      have hsum_ge : s.1 ≤ 2 * (sumRT : ℝ) := by
        dsimp [sumRT]; rcases le_total ((r : ℝ) + t) 1 with hab | hab
        · rw [min_eq_left hab]; dsimp [s'] at hle_r; linarith
        · rw [min_eq_right hab, mul_one]; linarith [(mem_Ioc.mp s.2).2]
      apply ApproachingCylinder.ext
      rw [scaledPushUpperFun_of_le φ w 2 (by norm_num) G hG0 hGpos hle_r,
        scaledPushUpperFun_of_le φ w 2 (by norm_num) G hG0 hGpos hsum_ge, hu_add]
      have hH_eq :
          w.homotopy (w.homotopy (m, uT), iocPosToIcc s') = w.homotopy (m, iocPosToIcc s) := by
        rw [homotopy_add_apply]; congr 2; ext
        · simp only [coe_iocPosToIcc]; dsimp [s']
          rw [huT_eq, sub_add_cancel, min_eq_left (mem_Ioc.mp s.2).2]
      have hφ_eq : (⟨w.homotopy (w.homotopy (m, uT), iocPosToIcc s'),
          w.notMem_of_pos _ _ (mem_Ioc.mp s'.2).1⟩ : ↥(Xᶜ)) =
          ⟨w.homotopy (m, iocPosToIcc s), w.notMem_of_pos m _ (mem_Ioc.mp s.2).1⟩ :=
        Subtype.ext hH_eq
      rw [hφ_eq]
      have hd_eq : (⟨min (2 * (r : ℝ) - s'.1) 1,
          le_min (sub_nonneg.mpr hle_r) zero_le_one, min_le_right _ _⟩ : unitInterval) =
          ⟨min (2 * (sumRT : ℝ) - s.1) 1,
            le_min (sub_nonneg.mpr hsum_ge) zero_le_one, min_le_right _ _⟩ := Subtype.ext <| by
        dsimp [s', sumRT]
        rw [show 2 * (r : ℝ) - (s.1 - 2 * t.1) = 2 * r.1 + 2 * t.1 - s.1 by ring]
        exact min_two_mul_sub_eq (mem_Ioc.mp s.2).2
      rw [hd_eq]
  · have hle_t : s.1 ≤ 2 * (t : ℝ) := le_of_not_gt h2t
    have hsum_ge : s.1 ≤ 2 * (sumRT : ℝ) := by
      dsimp [sumRT]; rcases le_total ((r : ℝ) + t) 1 with hab | hab
      · rw [min_eq_left hab]; linarith [r.2.1]
      · rw [min_eq_right hab, mul_one]; linarith [(mem_Ioc.mp s.2).2]
    have hfirst := scaledPushUpperFun_of_le φ w 2 (by norm_num) G hG0 hGpos hle_t (m := m)
    apply ApproachingCylinder.ext
    rw [scaledPushLowerFun_of_mid_le φ w 2 (by norm_num) G hG0 hGpos hfirst le_rfl r,
      scaledPushUpperFun_of_le φ w 2 (by norm_num) G hG0 hGpos hsum_ge, hu_add, hG_add_val]
    have hd_eq : (⟨min ((uR : ℝ) + min (2 * (t : ℝ) - s.1) 1) 1,
        le_min (add_nonneg uR.2.1 (le_min (sub_nonneg.mpr hle_t) zero_le_one)) zero_le_one,
        min_le_right _ _⟩ : unitInterval) =
        ⟨min (2 * (sumRT : ℝ) - s.1) 1,
          le_min (sub_nonneg.mpr hsum_ge) zero_le_one, min_le_right _ _⟩ := Subtype.ext <| by
      dsimp [uR, scaleTime, sumRT]
      rw [min_add_min_eq (mul_nonneg (by norm_num) r.2.1) (sub_nonneg.mpr hle_t),
        show 2 * (r : ℝ) + (2 * t.1 - s.1) = 2 * r.1 + 2 * t.1 - s.1 by ring]
      exact min_two_mul_sub_eq (mem_Ioc.mp s.2).2
    rw [hd_eq]

private lemma scaledPushCylinderHomotopy_two_additive [MetrizableSpace M] [MetrizableSpace N]
    (G : C(N × unitInterval, N)) (hGadd : IsAdditiveHomotopy G)
    (hG0 : ∀ n, G (n, 0) = n) (hGpos : ∀ n (t : unitInterval), 0 < (t : ℝ) → G (n, t) ∉ Y) :
    IsAdditiveHomotopy
      (scaledPushCylinderHomotopy φ w 2 (by norm_num : (1 : ℝ) ≤ 2) G hG0 hGpos) := by
  rw [isAdditiveHomotopy_iff]
  intro z r t
  let sumRT : unitInterval := ⟨min ((r : ℝ) + t) 1,
    le_min (add_nonneg r.2.1 t.2.1) zero_le_one, min_le_right _ _⟩
  let uR := scaleTime 2 (by norm_num) r
  let uT := scaleTime 2 (by norm_num) t
  let uSum := scaleTime 2 (by norm_num) sumRT
  have hu_add : ∀ m : M, w.homotopy (w.homotopy (m, uT), uR) = w.homotopy (m, uSum) := fun m ↦ by
    rw [homotopy_add_apply]; congr 2; exact Subtype.ext (min_scaleTime_add 2 (by norm_num) r t)
  have hG_add : ∀ n : N, G (G (n, uT), uR) = G (n, uSum) := fun n ↦ by
    rw [(isAdditiveHomotopy_iff G).mp hGadd]
    congr 2; exact Subtype.ext (min_scaleTime_add 2 (by norm_num) r t)
  apply ApproachingCylinder.ext
  change (scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos
      (scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos z t) r).toJoin =
    (scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos z sumRT).toJoin
  rcases (mem_approachingCylinderSet_iff φ w).mp z.toJoin_mem with
    ⟨m, h⟩ | ⟨n, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, hmn, h⟩
  · have hze : z = mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩ :=
      ApproachingCylinder.ext (by rw [toJoin_mkUpperAC_one, h])
    rw [hze]
    change (scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos
        (scaledPushCylinderFun φ w 2 (by norm_num) G hG0 hGpos
          (mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩, t)) r).toJoin =
      (scaledPushCylinderFun φ w 2 (by norm_num) G hG0 hGpos
        (mkUpperAC φ w m ⟨1, zero_lt_one, le_rfl⟩, sumRT)).toJoin
    rw [scaledPushCylinderFun_mkUpperAC, scaledPushCylinderFun_mkUpperAC,
      scaledPushUpperFun_two_add φ w G hGadd hG0 hGpos]
  · have ht1 := scaledPushLowerFun_of_right φ w 2 (by norm_num) G hG0 hGpos h t
    have h1 := scaledPushLowerFun_of_right φ w 2 (by norm_num) G hG0 hGpos ht1 r
    rw [h1, scaledPushLowerFun_of_right φ w 2 (by norm_num) G hG0 hGpos h sumRT, hG_add]
  · let s' : Set.Ioc (0 : ℝ) 1 := ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩
    have hze : z = mkUpperAC φ w m s' := ApproachingCylinder.ext
      (by rw [toJoin_mkUpperAC_of_lt φ w m (mem_Ioo.mp s.2).2, h]; rfl)
    rw [hze]
    change (scaledPushLowerFun φ w 2 (by norm_num) G hG0 hGpos
        (scaledPushCylinderFun φ w 2 (by norm_num) G hG0 hGpos
          (mkUpperAC φ w m s', t)) r).toJoin =
      (scaledPushCylinderFun φ w 2 (by norm_num) G hG0 hGpos (mkUpperAC φ w m s', sumRT)).toJoin
    rw [scaledPushCylinderFun_mkUpperAC, scaledPushCylinderFun_mkUpperAC,
      scaledPushUpperFun_two_add φ w G hGadd hG0 hGpos]
  · have ht1 := scaledPushLowerFun_of_mid_le φ w 2 (by norm_num) G hG0 hGpos h (mem_Ioc.mp s.2).2 t
    have h1 := scaledPushLowerFun_of_mid_le φ w 2 (by norm_num) G hG0 hGpos ht1 (mem_Ioc.mp s.2).2 r
    rw [h1, scaledPushLowerFun_of_mid_le φ w 2 (by norm_num) G hG0 hGpos h (mem_Ioc.mp s.2).2 sumRT,
      hu_add, hG_add]

/-- **Proposition 6.3(2b)** (`fSh_frac.tex:1635-1636, 1715-1716`): if `M` and `N` are metrizable
and `Y` is additively deformation-negligible in `N`, then `fineShapeSub φ w` is additively
deformation-negligible in `ApproachingCylinder φ w`. (Witnessed via the speed-2 rescaled
cylinder homotopy `scaledPushCylinderHomotopy φ w 2`, contrasting with the unrescaled
homotopy documented in `pushCylinder_not_additive`.) -/
theorem isAdditiveDeformationNegligible_fineShapeSub [MetrizableSpace M] [MetrizableSpace N]
    (hY : IsAdditiveDeformationNegligible Y) :
    IsAdditiveDeformationNegligible (fineShapeSub φ w) := by
  obtain ⟨G, hGadd, hG0, hGpos⟩ := hY.exists_homotopy
  refine (isAdditiveDeformationNegligible_iff _).mpr
    ⟨isClosed_fineShapeSub φ w hY.isClosed,
      scaledPushCylinderHomotopy φ w 2 (by norm_num) G hG0 hGpos,
      scaledPushCylinderHomotopy_two_additive φ w G hGadd hG0 hGpos,
      scaledPushCylinderFun_apply_zero φ w 2 (by norm_num) G hG0 hGpos,
      scaledPushCylinderFun_notMem_of_pos φ w 2 (by norm_num) G hG0 hGpos⟩

end Prop62Part2Additive

end Papers.arxiv_2311_11624

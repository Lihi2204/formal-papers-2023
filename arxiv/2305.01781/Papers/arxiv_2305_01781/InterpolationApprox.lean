module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# $L^2$ Approximation by Uniform Piecewise Linear Interpolation (`arXiv:2305.01781v1`, Lemma 7.1)

Formalizes Lemma 7.1 (`\label{lm1}`, `template.tex:752–756`): bounded measurable functions on
$[0, T]$ that are piecewise continuous outside finitely many subintervals of arbitrarily small
total length are approximated in $L^2[0, T]$ by uniform piecewise linear interpolants.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2305_01781


/-- Lemma 7.1 (`\label{lm1}`, `template.tex:752–756`): for any bounded measurable function
$v \in L^\infty[0, T]$ that is piecewise continuous outside finitely many intervals of arbitrarily
small total length, its uniform piecewise linear interpolants converge to $v$ in $L^2[0, T]$. -/
theorem lemma71_piecewiseLinear_L2_approx {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)))
    (hv_bdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, |v t| ≤ M)
    (hv_pc : ∀ δ : ℝ, 0 < δ → ∃ (r : ℕ) (a b : Fin r → ℝ) (S : Finset ℝ),
      (∑ j : Fin r, max 0 (b j - a j)) ≤ δ ∧
      ContinuousOn v ((Icc 0 T \ ⋃ j : Fin r, Ioo (a j) (b j)) \ (S : Set ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ hN : 0 < N,
      ∫ t in (0 : ℝ)..T,
        ((IntervalSubdivision.uniform hT N hN).piecewiseLinear v t - v t) ^ 2 ≤ ε := by
  intro ε hε; rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact ⟨0, fun N _ hN ↦ by simp [hε.le]⟩
  obtain ⟨M₀, hM₀⟩ := hv_bdd; let M : ℝ := max M₀ 0
  have hv_le : ∀ t ∈ Icc 0 T, |v t| ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)
  let C : ℝ := 4 * M ^ 2 + 1; have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (6 * C); have hδ_pos : 0 < δ := by positivity
  obtain ⟨r, a, b, S, hlen, hv_cont⟩ := hv_pc δ hδ_pos
  let ρ : ℝ := δ / (2 * ((S.card : ℝ) + 1)); have hρ_pos : 0 < ρ := by positivity
  let B : Set ℝ := (⋃ j : Fin r, Ioo (a j) (b j)) ∪ (⋃ s ∈ S, Ioo (s - ρ) (s + ρ))
  have hB_open : IsOpen B :=
    (isOpen_iUnion fun _ ↦ isOpen_Ioo).union (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  let K : Set ℝ := Icc 0 T \ B
  have hK_uc : UniformContinuousOn v K :=
    (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hB_open.isClosed_compl) Set.sdiff_subset
      ).uniformContinuousOn_of_continuous (hv_cont.mono fun t ⟨ht_icc, htB⟩ ↦
        ⟨⟨ht_icc, fun ht1 ↦ htB (Or.inl ht1)⟩, fun htS ↦ htB (Or.inr
          (mem_iUnion₂.mpr ⟨t, htS, sub_lt_self t hρ_pos, lt_add_of_pos_right t hρ_pos⟩))⟩)
  let η : ℝ := min 1 (ε / (2 * T)); have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_sq : η ^ 2 ≤ ε / (2 * T) := (show η ^ 2 = η * η from sq η) ▸
    (mul_le_mul (min_le_left _ _) (min_le_right _ _) hη_pos.le zero_le_one).trans_eq (one_mul _)
  obtain ⟨δu, hδu_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hK_uc η hη_pos
  let dMin := min (δu / 2) (δ / (2 * ((r : ℝ) + (S.card : ℝ) + 1)))
  have hdMin_pos : 0 < dMin := lt_min (half_pos hδu_pos) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / dMin); refine ⟨N₀, fun N hN_gt hN ↦ ?_⟩
  let P := IntervalSubdivision.uniform hT N hN
  have hmesh_lt : P.mesh < dMin := by
    rw [IntervalSubdivision.mesh_uniform hT N hN, div_lt_iff₀ (Nat.cast_pos.mpr hN)]
    linarith [(div_lt_iff₀ hdMin_pos).mp (hN₀.trans (Nat.cast_lt.mpr hN_gt))]
  have hmesh_lt1 : P.mesh < δu :=
    hmesh_lt.trans_le ((min_le_left _ _).trans (half_lt_self hδu_pos).le)
  have hmesh_lt2 : 2 * ((r : ℝ) + (S.card : ℝ)) * P.mesh ≤ δ := by
    have hd : P.mesh ≤ δ / (2 * ((r : ℝ) + (S.card : ℝ) + 1)) :=
      hmesh_lt.le.trans (min_le_right _ _)
    calc 2 * ((r : ℝ) + (S.card : ℝ)) * P.mesh
        ≤ 2 * ((r : ℝ) + (S.card : ℝ)) * (δ / (2 * ((r : ℝ) + (S.card : ℝ) + 1))) := by gcongr
      _ ≤ 2 * ((r : ℝ) + (S.card : ℝ) + 1) * (δ / (2 * ((r : ℝ) + (S.card : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right
            (show 2 * ((r : ℝ) + (S.card : ℝ)) ≤ 2 * ((r : ℝ) + (S.card : ℝ) + 1) by linarith)
            (by positivity)
      _ = δ := by field_simp [show (2 * ((r : ℝ) + (S.card : ℝ) + 1) : ℝ) ≠ 0 by positivity]
  let h := P.mesh
  let U : Set ℝ :=
    (⋃ j : Fin r, Ioo (a j - h) (b j + h)) ∪ (⋃ s ∈ S, Ioo (s - ρ - h) (s + ρ + h))
  have hU_meas : MeasurableSet U :=
    ((isOpen_iUnion fun _ ↦ isOpen_Ioo).union (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)).measurableSet
  let L := P.piecewiseLinear v
  have hg_bdd : ∀ t ∈ Icc 0 T, (L t - v t) ^ 2 ≤ 4 * M ^ 2 := fun t ht ↦ by
    have hL : |L t| ≤ M := abs_le.mpr (P.mapsTo_piecewiseLinear_of_convex (convex_Icc (-M) M)
      (fun u hu ↦ abs_le.mp (hv_le u hu)) ht)
    have habs : |L t - v t| ≤ 2 * M := (abs_sub (L t) (v t)).trans (by linarith [hL, hv_le t ht])
    exact (sq_abs (L t - v t)).symm ▸
      (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
  have hg_good : ∀ t ∈ Icc 0 T \ U, (L t - v t) ^ 2 ≤ η ^ 2 := by
    rintro t ⟨ht_icc, htU⟩; let i := P.cellIdx t; have hi := P.mem_Icc_cellIdx ht_icc
    have hnB : ∀ y : ℝ, |y - t| ≤ h → y ∉ B := fun y hy hyB ↦ htU (by
      rw [abs_sub_le_iff] at hy; rcases hyB with hy1 | hy2
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hy1
        exact Or.inl (mem_iUnion.mpr ⟨j, by linarith [hj.1], by linarith [hj.2]⟩)
      · obtain ⟨s, hs, hsm⟩ := mem_iUnion₂.mp hy2
        exact Or.inr (mem_iUnion₂.mpr ⟨s, hs, by linarith [hsm.1], by linarith [hsm.2]⟩))
    have hpt1 : P.pts i.castSucc ∈ K := ⟨P.pts_mem_Icc i.castSucc, hnB _ (by
      rw [abs_of_nonpos (sub_nonpos.mpr hi.1), neg_sub]
      exact (sub_le_sub_right hi.2 _).trans (P.sub_le_mesh i))⟩
    have hpt2 : P.pts i.succ ∈ K := ⟨P.pts_mem_Icc i.succ, hnB _ (by
      rw [abs_of_nonneg (sub_nonneg.mpr hi.2)]
      exact (sub_le_sub_left hi.1 _).trans (P.sub_le_mesh i))⟩
    have htK : t ∈ K := ⟨ht_icc, hnB t (by simpa using P.mesh_nonneg)⟩
    have hv_box : ∀ p ∈ K, dist p t < δu → v p ∈ Icc (v t - η) (v t + η) := fun p hp hd ↦ by
      have h1 := huc p hp t htK hd; rw [Real.dist_eq, abs_lt] at h1
      exact ⟨by linarith, by linarith⟩
    have hv1 := hv_box _ hpt1 (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.1), neg_sub]
      exact ((sub_le_sub_right hi.2 _).trans (P.sub_le_mesh i)).trans_lt hmesh_lt1)
    have hv2 := hv_box _ hpt2 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.2)]
      exact ((sub_le_sub_left hi.1 _).trans (P.sub_le_mesh i)).trans_lt hmesh_lt1)
    have hLm : L t ∈ Icc (v t - η) (v t + η) := by
      change P.piecewiseLinear v t ∈ _; rw [P.piecewiseLinear_eq_lineMap v i hi]
      exact (convex_Icc (v t - η) (v t + η)).lineMap_mem hv1 hv2
        (P.subintervalRatio_mem_Icc i hi)
    exact (sq_abs (L t - v t)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hLm.1], by linarith [hLm.2]⟩) 2
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hμ_fin : μ U < ⊤ :=
    (measure_mono (Set.subset_univ U)).trans_lt (by simp [μ, Real.volume_Icc])
  have hμ_real : μ.real U ≤ 3 * δ := by
    have hnn := P.mesh_nonneg
    have hm1 : volume (⋃ j : Fin r, Ioo (a j - h) (b j + h)) ≤
        ENNReal.ofReal (∑ j : Fin r, (max 0 (b j - a j) + 2 * h)) :=
      (measure_iUnion_fintype_le volume _).trans ((Finset.sum_le_sum fun j _ ↦ by
        rw [Real.volume_Ioo]; refine ENNReal.ofReal_le_ofReal ?_
        linarith [le_max_right (0 : ℝ) (b j - a j)]).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm)
    have hm2 : volume (⋃ s ∈ S, Ioo (s - ρ - h) (s + ρ + h)) ≤
        ENNReal.ofReal (∑ _s ∈ S, (2 * ρ + 2 * h)) :=
      (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm)
    have htot : volume U ≤ ENNReal.ofReal
        ((∑ j : Fin r, (max 0 (b j - a j) + 2 * h)) + ∑ _s ∈ S, (2 * ρ + 2 * h)) := by
      refine (measure_union_le _ _).trans ?_
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      exact add_le_add hm1 hm2
    have hr := ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((Measure.restrict_apply_le (Icc 0 T) U).trans htot)
    have h2 : ∑ _s ∈ S, (2 * ρ : ℝ) ≤ δ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc (S.card : ℝ) * (2 * ρ) = 2 * (S.card : ℝ) * (δ / (2 * ((S.card : ℝ) + 1))) := by ring
        _ ≤ 2 * ((S.card : ℝ) + 1) * (δ / (2 * ((S.card : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right
              (show 2 * (S.card : ℝ) ≤ 2 * ((S.card : ℝ) + 1) by linarith) (by positivity)
        _ = δ := by field_simp [show (2 * ((S.card : ℝ) + 1) : ℝ) ≠ 0 by positivity]
    have hcalc : (∑ j : Fin r, (max 0 (b j - a j) + 2 * h)) + ∑ _s ∈ S, (2 * ρ + 2 * h) =
        (∑ j : Fin r, max 0 (b j - a j)) + (∑ _s ∈ S, 2 * ρ) +
          2 * ((r : ℝ) + (S.card : ℝ)) * h := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hμr : μ.real U = (μ U).toReal := rfl
    linarith
  let g : ℝ → ℝ := fun t ↦ (L t - v t) ^ 2
  have hg_int : Integrable g μ :=
    (memLp_top_of_bound
      ((((P.continuous_piecewiseLinear v).aestronglyMeasurable).sub hv_meas).pow 2)
      (4 * M ^ 2) (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_bdd t ht)).integrable le_top
  rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← integral_add_compl hU_meas hg_int]
  have hint1 : ∫ t in U, g t ∂μ ≤ ε / 2 := by
    have hle := setIntegral_mono_ae_restrict hg_int.integrableOn
      (integrableOn_const (C := 4 * M ^ 2) (hs := hμ_fin.ne))
      (ae_restrict_of_ae (ae_restrict_of_forall_mem measurableSet_Icc hg_bdd))
    rw [setIntegral_const, smul_eq_mul] at hle
    calc ∫ t in U, g t ∂μ ≤ μ.real U * (4 * M ^ 2) := hle
      _ ≤ (3 * δ) * C :=
          mul_le_mul hμ_real (by dsimp [C]; linarith) (by positivity) (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp [hC_pos.ne']; norm_num
  have hint2 : ∫ t in Uᶜ, g t ∂μ ≤ ε / 2 := by
    have hμc_fin : μ Uᶜ < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (by simp [μ, Real.volume_Icc])
    have hle := setIntegral_mono_ae_restrict hg_int.integrableOn
      (integrableOn_const (C := η ^ 2) (hs := hμc_fin.ne))
      (by filter_upwards [ae_restrict_mem hU_meas.compl,
            ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with t htU ht_icc
          exact hg_good t ⟨ht_icc, htU⟩)
    rw [setIntegral_const, smul_eq_mul] at hle
    have hμc_le : μ.real Uᶜ ≤ T := (ENNReal.toReal_mono (by simp [μ, Real.volume_Icc])
      (measure_mono (Set.subset_univ _))).trans_eq (by simp [μ, Real.volume_Icc, hT])
    calc ∫ t in Uᶜ, g t ∂μ ≤ μ.real Uᶜ * η ^ 2 := hle
      _ ≤ T * (ε / (2 * T)) := mul_le_mul hμc_le hη_sq (sq_nonneg _) hT
      _ = ε / 2 := by field_simp [hT_pos.ne']
  linarith

end Papers.arxiv_2305_01781

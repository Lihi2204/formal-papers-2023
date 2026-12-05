module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.LpBalls

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic

/-!
# Inner-Convexity Ratio `ci` on $\ell^p(\mathbb{R}^2)$ Unit Balls

This companion module to `Papers.arxiv-2306.02041.LpBalls` formalizes the inner-convexity ratio
$m_{\mathrm{CI}}$ from Section 4.2 and Table 1 of Abel Douzal and Ferdinand Jacobé de Naurois,
*Continuous Convexity Measures* (arXiv:2306.02041v1) on the $\ell^p(\mathbb{R}^2)$ unit balls
$L_p$ via double Steiner symmetrization (with $m_{\mathrm{prob}}$ treated in
`Papers.arxiv-2306.02041.LpBallsProb`).

## Main declarations

- `ConvexityMeasure.ci_lpBall`: exact value
  $m_{\mathrm{CI}}(L_p) = 2^{2 - 2/p} p \Gamma(2/p) / \Gamma(1/p)^2$ for $0 < p \le 1$.
- `ConvexityMeasure.ci_lpBall_strictMono`: strict monotonicity on $(0, 1]$.
- `ConvexityMeasure.tendsto_ci_lpBall_zero`: $m_{\mathrm{CI}}(L_p) \to 0$ as $p \to 0^+$.
- `ConvexityMeasure.erratum_ci_lpBall_second_witness`: refutes the second printed formula
  $2^{2 - 1/p} p / m_{\mathrm{CE}}(L_p)$ at $p = 1/2$.
- `ConvexityMeasure.volumeReal_lpBall_ge_sqrt`: asymptotic area lower bound
  $\frac{1}{\sqrt{p}} 2^{-2/p} \le \mathrm{Area}(L_p)$ for $0 < p \le 1/4$.

## Source correspondence

References to arXiv:2306.02041v1 (`main_eng.tex`):
- Section 4.2 (lines 316–368) and Table 1 (line 426): exact value, monotonicity, and $p \to 0^+$
  limit of $m_{\mathrm{CI}}(L_p)$.

## Formalization Notes

- Section 4.2 (line 367): counterexample refuting the second printed formula
  $2^{2 - 1/p} p / m_{\mathrm{CE}}(L_p)$ for $m_{\mathrm{CI}}(L_p)$ at $p = 1/2$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace ProbabilityTheory
open scoped TopologicalSpace.NonemptyCompacts ENNReal NNReal Pointwise RealInnerProductSpace
open scoped TopologicalSpace.NonemptyCompacts
    Topology

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Local Planar Helpers -/

private noncomputable def lpEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_lpEquivProd :
    MeasurePreserving lpEquivProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private def signBool (b : Bool) : ℝ := if b then 1 else -1

private lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> simp [signBool]

private noncomputable def quadFlip (a b : Bool) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![signBool a * x 0, signBool b * x 1]
  invFun x := WithLp.toLp 2 ![signBool a * x 0, signBool b * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv x := by ext i; fin_cases i <;> dsimp <;> simp [← mul_assoc, signBool_mul_self]
  right_inv x := by ext i; fin_cases i <;> dsimp <;> simp [← mul_assoc, signBool_mul_self]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![signBool a * x 0, signBool b * x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      dsimp [signBool]; split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def swapCoords :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![x 1, x 0]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [add_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_single_fin2 (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-! ### Part 7: `ci` on `lpBall` -/

private lemma scaledDiamond_subset_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ((2 : ℝ) ^ (1 - 1 / p) • (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hy
  rw [SetLike.mem_coe, mem_lpBall]
  let c : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos two_pos _
  have hconc := Real.concaveOn_rpow hp.le hp1
  have hmid := hconc.2 (Set.mem_Ici.mpr (abs_nonneg (y 0)))
    (Set.mem_Ici.mpr (abs_nonneg (y 1))) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmid
  have hhalf : (1 / 2 * |y 0| + 1 / 2 * |y 1|) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp.le
  have hsum : |y 0| ^ p + |y 1| ^ p ≤ 2 * (1 / 2 : ℝ) ^ p := by linarith
  have hcp : c ^ p = 2 ^ (p - 1) := by
    dsimp [c]
    rw [← Real.rpow_mul zero_le_two]
    congr 1
    field_simp
  have hmul_pow : (2 : ℝ) ^ (p - 1) * (2 * (1 / 2 : ℝ) ^ p) = 1 := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_sub two_pos, Real.rpow_one]
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
    field_simp
  change |c * y 0| ^ p + |c * y 1| ^ p ≤ 1
  rw [abs_mul, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _),
    Real.mul_rpow hc.le (abs_nonneg _), ← mul_add, hcp]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg zero_le_two _)).trans hmul_pow.le

private lemma volumeReal_smul_lpBall_one (c : ℝ) :
    volume.real (c • (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2)))) = 2 * c ^ 2 := by
  rw [Measure.real, Measure.addHaar_smul volume c,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp,
    abs_of_nonneg (sq_nonneg c), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c),
    ← Measure.real, volumeReal_lpBall_one]
  ring

private lemma steinerSymmetrization_e0_lpBall_subset {p : ℝ} (hp : 0 < p) :
    TauCeti.steinerSymmetrization (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (norm_single_fin2 0) (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := norm_single_fin2 0
  intro x hx
  rw [TauCeti.mem_steinerSymmetrization_iff e0 he0, Metric.mem_eball, edist_zero_right,
    Real.eNorm_eq_ofReal_abs] at hx
  have hinner : ⟪e0, x⟫ = x 0 := by simp [e0, PiLp.inner_apply]
  rw [hinner] at hx
  have h1 : |x 1| < 1 := by
    by_contra! hge
    have hvol0 : volume {t : ℝ | x + t • e0 ∈ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))} =
        0 := by
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hsub : {t : ℝ | x + t • e0 ∈ (lpBall p hp : Set _)} ⊆ {-x 0} := by
          intro t ht
          rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_lpBall] at ht
          have ht0 : |x 0 + t| ^ p = 0 := by
            have h1p : |x 1| ^ p = 1 := by rw [← heq, Real.one_rpow]
            have hx1 : (x + t • e0) 1 = x 1 := by simp [e0]
            have hx0 : (x + t • e0) 0 = x 0 + t := by simp [e0]
            rw [hx0, hx1, h1p] at ht
            exact le_antisymm (by linarith) (Real.rpow_nonneg (abs_nonneg _) p)
          have h0 : x 0 + t = 0 := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp ht0)
          simp only [Set.mem_singleton_iff]; linarith
        exact measure_mono_null hsub (measure_singleton _)
      · have h1p : 1 < |x 1| ^ p := Real.one_lt_rpow hgt hp
        have hemp : {t : ℝ | x + t • e0 ∈ (lpBall p hp : Set _)} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_lpBall, Set.mem_empty_iff_false,
            iff_false, not_le]
          have hx1 : (x + t • e0) 1 = x 1 := by simp [e0]
          rw [hx1]
          linarith [Real.rpow_nonneg (abs_nonneg ((x + t • e0) 0)) p]
        rw [hemp, measure_empty]
    rw [hvol0, ENNReal.zero_div] at hx
    exact absurd hx (not_lt_of_ge bot_le)
  have hx1p : |x 1| ^ p < 1 := Real.rpow_lt_one (abs_nonneg _) h1 hp
  let R : ℝ := (1 - |x 1| ^ p) ^ (1 / p)
  have hR : 0 ≤ R := Real.rpow_nonneg (sub_nonneg.mpr hx1p.le) _
  have hset : {t : ℝ | x + t • e0 ∈ (lpBall p hp : Set _)} = Icc (-x 0 - R) (-x 0 + R) := by
    ext t
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_lpBall, mem_Icc, R]
    have hx0 : (x + t • e0) 0 = x 0 + t := by simp [e0]
    have hx1 : (x + t • e0) 1 = x 1 := by simp [e0]
    rw [hx0, hx1, ← le_sub_iff_add_le,
      show (-x 0 - (1 - |x 1| ^ p) ^ (1 / p) ≤ t ∧ t ≤ -x 0 + (1 - |x 1| ^ p) ^ (1 / p)) ↔
        |x 0 + t| ≤ (1 - |x 1| ^ p) ^ (1 / p) by
          rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith]
    constructor
    · intro ht
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) ht (one_div_pos.mpr hp).le
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrp
    · intro ht
      have hrp := Real.rpow_le_rpow (abs_nonneg _) ht hp.le
      rwa [← Real.rpow_mul (sub_nonneg.mpr hx1p.le),
        one_div_mul_cancel hp.ne', Real.rpow_one] at hrp
  have hvol : volume {t : ℝ | x + t • e0 ∈ (lpBall p hp : Set _)} = ENNReal.ofReal (2 * R) := by
    rw [hset, Real.volume_Icc]
    congr 1; ring
  have hhalf_eq : ENNReal.ofReal (2 * R) / 2 = ENNReal.ofReal R := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [hvol, hhalf_eq,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (sub_pos.mpr hx1p) _)] at hx
  rw [SetLike.mem_coe, mem_lpBall]
  have hxp := Real.rpow_lt_rpow (abs_nonneg _) hx hp
  rw [← Real.rpow_mul (sub_nonneg.mpr hx1p.le), one_div_mul_cancel hp.ne', Real.rpow_one] at hxp
  linarith

private lemma steinerSymmetrization_e1_lpBall_subset {p : ℝ} (hp : 0 < p) :
    TauCeti.steinerSymmetrization (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (norm_single_fin2 1) (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := norm_single_fin2 0
  have hswap_e0 : swapCoords e0 = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [swapCoords, e0]
  have hswap_ball : swapCoords '' (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) =
      (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨swapCoords.symm x, ?_, by simp⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_lpBall] at hy ⊢
      simpa [swapCoords, add_comm] using hy
    · have hs : swapCoords.symm x = swapCoords x := rfl
      rw [hs, SetLike.mem_coe, mem_lpBall]
      rw [SetLike.mem_coe, mem_lpBall] at hx
      simpa [swapCoords, add_comm] using hx
  have himg := TauCeti.steinerSymmetrization_image_linearIsometryEquiv e0 he0 swapCoords
    (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))
  simp only [hswap_e0, hswap_ball] at himg
  rw [himg]
  rintro _ ⟨y, hy, rfl⟩
  rw [← hswap_ball]
  exact Set.mem_image_of_mem _ (steinerSymmetrization_e0_lpBall_subset hp hy)

private lemma quadFlip_eq_reflection_e0 :
    ⇑(quadFlip false true) = ⇑(ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))ᗮ.reflection := by
  ext x i
  have hrep : ∀ z : EuclideanSpace ℝ (Fin 2),
      (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))ᗮ.reflection z =
        z - (2 * z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := fun z ↦ by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [norm_single_fin2 0]
    have hinner : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z⟫ = z 0 := by
      simp [PiLp.inner_apply]
    rw [hinner]
    module
  rw [hrep]
  fin_cases i
  · simp [quadFlip, signBool]; ring
  · simp [quadFlip, signBool]

private lemma quadFlip_eq_reflection_e1 :
    ⇑(quadFlip true false) = ⇑(ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))ᗮ.reflection := by
  ext x i
  have hrep : ∀ z : EuclideanSpace ℝ (Fin 2),
      (ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))ᗮ.reflection z =
        z - (2 * z 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun z ↦ by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [norm_single_fin2 1]
    have hinner : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), z⟫ = z 1 := by
      simp [PiLp.inner_apply]
    rw [hinner]
    module
  rw [hrep]
  fin_cases i
  · simp [quadFlip, signBool]
  · simp [quadFlip, signBool]; ring

private lemma exists_nonzero_coords_of_volume_pos {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : 0 < volume K) : ∃ w ∈ K, w 0 ≠ 0 ∧ w 1 ≠ 0 := by
  by_contra! hzero
  have hsub_axes : K ⊆ lpEquivProd ⁻¹' ({z : ℝ × ℝ | z.1 = 0} ∪ {z : ℝ × ℝ | z.2 = 0}) := by
    intro x hx
    rcases em (x 0 = 0) with hx0 | hx0
    · exact Or.inl hx0
    · exact Or.inr (hzero x hx hx0)
  have hnull0 : volume {z : ℝ × ℝ | z.1 = 0} = 0 := by
    have hpre : {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext ⟨a, b⟩; simp
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hnull1 : volume {z : ℝ × ℝ | z.2 = 0} = 0 := by
    have hpre : {z : ℝ × ℝ | z.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨a, b⟩; simp
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hK0 : volume K = 0 := by
    refine measure_mono_null hsub_axes ?_
    rw [measurePreserving_lpEquivProd.measure_preimage
      (((isClosed_eq continuous_fst continuous_const).measurableSet.union
        (isClosed_eq continuous_snd continuous_const).measurableSet)).nullMeasurableSet]
    exact measure_union_null hnull0 hnull1
  exact hK.ne' hK0

private lemma symmetric_convex_compact_area_le {p : ℝ} (hp : 0 < p)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))) (hK_pos : 0 < volume K)
    (hR0 : ∀ x ∈ K, quadFlip false true x ∈ K)
    (hR1 : ∀ x ∈ K, quadFlip true false x ∈ K) :
    volume.real K ≤ 2 ^ (3 - 2 / p) := by
  obtain ⟨w, hwK, hw0, hw1⟩ := exists_nonzero_coords_of_volume_pos hK_pos
  have hcont_obj : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0| * |z 1|) :=
    (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).mul
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
  obtain ⟨z, hzK, hz_max⟩ := hK_comp.exists_isMaxOn ⟨w, hwK⟩ hcont_obj.continuousOn
  have hz_pos : 0 < |z 0| * |z 1| :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr hw0) (abs_pos.mpr hw1)) (hz_max hwK)
  let x_star : ℝ := |z 0|
  let y_star : ℝ := |z 1|
  have hx_star : 0 < x_star :=
    (mul_pos_iff_of_pos_right (abs_pos.mpr (by intro h; simp [h] at hz_pos))).mp hz_pos
  have hy_star : 0 < y_star := (mul_pos_iff_of_pos_left hx_star).mp hz_pos
  let foldAbs (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    let u1 := if 0 ≤ u 0 then u else quadFlip false true u
    if 0 ≤ u1 1 then u1 else quadFlip true false u1
  have hfold_mem : ∀ u ∈ K, foldAbs u ∈ K := fun u hu ↦ by
    dsimp [foldAbs]
    split_ifs <;> first | exact hu | exact hR0 u hu | exact hR1 _ hu | exact hR1 _ (hR0 u hu)
  have hfold0 : ∀ u, (foldAbs u) 0 = |u 0| := fun u ↦ by
    by_cases h0 : 0 ≤ u 0 <;> by_cases h1 : 0 ≤ u 1
    · simp [foldAbs, h0, h1, abs_of_nonneg]
    · simp [foldAbs, quadFlip, signBool, h0, h1, abs_of_nonneg]
    · simp [foldAbs, quadFlip, signBool, h0, h1, abs_of_neg (not_le.mp h0)]
    · simp [foldAbs, quadFlip, signBool, h0, h1, abs_of_neg (not_le.mp h0)]
  have hfold1 : ∀ u, (foldAbs u) 1 = |u 1| := fun u ↦ by
    by_cases h0 : 0 ≤ u 0 <;> by_cases h1 : 0 ≤ u 1
    · simp [foldAbs, h0, h1, abs_of_nonneg]
    · simp [foldAbs, quadFlip, signBool, h0, h1, abs_of_neg (not_le.mp h1)]
    · simp [foldAbs, quadFlip, signBool, h0, h1, abs_of_nonneg]
    · simp [foldAbs, quadFlip, signBool, h0, h1, abs_of_neg (not_le.mp h1)]
  let z_star : EuclideanSpace ℝ (Fin 2) := foldAbs z
  have hz_star_K : z_star ∈ K := hfold_mem z hzK
  have hlin_bound : ∀ u ∈ K, |u 0| * y_star + x_star * |u 1| ≤ 2 * x_star * y_star := by
    intro u huK
    let u' := foldAbs u
    have hpoly : ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - t) * (|u 0| * y_star + x_star * |u 1| - 2 * x_star * y_star) +
          t * (|u 0| * |u 1| - x_star * y_star) ≤ 0 := by
      intro t ⟨ht0, ht1⟩
      let pt : EuclideanSpace ℝ (Fin 2) := (1 - t) • z_star + t • u'
      have hmax := hz_max (hK_conv hz_star_K (hfold_mem u huK) (sub_nonneg.mpr ht1.le) ht0.le
        (by ring))
      have hpt0 : 0 ≤ pt 0 := by
        simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_star, u', hfold0]
        positivity
      have hpt1 : 0 ≤ pt 1 := by
        simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_star, u', hfold1]
        positivity
      change |pt 0| * |pt 1| ≤ |z 0| * |z 1| at hmax
      rw [abs_of_nonneg hpt0, abs_of_nonneg hpt1] at hmax
      simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_star, u', hfold0, hfold1]
        at hmax
      have hx_eq : x_star = |z 0| := rfl
      have hy_eq : y_star = |z 1| := rfl
      rw [← hx_eq, ← hy_eq] at hmax
      exact nonpos_of_mul_nonpos_right (by nlinarith : t * _ ≤ 0) ht0
    have hc : Continuous (fun t : ℝ ↦
        (1 - t) * (|u 0| * y_star + x_star * |u 1| - 2 * x_star * y_star) +
          t * (|u 0| * |u 1| - x_star * y_star)) := by fun_prop
    have hc0 : ContinuousAt (fun t : ℝ ↦
        (1 - t) * (|u 0| * y_star + x_star * |u 1| - 2 * x_star * y_star) +
          t * (|u 0| * |u 1| - x_star * y_star)) 0 := hc.continuousAt
    have htend : Tendsto (fun t : ℝ ↦
        (1 - t) * (|u 0| * y_star + x_star * |u 1| - 2 * x_star * y_star) +
          t * (|u 0| * |u 1| - x_star * y_star)) (𝓝[>] (0 : ℝ))
        (𝓝 (|u 0| * y_star + x_star * |u 1| - 2 * x_star * y_star)) := by
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 := le_of_tendsto htend
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds zero_lt_one)
        fun t ht1 ht0 ↦ hpoly t ⟨ht0, ht1⟩))
    linarith
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' (Matrix.diagonal ![2 * x_star, 2 * y_star])
  let S1 : Set (Fin 2 → ℝ) := {v | |v 0| + |v 1| ≤ 1}
  have hvol_S1 : volume S1 = 2 := by
    have hpre : WithLp.toLp 2 ⁻¹' (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2))) = S1 := by
      ext v; simp [S1, mem_lpBall]
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (lpBall 1 one_pos).isCompact.isClosed.nullMeasurableSet,
      ← ENNReal.ofReal_toReal (lpBall 1 one_pos).isCompact.measure_lt_top.ne]
    change ENNReal.ofReal (volume.real (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2)))) = 2
    rw [volumeReal_lpBall_one, ENNReal.ofReal_ofNat]
  have hK_sub_img : WithLp.ofLp '' K ⊆ L '' S1 := by
    rintro _ ⟨u, huK, rfl⟩
    refine ⟨![u 0 / (2 * x_star), u 1 / (2 * y_star)], ?_, ?_⟩
    · simp only [S1, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, abs_div, abs_of_pos (by positivity : 0 < 2 * x_star),
        abs_of_pos (by positivity : 0 < 2 * y_star)]
      have hb := hlin_bound u huK
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
      linarith
    · ext i; fin_cases i <;> simp [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal] <;> field_simp
  have hvol_K_le : volume K ≤ ENNReal.ofReal (8 * x_star * y_star) := by
    have hK_eq : volume K = volume (WithLp.ofLp '' K) := by
      have hpre : WithLp.ofLp ⁻¹' (WithLp.ofLp '' K) = K :=
        Set.preimage_image_eq K fun _ _ h ↦ by ext i; exact congrArg (fun v ↦ v i) h
      conv_lhs => rw [← hpre]
      exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding.measurableSet_image.mpr
          hK_comp.isClosed.measurableSet).nullMeasurableSet
    rw [hK_eq]
    calc volume (WithLp.ofLp '' K) ≤ volume (L '' S1) := measure_mono hK_sub_img
      _ = ENNReal.ofReal |LinearMap.det L| * volume S1 :=
          Measure.addHaar_image_linearMap volume L S1
      _ = ENNReal.ofReal (8 * x_star * y_star) := by
          dsimp only [L]
          rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two, hvol_S1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [abs_of_pos (by positivity), ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hz_ball := hK_sub hz_star_K
  rw [SetLike.mem_coe, mem_lpBall] at hz_ball
  have hz0 : z_star 0 = x_star := hfold0 z
  have hz1 : z_star 1 = y_star := hfold1 z
  rw [hz0, hz1, abs_of_pos hx_star, abs_of_pos hy_star] at hz_ball
  have h4prod : 4 * (x_star * y_star) ^ p ≤ 1 := by
    have hsum_sq : (x_star ^ p + y_star ^ p) ^ 2 ≤ 1 := by
      nlinarith [hz_ball, Real.rpow_nonneg hx_star.le p, Real.rpow_nonneg hy_star.le p]
    rw [Real.mul_rpow hx_star.le hy_star.le]
    nlinarith [sq_nonneg (x_star ^ p - y_star ^ p), hsum_sq]
  have hxy_le : x_star * y_star ≤ 2 ^ (-2 / p) := by
    have hpow : (x_star * y_star) ^ p ≤ 1 / 4 := by linarith
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow (one_div_pos.mpr hp).le
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one] at hr
    refine hr.trans_eq ?_
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  unfold Measure.real
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_K_le).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  calc 8 * x_star * y_star = 8 * (x_star * y_star) := by ring
    _ ≤ 8 * 2 ^ (-2 / p) := by gcongr
    _ = 2 ^ (3 - 2 / p) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_add two_pos]
        congr 1; ring

private lemma double_steiner_symmetric_max_area {p : ℝ} (hp : 0 < p)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))))
    (hS_pos : 0 < volume S) :
    volume.real S ≤ 2 ^ (3 - 2 / p) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := norm_single_fin2 0
  have he1 : ‖e1‖ = 1 := norm_single_fin2 1
  let K0 : Set (EuclideanSpace ℝ (Fin 2)) := closure S
  let K1 := TauCeti.steinerSymmetrization e0 he0 K0
  let K2 := TauCeti.steinerSymmetrization e1 he1 K1
  let K := closure K2
  have hK_sub : K ⊆ (lpBall p hp : Set _) :=
    (lpBall p hp).isCompact.isClosed.closure_subset_iff.mpr
      ((TauCeti.steinerSymmetrization_mono e1 he1
        ((TauCeti.steinerSymmetrization_mono e0 he0
          ((lpBall p hp).isCompact.isClosed.closure_subset_iff.mpr hS_sub)).trans
          (steinerSymmetrization_e0_lpBall_subset hp))).trans
        (steinerSymmetrization_e1_lpBall_subset hp))
  have hK_conv : Convex ℝ K :=
    (TauCeti.convex_steinerSymmetrization e1 he1
      (TauCeti.convex_steinerSymmetrization e0 he0 hS_conv.closure)).closure
  have hK_comp : IsCompact K :=
    (lpBall p hp).isCompact.of_isClosed_subset isClosed_closure hK_sub
  have hK1_meas : NullMeasurableSet K1 volume :=
    (TauCeti.measurableSet_steinerSymmetrization e0 he0
      isClosed_closure.measurableSet).nullMeasurableSet
  have hvol_eq : volume K0 = volume K2 := by
    dsimp only [K2, K1]
    rw [TauCeti.volume_steinerSymmetrization e1 he1 hK1_meas,
      TauCeti.volume_steinerSymmetrization e0 he0 isClosed_closure.measurableSet.nullMeasurableSet]
  have hvol_SK : volume S ≤ volume K :=
    (measure_mono subset_closure).trans (hvol_eq.le.trans (measure_mono subset_closure))
  have hR0_K1 : quadFlip false true '' K1 = K1 := by
    have hpre := TauCeti.preimage_reflection_steinerSymmetrization e0 he0 K0
    rw [← quadFlip_eq_reflection_e0] at hpre
    have hinv : ∀ y, quadFlip false true (quadFlip false true y) = y :=
      (quadFlip false true).left_inv
    ext x
    refine ⟨?_, fun hx ↦ ⟨quadFlip false true x, ?_, hinv x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      dsimp only [K1] at hy ⊢; rwa [← hpre, Set.mem_preimage, hinv]
    · dsimp only [K1] at hx ⊢; rwa [← hpre] at hx
  have hR0_K2 : quadFlip false true '' K2 = K2 := by
    have hR0_e1 : quadFlip false true e1 = e1 := by
      ext i; fin_cases i <;> simp [quadFlip, signBool, e1]
    have himg := TauCeti.steinerSymmetrization_image_linearIsometryEquiv e1 he1
      (quadFlip false true) K1
    simpa only [hR0_e1, hR0_K1] using himg.symm
  have hR1_K2 : quadFlip true false '' K2 = K2 := by
    have hpre := TauCeti.preimage_reflection_steinerSymmetrization e1 he1 K1
    rw [← quadFlip_eq_reflection_e1] at hpre
    have hinv : ∀ y, quadFlip true false (quadFlip true false y) = y :=
      (quadFlip true false).left_inv
    ext x
    refine ⟨?_, fun hx ↦ ⟨quadFlip true false x, ?_, hinv x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      dsimp only [K2] at hy ⊢; rwa [← hpre, Set.mem_preimage, hinv]
    · dsimp only [K2] at hx ⊢; rwa [← hpre] at hx
  have hR0_K : ∀ x ∈ K, quadFlip false true x ∈ K := fun x hx ↦ by
    have hcl : quadFlip false true '' K = K := by
      rw [show quadFlip false true '' K = closure (quadFlip false true '' K2) by
        change ⇑(quadFlip false true).toHomeomorph '' closure K2 =
          closure (⇑(quadFlip false true).toHomeomorph '' K2)
        exact Homeomorph.image_closure _ K2, hR0_K2]
    exact hcl ▸ Set.mem_image_of_mem _ hx
  have hR1_K : ∀ x ∈ K, quadFlip true false x ∈ K := fun x hx ↦ by
    have hcl : quadFlip true false '' K = K := by
      rw [show quadFlip true false '' K = closure (quadFlip true false '' K2) by
        change ⇑(quadFlip true false).toHomeomorph '' closure K2 =
          closure (⇑(quadFlip true false).toHomeomorph '' K2)
        exact Homeomorph.image_closure _ K2, hR1_K2]
    exact hcl ▸ Set.mem_image_of_mem _ hx
  exact (ENNReal.toReal_mono hK_comp.measure_lt_top.ne hvol_SK).trans
    (symmetric_convex_compact_area_le hp hK_conv hK_comp hK_sub (hS_pos.trans_le hvol_SK)
      hR0_K hR1_K)

/-- Exact value of `ci` on `lpBall p hp` for `0 < p ≤ 1`. -/
theorem ci_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ci (lpBall p hp).1 =
      (2 : ℝ) ^ (2 - 2 / p) * p * Real.Gamma (2 / p) / Real.Gamma (1 / p) ^ 2 := by
  let c : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos two_pos _
  let D : Set (EuclideanSpace ℝ (Fin 2)) := c • (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2)))
  have hD_conv : Convex ℝ D := ((convex_lpBall_iff 1 one_pos).mpr le_rfl).smul c
  have hD_sub : D ⊆ (lpBall p hp : Set _) := scaledDiamond_subset_lpBall hp hp1
  have hD_vol : volume.real D = 2 ^ (3 - 2 / p) := by
    rw [volumeReal_smul_lpBall_one c]
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have hmul : (2 : ℝ) * (2 : ℝ) ^ ((1 - 1 / p) * (2 : ℕ)) =
        (2 : ℝ) ^ (1 + (1 - 1 / p) * (2 : ℕ)) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    rw [hmul]
    congr 1; push_cast; ring
  have hsup : sSup ((fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ volume.real S) ''
      {S | Convex ℝ S ∧ S ⊆ (lpBall p hp : Set _)}) = 2 ^ (3 - 2 / p) := by
    refine le_antisymm (csSup_le (ci_num_nonempty _) ?_) ?_
    · rintro _ ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩
      rcases eq_zero_or_pos (volume S) with h0 | hpos
      · simp only [Measure.real, h0, ENNReal.toReal_zero]; positivity
      · exact double_steiner_symmetric_max_area hp hS_conv hS_sub hpos
    · exact hD_vol ▸ le_csSup (ci_num_bddAbove (lpBall p hp).1) ⟨D, ⟨hD_conv, hD_sub⟩, rfl⟩
  rw [ci_def, hsup, volumeReal_lpBall hp]
  have hΓ1 : Real.Gamma (1 / p) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hp)).ne'
  have hΓ2 : Real.Gamma (2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos two_pos hp)).ne'
  have h2pow : (2 : ℝ) ^ (3 - 2 / p) / 2 = (2 : ℝ) ^ (2 - 2 / p) := by
    rw [show (3 : ℝ) - 2 / p = (2 - 2 / p) + 1 by ring,
      Real.rpow_add_one (two_ne_zero : (2 : ℝ) ≠ 0), mul_div_cancel_right₀ _ two_ne_zero]
  rw [← h2pow]
  field_simp [hΓ1, hΓ2]

private lemma ci_lpBall_eq_beta {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ci (lpBall p hp).1 = (2 / Real.pi) * ProbabilityTheory.beta (1 / p + 1 / 2) (1 / 2) := by
  rw [ci_lpBall hp hp1, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have ha : 0 < 1 / p := one_div_pos.mpr hp
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / p)
  have hsum : 1 / p + 1 / 2 + 1 / 2 = 1 / p + 1 := by ring
  have hΓa : Real.Gamma (1 / p) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hΓ2a : Real.Gamma (2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos two_pos hp)).ne'
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pow : (2 : ℝ) ^ (2 - 2 * (1 / p)) = 2 * (2 : ℝ) ^ (1 - 2 * (1 / p)) := by
    rw [show (2 : ℝ) - 2 * (1 / p) = 1 + (1 - 2 * (1 / p)) by ring, Real.rpow_add two_pos,
      Real.rpow_one]
  rw [hsum, Real.Gamma_add_one ha.ne']
  have hΓh : Real.Gamma (1 / p + 1 / 2) =
      Real.Gamma (2 * (1 / p)) * (2 : ℝ) ^ (1 - 2 * (1 / p)) * √Real.pi / Real.Gamma (1 / p) :=
    eq_div_of_mul_eq hΓa (by rw [mul_comm]; exact hdup)
  rw [hΓh, show 2 * (1 / p) = 2 / p by ring]
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [show 2 - 2 / p = 2 - 2 * (1 / p) by ring, h2pow]
  field_simp [hΓa, hΓ2a, hpi, hp.ne']
  rw [hsqpi]

/-- Strict monotonicity of `ci` on `lpBall p hp` for `0 < p₁ < p₂ ≤ 1`. -/
theorem ci_lpBall_strictMono {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    ci (lpBall p₁ hp₁).1 < ci (lpBall p₂ (hp₁.trans hp₁₂)).1 := by
  have hp₁1 : p₁ ≤ 1 := hp₁₂.le.trans hp₂
  have hp₂_pos : 0 < p₂ := hp₁.trans hp₁₂
  rw [ci_lpBall_eq_beta hp₁ hp₁1, ci_lpBall_eq_beta hp₂_pos hp₂]
  refine mul_lt_mul_of_pos_left ?_ (div_pos two_pos Real.pi_pos)
  have ha1 : 0 < 1 / p₁ + 1 / 2 := by positivity
  have ha2 : 0 < 1 / p₂ + 1 / 2 := by positivity
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow (b := (1 / 2 : ℝ)) ha1 (by positivity),
    ← TauCeti.integral_rpow_mul_one_sub_rpow (b := (1 / 2 : ℝ)) ha2 (by positivity)]
  have hint1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (b := (1 / 2 : ℝ)) ha1
    (by positivity) (u := 0) (v := 1) (by simp) (by simp)
  have hint2 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (b := (1 / 2 : ℝ)) ha2
    (by positivity) (u := 0) (v := 1) (by simp) (by simp)
  have ha_lt : 1 / p₂ < 1 / p₁ := one_div_lt_one_div_of_lt hp₁ hp₁₂
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    zero_le_one hint1 hint2 ?_ ?_
  · change ∀ᵐ t ∂volume.restrict (Ioc 0 1), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ⟨ht0, ht1⟩ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith))
      (Real.rpow_nonneg (sub_nonneg.mpr ht1) _)
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        {t : ℝ | t ^ (1 / p₁ + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) <
          t ^ (1 / p₂ + 1 / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)} := by
      intro t ⟨ht0, ht1⟩
      refine mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 (by linarith))
        (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _)
    have hpos_m : volume.restrict (Ioc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioc_self, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one]
      exact one_ne_zero
    exact fun h0 ↦ hpos_m (measure_mono_null hsub h0)

/-- Quantitative area lower bound `(1 / √p) * 2 ^ (-2 / p) ≤ volume.real (lpBall p hp)`
for `0 < p ≤ 1 / 4`. -/
lemma volumeReal_lpBall_ge_sqrt {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 1 / 4) :
    (1 / √p) * (2 : ℝ) ^ (-2 / p) ≤
      volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  let a : ℝ := 1 / p
  have ha4 : 4 ≤ a := by rw [le_div_iff₀ hp]; linarith
  have ha_pos : 0 < a := by linarith
  have hsqrt_ge : 2 ≤ √a := by
    rw [← Real.sqrt_sq zero_le_two, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_le_sqrt ha4
  let δ : ℝ := 1 / (4 * √a)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let lo : ℝ := 1 / 2 - δ
  let hi : ℝ := 1 / 2 + δ
  have hlo_pos : 0 < lo := by dsimp [lo]; linarith
  have hhi_lt : hi < 1 := by dsimp [hi]; linarith
  have h14a_le : 1 / (4 * a) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h14a_nonneg : 0 ≤ 1 - 1 / (4 * a) := by linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (4 * a)) ^ a := by
    let n : ℕ := ⌈a⌉₊
    have han : a ≤ (n : ℝ) := Nat.le_ceil a
    have hna : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_pos.le
    have hp1' : (1 - 1 / (4 * a)) ^ (n : ℝ) ≤ (1 - 1 / (4 * a)) ^ a :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith)
        (by linarith [show (0 : ℝ) < 1 / (4 * a) by positivity]) han
    have hbern_nat := one_add_mul_le_pow (a := -(1 / (4 * a))) (by linarith) n
    rw [← sub_eq_add_neg] at hbern_nat
    have hnat_ge : (1 / 2 : ℝ) ≤ 1 + (n : ℝ) * -(1 / (4 * a)) := by
      have hdiv : (n : ℝ) / (4 * a) < 5 / 16 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      rw [mul_neg, ← mul_div_assoc, mul_one]; linarith
    exact hnat_ge.trans (hbern_nat.trans (by simpa [Real.rpow_natCast] using hp1'))
  have hbeta_ge : (1 / (4 * √a)) * (4 : ℝ) ^ (-a) ≤ ProbabilityTheory.beta a (a + 1) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow (a := a) (b := a + 1) ha_pos (by linarith),
      show a + 1 - 1 = a by ring]
    have hint := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := a) (b := a + 1)
      ha_pos (by linarith) (u := 0) (v := 1) (by simp) (by simp)
    rw [show a + 1 - 1 = a by ring] at hint
    have hsub_int : ∫ t in lo..hi, (1 / 2 : ℝ) * (4 : ℝ) ^ (-a) ≤
        ∫ t in lo..hi, t ^ (a - 1) * (1 - t) ^ a := by
      refine intervalIntegral.integral_mono_on (by dsimp [lo, hi]; linarith)
        intervalIntegrable_const (hint.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le zero_le_one]; exact ⟨hlo_pos.le, by linarith⟩)
          (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, hhi_lt.le⟩))) fun t ht ↦ ?_
      have ht0 : 0 < t := lt_of_lt_of_le hlo_pos ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hhi_lt
      have hprod : (1 / 4 : ℝ) * (1 - 1 / (4 * a)) ≤ t * (1 - t) := by
        have h1 : -δ ≤ t - 1 / 2 := by dsimp [lo] at ht; linarith [ht.1]
        have h2 : t - 1 / 2 ≤ δ := by dsimp [hi] at ht; linarith [ht.2]
        have hsq : (t - 1 / 2) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hδ_pos.le, abs_le]; exact ⟨h1, h2⟩)
        have hδsq : δ ^ 2 = 1 / (16 * a) := by
          dsimp [δ]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ha_pos.le]; ring
        have hid : t * (1 - t) = 1 / 4 - (t - 1 / 2) ^ 2 := by ring
        have hmul : (1 / 4 : ℝ) * (1 - 1 / (4 * a)) = 1 / 4 - δ ^ 2 := by rw [hδsq]; ring
        linarith
      have hpow_le : (4 : ℝ) ^ (-a) * (1 - 1 / (4 * a)) ^ a ≤ (t * (1 - t)) ^ a := by
        rw [show (4 : ℝ) ^ (-a) = (1 / 4 : ℝ) ^ a by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)],
          ← Real.mul_rpow (by norm_num) h14a_nonneg]
        exact Real.rpow_le_rpow (by positivity) hprod ha_pos.le
      have htpow : (t * (1 - t)) ^ a ≤ t ^ (a - 1) * (1 - t) ^ a := by
        rw [Real.mul_rpow ht0.le (sub_pos.mpr ht1).le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith))
          (Real.rpow_nonneg (sub_pos.mpr ht1).le _)
      calc (1 / 2 : ℝ) * (4 : ℝ) ^ (-a) = (4 : ℝ) ^ (-a) * (1 / 2) := mul_comm _ _
        _ ≤ (4 : ℝ) ^ (-a) * (1 - 1 / (4 * a)) ^ a := by gcongr
        _ ≤ (t * (1 - t)) ^ a := hpow_le
        _ ≤ t ^ (a - 1) * (1 - t) ^ a := htpow
    have hmono := intervalIntegral.integral_mono_interval hlo_pos.le (by dsimp [lo, hi]; linarith)
      hhi_lt.le (by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun t ⟨ht0, ht1⟩ ↦
          mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht1) _))
      hint
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show hi - lo = 2 * δ by dsimp [lo, hi]; ring,
      show (2 * δ) * ((1 / 2 : ℝ) * (4 : ℝ) ^ (-a)) = (1 / (4 * √a)) * (4 : ℝ) ^ (-a) by
        dsimp [δ]; ring] at hsub_int
    exact hsub_int.trans hmono
  have hvol_beta : volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) =
      4 * a * ProbabilityTheory.beta a (a + 1) := by
    rw [volumeReal_lpBall hp, ProbabilityTheory.beta, Real.Gamma_add_one ha_pos.ne',
      show a + (a + 1) = 2 / p + 1 by dsimp [a]; ring,
      Real.Gamma_add_one (div_pos two_pos hp).ne']
    have hΓa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    have hΓ2a : Real.Gamma (2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos two_pos hp)).ne'
    dsimp [a]
    field_simp [hΓa, hΓ2a, hp.ne']
    ring
  have h4pow : (4 : ℝ) ^ (-a) = (2 : ℝ) ^ (-2 / p) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; dsimp [a]; ring
  have hsqrt_eq : 4 * a * (1 / (4 * √a)) = 1 / √p := by
    have ha_sq : √a ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hsp : √a = 1 / √p := by
      dsimp [a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [← hsp]
    field_simp [(Real.sqrt_pos.mpr ha_pos).ne']
    exact ha_sq.symm
  rw [hvol_beta]
  calc (1 / √p) * (2 : ℝ) ^ (-2 / p)
      = (4 * a * (1 / (4 * √a))) * (4 : ℝ) ^ (-a) := by rw [hsqrt_eq, h4pow]
    _ = 4 * a * ((1 / (4 * √a)) * (4 : ℝ) ^ (-a)) := by ring
    _ ≤ 4 * a * ProbabilityTheory.beta a (a + 1) := by gcongr

/-- Limit `ci (lpBall p) → 0` as `p → 0⁺`. -/
theorem tendsto_ci_lpBall_zero :
    Tendsto (fun p : ℝ ↦ if hp : 0 < p then ci (lpBall p hp).1 else 0) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun p : ℝ ↦ 8 * √p) (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun p : ℝ ↦ √p) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsq.const_mul 8
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with p
    split_ifs with hp
    · exact ci_nonneg _
    · exact le_rfl
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with p ⟨hp, hp4⟩
    simp only [hp, ↓reduceDIte]
    have hp1 : p ≤ 1 := by linarith
    have hvol_ge := volumeReal_lpBall_ge_sqrt hp hp4.le
    have hci_eq : ci (lpBall p hp).1 =
        2 ^ (3 - 2 / p) / volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [ci_lpBall hp hp1, volumeReal_lpBall hp,
        show (2 : ℝ) ^ (3 - 2 / p) = 2 * (2 : ℝ) ^ (2 - 2 / p) by
          rw [show (3 : ℝ) - 2 / p = 1 + (2 - 2 / p) by ring, Real.rpow_add two_pos,
            Real.rpow_one]]
      have hΓ1 : Real.Gamma (1 / p) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hp)).ne'
      have hΓ2 : Real.Gamma (2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos two_pos hp)).ne'
      field_simp [hΓ1, hΓ2, hp.ne']
    have hci_le : ci (lpBall p hp).1 ≤ 2 ^ (3 - 2 / p) / ((1 / √p) * (2 : ℝ) ^ (-2 / p)) := by
      rw [hci_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hvol_ge
    refine hci_le.trans_eq ?_
    have h2p : (2 : ℝ) ^ (-2 / p) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h23 : (2 : ℝ) ^ (3 - 2 / p) = 8 * (2 : ℝ) ^ (-2 / p) := by
      rw [show (3 : ℝ) - 2 / p = 3 + (-2 / p) by ring, Real.rpow_add two_pos,
        show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    rw [h23]
    field_simp [h2p, (Real.sqrt_pos.mpr hp).ne']

/-- Counterexample refuting the second printed `m_CI(L_p)` formula at `p = 1 / 2`. -/
theorem erratum_ci_lpBall_second_witness :
    ci (lpBall (1 / 2 : ℝ) (by norm_num)).1 ≠
      (2 : ℝ) ^ (2 - 1 / (1 / 2 : ℝ)) * (1 / 2) / ce (lpBall (1 / 2 : ℝ) (by norm_num)).1 := by
  rw [ci_lpBall (by norm_num) (by norm_num), ce_lpBall (by norm_num) (by norm_num)]
  have h4 : (2 : ℝ) / (1 / 2) = (3 : ℕ) + 1 := by norm_num
  have h2 : (1 : ℝ) / (1 / 2) = (1 : ℕ) + 1 := by norm_num
  rw [h2, h4, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

end ConvexityMeasure

end Papers.arxiv_2306_02041

end


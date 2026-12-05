module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v1),
   https://arxiv.org/abs/2302.10726v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs

import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2302_10726.Covering
import Papers.arxiv_2302_10726.Properties

/-!
# Localized Dudley Entropy Integral and Rademacher Supremum Bounds

This module formalizes the localized Dudley metric entropy chaining bounds on local seminorm
balls $\mathcal{W}[0, r]$ for Puchkin and Zhivotovskiy (2023), *Exploring Local Norms in
Exp-concave Statistical Learning* (`arXiv:2302.10726v1`, COLT 2023), proved completely under
standard Lean axioms:

* Finite-subset Dudley entropy chaining bound `expect_finset_sup'_rademacherMultiplierAvg_le`,
  bounding the expected Rademacher multiplier supremum over any finite
  subset $F \subseteq \mathcal{W}[0, r]$ containing $w^*$ by $64 L r \sqrt{d / n}$.
* Finite-subset uniform approximation `exists_finset_approx_localRademacherSup` and the full
  local seminorm ball Dudley chaining bound `integral_localRademacherSup_le`, bounding
  $\mathbb{E}_\varepsilon \sup_{w \in \mathcal{W}[0, r]} P_n \varepsilon (f(w, Z) - f(w^*, Z))
  \le 64 L r \sqrt{d / n}$.

## Main declarations

* `Papers.arxiv_2302_10726.expect_finset_sup'_rademacherMultiplierAvg_le`: finite-subset Dudley
  chaining expectation bound `≤ 64 * L * r * √(d / n)`.
* `Papers.arxiv_2302_10726.exists_finset_approx_localRademacherSup`: uniform finite-subset
  approximation of `localRademacherSup` across all sign vectors `Fin n → ℤˣ`.
* `Papers.arxiv_2302_10726.integral_localRademacherSup_le`: samplewise expected local
  Rademacher supremum bound `≤ 64 * L * r * √(d / n)`.

## Source correspondence

* `main.tex`:
  - , ,
    (lines 485–534): `expect_finset_sup'_rademacherMultiplierAvg_le`,
    `exists_finset_approx_localRademacherSup`, `integral_localRademacherSup_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Elementary Dudley Entropy Integral Bound and Finite-Class Chaining -/

section FiniteChaining

variable {d n : ℕ} {𝒵 : Type*}

private lemma sqrt_le_exp_half {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ≤ Real.exp (u / 2) := by
  have h1 : u ≤ (u / 2 + 1) ^ 2 := by nlinarith [sq_nonneg (u / 2)]
  have h2 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
  exact (Real.sqrt_le_sqrt h1).trans
    ((Real.sqrt_sq (by linarith : 0 ≤ u / 2 + 1)).trans_le h2)

private lemma sqrt_mul_log_le_rpow {C γ : ℝ} {d : ℕ} (hC : 0 < C) (hγ : 0 < γ) (hγC : γ ≤ C) :
    Real.sqrt ((d : ℝ) * Real.log (C / γ)) ≤
      Real.sqrt d * Real.sqrt C * γ ^ (-1 / 2 : ℝ) := by
  have hdiv1 : 1 ≤ C / γ := (one_le_div hγ).mpr hγC
  have hlog_nn : 0 ≤ Real.log (C / γ) := Real.log_nonneg hdiv1
  have hsqrt_log : Real.sqrt (Real.log (C / γ)) ≤ Real.sqrt C * γ ^ (-1 / 2 : ℝ) := by
    refine (sqrt_le_exp_half hlog_nn).trans_eq ?_
    have hexp : Real.exp (Real.log (C / γ) / 2) = (C / γ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (div_pos hC hγ)]
      congr 1
      ring
    rw [hexp, div_eq_mul_inv, Real.mul_rpow hC.le (inv_nonneg.mpr hγ.le),
      ← Real.sqrt_eq_rpow C, Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le]
    ring_nf
  rw [Real.sqrt_mul (Nat.cast_nonneg d)]
  exact (mul_le_mul_of_nonneg_left hsqrt_log (Real.sqrt_nonneg d)).trans_eq (mul_assoc _ _ _).symm

private lemma twelve_mul_dudley_integral_le {L r : ℝ} {d : ℕ} (hL : 0 < L) (hr : 0 < r) :
    12 * (∫ γ in Set.Ioc 0 (L * r), Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ))) ≤
      64 * L * r * Real.sqrt d := by
  have hLr : 0 < L * r := mul_pos hL hr
  have h6Lr : 0 < 6 * L * r := by positivity
  have hrpow_int : IntegrableOn (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)) (Set.Ioc 0 (L * r)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L * r)
      (by norm_num : (-1 : ℝ) < -1 / 2)).1
  have hrhs_int : IntegrableOn
      (fun γ : ℝ ↦ Real.sqrt d * Real.sqrt (6 * L * r) * γ ^ (-1 / 2 : ℝ))
      (Set.Ioc 0 (L * r)) := hrpow_int.const_mul _
  have hlhs_meas : AEStronglyMeasurable
      (fun γ : ℝ ↦ Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ)))
      (volume.restrict (Set.Ioc 0 (L * r))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact Real.continuous_sqrt.measurable.comp (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.div measurable_id)))
  have hpt : ∀ γ ∈ Set.Ioc 0 (L * r),
      Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ)) ≤
        Real.sqrt d * Real.sqrt (6 * L * r) * γ ^ (-1 / 2 : ℝ) := fun γ hγ ↦
    sqrt_mul_log_le_rpow h6Lr hγ.1 (by linarith [hγ.2, hLr])
  have hlhs_int : IntegrableOn
      (fun γ : ℝ ↦ Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ)))
      (Set.Ioc 0 (L * r)) := by
    refine hrhs_int.mono' hlhs_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun γ hγ ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hpt γ hγ
  have hint_le : (∫ γ in Set.Ioc 0 (L * r), Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ))) ≤
      ∫ γ in Set.Ioc 0 (L * r),
        Real.sqrt d * Real.sqrt (6 * L * r) * γ ^ (-1 / 2 : ℝ) :=
    setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc hpt
  have hint_eval : (∫ γ in Set.Ioc 0 (L * r), γ ^ (-1 / 2 : ℝ)) = 2 * Real.sqrt (L * r) := by
    rw [← intervalIntegral.integral_of_le hLr.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    have h0 : (0 : ℝ) ^ ((-1 / 2 : ℝ) + 1) = 0 :=
      Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) + 1 ≠ 0)
    rw [h0, sub_zero, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have h24_le : (24 : ℝ) * Real.sqrt 6 ≤ 64 := by
    have hsq : ((24 : ℝ) * Real.sqrt 6) ^ 2 ≤ 64 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  calc
    12 * (∫ γ in Set.Ioc 0 (L * r), Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ)))
      ≤ 12 * (∫ γ in Set.Ioc 0 (L * r),
          Real.sqrt d * Real.sqrt (6 * L * r) * γ ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 12)
    _ = 12 * (Real.sqrt d * Real.sqrt (6 * L * r) *
          ∫ γ in Set.Ioc 0 (L * r), γ ^ (-1 / 2 : ℝ)) := by
        rw [integral_const_mul]
    _ = (24 * Real.sqrt 6) * (L * r * Real.sqrt d) := by
        rw [hint_eval, show (6 : ℝ) * L * r = 6 * (L * r) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
          show 12 * (Real.sqrt d * (Real.sqrt 6 * Real.sqrt (L * r)) *
            (2 * Real.sqrt (L * r))) =
            (24 * Real.sqrt 6) * (Real.sqrt (L * r) * Real.sqrt (L * r) * Real.sqrt d) by ring,
          Real.mul_self_sqrt hLr.le]
    _ ≤ 64 * (L * r * Real.sqrt d) :=
        mul_le_mul_of_nonneg_right h24_le (by positivity)
    _ = 64 * L * r * Real.sqrt d := by ring

/-- **Finite-subset localized Dudley chaining bound**: for any finite subset
`F ⊆ localBall W H wStar 0 r` containing `wStar`, the expected Rademacher multiplier supremum over
`F` is at most `64 * L * r * √(d / n)`. -/
theorem expect_finset_sup'_rademacherMultiplierAvg_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {L r : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hL : 0 < L) (hr : 0 ≤ r)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hwStarF : wStar ∈ F)
    (hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ localBall W H wStar 0 r) :
    (𝔼 u : Fin n → ℤˣ,
        F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
          rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
            (fun z ↦ f w z - f wStar z))) ≤
      64 * L * r * Real.sqrt ((d : ℝ) / n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hzero_of_seminorm_zero : ∀ w ∈ W, psdSeminorm H (w - wStar) = 0 →
      ∀ i : Fin n, f w (S i) - f wStar (S i) = 0 := fun w hw h0 i ↦ by
    have hwStarW : wStar ∈ W := (mem_localBall_iff.mp (hF_sub hwStarF)).1
    have hsq0 : psdSeminormSq H (w - wStar) = 0 := by
      rw [← psdSeminorm_sq hH, h0, sq, zero_mul]
    have hemp0 : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f w z - f wStar z) ^ 2) ≤ 0 :=
      (hlip w hw wStar hwStarW).trans_eq (by rw [hsq0, mul_zero])
    have hpt_sq := (sq_sub_le_card_mul_empiricalExpectation_sq f S w wStar i).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hemp0)
    exact sq_eq_zero_iff.mp (le_antisymm hpt_sq (sq_nonneg _))
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hsup0 : ∀ u : Fin n → ℤˣ,
        F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
          rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
            (fun z ↦ f w z - f wStar z)) = 0 := fun u ↦ by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun w hwF ↦ ?_
        obtain ⟨hwW, h0, hle0⟩ := mem_localBall_iff.mp (hF_sub hwF)
        have hzero := hzero_of_seminorm_zero w hwW (le_antisymm hle0 h0)
        simp [rademacherMultiplierAvg_apply, hzero]
      · have hval0 : rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
            (fun z ↦ f wStar z - f wStar z) = 0 := by
          simp [rademacherMultiplierAvg_apply]
        exact hval0 ▸ Finset.le_sup' (fun w ↦
          rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z)) hwStarF
    simp [hsup0]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hsup0 : ∀ u : Fin n → ℤˣ,
        F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
          rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
            (fun z ↦ f w z - f wStar z)) = 0 := fun u ↦ by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun w hwF ↦ ?_
        have hsub0 : w - wStar = 0 := Subsingleton.elim _ _
        have hzero := hzero_of_seminorm_zero w (mem_localBall_iff.mp (hF_sub hwF)).1
          (by simp [hsub0])
        simp [rademacherMultiplierAvg_apply, hzero]
      · have hval0 : rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
            (fun z ↦ f wStar z - f wStar z) = 0 := by
          simp [rademacherMultiplierAvg_apply]
        exact hval0 ▸ Finset.le_sup' (fun w ↦
          rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z)) hwStarF
    simp [hsup0]
  have hLr : 0 < L * r := mul_pos hL hr_pos
  let _ := Classical.decEq (𝒵 → ℝ)
  let φ : EuclideanSpace ℝ (Fin d) → (𝒵 → ℝ) := fun w z ↦ f w z - f wStar z
  let ℱ : Finset (𝒵 → ℝ) := F.image φ
  have h0_mem : (0 : 𝒵 → ℝ) ∈ ℱ := by
    refine Finset.mem_image.mpr ⟨wStar, hwStarF, ?_⟩
    ext z
    simp [φ]
  have hℱ : ℱ.Nonempty := ⟨0, h0_mem⟩
  have hdist_φ : ∀ u ∈ F, ∀ v ∈ F,
      ProbabilityTheory.empiricalL2Dist S (φ u) (φ v) ≤ L * psdSeminorm H (u - v) :=
    fun u hu v hv ↦ by
      have huW := (mem_localBall_iff.mp (hF_sub hu)).1
      have hvW := (mem_localBall_iff.mp (hF_sub hv)).1
      have hsub_eq : (fun z ↦ (φ u z - φ v z) ^ 2) = fun z ↦ (f u z - f v z) ^ 2 := by
        ext z; dsimp [φ]; ring
      rw [ProbabilityTheory.empiricalL2Dist_def, hsub_eq]
      have hsq : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
          (L * psdSeminorm H (u - v)) ^ 2 :=
        (hlip u huW v hvW).trans_eq (by rw [mul_pow, psdSeminorm_sq hH])
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg hL.le (psdSeminorm_nonneg H _)))
  have hnorm_φ : ∀ w ∈ F, ProbabilityTheory.empiricalL2Dist S (φ w) 0 ≤ L * r := fun w hw ↦ by
    have h0_φ : φ wStar = 0 := by ext z; simp [φ]
    rw [← h0_φ]
    exact (hdist_φ w hw wStar hwStarF).trans
      (mul_le_mul_of_nonneg_left (mem_localBall_iff.mp (hF_sub hw)).2.2 hL.le)
  have hdiam : ∀ g₁ ∈ ℱ, ∀ g₂ ∈ ℱ, ProbabilityTheory.empiricalL2Dist S g₁ g₂ ≤ 2 * L * r :=
    fun g₁ hg₁ g₂ hg₂ ↦ by
      obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hg₁
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hg₂
      calc
        ProbabilityTheory.empiricalL2Dist S (φ u) (φ v)
          ≤ ProbabilityTheory.empiricalL2Dist S (φ u) 0 +
              ProbabilityTheory.empiricalL2Dist S 0 (φ v) :=
            ProbabilityTheory.empiricalL2Dist_triangle S (φ u) 0 (φ v)
        _ = ProbabilityTheory.empiricalL2Dist S (φ u) 0 +
              ProbabilityTheory.empiricalL2Dist S (φ v) 0 := by
            rw [ProbabilityTheory.empiricalL2Dist_comm S 0 (φ v)]
        _ ≤ L * r + L * r := add_le_add (hnorm_φ u huF) (hnorm_φ v hvF)
        _ = 2 * L * r := by ring
  have hdud := ProbabilityTheory.expect_sup'_rademacher_le_dudleyEntropyIntegral S hℱ
    (D := 2 * L * r) (by positivity) hdiam
  dsimp only at hdud
  rw [Fintype.card_fin] at hdud
  have hsup_eq : ∀ u : Fin n → ℤˣ,
      F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
        rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (φ w)) =
      ℱ.sup' hℱ (fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((u i : ℤ) : ℝ) * g (S i)) := fun u ↦ by
    simp only [ℱ, Finset.sup'_image, rademacherMultiplierAvg_apply, Function.comp_def]
  simp_rw [← hsup_eq] at hdud
  let A_img : Set (ProbabilityTheory.EmpiricalL2 S) :=
    ProbabilityTheory.toEmpiricalL2 S '' (ℱ : Set (𝒵 → ℝ))
  have hA_eq : A_img = (fun w ↦ ProbabilityTheory.toEmpiricalL2 S (φ w)) ''
      (F : Set (EuclideanSpace ℝ (Fin d))) := by
    simp [A_img, ℱ, Set.image_image]
  let g_int : ℝ → ℝ := fun γ ↦
    Real.sqrt (Real.log ((Metric.coveringNumber (Real.toNNReal γ) A_img).toNat : ℝ))
  have hg_int : IntegrableOn g_int (Set.Ioc 0 (2 * L * r)) :=
    ProbabilityTheory.integrableOn_dudleyEntropyIntegrand_of_finite
      (ℱ.finite_toSet.image _) (2 * L * r)
  have hsplit : ProbabilityTheory.dudleyEntropyIntegral (2 * L * r) A_img =
      (∫ γ in Set.Ioc 0 (L * r), g_int γ) + ∫ γ in Set.Ioc (L * r) (2 * L * r), g_int γ := by
    rw [ProbabilityTheory.dudleyEntropyIntegral_def,
      show Set.Ioc (0 : ℝ) (2 * L * r) = Set.Ioc 0 (L * r) ∪ Set.Ioc (L * r) (2 * L * r) from
        (Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith)).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
        (hg_int.mono_set (Set.Ioc_subset_Ioc_left (by positivity)))]
  have htail_zero : (∫ γ in Set.Ioc (L * r) (2 * L * r), g_int γ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun γ hγ ↦ ?_
    have hγ_pos : 0 < γ := hLr.trans hγ.1
    let C0 : Set (ProbabilityTheory.EmpiricalL2 S) := {ProbabilityTheory.toEmpiricalL2 S 0}
    have hC0_sub : C0 ⊆ A_img := by
      rintro _ rfl
      exact ⟨0, Finset.mem_coe.mpr h0_mem, rfl⟩
    have hC0_cov : Metric.IsCover (Real.toNNReal γ) A_img C0 := by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      refine ⟨ProbabilityTheory.toEmpiricalL2 S 0, Set.mem_singleton _, ?_⟩
      change edist (ProbabilityTheory.toEmpiricalL2 S (φ w))
        (ProbabilityTheory.toEmpiricalL2 S 0) ≤ ↑(Real.toNNReal γ)
      rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        ProbabilityTheory.nndist_toEmpiricalL2, Real.coe_toNNReal _ hγ_pos.le]
      exact (hnorm_φ w hwF).trans hγ.1.le
    have hcov1 : Metric.coveringNumber (Real.toNNReal γ) A_img ≤ 1 :=
      (hC0_cov.coveringNumber_le_encard hC0_sub).trans_eq (Set.encard_singleton _)
    have hnat1 : (Metric.coveringNumber (Real.toNNReal γ) A_img).toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast hcov1
    have hlog_np : Real.log ((Metric.coveringNumber (Real.toNNReal γ) A_img).toNat : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnat1 with h0 | h1
      · simp [h0]
      · simp [h1]
    exact Real.sqrt_eq_zero_of_nonpos hlog_np
  have hhead_le : (∫ γ in Set.Ioc 0 (L * r), g_int γ) ≤
      ∫ γ in Set.Ioc 0 (L * r), Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ)) := by
    have hrhs_int : IntegrableOn
        (fun γ : ℝ ↦ Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ)))
        (Set.Ioc 0 (L * r)) := by
      have hrpow_int : IntegrableOn (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)) (Set.Ioc 0 (L * r)) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L * r)
          (by norm_num : (-1 : ℝ) < -1 / 2)).1
      refine (hrpow_int.const_mul (Real.sqrt d * Real.sqrt (6 * L * r))).mono'
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul
          (Real.measurable_log.comp
            (measurable_const.div measurable_id)))).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun γ hγ ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact sqrt_mul_log_le_rpow (by positivity) hγ.1 (by linarith [hγ.2, hLr])
    refine setIntegral_mono_on
      (hg_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      hrhs_int measurableSet_Ioc fun γ hγ ↦ ?_
    dsimp only [g_int]
    refine Real.sqrt_le_sqrt ?_
    rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal γ) A_img).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg d)
        (Real.log_nonneg ((one_le_div hγ.1).mpr (by linarith [hγ.2, hLr])))
    · have hcov := (coveringNumber_image_le_of_subset_localBall
        (g := fun w ↦ ProbabilityTheory.toEmpiricalL2 S (φ w)) hH hL hr_pos hγ hF_sub
        fun u hu v hv ↦ by
          rw [ProbabilityTheory.dist_toEmpiricalL2]
          exact hdist_φ u hu v hv).2
      rw [← hA_eq] at hcov
      exact (Real.log_le_log (Nat.cast_pos.mpr hpos) hcov).trans_eq (Real.log_pow _ d)
  have h12 : 12 / Real.sqrt n * ProbabilityTheory.dudleyEntropyIntegral (2 * L * r) A_img ≤
      64 * L * r * Real.sqrt ((d : ℝ) / n) := by
    rw [hsplit, htail_zero, add_zero, div_eq_mul_inv, mul_comm (12 : ℝ), mul_assoc]
    calc
      (Real.sqrt n)⁻¹ * (12 * ∫ γ in Set.Ioc 0 (L * r), g_int γ)
        ≤ (Real.sqrt n)⁻¹ *
            (12 * ∫ γ in Set.Ioc 0 (L * r), Real.sqrt ((d : ℝ) * Real.log (6 * L * r / γ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hhead_le (by norm_num : (0 : ℝ) ≤ 12))
            (inv_nonneg.mpr (Real.sqrt_nonneg n))
      _ ≤ (Real.sqrt n)⁻¹ * (64 * L * r * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left (twelve_mul_dudley_integral_le hL hr_pos)
            (inv_nonneg.mpr (Real.sqrt_nonneg n))
      _ = 64 * L * r * Real.sqrt ((d : ℝ) / n) := by
          rw [Real.sqrt_div (Nat.cast_nonneg d)]
          ring
  convert hdud.trans h12

end FiniteChaining

/-! ### 2. Full-Ball Expected Local Rademacher Supremum Bound -/

section DudleyLocalExpectation

variable {d n : ℕ} {𝒵 : Type*}

private lemma bddAbove_localRademacher_image {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵} {L r : ℝ}
    (hH : H.PosSemidef) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hwStar : wStar ∈ W) (ε : Fin n → ℝ) :
    BddAbove ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) ''
      localBall W H wStar 0 r) := by
  let M : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, |ε i| * (Real.sqrt n * L * r)
  refine ⟨M, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hwW, _, hw_le⟩ := mem_localBall_iff.mp hw
  dsimp only
  rw [rademacherMultiplierAvg_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (ε i))
  have hsq : (f w (S i) - f wStar (S i)) ^ 2 ≤ (Real.sqrt n * L * r) ^ 2 := by
    refine (sq_sub_le_card_mul_empiricalExpectation_sq f S w wStar i).trans ?_
    refine (mul_le_mul_of_nonneg_left (hlip w hwW wStar hwStar) (Nat.cast_nonneg n)).trans ?_
    rw [ ← psdSeminorm_sq hH]
    have hpow : psdSeminorm H (w - wStar) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (psdSeminorm_nonneg H _) hw_le 2
    calc
      (n : ℝ) * (L ^ 2 * psdSeminorm H (w - wStar) ^ 2)
        ≤ (n : ℝ) * (L ^ 2 * r ^ 2) := by gcongr
      _ = (Real.sqrt n * L * r) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Finite-subset uniform approximation**: for every `η > 0`, there is a finite subset
`F ⊆ localBall W H wStar 0 r` containing `wStar` that approximates `localRademacherSup` within `η`
uniformly over all sign vectors `u : Fin n → ℤˣ`. -/
theorem exists_finset_approx_localRademacherSup {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵} {L r η : ℝ}
    (hH : H.PosSemidef) (hL : 0 ≤ L) (hr : 0 ≤ r) (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hη : 0 < η) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin d))) (hwStarF : wStar ∈ F),
      (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ localBall W H wStar 0 r ∧
      ∀ u : Fin n → ℤˣ,
        localRademacherSup f (localBall W H wStar 0 r) wStar S (fun i ↦ ((u i : ℤ) : ℝ)) - η ≤
          F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
            rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
              (fun z ↦ f w z - f wStar z)) ∧
        F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
            rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ))
              (fun z ↦ f w z - f wStar z)) ≤
          localRademacherSup f (localBall W H wStar 0 r) wStar S (fun i ↦ ((u i : ℤ) : ℝ)) := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  have hwStar_ball : wStar ∈ localBall W H wStar 0 r := by
    simp [mem_localBall_iff, hwStar, hr]
  have hex : ∀ u : Fin n → ℤˣ, ∃ w ∈ localBall W H wStar 0 r,
      localRademacherSup f (localBall W H wStar 0 r) wStar S (fun i ↦ ((u i : ℤ) : ℝ)) - η <
        rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z) :=
    fun u ↦ by
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
        rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z)
      have hne : (g '' localBall W H wStar 0 r).Nonempty := ⟨g wStar, wStar, hwStar_ball, rfl⟩
      have hlt : localRademacherSup f (localBall W H wStar 0 r) wStar S
          (fun i ↦ ((u i : ℤ) : ℝ)) - η < sSup (g '' localBall W H wStar 0 r) := by
        rw [← localRademacherSup_def]
        linarith
      obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨w, hw, hw_gt⟩
  choose wu hwu_mem hwu_gt using hex
  let F : Finset (EuclideanSpace ℝ (Fin d)) := insert wStar (Finset.univ.image wu)
  have hwStarF : wStar ∈ F := Finset.mem_insert_self _ _
  have hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ localBall W H wStar 0 r := by
    intro w hw
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw_img
    · exact hwStar_ball
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw_img
      exact hwu_mem u
  refine ⟨F, hwStarF, hF_sub, fun u ↦ ⟨?_, ?_⟩⟩
  · have hmem : wu u ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem wu (Finset.mem_univ u))
    exact (hwu_gt u).le.trans (Finset.le_sup' (fun w ↦
      rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z)) hmem)
  · refine Finset.sup'_le _ _ fun w hwF ↦ ?_
    rw [localRademacherSup_def]
    exact le_csSup (bddAbove_localRademacher_image hH hL hr hlip hwStar _) ⟨w, hF_sub hwF, rfl⟩

private lemma integral_pi_rademacherMeasure_eq_expect_fin {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) :
    ∫ ω, Φ ω ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      𝔼 ε : Fin n → ℤˣ, Φ (fun i ↦ ((ε i : ℤ) : ℝ)) := by
  have h := ProbabilityTheory.integral_pi_rademacherMeasure_eq_expect (κ := Fin n) Φ
  dsimp only at h
  convert h

/-- **Samplewise expected localized Rademacher supremum bound (`eq:sup_expectation`)**:
for any $n \ge 1$, positive-semidefinite matrix `H`, $L > 0$, $r \ge 0$, `wStar ∈ W`, and sample
`S` satisfying the empirical $L_2$-Lipschitz inequality on `W`, the expected Rademacher supremum
over `localBall W H wStar 0 r` is bounded by `64 * L * r * √(d / n)`. -/
theorem integral_localRademacherSup_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {L r : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hL : 0 < L) (hr : 0 ≤ r)
    (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v)) :
    (∫ ε, localRademacherSup f (localBall W H wStar 0 r) wStar S ε
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ≤
      64 * L * r * Real.sqrt ((d : ℝ) / n) := by
  rw [integral_pi_rademacherMeasure_eq_expect_fin]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨F, hwStarF, hF_sub, hF_approx⟩ :=
    exists_finset_approx_localRademacherSup hH hL.le hr hwStar hlip hη
  let gF : (Fin n → ℤˣ) → ℝ := fun u ↦
    F.sup' ⟨wStar, hwStarF⟩ (fun w ↦
      rademacherMultiplierAvg S (fun i ↦ ((u i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z))
  have hpt : ∀ u : Fin n → ℤˣ,
      localRademacherSup f (localBall W H wStar 0 r) wStar S (fun i ↦ ((u i : ℤ) : ℝ)) ≤
        gF u + η :=
    fun u ↦ sub_le_iff_le_add.mp (hF_approx u).1
  have hexp_le : (𝔼 u : Fin n → ℤˣ,
      localRademacherSup f (localBall W H wStar 0 r) wStar S (fun i ↦ ((u i : ℤ) : ℝ))) ≤
      (𝔼 u : Fin n → ℤˣ, gF u) + η := by
    calc
      (𝔼 u : Fin n → ℤˣ,
          localRademacherSup f (localBall W H wStar 0 r) wStar S (fun i ↦ ((u i : ℤ) : ℝ)))
        ≤ 𝔼 u : Fin n → ℤˣ, (gF u + η) := Finset.expect_le_expect fun u _ ↦ hpt u
      _ = (𝔼 u : Fin n → ℤˣ, gF u) + η := by
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  exact hexp_le.trans (add_le_add_left
    (expect_finset_sup'_rademacherMultiplierAvg_le hn hH hL hr hlip hwStarF hF_sub) η)

end DudleyLocalExpectation

end Papers.arxiv_2302_10726

end

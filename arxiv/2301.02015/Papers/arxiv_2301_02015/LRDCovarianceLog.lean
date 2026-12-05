module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LRDCovariancePower

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.LogAndDirichletLimits
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Logarithmic-Boundary Inner Integrals and Projection Helpers

Establishes Fubini integrability on vertical strips, annulus integrals, and the inner
$u_1$-integral limit for the logarithmic boundary $\upsilon_1 = 1$,
$\gamma > \gamma_0 = 1/\upsilon_2$ (`\eqref{R1lim}`–`\eqref{R5lim}`, `\eqref{kappa1}`) for
Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$:
spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `integrable_indicator_one_add_sq_inv_div_anisoRadial`: 2D integrability on $[-A, A] \times
  \mathbb{R}$ of $(1 + u_2^2)^{-1} \rho(u_1, u_2)^{-1}$ for $\upsilon_1 = 1$.
- `setIntegral_sdiff_Icc_inv_abs_eq`: annulus integral $\int_{[-b, b] \setminus [-a, a]}
  |u|^{-1} \, \mathrm{d}u = 2 \log(b / a)$.
- `tendsto_log_inv_mul_integral_G1_inner`: inner $u_1$-integral limit with the sharp repaired
  factor $2(\gamma \upsilon_2 - 1) L(1, 0)$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{R1lim}`–`\eqref{R5lim}`,
  `\eqref{kappa1}`, Theorem 1.

## Formalization notes
- In Eq. (3.13), the preprint states $\kappa_+^2 = 4\pi L(1,0)\gamma\upsilon_2$
  for $\upsilon_1 = 1$, $\gamma > 1/\upsilon_2$; the sharp asymptotic value is
  $4\pi L(1,0)(\gamma \upsilon_2 - 1)$.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section LogarithmicBoundaryHelpers

/-- Integrability of $(1 + u_2^2)^{-1} \rho(u_1, u_2)^{-1}$ on $[-A, A] \times \mathbb{R}$ when
$\upsilon_1 = 1$ and $\upsilon_2 > 0$. -/
theorem integrable_indicator_one_add_sq_inv_div_anisoRadial {v₂ A : ℝ}
    (hv₂ : 0 < v₂) (hA : 0 ≤ A) :
    Integrable ((Set.Icc (-A) A ×ˢ (Set.univ : Set ℝ)).indicator
      fun u : ℝ × ℝ ↦ (1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹) volume := by
  let S : Set (ℝ × ℝ) := Set.Icc (-A) A ×ˢ (Set.univ : Set ℝ)
  let g : ℝ × ℝ → ℝ := S.indicator fun u : ℝ × ℝ ↦ (1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹
  have hg_meas : AEStronglyMeasurable g volume := by
    have hm1 : Measurable fun u : ℝ × ℝ ↦ (1 + u.2 ^ 2)⁻¹ :=
      (measurable_const.add (measurable_snd.pow_const 2)).inv
    have hm2 : Measurable fun u : ℝ × ℝ ↦ (anisoRadial 1 v₂ u)⁻¹ :=
      ((((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr zero_le_one).add
        ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)).measurable).inv
    exact ((hm1.mul hm2).indicator (measurableSet_Icc.prod MeasurableSet.univ)).aestronglyMeasurable
  rw [Measure.volume_eq_prod, integrable_prod_iff' hg_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
    have heq : (fun u₁ : ℝ ↦ g (u₁, u₂)) =
        (Set.Icc (-A) A).indicator fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹ := by
      ext u₁
      have hu_mem : (u₁, u₂) ∈ S ↔ u₁ ∈ Set.Icc (-A) A := by
        simp [S]
      dsimp only [g]
      by_cases h1 : u₁ ∈ Set.Icc (-A) A
      · rw [Set.indicator_of_mem (hu_mem.mpr h1), Set.indicator_of_mem h1, anisoRadial_apply,
          Real.rpow_one]
      · rw [Set.indicator_of_notMem (mt hu_mem.mp h1), Set.indicator_of_notMem h1]
    rw [heq]
    have hcont : Continuous fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹ := by
      have ha : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
      exact continuous_const.mul ((continuous_abs.add continuous_const).inv₀
        fun u₁ ↦ (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha).ne')
    exact hcont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  · let K : ℝ := 2 * max (max (Real.log (2 * A + 2)) 1) (max 1 v₂)
    have hK_pos : 0 < K := by positivity
    let M : ℝ → ℝ := fun u₂ ↦ (1 + u₂ ^ 2)⁻¹ * (2 * Real.log (1 + A / |u₂| ^ v₂))
    have hM_meas : AEStronglyMeasurable M volume := by
      have hm1 : Measurable fun u₂ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ :=
        (measurable_const.add (measurable_id.pow_const 2)).inv
      have hm2 : Measurable fun u₂ : ℝ ↦ 2 * Real.log (1 + A / |u₂| ^ v₂) :=
        measurable_const.mul (Real.measurable_log.comp
          (measurable_const.add (measurable_const.div
            (continuous_abs.measurable.pow_const v₂))))
      exact (hm1.mul hm2).aestronglyMeasurable
    have hM_int : Integrable M volume := by
      refine (integrable_one_add_abs_log_mul_one_add_sq_inv.const_mul K).mono' hM_meas ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
      have ha : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
      have hlog_nn : 0 ≤ Real.log (1 + A / |u₂| ^ v₂) :=
        Real.log_nonneg (by linarith [div_nonneg hA ha.le])
      have hlog_bd : Real.log (1 + A / |u₂| ^ v₂) ≤
          max (max (Real.log (2 * A + 2)) 1) (max 1 v₂) * (1 + |Real.log (|u₂|)|) := by
        rcases le_or_gt (A / |u₂| ^ v₂) 1 with hle | hlt
        · have h1 := Real.log_le_log (by positivity)
            (by linarith : 1 + A / |u₂| ^ v₂ ≤ 2 * A + 2)
          have hk1 : Real.log (2 * A + 2) ≤ max (max (Real.log (2 * A + 2)) 1) (max 1 v₂) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have hk0 : 0 ≤ max (max (Real.log (2 * A + 2)) 1) (max 1 v₂) :=
            le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_left _ _))
          nlinarith [abs_nonneg (Real.log (|u₂|))]
        · have h1 : 1 + A / |u₂| ^ v₂ ≤ (2 * A + 2) * (|u₂| ^ v₂)⁻¹ := by
            have h1lt : 1 < A * (|u₂| ^ v₂)⁻¹ := by simpa [div_eq_mul_inv] using hlt
            rw [div_eq_mul_inv]
            linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * A ≤ 2 * A + 2)
              (inv_nonneg.mpr ha.le)]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by positivity) (inv_ne_zero ha.ne'), Real.log_inv,
            Real.log_rpow (abs_pos.mpr hu₂)] at h2
          have hk1 : Real.log (2 * A + 2) ≤ max (max (Real.log (2 * A + 2)) 1) (max 1 v₂) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have hk2 : v₂ ≤ max (max (Real.log (2 * A + 2)) 1) (max 1 v₂) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hneg : -Real.log (|u₂|) ≤ |Real.log (|u₂|)| := neg_le_abs _
          nlinarith [abs_nonneg (Real.log (|u₂|))]
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (by linarith))]
      dsimp only [M, K]
      calc (1 + u₂ ^ 2)⁻¹ * (2 * Real.log (1 + A / |u₂| ^ v₂))
          ≤ (1 + u₂ ^ 2)⁻¹ *
              (2 * (max (max (Real.log (2 * A + 2)) 1) (max 1 v₂) * (1 + |Real.log (|u₂|)|))) := by
            gcongr
        _ = (2 * max (max (Real.log (2 * A + 2)) 1) (max 1 v₂)) *
              ((1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹) := by ring
    refine hM_int.congr ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
    have ha : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
    have heq : (fun u₁ : ℝ ↦ ‖g (u₁, u₂)‖) =
        (Set.Icc (-A) A).indicator fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹ := by
      ext u₁
      have hu_mem : (u₁, u₂) ∈ S ↔ u₁ ∈ Set.Icc (-A) A := by simp [S]
      by_cases h1 : u₁ ∈ Set.Icc (-A) A
      · have hnn : 0 ≤ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹ := by positivity
        rw [Set.indicator_of_mem h1, Real.norm_of_nonneg (by
          dsimp only [g]
          rwa [Set.indicator_of_mem (hu_mem.mpr h1), anisoRadial_apply, Real.rpow_one])]
        dsimp only [g]
        rw [Set.indicator_of_mem (hu_mem.mpr h1), anisoRadial_apply, Real.rpow_one]
      · rw [Set.indicator_of_notMem h1]
        dsimp only [g]
        rw [Set.indicator_of_notMem (mt hu_mem.mp h1), norm_zero]
    rw [integral_congr_ae (.of_forall (congrFun heq)), integral_indicator measurableSet_Icc,
      integral_const_mul, integral_Icc_abs_add_inv ha hA]

private lemma integral_sdiff_Icc_even_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {h : ℝ → ℝ} (heven : ∀ u, h (-u) = h u) (hcont : ContinuousOn h (Set.Icc a b)) :
    IntegrableOn h (Set.Icc (-b) b \ Set.Icc (-a) a) volume ∧
      ∫ u in Set.Icc (-b) b \ Set.Icc (-a) a, h u = 2 * ∫ u in a..b, h u := by
  have hsplit : Set.Icc (-b) b \ Set.Icc (-a) a = Set.Ico (-b) (-a) ∪ Set.Ioc a b := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_and_or,
      not_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, hlt | hgt⟩
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, Or.inl h2⟩
      · exact ⟨⟨by linarith, h2⟩, Or.inr h1⟩
  have hdisj : Disjoint (Set.Ico (-b) (-a)) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1, ha]
  have hioc : IntegrableOn h (Set.Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hico : IntegrableOn h (Set.Ico (-b) (-a)) volume := by
    have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := h) (s := Set.Ioc a b)
    rw [hpre] at hm
    exact (hm.mpr hioc).congr_fun (fun u _ ↦ heven u) measurableSet_Ico
  have hint_sdiff : IntegrableOn h (Set.Icc (-b) b \ Set.Icc (-a) a) volume := by
    rw [hsplit]
    exact hico.union hioc
  have hint_neg : ∫ u in Set.Ico (-b) (-a), h u = ∫ u in Set.Ioc a b, h u := by
    have hm := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding h (Set.Ioc a b)
    rw [hpre] at hm
    calc ∫ u in Set.Ico (-b) (-a), h u
        = ∫ u in Set.Ico (-b) (-a), h (-u) :=
          setIntegral_congr_fun measurableSet_Ico fun u _ ↦ (heven u).symm
      _ = ∫ u in Set.Ioc a b, h u := hm
  refine ⟨hint_sdiff, ?_⟩
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hico hioc, hint_neg,
    ← intervalIntegral.integral_of_le hab, two_mul]

/-- Integrability and evaluation of $\int_{[-b, b] \setminus [-a, a]} |u|^{-1} \, \mathrm{d}u =
2 \log(b / a)$ for $0 < a \le b$. -/
theorem setIntegral_sdiff_Icc_inv_abs_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun u : ℝ ↦ |u|⁻¹) (Set.Icc (-b) b \ Set.Icc (-a) a) volume ∧
      ∫ u in Set.Icc (-b) b \ Set.Icc (-a) a, |u|⁻¹ = 2 * Real.log (b / a) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ |u|⁻¹) (Set.Icc a b) :=
    continuous_abs.continuousOn.inv₀ fun u hu ↦ abs_ne_zero.mpr (lt_of_lt_of_le ha hu.1).ne'
  obtain ⟨hint, heq⟩ := integral_sdiff_Icc_even_eq ha hab (fun u ↦ by simp) hcont
  refine ⟨hint, ?_⟩
  rw [heq]
  have hc : ∫ u in a..b, |u|⁻¹ = ∫ u in a..b, u⁻¹ :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hab] at hu
      rw [abs_of_pos (lt_of_lt_of_le ha hu.1)]
  rw [hc, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

private lemma setIntegral_sdiff_Icc_abs_rpow_neg_three_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun u : ℝ ↦ |u| ^ (-3 : ℝ)) (Set.Icc (-b) b \ Set.Icc (-a) a) volume ∧
      ∫ u in Set.Icc (-b) b \ Set.Icc (-a) a, |u| ^ (-3 : ℝ) ≤ a ^ (-2 : ℝ) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ |u| ^ (-3 : ℝ)) (Set.Icc a b) :=
    continuous_abs.continuousOn.rpow_const fun u hu ↦
      Or.inl (abs_ne_zero.mpr (lt_of_lt_of_le ha hu.1).ne')
  obtain ⟨hint, heq⟩ := integral_sdiff_Icc_even_eq ha hab (fun u ↦ by simp) hcont
  refine ⟨hint, ?_⟩
  rw [heq]
  have hc : ∫ u in a..b, |u| ^ (-3 : ℝ) = ∫ u in a..b, u ^ (-3 : ℝ) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hab] at hu
      rw [abs_of_pos (lt_of_lt_of_le ha hu.1)]
  have hnot0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h0 ↦ absurd h0.1 (not_le.mpr ha)
  have hrpow := integral_rpow (a := a) (b := b) (r := (-3 : ℝ)) (Or.inr ⟨by norm_num, hnot0⟩)
  rw [hc, hrpow]
  have hneg : (-3 : ℝ) + 1 = -2 := by norm_num
  rw [hneg]
  have hnn : 0 ≤ b ^ (-2 : ℝ) := Real.rpow_nonneg (lt_of_lt_of_le ha hab).le _
  linarith

private lemma norm_inv_mul_dirichletSum_sub_le {z lam s₁ u₁ : ℝ}
    (hz : 0 < z) (hlam : 1 ≤ lam) (hs₁ : 0 < s₁) :
    ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z⌋.toNat (u₁ / s₁) - (z : ℂ)‖ ≤
      lam⁻¹ + z ^ 2 * |u₁| * (lam / s₁) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  set n := ⌊lam * z⌋.toNat
  have hnn : 0 ≤ ⌊lam * z⌋ := Int.floor_nonneg.mpr (mul_nonneg hlam_pos.le hz.le)
  have hcast : (n : ℝ) = (⌊lam * z⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
  have hn_le : (n : ℝ) ≤ lam * z := hcast ▸ Int.floor_le (lam * z)
  have hn_gt : lam * z - 1 < (n : ℝ) := hcast ▸ Int.sub_one_lt_floor (lam * z)
  have h1_real : |(lam : ℝ)⁻¹ * (n : ℝ) - z| ≤ lam⁻¹ := by
    rw [abs_le]
    have hmul1 := mul_le_mul_of_nonneg_left (show -1 ≤ (n : ℝ) - lam * z by linarith)
      (inv_nonneg.mpr hlam_pos.le)
    have hmul2 := mul_le_mul_of_nonneg_left (show (n : ℝ) - lam * z ≤ 0 by linarith)
      (inv_nonneg.mpr hlam_pos.le)
    have hinv : lam⁻¹ * (lam * z) = z := by field_simp [hlam_pos.ne']
    constructor <;> linarith
  have h1 : ‖(lam : ℂ)⁻¹ * (n : ℂ) - (z : ℂ)‖ ≤ lam⁻¹ := by
    have heq : (lam : ℂ)⁻¹ * (n : ℂ) - (z : ℂ) = (((lam : ℝ)⁻¹ * (n : ℝ) - z : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact h1_real
  have hsum_diff : ‖dirichletSum n (u₁ / s₁) - (n : ℂ)‖ ≤ (n : ℝ) ^ 2 * |u₁ / s₁| := by
    have hn_eq : (n : ℂ) = ∑ _t ∈ Finset.Icc (1 : ℤ) n, (1 : ℂ) := by
      simp [Int.card_Icc]
    rw [dirichletSum_def, hn_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ t ∈ Finset.Icc (1 : ℤ) n,
          (Complex.exp (Complex.I * (t : ℂ) * ((u₁ / s₁ : ℝ) : ℂ)) - 1)‖
        ≤ ∑ t ∈ Finset.Icc (1 : ℤ) n,
            ‖Complex.exp (Complex.I * (t : ℂ) * ((u₁ / s₁ : ℝ) : ℂ)) - 1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc (1 : ℤ) n, (n : ℝ) * |u₁ / s₁| := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht1 : (0 : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast le_trans zero_le_one (Finset.mem_Icc.mp ht).1
          have htn : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
          have harg : Complex.I * (t : ℂ) * ((u₁ / s₁ : ℝ) : ℂ) =
              Complex.I * (((t : ℝ) * (u₁ / s₁) : ℝ) : ℂ) := by
            push_cast; ring
          rw [harg]
          have hbd := (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t : ℝ) * (u₁ / s₁))).trans_eq
            (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht1])
          exact hbd.trans (mul_le_mul_of_nonneg_right htn (abs_nonneg _))
      _ = (n : ℝ) ^ 2 * |u₁ / s₁| := by simp [Int.card_Icc]; ring
  have h2 : ‖(lam : ℂ)⁻¹ * dirichletSum n (u₁ / s₁) - (lam : ℂ)⁻¹ * (n : ℂ)‖ ≤
      z ^ 2 * |u₁| * (lam / s₁) := by
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    calc lam⁻¹ * ‖dirichletSum n (u₁ / s₁) - (n : ℂ)‖
        ≤ lam⁻¹ * ((n : ℝ) ^ 2 * |u₁ / s₁|) :=
          mul_le_mul_of_nonneg_left hsum_diff (inv_nonneg.mpr hlam_pos.le)
      _ ≤ lam⁻¹ * ((lam * z) ^ 2 * (|u₁| / s₁)) := by
          rw [abs_div, abs_of_pos hs₁]
          gcongr
      _ = z ^ 2 * |u₁| * (lam / s₁) := by
          field_simp [hlam_pos.ne', hs₁.ne']
  calc ‖(lam : ℂ)⁻¹ * dirichletSum n (u₁ / s₁) - (z : ℂ)‖
      = ‖((lam : ℂ)⁻¹ * dirichletSum n (u₁ / s₁) - (lam : ℂ)⁻¹ * (n : ℂ)) +
          ((lam : ℂ)⁻¹ * (n : ℂ) - (z : ℂ))‖ := by congr 1; ring
    _ ≤ ‖(lam : ℂ)⁻¹ * dirichletSum n (u₁ / s₁) - (lam : ℂ)⁻¹ * (n : ℂ)‖ +
          ‖(lam : ℂ)⁻¹ * (n : ℂ) - (z : ℂ)‖ := norm_add_le _ _
    _ ≤ z ^ 2 * |u₁| * (lam / s₁) + lam⁻¹ := add_le_add h2 h1
    _ = lam⁻¹ + z ^ 2 * |u₁| * (lam / s₁) := add_comm _ _

private lemma norm_dirichlet_pair_sub_le {x y lam u₁ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hlam : 1 ≤ lam)
    {beta : ℝ} (hu₁ : |u₁| ≤ lam ^ beta / Real.log lam) :
    ‖((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u₁ / lam ^ (1 + beta)) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u₁ / lam ^ (1 + beta)))) -
      ((x * y : ℝ) : ℂ)‖ ≤
      (lam⁻¹ + x ^ 2 * (Real.log lam)⁻¹) * y + x * (lam⁻¹ + y ^ 2 * (Real.log lam)⁻¹) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hlog_nn : 0 ≤ Real.log lam := Real.log_nonneg hlam
  have hs₁ : 0 < lam ^ (1 + beta) := Real.rpow_pos_of_pos hlam_pos _
  have hratio : |u₁| * (lam / lam ^ (1 + beta)) ≤ (Real.log lam)⁻¹ := by
    have heq : lam / lam ^ (1 + beta) = (lam ^ beta)⁻¹ := by
      rw [Real.rpow_add hlam_pos, Real.rpow_one]
      field_simp [hlam_pos.ne', (Real.rpow_pos_of_pos hlam_pos beta).ne']
    rw [heq]
    calc |u₁| * (lam ^ beta)⁻¹ ≤ (lam ^ beta / Real.log lam) * (lam ^ beta)⁻¹ :=
          mul_le_mul_of_nonneg_right hu₁ (inv_nonneg.mpr (Real.rpow_pos_of_pos hlam_pos beta).le)
      _ = (Real.log lam)⁻¹ := by
          field_simp [(Real.rpow_pos_of_pos hlam_pos beta).ne']
  have hax : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u₁ / lam ^ (1 + beta)) - (x : ℂ)‖ ≤
      lam⁻¹ + x ^ 2 * (Real.log lam)⁻¹ := by
    calc ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u₁ / lam ^ (1 + beta)) - (x : ℂ)‖
        ≤ lam⁻¹ + x ^ 2 * |u₁| * (lam / lam ^ (1 + beta)) :=
          norm_inv_mul_dirichletSum_sub_le hx hlam hs₁
      _ = lam⁻¹ + x ^ 2 * (|u₁| * (lam / lam ^ (1 + beta))) := by ring
      _ ≤ lam⁻¹ + x ^ 2 * (Real.log lam)⁻¹ := by gcongr
  have hay : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u₁ / lam ^ (1 + beta)) - (y : ℂ)‖ ≤
      lam⁻¹ + y ^ 2 * (Real.log lam)⁻¹ := by
    calc ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u₁ / lam ^ (1 + beta)) - (y : ℂ)‖
        ≤ lam⁻¹ + y ^ 2 * |u₁| * (lam / lam ^ (1 + beta)) :=
          norm_inv_mul_dirichletSum_sub_le hy hlam hs₁
      _ = lam⁻¹ + y ^ 2 * (|u₁| * (lam / lam ^ (1 + beta))) := by ring
      _ ≤ lam⁻¹ + y ^ 2 * (Real.log lam)⁻¹ := by gcongr
  have hby : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u₁ / lam ^ (1 + beta))‖ ≤ y := by
    simpa [Real.rpow_one] using norm_dirichlet_super_le (beta := 1) hlam_pos hy u₁
  let A : ℂ := (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u₁ / lam ^ (1 + beta))
  let B : ℂ := (lam : ℂ)⁻¹ * dirichletSum ⌊lam * y⌋.toNat (u₁ / lam ^ (1 + beta))
  calc ‖A * starRingEnd ℂ B - ((x * y : ℝ) : ℂ)‖
      = ‖(A - (x : ℂ)) * starRingEnd ℂ B + (x : ℂ) * starRingEnd ℂ (B - (y : ℂ))‖ := by
        congr 1; simp only [map_sub, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    _ ≤ ‖(A - (x : ℂ)) * starRingEnd ℂ B‖ + ‖(x : ℂ) * starRingEnd ℂ (B - (y : ℂ))‖ :=
        norm_add_le _ _
    _ = ‖A - (x : ℂ)‖ * ‖B‖ + x * ‖B - (y : ℂ)‖ := by
        rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    _ ≤ (lam⁻¹ + x ^ 2 * (Real.log lam)⁻¹) * y + x * (lam⁻¹ + y ^ 2 * (Real.log lam)⁻¹) :=
        add_le_add (mul_le_mul hax hby (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hay hx.le)

private lemma tendsto_log_pi_log_div_log :
    Tendsto (fun lam : ℝ ↦ Real.log (Real.pi * Real.log lam) / Real.log lam) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun lam : ℝ ↦ Real.log Real.pi / Real.log lam) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log Real.pi)
  have ht2 : Tendsto (fun lam : ℝ ↦ Real.log (Real.log lam) / Real.log lam) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero.comp
      Real.tendsto_log_atTop
    simpa [Function.comp_def, Real.rpow_one] using h0
  have ht12 := ht1.add ht2
  rw [add_zero] at ht12
  refine ht12.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with lam hlam
  have hlog : 0 < Real.log lam := by
    have := Real.log_lt_log (Real.exp_pos 1) hlam
    rw [Real.log_exp] at this
    linarith
  rw [Real.log_mul Real.pi_pos.ne' hlog.ne', add_div]

private lemma div_log_le_mul_pi_of_exp_le {lam beta : ℝ} (hlam : Real.exp 1 ≤ lam) :
    lam ^ beta / Real.log lam ≤ lam ^ beta * Real.pi := by
  have h1l : 1 < lam := lt_of_lt_of_le
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans h1l
  have hlog : 1 ≤ Real.log lam := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlam
  have hpi_log : 1 ≤ Real.pi * Real.log lam := by nlinarith [Real.two_le_pi]
  calc lam ^ beta / Real.log lam
      ≤ (lam ^ beta * (Real.pi * Real.log lam)) / Real.log lam :=
        div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (Real.rpow_nonneg hlam_pos.le beta) hpi_log) (by linarith)
    _ = lam ^ beta * Real.pi := by field_simp [(by linarith : Real.log lam ≠ 0)]

/-- Inner $u_1$-integral limit for fixed $u_2 \ne 0$ in the logarithmic boundary regime
$\upsilon_1 = 1$, $\gamma > 1 / \upsilon_2$, yielding the sharp coefficient
$2(\gamma \upsilon_2 - 1) L(1, 0)$. -/
theorem tendsto_log_inv_mul_integral_G1_inner {v₂ gamma : ℝ} (hv₂ : 0 < v₂)
    (hgamma : 1 / v₂ < gamma) {L : ℝ × ℝ → ℝ}
    (hcont_L : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}) (heven_L : IsEven2D L)
    (hinv_L : IsGeneralizedInvariant 1 v₂ L) (x y : PosQuad) {u₂ : ℝ} (hu₂ : u₂ ≠ 0) :
    Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ *
      ∫ u₁ in Set.Icc (-lam ^ (gamma * v₂) * Real.pi) (lam ^ (gamma * v₂) * Real.pi),
        (((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ *
              dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)))) *
          (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ gamma) *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ gamma)))).re *
          (L (u₁, u₂) / anisoRadial 1 v₂ (u₁, u₂)))
      atTop (𝓝 (2 * (gamma * v₂ - 1) * L (1, 0) * (x.1.1 * y.1.1) *
        (pairKernel1D x.1.2 y.1.2 u₂).re)) := by
  have hx1p : 0 < x.1.1 := x.2.1
  have hx2p : 0 < x.1.2 := x.2.2
  have hy1p : 0 < y.1.1 := y.2.1
  have hy2p : 0 < y.1.2 := y.2.2
  have hgp : 0 < gamma := lt_trans (div_pos zero_lt_one hv₂) hgamma
  set beta : ℝ := gamma * v₂ - 1
  have hbeta : 0 < beta := sub_pos.mpr ((div_lt_iff₀ hv₂).mp hgamma)
  have hgv : gamma * v₂ = 1 + beta := by dsimp only [beta]; ring
  obtain ⟨M_L, hM_L_pos, hM_L⟩ :=
    abs_le_of_isGeneralizedInvariant zero_lt_one hv₂ hcont_L hinv_L
  obtain ⟨C_proj, hC_proj_pos, hproj⟩ := abs_log_inv_mul_integral_proj_le hbeta hv₂
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) _) (fun _ _ _ _ ↦ rfl)
  let K₁ : ℝ → ℝ → ℂ := fun lam u₁ ↦
    (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)) *
      starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)))
  let K₂ : ℝ → ℂ := fun lam ↦
    ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ gamma) *
      starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ gamma))
  let f₀ : ℝ → ℝ := fun u₁ ↦ L (u₁, u₂) / (|u₁| + |u₂| ^ v₂)
  let M_term : ℝ → ℝ := fun lam ↦ (Real.log lam)⁻¹ *
    ∫ u₁ in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
      (x.1.1 * y.1.1 * (K₂ lam).re) * f₀ u₁
  let I_out : ℝ → ℝ := fun lam ↦ (Real.log lam)⁻¹ *
    ∫ u₁ in Set.Icc (-lam ^ (gamma * v₂) * Real.pi) (lam ^ (gamma * v₂) * Real.pi) \
        Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi),
      (K₁ lam u₁ * K₂ lam).re * f₀ u₁
  let I_mid : ℝ → ℝ := fun lam ↦ (Real.log lam)⁻¹ *
    ∫ u₁ in Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi) \
        Set.Icc (-(lam ^ beta / Real.log lam)) (lam ^ beta / Real.log lam),
      ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁
  let I_core : ℝ → ℝ := fun lam ↦ (Real.log lam)⁻¹ *
    ∫ u₁ in Set.Icc (-(lam ^ beta / Real.log lam)) (lam ^ beta / Real.log lam),
      ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁
  have ha_pos : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
  have hf₀_cont : Continuous f₀ :=
    (continuous_iff_continuousAt.mpr fun u₁ ↦
      (hcont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
        (fun h0 ↦ hu₂ (congrArg Prod.snd h0)))).comp
        (continuous_id.prodMk continuous_const).continuousAt).div
      (continuous_abs.add continuous_const) fun u₁ ↦
        (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha_pos).ne'
  have hf₀_bd : ∀ u₁ : ℝ, |f₀ u₁| ≤ M_L * (|u₁| + |u₂| ^ v₂)⁻¹ := fun u₁ ↦ by
    have hden : 0 < |u₁| + |u₂| ^ v₂ := by linarith [abs_nonneg u₁]
    rw [show f₀ u₁ = L (u₁, u₂) / (|u₁| + |u₂| ^ v₂) from rfl, abs_div, abs_of_pos hden,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hM_L (u₁, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0)))
      (inv_nonneg.mpr hden.le)
  have hK₁_cont : ∀ lam : ℝ, Continuous (K₁ lam) := fun lam ↦ by
    have hc_dir : ∀ k : ℕ, Continuous fun t : ℝ ↦ dirichletSum k t := fun k ↦ by
      have heq : dirichletSum k = fun t : ℝ ↦ ∑ j ∈ Finset.Icc (1 : ℤ) k,
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := funext (dirichletSum_def k)
      rw [heq]
      fun_prop
    exact (continuous_const.mul ((hc_dir _).comp (continuous_id.div_const _))).mul
      (Complex.continuous_conj.comp (continuous_const.mul
        ((hc_dir _).comp (continuous_id.div_const _))))
  have hK₂_bd : ∀ {lam : ℝ}, 0 < lam → ‖K₂ lam‖ ≤ x.1.2 * y.1.2 := fun {lam} hlam ↦ by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (norm_dirichlet_super_le (beta := gamma) hlam x.2.2 u₂)
      (norm_dirichlet_super_le (beta := gamma) hlam y.2.2 u₂) (norm_nonneg _) x.2.2.le
  have hM_lim : Tendsto M_term atTop
      (𝓝 (2 * beta * L (1, 0) * (x.1.1 * y.1.1) * (pairKernel1D x.1.2 y.1.2 u₂).re)) := by
    have hD2 : Tendsto (fun lam : ℝ ↦ (K₂ lam).re) atTop (𝓝 (pairKernel1D x.1.2 y.1.2 u₂).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_dirichlet_pair_complex hgp x.2.2 y.2.2 hu₂)
    have hL2 := tendsto_log_inv_mul_integral_proj hbeta hv₂ hcont_L heven_L hinv_L hu₂
    have hprod := (hD2.const_mul (x.1.1 * y.1.1)).mul hL2
    refine (hprod.congr fun lam ↦ ?_).trans_eq (congrArg 𝓝 (by ring))
    simp only [M_term, integral_const_mul, f₀]
    ring
  have hI_out_lim : Tendsto I_out atTop (𝓝 0) := by
    have hzero : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * (x.1.2 * y.1.2 * M_L)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const
        (x.1.2 * y.1.2 * M_L)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
    have h1l : 1 < lam := lt_of_lt_of_le
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans h1l
    have hlog : 1 ≤ Real.log lam := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlam
    set B₁ : ℝ := lam ^ (gamma * v₂) * Real.pi
    set R : ℝ := lam ^ beta * Real.pi
    have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos hlam_pos beta) Real.pi_pos
    have hRB₁ : R ≤ B₁ := by
      dsimp only [R, B₁]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h1l.le (by linarith [hgv])) Real.pi_pos.le
    obtain ⟨hint_tail, htail_le⟩ := setIntegral_sdiff_Icc_abs_rpow_neg_three_le hR_pos hRB₁
    have heq_I : -lam ^ (gamma * v₂) * Real.pi = -B₁ := by dsimp only [B₁]; ring
    have heq_R : -lam ^ beta * Real.pi = -R := by dsimp only [R]; ring
    dsimp only [I_out]
    rw [heq_I, heq_R, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
    have hdom : ∀ u₁ ∈ Set.Icc (-B₁) B₁ \ Set.Icc (-R) R,
        ‖(K₁ lam u₁ * K₂ lam).re * f₀ u₁‖ ≤ (x.1.2 * y.1.2 * M_L * R ^ 2) * |u₁| ^ (-3 : ℝ) := by
      intro u₁ hu₁
      have hu₁_R : R < |u₁| := not_le.mp fun hle ↦ hu₁.2 (abs_le.mp hle)
      have hu₁_ne : u₁ ≠ 0 := abs_pos.mp (lt_trans hR_pos hu₁_R)
      have hw_mem : u₁ / lam ^ (gamma * v₂) ∈ Set.Icc (-Real.pi) Real.pi := by
        have h1 := hu₁.1
        rw [Set.mem_Icc] at h1
        have hpow_pos : 0 < lam ^ (gamma * v₂) := Real.rpow_pos_of_pos hlam_pos _
        exact ⟨(le_div_iff₀ hpow_pos).mpr (by linarith [h1.1]),
          (div_le_iff₀ hpow_pos).mpr (by linarith [h1.2])⟩
      have hw_ne : u₁ / lam ^ (gamma * v₂) ≠ 0 :=
        div_ne_zero hu₁_ne (Real.rpow_pos_of_pos hlam_pos _).ne'
      have hK1_le : ‖K₁ lam u₁‖ ≤ R ^ 2 * |u₁| ^ (-2 : ℝ) := by
        have hfac : ∀ n : ℕ, ‖(lam : ℂ)⁻¹ * dirichletSum n (u₁ / lam ^ (gamma * v₂))‖ ≤
            R / |u₁| := fun n ↦ by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
          have hpi := norm_dirichletSum_le_pi_div n hw_mem hw_ne
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hlam_pos _), div_div_eq_mul_div] at hpi
          calc lam⁻¹ * ‖dirichletSum n (u₁ / lam ^ (gamma * v₂))‖
              ≤ lam⁻¹ * (Real.pi * lam ^ (gamma * v₂) / |u₁|) :=
                mul_le_mul_of_nonneg_left hpi (inv_nonneg.mpr hlam_pos.le)
            _ = lam⁻¹ * (Real.pi * lam ^ (gamma * v₂)) / |u₁| := by rw [← mul_div_assoc]
            _ = R / |u₁| := by
                rw [show lam⁻¹ * (Real.pi * lam ^ (gamma * v₂)) =
                    (lam ^ (-1 : ℝ) * lam ^ (gamma * v₂)) * Real.pi by
                    rw [Real.rpow_neg_one]; ring,
                  ← Real.rpow_add hlam_pos, show -1 + gamma * v₂ = beta by dsimp only [beta]; ring]
        rw [show K₁ lam u₁ = ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat
              (u₁ / lam ^ (gamma * v₂))) * starRingEnd ℂ ((lam : ℂ)⁻¹ *
                dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂))) from rfl,
          norm_mul, RCLike.norm_conj]
        calc _ ≤ (R / |u₁|) * (R / |u₁|) :=
              mul_le_mul (hfac _) (hfac _) (norm_nonneg _) (by positivity)
          _ = R ^ 2 * |u₁| ^ (-2 : ℝ) := by
              rw [Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
              ring
      have hf_le : |f₀ u₁| ≤ M_L * |u₁| ^ (-1 : ℝ) := by
        have h1 : (|u₁| + |u₂| ^ v₂)⁻¹ ≤ |u₁|⁻¹ :=
          inv_anti₀ (abs_pos.mpr hu₁_ne) (by linarith [ha_pos.le])
        rw [Real.rpow_neg_one]
        exact (hf₀_bd u₁).trans (mul_le_mul_of_nonneg_left h1 hM_L_pos.le)
      have hre_le : ‖(K₁ lam u₁ * K₂ lam).re * f₀ u₁‖ ≤
          (R ^ 2 * |u₁| ^ (-2 : ℝ)) * (x.1.2 * y.1.2) * (M_L * |u₁| ^ (-1 : ℝ)) := by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
          (mul_le_mul hK1_le (hK₂_bd hlam_pos) (norm_nonneg _) (by positivity))))
          hf_le (abs_nonneg _) (by positivity)
      calc ‖(K₁ lam u₁ * K₂ lam).re * f₀ u₁‖
          ≤ (R ^ 2 * |u₁| ^ (-2 : ℝ)) * (x.1.2 * y.1.2) * (M_L * |u₁| ^ (-1 : ℝ)) := hre_le
        _ = (x.1.2 * y.1.2 * M_L * R ^ 2) * (|u₁| ^ (-2 : ℝ) * |u₁| ^ (-1 : ℝ)) := by ring
        _ = (x.1.2 * y.1.2 * M_L * R ^ 2) * |u₁| ^ (-3 : ℝ) := by
            rw [← Real.rpow_add (abs_pos.mpr hu₁_ne), show (-2 : ℝ) + -1 = -3 by norm_num]
    have hint_g : IntegrableOn (fun u₁ : ℝ ↦ (K₁ lam u₁ * K₂ lam).re * f₀ u₁)
        (Set.Icc (-B₁) B₁ \ Set.Icc (-R) R) volume :=
      (((Complex.continuous_re.comp ((hK₁_cont lam).mul continuous_const)).mul
        hf₀_cont).continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset)
    calc |∫ u₁ in Set.Icc (-B₁) B₁ \ Set.Icc (-R) R, (K₁ lam u₁ * K₂ lam).re * f₀ u₁|
        ≤ ∫ u₁ in Set.Icc (-B₁) B₁ \ Set.Icc (-R) R,
            (x.1.2 * y.1.2 * M_L * R ^ 2) * |u₁| ^ (-3 : ℝ) := by
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_g.norm
            (hint_tail.const_mul _) (measurableSet_Icc.diff measurableSet_Icc) hdom)
      _ = (x.1.2 * y.1.2 * M_L * R ^ 2) * ∫ u₁ in Set.Icc (-B₁) B₁ \ Set.Icc (-R) R,
            |u₁| ^ (-3 : ℝ) := integral_const_mul _ _
      _ ≤ (x.1.2 * y.1.2 * M_L * R ^ 2) * R ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = x.1.2 * y.1.2 * M_L := by
          rw [mul_assoc, ← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos,
            show ((2 : ℕ) : ℝ) + -2 = 0 by norm_num, Real.rpow_zero, mul_one]
  have hI_mid_lim : Tendsto I_mid atTop (𝓝 0) := by
    have hzero : Tendsto (fun lam : ℝ ↦
        (4 * x.1.1 * y.1.1 * x.1.2 * y.1.2 * M_L) *
          (Real.log (Real.pi * Real.log lam) / Real.log lam)) atTop (𝓝 0) := by
      simpa using tendsto_log_pi_log_div_log.const_mul (4 * x.1.1 * y.1.1 * x.1.2 * y.1.2 * M_L)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
    have h1l : 1 < lam := lt_of_lt_of_le
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans h1l
    have hlog : 1 ≤ Real.log lam := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlam
    set T : ℝ := lam ^ beta / Real.log lam
    set R : ℝ := lam ^ beta * Real.pi
    have hT_pos : 0 < T := div_pos (Real.rpow_pos_of_pos hlam_pos beta) (by linarith)
    have hTR : T ≤ R := div_log_le_mul_pi_of_exp_le hlam
    obtain ⟨hint_inv, hinv_eq⟩ := setIntegral_sdiff_Icc_inv_abs_eq hT_pos hTR
    have heq_R : -lam ^ beta * Real.pi = -R := by dsimp only [R]; ring
    dsimp only [I_mid]
    rw [heq_R, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
    have hint_g : IntegrableOn
        (fun u₁ : ℝ ↦ ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁)
        (Set.Icc (-R) R \ Set.Icc (-T) T) volume :=
      (((Complex.continuous_re.comp (((hK₁_cont lam).sub continuous_const).mul
        continuous_const)).mul hf₀_cont).continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset)
    have hdom : ∀ u₁ ∈ Set.Icc (-R) R \ Set.Icc (-T) T,
        ‖((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁‖ ≤
          (2 * x.1.1 * y.1.1 * x.1.2 * y.1.2 * M_L) * |u₁|⁻¹ := fun u₁ hu₁ ↦ by
      have hu₁_T : T < |u₁| := not_le.mp fun hle ↦ hu₁.2 (abs_le.mp hle)
      have hu₁_ne : u₁ ≠ 0 := abs_pos.mp (lt_trans hT_pos hu₁_T)
      have hK1_le : ‖K₁ lam u₁‖ ≤ x.1.1 * y.1.1 := by
        rw [show K₁ lam u₁ = ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat
              (u₁ / lam ^ (gamma * v₂))) * starRingEnd ℂ ((lam : ℂ)⁻¹ *
                dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂))) from rfl,
          norm_mul, RCLike.norm_conj]
        have hx1 := norm_dirichlet_super_le (beta := 1) (alpha := gamma * v₂) hlam_pos x.2.1 u₁
        have hy1 := norm_dirichlet_super_le (beta := 1) (alpha := gamma * v₂) hlam_pos y.2.1 u₁
        simp only [Real.rpow_one] at hx1 hy1
        exact mul_le_mul hx1 hy1 (norm_nonneg _) x.2.1.le
      have hKdiff : ‖K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)‖ ≤ 2 * x.1.1 * y.1.1 := by
        calc ‖K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)‖
            ≤ ‖K₁ lam u₁‖ + ‖((x.1.1 * y.1.1 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ ≤ x.1.1 * y.1.1 + x.1.1 * y.1.1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos x.2.1 y.2.1)]
              exact add_le_add hK1_le le_rfl
          _ = 2 * x.1.1 * y.1.1 := by ring
      have hf_le : |f₀ u₁| ≤ M_L * |u₁|⁻¹ :=
        (hf₀_bd u₁).trans (mul_le_mul_of_nonneg_left
          (inv_anti₀ (abs_pos.mpr hu₁_ne) (by linarith [ha_pos.le])) hM_L_pos.le)
      rw [Real.norm_eq_abs, abs_mul]
      calc |((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re| * |f₀ u₁|
          ≤ (2 * x.1.1 * y.1.1 * (x.1.2 * y.1.2)) * (M_L * |u₁|⁻¹) :=
            mul_le_mul ((Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
              (mul_le_mul hKdiff (hK₂_bd hlam_pos) (norm_nonneg _) (by positivity))))
              hf_le (abs_nonneg _) (by positivity)
        _ = (2 * x.1.1 * y.1.1 * x.1.2 * y.1.2 * M_L) * |u₁|⁻¹ := by ring
    have hRT : R / T = Real.pi * Real.log lam := by
      dsimp only [R, T]
      field_simp [(Real.rpow_pos_of_pos hlam_pos beta).ne', (by linarith : Real.log lam ≠ 0)]
    calc (Real.log lam)⁻¹ *
          |∫ u₁ in Set.Icc (-R) R \ Set.Icc (-T) T,
            ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁|
        ≤ (Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-R) R \ Set.Icc (-T) T,
            (2 * x.1.1 * y.1.1 * x.1.2 * y.1.2 * M_L) * |u₁|⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
          exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_g.norm
            (hint_inv.const_mul _) (measurableSet_Icc.diff measurableSet_Icc) hdom)
      _ = (4 * x.1.1 * y.1.1 * x.1.2 * y.1.2 * M_L) *
            (Real.log (Real.pi * Real.log lam) / Real.log lam) := by
          rw [integral_const_mul, hinv_eq, hRT, div_eq_mul_inv]; ring
  have hI_core_lim : Tendsto I_core atTop (𝓝 0) := by
    let eps : ℝ → ℝ := fun lam ↦
      (lam⁻¹ + x.1.1 ^ 2 * (Real.log lam)⁻¹) * y.1.1 +
        x.1.1 * (lam⁻¹ + y.1.1 ^ 2 * (Real.log lam)⁻¹)
    have heps_lim : Tendsto eps atTop (𝓝 0) := by
      have ht_inv : Tendsto (fun lam : ℝ ↦ lam⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have ht_log : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      have h1 := (ht_inv.add (ht_log.const_mul (x.1.1 ^ 2))).mul_const y.1.1
      have h2 := (ht_inv.add (ht_log.const_mul (y.1.1 ^ 2))).const_mul x.1.1
      simpa [eps] using h1.add h2
    let C₀ : ℝ := x.1.2 * y.1.2 * M_L * (C_proj * (1 + |Real.log (|u₂|)|))
    have hzero : Tendsto (fun lam : ℝ ↦ eps lam * C₀) atTop (𝓝 0) := by
      simpa using heps_lim.mul_const C₀
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1))] with lam hlam
    have hlam2 : 2 ≤ lam := (le_max_left _ _).trans hlam
    have hlamE : Real.exp 1 ≤ lam := (le_max_right _ _).trans hlam
    have h1l : 1 < lam := by linarith
    have hlam_pos : 0 < lam := by linarith
    have hlog : 1 ≤ Real.log lam := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlamE
    have hlog_pos : 0 < Real.log lam := by linarith
    have heps_nn : 0 ≤ eps lam := by dsimp only [eps]; positivity
    set T : ℝ := lam ^ beta / Real.log lam
    set R : ℝ := lam ^ beta * Real.pi
    have hTR : T ≤ R := div_log_le_mul_pi_of_exp_le hlamE
    have hint_g : IntegrableOn
        (fun u₁ : ℝ ↦ ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁)
        (Set.Icc (-T) T) volume :=
      (((Complex.continuous_re.comp (((hK₁_cont lam).sub continuous_const).mul
        continuous_const)).mul hf₀_cont).continuousOn.integrableOn_Icc)
    have hint_abs : IntegrableOn (fun u₁ : ℝ ↦ (|u₁| + |u₂| ^ v₂)⁻¹) (Set.Icc (-T) T) volume :=
      ((continuous_abs.add continuous_const).inv₀ fun u₁ ↦
        (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha_pos).ne').continuousOn.integrableOn_Icc
    have hint_absR : IntegrableOn (fun u₁ : ℝ ↦ (|u₁| + |u₂| ^ v₂)⁻¹) (Set.Icc (-R) R) volume :=
      ((continuous_abs.add continuous_const).inv₀ fun u₁ ↦
        (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha_pos).ne').continuousOn.integrableOn_Icc
    have hdom : ∀ u₁ ∈ Set.Icc (-T) T,
        ‖((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁‖ ≤
          (eps lam * x.1.2 * y.1.2 * M_L) * (|u₁| + |u₂| ^ v₂)⁻¹ := fun u₁ hu₁ ↦ by
      have hKdiff := norm_dirichlet_pair_sub_le x.2.1 y.2.1 h1l.le
        (beta := beta) (abs_le.mpr hu₁)
      rw [← hgv] at hKdiff
      rw [Real.norm_eq_abs, abs_mul]
      calc |((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re| * |f₀ u₁|
          ≤ (eps lam * (x.1.2 * y.1.2)) * (M_L * (|u₁| + |u₂| ^ v₂)⁻¹) :=
            mul_le_mul ((Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
              (mul_le_mul hKdiff (hK₂_bd hlam_pos) (norm_nonneg _) heps_nn)))
              (hf₀_bd u₁) (abs_nonneg _) (by positivity)
        _ = (eps lam * x.1.2 * y.1.2 * M_L) * (|u₁| + |u₂| ^ v₂)⁻¹ := by ring
    have hsub_T : Set.Icc (-T) T ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc (by linarith) hTR
    have hmono_int : ∫ u₁ in Set.Icc (-T) T, (|u₁| + |u₂| ^ v₂)⁻¹ ≤
        ∫ u₁ in Set.Icc (-R) R, (|u₁| + |u₂| ^ v₂)⁻¹ :=
      setIntegral_mono_set hint_absR (.of_forall fun u₁ ↦ by positivity)
        (Eventually.of_forall fun u₁ hu₁ ↦ hsub_T hu₁)
    have hproj_u := hproj hlam2 hu₂
    simp only [one_div] at hproj_u
    have hproj_nn : (Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-R) R, (|u₁| + |u₂| ^ v₂)⁻¹ ≤
        C_proj * (1 + |Real.log (|u₂|)|) := by
      have heq1 : -R = -lam ^ beta * Real.pi := by dsimp only [R]; ring
      rw [heq1]
      exact (le_abs_self _).trans hproj_u
    dsimp only [I_core]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hlog_pos)]
    calc (Real.log lam)⁻¹ *
          |∫ u₁ in Set.Icc (-T) T,
            ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁|
        ≤ (Real.log lam)⁻¹ *
            ((eps lam * x.1.2 * y.1.2 * M_L) * ∫ u₁ in Set.Icc (-T) T, (|u₁| + |u₂| ^ v₂)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
          rw [← integral_const_mul]
          exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_g.norm
            (hint_abs.const_mul _) measurableSet_Icc hdom)
      _ ≤ (eps lam * x.1.2 * y.1.2 * M_L) *
            ((Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-R) R, (|u₁| + |u₂| ^ v₂)⁻¹) := by
          rw [show (Real.log lam)⁻¹ *
              ((eps lam * x.1.2 * y.1.2 * M_L) * ∫ u₁ in Set.Icc (-T) T, (|u₁| + |u₂| ^ v₂)⁻¹) =
              (eps lam * x.1.2 * y.1.2 * M_L) *
                ((Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-T) T, (|u₁| + |u₂| ^ v₂)⁻¹) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr hlog_pos.le)) (by positivity)
      _ ≤ (eps lam * x.1.2 * y.1.2 * M_L) * (C_proj * (1 + |Real.log (|u₂|)|)) :=
          mul_le_mul_of_nonneg_left hproj_nn (by positivity)
      _ = eps lam * C₀ := by dsimp only [C₀]; ring
  have hsum := ((hM_lim.add hI_out_lim).add hI_mid_lim).add hI_core_lim
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlam
  have h1l : 1 < lam := lt_of_lt_of_le
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans h1l
  set B₁ : ℝ := lam ^ (gamma * v₂) * Real.pi
  set R : ℝ := lam ^ beta * Real.pi
  set T : ℝ := lam ^ beta / Real.log lam
  have hTR : T ≤ R := div_log_le_mul_pi_of_exp_le hlam
  have hRB₁ : R ≤ B₁ := by
    dsimp only [R, B₁]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h1l.le (by linarith [hgv])) Real.pi_pos.le
  have hint_B₁ : IntegrableOn (fun u₁ : ℝ ↦ (K₁ lam u₁ * K₂ lam).re * f₀ u₁)
      (Set.Icc (-B₁) B₁) volume :=
    ((Complex.continuous_re.comp ((hK₁_cont lam).mul continuous_const)).mul
      hf₀_cont).continuousOn.integrableOn_Icc
  have hint_R : IntegrableOn
      (fun u₁ : ℝ ↦ ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁)
      (Set.Icc (-R) R) volume :=
    ((Complex.continuous_re.comp (((hK₁_cont lam).sub continuous_const).mul
      continuous_const)).mul hf₀_cont).continuousOn.integrableOn_Icc
  have hint_R_main : IntegrableOn
      (fun u₁ : ℝ ↦ (x.1.1 * y.1.1 * (K₂ lam).re) * f₀ u₁) (Set.Icc (-R) R) volume :=
    (hf₀_cont.const_mul _).continuousOn.integrableOn_Icc
  have hsub_R_B1 : Set.Icc (-R) R ⊆ Set.Icc (-B₁) B₁ := Set.Icc_subset_Icc (by linarith) hRB₁
  have hsub_T_R : Set.Icc (-T) T ⊆ Set.Icc (-R) R := Set.Icc_subset_Icc (by linarith) hTR
  have hsp1 : ∫ u₁ in Set.Icc (-B₁) B₁ \ Set.Icc (-R) R, (K₁ lam u₁ * K₂ lam).re * f₀ u₁ =
      (∫ u₁ in Set.Icc (-B₁) B₁, (K₁ lam u₁ * K₂ lam).re * f₀ u₁) -
        ∫ u₁ in Set.Icc (-R) R, (K₁ lam u₁ * K₂ lam).re * f₀ u₁ := by
    have hun := setIntegral_union disjoint_sdiff_self_left measurableSet_Icc
      (hint_B₁.mono_set Set.sdiff_subset) (hint_B₁.mono_set hsub_R_B1)
    rw [Set.sdiff_union_of_subset hsub_R_B1] at hun
    linarith
  have hsp2 : ∫ u₁ in Set.Icc (-R) R \ Set.Icc (-T) T,
        ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁ =
      (∫ u₁ in Set.Icc (-R) R,
          ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁) -
        ∫ u₁ in Set.Icc (-T) T,
          ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁ := by
    have hun := setIntegral_union disjoint_sdiff_self_left measurableSet_Icc
      (hint_R.mono_set Set.sdiff_subset) (hint_R.mono_set hsub_T_R)
    rw [Set.sdiff_union_of_subset hsub_T_R] at hun
    linarith
  have hadd_R : ∫ u₁ in Set.Icc (-R) R, (K₁ lam u₁ * K₂ lam).re * f₀ u₁ =
      (∫ u₁ in Set.Icc (-R) R, (x.1.1 * y.1.1 * (K₂ lam).re) * f₀ u₁) +
      ∫ u₁ in Set.Icc (-R) R, ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁ := by
    rw [← integral_add hint_R_main hint_R]
    refine setIntegral_congr_fun measurableSet_Icc fun u₁ _ ↦ ?_
    have hre : (K₁ lam u₁ * K₂ lam).re =
        x.1.1 * y.1.1 * (K₂ lam).re + ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re := by
      have h1 : (((x.1.1 * y.1.1 : ℝ) : ℂ) * K₂ lam).re = x.1.1 * y.1.1 * (K₂ lam).re := by
        rw [Complex.re_ofReal_mul]
      rw [← h1, ← Complex.add_re, ← add_mul, add_sub_cancel]
    rw [hre]; ring
  have heq_B₁ : -lam ^ (gamma * v₂) * Real.pi = -B₁ := by dsimp only [B₁]; ring
  have heq_R : -lam ^ beta * Real.pi = -R := by dsimp only [R]; ring
  dsimp only [M_term, I_out, I_mid, I_core]
  rw [heq_B₁, heq_R]
  have hfin : (∫ u₁ in Set.Icc (-B₁) B₁, (K₁ lam u₁ * K₂ lam).re * f₀ u₁) =
      (∫ u₁ in Set.Icc (-R) R, (x.1.1 * y.1.1 * (K₂ lam).re) * f₀ u₁) +
      (∫ u₁ in Set.Icc (-B₁) B₁ \ Set.Icc (-R) R, (K₁ lam u₁ * K₂ lam).re * f₀ u₁) +
      (∫ u₁ in Set.Icc (-R) R \ Set.Icc (-T) T,
        ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁) +
      (∫ u₁ in Set.Icc (-T) T,
        ((K₁ lam u₁ - ((x.1.1 * y.1.1 : ℝ) : ℂ)) * K₂ lam).re * f₀ u₁) := by
    linarith [hsp1, hsp2, hadd_R]
  have hcongr_int : ∫ u₁ in Set.Icc (-B₁) B₁,
      (((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ *
            dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)))) *
        (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ gamma) *
          starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ gamma)))).re *
        (L (u₁, u₂) / anisoRadial 1 v₂ (u₁, u₂)) =
      ∫ u₁ in Set.Icc (-B₁) B₁, (K₁ lam u₁ * K₂ lam).re * f₀ u₁ := by
    refine setIntegral_congr_fun measurableSet_Icc fun u₁ _ ↦ ?_
    dsimp only [K₁, K₂, f₀]
    rw [anisoRadial_apply, Real.rpow_one]
  rw [hcongr_int, hfin]
  ring

end LogarithmicBoundaryHelpers

end Papers.arxiv_2301_02015

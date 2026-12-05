module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.FourierSystem

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Parseval Identities, Completeness, and Complementary-Mode Bounds on $L_2(0, \pi; \mathbb{C})$

Parseval identities, completeness, $\ell_2$ recovery bounds, and complementary-mode kernel
bounds in Lean with standard Lean axioms for Maria Kuznetsova, *Uniform stability of recovering the
Sturm-Liouville operators with frozen argument* (`arXiv:2304.02090v1`,
`main.tex`).

## Main declarations

* **Square-summability, Parseval identities, and completeness**:
  `Papers.arxiv_2304_02090.hasSum_potentialCoeff_sq_of_ne_one_one`,
  `Papers.arxiv_2304_02090.hasSum_potentialCoeff_sq_one_one_succ`,
  `Papers.arxiv_2304_02090.norm_sq_eq_potentialCoeff_one_one`,
  `Papers.arxiv_2304_02090.memℓp_potentialCoeff`,
  `Papers.arxiv_2304_02090.eq_zero_of_forall_potentialCoeff_eq_zero`,
  `Papers.arxiv_2304_02090.eq_of_forall_potentialCoeff_eq`.
* **Potential recovery norm bounds and $(\Omega, \overline{\Omega})$ splitting**:
  `Papers.arxiv_2304_02090.norm_potentialL2_eq_sqrt_two_div_pi_ell2SeqNorm`,
  `Papers.arxiv_2304_02090.norm_potentialL2_le_sqrt_two_div_pi_ell2SeqNorm`,
  `Papers.arxiv_2304_02090.norm_sub_le_sqrt_two_div_pi_ell2SeqNorm`,
  `Papers.arxiv_2304_02090.norm_sub_le_potentialCoeff_split`.
* **Complementary-mode Parseval bounds for characteristic-function kernels**:
  `Papers.arxiv_2304_02090.memℓp_modeComplDiff_integral`,
  `Papers.arxiv_2304_02090.norm_le_sqrt_two_div_pi_modeComplDiff_integral`,
  `Papers.arxiv_2304_02090.eq_zero_of_forall_modeComplDiff_integral_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, Fourier coefficient regularity $\{\xi_n\}_{n \in \Omega} \in \ell_2$ (`line 93`):
    `memℓp_potentialCoeff`.
  - Section 2, uniqueness and $L_2(0, \pi)$ recovery of the kernel $W$ in `\eqref{Delta}`
    (`lines 144–150`): `memℓp_modeComplDiff_integral`,
    `norm_le_sqrt_two_div_pi_modeComplDiff_integral`,
    `eq_zero_of_forall_modeComplDiff_integral_eq_zero`.
  - Section 3, orthogonal basis normalization (`lines 202–203`):
    `hasSum_potentialCoeff_sq_of_ne_one_one`, `norm_sq_eq_potentialCoeff_one_one`,
    `eq_zero_of_forall_potentialCoeff_eq_zero`, `eq_of_forall_potentialCoeff_eq`.
  - Section 3, inequality `\eqref{hat q}` (`lines 204–207`):
    `norm_potentialL2_le_sqrt_two_div_pi_ell2SeqNorm`, `norm_sub_le_sqrt_two_div_pi_ell2SeqNorm`,
    `norm_sub_le_potentialCoeff_split`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology lp

private lemma summable_pnat_iff_add_one {g : ℕ+ → ℝ} :
    Summable g ↔ Summable (fun n : ℕ+ ↦ g (n + 1)) := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff (f := g),
    ← Equiv.pnatEquivNat.symm.summable_iff (f := fun n : ℕ+ ↦ g (n + 1)),
    ← summable_nat_add_iff 1 (f := g ∘ Equiv.pnatEquivNat.symm)]
  exact summable_congr fun k ↦ congrArg g (PNat.eq rfl)

private lemma tsum_pnat_eq_one_add_tsum_add_one {g : ℕ+ → ℝ} (hg : Summable g) :
    (∑' n : ℕ+, g n) = g 1 + ∑' n : ℕ+, g (n + 1) := by
  have hg_nat : Summable (g ∘ Equiv.pnatEquivNat.symm) :=
    Equiv.pnatEquivNat.symm.summable_iff.mpr hg
  rw [← Equiv.pnatEquivNat.symm.tsum_eq g,
    show (∑' c : ℕ, g (Equiv.pnatEquivNat.symm c)) =
      (g ∘ Equiv.pnatEquivNat.symm) 0 + ∑' c : ℕ, (g ∘ Equiv.pnatEquivNat.symm) (c + 1) from
      hg_nat.tsum_eq_zero_add,
    ← Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ g (n + 1))]
  rfl

private noncomputable def symExtPi (f : ℝ → ℂ) : ℝ → ℂ := by
  classical exact (Iic Real.pi).piecewise f fun t ↦ f (2 * Real.pi - t)

private lemma symExtPi_of_le (f : ℝ → ℂ) {t : ℝ} (ht : t ≤ Real.pi) :
    symExtPi f t = f t := by
  classical exact Set.piecewise_eq_of_mem _ _ _ ht

private lemma symExtPi_of_gt (f : ℝ → ℂ) {t : ℝ} (ht : Real.pi < t) :
    symExtPi f t = f (2 * Real.pi - t) := by
  classical exact Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr ht)

private lemma memLp_symExtPi {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 Real.pi))) :
    MemLp (symExtPi f) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  classical
  have hset1 : Iic Real.pi ∩ Ioc 0 (2 * Real.pi) = Ioc 0 Real.pi := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ht ↦ ⟨ht.2.1, ht.1⟩, fun ht ↦ ⟨ht.2, ht.1, by linarith [Real.pi_pos, ht.2]⟩⟩
  have hset2 : (Iic Real.pi)ᶜ ∩ Ioc 0 (2 * Real.pi) = Ioc Real.pi (2 * Real.pi) := by
    ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Ioc]
    exact ⟨fun ht ↦ ⟨ht.1, ht.2.2⟩, fun ht ↦ ⟨ht.1, by linarith [Real.pi_pos, ht.1], ht.2⟩⟩
  refine MemLp.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Iic, hset1]; exact hf
  · rw [Measure.restrict_restrict measurableSet_Iic.compl, hset2]
    have hmp : MeasurePreserving (fun t : ℝ ↦ 2 * Real.pi - t)
        (volume.restrict (Ioc Real.pi (2 * Real.pi))) (volume.restrict (Ico 0 Real.pi)) := by
      have h := ((volume : Measure ℝ).measurePreserving_sub_left (2 * Real.pi)).restrict_preimage
        (measurableSet_Ico (a := (0 : ℝ)) (b := Real.pi))
      rwa [Set.preimage_const_sub_Ico, show 2 * Real.pi - Real.pi = Real.pi by ring,
        sub_zero] at h
    have hf' : MemLp f 2 (volume.restrict (Ico 0 Real.pi)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hf'.comp_measurePreserving hmp

private lemma integral_norm_sq_symExtPi {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 Real.pi))) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ‖symExtPi f t‖ ^ 2) =
      2 * ∫ t in (0 : ℝ)..Real.pi, ‖f t‖ ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hExt := memLp_symExtPi hf
  obtain ⟨hIntL, hIntR⟩ := intervalIntegrable_split Real.pi_pos.le (by linarith [Real.pi_pos])
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
      (hExt.integrable_norm_pow' (p := 2)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hIntL hIntR]
  have hleft : (∫ t in (0 : ℝ)..Real.pi, ‖symExtPi f t‖ ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at ht; rw [symExtPi_of_le f ht.2])
  have hright : (∫ t in Real.pi..(2 * Real.pi), ‖symExtPi f t‖ ^ 2) =
      ∫ u in (0 : ℝ)..Real.pi, ‖f u‖ ^ 2 := by
    have hcongr : (∫ t in Real.pi..(2 * Real.pi), ‖symExtPi f t‖ ^ 2) =
        ∫ t in Real.pi..(2 * Real.pi), ‖f (2 * Real.pi - t)‖ ^ 2 :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht; rw [symExtPi_of_gt f ht.1])
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ ‖f u‖ ^ 2)
      (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
    simpa [show 2 * Real.pi - Real.pi = Real.pi by ring] using hsub
  rw [hleft, hright, two_mul]

private lemma integral_symExtPi_mul_continuous {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 Real.pi))) {F : ℝ → ℂ} (hFc : Continuous F) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), symExtPi f t * F t) =
      ∫ u in (0 : ℝ)..Real.pi, f u * (F u + F (2 * Real.pi - u)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hExt := memLp_symExtPi hf
  have hfin2 : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    isFiniteMeasure_restrict.mpr (by simp [ENNReal.mul_eq_top])
  have hExt_int : IntervalIntegrable (symExtPi f) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hExt.integrable one_le_two)
  obtain ⟨hProdL, hProdR⟩ := intervalIntegrable_split Real.pi_pos.le (by linarith [Real.pi_pos])
    (hExt_int.mul_continuousOn hFc.continuousOn)
  have hfin1 : IsFiniteMeasure (volume.restrict (Ioc 0 Real.pi)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hf_int : IntervalIntegrable f volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr (hf.integrable one_le_two)
  have hleft : (∫ t in (0 : ℝ)..Real.pi, symExtPi f t * F t) =
      ∫ u in (0 : ℝ)..Real.pi, f u * F u :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at ht; rw [symExtPi_of_le f ht.2])
  have hright : (∫ t in Real.pi..(2 * Real.pi), symExtPi f t * F t) =
      ∫ u in (0 : ℝ)..Real.pi, f u * F (2 * Real.pi - u) := by
    have hcongr : (∫ t in Real.pi..(2 * Real.pi), symExtPi f t * F t) =
        ∫ t in Real.pi..(2 * Real.pi),
          f (2 * Real.pi - t) * F (2 * Real.pi - (2 * Real.pi - t)) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
        rw [symExtPi_of_gt f ht.1, sub_sub_cancel])
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ f u * F (2 * Real.pi - u)) (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
    simpa [show 2 * Real.pi - Real.pi = Real.pi by ring] using hsub
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ f u * F u) volume 0 Real.pi :=
    hf_int.mul_continuousOn hFc.continuousOn
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ f u * F (2 * Real.pi - u)) volume 0 Real.pi :=
    hf_int.mul_continuousOn (hFc.comp (continuous_const.sub continuous_id)).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hProdL hProdR, hleft, hright,
    ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

private lemma hasSum_potentialCoeff_sq_zero_one (q : PotentialL2) :
    HasSum (fun n : ℕ+ ↦ (2 / Real.pi) * ‖potentialCoeff q 0 1 n‖ ^ 2) (‖q‖ ^ 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hqIoc := memLp_Ioc_potentialL2 q
  have hSine := hasSum_sine_parseval h2pi (memLp_symExtPi hqIoc)
  rw [integral_norm_sq_symExtPi hqIoc, ← norm_sq_potentialL2_eq_intervalIntegral q] at hSine
  let b : ℕ → ℝ := fun k ↦
    Real.pi⁻¹ * ‖∫ t in (0 : ℝ)..(2 * Real.pi),
      symExtPi (q : ℝ → ℂ) t * Complex.sin ((k : ℂ) * Real.pi * t / ((2 * Real.pi : ℝ) : ℂ))‖ ^ 2
  have hb0 : b 0 = 0 := by simp [b]
  have hb_sum : HasSum b (2 * ‖q‖ ^ 2) := by
    rw [show 2 * ‖q‖ ^ 2 = 2 * ‖q‖ ^ 2 + b 0 by rw [hb0, add_zero],
      ← hasSum_pnat_iff (f := b)]
    refine hSine.congr_fun fun n ↦ ?_
    dsimp only [b]
    have hcoeff : (2 : ℝ) / (2 * Real.pi) = Real.pi⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [hcoeff]
  have hb_even : ∀ k : ℕ, b (2 * k) = 0 := fun k ↦ by
    dsimp only [b]
    have hint0 : (∫ t in (0 : ℝ)..(2 * Real.pi), symExtPi (q : ℝ → ℂ) t *
        Complex.sin (((2 * k : ℕ) : ℂ) * Real.pi * t / ((2 * Real.pi : ℝ) : ℂ))) = 0 := by
      rw [integral_symExtPi_mul_continuous hqIoc
        (F := fun t : ℝ ↦
          Complex.sin (((2 * k : ℕ) : ℂ) * Real.pi * t / ((2 * Real.pi : ℝ) : ℂ)))
        (by fun_prop)]
      have hpt : ∀ u : ℝ,
          Complex.sin (((2 * k : ℕ) : ℂ) * Real.pi * u / ((2 * Real.pi : ℝ) : ℂ)) +
            Complex.sin (((2 * k : ℕ) : ℂ) * Real.pi * (2 * Real.pi - u : ℝ) /
              ((2 * Real.pi : ℝ) : ℂ)) = 0 := fun u ↦ by
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have ha1 : ((2 * k : ℕ) : ℂ) * Real.pi * u / ((2 * Real.pi : ℝ) : ℂ) =
            (((k : ℝ) * u : ℝ) : ℂ) := by push_cast; field_simp [hpi_c]
        have ha2 : ((2 * k : ℕ) : ℂ) * Real.pi * (2 * Real.pi - u : ℝ) /
            ((2 * Real.pi : ℝ) : ℂ) =
            ((((2 * k : ℕ) : ℝ) * Real.pi - (k : ℝ) * u : ℝ) : ℂ) := by
          push_cast; field_simp [hpi_c]
        rw [ha1, ha2, ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_add]
        have hsin : Real.sin ((k : ℝ) * u) +
            Real.sin (((2 * k : ℕ) : ℝ) * Real.pi - (k : ℝ) * u) = 0 := by
          rw [sub_eq_neg_add, Real.sin_add_nat_mul_pi, Real.sin_neg]; simp
        rw [hsin, Complex.ofReal_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero]
    rw [hint0, norm_zero, sq, mul_zero, mul_zero]
  have hb_odd_val : ∀ k : ℕ, b (2 * k + 1) =
      (4 / Real.pi) * ‖potentialCoeff q 0 1 (Nat.succPNat k)‖ ^ 2 := fun k ↦ by
    dsimp only [b]
    have hint : (∫ t in (0 : ℝ)..(2 * Real.pi), symExtPi (q : ℝ → ℂ) t *
        Complex.sin (((2 * k + 1 : ℕ) : ℂ) * Real.pi * t / ((2 * Real.pi : ℝ) : ℂ))) =
        2 * potentialCoeff q 0 1 (Nat.succPNat k) := by
      rw [integral_symExtPi_mul_continuous hqIoc
        (F := fun t : ℝ ↦
          Complex.sin (((2 * k + 1 : ℕ) : ℂ) * Real.pi * t / ((2 * Real.pi : ℝ) : ℂ)))
        (by fun_prop), potentialCoeff_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hz : asympNode 0 1 (Nat.succPNat k) = (k : ℝ) + 1 / 2 := by
        rw [asympNode_zero_one, Nat.succPNat_coe]; push_cast; ring
      have ha1 : ((2 * k + 1 : ℕ) : ℂ) * Real.pi * u / ((2 * Real.pi : ℝ) : ℂ) =
          ((asympNode 0 1 (Nat.succPNat k) * u : ℝ) : ℂ) := by
        rw [hz]; push_cast; field_simp [hpi_c]
      have ha2 : ((2 * k + 1 : ℕ) : ℂ) * Real.pi * (2 * Real.pi - u : ℝ) /
          ((2 * Real.pi : ℝ) : ℂ) = ((((2 * k : ℕ) : ℝ) * Real.pi +
            (Real.pi - asympNode 0 1 (Nat.succPNat k) * u) : ℝ) : ℂ) := by
        rw [hz]; push_cast; field_simp [hpi_c]; ring
      rw [ha1, ha2, trigMode_zero, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        ← Complex.ofReal_add]
      have hsin : Real.sin (((2 * k : ℕ) : ℝ) * Real.pi +
          (Real.pi - asympNode 0 1 (Nat.succPNat k) * u)) =
          Real.sin (asympNode 0 1 (Nat.succPNat k) * u) := by
        rw [add_comm, Real.sin_add_nat_mul_pi, Real.sin_pi_sub]; simp
      rw [hsin]; push_cast; ring
    rw [hint, norm_mul, Complex.norm_ofNat, mul_pow]; ring
  have h_even_sum : HasSum (fun k : ℕ ↦ b (2 * k)) 0 := by simp_rw [hb_even]; exact hasSum_zero
  have h_odd_summable : Summable (fun k : ℕ ↦ b (2 * k + 1)) :=
    hb_sum.summable.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have h_comb := h_even_sum.even_add_odd h_odd_summable.hasSum
  rw [zero_add] at h_comb
  have h_odd_sum : HasSum (fun k : ℕ ↦ b (2 * k + 1)) (2 * ‖q‖ ^ 2) :=
    (h_comb.unique hb_sum) ▸ h_odd_summable.hasSum
  have h_half := h_odd_sum.mul_left (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (2 * ‖q‖ ^ 2) = ‖q‖ ^ 2 by ring] at h_half
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  refine h_half.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_def, Equiv.pnatEquivNat]
  rw [hb_odd_val k]
  change (2 / Real.pi) * ‖potentialCoeff q 0 1 (Nat.succPNat k)‖ ^ 2 = _
  ring

/-- Parseval's identity on `PotentialL2` for every boundary order pair $(\alpha, \beta) \ne (1, 1)$:
$\sum_{n=1}^\infty \frac{2}{\pi} |\xi_n|^2 = \|q\|_{L_2(0, \pi)}^2$. -/
theorem hasSum_potentialCoeff_sq_of_ne_one_one {α β : Fin 2} (h : ¬(α = 1 ∧ β = 1))
    (q : PotentialL2) :
    HasSum (fun n : ℕ+ ↦ (2 / Real.pi) * ‖potentialCoeff q α β n‖ ^ 2) (‖q‖ ^ 2) := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · exact hasSum_potentialCoeff_sq_zero_zero q
  · exact hasSum_potentialCoeff_sq_zero_one q
  · have h01 := hasSum_potentialCoeff_sq_zero_one (reflectPiPotential q)
    rw [LinearIsometryEquiv.norm_map] at h01
    refine h01.congr_fun fun n ↦ ?_
    rw [potentialCoeff_one_zero_eq_reflectPiPotential, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  · exact (h ⟨rfl, rfl⟩).elim

/-- Cosine Parseval identity on `PotentialL2` for $(\alpha, \beta) = (1, 1)$ over positive modes
$n + 1$: $\sum_{n=1}^\infty \frac{2}{\pi} |\xi_{n + 1}|^2 =
\|q\|_{L_2(0, \pi)}^2 - \frac{1}{\pi} |\xi_1|^2$. -/
theorem hasSum_potentialCoeff_sq_one_one_succ (q : PotentialL2) :
    HasSum (fun n : ℕ+ ↦ (2 / Real.pi) * ‖potentialCoeff q 1 1 (n + 1)‖ ^ 2)
      (‖q‖ ^ 2 - (1 / Real.pi) * ‖potentialCoeff q 1 1 1‖ ^ 2) := by
  have hnegPi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hqIoc := memLp_Ioc_potentialL2 q
  have hExt := memLp_signedExtZero 1 Real.pi_pos hqIoc
  have hParseval := hasSum_sq_fourierCoeffOn hnegPi hExt
  have hcoeff : ∀ m : ℤ, fourierCoeffOn hnegPi (signedExtZero 1 (q : ℝ → ℂ)) m =
      (1 / Real.pi : ℂ) * ∫ y in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) y * Complex.cos ((m : ℂ) * y) := by
    intro m
    simp only [fourierCoeffOn_eq_integral, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one]
    rw [integral_mul_signedExtZero 1 Real.pi_pos hqIoc
      (F := fun x : ℝ ↦ fourier (-m) (x : AddCircle (Real.pi - -Real.pi)))
      ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _))]
    have hpt : (fun y : ℝ ↦ (q : ℝ → ℂ) y * (fourier (-m) (y : AddCircle (Real.pi - -Real.pi)) +
        (1 : ℂ) * fourier (-m) ((-y : ℝ) : AddCircle (Real.pi - -Real.pi)))) =
        fun y : ℝ ↦ (2 : ℂ) * ((q : ℝ → ℂ) y * Complex.cos ((m : ℂ) * y)) := by
      ext y
      have hadd := (fourier_signed_pair_zero Real.pi_pos m y).2
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have harg : (m : ℂ) * Real.pi * y / Real.pi = (m : ℂ) * y := by field_simp [hpi_c]
      rw [harg] at hadd
      rw [one_mul, hadd]; ring
    rw [hpt, intervalIntegral.integral_const_mul]
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi_c]; ring
  let c : ℤ → ℝ := fun m ↦ ‖fourierCoeffOn hnegPi (signedExtZero 1 (q : ℝ → ℂ)) m‖ ^ 2
  have hc_val : ∀ m : ℤ, c m = Real.pi⁻¹ ^ 2 *
      ‖∫ y in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) y * Complex.cos ((m : ℂ) * y)‖ ^ 2 := by
    intro m; dsimp only [c]
    rw [hcoeff m, norm_mul, mul_pow, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hc0 : c 0 = Real.pi⁻¹ ^ 2 * ‖potentialCoeff q 1 1 1‖ ^ 2 := by
    rw [hc_val 0, potentialCoeff_def]; congr 3
    refine intervalIntegral.integral_congr fun y _ ↦ ?_; simp
  have hc_even : ∀ m : ℤ, c (-m) = c m := fun m ↦ by
    rw [hc_val, hc_val]; congr 3
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have harg : ((-m : ℤ) : ℂ) * y = -((m : ℂ) * y) := by push_cast; ring
    rw [harg, Complex.cos_neg]
  have hRHS : (Real.pi - -Real.pi)⁻¹ •
      (∫ x in (-Real.pi)..Real.pi, ‖signedExtZero 1 (q : ℝ → ℂ) x‖ ^ 2) =
      Real.pi⁻¹ * ‖q‖ ^ 2 := by
    rw [smul_eq_mul, integral_norm_sq_signedExtZero (by simp) Real.pi_pos hqIoc,
      ← norm_sq_potentialL2_eq_intervalIntegral q]
    field_simp [Real.pi_ne_zero]; ring
  rw [hRHS] at hParseval
  have hpnat := hasSum_pnat_two_mul_of_even (c := c) hParseval hc_even
  have hmul := hpnat.mul_left Real.pi
  have hrhs_eq : Real.pi * (Real.pi⁻¹ * ‖q‖ ^ 2 - c 0) =
      ‖q‖ ^ 2 - (1 / Real.pi) * ‖potentialCoeff q 1 1 1‖ ^ 2 := by
    rw [hc0]; field_simp [Real.pi_ne_zero]
  rw [hrhs_eq] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [hc_val (n : ℕ)]
  simp only [Int.cast_natCast]
  have hterm : (∫ y in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) y * Complex.cos (((n : ℕ) : ℂ) * y)) =
      potentialCoeff q 1 1 (n + 1) := by
    rw [potentialCoeff_def]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hz : asympNode 1 1 (n + 1) = ((n : ℕ) : ℝ) := by rw [asympNode_one_one]; simp
    rw [hz, trigMode_one]; push_cast; rfl
  rw [hterm]
  set A := ‖potentialCoeff q 1 1 (n + 1)‖ ^ 2
  field_simp [Real.pi_ne_zero]

/-- Full Neumann cosine Parseval identity on `PotentialL2` for $(\alpha, \beta) = (1, 1)$:
$\|q\|_{L_2(0, \pi)}^2 = \frac{1}{\pi} |\xi_1|^2 +
\sum_{n=1}^\infty \frac{2}{\pi} |\xi_{n + 1}|^2$. -/
theorem norm_sq_eq_potentialCoeff_one_one (q : PotentialL2) :
    ‖q‖ ^ 2 = (1 / Real.pi) * ‖potentialCoeff q 1 1 1‖ ^ 2 +
      ∑' n : ℕ+, (2 / Real.pi) * ‖potentialCoeff q 1 1 (n + 1)‖ ^ 2 := by
  linarith [(hasSum_potentialCoeff_sq_one_one_succ q).tsum_eq]

/-- Bessel square-summability of the Fourier coefficients $\{\xi_n\}_{n \in \mathbb{N}_+}$ for
every potential $q \in L_2(0, \pi; \mathbb{C})$ and all boundary orders
$\alpha, \beta \in \{0, 1\}$. -/
theorem memℓp_potentialCoeff (q : PotentialL2) (α β : Fin 2) :
    Memℓp (potentialCoeff q α β) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  simp_rw [show ∀ z : ℂ, ‖z‖ ^ (2 : ℝ≥0∞).toReal = ‖z‖ ^ 2 from fun _ ↦ by simp]
  by_cases h11 : α = 1 ∧ β = 1
  · rcases h11 with ⟨rfl, rfl⟩
    rw [summable_pnat_iff_add_one]
    exact ((hasSum_potentialCoeff_sq_one_one_succ q).summable.mul_left (Real.pi / 2)).congr
      fun n ↦ by field_simp [Real.pi_ne_zero]
  · exact ((hasSum_potentialCoeff_sq_of_ne_one_one h11 q).summable.mul_left (Real.pi / 2)).congr
      fun n ↦ by field_simp [Real.pi_ne_zero]

/-! ### 4. Potential norm inequalities, completeness, and $(\Omega, \overline{\Omega})$ splitting -/

/-- Exact isometric Parseval identity $\|q\|_{L_2(0, \pi)} = \sqrt{2/\pi}\,\|\{\xi_n\}\|_{\ell_2}$
when $(\alpha, \beta) \ne (1, 1)$. -/
theorem norm_potentialL2_eq_sqrt_two_div_pi_ell2SeqNorm {α β : Fin 2} (h : ¬(α = 1 ∧ β = 1))
    (q : PotentialL2) :
    ‖q‖ = Real.sqrt (2 / Real.pi) * ell2SeqNorm (potentialCoeff q α β) := by
  have hmem := memℓp_potentialCoeff q α β
  have htsum := (hasSum_potentialCoeff_sq_of_ne_one_one h q).tsum_eq
  rw [tsum_mul_left, ← ell2SeqNorm_sq_eq_tsum hmem] at htsum
  have hnonneg : 0 ≤ Real.sqrt (2 / Real.pi) * ell2SeqNorm (potentialCoeff q α β) :=
    mul_nonneg (Real.sqrt_nonneg _) (ell2SeqNorm_nonneg _)
  have hsq : (Real.sqrt (2 / Real.pi) * ell2SeqNorm (potentialCoeff q α β)) ^ 2 = ‖q‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), htsum]
  nlinarith [norm_nonneg q]

/-- Uniform Parseval upper bound $\|q\|_{L_2(0, \pi)} \le \sqrt{2/\pi}\,\|\{\xi_n\}\|_{\ell_2}$
across all boundary orders $\alpha, \beta \in \{0, 1\}$. -/
theorem norm_potentialL2_le_sqrt_two_div_pi_ell2SeqNorm (q : PotentialL2) (α β : Fin 2) :
    ‖q‖ ≤ Real.sqrt (2 / Real.pi) * ell2SeqNorm (potentialCoeff q α β) := by
  by_cases h11 : α = 1 ∧ β = 1
  · rcases h11 with ⟨rfl, rfl⟩
    have hmem := memℓp_potentialCoeff q 1 1
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum_sq : Summable (fun n : ℕ+ ↦ ‖potentialCoeff q 1 1 n‖ ^ 2) := by
      simpa using hmem.summable hp
    have hsplit := tsum_pnat_eq_one_add_tsum_add_one (hsum_sq.mul_left (2 / Real.pi))
    rw [tsum_mul_left, ← ell2SeqNorm_sq_eq_tsum hmem] at hsplit
    have hnorm := norm_sq_eq_potentialCoeff_one_one q
    have h1le2 : (1 / Real.pi) * ‖potentialCoeff q 1 1 1‖ ^ 2 ≤
        (2 / Real.pi) * ‖potentialCoeff q 1 1 1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by gcongr; norm_num) (sq_nonneg _)
    have hsq_le : ‖q‖ ^ 2 ≤
        (Real.sqrt (2 / Real.pi) * ell2SeqNorm (potentialCoeff q 1 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (ell2SeqNorm_nonneg _))
  · exact (norm_potentialL2_eq_sqrt_two_div_pi_ell2SeqNorm h11 q).le

/-- Completeness of $\{\varphi_\alpha(z_n t)\}_{n \in \mathbb{N}_+}$ in $L_2(0, \pi; \mathbb{C})$:
if all Fourier coefficients $\xi_n$ vanish, then $q = 0$. -/
theorem eq_zero_of_forall_potentialCoeff_eq_zero {q : PotentialL2} {α β : Fin 2}
    (h : ∀ n : ℕ+, potentialCoeff q α β n = 0) : q = 0 := by
  have hfun : potentialCoeff q α β = 0 := funext h
  have hle := norm_potentialL2_le_sqrt_two_div_pi_ell2SeqNorm q α β
  rw [hfun, ell2SeqNorm_zero, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg q))

/-- Uniqueness of Fourier coefficients on `PotentialL2`: two potentials with identical coefficients
$\{\xi_n\}_{n \in \mathbb{N}_+}$ are equal in $L_2(0, \pi; \mathbb{C})$. -/
theorem eq_of_forall_potentialCoeff_eq {q₁ q₂ : PotentialL2} {α β : Fin 2}
    (h : ∀ n : ℕ+, potentialCoeff q₁ α β n = potentialCoeff q₂ α β n) : q₁ = q₂ :=
  sub_eq_zero.mp <| eq_zero_of_forall_potentialCoeff_eq_zero (α := α) (β := β) fun n ↦ by
    rw [potentialCoeff_sub, sub_eq_zero.mpr (h n)]

/-- Difference bound $\|q_1 - q_2\|_{L_2(0, \pi)} \le
\sqrt{2/\pi}\,\|\{\xi_{1,n} - \xi_{2,n}\}_{n \in \mathbb{N}_+}\|_{\ell_2}$ on `PotentialL2`. -/
theorem norm_sub_le_sqrt_two_div_pi_ell2SeqNorm (q₁ q₂ : PotentialL2) (α β : Fin 2) :
    ‖q₁ - q₂‖ ≤
      Real.sqrt (2 / Real.pi) *
        ell2SeqNorm (fun n : ℕ+ ↦ potentialCoeff q₁ α β n - potentialCoeff q₂ α β n) := by
  have h := norm_potentialL2_le_sqrt_two_div_pi_ell2SeqNorm (q₁ - q₂) α β
  rwa [show potentialCoeff (q₁ - q₂) α β =
    fun n : ℕ+ ↦ potentialCoeff q₁ α β n - potentialCoeff q₂ α β n from
    funext (potentialCoeff_sub q₁ q₂ α β)] at h

/-- Split potential recovery inequality
$\|q_1 - q_2\|_{L_2(0, \pi)} \le
\sqrt{2/\pi}\big(\|\{\xi_{1,n} - \xi_{2,n}\}_{n \in \Omega}\| +
\|\{\xi_{1,n} - \xi_{2,n}\}_{n \in \overline{\Omega}}\|\big)$ across the uninformative index set
$\Omega$ and the active spectral index set $\overline{\Omega}$. -/
theorem norm_sub_le_potentialCoeff_split (q₁ q₂ : PotentialL2) (a : ℝ) (α β : Fin 2) :
    ‖q₁ - q₂‖ ≤
      Real.sqrt (2 / Real.pi) *
        (ell2SeqNorm (fun n : zeroTriggerSet a α β ↦
            potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) +
          ell2SeqNorm (fun n : activeSpecSet a α β ↦
            potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1)) := by
  have hdiff_mem : Memℓp (fun n : ℕ+ ↦ potentialCoeff q₁ α β n - potentialCoeff q₂ α β n) 2 :=
    (memℓp_potentialCoeff q₁ α β).sub (memℓp_potentialCoeff q₂ α β)
  have hsplit := ell2SeqNorm_le_add_compl hdiff_mem (zeroTriggerSet a α β)
  rw [← activeSpecSet_def a α β] at hsplit
  exact (norm_sub_le_sqrt_two_div_pi_ell2SeqNorm q₁ q₂ α β).trans
    (mul_le_mul_of_nonneg_left hsplit (Real.sqrt_nonneg _))

/-! ### 5. Complementary-mode Parseval bounds for characteristic-function kernels -/

private lemma modeComplDiff_integral_zero_zero (W : PotentialL2) :
    (fun n : ℕ+ ↦ ∫ t in (0 : ℝ)..Real.pi,
      (W : ℝ → ℂ) t * trigMode (modeComplDiff 0 0) ((asympNode 0 0 n * t : ℝ) : ℂ)) =
      fun n : ℕ+ ↦ potentialCoeff W 1 1 (n + 1) := by
  ext n; rw [potentialCoeff_def, modeComplDiff_zero_zero, asympNode_zero_zero, asympNode_one_one]
  simp

private lemma modeComplDiff_integral_of_ne_zero_zero (W : PotentialL2) {α β : Fin 2}
    (h : ¬(α = 0 ∧ β = 0)) :
    (fun n : ℕ+ ↦ ∫ t in (0 : ℝ)..Real.pi,
      (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ)) =
      if α = 1 ∧ β = 1 then potentialCoeff W 1 1 else potentialCoeff W 0 1 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · exact (h ⟨rfl, rfl⟩).elim
  · ext n; simp [potentialCoeff_def]
  · ext n; simp [potentialCoeff_def]
  · ext n; simp [potentialCoeff_def]

/-- Bessel square-summability of the complementary trigonometric integrals
$\int_0^\pi W(t)\,\varphi_{1 - |\beta - \alpha|}(z_n t)\,dt$ for any kernel
$W \in L_2(0, \pi; \mathbb{C})$ and all $\alpha, \beta \in \{0, 1\}$. -/
theorem memℓp_modeComplDiff_integral (W : PotentialL2) (α β : Fin 2) :
    Memℓp (fun n : ℕ+ ↦ ∫ t in (0 : ℝ)..Real.pi,
      (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ)) 2 := by
  by_cases h00 : α = 0 ∧ β = 0
  · rcases h00 with ⟨rfl, rfl⟩
    rw [modeComplDiff_integral_zero_zero]
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    exact summable_pnat_iff_add_one.mp ((memℓp_potentialCoeff W 1 1).summable hp)
  · rw [modeComplDiff_integral_of_ne_zero_zero W h00]
    split_ifs <;> exact memℓp_potentialCoeff W _ _

/-- Parseval upper bound $\|W\|_{L_2(0, \pi)} \le \sqrt{2/\pi}\,
\|\{\int_0^\pi W(t)\,\varphi_{1 - |\beta - \alpha|}(z_n t)\,dt\}\|_{\ell_2}$ for any kernel
$W \in L_2(0, \pi; \mathbb{C})$ satisfying the zero-mean condition $\int_0^\pi W(t)\,dt = 0$ when
$\alpha = \beta = 0$. -/
theorem norm_le_sqrt_two_div_pi_modeComplDiff_integral (W : PotentialL2) (α β : Fin 2)
    (hW0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) :
    ‖W‖ ≤ Real.sqrt (2 / Real.pi) *
      ell2SeqNorm (fun n : ℕ+ ↦ ∫ t in (0 : ℝ)..Real.pi,
        (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ)) := by
  by_cases h00 : α = 0 ∧ β = 0
  · rcases h00 with ⟨rfl, rfl⟩
    have hmean : potentialCoeff W 1 1 1 = 0 := by
      rw [potentialCoeff_def]; simpa using hW0 rfl rfl
    have hmem : Memℓp (fun n : ℕ+ ↦ potentialCoeff W 1 1 (n + 1)) 2 := by
      rw [← modeComplDiff_integral_zero_zero]; exact memℓp_modeComplDiff_integral W 0 0
    have hnorm := norm_sq_eq_potentialCoeff_one_one W
    simp only [hmean, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hnorm
    rw [tsum_mul_left, ← ell2SeqNorm_sq_eq_tsum hmem] at hnorm
    rw [modeComplDiff_integral_zero_zero]
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (ell2SeqNorm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
  · rw [modeComplDiff_integral_of_ne_zero_zero W h00]
    split_ifs <;> exact norm_potentialL2_le_sqrt_two_div_pi_ell2SeqNorm W _ _

/-- Uniqueness of the complementary-mode representation: if $W \in L_2(0, \pi; \mathbb{C})$ has
mean zero when $\alpha = \beta = 0$ and all integrals
$\int_0^\pi W(t)\,\varphi_{1 - |\beta - \alpha|}(z_n t)\,dt$ vanish, then $W = 0$. -/
theorem eq_zero_of_forall_modeComplDiff_integral_eq_zero {W : PotentialL2} {α β : Fin 2}
    (hW0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0)
    (h : ∀ n : ℕ+, ∫ t in (0 : ℝ)..Real.pi,
      (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ) = 0) :
    W = 0 := by
  have h0 : (fun n : ℕ+ ↦ ∫ t in (0 : ℝ)..Real.pi,
      (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ)) = 0 :=
    funext h
  have hle := norm_le_sqrt_two_div_pi_modeComplDiff_integral W α β hW0
  rw [h0, ell2SeqNorm_zero, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg W))


end Papers.arxiv_2304_02090
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.IntervalAverageEstimates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Interacting Markov Chains: Mollified Lipschitz Near-Optimal Control

This module formalizes Section 5 Subsection 5.3 (Step 2, `\eqref{eq:1153}`–`\eqref{eq:219aa}`,
`main.tex`, lines 1327–1476) of Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou,
*Large deviations for empirical measures of self-interacting Markov chains* (`arXiv:2304.01384`).
All results hold under standard Lean axioms.

## Main declarations and source correspondence

- `main.tex`, Subsection 5.3, Step 2 (`\eqref{eq:1153}`–
  `\eqref{eq:219aa}`, lines 1327–1476): `exists_lipschitz_nearOptimal_control`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Step 2: Mollified Lipschitz Control -/

section Mollification

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

private theorem mollified_ode_diff_le {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} (hComm : HasCommunicationStructure G A)
    {T κ₂ δ : ℝ} (hT_pos : 0 < T) (hκ₂_pos : 0 < κ₂) (hδ_pos : 0 < δ)
    {q : ProbabilityMeasure S} {η1Hat : ℝ → ProbabilityMeasure (S × S)}
    {M1Hat : ℝ → ProbabilityMeasure S} (hη1_m : Measurable η1Hat) (hM1_c : Continuous M1Hat)
    (hη1_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η1Hat s) p)
    (hM1_low : ∀ s : ℝ, ∀ x : S, δ ≤ probMass (M1Hat s) x)
    (hM1_zero : M1Hat 0 = q)
    (hM1_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : S, probMass (M1Hat t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1Hat s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M1Hat s) x) :
    let η2 : ℝ → ProbabilityMeasure (S × S) := probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m
    let M2 : ℝ → ProbabilityMeasure S :=
      timeRevODESolution q η2 (measurable_probOfIntervalAvg hκ₂_pos hη1_m)
    (∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M2 t) (M1Hat t) ≤ 3 * κ₂ * Real.exp T) ∧
      (3 * κ₂ * Real.exp T ≤ δ / 2 → ∀ s : ℝ, ∀ x : S, δ / 2 ≤ probMass (M2 s) x) := by
  intro η2 M2
  have hη2_m : Measurable η2 := measurable_probOfIntervalAvg hκ₂_pos hη1_m
  have hM2_c : Continuous M2 := continuous_timeRevODESolution q η2 hη2_m
  have hη2_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η2 s) p := fun s p hp ↦ by
    dsimp only [η2]; rw [probMass_probOfIntervalAvg]
    have hle : ∫ _u in Set.Icc s (s + κ₂), δ ≤ ∫ u in Set.Icc s (s + κ₂), probMass (η1Hat u) p :=
      setIntegral_mono_on ((continuousOn_const (c := δ)).integrableOn_Icc (μ := volume))
        (integrableOn_Icc_probMass hη1_m p s (s + κ₂)) measurableSet_Icc fun u _ ↦ hη1_low u p hp
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : s ≤ s + κ₂),
      add_sub_cancel_left] at hle
    calc δ = κ₂⁻¹ * (κ₂ * δ) := by field_simp [hκ₂_pos.ne']
      _ ≤ κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (η1Hat u) p :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hκ₂_pos.le)
  have hM2_zero : M2 0 = q := timeRevODESolution_zero q η2 hη2_m
  have hM2_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : S, probMass (M2 t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η2 s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M2 s) x := fun t ht x ↦
    timeRevODESolution_integral_eq q η2 hη2_m ht x
  have hM2_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M2 t) (M1Hat t) ≤ 3 * κ₂ * Real.exp T := by
    refine l1Dist_timeRevODE_le_of_forcing_bound hT_pos.le (by positivity)
      (fun x ↦ ((continuous_probMass x).comp hM2_c).continuousOn)
      (fun x ↦ ((continuous_probMass x).comp hM1_c).continuousOn)
      (fun t ht x ↦ hM2_eq t ht.1 x) hM1_eq fun t ht ↦ ?_
    have hfst_m_fn : Measurable (fun u ↦ fstProb (η1Hat u)) := measurable_fstProb.comp hη1_m
    have hfst_m : ∀ x : S, Measurable (fun u ↦ probMass (fstProb (η1Hat u)) x) := fun x ↦
      (measurable_iff_forall_probMass.mp hfst_m_fn) x
    calc ∑ x : S, |(∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η2 s)) x) -
            ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1Hat s)) x|
        = ∑ x : S, |(∫ s in Set.Icc (0 : ℝ) t,
            κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (fstProb (η1Hat u)) x) -
            ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1Hat s)) x| := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 2; refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
          dsimp only [η2]; rw [probMass_fstProb]
          simp_rw [probMass_probOfIntervalAvg, ← Finset.mul_sum]
          rw [← integral_finset_sum_prob Finset.univ
            (fun y _ ↦ integrableOn_Icc_probMass hη1_m (x, y) s (s + κ₂))]
          simp_rw [← probMass_fstProb]
      _ ≤ ∑ x : S, ((∫ u in Set.Icc 0 κ₂, probMass (fstProb (η1Hat u)) x) +
            ∫ u in Set.Icc t (t + κ₂), probMass (fstProb (η1Hat u)) x) :=
          Finset.sum_le_sum fun x _ ↦
            integral_intervalAvg_sub_le (hfst_m x)
              (fun u ↦ probMass_nonneg _ x) (fun u ↦ probMass_le_one _ x) hκ₂_pos ht.1
      _ = 2 * κ₂ := by
          rw [Finset.sum_add_distrib, ← integral_finset_sum_prob Finset.univ
              (fun x _ ↦ integrableOn_Icc_probMass hfst_m_fn x 0 κ₂),
            ← integral_finset_sum_prob Finset.univ
              (fun x _ ↦ integrableOn_Icc_probMass hfst_m_fn x t (t + κ₂))]
          simp_rw [sum_probMass]
          simp [Real.volume_real_Icc_of_le hκ₂_pos.le,
            Real.volume_real_Icc_of_le (by linarith : t ≤ t + κ₂)]; ring
      _ ≤ 3 * κ₂ := by linarith
  refine ⟨hM2_diff, fun hκ₂_δ s x ↦ ?_⟩
  by_cases hs0 : s ≤ 0
  · have h0 : M2 s = q := timeRevODESolution_of_nonpos q η2 hη2_m hs0
    rw [h0]; exact (by linarith : δ / 2 ≤ δ).trans (hM1_zero ▸ hM1_low 0 x)
  · push Not at hs0
    by_cases hsT : s ≤ T
    · have hdiff := (abs_probMass_sub_le_l1Dist (M2 s) (M1Hat s) x).trans (hM2_diff s ⟨hs0.le, hsT⟩)
      linarith [hM1_low s x, (abs_le.mp hdiff).1, hκ₂_δ]
    · push Not at hsT
      have hstep : probMass (M2 s) x = Real.exp (-s) * (probMass q x +
          ∫ u in Set.Icc (0 : ℝ) s, Real.exp u * probMass (fstProb (η2 u)) x) :=
        probMass_timeRevODESolution q η2 hη2_m hs0.le x
      have hlow_η : ∀ u : ℝ, δ ≤ probMass (fstProb (η2 u)) x := fun u ↦ by
        obtain ⟨y, hy⟩ : ∃ y : S, (x, y) ∈ posSupport A := by
          by_contra hall; push Not at hall
          have hs_zero : ∑ y : S, G q x y = 0 := Finset.sum_eq_zero fun y _ ↦
            hComm.2.2.1.2 x y (hComm.1.notMem_posSupport_iff.mp (hall y)) q
          linarith [(hG q).row_sum x, hs_zero]
        rw [probMass_fstProb]
        exact (hη2_low u (x, y) hy).trans
          (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η2 u) (x, z)) (Finset.mem_univ y))
      have hint_ge : δ * (Real.exp s - 1) ≤
          ∫ u in Set.Icc (0 : ℝ) s, Real.exp u * probMass (fstProb (η2 u)) x := by
        have hint_m : IntegrableOn (fun u ↦ Real.exp u * δ) (Set.Icc (0 : ℝ) s) :=
          (Real.continuous_exp.continuousOn.mul continuousOn_const).integrableOn_Icc (μ := volume)
        have hint_r : IntegrableOn (fun u ↦ Real.exp u * probMass (fstProb (η2 u)) x)
            (Set.Icc (0 : ℝ) s) :=
          integrableOn_Icc_of_measurable_bounded
            (Real.continuous_exp.measurable.mul
              ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη2_m)) x))
            (C := Real.exp s) fun u hu ↦ by
              change |Real.exp u * probMass (fstProb (η2 u)) x| ≤ Real.exp s
              rw [abs_mul, abs_of_pos (Real.exp_pos u), abs_of_nonneg (probMass_nonneg _ x)]
              exact (mul_le_of_le_one_right (Real.exp_pos u).le (probMass_le_one _ x)).trans
                (Real.exp_le_exp.mpr hu.2)
        have hmono := setIntegral_mono_on hint_m hint_r measurableSet_Icc fun u _ ↦
          mul_le_mul_of_nonneg_left (hlow_η u) (Real.exp_pos u).le
        rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hs0.le, integral_exp, Real.exp_zero] at hmono
        linarith
      have hq_ge : δ ≤ probMass q x := hM1_zero ▸ hM1_low 0 x
      rw [hstep]
      have hmul : Real.exp (-s) * (δ + δ * (Real.exp s - 1)) = δ := by
        rw [show δ + δ * (Real.exp s - 1) = δ * Real.exp s by ring, mul_left_comm,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc δ / 2 ≤ δ := by linarith
        _ = Real.exp (-s) * (δ + δ * (Real.exp s - 1)) := hmul.symm
        _ ≤ Real.exp (-s) * (probMass q x +
              ∫ u in Set.Icc (0 : ℝ) s, Real.exp u * probMass (fstProb (η2 u)) x) :=
            mul_le_mul_of_nonneg_left (add_le_add hq_ge hint_ge) (Real.exp_pos _).le

private theorem klDiv_mollified_diff_le {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} {L_G : ℝ}
    (hLipG : HasKernelLipschitz G L_G) (hLG_pos : 0 < L_G) {T κ₂ δ δ₀_A ε : ℝ}
    (hκ₂_pos : 0 < κ₂) (hδ_pos : 0 < δ) (hδ₀A_pos : 0 < δ₀_A)
    (hG_low : ∀ x y : S, (x, y) ∈ posSupport A → ∀ m : ProbabilityMeasure S,
      δ₀_A * minProbMass m ≤ G m x y)
    {η1Hat : ℝ → ProbabilityMeasure (S × S)} {M1Hat M2 : ℝ → ProbabilityMeasure S}
    (hη1_m : Measurable η1Hat) (hM1_c : Continuous M1Hat)
    (hη1_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η1Hat s) p)
    (hη1_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η1Hat s) p = 0)
    (hM1_low : ∀ s : ℝ, ∀ x : S, δ ≤ probMass (M1Hat s) x)
    (hM1_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M1Hat s) (M1Hat t) ≤ 2 * |s - t|)
    (hM2_low : ∀ s : ℝ, ∀ x : S, δ / 2 ≤ probMass (M2 s) x)
    (hM2_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M2 t) (M1Hat t) ≤ 3 * κ₂ * Real.exp T)
    (hκ₂_c₁ : 3 * κ₂ * Real.exp T ≤ ε / (2 * (2 / (δ ^ 2 * δ₀_A)))) :
    let c₁ : ℝ := 2 / (δ ^ 2 * δ₀_A)
    let η2 : ℝ → ProbabilityMeasure (S × S) := probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m
    let η1AvgRef : ℝ → ProbabilityMeasure (S × S) :=
      fun u ↦ semiDirectProb (fstProb (η1Hat u)) (G (M1Hat u)) (hG _)
    let ρ1 : ℝ → ProbabilityMeasure (S × S) :=
      probOfIntervalAvg κ₂ hκ₂_pos η1AvgRef (measurable_iff_forall_probMass.mpr fun p ↦ by
        have h_eq : (fun x ↦ probMass (η1AvgRef x) p) =
            fun x ↦ probMass (fstProb (η1Hat x)) p.1 * G (M1Hat x) p.1 p.2 := funext fun x ↦ by
          dsimp only [η1AvgRef]; rw [probMass_semiDirectProb]
        rw [h_eq]
        exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) p.1).mul
          (((hLipG.continuous_apply p.1 p.2).comp hM1_c).measurable))
    let ρ2 : ℝ → ProbabilityMeasure (S × S) :=
      fun s ↦ semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)
    (∀ s : ℝ, ∀ p ∈ posSupport A, c₁⁻¹ ≤ probMass (ρ2 s) p) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        |(klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal -
            (klDiv (η2 s : Measure (S × S)) (ρ1 s : Measure (S × S))).toReal| ≤
          L_G * (ε / 2 + 2 * c₁ * κ₂)) := by
  classical
  intro c₁ η2 η1AvgRef ρ1 ρ2
  have hc₁_pos : 0 < c₁ := by positivity
  have hη1AvgRef_m : Measurable η1AvgRef := measurable_iff_forall_probMass.mpr fun p ↦ by
    simp_rw [η1AvgRef, probMass_semiDirectProb]
    exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) p.1).mul
      (((hLipG.continuous_apply p.1 p.2).comp hM1_c).measurable)
  have hη2_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η2 s) p = 0 := fun s p hp ↦ by
    dsimp only [η2]; rw [probMass_probOfIntervalAvg]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ hη1_supp u p hp, mul_zero]
  have hη2_fst : ∀ s : ℝ, fstProb (η2 s) =
      probOfIntervalAvg κ₂ hκ₂_pos (fun u ↦ fstProb (η1Hat u)) (measurable_fstProb.comp hη1_m) s :=
    fun s ↦ ext_probMass fun x ↦ by
      dsimp only [η2]; rw [probMass_fstProb, probMass_probOfIntervalAvg]
      have h1 : ∀ y : S, probMass (probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s) (x, y) =
          κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (η1Hat u) (x, y) := fun y ↦
        probMass_probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s (x, y)
      simp_rw [h1, ← Finset.mul_sum,
        ← integral_finset_sum_prob Finset.univ
          (fun y _ ↦ integrableOn_Icc_probMass hη1_m (x, y) s (s + κ₂))]
      simp_rw [← probMass_fstProb]
  have hρ1_apply : ∀ s : ℝ, ∀ p : S × S, probMass (ρ1 s) p =
      κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (fstProb (η1Hat u)) p.1 * G (M1Hat u) p.1 p.2 :=
    fun s p ↦ by
      dsimp only [ρ1]; rw [probMass_probOfIntervalAvg]
      simp_rw [η1AvgRef, probMass_semiDirectProb]
  have hρ2_apply : ∀ s : ℝ, ∀ p : S × S, probMass (ρ2 s) p =
      κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (fstProb (η1Hat u)) p.1 * G (M2 s) p.1 p.2 :=
    fun s p ↦ by
      dsimp only [ρ2]; rw [probMass_semiDirectProb, hη2_fst, probMass_probOfIntervalAvg,
        mul_assoc, ← integral_mul_const]
  have hG_le_one : ∀ (m : ProbabilityMeasure S) (x y : S), G m x y ≤ 1 := fun m x y ↦
    (Finset.single_le_sum (fun z _ ↦ (hG m).nonneg x z) (Finset.mem_univ y)).trans_eq
      ((hG m).row_sum x)
  have hρ1_low : ∀ s : ℝ, ∀ p ∈ posSupport A, c₁⁻¹ ≤ probMass (ρ1 s) p := fun s p hp ↦ by
    rw [hρ1_apply]
    have hlow_u : ∀ u : ℝ, δ ^ 2 * δ₀_A ≤
        probMass (fstProb (η1Hat u)) p.1 * G (M1Hat u) p.1 p.2 := fun u ↦ by
      have hfst : δ ≤ probMass (fstProb (η1Hat u)) p.1 := by
        rw [probMass_fstProb]
        exact (hη1_low u p hp).trans
          (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η1Hat u) (p.1, z))
            (Finset.mem_univ p.2))
      have hmin : δ ≤ minProbMass (M1Hat u) := le_minProbMass_iff.mpr (hM1_low u)
      have hGm : δ * δ₀_A ≤ G (M1Hat u) p.1 p.2 := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left hmin hδ₀A_pos.le).trans (hG_low p.1 p.2 hp (M1Hat u))
      rw [sq, mul_assoc]; exact mul_le_mul hfst hGm (by positivity) (probMass_nonneg _ _)
    have hint_m : IntegrableOn (fun u ↦ probMass (fstProb (η1Hat u)) p.1 * G (M1Hat u) p.1 p.2)
        (Set.Icc s (s + κ₂)) :=
      (integrableOn_Icc_probMass hη1AvgRef_m p s (s + κ₂)).congr_fun (fun u _ ↦ by
        simp [η1AvgRef, probMass_semiDirectProb]) measurableSet_Icc
    have hint_ge : ∫ _u in Set.Icc s (s + κ₂), (δ ^ 2 * δ₀_A) ≤
        ∫ u in Set.Icc s (s + κ₂), probMass (fstProb (η1Hat u)) p.1 * G (M1Hat u) p.1 p.2 :=
      setIntegral_mono_on ((continuousOn_const (c := δ ^ 2 * δ₀_A)).integrableOn_Icc (μ := volume))
        hint_m measurableSet_Icc fun u _ ↦ hlow_u u
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : s ≤ s + κ₂),
      add_sub_cancel_left] at hint_ge
    have hinv : c₁⁻¹ ≤ δ ^ 2 * δ₀_A := by
      dsimp only [c₁]; rw [inv_div]; linarith [mul_pos (sq_pos_of_pos hδ_pos) hδ₀A_pos]
    calc c₁⁻¹ ≤ δ ^ 2 * δ₀_A := hinv
      _ = κ₂⁻¹ * (κ₂ * (δ ^ 2 * δ₀_A)) := by field_simp [hκ₂_pos.ne']
      _ ≤ κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂),
          probMass (fstProb (η1Hat u)) p.1 * G (M1Hat u) p.1 p.2 :=
          mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hκ₂_pos.le)
  have hρ2_low : ∀ s : ℝ, ∀ p ∈ posSupport A, c₁⁻¹ ≤ probMass (ρ2 s) p := fun s p hp ↦ by
    rw [hρ2_apply]
    have hlow_u : ∀ u : ℝ, (δ ^ 2 * δ₀_A) / 2 ≤
        probMass (fstProb (η1Hat u)) p.1 * G (M2 s) p.1 p.2 := fun u ↦ by
      have hfst : δ ≤ probMass (fstProb (η1Hat u)) p.1 := by
        rw [probMass_fstProb]
        exact (hη1_low u p hp).trans
          (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η1Hat u) (p.1, z))
            (Finset.mem_univ p.2))
      have hmin : δ / 2 ≤ minProbMass (M2 s) := le_minProbMass_iff.mpr (hM2_low s)
      have hGm : δ₀_A * (δ / 2) ≤ G (M2 s) p.1 p.2 :=
        (mul_le_mul_of_nonneg_left hmin hδ₀A_pos.le).trans (hG_low p.1 p.2 hp (M2 s))
      rw [show (δ ^ 2 * δ₀_A) / 2 = δ * (δ₀_A * (δ / 2)) by ring]
      exact mul_le_mul hfst hGm (by positivity) (probMass_nonneg _ _)
    have hint_ge : ∫ _u in Set.Icc s (s + κ₂), ((δ ^ 2 * δ₀_A) / 2) ≤
        ∫ u in Set.Icc s (s + κ₂), probMass (fstProb (η1Hat u)) p.1 * G (M2 s) p.1 p.2 :=
      setIntegral_mono_on
        ((continuousOn_const (c := (δ ^ 2 * δ₀_A) / 2)).integrableOn_Icc (μ := volume))
        (integrableOn_Icc_of_measurable_bounded
          (((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) p.1).mul
            measurable_const)
          (C := 1) fun u _ ↦ by
            change |probMass (fstProb (η1Hat u)) p.1 * G (M2 s) p.1 p.2| ≤ 1
            rw [abs_of_nonneg (mul_nonneg (probMass_nonneg _ _) ((hG _).nonneg _ _))]
            exact (mul_le_mul (probMass_le_one _ _) (hG_le_one _ _ _)
              ((hG _).nonneg _ _) zero_le_one).trans_eq (one_mul 1))
        measurableSet_Icc fun u _ ↦ hlow_u u
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : s ≤ s + κ₂),
      add_sub_cancel_left] at hint_ge
    have hinv : c₁⁻¹ = (δ ^ 2 * δ₀_A) / 2 := by dsimp only [c₁]; rw [inv_div]
    calc c₁⁻¹ = κ₂⁻¹ * (κ₂ * ((δ ^ 2 * δ₀_A) / 2)) := by rw [hinv]; field_simp [hκ₂_pos.ne']
      _ ≤ κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (fstProb (η1Hat u)) p.1 * G (M2 s) p.1 p.2 :=
          mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hκ₂_pos.le)
  refine ⟨hρ2_low, fun s hs ↦ ?_⟩
  have hac_sub := abs_toReal_klDiv_sub_le_of_lower (E := posSupport A) (r := c₁⁻¹)
    (by positivity) (hη2_supp s) (hρ2_low s) (hρ1_low s)
  have hsum_bd : ∑ p : S × S,
      (if p ∈ posSupport A then |probMass (ρ2 s) p - probMass (ρ1 s) p| else 0) ≤
      L_G * (ε / (2 * c₁) + 2 * κ₂) := by
    have hl1_cont : Continuous (fun m : ProbabilityMeasure S ↦ l1Dist (M2 s) m) :=
      continuous_of_l1Dist_lipschitz (L := 1) fun m₁ m₂ ↦ by
        have h1 := l1Dist_triangle (M2 s) m₂ m₁
        have h2 := l1Dist_triangle (M2 s) m₁ m₂
        rw [l1Dist_comm m₂ m₁] at h1
        rw [one_mul, abs_le]; constructor <;> linarith
    have hl1_m1_i : IntegrableOn (fun u ↦ L_G * l1Dist (M2 s) (M1Hat u))
        (Set.Icc s (s + κ₂)) :=
      integrableOn_Icc_of_measurable_bounded
        (measurable_const.mul (hl1_cont.comp hM1_c).measurable) (C := L_G * 2) fun u _ ↦ by
          change |L_G * l1Dist (M2 s) (M1Hat u)| ≤ L_G * 2
          rw [abs_mul, abs_of_nonneg hLG_pos.le, abs_of_nonneg (l1Dist_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (l1Dist_le_two _ _) hLG_pos.le
    calc ∑ p : S × S, (if p ∈ posSupport A then |probMass (ρ2 s) p - probMass (ρ1 s) p| else 0)
        ≤ ∑ p : S × S, |probMass (ρ2 s) p - probMass (ρ1 s) p| :=
            Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
      _ = ∑ x : S, ∑ y : S, |probMass (ρ2 s) (x, y) - probMass (ρ1 s) (x, y)| :=
          Fintype.sum_prod_type _
      _ ≤ ∑ x : S, ∑ y : S, κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂),
            probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y| := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          rw [hρ2_apply, hρ1_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hκ₂_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hκ₂_pos.le)
          have hi2 : IntegrableOn (fun u ↦ probMass (fstProb (η1Hat u)) x * G (M2 s) x y)
              (Set.Icc s (s + κ₂)) :=
            integrableOn_Icc_of_measurable_bounded
              (((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) x).mul
                measurable_const) (C := 1) fun u _ ↦ by
                change |probMass (fstProb (η1Hat u)) x * G (M2 s) x y| ≤ 1
                rw [abs_of_nonneg (mul_nonneg (probMass_nonneg _ _) ((hG _).nonneg _ _))]
                exact (mul_le_mul (probMass_le_one _ _) (hG_le_one _ _ _)
                  ((hG _).nonneg _ _) zero_le_one).trans_eq (one_mul 1)
          have hi1 : IntegrableOn (fun u ↦ probMass (fstProb (η1Hat u)) x * G (M1Hat u) x y)
              (Set.Icc s (s + κ₂)) :=
            integrableOn_Icc_of_measurable_bounded
              (((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) x).mul
                (((hLipG.continuous_apply x y).comp hM1_c).measurable))
              (C := 1) fun u _ ↦ by
                change |probMass (fstProb (η1Hat u)) x * G (M1Hat u) x y| ≤ 1
                rw [abs_of_nonneg (mul_nonneg (probMass_nonneg _ _) ((hG _).nonneg _ _))]
                exact (mul_le_mul (probMass_le_one _ _) (hG_le_one _ _ _)
                  ((hG _).nonneg _ _) zero_le_one).trans_eq (one_mul 1)
          rw [← integral_sub hi2 hi1]
          calc |∫ u in Set.Icc s (s + κ₂), (probMass (fstProb (η1Hat u)) x * G (M2 s) x y -
                  probMass (fstProb (η1Hat u)) x * G (M1Hat u) x y)|
              ≤ ∫ u in Set.Icc s (s + κ₂), |probMass (fstProb (η1Hat u)) x * G (M2 s) x y -
                  probMass (fstProb (η1Hat u)) x * G (M1Hat u) x y| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (f := fun u ↦ probMass (fstProb (η1Hat u)) x * G (M2 s) x y -
                    probMass (fstProb (η1Hat u)) x * G (M1Hat u) x y)
                  (μ := volume.restrict (Set.Icc s (s + κ₂)))
            _ = ∫ u in Set.Icc s (s + κ₂),
                  probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y| :=
                setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (probMass_nonneg _ x)]
      _ ≤ κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), L_G * l1Dist (M2 s) (M1Hat u) := by
          have hij : ∀ x y : S, IntegrableOn (fun u ↦
              probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y|)
              (Set.Icc s (s + κ₂)) := fun x y ↦
            integrableOn_Icc_of_measurable_bounded
              (((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) x).mul
                (continuous_abs.comp (continuous_const.sub
                  ((hLipG.continuous_apply x y).comp hM1_c))).measurable)
              (C := 2) fun u _ ↦ by
                change |probMass (fstProb (η1Hat u)) x * (|G (M2 s) x y - G (M1Hat u) x y|)| ≤ 2
                rw [abs_mul, abs_of_nonneg (probMass_nonneg _ x), abs_abs]
                have habs : |G (M2 s) x y - G (M1Hat u) x y| ≤ 2 := by
                  have h1 := hG_le_one (M2 s) x y
                  have h2 := hG_le_one (M1Hat u) x y
                  have h3 := (hG (M2 s)).nonneg x y
                  have h4 := (hG (M1Hat u)).nonneg x y
                  rw [abs_le]; constructor <;> linarith
                exact (mul_le_mul (probMass_le_one _ x) habs (abs_nonneg _) zero_le_one).trans_eq
                  (one_mul 2)
          have hsum_y : ∀ x : S, (∑ y : S, κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂),
              probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y|) =
              κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), ∑ y : S,
                probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y| := fun x ↦ by
            rw [← Finset.mul_sum, ← integral_finset_sum_prob Finset.univ (fun y _ ↦ hij x y)]
          simp_rw [hsum_y]
          have hix : ∀ x : S, IntegrableOn (fun u ↦ ∑ y : S,
              probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y|)
              (Set.Icc s (s + κ₂)) := fun x ↦
            integrable_finsetSum Finset.univ fun y _ ↦ hij x y
          rw [← Finset.mul_sum, ← integral_finset_sum_prob Finset.univ (fun x _ ↦ hix x)]
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_finsetSum Finset.univ
            fun x _ ↦ hix x) hl1_m1_i measurableSet_Icc fun u _ ↦ ?_) (inv_nonneg.mpr hκ₂_pos.le)
          calc ∑ x : S, ∑ y : S, probMass (fstProb (η1Hat u)) x * |G (M2 s) x y - G (M1Hat u) x y|
              ≤ ∑ x : S, ∑ y : S, |G (M2 s) x y - G (M1Hat u) x y| := Finset.sum_le_sum fun x _ ↦
                  Finset.sum_le_sum fun y _ ↦
                    mul_le_of_le_one_left (abs_nonneg _) (probMass_le_one _ x)
            _ ≤ L_G * l1Dist (M2 s) (M1Hat u) := hLipG.2 (M2 s) (M1Hat u)
      _ ≤ L_G * (ε / (2 * c₁) + 2 * κ₂) := by
          have hmono : ∫ u in Set.Icc s (s + κ₂), L_G * l1Dist (M2 s) (M1Hat u) ≤
              ∫ _u in Set.Icc s (s + κ₂), L_G * (ε / (2 * c₁) + 2 * κ₂) := by
            refine setIntegral_mono_on hl1_m1_i
              (continuousOn_const.integrableOn_Icc (μ := volume)) measurableSet_Icc fun u hu ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ hLG_pos.le
            have htri := l1Dist_triangle (M2 s) (M1Hat s) (M1Hat u)
            have h1 : l1Dist (M2 s) (M1Hat s) ≤ ε / (2 * c₁) := (hM2_diff s hs).trans hκ₂_c₁
            have h2 : l1Dist (M1Hat s) (M1Hat u) ≤ 2 * κ₂ := by
              calc l1Dist (M1Hat s) (M1Hat u) ≤ 2 * |s - u| := hM1_lip s hs.1 u (hs.1.trans hu.1)
                _ = 2 * (u - s) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
                _ ≤ 2 * κ₂ := by linarith [hu.2]
            linarith
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith : s ≤ s + κ₂), add_sub_cancel_left] at hmono
          exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hκ₂_pos.le)).trans_eq
            (inv_mul_cancel_left₀ hκ₂_pos.ne' _)
  rw [inv_inv] at hac_sub
  calc |(klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal -
          (klDiv (η2 s : Measure (S × S)) (ρ1 s : Measure (S × S))).toReal|
      ≤ c₁ * (L_G * (ε / (2 * c₁) + 2 * κ₂)) :=
        hac_sub.trans (mul_le_mul_of_nonneg_left hsum_bd hc₁_pos.le)
    _ = L_G * (ε / 2 + 2 * c₁ * κ₂) := by field_simp [hc₁_pos.ne']

omit [Nonempty S] in
private theorem klDiv_mollified_cost_le {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} {L_G : ℝ}
    (hLipG : HasKernelLipschitz G L_G) (hLG_pos : 0 < L_G) (hLG_le : L_G ≤ (Fintype.card S : ℝ))
    {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂)
    {T κ₂ δ δ₀_A δ₀_M1 ε : ℝ} (hT_pos : 0 < T) (hκ₂_pos : 0 < κ₂) (hε : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hδ₀A_pos : 0 < δ₀_A) (hδA_le : δ * δ₀_A ≤ 1 / 2)
    (hκ₂_F : 3 * κ₂ * Real.exp T ≤ (ε / 2) * min 1 L_F⁻¹)
    (hκ₂_Aexp : κ₂ * (2 * (2 / (δ ^ 2 * δ₀_A)) * L_G +
      (Real.exp (1 - T) + 1) * |Real.log δ₀_M1|) < ε / 2)
    {η1Hat : ℝ → ProbabilityMeasure (S × S)} {M1Hat M2 : ℝ → ProbabilityMeasure S}
    (hη1_m : Measurable η1Hat) (hM1_c : Continuous M1Hat) (hM2_c : Continuous M2)
    (hη2_supp : ∀ s : ℝ, ∀ p ∉ posSupport A,
      probMass (probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s) p = 0)
    (hM2_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M2 t) (M1Hat t) ≤ 3 * κ₂ * Real.exp T)
    (hρ2_low : ∀ s : ℝ, ∀ p ∈ posSupport A,
      (2 / (δ ^ 2 * δ₀_A))⁻¹ ≤ probMass (semiDirectProb
        (fstProb (probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s)) (G (M2 s)) (hG _)) p)
    (hkl1_bd : ∀ s : ℝ, klDiv (η1Hat s : Measure (S × S))
      (semiDirectProb (fstProb (η1Hat s)) (G (M1Hat s)) (hG _) : Measure (S × S)) ≤
        ENNReal.ofReal |Real.log δ₀_M1|)
    (hr_kl_diff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s : Measure (S × S))
          (semiDirectProb (fstProb (probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s))
            (G (M2 s)) (hG _) : Measure (S × S))).toReal -
          (klDiv (probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m s : Measure (S × S))
            (probOfIntervalAvg κ₂ hκ₂_pos (fun u ↦
              semiDirectProb (fstProb (η1Hat u)) (G (M1Hat u)) (hG _))
              (measurable_iff_forall_probMass.mpr fun p ↦ by
                have h_eq : (fun x ↦ probMass (semiDirectProb (fstProb (η1Hat x))
                    (G (M1Hat x)) (hG _)) p) =
                    fun x ↦ probMass (fstProb (η1Hat x)) p.1 * G (M1Hat x) p.1 p.2 :=
                  funext fun x ↦ probMass_semiDirectProb _ _ _ _
                rw [h_eq]
                exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) p.1).mul
                  (((hLipG.continuous_apply p.1 p.2).comp hM1_c).measurable)) s :
              Measure (S × S))).toReal| ≤
        L_G * (ε / 2 + 2 * (2 / (δ ^ 2 * δ₀_A)) * κ₂))
    (hcost1_le : F (M1Hat T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η1Hat s : Measure (S × S))
        (semiDirectProb (fstProb (η1Hat s)) (G (M1Hat s)) (hG _) : Measure (S × S))).toReal ≤
      (laplaceDual (simcRate G hG A) F).toReal + 3 * ε) :
    let η2 : ℝ → ProbabilityMeasure (S × S) := probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m
    F (M2 T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η2 s : Measure (S × S))
        (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _) : Measure (S × S))).toReal ≤
      (laplaceDual (simcRate G hG A) F).toReal + (4 + (Fintype.card S : ℝ)) * ε := by
  intro η2
  let c₁ : ℝ := 2 / (δ ^ 2 * δ₀_A)
  have hc₁_pos : 0 < c₁ := by positivity
  let A_exp : ℝ := 2 * c₁ * L_G + (Real.exp (1 - T) + 1) * |Real.log δ₀_M1|
  let η1AvgRef : ℝ → ProbabilityMeasure (S × S) := fun u ↦
    semiDirectProb (fstProb (η1Hat u)) (G (M1Hat u)) (hG _)
  have hη1AvgRef_m : Measurable η1AvgRef := measurable_iff_forall_probMass.mpr fun p ↦ by
    have h_eq : (fun x ↦ probMass (η1AvgRef x) p) =
        fun x ↦ probMass (fstProb (η1Hat x)) p.1 * G (M1Hat x) p.1 p.2 := funext fun x ↦ by
      dsimp only [η1AvgRef]; rw [probMass_semiDirectProb]
    rw [h_eq]
    exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη1_m)) p.1).mul
      (((hLipG.continuous_apply p.1 p.2).comp hM1_c).measurable)
  let ρ1 : ℝ → ProbabilityMeasure (S × S) := probOfIntervalAvg κ₂ hκ₂_pos η1AvgRef hη1AvgRef_m
  let ρ2 : ℝ → ProbabilityMeasure (S × S) := fun s ↦
    semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)
  have hη2_m : Measurable η2 := measurable_probOfIntervalAvg hκ₂_pos hη1_m
  let R1 : ℝ → ℝ :=
    fun u ↦ (klDiv (η1Hat u : Measure (S × S)) (η1AvgRef u : Measure (S × S))).toReal
  have hR1_m : Measurable R1 := ENNReal.measurable_toReal.comp
    (measurable_klDiv_probMeasure.comp (hη1_m.prodMk hη1AvgRef_m))
  have hR1_0 : ∀ u, 0 ≤ R1 u := fun _ ↦ ENNReal.toReal_nonneg
  have hR1_bd : ∀ u, R1 u ≤ |Real.log δ₀_M1| := fun u ↦ by
    simpa [R1, η1AvgRef, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl1_bd u)
  have hρ1_bd : ∀ s : ℝ, (klDiv (η2 s : Measure (S × S)) (ρ1 s : Measure (S × S))).toReal ≤
      κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u := fun s ↦ by
    have hj := klDiv_probOfIntervalAvg_le hκ₂_pos hη1_m hη1AvgRef_m s
    change klDiv (η2 s : Measure (S × S)) (ρ1 s : Measure (S × S)) ≤ _ at hj
    have hlin_eq : ENNReal.ofReal (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) =
        ENNReal.ofReal κ₂⁻¹ * ∫⁻ u in Set.Icc s (s + κ₂),
          klDiv (η1Hat u : Measure (S × S)) (η1AvgRef u : Measure (S × S)) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hκ₂_pos.le)]
      congr 1
      have hR1_i : IntegrableOn R1 (Set.Icc s (s + κ₂)) :=
        integrableOn_Icc_of_measurable_bounded hR1_m (C := |Real.log δ₀_M1|) fun u _ ↦ by
          rw [abs_of_nonneg (hR1_0 u)]; exact hR1_bd u
      rw [ofReal_integral_eq_lintegral_ofReal hR1_i (Eventually.of_forall hR1_0)]
      refine setLIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl1_bd u))
    have hle_fin := hj.trans_eq hlin_eq.symm
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_fin
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hκ₂_pos.le)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hR1_0 _))] at htr
  have hF_diff : |F (M2 T) - F (M1Hat T)| ≤ ε / 2 := by
    have h1 := (hFLip (M2 T) (M1Hat T)).trans (mul_le_mul_of_nonneg_left
      (hM2_diff T ⟨hT_pos.le, le_rfl⟩) hLF.le)
    have h2 : 3 * κ₂ * Real.exp T ≤ (ε / 2) * L_F⁻¹ :=
      hκ₂_F.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    calc |F (M2 T) - F (M1Hat T)| ≤ L_F * (3 * κ₂ * Real.exp T) := h1
      _ ≤ L_F * ((ε / 2) * L_F⁻¹) := mul_le_mul_of_nonneg_left h2 hLF.le
      _ = ε / 2 := by field_simp [hLF.ne']
  have hρ2_m : Measurable ρ2 := measurable_iff_forall_probMass.mpr fun p ↦ by
    have h_eq : (fun x ↦ probMass (ρ2 x) p) =
        fun x ↦ probMass (fstProb (η2 x)) p.1 * G (M2 x) p.1 p.2 := funext fun x ↦ by
      dsimp only [ρ2]; rw [probMass_semiDirectProb]
    rw [h_eq]
    exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη2_m)) p.1).mul
      (((hLipG.continuous_apply p.1 p.2).comp hM2_c).measurable)
  have hR2_i : IntegrableOn (fun s ↦ Real.exp s *
      (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal) (Set.Icc 0 T) :=
    integrableOn_Icc_of_measurable_bounded
      (Real.continuous_exp.measurable.mul
        (ENNReal.measurable_toReal.comp (measurable_klDiv_probMeasure.comp (hη2_m.prodMk hρ2_m))))
      (C := Real.exp T * |Real.log c₁⁻¹|) fun s hs ↦ by
        have hc1_ge : 1 ≤ c₁ := by
          dsimp only [c₁]; rw [one_le_div (by positivity)]
          nlinarith [mul_pos hδ_pos hδ₀A_pos, mul_le_mul hδ_le hδA_le (by positivity) (by norm_num)]
        have hkl_s : klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S)) ≤
            ENNReal.ofReal |Real.log c₁⁻¹| :=
          klDiv_le_ofReal_abs_log_of_lower (inv_pos.mpr hc₁_pos) (inv_le_one_of_one_le₀ hc1_ge)
            (hη2_supp s) (hρ2_low s)
        change |Real.exp s * (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal| ≤ _
        rw [abs_mul, abs_of_pos (Real.exp_pos s), abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul (Real.exp_le_exp.mpr hs.2) (by
          simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_s)
          ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hR1_avg_i : IntegrableOn (fun s ↦ Real.exp s *
      (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u)) (Set.Icc 0 T) := by
    have hR1_cont : Continuous (fun s ↦ κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) :=
      continuous_const.mul (Metric.continuous_iff.mpr fun s ε₀ hε₀ ↦
        ⟨ε₀ / (2 * |Real.log δ₀_M1| + 1), div_pos hε₀ (by positivity), fun t hst ↦ by
          rw [Real.dist_eq] at hst ⊢
          have hsub : |(∫ u in Set.Icc t (t + κ₂), R1 u) - ∫ u in Set.Icc s (s + κ₂), R1 u| ≤
              2 * |Real.log δ₀_M1| * |t - s| := by
            have hle : ∀ a b : ℝ, a ≤ b →
                |(∫ u in Set.Icc a (a + κ₂), R1 u) - ∫ u in Set.Icc b (b + κ₂), R1 u| ≤
                  2 * |Real.log δ₀_M1| * (b - a) := fun a b hab ↦ by
              have hRi : ∀ c d, IntegrableOn R1 (Set.Icc c d) := fun c d ↦
                integrableOn_Icc_of_measurable_bounded hR1_m (C := |Real.log δ₀_M1|) fun u _ ↦ by
                  rw [abs_of_nonneg (hR1_0 u)]; exact hR1_bd u
              rw [setIntegral_Icc_shift_sub hab hκ₂_pos.le (hRi a (b + κ₂))]
              have hbd1 : |∫ u in Set.Icc a b, R1 u| ≤ |Real.log δ₀_M1| * (b - a) := by
                have h := norm_setIntegral_le_of_norm_le_const (s := Set.Icc a b) (μ := volume)
                  (C := |Real.log δ₀_M1|) measure_Icc_lt_top fun u _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hR1_0 u)]; exact hR1_bd u
                rwa [Real.norm_eq_abs, Real.volume_real_Icc_of_le hab] at h
              have hbd2 : |∫ u in Set.Icc (a + κ₂) (b + κ₂), R1 u| ≤
                  |Real.log δ₀_M1| * (b - a) := by
                have h := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (a + κ₂) (b + κ₂))
                  (μ := volume) (C := |Real.log δ₀_M1|) measure_Icc_lt_top fun u _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hR1_0 u)]; exact hR1_bd u
                rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le (by linarith : a + κ₂ ≤ b + κ₂),
                  show b + κ₂ - (a + κ₂) = b - a by ring] at h
                exact h
              exact (abs_sub _ _).trans (by linarith)
            rcases le_total t s with hts | hst'
            · rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle t s hts
            · rw [abs_sub_comm (∫ u in Set.Icc t _, R1 u),
                abs_of_nonneg (sub_nonneg.mpr hst')]; exact hle s t hst'
          have h1 : |t - s| ≤ ε₀ / (2 * |Real.log δ₀_M1| + 1) := hst.le
          have h2 : 2 * |Real.log δ₀_M1| * |t - s| ≤
              2 * |Real.log δ₀_M1| * (ε₀ / (2 * |Real.log δ₀_M1| + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : (2 * |Real.log δ₀_M1|) * (ε₀ / (2 * |Real.log δ₀_M1| + 1)) < ε₀ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * |Real.log δ₀_M1| + 1)]
            nlinarith [hε₀]
          linarith⟩)
    exact (Real.continuous_exp.continuousOn.mul hR1_cont.continuousOn).integrableOn_Icc
      (μ := volume)
  have hsplit_int : ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal ≤
      (∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
        (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u)) +
        Real.exp T * (L_G * (ε / 2 + 2 * c₁ * κ₂)) := by
    have hsub1 : ∀ s ∈ Set.Icc (0 : ℝ) T, Real.exp s *
        (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal ≤
        Real.exp s * (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) +
          Real.exp s * (L_G * (ε / 2 + 2 * c₁ * κ₂)) := fun s hs ↦ by
      have htri := (abs_le.mp (hr_kl_diff s hs)).2
      have h1 : (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal ≤
          (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) + L_G * (ε / 2 + 2 * c₁ * κ₂) := by
        have := hρ1_bd s; linarith
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le).trans_eq (mul_add _ _ _)
    have hterm2 : ∫ s in Set.Icc (0 : ℝ) T, Real.exp s * (L_G * (ε / 2 + 2 * c₁ * κ₂)) ≤
        Real.exp T * (L_G * (ε / 2 + 2 * c₁ * κ₂)) := by
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT_pos.le, integral_exp, Real.exp_zero]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos T])
        (mul_nonneg hLG_pos.le (by positivity))
    have hi_add : IntegrableOn (fun s ↦ Real.exp s * (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) +
        Real.exp s * (L_G * (ε / 2 + 2 * c₁ * κ₂))) (Set.Icc 0 T) :=
      hR1_avg_i.add ((Real.continuous_exp.continuousOn.mul continuousOn_const).integrableOn_Icc
        (μ := volume))
    calc ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
          (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal
        ≤ ∫ s in Set.Icc (0 : ℝ) T, (Real.exp s * (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) +
            Real.exp s * (L_G * (ε / 2 + 2 * c₁ * κ₂))) :=
          setIntegral_mono_on hR2_i hi_add measurableSet_Icc hsub1
      _ = (∫ s in Set.Icc (0 : ℝ) T, Real.exp s * (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u)) +
            ∫ s in Set.Icc (0 : ℝ) T, Real.exp s * (L_G * (ε / 2 + 2 * c₁ * κ₂)) :=
          integral_add hR1_avg_i ((Real.continuous_exp.continuousOn.mul
            continuousOn_const).integrableOn_Icc (μ := volume))
      _ ≤ _ := by linarith
  have hfub := exp_integral_intervalAvg_le hR1_m hR1_0 (abs_nonneg _) hR1_bd hκ₂_pos hT_pos.le
  have hexp_mul_eq : Real.exp (-T) * Real.exp T = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul_fub : Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T,
      Real.exp s * (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u) ≤
      Real.exp (-T) * (∫ u in Set.Icc (0 : ℝ) T, Real.exp u * R1 u) +
        κ₂ * |Real.log δ₀_M1| := by
    have hm := mul_le_mul_of_nonneg_left hfub (Real.exp_pos (-T)).le
    have hr : Real.exp (-T) * (κ₂ * Real.exp T * |Real.log δ₀_M1|) =
        κ₂ * |Real.log δ₀_M1| := by
      calc Real.exp (-T) * (κ₂ * Real.exp T * |Real.log δ₀_M1|)
          = κ₂ * (Real.exp (-T) * Real.exp T) * |Real.log δ₀_M1| := by ring
        _ = κ₂ * |Real.log δ₀_M1| := by rw [hexp_mul_eq, mul_one]
    rwa [mul_add, hr] at hm
  have hmul_rem : Real.exp (-T) * (Real.exp T * (L_G * (ε / 2 + 2 * c₁ * κ₂))) =
      L_G * (ε / 2) + κ₂ * (2 * c₁ * L_G) := by
    rw [← mul_assoc, hexp_mul_eq, one_mul]; ring
  have hsum_rem : L_G * (ε / 2) + κ₂ * (2 * c₁ * L_G) + κ₂ * |Real.log δ₀_M1| ≤
      (L_G / 2 + 1 / 2) * ε := by
    have h1 : κ₂ * (2 * c₁ * L_G) + κ₂ * |Real.log δ₀_M1| ≤ κ₂ * A_exp := by
      have he1 : 0 ≤ Real.exp (1 - T) * |Real.log δ₀_M1| := by positivity
      dsimp only [A_exp]; nlinarith [hκ₂_pos]
    have hmul_assoc : L_G * (ε / 2) = (L_G / 2) * ε := by ring
    linarith [hκ₂_Aexp, hmul_assoc]
  have hF_bd : F (M2 T) ≤ F (M1Hat T) + ε / 2 := by linarith [(abs_le.mp hF_diff).2]
  let lhsInt := Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
    (klDiv (η2 s : Measure (S × S)) (ρ2 s : Measure (S × S))).toReal
  let rhsInt := Real.exp (-T) * ∫ u in Set.Icc (0 : ℝ) T, Real.exp u * R1 u
  have htotal : F (M2 T) + lhsInt ≤ F (M1Hat T) + rhsInt + (L_G / 2 + 1) * ε := by
    have hm : lhsInt ≤ (Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
        (κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), R1 u)) + (L_G * (ε / 2) + κ₂ * (2 * c₁ * L_G)) := by
      have h0 := mul_le_mul_of_nonneg_left hsplit_int (Real.exp_pos (-T)).le
      rwa [mul_add, hmul_rem] at h0
    have hlin : (L_G / 2 + 1 / 2) * ε + ε / 2 = (L_G / 2 + 1) * ε := by ring
    change F (M2 T) + lhsInt ≤ F (M1Hat T) + rhsInt + (L_G / 2 + 1) * ε
    linarith [hm, hmul_fub, hsum_rem, hF_bd, hlin]
  have hcost1' : F (M1Hat T) + rhsInt ≤ (laplaceDual (simcRate G hG A) F).toReal + 3 * ε := by
    simpa only [rhsInt, R1, η1AvgRef] using hcost1_le
  have hLG1 : (L_G / 2 + 1) * ε + 3 * ε ≤ (4 + (Fintype.card S : ℝ)) * ε := by
    nlinarith [show L_G / 2 ≤ (Fintype.card S : ℝ) by linarith, hε]
  change F (M2 T) + lhsInt ≤ _
  linarith [htotal, hcost1', hLG1]

/-- Step 2 of Section 5 (`main.tex:1327-1476`): interval-averaging $\hat\eta^{1, \kappa}$ on a
sufficiently fine scale $\kappa_2 > 0$ produces a globally Lipschitz control $\hat\eta^2$ and ODE
trajectory $\hat M^2$ satisfying `\eqref{eq:5eps}`–`\eqref{eq:219aa}`. -/
theorem exists_lipschitz_nearOptimal_control {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} (hAff : IsKernelAffine G)
    (hComm : HasCommunicationStructure G A) (hFix : HasPositiveFixedPoint G)
    {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ₀_A T δ δ₀_M1 C₁ : ℝ) (q : ProbabilityMeasure S) (Q : Matrix S S ℝ)
      (η2 : ℝ → ProbabilityMeasure (S × S)) (M2 : ℝ → ProbabilityMeasure S),
      0 < δ₀_A ∧
      (∀ x y : S, (x, y) ∈ posSupport A → ∀ m : ProbabilityMeasure S,
        δ₀_A * minProbMass m ≤ G m x y) ∧
      1 ≤ T ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * δ₀_A ≤ 1 / 2 ∧ 0 < δ₀_M1 ∧ δ₀_M1 ≤ 1 / 16 ∧ 0 < C₁ ∧
      Real.exp (-T + 1) * |Real.log (δ * δ₀_A / 8)| ≤ ε ∧
      Real.exp (-T + 1) * |Real.log δ₀_M1| ≤ ε ∧
      Measurable η2 ∧ Continuous M2 ∧
      (∀ s : ℝ, fstProb (η2 s) = sndProb (η2 s)) ∧
      (∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η2 s) p) ∧
      (∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η2 s) p = 0) ∧
      (∀ s t : ℝ, l1Dist (η2 s) (η2 t) ≤ C₁ * |s - t|) ∧
      (∀ s : ℝ, ∀ x : S, δ / 2 ≤ probMass (M2 s) x) ∧
      M2 0 = q ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : S,
        probMass (M2 t) x = probMass q x +
          (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η2 s)) x) -
          ∫ s in Set.Icc (0 : ℝ) t, probMass (M2 s) x) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M2 s) (M2 t) ≤ 2 * |s - t|) ∧
      F (M2 T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
        (klDiv (η2 s : Measure (S × S))
          (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _) : Measure (S × S))).toReal ≤
        (laplaceDual (simcRate G hG A) F).toReal +
          (4 + (Fintype.card S : ℝ)) * ε ∧
      IsStochasticMatrix Q ∧ Q.IsIrreducible ∧
      (∀ x y : S, Q x y = 0 ↔ (x, y) ∉ posSupport A) ∧
      (∀ x y : S, (x, y) ∈ posSupport A → δ ≤ Q x y) ∧
      IsStationaryMeasure Q (probMass q) ∧
      (∀ μ : ProbabilityMeasure S, IsStationaryMeasure Q (probMass μ) → μ = q) := by
  classical
  rcases exists_nondegenerate_timeReversed_control hG hAff hComm hFix hLF hFLip hε with
    ⟨δ₀_A, T, δ, δ₀_M1, q, Q, η1Hat, M1Hat,
      hδ₀A_pos, hG_low, hT_ge1, hδ_pos, hδ_le, hδA_le, hδM_pos, hδM_le, hT_bnd1, hT_bnd2,
      hη1_m, hM1_c, hη1_bal, hη1_low, hη1_supp, hM1_low, hM1_zero, hM1_eq, hM1_lip,
      hkl1_bd, hcost1_le, hQ_stoch, hQ_irr, hQ_zero, hQ_low, hQ_stat, hQ_uniq⟩
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT_ge1
  let L_G : ℝ := (Fintype.card S : ℝ)
  have hLipG : HasKernelLipschitz G L_G := hAff.hasKernelLipschitz_card hG
  have hLG_pos : 0 < L_G := Nat.cast_pos.mpr Fintype.card_pos
  let c₁ : ℝ := 2 / (δ ^ 2 * δ₀_A)
  have hc₁_pos : 0 < c₁ := by positivity
  let bound₁ : ℝ := min (1 : ℝ) (min ((ε / 2) * min 1 L_F⁻¹)
    (min (ε / (2 * c₁)) (δ / 2)))
  let A_exp : ℝ := 2 * c₁ * L_G + (Real.exp (1 - T) + 1) * |Real.log δ₀_M1|
  let κ₂ : ℝ := min ((bound₁ / (3 * Real.exp T)) / 2) ((ε / 4) / (A_exp + 1))
  have hbound₁_pos : 0 < bound₁ :=
    lt_min zero_lt_one (lt_min (mul_pos (half_pos hε) (lt_min zero_lt_one
      (inv_pos.mpr hLF))) (lt_min (div_pos hε (mul_pos zero_lt_two hc₁_pos)) (by positivity)))
  have hA_exp_pos : 0 < A_exp := by positivity
  have hκ₂_pos : 0 < κ₂ := lt_min (by positivity) (by positivity)
  have hκ₂_exp_bound : 3 * κ₂ * Real.exp T ≤ bound₁ := by
    have h1 : κ₂ ≤ (bound₁ / (3 * Real.exp T)) / 2 := min_le_left _ _
    have h2 : 0 < 3 * Real.exp T := by positivity
    calc 3 * κ₂ * Real.exp T = κ₂ * (3 * Real.exp T) := by ring
      _ ≤ ((bound₁ / (3 * Real.exp T)) / 2) * (3 * Real.exp T) :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = bound₁ / 2 := by field_simp [h2.ne']
      _ ≤ bound₁ := half_le_self hbound₁_pos.le
  have hκ₂_F : 3 * κ₂ * Real.exp T ≤ (ε / 2) * min 1 L_F⁻¹ :=
    hκ₂_exp_bound.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₂_c₁ : 3 * κ₂ * Real.exp T ≤ ε / (2 * c₁) :=
    hκ₂_exp_bound.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ₂_δ : 3 * κ₂ * Real.exp T ≤ δ / 2 :=
    hκ₂_exp_bound.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκ₂_Aexp : κ₂ * A_exp < ε / 2 := by
    have h1 : κ₂ ≤ (ε / 4) / (A_exp + 1) := min_le_right _ _
    have h2 : κ₂ * (A_exp + 1) ≤ ε / 4 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [mul_pos hκ₂_pos zero_lt_one]
  let C₁ : ℝ := 2 * κ₂⁻¹
  have hC₁_pos : 0 < C₁ := by positivity
  let η2 : ℝ → ProbabilityMeasure (S × S) := probOfIntervalAvg κ₂ hκ₂_pos η1Hat hη1_m
  let M2 : ℝ → ProbabilityMeasure S :=
    timeRevODESolution q η2 (measurable_probOfIntervalAvg hκ₂_pos hη1_m)
  have hη2_m : Measurable η2 := measurable_probOfIntervalAvg hκ₂_pos hη1_m
  have hM2_c : Continuous M2 := continuous_timeRevODESolution q η2 hη2_m
  have hη2_bal : ∀ s : ℝ, fstProb (η2 s) = sndProb (η2 s) := fun s ↦ ext_probMass fun x ↦ by
    rw [probMass_fstProb, probMass_sndProb]
    dsimp only [η2]
    simp_rw [probMass_probOfIntervalAvg]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      ← integral_finset_sum_prob Finset.univ
        (fun y _ ↦ integrableOn_Icc_probMass hη1_m (x, y) s (s + κ₂)),
      ← integral_finset_sum_prob Finset.univ
        (fun y _ ↦ integrableOn_Icc_probMass hη1_m (y, x) s (s + κ₂))]
    congr 1; refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [← probMass_fstProb, ← probMass_sndProb, hη1_bal u]
  have hη2_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η2 s) p := fun s p hp ↦ by
    dsimp only [η2]; rw [probMass_probOfIntervalAvg]
    have hle : ∫ _u in Set.Icc s (s + κ₂), δ ≤ ∫ u in Set.Icc s (s + κ₂), probMass (η1Hat u) p :=
      setIntegral_mono_on ((continuousOn_const (c := δ)).integrableOn_Icc (μ := volume))
        (integrableOn_Icc_probMass hη1_m p s (s + κ₂)) measurableSet_Icc fun u _ ↦ hη1_low u p hp
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : s ≤ s + κ₂),
      add_sub_cancel_left] at hle
    calc δ = κ₂⁻¹ * (κ₂ * δ) := by field_simp [hκ₂_pos.ne']
      _ ≤ κ₂⁻¹ * ∫ u in Set.Icc s (s + κ₂), probMass (η1Hat u) p :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hκ₂_pos.le)
  have hη2_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η2 s) p = 0 := fun s p hp ↦ by
    dsimp only [η2]; rw [probMass_probOfIntervalAvg]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ hη1_supp u p hp, mul_zero]
  have hη2_lip : ∀ s t : ℝ, l1Dist (η2 s) (η2 t) ≤ C₁ * |s - t| := fun s t ↦
    l1Dist_probOfIntervalAvg_le hκ₂_pos hη1_m s t
  have hM2_zero : M2 0 = q := timeRevODESolution_zero q η2 hη2_m
  have hM2_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : S,
      probMass (M2 t) x = probMass q x +
        (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η2 s)) x) -
        ∫ s in Set.Icc (0 : ℝ) t, probMass (M2 s) x := fun t ht x ↦
    timeRevODESolution_integral_eq q η2 hη2_m ht x
  have hM2_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M2 s) (M2 t) ≤ 2 * |s - t| :=
    fun s hs t ht ↦ l1Dist_timeRevODESolution_le_two_mul q η2 hη2_m ht hs
  have ⟨hM2_diff, hM2_low_fn⟩ := mollified_ode_diff_le hG hComm hT_pos hκ₂_pos hδ_pos
    hη1_m hM1_c hη1_low hM1_low hM1_zero hM1_eq
  have hM2_low : ∀ s : ℝ, ∀ x : S, δ / 2 ≤ probMass (M2 s) x := hM2_low_fn hκ₂_δ
  have ⟨hρ2_low, hr_kl_diff⟩ := klDiv_mollified_diff_le hG hLipG hLG_pos hκ₂_pos hδ_pos hδ₀A_pos
    hG_low hη1_m hM1_c hη1_low hη1_supp hM1_low hM1_lip hM2_low hM2_diff hκ₂_c₁
  have hcost2 := klDiv_mollified_cost_le hG hLipG hLG_pos le_rfl hLF hFLip hT_pos hκ₂_pos hε hδ_pos
    hδ_le hδ₀A_pos hδA_le hκ₂_F hκ₂_Aexp hη1_m hM1_c hM2_c hη2_supp hM2_diff hρ2_low hkl1_bd
    hr_kl_diff hcost1_le
  exact ⟨δ₀_A, T, δ, δ₀_M1, C₁, q, Q, η2, M2, hδ₀A_pos, hG_low, hT_ge1, hδ_pos, hδ_le, hδA_le,
    hδM_pos, hδM_le, hC₁_pos, hT_bnd1, hT_bnd2, hη2_m, hM2_c, hη2_bal, hη2_low, hη2_supp,
    hη2_lip, hM2_low, hM2_zero, hM2_eq, hM2_lip, hcost2, hQ_stoch, hQ_irr, hQ_zero, hQ_low,
    hQ_stat, hQ_uniq⟩

end Mollification

end Papers.arxiv_2304_01384

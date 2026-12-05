module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Audun Botterud,
"Differentially Private Algorithms for Synthetic Power System Datasets",
arXiv:2303.11079 (v1), https://arxiv.org/abs/2303.11079.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_11079.TransmissionCapacityObfuscation

/-!
# Concrete DC-OPF Witnesses and Counterexample for TCO Step 2

This module provides two concrete DC-OPF populations over standard Lean axioms:

1. **Non-vacuity witness for Theorem 6:** a 2-bus, 2-parallel-line, 2-model
   DC-OPF population (`witnessPop`) satisfying population feasibility on `nonnegLineLimits 2`,
   exact cost-coefficient bound `maxPopulationCostCoeff witnessPop = 4`, positive OPF costs, and
   exact population sensitivity (`HasOpfPopulationSensitivityOn (nonnegLineLimits 2) witnessPop α
   4`), instantiating all three Theorem 6 variants (`tcoMechanism`, `tcoMechanismRnm`, and
   `tcoMechanismLiteralRnm`).
2. **Erratum counterexample for literal Algorithm 2 Step 2 (`main.tex:394, 415`):** a connected
   3-bus, 2-line radial tree DC-OPF population (`radialPop`) satisfying every standing hypothesis
   on `nonnegLineLimits 2` with `maxPopulationCostCoeff radialPop = 1` and exact population
   sensitivity `cBar = 1`, for which the literal Report-Noisy-Max Step 2 kernel with Laplace scale
   $\overline{c}\alpha / \varepsilon_2$ fails to be $\varepsilon_2$-differentially private
   (`not_isAlphaDPOn_tcoSelectModelLiteralRnmMeasure`, proved for every penalty $\psi \ge 1$).
-/

public section

namespace Papers.arxiv_2303_11079

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

private lemma abs_min_pair_sub_le {a b x y α : ℝ} (h1 : |a - x| ≤ α) (h2 : |b - y| ≤ α) :
    |min a b - min x y| ≤ α := by
  rw [abs_le] at h1 h2 ⊢
  constructor
  · have h : min x y - α ≤ min a b :=
      le_min (by linarith [min_le_left x y]) (by linarith [min_le_right x y])
    linarith
  · have h : min a b - α ≤ min x y :=
      le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
    linarith

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| :=
  abs_min_pair_sub_le (by simp) le_rfl

/-! ### Part 1: Concrete 2-bus, 2-line, 2-model DC-OPF non-vacuity witness -/

/-- PTDF matrix for a 2-bus, 2-parallel-line network with identical line reactances. -/
noncomputable def witnessF : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, -(1 / 2)], ![1 / 2, -(1 / 2)]]

/-- First DC-OPF model in the 2-bus, 2-line witness population. -/
noncomputable def witnessModel0 : DcOpfModel 2 2 where
  c := ![1, 3]
  d := ![0, 4]
  pMin := ![0, 0]
  pMax := ![10, 10]
  ptdf := witnessF
  cost_nonneg := by intro i; fin_cases i <;> norm_num
  bounds_le := by intro i; fin_cases i <;> norm_num

/-- Second DC-OPF model in the 2-bus, 2-line witness population. -/
noncomputable def witnessModel1 : DcOpfModel 2 2 where
  c := ![2, 4]
  d := ![1, 5]
  pMin := ![0, 0]
  pMax := ![10, 10]
  ptdf := witnessF
  cost_nonneg := by intro i; fin_cases i <;> norm_num
  bounds_le := by intro i; fin_cases i <;> norm_num

/-- Two-model DC-OPF population on the 2-bus, 2-parallel-line network. -/
noncomputable def witnessPop : Fin 2 → DcOpfModel 2 2 :=
  ![witnessModel0, witnessModel1]

private lemma witnessF_mulVec (v : Fin 2 → ℝ) (l : Fin 2) :
    (witnessF.mulVec v) l = (v 0 - v 1) / 2 := by
  fin_cases l <;> simp [witnessF, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma mem_dcOpfFeasibleSet_witnessModel0 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    (![min 4 (min (f 0) (f 1)), 4 - min 4 (min (f 0) (f 1))] : Fin 2 → ℝ) ∈
      dcOpfFeasibleSet witnessModel0 f := by
  have hf0 : 0 ≤ f 0 := (mem_nonnegLineLimits_iff.mp hf) 0
  have hf1 : 0 ≤ f 1 := (mem_nonnegLineLimits_iff.mp hf) 1
  set t : ℝ := min 4 (min (f 0) (f 1))
  have ht0 : 0 ≤ t := le_min (by norm_num) (le_min hf0 hf1)
  have ht4 : t ≤ 4 := min_le_left _ _
  have htf0 : t ≤ f 0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have htf1 : t ≤ f 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [witnessModel0] <;> constructor <;> linarith
  · simp [witnessModel0, Fin.sum_univ_two]
  · intro l
    have hfl : (witnessModel0.ptdf.mulVec (![t, 4 - t] - witnessModel0.d)) l = t := by
      change (witnessF.mulVec (![t, 4 - t] - witnessModel0.d)) l = t
      rw [witnessF_mulVec]; simp [witnessModel0]
    rw [hfl, abs_of_nonneg ht0]
    fin_cases l
    · exact htf0
    · exact htf1

private lemma mem_dcOpfFeasibleSet_witnessModel1 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    (![1 + min 5 (min (f 0) (f 1)), 5 - min 5 (min (f 0) (f 1))] : Fin 2 → ℝ) ∈
      dcOpfFeasibleSet witnessModel1 f := by
  have hf0 : 0 ≤ f 0 := (mem_nonnegLineLimits_iff.mp hf) 0
  have hf1 : 0 ≤ f 1 := (mem_nonnegLineLimits_iff.mp hf) 1
  set t : ℝ := min 5 (min (f 0) (f 1))
  have ht0 : 0 ≤ t := le_min (by norm_num) (le_min hf0 hf1)
  have ht5 : t ≤ 5 := min_le_left _ _
  have htf0 : t ≤ f 0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have htf1 : t ≤ f 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [witnessModel1] <;> constructor <;> linarith
  · simp [witnessModel1, Fin.sum_univ_two]
  · intro l
    have hfl : (witnessModel1.ptdf.mulVec (![1 + t, 5 - t] - witnessModel1.d)) l = t := by
      change (witnessF.mulVec (![1 + t, 5 - t] - witnessModel1.d)) l = t
      rw [witnessF_mulVec]; simp [witnessModel1]
    rw [hfl, abs_of_nonneg ht0]
    fin_cases l
    · exact htf0
    · exact htf1

/-- `witnessPop` is DC-OPF feasible at every nonnegative line-limit vector. -/
theorem isOpfPopulationFeasible_witnessPop :
    IsOpfPopulationFeasible (nonnegLineLimits 2) witnessPop := by
  rw [isOpfPopulationFeasible_iff]
  intro f hf i
  fin_cases i
  · exact ⟨_, mem_dcOpfFeasibleSet_witnessModel0 hf⟩
  · exact ⟨_, mem_dcOpfFeasibleSet_witnessModel1 hf⟩

/-- The maximum generation cost coefficient across `witnessPop` is exactly $4$. -/
theorem maxPopulationCostCoeff_witnessPop : maxPopulationCostCoeff witnessPop = 4 := by
  apply le_antisymm
  · rw [maxPopulationCostCoeff_le_iff (by norm_num)]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [witnessPop, witnessModel0, witnessModel1]
  · simpa [witnessPop, witnessModel1] using c_le_maxPopulationCostCoeff witnessPop 1 1

/-- Closed-form optimal DC-OPF cost for `witnessModel0` on nonnegative line limits. -/
theorem dcOpfCost_witnessModel0 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    dcOpfCost witnessModel0 f = 12 - 2 * min 4 (min (f 0) (f 1)) := by
  have hmem := mem_dcOpfFeasibleSet_witnessModel0 hf
  apply le_antisymm
  · calc dcOpfCost witnessModel0 f
        ≤ dcOpfGenCost witnessModel0
            ![min 4 (min (f 0) (f 1)), 4 - min 4 (min (f 0) (f 1))] :=
          dcOpfCost_le_of_mem hmem
      _ = 12 - 2 * min 4 (min (f 0) (f 1)) := by
          simp [dcOpfGenCost_apply, witnessModel0, Fin.sum_univ_two]; ring
  · refine le_dcOpfCost_of_forall_le ⟨_, hmem⟩ fun p hp ↦ ?_
    rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff] at hp
    rcases hp with ⟨hgen, hbal, hflow⟩
    have hp1_ge : 0 ≤ p 1 := by simpa [witnessModel0] using (hgen 1).1
    have hsum : p 0 + p 1 = 4 := by
      simp only [witnessModel0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hbal
      linarith
    have hfl0 : |p 0| ≤ f 0 := by
      have h := hflow 0
      have hEq : (witnessModel0.ptdf.mulVec (p - witnessModel0.d)) 0 = p 0 := by
        change (witnessF.mulVec (p - witnessModel0.d)) 0 = p 0
        rw [witnessF_mulVec]; simp [witnessModel0]; linarith
      rwa [hEq] at h
    have hfl1 : |p 0| ≤ f 1 := by
      have h := hflow 1
      have hEq : (witnessModel0.ptdf.mulVec (p - witnessModel0.d)) 1 = p 0 := by
        change (witnessF.mulVec (p - witnessModel0.d)) 1 = p 0
        rw [witnessF_mulVec]; simp [witnessModel0]; linarith
      rwa [hEq] at h
    have hp0_le : p 0 ≤ min 4 (min (f 0) (f 1)) :=
      le_min (by linarith) (le_min (le_trans (le_abs_self _) hfl0) (le_trans (le_abs_self _) hfl1))
    have hcost : dcOpfGenCost witnessModel0 p = 12 - 2 * p 0 := by
      simp [dcOpfGenCost_apply, witnessModel0, Fin.sum_univ_two]; linarith
    linarith

/-- Closed-form optimal DC-OPF cost for `witnessModel1` on nonnegative line limits. -/
theorem dcOpfCost_witnessModel1 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    dcOpfCost witnessModel1 f = 22 - 2 * min 5 (min (f 0) (f 1)) := by
  have hmem := mem_dcOpfFeasibleSet_witnessModel1 hf
  apply le_antisymm
  · calc dcOpfCost witnessModel1 f
        ≤ dcOpfGenCost witnessModel1
            ![1 + min 5 (min (f 0) (f 1)), 5 - min 5 (min (f 0) (f 1))] :=
          dcOpfCost_le_of_mem hmem
      _ = 22 - 2 * min 5 (min (f 0) (f 1)) := by
          simp [dcOpfGenCost_apply, witnessModel1, Fin.sum_univ_two]; ring
  · refine le_dcOpfCost_of_forall_le ⟨_, hmem⟩ fun p hp ↦ ?_
    rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff] at hp
    rcases hp with ⟨hgen, hbal, hflow⟩
    have hp1_ge : 0 ≤ p 1 := by simpa [witnessModel1] using (hgen 1).1
    have hsum : p 0 + p 1 = 6 := by
      simp only [witnessModel1, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hbal
      linarith
    have hfl0 : |p 0 - 1| ≤ f 0 := by
      have h := hflow 0
      have hEq : (witnessModel1.ptdf.mulVec (p - witnessModel1.d)) 0 = p 0 - 1 := by
        change (witnessF.mulVec (p - witnessModel1.d)) 0 = p 0 - 1
        rw [witnessF_mulVec]; simp [witnessModel1]; linarith
      rwa [hEq] at h
    have hfl1 : |p 0 - 1| ≤ f 1 := by
      have h := hflow 1
      have hEq : (witnessModel1.ptdf.mulVec (p - witnessModel1.d)) 1 = p 0 - 1 := by
        change (witnessF.mulVec (p - witnessModel1.d)) 1 = p 0 - 1
        rw [witnessF_mulVec]; simp [witnessModel1]; linarith
      rwa [hEq] at h
    have hp0_le : p 0 - 1 ≤ min 5 (min (f 0) (f 1)) :=
      le_min (by linarith) (le_min (le_trans (le_abs_self _) hfl0) (le_trans (le_abs_self _) hfl1))
    have hcost : dcOpfGenCost witnessModel1 p = 22 - 2 * (p 0 - 1) := by
      simp [dcOpfGenCost_apply, witnessModel1, Fin.sum_univ_two]; linarith
    linarith

/-- Every model in `witnessPop` has strictly positive optimal DC-OPF cost on nonnegative line
limits. -/
theorem dcOpfCost_witnessPop_pos {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) (i : Fin 2) :
    0 < dcOpfCost (witnessPop i) f := by
  fin_cases i
  · change 0 < dcOpfCost witnessModel0 f
    rw [dcOpfCost_witnessModel0 hf]
    have h : min 4 (min (f 0) (f 1)) ≤ 4 := min_le_left _ _
    linarith
  · change 0 < dcOpfCost witnessModel1 f
    rw [dcOpfCost_witnessModel1 hf]
    have h : min 5 (min (f 0) (f 1)) ≤ 5 := min_le_left _ _
    linarith

/-- `witnessPop` satisfies exact population sensitivity on `nonnegLineLimits 2` with
$\overline{c} = 4$. -/
theorem hasOpfPopulationSensitivityOn_witnessPop (α : ℝ) :
    HasOpfPopulationSensitivityOn (nonnegLineLimits 2) witnessPop α 4 := by
  rw [hasOpfPopulationSensitivityOn_iff]
  intro f f' hf hf' hAdj i
  have hα : 0 ≤ α := hAdj.alpha_pos.le
  have hpair : |min (f 0) (f 1) - min (f' 0) (f' 1)| ≤ α :=
    abs_min_pair_sub_le (hAdj.abs_sub_le 0) (hAdj.abs_sub_le 1)
  fin_cases i
  · change |dcOpfCost witnessModel0 f - dcOpfCost witnessModel0 f'| ≤ 4 * α
    rw [dcOpfCost_witnessModel0 hf, dcOpfCost_witnessModel0 hf']
    have hEq : (12 - 2 * min 4 (min (f 0) (f 1))) - (12 - 2 * min 4 (min (f' 0) (f' 1))) =
        (-2) * (min 4 (min (f 0) (f 1)) - min 4 (min (f' 0) (f' 1))) := by ring
    rw [hEq, abs_mul]
    have hm : |min 4 (min (f 0) (f 1)) - min 4 (min (f' 0) (f' 1))| ≤ α :=
      le_trans (abs_min_sub_min_le 4 _ _) hpair
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2]; linarith
  · change |dcOpfCost witnessModel1 f - dcOpfCost witnessModel1 f'| ≤ 4 * α
    rw [dcOpfCost_witnessModel1 hf, dcOpfCost_witnessModel1 hf']
    have hEq : (22 - 2 * min 5 (min (f 0) (f 1))) - (22 - 2 * min 5 (min (f' 0) (f' 1))) =
        (-2) * (min 5 (min (f 0) (f 1)) - min 5 (min (f' 0) (f' 1))) := by ring
    rw [hEq, abs_mul]
    have hm : |min 5 (min (f 0) (f 1)) - min 5 (min (f' 0) (f' 1))| ≤ α :=
      le_trans (abs_min_sub_min_le 5 _ _) hpair
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2]; linarith

/-- Non-vacuity instantiation of the exponential-mechanism TCO privacy theorem on `witnessPop`. -/
theorem isAlphaDPOn_tcoMechanism_witness :
    IsAlphaDPOn (nonnegLineLimits 2) 1 1
      (tcoMechanism witnessPop 3000 1 4 (1 / 2) (1 / (4 * (2 : ℕ))) (fun _ s _ _ ↦ s.1) 2) :=
  isAlphaDPOn_tcoMechanism_of_split (T := 2) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hasOpfPopulationSensitivityOn_witnessPop 1)
    (fun _ _ ↦ measurable_fst.comp measurable_fst)

/-- Non-vacuity instantiation of the repaired Report-Noisy-Max TCO privacy theorem on
`witnessPop`. -/
theorem isAlphaDPOn_tcoMechanismRnm_witness :
    IsAlphaDPOn (nonnegLineLimits 2) 1 1
      (tcoMechanismRnm witnessPop 3000 1 4 (1 / 2) (1 / (4 * (2 : ℕ))) (fun _ s _ _ ↦ s.1) 2) :=
  isAlphaDPOn_tcoMechanismRnm_of_split (T := 2) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hasOpfPopulationSensitivityOn_witnessPop 1)
    (fun _ _ ↦ measurable_fst.comp measurable_fst)

/-- Non-vacuity instantiation of the literal Report-Noisy-Max TCO privacy theorem on
`witnessPop` with budget split $\varepsilon_2 = \varepsilon / (6 T)$. -/
theorem isAlphaDPOn_tcoMechanismLiteralRnm_witness :
    IsAlphaDPOn (nonnegLineLimits 2) 1 1
      (tcoMechanismLiteralRnm witnessPop 3000 1 4 (1 / 2) (1 / (6 * (2 : ℕ)))
        (fun _ s _ _ ↦ s.1) 2) :=
  isAlphaDPOn_tcoMechanismLiteralRnm_of_split (T := 2) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hasOpfPopulationSensitivityOn_witnessPop 1)
    (fun _ _ ↦ measurable_fst.comp measurable_fst)

/-! ### Part 2: Radial 3-bus counterexample refuting $\varepsilon_2$-DP of literal Step 2 -/

/-- PTDF matrix for a connected 3-bus, 2-line radial tree with bus 1 as reference bus:
line 0 carries the net injection at bus 0, and line 1 carries the net injection at bus 2. -/
def radialPtdf : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1]]

/-- First DC-OPF model in the 3-bus radial counterexample population. -/
def radialModel0 : DcOpfModel 3 2 where
  c := ![1, 0, 1]
  d := ![10, 0, 0]
  pMin := ![0, 0, 0]
  pMax := ![10, 10, 0]
  ptdf := radialPtdf
  cost_nonneg := by intro i; fin_cases i <;> norm_num
  bounds_le := by intro i; fin_cases i <;> norm_num

/-- Second DC-OPF model in the 3-bus radial counterexample population. -/
def radialModel1 : DcOpfModel 3 2 where
  c := ![1, 0, 1]
  d := ![10, 0, 100]
  pMin := ![0, 0, 0]
  pMax := ![10, 110, 100]
  ptdf := radialPtdf
  cost_nonneg := by intro i; fin_cases i <;> norm_num
  bounds_le := by intro i; fin_cases i <;> norm_num

/-- Two-model DC-OPF population on the 3-bus, 2-line radial tree network. -/
def radialPop : Fin 2 → DcOpfModel 3 2 :=
  ![radialModel0, radialModel1]

private lemma radialPtdf_mulVec_zero (v : Fin 3 → ℝ) : (radialPtdf.mulVec v) 0 = v 0 := by
  simp [radialPtdf, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma radialPtdf_mulVec_one (v : Fin 3 → ℝ) : (radialPtdf.mulVec v) 1 = v 2 := by
  simp [radialPtdf, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mem_dcOpfFeasibleSet_radialModel0 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    (![10 - min 10 (f 0), min 10 (f 0), 0] : Fin 3 → ℝ) ∈ dcOpfFeasibleSet radialModel0 f := by
  have hf0 : 0 ≤ f 0 := (mem_nonnegLineLimits_iff.mp hf) 0
  have hf1 : 0 ≤ f 1 := (mem_nonnegLineLimits_iff.mp hf) 1
  set t : ℝ := min 10 (f 0)
  have ht0 : 0 ≤ t := le_min (by norm_num) hf0
  have ht10 : t ≤ 10 := min_le_left _ _
  have htf0 : t ≤ f 0 := min_le_right _ _
  rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [radialModel0] <;> constructor <;> linarith
  · simp [radialModel0, Fin.sum_univ_three]
  · intro l
    fin_cases l
    · change |(radialPtdf.mulVec (![10 - t, t, 0] - radialModel0.d)) 0| ≤ f 0
      rw [radialPtdf_mulVec_zero]
      have hEq : (![10 - t, t, 0] - radialModel0.d) 0 = -t := by simp [radialModel0]
      rw [hEq, abs_neg, abs_of_nonneg ht0]; exact htf0
    · change |(radialPtdf.mulVec (![10 - t, t, 0] - radialModel0.d)) 1| ≤ f 1
      rw [radialPtdf_mulVec_one]
      have hEq : (![10 - t, t, 0] - radialModel0.d) 2 = 0 := by simp [radialModel0]
      rw [hEq, abs_zero]; exact hf1

private lemma mem_dcOpfFeasibleSet_radialModel1 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    (![10 - min 10 (f 0), min 10 (f 0) + min 100 (f 1), 100 - min 100 (f 1)] : Fin 3 → ℝ) ∈
      dcOpfFeasibleSet radialModel1 f := by
  have hf0 : 0 ≤ f 0 := (mem_nonnegLineLimits_iff.mp hf) 0
  have hf1 : 0 ≤ f 1 := (mem_nonnegLineLimits_iff.mp hf) 1
  set t0 : ℝ := min 10 (f 0)
  set t1 : ℝ := min 100 (f 1)
  have ht0_ge : 0 ≤ t0 := le_min (by norm_num) hf0
  have ht0_le : t0 ≤ 10 := min_le_left _ _
  have ht0_f : t0 ≤ f 0 := min_le_right _ _
  have ht1_ge : 0 ≤ t1 := le_min (by norm_num) hf1
  have ht1_le : t1 ≤ 100 := min_le_left _ _
  have ht1_f : t1 ≤ f 1 := min_le_right _ _
  rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [radialModel1] <;> constructor <;> linarith
  · simp [radialModel1, Fin.sum_univ_three]; ring
  · intro l
    fin_cases l
    · change |(radialPtdf.mulVec (![10 - t0, t0 + t1, 100 - t1] - radialModel1.d)) 0| ≤ f 0
      rw [radialPtdf_mulVec_zero]
      have hEq : (![10 - t0, t0 + t1, 100 - t1] - radialModel1.d) 0 = -t0 := by simp [radialModel1]
      rw [hEq, abs_neg, abs_of_nonneg ht0_ge]; exact ht0_f
    · change |(radialPtdf.mulVec (![10 - t0, t0 + t1, 100 - t1] - radialModel1.d)) 1| ≤ f 1
      rw [radialPtdf_mulVec_one]
      have hEq : (![10 - t0, t0 + t1, 100 - t1] - radialModel1.d) 2 = -t1 := by simp [radialModel1]
      rw [hEq, abs_neg, abs_of_nonneg ht1_ge]; exact ht1_f

/-- `radialPop` is DC-OPF feasible at every nonnegative line-limit vector. -/
theorem isOpfPopulationFeasible_radialPop :
    IsOpfPopulationFeasible (nonnegLineLimits 2) radialPop := by
  rw [isOpfPopulationFeasible_iff]
  intro f hf i
  fin_cases i
  · exact ⟨_, mem_dcOpfFeasibleSet_radialModel0 hf⟩
  · exact ⟨_, mem_dcOpfFeasibleSet_radialModel1 hf⟩

/-- The maximum generation cost coefficient across `radialPop` is exactly $1$. -/
theorem maxPopulationCostCoeff_radialPop : maxPopulationCostCoeff radialPop = 1 := by
  apply le_antisymm
  · rw [maxPopulationCostCoeff_le_iff (by norm_num)]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [radialPop, radialModel0, radialModel1]
  · simpa [radialPop, radialModel0] using c_le_maxPopulationCostCoeff radialPop 0 0

/-- Closed-form optimal DC-OPF cost for `radialModel0` on nonnegative line limits. -/
theorem dcOpfCost_radialModel0 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    dcOpfCost radialModel0 f = 10 - min 10 (f 0) := by
  have hmem := mem_dcOpfFeasibleSet_radialModel0 hf
  apply le_antisymm
  · calc dcOpfCost radialModel0 f
        ≤ dcOpfGenCost radialModel0 ![10 - min 10 (f 0), min 10 (f 0), 0] :=
          dcOpfCost_le_of_mem hmem
      _ = 10 - min 10 (f 0) := by simp [dcOpfGenCost_apply, radialModel0, Fin.sum_univ_three]
  · refine le_dcOpfCost_of_forall_le ⟨_, hmem⟩ fun p hp ↦ ?_
    rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff] at hp
    rcases hp with ⟨hgen, _, hflow⟩
    have hp0_ge : 0 ≤ p 0 := by simpa [radialModel0] using (hgen 0).1
    have hp2_ge : 0 ≤ p 2 := by simpa [radialModel0] using (hgen 2).1
    have hfl0 : |p 0 - 10| ≤ f 0 := by
      have h := hflow 0
      change |(radialPtdf.mulVec (p - radialModel0.d)) 0| ≤ f 0 at h
      rw [radialPtdf_mulVec_zero] at h
      simpa [radialModel0] using h
    have hp0_ge_f : 10 - f 0 ≤ p 0 := by linarith [(abs_le.mp hfl0).1]
    have hlb : 10 - min 10 (f 0) ≤ p 0 := by
      rcases min_choice 10 (f 0) with h | h <;> linarith
    have hcost : dcOpfGenCost radialModel0 p = p 0 + p 2 := by
      simp [dcOpfGenCost_apply, radialModel0, Fin.sum_univ_three]
    linarith

/-- Closed-form optimal DC-OPF cost for `radialModel1` on nonnegative line limits. -/
theorem dcOpfCost_radialModel1 {f : Fin 2 → ℝ} (hf : f ∈ nonnegLineLimits 2) :
    dcOpfCost radialModel1 f = (10 - min 10 (f 0)) + (100 - min 100 (f 1)) := by
  have hmem := mem_dcOpfFeasibleSet_radialModel1 hf
  apply le_antisymm
  · calc dcOpfCost radialModel1 f
        ≤ dcOpfGenCost radialModel1
            ![10 - min 10 (f 0), min 10 (f 0) + min 100 (f 1), 100 - min 100 (f 1)] :=
          dcOpfCost_le_of_mem hmem
      _ = (10 - min 10 (f 0)) + (100 - min 100 (f 1)) := by
          simp [dcOpfGenCost_apply, radialModel1, Fin.sum_univ_three]
  · refine le_dcOpfCost_of_forall_le ⟨_, hmem⟩ fun p hp ↦ ?_
    rw [mem_dcOpfFeasibleSet_iff, mem_genSet_iff] at hp
    rcases hp with ⟨hgen, _, hflow⟩
    have hp0_ge : 0 ≤ p 0 := by simpa [radialModel1] using (hgen 0).1
    have hp2_ge : 0 ≤ p 2 := by simpa [radialModel1] using (hgen 2).1
    have hfl0 : |p 0 - 10| ≤ f 0 := by
      have h := hflow 0
      change |(radialPtdf.mulVec (p - radialModel1.d)) 0| ≤ f 0 at h
      rw [radialPtdf_mulVec_zero] at h
      simpa [radialModel1] using h
    have hfl1 : |p 2 - 100| ≤ f 1 := by
      have h := hflow 1
      change |(radialPtdf.mulVec (p - radialModel1.d)) 1| ≤ f 1 at h
      rw [radialPtdf_mulVec_one] at h
      simpa [radialModel1] using h
    have hp0_ge_f : 10 - f 0 ≤ p 0 := by linarith [(abs_le.mp hfl0).1]
    have hp2_ge_f : 100 - f 1 ≤ p 2 := by linarith [(abs_le.mp hfl1).1]
    have hlb0 : 10 - min 10 (f 0) ≤ p 0 := by
      rcases min_choice 10 (f 0) with h | h <;> linarith
    have hlb1 : 100 - min 100 (f 1) ≤ p 2 := by
      rcases min_choice 100 (f 1) with h | h <;> linarith
    have hcost : dcOpfGenCost radialModel1 p = p 0 + p 2 := by
      simp [dcOpfGenCost_apply, radialModel1, Fin.sum_univ_three]
    linarith

/-- `radialPop` satisfies exact population sensitivity on `nonnegLineLimits 2` with
$\overline{c} = 1$. -/
theorem hasOpfPopulationSensitivityOn_radialPop (α : ℝ) :
    HasOpfPopulationSensitivityOn (nonnegLineLimits 2) radialPop α 1 := by
  rw [hasOpfPopulationSensitivityOn_iff]
  intro f f' hf hf' hAdj i
  have hsum : |f 0 - f' 0| + |f 1 - f' 1| ≤ α := by
    simpa [Fin.sum_univ_two] using hAdj.sum_abs_sub_le
  fin_cases i
  · change |dcOpfCost radialModel0 f - dcOpfCost radialModel0 f'| ≤ 1 * α
    rw [dcOpfCost_radialModel0 hf, dcOpfCost_radialModel0 hf']
    have hEq : (10 - min 10 (f 0)) - (10 - min 10 (f' 0)) = -(min 10 (f 0) - min 10 (f' 0)) := by
      ring
    rw [hEq, abs_neg, one_mul]
    exact le_trans (abs_min_sub_min_le 10 (f 0) (f' 0)) (hAdj.abs_sub_le 0)
  · change |dcOpfCost radialModel1 f - dcOpfCost radialModel1 f'| ≤ 1 * α
    rw [dcOpfCost_radialModel1 hf, dcOpfCost_radialModel1 hf']
    have hEq : ((10 - min 10 (f 0)) + (100 - min 100 (f 1))) -
        ((10 - min 10 (f' 0)) + (100 - min 100 (f' 1))) =
        -(min 10 (f 0) - min 10 (f' 0)) + -(min 100 (f 1) - min 100 (f' 1)) := by ring
    rw [hEq, one_mul]
    calc |-(min 10 (f 0) - min 10 (f' 0)) + -(min 100 (f 1) - min 100 (f' 1))|
        ≤ |-(min 10 (f 0) - min 10 (f' 0))| + |-(min 100 (f 1) - min 100 (f' 1))| :=
          abs_add_le _ _
      _ = |min 10 (f 0) - min 10 (f' 0)| + |min 100 (f 1) - min 100 (f' 1)| := by
          rw [abs_neg, abs_neg]
      _ ≤ |f 0 - f' 0| + |f 1 - f' 1| :=
          add_le_add (abs_min_sub_min_le 10 (f 0) (f' 0)) (abs_min_sub_min_le 100 (f 1) (f' 1))
      _ ≤ α := hsum

/-- Relaxed DC-OPF cost of `radialModel0` at synthetic capacity vector `![10, 0]` is $0$ for
every penalty $\psi \ge 1$. -/
theorem relaxedDcOpfCost_radialModel0_witness {ψ : ℝ} (hψ : 1 ≤ ψ) :
    relaxedDcOpfCost radialModel0 ψ ![10, 0] = 0 := by
  have hψ0 : 0 ≤ ψ := by linarith
  have hmem : ((![0, 10, 0] : Fin 3 → ℝ), (0 : Fin 2 → ℝ)) ∈
      relaxedDcOpfFeasibleSet radialModel0 ![10, 0] := by
    apply mem_relaxedDcOpfFeasibleSet_zero_right
    have h10 : (![10, 0] : Fin 2 → ℝ) ∈ nonnegLineLimits 2 := by
      rw [mem_nonnegLineLimits_iff]; intro l; fin_cases l <;> norm_num
    simpa [show min (10 : ℝ) 10 = 10 by norm_num] using mem_dcOpfFeasibleSet_radialModel0 h10
  apply le_antisymm
  · calc relaxedDcOpfCost radialModel0 ψ ![10, 0]
        ≤ relaxedDcOpfGenCost radialModel0 ψ ![0, 10, 0] 0 :=
          relaxedDcOpfCost_le_of_mem hψ0 hmem
      _ = 0 := by simp [relaxedDcOpfGenCost_apply, radialModel0, Fin.sum_univ_three]
  · refine le_relaxedDcOpfCost_of_forall_le ⟨_, hmem⟩ fun p s hps ↦ ?_
    rw [mem_relaxedDcOpfFeasibleSet_iff, mem_genSet_iff] at hps
    rcases hps with ⟨hgen, _, hs, _⟩
    have hp0 : 0 ≤ p 0 := by simpa [radialModel0] using (hgen 0).1
    have hp2 : 0 ≤ p 2 := by simpa [radialModel0] using (hgen 2).1
    have hsp : 0 ≤ ψ * (s 0 + s 1) := mul_nonneg hψ0 (add_nonneg (hs 0) (hs 1))
    simp only [relaxedDcOpfGenCost_apply, radialModel0, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num; linarith

/-- Relaxed DC-OPF cost of `radialModel1` at synthetic capacity vector `![10, 0]` is $100$ for
every penalty $\psi \ge 1$. -/
theorem relaxedDcOpfCost_radialModel1_witness {ψ : ℝ} (hψ : 1 ≤ ψ) :
    relaxedDcOpfCost radialModel1 ψ ![10, 0] = 100 := by
  have hψ0 : 0 ≤ ψ := by linarith
  have hmem : ((![0, 10, 100] : Fin 3 → ℝ), (0 : Fin 2 → ℝ)) ∈
      relaxedDcOpfFeasibleSet radialModel1 ![10, 0] := by
    apply mem_relaxedDcOpfFeasibleSet_zero_right
    have h10 : (![10, 0] : Fin 2 → ℝ) ∈ nonnegLineLimits 2 := by
      rw [mem_nonnegLineLimits_iff]; intro l; fin_cases l <;> norm_num
    simpa [show min (10 : ℝ) 10 = 10 by norm_num, show min (100 : ℝ) 0 = 0 by norm_num] using
      mem_dcOpfFeasibleSet_radialModel1 h10
  apply le_antisymm
  · calc relaxedDcOpfCost radialModel1 ψ ![10, 0]
        ≤ relaxedDcOpfGenCost radialModel1 ψ ![0, 10, 100] 0 :=
          relaxedDcOpfCost_le_of_mem hψ0 hmem
      _ = 100 := by simp [relaxedDcOpfGenCost_apply, radialModel1, Fin.sum_univ_three]
  · refine le_relaxedDcOpfCost_of_forall_le ⟨_, hmem⟩ fun p s hps ↦ ?_
    rw [mem_relaxedDcOpfFeasibleSet_iff, mem_genSet_iff] at hps
    rcases hps with ⟨hgen, _, hs, hflow⟩
    have hp0 : 0 ≤ p 0 := by simpa [radialModel1] using (hgen 0).1
    have hs0 : 0 ≤ s 0 := hs 0
    have hs1 : 0 ≤ s 1 := hs 1
    have hfl1 : |p 2 - 100| ≤ s 1 := by
      have h := hflow 1
      change |(radialPtdf.mulVec (p - radialModel1.d)) 1| ≤ (![10, 0] : Fin 2 → ℝ) 1 + s 1 at h
      rw [radialPtdf_mulVec_one] at h
      simpa [radialModel1] using h
    have hp2s1 : 100 ≤ p 2 + s 1 := by linarith [(abs_le.mp hfl1).1]
    have hψs1 : s 1 ≤ ψ * s 1 := by nlinarith
    have hψs0 : 0 ≤ ψ * s 0 := mul_nonneg hψ0 hs0
    simp only [relaxedDcOpfGenCost_apply, radialModel1, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num; linarith

/-- Evaluation of `tcoScore` on `radialPop` at `φPrev = ![10, 0]` and `f₁ = ![5, 50]`. -/
theorem tcoScore_radialPop_left {ψ : ℝ} (hψ : 1 ≤ ψ) :
    tcoScore radialPop ψ ![10, 0] ![5, 50] = ![5, 45] := by
  have hf1 : (![5, 50] : Fin 2 → ℝ) ∈ nonnegLineLimits 2 := by
    rw [mem_nonnegLineLimits_iff]; intro l; fin_cases l <;> norm_num
  ext i
  rw [tcoScore_apply]
  fin_cases i
  · change |dcOpfCost radialModel0 ![5, 50] - relaxedDcOpfCost radialModel0 ψ ![10, 0]| = 5
    rw [dcOpfCost_radialModel0 hf1, relaxedDcOpfCost_radialModel0_witness hψ]
    norm_num
  · change |dcOpfCost radialModel1 ![5, 50] - relaxedDcOpfCost radialModel1 ψ ![10, 0]| = 45
    rw [dcOpfCost_radialModel1 hf1, relaxedDcOpfCost_radialModel1_witness hψ]
    norm_num

/-- Evaluation of `tcoScore` on `radialPop` at `φPrev = ![10, 0]` and `f₂ = ![6, 50]`. -/
theorem tcoScore_radialPop_right {ψ : ℝ} (hψ : 1 ≤ ψ) :
    tcoScore radialPop ψ ![10, 0] ![6, 50] = ![4, 46] := by
  have hf2 : (![6, 50] : Fin 2 → ℝ) ∈ nonnegLineLimits 2 := by
    rw [mem_nonnegLineLimits_iff]; intro l; fin_cases l <;> norm_num
  ext i
  rw [tcoScore_apply]
  fin_cases i
  · change |dcOpfCost radialModel0 ![6, 50] - relaxedDcOpfCost radialModel0 ψ ![10, 0]| = 4
    rw [dcOpfCost_radialModel0 hf2, relaxedDcOpfCost_radialModel0_witness hψ]
    norm_num
  · change |dcOpfCost radialModel1 ![6, 50] - relaxedDcOpfCost radialModel1 ψ ![10, 0]| = 46
    rw [dcOpfCost_radialModel1 hf2, relaxedDcOpfCost_radialModel1_witness hψ]
    norm_num

/-- Disproof of $\varepsilon_2$-differential privacy for the literal Report-Noisy-Max Step 2
kernel (Laplace scale $\overline{c}\alpha / \varepsilon_2$) on the 3-bus radial DC-OPF population
`radialPop`, for every slack penalty $\psi \ge 1$. -/
theorem not_isAlphaDPOn_tcoSelectModelLiteralRnmMeasure {ψ : ℝ} (hψ : 1 ≤ ψ) :
    ¬ IsAlphaDPOn (nonnegLineLimits 2) 1 1
      (tcoSelectModelLiteralRnmMeasure radialPop ψ 1 1 1 ![10, 0]) := by
  intro hdp
  have hf1 : (![5, 50] : Fin 2 → ℝ) ∈ nonnegLineLimits 2 := by
    rw [mem_nonnegLineLimits_iff]; intro l; fin_cases l <;> norm_num
  have hf2 : (![6, 50] : Fin 2 → ℝ) ∈ nonnegLineLimits 2 := by
    rw [mem_nonnegLineLimits_iff]; intro l; fin_cases l <;> norm_num
  have hAdj : AlphaAdjacent (1 : ℝ) (![5, 50] : Fin 2 → ℝ) (![6, 50] : Fin 2 → ℝ) := by
    have hupd : (![6, 50] : Fin 2 → ℝ) = Function.update (![5, 50] : Fin 2 → ℝ) 0 6 := by
      ext j; fin_cases j <;> rfl
    rw [hupd]
    exact alphaAdjacent_update (by norm_num) _ 0 (by norm_num)
  have hind := hdp.isApproxIndistinguishable hf1 hf2 hAdj
  rw [tcoSelectModelLiteralRnmMeasure_apply, tcoSelectModelLiteralRnmMeasure_apply,
    tcoScore_radialPop_left hψ, tcoScore_radialPop_right hψ] at hind
  have hscale : (1 : ℝ) * 1 / 1 = 1 := by norm_num
  have hleft : (![5, 45] : Fin 2 → ℝ) = ![(4 : ℝ) + 1, 45] := by
    ext i; fin_cases i <;> norm_num
  have hright : (![4, 46] : Fin 2 → ℝ) = ![(4 : ℝ), 45 + 1] := by
    ext i; fin_cases i <;> norm_num
  rw [hscale, hleft, hright] at hind
  exact not_isApproxIndistinguishable_reportNoisyMaxMeasure_of_gap (a := 4) (c := 45)
    (by norm_num) hind

end Papers.arxiv_2303_11079

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Machine Replacement Example with Non-i.i.d. Markov Noise

This module formalizes the concrete two-state machine replacement example from Section 2.1 of
Kara and Yüksel (`arXiv:2311.00123`): a binary state process driven by binary Markov noise,
uniform exploration, the unique stationary distribution of the joint state-noise Markov chain,
the induced limit MDP transition kernel, the exact rational Bellman fixed point and greedy
policy `γ₁`, a proof that the state process `x_t` is genuinely non-Markovian, and exact rational
discounted cost evaluations showing that the one-step history policy `γ₂` strictly outperforms
`γ₁`.

## Main declarations

- `Papers.arxiv_2311_00123.machineNoisePMF`,
  `Papers.arxiv_2311_00123.machineNextState`,
  `Papers.arxiv_2311_00123.machineCost`,
  `Papers.arxiv_2311_00123.machineUniformPolicy`: model primitives.
- `Papers.arxiv_2311_00123.machineJointKernel`,
  `Papers.arxiv_2311_00123.machineJointStationary`,
  `Papers.arxiv_2311_00123.machineJointStationary_pos`,
  `Papers.arxiv_2311_00123.machineJointStationary_bind`,
  `Papers.arxiv_2311_00123.machineJointStationary_unique`: joint `(x_t, w_t)` Markov chain
  and unique stationary law `(8/55, 7/55, 36/55, 4/55)`.
- `Papers.arxiv_2311_00123.machineLimitKernel`,
  `Papers.arxiv_2311_00123.machineLimitKernel_eq_stationary_cond`,
  `Papers.arxiv_2311_00123.machineLimitQStar`,
  `Papers.arxiv_2311_00123.machineLimitVStar`,
  `Papers.arxiv_2311_00123.machineLimitQStar_bellman`,
  `Papers.arxiv_2311_00123.machinePolicyOne`,
  `Papers.arxiv_2311_00123.machineLimitQStar_unique_greedy`: induced limit MDP, exact Bellman
  fixed point, and greedy policy `γ₁`.
- `Papers.arxiv_2311_00123.machine_nonMarkovian`: non-Markovianity of `x_t` under uniform
  exploration.
- `Papers.arxiv_2311_00123.machinePolicyTwo`,
  `Papers.arxiv_2311_00123.machineValueOne`,
  `Papers.arxiv_2311_00123.machineValueTwo`,
  `Papers.arxiv_2311_00123.machineExpectedCostOne_eq`,
  `Papers.arxiv_2311_00123.machineExpectedCostTwo_eq`,
  `Papers.arxiv_2311_00123.machinePolicyTwo_strictly_better`: exact rational discounted values of
  `γ₁` and `γ₂` and strict improvement of `γ₂` over `γ₁`.

## Source correspondence

- Machine replacement model, stationary distribution, limit kernel, and policies: Section 2.1
  (`\label{trans_machine}`, lines 454–526 of `NonMarkov_arxiv2.tex`).

## Formalization Notes

None.
-/

open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2311_00123

public section

/-! ### Machine Replacement Example with Non-i.i.d. Markov Noise -/

section MachineReplacement

private lemma ennreal_div_self_of_ne {n : ℝ≥0∞} (h0 : n ≠ 0) (ht : n ≠ ⊤) : n / n = 1 :=
  ENNReal.div_self h0 ht

private lemma ennreal_eq_of_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma fin2_univ_inf'_eq (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

private lemma uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformPMF, PMF.ofFintype_apply]

private noncomputable def fin2PMF (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then p0 else p1) <| by
    simpa [Fin.sum_univ_two] using h

@[simp]
private lemma fin2PMF_apply_zero (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) : fin2PMF p0 p1 h 0 = p0 := by
  simp [fin2PMF]

@[simp]
private lemma fin2PMF_apply_one (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) : fin2PMF p0 p1 h 1 = p1 := by
  simp [fin2PMF]

/-- Markov transition kernel of the binary noise process `w_t`:
`P(0 | 0) = 9/10`, `P(1 | 0) = 1/10`, `P(0 | 1) = 4/10`, `P(1 | 1) = 6/10`. -/
noncomputable def machineNoisePMF (w : Fin 2) : PMF (Fin 2) :=
  if w = 0 then
    fin2PMF (9 / 10) (1 / 10) <| by
      rw [← ENNReal.add_div]
      norm_num
      exact ennreal_div_self_of_ne (by norm_num) (by norm_num)
  else
    fin2PMF (4 / 10) (6 / 10) <| by
      rw [← ENNReal.add_div]
      norm_num
      exact ennreal_div_self_of_ne (by norm_num) (by norm_num)

theorem machineNoisePMF_apply (w w' : Fin 2) :
    machineNoisePMF w w' =
      if w = 0 then (if w' = 0 then 9 / 10 else 1 / 10)
      else (if w' = 0 then 4 / 10 else 6 / 10) := by
  fin_cases w <;> fin_cases w' <;> simp [machineNoisePMF]

@[simp, grind =]
theorem machineNoisePMF_zero_zero : machineNoisePMF 0 0 = 9 / 10 := by simp [machineNoisePMF]

@[simp, grind =]
theorem machineNoisePMF_zero_one : machineNoisePMF 0 1 = 1 / 10 := by simp [machineNoisePMF]

@[simp, grind =]
theorem machineNoisePMF_one_zero : machineNoisePMF 1 0 = 4 / 10 := by simp [machineNoisePMF]

@[simp, grind =]
theorem machineNoisePMF_one_one : machineNoisePMF 1 1 = 6 / 10 := by simp [machineNoisePMF]

/-- Controlled state transition `x_{k+1} = f(x_k, u_k, w_k)` for the machine replacement model.
Here `0` denotes broken / no repair / no noise and `1` denotes working / repair / noise. -/
def machineNextState (x u w : Fin 2) : Fin 2 :=
  if w = 1 then 0 else if x = 0 ∧ u = 0 then 0 else 1

theorem machineNextState_def (x u w : Fin 2) :
    machineNextState x u w = if w = 1 then 0 else if x = 0 ∧ u = 0 then 0 else 1 := by
  rw [machineNextState]

@[simp, grind =]
theorem machineNextState_apply (x u w : Fin 2) :
    machineNextState x u w = if w = 1 then 0 else if x = 0 ∧ u = 0 then 0 else 1 := by
  rw [machineNextState]

/-- One-stage cost function `c(x, u)` with repair cost `R` and breakdown cost `E`. -/
def machineCost (R E : ℝ) (x u : Fin 2) : ℝ :=
  if x = 0 then (if u = 1 then R + E else E) else (if u = 1 then R else 0)

theorem machineCost_def (R E : ℝ) (x u : Fin 2) :
    machineCost R E x u =
      if x = 0 then (if u = 1 then R + E else E) else (if u = 1 then R else 0) := by
  rw [machineCost]

@[simp, grind =]
theorem machineCost_zero_one (R E : ℝ) : machineCost R E 0 1 = R + E := by simp [machineCost]

@[simp, grind =]
theorem machineCost_zero_zero (R E : ℝ) : machineCost R E 0 0 = E := by simp [machineCost]

@[simp, grind =]
theorem machineCost_one_zero (R E : ℝ) : machineCost R E 1 0 = 0 := by simp [machineCost]

@[simp, grind =]
theorem machineCost_one_one (R E : ℝ) : machineCost R E 1 1 = R := by simp [machineCost]

/-- Uniform exploration policy assigning probability `1/2` to each action in `Fin 2`. -/
noncomputable def machineUniformPolicy : PMF (Fin 2) :=
  uniformPMF (Fin 2)

@[simp, grind =]
theorem machineUniformPolicy_apply (u : Fin 2) : machineUniformPolicy u = (2 : ℝ≥0∞)⁻¹ := by
  simp [machineUniformPolicy, uniformPMF_apply]

/-- Joint Markov transition kernel for `(x_t, w_t)` under the uniform exploration policy
`machineUniformPolicy`: given `(x, w)`, draw `u ~ machineUniformPolicy` and
`w' ~ machineNoisePMF w`, then transition to `(machineNextState x u w, w')`. -/
noncomputable def machineJointKernel (s : Fin 2 × Fin 2) : PMF (Fin 2 × Fin 2) :=
  machineUniformPolicy.bind fun u ↦
    (machineNoisePMF s.2).map fun w' ↦ (machineNextState s.1 u s.2, w')

theorem machineJointKernel_def (s : Fin 2 × Fin 2) :
    machineJointKernel s =
      machineUniformPolicy.bind fun u ↦
        (machineNoisePMF s.2).map fun w' ↦ (machineNextState s.1 u s.2, w') := by
  rw [machineJointKernel]

/-- Explicit evaluation of `machineJointKernel` at any pair of states. -/
theorem machineJointKernel_apply (s t : Fin 2 × Fin 2) :
    machineJointKernel s t =
      ∑ u : Fin 2,
        (2 : ℝ≥0∞)⁻¹ *
          (if t.1 = machineNextState s.1 u s.2 then machineNoisePMF s.2 t.2 else 0) := by
  rw [machineJointKernel, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [machineUniformPolicy_apply, PMF.map_apply, tsum_fintype]
  congr 1
  rw [Finset.sum_eq_single t.2]
  · by_cases h : t.1 = machineNextState s.1 u s.2 <;> simp [Prod.ext_iff, h]
  · intro w' _ hw'
    simp [Prod.ext_iff, Ne.symm hw']
  · intro h
    exact absurd (Finset.mem_univ t.2) h

private lemma machineJointKernel_eval_aux (x w : Fin 2) (t : Fin 2 × Fin 2)
    (rhs : ℝ≥0∞) (hrhs : rhs ≠ ⊤)
    (hreal :
      (∑ u : Fin 2,
        (2 : ℝ≥0∞)⁻¹ *
          (if t.1 = machineNextState x u w then machineNoisePMF w t.2 else 0)).toReal =
        rhs.toReal) :
    machineJointKernel (x, w) t = rhs := by
  rw [machineJointKernel_apply]
  refine ennreal_eq_of_toReal_eq ?_ hrhs hreal
  refine ENNReal.sum_ne_top.mpr fun u _ ↦ ENNReal.mul_ne_top (by simp) ?_
  split_ifs
  · exact (machineNoisePMF w).apply_ne_top t.2
  · simp

private lemma machineJointKernel_eval_00 (t : Fin 2 × Fin 2) :
    machineJointKernel (0, 0) t =
      if t = (0, 0) then 9 / 20
      else if t = (0, 1) then 1 / 20
      else if t = (1, 0) then 9 / 20
      else 1 / 20 := by
  rcases t with ⟨x', w'⟩
  fin_cases x' <;> fin_cases w' <;>
    refine machineJointKernel_eval_aux 0 0 _ _ (by simp [ENNReal.div_eq_top]) ?_ <;>
    (simp [Fin.sum_univ_two, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]; norm_num)

private lemma machineJointKernel_eval_01 (t : Fin 2 × Fin 2) :
    machineJointKernel (0, 1) t =
      if t = (0, 0) then 4 / 10 else if t = (0, 1) then 6 / 10 else 0 := by
  rcases t with ⟨x', w'⟩
  fin_cases x' <;> fin_cases w' <;>
    refine machineJointKernel_eval_aux 0 1 _ _ (by simp [ENNReal.div_eq_top]) ?_ <;>
    simp [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

private lemma machineJointKernel_eval_10 (t : Fin 2 × Fin 2) :
    machineJointKernel (1, 0) t =
      if t = (1, 0) then 9 / 10 else if t = (1, 1) then 1 / 10 else 0 := by
  rcases t with ⟨x', w'⟩
  fin_cases x' <;> fin_cases w' <;>
    refine machineJointKernel_eval_aux 1 0 _ _ (by simp [ENNReal.div_eq_top]) ?_ <;>
    simp [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

private lemma machineJointKernel_eval_11 (t : Fin 2 × Fin 2) :
    machineJointKernel (1, 1) t =
      if t = (0, 0) then 4 / 10 else if t = (0, 1) then 6 / 10 else 0 := by
  rcases t with ⟨x', w'⟩
  fin_cases x' <;> fin_cases w' <;>
    refine machineJointKernel_eval_aux 1 1 _ _ (by simp [ENNReal.div_eq_top]) ?_ <;>
    simp [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- Exact stationary distribution of `machineJointKernel` on `Fin 2 × Fin 2`:
`(0, 0) ↦ 8/55`, `(0, 1) ↦ 7/55`, `(1, 0) ↦ 36/55`, `(1, 1) ↦ 4/55`. -/
noncomputable def machineJointStationary : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun s : Fin 2 × Fin 2 ↦
      if s = (0, 0) then 8 / 55
      else if s = (0, 1) then 7 / 55
      else if s = (1, 0) then 36 / 55
      else 4 / 55) <| by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    apply ennreal_eq_of_toReal_eq
    · simp [ENNReal.add_eq_top, ENNReal.div_eq_top]
    · simp
    · simp [ENNReal.toReal_add, ENNReal.div_eq_top, ENNReal.add_eq_top, ENNReal.toReal_div]
      norm_num

theorem machineJointStationary_def (s : Fin 2 × Fin 2) :
    machineJointStationary s =
      if s = (0, 0) then 8 / 55
      else if s = (0, 1) then 7 / 55
      else if s = (1, 0) then 36 / 55
      else 4 / 55 := by
  rw [machineJointStationary, PMF.ofFintype_apply]

@[simp, grind =]
theorem machineJointStationary_00 : machineJointStationary (0, 0) = 8 / 55 := by
  simp [machineJointStationary_def]

@[simp, grind =]
theorem machineJointStationary_01 : machineJointStationary (0, 1) = 7 / 55 := by
  simp [machineJointStationary_def]

@[simp, grind =]
theorem machineJointStationary_10 : machineJointStationary (1, 0) = 36 / 55 := by
  simp [machineJointStationary_def]

@[simp, grind =]
theorem machineJointStationary_11 : machineJointStationary (1, 1) = 4 / 55 := by
  simp [machineJointStationary_def]

/-- The stationary distribution `machineJointStationary` is strictly positive on every state. -/
theorem machineJointStationary_pos (s : Fin 2 × Fin 2) : 0 < machineJointStationary s := by
  rcases s with ⟨x, w⟩
  fin_cases x <;> fin_cases w <;> simp

/-- `machineJointStationary` is invariant under `machineJointKernel`. -/
theorem machineJointStationary_bind :
    machineJointStationary.bind machineJointKernel = machineJointStationary := by
  ext ⟨x', w'⟩
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases x' <;> fin_cases w' <;>
    (simp only [machineJointKernel_eval_00, machineJointKernel_eval_01, machineJointKernel_eval_10,
       machineJointKernel_eval_11, machineJointStationary_00, machineJointStationary_01,
       machineJointStationary_10, machineJointStationary_11]
     apply ennreal_eq_of_toReal_eq
     · simp [ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.div_eq_top]
     · simp [ENNReal.div_eq_top]
     · norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.add_eq_top,
         ENNReal.mul_eq_top, ENNReal.div_eq_top])

private lemma joint_balance_toReal (μ : PMF (Fin 2 × Fin 2))
    (hμ : μ.bind machineJointKernel = μ) (t : Fin 2 × Fin 2) :
    (μ (0, 0)).toReal * (machineJointKernel (0, 0) t).toReal +
      (μ (0, 1)).toReal * (machineJointKernel (0, 1) t).toReal +
      (μ (1, 0)).toReal * (machineJointKernel (1, 0) t).toReal +
      (μ (1, 1)).toReal * (machineJointKernel (1, 1) t).toReal = (μ t).toReal := by
  have hne : ∀ s : Fin 2 × Fin 2, μ s ≠ ⊤ := fun s ↦ μ.apply_ne_top s
  have hkt : ∀ s : Fin 2 × Fin 2, machineJointKernel s t ≠ ⊤ :=
    fun s ↦ (machineJointKernel s).apply_ne_top t
  have hmul : ∀ s : Fin 2 × Fin 2, μ s * machineJointKernel s t ≠ ⊤ :=
    fun s ↦ ENNReal.mul_ne_top (hne s) (hkt s)
  have ht := congrArg ENNReal.toReal (DFunLike.congr_fun hμ t)
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type] at ht
  simp only [Fin.sum_univ_two] at ht
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hmul (0, 0), hmul (0, 1)⟩)
      (ENNReal.add_ne_top.mpr ⟨hmul (1, 0), hmul (1, 1)⟩),
    ENNReal.toReal_add (hmul (0, 0)) (hmul (0, 1)),
    ENNReal.toReal_add (hmul (1, 0)) (hmul (1, 1)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at ht
  linarith

/-- `machineJointStationary` is the unique stationary distribution of `machineJointKernel`. -/
theorem machineJointStationary_unique (μ : PMF (Fin 2 × Fin 2))
    (hμ : μ.bind machineJointKernel = μ) : μ = machineJointStationary := by
  have hne : ∀ s : Fin 2 × Fin 2, μ s ≠ ⊤ := fun s ↦ μ.apply_ne_top s
  set p00 : ℝ := (μ (0, 0)).toReal
  set p01 : ℝ := (μ (0, 1)).toReal
  set p10 : ℝ := (μ (1, 0)).toReal
  set p11 : ℝ := (μ (1, 1)).toReal
  have hsum_enn : μ (0, 0) + μ (0, 1) + μ (1, 0) + μ (1, 1) = 1 := by
    have h := μ.tsum_coe
    rw [tsum_fintype, Fintype.sum_prod_type] at h
    simpa [Fin.sum_univ_two, add_assoc] using h
  have hsum : p00 + p01 + p10 + p11 = 1 := by
    have h := congrArg ENNReal.toReal hsum_enn
    simp only [ENNReal.toReal_add (hne _) (hne _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) (hne _),
      ENNReal.toReal_add
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩, hne _⟩) (hne _),
      ENNReal.toReal_one] at h
    exact h
  have heq00 : p00 * (9 / 20) + p01 * (4 / 10) + p11 * (4 / 10) = p00 := by
    have h := joint_balance_toReal μ hμ (0, 0)
    rw [machineJointKernel_eval_00, machineJointKernel_eval_01, machineJointKernel_eval_10,
      machineJointKernel_eval_11] at h
    norm_num [ENNReal.toReal_div] at h
    linarith
  have heq10 : p00 * (9 / 20) + p10 * (9 / 10) = p10 := by
    have h := joint_balance_toReal μ hμ (1, 0)
    rw [machineJointKernel_eval_00, machineJointKernel_eval_01, machineJointKernel_eval_10,
      machineJointKernel_eval_11] at h
    norm_num [ENNReal.toReal_div] at h
    linarith
  have heq11 : p00 * (1 / 20) + p10 * (1 / 10) = p11 := by
    have h := joint_balance_toReal μ hμ (1, 1)
    rw [machineJointKernel_eval_00, machineJointKernel_eval_01, machineJointKernel_eval_10,
      machineJointKernel_eval_11] at h
    norm_num [ENNReal.toReal_div] at h
    linarith
  have hp00 : p00 = 8 / 55 := by linarith
  have hp01 : p01 = 7 / 55 := by linarith
  have hp10 : p10 = 36 / 55 := by linarith
  have hp11 : p11 = 4 / 55 := by linarith
  ext ⟨x, w⟩
  fin_cases x <;> fin_cases w
  · change μ (0, 0) = machineJointStationary (0, 0)
    rw [machineJointStationary_00, ← ENNReal.ofReal_toReal (hne (0, 0))]
    change ENNReal.ofReal p00 = 8 / 55
    rw [hp00]; norm_num [ENNReal.ofReal_div_of_pos]
  · change μ (0, 1) = machineJointStationary (0, 1)
    rw [machineJointStationary_01, ← ENNReal.ofReal_toReal (hne (0, 1))]
    change ENNReal.ofReal p01 = 7 / 55
    rw [hp01]; norm_num [ENNReal.ofReal_div_of_pos]
  · change μ (1, 0) = machineJointStationary (1, 0)
    rw [machineJointStationary_10, ← ENNReal.ofReal_toReal (hne (1, 0))]
    change ENNReal.ofReal p10 = 36 / 55
    rw [hp10]; norm_num [ENNReal.ofReal_div_of_pos]
  · change μ (1, 1) = machineJointStationary (1, 1)
    rw [machineJointStationary_11, ← ENNReal.ofReal_toReal (hne (1, 1))]
    change ENNReal.ofReal p11 = 4 / 55
    rw [hp11]; norm_num [ENNReal.ofReal_div_of_pos]

/-- Induced limit MDP transition kernel `P*(· | x, u)` obtained by conditioning
`machineJointStationary` on `x_t = x` and propagating through `machineNextState`. -/
noncomputable def machineLimitKernel (x u : Fin 2) : PMF (Fin 2) :=
  if x = 0 then
    if u = 0 then
      fin2PMF 1 0 (by simp)
    else
      fin2PMF (7 / 15) (8 / 15) <| by
        rw [← ENNReal.add_div]
        norm_num
        exact ennreal_div_self_of_ne (by norm_num) (by norm_num)
  else
    fin2PMF (1 / 10) (9 / 10) <| by
      rw [← ENNReal.add_div]
      norm_num
      exact ennreal_div_self_of_ne (by norm_num) (by norm_num)

theorem machineLimitKernel_apply (x u x' : Fin 2) :
    machineLimitKernel x u x' =
      if x = 0 then
        if u = 0 then (if x' = 0 then 1 else 0)
        else (if x' = 0 then 7 / 15 else 8 / 15)
      else
        if x' = 0 then 1 / 10 else 9 / 10 := by
  fin_cases x <;> fin_cases u <;> fin_cases x' <;> simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_00_0 : machineLimitKernel 0 0 0 = 1 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_00_1 : machineLimitKernel 0 0 1 = 0 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_01_0 : machineLimitKernel 0 1 0 = 7 / 15 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_01_1 : machineLimitKernel 0 1 1 = 8 / 15 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_10_0 : machineLimitKernel 1 0 0 = 1 / 10 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_10_1 : machineLimitKernel 1 0 1 = 9 / 10 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_11_0 : machineLimitKernel 1 1 0 = 1 / 10 := by simp [machineLimitKernel]

@[simp, grind =]
theorem machineLimitKernel_11_1 : machineLimitKernel 1 1 1 = 9 / 10 := by simp [machineLimitKernel]

/-- `machineLimitKernel` agrees with the exact conditional probability formula
`P*(s₁ | s, u) = (∑ w, 1_{s₁ = f(s, u, w)} π(s, w)) / (∑ w, π(s, w))`. -/
theorem machineLimitKernel_eq_stationary_cond (x u x' : Fin 2) :
    machineLimitKernel x u x' =
      (∑ w : Fin 2, if x' = machineNextState x u w then machineJointStationary (x, w) else 0) /
        (∑ w : Fin 2, machineJointStationary (x, w)) := by
  have hsum_ne : ∀ s : Fin 2, (∑ w : Fin 2, machineJointStationary (s, w)) ≠ 0 := by
    intro s
    fin_cases s <;> simp [Fin.sum_univ_two, ENNReal.div_eq_zero_iff]
  fin_cases x <;> fin_cases u <;> fin_cases x'
  case «0».«0».«1» =>
    simp [Fin.sum_univ_two]
  all_goals
    refine ennreal_eq_of_toReal_eq (by simp [ENNReal.div_eq_top])
      (ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun w _ ↦ by
        split_ifs <;> simp [machineJointStationary.apply_ne_top]) (hsum_ne _)) ?_
    rw [ENNReal.toReal_div]
    simp [Fin.sum_univ_two, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.div_eq_top]
    norm_num

/-- Exact rational Bellman fixed point `Q*` for the induced limit MDP with
`β = 7/10`, `R = 1`, `E = 3/2`. -/
noncomputable def machineLimitQStar (x u : Fin 2) : ℝ :=
  if x = 0 then (if u = 0 then 982 / 223 else 925 / 223)
  else (if u = 0 then 175 / 223 else 398 / 223)

theorem machineLimitQStar_def (x u : Fin 2) :
    machineLimitQStar x u =
      if x = 0 then (if u = 0 then 982 / 223 else 925 / 223)
      else (if u = 0 then 175 / 223 else 398 / 223) := by
  rw [machineLimitQStar]

@[simp, grind =]
theorem machineLimitQStar_00 : machineLimitQStar 0 0 = 982 / 223 := by simp [machineLimitQStar]

@[simp, grind =]
theorem machineLimitQStar_01 : machineLimitQStar 0 1 = 925 / 223 := by simp [machineLimitQStar]

@[simp, grind =]
theorem machineLimitQStar_10 : machineLimitQStar 1 0 = 175 / 223 := by simp [machineLimitQStar]

@[simp, grind =]
theorem machineLimitQStar_11 : machineLimitQStar 1 1 = 398 / 223 := by simp [machineLimitQStar]

/-- Value function `V*(x) = min_u Q*(x, u)` associated with `machineLimitQStar`. -/
noncomputable def machineLimitVStar (x : Fin 2) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ machineLimitQStar x u)

theorem machineLimitVStar_def (x : Fin 2) :
    machineLimitVStar x =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ machineLimitQStar x u) := by
  rw [machineLimitVStar]

@[simp, grind =]
theorem machineLimitVStar_zero : machineLimitVStar 0 = 925 / 223 := by
  rw [machineLimitVStar, fin2_univ_inf'_eq]
  simp only [machineLimitQStar_00, machineLimitQStar_01, min_eq_right_iff]
  norm_num

@[simp, grind =]
theorem machineLimitVStar_one : machineLimitVStar 1 = 175 / 223 := by
  rw [machineLimitVStar, fin2_univ_inf'_eq]
  simp only [machineLimitQStar_10, machineLimitQStar_11, min_eq_left_iff]
  norm_num

/-- `machineLimitQStar` satisfies the Bellman fixed-point equation for
`(machineCost 1 (3/2), machineLimitKernel, 7/10)`. -/
theorem machineLimitQStar_bellman (x u : Fin 2) :
    machineLimitQStar x u =
      machineCost 1 (3 / 2) x u +
        (7 / 10 : ℝ) *
          ∑ x' : Fin 2, (machineLimitKernel x u x').toReal * machineLimitVStar x' := by
  fin_cases x <;> fin_cases u <;>
    simp [Fin.sum_univ_two, ENNReal.toReal_div] <;>
    norm_num

/-- Stationary policy `γ₁` learned from `s_t = x_t`: repair if and only if broken (`γ₁(0) = 1`,
`γ₁(1) = 0`). -/
def machinePolicyOne (x : Fin 2) : Fin 2 :=
  if x = 0 then 1 else 0

theorem machinePolicyOne_def (x : Fin 2) :
    machinePolicyOne x = if x = 0 then 1 else 0 := by
  rw [machinePolicyOne]

@[simp, grind =]
theorem machinePolicyOne_zero : machinePolicyOne 0 = 1 := by simp [machinePolicyOne]

@[simp, grind =]
theorem machinePolicyOne_one : machinePolicyOne 1 = 0 := by simp [machinePolicyOne]

/-- `machinePolicyOne` is the unique greedy policy minimizing `machineLimitQStar x ·` at every
state `x ∈ Fin 2`. -/
theorem machineLimitQStar_unique_greedy (x u : Fin 2) :
    machineLimitQStar x u = machineLimitVStar x ↔ u = machinePolicyOne x := by
  fin_cases x <;> fin_cases u <;> simp

/-- Joint probability `P(x₀, x₁, u₁, x₂)` under uniform exploration starting from
`machineJointStationary` (with `u₀, u₁ ~ machineUniformPolicy` independently). -/
noncomputable def machineTwoStepProb (x0 x1 u1 x2 : Fin 2) : ℝ≥0∞ :=
  ∑ w0 : Fin 2, ∑ u0 : Fin 2, ∑ w1 : Fin 2,
    if x1 = machineNextState x0 u0 w0 ∧ x2 = machineNextState x1 u1 w1 then
      machineJointStationary (x0, w0) * (2 : ℝ≥0∞)⁻¹ * machineNoisePMF w0 w1 * (2 : ℝ≥0∞)⁻¹
    else 0

theorem machineTwoStepProb_def (x0 x1 u1 x2 : Fin 2) :
    machineTwoStepProb x0 x1 u1 x2 =
      ∑ w0 : Fin 2, ∑ u0 : Fin 2, ∑ w1 : Fin 2,
        if x1 = machineNextState x0 u0 w0 ∧ x2 = machineNextState x1 u1 w1 then
          machineJointStationary (x0, w0) * (2 : ℝ≥0∞)⁻¹ * machineNoisePMF w0 w1 * (2 : ℝ≥0∞)⁻¹
        else 0 := by
  rw [machineTwoStepProb]

/-- Conditional transition probability `P(x₂ = x₂' | x₁, u₁, x₀)` under uniform exploration
starting from `machineJointStationary`. -/
noncomputable def machineCondNextProb (x0 x1 u1 x2 : Fin 2) : ℝ≥0∞ :=
  machineTwoStepProb x0 x1 u1 x2 / ∑ y : Fin 2, machineTwoStepProb x0 x1 u1 y

theorem machineCondNextProb_def (x0 x1 u1 x2 : Fin 2) :
    machineCondNextProb x0 x1 u1 x2 =
      machineTwoStepProb x0 x1 u1 x2 / ∑ y : Fin 2, machineTwoStepProb x0 x1 u1 y := by
  rw [machineCondNextProb]

private lemma machineTwoStepProb_eval_aux (x0 x1 u1 x2 : Fin 2) (rhs : ℝ≥0∞) (hrhs : rhs ≠ ⊤)
    (hreal : (machineTwoStepProb x0 x1 u1 x2).toReal = rhs.toReal) :
    machineTwoStepProb x0 x1 u1 x2 = rhs := by
  refine ennreal_eq_of_toReal_eq ?_ hrhs hreal
  refine ENNReal.sum_ne_top.mpr fun w0 _ ↦ ENNReal.sum_ne_top.mpr fun u0 _ ↦
    ENNReal.sum_ne_top.mpr fun w1 _ ↦ ?_
  split_ifs
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (machineJointStationary.apply_ne_top _) (by simp))
      ((machineNoisePMF w0).apply_ne_top _)) (by simp)
  · simp

private lemma machineTwoStepProb_0_0_1_1 : machineTwoStepProb 0 0 1 1 = 16 / 275 := by
  refine machineTwoStepProb_eval_aux 0 0 1 1 _ (by simp [ENNReal.div_eq_top]) ?_
  rw [machineTwoStepProb]
  simp [Fin.sum_univ_two, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_inv, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.div_eq_top]
  norm_num

private lemma machineTwoStepProb_0_0_1_0 : machineTwoStepProb 0 0 1 0 = 23 / 550 := by
  refine machineTwoStepProb_eval_aux 0 0 1 0 _ (by simp [ENNReal.div_eq_top]) ?_
  rw [machineTwoStepProb]
  simp [Fin.sum_univ_two, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_inv, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.div_eq_top]
  norm_num

private lemma machineTwoStepProb_1_0_1_1 : machineTwoStepProb 1 0 1 1 = 4 / 275 := by
  refine machineTwoStepProb_eval_aux 1 0 1 1 _ (by simp [ENNReal.div_eq_top]) ?_
  rw [machineTwoStepProb]
  simp [Fin.sum_univ_two, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  norm_num

private lemma machineTwoStepProb_1_0_1_0 : machineTwoStepProb 1 0 1 0 = 6 / 275 := by
  refine machineTwoStepProb_eval_aux 1 0 1 0 _ (by simp [ENNReal.div_eq_top]) ?_
  rw [machineTwoStepProb]
  simp [Fin.sum_univ_two, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  norm_num

/-- Exact value `P(x₂ = 1 | x₁ = 0, u₁ = 1, x₀ = 0) = 32/55`. -/
theorem machineCondNextProb_0_0_1_1 : machineCondNextProb 0 0 1 1 = 32 / 55 := by
  rw [machineCondNextProb, Fin.sum_univ_two, machineTwoStepProb_0_0_1_0,
    machineTwoStepProb_0_0_1_1]
  apply ennreal_eq_of_toReal_eq
  · simp [ENNReal.div_eq_top, ENNReal.add_eq_top]
  · simp [ENNReal.div_eq_top]
  · norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.div_eq_top]

/-- Exact value `P(x₂ = 1 | x₁ = 0, u₁ = 1, x₀ = 1) = 2/5`. -/
theorem machineCondNextProb_1_0_1_1 : machineCondNextProb 1 0 1 1 = 2 / 5 := by
  rw [machineCondNextProb, Fin.sum_univ_two, machineTwoStepProb_1_0_1_0,
    machineTwoStepProb_1_0_1_1]
  apply ennreal_eq_of_toReal_eq
  · simp [ENNReal.div_eq_top, ENNReal.add_eq_top]
  · simp [ENNReal.div_eq_top]
  · norm_num [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.div_eq_top]

/-- The state process `x_t` is genuinely non-Markovian under uniform exploration:
`P(x₂ = 1 | x₁ = 0, u₁ = 1, x₀ = 1) ≠ P(x₂ = 1 | x₁ = 0, u₁ = 1, x₀ = 0)`. -/
theorem machine_nonMarkovian :
    machineCondNextProb 1 0 1 1 ≠ machineCondNextProb 0 0 1 1 := by
  rw [machineCondNextProb_1_0_1_1, machineCondNextProb_0_0_1_1]
  intro h
  have hr := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_div] at hr

/-- One-step history policy `γ₂(x_t, x_{t-1})`: repair iff `(x_t, x_{t-1}) = (0, 0)`. -/
def machinePolicyTwo (x xPrev : Fin 2) : Fin 2 :=
  if x = 0 ∧ xPrev = 0 then 1 else 0

theorem machinePolicyTwo_def (x xPrev : Fin 2) :
    machinePolicyTwo x xPrev = if x = 0 ∧ xPrev = 0 then 1 else 0 := by
  rw [machinePolicyTwo]

@[simp, grind =]
theorem machinePolicyTwo_apply (x xPrev : Fin 2) :
    machinePolicyTwo x xPrev = if x = 0 ∧ xPrev = 0 then 1 else 0 := by
  rw [machinePolicyTwo]

/-- Exact discounted value function `J^{γ₁}(x, w)` of `machinePolicyOne` under the true
`(x_t, w_t)` dynamics with `β = 7/10`, `R = 1`, `E = 3/2`. -/
noncomputable def machineValueOne (x w : Fin 2) : ℝ :=
  if x = 0 then (if w = 0 then 122 / 39 else 227 / 39)
  else (if w = 0 then 49 / 78 else 259 / 78)

theorem machineValueOne_def (x w : Fin 2) :
    machineValueOne x w =
      if x = 0 then (if w = 0 then 122 / 39 else 227 / 39)
      else (if w = 0 then 49 / 78 else 259 / 78) := by
  rw [machineValueOne]

@[simp, grind =]
theorem machineValueOne_00 : machineValueOne 0 0 = 122 / 39 := by simp [machineValueOne]

@[simp, grind =]
theorem machineValueOne_01 : machineValueOne 0 1 = 227 / 39 := by simp [machineValueOne]

@[simp, grind =]
theorem machineValueOne_10 : machineValueOne 1 0 = 49 / 78 := by simp [machineValueOne]

@[simp, grind =]
theorem machineValueOne_11 : machineValueOne 1 1 = 259 / 78 := by simp [machineValueOne]

/-- `machineValueOne` satisfies the exact policy-evaluation Bellman equation for `γ₁` under the
true `(x_t, w_t)` dynamics. -/
theorem machineValueOne_bellman (x w : Fin 2) :
    machineValueOne x w =
      machineCost 1 (3 / 2) x (machinePolicyOne x) +
        (7 / 10 : ℝ) * ∑ w' : Fin 2,
          (machineNoisePMF w w').toReal *
            machineValueOne (machineNextState x (machinePolicyOne x) w) w' := by
  fin_cases x <;> fin_cases w <;>
    simp [Fin.sum_univ_two, ENNReal.toReal_div] <;>
    norm_num

/-- Exact discounted value function `J^{γ₂}(x, x_{prev}, w)` of `machinePolicyTwo` under the
true `(x_t, x_{t-1}, w_t)` dynamics with `β = 7/10`, `R = 1`, `E = 3/2`. -/
noncomputable def machineValueTwo (x xPrev w : Fin 2) : ℝ :=
  if x = 0 then
    if xPrev = 0 then
      (if w = 0 then 306715 / 99411 else 576565 / 99411)
    else
      (if w = 0 then 765413 / 198822 else 477154 / 99411)
  else
    (if w = 0 then 116375 / 198822 else 615125 / 198822)

theorem machineValueTwo_def (x xPrev w : Fin 2) :
    machineValueTwo x xPrev w =
      if x = 0 then
        if xPrev = 0 then
          (if w = 0 then 306715 / 99411 else 576565 / 99411)
        else
          (if w = 0 then 765413 / 198822 else 477154 / 99411)
      else
        (if w = 0 then 116375 / 198822 else 615125 / 198822) := by
  rw [machineValueTwo]

@[simp, grind =]
theorem machineValueTwo_000 : machineValueTwo 0 0 0 = 306715 / 99411 := by simp [machineValueTwo]

@[simp, grind =]
theorem machineValueTwo_001 : machineValueTwo 0 0 1 = 576565 / 99411 := by simp [machineValueTwo]

@[simp, grind =]
theorem machineValueTwo_010 : machineValueTwo 0 1 0 = 765413 / 198822 := by simp [machineValueTwo]

@[simp, grind =]
theorem machineValueTwo_011 : machineValueTwo 0 1 1 = 477154 / 99411 := by simp [machineValueTwo]

@[simp, grind =]
theorem machineValueTwo_1_0 (xPrev : Fin 2) : machineValueTwo 1 xPrev 0 = 116375 / 198822 := by
  simp [machineValueTwo]

@[simp, grind =]
theorem machineValueTwo_1_1 (xPrev : Fin 2) : machineValueTwo 1 xPrev 1 = 615125 / 198822 := by
  simp [machineValueTwo]

/-- `machineValueTwo` satisfies the exact policy-evaluation Bellman equation for `γ₂` under the
true `(x_t, x_{t-1}, w_t)` dynamics. -/
theorem machineValueTwo_bellman (x xPrev w : Fin 2) :
    machineValueTwo x xPrev w =
      machineCost 1 (3 / 2) x (machinePolicyTwo x xPrev) +
        (7 / 10 : ℝ) * ∑ w' : Fin 2,
          (machineNoisePMF w w').toReal *
            machineValueTwo (machineNextState x (machinePolicyTwo x xPrev) w) x w' := by
  fin_cases x <;> fin_cases xPrev <;> fin_cases w <;>
    simp [Fin.sum_univ_two, ENNReal.toReal_div] <;>
    norm_num

/-- Stationary distribution of the augmented triple `(x_t, x_{t-1}, w_t)` induced by one step
of uniform exploration starting from `(x_{t-1}, w_{t-1}) ~ machineJointStationary`. -/
noncomputable def machineAugStationary : PMF (Fin 2 × Fin 2 × Fin 2) :=
  machineJointStationary.bind fun s ↦
    machineUniformPolicy.bind fun u ↦
      (machineNoisePMF s.2).map fun w' ↦ (machineNextState s.1 u s.2, s.1, w')

theorem machineAugStationary_def :
    machineAugStationary =
      machineJointStationary.bind fun s ↦
        machineUniformPolicy.bind fun u ↦
          (machineNoisePMF s.2).map fun w' ↦ (machineNextState s.1 u s.2, s.1, w') := by
  rw [machineAugStationary]

private lemma map_triple_apply_of_ne {x xPrev w x0 x1 : Fin 2} (p : PMF (Fin 2))
    (hx : x0 ≠ xPrev) :
    (p.map fun w' ↦ (x1, x0, w')) (x, xPrev, w) = 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_eq_zero fun w' _ ↦ by simp [Prod.ext_iff, Ne.symm hx]

/-- Explicit point-mass evaluation of `machineAugStationary`. -/
theorem machineAugStationary_apply (x xPrev w : Fin 2) :
    machineAugStationary (x, xPrev, w) =
      ∑ wPrev : Fin 2, ∑ u : Fin 2,
        if x = machineNextState xPrev u wPrev then
          machineJointStationary (xPrev, wPrev) * (2 : ℝ≥0∞)⁻¹ * machineNoisePMF wPrev w
        else 0 := by
  rw [machineAugStationary, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single xPrev]
  · refine Finset.sum_congr rfl fun wPrev _ ↦ ?_
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [machineUniformPolicy_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single w]
    · by_cases h : x = machineNextState xPrev u wPrev
      · simp [h, mul_assoc]
      · simp [mul_assoc]
    · intro w' _ hw'
      simp [Prod.ext_iff, Ne.symm hw']
    · intro h
      exact absurd (Finset.mem_univ w) h
  · intro x0 _ hx0
    refine Finset.sum_eq_zero fun w0 _ ↦ ?_
    rw [PMF.bind_apply, tsum_fintype]
    have hz : ∑ u : Fin 2,
        machineUniformPolicy u *
          ((machineNoisePMF w0).map fun w' ↦ (machineNextState x0 u w0, x0, w'))
            (x, xPrev, w) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [map_triple_apply_of_ne _ hx0, mul_zero]
    rw [hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ xPrev) h

/-- Expected discounted cost of `γ₁` averaged over `machineJointStationary`. -/
noncomputable def machineExpectedCostOne : ℝ :=
  ∑ s : Fin 2 × Fin 2, (machineJointStationary s).toReal * machineValueOne s.1 s.2

theorem machineExpectedCostOne_def :
    machineExpectedCostOne =
      ∑ s : Fin 2 × Fin 2, (machineJointStationary s).toReal * machineValueOne s.1 s.2 := by
  rw [machineExpectedCostOne]

/-- Expected discounted cost of `γ₂` averaged over `machineAugStationary`. -/
noncomputable def machineExpectedCostTwo : ℝ :=
  ∑ s : Fin 2 × Fin 2 × Fin 2,
    (machineAugStationary s).toReal * machineValueTwo s.1 s.2.1 s.2.2

theorem machineExpectedCostTwo_def :
    machineExpectedCostTwo =
      ∑ s : Fin 2 × Fin 2 × Fin 2,
        (machineAugStationary s).toReal * machineValueTwo s.1 s.2.1 s.2.2 := by
  rw [machineExpectedCostTwo]

/-- Exact rational value `E_π[J^{γ₁}] = 61 / 33` (`≈ 1.8485`). -/
theorem machineExpectedCostOne_eq : machineExpectedCostOne = 61 / 33 := by
  rw [machineExpectedCostOne, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, ENNReal.toReal_div]
  norm_num

private lemma machineAugStationary_toReal_eq (x xPrev w : Fin 2) :
    (machineAugStationary (x, xPrev, w)).toReal =
      if (x, xPrev, w) = (0, 0, 0) then 32 / 275
      else if (x, xPrev, w) = (0, 0, 1) then 23 / 275
      else if (x, xPrev, w) = (0, 1, 0) then 8 / 275
      else if (x, xPrev, w) = (0, 1, 1) then 12 / 275
      else if (x, xPrev, w) = (1, 0, 0) then 18 / 275
      else if (x, xPrev, w) = (1, 0, 1) then 2 / 275
      else if (x, xPrev, w) = (1, 1, 0) then 162 / 275
      else 18 / 275 := by
  fin_cases x <;> fin_cases xPrev <;> fin_cases w <;>
    (rw [machineAugStationary_apply]
     simp [Fin.sum_univ_two, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
       ENNReal.toReal_inv, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.div_eq_top]
     norm_num)

/-- Exact rational value `E_{π_aug}[J^{γ₂}] = 149195 / 84117` (`≈ 1.7737`). -/
theorem machineExpectedCostTwo_eq : machineExpectedCostTwo = 149195 / 84117 := by
  rw [machineExpectedCostTwo, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, machineAugStationary_toReal_eq,
    machineValueTwo_000, machineValueTwo_001, machineValueTwo_010, machineValueTwo_011,
    machineValueTwo_1_0, machineValueTwo_1_1]
  norm_num [Fin.isValue]

/-- Under the stationary exploration distribution, the one-step history policy `γ₂` strictly
outperforms the memoryless policy `γ₁`. -/
theorem machinePolicyTwo_strictly_better :
    machineExpectedCostTwo < machineExpectedCostOne := by
  rw [machineExpectedCostOne_eq, machineExpectedCostTwo_eq]
  norm_num

/-- Stationary distribution of `(x_t, w_t)` under `γ₁` (`(0,0) ↦ 2/25`, `(0,1) ↦ 3/25`,
`(1,0) ↦ 18/25`, `(1,1) ↦ 2/25`). -/
noncomputable def machinePolicyOneStationary : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun s : Fin 2 × Fin 2 ↦
      if s = (0, 0) then 2 / 25
      else if s = (0, 1) then 3 / 25
      else if s = (1, 0) then 18 / 25
      else 2 / 25) <| by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    apply ennreal_eq_of_toReal_eq
    · simp [ENNReal.add_eq_top, ENNReal.div_eq_top]
    · simp
    · simp [ENNReal.toReal_add, ENNReal.div_eq_top, ENNReal.add_eq_top, ENNReal.toReal_div]
      norm_num

theorem machinePolicyOneStationary_def (s : Fin 2 × Fin 2) :
    machinePolicyOneStationary s =
      if s = (0, 0) then 2 / 25
      else if s = (0, 1) then 3 / 25
      else if s = (1, 0) then 18 / 25
      else 2 / 25 := by
  rw [machinePolicyOneStationary, PMF.ofFintype_apply]

/-- Stationary distribution of `(x_t, x_{t-1}, w_t)` under `γ₁`, matching the paper's benchmark
comparison `12145 / 7647 ≈ 1.588 < 5 / 3 ≈ 1.667`. -/
noncomputable def machinePolicyOneAugStationary : PMF (Fin 2 × Fin 2 × Fin 2) :=
  machinePolicyOneStationary.bind fun s ↦
    (machineNoisePMF s.2).map fun w' ↦ (machineNextState s.1 (machinePolicyOne s.1) s.2, s.1, w')

theorem machinePolicyOneAugStationary_def :
    machinePolicyOneAugStationary =
      machinePolicyOneStationary.bind fun s ↦
        (machineNoisePMF s.2).map fun w' ↦
          (machineNextState s.1 (machinePolicyOne s.1) s.2, s.1, w') := by
  rw [machinePolicyOneAugStationary]

/-- Under `machinePolicyOneStationary`, the expected discounted cost of `γ₁` equals `5 / 3`
(`≈ 1.6667`). -/
theorem machineExpectedCostOne_under_policyOneStationary :
    ∑ s : Fin 2 × Fin 2, (machinePolicyOneStationary s).toReal * machineValueOne s.1 s.2 =
      5 / 3 := by
  rw [Fintype.sum_prod_type]
  simp [machinePolicyOneStationary_def, Fin.sum_univ_two, ENNReal.toReal_div]
  norm_num

/-- Under `machinePolicyOneAugStationary`, the expected discounted cost of `γ₂` equals
`12145 / 7647` (`≈ 1.5882`), strictly below `5 / 3` (`≈ 1.6667`). -/
theorem machineExpectedCostTwo_under_policyOneStationary :
    ∑ s : Fin 2 × Fin 2 × Fin 2,
      (machinePolicyOneAugStationary s).toReal * machineValueTwo s.1 s.2.1 s.2.2 =
      12145 / 7647 := by
  have eval_aug : ∀ x xPrev w : Fin 2,
      machinePolicyOneAugStationary (x, xPrev, w) =
        ∑ wPrev : Fin 2,
          if x = machineNextState xPrev (machinePolicyOne xPrev) wPrev then
            machinePolicyOneStationary (xPrev, wPrev) * machineNoisePMF wPrev w
          else 0 := by
    intro x xPrev w
    rw [machinePolicyOneAugStationary, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xPrev]
    · refine Finset.sum_congr rfl fun wPrev _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single w]
      · by_cases h : x = machineNextState xPrev (machinePolicyOne xPrev) wPrev <;>
          simp [Prod.ext_iff, h]
      · intro w' _ hw'
        simp [Prod.ext_iff, Ne.symm hw']
      · intro h
        exact absurd (Finset.mem_univ w) h
    · intro x0 _ hx0
      refine Finset.sum_eq_zero fun w0 _ ↦ ?_
      rw [map_triple_apply_of_ne _ hx0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ xPrev) h
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, eval_aug, machinePolicyOneStationary_def,
    ENNReal.toReal_mul, ENNReal.toReal_div]
  norm_num

end MachineReplacement

end

end Papers.arxiv_2311_00123

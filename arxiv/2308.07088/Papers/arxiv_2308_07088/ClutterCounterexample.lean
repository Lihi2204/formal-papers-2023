module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.IdealMeasurementEquivalence

/-!
# Clutter and Partial-Information `T = 2` Separation Counterexample

Formalizes the concrete two-step (`T = 2`) clutter/partial-information Bayesian sensor-control
counterexample on `EuclideanSpace ℝ (Fin 2)` from Section 7.2.1 of Hernandez, Garcia-Fernandez,
and Maskell (`arXiv:2308.07088`) under standard Lean axioms, demonstrating both strict separation
`\hat{V}_{1:2}^\star = 65/81 < 172/203 = V_{1:2}^\star` and opposite optimal first-step action
selection relative to open-loop planning.

## Main declarations

- `Papers.arxiv_2308_07088.clutterX`, `Papers.arxiv_2308_07088.clutterW`,
  `Papers.arxiv_2308_07088.clutterLik`, `Papers.arxiv_2308_07088.clutterPost`,
  `Papers.arxiv_2308_07088.clutterStepKernel`:
  two-hypothesis planar model, likelihoods, posterior mixture, and Markov kernel.
- `Papers.arxiv_2308_07088.clutter_counterexample_values`,
  `Papers.arxiv_2308_07088.clutter_counterexample_bellman_lt_openLoop`:
  exact Bellman and open-loop values (`65/81` vs `172/203`) and strict separation / action
  divergence theorems for arbitrary `[MeasurableSingletonClass]` observation and set spaces.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 6.2.1–6.2.4 & Section 7.2.1 (`lines 1436-1448`):
    `clutter_counterexample_values`, `clutter_counterexample_bellman_lt_openLoop`.

## Formalization Notes

None in this module; the Section 6.2.2 eqs. `(1184)-(1191)` discrepancy illustrated by this model
is formalized in `Papers/arxiv_2308_07088/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section ClutterCounterexample

private abbrev CeObs := Option (EuclideanSpace ℝ (Fin 2))
private abbrev CeSet := Finset (EuclideanSpace ℝ (Fin 2))

/-- Two candidate target positions `x₀ = !₂[0, 0]`, `x₁ = !₂[2, 0]` for the
clutter/partial-information counterexample. -/
noncomputable def clutterX : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[2, 0]]

/-- Uniform prior particle weights `w = ![1/2, 1/2]` for the clutter counterexample. -/
noncomputable def clutterW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Single-step observation likelihood for the `T = 2` clutter/partial-information counterexample:
action `0` is a wide noisy sensor (`5/6` vs `1/6` on `{x₀, x₁}`), while actions `1` and `2`
inspect `x₀` or `x₁` noiselessly with `P_d = 3/5`. -/
noncomputable def clutterLik (a : Fin 3) (z : Option (EuclideanSpace ℝ (Fin 2)))
    (o : Option (Fin 2)) : ℝ :=
  match o with
  | none => if z = none then 1 else 0
  | some i => if a = 0 then
      if z = some !₂[0, 0] then (if i = 0 then 5 / 6 else 1 / 6)
      else if z = some !₂[2, 0] then (if i = 0 then 1 / 6 else 5 / 6) else 0
    else if a = 1 then
      if i = 0 then (if z = none then 2 / 5 else if z = some !₂[0, 0] then 3 / 5 else 0)
      else (if z = none then 1 else 0)
    else if i = 0 then (if z = none then 1 else 0)
      else (if z = none then 2 / 5 else if z = some !₂[2, 0] then 3 / 5 else 0)

private lemma isProbDist_clutterW : IsProbDist clutterW := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [clutterW], by norm_num [clutterW]⟩

private lemma clutterX_ne01 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 0] := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0

private lemma clutterLik_nonneg (a : Fin 3) (z : CeObs) (o : Option (Fin 2)) :
    0 ≤ clutterLik a z o := by
  rcases o with _ | i
  · dsimp [clutterLik]; split_ifs <;> norm_num
  · fin_cases a <;> fin_cases i <;> dsimp [clutterLik] <;> split_ifs <;> norm_num

private lemma clutterLik_eq_zero_of_notMem (a : Fin 3) {z : CeObs}
    (hz : z ≠ none ∧ z ≠ some !₂[0, 0] ∧ z ≠ some !₂[2, 0]) (o : Option (Fin 2)) :
    clutterLik a z o = 0 := by
  rcases o with _ | i
  · simp [clutterLik, hz.1]
  · fin_cases a <;> fin_cases i <;> simp [clutterLik, hz.1, hz.2.1, hz.2.2]

private noncomputable def ceHypMeas (mO : MeasurableSpace CeObs) (a : Fin 3)
    (o : Option (Fin 2)) : Measure CeObs :=
  Measure.sum (mα := mO) fun y : Fin 3 ↦ match y with
    | 0 => ENNReal.ofReal (clutterLik a none o) • @Measure.dirac _ mO none
    | 1 => ENNReal.ofReal (clutterLik a (some !₂[0, 0]) o) • @Measure.dirac _ mO (some !₂[0, 0])
    | 2 => ENNReal.ofReal (clutterLik a (some !₂[2, 0]) o) • @Measure.dirac _ mO (some !₂[2, 0])

/-- Target-hypothesis posterior mixture for the `T = 2` clutter/partial-information
counterexample. -/
noncomputable def clutterPost (mF : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2)))) {m : ℕ}
    (z : Fin m → Option (EuclideanSpace ℝ (Fin 2))) (a : Fin m → Fin 3) :
    Measure (Finset (EuclideanSpace ℝ (Fin 2))) :=
  @hypMeasure _ _ mF (postProb 1 clutterW (fun j : Fin m ↦ clutterLik (a j) (z j))) clutterX

private noncomputable def ceStepMeasure (mO : MeasurableSpace CeObs) {k : ℕ}
    (a : Fin (k + 1) → Fin 3) (h : Fin k → CeObs) : Measure CeObs :=
  if gammaNorm 1 clutterW (fun j : Fin k ↦ clutterLik (a (Fin.castSucc j)) (h j)) = 0 then
    @Measure.dirac _ mO none
  else Measure.sum (mα := mO) fun o : Option (Fin 2) ↦
    ENNReal.ofReal (postProb 1 clutterW (fun j : Fin k ↦ clutterLik (Fin.init a j) (h j)) o) •
      ceHypMeas mO (a (Fin.last k)) o

private lemma measurable_ceStepMeasure (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) {k : ℕ} (a : Fin (k + 1) → Fin 3) :
    @Measurable _ _ (@MeasurableSpace.pi _ _ (fun _ ↦ mO)) _ (ceStepMeasure mO a) := by
  let _ := mO; let _ := instO; let pts : Finset CeObs := {none, some !₂[0, 0], some !₂[2, 0]}
  refine measurable_of_finiteToken_factor pts k fun h₁ h₂ htok ↦ ?_
  have hzero : ∀ b u o, u ∉ pts → clutterLik b u o = 0 := fun b u o hu ↦ by
    simp only [pts, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact clutterLik_eq_zero_of_notMem b ⟨hu.1, hu.2.1, hu.2.2⟩ o
  have hlik := lik_eq_of_finiteToken pts hzero (Fin.init a) htok
  simp only [ceStepMeasure]; rw [hlik, show (fun j : Fin k ↦ clutterLik (a (Fin.castSucc j))
    (h₁ j)) = fun j : Fin k ↦ clutterLik (a (Fin.castSucc j)) (h₂ j) from hlik]

/-- Causal Markov transition kernel for the `T = 2` clutter/partial-information counterexample. -/
noncomputable def clutterStepKernel (mO : MeasurableSpace (Option (EuclideanSpace ℝ (Fin 2))))
    (instO : @MeasurableSingletonClass _ mO) (k : ℕ) (a : Fin (k + 1) → Fin 3) :
    @Kernel (Fin k → Option (EuclideanSpace ℝ (Fin 2))) (Option (EuclideanSpace ℝ (Fin 2)))
      (@MeasurableSpace.pi _ _ (fun _ ↦ mO)) mO :=
  @Kernel.mk _ _ (@MeasurableSpace.pi _ _ (fun _ ↦ mO)) mO
    (ceStepMeasure mO a) (measurable_ceStepMeasure mO instO a)

private lemma isProbabilityMeasure_ceHypMeas (mO : MeasurableSpace CeObs) (a : Fin 3)
    (o : Option (Fin 2)) :
    @IsProbabilityMeasure _ mO (ceHypMeas mO a o) := by
  let _ := mO; refine ⟨?_⟩
  rw [ceHypMeas, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, Fin.sum_univ_three]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have h1 : clutterLik a none o + clutterLik a (some !₂[0, 0]) o +
      clutterLik a (some !₂[2, 0]) o = 1 := by
    rcases o with _ | i; · simp [clutterLik]
    fin_cases a <;> fin_cases i <;> simp [clutterLik, clutterX_ne01.symm] <;> norm_num
  rw [← ENNReal.ofReal_add (clutterLik_nonneg ..) (clutterLik_nonneg ..), ← ENNReal.ofReal_add
    (add_nonneg (clutterLik_nonneg ..) (clutterLik_nonneg ..)) (clutterLik_nonneg ..), h1,
    ENNReal.ofReal_one]

private lemma integrable_ceHypMeas (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (a : Fin 3) (o : Option (Fin 2)) (f : CeObs → ℝ) :
    @Integrable _ _ _ _ mO f (ceHypMeas mO a o) := by
  let _ := mO; let _ := instO; rw [ceHypMeas]
  refine integrable_sum_measure (fun y ↦ ?_) Summable.of_finite
  fin_cases y <;> exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma integral_ceHypMeas (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (a : Fin 3) (o : Option (Fin 2)) (f : CeObs → ℝ) :
    @MeasureTheory.integral _ ℝ _ _ mO (ceHypMeas mO a o) f =
      clutterLik a none o * f none + clutterLik a (some !₂[0, 0]) o * f (some !₂[0, 0]) +
        clutterLik a (some !₂[2, 0]) o * f (some !₂[2, 0]) := by
  let _ := mO; let _ := instO; rw [ceHypMeas, integral_sum_measure
    (integrable_ceHypMeas mO instO a o f), tsum_fintype, Fin.sum_univ_three]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (clutterLik_nonneg a _ o)]

/-- `clutterStepKernel` is a Markov kernel for any `[MeasurableSingletonClass mO]`. -/
lemma isMarkovKernel_clutterStepKernel (mO : MeasurableSpace (Option (EuclideanSpace ℝ (Fin 2))))
    (instO : @MeasurableSingletonClass _ mO) (k : ℕ) (a : Fin (k + 1) → Fin 3) :
    @IsMarkovKernel _ _ (@MeasurableSpace.pi _ _ (fun _ ↦ mO)) mO
      (clutterStepKernel mO instO k a) :=
  let _ := mO; IsMarkovKernel.mk fun h ↦ bayesStep_isProb zero_le_one le_rfl isProbDist_clutterW
    clutterLik clutterLik_nonneg (ceHypMeas mO) (isProbabilityMeasure_ceHypMeas mO) none a h

private lemma ce_gammaNorm_eq {m : ℕ} (z : Fin m → CeObs) (a : Fin m → Fin 3) :
    gammaNorm 1 clutterW (fun j : Fin m ↦ clutterLik (a j) (z j)) =
      ((∏ j : Fin m, clutterLik (a j) (z j) (some 0)) +
        ∏ j : Fin m, clutterLik (a j) (z j) (some 1)) / 2 := by
  rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_two]; simp [unnormPost_def, clutterW]; ring

private lemma ce_postProb_some {m : ℕ} (z : Fin m → CeObs) (a : Fin m → Fin 3) (i : Fin 2) :
    postProb 1 clutterW (fun j : Fin m ↦ clutterLik (a j) (z j)) (some i) =
      (∏ j : Fin m, clutterLik (a j) (z j) (some i)) /
        ((∏ j : Fin m, clutterLik (a j) (z j) (some 0)) +
          ∏ j : Fin m, clutterLik (a j) (z j) (some 1)) := by
  rw [postProb_def, unnormPost_def, bernoulliPrior_some, one_mul, ce_gammaNorm_eq,
    show clutterW i = 1 / 2 by fin_cases i <;> rfl]
  by_cases h0 : (∏ j : Fin m, clutterLik (a j) (z j) (some 0)) +
      ∏ j : Fin m, clutterLik (a j) (z j) (some 1) = 0 <;> [simp [h0]; field_simp [h0]]

private lemma ce_postProb_none {m : ℕ} (z : Fin m → CeObs) (a : Fin m → Fin 3) :
    postProb 1 clutterW (fun j : Fin m ↦ clutterLik (a j) (z j)) none = 0 := by
  rw [postProb_def, unnormPost_def, bernoulliPrior_none]; simp

private lemma mmsGospa_four_twoPoint_eq (mF : MeasurableSpace CeSet)
    (instF : @MeasurableSingletonClass _ mF) {p : Option (Fin 2) → ℝ} (hp : IsProbDist p)
    (hp0 : p none = 0) :
    @mmsGospa _ _ mF 4 (@hypMeasure _ _ mF p clutterX) = 4 * p (some 0) * p (some 1) := by
  let _ := mF; let _ := instF; let q := p (some 0)
  have hp1 : p (some 1) = 1 - q := by
    have hs := hp.sum_eq_one; rw [Fintype.sum_option, Fin.sum_univ_two, hp0, zero_add] at hs
    linarith
  have hq0 : 0 ≤ q := hp.nonneg _; have hq1 : q ≤ 1 := by linarith [hp.nonneg (some 1)]
  have h4q : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (2 * q - 1)]
  rw [mmsGospa_eq_min_empty_singleton (by norm_num) (ae_card_le_one_hypMeasure p clutterX)
    (fun _ ↦ integrable_hypMeasure p clutterX _)]
  have hempty : msGospa 4 (hypMeasure p clutterX) ∅ = 8 := by
    rw [msGospa_hypMeasure_empty (by norm_num) hp clutterX, hp0]; norm_num
  let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[2 * (1 - q), 0]
  have hd0 : dist (clutterX 0) y₀ ^ 2 = 4 * (1 - q) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [clutterX, y₀, Real.dist_eq]
    nlinarith [sq_abs (1 - q)]
  have hd1 : dist (clutterX 1) y₀ ^ 2 = 4 * q ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simpa [clutterX, y₀, Real.dist_eq, sq_abs] using by ring
  have hy0_ms : msGospa 4 (hypMeasure p clutterX) {y₀} = 4 * q * (1 - q) := by
    rw [msGospa_hypMeasure_singleton (by norm_num) hp clutterX y₀, hp0, Fin.sum_univ_two,
      inCutoff_of_le (by rw [← sq_le_sq₀ dist_nonneg (by norm_num), hd0]; nlinarith),
      inCutoff_of_le (by rw [← sq_le_sq₀ dist_nonneg (by norm_num), hd1]; nlinarith),
      hd0, hd1, hp1]; ring
  have hinf : (⨅ y : EuclideanSpace ℝ (Fin 2), msGospa 4 (hypMeasure p clutterX) {y}) =
      4 * q * (1 - q) := by
    refine le_antisymm ((ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact msGospa_nonneg _ _ _⟩
      y₀).trans_eq hy0_ms) (le_ciInf fun y ↦ ?_)
    rw [msGospa_hypMeasure_singleton (by norm_num) hp clutterX y, hp0, Fin.sum_univ_two, hp1]
    have h0_sq : (y 0) ^ 2 ≤ dist (clutterX 0) y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [clutterX, Real.dist_eq]
      nlinarith [sq_nonneg (y 1)]
    have h1_sq : (y 0 - 2) ^ 2 ≤ dist (clutterX 1) y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [clutterX, Real.dist_eq]
      nlinarith [sq_nonneg (y 1)]
    have hd01 : dist (clutterX 0) (clutterX 1) = 2 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [clutterX, Real.dist_eq]
    have hsq : ∀ {u v : EuclideanSpace ℝ (Fin 2)}, dist u v = 2 → ¬ dist u y ≤ 4 →
        4 ≤ dist v y ^ 2 := fun {u v} huv hgt ↦ by
      have : 2 < dist v y := by linarith [lt_of_not_ge hgt, dist_triangle u v y]
      nlinarith
    by_cases hle0 : dist (clutterX 0) y ≤ 4 <;> by_cases hle1 : dist (clutterX 1) y ≤ 4
    · simp only [inCutoff_of_le hle0, inCutoff_of_le hle1, one_mul, sub_self, zero_mul, add_zero]
      nlinarith [sq_nonneg (y 0 - 2 * (1 - q)), h0_sq, h1_sq]
    · simp only [inCutoff_of_le hle0, inCutoff_of_gt (lt_of_not_ge hle1), one_mul, sub_self,
        zero_mul, add_zero, sub_zero, mul_zero]
      nlinarith [hsq (dist_comm (clutterX 0) (clutterX 1) ▸ hd01) hle1]
    · simp only [inCutoff_of_gt (lt_of_not_ge hle0), inCutoff_of_le hle1, zero_mul, sub_zero,
        one_mul, zero_add, sub_self, mul_zero]; nlinarith [hsq hd01 hle0]
    · simp only [inCutoff_of_gt (lt_of_not_ge hle0), inCutoff_of_gt (lt_of_not_ge hle1),
        zero_mul, sub_zero, one_mul, zero_add]; nlinarith
  rw [hempty, hinf, min_eq_right (by linarith), hp1]

private lemma clutterPost_mmsGospa_eq (mF : MeasurableSpace CeSet)
    (instF : @MeasurableSingletonClass _ mF) {m : ℕ} (z : Fin m → CeObs) (a : Fin m → Fin 3)
    (hsum : (∏ j : Fin m, clutterLik (a j) (z j) (some 0)) +
      ∏ j : Fin m, clutterLik (a j) (z j) (some 1) ≠ 0) :
    @mmsGospa _ _ mF 4 (clutterPost mF z a) =
      4 * ((∏ j : Fin m, clutterLik (a j) (z j) (some 0)) /
        ((∏ j : Fin m, clutterLik (a j) (z j) (some 0)) +
          ∏ j : Fin m, clutterLik (a j) (z j) (some 1))) *
        ((∏ j : Fin m, clutterLik (a j) (z j) (some 1)) /
          ((∏ j : Fin m, clutterLik (a j) (z j) (some 0)) +
            ∏ j : Fin m, clutterLik (a j) (z j) (some 1))) := by
  let _ := mF; let lik : Fin m → Option (Fin 2) → ℝ := fun j ↦ clutterLik (a j) (z j)
  have hlik : ∀ j o, 0 ≤ lik j o := fun j o ↦ clutterLik_nonneg (a j) (z j) o
  have hγ_ne : gammaNorm 1 clutterW lik ≠ 0 := by
    change gammaNorm 1 clutterW (fun j ↦ clutterLik (a j) (z j)) ≠ 0
    rw [ce_gammaNorm_eq]; exact div_ne_zero hsum (by norm_num)
  have hp := isProbDist_postProb zero_le_one le_rfl isProbDist_clutterW hlik <|
    lt_of_le_of_ne (gammaNorm_nonneg zero_le_one le_rfl isProbDist_clutterW hlik) (Ne.symm hγ_ne)
  rw [clutterPost, mmsGospa_four_twoPoint_eq mF instF hp (ce_postProb_none z a), ce_postProb_some,
    ce_postProb_some]

private lemma clutterPost_mmsGospa_le (mF : MeasurableSpace CeSet)
    (instF : @MeasurableSingletonClass _ mF) {m : ℕ} (z : Fin m → CeObs) (a : Fin m → Fin 3) :
    @mmsGospa _ _ mF 4 (clutterPost mF z a) ≤ 8 :=
  let _ := mF; let _ := instF; (bayesPost_mmsGospa_le clutterX zero_le_one le_rfl
    isProbDist_clutterW clutterLik clutterLik_nonneg (c := 4) (by norm_num) z a).trans
    (by norm_num)

private lemma measurable_clutterPost_mmsGospa (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (mF : MeasurableSpace CeSet) {m : ℕ}
    (a : Fin m → Fin 3) :
    @Measurable _ _ (@MeasurableSpace.pi _ _ (fun _ ↦ mO)) _
      (fun z : Fin m → CeObs ↦ @mmsGospa _ _ mF 4 (clutterPost mF z a)) := by
  let _ := mO; let _ := instO; let pts : Finset CeObs := {none, some !₂[0, 0], some !₂[2, 0]}
  refine measurable_of_finiteToken_factor pts m fun z₁ z₂ htok ↦ ?_
  have hzero : ∀ b u o, u ∉ pts → clutterLik b u o = 0 := fun b u o hu ↦ by
    simp only [pts, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact clutterLik_eq_zero_of_notMem b ⟨hu.1, hu.2.1, hu.2.2⟩ o
  simp only [clutterPost, lik_eq_of_finiteToken pts hzero a htok]

private lemma integral_clutterStepKernel (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) {k : ℕ} (a : Fin (k + 1) → Fin 3)
    (h : Fin k → CeObs)
    (hγ : gammaNorm 1 clutterW (fun j : Fin k ↦ clutterLik (a (Fin.castSucc j)) (h j)) ≠ 0)
    (f : CeObs → ℝ) :
    @MeasureTheory.integral _ ℝ _ _ mO (clutterStepKernel mO instO k a h) f =
      ∑ o : Option (Fin 2), postProb 1 clutterW (fun j : Fin k ↦ clutterLik (Fin.init a j) (h j))
          o * @MeasureTheory.integral _ ℝ _ _ mO (ceHypMeas mO (a (Fin.last k)) o) f :=
  let _ := mO; let _ := instO; bayesStep_integral zero_le_one le_rfl isProbDist_clutterW
    clutterLik clutterLik_nonneg (ceHypMeas mO) none a h hγ f
    (fun o ↦ integrable_ceHypMeas mO instO (a (Fin.last k)) o f)

private noncomputable def ceTerm (a₁ a₂ : Fin 3) (z₁ z₂ : CeObs) : ℝ :=
  let L0 := clutterLik a₁ z₁ (some 0) * clutterLik a₂ z₂ (some 0)
  let L1 := clutterLik a₁ z₁ (some 1) * clutterLik a₂ z₂ (some 1)
  let S := clutterLik a₁ z₁ (some 0) + clutterLik a₁ z₁ (some 1)
  if L0 + L1 = 0 then 0 else 4 * L0 * L1 / (S * (L0 + L1))

private noncomputable def ceJ2 (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (mF : MeasurableSpace CeSet)
    (a₁ a₂ : Fin 3) (z₁ : CeObs) : ℝ :=
  @MeasureTheory.integral _ ℝ _ _ mO (clutterStepKernel mO instO 1 ![a₁, a₂] ![z₁])
    (fun z₂ ↦ @mmsGospa _ _ mF 4 (clutterPost mF ![z₁, z₂] ![a₁, a₂]))

private lemma ce_stage2_integral (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (mF : MeasurableSpace CeSet)
    (instF : @MeasurableSingletonClass _ mF) (a₁ a₂ : Fin 3) (z₁ : CeObs)
    (hS : clutterLik a₁ z₁ (some 0) + clutterLik a₁ z₁ (some 1) ≠ 0) :
    ceJ2 mO instO mF a₁ a₂ z₁ = ceTerm a₁ a₂ z₁ none + ceTerm a₁ a₂ z₁ (some !₂[0, 0]) +
      ceTerm a₁ a₂ z₁ (some !₂[2, 0]) := by
  have hγ : gammaNorm 1 clutterW (fun j : Fin 1 ↦
      clutterLik (![a₁, a₂] (Fin.castSucc j)) (![z₁] j)) ≠ 0 := by
    rw [ce_gammaNorm_eq, Fin.prod_univ_one, Fin.prod_univ_one]
    exact div_ne_zero hS (by norm_num)
  rw [ceJ2, integral_clutterStepKernel mO instO ![a₁, a₂] ![z₁] hγ, Fintype.sum_option,
    Fin.sum_univ_two, show Fin.init ![a₁, a₂] = ![a₁] by ext i; fin_cases i; rfl,
    ce_postProb_none, zero_mul, zero_add, show ![a₁, a₂] (Fin.last 1) = a₂ from rfl]
  simp_rw [integral_ceHypMeas mO instO a₂, ce_postProb_some, Fin.prod_univ_one,
    Matrix.cons_val_fin_one]
  have hterm : ∀ z₂ : CeObs,
      (clutterLik a₁ z₁ (some 0) / (clutterLik a₁ z₁ (some 0) + clutterLik a₁ z₁ (some 1)) *
            clutterLik a₂ z₂ (some 0) + clutterLik a₁ z₁ (some 1) / (clutterLik a₁ z₁ (some 0) +
            clutterLik a₁ z₁ (some 1)) * clutterLik a₂ z₂ (some 1)) *
          @mmsGospa _ _ mF 4 (clutterPost mF ![z₁, z₂] ![a₁, a₂]) = ceTerm a₁ a₂ z₁ z₂ := by
    intro z₂; let L0 := clutterLik a₁ z₁ (some 0) * clutterLik a₂ z₂ (some 0)
    let L1 := clutterLik a₁ z₁ (some 1) * clutterLik a₂ z₂ (some 1)
    let S := clutterLik a₁ z₁ (some 0) + clutterLik a₁ z₁ (some 1)
    rw [show clutterLik a₁ z₁ (some 0) / S * clutterLik a₂ z₂ (some 0) +
        clutterLik a₁ z₁ (some 1) / S * clutterLik a₂ z₂ (some 1) = (L0 + L1) / S by ring]
    dsimp only [ceTerm]; by_cases hL : L0 + L1 = 0
    · rw [hL, zero_div, zero_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hL' : (∏ j : Fin 2, clutterLik (![a₁, a₂] j) (![z₁, z₂] j) (some 0)) +
          ∏ j : Fin 2, clutterLik (![a₁, a₂] j) (![z₁, z₂] j) (some 1) ≠ 0 := by
        simpa [Fin.prod_univ_two, L0, L1] using hL
      rw [clutterPost_mmsGospa_eq mF instF ![z₁, z₂] ![a₁, a₂] hL',
        ite_eq_right_iff.mpr fun h ↦ absurd h hL]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((L0 + L1) / S) * (4 * (L0 / (L0 + L1)) * (L1 / (L0 + L1))) =
        4 * L0 * L1 / (S * (L0 + L1)); field_simp [hS, hL]
  rw [← hterm none, ← hterm (some !₂[0, 0]), ← hterm (some !₂[2, 0])]; ring

private lemma ce_step0_integral (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (a₁ : Fin 3) (f : CeObs → ℝ) :
    @MeasureTheory.integral _ ℝ _ _ mO
        (clutterStepKernel mO instO 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i)) f =
      ((clutterLik a₁ none (some 0) + clutterLik a₁ none (some 1)) / 2) * f none +
      ((clutterLik a₁ (some !₂[0, 0]) (some 0) + clutterLik a₁ (some !₂[0, 0]) (some 1)) / 2) *
        f (some !₂[0, 0]) +
      ((clutterLik a₁ (some !₂[2, 0]) (some 0) + clutterLik a₁ (some !₂[2, 0]) (some 1)) / 2) *
        f (some !₂[2, 0]) := by
  have hγ0 : gammaNorm 1 clutterW (fun j : Fin 0 ↦
      clutterLik ((fun _ : Fin 1 ↦ a₁) (Fin.castSucc j)) (Fin.elim0 j)) ≠ 0 := by
    rw [ce_gammaNorm_eq]; simp
  rw [integral_clutterStepKernel mO instO (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i) hγ0 f,
    Fintype.sum_option, Fin.sum_univ_two, ce_postProb_none, zero_mul, zero_add]
  simp_rw [ce_postProb_some, Fin.prod_univ_zero, integral_ceHypMeas mO instO]; ring

private lemma ce_open_cost (mO : MeasurableSpace CeObs)
    (instO : @MeasurableSingletonClass _ mO) (mF : MeasurableSpace CeSet)
    (instF : @MeasurableSingletonClass _ mF) (a₁ a₂ : Fin 3) :
    @ammsGospaMulti _ _ (Fin 3) _ mF mO 4 1 2 (clutterStepKernel mO instO)
        (fun _ ↦ clutterPost mF)
        (appendVec (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ a₂)) =
      ((clutterLik a₁ none (some 0) + clutterLik a₁ none (some 1)) / 2) *
          (@mmsGospa _ _ mF 4 (clutterPost mF ![none] ![a₁]) + ceJ2 mO instO mF a₁ a₂ none) +
        ((clutterLik a₁ (some !₂[0, 0]) (some 0) + clutterLik a₁ (some !₂[0, 0]) (some 1)) / 2) *
          (@mmsGospa _ _ mF 4 (clutterPost mF ![some !₂[0, 0]] ![a₁]) +
            ceJ2 mO instO mF a₁ a₂ (some !₂[0, 0])) +
        ((clutterLik a₁ (some !₂[2, 0]) (some 0) + clutterLik a₁ (some !₂[2, 0]) (some 1)) / 2) *
          (@mmsGospa _ _ mF 4 (clutterPost mF ![some !₂[2, 0]] ![a₁]) +
            ceJ2 mO instO mF a₁ a₂ (some !₂[2, 0])) := by
  let _ := mO; let _ := instO; let _ := mF; let _ := instF
  let _ := isMarkovKernel_clutterStepKernel mO instO; let step := clutterStepKernel mO instO
  let post : (t : Fin 2) → (Fin (t.1 + 1) → CeObs) → (Fin (t.1 + 1) → Fin 3) → Measure CeSet :=
    fun _ ↦ clutterPost mF
  let a := appendVec (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ a₂)
  have ha_eq : a = ![a₁, a₂] := by ext i; fin_cases i <;> simp [a, appendVec_apply]
  have hm : ∀ (l : Fin 2) (b : Fin (l.1 + 1) → Fin 3),
      Measurable (fun z ↦ mmsGospa 4 (post l z b)) :=
    fun _ b ↦ measurable_clutterPost_mmsGospa mO instO mF b
  have hb : ∃ M : ℝ, ∀ (l : Fin 2) (z : Fin (l.1 + 1) → CeObs) (b : Fin (l.1 + 1) → Fin 3),
      mmsGospa 4 (post l z b) ≤ M := ⟨8, fun _ z b ↦ clutterPost_mmsGospa_le mF instF z b⟩
  have hpair : ammsGospaMulti 4 1 2 step post a =
      (∫ z₁, mmsGospa 4 (clutterPost mF ![z₁] ![a₁])
          ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i))) +
        ∫ z₁, ceJ2 mO instO mF a₁ a₂ z₁ ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i)) := by
    rw [← openLoopCost_zero_eq_ammsGospaMulti step 2 post 4 zero_le_one a (fun i ↦ Fin.elim0 i),
      openLoopCost_succ_eq step 2 post 4 1 hm hb 0 (Nat.zero_le 2) (by omega) a
        (fun i ↦ Fin.elim0 i), prefixFun_appendVec]
    simp_rw [pow_zero, one_mul, snoc_elim0_eq_const]; congr 1
    · refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
      change mmsGospa 4 (clutterPost mF (fun _ ↦ z₁) (fun _ ↦ a₁)) = _
      rw [const_fin1_eq z₁, const_fin1_eq a₁]
    · refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
      change openLoopCost step 2 post 4 1 1 (by omega) a (fun _ ↦ z₁) =
        ceJ2 mO instO mF a₁ a₂ z₁
      rw [openLoopCost_succ_eq step 2 post 4 1 hm hb 1 (by omega) (by omega) a (fun _ ↦ z₁)]
      simp_rw [fun h ↦ openLoopCost_self step 2 post 4 1 (by omega) a h, integral_zero, add_zero,
        one_pow, one_mul, prefixFun_refl, ha_eq, const_fin1_eq z₁, show ∀ z₂ : CeObs,
          Fin.snoc (α := fun _ ↦ CeObs) ![z₁] z₂ = ![z₁, z₂] from
          fun z₂ ↦ by ext i; fin_cases i <;> rfl]; rfl
  rw [hpair, ce_step0_integral mO instO a₁, ce_step0_integral mO instO a₁]; ring

end ClutterCounterexample

/-- Exact Bellman and open-loop objective values on the `T = 2` clutter/partial-information
counterexample (`bellmanOptValue = 65/81`, `openLoopOptValue = 172/203`, first-step values
`bellmanFirstObj = ![65/81, 172/203, 172/203]`, `openLoopFirstObj 0 = 73/81`,
`openLoopFirstObj 1 = 172/203`). -/
theorem clutter_counterexample_values
    (mO : MeasurableSpace (Option (EuclideanSpace ℝ (Fin 2))))
    [instO : @MeasurableSingletonClass (Option (EuclideanSpace ℝ (Fin 2))) mO]
    (mF : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [instF : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mF] :
    let α := EuclideanSpace ℝ (Fin 2)
    let step := clutterStepKernel mO instO
    let post : (t : Fin 2) → (Fin (t.1 + 1) → Option α) → (Fin (t.1 + 1) → Fin 3) →
        Measure (Finset α) := fun _ ↦ clutterPost mF
    @bellmanFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 0 = 65 / 81 ∧
      @bellmanFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 1 = 172 / 203 ∧
      @bellmanFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 2 = 172 / 203 ∧
      @openLoopFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 0 = 73 / 81 ∧
      @openLoopFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 1 = 172 / 203 ∧
      @bellmanOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2)
        (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) = 65 / 81 ∧
      @openLoopOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2)
        (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) = 172 / 203 := by
  intro α step post
  let _ := mO; let _ := instO; let _ := mF; let _ := instF
  let _ := isMarkovKernel_clutterStepKernel mO instO
  have hJ2 : (∀ a₂, ceJ2 mO instO mF 0 a₂ (some !₂[0, 0]) = ![5 / 13, 4 / 9, 20 / 81] a₂) ∧
      (∀ a₂, ceJ2 mO instO mF 0 a₂ (some !₂[2, 0]) = ![5 / 13, 20 / 81, 4 / 9] a₂) ∧
      (∀ a₂, ceJ2 mO instO mF 1 a₂ none = ![40 / 81, 80 / 203, 4 / 7] a₂) ∧
      (∀ a₂, ceJ2 mO instO mF 2 a₂ none = ![40 / 81, 4 / 7, 80 / 203] a₂) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a₂ <;>
      rw [ce_stage2_integral mO instO mF instF _ a₂ _
        (by norm_num [clutterLik, clutterX_ne01.symm])] <;>
      fin_cases a₂ <;> simp [ceTerm, clutterLik, clutterX_ne01.symm] <;> norm_num
  obtain ⟨h0L, h0R, h1N, h2N⟩ := hJ2
  have hD : (∀ a₂, ceJ2 mO instO mF 1 a₂ (some !₂[0, 0]) = 0) ∧
      (∀ a₂, ceJ2 mO instO mF 2 a₂ (some !₂[2, 0]) = 0) := by
    refine ⟨?_, ?_⟩ <;> intro a₂ <;>
      rw [ce_stage2_integral mO instO mF instF _ a₂ _ (by norm_num [clutterLik])] <;>
      fin_cases a₂ <;> simp [ceTerm, clutterLik]
  obtain ⟨h1D, h2D⟩ := hD
  have happ : ∀ (x : Fin 3) (b : Fin 1 → Fin 3), appendVec (by omega : 1 ≤ 2) (fun _ ↦ x) b =
      appendVec (by omega : 1 ≤ 2) (fun _ ↦ x) (fun _ ↦ b 0) :=
    fun x b ↦ by ext i; fin_cases i <;> simp [appendVec_apply]
  have hpost_eq : ∀ z a, post ⟨0, by omega⟩ (fun _ ↦ z) (fun _ ↦ a) =
      clutterPost mF ![z] ![a] := fun z a ↦ by dsimp [post]; rw [const_fin1_eq, const_fin1_eq]
  have hM1 : ∀ a₁ z₁, clutterLik a₁ z₁ (some 0) + clutterLik a₁ z₁ (some 1) ≠ 0 →
      mmsGospa 4 (clutterPost mF ![z₁] ![a₁]) = 4 * clutterLik a₁ z₁ (some 0) *
        clutterLik a₁ z₁ (some 1) /
          (clutterLik a₁ z₁ (some 0) + clutterLik a₁ z₁ (some 1)) ^ 2 := fun a₁ z₁ hne ↦ by
    rw [clutterPost_mmsGospa_eq mF instF ![z₁] ![a₁] (by simpa [Fin.prod_univ_one] using hne)]
    simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one]; field_simp [hne]
  have hM_vals : mmsGospa 4 (clutterPost mF ![some !₂[0, 0]] ![0]) = 5 / 9 ∧
      mmsGospa 4 (clutterPost mF ![some !₂[2, 0]] ![0]) = 5 / 9 ∧
      mmsGospa 4 (clutterPost mF ![none] ![1]) = 40 / 49 ∧
      mmsGospa 4 (clutterPost mF ![some !₂[0, 0]] ![1]) = 0 ∧
      mmsGospa 4 (clutterPost mF ![none] ![2]) = 40 / 49 ∧
      mmsGospa 4 (clutterPost mF ![some !₂[2, 0]] ![2]) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hM1 _ _ (by norm_num [clutterLik, clutterX_ne01.symm])] <;>
      norm_num [clutterLik, clutterX_ne01.symm]
  obtain ⟨hM0L, hM0R, hM1N, hM1L, hM2N, hM2R⟩ := hM_vals
  have hS : clutterLik 0 none (some 0) + clutterLik 0 none (some 1) = 0 ∧
      clutterLik 1 (some !₂[2, 0]) (some 0) + clutterLik 1 (some !₂[2, 0]) (some 1) = 0 ∧
      clutterLik 2 (some !₂[0, 0]) (some 0) + clutterLik 2 (some !₂[0, 0]) (some 1) = 0 := by
    norm_num [clutterLik]
  have hinf_eq : ∀ (f : Fin 3 → ℝ) (k : Fin 3), (∀ a, f k ≤ f a) → (⨅ a, f a) = f k :=
    fun f k hk ↦ le_antisymm (ciInf_le (Finite.bddBelow_range _) k) (le_ciInf hk)
  have hbell_opt2 : ∀ a₁ z₁, bellmanOptValue step 2 post 4 1 1 (by omega) (fun _ ↦ a₁)
      (fun _ ↦ z₁) = ⨅ a₂ : Fin 3, ceJ2 mO instO mF a₁ a₂ z₁ := fun a₁ z₁ ↦ by
    rw [bellmanOptValue_two_step1_eq step post 4 zero_le_one (fun _ ↦ a₁) (fun _ ↦ z₁), one_mul]
    refine iInf_congr fun a₂ ↦ ?_
    simp_rw [show Fin.snoc (α := fun _ ↦ Fin 3) (fun _ : Fin 1 ↦ a₁) a₂ = ![a₁, a₂] by
      ext i; fin_cases i <;> rfl, show Fin.snoc (α := fun _ ↦ CeObs) (fun _ : Fin 1 ↦ z₁) =
      fun z₂ ↦ ![z₁, z₂] by ext z₂ i; fin_cases i <;> rfl, const_fin1_eq z₁]; rfl
  have hbell_0 : bellmanFirstObj step 2 (by omega) post 4 1 0 = 65 / 81 := by
    rw [bellmanFirstObj_def, ce_step0_integral mO instO 0, hS.1, zero_div, zero_mul, zero_add]
    simp_rw [hpost_eq, hbell_opt2]
    rw [hinf_eq _ 2 (fun a₂ ↦ by rw [h0L a₂, h0L 2]; fin_cases a₂ <;> norm_num), h0L 2,
      hinf_eq _ 1 (fun a₂ ↦ by rw [h0R a₂, h0R 1]; fin_cases a₂ <;> norm_num), h0R 1, hM0L, hM0R]
    norm_num [clutterLik, clutterX_ne01.symm]
  have hbell_1 : bellmanFirstObj step 2 (by omega) post 4 1 1 = 172 / 203 := by
    rw [bellmanFirstObj_def, ce_step0_integral mO instO 1, hS.2.1, zero_div, zero_mul, add_zero]
    simp_rw [hpost_eq, hbell_opt2]
    rw [hinf_eq _ 1 (fun a₂ ↦ by rw [h1N a₂, h1N 1]; fin_cases a₂ <;> norm_num), h1N 1,
      show (⨅ a₂ : Fin 3, ceJ2 mO instO mF 1 a₂ (some !₂[0, 0])) = 0 by
        simp_rw [h1D]; exact ciInf_const,
      hM1N, hM1L]; norm_num [clutterLik]
  have hbell_2 : bellmanFirstObj step 2 (by omega) post 4 1 2 = 172 / 203 := by
    rw [bellmanFirstObj_def, ce_step0_integral mO instO 2, hS.2.2, zero_div, zero_mul]
    simp_rw [hpost_eq, hbell_opt2]
    rw [hinf_eq _ 2 (fun a₂ ↦ by rw [h2N a₂, h2N 2]; fin_cases a₂ <;> norm_num), h2N 2,
      show (⨅ a₂ : Fin 3, ceJ2 mO instO mF 2 a₂ (some !₂[2, 0])) = 0 by
        simp_rw [h2D]; exact ciInf_const,
      hM2N, hM2R]; norm_num [clutterLik]
  have hopen_0 : openLoopFirstObj step 2 (by omega) post 4 1 0 = 73 / 81 := by
    have h0_eval : ∀ a₂ : Fin 3, ammsGospaMulti 4 1 2 step post (appendVec (by omega : 1 ≤ 2)
          (fun _ : Fin 1 ↦ 0) (fun _ ↦ a₂)) = 5 / 9 + (1 / 2 * ceJ2 mO instO mF 0 a₂
          (some !₂[0, 0]) + 1 / 2 * ceJ2 mO instO mF 0 a₂ (some !₂[2, 0])) := fun a₂ ↦ by
      rw [ce_open_cost mO instO mF instF 0 a₂, hM0L, hM0R, hS.1, zero_div, zero_mul, zero_add]
      norm_num [clutterLik, clutterX_ne01.symm]; ring
    rw [openLoopFirstObj_def]; refine le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _)
      (fun _ ↦ 1) (by rw [h0_eval 1, h0L 1, h0R 1]; norm_num)) (le_ciInf fun b ↦ ?_)
    rw [happ 0 b, h0_eval (b 0), h0L (b 0), h0R (b 0)]
    generalize b 0 = x; fin_cases x <;> norm_num
  have hopen_12_ge : ∀ a₁ a₂ : Fin 3, a₁ = 1 ∨ a₁ = 2 →
      172 / 203 ≤ ammsGospaMulti 4 1 2 step post
        (appendVec (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ a₁) (fun _ ↦ a₂)) := by
    intro a₁ a₂ ha₁; rcases ha₁ with rfl | rfl
    · rw [ce_open_cost mO instO mF instF 1 a₂, hM1N, hM1L, h1D a₂, h1N a₂, hS.2.1, zero_div,
        zero_mul, add_zero]; norm_num [clutterLik]; fin_cases a₂ <;> norm_num
    · rw [ce_open_cost mO instO mF instF 2 a₂, hM2N, hM2R, h2D a₂, h2N a₂, hS.2.2, zero_div,
        zero_mul]; norm_num [clutterLik]; fin_cases a₂ <;> norm_num
  have hopen_1_le : openLoopFirstObj step 2 (by omega) post 4 1 1 ≤ 172 / 203 := by
    rw [openLoopFirstObj_def]; refine ciInf_le_of_le (Finite.bddBelow_range _) (fun _ ↦ 1) ?_
    rw [ce_open_cost mO instO mF instF 1 1, hM1N, hM1L, h1D 1, h1N 1, hS.2.1]
    norm_num [clutterLik]
  have hbell_opt_eq : bellmanOptValue step 2 post 4 1 0 (Nat.zero_le 2)
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) = 65 / 81 := by
    rw [bellmanOptValue_zero_eq_iInf_firstObj step 2 (by decide) post 4 1 _ _]
    refine (hinf_eq _ 0 fun a ↦ ?_).trans hbell_0
    fin_cases a <;> dsimp <;> linarith [hbell_0, hbell_1, hbell_2]
  have hopen_opt_ge : 172 / 203 ≤ openLoopOptValue step 2 post 4 1 0
      (Nat.zero_le 2) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) := by
    rw [openLoopOptValue_zero_eq_iInf_firstObj step 2 (by decide) post 4 zero_le_one _ _]
    refine le_ciInf fun a₁ ↦ ?_; fin_cases a₁
    · dsimp; linarith [hopen_0]
    all_goals dsimp; rw [openLoopFirstObj_def]
    · exact le_ciInf fun b ↦ by rw [happ 1 b]; exact hopen_12_ge 1 (b 0) (.inl rfl)
    · exact le_ciInf fun b ↦ by rw [happ 2 b]; exact hopen_12_ge 2 (b 0) (.inr rfl)
  have hopen_opt_eq : openLoopOptValue step 2 post 4 1 0
      (Nat.zero_le 2) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) = 172 / 203 := by
    refine le_antisymm ?_ hopen_opt_ge
    rw [openLoopOptValue_zero_eq_iInf_firstObj step 2 (by decide) post 4 zero_le_one _ _]
    exact ciInf_le_of_le (Finite.bddBelow_range _) 1 hopen_1_le
  have hopen_1 : openLoopFirstObj step 2 (by omega) post 4 1 1 = 172 / 203 := by
    refine le_antisymm hopen_1_le ?_
    rw [← hopen_opt_eq, openLoopOptValue_zero_eq_iInf_firstObj step 2 (by decide) post 4
      zero_le_one _ _]
    exact ciInf_le (Finite.bddBelow_range _) 1
  exact ⟨hbell_0, hbell_1, hbell_2, hopen_0, hopen_1, hbell_opt_eq, hopen_opt_eq⟩

/-- Concrete `T = 2` clutter/partial-information counterexample on `EuclideanSpace ℝ (Fin 2)`
(`c = 4`, `r = 1`, `x₀ = !₂[0, 0]`, `x₁ = !₂[2, 0]`, `w = ![1/2, 1/2]`) demonstrating strict
value separation `\hat{V}_{1:2}^\star = 65/81 < 172/203 = V_{1:2}^\star` AND strict first-step
action divergence (`bellmanFirstObj 0 = 65/81 < 172/203 = bellmanFirstObj 1` while
`openLoopFirstObj 1 = 172/203 < 73/81 = openLoopFirstObj 0`). -/
theorem clutter_counterexample_bellman_lt_openLoop
    (mO : MeasurableSpace (Option (EuclideanSpace ℝ (Fin 2))))
    [instO : @MeasurableSingletonClass (Option (EuclideanSpace ℝ (Fin 2))) mO]
    (mF : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [instF : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mF] :
    let α := EuclideanSpace ℝ (Fin 2)
    let step := clutterStepKernel mO instO
    let post : (t : Fin 2) → (Fin (t.1 + 1) → Option α) → (Fin (t.1 + 1) → Fin 3) →
        Measure (Finset α) := fun _ ↦ clutterPost mF
    @bellmanOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2)
        (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) <
      @openLoopOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2)
        (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) ∧
      ∃ a₁ a₂ : Fin 3,
        @bellmanFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 a₁ <
          @bellmanFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 a₂ ∧
        @openLoopFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 a₂ <
          @openLoopFirstObj α (Option α) (Fin 3) _ mF mO step 2 (by omega) post 4 1 a₁ := by
  obtain ⟨hb0, hb1, _, ho0, ho1, hbo, hoo⟩ := clutter_counterexample_values mO mF
  exact ⟨by linarith, 0, 1, by linarith, by linarith⟩

/-- Two-step closed-loop policy evaluation on the `T = 2` clutter/partial-information model:
the closed-loop Bellman policy `(0, π₂_opt)` attains `bellmanOptValue = 65/81`, whereas the
open-loop optimal action `a₁^\star = 1` with `a₂^\star = 1` (or any second-step policy `π₂`)
evaluates `bellmanTwoStepPolicyCost` to at least `172/203 > 65/81` (used in `Errata.lean` to
disprove Section 6.2.2 eqs. `(1184)-(1191)`). -/
theorem clutter_policyCost_separation
    (mO : MeasurableSpace (Option (EuclideanSpace ℝ (Fin 2))))
    [instO : @MeasurableSingletonClass (Option (EuclideanSpace ℝ (Fin 2))) mO]
    (mF : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [instF : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mF] :
    let α := EuclideanSpace ℝ (Fin 2)
    let step := clutterStepKernel mO instO
    let post : (t : Fin 2) → (Fin (t.1 + 1) → Option α) → (Fin (t.1 + 1) → Fin 3) →
        Measure (Finset α) := fun _ ↦ clutterPost mF
    let a₀ : Fin 0 → Fin 3 := fun i ↦ Fin.elim0 i
    let h₀ : Fin 0 → Option α := fun i ↦ Fin.elim0 i
    let π₂_opt : Option α → Fin 3 := fun z ↦
      if z = some !₂[0, 0] then 2 else if z = some !₂[2, 0] then 1 else 0
    IsMinOnUniv (bellmanFirstObj step 2 (by omega) post 4 1) 0 ∧
      (∀ z₁, IsMinOnUniv (bellmanTwoStepStage2Obj step post 4 a₀ h₀ 0 z₁) (π₂_opt z₁)) ∧
      @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 0
          π₂_opt = 65 / 81 ∧
      IsMinOnUniv (openLoopFirstObj step 2 (by omega) post 4 1) 1 ∧
      @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 1
          (fun _ ↦ 1) = 172 / 203 ∧
      ∀ π₂ : Option α → Fin 3,
        172 / 203 ≤ @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1
          a₀ h₀ 1 π₂ := by
  intro α step post a₀ h₀ π₂_opt
  let _ := mO; let _ := instO; let _ := mF; let _ := instF
  let _ := isMarkovKernel_clutterStepKernel mO instO
  obtain ⟨hb0, hb1, hb2, _, ho1, hbell_opt, hopen_opt⟩ := clutter_counterexample_values mO mF
  have hmin_b0 : IsMinOnUniv (bellmanFirstObj step 2 (by omega) post 4 1) 0 := by
    refine (isMinOnUniv_iff _ _).mpr fun a ↦ ?_
    fin_cases a <;> dsimp <;> linarith [hb0, hb1, hb2]
  have hmin_o1 : IsMinOnUniv (openLoopFirstObj step 2 (by omega) post 4 1) 1 := by
    refine (isMinOnUniv_iff _ _).mpr fun a ↦ ?_
    rw [show openLoopFirstObj step 2 (by omega) post 4 1 1 = 172 / 203 from ho1, ← hopen_opt,
      openLoopOptValue_zero_eq_iInf_firstObj step 2 (by decide) post 4 zero_le_one _ _]
    exact ciInf_le (Finite.bddBelow_range _) a
  have hstage2_eq : ∀ (a₁ a₂ : Fin 3) (z₁ : CeObs),
      bellmanTwoStepStage2Obj step post 4 a₀ h₀ a₁ z₁ a₂ = ceJ2 mO instO mF a₁ a₂ z₁ := by
    intro a₁ a₂ z₁
    rw [bellmanTwoStepStage2Obj_def, ceJ2]
    have ha : Fin.snoc (Fin.snoc a₀ a₁) a₂ = ![a₁, a₂] := by ext i; fin_cases i <;> rfl
    have hz0 : Fin.snoc h₀ z₁ = ![z₁] := by ext i; fin_cases i; rfl
    have hz : Fin.snoc (α := fun _ ↦ CeObs) ![z₁] = fun z₂ ↦ ![z₁, z₂] := by
      ext z₂ i; fin_cases i <;> rfl
    simp_rw [ha, hz0, hz]; rfl
  have hJ2_0L : ∀ a₂, ceJ2 mO instO mF 0 a₂ (some !₂[0, 0]) = ![5 / 13, 4 / 9, 20 / 81] a₂ :=
    fun a₂ ↦ by
      rw [ce_stage2_integral mO instO mF instF 0 a₂ _
        (by norm_num [clutterLik, clutterX_ne01.symm])]
      fin_cases a₂ <;> simp [ceTerm, clutterLik, clutterX_ne01.symm] <;> norm_num
  have hJ2_0R : ∀ a₂, ceJ2 mO instO mF 0 a₂ (some !₂[2, 0]) = ![5 / 13, 20 / 81, 4 / 9] a₂ :=
    fun a₂ ↦ by
      rw [ce_stage2_integral mO instO mF instF 0 a₂ _
        (by norm_num [clutterLik, clutterX_ne01.symm])]
      fin_cases a₂ <;> simp [ceTerm, clutterLik, clutterX_ne01.symm] <;> norm_num
  have hJ2_1N : ∀ a₂, ceJ2 mO instO mF 1 a₂ none = ![40 / 81, 80 / 203, 4 / 7] a₂ :=
    fun a₂ ↦ by
      rw [ce_stage2_integral mO instO mF instF 1 a₂ _ (by norm_num [clutterLik])]
      fin_cases a₂ <;> simp [ceTerm, clutterLik] <;> norm_num
  have hJ2_1L : ∀ a₂, ceJ2 mO instO mF 1 a₂ (some !₂[0, 0]) = 0 := fun a₂ ↦ by
    rw [ce_stage2_integral mO instO mF instF 1 a₂ _ (by norm_num [clutterLik])]
    fin_cases a₂ <;> simp [ceTerm, clutterLik]
  have hmin_2 : ∀ z₁,
      IsMinOnUniv (bellmanTwoStepStage2Obj step post 4 a₀ h₀ 0 z₁) (π₂_opt z₁) := by
    intro z₁; refine (isMinOnUniv_iff _ _).mpr fun a₂ ↦ ?_
    simp_rw [hstage2_eq]
    by_cases h0 : z₁ = some !₂[0, 0]
    · subst h0; simp only [π₂_opt, ↓reduceIte]; rw [hJ2_0L 2, hJ2_0L a₂]
      fin_cases a₂ <;> norm_num
    · by_cases h2 : z₁ = some !₂[2, 0]
      · subst h2; simp only [π₂_opt, h0, ↓reduceIte]; rw [hJ2_0R 1, hJ2_0R a₂]
        fin_cases a₂ <;> norm_num
      · have hzero : ∀ b : Fin 3, ceJ2 mO instO mF 0 b z₁ = 0 := fun b ↦ by
          rw [ceJ2]
          have hintegrand : ∀ z₂ : CeObs,
              @mmsGospa _ _ mF 4 (clutterPost mF ![z₁, z₂] ![0, b]) = 0 := fun z₂ ↦ by
            have hlik0 : clutterLik 0 z₁ (some 0) = 0 ∧ clutterLik 0 z₁ (some 1) = 0 := by
              simp [clutterLik, h0, h2]
            have hγ : gammaNorm 1 clutterW (fun j : Fin 2 ↦
                clutterLik (![0, b] j) (![z₁, z₂] j)) = 0 := by
              rw [ce_gammaNorm_eq, Fin.prod_univ_two, Fin.prod_univ_two]
              simp [hlik0.1, hlik0.2]
            have hp0 : clutterPost mF ![z₁, z₂] ![0, b] = 0 := by
              rw [clutterPost, hypMeasure_def]
              have hpp : ∀ o, postProb 1 clutterW (fun j : Fin 2 ↦
                  clutterLik (![0, b] j) (![z₁, z₂] j)) o = 0 := fun o ↦ by
                rw [postProb_def, hγ]; simp
              simp only [hpp, ENNReal.ofReal_zero, zero_smul, Measure.sum_zero]
            rw [hp0]
            exact le_antisymm ((@mmsGospa_le_msGospa _ _ mF 4 0 ∅).trans_eq
              (by rw [@msGospa_def]; simp)) (@mmsGospa_nonneg _ _ mF 4 0)
          simp_rw [hintegrand, integral_zero]
        rw [hzero (π₂_opt z₁), hzero a₂]
  have hpol_0 : @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 0
      π₂_opt = 65 / 81 := by
    rw [← @bellmanOptValue_two_eq_policyCost α (Option α) (Fin 3) _ mF mO step post 4 1
      zero_le_one a₀ h₀ 0 π₂_opt hmin_b0 hmin_2, hbell_opt]
  have hpol_1 : ∀ π₂ : CeObs → Fin 3,
      @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 1 π₂ =
        7 / 10 * (40 / 49 + ![40 / 81, 80 / 203, 4 / 7] (π₂ none)) := by
    intro π₂
    rw [bellmanTwoStepPolicyCost_def]
    have ha : Fin.snoc (α := fun _ ↦ Fin 3) a₀ (1 : Fin 3) = fun _ : Fin 1 ↦ (1 : Fin 3) := by
      ext i; fin_cases i; rfl
    have hz : Fin.snoc (α := fun _ ↦ CeObs) h₀ = fun z₁ (_ : Fin 1) ↦ z₁ := by
      ext z₁ i; fin_cases i; rfl
    rw [ha, ce_step0_integral mO instO 1]
    have hS1 : clutterLik 1 (some !₂[2, 0]) (some 0) + clutterLik 1 (some !₂[2, 0]) (some 1) = 0 :=
      by norm_num [clutterLik]
    have hM1N : mmsGospa 4 (clutterPost mF ![none] ![1]) = 40 / 49 := by
      have hne : (∏ j : Fin 1, clutterLik (![1] j) (![none] j) (some 0)) +
          ∏ j : Fin 1, clutterLik (![1] j) (![none] j) (some 1) ≠ 0 := by
        norm_num [clutterLik]
      rw [clutterPost_mmsGospa_eq mF instF ![none] ![1] hne]
      norm_num [clutterLik]
    have hM1L : mmsGospa 4 (clutterPost mF ![some !₂[0, 0]] ![1]) = 0 := by
      have hne : (∏ j : Fin 1, clutterLik (![1] j) (![some !₂[0, 0]] j) (some 0)) +
          ∏ j : Fin 1, clutterLik (![1] j) (![some !₂[0, 0]] j) (some 1) ≠ 0 := by
        norm_num [clutterLik]
      rw [clutterPost_mmsGospa_eq mF instF ![some !₂[0, 0]] ![1] hne]
      norm_num [clutterLik]
    have hpN : post 0 (Fin.snoc h₀ none) (fun _ : Fin 1 ↦ (1 : Fin 3)) =
        clutterPost mF ![none] ![1] := by
      dsimp [post]; rw [hz]; dsimp only; rw [const_fin1_eq, const_fin1_eq]
    have hpL : post 0 (Fin.snoc h₀ (some !₂[0, 0])) (fun _ : Fin 1 ↦ (1 : Fin 3)) =
        clutterPost mF ![some !₂[0, 0]] ![1] := by
      dsimp [post]; rw [hz]; dsimp only; rw [const_fin1_eq, const_fin1_eq]
    rw [hS1, zero_div, zero_mul, add_zero, hpN, hpL, hM1N, hM1L]
    simp_rw [hstage2_eq, hJ2_1N, hJ2_1L]
    norm_num [clutterLik]
  have hpol_1_const : @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 1
      (fun _ ↦ 1) = 172 / 203 := by
    rw [hpol_1]; norm_num
  have hpol_1_ge : ∀ π₂ : CeObs → Fin 3,
      172 / 203 ≤ @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1
        a₀ h₀ 1 π₂ := by
    intro π₂; rw [hpol_1]; generalize π₂ none = k; fin_cases k <;> norm_num
  exact ⟨hmin_b0, hmin_2, hpol_0, hmin_o1, hpol_1_const, hpol_1_ge⟩

end Papers.arxiv_2308_07088

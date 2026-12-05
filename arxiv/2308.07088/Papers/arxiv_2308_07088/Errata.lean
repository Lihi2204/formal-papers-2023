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

public import Papers.arxiv_2308_07088.BernoulliAnalytical
public import Papers.arxiv_2308_07088.DetectionSampling
public import Papers.arxiv_2308_07088.BaselineMse
public import Papers.arxiv_2308_07088.ClutterCounterexample

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

This module formalizes concrete genuine-carrier counterexamples and exact algebraic/semantic
repairs for the mathematical discrepancies in the compiled source manuscript
`arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`), under
standard Lean axioms:

1. **Line `545` (`Section 4.4`)**: the prose states that `λ_t / γ_t` is the posterior probability
   that a target is *not* present, whereas `λ_t / γ_t = 1 - p(x_0 | z_{1:t}, a_{1:t})` is the
   posterior probability that a target *is* present (`erratum_line545_counterexample`,
   `erratum_line545_repair`).
2. **Eq. `(592)` (`Section 4.4`)**: misplaced parenthesis in `(1 - i_d(x_i, X̂_e) c^2)` instead of
   `(1 - i_d(x_i, X̂_e)) c^2` (`paperEq592Term`, `paperEq592Sum`,
   `erratum_eq592_defect_formula`, `erratum_eq592_counterexample`, `erratum_eq592_repair`).
3. **Eqs. `(620)-(622)` (`Section 4.4`)**: missing total truncated-weight factor
   `∑ i, truncWeight c w x i` on `E_{w_{1:t}}[x(l)]^2` in `\hat{\mathcal{V}}_l(x)`
   (`paperCrossCovCoord`, `paperEq610MsGospa`, `erratum_eq620_excess_formula`,
   `erratum_eq620_counterexample`, `erratum_eq620_repair`).
4. **Eqs. `(1175)` (`Section 6.2.2`) and `(1274)` (`Section 6.3`)**: outer hypothesis index `x_i`
   in place of inner summation index `x_{\underline{i}}` inside the conditional expectation sum
   (`paperEq1175InnerSum`, `erratum_eq1175_counterexample`, `erratum_eq1175_repair`,
   `paperEq1274InnerSum`, `erratum_eq1274_counterexample`, `erratum_eq1274_repair`).
5. **Line `643` (`Section 4.4`)**: candidate-restricted `mmsGospaOn` over `{∅, {X̂_e}}` can be
   strictly larger than unconstrained `mmsGospa` for `n ≥ 2`
   (`mmsGospa_strictly_lt_min_empty_xHatE`, `erratum_line643_scope_repair`).
6. **Footnote (`Section 6.2.1`, lines `1006-1012`)**: claims `min E[Φ] = E[min Φ]` holds *"only
   if Φ is independent of z_t"* and *"the minimum of a sum is greater than the sum of the
   individual minimums"*, whereas equality holds iff a fixed action minimizes `Φ(z_t, ·)` a.e.
   (`erratum_footnote1007_counterexample`, `erratum_footnote1007_repair`,
   `erratum_footnote1007_sum_repair`).
7. **Eqs. `(1184)-(1191)` (`Section 6.2.2`, )**: leaves `a_1` unbound in
   `Pr(s_1 = m | x_i, a_1)` and evaluates `r_1, r_2` along open-loop `(a_1^\star, a_2^\star)`
   instead of closed-loop optimal `\hat{a}_1^\star, \hat{a}_2^\star(z_1, \hat{a}_1^\star)`
   (`paperEq1184DetVal`, `erratum_eq1184_unbound_action_counterexample`,
   `erratum_eq1184_counterexample`, `erratum_eq1184_repair`, `erratum_eq1184_det_repair`).
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section Line545ProseInversion

/-- Counterexample to the Section 4.4 prose claim (line 545) that `λ_t / γ_t` equals the
posterior probability that a target is not present: for `r = 4/5`, `w = ![4/5, 1/5]`, and
constant likelihood `1`, `lambdaNorm / gammaNorm = 4/5 ≠ 1/5 = postProb none`. -/
theorem erratum_line545_counterexample :
    let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
    let r : ℝ := 4 / 5
    let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ _ ↦ 1
    IsProbDist w ∧
      (0 ≤ r ∧ r ≤ 1) ∧
      (∀ j o, 0 ≤ lik j o) ∧
      0 < gammaNorm r w lik ∧
      IsProbDist (postProb r w lik) ∧
      lambdaNorm r w lik / gammaNorm r w lik = 4 / 5 ∧
      postProb r w lik none = 1 / 5 ∧
      lambdaNorm r w lik / gammaNorm r w lik ≠ postProb r w lik none := by
  let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let r : ℝ := 4 / 5
  let lik : Fin 1 → Option (Fin 2) → ℝ := fun _ _ ↦ 1
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
  have hlik : ∀ j o, 0 ≤ lik j o := fun _ _ ↦ by norm_num [lik]
  have hlam : lambdaNorm r w lik = 4 / 5 := by
    rw [lambdaNorm_def, Fin.sum_univ_two]
    simp only [unnormPost_def, bernoulliPrior_some, Fin.prod_univ_one]
    norm_num [r, w, lik]
  have hγ : gammaNorm r w lik = 1 := by
    rw [gammaNorm_eq_add_lambdaNorm, hlam, unnormPost_def, bernoulliPrior_none, Fin.prod_univ_one]
    norm_num [r, lik]
  have hγ_pos : 0 < gammaNorm r w lik := by linarith
  have hpost : IsProbDist (postProb r w lik) :=
    isProbDist_postProb (by norm_num [r]) (by norm_num [r]) hw hlik hγ_pos
  have hdiv : lambdaNorm r w lik / gammaNorm r w lik = 4 / 5 := by
    rw [hlam, hγ, div_one]
  have hnone : postProb r w lik none = 1 / 5 := by
    rw [postProb_def, hγ, div_one, unnormPost_def, bernoulliPrior_none, Fin.prod_univ_one]
    norm_num [r, lik]
  refine ⟨hw, ⟨by norm_num [r], by norm_num [r]⟩, hlik, hγ_pos, hpost, hdiv, hnone, ?_⟩
  change lambdaNorm r w lik / gammaNorm r w lik ≠ postProb r w lik none
  rw [hdiv, hnone]
  norm_num

/-- Sharp repair for Section 4.4 line 545: `λ_t / γ_t` equals `1 - p(x_0 | z_{1:t}, a_{1:t})`
(the posterior probability that a target **is** present). -/
theorem erratum_line545_repair {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (hγ : gammaNorm r w lik ≠ 0) :
    lambdaNorm r w lik / gammaNorm r w lik = 1 - postProb r w lik none :=
  lambdaNorm_div_gammaNorm_eq_one_sub_postProb_none r w lik hγ

/-- Summing target-existing posterior probabilities over `ι` yields
`1 - postProb r w lik none`. -/
theorem erratum_line545_repair_sum {ι : Type*} [Fintype ι] {t : ℕ} (r : ℝ) (w : ι → ℝ)
    (lik : Fin t → Option ι → ℝ) (hγ : gammaNorm r w lik ≠ 0) :
    ∑ i : ι, postProb r w lik (some i) = 1 - postProb r w lik none :=
  (sum_postProb_some_eq_div r w lik).trans (erratum_line545_repair r w lik hγ)

end Line545ProseInversion

section Eq592Parenthesis

/-- Literal particle summand from eq. `(592)`, with the misplaced closing parenthesis
`1 - i_d(x, y) c^2` instead of `(1 - i_d(x, y)) c^2`. -/
noncomputable def paperEq592Term {α : Type*} [PseudoMetricSpace α] (c : ℝ) (x y : α) : ℝ :=
  inCutoff c x y * dist x y ^ 2 + (1 - inCutoff c x y * c ^ 2)

/-- Unfolding formula for `paperEq592Term`. -/
lemma paperEq592Term_def {α : Type*} [PseudoMetricSpace α] (c : ℝ) (x y : α) :
    paperEq592Term c x y = inCutoff c x y * dist x y ^ 2 + (1 - inCutoff c x y * c ^ 2) := by
  rfl

/-- Literal eq. `(592)` MS-GOSPA sum using `paperEq592Term`. -/
noncomputable def paperEq592Sum {α ι : Type*} [PseudoMetricSpace α] [Fintype ι]
    (c : ℝ) (p : Option ι → ℝ) (x : ι → α) (y : α) : ℝ :=
  (c ^ 2 / 2) * p none + ∑ i, paperEq592Term c (x i) y * p (some i)

/-- Unfolding formula for `paperEq592Sum`. -/
lemma paperEq592Sum_def {α ι : Type*} [PseudoMetricSpace α] [Fintype ι]
    (c : ℝ) (p : Option ι → ℝ) (x : ι → α) (y : α) :
    paperEq592Sum c p x y =
      (c ^ 2 / 2) * p none + ∑ i, paperEq592Term c (x i) y * p (some i) := by
  rfl

/-- Exact discrepancy between the literal eq. `(592)` sum and the true `msGospa` error of `{y}`:
every particle contributes an additive offset `(1 - c^2) * p (some i)`, independent of cutoff
membership, giving total excess `(1 - c^2) * (1 - p none)`. -/
theorem erratum_eq592_defect_formula {α ι : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] [Fintype ι]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p) (x : ι → α) (y : α) :
    paperEq592Sum c p x y - msGospa c (hypMeasure p x) {y} = (1 - c ^ 2) * (1 - p none) := by
  rw [paperEq592Sum_def, msGospa_hypMeasure_singleton hc hp x y]
  have hsum : p none + ∑ i : ι, p (some i) = 1 := by
    rw [← Fintype.sum_option]
    exact hp.sum_eq_one
  have hsum' : ∑ i : ι, p (some i) = 1 - p none := by linarith
  calc
    ((c ^ 2 / 2) * p none + ∑ i, paperEq592Term c (x i) y * p (some i)) -
        ((c ^ 2 / 2) * p none +
          ∑ i, (inCutoff c (x i) y * dist (x i) y ^ 2 +
            (1 - inCutoff c (x i) y) * c ^ 2) * p (some i))
      = ∑ i, (paperEq592Term c (x i) y -
          (inCutoff c (x i) y * dist (x i) y ^ 2 +
            (1 - inCutoff c (x i) y) * c ^ 2)) * p (some i) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i, (1 - c ^ 2) * p (some i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [paperEq592Term_def]
          ring
    _ = (1 - c ^ 2) * (1 - p none) := by
          rw [← Finset.mul_sum, hsum']

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` (valid for any
`[MeasurableSingletonClass]` measurable space `mS`, including the Borel `σ`-algebra of
`Metric.gospaMetricSpace`) showing that the literal eq. `(592)` sum evaluates to `-19 / 2`
whereas the true `msGospa` equals `97 / 10`. -/
theorem erratum_eq592_counterexample
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS] :
    let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[11, 6]]
    let p : Option (Fin 2) → ℝ := bernoulliPrior (4 / 5) w
    IsProbDist w ∧
      IsProbDist p ∧
      paperEq592Sum 5 p x (xHatE w x) = -19 / 2 ∧
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x} = 97 / 10 ∧
      paperEq592Sum 5 p x (xHatE w x) ≠
        @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
          (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x} := by
  let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[11, 6]]
  let p : Option (Fin 2) → ℝ := bernoulliPrior (4 / 5) w
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
  have hp : IsProbDist p := isProbDist_bernoulliPrior (by norm_num) (by norm_num) hw
  have hmean :
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x} = 97 / 10 :=
    (bernoulliAnalytical_two_particle_witness mS).2.2.2.2.2
  have hdiff := @erratum_eq592_defect_formula (EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS hms _ 5
    (by norm_num) p hp x (xHatE w x)
  have h592 : paperEq592Sum 5 p x (xHatE w x) = -19 / 2 := by
    have hp0 : p none = 1 / 5 := by simp [p, bernoulliPrior_none]; norm_num
    rw [hmean, hp0] at hdiff
    linarith
  refine ⟨hw, hp, h592, hmean, ?_⟩
  change paperEq592Sum 5 p x (xHatE w x) ≠
    @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x}
  rw [h592, hmean]
  norm_num

/-- Sharp repair for eq. `(592)`: restoring the grouping `(1 - i_d(x_i, X̂_e)) * c^2` gives the
exact `msGospa` error (`msGospa_hypMeasure_xHatE_sum`). -/
theorem erratum_eq592_repair {ι : Type*} [Fintype ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    [MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin d)))]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    msGospa c (hypMeasure p x) {xHatE w x} =
      (c ^ 2 / 2) * p none +
        ∑ i, (inCutoff c (x i) (xHatE w x) * dist (x i) (xHatE w x) ^ 2 +
          (1 - inCutoff c (x i) (xHatE w x)) * c ^ 2) * p (some i) :=
  msGospa_hypMeasure_xHatE_sum hc hp w x

end Eq592Parenthesis

section Eq620TruncatedWeight

/-- Literal coordinate truncated cross-covariance `\hat{\mathcal{V}}_l(x)` from eqs.
`(620)-(622)`, omitting the total truncated weight factor `∑ i, truncWeight c w x i` on
`(xHatE w x l)^2`. -/
noncomputable def paperCrossCovCoord {ι : Type*} [Fintype ι] {d : ℕ} (c : ℝ) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) : ℝ :=
  (∑ i, truncWeight c w x i * x i l ^ 2) +
    (xHatE w x l) ^ 2 -
    2 * (∑ i, truncWeight c w x i * x i l) * (xHatE w x l)

/-- Unfolding formula for `paperCrossCovCoord`. -/
lemma paperCrossCovCoord_def {ι : Type*} [Fintype ι] {d : ℕ} (c : ℝ) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    paperCrossCovCoord c w x l =
      (∑ i, truncWeight c w x i * x i l ^ 2) +
        (xHatE w x l) ^ 2 -
        2 * (∑ i, truncWeight c w x i * x i l) * (xHatE w x l) := by
  rfl

/-- Literal eq. `(610)` MS-GOSPA formula evaluated using `paperCrossCovCoord`. -/
noncomputable def paperEq610MsGospa {ι : Type*} [Fintype ι] {d : ℕ} (c : ℝ)
    (p : Option ι → ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c ^ 2 / 2) * p none +
    (1 - p none) * ((∑ l : Fin d, paperCrossCovCoord c w x l) + c ^ 2 * truncTail c w x)

/-- Unfolding formula for `paperEq610MsGospa`. -/
lemma paperEq610MsGospa_def {ι : Type*} [Fintype ι] {d : ℕ} (c : ℝ)
    (p : Option ι → ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    paperEq610MsGospa c p w x =
      (c ^ 2 / 2) * p none +
        (1 - p none) * ((∑ l : Fin d, paperCrossCovCoord c w x l) +
          c ^ 2 * truncTail c w x) := by
  rfl

/-- Exact algebraic excess between the paper's `paperCrossCovCoord` and the repaired
`crossCovCoord`: missing the factor `∑ i, truncWeight c w x i` produces an exact excess of
`truncTail c w x * xHatE w x l ^ 2`. -/
theorem erratum_eq620_excess_formula {ι : Type*} [Fintype ι] {d : ℕ} (c : ℝ) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    paperCrossCovCoord c w x l - crossCovCoord c w x l =
      truncTail c w x * xHatE w x l ^ 2 := by
  rw [paperCrossCovCoord_def, crossCovCoord_def, truncTail_def]
  ring

/-- Exact excess of `paperEq610MsGospa` relative to `msGospa c (hypMeasure p x) {xHatE w x}`
in arbitrary dimension `d`. -/
theorem erratum_eq620_total_excess {ι : Type*} [Fintype ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    [MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin d)))]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    {w : ι → ℝ} (hw : IsProbDist w) (hpw : ∀ i, p (some i) = (1 - p none) * w i)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    paperEq610MsGospa c p w x - msGospa c (hypMeasure p x) {xHatE w x} =
      (1 - p none) * truncTail c w x * ∑ l : Fin d, xHatE w x l ^ 2 := by
  rw [paperEq610MsGospa_def, msGospa_hypMeasure_xHatE_coord hc hp hw hpw x]
  have hsum :
      (∑ l : Fin d, paperCrossCovCoord c w x l) - ∑ l : Fin d, crossCovCoord c w x l =
        truncTail c w x * ∑ l : Fin d, xHatE w x l ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ erratum_eq620_excess_formula c w x l
  calc
    (c ^ 2 / 2) * p none +
          (1 - p none) * ((∑ l : Fin d, paperCrossCovCoord c w x l) + c ^ 2 * truncTail c w x) -
        ((c ^ 2 / 2) * p none +
          (1 - p none) * ((∑ l : Fin d, crossCovCoord c w x l) + c ^ 2 * truncTail c w x))
      = (1 - p none) * ((∑ l : Fin d, paperCrossCovCoord c w x l) -
          ∑ l : Fin d, crossCovCoord c w x l) := by ring
    _ = (1 - p none) * (truncTail c w x * ∑ l : Fin d, xHatE w x l ^ 2) := by rw [hsum]
    _ = (1 - p none) * truncTail c w x * ∑ l : Fin d, xHatE w x l ^ 2 := by ring

/-- Concrete planar counterexample (valid for any `[MeasurableSingletonClass]` `mS`) showing
that the unscaled eqs. `(620)-(622)` formula gives `paperEq610MsGospa = 589 / 50 ≠ 97 / 10 =
msGospa` when a particle falls outside cutoff `c`. -/
theorem erratum_eq620_counterexample
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS] :
    let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[11, 6]]
    let p : Option (Fin 2) → ℝ := bernoulliPrior (4 / 5) w
    IsProbDist w ∧
      IsProbDist p ∧
      paperEq610MsGospa 5 p w x = 589 / 50 ∧
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x} = 97 / 10 ∧
      paperEq610MsGospa 5 p w x ≠
        @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
          (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x} := by
  let w : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[11, 6]]
  let p : Option (Fin 2) → ℝ := bernoulliPrior (4 / 5) w
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
  have hp : IsProbDist p := isProbDist_bernoulliPrior (by norm_num) (by norm_num) hw
  have hpw : ∀ i : Fin 2, p (some i) = (1 - p none) * w i := fun i ↦ by
    simp [p, bernoulliPrior_some, bernoulliPrior_none]
  have hxHat : xHatE w x = !₂[3, 2] :=
    (bernoulliAnalytical_two_particle_witness mS).2.2.2.1
  have hmean :
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x} = 97 / 10 :=
    (bernoulliAnalytical_two_particle_witness mS).2.2.2.2.2
  have hd0 : dist (x 0) (xHatE w x) ≤ 5 := by
    rw [hxHat, ← sq_le_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have hd1 : 5 < dist (x 1) (xHatE w x) := by
    rw [hxHat, ← sq_lt_sq₀ (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have htail : truncTail 5 w x = 1 / 5 := by
    rw [truncTail_def, Fin.sum_univ_two, truncWeight_def, truncWeight_def,
      inCutoff_of_le hd0, inCutoff_of_gt hd1]
    norm_num [w]
  have hdiff := @erratum_eq620_total_excess (Fin 2) _ 2 mS hms 5 (by norm_num) p hp w hw hpw x
  have hp0 : p none = 1 / 5 := by simp [p, bernoulliPrior_none]; norm_num
  have h610 : paperEq610MsGospa 5 p w x = 589 / 50 := by
    rw [hmean, hp0, htail, Fin.sum_univ_two, hxHat] at hdiff
    norm_num at hdiff
    linarith
  refine ⟨hw, hp, h610, hmean, ?_⟩
  change paperEq610MsGospa 5 p w x ≠
    @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 5
      (@hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x) {xHatE w x}
  rw [h610, hmean]
  norm_num

/-- Sharp repair for eqs. `(610)-(622)` in dimension `2`: scaling the squared-mean term of
`crossCovCoord` by `∑ i, truncWeight c w x i` yields the exact identity
`msGospa_hypMeasure_xHatE_coord_two`. -/
theorem erratum_eq620_repair {ι : Type*} [Fintype ι]
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    (hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS)
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p)
    {w : ι → ℝ} (hw : IsProbDist w) (hpw : ∀ i, p (some i) = (1 - p none) * w i)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS c
        (@hypMeasure (EuclideanSpace ℝ (Fin 2)) ι mS p x) {xHatE w x} =
      (c ^ 2 / 2) * p none +
        (1 - p none) *
          (crossCovCoord c w x 0 + crossCovCoord c w x 1 + c ^ 2 * truncTail c w x) :=
  msGospa_hypMeasure_xHatE_coord_two mS hms hc hp hw hpw x

end Eq620TruncatedWeight

section Eqs1175And1274OuterIndex

private lemma bind_probDist_toMeasure_eq_sum_err {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) :
    hP.toPMF.toMeasure.bind K = Measure.sum fun k : κ ↦ ENNReal.ofReal (P k) • K k := by
  ext s hs
  have hK : Measurable K := measurable_of_countable K
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.sum_apply _ hs]
  have hμ :
      hP.toPMF.toMeasure = Measure.sum fun k : κ ↦ ENNReal.ofReal (P k) • Measure.dirac k := by
    rw [← Measure.sum_smul_dirac hP.toPMF.toMeasure]
    congr 1 with k
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), hP.toPMF_apply]
  conv_lhs => rw [hμ, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, smul_eq_mul]

private lemma integrable_bind_probDist_err {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) {f : Ω → ℝ} (hf : ∀ k, Integrable f (K k)) :
    Integrable f (hP.toPMF.toMeasure.bind K) := by
  rw [bind_probDist_toMeasure_eq_sum_err]
  exact integrable_sum_measure (fun k ↦ (hf k).smul_measure ENNReal.ofReal_ne_top)
    Summable.of_finite

private lemma integral_bind_probDist_err {κ Ω : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : κ → ℝ} (hP : IsProbDist P)
    (K : κ → Measure Ω) {f : Ω → ℝ} (hf : ∀ k, Integrable f (K k)) :
    ∫ z, f z ∂(hP.toPMF.toMeasure.bind K) = ∑ k : κ, P k * ∫ z, f z ∂(K k) := by
  have hint : Integrable f (hP.toPMF.toMeasure.bind K) := integrable_bind_probDist_err hP K hf
  rw [bind_probDist_toMeasure_eq_sum_err] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hP.nonneg k)]

/-- Literal inner conditional sum from eq. `(1175)`, using the outer hypothesis weight
`wHat o_outer` instead of the inner summation variable `o'` (`\underline{i}`). -/
noncomputable def paperEq1175InnerSum {α ι A : Type*} [Fintype ι]
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a₂ : A)
    (wHat : Option ι → ℝ) (o_outer : Option ι) (r₂ : Option ι → Bool → ℝ) : ℝ :=
  ∑ o' : Option ι, ∑ m : Bool,
    wHat o_outer * detProbStep Pd fov x a₂ o' m * r₂ o' m

/-- Unfolding formula for `paperEq1175InnerSum`. -/
lemma paperEq1175InnerSum_def {α ι A : Type*} [Fintype ι]
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a₂ : A)
    (wHat : Option ι → ℝ) (o_outer : Option ι) (r₂ : Option ι → Bool → ℝ) :
    paperEq1175InnerSum Pd fov x a₂ wHat o_outer r₂ =
      ∑ o' : Option ι, ∑ m : Bool,
        wHat o_outer * detProbStep Pd fov x a₂ o' m * r₂ o' m := by
  rfl

/-- Concrete `n = 1` counterexample to eq. `(1175)` (valid for any `[MeasurableSingletonClass]`
`mS`): with posterior weights `1/3` (`none`) and `2/3` (`some 0`), `Pd = 1/2` in FOV, and
constant unit stage cost `1`, `condAmmsGospa_eq_sum` gives `1`, whereas substituting the outer
hypothesis `o_outer = none` yields `2/3 ≠ 1`. -/
theorem erratum_eq1175_counterexample
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 1))))
    [hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 1))) mS] :
    let wHat : Option (Fin 1) → ℝ := fun o ↦ Option.elim o (1 / 3) (fun _ ↦ 2 / 3)
    let fov : Unit → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let condStepLaw : Option (Fin 1) → Bool → Measure Unit := fun _ _ ↦ Measure.dirac ()
    let p_post : Option (Fin 1) → ℝ := bernoulliPrior (1 / 2) (fun _ : Fin 1 ↦ 1)
    let postNext : Unit → Measure (Finset (EuclideanSpace ℝ (Fin 1))) :=
      fun _ ↦ @hypMeasure (EuclideanSpace ℝ (Fin 1)) (Fin 1) mS p_post x
    let h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let nextLaw : Option (Fin 1) → Measure Unit := fun o ↦
      (isProbDist_detProbStep fov x () o h0 h1).toPMF.toMeasure.bind (condStepLaw o)
    IsProbDist wHat ∧
      @ammsGospa (EuclideanSpace ℝ (Fin 1)) _ mS Unit _ 2 postNext
        (condNextMeasLaw wHat nextLaw) = 1 ∧
      paperEq1175InnerSum (1 / 2) fov x () wHat none (fun _ _ ↦ 1) = 2 / 3 ∧
      paperEq1175InnerSum (1 / 2) fov x () wHat none (fun _ _ ↦ 1) ≠
        @ammsGospa (EuclideanSpace ℝ (Fin 1)) _ mS Unit _ 2 postNext
          (condNextMeasLaw wHat nextLaw) := by
  let wHat : Option (Fin 1) → ℝ := fun o ↦ Option.elim o (1 / 3) (fun _ ↦ 2 / 3)
  let fov : Unit → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let condStepLaw : Option (Fin 1) → Bool → Measure Unit := fun _ _ ↦ Measure.dirac ()
  let q₁ : Fin 1 → ℝ := fun _ ↦ 1
  let p_post : Option (Fin 1) → ℝ := bernoulliPrior (1 / 2) q₁
  let postNext : Unit → Measure (Finset (EuclideanSpace ℝ (Fin 1))) :=
    fun _ ↦ @hypMeasure (EuclideanSpace ℝ (Fin 1)) (Fin 1) mS p_post x
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let nextLaw : Option (Fin 1) → Measure Unit := fun o ↦
    (isProbDist_detProbStep fov x () o h0 h1).toPMF.toMeasure.bind (condStepLaw o)
  have hwHat : IsProbDist wHat := by
    rw [isProbDist_iff]
    refine ⟨fun o ↦ ?_, ?_⟩
    · rcases o with _ | i <;> norm_num [wHat]
    · rw [Fintype.sum_option]
      norm_num [wHat]
  have hq₁ : IsProbDist q₁ := isProbDist_const_one
  have hp_post : IsProbDist p_post := isProbDist_bernoulliPrior (by norm_num) (by norm_num) hq₁
  have hxHat : xHatE q₁ x = 0 := by
    ext l
    simp [xHatE_apply, x]
  have hmms :
      @mmsGospa (EuclideanSpace ℝ (Fin 1)) _ mS 2 (postNext ()) = 1 := by
    dsimp only [postNext]
    rw [@mmsGospa_hypMeasure_eq_min_of_const (Fin 1) _ 1 mS hms 2 (by norm_num) p_post hp_post
      q₁ hq₁ x 0 (fun _ ↦ rfl), hxHat]
    have he :
        @msGospa (EuclideanSpace ℝ (Fin 1)) _ mS 2
          (@hypMeasure (EuclideanSpace ℝ (Fin 1)) (Fin 1) mS p_post x) ∅ = 1 := by
      rw [@msGospa_hypMeasure_empty (EuclideanSpace ℝ (Fin 1)) (Fin 1) _ mS hms _ 2 (by norm_num)
        p_post hp_post x]
      norm_num [p_post, bernoulliPrior_none]
    have hs :
        @msGospa (EuclideanSpace ℝ (Fin 1)) _ mS 2
          (@hypMeasure (EuclideanSpace ℝ (Fin 1)) (Fin 1) mS p_post x) {0} = 1 := by
      rw [@msGospa_hypMeasure_singleton (Fin 1) _ (EuclideanSpace ℝ (Fin 1)) _ mS hms 2
        (by norm_num) p_post hp_post x 0]
      simp [p_post, q₁, x]
      norm_num
    rw [he, hs, min_self]
  have hint : ∀ o m,
      Integrable (fun z ↦ @mmsGospa (EuclideanSpace ℝ (Fin 1)) _ mS 2 (postNext z))
        (condStepLaw o m) :=
    fun _ _ ↦ integrable_dirac (by simp [hmms])
  have hamms :
      @ammsGospa (EuclideanSpace ℝ (Fin 1)) _ mS Unit _ 2 postNext
        (condNextMeasLaw wHat nextLaw) = 1 := by
    rw [@condAmmsGospa_eq_sum (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (Fin 1) Unit Unit _ mS _ _ (1 / 2) h0 h1 fov _ x () wHat hwHat nextLaw condStepLaw
      (fun _ ↦ rfl) 2 postNext hint]
    have hint_eq : ∀ o m,
        ∫ z, @mmsGospa (EuclideanSpace ℝ (Fin 1)) _ mS 2 (postNext z) ∂(condStepLaw o m) = 1 :=
      fun _ _ ↦ by simp [condStepLaw, hmms]
    simp_rw [hint_eq, mul_one]
    have hdet_sum : ∀ o : Option (Fin 1),
        ∑ m : Bool, detProbStep (1 / 2) fov x () o m = 1 :=
      fun o ↦ (isProbDist_detProbStep fov x () o h0 h1).sum_eq_one
    simp_rw [hdet_sum, mul_one]
    exact hwHat.sum_eq_one
  have hpaper : paperEq1175InnerSum (1 / 2) fov x () wHat none (fun _ _ ↦ 1) = 2 / 3 := by
    rw [paperEq1175InnerSum_def]
    have hinner : ∀ o' : Option (Fin 1),
        ∑ m : Bool, wHat none * detProbStep (1 / 2) fov x () o' m * 1 = wHat none := by
      intro o'
      simp_rw [mul_one, ← Finset.mul_sum, (isProbDist_detProbStep fov x () o' h0 h1).sum_eq_one,
        mul_one]
    simp_rw [hinner, Fintype.sum_option]
    norm_num [wHat]
  refine ⟨hwHat, hamms, hpaper, ?_⟩
  change paperEq1175InnerSum (1 / 2) fov x () wHat none (fun _ _ ↦ 1) ≠
    @ammsGospa (EuclideanSpace ℝ (Fin 1)) _ mS Unit _ 2 postNext
      (condNextMeasLaw wHat nextLaw)
  rw [hpaper, hamms]
  norm_num

/-- Sharp repair for eq. `(1175)`: indexing the posterior weight by the inner summation
variable `o'` matches the exact conditional AMMS-GOSPA disintegration `condAmmsGospa_eq_sum`. -/
theorem erratum_eq1175_repair {α β ι Z A : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [Fintype ι] [MeasurableSpace Z] {Pd : ℝ} (h0 : 0 ≤ Pd)
    (h1 : Pd ≤ 1) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β) (a₂ : A)
    {wHat : Option ι → ℝ} (hw : IsProbDist wHat) {nextLaw : Option ι → Measure Z}
    {condStepLaw : Option ι → Bool → Measure Z}
    (hnext : ∀ o, nextLaw o =
      (isProbDist_detProbStep fov x a₂ o h0 h1).toPMF.toMeasure.bind (condStepLaw o))
    (c : ℝ) (postNext : Z → Measure (Finset α))
    (hint : ∀ o m, Integrable (fun z_next ↦ mmsGospa c (postNext z_next)) (condStepLaw o m)) :
    ammsGospa c postNext (condNextMeasLaw wHat nextLaw) =
      ∑ o' : Option ι, ∑ m : Bool,
        wHat o' * detProbStep Pd fov x a₂ o' m *
          ∫ z_next, mmsGospa c (postNext z_next) ∂(condStepLaw o' m) := by
  rw [condAmmsGospa_eq_sum h0 h1 fov x a₂ hw hnext c postNext hint]
  refine Finset.sum_congr rfl fun o' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Literal inner conditional sum from eq. `(1274)` (`Section 6.3`), using the outer target index
`i_outer` in `p(x_i | z_1^{ij}(m), x_i ≠ x_0)` instead of the inner summation variable `i'`
(`\underline{i}`). -/
noncomputable def paperEq1274InnerSum {α ι A : Type*} [Fintype ι]
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a₂ : A)
    (wCond : ι → ℝ) (i_outer : ι) (se₂ : ι → Bool → ℝ) : ℝ :=
  ∑ i' : ι, ∑ m : Bool,
    wCond i_outer * detProbStep Pd fov x a₂ (some i') m * se₂ i' m

/-- Unfolding formula for `paperEq1274InnerSum`. -/
lemma paperEq1274InnerSum_def {α ι A : Type*} [Fintype ι]
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → α) (a₂ : A)
    (wCond : ι → ℝ) (i_outer : ι) (se₂ : ι → Bool → ℝ) :
    paperEq1274InnerSum Pd fov x a₂ wCond i_outer se₂ =
      ∑ i' : ι, ∑ m : Bool,
        wCond i_outer * detProbStep Pd fov x a₂ (some i') m * se₂ i' m := by
  rfl

/-- Concrete `n = 2` counterexample to eq. `(1274)`: with conditional weights
`wCond = ![1/4, 3/4]`, `Pd = 1/2` in FOV, and constant unit stage error `1`, the true inner
conditional expectation equals `1`, whereas using outer index `i_outer = 0` yields `1/2 ≠ 1`. -/
theorem erratum_eq1274_counterexample :
    let wCond : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let fov : Unit → Set ℝ := fun _ ↦ Set.univ
    let x : Fin 2 → ℝ := ![0, 1]
    IsProbDist wCond ∧
      (∑ i' : Fin 2, ∑ m : Bool,
        wCond i' * detProbStep (1 / 2) fov x () (some i') m * 1 = 1) ∧
      paperEq1274InnerSum (1 / 2) fov x () wCond 0 (fun _ _ ↦ 1) = 1 / 2 ∧
      paperEq1274InnerSum (1 / 2) fov x () wCond 0 (fun _ _ ↦ 1) ≠
        ∑ i' : Fin 2, ∑ m : Bool,
          wCond i' * detProbStep (1 / 2) fov x () (some i') m * 1 := by
  let wCond : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let fov : Unit → Set ℝ := fun _ ↦ Set.univ
  let x : Fin 2 → ℝ := ![0, 1]
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hw : IsProbDist wCond := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [wCond]
    · norm_num [wCond, Fin.sum_univ_two]
  have hdet_sum : ∀ i' : Fin 2, ∑ m : Bool, detProbStep (1 / 2) fov x () (some i') m = 1 :=
    fun i' ↦ (isProbDist_detProbStep fov x () (some i') h0 h1).sum_eq_one
  have htrue :
      ∑ i' : Fin 2, ∑ m : Bool,
        wCond i' * detProbStep (1 / 2) fov x () (some i') m * 1 = 1 := by
    have hinner : ∀ i' : Fin 2,
        ∑ m : Bool, wCond i' * detProbStep (1 / 2) fov x () (some i') m * 1 = wCond i' := by
      intro i'
      simp_rw [mul_one, ← Finset.mul_sum, hdet_sum i', mul_one]
    simp_rw [hinner]
    exact hw.sum_eq_one
  have hpaper : paperEq1274InnerSum (1 / 2) fov x () wCond 0 (fun _ _ ↦ 1) = 1 / 2 := by
    rw [paperEq1274InnerSum_def]
    have hinner : ∀ i' : Fin 2,
        ∑ m : Bool, wCond 0 * detProbStep (1 / 2) fov x () (some i') m * 1 = wCond 0 := by
      intro i'
      simp_rw [mul_one, ← Finset.mul_sum, hdet_sum i', mul_one]
    simp_rw [hinner, Fin.sum_univ_two]
    norm_num [wCond]
  refine ⟨hw, htrue, hpaper, ?_⟩
  change paperEq1274InnerSum (1 / 2) fov x () wCond 0 (fun _ _ ↦ 1) ≠
    ∑ i' : Fin 2, ∑ m : Bool, wCond i' * detProbStep (1 / 2) fov x () (some i') m * 1
  rw [hpaper, htrue]
  norm_num

/-- Sharp repair for eq. `(1274)` (`Section 6.3`): indexing the target-conditional weight by the
inner summation variable `i'` (`x_{\underline{i}}`) recovers the exact conditional expectation of
`targetCondSqErr (postNext z_next) (estNext z_next)` over the mixture
`Measure.sum fun i' : ι ↦ ENNReal.ofReal (wCond i') • nextLaw i'`. -/
theorem erratum_eq1274_repair {α β ι Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [Fintype ι] [MeasurableSpace Z] {Pd : ℝ} (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1)
    (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β) (a₂ : A)
    {wCond : ι → ℝ} (hw : IsProbDist wCond) {nextLaw : ι → Measure Z}
    {condStepLaw : ι → Bool → Measure Z}
    (hnext : ∀ i', nextLaw i' =
      (isProbDist_detProbStep fov x a₂ (some i') h0 h1).toPMF.toMeasure.bind (condStepLaw i'))
    (postNext : Z → Measure α) (estNext : Z → α)
    (hint : ∀ i' m,
      Integrable (fun z_next ↦ targetCondSqErr (postNext z_next) (estNext z_next))
        (condStepLaw i' m)) :
    ∫ z_next, targetCondSqErr (postNext z_next) (estNext z_next)
        ∂(Measure.sum fun i' : ι ↦ ENNReal.ofReal (wCond i') • nextLaw i') =
      ∑ i' : ι, ∑ m : Bool,
        wCond i' * detProbStep Pd fov x a₂ (some i') m *
          ∫ z_next, targetCondSqErr (postNext z_next) (estNext z_next) ∂(condStepLaw i' m) := by
  have hint_i : ∀ i' : ι,
      Integrable (fun z_next ↦ targetCondSqErr (postNext z_next) (estNext z_next))
        (nextLaw i') := fun i' ↦ by
    rw [hnext i']
    exact integrable_bind_probDist_err (isProbDist_detProbStep fov x a₂ (some i') h0 h1)
      (condStepLaw i') (hint i')
  have hint_sum :
      Integrable (fun z_next ↦ targetCondSqErr (postNext z_next) (estNext z_next))
        (Measure.sum fun i' : ι ↦ ENNReal.ofReal (wCond i') • nextLaw i') :=
    integrable_sum_measure (fun i' ↦ (hint_i i').smul_measure ENNReal.ofReal_ne_top)
      Summable.of_finite
  rw [integral_sum_measure hint_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw.nonneg i'), hnext i',
    integral_bind_probDist_err (isProbDist_detProbStep fov x a₂ (some i') h0 h1) (condStepLaw i')
      (hint i'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Constant-stage specialization of `erratum_eq1274_repair` (`c₀ : ℝ`). -/
theorem erratum_eq1274_repair_const {α ι A : Type*} [Fintype ι]
    {Pd : ℝ} (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    (x : ι → α) (a₂ : A) {wCond : ι → ℝ} (hw : IsProbDist wCond) (c₀ : ℝ) :
    ∑ i' : ι, ∑ m : Bool,
      wCond i' * detProbStep Pd fov x a₂ (some i') m * c₀ = c₀ := by
  have hdet : ∀ i' : ι, ∑ m : Bool, wCond i' * detProbStep Pd fov x a₂ (some i') m * c₀ =
      wCond i' * c₀ := by
    intro i'
    calc
      ∑ m : Bool, wCond i' * detProbStep Pd fov x a₂ (some i') m * c₀
        = (wCond i' * c₀) * ∑ m : Bool, detProbStep Pd fov x a₂ (some i') m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
      _ = wCond i' * c₀ := by
            rw [(isProbDist_detProbStep fov x a₂ (some i') h0 h1).sum_eq_one, mul_one]
  simp_rw [hdet, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

end Eqs1175And1274OuterIndex

section Line643ScopeCheck

/-- Counterexample demonstrating that candidate-restricted minimization over `{∅, {X̂_e}}`
(`Section 4.4`, line `643`) can strictly exceed unconstrained `mmsGospa` as soon as `n ≥ 2`
(valid for any `[MeasurableSingletonClass]` `mS`): with `x₀ = !₂[0, 0]`, `x₁ = !₂[10, 0]`,
`w = ![9/10, 1/10]`, `c = 2`, and `r = 1`, `{x₀}` achieves MS-GOSPA `2/5` while
`min (msGospa ... ∅) (msGospa ... {xHatE w x}) = 13/10`. -/
theorem mmsGospa_strictly_lt_min_empty_xHatE
    (mS : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [hms : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mS] :
    let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[10, 0]]
    let p : Option (Fin 2) → ℝ := bernoulliPrior 1 w
    let μ : Measure (Finset (EuclideanSpace ℝ (Fin 2))) :=
      @hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x
    IsProbDist w ∧
      IsProbDist p ∧
      xHatE w x = !₂[1, 0] ∧
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {x 0} = 2 / 5 ∧
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ∅ = 2 ∧
      @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {xHatE w x} = 13 / 10 ∧
      min (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ∅)
        (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {xHatE w x}) = 13 / 10 ∧
      @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ≤ 2 / 5 ∧
      @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ <
        min (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ∅)
          (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {xHatE w x}) := by
  let w : Fin 2 → ℝ := ![9 / 10, 1 / 10]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[10, 0]]
  let p : Option (Fin 2) → ℝ := bernoulliPrior 1 w
  let μ : Measure (Finset (EuclideanSpace ℝ (Fin 2))) :=
    @hypMeasure (EuclideanSpace ℝ (Fin 2)) (Fin 2) mS p x
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
  have hp : IsProbDist p := isProbDist_bernoulliPrior (by norm_num) (by norm_num) hw
  have hxHat : xHatE w x = !₂[1, 0] := by
    ext l
    fin_cases l <;> norm_num [xHatE_apply, w, x, Fin.sum_univ_two]
  have hd_x0_x0 : dist (x 0) (x 0) ≤ 2 := by simp
  have hd_x1_x0 : 2 < dist (x 1) (x 0) := by
    rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have hx0_err : @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {x 0} = 2 / 5 := by
    rw [@msGospa_hypMeasure_singleton (Fin 2) _ (EuclideanSpace ℝ (Fin 2)) _ mS hms 2
      (by norm_num) p hp x (x 0), Fin.sum_univ_two, inCutoff_of_le hd_x0_x0,
      inCutoff_of_gt hd_x1_x0]
    simp [p, bernoulliPrior_none, bernoulliPrior_some, w]
    norm_num
  have hempty : @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ∅ = 2 := by
    rw [@msGospa_hypMeasure_empty (EuclideanSpace ℝ (Fin 2)) (Fin 2) _ mS hms _ 2 (by norm_num) p
      hp x]
    norm_num [p, bernoulliPrior_none]
  have hd_x0_hat : dist (x 0) (xHatE w x) ≤ 2 := by
    rw [hxHat, ← sq_le_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have hd_x1_hat : 2 < dist (x 1) (xHatE w x) := by
    rw [hxHat, ← sq_lt_sq₀ (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num [x]
  have hhat_err : @msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {xHatE w x} = 13 / 10 := by
    rw [@msGospa_hypMeasure_xHatE_sum (Fin 2) _ 2 mS hms 2 (by norm_num) p hp w x,
      Fin.sum_univ_two, inCutoff_of_le hd_x0_hat, inCutoff_of_gt hd_x1_hat]
    have hd_sq : dist (x 0) (xHatE w x) ^ 2 = 1 := by
      rw [hxHat, EuclideanSpace.dist_sq_eq]
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      norm_num [x]
    rw [hd_sq]
    simp [p, bernoulliPrior_none, bernoulliPrior_some, w]
    norm_num
  have hmin :
      min (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ∅)
        (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {xHatE w x}) = 13 / 10 := by
    rw [hempty, hhat_err]
    norm_num
  have hmms_le : @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ≤ 2 / 5 := by
    rw [← hx0_err]
    exact @mmsGospa_le_msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {x 0}
  have hmms_lt :
      @mmsGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ <
        min (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ ∅)
          (@msGospa (EuclideanSpace ℝ (Fin 2)) _ mS 2 μ {xHatE w x}) := by
    linarith [hmms_le, hmin]
  exact ⟨hw, hp, hxHat, hx0_err, hempty, hhat_err, hmin, hmms_le, hmms_lt⟩

/-- Scope repair for Section 4.4 line 643: the minimum of eqs. `(580)` and `(610)` equals the
candidate-restricted optimum `mmsGospaOn` over `{∅, {X̂_e}}` (and equals unconstrained `mmsGospa`
when `[Unique ι]`). -/
theorem erratum_line643_scope_repair {ι : Type*} [Fintype ι] {d : ℕ}
    [MeasurableSpace (Finset (EuclideanSpace ℝ (Fin d)))]
    (c : ℝ) (p : Option ι → ℝ) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    mmsGospaOn c (hypMeasure p x)
        ({∅, {xHatE w x}} : Set (Finset (EuclideanSpace ℝ (Fin d)))) =
      min (msGospa c (hypMeasure p x) ∅) (msGospa c (hypMeasure p x) {xHatE w x}) :=
  mmsGospaOn_hypMeasure_pair c p w x

end Line643ScopeCheck

section Footnote1007Interchange

/-- Concrete `Bool × Bool` counterexample to the Section 6.2.1 footnote (`lines 1006-1012`,
valid for any `[MeasurableSingletonClass]` `mΩ`): `Φ z b = (if z then 1 else 0) +
(if b then 1 else 0)` depends strictly on `z` for every `b : Bool`, yet achieves equality in
both `∫ z, ⨅ b, Φ z b ∂μ = ⨅ b, ∫ z, Φ z b ∂μ = 1/2` and
`∑ z, ⨅ b, Φ z b = ⨅ b, ∑ z, Φ z b = 1` (refuting both *"only if independent of `z_t`"* and
*"the minimum of a sum is greater than the sum of the individual minimums"*). -/
theorem erratum_footnote1007_counterexample
    (mΩ : MeasurableSpace Bool) [instΩ : @MeasurableSingletonClass Bool mΩ] :
    let μ : Measure Bool :=
      (2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ false +
        (2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ true
    let Φ : Bool → Bool → ℝ := fun z b ↦ (if z then 1 else 0) + (if b then 1 else 0)
    @IsProbabilityMeasure Bool mΩ μ ∧
      (∀ b : Bool, Φ false b ≠ Φ true b) ∧
      @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ ⨅ b : Bool, Φ z b) = 1 / 2 ∧
      (⨅ b : Bool, @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ Φ z b)) = 1 / 2 ∧
      @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ ⨅ b : Bool, Φ z b) =
        (⨅ b : Bool, @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ Φ z b)) ∧
      (∑ z : Bool, ⨅ b : Bool, Φ z b) = 1 ∧
      (⨅ b : Bool, ∑ z : Bool, Φ z b) = 1 ∧
      (⨅ b : Bool, ∑ z : Bool, Φ z b) = ∑ z : Bool, ⨅ b : Bool, Φ z b := by
  let _ := mΩ
  let _ := instΩ
  let μ : Measure Bool :=
    (2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ false +
      (2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ true
  let Φ : Bool → Bool → ℝ := fun z b ↦ (if z then 1 else 0) + (if b then 1 else 0)
  have hprob : @IsProbabilityMeasure Bool mΩ μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← one_div, ENNReal.add_halves 1]
  have hdep : ∀ b : Bool, Φ false b ≠ Φ true b := fun b ↦ by cases b <;> norm_num [Φ]
  have hmin_z : ∀ z : Bool, (⨅ b : Bool, Φ z b) = if z then 1 else 0 := fun z ↦ by
    refine le_antisymm
      (ciInf_le_of_le (Finite.bddBelow_range _) false (by cases z <;> norm_num [Φ]))
      (le_ciInf fun b ↦ by cases z <;> cases b <;> norm_num [Φ])
  have hint_mu : ∀ f : Bool → ℝ,
      @MeasureTheory.integral Bool ℝ _ _ mΩ μ f = (1 / 2) * f false + (1 / 2) * f true := by
    intro f
    have hinv : (2 : ENNReal)⁻¹ ≠ ⊤ := by norm_num
    have hf : Integrable f ((2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ false) :=
      (integrable_dirac eNorm_lt_top).smul_measure hinv
    have ht : Integrable f ((2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ true) :=
      (integrable_dirac eNorm_lt_top).smul_measure hinv
    rw [show μ = (2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ false +
        (2 : ENNReal)⁻¹ • @Measure.dirac Bool mΩ true from rfl,
      integral_add_measure hf ht, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hLHS : @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ ⨅ b : Bool, Φ z b) = 1 / 2 := by
    rw [hint_mu]; simp_rw [hmin_z]; norm_num
  have hRHS : (⨅ b : Bool, @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ Φ z b)) = 1 / 2 := by
    have hval : ∀ b : Bool,
        @MeasureTheory.integral Bool ℝ _ _ mΩ μ (fun z ↦ Φ z b) =
          1 / 2 + (if b then 1 else 0) := fun b ↦ by
      rw [hint_mu]; cases b <;> norm_num [Φ]
    refine le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) false (by rw [hval false]; simp))
      (le_ciInf fun b ↦ by rw [hval b]; cases b <;> norm_num)
  have hsum_inf : (∑ z : Bool, ⨅ b : Bool, Φ z b) = 1 := by
    simp_rw [hmin_z]; rw [Fintype.sum_bool]; norm_num
  have hinf_sum : (⨅ b : Bool, ∑ z : Bool, Φ z b) = 1 := by
    have hval : ∀ b : Bool, (∑ z : Bool, Φ z b) = 1 + 2 * (if b then 1 else 0) := fun b ↦ by
      rw [Fintype.sum_bool]; cases b <;> norm_num [Φ]
    refine le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) false (by rw [hval false]; simp))
      (le_ciInf fun b ↦ by rw [hval b]; cases b <;> norm_num)
  exact ⟨hprob, hdep, hLHS, hRHS, by linarith, hsum_inf, hinf_sum, by linarith⟩

/-- Sharp repair for the Section 6.2.1 footnote (`lines 1006-1012`): for finite `B`,
`∫ ω, (⨅ b, Φ ω b) ∂μ ≤ ⨅ b, ∫ ω, Φ ω b ∂μ`, with equality if and only if some fixed choice
`b₀ : B` minimizes `Φ ω` almost everywhere with respect to `μ`. -/
theorem erratum_footnote1007_repair {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite B] [Nonempty B] {Φ : Ω → B → ℝ} (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ) :
    (∫ ω, (⨅ b : B, Φ ω b) ∂μ ≤ ⨅ b : B, ∫ ω, Φ ω b ∂μ) ∧
      (∫ ω, (⨅ b : B, Φ ω b) ∂μ = ⨅ b : B, ∫ ω, Φ ω b ∂μ ↔
        ∃ b₀ : B, ∀ᵐ ω ∂μ, ∀ b : B, Φ ω b₀ ≤ Φ ω b) :=
  ⟨iInf_integral_ge_integral_iInf_finite hΦ, iInf_integral_eq_integral_iInf_iff_exists_ae_min hΦ⟩

/-- Finite-sum specialization of `erratum_footnote1007_repair` directly addressing *"the minimum
of a sum is greater than the sum of the individual minimums"* (`lines 1011-1012`): `≤` always
holds (with `≥` in the reverse direction), with equality iff a single `b₀` minimizes every
summand simultaneously. -/
theorem erratum_footnote1007_sum_repair {Ω B : Type*} [Fintype Ω] [Finite B] [Nonempty B]
    (Φ : Ω → B → ℝ) :
    (∑ ω : Ω, ⨅ b : B, Φ ω b) ≤ (⨅ b : B, ∑ ω : Ω, Φ ω b) ∧
      ((∑ ω : Ω, ⨅ b : B, Φ ω b) = (⨅ b : B, ∑ ω : Ω, Φ ω b) ↔
        ∃ b₀ : B, ∀ ω : Ω, ∀ b : B, Φ ω b₀ ≤ Φ ω b) := by
  have hle : (∑ ω : Ω, ⨅ b : B, Φ ω b) ≤ ⨅ b : B, ∑ ω : Ω, Φ ω b :=
    le_ciInf fun b ↦ Finset.sum_le_sum fun ω _ ↦ ciInf_le (Finite.bddBelow_range _) b
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨b₀, hb₀⟩ ↦ le_antisymm hle ?_⟩⟩
  · have : Fintype B := Fintype.ofFinite B
    obtain ⟨b₀, _, hb₀⟩ :=
      Finset.exists_min_image Finset.univ (fun b ↦ ∑ ω : Ω, Φ ω b) Finset.univ_nonempty
    have hmin : (∑ ω : Ω, Φ ω b₀) = ⨅ b : B, ∑ ω : Ω, Φ ω b :=
      le_antisymm (le_ciInf fun b ↦ hb₀ b (Finset.mem_univ b))
        (ciInf_le (Finite.bddBelow_range _) b₀)
    have hzero : ∑ ω : Ω, (Φ ω b₀ - ⨅ b : B, Φ ω b) = 0 := by
      rw [Finset.sum_sub_distrib, heq, hmin, sub_self]
    have hzero_each : ∀ ω ∈ (Finset.univ : Finset Ω), Φ ω b₀ - ⨅ b : B, Φ ω b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦
        sub_nonneg.mpr (ciInf_le (Finite.bddBelow_range _) b₀)).mp hzero
    refine ⟨b₀, fun ω b ↦ ?_⟩
    rw [sub_eq_zero.mp (hzero_each ω (Finset.mem_univ ω))]
    exact ciInf_le (Finite.bddBelow_range _) b
  · refine (ciInf_le (Finite.bddBelow_range _) b₀).trans_eq ?_
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    exact le_antisymm (le_ciInf (hb₀ ω)) (ciInf_le (Finite.bddBelow_range _) b₀)

end Footnote1007Interchange

section Eq1184TwoStepOptimalCost

/-- Literal detection-disintegrated formula from eqs. `(1184)-(1191)` (`Section 6.2.2`,
), keeping the unbound step-1 detection action `a₁_det` distinct from the
evaluation actions `(a₁_eval, π₂_eval)` used inside `r₁, r₂`. -/
noncomputable def paperEq1184DetVal {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁_det a₁_eval : A) (π₂_eval : Z → A) : ℝ :=
  ∑ o : Option ι, ∑ m : Bool,
    p o * detProbStep Pd₁ fov x a₁_det o m *
      ∫ z₁,
        (r₁ z₁ a₁_eval +
          lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁_eval z₁ (π₂_eval z₁))
        ∂(condStep1Law a₁_det o m)

/-- Unfolding formula for `paperEq1184DetVal`. -/
lemma paperEq1184DetVal_def {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam Pd₁ Pd₂ : ℝ) (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    (p : Option ι → ℝ) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    (condStep1Law : A → Option ι → Bool → Measure Z)
    (condStep2Law : A → Z → A → Option ι → Bool → Measure Z)
    (a₁_det a₁_eval : A) (π₂_eval : Z → A) :
    paperEq1184DetVal lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁_det a₁_eval
        π₂_eval =
      ∑ o : Option ι, ∑ m : Bool,
        p o * detProbStep Pd₁ fov x a₁_det o m *
          ∫ z₁,
            (r₁ z₁ a₁_eval +
              lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁_eval z₁ (π₂_eval z₁))
            ∂(condStep1Law a₁_det o m) := by
  rfl

/-- Concrete counterexample to the unbound `a_1` in line `1185` (`Pr(s_1 = m | x_i, a_1)`):
even on a single known target where `(a₁^\star, a₂^\star) = (\hat{a}_1^\star, \hat{a}_2^\star) =
(1, fun _ ↦ 1)` attains optimal value `0`, instantiating the unbound detection action as
`a₁_det = 0` yields `paperEq1184DetVal ... 0 1 (fun _ ↦ 1) = 2 ≠ 0`. -/
theorem erratum_eq1184_unbound_action_counterexample
    (mZ : MeasurableSpace Bool) [instZ : @MeasurableSingletonClass Bool mZ] :
    let fov : Fin 2 → Set ℝ := fun a ↦ if a = 1 then Set.univ else ∅
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let p : Option (Fin 1) → ℝ := bernoulliPrior 1 (fun _ ↦ 1)
    let wHat : Bool → Fin 2 → Option (Fin 1) → ℝ := fun _ _ ↦ p
    let r₁ : Bool → Fin 2 → ℝ := fun z _ ↦ if z then 0 else 1
    let r₂ : Bool → Bool → Fin 2 → Fin 2 → ℝ :=
      fun z₁ _ _ a₂ ↦ if z₁ then 0 else if a₂ = 1 then 1 else 2
    let condStep1Law : Fin 2 → Option (Fin 1) → Bool → Measure Bool :=
      fun _ _ m ↦ @Measure.dirac Bool mZ m
    let condStep2Law : Fin 2 → Bool → Fin 2 → Option (Fin 1) → Bool → Measure Bool :=
      fun _ _ _ _ m ↦ @Measure.dirac Bool mZ m
    let dec : ∀ a, DecidablePred (· ∈ fov a) := fun a z ↦ Classical.propDecidable (z ∈ fov a)
    @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
        condStep1Law condStep2Law 1 = 0 ∧
      @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
        condStep1Law condStep2Law 0 = 2 ∧
      (⨅ a₁ : Fin 2,
        @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
          condStep1Law condStep2Law a₁) = 0 ∧
      @detTwoStepPolicyCost ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
        condStep1Law condStep2Law 1 (fun _ ↦ 1) = 0 ∧
      @paperEq1184DetVal ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
        condStep1Law condStep2Law 0 1 (fun _ ↦ 1) = 2 ∧
      @paperEq1184DetVal ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
        condStep1Law condStep2Law 0 1 (fun _ ↦ 1) ≠
        (⨅ a₁ : Fin 2,
          @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
            condStep1Law condStep2Law a₁) := by
  let _ := mZ
  let _ := instZ
  let fov : Fin 2 → Set ℝ := fun a ↦ if a = 1 then Set.univ else ∅
  let x : Fin 1 → ℝ := fun _ ↦ 0
  let p : Option (Fin 1) → ℝ := bernoulliPrior 1 (fun _ ↦ 1)
  let wHat : Bool → Fin 2 → Option (Fin 1) → ℝ := fun _ _ ↦ p
  let r₁ : Bool → Fin 2 → ℝ := fun z _ ↦ if z then 0 else 1
  let r₂ : Bool → Bool → Fin 2 → Fin 2 → ℝ :=
    fun z₁ _ _ a₂ ↦ if z₁ then 0 else if a₂ = 1 then 1 else 2
  let condStep1Law : Fin 2 → Option (Fin 1) → Bool → Measure Bool :=
    fun _ _ m ↦ @Measure.dirac Bool mZ m
  let condStep2Law : Fin 2 → Bool → Fin 2 → Option (Fin 1) → Bool → Measure Bool :=
    fun _ _ _ _ m ↦ @Measure.dirac Bool mZ m
  let dec : ∀ a, DecidablePred (· ∈ fov a) := fun a z ↦ Classical.propDecidable (z ∈ fov a)
  have hnot0 : x 0 ∉ fov 0 := by simp [fov]
  have hmem1 : x 0 ∈ fov 1 := by simp [fov]
  have hcond : ∀ a₁ z₁ a₂,
      @detTwoStepCondObj ℝ (Fin 1) Bool (Fin 2) _ mZ 0 fov dec x wHat r₂ condStep2Law a₁ z₁ a₂ =
        if z₁ then 0 else if a₂ = 1 then 1 else 2 := by
    intro a₁ z₁ a₂
    rw [detTwoStepCondObj_def, Fintype.sum_option, Fin.sum_univ_one]
    cases z₁ <;> fin_cases a₂ <;> simp [p, wHat, bernoulliPrior_none, bernoulliPrior_some,
      condStep2Law, r₂, @detProbStep_some_of_notMem _ _ _ _ _ dec _ _ _ hnot0,
      @detProbStep_some_of_mem _ _ _ _ _ dec _ _ _ hmem1]
  have hinf2 : ∀ a₁ z₁,
      (⨅ a₂ : Fin 2,
        @detTwoStepCondObj ℝ (Fin 1) Bool (Fin 2) _ mZ 0 fov dec x wHat r₂ condStep2Law a₁ z₁ a₂) =
        if z₁ then 0 else 1 := by
    intro a₁ z₁
    simp_rw [hcond a₁ z₁]
    cases z₁
    · refine le_antisymm
        (ciInf_le_of_le (Finite.bddBelow_range _) 1 (by norm_num))
        (le_ciInf fun a₂ ↦ by fin_cases a₂ <;> norm_num)
    · simp
  have hbell1 : @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
      condStep1Law condStep2Law 1 = 0 := by
    rw [detTwoStepBellmanObj_def, Fintype.sum_option, Fin.sum_univ_one, Fintype.sum_bool]
    simp [p, bernoulliPrior_none, bernoulliPrior_some, hinf2, condStep1Law, r₁,
      @detProbStep_some_of_mem _ _ _ _ _ dec _ _ _ hmem1]
  have hbell0 : @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
      condStep1Law condStep2Law 0 = 2 := by
    rw [detTwoStepBellmanObj_def, Fintype.sum_option, Fin.sum_univ_one, Fintype.sum_bool]
    simp [p, bernoulliPrior_none, bernoulliPrior_some, hinf2, condStep1Law, r₁,
      @detProbStep_some_of_notMem _ _ _ _ _ dec _ _ _ hnot0]; norm_num
  have hopt :
      (⨅ a₁ : Fin 2,
        @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
          condStep1Law condStep2Law a₁) = 0 := by
    refine le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) 1 hbell1.le)
      (le_ciInf fun a₁ ↦ ?_)
    fin_cases a₁ <;> [exact hbell0.ge.trans' (by norm_num); exact hbell1.ge]
  have hpol : @detTwoStepPolicyCost ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
      condStep1Law condStep2Law 1 (fun _ ↦ 1) = 0 := by
    rw [detTwoStepPolicyCost_def, Fintype.sum_option, Fin.sum_univ_one, Fintype.sum_bool]
    simp [p, bernoulliPrior_none, bernoulliPrior_some, hcond, condStep1Law, r₁,
      @detProbStep_some_of_mem _ _ _ _ _ dec _ _ _ hmem1]
  have hbad : @paperEq1184DetVal ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
      condStep1Law condStep2Law 0 1 (fun _ ↦ 1) = 2 := by
    rw [paperEq1184DetVal_def, Fintype.sum_option, Fin.sum_univ_one, Fintype.sum_bool]
    simp [p, bernoulliPrior_none, bernoulliPrior_some, hcond, condStep1Law, r₁,
      @detProbStep_some_of_notMem _ _ _ _ _ dec _ _ _ hnot0]; norm_num
  refine ⟨hbell1, hbell0, hopt, hpol, hbad, ?_⟩
  change @paperEq1184DetVal ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
      condStep1Law condStep2Law 0 1 (fun _ ↦ 1) ≠
    ⨅ a₁ : Fin 2,
      @detTwoStepBellmanObj ℝ (Fin 1) Bool (Fin 2) _ mZ 1 1 0 fov dec x p wHat r₁ r₂
        condStep1Law condStep2Law a₁
  rw [hbad, hopt]; norm_num

/-- Genuine `T = 2` Bayesian sensor-control counterexample (on `clutterStepKernel` /
`clutterPost` from `ClutterCounterexample.lean`) disproving Section 6.2.2 eqs. `(1184)-(1191)`:
open-loop optimal actions `(a₁^\star, a₂^\star) = (1, 1)` evaluate `bellmanTwoStepPolicyCost` to
`172/203`, and in fact EVERY second-step policy `π₂` paired with `a₁^\star = 1` strictly
overestimates `\hat{V}_{1:2}^\star = 65/81` (whereas the closed-loop Bellman policy `(0, π₂_opt)`
attains `65/81`). -/
theorem erratum_eq1184_counterexample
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
    @bellmanOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2) a₀ h₀ =
        65 / 81 ∧
      IsMinOnUniv (openLoopFirstObj step 2 (by omega) post 4 1) 1 ∧
      @openLoopOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2) a₀ h₀ =
        172 / 203 ∧
      @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 0 π₂_opt =
        65 / 81 ∧
      @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 1
          (fun _ ↦ 1) = 172 / 203 ∧
      ∀ π₂ : Option α → Fin 3,
        @bellmanOptValue α (Option α) (Fin 3) _ mF mO step 2 post 4 1 0 (Nat.zero_le 2) a₀ h₀ <
          @bellmanTwoStepPolicyCost α (Option α) (Fin 3) _ mF mO step post 4 1 a₀ h₀ 1 π₂ := by
  obtain ⟨_, _, _, _, _, hbell_opt, hopen_opt⟩ := clutter_counterexample_values mO mF
  obtain ⟨_, _, hpol0, ho1, hpol1, hpol_ge⟩ := clutter_policyCost_separation mO mF
  refine ⟨hbell_opt, ho1, hopen_opt, hpol0, hpol1, fun π₂ ↦ ?_⟩
  linarith [hbell_opt, hpol_ge π₂]

/-- Sharp repair for eqs. `(1184)-(1191)` on arbitrary Markov kernels (`Section 6.2.1–6.2.2`):
`\hat{V}_{1:2}^\star` is attained by the closed-loop Bellman policy `(a₁hat, π₂_hat)` where
`a₁hat` minimizes `bellmanFirstObj` and `π₂_hat z₁` minimizes `bellmanTwoStepStage2Obj`
given `(a₁hat, z₁)`. -/
theorem erratum_eq1184_repair {α Z A : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [MeasurableSpace Z]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z)
    (a₁hat : A) (π₂_hat : Z → A)
    (ha₁ : IsMinOnUniv (bellmanFirstObj step 2 (by omega) post c lam) a₁hat)
    (ha₂ : ∀ z₁, IsMinOnUniv (bellmanTwoStepStage2Obj step post c a₀ h₀ a₁hat z₁) (π₂_hat z₁)) :
    bellmanOptValue step 2 post c lam 0 (Nat.zero_le 2) a₀ h₀ =
      bellmanTwoStepPolicyCost step post c lam a₀ h₀ a₁hat π₂_hat :=
  bellmanOptValue_two_eq_policyCost step post c hlam a₀ h₀ a₁hat π₂_hat ha₁ ha₂

/-- Detection-disintegrated sharp repair for eqs. `(1184)-(1191)`: using closed-loop Bellman
minimizers `(a₁hat, a₂hat)` (`detTwoStepBellman_eq_policyCost`) recovers both the Bellman optimal
value and its doubly-disintegrated `marginalMeasLaw` / `condNextMeasLaw` expectation. -/
theorem erratum_eq1184_det_repair {β ι Z A : Type*} [Fintype ι] [MeasurableSpace Z]
    (lam : ℝ) {Pd₁ Pd₂ : ℝ} (hPd₁0 : 0 ≤ Pd₁) (hPd₁1 : Pd₁ ≤ 1)
    (hPd₂0 : 0 ≤ Pd₂) (hPd₂1 : Pd₂ ≤ 1)
    (fov : A → Set β) [∀ a, DecidablePred (· ∈ fov a)] (x : ι → β)
    {p : Option ι → ℝ} (hp : IsProbDist p) (wHat : Z → A → Option ι → ℝ)
    (r₁ : Z → A → ℝ) (r₂ : Z → Z → A → A → ℝ)
    {step1Law : Option ι → Measure Z} {condStep1Law : A → Option ι → Bool → Measure Z}
    {step2Law : Z → Option ι → Measure Z}
    {condStep2Law : A → Z → A → Option ι → Bool → Measure Z}
    {a₁hat : A} {a₂hat : A → Z → A}
    (ha₁ : ∀ a₁ : A,
      detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁hat ≤
        detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁)
    (ha₂ : ∀ a₁ : A, ∀ z₁ : Z, ∀ a₂ : A,
      detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ (a₂hat a₁ z₁) ≤
        detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁ z₁ a₂)
    (hw : ∀ z₁, IsProbDist (wHat z₁ a₁hat))
    (hstep1 : ∀ o, step1Law o =
      (isProbDist_detProbStep fov x a₁hat o hPd₁0 hPd₁1).toPMF.toMeasure.bind
        (condStep1Law a₁hat o))
    (hstep2 : ∀ z₁ o', step2Law z₁ o' =
      (isProbDist_detProbStep fov x (a₂hat a₁hat z₁) o' hPd₂0 hPd₂1).toPMF.toMeasure.bind
        (condStep2Law a₁hat z₁ (a₂hat a₁hat z₁) o'))
    (hint1 : ∀ o m, Integrable
      (fun z₁ ↦ r₁ z₁ a₁hat +
        lam * detTwoStepCondObj Pd₂ fov x wHat r₂ condStep2Law a₁hat z₁ (a₂hat a₁hat z₁))
      (condStep1Law a₁hat o m))
    (hint2 : ∀ z₁ o' m', Integrable (fun z₂ ↦ r₂ z₁ z₂ a₁hat (a₂hat a₁hat z₁))
      (condStep2Law a₁hat z₁ (a₂hat a₁hat z₁) o' m')) :
    (⨅ a₁ : A, detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁) =
        detTwoStepPolicyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law
          a₁hat (a₂hat a₁hat) ∧
      (⨅ a₁ : A, detTwoStepBellmanObj lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law a₁) =
        ∫ z₁,
          (r₁ z₁ a₁hat +
            lam * ∫ z₂, r₂ z₁ z₂ a₁hat (a₂hat a₁hat z₁)
              ∂(condNextMeasLaw (wHat z₁ a₁hat) (step2Law z₁)))
          ∂(marginalMeasLaw p step1Law) :=
  ⟨detTwoStepBellman_eq_policyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law ha₁ ha₂,
    (detTwoStepBellman_eq_policyCost lam Pd₁ Pd₂ fov x p wHat r₁ r₂ condStep1Law condStep2Law
      ha₁ ha₂).trans
      (detTwoStepPolicyCost_eq_amms lam hPd₁0 hPd₁1 hPd₂0 hPd₂1 fov x hp wHat r₁ r₂ a₁hat
        (a₂hat a₁hat) hw hstep1 hstep2 hint1 hint2)⟩

end Eq1184TwoStepOptimalCost

end Papers.arxiv_2308_07088

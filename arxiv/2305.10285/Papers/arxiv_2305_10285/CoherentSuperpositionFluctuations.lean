module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import Papers.arxiv_2305_10285.CoherentSuperposition

/-!
# Coherent-Superposition Higher Cumulants, Relative Fluctuations, and Fig. 8

Formalizes Section III.F and Figure 8 (`AVSKLMK0.2.0.5.pdf`) of El Makouri, Slaoui, and Ahl
Laamara (`arXiv:2305.10285v1`), covering:

* Closed-form second, third, and fourth cumulants (`varQMCS`, `cum3QMCS`, `cum4QMCS`,
  `moment2WCS`, `moment3WCS`, `moment4WCS`, `varWCS`, `cum3WCS`, `cum4WCS`) and their
  verification against `ProbabilityTheory.cumulant` on `csPathMeasure`.
* Negative-temperature RF invariance (`varWCS_neg_beta`, `rfWCS_neg_beta`), adiabatic/full-swap
  RF equality at `δ = ζ = 0` and `δ = ζ = 1` (`rfWCS_sym_zero_eq_one`), `θ`-monotonicity of
  extracted work (`avgWCS_sym_theta_mono`), variance growth with `θ` and `δ`
  (`varWCS_increase_theta_witness`), and RF divergence at zeros of `avgWCS`
  (`rfWCS_tendsto_atTop_of_root`).
* Positive-work threshold ordering `δ_c^+ < δ_c^0 < δ_c^-` (`cs_threshold_delta_order`), exact
  quadratic roots matching Figure 8 (`(0.070290, 0.10685, 0.20871)` at `θ = 0.2` and
  `(0.17712, 0.25, 0.36603)` at `θ = 0.5`), RF ordering and reversal across `β ≠ 0`
  (`rfWCS_compare_small_and_reversal`), and negative-temperature work maximization at `|-⟩_c` and
  `δ = 1` (`avgWCS_neg_beta_max_at_false_one`).
* Strict heat-engine violations of the universal third- and fourth-cumulant ratio bounds
  `symEtaCS^n ≤ κ_n(W)/κ_n(Q_M) < 1` for both `|+⟩_c` and `|-⟩_c` Fourier post-selections
  (`exists_cs_true_cum3_cum4_violations`, `exists_cs_false_cum3_cum4_violations`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Section III.F (lines 794–810) and Figure 8
  (`AVSKLMK0.2.0.5.pdf`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Papers.arxiv_2305_10285

namespace Papers.arxiv_2305_10285

/-! ### Auxiliary hyperbolic, algebraic, and effective-`θ` helpers -/

private lemma tanh_pos_of_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  refine div_pos ?_ (Real.cosh_pos x)
  linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma tanh_ne_zero' {x : ℝ} (hx : x ≠ 0) : Real.tanh x ≠ 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hpos := tanh_pos_of_pos' (neg_pos.mpr h)
    rw [Real.tanh_neg] at hpos
    linarith
  · exact (hx rfl).elim
  · exact (tanh_pos_of_pos' h).ne'

private lemma tanh_half_log_three' : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he_sq : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have he_pos : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  generalize Real.exp (Real.log 3 / 2) = e at he_sq he_pos ⊢
  field_simp
  linarith

private lemma sqrt_half_mul_half : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma csProjProb_false_half : csProjProb (1 / 2) false = 1 / 4 :=
  csProjProb_false_at_half

private lemma csProjProb_true_half : csProjProb (1 / 2) true = 3 / 4 := by
  rw [csProjProb_def, sqrt_half_mul_half]
  simp only [↓reduceIte, one_mul]
  norm_num

private lemma sqrt_tenth_mul_nine_tenths :
    Real.sqrt ((1 / 10 : ℝ) * (1 - 1 / 10)) = 3 / 10 := by
  rw [show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma csProjProb_true_tenth : csProjProb (1 / 10) true = 13 / 20 := by
  rw [csProjProb_def, sqrt_tenth_mul_nine_tenths]
  simp only [↓reduceIte, one_mul]
  norm_num

private lemma two_mul_csProjProb_ne_zero (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    2 * csProjProb α s ≠ 0 := by
  linarith [csProjProb_pos α hα0 hα1 s]

private lemma two_mul_csProjProb_pos (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    0 < 2 * csProjProb α s := by
  linarith [csProjProb_pos α hα0 hα1 s]

private lemma gibbsPop_zero_eq_tanh' (β ν : ℝ) : gibbsPop β ν 0 = (1 - Real.tanh (β * ν)) / 2 :=
  by linarith [gibbsPop_zero_add_one β ν, gibbsPop_one_sub_zero β ν]

private lemma gibbsPop_one_eq_tanh' (β ν : ℝ) : gibbsPop β ν 1 = (1 + Real.tanh (β * ν)) / 2 :=
  by linarith [gibbsPop_zero_add_one β ν, gibbsPop_one_sub_zero β ν]

private lemma csPathProb_eq_pathProb_eff (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ δ ζ θ : ℝ) (ω : CyclePath) :
    csPathProb s α β ν₁ δ ζ θ ω = pathProb β ν₁ δ ζ (θ / (2 * csProjProb α s)) 1 ω := by
  have hp : 2 * csProjProb α s ≠ 0 := two_mul_csProjProb_ne_zero α hα0 hα1 s
  have hpr : 2 * csProjProb α s = 1 + (if s then 1 else -1) * Real.sqrt (α * (1 - α)) := by
    rw [csProjProb_def]; ring
  set p2 := 2 * csProjProb α s
  set r := (if s then 1 else -1) * Real.sqrt (α * (1 - α))
  have hmid : (if ω.2.1 = ω.2.2.1 then 1 - θ + r else θ) / p2 =
      match ω.2.1, ω.2.2.1 with
      | 0, 0 => 1 - θ / p2
      | 0, 1 => θ / p2
      | 1, 1 => 1 - θ / p2
      | 1, 0 => 1 - 1 + θ / p2 := by
    rcases ω with ⟨_, m, k, _⟩
    fin_cases m <;> fin_cases k <;> simp <;> field_simp [hp] <;> rw [hpr] <;> ring
  rw [csPathProb_eq_pathform s α hα0 hα1, pathProb_def]
  change gibbsPop β ν₁ ω.1 * (if ω.1 = ω.2.1 then 1 - δ else δ) *
      ((if ω.2.1 = ω.2.2.1 then 1 - θ + r else θ) / p2) *
      (if ω.2.2.1 = ω.2.2.2 then 1 - ζ else ζ) = _
  rw [hmid]
  dsimp only [p2]
  rfl

private lemma centralMoment_four_eq_moment' (μ : Measure CyclePath) [IsProbabilityMeasure μ]
    (X : CyclePath → ℝ) :
    centralMoment X 4 μ = moment X 4 μ - 4 * moment X 3 μ * moment X 1 μ +
      6 * moment X 2 μ * moment X 1 μ ^ 2 - 3 * moment X 1 μ ^ 4 := by
  set m : ℝ := μ[X]
  have hsplit : (fun ω ↦ (X ω - m) ^ 4) = fun ω ↦
      (X ω ^ 4 - 4 * m * X ω ^ 3) + (6 * m ^ 2 * X ω ^ 2 - (4 * m ^ 3 * X ω - m ^ 4)) := by
    funext ω; ring
  change ∫ ω, (X ω - m) ^ 4 ∂μ = _
  rw [hsplit, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, moment_one X μ, moment_def, moment_def, moment_def]
  simp only [Pi.pow_apply]; dsimp only [m]; ring

/-! ### Exact CS 2nd, 3rd, and 4th cumulants and verification via `ProbabilityTheory.cumulant` -/

/-- Exact second cumulant (variance) `⟨⟨Q_M²⟩⟩_F^±` of channel heat in CS. -/
def varQMCS (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  let θ' := θ / (2 * csProjProb α s);
  -4 * θ' * ν₂ ^ 2 * (-1 + (1 - 2 * δ) ^ 2 * θ' * Real.tanh (β * ν₁) ^ 2)

lemma varQMCS_def (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) :
    varQMCS s α β ν₁ ν₂ δ θ =
      let θ' := θ / (2 * csProjProb α s);
      -4 * θ' * ν₂ ^ 2 * (-1 + (1 - 2 * δ) ^ 2 * θ' * Real.tanh (β * ν₁) ^ 2) := by rfl

/-- Exact third cumulant `⟨⟨Q_M³⟩⟩_F^±` of channel heat in CS. -/
def cum3QMCS (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  let θ' := θ / (2 * csProjProb α s);
  8 * (1 - 2 * δ) * θ' * ν₂ ^ 3 * Real.tanh (β * ν₁) *
    (1 - 3 * θ' + 2 * (1 - 2 * δ) ^ 2 * θ' ^ 2 * Real.tanh (β * ν₁) ^ 2)

lemma cum3QMCS_def (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) :
    cum3QMCS s α β ν₁ ν₂ δ θ =
      let θ' := θ / (2 * csProjProb α s);
      8 * (1 - 2 * δ) * θ' * ν₂ ^ 3 * Real.tanh (β * ν₁) *
        (1 - 3 * θ' + 2 * (1 - 2 * δ) ^ 2 * θ' ^ 2 * Real.tanh (β * ν₁) ^ 2) := by rfl

/-- Exact fourth cumulant `⟨⟨Q_M⁴⟩⟩_F^±` of channel heat in CS. -/
def cum4QMCS (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  let θ' := θ / (2 * csProjProb α s);
  16 * θ' * ν₂ ^ 4 * (1 - 3 * θ' +
    4 * (3 * θ' - 1) * (1 - 2 * δ) ^ 2 * θ' * Real.tanh (β * ν₁) ^ 2 -
    6 * (1 - 2 * δ) ^ 4 * θ' ^ 3 * Real.tanh (β * ν₁) ^ 4)

lemma cum4QMCS_def (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) :
    cum4QMCS s α β ν₁ ν₂ δ θ =
      let θ' := θ / (2 * csProjProb α s);
      16 * θ' * ν₂ ^ 4 * (1 - 3 * θ' +
        4 * (3 * θ' - 1) * (1 - 2 * δ) ^ 2 * θ' * Real.tanh (β * ν₁) ^ 2 -
        6 * (1 - 2 * δ) ^ 4 * θ' ^ 3 * Real.tanh (β * ν₁) ^ 4) := by rfl

/-- Second raw work moment `𝔼[W²]_F^±` in CS. -/
def moment2WCS (s : Bool) (α ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  let θ' := θ / (2 * csProjProb α s);
  4 * ((θ' + (1 - 2 * θ') * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 2 -
    2 * (1 - δ - ζ) * θ' * ν₁ * ν₂ + θ' * ν₂ ^ 2)

lemma moment2WCS_def (s : Bool) (α ν₁ ν₂ δ ζ θ : ℝ) :
    moment2WCS s α ν₁ ν₂ δ ζ θ =
      let θ' := θ / (2 * csProjProb α s);
      4 * ((θ' + (1 - 2 * θ') * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 2 -
        2 * (1 - δ - ζ) * θ' * ν₁ * ν₂ + θ' * ν₂ ^ 2) := by rfl

/-- Third raw work moment `𝔼[W³]_F^±` in CS. -/
def moment3WCS (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  let θ' := θ / (2 * csProjProb α s);
  8 * (-(θ' + (1 - 2 * θ') * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 3 +
      3 * (1 - δ - ζ) * θ' * ν₁ ^ 2 * ν₂ -
      3 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ' * ν₁ * ν₂ ^ 2 +
      (1 - 2 * δ) * θ' * ν₂ ^ 3) * Real.tanh (β * ν₁)

lemma moment3WCS_def (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) :
    moment3WCS s α β ν₁ ν₂ δ ζ θ =
      let θ' := θ / (2 * csProjProb α s);
      8 * (-(θ' + (1 - 2 * θ') * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 3 +
          3 * (1 - δ - ζ) * θ' * ν₁ ^ 2 * ν₂ -
          3 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ' * ν₁ * ν₂ ^ 2 +
          (1 - 2 * δ) * θ' * ν₂ ^ 3) * Real.tanh (β * ν₁) := by rfl

/-- Fourth raw work moment `𝔼[W⁴]_F^±` in CS. -/
def moment4WCS (s : Bool) (α ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  let θ' := θ / (2 * csProjProb α s);
  16 * ((θ' + (1 - 2 * θ') * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 4 -
    4 * (1 - δ - ζ) * θ' * ν₁ ^ 3 * ν₂ +
    6 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ' * ν₁ ^ 2 * ν₂ ^ 2 -
    4 * (1 - δ - ζ) * θ' * ν₁ * ν₂ ^ 3 + θ' * ν₂ ^ 4)

lemma moment4WCS_def (s : Bool) (α ν₁ ν₂ δ ζ θ : ℝ) :
    moment4WCS s α ν₁ ν₂ δ ζ θ =
      let θ' := θ / (2 * csProjProb α s);
      16 * ((θ' + (1 - 2 * θ') * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 4 -
        4 * (1 - δ - ζ) * θ' * ν₁ ^ 3 * ν₂ +
        6 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ' * ν₁ ^ 2 * ν₂ ^ 2 -
        4 * (1 - δ - ζ) * θ' * ν₁ * ν₂ ^ 3 + θ' * ν₂ ^ 4) := by rfl

/-- Exact second cumulant (variance) `⟨⟨W²⟩⟩_F^±` of extracted work in CS. -/
def varWCS (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  moment2WCS s α ν₁ ν₂ δ ζ θ - avgWCS s α β ν₁ ν₂ δ ζ θ ^ 2

lemma varWCS_def (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) :
    varWCS s α β ν₁ ν₂ δ ζ θ =
      moment2WCS s α ν₁ ν₂ δ ζ θ - avgWCS s α β ν₁ ν₂ δ ζ θ ^ 2 := by rfl

/-- Exact third cumulant `⟨⟨W³⟩⟩_F^±` of extracted work in CS. -/
def cum3WCS (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  moment3WCS s α β ν₁ ν₂ δ ζ θ -
    3 * moment2WCS s α ν₁ ν₂ δ ζ θ * avgWCS s α β ν₁ ν₂ δ ζ θ +
    2 * avgWCS s α β ν₁ ν₂ δ ζ θ ^ 3

lemma cum3WCS_def (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) :
    cum3WCS s α β ν₁ ν₂ δ ζ θ =
      moment3WCS s α β ν₁ ν₂ δ ζ θ -
        3 * moment2WCS s α ν₁ ν₂ δ ζ θ * avgWCS s α β ν₁ ν₂ δ ζ θ +
        2 * avgWCS s α β ν₁ ν₂ δ ζ θ ^ 3 := by rfl

/-- Exact fourth cumulant `⟨⟨W⁴⟩⟩_F^±` of extracted work in CS. -/
def cum4WCS (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  moment4WCS s α ν₁ ν₂ δ ζ θ -
    4 * moment3WCS s α β ν₁ ν₂ δ ζ θ * avgWCS s α β ν₁ ν₂ δ ζ θ -
    3 * moment2WCS s α ν₁ ν₂ δ ζ θ ^ 2 +
    12 * moment2WCS s α ν₁ ν₂ δ ζ θ * avgWCS s α β ν₁ ν₂ δ ζ θ ^ 2 -
    6 * avgWCS s α β ν₁ ν₂ δ ζ θ ^ 4

lemma cum4WCS_def (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) :
    cum4WCS s α β ν₁ ν₂ δ ζ θ =
      moment4WCS s α ν₁ ν₂ δ ζ θ -
        4 * moment3WCS s α β ν₁ ν₂ δ ζ θ * avgWCS s α β ν₁ ν₂ δ ζ θ -
        3 * moment2WCS s α ν₁ ν₂ δ ζ θ ^ 2 +
        12 * moment2WCS s α ν₁ ν₂ δ ζ θ * avgWCS s α β ν₁ ν₂ δ ζ θ ^ 2 -
        6 * avgWCS s α β ν₁ ν₂ δ ζ θ ^ 4 := by rfl

/-- Every CS average/cumulant equals its definite-causal-order unital counterpart evaluated at the
effective flip probability `θ' = θ / (2 * csProjProb α s)`. -/
theorem avgWCS_eq_eff (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgWCS s α β ν₁ ν₂ δ ζ θ = avgW β ν₁ ν₂ δ ζ (θ / (2 * csProjProb α s)) := by
  have hp : 2 * csProjProb α s ≠ 0 := two_mul_csProjProb_ne_zero α hα0 hα1 s
  have hpr : 2 * csProjProb α s = 1 + (if s then 1 else -1) * Real.sqrt (α * (1 - α)) := by
    rw [csProjProb_def]; ring
  rw [avgWCS_eq_affine s α hα0 hα1, avgW_def, avgW_def]
  set p2 := 2 * csProjProb α s
  set r := (if s then 1 else -1) * Real.sqrt (α * (1 - α))
  field_simp [hp]; rw [hpr]; ring

theorem varQMCS_eq_varQM (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ θ : ℝ) :
    varQMCS s α β ν₁ ν₂ δ θ = varQM β ν₁ ν₂ δ (θ / (2 * csProjProb α s)) := by
  have hp : csProjProb α s ≠ 0 := right_ne_zero_of_mul (two_mul_csProjProb_ne_zero α hα0 hα1 s)
  have hid : varQM β ν₁ ν₂ δ (θ / (2 * csProjProb α s)) =
      4 * θ * ν₂ ^ 2 * (2 * csProjProb α s - (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2) /
        (2 * csProjProb α s) ^ 2 := by
    rw [varQM_def]; field_simp [hp]; ring
  rw [hid, varQMCS_def]; dsimp only; field_simp [hp]; ring

theorem varWCS_eq_varW (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ ζ θ : ℝ) :
    varWCS s α β ν₁ ν₂ δ ζ θ = varW β ν₁ ν₂ δ ζ (θ / (2 * csProjProb α s)) := by
  rw [varWCS_def, moment2WCS_def, avgWCS_eq_eff _ _ hα0 hα1, avgW_def, varW_def]; dsimp only; ring

private lemma moment_csPathHeatM_eq (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let μ := csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
    let θ' := θ / (2 * csProjProb α s)
    moment (pathHeatM ν₂) 1 μ = avgQM β ν₁ ν₂ δ θ' ∧
      moment (pathHeatM ν₂) 2 μ = 4 * θ' * ν₂ ^ 2 ∧
      moment (pathHeatM ν₂) 3 μ = 8 * (1 - 2 * δ) * θ' * ν₂ ^ 3 * Real.tanh (β * ν₁) ∧
      moment (pathHeatM ν₂) 4 μ = 16 * θ' * ν₂ ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [moment_def]
    simp_rw [Pi.pow_apply, integral_csPathMeasure, csPathProb_eq_pathProb_eff s α hα0 hα1]
    simp only [pathProb_def, pathHeatM_def, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh', gibbsPop_one_eq_tanh',
      avgQM_def, levelSign_zero, levelSign_one, one_mul, neg_one_mul]
    ring

private lemma moment_csPathWork_eq (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let μ := csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
    moment (pathWork ν₁ ν₂) 1 μ = avgWCS s α β ν₁ ν₂ δ ζ θ ∧
      moment (pathWork ν₁ ν₂) 2 μ = moment2WCS s α ν₁ ν₂ δ ζ θ ∧
      moment (pathWork ν₁ ν₂) 3 μ = moment3WCS s α β ν₁ ν₂ δ ζ θ ∧
      moment (pathWork ν₁ ν₂) 4 μ = moment4WCS s α ν₁ ν₂ δ ζ θ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [moment_def]
    simp_rw [Pi.pow_apply, integral_csPathMeasure, csPathProb_eq_pathProb_eff s α hα0 hα1,
      avgWCS_eq_eff s α hα0 hα1]
    simp only [pathProb_def, pathWork_def, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh', gibbsPop_one_eq_tanh',
      avgW_def, levelSign_zero, levelSign_one, one_mul, neg_one_mul]
    ring
  · rw [moment_def]
    simp_rw [Pi.pow_apply, integral_csPathMeasure, csPathProb_eq_pathProb_eff s α hα0 hα1]
    simp only [pathProb_def, pathWork_def, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh', gibbsPop_one_eq_tanh',
      moment2WCS_def, levelSign_zero, levelSign_one, one_mul, neg_one_mul]
    ring
  · rw [moment_def]
    simp_rw [Pi.pow_apply, integral_csPathMeasure, csPathProb_eq_pathProb_eff s α hα0 hα1]
    simp only [pathProb_def, pathWork_def, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh', gibbsPop_one_eq_tanh',
      moment3WCS_def, levelSign_zero, levelSign_one, one_mul, neg_one_mul]
    ring
  · rw [moment_def]
    simp_rw [Pi.pow_apply, integral_csPathMeasure, csPathProb_eq_pathProb_eff s α hα0 hα1]
    simp only [pathProb_def, pathWork_def, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh', gibbsPop_one_eq_tanh',
      moment4WCS_def, levelSign_zero, levelSign_one, one_mul, neg_one_mul]
    ring

/-- Second cumulant (variance) of `pathHeatM` under `csPathMeasure` equals `varQMCS`. -/
theorem cumulant_csPathHeatM_two (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathHeatM ν₂) 2
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      varQMCS s α β ν₁ ν₂ δ θ := by
  have ⟨hm1, hm2, _, _⟩ :=
    moment_csPathHeatM_eq s α β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  rw [ProbabilityTheory.cumulant_two_eq_moment
      (zero_mem_interior_integrableExpSet_csPathMeasure ..), hm1, hm2, avgQM_def, varQMCS_def]
  dsimp only; ring

/-- Third cumulant of `pathHeatM` under `csPathMeasure` equals `cum3QMCS`. -/
theorem cumulant_csPathHeatM_three (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathHeatM ν₂) 3
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      cum3QMCS s α β ν₁ ν₂ δ θ := by
  have ⟨hm1, hm2, hm3, _⟩ :=
    moment_csPathHeatM_eq s α β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  rw [ProbabilityTheory.cumulant_three_eq_moment
      (zero_mem_interior_integrableExpSet_csPathMeasure ..), hm1, hm2, hm3, avgQM_def, cum3QMCS_def]
  dsimp only; ring

/-- Fourth cumulant of `pathHeatM` under `csPathMeasure` equals `cum4QMCS`. -/
theorem cumulant_csPathHeatM_four (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathHeatM ν₂) 4
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      cum4QMCS s α β ν₁ ν₂ δ θ := by
  set μ := csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  have hX := zero_mem_interior_integrableExpSet_csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1
    hθ0 hθ1 hα0 hα1 (pathHeatM ν₂)
  have ⟨hm1, hm2, hm3, hm4⟩ :=
    moment_csPathHeatM_eq s α β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  rw [ProbabilityTheory.cumulant_four_eq_centralMoment hX,
    ← ProbabilityTheory.cumulant_two_eq_centralMoment hX,
    cumulant_csPathHeatM_two, centralMoment_four_eq_moment', hm1, hm2, hm3, hm4,
    avgQM_def, varQMCS_def, cum4QMCS_def]
  dsimp only; ring

/-- Second cumulant (variance) of `pathWork` under `csPathMeasure` equals `varWCS`. -/
theorem cumulant_csPathWork_two (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathWork ν₁ ν₂) 2
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      varWCS s α β ν₁ ν₂ δ ζ θ := by
  have ⟨hm1, hm2, _, _⟩ :=
    moment_csPathWork_eq s α β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  rw [ProbabilityTheory.cumulant_two_eq_moment
      (zero_mem_interior_integrableExpSet_csPathMeasure ..), hm1, hm2, varWCS_def]

/-- Third cumulant of `pathWork` under `csPathMeasure` equals `cum3WCS`. -/
theorem cumulant_csPathWork_three (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathWork ν₁ ν₂) 3
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      cum3WCS s α β ν₁ ν₂ δ ζ θ := by
  have ⟨hm1, hm2, hm3, _⟩ :=
    moment_csPathWork_eq s α β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  rw [ProbabilityTheory.cumulant_three_eq_moment
      (zero_mem_interior_integrableExpSet_csPathMeasure ..), hm1, hm2, hm3, cum3WCS_def]

/-- Fourth cumulant of `pathWork` under `csPathMeasure` equals `cum4WCS`. -/
theorem cumulant_csPathWork_four (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathWork ν₁ ν₂) 4
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      cum4WCS s α β ν₁ ν₂ δ ζ θ := by
  set μ := csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  have hX := zero_mem_interior_integrableExpSet_csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1
    hθ0 hθ1 hα0 hα1 (pathWork ν₁ ν₂)
  have ⟨hm1, hm2, hm3, hm4⟩ :=
    moment_csPathWork_eq s α β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1
  rw [ProbabilityTheory.cumulant_four_eq_centralMoment hX,
    ← ProbabilityTheory.cumulant_two_eq_centralMoment hX,
    cumulant_csPathWork_two, centralMoment_four_eq_moment', hm1, hm2, hm3, hm4,
    varWCS_def, cum4WCS_def]
  ring

/-! ### Relative-fluctuation symmetries, `θ`-monotonicity, and divergence (Sec. III.F) -/

/-- Changing the bath temperature sign `β ↦ -β` leaves the work variance `varWCS` invariant. -/
theorem varWCS_neg_beta (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ ζ θ : ℝ) :
    varWCS s α (-β) ν₁ ν₂ δ ζ θ = varWCS s α β ν₁ ν₂ δ ζ θ := by
  rw [varWCS_eq_varW _ _ hα0 hα1, varWCS_eq_varW _ _ hα0 hα1, varW_def, varW_def, neg_mul,
    Real.tanh_neg, neg_sq]

/-- Changing the bath temperature sign `β ↦ -β` leaves the work relative fluctuations
`varWCS / avgWCS^2` invariant (`.tex:804`). -/
theorem rfWCS_neg_beta (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ ζ θ : ℝ) :
    varWCS s α (-β) ν₁ ν₂ δ ζ θ / avgWCS s α (-β) ν₁ ν₂ δ ζ θ ^ 2 =
      varWCS s α β ν₁ ν₂ δ ζ θ / avgWCS s α β ν₁ ν₂ δ ζ θ ^ 2 := by
  rw [varWCS_neg_beta s α hα0 hα1, (cs_neg_beta_flip s α hα0 hα1 β ν₁ ν₂ δ ζ θ).2.2, neg_sq]

/-- Equality of relative fluctuations at `δ = ζ = 0` and `δ = ζ = 1` (`.tex:804`): both endpoints
equal `(1 - θ' * tanh^2(β ν₁)) / (θ' * tanh^2(β ν₁))` with `θ' = θ / (2 * csProjProb α s)`. -/
theorem rfWCS_sym_zero_eq_one {s : Bool} {α β ν₁ ν₂ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : avgWCS s α β ν₁ ν₂ 0 0 θ ≠ 0) (h1 : avgWCS s α β ν₁ ν₂ 1 1 θ ≠ 0) :
    varWCS s α β ν₁ ν₂ 0 0 θ / avgWCS s α β ν₁ ν₂ 0 0 θ ^ 2 =
      varWCS s α β ν₁ ν₂ 1 1 θ / avgWCS s α β ν₁ ν₂ 1 1 θ ^ 2 := by
  set θ' := θ / (2 * csProjProb α s)
  have ht0 : Real.tanh (β * ν₁) ≠ 0 :=
    fun ht ↦ h0 (by rw [avgWCS_eq_eff _ _ hα0 hα1, avgW_def, ht]; ring)
  have hθ0 : θ' ≠ 0 := fun hθ ↦ by
    apply h0; rw [avgWCS_eq_eff _ _ hα0 hα1, avgW_def]; dsimp only [θ'] at hθ; simp [hθ]
  have hdiff : ν₂ - ν₁ ≠ 0 := fun hd ↦ h0 (by
    rw [avgWCS_eq_eff _ _ hα0 hα1, avgW_def]
    have : ν₂ = ν₁ := sub_eq_zero.mp hd
    subst this; ring)
  have hsum : ν₂ + ν₁ ≠ 0 := fun hs ↦ h1 (by
    rw [avgWCS_eq_eff _ _ hα0 hα1, avgW_def]
    have : ν₂ = -ν₁ := eq_neg_of_add_eq_zero_left hs
    subst this; ring)
  have heq0 : varWCS s α β ν₁ ν₂ 0 0 θ / avgWCS s α β ν₁ ν₂ 0 0 θ ^ 2 =
      (1 - θ' * Real.tanh (β * ν₁) ^ 2) / (θ' * Real.tanh (β * ν₁) ^ 2) := by
    rw [varWCS_eq_varW _ _ hα0 hα1, avgWCS_eq_eff _ _ hα0 hα1, varW_def, avgW_def]
    rw [show 4 * (θ' + 0 - 2 * θ' * 0 + 0 * (-1 + 2 * θ') * (-1 + 2 * 0)) * ν₁ ^ 2 +
          8 * θ' * (-1 + 0 + 0) * ν₁ * ν₂ + 4 * θ' * ν₂ ^ 2 -
          4 * ((θ' + 0 - 2 * θ' * 0 + 0 * (-1 + 2 * θ') * (-1 + 2 * 0)) * ν₁ +
            (-1 + 2 * 0) * θ' * ν₂) ^ 2 * Real.tanh (β * ν₁) ^ 2 =
        4 * θ' * (ν₂ - ν₁) ^ 2 * (1 - θ' * Real.tanh (β * ν₁) ^ 2) by ring,
      show 2 * ((1 - 2 * 0) * θ' * ν₂ - (θ' + (1 - 2 * θ') * (0 + 0 - 2 * 0 * 0)) * ν₁) *
          Real.tanh (β * ν₁) =
        2 * θ' * (ν₂ - ν₁) * Real.tanh (β * ν₁) by ring]
    dsimp only [θ']; field_simp [ht0, hθ0, hdiff]; ring
  have heq1 : varWCS s α β ν₁ ν₂ 1 1 θ / avgWCS s α β ν₁ ν₂ 1 1 θ ^ 2 =
      (1 - θ' * Real.tanh (β * ν₁) ^ 2) / (θ' * Real.tanh (β * ν₁) ^ 2) := by
    rw [varWCS_eq_varW _ _ hα0 hα1, avgWCS_eq_eff _ _ hα0 hα1, varW_def, avgW_def]
    rw [show 4 * (θ' + 1 - 2 * θ' * 1 + 1 * (-1 + 2 * θ') * (-1 + 2 * 1)) * ν₁ ^ 2 +
          8 * θ' * (-1 + 1 + 1) * ν₁ * ν₂ + 4 * θ' * ν₂ ^ 2 -
          4 * ((θ' + 1 - 2 * θ' * 1 + 1 * (-1 + 2 * θ') * (-1 + 2 * 1)) * ν₁ +
            (-1 + 2 * 1) * θ' * ν₂) ^ 2 * Real.tanh (β * ν₁) ^ 2 =
        4 * θ' * (ν₂ + ν₁) ^ 2 * (1 - θ' * Real.tanh (β * ν₁) ^ 2) by ring,
      show 2 * ((1 - 2 * 1) * θ' * ν₂ - (θ' + (1 - 2 * θ') * (1 + 1 - 2 * 1 * 1)) * ν₁) *
          Real.tanh (β * ν₁) =
        -2 * θ' * (ν₂ + ν₁) * Real.tanh (β * ν₁) by ring]
    dsimp only [θ']; field_simp [ht0, hθ0, hsum]; ring
  exact heq0.trans heq1.symm

/-- For `0 ≤ δ < 1 / 2`, `0 < β`, and `0 < ν₁ < ν₂`, symmetric extracted work `avgWCS` is
strictly increasing in the channel flip probability `θ`. -/
theorem avgWCS_sym_theta_mono {s : Bool} {α β ν₁ ν₂ δ θ₁ θ₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂)
    (hθ : θ₁ < θ₂) :
    avgWCS s α β ν₁ ν₂ δ δ θ₁ < avgWCS s α β ν₁ ν₂ δ δ θ₂ := by
  have hp : 0 < 2 * csProjProb α s := two_mul_csProjProb_pos α hα0 hα1 s
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos' (mul_pos hβ hν₁)
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hgap : 0 < ν₂ - (1 - 2 * δ) * ν₁ := by nlinarith
  have hsub : avgWCS s α β ν₁ ν₂ δ δ θ₂ - avgWCS s α β ν₁ ν₂ δ δ θ₁ =
      2 * (θ₂ - θ₁) / (2 * csProjProb α s) * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) *
        Real.tanh (β * ν₁) := by
    rw [avgWCS_eq_eff _ _ hα0 hα1, avgWCS_eq_eff _ _ hα0 hα1, avgW_def, avgW_def]
    field_simp [hp.ne']; ring
  have hpos : 0 < avgWCS s α β ν₁ ν₂ δ δ θ₂ - avgWCS s α β ν₁ ν₂ δ δ θ₁ := by
    rw [hsub]; have : 0 < θ₂ - θ₁ := sub_pos.mpr hθ; positivity
  linarith

/-- Increasing `θ` from `1 / 5` to `1 / 2` strictly increases `avgWCS` for `0 ≤ δ < 1 / 2`
(`AVSKLMK0.2.0.5.pdf` panel (c) vs. panel (a)). -/
theorem avgWCS_sym_theta_half_gt_fifth {s : Bool} {α β ν₁ ν₂ δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    avgWCS s α β ν₁ ν₂ δ δ (1 / 5) < avgWCS s α β ν₁ ν₂ δ δ (1 / 2) :=
  avgWCS_sym_theta_mono hα0 hα1 hδ0 hδ1 hβ hν₁ hν (by norm_num)

/-- Witness at `(α = 1/2, β = log 3 / 2, ν₁ = 1, ν₂ = 2)` showing (1) increasing `θ` from `1/5`
to `1/2` increases both `avgWCS` and `varWCS`, and (2) increasing `δ` from `0` to `1/20` increases
`varWCS` while `|-⟩_c` still achieves strictly lower RF than `α = 0` and `|+⟩_c` (`.tex:806`). -/
theorem varWCS_increase_theta_witness :
    let β := Real.log 3 / 2
    (∀ s : Bool,
      avgWCS s (1 / 2) β 1 2 0 0 (1 / 5) < avgWCS s (1 / 2) β 1 2 0 0 (1 / 2) ∧
      varWCS s (1 / 2) β 1 2 0 0 (1 / 5) < varWCS s (1 / 2) β 1 2 0 0 (1 / 2)) ∧
    varWCS false (1 / 2) β 1 2 0 0 (1 / 5) < varWCS false (1 / 2) β 1 2 (1 / 20) (1 / 20) (1 / 5) ∧
    varW β 1 2 (1 / 20) (1 / 20) (1 / 5) < varWCS false (1 / 2) β 1 2 (1 / 20) (1 / 20) (1 / 5) ∧
    varWCS false (1 / 2) β 1 2 (1 / 20) (1 / 20) (1 / 5) /
        avgWCS false (1 / 2) β 1 2 (1 / 20) (1 / 20) (1 / 5) ^ 2 <
      varW β 1 2 (1 / 20) (1 / 20) (1 / 5) / avgW β 1 2 (1 / 20) (1 / 20) (1 / 5) ^ 2 ∧
    varW β 1 2 (1 / 20) (1 / 20) (1 / 5) / avgW β 1 2 (1 / 20) (1 / 20) (1 / 5) ^ 2 <
      varWCS true (1 / 2) β 1 2 (1 / 20) (1 / 20) (1 / 5) /
        avgWCS true (1 / 2) β 1 2 (1 / 20) (1 / 20) (1 / 5) ^ 2 := by
  have ht : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 := by simpa using tanh_half_log_three'
  refine ⟨fun s ↦ ?_, ?_, ?_, ?_, ?_⟩
  · cases s <;>
      simp only [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num),
        varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num), avgW_def, varW_def, csProjProb_def,
        sqrt_half_mul_half, ht] <;> norm_num
  all_goals
    simp only [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num),
      varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num), avgW_def, varW_def, csProjProb_def,
      sqrt_half_mul_half, ht]
    norm_num

/-- At any interior root `δ₀ ∈ (0, 1)` where `avgWCS s α β ν₁ ν₂ δ₀ δ₀ θ = 0` (with `0 < θ`,
`β ≠ 0`, `ν₁ ≠ 0`), the relative fluctuations diverge to `+∞` as `δ → δ₀`, `δ ≠ δ₀`
(`.tex:804`). -/
theorem rfWCS_tendsto_atTop_of_root {s : Bool} {α β ν₁ ν₂ θ δ₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1) (hθ : 0 < θ) (hβ : β ≠ 0) (hν₁ : ν₁ ≠ 0)
    (hroot : avgWCS s α β ν₁ ν₂ δ₀ δ₀ θ = 0) :
    Filter.Tendsto
      (fun δ ↦ varWCS s α β ν₁ ν₂ δ δ θ / avgWCS s α β ν₁ ν₂ δ δ θ ^ 2)
      (nhdsWithin δ₀ {δ₀}ᶜ) Filter.atTop := by
  set θ' := θ / (2 * csProjProb α s)
  have hθ' : 0 < θ' := div_pos hθ (two_mul_csProjProb_pos α hα0 hα1 s)
  have ht : Real.tanh (β * ν₁) ≠ 0 := tanh_ne_zero' (mul_ne_zero hβ hν₁)
  have hm2 : 0 < moment2WCS s α ν₁ ν₂ δ₀ δ₀ θ := by
    rw [moment2WCS_def]; dsimp only [θ']
    have hsq_eq : 4 * ((θ' + (1 - 2 * θ') * (δ₀ + δ₀ - 2 * δ₀ * δ₀)) * ν₁ ^ 2 -
        2 * (1 - δ₀ - δ₀) * θ' * ν₁ * ν₂ + θ' * ν₂ ^ 2) =
        4 * (θ' * (ν₂ - (1 - 2 * δ₀) * ν₁) ^ 2 + 2 * δ₀ * (1 - δ₀) * ν₁ ^ 2) := by ring
    rw [hsq_eq]
    have h1 : 0 ≤ θ' * (ν₂ - (1 - 2 * δ₀) * ν₁) ^ 2 := mul_nonneg hθ'.le (sq_nonneg _)
    have h2 : 0 < 2 * δ₀ * (1 - δ₀) * ν₁ ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos hδ₀0) (sub_pos.mpr hδ₀1)) (sq_pos_of_ne_zero hν₁)
    linarith
  have hvar0 : 0 < varWCS s α β ν₁ ν₂ δ₀ δ₀ θ := by
    rw [varWCS_def, hroot]; simpa using hm2
  have hcontW : Continuous (fun δ ↦ avgWCS s α β ν₁ ν₂ δ δ θ) := by
    simp_rw [avgWCS_eq_eff _ _ hα0 hα1, avgW_def]; fun_prop
  have hcontVar : Continuous (fun δ ↦ varWCS s α β ν₁ ν₂ δ δ θ) := by
    simp_rw [varWCS_eq_varW _ _ hα0 hα1, varW_def]; fun_prop
  let A : ℝ := 4 * (1 - 2 * θ') * ν₁ * Real.tanh (β * ν₁)
  let B : ℝ := 2 * (-2 * θ' * ν₂ - (1 - 2 * θ') * (2 - 4 * δ₀) * ν₁) * Real.tanh (β * ν₁)
  have hquad (δ : ℝ) : avgWCS s α β ν₁ ν₂ δ δ θ = (δ - δ₀) * (A * (δ - δ₀) + B) := by
    have hdiff : avgWCS s α β ν₁ ν₂ δ δ θ - avgWCS s α β ν₁ ν₂ δ₀ δ₀ θ =
        (δ - δ₀) * (A * (δ - δ₀) + B) := by
      rw [avgWCS_eq_eff _ _ hα0 hα1, avgWCS_eq_eff _ _ hα0 hα1, avgW_def, avgW_def]
      dsimp only [θ', A, B]; ring
    rwa [hroot, sub_zero] at hdiff
  have hhalf : avgWCS s α β ν₁ ν₂ (1 / 2) (1 / 2) θ ≠ 0 := by
    rw [avgWCS_sym_at_half _ _ hα0 hα1]; exact mul_ne_zero (neg_ne_zero.mpr hν₁) ht
  have hne_pair : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have := hquad (1 / 2)
    rw [hboth.1, hboth.2] at this
    exact hhalf (by simpa using this)
  have hnonzero_ev : ∀ᶠ δ in nhdsWithin δ₀ {δ₀}ᶜ, avgWCS s α β ν₁ ν₂ δ δ θ ≠ 0 := by
    have hdiff_ev : ∀ᶠ δ in nhdsWithin δ₀ {δ₀}ᶜ, δ - δ₀ ≠ 0 :=
      eventually_nhdsWithin_of_forall fun δ hδ ↦ sub_ne_zero.mpr hδ
    by_cases hB : B = 0
    · have hA : A ≠ 0 := hne_pair.resolve_right (by simpa using hB)
      filter_upwards [hdiff_ev] with δ h1
      rw [hquad δ, hB, add_zero]
      exact mul_ne_zero h1 (mul_ne_zero hA h1)
    · have hlin_cont : ContinuousAt (fun δ ↦ A * (δ - δ₀) + B) δ₀ := by fun_prop
      have hlin_val : A * (δ₀ - δ₀) + B ≠ 0 := by simpa using hB
      have hlin_ev : ∀ᶠ δ in nhdsWithin δ₀ {δ₀}ᶜ, A * (δ - δ₀) + B ≠ 0 :=
        hlin_cont.continuousWithinAt.eventually_ne hlin_val
      filter_upwards [hdiff_ev, hlin_ev] with δ h1 h2
      rw [hquad δ]; exact mul_ne_zero h1 h2
  have hsq_pos : ∀ᶠ δ in nhdsWithin δ₀ {δ₀}ᶜ, 0 < avgWCS s α β ν₁ ν₂ δ δ θ ^ 2 :=
    hnonzero_ev.mono fun δ h ↦ sq_pos_of_ne_zero h
  have hsq_zero : Filter.Tendsto (fun δ ↦ avgWCS s α β ν₁ ν₂ δ δ θ ^ 2)
      (nhdsWithin δ₀ {δ₀}ᶜ) (nhds 0) := by
    have ht0 : Filter.Tendsto (fun δ ↦ avgWCS s α β ν₁ ν₂ δ δ θ ^ 2)
        (nhdsWithin δ₀ {δ₀}ᶜ) (nhds (avgWCS s α β ν₁ ν₂ δ₀ δ₀ θ ^ 2)) :=
      ((hcontW.pow 2).tendsto δ₀).mono_left nhdsWithin_le_nhds
    simpa [hroot] using ht0
  have hinv : Filter.Tendsto (fun δ ↦ (avgWCS s α β ν₁ ν₂ δ δ θ ^ 2)⁻¹)
      (nhdsWithin δ₀ {δ₀}ᶜ) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsq_zero, hsq_pos⟩)
  have hvar_lim : Filter.Tendsto (fun δ ↦ varWCS s α β ν₁ ν₂ δ δ θ)
      (nhdsWithin δ₀ {δ₀}ᶜ) (nhds (varWCS s α β ν₁ ν₂ δ₀ δ₀ θ)) :=
    (hcontVar.tendsto δ₀).mono_left nhdsWithin_le_nhds
  simpa [div_eq_mul_inv] using hvar_lim.pos_mul_atTop hvar0 hinv

/-! ### Threshold ordering `δ_c^+ < δ_c^0 < δ_c^-`, Fig. 8, and negative-`β` max (`.tex:802–808`) -/

private lemma avgW_sym_strictAntiOn {β ν₁ ν₂ θ' : ℝ}
    (hθ'0 : 0 < θ') (hθ'1 : θ' ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    StrictAntiOn (fun δ ↦ avgW β ν₁ ν₂ δ δ θ') (Set.Icc 0 (1 / 2)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos' (mul_pos hβ hν₁)
  have h12 : 0 < 1 - δ₁ - δ₂ := by linarith [hδ₁.1, hδ₁.2, hδ₂.1, hδ₂.2]
  have h12_le : 1 - δ₁ - δ₂ ≤ 1 := by linarith [hδ₁.1, hδ₂.1]
  have hslope : 0 < 2 * θ' * ν₂ + 2 * (1 - 2 * θ') * (1 - δ₁ - δ₂) * ν₁ := by
    by_cases hhalf : θ' ≤ 1 / 2
    · have h12θ : 0 ≤ 1 - 2 * θ' := by linarith
      have hnonneg : 0 ≤ 2 * (1 - 2 * θ') * (1 - δ₁ - δ₂) * ν₁ := by positivity
      nlinarith [mul_pos hθ'0 (lt_trans hν₁ hν)]
    · have h12θ : 1 - 2 * θ' < 0 := by linarith
      have hmin : (1 - 2 * θ') * 1 ≤ (1 - 2 * θ') * (1 - δ₁ - δ₂) :=
        mul_le_mul_of_nonpos_left h12_le h12θ.le
      have hcomb : 0 < 2 * θ' * (ν₂ - ν₁) + 2 * (1 - θ') * ν₁ := by
        have : 0 ≤ 1 - θ' := by linarith
        nlinarith [mul_pos hθ'0 (sub_pos.mpr hν)]
      nlinarith
  have hsub : avgW β ν₁ ν₂ δ₁ δ₁ θ' - avgW β ν₁ ν₂ δ₂ δ₂ θ' =
      2 * (δ₂ - δ₁) * (2 * θ' * ν₂ + 2 * (1 - 2 * θ') * (1 - δ₁ - δ₂) * ν₁) *
        Real.tanh (β * ν₁) := by
    rw [avgW_def, avgW_def]; ring
  have hpos : 0 < avgW β ν₁ ν₂ δ₁ δ₁ θ' - avgW β ν₁ ν₂ δ₂ δ₂ θ' := by
    rw [hsub]; have : 0 < δ₂ - δ₁ := sub_pos.mpr hlt; positivity
  linarith

/-- General threshold ordering (`AVSKLMK0.2.0.5.pdf`, `.tex:802`): for `0 < α < 1`, `0 < θ ≤ 1 / 2`,
`0 < β`, and `0 < ν₁ < ν₂`, on `0 ≤ δ < 1 / 2` we have strict branch ordering
`avgWCS true < avgW < avgWCS false`, each branch is strictly decreasing in `δ` on `[0, 1 / 2]`,
and any zero crossings `δp, δ0, δm ∈ [0, 1 / 2]` satisfy `δp < δ0 < δm`. -/
theorem cs_threshold_delta_order {α β ν₁ ν₂ θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hβ : 0 < β) (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 / 2 →
      avgWCS true α β ν₁ ν₂ δ δ θ < avgW β ν₁ ν₂ δ δ θ ∧
      avgW β ν₁ ν₂ δ δ θ < avgWCS false α β ν₁ ν₂ δ δ θ) ∧
    (∀ δp δ0 δm : ℝ, 0 ≤ δp → δp ≤ 1 / 2 → 0 ≤ δ0 → δ0 ≤ 1 / 2 → 0 ≤ δm → δm ≤ 1 / 2 →
      avgWCS true α β ν₁ ν₂ δp δp θ = 0 → avgW β ν₁ ν₂ δ0 δ0 θ = 0 →
      avgWCS false α β ν₁ ν₂ δm δm θ = 0 → δp < δ0 ∧ δ0 < δm) := by
  have hrt : 0 < Real.sqrt (α * (1 - α)) := Real.sqrt_pos.mpr (mul_pos hα0 (sub_pos.mpr hα1))
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos' (mul_pos hβ hν₁)
  have hb := csProjProb_bounds α hα0.le hα1.le
  have hθ0_le : θ ≤ 1 := by linarith
  have hθf_le : θ / (2 * csProjProb α false) ≤ 1 := by
    rw [div_le_one (by linarith [hb.1.1])]; linarith [hb.1.1]
  have hanti0 : StrictAntiOn (fun δ ↦ avgW β ν₁ ν₂ δ δ θ) (Set.Icc 0 (1 / 2)) :=
    avgW_sym_strictAntiOn hθ0 hθ0_le hβ hν₁ hν
  have hantif : StrictAntiOn (fun δ ↦ avgWCS false α β ν₁ ν₂ δ δ θ) (Set.Icc 0 (1 / 2)) := by
    simp_rw [avgWCS_eq_eff _ _ hα0.le hα1.le]
    exact avgW_sym_strictAntiOn (div_pos hθ0 (by linarith [hb.1.1])) hθf_le hβ hν₁ hν
  have hbranch : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / 2 →
      avgWCS true α β ν₁ ν₂ δ δ θ < avgW β ν₁ ν₂ δ δ θ ∧
      avgW β ν₁ ν₂ δ δ θ < avgWCS false α β ν₁ ν₂ δ δ θ := by
    intro δ hδ0 hδ1
    have h12δ : 0 < 1 - 2 * δ := by linarith
    have hgap : 0 < ν₂ - (1 - 2 * δ) * ν₁ := by nlinarith
    have hcore : 0 < 2 * θ * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) := by
      positivity
    have hp_t : csProjProb α true = (1 + Real.sqrt (α * (1 - α))) / 2 := by
      rw [csProjProb_def]; simp only [↓reduceIte, one_mul]
    have hp_f : csProjProb α false = (1 - Real.sqrt (α * (1 - α))) / 2 := by
      rw [csProjProb_def]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hpt_ne : 1 + Real.sqrt (α * (1 - α)) ≠ 0 := by linarith
    have hpf_ne : 1 - Real.sqrt (α * (1 - α)) ≠ 0 := by
      have := two_mul_csProjProb_ne_zero α hα0.le hα1.le false
      rw [hp_f] at this; linarith
    have hd_t : avgWCS true α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ =
        -(Real.sqrt (α * (1 - α)) *
          (2 * θ * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁))) /
          (2 * csProjProb α true) := by
      rw [avgWCS_eq_eff _ _ hα0.le hα1.le, avgW_def, avgW_def, hp_t]
      field_simp [hpt_ne]; ring
    have hd_f : avgWCS false α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ =
        (Real.sqrt (α * (1 - α)) *
          (2 * θ * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁))) /
          (2 * csProjProb α false) := by
      rw [avgWCS_eq_eff _ _ hα0.le hα1.le, avgW_def, avgW_def, hp_f]
      field_simp [hpf_ne]; ring
    constructor
    · have : avgWCS true α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ < 0 := by
        rw [hd_t]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hrt hcore))
          (two_mul_csProjProb_pos α hα0.le hα1.le true)
      linarith
    · have : 0 < avgWCS false α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ := by
        rw [hd_f]; exact div_pos (mul_pos hrt hcore) (two_mul_csProjProb_pos α hα0.le hα1.le false)
      linarith
  refine ⟨hbranch, fun δp δ0 δm hp0 hp1 h00 h01 hm0 hm1 hzp hz0 hzm ↦ ?_⟩
  have hlt_half (δ : ℝ) (h1 : δ ≤ 1 / 2)
      (hz : avgWCS true α β ν₁ ν₂ δ δ θ = 0) : δ < 1 / 2 := by
    by_contra hge
    have hhalf : δ = 1 / 2 := le_antisymm h1 (not_lt.mp hge)
    have : avgWCS true α β ν₁ ν₂ (1 / 2) (1 / 2) θ = 0 := hhalf ▸ hz
    rw [avgWCS_sym_at_half _ _ hα0.le hα1.le] at this
    nlinarith
  have hp_lt : δp < 1 / 2 := hlt_half δp hp1 hzp
  have h0_lt : δ0 < 1 / 2 := by
    by_contra hge
    have hhalf : δ0 = 1 / 2 := le_antisymm h01 (not_lt.mp hge)
    have hval : avgW β ν₁ ν₂ (1 / 2) (1 / 2) θ = 0 := hhalf ▸ hz0
    rw [avgW_def] at hval
    have hsq : -ν₁ * Real.tanh (β * ν₁) = 0 := by linarith
    nlinarith
  have hw0_pos : avgW β ν₁ ν₂ δ0 δ0 θ < avgW β ν₁ ν₂ δp δp θ := by
    rw [hz0]; linarith [(hbranch δp hp0 hp_lt).1]
  have hp0_lt : δp < δ0 := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · linarith
    · exact absurd (hanti0 ⟨h00, h01⟩ ⟨hp0, hp1⟩ hgt) (not_lt_of_gt hw0_pos)
  have hwf_pos : avgWCS false α β ν₁ ν₂ δm δm θ < avgWCS false α β ν₁ ν₂ δ0 δ0 θ := by
    rw [hzm]; linarith [(hbranch δ0 h00 h0_lt).2]
  have h0m_lt : δ0 < δm := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · linarith
    · exact absurd (hantif ⟨hm0, hm1⟩ ⟨h00, h01⟩ hgt) (not_lt_of_gt hwf_pos)
  exact ⟨hp0_lt, h0m_lt⟩

/-- Exact Fig. 8 (`AVSKLMK0.2.0.5.pdf`) threshold roots and strict ordering `δ_c^+ < δ_c^0 < δ_c^-`
at `α = 1 / 2, ν₁ = 1, ν₂ = 2` for both `θ = 1 / 5` and `θ = 1 / 2`, matching `(0.070290, 0.10685,
0.20871)` and `(0.17712, 0.25, 0.36603)`. -/
theorem fig9_threshold_roots_and_bounds (β : ℝ) :
    let δp2 := (15 - Real.sqrt 181) / 22
    let δ02 := (5 - Real.sqrt 19) / 6
    let δm2 := (5 - Real.sqrt 21) / 2
    let δp5 := (3 - Real.sqrt 7) / 2
    let δ05 := (1 / 4 : ℝ)
    let δm5 := (Real.sqrt 3 - 1) / 2
    (avgWCS true (1 / 2) β 1 2 δp2 δp2 (1 / 5) = 0 ∧
      avgW β 1 2 δ02 δ02 (1 / 5) = 0 ∧
      avgWCS false (1 / 2) β 1 2 δm2 δm2 (1 / 5) = 0 ∧
      7 / 100 < δp2 ∧ δp2 < 1 / 10 ∧ 1 / 10 < δ02 ∧ δ02 < 1 / 5 ∧
      1 / 5 < δm2 ∧ δm2 < 21 / 100 ∧ δp2 < δ02 ∧ δ02 < δm2) ∧
    (avgWCS true (1 / 2) β 1 2 δp5 δp5 (1 / 2) = 0 ∧
      avgW β 1 2 δ05 δ05 (1 / 2) = 0 ∧
      avgWCS false (1 / 2) β 1 2 δm5 δm5 (1 / 2) = 0 ∧
      17 / 100 < δp5 ∧ δp5 < δ05 ∧ 36 / 100 < δm5 ∧ δm5 < 37 / 100 ∧
      δp5 < δ05 ∧ δ05 < δm5) := by
  have h181 : Real.sqrt 181 ^ 2 = 181 := Real.sq_sqrt (by norm_num)
  have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb181_hi : Real.sqrt 181 < 1346 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hb181_lo : 128 / 10 < Real.sqrt 181 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb19_hi : Real.sqrt 19 < 44 / 10 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hb19_lo : 38 / 10 < Real.sqrt 19 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb21_hi : Real.sqrt 21 < 23 / 5 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hb21_lo : 458 / 100 < Real.sqrt 21 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb7_hi : Real.sqrt 7 < 266 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hb7_lo : 5 / 2 < Real.sqrt 7 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb3_lo : 172 / 100 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb3_hi : Real.sqrt 3 < 174 / 100 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_true_half]
    calc _ = ((22 / 15) * ((15 - Real.sqrt 181) / 22) ^ 2 -
          2 * ((15 - Real.sqrt 181) / 22) + 2 / 15) * (2 * Real.tanh (β * 1)) := by ring
      _ = ((Real.sqrt 181 ^ 2 - 181) / 330) * (2 * Real.tanh (β * 1)) := by ring
      _ = 0 := by rw [h181]; ring
  · rw [avgW_def]
    calc _ = ((6 / 5) * ((5 - Real.sqrt 19) / 6) ^ 2 -
          2 * ((5 - Real.sqrt 19) / 6) + 1 / 5) * (2 * Real.tanh (β * 1)) := by ring
      _ = ((Real.sqrt 19 ^ 2 - 19) / 30) * (2 * Real.tanh (β * 1)) := by ring
      _ = 0 := by rw [h19]; ring
  · rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half]
    calc _ = ((2 / 5) * ((5 - Real.sqrt 21) / 2) ^ 2 -
          2 * ((5 - Real.sqrt 21) / 2) + 2 / 5) * (2 * Real.tanh (β * 1)) := by ring
      _ = ((Real.sqrt 21 ^ 2 - 21) / 10) * (2 * Real.tanh (β * 1)) := by ring
      _ = 0 := by rw [h21]; ring
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_true_half]
    calc _ = ((2 / 3) * ((3 - Real.sqrt 7) / 2) ^ 2 -
          2 * ((3 - Real.sqrt 7) / 2) + 1 / 3) * (2 * Real.tanh (β * 1)) := by ring
      _ = ((Real.sqrt 7 ^ 2 - 7) / 6) * (2 * Real.tanh (β * 1)) := by ring
      _ = 0 := by rw [h7]; ring
  · rw [avgW_def]; ring
  · rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half]
    calc _ = (-2 * ((Real.sqrt 3 - 1) / 2) ^ 2 -
          2 * ((Real.sqrt 3 - 1) / 2) + 1) * (2 * Real.tanh (β * 1)) := by ring
      _ = ((3 - Real.sqrt 3 ^ 2) / 2) * (2 * Real.tanh (β * 1)) := by ring
      _ = 0 := by rw [h3]; ring
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- RF divergence at the four Fig. 8 (`AVSKLMK0.2.0.5.pdf`) coherent-superposition zeros of
`avgWCS` (`δ_c^+` and `δ_c^-` at `θ = 1 / 5` and `θ = 1 / 2`) for any `β ≠ 0`. -/
theorem fig9_rf_divergences {β : ℝ} (hβ : β ≠ 0) :
    let rf := fun s δ θ ↦ varWCS s (1 / 2) β 1 2 δ δ θ / avgWCS s (1 / 2) β 1 2 δ δ θ ^ 2
    Filter.Tendsto (fun δ ↦ rf true δ (1 / 5)) (nhdsWithin ((15 - Real.sqrt 181) / 22)
        {((15 - Real.sqrt 181) / 22)}ᶜ) Filter.atTop ∧
      Filter.Tendsto (fun δ ↦ rf false δ (1 / 5)) (nhdsWithin ((5 - Real.sqrt 21) / 2)
        {((5 - Real.sqrt 21) / 2)}ᶜ) Filter.atTop ∧
      Filter.Tendsto (fun δ ↦ rf true δ (1 / 2)) (nhdsWithin ((3 - Real.sqrt 7) / 2)
        {((3 - Real.sqrt 7) / 2)}ᶜ) Filter.atTop ∧
      Filter.Tendsto (fun δ ↦ rf false δ (1 / 2)) (nhdsWithin ((Real.sqrt 3 - 1) / 2)
        {((Real.sqrt 3 - 1) / 2)}ᶜ) Filter.atTop := by
  have ⟨h2, h5⟩ := fig9_threshold_roots_and_bounds β
  refine ⟨rfWCS_tendsto_atTop_of_root (by norm_num) (by norm_num) (by linarith [h2.2.2.2.1])
      (by linarith [h2.2.2.2.2.1]) (by norm_num) hβ one_ne_zero h2.1,
    rfWCS_tendsto_atTop_of_root (by norm_num) (by norm_num) (by linarith [h2.2.2.2.2.2.2.2.1])
      (by linarith [h2.2.2.2.2.2.2.2.2.1]) (by norm_num) hβ one_ne_zero h2.2.2.1,
    rfWCS_tendsto_atTop_of_root (by norm_num) (by norm_num) (by linarith [h5.2.2.2.1])
      (by linarith [h5.2.2.2.2.1]) (by norm_num) hβ one_ne_zero h5.1,
    rfWCS_tendsto_atTop_of_root (by norm_num) (by norm_num) (by linarith [h5.2.2.2.2.2.1])
      (by linarith [h5.2.2.2.2.2.2.1]) (by norm_num) hβ one_ne_zero h5.2.2.1⟩

private lemma rf_lt_of_diff_eq {a b c t : ℝ} (ht : t ≠ 0) (hc : 0 < c) (h : b - a = c / t ^ 2) :
    a < b := by
  have hpos : 0 < c / t ^ 2 := div_pos hc (sq_pos_of_ne_zero ht)
  linarith

/-- RF ordering and reversal (`AVSKLMK0.2.0.5.pdf` panels (b), (d), `.tex:804, 808`) at
`α = 1 / 2, ν₁ = 1, ν₂ = 2` for ALL `β ≠ 0` (including `β = ±(7 / 10)` and `β = log 3 / 2`):
for small `δ` (`0` and `1 / 20`), `RF_CS(false) < RF(α=0) < RF_CS(true)`; past the threshold
(`δ = 1 / 4` at `θ = 1 / 5`, `δ = 1 / 2` at `θ = 1 / 2`), the ordering reverses to
`RF_CS(true) < RF(α=0) < RF_CS(false)`. -/
theorem rfWCS_compare_small_and_reversal {β : ℝ} (hβ : β ≠ 0) :
    let rfCS := fun s δ θ ↦ varWCS s (1 / 2) β 1 2 δ δ θ / avgWCS s (1 / 2) β 1 2 δ δ θ ^ 2
    let rf0 := fun δ θ ↦ varW β 1 2 δ δ θ / avgW β 1 2 δ δ θ ^ 2
    (rfCS false 0 (1 / 5) < rf0 0 (1 / 5) ∧ rf0 0 (1 / 5) < rfCS true 0 (1 / 5)) ∧
    (rfCS false (1 / 20) (1 / 5) < rf0 (1 / 20) (1 / 5) ∧
      rf0 (1 / 20) (1 / 5) < rfCS true (1 / 20) (1 / 5)) ∧
    (rfCS true (1 / 4) (1 / 5) < rf0 (1 / 4) (1 / 5) ∧
      rf0 (1 / 4) (1 / 5) < rfCS false (1 / 4) (1 / 5)) ∧
    (rfCS false (1 / 20) (1 / 2) < rf0 (1 / 20) (1 / 2) ∧
      rf0 (1 / 20) (1 / 2) < rfCS true (1 / 20) (1 / 2)) ∧
    (rfCS true (1 / 2) (1 / 2) < rf0 (1 / 2) (1 / 2) ∧
      rf0 (1 / 2) (1 / 2) < rfCS false (1 / 2) (1 / 2)) := by
  have ht : Real.tanh β ≠ 0 := tanh_ne_zero' hβ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 5 / 2) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_false_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 5 / 2) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_true_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 337000 / 10609 - 579000 / 90601) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_false_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 769000 / 4107 - 337000 / 10609) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_true_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 440 / 27 - 1080 / 121) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_true_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 680 / 3 - 440 / 27) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_false_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 35 / 8 - 52200 / 32041) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_false_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 59800 / 6627 - 35 / 8) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_true_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 10 - 22 / 3) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_true_half, mul_one]
    field_simp [ht]; ring
  · refine rf_lt_of_diff_eq ht (by norm_num : (0 : ℝ) < 18 - 10) ?_
    simp only [varWCS_eq_varW _ (1 / 2) (by norm_num) (by norm_num),
      avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), varW_def, avgW_def,
      csProjProb_false_half, mul_one]
    field_simp [ht]; ring

/-- At negative inverse temperature `β ≤ 0` (with `α = 1 / 2, ν₁ = 1, ν₂ = 2`, `0 ≤ δ ≤ 1`,
and `1 / 8 ≤ θ`, covering both `θ = 1 / 5` and `θ = 1 / 2`), extracted work is maximized at
`(s = false, δ = 1)` (`|-⟩_c` projection with full non-adiabatic swap, `.tex:802`). -/
theorem avgWCS_neg_beta_max_at_false_one {β δ θ : ℝ} (s : Bool)
    (hβ : β ≤ 0) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ : 1 / 8 ≤ θ) :
    avgWCS s (1 / 2) β 1 2 δ δ θ ≤ avgWCS false (1 / 2) β 1 2 1 1 θ ∧
      (β < 0 → (s ≠ false ∨ δ < 1) →
        avgWCS s (1 / 2) β 1 2 δ δ θ < avgWCS false (1 / 2) β 1 2 1 1 θ) := by
  have ht_nonpos : Real.tanh (β * 1) ≤ 0 := by
    rcases eq_or_lt_of_le hβ with rfl | hneg
    · simp [Real.tanh_zero]
    · have hpos := tanh_pos_of_pos' (neg_pos.mpr hneg)
      rw [mul_one, ← neg_neg β, Real.tanh_neg]
      linarith
  let poly : ℝ :=
    if s then (2 - 8 * θ / 3) * δ ^ 2 - 2 * δ + 20 * θ / 3
    else (2 - 8 * θ) * δ ^ 2 - 2 * δ + 8 * θ
  have hpoly_nonneg : 0 ≤ poly := by
    cases s <;> dsimp only [poly]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hid : (2 - 8 * θ) * δ ^ 2 - 2 * δ + 8 * θ =
          (1 - δ) ^ 2 + (8 * θ - 1) * (1 - δ ^ 2) := by ring
      rw [hid]
      have h1 : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (8 * θ - 1) * (1 - δ ^ 2) := mul_nonneg (by linarith) (by nlinarith)
      linarith
    · simp only [↓reduceIte]
      have hid : 3 * ((2 - 8 * θ / 3) * δ ^ 2 - 2 * δ + 20 * θ / 3) =
          (5 * (δ - 3 / 5) ^ 2 + 7 / 10) + (8 * θ - 1) * (5 / 2 - δ ^ 2) := by ring
      have hpos3 : 0 < 3 * ((2 - 8 * θ / 3) * δ ^ 2 - 2 * δ + 20 * θ / 3) := by
        rw [hid]
        have h1 : 0 < 5 * (δ - 3 / 5) ^ 2 + 7 / 10 := by positivity
        have h2 : 0 ≤ (8 * θ - 1) * (5 / 2 - δ ^ 2) := mul_nonneg (by linarith) (by nlinarith)
        linarith
      linarith
  have hdiff_eq : avgWCS false (1 / 2) β 1 2 1 1 θ - avgWCS s (1 / 2) β 1 2 δ δ θ =
      2 * poly * (-Real.tanh (β * 1)) := by
    cases s <;> dsimp only [poly]
    · simp only [Bool.false_eq_true, ↓reduceIte,
        avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half]
      ring
    · simp only [↓reduceIte, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def,
        csProjProb_false_half, csProjProb_true_half]
      ring
  constructor
  · have : 0 ≤ avgWCS false (1 / 2) β 1 2 1 1 θ - avgWCS s (1 / 2) β 1 2 δ δ θ := by
      rw [hdiff_eq]
      exact mul_nonneg (mul_nonneg two_pos.le hpoly_nonneg) (neg_nonneg.mpr ht_nonpos)
    linarith
  · intro hβlt hne
    have ht_neg : 0 < -Real.tanh (β * 1) := by
      have := tanh_pos_of_pos' (neg_pos.mpr hβlt)
      rw [mul_one, ← neg_neg β, Real.tanh_neg]; linarith
    have hpoly_pos : 0 < poly := by
      cases s <;> dsimp only [poly]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hδlt : δ < 1 := hne.resolve_left (fun h ↦ h rfl)
        have hid : (2 - 8 * θ) * δ ^ 2 - 2 * δ + 8 * θ =
            (1 - δ) ^ 2 + (8 * θ - 1) * (1 - δ ^ 2) := by ring
        rw [hid]
        have h1 : 0 < (1 - δ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hδlt)
        have h2 : 0 ≤ (8 * θ - 1) * (1 - δ ^ 2) := mul_nonneg (by linarith) (by nlinarith)
        linarith
      · simp only [↓reduceIte]
        have hid : 3 * ((2 - 8 * θ / 3) * δ ^ 2 - 2 * δ + 20 * θ / 3) =
            (5 * (δ - 3 / 5) ^ 2 + 7 / 10) + (8 * θ - 1) * (5 / 2 - δ ^ 2) := by ring
        have hpos3 : 0 < 3 * ((2 - 8 * θ / 3) * δ ^ 2 - 2 * δ + 20 * θ / 3) := by
          rw [hid]
          have h1 : 0 < 5 * (δ - 3 / 5) ^ 2 + 7 / 10 := by positivity
          have h2 : 0 ≤ (8 * θ - 1) * (5 / 2 - δ ^ 2) := mul_nonneg (by linarith) (by nlinarith)
          linarith
        linarith
    have : 0 < avgWCS false (1 / 2) β 1 2 1 1 θ - avgWCS s (1 / 2) β 1 2 δ δ θ := by
      rw [hdiff_eq]
      exact mul_pos (mul_pos two_pos hpoly_pos) ht_neg
    linarith

/-! ### Strict heat-engine 3rd and 4th cumulant bound violations in CS (`.tex:810`) -/

private lemma cs_log3_he_witness (s : Bool) (α ν₂ δ θ : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Measure CyclePath → Prop)
    (hα0 : 0 < α) (hα1 : α < 1) (hν₂ : 1 < ν₂)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hQT : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 →
      avgQTCS s α (Real.log 3 / 2) 1 δ δ θ < 0)
    (hW : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 →
      0 < avgWCS s α (Real.log 3 / 2) 1 ν₂ δ δ θ)
    (hP : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 →
      P α (Real.log 3 / 2) 1 ν₂ δ θ
        (csPathMeasure s α (Real.log 3 / 2) 1 δ δ θ hδ0 (by linarith) hδ0 (by linarith)
          hθ0.le hθ1 hα0.le hα1.le)) :
    ∃ α' β ν₁ ν₂' δ' θ' : ℝ,
      ∃ hδ0' : 0 ≤ δ', ∃ hδ1' : δ' ≤ 1, ∃ hθ0' : 0 ≤ θ', ∃ hθ1' : θ' ≤ 1 / 2,
      ∃ hα0' : 0 ≤ α', ∃ hα1' : α' ≤ 1,
      let μ := csPathMeasure s α' β ν₁ δ' δ' θ' hδ0' hδ1' hδ0' hδ1' hθ0' hθ1' hα0' hα1'
      0 < α' ∧ α' < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂' ∧ δ' < 1 / 2 ∧ 0 < θ' ∧
      0 < avgQMCS s α' β ν₁ ν₂' δ' θ' ∧ avgQTCS s α' β ν₁ δ' δ' θ' < 0 ∧
      0 < avgWCS s α' β ν₁ ν₂' δ' δ' θ' ∧ P α' β ν₁ ν₂' δ' θ' μ := by
  have ht : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 := by simpa using tanh_half_log_three'
  have hqm : 0 < avgQMCS s α (Real.log 3 / 2) 1 ν₂ δ θ := by
    rw [avgQMCS_def, ht]
    have hp : 0 < 2 * csProjProb α s := two_mul_csProjProb_pos α hα0.le hα1.le s
    have h12δ : 0 < 1 - 2 * δ := by linarith
    have hν2_pos : 0 < ν₂ := by linarith
    positivity
  exact ⟨α, Real.log 3 / 2, 1, ν₂, δ, θ, hδ0, by linarith, hθ0.le, hθ1, hα0.le, hα1.le, hα0, hα1,
    div_pos (Real.log_pos (by norm_num)) (by norm_num), one_pos, hν₂, hδhalf, hθ0, hqm, hQT ht,
    hW ht, hP ht⟩

/-- Under `|+⟩_c` (`s = true`) Fourier post-selection inside the strict symmetric heat-engine
regime, both the third- and fourth-cumulant ratio bounds `symEtaCS^n ≤ κ_n(W)/κ_n(Q_M) < 1`
are violated below `0 < symEtaCS^n` and above `1` (`.tex:810`). -/
theorem exists_cs_true_cum3_cum4_violations :
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure true α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS true α β ν₁ ν₂ δ θ ∧ avgQTCS true α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS true α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      (0 : ℝ) < symEtaCS true α ν₁ ν₂ δ θ ^ 3) ∧
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure true α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS true α β ν₁ ν₂ δ θ ∧ avgQTCS true α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS true α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ) ∧
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure true α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS true α β ν₁ ν₂ δ θ ∧ avgQTCS true α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS true α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEtaCS true α ν₁ ν₂ δ θ ^ 4) ∧
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure true α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS true α β ν₁ ν₂ δ θ ∧ avgQTCS true α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS true α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ) := by
  refine ⟨cs_log3_he_witness true (1 / 2) 2 (1 / 8) (1 / 2) (fun α _ ν₁ ν₂ δ θ μ ↦
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      (0 : ℝ) < symEtaCS true α ν₁ ν₂ δ θ ^ 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_true_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_true_half,
          ht]
        norm_num)
      fun ht ↦ ?_,
    cs_log3_he_witness true (1 / 10) (3 / 2) (1 / 10) (1 / 2) (fun _ _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 10) (by norm_num) (by norm_num), csProjProb_true_tenth,
          sqrt_tenth_mul_nine_tenths, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 10) (by norm_num) (by norm_num), avgW_def, csProjProb_true_tenth,
          ht]
        norm_num)
      fun ht ↦ ?_,
    cs_log3_he_witness true (1 / 2) 2 (1 / 8) (1 / 2) (fun α _ ν₁ ν₂ δ θ μ ↦
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEtaCS true α ν₁ ν₂ δ θ ^ 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_true_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_true_half,
          ht]
        norm_num)
      fun ht ↦ ?_,
    cs_log3_he_witness true (1 / 2) 2 (1 / 20) (47 / 100) (fun _ _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_true_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_true_half,
          ht]
        norm_num)
      fun ht ↦ ?_⟩
  · exact ⟨by rw [cumulant_csPathHeatM_three, cum3QMCS_def, csProjProb_true_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_three, cumulant_csPathHeatM_three, cum3WCS_def, moment3WCS_def,
          moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def,
          cum3QMCS_def, csProjProb_true_half, ht]
        norm_num,
      by rw [symEtaCS_def, symEta_def, sqrt_half_mul_half]; norm_num⟩
  · exact ⟨by rw [cumulant_csPathHeatM_three, cum3QMCS_def, csProjProb_true_tenth, ht]; norm_num,
      by
        rw [cumulant_csPathWork_three, cumulant_csPathHeatM_three, cum3WCS_def, moment3WCS_def,
          moment2WCS_def, avgWCS_eq_eff _ (1 / 10) (by norm_num) (by norm_num), avgW_def,
          cum3QMCS_def, csProjProb_true_tenth, ht]
        norm_num⟩
  · exact ⟨by rw [cumulant_csPathHeatM_four, cum4QMCS_def, csProjProb_true_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_four, cumulant_csPathHeatM_four, cum4WCS_def, moment4WCS_def,
          moment3WCS_def, moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num),
          avgW_def, cum4QMCS_def, csProjProb_true_half, ht]
        norm_num,
      by rw [symEtaCS_def, symEta_def, sqrt_half_mul_half]; norm_num⟩
  · exact ⟨by rw [cumulant_csPathHeatM_four, cum4QMCS_def, csProjProb_true_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_four, cumulant_csPathHeatM_four, cum4WCS_def, moment4WCS_def,
          moment3WCS_def, moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num),
          avgW_def, cum4QMCS_def, csProjProb_true_half, ht]
        norm_num⟩

/-- Under `|-⟩_c` (`s = false`) Fourier post-selection inside the strict symmetric heat-engine
regime, both the third- and fourth-cumulant ratio bounds `symEtaCS^n ≤ κ_n(W)/κ_n(Q_M) < 1`
are violated below `0 < symEtaCS^n` and above `1` (`.tex:810`). -/
theorem exists_cs_false_cum3_cum4_violations :
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure false α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS false α β ν₁ ν₂ δ θ ∧ avgQTCS false α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS false α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      (0 : ℝ) < symEtaCS false α ν₁ ν₂ δ θ ^ 3) ∧
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure false α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS false α β ν₁ ν₂ δ θ ∧ avgQTCS false α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS false α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ) ∧
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure false α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS false α β ν₁ ν₂ δ θ ∧ avgQTCS false α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS false α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEtaCS false α ν₁ ν₂ δ θ ^ 4) ∧
    (∃ α β ν₁ ν₂ δ θ : ℝ,
      ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1 / 2,
      ∃ hα0 : 0 ≤ α, ∃ hα1 : α ≤ 1,
      let μ := csPathMeasure false α β ν₁ δ δ θ hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 hα0 hα1
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧
      0 < avgQMCS false α β ν₁ ν₂ δ θ ∧ avgQTCS false α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS false α β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ) := by
  refine ⟨cs_log3_he_witness false (1 / 2) (3 / 2) (1 / 20) (1 / 10) (fun α _ ν₁ ν₂ δ θ μ ↦
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      (0 : ℝ) < symEtaCS false α ν₁ ν₂ δ θ ^ 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_false_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half,
          ht]
        norm_num)
      fun ht ↦ ?_,
    cs_log3_he_witness false (1 / 2) (3 / 2) (1 / 10) (1 / 5) (fun _ _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_false_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half,
          ht]
        norm_num)
      fun ht ↦ ?_,
    cs_log3_he_witness false (1 / 2) (3 / 2) (1 / 10) (1 / 5) (fun α _ ν₁ ν₂ δ θ μ ↦
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEtaCS false α ν₁ ν₂ δ θ ^ 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_false_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half,
          ht]
        norm_num)
      fun ht ↦ ?_,
    cs_log3_he_witness false (1 / 2) (3 / 2) (1 / 20) (3 / 20) (fun _ _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun ht ↦ by
        rw [avgQTCS_eq_grouped _ (1 / 2) (by norm_num) (by norm_num), csProjProb_false_half,
          sqrt_half_mul_half, ht]
        norm_num)
      (fun ht ↦ by
        rw [avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def, csProjProb_false_half,
          ht]
        norm_num)
      fun ht ↦ ?_⟩
  · exact ⟨by rw [cumulant_csPathHeatM_three, cum3QMCS_def, csProjProb_false_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_three, cumulant_csPathHeatM_three, cum3WCS_def, moment3WCS_def,
          moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def,
          cum3QMCS_def, csProjProb_false_half, ht]
        norm_num,
      by rw [symEtaCS_def, symEta_def, sqrt_half_mul_half]; norm_num⟩
  · exact ⟨by rw [cumulant_csPathHeatM_three, cum3QMCS_def, csProjProb_false_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_three, cumulant_csPathHeatM_three, cum3WCS_def, moment3WCS_def,
          moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num), avgW_def,
          cum3QMCS_def, csProjProb_false_half, ht]
        norm_num⟩
  · exact ⟨by rw [cumulant_csPathHeatM_four, cum4QMCS_def, csProjProb_false_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_four, cumulant_csPathHeatM_four, cum4WCS_def, moment4WCS_def,
          moment3WCS_def, moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num),
          avgW_def, cum4QMCS_def, csProjProb_false_half, ht]
        norm_num,
      by rw [symEtaCS_def, symEta_def, sqrt_half_mul_half]; norm_num⟩
  · exact ⟨by rw [cumulant_csPathHeatM_four, cum4QMCS_def, csProjProb_false_half, ht]; norm_num,
      by
        rw [cumulant_csPathWork_four, cumulant_csPathHeatM_four, cum4WCS_def, moment4WCS_def,
          moment3WCS_def, moment2WCS_def, avgWCS_eq_eff _ (1 / 2) (by norm_num) (by norm_num),
          avgW_def, cum4QMCS_def, csProjProb_false_half, ht]
        norm_num⟩

end Papers.arxiv_2305_10285

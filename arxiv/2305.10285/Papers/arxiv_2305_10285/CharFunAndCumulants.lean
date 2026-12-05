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

public import Papers.arxiv_2305_10285.Defs

/-!
# Characteristic Functions and First Two Cumulants of the Monitored Otto Cycle

Formalizes the two-point measurement (TPM) 16-path probability distribution, Table 1 path values,
the closed-form characteristic functions `chiArbitrary` and `chiUnital` for arbitrary and unital
qubit channels, the backward-cycle correspondence `δ ↔ ζ`, the path-measure integration and
first two cumulants of heat and work, the First Law `Q_M + Q_T = W`, and the special-limit
and population-inversion results of Sections II.B–II.D and Appendix A.

## Main declarations
* `Papers.arxiv_2305_10285.tpmPathProb`, `Papers.arxiv_2305_10285.tpmPathProb_eq_pathProb`,
  `Papers.arxiv_2305_10285.table1_path_values`,
  `Papers.arxiv_2305_10285.tpmCharFun_eq_ottoCharFun`
* `Papers.arxiv_2305_10285.ottoCharFun_eq_chiArbitrary`,
  `Papers.arxiv_2305_10285.chiArbitrary_one_eq_chiUnital`,
  `Papers.arxiv_2305_10285.tpmCharFun_unital_eq_chiUnital`,
  `Papers.arxiv_2305_10285.tpmCharFun_backward_eq_chiUnital`
* `Papers.arxiv_2305_10285.integral_pathMeasure`,
  `Papers.arxiv_2305_10285.cumulant_pathHeatM_one`,
  `Papers.arxiv_2305_10285.cumulant_pathHeatM_two`,
  `Papers.arxiv_2305_10285.cumulant_pathHeatT_one`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_one`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_two`,
  `Papers.arxiv_2305_10285.avgQM_add_avgQT`
* `Papers.arxiv_2305_10285.cumulant_pathHeatM_theta_zero`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_all_zero`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_odd_zero_beta`,
  `Papers.arxiv_2305_10285.cumulant_pathHeatM_odd_zero_beta`,
  `Papers.arxiv_2305_10285.varW_zero_zero_eq_zero_iff`,
  `Papers.arxiv_2305_10285.pauliChannel_diagonal_eq`,
  `Papers.arxiv_2305_10285.pauliChannel_excited_pop_mem_Icc`
* `Papers.arxiv_2305_10285.ottoCharFunC`, `Papers.arxiv_2305_10285.chiUnitalC`,
  `Papers.arxiv_2305_10285.ottoMgf`,
  `Papers.arxiv_2305_10285.mgf_pathWork_eq_chiUnital_re`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_eq_iteratedDeriv_log_chiUnital`,
  `Papers.arxiv_2305_10285.deriv_deriv_log_ottoMgf_eq_covariance`,
  `Papers.arxiv_2305_10285.centralMoment_eq_cumulant_two_three`,
  `Papers.arxiv_2305_10285.exists_cumulant_four_ne_centralMoment`,
  `Papers.arxiv_2305_10285.varQM_zero_eq_zero_iff`

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Sections II.B–II.D (Eqs. 141–265) and Appendix A
  (Eqs. 847–915 and Table 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10285

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped Papers.arxiv_2305_10285

/-! ### TPM 16-path probability, Table 1, and characteristic function -/

/-- Joint TPM probability along cycle path `ω = (n, m, k, l)` for unitaries `U, V` and qubit
quantum channel `Φ` in eigenbases `B₁, B₂` (Eq. 141 / Eq. 154). -/
def tpmPathProb (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (β ν₁ : ℝ) (ω : CyclePath) : ℝ :=
  gibbsPop β ν₁ ω.1 * transProbU B₁ B₂ U ω.1 ω.2.1 *
    transProbChannel B₂ Φ ω.2.1 ω.2.2.1 * transProbV B₁ B₂ V ω.2.2.1 ω.2.2.2

/-- Definitional expansion of `tpmPathProb`. -/
lemma tpmPathProb_def (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (β ν₁ : ℝ) (ω : CyclePath) :
    tpmPathProb B₁ B₂ U V Φ β ν₁ ω =
      gibbsPop β ν₁ ω.1 * transProbU B₁ B₂ U ω.1 ω.2.1 *
        transProbChannel B₂ Φ ω.2.1 ω.2.2.1 * transProbV B₁ B₂ V ω.2.2.1 ω.2.2.2 := by
  rfl

/-- Kraus-operator form of `tpmPathProb` matching Eq. (141) and Table 1. -/
lemma tpmPathProb_kraus (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 2) (Fin 2) ℂ) (β ν₁ : ℝ) (ω : CyclePath) :
    tpmPathProb B₁ B₂ U V (Matrix.krausChannel K) β ν₁ ω =
      gibbsPop β ν₁ ω.1 * transProbU B₁ B₂ U ω.1 ω.2.1 *
        (∑ j : ι, ‖(B₂.1ᴴ * K j * B₂.1) ω.2.2.1 ω.2.1‖ ^ 2) *
        transProbV B₁ B₂ V ω.2.2.1 ω.2.2.2 := by
  rw [tpmPathProb_def, transProbChannel_kraus]

/-- For any qubit quantum channel `Φ`, `tpmPathProb` reduces to `pathProb` in terms of the four
transition parameters `δ, ζ, θ, h`. -/
theorem tpmPathProb_eq_pathProb (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (β ν₁ : ℝ) (ω : CyclePath) :
    tpmPathProb B₁ B₂ U V Φ β ν₁ ω =
      pathProb β ν₁ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V) (thetaOf B₂ Φ) (hParamOf B₂ Φ) ω := by
  rw [tpmPathProb_def, pathProb_def, transProbU_eq, transProbChannel_eq B₂ hΦ, transProbV_eq]

/-- Explicit path probabilities and stochastic work/heat values for all 16 cycle paths in Table 1
(rows 1–16; note that row 14 of Table 1 in the source prints `{}_2⟨+|V|-⟩_1` instead of
`{}_1⟨+|V|-⟩_2`, which equals `ζ` as used in Appendix A Eq. 870). -/
theorem table1_path_values (β ν₁ ν₂ δ ζ θ h : ℝ) (ω : CyclePath) :
    pathProb β ν₁ δ ζ θ h ω =
      (let Z := partitionFn β ν₁
      let ep := Real.exp (β * ν₁)
      let em := Real.exp (-(β * ν₁))
      match ω with
      | (1, 1, 1, 1) => ep / Z * (1 - δ) * (h - θ) * (1 - ζ)
      | (1, 1, 1, 0) => ep / Z * (1 - δ) * (h - θ) * ζ
      | (1, 1, 0, 1) => ep / Z * (1 - δ) * (1 - h + θ) * ζ
      | (1, 1, 0, 0) => ep / Z * (1 - δ) * (1 - h + θ) * (1 - ζ)
      | (1, 0, 1, 1) => ep / Z * δ * θ * (1 - ζ)
      | (1, 0, 1, 0) => ep / Z * δ * θ * ζ
      | (1, 0, 0, 1) => ep / Z * δ * (1 - θ) * ζ
      | (1, 0, 0, 0) => ep / Z * δ * (1 - θ) * (1 - ζ)
      | (0, 1, 1, 1) => em / Z * δ * (h - θ) * (1 - ζ)
      | (0, 1, 1, 0) => em / Z * δ * (h - θ) * ζ
      | (0, 1, 0, 1) => em / Z * δ * (1 - h + θ) * ζ
      | (0, 1, 0, 0) => em / Z * δ * (1 - h + θ) * (1 - ζ)
      | (0, 0, 1, 1) => em / Z * (1 - δ) * θ * (1 - ζ)
      | (0, 0, 1, 0) => em / Z * (1 - δ) * θ * ζ
      | (0, 0, 0, 1) => em / Z * (1 - δ) * (1 - θ) * ζ
      | (0, 0, 0, 0) => em / Z * (1 - δ) * (1 - θ) * (1 - ζ)) ∧
    pathWork ν₁ ν₂ ω = (match ω with
      | (1, 1, 1, 1) => 0
      | (1, 1, 1, 0) => -2 * ν₁
      | (1, 1, 0, 1) => 2 * ν₂
      | (1, 1, 0, 0) => 2 * (ν₂ - ν₁)
      | (1, 0, 1, 1) => -2 * ν₂
      | (1, 0, 1, 0) => -2 * (ν₁ + ν₂)
      | (1, 0, 0, 1) => 0
      | (1, 0, 0, 0) => -2 * ν₁
      | (0, 1, 1, 1) => 2 * ν₁
      | (0, 1, 1, 0) => 0
      | (0, 1, 0, 1) => 2 * (ν₁ + ν₂)
      | (0, 1, 0, 0) => 2 * ν₂
      | (0, 0, 1, 1) => 2 * (ν₁ - ν₂)
      | (0, 0, 1, 0) => -2 * ν₂
      | (0, 0, 0, 1) => 2 * ν₁
      | (0, 0, 0, 0) => 0) ∧
    pathHeatM ν₂ ω = (match ω with
      | (1, 1, 1, 1) => 0
      | (1, 1, 1, 0) => 0
      | (1, 1, 0, 1) => 2 * ν₂
      | (1, 1, 0, 0) => 2 * ν₂
      | (1, 0, 1, 1) => -2 * ν₂
      | (1, 0, 1, 0) => -2 * ν₂
      | (1, 0, 0, 1) => 0
      | (1, 0, 0, 0) => 0
      | (0, 1, 1, 1) => 0
      | (0, 1, 1, 0) => 0
      | (0, 1, 0, 1) => 2 * ν₂
      | (0, 1, 0, 0) => 2 * ν₂
      | (0, 0, 1, 1) => -2 * ν₂
      | (0, 0, 1, 0) => -2 * ν₂
      | (0, 0, 0, 1) => 0
      | (0, 0, 0, 0) => 0) := by
  rcases ω with ⟨n, m, k, l⟩
  refine ⟨?_, ?_, ?_⟩
  · fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;>
      simp [pathProb_def, gibbsPop_zero, gibbsPop_one, partitionFn_def]
  · fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;>
      simp [pathWork_def, levelSign_zero, levelSign_one] <;> ring
  · fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;>
      simp [pathHeatM_def, levelSign_zero, levelSign_one] <;> ring

/-- TPM characteristic function `χ(γ_W, γ_M)_F` computed directly from `tpmPathProb` (Eq. 154). -/
def tpmCharFun (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (β ν₁ ν₂ γW γM : ℝ) : ℂ :=
  ∑ ω : CyclePath, (tpmPathProb B₁ B₂ U V Φ β ν₁ ω : ℂ) *
    Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω : ℝ) : ℂ))

/-- Definitional expansion of `tpmCharFun`. -/
lemma tpmCharFun_def (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (β ν₁ ν₂ γW γM : ℝ) :
    tpmCharFun B₁ B₂ U V Φ β ν₁ ν₂ γW γM =
      ∑ ω : CyclePath, (tpmPathProb B₁ B₂ U V Φ β ν₁ ω : ℂ) *
        Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω : ℝ) : ℂ)) := by
  rfl

/-- For any quantum channel `Φ`, `tpmCharFun` equals `ottoCharFun` evaluated at `δ, ζ, θ, h`. -/
theorem tpmCharFun_eq_ottoCharFun (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (β ν₁ ν₂ γW γM : ℝ) :
    tpmCharFun B₁ B₂ U V Φ β ν₁ ν₂ γW γM =
      ottoCharFun β ν₁ ν₂ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V)
        (thetaOf B₂ Φ) (hParamOf B₂ Φ) γW γM := by
  rw [tpmCharFun_def, ottoCharFun_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [tpmPathProb_eq_pathProb B₁ B₂ U V hΦ]

/-! ### Characteristic functions for arbitrary and unital channels, and backward cycle -/

/-- The 16-path characteristic function `ottoCharFun` equals the grouped expression `chiArbitrary`
for arbitrary qubit channels (Eq. 169 / Eq. 862). -/
theorem ottoCharFun_eq_chiArbitrary (β ν₁ ν₂ δ ζ θ h γW γM : ℝ) :
    ottoCharFun β ν₁ ν₂ δ ζ θ h γW γM = chiArbitrary β ν₁ ν₂ δ ζ θ h γW γM := by
  have htp (ω : CyclePath) := table1_path_values β ν₁ ν₂ δ ζ θ h ω
  rw [ottoCharFun_def, chiArbitrary_def]
  dsimp only
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, (htp _).1, (htp _).2.1, (htp _).2.2]
  simp only [mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero,
    mul_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp,
    partitionFn_def, Complex.ofReal_cosh]
  have hWm : Complex.exp (Complex.I * ((γW : ℂ) * (-2 * ν₁))) =
      Complex.exp (-(2 * Complex.I * γW * ν₁)) := by congr 1; ring
  have hWp : Complex.exp (Complex.I * ((γW : ℂ) * (2 * ν₁))) =
      Complex.exp (2 * Complex.I * γW * ν₁) := by congr 1; ring
  have he2p : Complex.exp (Complex.I * ((γW : ℂ) * (2 * ν₂) + γM * (2 * ν₂))) =
      Complex.exp (2 * Complex.I * γW * ν₂) * Complex.exp (2 * Complex.I * γM * ν₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2m : Complex.exp (Complex.I * ((γW : ℂ) * (-2 * ν₂) + γM * (-2 * ν₂))) =
      Complex.exp (-(2 * Complex.I * γW * ν₂)) * Complex.exp (-(2 * Complex.I * γM * ν₂)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he21p : Complex.exp (Complex.I * ((γW : ℂ) * (2 * (ν₂ - ν₁)) + γM * (2 * ν₂))) =
      Complex.exp (2 * Complex.I * γW * (ν₂ - ν₁)) * Complex.exp (2 * Complex.I * γM * ν₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he21m : Complex.exp (Complex.I * ((γW : ℂ) * (2 * (ν₁ - ν₂)) + γM * (-2 * ν₂))) =
      Complex.exp (-(2 * Complex.I * γW * (ν₂ - ν₁))) *
        Complex.exp (-(2 * Complex.I * γM * ν₂)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he12p : Complex.exp (Complex.I * ((γW : ℂ) * (2 * (ν₁ + ν₂)) + γM * (2 * ν₂))) =
      Complex.exp (2 * Complex.I * γW * (ν₁ + ν₂)) * Complex.exp (2 * Complex.I * γM * ν₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he12m : Complex.exp (Complex.I * ((γW : ℂ) * (-2 * (ν₁ + ν₂)) + γM * (-2 * ν₂))) =
      Complex.exp (-(2 * Complex.I * γW * (ν₁ + ν₂))) *
        Complex.exp (-(2 * Complex.I * γM * ν₂)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hWm, hWp, he2p, he2m, he21p, he21m, he12p, he12m]
  ring

private lemma two_mul_cos_eq_exp_add (z : ℂ) :
    2 * Complex.cos z = Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) := by
  rw [Complex.cos, neg_mul, mul_div_cancel₀ _ two_ne_zero, add_comm]

private lemma two_mul_cos_sub_I_mul (A B : ℂ) :
    2 * Complex.cos (A - Complex.I * B) =
      Complex.exp B * Complex.exp (A * Complex.I) +
        Complex.exp (-B) * Complex.exp (-(A * Complex.I)) := by
  rw [two_mul_cos_eq_exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (A - Complex.I * B) * Complex.I = B + A * Complex.I := by
    calc (A - Complex.I * B) * Complex.I
        = -(B * (Complex.I * Complex.I)) + A * Complex.I := by ring
      _ = B + A * Complex.I := by rw [Complex.I_mul_I]; ring
  have h2 : -(B + A * Complex.I) = -B + -(A * Complex.I) := by ring
  rw [h1, h2]

private lemma two_mul_cos_add_I_mul (A B : ℂ) :
    2 * Complex.cos (A + Complex.I * B) =
      Complex.exp B * Complex.exp (-(A * Complex.I)) +
        Complex.exp (-B) * Complex.exp (A * Complex.I) := by
  have h : A + Complex.I * B = A - Complex.I * (-B) := by ring
  rw [h, two_mul_cos_sub_I_mul, neg_neg, add_comm]

/-- Setting `h = 1` specializes `chiArbitrary` to the closed-form cosine expression `chiUnital`
for unital qubit channels (Eq. 201 / Eq. 900). -/
theorem chiArbitrary_one_eq_chiUnital (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    chiArbitrary β ν₁ ν₂ δ ζ θ 1 γW γM = chiUnital β ν₁ ν₂ δ ζ θ γW γM := by
  rw [chiArbitrary_def, chiUnital_def]
  have hZ_ne : (partitionFn β ν₁ : ℂ) ≠ 0 := by
    exact_mod_cast (partitionFn_pos β ν₁).ne'
  have hZ_sum : Complex.exp ((β : ℂ) * ν₁) + Complex.exp (-((β : ℂ) * ν₁)) =
      (partitionFn β ν₁ : ℂ) := by
    rw [partitionFn_def, Real.cosh_eq]
    push_cast
    ring
  dsimp only
  push_cast
  rw [show (2 * (γW : ℂ) + Complex.I * β) * ν₁ =
      (2 * γW * ν₁) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul,
    show 2 * ((γW : ℂ) + γM) * ν₂ - Complex.I * β * ν₁ =
      (2 * γW * ν₂ + 2 * γM * ν₂) - Complex.I * (β * ν₁) by ring,
    two_mul_cos_sub_I_mul,
    show 2 * ((γW : ℂ) * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁ =
      (2 * γW * (ν₂ - ν₁) + 2 * γM * ν₂) - Complex.I * (β * ν₁) by ring,
    two_mul_cos_sub_I_mul,
    show 2 * ((γW : ℂ) + γM) * ν₂ + Complex.I * β * ν₁ =
      (2 * γW * ν₂ + 2 * γM * ν₂) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul,
    show 2 * (((ν₁ : ℂ) + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁ =
      (2 * γW * (ν₁ + ν₂) + 2 * γM * ν₂) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul]
  have hexp1 : (2 * (γW : ℂ) * ν₁) * Complex.I = 2 * Complex.I * γW * ν₁ := by ring
  have hexp2 : (2 * (γW : ℂ) * ν₂ + 2 * γM * ν₂) * Complex.I =
      2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂ := by ring
  have hexp3 : (2 * (γW : ℂ) * (ν₂ - ν₁) + 2 * γM * ν₂) * Complex.I =
      2 * Complex.I * γW * (ν₂ - ν₁) + 2 * Complex.I * γM * ν₂ := by ring
  have hexp4 : (2 * (γW : ℂ) * (ν₁ + ν₂) + 2 * γM * ν₂) * Complex.I =
      2 * Complex.I * γW * (ν₁ + ν₂) + 2 * Complex.I * γM * ν₂ := by ring
  rw [hexp1, hexp2, hexp3, hexp4]
  simp only [neg_add, Complex.exp_add]
  field_simp [hZ_ne]
  rw [← hZ_sum]
  ring

/-- `ottoCharFun` at `h = 1` equals `chiUnital`. -/
theorem ottoCharFun_unital_eq_chiUnital (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    ottoCharFun β ν₁ ν₂ δ ζ θ 1 γW γM = chiUnital β ν₁ ν₂ δ ζ θ γW γM := by
  rw [ottoCharFun_eq_chiArbitrary, chiArbitrary_one_eq_chiUnital]

/-- For any unital qubit quantum channel `Φ`, `tpmCharFun` equals `chiUnital`. -/
theorem tpmCharFun_unital_eq_chiUnital (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (hun : Φ 1 = 1) (β ν₁ ν₂ γW γM : ℝ) :
    tpmCharFun B₁ B₂ U V Φ β ν₁ ν₂ γW γM =
      chiUnital β ν₁ ν₂ (deltaOf B₁ B₂ U) (zetaOf B₁ B₂ V) (thetaOf B₂ Φ) γW γM := by
  rw [tpmCharFun_eq_ottoCharFun B₁ B₂ U V hΦ, hParamOf_eq_one B₂ hun,
    ottoCharFun_unital_eq_chiUnital]

/-- Probability normalization: `chiUnital β ν₁ ν₂ δ ζ θ 0 0 = 1`. -/
@[simp]
theorem chiUnital_zero_zero (β ν₁ ν₂ δ ζ θ : ℝ) :
    chiUnital β ν₁ ν₂ δ ζ θ 0 0 = 1 := by
  rw [← ottoCharFun_unital_eq_chiUnital, ottoCharFun_def]
  simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, sum_pathProb_eq_one, Complex.ofReal_one]

/-- The conjugate transpose of a `2 × 2` unitary matrix is unitary. -/
lemma unitary_conjTranspose_mem (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    W.1ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [star_eq_conjTranspose] using unitary_conjTranspose_mul W

/-- The adjoint map of a trace-preserving channel is unital: `Matrix.adjointMap Φ 1 = 1`. -/
lemma adjointMap_one_eq_one {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) : Matrix.adjointMap Φ 1 = 1 := by
  ext i j
  have htr := Matrix.trace_mul_adjointMap_eq Φ 1 (Matrix.single j i (1 : ℂ))
  rw [Matrix.one_mul, hΦ.isTracePreservingMap, Matrix.trace_mul_single] at htr
  simp only [MulOpposite.op_one, one_smul] at htr
  rw [htr]
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace]

/-- Reversing `V` (`V_B = Vᴴ`) maps its forward expansion parameter `deltaOf` to
`zetaOf B₁ B₂ V`. -/
theorem deltaOf_conjTranspose_eq_zetaOf (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V.1ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    deltaOf B₁ B₂ ⟨V.1ᴴ, hV⟩ = zetaOf B₁ B₂ V := by
  have hconj : B₂.1ᴴ * V.1ᴴ * B₁.1 = (B₁.1ᴴ * V.1 * B₂.1)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [deltaOf_def, transProbU_def, hconj, Matrix.conjTranspose_apply, norm_star,
    ← transProbV_def B₁ B₂ V 0 1, transProbV_eq]
  simp

/-- Reversing `U` (`U_B = Uᴴ`) maps its backward compression parameter `zetaOf` to
`deltaOf B₁ B₂ U`. -/
theorem zetaOf_conjTranspose_eq_deltaOf (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : U.1ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    zetaOf B₁ B₂ ⟨U.1ᴴ, hU⟩ = deltaOf B₁ B₂ U := by
  have hconj : B₁.1ᴴ * U.1ᴴ * B₂.1 = (B₂.1ᴴ * U.1 * B₁.1)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [zetaOf_def, transProbV_def, hconj, Matrix.conjTranspose_apply, norm_star,
    ← transProbU_def B₁ B₂ U 0 1, transProbU_eq]
  simp

/-- Backward TPM characteristic function correspondence: replacing `(U, Φ, V)` by
`(Vᴴ, Φ†, Uᴴ)` swaps `δ ↔ ζ` while keeping `θ` unchanged (Eqs. 908–915). -/
theorem tpmCharFun_backward_eq_chiUnital (B₁ B₂ U V : Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V.1ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : U.1ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (hun : Φ 1 = 1) (β ν₁ ν₂ γW γM : ℝ) :
    tpmCharFun B₁ B₂ ⟨V.1ᴴ, hV⟩ ⟨U.1ᴴ, hU⟩ (Matrix.adjointMap Φ) β ν₁ ν₂ γW γM =
      chiUnital β ν₁ ν₂ (zetaOf B₁ B₂ V) (deltaOf B₁ B₂ U) (thetaOf B₂ Φ) γW γM := by
  have hΦ_adj := isQuantumChannel_adjointMap_of_unital hΦ hun
  have hun_adj := adjointMap_one_eq_one hΦ
  rw [tpmCharFun_unital_eq_chiUnital B₁ B₂ ⟨V.1ᴴ, hV⟩ ⟨U.1ᴴ, hU⟩ hΦ_adj hun_adj,
    deltaOf_conjTranspose_eq_zetaOf, zetaOf_conjTranspose_eq_deltaOf,
    thetaOf_adjointMap_of_unital B₂ hΦ hun]

/-! ### Path-measure integration, First Law, and first two cumulants -/

/-- Bochner integral over `pathMeasure` expressed as the 16-path weighted sum. -/
theorem integral_pathMeasure (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ)
    (f : CyclePath → ℝ) :
    ∫ ω, f ω ∂(pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      ∑ ω : CyclePath, pathProb β ν₁ δ ζ θ h ω * f ω := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Measure.real, pathMeasure_singleton,
      ENNReal.toReal_ofReal (pathProb_nonneg β ν₁ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1 ω),
      smul_eq_mul]
  · exact Integrable.of_finite

/-- Every real-valued function on `CyclePath` has exponential moments of all orders under
`pathMeasure`. -/
theorem integrableExpSet_pathMeasure (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ)
    (X : CyclePath → ℝ) :
    integrableExpSet X (pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Integrable.of_finite

/-- `0` lies in the interior of `integrableExpSet X (pathMeasure ...)` for every `X`. -/
theorem zero_mem_interior_integrableExpSet_pathMeasure (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ)
    (X : CyclePath → ℝ) :
    (0 : ℝ) ∈ interior
      (integrableExpSet X (pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1)) := by
  rw [integrableExpSet_pathMeasure, interior_univ]
  trivial

/-- Stochastic heat `Q_T` absorbed from the cold thermal bath during stroke `D → A`, satisfying
the pathwise First Law `Q_M + Q_T = W` (`pathHeatT = pathWork - pathHeatM`). -/
def pathHeatT (ν₁ ν₂ : ℝ) (ω : CyclePath) : ℝ :=
  pathWork ν₁ ν₂ ω - pathHeatM ν₂ ω

/-- Definitional expansion of `pathHeatT`. -/
lemma pathHeatT_def (ν₁ ν₂ : ℝ) (ω : CyclePath) :
    pathHeatT ν₁ ν₂ ω = pathWork ν₁ ν₂ ω - pathHeatM ν₂ ω := by
  rfl

/-- `pathHeatT` equals the energy change `ν_n - ν_l` during thermalization `D → A`. -/
lemma pathHeatT_eq (ν₁ ν₂ : ℝ) (ω : CyclePath) :
    pathHeatT ν₁ ν₂ ω = levelSign ω.1 * ν₁ - levelSign ω.2.2.2 * ν₁ := by
  rw [pathHeatT_def, pathWork_def, pathHeatM_def]
  ring

/-- Pathwise First Law of thermodynamics: `Q_M(ω) + Q_T(ω) = W(ω)`. -/
lemma pathWork_eq_pathHeatM_add_pathHeatT (ν₁ ν₂ : ℝ) (ω : CyclePath) :
    pathWork ν₁ ν₂ ω = pathHeatM ν₂ ω + pathHeatT ν₁ ν₂ ω := by
  rw [pathHeatT_def]
  ring

private lemma gibbsPop_zero_eq_tanh (β ν₁ : ℝ) :
    gibbsPop β ν₁ 0 = (1 - Real.tanh (β * ν₁)) / 2 := by
  linarith [gibbsPop_zero_add_one β ν₁, gibbsPop_one_sub_zero β ν₁]

private lemma gibbsPop_one_eq_tanh (β ν₁ : ℝ) :
    gibbsPop β ν₁ 1 = (1 + Real.tanh (β * ν₁)) / 2 := by
  linarith [gibbsPop_zero_add_one β ν₁, gibbsPop_one_sub_zero β ν₁]

/-- Exact first moment (and first cumulant) of `Q_M` for a unital channel (`h = 1`, Eq. 215). -/
theorem cumulant_pathHeatM_one (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    cumulant (pathHeatM ν₂) 1
        (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      avgQM β ν₁ ν₂ δ θ := by
  rw [cumulant_one_eq_moment (zero_mem_interior_integrableExpSet_pathMeasure ..), moment_def]
  simp only [pow_one, integral_pathMeasure, Fintype.sum_prod_type, Fin.sum_univ_two,
    pathProb_def, pathHeatM_def, levelSign_zero, levelSign_one, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, gibbsPop_zero_eq_tanh, gibbsPop_one_eq_tanh, avgQM_def]
  ring

/-- Exact second cumulant (variance) of `Q_M` for a unital channel (`h = 1`, Eq. 218). -/
theorem cumulant_pathHeatM_two (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    cumulant (pathHeatM ν₂) 2
        (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      varQM β ν₁ ν₂ δ θ := by
  rw [cumulant_two_eq_moment (zero_mem_interior_integrableExpSet_pathMeasure ..),
    moment_def, moment_def]
  simp only [pow_one, Pi.pow_apply, integral_pathMeasure, Fintype.sum_prod_type,
    Fin.sum_univ_two, pathProb_def, pathHeatM_def, levelSign_zero, levelSign_one, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh, gibbsPop_one_eq_tanh, varQM_def]
  ring

/-- Exact first cumulant of the thermal-bath heat `Q_T` for a unital channel
(`h = 1`, Eq. 221). -/
theorem cumulant_pathHeatT_one (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    cumulant (pathHeatT ν₁ ν₂) 1
        (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      avgQT β ν₁ δ ζ θ := by
  rw [cumulant_one_eq_moment (zero_mem_interior_integrableExpSet_pathMeasure ..), moment_def]
  simp only [pow_one, integral_pathMeasure, Fintype.sum_prod_type, Fin.sum_univ_two,
    pathProb_def, pathHeatT_eq, levelSign_zero, levelSign_one, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, gibbsPop_zero_eq_tanh, gibbsPop_one_eq_tanh, avgQT_def]
  ring

/-- Exact first cumulant of extracted work `W` for a unital channel (`h = 1`, Eq. 225). -/
theorem cumulant_pathWork_one (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    cumulant (pathWork ν₁ ν₂) 1
        (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      avgW β ν₁ ν₂ δ ζ θ := by
  rw [cumulant_one_eq_moment (zero_mem_interior_integrableExpSet_pathMeasure ..), moment_def]
  simp only [pow_one, integral_pathMeasure, Fintype.sum_prod_type, Fin.sum_univ_two,
    pathProb_def, pathWork_def, levelSign_zero, levelSign_one, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, gibbsPop_zero_eq_tanh, gibbsPop_one_eq_tanh, avgW_def]
  ring

/-- Exact second cumulant (variance) of extracted work `W` for a unital channel
(`h = 1`, Eq. 230). -/
theorem cumulant_pathWork_two (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    cumulant (pathWork ν₁ ν₂) 2
        (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      varW β ν₁ ν₂ δ ζ θ := by
  rw [cumulant_two_eq_moment (zero_mem_interior_integrableExpSet_pathMeasure ..),
    moment_def, moment_def]
  simp only [pow_one, Pi.pow_apply, integral_pathMeasure, Fintype.sum_prod_type,
    Fin.sum_univ_two, pathProb_def, pathWork_def, levelSign_zero, levelSign_one, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh, gibbsPop_one_eq_tanh, varW_def]
  ring

/-- First Law for averages: `⟨⟨Q_M⟩⟩_F + ⟨⟨Q_T⟩⟩ = ⟨⟨W⟩⟩_F`. -/
theorem avgQM_add_avgQT (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQM β ν₁ ν₂ δ θ + avgQT β ν₁ δ ζ θ = avgW β ν₁ ν₂ δ ζ θ := by
  rw [avgQM_def, avgQT_def, avgW_def]
  ring

/-! ### Special limits (`θ = 0`, `β = 0`, `δ = ζ = 0`) and Pauli population inversion -/

private lemma ae_zero_of_forall_eq_zero_or_prob_zero {β ν₁ δ ζ θ h : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ)
    {X : CyclePath → ℝ}
    (hX : ∀ ω : CyclePath, pathProb β ν₁ δ ζ θ h ω = 0 ∨ X ω = 0) :
    X =ᵐ[pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω : CyclePath | ¬ X ω = (0 : CyclePath → ℝ) ω} ⊆
      ⋃ ω : CyclePath, if pathProb β ν₁ δ ζ θ h ω = 0 then ({ω} : Set CyclePath) else ∅ := by
    intro ω hω
    refine Set.mem_iUnion.mpr ⟨ω, ?_⟩
    simp [(hX ω).resolve_right hω]
  refine measure_mono_null hsub (measure_iUnion_null fun ω ↦ ?_)
  split_ifs with hω
  · rw [pathMeasure_singleton, hω, ENNReal.ofReal_zero]
  · simp

/-- When `θ = 0` (`h = 1`), `Q_M` vanishes almost everywhere under `pathMeasure`. -/
theorem pathHeatM_ae_zero_of_theta_zero (β ν₁ ν₂ δ ζ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hh0 : 0 ≤ (1 : ℝ) - 0) (hh1 : 0 ≤ (1 : ℝ) - 1 + 0) :
    pathHeatM ν₂ =ᵐ[pathMeasure β ν₁ δ ζ 0 1 hδ0 hδ1 hζ0 hζ1 le_rfl zero_le_one hh0 hh1] 0 := by
  refine ae_zero_of_forall_eq_zero_or_prob_zero hδ0 hδ1 hζ0 hζ1 le_rfl zero_le_one hh0 hh1
    fun ω ↦ ?_
  rcases ω with ⟨n, m, k, l⟩
  fin_cases m <;> fin_cases k
  · right; simp [pathHeatM_def]
  · left; simp [pathProb_def]
  · left; simp [pathProb_def]
  · right; simp [pathHeatM_def]

/-- When `θ = 0`, all cumulants of `Q_M` vanish (Sec. II.D line 237). -/
theorem cumulant_pathHeatM_theta_zero (β ν₁ ν₂ δ ζ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hh0 : 0 ≤ (1 : ℝ) - 0) (hh1 : 0 ≤ (1 : ℝ) - 1 + 0) (n : ℕ) :
    cumulant (pathHeatM ν₂) n
      (pathMeasure β ν₁ δ ζ 0 1 hδ0 hδ1 hζ0 hζ1 le_rfl zero_le_one hh0 hh1) = 0 := by
  rw [cumulant_congr_ae (pathHeatM_ae_zero_of_theta_zero β ν₁ ν₂ δ ζ hδ0 hδ1 hζ0 hζ1 hh0 hh1),
    cumulant_zero_fun]

/-- When `δ = ζ = θ = 0`, the unital characteristic function is identically `1` (line 249). -/
@[simp]
theorem chiUnital_zero_zero_zero (β ν₁ ν₂ γW γM : ℝ) :
    chiUnital β ν₁ ν₂ 0 0 0 γW γM = 1 := by
  simp [chiUnital_def]

/-- When `δ = ζ = θ = 0` (`h = 1`), `W` vanishes almost everywhere under `pathMeasure`. -/
theorem pathWork_ae_zero_of_all_zero (β ν₁ ν₂ : ℝ) :
    pathWork ν₁ ν₂ =ᵐ[pathMeasure β ν₁ 0 0 0 1 le_rfl zero_le_one le_rfl zero_le_one
      le_rfl zero_le_one (by norm_num) (by norm_num)] 0 := by
  refine ae_zero_of_forall_eq_zero_or_prob_zero
    le_rfl zero_le_one le_rfl zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num)
    fun ω ↦ ?_
  rcases ω with ⟨n, m, k, l⟩
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;>
    simp [pathProb_def, pathWork_def]

/-- When `δ = ζ = θ = 0`, all cumulants of `W` vanish (Sec. II.D line 249). -/
theorem cumulant_pathWork_all_zero (β ν₁ ν₂ : ℝ) (n : ℕ) :
    cumulant (pathWork ν₁ ν₂) n (pathMeasure β ν₁ 0 0 0 1 le_rfl zero_le_one le_rfl zero_le_one
      le_rfl zero_le_one (by norm_num) (by norm_num)) = 0 := by
  rw [cumulant_congr_ae (pathWork_ae_zero_of_all_zero β ν₁ ν₂), cumulant_zero_fun]

/-- At infinite temperature (`β = 0`), average channel heat `avgQM` vanishes. -/
@[simp]
theorem avgQM_zero_beta (ν₁ ν₂ δ θ : ℝ) : avgQM 0 ν₁ ν₂ δ θ = 0 := by
  simp [avgQM_def]

/-- At infinite temperature (`β = 0`), average thermal-bath heat `avgQT` vanishes. -/
@[simp]
theorem avgQT_zero_beta (ν₁ δ ζ θ : ℝ) : avgQT 0 ν₁ δ ζ θ = 0 := by
  simp [avgQT_def]

/-- At infinite temperature (`β = 0`), average extracted work `avgW` vanishes. -/
@[simp]
theorem avgW_zero_beta (ν₁ ν₂ δ ζ θ : ℝ) : avgW 0 ν₁ ν₂ δ ζ θ = 0 := by
  simp [avgW_def]

private def flipBit (i : Fin 2) : Fin 2 := 1 - i

private lemma flipBit_flipBit (i : Fin 2) : flipBit (flipBit i) = i := by
  fin_cases i <;> rfl

private lemma flipBit_inj {i j : Fin 2} : flipBit i = flipBit j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma levelSign_flipBit (i : Fin 2) : levelSign (flipBit i) = -levelSign i := by
  fin_cases i <;> simp [flipBit]

private def flipPath (ω : CyclePath) : CyclePath :=
  (flipBit ω.1, flipBit ω.2.1, flipBit ω.2.2.1, flipBit ω.2.2.2)

private lemma flipPath_flipPath (ω : CyclePath) : flipPath (flipPath ω) = ω := by
  rcases ω with ⟨n, m, k, l⟩
  simp [flipPath, flipBit_flipBit]

private lemma pathWork_flipPath (ν₁ ν₂ : ℝ) (ω : CyclePath) :
    pathWork ν₁ ν₂ (flipPath ω) = -pathWork ν₁ ν₂ ω := by
  simp only [pathWork_def, flipPath, levelSign_flipBit]
  ring

private lemma pathHeatM_flipPath (ν₂ : ℝ) (ω : CyclePath) :
    pathHeatM ν₂ (flipPath ω) = -pathHeatM ν₂ ω := by
  simp only [pathHeatM_def, flipPath, levelSign_flipBit]
  ring

private lemma pathProb_zero_beta_flipPath (ν₁ δ ζ θ : ℝ) (ω : CyclePath) :
    pathProb 0 ν₁ δ ζ θ 1 (flipPath ω) = pathProb 0 ν₁ δ ζ θ 1 ω := by
  rcases ω with ⟨n, m, k, l⟩
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;>
    simp [flipPath, flipBit, pathProb_def, gibbsPop_zero, gibbsPop_one]

private lemma map_flipPath_pathMeasure_zero_beta (ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    Measure.map flipPath (pathMeasure 0 ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      pathMeasure 0 ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1 := by
  set μ := pathMeasure 0 ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [Measure.map_apply (measurable_of_finite flipPath) (MeasurableSet.singleton ω)]
  have hpre : flipPath ⁻¹' {ω} = {flipPath ω} := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h, flipPath_flipPath]
    · intro h; rw [h, flipPath_flipPath]
  rw [hpre, pathMeasure_singleton, pathMeasure_singleton, pathProb_zero_beta_flipPath]

private lemma cumulant_odd_zero_of_flip {μ : Measure CyclePath} [IsProbabilityMeasure μ]
    (hmap : Measure.map flipPath μ = μ) {X : CyclePath → ℝ}
    (hflip : ∀ ω, X (flipPath ω) = -X ω) (m : ℕ) :
    cumulant X (2 * m + 1) μ = 0 := by
  have hint : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    have : integrableExpSet X μ = Set.univ := by
      ext t; simp [integrableExpSet, Integrable.of_finite]
    rw [this, interior_univ]; trivial
  have hcomp : cumulant (fun ω ↦ X (flipPath ω)) (2 * m + 1) μ = cumulant X (2 * m + 1) μ := by
    have heq : (fun ω ↦ X (flipPath ω)) = X ∘ flipPath := rfl
    rw [heq, ← cumulant_id_map (Measurable.aemeasurable (measurable_of_finite _)),
      ← Measure.map_map (measurable_of_finite X) (measurable_of_finite flipPath), hmap,
      cumulant_id_map (Measurable.aemeasurable (measurable_of_finite X))]
  have hneg : (fun ω ↦ X (flipPath ω)) = -X := by
    ext ω; exact hflip ω
  rw [hneg, cumulant_neg hint] at hcomp
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hpow] at hcomp
  linarith

/-- At infinite temperature (`β = 0`), every odd cumulant of extracted work `W` vanishes
(Sec. II.D line 239). -/
theorem cumulant_pathWork_odd_zero_beta (ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) (m : ℕ) :
    cumulant (pathWork ν₁ ν₂) (2 * m + 1)
      (pathMeasure 0 ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) = 0 :=
  cumulant_odd_zero_of_flip
    (map_flipPath_pathMeasure_zero_beta ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1)
    (pathWork_flipPath ν₁ ν₂) m

/-- At infinite temperature (`β = 0`), every odd cumulant of channel heat `Q_M` vanishes
(Sec. II.D line 239). -/
theorem cumulant_pathHeatM_odd_zero_beta (ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) (m : ℕ) :
    cumulant (pathHeatM ν₂) (2 * m + 1)
      (pathMeasure 0 ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) = 0 :=
  cumulant_odd_zero_of_flip
    (map_flipPath_pathMeasure_zero_beta ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1)
    (pathHeatM_flipPath ν₂) m

/-- Quasistatic (`δ = ζ = 0`) variance of work `varW` (Eq. 247). -/
theorem varW_zero_zero (β ν₁ ν₂ θ : ℝ) :
    varW β ν₁ ν₂ 0 0 θ = 4 * θ * (ν₂ - ν₁) ^ 2 * (1 - θ * Real.tanh (β * ν₁) ^ 2) := by
  rw [varW_def]
  ring

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hch : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
  rw [div_lt_one hch]
  linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Exact vanishing characterization of quasistatic work variance `varW β ν₁ ν₂ 0 0 θ`:
for finite `β, ν₁` and `0 ≤ θ ≤ 1`, `varW = 0` iff `θ = 0` or `ν₁ = ν₂` (since
`tanh(β ν₁)^2 < 1` strictly for finite arguments). -/
theorem varW_zero_zero_eq_zero_iff {β ν₁ ν₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    varW β ν₁ ν₂ 0 0 θ = 0 ↔ θ = 0 ∨ ν₁ = ν₂ := by
  rw [varW_zero_zero]
  have ht2 : 0 ≤ Real.tanh (β * ν₁) ^ 2 := sq_nonneg _
  have hlt : Real.tanh (β * ν₁) ^ 2 < 1 := tanh_sq_lt_one (β * ν₁)
  have hpos : 0 < 1 - θ * Real.tanh (β * ν₁) ^ 2 := by
    have hle : θ * Real.tanh (β * ν₁) ^ 2 ≤ 1 * Real.tanh (β * ν₁) ^ 2 :=
      mul_le_mul_of_nonneg_right hθ1 ht2
    linarith
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · left; linarith
      · right; linarith [sq_eq_zero_iff.mp h2]
    · exact (hpos.ne' h1).elim
  · rintro (rfl | rfl) <;> simp

private lemma pauliMat_conj_diagonal (x y : ℂ) (i : Fin 4) :
    pauliMat i * Matrix.diagonal ![x, y] * (pauliMat i)ᴴ =
      match i with
      | 0 => Matrix.diagonal ![x, y]
      | 1 => Matrix.diagonal ![y, x]
      | 2 => Matrix.diagonal ![y, x]
      | 3 => Matrix.diagonal ![x, y] := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_two]
  · linear_combination -y * Complex.I_mul_I
  · linear_combination -x * Complex.I_mul_I

/-- Action of a Pauli channel `pauliChannel 1 p` on a diagonal state `diag(1 - a, a)`
(Eqs. 256–264). -/
theorem pauliChannel_diagonal_eq {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin 4, p i = 1) (a : ℝ) :
    pauliChannel 1 p (Matrix.diagonal ![(1 - a : ℂ), a]) =
      Matrix.diagonal ![(1 - (a + (1 - 2 * a) * (p 1 + p 2)) : ℂ),
        a + (1 - 2 * a) * (p 1 + p 2)] := by
  rw [pauliChannel_apply 1 hp]
  have hp0 : (p 0 : ℂ) = 1 - (p 1 + p 2 + p 3) := by
    rw [Fin.sum_univ_four] at hsum
    exact_mod_cast (by linarith : p 0 = 1 - (p 1 + p 2 + p 3))
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  simp only [rotatedPauli_def, h1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    Fin.sum_univ_four, pauliMat_conj_diagonal]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [hp0]; ring
  · simp
  · simp
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hp0]; ring

/-- Population-inversion bounds for the excited-level population under a Pauli channel (Eq. 265):
when `0 ≤ 1 - a ≤ 1 / 2`, the post-channel excited population lies in `[1 - a, a] ⊆ [0, 1]`. -/
theorem pauliChannel_excited_pop_mem_Icc {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin 4, p i = 1) {a : ℝ} (ha0 : 0 ≤ 1 - a) (ha1 : 1 - a ≤ 1 / 2) :
    (1 - a ≤ 1 - (a + (1 - 2 * a) * (p 1 + p 2)) ∧
      1 - (a + (1 - 2 * a) * (p 1 + p 2)) ≤ a) ∧
    (0 ≤ 1 - (a + (1 - 2 * a) * (p 1 + p 2)) ∧
      1 - (a + (1 - 2 * a) * (p 1 + p 2)) ≤ 1) := by
  have hp12_nonneg : 0 ≤ p 1 + p 2 := add_nonneg (hp 1) (hp 2)
  have hp12_le_one : p 1 + p 2 ≤ 1 := by
    rw [Fin.sum_univ_four] at hsum
    linarith [hp 0, hp 3]
  have h12a : 1 - 2 * a ≤ 0 := by linarith
  have hmul_le : (1 - 2 * a) * (p 1 + p 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h12a hp12_nonneg
  have hle_mul : 1 - 2 * a ≤ (1 - 2 * a) * (p 1 + p 2) := by
    calc 1 - 2 * a = (1 - 2 * a) * 1 := (mul_one _).symm
      _ ≤ (1 - 2 * a) * (p 1 + p 2) := mul_le_mul_of_nonpos_left hp12_le_one h12a
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Complex-argument CF, `ottoMgf`, Eq. (161) `WQNM`, and central moments vs. cumulants -/

/-- Complex-argument continuation of `ottoCharFun` to `(γW, γM) ∈ ℂ × ℂ`. -/
def ottoCharFunC (β ν₁ ν₂ δ ζ θ h : ℝ) (γW γM : ℂ) : ℂ :=
  ∑ ω : CyclePath, (pathProb β ν₁ δ ζ θ h ω : ℂ) *
    Complex.exp (Complex.I * (γW * (pathWork ν₁ ν₂ ω : ℂ) + γM * (pathHeatM ν₂ ω : ℂ)))

/-- Definitional expansion of `ottoCharFunC`. -/
lemma ottoCharFunC_def (β ν₁ ν₂ δ ζ θ h : ℝ) (γW γM : ℂ) :
    ottoCharFunC β ν₁ ν₂ δ ζ θ h γW γM =
      ∑ ω : CyclePath, (pathProb β ν₁ δ ζ θ h ω : ℂ) * Complex.exp
        (Complex.I * (γW * (pathWork ν₁ ν₂ ω : ℂ) + γM * (pathHeatM ν₂ ω : ℂ))) := by rfl

/-- Restricting `ottoCharFunC` to real `(γW, γM)` recovers `ottoCharFun`. -/
theorem ottoCharFunC_ofReal (β ν₁ ν₂ δ ζ θ h γW γM : ℝ) :
    ottoCharFunC β ν₁ ν₂ δ ζ θ h (γW : ℂ) (γM : ℂ) = ottoCharFun β ν₁ ν₂ δ ζ θ h γW γM := by
  rw [ottoCharFunC_def, ottoCharFun_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  push_cast; rfl

/-- Complex-argument continuation of `chiUnital` to `(γW, γM) ∈ ℂ × ℂ`. -/
def chiUnitalC (β ν₁ ν₂ δ ζ θ : ℝ) (γW γM : ℂ) : ℂ :=
  let Z : ℂ := (partitionFn β ν₁ : ℂ)
  (1 - θ : ℂ) * (1 + (2 * Complex.cos ((2 * γW + Complex.I * β) * ν₁) / Z - 1) *
    (δ + ζ - 2 * δ * ζ)) +
  (θ : ℂ) * ((1 - δ : ℂ) *
      ((ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ - Complex.I * β * ν₁) / Z) +
      (1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW * (ν₂ - ν₁) + γM * ν₂) -
        Complex.I * β * ν₁) / Z)) +
    (δ : ℂ) * ((1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ + Complex.I * β * ν₁) / Z) +
      (ζ : ℂ) * (2 * Complex.cos (2 * ((ν₁ + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁) / Z)))

/-- Definitional expansion of `chiUnitalC`. -/
lemma chiUnitalC_def (β ν₁ ν₂ δ ζ θ : ℝ) (γW γM : ℂ) :
    chiUnitalC β ν₁ ν₂ δ ζ θ γW γM = let Z : ℂ := (partitionFn β ν₁ : ℂ)
      (1 - θ : ℂ) * (1 + (2 * Complex.cos ((2 * γW + Complex.I * β) * ν₁) / Z - 1) *
        (δ + ζ - 2 * δ * ζ)) +
      (θ : ℂ) * ((1 - δ : ℂ) * ((ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ -
            Complex.I * β * ν₁) / Z) + (1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW * (ν₂ - ν₁) +
            γM * ν₂) - Complex.I * β * ν₁) / Z)) +
        (δ : ℂ) * ((1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ +
            Complex.I * β * ν₁) / Z) + (ζ : ℂ) * (2 * Complex.cos (2 * ((ν₁ + ν₂) * γW +
            γM * ν₂) + Complex.I * β * ν₁) / Z))) := by rfl

/-- Restricting `chiUnitalC` to real `(γW, γM)` recovers `chiUnital`. -/
theorem chiUnitalC_ofReal (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    chiUnitalC β ν₁ ν₂ δ ζ θ (γW : ℂ) (γM : ℂ) = chiUnital β ν₁ ν₂ δ ζ θ γW γM := by
  rw [chiUnitalC_def, chiUnital_def]

private lemma exp_I_work_heatC (γW γM : ℂ) (ν₁ ν₂ : ℝ) (n m k l : Fin 2) :
    Complex.exp (Complex.I * (γW * (pathWork ν₁ ν₂ (n, m, k, l) : ℂ) +
      γM * (pathHeatM ν₂ (n, m, k, l) : ℂ))) =
      Complex.exp (((levelSign n - levelSign l : ℝ) : ℂ) * (Complex.I * γW * ν₁)) *
        Complex.exp (((levelSign k - levelSign m : ℝ) : ℂ) *
          (Complex.I * γW * ν₂ + Complex.I * γM * ν₂)) := by
  rw [pathWork_def, pathHeatM_def, ← Complex.exp_add]; congr 1; push_cast; ring

/-- For any complex arguments `(γW, γM)`, `ottoCharFunC` at `h = 1` agrees with `chiUnitalC`. -/
theorem ottoCharFunC_unital_eq_chiUnitalC (β ν₁ ν₂ δ ζ θ : ℝ) (γW γM : ℂ) :
    ottoCharFunC β ν₁ ν₂ δ ζ θ 1 γW γM = chiUnitalC β ν₁ ν₂ δ ζ θ γW γM := by
  rw [ottoCharFunC_def, chiUnitalC_def]; dsimp only
  simp_rw [Fintype.sum_prod_type, exp_I_work_heatC]
  simp only [Fin.sum_univ_two, pathProb_def, levelSign_zero, levelSign_one, gibbsPop_zero,
    gibbsPop_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, partitionFn_def, sub_self,
    sub_neg_eq_add, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  rw [show (2 * γW + Complex.I * β) * ν₁ = (2 * γW * ν₁) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul,
    show 2 * (γW + γM) * ν₂ - Complex.I * β * ν₁ =
      (2 * γW * ν₂ + 2 * γM * ν₂) - Complex.I * (β * ν₁) by ring, two_mul_cos_sub_I_mul,
    show 2 * (γW * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁ =
      (2 * γW * (ν₂ - ν₁) + 2 * γM * ν₂) - Complex.I * (β * ν₁) by ring,
    two_mul_cos_sub_I_mul,
    show 2 * (γW + γM) * ν₂ + Complex.I * β * ν₁ =
      (2 * γW * ν₂ + 2 * γM * ν₂) + Complex.I * (β * ν₁) by ring, two_mul_cos_add_I_mul,
    show 2 * ((ν₁ + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁ =
      (2 * γW * (ν₁ + ν₂) + 2 * γM * ν₂) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul]
  rw [show (1 + (1 : ℂ)) * (Complex.I * γW * ν₁) = 2 * Complex.I * γW * ν₁ by ring,
    show (-1 - (1 : ℂ)) * (Complex.I * γW * ν₁) = -(2 * Complex.I * γW * ν₁) by ring,
    show (1 + (1 : ℂ)) * (Complex.I * γW * ν₂ + Complex.I * γM * ν₂) =
      2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂ by ring,
    show (-1 - (1 : ℂ)) * (Complex.I * γW * ν₂ + Complex.I * γM * ν₂) =
      -(2 * Complex.I * γW * ν₂) + -(2 * Complex.I * γM * ν₂) by ring,
    show (2 * γW * ν₁) * Complex.I = 2 * Complex.I * γW * ν₁ by ring,
    show (2 * γW * ν₂ + 2 * γM * ν₂) * Complex.I =
      2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂ by ring,
    show (2 * γW * (ν₂ - ν₁) + 2 * γM * ν₂) * Complex.I =
      -(2 * Complex.I * γW * ν₁) + (2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂) by ring,
    show (2 * γW * (ν₁ + ν₂) + 2 * γM * ν₂) * Complex.I =
      2 * Complex.I * γW * ν₁ + (2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂) by ring]
  simp only [neg_add, neg_neg, Complex.exp_add]
  have hZ : (2 : ℂ) * Complex.cosh ((β : ℂ) * ν₁) = (partitionFn β ν₁ : ℂ) := by
    rw [partitionFn_def]; push_cast; rfl
  have hZ_ne : (2 : ℂ) * Complex.cosh ((β : ℂ) * ν₁) ≠ 0 := by
    rw [hZ]; exact_mod_cast (partitionFn_pos β ν₁).ne'
  have hcosh_ne : Complex.cosh ((β : ℂ) * ν₁) ≠ 0 := right_ne_zero_of_mul hZ_ne
  field_simp [hcosh_ne]
  rw [show Complex.cosh ((β : ℂ) * ν₁) =
    (Complex.exp ((β : ℂ) * ν₁) + Complex.exp (-((β : ℂ) * ν₁))) / 2 from rfl]
  ring

/-- Joint real moment-generating function `M(γW, γM) = Re(chiUnitalC(-i γW, -i γM))` for
unital Otto cycles (Eq. 161 `WQNM`). -/
def ottoMgf (β ν₁ ν₂ δ ζ θ γW γM : ℝ) : ℝ :=
  Complex.re (chiUnitalC β ν₁ ν₂ δ ζ θ (-(Complex.I * γW)) (-(Complex.I * γM)))

/-- Definitional expansion of `ottoMgf`. -/
lemma ottoMgf_def (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    ottoMgf β ν₁ ν₂ δ ζ θ γW γM =
      Complex.re (chiUnitalC β ν₁ ν₂ δ ζ θ (-(Complex.I * γW)) (-(Complex.I * γM))) := by rfl

private lemma complex_exp_wick (t s a b : ℝ) :
    Complex.exp (Complex.I * (-(Complex.I * (t : ℂ)) * (a : ℂ) +
      -(Complex.I * (s : ℂ)) * (b : ℂ))) = (Real.exp (t * a + s * b) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1
  calc Complex.I * (-(Complex.I * (t : ℂ)) * (a : ℂ) + -(Complex.I * (s : ℂ)) * (b : ℂ))
      = -(Complex.I * Complex.I) * ((t : ℂ) * a + s * b) := by ring
    _ = ((t * a + s * b : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring

private lemma ottoCharFunC_wick (β ν₁ ν₂ δ ζ θ h t s : ℝ) :
    Complex.re (ottoCharFunC β ν₁ ν₂ δ ζ θ h (-(Complex.I * t)) (-(Complex.I * s))) =
      ∑ ω : CyclePath, pathProb β ν₁ δ ζ θ h ω *
        Real.exp (t * pathWork ν₁ ν₂ ω + s * pathHeatM ν₂ ω) := by
  rw [ottoCharFunC_def]
  simp_rw [complex_exp_wick, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Path-sum representation of `ottoMgf`. -/
theorem ottoMgf_eq_sum (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    ottoMgf β ν₁ ν₂ δ ζ θ γW γM = ∑ ω : CyclePath, pathProb β ν₁ δ ζ θ 1 ω *
      Real.exp (γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω) := by
  rw [ottoMgf_def, ← ottoCharFunC_unital_eq_chiUnitalC, ottoCharFunC_wick]

/-- Under valid transition probabilities `δ, ζ, θ ∈ [0, 1]`, `ottoMgf` is strictly positive
everywhere on `ℝ × ℝ`. -/
theorem ottoMgf_pos {β ν₁ ν₂ δ ζ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (γW γM : ℝ) : 0 < ottoMgf β ν₁ ν₂ δ ζ θ γW γM := by
  rw [ottoMgf_eq_sum]
  have hnn : ∀ ω ∈ (Finset.univ : Finset CyclePath), 0 ≤ pathProb β ν₁ δ ζ θ 1 ω *
      Real.exp (γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω) := fun ω _ ↦ mul_nonneg
    (pathProb_nonneg β ν₁ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith) ω) (Real.exp_pos _).le
  by_contra hle
  have hzero := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hnn)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero
  have hp0 : ∀ ω : CyclePath, pathProb β ν₁ δ ζ θ 1 ω = 0 := fun ω ↦
    (mul_eq_zero.mp (hzero ω (Finset.mem_univ ω))).resolve_right (Real.exp_pos _).ne'
  have hsum : ∑ ω : CyclePath, pathProb β ν₁ δ ζ θ 1 ω = 1 := sum_pathProb_eq_one β ν₁ δ ζ θ 1
  simp [hp0] at hsum

/-- Moment-generating function of `pathWork` as the real part of `ottoCharFunC (-i t, 0)` for an
arbitrary qubit channel parameter `h`. -/
theorem mgf_pathWork_eq_ottoCharFun_re (β ν₁ ν₂ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ) (t : ℝ) :
    mgf (pathWork ν₁ ν₂) (pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) t =
      Complex.re (ottoCharFunC β ν₁ ν₂ δ ζ θ h (-(Complex.I * t)) 0) := by
  rw [mgf, integral_pathMeasure]; simpa using (ottoCharFunC_wick β ν₁ ν₂ δ ζ θ h t 0).symm

/-- Moment-generating function of `pathHeatM` as the real part of `ottoCharFunC (0, -i s)` for an
arbitrary qubit channel parameter `h`. -/
theorem mgf_pathHeatM_eq_ottoCharFun_re (β ν₁ ν₂ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ) (s : ℝ) :
    mgf (pathHeatM ν₂) (pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) s =
      Complex.re (ottoCharFunC β ν₁ ν₂ δ ζ θ h 0 (-(Complex.I * s))) := by
  rw [mgf, integral_pathMeasure]; simpa using (ottoCharFunC_wick β ν₁ ν₂ δ ζ θ h 0 s).symm

/-- For a unital channel (`h = 1`), `mgf (pathWork ν₁ ν₂)` equals `Re(chiUnitalC (-i t, 0))`. -/
theorem mgf_pathWork_eq_chiUnital_re (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) (t : ℝ) :
    mgf (pathWork ν₁ ν₂) (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) t =
      Complex.re (chiUnitalC β ν₁ ν₂ δ ζ θ (-(Complex.I * t)) 0) := by
  rw [mgf_pathWork_eq_ottoCharFun_re, ottoCharFunC_unital_eq_chiUnitalC]

/-- For a unital channel (`h = 1`), `mgf (pathHeatM ν₂)` equals `Re(chiUnitalC (0, -i s))`. -/
theorem mgf_pathHeatM_eq_chiUnital_re (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) (s : ℝ) :
    mgf (pathHeatM ν₂) (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) s =
      Complex.re (chiUnitalC β ν₁ ν₂ δ ζ θ 0 (-(Complex.I * s))) := by
  rw [mgf_pathHeatM_eq_ottoCharFun_re, ottoCharFunC_unital_eq_chiUnitalC]

/-- Every cumulant of `pathWork` equals the `n`-th derivative at `0` of
`Real.log (Re(chiUnitalC (-i t, 0)))` (Eq. 161 `WQNM`). -/
theorem cumulant_pathWork_eq_iteratedDeriv_log_chiUnital (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) (n : ℕ) :
    cumulant (pathWork ν₁ ν₂) n (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      iteratedDeriv n (fun t : ℝ ↦ Real.log (Complex.re
        (chiUnitalC β ν₁ ν₂ δ ζ θ (-(Complex.I * t)) 0))) 0 := by
  rw [cumulant_def, show cgf (pathWork ν₁ ν₂) _ = fun t : ℝ ↦ Real.log (Complex.re
    (chiUnitalC β ν₁ ν₂ δ ζ θ (-(Complex.I * t)) 0)) from funext fun t ↦ by
      rw [cgf, mgf_pathWork_eq_chiUnital_re]]

/-- Every cumulant of `pathHeatM` equals the `n`-th derivative at `0` of
`Real.log (Re(chiUnitalC (0, -i s)))` (Eq. 161 `WQNM`). -/
theorem cumulant_pathHeatM_eq_iteratedDeriv_log_chiUnital (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) (n : ℕ) :
    cumulant (pathHeatM ν₂) n (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) =
      iteratedDeriv n (fun s : ℝ ↦ Real.log (Complex.re
        (chiUnitalC β ν₁ ν₂ δ ζ θ 0 (-(Complex.I * s))))) 0 := by
  rw [cumulant_def, show cgf (pathHeatM ν₂) _ = fun s : ℝ ↦ Real.log (Complex.re
    (chiUnitalC β ν₁ ν₂ δ ζ θ 0 (-(Complex.I * s)))) from funext fun s ↦ by
      rw [cgf, mgf_pathHeatM_eq_chiUnital_re]]

private lemma iteratedDeriv_const_mul_cexp_I_mul (c : ℂ) (r : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun γ : ℝ ↦ c * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ))) ∧
    ∀ x : ℝ, iteratedDeriv n (fun γ : ℝ ↦ c * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ))) x =
      c * ((Complex.I * (r : ℂ)) ^ n * Complex.exp (Complex.I * ((x * r : ℝ) : ℂ))) := by
  have hc : ∀ m : ℕ, ContDiff ℝ m
      (fun γ : ℝ ↦ c * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ))) := fun m ↦ by
    rw [show (fun γ : ℝ ↦ c * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ))) =
        fun γ : ℝ ↦ c * Complex.exp (Complex.I * ((r : ℂ) * Complex.ofRealCLM γ)) by
      ext γ; simp [Complex.ofRealCLM_apply, mul_comm]]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)))
  refine ⟨hc n, fun x ↦ ?_⟩
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun γ : ℝ ↦ c * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ))) =
        fun γ : ℝ ↦ (Complex.I * (r : ℂ)) *
          (c * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ))) := by
      ext γ
      have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * ((y * r : ℝ) : ℂ))
          (Complex.I * (r : ℂ)) γ := by
        simpa [mul_one, Complex.ofReal_mul] using
          (((hasDerivAt_id γ).mul_const r).ofReal_comp).const_mul Complex.I
      have hcomp := (((Complex.hasDerivAt_exp _).comp γ harg).const_mul c).deriv
      change deriv (fun y ↦ c * Complex.exp (Complex.I * ((y * r : ℝ) : ℂ))) γ = _ at hcomp
      rw [hcomp]; ring
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul _ (hc n).contDiffAt, ih]; ring

/-- Real-argument characteristic function differentiation for `W`:
`(-i)^n d^n/dγ_W^n ottoCharFun(γ_W, 0)|_{γ_W = 0}` equals the `n`-th raw moment of `pathWork`
(Eqs. 161–163). -/
theorem iteratedDeriv_ottoCharFun_work_zero (β ν₁ ν₂ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ) (n : ℕ) :
    (-Complex.I) ^ n * iteratedDeriv n (fun γW : ℝ ↦ ottoCharFun β ν₁ ν₂ δ ζ θ h γW 0) 0 =
      (moment (pathWork ν₁ ν₂) n
        (pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) : ℂ) := by
  have hfn : (fun γW : ℝ ↦ ottoCharFun β ν₁ ν₂ δ ζ θ h γW 0) =
      ∑ ω : CyclePath, fun γW : ℝ ↦ (pathProb β ν₁ δ ζ θ h ω : ℂ) *
        Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω : ℝ) : ℂ)) := by
    ext γW; simp [ottoCharFun_def]
  rw [hfn, iteratedDeriv_sum fun ω _ ↦ (iteratedDeriv_const_mul_cexp_I_mul _ _ n).1.contDiffAt]
  simp_rw [fun ω ↦ (iteratedDeriv_const_mul_cexp_I_mul (pathProb β ν₁ δ ζ θ h ω : ℂ)
    (pathWork ν₁ ν₂ ω) n).2 0, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, mul_pow, Finset.mul_sum]
  rw [moment_def, integral_pathMeasure, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc (-Complex.I) ^ n * ((pathProb β ν₁ δ ζ θ h ω : ℂ) *
        (Complex.I ^ n * (pathWork ν₁ ν₂ ω : ℂ) ^ n))
      = (-Complex.I * Complex.I) ^ n *
          ((pathProb β ν₁ δ ζ θ h ω : ℂ) * (pathWork ν₁ ν₂ ω : ℂ) ^ n) := by rw [mul_pow]; ring
    _ = ((pathProb β ν₁ δ ζ θ h ω * pathWork ν₁ ν₂ ω ^ n : ℝ) : ℂ) := by
        rw [neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul]; push_cast; rfl

/-- Bivariate mixed derivative `n = 1, m = 1` of `log ∘ ottoMgf` at `(0, 0)` equals the
work–heat covariance `⟨⟨W Q_M⟩⟩_F = ∫ W Q_M dμ - ⟨⟨W⟩⟩_F ⟨⟨Q_M⟩⟩_F` (Eq. 161 `WQNM`). -/
theorem deriv_deriv_log_ottoMgf_eq_covariance (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ 1 - θ) (hh1 : 0 ≤ 1 - 1 + θ) :
    let μ := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1
    deriv (fun γW ↦ deriv (fun γM ↦ Real.log (ottoMgf β ν₁ ν₂ δ ζ θ γW γM)) 0) 0 =
      (∫ ω, pathWork ν₁ ν₂ ω * pathHeatM ν₂ ω ∂μ) -
        avgW β ν₁ ν₂ δ ζ θ * avgQM β ν₁ ν₂ δ θ ∧
    deriv (fun γW ↦ deriv (fun γM ↦ Real.log (ottoMgf β ν₁ ν₂ δ ζ θ γW γM)) 0) 0 =
      ∫ ω, (pathWork ν₁ ν₂ ω - avgW β ν₁ ν₂ δ ζ θ) *
        (pathHeatM ν₂ ω - avgQM β ν₁ ν₂ δ θ) ∂μ := by
  intro μ
  let P := pathProb β ν₁ δ ζ θ 1; let W := pathWork ν₁ ν₂; let Q := pathHeatM ν₂
  let N (γW : ℝ) : ℝ := ∑ ω : CyclePath, P ω * Q ω * Real.exp (γW * W ω)
  let D (γW : ℝ) : ℝ := ∑ ω : CyclePath, P ω * Real.exp (γW * W ω)
  have hinner (γW : ℝ) :
      deriv (fun γM ↦ Real.log (ottoMgf β ν₁ ν₂ δ ζ θ γW γM)) 0 = N γW / D γW := by
    have hZ : HasDerivAt (fun γM ↦ ∑ ω : CyclePath, P ω * Real.exp (γW * W ω + γM * Q ω))
        (N γW) 0 := by
      refine HasDerivAt.fun_sum fun ω _ ↦ ?_
      have harg : HasDerivAt (fun γM : ℝ ↦ γW * W ω + γM * Q ω) (Q ω) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Q ω)).const_add (γW * W ω)
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((Real.hasDerivAt_exp _).comp 0 harg).const_mul (P ω)
    have hD_pos : 0 < D γW := by
      simpa [ottoMgf_eq_sum, D, P, W] using ottoMgf_pos hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 γW 0
    have hZ0 : (∑ ω : CyclePath, P ω * Real.exp (γW * W ω + 0 * Q ω)) = D γW := by simp [D]
    rw [show (fun γM ↦ Real.log (ottoMgf β ν₁ ν₂ δ ζ θ γW γM)) = Real.log ∘
      fun γM ↦ ∑ ω : CyclePath, P ω * Real.exp (γW * W ω + γM * Q ω) by
        ext γM; simp [ottoMgf_eq_sum, P, W, Q]]
    simpa [hZ0, inv_mul_eq_div] using ((Real.hasDerivAt_log (hZ0 ▸ hD_pos.ne')).comp 0 hZ).deriv
  have hexpD (c : CyclePath → ℝ) :
      HasDerivAt (fun γW : ℝ ↦ ∑ ω : CyclePath, c ω * Real.exp (γW * W ω))
        (∑ ω : CyclePath, c ω * W ω) 0 := by
    refine HasDerivAt.fun_sum fun ω _ ↦ ?_
    have h0 : HasDerivAt (fun γW : ℝ ↦ γW * W ω) (W ω) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (W ω)
    simpa [mul_assoc] using ((Real.hasDerivAt_exp _).comp 0 h0).const_mul (c ω)
  have hN : HasDerivAt N (∑ ω : CyclePath, P ω * Q ω * W ω) 0 := hexpD fun ω ↦ P ω * Q ω
  have hD : HasDerivAt D (∑ ω : CyclePath, P ω * W ω) 0 := hexpD P
  have hD0 : D 0 = 1 := by simpa [D, P] using sum_pathProb_eq_one β ν₁ δ ζ θ 1
  have hmix : deriv (fun γW ↦ deriv (fun γM ↦ Real.log (ottoMgf β ν₁ ν₂ δ ζ θ γW γM)) 0) 0 =
      (∑ ω : CyclePath, P ω * (W ω * Q ω)) -
        (∑ ω : CyclePath, P ω * W ω) * (∑ ω : CyclePath, P ω * Q ω) := by
    have hdiv := (hN.div hD (hD0 ▸ one_ne_zero)).deriv
    rw [hD0, show N 0 = ∑ ω : CyclePath, P ω * Q ω by simp [N], one_pow, div_one, mul_one] at hdiv
    simp_rw [hinner]; change deriv (N / D) 0 = _
    rw [hdiv]; simp_rw [mul_assoc, mul_comm (Q _) (W _)]; ring
  have hW_int : ∫ ω, W ω ∂μ = avgW β ν₁ ν₂ δ ζ θ := by
    rw [← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_pathMeasure ..),
      cumulant_pathWork_one]
  have hQ_int : ∫ ω, Q ω ∂μ = avgQM β ν₁ ν₂ δ θ := by
    rw [← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_pathMeasure ..),
      cumulant_pathHeatM_one]
  have hcov1 : deriv (fun γW ↦ deriv (fun γM ↦ Real.log (ottoMgf β ν₁ ν₂ δ ζ θ γW γM)) 0) 0 =
      (∫ ω, W ω * Q ω ∂μ) - avgW β ν₁ ν₂ δ ζ θ * avgQM β ν₁ ν₂ δ θ := by
    rw [hmix]; dsimp only [P]
    simp_rw [← integral_pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1]
    rw [hW_int, hQ_int]
  refine ⟨hcov1, ?_⟩
  rw [hcov1, show (fun ω ↦ (W ω - avgW β ν₁ ν₂ δ ζ θ) * (Q ω - avgQM β ν₁ ν₂ δ θ)) = fun ω ↦
    W ω * Q ω - avgQM β ν₁ ν₂ δ θ * W ω - avgW β ν₁ ν₂ δ ζ θ * Q ω +
      avgW β ν₁ ν₂ δ ζ θ * avgQM β ν₁ ν₂ δ θ by ext ω; ring,
    integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hW_int, hQ_int]; ring

/-- Central moments vs. cumulants on `pathMeasure` (`.tex:162-163`): `κ₁ = m₁`, `μ₁ = 0`,
`κ₂ = μ₂`, `κ₃ = μ₃`, `κ₄ = μ₄ - 3 μ₂²`, and `d^n/dt^n mgf(X - μ[X])|_{0} = μ_n`. -/
theorem centralMoment_eq_cumulant_two_three (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ) (X : CyclePath → ℝ) :
    let μ := pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1
    cumulant X 1 μ = moment X 1 μ ∧ centralMoment X 1 μ = 0 ∧
    cumulant X 2 μ = centralMoment X 2 μ ∧ cumulant X 3 μ = centralMoment X 3 μ ∧
    cumulant X 4 μ = centralMoment X 4 μ - 3 * centralMoment X 2 μ ^ 2 ∧
    (∀ n : ℕ, iteratedDeriv n (fun t ↦ mgf (fun ω ↦ X ω - μ[X]) μ t) 0 =
      centralMoment X n μ) := by
  intro μ
  have hX := zero_mem_interior_integrableExpSet_pathMeasure β ν₁ δ ζ θ h
    hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1 X
  refine ⟨cumulant_one_eq_moment hX, centralMoment_one, cumulant_two_eq_centralMoment hX,
    cumulant_three_eq_centralMoment hX, cumulant_four_eq_centralMoment hX, fun n ↦ ?_⟩
  have hXc := zero_mem_interior_integrableExpSet_pathMeasure β ν₁ δ ζ θ h
    hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1 (fun ω ↦ X ω - μ[X])
  rw [iteratedDeriv_mgf_zero_eq_moment hXc n, moment_def]
  simp [centralMoment, Pi.sub_apply, Pi.pow_apply, μ]

private lemma tanh_half_log_three : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he_sq : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have he_pos : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  generalize Real.exp (Real.log 3 / 2) = e at he_sq he_pos ⊢; field_simp; linarith

/-- Concrete separation witness (`.tex:163`): at `δ = 0, ζ = 0, θ = 1/2, ν₁ = 1, ν₂ = 2`,
`β = log 3 / 2`, the fourth cumulants of both `Q_M` and `W` differ strictly from their fourth
central moments. -/
theorem exists_cumulant_four_ne_centralMoment :
    ∃ β ν₁ ν₂ δ ζ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1,
      ∃ hζ0 : 0 ≤ ζ, ∃ hζ1 : ζ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ centralMoment (pathHeatM ν₂) 4 μ ∧
      cumulant (pathWork ν₁ ν₂) 4 μ ≠ centralMoment (pathWork ν₁ ν₂) 4 μ := by
  let μ := pathMeasure (Real.log 3 / 2) 1 0 0 (1 / 2) 1 le_rfl zero_le_one le_rfl zero_le_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : ∀ {X : CyclePath → ℝ}, cumulant X 2 μ ≠ 0 →
      cumulant X 4 μ ≠ centralMoment X 4 μ := fun {X} hc2 heq ↦ by
    have hX := zero_mem_interior_integrableExpSet_pathMeasure (Real.log 3 / 2) 1 0 0 (1 / 2) 1
      le_rfl zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) X
    have h4 := cumulant_four_eq_centralMoment hX
    rw [← cumulant_two_eq_centralMoment hX, heq] at h4
    exact hc2 (sq_eq_zero_iff.mp (by linarith))
  refine ⟨Real.log 3 / 2, 1, 2, 0, 0, 1 / 2, le_rfl, zero_le_one, le_rfl, zero_le_one,
    by norm_num, by norm_num, div_pos (Real.log_pos (by norm_num)) (by norm_num), by norm_num,
    by norm_num,
    hne (by rw [cumulant_pathHeatM_two, varQM_def, mul_one, tanh_half_log_three]; norm_num),
    hne (by rw [cumulant_pathWork_two, varW_zero_zero, mul_one, tanh_half_log_three]; norm_num)⟩

/-! ### Zero-variance characterization of `varQM` (Sec. II.D line 249) -/

/-- Quasistatic (`δ = 0`) variance of channel heat `varQM` (Sec. II.D line 249). -/
theorem varQM_zero (β ν₁ ν₂ θ : ℝ) :
    varQM β ν₁ ν₂ 0 θ = 4 * θ * ν₂ ^ 2 * (1 - θ * Real.tanh (β * ν₁) ^ 2) := by
  rw [varQM_def]; ring

/-- Exact vanishing characterization of `varQM β ν₁ ν₂ 0 θ` (Sec. II.D line 249):
for finite `β, ν₁` and `0 ≤ θ ≤ 1`, `varQM β ν₁ ν₂ 0 θ = 0` iff `θ = 0` or `ν₂ = 0`. -/
theorem varQM_zero_eq_zero_iff {β ν₁ ν₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    varQM β ν₁ ν₂ 0 θ = 0 ↔ θ = 0 ∨ ν₂ = 0 := by
  rw [varQM_zero]
  have hlt : Real.tanh (β * ν₁) ^ 2 < 1 := tanh_sq_lt_one (β * ν₁)
  have hpos : 0 < 1 - θ * Real.tanh (β * ν₁) ^ 2 := by
    nlinarith [sq_nonneg (Real.tanh (β * ν₁))]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · left; linarith
      · right; exact sq_eq_zero_iff.mp h2
    · exact (hpos.ne' h1).elim
  · rintro (rfl | rfl) <;> simp

/-- When `ν₂ ≠ 0` and `0 ≤ θ ≤ 1`, `varQM β ν₁ ν₂ 0 θ = 0` iff `θ = 0` (Sec. II.D line 249). -/
theorem varQM_zero_eq_zero_iff_of_ne {β ν₁ ν₂ θ : ℝ} (hν₂ : ν₂ ≠ 0)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : varQM β ν₁ ν₂ 0 θ = 0 ↔ θ = 0 := by
  rw [varQM_zero_eq_zero_iff hθ0 hθ1, or_iff_left hν₂]

end Papers.arxiv_2305_10285

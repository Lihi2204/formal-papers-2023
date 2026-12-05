module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2305_18634.AlphaStarProperties
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.ShotNoise
public import Papers.arxiv_2305_18634.SpectralDiscretization
public import Papers.arxiv_2305_18634.TriangularArray
public import Papers.arxiv_2305_18634.VervaatAndDickman

import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples and Non-Vacuity Witnesses

Standard-Lean-axioms disproofs and non-vacuity witnesses for the four verified formalization notes
in Grabchak and Zhang (`arXiv:2305.18634`, `GrabchakZhangArXiv.tex`), proved using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Erratum 1** (`GrabchakZhangArXiv.tex` line 77, `eq: char func inf div`):
   the Lévy–Khintchine truncation term is printed without the imaginary unit $i$, i.e.
   $-\langle z, x \rangle \mathbf{1}_{[\|x\| \le 1]}$. For $d = 1$, $A = 0$, $b = 0$,
   $M = \delta_{e_0}$, and $z = -e_0$, the resulting exponential has norm $\exp(\cos 1) > 1$ and
   cannot be the characteristic function of any probability measure.
2. **Erratum 2** (`GrabchakZhangArXiv.tex` lines 175–177 and 427–440,
   `thrm: series rep gen Vervaat`): the literal shot noise series omits the scaling factor $\alpha$
   inside $\exp(-(\Gamma_i / (T\theta))^{1/\alpha})$, yielding $L^*_\alpha(\alpha t \nu, t\gamma)$
   rather than $L^*_\alpha(t \nu, t\gamma)$ when $\alpha \neq 1$.
3. **Erratum 3** (`GrabchakZhangArXiv.tex` lines 208 and 487–488, `thrm: conv of powers`):
   the printed limiting BDLM omits the factor $\alpha$, claiming $c \mathbf{1}_{[\|x\| > 0]} \nu_0$
   rather than $\alpha c \mathbf{1}_{[\|x\| > 0]} \nu_0$. An explicit triangular array with
   $X_i \sim \mathrm{Beta}(1, 2)$, $\alpha = 2$, $N_n = n^2$, and $T_i = e_0$ disproves the
   literal limit.
4. **Erratum 4** (`GrabchakZhangArXiv.tex` line 290, Section 4 bivariate polar moment):
   the second displayed mean identity duplicates $\mathbb{E}[X_1]$ on the sine integral
   $\int_{[0, 2\pi)} \sin\phi\,\sigma'(\mathrm{d}\phi)$ in place of $\mathbb{E}[X_2]$. With
   $\sigma' = \delta_0$, $\mathbb{E}[X_1] = 1 \neq 0 = \int_{[0, 2\pi)} \sin\phi\,\sigma'$.

## Main declarations

- `Papers.«arxiv-2305.18634».printedInfDivCgf`,
  `Papers.«arxiv-2305.18634».printedInfDivCgf_def`,
  `Papers.«arxiv-2305.18634».nonvacuity_infDivDist_dirac`,
  `Papers.«arxiv-2305.18634».disproof_printedInfDivCgf_charFun`: Erratum 1.
- `Papers.«arxiv-2305.18634».nonvacuity_literal_thrm_series_rep_gen_vervaat`,
  `Papers.«arxiv-2305.18634».disproof_literal_thrm_series_rep_gen_vervaat`,
  `Papers.«arxiv-2305.18634».not_literal_thrm_series_rep_gen_vervaat`: Erratum 2.
- `Papers.«arxiv-2305.18634».nonvacuity_literal_thrm_conv_of_powers`,
  `Papers.«arxiv-2305.18634».forall_not_tendstoInDistribution_literal_thrm_conv_of_powers`,
  `Papers.«arxiv-2305.18634».disproof_literal_thrm_conv_of_powers`: Erratum 3.
- `Papers.«arxiv-2305.18634».nonvacuity_bivariate_polar_mean_typo`,
  `Papers.«arxiv-2305.18634».disproof_bivariate_polar_mean_typo`: Erratum 4.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 74–96 (`eq: char func inf div`, line 77).
- `GrabchakZhangArXiv.tex` lines 172–182 and 424–453 (`thrm: series rep gen Vervaat`,
  `eq: shot noise for Levy meas`).
- `GrabchakZhangArXiv.tex` lines 203–210 and 455–490 (`thrm: conv of powers`).
- `GrabchakZhangArXiv.tex` lines 284–299 (Section 4 bivariate polar moments, line 290).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 0. Shared unit-mass Dirac helpers -/

private lemma norm_realEquivEuc1_one : ‖realEquivEuc1 1‖ = 1 := by
  rw [realEquivEuc1.norm_map, Real.norm_eq_abs, abs_one]

private lemma dirac_realEquivEuc1_one_unitSphere :
    (Measure.dirac (realEquivEuc1 1)) (unitSphere 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_unitSphere 1).compl]
  have hmem : realEquivEuc1 1 ∈ unitSphere 1 := by
    rw [mem_unitSphere_iff, norm_realEquivEuc1_one]
  simp [hmem]

private lemma isFiniteBDLM_dirac_realEquivEuc1_one (α : ℝ) :
    IsFiniteBDLM α (Measure.dirac (realEquivEuc1 1)) :=
  isFiniteBDLM_of_unitSphere α dirac_realEquivEuc1_one_unitSphere

private lemma hasFiniteVarLevyMeasure_dirac_realEquivEuc1_one :
    HasFiniteVarLevyMeasure (Measure.dirac (realEquivEuc1 1)) := by
  refine hasFiniteVarLevyMeasure_of_isFiniteMeasure ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
  simp

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P P') {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  have _ : IsProbabilityMeasure P' := hind.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro S
  have hm : ∀ i : S, AEMeasurable (fun ω ↦ f i.1 (π ω)) P := fun i ↦
    ((hf i.1).comp hπ.measurable).aemeasurable
  change iIndepFun (fun (i : S) ω ↦ f i.1 (π ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hmap1 : P.map (fun ω (i : S) ↦ f i.1 (π ω)) = P'.map (fun ω' (i : S) ↦ f i.1 ω') := by
    rw [← hπ.map_eq, Measure.map_map (measurable_pi_iff.mpr fun i ↦ hf i.1) hπ.measurable]
    rfl
  have hmap2 : ∀ i : S, P.map (fun ω ↦ f i.1 (π ω)) = P'.map (f i.1) := fun i ↦ by
    rw [← hπ.map_eq, Measure.map_map (hf i.1) hπ.measurable]; rfl
  simp_rw [hmap1, hmap2]
  exact ((iIndepFun_iff_finset.mp hind) S).map_fun_eq_pi_map fun i ↦ (hf i.1).aemeasurable

/-! ### 1. Erratum 1: Missing `i` in `eq: char func inf div` (`GrabchakZhangArXiv.tex` line 77) -/

/-- Literal printed cumulant generating function in `GrabchakZhangArXiv.tex` line 77
(`eq: char func inf div`), where the truncation term `-\langle z, x \rangle 1_{[|x|\le 1]}`
is printed without the imaginary unit $i$. -/
noncomputable def printedInfDivCgf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (M : Measure (Vec d)) (b z : Vec d) : ℂ :=
  -((z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ) + (⟪b, z⟫ : ℂ) * Complex.I +
    ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1 -
      ((({x : Vec d | ‖x‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ))) ∂M

/-- Definitional unfolding of `printedInfDivCgf`. -/
theorem printedInfDivCgf_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (M : Measure (Vec d)) (b z : Vec d) :
    printedInfDivCgf A M b z =
      -((z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ) + (⟪b, z⟫ : ℂ) * Complex.I +
        ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1 -
          ((({x : Vec d | ‖x‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ))) ∂M := (rfl)

/-- **Non-vacuity for Erratum 1**: the parameters $d = 1$, $A = 0$, $b = 0$, and
$M = \delta_{e_0}$ satisfy all Lévy-triplet admissibility conditions. -/
theorem nonvacuity_infDivDist_dirac :
    Matrix.PosSemidef (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ProbabilityTheory.IsLevyMeasure (Measure.dirac (realEquivEuc1 1)) ∧
      HasFiniteVarLevyMeasure (Measure.dirac (realEquivEuc1 1)) :=
  ⟨Matrix.PosSemidef.zero,
    (hasFiniteVarLevyMeasure_iff.mp hasFiniteVarLevyMeasure_dirac_realEquivEuc1_one).1,
    hasFiniteVarLevyMeasure_dirac_realEquivEuc1_one⟩

/-- **Disproof of Erratum 1** (`GrabchakZhangArXiv.tex` line 77, `eq: char func inf div`):
for $d = 1$, $A = 0$, $b = 0$, $M = \delta_{e_0}$ ($e_0 = \mathrm{realEquivEuc1}\,1$), and
$z = -e_0$:
1. $\lVert \exp(C_{\mathrm{printed}}(z)) \rVert = \exp(\cos 1) > 1$;
2. no probability measure $\mu$ on $\mathbb{R}^1$ can have characteristic function
   $\exp(C_{\mathrm{printed}}(\cdot))$;
3. $\exp(C_{\mathrm{printed}}(z))$ differs from both $\widehat{\mathrm{ID}_0(M, -e_0)}(z)$ and
   $\widehat{\mathrm{ID}(0, M, 0)}(z)$. -/
theorem disproof_printedInfDivCgf_charFun :
    1 < ‖Complex.exp (printedInfDivCgf 0 (Measure.dirac (realEquivEuc1 1)) 0
      (-realEquivEuc1 1))‖ ∧
    (¬ ∃ μ : Measure (Vec 1), IsProbabilityMeasure μ ∧
      ∀ z, charFun μ z =
        Complex.exp (printedInfDivCgf 0 (Measure.dirac (realEquivEuc1 1)) 0 z)) ∧
    (∀ (hM : HasFiniteVarLevyMeasure (Measure.dirac (realEquivEuc1 1))),
      Complex.exp (printedInfDivCgf 0 (Measure.dirac (realEquivEuc1 1)) 0 (-realEquivEuc1 1)) ≠
        charFun (finVarInfDivDist (Measure.dirac (realEquivEuc1 1)) hM (-realEquivEuc1 1))
          (-realEquivEuc1 1) ∧
      Complex.exp (printedInfDivCgf 0 (Measure.dirac (realEquivEuc1 1)) 0 (-realEquivEuc1 1)) ≠
        charFun (infDivDist 0 Matrix.PosSemidef.zero (Measure.dirac (realEquivEuc1 1))
          (hasFiniteVarLevyMeasure_iff.mp hM).1 0) (-realEquivEuc1 1)) := by
  have hval :
      printedInfDivCgf 0 (Measure.dirac (realEquivEuc1 1)) 0 (-realEquivEuc1 1) =
        Complex.exp (-Complex.I) := by
    rw [printedInfDivCgf_def]
    simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.ofReal_zero, neg_zero, inner_zero_left,
      zero_mul, zero_add]
    rw [integral_dirac _ (realEquivEuc1 1)]
    have hmem : realEquivEuc1 1 ∈ {x : Vec 1 | ‖x‖ ≤ 1} := by simp
    rw [Set.indicator_of_mem hmem]
    have hinner : ⟪-realEquivEuc1 1, realEquivEuc1 1⟫ = -1 := by
      rw [inner_neg_left, realEquivEuc1_inner, mul_one]
    rw [hinner, Complex.ofReal_neg, Complex.ofReal_one]
    ring_nf
  have hnorm :
      1 < ‖Complex.exp (printedInfDivCgf 0 (Measure.dirac (realEquivEuc1 1)) 0
        (-realEquivEuc1 1))‖ := by
    rw [hval, Complex.norm_exp, Real.one_lt_exp_iff]
    have hre : (Complex.exp (-Complex.I)).re = Real.cos 1 := by
      rw [Complex.exp_re]
      simp [Real.cos_neg]
    rw [hre]
    linarith [Real.one_sub_sq_div_two_lt_cos (by norm_num : (1 : ℝ) ≠ 0)]
  refine ⟨hnorm, ?_, fun hM ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ, hchar⟩
    have hle := norm_charFun_le_one (μ := μ) (-realEquivEuc1 1)
    rw [hchar (-realEquivEuc1 1)] at hle
    exact not_lt_of_ge hle hnorm
  · intro heq
    have hle := norm_charFun_le_one
      (μ := finVarInfDivDist (Measure.dirac (realEquivEuc1 1)) hM (-realEquivEuc1 1))
      (-realEquivEuc1 1)
    rw [← heq] at hle
    exact not_lt_of_ge hle hnorm
  · intro heq
    have hle := norm_charFun_le_one
      (μ := infDivDist 0 Matrix.PosSemidef.zero (Measure.dirac (realEquivEuc1 1))
        (hasFiniteVarLevyMeasure_iff.mp hM).1 0)
      (-realEquivEuc1 1)
    rw [← heq] at hle
    exact not_lt_of_ge hle hnorm

/-! ### 2. Erratum 2: Missing factor $\alpha$ in literal Theorem 2
(`thrm: series rep gen Vervaat`) -/

/-- **Non-vacuity witness for Erratum 2**: there exist a probability space and independent
sequences `(E, V, Y)` satisfying all hypotheses of Theorem 2 (`thrm_series_rep_gen_vervaat_literal`)
with $\alpha = 2$, $d = 1$, $T = 1$, $\gamma = 0$, and $\nu = \delta_{e_0}$. -/
theorem nonvacuity_literal_thrm_series_rep_gen_vervaat :
    let ν : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E V : ℕ → Ω → ℝ)
      (Y : ℕ → Ω → Vec 1),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (E k)) ∧ iIndepFun E P ∧ (∀ k, HasLaw (E k) (expMeasure 1) P) ∧
      (∀ i, Measurable (V i)) ∧ iIndepFun V P ∧
        (∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      (∀ i, Measurable (Y i)) ∧ iIndepFun Y P ∧
        (∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P) ∧
      IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P ∧
      IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P := by
  let ν : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have hν : IsFiniteBDLM 2 ν := isFiniteBDLM_dirac_realEquivEuc1_one 2
  have hν_ne : ν ≠ 0 := by simp [ν]
  obtain ⟨Ω, mΩ, P, E, V, Y, hP, hEm, hEi, hEl, hVm, hVi, hVl, hYm, hYi, hYl, hVY, hEVY, _, _⟩ :=
    exists_shotNoise_series_rep_of_bdlm (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one hν
      hν_ne 0
  exact ⟨Ω, mΩ, P, E, V, Y, hP, hEm, hEi, hEl, hVm, hVi, hVl, hYm, hYi, hYl, hVY, hEVY⟩

/-- **Disproof of Erratum 2** (`GrabchakZhangArXiv.tex` lines 175–177 and 427–440,
`thrm: series rep gen Vervaat`):
1. The hypotheses of Theorem 2 at $\alpha = 2$, $d = 1$, $T = 1$, $\gamma = 0$,
   $\nu = \delta_{e_0}$ ($\theta = 1$, $\nu_1 = \nu$) are non-vacuous.
2. For *any* `(Ω, P, E, V, Y)` satisfying those hypotheses, the literal shot noise series at
   $t = 1$ has law $L^*_2(2\nu, 0)$ (expectation $2 e_0$) and does *not* have the printed law
   $L^*_2(\nu, 0)$ (expectation $e_0$). -/
theorem disproof_literal_thrm_series_rep_gen_vervaat :
    let ν : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E V : ℕ → Ω → ℝ)
      (Y : ℕ → Ω → Vec 1),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (E k)) ∧ iIndepFun E P ∧ (∀ k, HasLaw (E k) (expMeasure 1) P) ∧
      (∀ i, Measurable (V i)) ∧ iIndepFun V P ∧
        (∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      (∀ i, Measurable (Y i)) ∧ iIndepFun Y P ∧
        (∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P) ∧
      IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P ∧
      IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E V : ℕ → Ω → ℝ}
      {Y : ℕ → Ω → Vec 1},
      (∀ k, Measurable (E k)) → iIndepFun E P → (∀ k, HasLaw (E k) (expMeasure 1) P) →
      (∀ i, Measurable (V i)) → iIndepFun V P →
        (∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P) →
      (∀ i, Measurable (Y i)) → iIndepFun Y P →
        (∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P) →
      IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P →
      IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P →
      ∀ hM : HasFiniteVarLevyMeasure (bdlmMeasure 2 ν),
        ¬ HasLaw (shotNoiseSeries 2 1 1 1 0 (partialSumSeq E) V Y 1)
          (alphaStarLaw 2 ν hM 0) P) := by
  refine ⟨nonvacuity_literal_thrm_series_rep_gen_vervaat, ?_⟩
  intro Ω _ P E V Y hEm hEi hEl hVm hVi hVl hYm hYi hYl hVY hEVY hM hlaw_lit
  let ν : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have hν : IsFiniteBDLM 2 ν := isFiniteBDLM_dirac_realEquivEuc1_one 2
  have hν_ne : ν ≠ 0 := by simp [ν]
  have huniv : ν.real Set.univ = 1 := by simp [ν]
  have htrue := (thrm_series_rep_gen_vervaat_literal (by norm_num : (0 : ℝ) < 2) zero_lt_one hν
    hν_ne 0 hEm hEi hEl hVm hVi hVl hYm hYi hYl hVY hEVY).2.2 1 ⟨zero_le_one, le_rfl⟩
  rw [huniv] at htrue
  simp only [mul_one, smul_zero] at htrue
  have heq_law :
      alphaStarLaw 2 (ENNReal.ofReal 2 • ν)
          (hasFiniteVarLevyMeasure_bdlmMeasure (by norm_num : (0 : ℝ) < 2)
            (isFiniteBDLM_smul hν)) 0 =
        alphaStarLaw 2 ν hM 0 :=
    htrue.map_eq.symm.trans hlaw_lit.map_eq
  have hmean_eq := congrArg (fun μ : Measure (Vec 1) ↦ ∫ x, x ∂μ) heq_law
  have hν1 : Integrable id ν := integrable_dirac (by simp)
  have hν2_1 : Integrable id (ENNReal.ofReal 2 • ν) := hν1.smul_measure ENNReal.ofReal_ne_top
  rw [integral_id_alphaStarLaw (by norm_num : (0 : ℝ) < 2) (isFiniteBDLM_smul hν) _ 0 hν2_1,
    integral_id_alphaStarLaw (by norm_num : (0 : ℝ) < 2) hν hM 0 hν1] at hmean_eq
  have h0 := congrArg (fun v : Vec 1 ↦ v 0) hmean_eq
  simp only [zero_add, Real.Gamma_two, one_smul, PiLp.smul_apply, smul_eq_mul,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ν, integral_dirac, realEquivEuc1_apply] at h0
  norm_num at h0

/-- Refutation of the universally quantified literal Theorem 2 (`thrm: series rep gen Vervaat`). -/
theorem not_literal_thrm_series_rep_gen_vervaat :
    ¬ ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (α T : ℝ)
      (_ : 0 < α) (_ : 0 < T) (ν : Measure (Vec d)) (_ : IsFiniteBDLM α ν) (_ : ν ≠ 0)
      (γ : Vec d) (E V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d),
      (∀ k, Measurable (E k)) → iIndepFun E P → (∀ k, HasLaw (E k) (expMeasure 1) P) →
      (∀ i, Measurable (V i)) → iIndepFun V P →
        (∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P) →
      (∀ i, Measurable (Y i)) → iIndepFun Y P →
        (∀ i, HasLaw (Y i) ((ENNReal.ofReal (ν.real Set.univ))⁻¹ • ν) P) →
      IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P →
      IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P →
      ∀ t : ℝ, t ∈ Icc 0 T →
        HasLaw (shotNoiseSeries α 1 T (ν.real Set.univ) γ (partialSumSeq E) V Y t)
          (alphaStarLaw α (ENNReal.ofReal t • ν)
            (hasFiniteVarLevyMeasure_bdlmMeasure ‹0 < α› (isFiniteBDLM_smul ‹IsFiniteBDLM α ν›))
            (t • γ)) P := by
  intro hfor
  obtain ⟨Ω, _, P, E, V, Y, _, hEm, hEi, hEl, hVm, hVi, hVl, hYm, hYi, hYl, hVY, hEVY⟩ :=
    nonvacuity_literal_thrm_series_rep_gen_vervaat
  let ν : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have hν : IsFiniteBDLM 2 ν := isFiniteBDLM_dirac_realEquivEuc1_one 2
  have hν_ne : ν ≠ 0 := by simp [ν]
  have hM : HasFiniteVarLevyMeasure (bdlmMeasure 2 ν) :=
    hasFiniteVarLevyMeasure_bdlmMeasure (by norm_num : (0 : ℝ) < 2) hν
  have hclaim := hfor 1 Ω P 2 1 (by norm_num) zero_lt_one ν hν hν_ne 0 E V Y
    hEm hEi hEl hVm hVi hVl hYm hYi hYl hVY hEVY 1 ⟨zero_le_one, le_rfl⟩
  have huniv : ν.real Set.univ = 1 := by simp [ν]
  rw [huniv] at hclaim
  simp only [ENNReal.ofReal_one, one_smul, smul_zero] at hclaim
  exact disproof_literal_thrm_series_rep_gen_vervaat.{0}.2
    hEm hEi hEl hVm hVi hVl hYm hYi hYl hVY hEVY hM hclaim

/-! ### 3. Erratum 3: Missing factor $\alpha$ in literal Theorem 3 (`thrm: conv of powers`) -/

private lemma betaMeasure_one_two_real_Ioi {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (ProbabilityTheory.betaMeasure 1 2).real (Ioi x) = (1 - x) ^ (2 : ℝ) * 1 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 2) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one zero_lt_two
  rw [← integral_indicator_one measurableSet_Ioi,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one zero_lt_two]
  have hbeta : ProbabilityTheory.beta 1 2 = 1 / 2 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, Real.Gamma_two, one_mul,
      show (1 : ℝ) + 2 = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  have hset : Ioo (0 : ℝ) 1 ∩ Ioi x = Ioo x 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨⟨_, ht1⟩, hxt⟩ ↦ ⟨hxt, ht1⟩, fun ⟨hxt, ht1⟩ ↦ ⟨⟨hx.1.trans_lt hxt, ht1⟩, hxt⟩⟩
  have hint_eq :
      (∫ t in Ioo (0 : ℝ) 1,
          (t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1)) • (Ioi x).indicator 1 t) =
        ∫ t in Ioo x 1, (1 - t) := by
    have h1 :
        (∫ t in Ioo (0 : ℝ) 1,
            (t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1)) • (Ioi x).indicator 1 t) =
          ∫ t in Ioo (0 : ℝ) 1, (Ioi x).indicator (fun t ↦ 1 - t) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp only [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one, smul_eq_mul]
      by_cases ht : t ∈ Ioi x <;> simp [ht]
    rw [h1, setIntegral_indicator measurableSet_Ioi, hset]
  have hint_val : (∫ t in Ioo x 1, (1 - t)) = (1 - x) ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2]
    have hderiv : ∀ t ∈ uIcc x 1, HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2 / 2) (1 - t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := ((h1.pow 2).neg).div_const 2
      convert h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable x 1)]
    ring
  rw [hint_eq, hint_val, hbeta, smul_eq_mul]
  norm_num [Real.rpow_two]
  ring

private lemma tendsto_nat_sq_mul_rpow_neg_two :
    Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) * 1) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
  norm_num

/-- **Non-vacuity witness for Erratum 3**: on the canonical product space for
$X_i \stackrel{\mathrm{iid}}{\sim} \mathrm{Beta}(1, 2)$ and
$T_i \stackrel{\mathrm{iid}}{\sim} \delta_{e_0}$, every hypothesis of Theorem 3
(`thrm_conv_of_powers`) holds with $\alpha = 2$, $c = 1$, $\gamma = 1 / 2$, $\ell \equiv 1$,
and $N_n = n^2$. -/
theorem nonvacuity_literal_thrm_conv_of_powers :
    let μ_X : Measure ℝ := ProbabilityTheory.betaMeasure 1 2
    let ν₀ : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
    let ℓ : ℝ → ℝ := fun _ ↦ 1
    let N : ℕ → ℕ := fun n ↦ n ^ 2
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (T : ℕ → Ω → Vec 1),
      IsProbabilityMeasure μ_X ∧
      IsProbabilityMeasure ν₀ ∧
      Asymptotics.IsSlowlyVaryingAtZero ℓ ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
        (∃ m > 0, ∀ u ∈ K, m ≤ ℓ u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ u ≤ M)) ∧
      μ_X (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ (2 : ℝ) * ℓ (1 - x)) ∧
      Integrable (fun x : Vec 1 ↦ ‖x‖ ^ (1 / 2 : ℝ)) ν₀ ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) μ_X P) ∧
      iIndepFun T P ∧ (∀ i, HasLaw (T i) ν₀ P) ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P ∧
      Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  let μ_X : Measure ℝ := ProbabilityTheory.betaMeasure 1 2
  let ν₀ : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have _ : IsProbabilityMeasure μ_X :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one zero_lt_two
  let Ω := (ℕ → ℝ) × (ℕ → Vec 1)
  let P_X : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ_X
  let P_T : Measure (ℕ → Vec 1) := Measure.infinitePi fun _ : ℕ ↦ ν₀
  let P : Measure Ω := P_X.prod P_T
  have _ : IsProbabilityMeasure P := inferInstance
  let X : ℕ → Ω → ℝ := fun i ω ↦ ω.1 i
  let T : ℕ → Ω → Vec 1 := fun i ω ↦ ω.2 i
  have hX_indep : iIndepFun X P := iIndepFun_comp_measurePreserving measurePreserving_fst
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hX_law : ∀ i, HasLaw (X i) μ_X P := fun i ↦ by
    simpa only [X, Function.eval] using
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ_X) i).hasLaw.fun_comp
        measurePreserving_fst.hasLaw)
  have hT_indep : iIndepFun T P := iIndepFun_comp_measurePreserving measurePreserving_snd
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hT_law : ∀ i, HasLaw (T i) ν₀ P := fun i ↦ by
    simpa only [T, Function.eval] using
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₀) i).hasLaw.fun_comp
        measurePreserving_snd.hasLaw)
  have hXT_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P :=
    indepFun_prod (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i)
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i)
  refine ⟨Ω, inferInstance, P, inferInstance, X, T, inferInstance, inferInstance,
    Asymptotics.isSlowlyVaryingAtZero_const zero_lt_one,
    fun _ _ _ ↦ ⟨⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩, ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩⟩,
    ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 2),
    fun x hx ↦ betaMeasure_one_two_real_Ioi hx,
    integrable_dirac (by simp),
    hX_indep, hX_law, hT_indep, hT_law, hXT_indep, tendsto_nat_sq_mul_rpow_neg_two⟩

/-- **Universal disproof for Erratum 3**: for *any* probability space `(Ω, P)` and sequences
`X, T` satisfying the Theorem 3 hypotheses with $\alpha = 2$, $c = 1$, $\ell \equiv 1$,
$\mu_X = \mathrm{Beta}(1, 2)$, $\nu_0 = \delta_{e_0}$, and $N_n = n^2$, the triangular array
sum $A_n = \sum_{i=1}^{n^2} X_i^n T_i$ converges in distribution to $L^*_2(2\nu_0, 0)$ and does
*not* converge in distribution to the literal printed limit $L^*_2(\nu_0, 0)$. -/
theorem forall_not_tendstoInDistribution_literal_thrm_conv_of_powers
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {T : ℕ → Ω → Vec 1}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (ProbabilityTheory.betaMeasure 1 2) P)
    (hT_indep : iIndepFun T P) (hT_law : ∀ i, HasLaw (T i) (Measure.dirac (realEquivEuc1 1)) P)
    (hXT_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P)
    (hM_true : HasFiniteVarLevyMeasure (bdlmMeasure 2
      (ENNReal.ofReal 2 • Measure.dirac (realEquivEuc1 1))))
    (hM_lit : HasFiniteVarLevyMeasure (bdlmMeasure 2 (Measure.dirac (realEquivEuc1 1)))) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (n ^ 2), (X i ω ^ n) • T i ω)
      atTop (id : Vec 1 → Vec 1) (fun _ ↦ P)
      (alphaStarLaw 2 (ENNReal.ofReal 2 • Measure.dirac (realEquivEuc1 1)) hM_true 0) ∧
    ¬ TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (n ^ 2), (X i ω ^ n) • T i ω)
      atTop (id : Vec 1 → Vec 1) (fun _ ↦ P)
      (alphaStarLaw 2 (Measure.dirac (realEquivEuc1 1)) hM_lit 0) := by
  let μ_X : Measure ℝ := ProbabilityTheory.betaMeasure 1 2
  let ν₀ : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have _ : IsProbabilityMeasure μ_X :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one zero_lt_two
  have hrest : (Measure.dirac (realEquivEuc1 1)).restrict {x : Vec 1 | 0 < ‖x‖} =
      Measure.dirac (realEquivEuc1 1) := by
    rw [restrict_dirac' (measurableSet_lt measurable_const measurable_norm)]
    simp
  have hconv := thrm_conv_of_powers (d := 1) (α := 2) (c := 1) (γ := 1 / 2)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    (Asymptotics.isSlowlyVaryingAtZero_const zero_lt_one)
    (fun _ _ _ ↦ ⟨⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩, ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩⟩)
    (ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 2))
    (fun x hx ↦ betaMeasure_one_two_real_Ioi hx)
    (integrable_dirac (by simp))
    hX_indep hX_law hT_indep hT_law hXT_indep tendsto_nat_sq_mul_rpow_neg_two
  have hconv' :
      TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (n ^ 2), (X i ω ^ n) • T i ω)
        atTop (id : Vec 1 → Vec 1) (fun _ ↦ P)
        (alphaStarLaw 2 (ENNReal.ofReal 2 • Measure.dirac (realEquivEuc1 1)) hM_true 0) := by
    simpa only [mul_one, hrest, alphaStarLaw_def] using hconv
  refine ⟨hconv', fun hbad ↦ ?_⟩
  have hchar_eq :
      charFun (alphaStarLaw 2 (ENNReal.ofReal 2 • ν₀) hM_true 0) =
        charFun (alphaStarLaw 2 ν₀ hM_lit 0) := by
    ext z
    have h1 := hconv'.tendsto_charFun z
    have h2 := hbad.tendsto_charFun z
    rw [Measure.map_id] at h1 h2
    exact tendsto_nhds_unique h1 h2
  have heq_law :
      alphaStarLaw 2 (ENNReal.ofReal 2 • ν₀) hM_true 0 = alphaStarLaw 2 ν₀ hM_lit 0 :=
    Measure.ext_of_charFun hchar_eq
  have hmean_eq := congrArg (fun μ : Measure (Vec 1) ↦ ∫ x, x ∂μ) heq_law
  have hν₀ : IsFiniteBDLM 2 ν₀ := isFiniteBDLM_dirac_realEquivEuc1_one 2
  have hν1 : Integrable id ν₀ := integrable_dirac (by simp)
  have hν2_1 : Integrable id (ENNReal.ofReal 2 • ν₀) := hν1.smul_measure ENNReal.ofReal_ne_top
  rw [integral_id_alphaStarLaw (by norm_num : (0 : ℝ) < 2) (isFiniteBDLM_smul hν₀) _ 0 hν2_1,
    integral_id_alphaStarLaw (by norm_num : (0 : ℝ) < 2) hν₀ hM_lit 0 hν1] at hmean_eq
  have h0 := congrArg (fun v : Vec 1 ↦ v 0) hmean_eq
  simp only [zero_add, Real.Gamma_two, one_smul, PiLp.smul_apply, smul_eq_mul,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ν₀, integral_dirac, realEquivEuc1_apply] at h0
  norm_num at h0

/-- **Disproof of Erratum 3** (`GrabchakZhangArXiv.tex` lines 208 and 487–488,
`thrm: conv of powers`):
1. All hypotheses of Theorem 3 hold on the product-space witness `(Ω, P, X, T)` with
   $\alpha = 2$, $d = 1$, $c = 1$, $\ell \equiv 1$, $\mu_X = \mathrm{Beta}(1, 2)$,
   $\nu_0 = \delta_{e_0}$, and $N_n = n^2$ (with $N_n n^{-2} \cdot 1 \to 1$).
2. By `thrm_conv_of_powers`, $A_n = \sum_{i=1}^{n^2} X_i^n T_i$ converges in distribution to
   $L^*_2(2\nu_0, 0)$.
3. $A_n$ does *not* converge in distribution to $L^*_2(\nu_0, 0)$ (nor to the literal printed limit
   with BDLM $c \mathbf{1}_{[\|x\| > 0]} \nu_0$). -/
theorem disproof_literal_thrm_conv_of_powers :
    let μ_X : Measure ℝ := ProbabilityTheory.betaMeasure 1 2
    let ν₀ : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
    let ℓ : ℝ → ℝ := fun _ ↦ 1
    let N : ℕ → ℕ := fun n ↦ n ^ 2
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (T : ℕ → Ω → Vec 1),
      μ_X (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ (2 : ℝ) * ℓ (1 - x)) ∧
      Integrable (fun x : Vec 1 ↦ ‖x‖ ^ (1 / 2 : ℝ)) ν₀ ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) μ_X P) ∧
      iIndepFun T P ∧ (∀ i, HasLaw (T i) ν₀ P) ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P ∧
      Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧
      (∀ hM_true : HasFiniteVarLevyMeasure (bdlmMeasure 2 (ENNReal.ofReal 2 • ν₀)),
        TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (N n), (X i ω ^ n) • T i ω)
          atTop (id : Vec 1 → Vec 1) (fun _ ↦ P)
          (alphaStarLaw 2 (ENNReal.ofReal 2 • ν₀) hM_true 0)) ∧
      (∀ hM_lit : HasFiniteVarLevyMeasure (bdlmMeasure 2 ν₀),
        ¬ TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (N n), (X i ω ^ n) • T i ω)
          atTop (id : Vec 1 → Vec 1) (fun _ ↦ P) (alphaStarLaw 2 ν₀ hM_lit 0)) ∧
      (∀ hM_prt : HasFiniteVarLevyMeasure (bdlmMeasure 2
          (ENNReal.ofReal 1 • ν₀.restrict {x : Vec 1 | 0 < ‖x‖})),
        ¬ TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (N n), (X i ω ^ n) • T i ω)
          atTop (id : Vec 1 → Vec 1) (fun _ ↦ P)
          (alphaStarLaw 2 (ENNReal.ofReal 1 • ν₀.restrict {x : Vec 1 | 0 < ‖x‖}) hM_prt 0)) := by
  obtain ⟨Ω, mΩ, P, hP, X, T, _, _, _, _, hsupp, htail, hint, hXi, hXl, hTi, hTl, hXT, hN⟩ :=
    nonvacuity_literal_thrm_conv_of_powers
  let ν₀ : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have hν₀ : IsFiniteBDLM 2 ν₀ := isFiniteBDLM_dirac_realEquivEuc1_one 2
  have hM_true : HasFiniteVarLevyMeasure (bdlmMeasure 2 (ENNReal.ofReal 2 • ν₀)) :=
    hasFiniteVarLevyMeasure_bdlmMeasure (by norm_num) (isFiniteBDLM_smul hν₀)
  have hrest : ENNReal.ofReal 1 • (Measure.dirac (realEquivEuc1 1)).restrict
      {x : Vec 1 | 0 < ‖x‖} = Measure.dirac (realEquivEuc1 1) := by
    rw [restrict_dirac' (measurableSet_lt measurable_const measurable_norm)]
    simp
  refine ⟨Ω, mΩ, P, hP, X, T, hsupp, htail, hint, hXi, hXl, hTi, hTl, hXT, hN,
    fun hM ↦ (forall_not_tendstoInDistribution_literal_thrm_conv_of_powers
      hXi hXl hTi hTl hXT hM (hasFiniteVarLevyMeasure_bdlmMeasure (by norm_num) hν₀)).1,
    fun hM ↦ (forall_not_tendstoInDistribution_literal_thrm_conv_of_powers
      hXi hXl hTi hTl hXT hM_true hM).2,
    fun hM ↦ ?_⟩
  have hM' : HasFiniteVarLevyMeasure (bdlmMeasure 2 (Measure.dirac (realEquivEuc1 1))) := by
    simpa only [hrest] using hM
  have hbad := (forall_not_tendstoInDistribution_literal_thrm_conv_of_powers
    hXi hXl hTi hTl hXT hM_true hM').2
  simpa only [alphaStarLaw_def, hrest] using hbad

/-! ### 4. Erratum 4: Bivariate polar mean typo (`GrabchakZhangArXiv.tex` line 290) -/

/-- **Non-vacuity for Erratum 4**: $\sigma' = \delta_0$ on $[0, 2\pi)$ induces the nonzero
sphere-supported spectral measure $\sigma = \sigma'.\mathrm{map}\,\mathrm{bivariateAngleMap} =
\delta_{(1, 0)}$ on $\mathbb{S}^1$, and $\mathrm{MD}(\sigma)$ exists. -/
theorem nonvacuity_bivariate_polar_mean_typo :
    let σ' : Measure ℝ := Measure.dirac 0
    let σ : Measure (Vec 2) := σ'.map bivariateAngleMap
    σ' (Ico 0 (2 * Real.pi))ᶜ = 0 ∧
      σ (unitSphere 2)ᶜ = 0 ∧
      σ ≠ 0 ∧
      ∃ μ : Measure (Vec 2), IsMultivariateDickman σ μ := by
  let σ' : Measure ℝ := Measure.dirac 0
  let σ : Measure (Vec 2) := σ'.map bivariateAngleMap
  have hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ico.compl)]
    have hmem : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨le_rfl, mul_pos zero_lt_two Real.pi_pos⟩
    simp [hmem]
  have hσ_sph : σ (unitSphere 2)ᶜ = 0 := map_bivariateAngleMap_unitSphere σ'
  have hσ_prob : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff measurable_bivariateAngleMap.aemeasurable).mpr
      inferInstance
  have hσ_ne : σ ≠ 0 := IsProbabilityMeasure.ne_zero σ
  exact ⟨hσ', hσ_sph, hσ_ne, (existsUnique_multivariateDickman hσ_sph hσ_ne).exists⟩

/-- **Disproof of Erratum 4** (`GrabchakZhangArXiv.tex` line 290, Section 4 bivariate polar
moment):
1. With $\sigma' = \delta_0$ on $[0, 2\pi)$ and
   $\sigma = \sigma'.\mathrm{map}\,\mathrm{bivariateAngleMap}$,
   $\mathrm{MD}(\sigma)$ is non-vacuous.
2. For *any* $\mu \sim \mathrm{MD}(\sigma)$, $\mathbb{E}[X_1] = \int x_0\,\mu(\mathrm{d}x) = 1$,
   whereas $\int_{[0, 2\pi)} \sin\phi\,\sigma'(\mathrm{d}\phi) = 0$, disproving the printed second
   identity $\mathbb{E}[X_1] = \int_{[0, 2\pi)} \sin\phi\,\sigma'(\mathrm{d}\phi)$. -/
theorem disproof_bivariate_polar_mean_typo :
    let σ' : Measure ℝ := Measure.dirac 0
    let σ : Measure (Vec 2) := σ'.map bivariateAngleMap
    (σ' (Ico 0 (2 * Real.pi))ᶜ = 0 ∧
      σ (unitSphere 2)ᶜ = 0 ∧
      σ ≠ 0 ∧
      ∃ μ : Measure (Vec 2), IsMultivariateDickman σ μ) ∧
    (∀ μ : Measure (Vec 2), IsMultivariateDickman σ μ →
      (∫ x, x 0 ∂μ = 1 ∧
        ∫ φ in Ico 0 (2 * Real.pi), Real.sin φ ∂σ' = 0 ∧
        ∫ x, x 0 ∂μ ≠ ∫ φ in Ico 0 (2 * Real.pi), Real.sin φ ∂σ')) := by
  refine ⟨nonvacuity_bivariate_polar_mean_typo, fun μ hμ ↦ ?_⟩
  let σ' : Measure ℝ := Measure.dirac 0
  let σ : Measure (Vec 2) := σ'.map bivariateAngleMap
  have hσ_sph : σ (unitSphere 2)ᶜ = 0 := map_bivariateAngleMap_unitSphere σ'
  have hσ_prob : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff measurable_bivariateAngleMap.aemeasurable).mpr
      inferInstance
  have hσ_ne : σ ≠ 0 := IsProbabilityMeasure.ne_zero σ
  have hμ_eq := (thrm_char_md_of_spectral hσ_sph hσ_ne μ).mp hμ
  have hσ_bdlm : IsFiniteBDLM 1 σ := isFiniteBDLM_one_of_unitSphere hσ_sph
  have hM := hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one hσ_bdlm
  have hσ_int : Integrable id σ := integrable_id_of_unitSphere hσ_sph
  have hμ_int : Integrable id μ := by
    rw [hμ_eq]
    exact integrable_id_alphaStarLaw zero_lt_one hσ_bdlm hM 0 hσ_int
  have hmean_vec : ∫ x, x ∂μ = bivariateAngleMap 0 := by
    rw [hμ_eq, integral_id_alphaStarLaw zero_lt_one hσ_bdlm hM 0 hσ_int,
      zero_add, Real.Gamma_one, one_smul]
    change ∫ y : Vec 2, y ∂(σ'.map bivariateAngleMap) = bivariateAngleMap 0
    rw [Measure.map_dirac' measurable_bivariateAngleMap 0,
      integral_dirac (fun y : Vec 2 ↦ y) (bivariateAngleMap 0)]
  let e0 : Vec 2 := EuclideanSpace.single 0 1
  have hL : (fun x : Vec 2 ↦ x 0) = fun x : Vec 2 ↦ innerSL ℝ (E := Vec 2) e0 x := by
    ext x
    simp [e0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hEX1 : ∫ x, x 0 ∂μ = 1 := by
    have hcomp := (innerSL ℝ (E := Vec 2) e0).integral_comp_comm hμ_int
    simp only [id_eq] at hcomp
    rw [hL, hcomp, hmean_vec]
    simp [e0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hsin : ∫ φ in Ico 0 (2 * Real.pi), Real.sin φ ∂σ' = 0 := by
    have hmem : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨le_rfl, mul_pos zero_lt_two Real.pi_pos⟩
    rw [setIntegral_dirac Real.sin 0 (Ico 0 (2 * Real.pi)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Real.sin_zero]
  exact ⟨hEX1, hsin, by rw [hEX1, hsin]; norm_num⟩

end

end Papers.arxiv_2305_18634

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Papers.arxiv_2303_04859.Defs

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MMSE Optimality, Sign-Rounding Stability, k-Juntas, and VC PAC Learning

Formalizes the MMSE and sign-rounding framework of `arXiv:2303.04859v1`:
1. **Lemma 2 (`lem:MMSE and 01`)**: Bayes-optimal 0-1 loss `optZ` via `l1Norm` of `mmseFn` and
   attainment by `fun z ↦ signPred (mmseFn D z)`.
2. **Lemma 3 (`lem:norm2 sign`)**: counterexample (`lem_norm2_sign_literal_false`) to the
   main-text statement missing the square root, and the repaired $L^2$-norm stability bound
   (`lem_norm2_sign`) from `Proofs/proof_lem_norm2sign.tex`.
3. **Corollary 1 (`cor:kjunta_nonbinary`)**: reduction of optimal $k$-junta loss `kJuntaOpt` to
   projected conditional expectations `projMMSE`, plus multivariate polynomial bridge on the
   Boolean hypercube.
4. **Theorem 3 (`thm:MMSE PAC`)**: VC-dimension transfer from `posSets` to `errSets`, sharp
   $(e n / d)^d$ uniform discrepancy bound, empirical MMSE optimality, non-asymptotic PAC bound
   (`thm_mmse_pac_sharp`), and asymptotic rate (`thm_mmse_pac`).

## Main declarations

- `Papers.arxiv_2303_04859.optZ`,
  `Papers.arxiv_2303_04859.zeroOneLoss_eq_half_sub_half_l2Inner_mmse`,
  `Papers.arxiv_2303_04859.optZ_eq_half_sub_half_l1Norm_mmse`,
  `Papers.arxiv_2303_04859.zeroOneLoss_signPred_mmseFn_eq_optZ`: Lemma 2.
- `Papers.arxiv_2303_04859.U_poly`,
  `Papers.arxiv_2303_04859.lem_norm2_sign_literal_false`,
  `Papers.arxiv_2303_04859.lem_norm2_sign`: Lemma 3 counterexample and $L^2$ repair.
- `Papers.arxiv_2303_04859.restrictJ`, `Papers.arxiv_2303_04859.projMeasure`,
  `Papers.arxiv_2303_04859.projMMSE`,
  `Papers.arxiv_2303_04859.kJuntaOpt_eq_inf_optZ_projMeasure`,
  `Papers.arxiv_2303_04859.cor_kjunta_nonbinary`,
  `Papers.arxiv_2303_04859.boolToReal`,
  `Papers.arxiv_2303_04859.dependsOnlyOn_mvPolynomial_eval_J`,
  `Papers.arxiv_2303_04859.exists_mvPolynomial_eval_eq_of_dependsOnlyOn`: Corollary 1 and
  polynomial equivalence helpers.
- `Papers.arxiv_2303_04859.posSets`, `Papers.arxiv_2303_04859.errSets`,
  `Papers.arxiv_2303_04859.hasVCDimLe_errSets_of_posSets`,
  `Papers.arxiv_2303_04859.vc_measureReal_empiricalSupDiscrepancy_exp_bound`,
  `Papers.arxiv_2303_04859.empiricalZeroOneLoss_signPred_empiricalMMSE_le`,
  `Papers.arxiv_2303_04859.thm_mmse_pac_sharp`,
  `Papers.arxiv_2303_04859.thm_mmse_pac`: Theorem 3.

## Source correspondence

- `analysis.tex:43-53`, `Proofs/proof_lemmMMSE.tex`: Lemma 2.
- `analysis.tex:58-64`, `Proofs/proof_lem_norm2sign.tex:9-103`: Lemma 3 (main-text missing square
  root repaired as in `Proofs/proof_lem_norm2sign.tex:100`).
- `analysis.tex:73-80`: Corollary 1.
- `main.tex:279-285`: Theorem 3.

## Formalization notes

See `Papers/arxiv_2303_04859/README.md` (`## Formalization Notes`) for the missing square root
in `analysis.tex:61` (`lem:norm2 sign`), proved false in `lem_norm2_sign_literal_false` and
repaired in `lem_norm2_sign`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2303_04859

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Lemma 2: MMSE Characterization of Optimal 0-1 Loss -/

section LemmaTwo
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Minimum expected 0-1 loss $\mathit{opt}_Z := \inf_{g : \mathcal{Z} \to \{-1, 1\}}
\mathbb{P}[Y \ne g(Z)]$ among all measurable binary predictors (`analysis.tex:48-50`). -/
def optZ (D : Measure (𝓧 × ℝ)) : ℝ :=
  sInf (zeroOneLoss D '' {g : 𝓧 → ℝ | IsBoolFunc g ∧ Measurable g})

/-- Definitional expansion of `optZ`. -/
lemma optZ_def (D : Measure (𝓧 × ℝ)) :
    optZ D = sInf (zeroOneLoss D '' {g : 𝓧 → ℝ | IsBoolFunc g ∧ Measurable g}) := by rfl

/-- `optZ D` is non-negative. -/
lemma optZ_nonneg (D : Measure (𝓧 × ℝ)) : 0 ≤ optZ D :=
  Real.sInf_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _

/-- `optZ D ≤ zeroOneLoss D g` for every measurable binary predictor `g`. -/
lemma optZ_le (D : Measure (𝓧 × ℝ)) {g : 𝓧 → ℝ} (hg : IsBoolFunc g) (hg_m : Measurable g) :
    optZ D ≤ zeroOneLoss D g := by
  rw [optZ_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _⟩ ⟨g, ⟨hg, hg_m⟩, rfl⟩

/-- Lemma 2, Part 1 (`analysis.tex:45-47`): for any measurable binary predictor $g$,
$\mathbb{P}[Y \ne g(Z)] = \frac{1}{2} - \frac{1}{2}\langle Y_{\mathrm{MMSE}}, g \rangle_D$. -/
theorem zeroOneLoss_eq_half_sub_half_l2Inner_mmse (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) {g : 𝓧 → ℝ} (hg_m : Measurable g) (hg : IsBoolFunc g) :
    zeroOneLoss D g = 1 / 2 - (1 / 2 : ℝ) * l2Inner D (fun p ↦ mmseFn D p.1) (g ∘ Prod.fst) := by
  rw [(eq_error_and_inner_prod D hD hg_m hg).1]
  congr 2; rw [l2Inner_def, l2Inner_def]
  exact integral_snd_mul_eq_mmseFn_mul D hD hg_m (C := 1) fun x ↦ (hg.abs_eq_one x).le

/-- Lemma 2, Part 2 (`analysis.tex:49-51`):
$\mathit{opt}_Z = \frac{1}{2} - \frac{1}{2}\mathbb{E}[|\mathbb{E}[Y \mid Z]|]$. -/
theorem optZ_eq_half_sub_half_l1Norm_mmse (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) :
    optZ D = 1 / 2 - (1 / 2 : ℝ) * l1Norm D (fun p ↦ mmseFn D p.1) := by
  let gS : 𝓧 → ℝ := fun z ↦ signPred (mmseFn D z)
  have hgS_b : IsBoolFunc gS := isBoolFunc_signPred (mmseFn D)
  have hgS_m : Measurable gS := measurable_signPred.comp (measurable_mmseFn D)
  have hloss : zeroOneLoss D gS = 1 / 2 - (1 / 2 : ℝ) * l1Norm D (fun p ↦ mmseFn D p.1) := by
    rw [zeroOneLoss_eq_half_sub_half_l2Inner_mmse D hD hgS_m hgS_b, l2Inner_def, l1Norm_def]
    congr 2; exact integral_congr_ae (ae_of_all D fun p ↦ mul_signPred (mmseFn D p.1))
  refine le_antisymm ((optZ_le D hgS_b hgS_m).trans_eq hloss) ?_
  rw [optZ_def]
  refine le_csInf (Set.Nonempty.image _
    ⟨fun _ ↦ 1, isBoolFunc_iff.mpr fun _ ↦ Or.inl rfl, measurable_const⟩) ?_
  rintro _ ⟨g, ⟨hg_b, hg_m⟩, rfl⟩
  rw [zeroOneLoss_eq_half_sub_half_l2Inner_mmse D hD hg_m hg_b, l2Inner_def, l1Norm_def]
  have hp : Integrable (fun p : 𝓧 × ℝ ↦ mmseFn D p.1 * g p.1) D := by
    refine (integrable_const (1 : ℝ)).mono' (((measurable_mmseFn D).comp measurable_fst).mul
      (hg_m.comp measurable_fst)).aestronglyMeasurable (ae_of_all D fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, hg_b.abs_eq_one p.1, mul_one]; exact abs_mmseFn_le_one D p.1
  have ha : Integrable (fun p : 𝓧 × ℝ ↦ |mmseFn D p.1|) D :=
    (integrable_const (1 : ℝ)).mono' (continuous_abs.measurable.comp
      ((measurable_mmseFn D).comp measurable_fst)).aestronglyMeasurable
      (ae_of_all D fun p ↦ by simpa [Real.norm_eq_abs] using abs_mmseFn_le_one D p.1)
  have hm : ∫ p : 𝓧 × ℝ, mmseFn D p.1 * (g ∘ Prod.fst) p ∂D ≤ ∫ p, |mmseFn D p.1| ∂D :=
    integral_mono hp ha fun p ↦ by
      dsimp only [Function.comp_apply]
      exact (le_abs_self _).trans_eq (by rw [abs_mul, hg_b.abs_eq_one p.1, mul_one])
  linarith

/-- Lemma 2, Part 3 (`analysis.tex:52`): $g^* = \mathrm{sign}(Y_{\mathrm{MMSE}})$ achieves
`optZ D`. -/
theorem zeroOneLoss_signPred_mmseFn_eq_optZ (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) : zeroOneLoss D (fun z ↦ signPred (mmseFn D z)) = optZ D := by
  have hm : Measurable (fun z ↦ signPred (mmseFn D z)) :=
    measurable_signPred.comp (measurable_mmseFn D)
  rw [zeroOneLoss_eq_half_sub_half_l2Inner_mmse D hD hm (isBoolFunc_signPred _),
    optZ_eq_half_sub_half_l1Norm_mmse D hD, l2Inner_def, l1Norm_def]
  congr 2; exact integral_congr_ae (ae_of_all D fun p ↦ mul_signPred (mmseFn D p.1))

end LemmaTwo

/-! ### 2. Lemma 3: Counterexample to Main-Text Statement and Sharp L2 Repair -/

section LemmaThree

/-- Cubic polynomial $U(x) = x^3 + \frac{3}{2} x^2 + \frac{3}{2} x$ from Lemma 3
(`analysis.tex:63`, `Proofs/proof_lem_norm2sign.tex:97`). -/
def U_poly (x : ℝ) : ℝ := x ^ 3 + (3 / 2 : ℝ) * x ^ 2 + (3 / 2 : ℝ) * x

/-- Definitional expansion of `U_poly`. -/
lemma U_poly_def :
    U_poly = fun x : ℝ ↦ x ^ 3 + (3 / 2 : ℝ) * x ^ 2 + (3 / 2 : ℝ) * x := by rfl

/-- Evaluation formula for `U_poly`. -/
@[simp] lemma U_poly_apply (x : ℝ) :
    U_poly x = x ^ 3 + (3 / 2 : ℝ) * x ^ 2 + (3 / 2 : ℝ) * x := by rfl

/-- Counterexample (`analysis.tex:61`): the literal main-text statement of Lemma 3
(passing the unsquared $L^2$ error without a square root to `U_poly`) is false. -/
theorem lem_norm2_sign_literal_false :
    ¬ (∀ (D : Measure (Unit × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      ∀ h : Unit → ℝ, (∃ C, ∀ z, |h z| ≤ C) → Measurable h →
        zeroOneLoss D (fun z ↦ signPred (h z)) ≤
          optZ D + U_poly (∫ p, (mmseFn D p.1 - h p.1) ^ 2 ∂D)) := by
  intro hfalse
  let D₀ : Measure (Unit × ℝ) := ((11 : ℝ≥0∞) / 20) • Measure.dirac ((), (1 : ℝ)) +
    ((9 : ℝ≥0∞) / 20) • Measure.dirac ((), (-1 : ℝ))
  have hprob : IsProbabilityMeasure D₀ := ⟨by
    dsimp [D₀]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.add_div]
    rw [show (11 : ℝ≥0∞) + 9 = 20 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hbool : IsBoolLabel D₀ := by
    rw [isBoolLabel_iff, ae_iff]
    have hs : MeasurableSet {p : Unit × ℝ | ¬(p.2 = 1 ∨ p.2 = -1)} :=
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    dsimp [D₀]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num
  have hmmse : mmseFn D₀ () = 1 / 10 := by
    have hmul := integral_snd_mul_eq_mmseFn_mul D₀ hbool (g := fun _ ↦ (1 : ℝ))
      measurable_const (C := 1) (fun _ ↦ by norm_num)
    let φ : Unit × ℝ → ℝ := fun p ↦ p.2 * 1
    have hφ : Measurable φ := measurable_snd.mul measurable_const
    have hc1 : ((11 : ℝ≥0∞) / 20) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
    have hc2 : ((9 : ℝ≥0∞) / 20) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
    have hlhs : ∫ p : Unit × ℝ, φ p ∂D₀ = 1 / 10 := by
      dsimp [D₀]
      rw [integral_add_measure
          ((integrable_dirac' hφ.stronglyMeasurable (by simp)).smul_measure hc1)
          ((integrable_dirac' hφ.stronglyMeasurable (by simp)).smul_measure hc2),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' φ _ hφ.stronglyMeasurable, integral_dirac' φ _ hφ.stronglyMeasurable]
      simp [φ, ENNReal.toReal_div]; norm_num
    have hrhs : ∫ p : Unit × ℝ, mmseFn D₀ p.1 * 1 ∂D₀ = mmseFn D₀ () := by
      rw [show (fun p : Unit × ℝ ↦ mmseFn D₀ p.1 * 1) = fun _ ↦ mmseFn D₀ () from
        funext fun p ↦ by cases p.1; simp, integral_const, probReal_univ, one_smul]
    change ∫ p : Unit × ℝ, φ p ∂D₀ = _ at hmul; linarith
  have hopt : optZ D₀ = 9 / 20 := by
    rw [optZ_eq_half_sub_half_l1Norm_mmse D₀ hbool, l1Norm_def,
      show (fun p : Unit × ℝ ↦ |mmseFn D₀ p.1|) = fun _ ↦ |mmseFn D₀ ()| from
        funext fun p ↦ by cases p.1; rfl,
      integral_const, probReal_univ, one_smul, hmmse]; norm_num
  let h : Unit → ℝ := fun _ ↦ -1 / 10
  have hspec := hfalse D₀ hbool h ⟨1 / 10, fun _ ↦ by norm_num [h]⟩ measurable_const
  have hloss : zeroOneLoss D₀ (fun z ↦ signPred (h z)) = 11 / 20 := by
    have hm : MeasurableSet {p : Unit × ℝ | p.2 ≠ (-1 : ℝ)} :=
      measurableSet_ne_pred measurable_const
    rw [zeroOneLoss_def, Measure.real_def]
    dsimp [D₀]
    simp only [h, signPred_of_neg (by norm_num : (-1 / 10 : ℝ) < 0), FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm,
      Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [ENNReal.toReal_div]
  have hint : ∫ p : Unit × ℝ, (mmseFn D₀ p.1 - h p.1) ^ 2 ∂D₀ = 1 / 25 := by
    rw [show (fun p : Unit × ℝ ↦ (mmseFn D₀ p.1 - h p.1) ^ 2) =
        fun _ ↦ (mmseFn D₀ () - (-1 / 10)) ^ 2 from funext fun p ↦ by cases p.1; rfl,
      integral_const, probReal_univ, one_smul, hmmse]; norm_num
  rw [hloss, hopt, hint, U_poly_apply] at hspec; norm_num at hspec

section L2Helpers
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private lemma integrable_of_bdd_meas (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C) : Integrable a D := by
  obtain ⟨C, hC⟩ := ha_b
  exact (integrable_const (max C 0)).mono' ha_m.aestronglyMeasurable
    (ae_of_all D fun p ↦ by rw [Real.norm_eq_abs]; exact (hC p).trans (le_max_left C 0))

private lemma integrable_sq_of_bdd (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C) :
    Integrable (fun p ↦ a p ^ 2) D := by
  obtain ⟨C, hC⟩ := ha_b
  refine integrable_of_bdd_meas D (ha_m.pow_const 2) ⟨(max C 0) ^ 2, fun p ↦ ?_⟩
  rw [abs_sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hC p).trans (le_max_left C 0)) 2

private lemma integrable_mul_of_bdd (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a b : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C)
    (hb_m : Measurable b) (hb_b : ∃ C, ∀ p, |b p| ≤ C) : Integrable (fun p ↦ a p * b p) D := by
  obtain ⟨Ca, hCa⟩ := ha_b; obtain ⟨Cb, hCb⟩ := hb_b
  refine integrable_of_bdd_meas D (ha_m.mul hb_m) ⟨max Ca 0 * max Cb 0, fun p ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hCa p).trans (le_max_left Ca 0)) ((hCb p).trans (le_max_left Cb 0))
    (abs_nonneg _) (le_max_right Ca 0)

private lemma integrable_abs_of_bdd (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C) :
    Integrable (fun p ↦ |a p|) D := by
  obtain ⟨C, hC⟩ := ha_b
  exact integrable_of_bdd_meas D (continuous_abs.measurable.comp ha_m)
    ⟨C, fun p ↦ by simpa using hC p⟩

private lemma abs_l2Inner_le_l2Norm_mul (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a b : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C)
    (hb_m : Measurable b) (hb_b : ∃ C, ∀ p, |b p| ≤ C) :
    |l2Inner D a b| ≤ l2Norm D a * l2Norm D b := by
  let A := l2Norm D a ^ 2; let B := l2Norm D b ^ 2; let C := l2Inner D a b
  have ha2 := integrable_sq_of_bdd D ha_m ha_b
  have hb2 := integrable_sq_of_bdd D hb_m hb_b
  have hab := integrable_mul_of_bdd D ha_m ha_b hb_m hb_b
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ p, (t * a p + b p) ^ 2 ∂D := integral_nonneg fun _ ↦ sq_nonneg _
    have hs : Integrable (fun p ↦ t ^ 2 * a p ^ 2 + 2 * t * (a p * b p)) D :=
      (ha2.const_mul (t ^ 2)).add (hab.const_mul (2 * t))
    rw [show (fun p : 𝓧 × ℝ ↦ (t * a p + b p) ^ 2) =
        fun p ↦ t ^ 2 * a p ^ 2 + 2 * t * (a p * b p) + b p ^ 2 from funext fun _ ↦ by ring,
      integral_add hs hb2, integral_add (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    simpa only [A, B, C, l2Norm_sq, l2Inner_def] using hnn
  have hsq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le (sq_nonneg (l2Norm D a)) with hA0 | hApos
    · have hA0' : A = 0 := hA0.symm
      have hC0 : C = 0 := by
        by_contra hCne
        have hq := hquad (-(B + 1) / (2 * C))
        have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hCne
        have hsim : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by field_simp [h2C]; ring
        rw [hA0', mul_zero, zero_add] at hq; linarith
      rw [hC0, hA0']; norm_num
    · have hAne : A ≠ 0 := hApos.ne'
      have hq := hquad (-C / A)
      have hsim : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hAne]; ring
      rw [hsim, div_nonneg_iff] at hq
      rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (l2Norm_nonneg D a) (l2Norm_nonneg D b))]
  exact Real.sqrt_le_sqrt (by simpa only [A, B, C, mul_pow] using hsq)

private lemma l1Norm_le_l2Norm (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C) :
    l1Norm D a ≤ l2Norm D a := by
  obtain ⟨C, hC⟩ := ha_b
  have hcs := abs_l2Inner_le_l2Norm_mul D (continuous_abs.measurable.comp ha_m)
    ⟨C, fun p ↦ by simpa using hC p⟩ (b := fun _ ↦ (1 : ℝ)) measurable_const
    ⟨1, fun _ ↦ by norm_num⟩
  have h1 : l2Norm D (fun _ : 𝓧 × ℝ ↦ (1 : ℝ)) = 1 := by simp [l2Norm_def]
  change |l2Inner D (fun p ↦ |a p|) (fun _ ↦ 1)| ≤
    l2Norm D (fun p ↦ |a p|) * l2Norm D (fun _ ↦ 1) at hcs
  rw [h1, mul_one, show l2Norm D (fun p ↦ |a p|) = l2Norm D a by simp [l2Norm_def],
    show l2Inner D (fun p ↦ |a p|) (fun _ ↦ 1) = l1Norm D a by simp [l2Inner_def, l1Norm_def],
    abs_of_nonneg (l1Norm_nonneg D a)] at hcs
  exact hcs

private lemma l2Norm_add_le (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a b : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C)
    (hb_m : Measurable b) (hb_b : ∃ C, ∀ p, |b p| ≤ C) :
    l2Norm D (fun p ↦ a p + b p) ≤ l2Norm D a + l2Norm D b := by
  have ha2 := integrable_sq_of_bdd D ha_m ha_b
  have hb2 := integrable_sq_of_bdd D hb_m hb_b
  have hab := integrable_mul_of_bdd D ha_m ha_b hb_m hb_b
  have hexp : l2Norm D (fun p ↦ a p + b p) ^ 2 =
      l2Norm D a ^ 2 + 2 * l2Inner D a b + l2Norm D b ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, l2Inner_def]
    have hs : Integrable (fun p ↦ a p ^ 2 + 2 * (a p * b p)) D := ha2.add (hab.const_mul 2)
    rw [show (fun p : 𝓧 × ℝ ↦ (a p + b p) ^ 2) =
        fun p ↦ a p ^ 2 + 2 * (a p * b p) + b p ^ 2 from funext fun _ ↦ by ring,
      integral_add hs hb2, integral_add ha2 (hab.const_mul 2), integral_const_mul]
  have hcs := (le_abs_self (l2Inner D a b)).trans (abs_l2Inner_le_l2Norm_mul D ha_m ha_b hb_m hb_b)
  rw [← Real.sqrt_sq (l2Norm_nonneg D _),
    ← Real.sqrt_sq (add_nonneg (l2Norm_nonneg D a) (l2Norm_nonneg D b))]
  exact Real.sqrt_le_sqrt (by nlinarith [hexp, hcs])

private lemma abs_l1Norm_sub_l1Norm_le (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    {a b : 𝓧 × ℝ → ℝ} (ha_m : Measurable a) (ha_b : ∃ C, ∀ p, |a p| ≤ C)
    (hb_m : Measurable b) (hb_b : ∃ C, ∀ p, |b p| ≤ C) :
    |l1Norm D a - l1Norm D b| ≤ l1Norm D (fun p ↦ a p - b p) := by
  obtain ⟨Ca, hCa⟩ := ha_b; obtain ⟨Cb, hCb⟩ := hb_b
  have hia := integrable_abs_of_bdd D ha_m ⟨Ca, hCa⟩
  have hib := integrable_abs_of_bdd D hb_m ⟨Cb, hCb⟩
  have hiab := integrable_abs_of_bdd D (ha_m.sub hb_m)
    ⟨Ca + Cb, fun p ↦ (abs_sub _ _).trans (add_le_add (hCa p) (hCb p))⟩
  rw [abs_sub_le_iff, l1Norm_def, l1Norm_def, l1Norm_def]
  constructor
  · rw [← integral_sub hia hib]
    exact integral_mono (hia.sub hib) hiab fun p ↦ abs_sub_abs_le_abs_sub (a p) (b p)
  · rw [← integral_sub hib hia]
    exact integral_mono (hib.sub hia) hiab fun p ↦ by
      simpa only [abs_sub_comm (a p) (b p)] using abs_sub_abs_le_abs_sub (b p) (a p)

end L2Helpers

/-- Repaired Lemma 3 (`Proofs/proof_lem_norm2sign.tex:9-103, 100`): for any measurable bounded
$h : \mathcal{Z} \to \mathbb{R}$,
$\mathbb{P}[Y \ne \mathrm{sign}(h(Z))] \le \mathit{opt}_Z + U(\|Y_{\mathrm{MMSE}} - h(Z)\|_{2,D})$.
-/
theorem lem_norm2_sign {𝓧 : Type*} [MeasurableSpace 𝓧] (D : Measure (𝓧 × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) {h : 𝓧 → ℝ} (hh_m : Measurable h)
    (hh_b : ∃ C, ∀ z, |h z| ≤ C) :
    zeroOneLoss D (fun z ↦ signPred (h z)) ≤
      optZ D + U_poly (l2Norm D (fun p ↦ mmseFn D p.1 - h p.1)) := by
  obtain ⟨Ch, hCh⟩ := hh_b
  let f : 𝓧 × ℝ → ℝ := fun p ↦ mmseFn D p.1
  let h' : 𝓧 × ℝ → ℝ := fun p ↦ h p.1
  let sh : 𝓧 × ℝ → ℝ := fun p ↦ signPred (h p.1)
  have hf_m : Measurable f := (measurable_mmseFn D).comp measurable_fst
  have hf_b : ∃ C, ∀ p, |f p| ≤ C := ⟨1, fun p ↦ abs_mmseFn_le_one D p.1⟩
  have hh'_m : Measurable h' := hh_m.comp measurable_fst
  have hh'_b : ∃ C, ∀ p, |h' p| ≤ C := ⟨Ch, fun p ↦ hCh p.1⟩
  have hsh_m : Measurable sh := (measurable_signPred.comp hh_m).comp measurable_fst
  have hsh_b : ∃ C, ∀ p, |sh p| ≤ C := ⟨1, fun p ↦ (abs_signPred (h p.1)).le⟩
  have hf2 := integrable_sq_of_bdd D hf_m hf_b
  have hfsh := integrable_mul_of_bdd D hf_m hf_b hsh_m hsh_b
  have hh'2 := integrable_sq_of_bdd D hh'_m hh'_b
  have hh'a := integrable_abs_of_bdd D hh'_m hh'_b
  have hfa := integrable_abs_of_bdd D hf_m hf_b
  have hpol : l2Norm D (fun p ↦ f p - sh p) ^ 2 = l2Norm D f ^ 2 + 1 - 2 * l2Inner D f sh := by
    rw [l2Norm_sq, l2Norm_sq, l2Inner_def]
    have ha1 : Integrable (fun p ↦ f p ^ 2 + 1) D := hf2.add (integrable_const (1 : ℝ))
    rw [show (fun p : 𝓧 × ℝ ↦ (f p - sh p) ^ 2) = fun p ↦ f p ^ 2 + 1 - 2 * (f p * sh p) from
        funext fun p ↦ by dsimp [sh]; rw [sub_sq, signPred_sq]; ring,
      integral_sub ha1 (hfsh.const_mul 2), integral_add hf2 (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have h4loss : 4 * zeroOneLoss D (fun z ↦ signPred (h z)) =
      1 - l2Norm D f ^ 2 + l2Norm D (fun p ↦ f p - sh p) ^ 2 := by
    have hl := zeroOneLoss_eq_half_sub_half_l2Inner_mmse D hD (measurable_signPred.comp hh_m)
      (isBoolFunc_signPred h)
    change zeroOneLoss D (fun z ↦ signPred (h z)) = 1 / 2 - (1 / 2 : ℝ) * l2Inner D f sh at hl
    linarith [hl, hpol]
  let ε : ℝ := l2Norm D (fun p ↦ f p - h' p)
  let r : ℝ := l2Norm D (fun p ↦ h' p - sh p)
  have hfh'_b : ∃ C, ∀ p, |f p - h' p| ≤ C :=
    ⟨1 + Ch, fun p ↦ (abs_sub _ _).trans (add_le_add (abs_mmseFn_le_one D p.1) (hCh p.1))⟩
  have hh'sh_b : ∃ C, ∀ p, |h' p - sh p| ≤ C :=
    ⟨Ch + 1, fun p ↦ (abs_sub _ _).trans (add_le_add (hCh p.1) (abs_signPred (h p.1)).le)⟩
  have hmink1 : l2Norm D (fun p ↦ f p - sh p) ≤ ε + r := by
    rw [show (fun p ↦ f p - sh p) = fun p ↦ (f p - h' p) + (h' p - sh p) from funext fun _ ↦ by
      ring]
    exact l2Norm_add_le D (hf_m.sub hh'_m) hfh'_b (hh'_m.sub hsh_m) hh'sh_b
  have hmink1_sq : l2Norm D (fun p ↦ f p - sh p) ^ 2 ≤ ε ^ 2 + r ^ 2 + 2 * ε * r :=
    (pow_le_pow_left₀ (l2Norm_nonneg D _) hmink1 2).trans_eq (by ring)
  have hr_sq : r ^ 2 = 1 + l2Norm D h' ^ 2 - 2 * l1Norm D h' := by
    rw [show r ^ 2 = l2Norm D (fun p ↦ h' p - sh p) ^ 2 from rfl, l2Norm_sq, l2Norm_sq,
      l1Norm_def]
    have ha1 : Integrable (fun p ↦ 1 + h' p ^ 2) D := (integrable_const (1 : ℝ)).add hh'2
    rw [show (fun p : 𝓧 × ℝ ↦ (h' p - sh p) ^ 2) = fun p ↦ 1 + h' p ^ 2 - 2 * |h' p| from
        funext fun p ↦ by dsimp [h', sh]; rw [sub_sq, signPred_sq, mul_assoc, mul_signPred]; ring,
      integral_sub ha1 (hh'a.const_mul 2), integral_add (integrable_const (1 : ℝ)) hh'2,
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hf_l2_le_one : l2Norm D f ≤ 1 := by
    rw [l2Norm_def]
    refine Real.sqrt_le_one.mpr ((integral_mono hf2 (integrable_const (1 : ℝ)) fun p ↦ ?_).trans_eq
      (by simp))
    rw [← sq_abs]; nlinarith [abs_nonneg (f p), abs_mmseFn_le_one D p.1]
  have hf_sq_le_l1 : l2Norm D f ^ 2 ≤ l1Norm D f := by
    rw [l2Norm_sq, l1Norm_def]
    exact integral_mono hf2 hfa fun p ↦ by
      rw [← sq_abs]; nlinarith [abs_nonneg (f p), abs_mmseFn_le_one D p.1]
  have hl1_diff : l1Norm D f - l1Norm D h' ≤ ε := (le_abs_self _).trans
    ((abs_l1Norm_sub_l1Norm_le D hf_m hf_b hh'_m hh'_b).trans
      (l1Norm_le_l2Norm D (hf_m.sub hh'_m) hfh'_b))
  have hh'_le : l2Norm D h' ≤ l2Norm D f + ε := by
    have hh'f_b : ∃ C, ∀ p, |h' p - f p| ≤ C :=
      ⟨Ch + 1, fun p ↦ (abs_sub _ _).trans (add_le_add (hCh p.1) (abs_mmseFn_le_one D p.1))⟩
    have hneg : l2Norm D (fun p ↦ h' p - f p) = ε := by
      simp only [ε, l2Norm_def, sub_sq]; congr 2; ext p; ring
    rw [show h' = fun p ↦ f p + (h' p - f p) from funext fun _ ↦ by ring, ← hneg]
    exact l2Norm_add_le D hf_m hf_b (hh'_m.sub hf_m) hh'f_b
  let L₁ : ℝ := 1 + 2 * ε ^ 2 + 2 * ε
  have hr_sq_le : r ^ 2 ≤ L₁ := by
    have h1 := pow_le_pow_left₀ (l2Norm_nonneg D _) hh'_le 2
    have h2 : l2Norm D h' ^ 2 ≤ 2 * (l2Norm D f ^ 2 + ε ^ 2) := by
      nlinarith [sq_nonneg (l2Norm D f - ε)]
    dsimp [L₁]; linarith
  have hr_le : r ≤ L₁ := by
    have hε : 0 ≤ ε := l2Norm_nonneg D _
    rcases le_or_gt r 1 with hr1 | hr1
    · exact hr1.trans (by dsimp [L₁]; nlinarith [sq_nonneg ε])
    · exact (le_self_pow₀ hr1.le two_ne_zero).trans hr_sq_le
  let L₂ : ℝ := ε ^ 2 + 2 * ε
  have hIII : l2Norm D h' ^ 2 - l2Norm D f ^ 2 ≤ L₂ := by
    have h1 := pow_le_pow_left₀ (l2Norm_nonneg D _) hh'_le 2
    have hε : 0 ≤ ε := l2Norm_nonneg D _
    dsimp [L₂]; nlinarith
  have h4 : 4 * zeroOneLoss D (fun z ↦ signPred (h z)) ≤ 2 - 2 * l1Norm D f + 4 * U_poly ε := by
    have hε : 0 ≤ ε := l2Norm_nonneg D (fun p ↦ f p - h' p)
    have h1 : 4 * zeroOneLoss D (fun z ↦ signPred (h z)) ≤
        2 - 2 * l1Norm D h' + (l2Norm D h' ^ 2 - l2Norm D f ^ 2) + ε ^ 2 + 2 * L₁ * ε := by
      nlinarith [mul_le_mul_of_nonneg_left hr_le (mul_nonneg zero_le_two hε)]
    have halg : 2 - 2 * l1Norm D f + 2 * ε + L₂ + ε ^ 2 + 2 * L₁ * ε =
        2 - 2 * l1Norm D f + 4 * U_poly ε := by dsimp [L₁, L₂]; rw [U_poly_apply]; ring
    linarith
  rw [optZ_eq_half_sub_half_l1Norm_mmse D hD]
  change zeroOneLoss D (fun z ↦ signPred (h z)) ≤ 1 / 2 - (1 / 2 : ℝ) * l1Norm D f + U_poly ε
  linarith

end LemmaThree

/-! ### 3. Corollary 1: k-Junta MMSE Reduction and Polynomial Equivalence -/

section CorollaryOne

/-- Restriction of a Boolean vector `x : Ω[Fin d]` to the coordinates in `J : Finset (Fin d)`. -/
def restrictJ {d : ℕ} (J : Finset (Fin d)) (x : Ω[Fin d]) : (J → Bool) := fun j ↦ x j.1

/-- Definitional expansion of `restrictJ`. -/
lemma restrictJ_def {d : ℕ} (J : Finset (Fin d)) (x : Ω[Fin d]) :
    restrictJ J x = fun j ↦ x j.1 := by rfl

/-- Evaluation formula for `restrictJ`. -/
@[simp] lemma restrictJ_apply {d : ℕ} (J : Finset (Fin d)) (x : Ω[Fin d]) (j : J) :
    restrictJ J x j = x j.1 := by rfl

/-- `restrictJ J` is measurable under Mathlib's product measurable space on `Ω[Fin d]`. -/
@[fun_prop] lemma measurable_restrictJ {d : ℕ} (J : Finset (Fin d)) :
    Measurable (restrictJ J) := Measurable.of_discrete

/-- Marginal joint distribution of `(X_J, Y)` induced by `D` on `(J → Bool) × ℝ`. -/
def projMeasure {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) :
    Measure ((J → Bool) × ℝ) := D.map (fun p ↦ (restrictJ J p.1, p.2))

/-- Definitional expansion of `projMeasure`. -/
lemma projMeasure_def {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) :
    projMeasure D J = D.map (fun p ↦ (restrictJ J p.1, p.2)) := by rfl

/-- Conditional expectation predictor $\Pi_Y^{\mathcal{J}}(x) := \mathbb{E}_D[Y \mid X_{\mathcal{J}}
= x_{\mathcal{J}}]$ (`analysis.tex:69-72`). -/
def projMMSE {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) (x : Ω[Fin d]) : ℝ :=
  mmseFn (projMeasure D J) (restrictJ J x)

/-- Definitional expansion of `projMMSE`. -/
lemma projMMSE_def {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) (x : Ω[Fin d]) :
    projMMSE D J x = mmseFn (projMeasure D J) (restrictJ J x) := by rfl

/-- `projMMSE D J` depends only on coordinates in `J`. -/
lemma dependsOnlyOn_projMMSE {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) :
    BooleanFunction.DependsOnlyOn J (projMMSE D J) := fun _ _ hxy ↦ by
  rw [projMMSE_def, projMMSE_def]; congr 1; ext j; exact hxy j.1 j.2

/-- `projMeasure D J` is a probability measure whenever `D` is. -/
lemma isProbabilityMeasure_projMeasure {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (J : Finset (Fin d)) : IsProbabilityMeasure (projMeasure D J) := by
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ (restrictJ J p.1, p.2)) :=
    ((measurable_restrictJ J).comp measurable_fst).prodMk measurable_snd
  exact ⟨by rw [projMeasure_def, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- `projMeasure D J` preserves binary label validity `IsBoolLabel`. -/
lemma isBoolLabel_projMeasure {d : ℕ} {D : Measure (Ω[Fin d] × ℝ)} (hD : IsBoolLabel D)
    (J : Finset (Fin d)) : IsBoolLabel (projMeasure D J) := by
  rw [isBoolLabel_iff, projMeasure_def]
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ (restrictJ J p.1, p.2)) :=
    ((measurable_restrictJ J).comp measurable_fst).prodMk measurable_snd
  have hs : MeasurableSet {q : (J → Bool) × ℝ | q.2 = 1 ∨ q.2 = -1} :=
    (measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)
  rw [ae_map_iff hm.aemeasurable hs]
  exact isBoolLabel_iff.mp hD

private lemma zeroOneLoss_projMeasure_eq {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    (J : Finset (Fin d)) (g : (J → Bool) → ℝ) :
    zeroOneLoss (projMeasure D J) g = zeroOneLoss D (fun x ↦ g (restrictJ J x)) := by
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ (restrictJ J p.1, p.2)) :=
    ((measurable_restrictJ J).comp measurable_fst).prodMk measurable_snd
  rw [zeroOneLoss_def, zeroOneLoss_def, projMeasure_def, Measure.real_def, Measure.real_def,
    Measure.map_apply hm (measurableSet_ne_pred Measurable.of_discrete)]
  rfl

private lemma l1Norm_projMeasure_mmseFn_eq {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    (J : Finset (Fin d)) :
    l1Norm (projMeasure D J) (fun q ↦ mmseFn (projMeasure D J) q.1) =
      l1Norm D (fun p ↦ projMMSE D J p.1) := by
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ (restrictJ J p.1, p.2)) :=
    ((measurable_restrictJ J).comp measurable_fst).prodMk measurable_snd
  have hint_m : AEStronglyMeasurable
      (fun q : (J → Bool) × ℝ ↦ |mmseFn (projMeasure D J) q.1|) (projMeasure D J) :=
    (continuous_abs.measurable.comp
      ((measurable_mmseFn (projMeasure D J)).comp measurable_fst)).aestronglyMeasurable
  have hint := integral_map (μ := D) hm.aemeasurable hint_m
  rw [← projMeasure_def] at hint
  rw [l1Norm_def, l1Norm_def, hint]; rfl

private lemma optZ_projMeasure_eq_sInf {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    (J : Finset (Fin d)) :
    optZ (projMeasure D J) = sInf (zeroOneLoss D '' {g : Ω[Fin d] → ℝ |
      BooleanFunction.IsBoolValued g ∧ BooleanFunction.DependsOnlyOn J g}) := by
  rw [optZ_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨gb, ⟨hgb_b, _⟩, rfl⟩
    refine ⟨fun x ↦ gb (restrictJ J x), ⟨?_, ?_⟩, (zeroOneLoss_projMeasure_eq D J gb).symm⟩
    · exact BooleanFunction.isBoolValued_iff.mpr fun x ↦ isBoolFunc_iff.mp hgb_b _
    · exact BooleanFunction.dependsOnlyOn_iff.mpr fun x y hxy ↦ by
        congr 1; exact funext fun j ↦ hxy j.1 j.2
  · rintro ⟨g, ⟨hg_b, hg_d⟩, rfl⟩
    let extJ : (J → Bool) → Ω[Fin d] := fun u i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else false
    let gb : (J → Bool) → ℝ := fun u ↦ g (extJ u)
    have hcomp : (fun x ↦ gb (restrictJ J x)) = g := funext fun x ↦ hg_d fun i hi ↦ by
      dsimp [extJ, restrictJ]; simp [hi]
    refine ⟨gb, ⟨isBoolFunc_iff.mpr fun u ↦ hg_b (extJ u), Measurable.of_discrete⟩, ?_⟩
    rw [zeroOneLoss_projMeasure_eq D J gb, hcomp]

/-- For `k ≤ d`, the collection of `k`-element subsets of `Fin d` is nonempty. -/
lemma kSubsets_nonempty {d k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)).Nonempty := by
  obtain ⟨J, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d))) (by simpa using hk)
  exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ J, hcard⟩⟩

private lemma kJuntaSet_eq_biUnion {d k : ℕ} (hk : k ≤ d) :
    kJuntaSet d k = ⋃ J ∈ Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k),
      {g : Ω[Fin d] → ℝ | BooleanFunction.IsBoolValued g ∧ BooleanFunction.DependsOnlyOn J g} := by
  ext g
  simp only [mem_kJuntaSet_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hg_b, J₀, hJ₀_c, hJ₀_d⟩
    have hrem : k - J₀.card ≤ (Finset.univ \ J₀).card := by
      have hdisj := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin d)) J₀
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hdisj
      omega
    obtain ⟨J₁, hJ₁_sub, hJ₁_c⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint J₀ J₁ :=
      Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦ (Finset.mem_sdiff.mp (hJ₁_sub hi₁)).2 hi₀
    refine ⟨J₀ ∪ J₁, ?_, hg_b, fun x y hxy ↦ hJ₀_d fun i hi ↦
      hxy i (Finset.mem_union_left J₁ hi)⟩
    rw [Finset.card_union_of_disjoint hdisj, hJ₁_c]; omega
  · rintro ⟨J, hJ_c, hg_b, hg_d⟩; exact ⟨hg_b, J, hJ_c.le, hg_d⟩

private lemma kJuntaOpt_eq_inf'_optZ {d k : ℕ} (hk : k ≤ d) (D : Measure (Ω[Fin d] × ℝ)) :
    let Jk := Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)
    kJuntaOpt D k = Jk.inf' (kSubsets_nonempty hk) (fun J ↦ optZ (projMeasure D J)) := by
  intro Jk; have hne := kSubsets_nonempty hk
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hne _ fun J hJ ↦ ?_
    rw [optZ_projMeasure_eq_sInf, kJuntaOpt_def]
    have hsub : {g : Ω[Fin d] → ℝ |
        BooleanFunction.IsBoolValued g ∧ BooleanFunction.DependsOnlyOn J g} ⊆
        kJuntaSet d k := fun g ⟨hg_b, hg_d⟩ ↦
      mem_kJuntaSet_iff.mpr ⟨hg_b, J, (Finset.mem_filter.mp hJ).2.le, hg_d⟩
    refine csInf_le_csInf ?_ ?_ (Set.image_mono hsub)
    · exact ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _⟩
    · exact ⟨_, fun _ ↦ 1, ⟨BooleanFunction.isBoolValued_iff.mpr fun _ ↦ Or.inl rfl,
        BooleanFunction.dependsOnlyOn_iff.mpr fun _ _ _ ↦ rfl⟩, rfl⟩
  · rw [kJuntaOpt_def]
    refine le_csInf ((kJuntaSet_nonempty d k).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [kJuntaSet_eq_biUnion hk, Set.mem_iUnion₂] at hg
    obtain ⟨J, hJ, hg_b, hg_d⟩ := hg
    refine (Finset.inf'_le (fun J ↦ optZ (projMeasure D J)) hJ).trans ?_
    rw [optZ_projMeasure_eq_sInf]
    exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _⟩ ⟨g, ⟨hg_b, hg_d⟩, rfl⟩

/-- Corollary 1 (attainment, `analysis.tex:73-78`): `kJuntaOpt D k` equals `optZ (projMeasure D J)`
for an optimal `k`-subset `J` and is achieved by `fun x ↦ signPred (projMMSE D J x)`. -/
theorem kJuntaOpt_eq_inf_optZ_projMeasure {d k : ℕ} (hk : k ≤ d)
    (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D) :
    let Jk := Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)
    ∃ J ∈ Jk, (fun x ↦ signPred (projMMSE D J x)) ∈ kJuntaSet d k ∧
      kJuntaOpt D k = optZ (projMeasure D J) ∧
      kJuntaOpt D k = zeroOneLoss D (fun x ↦ signPred (projMMSE D J x)) := by
  intro Jk
  obtain ⟨J, hJ_mem, hJ_eq⟩ :=
    Finset.exists_mem_eq_inf' (kSubsets_nonempty hk) (fun J ↦ optZ (projMeasure D J))
  have hprobJ := isProbabilityMeasure_projMeasure D J
  have hboolJ := isBoolLabel_projMeasure hD J
  have hloss : zeroOneLoss D (fun x ↦ signPred (projMMSE D J x)) = optZ (projMeasure D J) := by
    rw [← zeroOneLoss_signPred_mmseFn_eq_optZ (projMeasure D J) hboolJ, zeroOneLoss_projMeasure_eq]
    rfl
  have hkj : (fun x ↦ signPred (projMMSE D J x)) ∈ kJuntaSet d k := by
    refine mem_kJuntaSet_iff.mpr ⟨fun x ↦ signPred_eq_one_or_neg_one _, J,
      (Finset.mem_filter.mp hJ_mem).2.le, ?_⟩
    rw [signPred_comp_eq_boolRound]; exact (dependsOnlyOn_projMMSE D J).boolRound
  have hkopt : kJuntaOpt D k = optZ (projMeasure D J) := (kJuntaOpt_eq_inf'_optZ hk D).trans hJ_eq
  exact ⟨J, hJ_mem, hkj, hkopt, hkopt.trans hloss.symm⟩

/-- Corollary 1 (`analysis.tex:73-78`): for `k ≤ d`,
$\mathit{opt} = \frac{1}{2} - \frac{1}{2}\max_{|\mathcal{J}| = k} \|\Pi_Y^{\mathcal{J}}\|_{1,D}$.
-/
theorem cor_kjunta_nonbinary {d k : ℕ} (hk : k ≤ d) (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) :
    let Jk := Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)
    kJuntaOpt D k = 1 / 2 - (1 / 2 : ℝ) * Jk.sup' (kSubsets_nonempty hk)
      (fun J ↦ l1Norm D (fun p ↦ projMMSE D J p.1)) := by
  intro Jk; have hne := kSubsets_nonempty hk
  rw [kJuntaOpt_eq_inf'_optZ hk D]
  have hopt_eq : ∀ J : Finset (Fin d),
      optZ (projMeasure D J) = 1 / 2 - (1 / 2 : ℝ) * l1Norm D (fun p ↦ projMMSE D J p.1) := by
    intro J; have hprobJ := isProbabilityMeasure_projMeasure D J
    rw [optZ_eq_half_sub_half_l1Norm_mmse (projMeasure D J) (isBoolLabel_projMeasure hD J),
      l1Norm_projMeasure_mmseFn_eq]
  simp_rw [hopt_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨J₀, hJ₀, hJ₀_sup⟩ := Finset.exists_mem_eq_sup' hne
      (fun J ↦ l1Norm D (fun p ↦ projMMSE D J p.1))
    rw [hJ₀_sup]
    exact Finset.inf'_le (fun J ↦ 1 / 2 - (1 / 2 : ℝ) * l1Norm D (fun p ↦ projMMSE D J p.1)) hJ₀
  · refine Finset.le_inf' hne _ fun J hJ ↦ ?_
    have hle := Finset.le_sup' (fun J ↦ l1Norm D (fun p ↦ projMMSE D J p.1)) hJ; linarith

/-- Canonical embedding of Boolean hypercube points `x : Ω[Fin d]` into `Fin d → ℝ` via
`i ↦ σ (x i)`. -/
def boolToReal {d : ℕ} (x : Ω[Fin d]) : Fin d → ℝ := fun i ↦ σ (x i)

/-- Definitional expansion of `boolToReal`. -/
lemma boolToReal_def {d : ℕ} (x : Ω[Fin d]) : boolToReal x = fun i ↦ σ (x i) := by rfl

/-- Evaluation formula for `boolToReal`. -/
@[simp] lemma boolToReal_apply {d : ℕ} (x : Ω[Fin d]) (i : Fin d) :
    boolToReal x i = σ (x i) := by rfl

/-- Any polynomial supported only on variables in `J` induces a `DependsOnlyOn J` function on
`Ω[Fin d]` via `boolToReal`. -/
lemma dependsOnlyOn_mvPolynomial_eval_J {d : ℕ} {J : Finset (Fin d)}
    {p : MvPolynomial (Fin d) ℝ} (hp : ∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J) :
    BooleanFunction.DependsOnlyOn J (fun x ↦ MvPolynomial.eval (boolToReal x) p) := by
  intro x y hxy; dsimp only; rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hi : i ∈ m.support
  · rw [boolToReal_apply, boolToReal_apply, hxy i (hp m hm i hi)]
  · rw [Finsupp.notMem_support_iff.mp hi, pow_zero, pow_zero]

private lemma mvPolynomial_vars_subset_add {d : ℕ} {J : Finset (Fin d)}
    {p q : MvPolynomial (Fin d) ℝ}
    (hp : ∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J)
    (hq : ∀ m ∈ q.support, ∀ i ∈ m.support, i ∈ J) :
    ∀ m ∈ (p + q).support, ∀ i ∈ m.support, i ∈ J := fun m hm i hi ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (fun h ↦ hp m h i hi)
    (fun h ↦ hq m h i hi)

private lemma mvPolynomial_vars_subset_mul {d : ℕ} {J : Finset (Fin d)}
    {p q : MvPolynomial (Fin d) ℝ}
    (hp : ∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J)
    (hq : ∀ m ∈ q.support, ∀ i ∈ m.support, i ∈ J) :
    ∀ m ∈ (p * q).support, ∀ i ∈ m.support, i ∈ J := fun m hm i hi ↦ by
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  exact (Finset.mem_union.mp (Finsupp.support_add hi)).elim (hp m₁ hm₁ i) (hq m₂ hm₂ i)

private lemma mvPolynomial_vars_subset_finset_sum {ι : Type*} {d : ℕ} {J : Finset (Fin d)}
    {s : Finset ι} {f : ι → MvPolynomial (Fin d) ℝ}
    (hf : ∀ a ∈ s, ∀ m ∈ (f a).support, ∀ i ∈ m.support, i ∈ J) :
    ∀ m ∈ (∑ a ∈ s, f a).support, ∀ i ∈ m.support, i ∈ J := by
  classical
  induction s using Finset.induction with
  | empty => intro m hm; simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mvPolynomial_vars_subset_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma mvPolynomial_vars_subset_finset_prod {ι : Type*} {d : ℕ} {J : Finset (Fin d)}
    {s : Finset ι} {f : ι → MvPolynomial (Fin d) ℝ}
    (hf : ∀ a ∈ s, ∀ m ∈ (f a).support, ∀ i ∈ m.support, i ∈ J) :
    ∀ m ∈ (∏ a ∈ s, f a).support, ∀ i ∈ m.support, i ∈ J := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m hm i hi
    rw [Finset.prod_empty, ← map_one MvPolynomial.C, MvPolynomial.C_apply] at hm
    have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    simp [hm0] at hi
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mvPolynomial_vars_subset_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Conversely, every function `f : Ω[Fin d] → ℝ` depending only on `J` with `J.card ≤ k` is
realized via `boolToReal` by a polynomial `p ∈ polyDegLE d k` supported on variables in `J`. -/
lemma exists_mvPolynomial_eval_eq_of_dependsOnlyOn {d k : ℕ} {J : Finset (Fin d)}
    (hJk : J.card ≤ k) {f : Ω[Fin d] → ℝ} (hf : BooleanFunction.DependsOnlyOn J f) :
    ∃ p ∈ polyDegLE d k, (∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J) ∧
      ∀ x : Ω[Fin d], MvPolynomial.eval (boolToReal x) p = f x := by
  classical
  let term : Finset (Fin d) → MvPolynomial (Fin d) ℝ := fun S ↦
    MvPolynomial.C (BooleanFunction.fourierCoeff f S) * ∏ i ∈ S, MvPolynomial.X i
  let p : MvPolynomial (Fin d) ℝ := ∑ S ∈ J.powerset, term S
  refine ⟨p, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun S hS ↦ mem_polyDegLE_iff.mpr ?_
    have hprod : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ)).totalDegree ≤ S.card := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hprod.trans ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans hJk)
  · refine mvPolynomial_vars_subset_finset_sum fun S hS ↦ mvPolynomial_vars_subset_mul
      (fun m hm i hi ↦ by
        rw [MvPolynomial.C_apply] at hm
        have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
        simp [hm0] at hi)
      (mvPolynomial_vars_subset_finset_prod fun j hj m hm i hi ↦ by
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]
        exact Finset.mem_powerset.mp hS hj)
  · intro x
    rw [hf.eq_juntaProj x, BooleanFunction.juntaProj_def]
    simp only [p, term, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [BooleanFunction.walshChar_def]

end CorollaryOne

/-! ### 4. Theorem 3: VC Transfer, Sharp Bound, and Empirical MMSE PAC Learning -/

section TheoremThree

/-- Positivity sets $\{\{x \mid g(x) = 1\} : g \in \mathcal{C}\}$ of a real-valued hypothesis
class $\mathcal{C}$. -/
def posSets {𝓧 : Type*} (𝒞 : Set (𝓧 → ℝ)) : Set (Set 𝓧) := {S | ∃ g ∈ 𝒞, S = {x | g x = 1}}

/-- Definitional expansion of `posSets`. -/
lemma posSets_def {𝓧 : Type*} (𝒞 : Set (𝓧 → ℝ)) :
    posSets 𝒞 = {S | ∃ g ∈ 𝒞, S = {x | g x = 1}} := by rfl

/-- Membership characterization for `posSets`. -/
@[simp, grind =] lemma mem_posSets_iff {𝓧 : Type*} {𝒞 : Set (𝓧 → ℝ)} {S : Set 𝓧} :
    S ∈ posSets 𝒞 ↔ ∃ g ∈ 𝒞, S = {x | g x = 1} := by rw [posSets_def]; rfl

/-- Error event sets $\{\{(x, y) \mid y \ne g(x)\} : g \in \mathcal{C}\}$ of a real-valued
hypothesis class $\mathcal{C}$. -/
def errSets {𝓧 : Type*} (𝒞 : Set (𝓧 → ℝ)) : Set (Set (𝓧 × ℝ)) :=
  {E | ∃ g ∈ 𝒞, E = {p | p.2 ≠ g p.1}}

/-- Definitional expansion of `errSets`. -/
lemma errSets_def {𝓧 : Type*} (𝒞 : Set (𝓧 → ℝ)) :
    errSets 𝒞 = {E | ∃ g ∈ 𝒞, E = {p | p.2 ≠ g p.1}} := by rfl

/-- Membership characterization for `errSets`. -/
@[simp, grind =] lemma mem_errSets_iff {𝓧 : Type*} {𝒞 : Set (𝓧 → ℝ)} {E : Set (𝓧 × ℝ)} :
    E ∈ errSets 𝒞 ↔ ∃ g ∈ 𝒞, E = {p | p.2 ≠ g p.1} := by rw [errSets_def]; rfl

private lemma countable_errSets {𝓧 : Type*} {𝒞 : Set (𝓧 → ℝ)} (h𝒞 : 𝒞.Countable) :
    (errSets 𝒞).Countable := by
  have heq : errSets 𝒞 = (fun g : 𝓧 → ℝ ↦ {p : 𝓧 × ℝ | p.2 ≠ g p.1}) '' 𝒞 := by
    ext E; simp [errSets_def, eq_comm]
  rw [heq]; exact h𝒞.image _

private lemma measurableSet_of_mem_errSets {𝓧 : Type*} [MeasurableSpace 𝓧]
    {𝒞 : Set (𝓧 → ℝ)} (hmeas : ∀ g ∈ 𝒞, Measurable g)
    {E : Set (𝓧 × ℝ)} (hE : E ∈ errSets 𝒞) : MeasurableSet E := by
  obtain ⟨g, hg, rfl⟩ := mem_errSets_iff.mp hE
  exact measurableSet_ne_pred (hmeas g hg)

/-- VC dimension transfers from `posSets 𝒞` to `errSets 𝒞` for binary-valued classes `𝒞`. -/
theorem hasVCDimLe_errSets_of_posSets {𝓧 : Type*} {𝒞 : Set (𝓧 → ℝ)} {vc : ℕ}
    (hbool : ∀ g ∈ 𝒞, IsBoolFunc g) (hvc : HasVCDimLe (posSets 𝒞) vc) :
    HasVCDimLe (errSets 𝒞) vc := by
  classical
  intro S hS hshat
  obtain ⟨g₀, hg₀, hempty⟩ := hshat (empty_subset (S : Set (𝓧 × ℝ)))
  obtain ⟨g₀_fun, hg₀_mem, rfl⟩ := mem_errSets_iff.mp hg₀
  have hS_eq : ∀ p ∈ (S : Set (𝓧 × ℝ)), p.2 = g₀_fun p.1 := fun p hp ↦ by
    by_contra hne
    have hmem : p ∈ (S : Set (𝓧 × ℝ)) ∩ {q | q.2 ≠ g₀_fun q.1} := ⟨hp, hne⟩
    rw [hempty] at hmem; exact hmem
  have hinj : Set.InjOn Prod.fst (S : Set (𝓧 × ℝ)) := fun p₁ hp₁ p₂ hp₂ hfst ↦ by
    ext
    · exact hfst
    · rw [hS_eq p₁ hp₁, hS_eq p₂ hp₂, hfst]
  have hS_bool : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1 := fun p hp ↦ by
    rw [hS_eq p (Finset.mem_coe.mpr hp)]
    exact isBoolFunc_iff.mp (hbool g₀_fun hg₀_mem) p.1
  let Sx : Finset 𝓧 := S.image Prod.fst
  refine hvc Sx ((Finset.card_image_of_injOn hinj).trans hS) fun U hU ↦ ?_
  let T : Set (𝓧 × ℝ) :=
    {p ∈ (S : Set (𝓧 × ℝ)) | (p.1 ∈ U ∧ p.2 ≠ 1) ∨ (p.1 ∉ U ∧ p.2 = 1)}
  obtain ⟨E, hE, hSE⟩ := hshat (fun _ hp ↦ hp.1 : T ⊆ (S : Set (𝓧 × ℝ)))
  obtain ⟨g, hg_mem, rfl⟩ := mem_errSets_iff.mp hE
  refine ⟨{x | g x = 1}, mem_posSets_iff.mpr ⟨g, hg_mem, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxSx, hxg⟩
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxSx)
    have hgx : g p.1 = 1 := hxg
    have hpT : p ∈ T ↔ p.2 ≠ 1 := by
      rw [← hSE]
      simp only [Set.mem_inter_iff, Finset.mem_coe.mpr hpS, true_and, Set.mem_ofPred_eq, hgx]
    by_contra hxU
    have hpT' : p ∈ T ↔ p.2 = 1 := by
      simp only [T, Set.mem_sep_iff, Finset.mem_coe.mpr hpS, true_and, hxU, not_false_eq_true,
        false_and, false_or]
    rcases hS_bool p hpS with hp1 | hpm1
    · exact hpT.mp (hpT'.mpr hp1) hp1
    · have h1 := hpT'.mp (hpT.mpr (by norm_num [hpm1])); norm_num [hpm1] at h1
  · intro x hxU
    refine ⟨hU hxU, ?_⟩
    obtain ⟨p, hpS, hpx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU hxU))
    have hpT : p ∈ T ↔ p.2 ≠ 1 := by
      simp only [T, Set.mem_sep_iff, Finset.mem_coe.mpr hpS, true_and, hpx ▸ hxU,
        not_true_eq_false, false_and, or_false]
    have hse : p ∈ (S : Set (𝓧 × ℝ)) ∩ {q | q.2 ≠ g q.1} ↔ p.2 ≠ 1 := hSE.symm ▸ hpT
    have heq : p.2 = g p.1 ↔ p.2 = 1 := not_iff_not.mp <| by
      simpa only [Set.mem_inter_iff, Finset.mem_coe.mpr hpS, true_and, Set.mem_ofPred_eq] using hse
    change g x = 1; rw [← hpx]
    rcases hS_bool p hpS with hp1 | hpm1
    · rw [← heq.mpr hp1, hp1]
    · rcases isBoolFunc_iff.mp (hbool g hg_mem) p.1 with hg1 | hgm1
      · exact hg1
      · exfalso; have h1 := heq.mp (hpm1.trans hgm1.symm); norm_num [hpm1] at h1

/-- Sharp `(e n / vc)^vc` finite-sample uniform discrepancy tail bound for countable measurable
VC classes with `1 ≤ vc ≤ n`. -/
theorem vc_measureReal_empiricalSupDiscrepancy_exp_bound {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n vc : ℕ} (hvc_pos : 1 ≤ vc) (hvc_le : vc ≤ n)
    {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 vc) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → α |
      empiricalSupDiscrepancy P (indicatorClass 𝒞) x ≤
        2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
          √(2 * Real.log (1 / δ) / n)} := by
  have hn : 0 < n := hvc_pos.trans hvc_le
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞
  · have huniv : {x : Fin n → α | empiricalSupDiscrepancy P (indicatorClass ∅) x ≤
        2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
          √(2 * Real.log (1 / δ) / n)} = Set.univ := by
      ext x; simp only [indicatorClass_empty, empiricalSupDiscrepancy_empty, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]; positivity
    rw [huniv, probReal_univ]; linarith
  · have hrad_pt : ∀ x : Fin n → α, absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
        √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) := fun x ↦ by
      refine (absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace hn h𝒞 x).trans
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Nat.cast_nonneg n)))
      have hcard_pos := card_tupleTrace_pos h𝒞 x
      have htrace : ((tupleTrace 𝒞 x).card : ℝ) ≤ (Real.exp 1 * n / vc) ^ vc :=
        (by exact_mod_cast hvc.card_tupleTrace_fin_le_sum_choose n x :
          ((tupleTrace 𝒞 x).card : ℝ) ≤ ∑ k ∈ Finset.range (vc + 1), (n.choose k : ℝ)).trans
          (sum_choose_le_exp_mul_div_pow hvc_pos hvc_le)
      have hbase_pos : 0 < Real.exp 1 * n / vc := by positivity
      refine (Real.log_le_log (by positivity : (0 : ℝ) < 2 * (tupleTrace 𝒞 x).card)
        (mul_le_mul_of_nonneg_left htrace zero_le_two)).trans_eq ?_
      rw [Real.log_mul two_ne_zero (pow_ne_zero vc hbase_pos.ne'), Real.log_pow, add_comm]
    have hrad_pop : absPopulationRademacherComplexity (Fin n) P (indicatorClass 𝒞) ≤
        √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) := by
      rw [absPopulationRademacherComplexity_def]
      refine (integral_mono (integrable_absEmpiricalRademacherComplexity_of_bdd P
        hcount.indicatorClass (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
        (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
        (integrable_const _) hrad_pt).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    have hgen := measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge P hn
      (HasCountablePointwiseDense.of_countable hcount.indicatorClass)
      (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf)
      zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a) hδ hδ1
    refine hgen.trans (measureReal_mono fun x hx ↦ ?_)
    change empiricalSupDiscrepancy P (indicatorClass 𝒞) x ≤
      2 * absPopulationRademacherComplexity (Fin n) P (indicatorClass 𝒞) +
        1 * √(2 * Real.log (1 / δ) / n) at hx
    change empiricalSupDiscrepancy P (indicatorClass 𝒞) x ≤
      2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
        √(2 * Real.log (1 / δ) / n)
    linarith

/-- Empirical optimality of `fun x ↦ signPred (empiricalMMSE S x)` among all binary predictors.
-/
theorem empiricalZeroOneLoss_signPred_empiricalMMSE_le {𝓧 : Type*} {n : ℕ} (hn : 0 < n)
    {S : Fin n → 𝓧 × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    (g : 𝓧 → ℝ) (hg : IsBoolFunc g) :
    empiricalZeroOneLoss S (fun x ↦ signPred (empiricalMMSE S x)) ≤ empiricalZeroOneLoss S g := by
  let ĝ : 𝓧 → ℝ := fun x ↦ signPred (empiricalMMSE S x)
  rw [(empirical_eq_error_and_inner_prod hn hS (isBoolFunc_signPred _)).1,
    (empirical_eq_error_and_inner_prod hn hS hg).1]
  have hsum : ∑ i : Fin n, empiricalMMSE S (S i).1 * g (S i).1 ≤
      ∑ i : Fin n, empiricalMMSE S (S i).1 * ĝ (S i).1 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc empiricalMMSE S (S i).1 * g (S i).1 ≤ |empiricalMMSE S (S i).1 * g (S i).1| :=
          le_abs_self _
      _ = |empiricalMMSE S (S i).1| := by rw [abs_mul, hg.abs_eq_one (S i).1, mul_one]
      _ = empiricalMMSE S (S i).1 * ĝ (S i).1 := (mul_signPred _).symm
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [← sum_snd_mul_eq_sum_empiricalMMSE_mul S (isEmpiricalMMSE_self S) g,
    ← sum_snd_mul_eq_sum_empiricalMMSE_mul S (isEmpiricalMMSE_self S) ĝ] at hmul
  linarith

/-- Non-asymptotic sample complexity bound for `thm_mmse_pac_sharp` (exact `0` for `vc = 0`,
sharp `(e n / vc)^vc` bound for `1 ≤ vc ≤ n`, and `n + 1` bound for `n < vc`). -/
def mmsePacBound (vc n : ℕ) (δ : ℝ) : ℝ :=
  if vc = 0 then 0
  else if vc ≤ n then
    2 * (2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
      √(2 * Real.log (1 / δ) / n))
  else
    2 * (2 * √(2 * ((vc : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) +
      √(2 * Real.log (1 / δ) / n))

/-- Definitional expansion of `mmsePacBound`. -/
lemma mmsePacBound_def (vc n : ℕ) (δ : ℝ) :
    mmsePacBound vc n δ = if vc = 0 then 0
      else if vc ≤ n then
        2 * (2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
          √(2 * Real.log (1 / δ) / n))
      else
        2 * (2 * √(2 * ((vc : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) +
          √(2 * Real.log (1 / δ) / n)) := by rfl

private lemma ae_bool_sample {𝓧 : Type*} [MeasurableSpace 𝓧] (D : Measure (𝓧 × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) (n : ℕ) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), ∀ i : Fin n, (S i).2 = 1 ∨ (S i).2 = -1 := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmap : (Measure.pi fun _ : Fin n ↦ D).map (fun S : Fin n → 𝓧 × ℝ ↦ S i) = D :=
    (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hmap.symm ▸ isBoolLabel_iff.mp hD)

private lemma measureReal_inter_ae_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (hB : ∀ᵐ ω ∂μ, ω ∈ B) : μ.real A ≤ μ.real (A ∩ B) := by
  classical
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦
    if hωB : ω ∈ B then Or.inl ⟨hω, hωB⟩ else Or.inr hωB
  have hB0 : μ.real Bᶜ = 0 := by
    rw [Measure.real_def, show Bᶜ = {ω | ¬ω ∈ B} from rfl, ae_iff.mp hB, ENNReal.toReal_zero]
  calc μ.real A ≤ μ.real ((A ∩ B) ∪ Bᶜ) := measureReal_mono hsub
    _ ≤ μ.real (A ∩ B) + μ.real Bᶜ := measureReal_union_le _ _
    _ = μ.real (A ∩ B) := by rw [hB0, add_zero]

private lemma abs_empiricalZeroOneLoss_sub_zeroOneLoss_le {𝓧 : Type*} [MeasurableSpace 𝓧]
    (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D] {n : ℕ} (hn : 0 < n)
    {𝒞 : Set (𝓧 → ℝ)} (S : Fin n → 𝓧 × ℝ) {g : 𝓧 → ℝ} (hg_mem : g ∈ 𝒞)
    (hg_m : Measurable g) :
    |empiricalZeroOneLoss S g - zeroOneLoss D g| ≤
      empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S := by
  let E : Set (𝓧 × ℝ) := {p | p.2 ≠ g p.1}
  have hE_ind : E.indicator (1 : 𝓧 × ℝ → ℝ) ∈ indicatorClass (errSets 𝒞) :=
    indicator_mem_indicatorClass (mem_errSets_iff.mpr ⟨g, hg_mem, rfl⟩)
  have hint_eq : ∫ p, E.indicator (1 : 𝓧 × ℝ → ℝ) p ∂D = zeroOneLoss D g := by
    rw [zeroOneLoss_def, integral_indicator (measurableSet_ne_pred hg_m)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hemp_eq : empiricalExpectation S (E.indicator (1 : 𝓧 × ℝ → ℝ)) =
      empiricalZeroOneLoss S g := by
    rw [empiricalExpectation_def, empiricalZeroOneLoss_def, Fintype.card_fin]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [Set.indicator_apply]; simp [E])
  have hbdd : BddAbove ((fun f ↦ |empiricalExpectation S f - ∫ p, f p ∂D|) ''
      indicatorClass (errSets 𝒞)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf_le : ∀ p : 𝓧 × ℝ, |f p| ≤ 1 := abs_le_one_of_mem_indicatorClass hf
    have hemp_le : |empiricalExpectation S f| ≤ 1 := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, f (S i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f (S i)| := mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hf_le (S i)) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := by simp [(Nat.cast_ne_zero.mpr hn.ne')]
    have hint_le : |∫ p, f p ∂D| ≤ 1 := by
      by_cases hi : Integrable f D
      · calc |∫ p, f p ∂D| ≤ ∫ p, |f p| ∂D := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
          _ ≤ ∫ _ : 𝓧 × ℝ, (1 : ℝ) ∂D := integral_mono hi.abs (integrable_const (1 : ℝ)) hf_le
          _ = 1 := by simp
      · rw [integral_undef hi, abs_zero]; exact zero_le_one
    exact (abs_sub _ _).trans (by linarith)
  rw [← hemp_eq, ← hint_eq]
  exact abs_sub_le_empiricalSupDiscrepancy hbdd hE_ind

/-- Sharp non-asymptotic PAC generalization theorem for `fun x ↦ signPred (empiricalMMSE S x)`
(`vc = 0` exact, `1 ≤ vc ≤ n` sharp `(e n / vc)^vc`, and `n < vc`). -/
theorem thm_mmse_pac_sharp {𝓧 : Type*} [MeasurableSpace 𝓧] (D : Measure (𝓧 × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) {n vc : ℕ} (hn : 0 < n)
    {𝒞 : Set (𝓧 → ℝ)} (hcount : 𝒞.Countable) (h𝒞 : ∀ g ∈ 𝒞, IsBoolFunc g ∧ Measurable g)
    (hvc : HasVCDimLe (posSets 𝒞) vc) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S : Fin n → 𝓧 × ℝ |
      (fun x ↦ signPred (empiricalMMSE S x)) ∈ 𝒞 →
        zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x)) ≤
          sInf (zeroOneLoss D '' 𝒞) + mmsePacBound vc n δ} := by
  let Pn : Measure (Fin n → 𝓧 × ℝ) := Measure.pi fun _ : Fin n ↦ D
  by_cases hvc0 : vc = 0
  · subst hvc0
    have hsub : Set.univ ⊆ {S : Fin n → 𝓧 × ℝ | (fun x ↦ signPred (empiricalMMSE S x)) ∈ 𝒞 →
        zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x)) ≤
          sInf (zeroOneLoss D '' 𝒞) + mmsePacBound 0 n δ} := fun S _ hmem ↦ by
      have hconst : ∀ g ∈ 𝒞, g = fun x ↦ signPred (empiricalMMSE S x) := fun g hg ↦ by
        ext x; by_contra hne
        have hĝ_b : IsBoolFunc (fun x ↦ signPred (empiricalMMSE S x)) := isBoolFunc_signPred _
        have hshat : ShattersSet (posSets 𝒞) ({x} : Set 𝓧) := fun T hT ↦ by
          rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
          · rcases isBoolFunc_iff.mp (h𝒞 g hg).1 x with hg1 | hgm1
            · have hĝm1 : signPred (empiricalMMSE S x) = -1 :=
                (isBoolFunc_iff.mp hĝ_b x).resolve_left fun h1 ↦ hne (hg1.trans h1.symm)
              refine ⟨{y | signPred (empiricalMMSE S y) = 1}, mem_posSets_iff.mpr ⟨_, hmem, rfl⟩,
                Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyx, hy1⟩ ↦ ?_⟩
              rw [Set.mem_singleton_iff.mp hyx] at hy1
              simp only [Set.mem_ofPred_eq] at hy1; linarith [hy1, hĝm1]
            · refine ⟨{y | g y = 1}, mem_posSets_iff.mpr ⟨g, hg, rfl⟩,
                Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyx, hy1⟩ ↦ ?_⟩
              rw [Set.mem_singleton_iff.mp hyx] at hy1
              simp only [Set.mem_ofPred_eq] at hy1; linarith [hy1, hgm1]
          · rcases isBoolFunc_iff.mp (h𝒞 g hg).1 x with hg1 | hgm1
            · exact ⟨{y | g y = 1}, mem_posSets_iff.mpr ⟨g, hg, rfl⟩,
                Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hg1)⟩
            · have hĝ1 : signPred (empiricalMMSE S x) = 1 :=
                (isBoolFunc_iff.mp hĝ_b x).resolve_right fun hm1 ↦ hne (hgm1.trans hm1.symm)
              exact ⟨{y | signPred (empiricalMMSE S y) = 1}, mem_posSets_iff.mpr ⟨_, hmem, rfl⟩,
                Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hĝ1)⟩
        exact hvc {x} (Finset.card_singleton x) (by simpa using hshat)
      have himg : zeroOneLoss D '' 𝒞 = {zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x))} := by
        ext r; exact ⟨fun ⟨g, hg, hr⟩ ↦ hr ▸ hconst g hg ▸ rfl,
          fun hr ↦ hr ▸ ⟨_, hmem, rfl⟩⟩
      rw [himg, csInf_singleton, mmsePacBound_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        add_zero]
    have h1 : (1 : ℝ) ≤ Pn.real _ := (probReal_univ (μ := Pn)).symm.le.trans (measureReal_mono hsub)
    linarith
  · have hvc_pos : 1 ≤ vc := Nat.one_le_iff_ne_zero.mpr hvc0
    have herr_vc := hasVCDimLe_errSets_of_posSets (fun g hg ↦ (h𝒞 g hg).1) hvc
    have herr_cnt := countable_errSets hcount
    have herr_m : ∀ E ∈ errSets 𝒞, MeasurableSet E :=
      fun E hE ↦ measurableSet_of_mem_errSets (fun g hg ↦ (h𝒞 g hg).2) hE
    let ε : ℝ := if vc ≤ n then
        2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
          √(2 * Real.log (1 / δ) / n)
      else 2 * √(2 * ((vc : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) +
          √(2 * Real.log (1 / δ) / n)
    have hdisc : 1 - δ ≤ Pn.real {S : Fin n → 𝓧 × ℝ |
        empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S ≤ ε} := by
      by_cases hle : vc ≤ n
      · rw [show ε = _ from ite_eq_left_iff.mpr fun hn' ↦ absurd hle hn']
        exact vc_measureReal_empiricalSupDiscrepancy_exp_bound D hvc_pos hle herr_vc
          herr_cnt herr_m hδ hδ1
      · rw [show ε = _ from ite_eq_right_iff.mpr fun h' ↦ absurd h' hle]
        let t : ℝ := √(Real.log (1 / δ) / (2 * (n : ℝ)))
        have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
        have htail := herr_vc.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le
          D hn herr_cnt herr_m (t := t) (Real.sqrt_nonneg _)
        have hexp_eq : Real.exp (-2 * (n : ℝ) * t ^ 2) = δ := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          have harg : -2 * (n : ℝ) * t ^ 2 = -Real.log (1 / δ) := by
            dsimp [t]; rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp
          rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ), one_div, inv_inv]
        have hcompl : 1 - δ ≤ Pn.real {S : Fin n → 𝓧 × ℝ |
            empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S ≤
              2 * √(2 * ((vc : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t} := by
          have hun : (1 : ℝ) ≤ Pn.real {S : Fin n → 𝓧 × ℝ |
              empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S ≤
                2 * √(2 * ((vc : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t} +
              Pn.real {S : Fin n → 𝓧 × ℝ |
                2 * √(2 * ((vc : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t ≤
                  empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S} :=
            (probReal_univ (μ := Pn)).symm.le.trans ((measureReal_mono fun S _ ↦
              (le_total (empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S)
                _).elim Or.inl Or.inr).trans (measureReal_union_le _ _))
          linarith [htail, hexp_eq]
        refine hcompl.trans (measureReal_mono fun S hS ↦ ?_)
        have ht_le : t ≤ √(2 * Real.log (1 / δ) / n) := Real.sqrt_le_sqrt <| by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n) (by positivity : (0 : ℝ) < n)]
          nlinarith [hlog_nn, (by positivity : (0 : ℝ) < n)]
        change empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S ≤ _ at hS ⊢; linarith
    have hgood := hdisc.trans (measureReal_inter_ae_ge (B := {S | ∀ i, (S i).2 = 1 ∨ (S i).2 = -1})
      (ae_bool_sample D hD n))
    refine hgood.trans (measureReal_mono ?_)
    rintro S ⟨hdisc_S, hS_bool⟩ hmem
    have hbound_eq : mmsePacBound vc n δ = 2 * ε := by
      rw [mmsePacBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hvc0]
      by_cases hle : vc ≤ n <;> simp [ε, hle]
    rw [hbound_eq]
    suffices hle_inf : zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x)) - 2 * ε ≤
        sInf (zeroOneLoss D '' 𝒞) by linarith
    refine le_csInf ⟨_, _, hmem, rfl⟩ ?_
    rintro _ ⟨g, hg_mem, rfl⟩
    have h0 : zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x)) -
        empiricalZeroOneLoss S (fun x ↦ signPred (empiricalMMSE S x)) ≤
        |empiricalZeroOneLoss S (fun x ↦ signPred (empiricalMMSE S x)) -
          zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x))| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h1 := h0.trans (abs_empiricalZeroOneLoss_sub_zeroOneLoss_le D hn S hmem (h𝒞 _ hmem).2)
    have h3 := (le_abs_self _).trans
      (abs_empiricalZeroOneLoss_sub_zeroOneLoss_le D hn S hg_mem (h𝒞 g hg_mem).2)
    have hemp_opt := empiricalZeroOneLoss_signPred_empiricalMMSE_le hn hS_bool g (h𝒞 g hg_mem).1
    have hdisc_ineq : empiricalSupDiscrepancy D (indicatorClass (errSets 𝒞)) S ≤ ε := hdisc_S
    linarith [hdisc_ineq]

/-- Theorem 3 (`main.tex:279-285`): there exists an absolute constant $C > 0$ such that for any
countable measurable concept class $\mathcal{C}$ of VC dimension at most $vc$ ($1 \le vc \le n$)
containing the empirical MMSE sign predictor, with probability at least $1 - \delta$
($0 < \delta \le 1/2$),
$\mathcal{L}_D(\mathrm{sign}(\hat{Y}_{\mathrm{MMSE}})) \le \mathit{opt}_{\mathcal{C}} +
C \sqrt{\frac{vc}{n}\log\frac{n}{\delta\,vc}}$. -/
theorem thm_mmse_pac :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝓧 : Type*} [MeasurableSpace 𝓧] (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D],
        IsBoolLabel D → ∀ {n vc : ℕ}, 1 ≤ vc → vc ≤ n →
        ∀ {𝒞 : Set (𝓧 → ℝ)}, 𝒞.Countable → (∀ g ∈ 𝒞, IsBoolFunc g ∧ Measurable g) →
        HasVCDimLe (posSets 𝒞) vc →
        (∀ S : Fin n → 𝓧 × ℝ, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) →
          (fun x ↦ signPred (empiricalMMSE S x)) ∈ 𝒞) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S : Fin n → 𝓧 × ℝ |
          zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x)) ≤
            sInf (zeroOneLoss D '' 𝒞) + C * √((vc : ℝ) / n * Real.log (n / (δ * vc)))} := by
  refine ⟨13, by norm_num, ?_⟩
  intro 𝓧 _ D _ hD n vc hvc_pos hvc_le 𝒞 hcount h𝒞 hvc hmem δ hδ hδ12
  have hn : 0 < n := hvc_pos.trans hvc_le
  have hsharp := thm_mmse_pac_sharp D hD hn hcount h𝒞 hvc hδ (hδ12.trans (by norm_num))
  have hgood := hsharp.trans (measureReal_inter_ae_ge (B := {S | ∀ i, (S i).2 = 1 ∨ (S i).2 = -1})
    (ae_bool_sample D hD n))
  refine hgood.trans (measureReal_mono ?_)
  rintro S ⟨hS_sharp, hS_bool⟩
  have hbound := hS_sharp (hmem S hS_bool)
  have hvc_r : (1 : ℝ) ≤ vc := by exact_mod_cast hvc_pos
  have hn_r : (0 : ℝ) < n := by exact_mod_cast hn
  have hvc_le_r : (vc : ℝ) ≤ n := by exact_mod_cast hvc_le
  have h_n_div_vc : (1 : ℝ) ≤ n / vc := (one_le_div (by positivity : (0 : ℝ) < vc)).mpr hvc_le_r
  have h_inv_delta : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h_log_delta : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log zero_lt_two h_inv_delta
  have h_log_exp : 1 ≤ 2 * Real.log 2 := by
    have h_e4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) h_e4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  have h_arg_eq : (n : ℝ) / (δ * vc) = (n / vc) * (1 / δ) := by
    field_simp [hδ.ne', (by positivity : (vc : ℝ) ≠ 0)]
  have h_log_split : Real.log ((n : ℝ) / (δ * vc)) = Real.log (n / vc) + Real.log (1 / δ) := by
    rw [h_arg_eq, Real.log_mul (by positivity) (by positivity)]
  have h_log_nvc_nn : 0 ≤ Real.log (n / vc) := Real.log_nonneg h_n_div_vc
  have h_log_delta_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by linarith)
  let L : ℝ := Real.log ((n : ℝ) / (δ * vc))
  have hL_ge : Real.log 2 ≤ L := by dsimp [L]; rw [h_log_split]; linarith
  have hL_nn : 0 ≤ L := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hL_ge
  have h_log_exp_le : Real.log (Real.exp 1 * n / vc) ≤ 2 * L := by
    dsimp [L]
    rw [show Real.exp 1 * n / vc = Real.exp 1 * (n / vc) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, h_log_split]
    linarith
  have hterm1 : 4 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) ≤
      10 * √((vc : ℝ) / n * L) := by
    have hnum : (vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2 ≤ 3 * (vc : ℝ) * L := by
      have h1 := mul_le_mul_of_nonneg_left h_log_exp_le (by positivity : (0 : ℝ) ≤ vc)
      have h2 : Real.log 2 ≤ (vc : ℝ) * L := by nlinarith
      linarith
    have hdiv : 2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n ≤
        (25 / 4 : ℝ) * ((vc : ℝ) / n * L) := by
      have hnn : 0 ≤ (vc : ℝ) / n * L := by positivity
      calc 2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n
          ≤ 2 * (3 * (vc : ℝ) * L) / n := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum zero_le_two) hn_r.le
        _ = 6 * ((vc : ℝ) / n * L) := by ring
        _ ≤ (25 / 4 : ℝ) * ((vc : ℝ) / n * L) := by linarith
    have hsq := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25 / 4),
      show (25 / 4 : ℝ) = (5 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
    linarith
  have hterm2 : 2 * √(2 * Real.log (1 / δ) / n) ≤ 3 * √((vc : ℝ) / n * L) := by
    have hlog1 : Real.log (1 / δ) ≤ (vc : ℝ) * L := by
      have hle : Real.log (1 / δ) ≤ L := by dsimp [L]; rw [h_log_split]; linarith
      nlinarith
    have hdiv : 2 * Real.log (1 / δ) / n ≤ (9 / 4 : ℝ) * ((vc : ℝ) / n * L) := by
      have hnn : 0 ≤ (vc : ℝ) / n * L := by positivity
      calc 2 * Real.log (1 / δ) / n
          ≤ 2 * ((vc : ℝ) * L) / n := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog1 zero_le_two) hn_r.le
        _ = 2 * ((vc : ℝ) / n * L) := by ring
        _ ≤ (9 / 4 : ℝ) * ((vc : ℝ) / n * L) := by linarith
    have hsq := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 4),
      show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
    linarith
  have hpac_eq : mmsePacBound vc n δ =
      4 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) +
        2 * √(2 * Real.log (1 / δ) / n) := by
    rw [mmsePacBound_def, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd hvc_le h]
    ring
  rw [hpac_eq] at hbound
  change zeroOneLoss D (fun x ↦ signPred (empiricalMMSE S x)) ≤
    sInf (zeroOneLoss D '' 𝒞) + 13 * √((vc : ℝ) / n * L)
  linarith

end TheoremThree

end Papers.arxiv_2303_04859

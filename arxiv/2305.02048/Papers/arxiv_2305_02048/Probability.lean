module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Fahlaoui, Hakim Monaim, "General
   One-dimensional Clifford Fourier Transform and Application to Probability Theory",
   arXiv:2305.02048, https://arxiv.org/abs/2305.02048. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02048.ConvolutionUncertainty
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Clifford Fourier Transform in Probability Theory

This module formalizes Section 4 (`Eq. (25)–(41.5)`, Definitions 4.1–4.3, Theorems 4.4–4.5,
Definition 4.6, and Theorem 4.7) of Said Fahlaoui and Hakim Monaim, *General One-dimensional
Clifford Fourier Transform and Application to Probability Theory*, `arXiv:2305.02048`:

* `Papers.«arxiv-2305.02048».IsCliffordPDF` and `Papers.«arxiv-2305.02048».cliffCDF`:
  Definition 4.1 (`Eq. (25)–(27)`), Clifford algebra probability density functions and cumulative
  distribution functions `F_X(x) = ∫_{-∞}^x f_X(t) dt` with `dF_X/dx = f_X`.
* `Papers.«arxiv-2305.02048».cliffMoment` and
  `Papers.«arxiv-2305.02048».cliffModulus_cliffMoment_sq`: Definition 4.2 (`Eq. (34)`, `(28)`),
  the `ℓ`-th moment `m_ℓ = ∫_ℝ x^ℓ f_X(x) dx` and its squared Clifford modulus
  `|m_ℓ|² = ∑ Σ, (m_ℓ)_Σ²`.
* `Papers.«arxiv-2305.02048».cliffCharFun`, `Papers.«arxiv-2305.02048».cliffCharFun_inversion`,
  and `Papers.«arxiv-2305.02048».cft1D_cliffCDF`: Definition 4.3 (`Eq. (29)–(30)`) and the CDF
  Fourier identity `ℱ^μ(F_X)(t) = t⁻¹ φ_X(t) μ` (`Eq. (31)`).
* `Papers.«arxiv-2305.02048».charFun_parseval_conv`: Theorem 4.4 (`Eq. (32)–(33)`), the
  Parseval–convolution identity for Clifford characteristic functions.
* `Papers.«arxiv-2305.02048».iteratedDeriv_cliffCharFun` and
  `Papers.«arxiv-2305.02048».cliffMoment_eq_iteratedDeriv_cliffCharFun`: Theorem 4.5
  (`Eq. (35)–(39)`), `d^ℓ/dt^ℓ φ_X(t) = (∫_ℝ x^ℓ f_X(x) e^{μ t x} dx) μ^ℓ` and moment extraction
  `m_ℓ = (d^ℓ/dt^ℓ φ_X(0)) (-μ)^ℓ`.
* `Papers.«arxiv-2305.02048».cliffVariance` and
  `Papers.«arxiv-2305.02048».cliffVariance_eq_charFun_deriv`: Definition 4.6 (`Eq. (40)–(41)`),
  Clifford variance `σ² = m_2 - m_1²`.
* `Papers.«arxiv-2305.02048».real_heisenberg_uncertainty`,
  `Papers.«arxiv-2305.02048».clifford_fisher_second_moment_uncertainty`, and
  `Papers.«arxiv-2305.02048».clifford_spectral_uncertainty_repaired`: Theorem 4.7 (`Eq. (41.1)`),
  the componentwise Fisher/Heisenberg uncertainty inequalities (both the exact Cramér–Rao
  formulation and the repaired spectral bound; see `Papers/arxiv-2305.02048/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

private noncomputable def cliffCoordCLMP {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private theorem cliffCoordCLMP_apply {p q : ℕ} (s : Finset (Fin (p + q)))
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoordCLMP s x = cliffCoord p q x s := rfl

private noncomputable def algebraMapCLMP (p q : ℕ) :
    ℝ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (Algebra.linearMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))).toContinuousLinearMap

private noncomputable def mulLeftCLMP {p q : ℕ}
    (y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulLeft ℝ y).toContinuousLinearMap

private noncomputable def mulRightCLMP {p q : ℕ}
    (y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulRight ℝ y).toContinuousLinearMap

@[simp] private lemma mulLeftCLMP_apply {p q : ℕ}
    (y x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulLeftCLMP y x = y * x := rfl

@[simp] private lemma mulRightCLMP_apply {p q : ℕ}
    (y x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulRightCLMP y x = x * y := rfl

private theorem norm_cexpMu_bound {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, ‖cexpMu μ θ‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_cliffModulus p q
  refine ⟨C * (1 + cliffModulus p q μ),
    mul_pos hC0 (add_pos_of_pos_of_nonneg zero_lt_one (cliffModulus_nonneg p q μ)), fun θ ↦ ?_⟩
  have h3 : cliffModulus p q (cexpMu μ θ) ≤ 1 + cliffModulus p q μ := by
    calc
      cliffModulus p q (cexpMu μ θ)
        ≤ |Real.cos θ| + |Real.sin θ| * cliffModulus p q μ := cliffModulus_cexpMu_le p q μ θ
      _ ≤ 1 + 1 * cliffModulus p q μ :=
            add_le_add (Real.abs_cos_le_one _)
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (cliffModulus_nonneg p q μ))
      _ = 1 + cliffModulus p q μ := by ring
  exact le_trans (hC _) (mul_le_mul_of_nonneg_left h3 (le_of_lt hC0))

private theorem integrable_finset_sumP {ι M : Type*} [NormedAddCommGroup M]
    (s : Finset ι) (g : ι → ℝ → M) (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i)) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.integrable_zero ℝ M MeasureTheory.volume
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sumP {ι M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (s : Finset ι) (g : ι → ℝ → M) (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x : ℝ, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have ha_int := hg a (Finset.mem_insert_self a S)
      have hS_int : ∀ i ∈ S, MeasureTheory.Integrable (g i) :=
        fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int (integrable_finset_sumP S g hS_int), ih hS_int]

private theorem integrable_cliff_iff_coordP {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} :
    MeasureTheory.Integrable f ↔
      ∀ s : Finset (Fin (p + q)), MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) := by
  refine ⟨fun hf s ↦ (cliffCoordCLMP s).integrable_comp hf, fun hs ↦ ?_⟩
  have hsum : MeasureTheory.Integrable
      (fun x ↦ ∑ s : Finset (Fin (p + q)), cliffCoord p q (f x) s • blade p q s) :=
    integrable_finset_sumP Finset.univ _ fun s _ ↦ (hs s).smul_const (blade p q s)
  exact hsum.congr (Filter.Eventually.of_forall fun x ↦ sum_cliffCoord_smul_blade p q (f x))

/-! ### Definition 4.1: Clifford Probability Density and Cumulative Distribution Functions -/

/-- A `Cℓ(p, q)`-valued function `f` is a Clifford algebra probability density function if every
blade coordinate `(f)_Σ : ℝ → ℝ` is a real probability density function on `ℝ`, i.e.,
integrable, nonneg everywhere, and integrates to `1` (Definition 4.1, Eq. (25)). -/
def IsCliffordPDF (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) : Prop :=
  ∀ s : Finset (Fin (p + q)),
    MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) ∧
    (∫ x : ℝ, cliffCoord p q (f x) s) = 1 ∧
    ∀ x : ℝ, 0 ≤ cliffCoord p q (f x) s

/-- Characterizing lemma for `IsCliffordPDF`. -/
@[simp] theorem isCliffordPDF_iff (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    IsCliffordPDF p q f ↔
      ∀ s : Finset (Fin (p + q)),
        MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) ∧
        (∫ x : ℝ, cliffCoord p q (f x) s) = 1 ∧
        ∀ x : ℝ, 0 ≤ cliffCoord p q (f x) s := Iff.rfl

/-- Every Clifford algebra PDF is Bochner integrable on `ℝ`. -/
theorem IsCliffordPDF.integrable {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) :
    MeasureTheory.Integrable f :=
  integrable_cliff_iff_coordP.mpr fun s ↦ (hf s).1

/-- The total integral of a Clifford algebra PDF equals the sum of all basis blades
`∑ Σ, e_Σ` (Eq. (25)). -/
theorem IsCliffordPDF.integral_eq_sum_blade {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) :
    (∫ x : ℝ, f x) = ∑ s : Finset (Fin (p + q)), blade p q s := by
  have hpoint : f = fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
      cliffCoord p q (f x) s • blade p q s := by
    ext x
    exact (sum_cliffCoord_smul_blade p q (f x)).symm
  rw [hpoint, integral_finset_sumP Finset.univ _ fun s _ ↦ (hf s).1.smul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_const, (hf s).2.1, one_smul]

/-- The Clifford algebra cumulative distribution function associated to a density `f`:
`F_X(x) = ∫_{-∞}^x f_X(t) dt` (Definition 4.1, Eq. (26)–(27)). -/
@[expose] noncomputable def cliffCDF (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (x : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∫ t in Set.Iic x, f t

/-- Unfolding lemma for `cliffCDF`. -/
theorem cliffCDF_def (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (x : ℝ) :
    cliffCDF p q f x = ∫ t in Set.Iic x, f t := rfl

/-- Blade expansion of the Clifford CDF `F_X(x) = ∑ Σ, (∫_{-∞}^x (f_X)_Σ(t) dt) e_Σ`. -/
theorem cliffCDF_eq_sum_blade {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (x : ℝ) :
    cliffCDF p q f x =
      ∑ s : Finset (Fin (p + q)),
        (∫ t in Set.Iic x, cliffCoord p q (f t) s) • blade p q s := by
  conv_lhs => rw [← sum_cliffCoord_smul_blade p q (cliffCDF p q f x)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [cliffCDF_def]
  simp_rw [← cliffCoordCLMP_apply s]
  exact ((cliffCoordCLMP s).integral_comp_comm hf.integrableOn).symm

/-- Fundamental theorem of calculus for the Clifford CDF: `d/dx F_X(x) = f_X(x)` at every point
of continuity of `f_X` (Definition 4.1, Eq. (26)). -/
theorem hasDerivAt_cliffCDF {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) {x : ℝ} (hcont : ContinuousAt f x) :
    HasDerivAt (cliffCDF p q f) (f x) x := by
  have hdisj : ∀ a b : ℝ, Disjoint (Set.Iic a) (Set.Ioc a b) := fun a b ↦
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
  have hsplit : cliffCDF p q f =
      fun y : ℝ ↦ (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t := by
    ext y
    rw [cliffCDF_def]
    rcases le_total 0 y with hy | hy
    · have hunion : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 y :=
        (Set.Iic_union_Ioc_eq_Iic hy).symm
      rw [hunion,
        MeasureTheory.setIntegral_union (hdisj 0 y) measurableSet_Ioc
          hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_le hy]
    · have hunion : Set.Iic (0 : ℝ) = Set.Iic y ∪ Set.Ioc y 0 :=
        (Set.Iic_union_Ioc_eq_Iic hy).symm
      rw [hunion,
        MeasureTheory.setIntegral_union (hdisj y 0) measurableSet_Ioc
          hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_ge hy]
      abel
  rw [hsplit]
  exact (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (a := 0) (b := x))
    (hf.aestronglyMeasurable.stronglyMeasurableAtFilter) hcont).const_add _

/-- Derivative form of Eq. (26): `deriv (cliffCDF p q f) x = f x`. -/
theorem deriv_cliffCDF {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) {x : ℝ} (hcont : ContinuousAt f x) :
    deriv (cliffCDF p q f) x = f x :=
  (hasDerivAt_cliffCDF hf hcont).deriv

/-- Upper limit of the Clifford CDF: `lim_{x → +∞} F_X(x) = ∑ Σ, e_Σ` for any Clifford PDF. -/
theorem tendsto_cliffCDF_atTop {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) :
    Filter.Tendsto (cliffCDF p q f) Filter.atTop
      (nhds (∑ s : Finset (Fin (p + q)), blade p q s)) := by
  have hlim : Filter.Tendsto (fun y : ℝ ↦ ∫ t in Set.Ioi y, f t) Filter.atTop (nhds 0) := by
    have := hf.integrable
    exact MeasureTheory.tendsto_integral_Ioi_zero Filter.tendsto_id
  have hsplit : cliffCDF p q f =
      fun y : ℝ ↦ (∫ t : ℝ, f t) - ∫ t in Set.Ioi y, f t := by
    ext y
    rw [cliffCDF_def,
      ← intervalIntegral.integral_Iic_add_Ioi hf.integrable.integrableOn hf.integrable.integrableOn]
    abel
  rw [hsplit, ← hf.integral_eq_sum_blade]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim

/-- Lower limit of the Clifford CDF: `lim_{x → -∞} F_X(x) = 0`. -/
theorem tendsto_cliffCDF_atBot {p q : ℕ}
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    Filter.Tendsto (cliffCDF p q f) Filter.atBot (nhds 0) :=
  MeasureTheory.tendsto_integral_Iic_zero Filter.tendsto_id

/-- Monotonicity of each blade coordinate of the Clifford CDF (`P(X ≤ x)_Σ ≤ P(X ≤ y)_Σ`). -/
theorem cliffCDF_coord_mono {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) (s : Finset (Fin (p + q))) {x y : ℝ} (hxy : x ≤ y) :
    cliffCoord p q (cliffCDF p q f x) s ≤ cliffCoord p q (cliffCDF p q f y) s := by
  rw [cliffCDF_def, cliffCDF_def]
  simp_rw [← cliffCoordCLMP_apply s]
  rw [← (cliffCoordCLMP s).integral_comp_comm hf.integrable.integrableOn,
    ← (cliffCoordCLMP s).integral_comp_comm hf.integrable.integrableOn]
  exact MeasureTheory.setIntegral_mono_set (hf s).1.integrableOn
    (Filter.Eventually.of_forall fun t ↦ (hf s).2.2 t)
    (Filter.Eventually.of_forall fun t ht ↦ le_trans ht hxy)

/-! ### Definition 4.2: Moments in the Clifford Algebra Framework -/

/-- The `ℓ`-th moment of a real random variable with Clifford algebra density `f_X`:
`m_ℓ = E[X^ℓ] = ∫_ℝ x^ℓ f_X(x) dx` (Definition 4.2, Eq. (34)). -/
@[expose] noncomputable def cliffMoment (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (l : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∫ x : ℝ, (x ^ l) • f x

/-- Unfolding lemma for `cliffMoment`. -/
theorem cliffMoment_def (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (l : ℕ) :
    cliffMoment p q f l = ∫ x : ℝ, (x ^ l) • f x := rfl

/-- Zeroth moment of a Clifford PDF: `m_0 = ∑ Σ, e_Σ`. -/
theorem cliffMoment_zero_of_isCliffordPDF {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) :
    cliffMoment p q f 0 = ∑ s : Finset (Fin (p + q)), blade p q s := by
  simp [cliffMoment_def, hf.integral_eq_sum_blade]

/-- Blade expansion of the `ℓ`-th Clifford moment:
`m_ℓ = ∑ Σ, (∫_ℝ x^ℓ (f_X)_Σ(x) dx) e_Σ` (Definition 4.2). -/
theorem cliffMoment_eq_sum_blade {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {l : ℕ}
    (hf : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ l) • f x)) :
    cliffMoment p q f l =
      ∑ s : Finset (Fin (p + q)),
        (∫ x : ℝ, x ^ l * cliffCoord p q (f x) s) • blade p q s := by
  have hpoint : (fun x : ℝ ↦ (x ^ l) • f x) =
      fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        (x ^ l * cliffCoord p q (f x) s) • blade p q s := by
    ext x
    conv_lhs => rw [← sum_cliffCoord_smul_blade p q (f x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]
  rw [cliffMoment_def, hpoint,
    integral_finset_sumP Finset.univ _ fun s _ ↦
      ((integrable_cliff_iff_coordP.mp hf s).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only
          rw [cliffCoord_smul])).smul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_const]

/-- Squared Clifford modulus of the `ℓ`-th moment:
`|m_ℓ|² = ∑ Σ, (m_ℓ)_Σ²` (Definition 4.2, Eq. (28)). -/
theorem cliffModulus_cliffMoment_sq {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {l : ℕ}
    (hf : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ l) • f x)) :
    cliffModulus p q (cliffMoment p q f l) ^ 2 =
      ∑ s : Finset (Fin (p + q)), (∫ x : ℝ, x ^ l * cliffCoord p q (f x) s) ^ 2 := by
  rw [cliffModulus_sq, cliffMoment_eq_sum_blade hf]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← cliffCoordCLMP_apply s, map_sum]
  have hsingle : ∀ s' : Finset (Fin (p + q)),
      (cliffCoordCLMP (p := p) (q := q) s)
        ((∫ x : ℝ, x ^ l * cliffCoord p q (f x) s') • blade p q s') =
        if s' = s then ∫ x : ℝ, x ^ l * cliffCoord p q (f x) s' else 0 := by
    intro s'
    rw [cliffCoordCLMP_apply, cliffCoord_smul, cliffCoord_blade]
    split_ifs <;> ring
  simp [hsingle]

/-! ### Definition 4.3 & Eq. (31): Clifford Characteristic Function and CDF Transform -/

/-- The Clifford algebra characteristic function of a real random variable with PDF `f_X`:
`φ_X(t) = E[e^{μ t X}] = ∫_ℝ f_X(x) e^{μ t x} dx = ℱ^μ(f_X)(t)` (Definition 4.3, Eq. (29)). -/
@[expose] noncomputable def cliffCharFun {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (t : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  cft1D μ f t

/-- Unfolding lemma for `cliffCharFun`. -/
theorem cliffCharFun_def {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (t : ℝ) :
    cliffCharFun μ f t = cft1D μ f t := rfl

/-- Integral representation of the Clifford characteristic function (Eq. (29)). -/
theorem cliffCharFun_eq_integral {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (t : ℝ) :
    cliffCharFun μ f t = ∫ x : ℝ, f x * cexpMu μ (x * t) := rfl

/-- Blade expansion of the Clifford characteristic function:
`φ_X(t) = ∑ Σ, e_Σ ℱ^μ((f_X)_Σ)(t)` (Definition 4.3). -/
theorem cliffCharFun_eq_sum_blade {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (t : ℝ) :
    cliffCharFun μ f t =
      ∑ s : Finset (Fin (p + q)),
        blade p q s *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f x) s)) t :=
  cft1D_eq_sum_blade μ hf t

/-- Evaluation of the Clifford characteristic function at `t = 0`: `φ_X(0) = ∑ Σ, e_Σ`. -/
theorem cliffCharFun_zero_of_isCliffordPDF {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) :
    cliffCharFun μ f 0 = ∑ s : Finset (Fin (p + q)), blade p q s := by
  simp [cliffCharFun_eq_integral, cexpMu_zero, hf.integral_eq_sum_blade]

/-- Inversion formula recovering the Clifford PDF from its characteristic function
`f_X(x) = (2π)⁻¹ ℱ^{-μ}(φ_X)(x)` (Definition 4.3, Eq. (30); see `Papers/arxiv-2305.02048/README.md`,
`## Formalization Notes` for the `1/(2π)` normalization factor). -/
theorem cliffCharFun_inversion {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf1 : MeasureTheory.Integrable f)
    (hφ : MeasureTheory.Integrable (cliffCharFun μ f))
    {x : ℝ} (hcont : ContinuousAt f x) :
    (2 * Real.pi)⁻¹ • cft1D (-μ) (cliffCharFun μ f) x = f x := by
  have heq : cft1D (-μ) (cliffCharFun μ f) x =
      ∫ ξ : ℝ, cft1D μ f ξ * cexpMu μ (-(ξ * x)) := by
    rw [cft1D_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [cliffCharFun_def]
    congr 1
    simp [cexpMu_def, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg]
  rw [heq]
  exact (cft1D_inversion hμ hf1 hφ hcont).symm

/-- Fourier transform of the Clifford CDF in terms of the characteristic function for `t ≠ 0`:
`ℱ^μ(F_X)(t) = t⁻¹ • (φ_X(t) * μ)` (Eq. (31)). -/
theorem cft1D_cliffCDF {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_cont : Continuous f) (hf1 : MeasureTheory.Integrable f)
    (hF1 : MeasureTheory.Integrable (cliffCDF p q f)) {t : ℝ} (ht : t ≠ 0) :
    cft1D μ (cliffCDF p q f) t = (t⁻¹ : ℝ) • (cliffCharFun μ f t * μ) := by
  have hF_diff : Differentiable ℝ (cliffCDF p q f) :=
    fun x ↦ (hasDerivAt_cliffCDF hf1 (hf_cont.continuousAt)).differentiableAt
  have hF_deriv : deriv (cliffCDF p q f) = f := by
    ext x
    exact deriv_cliffCDF hf1 (hf_cont.continuousAt)
  have hder := cft1D_deriv hμ hF_diff hF1 (by rw [hF_deriv]; exact hf1) t
  rw [hF_deriv] at hder
  have hmul := congrArg (fun z ↦ (t⁻¹ : ℝ) • (z * μ)) hder
  rw [cliffCharFun_def, hmul, mul_assoc, neg_mul, smul_mul_assoc, hμ, smul_neg, neg_neg,
    ← mul_smul_comm, smul_smul, inv_mul_cancel₀ ht, one_smul, mul_one]

/-! ### Theorem 4.4: Parseval–Convolution Relation for Characteristic Functions -/

private noncomputable def complexLiftMuCLMP {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ℂ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (complexLiftMu μ).toContinuousLinearMap

private theorem cft1D_real_parseval_conv_aux {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {A B : ℝ → ℝ} (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) (y : ℝ) :
    (∫ t : ℝ,
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t) *
        cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) t *
        cexpMu μ (-(t * y))) =
    ∫ x : ℝ,
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x) *
        cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t))
          (x - y) := by
  let G : ℝ → ℝ → ℂ := fun x t ↦
    ((A x * B t : ℝ) : ℂ) * Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I)
  let F : ℝ × ℝ → ℂ := Function.uncurry G
  have hF_int : MeasureTheory.Integrable F (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine (hA.norm.mul_prod hB.norm).mono' ?_ ?_
    · have hcont : Continuous (fun z : ℝ × ℝ ↦
          Complex.exp (((z.2 * (z.1 - y) : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact (hA.mul_prod hB).ofReal.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      change ‖G z.1 z.2‖ ≤ ‖A z.1‖ * ‖B z.2‖
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul]
      simp
  obtain ⟨K, _, hK⟩ := norm_cexpMu_bound μ
  have hA_int : MeasureTheory.Integrable
      (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) :=
    (algebraMapCLMP p q).integrable_comp hA
  have hB_int : MeasureTheory.Integrable
      (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t)) :=
    (algebraMapCLMP p q).integrable_comp hB
  have hcexp_int : ∀ (g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q))
      (hg : MeasureTheory.Integrable g) (ξ : ℝ),
      MeasureTheory.Integrable (fun u ↦ g u * cexpMu μ (u * ξ)) := by
    intro g hg ξ
    refine (hg.norm.const_mul K).mono' ?_ ?_
    · have hcont : Continuous (fun u : ℝ ↦ cexpMu μ (u * ξ)) := by
        simp only [cexpMu_def]
        fun_prop
      exact hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      calc
        ‖g u * cexpMu μ (u * ξ)‖ ≤ ‖g u‖ * ‖cexpMu μ (u * ξ)‖ := norm_mul_le _ _
        _ ≤ ‖g u‖ * K := mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
        _ = K * ‖g u‖ := by ring
  have hF_swap := MeasureTheory.integral_integral_swap hF_int
  have hF_t : ∀ t : ℝ, MeasureTheory.Integrable (fun x : ℝ ↦ G x t) := by
    intro t
    refine (hA.norm.const_mul |B t|).mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact ((hA.mul_const (B t)).ofReal).aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, Real.norm_eq_abs, mul_comm]
  have hF_x : ∀ x : ℝ, MeasureTheory.Integrable (fun t : ℝ ↦ G x t) := by
    intro x
    refine (hB.norm.const_mul |A x|).mono' ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦
          Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact ((hB.const_mul (A x)).ofReal).aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, Real.norm_eq_abs]
  have hGt_int : MeasureTheory.Integrable (fun t : ℝ ↦ ∫ x : ℝ, G x t) :=
    hF_int.integral_prod_right
  have hGx_int : MeasureTheory.Integrable (fun x : ℝ ↦ ∫ t : ℝ, G x t) :=
    hF_int.integral_prod_left
  have hlhs :
      (∫ t : ℝ,
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t) *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) t *
          cexpMu μ (-(t * y))) =
      complexLiftMu μ (∫ t : ℝ, ∫ x : ℝ, G x t) := by
    change _ = (complexLiftMuCLMP μ) (∫ t : ℝ, ∫ x : ℝ, G x t)
    rw [← (complexLiftMuCLMP μ).integral_comp_comm hGt_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [cft1D_def, ← (complexLiftMuCLMP μ).integral_comp_comm (hF_t t),
      ← mulLeftCLMP_apply (algebraMap ℝ _ (B t)),
      ← (mulLeftCLMP (algebraMap ℝ _ (B t))).integral_comp_comm (hcexp_int _ hA_int t),
      ← mulRightCLMP_apply (cexpMu μ (-(t * y))),
      ← (mulRightCLMP (cexpMu μ (-(t * y)))).integral_comp_comm
        ((mulLeftCLMP _).integrable_comp (hcexp_int _ hA_int t))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change algebraMap ℝ _ (B t) * (algebraMap ℝ _ (A x) * cexpMu μ (x * t)) *
        cexpMu μ (-(t * y)) =
      complexLiftMu μ (G x t)
    have hexp :
        Complex.exp (((t * (x - y) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(t * y) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only [G]
    rw [hexp, Complex.ofReal_mul, ← mul_assoc,
      complexLiftMu_mul hμ, complexLiftMu_mul hμ, complexLiftMu_mul hμ,
      complexLiftMu_cexp_I_mul, complexLiftMu_cexp_I_mul]
    have hlift_r : ∀ r : ℝ,
        complexLiftMu μ (r : ℂ) =
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r := by
      intro r
      simp [complexLiftMu_apply]
    rw [hlift_r (A x), hlift_r (B t),
      ← map_mul (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))),
      ← map_mul (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))),
      mul_comm (B t) (A x)]
    exact mul_assoc _ _ _
  have hrhs :
      (∫ x : ℝ,
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x) *
          cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t))
            (x - y)) =
      complexLiftMu μ (∫ x : ℝ, ∫ t : ℝ, G x t) := by
    change _ = (complexLiftMuCLMP μ) (∫ x : ℝ, ∫ t : ℝ, G x t)
    rw [← (complexLiftMuCLMP μ).integral_comp_comm hGx_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [cft1D_def, ← (complexLiftMuCLMP μ).integral_comp_comm (hF_x x),
      ← mulLeftCLMP_apply (algebraMap ℝ _ (A x)),
      ← (mulLeftCLMP (algebraMap ℝ _ (A x))).integral_comp_comm (hcexp_int _ hB_int (x - y))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change algebraMap ℝ _ (A x) * (algebraMap ℝ _ (B t) * cexpMu μ (t * (x - y))) =
      complexLiftMu μ (G x t)
    dsimp only [G]
    rw [Complex.ofReal_mul, complexLiftMu_mul hμ, complexLiftMu_mul hμ,
      complexLiftMu_cexp_I_mul]
    have hlift_r : ∀ r : ℝ,
        complexLiftMu μ (r : ℂ) =
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r := by
      intro r
      simp [complexLiftMu_apply]
    rw [hlift_r (A x), hlift_r (B t), mul_assoc]
  rw [hlhs, hrhs, hF_swap]

private theorem norm_cft1D_real_le {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {A : ℝ → ℝ} (hA : MeasureTheory.Integrable A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) t‖ ≤
        M := by
  obtain ⟨K, hK0, hK⟩ := norm_cexpMu_bound μ
  set N1 : ℝ := ‖(1 : CliffordAlgebra (TauCeti.realCliffordForm p q))‖
  have hN1 : 0 ≤ N1 := norm_nonneg _
  refine ⟨K * N1 * ∫ x : ℝ, |A x|,
    mul_nonneg (mul_nonneg (le_of_lt hK0) hN1) (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _),
    fun t ↦ ?_⟩
  calc
    ‖cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) t‖
      ≤ ∫ x : ℝ, ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x) *
          cexpMu μ (x * t)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (K * N1) * |A x| := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
            (hA.norm.const_mul (K * N1)) (Filter.Eventually.of_forall fun x ↦ ?_)
          have halg : ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)‖ ≤
              N1 * |A x| := by
            rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, mul_comm]
          calc
            ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x) *
                cexpMu μ (x * t)‖
              ≤ ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)‖ *
                  ‖cexpMu μ (x * t)‖ := norm_mul_le _ _
            _ ≤ (N1 * |A x|) * K :=
                  mul_le_mul halg (hK _) (norm_nonneg _) (mul_nonneg hN1 (abs_nonneg _))
            _ = (K * N1) * |A x| := by ring
    _ = K * N1 * ∫ x : ℝ, |A x| := by
          rw [MeasureTheory.integral_const_mul, mul_assoc]

private theorem integrable_parseval_conv_lhs_term {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {A B : ℝ → ℝ} (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) (y : ℝ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t) *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) t *
          cexpMu μ (-(t * y))) := by
  obtain ⟨K, hK0, hK⟩ := norm_cexpMu_bound μ
  obtain ⟨M₁, _, hbound₁⟩ := norm_cft1D_real_le μ hA
  set N1 : ℝ := ‖(1 : CliffordAlgebra (TauCeti.realCliffordForm p q))‖
  have hint2 : MeasureTheory.Integrable
      (fun t : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t)) :=
    (algebraMapCLMP p q).integrable_comp hB
  refine (hB.norm.const_mul (N1 * M₁ * K)).mono' ?_ ?_
  · have hcont_phi : Continuous
        (cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x))) :=
      continuous_cft1D μ ((algebraMapCLMP p q).integrable_comp hA)
    have hcont_exp : Continuous (fun t : ℝ ↦ cexpMu μ (-(t * y))) := by
      simp only [cexpMu_def]
      fun_prop
    exact (hint2.aestronglyMeasurable.mul hcont_phi.aestronglyMeasurable).mul
      hcont_exp.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have halg : ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t)‖ ≤
        N1 * |B t| := by
      rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, mul_comm]
    calc
      ‖algebraMap ℝ _ (B t) * cft1D μ _ t * cexpMu μ (-(t * y))‖
        ≤ ‖algebraMap ℝ _ (B t) * cft1D μ _ t‖ * ‖cexpMu μ (-(t * y))‖ := norm_mul_le _ _
      _ ≤ (‖algebraMap ℝ _ (B t)‖ * ‖cft1D μ _ t‖) * K :=
            mul_le_mul (norm_mul_le _ _) (hK _) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ((N1 * |B t|) * M₁) * K :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul halg (hbound₁ t) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (abs_nonneg _))) (le_of_lt hK0)
      _ = (N1 * M₁ * K) * ‖B t‖ := by
            rw [Real.norm_eq_abs]
            ring

private theorem integrable_parseval_conv_rhs_term {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {A B : ℝ → ℝ} (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B) (y : ℝ) :
    MeasureTheory.Integrable
      (fun x : ℝ ↦
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x) *
          cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t))
            (x - y)) := by
  obtain ⟨M₂, _, hbound₂⟩ := norm_cft1D_real_le μ hB
  set N1 : ℝ := ‖(1 : CliffordAlgebra (TauCeti.realCliffordForm p q))‖
  have hint1 : MeasureTheory.Integrable
      (fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)) :=
    (algebraMapCLMP p q).integrable_comp hA
  refine (hA.norm.const_mul (N1 * M₂)).mono' ?_ ?_
  · have hcont_g : Continuous
        (cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t))) :=
      continuous_cft1D μ ((algebraMapCLMP p q).integrable_comp hB)
    have hcont2 : Continuous (fun x : ℝ ↦
        cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (B t))
          (x - y)) :=
      hcont_g.comp (continuous_id.sub continuous_const)
    exact hint1.aestronglyMeasurable.mul hcont2.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have halg : ‖algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (A x)‖ ≤
        N1 * |A x| := by
      rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, mul_comm]
    calc
      ‖algebraMap ℝ _ (A x) * cft1D μ _ (x - y)‖
        ≤ ‖algebraMap ℝ _ (A x)‖ * ‖cft1D μ _ (x - y)‖ := norm_mul_le _ _
      _ ≤ (N1 * |A x|) * M₂ :=
            mul_le_mul halg (hbound₂ (x - y)) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      _ = (N1 * M₂) * ‖A x‖ := by
            rw [Real.norm_eq_abs]
            ring

/-- Parseval–convolution relation for Clifford characteristic functions (Theorem 4.4,
Eq. (32)–(33)):
`∫_ℝ g_X(t) φ_X(t) e^{-μ t y} dt = ∑ Σ, e_Σ (f_X * (ψ_X)^◇_Σ)(y)`
where `(ψ_X)^◇_Σ(u) = (ψ_X)_Σ(-u) = ℱ^μ((g_X)_Σ)(-u)`. -/
theorem charFun_parseval_conv {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (y : ℝ) :
    (∫ t : ℝ, g t * cliffCharFun μ f t * cexpMu μ (-(t * y))) =
      ∑ s : Finset (Fin (p + q)),
        blade p q s *
          cliffConv f (fun u ↦
            cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (g t) s)) (-u)) y := by
  have hfs : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) :=
    integrable_cliff_iff_coordP.mp hf
  have hgs : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun t ↦ cliffCoord p q (g t) s) :=
    integrable_cliff_iff_coordP.mp hg
  have hterm_lhs_int : ∀ s₂ s₁ : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun t : ℝ ↦
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (cliffCoord p q (g t) s₂) *
            cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (f x) s₁)) t *
            cexpMu μ (-(t * y))) :=
    fun s₂ s₁ ↦ integrable_parseval_conv_lhs_term μ (hfs s₁) (hgs s₂) y
  have hpoint_lhs :
      (fun t : ℝ ↦ g t * cliffCharFun μ f t * cexpMu μ (-(t * y))) =
      fun t : ℝ ↦ ∑ s₂ : Finset (Fin (p + q)), ∑ s₁ : Finset (Fin (p + q)),
        mulLeftCLMP (blade p q s₂ * blade p q s₁)
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (cliffCoord p q (g t) s₂) *
            cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (f x) s₁)) t *
            cexpMu μ (-(t * y))) := by
    ext t
    rw [cliffCharFun_def, cft1D_eq_sum_blade μ hf t]
    conv_lhs => rw [← sum_cliffCoord_smul_blade p q (g t)]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    set r2 := algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
      (cliffCoord p q (g t) s₂)
    set Φ1 := cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
      (cliffCoord p q (f x) s₁)) t
    set E0 := cexpMu μ (-(t * y))
    rw [Algebra.smul_def, mulLeftCLMP_apply]
    calc
      (r2 * blade p q s₂) * (blade p q s₁ * Φ1) * E0
        = (r2 * (blade p q s₂ * blade p q s₁)) * Φ1 * E0 := by simp only [mul_assoc]
      _ = ((blade p q s₂ * blade p q s₁) * r2) * Φ1 * E0 := by rw [Algebra.commutes]
      _ = (blade p q s₂ * blade p q s₁) * (r2 * Φ1 * E0) := by simp only [mul_assoc]
  rw [hpoint_lhs,
    integral_finset_sumP Finset.univ _ fun s₂ _ ↦
      integrable_finset_sumP Finset.univ _ fun s₁ _ ↦
        (mulLeftCLMP (blade p q s₂ * blade p q s₁)).integrable_comp (hterm_lhs_int s₂ s₁)]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [integral_finset_sumP Finset.univ _ fun s₁ _ ↦
    (mulLeftCLMP (blade p q s₂ * blade p q s₁)).integrable_comp (hterm_lhs_int s₂ s₁)]
  have hterm_rhs_int : ∀ s₁ : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun x : ℝ ↦
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (cliffCoord p q (f x) s₁) *
            cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (g t) s₂)) (x - y)) :=
    fun s₁ ↦ integrable_parseval_conv_rhs_term μ (hfs s₁) (hgs s₂) y
  have hinner_eq :
      (∑ s₁ : Finset (Fin (p + q)),
        ∫ t : ℝ, mulLeftCLMP (blade p q s₂ * blade p q s₁)
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (cliffCoord p q (g t) s₂) *
            cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (f x) s₁)) t *
            cexpMu μ (-(t * y)))) =
      blade p q s₂ *
        ∑ s₁ : Finset (Fin (p + q)),
          blade p q s₁ *
            ∫ x : ℝ, algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (f x) s₁) *
              cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
                (cliffCoord p q (g t) s₂)) (x - y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [(mulLeftCLMP (blade p q s₂ * blade p q s₁)).integral_comp_comm (hterm_lhs_int s₂ s₁),
      mulLeftCLMP_apply, mul_assoc, cft1D_real_parseval_conv_aux hμ (hfs s₁) (hgs s₂) y]
  rw [hinner_eq]
  congr 1
  have hpoint_rhs :
      (fun x : ℝ ↦ ∑ s₁ : Finset (Fin (p + q)),
        mulLeftCLMP (blade p q s₁)
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (cliffCoord p q (f x) s₁) *
            cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
              (cliffCoord p q (g t) s₂)) (x - y))) =
      fun x : ℝ ↦ f x *
        cft1D μ (fun t ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (cliffCoord p q (g t) s₂)) (-(y - x)) := by
    ext x
    rw [neg_sub]
    conv_rhs => rw [← sum_cliffCoord_smul_blade p q (f x)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [mulLeftCLMP_apply, Algebra.smul_def, ← mul_assoc, Algebra.commutes]
  rw [cliffConv_def, ← hpoint_rhs,
    integral_finset_sumP Finset.univ _ fun s₁ _ ↦
      (mulLeftCLMP (blade p q s₁)).integrable_comp (hterm_rhs_int s₁)]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [(mulLeftCLMP (blade p q s₁)).integral_comp_comm (hterm_rhs_int s₁), mulLeftCLMP_apply]

/-! ### Theorem 4.5: Derivatives of Characteristic Functions and Moment Extraction -/

private theorem hasDerivAt_integral_pow_smul_cexpMu {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {k : ℕ}
    (hk0 : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x))
    (hk1 : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ (k + 1)) • f x)) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x : ℝ, (x ^ k) • (f x * cexpMu μ (x * t)))
      ((∫ x : ℝ, (x ^ (k + 1)) • (f x * cexpMu μ (x * t₀))) * μ) t₀ := by
  obtain ⟨K, _, hK⟩ := norm_cexpMu_bound μ
  let F : ℝ → ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q) :=
    fun t x ↦ (x ^ k) • (f x * cexpMu μ (x * t))
  let F' : ℝ → ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q) :=
    fun t x ↦ ((x ^ (k + 1)) • (f x * cexpMu μ (x * t))) * μ
  have hF_meas : ∀ t : ℝ, MeasureTheory.AEStronglyMeasurable (F t) := by
    intro t
    have hcont : Continuous (fun x : ℝ ↦ cexpMu μ (x * t)) := by
      simp only [cexpMu_def]
      fun_prop
    have hrew : F t = fun x : ℝ ↦ ((x ^ k) • f x) * cexpMu μ (x * t) := by
      ext x
      dsimp only [F]
      rw [smul_mul_assoc]
    rw [hrew]
    exact hk0.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F t₀) := by
    refine (hk0.norm.const_mul K).mono' (hF_meas t₀) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [← smul_mul_assoc]
    calc
      ‖((x ^ k) • f x) * cexpMu μ (x * t₀)‖
        ≤ ‖(x ^ k) • f x‖ * ‖cexpMu μ (x * t₀)‖ := norm_mul_le _ _
      _ ≤ ‖(x ^ k) • f x‖ * K := mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
      _ = K * ‖(x ^ k) • f x‖ := by ring
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' t₀) := by
    have hcont : Continuous (fun x : ℝ ↦ cexpMu μ (x * t₀)) := by
      simp only [cexpMu_def]
      fun_prop
    have hrew : F' t₀ = fun x : ℝ ↦ (((x ^ (k + 1)) • f x) * cexpMu μ (x * t₀)) * μ := by
      ext x
      dsimp only [F']
      rw [← smul_mul_assoc]
    rw [hrew]
    exact (hk1.aestronglyMeasurable.mul hcont.aestronglyMeasurable).mul_const μ
  have hbound : ∀ᵐ x ∂MeasureTheory.volume, ∀ t ∈ (Set.univ : Set ℝ),
      ‖F' t x‖ ≤ (K * ‖μ‖) * ‖(x ^ (k + 1)) • f x‖ := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    dsimp only [F']
    rw [← smul_mul_assoc]
    calc
      ‖(((x ^ (k + 1)) • f x) * cexpMu μ (x * t)) * μ‖
        ≤ ‖((x ^ (k + 1)) • f x) * cexpMu μ (x * t)‖ * ‖μ‖ := norm_mul_le _ _
      _ ≤ (‖(x ^ (k + 1)) • f x‖ * ‖cexpMu μ (x * t)‖) * ‖μ‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖(x ^ (k + 1)) • f x‖ * K) * ‖μ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)) (norm_nonneg _)
      _ = (K * ‖μ‖) * ‖(x ^ (k + 1)) • f x‖ := by ring
  have hdiff : ∀ᵐ x ∂MeasureTheory.volume, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ f x * cexpMu μ (x * s))
        (f x * (cexpMu μ (x * t) * (x • μ))) t :=
      (mulLeftCLMP (f x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexpMu_mul hμ x t)
    have h2 : HasDerivAt (F · x) ((x ^ k) • (f x * (cexpMu μ (x * t) * (x • μ)))) t :=
      h1.const_smul (x ^ k)
    have hsimp : (x ^ k) • (f x * (cexpMu μ (x * t) * (x • μ))) = F' t x := by
      dsimp only [F']
      calc
        (x ^ k) • (f x * (cexpMu μ (x * t) * (x • μ)))
          = (x ^ k) • (x • (f x * cexpMu μ (x * t) * μ)) := by
              rw [mul_smul_comm, mul_smul_comm, ← mul_assoc]
        _ = (x ^ k * x) • (f x * cexpMu μ (x * t) * μ) := by
              rw [smul_smul]
        _ = (x ^ (k + 1)) • (f x * cexpMu μ (x * t) * μ) := by
              rw [← pow_succ]
        _ = ((x ^ (k + 1)) • (f x * cexpMu μ (x * t))) * μ := by
              rw [← smul_mul_assoc]
    rwa [hsimp] at h2
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound (hk1.norm.const_mul (K * ‖μ‖))
    hdiff).2
  have hint_k1 : MeasureTheory.Integrable
      (fun x : ℝ ↦ (x ^ (k + 1)) • (f x * cexpMu μ (x * t₀))) := by
    refine (hk1.norm.const_mul K).mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦ cexpMu μ (x * t₀)) := by
        simp only [cexpMu_def]
        fun_prop
      have hrew : (fun x : ℝ ↦ (x ^ (k + 1)) • (f x * cexpMu μ (x * t₀))) =
          fun x : ℝ ↦ ((x ^ (k + 1)) • f x) * cexpMu μ (x * t₀) := by
        ext x
        rw [smul_mul_assoc]
      rw [hrew]
      exact hk1.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [← smul_mul_assoc]
      calc
        ‖((x ^ (k + 1)) • f x) * cexpMu μ (x * t₀)‖
          ≤ ‖(x ^ (k + 1)) • f x‖ * ‖cexpMu μ (x * t₀)‖ := norm_mul_le _ _
        _ ≤ ‖(x ^ (k + 1)) • f x‖ * K := mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
        _ = K * ‖(x ^ (k + 1)) • f x‖ := by ring
  have hpull : (∫ x : ℝ, F' t₀ x) =
      (∫ x : ℝ, (x ^ (k + 1)) • (f x * cexpMu μ (x * t₀))) * μ := by
    dsimp only [F']
    rw [← mulRightCLMP_apply μ, ← (mulRightCLMP μ).integral_comp_comm hint_k1]
    rfl
  rwa [hpull] at hmain

/-- Higher-order derivatives of the Clifford characteristic function (Theorem 4.5, Eq. (35)):
`d^ℓ/dt^ℓ φ_X(t) = (∫_ℝ x^ℓ f_X(x) e^{μ t x} dx) μ^ℓ`. -/
theorem iteratedDeriv_cliffCharFun {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {l : ℕ}
    (hf_mom : ∀ k ≤ l, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x)) (t : ℝ) :
    iteratedDeriv l (cliffCharFun μ f) t =
      (∫ x : ℝ, (x ^ l) • (f x * cexpMu μ (x * t))) * μ ^ l := by
  induction l generalizing t with
  | zero =>
    simp [cliffCharFun_eq_integral]
  | succ k ih =>
    have hfun : iteratedDeriv k (cliffCharFun μ f) =
        fun s : ℝ ↦ (∫ x : ℝ, (x ^ k) • (f x * cexpMu μ (x * s))) * μ ^ k := by
      ext s
      exact ih (fun j hj ↦ hf_mom j (Nat.le_succ_of_le hj)) s
    rw [iteratedDeriv_succ, hfun]
    have hder := (mulRightCLMP (μ ^ k)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_integral_pow_smul_cexpMu hμ
        (hf_mom k (Nat.le_succ k)) (hf_mom (k + 1) le_rfl) t)
    dsimp only [Function.comp_def, mulRightCLMP_apply] at hder
    rw [hder.deriv, mul_assoc, ← pow_succ']

/-- Existence of the derivatives up to order `l` of the Clifford characteristic function
(Theorem 4.5): for every `k < l`, `iteratedDeriv k (cliffCharFun μ f)` is everywhere
differentiable on `ℝ`. -/
theorem differentiable_iteratedDeriv_cliffCharFun {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {l k : ℕ} (hk : k < l)
    (hf_mom : ∀ j ≤ l, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ j) • f x)) :
    Differentiable ℝ (iteratedDeriv k (cliffCharFun μ f)) := by
  have hfun : iteratedDeriv k (cliffCharFun μ f) =
      fun s : ℝ ↦ (∫ x : ℝ, (x ^ k) • (f x * cexpMu μ (x * s))) * μ ^ k := by
    ext s
    exact iteratedDeriv_cliffCharFun hμ (fun j hj ↦ hf_mom j (hj.trans (le_of_lt hk))) s
  rw [hfun]
  intro t
  exact ((mulRightCLMP (μ ^ k)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_integral_pow_smul_cexpMu hμ
      (hf_mom k (le_of_lt hk)) (hf_mom (k + 1) hk) t)).differentiableAt

private theorem pow_mul_neg_pow_eq_one {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) (l : ℕ) :
    μ ^ l * (-μ) ^ l = 1 := by
  induction l with
  | zero => simp
  | succ k ih =>
    calc
      μ ^ (k + 1) * (-μ) ^ (k + 1)
        = (μ ^ k * μ) * ((-μ) * (-μ) ^ k) := by rw [pow_succ, pow_succ']
      _ = μ ^ k * (μ * (-μ)) * (-μ) ^ k := by simp only [mul_assoc]
      _ = μ ^ k * 1 * (-μ) ^ k := by rw [mul_neg, hμ, neg_neg]
      _ = 1 := by rw [mul_one, ih]

/-- Inversion of the `μ^ℓ` factor in Theorem 4.5 (Eq. (38)):
`(d^ℓ/dt^ℓ φ_X(t)) (-μ)^ℓ = ∫_ℝ x^ℓ f_X(x) e^{μ t x} dx`. -/
theorem iteratedDeriv_cliffCharFun_mul_neg_mu_pow {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {l : ℕ}
    (hf_mom : ∀ k ≤ l, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x)) (t : ℝ) :
    iteratedDeriv l (cliffCharFun μ f) t * (-μ) ^ l =
      ∫ x : ℝ, (x ^ l) • (f x * cexpMu μ (x * t)) := by
  rw [iteratedDeriv_cliffCharFun hμ hf_mom t, mul_assoc, pow_mul_neg_pow_eq_one hμ l, mul_one]

/-- Extraction of the `ℓ`-th Clifford moment from the `ℓ`-th derivative of the characteristic
function at `t = 0` (Theorem 4.5, Eq. (36) and (39)):
`m_ℓ = (d^ℓ/dt^ℓ φ_X(0)) (-μ)^ℓ`. -/
theorem cliffMoment_eq_iteratedDeriv_cliffCharFun {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} {l : ℕ}
    (hf_mom : ∀ k ≤ l, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x)) :
    cliffMoment p q f l = iteratedDeriv l (cliffCharFun μ f) 0 * (-μ) ^ l := by
  rw [iteratedDeriv_cliffCharFun_mul_neg_mu_pow hμ hf_mom 0, cliffMoment_def]
  simp [cexpMu_zero]

/-! ### Definition 4.6: Variance in the Clifford Algebra Setting -/

/-- The Clifford algebra variance `σ² = m_2 - m_1² = E[X²] - (E[X])²` (Definition 4.6, Eq. (40)). -/
@[expose] noncomputable def cliffVariance (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  cliffMoment p q f 2 - cliffMoment p q f 1 ^ 2

/-- Unfolding lemma for `cliffVariance`. -/
theorem cliffVariance_def (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffVariance p q f = cliffMoment p q f 2 - cliffMoment p q f 1 ^ 2 := rfl

/-- Expression of the Clifford variance in terms of first and second derivatives of the
characteristic function at `t = 0` (Definition 4.6, first equality of Eq. (41)):
`σ² = φ_X''(0) (-μ)² - (φ_X'(0) (-μ))²`. -/
theorem cliffVariance_eq_charFun_deriv {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_mom : ∀ k ≤ 2, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x)) :
    cliffVariance p q f =
      iteratedDeriv 2 (cliffCharFun μ f) 0 * (-μ) ^ 2 -
        (iteratedDeriv 1 (cliffCharFun μ f) 0 * (-μ)) ^ 2 := by
  rw [cliffVariance_def,
    cliffMoment_eq_iteratedDeriv_cliffCharFun hμ hf_mom (l := 2),
    cliffMoment_eq_iteratedDeriv_cliffCharFun hμ (fun k hk ↦ hf_mom k (le_trans hk (by decide)))
      (l := 1)]
  simp only [pow_one]

/-- Simplified characteristic-function variance formula when the first moment `m_1` commutes with
`μ` (Definition 4.6, second equality of Eq. (41)):
`σ² = (φ_X'(0))² - φ_X''(0)`. -/
theorem cliffVariance_eq_charFun_deriv_of_commute {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_mom : ∀ k ≤ 2, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x))
    (hcomm : Commute (cliffMoment p q f 1) μ) :
    cliffVariance p q f =
      (iteratedDeriv 1 (cliffCharFun μ f) 0) ^ 2 - iteratedDeriv 2 (cliffCharFun μ f) 0 := by
  have hm1 : iteratedDeriv 1 (cliffCharFun μ f) 0 = cliffMoment p q f 1 * μ := by
    rw [iteratedDeriv_cliffCharFun hμ (fun k hk ↦ hf_mom k (le_trans hk (by decide))) 0,
      cliffMoment_def]
    simp [cexpMu_zero]
  have hm2 : iteratedDeriv 2 (cliffCharFun μ f) 0 = -cliffMoment p q f 2 := by
    calc
      iteratedDeriv 2 (cliffCharFun μ f) 0
        = (∫ x : ℝ, (x ^ 2) • (f x * cexpMu μ (x * 0))) * μ ^ 2 :=
            iteratedDeriv_cliffCharFun hμ hf_mom 0
      _ = cliffMoment p q f 2 * (μ * μ) := by
            rw [cliffMoment_def, sq]
            simp [cexpMu_zero]
      _ = cliffMoment p q f 2 * (-1) := by rw [hμ]
      _ = -cliffMoment p q f 2 := by rw [mul_neg, mul_one]
  have hsq : (cliffMoment p q f 1 * μ) ^ 2 = -cliffMoment p q f 1 ^ 2 := by
    calc
      (cliffMoment p q f 1 * μ) ^ 2
        = cliffMoment p q f 1 * (μ * cliffMoment p q f 1) * μ := by
            rw [sq]
            simp only [mul_assoc]
      _ = cliffMoment p q f 1 * (cliffMoment p q f 1 * μ) * μ := by rw [hcomm.symm.eq]
      _ = cliffMoment p q f 1 ^ 2 * (μ * μ) := by rw [sq]; simp only [mul_assoc]
      _ = cliffMoment p q f 1 ^ 2 * (-1) := by rw [hμ]
      _ = -cliffMoment p q f 1 ^ 2 := by rw [mul_neg, mul_one]
  rw [cliffVariance_def, hm1, hm2, hsq, sub_neg_eq_add, sub_eq_add_neg,
    add_comm (-cliffMoment p q f 1 ^ 2)]

/-! ### Theorem 4.7: Componentwise Heisenberg / Fisher Uncertainty Inequalities -/

/-- Classical one-dimensional Heisenberg uncertainty principle for a real differentiable `L²`
function `g` with `x g, g' ∈ L²(ℝ)` (Eq. (41.4)):
`(∫_ℝ g(x)² dx)² ≤ 4 (∫_ℝ x² g(x)² dx) (∫_ℝ g'(x)² dx)`. -/
theorem real_heisenberg_uncertainty {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g)
    (hg2 : MeasureTheory.MemLp g 2)
    (hxg2 : MeasureTheory.MemLp (fun x : ℝ ↦ x * g x) 2)
    (hgd2 : MeasureTheory.MemLp (deriv g) 2) :
    (∫ x : ℝ, g x ^ 2) ^ 2 ≤
      4 * (∫ x : ℝ, x ^ 2 * g x ^ 2) * (∫ x : ℝ, deriv g x ^ 2) := by
  let h : ℝ → ℝ := fun x ↦ x * g x ^ 2
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (g x ^ 2 + 2 * x * g x * deriv g x) x := by
    intro x
    have hg_sq : HasDerivAt (fun y : ℝ ↦ g y ^ 2) (2 * g x * deriv g x) x := by
      convert (hg_diff x).hasDerivAt.pow 2 using 1
      ring
    have hmul : HasDerivAt (fun y : ℝ ↦ y * g y ^ 2) (1 * g x ^ 2 + x * (2 * g x * deriv g x)) x :=
      (hasDerivAt_id x).mul hg_sq
    convert hmul using 1
    ring
  have hhd_int : MeasureTheory.Integrable (fun x : ℝ ↦ g x ^ 2 + 2 * x * g x * deriv g x) := by
    have h1 : MeasureTheory.Integrable (fun x : ℝ ↦ g x ^ 2) := by
      simpa [sq] using hg2.integrable_sq
    have h2 : MeasureTheory.Integrable (fun x : ℝ ↦ 2 * x * g x * deriv g x) :=
      ((hxg2.integrable_mul hgd2).const_mul 2).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    exact h1.add h2
  have hh_int : MeasureTheory.Integrable h :=
    (hg2.integrable_mul hxg2).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [h, Pi.mul_apply]; ring)
  have hzero_int : (∫ t : ℝ, (g t ^ 2 + 2 * t * g t * deriv g t)) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hh_deriv hhd_int hh_int
  have hg_sq_int : MeasureTheory.Integrable (fun t : ℝ ↦ g t ^ 2) := by
    simpa [sq] using hg2.integrable_sq
  have hcross_int : MeasureTheory.Integrable (fun t : ℝ ↦ 2 * t * g t * deriv g t) :=
    ((hxg2.integrable_mul hgd2).const_mul 2).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [MeasureTheory.integral_add hg_sq_int hcross_int] at hzero_int
  have hid : (∫ t : ℝ, g t ^ 2) = -(2 * ∫ t : ℝ, (t * g t) * deriv g t) := by
    have h1 : (∫ t : ℝ, 2 * t * g t * deriv g t) = 2 * ∫ t : ℝ, (t * g t) * deriv g t := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      ring
    linarith
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) Real.HolderConjugate.two_two (by simpa using hxg2) (by simpa using hgd2)
  have hrpow1 : (∫ t : ℝ, ‖t * g t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ t : ℝ, t ^ 2 * g t ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    norm_cast
    rw [sq_abs]
    ring
  have hrpow2 : (∫ t : ℝ, ‖deriv g t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ t : ℝ, deriv g t ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    norm_cast
    exact sq_abs (deriv g t)
  rw [hrpow1, hrpow2] at hcs
  have habs_le : |∫ t : ℝ, (t * g t) * deriv g t| ≤
      Real.sqrt (∫ t : ℝ, t ^ 2 * g t ^ 2) * Real.sqrt (∫ t : ℝ, deriv g t ^ 2) := by
    calc
      |∫ t : ℝ, (t * g t) * deriv g t|
        ≤ ∫ t : ℝ, |(t * g t) * deriv g t| := MeasureTheory.abs_integral_le_integral_abs
      _ = ∫ t : ℝ, ‖t * g t‖ * ‖deriv g t‖ := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ ≤ Real.sqrt (∫ t : ℝ, t ^ 2 * g t ^ 2) * Real.sqrt (∫ t : ℝ, deriv g t ^ 2) := hcs
  have hsq_le : (∫ t : ℝ, (t * g t) * deriv g t) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * g t ^ 2) * (∫ t : ℝ, deriv g t ^ 2) := by
    have hnonneg1 : 0 ≤ ∫ t : ℝ, t ^ 2 * g t ^ 2 :=
      MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnonneg2 : 0 ≤ ∫ t : ℝ, deriv g t ^ 2 :=
      MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _
    calc
      (∫ t : ℝ, (t * g t) * deriv g t) ^ 2
        = |∫ t : ℝ, (t * g t) * deriv g t| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ t : ℝ, t ^ 2 * g t ^ 2) * Real.sqrt (∫ t : ℝ, deriv g t ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ = (∫ t : ℝ, t ^ 2 * g t ^ 2) * (∫ t : ℝ, deriv g t ^ 2) := by
            rw [mul_pow, Real.sq_sqrt hnonneg1, Real.sq_sqrt hnonneg2]
  calc
    (∫ x : ℝ, g x ^ 2) ^ 2
      = (-(2 * ∫ t : ℝ, (t * g t) * deriv g t)) ^ 2 := by rw [hid]
    _ = 4 * (∫ t : ℝ, (t * g t) * deriv g t) ^ 2 := by ring
    _ ≤ 4 * ((∫ t : ℝ, t ^ 2 * g t ^ 2) * (∫ t : ℝ, deriv g t ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_le (by norm_num)
    _ = 4 * (∫ x : ℝ, x ^ 2 * g x ^ 2) * (∫ x : ℝ, deriv g x ^ 2) := by ring

/-- Exact componentwise Fisher information / second-moment uncertainty inequality for a Clifford
PDF (Theorem 4.7, Cramér–Rao bound underlying Eq. (41.1)):
`1 ≤ (∫_ℝ (d/dx ln f_Σ(x))² f_Σ(x) dx) (m_2)_Σ`. -/
theorem clifford_fisher_second_moment_uncertainty {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f)
    (hmom2 : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • f x))
    (s : Finset (Fin (p + q)))
    (hs_pos : ∀ x : ℝ, 0 < cliffCoord p q (f x) s)
    (hs_diff : Differentiable ℝ (fun x : ℝ ↦ cliffCoord p q (f x) s))
    (hgd2 : MeasureTheory.MemLp (deriv (fun x : ℝ ↦ Real.sqrt (cliffCoord p q (f x) s))) 2) :
    1 ≤
      (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (cliffCoord p q (f y) s)) x ^ 2 *
        cliffCoord p q (f x) s) *
      cliffCoord p q (cliffMoment p q f 2) s := by
  let fs : ℝ → ℝ := fun x ↦ cliffCoord p q (f x) s
  let gs : ℝ → ℝ := fun x ↦ Real.sqrt (fs x)
  have hgs_diff : Differentiable ℝ gs := by
    intro x
    exact ((hs_diff x).hasDerivAt.sqrt (ne_of_gt (hs_pos x))).differentiableAt
  have hgs_sq : ∀ x : ℝ, gs x ^ 2 = fs x := fun x ↦ Real.sq_sqrt (le_of_lt (hs_pos x))
  have hgs2 : MeasureTheory.MemLp gs 2 := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hgs_diff.continuous.aestronglyMeasurable]
    exact (hf s).1.congr (Filter.Eventually.of_forall fun x ↦ (hgs_sq x).symm)
  have hxgs2 : MeasureTheory.MemLp (fun x : ℝ ↦ x * gs x) 2 := by
    have hcont : Continuous (fun x : ℝ ↦ x * gs x) := continuous_id.mul hgs_diff.continuous
    rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have hcoord2 : MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 2 * fs x) := by
      exact ((cliffCoordCLMP s).integrable_comp hmom2).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only
          rw [cliffCoordCLMP_apply, cliffCoord_smul])
    refine hcoord2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    calc
      x ^ 2 * fs x = x ^ 2 * gs x ^ 2 := by rw [hgs_sq x]
      _ = (x * gs x) ^ 2 := by ring
  have hheis := real_heisenberg_uncertainty hgs_diff hgs2 hxgs2 hgd2
  have hnorm_g : (∫ x : ℝ, gs x ^ 2) = 1 := by
    simp_rw [hgs_sq]
    exact (hf s).2.1
  have hmom_s : (∫ x : ℝ, x ^ 2 * gs x ^ 2) = cliffCoord p q (cliffMoment p q f 2) s := by
    simp_rw [hgs_sq]
    rw [cliffMoment_def, ← cliffCoordCLMP_apply s, ← (cliffCoordCLMP s).integral_comp_comm hmom2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [cliffCoordCLMP_apply, cliffCoord_smul]
  have hfisher :
      4 * (∫ x : ℝ, deriv gs x ^ 2) =
      ∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (fs y)) x ^ 2 * fs x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hgs_der : deriv gs x = deriv fs x / (2 * Real.sqrt (fs x)) :=
      ((hs_diff x).hasDerivAt.sqrt (ne_of_gt (hs_pos x))).deriv
    have hlog_der : deriv (fun y : ℝ ↦ Real.log (fs y)) x = deriv fs x / fs x :=
      ((hs_diff x).hasDerivAt.log (ne_of_gt (hs_pos x))).deriv
    rw [hgs_der, hlog_der]
    have hfs_ne : fs x ≠ 0 := ne_of_gt (hs_pos x)
    have hsqrt_sq : Real.sqrt (fs x) ^ 2 = fs x := Real.sq_sqrt (le_of_lt (hs_pos x))
    calc
      4 * (deriv fs x / (2 * Real.sqrt (fs x))) ^ 2
        = (deriv fs x) ^ 2 / (Real.sqrt (fs x) ^ 2) := by ring
      _ = (deriv fs x) ^ 2 / fs x := by rw [hsqrt_sq]
      _ = (deriv fs x / fs x) ^ 2 * fs x := by field_simp [hfs_ne]
  rw [hnorm_g, one_pow, hmom_s, mul_assoc, mul_comm (cliffCoord p q (cliffMoment p q f 2) s),
    ← mul_assoc, hfisher] at hheis
  exact hheis

/-- Repaired spectral uncertainty inequality for the `s`-th component of a Clifford PDF
(Theorem 4.7, repaired Eq. (41.1)):
`2π ≤ ‖(ln f_s)'‖₂² · ‖ξ ℱ^μ(f_s)‖₂² · (m_2)_s²`. -/
theorem clifford_spectral_uncertainty_repaired {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hrev : principalReverse p q μ = -μ)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f)
    (hmom2 : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • f x))
    (s : Finset (Fin (p + q)))
    (hs_pos : ∀ x : ℝ, 0 < cliffCoord p q (f x) s)
    (hs_diff : Differentiable ℝ (fun x : ℝ ↦ cliffCoord p q (f x) s))
    (hgd2 : MeasureTheory.MemLp (deriv (fun x : ℝ ↦ Real.sqrt (cliffCoord p q (f x) s))) 2)
    (hfsd1 : MeasureTheory.Integrable (deriv (fun x : ℝ ↦ cliffCoord p q (f x) s)))
    (hfsd2 : MeasureTheory.MemLp (deriv (fun x : ℝ ↦ cliffCoord p q (f x) s)) 2)
    (hlogd2 : MeasureTheory.MemLp (deriv (fun y : ℝ ↦ Real.log (cliffCoord p q (f y) s))) 2) :
    2 * Real.pi ≤
      (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (cliffCoord p q (f y) s)) x ^ 2) *
      (∫ ξ : ℝ, ξ ^ 2 *
        cliffModulus p q (cft1D μ (fun x : ℝ ↦
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f x) s)) ξ) ^ 2) *
      cliffCoord p q (cliffMoment p q f 2) s ^ 2 := by
  let fs : ℝ → ℝ := fun x ↦ cliffCoord p q (f x) s
  let lfs : ℝ → ℝ := fun x ↦ deriv (fun y : ℝ ↦ Real.log (fs y)) x
  let dfs : ℝ → ℝ := deriv fs
  have hcr := clifford_fisher_second_moment_uncertainty hf hmom2 s hs_pos hs_diff hgd2
  have hm2_nonneg : 0 ≤ cliffCoord p q (cliffMoment p q f 2) s := by
    rw [cliffMoment_def, ← cliffCoordCLMP_apply s, ← (cliffCoordCLMP s).integral_comp_comm hmom2]
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    dsimp only
    rw [cliffCoordCLMP_apply, cliffCoord_smul]
    exact mul_nonneg (sq_nonneg _) ((hf s).2.2 x)
  have hfisher_cs :
      (∫ x : ℝ, lfs x ^ 2 * fs x) ≤
      Real.sqrt (∫ x : ℝ, lfs x ^ 2) * Real.sqrt (∫ x : ℝ, dfs x ^ 2) := by
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (p := 2) (q := 2) Real.HolderConjugate.two_two (by simpa using hlogd2) (by simpa using hfsd2)
    have hr1 : (∫ x : ℝ, ‖lfs x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x : ℝ, lfs x ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs]
      norm_cast
      exact sq_abs _
    have hr2 : (∫ x : ℝ, ‖dfs x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x : ℝ, dfs x ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs]
      norm_cast
      exact sq_abs _
    rw [hr1, hr2] at hcs
    calc
      (∫ x : ℝ, lfs x ^ 2 * fs x)
        ≤ ∫ x : ℝ, |lfs x ^ 2 * fs x| :=
            (le_abs_self _).trans MeasureTheory.abs_integral_le_integral_abs
      _ = ∫ x : ℝ, ‖lfs x‖ * ‖dfs x‖ := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have hlog_der : lfs x = dfs x / fs x :=
              ((hs_diff x).hasDerivAt.log (ne_of_gt (hs_pos x))).deriv
            have hfs_ne : fs x ≠ 0 := ne_of_gt (hs_pos x)
            have hprod : lfs x ^ 2 * fs x = lfs x * dfs x := by
              rw [hlog_der]
              field_simp [hfs_ne]
            rw [hprod, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∫ x : ℝ, lfs x ^ 2) * Real.sqrt (∫ x : ℝ, dfs x ^ 2) := hcs
  have h1_le : 1 ≤ Real.sqrt (∫ x : ℝ, lfs x ^ 2) * Real.sqrt (∫ x : ℝ, dfs x ^ 2) *
      cliffCoord p q (cliffMoment p q f 2) s :=
    hcr.trans (mul_le_mul_of_nonneg_right hfisher_cs hm2_nonneg)
  have h1_sq : 1 ≤ (∫ x : ℝ, lfs x ^ 2) * (∫ x : ℝ, dfs x ^ 2) *
      cliffCoord p q (cliffMoment p q f 2) s ^ 2 := by
    have hnonneg_l : 0 ≤ ∫ x : ℝ, lfs x ^ 2 :=
      MeasureTheory.integral_nonneg fun x ↦ sq_nonneg _
    have hnonneg_d : 0 ≤ ∫ x : ℝ, dfs x ^ 2 :=
      MeasureTheory.integral_nonneg fun x ↦ sq_nonneg _
    calc
      1 = 1 ^ 2 := by norm_num
      _ ≤ (Real.sqrt (∫ x : ℝ, lfs x ^ 2) * Real.sqrt (∫ x : ℝ, dfs x ^ 2) *
            cliffCoord p q (cliffMoment p q f 2) s) ^ 2 :=
            pow_le_pow_left₀ zero_le_one h1_le 2
      _ = (∫ x : ℝ, lfs x ^ 2) * (∫ x : ℝ, dfs x ^ 2) *
            cliffCoord p q (cliffMoment p q f 2) s ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hnonneg_l, Real.sq_sqrt hnonneg_d]
  -- Relate `2π ∫ (dfs)^2` to `∫ ξ^2 |ℱ^μ(fs)(ξ)|^2` via `cft1D_deriv` and `cft1D_plancherel_sq`.
  let F_alg : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q) :=
    fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (fs x)
  have hF_alg_diff : Differentiable ℝ F_alg :=
    (algebraMapCLMP p q).differentiable.comp hs_diff
  have hF_alg_deriv : deriv F_alg =
      fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (dfs x) := by
    ext x
    change deriv ((algebraMapCLMP p q) ∘ fs) x = _
    rw [(algebraMapCLMP p q).hasFDerivAt.comp_hasDerivAt x (hs_diff x).hasDerivAt |>.deriv]
    rfl
  have hF_alg_int : MeasureTheory.Integrable F_alg :=
    (algebraMapCLMP p q).integrable_comp (hf s).1
  have hF_alg_d_int : MeasureTheory.Integrable (deriv F_alg) := by
    rw [hF_alg_deriv]
    exact (algebraMapCLMP p q).integrable_comp hfsd1
  have hF_alg_d_memLp : ∀ u : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (deriv F_alg x) u) 2 := by
    intro u
    rw [hF_alg_deriv]
    by_cases hu : u = ∅
    · subst hu
      have hcoord : (fun x : ℝ ↦ cliffCoord p q
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (dfs x)) ∅) = dfs := by
        ext x
        rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul, cliffCoord_blade,
          ite_eq_left rfl, mul_one]
      rw [hcoord]
      exact hfsd2
    · have hcoord : (fun x : ℝ ↦ cliffCoord p q
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (dfs x)) u) = 0 := by
        ext x
        simp [Algebra.algebraMap_eq_smul_one, ← blade_empty, ite_eq_right (Ne.symm hu)]
      rw [hcoord]
      exact MeasureTheory.MemLp.zero
  have hplanch := cft1D_plancherel_sq hμ hrev hF_alg_d_int hF_alg_d_memLp
  have hplanch_lhs :
      cliffL2NormSq p q (cft1D μ (deriv F_alg)) =
      ∫ ξ : ℝ, ξ ^ 2 * cliffModulus p q (cft1D μ F_alg ξ) ^ 2 := by
    rw [cliffL2NormSq_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [cft1D_deriv hμ hF_alg_diff hF_alg_int hF_alg_d_int ξ]
    have hmul_mu : cliffModulus p q (cft1D μ F_alg ξ * (-(ξ • μ))) ^ 2 =
        ξ ^ 2 * cliffModulus p q (cft1D μ F_alg ξ) ^ 2 := by
      rw [mul_neg, cliffModulus_neg, mul_smul_comm, cliffModulus_smul, mul_pow, sq_abs]
      have hunit : cliffModulus p q (cft1D μ F_alg ξ * μ) ^ 2 =
          cliffModulus p q (cft1D μ F_alg ξ) ^ 2 := by
        have hnn1 : 0 ≤ cliffInner p q (cft1D μ F_alg ξ * μ) (cft1D μ F_alg ξ * μ) := by
          rw [cliffInner_eq_sum]
          exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hnn2 : 0 ≤ cliffInner p q (cft1D μ F_alg ξ) (cft1D μ F_alg ξ) := by
          rw [cliffInner_eq_sum]
          exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        rw [cliffModulus_def, cliffModulus_def, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2,
          cliffInner_def, cliffInner_def, principalReverse_mul, hrev]
        have hmu_sq : μ * (-μ) = 1 := by rw [mul_neg, hμ, neg_neg]
        have hassoc : (cft1D μ F_alg ξ * μ) * (-μ * principalReverse p q (cft1D μ F_alg ξ)) =
            cft1D μ F_alg ξ * principalReverse p q (cft1D μ F_alg ξ) := by
          calc
            (cft1D μ F_alg ξ * μ) * (-μ * principalReverse p q (cft1D μ F_alg ξ))
              = cft1D μ F_alg ξ * (μ * (-μ)) * principalReverse p q (cft1D μ F_alg ξ) := by
                  simp only [mul_assoc]
            _ = cft1D μ F_alg ξ * principalReverse p q (cft1D μ F_alg ξ) := by
                  rw [hmu_sq, mul_one]
        rw [hassoc]
      rw [hunit, mul_comm]
    exact hmul_mu
  have hplanch_rhs :
      cliffL2NormSq p q (deriv F_alg) = ∫ x : ℝ, dfs x ^ 2 := by
    have hsq_int : ∀ u : Finset (Fin (p + q)),
        MeasureTheory.Integrable (fun x : ℝ ↦ cliffCoord p q (deriv F_alg x) u ^ 2) := by
      intro u
      simpa [sq] using (hF_alg_d_memLp u).integrable_sq
    rw [cliffL2NormSq_eq_sum_integral p q hsq_int, Finset.sum_eq_single ∅]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hF_alg_deriv]
      dsimp only
      rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul,
        cliffCoord_blade, ite_eq_left rfl, mul_one]
    · intro u _ hu
      have h0 : (∫ x : ℝ, cliffCoord p q (deriv F_alg x) u ^ 2) = ∫ x : ℝ, (0 : ℝ) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hF_alg_deriv]
        dsimp only
        rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul,
          cliffCoord_blade, ite_eq_right (Ne.symm hu), mul_zero, zero_pow two_ne_zero]
      rw [h0, MeasureTheory.integral_zero]
    · intro hmem
      exact absurd (Finset.mem_univ ∅) hmem
  rw [hplanch_lhs, hplanch_rhs] at hplanch
  have h2pi := mul_le_mul_of_nonneg_left h1_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  calc
    2 * Real.pi
      = (2 * Real.pi) * 1 := by ring
    _ ≤ (2 * Real.pi) * ((∫ x : ℝ, lfs x ^ 2) * (∫ x : ℝ, dfs x ^ 2) *
          cliffCoord p q (cliffMoment p q f 2) s ^ 2) := h2pi
    _ = (∫ x : ℝ, lfs x ^ 2) * (2 * Real.pi * ∫ x : ℝ, dfs x ^ 2) *
          cliffCoord p q (cliffMoment p q f 2) s ^ 2 := by ring
    _ = (∫ x : ℝ, lfs x ^ 2) *
          (∫ ξ : ℝ, ξ ^ 2 * cliffModulus p q (cft1D μ F_alg ξ) ^ 2) *
          cliffCoord p q (cliffMoment p q f 2) s ^ 2 := by rw [← hplanch]

end Papers.arxiv_2305_02048

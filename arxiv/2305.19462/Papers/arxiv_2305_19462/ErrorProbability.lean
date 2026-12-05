module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Sardellitti, Glen Takahara, Fady
   Alajaji, "Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA",
   arXiv:2305.19462 (v1), https://arxiv.org/abs/2305.19462. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19462.SystemModel
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Lindelof

/-!
# Constellations, Error Probability, and ML Optimality

This module formalizes the superimposed constellation sets of Section II
and the error-probability formulas, boundary equation, ML optimality, and information-theoretic
lower bound of Section III-B of Sardellitti,
Takahara, and Alajaji, *Optimized Constellation Design for Two User Binary Sensor Networks Using
NOMA* (`arXiv:2305.19462v1`).

## Main declarations

* `constellation1`, `constellation2`, `combinedConstellation`: BPSK, rotated-BPSK, and
  superimposed NOMA constellations $\mathcal{C}_1, \mathcal{C}_2(\theta), \mathcal{C}(\theta)$.
* `condDecisionErrorProb`, `decisionErrorProb`, `mlErrorProb`: conditional and uniform-source
  average error probabilities for arbitrary measurable decision regions $D_1 \subseteq \mathbb{C}$
  and for ML decoding $P_e(\theta)$.
* `decisionBoundary`: ML decision boundary
  $\tanh A(r) = \tanh B(r, \theta)\frac{K_0(\theta)-K_1(\theta)}{K_0(\theta)+K_1(\theta)}$.
* `mlErrorProb_eq_cond_true`: symmetry identity
  $P_e(\theta) = \Pr(R \in \mathcal{D}_0(\theta) \mid X = 1)$.
* `mlErrorProb_le_decisionErrorProb`: optimality of the ML decoding region $\mathcal{D}_1(\theta)$
  over all measurable decision regions $D_1 \subseteq \mathbb{C}$.
* `eps1_le_decisionErrorProb`, `eps1_le_mlErrorProb`: information-theoretic lower bound
  $\epsilon_1 \le P_e(\theta)$ incurred by the more reliable sensor $X_1$.

## Source correspondence

* `arXiv:2305.19462v1`, Section II, Eq. (2) (`combinedConstellation`).
* `arXiv:2305.19462v1`, Section III-B, Eqs. (4)–(5).
-/

public section

namespace Papers.arxiv_2305_19462

open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Constellations -/

/-- Sensor 1 BPSK constellation $\mathcal{C}_1 = \{-\sqrt{P_1}, \sqrt{P_1}\}$. -/
noncomputable def constellation1 (P₁ : ℝ) : Set ℂ :=
  {sensor1Symbol P₁ false, sensor1Symbol P₁ true}

/-- Definitional unfolding of `constellation1`. -/
theorem constellation1_def (P₁ : ℝ) :
    constellation1 P₁ = {sensor1Symbol P₁ false, sensor1Symbol P₁ true} := by
  unfold constellation1; rfl

/-- Sensor 2 rotated-BPSK constellation
$\mathcal{C}_2(\theta) = \{-\sqrt{P_2}e^{j\theta}, \sqrt{P_2}e^{j\theta}\}$. -/
noncomputable def constellation2 (P₂ θ : ℝ) : Set ℂ :=
  {sensor2Symbol P₂ θ false, sensor2Symbol P₂ θ true}

/-- Definitional unfolding of `constellation2`. -/
theorem constellation2_def (P₂ θ : ℝ) :
    constellation2 P₂ θ = {sensor2Symbol P₂ θ false, sensor2Symbol P₂ θ true} := by
  unfold constellation2; rfl

/-- Combined superimposed constellation
$\mathcal{C}(\theta) = \{c_1 + c_2 \mid c_1 \in \mathcal{C}_1, c_2 \in \mathcal{C}_2(\theta)\}$. -/
noncomputable def combinedConstellation (P₁ P₂ θ : ℝ) : Set ℂ :=
  {c : ℂ | ∃ c₁ ∈ constellation1 P₁, ∃ c₂ ∈ constellation2 P₂ θ, c = c₁ + c₂}

/-- Definitional unfolding of `combinedConstellation`. -/
theorem combinedConstellation_def (P₁ P₂ θ : ℝ) :
    combinedConstellation P₁ P₂ θ =
      {c : ℂ | ∃ c₁ ∈ constellation1 P₁, ∃ c₂ ∈ constellation2 P₂ θ, c = c₁ + c₂} := by
  unfold combinedConstellation; rfl

/-- Every superimposed symbol $a_{lm}(\theta)$ belongs to $\mathcal{C}(\theta)$. -/
theorem combinedSymbol_mem_combinedConstellation (P₁ P₂ θ : ℝ) (l m : Bool) :
    combinedSymbol P₁ P₂ θ l m ∈ combinedConstellation P₁ P₂ θ := by
  rw [combinedConstellation_def, combinedSymbol_def, Set.mem_ofPred_eq]
  refine ⟨sensor1Symbol P₁ l, ?_, sensor2Symbol P₂ θ m, ?_, rfl⟩
  · cases l <;> simp [constellation1_def]
  · cases m <;> simp [constellation2_def]

/-! ### Error Probability, Boundary, and Density Representation -/

/-- Conditional error probability given source bit $X = i \in \{0, 1\}$ when decoding to `1` on
$D_1 \subseteq \mathbb{C}$ and to `0` on $D_1^c$. -/
noncomputable def condDecisionErrorProb (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ)
    (D₁ : Set ℂ) (i : Bool) : ℝ :=
  ∑ l : Bool, ∑ m : Bool,
    condSymbolProb ε₁ ε₂ l m i *
      (complexGaussianNoise N₀).real
        {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ if i then D₁ᶜ else D₁}

/-- Definitional unfolding of `condDecisionErrorProb`. -/
theorem condDecisionErrorProb_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (D₁ : Set ℂ) (i : Bool) :
    condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ i =
      ∑ l : Bool, ∑ m : Bool,
        condSymbolProb ε₁ ε₂ l m i *
          (complexGaussianNoise N₀).real
            {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ if i then D₁ᶜ else D₁} := by
  unfold condDecisionErrorProb; rfl

/-- Uniform-prior error probability
$P_e(D_1; \theta) = \frac{1}{2}\Pr(R \in D_1 \mid X = 0) + \frac{1}{2}\Pr(R \in D_1^c \mid X = 1)$
for a decision region $D_1 \subseteq \mathbb{C}$. -/
noncomputable def decisionErrorProb (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (D₁ : Set ℂ) : ℝ :=
  (1 / 2 : ℝ) * condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ false +
    (1 / 2 : ℝ) * condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ true

/-- Definitional unfolding of `decisionErrorProb`. -/
theorem decisionErrorProb_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (D₁ : Set ℂ) :
    decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ =
      (1 / 2 : ℝ) * condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ false +
        (1 / 2 : ℝ) * condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ true := by
  unfold decisionErrorProb; rfl

/-- Maximum-likelihood (ML) error probability $P_e(\theta)$ using the ML decoding region
$\mathcal{D}_1(\theta)$. -/
noncomputable def mlErrorProb (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : ℝ :=
  decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ (decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ)

/-- Definitional unfolding of `mlErrorProb`. -/
theorem mlErrorProb_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ =
      decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ (decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ) := by
  unfold mlErrorProb; rfl

/-- Decision boundary
$\{r \in \mathbb{C} \mid \tanh A(r) = \tanh B(r,\theta)(K_0-K_1)/(K_0+K_1)\}$,
written equivalently via conditional received densities. -/
def decisionBoundary (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : Set ℂ :=
  {r : ℂ | condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r =
    condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r}

/-- Definitional unfolding of `decisionBoundary`. -/
theorem decisionBoundary_def (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ =
      {r : ℂ | condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r =
        condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r} := by
  unfold decisionBoundary; rfl

private def toComplex (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

private lemma continuous_toComplex : Continuous toComplex :=
  Complex.continuous_re.prodMk Complex.continuous_im |>.comp continuous_id |> fun _ ↦
    continuous_iff_continuousAt.mpr fun p ↦ by
      have : toComplex = fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
        funext q; apply Complex.ext <;> simp [toComplex]
      rw [this]
      fun_prop

private lemma measurable_toComplex : Measurable toComplex :=
  continuous_toComplex.measurable

private lemma isProbabilityMeasure_complexGaussianNoise (N₀ : ℝ) :
    IsProbabilityMeasure (complexGaussianNoise N₀) := by
  rw [complexGaussianNoise_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_toComplex.aemeasurable).mpr inferInstance

private lemma continuous_condReceivedDensity (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (i : Bool) :
    Continuous (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i) := by
  have hfun : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i = fun r : ℂ ↦
      (Real.pi * N₀)⁻¹ *
        ∑ l : Bool, ∑ m : Bool,
          condSymbolProb ε₁ ε₂ l m i *
            Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀) := by
    funext r; exact condReceivedDensity_def ε₁ ε₂ P₁ P₂ N₀ θ i r
  rw [hfun]
  fun_prop

private lemma measurableSet_decisionRegion1 (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    MeasurableSet (decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ) := by
  rw [decisionRegion1_def]
  have hcont0 := continuous_condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false
  have hcont1 := continuous_condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true
  have heq : {r : ℂ | mlDecode ε₁ ε₂ P₁ P₂ N₀ θ r = true} =
      {r : ℂ | condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r <
        condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r} := by
    ext r
    simp [mlDecode_def]
  rw [heq]
  exact (isOpen_lt hcont0 hcont1).measurableSet

private lemma measurableSet_decisionBoundary (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    MeasurableSet (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ) := by
  rw [decisionBoundary_def]
  have hcont0 := continuous_condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false
  have hcont1 := continuous_condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true
  exact (isClosed_eq hcont0 hcont1).measurableSet

private lemma complexGaussianNoise_real_eq (N₀ : ℝ) {S : Set ℂ} (hS : MeasurableSet S) :
    (complexGaussianNoise N₀).real S =
      ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀))).real
        (toComplex ⁻¹' S) := by
  have hdef : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = toComplex := rfl
  rw [complexGaussianNoise_def, hdef, map_measureReal_apply measurable_toComplex hS]

private lemma gaussianPDFReal_prod_eq {N₀ : ℝ} (hN₀ : 0 < N₀) (x y : ℝ) :
    gaussianPDFReal 0 (halfNoiseVar N₀) x * gaussianPDFReal 0 (halfNoiseVar N₀) y =
      (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (toComplex (x, y)) / N₀) := by
  have hv : (halfNoiseVar N₀ : ℝ) = N₀ / 2 := coe_halfNoiseVar hN₀.le
  simp only [gaussianPDFReal_def, hv]
  have h2v : 2 * (N₀ / 2) = N₀ := by ring
  have h2pv : 2 * Real.pi * (N₀ / 2) = Real.pi * N₀ := by ring
  rw [sub_zero, sub_zero, h2v, h2pv]
  have hsq : Real.sqrt (Real.pi * N₀) * Real.sqrt (Real.pi * N₀) = Real.pi * N₀ :=
    Real.mul_self_sqrt (mul_nonneg Real.pi_nonneg hN₀.le)
  have hnsq : Complex.normSq (toComplex (x, y)) = x ^ 2 + y ^ 2 := by
    simp [Complex.normSq_apply, toComplex, sq]
  rw [hnsq]
  have hexp :
      (√(Real.pi * N₀))⁻¹ * Real.exp (-x ^ 2 / N₀) *
          ((√(Real.pi * N₀))⁻¹ * Real.exp (-y ^ 2 / N₀)) =
      ((√(Real.pi * N₀))⁻¹ * (√(Real.pi * N₀))⁻¹) *
        (Real.exp (-x ^ 2 / N₀) * Real.exp (-y ^ 2 / N₀)) := by ring
  rw [hexp, ← mul_inv, hsq, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_gaussianProd_sub {N₀ : ℝ} (hN₀ : 0 < N₀) (a : ℂ) :
    Integrable (fun p : ℝ × ℝ ↦
      (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (toComplex p - a) / N₀))
      (volume.prod volume) := by
  set v := halfNoiseVar N₀
  have hint0 : Integrable
      (fun q : ℝ × ℝ ↦ gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2)
      (volume.prod volume) :=
    (integrable_gaussianPDFReal 0 v).mul_prod (integrable_gaussianPDFReal 0 v)
  have hsub : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - a.re, p.2 - a.im))
      (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_sub_right volume a.re).prod (measurePreserving_sub_right volume a.im)
  have hint1 : Integrable
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v (p.1 - a.re) * gaussianPDFReal 0 v (p.2 - a.im))
      (volume.prod volume) :=
    (hsub.integrable_comp_emb (Homeomorph.subRight (a.re, a.im)).measurableEmbedding).mpr hint0
  have heq : (fun p : ℝ × ℝ ↦
      (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (toComplex p - a) / N₀)) =
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v (p.1 - a.re) * gaussianPDFReal 0 v (p.2 - a.im)) := by
    funext p
    have hdiff : toComplex (p.1 - a.re, p.2 - a.im) = toComplex p - a := by
      apply Complex.ext <;> simp [toComplex]
    rw [gaussianPDFReal_prod_eq hN₀, hdiff]
  rw [heq]
  exact hint1

private lemma integrable_indicator_gaussianProd_sub {N₀ : ℝ} (hN₀ : 0 < N₀) (a : ℂ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    Integrable (fun p : ℝ × ℝ ↦
      E.indicator (fun r ↦ (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (r - a) / N₀))
        (toComplex p)) (volume.prod volume) := by
  have hcongr : (fun p : ℝ × ℝ ↦
      E.indicator (fun r ↦ (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (r - a) / N₀))
        (toComplex p)) =
      (toComplex ⁻¹' E).indicator (fun p : ℝ × ℝ ↦
        (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (toComplex p - a) / N₀)) := by
    funext p
    by_cases hp : toComplex p ∈ E <;> simp [hp]
  rw [hcongr]
  exact (integrable_gaussianProd_sub hN₀ a).indicator (measurable_toComplex hE)

private lemma complexGaussianNoise_real_add_mem {N₀ : ℝ} (hN₀ : 0 < N₀) (a : ℂ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ E} =
      ∫ p : ℝ × ℝ, E.indicator
        (fun r ↦ (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (r - a) / N₀)) (toComplex p) := by
  have hmeas_shift : MeasurableSet {z : ℂ | a + z ∈ E} := (measurable_const_add a) hE
  rw [complexGaussianNoise_real_eq N₀ hmeas_shift]
  set v := halfNoiseVar N₀
  have hv : v ≠ 0 := halfNoiseVar_ne_zero hN₀
  set B : Set (ℝ × ℝ) := toComplex ⁻¹' {z : ℂ | a + z ∈ E}
  have hB : MeasurableSet B := measurable_toComplex hmeas_shift
  have hprod_eq : ((gaussianReal 0 v).prod (gaussianReal 0 v)) B =
      ∫⁻ p : ℝ × ℝ, B.indicator
        (fun q ↦ ENNReal.ofReal (gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2)) p := by
    rw [Measure.prod_apply_symm hB]
    have hinner : ∀ y : ℝ,
        (gaussianReal 0 v) ((fun x : ℝ ↦ (x, y)) ⁻¹' B) *
          ENNReal.ofReal (gaussianPDFReal 0 v y) =
        ∫⁻ x : ℝ, B.indicator
          (fun q ↦ ENNReal.ofReal (gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2))
          (x, y) ∂volume := by
      intro y
      have hslice : MeasurableSet ((fun x : ℝ ↦ (x, y)) ⁻¹' B) :=
        hB.preimage (measurable_id.prodMk measurable_const)
      rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ hslice,
        ← lintegral_indicator hslice, gaussianPDF_def,
        ← lintegral_mul_const _ ((measurable_gaussianPDFReal 0 v).ennreal_ofReal.indicator hslice)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : (x, y) ∈ B
      · have hx' : x ∈ (fun x : ℝ ↦ (x, y)) ⁻¹' B := hx
        simp [hx, hx', ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
      · have hx' : x ∉ (fun x : ℝ ↦ (x, y)) ⁻¹' B := hx
        simp [hx, hx']
    have hmeas_g : Measurable (fun y : ℝ ↦ (gaussianReal 0 v) ((fun x : ℝ ↦ (x, y)) ⁻¹' B)) :=
      measurable_measure_prodMk_right hB
    rw [gaussianReal_of_var_ne_zero 0 hv]
    have hmeas_g' : Measurable (fun y : ℝ ↦
        (volume.withDensity (gaussianPDF 0 v)) ((fun x : ℝ ↦ (x, y)) ⁻¹' B)) := by
      simpa [← gaussianReal_of_var_ne_zero 0 hv] using hmeas_g
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hmeas_g']
    have hcongr_y :
        (∫⁻ y : ℝ, gaussianPDF 0 v y *
          (volume.withDensity (gaussianPDF 0 v)) ((fun x : ℝ ↦ (x, y)) ⁻¹' B)) =
        ∫⁻ y : ℝ, ∫⁻ x : ℝ, B.indicator
          (fun q ↦ ENNReal.ofReal (gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2))
          (x, y) := by
      refine lintegral_congr fun y ↦ ?_
      rw [← gaussianReal_of_var_ne_zero 0 hv, mul_comm, gaussianPDF_def, hinner y]
    have hmeas_int : Measurable (fun q : ℝ × ℝ ↦ B.indicator
        (fun q ↦ ENNReal.ofReal (gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2)) q) :=
      (((measurable_gaussianPDFReal 0 v).comp measurable_fst).mul
        ((measurable_gaussianPDFReal 0 v).comp measurable_snd)).ennreal_ofReal.indicator hB
    have hswap := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun q : ℝ × ℝ ↦ B.indicator
        (fun q ↦ ENNReal.ofReal (gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2)) q)
      hmeas_int.aemeasurable
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    simpa [Pi.mul_apply, hvol] using hcongr_y.trans hswap.symm
  have hreal_eq : ((gaussianReal 0 v).prod (gaussianReal 0 v)).real B =
      ∫ p : ℝ × ℝ, B.indicator
        (fun q ↦ gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2) p := by
    rw [measureReal_def, hprod_eq]
    have hnonneg : ∀ p : ℝ × ℝ, 0 ≤ B.indicator
        (fun q ↦ gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2) p := fun p ↦
      indicator_nonneg (fun q _ ↦ mul_nonneg (gaussianPDFReal_nonneg 0 v q.1)
        (gaussianPDFReal_nonneg 0 v q.2)) p
    have hcongr : (fun p : ℝ × ℝ ↦ B.indicator
        (fun q ↦ ENNReal.ofReal (gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2)) p) =
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (B.indicator
          (fun q ↦ gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2) p)) := by
      funext p
      by_cases hp : p ∈ B <;> simp [hp]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ hnonneg)]
    · rw [ENNReal.toReal_ofReal (integral_nonneg hnonneg)]
    · exact ((integrable_gaussianPDFReal 0 v).mul_prod
        (integrable_gaussianPDFReal 0 v)).indicator hB
  rw [hreal_eq]
  have hsub : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - a.re, p.2 - a.im))
      (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_sub_right volume a.re).prod (measurePreserving_sub_right volume a.im)
  have hshift :
      (∫ p : ℝ × ℝ, B.indicator
        (fun q ↦ gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2) p) =
      ∫ p : ℝ × ℝ, B.indicator
        (fun q ↦ gaussianPDFReal 0 v q.1 * gaussianPDFReal 0 v q.2)
        (p.1 - a.re, p.2 - a.im) := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol]
    exact (hsub.integral_comp (Homeomorph.subRight (a.re, a.im)).measurableEmbedding
      (fun q : ℝ × ℝ ↦ B.indicator
        (fun p ↦ gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2) q)).symm
  rw [hshift]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hadd_sub : a + toComplex (p.1 - a.re, p.2 - a.im) = toComplex p := by
    apply Complex.ext <;> simp [toComplex]
  have hmem : (p.1 - a.re, p.2 - a.im) ∈ B ↔ toComplex p ∈ E := by
    simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, hadd_sub]
  have hdiff : toComplex (p.1 - a.re, p.2 - a.im) = toComplex p - a := by
    apply Complex.ext <;> simp [toComplex]
  by_cases hp : toComplex p ∈ E
  · have hp' : (p.1 - a.re, p.2 - a.im) ∈ B := hmem.mpr hp
    simp only [indicator_of_mem hp', indicator_of_mem hp]
    rw [gaussianPDFReal_prod_eq hN₀, hdiff]
  · have hp' : (p.1 - a.re, p.2 - a.im) ∉ B := mt hmem.mp hp
    simp [hp', hp]

private lemma integrable_condReceivedDensity {N₀ : ℝ} (hN₀ : 0 < N₀)
    (ε₁ ε₂ P₁ P₂ θ : ℝ) (i : Bool) :
    Integrable (fun p : ℝ × ℝ ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i (toComplex p))
      (volume.prod volume) := by
  have heq : (fun p : ℝ × ℝ ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i (toComplex p)) =
      fun p : ℝ × ℝ ↦
        (condSymbolProb ε₁ ε₂ true true i * ((Real.pi * N₀)⁻¹ *
          Real.exp (-Complex.normSq (toComplex p - combinedSymbol P₁ P₂ θ true true) / N₀)) +
         condSymbolProb ε₁ ε₂ true false i * ((Real.pi * N₀)⁻¹ *
          Real.exp (-Complex.normSq (toComplex p - combinedSymbol P₁ P₂ θ true false) / N₀))) +
        (condSymbolProb ε₁ ε₂ false true i * ((Real.pi * N₀)⁻¹ *
          Real.exp (-Complex.normSq (toComplex p - combinedSymbol P₁ P₂ θ false true) / N₀)) +
         condSymbolProb ε₁ ε₂ false false i * ((Real.pi * N₀)⁻¹ *
          Real.exp (-Complex.normSq (toComplex p - combinedSymbol P₁ P₂ θ false false) / N₀))) := by
    funext p
    simp only [condReceivedDensity_def, Fintype.sum_bool]
    ring
  rw [heq]
  exact (((integrable_gaussianProd_sub hN₀ _).const_mul _).add
      ((integrable_gaussianProd_sub hN₀ _).const_mul _)).add
    (((integrable_gaussianProd_sub hN₀ _).const_mul _).add
      ((integrable_gaussianProd_sub hN₀ _).const_mul _))

private lemma condDecisionErrorProb_eq_integral {N₀ : ℝ} (hN₀ : 0 < N₀)
    (ε₁ ε₂ P₁ P₂ θ : ℝ) {D₁ : Set ℂ} (hD₁ : MeasurableSet D₁) (i : Bool) :
    condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ i =
      ∫ p : ℝ × ℝ, (if i then D₁ᶜ else D₁).indicator
        (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i) (toComplex p) := by
  have hE : MeasurableSet (if i then D₁ᶜ else D₁) := by
    cases i <;> simp [hD₁, hD₁.compl]
  rw [condDecisionErrorProb_def]
  simp_rw [complexGaussianNoise_real_add_mem hN₀ _ hE]
  have hint_term : ∀ l m : Bool,
      Integrable (fun p : ℝ × ℝ ↦ condSymbolProb ε₁ ε₂ l m i *
        (if i then D₁ᶜ else D₁).indicator
          (fun r ↦ (Real.pi * N₀)⁻¹ *
            Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀))
          (toComplex p)) volume :=
    fun l m ↦ (integrable_indicator_gaussianProd_sub hN₀ _ hE).const_mul _
  simp_rw [← integral_const_mul, Fintype.sum_bool]
  rw [← integral_add (hint_term true true) (hint_term true false),
    ← integral_add (hint_term false true) (hint_term false false)]
  have hcomb := (integral_add ((hint_term true true).add (hint_term true false))
    ((hint_term false true).add (hint_term false false))).symm
  simp only [Pi.add_apply] at hcomb
  rw [hcomb]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  by_cases hp : toComplex p ∈ (if i then D₁ᶜ else D₁)
  · simp only [hp, indicator_of_mem, condReceivedDensity_def, Fintype.sum_bool]
    ring
  · simp only [hp, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]

/-! ### Symmetry of ML Error Probability (Eq. 4) -/

private lemma condReceivedDensity_neg (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) (i : Bool) (r : ℂ) :
    condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i (-r) =
      condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ (!i) r := by
  simp only [condReceivedDensity_def]
  congr 1
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  have h00 : combinedSymbol P₁ P₂ θ false false = -combinedSymbol P₁ P₂ θ true true :=
    combinedSymbol_false_false P₁ P₂ θ
  have h10 : combinedSymbol P₁ P₂ θ true false = -combinedSymbol P₁ P₂ θ false true :=
    combinedSymbol_true_false P₁ P₂ θ
  have hn11 : Complex.normSq (-r - combinedSymbol P₁ P₂ θ true true) =
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) := by
    rw [h00, sub_neg_eq_add, ← neg_add', Complex.normSq_neg]
  have hn00 : Complex.normSq (-r - combinedSymbol P₁ P₂ θ false false) =
      Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) := by
    have h1 : -r - combinedSymbol P₁ P₂ θ false false =
        -(r - combinedSymbol P₁ P₂ θ true true) := by rw [h00]; ring
    rw [h1, Complex.normSq_neg]
  have hn10 : Complex.normSq (-r - combinedSymbol P₁ P₂ θ true false) =
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) := by
    have h1 : -r - combinedSymbol P₁ P₂ θ true false =
        -(r - combinedSymbol P₁ P₂ θ false true) := by rw [h10]; ring
    rw [h1, Complex.normSq_neg]
  have hn01 : Complex.normSq (-r - combinedSymbol P₁ P₂ θ false true) =
      Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) := by
    have h1 : -r - combinedSymbol P₁ P₂ θ false true =
        -(r - combinedSymbol P₁ P₂ θ true false) := by rw [h10]; ring
    rw [h1, Complex.normSq_neg]
  have hp11 : condSymbolProb ε₁ ε₂ true true i = condSymbolProb ε₁ ε₂ false false (!i) := by
    simpa using (condSymbolProb_not ε₁ ε₂ true true i).symm
  have hp10 : condSymbolProb ε₁ ε₂ true false i = condSymbolProb ε₁ ε₂ false true (!i) := by
    simpa using (condSymbolProb_not ε₁ ε₂ true false i).symm
  have hp01 : condSymbolProb ε₁ ε₂ false true i = condSymbolProb ε₁ ε₂ true false (!i) := by
    simpa using (condSymbolProb_not ε₁ ε₂ false true i).symm
  have hp00 : condSymbolProb ε₁ ε₂ false false i = condSymbolProb ε₁ ε₂ true true (!i) := by
    simpa using (condSymbolProb_not ε₁ ε₂ false false i).symm
  rw [hn11, hn00, hn10, hn01, hp11, hp10, hp01, hp00]
  ring

private lemma slice_decisionBoundary_countable {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hN₀ : 0 < N₀)
    (θ : ℝ) (a : ℂ) (y : ℝ) :
    {x : ℝ | a + toComplex (x, y) ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ}.Countable := by
  set φ : ℝ → ℝ := fun x ↦
    condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (a + toComplex (x, y)) -
      condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (a + toComplex (x, y))
  have hset : {x : ℝ | a + toComplex (x, y) ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ} =
      {x : ℝ | φ x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, decisionBoundary_def, φ, sub_eq_zero]
    exact eq_comm.symm
  rw [hset]
  have han : AnalyticOnNhd ℝ φ univ := by
    have hnsq : ∀ (b : ℂ) (x : ℝ),
        Complex.normSq (a + toComplex (x, y) - b) =
          (a.re + x - b.re) ^ 2 + (a.im + y - b.im) ^ 2 := by
      intro b x
      simp [Complex.normSq_apply, toComplex, sq]
    have hrew : φ = fun x ↦
        (Real.pi * N₀)⁻¹ *
          ∑ l : Bool, ∑ m : Bool,
            condSymbolProb ε₁ ε₂ l m true *
              Real.exp (-((a.re + x - (combinedSymbol P₁ P₂ θ l m).re) ^ 2 +
                (a.im + y - (combinedSymbol P₁ P₂ θ l m).im) ^ 2) / N₀) -
        (Real.pi * N₀)⁻¹ *
          ∑ l : Bool, ∑ m : Bool,
            condSymbolProb ε₁ ε₂ l m false *
              Real.exp (-((a.re + x - (combinedSymbol P₁ P₂ θ l m).re) ^ 2 +
                (a.im + y - (combinedSymbol P₁ P₂ θ l m).im) ^ 2) / N₀) := by
      funext x
      simp only [φ, condReceivedDensity_def, hnsq]
    rw [hrew]
    intro x _
    fun_prop
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hne
  · exfalso
    set K₀ := weightK0 ε₁ ε₂ P₁ P₂ N₀ θ
    set K₁ := weightK1 ε₁ ε₂ P₁ P₂ N₀ θ
    have hK0 : 0 < K₀ := weightK0_pos hε₁₂ θ
    have hK1 : 0 < K₁ := weightK1_pos hε₁₂ hε₂ θ
    set γ := (K₀ - K₁) / (K₀ + K₁)
    have hγ_abs : |γ| < 1 := by
      rw [abs_div, abs_of_pos (add_pos hK0 hK1), div_lt_one (add_pos hK0 hK1), abs_lt]
      constructor <;> linarith
    set η := (1 + |γ|) / 2
    have hη_gt : -1 < η := by dsimp [η]; linarith [abs_nonneg γ]
    have hη_lt : η < 1 := by dsimp [η]; linarith
    set t := Real.artanh η
    have ht : Real.tanh t = η := Real.tanh_artanh ⟨hη_gt, hη_lt⟩
    have hcA : 0 < 2 * Real.sqrt P₁ / N₀ :=
      div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hP₁)) hN₀
    set x₀ := (t - projA P₁ N₀ a) / (2 * Real.sqrt P₁ / N₀)
    set r₀ := a + toComplex (x₀, y)
    have hA_eq : projA P₁ N₀ r₀ = t := by
      have ha_re : projA P₁ N₀ a = 2 * (a.re * Real.sqrt P₁) / N₀ := by
        simp [projA_def, sensor1Symbol_true, Complex.conj_ofReal]
      have hr_re : projA P₁ N₀ r₀ = 2 * ((a.re + x₀) * Real.sqrt P₁) / N₀ := by
        simp [r₀, projA_def, sensor1Symbol_true, Complex.conj_ofReal, toComplex]
      rw [hr_re]
      have h1 : 2 * ((a.re + x₀) * Real.sqrt P₁) / N₀ =
          projA P₁ N₀ a + x₀ * (2 * Real.sqrt P₁ / N₀) := by
        rw [ha_re]; ring
      rw [h1]
      simp only [x₀, div_mul_cancel₀ _ hcA.ne']
      ring
    have hB_le : Real.tanh (projB P₂ N₀ θ r₀) * γ ≤ |γ| := by
      have htb : |Real.tanh (projB P₂ N₀ θ r₀)| ≤ 1 :=
        (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
      calc
        Real.tanh (projB P₂ N₀ θ r₀) * γ ≤ |Real.tanh (projB P₂ N₀ θ r₀) * γ| := le_abs_self _
        _ = |Real.tanh (projB P₂ N₀ θ r₀)| * |γ| := abs_mul _ _
        _ ≤ 1 * |γ| := mul_le_mul_of_nonneg_right htb (abs_nonneg γ)
        _ = |γ| := one_mul _
    have hmem1 : r₀ ∈ decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ := by
      rw [mem_decisionRegion1_iff_tanh hε₁₂ hε₂ hN₀, hA_eq, ht, gt_iff_lt]
      have hη_gt_γ : |γ| < η := by simp only [η]; linarith
      linarith
    have hlt : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r₀ <
        condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r₀ := by
      rw [decisionRegion1_def, Set.mem_ofPred_eq, mlDecode_def, decide_eq_true_iff] at hmem1
      exact hmem1
    have hz0 : φ x₀ = 0 := hzero (mem_univ x₀)
    simp only [φ, sub_eq_zero] at hz0
    linarith
  · have hdisc : IsDiscrete {x : ℝ | φ x = 0} := by
      simpa using isDiscrete_of_codiscreteWithin (U := univ) (s := {x : ℝ | φ x = 0}) hne
    have hclosed : IsClosed {x : ℝ | φ x = 0} :=
      isClosed_eq (continuousOn_univ.mp han.continuousOn) continuous_const
    have heq_union : {x : ℝ | φ x = 0} =
        ⋃ n : ℕ, (Icc (-(n : ℝ)) n) ∩ {x : ℝ | φ x = 0} := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Icc]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      rw [abs_le] at hn
      exact ⟨n, ⟨hn.1, hn.2⟩, hx⟩
    rw [heq_union]
    refine Set.countable_iUnion fun n ↦ ?_
    have hlind : IsLindelof ((Icc (-(n : ℝ)) n) ∩ {x : ℝ | φ x = 0}) :=
      isCompact_Icc.isLindelof.inter_right hclosed
    exact @IsLindelof.countable _ _ _ hlind
      (isDiscrete_iff_discreteTopology.mp (hdisc.mono inter_subset_right))

/-- The ML decision boundary has zero $\mathcal{CN}(a, N_0)$ probability for any $a \in \mathbb{C}$.
-/
theorem complexGaussianNoise_real_decisionBoundary_add {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hN₀ : 0 < N₀)
    (θ : ℝ) (a : ℂ) :
    (complexGaussianNoise N₀).real
      {z : ℂ | a + z ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ} = 0 := by
  rw [complexGaussianNoise_real_add_mem hN₀ a (measurableSet_decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ)]
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
        (fun r ↦ (Real.pi * N₀)⁻¹ * Real.exp (-Complex.normSq (r - a) / N₀)) (toComplex p))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← hvol]
    exact integrable_indicator_gaussianProd_sub hN₀ a
      (measurableSet_decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ)
  rw [hvol, MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  refine integral_eq_zero_of_ae ?_
  have hcnt : {x : ℝ | toComplex (x, y) ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ}.Countable := by
    simpa using slice_decisionBoundary_countable hε₁₂ hε₂ hP₁ hN₀ θ 0 y
  have hnull : (volume : Measure ℝ)
      {x : ℝ | toComplex (x, y) ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ} = 0 :=
    hcnt.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx' : toComplex (x, y) ∉ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ := by
    simpa using hx
  simp [hx']

/-- Equation (4) of `arXiv:2305.19462v1`: under uniform binary source $X$,
the ML error probability reduces by symmetry to
$P_e(\theta) = \Pr(R \in \mathcal{D}_0(\theta) \mid X = 1)$. -/
theorem mlErrorProb_eq_cond_true {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ =
      condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ (decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ) true := by
  rw [mlErrorProb_def, decisionErrorProb_def]
  set D₁ := decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ
  have hD₁ : MeasurableSet D₁ := measurableSet_decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ
  have hB : MeasurableSet (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ) :=
    measurableSet_decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ
  have hsym : condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ false =
      condDecisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ true := by
    rw [condDecisionErrorProb_eq_integral hN₀ ε₁ ε₂ P₁ P₂ θ hD₁ false,
      condDecisionErrorProb_eq_integral hN₀ ε₁ ε₂ P₁ P₂ θ hD₁ true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg_pres : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.1, -p.2))
        (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    have hch :
        (∫ p : ℝ × ℝ, D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p)) =
        ∫ p : ℝ × ℝ, D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
          (toComplex (-p.1, -p.2)) :=
      (hneg_pres.integral_comp (Homeomorph.neg (ℝ × ℝ)).measurableEmbedding
        (fun p : ℝ × ℝ ↦ D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
          (toComplex p))).symm
    rw [hch]
    have hbound_zero :
        (∫ p : ℝ × ℝ, (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
          (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) = 0 := by
      have hb0 : ∀ l m : Bool, (complexGaussianNoise N₀).real
          {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ} = 0 :=
        fun l m ↦ complexGaussianNoise_real_decisionBoundary_add hε₁₂ hε₂ hP₁ hN₀ θ _
      have hsum : ∑ l : Bool, ∑ m : Bool, condSymbolProb ε₁ ε₂ l m true *
          (complexGaussianNoise N₀).real
            {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ} = 0 := by
        simp [hb0]
      simp_rw [complexGaussianNoise_real_add_mem hN₀ _ hB] at hsum
      have hint_b : ∀ l m : Bool, Integrable (fun p : ℝ × ℝ ↦ condSymbolProb ε₁ ε₂ l m true *
          (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
            (fun r ↦ (Real.pi * N₀)⁻¹ *
              Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀))
            (toComplex p)) volume :=
        fun l m ↦ (integrable_indicator_gaussianProd_sub hN₀ _ hB).const_mul _
      simp_rw [← integral_const_mul, Fintype.sum_bool] at hsum
      rw [← integral_add (hint_b true true) (hint_b true false),
        ← integral_add (hint_b false true) (hint_b false false)] at hsum
      have hcomb := (integral_add ((hint_b true true).add (hint_b true false))
        ((hint_b false true).add (hint_b false false))).symm
      simp only [Pi.add_apply] at hcomb
      rw [hcomb] at hsum
      have hfun : (fun p : ℝ × ℝ ↦ (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
          (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) =
          fun p ↦ (condSymbolProb ε₁ ε₂ true true true *
              (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
                (fun r ↦ (Real.pi * N₀)⁻¹ *
                  Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) / N₀))
                (toComplex p) +
            condSymbolProb ε₁ ε₂ true false true *
              (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
                (fun r ↦ (Real.pi * N₀)⁻¹ *
                  Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) / N₀))
                (toComplex p)) +
           (condSymbolProb ε₁ ε₂ false true true *
              (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
                (fun r ↦ (Real.pi * N₀)⁻¹ *
                  Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) / N₀))
                (toComplex p) +
            condSymbolProb ε₁ ε₂ false false true *
              (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
                (fun r ↦ (Real.pi * N₀)⁻¹ *
                  Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) / N₀))
                (toComplex p)) := by
        funext p
        by_cases hp : toComplex p ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ
        · simp only [hp, indicator_of_mem, condReceivedDensity_def, Fintype.sum_bool]
          ring
        · simp only [hp, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
      rw [hfun, hsum]
    have hae :
        (fun p : ℝ × ℝ ↦ D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
          (toComplex (-p.1, -p.2)) +
          (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
            (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) =
        (fun p : ℝ × ℝ ↦ D₁ᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true)
          (toComplex p)) := by
      funext p
      set r := toComplex p
      have hneg_c : toComplex (-p.1, -p.2) = -r := by
        apply Complex.ext <;> simp [r, toComplex]
      rw [hneg_c]
      have hfd0 : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (-r) =
          condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r := by
        simpa using condReceivedDensity_neg ε₁ ε₂ P₁ P₂ N₀ θ false r
      have hfd1 : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (-r) =
          condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r := by
        simpa using condReceivedDensity_neg ε₁ ε₂ P₁ P₂ N₀ θ true r
      have hmem_neg : -r ∈ D₁ ↔
          condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r <
            condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r := by
        simp [D₁, decisionRegion1_def, mlDecode_def, hfd0, hfd1]
      have hmem_c : r ∈ D₁ᶜ ↔
          condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r ≤
            condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r := by
        simp [D₁, decisionRegion1_def, mlDecode_def]
      rcases lt_trichotomy (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r)
          (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r) with hlt | heq | hgt
      · have h1 : -r ∈ D₁ := hmem_neg.mpr hlt
        have h2 : r ∈ D₁ᶜ := hmem_c.mpr hlt.le
        have h3 : r ∉ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ := by
          simp [decisionBoundary_def, hlt.ne']
        simp [h1, h2, h3, hfd0]
      · have h1 : -r ∉ D₁ := by simp [hmem_neg, heq]
        have h2 : r ∈ D₁ᶜ := hmem_c.mpr heq.le
        have h3 : r ∈ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ := by
          simp [decisionBoundary_def, heq.symm]
        simp [h1, h2, h3]
      · have h1 : -r ∉ D₁ := by simp [hmem_neg, hgt.asymm]
        have h2 : r ∉ D₁ᶜ := by simp [hmem_c, hgt]
        have h3 : r ∉ decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ := by
          simp [decisionBoundary_def, hgt.ne]
        simp [h1, h2, h3]
    have hind : ∀ (E : Set ℂ) (f : ℂ → ℝ),
        (fun p : ℝ × ℝ ↦ E.indicator f (toComplex p)) =
        (toComplex ⁻¹' E).indicator (fun p ↦ f (toComplex p)) := fun E f ↦
      funext fun p ↦ by by_cases hp : toComplex p ∈ E <;> simp [hp]
    have hint_lhs : Integrable (fun p : ℝ × ℝ ↦
        D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
          (toComplex (-p.1, -p.2))) (volume.prod volume) := by
      have hcomp : (fun p : ℝ × ℝ ↦ D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
          (toComplex (-p.1, -p.2))) =
          (fun p : ℝ × ℝ ↦ D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
            (toComplex p)) ∘ (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) := rfl
      rw [hcomp]
      refine (hneg_pres.integrable_comp_emb (Homeomorph.neg (ℝ × ℝ)).measurableEmbedding).mpr ?_
      rw [hind D₁ _]
      exact (integrable_condReceivedDensity hN₀ ε₁ ε₂ P₁ P₂ θ false).indicator
        (measurable_toComplex hD₁)
    have hint_b : Integrable (fun p : ℝ × ℝ ↦
        (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
          (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) (volume.prod volume) := by
      rw [hind (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ) _]
      exact (integrable_condReceivedDensity hN₀ ε₁ ε₂ P₁ P₂ θ true).indicator
        (measurable_toComplex hB)
    calc
      (∫ p : ℝ × ℝ, D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
          (toComplex (-p.1, -p.2)))
        = (∫ p : ℝ × ℝ, D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
            (toComplex (-p.1, -p.2))) +
          ∫ p : ℝ × ℝ, (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
            (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p) := by
          rw [hbound_zero, add_zero]
      _ = ∫ p : ℝ × ℝ, (D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
            (toComplex (-p.1, -p.2)) +
            (decisionBoundary ε₁ ε₂ P₁ P₂ N₀ θ).indicator
              (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) :=
          (integral_add hint_lhs hint_b).symm
      _ = ∫ p : ℝ × ℝ, D₁ᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true)
            (toComplex p) := by
          rw [hae]
  rw [hsym]
  ring

/-! ### ML Optimality and Information-Theoretic Lower Bound -/

/-- Maximum-likelihood decoding minimizes average error probability over all measurable
decision regions $D_1 \subseteq \mathbb{C}$. -/
theorem mlErrorProb_le_decisionErrorProb {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hN₀ : 0 < N₀) (θ : ℝ) {D₁ : Set ℂ} (hD₁ : MeasurableSet D₁) :
    mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ ≤ decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ := by
  rw [mlErrorProb_def, decisionErrorProb_def, decisionErrorProb_def]
  set D_ml := decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ
  have hD_ml : MeasurableSet D_ml := measurableSet_decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ
  rw [condDecisionErrorProb_eq_integral hN₀ ε₁ ε₂ P₁ P₂ θ hD_ml false,
    condDecisionErrorProb_eq_integral hN₀ ε₁ ε₂ P₁ P₂ θ hD_ml true,
    condDecisionErrorProb_eq_integral hN₀ ε₁ ε₂ P₁ P₂ θ hD₁ false,
    condDecisionErrorProb_eq_integral hN₀ ε₁ ε₂ P₁ P₂ θ hD₁ true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hint0 : Integrable (fun p : ℝ × ℝ ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (toComplex p))
      (volume.prod volume) := integrable_condReceivedDensity hN₀ ε₁ ε₂ P₁ P₂ θ false
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (toComplex p))
      (volume.prod volume) := integrable_condReceivedDensity hN₀ ε₁ ε₂ P₁ P₂ θ true
  have hind : ∀ (E : Set ℂ) (f : ℂ → ℝ),
      (fun p : ℝ × ℝ ↦ E.indicator f (toComplex p)) =
      (toComplex ⁻¹' E).indicator (fun p ↦ f (toComplex p)) := fun E f ↦
    funext fun p ↦ by by_cases hp : toComplex p ∈ E <;> simp [hp]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hsum_ml :
      (∫ p : ℝ × ℝ, D_ml.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p)) +
      (∫ p : ℝ × ℝ, D_mlᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) =
      ∫ p : ℝ × ℝ, (D_ml.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p) +
        D_mlᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) := by
    have h1 := hind D_ml (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
    have h2 := hind (D_mlᶜ) (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true)
    rw [h1, h2]
    have hadd := (integral_add
      (by simpa [← hvol] using hint0.indicator (measurable_toComplex hD_ml))
      (by simpa [← hvol] using hint1.indicator (measurable_toComplex hD_ml.compl))).symm
    have hfun : (fun p : ℝ × ℝ ↦
        (toComplex ⁻¹' D_ml).indicator
          (fun q ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (toComplex q)) p +
        (toComplex ⁻¹' D_mlᶜ).indicator
          (fun q ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (toComplex q)) p) =
        fun p : ℝ × ℝ ↦
          D_ml.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p) +
          D_mlᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p) := by
      funext p; simp only [← h1, ← h2]
    simpa [← hfun] using hadd
  have hsum_D :
      (∫ p : ℝ × ℝ, D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p)) +
      (∫ p : ℝ × ℝ, D₁ᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) =
      ∫ p : ℝ × ℝ, (D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p) +
        D₁ᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) := by
    have h1 := hind D₁ (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false)
    have h2 := hind (D₁ᶜ) (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true)
    rw [h1, h2]
    have hadd := (integral_add
      (by simpa [← hvol] using hint0.indicator (measurable_toComplex hD₁))
      (by simpa [← hvol] using hint1.indicator (measurable_toComplex hD₁.compl))).symm
    have hfun : (fun p : ℝ × ℝ ↦
        (toComplex ⁻¹' D₁).indicator
          (fun q ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (toComplex q)) p +
        (toComplex ⁻¹' D₁ᶜ).indicator
          (fun q ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (toComplex q)) p) =
        fun p : ℝ × ℝ ↦
          D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p) +
          D₁ᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p) := by
      funext p; simp only [← h1, ← h2]
    simpa [← hfun] using hadd
  rw [← mul_add, ← mul_add, hsum_ml, hsum_D]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun p ↦ ?_) (by norm_num)
  · have heq : (fun p : ℝ × ℝ ↦
        D_ml.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p) +
        D_mlᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) =
        (toComplex ⁻¹' D_ml).indicator
          (fun p ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (toComplex p)) +
        (toComplex ⁻¹' D_mlᶜ).indicator
          (fun p ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (toComplex p)) := by
      funext p; simp only [Pi.add_apply, ← hind]
    rw [heq]
    exact (hint0.indicator (measurable_toComplex hD_ml)).add
      (hint1.indicator (measurable_toComplex hD_ml.compl))
  · have heq : (fun p : ℝ × ℝ ↦
        D₁.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false) (toComplex p) +
        D₁ᶜ.indicator (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true) (toComplex p)) =
        (toComplex ⁻¹' D₁).indicator
          (fun p ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false (toComplex p)) +
        (toComplex ⁻¹' D₁ᶜ).indicator
          (fun p ↦ condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true (toComplex p)) := by
      funext p; simp only [Pi.add_apply, ← hind]
    rw [heq]
    exact (hint0.indicator (measurable_toComplex hD₁)).add
      (hint1.indicator (measurable_toComplex hD₁.compl))
  · set r := toComplex p
    by_cases h1 : r ∈ D_ml <;> by_cases h2 : r ∈ D₁
    · simp [h1, h2]
    · have hlt : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r <
          condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r := by
        simpa [D_ml, decisionRegion1_def, mlDecode_def] using h1
      simp [h1, h2, hlt.le]
    · have hge : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r ≤
          condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r := by
        simpa [D_ml, decisionRegion1_def, mlDecode_def] using h1
      simp [h1, h2, hge]
    · simp [h1, h2]

/-- Information-theoretic lower bound: for any measurable decision region
$D_1 \subseteq \mathbb{C}$, the error probability is at least $\epsilon_1$ (the error rate of
decoding directly from sensor 1). -/
theorem eps1_le_decisionErrorProb {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 2) (_hN₀ : 0 < N₀)
    (θ : ℝ) {D₁ : Set ℂ} (hD₁ : MeasurableSet D₁) :
    ε₁ ≤ decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ D₁ := by
  have := isProbabilityMeasure_complexGaussianNoise N₀
  rw [decisionErrorProb_def, condDecisionErrorProb_def, condDecisionErrorProb_def]
  have hunit : ∀ a : ℂ, (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ univ} = 1 := by
    intro a
    simp [measureReal_def]
  have hbound_lm : ∀ l m : Bool,
      min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true) ≤
        condSymbolProb ε₁ ε₂ l m false *
          (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ D₁} +
        condSymbolProb ε₁ ε₂ l m true *
          (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ D₁ᶜ} := by
    intro l m
    set a := combinedSymbol P₁ P₂ θ l m
    have hp0 : 0 ≤ condSymbolProb ε₁ ε₂ l m false := by
      cases l <;> cases m <;> simp only [condSymbolProb_def] <;>
        exact mul_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    have hp1 : 0 ≤ condSymbolProb ε₁ ε₂ l m true := by
      cases l <;> cases m <;> simp only [condSymbolProb_def] <;>
        exact mul_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    have hS1 : MeasurableSet {z : ℂ | a + z ∈ D₁} := (measurable_const_add a) hD₁
    have hS0 : MeasurableSet {z : ℂ | a + z ∈ D₁ᶜ} := (measurable_const_add a) hD₁.compl
    have hunion : {z : ℂ | a + z ∈ D₁} ∪ {z : ℂ | a + z ∈ D₁ᶜ} = univ := by
      ext z; simp [em]
    have hdisj : Disjoint {z : ℂ | a + z ∈ D₁} {z : ℂ | a + z ∈ D₁ᶜ} := by
      rw [Set.disjoint_left]; intro z hz1 hz0; exact hz0 hz1
    have hsum_prob :
        (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} = 1 := by
      rw [← measureReal_union hdisj hS0, hunion]
      simp [measureReal_def]
    have hq1_nn : 0 ≤ (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} := measureReal_nonneg
    have hq0_nn : 0 ≤ (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} := measureReal_nonneg
    calc
      min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true)
        = min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true) *
            ((complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
              (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ}) := by
            rw [hsum_prob, mul_one]
      _ = min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true) *
            (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true) *
            (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} := by ring
      _ ≤ condSymbolProb ε₁ ε₂ l m false *
            (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          condSymbolProb ε₁ ε₂ l m true *
            (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hq1_nn)
              (mul_le_mul_of_nonneg_right (min_le_right _ _) hq0_nn)
  have hmin_sum :
      ∑ l : Bool, ∑ m : Bool,
        min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true) = 2 * ε₁ := by
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hle1 : ε₁ * ε₂ ≤ (1 - ε₁) * (1 - ε₂) := by nlinarith
    have hle2 : ε₁ * (1 - ε₂) ≤ (1 - ε₁) * ε₂ := by nlinarith
    have m11 : min (condSymbolProb ε₁ ε₂ true true false)
        (condSymbolProb ε₁ ε₂ true true true) = ε₁ * ε₂ := by
      have h0 : condSymbolProb ε₁ ε₂ true true false = ε₁ * ε₂ := by
        simp [condSymbolProb_def]
      have h1 : condSymbolProb ε₁ ε₂ true true true = (1 - ε₁) * (1 - ε₂) := by
        simp [condSymbolProb_def]
      rw [h0, h1]
      exact min_eq_left hle1
    have m10 : min (condSymbolProb ε₁ ε₂ true false false)
        (condSymbolProb ε₁ ε₂ true false true) = ε₁ * (1 - ε₂) := by
      have h0 : condSymbolProb ε₁ ε₂ true false false = ε₁ * (1 - ε₂) := by
        simp [condSymbolProb_def]
      have h1 : condSymbolProb ε₁ ε₂ true false true = (1 - ε₁) * ε₂ := by
        simp [condSymbolProb_def]
      rw [h0, h1]
      exact min_eq_left hle2
    have m01 : min (condSymbolProb ε₁ ε₂ false true false)
        (condSymbolProb ε₁ ε₂ false true true) = ε₁ * (1 - ε₂) := by
      have h0 : condSymbolProb ε₁ ε₂ false true false = (1 - ε₁) * ε₂ := by
        simp [condSymbolProb_def]
      have h1 : condSymbolProb ε₁ ε₂ false true true = ε₁ * (1 - ε₂) := by
        simp [condSymbolProb_def]
      rw [h0, h1]
      exact min_eq_right hle2
    have m00 : min (condSymbolProb ε₁ ε₂ false false false)
        (condSymbolProb ε₁ ε₂ false false true) = ε₁ * ε₂ := by
      have h0 : condSymbolProb ε₁ ε₂ false false false = (1 - ε₁) * (1 - ε₂) := by
        simp [condSymbolProb_def]
      have h1 : condSymbolProb ε₁ ε₂ false false true = ε₁ * ε₂ := by
        simp [condSymbolProb_def]
      rw [h0, h1]
      exact min_eq_right hle1
    rw [m11, m10, m01, m00]
    ring
  calc
    ε₁ = (1 / 2 : ℝ) * (2 * ε₁) := by ring
    _ = (1 / 2 : ℝ) * ∑ l : Bool, ∑ m : Bool,
          min (condSymbolProb ε₁ ε₂ l m false) (condSymbolProb ε₁ ε₂ l m true) := by
          rw [hmin_sum]
    _ ≤ (1 / 2 : ℝ) * ∑ l : Bool, ∑ m : Bool,
          (condSymbolProb ε₁ ε₂ l m false *
            (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ D₁} +
           condSymbolProb ε₁ ε₂ l m true *
            (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ D₁ᶜ}) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ hbound_lm l m
    _ = (1 / 2 : ℝ) * ∑ l : Bool, ∑ m : Bool,
          condSymbolProb ε₁ ε₂ l m false *
            (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ D₁} +
        (1 / 2 : ℝ) * ∑ l : Bool, ∑ m : Bool,
          condSymbolProb ε₁ ε₂ l m true *
            (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ l m + z ∈ D₁ᶜ} := by
          simp only [Finset.sum_add_distrib]
          ring

/-- Information-theoretic lower bound $\epsilon_1 \le P_e(\theta)$ for ML decoding. -/
theorem eps1_le_mlErrorProb {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 2) (hN₀ : 0 < N₀) (θ : ℝ) :
    ε₁ ≤ mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ :=
  eps1_le_decisionErrorProb hε₁ hε₁₂ hε₂ hN₀ θ
    (measurableSet_decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ)

end Papers.arxiv_2305_19462

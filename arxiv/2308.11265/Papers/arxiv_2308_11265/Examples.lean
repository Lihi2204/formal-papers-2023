module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2308_11265.Defs

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Concrete Inhabitation and Residual Block Correlation Counterexample

This module constructs an explicit, nontrivial probability space carrying a causal finite-variance
noise-corrupted $\mathrm{PAR}(1)$ process with period $T = 2$ and unit-variance i.i.d.
Rademacher innovations and additive noise, and proves that adjacent $T$-dimensional residual blocks
$\mathbf{R}_0$ and $\mathbf{R}_1$ have nonzero cross-covariance $\mathrm{Cov}((\mathbf{R}_0)_1,
(\mathbf{R}_1)_0) = -1/2 \neq 0$.

## Main declarations

- `Papers.arxiv_2308_11265.exOmega`, `Papers.arxiv_2308_11265.exMeasure`,
  `Papers.arxiv_2308_11265.exInnov`, `Papers.arxiv_2308_11265.exNoise`: product Rademacher
  probability space $(\mathbb{Z} \to \mathrm{Bool}) \times (\mathbb{Z} \to \mathrm{Bool})$
  with independent i.i.d. zero-mean unit-variance innovation and noise sequences.
- `Papers.arxiv_2308_11265.exPhi`, `Papers.arxiv_2308_11265.exPureX`,
  `Papers.arxiv_2308_11265.exObsY`, `Papers.arxiv_2308_11265.ex_isNoiseCorruptedPAR`:
  concrete $\mathrm{PAR}(1)$ model with $T = 2$, $\phi_1(1) = 1/2$, $\phi_1(2) = 0$, and
  $\sigma_\xi^2 = \sigma_Z^2 = 1$, proving intended-domain inhabitation.
- `Papers.arxiv_2308_11265.ex_cov_residualVec_zero_one`,
  `Papers.arxiv_2308_11265.ex_cov_residualVec_zero_one_ne_zero`: exact computation
  $\mathrm{Cov}((\mathbf{R}_0)_1, (\mathbf{R}_1)_0) = -1/2 \neq 0$, refuting the claim in
  Section 2 (Eq. (6)) that $\mathbb{E}(\mathbf{R}_n \mathbf{R}_m') = 0$ for all $n \neq m$ and
  that $\{\mathbf{R}_n\}$ are i.i.d.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Section 2, Eqs. (1)–(2): `exOmega`, `exMeasure`, `exInnov`,
  `exNoise`, `exPhi`, `exPureX`, `exObsY`, and `ex_isNoiseCorruptedPAR`.
- Section 2, Eqs. (5)–(6): `ex_residual_eq`, `ex_cov_residualVec_zero_one`, and
  `ex_cov_residualVec_zero_one_ne_zero`.

## Formalization notes

See `Papers/arxiv_2308_11265/README.md` (`## Formalization Notes`):
`ex_cov_residualVec_zero_one_ne_zero` provides a concrete counterexample under all standing model
assumptions ($0 < p = 1 < T = 2$, $\sigma_\xi^2 = \sigma_Z^2 = 1 > 0$) to Section 2 (Eq. (6)),
which states that $\mathbb{E}(\mathbf{R}_n \mathbf{R}_m') = 0$ for all $n \neq m$ and that the
$T$-dimensional residual blocks $\{\mathbf{R}_n\}$ form an i.i.d. sequence.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Product Rademacher Probability Space -/

section ProductRademacherSpace

/-- Sample space $(\mathbb{Z} \to \mathrm{Bool}) \times (\mathbb{Z} \to \mathrm{Bool})$ carrying
independent two-sided Rademacher sequences for innovations and additive noise. -/
abbrev exOmega : Type :=
  (ℤ → Bool) × (ℤ → Bool)

/-- The sample space `exOmega` has at least two distinct sample paths. -/
instance instNontrivialExOmega : Nontrivial exOmega :=
  ⟨⟨(fun _ ↦ true, fun _ ↦ true), (fun _ ↦ false, fun _ ↦ false),
    fun h ↦ by cases congrFun (Prod.mk.inj h).1 0⟩⟩

/-- Symmetric Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Fair Bernoulli probability measure on `Bool`. -/
noncomputable def exCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- `exCoinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureExCoinMeasure : IsProbabilityMeasure exCoinMeasure := by
  unfold exCoinMeasure
  infer_instance

/-- Two-sided infinite product of fair Bernoulli measures on `ℤ → Bool`. -/
noncomputable def exSeqMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ exCoinMeasure

/-- `exSeqMeasure` is a probability measure. -/
instance instIsProbabilityMeasureExSeqMeasure : IsProbabilityMeasure exSeqMeasure := by
  unfold exSeqMeasure
  infer_instance

/-- Product probability measure on `exOmega = (ℤ → Bool) × (ℤ → Bool)`. -/
noncomputable def exMeasure : Measure exOmega :=
  exSeqMeasure.prod exSeqMeasure

/-- `exMeasure` is a probability measure. -/
instance instIsProbabilityMeasureExMeasure : IsProbabilityMeasure exMeasure := by
  unfold exMeasure
  infer_instance

/-- Innovation sequence $\xi_t(\omega_1, \omega_2) = \mathrm{boolSign}(\omega_1(t))$. -/
def exInnov (t : ℤ) (ω : exOmega) : ℝ :=
  boolSign (ω.1 t)

/-- Additive noise sequence $Z_t(\omega_1, \omega_2) = \mathrm{boolSign}(\omega_2(t))$. -/
def exNoise (t : ℤ) (ω : exOmega) : ℝ :=
  boolSign (ω.2 t)

private lemma integral_exCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂exCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [integral_fintype, Fintype.sum_bool]
  · have htrue : exCoinMeasure.real {true} = 1 / 2 := by
      simp [Measure.real, exCoinMeasure, bernoulliMeasure_def]
    have hfalse : exCoinMeasure.real {false} = 1 / 2 := by
      simp [Measure.real, exCoinMeasure, bernoulliMeasure_def, unitInterval.coe_symm_eq]
      norm_num
    rw [smul_eq_mul, smul_eq_mul, htrue, hfalse]
  · exact Integrable.of_finite

private lemma integral_boolSign : ∫ b, boolSign b ∂exCoinMeasure = 0 := by
  rw [integral_exCoinMeasure]
  simp [boolSign]

private lemma integral_boolSign_sq : ∫ b, (boolSign b) ^ 2 ∂exCoinMeasure = 1 := by
  rw [integral_exCoinMeasure]
  simp [boolSign]
  norm_num

private lemma memLp_boolSign : MemLp boolSign 2 exCoinMeasure :=
  MemLp.of_bound (measurable_from_top.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [boolSign])

private lemma variance_boolSign : Var[boolSign; exCoinMeasure] = 1 := by
  rw [variance_eq_sub memLp_boolSign]
  simp only [Pi.pow_apply]
  rw [integral_boolSign, integral_boolSign_sq]
  norm_num

private lemma measurePreserving_seqEval (t : ℤ) :
    MeasurePreserving (fun s : ℤ → Bool ↦ s t) exSeqMeasure exCoinMeasure where
  measurable := measurable_pi_apply t
  map_eq := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply t) hS]
    have hpre : (fun s : ℤ → Bool ↦ s t) ⁻¹' S =
        (↑({t} : Finset ℤ) : Set ℤ).pi (fun _ ↦ S) := by
      ext s
      simp
    have hpi := Measure.infinitePi_pi (μ := fun _ : ℤ ↦ exCoinMeasure) (s := {t})
      (t := fun _ ↦ S) (fun _ _ ↦ hS)
    rw [hpre, exSeqMeasure, hpi]
    simp

private lemma measurePreserving_fst_prod :
    MeasurePreserving (Prod.fst : exOmega → (ℤ → Bool)) exMeasure exSeqMeasure where
  measurable := measurable_fst
  map_eq := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_fst hS, exMeasure, ← Set.prod_univ, Measure.prod_prod]
    simp

private lemma measurePreserving_snd_prod :
    MeasurePreserving (Prod.snd : exOmega → (ℤ → Bool)) exMeasure exSeqMeasure where
  measurable := measurable_snd
  map_eq := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_snd hS, exMeasure, ← Set.univ_prod, Measure.prod_prod]
    simp

private lemma measurePreserving_fst_eval (t : ℤ) :
    MeasurePreserving (fun ω : exOmega ↦ ω.1 t) exMeasure exCoinMeasure :=
  (measurePreserving_seqEval t).comp measurePreserving_fst_prod

private lemma measurePreserving_snd_eval (t : ℤ) :
    MeasurePreserving (fun ω : exOmega ↦ ω.2 t) exMeasure exCoinMeasure :=
  (measurePreserving_seqEval t).comp measurePreserving_snd_prod

private lemma identDistrib_of_measurePreserving {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {g : Ω₁ → Ω₂} (hg : MeasurePreserving g μ₁ μ₂) {f : Ω₂ → β} (hf : Measurable f) :
    IdentDistrib (f ∘ g) f μ₁ μ₂ where
  aemeasurable_fst := (hf.comp hg.measurable).aemeasurable
  aemeasurable_snd := hf.aemeasurable
  map_eq := by rw [← Measure.map_map hf hg.measurable, hg.map_eq]

private lemma iIndepFun_of_measurePreserving {Ω₁ Ω₂ ι β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {g : Ω₁ → Ω₂} (hg : MeasurePreserving g μ₁ μ₂) {f : ι → Ω₂ → β}
    (hfm : ∀ i, Measurable (f i)) (hf : iIndepFun f μ₂) :
    iIndepFun (fun i ω ↦ f i (g ω)) μ₁ := by
  classical
  rw [iIndepFun_iff] at hf ⊢
  intro s E hE
  let B : ι → Set β := fun i ↦ if hi : i ∈ s then (hE i hi).choose else ∅
  have hBm : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ by
    simp only [B, hi, ↓reduceDIte]
    exact (hE i hi).choose_spec.1
  have hpre : ∀ i ∈ s, E i = g ⁻¹' (f i ⁻¹' B i) := fun i hi ↦ by
    simp only [B, hi, ↓reduceDIte]
    exact ((hE i hi).choose_spec.2).symm
  have hinter : (⋂ i ∈ s, E i) = g ⁻¹' (⋂ i ∈ s, f i ⁻¹' B i) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i hi ↦ by simpa [hpre i hi] using h i hi,
      fun h i hi ↦ by simpa [hpre i hi] using h i hi⟩
  have hm_inter : MeasurableSet (⋂ i ∈ s, f i ⁻¹' B i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ (hfm i) (hBm i hi)
  rw [hinter, hg.measure_preimage hm_inter.nullMeasurableSet,
    hf s fun i hi ↦ ⟨B i, hBm i hi, rfl⟩]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre i hi, hg.measure_preimage ((hfm i) (hBm i hi)).nullMeasurableSet]

/-- The innovation sequence `exInnov` is i.i.d. with mean zero and unit variance under
`exMeasure`. -/
theorem exInnov_isIIDZeroMeanVar : IsIIDZeroMeanVar exInnov 1 exMeasure := by
  have hfm : ∀ t : ℤ, Measurable (fun s : ℤ → Bool ↦ boolSign (s t)) := fun t ↦ by
    change Measurable (boolSign ∘ fun s : ℤ → Bool ↦ s t)
    exact measurable_from_top.comp (measurable_pi_apply t)
  have hindepSeq : iIndepFun (fun (t : ℤ) (s : ℤ → Bool) ↦ boolSign (s t)) exSeqMeasure :=
    iIndepFun_infinitePi fun _ : ℤ ↦ measurable_from_top
  have hid (t : ℤ) : IdentDistrib (exInnov t) boolSign exMeasure exCoinMeasure :=
    identDistrib_of_measurePreserving (measurePreserving_fst_eval t) measurable_from_top
  refine ⟨iIndepFun_of_measurePreserving measurePreserving_fst_prod hfm hindepSeq,
    fun t ↦ (hid t).trans (hid 0).symm,
    fun t ↦ (hid t).symm.memLp_snd memLp_boolSign,
    fun t ↦ (hid t).integral_eq.trans integral_boolSign,
    fun t ↦ (hid t).variance_eq.trans variance_boolSign⟩

/-- The additive noise sequence `exNoise` is i.i.d. with mean zero and unit variance under
`exMeasure`. -/
theorem exNoise_isIIDZeroMeanVar : IsIIDZeroMeanVar exNoise 1 exMeasure := by
  have hfm : ∀ t : ℤ, Measurable (fun s : ℤ → Bool ↦ boolSign (s t)) := fun t ↦ by
    change Measurable (boolSign ∘ fun s : ℤ → Bool ↦ s t)
    exact measurable_from_top.comp (measurable_pi_apply t)
  have hindepSeq : iIndepFun (fun (t : ℤ) (s : ℤ → Bool) ↦ boolSign (s t)) exSeqMeasure :=
    iIndepFun_infinitePi fun _ : ℤ ↦ measurable_from_top
  have hid (t : ℤ) : IdentDistrib (exNoise t) boolSign exMeasure exCoinMeasure :=
    identDistrib_of_measurePreserving (measurePreserving_snd_eval t) measurable_from_top
  refine ⟨iIndepFun_of_measurePreserving measurePreserving_snd_prod hfm hindepSeq,
    fun t ↦ (hid t).trans (hid 0).symm,
    fun t ↦ (hid t).symm.memLp_snd memLp_boolSign,
    fun t ↦ (hid t).integral_eq.trans integral_boolSign,
    fun t ↦ (hid t).variance_eq.trans variance_boolSign⟩

/-- The full innovation trajectory `exInnov` and additive noise trajectory `exNoise` are
independent under `exMeasure`. -/
theorem indepFun_exInnov_exNoise :
    IndepFun (fun (ω : exOmega) (t : ℤ) ↦ exInnov t ω)
      (fun (ω : exOmega) (t : ℤ) ↦ exNoise t ω) exMeasure := by
  have hfst_snd : IndepFun (Prod.fst : exOmega → (ℤ → Bool)) (Prod.snd : exOmega → (ℤ → Bool))
      exMeasure := by
    rw [IndepFun_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    have hinter : (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) = A ×ˢ B := rfl
    rw [hinter, exMeasure, Measure.prod_prod, ← Set.prod_univ, Measure.prod_prod,
      ← Set.univ_prod, Measure.prod_prod]
    simp
  have hm : Measurable (fun (s : ℤ → Bool) (t : ℤ) ↦ boolSign (s t)) := by
    refine Measurable.of_eval fun t ↦ ?_
    change Measurable (boolSign ∘ fun s : ℤ → Bool ↦ s t)
    exact measurable_from_top.comp (measurable_pi_apply t)
  exact hfst_snd.comp hm hm

end ProductRademacherSpace

/-! ### Concrete Period-2 PAR(1) Model and Adjacent-Block Counterexample -/

section ConcretePAR1Counterexample

/-- Period-$2$ autoregressive coefficient $\phi_1(t) = 1/2$ for odd $t$ and $0$ for even $t$. -/
noncomputable def exPhi (j : ℕ) (t : ℤ) : ℝ :=
  if j = 1 ∧ t % 2 = 1 then (1 / 2 : ℝ) else 0

/-- Periodicity of `exPhi` with period $T = 2$ and order $p = 1$. -/
theorem exPhi_isPeriodicCoeff : IsPeriodicCoeff 2 1 exPhi := by
  intro j hj t
  have hj1 : j = 1 := by
    have := Finset.mem_Icc.mp hj
    omega
  subst hj1
  have hmod : (t + (2 : ℤ)) % 2 = t % 2 := by omega
  simp [exPhi, hmod]

/-- Pure causal $\mathrm{PAR}(1)$ process $X_t = \xi_t + \phi_1(t) \xi_{t-1}$ satisfying
$X_t - \phi_1(t) X_{t-1} = \xi_t$ because $\phi_1(t)\phi_1(t-1) = 0$. -/
noncomputable def exPureX (t : ℤ) (ω : exOmega) : ℝ :=
  exInnov t ω + exPhi 1 t * exInnov (t - 1) ω

/-- Observed noise-corrupted process $Y_t = X_t + Z_t$. -/
noncomputable def exObsY (t : ℤ) (ω : exOmega) : ℝ :=
  exPureX t ω + exNoise t ω

/-- The concrete process `exObsY = exPureX + exNoise` satisfies all hypotheses of
`IsNoiseCorruptedPAR 1 2 exPhi exObsY exPureX exInnov exNoise 1 1 exMeasure` with
$0 < p = 1 < T = 2$ and $\sigma_\xi^2 = \sigma_Z^2 = 1 > 0$. -/
theorem ex_isNoiseCorruptedPAR :
    IsNoiseCorruptedPAR 1 2 exPhi exObsY exPureX exInnov exNoise 1 1 exMeasure := by
  refine ⟨⟨by omega, exPhi_isPeriodicCoeff, exInnov_isIIDZeroMeanVar, fun t ↦ ?_, fun t ω ↦ ?_⟩,
    exNoise_isIIDZeroMeanVar, indepFun_exInnov_exNoise, fun _ _ ↦ rfl⟩
  · exact (exInnov_isIIDZeroMeanVar.memLp t).add
      ((exInnov_isIIDZeroMeanVar.memLp (t - 1)).const_mul (exPhi 1 t))
  · have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton, Nat.cast_one]
    simp only [exPureX, exPhi, true_and]
    by_cases hodd : t % 2 = 1
    · have heven : ¬ (t - 1) % 2 = 1 := by omega
      simp [hodd, heven]
    · simp [hodd]

/-- Pointwise residual formula $R_t = \xi_t + Z_t - \phi_1(t) Z_{t-1}$ for the concrete model. -/
theorem ex_residual_eq (t : ℤ) (ω : exOmega) :
    residual 1 exPhi exObsY t ω = exInnov t ω + exNoise t ω - exPhi 1 t * exNoise (t - 1) ω := by
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  rw [residual_apply, hIcc, Finset.sum_singleton, Nat.cast_one, exObsY, exObsY]
  have hpar := ex_isNoiseCorruptedPAR.par.eq t ω
  rw [hIcc, Finset.sum_singleton, Nat.cast_one] at hpar
  linarith

private lemma ex_integral_innov_mul_noise (t s : ℤ) :
    ∫ ω, exInnov t ω * exNoise s ω ∂exMeasure = 0 := by
  have hind : IndepFun (exInnov t) (exNoise s) exMeasure :=
    indepFun_exInnov_exNoise.comp (measurable_pi_apply t) (measurable_pi_apply s)
  have hint1 : Integrable (exInnov t) exMeasure :=
    (exInnov_isIIDZeroMeanVar.memLp t).integrable one_le_two
  have hint2 : Integrable (exNoise s) exMeasure :=
    (exNoise_isIIDZeroMeanVar.memLp s).integrable one_le_two
  have hmul :
      (∫ ω, exInnov t ω * exNoise s ω ∂exMeasure) =
        (∫ ω, exInnov t ω ∂exMeasure) * (∫ ω, exNoise s ω ∂exMeasure) := by
    simpa only [Pi.mul_apply] using
      hind.integral_mul_eq_mul_integral hint1.aestronglyMeasurable hint2.aestronglyMeasurable
  rw [hmul, exInnov_isIIDZeroMeanVar.integral_eq_zero t, zero_mul]

private lemma ex_integral_noise_mul_innov (t s : ℤ) :
    ∫ ω, exNoise t ω * exInnov s ω ∂exMeasure = 0 := by
  simp_rw [mul_comm (exNoise t _)]
  exact ex_integral_innov_mul_noise s t

/-- Exact cross-covariance between the second coordinate of $\mathbf{R}_0 = [R_1, R_2]$ and the
first coordinate of $\mathbf{R}_1 = [R_3, R_4]$:
$\mathrm{Cov}((\mathbf{R}_0)_1, (\mathbf{R}_1)_0) = \mathrm{Cov}(R_2, R_3) = -1/2$. -/
theorem ex_cov_residualVec_zero_one :
    cov[fun ω ↦ residualVec 2 (residual 1 exPhi exObsY) 0 ω 1,
      fun ω ↦ residualVec 2 (residual 1 exPhi exObsY) 1 ω 0; exMeasure] = -(1 / 2 : ℝ) := by
  have hR0 :
      (fun ω ↦ residualVec 2 (residual 1 exPhi exObsY) 0 ω 1) =
        fun ω ↦ exInnov 2 ω + exNoise 2 ω := by
    ext ω
    rw [residualVec_apply]
    have ht : (0 : ℤ) * (2 : ℕ) + ((1 : Fin 2) : ℤ) + 1 = 2 := by norm_num
    rw [ht, ex_residual_eq]
    simp [exPhi]
  have hR1 :
      (fun ω ↦ residualVec 2 (residual 1 exPhi exObsY) 1 ω 0) =
        fun ω ↦ exInnov 3 ω + exNoise 3 ω - (1 / 2 : ℝ) * exNoise 2 ω := by
    ext ω
    rw [residualVec_apply]
    have ht : (1 : ℤ) * (2 : ℕ) + ((0 : Fin 2) : ℤ) + 1 = 3 := by norm_num
    rw [ht, ex_residual_eq]
    have hphi : exPhi 1 3 = (1 / 2 : ℝ) := by simp [exPhi]
    have hsub : (3 : ℤ) - 1 = 2 := by norm_num
    rw [hphi, hsub]
  rw [hR0, hR1]
  have hm0 : MemLp (fun ω ↦ exInnov 2 ω + exNoise 2 ω) 2 exMeasure :=
    (exInnov_isIIDZeroMeanVar.memLp 2).add (exNoise_isIIDZeroMeanVar.memLp 2)
  have hm1 : MemLp (fun ω ↦ exInnov 3 ω + exNoise 3 ω - (1 / 2 : ℝ) * exNoise 2 ω) 2 exMeasure :=
    ((exInnov_isIIDZeroMeanVar.memLp 3).add (exNoise_isIIDZeroMeanVar.memLp 3)).sub
      ((exNoise_isIIDZeroMeanVar.memLp 2).const_mul _)
  have hint0 : ∫ ω, (exInnov 2 ω + exNoise 2 ω) ∂exMeasure = 0 := by
    rw [integral_add ((exInnov_isIIDZeroMeanVar.memLp 2).integrable one_le_two)
      ((exNoise_isIIDZeroMeanVar.memLp 2).integrable one_le_two),
      exInnov_isIIDZeroMeanVar.integral_eq_zero 2,
      exNoise_isIIDZeroMeanVar.integral_eq_zero 2, add_zero]
  rw [covariance_eq_sub hm0 hm1, hint0, zero_mul, sub_zero]
  simp only [Pi.mul_apply]
  have hexpand :
      (fun ω ↦ (exInnov 2 ω + exNoise 2 ω) *
        (exInnov 3 ω + exNoise 3 ω - (1 / 2 : ℝ) * exNoise 2 ω)) =
      fun ω ↦ exInnov 2 ω * exInnov 3 ω + exInnov 2 ω * exNoise 3 ω -
        (1 / 2 : ℝ) * (exInnov 2 ω * exNoise 2 ω) +
        exNoise 2 ω * exInnov 3 ω + exNoise 2 ω * exNoise 3 ω -
        (1 / 2 : ℝ) * (exNoise 2 ω * exNoise 2 ω) := by
    ext ω
    ring
  have h1 : Integrable (fun ω ↦ exInnov 2 ω * exInnov 3 ω) exMeasure :=
    (exInnov_isIIDZeroMeanVar.memLp 2).integrable_mul (exInnov_isIIDZeroMeanVar.memLp 3)
  have h2 : Integrable (fun ω ↦ exInnov 2 ω * exNoise 3 ω) exMeasure :=
    (exInnov_isIIDZeroMeanVar.memLp 2).integrable_mul (exNoise_isIIDZeroMeanVar.memLp 3)
  have h3 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (exInnov 2 ω * exNoise 2 ω)) exMeasure :=
    ((exInnov_isIIDZeroMeanVar.memLp 2).integrable_mul
      (exNoise_isIIDZeroMeanVar.memLp 2)).const_mul _
  have h4 : Integrable (fun ω ↦ exNoise 2 ω * exInnov 3 ω) exMeasure :=
    (exNoise_isIIDZeroMeanVar.memLp 2).integrable_mul (exInnov_isIIDZeroMeanVar.memLp 3)
  have h5 : Integrable (fun ω ↦ exNoise 2 ω * exNoise 3 ω) exMeasure :=
    (exNoise_isIIDZeroMeanVar.memLp 2).integrable_mul (exNoise_isIIDZeroMeanVar.memLp 3)
  have h6 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (exNoise 2 ω * exNoise 2 ω)) exMeasure :=
    ((exNoise_isIIDZeroMeanVar.memLp 2).integrable_mul
      (exNoise_isIIDZeroMeanVar.memLp 2)).const_mul _
  have h12 : Integrable (fun ω ↦ exInnov 2 ω * exInnov 3 ω + exInnov 2 ω * exNoise 3 ω) exMeasure :=
    h1.add h2
  have h123 : Integrable (fun ω ↦ exInnov 2 ω * exInnov 3 ω + exInnov 2 ω * exNoise 3 ω -
      (1 / 2 : ℝ) * (exInnov 2 ω * exNoise 2 ω)) exMeasure := h12.sub h3
  have h1234 : Integrable (fun ω ↦ exInnov 2 ω * exInnov 3 ω + exInnov 2 ω * exNoise 3 ω -
      (1 / 2 : ℝ) * (exInnov 2 ω * exNoise 2 ω) + exNoise 2 ω * exInnov 3 ω) exMeasure :=
    h123.add h4
  have h12345 : Integrable (fun ω ↦ exInnov 2 ω * exInnov 3 ω + exInnov 2 ω * exNoise 3 ω -
      (1 / 2 : ℝ) * (exInnov 2 ω * exNoise 2 ω) + exNoise 2 ω * exInnov 3 ω +
      exNoise 2 ω * exNoise 3 ω) exMeasure := h1234.add h5
  have hsq2 : (∫ ω, exNoise 2 ω * exNoise 2 ω ∂exMeasure) = 1 := by
    simpa [sq] using exNoise_isIIDZeroMeanVar.integral_sq_eq 2
  rw [hexpand, integral_sub h12345 h6, integral_add h1234 h5, integral_add h123 h4,
    integral_sub h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    exInnov_isIIDZeroMeanVar.integral_mul_eq_zero (by omega),
    ex_integral_innov_mul_noise 2 3, ex_integral_innov_mul_noise 2 2,
    ex_integral_noise_mul_innov 2 3,
    exNoise_isIIDZeroMeanVar.integral_mul_eq_zero (by omega), hsq2]
  norm_num

/-- Nonvanishing of the adjacent-block cross-covariance
$\mathrm{Cov}((\mathbf{R}_0)_1, (\mathbf{R}_1)_0) \neq 0$, refuting Section 2 (Eq. (6)). -/
theorem ex_cov_residualVec_zero_one_ne_zero :
    cov[fun ω ↦ residualVec 2 (residual 1 exPhi exObsY) 0 ω 1,
      fun ω ↦ residualVec 2 (residual 1 exPhi exObsY) 1 ω 0; exMeasure] ≠ 0 := by
  rw [ex_cov_residualVec_zero_one]
  norm_num

end ConcretePAR1Counterexample

end Papers.arxiv_2308_11265

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2307_11439.DilutedMoments
public import Papers.arxiv_2307_11439.TensorExamples
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Moments.WeakConvergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Diluted Marchenko–Pastur and Semicircle Laws for Quantum-State Flattenings

Averaged empirical spectral measures of random Hermitian matrices and weak convergence of the
bosonic ($S_{1,N} S_{1,N}^*$), antisymmetric ($S_{2,N} S_{2,N}^*$), and repaired symmetric
($S_{3,N}'$) random quantum-state flattenings to `dilutedMPMeasure k` and `dilutedSCMeasure k`
(Corollary `\label{MainAppl}`).

## Main declarations

- `avgSpectralMeasure`, `integrable_pow_avgSpectralMeasure`, `integral_pow_avgSpectralMeasure`:
  averaged empirical spectral measure $\mathbb{E}[L_{A(\omega)}]$ and its moment identity.
- `aemeasurable_evalTensor`, `integrable_trace_evalTensor`,
  `integral_pow_avgSpectralMeasure_evalTensor`: measurability, trace integrability, and spectral
  moments for `evalTensor`.
- `tendsto_avgSpectralMeasure_sym1`, `tendsto_avgSpectralMeasure_alt2`,
  `tendsto_avgSpectralMeasure_hermSym3`: Corollary `\label{MainAppl}` items 1 and 2.

## Source correspondence

Formalizes Corollary `\label{MainAppl}` of `arXiv:2307.11439v1`.

## Formalization Notes

See `Papers.arxiv_2307_11439.QuantumStateErrata` for standard-Lean-axioms refutations of the
literal $2\sqrt{\cdots}$ factor in `S_{3,N}` (`tensor-hyper.tex:186, 599` vs `605`) and of
omitting $c + \Re c' > 0$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2307_11439

section AvgSpectralMeasureAndMainAppl

open scoped LimitWordStar

private lemma isHermitian_hermPart {n : Type*} (B : Matrix n n ℂ) :
    ((2⁻¹ : ℂ) • (B + Bᴴ)).IsHermitian := by
  change ((2⁻¹ : ℂ) • (B + Bᴴ))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, map_ofNat,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

private noncomputable def hermPart {n : Type*} (B : Matrix n n ℂ) :
    {M : Matrix n n ℂ // M.IsHermitian} :=
  ⟨(2⁻¹ : ℂ) • (B + Bᴴ), isHermitian_hermPart B⟩

private lemma measurable_hermPart {n : Type*} :
    Measurable (hermPart (n := n)) := by
  refine Measurable.subtype_mk (Matrix.measurable_iff.2 fun i j ↦ ?_)
  change Measurable fun B : Matrix n n ℂ ↦ (hermPart B).1 i j
  have hfun : (fun B : Matrix n n ℂ ↦ (hermPart B).1 i j) =
      fun B ↦ (2⁻¹ : ℂ) * (B i j + star (B j i)) := by
    funext B; simp [hermPart, mul_add]
  rw [hfun]
  have hi : Measurable (fun B : Matrix n n ℂ ↦ B i j) := Matrix.measurable_apply
  have hj : Measurable (fun B : Matrix n n ℂ ↦ B j i) := Matrix.measurable_apply
  exact measurable_const.mul (hi.add (Complex.continuous_conj.measurable.comp hj))

private lemma hermPart_eq_self {n : Type*} {B : Matrix n n ℂ}
    (hB : B.IsHermitian) : hermPart B = ⟨B, hB⟩ := by
  ext1
  change (2⁻¹ : ℂ) • (B + Bᴴ) = B
  rw [hB.eq, ← two_smul ℂ B, smul_smul]
  norm_num

private lemma aemeasurable_spectralMeasure {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] [Nonempty n] (μ : Measure Ω) (A : Ω → Matrix n n ℂ)
    (hA : ∀ ω, (A ω).IsHermitian) (hA_meas : AEMeasurable A μ) :
    AEMeasurable (fun ω ↦ ((A ω).spectralMeasure (hA ω) : Measure ℝ)) μ := by
  have heq : (fun ω ↦ ((A ω).spectralMeasure (hA ω) : Measure ℝ)) =
      fun ω ↦ (((hermPart (A ω)).1.spectralMeasure (hermPart (A ω)).2 : ProbabilityMeasure ℝ) :
        Measure ℝ) := by
    funext ω
    congr 2
    exact congrArg Subtype.val (hermPart_eq_self (hA ω)).symm
  rw [heq]
  exact (measurable_subtype_coe.comp Matrix.measurable_spectralMeasure).comp_aemeasurable
    (measurable_hermPart.comp_aemeasurable hA_meas)

/-- Averaged empirical spectral measure $\mathbb{E}[L_{A(\omega)}]$ of a random Hermitian
matrix $A(\omega) \in M_n(\mathbb{C})$. -/
noncomputable def avgSpectralMeasure {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Nonempty n] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Matrix n n ℂ)
    (hA : ∀ ω, (A ω).IsHermitian) (hA_meas : AEMeasurable A μ) : ProbabilityMeasure ℝ :=
  ⟨μ.bind (fun ω ↦ ((A ω).spectralMeasure (hA ω) : Measure ℝ)), ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (aemeasurable_spectralMeasure μ A hA hA_meas)]
    simp_rw [measure_univ]
    simp⟩⟩

theorem avgSpectralMeasure_def {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Nonempty n] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Matrix n n ℂ)
    (hA : ∀ ω, (A ω).IsHermitian) (hA_meas : AEMeasurable A μ) :
    (avgSpectralMeasure μ A hA hA_meas : Measure ℝ) =
      μ.bind (fun ω ↦ ((A ω).spectralMeasure (hA ω) : Measure ℝ)) :=
  ProbabilityMeasure.coe_mk _ _

theorem avgSpectralMeasure_congr {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Nonempty n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Ω → Matrix n n ℂ} (hAB : A = B)
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (hA_meas : AEMeasurable A μ) (hB_meas : AEMeasurable B μ) :
    avgSpectralMeasure μ A hA hA_meas = avgSpectralMeasure μ B hB hB_meas := by
  subst hAB
  rfl

private lemma integrable_pow_spectralMeasure_pointwise {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Integrable f (A.spectralMeasure hA : Measure ℝ) := by
  rw [Matrix.spectralMeasure_def, empiricalMeasureOfFintype_toMeasure]
  induction (univ : Finset n) using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact ((integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))).add_measure ih

private lemma integrable_bind_iff_of_aemeasurable {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {K : α → Measure β}
    {f : β → E} (hK : AEMeasurable K μ) (hf : AEStronglyMeasurable f (μ.bind K)) :
    Integrable f (μ.bind K) ↔
      (∀ᵐ a ∂μ, Integrable f (K a)) ∧ Integrable (fun a ↦ ∫ x, ‖f x‖ ∂K a) μ := by
  let κ : α → Measure β := hK.mk K
  have hKκ : K =ᵐ[μ] κ := hK.ae_eq_mk
  rw [Measure.bind_congr_right hKκ] at hf ⊢
  rw [Measure.integrable_bind_iff hK.measurable_mk hf]
  refine and_congr (eventually_congr (hKκ.mono fun a ha ↦ by rw [ha])) ?_
  exact integrable_congr (hKκ.mono fun a ha ↦ by
    change ∫ x, ‖f x‖ ∂κ a = ∫ x, ‖f x‖ ∂K a
    rw [ha])

/-- Integrability of `x ↦ x ^ m` against `avgSpectralMeasure` from integrability of
`(A ω ^ (2 * m)).trace`. -/
theorem integrable_pow_avgSpectralMeasure {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] [Nonempty n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix n n ℂ) (hA : ∀ ω, (A ω).IsHermitian) (hA_meas : AEMeasurable A μ)
    (m : ℕ) (h_trace : Integrable (fun ω ↦ (A ω ^ (2 * m)).trace) μ) :
    Integrable (fun x : ℝ ↦ x ^ m) (avgSpectralMeasure μ A hA hA_meas : Measure ℝ) := by
  have hK := aemeasurable_spectralMeasure μ A hA hA_meas
  rw [avgSpectralMeasure_def, integrable_bind_iff_of_aemeasurable hK (by fun_prop)]
  refine ⟨Eventually.of_forall fun ω ↦ integrable_pow_spectralMeasure_pointwise (A ω) (hA ω) _,
    ?_⟩
  have heig_ae : AEMeasurable (fun ω ↦ (hA ω).eigenvalues) μ := by
    have heq : (fun ω ↦ (hA ω).eigenvalues) =
        fun ω ↦ (hermPart (A ω)).2.eigenvalues := by
      funext ω
      congr 1
      exact congrArg Subtype.val (hermPart_eq_self (hA ω)).symm
    rw [heq]
    exact Matrix.measurable_eigenvalues.comp_aemeasurable
      (measurable_hermPart.comp_aemeasurable hA_meas)
  have hint_eq : (fun ω ↦ ∫ x : ℝ, ‖x ^ m‖ ∂((A ω).spectralMeasure (hA ω) : Measure ℝ)) =
      fun ω ↦ ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i, |(hA ω).eigenvalues i| ^ m := by
    funext ω
    rw [Matrix.integral_spectralMeasure (A ω) (hA ω) (fun x : ℝ ↦ ‖x ^ m‖), smul_eq_mul]
    simp [Real.norm_eq_abs]
  have hasm : AEStronglyMeasurable
      (fun ω ↦ ∫ x : ℝ, ‖x ^ m‖ ∂((A ω).spectralMeasure (hA ω) : Measure ℝ)) μ := by
    rw [hint_eq]
    have hm : Measurable (fun v : n → ℝ ↦ ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ i, |v i| ^ m) := by
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ ?_)
      exact (continuous_abs.pow m).measurable.comp (measurable_pi_apply i)
    exact (hm.comp_aemeasurable heig_ae).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 1 + ((Fintype.card n : ℕ) : ℝ)⁻¹ * ((A ω ^ (2 * m)).trace).re)
      μ := (integrable_const 1).add ((Complex.reCLM.integrable_comp h_trace).const_mul _)
  refine hdom.mono' hasm (ae_of_all μ fun ω ↦ ?_)
  have hpos : 0 ≤ ∫ x : ℝ, ‖x ^ m‖ ∂((A ω).spectralMeasure (hA ω) : Measure ℝ) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hpos]
  have hle_pt : ∀ x : ℝ, ‖x ^ m‖ ≤ 1 + x ^ (2 * m) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    by_cases hx : |x| ≤ 1
    · linarith [pow_le_one₀ (abs_nonneg x) hx (n := m), (even_two_mul m).pow_nonneg x]
    · have h1 : 1 ≤ |x| := (not_le.1 hx).le
      have hpow : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ h1 (by omega)
      rw [← (even_two_mul m).pow_abs]
      linarith
  have hi_dom : Integrable (fun x : ℝ ↦ 1 + x ^ (2 * m))
      ((A ω).spectralMeasure (hA ω) : Measure ℝ) :=
    integrable_pow_spectralMeasure_pointwise (A ω) (hA ω) _
  calc ∫ x : ℝ, ‖x ^ m‖ ∂((A ω).spectralMeasure (hA ω) : Measure ℝ)
      ≤ ∫ x : ℝ, (1 + x ^ (2 * m)) ∂((A ω).spectralMeasure (hA ω) : Measure ℝ) :=
        integral_mono (integrable_pow_spectralMeasure_pointwise (A ω) (hA ω) _) hi_dom hle_pt
    _ = (∫ x : ℝ, (1 : ℝ) ∂((A ω).spectralMeasure (hA ω) : Measure ℝ)) +
          ∫ x : ℝ, x ^ (2 * m) ∂((A ω).spectralMeasure (hA ω) : Measure ℝ) :=
        integral_add (integrable_pow_spectralMeasure_pointwise (A ω) (hA ω) _)
          (integrable_pow_spectralMeasure_pointwise (A ω) (hA ω) _)
    _ = 1 + ((Fintype.card n : ℕ) : ℝ)⁻¹ * ((A ω ^ (2 * m)).trace).re := by
        rw [integral_const, probReal_univ, one_smul, Matrix.integral_pow_spectralMeasure]
        rfl

/-- Moments of `avgSpectralMeasure` equal normalized expected traces:
$\int x^m\,d\mathbb{E}[L_{A}] = n^{-1}\Re\mathbb{E}[\mathrm{Tr}(A^m)]$. -/
theorem integral_pow_avgSpectralMeasure {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] [Nonempty n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix n n ℂ) (hA : ∀ ω, (A ω).IsHermitian) (hA_meas : AEMeasurable A μ)
    (m : ℕ) (h_trace : Integrable (fun ω ↦ (A ω ^ m).trace) μ)
    (h_trace2 : Integrable (fun ω ↦ (A ω ^ (2 * m)).trace) μ) :
    ∫ x, x ^ m ∂(avgSpectralMeasure μ A hA hA_meas : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * RCLike.re (∫ ω, (A ω ^ m).trace ∂μ) := by
  have hK := aemeasurable_spectralMeasure μ A hA hA_meas
  have hint := integrable_pow_avgSpectralMeasure μ A hA hA_meas m h_trace2
  rw [avgSpectralMeasure_def, Measure.integral_bind hK hint]
  simp_rw [Matrix.integral_pow_spectralMeasure, RCLike.re_eq_complex_re]
  rw [integral_const_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h_trace]
  rfl

/-- AE-measurability of `ω ↦ evalTensor N (M N ω) x` for any `IsRandomTensorModel`. -/
theorem aemeasurable_evalTensor {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c') (N : ℕ) (x : FreeWordAlg k) :
    AEMeasurable (fun ω ↦ evalTensor N (M N ω) x) (μ N) := by
  change AEMeasurable (fun ω i j ↦ evalTensor N (M N ω) x i j) (μ N)
  rw [aemeasurable_pi_iff]; intro i
  rw [aemeasurable_pi_iff]; intro j
  exact (evalTensor_integrable hM N x i j).aestronglyMeasurable.aemeasurable

/-- Integrability of `ω ↦ (evalTensor N (M N ω) x).trace` for any `IsRandomTensorModel`. -/
theorem integrable_trace_evalTensor {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c') (N : ℕ) (x : FreeWordAlg k) :
    Integrable (fun ω ↦ (evalTensor N (M N ω) x).trace) (μ N) :=
  integrable_finsetSum _ fun i _ ↦ evalTensor_integrable hM N x i i

/-- Moment of `avgSpectralMeasure` of a Hermitian `evalTensor` evaluation equals `Re(phiN)`. -/
theorem integral_pow_avgSpectralMeasure_evalTensor {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ}
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (N : ℕ) [IsProbabilityMeasure (μ (N + 1))]
    (x : FreeWordAlg k)
    (hA : ∀ ω, (evalTensor (N + 1) (M (N + 1) ω) x).IsHermitian)
    (hA_meas : AEMeasurable (fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) x) (μ (N + 1))) (m : ℕ) :
    ∫ t, t ^ m ∂(avgSpectralMeasure (μ (N + 1)) (fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) x)
        hA hA_meas : Measure ℝ) =
      (phiN (μ (N + 1)) (N + 1) k fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) (x ^ m)).re := by
  have hm_int : Integrable (fun ω ↦ ((evalTensor (N + 1) (M (N + 1) ω) x) ^ m).trace)
      (μ (N + 1)) := by
    simpa only [map_pow] using integrable_trace_evalTensor hM (N + 1) (x ^ m)
  have hm2_int : Integrable (fun ω ↦ ((evalTensor (N + 1) (M (N + 1) ω) x) ^ (2 * m)).trace)
      (μ (N + 1)) := by
    simpa only [map_pow] using integrable_trace_evalTensor hM (N + 1) (x ^ (2 * m))
  rw [integral_pow_avgSpectralMeasure _ _ hA hA_meas m hm_int hm2_int, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, phiN_def]
  simp_rw [normTrace_def, map_pow]
  rw [integral_const_mul, RCLike.re_eq_complex_re, Complex.mul_re]
  have hreal : (((((N + 1 : ℕ) : ℂ) ^ k)⁻¹ : ℂ).im) = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hre : (((((N + 1 : ℕ) : ℂ) ^ k)⁻¹ : ℂ).re) = (((N + 1 : ℕ) ^ k : ℕ) : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re,
      Nat.cast_pow]
  rw [hreal, hre, zero_mul, sub_zero]

private lemma tendsto_avgSpectralMeasure_of_dilutedMP {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c')
    (mat : ∀ N, ((Fin (2 * k) → Fin N) → ℂ) → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (w : FreeWordAlg k) (hw : ∀ N T, evalTensor N T w = mat N T)
    (hmom : ∀ m : ℕ, 1 ≤ m →
      (limitSkProbSpace hk hM).canonicalState (limitMk k (w * star w) ^ m) =
        (Nat.factorial k : ℂ)⁻¹ * (catalan m : ℂ)) :
    Tendsto
      (fun N ↦
        have := hM.isProb (N + 1)
        avgSpectralMeasure (μ (N + 1))
          (fun ω ↦ mat (N + 1) (M (N + 1) ω) * (mat (N + 1) (M (N + 1) ω))ᴴ)
          (fun ω ↦ Matrix.isHermitian_mul_conjTranspose_self _)
          (by
            have heq : (fun ω ↦ mat (N + 1) (M (N + 1) ω) * (mat (N + 1) (M (N + 1) ω))ᴴ) =
                fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) (w * star w) := by
              funext ω; rw [map_mul, map_star, hw, Matrix.star_eq_conjTranspose]
            rw [heq]; exact aemeasurable_evalTensor hM (N + 1) _))
      atTop (𝓝 (dilutedMPMeasure k)) := by
  have hprob : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ hM.isProb N
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow
      (K := Set.Icc (0 : ℝ) 4) isCompact_Icc (dilutedMPMeasure_compl_Icc_eq_zero k)
      (fun m ↦ Eventually.of_forall fun N ↦ ?_) (fun m ↦ ?_)
  · refine integrable_pow_avgSpectralMeasure _ _ _ _ m ?_
    have heq : (fun ω ↦ ((mat (N + 1) (M (N + 1) ω) *
        (mat (N + 1) (M (N + 1) ω))ᴴ) ^ (2 * m)).trace) =
        fun ω ↦ (evalTensor (N + 1) (M (N + 1) ω) ((w * star w) ^ (2 * m))).trace := by
      funext ω; rw [map_pow, map_mul, map_star, hw, Matrix.star_eq_conjTranspose]
    rw [heq]; exact integrable_trace_evalTensor hM (N + 1) _
  · rcases m with _ | m
    · simp
    · set x : FreeWordAlg k := w * star w
      have hlim := tendsto_condExpCoeff_limitCondExp hk hM (x ^ (m + 1)) 1
      simp_rw [condExpCoeff_coeff] at hlim
      have htr : ∀ N ω,
          evalTensor N (M N ω) (x ^ (m + 1)) * (permMatrix N k 1)ᴴ =
            evalTensor N (M N ω) (x ^ (m + 1)) := fun N ω ↦ by
        rw [permMatrix_one, Matrix.conjTranspose_one, Matrix.mul_one]
      simp_rw [htr] at hlim
      have hlim_shift :
          Tendsto (fun N ↦ (phiN (μ (N + 1)) (N + 1) k
              fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) (x ^ (m + 1))).re)
            atTop (𝓝 ((limitCondExp hk hM (limitMk k (x ^ (m + 1)))).coeff 1).re) :=
        (Complex.continuous_re.tendsto _).comp (hlim.comp (tendsto_add_atTop_nat 1))
      have hlim_val :
          ((limitCondExp hk hM (limitMk k (x ^ (m + 1)))).coeff 1).re =
            ∫ t : ℝ, t ^ (m + 1) ∂(dilutedMPMeasure k : Measure ℝ) := by
        rw [← unitCoeff_def, ← limitSkProbSpace_condExp hk hM,
          ← SkProbSpace.canonicalState_def, map_pow, hmom (m + 1) (Nat.succ_pos m),
          integral_pow_dilutedMPMeasure]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hlim_val] at hlim_shift
      refine hlim_shift.congr fun N ↦ ?_
      have hAB : (fun ω ↦ mat (N + 1) (M (N + 1) ω) * (mat (N + 1) (M (N + 1) ω))ᴴ) =
          fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) x := by
        funext ω; rw [map_mul, map_star, hw, Matrix.star_eq_conjTranspose]
      have hA_meas : AEMeasurable (fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) x) (μ (N + 1)) :=
        aemeasurable_evalTensor hM (N + 1) x
      have hcongr := integral_pow_avgSpectralMeasure_evalTensor hM N x
        (fun ω ↦ by
          have h := Matrix.isHermitian_mul_conjTranspose_self (mat (N + 1) (M (N + 1) ω))
          rwa [← hw (N + 1) (M (N + 1) ω), ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul]
            at h)
        hA_meas (m + 1)
      rw [avgSpectralMeasure_congr _ hAB _ _ _ hA_meas]
      exact hcongr.symm

/-- Corollary `\label{MainAppl}`, item 1 (bosonic case): the averaged empirical spectral measure
of $S_{1,N+1} S_{1,N+1}^*$ converges weakly to `dilutedMPMeasure k`. -/
theorem tendsto_avgSpectralMeasure_sym1 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    Tendsto
      (fun N ↦
        have := hM.isProb (N + 1)
        avgSpectralMeasure (μ (N + 1))
          (fun ω ↦ symTensorMat (N + 1) k c (M (N + 1) ω) *
            (symTensorMat (N + 1) k c (M (N + 1) ω))ᴴ)
          (fun ω ↦ Matrix.isHermitian_mul_conjTranspose_self _)
          (by
            have heq : (fun ω ↦ symTensorMat (N + 1) k c (M (N + 1) ω) *
                (symTensorMat (N + 1) k c (M (N + 1) ω))ᴴ) =
                fun ω ↦ evalTensor (N + 1) (M (N + 1) ω)
                  (symFreeWord k c * star (symFreeWord k c)) := by
              funext ω; rw [map_mul, map_star, evalTensor_symFreeWord, Matrix.star_eq_conjTranspose]
            rw [heq]; exact aemeasurable_evalTensor hM (N + 1) _))
      atTop (𝓝 (dilutedMPMeasure k)) := by
  convert tendsto_avgSpectralMeasure_of_dilutedMP hk hM
    (fun N T ↦ symTensorMat N k c T) (symFreeWord k c)
    (fun N T ↦ evalTensor_symFreeWord N k c T)
    (fun m hm ↦ by
      simp only [map_mul, map_star, limitMk_symFreeWord]
      exact canonicalState_limitSym1_mul_star_pow hk hM hm)

/-- Corollary `\label{MainAppl}`, item 1 (antisymmetric case): the averaged empirical spectral
measure of $S_{2,N+1} S_{2,N+1}^*$ converges weakly to `dilutedMPMeasure k`. -/
theorem tendsto_avgSpectralMeasure_alt2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    Tendsto
      (fun N ↦
        have := hM.isProb (N + 1)
        avgSpectralMeasure (μ (N + 1))
          (fun ω ↦ altTensorMat (N + 1) k c (M (N + 1) ω) *
            (altTensorMat (N + 1) k c (M (N + 1) ω))ᴴ)
          (fun ω ↦ Matrix.isHermitian_mul_conjTranspose_self _)
          (by
            have heq : (fun ω ↦ altTensorMat (N + 1) k c (M (N + 1) ω) *
                (altTensorMat (N + 1) k c (M (N + 1) ω))ᴴ) =
                fun ω ↦ evalTensor (N + 1) (M (N + 1) ω)
                  (altFreeWord k c * star (altFreeWord k c)) := by
              funext ω; rw [map_mul, map_star, evalTensor_altFreeWord, Matrix.star_eq_conjTranspose]
            rw [heq]; exact aemeasurable_evalTensor hM (N + 1) _))
      atTop (𝓝 (dilutedMPMeasure k)) := by
  convert tendsto_avgSpectralMeasure_of_dilutedMP hk hM
    (fun N T ↦ altTensorMat N k c T) (altFreeWord k c)
    (fun N T ↦ evalTensor_altFreeWord N k c T)
    (fun m hm ↦ by
      simp only [map_mul, map_star, limitMk_altFreeWord]
      exact canonicalState_limitAlt2_mul_star_pow hk hM hm)

/-- Repaired Corollary `\label{MainAppl}`, item 2: for $0 < c + \Re c'$, the averaged empirical
spectral measure of $S_{3,N+1}'$ (`hermSymTensorMat`) converges weakly to `dilutedSCMeasure k`. -/
theorem tendsto_avgSpectralMeasure_hermSym3 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hre : 0 < c + c'.re) :
    Tendsto
      (fun N ↦
        have := hM.isProb (N + 1)
        avgSpectralMeasure (μ (N + 1))
          (fun ω ↦ hermSymTensorMat (N + 1) k c c' (M (N + 1) ω))
          (fun ω ↦ hermSymTensorMat_isHermitian _ _ _ _ _)
          (by
            have heq : (fun ω ↦ hermSymTensorMat (N + 1) k c c' (M (N + 1) ω)) =
                fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) (hermSymFreeWord k c c') := by
              funext ω; rw [evalTensor_hermSymFreeWord]
            rw [heq]; exact aemeasurable_evalTensor hM (N + 1) _))
      atTop (𝓝 (dilutedSCMeasure k)) := by
  have hprob : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ hM.isProb N
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow
      (K := Set.Icc (-2 : ℝ) 2) isCompact_Icc (dilutedSCMeasure_compl_Icc_eq_zero k)
      (fun m ↦ Eventually.of_forall fun N ↦ ?_) (fun m ↦ ?_)
  · refine integrable_pow_avgSpectralMeasure _ _ _ _ m ?_
    have heq : (fun ω ↦ (hermSymTensorMat (N + 1) k c c' (M (N + 1) ω) ^ (2 * m)).trace) =
        fun ω ↦ (evalTensor (N + 1) (M (N + 1) ω) ((hermSymFreeWord k c c') ^ (2 * m))).trace := by
      funext ω
      rw [map_pow, evalTensor_hermSymFreeWord]
    rw [heq]
    exact integrable_trace_evalTensor hM (N + 1) _
  · rcases m with _ | m
    · simp
    · set x : FreeWordAlg k := hermSymFreeWord k c c'
      have hlim := tendsto_condExpCoeff_limitCondExp hk hM (x ^ (m + 1)) 1
      simp_rw [condExpCoeff_coeff] at hlim
      have htr : ∀ N ω,
          evalTensor N (M N ω) (x ^ (m + 1)) * (permMatrix N k 1)ᴴ =
            evalTensor N (M N ω) (x ^ (m + 1)) := fun N ω ↦ by
        rw [permMatrix_one, Matrix.conjTranspose_one, Matrix.mul_one]
      simp_rw [htr] at hlim
      have hlim_shift :
          Tendsto (fun N ↦ (phiN (μ (N + 1)) (N + 1) k
              fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) (x ^ (m + 1))).re)
            atTop (𝓝 ((limitCondExp hk hM (limitMk k (x ^ (m + 1)))).coeff 1).re) :=
        (Complex.continuous_re.tendsto _).comp (hlim.comp (tendsto_add_atTop_nat 1))
      have hlim_val :
          ((limitCondExp hk hM (limitMk k (x ^ (m + 1)))).coeff 1).re =
            ∫ t : ℝ, t ^ (m + 1) ∂(dilutedSCMeasure k : Measure ℝ) := by
        have hmk : limitMk k (x ^ (m + 1)) = limitHermSym3 k c c' ^ (m + 1) := by
          simp [x, limitMk_hermSymFreeWord]
        rw [← unitCoeff_def, ← limitSkProbSpace_condExp hk hM,
          ← SkProbSpace.canonicalState_def, hmk]
        rcases Nat.even_or_odd (m + 1) with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hn' : m + 1 = 2 * n := by omega
          have hn1 : 1 ≤ n := by omega
          rw [hn', canonicalState_limitHermSym3_pow_even hk hM hre hn1,
            integral_pow_two_mul_dilutedSCMeasure k n hn1]
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        · rw [hn, canonicalState_limitHermSym3_pow_odd hk hM n,
            integral_pow_two_mul_add_one_dilutedSCMeasure, Complex.zero_re]
      rw [hlim_val] at hlim_shift
      refine hlim_shift.congr fun N ↦ ?_
      have hAB : (fun ω ↦ hermSymTensorMat (N + 1) k c c' (M (N + 1) ω)) =
          fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) x := by
        funext ω; rw [evalTensor_hermSymFreeWord]
      have hA_meas : AEMeasurable (fun ω ↦ evalTensor (N + 1) (M (N + 1) ω) x) (μ (N + 1)) :=
        aemeasurable_evalTensor hM (N + 1) x
      have hcongr := integral_pow_avgSpectralMeasure_evalTensor hM N x
        (fun ω ↦ by
          have h := hermSymTensorMat_isHermitian (N + 1) k c c' (M (N + 1) ω)
          rwa [← evalTensor_hermSymFreeWord (N + 1) k c c'] at h)
        hA_meas (m + 1)
      rw [avgSpectralMeasure_congr _ hAB _ _ _ hA_meas]
      exact hcongr.symm

end AvgSpectralMeasureAndMainAppl

end Papers.arxiv_2307_11439

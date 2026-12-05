module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_14748.Defs

/-!
# Periodic Smoothness Spaces and Tractability Notions

Defines the multivariate periodic smoothness Hilbert space $H^\omega(\mathbb{T}^d)$ on
`UnitAddTorus (Fin d)`, its continuous embeddings $\mathrm{APP}_{\infty, d}$ and
$\mathrm{APP}_{2, d}$, error criteria (`abs` and `nor`), information complexity
$n^\star(\varepsilon, d; \Lambda)$, and all twelve algebraic and exponential tractability notions
and exponents.

## Main declarations

* `Papers.arxiv_2304_14748.PeriodicSobolevSpace`, `periodicEmbeddingInfty`,
  `periodicEmbeddingL2`: multivariate periodic smoothness space $H^\omega(\mathbb{T}^d)$ and
  embeddings $\mathrm{APP}_{\infty, d}$, $\mathrm{APP}_{2, d}$.
* `Papers.arxiv_2304_14748.ErrorCriterion`, `criVal`, `infoComplexity`, `IsAlgSPT`,
  `algSPTExponent`, `IsAlgPT`, `IsAlgQPT`, `algQPTExponent`, `IsAlgUWT`, `IsAlgWT`, `IsAlgSTWT`,
  `IsExpSPT`, `expSPTExponent`, `IsExpPT`, `IsExpQPT`, `expQPTExponent`, `IsExpUWT`, `IsExpWT`,
  `IsExpSTWT`: error criteria, information complexity, and algebraic/exponential tractability
  notions with their exponents.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 2, Subsections 2.2–2.3):
* Subsection 2.2: `PeriodicSobolevSpace`, `norm_mFourier_apply`,
  `periodicEmbeddingInfty`, `periodicEmbeddingL2`.
* Subsection 2.3 (`\label{2.11}`–`\label{2.15}`): `ErrorCriterion`, `criVal`, `infoComplexity`,
  `IsAlgSPT`, `algSPTExponent`, `IsAlgPT`, `IsAlgQPT`, `algQPTExponent`, `IsAlgUWT`, `IsAlgWT`,
  `IsAlgSTWT`, `IsExpSPT`, `expSPTExponent`, `IsExpPT`, `IsExpQPT`, `expQPTExponent`, `IsExpUWT`,
  `IsExpWT`, `IsExpSTWT`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2304_14748

/-! ### 1. Periodic Smoothness Spaces $H^\omega(\mathbb{T}^d)$ (Subsection 2.2) -/

section PeriodicSpaces

/-- The multivariate periodic smoothness Hilbert space $H^\omega(\mathbb{T}^d)$ on
`UnitAddTorus (Fin d)` with Fourier weight `ω : (Fin d → ℤ) → ℝ`. -/
abbrev PeriodicSobolevSpace (d : ℕ) (ω : (Fin d → ℤ) → ℝ) : Type :=
  UnitAddTorus.WeightedFourierSpace d (fun h ↦ ω h ^ 2)

/-- Pointwise unit-modulus property `‖UnitAddTorus.mFourier h x‖ = 1` of Fourier characters on
`UnitAddTorus (Fin d)`. -/
theorem norm_mFourier_apply {d : ℕ} (h : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier h x‖ = 1 := by
  have hprod : UnitAddTorus.mFourier (-h) x * UnitAddTorus.mFourier h x = 1 := by
    rw [← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero]
    rfl
  rw [UnitAddTorus.mFourier_neg] at hprod
  have hn := congrArg norm hprod
  rw [norm_mul, RCLike.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (UnitAddTorus.mFourier h x)]

/-- Continuous embedding $\mathrm{APP}_{\infty, d} : H^\omega(\mathbb{T}^d) \to
C(\mathbb{T}^d, \mathbb{C})$ (equipped with the uniform norm). -/
noncomputable def periodicEmbeddingInfty (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    PeriodicSobolevSpace d ω →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨UnitAddTorus.WeightedFourierSpace.evalFun f,
        UnitAddTorus.WeightedFourierSpace.continuous_evalFun f⟩
      map_add' := fun f g ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply,
          UnitAddTorus.WeightedFourierSpace.evalFun_apply,
          UnitAddTorus.WeightedFourierSpace.coeff_add, add_mul]
        exact (UnitAddTorus.WeightedFourierSpace.summable_coeff_mul_mFourier f x).tsum_add
          (UnitAddTorus.WeightedFourierSpace.summable_coeff_mul_mFourier g x)
      map_smul' := fun c f ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul,
          UnitAddTorus.WeightedFourierSpace.evalFun_apply,
          UnitAddTorus.WeightedFourierSpace.coeff_smul, mul_assoc]
        exact tsum_mul_left }
    (Real.sqrt (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹)) fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr
        fun x ↦ ?_
      change ‖UnitAddTorus.WeightedFourierSpace.evalFun f x‖ ≤ _
      rw [UnitAddTorus.WeightedFourierSpace.evalFun_apply]
      calc ‖∑' h : Fin d → ℤ, f.coeff h * UnitAddTorus.mFourier h x‖
          ≤ ∑' h : Fin d → ℤ, ‖f.coeff h * UnitAddTorus.mFourier h x‖ :=
            norm_tsum_le_tsum_norm
              (UnitAddTorus.WeightedFourierSpace.summable_coeff_mul_mFourier f x).norm
        _ = ∑' h : Fin d → ℤ, ‖f.coeff h‖ :=
            tsum_congr fun h ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
        _ ≤ Real.sqrt (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) * ‖f‖ :=
            UnitAddTorus.WeightedFourierSpace.tsum_norm_coeff_le f

/-- Pointwise evaluation of `periodicEmbeddingInfty`. -/
@[simp, grind =] theorem periodicEmbeddingInfty_apply (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (f : PeriodicSobolevSpace d ω) (x : UnitAddTorus (Fin d)) :
    periodicEmbeddingInfty d ω f x = UnitAddTorus.WeightedFourierSpace.evalFun f x := by rfl

/-- Continuous embedding $\mathrm{APP}_{2, d} : H^\omega(\mathbb{T}^d) \to L_2(\mathbb{T}^d)$. -/
noncomputable def periodicEmbeddingL2 (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    PeriodicSobolevSpace d ω →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  UnitAddTorus.WeightedFourierSpace.toL2

end PeriodicSpaces

/-! ### 2. Error Criteria, Information Complexity, and Tractability Notions (Subsection 2.3) -/

section TractabilityDefs

/-- Error criterion: absolute (`abs`, `CRI_d = 1`) versus normalized (`nor`, `CRI_d = e_0`). -/
inductive ErrorCriterion : Type
  | abs
  | nor
  deriving DecidableEq, Repr

/-- Threshold multiplier `CRI_d` for error criterion `star`. -/
def criVal (star : ErrorCriterion) (e₀ : ℝ) : ℝ :=
  match star with
  | ErrorCriterion.abs => 1
  | ErrorCriterion.nor => e₀

/-- Definitional evaluation of `criVal` on `abs`. -/
@[simp, grind =] theorem criVal_abs (e₀ : ℝ) : criVal ErrorCriterion.abs e₀ = 1 := by rfl

/-- Definitional evaluation of `criVal` on `nor`. -/
@[simp, grind =] theorem criVal_nor (e₀ : ℝ) : criVal ErrorCriterion.nor e₀ = e₀ := by rfl

/-- Information complexity `n^⋆(ε, d; Λ) := inf {n : e(n, d; Λ) ≤ ε CRI_d}`. -/
noncomputable def infoComplexity (eErr : ℕ → ℝ) (star : ErrorCriterion) (e₀ : ℝ) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | eErr n ≤ ε * criVal star e₀}

/-- Definitional unfolding of `infoComplexity`. -/
theorem infoComplexity_def (eErr : ℕ → ℝ) (star : ErrorCriterion) (e₀ : ℝ) (ε : ℝ) :
    infoComplexity eErr star e₀ ε = sInf {n : ℕ | eErr n ≤ ε * criVal star e₀} := by rfl

/-- Monotonicity of `infoComplexity` when `eErr₁ ≤ eErr₂` and the error levels are attainable. -/
theorem infoComplexity_mono {eErr₁ eErr₂ : ℕ → ℝ} (herr : ∀ n, eErr₁ n ≤ eErr₂ n)
    (star : ErrorCriterion) (e₀ ε : ℝ)
    (hatt : ∃ n : ℕ, eErr₂ n ≤ ε * criVal star e₀) :
    infoComplexity eErr₁ star e₀ ε ≤ infoComplexity eErr₂ star e₀ ε := by
  obtain ⟨n₀, hn₀⟩ := hatt
  have hne : {n : ℕ | eErr₂ n ≤ ε * criVal star e₀}.Nonempty := ⟨n₀, hn₀⟩
  have hmem : infoComplexity eErr₂ star e₀ ε ∈ {n : ℕ | eErr₂ n ≤ ε * criVal star e₀} :=
    Nat.sInf_mem hne
  exact Nat.sInf_le ((herr _).trans hmem)

/-- Upper bound `infoComplexity eErr star e₀ ε ≤ n` whenever `eErr n ≤ ε * criVal star e₀`. -/
theorem infoComplexity_le_of_err_le {eErr : ℕ → ℝ} {star : ErrorCriterion} {e₀ ε : ℝ} {n : ℕ}
    (h : eErr n ≤ ε * criVal star e₀) :
    infoComplexity eErr star e₀ ε ≤ n :=
  Nat.sInf_le h

/-- Error guarantee `eErr (infoComplexity eErr star e₀ ε) ≤ ε * criVal star e₀` whenever the
threshold is attainable. -/
theorem err_infoComplexity_le {eErr : ℕ → ℝ} {star : ErrorCriterion} {e₀ ε : ℝ}
    (hatt : ∃ n : ℕ, eErr n ≤ ε * criVal star e₀) :
    eErr (infoComplexity eErr star e₀ ε) ≤ ε * criVal star e₀ := by
  obtain ⟨n₀, hn₀⟩ := hatt
  have hne : {n : ℕ | eErr n ≤ ε * criVal star e₀}.Nonempty := ⟨n₀, hn₀⟩
  exact Nat.sInf_mem hne

/-- Algebraically strongly polynomially tractable (`ALG-SPT`): `∃ C > 0, p ≥ 0` such that
`n^⋆(ε, d) ≤ C ε^{-p}` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
@[expose] def IsAlgSPT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∃ (C : ℝ) (p : ℝ), 0 < C ∧ 0 ≤ p ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → (nComp d ε : ℝ) ≤ C * ε⁻¹ ^ p

/-- Exponent `ALG-p^⋆(Λ)` of `ALG-SPT` in `ℝ≥0∞`. -/
@[expose] noncomputable def algSPTExponent (nComp : ℕ → ℝ → ℕ) : ℝ≥0∞ :=
  ⨅ (p : ℝ≥0) (_ : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → (nComp d ε : ℝ) ≤ C * ε⁻¹ ^ (p : ℝ)), (p : ℝ≥0∞)

/-- Algebraically polynomially tractable (`ALG-PT`): `∃ C > 0, p, q ≥ 0` such that
`n^⋆(ε, d) ≤ C d^q ε^{-p}` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
@[expose] def IsAlgPT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∃ (C : ℝ) (p q : ℝ), 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤ C * (d : ℝ) ^ q * ε⁻¹ ^ p

/-- Algebraically quasi-polynomially tractable (`ALG-QPT`): `∃ C > 0, t ≥ 0` such that
`n^⋆(ε, d) ≤ C exp(t (1 + ln d)(1 + ln ε^{-1}))` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
@[expose] def IsAlgQPT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∃ (C : ℝ) (t : ℝ), 0 < C ∧ 0 ≤ t ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤ C * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹))

/-- Exponent `ALG-t^⋆(Λ)` of `ALG-QPT` in `ℝ≥0∞`. -/
@[expose] noncomputable def algQPTExponent (nComp : ℕ → ℝ → ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤ C * Real.exp ((t : ℝ) * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹))),
    (t : ℝ≥0∞)

/-- Algebraically `(s, t)`-weakly tractable (`ALG-(s,t)-WT`):
`lim_{ε^{-1} + d → ∞} ln n^⋆(ε, d) / (ε^{-s} + d^t) = 0`. -/
@[expose] def IsAlgSTWT (nComp : ℕ → ℝ → ℕ) (s t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
    M ≤ ε⁻¹ + (d : ℝ) →
      |Real.log (nComp d ε : ℝ) / (ε⁻¹ ^ s + (d : ℝ) ^ t)| < δ

/-- Algebraically weakly tractable (`ALG-WT`): `ALG-(1, 1)-WT`. -/
@[expose] def IsAlgWT (nComp : ℕ → ℝ → ℕ) : Prop :=
  IsAlgSTWT nComp 1 1

/-- Algebraically uniformly weakly tractable (`ALG-UWT`): `ALG-(α, β)-WT` for all `α, β > 0`. -/
@[expose] def IsAlgUWT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → IsAlgSTWT nComp α β

/-- Exponentially strongly polynomially tractable (`EXP-SPT`): `∃ C > 0, p ≥ 0` such that
`n^⋆(ε, d) ≤ C (ln ε^{-1} + 1)^p` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
@[expose] def IsExpSPT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∃ (C : ℝ) (p : ℝ), 0 < C ∧ 0 ≤ p ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ p

/-- Exponent `EXP-p^⋆(Λ)` of `EXP-SPT` in `ℝ≥0∞`. -/
@[expose] noncomputable def expSPTExponent (nComp : ℕ → ℝ → ℕ) : ℝ≥0∞ :=
  ⨅ (p : ℝ≥0) (_ : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ (p : ℝ)), (p : ℝ≥0∞)

/-- Exponentially polynomially tractable (`EXP-PT`): `∃ C > 0, p, q ≥ 0` such that
`n^⋆(ε, d) ≤ C d^q (ln ε^{-1} + 1)^p` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
@[expose] def IsExpPT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∃ (C : ℝ) (p q : ℝ), 0 < C ∧ 0 ≤ p ∧ 0 ≤ q ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤ C * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p

/-- Exponentially quasi-polynomially tractable (`EXP-QPT`): `∃ C > 0, t ≥ 0` such that
`n^⋆(ε, d) ≤ C exp(t (1 + ln d)(1 + ln(ln ε^{-1} + 1)))` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
@[expose] def IsExpQPT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∃ (C : ℝ) (t : ℝ), 0 < C ∧ 0 ≤ t ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤
        C * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log (Real.log ε⁻¹ + 1)))

/-- Exponent `EXP-t^⋆(Λ)` of `EXP-QPT` in `ℝ≥0∞`. -/
@[expose] noncomputable def expQPTExponent (nComp : ℕ → ℝ → ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
      (nComp d ε : ℝ) ≤
        C * Real.exp ((t : ℝ) * (1 + Real.log (d : ℝ)) * (1 + Real.log (Real.log ε⁻¹ + 1)))),
    (t : ℝ≥0∞)

/-- Exponentially `(s, t)`-weakly tractable (`EXP-(s,t)-WT`):
`lim_{ε^{-1} + d → ∞} ln n^⋆(ε, d) / ((1 + ln ε^{-1})^s + d^t) = 0`. -/
@[expose] def IsExpSTWT (nComp : ℕ → ℝ → ℕ) (s t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 →
    M ≤ ε⁻¹ + (d : ℝ) →
      |Real.log (nComp d ε : ℝ) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t)| < δ

/-- Exponentially weakly tractable (`EXP-WT`): `EXP-(1, 1)-WT`. -/
@[expose] def IsExpWT (nComp : ℕ → ℝ → ℕ) : Prop :=
  IsExpSTWT nComp 1 1

/-- Exponentially uniformly weakly tractable (`EXP-UWT`): `EXP-(α, β)-WT` for all `α, β > 0`. -/
@[expose] def IsExpUWT (nComp : ℕ → ℝ → ℕ) : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → IsExpSTWT nComp α β

end TractabilityDefs

end Papers.arxiv_2304_14748

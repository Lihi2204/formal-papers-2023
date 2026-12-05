module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.DriftTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stopping-Time Core, Constants, and Counterexample for Corollary A.2 (`arXiv:2303.04239`)

Core infrastructure for Corollary A.2 (`MainCor`, L112–130) of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `mainCor_counterexample`: 2-state `Bool` counterexample showing that the literal global statement
  of Corollary A.2 fails for initial states `x ∉ C` without an outside-`C` return-time bound.
* Effective quantitative constants `mainCorEscapeCap`, `mainCorRate`, `mainCorContraction`,
  `mainCorSetConst`, `mainCorConst`, `mainCorDriftR1`, `mainCorDriftM1`, `mainCorDriftRate`, and
  `mainCorDriftConst`, with positivity/contraction estimates.
* Iterated stopping-time strong Markov lemmas (`ae_nthReturn_ne_top_and_mem_of_mem`,
  `measurableSet_stopping_eq`, `measurableSet_stopping_lt`, `setLIntegral_nthReturn_mul_le`,
  `weightedSumUpTo_firstReturnTime_le_tsum_nthReturn`).
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Counterexample to the Literal Global Statement of Corollary A.2 (`MainCor`) -/

section Counterexample

/-- **Counterexample to the literal global statement of Corollary A.2 (`MainCor`, L112–130)**:
on `Bool` with the identity kernel `Kernel.id`, `C = B = {false}`, `V ≡ 1`, `r₁ = 2`, `M₀ = 1`,
`N₀ = 1`, and `c = 1`, every stated hypothesis of Corollary A.2 holds on `C`, yet at `x = true ∉ C`
we have `firstReturnTime {false} = ⊤` `ℙ_true`-a.s. and `weightedSumUpTo V r₂ (τ_B)` integrates to
`⊤` for every `r₂ > 1`. -/
theorem mainCor_counterexample :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (V : Bool → ℝ) (C B : Set Bool)
      (r₁ M₀ c : ℝ) (N₀ : ℕ),
      Measurable V ∧ (∀ x, 1 ≤ V x) ∧ MeasurableSet C ∧ MeasurableSet B ∧
      1 < r₁ ∧ 0 ≤ M₀ ∧ 1 ≤ N₀ ∧ 0 < c ∧
      (∀ x ∈ C, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
        ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal M₀) ∧
      IsQuantPetite κ C B N₀ c ∧
      ∀ r₂ : ℝ, 1 < r₂ →
        ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω
          ∂markovChainLaw (Measure.dirac true) κ = ⊤ := by
  refine ⟨Kernel.id, inferInstance, fun _ ↦ 1, {false}, {false}, 2, 1, 1, 1,
    measurable_const, fun _ ↦ le_rfl, measurableSet_singleton false, measurableSet_singleton false,
    by norm_num, by norm_num, le_rfl, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (Kernel.id : Kernel Bool Bool),
        firstReturnTime ({false} : Set Bool) ω = 1 := by
      have hev1 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (Kernel.id : Kernel Bool Bool),
          ω 1 = false := by
        rw [ae_iff]
        have hcomp : {ω : ℕ → Bool | ω 1 ≠ false} = (fun ω ↦ ω 1) ⁻¹' ({false}ᶜ) := rfl
        rw [hcomp,
          ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false).compl,
          Measure.markovChainLaw_map_eval, pow_one,
          Measure.dirac_bind (Kernel.id : Kernel Bool Bool).measurable, Kernel.id_apply]
        simp
      filter_upwards [hev1] with ω hω
      refine le_antisymm (firstReturnTime_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hω⟩)
        (one_le_firstReturnTime _ ω)
    have hsum : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (Kernel.id : Kernel Bool Bool),
        weightedSumUpTo (fun _ ↦ (1 : ℝ)) 2 (firstReturnTime {false} ω) ω = 1 := by
      filter_upwards [hae] with ω hω
      rw [hω]
      change weightedSumUpTo (fun _ ↦ (1 : ℝ)) 2 ((1 : ℕ) : WithTop ℕ) ω = 1
      rw [weightedSumUpTo_coe]
      simp
    rw [lintegral_congr_ae hsum, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
  · refine isQuantPetite_iff.mpr ⟨le_rfl, by norm_num, fun x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx, ENNReal.ofReal_one]
    have hev1 : markovChainLaw (Measure.dirac false) (Kernel.id : Kernel Bool Bool)
        {ω | firstReturnTime {false} ω ≤ ((1 : ℕ) : WithTop ℕ)} = 1 := by
      have hsub : {ω : ℕ → Bool | ω 1 = false} ⊆
          {ω : ℕ → Bool | firstReturnTime {false} ω ≤ ((1 : ℕ) : WithTop ℕ)} := fun ω hω ↦
        firstReturnTime_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hω⟩
      refine le_antisymm prob_le_one ?_
      have h1 : markovChainLaw (Measure.dirac false) (Kernel.id : Kernel Bool Bool)
          ((fun ω : ℕ → Bool ↦ ω 1) ⁻¹' {false}) = 1 := by
        rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false),
          Measure.markovChainLaw_map_eval, pow_one,
          Measure.dirac_bind (Kernel.id : Kernel Bool Bool).measurable, Kernel.id_apply]
        simp
      exact h1.symm.trans_le (measure_mono hsub)
    exact hev1.ge
  · intro r₂ hr₂
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (Kernel.id : Kernel Bool Bool),
        firstReturnTime ({false} : Set Bool) ω = ⊤ := by
      have hall : ∀ k : ℕ, ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (Kernel.id : Kernel Bool Bool),
          ω k = true := fun k ↦ by
        rw [ae_iff]
        have hcomp : {ω : ℕ → Bool | ω k ≠ true} = (fun ω ↦ ω k) ⁻¹' ({true}ᶜ) := rfl
        have hpow : ∀ n : ℕ, ((Kernel.id : Kernel Bool Bool) ^ n) = Kernel.id := by
          intro n
          induction n with
          | zero => simp [Kernel.one_def]
          | succ n ih => rw [pow_succ, ih, ← Kernel.one_def, mul_one]
        rw [hcomp, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true).compl,
          Measure.markovChainLaw_map_eval, hpow k,
          Measure.dirac_bind (Kernel.id : Kernel Bool Bool).measurable, Kernel.id_apply]
        simp
      filter_upwards [ae_all_iff.mpr hall] with ω hω
      rw [firstReturnTime_eq_top_iff]
      intro k _ hmem
      rw [hω k] at hmem
      simp at hmem
    have hae_top : ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (Kernel.id : Kernel Bool Bool),
        weightedSumUpTo (fun _ ↦ (1 : ℝ)) r₂ (firstReturnTime {false} ω) ω = ⊤ := by
      filter_upwards [hae] with ω hω
      rw [hω]
      exact weightedSumUpTo_eq_top_of_ge (fun _ ↦ le_rfl) hr₂.le ω
    rw [lintegral_congr_ae hae_top, lintegral_const, measure_univ, ENNReal.top_mul one_ne_zero]

end Counterexample

/-! ### 2. Explicit Effective Constants for Corollary A.2 (`MainCor`) -/

section Constants

/-- Effective escape-probability cap `q ∈ [1/2, 1)` used to define `mainCorRate` smoothly even
when `c = 1`. -/
def mainCorEscapeCap (c : ℝ) : ℝ := max (1 - min c 1) (1 / 2)

/-- Definitional unfolding of `mainCorEscapeCap`. -/
theorem mainCorEscapeCap_def (c : ℝ) : mainCorEscapeCap c = max (1 - min c 1) (1 / 2) := by rfl

/-- Effective exponent bound `ρ > 1` for Corollary A.2 (`MainCor`), depending only on
`(r₁, M₀, c, N₀)`. -/
def mainCorRate (r₁ M₀ c : ℝ) (N₀ : ℕ) : ℝ :=
  min (Real.sqrt r₁)
    (Real.sqrt (1 + ((mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) - 1) / max M₀ 1))

/-- Definitional unfolding of `mainCorRate`. -/
theorem mainCorRate_def (r₁ M₀ c : ℝ) (N₀ : ℕ) :
    mainCorRate r₁ M₀ c N₀ =
      min (Real.sqrt r₁)
        (Real.sqrt (1 + ((mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) - 1) / max M₀ 1)) := by
  rfl

/-- Strict upper bound `mainCorEscapeCap c < 1` for `c > 0`. -/
theorem mainCorEscapeCap_lt_one {c : ℝ} (hc : 0 < c) : mainCorEscapeCap c < 1 := by
  rw [mainCorEscapeCap]
  refine max_lt (by linarith [lt_min hc zero_lt_one]) (by norm_num)

/-- Positivity of `mainCorEscapeCap c`. -/
theorem mainCorEscapeCap_pos (c : ℝ) : 0 < mainCorEscapeCap c := by
  rw [mainCorEscapeCap]
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- The effective rate `mainCorRate r₁ M₀ c N₀` strictly exceeds `1` whenever `1 < r₁`, `0 < c`,
and `1 ≤ N₀`. -/
theorem one_lt_mainCorRate {r₁ M₀ c : ℝ} (hr₁ : 1 < r₁) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    1 < mainCorRate r₁ M₀ c N₀ := by
  rw [mainCorRate]
  refine lt_min (Real.lt_sqrt_of_sq_lt (by norm_num; exact hr₁)) (Real.lt_sqrt_of_sq_lt ?_)
  have hq0 := mainCorEscapeCap_pos c
  have hq1 := mainCorEscapeCap_lt_one hc
  have hNpos : 0 < (2 * (N₀ : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  have hlt1 : (mainCorEscapeCap c) ^ ((2 * (N₀ : ℝ))⁻¹) < 1 :=
    Real.rpow_lt_one hq0.le hq1 hNpos
  have hpos_rpow : 0 < (mainCorEscapeCap c) ^ ((2 * (N₀ : ℝ))⁻¹) :=
    Real.rpow_pos_of_pos hq0 _
  have hgt1 : 1 < (mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) := by
    rw [Real.rpow_neg hq0.le]
    exact (one_lt_inv₀ hpos_rpow).mpr hlt1
  have hM0 : (0 : ℝ) < max M₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  rw [one_pow]
  exact lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hgt1) hM0)

/-- Effective contraction factor `θ < 1` over `N₀` returns to `C` in Corollary A.2. -/
def mainCorContraction (M₀ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) : ℝ :=
  Real.sqrt ((1 + (r₂ ^ 2 - 1) * max M₀ 1) ^ N₀ * mainCorEscapeCap c)

/-- Definitional unfolding of `mainCorContraction`. -/
theorem mainCorContraction_def (M₀ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) :
    mainCorContraction M₀ c N₀ r₂ =
      Real.sqrt ((1 + (r₂ ^ 2 - 1) * max M₀ 1) ^ N₀ * mainCorEscapeCap c) := by rfl

/-- Effective bound `D_C` on `C` in Corollary A.2, depending only on `(M₀, c, N₀, r₂)`. -/
def mainCorSetConst (M₀ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) : ℝ :=
  (max M₀ 1 * ∑ j ∈ Finset.range N₀, (1 + (r₂ - 1) * max M₀ 1) ^ j) /
    (1 - mainCorContraction M₀ c N₀ r₂)

/-- Definitional unfolding of `mainCorSetConst`. -/
theorem mainCorSetConst_def (M₀ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) :
    mainCorSetConst M₀ c N₀ r₂ =
      (max M₀ 1 * ∑ j ∈ Finset.range N₀, (1 + (r₂ - 1) * max M₀ 1) ^ j) /
        (1 - mainCorContraction M₀ c N₀ r₂) := by rfl

/-- Effective global bound `D` in the repaired global Corollary A.2, depending only on
`(M₀, M₁, c, N₀, r₂)`. -/
def mainCorConst (M₀ M₁ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) : ℝ :=
  M₁ + mainCorSetConst M₀ c N₀ r₂ * (1 + (r₂ - 1) * M₁)

/-- Definitional unfolding of `mainCorConst`. -/
theorem mainCorConst_def (M₀ M₁ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) :
    mainCorConst M₀ M₁ c N₀ r₂ = M₁ + mainCorSetConst M₀ c N₀ r₂ * (1 + (r₂ - 1) * M₁) := by rfl

/-- Strict contraction `mainCorContraction M₀ c N₀ r₂ < 1` when `1 < r₂ < mainCorRate`. -/
theorem mainCorContraction_lt_one {r₁ M₀ c r₂ : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀) :
    mainCorContraction M₀ c N₀ r₂ < 1 := by
  have hq0 := mainCorEscapeCap_pos c
  have hq1 := mainCorEscapeCap_lt_one hc
  have hr₂_sq : r₂ ^ 2 < 1 + ((mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) - 1) / max M₀ 1 := by
    have hlt := lt_of_lt_of_le hr₂_lt (min_le_right _ _)
    have hsq := mul_self_lt_mul_self (zero_le_one.trans hr₂1.le) hlt
    rw [Real.mul_self_sqrt (by
      have hge1 : 1 ≤ (mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) := by
        rw [Real.rpow_neg hq0.le, one_le_inv₀ (Real.rpow_pos_of_pos hq0 _)]
        exact Real.rpow_le_one hq0.le hq1.le (by positivity)
      have hM0_nonneg : (0 : ℝ) ≤ max M₀ 1 := zero_le_one.trans (le_max_right M₀ 1)
      linarith [div_nonneg (sub_nonneg.mpr hge1) hM0_nonneg]), ← sq] at hsq
    exact hsq
  have hM0_pos : (0 : ℝ) < max M₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hbase_lt : 1 + (r₂ ^ 2 - 1) * max M₀ 1 <
      (mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) := by
    have h1 : r₂ ^ 2 - 1 < ((mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) - 1) / max M₀ 1 := by
      linarith
    have h2 : (r₂ ^ 2 - 1) * max M₀ 1 < (mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹)) - 1 :=
      (lt_div_iff₀ hM0_pos).mp h1
    linarith
  have hbase_nonneg : 0 ≤ 1 + (r₂ ^ 2 - 1) * max M₀ 1 := by
    have hr₂_sq1 : 1 ≤ r₂ ^ 2 := one_le_pow₀ hr₂1.le
    nlinarith [le_max_right M₀ 1]
  have hpow_lt : (1 + (r₂ ^ 2 - 1) * max M₀ 1) ^ N₀ <
      ((mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹))) ^ N₀ :=
    pow_lt_pow_left₀ hbase_lt hbase_nonneg (by omega)
  have hN_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pow_eq : ((mainCorEscapeCap c) ^ (-((2 * (N₀ : ℝ))⁻¹))) ^ N₀ =
      (mainCorEscapeCap c) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1
    field_simp [hN_ne]
  have hprod_lt : (1 + (r₂ ^ 2 - 1) * max M₀ 1) ^ N₀ * mainCorEscapeCap c < 1 := by
    calc (1 + (r₂ ^ 2 - 1) * max M₀ 1) ^ N₀ * mainCorEscapeCap c
        < (mainCorEscapeCap c) ^ (-(1 / 2 : ℝ)) * mainCorEscapeCap c := by
          rw [← hq_pow_eq]
          exact mul_lt_mul_of_pos_right hpow_lt hq0
      _ = (mainCorEscapeCap c) ^ (-(1 / 2 : ℝ)) * (mainCorEscapeCap c) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (mainCorEscapeCap c) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hq0]
          norm_num
      _ < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  rw [mainCorContraction, Real.sqrt_lt' zero_lt_one]
  simpa only [one_pow] using hprod_lt

/-- Nonnegativity of `mainCorContraction`. -/
theorem mainCorContraction_nonneg (M₀ c : ℝ) (N₀ : ℕ) (r₂ : ℝ) :
    0 ≤ mainCorContraction M₀ c N₀ r₂ :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `mainCorSetConst` in the valid parameter regime. -/
theorem mainCorSetConst_nonneg {r₁ M₀ c r₂ : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀) :
    0 ≤ mainCorSetConst M₀ c N₀ r₂ := by
  rw [mainCorSetConst]
  have hden : 0 < 1 - mainCorContraction M₀ c N₀ r₂ :=
    sub_pos.mpr (mainCorContraction_lt_one hc hN₀ hr₂1 hr₂_lt)
  have hsum : 0 ≤ ∑ j ∈ Finset.range N₀, (1 + (r₂ - 1) * max M₀ 1) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by nlinarith [le_max_right M₀ 1]) _
  exact div_nonneg (mul_nonneg (by positivity) hsum) hden.le

/-- Nonnegativity of `mainCorConst` in the valid parameter regime. -/
theorem mainCorConst_nonneg {r₁ M₀ M₁ c r₂ : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hM₁ : 0 ≤ M₁) (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀) :
    0 ≤ mainCorConst M₀ M₁ c N₀ r₂ := by
  rw [mainCorConst]
  have hset := mainCorSetConst_nonneg hc hN₀ hr₂1 hr₂_lt
  have hfac : 0 ≤ 1 + (r₂ - 1) * M₁ := by nlinarith
  exact add_nonneg hM₁ (mul_nonneg hset hfac)

/-- Auxiliary `r₁` choice `(1 + lam⁻¹) / 2` in `(1, lam⁻¹)` for `mainCor_of_drift`. -/
def mainCorDriftR1 (lam : ℝ) : ℝ := (1 + lam⁻¹) / 2

/-- Definitional unfolding of `mainCorDriftR1`. -/
theorem mainCorDriftR1_def (lam : ℝ) : mainCorDriftR1 lam = (1 + lam⁻¹) / 2 := by rfl

/-- Auxiliary global `τ_C` constant `M₁` from Theorem A.1 at `mainCorDriftR1 lam`. -/
def mainCorDriftM1 (lam b : ℝ) : ℝ :=
  (1 + mainCorDriftR1 lam * b) / (1 - lam * mainCorDriftR1 lam)

/-- Definitional unfolding of `mainCorDriftM1`. -/
theorem mainCorDriftM1_def (lam b : ℝ) :
    mainCorDriftM1 lam b = (1 + mainCorDriftR1 lam * b) / (1 - lam * mainCorDriftR1 lam) := by rfl

/-- Effective exponent bound `ρ > 1` for `mainCor_of_drift`, depending only on
`(lam, b, c, M_C, N₀)`. -/
def mainCorDriftRate (lam b c M_C : ℝ) (N₀ : ℕ) : ℝ :=
  mainCorRate (mainCorDriftR1 lam) (mainCorDriftM1 lam b * M_C) c N₀

/-- Definitional unfolding of `mainCorDriftRate`. -/
theorem mainCorDriftRate_def (lam b c M_C : ℝ) (N₀ : ℕ) :
    mainCorDriftRate lam b c M_C N₀ =
      mainCorRate (mainCorDriftR1 lam) (mainCorDriftM1 lam b * M_C) c N₀ := by rfl

/-- Effective global bound `D` for `mainCor_of_drift`, depending only on
`(lam, b, c, M_C, N₀, r₂)`. -/
def mainCorDriftConst (lam b c M_C : ℝ) (N₀ : ℕ) (r₂ : ℝ) : ℝ :=
  mainCorConst (mainCorDriftM1 lam b * M_C) (mainCorDriftM1 lam b) c N₀ r₂

/-- Definitional unfolding of `mainCorDriftConst`. -/
theorem mainCorDriftConst_def (lam b c M_C : ℝ) (N₀ : ℕ) (r₂ : ℝ) :
    mainCorDriftConst lam b c M_C N₀ r₂ =
      mainCorConst (mainCorDriftM1 lam b * M_C) (mainCorDriftM1 lam b) c N₀ r₂ := by rfl

/-- Lower bound `1 < mainCorDriftR1 lam` whenever `0 < lam < 1`. -/
theorem one_lt_mainCorDriftR1 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    1 < mainCorDriftR1 lam := by
  rw [mainCorDriftR1]
  have hinv : 1 < lam⁻¹ := (one_lt_inv₀ hlam0).mpr hlam1
  linarith

/-- Sub-criticality `lam * mainCorDriftR1 lam < 1` whenever `0 < lam < 1`. -/
theorem mul_mainCorDriftR1_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    lam * mainCorDriftR1 lam < 1 := by
  rw [mainCorDriftR1]
  have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0.ne'
  nlinarith

/-- Nonnegativity of `mainCorDriftM1 lam b` when `0 < lam < 1` and `0 ≤ b`. -/
theorem mainCorDriftM1_nonneg {lam b : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 0 ≤ b) :
    0 ≤ mainCorDriftM1 lam b := by
  rw [mainCorDriftM1]
  have h1 := (zero_le_one.trans (one_lt_mainCorDriftR1 hlam0 hlam1).le)
  have h2 := sub_pos.mpr (mul_mainCorDriftR1_lt_one hlam0 hlam1)
  exact div_nonneg (by nlinarith) h2.le

/-- Strict lower bound `1 < mainCorDriftRate lam b c M_C N₀` when `0 < lam < 1`, `0 < c`, and
`1 ≤ N₀`. -/
theorem one_lt_mainCorDriftRate {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (b : ℝ) {c : ℝ} (hc : 0 < c) (M_C : ℝ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    1 < mainCorDriftRate lam b c M_C N₀ :=
  one_lt_mainCorRate (one_lt_mainCorDriftR1 hlam0 hlam1) hc hN₀

end Constants

/-! ### 3. Stopping-Time Strong Markov Core for `mainCor_on_set` and `mainCor_global` -/

section MainCorProofs

variable {S : Type*} [MeasurableSpace S]

private lemma ae_eval_zero_mem {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {x : S} (hx : x ∈ C) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 ∈ C := by
  rw [ae_iff]
  have hpre : {ω : ℕ → S | ω 0 ∉ C} = (fun ω ↦ ω 0) ⁻¹' Cᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hC.compl,
    markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hC.compl]
  simp [hx]

/-- If the `r₁`-weighted return sum to `C` has finite integral from `x`, then `firstReturnTime C`
is `ℙ_x`-almost surely finite. -/
theorem ae_firstReturnTime_ne_top_of_sum_le {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x) {C : Set S} (hC : MeasurableSet C)
    {r₁ M₀ : ℝ} (hr₁ : 1 < r₁) {x : S}
    (hret : ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal M₀) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, firstReturnTime C ω ≠ ⊤ := by
  have hlt : ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ < ⊤ :=
    hret.trans_lt ENNReal.ofReal_lt_top
  have hm := measurable_weightedSumUpTo hVm r₁ (measurable_firstReturnTime hC)
  filter_upwards [ae_lt_top hm hlt.ne] with ω hω htop
  rw [htop, weightedSumUpTo_eq_top_of_ge hV1 hr₁.le ω] at hω
  exact lt_irrefl ⊤ hω

/-- All iterated return times `nthReturn C k` are `ℙ_x`-almost surely finite and land in `C`
when started from `x ∈ C`. -/
theorem ae_nthReturn_ne_top_and_mem_of_mem {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C)
    (hfin_C : ∀ y ∈ C, ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) κ, firstReturnTime C ω ≠ ⊤) :
    ∀ (k : ℕ) {x : S}, x ∈ C →
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
        nthReturn C k ω ≠ ⊤ ∧ stoppedValue (fun n w ↦ w n) (nthReturn C k) ω ∈ C
  | 0, x, hx => by
    filter_upwards [ae_eval_zero_mem hC hx] with ω hω
    refine ⟨by simp, ?_⟩
    rw [stoppedValue, nthReturn_zero]
    simpa [WithTop.untopA] using hω
  | k + 1, x, hx => by
    have ih := ae_nthReturn_ne_top_and_mem_of_mem hC hfin_C k hx
    set P := markovChainLaw (Measure.dirac x) κ
    set τ := nthReturn C k
    have hτ := isStoppingTime_nthReturn hC k
    let B : Set (ℕ → S) := {w : ℕ → S | firstReturnTime C w = ⊤}
    have hB : MeasurableSet B :=
      (measurableSet_singleton ⊤).preimage (measurable_firstReturnTime hC)
    have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac x) κ hτ MeasurableSet.univ hB
    have hzero_int : ∫⁻ ω in Set.univ ∩ {ω | τ ω ≠ ⊤},
        markovChainLaw (Measure.dirac (stoppedValue (fun n w ↦ w n) τ ω)) κ B ∂P = 0 := by
      have hae0 : ∀ᵐ ω ∂P, ω ∈ Set.univ ∩ {ω | τ ω ≠ ⊤} →
          markovChainLaw (Measure.dirac (stoppedValue (fun n w ↦ w n) τ ω)) κ B = 0 := by
        filter_upwards [ih] with ω ⟨_, hmem⟩ _
        simpa [B] using ae_iff.mp (hfin_C _ hmem)
      exact le_antisymm
        ((setLIntegral_mono_ae aemeasurable_const (hae0.mono fun _ h hx ↦ (h hx).le)).trans_eq
          (by simp))
        bot_le
    have hnull_shift : P ({ω | τ ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift S)^[n]) τ ⁻¹' B) = 0 := by
      rw [← Set.univ_inter {ω | τ ω ≠ ⊤}]
      exact hsm.trans hzero_int
    have hae_shift : ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
        firstReturnTime C (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ≠ ⊤ := by
      rw [ae_iff]
      convert hnull_shift using 2
      ext ω
      simp [B]
    have hae_fin : ∀ᵐ ω ∂P, nthReturn C (k + 1) ω ≠ ⊤ := by
      filter_upwards [ih, hae_shift] with ω ⟨hk_fin, _⟩ hsh_fin
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hk_fin
      have hu : nthReturn C k ω = WithTop.some m := hm.symm
      have huA : (τ ω).untopA = m := by rw [show τ ω = WithTop.some m from hu]; rfl
      have hsh' : firstReturnTime C ((shift S)^[m] ω) ≠ ⊤ := by
        have := hsh_fin hk_fin
        dsimp only [stoppedValue] at this
        rwa [huA] at this
      rw [nthReturn_succ, hu, WithTop.recTopCoe_coe]
      exact WithTop.add_ne_top.mpr ⟨WithTop.natCast_ne_top m, hsh'⟩
    filter_upwards [hae_fin] with ω hfin
    exact ⟨hfin, stoppedValue_nthReturn_succ_mem hfin⟩

private lemma iSup_piLE_eq_pi :
    (⨆ t, Filtration.piLE (X := fun _ : ℕ ↦ S) t) = MeasurableSpace.pi :=
  le_antisymm (iSup_le (Filtration.le _)) (iSup_le fun n ↦
    MeasurableSpace.comap_le_iff_le_map.mpr fun _ hs ↦ le_iSup
      (Filtration.piLE (X := fun _ : ℕ ↦ S)) n _
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) n hs))

/-- Level sets `{ω | τ ω = WithTop.some m}` belong to the stopped σ-algebra
`hτ.measurableSpace`. -/
theorem measurableSet_stopping_eq {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) (m : ℕ) :
    MeasurableSet[hτ.measurableSpace] {ω : ℕ → S | τ ω = WithTop.some m} := by
  rw [IsStoppingTime.measurableSet, iSup_piLE_eq_pi]
  refine ⟨(measurableSet_singleton _).preimage hτ.measurable', fun n ↦ ?_⟩
  by_cases hmn : m ≤ n
  · have heq : {ω : ℕ → S | τ ω = WithTop.some m} ∩ {ω : ℕ → S | τ ω ≤ WithTop.some n} =
        {ω : ℕ → S | τ ω = WithTop.some m} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro h
      rw [h]
      exact WithTop.coe_le_coe.mpr hmn
    rw [heq]
    exact Filtration.mono _ hmn _ (hτ.measurableSet_eq_of_countable m)
  · have heq : {ω : ℕ → S | τ ω = WithTop.some m} ∩ {ω : ℕ → S | τ ω ≤ WithTop.some n} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro h
      rw [h]
      exact WithTop.coe_lt_coe.mpr (Nat.lt_of_not_le hmn)
    rw [heq]
    exact @MeasurableSet.empty _ (Filtration.piLE n)

/-- Strict comparison sets `{ω | τ ω < σ ω}` between stopping times belong to
`hτ.measurableSpace`. -/
theorem measurableSet_stopping_lt {τ σ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ) :
    MeasurableSet[hτ.measurableSpace] {ω : ℕ → S | τ ω < σ ω} := by
  have heq_amb : {ω : ℕ → S | τ ω < σ ω} =
      ⋃ m : ℕ, {ω : ℕ → S | τ ω = WithTop.some m} ∩ {ω : ℕ → S | WithTop.some m < σ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      exact ⟨m, hm.symm, by rwa [hm]⟩
    · rintro ⟨m, hm, hlt⟩
      rwa [hm]
  rw [IsStoppingTime.measurableSet, iSup_piLE_eq_pi]
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [heq_amb]
    exact MeasurableSet.iUnion fun m ↦
      (Filtration.le _ m _ (hτ.measurableSet_eq_of_countable m)).inter
        (Filtration.le _ m _ (hσ.measurableSet_gt m))
  · have heq_n : {ω : ℕ → S | τ ω < σ ω} ∩ {ω : ℕ → S | τ ω ≤ WithTop.some n} =
        ⋃ m ∈ Finset.range (n + 1),
          ({ω : ℕ → S | τ ω = WithTop.some m} ∩ {ω : ℕ → S | WithTop.some m < σ ω}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hle⟩
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        have hmn : m ≤ n := WithTop.coe_le_coe.mp (hm ▸ hle)
        exact ⟨m, by omega, hm.symm, by rwa [hm]⟩
      · rintro ⟨m, hm, hτm, hlt⟩
        exact ⟨hτm ▸ hlt, hτm ▸ WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hm)⟩
    rw [heq_n]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact (Filtration.mono _ hmn _ (hτ.measurableSet_eq_of_countable m)).inter
      (Filtration.mono _ hmn _ (hσ.measurableSet_gt m))

/-- Strong Markov conditioning on `A ∈ (nthReturn C k).measurableSpace` where `ω ∈ A` lands in
`C` at time `nthReturn C k`. -/
theorem setLIntegral_nthReturn_mul_le (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) (k : ℕ) (x : S) {A : Set (ℕ → S)}
    (hA : MeasurableSet[(isStoppingTime_nthReturn hC k).measurableSpace] A)
    (hA_fin : A ⊆ {ω | nthReturn C k ω ≠ ⊤})
    (hY_C : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      ω ∈ A → stoppedValue (fun n w ↦ w n) (nthReturn C k) ω ∈ C)
    (r : ℝ) {g : (ℕ → S) → ℝ≥0∞} (hg : Measurable g)
    {B : ℝ≥0∞} (hg_le : ∀ y ∈ C, ∫⁻ w, g w ∂markovChainLaw (Measure.dirac y) κ ≤ B) :
    ∫⁻ ω in A, (ENNReal.ofReal r) ^ (nthReturn C k ω).untopD 0 *
        g (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) ω)
      ∂markovChainLaw (Measure.dirac x) κ ≤
      B * ∫⁻ ω in A, (ENNReal.ofReal r) ^ (nthReturn C k ω).untopD 0
        ∂markovChainLaw (Measure.dirac x) κ := by
  set P := markovChainLaw (Measure.dirac x) κ
  set τ := nthReturn C k
  have hτ := isStoppingTime_nthReturn hC k
  let Am : ℕ → Set (ℕ → S) := fun m ↦ A ∩ {ω | τ ω = WithTop.some m}
  have hAm_stop (m : ℕ) : MeasurableSet[hτ.measurableSpace] (Am m) :=
    hA.inter (measurableSet_stopping_eq hτ m)
  have hAm_meas (m : ℕ) : MeasurableSet (Am m) := hτ.measurableSpace_le _ (hAm_stop m)
  have hAm_union : (⋃ m : ℕ, Am m) = A := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Am]
    refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hω ↦ ?_⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hA_fin hω)
    exact ⟨m, hω, hm.symm⟩
  have hAm_disj : Pairwise (Function.onFun Disjoint Am) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω ⟨_, hi⟩ ⟨_, hj⟩ ↦ hij (WithTop.coe_inj.mp (hi.symm.trans hj))
  have hθ : Measurable (stoppedValue (fun n ↦ (shift S)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hY : Measurable (stoppedValue (fun n w ↦ w n) τ) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hpiece (m : ℕ) :
      ∫⁻ ω in Am m, (ENNReal.ofReal r) ^ (τ ω).untopD 0 *
          g (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ∂P ≤
        B * ∫⁻ ω in Am m, (ENNReal.ofReal r) ^ (τ ω).untopD 0 ∂P := by
    have huntop : ∀ ω ∈ Am m, (τ ω).untopD 0 = m := fun ω ⟨_, hm⟩ ↦ by rw [hm]; rfl
    have hAm_inter : Am m ∩ {ω | τ ω ≠ ⊤} = Am m := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Am]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h.2]; exact WithTop.coe_ne_top⟩⟩
    have hlhs_eq :
        ∫⁻ ω in Am m, (ENNReal.ofReal r) ^ (τ ω).untopD 0 *
            g (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ∂P =
          (ENNReal.ofReal r) ^ m *
            ∫⁻ ω in Am m, g (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ∂P := by
      rw [setLIntegral_congr_fun (hAm_meas m) fun ω hω ↦ by rw [huntop ω hω]]
      exact lintegral_const_mul _ (hg.comp hθ)
    have hrhs_eq :
        ∫⁻ ω in Am m, (ENNReal.ofReal r) ^ (τ ω).untopD 0 ∂P =
          (ENNReal.ofReal r) ^ m * P (Am m) := by
      rw [setLIntegral_congr_fun (hAm_meas m) fun ω hω ↦ by rw [huntop ω hω],
        setLIntegral_const]
    have hsm :
        ∫⁻ ω in Am m, g (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ∂P =
          ∫⁻ ω in Am m,
            (∫⁻ w, g w ∂markovChainLaw (Measure.dirac (stoppedValue (fun n w ↦ w n) τ ω)) κ)
            ∂P := by
      rw [← hAm_inter, ← MeasureTheory.lintegral_map hg hθ,
        Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate
          (Measure.dirac x) κ hτ (hAm_stop m),
        hAm_inter, Measure.markovChainLaw_eq_comp,
        Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hg.aemeasurable,
        MeasureTheory.lintegral_map (Measurable.lintegral_kernel hg) hY]
      refine setLIntegral_congr_fun (hAm_meas m) fun ω _ ↦ ?_
      rw [Kernel.markovChainKernel_apply]
    have hsm_le :
        ∫⁻ ω in Am m, g (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ∂P ≤ B * P (Am m) := by
      rw [hsm]
      calc ∫⁻ ω in Am m,
            (∫⁻ w, g w ∂markovChainLaw (Measure.dirac (stoppedValue (fun n w ↦ w n) τ ω)) κ) ∂P
          ≤ ∫⁻ _ in Am m, B ∂P := by
            refine setLIntegral_mono_ae aemeasurable_const ?_
            filter_upwards [hY_C] with ω hω hAm_mem
            exact hg_le _ (hω hAm_mem.1)
        _ = B * P (Am m) := setLIntegral_const (Am m) B
    rw [hlhs_eq, hrhs_eq]
    calc (ENNReal.ofReal r) ^ m *
          ∫⁻ ω in Am m, g (stoppedValue (fun n ↦ (shift S)^[n]) τ ω) ∂P
        ≤ (ENNReal.ofReal r) ^ m * (B * P (Am m)) := mul_le_mul_right hsm_le _
      _ = B * ((ENNReal.ofReal r) ^ m * P (Am m)) := by ac_rfl
  rw [← hAm_union, lintegral_iUnion hAm_meas hAm_disj, lintegral_iUnion hAm_meas hAm_disj,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum hpiece

omit [MeasurableSpace S] in
/-- Excursion decomposition of the `r₂`-weighted return sum up to `firstReturnTime B` into
cycles between consecutive returns `nthReturn C k`. -/
theorem weightedSumUpTo_firstReturnTime_le_tsum_nthReturn
    {V : S → ℝ} (C B : Set S) {r₂ : ℝ} (hr₂0 : 0 ≤ r₂) {ω : ℕ → S}
    (hfin : ∀ k : ℕ, nthReturn C k ω ≠ ⊤) :
    weightedSumUpTo V r₂ (firstReturnTime B ω) ω ≤
      ∑' k : ℕ, {w : ℕ → S | nthReturn C k w < firstReturnTime B w}.indicator
        (fun w ↦ (ENNReal.ofReal r₂) ^ (nthReturn C k w).untopD 0 *
          weightedSumUpTo V r₂ (firstReturnTime C (stoppedValue (fun n ↦ (shift S)^[n])
            (nthReturn C k) w))
            (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) w)) ω := by
  set τ_B := firstReturnTime B ω
  let Ak : ℕ → Set (ℕ → S) := fun k ↦ {w : ℕ → S | nthReturn C k w < firstReturnTime B w}
  let Δ : ℕ → (ℕ → S) → ℝ≥0∞ := fun k w ↦
    (ENNReal.ofReal r₂) ^ (nthReturn C k w).untopD 0 *
      weightedSumUpTo V r₂ (firstReturnTime C (stoppedValue (fun n ↦ (shift S)^[n])
        (nthReturn C k) w))
        (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) w)
  have hprefix : ∀ N : ℕ,
      weightedSumUpTo V r₂ (min τ_B (nthReturn C N ω)) ω ≤
        ∑ k ∈ Finset.range N, (Ak k).indicator (Δ k) ω := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hN : nthReturn C N ω < τ_B
      · have hminN : min τ_B (nthReturn C N ω) = nthReturn C N ω := min_eq_right hN.le
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hfin N)
        have hu : (nthReturn C N ω).untopD 0 = m := by rw [← hm]; rfl
        have huA : (nthReturn C N ω).untopA = m := by rw [← hm]; rfl
        have hsucc_eq : nthReturn C (N + 1) ω =
            (m : WithTop ℕ) + firstReturnTime C ((shift S)^[m] ω) := by
          rw [nthReturn_succ, ← hm, WithTop.recTopCoe_coe]
        have hmemN : ω ∈ Ak N := hN
        have hm_eq : (m : WithTop ℕ) = min τ_B (nthReturn C N ω) := by
          rw [hminN, ← hm, Nat.cast_withTop]
        have hΔ_eq : (Ak N).indicator (Δ N) ω =
            (ENNReal.ofReal r₂) ^ m *
              weightedSumUpTo V r₂ (firstReturnTime C ((shift S)^[m] ω)) ((shift S)^[m] ω) := by
          rw [Set.indicator_of_mem hmemN]
          dsimp only [Δ, stoppedValue]
          rw [hu, huA]
        calc weightedSumUpTo V r₂ (min τ_B (nthReturn C (N + 1) ω)) ω
            ≤ weightedSumUpTo V r₂ (nthReturn C (N + 1) ω) ω :=
              weightedSumUpTo_mono V r₂ (min_le_right _ _) ω
          _ = weightedSumUpTo V r₂ (m : WithTop ℕ) ω +
                (ENNReal.ofReal r₂) ^ m *
                  weightedSumUpTo V r₂ (firstReturnTime C ((shift S)^[m] ω)) ((shift S)^[m] ω) := by
              rw [hsucc_eq, weightedSumUpTo_add_coe hr₂0 m]
          _ = weightedSumUpTo V r₂ (min τ_B (nthReturn C N ω)) ω + (Ak N).indicator (Δ N) ω := by
              rw [hm_eq, hΔ_eq]
          _ ≤ (∑ k ∈ Finset.range N, (Ak k).indicator (Δ k) ω) + (Ak N).indicator (Δ N) ω :=
              add_le_add ih le_rfl
      · have hleN : τ_B ≤ nthReturn C N ω := le_of_not_gt hN
        have hleN1 : τ_B ≤ nthReturn C (N + 1) ω :=
          hleN.trans (nthReturn_monotone C ω (Nat.le_succ N))
        rw [min_eq_left hleN1]
        rw [min_eq_left hleN] at ih
        rw [Set.indicator_of_notMem hN, add_zero]
        exact ih
  rw [weightedSumUpTo_def]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hterm_le :
      (∑ k ∈ Finset.range N,
          if (k : WithTop ℕ) < τ_B then ENNReal.ofReal (V (ω k) * r₂ ^ k) else 0) ≤
        weightedSumUpTo V r₂ (min τ_B (nthReturn C N ω)) ω := by
    rw [weightedSumUpTo_def]
    calc (∑ k ∈ Finset.range N,
            if (k : WithTop ℕ) < τ_B then ENNReal.ofReal (V (ω k) * r₂ ^ k) else 0)
        ≤ ∑ k ∈ Finset.range N,
            if (k : WithTop ℕ) < min τ_B (nthReturn C N ω) then
              ENNReal.ofReal (V (ω k) * r₂ ^ k) else 0 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : (k : WithTop ℕ) < nthReturn C N ω := by
            have hk_lt : (k : WithTop ℕ) < (N : WithTop ℕ) := by
              rw [Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_lt_coe]
              exact Finset.mem_range.mp hk
            exact lt_of_lt_of_le hk_lt (natCast_le_nthReturn C N ω)
          by_cases hkb : (k : WithTop ℕ) < τ_B
          · have hmin : (k : WithTop ℕ) < min τ_B (nthReturn C N ω) := lt_min hkb hkN
            simp [hkb, hmin]
          · simp [hkb]
      _ ≤ ∑' k : ℕ,
            if (k : WithTop ℕ) < min τ_B (nthReturn C N ω) then
              ENNReal.ofReal (V (ω k) * r₂ ^ k) else 0 :=
          sum_le_tsum (Finset.range N)
  exact hterm_le.trans ((hprefix N).trans (sum_le_tsum (Finset.range N)))

end MainCorProofs

end

end Papers.arxiv_2303_04239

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

public import Papers.arxiv_2305_02048.Examples
public import Papers.arxiv_2305_02048.GaussianExample
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 5 Derivative Identities, Non-Vacuity Witnesses, and Errata Counterexamples

This module completes the formalization of `arXiv:2305.02048` by proving:

* The remaining derivative formulas in Section 5 (`Eq. (43)` for the Clifford uniform law and
  `Eq. (57)–(58)` for the Clifford exponential law).
* Joint non-vacuity witnesses (`joint_nonvacuity_gaussian_witness`) showing that all standing
  hypotheses of the main theorems hold simultaneously on genuine non-degenerate Clifford algebras
  (such as `Cℓ_{0,1}` and `Cℓ_{0,2}`) and smooth positive Clifford PDFs.
* Compiling counterexamples on genuine Clifford algebra carriers for every mathematically false
  or under-hypothesized compiled equation in `arXiv:2305.02048v1` (documented in
  `Papers/arxiv-2305.02048/README.md`, `## Formalization Notes`):
  1. `erratum_eq12_polar_form_requires_unit_modulus`: Section 3, `Eq. (12)` (`μ² = -1` without
     unit modulus `|μ| = 1` / `\widetilde{μ} = -μ`).
  2. `erratum_eq13_eq14_sesquilinear_ne_normSq`: Section 2, `Eq. (13)–(14)`.
  3. `erratum_eq18_plancherel_factor`: Section 3, `Eq. (18)` (`2π` vs `√(2π)` factor).
  4. `erratum_eq18_plancherel_requires_principalReverse`: Section 3, `Eq. (18)` (failure without
     `\widetilde{μ} = -μ`).
  5. `erratum_eq30_inversion_factor`: Section 4, `Eq. (30)`.
  6. `erratum_eq41_noncommutative_variance`: Section 4, `Eq. (41)` (second equality).
  7. `erratum_eq41_1_fisher_second_moment`: Section 4, Theorem 4.7, `Eq. (41.1)`.
  8. `erratum_eq51_gaussian_second_deriv`: Section 5, Example ii, `Eq. (51)`.
  9. `erratum_eq61_exponential_variance`: Section 5, Example iii, `Eq. (61)`.
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

/-! ### Private Helpers -/

private noncomputable def cliffCoordCLMC {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private theorem cliffCoordCLMC_apply {p q : ℕ} (s : Finset (Fin (p + q)))
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoordCLMC s x = cliffCoord p q x s := rfl

private theorem integrable_finset_sumC {ι M : Type*} [NormedAddCommGroup M]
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

private theorem cliffCoord_blade_sumC {p q : ℕ} (c : Finset (Fin (p + q)) → ℝ)
    (s : Finset (Fin (p + q))) :
    cliffCoord p q (∑ u : Finset (Fin (p + q)), c u • blade p q u) s = c s := by
  rw [← cliffCoordCLMC_apply s, map_sum]
  have hsingle : ∀ u : Finset (Fin (p + q)),
      (cliffCoordCLMC (p := p) (q := q) s) (c u • blade p q u) = if u = s then c u else 0 := by
    intro u
    rw [cliffCoordCLMC_apply, cliffCoord_smul, cliffCoord_blade]
    split_ifs <;> ring
  simp [hsingle]

private theorem blade_pair_of_lt {p q : ℕ} {a b : Fin (p + q)} (hab : a < b) :
    blade p q ({a, b} : Finset (Fin (p + q))) = eGen p q a * eGen p q b := by
  rw [blade_eq_prod_map_sort]
  have hnotmem : a ∉ ({b} : Finset (Fin (p + q))) := by
    simp [ne_of_lt hab]
  have hle : ∀ c ∈ ({b} : Finset (Fin (p + q))), a ≤ c := by
    intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    exact le_of_lt hab
  have hsort : (insert a ({b} : Finset (Fin (p + q)))).sort (· ≤ ·) = [a, b] := by
    rw [Finset.sort_insert (· ≤ ·) hle hnotmem, Finset.sort_singleton]
  change (((insert a ({b} : Finset (Fin (p + q)))).sort (· ≤ ·)).map (eGen p q)).prod =
    eGen p q a * eGen p q b
  rw [hsort]
  simp

private theorem continuous_finset_sumC {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (g : ι → ℝ → M) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_pos_of_continuous_nonneg_ne_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_int : MeasureTheory.Integrable g) {x₀ : ℝ} (hx₀ : g x₀ ≠ 0) :
    0 < ∫ x : ℝ, g x := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hg_int]
  exact hg_cont.isOpen_support.measure_pos MeasureTheory.volume ⟨x₀, hx₀⟩

/-! ### Remaining Section 5 Derivative Identities (`Eq. (43)`, `Eq. (57)–(58)`) -/

/-- First derivative at `0` of the Clifford uniform characteristic function (Example i, Eq. (43)):
`φ_X'(0) = (∑ Σ, e_Σ (β_Σ² - α_Σ²) / 2) μ`. -/
theorem deriv_cliffCharFun_cliffUniformDensity_zero {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) :
    deriv (cliffCharFun μ (cliffUniformDensity p q α β)) 0 =
      (∑ s : Finset (Fin (p + q)), ((β s ^ 2 - α s ^ 2) / 2) • blade p q s) * μ := by
  have hmom : ∀ k ≤ 1, MeasureTheory.Integrable
      (fun x : ℝ ↦ (x ^ k) • cliffUniformDensity p q α β x) :=
    fun k _ ↦ integrable_pow_smul_cliffUniformDensity p q α β k
  have h1 := iteratedDeriv_cliffCharFun hμ hmom (l := 1) 0
  rw [iteratedDeriv_one, pow_one] at h1
  simp only [mul_zero, cexpMu_zero, mul_one] at h1
  change deriv (cliffCharFun μ (cliffUniformDensity p q α β)) 0 =
    cliffMoment p q (cliffUniformDensity p q α β) 1 * μ at h1
  rw [h1, cliffMoment_one_cliffUniformDensity p q hab]

/-- Second derivative at `0` of the Clifford uniform characteristic function (Example i, Eq. (43)):
`φ_X''(0) = ∑ Σ, e_Σ (α_Σ³ - β_Σ³) / 3`. -/
theorem iteratedDeriv_two_cliffCharFun_cliffUniformDensity_zero {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) :
    iteratedDeriv 2 (cliffCharFun μ (cliffUniformDensity p q α β)) 0 =
      ∑ s : Finset (Fin (p + q)), ((α s ^ 3 - β s ^ 3) / 3) • blade p q s := by
  have hmom : ∀ k ≤ 2, MeasureTheory.Integrable
      (fun x : ℝ ↦ (x ^ k) • cliffUniformDensity p q α β x) :=
    fun k _ ↦ integrable_pow_smul_cliffUniformDensity p q α β k
  have h2 := iteratedDeriv_cliffCharFun hμ hmom (l := 2) 0
  simp only [mul_zero, cexpMu_zero, mul_one] at h2
  change iteratedDeriv 2 (cliffCharFun μ (cliffUniformDensity p q α β)) 0 =
    cliffMoment p q (cliffUniformDensity p q α β) 2 * μ ^ 2 at h2
  rw [h2, sq, hμ, cliffMoment_two_cliffUniformDensity p q hab, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_mul_assoc, mul_neg, mul_one, smul_neg, ← neg_smul]
  congr 1
  ring

/-- The complex-subplane factor `λ / (λ - μ t)` of the exponential characteristic function
(Example iii, Eq. (56)). -/
@[expose] noncomputable def expCharFactor {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (lam t : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  complexLiftMu μ ((lam : ℂ) / ((lam : ℂ) - (t : ℂ) * Complex.I))

private noncomputable def complexLiftMuCLME {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ℂ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (complexLiftMu μ).toContinuousLinearMap

private theorem hasDerivAt_expCharFactor_complex {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (lam : ℂ) / ((lam : ℂ) - (u : ℂ) * Complex.I))
      ((lam : ℂ) * Complex.I / ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 2) t := by
  have hdenom : (lam : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hd : HasDerivAt (fun u : ℝ ↦ (lam : ℂ) - (u : ℂ) * Complex.I) (-Complex.I) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert ((h1.mul_const Complex.I).const_sub (lam : ℂ)) using 1
    ring
  convert (hd.fun_inv hdenom).const_mul (lam : ℂ) using 1
  · ext u
    ring
  · field_simp [hdenom]

/-- First derivative of the exponential characteristic-function factor (Example iii, Eq. (57)):
`d/dt (λ / (λ - μ t)) = λ μ / (λ - μ t)²`. -/
theorem deriv_expCharFactor {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    deriv (expCharFactor μ lam) t =
      complexLiftMu μ ((lam : ℂ) * Complex.I / ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 2) := by
  have h1 := (complexLiftMuCLME μ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_expCharFactor_complex hlam t)
  exact h1.deriv

/-- Second derivative of the exponential characteristic-function factor (Example iii, Eq. (58)):
`d²/dt² (λ / (λ - μ t)) = (2 μ λ t - 2 λ²) / (λ - μ t)⁴ = -2 λ / (λ - μ t)³`. -/
theorem iteratedDeriv_two_expCharFactor {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    iteratedDeriv 2 (expCharFactor μ lam) t =
      complexLiftMu μ
        ((2 * Complex.I * (lam : ℂ) * (t : ℂ) - 2 * (lam : ℂ) ^ 2) /
          ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 4) := by
  have hfun : deriv (expCharFactor μ lam) =
      fun u : ℝ ↦ complexLiftMu μ
        ((lam : ℂ) * Complex.I / ((lam : ℂ) - (u : ℂ) * Complex.I) ^ 2) := by
    ext u
    exact deriv_expCharFactor μ hlam u
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have hdenom : (lam : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hd : HasDerivAt (fun u : ℝ ↦ ((lam : ℂ) - (u : ℂ) * Complex.I) ^ 2)
      (2 * ((lam : ℂ) - (t : ℂ) * Complex.I) * (-Complex.I)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hbase : HasDerivAt (fun u : ℝ ↦ (lam : ℂ) - (u : ℂ) * Complex.I) (-Complex.I) t := by
      convert ((h1.mul_const Complex.I).const_sub (lam : ℂ)) using 1
      ring
    convert hbase.pow 2 using 1
    ring
  have hq : HasDerivAt (fun u : ℝ ↦ (lam : ℂ) * Complex.I / ((lam : ℂ) - (u : ℂ) * Complex.I) ^ 2)
      ((2 * Complex.I * (lam : ℂ) * (t : ℂ) - 2 * (lam : ℂ) ^ 2) /
        ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 4) t := by
    have hsq_ne : ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 2 ≠ 0 := pow_ne_zero 2 hdenom
    convert (hd.fun_inv hsq_ne).const_mul ((lam : ℂ) * Complex.I) using 1
    · ext u
      ring
    · have h4 : (((lam : ℂ) - (t : ℂ) * Complex.I) ^ 2) ^ 2 =
          ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 4 := by ring
      symm
      calc
        (lam : ℂ) * Complex.I *
            (-(2 * ((lam : ℂ) - (t : ℂ) * Complex.I) * -Complex.I) /
              (((lam : ℂ) - (t : ℂ) * Complex.I) ^ 2) ^ 2)
          = (2 * (lam : ℂ) * (Complex.I ^ 2) * ((lam : ℂ) - (t : ℂ) * Complex.I)) /
              ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 4 := by rw [h4]; ring
        _ = (2 * Complex.I * (lam : ℂ) * (t : ℂ) - 2 * (lam : ℂ) ^ 2) /
              ((lam : ℂ) - (t : ℂ) * Complex.I) ^ 4 := by
            rw [Complex.I_sq]; ring
  exact ((complexLiftMuCLME μ).hasFDerivAt.comp_hasDerivAt t hq).deriv

/-! ### Joint Non-Vacuity Witness on `Cℓ_{0,1}` -/

/-- Joint non-vacuity witness: in `Cℓ_{0,1}` with `μ = e_1` and the standard Clifford Gaussian
density `f = cliffGaussianDensity 0 1 (fun _ ↦ 1)`, all standing hypotheses of the main theorems
hold simultaneously and `f 0 ≠ 0`. -/
theorem joint_nonvacuity_gaussian_witness :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
      cliffGaussianDensity 0 1 (fun _ ↦ 1)
    μ * μ = -1 ∧
    principalReverse 0 1 μ = -μ ∧
    IsCliffordPDF 0 1 f ∧
    MeasureTheory.Integrable f ∧
    MeasureTheory.Integrable (cft1D μ f) ∧
    (∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x)) ∧
    f 0 ≠ 0 := by
  dsimp only
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
    cliffGaussianDensity 0 1 (fun _ ↦ 1)
  have hμ : μ * μ = -1 := by
    dsimp only [μ]
    rw [blade_singleton, eGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide)]
    norm_num
  have hrev : principalReverse 0 1 μ = -μ :=
    principalReverse_blade_eq_neg_of_sq_eq_neg_one hμ
  have hlam : ∀ _ : Finset (Fin (0 + 1)), (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hpdf : IsCliffordPDF 0 1 f := isCliffordPDF_cliffGaussianDensity 0 1 hlam
  have hint_f : MeasureTheory.Integrable f := hpdf.integrable
  have hcf_eq : cft1D μ f =
      fun t : ℝ ↦ ∑ s : Finset (Fin (0 + 1)), Real.exp (-t ^ 2 / (4 * 1)) • blade 0 1 s := by
    ext t
    exact cliffCharFun_cliffGaussianDensity μ hlam t
  have hint_cf : MeasureTheory.Integrable (cft1D μ f) := by
    rw [hcf_eq]
    refine integrable_finset_sumC Finset.univ _ fun s _ ↦ ?_
    have h0 := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (-1 : ℝ) < 0 by norm_num)
    have h1 : MeasureTheory.Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (4 * 1))) := by
      refine h0.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [Real.rpow_zero, one_mul]
      congr 1
      ring
    exact h1.smul_const (blade 0 1 s)
  have hf0 : f 0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun x ↦ cliffCoord 0 1 x ∅) h0
    simp only [f, cliffCoord_cliffGaussianDensity, zero_pow two_ne_zero, mul_zero,
      Real.exp_zero, mul_one, one_div] at hc
    rw [cliffCoord_zero] at hc
    exact Real.sqrt_ne_zero'.mpr (inv_pos.mpr Real.pi_pos) hc
  exact ⟨hμ, hrev, hpdf, hint_f, hint_cf,
    fun k ↦ integrable_pow_smul_cliffGaussianDensity 0 1 hlam k, hf0⟩

/-! ### Compiling Counterexamples for Source Discrepancies (`arXiv:2305.02048v1`) -/

private theorem cl20_nonunit_mu_props :
    let μ₀ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      blade 2 0 ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2))
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      Real.sqrt 2 • μ₀ + eGen 2 0 (0 : Fin 2)
    μ₀ * μ₀ = -1 ∧ μ * μ = -1 ∧ cliffModulus 2 0 μ = Real.sqrt 3 := by
  dsimp only
  set s0 : Finset (Fin 2) := {(0 : Fin 2)}
  set s01 : Finset (Fin 2) := {(0 : Fin 2), (1 : Fin 2)}
  set e0 : CliffordAlgebra (TauCeti.realCliffordForm 2 0) := eGen 2 0 (0 : Fin 2)
  set e1 : CliffordAlgebra (TauCeti.realCliffordForm 2 0) := eGen 2 0 (1 : Fin 2)
  set μ₀ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) := blade 2 0 s01
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) := Real.sqrt 2 • μ₀ + e0
  have hμ₀_eq : μ₀ = e0 * e1 := blade_pair_of_lt (show (0 : Fin 2) < (1 : Fin 2) by decide)
  have he0_sq : e0 * e0 = 1 := by
    dsimp only [e0]
    rw [eGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have he1_sq : e1 * e1 = 1 := by
    dsimp only [e1]
    rw [eGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have hswap : e1 * e0 = -(e0 * e1) := by
    dsimp only [e0, e1]
    rw [@eGen_mul_eGen_of_ne 2 0 (0 : Fin 2) (1 : Fin 2) (by decide), neg_neg]
  have hμ₀_sq : μ₀ * μ₀ = -1 := by
    rw [hμ₀_eq]
    calc
      (e0 * e1) * (e0 * e1) = e0 * (e1 * e0) * e1 := by simp only [mul_assoc]
      _ = e0 * (-(e0 * e1)) * e1 := by rw [hswap]
      _ = -((e0 * e0) * (e1 * e1)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [he0_sq, he1_sq, mul_one]
  have hμ₀_e0 : μ₀ * e0 = -e1 := by
    rw [hμ₀_eq, mul_assoc, hswap, mul_neg, ← mul_assoc, he0_sq, one_mul]
  have he0_μ₀ : e0 * μ₀ = e1 := by rw [hμ₀_eq, ← mul_assoc, he0_sq, one_mul]
  have hμ_sq : μ * μ = -1 := by
    calc
      (Real.sqrt 2 • μ₀ + e0) * (Real.sqrt 2 • μ₀ + e0)
        = (Real.sqrt 2 * Real.sqrt 2) • (μ₀ * μ₀) +
            Real.sqrt 2 • (μ₀ * e0 + e0 * μ₀) + e0 * e0 := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
            abel
      _ = (2 : ℝ) • (-1 : CliffordAlgebra (TauCeti.realCliffordForm 2 0)) +
            Real.sqrt 2 • (-e1 + e1) + 1 := by
            rw [Real.mul_self_sqrt (by norm_num), hμ₀_sq, hμ₀_e0, he0_μ₀, he0_sq]
      _ = -1 := by
            simp only [neg_add_cancel, smul_zero, add_zero, smul_neg]
            module
  have he0_blade : e0 = blade 2 0 s0 := (blade_singleton 2 0 (0 : Fin 2)).symm
  have hne : s01 ≠ s0 := by decide
  have hinner : cliffInner 2 0 μ μ = 3 := by
    rw [show μ = Real.sqrt 2 • blade 2 0 s01 + blade 2 0 s0 from by rw [← he0_blade],
      cliffInner_add_left, cliffInner_add_right, cliffInner_add_right,
      cliffInner_smul_left, cliffInner_smul_right, cliffInner_smul_left, cliffInner_smul_right]
    simp only [cliffInner_blade_blade, hne, hne.symm, ↓reduceIte]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hμ₀_sq, hμ_sq, by rw [cliffModulus_def, hinner]⟩

/-- Counterexample 1 (Section 2, `Eq. (13)–(14)`): in `Cℓ_{2,0}`, for `f(x) = 𝟙_{[0,1]}(x) e_1 e_2`,
`(f, f)_{L²} = ∫ f(x) \overline{f(x)} dx = -1`, whereas `‖f‖_{L²}² = ∫ |f(x)|² dx = 1`. -/
theorem erratum_eq13_eq14_sesquilinear_ne_normSq :
    let b : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      blade 2 0 ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2))
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      fun x ↦ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ b) x
    MeasureTheory.Integrable (fun x : ℝ ↦ cliffModulus 2 0 (f x) ^ 2) ∧
    cliffL2Sesquilinear 2 0 f f = -1 ∧
    cliffL2NormSq 2 0 f = 1 ∧
    cliffL2Sesquilinear 2 0 f f ≠
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 2 0)) (cliffL2NormSq 2 0 f) := by
  dsimp only
  set s : Finset (Fin 2) := {(0 : Fin 2), (1 : Fin 2)}
  set b : CliffordAlgebra (TauCeti.realCliffordForm 2 0) := blade 2 0 s
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
    fun x ↦ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ b) x
  have hb_sq : b * b = -1 := cl20_nonunit_mu_props.1
  have hflip : negSignFlip 2 0 b = b := by
    simp only [b, s, negSignFlip_blade]
    have hprod : ∏ i ∈ ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)),
        TauCeti.realCliffordWeight 2 0 i = 1 := by
      rw [Finset.prod_pair (by decide),
        TauCeti.realCliffordWeight_of_lt (by decide),
        TauCeti.realCliffordWeight_of_lt (by decide), mul_one]
    rw [hprod, one_smul]
  have hsesq : cliffL2Sesquilinear 2 0 f f = -1 := by
    rw [cliffL2Sesquilinear_def]
    have hpt : (fun x : ℝ ↦ f x * negSignFlip 2 0 (f x)) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (-1 : CliffordAlgebra _)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [f, hx, hflip, hb_sq]
      · simp [f, hx]
    rw [hpt, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
  have hb_mod : cliffModulus 2 0 b = 1 := by
    simp [b, cliffModulus_blade]
  have hmod_pt : (fun x : ℝ ↦ cliffModulus 2 0 (f x) ^ 2) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [f, hx, hb_mod]
    · simp [f, hx]
  have hint_sq : MeasureTheory.Integrable (fun x : ℝ ↦ cliffModulus 2 0 (f x) ^ 2) := by
    rw [hmod_pt]
    exact continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hnorm : cliffL2NormSq 2 0 f = 1 := by
    rw [cliffL2NormSq_def, hmod_pt, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
  refine ⟨hint_sq, hsesq, hnorm, ?_⟩
  rw [hsesq, hnorm, map_one]
  intro h_eq
  have hc := congrArg (CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 0)) h_eq
  rw [map_neg, CliffordAlgebra.scalarTrace_one] at hc
  linarith

/-- Counterexample 2 (Section 3, `Eq. (18)`): in `Cℓ_{0,1}` with `μ = e_1` and the standard
Gaussian density `f`, `‖ℱ^μ(f)‖₂ = √(2π) ‖f‖₂ ≠ 2π ‖f‖₂`. -/
theorem erratum_eq18_plancherel_factor :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
      cliffGaussianDensity 0 1 (fun _ ↦ 1)
    μ * μ = -1 ∧
    principalReverse 0 1 μ = -μ ∧
    MeasureTheory.Integrable f ∧
    (∀ s : Finset (Fin (0 + 1)), MeasureTheory.MemLp (fun x ↦ cliffCoord 0 1 (f x) s) 2) ∧
    cliffL2Norm 0 1 (cft1D μ f) = Real.sqrt (2 * Real.pi) * cliffL2Norm 0 1 f ∧
    2 * Real.pi * cliffL2Norm 0 1 f ≠ cliffL2Norm 0 1 (cft1D μ f) := by
  dsimp only
  obtain ⟨hμ, hrev, _, hint_f, _, _, hf0⟩ := joint_nonvacuity_gaussian_witness
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
    cliffGaussianDensity 0 1 (fun _ ↦ 1)
  have hmem : ∀ s : Finset (Fin (0 + 1)),
      MeasureTheory.MemLp (fun x : ℝ ↦ cliffCoord 0 1 (f x) s) 2 := by
    intro s
    have hcont : Continuous (fun x : ℝ ↦ cliffCoord 0 1 (f x) s) := by
      simp only [f, cliffCoord_cliffGaussianDensity]
      fun_prop
    rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have h0 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 2 by norm_num)
      (show (-1 : ℝ) < 0 by norm_num)).const_mul (Real.sqrt (1 / Real.pi) ^ 2)
    refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [f, cliffCoord_cliffGaussianDensity, Real.rpow_zero, one_mul]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hpl := (cft1D_plancherel hμ hrev hint_f hmem).symm
  have hnorm_pos : 0 < cliffL2Norm 0 1 f := by
    rw [cliffL2Norm_def, Real.sqrt_pos, cliffL2NormSq_def]
    have hc : Continuous (fun y : ℝ ↦ ∑ s : Finset (Fin (0 + 1)), cliffCoord 0 1 (f y) s ^ 2) := by
      simp only [f, cliffCoord_cliffGaussianDensity]
      fun_prop
    have heq : (fun y : ℝ ↦ cliffModulus 0 1 (f y) ^ 2) =
        fun y : ℝ ↦ ∑ s : Finset (Fin (0 + 1)), cliffCoord 0 1 (f y) s ^ 2 := by
      ext y
      exact cliffModulus_sq 0 1 (f y)
    have hint_sq : MeasureTheory.Integrable (fun x : ℝ ↦ cliffModulus 0 1 (f x) ^ 2) := by
      rw [heq]
      refine integrable_finset_sumC Finset.univ _ fun s _ ↦ ?_
      simpa [sq] using (hmem s).integrable_sq
    have h0_ne : cliffModulus 0 1 (f 0) ^ 2 ≠ 0 := by
      rw [ne_eq, sq_eq_zero_iff, cliffModulus_eq_zero_iff]
      exact hf0
    exact integral_pos_of_continuous_nonneg_ne_zero (heq ▸ hc) (fun _ ↦ sq_nonneg _) hint_sq h0_ne
  refine ⟨hμ, hrev, hint_f, hmem, hpl, ?_⟩
  rw [hpl]
  intro heq
  have hfac : 2 * Real.pi = Real.sqrt (2 * Real.pi) := mul_right_cancel₀ (ne_of_gt hnorm_pos) heq
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt (by positivity [Real.pi_pos])
  have hnonneg : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  nlinarith [Real.two_le_pi]

/-- Counterexample 3 (Section 4, `Eq. (30)`): in `Cℓ_{0,1}` with `μ = e_1` and the standard
Gaussian density `f`, `ℱ^{-μ}(φ_X)(0) = 2π f(0) ≠ f(0)`. -/
theorem erratum_eq30_inversion_factor :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
      cliffGaussianDensity 0 1 (fun _ ↦ 1)
    μ * μ = -1 ∧
    IsCliffordPDF 0 1 f ∧
    MeasureTheory.Integrable (cliffCharFun μ f) ∧
    Continuous f ∧
    cft1D (-μ) (cliffCharFun μ f) 0 = (2 * Real.pi) • f 0 ∧
    cft1D (-μ) (cliffCharFun μ f) 0 ≠ f 0 := by
  dsimp only
  obtain ⟨hμ, _, hpdf, _, hint_cf, _, hf0⟩ := joint_nonvacuity_gaussian_witness
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
    cliffGaussianDensity 0 1 (fun _ ↦ 1)
  have hcont : Continuous f := by
    have heq : f = fun x : ℝ ↦ ∑ s : Finset (Fin (0 + 1)),
        (Real.sqrt (1 / Real.pi) * Real.exp (-(1 : ℝ) * x ^ 2)) • blade 0 1 s := rfl
    rw [heq]
    refine continuous_finset_sumC Finset.univ _ fun s _ ↦ ?_
    have hc : Continuous (fun x : ℝ ↦ Real.sqrt (1 / Real.pi) * Real.exp (-(1 : ℝ) * x ^ 2)) := by
      fun_prop
    exact hc.smul continuous_const
  have hinv := cliffCharFun_inversion hμ hpdf.integrable hint_cf (x := (0 : ℝ)) hcont.continuousAt
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hscaled : cft1D (-μ) (cliffCharFun μ f) 0 = (2 * Real.pi) • f 0 := by
    have hsm := congrArg (fun z ↦ (2 * Real.pi) • z) hinv
    rw [smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul] at hsm
    exact hsm
  refine ⟨hμ, hpdf, hint_cf, hcont, hscaled, ?_⟩
  rw [hscaled]
  intro heq
  have hsub : (2 * Real.pi - 1) • f 0 = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  have hfac_ne : (2 * Real.pi - 1 : ℝ) ≠ 0 := by linarith [Real.two_le_pi]
  exact hf0 ((smul_eq_zero.mp hsub).resolve_left hfac_ne)

/-- Counterexample 4 (Section 4, `Eq. (41)` second equality): in `Cℓ_{0,2}` with `μ = e_2` and
the non-scalar uniform law `α({0}) = 1, β({0}) = 2`, `α(Σ) = 0, β(Σ) = 1` (`Σ ≠ {0}`), `m_1` does
not commute with `μ` and `[φ_X'(0)]² - φ_X''(0) ≠ σ²`. -/
theorem erratum_eq41_noncommutative_variance :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 0 2) :=
      blade 0 2 ({(1 : Fin 2)} : Finset (Fin 2))
    let α : Finset (Fin 2) → ℝ := fun s ↦ if s = {(0 : Fin 2)} then 1 else 0
    let β : Finset (Fin 2) → ℝ := fun s ↦ if s = {(0 : Fin 2)} then 2 else 1
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 2) := cliffUniformDensity 0 2 α β
    μ * μ = -1 ∧
    principalReverse 0 2 μ = -μ ∧
    IsCliffordPDF 0 2 f ∧
    (∀ k ≤ 2, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x)) ∧
    (deriv (cliffCharFun μ f) 0) ^ 2 - iteratedDeriv 2 (cliffCharFun μ f) 0 ≠
      cliffVariance 0 2 f := by
  dsimp only
  set s0 : Finset (Fin 2) := {(0 : Fin 2)}
  set s1 : Finset (Fin 2) := {(1 : Fin 2)}
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 0 2) := blade 0 2 s1
  let α : Finset (Fin 2) → ℝ := fun s ↦ if s = s0 then 1 else 0
  let β : Finset (Fin 2) → ℝ := fun s ↦ if s = s0 then 2 else 1
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 2) := cliffUniformDensity 0 2 α β
  have hab : ∀ s, α s ≤ β s := by
    intro s
    simp only [α, β]
    split_ifs <;> norm_num
  have hpdf : IsCliffordPDF 0 2 f :=
    isCliffordPDF_cliffUniformDensity 0 2 hab fun s ↦ by
      dsimp only [α, β]
      split_ifs <;> norm_num
  have hμ : μ * μ = -1 := by
    dsimp only [μ, s1]
    rw [blade_singleton, eGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide)]
    norm_num
  have hrev : principalReverse 0 2 μ = -μ :=
    principalReverse_blade_eq_neg_of_sq_eq_neg_one hμ
  have hmom : ∀ k ≤ 2, MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • f x) :=
    fun k _ ↦ integrable_pow_smul_cliffUniformDensity 0 2 α β k
  have hd1 := deriv_cliffCharFun_cliffUniformDensity_zero hμ hab
  have hd2 := iteratedDeriv_two_cliffCharFun_cliffUniformDensity_zero hμ hab
  have hvar := cliffVariance_cliffUniformDensity 0 2 hab
  refine ⟨hμ, hrev, hpdf, hmom, ?_⟩
  intro heq
  rw [hd1, hd2, hvar] at heq
  set m1 : CliffordAlgebra (TauCeti.realCliffordForm 0 2) :=
    ∑ s : Finset (Fin 2), ((β s ^ 2 - α s ^ 2) / 2) • blade 0 2 s
  set m2 : CliffordAlgebra (TauCeti.realCliffordForm 0 2) :=
    ∑ s : Finset (Fin 2), ((β s ^ 3 - α s ^ 3) / 3) • blade 0 2 s
  have hm2_neg : (∑ s : Finset (Fin 2), ((α s ^ 3 - β s ^ 3) / 3) • blade 0 2 s) = -m2 := by
    simp only [m2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← neg_smul]
    congr 1
    ring
  rw [hm2_neg] at heq
  have hcomm_fail : (m1 * μ) ^ 2 + m1 ^ 2 = 0 := by
    have hdiff : (m1 * μ) ^ 2 + m2 = m2 - m1 ^ 2 := by simpa [sub_eq_add_neg] using heq
    calc
      (m1 * μ) ^ 2 + m1 ^ 2 = ((m1 * μ) ^ 2 + m2) - (m2 - m1 ^ 2) := by abel
      _ = 0 := sub_eq_zero.mpr hdiff
  have hm1_val : m1 = (3 / 2 : ℝ) • blade 0 2 s0 +
      (1 / 2 : ℝ) • (blade 0 2 ∅ + blade 0 2 s1 + blade 0 2 {(0 : Fin 2), (1 : Fin 2)}) := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, {(0 : Fin 2), (1 : Fin 2)}} := by decide
    have hne_e : ¬((∅ : Finset (Fin 2)) = {(0 : Fin 2)}) := by decide
    have hne_1 : ¬(({(1 : Fin 2)} : Finset (Fin 2)) = {(0 : Fin 2)}) := by decide
    have hne_01 : ¬(({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) = {(0 : Fin 2)}) := by decide
    have h12 : ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = 1 / 2 := by norm_num
    have h32 : ((2 : ℝ) ^ 2 - 1 ^ 2) / 2 = 3 / 2 := by norm_num
    simp only [m1, huniv, α, β, s0, s1]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [↓reduceIte, ite_eq_right hne_e, ite_eq_right hne_1, ite_eq_right hne_01,
      h12, h32, smul_add]
    abel
  have he0_sq : blade 0 2 s0 * blade 0 2 s0 = -1 := by
    dsimp only [s0]
    rw [blade_singleton, eGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide)]
    norm_num
  have he0_e1 : blade 0 2 s0 * μ = -μ * blade 0 2 s0 := by
    dsimp only [s0, μ, s1]
    rw [blade_singleton, blade_singleton]
    have hanti := @eGen_mul_eGen_of_ne 0 2 (0 : Fin 2) (1 : Fin 2) (by decide)
    rw [hanti, neg_mul]
  have h10 : μ * blade 0 2 s0 = -(blade 0 2 s0 * μ) := by
    rw [he0_e1, neg_mul, neg_neg]
  have h001 : blade 0 2 s0 * (blade 0 2 s0 * μ) = -μ := by
    rw [← mul_assoc, he0_sq, neg_one_mul]
  have h1_01 : μ * (blade 0 2 s0 * μ) = blade 0 2 s0 := by
    rw [← mul_assoc, h10, neg_mul, mul_assoc, hμ, mul_neg, mul_one, neg_neg]
  have h12_eq : blade 0 2 ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) =
      blade 0 2 s0 * μ := by
    dsimp only [s0, μ, s1]
    rw [blade_singleton, blade_singleton]
    exact blade_pair_of_lt (show (0 : Fin 2) < (1 : Fin 2) by decide)
  have hb01_1 : (blade 0 2 s0 * μ) * μ = -blade 0 2 s0 := by
    rw [mul_assoc, hμ, mul_neg, mul_one]
  have hbs1 : blade 0 2 s1 = μ := rfl
  have hm1_mul_mu : m1 * μ =
      -(1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • blade 0 2 s0 + (1 / 2 : ℝ) • μ +
        (3 / 2 : ℝ) • (blade 0 2 s0 * μ) := by
    rw [hm1_val]
    simp only [h12_eq, blade_empty, hbs1, add_mul, smul_mul_assoc, one_mul, hμ, hb01_1,
      smul_add, smul_neg, neg_smul, sub_eq_add_neg]
    abel
  have h0e : (∅ : Finset (Fin 2)) ≠ s0 := by decide
  have h01 : s1 ≠ s0 := by decide
  have h02 : ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) ≠ s0 := by decide
  have hm1_sq_coord : cliffCoord 0 2 (m1 ^ 2) s0 = 3 / 2 := by
    rw [sq, hm1_val]
    simp only [h12_eq, blade_empty, hbs1, smul_add, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, mul_assoc, he0_sq, hμ, h10, h001, h1_01,
      mul_neg, neg_neg, smul_neg]
    rw [← h12_eq, ← blade_empty]
    dsimp only [μ]
    simp only [cliffCoord_add, cliffCoord_neg, cliffCoord_smul, cliffCoord_blade,
      h0e, h01, h02, ↓reduceIte]
    norm_num
  have hm1mu_sq_coord : cliffCoord 0 2 ((m1 * μ) ^ 2) s0 = 1 / 2 := by
    rw [sq, hm1_mul_mu]
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc,
      he0_sq, hμ, h10, h001, h1_01, neg_neg, smul_neg]
    rw [← h12_eq, ← blade_empty]
    dsimp only [μ]
    simp only [cliffCoord_add, cliffCoord_neg, cliffCoord_smul, cliffCoord_blade,
      h0e, h01, h02, ↓reduceIte]
    norm_num
  have hc0 := congrArg (fun x ↦ cliffCoord 0 2 x s0) hcomm_fail
  rw [cliffCoord_add, cliffCoord_zero, hm1mu_sq_coord, hm1_sq_coord] at hc0
  norm_num at hc0

/-! ### Helper Integrals for Counterexample 5 (`Eq. (41.1)`) -/

private theorem integrable_inv_one_add_mul_sq {a : ℝ} (ha : a ≠ 0) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (1 + (a * x) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_mul_left' ha

private theorem integral_inv_one_add_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, (1 + (a * x) ^ 2)⁻¹) = Real.pi / a := by
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) a
  rw [hcomp, integral_univ_inv_one_add_sq, smul_eq_mul, abs_inv, abs_of_pos ha,
    div_eq_mul_inv, mul_comm]

private theorem integrable_st2 {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) := by
  refine ((integrable_inv_one_add_mul_sq (ne_of_gt ha)).const_mul ((2 * a) / Real.pi)).mono'
    ?_ ?_
  · have hc : Continuous (fun x : ℝ ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) := by
      fun_prop (disch := intro x; positivity [Real.pi_pos])
    exact hc.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity [Real.pi_pos])]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : 1 + (a * x) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 2 := by nlinarith
    calc
      (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)
        = ((2 * a) / Real.pi) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) *
            (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne, hpi_ne]
      _ ≤ ((2 * a) / Real.pi) * 1 * (1 + (a * x) ^ 2)⁻¹ := by
            gcongr
            exact (div_le_one (sq_pos_of_pos hpos)).mpr hsq
      _ = ((2 * a) / Real.pi) * (1 + (a * x) ^ 2)⁻¹ := by ring

private theorem integral_st2 {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) = 1 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ u / (1 + (a * u) ^ 2))
        (2 / (1 + (a * x) ^ 2) ^ 2 - (1 + (a * x) ^ 2)⁻¹) x := by
    intro x
    have hden : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + (a * u) ^ 2) (2 * a ^ 2 * x) x := by
      have hu : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      convert ((hu.fun_pow 2).const_add 1) using 1
      ring
    have hq := (hasDerivAt_id x).fun_div h1 hden
    convert hq using 1
    · rfl
    · calc
        2 / (1 + (a * x) ^ 2) ^ 2 - (1 + (a * x) ^ 2)⁻¹
          = (2 - (1 + (a * x) ^ 2)) / (1 + (a * x) ^ 2) ^ 2 := by field_simp [hden]
        _ = (1 * (1 + (a * x) ^ 2) - id x * (2 * a ^ 2 * x)) / (1 + (a * x) ^ 2) ^ 2 := by
              simp only [id_eq]; ring
  have hint_two : MeasureTheory.Integrable (fun x : ℝ ↦ 2 / (1 + (a * x) ^ 2) ^ 2) := by
    refine ((integrable_st2 ha).const_mul (Real.pi / a)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ha_ne, h1pos]
  have htend_top : Filter.Tendsto (fun u : ℝ ↦ u / (1 + (a * u) ^ 2)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Filter.Tendsto (fun u : ℝ ↦ (a ^ 2 * u)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_id.const_mul_atTop (sq_pos_of_pos ha))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have hden_pos : 0 < 1 + (a * u) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu, abs_of_pos hden_pos]
    have hle : a ^ 2 * u ^ 2 ≤ 1 + (a * u) ^ 2 := by nlinarith
    have hpos1 : 0 < a ^ 2 * u ^ 2 := by positivity
    calc
      u / (1 + (a * u) ^ 2) ≤ u / (a ^ 2 * u ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hu) hpos1 hle
      _ = (a ^ 2 * u)⁻¹ := by
            have hu_ne : u ≠ 0 := ne_of_gt hu
            have ha_ne : a ≠ 0 := ne_of_gt ha
            field_simp [hu_ne, ha_ne]
  have htend_bot : Filter.Tendsto (fun u : ℝ ↦ u / (1 + (a * u) ^ 2)) Filter.atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Filter.Tendsto (fun u : ℝ ↦ (a ^ 2 * (-u))⁻¹) Filter.atBot (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_neg_atBot_atTop).const_mul_atTop (sq_pos_of_pos ha))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with u hu
    have hneg : 0 < -u := neg_pos.mpr hu
    have hden_pos : 0 < 1 + (a * u) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_neg hu, abs_of_pos hden_pos]
    have hle : a ^ 2 * (-u) ^ 2 ≤ 1 + (a * u) ^ 2 := by nlinarith
    have hpos1 : 0 < a ^ 2 * (-u) ^ 2 := by positivity
    calc
      -u / (1 + (a * u) ^ 2) ≤ -u / (a ^ 2 * (-u) ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hneg) hpos1 hle
      _ = (a ^ 2 * (-u))⁻¹ := by
            have hu_ne : -u ≠ 0 := ne_of_gt hneg
            have ha_ne : a ≠ 0 := ne_of_gt ha
            field_simp [hu_ne, ha_ne]
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (hint_two.sub (integrable_inv_one_add_mul_sq (ne_of_gt ha))) htend_bot htend_top
  rw [sub_self,
    MeasureTheory.integral_sub hint_two (integrable_inv_one_add_mul_sq (ne_of_gt ha))] at hftc
  have htwo_eq : (∫ x : ℝ, 2 / (1 + (a * x) ^ 2) ^ 2) = Real.pi / a := by
    linarith [integral_inv_one_add_mul_sq ha]
  have hrel : (∫ x : ℝ, (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) =
      (a / Real.pi) * (∫ x : ℝ, 2 / (1 + (a * x) ^ 2) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, h1pos]
  rw [hrel, htwo_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha_ne : a ≠ 0 := ne_of_gt ha
  field_simp [hpi, ha_ne]

/-- Counterexample 5 (Section 4, Theorem 4.7, `Eq. (41.1)`): in `Cℓ_{0,1}` with `μ = e_1` and the
smooth positive Clifford PDF `f(x) = ∑ Σ, e_Σ · (2a / (π(1 + a²x²)²))` at `a = 1 / 1000`, all
regularity hypotheses of Theorem 4.7 hold, yet
`‖∂_x ln(f_Σ)‖₂² · ‖ξ (φ_X)_Σ‖₂² · (m_2)_Σ < 1` (refuting `1 ≤ ...` in `Eq. (41.1)`). -/
theorem erratum_eq41_1_fisher_second_moment :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
    let a : ℝ := 1 / 1000
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
      fun x ↦ ∑ s : Finset (Fin (0 + 1)),
        ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) • blade 0 1 s
    μ * μ = -1 ∧
    principalReverse 0 1 μ = -μ ∧
    IsCliffordPDF 0 1 f ∧
    MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • f x) ∧
    ∀ s : Finset (Fin (0 + 1)),
      (∀ x : ℝ, 0 < cliffCoord 0 1 (f x) s) ∧
      Differentiable ℝ (fun x ↦ cliffCoord 0 1 (f x) s) ∧
      MeasureTheory.Integrable
        (fun x : ℝ ↦ deriv (fun y : ℝ ↦ Real.log (cliffCoord 0 1 (f y) s)) x ^ 2) ∧
      MeasureTheory.Integrable
        (fun ξ : ℝ ↦ ξ ^ 2 *
          cliffModulus 0 1 (cft1D μ (fun x : ℝ ↦
            algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 1))
              (cliffCoord 0 1 (f x) s)) ξ) ^ 2) ∧
      0 < (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (cliffCoord 0 1 (f y) s)) x ^ 2) ∧
      0 < (∫ ξ : ℝ, ξ ^ 2 *
        cliffModulus 0 1 (cft1D μ (fun x : ℝ ↦
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 1))
            (cliffCoord 0 1 (f x) s)) ξ) ^ 2) ∧
      0 < cliffCoord 0 1 (cliffMoment 0 1 f 2) s ∧
      (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (cliffCoord 0 1 (f y) s)) x ^ 2) *
      (∫ ξ : ℝ, ξ ^ 2 *
        cliffModulus 0 1 (cft1D μ (fun x : ℝ ↦
          algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 1))
            (cliffCoord 0 1 (f x) s)) ξ) ^ 2) *
      cliffCoord 0 1 (cliffMoment 0 1 f 2) s < 1 := by
  dsimp only
  obtain ⟨hμ, hrev, _, _, _, _, _⟩ := joint_nonvacuity_gaussian_witness
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
  set a : ℝ := 1 / 1000
  have ha : (0 : ℝ) < a := by norm_num [a]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  let st : ℝ → ℝ := fun x ↦ (2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
    fun x ↦ ∑ s : Finset (Fin (0 + 1)), st x • blade 0 1 s
  have hst_pos : ∀ x : ℝ, 0 < st x := fun x ↦ by dsimp only [st]; positivity [Real.pi_pos]
  have hcoord_f : ∀ (x : ℝ) (s : Finset (Fin (0 + 1))), cliffCoord 0 1 (f x) s = st x :=
    fun x s ↦ cliffCoord_blade_sumC (fun _ ↦ st x) s
  have hpdf : IsCliffordPDF 0 1 f := by
    rw [isCliffordPDF_iff]
    intro s
    simp_rw [hcoord_f]
    exact ⟨integrable_st2 ha, integral_st2 ha, fun x ↦ le_of_lt (hst_pos x)⟩
  have hcont_st : Continuous st := by
    dsimp only [st]
    fun_prop (disch := intro x; positivity [Real.pi_pos])
  have hhasderiv_st : ∀ x : ℝ,
      HasDerivAt st ((-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) x := by
    intro x
    have hden : Real.pi * (1 + (a * x) ^ 2) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * (1 + (a * u) ^ 2) ^ 2)
        (Real.pi * (2 * (1 + (a * x) ^ 2) * (2 * a ^ 2 * x))) x := by
      have hu : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      convert (((hu.fun_pow 2).const_add 1).fun_pow 2).const_mul Real.pi using 1
      ring
    have hd := (h1.fun_inv hden).const_mul (2 * a)
    convert hd using 1
    · ext u
      dsimp only [st]
      ring
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
      field_simp [hpi, h1pos]
      ring
  have hdiff_st : Differentiable ℝ st := fun x ↦ (hhasderiv_st x).differentiableAt
  have hderiv_st : ∀ x : ℝ, deriv st x = (-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3) :=
    fun x ↦ (hhasderiv_st x).deriv
  have hderiv_log : ∀ x : ℝ,
      deriv (fun y : ℝ ↦ Real.log (st y)) x = (-4 * a ^ 2 * x) / (1 + (a * x) ^ 2) := by
    intro x
    rw [((hhasderiv_st x).log (ne_of_gt (hst_pos x))).deriv]
    dsimp only [st]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1pos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ha_ne, h1pos]
    ring
  have hpt_log : ∀ x : ℝ,
      deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2 ≤ (16 * a ^ 2) * (1 + (a * x) ^ 2)⁻¹ := by
    intro x
    rw [hderiv_log x]
    have hpos : 0 < 1 + (a * x) ^ 2 := by positivity
    have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    calc
      ((-4 * a ^ 2 * x) / (1 + (a * x) ^ 2)) ^ 2
        = (16 * a ^ 2) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 2) := by field_simp [hne]; ring
      _ ≤ (16 * a ^ 2) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) := by gcongr
      _ = (16 * a ^ 2) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]
  have hint_log_sq : MeasureTheory.Integrable
      (fun x : ℝ ↦ deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2) := by
    refine ((integrable_inv_one_add_mul_sq ha_ne).const_mul (16 * a ^ 2)).mono' ?_ ?_
    · have hc : Continuous (fun x : ℝ ↦ ((-4 * a ^ 2 * x) / (1 + (a * x) ^ 2)) ^ 2) := by
        fun_prop (disch := intro x; positivity)
      refine hc.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hderiv_log x]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt_log x
  have hbound_log :
      (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2) ≤ 16 * Real.pi * a := by
    have hle := MeasureTheory.integral_mono hint_log_sq
      ((integrable_inv_one_add_mul_sq ha_ne).const_mul (16 * a ^ 2)) hpt_log
    rw [MeasureTheory.integral_const_mul, integral_inv_one_add_mul_sq ha] at hle
    calc
      (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2)
        ≤ (16 * a ^ 2) * (Real.pi / a) := hle
      _ = 16 * Real.pi * a := by field_simp [ha_ne]
  have hpt_deriv_sq : ∀ x : ℝ,
      deriv st x ^ 2 ≤ (64 * a ^ 4 / Real.pi ^ 2) * (1 + (a * x) ^ 2)⁻¹ := by
    intro x
    rw [hderiv_st x]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
    have hp6 : (1 + (a * x) ^ 2) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 6 := pow_le_pow_right₀ h1 (by omega)
    have hdiv6 :
        (a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 6 ≤ (1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2 :=
      le_trans (by gcongr)
        (div_le_div_of_nonneg_left (le_of_lt hpos) (sq_pos_of_pos hpos) hp6)
    calc
      ((-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) ^ 2
        = (64 * a ^ 4 / Real.pi ^ 2) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 6) := by
            field_simp [hne, hpi_ne]; ring
      _ ≤ (64 * a ^ 4 / Real.pi ^ 2) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv6 (by positivity)
      _ = (64 * a ^ 4 / Real.pi ^ 2) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]
  have hcont_deriv_st : Continuous (deriv st) := by
    have hc : Continuous (fun x : ℝ ↦ (-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) := by
      fun_prop (disch := intro x; positivity [Real.pi_pos])
    refine hc.congr fun x ↦ ?_
    rw [hderiv_st x]
  have hint_deriv_sq : MeasureTheory.Integrable (fun x : ℝ ↦ deriv st x ^ 2) := by
    refine ((integrable_inv_one_add_mul_sq ha_ne).const_mul (64 * a ^ 4 / Real.pi ^ 2)).mono'
      (hcont_deriv_st.pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_deriv_sq x
  have hbound_deriv : (∫ x : ℝ, deriv st x ^ 2) ≤ 64 * a ^ 3 / Real.pi := by
    have hle := MeasureTheory.integral_mono hint_deriv_sq
      ((integrable_inv_one_add_mul_sq ha_ne).const_mul (64 * a ^ 4 / Real.pi ^ 2)) hpt_deriv_sq
    rw [MeasureTheory.integral_const_mul, integral_inv_one_add_mul_sq ha] at hle
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      (∫ x : ℝ, deriv st x ^ 2) ≤ (64 * a ^ 4 / Real.pi ^ 2) * (Real.pi / a) := hle
      _ = 64 * a ^ 3 / Real.pi := by field_simp [ha_ne, hpi_ne]
  have hpt_m2 : ∀ x : ℝ, x ^ 2 * st x ≤ (2 / (Real.pi * a)) * (1 + (a * x) ^ 2)⁻¹ := by
    intro x
    dsimp only [st]
    have hpos : 0 < 1 + (a * x) ^ 2 := by positivity
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hax : (a * x) ^ 2 ≤ 1 + (a * x) ^ 2 := by linarith
    calc
      x ^ 2 * ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2))
        = (2 / (Real.pi * a)) * ((a * x) ^ 2 / (1 + (a * x) ^ 2) ^ 2) := by
            field_simp [ha_ne, hpi_ne, hne]
      _ ≤ (2 / (Real.pi * a)) * ((1 + (a * x) ^ 2) / (1 + (a * x) ^ 2) ^ 2) := by gcongr
      _ = (2 / (Real.pi * a)) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne]
  have hint_m2_st : MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 2 * st x) := by
    refine ((integrable_inv_one_add_mul_sq ha_ne).const_mul (2 / (Real.pi * a))).mono'
      ((continuous_pow 2).mul hcont_st).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (hst_pos x)))]
    exact hpt_m2 x
  have hbound_m2 : (∫ x : ℝ, x ^ 2 * st x) ≤ 2 / a ^ 2 := by
    have hle := MeasureTheory.integral_mono hint_m2_st
      ((integrable_inv_one_add_mul_sq ha_ne).const_mul (2 / (Real.pi * a))) hpt_m2
    rw [MeasureTheory.integral_const_mul, integral_inv_one_add_mul_sq ha] at hle
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      (∫ x : ℝ, x ^ 2 * st x) ≤ (2 / (Real.pi * a)) * (Real.pi / a) := hle
      _ = 2 / a ^ 2 := by field_simp [ha_ne, hpi_ne]
  have hint_deriv_st : MeasureTheory.Integrable (deriv st) := by
    refine ((integrable_inv_one_add_mul_sq ha_ne).const_mul (4 * a ^ 2 / Real.pi)).mono'
      hcont_deriv_st.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hden_pos : 0 < Real.pi * (1 + (a * x) ^ 2) ^ 3 := by positivity [Real.pi_pos]
    rw [Real.norm_eq_abs, hderiv_st x, abs_div, abs_of_pos hden_pos]
    have h1 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := by nlinarith [sq_nonneg (a * x)]
    have hpos : 0 < 1 + (a * x) ^ 2 := by linarith
    have hne : 1 + (a * x) ^ 2 ≠ 0 := ne_of_gt hpos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2ax : 2 * (a * |x|) ≤ 1 + (a * x) ^ 2 := by
      have hsq : 0 ≤ (1 - a * |x|) ^ 2 := sq_nonneg _
      have habs : (a * |x|) ^ 2 = (a * x) ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith
    have hp3 : (1 + (a * x) ^ 2) ^ 2 ≤ (1 + (a * x) ^ 2) ^ 3 := pow_le_pow_right₀ h1 (by omega)
    have hnum : |-8 * a ^ 3 * x| = 4 * a ^ 2 * (2 * (a * |x|)) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (pow_pos ha 3)]
      ring
    rw [hnum]
    have hdiv3 :
        4 * a ^ 2 * (2 * (a * |x|)) / (Real.pi * (1 + (a * x) ^ 2) ^ 3) ≤
        4 * a ^ 2 * (1 + (a * x) ^ 2) / (Real.pi * (1 + (a * x) ^ 2) ^ 2) :=
      le_trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2ax (by positivity))
          (le_of_lt hden_pos))
        (div_le_div_of_nonneg_left (by positivity [Real.pi_pos])
          (mul_pos Real.pi_pos (sq_pos_of_pos hpos))
          (mul_le_mul_of_nonneg_left hp3 (le_of_lt Real.pi_pos)))
    calc
      4 * a ^ 2 * (2 * (a * |x|)) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)
        ≤ 4 * a ^ 2 * (1 + (a * x) ^ 2) / (Real.pi * (1 + (a * x) ^ 2) ^ 2) := hdiv3
      _ = (4 * a ^ 2 / Real.pi) * (1 + (a * x) ^ 2)⁻¹ := by field_simp [hne, hpi_ne]
  have hmom2_f : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2) • f x) := by
    have hpt : (fun x : ℝ ↦ (x ^ 2) • f x) =
        fun x : ℝ ↦ ∑ s : Finset (Fin (0 + 1)), (x ^ 2 * st x) • blade 0 1 s := by
      ext x
      dsimp only [f]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul]
    rw [hpt]
    exact integrable_finset_sumC Finset.univ _ fun s _ ↦ hint_m2_st.smul_const (blade 0 1 s)
  refine ⟨hμ, hrev, hpdf, hmom2_f, fun s ↦ ?_⟩
  have hcoord_goal : ∀ x : ℝ,
      cliffCoord 0 1 (∑ u : Finset (Fin (0 + 1)),
        ((2 * a) / (Real.pi * (1 + (a * x) ^ 2) ^ 2)) • blade 0 1 u) s = st x :=
    fun x ↦ cliffCoord_blade_sumC (fun _ ↦ st x) s
  simp only [hcoord_goal]
  let clm :=
    (Algebra.linearMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 1))).toContinuousLinearMap
  let F_alg : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) := fun x ↦ clm (st x)
  have hF_diff : Differentiable ℝ F_alg := clm.differentiable.comp hdiff_st
  have hF_deriv : deriv F_alg = fun x ↦ clm (deriv st x) := by
    ext x
    have h1 := (clm.hasFDerivAt.comp_hasDerivAt x (hhasderiv_st x)).deriv
    change deriv F_alg x = clm ((-8 * a ^ 3 * x) / (Real.pi * (1 + (a * x) ^ 2) ^ 3)) at h1
    rw [h1, hderiv_st x]
  have hF_int : MeasureTheory.Integrable F_alg := clm.integrable_comp (integrable_st2 ha)
  have hFd_int : MeasureTheory.Integrable (deriv F_alg) := by
    rw [hF_deriv]
    exact clm.integrable_comp hint_deriv_st
  have hFd_memLp : ∀ u : Finset (Fin (0 + 1)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord 0 1 (deriv F_alg x) u) 2 := by
    intro u
    rw [hF_deriv]
    by_cases hu : u = ∅
    · subst hu
      have hc : (fun x : ℝ ↦ cliffCoord 0 1 (clm (deriv st x)) ∅) = deriv st := by
        ext x
        change cliffCoord 0 1 (algebraMap ℝ _ (deriv st x)) ∅ = deriv st x
        rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul, cliffCoord_blade,
          ite_eq_left rfl, mul_one]
      rw [hc, MeasureTheory.memLp_two_iff_integrable_sq hcont_deriv_st.aestronglyMeasurable]
      exact hint_deriv_sq
    · have hc : (fun x : ℝ ↦ cliffCoord 0 1 (clm (deriv st x)) u) = 0 := by
        ext x
        change cliffCoord 0 1 (algebraMap ℝ _ (deriv st x)) u = 0
        rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul, cliffCoord_blade,
          ite_eq_right (Ne.symm hu), mul_zero]
      rw [hc]
      exact MeasureTheory.MemLp.zero
  have hpt_spec : ∀ ξ : ℝ,
      ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2 =
        cliffModulus 0 1 (cft1D μ (deriv F_alg) ξ) ^ 2 := by
    intro ξ
    rw [cft1D_deriv hμ hF_diff hF_int hFd_int ξ, mul_neg, cliffModulus_neg, mul_smul_comm,
      cliffModulus_smul, mul_pow, sq_abs]
    have hunit : cliffModulus 0 1 (cft1D μ F_alg ξ * μ) ^ 2 =
        cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2 := by
      have hnn1 : 0 ≤ cliffInner 0 1 (cft1D μ F_alg ξ * μ) (cft1D μ F_alg ξ * μ) := by
        rw [cliffInner_eq_sum]
        exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hnn2 : 0 ≤ cliffInner 0 1 (cft1D μ F_alg ξ) (cft1D μ F_alg ξ) := by
        rw [cliffInner_eq_sum]
        exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [cliffModulus_def, cliffModulus_def, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2,
        cliffInner_def, cliffInner_def, principalReverse_mul, hrev]
      have hmu_sq : μ * (-μ) = 1 := by rw [mul_neg, hμ, neg_neg]
      calc
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 1)
            ((cft1D μ F_alg ξ * μ) * (-μ * principalReverse 0 1 (cft1D μ F_alg ξ)))
          = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 1)
              (cft1D μ F_alg ξ * (μ * (-μ)) * principalReverse 0 1 (cft1D μ F_alg ξ)) := by
                simp only [mul_assoc]
        _ = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 1)
              (cft1D μ F_alg ξ * principalReverse 0 1 (cft1D μ F_alg ξ)) := by
                rw [hmu_sq, mul_one]
    rw [hunit]
  have hint_spec_sq : MeasureTheory.Integrable
      (fun ξ : ℝ ↦ ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2) := by
    have hcont_cf : Continuous (cft1D μ F_alg) := continuous_cft1D μ hF_int
    have hcont_mod : Continuous (fun ξ : ℝ ↦ cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2) := by
      have heq : (fun ξ : ℝ ↦ cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2) =
          fun ξ : ℝ ↦ ∑ u : Finset (Fin (0 + 1)), cliffCoord 0 1 (cft1D μ F_alg ξ) u ^ 2 :=
        funext fun ξ ↦ cliffModulus_sq 0 1 (cft1D μ F_alg ξ)
      rw [heq]
      refine continuous_finset_sumC Finset.univ _ fun u _ ↦ ?_
      exact ((cliffCoordCLMC u).continuous.comp hcont_cf).pow 2
    let gC : ℝ → ℂ := fun x ↦ ((deriv st x : ℝ) : ℂ)
    have hgC1 : MeasureTheory.Integrable gC := hint_deriv_st.ofReal
    have hgC2 : MeasureTheory.MemLp gC 2 :=
      ((MeasureTheory.memLp_two_iff_integrable_sq hcont_deriv_st.aestronglyMeasurable).mpr
        hint_deriv_sq).ofReal
    have hG2 : MeasureTheory.MemLp (MeasureTheory.bochnerFourierInv gC) 2 := by
      have heq : MeasureTheory.bochnerFourierInv gC =
          fun ξ ↦ MeasureTheory.bochnerFourier gC (-ξ) := by
        ext ξ
        exact MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg gC ξ
      rw [heq]
      exact (hgC1.memLp_bochnerFourier_two hgC2).comp_measurePreserving
        (MeasureTheory.Measure.measurePreserving_neg (μ := MeasureTheory.volume))
    refine (hG2.norm.integrable_sq.const_mul
      (Real.sqrt (2 * Real.pi) ^ 2 * (1 + cliffModulus 0 1 μ) ^ 2)).mono'
      ((continuous_pow 2).mul hcont_mod).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      hpt_spec ξ, hF_deriv]
    change cliffModulus 0 1 (cft1D μ (fun x ↦
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 1)) (deriv st x)) ξ) ^ 2 ≤ _
    rw [cft1D_real_eq_complexLiftMu_bochnerFourierInv μ hint_deriv_st ξ,
      cliffModulus_smul, abs_of_pos (by positivity [Real.pi_pos]), mul_pow]
    have hle1 : cliffModulus 0 1 (complexLiftMu μ (MeasureTheory.bochnerFourierInv gC ξ)) ≤
        (1 + cliffModulus 0 1 μ) * ‖MeasureTheory.bochnerFourierInv gC ξ‖ := by
      have h1 := cliffModulus_complexLiftMu_le μ (MeasureTheory.bochnerFourierInv gC ξ)
      have hre := Complex.abs_re_le_norm (MeasureTheory.bochnerFourierInv gC ξ)
      have him := Complex.abs_im_le_norm (MeasureTheory.bochnerFourierInv gC ξ)
      nlinarith [cliffModulus_nonneg 0 1 μ]
    have hle2 :
        cliffModulus 0 1 (complexLiftMu μ (MeasureTheory.bochnerFourierInv gC ξ)) ^ 2 ≤
        (1 + cliffModulus 0 1 μ) ^ 2 * ‖MeasureTheory.bochnerFourierInv gC ξ‖ ^ 2 := by
      nlinarith [cliffModulus_nonneg 0 1
        (complexLiftMu μ (MeasureTheory.bochnerFourierInv gC ξ)),
        norm_nonneg (MeasureTheory.bochnerFourierInv gC ξ)]
    nlinarith [sq_nonneg (Real.sqrt (2 * Real.pi))]
  have hpl := cft1D_plancherel_sq hμ hrev hFd_int hFd_memLp
  have hpl_lhs :
      cliffL2NormSq 0 1 (cft1D μ (deriv F_alg)) =
      ∫ ξ : ℝ, ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2 := by
    rw [cliffL2NormSq_def]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (hpt_spec ξ).symm)
  have hpl_rhs : cliffL2NormSq 0 1 (deriv F_alg) = ∫ x : ℝ, deriv st x ^ 2 := by
    have hsq_int : ∀ u : Finset (Fin (0 + 1)),
        MeasureTheory.Integrable (fun x : ℝ ↦ cliffCoord 0 1 (deriv F_alg x) u ^ 2) := fun u ↦ by
      simpa [sq] using (hFd_memLp u).integrable_sq
    rw [cliffL2NormSq_eq_sum_integral 0 1 hsq_int, Finset.sum_eq_single ∅]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hF_deriv]
      change cliffCoord 0 1 (algebraMap ℝ _ (deriv st x)) ∅ ^ 2 = deriv st x ^ 2
      rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul, cliffCoord_blade,
        ite_eq_left rfl, mul_one]
    · intro u _ hu
      have h0 : (∫ x : ℝ, cliffCoord 0 1 (deriv F_alg x) u ^ 2) = ∫ x : ℝ, (0 : ℝ) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hF_deriv]
        change cliffCoord 0 1 (algebraMap ℝ _ (deriv st x)) u ^ 2 = 0
        rw [Algebra.algebraMap_eq_smul_one, ← blade_empty, cliffCoord_smul, cliffCoord_blade,
          ite_eq_right (Ne.symm hu), mul_zero, zero_pow two_ne_zero]
      rw [h0, MeasureTheory.integral_zero]
    · intro hmem
      exact absurd (Finset.mem_univ ∅) hmem
  rw [hpl_lhs, hpl_rhs] at hpl
  have hm2_coord : cliffCoord 0 1 (cliffMoment 0 1 f 2) s = ∫ x : ℝ, x ^ 2 * st x := by
    rw [cliffMoment_eq_sum_blade hmom2_f, ← cliffCoordCLMC_apply s, map_sum,
      Finset.sum_eq_single s]
    · simp_rw [hcoord_f]
      simp only [cliffCoordCLMC_apply, cliffCoord_smul, cliffCoord_blade, ↓reduceIte, mul_one]
    · intro u _ hu
      simp only [cliffCoordCLMC_apply, cliffCoord_smul, cliffCoord_blade, hu, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ s) hmem
  have hpos_log : 0 < ∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2 := by
    have hc : Continuous (fun x : ℝ ↦ deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2) := by
      have hc0 : Continuous (fun x : ℝ ↦ ((-4 * a ^ 2 * x) / (1 + (a * x) ^ 2)) ^ 2) := by
        fun_prop (disch := intro x; positivity)
      exact hc0.congr fun x ↦ congrArg (· ^ 2) (hderiv_log x).symm
    have hne1 : deriv (fun y : ℝ ↦ Real.log (st y)) 1 ^ 2 ≠ 0 := by
      rw [hderiv_log 1]
      positivity
    exact integral_pos_of_continuous_nonneg_ne_zero hc (fun _ ↦ sq_nonneg _) hint_log_sq hne1
  have hpos_deriv_sq : 0 < ∫ x : ℝ, deriv st x ^ 2 := by
    have hne1 : deriv st 1 ^ 2 ≠ 0 := by
      rw [hderiv_st 1]
      positivity [Real.pi_pos]
    exact integral_pos_of_continuous_nonneg_ne_zero (hcont_deriv_st.pow 2)
      (fun _ ↦ sq_nonneg _) hint_deriv_sq hne1
  have hpos_spec : 0 < ∫ ξ : ℝ, ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2 := by
    rw [hpl]
    exact mul_pos (by positivity [Real.pi_pos]) hpos_deriv_sq
  have hpos_m2 : 0 < cliffCoord 0 1 (cliffMoment 0 1 f 2) s := by
    rw [hm2_coord]
    have hne1 : (1 : ℝ) ^ 2 * st 1 ≠ 0 := ne_of_gt (mul_pos (by positivity) (hst_pos 1))
    exact integral_pos_of_continuous_nonneg_ne_zero ((continuous_pow 2).mul hcont_st)
      (fun x ↦ mul_nonneg (sq_nonneg _) (le_of_lt (hst_pos x))) hint_m2_st hne1
  refine ⟨hst_pos, hdiff_st, hint_log_sq, hint_spec_sq, hpos_log, hpos_spec, hpos_m2, ?_⟩
  rw [hm2_coord]
  have hf2_nonneg : 0 ≤ ∫ ξ : ℝ, ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2 :=
    le_of_lt hpos_spec
  have hf3_nonneg : 0 ≤ ∫ x : ℝ, x ^ 2 * st x :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (le_of_lt (hst_pos x))
  have hf2_bound :
      (∫ ξ : ℝ, ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2) ≤ 128 * a ^ 3 := by
    rw [hpl]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      2 * Real.pi * (∫ x : ℝ, deriv st x ^ 2)
        ≤ 2 * Real.pi * (64 * a ^ 3 / Real.pi) :=
          mul_le_mul_of_nonneg_left hbound_deriv (by positivity [Real.pi_pos])
      _ = 128 * a ^ 3 := by field_simp [hpi_ne]; ring
  have hprod_le :
      (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2) *
      (∫ ξ : ℝ, ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2) *
      (∫ x : ℝ, x ^ 2 * st x) ≤
      (16 * Real.pi * a) * (128 * a ^ 3) * (2 / a ^ 2) := by
    have h12 :
        (∫ x : ℝ, deriv (fun y : ℝ ↦ Real.log (st y)) x ^ 2) *
        (∫ ξ : ℝ, ξ ^ 2 * cliffModulus 0 1 (cft1D μ F_alg ξ) ^ 2) ≤
        (16 * Real.pi * a) * (128 * a ^ 3) :=
      mul_le_mul hbound_log hf2_bound hf2_nonneg (by positivity [Real.pi_pos])
    exact mul_le_mul h12 hbound_m2 hf3_nonneg (by positivity [Real.pi_pos])
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hnum_lt : (16 * Real.pi * a) * (128 * a ^ 3) * (2 / a ^ 2) < 1 := by
    simp only [a]
    nlinarith [Real.pi_pos]
  exact hprod_le.trans_lt hnum_lt

/-- Counterexample 6 (Section 5, Example ii, `Eq. (51)`): at `λ = 1` and `t = 2`, the true second
derivative of `e^{-t²/(4λ)}` is `(t²/(4λ²) - 1/(2λ)) e^{-t²/(4λ)} = (1/2) e^{-1}`, whereas
`Eq. (51)` prints the exponent `-t²/(2λ)`, yielding `(1/2) e^{-2} ≠ (1/2) e^{-1}`. -/
theorem erratum_eq51_gaussian_second_deriv :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (-t ^ 2 / (4 * 1))) 2 ≠
      ((2 : ℝ) ^ 2 / (4 * 1 ^ 2) - 1 / (2 * 1)) * Real.exp (-(2 : ℝ) ^ 2 / (2 * 1)) := by
  rw [iteratedDeriv_two_gaussianCharCoord]
  norm_num

/-- Counterexample 7 (Section 5, Example iii, `Eq. (61)`): in `Cℓ_{1,0}` with `λ_Σ = 1` for all
`Σ ⊆ {1}`, the variance is `σ² = m_2 - m_1² = (2 + 2 e_1) - (1 + e_1)² = 0`, whereas `Eq. (61)`
prints `∑ Σ, e_Σ / λ_Σ² = 1 + e_1 ≠ 0`. -/
theorem erratum_eq61_exponential_variance :
    IsCliffordPDF 1 0 (cliffExponentialDensity 1 0 (fun _ ↦ 1)) ∧
    cliffVariance 1 0 (cliffExponentialDensity 1 0 (fun _ ↦ 1)) ≠
      ∑ s : Finset (Fin (1 + 0)), (1 / (1 : ℝ) ^ 2) • blade 1 0 s := by
  have hlam : ∀ _ : Finset (Fin (1 + 0)), (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  refine ⟨isCliffordPDF_cliffExponentialDensity 1 0 hlam, ?_⟩
  rw [cliffVariance_cliffExponentialDensity 1 0 hlam]
  intro heq
  have huniv : (Finset.univ : Finset (Finset (Fin (1 + 0)))) =
      {∅, {(0 : Fin (1 + 0))}} := by decide
  simp only [huniv] at heq
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton] at heq
  have he0_sq : blade 1 0 ({(0 : Fin (1 + 0))} : Finset (Fin (1 + 0))) *
      blade 1 0 ({(0 : Fin (1 + 0))} : Finset (Fin (1 + 0))) = 1 := by
    rw [blade_singleton, eGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have h1_eq : blade 1 0 (∅ : Finset (Fin (1 + 0))) = 1 := blade_empty 1 0
  rw [h1_eq] at heq
  norm_num [sq, add_mul, mul_add, one_mul, mul_one, he0_sq] at heq
  have h0 : (0 : CliffordAlgebra (TauCeti.realCliffordForm 1 0)) =
      1 + eGen 1 0 (0 : Fin (1 + 0)) := by
    convert heq using 1
    module
  have hc := congrArg (fun x ↦ cliffCoord 1 0 x ∅) h0
  rw [cliffCoord_zero, cliffCoord_add, ← h1_eq, ← blade_singleton,
    cliffCoord_blade, cliffCoord_blade] at hc
  simp at hc

/-- Counterexample for Section 3, `Eq. (12)`: in `Cℓ_{2,0}`, the element `μ = √2 • e_1 e_2 + e_1`
satisfies `μ² = -1` and `μ ∈ ℂ_μ`, yet `|μ| = √3 ≠ 1`, `\widetilde{μ} ≠ -μ`, and `μ` admits no
polar representation `μ = |μ| • e^{θ μ}` with `θ ∈ ℝ`. -/
theorem erratum_eq12_polar_form_requires_unit_modulus :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      Real.sqrt 2 • blade 2 0 ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) +
        eGen 2 0 (0 : Fin 2)
    μ * μ = -1 ∧
    μ ∈ subplaneCmu μ ∧
    cliffModulus 2 0 μ = Real.sqrt 3 ∧
    principalReverse 2 0 μ ≠ -μ ∧
    ¬ ∃ θ : ℝ, μ = cliffModulus 2 0 μ • cexpMu μ θ := by
  dsimp only
  obtain ⟨_, hμ, hmod⟩ := cl20_nonunit_mu_props
  set s0 : Finset (Fin 2) := {(0 : Fin 2)}
  set s01 : Finset (Fin 2) := {(0 : Fin 2), (1 : Fin 2)}
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
    Real.sqrt 2 • blade 2 0 s01 + eGen 2 0 (0 : Fin 2)
  have hsub : μ ∈ subplaneCmu μ := by rw [subplaneCmu_def]; exact Submodule.subset_span (by simp)
  have hrev_ne : principalReverse 2 0 μ ≠ -μ := by
    intro hrev
    have h1 := (cliffModulus_eq_one_iff_principalReverse_eq_neg hμ).mpr hrev
    rw [hmod] at h1
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (by norm_num), one_pow] at hsq
    norm_num at hsq
  have hno_polar : ¬ ∃ θ : ℝ, μ = cliffModulus 2 0 μ • cexpMu μ θ := by
    rintro ⟨θ, hθ⟩
    have he0 : eGen 2 0 (0 : Fin 2) = blade 2 0 s0 := (blade_singleton 2 0 (0 : Fin 2)).symm
    have hne_e1 : s01 ≠ ∅ := by decide
    have hne_e0 : s0 ≠ ∅ := by decide
    have hne_10 : s01 ≠ s0 := by decide
    have hcoord_e : cliffCoord 2 0 μ ∅ = 0 := by
      dsimp only [μ]
      rw [he0, cliffCoord_add, cliffCoord_smul, cliffCoord_blade, cliffCoord_blade,
        ite_eq_right hne_e1, ite_eq_right hne_e0]
      ring
    have hcoord_0 : cliffCoord 2 0 μ s0 = 1 := by
      dsimp only [μ]
      rw [he0, cliffCoord_add, cliffCoord_smul, cliffCoord_blade, cliffCoord_blade,
        ite_eq_right hne_10, ite_eq_left rfl]
      ring
    have hc_e := congrArg (fun x ↦ cliffCoord 2 0 x ∅) hθ
    rw [hcoord_e, hmod, cexpMu_def, Algebra.algebraMap_eq_smul_one, ← blade_empty] at hc_e
    simp only [cliffCoord_smul, cliffCoord_add, cliffCoord_blade, ↓reduceIte, hcoord_e,
      mul_zero, add_zero, mul_one] at hc_e
    have hcos : Real.cos θ = 0 :=
      (mul_eq_zero.mp hc_e.symm).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have hc_0 := congrArg (fun x ↦ cliffCoord 2 0 x s0) hθ
    rw [hcoord_0, hmod, cexpMu_def, Algebra.algebraMap_eq_smul_one, ← blade_empty] at hc_0
    simp only [cliffCoord_smul, cliffCoord_add, cliffCoord_blade, hne_e0.symm, ↓reduceIte,
      mul_zero, zero_add, hcoord_0, mul_one] at hc_0
    have hsin_sq : 3 * Real.sin θ ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hc_0.symm
      rw [mul_pow, Real.sq_sqrt (by norm_num), one_pow] at hsq
      exact hsq
    have htrig := Real.cos_sq_add_sin_sq θ
    rw [hcos, zero_pow two_ne_zero, zero_add] at htrig
    rw [htrig, mul_one] at hsin_sq
    norm_num at hsin_sq
  exact ⟨hμ, hsub, hmod, hrev_ne, hno_polar⟩

/-- Counterexample for Section 3, `Eq. (18)`: in `Cℓ_{2,0}`, for `μ = √2 • e_1 e_2 + e_1` (which
satisfies `μ² = -1` but `\widetilde{μ} ≠ -μ`) and the odd scalar Gaussian `f(x) = x e^{-x²} • 1`,
`‖ℱ^μ(f)‖₂² = 3 · 2π ‖f‖₂² ≠ 2π ‖f‖₂²`. -/
theorem erratum_eq18_plancherel_requires_principalReverse :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      Real.sqrt 2 • blade 2 0 ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) +
        eGen 2 0 (0 : Fin 2)
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
      fun x ↦ (x * Real.exp (-x ^ 2)) • (1 : CliffordAlgebra (TauCeti.realCliffordForm 2 0))
    μ * μ = -1 ∧
    MeasureTheory.Integrable f ∧
    (∀ s : Finset (Fin (2 + 0)), MeasureTheory.MemLp (fun x ↦ cliffCoord 2 0 (f x) s) 2) ∧
    cliffL2NormSq 2 0 (cft1D μ f) = 3 * (2 * Real.pi * cliffL2NormSq 2 0 f) ∧
    cliffL2NormSq 2 0 (cft1D μ f) ≠ 2 * Real.pi * cliffL2NormSq 2 0 f := by
  dsimp only
  obtain ⟨hμ₀_sq, hμ, hmod⟩ := cl20_nonunit_mu_props
  set s01 : Finset (Fin 2) := {(0 : Fin 2), (1 : Fin 2)}
  set μ₀ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) := blade 2 0 s01
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
    Real.sqrt 2 • μ₀ + eGen 2 0 (0 : Fin 2)
  let g : ℝ → ℝ := fun x ↦ x * Real.exp (-x ^ 2)
  let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 2 0) :=
    fun x ↦ g x • (1 : CliffordAlgebra (TauCeti.realCliffordForm 2 0))
  have hg_int : MeasureTheory.Integrable g := by
    have h1 := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < ((1 : ℕ) : ℝ) by norm_num)
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp [g, neg_mul])
  have hf_int : MeasureTheory.Integrable f := hg_int.smul_const 1
  have hg_mem : MeasureTheory.MemLp g 2 := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq (by fun_prop : Continuous g).aestronglyMeasurable]
    have h2 := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 2 by norm_num)
      (show (-1 : ℝ) < ((2 : ℕ) : ℝ) by norm_num)
    refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hf_mem : ∀ s : Finset (Fin (2 + 0)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord 2 0 (f x) s) 2 := by
    intro s
    by_cases hs : s = ∅
    · subst hs
      have hc : (fun x : ℝ ↦ cliffCoord 2 0 (f x) ∅) = g := by
        ext x
        dsimp only [f]
        rw [← blade_empty, cliffCoord_smul, cliffCoord_blade, ite_eq_left rfl, mul_one]
      rw [hc]
      exact hg_mem
    · have hc : (fun x : ℝ ↦ cliffCoord 2 0 (f x) s) = fun _ ↦ 0 := by
        ext x
        dsimp only [f]
        rw [← blade_empty, cliffCoord_smul, cliffCoord_blade, ite_eq_right (Ne.symm hs), mul_zero]
      rw [hc]
      exact MeasureTheory.MemLp.zero
  have hcft_eq : ∀ (ν : CliffordAlgebra (TauCeti.realCliffordForm 2 0)) (ξ : ℝ),
      cft1D ν f ξ = (∫ x : ℝ, g x * Real.sin (x * ξ)) • ν := by
    intro ν ξ
    have hcos_int : MeasureTheory.Integrable (fun x : ℝ ↦ g x * Real.cos (x * ξ)) := by
      refine hg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsin_int : MeasureTheory.Integrable (fun x : ℝ ↦ g x * Real.sin (x * ξ)) := by
      refine hg_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hcos_zero : (∫ x : ℝ, g x * Real.cos (x * ξ)) = 0 := by
      have h1 := MeasureTheory.integral_neg_eq_self (μ := MeasureTheory.volume)
        (fun x : ℝ ↦ g x * Real.cos (x * ξ))
      have h2 : (fun x : ℝ ↦ g (-x) * Real.cos ((-x) * ξ)) =
          fun x : ℝ ↦ -(g x * Real.cos (x * ξ)) := by
        ext x
        dsimp only [g]
        rw [neg_sq, neg_mul, show (-x) * ξ = -(x * ξ) from by ring, Real.cos_neg]
        ring
      rw [h2, MeasureTheory.integral_neg] at h1
      linarith
    rw [cft1D_def]
    have hpt : (fun x : ℝ ↦ f x * cexpMu ν (x * ξ)) =
        fun x : ℝ ↦ (g x * Real.cos (x * ξ)) •
          (1 : CliffordAlgebra (TauCeti.realCliffordForm 2 0)) +
          (g x * Real.sin (x * ξ)) • ν := by
      ext x
      simp only [f, cexpMu_def, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_add, mul_smul_comm, smul_smul, mul_comm (g x)]
    rw [hpt, MeasureTheory.integral_add (hcos_int.smul_const _) (hsin_int.smul_const _),
      integral_smul_const, integral_smul_const, hcos_zero, zero_smul, zero_add]
  have hrev₀ : principalReverse 2 0 μ₀ = -μ₀ :=
    principalReverse_blade_eq_neg_of_sq_eq_neg_one hμ₀_sq
  have hpl₀ := cft1D_plancherel_sq hμ₀_sq hrev₀ hf_int hf_mem
  have hnorm_eq : cliffL2NormSq 2 0 (cft1D μ f) = 3 * cliffL2NormSq 2 0 (cft1D μ₀ f) := by
    rw [cliffL2NormSq_def, cliffL2NormSq_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hcft_eq μ ξ, hcft_eq μ₀ ξ, cliffModulus_smul, cliffModulus_smul, hmod,
      cliffModulus_blade, mul_one, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hpl_val : cliffL2NormSq 2 0 (cft1D μ f) = 3 * (2 * Real.pi * cliffL2NormSq 2 0 f) := by
    rw [hnorm_eq, hpl₀]
  have hf_pos : 0 < cliffL2NormSq 2 0 f := by
    rw [cliffL2NormSq_def]
    have hmod_pt : (fun x : ℝ ↦ cliffModulus 2 0 (f x) ^ 2) = fun x : ℝ ↦ g x ^ 2 := by
      ext x
      dsimp only [f]
      rw [cliffModulus_smul, cliffModulus_one, mul_one, sq_abs]
    rw [hmod_pt]
    have hne1 : g 1 ^ 2 ≠ 0 := by dsimp only [g]; positivity
    exact integral_pos_of_continuous_nonneg_ne_zero (by fun_prop) (fun _ ↦ sq_nonneg _)
      (by simpa [sq] using hg_mem.integrable_sq) hne1
  refine ⟨hμ, hf_int, hf_mem, hpl_val, ?_⟩
  rw [hpl_val]
  have h2pi_pos : 0 < 2 * Real.pi * cliffL2NormSq 2 0 f :=
    mul_pos (by positivity [Real.pi_pos]) hf_pos
  linarith

end Papers.arxiv_2305_02048

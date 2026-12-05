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

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Fourier.Notation
public import Papers.arxiv_2305_02048.CliffordAlgebra
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# General One-Dimensional Clifford Fourier Transform (1DCFT)

This module formalizes Section 3 (`Eq. (15)–(18)` and `(22)`) of Said Fahlaoui and Hakim Monaim,
*General One-dimensional Clifford Fourier Transform and Application to Probability Theory*,
`arXiv:2305.02048`:

* `Papers.«arxiv-2305.02048».complexLiftMu` and `Papers.«arxiv-2305.02048».complexLiftMuAlgHom`:
  the `ℝ`-linear and `ℝ`-algebra embeddings `ℂ →ₗ[ℝ] Cℓ(p, q)` and `ℂ →ₐ[ℝ] Cℓ(p, q)` onto
  the complex sub-plane `ℂ_μ = span{1, μ}` for `μ² = -1` (`Eq. (11.1)`).
* `Papers.«arxiv-2305.02048».cft1D`: Definition 3.1 (`Eq. (15)`), the one-dimensional Clifford
  Fourier transform `ℱ^μ(f)(ξ) = ∫_ℝ f(x) e^{μ x ξ} dx`.
* `Papers.«arxiv-2305.02048».cft1D_eq_sum_blade`: graded blade expansion (`Eq. (15.)`).
* `Papers.«arxiv-2305.02048».cft1D_left_linear` and `Papers.«arxiv-2305.02048».cft1D_translate`:
  left `Cℓ(p, q)`-linearity and translation modulation (`Eq. (16)`).
* `Papers.«arxiv-2305.02048».integrable_cft1D_iff_coord_fourier` and
  `Papers.«arxiv-2305.02048».cft1D_inversion`: `L¹` equivalence and Fourier inversion (`Eq. (17)`).
* `Papers.«arxiv-2305.02048».cft1D_plancherel_sq` and `Papers.«arxiv-2305.02048».cft1D_plancherel`:
  Parseval–Plancherel identity `‖ℱ^μ(f)‖₂² = 2π ‖f‖₂²` (`Eq. (18)`).
* `Papers.«arxiv-2305.02048».cft1D_deriv` and `Papers.«arxiv-2305.02048».cft1D_iteratedDeriv`:
  derivative modulation formulas (`Eq. (22)`).
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

/-! ### Complex sub-plane `ℝ`-linear homomorphism `ℂ →ₗ[ℝ] Cℓ(p, q)` -/

/-- The `ℝ`-linear map `ℂ →ₗ[ℝ] Cℓ(p, q)` sending `a + b i ↦ a • 1 + b • μ`. -/
@[expose] noncomputable def complexLiftMu {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ℂ →ₗ[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) where
  toFun z := algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) z.re + z.im • μ
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, map_add, add_smul]
    abel
  map_smul' r z := by
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]

/-- Unfolding lemma for `complexLiftMu`. -/
theorem complexLiftMu_apply {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (z : ℂ) :
    complexLiftMu μ z =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) z.re + z.im • μ := rfl

@[simp]
theorem complexLiftMu_one {p q : ℕ} (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    complexLiftMu μ 1 = 1 := by
  simp [complexLiftMu_apply]

@[simp]
theorem complexLiftMu_I {p q : ℕ} (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    complexLiftMu μ Complex.I = μ := by
  simp [complexLiftMu_apply]

/-- When `μ² = -1`, `complexLiftMu μ` preserves multiplication. -/
theorem complexLiftMu_mul {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (z w : ℂ) :
    complexLiftMu μ (z * w) = complexLiftMu μ z * complexLiftMu μ w := by
  simp only [complexLiftMu_apply, Complex.mul_re, Complex.mul_im, Algebra.algebraMap_eq_smul_one,
    sub_smul, add_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hμ, smul_neg]
  module

/-- For `μ² = -1`, the complex lift `a + bi ↦ a + b • μ` is an `ℝ`-algebra homomorphism
`ℂ →ₐ[ℝ] Cℓ(p, q)` (Section 3, `Eq. (11.1)`). -/
@[expose] noncomputable def complexLiftMuAlgHom {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) :
    ℂ →ₐ[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) where
  toFun z := complexLiftMu μ z
  map_one' := complexLiftMu_one μ
  map_mul' z w := complexLiftMu_mul hμ z w
  map_zero' := (complexLiftMu μ).map_zero
  map_add' z w := (complexLiftMu μ).map_add z w
  commutes' r := by
    simp [complexLiftMu_apply]

/-- Unfolding lemma for `complexLiftMuAlgHom`. -/
theorem complexLiftMuAlgHom_apply {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) (z : ℂ) :
    complexLiftMuAlgHom hμ z = complexLiftMu μ z := rfl

/-- When `μ² = -1`, `complexLiftMuAlgHom hμ` is injective (`ℂ ≃ₐ[ℝ] ℂ_μ`, `Eq. (11.1)`). -/
theorem complexLiftMuAlgHom_injective {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) :
    Function.Injective (complexLiftMuAlgHom hμ) := by
  have : Nontrivial (CliffordAlgebra (TauCeti.realCliffordForm p q)) := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    have hc := congrArg (fun x ↦ cliffCoord p q x ∅) h
    rw [← blade_empty, cliffCoord_blade, ite_eq_left rfl, cliffCoord_zero] at hc
    exact one_ne_zero hc
  exact (complexLiftMuAlgHom hμ).toRingHom.injective

/-- The range of `complexLiftMuAlgHom hμ` is the complex sub-plane `subplaneCmu μ`
(`ℂ ≃ₐ[ℝ] ℂ_μ`, Section 3, `Eq. (11.1)`). -/
theorem range_complexLiftMuAlgHom {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) :
    LinearMap.range (complexLiftMuAlgHom hμ).toLinearMap = subplaneCmu μ := by
  ext x
  rw [LinearMap.mem_range, mem_subplaneCmu_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.re, z.im, rfl⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a, b⟩, ?_⟩
    simp [complexLiftMuAlgHom_apply, complexLiftMu_apply]

/-- When `\tilde{μ} = -μ`, `complexLiftMu μ` intertwines complex conjugation with principal
reversal. -/
theorem principalReverse_complexLiftMu {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hrev : principalReverse p q μ = -μ) (z : ℂ) :
    principalReverse p q (complexLiftMu μ z) = complexLiftMu μ (starRingEnd ℂ z) := by
  simp only [complexLiftMu_apply, map_add, principalReverse_algebraMap, map_smul, hrev,
    Complex.conj_re, Complex.conj_im, smul_neg, neg_smul]

/-- `complexLiftMu μ` maps `Complex.exp (θ * I)` to `cexpMu μ θ`. -/
theorem complexLiftMu_cexp_I_mul {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (θ : ℝ) :
    complexLiftMu μ (Complex.exp ((θ : ℂ) * Complex.I)) = cexpMu μ θ := by
  rw [complexLiftMu_apply, cexpMu_def, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Every graded basis blade `e_u` with `e_u² = -1` satisfies `\widetilde{e_u} = -e_u`. -/
theorem principalReverse_blade_eq_neg_of_sq_eq_neg_one {p q : ℕ}
    {u : Finset (Fin (p + q))} (hu : blade p q u * blade p q u = -1) :
    principalReverse p q (blade p q u) = -blade p q u := by
  set sgn : ℝ := (-1 : ℝ) ^ (u.card * (u.card - 1) / 2) *
    ∏ i ∈ u, TauCeti.realCliffordWeight p q i
  have hinner : cliffInner p q (blade p q u) (blade p q u) = 1 := by
    rw [cliffInner_blade_blade, ite_eq_left rfl]
  have hprod : blade p q u * principalReverse p q (blade p q u) =
      (-sgn) • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) := by
    rw [principalReverse_blade, mul_smul_comm, hu, smul_neg, ← neg_smul]
  have hc := congrArg (CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)) hprod
  rw [← cliffInner_def, hinner, map_smul, CliffordAlgebra.scalarTrace_one, smul_eq_mul,
    mul_one] at hc
  have hsgn : sgn = -1 := by linarith
  rw [principalReverse_blade]
  change sgn • blade p q u = -blade p q u
  rw [hsgn, neg_one_smul]

/-- Upper bound on the Euclidean modulus of `complexLiftMu μ z` for any `μ`. -/
theorem cliffModulus_complexLiftMu_le {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (z : ℂ) :
    cliffModulus p q (complexLiftMu μ z) ≤ |z.re| + |z.im| * cliffModulus p q μ := by
  calc
    cliffModulus p q (complexLiftMu μ z)
      ≤ cliffModulus p q (algebraMap ℝ _ z.re) + cliffModulus p q (z.im • μ) :=
          cliffModulus_add_le p q _ _
    _ = |z.re| + |z.im| * cliffModulus p q μ := by
          rw [Algebra.algebraMap_eq_smul_one, cliffModulus_smul, cliffModulus_one, mul_one,
            cliffModulus_smul]

private noncomputable def complexLiftMuCLM {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ℂ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (complexLiftMu μ).toContinuousLinearMap

private theorem complexLiftMuCLM_apply {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (z : ℂ) :
    complexLiftMuCLM μ z = complexLiftMu μ z := rfl

private noncomputable def mulLeftCLM {p q : ℕ}
    (c : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulLeft ℝ c).toContinuousLinearMap

private theorem mulLeftCLM_apply {p q : ℕ}
    (c x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulLeftCLM c x = c * x := rfl

private noncomputable def mulRightCLM {p q : ℕ}
    (c : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulRight ℝ c).toContinuousLinearMap

private theorem mulRightCLM_apply {p q : ℕ}
    (c x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulRightCLM c x = x * c := rfl

private noncomputable def cliffCoordCLM {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private noncomputable def algebraMapCLM (p q : ℕ) :
    ℝ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (Algebra.linearMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))).toContinuousLinearMap

private theorem integrable_finset_sum_banach {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ S, g i x) := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert a S ha ih =>
    intro hg
    have ha_int : MeasureTheory.Integrable (g a) := hg a (Finset.mem_insert_self a S)
    have hS_int : ∀ i ∈ S, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ha_int.add (ih hS_int)

private theorem integrable_cliff_iff_coord {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)} :
    MeasureTheory.Integrable f ↔
      ∀ s : Finset (Fin (p + q)), MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s) := by
  refine ⟨fun hf s ↦ (cliffCoordCLM s).integrable_comp hf, fun hs ↦ ?_⟩
  have hsum : MeasureTheory.Integrable
      (fun x ↦ ∑ s : Finset (Fin (p + q)), cliffCoord p q (f x) s • blade p q s) := by
    refine integrable_finset_sum_banach Finset.univ _ fun s _ ↦ ?_
    exact (hs s).smul_const (blade p q s)
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  exact sum_cliffCoord_smul_blade p q (f x)

private theorem integral_finset_sum_banach {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ S, g i x) = ∑ i ∈ S, ∫ x : ℝ, g i x := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a S ha ih =>
    intro hg
    have ha_int : MeasureTheory.Integrable (g a) := hg a (Finset.mem_insert_self a S)
    have hS_int : ∀ i ∈ S, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int (integrable_finset_sum_banach S g hS_int),
      ih hS_int]

/-! ### Definition 3.1: General One-Dimensional Clifford Fourier Transform -/

/-- The general one-dimensional Clifford Fourier transform (1DCFT)
`ℱ^μ(f)(ξ) = ∫ x, f x * e^{μ x ξ}` (Definition 3.1, Eq. (15)). -/
@[expose] noncomputable def cft1D {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (ξ : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∫ x : ℝ, f x * cexpMu μ (x * ξ)

/-- Unfolding lemma for `cft1D`. -/
theorem cft1D_def {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) (ξ : ℝ) :
    cft1D μ f ξ = ∫ x : ℝ, f x * cexpMu μ (x * ξ) := rfl

private theorem integrable_cexpMu_mul_left {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (ξ : ℝ) :
    MeasureTheory.Integrable (fun x ↦ f x * cexpMu μ (x * ξ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_cliffModulus p q
  refine (hf.norm.const_mul (C * (1 + cliffModulus p q μ))).mono' ?_ ?_
  · have hcont : Continuous (fun x : ℝ ↦ cexpMu μ (x * ξ)) := by
      simp only [cexpMu_def]
      fun_prop
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have h3 : cliffModulus p q (cexpMu μ (x * ξ)) ≤ 1 + cliffModulus p q μ := by
      calc
        cliffModulus p q (cexpMu μ (x * ξ))
          ≤ |Real.cos (x * ξ)| + |Real.sin (x * ξ)| * cliffModulus p q μ :=
              cliffModulus_cexpMu_le p q μ (x * ξ)
        _ ≤ 1 + 1 * cliffModulus p q μ :=
              add_le_add (Real.abs_cos_le_one _)
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (cliffModulus_nonneg p q μ))
        _ = 1 + cliffModulus p q μ := by ring
    have h5 : ‖cexpMu μ (x * ξ)‖ ≤ C * (1 + cliffModulus p q μ) :=
      le_trans (hC _) (mul_le_mul_of_nonneg_left h3 (le_of_lt hC0))
    calc
      ‖f x * cexpMu μ (x * ξ)‖ ≤ ‖f x‖ * ‖cexpMu μ (x * ξ)‖ := norm_mul_le _ _
      _ ≤ ‖f x‖ * (C * (1 + cliffModulus p q μ)) :=
          mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ = C * (1 + cliffModulus p q μ) * ‖f x‖ := by ring

/-- For an integrable real-valued function `g : ℝ → ℝ`, `ℱ^μ(g)(ξ)` equals
`√(2π) • complexLiftMu μ (MeasureTheory.bochnerFourierInv (fun x ↦ (g x : ℂ)) ξ)`. -/
theorem cft1D_real_eq_complexLiftMu_bochnerFourierInv {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g) (ξ : ℝ) :
    cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (g x)) ξ =
      Real.sqrt (2 * Real.pi) •
        complexLiftMu μ (MeasureTheory.bochnerFourierInv (fun x : ℝ ↦ (g x : ℂ)) ξ) := by
  have hgC : MeasureTheory.Integrable (fun x : ℝ ↦ (g x : ℂ)) := hg.ofReal
  have hint : MeasureTheory.Integrable
      (fun x : ℝ ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (g x : ℂ)) := by
    refine hgC.norm.mono' ?_ ?_
    · have hcont : Continuous
          (fun x : ℝ ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
      exact hcont.aestronglyMeasurable.smul hgC.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_smul, Complex.norm_exp]
      have hre : ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul, Complex.norm_real]
  rw [cft1D_def, MeasureTheory.bochnerFourierInv_apply, Module.finrank_self, Nat.cast_one,
    ← complexLiftMuCLM_apply, map_smul, ← (complexLiftMuCLM μ).integral_comp_comm hint,
    smul_smul]
  have hscale : Real.sqrt (2 * Real.pi) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    norm_num
  rw [hscale, one_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [complexLiftMuCLM_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm,
    complexLiftMu_apply, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, add_zero, mul_one, zero_add, cexpMu_def, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, mul_add, mul_smul_comm, smul_smul]

/-- Connection between `cft1D μ (algebraMap ∘ g)` and Mathlib's `𝓕`. -/
theorem cft1D_real_eq_complexLiftMu_fourier {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g) (ξ : ℝ) :
    cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (g x)) ξ =
      complexLiftMu μ (𝓕 (fun x : ℝ ↦ (g x : ℂ)) (-(ξ / (2 * Real.pi)))) := by
  rw [cft1D_real_eq_complexLiftMu_bochnerFourierInv μ hg ξ,
    MeasureTheory.bochnerFourierInv_eq_smul_fourierInv, Module.finrank_self, Nat.cast_one,
    map_smul, smul_smul]
  have hscale : Real.sqrt (2 * Real.pi) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    norm_num
  rw [hscale, one_smul]
  congr 1
  rw [Real.fourierInv_eq_fourier_neg, smul_eq_mul, inv_mul_eq_div]

/-- Graded blade expansion of the 1DCFT (Eq. (15.)):
`ℱ^μ(f)(ξ) = ∑ Σ, e_Σ * ℱ^μ(f_Σ)(ξ)`. -/
theorem cft1D_eq_sum_blade {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (ξ : ℝ) :
    cft1D μ f ξ =
      ∑ s : Finset (Fin (p + q)),
        blade p q s *
          cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f x) s)) ξ := by
  rw [cft1D_def]
  have hint_s : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (cliffCoord p q (f x) s) * cexpMu μ (x * ξ)) := fun s ↦
    integrable_cexpMu_mul_left μ
      ((algebraMapCLM p q).integrable_comp (integrable_cliff_iff_coord.mp hf s)) ξ
  have hpoint : (fun x : ℝ ↦ f x * cexpMu μ (x * ξ)) =
      fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        mulLeftCLM (blade p q s)
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (cliffCoord p q (f x) s) *
            cexpMu μ (x * ξ)) := by
    ext x
    conv_lhs => rw [← sum_cliffCoord_smul_blade p q (f x)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [mulLeftCLM_apply, Algebra.algebraMap_eq_smul_one]
  rw [hpoint, integral_finset_sum_banach Finset.univ _
    fun s _ ↦ (mulLeftCLM (blade p q s)).integrable_comp (hint_s s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(mulLeftCLM (blade p q s)).integral_comp_comm (hint_s s), mulLeftCLM_apply, cft1D_def]

/-- Left `Cℓ(p, q)`-linearity of the 1DCFT (Eq. (16a)):
`ℱ^μ(C f + D g)(ξ) = C ℱ^μ(f)(ξ) + D ℱ^μ(g)(ξ)`. -/
theorem cft1D_left_linear {p q : ℕ}
    (μ C D : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (ξ : ℝ) :
    cft1D μ (fun x ↦ C * f x + D * g x) ξ = C * cft1D μ f ξ + D * cft1D μ g ξ := by
  have hf1 := integrable_cexpMu_mul_left μ hf ξ
  have hg1 := integrable_cexpMu_mul_left μ hg ξ
  simp only [cft1D_def, add_mul, mul_assoc]
  change (∫ x : ℝ, mulLeftCLM C (f x * cexpMu μ (x * ξ)) +
      mulLeftCLM D (g x * cexpMu μ (x * ξ))) =
    mulLeftCLM C (∫ x : ℝ, f x * cexpMu μ (x * ξ)) +
      mulLeftCLM D (∫ x : ℝ, g x * cexpMu μ (x * ξ))
  rw [MeasureTheory.integral_add ((mulLeftCLM C).integrable_comp hf1)
    ((mulLeftCLM D).integrable_comp hg1),
    (mulLeftCLM C).integral_comp_comm hf1, (mulLeftCLM D).integral_comp_comm hg1]

/-- Translation modulation property of the 1DCFT (Eq. (16b)):
`ℱ^μ(τ_h f)(ξ) = ℱ^μ(f)(ξ) e^{-μ h ξ}` where `τ_h f(x) = f(x + h)`. -/
theorem cft1D_translate {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (h ξ : ℝ) :
    cft1D μ (fun x ↦ f (x + h)) ξ = cft1D μ f ξ * cexpMu μ (-(h * ξ)) := by
  rw [cft1D_def, cft1D_def]
  have hshift : (∫ x : ℝ, f (x + h) * cexpMu μ (x * ξ)) =
      ∫ u : ℝ, f u * cexpMu μ ((u - h) * ξ) := by
    simpa [sub_add_cancel] using
      (MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ f u * cexpMu μ ((u - h) * ξ)) h)
  rw [hshift]
  have hint : (fun u : ℝ ↦ f u * cexpMu μ ((u - h) * ξ)) =
      fun u : ℝ ↦ mulRightCLM (cexpMu μ (-(h * ξ))) (f u * cexpMu μ (u * ξ)) := by
    ext u
    have hsub : (u - h) * ξ = u * ξ + -(h * ξ) := by ring
    rw [hsub, cexpMu_add hμ, ← mul_assoc, mulRightCLM_apply]
  rw [hint, (mulRightCLM (cexpMu μ (-(h * ξ)))).integral_comp_comm
    (integrable_cexpMu_mul_left μ hf ξ), mulRightCLM_apply]

/-! ### Fourier Inversion Formula (Eq. (17)) -/

private theorem cft1D_real_inversion {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    (hG : MeasureTheory.Integrable (𝓕 (fun x : ℝ ↦ (g x : ℂ)) : ℝ → ℂ))
    {x : ℝ} (hx : ContinuousAt g x) :
    algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (g x) =
      (2 * Real.pi)⁻¹ •
        ∫ ξ : ℝ,
          cft1D μ (fun y ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (g y)) ξ *
            cexpMu μ (-(ξ * x)) := by
  have hgC : MeasureTheory.Integrable (fun y : ℝ ↦ (g y : ℂ)) := hg.ofReal
  have hxC : ContinuousAt (fun y : ℝ ↦ (g y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp hx
  have hinv := MeasureTheory.Integrable.fourierInv_fourier_eq hgC hG hxC
  have hscale_ne : -(2 * Real.pi)⁻¹ ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hchange :
      (∫ ξ : ℝ,
        𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(ξ / (2 * Real.pi))) *
          Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I)) =
      (2 * Real.pi : ℂ) *
        𝓕⁻ (𝓕 (fun y : ℝ ↦ (g y : ℂ))) x := by
    have hsubst := MeasureTheory.Measure.integral_comp_mul_left
      (fun w : ℝ ↦ 𝓕 (fun y : ℝ ↦ (g y : ℂ)) w *
        Complex.exp (2 * Real.pi * (w : ℂ) * (x : ℂ) * Complex.I))
      (-(2 * Real.pi)⁻¹)
    simp only [abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      inv_inv, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hsubst
    have heq1 : (fun ξ : ℝ ↦
        𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(2 * Real.pi)⁻¹ * ξ) *
          Complex.exp (2 * Real.pi * (↑(-(2 * Real.pi)⁻¹) * (ξ : ℂ)) * (x : ℂ) * Complex.I)) =
        fun ξ : ℝ ↦
          𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(ξ / (2 * Real.pi))) *
            Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I) := by
      ext ξ
      congr 2
      · simp [div_eq_mul_inv, mul_comm]
      · congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [hpi]
    rw [heq1] at hsubst
    rw [hsubst, Real.fourierInv_eq']
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hLiftInt : MeasureTheory.Integrable
      (fun ξ : ℝ ↦
        𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(ξ / (2 * Real.pi))) *
          Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I)) := by
    have hcomp : MeasureTheory.Integrable
        (fun ξ : ℝ ↦ 𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(2 * Real.pi)⁻¹ * ξ)) :=
      hG.comp_mul_left' hscale_ne
    have heq : (fun ξ : ℝ ↦ 𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(2 * Real.pi)⁻¹ * ξ)) =
        fun ξ : ℝ ↦ 𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(ξ / (2 * Real.pi))) := by
      ext ξ
      simp [div_eq_mul_inv, mul_comm]
    rw [heq] at hcomp
    refine hcomp.norm.mono' ?_ ?_
    · have hcont : Continuous (fun ξ : ℝ ↦ Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I)) := by
        fun_prop
      exact hcomp.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : ((-((ξ * x : ℝ) : ℂ)) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
  have hlift := (complexLiftMuCLM μ).integral_comp_comm hLiftInt
  rw [hchange, hinv] at hlift
  have hpoint :
      (fun ξ : ℝ ↦
        complexLiftMuCLM μ
          (𝓕 (fun y : ℝ ↦ (g y : ℂ)) (-(ξ / (2 * Real.pi))) *
            Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I))) =
      fun ξ : ℝ ↦
        cft1D μ (fun y ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (g y)) ξ *
          cexpMu μ (-(ξ * x)) := by
    ext ξ
    rw [complexLiftMuCLM_apply, complexLiftMu_mul hμ,
      cft1D_real_eq_complexLiftMu_fourier μ hg ξ, ← Complex.ofReal_neg,
      complexLiftMu_cexp_I_mul]
  rw [hpoint] at hlift
  rw [hlift, complexLiftMuCLM_apply, complexLiftMu_apply, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
    zero_smul, add_zero, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem integrable_cos_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MeasureTheory.Integrable f) (ξ : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.cos (x * ξ) • f x) := by
  refine hf.norm.mono' ?_ ?_
  · exact (Real.continuous_cos.comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

private theorem integrable_sin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MeasureTheory.Integrable f) (ξ : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.sin (x * ξ) • f x) := by
  refine hf.norm.mono' ?_ ?_
  · exact (Real.continuous_sin.comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

private theorem cft1D_split_cos_sin {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) (ξ : ℝ) :
    cft1D μ f ξ =
      (∫ x : ℝ, Real.cos (x * ξ) • f x) + (∫ x : ℝ, Real.sin (x * ξ) • f x) * μ := by
  have hcos_int := integrable_cos_smul hf ξ
  have hsin_int := integrable_sin_smul hf ξ
  have hsin_mul : (∫ x : ℝ, Real.sin (x * ξ) • f x) * μ =
      ∫ x : ℝ, (Real.sin (x * ξ) • f x) * μ :=
    ((mulRightCLM μ).integral_comp_comm hsin_int).symm
  have hsin_mul_int : MeasureTheory.Integrable (fun x : ℝ ↦ (Real.sin (x * ξ) • f x) * μ) :=
    (mulRightCLM μ).integrable_comp hsin_int
  rw [cft1D_def, hsin_mul, ← MeasureTheory.integral_add hcos_int hsin_mul_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cexpMu_def, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
    smul_mul_assoc]

/-- For `μ² = -1` and `f ∈ L¹(ℝ, Cℓ(p, q))`, the 1DCFT `ℱ^μ(f)` is integrable if and only if the
classical complex Fourier transform of every blade coordinate `f_Σ` is integrable. -/
theorem integrable_cft1D_iff_coord_fourier {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) :
    MeasureTheory.Integrable (cft1D μ f) ↔
      ∀ s : Finset (Fin (p + q)),
        MeasureTheory.Integrable (𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ)) : ℝ → ℂ) := by
  constructor
  · intro hf_hat s
    let C : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q) :=
      fun ξ ↦ ∫ x : ℝ, Real.cos (x * ξ) • f x
    let S : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q) :=
      fun ξ ↦ ∫ x : ℝ, Real.sin (x * ξ) • f x
    have hsplit : ∀ ξ : ℝ, cft1D μ f ξ = C ξ + S ξ * μ :=
      fun ξ ↦ cft1D_split_cos_sin μ hf ξ
    have hC_even : ∀ ξ : ℝ, C (-ξ) = C ξ := fun ξ ↦ by
      simp only [C, mul_neg, Real.cos_neg]
    have hS_odd : ∀ ξ : ℝ, S (-ξ) = -S ξ := fun ξ ↦ by
      simp only [S, mul_neg, Real.sin_neg, neg_smul, MeasureTheory.integral_neg]
    have hsplit_neg : ∀ ξ : ℝ, cft1D μ f (-ξ) = C ξ - S ξ * μ := fun ξ ↦ by
      rw [hsplit (-ξ), hC_even, hS_odd, neg_mul, sub_eq_add_neg]
    have hC_eq : ∀ ξ : ℝ, C ξ = (1 / 2 : ℝ) • (cft1D μ f ξ + cft1D μ f (-ξ)) := fun ξ ↦ by
      rw [hsplit ξ, hsplit_neg ξ]
      module
    have hS_eq : ∀ ξ : ℝ,
        S ξ = (1 / 2 : ℝ) • ((cft1D μ f ξ - cft1D μ f (-ξ)) * (-μ)) := fun ξ ↦ by
      rw [hsplit ξ, hsplit_neg ξ]
      have hsub : (C ξ + S ξ * μ) - (C ξ - S ξ * μ) = (2 : ℝ) • (S ξ * μ) := by module
      rw [hsub, smul_mul_assoc, mul_neg, mul_assoc, hμ, mul_neg_one, neg_neg, smul_smul]
      norm_num
    have hf_hat_neg : MeasureTheory.Integrable (fun ξ : ℝ ↦ cft1D μ f (-ξ)) :=
      hf_hat.comp_neg
    have hC_int : MeasureTheory.Integrable C :=
      ((hf_hat.add hf_hat_neg).smul (1 / 2 : ℝ)).congr
        (Filter.Eventually.of_forall fun ξ ↦ (hC_eq ξ).symm)
    have hS_int : MeasureTheory.Integrable S :=
      (((mulRightCLM (-μ)).integrable_comp (hf_hat.sub hf_hat_neg)).smul (1 / 2 : ℝ)).congr
        (Filter.Eventually.of_forall fun ξ ↦ (hS_eq ξ).symm)
    have hCs_int : MeasureTheory.Integrable (fun ξ : ℝ ↦ cliffCoord p q (C ξ) s) :=
      (cliffCoordCLM s).integrable_comp hC_int
    have hSs_int : MeasureTheory.Integrable (fun ξ : ℝ ↦ cliffCoord p q (S ξ) s) :=
      (cliffCoordCLM s).integrable_comp hS_int
    have hgs : MeasureTheory.Integrable (fun x : ℝ ↦ cliffCoord p q (f x) s) :=
      integrable_cliff_iff_coord.mp hf s
    have hF_eq : ∀ ξ : ℝ,
        𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ)) (-(ξ / (2 * Real.pi))) =
          (cliffCoord p q (C ξ) s : ℂ) + (cliffCoord p q (S ξ) s : ℂ) * Complex.I := by
      intro ξ
      have hCs_val : cliffCoord p q (C ξ) s =
          ∫ x : ℝ, Real.cos (x * ξ) * cliffCoord p q (f x) s := by
        change (cliffCoordCLM s) (∫ x : ℝ, Real.cos (x * ξ) • f x) = _
        rw [← (cliffCoordCLM s).integral_comp_comm (integrable_cos_smul hf ξ)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change cliffCoord p q (Real.cos (x * ξ) • f x) s = _
        rw [cliffCoord_smul]
      have hSs_val : cliffCoord p q (S ξ) s =
          ∫ x : ℝ, Real.sin (x * ξ) * cliffCoord p q (f x) s := by
        change (cliffCoordCLM s) (∫ x : ℝ, Real.sin (x * ξ) • f x) = _
        rw [← (cliffCoordCLM s).integral_comp_comm (integrable_sin_smul hf ξ)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change cliffCoord p q (Real.sin (x * ξ) • f x) s = _
        rw [cliffCoord_smul]
      have hcos_int : MeasureTheory.Integrable
          (fun x : ℝ ↦ ((Real.cos (x * ξ) * cliffCoord p q (f x) s : ℝ) : ℂ)) :=
        (integrable_cos_smul hgs ξ).ofReal
      have hsin_int : MeasureTheory.Integrable
          (fun x : ℝ ↦ ((Real.sin (x * ξ) * cliffCoord p q (f x) s : ℝ) : ℂ) * Complex.I) :=
        (integrable_sin_smul hgs ξ).ofReal.mul_const Complex.I
      rw [Real.fourier_eq, hCs_val, hSs_val]
      have hre_lift :
          (∫ x : ℝ, ((Real.cos (x * ξ) * cliffCoord p q (f x) s : ℝ) : ℂ)) =
            ↑(∫ x : ℝ, Real.cos (x * ξ) * cliffCoord p q (f x) s) := by
        change (∫ x : ℝ, Complex.ofRealCLM (Real.cos (x * ξ) * cliffCoord p q (f x) s)) = _
        exact Complex.ofRealCLM.integral_comp_comm (integrable_cos_smul hgs ξ)
      have him_lift :
          (∫ x : ℝ, ((Real.sin (x * ξ) * cliffCoord p q (f x) s : ℝ) : ℂ) * Complex.I) =
            ↑(∫ x : ℝ, Real.sin (x * ξ) * cliffCoord p q (f x) s) * Complex.I := by
        rw [MeasureTheory.integral_mul_const]
        congr 1
        change (∫ x : ℝ, Complex.ofRealCLM (Real.sin (x * ξ) * cliffCoord p q (f x) s)) = _
        exact Complex.ofRealCLM.integral_comp_comm (integrable_sin_smul hgs ξ)
      rw [← hre_lift, ← him_lift, ← MeasureTheory.integral_add hcos_int hsin_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.ofReal_mul]
      have hang : 2 * Real.pi * -⟪x, -(ξ / (2 * Real.pi))⟫_ℝ = x * ξ := by
        rw [RCLike.inner_apply, conj_trivial]
        field_simp [Real.pi_ne_zero]
      rw [Circle.smul_def, Real.fourierChar_apply]
      have harg : ((2 * Real.pi * -⟪x, -(ξ / (2 * Real.pi))⟫_ℝ : ℝ) : ℂ) =
          ((x * ξ : ℝ) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hang
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
      ring
    have hF_rescaled : MeasureTheory.Integrable
        (fun ξ : ℝ ↦ 𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ)) (-(ξ / (2 * Real.pi)))) :=
      (hCs_int.ofReal.add (hSs_int.ofReal.mul_const Complex.I)).congr
        (Filter.Eventually.of_forall fun ξ ↦ (hF_eq ξ).symm)
    have hcomp := hF_rescaled.comp_mul_left' (by simp [Real.pi_ne_zero] : -(2 * Real.pi) ≠ 0)
    refine hcomp.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    have hw : -(-(2 * Real.pi) * w / (2 * Real.pi)) = w := by
      field_simp [Real.pi_ne_zero]
    rw [hw]
  · intro hG
    have hterm : ∀ s : Finset (Fin (p + q)),
        MeasureTheory.Integrable
          (fun ξ : ℝ ↦ blade p q s *
            complexLiftMu μ (𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ))
              (-(ξ / (2 * Real.pi))))) := by
      intro s
      have hscale_ne : -(2 * Real.pi)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
      have hc := (hG s).comp_mul_left' hscale_ne
      have heq : (fun ξ : ℝ ↦ 𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ))
          (-(2 * Real.pi)⁻¹ * ξ)) =
          fun ξ : ℝ ↦ 𝓕 (fun x : ℝ ↦ (cliffCoord p q (f x) s : ℂ))
            (-(ξ / (2 * Real.pi))) := by
        ext ξ
        simp [div_eq_mul_inv, mul_comm]
      rw [heq] at hc
      exact ((mulLeftCLM (blade p q s)).comp (complexLiftMuCLM μ)).integrable_comp hc
    have hsum := integrable_finset_sum_banach Finset.univ _ fun s _ ↦ hterm s
    refine hsum.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [cft1D_eq_sum_blade μ hf ξ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [cft1D_real_eq_complexLiftMu_fourier μ (integrable_cliff_iff_coord.mp hf s) ξ]

/-- Fourier inversion formula for the 1DCFT (Eq. (17)):
`f(x) = (2π)⁻¹ • ∫_ℝ ℱ^μ(f)(ξ) e^{-μ ξ x} dξ`. -/
theorem cft1D_inversion {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f)
    (hf_hat : MeasureTheory.Integrable (cft1D μ f))
    {x : ℝ} (hx : ContinuousAt f x) :
    f x = (2 * Real.pi)⁻¹ • ∫ ξ : ℝ, cft1D μ f ξ * cexpMu μ (-(ξ * x)) := by
  have hG := (integrable_cft1D_iff_coord_fourier hμ hf).mp hf_hat
  have hint_s : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun ξ : ℝ ↦
          cft1D μ (fun y ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f y) s)) ξ * cexpMu μ (-(ξ * x))) := by
    intro s
    have hgs := integrable_cliff_iff_coord.mp hf s
    have hscale_ne : -(2 * Real.pi)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
    have hcomp : MeasureTheory.Integrable
        (fun ξ : ℝ ↦ 𝓕 (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ))
          (-(ξ / (2 * Real.pi)))) := by
      have hc := (hG s).comp_mul_left' hscale_ne
      have heq : (fun ξ : ℝ ↦ 𝓕 (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ))
          (-(2 * Real.pi)⁻¹ * ξ)) =
          fun ξ : ℝ ↦ 𝓕 (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ))
            (-(ξ / (2 * Real.pi))) := by
        ext ξ
        simp [div_eq_mul_inv, mul_comm]
      rwa [heq] at hc
    have hLiftInt : MeasureTheory.Integrable
        (fun ξ : ℝ ↦
          𝓕 (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ))
            (-(ξ / (2 * Real.pi))) *
            Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I)) := by
      refine hcomp.norm.mono' ?_ ?_
      · have hcont : Continuous (fun ξ : ℝ ↦ Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I)) := by
          fun_prop
        exact hcomp.aestronglyMeasurable.mul hcont.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ξ ↦ ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : ((-((ξ * x : ℝ) : ℂ)) * Complex.I).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one]
    have hclm := (complexLiftMuCLM μ).integrable_comp hLiftInt
    have heq2 : (fun ξ : ℝ ↦
        complexLiftMuCLM μ
          (𝓕 (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ))
            (-(ξ / (2 * Real.pi))) *
            Complex.exp ((-((ξ * x : ℝ) : ℂ)) * Complex.I))) =
        fun ξ : ℝ ↦
          cft1D μ (fun y ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f y) s)) ξ * cexpMu μ (-(ξ * x)) := by
      ext ξ
      rw [complexLiftMuCLM_apply, complexLiftMu_mul hμ,
        cft1D_real_eq_complexLiftMu_fourier μ hgs ξ, ← Complex.ofReal_neg,
        complexLiftMu_cexp_I_mul]
    rwa [← heq2]
  have hpoint :
      (fun ξ : ℝ ↦ cft1D μ f ξ * cexpMu μ (-(ξ * x))) =
      fun ξ : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        mulLeftCLM (blade p q s)
          (cft1D μ (fun y ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (cliffCoord p q (f y) s)) ξ * cexpMu μ (-(ξ * x))) := by
    ext ξ
    rw [cft1D_eq_sum_blade μ hf ξ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_assoc, mulLeftCLM_apply]
  rw [hpoint, integral_finset_sum_banach Finset.univ _
      fun s _ ↦ (mulLeftCLM (blade p q s)).integrable_comp (hint_s s),
    Finset.smul_sum]
  conv_lhs => rw [← sum_cliffCoord_smul_blade p q (f x)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(mulLeftCLM (blade p q s)).integral_comp_comm (hint_s s), mulLeftCLM_apply]
  have hxs : ContinuousAt (fun y ↦ cliffCoord p q (f y) s) x :=
    (cliffCoordCLM s).continuous.continuousAt.comp hx
  have hinv_s := cft1D_real_inversion hμ (integrable_cliff_iff_coord.mp hf s) (hG s) hxs
  have hmul := congrArg (fun z ↦ blade p q s * z) hinv_s
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, mul_smul_comm] at hmul
  exact hmul

/-! ### Parseval–Plancherel Identity (Eq. (18)) -/

private theorem cliffInner_blade_complexLiftMu {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hrev : principalReverse p q μ = -μ)
    (s t : Finset (Fin (p + q))) (z w : ℂ) :
    cliffInner p q (blade p q s * complexLiftMu μ z) (blade p q t * complexLiftMu μ w) =
      (z * starRingEnd ℂ w).re * cliffInner p q (blade p q s) (blade p q t) +
        (z * starRingEnd ℂ w).im * cliffInner p q (blade p q s * μ) (blade p q t) := by
  rw [cliffInner_def, principalReverse_mul, principalReverse_complexLiftMu hrev,
    ← mul_assoc, mul_assoc (blade p q s), ← complexLiftMu_mul hμ, complexLiftMu_apply,
    Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    mul_smul_comm, smul_mul_assoc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    cliffInner_def, cliffInner_def]

/-- Squared Parseval–Plancherel identity for the 1DCFT (Eq. (18)):
`‖ℱ^μ(f)‖₂² = 2π ‖f‖₂²`. -/
theorem cft1D_plancherel_sq {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hrev : principalReverse p q μ = -μ)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf1 : MeasureTheory.Integrable f)
    (hf2 : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (f x) s) 2) :
    cliffL2NormSq p q (cft1D μ f) = 2 * Real.pi * cliffL2NormSq p q f := by
  let gC : Finset (Fin (p + q)) → ℝ → ℂ := fun s x ↦ (cliffCoord p q (f x) s : ℂ)
  let GC : Finset (Fin (p + q)) → ℝ → ℂ := fun s ξ ↦ MeasureTheory.bochnerFourierInv (gC s) ξ
  have hg1 : ∀ s, MeasureTheory.Integrable (gC s) :=
    fun s ↦ (integrable_cliff_iff_coord.mp hf1 s).ofReal
  have hg2 : ∀ s, MeasureTheory.MemLp (gC s) 2 := fun s ↦ (hf2 s).ofReal
  have hG2 : ∀ s, MeasureTheory.MemLp (GC s) 2 := by
    intro s
    have hF2 := (hg1 s).memLp_bochnerFourier_two (hg2 s)
    have heq : GC s = fun ξ ↦ MeasureTheory.bochnerFourier (gC s) (-ξ) := by
      ext ξ
      exact MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg (gC s) ξ
    rw [heq]
    exact hF2.comp_measurePreserving
      (MeasureTheory.Measure.measurePreserving_neg (μ := MeasureTheory.volume))
  have hF_exp : ∀ ξ : ℝ,
      cft1D μ f ξ =
        Real.sqrt (2 * Real.pi) •
          ∑ s : Finset (Fin (p + q)), blade p q s * complexLiftMu μ (GC s ξ) := by
    intro ξ
    rw [cft1D_eq_sum_blade μ hf1 ξ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 := cft1D_real_eq_complexLiftMu_bochnerFourierInv μ
      (g := fun x ↦ cliffCoord p q (f x) s) (integrable_cliff_iff_coord.mp hf1 s) ξ
    rw [h1, mul_smul_comm]
  have hmod_sq : ∀ ξ : ℝ,
      cliffModulus p q (cft1D μ f ξ) ^ 2 =
        (2 * Real.pi) *
          ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
            ((GC s ξ * starRingEnd ℂ (GC t ξ)).re * cliffInner p q (blade p q s) (blade p q t) +
              (GC s ξ * starRingEnd ℂ (GC t ξ)).im *
                cliffInner p q (blade p q s * μ) (blade p q t)) := by
    intro ξ
    rw [hF_exp ξ, cliffModulus_smul, abs_of_pos (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    congr 1
    rw [cliffModulus_def,
      Real.sq_sqrt (by rw [cliffInner_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _),
      cliffInner_def, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact cliffInner_blade_complexLiftMu hμ hrev s t (GC s ξ) (GC t ξ)
  have hpair_int : ∀ s t : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun ξ : ℝ ↦ GC s ξ * starRingEnd ℂ (GC t ξ)) := by
    intro s t
    exact (hG2 s).integrable_mul (hG2 t).star
  have hpair_val : ∀ s t : Finset (Fin (p + q)),
      (∫ ξ : ℝ, GC s ξ * starRingEnd ℂ (GC t ξ)) =
        ((∫ x : ℝ, cliffCoord p q (f x) s * cliffCoord p q (f x) t : ℝ) : ℂ) := by
    intro s t
    have hinner := (hg1 t).integral_inner_bochnerFourier_eq (hg2 t) (hg1 s) (hg2 s)
    have hneg :
        (∫ ξ : ℝ, ⟪MeasureTheory.bochnerFourier (gC t) ξ,
          MeasureTheory.bochnerFourier (gC s) ξ⟫_ℂ) =
        ∫ ξ : ℝ, GC s ξ * starRingEnd ℂ (GC t ξ) := by
      have h1 := MeasureTheory.integral_neg_eq_self
        (fun ξ : ℝ ↦ ⟪MeasureTheory.bochnerFourier (gC t) ξ,
          MeasureTheory.bochnerFourier (gC s) ξ⟫_ℂ)
      rw [← h1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [GC, MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
        RCLike.inner_apply]
    rw [hneg] at hinner
    rw [hinner]
    have hreal :
        (∫ x : ℝ, ⟪gC t x, gC s x⟫_ℂ) =
          ∫ x : ℝ, Complex.ofRealCLM (cliffCoord p q (f x) s * cliffCoord p q (f x) t) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [gC, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofRealCLM_apply]
    rw [hreal]
    exact Complex.ofRealCLM.integral_comp_comm ((hf2 s).integrable_mul (hf2 t))
  rw [cliffL2NormSq_def]
  simp only [hmod_sq]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hsum_int :
      (∫ ξ : ℝ, ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
        ((GC s ξ * starRingEnd ℂ (GC t ξ)).re * cliffInner p q (blade p q s) (blade p q t) +
          (GC s ξ * starRingEnd ℂ (GC t ξ)).im *
            cliffInner p q (blade p q s * μ) (blade p q t))) =
      ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
        ((∫ ξ : ℝ, (GC s ξ * starRingEnd ℂ (GC t ξ)).re) *
            cliffInner p q (blade p q s) (blade p q t) +
          (∫ ξ : ℝ, (GC s ξ * starRingEnd ℂ (GC t ξ)).im) *
            cliffInner p q (blade p q s * μ) (blade p q t)) := by
    rw [integral_finset_sum_banach Finset.univ]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_finset_sum_banach Finset.univ]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hre_int := (Complex.reCLM.integrable_comp (hpair_int s t)).mul_const
          (cliffInner p q (blade p q s) (blade p q t))
        have him_int := (Complex.imCLM.integrable_comp (hpair_int s t)).mul_const
          (cliffInner p q (blade p q s * μ) (blade p q t))
        change (∫ ξ : ℝ,
            Complex.reCLM (GC s ξ * starRingEnd ℂ (GC t ξ)) *
              cliffInner p q (blade p q s) (blade p q t) +
            Complex.imCLM (GC s ξ * starRingEnd ℂ (GC t ξ)) *
              cliffInner p q (blade p q s * μ) (blade p q t)) = _
        rw [MeasureTheory.integral_add hre_int him_int,
          MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
        rfl
      · intro t _
        exact ((Complex.reCLM.integrable_comp (hpair_int s t)).mul_const _).add
          ((Complex.imCLM.integrable_comp (hpair_int s t)).mul_const _)
    · intro s _
      refine integrable_finset_sum_banach Finset.univ _ fun t _ ↦ ?_
      exact ((Complex.reCLM.integrable_comp (hpair_int s t)).mul_const _).add
        ((Complex.imCLM.integrable_comp (hpair_int s t)).mul_const _)
  rw [hsum_int]
  have hcoord_sq : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s ^ 2) := by
    intro s
    simpa [sq] using (hf2 s).integrable_sq
  rw [cliffL2NormSq_eq_sum_integral p q hcoord_sq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · have hre : (∫ ξ : ℝ, (GC s ξ * starRingEnd ℂ (GC s ξ)).re) =
        ∫ x : ℝ, cliffCoord p q (f x) s ^ 2 := by
      have h1 := congrArg Complex.re (hpair_val s s)
      change ∫ ξ : ℝ, Complex.reCLM (GC s ξ * starRingEnd ℂ (GC s ξ)) = _
      rw [Complex.reCLM.integral_comp_comm (hpair_int s s)]
      simpa [sq] using h1
    have him : (∫ ξ : ℝ, (GC s ξ * starRingEnd ℂ (GC s ξ)).im) = 0 := by
      have h1 := congrArg Complex.im (hpair_val s s)
      change ∫ ξ : ℝ, Complex.imCLM (GC s ξ * starRingEnd ℂ (GC s ξ)) = _
      rw [Complex.imCLM.integral_comp_comm (hpair_int s s)]
      simpa using h1
    rw [hre, him, cliffInner_blade_blade, ite_eq_left rfl, mul_one, zero_mul, add_zero]
  · intro t _ hts
    have him : (∫ ξ : ℝ, (GC s ξ * starRingEnd ℂ (GC t ξ)).im) = 0 := by
      have h1 := congrArg Complex.im (hpair_val s t)
      change ∫ ξ : ℝ, Complex.imCLM (GC s ξ * starRingEnd ℂ (GC t ξ)) = _
      rw [Complex.imCLM.integral_comp_comm (hpair_int s t)]
      simpa using h1
    rw [cliffInner_blade_blade, ite_eq_right hts.symm, him, mul_zero, zero_mul, add_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Parseval–Plancherel norm identity for the 1DCFT (repaired Eq. (18)):
`√(2π) ‖f‖₂ = ‖ℱ^μ(f)‖₂`. -/
theorem cft1D_plancherel {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hrev : principalReverse p q μ = -μ)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf1 : MeasureTheory.Integrable f)
    (hf2 : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.MemLp (fun x ↦ cliffCoord p q (f x) s) 2) :
    Real.sqrt (2 * Real.pi) * cliffL2Norm p q f = cliffL2Norm p q (cft1D μ f) := by
  rw [cliffL2Norm_def, cliffL2Norm_def, cft1D_plancherel_sq hμ hrev hf1 hf2,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]

/-! ### Derivative Modulation Formula (Eq. (22)) -/

/-- First-derivative modulation formula for the 1DCFT (Eq. (22), `m = 1`):
`ℱ^μ(f')(ξ) = ℱ^μ(f)(ξ) (-μ ξ)`. -/
theorem cft1D_deriv {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_diff : Differentiable ℝ f)
    (hf1 : MeasureTheory.Integrable f)
    (hfd1 : MeasureTheory.Integrable (deriv f)) (ξ : ℝ) :
    cft1D μ (deriv f) ξ = cft1D μ f ξ * (-(ξ • μ)) := by
  have hint_s : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable
        (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (deriv (fun y ↦ cliffCoord p q (f y) s) x) * cexpMu μ (x * ξ)) := by
    intro s
    have hds : MeasureTheory.Integrable (deriv (fun y ↦ cliffCoord p q (f y) s)) := by
      have heq : deriv (fun y ↦ cliffCoord p q (f y) s) = fun y ↦ cliffCoord p q (deriv f y) s := by
        ext y
        have hc : (fun z ↦ cliffCoord p q (f z) s) = (cliffCoordCLM s) ∘ f := rfl
        rw [hc, (cliffCoordCLM s).hasFDerivAt.comp_hasDerivAt y (hf_diff y).hasDerivAt |>.deriv]
        rfl
      rw [heq]
      exact integrable_cliff_iff_coord.mp hfd1 s
    exact integrable_cexpMu_mul_left μ ((algebraMapCLM p q).integrable_comp hds) ξ
  have hpoint :
      (fun x : ℝ ↦ deriv f x * cexpMu μ (x * ξ)) =
      fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        mulLeftCLM (blade p q s)
          (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
            (deriv (fun y ↦ cliffCoord p q (f y) s) x) * cexpMu μ (x * ξ)) := by
    ext x
    have hcoord_deriv : ∀ s : Finset (Fin (p + q)),
        deriv (fun y ↦ cliffCoord p q (f y) s) x = cliffCoord p q (deriv f x) s := by
      intro s
      have hc : (fun y ↦ cliffCoord p q (f y) s) = (cliffCoordCLM s) ∘ f := rfl
      rw [hc, (cliffCoordCLM s).hasFDerivAt.comp_hasDerivAt x (hf_diff x).hasDerivAt |>.deriv]
      rfl
    conv_lhs => rw [← sum_cliffCoord_smul_blade p q (deriv f x)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [hcoord_deriv s, mulLeftCLM_apply, Algebra.algebraMap_eq_smul_one]
  rw [cft1D_def, hpoint, integral_finset_sum_banach Finset.univ _
      fun s _ ↦ (mulLeftCLM (blade p q s)).integrable_comp (hint_s s),
    cft1D_eq_sum_blade μ hf1 ξ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(mulLeftCLM (blade p q s)).integral_comp_comm (hint_s s), mulLeftCLM_apply, mul_assoc]
  congr 1
  have hgs : MeasureTheory.Integrable (fun y ↦ cliffCoord p q (f y) s) :=
    integrable_cliff_iff_coord.mp hf1 s
  have hgs_diff : Differentiable ℝ (fun y ↦ cliffCoord p q (f y) s) :=
    (cliffCoordCLM s).differentiable.comp hf_diff
  have hds : MeasureTheory.Integrable (deriv (fun y ↦ cliffCoord p q (f y) s)) := by
    have heq : deriv (fun y ↦ cliffCoord p q (f y) s) = fun y ↦ cliffCoord p q (deriv f y) s := by
      ext y
      have hc : (fun z ↦ cliffCoord p q (f z) s) = (cliffCoordCLM s) ∘ f := rfl
      rw [hc, (cliffCoordCLM s).hasFDerivAt.comp_hasDerivAt y (hf_diff y).hasDerivAt |>.deriv]
      rfl
    rw [heq]
    exact integrable_cliff_iff_coord.mp hfd1 s
  have hgC_diff : Differentiable ℝ (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hgs_diff
  have hderiv_ofReal :
      deriv (fun y : ℝ ↦ (cliffCoord p q (f y) s : ℂ)) =
        fun y : ℝ ↦ Complex.ofRealCLM (deriv (fun z ↦ cliffCoord p q (f z) s) y) := by
    ext y
    have hcomp : (fun z : ℝ ↦ (cliffCoord p q (f z) s : ℂ)) =
        Complex.ofRealCLM ∘ (fun z ↦ cliffCoord p q (f z) s) := rfl
    rw [hcomp, (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hgs_diff y).hasDerivAt).deriv]
  have hds_ofReal : MeasureTheory.Integrable
      (fun y : ℝ ↦ Complex.ofRealCLM (deriv (fun z ↦ cliffCoord p q (f z) s) y)) :=
    hds.ofReal
  have hf_deriv := Real.fourier_deriv hgs.ofReal hgC_diff (by rw [hderiv_ofReal]; exact hds_ofReal)
  have hval := congrFun hf_deriv (-(ξ / (2 * Real.pi)))
  rw [hderiv_ofReal] at hval
  change cft1D μ (fun y ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
      (deriv (fun z ↦ cliffCoord p q (f z) s) y)) ξ = _
  rw [cft1D_real_eq_complexLiftMu_fourier μ hds ξ]
  change (complexLiftMu μ)
      (𝓕 (fun y : ℝ ↦ Complex.ofRealCLM (deriv (fun z ↦ cliffCoord p q (f z) s) y))
        (-(ξ / (2 * Real.pi)))) = _
  rw [hval, smul_eq_mul, mul_comm,
    complexLiftMu_mul hμ, cft1D_real_eq_complexLiftMu_fourier μ hgs ξ]
  congr 1
  have hcoeff : (2 * (Real.pi : ℂ) * Complex.I * (-(ξ / (2 * Real.pi)) : ℝ)) =
      (-(ξ : ℂ)) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [hcoeff, complexLiftMu_apply, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.neg_im, Complex.ofReal_im, Complex.I_im, neg_zero, mul_one,
    sub_zero, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.neg_im, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, map_zero, zero_add,
    neg_smul]

/-- Higher-order derivative modulation formula for the 1DCFT (Eq. (22)):
`ℱ^μ(f^{(m)})(ξ) = ℱ^μ(f)(ξ) (-μ ξ)^m`. -/
theorem cft1D_iteratedDeriv {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {m : ℕ} {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf_smooth : ContDiff ℝ m f)
    (hf_int : ∀ k ≤ m, MeasureTheory.Integrable (iteratedDeriv k f)) (ξ : ℝ) :
    cft1D μ (iteratedDeriv m f) ξ = cft1D μ f ξ * (-(ξ • μ)) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_diff : Differentiable ℝ (iteratedDeriv k f) :=
      hf_smooth.differentiable_iteratedDeriv k (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    rw [iteratedDeriv_succ,
      cft1D_deriv hμ hk_diff (hf_int k (Nat.le_succ k))
        (by rw [← iteratedDeriv_succ]; exact hf_int (k + 1) le_rfl) ξ,
      ih (hf_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ k)))
        (fun j hj ↦ hf_int j (Nat.le_succ_of_le hj)),
      pow_succ, mul_assoc]

end Papers.arxiv_2305_02048

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonCommutatorT1
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne

import PaperLib.Analysis.HarmonicAnalysis.DavidJourneCorollaries

/-!
# First Calderón Commutator: Bounded $L^2(\mathbb{R})$ Extension

This module establishes the existence, uniqueness, Calderón–Zygmund operator structure, and real
$L^2$ restriction of the bounded $L^2(\mathbb{R})$ extension of the first Calderón commutator
associated to an $L$-Lipschitz profile $A : \mathbb{R} \to \mathbb{R}$, via the antisymmetric
David–Journé $T(1)$ theorem applied to `calderonCommutatorDistOp A hA`. All results are proved in
Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.existsUnique_calderonCommutatorL2`: existence and uniqueness of the
  bounded complex-linear $L^2(\mathbb{R}; \mathbb{C})$ extension matching
  `calderonCommutatorDistOp A hA`.
* `Papers.arxiv_2308_10887.calderonCommutatorL2`,
  `Papers.arxiv_2308_10887.calderonCommutatorL2_pairing`,
  `Papers.arxiv_2308_10887.eq_calderonCommutatorL2_of_pairing`: canonical bounded $L^2$ extension
  and its distributional pairing characterization.
* `Papers.arxiv_2308_10887.isCalderonZygmundOperator_calderonCommutatorL2`: Calderón–Zygmund
  operator structure for `calderonCommutatorL2 A hA` with kernel `calderonCommutatorKernel A`.
* `Papers.arxiv_2308_10887.realToComplexLp`, `Papers.arxiv_2308_10887.complexToRealLp`,
  `Papers.arxiv_2308_10887.calderonCommutatorL2_real_im_eq_zero`,
  `Papers.arxiv_2308_10887.calderonCommutatorL2Real`: real-valuedness on real $L^2$ inputs and
  real-linear $L^2(\mathbb{R}; \mathbb{R})$ restriction.
* `Papers.arxiv_2308_10887.calderonCommutatorRawL2`,
  `Papers.arxiv_2308_10887.isCalderonZygmundOperator_calderonCommutatorRawL2`: unnormalized
  $\pi$-scaled Calderón commutator on $L^2(\mathbb{R}; \mathbb{C})$ with kernel
  `calderonCommutatorRawKernel A`.

## Source correspondence

* `main.tex`: §1.4 and §4.1 (`\label{t_com}`, bounded
  $L^2(\mathbb{R})$ extension of the first Calderón commutator).
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions NNReal

namespace Papers.arxiv_2308_10887

/-! ### 1. Bounded Complex $L^2(\mathbb{R})$ Extension `calderonCommutatorL2` -/

/-- **Existence and Uniqueness of the Bounded $L^2(\mathbb{R})$ Calderón Commutator**:
for every $L$-Lipschitz function $A : \mathbb{R} \to \mathbb{R}$, there exists a unique bounded
complex-linear operator $T_2 : L^2(\mathbb{R}; \mathbb{C}) \toL[\mathbb{C}]
L^2(\mathbb{R}; \mathbb{C})$ agreeing with `calderonCommutatorDistOp A hA` in the distributional
pairing on all real test functions. -/
theorem existsUnique_calderonCommutatorL2 (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    ∃! T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x : ℝ, T₂ (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) =
          calderonCommutatorDistOp A hA φ ψ := by
  obtain ⟨T₂, hpair, _⟩ := MeasureTheory.david_journe_T1_antisymmetric
    (calderonCommutatorDistOp A hA)
    (isStandardCZKernel_calderonCommutatorKernel hA)
    (hasOffDiagonalKernelRep_calderonCommutatorDistOp A hA)
    (hasWeakBoundednessProperty_calderonCommutatorDistOp A hA)
    (hasT1InBMO_calderonCommutatorDistOp A hA)
    (calderonCommutatorDistOp_antisymm A hA)
    (calderonCommutatorKernel_antisymm A)
  refine ⟨T₂, hpair, fun S hS ↦ MeasureTheory.eq_of_distributional_pairing_eq fun φ ψ ↦ ?_⟩
  rw [MeasureTheory.lpToDistribution_apply, MeasureTheory.lpToDistribution_apply,
    hS φ ψ, hpair φ ψ]

/-- Canonical bounded complex-linear $L^2(\mathbb{R}; \mathbb{C})$ extension
$\mathcal{C}_A : L^2(\mathbb{R}; \mathbb{C}) \toL[\mathbb{C}] L^2(\mathbb{R}; \mathbb{C})$
of the first Calderón commutator associated to an $L$-Lipschitz profile $A$. -/
noncomputable def calderonCommutatorL2 (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Classical.choose (existsUnique_calderonCommutatorL2 A hA)

/-- Distributional pairing identity characterizing `calderonCommutatorL2 A hA` on test functions. -/
theorem calderonCommutatorL2_pairing (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : ℝ, calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) =
      calderonCommutatorDistOp A hA φ ψ :=
  (Classical.choose_spec (existsUnique_calderonCommutatorL2 A hA)).1 φ ψ

/-- Uniqueness characterization of `calderonCommutatorL2 A hA` among bounded complex-linear
operators on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem eq_calderonCommutatorL2_of_pairing (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    {S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hS : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x : ℝ, S (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        calderonCommutatorDistOp A hA φ ψ) :
    S = calderonCommutatorL2 A hA :=
  (Classical.choose_spec (existsUnique_calderonCommutatorL2 A hA)).2 S hS

/-- `calderonCommutatorL2 A hA` is a Calderón–Zygmund operator on $L^2(\mathbb{R}; \mathbb{C})$
associated with the standard kernel `calderonCommutatorKernel A`. -/
theorem isCalderonZygmundOperator_calderonCommutatorL2 (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    MeasureTheory.IsCalderonZygmundOperator
      ((calderonCommutatorL2 A hA).restrictScalars ℝ)
      (fun x y : ℝ ↦ calderonCommutatorKernel A x y • ContinuousLinearMap.id ℝ ℂ) := by
  obtain ⟨T₂, hpair, hCZ⟩ := MeasureTheory.david_journe_T1_antisymmetric
    (calderonCommutatorDistOp A hA)
    (isStandardCZKernel_calderonCommutatorKernel hA)
    (hasOffDiagonalKernelRep_calderonCommutatorDistOp A hA)
    (hasWeakBoundednessProperty_calderonCommutatorDistOp A hA)
    (hasT1InBMO_calderonCommutatorDistOp A hA)
    (calderonCommutatorDistOp_antisymm A hA)
    (calderonCommutatorKernel_antisymm A)
  have heq : T₂ = calderonCommutatorL2 A hA := eq_calderonCommutatorL2_of_pairing A hA hpair
  rwa [heq] at hCZ

/-! ### 2. Real $L^2(\mathbb{R}; \mathbb{R})$ Restriction `calderonCommutatorL2Real` -/

/-- Canonical real-to-complex isometric embedding $L^2(\mathbb{R}; \mathbb{R}) \toL[\mathbb{R}]
L^2(\mathbb{R}; \mathbb{C})$. -/
@[expose] noncomputable def realToComplexLp :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)

/-- Defining formula for `realToComplexLp`. -/
theorem realToComplexLp_def :
    realToComplexLp = Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) :=
  rfl

/-- Almost-everywhere pointwise formula for `realToComplexLp f`. -/
theorem coeFn_realToComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (realToComplexLp f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (f x : ℂ) := by
  rw [realToComplexLp_def]
  exact (ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM f).mono fun _ hx ↦ by
    simpa [Complex.ofRealCLM_apply] using hx

/-- Canonical real-part projection $L^2(\mathbb{R}; \mathbb{C}) \toL[\mathbb{R}]
L^2(\mathbb{R}; \mathbb{R})$. -/
@[expose] noncomputable def complexToRealLp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Complex.reCLM.compLpL 2 (volume : Measure ℝ)

/-- Defining formula for `complexToRealLp`. -/
theorem complexToRealLp_def :
    complexToRealLp = Complex.reCLM.compLpL 2 (volume : Measure ℝ) :=
  rfl

/-- Almost-everywhere pointwise formula for `complexToRealLp u`. -/
theorem coeFn_complexToRealLp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (complexToRealLp u : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ (u x).re := by
  rw [complexToRealLp_def]
  exact (ContinuousLinearMap.coeFn_compLpL Complex.reCLM u).mono fun _ hx ↦ by
    simpa [Complex.reCLM_apply] using hx

/-- Real-valuedness of `calderonCommutatorL2 A hA` on real $L^2$ inputs: for every
$f \in L^2(\mathbb{R}; \mathbb{R})$, the imaginary part of
$\mathcal{C}_A(f_\mathbb{C})(x)$ vanishes for almost every $x \in \mathbb{R}$. -/
theorem calderonCommutatorL2_real_im_eq_zero (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, (calderonCommutatorL2 A hA (realToComplexLp f) x).im = 0 := by
  let conjCLM : ℂ →L⋆[ℂ] ℂ :=
    { toFun := starRingEnd ℂ
      map_add' := map_add _
      map_smul' c x := by simp
      cont := Complex.continuous_conj }
  let J : Lp ℂ 2 (volume : Measure ℝ) →SL[starRingEnd ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    conjCLM.compLpL 2 (volume : Measure ℝ)
  have hJ_ae : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      (J u : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ starRingEnd ℂ (u x) := fun u ↦
    (ContinuousLinearMap.coeFn_compLpL conjCLM u).mono fun x hx ↦ by simpa [conjCLM] using hx
  let S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun u := J (calderonCommutatorL2 A hA (J u))
      map_add' u v := by simp [map_add]
      map_smul' c u := by simp [map_smulₛₗ]
      cont := J.continuous.comp ((calderonCommutatorL2 A hA).continuous.comp J.continuous) }
  have hS_eq : S = calderonCommutatorL2 A hA := by
    refine eq_calderonCommutatorL2_of_pairing A hA fun φ ψ ↦ ?_
    have hJ_φ : J (MeasureTheory.testFunctionToLpComplex φ) =
        MeasureTheory.testFunctionToLpComplex φ := by
      apply Lp.ext
      filter_upwards [hJ_ae (MeasureTheory.testFunctionToLpComplex φ),
        MeasureTheory.coeFn_testFunctionToLpComplex φ] with x h1 h2
      rw [h1, h2, Complex.conj_ofReal]
    have hpair_real :
        starRingEnd ℂ (calderonCommutatorDistOp A hA φ ψ) =
          calderonCommutatorDistOp A hA φ ψ := by
      rw [calderonCommutatorDistOp_apply]
      let dφ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
      let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
      have hint : Integrable (fun x : ℝ ↦ A x *
          (φ x * hilbertSmoothApply dψ x - hilbertSmoothApply dφ x * ψ x)) volume :=
        (hA.continuous.mul ((φ.continuous.mul (continuous_hilbertSmoothApply dψ)).sub
          ((continuous_hilbertSmoothApply dφ).mul ψ.continuous))).integrable_of_hasCompactSupport
          ((φ.hasCompactSupport.mul_right.sub ψ.hasCompactSupport.mul_left).mul_left)
      have hclm := Complex.ofRealCLM.integral_comp_comm hint
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_sub] at hclm
      dsimp only [dφ, dψ] at hclm
      have hreal : ∫ x : ℝ, (A x : ℂ) *
          ((φ x : ℂ) * (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) x : ℂ) -
            (hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x : ℂ) * (ψ x : ℂ)) =
          ((∫ x : ℝ, A x *
            (φ x * hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) x -
              hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x * ψ x) : ℝ) : ℂ) :=
        hclm
      rw [hreal, Complex.conj_ofReal]
    have hS_int : ∫ x : ℝ, S (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        starRingEnd ℂ (∫ x : ℝ,
          calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ)) := by
      change ∫ x : ℝ,
        J (calderonCommutatorL2 A hA (J (MeasureTheory.testFunctionToLpComplex φ))) x *
          (ψ x : ℂ) = _
      rw [hJ_φ, ← MeasureTheory.inner_testFunctionToLpComplex,
        ← MeasureTheory.inner_testFunctionToLpComplex, L2.inner_def, L2.inner_def,
        ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [MeasureTheory.coeFn_testFunctionToLpComplex ψ,
        hJ_ae (calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex φ))] with x h1 h2
      rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2]
      simp [mul_comm]
    rw [hS_int, calderonCommutatorL2_pairing, hpair_real]
  have hJf : J (realToComplexLp f) = realToComplexLp f := by
    apply Lp.ext
    filter_upwards [hJ_ae (realToComplexLp f), coeFn_realToComplexLp f] with x h1 h2
    rw [h1, h2, Complex.conj_ofReal]
  have hcomm : J (calderonCommutatorL2 A hA (realToComplexLp f)) =
      calderonCommutatorL2 A hA (realToComplexLp f) := by
    have h1 := DFunLike.congr_fun hS_eq (realToComplexLp f)
    dsimp [S] at h1
    rwa [hJf] at h1
  filter_upwards [Lp.ext_iff.mp hcomm,
    hJ_ae (calderonCommutatorL2 A hA (realToComplexLp f))] with x h1 h2
  rw [h2] at h1
  have him := congrArg Complex.im h1
  simp only [Complex.conj_im] at him
  linarith

/-- Real-valued bounded linear first Calderón commutator
$\mathcal{C}_A^{\mathbb{R}} : L^2(\mathbb{R}; \mathbb{R}) \toL[\mathbb{R}]
L^2(\mathbb{R}; \mathbb{R})$. -/
@[expose] noncomputable def calderonCommutatorL2Real (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  complexToRealLp.comp ((calderonCommutatorL2 A hA).restrictScalars ℝ |>.comp realToComplexLp)

/-- Defining formula for `calderonCommutatorL2Real`. -/
theorem calderonCommutatorL2Real_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonCommutatorL2Real A hA =
      complexToRealLp.comp
        ((calderonCommutatorL2 A hA).restrictScalars ℝ |>.comp realToComplexLp) :=
  rfl

/-- Evaluation formula for `calderonCommutatorL2Real`. -/
@[simp, grind =]
theorem calderonCommutatorL2Real_apply (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    calderonCommutatorL2Real A hA f =
      complexToRealLp (calderonCommutatorL2 A hA (realToComplexLp f)) :=
  rfl

/-- Almost-everywhere pointwise formula for `calderonCommutatorL2Real A hA f`. -/
theorem coeFn_calderonCommutatorL2Real (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (calderonCommutatorL2Real A hA f : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (calderonCommutatorL2 A hA (realToComplexLp f) x).re := by
  rw [calderonCommutatorL2Real_apply]
  exact coeFn_complexToRealLp _

/-- Almost-everywhere agreement of `realToComplexLp (calderonCommutatorL2Real A hA f)` with
`calderonCommutatorL2 A hA (realToComplexLp f)`. -/
theorem coeFn_realToComplexLp_calderonCommutatorL2Real (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (realToComplexLp (calderonCommutatorL2Real A hA f) : ℝ → ℂ) =ᵐ[volume]
      (calderonCommutatorL2 A hA (realToComplexLp f) : ℝ → ℂ) := by
  filter_upwards [coeFn_realToComplexLp (calderonCommutatorL2Real A hA f),
    coeFn_calderonCommutatorL2Real A hA f,
    calderonCommutatorL2_real_im_eq_zero A hA f] with x h1 h2 him
  rw [h1, h2]
  exact Complex.ext rfl (by simp [him])

/-! ### 3. Unnormalized $L^2(\mathbb{R})$ Extension `calderonCommutatorRawL2` -/

/-- Unnormalized (raw) bounded $L^2(\mathbb{R}; \mathbb{C})$ Calderón commutator
$\pi \cdot \mathcal{C}_A$ associated to the raw kernel $(A(x) - A(y)) / (x - y)^2$. -/
@[expose] noncomputable def calderonCommutatorRawL2 (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Real.pi : ℂ) • calderonCommutatorL2 A hA

/-- Defining formula for `calderonCommutatorRawL2`. -/
theorem calderonCommutatorRawL2_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonCommutatorRawL2 A hA = (Real.pi : ℂ) • calderonCommutatorL2 A hA :=
  rfl

/-- Evaluation formula for `calderonCommutatorRawL2`. -/
@[simp, grind =]
theorem calderonCommutatorRawL2_apply (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    calderonCommutatorRawL2 A hA u = (Real.pi : ℂ) • calderonCommutatorL2 A hA u :=
  rfl

/-- `calderonCommutatorRawL2 A hA` is a Calderón–Zygmund operator on $L^2(\mathbb{R}; \mathbb{C})$
associated with the raw kernel `calderonCommutatorRawKernel A`. -/
theorem isCalderonZygmundOperator_calderonCommutatorRawL2 (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    MeasureTheory.IsCalderonZygmundOperator
      ((calderonCommutatorRawL2 A hA).restrictScalars ℝ)
      (fun x y : ℝ ↦ calderonCommutatorRawKernel A x y • ContinuousLinearMap.id ℝ ℂ) := by
  rcases isCalderonZygmundOperator_calderonCommutatorL2 A hA with ⟨⟨_, _, _, _⟩, hrep, hrep_adj⟩
  have hraw_eq : (calderonCommutatorRawL2 A hA).restrictScalars ℝ =
      Real.pi • (calderonCommutatorL2 A hA).restrictScalars ℝ := by
    ext f : 1
    apply Lp.ext
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
      calderonCommutatorRawL2_apply]
    filter_upwards [Lp.coeFn_smul (Real.pi : ℂ) (calderonCommutatorL2 A hA f),
      Lp.coeFn_smul Real.pi (calderonCommutatorL2 A hA f)] with x h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hraw_eq]
  refine ⟨⟨_, _, _, (isStandardCZKernel_calderonCommutatorRawKernel hA).smul_id⟩,
    fun f s hs hf ↦ ?_, fun f s hs hf ↦ ?_⟩
  · filter_upwards [hrep f s hs hf,
      Lp.coeFn_smul Real.pi ((calderonCommutatorL2 A hA).restrictScalars ℝ f)] with x hx hsm hxs
    rw [smul_apply, hsm, Pi.smul_apply, hx hxs, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [calderonCommutatorRawKernel_eq_pi_mul]
    simp [Complex.real_smul, mul_assoc]
  · rw [map_smul]
    filter_upwards [hrep_adj f s hs hf,
      Lp.coeFn_smul Real.pi
        (ContinuousLinearMap.adjoint ((calderonCommutatorL2 A hA).restrictScalars ℝ) f)]
      with x hx hsm hxs
    rw [smul_apply, hsm, Pi.smul_apply, hx hxs, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hker_pt : calderonCommutatorRawKernel A y x • ContinuousLinearMap.id ℝ ℂ =
        Real.pi • (calderonCommutatorKernel A y x • ContinuousLinearMap.id ℝ ℂ) := by
      ext z
      rw [calderonCommutatorRawKernel_eq_pi_mul]
      simp [Complex.real_smul, mul_assoc]
    have hadj_pi : ContinuousLinearMap.adjoint
        (calderonCommutatorRawKernel A y x • ContinuousLinearMap.id ℝ ℂ) =
        Real.pi • ContinuousLinearMap.adjoint
          (calderonCommutatorKernel A y x • ContinuousLinearMap.id ℝ ℂ) := by
      rw [hker_pt]
      exact ContinuousLinearMap.adjoint.map_smul Real.pi
        (calderonCommutatorKernel A y x • ContinuousLinearMap.id ℝ ℂ)
    rw [hadj_pi, smul_apply]

end Papers.arxiv_2308_10887

end

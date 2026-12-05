module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Papers.arxiv_2312_14855.ForestResummation
public import Papers.arxiv_2312_14855.SystemDefs

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Finite-Volume Thermodynamic Bethe Ansatz, Tree Bounds, and Saddle-Point Identities

Formalizes finite-volume TBA (`arXiv:2312.14855v1`), Lambert-$W_0$ tree bounds, source-discrepancy
counterexamples, and Appendix B identities under standard Lean axioms.

## Main declarations

- `gaudinMatrix_eq_one_add_outLapMatrix`, `tracerLDAPartitionFunction_eq_expENN_tsum`,
  `exists_lambert_bound_of_lt_one`, `finiteVolPseudoEnergy_eq_tba`,
  `finiteVolFreeEnergy_eq_tba`, `iSup_abs_finiteVolFreeEnergy_le`
- `fLsummary_missing_twoPi_counterexample`, `theoTBA_bound_A_div_one_sub_A_counterexample`
- `meanFieldY`, `isContDiffDiffeomorph_meanFieldY`, `occupationFun`,
  `eulerLagrange_iff_occupationFun_lda`

## Source correspondence

- `main.tex`, Section 2.4 (`\eqref{fLsummary}`–`\eqref{eq:boundCE}`),
  Section 3 (`\ref{defiTBAfinite}`–`\eqref{eq:limkappa}`), Section 5.3 (`\ref{theoTBA}`), and
  Appendix B (lines 1597–1647).

## Formalization notes

- `\eqref{fLsummary}` (`arXiv:2312.14855v1`, lines 418–420) omits $(2\pi)^{-N}$ relative to
  `\eqref{ggemostgeneral}` (`-1 \ne -(2\pi)^{-1}`).
- `Theorem \ref{theoTBA}` (`main.tex`, line 1174) and `\eqref{eq:Cboundspecial}` (line 1290)
  write $A/(1-A)$ instead of $(1-A)^{-1}$, failing for $0 < A < 1/2$.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set SimpleGraph
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Gaudin Jacobian and Grand-Canonical Forest Resummation -/

/-- Rescaled single-particle Boltzmann weight $w_L(x, \theta) = e^{-\beta(x/L, \theta)}$. -/
def boltzmannWeight (β : ℝ × ℝ → EReal) (L : ℝ) (p : PhasePt) : ℝ≥0∞ :=
  EReal.exp (-β (p.1 / L, p.2))
@[simp] lemma boltzmannWeight_apply (β : ℝ × ℝ → EReal) (L : ℝ) (p : PhasePt) :
    boltzmannWeight β L p = EReal.exp (-β (p.1 / L, p.2)) := by rfl
/-- Real two-body mixed-derivative edge kernel $\psi_{x\theta}(x - x', \theta - \theta')$. -/
def betheEdgeKernelR (P : BethePotential) (p q : PhasePt) : ℝ :=
  mixedDeriv P (p.1 - q.1) (p.2 - q.2)
@[simp] lemma betheEdgeKernelR_apply (P : BethePotential) (p q : PhasePt) :
    betheEdgeKernelR P p q = mixedDeriv P (p.1 - q.1) (p.2 - q.2) := by rfl
/-- Extended-nonnegative two-body edge kernel $\psi_{x\theta}(x - x', \theta - \theta')$. -/
def betheEdgeKernel (P : BethePotential) (p q : PhasePt) : ℝ≥0∞ :=
  ENNReal.ofReal (betheEdgeKernelR P p q)
@[simp] lemma betheEdgeKernel_apply (P : BethePotential) (p q : PhasePt) :
    betheEdgeKernel P p q = ENNReal.ofReal (mixedDeriv P (p.1 - q.1) (p.2 - q.2)) := by rfl
/-- Symmetry of the real two-body mixed-derivative edge kernel. -/
theorem betheEdgeKernelR_symm (P : BethePotential) (p q : PhasePt) :
    betheEdgeKernelR P p q = betheEdgeKernelR P q p := by
  simpa [betheEdgeKernelR, neg_sub] using (mixedDeriv_neg P (p.1 - q.1) (p.2 - q.2)).symm
/-- Non-negativity of the real two-body mixed-derivative edge kernel. -/
theorem betheEdgeKernelR_nonneg (P : BethePotential) (p q : PhasePt) :
    0 ≤ betheEdgeKernelR P p q := mixedDeriv_nonneg P (p.1 - q.1) (p.2 - q.2)
/-- Symmetry of the `ℝ≥0∞`-valued two-body edge kernel. -/
theorem betheEdgeKernel_symm (P : BethePotential) (p q : PhasePt) :
    betheEdgeKernel P p q = betheEdgeKernel P q p :=
  congrArg ENNReal.ofReal (betheEdgeKernelR_symm P p q)
/-- Joint measurability of the real two-body mixed-derivative edge kernel. -/
theorem measurable_uncurry_betheEdgeKernelR (P : BethePotential) :
    Measurable (Function.uncurry (betheEdgeKernelR P)) := ((continuous_mixedDeriv P).comp
  (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))).measurable
/-- Joint measurability of the `ℝ≥0∞`-valued two-body edge kernel. -/
theorem measurable_uncurry_betheEdgeKernel (P : BethePotential) :
    Measurable (Function.uncurry (betheEdgeKernel P)) :=
  ENNReal.measurable_ofReal.comp (measurable_uncurry_betheEdgeKernelR P)
/-- Measurability of the rescaled Boltzmann weight $w_L$. -/
theorem measurable_boltzmannWeight {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (L : ℝ) : Measurable (boltzmannWeight β L) :=
  hβ.comp ((continuous_fst.div_const L).prodMk continuous_snd).measurable
/-- Decomposition of the Gaudin matrix as the identity plus an outgoing Laplacian matrix. -/
theorem gaudinMatrix_eq_one_add_outLapMatrix {N : ℕ} (P : BethePotential) (x θ : V N) :
    gaudinMatrix P x θ =
      1 + outLapMatrix (Matrix.of fun i j ↦ mixedDeriv P (x i - x j) (θ i - θ j)) := by
  ext i j; by_cases hij : i = j <;> simp [gaudinMatrix_apply, outLapMatrix_apply_same, hij]
/-- Map sending $(\mathbf{x}, \boldsymbol{\theta})$ to $(\mathbf{x}, \mathrm{cbaP})$. -/
def coordToPhase {N : ℕ} (P : BethePotential) (u : V N × V N) : V N × V N := (u.1, cbaP P u.1 u.2)
@[simp] lemma coordToPhase_apply {N : ℕ} (P : BethePotential) (u : V N × V N) :
    coordToPhase P u = (u.1, cbaP P u.1 u.2) := by rfl
private def prodEquivSumPi (N : ℕ) : (V N × V N) ≃ₗ[ℝ] (Fin N ⊕ Fin N → ℝ) where
  toFun z := Sum.elim (WithLp.ofLp z.1) (WithLp.ofLp z.2)
  invFun f := (WithLp.toLp 2 (f ∘ Sum.inl), WithLp.toLp 2 (f ∘ Sum.inr))
  left_inv z := (by ext i <;> rfl); right_inv f := (by ext (i | i) <;> rfl)
  map_add' _ _ := (by ext (i | i) <;> rfl); map_smul' _ _ := (by ext (i | i) <;> rfl)
private lemma hasFDerivAt_coordToPhase {N : ℕ} (P : BethePotential) (x θ : V N) :
    HasFDerivAt (coordToPhase (N := N) P) ((ContinuousLinearMap.fst ℝ (V N) (V N)).prod
      ((fderiv ℝ (fun x' ↦ cbaP P x' θ) x).comp (ContinuousLinearMap.fst ℝ (V N) (V N)) +
        (gaudinLin P x θ).comp (ContinuousLinearMap.snd ℝ (V N) (V N)))) (x, θ) := by
  have hdiff : DifferentiableAt ℝ (fun p : V N × V N ↦ cbaP P p.1 p.2) (x, θ) :=
    ((contDiff_cbaP P).differentiable one_ne_zero) (x, θ)
  refine (hasFDerivAt_fst.prodMk hdiff.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext rfl ?_)
  simp [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hdiff, fderiv_cbaP_right]
/-- Jacobian determinant of `coordToPhase` equals the Gaudin determinant. -/
theorem det_fderiv_coordToPhase_eq_det_gaudinMatrix {N : ℕ} (P : BethePotential) (x θ : V N) :
    (fderiv ℝ (coordToPhase (N := N) P) (x, θ)).det = (gaudinMatrix P x θ).det := by
  rw [(hasFDerivAt_coordToPhase P x θ).fderiv]
  set A : V N →L[ℝ] V N := fderiv ℝ (fun x' ↦ cbaP P x' θ) x
  set L_prod : V N × V N →L[ℝ] V N × V N := (ContinuousLinearMap.fst ℝ (V N) (V N)).prod
    (A.comp (ContinuousLinearMap.fst ℝ (V N) (V N)) +
      (gaudinLin P x θ).comp (ContinuousLinearMap.snd ℝ (V N) (V N)))
  let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ A (EuclideanSpace.single j 1) i
  let M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := Matrix.fromBlocks 1 0 C (gaudinMatrix P x θ)
  let e := prodEquivSumPi N
  have hconj : (e : (V N × V N) →ₗ[ℝ] (Fin N ⊕ Fin N → ℝ)) ∘ₗ (L_prod : V N × V N →ₗ[ℝ] V N × V N)
      ∘ₗ (e.symm : (Fin N ⊕ Fin N → ℝ) →ₗ[ℝ] (V N × V N)) = Matrix.toLin' M := by
    refine LinearMap.ext fun f ↦ funext fun s ↦ ?_; cases s with
    | inl i => simp [e, prodEquivSumPi, L_prod, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply]
    | inr i =>
      let v₁ : V N := WithLp.toLp 2 (f ∘ Sum.inl); let v₂ : V N := WithLp.toLp 2 (f ∘ Sum.inr)
      have hv₁ : v₁ = ∑ j : Fin N, f (Sum.inl j) • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [v₁, Pi.single_apply]
      have hAv₁ : A v₁ i = ∑ j : Fin N, C i j * f (Sum.inl j) := by
        change (EuclideanSpace.proj i) (A v₁) = _; rw [hv₁, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, map_smul]; simp [C, smul_eq_mul, mul_comm]
      have hBv₂ : gaudinLin P x θ v₂ i = ∑ j : Fin N, gaudinMatrix P x θ i j * f (Sum.inr j) := by
        rw [gaudinLin_def]; rfl
      change A v₁ i + gaudinLin P x θ v₂ i = (Matrix.toLin' M f) (Sum.inr i); rw [hAv₁, hBv₂]
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change LinearMap.det (L_prod : V N × V N →ₗ[ℝ] V N × V N) = _
  rw [← LinearMap.det_conj (L_prod : V N × V N →ₗ[ℝ] V N × V N) e, hconj, LinearMap.det_toLin',
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
/-- Change of variables from $(\mathbf{x}, \mathbf{p})$ to $(\mathbf{x}, \boldsymbol{\theta})$ in
the $N$-particle grand-canonical integral. -/
theorem lintegral_asymptoticTheta_eq_lintegral_gaudinMatrix {N : ℕ} (P : BethePotential)
    (β : ℝ × ℝ → EReal) (L : ℝ) :
    (∫⁻ z : V N × V N, ∏ i : Fin N, EReal.exp (-β (z.1 i / L, asymptoticTheta P z i))) =
      ∫⁻ u : V N × V N, (∏ i : Fin N, EReal.exp (-β (u.1 i / L, u.2 i))) *
        ENNReal.ofReal ((gaudinMatrix P u.1 u.2).det) := by
  let g : V N × V N → ℝ≥0∞ :=
    fun z ↦ ∏ i : Fin N, EReal.exp (-β (z.1 i / L, asymptoticTheta P z i))
  have hinj : InjOn (coordToPhase (N := N) P) univ := by
    rintro ⟨x₁, θ₁⟩ _ ⟨x₂, θ₂⟩ _ h; obtain ⟨hx, hp⟩ := Prod.mk.inj h
    subst hx; exact Prod.ext rfl (by simpa using congrArg (thetaOfXPDiffeo P x₁) hp)
  have hsurj : coordToPhase (N := N) P '' univ = univ := by
    ext ⟨x, p⟩; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨(x, asymptoticTheta P (x, p)), Prod.ext rfl (cbaP_asymptoticTheta P (x, p))⟩
  have hf' : ∀ u ∈ (univ : Set (V N × V N)), HasFDerivWithinAt (coordToPhase (N := N) P)
      (fderiv ℝ (coordToPhase (N := N) P) u) univ u := fun u _ ↦ by
    have hd := hasFDerivAt_coordToPhase P u.1 u.2; rw [hd.fderiv]; exact hd.hasFDerivWithinAt
  have hhaar : (volume : Measure (V N × V N)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) MeasurableSet.univ hf' hinj g
  rw [hsurj] at hjac; simp only [Measure.restrict_univ] at hjac; rw [hjac]
  refine lintegral_congr fun ⟨x, θ⟩ ↦ ?_; have hdet_pos : 0 ≤ (gaudinMatrix P x θ).det :=
    zero_le_one.trans (one_le_det_gaudinMatrix P x θ)
  have hθ : asymptoticTheta P (x, cbaP P x θ) = θ := by
    rw [asymptoticTheta_apply, thetaOfXPDiffeo_cbaP]
  rw [det_fderiv_coordToPhase_eq_det_gaudinMatrix P x θ, abs_of_nonneg hdet_pos, mul_comm]
  simp [g, hθ]
private def phaseVecMeasurableEquiv (N : ℕ) : (V N × V N) ≃ᵐ (Fin N → PhasePt) :=
  (((MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm).prodCongr
    ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm
private lemma measurePreserving_phaseVecMeasurableEquiv (N : ℕ) :
    MeasurePreserving (phaseVecMeasurableEquiv N) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm.comp
    (MeasurePreserving.prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N))
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)))
private lemma inv_ofReal_twoPi_eq_invTwoPi : (ENNReal.ofReal (2 * Real.pi))⁻¹ = invTwoPi := by
  rw [invTwoPi_def, one_div, ENNReal.ofReal_inv_of_pos (mul_pos two_pos Real.pi_pos)]
/-- Grand-canonical forest resummation of `tracerLDAPartitionFunction` via canonical trees. -/
theorem tracerLDAPartitionFunction_eq_expENN_tsum (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (L : ℝ) :
    tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β L =
      expENN (∑' τ : {τ : CanonTree // τ.IsCanon}, treeTotalValue (boltzmannWeight β L)
        (betheEdgeKernel P) (betheEdgeKernel_symm P) τ.1) := by
  rw [tracerLDAPartitionFunction_def, ← partitionSeries_eq_exp_tsum (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)]
  refine tsum_congr fun N ↦ ?_
  rw [inv_ofReal_twoPi_eq_invTwoPi, lintegral_asymptoticTheta_eq_lintegral_gaudinMatrix P β L]
  have hmp := measurePreserving_phaseVecMeasurableEquiv N
  have hbridge : (∫⁻ u : V N × V N, (∏ i : Fin N, EReal.exp (-β (u.1 i / L, u.2 i))) *
      ENNReal.ofReal ((gaudinMatrix P u.1 u.2).det)) =
      ∫⁻ p : Fin N → PhasePt, (∏ i : Fin N, boltzmannWeight β L (p i)) *
        ENNReal.ofReal ((1 + outLapMatrix (Matrix.of fun i j ↦
          betheEdgeKernelR P (p i) (p j))).det) := by
    rw [← hmp.lintegral_comp_emb (phaseVecMeasurableEquiv N).measurableEmbedding]
    exact lintegral_congr fun u ↦ by rw [gaudinMatrix_eq_one_add_outLapMatrix P u.1 u.2]; rfl
  rw [hbridge, multiParticle_det_integral_eq_sum_forestCounts (betheEdgeKernelR_symm P)
    (betheEdgeKernelR_nonneg P) (measurable_boltzmannWeight hβ L)
    (measurable_uncurry_betheEdgeKernelR P) N]
  exact (multiParticle_integral_eq_sum_forestCounts (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P) N).symm
/-- Grand-canonical resummation of `tracerLDAPartitionFunction` via `treeGeneratingFun`. -/
theorem tracerLDAPartitionFunction_eq_expENN_lintegral_treeGeneratingFun (P : BethePotential)
    {β : ℝ × ℝ → EReal} (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (L : ℝ) :
    tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β L =
      expENN (invTwoPi * ∫⁻ p : PhasePt, treeGeneratingFun (boltzmannWeight β L)
        (betheEdgeKernel P) (betheEdgeKernel_symm P) p) := by
  have _ : Countable CanonTree := countable_canonTree
  rw [tracerLDAPartitionFunction_eq_expENN_tsum P hβ L]; congr 1
  simp_rw [treeTotalValue_eq_integral_treeRootedValue (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)]
  have hm : ∀ τ : {τ : CanonTree // τ.IsCanon},
      AEMeasurable (fun p₀ : PhasePt ↦ boltzmannWeight β L p₀ *
        treeRootedValue (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) τ.1 p₀)
        volume := fun τ ↦ ((measurable_boltzmannWeight hβ L).mul
    (measurable_treeRootedValue (betheEdgeKernel_symm P) (measurable_boltzmannWeight hβ L)
      (measurable_uncurry_betheEdgeKernel P) τ.1)).aemeasurable
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum hm]; congr 1
  exact lintegral_congr fun p ↦ by rw [ENNReal.tsum_mul_left, treeGeneratingFun_def]

/-! ### 2. Tree-Integral Bounds, Lambert-$W_0$ Bound, and Finite-Volume TBA Equations -/

/-- Total two-body scattering shift $\varphi_{\mathrm{tot}} = \int_{\mathbb{R}} \varphi(\theta)\,
\mathrm{d}\theta$. -/
def totalScatteringShift (P : BethePotential) : ℝ := ∫ θ : ℝ, scatteringShift P θ
@[simp] lemma totalScatteringShift_apply (P : BethePotential) :
    totalScatteringShift P = ∫ θ : ℝ, scatteringShift P θ := by rfl
/-- Non-negativity of the total two-body scattering shift. -/
theorem totalScatteringShift_nonneg (P : BethePotential) : 0 ≤ totalScatteringShift P :=
  integral_nonneg fun θ ↦ scatteringShift_nonneg P θ
/-- Phase-space integral $\int_{\mathbb{R}^2} e^{-\beta(q)}\, \mathrm{d}q$ in `ℝ≥0∞`. -/
def boltzmannLIntegral (β : ℝ × ℝ → EReal) : ℝ≥0∞ := ∫⁻ q : ℝ × ℝ, EReal.exp (-β q)
@[simp] lemma boltzmannLIntegral_apply (β : ℝ × ℝ → EReal) :
    boltzmannLIntegral β = ∫⁻ q : ℝ × ℝ, EReal.exp (-β q) := by rfl
/-- Pointwise supremum $\sup_{q \in \mathbb{R}^2} e^{-\beta(q)}$ in `ℝ≥0∞`. -/
def boltzmannSup (β : ℝ × ℝ → EReal) : ℝ≥0∞ := ⨆ q : ℝ × ℝ, EReal.exp (-β q)
@[simp] lemma boltzmannSup_apply (β : ℝ × ℝ → EReal) :
    boltzmannSup β = ⨆ q : ℝ × ℝ, EReal.exp (-β q) := by rfl
/-- Tree-expansion coupling $A = e (\sup e^{-\beta}) \varphi_{\mathrm{tot}} / (2\pi)$. -/
def tbaCoupling (P : BethePotential) (β : ℝ × ℝ → EReal) : ℝ :=
  Real.exp 1 * (boltzmannSup β).toReal * totalScatteringShift P / (2 * Real.pi)
lemma tbaCoupling_def (P : BethePotential) (β : ℝ × ℝ → EReal) : tbaCoupling P β =
    Real.exp 1 * (boltzmannSup β).toReal * totalScatteringShift P / (2 * Real.pi) := by rfl
/-- Non-negativity of `tbaCoupling`. -/
theorem tbaCoupling_nonneg (P : BethePotential) (β : ℝ × ℝ → EReal) : 0 ≤ tbaCoupling P β := by
  rw [tbaCoupling_def]; have := totalScatteringShift_nonneg P; positivity
private abbrev bTreeVal (P : BethePotential) (β : ℝ × ℝ → EReal) (L : ℝ) :=
  treeRootedValue (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
private lemma expENN_ofReal {x : ℝ} (hx : 0 ≤ x) :
    expENN (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp x) := by
  let B0 : Set PhasePt := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let w0 : PhasePt → ℝ≥0∞ := B0.indicator fun _ ↦ ENNReal.ofReal (2 * Real.pi * x)
  let κ0 : PhasePt → PhasePt → ℝ≥0∞ := fun _ _ ↦ ENNReal.ofReal 0
  have hκ0 : ∀ p q, κ0 p q = κ0 q p := fun _ _ ↦ rfl
  have hm0 : MeasurableSet B0 := measurableSet_Icc.prod measurableSet_Icc
  have hw0 : Measurable w0 := measurable_const.indicator hm0
  have hκ0m : Measurable (Function.uncurry κ0) := measurable_const
  have hvol : volume B0 = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one]
  have hw0_int : (∫⁻ p : PhasePt, w0 p) = ENNReal.ofReal (2 * Real.pi * x) := by
    rw [lintegral_indicator hm0, lintegral_const, Measure.restrict_apply_univ, hvol, mul_one]
  have htot0 : ∀ τ : {τ : CanonTree // τ.IsCanon},
      treeTotalValue w0 κ0 hκ0 τ.1 = if τ.1 = CanonTree.node [] then ENNReal.ofReal x else 0 := by
    intro ⟨τ, hcan⟩; cases τ with | node cs =>
    rw [treeTotalValue_eq_integral_treeRootedValue hκ0 hw0 hκ0m]; cases cs with
    | nil =>
      have hroot : ∀ p, treeRootedValue w0 κ0 hκ0 (CanonTree.node []) p = 1 := fun p ↦ by
        rw [treeRootedValue_node hκ0 hw0 hκ0m hcan p]; simp
      simp_rw [hroot, mul_one, hw0_int, invTwoPi_def, one_div]
      rw [← ENNReal.ofReal_mul (by positivity),
        show (2 * Real.pi)⁻¹ * (2 * Real.pi * x) = x by field_simp [Real.pi_pos.ne']]; simp
    | cons c cs' =>
      have hroot : ∀ p, treeRootedValue w0 κ0 hκ0 (CanonTree.node (c :: cs')) p = 0 := fun p ↦ by
        rw [treeRootedValue_node hκ0 hw0 hκ0m hcan p]; simp [κ0]
      simp [hroot]
  have hts : (∑' τ : {τ : CanonTree // τ.IsCanon}, treeTotalValue w0 κ0 hκ0 τ.1) =
      ENNReal.ofReal x := by
    have hcan0 : (CanonTree.node []).IsCanon := CanonTree.isCanon_node.mpr (by simp)
    rw [tsum_congr htot0, tsum_eq_single ⟨CanonTree.node [], hcan0⟩]; · simp
    · rintro ⟨τ, _⟩ hne; simp [show τ ≠ CanonTree.node [] from fun h ↦ hne (Subtype.ext h)]
  have hps := (partitionSeries_eq_exp_tsum hκ0 hw0 hκ0m).symm; rw [hts] at hps; rw [hps]
  have heq : Real.exp x = ∑' N : ℕ, ((N.factorial : ℝ)⁻¹ * x ^ N) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; exact tsum_congr fun _ ↦ by ring
  rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial x)]
  refine tsum_congr fun N ↦ ?_
  have hdet := multiParticle_det_integral_eq_sum_forestCounts (w := w0) (κ_R := fun _ _ ↦ (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl) hw0 measurable_const N
  have hint := multiParticle_integral_eq_sum_forestCounts hκ0 hw0 hκ0m N
  have hdet1 : (1 + outLapMatrix (Matrix.of fun (_ _ : Fin N) ↦ (0 : ℝ))).det = 1 := by
    have h0 : outLapMatrix (Matrix.of fun (_ _ : Fin N) ↦ (0 : ℝ)) = 0 := by
      ext i j; by_cases h : i = j <;> simp [h, outLapMatrix_apply_same]
    rw [h0, add_zero, Matrix.det_one]
  change _ = ∑ n ∈ forestCounts N, ∏ τ ∈ n.support,
    (((n τ).factorial : ℝ≥0∞)⁻¹) * (treeTotalValue w0 κ0 hκ0 τ) ^ (n τ) at hdet
  rw [← hint] at hdet; rw [← hdet]; have hprod : (∫⁻ p : Fin N → PhasePt,
      (∏ i : Fin N, w0 (p i)) * ENNReal.ofReal ((1 + outLapMatrix
        (Matrix.of fun (_ _ : Fin N) ↦ (0 : ℝ))).det)) =
      ENNReal.ofReal ((2 * Real.pi * x) ^ N) := by
    simp_rw [hdet1, ENNReal.ofReal_one, mul_one]
    have hl : (∫⁻ p : Fin N → PhasePt, ∏ i : Fin N, w0 (p i)) =
        ∏ _i : Fin N, ∫⁻ q : PhasePt, w0 q := by
      change (∫⁻ p : Fin N → PhasePt, ∏ i : Fin N, w0 (p i) ∂(Measure.pi fun _ ↦ volume)) = _
      exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ volume) fun _ ↦ hw0
    rw [hl]; simp_rw [hw0_int]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity)]
  rw [hprod, invTwoPi_def, one_div, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_assoc, ← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
private lemma lintegral_betheEdgeKernel_eq (P : BethePotential)
    (hφ : Integrable (scatteringShift P)) (p : PhasePt) :
    (∫⁻ q : PhasePt, betheEdgeKernel P p q) = ENNReal.ofReal (totalScatteringShift P) := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hsub : (fun q : ℝ × ℝ ↦ betheEdgeKernel P p q) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (mixedDeriv P (p - q).1 (p - q).2) := funext fun _ ↦ rfl
  change (∫⁻ q : ℝ × ℝ, betheEdgeKernel P p q) = _
  rw [hsub, MeasureTheory.lintegral_sub_left_eq_self
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (mixedDeriv P z.1 z.2)) p, Measure.volume_eq_prod,
    lintegral_prod_symm (fun z : ℝ × ℝ ↦ ENNReal.ofReal (mixedDeriv P z.1 z.2))
      (ENNReal.measurable_ofReal.comp (continuous_mixedDeriv P).measurable).aemeasurable]
  have hinner : ∀ θ : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (mixedDeriv P x θ)) =
      ENNReal.ofReal (scatteringShift P θ) := fun θ ↦ by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrable_mixedDeriv P θ)
      (Eventually.of_forall fun x ↦ mixedDeriv_nonneg P x θ), ← scatteringShift_eq_integral P θ]
  simp_rw [hinner]; rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ
    (Eventually.of_forall fun θ ↦ scatteringShift_nonneg P θ), totalScatteringShift_apply]
/-- Single-edge phase-space convolution bound against `boltzmannWeight`. -/
theorem lintegral_boltzmannWeight_mul_betheEdgeKernel_le (P : BethePotential)
    {β : ℝ × ℝ → EReal} (hφ : Integrable (scatteringShift P)) (hsup : boltzmannSup β < ⊤)
    (L : ℝ) (p : PhasePt) : (∫⁻ q : PhasePt, boltzmannWeight β L q * betheEdgeKernel P p q) ≤
      ENNReal.ofReal ((boltzmannSup β).toReal * totalScatteringShift P) := by
  have hw_le : ∀ q : PhasePt, boltzmannWeight β L q ≤ ENNReal.ofReal (boltzmannSup β).toReal :=
    fun q ↦ by
      rw [ENNReal.ofReal_toReal hsup.ne, boltzmannWeight_apply, boltzmannSup_apply]
      exact le_iSup (fun z : ℝ × ℝ ↦ EReal.exp (-β z)) (q.1 / L, q.2)
  calc (∫⁻ q : PhasePt, boltzmannWeight β L q * betheEdgeKernel P p q)
    _ ≤ ∫⁻ q : PhasePt, ENNReal.ofReal (boltzmannSup β).toReal * betheEdgeKernel P p q :=
        lintegral_mono fun q ↦ mul_le_mul_of_nonneg_right (hw_le q) bot_le
    _ = ENNReal.ofReal (boltzmannSup β).toReal * ∫⁻ q : PhasePt, betheEdgeKernel P p q :=
        lintegral_const_mul _ ((measurable_uncurry_betheEdgeKernel P).comp
          (measurable_const.prodMk measurable_id))
    _ = ENNReal.ofReal ((boltzmannSup β).toReal * totalScatteringShift P) := by
        rw [lintegral_betheEdgeKernel_eq P hφ p, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
private lemma invTwoPi_mul_lintegral_edge_le (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hφ : Integrable (scatteringShift P)) (hsup : boltzmannSup β < ⊤) (L : ℝ) (p : PhasePt) :
    invTwoPi * (∫⁻ q : PhasePt, boltzmannWeight β L q * betheEdgeKernel P p q) ≤
      ENNReal.ofReal (tbaCoupling P β * Real.exp (-1)) := by
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc invTwoPi * (∫⁻ q : PhasePt, boltzmannWeight β L q * betheEdgeKernel P p q)
    _ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
          ENNReal.ofReal ((boltzmannSup β).toReal * totalScatteringShift P) := by
        rw [invTwoPi_def]; exact mul_le_mul_of_nonneg_left
          (lintegral_boltzmannWeight_mul_betheEdgeKernel_le P hφ hsup L p) bot_le
    _ = ENNReal.ofReal ((1 / (2 * Real.pi)) * ((boltzmannSup β).toReal * totalScatteringShift P)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (tbaCoupling P β * Real.exp (-1)) := by congr 1; rw [tbaCoupling_def]; calc
        1 / (2 * Real.pi) * ((boltzmannSup β).toReal * totalScatteringShift P)
          = (Real.exp 1 * Real.exp (-1)) * (boltzmannSup β).toReal *
              totalScatteringShift P / (2 * Real.pi) := by rw [hexp]; ring
        _ = Real.exp 1 * (boltzmannSup β).toReal * totalScatteringShift P /
              (2 * Real.pi) * Real.exp (-1) := by ring
private lemma lintegral_boltzmannWeight_eq (β : ℝ × ℝ → EReal)
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) {L : ℝ} (hL : 0 < L) :
    (∫⁻ p : PhasePt, boltzmannWeight β L p) = ENNReal.ofReal L * boltzmannLIntegral β := by
  have hm : Measurable fun p : ℝ × ℝ ↦ EReal.exp (-β (L⁻¹ * p.1, p.2)) :=
    hβ.comp ((continuous_fst.const_mul L⁻¹).prodMk continuous_snd).measurable
  have hdiv : (fun p : ℝ × ℝ ↦ boltzmannWeight β L p) =
      fun p : ℝ × ℝ ↦ EReal.exp (-β (L⁻¹ * p.1, p.2)) := by
    funext p; simp [boltzmannWeight_apply, div_eq_inv_mul]
  change (∫⁻ p : ℝ × ℝ, boltzmannWeight β L p) = _
  rw [hdiv, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  let g : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ θ : ℝ, EReal.exp (-β (y, θ))
  have hmap := lintegral_map (hβ.lintegral_prod_right' : Measurable g)
    (measurable_const_mul L⁻¹) (μ := (volume : Measure ℝ))
  rw [Real.map_volume_mul_left (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL,
    lintegral_smul_measure, smul_eq_mul] at hmap; change (∫⁻ x : ℝ, g (L⁻¹ * x)) = _
  rw [← hmap, boltzmannLIntegral_apply, Measure.volume_eq_prod, lintegral_prod _ hβ.aemeasurable]
private lemma list_size_lt_node {c : CanonTree} {cs : List CanonTree} (hc : c ∈ cs) :
    c.size < (CanonTree.node cs).size := by
  rw [CanonTree.size_node]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := CanonTree.size) hc); omega
private lemma treeRootedValue_le_pow_div_symFactor_aux (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (L : ℝ) :
    ∀ n : ℕ, ∀ {τ : CanonTree}, τ.size ≤ n → τ.IsCanon → ∀ p₀ : PhasePt, bTreeVal P β L τ p₀ ≤
      ENNReal.ofReal ((tbaCoupling P β * Real.exp (-1)) ^ (τ.size - 1) / (symFactor τ : ℝ)) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro τ hsz hτ p₀; cases τ with | node cs =>
  let C := tbaCoupling P β * Real.exp (-1)
  have hC : 0 ≤ C := mul_nonneg (tbaCoupling_nonneg P β) (Real.exp_pos _).le
  rw [bTreeVal, treeRootedValue_node (betheEdgeKernel_symm P) (measurable_boltzmannWeight hβ L)
    (measurable_uncurry_betheEdgeKernel P) hτ p₀]
  have hcs_can := (CanonTree.isCanon_node.mp hτ).2
  have hchild : ∀ c ∈ cs, invTwoPi * (∫⁻ q : PhasePt, betheEdgeKernel P p₀ q *
        (boltzmannWeight β L q * bTreeVal P β L c q)) ≤
        ENNReal.ofReal (C ^ c.size / (symFactor c : ℝ)) := fun c hc ↦ by
    have hih := ih c.size (lt_of_lt_of_le (list_size_lt_node hc) hsz) le_rfl (hcs_can c hc)
    let K_c := ENNReal.ofReal (C ^ (c.size - 1) / (symFactor c : ℝ))
    have hm_ew : Measurable fun q : PhasePt ↦ boltzmannWeight β L q * betheEdgeKernel P p₀ q :=
      (measurable_boltzmannWeight hβ L).mul
        ((measurable_uncurry_betheEdgeKernel P).comp (measurable_const.prodMk measurable_id))
    calc invTwoPi * (∫⁻ q : PhasePt, betheEdgeKernel P p₀ q *
          (boltzmannWeight β L q * bTreeVal P β L c q))
      _ ≤ invTwoPi * ∫⁻ q : PhasePt, (boltzmannWeight β L q * betheEdgeKernel P p₀ q) * K_c := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun q ↦ ?_) bot_le
          rw [← mul_assoc, mul_comm (betheEdgeKernel P p₀ q)]
          exact mul_le_mul_of_nonneg_left (hih q) bot_le
      _ = (invTwoPi * ∫⁻ q : PhasePt, boltzmannWeight β L q * betheEdgeKernel P p₀ q) * K_c := by
          rw [lintegral_mul_const _ hm_ew, mul_assoc]
      _ ≤ ENNReal.ofReal C * K_c :=
          mul_le_mul_of_nonneg_right (invTwoPi_mul_lintegral_edge_le P hφ hsup L p₀) bot_le
      _ = ENNReal.ofReal (C ^ c.size / (symFactor c : ℝ)) := by
          dsimp only [K_c]; have hc_pow : C * C ^ (c.size - 1) = C ^ c.size := by
            rw [← pow_succ', Nat.sub_add_cancel c.size_pos]
          rw [← ENNReal.ofReal_mul hC]; congr 1; rw [← hc_pow]; ring
  have hlist_le : ∀ l : List CanonTree,
      (∀ c ∈ l, invTwoPi * (∫⁻ q : PhasePt, betheEdgeKernel P p₀ q *
        (boltzmannWeight β L q * bTreeVal P β L c q)) ≤
        ENNReal.ofReal (C ^ c.size / (symFactor c : ℝ))) →
      (l.map fun c ↦ invTwoPi * ∫⁻ q : PhasePt, betheEdgeKernel P p₀ q *
        (boltzmannWeight β L q * bTreeVal P β L c q)).prod ≤
        ENNReal.ofReal (C ^ (l.map CanonTree.size).sum / ((l.map symFactor).prod : ℝ)) := by
    intro l hl; induction l with
    | nil => simp
    | cons c l' ihl =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
      exact (mul_le_mul' (hl c List.mem_cons_self)
        (ihl fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))).trans (le_of_eq <| by
          rw [← ENNReal.ofReal_mul (by positivity), pow_add, div_mul_div_comm])
  have hfac_eq : ∀ S : Finset CanonTree,
      (∏ s ∈ S, (((cs : Multiset CanonTree).count s).factorial : ℝ≥0∞)⁻¹) =
        ENNReal.ofReal ((∏ s ∈ S,
          (((cs : Multiset CanonTree).count s).factorial : ℝ))⁻¹) := fun S ↦ by
    classical induction S using Finset.induction_on with
    | empty => simp
    | @insert s S' hs ihS =>
      rw [Finset.prod_insert hs, Finset.prod_insert hs, ihS, mul_inv, ENNReal.ofReal_mul (by
          positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        ENNReal.ofReal_natCast]
  refine (mul_le_mul_of_nonneg_left (hlist_le cs hchild) bot_le).trans (le_of_eq ?_)
  rw [hfac_eq cs.toFinset, ← ENNReal.ofReal_mul (by positivity), symFactor_node hτ,
    CanonTree.size_node, Nat.add_sub_cancel_left, Nat.cast_mul, Nat.cast_prod]
  congr 1; rw [inv_mul_eq_div, div_div, mul_comm ((cs.map symFactor).prod : ℝ)]
/-- Rooted-tree size bound $V_\tau(p_0) \le C^{|\tau|-1} / S_\tau$ with $C = A e^{-1}$. -/
theorem treeRootedValue_le_pow_div_symFactor (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (L : ℝ) {τ : CanonTree} (hτ : τ.IsCanon) (p₀ : PhasePt) :
    treeRootedValue (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) τ p₀ ≤
      ENNReal.ofReal ((tbaCoupling P β * Real.exp (-1)) ^ (τ.size - 1) / (symFactor τ : ℝ)) :=
  treeRootedValue_le_pow_div_symFactor_aux P hβ hφ hsup L τ.size le_rfl hτ p₀
private lemma pow_pred_le_factorial_mul_exp :
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (N - 1) ≤ (N.factorial : ℝ) * Real.exp (N - 1 : ℕ) := by
  intro N hN; cases N with | zero => omega | succ k =>
  clear hN; induction k with
  | zero => simp
  | succ k ih =>
    change ((k + 1 : ℕ) : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) * Real.exp (k : ℕ) at ih
    change ((k + 1 + 1 : ℕ) : ℝ) ^ (k + 1) ≤ ((k + 1 + 1).factorial : ℝ) * Real.exp (k + 1 : ℕ)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hstep : ((k + 1 + 1 : ℕ) : ℝ) ^ (k + 1) =
        (k + 2 : ℝ) * ((k + 1 : ℝ) ^ k * (1 + 1 / (k + 1 : ℝ)) ^ k) := by
      rw [pow_succ', ← mul_pow]; congr 1 <;> [push_cast; (congr 1; push_cast)]
      · ring
      · field_simp [hk1_pos.ne']
    have h1 : (1 + 1 / (k + 1 : ℝ)) ^ k ≤ Real.exp 1 := by
      calc (1 + 1 / (k + 1 : ℝ)) ^ k ≤ (Real.exp (1 / (k + 1 : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / (k + 1 : ℝ))]) k
        _ = Real.exp ((k : ℝ) / (k + 1 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hk1_pos).mpr (by linarith))
    have hfac : ((k + 1 + 1).factorial : ℝ) * Real.exp (k + 1 : ℕ) =
        (k + 2 : ℝ) * (((k + 1).factorial : ℝ) * Real.exp (k : ℕ) * Real.exp 1) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; rw [Real.exp_add]; ring
    rw [hstep, hfac]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (by simpa using ih) h1 (by positivity) (by positivity)
/-- Sharp fixed-size sum bound $\sum_{|\tau| = N} V_\tau(p_0) \le A^{N - 1}$ for $N \ge 1$. -/
theorem sum_canonTreesOfSize_treeRootedValue_le (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) (p₀ : PhasePt) :
    (∑ τ ∈ canonTreesOfSize N,
      treeRootedValue (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) τ p₀) ≤
      ENNReal.ofReal ((tbaCoupling P β) ^ (N - 1)) := by
  let A := tbaCoupling P β; let C := A * Real.exp (-1)
  have hC : 0 ≤ C := mul_nonneg (tbaCoupling_nonneg P β) (Real.exp_pos _).le
  calc (∑ τ ∈ canonTreesOfSize N, bTreeVal P β L τ p₀)
    _ ≤ ∑ τ ∈ canonTreesOfSize N, ENNReal.ofReal (C ^ (N - 1) * ((1 : ℝ) / (symFactor τ : ℝ))) :=
        Finset.sum_le_sum fun τ hτ ↦ by
          obtain ⟨_, hcan, hsz⟩ := mem_canonTreesOfSize_iff.mp hτ
          simpa [C, A, hsz, div_eq_mul_inv] using
            treeRootedValue_le_pow_div_symFactor P hβ hφ hsup L hcan p₀
    _ = ENNReal.ofReal (C ^ (N - 1) * ((N : ℝ) ^ (N - 1) / (N.factorial : ℝ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum,
          sum_inv_symFactor_eq_cayley hN]
    _ ≤ ENNReal.ofReal (A ^ (N - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
        have hdiv : (N : ℝ) ^ (N - 1) / (N.factorial : ℝ) ≤ Real.exp (N - 1 : ℕ) :=
          (div_le_iff₀ hfac_pos).mpr (by linarith [pow_pred_le_factorial_mul_exp N hN])
        calc C ^ (N - 1) * ((N : ℝ) ^ (N - 1) / (N.factorial : ℝ))
          _ ≤ (A * Real.exp (-1)) ^ (N - 1) * Real.exp (N - 1 : ℕ) :=
              mul_le_mul_of_nonneg_left hdiv (pow_nonneg hC _)
          _ = A ^ (N - 1) * ((Real.exp (-1)) ^ (N - 1) * Real.exp (N - 1 : ℕ)) := by ring
          _ = A ^ (N - 1) := by rw [← Real.exp_nat_mul, ← Real.exp_add,
              show (N - 1 : ℕ) * (-1 : ℝ) + (N - 1 : ℕ) = 0 by ring, Real.exp_zero, mul_one]
/-- Lambert-$W_0$ fixed point $u \in [0, 1)$ solving $C e^u = u$ for $0 \le C < e^{-1}$. -/
theorem exists_lambertW_fixed_point {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < Real.exp (-1)) :
    ∃ u ∈ Ico (0 : ℝ) 1, C * Real.exp u = u := by
  let g : ℝ → ℝ := fun u ↦ u * Real.exp (-u); have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc zero_le_one hg_cont
    (by simp only [g, zero_mul, one_mul, mem_Icc]; exact ⟨hC0, hC1.le⟩)
  have hu_ne : u ≠ 1 := by rintro rfl; simp only [g, one_mul] at hu_eq; exact hC1.ne hu_eq.symm
  refine ⟨u, ⟨huIcc.1, lt_of_le_of_ne huIcc.2 hu_ne⟩, ?_⟩; rw [← hu_eq]; dsimp only [g]
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
private lemma sum_inj_le_prod_expENN {α β : Type*} (T : Finset α) (S : Finset β) (m : α → β → ℕ)
    (hinj : ∀ a ∈ T, ∀ b ∈ T, (∀ c ∈ S, m a c = m b c) → a = b) (Φ : β → ℝ≥0∞) :
    (∑ a ∈ T, ∏ c ∈ S, (((m a c).factorial : ℝ≥0∞)⁻¹ * (Φ c) ^ (m a c))) ≤
      ∏ c ∈ S, expENN (Φ c) := by
  classical induction S using Finset.induction_on generalizing T with
  | empty =>
    by_cases hT : T.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hT
      exact (Finset.sum_le_sum_of_subset (t := {a₀}) fun a ha ↦ Finset.mem_singleton.mpr
        (hinj a ha a₀ ha₀ fun _ hc ↦ (Finset.notMem_empty _ hc).elim)).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp
  | @insert c₀ S' hc₀ ih =>
    let g (a : α) (c : β) : ℝ≥0∞ := ((m a c).factorial : ℝ≥0∞)⁻¹ * (Φ c) ^ (m a c)
    let fk (k : ℕ) : ℝ≥0∞ := (k.factorial : ℝ≥0∞)⁻¹ * (Φ c₀) ^ k
    let ks : Finset ℕ := T.image fun a ↦ m a c₀
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a ↦ m a c₀)
      (fun _ ha ↦ Finset.mem_image_of_mem _ ha), Finset.prod_insert hc₀]
    have hstep : ∀ k ∈ ks, (∑ a ∈ T.filter (fun a ↦ m a c₀ = k), ∏ c ∈ insert c₀ S', g a c) ≤
          fk k * ∏ c ∈ S', expENN (Φ c) := fun k _ ↦ by
      have hsplit : (∑ a ∈ T.filter (fun a ↦ m a c₀ = k), ∏ c ∈ insert c₀ S', g a c) =
          fk k * ∑ a ∈ T.filter (fun a ↦ m a c₀ = k), ∏ c ∈ S', g a c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.prod_insert hc₀]; simp only [g, fk, (Finset.mem_filter.mp ha).2]
      rw [hsplit]; refine mul_le_mul_of_nonneg_left
        (ih (T.filter fun a ↦ m a c₀ = k) fun a ha b hb hS' ↦ ?_) bot_le
      obtain ⟨haT, hak⟩ := Finset.mem_filter.mp ha; obtain ⟨hbT, hbk⟩ := Finset.mem_filter.mp hb
      exact hinj a haT b hbT fun c hc ↦ (Finset.mem_insert.mp hc).elim
        (fun h ↦ h ▸ hak.trans hbk.symm) (hS' c)
    exact (Finset.sum_le_sum hstep).trans <| (Finset.sum_mul _ _ _).symm.le.trans <|
      mul_le_mul_of_nonneg_right (CompleteLattice.summable.sum_le_tsum ks fun _ _ ↦ bot_le) bot_le
private lemma sum_finset_prod_le_expENN (S T : Finset CanonTree) (hT_can : ∀ τ ∈ T, τ.IsCanon)
    (hchild : ∀ τ ∈ T, ∀ c ∈ childrenList τ, c ∈ S) (Φ : CanonTree → ℝ≥0∞) :
    (∑ τ ∈ T, (∏ s ∈ (childrenList τ).toFinset,
        (((childrenList τ : Multiset CanonTree).count s).factorial : ℝ≥0∞)⁻¹) *
        ((childrenList τ).map Φ).prod) ≤ expENN (∑ c ∈ S, Φ c) := by
  classical let m (τ c : CanonTree) : ℕ := (childrenList τ : Multiset CanonTree).count c
  have hval : ∀ τ ∈ T, (∏ s ∈ (childrenList τ).toFinset,
        (((childrenList τ : Multiset CanonTree).count s).factorial : ℝ≥0∞)⁻¹) *
        ((childrenList τ).map Φ).prod =
      ∏ c ∈ S, (((m τ c).factorial : ℝ≥0∞)⁻¹ * (Φ c) ^ (m τ c)) := fun τ hτ ↦ by
    have hm_sub := hchild τ hτ; cases τ with | node cs =>
    simp only [childrenList_node, m]
    have hsub : cs.toFinset ⊆ S := fun x hx ↦ hm_sub x (List.mem_toFinset.mp hx)
    have hfac : (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s).factorial : ℝ≥0∞)⁻¹) =
        ∏ s ∈ S, (((cs : Multiset CanonTree).count s).factorial : ℝ≥0∞)⁻¹ :=
      Finset.prod_subset hsub fun s _ hs ↦ by
        rw [Multiset.count_eq_zero.mpr fun hm ↦ hs (List.mem_toFinset.mpr hm)]; simp
    have hdecomp : (cs : Multiset CanonTree) =
        ∑ s ∈ cs.toFinset, Multiset.replicate ((cs : Multiset CanonTree).count s) s := by
      ext x; rw [Multiset.count_sum']; by_cases hx : x ∈ cs.toFinset
      · rw [Finset.sum_eq_single x (fun y _ hne ↦ by simp [Multiset.count_replicate, hne])
          (fun h ↦ absurd hx h), Multiset.count_replicate_self]
      · rw [Multiset.count_eq_zero.mpr fun hm ↦ hx (List.mem_toFinset.mpr hm)]
        exact (Finset.sum_eq_zero fun y hy ↦ by
          simp [Multiset.count_replicate, show y ≠ x from fun h ↦ hx (h ▸ hy)]).symm
    have hmap_sum : ∀ U : Finset CanonTree, (Multiset.map Φ
          (∑ s ∈ U, Multiset.replicate ((cs : Multiset CanonTree).count s) s)).prod =
        ∏ s ∈ U, (Φ s) ^ ((cs : Multiset CanonTree).count s) := fun U ↦ by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U' ha ihU =>
        rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ihU,
          Finset.prod_insert ha, Multiset.map_replicate, Multiset.prod_replicate]
    have hch_prod : (cs.map Φ).prod = ∏ s ∈ S, (Φ s) ^ ((cs : Multiset CanonTree).count s) := by
      conv_lhs => rw [← Multiset.prod_coe, ← Multiset.map_coe, hdecomp, hmap_sum]
      exact Finset.prod_subset hsub fun s _ hs ↦ by
        rw [Multiset.count_eq_zero.mpr fun hm ↦ hs (List.mem_toFinset.mpr hm), pow_zero]
    rw [hfac, hch_prod, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hval, expENN_sum]
  refine sum_inj_le_prod_expENN T S m (fun ⟨cs₁⟩ h₁ ⟨cs₂⟩ h₂ h ↦ ?_) Φ
  have hms : (cs₁ : Multiset CanonTree) = (cs₂ : Multiset CanonTree) := by
    ext x; by_cases hx : x ∈ S
    · exact h x hx
    · rw [Multiset.count_eq_zero.mpr fun hm ↦ hx (hchild _ h₁ x hm),
        Multiset.count_eq_zero.mpr fun hm ↦ hx (hchild _ h₂ x hm)]
  exact congrArg CanonTree.node ((Multiset.coe_eq_coe.mp hms).eq_of_pairwise'
    (CanonTree.isCanon_node.mp (hT_can _ h₁)).1 (CanonTree.isCanon_node.mp (hT_can _ h₂)).1)
private lemma sum_canonTreesUpTo_succ_le_expENN {w : PhasePt → ℝ≥0∞}
    {κ : PhasePt → PhasePt → ℝ≥0∞} (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) (M : ℕ) (p₀ : PhasePt) :
    (∑ τ ∈ canonTreesUpTo (M + 1), treeRootedValue w κ hκ τ p₀) ≤ expENN (∑ c ∈ canonTreesUpTo M,
      invTwoPi * ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedValue w κ hκ c q)) := by
  let Φ (c : CanonTree) : ℝ≥0∞ :=
    invTwoPi * ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedValue w κ hκ c q)
  have hterm : ∀ τ ∈ canonTreesUpTo (M + 1), treeRootedValue w κ hκ τ p₀ =
      (∏ s ∈ (childrenList τ).toFinset,
        (((childrenList τ : Multiset CanonTree).count s).factorial : ℝ≥0∞)⁻¹) *
        ((childrenList τ).map Φ).prod := fun τ hτ ↦ by
    have hcan := (mem_canonTreesUpTo_iff.mp hτ).1
    cases τ with | node cs => rw [treeRootedValue_node hκ hw hκ_meas hcan p₀, childrenList_node]
  rw [Finset.sum_congr rfl hterm]
  refine sum_finset_prod_le_expENN (canonTreesUpTo M) (canonTreesUpTo (M + 1))
    (fun τ hτ ↦ (mem_canonTreesUpTo_iff.mp hτ).1) (fun τ hτ c hc ↦ ?_) Φ
  obtain ⟨hcan, hsz⟩ := mem_canonTreesUpTo_iff.mp hτ; cases τ with | node cs =>
  simp only [childrenList_node] at hc
  rw [CanonTree.isCanon_node] at hcan; rw [CanonTree.size_node] at hsz
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := CanonTree.size) hc)
  exact mem_canonTreesUpTo_iff.mpr ⟨hcan.2 c hc, by omega⟩
private lemma tsum_canon_eq_iSup_upTo (f : CanonTree → ℝ≥0∞) :
    ∑' τ : {τ : CanonTree // τ.IsCanon}, f τ.1 = ⨆ M : ℕ, ∑ τ ∈ canonTreesUpTo M, f τ := by
  let emb (M : ℕ) : ↥(canonTreesUpTo M) ↪ {τ : CanonTree // τ.IsCanon} :=
    ⟨fun τ ↦ ⟨τ.1, (mem_canonTreesUpTo_iff.mp τ.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let s : ℕ → Finset {τ : CanonTree // τ.IsCanon} :=
    fun M ↦ Finset.map (emb M) (canonTreesUpTo M).attach
  have hs : ∀ t : Finset {τ : CanonTree // τ.IsCanon}, ∃ M, t ⊆ s M := fun t ↦
    ⟨t.sup fun τ ↦ τ.1.size, fun τ hτ ↦ by
      simp only [s, emb, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨τ.1, mem_canonTreesUpTo_iff.mpr
        ⟨τ.2, Finset.le_sup (f := fun σ : {τ : CanonTree // τ.IsCanon} ↦ σ.1.size) hτ⟩⟩,
        Subtype.ext rfl⟩⟩
  rw [tsum_eq_iSup_sum' s hs]; refine iSup_congr fun M ↦ ?_
  dsimp only [s, emb]; rw [Finset.sum_map]; exact (canonTreesUpTo M).sum_attach f
/-- Sharp Lambert-$W_0$ uniform bound on the canonical-tree sum and generating function $Y_L$:
for any $0 \le A < 1$, there exists $u \in [0, 1)$ with $A e^{u - 1} = u$,
$e^u \le (1 - A)^{-1}$, $(\sup e^{-\beta}) e^u \varphi_{\mathrm{tot}} / (2\pi) = u < 1$, and
$\sum_\tau V_\tau(p) \le e^u$ uniformly in $L$ and $p$. -/
theorem exists_lambert_bound_of_lt_one (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) : ∃ u ∈ Ico (0 : ℝ) 1,
      (tbaCoupling P β * Real.exp (-1)) * Real.exp u = u ∧
      ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u ∧
      Real.exp u ≤ (1 - tbaCoupling P β)⁻¹ ∧ (∀ (L : ℝ) (p : PhasePt),
        (∑' τ : {τ : CanonTree // τ.IsCanon}, treeRootedValue (boltzmannWeight β L)
          (betheEdgeKernel P) (betheEdgeKernel_symm P) τ.1 p) ≤ ENNReal.ofReal (Real.exp u)) ∧
      (∀ (L : ℝ) (p : PhasePt), treeGeneratingFun (boltzmannWeight β L)
        (betheEdgeKernel P) (betheEdgeKernel_symm P) p ≤
          boltzmannWeight β L p * ENNReal.ofReal (Real.exp u)) ∧ (∀ (L : ℝ) (p : PhasePt),
        treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) p ≤
          ENNReal.ofReal ((boltzmannSup β).toReal * Real.exp u)) := by
  let A := tbaCoupling P β; let C := A * Real.exp (-1)
  have hC0 : 0 ≤ C := mul_nonneg (tbaCoupling_nonneg P β) (Real.exp_pos _).le
  obtain ⟨u, huIco, hu_eq⟩ :=
    exists_lambertW_fixed_point hC0 (mul_lt_of_lt_one_left (Real.exp_pos (-1)) hA)
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu_D : ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) =
      u := by
    calc ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi)
      _ = ((Real.exp 1 * Real.exp (-1)) * (boltzmannSup β).toReal * totalScatteringShift P /
            (2 * Real.pi)) * Real.exp u := by rw [hexp]; ring
      _ = C * Real.exp u := by simp only [C, A, tbaCoupling_def]; ring
      _ = u := hu_eq
  have hu_inv : Real.exp u ≤ (1 - A)⁻¹ := by
    have hAe : A * Real.exp u = u * Real.exp 1 := by calc A * Real.exp u
      _ = A * Real.exp u * (Real.exp 1 * Real.exp (-1)) := by rw [hexp, mul_one]
      _ = (C * Real.exp u) * Real.exp 1 := by dsimp only [C]; ring
      _ = u * Real.exp 1 := by rw [hu_eq]
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (sub_nonneg.mpr huIco.2.le) huIco.1 (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hA)]
    linarith [huIco.1, show (1 - A) * Real.exp u = Real.exp u - u * Real.exp 1 by
      rw [sub_mul, one_mul, hAe]]
  have hM_bound : ∀ (M : ℕ) (L : ℝ) (p : PhasePt),
      (∑ τ ∈ canonTreesUpTo M, bTreeVal P β L τ p) ≤ ENNReal.ofReal (Real.exp u) := by
    intro M; induction M with
    | zero =>
      intro L p
      have h0 : canonTreesUpTo 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
        have h := (mem_canonTreesUpTo_iff.mp hτ).2; exact absurd h (Nat.not_le_of_gt τ.size_pos)
      simp [h0]
    | succ M ih =>
      intro L p
      have hm_ew : Measurable fun q : PhasePt ↦ boltzmannWeight β L q * betheEdgeKernel P p q :=
        (measurable_boltzmannWeight hβ L).mul
          ((measurable_uncurry_betheEdgeKernel P).comp (measurable_const.prodMk measurable_id))
      have harg : invTwoPi * (∫⁻ q : PhasePt, (boltzmannWeight β L q * betheEdgeKernel P p q) *
            ∑ c ∈ canonTreesUpTo M, bTreeVal P β L c q) ≤ ENNReal.ofReal u := by
        calc _ ≤ invTwoPi * ∫⁻ q : PhasePt, (boltzmannWeight β L q * betheEdgeKernel P p q) *
              ENNReal.ofReal (Real.exp u) := mul_le_mul_of_nonneg_left
                (lintegral_mono fun q ↦ mul_le_mul_of_nonneg_left (ih L q) bot_le) bot_le
          _ = (invTwoPi * ∫⁻ q : PhasePt, boltzmannWeight β L q * betheEdgeKernel P p q) *
                ENNReal.ofReal (Real.exp u) := by rw [lintegral_mul_const _ hm_ew, mul_assoc]
          _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp u) :=
              mul_le_mul_of_nonneg_right (invTwoPi_mul_lintegral_edge_le P hφ hsup L p) bot_le
          _ = ENNReal.ofReal u := by rw [← ENNReal.ofReal_mul hC0, hu_eq]
      calc (∑ τ ∈ canonTreesUpTo (M + 1), bTreeVal P β L τ p)
        _ ≤ expENN (∑ c ∈ canonTreesUpTo M, invTwoPi * ∫⁻ q : PhasePt,
              betheEdgeKernel P p q * (boltzmannWeight β L q * bTreeVal P β L c q)) :=
            sum_canonTreesUpTo_succ_le_expENN (betheEdgeKernel_symm P)
              (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P) M p
        _ = expENN (invTwoPi * ∫⁻ q : PhasePt, (boltzmannWeight β L q * betheEdgeKernel P p q) *
              ∑ c ∈ canonTreesUpTo M, bTreeVal P β L c q) := by
            have hm_c : ∀ c ∈ canonTreesUpTo M, Measurable fun q : PhasePt ↦
                betheEdgeKernel P p q * (boltzmannWeight β L q * bTreeVal P β L c q) :=
              fun c _ ↦ (((measurable_uncurry_betheEdgeKernel P).comp
                (measurable_const.prodMk measurable_id)).mul
                  ((measurable_boltzmannWeight hβ L).mul (measurable_treeRootedValue
                    (betheEdgeKernel_symm P) (measurable_boltzmannWeight hβ L)
                    (measurable_uncurry_betheEdgeKernel P) c)))
            congr 1; rw [← Finset.mul_sum, ← lintegral_finsetSum (canonTreesUpTo M) hm_c]
            congr 1; refine lintegral_congr fun q ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ expENN (ENNReal.ofReal u) :=
            tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le harg k) bot_le
        _ = ENNReal.ofReal (Real.exp u) := expENN_ofReal huIco.1
  have htsum : ∀ (L : ℝ) (p : PhasePt), (∑' τ : {τ : CanonTree // τ.IsCanon},
        bTreeVal P β L τ.1 p) ≤ ENNReal.ofReal (Real.exp u) := fun L p ↦ by
    rw [tsum_canon_eq_iSup_upTo (fun τ ↦ bTreeVal P β L τ p)]
    exact iSup_le fun M ↦ hM_bound M L p
  refine ⟨u, huIco, hu_eq, hu_D, hu_inv, htsum,
    fun L p ↦ by rw [treeGeneratingFun_def]; exact mul_le_mul_of_nonneg_left (htsum L p) bot_le,
    fun L p ↦ ?_⟩; rw [treeGeneratingFun_def]
  have hw_le : boltzmannWeight β L p ≤ ENNReal.ofReal (boltzmannSup β).toReal := by
    rw [ENNReal.ofReal_toReal hsup.ne, boltzmannWeight_apply, boltzmannSup_apply]
    exact le_iSup (fun z : ℝ × ℝ ↦ EReal.exp (-β z)) (p.1 / L, p.2)
  exact (mul_le_mul' hw_le (htsum L p)).trans
    (le_of_eq (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm)
/-- Repaired geometric-series bound $\sum_\tau V_\tau(p) \le (1 - A)^{-1}$ for $A < 1$. -/
theorem tsum_treeRootedValue_le_inv_one_sub (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) (L : ℝ) (p : PhasePt) :
    (∑' τ : {τ : CanonTree // τ.IsCanon},
      treeRootedValue (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) τ.1 p) ≤
      ENNReal.ofReal ((1 - tbaCoupling P β)⁻¹) := by
  obtain ⟨u, _, _, _, hu_inv, htsum, _, _⟩ := exists_lambert_bound_of_lt_one P hβ hφ hsup hA
  exact (htsum L p).trans (ENNReal.ofReal_le_ofReal hu_inv)
private lemma one_le_tsum_treeRootedValue (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (L : ℝ) (p : PhasePt) :
    1 ≤ ∑' τ : {τ : CanonTree // τ.IsCanon}, bTreeVal P β L τ.1 p := by
  have hcan0 : (CanonTree.node []).IsCanon := CanonTree.isCanon_node.mpr (by simp)
  let τ₀ : {τ : CanonTree // τ.IsCanon} := ⟨.node [], hcan0⟩
  let g : {τ : CanonTree // τ.IsCanon} → ℝ≥0∞ := fun τ ↦ bTreeVal P β L τ.1 p
  have h0 : g τ₀ ≤ ∑' τ, g τ := CompleteLattice.summable.le_tsum τ₀ (fun _ _ ↦ bot_le)
  have hval0 : g τ₀ = 1 := by
    dsimp only [g, τ₀, bTreeVal]; rw [treeRootedValue_node (betheEdgeKernel_symm P)
      (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P) hcan0 p]; simp
  exact hval0 ▸ h0
/-- Finite-volume TBA pseudo-energy $\varepsilon_L$ defined via $e^{-\varepsilon_L} = Y_L$. -/
def finiteVolPseudoEnergy (P : BethePotential) (β : ℝ × ℝ → EReal) (L : ℝ) (p : ℝ × ℝ) : EReal :=
  -EReal.expOrderIso.symm
    (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) p)
lemma finiteVolPseudoEnergy_def (P : BethePotential) (β : ℝ × ℝ → EReal) (L : ℝ) (p : ℝ × ℝ) :
    finiteVolPseudoEnergy P β L p = -EReal.expOrderIso.symm (treeGeneratingFun
      (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) p) := by rfl
@[simp] theorem exp_neg_finiteVolPseudoEnergy (P : BethePotential) (β : ℝ × ℝ → EReal) (L : ℝ)
    (p : ℝ × ℝ) : EReal.exp (-finiteVolPseudoEnergy P β L p) =
      treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) p := by
  rw [finiteVolPseudoEnergy_def, neg_neg, ← EReal.expOrderIso_apply, OrderIso.apply_symm_apply]
@[simp] theorem mbFreeEnergy_finiteVolPseudoEnergy (P : BethePotential) (β : ℝ × ℝ → EReal)
    (L : ℝ) (p : ℝ × ℝ) : mbFreeEnergy (finiteVolPseudoEnergy P β L p) = -(treeGeneratingFun
      (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P) p).toReal := by
  rw [mbFreeEnergy_def, exp_neg_finiteVolPseudoEnergy]
/-- Finite-volume TBA kernel $\kappa_L(x, \theta, \theta') = \psi_\theta(x, \theta - \theta')$. -/
def betheTBAKernel (P : BethePotential) (_L x θ θ' : ℝ) : ℝ := partialTheta P x (θ - θ')
@[simp] lemma betheTBAKernel_apply (P : BethePotential) (L x θ θ' : ℝ) :
    betheTBAKernel P L x θ θ' = partialTheta P x (θ - θ') := by rfl
/-- Spatial differentiability and derivative of `betheTBAKernel`. -/
theorem differentiable_betheTBAKernel (P : BethePotential) (L θ θ' : ℝ) :
    Differentiable ℝ (fun x ↦ betheTBAKernel P L x θ θ') :=
  (contDiff_partialTheta_left P (θ - θ')).differentiable one_ne_zero
/-- Spatial derivative of `betheTBAKernel`. -/
theorem deriv_betheTBAKernel (P : BethePotential) (L x θ θ' : ℝ) :
    deriv (fun u ↦ betheTBAKernel P L u θ θ') x = mixedDeriv P x (θ - θ') :=
  (hasDerivAt_partialTheta_left P x (θ - θ')).deriv
/-- Large-distance limit of `betheTBAKernel` reproducing $\varphi(\theta' - \theta)$. -/
theorem tendsto_betheTBAKernel_sub (P : BethePotential) (θ θ' : ℝ) : ∃ g : ℝ → ℝ,
    (∀ x : ℝ, Tendsto (fun L' : ℝ ↦ betheTBAKernel P L' x θ θ' - betheTBAKernel P L' (-x) θ θ')
      atTop (𝓝 (g x))) ∧ Tendsto g atTop (𝓝 (scatteringShift P (θ' - θ))) := by
  refine ⟨fun x ↦ partialTheta P x (θ - θ') - partialTheta P (-x) (θ - θ'),
    fun _ ↦ tendsto_const_nhds, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop P.ε] with x hx
  rw [partialTheta_eq_pos P (θ - θ') hx, partialTheta_eq_neg P (θ - θ') (by linarith),
    ← scatteringShift_def, ← scatteringShift_neg P (θ - θ'), neg_sub]
/-- Integrability of the finite-volume TBA convolution integrand at $p \in \mathbb{R}^2$. -/
theorem integrable_finiteVolTBAConv (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) (L : ℝ) (p : ℝ × ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mixedDeriv P (p.1 - q.1) (p.2 - q.2) *
      mbFreeEnergy (finiteVolPseudoEnergy P β L q)) := by
  obtain ⟨u, _, _, _, _, _, _, hY_bdd⟩ := exists_lambert_bound_of_lt_one P hβ hφ hsup hA
  let Y := treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
  let h : ℝ × ℝ → ℝ≥0∞ := fun q ↦ invTwoPi * (betheEdgeKernel P p q * Y q)
  have hm_k : Measurable fun q : PhasePt ↦ betheEdgeKernel P p q :=
    (measurable_uncurry_betheEdgeKernel P).comp (measurable_const.prodMk measurable_id)
  have hmY := measurable_treeGeneratingFun (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)
  have hlt_h : (∫⁻ q : PhasePt, h q) < ⊤ := by
    let M := ENNReal.ofReal ((boltzmannSup β).toReal * Real.exp u)
    refine (calc (∫⁻ q : PhasePt, h q)
      _ = invTwoPi * ∫⁻ q : PhasePt, betheEdgeKernel P p q * Y q :=
          lintegral_const_mul invTwoPi (hm_k.mul hmY)
      _ ≤ invTwoPi * ∫⁻ q : PhasePt, betheEdgeKernel P p q * M := mul_le_mul_of_nonneg_left
          (lintegral_mono fun q ↦ mul_le_mul_of_nonneg_left (hY_bdd L q) bot_le) bot_le
      _ = invTwoPi * (ENNReal.ofReal (totalScatteringShift P) * M) := by
          rw [lintegral_mul_const M hm_k, lintegral_betheEdgeKernel_eq P hφ p]).trans_lt
      (ENNReal.mul_lt_top invTwoPi_ne_top.lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have heq : (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mixedDeriv P (p.1 - q.1) (p.2 - q.2) *
      mbFreeEnergy (finiteVolPseudoEnergy P β L q)) = fun q ↦ -(h q).toReal := funext fun q ↦ by
    rw [mbFreeEnergy_finiteVolPseudoEnergy]; dsimp only [h, Y]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, invTwoPi_def,
      ENNReal.toReal_ofReal (by positivity), betheEdgeKernel_apply,
      ENNReal.toReal_ofReal (mixedDeriv_nonneg P _ _)]; ring
  rw [heq]; exact (integrable_toReal_of_lintegral_ne_top
    ((hm_k.mul hmY).const_mul invTwoPi).aemeasurable hlt_h.ne).neg
/-- Exact pointwise finite-volume TBA equation for `finiteVolPseudoEnergy` on $\mathbb{R}^2$. -/
theorem finiteVolPseudoEnergy_eq_tba (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) (L : ℝ) (p : ℝ × ℝ) :
    finiteVolPseudoEnergy P β L p = β (p.1 / L, p.2) +
      ((∫ q : ℝ × ℝ, (2 * Real.pi)⁻¹ * mixedDeriv P (p.1 - q.1) (p.2 - q.2) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L q) : ℝ) : EReal) := by
  obtain ⟨u, _, _, _, _, _, _, hY_bdd⟩ := exists_lambert_bound_of_lt_one P hβ hφ hsup hA
  let Y := treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
  have hSD := treeGeneratingFun_schwingerDyson (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P) p
  let f : ℝ × ℝ → ℝ :=
    fun q ↦ (2 * Real.pi)⁻¹ * mixedDeriv P (p.1 - q.1) (p.2 - q.2) * (Y q).toReal
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦
    mul_nonneg (mul_nonneg (by positivity) (mixedDeriv_nonneg P _ _)) ENNReal.toReal_nonneg
  have hf_int : Integrable f := ((integrable_finiteVolTBAConv P hβ hφ hsup hA L p).neg).congr
    (Eventually.of_forall fun q ↦ by
      rw [Pi.neg_apply, mbFreeEnergy_finiteVolPseudoEnergy]; dsimp only [f, Y]; ring)
  have hlint : invTwoPi * (∫⁻ q : PhasePt, betheEdgeKernel P p q * Y q) =
      ENNReal.ofReal (∫ q : ℝ × ℝ, f q) := by
    have hm_prod : Measurable fun q : PhasePt ↦ betheEdgeKernel P p q * Y q :=
      ((measurable_uncurry_betheEdgeKernel P).comp (measurable_const.prodMk measurable_id)).mul
        (measurable_treeGeneratingFun (betheEdgeKernel_symm P) (measurable_boltzmannWeight hβ L)
          (measurable_uncurry_betheEdgeKernel P))
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
      ← lintegral_const_mul invTwoPi hm_prod]; refine lintegral_congr fun q ↦ ?_; dsimp only [f]
    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (mixedDeriv_nonneg P _ _)),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal ((hY_bdd L q).trans_lt ENNReal.ofReal_lt_top).ne,
      invTwoPi_def, one_div, betheEdgeKernel_apply, mul_assoc]
  let I : ℝ := ∫ q : ℝ × ℝ, f q
  have hI_mb : (∫ q : ℝ × ℝ, (2 * Real.pi)⁻¹ * mixedDeriv P (p.1 - q.1) (p.2 - q.2) *
      mbFreeEnergy (finiteVolPseudoEnergy P β L q)) = -I := by
    rw [show (fun q : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mixedDeriv P (p.1 - q.1) (p.2 - q.2) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L q)) = fun q ↦ -f q from funext fun q ↦ by
      rw [mbFreeEnergy_finiteVolPseudoEnergy]; dsimp only [f, Y]; ring, integral_neg]
  have hneg_eq : -finiteVolPseudoEnergy P β L p = -β (p.1 / L, p.2) + (I : EReal) :=
    EReal.exp_strictMono.injective <| by
      rw [exp_neg_finiteVolPseudoEnergy]; dsimp only [Y] at hlint
      rw [hSD, hlint, expENN_ofReal (integral_nonneg hf_nn), boltzmannWeight_apply, EReal.exp_add,
        EReal.exp_coe]
  have hbot : β (p.1 / L, p.2) ≠ ⊥ := fun hb ↦ hsup.ne <| top_le_iff.mp <|
    (by simp [hb] : (⊤ : ℝ≥0∞) = EReal.exp (-β (p.1 / L, p.2))).trans_le
      (le_iSup (fun z : ℝ × ℝ ↦ EReal.exp (-β z)) (p.1 / L, p.2))
  rw [hI_mb, show finiteVolPseudoEnergy P β L p = -(-β (p.1 / L, p.2) + (I : EReal)) by
    simpa using congrArg Neg.neg hneg_eq]
  cases hval : β (p.1 / L, p.2) using EReal.rec with
  | bot => exact (hbot hval).elim | top => simp | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
/-- Integrability of $(2\pi)^{-1} \mathsf{F}(\varepsilon_L)$ on $\mathbb{R}^2$ for $L > 0$. -/
theorem integrable_mbFreeEnergy_finiteVolPseudoEnergy (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {L : ℝ} (hL : 0 < L) : Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L p)) := by
  let Y := treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
  have hmY := measurable_treeGeneratingFun (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)
  have hlt : (∫⁻ p : PhasePt, Y p) < ⊤ := (calc (∫⁻ p : PhasePt, Y p)
    _ ≤ ∫⁻ p : PhasePt, boltzmannWeight β L p * ENNReal.ofReal ((1 - tbaCoupling P β)⁻¹) :=
        lintegral_mono fun p ↦ by
          dsimp only [Y]; rw [treeGeneratingFun_def]; exact mul_le_mul_of_nonneg_left
            (tsum_treeRootedValue_le_inv_one_sub P hβ hφ hsup hA L p) bot_le
    _ = (ENNReal.ofReal L * boltzmannLIntegral β) * ENNReal.ofReal ((1 - tbaCoupling P β)⁻¹) := by
        rw [lintegral_mul_const _ (measurable_boltzmannWeight hβ L),
          lintegral_boltzmannWeight_eq β hβ hL]).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF) ENNReal.ofReal_lt_top)
  rw [show (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L p)) =
      fun p ↦ -(2 * Real.pi)⁻¹ * (Y p).toReal from funext fun p ↦ by
    rw [mbFreeEnergy_finiteVolPseudoEnergy]; ring]
  exact (integrable_toReal_of_lintegral_ne_top hmY.aemeasurable hlt.ne).const_mul
    (-(2 * Real.pi)⁻¹)
/-- Finiteness of the grand-canonical partition function $Z_L < \infty$, exact log-partition
identity $\log Z_L = (2\pi)^{-1} \int Y_L$, finite-volume TBA free-energy formula, non-positivity
$f_L \le 0$, and sharp lower and upper bounds on $f_L$. -/
theorem finiteVolFreeEnergy_eq_tba (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {L : ℝ} (hL : 0 < L) :
    let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
    let Y := treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
    Z L < ⊤ ∧ Real.log (Z L).toReal = (2 * Real.pi)⁻¹ * (∫ p : ℝ × ℝ, (Y p).toReal) ∧
      finiteVolFreeEnergy Z L =
        L⁻¹ * (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L p)) ∧
      finiteVolFreeEnergy Z L ≤ -(boltzmannLIntegral β).toReal / (2 * Real.pi) ∧
      finiteVolFreeEnergy Z L ≤ 0 ∧ |finiteVolFreeEnergy Z L| ≤
        (boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) := by
  intro Z Y; obtain ⟨u, _, _, _, hu_inv, _, hY_le_w, hY_bdd⟩ :=
    exists_lambert_bound_of_lt_one P hβ hφ hsup hA
  have hmY := measurable_treeGeneratingFun (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)
  let F := (boltzmannLIntegral β).toReal; have hF_nn : 0 ≤ F := ENNReal.toReal_nonneg
  have hA_pos : 0 < 1 - tbaCoupling P β := sub_pos.mpr hA
  have hw_lint : (∫⁻ p : PhasePt, boltzmannWeight β L p) = ENNReal.ofReal (L * F) := by
    rw [lintegral_boltzmannWeight_eq β hβ hL, ENNReal.ofReal_mul hL.le, ENNReal.ofReal_toReal hF.ne]
  have hlint_le : (∫⁻ p : PhasePt, Y p) ≤ ENNReal.ofReal (L * F * (1 - tbaCoupling P β)⁻¹) := by
    calc (∫⁻ p : PhasePt, Y p)
      _ ≤ ∫⁻ p : PhasePt, boltzmannWeight β L p * ENNReal.ofReal ((1 - tbaCoupling P β)⁻¹) :=
          lintegral_mono fun p ↦ (hY_le_w L p).trans
            (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hu_inv) bot_le)
      _ = ENNReal.ofReal (L * F * (1 - tbaCoupling P β)⁻¹) := by
          rw [lintegral_mul_const _ (measurable_boltzmannWeight hβ L), hw_lint,
            ← ENNReal.ofReal_mul (mul_nonneg hL.le hF_nn)]
  have hlint_ge : ENNReal.ofReal (L * F) ≤ ∫⁻ p : PhasePt, Y p := by
    rw [← hw_lint]; refine lintegral_mono fun p ↦ ?_; dsimp only [Y]; rw [treeGeneratingFun_def]
    simpa using mul_le_mul_of_nonneg_left (one_le_tsum_treeRootedValue P hβ L p) bot_le
  have hlint_lt : (∫⁻ p : PhasePt, Y p) < ⊤ := hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hint_eq : (∫ p : ℝ × ℝ, (Y p).toReal) = (∫⁻ p : PhasePt, Y p).toReal :=
    MeasureTheory.integral_toReal hmY.aemeasurable
      (Eventually.of_forall fun p ↦ (hY_bdd L p).trans_lt ENNReal.ofReal_lt_top)
  let J : ℝ := (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ, (Y p).toReal
  have hJ_nn : 0 ≤ J := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hZ_eq : Z L = ENNReal.ofReal (Real.exp J) := by
    dsimp only [Z]; rw [tracerLDAPartitionFunction_eq_expENN_lintegral_treeGeneratingFun P hβ L,
      show invTwoPi * (∫⁻ p : PhasePt, Y p) = ENNReal.ofReal J by
        dsimp only [J]; rw [hint_eq, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hlint_lt.ne, invTwoPi_def, one_div], expENN_ofReal hJ_nn]
  have hlogZ : Real.log (Z L).toReal = J := by
    rw [hZ_eq, ENNReal.toReal_ofReal (Real.exp_pos J).le, Real.log_exp]
  have hfL_eq : finiteVolFreeEnergy Z L =
      L⁻¹ * (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L p)) := by
    rw [finiteVolFreeEnergy_apply, hlogZ,
      show (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L p)) = -J by
        have hcongr : (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy
            (finiteVolPseudoEnergy P β L p)) = fun p ↦ -((2 * Real.pi)⁻¹ * (Y p).toReal) :=
          funext fun p ↦ by rw [mbFreeEnergy_finiteVolPseudoEnergy]; ring
        rw [hcongr, integral_neg, integral_const_mul]]; ring
  have hJ_ge : (2 * Real.pi)⁻¹ * (L * F) ≤ J := by
    dsimp only [J]; rw [hint_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [ENNReal.toReal_ofReal (mul_nonneg hL.le hF_nn)] using
      ENNReal.toReal_mono hlint_lt.ne hlint_ge
  have hJ_le : J ≤ (2 * Real.pi)⁻¹ * (L * F * (1 - tbaCoupling P β)⁻¹) := by
    dsimp only [J]; rw [hint_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ L * F * (1 - tbaCoupling P β)⁻¹)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  have hfL_upper : finiteVolFreeEnergy Z L ≤ -F / (2 * Real.pi) := by
    rw [finiteVolFreeEnergy_apply, hlogZ, neg_div]
    have := mul_le_mul_of_nonneg_left hJ_ge (inv_nonneg.mpr hL.le)
    linarith [show L⁻¹ * ((2 * Real.pi)⁻¹ * (L * F)) = F / (2 * Real.pi) by field_simp [hL.ne']]
  have hfL_nonpos : finiteVolFreeEnergy Z L ≤ 0 := by
    rw [finiteVolFreeEnergy_apply, hlogZ]; nlinarith [inv_pos.mpr hL]
  have hfL_abs : |finiteVolFreeEnergy Z L| ≤ F / (2 * Real.pi * (1 - tbaCoupling P β)) := by
    rw [abs_of_nonpos hfL_nonpos, finiteVolFreeEnergy_apply, hlogZ, neg_mul, neg_neg]
    have := mul_le_mul_of_nonneg_left hJ_le (inv_nonneg.mpr hL.le)
    linarith [show L⁻¹ * ((2 * Real.pi)⁻¹ * (L * F * (1 - tbaCoupling P β)⁻¹)) =
      F / (2 * Real.pi * (1 - tbaCoupling P β)) by field_simp [hL.ne', hA_pos.ne']]
  exact ⟨hZ_eq ▸ ENNReal.ofReal_lt_top, hlogZ, hfL_eq, hfL_upper, hfL_nonpos, hfL_abs⟩
/-- Pointwise repaired bound $|f_L| \le F / (2\pi (1 - A))$ for all $L > 0$. -/
theorem abs_finiteVolFreeEnergy_le (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {L : ℝ} (hL : 0 < L) : |finiteVolFreeEnergy
      (tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β) L| ≤
      (boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) :=
  (finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL).2.2.2.2.2
/-- Uniform-in-$L$ repaired supremum bound $\sup_{L > 0} |f_L| \le F / (2\pi (1 - A))$. -/
theorem iSup_abs_finiteVolFreeEnergy_le (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) :
    (⨆ L : {L : ℝ // 0 < L}, |finiteVolFreeEnergy
      (tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β) L.1|) ≤
      (boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) :=
  have : Nonempty {L : ℝ // 0 < L} := ⟨⟨1, zero_lt_one⟩⟩
  ciSup_le fun L ↦ abs_finiteVolFreeEnergy_le P hβ hφ hF hsup hA L.2

/-! ### 3. Compiled-Source Discrepancy Counterexamples -/

/-- Free-particle unit-box counterexample: omitting $(2\pi)^{-N}$ gives $-1 \ne -(2\pi)^{-1}$. -/
theorem fLsummary_missing_twoPi_counterexample : let P₀ := BethePotential.zero 1 zero_lt_one
    let B : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
    let β₀ : ℝ × ℝ → EReal := fun q ↦ if q ∈ B then 0 else ⊤
    let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P₀) β₀
    let Z_unnorm : ℝ≥0∞ := ∑' N : ℕ, (N.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ z : V N × V N, ∏ i : Fin N, EReal.exp (-β₀ (z.1 i / 1, asymptoticTheta P₀ z i))
    Measurable (fun q : ℝ × ℝ ↦ EReal.exp (-β₀ q)) ∧ boltzmannLIntegral β₀ = 1 ∧
      boltzmannSup β₀ = 1 ∧ tbaCoupling P₀ β₀ = 0 ∧ Z_unnorm = ENNReal.ofReal (Real.exp 1) ∧
      -(1 : ℝ)⁻¹ * Real.log Z_unnorm.toReal = -1 ∧ finiteVolFreeEnergy Z 1 = -(2 * Real.pi)⁻¹ ∧
      -(1 : ℝ)⁻¹ * Real.log Z_unnorm.toReal ≠ finiteVolFreeEnergy Z 1 := by
  intro P₀ B β₀ Z Z_unnorm; have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hexp : (fun q : ℝ × ℝ ↦ EReal.exp (-β₀ q)) = B.indicator 1 := by
    ext q; by_cases hq : q ∈ B <;> simp [β₀, hq]
  have hmβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β₀ q) := hexp ▸ measurable_const.indicator hBm
  have hvolB : volume B = 1 := by
    dsimp only [B]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one, mul_one]
  have hF : boltzmannLIntegral β₀ = 1 := by
    rw [boltzmannLIntegral_apply, hexp, lintegral_indicator hBm]; simp [hvolB]
  have hsup : boltzmannSup β₀ = 1 := le_antisymm
    (iSup_le fun q ↦ by rw [congrFun hexp q]; exact indicator_le_self' (fun _ _ ↦ bot_le) q)
    (by have h0 : ((0 : ℝ), (0 : ℝ)) ∈ B := by simp [B]; norm_num
        simpa [β₀, h0] using le_iSup (fun q : ℝ × ℝ ↦ EReal.exp (-β₀ q)) (0, 0))
  have hφ0 : scatteringShift P₀ = 0 := funext fun θ ↦ by
    simp [scatteringShift_def, partialThetaPos_def, partialThetaNeg_def, P₀]
  have hA0 : tbaCoupling P₀ β₀ = 0 := by simp [tbaCoupling_def, totalScatteringShift_apply, hφ0]
  have hN_int : ∀ N : ℕ, (∫⁻ z : V N × V N,
      ∏ i : Fin N, EReal.exp (-β₀ (z.1 i / 1, asymptoticTheta P₀ z i))) = 1 := fun N ↦ by
    rw [lintegral_asymptoticTheta_eq_lintegral_gaudinMatrix P₀ β₀ 1]
    have hdet : ∀ x θ : V N, (gaudinMatrix P₀ x θ).det = 1 := fun x θ ↦ by
      have hlap : outLapMatrix (Matrix.of fun i j : Fin N ↦
          mixedDeriv P₀ (x i - x j) (θ i - θ j)) = 0 := by
        ext i j; by_cases h : i = j <;> simp [h, outLapMatrix_apply_same, P₀]
      rw [gaudinMatrix_eq_one_add_outLapMatrix, hlap, add_zero, Matrix.det_one]
    have hmp := measurePreserving_phaseVecMeasurableEquiv N
    have hrew : (∫⁻ u : V N × V N, (∏ i : Fin N, EReal.exp (-β₀ (u.1 i / 1, u.2 i))) *
        ENNReal.ofReal ((gaudinMatrix P₀ u.1 u.2).det)) =
        ∫⁻ p : Fin N → PhasePt, (univ.pi fun _ : Fin N ↦ B).indicator 1 p := by
      rw [← hmp.lintegral_comp_emb (phaseVecMeasurableEquiv N).measurableEmbedding]
      refine lintegral_congr fun u ↦ ?_
      rw [hdet, ENNReal.ofReal_one, mul_one]; simp only [div_one]
      have hp : ∀ i : Fin N, EReal.exp (-β₀ (u.1 i, u.2 i)) =
          B.indicator (1 : PhasePt → ℝ≥0∞) (phaseVecMeasurableEquiv N u i) := fun i ↦
        congrFun hexp (u.1 i, u.2 i)
      simp_rw [hp]; by_cases hall : phaseVecMeasurableEquiv N u ∈ univ.pi fun _ : Fin N ↦ B
      · rw [indicator_of_mem hall, Pi.one_apply]
        exact Finset.prod_eq_one fun i _ ↦ indicator_of_mem (hall i (mem_univ i)) _
      · rw [indicator_of_notMem hall]; simp only [mem_univ_pi, not_forall] at hall
        obtain ⟨i, hi⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    rw [hrew, lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ hBm)]
    change Measure.pi (fun _ : Fin N ↦ (volume : Measure PhasePt)) (univ.pi fun _ ↦ B) = 1
    rw [Measure.pi_pi]; simp [hvolB]
  have hZu : Z_unnorm = ENNReal.ofReal (Real.exp 1) := by
    have heq : Real.exp 1 = ∑' N : ℕ, (N.factorial : ℝ)⁻¹ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact tsum_congr fun N ↦ by rw [one_pow, one_div]
    rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial 1)]
    dsimp only [Z_unnorm]; simp_rw [hN_int, mul_one]; exact tsum_congr fun N ↦ by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)),
        ENNReal.ofReal_natCast]
  have hlog_un : -(1 : ℝ)⁻¹ * Real.log Z_unnorm.toReal = -1 := by
    rw [hZu, ENNReal.toReal_ofReal (Real.exp_pos 1).le, Real.log_exp]; norm_num
  have htba := finiteVolFreeEnergy_eq_tba P₀ hmβ (by simp [hφ0]) (hF ▸ ENNReal.one_lt_top)
    (hsup ▸ ENNReal.one_lt_top) (by simp [hA0]) zero_lt_one
  have hfZ : finiteVolFreeEnergy Z 1 = -(2 * Real.pi)⁻¹ := by
    have h1 := htba.2.2.2.1; have h2 := neg_le_of_abs_le htba.2.2.2.2.2
    simp only [hF, hA0, ENNReal.toReal_one, sub_zero, mul_one, neg_div, one_div] at h1 h2
    exact le_antisymm h1 h2
  refine ⟨hmβ, hF, hsup, hA0, hZu, hlog_un, hfZ, ?_⟩; rw [hlog_un, hfZ]; intro h
  have hinv : (2 * Real.pi)⁻¹ = 1⁻¹ := by simpa using neg_inj.mp h.symm
  linarith [Real.two_le_pi, inv_injective hinv]
private lemma abs_inv_one_add_sq_sub_le (a b : ℝ) :
    |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤ |a - b| := by
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hb : 0 < 1 + b ^ 2 := by positivity
  have hsum : |a + b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (a + 1), sq_nonneg (b + 1), sq_nonneg (a * b)],
     by nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a * b)]⟩
  rw [inv_sub_inv ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb), div_le_iff₀ (mul_pos ha hb),
    show 1 + b ^ 2 - (1 + a ^ 2) = -(a - b) * (a + b) by ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
/-- Genuine interacting semiclassical Bethe-system counterexample with $\varphi > 0$ and
$A = 1/4 < 1/2$ refuting the $A / (1 - A)$ numerator factor in the uncalibrated free-energy bound
under all standing regularity and coupling assumptions. -/
theorem theoTBA_bound_A_div_one_sub_A_counterexample : ∃ (P : BethePotential) (β : ℝ × ℝ → EReal),
      let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
      let F := (boltzmannLIntegral β).toReal; let A := tbaCoupling P β
      (∀ θ : ℝ, 0 < scatteringShift P θ) ∧ Integrable (scatteringShift P) ∧
        Measurable (fun q : ℝ × ℝ ↦ EReal.exp (-β q)) ∧
        UniformContinuous (fun q : ℝ × ℝ ↦ (EReal.exp (-β q)).toReal) ∧ (∀ x₁ x₂ θ : ℝ,
          |(EReal.exp (-β (x₁, θ))).toReal - (EReal.exp (-β (x₂, θ))).toReal| ≤ |x₁ - x₂|) ∧
        boltzmannLIntegral β = ENNReal.ofReal (Real.pi ^ 2) ∧ boltzmannSup β = 1 ∧ A = 1 / 4 ∧
        (boltzmannSup β).toReal * totalScatteringShift P <
          Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) ∧
        A / (1 - A) = (boltzmannSup β).toReal * totalScatteringShift P /
          (2 * Real.pi * Real.exp (-1) - (boltzmannSup β).toReal * totalScatteringShift P) ∧
        (∀ {L : ℝ}, 0 < L → finiteVolFreeEnergy Z L < -(F / (2 * Real.pi)) * (A / (1 - A)) ∧
          (F / (2 * Real.pi)) * (A / (1 - A)) < |finiteVolFreeEnergy Z L|) ∧
        (F / (2 * Real.pi)) * (A / (1 - A)) <
          ⨆ L : {L : ℝ // 0 < L}, |finiteVolFreeEnergy Z L.1| := by
  let φ : ℝ → ℝ := fun θ ↦ (2 * Real.exp 1)⁻¹ * (1 + θ ^ 2)⁻¹
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.mul
    ((contDiff_const.add (contDiff_id.pow 2)).inv fun θ : ℝ ↦ by dsimp; positivity)
  have hφ_pos : ∀ θ : ℝ, 0 < φ θ := fun θ ↦ by dsimp only [φ]; positivity
  let P := BethePotential.ofScatteringShift φ hφ_cd (fun θ ↦ (hφ_pos θ).le)
    (fun θ ↦ by simp [φ]) 1 zero_lt_one
  have hPφ : scatteringShift P = φ := BethePotential.scatteringShift_ofScatteringShift φ hφ_cd
    (fun θ ↦ (hφ_pos θ).le) (fun θ ↦ by simp [φ]) 1 zero_lt_one
  let wR : ℝ × ℝ → ℝ := fun q ↦ (1 + q.1 ^ 2)⁻¹ * (1 + q.2 ^ 2)⁻¹
  let β : ℝ × ℝ → EReal := fun q ↦ ((Real.log (1 + q.1 ^ 2) + Real.log (1 + q.2 ^ 2) : ℝ) : EReal)
  have hwR_nn : ∀ q, 0 ≤ wR q := fun q ↦ by dsimp only [wR]; positivity
  have hexp : ∀ q, EReal.exp (-β q) = ENNReal.ofReal (wR q) := fun q ↦ by
    dsimp only [β, wR]; rw [← EReal.coe_neg, EReal.exp_coe]; congr 1
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have htoR : (fun q ↦ (EReal.exp (-β q)).toReal) = wR :=
    funext fun q ↦ by rw [hexp q, ENNReal.toReal_ofReal (hwR_nn q)]
  have hm_wR : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (wR q) := ENNReal.measurable_ofReal.comp
    ((((continuous_const.add (continuous_fst.pow 2)).inv₀ fun _ ↦ by dsimp; positivity).mul
      ((continuous_const.add (continuous_snd.pow 2)).inv₀
        fun _ ↦ by dsimp; positivity)).measurable)
  have hmβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q) := (funext hexp).symm ▸ hm_wR
  have hlip_x : ∀ x₁ x₂ θ : ℝ, |wR (x₁, θ) - wR (x₂, θ)| ≤ |x₁ - x₂| := fun x₁ x₂ θ ↦ by
    have hθ_le : |(1 + θ ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg θ])
    calc |wR (x₁, θ) - wR (x₂, θ)| = |(1 + x₁ ^ 2)⁻¹ - (1 + x₂ ^ 2)⁻¹| * |(1 + θ ^ 2)⁻¹| := by
          dsimp only [wR]; rw [← abs_mul, sub_mul]
      _ ≤ |x₁ - x₂| * 1 :=
          mul_le_mul (abs_inv_one_add_sq_sub_le x₁ x₂) hθ_le (abs_nonneg _) (abs_nonneg _)
      _ = |x₁ - x₂| := mul_one _
  have huc : UniformContinuous wR := Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpq; rw [Real.dist_eq]
      have h1 := hlip_x p.1 q.1 p.2; have h2 : |wR (q.1, p.2) - wR (q.1, q.2)| ≤ |p.2 - q.2| := by
        simpa [wR, mul_comm] using hlip_x p.2 q.2 q.1
      have htri := abs_sub_le (wR p) (wR (q.1, p.2)) (wR q)
      have hp_eta : wR p = wR (p.1, p.2) := rfl; have hq_eta : wR q = wR (q.1, q.2) := rfl
      linarith [hpq.1, hpq.2]⟩
  have hlint1 : (∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹)) = ENNReal.ofReal Real.pi := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Eventually.of_forall fun _ ↦ by positivity), integral_univ_inv_one_add_sq]
  have hF_eq : boltzmannLIntegral β = ENNReal.ofReal (Real.pi ^ 2) := by
    rw [boltzmannLIntegral_apply, funext hexp, Measure.volume_eq_prod,
      lintegral_prod _ hm_wR.aemeasurable]
    have hm1 : Measurable fun t : ℝ ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹) :=
      ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_id.pow 2)).inv₀
        fun _ ↦ by dsimp; positivity).measurable
    have hin : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (wR (x, y))) =
        ENNReal.ofReal ((1 + x ^ 2)⁻¹) * ENNReal.ofReal Real.pi := fun x ↦ by
      simp_rw [show ∀ y : ℝ, ENNReal.ofReal (wR (x, y)) =
        ENNReal.ofReal ((1 + x ^ 2)⁻¹) * ENNReal.ofReal ((1 + y ^ 2)⁻¹) from fun y ↦
        ENNReal.ofReal_mul (by positivity)]; rw [lintegral_const_mul _ hm1, hlint1]
    simp_rw [hin]; rw [lintegral_mul_const _ hm1, hlint1, ← ENNReal.ofReal_mul Real.pi_pos.le, sq]
  have hsup : boltzmannSup β = 1 := le_antisymm (iSup_le fun q ↦ by
      rw [hexp q, ← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [wR]; rw [← mul_inv]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
    (by simpa [hexp (0, 0), wR] using le_iSup (fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (0, 0))
  have hφ_int : Integrable (scatteringShift P) := hPφ ▸ integrable_inv_one_add_sq.const_mul _
  have htot : totalScatteringShift P = (2 * Real.exp 1)⁻¹ * Real.pi := by
    rw [totalScatteringShift_apply, hPφ]; dsimp only [φ]
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hA : tbaCoupling P β = 1 / 4 := by
    rw [tbaCoupling_def, hsup, ENNReal.toReal_one, htot]
    field_simp [(Real.exp_pos 1).ne', Real.pi_pos.ne']; ring
  have hCE : (boltzmannSup β).toReal * totalScatteringShift P <
      Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
    rw [hsup, ENNReal.toReal_one, one_mul, htot, show (2 * Real.exp 1)⁻¹ * Real.pi =
      Real.pi * (Real.exp (-1) / 2) by rw [mul_inv, ← Real.exp_neg]; ring]
    have hr_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hsq : 1 + Real.exp (-1) / 2 < Real.sqrt (1 + 4 * Real.exp (-1)) :=
      (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have hA_eq : tbaCoupling P β / (1 - tbaCoupling P β) =
      (boltzmannSup β).toReal * totalScatteringShift P /
        (2 * Real.pi * Real.exp (-1) - (boltzmannSup β).toReal * totalScatteringShift P) := by
    rw [hA, hsup, ENNReal.toReal_one, one_mul, htot, mul_inv, ← Real.exp_neg]
    field_simp [(Real.exp_pos (-1)).ne', Real.pi_pos.ne']; ring
  have hF_val : (boltzmannLIntegral β).toReal = Real.pi ^ 2 := by
    rw [hF_eq, ENNReal.toReal_ofReal (by positivity)]
  have hF_lt : boltzmannLIntegral β < ⊤ := hF_eq ▸ ENNReal.ofReal_lt_top
  have hsup_lt : boltzmannSup β < ⊤ := hsup ▸ ENNReal.one_lt_top
  have hA_lt : tbaCoupling P β < 1 := by rw [hA]; norm_num
  have hpt : ∀ {L : ℝ}, 0 < L →
      finiteVolFreeEnergy (tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β) L <
        -((boltzmannLIntegral β).toReal / (2 * Real.pi)) *
          (tbaCoupling P β / (1 - tbaCoupling P β)) ∧
      ((boltzmannLIntegral β).toReal / (2 * Real.pi)) *
        (tbaCoupling P β / (1 - tbaCoupling P β)) < |finiteVolFreeEnergy
          (tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β) L| :=
    fun {L} hL ↦ by
      have htba := finiteVolFreeEnergy_eq_tba P hmβ hφ_int hF_lt hsup_lt hA_lt hL
      have hf_le := htba.2.2.2.1; have hf_np := htba.2.2.2.2.1; rw [hF_val, neg_div] at hf_le
      have hpos : 0 < Real.pi ^ 2 / (2 * Real.pi) := by positivity
      rw [hF_val, hA, show (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 by norm_num]
      exact ⟨by linarith, by rw [abs_of_nonpos hf_np]; linarith⟩
  refine ⟨P, β, fun θ ↦ hPφ ▸ hφ_pos θ, hφ_int, hmβ, htoR.symm ▸ huc,
    fun x₁ x₂ θ ↦ by rw [congrFun htoR (x₁, θ), congrFun htoR (x₂, θ)]; exact hlip_x x₁ x₂ θ,
    hF_eq, hsup, hA, hCE, hA_eq, fun hL ↦ hpt hL, ?_⟩
  have hbdd : BddAbove (range fun L : {L : ℝ // 0 < L} ↦ |finiteVolFreeEnergy
      (tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β) L.1|) :=
    ⟨(boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)), by
      rintro _ ⟨L, rfl⟩; exact abs_finiteVolFreeEnergy_le P hmβ hφ_int hF_lt hsup_lt hA_lt L.2⟩
  exact (hpt zero_lt_one).2.trans_le (le_ciSup hbdd ⟨1, zero_lt_one⟩)

/-! ### 4. Macroscopic Coordinate Map and Saddle-Point Occupation Identities -/

/-- Macroscopic mean-field coordinate map $Y[\rho](\bar{x}, \theta) = \bar{x} +
\int_{\mathbb{R}^2} \rho(q)\, \psi_\theta(L(\bar{x} - q_1), \theta - q_2)\, \mathrm{d}q$. -/
def meanFieldY (P : BethePotential) (L : ℝ) (ρ : ℝ × ℝ → ℝ) (θ x : ℝ) : ℝ :=
  x + ∫ q : ℝ × ℝ, ρ q * partialTheta P (L * (x - q.1)) (θ - q.2)
@[simp] lemma meanFieldY_apply (P : BethePotential) (L : ℝ) (ρ : ℝ × ℝ → ℝ) (θ x : ℝ) :
    meanFieldY P L ρ θ x =
      x + ∫ q : ℝ × ℝ, ρ q * partialTheta P (L * (x - q.1)) (θ - q.2) := by rfl
private lemma aestronglyMeasurable_partialTheta_mul (P : BethePotential) (L θ x : ℝ)
    {ρ : ℝ × ℝ → ℝ} (hρ : AEStronglyMeasurable ρ volume) : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ ρ q * partialTheta P (L * (x - q.1)) (θ - q.2)) volume :=
  hρ.mul (((contDiff_partialTheta P).continuous.comp
    (((continuous_const.sub continuous_fst).const_mul L).prodMk
      (continuous_const.sub continuous_snd))).aestronglyMeasurable)
private lemma aestronglyMeasurable_mixedDeriv_mul (P : BethePotential) (L θ x : ℝ)
    {ρ : ℝ × ℝ → ℝ} (hρ : AEStronglyMeasurable ρ volume) : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ ρ q * mixedDeriv P (L * (x - q.1)) (θ - q.2)) volume :=
  hρ.mul (((continuous_mixedDeriv P).comp (((continuous_const.sub continuous_fst).const_mul
    L).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)
/-- Differentiation under the integral sign for `meanFieldY`, exhibiting the chain-rule factor $L$
in $\partial_{\bar{x}} Y[\rho](\bar{x}, \theta) = 1 + L \int \rho(q)\,
\psi_{x\theta}(L(\bar{x} - q_1), \theta - q_2)\, \mathrm{d}q$. -/
theorem hasDerivAt_meanFieldY (P : BethePotential) (L : ℝ) {ρ : ℝ × ℝ → ℝ} (θ x : ℝ)
    (hρ_meas : AEStronglyMeasurable ρ volume)
    (hF_int : Integrable (fun q : ℝ × ℝ ↦ ρ q * partialTheta P (L * (x - q.1)) (θ - q.2)))
    {bound : ℝ × ℝ → ℝ} (hb_int : Integrable bound) (hbound : ∀ (x' : ℝ) (q : ℝ × ℝ),
      |ρ q| * mixedDeriv P (L * (x' - q.1)) (θ - q.2) ≤ bound q) :
    Integrable (fun q : ℝ × ℝ ↦ ρ q * mixedDeriv P (L * (x - q.1)) (θ - q.2)) ∧
      HasDerivAt (meanFieldY P L ρ θ)
        (1 + L * ∫ q : ℝ × ℝ, ρ q * mixedDeriv P (L * (x - q.1)) (θ - q.2)) x := by
  let F (x' : ℝ) (q : ℝ × ℝ) : ℝ := ρ q * partialTheta P (L * (x' - q.1)) (θ - q.2)
  let G (x' : ℝ) (q : ℝ × ℝ) : ℝ := ρ q * mixedDeriv P (L * (x' - q.1)) (θ - q.2)
  let F' (x' : ℝ) (q : ℝ × ℝ) : ℝ := L * G x' q; have hG_int : Integrable (G x) := hb_int.mono'
    (aestronglyMeasurable_mixedDeriv_mul P L θ x hρ_meas) (Eventually.of_forall fun q ↦ by
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mixedDeriv_nonneg P _ _)]
      exact hbound x q)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (s := univ)
    Filter.univ_mem (Eventually.of_forall fun x' ↦
      aestronglyMeasurable_partialTheta_mul P L θ x' hρ_meas) hF_int
    ((aestronglyMeasurable_mixedDeriv_mul P L θ x hρ_meas).const_mul L)
    (Eventually.of_forall fun q x' _ ↦ by
      dsimp only [F', G]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mixedDeriv_nonneg P _ _)]
      exact mul_le_mul_of_nonneg_left (hbound x' q) (abs_nonneg L))
    (hb_int.const_mul |L|) (Eventually.of_forall fun q x' _ ↦ by
      have h1 := ((hasDerivAt_id x').sub_const q.1).const_mul L; have h2 :=
        ((hasDerivAt_partialTheta_left P (L * (x' - q.1)) (θ - q.2)).comp x' h1).const_mul (ρ q)
      exact h2.congr_deriv (by dsimp only [F', G]; ring))).2
  rw [integral_const_mul L (G x)] at hd_int; exact ⟨hG_int, (hasDerivAt_id x).add hd_int⟩
private def scalarEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toLinearMap := c • LinearMap.id; invFun v := c⁻¹ * v; left_inv v := (by simp [hc])
  right_inv v := (by simp [hc]); continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id
/-- Strict monotonicity, $C^1$-diffeomorphism, and $1$-Lipschitz inverse for `meanFieldY`. -/
theorem isContDiffDiffeomorph_meanFieldY (P : BethePotential) {L : ℝ} (hL : 0 ≤ L)
    {ρ : ℝ × ℝ → ℝ} (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_meas : AEStronglyMeasurable ρ volume)
    (θ : ℝ) (hF_int : ∀ x : ℝ,
      Integrable (fun q : ℝ × ℝ ↦ ρ q * partialTheta P (L * (x - q.1)) (θ - q.2)))
    {bound : ℝ × ℝ → ℝ} (hb_int : Integrable bound) (hbound : ∀ (x' : ℝ) (q : ℝ × ℝ),
      |ρ q| * mixedDeriv P (L * (x' - q.1)) (θ - q.2) ≤ bound q) :
    StrictMono (meanFieldY P L ρ θ) ∧ IsContDiffDiffeomorph ℝ 1 (meanFieldY P L ρ θ) ∧
      ∀ x₁ x₂ : ℝ, |x₁ - x₂| ≤ |meanFieldY P L ρ θ x₁ - meanFieldY P L ρ θ x₂| := by
  let g (x : ℝ) : ℝ := 1 + L * ∫ q : ℝ × ℝ, ρ q * mixedDeriv P (L * (x - q.1)) (θ - q.2)
  have hd : ∀ x : ℝ, HasDerivAt (meanFieldY P L ρ θ) (g x) x := fun x ↦
    (hasDerivAt_meanFieldY P L θ x hρ_meas (hF_int x) hb_int hbound).2
  have hg1 : ∀ x : ℝ, 1 ≤ g x := fun x ↦ by
    have hint : 0 ≤ ∫ q : ℝ × ℝ, ρ q * mixedDeriv P (L * (x - q.1)) (θ - q.2) :=
      integral_nonneg fun q ↦ mul_nonneg (hρ_nn q) (mixedDeriv_nonneg P _ _)
    dsimp only [g]; linarith [mul_nonneg hL hint]
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ zero_lt_one.trans_le (hg1 x)
  have hg_cont : Continuous g := continuous_const.add <| continuous_const.mul <|
    MeasureTheory.continuous_of_dominated
      (fun x ↦ aestronglyMeasurable_mixedDeriv_mul P L θ x hρ_meas)
      (fun x ↦ Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mixedDeriv_nonneg P _ _)]; exact hbound x q)
      hb_int (Eventually.of_forall fun q ↦ continuous_const.mul ((continuous_mixedDeriv P).comp
        (((continuous_id.sub continuous_const).const_mul L).prodMk continuous_const)))
  have hcd : ContDiff ℝ 1 (meanFieldY P L ρ θ) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hd x).differentiableAt,
      (funext fun x ↦ (hd x).deriv : deriv (meanFieldY P L ρ θ) = g) ▸ hg_cont⟩
  let e (x : ℝ) : ℝ ≃L[ℝ] ℝ := scalarEquiv (g x) (hg_pos x).ne'
  have he : ∀ x : ℝ, (e x : ℝ →L[ℝ] ℝ) = fderiv ℝ (meanFieldY P L ρ θ) x := fun x ↦ by
    rw [(hd x).hasFDerivAt.fderiv]; ext; simp [e, scalarEquiv]
  have hM : ∀ x : ℝ, ‖(e x).symm.toContinuousLinearMap‖ ≤ (1 : ℝ) := fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      have hinv : |(g x)⁻¹| ≤ 1 := by
        rw [abs_of_pos (inv_pos.mpr (hg_pos x))]; exact inv_le_one_of_one_le₀ (hg1 x)
      change |(g x)⁻¹ * v| ≤ 1 * |v|; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hinv (abs_nonneg v)
  obtain ⟨hdiffeo, hlip⟩ :=
    isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le le_rfl hcd he hM
  exact ⟨strictMono_of_deriv_pos fun x ↦ (hd x).deriv.symm ▸ hg_pos x, hdiffeo,
    fun x₁ x₂ ↦ by simpa [Real.norm_eq_abs] using hlip x₁ x₂⟩
/-- Global $C^1$-diffeomorphism of `meanFieldY` for integrable $\rho \ge 0$ under bounds. -/
theorem isContDiffDiffeomorph_meanFieldY_of_bdd (P : BethePotential) {L : ℝ} (hL : 0 ≤ L)
    {ρ : ℝ × ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ q, 0 ≤ ρ q) {C : ℝ}
    (hC : ∀ y u : ℝ, |partialTheta P y u| ≤ C ∧ mixedDeriv P y u ≤ C) (θ : ℝ) :
    StrictMono (meanFieldY P L ρ θ) ∧ IsContDiffDiffeomorph ℝ 1 (meanFieldY P L ρ θ) ∧
      ∀ x₁ x₂ : ℝ, |x₁ - x₂| ≤ |meanFieldY P L ρ θ x₁ - meanFieldY P L ρ θ x₂| :=
  isContDiffDiffeomorph_meanFieldY P hL hρ_nn hρ_int.aestronglyMeasurable θ
    (fun x ↦ (hρ_int.norm.mul_const (max C 0)).mono'
      (aestronglyMeasurable_partialTheta_mul P L θ x hρ_int.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC _ _).1.trans (le_max_left C 0)) (abs_nonneg _)))
    (hρ_int.norm.mul_const (max C 0))
    (fun _ _ ↦ mul_le_mul_of_nonneg_left ((hC _ _).2.trans (le_max_left C 0)) (abs_nonneg _))
/-- Global $C^1$-diffeomorphism of `meanFieldY` for compactly supported $\rho \ge 0$. -/
theorem isContDiffDiffeomorph_meanFieldY_of_hasCompactSupport (P : BethePotential) {L : ℝ}
    (hL : 0 ≤ L) {ρ : ℝ × ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ q, 0 ≤ ρ q)
    (hsupp : HasCompactSupport ρ) (θ : ℝ) :
    StrictMono (meanFieldY P L ρ θ) ∧ IsContDiffDiffeomorph ℝ 1 (meanFieldY P L ρ θ) ∧
      ∀ x₁ x₂ : ℝ, |x₁ - x₂| ≤ |meanFieldY P L ρ θ x₁ - meanFieldY P L ρ θ x₂| := by
  let K : Set (ℝ × ℝ) := tsupport ρ ∪ {(0, 0)}
  have hK : IsCompact K := hsupp.isCompact.union isCompact_singleton
  let g₁ : ℝ × ℝ → ℝ := fun q ↦ max |partialThetaPos P (θ - q.2)| |partialThetaNeg P (θ - q.2)|
  have hg₁_cont : Continuous g₁ :=
    (((contDiff_partialThetaPos P).continuous.comp (continuous_const.sub continuous_snd)).abs).max
      (((contDiff_partialThetaNeg P).continuous.comp (continuous_const.sub continuous_snd)).abs)
  obtain ⟨q₁, _, hq₁⟩ := hK.exists_isMaxOn ⟨(0, 0), mem_union_right _ rfl⟩ hg₁_cont.continuousOn
  let K₂ : Set (ℝ × ℝ) := Icc (-P.ε) P.ε ×ˢ ((fun q : ℝ × ℝ ↦ θ - q.2) '' K)
  have hK₂ : IsCompact K₂ := isCompact_Icc.prod (hK.image (continuous_const.sub continuous_snd))
  obtain ⟨z₀, _, hz₀⟩ := hK₂.exists_isMaxOn
    ⟨(0, θ - 0), ⟨by constructor <;> linarith [P.ε_pos], ⟨(0, 0), mem_union_right _ rfl, rfl⟩⟩⟩
    (continuous_mixedDeriv P).continuousOn
  refine isContDiffDiffeomorph_meanFieldY P hL hρ_nn hρ_int.aestronglyMeasurable θ
    (fun x ↦ (hρ_int.norm.mul_const (max (g₁ q₁) 0)).mono'
      (aestronglyMeasurable_partialTheta_mul P L θ x hρ_int.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        simp only [Real.norm_eq_abs, abs_mul]; by_cases hq : q ∈ tsupport ρ
        · have hneg : -g₁ q ≤ partialThetaNeg P (θ - q.2) :=
            neg_le.mp ((le_abs_self _).trans ((abs_neg _).le.trans (le_max_right _ _)))
          have habs : |partialTheta P (L * (x - q.1)) (θ - q.2)| ≤ g₁ q := abs_le.mpr
            ⟨hneg.trans (partialThetaNeg_le_partialTheta P _ _), (partialTheta_le_partialThetaPos
              P _ _).trans ((le_abs_self _).trans (le_max_left _ _))⟩
          exact mul_le_mul_of_nonneg_left
            (habs.trans ((hq₁ (mem_union_left _ hq)).trans (le_max_left _ 0))) (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hq]))
    (hρ_int.norm.mul_const (mixedDeriv P z₀.1 z₀.2)) (fun x' q ↦ by
      by_cases hq : q ∈ tsupport ρ
      · by_cases hx : P.ε ≤ |L * (x' - q.1)|
        · rw [mixedDeriv_eq_zero_of_abs_ge P _ hx, mul_zero]
          exact mul_nonneg (abs_nonneg _) (mixedDeriv_nonneg P z₀.1 z₀.2)
        · have hmem : (L * (x' - q.1), θ - q.2) ∈ K₂ :=
            ⟨abs_le.mp (le_of_not_ge hx), ⟨q, mem_union_left _ hq, rfl⟩⟩
          exact mul_le_mul_of_nonneg_left (hz₀ hmem) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hq])
/-- Saddle-point occupation function $\rho_{\mathrm{n}}(\bar{x}, \theta) = 2\pi
\rho_{\mathrm{e}}(\bar{x}, \theta) / (1 + \int_{\mathbb{R}} \rho_{\mathrm{e}}(\bar{x}, \theta')
\varphi(\theta - \theta')\, \mathrm{d}\theta')$. -/
def occupationFun (φ : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  2 * Real.pi * ρ (x, θ) / (1 + ∫ θ' : ℝ, ρ (x, θ') * φ (θ - θ'))
@[simp] lemma occupationFun_apply (φ : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (x θ : ℝ) : occupationFun φ ρ x θ =
    2 * Real.pi * ρ (x, θ) / (1 + ∫ θ' : ℝ, ρ (x, θ') * φ (θ - θ')) := by rfl
/-- Equivalence between the saddle-point Euler–Lagrange equation for $\rho_{\mathrm{e}}$ and the
decoupled local TBA equation for `occupationFun`. -/
theorem eulerLagrange_iff_occupationFun_lda (φ : ℝ → ℝ) (ρ β₀ : ℝ × ℝ → ℝ) (x θ : ℝ)
    (hρ : 0 < ρ (x, θ)) (hden : 0 < 1 + ∫ θ' : ℝ, ρ (x, θ') * φ (θ - θ')) :
    0 = Real.log (ρ (x, θ) * Real.exp (β₀ (x, θ)) / (1 + ∫ θ' : ℝ, ρ (x, θ') * φ (θ - θ'))) -
        (∫ θ' : ℝ, φ (θ - θ') * (ρ (x, θ') / (1 + ∫ θ'' : ℝ, ρ (x, θ'') * φ (θ' - θ'')))) ↔
      occupationFun φ ρ x θ *
          Real.exp (-∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ - θ') * occupationFun φ ρ x θ') =
        2 * Real.pi * Real.exp (-β₀ (x, θ)) := by
  let D : ℝ := 1 + ∫ θ' : ℝ, ρ (x, θ') * φ (θ - θ')
  let I : ℝ := ∫ θ' : ℝ, φ (θ - θ') * (ρ (x, θ') / (1 + ∫ θ'' : ℝ, ρ (x, θ'') * φ (θ' - θ'')))
  have hI_eq : (∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ - θ') * occupationFun φ ρ x θ') = I :=
    integral_congr_ae (Eventually.of_forall fun θ' ↦ by
      dsimp only; rw [occupationFun_apply]; field_simp [Real.pi_pos.ne'])
  let Q : ℝ := ρ (x, θ) / D; have harg_pos : 0 < ρ (x, θ) * Real.exp (β₀ (x, θ)) / D :=
    div_pos (mul_pos hρ (Real.exp_pos _)) hden
  change 0 = Real.log (ρ (x, θ) * Real.exp (β₀ (x, θ)) / D) - I ↔ _
  rw [hI_eq, occupationFun_apply,
    show 2 * Real.pi * ρ (x, θ) / D = 2 * Real.pi * Q by dsimp only [Q]; ring]; constructor
  · intro h0; have hexp : Q * Real.exp (β₀ (x, θ)) = Real.exp I := by
      have := congrArg Real.exp
        (show Real.log (ρ (x, θ) * Real.exp (β₀ (x, θ)) / D) = I by linarith)
      rw [Real.exp_log harg_pos] at this
      exact (show Q * Real.exp (β₀ (x, θ)) = ρ (x, θ) * Real.exp (β₀ (x, θ)) / D by
        dsimp only [Q]; ring).trans this
    calc 2 * Real.pi * Q * Real.exp (-I)
      _ = 2 * Real.pi * (Q * Real.exp (β₀ (x, θ)) * Real.exp (-β₀ (x, θ))) * Real.exp (-I) := by
          rw [mul_assoc Q, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = 2 * Real.pi * (Real.exp I * Real.exp (-I)) * Real.exp (-β₀ (x, θ)) := by rw [hexp]; ring
      _ = 2 * Real.pi * Real.exp (-β₀ (x, θ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · intro hlda; have hQe : Q * Real.exp (-I) = Real.exp (-β₀ (x, θ)) :=
      mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (by linarith)
    have hexp : ρ (x, θ) * Real.exp (β₀ (x, θ)) / D = Real.exp I := by
      calc ρ (x, θ) * Real.exp (β₀ (x, θ)) / D
        _ = (Q * Real.exp (-I)) * Real.exp (β₀ (x, θ)) * Real.exp I := by
            rw [show Q * Real.exp (-I) * Real.exp (β₀ (x, θ)) * Real.exp I =
              Q * (Real.exp (-I) * Real.exp I) * Real.exp (β₀ (x, θ)) by ring,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; dsimp only [Q]; ring
        _ = Real.exp I := by rw [hQe, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hexp, Real.log_exp, sub_self]
end Papers.arxiv_2312_14855

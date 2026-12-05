module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2305_00275.TrialSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sobolev Embedding of `W_N`, Variational Agreement, and Spectral Stiffness Matrices

Formalization of the Sobolev embedding `W_N ↪ H¹₀(V_min, V_F)`, piecewise integration-by-parts
agreement between the strong spectral residual and `variationalForm`, and the discrete spectral
matrices `Ŝ, Â, B̂, Ĉ` shared by Sections 3 and 4 of Pei Zhang, Yanli Wang, and Zhennan Zhou,
*A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
networks with learning rules* (`arXiv:2305.00275v1`), proved under standard Lean axioms:

- Continuous linear embedding `trialToH1ZeroCLM : (Fin (2N + 3) → ℝ) →L[ℝ] H¹₀(V_min, V_F)`
  realizing `W_N ⊆ H¹₀(V_min, V_F)` and piecewise integration-by-parts agreement
  `trialResidual_piecewise_integral_eq_variationalForm` (`scheme.tex`, lines 16, 27).
- Spectral mass, drift, convection, and diffusion matrices `massMatrixS`, `driftMatrixA`,
  `convMatrixB`, and `diffMatrixC` (`scheme.tex`, Eq. (3.28); `NNLIF_lr.tex`, line 140), with
  piecewise polynomial integral formulas and exact vanishing against constant test functions
  (`scheme.tex`, Eq. (3.32)).

## Main declarations

- `Papers.arxiv_2305_00275.trialBasisH1Zero`, `Papers.arxiv_2305_00275.trialToH1ZeroCLM`,
  `Papers.arxiv_2305_00275.h1Eval_trialToH1ZeroCLM`,
  `Papers.arxiv_2305_00275.trialToH1ZeroCLM_injective`,
  `Papers.arxiv_2305_00275.strongTrialResidual`,
  `Papers.arxiv_2305_00275.trialResidual_piecewise_integral_eq_variationalForm`.
- `Papers.arxiv_2305_00275.massMatrixS`, `Papers.arxiv_2305_00275.driftMatrixA`,
  `Papers.arxiv_2305_00275.convMatrixB`, `Papers.arxiv_2305_00275.diffMatrixC`,
  `Papers.arxiv_2305_00275.integral_deriv_mul_id_trialBasis_eq_zero`,
  `Papers.arxiv_2305_00275.integral_deriv_trialBasis_eq_zero`,
  `Papers.arxiv_2305_00275.integral_deriv_deriv_trialBasis_eq_zero`.

## Source correspondence

- `scheme.tex`:
  - Line 16 and line 27 (`W ⊆ H¹₀` and variational agreement): `trialToH1ZeroCLM`,
    `trialResidual_piecewise_integral_eq_variationalForm`.
  - Eq. (3.28) (`\label{eq:Matrix2}`, lines 304–312) and Eq. (3.32) (`\label{eq:integral}`,
    lines 376–381): `massMatrixS`, `driftMatrixA`, `convMatrixB`, `diffMatrixC`,
    `integral_deriv_mul_id_trialBasis_eq_zero`, `integral_deriv_trialBasis_eq_zero`,
    `integral_deriv_deriv_trialBasis_eq_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology Polynomial

/-! ### Private Piecewise-Polynomial Sobolev Helpers -/

private def piecewisePoly (V_R : ℝ) (pL pR : ℝ[X]) (v : ℝ) : ℝ :=
  if v < V_R then pL.eval v else pR.eval v

private lemma piecewisePoly_of_lt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : v < V_R) :
    piecewisePoly V_R pL pR v = pL.eval v := by simp [piecewisePoly, hv]
private lemma piecewisePoly_of_ge {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : V_R ≤ v) :
    piecewisePoly V_R pL pR v = pR.eval v := by simp [piecewisePoly, not_lt.2 hv]

private lemma trialCombination_eq_piecewisePoly (V_min V_R V_F : ℝ) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) :
    trialCombination V_min V_R V_F N uHat =
      piecewisePoly V_R (trialCombLeftPoly V_min V_R N uHat)
        (trialCombRightPoly V_R V_F N uHat) :=
  funext (trialCombination_apply_eq_ite V_min V_R V_F N uHat)

private lemma continuous_piecewisePoly {V_R : ℝ} {pL pR : ℝ[X]}
    (hcont : pL.eval V_R = pR.eval V_R) : Continuous (piecewisePoly V_R pL pR) := by
  have heq : piecewisePoly V_R pL pR = fun v ↦ if V_R ≤ v then pR.eval v else pL.eval v := by
    ext v; by_cases hv : v < V_R <;> simp [piecewisePoly, hv, le_of_not_gt, not_le_of_gt]
  rw [heq]; refine continuous_if_le continuous_const continuous_id pR.continuousOn
    pL.continuousOn fun v (hv : V_R = v) ↦ ?_
  rw [← hv, hcont]

private lemma hasDerivAt_piecewisePoly_of_lt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : v < V_R) :
    HasDerivAt (piecewisePoly V_R pL pR) (pL.derivative.eval v) v :=
  (pL.hasDerivAt v).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds hv] with w hw using piecewisePoly_of_lt pL pR hw)
private lemma hasDerivAt_piecewisePoly_of_gt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : V_R < v) :
    HasDerivAt (piecewisePoly V_R pL pR) (pR.derivative.eval v) v :=
  (pR.hasDerivAt v).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hv] with w hw using piecewisePoly_of_ge pL pR hw.le)

private lemma memLp_piecewisePoly (V_R a b : ℝ) (p : ENNReal) (qL qR : ℝ[X]) :
    MemLp (piecewisePoly V_R qL qR) p (volume.restrict (Ioo a b)) := by
  have h1 := (qL.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume) (K := Icc a b)
    (s := Ioo a b) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p).mono_measure
    (Measure.restrict_le_self (μ := volume.restrict (Ioo a b)) (s := Iio V_R))
  have h2 := (qR.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume) (K := Icc a b)
    (s := Ioo a b) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p).mono_measure
    (Measure.restrict_le_self (μ := volume.restrict (Ioo a b)) (s := (Iio V_R)ᶜ))
  exact (MemLp.piecewise measurableSet_Iio.nullMeasurableSet h1 h2).ae_eq
    (Eventually.of_forall fun _ ↦ by simp [Set.piecewise, piecewisePoly])

private lemma absolutelyContinuousOnInterval_piecewisePoly {a b V_R : ℝ} (hab : a ≤ b)
    {pL pR : ℝ[X]} (hcont : pL.eval V_R = pR.eval V_R) :
    AbsolutelyContinuousOnInterval (piecewisePoly V_R pL pR) a b := by
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (f' := piecewisePoly V_R pL.derivative pR.derivative)
    (continuous_piecewisePoly hcont).continuousOn (Set.countable_singleton V_R) ?_
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      ((memLp_piecewisePoly V_R a b 1 pL.derivative pR.derivative).integrable le_rfl))
  rintro v ⟨_, hvne : v ≠ V_R⟩
  rcases lt_trichotomy v V_R with hlt | rfl | hgt
  · exact (hasDerivAt_piecewisePoly_of_lt pL pR hlt).congr_deriv (piecewisePoly_of_lt _ _ hlt).symm
  · exact (hvne rfl).elim
  · exact (hasDerivAt_piecewisePoly_of_gt pL pR hgt).congr_deriv
      (piecewisePoly_of_ge _ _ hgt.le).symm

private lemma deriv_piecewisePoly_ae (V_R : ℝ) (pL pR : ℝ[X]) :
    ∀ᵐ v ∂volume,
      deriv (piecewisePoly V_R pL pR) v = piecewisePoly V_R pL.derivative pR.derivative v := by
  filter_upwards [Measure.ae_ne volume V_R] with v hv
  rcases lt_trichotomy v V_R with hlt | rfl | hgt
  · rw [(hasDerivAt_piecewisePoly_of_lt pL pR hlt).deriv, piecewisePoly_of_lt _ _ hlt]
  · exact (hv rfl).elim
  · rw [(hasDerivAt_piecewisePoly_of_gt pL pR hgt).deriv, piecewisePoly_of_ge _ _ hgt.le]

/-! ### Sobolev Embedding `W_N ↪ H¹₀(V_min, V_F)` and Variational Agreement -/

private lemma exists_trialComb_h1Zero {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    ∃ u : H1ZeroSpace V_min V_F, ∀ v ∈ Icc V_min V_F,
      h1Eval (hL.trans hR) (u : H1Space V_min V_F) v = trialCombination V_min V_R V_F N uHat v := by
  have hV := hL.trans hR
  let pL := trialCombLeftPoly V_min V_R N uHat
  let pR := trialCombRightPoly V_R V_F N uHat
  have hcont := trialCombPoly_eval_V_R_eq hL hR N uHat
  have hderiv : deriv (piecewisePoly V_R pL pR) =ᵐ[volume.restrict (Ioo V_min V_F)]
      piecewisePoly V_R pL.derivative pR.derivative :=
    ae_restrict_of_ae (deriv_piecewisePoly_ae V_R pL pR)
  obtain ⟨u, hval, _⟩ :=
    (absolutelyContinuousOnInterval_piecewisePoly hV.le hcont).exists_w1p_value_gradient_ae_eq
      (p := 2) ((memLp_piecewisePoly V_R V_min V_F 2 pL.derivative pR.derivative).ae_eq hderiv.symm)
  let w : C(Icc V_min V_F, ℝ) := ⟨_, (continuous_piecewisePoly hcont).continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hV u = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hV u w).2
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with v hv hmem
    rw [projIcc_of_mem hV.le (Ioo_subset_Icc_self hmem), hv]; rfl
  have heval : ∀ v ∈ Icc V_min V_F, h1Eval hV u v = trialCombination V_min V_R V_F N uHat v :=
    fun v hv ↦ by rw [h1Eval_of_mem_Icc hV u hv, hrep, trialCombination_eq_piecewisePoly]; rfl
  exact ⟨⟨u, (mem_h1ZeroSubmodule_iff_endpoints_eq_zero hV u).2
    ⟨by rw [heval V_min ⟨le_rfl, hV.le⟩, trialCombination_apply_V_min hL hR],
     by rw [heval V_F ⟨hV.le, le_rfl⟩, trialCombination_apply_V_F hL hR]⟩⟩, heval⟩

/-- Canonical `H¹₀(V_min, V_F)` lift of the `k`-th trial basis function `ψ_k`. -/
def trialBasisH1Zero {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ)
    (k : Fin (2 * N + 3)) : H1ZeroSpace V_min V_F :=
  Classical.choose (exists_trialComb_h1Zero hL hR N (Pi.single k 1))

/-- Canonical continuous linear embedding `(Fin (2N+3) → ℝ) →L[ℝ] H¹₀(V_min, V_F)` realizing
`W_N ⊆ H¹₀(V_min, V_F)` (`scheme.tex` line 16). -/
def trialToH1ZeroCLM {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) :
    (Fin (2 * N + 3) → ℝ) →L[ℝ] H1ZeroSpace V_min V_F :=
  ∑ k : Fin (2 * N + 3), (ContinuousLinearMap.proj k).smulRight (trialBasisH1Zero hL hR N k)

/-- Continuous representative of `trialToH1ZeroCLM hL hR N uHat` on `[V_min, V_F]` equals
`trialCombination V_min V_R V_F N uHat`. -/
theorem h1Eval_trialToH1ZeroCLM {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) {v : ℝ} (hv : v ∈ Icc V_min V_F) :
    h1Eval (hL.trans hR) (trialToH1ZeroCLM hL hR N uHat : H1Space V_min V_F) v =
      trialCombination V_min V_R V_F N uHat v := by
  have hV := hL.trans hR
  have hcoe : (trialToH1ZeroCLM hL hR N uHat : H1Space V_min V_F) =
      ∑ k, uHat k • (trialBasisH1Zero hL hR N k : H1Space V_min V_F) := by simp [trialToH1ZeroCLM]
  have hspec : ∀ k, h1Eval hV (trialBasisH1Zero hL hR N k : H1Space V_min V_F) v =
      trialBasis V_min V_R V_F N k v := fun k ↦
    ((Classical.choose_spec (exists_trialComb_h1Zero hL hR N (Pi.single k 1))) v hv).trans
      (by simp)
  rw [hcoe, h1Eval_of_mem_Icc hV _ hv, map_sum]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, map_smul, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, ← h1Eval_of_mem_Icc hV _ hv, hspec, trialCombination_def]

/-- Injectivity of `trialToH1ZeroCLM hL hR N`. -/
theorem trialToH1ZeroCLM_injective {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) : Function.Injective (trialToH1ZeroCLM hL hR N) := by
  intro u₁ u₂ h
  have h0 : trialToH1ZeroCLM hL hR N (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  refine sub_eq_zero.1 (funext <| Fintype.linearIndependent_iff.1
    (linearIndependent_trialBasis_restrict_Icc hL hR N) (u₁ - u₂) ?_)
  ext ⟨v, hv⟩
  have heval := h1Eval_trialToH1ZeroCLM hL hR N (u₁ - u₂) hv
  rw [h0] at heval; simpa [trialCombination_def, Finset.sum_apply] using heval.symm

/-- Almost-everywhere agreement of `W1p.value (trialToH1ZeroCLM hL hR N uHat)` with
`trialCombination` on `(V_min, V_F)`. -/
theorem value_trialToH1ZeroCLM_ae {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    TauCeti.W1p.value (trialToH1ZeroCLM hL hR N uHat : H1Space V_min V_F) =ᵐ[
      volume.restrict (Ioo V_min V_F)] trialCombination V_min V_R V_F N uHat := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (hL.trans hR)
    (trialToH1ZeroCLM hL hR N uHat : H1Space V_min V_F), ae_restrict_mem measurableSet_Ioo] with
    v hv hmem
  rw [hv, ← h1Eval_def, h1Eval_trialToH1ZeroCLM hL hR N uHat (Ioo_subset_Icc_self hmem)]

private lemma gradient_trialToH1ZeroCLM_ae {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    TauCeti.W1p.gradient (trialToH1ZeroCLM hL hR N uHat : H1Space V_min V_F) =ᵐ[
      volume.restrict (Ioo V_min V_F)]
      piecewisePoly V_R (trialCombLeftPoly V_min V_R N uHat).derivative
        (trialCombRightPoly V_R V_F N uHat).derivative := by
  have hV := hL.trans hR
  let U : H1Space V_min V_F := trialToH1ZeroCLM hL hR N uHat
  filter_upwards [ae_restrict_of_ae (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hV U),
    ae_restrict_of_ae (deriv_piecewisePoly_ae V_R (trialCombLeftPoly V_min V_R N uHat)
      (trialCombRightPoly V_R V_F N uHat)), ae_restrict_mem measurableSet_Ioo] with v hvU hvP hmem
  have hd : HasDerivAt (piecewisePoly V_R (trialCombLeftPoly V_min V_R N uHat)
      (trialCombRightPoly V_R V_F N uHat)) (TauCeti.W1p.gradient U v) v := by
    refine (hvU (by rw [uIoc_of_le hV.le]; exact Ioo_subset_Ioc_self hmem)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with w hw
    rw [← trialCombination_eq_piecewisePoly,
      ← h1Eval_trialToH1ZeroCLM hL hR N uHat (Ioo_subset_Icc_self hw), h1Eval_def]
  rw [← hd.deriv, hvP]

/-- Strong Fokker-Planck residual `𝓛 p_N(v, t) = ∂_t p_N + ∂_v(h p_N) - a(N) ∂_{vv} p_N` of a
trial trajectory `uHat` (`scheme.tex` lines 10–12, 198). -/
def strongTrialResidual (V_min V_R V_F a₀ a₁ b : ℝ) (N : ℕ) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) (v t : ℝ) : ℝ :=
  let p : ℝ → ℝ → ℝ := fun w s ↦ trialCombination V_min V_R V_F N (uHat s) w
  let N_t : ℝ := firingRate V_F a₀ a₁ p t
  derivWithin (fun s ↦ p v s) timeDom t +
    deriv (fun w ↦ driftCoeff b N_t w * p w t) v -
    diffusionCoeff a₀ a₁ N_t * deriv (deriv (fun w ↦ p w t)) v

lemma strongTrialResidual_def (V_min V_R V_F a₀ a₁ b : ℝ) (N : ℕ) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) (v t : ℝ) :
    strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t =
      let p : ℝ → ℝ → ℝ := fun w s ↦ trialCombination V_min V_R V_F N (uHat s) w
      let N_t : ℝ := firingRate V_F a₀ a₁ p t
      derivWithin (fun s ↦ p v s) timeDom t +
        deriv (fun w ↦ driftCoeff b N_t w * p w t) v -
        diffusionCoeff a₀ a₁ N_t * deriv (deriv (fun w ↦ p w t)) v := by rfl

private lemma integral_poly_deriv_mul_h1Eval {V_min V_F α β : ℝ} (hV : V_min < V_F)
    (hα : V_min ≤ α) (hαβ : α ≤ β) (hβ : β ≤ V_F) (Q : ℝ[X]) (φ : H1Space V_min V_F) :
    ∫ v in α..β, Q.derivative.eval v * h1Eval hV φ v =
      Q.eval β * h1Eval hV φ β - Q.eval α * h1Eval hV φ α -
        ∫ v in α..β, Q.eval v * TauCeti.W1p.gradient φ v := by
  have hΦ_eq : h1Eval hV φ = fun t ↦ TauCeti.W1p.intervalRepresentativeL hV φ
      (projIcc V_min V_F hV.le t) := funext (h1Eval_def hV φ)
  have hΦ_ac : AbsolutelyContinuousOnInterval (h1Eval hV φ) α β :=
    hΦ_eq ▸ (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hV φ).mono
      (by rw [uIcc_of_le hαβ, uIcc_of_le hV.le]; exact Icc_subset_Icc hα hβ)
  have hQ_ac : AbsolutelyContinuousOnInterval (fun v ↦ Q.eval v) α β :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable Q.continuousOn
      countable_empty (fun v _ ↦ Q.hasDerivAt v) (Q.derivative.continuous.intervalIntegrable α β)
  have hΦ_der : ∀ᵐ v, v ∈ uIoc α β → HasDerivAt (h1Eval hV φ) (TauCeti.W1p.gradient φ v) v := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hV φ] with v hv hmem
    rw [hΦ_eq]; apply hv
    rw [uIoc_of_le hV.le]; rw [uIoc_of_le hαβ] at hmem; exact Ioc_subset_Ioc hα hβ hmem
  simpa only [mul_comm] using
    AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hΦ_ac hQ_ac
      hΦ_der (Eventually.of_forall fun v _ ↦ Q.hasDerivAt v)

private lemma piecewise_integral_eq_of_ae {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (qL qR : ℝ[X]) {F G : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Ioo V_min V_F)))
    (hG : ∀ᵐ v ∂volume.restrict (Ioo V_min V_F), piecewisePoly V_R qL qR v * F v = G v) :
    IntervalIntegrable G volume V_min V_F ∧
      (∫ v in V_min..V_R, qL.eval v * F v) + (∫ v in V_R..V_F, qR.eval v * F v) =
        ∫ v in V_min..V_F, G v := by
  have hV := hL.trans hR
  have hpw : IntervalIntegrable (fun v ↦ piecewisePoly V_R qL qR v * F v) volume V_min V_F :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hV.le).2
      ((memLp_piecewisePoly V_R V_min V_F 2 qL qR).integrable_mul hF)
  have hae : (fun v ↦ piecewisePoly V_R qL qR v * F v) =ᵐ[volume.restrict (uIoc V_min V_F)] G := by
    rwa [uIoc_of_le hV.le, ← restrict_Ioo_eq_restrict_Ioc]
  have h1 : (∫ v in V_min..V_R, qL.eval v * F v) =
      ∫ v in V_min..V_R, piecewisePoly V_R qL qR v * F v := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume V_R] with v hv hmem
    rw [uIoc_of_le hL.le] at hmem; rw [piecewisePoly_of_lt _ _ (lt_of_le_of_ne hmem.2 hv)]
  have h2 : (∫ v in V_R..V_F, qR.eval v * F v) =
      ∫ v in V_R..V_F, piecewisePoly V_R qL qR v * F v :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hmem ↦ by
      rw [uIoc_of_le hR.le] at hmem; rw [piecewisePoly_of_ge _ _ hmem.1.le])
  refine ⟨hpw.congr_ae hae, ?_⟩
  rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals
    (hpw.mono_set (by rw [uIcc_of_le hL.le, uIcc_of_le hV.le]; exact Icc_subset_Icc le_rfl hR.le))
    (hpw.mono_set (by rw [uIcc_of_le hR.le, uIcc_of_le hV.le]; exact Icc_subset_Icc hL.le le_rfl))]
  exact intervalIntegral.integral_congr_ae_restrict hae

/-- Integration-by-parts agreement (`scheme.tex` line 27): for any differentiable-in-time trial
trajectory `uHat` and any test function `φ ∈ H¹(V_min, V_F)`, the piecewise strong residual
integral equals `variationalForm`. -/
theorem trialResidual_piecewise_integral_eq_variationalForm {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (a₀ a₁ b : ℝ) (N : ℕ) (timeDom : Set ℝ)
    (uHat : ℝ → Fin (2 * N + 3) → ℝ) {t : ℝ} (huHat : DifferentiableWithinAt ℝ uHat timeDom t)
    (ht : UniqueDiffWithinAt ℝ timeDom t) (φ : H1Space V_min V_F) :
    (∫ v in V_min..V_R,
        strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t *
          h1Eval (hL.trans hR) φ v) +
      (∫ v in V_R..V_F,
        strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t *
          h1Eval (hL.trans hR) φ v) =
      variationalForm (hL.trans hR) V_R a₀ a₁ b timeDom
        (fun s ↦ trialToH1ZeroCLM hL hR N (uHat s)) t φ := by
  have hV := hL.trans hR
  let u : ℝ → H1ZeroSpace V_min V_F := fun s ↦ trialToH1ZeroCLM hL hR N (uHat s)
  let ut : H1ZeroSpace V_min V_F := derivWithin u timeDom t
  let p : ℝ → ℝ → ℝ := fun w s ↦ trialCombination V_min V_R V_F N (uHat s) w
  let uHat' : Fin (2 * N + 3) → ℝ := derivWithin uHat timeDom t
  have hut : ut = trialToH1ZeroCLM hL hR N uHat' :=
    ((trialToH1ZeroCLM hL hR N).hasFDerivAt.comp_hasDerivWithinAt t
      huHat.hasDerivWithinAt).derivWithin ht
  have hpt : ∀ v, derivWithin (fun s ↦ p v s) timeDom t =
      trialCombination V_min V_R V_F N uHat' v := fun v ↦ by
    simp only [p, trialCombination_def]
    exact (HasDerivWithinAt.fun_sum fun k _ ↦
      (((ContinuousLinearMap.proj k).hasFDerivAt.comp_hasDerivWithinAt t
        huHat.hasDerivWithinAt).mul_const _).congr_deriv
        (by rw [← huHat.hasDerivWithinAt.derivWithin ht]; rfl)).derivWithin ht
  have hslope_def : boundarySlopeVF V_F p t =
      derivWithin (trialCombination V_min V_R V_F N (uHat t)) (Iic V_F) V_F :=
    boundarySlopeVF_def V_F p t
  have hslope_eq : derivWithin (h1Eval hV (u t : H1Space V_min V_F)) (Iic V_F) V_F =
      boundarySlopeVF V_F p t := by
    rw [hslope_def]; refine Filter.EventuallyEq.derivWithin_eq ?_
      (h1Eval_trialToH1ZeroCLM hL hR N (uHat t) ⟨hV.le, le_rfl⟩)
    rw [eventuallyEq_nhdsWithin_iff]; filter_upwards [Ioi_mem_nhds hV] with v hv hvF
    exact h1Eval_trialToH1ZeroCLM hL hR N (uHat t) ⟨hv.le, hvF⟩
  let slopeVF := boundarySlopeVF V_F p t
  let N_t := firingRateFromSlope a₀ a₁ slopeVF
  let a_t := diffusionCoeff a₀ a₁ N_t
  let driftP : ℝ[X] := -X + C (b * N_t)
  let pL := trialCombLeftPoly V_min V_R N (uHat t)
  let pR := trialCombRightPoly V_R V_F N (uHat t)
  let pLt := trialCombLeftPoly V_min V_R N uHat'
  let pRt := trialCombRightPoly V_R V_F N uHat'
  have hbranch : ∀ {α β : ℝ} (hαβ : α < β) (qt q : ℝ[X]),
      (∀ v ∈ Ioo α β, p v t = q.eval v ∧ trialCombination V_min V_R V_F N uHat' v = qt.eval v) →
      ∫ v in α..β,
        strongTrialResidual V_min V_R V_F a₀ a₁ b N timeDom uHat v t * h1Eval hV φ v =
      (∫ v in α..β, qt.eval v * h1Eval hV φ v) +
        (∫ v in α..β, (driftP * q).derivative.eval v * h1Eval hV φ v) -
        a_t * ∫ v in α..β, q.derivative.derivative.eval v * h1Eval hV φ v := by
    intro α β hαβ qt q hpq
    have hintP : ∀ Q : ℝ[X], IntervalIntegrable (fun v ↦ Q.eval v * h1Eval hV φ v) volume α β :=
      fun Q ↦ (Q.continuous.mul (continuous_h1Eval hV φ)).intervalIntegrable α β
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hintP _) (hintP _),
      ← intervalIntegral.integral_sub ((hintP _).add (hintP _)) ((hintP _).const_mul a_t)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume β] with v hvβ hmem
    rw [uIoc_of_le hαβ.le] at hmem
    have hv : v ∈ Ioo α β := ⟨hmem.1, lt_of_le_of_ne hmem.2 hvβ⟩
    have hd1 : deriv (fun w ↦ driftCoeff b N_t w * p w t) v = (driftP * q).derivative.eval v :=
      (((driftP * q).hasDerivAt v).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
        simp [(hpq w hw).1, driftP, driftCoeff_def])).deriv
    have hd2 : deriv (deriv (fun w ↦ p w t)) v = q.derivative.derivative.eval v :=
      ((q.derivative.hasDerivAt v).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
        exact (((q.hasDerivAt w).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz using (hpq z hz).1)).deriv))).deriv
    rw [strongTrialResidual_def]; dsimp only; rw [firingRate_def, hpt v, (hpq v hv).2, hd1, hd2]
    ring
  have hIL := hbranch hL pLt pL fun v hv ↦
    ⟨by dsimp only [p, pL]; rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_lt _ _ hv.2],
     by rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_lt _ _ hv.2]⟩
  have hIR := hbranch hR pRt pR fun v hv ↦
    ⟨by dsimp only [p, pR]; rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_ge _ _ hv.1.le],
     by rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_ge _ _ hv.1.le]⟩
  rw [hIL, hIR, integral_poly_deriv_mul_h1Eval hV le_rfl hL.le hR.le (driftP * pL) φ,
    integral_poly_deriv_mul_h1Eval hV hL.le hR.le le_rfl (driftP * pR) φ,
    integral_poly_deriv_mul_h1Eval hV le_rfl hL.le hR.le pL.derivative φ,
    integral_poly_deriv_mul_h1Eval hV hL.le hR.le le_rfl pR.derivative φ]
  have hpL_min : pL.eval V_min = 0 := (trialCombLeftPoly_eval hL N (uHat t)).1
  have hpR_F : pR.eval V_F = 0 := (trialCombRightPoly_eval hR N (uHat t)).2
  have hpLR : pL.eval V_R = pR.eval V_R := trialCombPoly_eval_V_R_eq hL hR N (uHat t)
  obtain ⟨hdpL_min, hdpL_R, hdpR_R, hdpR_F0⟩ := trialCombPoly_deriv_eval hL hR N (uHat t)
  change pL.derivative.eval V_min = 0 at hdpL_min
  have hdpR_F : pR.derivative.eval V_F = slopeVF :=
    hdpR_F0.trans (derivWithin_trialCombination_V_F hR N (uHat t)).symm |>.trans hslope_def.symm
  have hdpLR : pL.derivative.eval V_R = pR.derivative.eval V_R - slopeVF := by
    rw [hdpL_R, hdpR_R, ← hdpR_F, hdpR_F0]; ring
  have hmemΦ : MemLp (h1Eval hV φ) 2 (volume.restrict (Ioo V_min V_F)) :=
    (continuous_h1Eval hV φ).continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      (K := Icc V_min V_F) (s := Ioo V_min V_F) isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨hInt1, hsum_t⟩ := piecewise_integral_eq_of_ae hL hR pLt pRt hmemΦ
    (G := fun v ↦ TauCeti.W1p.value (ut : H1Space V_min V_F) v * h1Eval hV φ v) (by
      filter_upwards [hut ▸ value_trialToH1ZeroCLM_ae hL hR N uHat'] with v hv
      rw [hv, trialCombination_eq_piecewisePoly])
  obtain ⟨hInt2, hsum_drift⟩ := piecewise_integral_eq_of_ae hL hR (driftP * pL) (driftP * pR)
    (Lp.memLp (TauCeti.W1p.gradient φ))
    (G := fun v ↦ driftCoeff b N_t v * h1Eval hV (u t : H1Space V_min V_F) v *
      TauCeti.W1p.gradient φ v) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hmem
      rw [h1Eval_trialToH1ZeroCLM hL hR N (uHat t) (Ioo_subset_Icc_self hmem),
        trialCombination_eq_piecewisePoly, driftCoeff_def]
      simp only [piecewisePoly, driftP, pL, pR]; split_ifs <;> simp)
  obtain ⟨hInt3_base, hsum_diff⟩ := piecewise_integral_eq_of_ae hL hR pL.derivative pR.derivative
    (Lp.memLp (TauCeti.W1p.gradient φ))
    (G := fun v ↦ TauCeti.W1p.gradient (u t : H1Space V_min V_F) v * TauCeti.W1p.gradient φ v) (by
      filter_upwards [gradient_trialToH1ZeroCLM_ae hL hR N (uHat t)] with v hv using
        congr_arg (· * TauCeti.W1p.gradient φ v) hv.symm)
  have hInt3 : IntervalIntegrable
      (fun v ↦ a_t * TauCeti.W1p.gradient (u t : H1Space V_min V_F) v * TauCeti.W1p.gradient φ v)
      volume V_min V_F := by simpa [mul_assoc] using hInt3_base.const_mul a_t
  rw [variationalForm_def]; dsimp only; rw [hslope_eq]
  rw [intervalIntegral.integral_add (hInt1.sub hInt2) hInt3,
    intervalIntegral.integral_sub hInt1 hInt2,
    show (∫ v in V_min..V_F,
        a_t * TauCeti.W1p.gradient (u t : H1Space V_min V_F) v * TauCeti.W1p.gradient φ v) =
      a_t * ∫ v in V_min..V_F,
        TauCeti.W1p.gradient (u t : H1Space V_min V_F) v * TauCeti.W1p.gradient φ v by
      simp only [mul_assoc, intervalIntegral.integral_const_mul],
    ← hsum_t, ← hsum_drift, ← hsum_diff]
  simp only [eval_mul, hpL_min, hpR_F, hpLR, hdpL_min, hdpR_F, hdpLR, mul_zero, zero_mul]
  dsimp only [a_t, N_t, slopeVF]
  ring

/-! ### Discrete Spectral Matrices `Ŝ, Â, B̂, Ĉ` (Eq. (3.28)) and Constant-Test Annihilation -/

/-- Mass matrix `Ŝ_{jk} = (ψ_k, φ_j) = ∫_{V_min}^{V_F} ψ_k(v) φ_j(v) dv` (Eq. (3.28),
`scheme.tex` line 307). -/
def massMatrixS {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ) :
    Matrix ι (Fin (2 * N + 3)) ℝ :=
  Matrix.of fun j k ↦ ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v

@[simp] lemma massMatrixS_apply {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ)
    (j : ι) (k : Fin (2 * N + 3)) :
    massMatrixS V_min V_R V_F N φ j k =
      ∫ v in V_min..V_F, trialBasis V_min V_R V_F N k v * φ j v := by rfl

/-- Leaky-drift matrix `Â_{jk} = (∂_v(v ψ_k), φ_j)` (Eq. (3.28), `scheme.tex` line 308). -/
def driftMatrixA {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ) :
    Matrix ι (Fin (2 * N + 3)) ℝ :=
  Matrix.of fun j k ↦
    ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * φ j v

@[simp] lemma driftMatrixA_apply {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ)
    (j : ι) (k : Fin (2 * N + 3)) :
    driftMatrixA V_min V_R V_F N φ j k =
      ∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v * φ j v := by rfl

/-- Convection matrix `B̂_{jk} = (∂_v ψ_k, φ_j)` (Eq. (3.28), `scheme.tex` line 309). -/
def convMatrixB {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ) :
    Matrix ι (Fin (2 * N + 3)) ℝ :=
  Matrix.of fun j k ↦ ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * φ j v

@[simp] lemma convMatrixB_apply {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ)
    (j : ι) (k : Fin (2 * N + 3)) :
    convMatrixB V_min V_R V_F N φ j k =
      ∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v * φ j v := by rfl

/-- Diffusion matrix `Ĉ_{jk} = (∂_{vv} ψ_k, φ_j)` (Eq. (3.28), `scheme.tex` line 310). -/
def diffMatrixC {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ) :
    Matrix ι (Fin (2 * N + 3)) ℝ :=
  Matrix.of fun j k ↦ ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * φ j v

@[simp] lemma diffMatrixC_apply {ι : Type*} (V_min V_R V_F : ℝ) (N : ℕ) (φ : ι → ℝ → ℝ)
    (j : ι) (k : Fin (2 * N + 3)) :
    diffMatrixC V_min V_R V_F N φ j k =
      ∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v * φ j v := by rfl

/-- Piecewise polynomial integral representation of `∫_{V_min}^{V_F} F(ψ_k)(v) θ(v) dv` for
`ψ_k`, `∂_v(v ψ_k)`, `∂_v ψ_k`, and `∂_{vv} ψ_k`. -/
theorem spectralInner_piecewise_eq {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc V_min V_F)) :
    let p := trialCombination V_min V_R V_F N uHat
    let pL := trialCombLeftPoly V_min V_R N uHat
    let pR := trialCombRightPoly V_R V_F N uHat
    ((∫ v in V_min..V_F, p v * θ v) =
      (∫ v in V_min..V_R, pL.eval v * θ v) + ∫ v in V_R..V_F, pR.eval v * θ v) ∧
    ((∫ v in V_min..V_F, deriv (fun w ↦ w * p w) v * θ v) =
      (∫ v in V_min..V_R, (X * pL).derivative.eval v * θ v) +
        ∫ v in V_R..V_F, (X * pR).derivative.eval v * θ v) ∧
    ((∫ v in V_min..V_F, deriv p v * θ v) =
      (∫ v in V_min..V_R, pL.derivative.eval v * θ v) +
        ∫ v in V_R..V_F, pR.derivative.eval v * θ v) ∧
    ((∫ v in V_min..V_F, deriv (deriv p) v * θ v) =
      (∫ v in V_min..V_R, pL.derivative.derivative.eval v * θ v) +
        ∫ v in V_R..V_F, pR.derivative.derivative.eval v * θ v) := by
  intro p pL pR
  have hmemθ : MemLp θ 2 (volume.restrict (Ioo V_min V_F)) :=
    hθ.memLp_restrict_of_subset_isCompact (μ := volume) (K := Icc V_min V_F) (s := Ioo V_min V_F)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hp_eq : p = piecewisePoly V_R pL pR := trialCombination_eq_piecewisePoly V_min V_R V_F N uHat
  have hxp_eq : (fun w ↦ w * p w) = piecewisePoly V_R (X * pL) (X * pR) := by
    ext w; rw [hp_eq]; simp only [piecewisePoly]; split_ifs <;> simp
  have hd_ae := ae_restrict_of_ae (s := Ioo V_min V_F) (deriv_piecewisePoly_ae V_R pL pR)
  have hdx_ae :=
    ae_restrict_of_ae (s := Ioo V_min V_F) (deriv_piecewisePoly_ae V_R (X * pL) (X * pR))
  have hdd_ae : ∀ᵐ v ∂volume.restrict (Ioo V_min V_F),
      deriv (deriv p) v =
        piecewisePoly V_R pL.derivative.derivative pR.derivative.derivative v := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume V_R)] with v hv
    rcases lt_trichotomy v V_R with hlt | rfl | hgt
    · have hev : deriv p =ᶠ[𝓝 v] fun w ↦ pL.derivative.eval w := by
        filter_upwards [Iio_mem_nhds hlt] with w hw
        rw [hp_eq, (hasDerivAt_piecewisePoly_of_lt pL pR hw).deriv]
      rw [hev.deriv_eq, (pL.derivative.hasDerivAt v).deriv, piecewisePoly_of_lt _ _ hlt]
    · exact (hv rfl).elim
    · have hev : deriv p =ᶠ[𝓝 v] fun w ↦ pR.derivative.eval w := by
        filter_upwards [Ioi_mem_nhds hgt] with w hw
        rw [hp_eq, (hasDerivAt_piecewisePoly_of_gt pL pR hw).deriv]
      rw [hev.deriv_eq, (pR.derivative.hasDerivAt v).deriv, piecewisePoly_of_ge _ _ hgt.le]
  exact ⟨(piecewise_integral_eq_of_ae hL hR pL pR hmemθ
      (Eventually.of_forall fun v ↦ by rw [hp_eq])).2.symm,
    (piecewise_integral_eq_of_ae hL hR (X * pL).derivative (X * pR).derivative hmemθ
      (by filter_upwards [hdx_ae] with v hv; rw [hxp_eq, hv])).2.symm,
    (piecewise_integral_eq_of_ae hL hR pL.derivative pR.derivative hmemθ
      (by filter_upwards [hd_ae] with v hv; rw [hp_eq, hv])).2.symm,
    (piecewise_integral_eq_of_ae hL hR pL.derivative.derivative pR.derivative.derivative hmemθ
      (by filter_upwards [hdd_ae] with v hv; rw [hv])).2.symm⟩

private lemma integral_poly_derivative (a b : ℝ) (Q : ℝ[X]) :
    (∫ v in a..b, Q.derivative.eval v) = Q.eval b - Q.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ Q.hasDerivAt v)
    (Q.derivative.continuous.intervalIntegrable a b)

/-- First identity of Eq. (3.32) (`\label{eq:integral}`, `scheme.tex` line 378):
`∫_{V_min}^{V_F} ∂_v(v ψ_k) dv = 0` for every trial basis function `ψ_k ∈ W_N`. -/
theorem integral_deriv_mul_id_trialBasis_eq_zero {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) (k : Fin (2 * N + 3)) :
    (∫ v in V_min..V_F, deriv (fun w ↦ w * trialBasis V_min V_R V_F N k w) v) = 0 := by
  have h := (spectralInner_piecewise_eq hL hR N (Pi.single k 1)
    (θ := fun _ ↦ 1) continuousOn_const).2.1
  simp only [trialCombination_single_one, mul_one] at h
  rw [h, integral_poly_derivative, integral_poly_derivative]
  simp only [eval_mul, eval_X, (trialCombLeftPoly_eval hL N (Pi.single k 1)).1,
    (trialCombRightPoly_eval hR N (Pi.single k 1)).2,
    trialCombPoly_eval_V_R_eq hL hR N (Pi.single k 1)]
  ring

/-- Vanishing integral `∫_{V_min}^{V_F} ∂_v ψ_k dv = 0` for every `ψ_k ∈ W_N`. -/
theorem integral_deriv_trialBasis_eq_zero {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) (k : Fin (2 * N + 3)) :
    (∫ v in V_min..V_F, deriv (trialBasis V_min V_R V_F N k) v) = 0 := by
  have h := (spectralInner_piecewise_eq hL hR N (Pi.single k 1)
    (θ := fun _ ↦ 1) continuousOn_const).2.2.1
  simp only [trialCombination_single_one, mul_one] at h
  rw [h, integral_poly_derivative, integral_poly_derivative,
    (trialCombLeftPoly_eval hL N (Pi.single k 1)).1,
    (trialCombRightPoly_eval hR N (Pi.single k 1)).2,
    trialCombPoly_eval_V_R_eq hL hR N (Pi.single k 1)]
  ring

/-- Second identity of Eq. (3.32) (`\label{eq:integral}`, `scheme.tex` line 379):
`∫_{V_min}^{V_F} ∂_{vv} ψ_k dv = 0` for every trial basis function `ψ_k ∈ W_N`. -/
theorem integral_deriv_deriv_trialBasis_eq_zero {V_min V_R V_F : ℝ}
    (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) (k : Fin (2 * N + 3)) :
    (∫ v in V_min..V_F, deriv (deriv (trialBasis V_min V_R V_F N k)) v) = 0 := by
  have h := (spectralInner_piecewise_eq hL hR N (Pi.single k 1)
    (θ := fun _ ↦ 1) continuousOn_const).2.2.2
  simp only [trialCombination_single_one, mul_one] at h
  obtain ⟨hd1, hd2, hd3, hd4⟩ := trialCombPoly_deriv_eval hL hR N (Pi.single k 1)
  rw [h, integral_poly_derivative, integral_poly_derivative, hd1, hd2, hd3, hd4]
  ring

end Papers.arxiv_2305_00275

end

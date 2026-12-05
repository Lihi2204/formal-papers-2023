module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.ShrinkingTubeDirac
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2312_13540.Composition

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Appendix A: Integrals of Dirac Delta Functions over Shrinking Sets and Measure-Zero Fibers

This module formalizes Appendix A (`\label{DeltaFunctions}`, lines 234–285 of
`SuperpositionofReferenceFrames.tex`) of Elliott Tammaro, Hunter
Angle, and Edmund Mbadu, *"Considering a Superposition of Classical Reference Frames"*,
`arXiv:2312.13540v1` (*Journal of Mathematical Physics* 64(12), 2023), under standard Lean axioms.

## Main declarations

- **1D indicator and Erratum 3 (lines 236–258):** `intervalDiracEval`,
  `inv_length_intervalDiracEval`, `inv_length_intervalDiracEval_Icc_symm`,
  `unnormalized_interval_dirac_counterexample`, `tendsto_inv_length_interval_dirac`,
  `inv_length_interval_dirac_limit`.
- **2D area indicator and shrinking-disk limit (`\ref{smallarea}`, lines 260–270):**
  `planarDiracEval`, `prod_dirac_real_prod`, `tendsto_inv_area_ball_dirac_two`.
- **2D curved sublevel-tube and circle limits (line 272):**
  `tendsto_inv_area_sublevelTube_two`, `circle_sublevelTube_dirac_limit`.
- **General $N$-dimensional sublevel-tube limit (`\ref{Nowvolume}`, lines 274–277):**
  `tendsto_inv_volume_sublevelTube_ndim`, `sphere_sublevelTube_dirac_limit_ndim`.
- **Even-dimensional ($N = 2M$) paired-variable limit (`\ref{largefiniteN}`, line 279):**
  `evenDimPairIsometry`, `finrank_evenDimPair`, `tendsto_inv_volume_sublevelTube_evenDim`.
- **Functional composition delta bridge (`\ref{contlimit}`, lines 281–285):**
  `compositionFiber_delta_bridge`, `compositionFiber_delta_bridge_rigidEuclidean3`,
  `compositionFiber_delta_bridge_so3`.

## Formalization Notes

- **Erratum 3 (Appendix A, line 256):** The paper states $\lim_{L \to 0} \int_L dx\,\delta(x - x_0)
  = \delta(X - x_0)$ without the $L^{-1}$ normalization factor introduced in line 248 (and restored
  in lines 270, 272, 276, 279). Without $L^{-1}$, for any test function $\varphi$ continuous at
  $X$, $\int_{X - L/2}^{X + L/2} \varphi(x)\,dx \to 0$ as $L \to 0^+$ (giving $0 \ne \varphi(X)$
  whenever $\varphi(X) \ne 0$, in particular $0 \ne 1$ for $\varphi \equiv 1$); meanwhile, under
  the literal indicator evaluation $\int_L dx\,\delta(x - x_0) = \mathbf{1}_{x_0 \in L}$, the
  value at $x_0 = X$ is identically $1$ for all $L > 0$, contradicting the $0$ limit of the
  unnormalized test integral (`unnormalized_interval_dirac_counterexample`). Dividing by $L$
  recovers $\lim_{L \to 0^+} L^{-1} \int_{X - L/2}^{X + L/2} \varphi(x)\,dx = \varphi(X) =
  \langle \delta_X, \varphi \rangle$ (`tendsto_inv_length_interval_dirac`).
- **Heuristic infinite-dimensional continuation (lines 281–285):** The authors explicitly note
  that they do not prove the $N \to \infty$ formal path-integral limit in `\ref{contlimit}`; in
  this formalization, the infinite-dimensional composition delta identity is grounded rigorously via
  the Section III vector-measure product disintegration on `ComplexMeasure G`
  (`compositionFiber_delta_bridge`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Distribution Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. One-Dimensional Dirac Indicator and Length Normalization -/

section OneDimIndicator

/-- Evaluation of the 1D Dirac mass $\int_L dx\,\delta(x - x_0)$ over a subset $L \subseteq
\mathbb{R}$, modeled via Mathlib's Dirac measure `(Measure.dirac x₀).real L`. -/
def intervalDiracEval (L : Set ℝ) (x₀ : ℝ) : ℝ :=
  (Measure.dirac x₀).real L

theorem intervalDiracEval_def (L : Set ℝ) (x₀ : ℝ) :
    intervalDiracEval L x₀ = (Measure.dirac x₀).real L := by
  rfl

@[simp, grind =]
theorem intervalDiracEval_apply (L : Set ℝ) (x₀ : ℝ) :
    intervalDiracEval L x₀ = (Measure.dirac x₀).real L := by
  rfl

/-- Set-integral representation `∫ _ in L, 1 ∂Measure.dirac x₀` of `intervalDiracEval L x₀`. -/
theorem intervalDiracEval_eq_setIntegral (L : Set ℝ) (x₀ : ℝ) :
    intervalDiracEval L x₀ = ∫ _ in L, (1 : ℝ) ∂Measure.dirac x₀ := by
  rw [intervalDiracEval_apply, setIntegral_const, smul_eq_mul, mul_one]

/-- `intervalDiracEval L x₀` equals `1` when `x₀ ∈ L` for measurable `L`. -/
theorem intervalDiracEval_of_mem {L : Set ℝ} (hL : MeasurableSet L) {x₀ : ℝ} (hx : x₀ ∈ L) :
    intervalDiracEval L x₀ = 1 := by
  rw [intervalDiracEval_apply, Measure.real_def, Measure.dirac_apply' _ hL,
    Set.indicator_of_mem hx, Pi.one_apply, ENNReal.toReal_one]

/-- `intervalDiracEval L x₀` equals `0` when `x₀ ∉ L` for measurable `L`. -/
theorem intervalDiracEval_of_notMem {L : Set ℝ} (hL : MeasurableSet L) {x₀ : ℝ} (hx : x₀ ∉ L) :
    intervalDiracEval L x₀ = 0 := by
  rw [intervalDiracEval_apply, Measure.real_def, Measure.dirac_apply' _ hL,
    Set.indicator_of_notMem hx, ENNReal.toReal_zero]

/-- Indicator characterization `if x₀ ∈ L then 1 else 0` of `intervalDiracEval L x₀`. -/
theorem intervalDiracEval_eq_ite {L : Set ℝ} (hL : MeasurableSet L) (x₀ : ℝ)
    [Decidable (x₀ ∈ L)] :
    intervalDiracEval L x₀ = if x₀ ∈ L then 1 else 0 := by
  split_ifs with hx
  · exact intervalDiracEval_of_mem hL hx
  · exact intervalDiracEval_of_notMem hL hx

/-- Agreement with the real part of the Section II–III complex Dirac frame measure `deltaFrame x₀`.
-/
theorem intervalDiracEval_eq_deltaFrame_re {L : Set ℝ} (hL : MeasurableSet L) (x₀ : ℝ) :
    intervalDiracEval L x₀ = (deltaFrame x₀ L).re := by
  classical
  rw [intervalDiracEval_eq_ite hL, deltaFrame_apply x₀ hL]
  by_cases hx : x₀ ∈ L
  · simp [hx]
  · simp [hx]

/-- Length-normalized indicator identity (Appendix A, line 248):
`(volume.real L)⁻¹ * ∫_L dx δ(x - x₀)` equals `(volume.real L)⁻¹` when `x₀ ∈ L` and `0` when
`x₀ ∉ L`. -/
theorem inv_length_intervalDiracEval {L : Set ℝ} (hL : MeasurableSet L) (x₀ : ℝ)
    [Decidable (x₀ ∈ L)] :
    (volume.real L)⁻¹ * intervalDiracEval L x₀ =
      if x₀ ∈ L then (volume.real L)⁻¹ else 0 := by
  rw [intervalDiracEval_eq_ite hL]
  split_ifs <;> simp

/-- Explicit symmetric-interval form of line 248 for $L = [X - \ell / 2, X + \ell / 2]$ with
$\ell > 0$. -/
theorem inv_length_intervalDiracEval_Icc_symm (X : ℝ) {len : ℝ} (hlen : 0 < len) (x₀ : ℝ) :
    (volume.real (Set.Icc (X - len / 2) (X + len / 2)))⁻¹ *
        intervalDiracEval (Set.Icc (X - len / 2) (X + len / 2)) x₀ =
      if x₀ ∈ Set.Icc (X - len / 2) (X + len / 2) then len⁻¹ else 0 := by
  have hvol : volume.real (Set.Icc (X - len / 2) (X + len / 2)) = len := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [inv_length_intervalDiracEval measurableSet_Icc, hvol]

end OneDimIndicator

/-! ### 2. Erratum 3 and Repaired 1D `L⁻¹` Dirac Limit -/

section ErratumThreeAndOneDim

/-- **Erratum 3 Counterexample (refuting Appendix A, line 256):**
Without the $L^{-1}$ factor, for any center $X \in \mathbb{R}$:
1. For every $\varphi : \mathbb{R} \to \mathbb{R}$ continuous at $X$, the unnormalized shrinking
   interval integral $\int_{X - L/2}^{X + L/2} \varphi(x)\,dx$ converges to $0$ as $L \to 0^+$.
2. Whenever $\varphi(X) \ne 0$ (and specifically for the unit test function $\varphi \equiv 1$,
   where $\langle \delta_X, 1 \rangle = 1$), the unnormalized limit $0$ disagrees with
   $\langle \delta_X, \varphi \rangle = \varphi(X)$.
3. Under the literal indicator reading `intervalDiracEval [X - L/2, X + L/2] x₀`, evaluating at
   $x_0 = X$ yields $1$ identically for all $L > 0$, contradicting the $0$ limit of the unnormalized
   test integral $\int_{X - L/2}^{X + L/2} 1\,dx = L \to 0$. -/
theorem unnormalized_interval_dirac_counterexample (X : ℝ) :
    (∀ φ : ℝ → ℝ, ContinuousAt φ X →
      Tendsto (fun len : ℝ ↦ ∫ x in Set.Icc (X - len / 2) (X + len / 2), φ x)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ φ : ℝ → ℝ, φ X ≠ 0 →
      (0 : ℝ) ≠ ∫ x, φ x ∂Measure.dirac X) ∧
    (Tendsto (fun len : ℝ ↦ ∫ _ in Set.Icc (X - len / 2) (X + len / 2), (1 : ℝ))
      (𝓝[>] 0) (𝓝 0) ∧ (0 : ℝ) ≠ ∫ _, (1 : ℝ) ∂Measure.dirac X) ∧
    (∀ len : ℝ, 0 < len →
      intervalDiracEval (Set.Icc (X - len / 2) (X + len / 2)) X = 1) := by
  refine ⟨fun _ hφ ↦ tendsto_setIntegral_Icc_symm_zero hφ, ?_, ?_, ?_⟩
  · intro φ hne
    rw [integral_dirac]
    exact hne.symm
  · refine ⟨tendsto_setIntegral_Icc_symm_zero continuousAt_const, ?_⟩
    rw [integral_dirac]
    exact zero_ne_one
  · intro len hlen
    exact intervalDiracEval_of_mem measurableSet_Icc ⟨by linarith, by linarith⟩

/-- **Repaired 1D Dirac limit (line 256 with `L⁻¹` restored):**
$\lim_{L \to 0^+} L^{-1} \int_{X - L/2}^{X + L/2} \varphi(x)\,dx = \int \varphi\,d\delta_X$. -/
theorem tendsto_inv_length_interval_dirac {X : ℝ} {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ X)
    (hφ_int : ∀ᶠ len in 𝓝[>] 0, IntegrableOn φ (Set.Icc (X - len / 2) (X + len / 2))) :
    Tendsto (fun len : ℝ ↦ len⁻¹ * ∫ x in Set.Icc (X - len / 2) (X + len / 2), φ x)
      (𝓝[>] 0) (𝓝 (∫ x, φ x ∂Measure.dirac X)) := by
  rw [integral_dirac]
  simpa only [smul_eq_mul] using tendsto_inv_smul_setIntegral_Icc_symm hφ_cont hφ_int

/-- Point-evaluation form of `tendsto_inv_length_interval_dirac`. -/
theorem inv_length_interval_dirac_limit {X : ℝ} {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ X)
    (hφ_int : ∀ᶠ len in 𝓝[>] 0, IntegrableOn φ (Set.Icc (X - len / 2) (X + len / 2))) :
    Tendsto (fun len : ℝ ↦ len⁻¹ * ∫ x in Set.Icc (X - len / 2) (X + len / 2), φ x)
      (𝓝[>] 0) (𝓝 (φ X)) := by
  simpa only [integral_dirac] using tendsto_inv_length_interval_dirac hφ_cont hφ_int

end ErratumThreeAndOneDim

/-! ### 3. Two-Dimensional Indicator and Shrinking-Disk `A⁻¹` Limit -/

section TwoDimBall

/-- Evaluation of the 2D Dirac mass $\int_A d^2 x\,\delta(x - x_0)\delta(y - y_0)$ over a planar
set $A \subseteq \mathbb{R}^2$. -/
def planarDiracEval (A : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Measure.dirac p₀).real A

theorem planarDiracEval_def (A : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    planarDiracEval A p₀ = (Measure.dirac p₀).real A := by
  rfl

@[simp, grind =]
theorem planarDiracEval_apply (A : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    planarDiracEval A p₀ = (Measure.dirac p₀).real A := by
  rfl

/-- `planarDiracEval A p₀` equals `1` when `p₀ ∈ A` for measurable `A`. -/
theorem planarDiracEval_of_mem {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp : p₀ ∈ A) :
    planarDiracEval A p₀ = 1 := by
  rw [planarDiracEval_apply, Measure.real_def, Measure.dirac_apply' _ hA,
    Set.indicator_of_mem hp, Pi.one_apply, ENNReal.toReal_one]

/-- `planarDiracEval A p₀` equals `0` when `p₀ ∉ A` for measurable `A`. -/
theorem planarDiracEval_of_notMem {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp : p₀ ∉ A) :
    planarDiracEval A p₀ = 0 := by
  rw [planarDiracEval_apply, Measure.real_def, Measure.dirac_apply' _ hA,
    Set.indicator_of_notMem hp, ENNReal.toReal_zero]

/-- Indicator characterization `if p₀ ∈ A then 1 else 0` of `planarDiracEval A p₀`. -/
theorem planarDiracEval_eq_ite {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (p₀ : EuclideanSpace ℝ (Fin 2)) [Decidable (p₀ ∈ A)] :
    planarDiracEval A p₀ = if p₀ ∈ A then 1 else 0 := by
  split_ifs with hp
  · exact planarDiracEval_of_mem hA hp
  · exact planarDiracEval_of_notMem hA hp

/-- Product-Dirac evaluation on a planar rectangle $s \times t \subseteq \mathbb{R} \times
\mathbb{R}$ (Appendix A, line 261). -/
theorem prod_dirac_real_prod {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x₀ y₀ : ℝ) [Decidable ((x₀, y₀) ∈ s ×ˢ t)] :
    ((Measure.dirac x₀).prod (Measure.dirac y₀)).real (s ×ˢ t) =
      if (x₀, y₀) ∈ s ×ˢ t then 1 else 0 := by
  rw [Measure.real_def, Measure.prod_prod, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht]
  by_cases hx : x₀ ∈ s <;> by_cases hy : y₀ ∈ t
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

private lemma volume_real_ball_fin_two (p₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball p₀ r) = Real.pi * r ^ 2 := by
  rw [Measure.real_def, InnerProductSpace.volume_ball p₀ r, finrank_euclideanSpace_fin]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- **2D shrinking-disk Dirac limit (`\ref{smallarea}`, line 270):**
for shrinking Euclidean disks $B(p_0, r)$ of area $A(r) = \pi r^2$, dividing by $A(r)$ converges
to $\langle \delta_{p_0}, \varphi \rangle = \varphi(p_0)$, while the unnormalized disk integral
converges to $0$. -/
theorem tendsto_inv_area_ball_dirac_two {p₀ : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cont : ContinuousAt φ p₀)
    (hφ_int : ∀ᶠ r in 𝓝[>] 0, IntegrableOn φ (Metric.ball p₀ r)) :
    (∀ r : ℝ, 0 ≤ r → volume.real (Metric.ball p₀ r) = Real.pi * r ^ 2) ∧
    Tendsto (fun r : ℝ ↦ (volume.real (Metric.ball p₀ r))⁻¹ * ∫ p in Metric.ball p₀ r, φ p)
      (𝓝[>] 0) (𝓝 (∫ p, φ p ∂Measure.dirac p₀)) ∧
    Tendsto (fun r : ℝ ↦ (Real.pi * r ^ 2)⁻¹ * ∫ p in Metric.ball p₀ r, φ p)
      (𝓝[>] 0) (𝓝 (φ p₀)) ∧
    Tendsto (fun r : ℝ ↦ ∫ p in Metric.ball p₀ r, φ p) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto
      (fun r : ℝ ↦ (volume.real (Metric.ball p₀ r))⁻¹ * ∫ p in Metric.ball p₀ r, φ p)
      (𝓝[>] 0) (𝓝 (φ p₀)) := by
    simpa only [smul_eq_mul] using tendsto_inv_volume_ball_smul_setIntegral hφ_cont hφ_int
  have hlim_pi : Tendsto
      (fun r : ℝ ↦ (Real.pi * r ^ 2)⁻¹ * ∫ p in Metric.ball p₀ r, φ p)
      (𝓝[>] 0) (𝓝 (φ p₀)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [volume_real_ball_fin_two p₀ hr.le]
  refine ⟨fun r hr ↦ volume_real_ball_fin_two p₀ hr, ?_, hlim_pi,
    tendsto_setIntegral_ball_zero hφ_cont⟩
  simpa only [integral_dirac] using hlim

end TwoDimBall

/-! ### 4. 2D Curved Sublevel-Tube and Circle Specialization -/

section TwoDimSublevel

/-- **2D curved sublevel-tube Dirac limit (Appendix A, line 272):**
for $F \in C^2(U, \mathbb{R})$ on an open planar domain $U \subseteq \mathbb{R}^2$ with
nonvanishing gradient on $U$, a compact sublevel neighborhood, and a nonempty zero curve
$U \cap F^{-1}(\{0\})$, the area-normalized sublevel-tube integral converges to
$k\,\langle \delta_U(F), \varphi \rangle$ with exact normalization constant
$k = (\langle \delta_U(F), 1 \rangle)^{-1}$. -/
theorem tendsto_inv_area_sublevelTube_two
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0)
    (hK : ∃ δ₀ > 0, IsCompact {x ∈ U | |F x| ≤ δ₀})
    (hne : (U ∩ F ⁻¹' {0}).Nonempty)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContinuousOn φ U) :
    let k : ℝ := (pullbackDiracEval U F (1 : EuclideanSpace ℝ (Fin 2) → ℝ))⁻¹
    0 < pullbackDiracEval U F (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧ 0 < k ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F ε)) ∧
    Tendsto (fun ε ↦ (volume.real (sublevelTube U F ε))⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (k * pullbackDiracEval U F φ)) := by
  intro k
  have hmain := tendsto_inv_volume_sublevelTube_integral_of_contDiffOn_two hU hF hF_grad hK hne hφ
  exact ⟨hmain.1, inv_pos.mpr hmain.1, hmain.2.1, hmain.2.2⟩

/-- **Curved circle sublevel-tube limit (Appendix A, line 272 specialization):**
for $F(x) = \|x\|^2 - R^2$ ($R > 0$) on the planar annulus $\{x \in \mathbb{R}^2 \mid 0 < \|x\| <
2R\}$, the circumference is $\mathcal{H}_{\mathrm{E}}^1(S(0, R)) = 2\pi R$, the exact
normalization factor is $k = \pi^{-1}$, and the area-normalized sublevel-tube integral converges
to $(2\pi R)^{-1} \int_{S(0, R)} \varphi\,d\mathcal{H}_{\mathrm{E}}^1$. -/
theorem circle_sublevelTube_dirac_limit {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContinuousOn φ {x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}) :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - R ^ 2
    μHE[1].real (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) = 2 * Real.pi * R ∧
    (pullbackDiracEval U F (1 : EuclideanSpace ℝ (Fin 2) → ℝ))⁻¹ = Real.pi⁻¹ ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F ε)) ∧
    Tendsto (fun ε ↦ (volume.real (sublevelTube U F ε))⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0)
      (𝓝 ((2 * Real.pi * R)⁻¹ *
        ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, φ x ∂μHE[1])) := by
  intro U F
  have hsph_len :
      μHE[1].real (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) = 2 * Real.pi * R := by
    have hs := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 2)) hR
    rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
      InnerProductSpace.volume_ball, finrank_euclideanSpace_fin] at hs
    have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
    rw [hgam, div_one, ENNReal.ofReal_one, one_pow, one_mul,
      Real.sq_sqrt Real.pi_pos.le] at hs
    rw [Measure.real_def, hs, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal hR.le]
    norm_num
  have hpb1 : pullbackDiracEval U F (1 : EuclideanSpace ℝ (Fin 2) → ℝ) = Real.pi := by
    rw [pullbackDiracEval_norm_sq_sub_sq hR (1 : EuclideanSpace ℝ (Fin 2) → ℝ),
      finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, hsph_len]
    field_simp [hR.ne']
  have hmain := tendsto_inv_volume_sublevelTube_sphere hR hφ
  rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, hsph_len] at hmain
  exact ⟨hsph_len, by rw [hpb1], hmain.2.1, hmain.2.2⟩

end TwoDimSublevel

/-! ### 5. General `N`-Dimensional Sublevel-Tube Limit (`\ref{Nowvolume}`) -/

section NDimSublevel

/-- **General $N$-dimensional sublevel-tube Dirac limit (`\ref{Nowvolume}`, lines 274–277):**
for $F \in C^2(U, \mathbb{R})$ on an open domain $U \subseteq \mathbb{R}^N$ with nonvanishing
gradient on $U$, a compact sublevel neighborhood, and nonempty zero hypersurface
$U \cap F^{-1}(\{0\})$, the volume-normalized sublevel-tube integral converges as $\varepsilon
\to 0^+$ to $k\,\langle \delta_U(F), \varphi \rangle$ with $k = (\langle \delta_U(F), 1
\rangle)^{-1}$. -/
theorem tendsto_inv_volume_sublevelTube_ndim (N : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_grad : ∀ x ∈ U, gradient F x ≠ 0)
    (hK : ∃ δ₀ > 0, IsCompact {x ∈ U | |F x| ≤ δ₀})
    (hne : (U ∩ F ⁻¹' {0}).Nonempty)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ U) :
    let k : ℝ := (pullbackDiracEval U F (1 : EuclideanSpace ℝ (Fin N) → ℝ))⁻¹
    0 < pullbackDiracEval U F (1 : EuclideanSpace ℝ (Fin N) → ℝ) ∧ 0 < k ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F ε)) ∧
    Tendsto (fun ε ↦ (volume.real (sublevelTube U F ε))⁻¹ * ∫ x in sublevelTube U F ε, φ x)
      (𝓝[>] 0) (𝓝 (k * pullbackDiracEval U F φ)) := by
  intro k
  have hmain := tendsto_inv_volume_sublevelTube_integral_of_contDiffOn_two hU hF hF_grad hK hne hφ
  exact ⟨hmain.1, inv_pos.mpr hmain.1, hmain.2.1, hmain.2.2⟩

/-- $N$-dimensional sphere sublevel-tube limit for $N \ge 1$ (`NeZero N`). -/
theorem sphere_sublevelTube_dirac_limit_ndim {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContinuousOn φ {x : EuclideanSpace ℝ (Fin N) | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}) :
    0 < μHE[N - 1].real (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) R) ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real
      (sublevelTube {x : EuclideanSpace ℝ (Fin N) | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
        (fun x ↦ ‖x‖ ^ 2 - R ^ 2) ε)) ∧
    Tendsto
      (fun ε ↦ (volume.real (sublevelTube {x : EuclideanSpace ℝ (Fin N) | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
          (fun x ↦ ‖x‖ ^ 2 - R ^ 2) ε))⁻¹ *
        ∫ x in sublevelTube {x : EuclideanSpace ℝ (Fin N) | 0 < ‖x‖ ∧ ‖x‖ < 2 * R}
          (fun x ↦ ‖x‖ ^ 2 - R ^ 2) ε, φ x)
      (𝓝[>] 0)
      (𝓝 ((μHE[N - 1].real (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) R))⁻¹ *
        ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) R, φ x ∂μHE[N - 1])) := by
  have hmain := tendsto_inv_volume_sublevelTube_sphere hR hφ
  simpa only [finrank_euclideanSpace_fin] using hmain

end NDimSublevel

/-! ### 6. Even-Dimensional (`2M`) Paired-Variable Theorem (`\ref{largefiniteN}`) -/

section EvenDimSublevel

/-- Linear isometry identifying the $L^2$-paired space
$\mathbb{R}^M \times \mathbb{R}^M$ with $\mathbb{R}^{2M}$. -/
def evenDimPairIsometry (M : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * M)) :=
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
  { toFun := fun p ↦ WithLp.toLp 2 fun k ↦ Sum.elim p.fst.ofLp p.snd.ofLp (e.symm k)
    invFun := fun v ↦ WithLp.toLp 2
      (WithLp.toLp 2 fun i ↦ v.ofLp (e (Sum.inl i)),
       WithLp.toLp 2 fun j ↦ v.ofLp (e (Sum.inr j)))
    left_inv := fun p ↦ by
      apply (WithLp.ext_iff 2).mpr
      ext i <;> simp
    right_inv := fun v ↦ by
      ext k
      obtain ⟨s, rfl⟩ := e.surjective k
      cases s <;> simp
    map_add' := fun p q ↦ by
      ext k
      obtain ⟨s, rfl⟩ := e.surjective k
      cases s <;> simp
    map_smul' := fun c p ↦ by
      ext k
      obtain ⟨s, rfl⟩ := e.surjective k
      cases s <;> simp
    norm_map' := fun p ↦ by
      have hsq : ‖WithLp.toLp 2 (fun k ↦ Sum.elim p.fst.ofLp p.snd.ofLp (e.symm k))‖ ^ 2 =
          ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2]
        have hsum : ∑ k : Fin (2 * M), ‖Sum.elim p.fst.ofLp p.snd.ofLp (e.symm k)‖ ^ 2 =
            ∑ s : Fin M ⊕ Fin M, ‖Sum.elim p.fst.ofLp p.snd.ofLp s‖ ^ 2 :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        rw [hsum, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
      change ‖WithLp.toLp 2 (fun k ↦ Sum.elim p.fst.ofLp p.snd.ofLp (e.symm k))‖ = ‖p‖
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- The paired Euclidean space `WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))`
has real dimension `2 * M`. -/
theorem finrank_evenDimPair (M : ℕ) :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M))) =
      2 * M := by
  rw [(evenDimPairIsometry M).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- **Even-dimensional ($N = 2M$) paired-variable sublevel-tube limit (`\ref{largefiniteN}`,
line 279):** for paired variables $(x, y) \in \mathbb{R}^M \times \mathbb{R}^M$, any $C^2$
membership function $F(x, y)$ on an open domain $U$ with nonvanishing gradient, compact sublevel
neighborhood, and nonempty zero fiber $U \cap F^{-1}(\{0\})$ satisfies
$\mathrm{vol}(T_\varepsilon(U, F))^{-1} \int_{T_\varepsilon(U, F)} \varphi(x, y)\,d^M x\,d^M y
\to k\,\langle \delta_U(F), \varphi \rangle$ with $k = (\langle \delta_U(F), 1 \rangle)^{-1}$,
where the hypersurface integral runs against $\mathcal{H}_{\mathrm{E}}^{2M - 1}$. -/
theorem tendsto_inv_volume_sublevelTube_evenDim (M : ℕ)
    {U : Set (WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hF : ContDiffOn ℝ 2
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) ↦ F p.fst p.snd)
      U)
    (hF_grad : ∀ p ∈ U,
      gradient (fun q : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) ↦
        F q.fst q.snd) p ≠ 0)
    (hK : ∃ δ₀ > 0, IsCompact {p ∈ U | |F p.fst p.snd| ≤ δ₀})
    (hne : (U ∩ (fun p : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) ↦
      F p.fst p.snd) ⁻¹' {0}).Nonempty)
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) → ℝ}
    (hφ : ContinuousOn φ U) :
    let F_pair : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) → ℝ :=
      fun p ↦ F p.fst p.snd
    let k : ℝ := (pullbackDiracEval U F_pair
      (1 : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) → ℝ))⁻¹
    0 < pullbackDiracEval U F_pair
      (1 : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) → ℝ) ∧ 0 < k ∧
    (∀ᶠ ε in 𝓝[>] 0, 0 < volume.real (sublevelTube U F_pair ε)) ∧
    Tendsto
      (fun ε ↦ (volume.real (sublevelTube U F_pair ε))⁻¹ *
        ∫ p in sublevelTube U F_pair ε, φ p)
      (𝓝[>] 0) (𝓝 (k * pullbackDiracEval U F_pair φ)) := by
  intro F_pair k
  have hmain := tendsto_inv_volume_sublevelTube_integral_of_contDiffOn_two hU hF hF_grad hK hne hφ
  exact ⟨hmain.1, inv_pos.mpr hmain.1, hmain.2.1, hmain.2.2⟩

end EvenDimSublevel

/-! ### 7. Functional-Space Composition Delta Bridge (`\ref{contlimit}`, lines 281–285) -/

section FunctionalCompositionBridge

/-- **Composition-fiber delta bridge (`\ref{contlimit}`, lines 281–285):**
While the paper treats the $N \to \infty$ path-integral limit in lines 281–282 heuristically without
a proof on infinite-dimensional function spaces, the exact functional composition identity for the
membership set $\mathcal{S}_z = \{(g, h) \in G \times G \mid g \cdot h = z\}$ (`compositionFiber z`)
is realized rigorously by the Section III product-measure disintegration on `ComplexMeasure G`:
1. `(deltaFrame g₀).prod (deltaFrame g₁) mul (compositionFiber z) = deltaFrame (g₀ * g₁) {z}`,
   which vanishes for `z ≠ g₀ * g₁` and equals `1` at `z = g₀ * g₁`;
2. Integrating over the whole group gives total mass `1` (`integral_composeFrames_deltaFrame_one`,
   `composeFrames_deltaFrame_univ`), recovering the two defining properties of
   $\delta(g \cdot h - g_0 \cdot g_1)$ on transformation space. -/
theorem compositionFiber_delta_bridge {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] (g₀ g₁ : G) :
    (∀ z : G,
      ((deltaFrame g₀).prod (deltaFrame g₁) (ContinuousLinearMap.mul ℝ ℂ))
        (compositionFiber z) = deltaFrame (g₀ * g₁) {z}) ∧
    (∀ z : G, z ≠ g₀ * g₁ →
      ((deltaFrame g₀).prod (deltaFrame g₁) (ContinuousLinearMap.mul ℝ ℂ))
        (compositionFiber z) = 0) ∧
    ((deltaFrame g₀).prod (deltaFrame g₁) (ContinuousLinearMap.mul ℝ ℂ))
      (compositionFiber (g₀ * g₁)) = 1 ∧
    (∫ᵛ _, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
      composeFrames (deltaFrame g₀) (deltaFrame g₁)] = 1) ∧
    composeFrames (deltaFrame g₀) (deltaFrame g₁) Set.univ = 1 := by
  have hfib : ∀ z : G,
      ((deltaFrame g₀).prod (deltaFrame g₁) (ContinuousLinearMap.mul ℝ ℂ))
        (compositionFiber z) = deltaFrame (g₀ * g₁) {z} := fun z ↦ by
    rw [← composeFrames_singleton_eq_prod_compositionFiber, composeFrames_deltaFrame]
  refine ⟨hfib, ?_, ?_, integral_composeFrames_deltaFrame_one g₀ g₁,
    composeFrames_deltaFrame_univ g₀ g₁⟩
  · intro z hz
    rw [hfib z, deltaFrame_singleton_of_ne hz]
  · rw [hfib (g₀ * g₁), deltaFrame_singleton_self]

/-- Specialization of `compositionFiber_delta_bridge` to rigid Euclidean frame transformations
`RigidEuclidean3` ($E(3)$). -/
theorem compositionFiber_delta_bridge_rigidEuclidean3 (g₀ g₁ : RigidEuclidean3) :
    (∀ z : RigidEuclidean3,
      ((deltaFrame g₀).prod (deltaFrame g₁) (ContinuousLinearMap.mul ℝ ℂ))
        (compositionFiber z) = deltaFrame (g₀ * g₁) {z}) ∧
    ((deltaFrame g₀).prod (deltaFrame g₁) (ContinuousLinearMap.mul ℝ ℂ))
      (compositionFiber (g₀ * g₁)) = 1 ∧
    composeFrames (deltaFrame g₀) (deltaFrame g₁) Set.univ = 1 :=
  let h := compositionFiber_delta_bridge g₀ g₁
  ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-- Specialization of `compositionFiber_delta_bridge` to 3D spatial rotations `SO(3)`. -/
theorem compositionFiber_delta_bridge_so3
    (R₀ R₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∀ R'' : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ((deltaFrame R₀).prod (deltaFrame R₁) (ContinuousLinearMap.mul ℝ ℂ))
        (compositionFiber R'') = deltaFrame (R₀ * R₁) {R''}) ∧
    ((deltaFrame R₀).prod (deltaFrame R₁) (ContinuousLinearMap.mul ℝ ℂ))
      (compositionFiber (R₀ * R₁)) = 1 ∧
    composeFrames (deltaFrame R₀) (deltaFrame R₁) Set.univ = 1 :=
  let h := compositionFiber_delta_bridge R₀ R₁
  ⟨h.1, h.2.2.1, h.2.2.2.2⟩

end FunctionalCompositionBridge

end Papers.arxiv_2312_13540

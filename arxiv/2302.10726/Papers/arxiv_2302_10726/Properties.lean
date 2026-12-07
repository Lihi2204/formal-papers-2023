module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2302_10726.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Bases

/-!
# Exponential Concavity, Continuity, and Loss Boundedness under Local Norms

This module establishes the analytical and probabilistic consequences of the local-norm strong
convexity and empirical $L_2$-Lipschitz condition for Puchkin and Zhivotovskiy (2023),
*Exploring Local Norms in Exp-concave Statistical Learning* (`arXiv:2302.10726v2`, COLT 2023):

* Samplewise Lipschitz continuity of the empirical risk with respect to $\|\cdot\|_{\mathsf{H}}$,
  coordinatewise Euclidean Lipschitz continuity of individual sample losses $w \mapsto f(w, S_i)$,
  integrability and positive semidefiniteness of the expected local-norm matrix
  $\mathbb{E}\mathsf{H}$, and continuity and strong convexity of the population risk $F$.
* Exponential concavity of the empirical risk $\widehat{F}$ with parameter $\sigma / L^2$ on any
  convex reference set $\mathcal{W}$ when individual sample losses are twice differentiable along
  line segments.
* Quadratic growth around empirical risk minimizers, uniform boundedness of empirical risk
  increments $|\widehat{F}(w) - \widehat{F}(w^*)| \le 4 L^2 / \sigma$, almost sure boundedness
  $|f(w, Z) - f(w^*, Z)| \le 4 L^2 / \sigma$ under $Z \sim P$, and uniform samplewise almost sure
  boundedness across all $w \in \mathcal{W}$ via separability of $\mathbb{R}^d$.

## Main declarations

* `Papers.arxiv_2302_10726.abs_empiricalRisk_sub_le`: empirical risk Lipschitzness with respect
  to `psdSeminorm H`.
* `Papers.arxiv_2302_10726.abs_sub_le_sqrt_card_mul_of_empiricalExpectation_sq_le`,
  `Papers.arxiv_2302_10726.continuousOn_loss_of_empiricalExpectation_sq_le`: coordinatewise
  Euclidean Lipschitz bound and continuity of sample losses on `W`.
* `Papers.arxiv_2302_10726.expectedMatrix`,
  `Papers.arxiv_2302_10726.populationRisk_sub_le_of_hasLocalNormCondition`,
  `Papers.arxiv_2302_10726.continuousOn_populationRisk_of_hasLocalNormCondition`: expected
  local-norm matrix, population risk Lipschitz bound, and continuity of `populationRisk` on `W`.
* `Papers.arxiv_2302_10726.expConcaveOn_empiricalRisk`: $(\sigma / L^2)$-exponential concavity
  of `empiricalRisk f S` on `W` under standard Lean axioms.
* `Papers.arxiv_2302_10726.psdSeminorm_sub_erm_sq_le`,
  `Papers.arxiv_2302_10726.psdSeminorm_sub_erm_sq_le_thirtyTwo`,
  `Papers.arxiv_2302_10726.abs_empiricalRisk_sub_le_four_mul_sq_div`: empirical risk minimizer
  localization and uniform empirical risk increment bound under standard Lean axioms.
* `Papers.arxiv_2302_10726.ae_abs_sub_le_four_mul_sq_div`,
  `Papers.arxiv_2302_10726.ae_forall_mem_abs_sub_le_four_mul_sq_div`: pointwise and uniform
  almost sure boundedness $|f(w, Z) - f(w^*, Z)| \le 4 L^2 / \sigma$ under standard Lean axioms.

## Source correspondence

* `main.tex`:
  -  (lines 171–174, proof lines 603–638):
    `expConcaveOn_empiricalRisk`.
  -  and  (lines 176–186, proof lines 641–679):
    `psdSeminorm_sub_erm_sq_le`, `empiricalRisk_sub_erm_le_four_mul_sq_div`,
    `psdSeminorm_sub_erm_sq_le_thirtyTwo`, `abs_empiricalRisk_sub_le_four_mul_sq_div`,
    `ae_abs_sub_le_four_mul_sq_div`, `ae_forall_mem_abs_sub_le_four_mul_sq_div`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Samplewise and Population Lipschitz & Continuity Properties -/

section LipschitzAndContinuity

variable {d n : ℕ} {𝒵 : Type*}

/-- Jensen's inequality for empirical risk differences:
$(\widehat{F}(u) - \widehat{F}(v))^2 \le P_n((f(u, Z) - f(v, Z))^2)$. -/
theorem sq_empiricalRisk_sub_le_empiricalExpectation_sq
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (S : Fin n → 𝒵) (u v : EuclideanSpace ℝ (Fin d)) :
    (empiricalRisk f S u - empiricalRisk f S v) ^ 2 ≤
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) := by
  rw [empiricalRisk_apply, empiricalRisk_apply, ProbabilityTheory.empiricalExpectation_def,
    ← mul_sub, ← Finset.sum_sub_distrib, Fintype.card_fin]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ f u (S i) - f v (S i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    calc
      ((n : ℝ)⁻¹ * ∑ x : Fin n, (f u (S x) - f v (S x))) ^ 2
          = ((n : ℝ)⁻¹) ^ 2 * (∑ x : Fin n, (f u (S x) - f v (S x))) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, (f u (S i) - f v (S i)) ^ 2) := by gcongr
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (f u (S i) - f v (S i)) ^ 2 := by field_simp

/-- Under positive semidefiniteness of `H`, `0 ≤ L`, and the empirical $L_2$-Lipschitz bound,
`|empiricalRisk f S u - empiricalRisk f S v| ≤ L * psdSeminorm H (u - v)`. -/
theorem abs_empiricalRisk_sub_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    {u v : EuclideanSpace ℝ (Fin d)}
    (hlip : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
      L ^ 2 * psdSeminormSq H (u - v)) :
    |empiricalRisk f S u - empiricalRisk f S v| ≤ L * psdSeminorm H (u - v) := by
  have hsq : (empiricalRisk f S u - empiricalRisk f S v) ^ 2 ≤ (L * psdSeminorm H (u - v)) ^ 2 :=
    (sq_empiricalRisk_sub_le_empiricalExpectation_sq f S u v).trans
      (hlip.trans_eq (by rw [mul_pow, psdSeminorm_sq hH]))
  have hnn : 0 ≤ L * psdSeminorm H (u - v) := mul_nonneg hL (psdSeminorm_nonneg H (u - v))
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn))

/-- Each single-observation squared difference is bounded by `n` times the empirical second
moment. -/
theorem sq_sub_le_card_mul_empiricalExpectation_sq
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (S : Fin n → 𝒵)
    (u v : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (f u (S i) - f v (S i)) ^ 2 ≤
      (n : ℝ) * ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
    ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (f u (S j) - f v (S j))) (Finset.mem_univ i)

/-- Coordinatewise Euclidean Lipschitz bound for individual sample losses under the empirical
$L_2$-Lipschitz inequality. -/
theorem abs_sub_le_sqrt_card_mul_of_empiricalExpectation_sq_le
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵} {u v : EuclideanSpace ℝ (Fin d)}
    (hlip : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
      L ^ 2 * psdSeminormSq H (u - v)) (i : Fin n) :
    |f u (S i) - f v (S i)| ≤
      Real.sqrt n * L * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)‖ * ‖u - v‖ := by
  have hsq : (f u (S i) - f v (S i)) ^ 2 ≤ (Real.sqrt n * L * psdSeminorm H (u - v)) ^ 2 := by
    refine (sq_sub_le_card_mul_empiricalExpectation_sq f S u v i).trans ?_
    refine (mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg n)).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), psdSeminorm_sq hH]; ring
  have hnn : 0 ≤ Real.sqrt n * L * psdSeminorm H (u - v) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg n) hL) (psdSeminorm_nonneg H (u - v))
  have habs : |f u (S i) - f v (S i)| ≤ Real.sqrt n * L * psdSeminorm H (u - v) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn))
  refine habs.trans ((mul_le_mul_of_nonneg_left (psdSeminorm_le_opNorm_cfc_sqrt_mul hH (u - v))
    (mul_nonneg (Real.sqrt_nonneg n) hL)).trans_eq (by ring))

/-- Continuity of each sample loss `w ↦ f w (S i)` on `W` under the empirical $L_2$-Lipschitz
bound. -/
theorem continuousOn_loss_of_empiricalExpectation_sq_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v)) (i : Fin n) :
    ContinuousOn (fun w ↦ f w (S i)) W := by
  let K : ℝ := Real.sqrt n * L * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)‖
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (Real.sqrt_nonneg n) hL) (norm_nonneg _)
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun u hu v hv ↦ ?_).continuousOn
  rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_sqrt_card_mul_of_empiricalExpectation_sq_le hH hL (hlip u hu v hv) i

/-- Continuity of `empiricalRisk f S` on `W` under the empirical $L_2$-Lipschitz bound. -/
theorem continuousOn_empiricalRisk_of_empiricalExpectation_sq_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v)) :
    ContinuousOn (empiricalRisk f S) W := by
  let K : ℝ := L * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)‖
  have hK : 0 ≤ K := mul_nonneg hL (norm_nonneg _)
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun u hu v hv ↦ ?_).continuousOn
  rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]
  exact (abs_empiricalRisk_sub_le hH hL (hlip u hu v hv)).trans
    ((mul_le_mul_of_nonneg_left (psdSeminorm_le_opNorm_cfc_sqrt_mul hH (u - v)) hL).trans_eq
      (by ring))

/-- Entrywise integrability of `H` implies integrability of `ω ↦ psdSeminormSq (H ω) w`. -/
theorem integrable_psdSeminormSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH_int : ∀ i j : Fin d, Integrable (fun ω ↦ H ω i j) μ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ psdSeminormSq (H ω) w) μ := by
  simp only [psdSeminormSq_apply]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have heq : (fun ω ↦ w i * H ω i j * w j) = fun ω ↦ (w i * w j) * H ω i j := by ext ω; ring
  exact heq ▸ (hH_int i j).const_mul (w i * w j)

/-- Entrywise expected matrix $\mathbb{E}_{S \sim P^{\otimes n}}[\mathsf{H}(S)]$. -/
noncomputable def expectedMatrix [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ ∫ S, H S i j ∂(Measure.pi fun _ : Fin n ↦ P)

/-- Definitional expansion of `expectedMatrix`. -/
theorem expectedMatrix_def [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ) :
    expectedMatrix P H = fun i j ↦ ∫ S, H S i j ∂(Measure.pi fun _ : Fin n ↦ P) := rfl

/-- Entrywise evaluation of `expectedMatrix`. -/
@[simp]
theorem expectedMatrix_apply [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    expectedMatrix P H i j = ∫ S, H S i j ∂(Measure.pi fun _ : Fin n ↦ P) := rfl

/-- Integrating `psdSeminormSq (H S) w` over `P^⊗n` yields
`psdSeminormSq (expectedMatrix P H) w`. -/
theorem integral_psdSeminormSq_eq_expectedMatrix [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    (hH_int : ∀ i j : Fin d, Integrable (fun S ↦ H S i j) (Measure.pi fun _ : Fin n ↦ P))
    (w : EuclideanSpace ℝ (Fin d)) :
    (∫ S, psdSeminormSq (H S) w ∂(Measure.pi fun _ : Fin n ↦ P)) =
      psdSeminormSq (expectedMatrix P H) w := by
  simp only [psdSeminormSq_apply, expectedMatrix_apply]
  have hint : ∀ i j : Fin d,
      Integrable (fun S ↦ w i * H S i j * w j) (Measure.pi fun _ : Fin n ↦ P) := fun i j ↦ by
    have heq : (fun S ↦ w i * H S i j * w j) = fun S ↦ (w i * w j) * H S i j := by ext S; ring
    exact heq ▸ (hH_int i j).const_mul (w i * w j)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun S ↦ w i * H S i j * w j) = fun S ↦ (w i * w j) * H S i j := by ext S; ring
  rw [heq, integral_const_mul]; ring

/-- If `H S` is entrywise integrable and positive semidefinite for all `S`, then
`expectedMatrix P H` is positive semidefinite. -/
theorem posSemidef_expectedMatrix [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    (hH_int : ∀ i j : Fin d, Integrable (fun S ↦ H S i j) (Measure.pi fun _ : Fin n ↦ P))
    (hH_psd : ∀ S, (H S).PosSemidef) :
    (expectedMatrix P H).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, expectedMatrix_apply]
    congr 1 with S
    have hsym : (H S).transpose = H S := by simpa using (hH_psd S).isHermitian.eq
    exact congr_fun (congr_fun hsym i) j
  · let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hw : star x ⬝ᵥ (expectedMatrix P H).mulVec x = psdSeminormSq (expectedMatrix P H) w := by
      simpa [w] using (psdSeminormSq_eq_dotProduct_mulVec (expectedMatrix P H) w).symm
    rw [hw, ← integral_psdSeminormSq_eq_expectedMatrix hH_int w]
    exact integral_nonneg fun S ↦ psdSeminormSq_nonneg (hH_psd S) w

private theorem empiricalRisk_eq_empiricalExpectation
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (S : Fin n → 𝒵) (w : EuclideanSpace ℝ (Fin d)) :
    empiricalRisk f S w = ProbabilityTheory.empiricalExpectation S (fun z ↦ f w z) :=
  congr_fun (empiricalRisk_def f S) w

/-- Under `HasLocalNormCondition`, `populationRisk P f` is $\sigma$-strongly convex on `W` with
respect to `expectedMatrix P H`. -/
theorem strongConvexWithSeminorm_populationRisk_of_hasLocalNormCondition
    [MeasurableSpace 𝒵] {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L) :
    StrongConvexWithSeminorm W (expectedMatrix P H) σ (ProbabilityTheory.populationRisk P f) := by
  obtain ⟨hP, hn, _, hW_conv, _, _, _, hf_int, _, hH_int, _, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hint_emp : ∀ w ∈ W, Integrable (fun S ↦ empiricalRisk f S w) μ := fun w hw ↦ by
    simp only [empiricalRisk_eq_empiricalExpectation]
    exact ProbabilityTheory.integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) (hf_int w hw)
  have hint_pop : ∀ w ∈ W, ProbabilityTheory.populationRisk P f w = ∫ S, empiricalRisk f S w ∂μ :=
    fun w hw ↦ by
      simp only [ProbabilityTheory.populationRisk_apply, empiricalRisk_eq_empiricalExpectation]
      exact (ProbabilityTheory.integral_empiricalExpectation_pi (hf_int w hw)).symm
  rw [strongConvexWithSeminorm_iff]
  intro u hu v hv α hα0 hα1
  have hmid : α • u + (1 - α) • v ∈ W := hW_conv hu hv hα0 (sub_nonneg.mpr hα1) (by ring)
  rw [hint_pop _ hmid, hint_pop u hu, hint_pop v hv,
    ← integral_psdSeminormSq_eq_expectedMatrix hH_int (u - v)]
  have h1 : Integrable (fun S ↦ α * empiricalRisk f S u) μ := (hint_emp u hu).const_mul α
  have h2 : Integrable (fun S ↦ (1 - α) * empiricalRisk f S v) μ :=
    (hint_emp v hv).const_mul (1 - α)
  have h12 : Integrable (fun S ↦ α * empiricalRisk f S u + (1 - α) * empiricalRisk f S v) μ :=
    h1.add h2
  have h3 : Integrable (fun S ↦ σ * α * (1 - α) / 2 * psdSeminormSq (H S) (u - v)) μ :=
    (integrable_psdSeminormSq hH_int (u - v)).const_mul _
  have hrhs : Integrable (fun S ↦ α * empiricalRisk f S u + (1 - α) * empiricalRisk f S v -
      σ * α * (1 - α) / 2 * psdSeminormSq (H S) (u - v)) μ := h12.sub h3
  refine (integral_mono_ae (hint_emp _ hmid) hrhs ?_).trans_eq ?_
  · filter_upwards [hae] with S hS using hS.1 u hu v hv α hα0 hα1
  · rw [integral_sub h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]

/-- Population risk Lipschitz bound under `HasLocalNormCondition`: for all `u, v ∈ W`,
`|populationRisk P f u - populationRisk P f v| ≤ L * √(∫ S, psdSeminormSq (H S) (u - v) ∂P^⊗n)`. -/
theorem populationRisk_sub_le_of_hasLocalNormCondition
    [MeasurableSpace 𝒵] {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ W) (hv : v ∈ W) :
    |ProbabilityTheory.populationRisk P f u - ProbabilityTheory.populationRisk P f v| ≤
      L * Real.sqrt (∫ S, psdSeminormSq (H S) (u - v) ∂(Measure.pi fun _ : Fin n ↦ P)) := by
  obtain ⟨hP, hn, _, _, _, hL, _, hf_int, _, hH_int, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let μ := Measure.pi fun _ : Fin n ↦ P
  let φ : (Fin n → 𝒵) → ℝ := fun S ↦ empiricalRisk f S u - empiricalRisk f S v
  have hf_sub : Integrable (fun z ↦ f u z - f v z) P := (hf_int u hu).sub (hf_int v hv)
  have hdiff_φ : φ = fun S ↦ ProbabilityTheory.empiricalExpectation S (fun z ↦ f u z - f v z) := by
    ext S
    simp only [φ, empiricalRisk_eq_empiricalExpectation, ProbabilityTheory.empiricalExpectation_sub]
  have hφ_int : Integrable φ μ := hdiff_φ ▸ ProbabilityTheory.integrable_empiricalExpectation
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hf_sub
  have habs_le : |ProbabilityTheory.populationRisk P f u -
      ProbabilityTheory.populationRisk P f v| ≤ ∫ S, |φ S| ∂μ := by
    have hpop : ProbabilityTheory.populationRisk P f u -
        ProbabilityTheory.populationRisk P f v = ∫ S, φ S ∂μ := by
      rw [ProbabilityTheory.populationRisk_apply, ProbabilityTheory.populationRisk_apply,
        ← integral_sub (hf_int u hu) (hf_int v hv),
        ← ProbabilityTheory.integral_empiricalExpectation_pi (κ := Fin n) hf_sub, hdiff_φ]
    rw [hpop]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm φ
  let I : ℝ := ∫ S, psdSeminormSq (H S) (u - v) ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun S ↦ psdSeminormSq_nonneg (hH_psd S) (u - v)
  have h_amgm : ∀ c : ℝ, 0 < c → ∫ S, |φ S| ∂μ ≤ c / 2 + L ^ 2 * I / (2 * c) := fun c hc ↦ by
    have hae_b : ∀ᵐ S ∂μ, |φ S| ≤ c / 2 + (L ^ 2 / (2 * c)) * psdSeminormSq (H S) (u - v) := by
      filter_upwards [hae] with S hS
      have hsq : |φ S| ^ 2 ≤ L ^ 2 * psdSeminormSq (H S) (u - v) := (sq_abs (φ S)).trans_le
        ((sq_empiricalRisk_sub_le_empiricalExpectation_sq f S u v).trans (hS.2 u hu v hv))
      have h2c : 2 * c * |φ S| ≤ c ^ 2 + L ^ 2 * psdSeminormSq (H S) (u - v) := by
        nlinarith [sq_nonneg (|φ S| - c)]
      have hdiv : |φ S| ≤ (c ^ 2 + L ^ 2 * psdSeminormSq (H S) (u - v)) / (2 * c) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mpr (by linarith)
      refine hdiv.trans_eq ?_
      have hc_ne : c ≠ 0 := hc.ne'; field_simp
    have hrhs_int : Integrable
        (fun S ↦ c / 2 + (L ^ 2 / (2 * c)) * psdSeminormSq (H S) (u - v)) μ :=
      (integrable_const _).add ((integrable_psdSeminormSq hH_int (u - v)).const_mul _)
    refine (integral_mono_ae hφ_int.abs hrhs_int hae_b).trans_eq ?_
    rw [integral_add (integrable_const _) ((integrable_psdSeminormSq hH_int (u - v)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]; ring
  change |ProbabilityTheory.populationRisk P f u - ProbabilityTheory.populationRisk P f v| ≤
    L * Real.sqrt I
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0, Real.sqrt_zero, mul_zero]
    by_contra! hpos
    have hbad := h_amgm (∫ S, |φ S| ∂μ) (hpos.trans_le habs_le)
    rw [← hI0] at hbad; simp only [mul_zero, zero_div, add_zero] at hbad; linarith
  · have hc_pos : 0 < L * Real.sqrt I := mul_pos hL (Real.sqrt_pos.mpr hI_pos)
    refine habs_le.trans ((h_amgm (L * Real.sqrt I) hc_pos).trans_eq ?_)
    have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_nn
    have hsqrt_ne : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp; nlinarith [hsqI]

/-- Continuity of `populationRisk P f` on `W` under `HasLocalNormCondition`. -/
theorem continuousOn_populationRisk_of_hasLocalNormCondition
    [MeasurableSpace 𝒵] {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L) :
    ContinuousOn (ProbabilityTheory.populationRisk P f) W := by
  obtain ⟨_, _, _, _, _, hL, _, _, _, hH_int, hH_psd, _⟩ := hasLocalNormCondition_iff.mp h
  have hEH_psd : (expectedMatrix P H).PosSemidef := posSemidef_expectedMatrix hH_int hH_psd
  let K : ℝ := L * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (expectedMatrix P H))‖
  have hK : 0 ≤ K := mul_nonneg hL.le (norm_nonneg _)
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun u hu v hv ↦ ?_).continuousOn
  rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]
  refine (populationRisk_sub_le_of_hasLocalNormCondition h hu hv).trans ?_
  rw [integral_psdSeminormSq_eq_expectedMatrix hH_int (u - v), ← psdSeminorm_apply]
  exact (mul_le_mul_of_nonneg_left (psdSeminorm_le_opNorm_cfc_sqrt_mul hEH_psd (u - v))
    hL.le).trans_eq (by ring)

end LipschitzAndContinuity

/-! ### 2. Exponential Concavity of the Empirical Risk -/

section ExpConcavity

variable {d n : ℕ} {𝒵 : Type*}

private theorem abs_deriv_le_of_lipOn_Icc {g : ℝ → ℝ} {M : ℝ} (hg : Differentiable ℝ g)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g s - g t| ≤ M * |s - t|)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |deriv g t| ≤ M := by
  have habs : Tendsto (fun δ : ℝ ↦ |δ⁻¹ • (g (t + δ) - g t)|) (𝓝[>] 0) (𝓝 |deriv g t|) :=
    continuous_abs.continuousAt.tendsto.comp (hg t).hasDerivAt.tendsto_slope_zero_right
  refine le_of_tendsto habs ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with δ hδ
  have htδ : t + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hδ.1], by linarith [hδ.2]⟩
  rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hδ.1]
  have hbound := hlip (t + δ) htδ t (Ioo_subset_Icc_self ht)
  rw [show t + δ - t = δ by ring, abs_of_pos hδ.1] at hbound
  exact (inv_mul_le_iff₀ hδ.1).mpr (by linarith)

private theorem deriv_nonneg_of_monotoneOn_Ioo {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hmono : MonotoneOn h (Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ deriv h t := by
  refine ge_of_tendsto (hh t).hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with δ hδ
  have htδ : t + δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1, hδ.1], by linarith [hδ.2]⟩
  exact mul_nonneg (inv_nonneg.mpr hδ.1.le) (sub_nonneg.mpr (hmono ht htδ (by linarith [hδ.1])))

/-- Under seminorm $\sigma$-strong convexity, empirical $L_2$-Lipschitzness with constant $L$, and
twice differentiability of individual sample losses along line segments, `empiricalRisk f S` is
$(\sigma / L^2)$-exponentially concave on any convex set `W`. -/
theorem expConcaveOn_empiricalRisk {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hf_diff : ∀ i : Fin n, Differentiable ℝ (fun w ↦ f w (S i)))
    (hf_diff2 : ∀ i : Fin n, ∀ u v : EuclideanSpace ℝ (Fin d),
      Differentiable ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (v + s • (u - v)) (S i)) t)) :
    ExpConcaveOn W (σ / L ^ 2) (empiricalRisk f S) := by
  rw [expConcaveOn_iff]
  refine ⟨hW, fun u hu v hv a b ha hb hab ↦ ?_⟩
  let η : ℝ := σ / L ^ 2
  have hη : 0 < η := div_pos hσ (sq_pos_of_pos hL)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ v + t • (u - v)
  let g : ℝ → ℝ := fun t ↦ empiricalRisk f S (γ t)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-η * g t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := fun t ht ↦ by
    have hγ_eq : γ t = t • u + (1 - t) • v := by ext j; simp [γ]; ring
    exact hγ_eq ▸ hW hu hv ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hγ_diff : Differentiable ℝ γ :=
    (differentiable_const v).add (differentiable_id.smul_const (u - v))
  let h_loss : Fin n → ℝ → ℝ := fun i s ↦ f (γ s) (S i)
  have hh_diff : ∀ i : Fin n, Differentiable ℝ (h_loss i) := fun i ↦ (hf_diff i).comp hγ_diff
  have hg_eq : g = fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h_loss i t := by
    ext t; simp [g, h_loss, empiricalRisk_apply]
  have hg_diff : Differentiable ℝ g :=
    hg_eq ▸ (Differentiable.fun_sum fun i _ ↦ hh_diff i).const_mul (n : ℝ)⁻¹
  have hderiv_g : deriv g = fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, deriv (h_loss i) t := by
    ext t
    exact (hg_eq ▸ (HasDerivAt.fun_sum fun i _ ↦ (hh_diff i t).hasDerivAt).const_mul
      (n : ℝ)⁻¹).deriv
  have hg'_diff : Differentiable ℝ (deriv g) :=
    hderiv_g ▸ (Differentiable.fun_sum fun i _ ↦ hf_diff2 i u v).const_mul (n : ℝ)⁻¹
  have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ (-η * Real.exp (-η * g t) * deriv g t) t := fun t ↦ by
    convert ((hg_diff t).hasDerivAt.const_mul (-η)).exp using 1; ring
  have hderiv_φ : deriv φ = fun t ↦ -η * Real.exp (-η * g t) * deriv g t :=
    funext fun t ↦ (hφ_hasDeriv t).deriv
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_hasDeriv t).differentiableAt
  have hφ''_hasDeriv : ∀ t : ℝ, HasDerivAt (deriv φ)
      (η * Real.exp (-η * g t) * (η * (deriv g t) ^ 2 - deriv (deriv g) t)) t := fun t ↦ by
    rw [hderiv_φ]
    convert ((((hg_diff t).hasDerivAt.const_mul (-η)).exp.const_mul (-η)).mul
      (hg'_diff t).hasDerivAt) using 1
    ring
  have hφ'_diff : Differentiable ℝ (deriv φ) := fun t ↦ (hφ''_hasDeriv t).differentiableAt
  have hlip_g : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |g s - g t| ≤ (L * psdSeminorm H (u - v)) * |s - t| := fun s hs t ht ↦ by
    have hsub : γ s - γ t = (s - t) • (u - v) := by ext j; simp [γ]; ring
    refine (abs_empiricalRisk_sub_le hH hL.le (hlip _ (hγ_mem s hs) _ (hγ_mem t ht))).trans_eq ?_
    rw [hsub, psdSeminorm_apply, psdSeminormSq_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, ← psdSeminorm_apply]; ring
  let q : ℝ := psdSeminormSq H (u - v)
  let gTilde : ℝ → ℝ := fun t ↦ g t - (σ * q / 2) * t ^ 2
  have hgTilde_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) gTilde := by
    refine ⟨convex_Icc 0 1, fun x hx y hy c₁ c₂ hc₁ hc₂ hc₁₂ ↦ ?_⟩
    have hc₂_eq : c₂ = 1 - c₁ := by linarith
    have hγ_comb : γ (c₁ * x + c₂ * y) = c₁ • γ x + (1 - c₁) • γ y := by
      ext j; simp [γ, hc₂_eq]; ring
    have hγ_sub : γ x - γ y = (x - y) • (u - v) := by ext j; simp [γ]; ring
    have hsc_xy := hsc (γ x) (hγ_mem x hx) (γ y) (hγ_mem y hy) c₁ hc₁ (by linarith)
    rw [← hγ_comb, hγ_sub, psdSeminormSq_smul] at hsc_xy
    change empiricalRisk f S (γ (c₁ * x + c₂ * y)) ≤
      c₁ * empiricalRisk f S (γ x) + (1 - c₁) * empiricalRisk f S (γ y) -
        σ * c₁ * (1 - c₁) / 2 * ((x - y) ^ 2 * q) at hsc_xy
    have hid : σ * q / 2 * (c₁ * x + c₂ * y) ^ 2 = c₁ * (σ * q / 2 * x ^ 2) +
        c₂ * (σ * q / 2 * y ^ 2) - σ * c₁ * c₂ / 2 * ((x - y) ^ 2 * q) := by rw [hc₂_eq]; ring
    rw [← hc₂_eq] at hsc_xy; simp only [gTilde, g, smul_eq_mul]; linarith [hsc_xy, hid]
  have hgTilde_hasDeriv : ∀ t : ℝ, HasDerivAt gTilde (deriv g t - σ * q * t) t := fun t ↦ by
    refine (hg_diff t).hasDerivAt.sub ?_
    convert ((hasDerivAt_pow 2 t).const_mul (σ * q / 2)) using 1; ring
  have hgTilde'_hasDeriv : ∀ t : ℝ, HasDerivAt (deriv gTilde) (deriv (deriv g) t - σ * q) t :=
    fun t ↦ by
      rw [show deriv gTilde = fun s ↦ deriv g s - σ * q * s from
        funext fun s ↦ (hgTilde_hasDeriv s).deriv]
      exact (hg'_diff t).hasDerivAt.sub (by simpa using (hasDerivAt_id t).const_mul (σ * q))
  have hmono_gTilde' : MonotoneOn (deriv gTilde) (Ioo (0 : ℝ) 1) :=
    (hgTilde_conv.monotoneOn_deriv fun t _ ↦ (hgTilde_hasDeriv t).differentiableAt).mono
      Ioo_subset_Icc_self
  have hφ_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) φ := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hφ_diff.continuous.continuousOn
      hφ_diff.differentiableOn hφ'_diff.differentiableOn fun t ht_int ↦ ?_
    have ht : t ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht_int
    rw [Function.iterate_succ_apply', Function.iterate_one, (hφ''_hasDeriv t).deriv]
    have h1_sq : (deriv g t) ^ 2 ≤ L ^ 2 * q := by
      refine (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
        (abs_deriv_le_of_lipOn_Icc hg_diff hlip_g ht) 2).trans_eq ?_)
      rw [mul_pow, psdSeminorm_sq hH]
    have h2_nn : 0 ≤ deriv (deriv gTilde) t :=
      deriv_nonneg_of_monotoneOn_Ioo (fun s ↦ (hgTilde'_hasDeriv s).differentiableAt)
        hmono_gTilde' ht
    rw [(hgTilde'_hasDeriv t).deriv] at h2_nn
    have hη_mul : η * (deriv g t) ^ 2 ≤ σ * q := by
      refine (mul_le_mul_of_nonneg_left h1_sq hη.le).trans_eq ?_
      have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'; dsimp [η]; field_simp
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le (Real.exp_pos _).le) (by linarith)
  have h_eval :=
    hφ_conc.2 (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) ha hb hab
  rw [show a • (1 : ℝ) + b • (0 : ℝ) = a by simp] at h_eval
  have hγa : γ a = a • u + b • v := by
    have hb_eq : b = 1 - a := by linarith
    ext j; simp [γ, hb_eq]; ring
  change a • φ 1 + b • φ 0 ≤ φ a at h_eval
  simpa only [φ, g, η, show γ 1 = u by simp [γ], show γ 0 = v by simp [γ], hγa] using h_eval

end ExpConcavity

/-! ### 3. Empirical Risk Minimizer Localization and Almost Sure Loss Boundedness -/

section Boundedness

variable {d n : ℕ} {𝒵 : Type*}

/-- Quadratic growth of `empiricalRisk f S` around any empirical risk minimizer `wHat` on a convex
set `W`: `psdSeminormSq H (w - wHat) ≤ (4 / σ) * (empiricalRisk f S w - empiricalRisk f S wHat)`. -/
theorem psdSeminorm_sub_erm_sq_le {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {H : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    {wHat : EuclideanSpace ℝ (Fin d)} (herm : IsERM f W S wHat)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    psdSeminormSq H (w - wHat) ≤ (4 / σ) * (empiricalRisk f S w - empiricalRisk f S wHat) := by
  have hmid : (1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wHat ∈ W :=
    hW hw herm.1 (by norm_num) (by norm_num) (by norm_num)
  have hmin := herm.2 _ hmid
  have hsc_mid := hsc w hw wHat herm.1 (1 / 2) (by norm_num) (by norm_num)
  have hdiv : psdSeminormSq H (w - wHat) ≤
      (4 * (empiricalRisk f S w - empiricalRisk f S wHat)) / σ :=
    (le_div_iff₀' hσ).mpr (by linarith)
  exact hdiv.trans_eq (by ring)

/-- Excess empirical risk above an empirical risk minimizer is bounded by `4 * L ^ 2 / σ`. -/
theorem empiricalRisk_sub_erm_le_four_mul_sq_div {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex ℝ W) {H : Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    {wHat : EuclideanSpace ℝ (Fin d)} (herm : IsERM f W S wHat)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W)
    (hlip : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f w z - f wHat z) ^ 2) ≤
      L ^ 2 * psdSeminormSq H (w - wHat)) :
    empiricalRisk f S w - empiricalRisk f S wHat ≤ 4 * L ^ 2 / σ := by
  let Δ : ℝ := empiricalRisk f S w - empiricalRisk f S wHat
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (herm.2 w hw)
  have hsq : Δ ^ 2 ≤ (4 * L ^ 2 / σ) * Δ :=
    (sq_empiricalRisk_sub_le_empiricalExpectation_sq f S w wHat).trans
      (hlip.trans ((mul_le_mul_of_nonneg_left (psdSeminorm_sub_erm_sq_le hW hσ hsc herm hw)
        (sq_nonneg L)).trans_eq (by ring)))
  change Δ ≤ 4 * L ^ 2 / σ
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · rw [← hΔ0]; positivity
  · nlinarith

/-- Seminorm localization of any point `w ∈ W` around an empirical risk minimizer `wHat`:
`psdSeminormSq H (w - wHat) ≤ 32 * L ^ 2 / σ ^ 2`. -/
theorem psdSeminorm_sub_erm_sq_le_thirtyTwo {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex ℝ W) {H : Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    {wHat : EuclideanSpace ℝ (Fin d)} (herm : IsERM f W S wHat)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W)
    (hlip : ProbabilityTheory.empiricalExpectation S (fun z ↦ (f w z - f wHat z) ^ 2) ≤
      L ^ 2 * psdSeminormSq H (w - wHat)) :
    psdSeminormSq H (w - wHat) ≤ 32 * L ^ 2 / σ ^ 2 := by
  have hdiff := empiricalRisk_sub_erm_le_four_mul_sq_div hW hσ hsc herm hw hlip
  calc
    psdSeminormSq H (w - wHat) ≤ (4 / σ) * (empiricalRisk f S w - empiricalRisk f S wHat) :=
      psdSeminorm_sub_erm_sq_le hW hσ hsc herm hw
    _ ≤ (4 / σ) * (4 * L ^ 2 / σ) := by gcongr
    _ = 16 * (L ^ 2 / σ ^ 2) := by ring
    _ ≤ 32 * (L ^ 2 / σ ^ 2) := by
      have hnn : 0 ≤ L ^ 2 / σ ^ 2 := by positivity
      linarith
    _ = 32 * L ^ 2 / σ ^ 2 := by ring

private theorem empiricalRisk_sub_le_four_mul_sq_div {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex ℝ W) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ W) (hv : v ∈ W) :
    empiricalRisk f S v - empiricalRisk f S u ≤ 4 * L ^ 2 / σ := by
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • u + (1 - 1 / 2 : ℝ) • v
  have hm_mem : m ∈ W := hW hu hv (by norm_num) (by norm_num) (by norm_num)
  have hsc_mid : empiricalRisk f S m ≤ (1 / 2) * empiricalRisk f S u +
      (1 - 1 / 2) * empiricalRisk f S v - σ * (1 / 2) * (1 - 1 / 2) / 2 * psdSeminormSq H (u - v) :=
    hsc u hu v hv (1 / 2) (by norm_num) (by norm_num)
  have hsub_vm : v - m = (-1 / 2 : ℝ) • (u - v) := by ext j; simp [m]; ring
  let t : ℝ := psdSeminorm H (u - v)
  have hlip_vm : empiricalRisk f S v - empiricalRisk f S m ≤ (1 / 2) * L * t := by
    refine (le_abs_self _).trans ((abs_empiricalRisk_sub_le hH hL (hlip v hv m hm_mem)).trans_eq ?_)
    rw [hsub_vm, psdSeminorm_apply, psdSeminormSq_smul, Real.sqrt_mul (sq_nonneg (-1 / 2 : ℝ)),
      Real.sqrt_sq_eq_abs, ← psdSeminorm_apply]
    dsimp [t]; norm_num; ring
  have hbound_t : empiricalRisk f S v - empiricalRisk f S u ≤ L * t - (σ / 4) * t ^ 2 := by
    rw [(psdSeminorm_sq hH (u - v)).symm] at hsc_mid; linarith
  have hquad : L * t - (σ / 4) * t ^ 2 ≤ L ^ 2 / σ :=
    (le_div_iff₀ hσ).mpr (by nlinarith [sq_nonneg (σ * t - 2 * L)])
  have hL2_nn : 0 ≤ L ^ 2 / σ := by positivity
  linarith [show 4 * L ^ 2 / σ = 4 * (L ^ 2 / σ) by ring]

/-- Uniform empirical risk increment bound
`|empiricalRisk f S w - empiricalRisk f S wStar| ≤ 4 * L ^ 2 / σ` for all `w, wStar ∈ W`. -/
theorem abs_empiricalRisk_sub_le_four_mul_sq_div {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex ℝ W) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    {w wStar : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) (hwStar : wStar ∈ W) :
    |empiricalRisk f S w - empiricalRisk f S wStar| ≤ 4 * L ^ 2 / σ :=
  abs_sub_le_iff.mpr ⟨empiricalRisk_sub_le_four_mul_sq_div hW hH hσ hL hsc hlip hwStar hw,
    empiricalRisk_sub_le_four_mul_sq_div hW hH hσ hL hsc hlip hw hwStar⟩

private theorem ae_le_of_ae_empiricalExpectation_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    [IsProbabilityMeasure P] (hn : 1 ≤ n) {g : 𝒵 → ℝ} {B : ℝ}
    (hae : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ProbabilityTheory.empiricalExpectation S g ≤ B) :
    ∀ᵐ z ∂P, g z ≤ B := by
  let μ := Measure.pi fun _ : Fin n ↦ P
  let A : Set 𝒵 := {z | ¬ g z ≤ B}
  rw [ae_iff]; change P A = 0
  have hrect_sub : (Set.univ.pi fun _ : Fin n ↦ A) ⊆
      {S : Fin n → 𝒵 | ¬ ProbabilityTheory.empiricalExpectation S g ≤ B} := fun S hS hle ↦ by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hsum : ∑ _i : Fin n, B < ∑ i : Fin n, g (S i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ not_le.mp (hS i (Set.mem_univ i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin] at hle
    exact not_lt_of_ge hle ((lt_inv_mul_iff₀ (Nat.cast_pos.mpr hn)).mpr hsum)
  have hpi_zero : μ (Set.univ.pi fun _ : Fin n ↦ A) = 0 :=
    measure_mono_null hrect_sub (ae_iff.mp hae)
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpi_zero
  exact (pow_eq_zero_iff (by omega)).mp hpi_zero

/-- Pointwise almost sure loss increment bound under `HasLocalNormCondition`: for any `wStar ∈ W`
and `w ∈ W`, `|f w z - f wStar z| ≤ 4 * L ^ 2 / σ` holds for `P`-almost every `z`. -/
theorem ae_abs_sub_le_four_mul_sq_div [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    ∀ᵐ z ∂P, |f w z - f wStar z| ≤ 4 * L ^ 2 / σ := by
  obtain ⟨hP, hn, _, hW_conv, hσ, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hae_emp : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      |empiricalRisk f S w - empiricalRisk f S wStar| ≤ 4 * L ^ 2 / σ := by
    filter_upwards [hae] with S hS using
      abs_empiricalRisk_sub_le_four_mul_sq_div hW_conv (hH_psd S) hσ hL.le hS.1 hS.2 hw hwStar
  have hae1 : ∀ᵐ z ∂P, f w z - f wStar z ≤ 4 * L ^ 2 / σ := by
    refine ae_le_of_ae_empiricalExpectation_le hn ?_
    filter_upwards [hae_emp] with S hS
    rw [ProbabilityTheory.empiricalExpectation_sub, ← empiricalRisk_eq_empiricalExpectation,
      ← empiricalRisk_eq_empiricalExpectation]
    exact (abs_sub_le_iff.mp hS).1
  have hae2 : ∀ᵐ z ∂P, f wStar z - f w z ≤ 4 * L ^ 2 / σ := by
    refine ae_le_of_ae_empiricalExpectation_le hn ?_
    filter_upwards [hae_emp] with S hS
    rw [ProbabilityTheory.empiricalExpectation_sub, ← empiricalRisk_eq_empiricalExpectation,
      ← empiricalRisk_eq_empiricalExpectation]
    exact (abs_sub_le_iff.mp hS).2
  filter_upwards [hae1, hae2] with z hz1 hz2 using abs_sub_le_iff.mpr ⟨hz1, hz2⟩

/-- Uniform samplewise almost sure loss increment bound under `HasLocalNormCondition`: almost
surely over $S \sim P^{\otimes n}$, `|f w (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ` holds
simultaneously for all `w ∈ W` and `i : Fin n`. -/
theorem ae_forall_mem_abs_sub_le_four_mul_sq_div [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ w ∈ W, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ := by
  obtain ⟨hP, _, _, _, _, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  have hae_W₀ : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ w ∈ W₀, ∀ i : Fin n,
      |f w (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ := by
    rw [eventually_countable_ball hW₀_count]; intro w hw₀; rw [eventually_all]; intro i
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
      |>.tendsto_ae (ae_abs_sub_le_four_mul_sq_div h hwStar (hW₀_sub hw₀))
  filter_upwards [hae, hae_W₀] with S hS hSW₀ w hw i
  have hcont_f : ContinuousOn (fun x ↦ f x (S i)) W :=
    continuousOn_loss_of_empiricalExpectation_sq_le (hH_psd S) hL.le hS.2 i
  have hwithin : ContinuousWithinAt (fun x ↦ |f x (S i) - f wStar (S i)|) W₀ w :=
    (continuous_abs.comp_continuousOn (hcont_f.sub continuousOn_const) w hw).mono hW₀_sub
  have : (𝓝[W₀] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hW₀_dense hw)
  exact le_of_tendsto hwithin.tendsto (eventually_nhdsWithin_of_forall fun x hx ↦ hSW₀ x hx i)

end Boundedness

end Papers.arxiv_2302_10726

end

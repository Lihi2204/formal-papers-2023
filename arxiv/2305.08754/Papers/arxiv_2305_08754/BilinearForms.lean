module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.LindebergMomentBounds
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bilinear Forms of Independent Measurement Ensembles: CLT, Counterexample, and Vanishing Laws

This module formalizes the asymptotic Gaussianity, localization counterexample, exact second
moment, weak convergence to zero, and Rosenthal fourth-moment almost sure vanishing of bilinear
forms $\mathbf{v}^{\mathsf{T}}\mathbf{A}\mathbf{u}$ and normalized inner products
$\langle \mathbf{v}, \mathbf{A}\mathbf{u} \rangle$, $\langle \mathbf{h},
\mathbf{A}^{\mathsf{T}}\mathbf{m} \rangle$ for independent measurement ensembles $\mathbf{A} \in
\mathcal{I}$ from Section III.B (Proposition 6) and Appendix H (Steps 3c and 4c) of Dang Qua
Nguyen and Taejoon Kim, *"On the Stability of Approximate Message Passing with Independent
Measurement Ensembles"* (`arXiv:2305.08754v4`), proved under standard Lean axioms.

## Main declarations

* `tendsto_probabilityMeasure_sqrt_mul_bilinear_of_lyapunov`: rescaled bilinear-form central limit
  theorem $\sqrt{n_N}\,\mathbf{v}(N)^{\mathsf{T}}\mathbf{A}(N)\mathbf{u}(N) \Rightarrow
  \mathcal{N}(0, 1)$ under the Lyapunov delocalization condition
  $\|\mathbf{v}(N)\|_{2+2\alpha}^{2+2\alpha} \|\mathbf{u}(N)\|_{2+2\alpha}^{2+2\alpha} \to 0$.
* `not_tendsto_probabilityMeasure_sqrt_mul_bilinear_rademacher_e0`: genuine product-Rademacher
  counterexample at localized unit vectors $\mathbf{u}(N) = \mathbf{v}(N) = \mathbf{e}_0$ showing
  that $\sqrt{n}\,\mathbf{v}^{\mathsf{T}}\mathbf{A}\mathbf{u}$ has constant Rademacher law and does
  not converge weakly to $\mathcal{N}(0, 1)$ without delocalization.
* `integral_sq_bilinear_eq_inv_n` and `tendsto_probabilityMeasure_bilinear_zero`: exact second
  moment $\mathbb{E}[(\mathbf{v}^{\mathsf{T}}\mathbf{A}\mathbf{u})^2] = n^{-1}$ and unscaled weak
  vanishing $\mathbf{v}(N)^{\mathsf{T}}\mathbf{A}(N)\mathbf{u}(N) \Rightarrow \mathcal{N}(0, 0)$
  for arbitrary unit vectors under `IsIndependentEntriesMatrix` (`Section~\ref{definitionA}`)
  without higher-moment bounds.
* `ae_tendsto_inv_n_bilinear_zero`, `ae_tendsto_vecInner_mulVec_zero`, and
  `ae_tendsto_vecInner_transpose_mulVec_zero`: Rosenthal fourth-moment and Borel–Cantelli almost
  sure vanishing of $n_N^{-1}\mathbf{v}(N)^{\mathsf{T}}\mathbf{A}(N)\mathbf{u}(N)$,
  $\langle \mathbf{v}(N), \mathbf{A}(N)\mathbf{u}(N) \rangle$, and
  $\langle \mathbf{h}(N), \mathbf{A}(N)^{\mathsf{T}}\mathbf{m}(N) \rangle$.

## Source correspondence

* Section III.B, Proposition 6 (`MainResult.tex` lines 93–98) ↔
  `tendsto_probabilityMeasure_sqrt_mul_bilinear_of_lyapunov`,
  `not_tendsto_probabilityMeasure_sqrt_mul_bilinear_rademacher_e0`,
  `integral_sq_bilinear_eq_inv_n`, `tendsto_probabilityMeasure_bilinear_zero`.
* Appendix H, Step 3c (`Appendix.tex` lines 153–171, eqs. `\label{eq:3.6}`–`\label{eq:3.7}`) and
  Step 4c (`Appendix.tex` lines 357–364, eq. `\label{eq:4.6d}`) ↔
  `ae_tendsto_inv_n_bilinear_zero`, `ae_tendsto_vecInner_mulVec_zero`,
  `ae_tendsto_vecInner_transpose_mulVec_zero`.

## Formalization notes

* Section III.B, Proposition 6 (`MainResult.tex` lines 93–98) writes
  $\mathbf{v}^*\mathbf{A}\mathbf{u} \xRightarrow{d} Z / \sqrt{n}$ ($Z \sim \mathcal{N}(0, 1)$) for
  arbitrary unit vectors $\|\mathbf{u}\|_2 = \|\mathbf{v}\|_2 = 1$ and $\mathbf{A} \in \mathcal{I}$.
  While unscaled $\mathbf{v}^*\mathbf{A}\mathbf{u} \xRightarrow{d} \mathcal{N}(0, 0)$ holds for all
  unit vectors under `IsIndependentEntriesMatrix` alone
  (`tendsto_probabilityMeasure_bilinear_zero`), the rescaled statement
  $\sqrt{n}\,\mathbf{v}^*\mathbf{A}\mathbf{u} \xRightarrow{d} \mathcal{N}(0, 1)$ requires
  delocalization (`tendsto_probabilityMeasure_sqrt_mul_bilinear_of_lyapunov`) and fails at
  $\mathbf{u} = \mathbf{v} = \mathbf{e}_0$ for i.i.d. Rademacher $\mathbf{A} \in \mathcal{I}$
  (`not_tendsto_probabilityMeasure_sqrt_mul_bilinear_rademacher_e0`). In Appendix H, Steps 3c and
  4c only require almost sure vanishing of $\frac{1}{n}\mathbf{v}^*\widetilde{\mathbf{A}}\mathbf{u}$
  and $\frac{1}{N}\mathbf{m}^*\widetilde{\mathbf{A}}\mathbf{h}$, which holds without delocalization
  by Rosenthal's fourth-moment inequality (`ae_tendsto_vecInner_mulVec_zero`,
  `ae_tendsto_vecInner_transpose_mulVec_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure charFun_rademacherMeasure)
open scoped ENNReal Matrix NNReal Topology

/-! ### Internal Moment and Characteristic-Function Helpers -/

private lemma rpow_le_1_add {x p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) : |x| ^ q ≤ 1 + |x| ^ p := by
  rcases le_or_gt |x| 1 with h | h
  · linarith [(rpow_le_rpow (abs_nonneg _) h hq0).trans_eq (one_rpow _),
      rpow_nonneg (abs_nonneg x) p]
  · linarith [rpow_le_rpow_of_exponent_le h.le hqp]

private lemma integrable_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma memLp_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n N : ℕ} {α M q : ℝ} (hq0 : 0 < q) (hq : q ≤ 2 + 2 * α) {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) (i : Fin n) (j : Fin N) :
    MemLp (fun ω ↦ A ω i j) (ENNReal.ofReal q) P :=
  (integrable_norm_rpow_iff (hA.1 i j) (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top).mp <| by
      rw [ENNReal.toReal_ofReal hq0.le]
      simpa [Real.norm_eq_abs] using integrable_norm_rpow_of_le (hA.1 i j) hq0.le
        (hq0.le.trans hq) hq (by simpa [Real.norm_eq_abs] using (hA.2.2.2.2 i j).1)

private lemma norm_charFun_sum_sub_exp_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hind : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (2 + 2 * α)) P) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let V := ∑ i : ι, ∫ ω, (X i ω) ^ 2 ∂P; let L := ∑ i : ι, ∫ ω, |X i ω| ^ (2 + 2 * α) ∂P
    ‖charFun (P.map (fun ω ↦ ∑ i : ι, X i ω)) t - Complex.exp (-(t ^ 2 * V / 2))‖ ≤
      |t| ^ 3 * ε * V / 6 + t ^ 2 * ((ε ^ (2 * α))⁻¹ * L) +
        t ^ 4 * ((ε ^ 2 + (ε ^ (2 * α))⁻¹ * L) * V) / 8 := by
  intro V L
  have hpc : charFun (P.map (fun ω ↦ ∑ i : ι, X i ω)) t = ∏ i : ι, charFun (P.map (X i)) t := by
    simpa [Finset.prod_apply] using congr_fun ((hind.restrict
      Finset.univ).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ (hmem i).aemeasurable) t
  have hpe : Complex.exp (-(t ^ 2 * V / 2)) = ∏ i : ι, Complex.exp (-(t ^ 2 * (∫ ω,
      (X i ω) ^ 2 ∂P) / 2)) := by
    rw [← Complex.exp_sum]; congr 1; dsimp [V]; push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  have htr : ∑ i : ι, ∫ ω in {ω | ε < |X i ω|}, (X i ω) ^ 2 ∂P ≤ (ε ^ (2 * α))⁻¹ * L :=
    (Finset.sum_le_sum fun i _ ↦ setIntegral_sq_le_inv_rpow_mul_integral_rpow hα hε (hmem i)
      (hint i)).trans_eq (Finset.mul_sum _ _ _).symm
  have hsq : ∑ i : ι, (∫ ω, (X i ω) ^ 2 ∂P) ^ 2 ≤ (ε ^ 2 + (ε ^ (2 * α))⁻¹ * L) * V := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [integral_sq_le_sq_add_setIntegral_abs_gt (hmem i) ε, Finset.single_le_sum (f :=
      fun j : ι ↦ ∫ ω in {ω | ε < |X j ω|}, (X j ω) ^ 2 ∂P) (fun _ _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _) (Finset.mem_univ i)]
  rw [hpc, hpe]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ (fun _ _ ↦ norm_charFun_le_one t)
    fun i _ ↦ ?_).trans ?_
  · rw [show Complex.exp (-(t ^ 2 * (∫ ω, (X i ω) ^ 2 ∂P) / 2)) = ((Real.exp (-(t ^ 2 * (∫ ω,
        (X i ω) ^ 2 ∂P) / 2)) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [sq_nonneg t, show 0 ≤ ∫ ω, (X i ω) ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _]
  · refine (Finset.sum_le_sum fun i _ ↦ norm_charFun_map_sub_exp_le (hmem i) (hmean i) t hε).trans
      ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]; dsimp [V]; gcongr

private lemma tendsto_prob_of_lyap {μ : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (μ N)]
    {V L : ℕ → ℝ} {v : ℝ≥0} {α : ℝ} (hV0 : ∀ N, 0 ≤ V N) (hV : Tendsto V atTop (𝓝 (v : ℝ)))
    (hL : Tendsto L atTop (𝓝 0)) (hbd : ∀ N (t : ℝ) {ε : ℝ}, 0 < ε →
      ‖charFun (μ N) t - Complex.exp (-(t ^ 2 * V N / 2))‖ ≤ |t| ^ 3 * ε * V N / 6 +
        t ^ 2 * ((ε ^ (2 * α))⁻¹ * L N) + t ^ 4 * ((ε ^ 2 + (ε ^ (2 * α))⁻¹ * L N) * V N) / 8) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N ↦ ⟨μ N, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have hd0 : Tendsto (fun N ↦ charFun (μ N) t - Complex.exp (-(t ^ 2 * V N / 2))) atTop (𝓝 0) :=
    by rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro δ hδ
       let C := (|t| ^ 3 / 6 + t ^ 4 / 8) * ((v : ℝ) + 1); let ε := min 1 (δ / (4 * (C + 1)))
       have hε : 0 < ε := lt_min zero_lt_one (by positivity)
       have hε2 : ε ^ 2 ≤ ε := by nlinarith [min_le_left (1 : ℝ) (δ / (4 * (C + 1)))]
       have hεC : ε * C ≤ δ / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
         (by positivity)).trans (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
           (by norm_num : (0 : ℝ) < 4)]; linarith)
       have ht1 : Tendsto (fun N ↦ t ^ 2 * ((ε ^ (2 * α))⁻¹ * L N)) atTop (𝓝 0) := by
         simpa using (hL.const_mul (ε ^ (2 * α))⁻¹).const_mul (t ^ 2)
       have ht2 : Tendsto (fun N ↦ t ^ 4 * ((ε ^ (2 * α))⁻¹ * L N * V N) / 8) atTop (𝓝 0) := by
         simpa [div_eq_mul_inv] using
           (((hL.const_mul (ε ^ (2 * α))⁻¹).mul hV).const_mul (t ^ 4)).mul_const (8 : ℝ)⁻¹
       filter_upwards [(tendsto_order.mp hV).2 ((v : ℝ) + 1) (by linarith),
         (tendsto_order.mp ht1).2 (δ / 3) (by positivity),
         (tendsto_order.mp ht2).2 (δ / 3) (by positivity)] with N hnV hnL1 hnL2
       rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
       have h1 : |t| ^ 3 * ε * V N / 6 + t ^ 4 * (ε ^ 2 * V N) / 8 ≤ ε * C :=
         (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnV.le
             (by positivity)) (by norm_num)) (div_le_div_of_nonneg_right
             (mul_le_mul_of_nonneg_left (mul_le_mul hε2 hnV.le (hV0 N) hε.le) (by positivity))
             (by norm_num))).trans_eq (by dsimp [C]; ring)
       linarith [hbd N t hε]
  have hexp : Tendsto (fun N ↦ Complex.exp (-(t ^ 2 * V N / 2))) atTop
      (𝓝 (Complex.exp (-((v : ℝ) : ℂ) * t ^ 2 / 2))) := by
    have h1 := ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-(t ^ 2 * (x : ℂ) / 2))).tendsto (v : ℝ)).comp hV
    rwa [show -(t ^ 2 * ((v : ℝ) : ℂ) / 2) = -((v : ℝ) : ℂ) * t ^ 2 / 2 by ring] at h1
  simpa [neg_div] using hd0.add hexp

private lemma scaled_entry_sum_props {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M q : ℝ} (hq0 : 0 < q) (hq : q ≤ 2 + 2 * α)
    {A : Ω → Matrix (Fin n) (Fin N) ℝ} (hA : IsIndependentMeasurementMatrix P α M A)
    (idx : ι → Fin n × Fin N) (hidx : Function.Injective idx) (w : ι → ℝ) :
    iIndepFun (fun k ω ↦ w k * A ω (idx k).1 (idx k).2) P ∧
    (∀ k, MemLp (fun ω ↦ w k * A ω (idx k).1 (idx k).2) (ENNReal.ofReal q) P) ∧
    (∀ k, Integrable (fun ω ↦ |w k * A ω (idx k).1 (idx k).2| ^ (2 + 2 * α)) P) ∧
    (∀ k, ∫ ω, w k * A ω (idx k).1 (idx k).2 ∂P = 0) ∧
    (∑ k : ι, ∫ ω, (w k * A ω (idx k).1 (idx k).2) ^ 2 ∂P = (n : ℝ)⁻¹ * ∑ k : ι, (w k) ^ 2) ∧
    (∑ k : ι, ∫ ω, |w k * A ω (idx k).1 (idx k).2| ^ (2 + 2 * α) ∂P ≤
      max M 0 * (n : ℝ) ^ (-(1 + α)) * ∑ k : ι, |w k| ^ (2 + 2 * α)) := by
  have hp (k) : (fun ω ↦ |w k * A ω (idx k).1 (idx k).2| ^ (2 + 2 * α)) =
      fun ω ↦ |w k| ^ (2 + 2 * α) * |A ω (idx k).1 (idx k).2| ^ (2 + 2 * α) := by
    ext; rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
  refine ⟨(hA.2.1.precomp hidx).comp (fun k x ↦ w k * x) (fun _ ↦ by fun_prop),
    fun k ↦ (memLp_entry hq0 hq hA _ _).const_mul _, fun k ↦ hp k ▸ (hA.2.2.2.2 _ _).1.const_mul _,
    fun k ↦ by rw [integral_const_mul, hA.2.2.1 _ _, mul_zero], ?_,
    (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm⟩
  · simp_rw [mul_pow, integral_const_mul, hA.2.2.2.1, mul_comm _ (n : ℝ)⁻¹, ← Finset.mul_sum]
  · rw [hp k, integral_const_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
      ((hA.2.2.2.2 _ _).2.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)))
      (by positivity)

/-! ### Bilinear-Form Lyapunov CLT, Rademacher Counterexample, and Vanishing Laws -/

private lemma bilinear_sum_eq {n N : ℕ} (c : ℝ) (v : Fin n → ℝ) (u : Fin N → ℝ)
    (A : Matrix (Fin n) (Fin N) ℝ) :
    c * ∑ i : Fin n, ∑ j : Fin N, v i * A i j * u j =
      ∑ p : Fin n × Fin N, (c * v p.1 * u p.2) * A p.1 p.2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_prod_sq_eq {n N : ℕ} (c : ℝ) (v : Fin n → ℝ) (u : Fin N → ℝ) :
    ∑ p : Fin n × Fin N, (c * v p.1 * u p.2) ^ 2 = c ^ 2 * ((∑ i, v i ^ 2) * ∑ j, u j ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ i j, (c * v i * u j) ^ 2 = c ^ 2 * ((v i) ^ 2 * (u j) ^ 2) by intros; ring,
    ← Finset.mul_sum, ← Finset.sum_mul]

private lemma bilinear_charFun_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M : ℝ} (hα : 0 < α)
    {A : Ω → Matrix (Fin n) (Fin N) ℝ} (hA : IsIndependentMeasurementMatrix P α M A)
    {u : Fin N → ℝ} {v : Fin n → ℝ} (hu : vecL2Norm u = 1) (hv : vecL2Norm v = 1)
    (c t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let V := c ^ 2 * (n : ℝ)⁻¹; let L := max M 0 * (|c| ^ (2 + 2 * α) * (n : ℝ) ^ (-(1 + α))) *
      (vecLpSum (2 + 2 * α) v * vecLpSum (2 + 2 * α) u)
    ‖charFun (P.map (fun ω ↦ c * ∑ i : Fin n, ∑ j : Fin N, v i * A ω i j * u j)) t -
        Complex.exp (-(t ^ 2 * V / 2))‖ ≤ |t| ^ 3 * ε * V / 6 + t ^ 2 * ((ε ^ (2 * α))⁻¹ * L)
      + t ^ 4 * ((ε ^ 2 + (ε ^ (2 * α))⁻¹ * L) * V) / 8 := by
  intro V L; let w (p : Fin n × Fin N) := c * v p.1 * u p.2
  rcases scaled_entry_sum_props two_pos (by linarith : (2 : ℝ) ≤ 2 + 2 * α) hA id
      Function.injective_id w with ⟨hXi, hXL2, hXint, hX0, hVsum, hLsum⟩
  have hVe : (∑ p : Fin n × Fin N, ∫ ω, (w p * A ω (id p).1 (id p).2) ^ 2 ∂P) = V := by
    rw [hVsum, sum_prod_sq_eq, ← sq_vecL2Norm, ← sq_vecL2Norm, hv, hu]; dsimp [V]; ring
  have hLle : ∑ p : Fin n × Fin N, ∫ ω, |w p * A ω (id p).1 (id p).2| ^ (2 + 2 * α) ∂P ≤ L := by
    refine hLsum.trans_eq ?_; rw [Fintype.sum_prod_type]
    simp_rw [w, show ∀ i j, |c * v i * u j| ^ (2 + 2 * α) = |c| ^ (2 + 2 * α) * (|v i| ^
        (2 + 2 * α) * |u j| ^ (2 + 2 * α)) by intro i j; rw [abs_mul, abs_mul, mul_rpow
        (by positivity) (abs_nonneg _), mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc],
      ← Finset.mul_sum, ← Finset.sum_mul, ← vecLpSum_def]; dsimp [L]; ring
  have hVnn : 0 ≤ V := by positivity
  rw [show (fun ω ↦ c * ∑ i : Fin n, ∑ j : Fin N, v i * A ω i j * u j) =
    fun ω ↦ ∑ p : Fin n × Fin N, w p * A ω (id p).1 (id p).2 by ext; exact bilinear_sum_eq ..,
    ← hVe]
  refine (norm_charFun_sum_sub_exp_le hα hXi (fun p ↦ by simpa using hXL2 p) hX0 hXint t hε).trans
    ?_
  rw [hVe]; gcongr

/-- Rescaled bilinear-form CLT under Lyapunov delocalization: for unit vectors `u N`, `v N` with
$\|\mathbf{v}(N)\|_{2+2\alpha}^{2+2\alpha} \|\mathbf{u}(N)\|_{2+2\alpha}^{2+2\alpha} \to 0$
(`0 < α`) and `∀ᶠ N in atTop, 1 ≤ n N`, $\sqrt{n_N}\,\mathbf{v}^*\mathbf{A}\mathbf{u}
\Rightarrow \mathcal{N}(0,1)$. -/
theorem tendsto_probabilityMeasure_sqrt_mul_bilinear_of_lyapunov
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} (hn : ∀ᶠ N in atTop, 1 ≤ n N) {α M : ℝ} (hα : 0 < α)
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N))
    (u : (N : ℕ) → Fin (N_dim N) → ℝ) (v : (N : ℕ) → Fin (n N) → ℝ)
    (hu : ∀ N, vecL2Norm (u N) = 1) (hv : ∀ N, vecL2Norm (v N) = 1)
    (hlyap : Tendsto
      (fun N ↦ vecLpSum (2 + 2 * α) (v N) * vecLpSum (2 + 2 * α) (u N)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun ω ↦ Real.sqrt (n N) *
        ∑ i : Fin (n N), ∑ j : Fin (N_dim N), v N i * A N ω i j * u N j), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  let V N := (√(n N)) ^ 2 * (n N : ℝ)⁻¹
  let L N := max M 0 * (|√(n N)| ^ (2 + 2 * α) * (n N : ℝ) ^ (-(1 + α))) *
    (vecLpSum (2 + 2 * α) (v N) * vecLpSum (2 + 2 * α) (u N))
  have hVt : Tendsto V atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := tendsto_const_nhds.congr' (hn.mono fun N h ↦
    by have hp : (0 : ℝ) < n N := Nat.cast_pos.mpr h; dsimp [V]; rw [sq_sqrt hp.le,
         mul_inv_cancel₀ hp.ne'])
  have hLt : Tendsto L atTop (𝓝 0) := (by simpa using hlyap.const_mul (max M 0) : Tendsto (fun N ↦
    max M 0 * (vecLpSum (2 + 2 * α) (v N) * vecLpSum (2 + 2 * α) (u N))) atTop (𝓝 0)).congr'
    (hn.mono fun N h ↦ by
      have hp : (0 : ℝ) < n N := Nat.cast_pos.mpr h
      dsimp [L]; rw [abs_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul hp.le,
        show (1 / 2 : ℝ) * (2 + 2 * α) = 1 + α by ring, ← rpow_add hp, add_neg_cancel, rpow_zero,
        mul_one])
  tendsto_prob_of_lyap (α := α) (fun _ ↦ by positivity) hVt hLt fun N t {ε} ↦
    bilinear_charFun_bound hα (hA N) (hu N) (hv N) (√(n N)) t

/-- Genuine product-Rademacher counterexample to un-delocalized Gaussianity of
$\sqrt{n}\,\mathbf{v}^*\mathbf{A}\mathbf{u}$ at `u N = v N = Pi.single 0 1`. -/
theorem not_tendsto_probabilityMeasure_sqrt_mul_bilinear_rademacher_e0 (α : ℝ) :
    let P : (N : ℕ) → Measure (Fin (N + 1) × Fin (N + 1) → ℝ) :=
      fun _ ↦ Measure.pi (fun _ ↦ rademacherMeasure)
    let u : (N : ℕ) → Fin (N + 1) → ℝ := fun _ ↦ Pi.single 0 1
    let v : (N : ℕ) → Fin (N + 1) → ℝ := fun _ ↦ Pi.single 0 1
    let A : (N : ℕ) → (Fin (N + 1) × Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      fun N ω i j ↦ (Real.sqrt (N + 1 : ℕ))⁻¹ * ω (i, j)
    (∀ N, IsIndependentMeasurementMatrix (P N) α 1 (A N)) ∧
    (∀ N, vecL2Norm (u N) = 1 ∧ vecL2Norm (v N) = 1) ∧
    ¬ Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun ω ↦ Real.sqrt (N + 1 : ℕ) *
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v N i * A N ω i j * u N j), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  intro P u v A
  have h1 (N) : vecL2Norm (Pi.single (0 : Fin (N + 1)) (1 : ℝ)) = 1 := by
    rw [vecL2Norm_def, Finset.sum_eq_single 0] <;> simp +contextual [Pi.single_eq_of_ne]
  refine ⟨fun N ↦ isIndependentMeasurementMatrix_rademacher (Nat.succ_pos N) α,
    fun N ↦ ⟨h1 N, h1 N⟩, fun ht ↦ ?_⟩
  have hform (N : ℕ) (ω) : √(N + 1 : ℕ) *
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v N i * A N ω i j * u N j = ω (0, 0) := by
    rw [Finset.sum_eq_single 0 _ (by simp)]
    · rw [Finset.sum_eq_single 0 _ (by simp)]
      · dsimp [u, v, A]; simp only [Pi.single_eq_same, one_mul, mul_one]
        rw [← mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr (by positivity)).ne', one_mul]
      · intro j _ hj; dsimp [u]; rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by
        dsimp [v]; rw [Pi.single_eq_of_ne hi, zero_mul, zero_mul]
  have hconst : (fun N ↦ (⟨(P N).map (fun ω ↦ √(N + 1 : ℕ) * ∑ i : Fin (N + 1),
      ∑ j : Fin (N + 1), v N i * A N ω i j * u N j), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun _ ↦ ⟨rademacherMeasure, inferInstance⟩ := funext fun N ↦ Subtype.ext <| by
    change (P N).map _ = _; simp_rw [hform N]
    exact (measurePreserving_eval (fun _ : Fin (N + 1) × Fin (N + 1) ↦ rademacherMeasure)
      (0, 0)).map_eq
  rw [hconst] at ht
  have heq : rademacherMeasure = gaussianReal 0 1 :=
    (congr_arg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht tendsto_const_nhds)).symm
  have hchar := congr_fun (congr_arg charFun heq) (π / 2)
  rw [charFun_rademacherMeasure, cos_pi_div_two, Complex.ofReal_zero, charFun_gaussianReal] at hchar
  exact Complex.exp_ne_zero _ hchar.symm

/-- Exact second moment $\mathbb{E}[(\mathbf{v}^*\mathbf{A}\mathbf{u})^2] = n^{-1}$ for unit
vectors `vecL2Norm u = 1` and `vecL2Norm v = 1` under `IsIndependentEntriesMatrix`
(`Section~\ref{definitionA}`). -/
theorem integral_sq_bilinear_eq_inv_n
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N : ℕ} {A : Ω → Matrix (Fin n) (Fin N) ℝ} (hA : IsIndependentEntriesMatrix P A)
    {u : Fin N → ℝ} {v : Fin n → ℝ} (hu : vecL2Norm u = 1) (hv : vecL2Norm v = 1) :
    ∫ ω, (∑ i : Fin n, ∑ j : Fin N, v i * A ω i j * u j) ^ 2 ∂P = (n : ℝ)⁻¹ := by
  let w (p : Fin n × Fin N) : ℝ := v p.1 * u p.2
  let X (p : Fin n × Fin N) (ω : Ω) : ℝ := w p * A ω p.1 p.2
  have hXi : iIndepFun X P :=
    hA.2.2.1.comp (fun p x ↦ w p * x) (fun _ ↦ by fun_prop)
  have hX0 (p : Fin n × Fin N) : ∫ ω, X p ω ∂P = 0 := by
    rw [integral_const_mul, hA.2.2.2.1 p.1 p.2, mul_zero]
  have hXL2 (p : Fin n × Fin N) : MemLp (X p) 2 P :=
    ((memLp_two_iff_integrable_sq (hA.1 p.1 p.2).aestronglyMeasurable).mpr
      (hA.2.1 p.1 p.2)).const_mul (w p)
  have hrew : (fun ω ↦ (∑ i : Fin n, ∑ j : Fin N, v i * A ω i j * u j) ^ 2) =
      fun ω ↦ (∑ p : Fin n × Fin N, X p ω) ^ 2 := by
    ext ω
    rw [← one_mul (∑ i : Fin n, ∑ j : Fin N, v i * A ω i j * u j), bilinear_sum_eq]
    simp [X, w]
  have hterm (p : Fin n × Fin N) :
      ∫ ω, (X p ω) ^ 2 ∂P = (n : ℝ)⁻¹ * (1 * v p.1 * u p.2) ^ 2 := by
    dsimp [X, w]
    simp_rw [mul_pow, integral_const_mul, hA.2.2.2.2 p.1 p.2]
    ring
  rw [hrew, integral_sq_sum_eq hXi hX0 hXL2]
  simp_rw [hterm, ← Finset.mul_sum, sum_prod_sq_eq, ← sq_vecL2Norm, hv, hu]
  ring

/-- Weak convergence of $\mathbf{v}(N)^*\mathbf{A}(N)\mathbf{u}(N)$ to `gaussianReal 0 0` for
unit vectors `u N`, `v N` (`n N → ∞`) under `IsIndependentEntriesMatrix`
(`Section~\ref{definitionA}`). -/
theorem tendsto_probabilityMeasure_bilinear_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentEntriesMatrix (P N) (A N))
    (u : (N : ℕ) → Fin (N_dim N) → ℝ) (v : (N : ℕ) → Fin (n N) → ℝ)
    (hu : ∀ N, vecL2Norm (u N) = 1) (hv : ∀ N, vecL2Norm (v N) = 1) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun ω ↦
        ∑ i : Fin (n N), ∑ j : Fin (N_dim N), v N i * A N ω i j * u N j), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 0, inferInstance⟩) := by
  let S (N : ℕ) (ω : Ω N) : ℝ :=
    ∑ i : Fin (n N), ∑ j : Fin (N_dim N), v N i * A N ω i j * u N j
  let μ_map (N : ℕ) : ProbabilityMeasure ℝ := ⟨(P N).map (S N), inferInstance⟩
  let gauss0 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 0, inferInstance⟩
  change Tendsto μ_map atTop (𝓝 gauss0)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ ?_
  have hS_rew (N : ℕ) : S N = fun ω ↦
      ∑ p : Fin (n N) × Fin (N_dim N), (v N p.1 * u N p.2) * A N ω p.1 p.2 := by
    ext ω
    rw [← one_mul (S N ω)]
    simpa [S, one_mul] using bilinear_sum_eq 1 (v N) (u N) (A N ω)
  have hS_L2 (N : ℕ) : MemLp (S N) 2 (P N) := by
    rw [hS_rew N]
    exact memLp_finsetSum Finset.univ fun p _ ↦
      ((memLp_two_iff_integrable_sq ((hA N).1 p.1 p.2).aestronglyMeasurable).mpr
        ((hA N).2.1 p.1 p.2)).const_mul _
  have hS_aem (N : ℕ) : AEMeasurable (S N) (P N) := (hS_L2 N).aestronglyMeasurable.aemeasurable
  have hS_sq_int (N : ℕ) : Integrable (fun ω ↦ (S N ω) ^ 2) (P N) := (hS_L2 N).integrable_sq
  have hS_sq_eq (N : ℕ) : ∫ ω, (S N ω) ^ 2 ∂(P N) = (n N : ℝ)⁻¹ :=
    integral_sq_bilinear_eq_inv_n (hA N) (hu N) (hv N)
  have hgauss_int : ∫ x : ℝ, φ x ∂(gauss0 : Measure ℝ) = φ 0 := by
    rw [show (gauss0 : Measure ℝ) = gaussianReal 0 0 from rfl, gaussianReal_zero_var,
      integral_dirac]
  have hmap_int (N : ℕ) :
      ∫ x : ℝ, φ x ∂(μ_map N : Measure ℝ) = ∫ ω, φ (S N ω) ∂(P N) := by
    rw [show (μ_map N : Measure ℝ) = (P N).map (S N) from rfl]
    exact integral_map (hS_aem N) φ.continuous.measurable.aestronglyMeasurable
  simp_rw [hgauss_int, hmap_int]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuous_iff.mp φ.continuous 0 (ε / 2) (by positivity)
  let C : ℝ := 2 * ‖φ‖ / δ ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hlim_inv : Tendsto (fun N ↦ C * (n N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul C
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_inv).2 (ε / 2) (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hφS_int : Integrable (fun ω ↦ φ (S N ω)) (P N) :=
    (integrable_const ‖φ‖).mono'
      (φ.continuous.measurable.comp_aemeasurable (hS_aem N)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using φ.norm_coe_le_norm _)
  have hdom_int : Integrable (fun ω ↦ ε / 2 + C * (S N ω) ^ 2) (P N) :=
    (integrable_const _).add ((hS_sq_int N).const_mul C)
  have hpt (ω : Ω N) : |φ (S N ω) - φ 0| ≤ ε / 2 + C * (S N ω) ^ 2 := by
    by_cases hlt : |S N ω| < δ
    · have hφ_lt := hδ_lt (S N ω) (by simpa [Real.dist_eq] using hlt)
      rw [Real.dist_eq] at hφ_lt
      have hnn : 0 ≤ C * (S N ω) ^ 2 := mul_nonneg hC_nn (sq_nonneg _)
      linarith
    · have hge : δ ≤ |S N ω| := not_lt.mp hlt
      have hsq : δ ^ 2 ≤ (S N ω) ^ 2 :=
        ((sq_le_sq₀ hδ.le (abs_nonneg _)).mpr hge).trans_eq (sq_abs _)
      have hbd : |φ (S N ω) - φ 0| ≤ 2 * ‖φ‖ := by
        have h1 : |φ (S N ω)| ≤ ‖φ‖ := by
          simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm (S N ω)
        have h2 : |φ 0| ≤ ‖φ‖ := by
          simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm 0
        exact (abs_sub _ _).trans (by linarith)
      have h2φ_le : 2 * ‖φ‖ ≤ C * (S N ω) ^ 2 := by
        dsimp only [C]
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
  have hdiff : |∫ ω, φ (S N ω) ∂(P N) - φ 0| ≤ ∫ ω, |φ (S N ω) - φ 0| ∂(P N) := by
    have hc : ∫ _ : Ω N, φ 0 ∂(P N) = φ 0 := by simp [integral_const, probReal_univ]
    conv_lhs => rw [← hc, ← integral_sub hφS_int (integrable_const (φ 0))]
    exact abs_integral_le_integral_abs
  have hint_mono : ∫ ω, |φ (S N ω) - φ 0| ∂(P N) ≤ ε / 2 + C * (n N : ℝ)⁻¹ := by
    have h1 := integral_mono (hφS_int.sub (integrable_const _)).norm hdom_int hpt
    have h2 : ∫ ω, (ε / 2 + C * (S N ω) ^ 2) ∂(P N) = ε / 2 + C * (n N : ℝ)⁻¹ := by
      rw [integral_add (integrable_const _) ((hS_sq_int N).const_mul C),
        integral_const, probReal_univ, one_smul, integral_const_mul, hS_sq_eq N]
    exact h1.trans_eq h2
  have hCn : C * (n N : ℝ)⁻¹ < ε / 2 := hN₀ N hN
  rw [Real.dist_eq]
  linarith

private lemma bilinear_4th_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} (hn1 : 1 ≤ n) {α M : ℝ} (hα : 1 < α)
    {A : Ω → Matrix (Fin n) (Fin N) ℝ} (hA : IsIndependentMeasurementMatrix P α M A)
    (v : Fin n → ℝ) (u : Fin N → ℝ) :
    let S ω := (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin N, v i * A ω i j * u j
    Integrable (fun ω ↦ |S ω| ^ (4 : ℝ)) P ∧ ∫ ω, |S ω| ^ (4 : ℝ) ∂P ≤ rosenthalMaxConst 4 *
      ((1 + max M 0) * (vecInner v v * vecInner u u) ^ 2 * ((n : ℝ) / (N : ℝ)) ^ (-2 : ℝ)) *
        (n : ℝ) ^ (-2 : ℝ) := by
  intro S; have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let w (p : Fin n × Fin N) := (n : ℝ)⁻¹ * v p.1 * u p.2
  rcases scaled_entry_sum_props (by norm_num) (by linarith : (4 : ℝ) ≤ 2 + 2 * α) hA id
      Function.injective_id w with ⟨hXi, hXLp, _, hX0, hVsum, _⟩
  have hSrew : S = fun ω ↦ ∑ p : Fin n × Fin N, w p * A ω (id p).1 (id p).2 := by
    ext; exact bilinear_sum_eq ..
  refine ⟨integrable_rpow_of_memLp (by norm_num)
      (hSrew ▸ memLp_finsetSum Finset.univ fun p _ ↦ hXLp p), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNn
  · rw [show (fun ω ↦ |S ω| ^ (4 : ℝ)) = fun _ ↦ 0 by
      ext ω; simp [S, zero_rpow (by norm_num : (4 : ℝ) ≠ 0)], integral_zero]
    have := rosenthalMaxConst_nonneg (by norm_num : (2 : ℝ) ≤ 4)
    have := le_max_right M 0; positivity
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNn
  have hrat : 0 < (n : ℝ) / (N : ℝ) := div_pos hnp hNp
  have hA4 (i j) : ∫ ω, |A ω i j| ^ (4 : ℝ) ∂P ≤ (1 + max M 0) * (n : ℝ) ^ (-2 : ℝ) := by
    have h4i := integrable_rpow_of_memLp (by norm_num)
      (memLp_entry (by norm_num) (by linarith : (4 : ℝ) ≤ 2 + 2 * α) hA i j)
    have hpt (ω) : |A ω i j| ^ (4 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) + (n : ℝ) ^ (α - 1) * |A ω i j| ^ (2 +
        2 * α) := by
      have hr := rpow_le_1_add (x := √n * A ω i j) (by norm_num)
        (by linarith : (4 : ℝ) ≤ 2 + 2 * α)
      simp_rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_rpow (sqrt_nonneg _) (abs_nonneg _),
        sqrt_eq_rpow, ← rpow_mul hnp.le, one_div_mul_eq_div, show (4 : ℝ) / 2 = 2 by norm_num,
        show (2 + 2 * α) / 2 = 1 + α by ring] at hr
      refine ((mul_le_mul_of_nonneg_left hr (rpow_nonneg hnp.le (-2))).trans_eq ?_).trans'
        (by rw [← mul_assoc, ← rpow_add hnp, neg_add_cancel, rpow_zero, one_mul])
      rw [mul_add, mul_one, ← mul_assoc, ← rpow_add hnp]; ring_nf
    refine (integral_mono h4i ((integrable_const _).add ((hA.2.2.2.2 i j).1.const_mul _))
      hpt).trans ?_
    dsimp only [Pi.add_apply]; rw [integral_add (integrable_const _)
      ((hA.2.2.2.2 i j).1.const_mul _), integral_const, probReal_univ, one_smul]
    rw [integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left ((hA.2.2.2.2 i j).2.trans (mul_le_mul_of_nonneg_right
      (le_max_left M 0) (by positivity))) (rpow_nonneg hnp.le (α - 1))
    rw [mul_left_comm _ (max M 0), ← rpow_add hnp, show α - 1 + -(1 + α) = -2 by ring] at hm
    linarith
  have h_eq : (1 + max M 0) * (n : ℝ) ^ (-6 : ℝ) * ((∑ i, v i ^ 2) ^ 2 * (∑ j, u j ^ 2) ^ 2) =
      (1 + max M 0) * (vecInner v v * vecInner u u) ^ 2 * ((n : ℝ) / (N : ℝ)) ^ (-2 : ℝ) *
        (n : ℝ) ^ (-2 : ℝ) := by
    simp only [vecInner_def, ← sq, show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hnp.le, rpow_neg hrat.le, rpow_natCast]
    field_simp [hnp.ne', hNp.ne']
  have hVle : (∑ p : Fin n × Fin N, ∫ ω, (w p * A ω p.1 p.2) ^ 2 ∂P) ^ ((4 : ℝ) / 2) ≤
      (1 + max M 0) * (n : ℝ) ^ (-6 : ℝ) * ((∑ i, v i ^ 2) ^ 2 * (∑ j, u j ^ 2) ^ 2) := by
    rw [show (∑ p : Fin n × Fin N, ∫ ω, (w p * A ω p.1 p.2) ^ 2 ∂P) = ∑ p : Fin n × Fin N, ∫ ω,
        (w p * A ω (id p).1 (id p).2) ^ 2 ∂P from rfl, hVsum, sum_prod_sq_eq,
      show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have hV2 : ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ ^ 2 * ((∑ i, v i ^ 2) * ∑ j, u j ^ 2))) ^ 2 =
        (n : ℝ) ^ (-6 : ℝ) * ((∑ i, v i ^ 2) ^ 2 * (∑ j, u j ^ 2) ^ 2) := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, rpow_neg hnp.le, rpow_natCast]; ring
    rw [hV2, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [le_max_right M 0])
  have h4le : ∑ p : Fin n × Fin N, ∫ ω, |w p * A ω p.1 p.2| ^ (4 : ℝ) ∂P ≤
      (1 + max M 0) * (n : ℝ) ^ (-6 : ℝ) * ((∑ i, v i ^ 2) ^ 2 * (∑ j, u j ^ 2) ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hsum4 {m : ℕ} (z : Fin m → ℝ) : ∑ k, (z k) ^ 4 ≤ (∑ k, (z k) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ by
        rw [Finset.mul_sum]; exact (Finset.single_le_sum (f := fun l ↦ (z k) ^ 2 * (z l) ^ 2)
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)).trans_eq'
          (by ring)
    have hterm (i j) : ∫ ω, |w (i, j) * A ω i j| ^ (4 : ℝ) ∂P ≤
        (1 + max M 0) * (n : ℝ) ^ (-6 : ℝ) * ((v i) ^ 4 * (u j) ^ 4) := by
      rw [show (fun ω ↦ |w (i, j) * A ω i j| ^ (4 : ℝ)) = fun ω ↦ ((n : ℝ) ^ (-4 : ℝ) *
          (v i) ^ 4 * (u j) ^ 4) * |A ω i j| ^ (4 : ℝ) by ext; dsimp [w]; rw [show (4 : ℝ) =
            ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast, Even.pow_abs (by decide),
            Even.pow_abs (by decide), rpow_neg hnp.le, rpow_natCast, mul_pow, mul_pow, mul_pow,
            inv_pow], integral_const_mul]
      have h4nn : 0 ≤ (n : ℝ) ^ (-4 : ℝ) * (v i) ^ 4 * (u j) ^ 4 :=
        mul_nonneg (mul_nonneg (by positivity) (Even.pow_nonneg (by decide : Even 4) _))
          (Even.pow_nonneg (by decide : Even 4) _)
      refine (mul_le_mul_of_nonneg_left (hA4 i j) h4nn).trans_eq ?_
      rw [show (n : ℝ) ^ (-4 : ℝ) * v i ^ 4 * u j ^ 4 * ((1 + max M 0) * (n : ℝ) ^ (-2 : ℝ)) =
        (1 + max M 0) * ((n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) * (v i ^ 4 * u j ^ 4) by ring,
        ← rpow_add hnp]; norm_num
    refine ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq
      (by simp_rw [← Finset.mul_sum, ← Finset.sum_mul])).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hsum4 v) (hsum4 u) (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (by decide) _)
      (sq_nonneg _)) (mul_nonneg (by linarith [le_max_right M 0]) (by positivity)))
  rw [hSrew]; refine (integral_rpow_sum_rosenthal (by norm_num : (2 : ℝ) ≤ 4) hXi hX0 hXLp).trans
    ?_
  exact (mul_le_mul_of_nonneg_left ((max_le hVle h4le).trans_eq h_eq)
    (rosenthalMaxConst_nonneg (by norm_num))).trans_eq (mul_assoc _ _ _).symm

private lemma ae_tendsto_zero_of_L4_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℝ} {n : ℕ → ℕ} {c₀ K : ℝ} (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hS_int : ∀ N, Integrable (fun ω ↦ |S N ω| ^ (4 : ℝ)) P)
    (hS_4 : ∀ᶠ N : ℕ in atTop, ∫ ω, |S N ω| ^ (4 : ℝ) ∂P ≤ K * (n N : ℝ) ^ (-2 : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 0) := by
  have hsum_n : Summable (fun N : ℕ ↦ (n N : ℝ) ^ (-2 : ℝ)) := by
    refine (((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left
      (c₀ ^ (-2 : ℝ)))).of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ ?_)
    filter_upwards [hn_lin, eventually_ge_atTop 1] with N hNn hN1
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; rw [Real.norm_of_nonneg (by positivity)]
    exact (rpow_le_rpow_of_nonpos (mul_pos hc₀ hNp) hNn (by norm_num)).trans_eq
      (mul_rpow hc₀.le hNp.le)
  have hsum_int : Summable (fun N ↦ ∫ ω, |S N ω| ^ (4 : ℝ) ∂P) :=
    (hsum_n.mul_left K).of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ hS_4.mono fun _ h ↦ by
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)])
  have hlin : ∫⁻ ω, ∑' N, ENNReal.ofReal (|S N ω| ^ (4 : ℝ)) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun N ↦ (hS_int N).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hstep (N) : ∫⁻ ω, ENNReal.ofReal (|S N ω| ^ (4 : ℝ)) ∂P =
        ENNReal.ofReal (∫ ω, |S N ω| ^ (4 : ℝ) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hS_int N) (.of_forall fun _ ↦ by positivity)).symm
    simp_rw [hstep]; exact hsum_int.tsum_ofReal_lt_top.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun N ↦
    (hS_int N).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlin] with ω hfin
  have hsum_ω : Summable (fun N ↦ |S N ω| ^ (4 : ℝ)) := by
    have hcoe : (∑' N, ((Real.toNNReal (|S N ω| ^ (4 : ℝ)) : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := hfin.ne
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe).congr fun N ↦
      Real.coe_toNNReal _ (by positivity)
  have hpow := (continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4⁻¹)).continuousAt.tendsto.comp
    hsum_ω.tendsto_atTop_zero
  rw [zero_rpow (by norm_num)] at hpow
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hpow.congr fun N ↦ ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, ← rpow_mul (abs_nonneg _), mul_inv_cancel₀
    (by norm_num), rpow_one]

/-- Almost sure vanishing $n_N^{-1}\mathbf{v}(N)^*\mathbf{A}(N)\mathbf{u}(N) \to 0$ via
Rosenthal's fourth-moment inequality and Borel–Cantelli. -/
theorem ae_tendsto_inv_n_bilinear_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M C_v C_u c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (v : (N : ℕ) → Fin (n N) → ℝ) (u : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hv : ∀ᶠ N in atTop, vecInner (v N) (v N) ≤ C_v)
    (hu : ∀ᶠ N in atTop, vecInner (u N) (u N) ≤ C_u) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∑ j : Fin (N_dim N), v N i * A N ω i j * u N j)
      atTop (𝓝 0) := by
  let S (N : ℕ) (ω : Ω) :=
    (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∑ j : Fin (N_dim N), v N i * A N ω i j * u N j
  let K := rosenthalMaxConst 4 *
    ((1 + max M 0) * (max C_v 0 * max C_u 0) ^ 2 * (ρ / 2) ^ (-2 : ℝ))
  have hn1 : ∀ᶠ N : ℕ in atTop, 1 ≤ n N := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt c₀⁻¹
    filter_upwards [hn_lin, eventually_ge_atTop M₀] with N hNn hNM
    have h1 : 1 < (n N : ℝ) := ((mul_inv_cancel₀ hc₀.ne').symm.trans_lt
      (mul_lt_mul_of_pos_left (hM₀.trans_le (by exact_mod_cast hNM)) hc₀)).trans_le hNn
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (zero_lt_one.trans h1))
  refine ae_tendsto_zero_of_L4_summable (S := S) (K := K) hc₀ hn_lin (fun N ↦ by
    rcases Nat.eq_zero_or_pos (n N) with hn0 | h
    · simp [S, hn0]
    · exact (bilinear_4th_moment_le h hα (hA N) (v N) (u N)).1) ?_
  filter_upwards [hn1, hv, hu, (tendsto_order.mp hratio).1 (ρ / 2) (half_lt_self hρ)]
    with N hN1 hvN huN hrat
  have hsq : (vecInner (v N) (v N) * vecInner (u N) (u N)) ^ 2 ≤ (max C_v 0 * max C_u 0) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (vecInner_self_nonneg _) (vecInner_self_nonneg _))
      (mul_le_mul (hvN.trans (le_max_left _ _)) (huN.trans (le_max_left _ _))
        (vecInner_self_nonneg _) (le_max_right _ _)) 2
  have hri : ((n N : ℝ) / (N_dim N : ℝ)) ^ (-2 : ℝ) ≤ (ρ / 2) ^ (-2 : ℝ) := by
    rw [rpow_neg (half_pos hρ).le, rpow_neg ((half_pos hρ).trans hrat).le]
    exact inv_anti₀ (rpow_pos_of_pos (half_pos hρ) _) (rpow_le_rpow (half_pos hρ).le hrat.le
      (by norm_num))
  exact (bilinear_4th_moment_le hN1 hα (hA N) (v N) (u N)).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsq
      (by linarith [le_max_right M 0])) hri (by positivity) (by positivity))
      (rosenthalMaxConst_nonneg (by norm_num))) (by positivity))

/-- Almost sure vanishing $\langle \mathbf{v}(N), \mathbf{A}(N)\mathbf{u}(N) \rangle \to 0$ when
$\langle \mathbf{v}(N), \mathbf{v}(N) \rangle$ and $\langle \mathbf{u}(N), \mathbf{u}(N) \rangle$
are eventually bounded. -/
theorem ae_tendsto_vecInner_mulVec_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M C_v C_u c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (v : (N : ℕ) → Fin (n N) → ℝ) (u : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hv : ∀ᶠ N in atTop, vecInner (v N) (v N) ≤ C_v)
    (hu : ∀ᶠ N in atTop, vecInner (u N) (u N) ≤ C_u) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecInner (v N) ((A N ω).mulVec (u N))) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_inv_n_bilinear_zero hρ hα hc₀ hn_lin hratio A hA v u hv hu] with ω hω
  refine hω.congr fun N ↦ ?_
  simp only [vecInner_def, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Almost sure vanishing $\langle \mathbf{h}(N), \mathbf{A}(N)^{\mathsf{T}}\mathbf{m}(N) \rangle
\to 0$ when $\langle \mathbf{m}(N), \mathbf{m}(N) \rangle$ and
$\langle \mathbf{h}(N), \mathbf{h}(N) \rangle$ are eventually bounded. -/
theorem ae_tendsto_vecInner_transpose_mulVec_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M C_m C_h c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (m : (N : ℕ) → Fin (n N) → ℝ) (h : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hm : ∀ᶠ N in atTop, vecInner (m N) (m N) ≤ C_m)
    (hh : ∀ᶠ N in atTop, vecInner (h N) (h N) ≤ C_h) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecInner (h N) ((A N ω)ᵀ.mulVec (m N))) atTop (𝓝 0) := by
  have hn_pos : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < (n N : ℝ) := by
    filter_upwards [hn_lin, eventually_ge_atTop 1] with N hNn hNM
    have hN1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNM
    exact (mul_pos hc₀ hN1).trans_le hNn
  filter_upwards [ae_tendsto_inv_n_bilinear_zero hρ hα hc₀ hn_lin hratio A hA m h hm hh] with ω hω
  refine (by simpa using hratio.mul hω : Tendsto (fun N ↦ ((n N : ℝ) / (N_dim N : ℝ)) *
      ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∑ j : Fin (N_dim N), m N i * A N ω i j * h N j))
      atTop (𝓝 0)).congr' ?_
  filter_upwards [hn_pos] with N hnN
  have hcancel : ((n N : ℝ) / (N_dim N : ℝ)) *
      ((n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∑ j : Fin (N_dim N), m N i * A N ω i j * h N j) =
      (N_dim N : ℝ)⁻¹ * ∑ i : Fin (n N), ∑ j : Fin (N_dim N), m N i * A N ω i j * h N j := by
    field_simp [hnN.ne']
  rw [hcancel, vecInner_def]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Papers.arxiv_2305_08754

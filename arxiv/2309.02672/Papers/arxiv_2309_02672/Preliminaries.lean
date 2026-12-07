module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.CompProd

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Preliminaries: Differential Privacy, Rényi Divergence, Sensitivity, and Clipping

This module formalizes the foundational definitions and preliminary results from Section 2 of
arXiv:2309.02672v2 under standard Lean axioms, together with the multivariate Gaussian Rényi
differential privacy reduction to the sensitivity set from the opening of Section 3 and the
coordinate-wise $\ell_\infty$ clipping operator from Appendix I:

1. **Adjacent datasets and $(\epsilon, \delta)$-differential privacy**: dataset adjacency
   $D \sim D'$ by single-element insertion (`IsAdjacentDataset`), approximate
   $(\epsilon, \delta)$-differential privacy (`IsApproxDP`), parameter monotonicity, constant
   mechanisms, and post-processing invariance under measurable maps.
2. **$\alpha$-Rényi divergence and $(\alpha, \epsilon(\alpha))$-Rényi differential privacy**:
   measure-theoretic $(\alpha, \epsilon)$-Rényi differential privacy (`IsRenyiDP`) via
   `InformationTheory.renyiDiv` with order/budget monotonicity and post-processing under measurable
   maps and Markov kernels.
3. **Advanced composition via RDP and conversion to $(\tilde{\epsilon}, \tilde{\delta})$-DP**:
   two-step independent product composition (`IsRenyiDP.prod`), $T$-fold product composition
   (`IsRenyiDP.pi_sum`, `IsRenyiDP.pi`), two-step adaptive Markov-kernel composition
   (`IsRenyiDP.compProd`), density-level $T$-fold conditional moment bounds, single-mechanism
   conversion from $(\alpha, \epsilon)$-RDP to $(\epsilon - \log \delta / (\alpha - 1), \delta)$-DP
   (`IsRenyiDP.isApproxDP`), and $T$-fold composed RDP-to-DP conversion
   (`isApproxDP_pi_of_isRenyiDP`).
4. **Sensitivity set and Gaussian mechanisms**: the sensitivity set
   $\mathsf{S} = \{\mathcal{F}(D) - \mathcal{F}(D') : D \sim D'\}$ (`sensitivitySet`), symmetry
   under negation, translation reduction of equal-covariance multivariate Gaussian Rényi
   divergence to the sensitivity set (`isRenyiDP_multivariateGaussian_iff`), and the
   $(\alpha, \alpha c_2^2/(2\sigma^2))$ Rényi differential privacy guarantee of the isotropic
   Gaussian mechanism on $\ell_2$-bounded sensitivity sets
   (`isRenyiDP_isotropicGaussian_of_norm_sensitivitySet_le`).
5. **Metric-projection clipping, $\ell_2$ clipping, and $\ell_\infty$ clipping**: the metric
   projection set $\mathcal{CP}(v, \mathsf{S}, \rho) = \arg\inf_{s \in \mathsf{S}} \rho(v, s)$
   (`clippingSet`), classic $\ell_2$-norm clipping $v \mapsto \min(1, c_2 / \|v\|_2) v$ (`l2Clip`)
   with exact metric projection onto the closed $\ell_2$-ball
   (`l2Clip_mem_clippingSet_closedBall`, `clippingSet_closedBall_eq_singleton_l2Clip`) and bounded
   empirical-sum sensitivity (`norm_sensitivitySet_sum_l2Clip_le`), and coordinate-wise
   $\ell_\infty$-norm clipping (`linfClip`).

## Main declarations

* `Papers.arxiv_2309_02672.IsAdjacentDataset`, `Papers.arxiv_2309_02672.IsApproxDP`
* `Papers.arxiv_2309_02672.IsRenyiDP`
* `Papers.arxiv_2309_02672.IsRenyiDP.prod`, `Papers.arxiv_2309_02672.IsRenyiDP.pi`,
  `Papers.arxiv_2309_02672.IsRenyiDP.compProd`
* `Papers.arxiv_2309_02672.measureReal_le_exp_sub_div_mul_add_of_renyiDiv_le`,
  `Papers.arxiv_2309_02672.IsRenyiDP.isApproxDP`,
  `Papers.arxiv_2309_02672.isApproxDP_pi_of_isRenyiDP`
* `Papers.arxiv_2309_02672.sensitivitySet`,
  `Papers.arxiv_2309_02672.isRenyiDP_multivariateGaussian_iff`,
  `Papers.arxiv_2309_02672.isRenyiDP_isotropicGaussian_of_norm_sensitivitySet_le`
* `Papers.arxiv_2309_02672.clippingSet`, `Papers.arxiv_2309_02672.l2Clip`,
  `Papers.arxiv_2309_02672.l2Clip_mem_clippingSet_closedBall`,
  `Papers.arxiv_2309_02672.clippingSet_closedBall_eq_singleton_l2Clip`,
  `Papers.arxiv_2309_02672.linfClip`

## Source correspondence

* Section 2 in `main2-preliminary.tex`:
  - Definition 2.1 (`\label{def:DP}`, lines 6–13): `IsAdjacentDataset`, `IsApproxDP`.
  - Definition 2.2 (`\label{def: RenyiDP}`, lines 15–24): `IsRenyiDP`.
  - Lemma 2.3 (`\label{lemma: composition-RDP}`, lines 29–35):
    `IsRenyiDP.prod`, `IsRenyiDP.pi_sum`, `IsRenyiDP.pi`, `IsRenyiDP.compProd`,
    `measureReal_le_exp_sub_div_mul_add_of_renyiDiv_le`, `IsRenyiDP.isApproxDP`,
    `isApproxDP_pi_of_isRenyiDP`.
  - Definition 2.4 (`\label{def: sensitivity set}`, lines 39–46):
    `sensitivitySet`, `isRenyiDP_isotropicGaussian_of_norm_sensitivitySet_le`.
  - Definition 2.5 (Clipping, lines 48–54) and DP-SGD clipped sum (lines 65–80):
    `clippingSet`, `l2Clip`, `l2Clip_mem_clippingSet_closedBall`,
    `clippingSet_closedBall_eq_singleton_l2Clip`, `norm_sensitivitySet_sum_l2Clip_le`,
    `isRenyiDP_isotropicGaussian_sum_l2Clip`.
* Section 3 (`\label{sec: optimal noise}`, lines 120–146) in
  `main3-geometry.tex`:
  - `renyiDiv_multivariateGaussian_sub_zero`, `isRenyiDP_multivariateGaussian_iff`.
* Appendix I (`\label{app: hybrid+twice sampling}`, line 33)
  in `appen3_exp.tex`:
  - `linfClip`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2309_02672

/-! ### 1. Adjacent datasets and $(\epsilon, \delta)$-differential privacy -/

section DifferentialPrivacy

/-- Two finite datasets `D, D' : Finset X` are **adjacent** ($D \sim D'$) if one is obtained from
the other by inserting a single additional datapoint $x \notin D'$ or $x \notin D$. -/
def IsAdjacentDataset {X : Type*} (D D' : Finset X) : Prop :=
  let _ : DecidableEq X := Classical.decEq X
  (∃ x ∉ D', D = insert x D') ∨ (∃ x ∉ D, D' = insert x D)
/-- Definitional unfolding of `IsAdjacentDataset`. -/
theorem isAdjacentDataset_def {X : Type*} [DecidableEq X] (D D' : Finset X) :
    IsAdjacentDataset D D' = ((∃ x ∉ D', D = insert x D') ∨ (∃ x ∉ D, D' = insert x D)) := by
  have h : Classical.decEq X = ‹DecidableEq X› := Subsingleton.elim _ _
  dsimp only [IsAdjacentDataset]; rw [h]
/-- Characterization of dataset adjacency `IsAdjacentDataset D D'`. -/
@[simp, grind =]
theorem isAdjacentDataset_iff {X : Type*} [DecidableEq X] {D D' : Finset X} :
    IsAdjacentDataset D D' ↔ (∃ x ∉ D', D = insert x D') ∨ (∃ x ∉ D, D' = insert x D) := by
  rw [isAdjacentDataset_def]
/-- Dataset adjacency is symmetric. -/
theorem IsAdjacentDataset.symm {X : Type*} {D D' : Finset X} (h : IsAdjacentDataset D D') :
    IsAdjacentDataset D' D := Or.symm h
/-- Symmetry equivalence for dataset adjacency. -/
theorem isAdjacentDataset_comm {X : Type*} (D D' : Finset X) :
    IsAdjacentDataset D D' ↔ IsAdjacentDataset D' D :=
  ⟨IsAdjacentDataset.symm, IsAdjacentDataset.symm⟩
/-- Inserting an element `x ∉ D` produces a dataset adjacent to `D` on the left. -/
theorem isAdjacentDataset_insert_of_notMem {X : Type*} [DecidableEq X] {D : Finset X} {x : X}
    (hx : x ∉ D) : IsAdjacentDataset (insert x D) D :=
  isAdjacentDataset_iff.mpr (Or.inl ⟨x, hx, rfl⟩)
/-- Inserting an element `x ∉ D` produces a dataset adjacent to `D` on the right. -/
theorem isAdjacentDataset_right_insert_of_notMem {X : Type*} [DecidableEq X] {D : Finset X} {x : X}
    (hx : x ∉ D) : IsAdjacentDataset D (insert x D) := (isAdjacentDataset_insert_of_notMem hx).symm
/-- Adjacent datasets differ in cardinality by exactly $1$. -/
theorem IsAdjacentDataset.card_eq_add_one_or {X : Type*} {D D' : Finset X}
    (h : IsAdjacentDataset D D') : D.card = D'.card + 1 ∨ D'.card = D.card + 1 := by
  classical
  rw [isAdjacentDataset_iff] at h; rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl (Finset.card_insert_of_notMem hx)
  · exact Or.inr (Finset.card_insert_of_notMem hx)
/-- Adjacent datasets are distinct. -/
theorem IsAdjacentDataset.ne {X : Type*} {D D' : Finset X} (h : IsAdjacentDataset D D') :
    D ≠ D' := by rintro rfl; rcases h.card_eq_add_one_or with hc | hc <;> omega
/-- No dataset is adjacent to itself. -/
@[simp]
theorem not_isAdjacentDataset_self {X : Type*} (D : Finset X) : ¬ IsAdjacentDataset D D :=
  fun h ↦ h.ne rfl
/-- A randomized mechanism `M : Finset X → Measure Ω` satisfies **$(\epsilon, \delta)$-differential
privacy** if for every pair of adjacent datasets $D \sim D'$ and every measurable event
$O \subseteq \Omega$, $(M D)(O) \le e^\epsilon (M D')(O) + \delta$. -/
def IsApproxDP {X Ω : Type*} [MeasurableSpace Ω] (M : Finset X → Measure Ω) (ε δ : ℝ) : Prop :=
  ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' →
    ∀ ⦃O : Set Ω⦄, MeasurableSet O → (M D).real O ≤ Real.exp ε * (M D').real O + δ
/-- Definitional unfolding of `IsApproxDP`. -/
theorem isApproxDP_def {X Ω : Type*} [MeasurableSpace Ω] (M : Finset X → Measure Ω) (ε δ : ℝ) :
    IsApproxDP M ε δ = (∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' →
      ∀ ⦃O : Set Ω⦄, MeasurableSet O → (M D).real O ≤ Real.exp ε * (M D').real O + δ) := by rfl
/-- Characterization of $(\epsilon, \delta)$-differential privacy `IsApproxDP M ε δ`. -/
@[simp, grind =]
theorem isApproxDP_iff {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω} {ε δ : ℝ} :
    IsApproxDP M ε δ ↔ ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' →
      ∀ ⦃O : Set Ω⦄, MeasurableSet O → (M D).real O ≤ Real.exp ε * (M D').real O + δ := by rfl
/-- Pointwise event inequality for an $(\epsilon, \delta)$-differentially private mechanism. -/
theorem IsApproxDP.measureReal_le {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) {D D' : Finset X} (hD : IsAdjacentDataset D D')
    {O : Set Ω} (hO : MeasurableSet O) :
    (M D).real O ≤ Real.exp ε * (M D').real O + δ := hM hD hO
/-- Monotonicity of $(\epsilon, \delta)$-differential privacy in $\epsilon_1 \le \epsilon_2$ and
$\delta_1 \le \delta_2$. -/
theorem IsApproxDP.mono {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hM : IsApproxDP M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsApproxDP M ε₂ δ₂ := fun _ _ hD _ hO ↦
  (hM hD hO).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg) hδ)
/-- A dataset-independent mechanism `fun _ ↦ μ` is $(\epsilon, \delta)$-differentially private for
all $\epsilon \ge 0$ and $\delta \ge 0$. -/
theorem isApproxDP_const {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsApproxDP (fun _ : Finset X ↦ μ) ε δ := by
  intro _ _ _ O _
  calc μ.real O = 1 * μ.real O + 0 := by ring
    _ ≤ Real.exp ε * μ.real O + δ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.one_le_exp hε) measureReal_nonneg) hδ
/-- **Post-processing invariance of $(\epsilon, \delta)$-differential privacy**: pushing an
$(\epsilon, \delta)$-differentially private mechanism forward along a measurable map
$f : \Omega \to \Omega'$ preserves $(\epsilon, \delta)$-differential privacy. -/
theorem IsApproxDP.map {X Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {M : Finset X → Measure Ω} {ε δ : ℝ} (hM : IsApproxDP M ε δ) {f : Ω → Ω'}
    (hf : Measurable f) : IsApproxDP (fun D ↦ (M D).map f) ε δ := by
  intro D D' hD O hO
  rw [map_measureReal_apply hf hO, map_measureReal_apply hf hO]; exact hM hD (hO.preimage hf)

end DifferentialPrivacy

/-! ### 2. $\alpha$-Rényi divergence and $(\alpha, \epsilon(\alpha))$-Rényi differential privacy -/

section RenyiDifferentialPrivacy

/-- Pointwise algebraic identity $q(o) (p(o)/q(o))^\alpha = p(o)^\alpha q(o)^{1-\alpha}$ for
$p(o) \ge 0$ and $q(o) > 0$. -/
theorem mul_div_rpow_eq_rpow_mul_rpow {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (α : ℝ) :
    q * (p / q) ^ α = p ^ α * q ^ (1 - α) := by
  rw [Real.div_rpow hp hq.le, div_eq_mul_inv, ← Real.rpow_neg hq.le]
  calc q * (p ^ α * q ^ (-α)) = p ^ α * (q ^ (-α) * q) := by ring
    _ = p ^ α * q ^ (1 - α) := by rw [← Real.rpow_add_one hq.ne', show -α + 1 = 1 - α by ring]
/-- A randomized mechanism `M : Finset X → Measure Ω` satisfies **$(\alpha, \epsilon)$-Rényi
differential privacy (RDP)** if $\alpha > 1$ and for every pair of adjacent datasets $D \sim D'$,
$D_\alpha(M(D) \Vert M(D')) \le \epsilon$. -/
def IsRenyiDP {X Ω : Type*} [MeasurableSpace Ω] (M : Finset X → Measure Ω) (α ε : ℝ) : Prop :=
  1 < α ∧ ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' →
    InformationTheory.renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε
/-- Definitional unfolding of `IsRenyiDP`. -/
theorem isRenyiDP_def {X Ω : Type*} [MeasurableSpace Ω] (M : Finset X → Measure Ω) (α ε : ℝ) :
    IsRenyiDP M α ε = (1 < α ∧ ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' →
      InformationTheory.renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε) := by rfl
/-- Characterization of $(\alpha, \epsilon)$-Rényi differential privacy `IsRenyiDP M α ε`. -/
@[simp, grind =]
theorem isRenyiDP_iff {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω} {α ε : ℝ} :
    IsRenyiDP M α ε ↔ 1 < α ∧ ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' →
      InformationTheory.renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε := by rfl
/-- An $(\alpha, \epsilon)$-RDP mechanism has supercritical order $\alpha > 1$. -/
theorem IsRenyiDP.one_lt {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    {α ε : ℝ} (hM : IsRenyiDP M α ε) : 1 < α := hM.1
/-- An $(\alpha, \epsilon)$-RDP mechanism has positive order $\alpha > 0$. -/
theorem IsRenyiDP.pos {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    {α ε : ℝ} (hM : IsRenyiDP M α ε) : 0 < α := zero_lt_one.trans hM.1
/-- Pairwise Rényi divergence bound for an $(\alpha, \epsilon)$-RDP mechanism on adjacent
datasets. -/
theorem IsRenyiDP.renyiDiv_le {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    {α ε : ℝ} (hM : IsRenyiDP M α ε) {D D' : Finset X} (hD : IsAdjacentDataset D D') :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε := hM.2 hD
/-- Budget monotonicity of $(\alpha, \epsilon)$-Rényi differential privacy for
$\epsilon_1 \le \epsilon_2$. -/
theorem IsRenyiDP.mono {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    {α ε₁ ε₂ : ℝ} (hM : IsRenyiDP M α ε₁) (hε : ε₁ ≤ ε₂) : IsRenyiDP M α ε₂ :=
  ⟨hM.1, fun _ _ hD ↦ (hM.2 hD).trans (ENNReal.ofReal_le_ofReal hε)⟩
/-- Order monotonicity of Rényi differential privacy: if `M` is $(\alpha_2, \epsilon)$-RDP and
$1 < \alpha_1 \le \alpha_2$, then `M` is $(\alpha_1, \epsilon)$-RDP. -/
theorem IsRenyiDP.mono_order {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    [∀ D, IsProbabilityMeasure (M D)] {α₁ α₂ ε : ℝ} (hM : IsRenyiDP M α₂ ε)
    (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂) : IsRenyiDP M α₁ ε :=
  ⟨hα₁, fun _ _ hD ↦
    (InformationTheory.renyiDiv_mono (ENNReal.ofReal_le_ofReal hα)).trans (hM.2 hD)⟩
/-- A dataset-independent probability mechanism `fun _ ↦ μ` is $(\alpha, \epsilon)$-RDP for all
$\alpha > 1$ and $\epsilon \ge 0$. -/
theorem isRenyiDP_const {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (fun _ : Finset X ↦ μ) α ε := by
  refine ⟨hα, fun _ _ _ ↦ ?_⟩
  rw [InformationTheory.renyiDiv_self, ← ENNReal.ofReal_zero]; exact ENNReal.ofReal_le_ofReal hε
/-- **Post-processing invariance of Rényi differential privacy under measurable maps**: pushing an
$(\alpha, \epsilon)$-RDP mechanism forward along a measurable map $f : \Omega \to \Omega'$
preserves $(\alpha, \epsilon)$-RDP. -/
theorem IsRenyiDP.map {X Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {M : Finset X → Measure Ω} [∀ D, IsProbabilityMeasure (M D)] {α ε : ℝ}
    (hM : IsRenyiDP M α ε) {f : Ω → Ω'} (hf : Measurable f) :
    IsRenyiDP (fun D ↦ (M D).map f) α ε :=
  ⟨hM.1, fun _ _ hD ↦
    (InformationTheory.renyiDiv_map_le (ENNReal.ofReal α) hf).trans (hM.2 hD)⟩
/-- **Randomized post-processing invariance of Rényi differential privacy under Markov kernels**:
composing an $(\alpha, \epsilon)$-RDP mechanism with a dataset-independent Markov kernel
$\kappa : \mathrm{Kernel}\;\Omega\;\Omega'$ preserves $(\alpha, \epsilon)$-RDP. -/
theorem IsRenyiDP.compKernel {X Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {M : Finset X → Measure Ω} [∀ D, IsProbabilityMeasure (M D)] {α ε : ℝ}
    (hM : IsRenyiDP M α ε) (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    IsRenyiDP (fun D ↦ κ ∘ₘ M D) α ε :=
  ⟨hM.1, fun _ _ hD ↦
    (InformationTheory.renyiDiv_comp_right_le (ENNReal.ofReal α) κ).trans (hM.2 hD)⟩

end RenyiDifferentialPrivacy

/-! ### 3. Advanced composition via RDP and conversion to $(\tilde{\epsilon}, \tilde{\delta})$-DP -/

section CompositionAndConversion

/-- Equivalence between a supercritical Rényi divergence bound
$D_\alpha(P \Vert Q) \le \epsilon$ ($\alpha > 1$, $\epsilon \ge 0$) and the exponential Hellinger
moment bound $H_\alpha(P \Vert Q) \le \exp((\alpha - 1)\epsilon)$ for probability measures
$P, Q$. -/
theorem renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε ↔
      InformationTheory.hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.mpr hα
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα.ne' (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  refine ⟨fun hle ↦ ?_, fun hH ↦ ?_⟩
  · have hexp := InformationTheory.exp_mul_renyiDiv (μ := P) (ν := Q) h0 h1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα₀.le] at hexp; rw [← hexp]
    have hmul : (((α - 1 : ℝ) : EReal) *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) P Q : EReal)) ≤
        (((α - 1 : ℝ) : EReal) * (ENNReal.ofReal ε : EReal)) :=
      mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle)
        (EReal.coe_nonneg.mpr hsub.le)
    refine (EReal.exp_monotone hmul).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left hε, ← EReal.coe_mul, EReal.exp_coe]
  · rw [InformationTheory.renyiDiv_ofReal hα₀ hα.ne' P Q]
    have hlog := ENNReal.log_monotone hH
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_pos.mpr hsub).le)
    rw [← EReal.coe_mul, inv_mul_cancel_left₀ hsub.ne'] at hmul
    exact (EReal.toENNReal_le_toENNReal hmul).trans_eq (EReal.real_coe_toENNReal ε)
/-- A finite supercritical Rényi divergence bound $D_\alpha(P \Vert Q) \le \epsilon$ ($\alpha > 1$)
implies absolute continuity $P \ll Q$. -/
theorem absolutelyContinuous_of_renyiDiv_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {α ε : ℝ} (hα : 1 < α)
    (h : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε) : P ≪ Q := by
  by_contra hnot
  have hH := InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hnot (μ := P) (ν := Q)
  have htop : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q = ∞ := by
    rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hH, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα)), EReal.toENNReal_top]
  rw [htop, top_le_iff] at h; exact ENNReal.ofReal_ne_top h
/-- **Two-step independent product composition of Rényi differential privacy**: if `M₁` is
$(\alpha, \epsilon_1)$-RDP ($\epsilon_1 \ge 0$) and `M₂` is $(\alpha, \epsilon_2)$-RDP
($\epsilon_2 \ge 0$), their independent product mechanism `fun D ↦ (M₁ D).prod (M₂ D)` is
$(\alpha, \epsilon_1 + \epsilon_2)$-RDP. -/
theorem IsRenyiDP.prod {X Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {M₁ : Finset X → Measure Ω₁} {M₂ : Finset X → Measure Ω₂}
    [∀ D, IsProbabilityMeasure (M₁ D)] [∀ D, IsProbabilityMeasure (M₂ D)]
    {α ε₁ ε₂ : ℝ} (hM₁ : IsRenyiDP M₁ α ε₁) (hM₂ : IsRenyiDP M₂ α ε₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    IsRenyiDP (fun D ↦ (M₁ D).prod (M₂ D)) α (ε₁ + ε₂) := by
  refine ⟨hM₁.1, fun D D' hD ↦ ?_⟩
  rw [InformationTheory.renyiDiv_prod, ENNReal.ofReal_add hε₁ hε₂]
  exact add_le_add (hM₁.2 hD) (hM₂.2 hD)
/-- **Finite-product composition of Rényi differential privacy with heterogeneous budgets**: for any
finite index type `ι` and family of probability mechanisms `M : ∀ t, Finset X → Measure (Ω t)` such
that each `M t` is $(\alpha, \epsilon_t)$-RDP with $\epsilon_t \ge 0$, the product mechanism
`fun D ↦ Measure.pi (fun t ↦ M t D)` is $(\alpha, \sum_t \epsilon_t)$-RDP. -/
theorem IsRenyiDP.pi_sum {X ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ t, MeasurableSpace (Ω t)] {M : ∀ t, Finset X → Measure (Ω t)}
    [∀ t D, IsProbabilityMeasure (M t D)] {α : ℝ} {ε : ι → ℝ}
    (hα : 1 < α) (hM : ∀ t, IsRenyiDP (M t) α (ε t)) (hε : ∀ t, 0 ≤ ε t) :
    IsRenyiDP (fun D ↦ Measure.pi (fun t ↦ M t D)) α (∑ t, ε t) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα)).ne'
  refine ⟨hα, fun D D' hD ↦ ?_⟩
  rw [InformationTheory.renyiDiv_pi (fun t ↦ M t D) (fun t ↦ M t D') h0,
    ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hε t)]
  exact Finset.sum_le_sum fun t _ ↦ (hM t).2 hD
/-- **$T$-fold product composition of Rényi differential privacy**: for a family of `T` probability
mechanisms `M : Fin T → Finset X → Measure Ω` each satisfying $(\alpha, \epsilon)$-RDP with
$\epsilon \ge 0$, the $T$-fold product mechanism `fun D ↦ Measure.pi (fun t ↦ M t D)` satisfies
$(\alpha, T \epsilon)$-RDP. -/
theorem IsRenyiDP.pi {X Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {M : Fin T → Finset X → Measure Ω} [∀ t D, IsProbabilityMeasure (M t D)]
    {α ε : ℝ} (hα : 1 < α) (hM : ∀ t, IsRenyiDP (M t) α ε) (hε : 0 ≤ ε) :
    IsRenyiDP (fun D ↦ Measure.pi (fun t ↦ M t D)) α ((T : ℝ) * ε) := by
  have hsum : (∑ _ : Fin T, ε) = (T : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]; exact IsRenyiDP.pi_sum hα hM (fun _ ↦ hε)
/-- **Adaptive composition inequality for Rényi divergence of composition-products**: for
probability measures `P, Q : Measure Ω₁` and Markov kernels `κ, η : Kernel Ω₁ Ω₂` on countably
generated spaces, if $D_\alpha(P \Vert Q) \le \epsilon_1$ ($\alpha > 1$, $\epsilon_1 \ge 0$) and
$D_\alpha(\kappa(o_1) \Vert \eta(o_1)) \le \epsilon_2$ ($\epsilon_2 \ge 0$) for all
$o_1 \in \Omega_1$, then
$D_\alpha(P \otimes \kappa \Vert Q \otimes \eta) \le \epsilon_1 + \epsilon_2$. -/
theorem renyiDiv_compProd_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace.CountableOrCountablyGenerated Ω₁ Ω₂]
    {P Q : Measure Ω₁} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ η : Kernel Ω₁ Ω₂} [IsMarkovKernel κ] [IsMarkovKernel η]
    {α ε₁ ε₂ : ℝ} (hα : 1 < α) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hPQ : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε₁)
    (hκη : ∀ o₁, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ o₁) (η o₁) ≤ ENNReal.ofReal ε₂) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (P ⊗ₘ κ) (Q ⊗ₘ η) ≤
      ENNReal.ofReal (ε₁ + ε₂) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hac_PQ : P ≪ Q := absolutelyContinuous_of_renyiDiv_ofReal_le hα hPQ
  have hac_κη : ∀ o₁, κ o₁ ≪ η o₁ := fun o₁ ↦
    absolutelyContinuous_of_renyiDiv_ofReal_le hα (hκη o₁)
  have hac_comp : P ⊗ₘ κ ≪ Q ⊗ₘ η := hac_PQ.compProd (Filter.Eventually.of_forall hac_κη)
  rw [renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hα (add_nonneg hε₁ hε₂),
    InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hac_comp]
  have hrn : ∀ᵐ p ∂(Q ⊗ₘ η),
      (P ⊗ₘ κ).rnDeriv (Q ⊗ₘ η) p ^ α = P.rnDeriv Q p.1 ^ α * κ.rnDeriv η p.1 p.2 ^ α := by
    filter_upwards [ProbabilityTheory.rnDeriv_measure_compProd P Q κ η] with p hp
    rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le]
  have hmeas_prod : Measurable fun p : Ω₁ × Ω₂ ↦
      P.rnDeriv Q p.1 ^ α * κ.rnDeriv η p.1 p.2 ^ α :=
    (((Measure.measurable_rnDeriv P Q).comp measurable_fst).pow_const α).mul
      ((Kernel.measurable_rnDeriv κ η).pow_const α)
  rw [lintegral_congr_ae hrn, Measure.lintegral_compProd hmeas_prod]
  have hslice : ∀ o₁ : Ω₁,
      ∫⁻ o₂, (P.rnDeriv Q o₁ ^ α * κ.rnDeriv η o₁ o₂ ^ α) ∂(η o₁) ≤
        P.rnDeriv Q o₁ ^ α * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := fun o₁ ↦ by
    have hmeas_slice : Measurable (fun o₂ ↦ κ.rnDeriv η o₁ o₂ ^ α) := by fun_prop
    rw [lintegral_const_mul _ hmeas_slice]
    have hslice_rn : (fun o₂ ↦ κ.rnDeriv η o₁ o₂ ^ α) =ᵐ[η o₁]
        fun o₂ ↦ (κ o₁).rnDeriv (η o₁) o₂ ^ α := by
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := o₁)] with o₂ ho₂
      rw [ho₂]
    rw [lintegral_congr_ae hslice_rn,
      ← InformationTheory.hellingerIntegral_of_one_lt_of_ac hα (hac_κη o₁)]
    exact mul_le_mul_of_nonneg_left
      ((renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hα hε₂).mp (hκη o₁)) zero_le
  have hHPQ := (renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hα hε₁).mp hPQ
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hac_PQ] at hHPQ
  calc ∫⁻ o₁, ∫⁻ o₂, (P.rnDeriv Q o₁ ^ α * κ.rnDeriv η o₁ o₂ ^ α) ∂(η o₁) ∂Q
      ≤ ∫⁻ o₁, P.rnDeriv Q o₁ ^ α * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) ∂Q :=
        lintegral_mono hslice
    _ = (∫⁻ o₁, P.rnDeriv Q o₁ ^ α ∂Q) * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) :=
        lintegral_mul_const _ ((Measure.measurable_rnDeriv P Q).pow_const α)
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε₁)) *
          ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := mul_le_mul_of_nonneg_right hHPQ zero_le
    _ = ENNReal.ofReal (Real.exp ((α - 1) * (ε₁ + ε₂))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, mul_add]
/-- **Two-step adaptive Markov-kernel composition of Rényi differential privacy**: if a first-stage
mechanism `M₁ : Finset X → Measure Ω₁` is $(\alpha, \epsilon_1)$-RDP ($\epsilon_1 \ge 0$) and an
adaptive second-stage Markov kernel `M₂ : Finset X → Kernel Ω₁ Ω₂` satisfies
$D_\alpha(M_2(D)(o_1) \Vert M_2(D')(o_1)) \le \epsilon_2$ ($\epsilon_2 \ge 0$) for all adjacent
$D \sim D'$ and all first-stage outputs $o_1 \in \Omega_1$, then the adaptive composition
`fun D ↦ M₁ D ⊗ₘ M₂ D` is $(\alpha, \epsilon_1 + \epsilon_2)$-RDP. -/
theorem IsRenyiDP.compProd {X Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace.CountableOrCountablyGenerated Ω₁ Ω₂]
    {M₁ : Finset X → Measure Ω₁} {M₂ : Finset X → Kernel Ω₁ Ω₂}
    [∀ D, IsProbabilityMeasure (M₁ D)] [∀ D, IsMarkovKernel (M₂ D)]
    {α ε₁ ε₂ : ℝ} (hM₁ : IsRenyiDP M₁ α ε₁) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hM₂ : ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' → ∀ o₁ : Ω₁,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (M₂ D o₁) (M₂ D' o₁) ≤ ENNReal.ofReal ε₂) :
    IsRenyiDP (fun D ↦ M₁ D ⊗ₘ M₂ D) α (ε₁ + ε₂) :=
  ⟨hM₁.1, fun _ _ hD ↦ renyiDiv_compProd_le hM₁.1 hε₁ hε₂ (hM₁.2 hD) (hM₂ hD)⟩
/-- **Density-level $T$-fold conditional moment bound**: if each conditional Rényi moment factor
$M_t$ ($t \in \mathrm{Fin}\;T$) satisfies $0 \le M_t \le \exp((\alpha - 1) \epsilon)$, then the
$T$-fold product satisfies $\prod_{t \in \mathrm{Fin}\;T} M_t \le \exp((\alpha - 1) T \epsilon)$. -/
theorem prod_conditional_moment_le_exp_mul {T : ℕ} {M : Fin T → ℝ} {α ε : ℝ}
    (hM_nonneg : ∀ t, 0 ≤ M t) (hM_le : ∀ t, M t ≤ Real.exp ((α - 1) * ε)) :
    ∏ t : Fin T, M t ≤ Real.exp ((α - 1) * ((T : ℝ) * ε)) := by
  calc ∏ t : Fin T, M t
      ≤ ∏ _ : Fin T, Real.exp ((α - 1) * ε) := by
        gcongr with t; · intro i _; exact hM_nonneg i
        · exact hM_le t
    _ = Real.exp ((α - 1) * ((T : ℝ) * ε)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1; ring
/-- **Event probability bound from Rényi divergence (RDP-to-DP conversion bound)**: for any
probability measures $P, Q$ on $\Omega$, supercritical order $\alpha > 1$, privacy budget
$\epsilon \ge 0$, failure probability $\delta > 0$, and measurable event $O \subseteq \Omega$,
if $D_\alpha(P \Vert Q) \le \epsilon$, then
$P(O) \le \exp(\epsilon - \log \delta / (\alpha - 1)) Q(O) + \delta$. -/
theorem measureReal_le_exp_sub_div_mul_add_of_renyiDiv_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hPQ : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε)
    {O : Set Ω} (hO : MeasurableSet O) :
    P.real O ≤ Real.exp (ε - Real.log δ / (α - 1)) * Q.real O + δ := by
  have hsub : 0 < α - 1 := sub_pos.mpr hα
  have hα₀ : 0 < α := zero_lt_one.trans hα
  set c := Real.exp (ε - Real.log δ / (α - 1))
  have hc_pos : 0 < c := Real.exp_pos _
  rcases le_or_gt (P.real O) δ with hle | hgt
  · linarith [mul_nonneg hc_pos.le (measureReal_nonneg (μ := Q) (s := O))]
  · have hPO_pos : 0 < P.real O := hδ.trans hgt
    have hac : P ≪ Q := absolutelyContinuous_of_renyiDiv_ofReal_le hα hPQ
    have hH : InformationTheory.hellingerIntegral α P Q ≤
        ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
      (renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hα hε).mp hPQ
    have hconc := (InformationTheory.measure_rpow_le_measure_rpow_mul_hellingerIntegral
      hα hac hO).trans (mul_le_mul_of_nonneg_left hH zero_le)
    rw [← ofReal_measureReal (μ := P) (s := O), ← ofReal_measureReal (μ := Q) (s := O),
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₀.le,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hsub.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _)] at hconc
    have hreal : P.real O ^ α ≤ Q.real O ^ (α - 1) * Real.exp ((α - 1) * ε) :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.exp_nonneg _))).mp hconc
    have hpow_mul : P.real O ^ (α - 1) * δ ≤ (c * Q.real O) ^ (α - 1) * δ := by
      calc P.real O ^ (α - 1) * δ
          ≤ P.real O ^ (α - 1) * P.real O :=
            mul_le_mul_of_nonneg_left hgt.le (Real.rpow_nonneg hPO_pos.le _)
        _ = P.real O ^ α := by rw [← Real.rpow_add_one hPO_pos.ne', sub_add_cancel]
        _ ≤ Q.real O ^ (α - 1) * Real.exp ((α - 1) * ε) := hreal
        _ = (c * Q.real O) ^ (α - 1) * δ := by
            rw [Real.mul_rpow hc_pos.le measureReal_nonneg]
            have hexp : c ^ (α - 1) * δ = Real.exp ((α - 1) * ε) := by
              dsimp only [c]
              rw [← Real.exp_mul, ← Real.exp_log hδ, Real.log_exp, ← Real.exp_add]
              congr 1; field_simp [hsub.ne']; ring
            rw [← hexp]; ring
    have hpow_le : P.real O ^ (α - 1) ≤ (c * Q.real O) ^ (α - 1) :=
      le_of_mul_le_mul_right hpow_mul hδ
    have hPO_le : P.real O ≤ c * Q.real O := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hPO_pos.le _) hpow_le (inv_nonneg.mpr hsub.le)
      rwa [Real.rpow_rpow_inv hPO_pos.le hsub.ne',
        Real.rpow_rpow_inv (mul_nonneg hc_pos.le measureReal_nonneg) hsub.ne'] at hr
    linarith
/-- **Conversion from $(\alpha, \epsilon)$-Rényi differential privacy to
$(\tilde{\epsilon}, \tilde{\delta})$-differential privacy**: any $(\alpha, \epsilon)$-RDP
probability mechanism `M` ($\epsilon \ge 0$) satisfies
$(\epsilon - \log \tilde{\delta} / (\alpha - 1), \tilde{\delta})$-differential privacy for all
$\tilde{\delta} > 0$. -/
theorem IsRenyiDP.isApproxDP {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    [∀ D, IsProbabilityMeasure (M D)] {α ε δ : ℝ} (hM : IsRenyiDP M α ε)
    (hε : 0 ≤ ε) (hδ : 0 < δ) : IsApproxDP M (ε - Real.log δ / (α - 1)) δ :=
  fun _ _ hD _ hO ↦ measureReal_le_exp_sub_div_mul_add_of_renyiDiv_le hM.1 hε hδ (hM.2 hD) hO
/-- Conversion from $(\alpha, \epsilon)$-RDP to $(\tilde{\epsilon}, \tilde{\delta})$-DP when
$\tilde{\epsilon} = \epsilon - \log \tilde{\delta} / (\alpha - 1)$. -/
theorem IsRenyiDP.isApproxDP_of_eq {X Ω : Type*} [MeasurableSpace Ω] {M : Finset X → Measure Ω}
    [∀ D, IsProbabilityMeasure (M D)] {α ε ε' δ : ℝ} (hM : IsRenyiDP M α ε)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hε' : ε' = ε - Real.log δ / (α - 1)) : IsApproxDP M ε' δ := by
  subst hε'; exact hM.isApproxDP hε hδ
/-- **Advanced composition via RDP and conversion to $(\tilde{\epsilon}, \tilde{\delta})$-DP**: for
any $\alpha > 1$, $\epsilon \ge 0$, $\tilde{\delta} > 0$, and family of $T$ probability mechanisms
`M : Fin T → Finset X → Measure Ω` each satisfying $(\alpha, \epsilon)$-RDP, the $T$-fold composed
mechanism `fun D ↦ Measure.pi (fun t ↦ M t D)` satisfies $(\tilde{\epsilon}, \tilde{\delta})$-DP
with $\tilde{\epsilon} = T \epsilon - \log(\tilde{\delta}) / (\alpha - 1)$. -/
theorem isApproxDP_pi_of_isRenyiDP {X Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {M : Fin T → Finset X → Measure Ω} [∀ t D, IsProbabilityMeasure (M t D)]
    {α ε δ : ℝ} (hα : 1 < α) (hM : ∀ t, IsRenyiDP (M t) α ε) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    IsApproxDP (fun D ↦ Measure.pi (fun t ↦ M t D)) ((T : ℝ) * ε - Real.log δ / (α - 1)) δ :=
  (IsRenyiDP.pi hα hM hε).isApproxDP (mul_nonneg (Nat.cast_nonneg T) hε) hδ
/-- **$T$-fold RDP composition and conversion with explicit $(\tilde{\epsilon}, \tilde{\delta})$
equation**: if each `M t` ($t \in \mathrm{Fin}\;T$) is $(\alpha, \epsilon)$-RDP ($\alpha > 1$,
$\epsilon \ge 0$) and $\tilde{\epsilon} = T \epsilon - \log(\tilde{\delta}) / (\alpha - 1)$ with
$\tilde{\delta} > 0$, then `fun D ↦ Measure.pi (fun t ↦ M t D)` is
$(\tilde{\epsilon}, \tilde{\delta})$-differentially private. -/
theorem isApproxDP_pi_of_isRenyiDP_of_eq {X Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {M : Fin T → Finset X → Measure Ω} [∀ t D, IsProbabilityMeasure (M t D)]
    {α ε ε' δ : ℝ} (hα : 1 < α) (hM : ∀ t, IsRenyiDP (M t) α ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hε' : ε' = (T : ℝ) * ε - Real.log δ / (α - 1)) :
    IsApproxDP (fun D ↦ Measure.pi (fun t ↦ M t D)) ε' δ := by
  subst hε'; exact isApproxDP_pi_of_isRenyiDP hα hM hε hδ
/-- **Two-step adaptive Markov-kernel RDP composition and conversion to
$(\tilde{\epsilon}, \tilde{\delta})$-DP**: under the hypotheses of `IsRenyiDP.compProd`, the
adaptive composition `fun D ↦ M₁ D ⊗ₘ M₂ D` satisfies
$(\epsilon_1 + \epsilon_2 - \log \delta / (\alpha - 1), \delta)$-differential privacy for any
$\delta > 0$. -/
theorem isApproxDP_compProd_of_isRenyiDP {X Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace.CountableOrCountablyGenerated Ω₁ Ω₂]
    {M₁ : Finset X → Measure Ω₁} {M₂ : Finset X → Kernel Ω₁ Ω₂}
    [∀ D, IsProbabilityMeasure (M₁ D)] [∀ D, IsMarkovKernel (M₂ D)]
    {α ε₁ ε₂ δ : ℝ} (hM₁ : IsRenyiDP M₁ α ε₁) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hδ : 0 < δ)
    (hM₂ : ∀ ⦃D D' : Finset X⦄, IsAdjacentDataset D D' → ∀ o₁ : Ω₁,
      InformationTheory.renyiDiv (ENNReal.ofReal α) (M₂ D o₁) (M₂ D' o₁) ≤ ENNReal.ofReal ε₂) :
    IsApproxDP (fun D ↦ M₁ D ⊗ₘ M₂ D) (ε₁ + ε₂ - Real.log δ / (α - 1)) δ :=
  (hM₁.compProd hε₁ hε₂ hM₂).isApproxDP (add_nonneg hε₁ hε₂) hδ

end CompositionAndConversion

/-! ### 4. Sensitivity set and Gaussian mechanisms -/

section SensitivitySetAndGaussian

/-- The **sensitivity set** $\mathsf{S} = \{s = \mathcal{F}(D) - \mathcal{F}(D') : D \sim D'\}$ of a
deterministic dataset query `F : Finset X → E`. -/
def sensitivitySet {X E : Type*} [Sub E] (F : Finset X → E) : Set E :=
  { s | ∃ D D' : Finset X, IsAdjacentDataset D D' ∧ s = F D - F D' }
/-- Definitional unfolding of `sensitivitySet`. -/
theorem sensitivitySet_def {X E : Type*} [Sub E] (F : Finset X → E) :
    sensitivitySet F = { s | ∃ D D' : Finset X, IsAdjacentDataset D D' ∧ s = F D - F D' } := by rfl
/-- Membership characterization for `sensitivitySet F`. -/
@[simp, grind =]
theorem mem_sensitivitySet_iff {X E : Type*} [Sub E] {F : Finset X → E} {s : E} :
    s ∈ sensitivitySet F ↔ ∃ D D' : Finset X, IsAdjacentDataset D D' ∧ s = F D - F D' := by rfl
/-- For any adjacent datasets $D \sim D'$, the difference `F D - F D'` belongs to
`sensitivitySet F`. -/
theorem sub_mem_sensitivitySet_of_isAdjacentDataset {X E : Type*} [Sub E] (F : Finset X → E)
    {D D' : Finset X} (h : IsAdjacentDataset D D') : F D - F D' ∈ sensitivitySet F :=
  ⟨D, D', h, rfl⟩
/-- The sensitivity set of any query into an additive commutative group is symmetric under
negation. -/
theorem neg_mem_sensitivitySet {X E : Type*} [AddCommGroup E] {F : Finset X → E} {s : E}
    (hs : s ∈ sensitivitySet F) : -s ∈ sensitivitySet F := by
  rcases hs with ⟨D, D', hD, rfl⟩; exact ⟨D', D, hD.symm, neg_sub (F D) (F D')⟩
/-- Symmetry equivalence `-s ∈ sensitivitySet F ↔ s ∈ sensitivitySet F`. -/
theorem neg_mem_sensitivitySet_iff {X E : Type*} [AddCommGroup E] {F : Finset X → E} {s : E} :
    -s ∈ sensitivitySet F ↔ s ∈ sensitivitySet F :=
  ⟨fun h ↦ neg_neg s ▸ neg_mem_sensitivitySet h, neg_mem_sensitivitySet⟩
/-- **Translation invariance of equal-covariance multivariate Gaussian Rényi divergence**: for any
mean vectors `m₁, m₂ : EuclideanSpace ℝ ι`, positive-definite covariance matrix `S`, and order
$\alpha > 0$,
$D_\alpha(\mathcal{N}(m_1, S) \Vert \mathcal{N}(m_2, S)) =
  D_\alpha(\mathcal{N}(0, S) \Vert \mathcal{N}(m_2 - m_1, S))$. -/
theorem renyiDiv_multivariateGaussian_sub_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) =
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian 0 S) (multivariateGaussian (m₂ - m₁) S) := by
  rw [InformationTheory.renyiDiv_multivariateGaussian_same_cov m₁ m₂ hS hα,
    InformationTheory.renyiDiv_multivariateGaussian_same_cov 0 (m₂ - m₁) hS hα, sub_zero]
/-- **Reduction of multivariate Gaussian Rényi differential privacy to the sensitivity set**: for a
deterministic query `F : Finset X → EuclideanSpace ℝ ι`, positive-definite covariance matrix
`S : Matrix ι ι ℝ`, and $\alpha > 1$, the additive Gaussian mechanism
`fun D ↦ multivariateGaussian (F D) S` satisfies $(\alpha, \epsilon)$-RDP if and only if for every
sensitivity vector $s \in \mathsf{S}$,
$\frac{\alpha}{2} \langle s, S^{-1} s \rangle \le \epsilon$. -/
theorem isRenyiDP_multivariateGaussian_iff {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset X → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α ε : ℝ} (hα : 1 < α) :
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) S) α ε ↔
      ∀ s ∈ sensitivitySet F,
        ENNReal.ofReal (α * ⟪s, S⁻¹.toEuclideanLin s⟫ / 2) ≤ ENNReal.ofReal ε := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [isRenyiDP_iff, and_iff_right hα]
  refine ⟨fun h s hs ↦ ?_, fun h D D' hD ↦ ?_⟩
  · rcases hs with ⟨D, D', hD, rfl⟩
    have hdiv := h hD.symm
    rwa [InformationTheory.renyiDiv_multivariateGaussian_same_cov (F D') (F D) hS hα₀] at hdiv
  · rw [InformationTheory.renyiDiv_multivariateGaussian_same_cov (F D) (F D') hS hα₀]
    exact h (F D' - F D) (sub_mem_sensitivitySet_of_isAdjacentDataset F hD.symm)
/-- **Real-valued quadratic-form characterization of multivariate Gaussian RDP on the sensitivity
set** ($\epsilon \ge 0$): `fun D ↦ multivariateGaussian (F D) S` satisfies $(\alpha, \epsilon)$-RDP
($\alpha > 1$) if and only if $\frac{\alpha}{2} \langle s, S^{-1} s \rangle \le \epsilon$ for all
$s \in \mathsf{S}$. -/
theorem isRenyiDP_multivariateGaussian_iff_le {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset X → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) S) α ε ↔
      ∀ s ∈ sensitivitySet F, α * ⟪s, S⁻¹.toEuclideanLin s⟫ / 2 ≤ ε := by
  rw [isRenyiDP_multivariateGaussian_iff F hS hα]
  exact forall₂_congr fun _ _ ↦ ENNReal.ofReal_le_ofReal_iff hε
/-- **Isotropic Gaussian mechanism Rényi differential privacy guarantee**: if a deterministic query
`F : Finset X → EuclideanSpace ℝ ι` has sensitivity set contained in the closed $\ell_2$-ball of
radius $c_2$ ($\forall s \in \mathsf{S},\; \|s\|_2 \le c_2$), then for any noise scale
$\sigma \ne 0$ and order $\alpha > 1$, the isotropic Gaussian mechanism
`fun D ↦ multivariateGaussian (F D) ((σ ^ 2) • 1)` satisfies
$\bigl(\alpha, \frac{\alpha c_2^2}{2\sigma^2}\bigr)$-Rényi differential privacy. -/
theorem isRenyiDP_isotropicGaussian_of_norm_sensitivitySet_le {X ι : Type*}
    [Fintype ι] [DecidableEq ι] (F : Finset X → EuclideanSpace ℝ ι)
    {c₂ σ α : ℝ} (hF : ∀ s ∈ sensitivitySet F, ‖s‖ ≤ c₂) (hσ : σ ≠ 0) (hα : 1 < α) :
    IsRenyiDP (fun D ↦ multivariateGaussian (F D) ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      α (α * c₂ ^ 2 / (2 * σ ^ 2)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  refine ⟨hα, fun D D' hD ↦ ?_⟩
  rw [InformationTheory.renyiDiv_multivariateGaussian_smul_one (F D) (F D') hσ hα₀]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : ‖F D - F D'‖ ≤ c₂ := hF (F D - F D') (sub_mem_sensitivitySet_of_isAdjacentDataset F hD)
  have hsq : ‖F D - F D'‖ ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hα₀.le) (by positivity)

end SensitivitySetAndGaussian

/-! ### 5. Metric-projection clipping, $\ell_2$ clipping, and $\ell_\infty$ clipping -/

section Clipping

/-- The **metric-projection clipping set**
$\mathcal{CP}(v, \mathsf{S}, \rho) =
  \{s \in \mathsf{S} \mid \forall s' \in \mathsf{S},\; \rho(v, s) \le \rho(v, s')\}$
consisting of the elements in $\mathsf{S}$ that attain $\inf_{s' \in \mathsf{S}} \rho(v, s')$. -/
def clippingSet {E : Type*} (v : E) (S : Set E) (ρ : E → E → ℝ) : Set E :=
  { s ∈ S | ∀ s' ∈ S, ρ v s ≤ ρ v s' }
/-- Definitional unfolding of `clippingSet`. -/
theorem clippingSet_def {E : Type*} (v : E) (S : Set E) (ρ : E → E → ℝ) :
    clippingSet v S ρ = { s ∈ S | ∀ s' ∈ S, ρ v s ≤ ρ v s' } := by rfl
/-- Membership characterization for `clippingSet v S ρ`. -/
@[simp, grind =]
theorem mem_clippingSet_iff {E : Type*} {v s : E} {S : Set E} {ρ : E → E → ℝ} :
    s ∈ clippingSet v S ρ ↔ s ∈ S ∧ ∀ s' ∈ S, ρ v s ≤ ρ v s' := by rfl
/-- Every clipped output in `clippingSet v S ρ` lies in the target set `S`. -/
theorem clippingSet_subset {E : Type*} (v : E) (S : Set E) (ρ : E → E → ℝ) :
    clippingSet v S ρ ⊆ S := fun _ h ↦ h.1
/-- If $v \in \mathsf{S}$ minimizes $\rho(v, \cdot)$ on $\mathsf{S}$, then
$v \in \mathcal{CP}(v, \mathsf{S}, \rho)$. -/
theorem self_mem_clippingSet {E : Type*} {v : E} {S : Set E} {ρ : E → E → ℝ}
    (hv : v ∈ S) (hmin : ∀ s ∈ S, ρ v v ≤ ρ v s) : v ∈ clippingSet v S ρ := ⟨hv, hmin⟩
/-- In a pseudo-metric space, any $v \in \mathsf{S}$ belongs to
$\mathcal{CP}(v, \mathsf{S}, \mathrm{dist})$. -/
theorem self_mem_clippingSet_dist {E : Type*} [PseudoMetricSpace E] {v : E} {S : Set E}
    (hv : v ∈ S) : v ∈ clippingSet v S dist :=
  ⟨hv, fun _ _ ↦ by rw [dist_self]; exact dist_nonneg⟩
/-- The classic **$\ell_2$-norm clipping operator** with threshold $c_2$:
$\mathcal{CP}(v, c_2) = \min\{1, c_2 / \|v\|\} \cdot v$. -/
noncomputable def l2Clip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c₂ : ℝ) (v : E) :
    E := min 1 (c₂ / ‖v‖) • v
/-- Definitional unfolding of `l2Clip`. -/
theorem l2Clip_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c₂ : ℝ) (v : E) :
    l2Clip c₂ v = min 1 (c₂ / ‖v‖) • v := by rfl
/-- Clipping the zero vector returns zero for any threshold $c_2$. -/
@[simp, grind =]
theorem l2Clip_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c₂ : ℝ) :
    l2Clip c₂ (0 : E) = 0 := smul_zero _
/-- $\ell_2$-norm clipping is odd: $\mathcal{CP}(-v, c_2) = -\mathcal{CP}(v, c_2)$. -/
@[simp, grind =]
theorem l2Clip_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c₂ : ℝ) (v : E) :
    l2Clip c₂ (-v) = -l2Clip c₂ v := by rw [l2Clip_def, l2Clip_def, norm_neg, smul_neg]
/-- When $\|v\| \le c_2$, $\ell_2$-norm clipping leaves $v$ unchanged. -/
theorem l2Clip_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ} {v : E}
    (h : ‖v‖ ≤ c₂) : l2Clip c₂ v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact l2Clip_zero c₂
  · rw [l2Clip_def, min_eq_left ((one_le_div (norm_pos_iff.mpr hv)).mpr h), one_smul]
/-- When $c_2 \le \|v\|$, $\ell_2$-norm clipping rescales $v$ to $(c_2 / \|v\|) \cdot v$. -/
theorem l2Clip_of_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ} {v : E}
    (h : c₂ ≤ ‖v‖) : l2Clip c₂ v = (c₂ / ‖v‖) • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [l2Clip_def, min_eq_right ((div_le_one (norm_pos_iff.mpr hv)).mpr h)]
/-- For $c_2 \ge 0$, the norm of $\mathcal{CP}(v, c_2)$ equals $\min(\|v\|, c_2)$. -/
theorem norm_l2Clip_eq_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ}
    (hc : 0 ≤ c₂) (v : E) : ‖l2Clip c₂ v‖ = min ‖v‖ c₂ := by
  rcases le_total ‖v‖ c₂ with hle | hge
  · rw [l2Clip_of_norm_le hle, min_eq_left hle]
  · rw [l2Clip_of_le_norm hge, min_eq_right hge]
    rcases eq_or_ne v 0 with rfl | hv
    · simp [le_antisymm hc (by simpa using hge)]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc hpos.le), div_mul_cancel₀ c₂ hpos.ne']
/-- For $c_2 \ge 0$, the $\ell_2$-clipped vector has norm at most $c_2$. -/
theorem norm_l2Clip_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ}
    (hc : 0 ≤ c₂) (v : E) : ‖l2Clip c₂ v‖ ≤ c₂ := by
  rw [norm_l2Clip_eq_min hc]; exact min_le_right _ _
/-- For $c_2 \ge 0$, $\ell_2$-norm clipping is norm-nonincreasing. -/
theorem norm_l2Clip_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ}
    (hc : 0 ≤ c₂) (v : E) : ‖l2Clip c₂ v‖ ≤ ‖v‖ := by
  rw [norm_l2Clip_eq_min hc]; exact min_le_left _ _
/-- For $c_2 \ge 0$, $\mathcal{CP}(v, c_2)$ belongs to the closed ball of radius $c_2$ centered at
the origin. -/
theorem l2Clip_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ}
    (hc : 0 ≤ c₂) (v : E) : l2Clip c₂ v ∈ Metric.closedBall (0 : E) c₂ := by
  rw [Metric.mem_closedBall, dist_zero_right]; exact norm_l2Clip_le hc v
/-- The distance from $v$ to its $\ell_2$-clipped vector $\mathcal{CP}(v, c_2)$ ($c_2 \ge 0$) is
$\max(0, \|v\| - c_2)$. -/
theorem dist_self_l2Clip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c₂ : ℝ}
    (hc : 0 ≤ c₂) (v : E) : dist v (l2Clip c₂ v) = max 0 (‖v‖ - c₂) := by
  rcases le_total ‖v‖ c₂ with hle | hge
  · rw [l2Clip_of_norm_le hle, dist_self, max_eq_left (sub_nonpos.mpr hle)]
  · rw [l2Clip_of_le_norm hge, max_eq_right (sub_nonneg.mpr hge), dist_eq_norm]
    rcases eq_or_ne v 0 with rfl | hv
    · have hc0 : c₂ = 0 := le_antisymm (by simpa using hge) hc; simp [hc0]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsub : v - (c₂ / ‖v‖) • v = (1 - c₂ / ‖v‖) • v := by rw [sub_smul, one_smul]
      have h1 : 0 ≤ 1 - c₂ / ‖v‖ := sub_nonneg.mpr ((div_le_one hpos).mpr hge)
      rw [hsub, norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ c₂ hpos.ne']
/-- **Metric projection property of $\ell_2$-norm clipping**: for any $c_2 \ge 0$ and vector
$v \in E$, $\mathcal{CP}(v, c_2)$ minimizes $\mathrm{dist}(v, s)$ over the closed ball
$\mathcal{B}_2(0, c_2) = \{s \in E \mid \|s\| \le c_2\}$. -/
theorem l2Clip_mem_clippingSet_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₂ : ℝ} (hc : 0 ≤ c₂) (v : E) :
    l2Clip c₂ v ∈ clippingSet v (Metric.closedBall (0 : E) c₂) dist := by
  refine ⟨l2Clip_mem_closedBall hc v, fun s hs ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hs
  rw [dist_self_l2Clip hc v, dist_eq_norm]
  exact max_le (norm_nonneg _) (by linarith [norm_le_norm_sub_add v s])
/-- **Unique metric projection onto the $\ell_2$-ball in a real inner product space**: for
$c_2 \ge 0$ and $v \in E$, $\mathcal{CP}(v, c_2)$ is the unique minimizer of $\mathrm{dist}(v, s)$
over $s \in \mathcal{B}_2(0, c_2)$. -/
theorem clippingSet_closedBall_eq_singleton_l2Clip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c₂ : ℝ} (hc : 0 ≤ c₂) (v : E) :
    clippingSet v (Metric.closedBall (0 : E) c₂) dist = {l2Clip c₂ v} := by
  refine Set.Subset.antisymm (fun s hs ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr (l2Clip_mem_clippingSet_closedBall hc v))
  rcases hs with ⟨hs_ball, hs_min⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hs_ball
  have hle : dist v s ≤ dist v (l2Clip c₂ v) := hs_min (l2Clip c₂ v) (l2Clip_mem_closedBall hc v)
  rcases le_or_gt ‖v‖ c₂ with hv_le | hv_gt
  · rw [l2Clip_of_norm_le hv_le, dist_self] at hle
    rw [l2Clip_of_norm_le hv_le]; exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
  · have hv_pos : 0 < ‖v‖ := hc.trans_lt hv_gt
    rw [dist_self_l2Clip hc v, max_eq_right (sub_nonneg.mpr hv_gt.le), dist_eq_norm] at hle
    have htri : ‖v‖ ≤ ‖v - s‖ + ‖s‖ := norm_le_norm_sub_add v s
    have hvs_eq : ‖v - s‖ = ‖v‖ - c₂ := by linarith
    have hs_eq : ‖s‖ = c₂ := by linarith
    have hinner : ⟪v, s⟫ = c₂ * ‖v‖ := by
      have hsq := norm_sub_sq_real v s; rw [hvs_eq, hs_eq] at hsq; linarith
    rw [l2Clip_of_le_norm hv_gt.le, ← sub_eq_zero, ← norm_eq_zero]
    have hdiff_sq : ‖s - (c₂ / ‖v‖) • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm v s, hinner, norm_smul,
        Real.norm_of_nonneg (div_nonneg hc hv_pos.le), hs_eq]
      field_simp [hv_pos.ne']; ring
    exact sq_eq_zero_iff.mp hdiff_sq
/-- If a per-sample map `g : X → E` satisfies $\|g(x)\| \le c_2$ for every datapoint $x \in X$, then
every element of the sensitivity set of the empirical sum $D \mapsto \sum_{x \in D} g(x)$ has norm
at most $c_2$. -/
theorem norm_sensitivitySet_sum_le_of_norm_le {X E : Type*} [NormedAddCommGroup E]
    {g : X → E} {c₂ : ℝ} (hg : ∀ x, ‖g x‖ ≤ c₂) :
    ∀ s ∈ sensitivitySet (fun D : Finset X ↦ ∑ x ∈ D, g x), ‖s‖ ≤ c₂ := by
  classical
  rintro s ⟨D, D', hD, rfl⟩; dsimp only; rw [isAdjacentDataset_iff] at hD
  rcases hD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [Finset.sum_insert hx, add_sub_cancel_right]; exact hg x
  · rw [Finset.sum_insert hx, sub_add_cancel_right, norm_neg]; exact hg x
/-- Every element in the sensitivity set of the $\ell_2$-clipped empirical sum
$D \mapsto \sum_{x \in D} \mathcal{CP}(g(x), c_2)$ ($c_2 \ge 0$) has $\ell_2$-norm at most $c_2$. -/
theorem norm_sensitivitySet_sum_l2Clip_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) :
    ∀ s ∈ sensitivitySet (fun D : Finset X ↦ ∑ x ∈ D, l2Clip c₂ (g x)), ‖s‖ ≤ c₂ :=
  norm_sensitivitySet_sum_le_of_norm_le fun x ↦ norm_l2Clip_le hc₂ (g x)
/-- **Isotropic Gaussian mechanism RDP guarantee for $\ell_2$-clipped empirical sums**: for any
per-sample vector map `g : X → EuclideanSpace ℝ ι`, clipping threshold $c_2 \ge 0$, noise scale
$\sigma \ne 0$, and order $\alpha > 1$, adding isotropic Gaussian noise $\mathcal{N}(0, \sigma^2 I)$
to the $\ell_2$-clipped sum $D \mapsto \sum_{x \in D} \mathcal{CP}(g(x), c_2)$ satisfies
$\bigl(\alpha, \frac{\alpha c_2^2}{2\sigma^2}\bigr)$-Rényi differential privacy. -/
theorem isRenyiDP_isotropicGaussian_sum_l2Clip {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : X → EuclideanSpace ℝ ι) {c₂ σ α : ℝ} (hc₂ : 0 ≤ c₂) (hσ : σ ≠ 0) (hα : 1 < α) :
    IsRenyiDP (fun D : Finset X ↦
      multivariateGaussian (∑ x ∈ D, l2Clip c₂ (g x)) ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      α (α * c₂ ^ 2 / (2 * σ ^ 2)) :=
  isRenyiDP_isotropicGaussian_of_norm_sensitivitySet_le
    (fun D ↦ ∑ x ∈ D, l2Clip c₂ (g x)) (norm_sensitivitySet_sum_l2Clip_le g hc₂) hσ hα
/-- The coordinate-wise **$\ell_\infty$-norm clipping operator** with threshold $c$:
$\mathcal{CP}_\infty(v, c)_l = \min\{1, c / |v_l|\} \cdot v_l$. -/
noncomputable def linfClip {ι : Type*} (c : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun l ↦ min 1 (c / |v l|) * v l
/-- Definitional unfolding of `linfClip`. -/
theorem linfClip_def {ι : Type*} (c : ℝ) (v : ι → ℝ) :
    linfClip c v = fun l ↦ min 1 (c / |v l|) * v l := by rfl
/-- Coordinate evaluation of `linfClip c v` at index `l`. -/
@[simp, grind =]
theorem linfClip_apply {ι : Type*} (c : ℝ) (v : ι → ℝ) (l : ι) :
    linfClip c v l = min 1 (c / |v l|) * v l := by rfl
/-- Coordinate-wise $\ell_\infty$ clipping maps the zero vector to zero. -/
@[simp, grind =]
theorem linfClip_zero {ι : Type*} (c : ℝ) : linfClip c (0 : ι → ℝ) = 0 := by ext l; simp
/-- Coordinate-wise $\ell_\infty$ clipping is odd:
$\mathcal{CP}_\infty(-v, c) = -\mathcal{CP}_\infty(v, c)$. -/
@[simp, grind =]
theorem linfClip_neg {ι : Type*} (c : ℝ) (v : ι → ℝ) : linfClip c (-v) = -linfClip c v := by
  ext l; simp [mul_neg]
/-- When $|v_l| \le c$, coordinate-wise $\ell_\infty$ clipping leaves coordinate $l$ unchanged. -/
theorem linfClip_apply_of_abs_le {ι : Type*} {c : ℝ} {v : ι → ℝ} {l : ι} (h : |v l| ≤ c) :
    linfClip c v l = v l := by
  rcases eq_or_ne (v l) 0 with h0 | hv
  · simp [h0]
  · rw [linfClip_apply, min_eq_left ((one_le_div (abs_pos.mpr hv)).mpr h), one_mul]
/-- When $|v_l| \le c$ for every coordinate $l$, $\mathcal{CP}_\infty(v, c) = v$. -/
theorem linfClip_of_forall_abs_le {ι : Type*} {c : ℝ} {v : ι → ℝ} (h : ∀ l, |v l| ≤ c) :
    linfClip c v = v := by ext l; exact linfClip_apply_of_abs_le (h l)
/-- For $c \ge 0$, the absolute value of coordinate $l$ after $\ell_\infty$ clipping equals
$\min(|v_l|, c)$. -/
theorem abs_linfClip_apply_eq_min {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) (l : ι) :
    |linfClip c v l| = min |v l| c := by
  rcases le_total |v l| c with hle | hge
  · rw [linfClip_apply_of_abs_le hle, min_eq_left hle]
  · rcases eq_or_ne (v l) 0 with h0 | hv
    · have hc0 : c = 0 := le_antisymm (by simpa [h0] using hge) hc; simp [h0, hc0]
    · have hpos : 0 < |v l| := abs_pos.mpr hv
      rw [linfClip_apply, min_eq_right ((div_le_one hpos).mpr hge), abs_mul,
        abs_of_nonneg (div_nonneg hc hpos.le), div_mul_cancel₀ c hpos.ne', min_eq_right hge]
/-- For $c \ge 0$, every coordinate of $\mathcal{CP}_\infty(v, c)$ has absolute value at most
$c$. -/
theorem abs_linfClip_apply_le {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) (l : ι) :
    |linfClip c v l| ≤ c := by rw [abs_linfClip_apply_eq_min hc]; exact min_le_right _ _
/-- For $c \ge 0$, coordinate-wise $\ell_\infty$ clipping is magnitude-nonincreasing in every
coordinate. -/
theorem abs_linfClip_apply_le_abs {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) (l : ι) :
    |linfClip c v l| ≤ |v l| := by rw [abs_linfClip_apply_eq_min hc]; exact min_le_left _ _

end Clipping

end Papers.arxiv_2309_02672

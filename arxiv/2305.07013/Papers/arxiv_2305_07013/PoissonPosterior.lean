module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07013.MarkovChainCoupling
public import Papers.arxiv_2305_07013.MultivariatePoisson

/-!
# Power-Scaled Poisson Channels and Generator Posterior Independence (Lemma 2)

This module formalizes power-scaled generator rate vectors $\Lambda_\alpha(m) = \gamma_\alpha
m^{|\alpha|}$, the generator and observed Poisson Markov kernels `poissonGenKernel` and
`poissonChannelKernel`, and Lemma 2 proving conditional independence of the generator count vector
$\mathbf{Y}^g$ from the scalar message $M$ given $\mathbf{Y} = A \mathbf{Y}^g$ (Section III-A,
Section III-B, and Appendix A-B of Chaitanya Goswami, Amanda Merkley, and Pulkit Grover,
*Computing Unique Information for Poisson and Multinomial Systems*, `arXiv:2305.07013v1`).
Independent-channel and multi-degree blockwise multinomial thinning are formalized downstream in
`Papers.arxiv_2305_07013.PoissonThinning`.

## Main declarations

* `Papers.arxiv_2305_07013.scaledGenRate`, `Papers.arxiv_2305_07013.poissonGenKernel`,
  `Papers.arxiv_2305_07013.poissonChannelKernel`: power-scaled generator rates
  $\gamma_\alpha m^{|\alpha|}$ and the Markov channels $m \mapsto \mathrm{Poisson}(d_\Lambda, 1,
  \boldsymbol{\Lambda}(m))$ and $m \mapsto \mathrm{Poisson}(d, d', \boldsymbol{\Lambda}(m))$.
* `Papers.arxiv_2305_07013.genWeightD`, `Papers.arxiv_2305_07013.fiberWeightB`,
  `Papers.arxiv_2305_07013.generatorPoissonMeasure_scaledGenRate_real_singleton`,
  `Papers.arxiv_2305_07013.multivariatePoissonMeasure_scaledGenRate_real_singleton`,
  `Papers.arxiv_2305_07013.fiberWeightB_eq_higherConstraint_sum`:
  the $m$-independent generator and fiber weights $D(\gamma, \mathbf{y}^g)$ and
  $B(\gamma, \mathbf{y})$ and the exact $m^{\mathbf{1}^T \mathbf{y}}$ PMF factorizations.
* `Papers.arxiv_2305_07013.cond_generatorPoissonMeasure_scaledGenRate_eq`,
  `Papers.arxiv_2305_07013.posteriorGenKernel`,
  `Papers.arxiv_2305_07013.posteriorGenKernel_comp_poissonChannelKernel_of_nonneg`,
  `Papers.arxiv_2305_07013.jointGenObsMeasure`,
  `Papers.arxiv_2305_07013.jointGenObsMeasure_eq_markovChainCoupling`,
  `Papers.arxiv_2305_07013.isMarkovChainMYZ_jointGenObsMeasure`:
  conditional independence $P(\mathbf{Y}^g \mid \mathbf{Y}, M = m) = P(\mathbf{Y}^g \mid
  \mathbf{Y})$ and the Markov chain $M \to \mathbf{Y} \to \mathbf{Y}^g$.

## Source correspondence

* Section III-A (`\label{eq:poisson_system}`, lines 419–442): `scaledGenRate`, `poissonGenKernel`,
  `poissonChannelKernel`.
* Section III-B and Appendix A-B (`\label{lemma:poisson:p(yg|y)}`, lines 484–510;
  `\label{appx:proof of lemma 2}`,
  lines 910–983): `genWeightD`, `fiberWeightB`, `fiberWeightB_eq_higherConstraint_sum`,
  `generatorPoissonMeasure_scaledGenRate_real_singleton`,
  `multivariatePoissonMeasure_scaledGenRate_real_singleton`,
  `cond_generatorPoissonMeasure_scaledGenRate_real_singleton`,
  `cond_generatorPoissonMeasure_scaledGenRate_eq`, `posteriorGenKernel`,
  `posteriorGenKernel_comp_poissonChannelKernel_of_nonneg`, `jointGenObsMeasure`,
  `jointGenObsMeasure_eq_markovChainCoupling`, `isMarkovChainMYZ_jointGenObsMeasure`,
  `isMarkovChainMYZ_jointGenObsMeasure_of_le_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2305_07013

/-! ### 1. Power-scaled generator rates and Poisson channel kernels -/

/-- Power-scaled generator rate vector $\Lambda_\alpha(m) = \gamma_\alpha m^{|\alpha|}$ (clamped to
$\mathbb{R}_{\ge 0}$ via `Real.toNNReal` outside $m \ge 0$), assigning rate $\gamma_\alpha m^j$ to
each order-$j$ interaction generator $\alpha \in \mathbb{A}_j^d$. -/
noncomputable def scaledGenRate {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (m : ℝ) :
    GenIdx d d' → ℝ≥0 :=
  fun α ↦ γ α * Real.toNNReal (m ^ α.1.card)

/-- Definitional unfolding of `scaledGenRate`. -/
theorem scaledGenRate_def {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (m : ℝ) :
    scaledGenRate γ m = fun α ↦ γ α * Real.toNNReal (m ^ α.1.card) := by
  rfl

@[simp, grind =]
theorem scaledGenRate_apply {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (m : ℝ) (α : GenIdx d d') :
    scaledGenRate γ m α = γ α * Real.toNNReal (m ^ α.1.card) := by
  rfl

/-- At $m = 1$, `scaledGenRate γ 1` coincides with the unscaled SNR vector $\gamma$. -/
@[simp]
theorem scaledGenRate_one {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) :
    scaledGenRate γ 1 = γ := by
  ext α
  simp

/-- At $m = 0$, every generator rate vanishes because every $\alpha \in \mathrm{GenIdx}\ d\ d'$ has
$1 \le |\alpha|$. -/
@[simp]
theorem scaledGenRate_zero {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) :
    scaledGenRate γ 0 = 0 := by
  ext α
  have hne : α.1.card ≠ 0 := Nat.pos_iff_ne_zero.mp α.one_le_card
  simp [zero_pow hne]

/-- For $m \ge 0$, `scaledGenRate γ m α` equals $\gamma_\alpha m^{|\alpha|}$ in $\mathbb{R}$ without
clamping. -/
theorem coe_scaledGenRate_of_nonneg {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 ≤ m)
    (α : GenIdx d d') :
    ((scaledGenRate γ m α : ℝ≥0) : ℝ) = (γ α : ℝ) * m ^ α.1.card := by
  rw [scaledGenRate_apply, NNReal.coe_mul, Real.coe_toNNReal _ (pow_nonneg hm _)]

/-- For $m \ge 0$, `scaledGenRate γ m α` agrees with the subtype-constructed rate
$\gamma_\alpha \cdot \langle m^{|\alpha|}, \dots \rangle$ in $\mathbb{R}_{\ge 0}$. -/
theorem scaledGenRate_eq_mul_mk_of_nonneg {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 ≤ m)
    (α : GenIdx d d') :
    scaledGenRate γ m α = γ α * ⟨m ^ α.1.card, pow_nonneg hm α.1.card⟩ := by
  ext
  exact coe_scaledGenRate_of_nonneg γ hm α

/-- Measurability of the power-scaled rate map $m \mapsto \boldsymbol{\Lambda}(m)$. -/
theorem measurable_scaledGenRate {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) :
    Measurable (scaledGenRate γ) :=
  Measurable.of_eval fun α ↦ by dsimp [scaledGenRate]; fun_prop

/-- The Markov kernel $m \mapsto \mathrm{Poisson}(d_\Lambda, 1, \boldsymbol{\Lambda}(m))$ mapping
a scalar input $m \in \mathbb{R}$ to the mutually independent generator distribution
`generatorPoissonMeasure d d' (scaledGenRate γ m)`. -/
noncomputable def poissonGenKernel (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    Kernel ℝ (GenIdx d d' → ℕ) where
  toFun m := generatorPoissonMeasure d d' (scaledGenRate γ m)
  measurable' := (measurable_generatorPoissonMeasure d d').comp (measurable_scaledGenRate γ)

/-- Definitional evaluation of `poissonGenKernel`. -/
@[simp, grind =]
theorem poissonGenKernel_apply (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) (m : ℝ) :
    poissonGenKernel d d' γ m = generatorPoissonMeasure d d' (scaledGenRate γ m) := by
  rfl

/-- `poissonGenKernel d d' γ` is a Markov kernel. -/
instance instIsMarkovKernelPoissonGenKernel (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    IsMarkovKernel (poissonGenKernel d d' γ) :=
  ⟨fun m ↦ by rw [poissonGenKernel_apply]; infer_instance⟩

/-- The Markov channel kernel $m \mapsto \mathrm{Poisson}(d, d', \boldsymbol{\Lambda}(m))$ mapping
a scalar input $m \in \mathbb{R}$ to the $d$-dimensional truncated multivariate Poisson distribution
`multivariatePoissonMeasure d d' (scaledGenRate γ m)`. -/
noncomputable def poissonChannelKernel (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    Kernel ℝ (Fin d → ℕ) where
  toFun m := multivariatePoissonMeasure d d' (scaledGenRate γ m)
  measurable' := (measurable_multivariatePoissonMeasure d d').comp (measurable_scaledGenRate γ)

/-- Definitional evaluation of `poissonChannelKernel`. -/
@[simp, grind =]
theorem poissonChannelKernel_apply (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) (m : ℝ) :
    poissonChannelKernel d d' γ m = multivariatePoissonMeasure d d' (scaledGenRate γ m) := by
  rfl

/-- `poissonChannelKernel d d' γ` is a Markov kernel. -/
instance instIsMarkovKernelPoissonChannelKernel (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    IsMarkovKernel (poissonChannelKernel d d' γ) :=
  ⟨fun m ↦ by rw [poissonChannelKernel_apply]; infer_instance⟩

/-- The observed channel `poissonChannelKernel` is the pushforward of `poissonGenKernel` under the
incidence matrix map $\mathbf{y}^g \mapsto A \mathbf{y}^g$. -/
theorem poissonChannelKernel_eq_map (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    poissonChannelKernel d d' γ = (poissonGenKernel d d' γ).map (applyIncidenceMatrix d d') := by
  ext m : 1
  rw [Kernel.map_apply _ Measurable.of_discrete, poissonChannelKernel_apply,
    poissonGenKernel_apply, multivariatePoissonMeasure_def]

/-! ### 2. Posterior independence of generators given $\mathbf{Y} = A \mathbf{Y}^g$ -/

/-- The $m$-independent generator factorial weight
$D(\gamma, \mathbf{y}^g) = \prod_\alpha \frac{\gamma_\alpha^{y_\alpha^g}}{y_\alpha^g!}$
from `\label{eq:p(yg|X):2}`. -/
noncomputable def genWeightD {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (yg : GenIdx d d' → ℕ) : ℝ :=
  ∏ α : GenIdx d d', ((γ α : ℝ) ^ yg α / (yg α).factorial)

/-- Definitional unfolding of `genWeightD`. -/
theorem genWeightD_def {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (yg : GenIdx d d' → ℕ) :
    genWeightD γ yg = ∏ α : GenIdx d d', ((γ α : ℝ) ^ yg α / (yg α).factorial) := by
  rfl

/-- `genWeightD γ yg` is nonnegative. -/
theorem genWeightD_nonneg {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (yg : GenIdx d d' → ℕ) :
    0 ≤ genWeightD γ yg := by
  rw [genWeightD_def]
  exact Finset.prod_nonneg fun _ _ ↦ by positivity

/-- The $m$-independent fiber weight
$B(\gamma, \mathbf{y}) = \sum_{\mathbf{y}^g \in \mathcal{S}_{\mathbf{y}}} D(\gamma, \mathbf{y}^g)$
accumulating all generator realizations with $A \mathbf{y}^g = \mathbf{y}$. -/
noncomputable def fiberWeightB {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (y : Fin d → ℕ) : ℝ :=
  ∑ yg ∈ generatorFiberFinset d d' y, genWeightD γ yg

/-- Definitional unfolding of `fiberWeightB`. -/
theorem fiberWeightB_def {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (y : Fin d → ℕ) :
    fiberWeightB γ y = ∑ yg ∈ generatorFiberFinset d d' y, genWeightD γ yg := by
  rfl

/-- `fiberWeightB γ y` is nonnegative. -/
theorem fiberWeightB_nonneg {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0) (y : Fin d → ℕ) :
    0 ≤ fiberWeightB γ y := by
  rw [fiberWeightB_def]
  exact Finset.sum_nonneg fun _ _ ↦ genWeightD_nonneg γ _

/-- Weighted degree-sum factorization of the generator PMF $P(\mathbf{Y}^g = \mathbf{y}^g \mid M =
m)$ for $m \ge 0$:
$$P(\mathbf{Y}^g = \mathbf{y}^g \mid M = m) = e^{-\mathbf{1}^T \boldsymbol{\Lambda}(m)}
  m^{\sum_\alpha |\alpha| y_\alpha^g} D(\gamma, \mathbf{y}^g).$$ -/
theorem generatorPoissonMeasure_scaledGenRate_real_singleton_eq_sum_card {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 ≤ m) (yg : GenIdx d d' → ℕ) :
    (generatorPoissonMeasure d d' (scaledGenRate γ m)).real {yg} =
      Real.exp (- ∑ α : GenIdx d d', (scaledGenRate γ m α : ℝ)) *
        m ^ (∑ α : GenIdx d d', α.1.card * yg α) * genWeightD γ yg := by
  rw [generatorPoissonMeasure_real_singleton, genWeightD_def, mul_assoc]
  congr 1
  have hterm : ∀ α : GenIdx d d',
      ((scaledGenRate γ m α : ℝ) ^ yg α / (yg α).factorial) =
        m ^ (α.1.card * yg α) * ((γ α : ℝ) ^ yg α / (yg α).factorial) := by
    intro α
    rw [coe_scaledGenRate_of_nonneg γ hm α, mul_pow, ← pow_mul]
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Incidence-sum factorization of the generator PMF $P(\mathbf{Y}^g = \mathbf{y}^g \mid M = m)$
for $m \ge 0$ using $\mathbf{1}^T A \mathbf{y}^g = \sum_\alpha |\alpha| y_\alpha^g$:
$$P(\mathbf{Y}^g = \mathbf{y}^g \mid M = m) = e^{-\mathbf{1}^T \boldsymbol{\Lambda}(m)}
  m^{\mathbf{1}^T A \mathbf{y}^g} D(\gamma, \mathbf{y}^g).$$ -/
theorem generatorPoissonMeasure_scaledGenRate_real_singleton {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 ≤ m) (yg : GenIdx d d' → ℕ) :
    (generatorPoissonMeasure d d' (scaledGenRate γ m)).real {yg} =
      Real.exp (- ∑ α : GenIdx d d', (scaledGenRate γ m α : ℝ)) *
        m ^ (∑ l : Fin d, applyIncidenceMatrix d d' yg l) * genWeightD γ yg := by
  rw [sum_applyIncidenceMatrix, generatorPoissonMeasure_scaledGenRate_real_singleton_eq_sum_card
    γ hm yg]

/-- Exact factorization of the observed multivariate Poisson PMF
$P(\mathbf{Y} = \mathbf{y} \mid M = m)$ for $m \ge 0$:
$$P(\mathbf{Y} = \mathbf{y} \mid M = m) = e^{-\mathbf{1}^T \boldsymbol{\Lambda}(m)}
  m^{\mathbf{1}^T \mathbf{y}} B(\gamma, \mathbf{y}).$$ -/
theorem multivariatePoissonMeasure_scaledGenRate_real_singleton {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 ≤ m) (y : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' (scaledGenRate γ m)).real {y} =
      Real.exp (- ∑ α : GenIdx d d', (scaledGenRate γ m α : ℝ)) *
        m ^ (∑ l : Fin d, y l) * fiberWeightB γ y := by
  rw [multivariatePoissonMeasure_real_singleton_eq_sum_fiber, fiberWeightB_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun yg hyg ↦ ?_
  rw [generatorPoissonMeasure_scaledGenRate_real_singleton γ hm yg,
    (mem_generatorFiberFinset_iff d d' y yg).mp hyg]

/-- When $1 \le d'$ and all main-effect SNRs $\gamma_{\{i\}}$ are strictly positive, the fiber
weight $B(\gamma, \mathbf{y})$ equals $\left(\prod_{i=1}^d \gamma_{\{i\}}^{y_i}\right)$ times the
$m$-cancelled higher-order constraint sum over $C(\mathbf{y})$. -/
theorem fiberWeightB_eq_higherConstraint_sum {d d' : ℕ} (hd' : 1 ≤ d')
    (γ : GenIdx d d' → ℝ≥0) (hγ : ∀ i : Fin d, 0 < γ (singletonGenIdx hd' i))
    (y : Fin d → ℕ) :
    fiberWeightB γ y =
      (∏ i : Fin d, (γ (singletonGenIdx hd' i) : ℝ) ^ y i) *
        ∑ y' ∈ higherConstraintFinset d d' y,
          (∏ α : HigherGenIdx d d',
            ((γ (coeHigherGenIdx α) : ℝ) /
              ∏ i ∈ α.1, (γ (singletonGenIdx hd' i) : ℝ)) ^ y' α) *
          multivariatePoissonQ d d' y y' := by
  have h1 := multivariatePoissonMeasure_scaledGenRate_real_singleton γ zero_le_one y
  simp only [scaledGenRate_one, one_pow, mul_one] at h1
  have h2 := multivariatePoissonMeasure_real_singleton_eq_closed_form hd' γ hγ y
  rw [h1, mul_assoc] at h2
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h2

/-- Higher-order cancelled closed-form PMF of $P(\mathbf{Y} = \mathbf{y} \mid M = m)$ for $m \ge 0$,
$1 \le d'$, and positive main-effect SNRs: $m$ cancels completely
inside every higher-order ratio $\frac{\gamma_\alpha m^{|\alpha|}}{\prod_{i \in \alpha} \gamma_i
m} = \frac{\gamma_\alpha}{\prod_{i \in \alpha} \gamma_i}$. -/
theorem multivariatePoissonMeasure_scaledGenRate_eq_higherConstraint_sum {d d' : ℕ} (hd' : 1 ≤ d')
    (γ : GenIdx d d' → ℝ≥0) (hγ : ∀ i : Fin d, 0 < γ (singletonGenIdx hd' i))
    {m : ℝ} (hm : 0 ≤ m) (y : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' (scaledGenRate γ m)).real {y} =
      Real.exp (- ∑ α : GenIdx d d', (scaledGenRate γ m α : ℝ)) *
        (∏ i : Fin d, ((γ (singletonGenIdx hd' i) : ℝ) * m) ^ y i) *
        ∑ y' ∈ higherConstraintFinset d d' y,
          (∏ α : HigherGenIdx d d',
            ((γ (coeHigherGenIdx α) : ℝ) /
              ∏ i ∈ α.1, (γ (singletonGenIdx hd' i) : ℝ)) ^ y' α) *
          multivariatePoissonQ d d' y y' := by
  rw [multivariatePoissonMeasure_scaledGenRate_real_singleton γ hm y,
    fiberWeightB_eq_higherConstraint_sum hd' γ hγ y]
  have hprod :
      ∏ i : Fin d, ((γ (singletonGenIdx hd' i) : ℝ) * m) ^ y i =
        (∏ i : Fin d, (γ (singletonGenIdx hd' i) : ℝ) ^ y i) * m ^ (∑ i : Fin d, y i) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

/-- For $m > 0$, the singleton event $\{\mathbf{y}\}$ has zero probability under
`multivariatePoissonMeasure d d' (scaledGenRate γ m)` if and only if $B(\gamma, \mathbf{y}) = 0$. -/
theorem multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 < m) (y : Fin d → ℕ) :
    multivariatePoissonMeasure d d' (scaledGenRate γ m) {y} = 0 ↔ fiberWeightB γ y = 0 := by
  rw [← measureReal_eq_zero_iff,
    multivariatePoissonMeasure_scaledGenRate_real_singleton γ hm.le y, mul_eq_zero]
  have hpos : 0 < Real.exp (- ∑ α : GenIdx d d', (scaledGenRate γ m α : ℝ)) *
      m ^ (∑ l : Fin d, y l) :=
    mul_pos (Real.exp_pos _) (pow_pos hm _)
  exact ⟨fun h ↦ h.resolve_left hpos.ne', fun h ↦ Or.inr h⟩

/-- For $m > 0$, nullity of $\{\mathbf{y}\}$ under `multivariatePoissonMeasure d d' (scaledGenRate γ
m)` is independent of $m$. -/
theorem multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff_unscaled {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 < m) (y : Fin d → ℕ) :
    multivariatePoissonMeasure d d' (scaledGenRate γ m) {y} = 0 ↔
      multivariatePoissonMeasure d d' γ {y} = 0 := by
  have h1 := multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff γ zero_lt_one y
  rw [scaledGenRate_one] at h1
  rw [multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff γ hm y, h1]

private lemma generatorPoissonMeasure_preimage_singleton {d d' : ℕ}
    (Λ : GenIdx d d' → ℝ≥0) (y : Fin d → ℕ) :
    generatorPoissonMeasure d d' Λ (applyIncidenceMatrix d d' ⁻¹' {y}) =
      multivariatePoissonMeasure d d' Λ {y} := by
  rw [multivariatePoissonMeasure_def, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton y)]

/-- Explicit Bayes-rule posterior PMF of $\mathbf{Y}^g$ given $A \mathbf{Y}^g = \mathbf{y}$ and
$M = m > 0$ when $B(\gamma, \mathbf{y}) \ne 0$ (`\label{eq:pyg|X:0}`–`\label{eq:p(yg|X):5}`):
both $e^{-\mathbf{1}^T \boldsymbol{\Lambda}(m)}$ and $m^{\mathbf{1}^T A \mathbf{y}^g} =
m^{\mathbf{1}^T \mathbf{y}}$ cancel, leaving $\frac{D(\gamma, \mathbf{y}^g)}{B(\gamma, \mathbf{y})}
\delta_K(\mathbf{y} = A \mathbf{y}^g)$. -/
theorem cond_generatorPoissonMeasure_scaledGenRate_real_singleton {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 < m) {y : Fin d → ℕ}
    (hB : fiberWeightB γ y ≠ 0) (yg : GenIdx d d' → ℕ) :
    (ProbabilityTheory.cond (generatorPoissonMeasure d d' (scaledGenRate γ m))
        (applyIncidenceMatrix d d' ⁻¹' {y})).real {yg} =
      if applyIncidenceMatrix d d' yg = y then genWeightD γ yg / fiberWeightB γ y else 0 := by
  let μ := generatorPoissonMeasure d d' (scaledGenRate γ m)
  let S : Set (GenIdx d d' → ℕ) := applyIncidenceMatrix d d' ⁻¹' {y}
  rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete μ {yg}]
  by_cases hyg : applyIncidenceMatrix d d' yg = y
  · have hinter : S ∩ {yg} = {yg} := by
      ext z
      simp only [S, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hyg, h⟩⟩
    have hμS : μ S = multivariatePoissonMeasure d d' (scaledGenRate γ m) {y} :=
      generatorPoissonMeasure_preimage_singleton (scaledGenRate γ m) y
    simp only [hyg, ↓reduceIte]
    rw [hinter, hμS, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, inv_mul_eq_div,
      generatorPoissonMeasure_scaledGenRate_real_singleton γ hm.le yg,
      multivariatePoissonMeasure_scaledGenRate_real_singleton γ hm.le y, hyg]
    have hc : Real.exp (- ∑ α : GenIdx d d', (scaledGenRate γ m α : ℝ)) *
        m ^ (∑ l : Fin d, y l) ≠ 0 :=
      (mul_pos (Real.exp_pos _) (pow_pos hm _)).ne'
    exact (div_eq_div_iff (mul_ne_zero hc hB) hB).mpr (by ring)
  · have hinter : S ∩ {yg} = ∅ := by
      ext z
      simp only [S, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hz, rfl⟩
      exact hyg hz
    simp only [hyg, ↓reduceIte]
    rw [hinter, measure_empty, mul_zero, ENNReal.toReal_zero]

/-- **Pointwise conditional independence of $M > 0$** (`\label{lemma:poisson:p(yg|y)}`, Appendix
A-B): for every $m > 0$ and $\mathbf{y} \in \mathbb{N}^d$, the conditional distribution of
$\mathbf{Y}^g$ given $A \mathbf{Y}^g = \mathbf{y}$ under rate $\boldsymbol{\Lambda}(m)$ coincides
with the conditional distribution at $m = 1$ (rate $\gamma$). -/
theorem cond_generatorPoissonMeasure_scaledGenRate_eq {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 < m) (y : Fin d → ℕ) :
    ProbabilityTheory.cond (generatorPoissonMeasure d d' (scaledGenRate γ m))
        (applyIncidenceMatrix d d' ⁻¹' {y}) =
      ProbabilityTheory.cond (generatorPoissonMeasure d d' γ)
        (applyIncidenceMatrix d d' ⁻¹' {y}) := by
  by_cases hB : fiberWeightB γ y = 0
  · have hm0 : generatorPoissonMeasure d d' (scaledGenRate γ m)
        (applyIncidenceMatrix d d' ⁻¹' {y}) = 0 := by
      rw [generatorPoissonMeasure_preimage_singleton]
      exact (multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff γ hm y).mpr hB
    have h10 : generatorPoissonMeasure d d' γ (applyIncidenceMatrix d d' ⁻¹' {y}) = 0 := by
      rw [generatorPoissonMeasure_preimage_singleton, ← scaledGenRate_one γ]
      exact (multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff γ zero_lt_one y).mpr hB
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hm0,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h10]
  · have hm_ne : generatorPoissonMeasure d d' (scaledGenRate γ m)
        (applyIncidenceMatrix d d' ⁻¹' {y}) ≠ 0 := by
      rw [generatorPoissonMeasure_preimage_singleton]
      exact mt (multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff γ hm y).mp hB
    have h1_ne : generatorPoissonMeasure d d' γ (applyIncidenceMatrix d d' ⁻¹' {y}) ≠ 0 := by
      rw [generatorPoissonMeasure_preimage_singleton, ← scaledGenRate_one γ]
      exact mt
        (multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff γ zero_lt_one y).mp hB
    have : IsProbabilityMeasure (ProbabilityTheory.cond
        (generatorPoissonMeasure d d' (scaledGenRate γ m))
        (applyIncidenceMatrix d d' ⁻¹' {y})) :=
      ProbabilityTheory.cond_isProbabilityMeasure hm_ne
    have : IsProbabilityMeasure (ProbabilityTheory.cond (generatorPoissonMeasure d d' γ)
        (applyIncidenceMatrix d d' ⁻¹' {y})) :=
      ProbabilityTheory.cond_isProbabilityMeasure h1_ne
    refine Measure.ext_of_singleton fun yg ↦ ?_
    have hreal :
        (ProbabilityTheory.cond (generatorPoissonMeasure d d' (scaledGenRate γ m))
            (applyIncidenceMatrix d d' ⁻¹' {y})).real {yg} =
          (ProbabilityTheory.cond (generatorPoissonMeasure d d' γ)
            (applyIncidenceMatrix d d' ⁻¹' {y})).real {yg} := by
      have h1 := cond_generatorPoissonMeasure_scaledGenRate_real_singleton γ zero_lt_one hB yg
      rw [scaledGenRate_one] at h1
      rw [cond_generatorPoissonMeasure_scaledGenRate_real_singleton γ hm hB yg, h1]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ {yg}),
      ← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.cond (generatorPoissonMeasure d d'
        γ) (applyIncidenceMatrix d d' ⁻¹' {y})) {yg})]
    exact congrArg ENNReal.ofReal hreal

/-- Because every generator index $\alpha \in \mathrm{GenIdx}\ d\ d'$ is nonempty, $A \mathbf{y}^g =
\mathbf{0}$ holds if and only if $\mathbf{y}^g = \mathbf{0}$. -/
@[simp]
theorem applyIncidenceMatrix_eq_zero_iff {d d' : ℕ} (yg : GenIdx d d' → ℕ) :
    applyIncidenceMatrix d d' yg = 0 ↔ yg = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext l; simp [h]⟩
  ext α
  have hle := le_sum_applyIncidenceMatrix yg α
  simp only [h, Pi.zero_apply, Finset.sum_const_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- The $m$-independent Markov posterior kernel $\tilde{Q}(\mathbf{Y}^g \mid \mathbf{Y})$ mapping an
observed count vector $\mathbf{y} \in \mathbb{N}^d$ to the conditional distribution of
$\mathbf{Y}^g$ given $A \mathbf{Y}^g = \mathbf{y}$ at $m = 1$ (defaulting to $\delta_{\mathbf{0}}$
on zero-probability fibers). -/
noncomputable def posteriorGenKernel (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    Kernel (Fin d → ℕ) (GenIdx d d' → ℕ) where
  toFun y :=
    if multivariatePoissonMeasure d d' γ {y} = 0 then Measure.dirac 0
    else ProbabilityTheory.cond (generatorPoissonMeasure d d' γ)
      (applyIncidenceMatrix d d' ⁻¹' {y})
  measurable' := Measurable.of_discrete

/-- Definitional evaluation of `posteriorGenKernel`. -/
theorem posteriorGenKernel_apply (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) (y : Fin d → ℕ) :
    posteriorGenKernel d d' γ y =
      if multivariatePoissonMeasure d d' γ {y} = 0 then Measure.dirac 0
      else ProbabilityTheory.cond (generatorPoissonMeasure d d' γ)
        (applyIncidenceMatrix d d' ⁻¹' {y}) := by
  rfl

/-- `posteriorGenKernel d d' γ` is a Markov kernel. -/
instance instIsMarkovKernelPosteriorGenKernel (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    IsMarkovKernel (posteriorGenKernel d d' γ) :=
  ⟨fun y ↦ by
    rw [posteriorGenKernel_apply]
    split_ifs with h0
    · infer_instance
    · rw [← generatorPoissonMeasure_preimage_singleton] at h0
      exact ProbabilityTheory.cond_isProbabilityMeasure h0⟩

/-- At $\mathbf{y} = \mathbf{0}$, the fiber $\{A \mathbf{y}^g = \mathbf{0}\}$ is the singleton
$\{\mathbf{0}\}$, so `posteriorGenKernel d d' γ 0` is deterministically $\delta_{\mathbf{0}}$. -/
@[simp]
theorem posteriorGenKernel_zero (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    posteriorGenKernel d d' γ 0 = Measure.dirac 0 := by
  rw [posteriorGenKernel_apply]
  split_ifs with h0
  · rfl
  · have hpre : applyIncidenceMatrix d d' ⁻¹' {(0 : Fin d → ℕ)} = {(0 : GenIdx d d' → ℕ)} := by
      ext yg
      simp
    rw [hpre]
    have hμ0 : generatorPoissonMeasure d d' γ {0} ≠ 0 := by
      rwa [← hpre, generatorPoissonMeasure_preimage_singleton]
    refine Measure.ext_of_singleton fun yg ↦ ?_
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, Measure.dirac_apply' _
      MeasurableSet.of_discrete]
    by_cases hyg : yg = 0
    · subst hyg
      rw [inter_self, Set.indicator_of_mem (mem_singleton 0), Pi.one_apply,
        ENNReal.inv_mul_cancel hμ0 (measure_ne_top _ _)]
    · have hinter : ({0} : Set (GenIdx d d' → ℕ)) ∩ {yg} = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, rfl⟩
        exact hyg rfl
      have hnot : (0 : GenIdx d d' → ℕ) ∉ ({yg} : Set (GenIdx d d' → ℕ)) :=
        fun h ↦ hyg (mem_singleton_iff.mp h).symm
      rw [hinter, measure_empty, mul_zero, Set.indicator_of_notMem hnot]

private lemma generatorPoissonMeasure_zero (d d' : ℕ) :
    generatorPoissonMeasure d d' 0 = Measure.dirac 0 := by
  rw [generatorPoissonMeasure_def]
  refine Measure.ext_of_singleton fun yg ↦ ?_
  rw [Measure.pi_singleton, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hyg : yg = 0
  · subst hyg
    rw [Set.indicator_of_mem (mem_singleton 0), Pi.one_apply]
    refine Finset.prod_eq_one fun α _ ↦ ?_
    rw [Pi.zero_apply, poissonMeasure_singleton]
    simp
  · obtain ⟨α, hα⟩ : ∃ α, yg α ≠ 0 := by
      by_contra! h
      exact hyg (funext h)
    have hnot : (0 : GenIdx d d' → ℕ) ∉ ({yg} : Set (GenIdx d d' → ℕ)) :=
      fun h ↦ hyg (mem_singleton_iff.mp h).symm
    rw [Set.indicator_of_notMem hnot]
    refine Finset.prod_eq_zero (Finset.mem_univ α) ?_
    rw [Pi.zero_apply, poissonMeasure_singleton, NNReal.coe_zero, zero_pow hα]
    simp

private lemma compProd_channel_posterior_eq_of_nonneg {d d' : ℕ} (γ : GenIdx d d' → ℝ≥0)
    {m : ℝ} (hm : 0 ≤ m) :
    (poissonChannelKernel d d' γ m).compProd (posteriorGenKernel d d' γ) =
      (poissonGenKernel d d' γ m).map (fun yg ↦ (applyIncidenceMatrix d d' yg, yg)) := by
  rcases eq_or_lt_of_le hm with rfl | hpos
  · have hgen : poissonGenKernel d d' γ 0 = Measure.dirac 0 := by
      rw [poissonGenKernel_apply, scaledGenRate_zero, generatorPoissonMeasure_zero]
    have ha0 : applyIncidenceMatrix d d' 0 = 0 := (applyIncidenceMatrix_eq_zero_iff 0).mpr rfl
    have hchan : poissonChannelKernel d d' γ 0 = Measure.dirac 0 := by
      rw [poissonChannelKernel_eq_map, Kernel.map_apply _ Measurable.of_discrete, hgen,
        Measure.map_dirac' Measurable.of_discrete, ha0]
    rw [hgen, hchan, Measure.map_dirac' Measurable.of_discrete, ha0]
    refine Measure.ext_of_singleton fun ⟨y, yg⟩ ↦ ?_
    have hprod_singleton : ({(y, yg)} : Set ((Fin d → ℕ) × (GenIdx d d' → ℕ))) = {y} ×ˢ {yg} := by
      ext ⟨y', yg'⟩
      simp
    rw [hprod_singleton,
      Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete,
      setLIntegral_congr_fun MeasurableSet.of_discrete
        (g := fun _ ↦ posteriorGenKernel d d' γ y {yg})
        (fun y' hy' ↦ by rw [mem_singleton_iff.mp hy']),
      setLIntegral_const,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)]
    by_cases hy0 : y = 0
    · subst hy0
      rw [posteriorGenKernel_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hyg0 : yg = 0
      · subst hyg0
        simp [Set.indicator]
      · simp [Ne.symm hyg0, Set.indicator]
    · simp [Ne.symm hy0, Set.indicator]
  · let ν := multivariatePoissonMeasure d d' (scaledGenRate γ m)
    refine Measure.ext_of_singleton fun ⟨y, yg⟩ ↦ ?_
    have hprod_singleton : ({(y, yg)} : Set ((Fin d → ℕ) × (GenIdx d d' → ℕ))) = {y} ×ˢ {yg} := by
      ext ⟨y', yg'⟩
      simp
    rw [poissonChannelKernel_apply, poissonGenKernel_apply, hprod_singleton,
      Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete,
      setLIntegral_congr_fun MeasurableSet.of_discrete
        (g := fun _ ↦ posteriorGenKernel d d' γ y {yg})
        (fun y' hy' ↦ by rw [mem_singleton_iff.mp hy']),
      setLIntegral_const, mul_comm,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hpre :
        (fun z : GenIdx d d' → ℕ ↦ (applyIncidenceMatrix d d' z, z)) ⁻¹' ({y} ×ˢ {yg}) =
          (applyIncidenceMatrix d d' ⁻¹' {y}) ∩ {yg} := by
      ext z
      simp
    rw [hpre]
    by_cases hν0 : ν {y} = 0
    · rw [hν0, zero_mul]
      symm
      rw [← nonpos_iff_eq_zero]
      exact (measure_mono inter_subset_left).trans
        (by rw [generatorPoissonMeasure_preimage_singleton]; exact hν0.le)
    · have hγ0 : multivariatePoissonMeasure d d' γ {y} ≠ 0 :=
        mt (multivariatePoissonMeasure_scaledGenRate_singleton_eq_zero_iff_unscaled γ hpos y).mpr
          hν0
      rw [posteriorGenKernel_apply]
      simp only [hγ0, ↓reduceIte]
      rw [← cond_generatorPoissonMeasure_scaledGenRate_eq γ hpos y,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        generatorPoissonMeasure_preimage_singleton]
      exact ENNReal.mul_inv_cancel_left hν0 (measure_ne_top ν {y})

/-- For every $m \ge 0$, composing `posteriorGenKernel d d' γ` with `poissonChannelKernel d d' γ`
recovers the generator law `poissonGenKernel d d' γ m`. -/
theorem posteriorGenKernel_comp_poissonChannelKernel_of_nonneg {d d' : ℕ}
    (γ : GenIdx d d' → ℝ≥0) {m : ℝ} (hm : 0 ≤ m) :
    (posteriorGenKernel d d' γ ∘ₖ poissonChannelKernel d d' γ) m =
      poissonGenKernel d d' γ m := by
  have h := congrArg Measure.snd (compProd_channel_posterior_eq_of_nonneg γ hm)
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete] at h
  have hid : (Prod.snd ∘ fun yg : GenIdx d d' → ℕ ↦ (applyIncidenceMatrix d d' yg, yg)) = id :=
    rfl
  rw [hid, Measure.map_id] at h
  simpa [Kernel.comp_apply] using h

/-- The joint distribution of $(M, \mathbf{Y}, \mathbf{Y}^g) = (M, A \mathbf{Y}^g, \mathbf{Y}^g)$
when $M \sim \mu_M$ and $\mathbf{Y}^g \mid M \sim \mathrm{poissonGenKernel}\ d\ d'\ \gamma$. -/
noncomputable def jointGenObsMeasure (μM : Measure ℝ) (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    Measure (ℝ × (Fin d → ℕ) × (GenIdx d d' → ℕ)) :=
  (μM.compProd (poissonGenKernel d d' γ)).map (fun p ↦ (p.1, applyIncidenceMatrix d d' p.2, p.2))

/-- Definitional unfolding of `jointGenObsMeasure`. -/
theorem jointGenObsMeasure_def (μM : Measure ℝ) (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    jointGenObsMeasure μM d d' γ =
      (μM.compProd (poissonGenKernel d d' γ)).map
        (fun p ↦ (p.1, applyIncidenceMatrix d d' p.2, p.2)) := by
  rfl

/-- `jointGenObsMeasure` is a probability measure whenever $\mu_M$ is a probability measure. -/
instance instIsProbabilityMeasureJointGenObsMeasure (μM : Measure ℝ) [IsProbabilityMeasure μM]
    (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    IsProbabilityMeasure (jointGenObsMeasure μM d d' γ) := by
  rw [jointGenObsMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The $(M, \mathbf{Y})$-marginal of `jointGenObsMeasure μM d d' γ` equals
`μM.compProd (poissonChannelKernel d d' γ)`. -/
@[simp]
theorem marginalMY_jointGenObsMeasure (μM : Measure ℝ) [SFinite μM] (d d' : ℕ)
    (γ : GenIdx d d' → ℝ≥0) :
    marginalMY (jointGenObsMeasure μM d d' γ) = μM.compProd (poissonChannelKernel d d' γ) := by
  rw [marginalMY_def, jointGenObsMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    poissonChannelKernel_eq_map]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply hs]
  refine lintegral_congr fun m ↦ ?_
  rw [Kernel.map_apply' _ Measurable.of_discrete _ (hs.preimage (measurable_prodMk_left))]
  rfl

/-- The $(M, \mathbf{Y}^g)$-marginal of `jointGenObsMeasure μM d d' γ` equals
`μM.compProd (poissonGenKernel d d' γ)`. -/
@[simp]
theorem marginalMZ_jointGenObsMeasure (μM : Measure ℝ) (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    marginalMZ (jointGenObsMeasure μM d d' γ) = μM.compProd (poissonGenKernel d d' γ) := by
  rw [marginalMZ_def, jointGenObsMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- **Joint Markov chain representation of $(M, A \mathbf{Y}^g, \mathbf{Y}^g)$**: for any
`SFinite` prior $\mu_M$ supported on $[0, \infty)$, the
true joint law of $(M, A \mathbf{Y}^g, \mathbf{Y}^g)$ equals the 3-stage Markov chain coupling
generated from $(M, \mathbf{Y})$ by `posteriorGenKernel d d' γ`. -/
theorem jointGenObsMeasure_eq_markovChainCoupling {μM : Measure ℝ} [SFinite μM]
    (hM : μM {m : ℝ | m < 0} = 0) (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    jointGenObsMeasure μM d d' γ =
      markovChainCoupling (μM.compProd (poissonChannelKernel d d' γ))
        (posteriorGenKernel d d' γ) := by
  ext s hs
  rw [jointGenObsMeasure_def, markovChainCoupling_def,
    Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hs.preimage (by fun_prop)))]
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ m ∂μM, 0 ≤ m := by
    rw [ae_iff]
    simpa [not_le] using hM
  filter_upwards [hae] with m hm
  have hslice : MeasurableSet (Prod.mk m ⁻¹' s) := hs.preimage measurable_prodMk_left
  have hlhs :
      poissonGenKernel d d' γ m
          (Prod.mk m ⁻¹' ((fun p : ℝ × (GenIdx d d' → ℕ) ↦
            (p.1, applyIncidenceMatrix d d' p.2, p.2)) ⁻¹' s)) =
        ((poissonGenKernel d d' γ m).map
          (fun yg ↦ (applyIncidenceMatrix d d' yg, yg))) (Prod.mk m ⁻¹' s) := by
    rw [Measure.map_apply Measurable.of_discrete hslice]
    rfl
  rw [hlhs, ← compProd_channel_posterior_eq_of_nonneg γ hm, Measure.compProd_apply hslice]
  rfl

/-- **Generator posterior Markov chain property**: when
$\mu_M((-\infty, 0)) = 0$, the joint distribution of $(M, A \mathbf{Y}^g, \mathbf{Y}^g)$ forms a
Markov chain $M \to \mathbf{Y} \to \mathbf{Y}^g$. -/
theorem isMarkovChainMYZ_jointGenObsMeasure {μM : Measure ℝ} [SFinite μM]
    (hM : μM {m : ℝ | m < 0} = 0) (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    IsMarkovChainMYZ (jointGenObsMeasure μM d d' γ) := by
  rw [jointGenObsMeasure_eq_markovChainCoupling hM d d' γ]
  exact isMarkovChainMYZ_markovChainCoupling _ _

/-- Positive-input specialization matching the literal assumption $P(M \le 0) = 0$ in
`\label{lemma:poisson:p(yg|y)}`: $M \to \mathbf{Y} \to \mathbf{Y}^g$ forms a Markov chain and
$I(M; \mathbf{Y}^g \mid \mathbf{Y}) = 0$. -/
theorem isMarkovChainMYZ_jointGenObsMeasure_of_le_zero {μM : Measure ℝ} [IsProbabilityMeasure μM]
    (hM : μM {m : ℝ | m ≤ 0} = 0) (d d' : ℕ) (γ : GenIdx d d' → ℝ≥0) :
    IsMarkovChainMYZ (jointGenObsMeasure μM d d' γ) ∧
      condMutualInfoMZ (jointGenObsMeasure μM d d' γ) = 0 ∧
      condMutualInfoMZReal (jointGenObsMeasure μM d d' γ) = 0 := by
  have hM' : μM {m : ℝ | m < 0} = 0 :=
    measure_mono_null (fun _ (hm : _ < (0 : ℝ)) ↦ le_of_lt hm) hM
  have hmc := isMarkovChainMYZ_jointGenObsMeasure hM' d d' γ
  exact ⟨hmc, condMutualInfoMZ_eq_zero_of_isMarkovChainMYZ hmc,
    condMutualInfoMZReal_eq_zero_of_isMarkovChainMYZ hmc⟩

end Papers.arxiv_2305_07013

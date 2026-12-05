module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Core Definitions for Hybrid Mutual Information Estimation

Foundational measure-theoretic definitions and basic API for Federici, Ruhe, and Forré
(`arXiv:2306.00608v1`), formulating variational mutual information lower bounds, exponential critic
tilting, unnormalized KL (Donsker–Varadhan) objectives, Fenchel-dual objectives, conditional
generative proposals, and Predictive Quantization proposals on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2306_00608.variationalMILowerBound`: the variational mutual information lower
  bound $I_q(P, Q) = \mathbb{E}_P[\log(dQ / d(P_X \otimes P_Y))]$.
* `Papers.arxiv_2306_00608.criticPartition`: the critic normalization constant
  $Z_f(R) = \mathbb{E}_R[e^f]$.
* `Papers.arxiv_2306_00608.criticTilt`: the critic-tilted variational distribution
  $Q = R.\mathrm{tilted}\,f$ with density $e^f / Z_f(R)$ with respect to $R$.
* `Papers.arxiv_2306_00608.unnormKL`: the Donsker–Varadhan / unnormalized KL objective
  $\mathrm{KL}_f(P \Vert R) = \mathbb{E}_P[f] - \log \mathbb{E}_R[e^f]$.
* `Papers.arxiv_2306_00608.fenchelDualKL`: the Fenchel-dual / NWJ objective
  $\mathbb{E}_P[f] - \mathbb{E}_R[e^f] + 1$.
* `Papers.arxiv_2306_00608.condProposal`: the conditional generative proposal
  $r_{\mathbf{x}}(\mathbf{x}, \mathbf{y}) = p(\mathbf{x}) r(\mathbf{y} \mid \mathbf{x})$.
* `Papers.arxiv_2306_00608.pqProposal`: the Predictive Quantization proposal
  $r_Q(\mathbf{x}, \mathbf{y}) = p(\mathbf{x}) p(\mathbf{y} \mid Q(\mathbf{x}))$ constructed via
  `MeasureTheory.Measure.fitLaw`.

## Source correspondence

* `sections/introduction.tex` (`eq:mi_lbound`): `variationalMILowerBound`.
* `sections/mutual_information.tex` (`eq:general_bound`, `eq:kl_dual`, `eq:I_r`,
  `sec:predictive_quantization`): `criticPartition`, `criticTilt`, `unnormKL`, `fenchelDualKL`,
  `condProposal`, `pqProposal`.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_00608

section VariationalDefinitions

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The **variational mutual information lower bound** $I_q(P, Q)$ of a joint distribution $Q$
with respect to a target joint distribution $P$ on $\alpha \times \beta$, defined as
$\mathbb{E}_P[\log(dQ / d(P_X \otimes P_Y))]$. -/
noncomputable def variationalMILowerBound (P Q : Measure (α × β)) : ℝ :=
  ∫ z, llr Q (P.fst.prod P.snd) z ∂P

/-- Definitional unfolding of `variationalMILowerBound`. -/
theorem variationalMILowerBound_def (P Q : Measure (α × β)) :
    variationalMILowerBound P Q = ∫ z, llr Q (P.fst.prod P.snd) z ∂P := by
  rw [variationalMILowerBound]

/-- At the true joint distribution $Q = P$, `variationalMILowerBound P P` equals the real-valued
mutual information `(mutualInfo P).toReal` whenever $P \ll P_X \otimes P_Y$. -/
theorem variationalMILowerBound_self (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hac : P ≪ P.fst.prod P.snd) :
    variationalMILowerBound P P = (mutualInfo P).toReal := by
  rw [variationalMILowerBound_def, mutualInfo_def,
    toReal_klDiv_of_measure_eq hac (by simp)]

/-- At the independent product of marginals $Q = P_X \otimes P_Y$, the variational lower bound
vanishes whenever $P \ll P_X \otimes P_Y$. -/
theorem variationalMILowerBound_prod_marginals (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hac : P ≪ P.fst.prod P.snd) :
    variationalMILowerBound P (P.fst.prod P.snd) = 0 := by
  rw [variationalMILowerBound_def, integral_congr_ae (hac.ae_eq (llr_self (P.fst.prod P.snd)))]
  simp

/-- The **critic normalization constant** $Z_f(R) = \mathbb{E}_R[e^f]$ for a proposal measure $R$
and measurable critic $f : \gamma \to \mathbb{R}$. -/
noncomputable def criticPartition (R : Measure γ) (f : γ → ℝ) : ℝ :=
  ∫ z, Real.exp (f z) ∂R

/-- Definitional unfolding of `criticPartition`. -/
theorem criticPartition_def (R : Measure γ) (f : γ → ℝ) :
    criticPartition R f = ∫ z, Real.exp (f z) ∂R := by
  rw [criticPartition]

/-- `criticPartition R f` coincides with `ProbabilityTheory.gibbsPartition R (-f)`. -/
theorem criticPartition_eq_gibbsPartition (R : Measure γ) (f : γ → ℝ) :
    criticPartition R f = gibbsPartition R (fun z ↦ -f z) := by
  rw [criticPartition_def, gibbsPartition_eq_integral]
  simp only [neg_neg]

/-- For a probability measure $R$ and $R$-integrable $e^f$, the normalization constant $Z_f(R)$ is
strictly positive. -/
theorem criticPartition_pos {R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hint : Integrable (fun z ↦ Real.exp (f z)) R) :
    0 < criticPartition R f := by
  rw [criticPartition_def]
  exact integral_exp_pos hint

/-- Shifting a critic $f$ by an additive constant $k$ scales $Z_f(R)$ by $e^k$. -/
theorem criticPartition_add_const (R : Measure γ) (f : γ → ℝ) (k : ℝ) :
    criticPartition R (fun z ↦ f z + k) = Real.exp k * criticPartition R f := by
  rw [criticPartition_def, criticPartition_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Real.exp_add, mul_comm]

/-- For a constant critic $f(z) = k$ under a probability measure $R$, $Z_f(R) = e^k$. -/
@[simp]
theorem criticPartition_const (R : Measure γ) [IsProbabilityMeasure R] (k : ℝ) :
    criticPartition R (fun _ ↦ k) = Real.exp k := by
  rw [criticPartition_def, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The **critic-tilted distribution** $Q = R.\mathrm{tilted}\,f$ obtained by reweighting a proposal
measure $R$ by $e^f / Z_f(R)$. -/
noncomputable def criticTilt (R : Measure γ) (f : γ → ℝ) : Measure γ :=
  R.tilted f

/-- Definitional unfolding of `criticTilt`. -/
theorem criticTilt_def (R : Measure γ) (f : γ → ℝ) :
    criticTilt R f = R.tilted f := by
  rw [criticTilt]

/-- `criticTilt R f` coincides with `ProbabilityTheory.gibbsPosterior R (-f)`. -/
theorem criticTilt_eq_gibbsPosterior (R : Measure γ) (f : γ → ℝ) :
    criticTilt R f = gibbsPosterior R (fun z ↦ -f z) := by
  rw [criticTilt_def, gibbsPosterior_eq_tilted]
  simp only [neg_neg]

/-- Shifting a critic $f$ by an additive constant $k$ leaves `criticTilt R f` invariant. -/
theorem criticTilt_add_const (R : Measure γ) (f : γ → ℝ) (k : ℝ) :
    criticTilt R (fun z ↦ f z + k) = criticTilt R f := by
  rw [criticTilt_eq_gibbsPosterior, criticTilt_eq_gibbsPosterior]
  have h : (fun z ↦ -(f z + k)) = (fun z ↦ -f z - k) := by
    ext z
    ring
  rw [h, gibbsPosterior_sub_const]

/-- A constant critic $f(z) = k$ leaves a probability measure $R$ invariant under `criticTilt`. -/
@[simp]
theorem criticTilt_const (R : Measure γ) [IsProbabilityMeasure R] (k : ℝ) :
    criticTilt R (fun _ ↦ k) = R := by
  have h : (fun _ : γ ↦ k) = (fun _ : γ ↦ (0 : ℝ) + k) := by
    ext
    ring
  rw [h, criticTilt_add_const, criticTilt_def]
  exact tilted_zero R

/-- When $R$ is a probability measure and $e^f$ is $R$-integrable, `criticTilt R f` is a
probability measure. -/
theorem isProbabilityMeasure_criticTilt {R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hint : Integrable (fun z ↦ Real.exp (f z)) R) :
    IsProbabilityMeasure (criticTilt R f) := by
  rw [criticTilt_def]
  exact isProbabilityMeasure_tilted hint

/-- `criticTilt R f` is always absolutely continuous with respect to $R$. -/
theorem criticTilt_absolutelyContinuous (R : Measure γ) (f : γ → ℝ) :
    criticTilt R f ≪ R := by
  rw [criticTilt_def]
  exact tilted_absolutelyContinuous R f

/-- When $e^f$ is $R$-integrable, $R$ is also absolutely continuous with respect to
`criticTilt R f`. -/
theorem absolutelyContinuous_criticTilt {R : Measure γ} {f : γ → ℝ}
    (hint : Integrable (fun z ↦ Real.exp (f z)) R) :
    R ≪ criticTilt R f := by
  rw [criticTilt_def]
  exact absolutelyContinuous_tilted hint

/-- The Radon–Nikodym derivative of `criticTilt R f` with respect to $R$ equals
$e^{f(z)} / Z_f(R)$ $R$-almost everywhere when $R$ is $\sigma$-finite and $f$ is
$R$-almost-everywhere measurable. -/
theorem rnDeriv_criticTilt_ae (R : Measure γ) [SigmaFinite R] {f : γ → ℝ}
    (hf : AEMeasurable f R) :
    (criticTilt R f).rnDeriv R =ᵐ[R]
      fun z ↦ ENNReal.ofReal (Real.exp (f z) / criticPartition R f) := by
  rw [criticTilt_def, criticPartition_def]
  exact rnDeriv_tilted_left_self hf

/-- The log-likelihood ratio $\log(d(\mathrm{criticTilt}\,R\,f)/dR)(z)$ equals
$f(z) - \log Z_f(R)$ $R$-almost everywhere for a $\sigma$-finite measure $R$ with $R$-integrable
$e^f$. -/
theorem llr_criticTilt_ae {R : Measure γ} [SigmaFinite R] {f : γ → ℝ}
    (hint : Integrable (fun z ↦ Real.exp (f z)) R) :
    llr (criticTilt R f) R =ᵐ[R] fun z ↦ f z - Real.log (criticPartition R f) := by
  rw [criticTilt_def, criticPartition_def]
  exact log_rnDeriv_tilted_left_self hint

/-- The **unnormalized KL (Donsker–Varadhan) objective**
$\mathrm{KL}_f(P \Vert R) = \mathbb{E}_P[f] - \log \mathbb{E}_R[e^f]$. -/
noncomputable def unnormKL (P R : Measure γ) (f : γ → ℝ) : ℝ :=
  ∫ z, f z ∂P - Real.log (criticPartition R f)

/-- Definitional unfolding of `unnormKL`. -/
theorem unnormKL_def (P R : Measure γ) (f : γ → ℝ) :
    unnormKL P R f = ∫ z, f z ∂P - Real.log (criticPartition R f) := by
  rw [unnormKL]

/-- For any constant critic $f(z) = k$ and probability measures $P, R$, `unnormKL P R` vanishes. -/
@[simp]
theorem unnormKL_const (P R : Measure γ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (k : ℝ) :
    unnormKL P R (fun _ ↦ k) = 0 := by
  rw [unnormKL_def, integral_const, probReal_univ, smul_eq_mul, one_mul, criticPartition_const,
    Real.log_exp, sub_self]

/-- Shifting a critic $f$ by an additive constant $k$ leaves `unnormKL P R f` invariant. -/
theorem unnormKL_add_const {P R : Measure γ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {f : γ → ℝ} (hfP : Integrable f P) (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) (k : ℝ) :
    unnormKL P R (fun z ↦ f z + k) = unnormKL P R f := by
  have hZ : 0 < criticPartition R f := criticPartition_pos hexpR
  rw [unnormKL_def, unnormKL_def, integral_add hfP (integrable_const k), integral_const,
    probReal_univ, smul_eq_mul, one_mul, criticPartition_add_const,
    Real.log_mul (Real.exp_pos k).ne' hZ.ne', Real.log_exp]
  ring

/-- The **Fenchel-dual / NWJ lower bound objective**
$\mathbb{E}_P[f] - \mathbb{E}_R[e^f] + 1$. -/
noncomputable def fenchelDualKL (P R : Measure γ) (f : γ → ℝ) : ℝ :=
  ∫ z, f z ∂P - criticPartition R f + 1

/-- Definitional unfolding of `fenchelDualKL`. -/
theorem fenchelDualKL_def (P R : Measure γ) (f : γ → ℝ) :
    fenchelDualKL P R f = ∫ z, f z ∂P - criticPartition R f + 1 := by
  rw [fenchelDualKL]

/-- The **conditional generative proposal** $r_{\mathbf{x}} = \mu \otimesₘ \kappa$ combining a
marginal distribution $\mu$ on $\alpha$ with a Markov kernel
$\kappa : \alpha \rightsquigarrow \beta$. -/
noncomputable def condProposal (μ : Measure α) (κ : Kernel α β) : Measure (α × β) :=
  μ ⊗ₘ κ

/-- Definitional unfolding of `condProposal`. -/
theorem condProposal_def (μ : Measure α) (κ : Kernel α β) :
    condProposal μ κ = μ ⊗ₘ κ := by
  rw [condProposal]

/-- The **Predictive Quantization (PQ) proposal**
$r_Q(P, Q) = (P_X \otimes P_Y).\mathrm{fitLaw}\,(Q \times \mathrm{id})\,(P_{(Q(X), Y)})$,
modeling $p(\mathbf{x}) p(\mathbf{y} \mid Q(\mathbf{x}))$ on arbitrary measurable spaces. -/
noncomputable def pqProposal {ι : Type*} [MeasurableSpace ι]
    (P : Measure (α × β)) (Q : α → ι) : Measure (α × β) :=
  (P.fst.prod P.snd).fitLaw (Prod.map Q id) (P.map (Prod.map Q id))

/-- Definitional unfolding of `pqProposal`. -/
theorem pqProposal_def {ι : Type*} [MeasurableSpace ι]
    (P : Measure (α × β)) (Q : α → ι) :
    pqProposal P Q = (P.fst.prod P.snd).fitLaw (Prod.map Q id) (P.map (Prod.map Q id)) := by
  rw [pqProposal]

/-- `pqProposal P Q` is always absolutely continuous with respect to the product of marginals
$P_X \otimes P_Y$. -/
theorem pqProposal_absolutelyContinuous {ι : Type*} [MeasurableSpace ι]
    (P : Measure (α × β)) (Q : α → ι) :
    pqProposal P Q ≪ P.fst.prod P.snd := by
  rw [pqProposal_def]
  exact Measure.fitLaw_absolutelyContinuous

/-- `pqProposal P Q` is a finite measure whenever $P$ is a finite measure. -/
theorem isFiniteMeasure_pqProposal {ι : Type*} [MeasurableSpace ι]
    (P : Measure (α × β)) [IsFiniteMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    IsFiniteMeasure (pqProposal P Q) := by
  rw [pqProposal_def]
  exact Measure.isFiniteMeasure_fitLaw (hQ.prodMap measurable_id)

end VariationalDefinitions

end Papers.arxiv_2306_00608

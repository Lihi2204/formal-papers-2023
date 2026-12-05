module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Random-Energy Secret Sharing via Extreme Synergy", arXiv:2309.14047 (v1),
   https://arxiv.org/abs/2309.14047v1, DOI: https://doi.org/10.1103/PhysRevLett.133.257401.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GibbsBoltzmann

import Mathlib.Data.Finset.Sort

/-!
# Finite-Spin Random-Energy Model, Bit Entropies, and Subsystem Monotonicity

Foundational definitions and finite-system information-theoretic identities for the random-energy
model (REM) on $N$ Ising spins:
1. Spin configurations $\sigma \in \{\mathrm{false}, \mathrm{true}\}^N$ (representing
   $\sigma_i = \pm 1$), critical inverse temperature $\beta_c = 2\sqrt{\ln 2}/J$, and reduced
   temperature $t = \beta_c/\beta$.
2. Canonical Boltzmann–Gibbs partition function $Z(\beta) = \sum_\sigma e^{-\beta E_\sigma}$,
   Gibbs distribution $P(\sigma) = e^{-\beta E_\sigma}/Z(\beta)$, Shannon entropy $S(\sigma)$ in
   bits, and the differential identity
   $S(\sigma) = \log_2 Z(\beta) - \beta \frac{\partial \log_2 Z(\beta)}{\partial \beta}$.
3. Subsystem projections $\sigma_A$ onto spin subsets $A \subseteq \{0, \dots, N-1\}$, marginal
   entropy $S(\sigma_A)$, conditional entropy $S(\sigma_A \mid \sigma_B) = S(\sigma_{A \cup B}) -
   S(\sigma_B)$, mutual information $I(\sigma_A; \sigma_B) = S(\sigma_A) - S(\sigma_A \mid \sigma_B)
   = S(\sigma_A) + S(\sigma_B) - S(\sigma_{A \cup B})$, upper bound
   $I(\sigma_A; \sigma_B) \le \min(S(\sigma_A), S(\sigma_B))$, and data-processing monotonicity
   under adding or removing shares $B_1 \subseteq B_2$.
4. Strict positivity of subsystem entropy $S(\sigma_A) > 0$ for nonempty $A$ and conditional
   entropy $S(\sigma_A \mid \sigma_B) > 0$ whenever $A \not\subseteq B$ at any finite $N$ and
   finite inverse temperature $\beta \in \mathbb{R}$, showing that finite-spin REMs neither freeze
   completely nor achieve exact zero-error secret recovery $I(\secret; \tau^k) = S(\secret)$.

## Main declarations

- `Papers.arxiv_2309_14047.SpinConfig`, `Papers.arxiv_2309_14047.spinSign`,
  `Papers.arxiv_2309_14047.card_spinConfig`, `Papers.arxiv_2309_14047.criticalInvTemp`,
  `Papers.arxiv_2309_14047.reducedTemp`: Ising spin configurations and REM temperature scales.
- `Papers.arxiv_2309_14047.remPartitionFn`, `Papers.arxiv_2309_14047.remLogPartitionFn`,
  `Papers.arxiv_2309_14047.remGibbsPMF`, `Papers.arxiv_2309_14047.remGibbsMeasure`,
  `Papers.arxiv_2309_14047.remEntropyBits`,
  `Papers.arxiv_2309_14047.remEntropyBits_eq_sub_deriv`: finite-spin REM Boltzmann–Gibbs
  ensemble and bit-entropy Legendre formula.
- `Papers.arxiv_2309_14047.subsystemRestrict`,
  `Papers.arxiv_2309_14047.remSubsystemEntropyBits`,
  `Papers.arxiv_2309_14047.remCondEntropyBits`, `Papers.arxiv_2309_14047.remMutualInfoBits`,
  `Papers.arxiv_2309_14047.remSubsystemEntropyBits_univ`,
  `Papers.arxiv_2309_14047.remCondEntropyBits_eq_sub`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_eq_sub_cond`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_eq_add_sub_union`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_nonneg`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_le_min`,
  `Papers.arxiv_2309_14047.remCondEntropyBits_anti_right`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_mono_right`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_eq_zero_of_subset`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_eq_entropy_of_subset`: subsystem entropies,
  chain rules, mutual information bounds, and share-count monotonicity.
- `Papers.arxiv_2309_14047.remSubsystemEntropyBits_pos`,
  `Papers.arxiv_2309_14047.remCondEntropyBits_pos`,
  `Papers.arxiv_2309_14047.remMutualInfoBits_lt_subsystemEntropyBits`: finite-system
  non-freezing and strict gap to exact secret recovery.

## Source correspondence

In `main.tex` (`arXiv:2309.14047v1`):
- `\label{eq:REM}` (lines 77–83): `SpinConfig`, `spinSign`, `card_spinConfig`, `remPartitionFn`,
  `remGibbsPMF`, `remGibbsPMF_apply`, `remGibbsMeasure`.
- `\label{eq:entropy}` and lines 97–110: `criticalInvTemp`, `reducedTemp`,
  `invTemp_div_criticalInvTemp`, `remLogPartitionFn`, `remEntropyBits`,
  `remEntropyBits_eq_sub_deriv`.
- Lines 128–133, 169–173, 190 (`\label{eq:marginal_entropy}`–`\label{eq:info}`):
  `subsystemRestrict`, `remSubsystemEntropyBits`, `remCondEntropyBits`, `remMutualInfoBits`,
  `remSubsystemEntropyBits_univ`, `remCondEntropyBits_eq_sub`, `remMutualInfoBits_eq_sub_cond`,
  `remMutualInfoBits_eq_add_sub_union`, `remMutualInfoBits_nonneg`, `remMutualInfoBits_le_min`.
- `\label{eq:secrecy}`, and Footnotes 5–6 (`\label{Note5}`, lines 219–241, 659–674):
  `remCondEntropyBits_anti_right`,
  `remMutualInfoBits_mono_right`, `remMutualInfoBits_eq_zero_of_subset`,
  `remMutualInfoBits_eq_entropy_of_subset`.
- Lines 278–284: `remSubsystemEntropyBits_pos`, `remCondEntropyBits_pos`,
  `remMutualInfoBits_lt_subsystemEntropyBits`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2309_14047

section SpinConfigurationsAndTemperature

/-- Configuration space $\{\mathrm{false}, \mathrm{true}\}^N$ of $N$ Ising spins. -/
abbrev SpinConfig (N : ℕ) := Fin N → Bool

/-- Mapping a boolean spin $b \in \{\mathrm{false}, \mathrm{true}\}$ to its Ising sign
$\sigma_i \in \{-1, +1\} \subset \mathbb{R}$. -/
def spinSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `spinSign`. -/
lemma spinSign_def (b : Bool) : spinSign b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem spinSign_true : spinSign true = 1 := by rfl

@[simp, grind =]
theorem spinSign_false : spinSign false = -1 := by rfl

/-- Every Ising spin sign squares to $1$. -/
theorem spinSign_sq (b : Bool) : spinSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Every Ising spin sign has absolute value $1$. -/
theorem abs_spinSign (b : Bool) : |spinSign b| = 1 := by
  cases b <;> norm_num

/-- Every Ising spin sign is nonzero. -/
theorem spinSign_ne_zero (b : Bool) : spinSign b ≠ 0 := by
  cases b <;> norm_num

/-- There are $2^N$ Ising spin configurations on $N$ sites. -/
theorem card_spinConfig (N : ℕ) : Fintype.card (SpinConfig N) = 2 ^ N := by
  simp

/-- The number of spin configurations on $N$ sites is strictly positive. -/
theorem card_spinConfig_pos (N : ℕ) : 0 < Fintype.card (SpinConfig N) := by
  rw [card_spinConfig]
  positivity

/-- For $N \ge 1$ spins, there are at least $2$ distinct spin configurations. -/
theorem two_le_card_spinConfig {N : ℕ} (hN : 1 ≤ N) : 2 ≤ Fintype.card (SpinConfig N) := by
  rw [card_spinConfig]
  exact le_self_pow₀ one_le_two (by omega)

/-- Critical inverse temperature $\beta_c = 2\sqrt{\ln 2}/J$ separating the paramagnetic and
frozen phases of the random-energy model. -/
def criticalInvTemp (J : ℝ) : ℝ :=
  2 * Real.sqrt (Real.log 2) / J

/-- Definitional unfolding of `criticalInvTemp`. -/
lemma criticalInvTemp_def (J : ℝ) : criticalInvTemp J = 2 * Real.sqrt (Real.log 2) / J := by rfl

/-- For positive coupling $J > 0$, the critical inverse temperature $\beta_c$ is strictly
positive. -/
theorem criticalInvTemp_pos {J : ℝ} (hJ : 0 < J) : 0 < criticalInvTemp J := by
  rw [criticalInvTemp_def]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Defining relation $\beta_c J = 2\sqrt{\ln 2}$ for nonzero coupling $J \ne 0$. -/
theorem criticalInvTemp_mul {J : ℝ} (hJ : J ≠ 0) :
    criticalInvTemp J * J = 2 * Real.sqrt (Real.log 2) := by
  rw [criticalInvTemp_def, div_mul_cancel₀ _ hJ]

/-- Reduced temperature $t = \beta_c / \beta$ of the random-energy model. -/
def reducedTemp (J β : ℝ) : ℝ :=
  criticalInvTemp J / β

/-- Definitional unfolding of `reducedTemp`. -/
lemma reducedTemp_def (J β : ℝ) : reducedTemp J β = criticalInvTemp J / β := by rfl

/-- For positive coupling $J > 0$ and inverse temperature $\beta > 0$, the reduced temperature
$t = \beta_c / \beta$ is strictly positive. -/
theorem reducedTemp_pos {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) : 0 < reducedTemp J β :=
  div_pos (criticalInvTemp_pos hJ) hβ

/-- Dimensionless inverse temperature ratio $\beta / \beta_c = t^{-1}$ for $J > 0$ and
$\beta > 0$. -/
theorem invTemp_div_criticalInvTemp {J β : ℝ} (_hJ : 0 < J) (_hβ : 0 < β) :
    β / criticalInvTemp J = (reducedTemp J β)⁻¹ := by
  rw [reducedTemp_def, inv_div]

/-- Product identity $\beta t = \beta_c$ for nonzero inverse temperature $\beta \ne 0$. -/
theorem invTemp_mul_reducedTemp (J : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    β * reducedTemp J β = criticalInvTemp J := by
  rw [reducedTemp_def, mul_div_cancel₀ _ hβ]

end SpinConfigurationsAndTemperature

section REMCanonicalEnsemble

/-- Canonical partition function $Z(\beta) = \sum_{\sigma} e^{-\beta E_\sigma}$ of an $N$-spin
energy realization $E : \mathrm{SpinConfig}\,N \to \mathbb{R}$ at inverse temperature $\beta$. -/
def remPartitionFn {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  InformationTheory.partitionFn E β

/-- Definitional unfolding of `remPartitionFn`. -/
lemma remPartitionFn_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remPartitionFn E β = InformationTheory.partitionFn E β := by rfl

/-- Explicit finite-sum expansion $Z(\beta) = \sum_{\sigma} e^{-\beta E_\sigma}$. -/
theorem remPartitionFn_eq_sum {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remPartitionFn E β = ∑ σ : SpinConfig N, Real.exp (-β * E σ) := by rfl

/-- The partition function $Z(\beta)$ is strictly positive for every realization $E$ and every
inverse temperature $\beta \in \mathbb{R}$. -/
theorem remPartitionFn_pos {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    0 < remPartitionFn E β :=
  InformationTheory.partitionFn_pos E β

/-- Natural log-partition function $\ln Z(\beta)$ of an $N$-spin realization $E$ at inverse
temperature $\beta$. -/
def remLogPartitionFn {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  InformationTheory.logPartitionFn E β

/-- Definitional unfolding of `remLogPartitionFn`. -/
lemma remLogPartitionFn_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remLogPartitionFn E β = InformationTheory.logPartitionFn E β := by rfl

/-- Explicit logarithmic expression $\ln Z(\beta) = \log(Z(\beta))$. -/
theorem remLogPartitionFn_eq_log {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remLogPartitionFn E β = Real.log (remPartitionFn E β) := by rfl

/-- Canonical Boltzmann–Gibbs probability mass function $P(\sigma) = e^{-\beta E_\sigma}/Z(\beta)$
on $N$-spin configurations. -/
def remGibbsPMF {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) : PMF (SpinConfig N) :=
  InformationTheory.boltzmannPMF E β

/-- Definitional unfolding of `remGibbsPMF`. -/
lemma remGibbsPMF_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remGibbsPMF E β = InformationTheory.boltzmannPMF E β := by rfl

@[simp, grind =]
theorem remGibbsPMF_apply {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (σ : SpinConfig N) :
    remGibbsPMF E β σ = ENNReal.ofReal (Real.exp (-β * E σ) / remPartitionFn E β) := by rfl

/-- Real-valued Boltzmann weight $P(\sigma) = e^{-\beta E_\sigma} / Z(\beta)$ for a configuration
$\sigma$. -/
theorem remGibbsPMF_toReal_apply {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (σ : SpinConfig N) :
    (remGibbsPMF E β σ).toReal = Real.exp (-β * E σ) / remPartitionFn E β :=
  InformationTheory.boltzmannPMF_toReal_apply E β σ

/-- Every spin configuration $\sigma$ has strictly positive Boltzmann probability $P(\sigma) > 0$
at every finite inverse temperature $\beta \in \mathbb{R}$. -/
theorem remGibbsPMF_apply_pos {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (σ : SpinConfig N) :
    0 < remGibbsPMF E β σ :=
  InformationTheory.boltzmannPMF_apply_pos E β σ

@[simp, grind =]
theorem remGibbsPMF_zero {N : ℕ} (E : SpinConfig N → ℝ) :
    remGibbsPMF E 0 = PMF.uniformFintype (SpinConfig N) :=
  InformationTheory.boltzmannPMF_zero E

/-- Canonical Boltzmann–Gibbs probability measure on `SpinConfig N` associated with
`remGibbsPMF E β`. -/
def remGibbsMeasure {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) : Measure (SpinConfig N) :=
  (remGibbsPMF E β).toMeasure

/-- Definitional unfolding of `remGibbsMeasure`. -/
lemma remGibbsMeasure_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remGibbsMeasure E β = (remGibbsPMF E β).toMeasure := by rfl

/-- The canonical Boltzmann–Gibbs measure `remGibbsMeasure E β` is a probability measure. -/
instance instIsProbabilityMeasureRemGibbsMeasure {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    IsProbabilityMeasure (remGibbsMeasure E β) := by
  rw [remGibbsMeasure_def]
  infer_instance

@[simp, grind =]
theorem remGibbsMeasure_singleton {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (σ : SpinConfig N) :
    remGibbsMeasure E β {σ} = remGibbsPMF E β σ :=
  (remGibbsPMF E β).toMeasure_apply_singleton σ (measurableSet_singleton σ)

/-- Every singleton spin configuration $\{\sigma\}$ has strictly positive probability under
`remGibbsMeasure E β`. -/
theorem remGibbsMeasure_singleton_pos {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (σ : SpinConfig N) :
    0 < remGibbsMeasure E β {σ} := by
  rw [remGibbsMeasure_singleton]
  exact remGibbsPMF_apply_pos E β σ

/-- Total Shannon entropy $S(\sigma)$ in bits of the finite-spin REM at inverse temperature
$\beta$. -/
def remEntropyBits {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) : ℝ :=
  InformationTheory.pmfShannonEntropyBitsReal (remGibbsPMF E β)

/-- Definitional unfolding of `remEntropyBits`. -/
lemma remEntropyBits_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remEntropyBits E β = InformationTheory.pmfShannonEntropyBitsReal (remGibbsPMF E β) := by rfl

/-- Total Shannon entropy $S(\sigma)$ in bits is nonnegative. -/
theorem remEntropyBits_nonneg {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    0 ≤ remEntropyBits E β :=
  InformationTheory.pmfShannonEntropyBitsReal_nonneg _

/-- Total Shannon entropy $S(\sigma)$ in bits never exceeds $N$ bits. -/
theorem remEntropyBits_le_natCast {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remEntropyBits E β ≤ N := by
  have hle := InformationTheory.pmfShannonEntropyBitsReal_le_logb_card (remGibbsPMF E β)
  rw [card_spinConfig] at hle
  push_cast at hle
  rw [Real.logb_pow] at hle
  simpa [remEntropyBits_def, Real.logb_self_eq_one one_lt_two] using hle

@[simp, grind =]
theorem remEntropyBits_zero {N : ℕ} (E : SpinConfig N → ℝ) :
    remEntropyBits E 0 = N := by
  rw [remEntropyBits_def, remGibbsPMF_zero,
    InformationTheory.pmfShannonEntropyBitsReal_uniformFintype, card_spinConfig]
  push_cast
  rw [Real.logb_pow]
  simp

/-- For $N \ge 1$ spins, the total Shannon entropy $S(\sigma)$ in bits is strictly positive at
every finite inverse temperature $\beta \in \mathbb{R}$. -/
theorem remEntropyBits_pos {N : ℕ} (hN : 1 ≤ N) (E : SpinConfig N → ℝ) (β : ℝ) :
    0 < remEntropyBits E β :=
  InformationTheory.pmfShannonEntropyBitsReal_boltzmannPMF_pos (two_le_card_spinConfig hN) E β

/-- **Legendre identity for REM bit entropy**:
$S(\sigma) = \log_2 Z(\beta) - \beta \frac{\partial}{\partial \beta} \log_2 Z(\beta)$. -/
theorem remEntropyBits_eq_sub_deriv {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remEntropyBits E β =
      remLogPartitionFn E β / Real.log 2 -
        β * deriv (fun b ↦ remLogPartitionFn E b / Real.log 2) β :=
  InformationTheory.pmfShannonEntropyBitsReal_boltzmannPMF_eq_sub_deriv E β

end REMCanonicalEnsemble

section SubsystemEntropiesAndMonotonicity

private lemma shannonEntropyRVBitsReal_comp_injective {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hU : AEMeasurable U P) {f : α → β} (hf_inj : Function.Injective f)
    (hf_meas : Measurable f) :
    InformationTheory.shannonEntropyRVBitsReal (f ∘ U) P =
      InformationTheory.shannonEntropyRVBitsReal U P := by
  rw [InformationTheory.shannonEntropyRVBitsReal_def,
    InformationTheory.shannonEntropyRVBitsReal_def,
    InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hU]
  set μ := P.map U
  have hmap : μ.map f = (μ.toPMF.map f).toMeasure := by
    conv_lhs => rw [← μ.toPMF_toMeasure]
    exact PMF.toMeasure_map f μ.toPMF hf_meas
  have hinj : InformationTheory.pmfShannonEntropyReal (μ.toPMF.map f) =
      InformationTheory.pmfShannonEntropyReal μ.toPMF :=
    InformationTheory.pmfShannonEntropyReal_map_of_injective μ.toPMF hf_inj
  rw [hmap, InformationTheory.shannonEntropyReal_toMeasure, hinj,
    ← InformationTheory.shannonEntropyReal_toMeasure, μ.toPMF_toMeasure]

/-- Canonical restriction $\sigma \mapsto \sigma_A$ of an $N$-spin configuration to a subset of
sites $A \subseteq \{0, \dots, N-1\}$ ordered increasingly. -/
def subsystemRestrict {N : ℕ} (A : Finset (Fin N)) (σ : SpinConfig N) : SpinConfig A.card :=
  fun i ↦ σ ((A.orderIsoOfFin rfl) i)

/-- Definitional unfolding of `subsystemRestrict`. -/
lemma subsystemRestrict_def {N : ℕ} (A : Finset (Fin N)) (σ : SpinConfig N) :
    subsystemRestrict A σ = fun i ↦ σ ((A.orderIsoOfFin rfl) i) := by rfl

@[simp, grind =]
theorem subsystemRestrict_apply {N : ℕ} (A : Finset (Fin N)) (σ : SpinConfig N)
    (i : Fin A.card) :
    subsystemRestrict A σ i = σ ((A.orderIsoOfFin rfl) i) := by rfl

/-- Subsystem projection `subsystemRestrict A` is measurable. -/
@[fun_prop]
theorem measurable_subsystemRestrict {N : ℕ} (A : Finset (Fin N)) :
    Measurable (subsystemRestrict A) :=
  Measurable.of_discrete

/-- Subsystem projection `subsystemRestrict A` is a.e.-measurable with respect to any measure. -/
theorem aemeasurable_subsystemRestrict {N : ℕ} (A : Finset (Fin N))
    (μ : Measure (SpinConfig N)) :
    AEMeasurable (subsystemRestrict A) μ :=
  (measurable_subsystemRestrict A).aemeasurable

/-- Every subsystem spin configuration $\tau \in \mathrm{SpinConfig}\,|A|$ extends to a full
configuration $\sigma \in \mathrm{SpinConfig}\,N$. -/
theorem subsystemRestrict_surjective {N : ℕ} (A : Finset (Fin N)) :
    Function.Surjective (subsystemRestrict A) := by
  classical
  intro τ
  refine ⟨fun j ↦ if hj : j ∈ A then τ ((A.orderIsoOfFin rfl).symm ⟨j, hj⟩) else false, ?_⟩
  ext i
  rw [subsystemRestrict_apply, dite_eq_left ((A.orderIsoOfFin rfl) i).2, Subtype.coe_eta,
    OrderIso.symm_apply_apply]

/-- Marginal Shannon entropy $S(\sigma_A)$ in bits of a spin subsystem $A \subseteq \{0, \dots,
N-1\}$. -/
def remSubsystemEntropyBits {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A : Finset (Fin N)) : ℝ :=
  InformationTheory.shannonEntropyRVBitsReal (subsystemRestrict A) (remGibbsMeasure E β)

/-- Definitional unfolding of `remSubsystemEntropyBits`. -/
lemma remSubsystemEntropyBits_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A : Finset (Fin N)) :
    remSubsystemEntropyBits E β A =
      InformationTheory.shannonEntropyRVBitsReal (subsystemRestrict A) (remGibbsMeasure E β) := by
  rfl

/-- Marginal subsystem entropy $S(\sigma_A)$ in bits is nonnegative. -/
theorem remSubsystemEntropyBits_nonneg {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A : Finset (Fin N)) :
    0 ≤ remSubsystemEntropyBits E β A :=
  div_nonneg (InformationTheory.shannonEntropyReal_nonneg _) (Real.log_pos one_lt_two).le

/-- Marginal subsystem entropy $S(\sigma_A)$ in bits never exceeds $|A|$ bits. -/
theorem remSubsystemEntropyBits_le_card {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A : Finset (Fin N)) :
    remSubsystemEntropyBits E β A ≤ A.card := by
  rw [remSubsystemEntropyBits_def, InformationTheory.shannonEntropyRVBitsReal_def,
    InformationTheory.shannonEntropyRVReal_def]
  have hle := InformationTheory.shannonEntropyReal_le_log_card
    ((remGibbsMeasure E β).map (subsystemRestrict A))
  have hdiv : InformationTheory.shannonEntropyReal
      ((remGibbsMeasure E β).map (subsystemRestrict A)) / Real.log 2 ≤
      Real.log (Fintype.card (SpinConfig A.card)) / Real.log 2 :=
    div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le
  rw [card_spinConfig] at hdiv
  push_cast at hdiv
  rw [← Real.logb, Real.logb_pow] at hdiv
  simpa [Real.logb_self_eq_one one_lt_two] using hdiv

@[simp, grind =]
theorem remSubsystemEntropyBits_empty {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remSubsystemEntropyBits E β ∅ = 0 := by
  rw [remSubsystemEntropyBits_def, InformationTheory.shannonEntropyRVBitsReal_def]
  have hconst : subsystemRestrict (∅ : Finset (Fin N)) = fun _ _ ↦ false := by
    ext σ i
    exact Fin.elim0 (Finset.card_empty ▸ i)
  rw [hconst, InformationTheory.shannonEntropyRVReal_const, zero_div]

/-- Conditional Shannon entropy $S(\sigma_A \mid \sigma_B)$ in bits of subsystem $A$ given
subsystem $B$. -/
def remCondEntropyBits {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A B : Finset (Fin N)) : ℝ :=
  InformationTheory.condEntropyRVBitsReal (subsystemRestrict A) (subsystemRestrict B)
    (remGibbsMeasure E β)

/-- Definitional unfolding of `remCondEntropyBits`. -/
lemma remCondEntropyBits_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A B : Finset (Fin N)) :
    remCondEntropyBits E β A B =
      InformationTheory.condEntropyRVBitsReal (subsystemRestrict A) (subsystemRestrict B)
        (remGibbsMeasure E β) := by
  rfl

/-- Conditional subsystem entropy $S(\sigma_A \mid \sigma_B)$ in bits is nonnegative. -/
theorem remCondEntropyBits_nonneg {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A B : Finset (Fin N)) :
    0 ≤ remCondEntropyBits E β A B :=
  InformationTheory.condEntropyRVBitsReal_nonneg _ _ _

@[simp, grind =]
theorem remCondEntropyBits_self {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A : Finset (Fin N)) :
    remCondEntropyBits E β A A = 0 := by
  rw [remCondEntropyBits_def, InformationTheory.condEntropyRVBitsReal_def]
  have hid : subsystemRestrict A = id ∘ subsystemRestrict A := rfl
  conv_lhs =>
    arg 1
    arg 1
    rw [hid]
  rw [InformationTheory.condEntropyRVReal_comp_self measurable_id
    (aemeasurable_subsystemRestrict A _), zero_div]

/-- Mutual information $I(\sigma_A; \sigma_B)$ in bits between spin subsystems $A$ and $B$. -/
def remMutualInfoBits {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A B : Finset (Fin N)) : ℝ :=
  InformationTheory.mutualInfoRVBitsReal (subsystemRestrict A) (subsystemRestrict B)
    (remGibbsMeasure E β)

/-- Definitional unfolding of `remMutualInfoBits`. -/
lemma remMutualInfoBits_def {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A B : Finset (Fin N)) :
    remMutualInfoBits E β A B =
      InformationTheory.mutualInfoRVBitsReal (subsystemRestrict A) (subsystemRestrict B)
        (remGibbsMeasure E β) := by
  rfl

/-- Mutual information $I(\sigma_A; \sigma_B)$ in bits is symmetric in $A$ and $B$. -/
theorem remMutualInfoBits_comm {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) (A B : Finset (Fin N)) :
    remMutualInfoBits E β A B = remMutualInfoBits E β B A :=
  InformationTheory.mutualInfoRVBitsReal_comm (aemeasurable_subsystemRestrict A _)
    (aemeasurable_subsystemRestrict B _)

/-- Marginal entropy of the full spin set `Finset.univ` equals the total REM entropy
$S(\sigma)$. -/
theorem remSubsystemEntropyBits_univ {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ) :
    remSubsystemEntropyBits E β Finset.univ = remEntropyBits E β := by
  let e : SpinConfig (Finset.univ : Finset (Fin N)).card ≃ᵐ SpinConfig N :=
    { toFun := fun τ j ↦ τ ((Finset.univ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_univ j⟩)
      invFun := subsystemRestrict Finset.univ
      left_inv := fun τ ↦ by
        ext i
        dsimp only
        rw [subsystemRestrict_apply, Subtype.coe_eta, OrderIso.symm_apply_apply]
      right_inv := fun σ ↦ by
        ext j
        dsimp only
        rw [subsystemRestrict_apply, OrderIso.apply_symm_apply]
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (e : SpinConfig (Finset.univ : Finset (Fin N)).card → SpinConfig N) ∘
      subsystemRestrict Finset.univ = id := by
    ext σ j
    dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply, id_eq]
    rw [subsystemRestrict_apply, OrderIso.apply_symm_apply]
  rw [remSubsystemEntropyBits_def, remEntropyBits_def, remGibbsMeasure_def,
    ← InformationTheory.shannonEntropyRVBitsReal_toMeasure (remGibbsPMF E β), ← hcomp,
    InformationTheory.shannonEntropyRVBitsReal_def,
    InformationTheory.shannonEntropyRVBitsReal_def,
    InformationTheory.shannonEntropyRVReal_comp_equiv e
      (aemeasurable_subsystemRestrict Finset.univ _)]

/-- **Chain rule for subsystem conditional entropy**:
$S(\sigma_A \mid \sigma_B) = S(\sigma_{A \cup B}) - S(\sigma_B)$. -/
theorem remCondEntropyBits_eq_sub {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A B : Finset (Fin N)) :
    remCondEntropyBits E β A B =
      remSubsystemEntropyBits E β (A ∪ B) - remSubsystemEntropyBits E β B := by
  let embed : SpinConfig (A ∪ B).card → SpinConfig A.card × SpinConfig B.card := fun τ ↦
    (fun i ↦ τ (((A ∪ B).orderIsoOfFin rfl).symm
        ⟨((A.orderIsoOfFin rfl) i).1, Finset.mem_union_left B ((A.orderIsoOfFin rfl) i).2⟩),
     fun j ↦ τ (((A ∪ B).orderIsoOfFin rfl).symm
        ⟨((B.orderIsoOfFin rfl) j).1, Finset.mem_union_right A ((B.orderIsoOfFin rfl) j).2⟩))
  have hembed_inj : Function.Injective embed := by
    intro τ₁ τ₂ h
    ext k
    have hmem : ((A ∪ B).orderIsoOfFin rfl k).1 ∈ A ∪ B := ((A ∪ B).orderIsoOfFin rfl k).2
    rcases Finset.mem_union.1 hmem with hA | hB
    · let i : Fin A.card :=
        (A.orderIsoOfFin rfl).symm ⟨((A ∪ B).orderIsoOfFin rfl k).1, hA⟩
      have hi : ((A.orderIsoOfFin rfl) i).1 = ((A ∪ B).orderIsoOfFin rfl k).1 :=
        congrArg Subtype.val (OrderIso.apply_symm_apply (A.orderIsoOfFin rfl) _)
      have hcoord :
          τ₁ (((A ∪ B).orderIsoOfFin rfl).symm
            ⟨((A.orderIsoOfFin rfl) i).1,
              Finset.mem_union_left B ((A.orderIsoOfFin rfl) i).2⟩) =
          τ₂ (((A ∪ B).orderIsoOfFin rfl).symm
            ⟨((A.orderIsoOfFin rfl) i).1,
              Finset.mem_union_left B ((A.orderIsoOfFin rfl) i).2⟩) :=
        congrFun (congrArg Prod.fst h) i
      have hsub : (⟨((A.orderIsoOfFin rfl) i).1,
          Finset.mem_union_left B ((A.orderIsoOfFin rfl) i).2⟩ :
          {x // x ∈ A ∪ B}) = (A ∪ B).orderIsoOfFin rfl k := Subtype.ext hi
      rw [hsub, OrderIso.symm_apply_apply] at hcoord
      exact hcoord
    · let j : Fin B.card :=
        (B.orderIsoOfFin rfl).symm ⟨((A ∪ B).orderIsoOfFin rfl k).1, hB⟩
      have hj : ((B.orderIsoOfFin rfl) j).1 = ((A ∪ B).orderIsoOfFin rfl k).1 :=
        congrArg Subtype.val (OrderIso.apply_symm_apply (B.orderIsoOfFin rfl) _)
      have hcoord :
          τ₁ (((A ∪ B).orderIsoOfFin rfl).symm
            ⟨((B.orderIsoOfFin rfl) j).1,
              Finset.mem_union_right A ((B.orderIsoOfFin rfl) j).2⟩) =
          τ₂ (((A ∪ B).orderIsoOfFin rfl).symm
            ⟨((B.orderIsoOfFin rfl) j).1,
              Finset.mem_union_right A ((B.orderIsoOfFin rfl) j).2⟩) :=
        congrFun (congrArg Prod.snd h) j
      have hsub : (⟨((B.orderIsoOfFin rfl) j).1,
          Finset.mem_union_right A ((B.orderIsoOfFin rfl) j).2⟩ :
          {x // x ∈ A ∪ B}) = (A ∪ B).orderIsoOfFin rfl k := Subtype.ext hj
      rw [hsub, OrderIso.symm_apply_apply] at hcoord
      exact hcoord
  have hcomp : embed ∘ subsystemRestrict (A ∪ B) =
      fun σ ↦ (subsystemRestrict A σ, subsystemRestrict B σ) := by
    ext σ i <;>
      simp only [Function.comp_apply, embed, subsystemRestrict_apply, OrderIso.apply_symm_apply]
  have hjoint : InformationTheory.shannonEntropyRVBitsReal
      (fun σ ↦ (subsystemRestrict A σ, subsystemRestrict B σ)) (remGibbsMeasure E β) =
      remSubsystemEntropyBits E β (A ∪ B) := by
    rw [← hcomp, remSubsystemEntropyBits_def]
    exact shannonEntropyRVBitsReal_comp_injective
      (aemeasurable_subsystemRestrict (A ∪ B) _) hembed_inj Measurable.of_discrete
  have hchain := InformationTheory.shannonEntropyRVBitsReal_prod_eq_right
    (aemeasurable_subsystemRestrict A (remGibbsMeasure E β))
    (aemeasurable_subsystemRestrict B (remGibbsMeasure E β))
  rw [hjoint, remSubsystemEntropyBits_def] at hchain
  rw [remCondEntropyBits_def, remSubsystemEntropyBits_def, remSubsystemEntropyBits_def]
  linarith

/-- **Mutual information via conditional entropy**:
$I(\sigma_A; \sigma_B) = S(\sigma_A) - S(\sigma_A \mid \sigma_B)$. -/
theorem remMutualInfoBits_eq_sub_cond {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A B : Finset (Fin N)) :
    remMutualInfoBits E β A B =
      remSubsystemEntropyBits E β A - remCondEntropyBits E β A B :=
  InformationTheory.toReal_mutualInfoRVBitsReal_eq_sub_condEntropyRVBitsReal
    (aemeasurable_subsystemRestrict A _) (aemeasurable_subsystemRestrict B _)

/-- **Mutual information via union entropy**:
$I(\sigma_A; \sigma_B) = S(\sigma_A) + S(\sigma_B) - S(\sigma_{A \cup B})$. -/
theorem remMutualInfoBits_eq_add_sub_union {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A B : Finset (Fin N)) :
    remMutualInfoBits E β A B =
      remSubsystemEntropyBits E β A + remSubsystemEntropyBits E β B -
        remSubsystemEntropyBits E β (A ∪ B) := by
  rw [remMutualInfoBits_eq_sub_cond, remCondEntropyBits_eq_sub]
  ring

/-- Mutual information $I(\sigma_A; \sigma_B)$ in bits is nonnegative. -/
theorem remMutualInfoBits_nonneg {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A B : Finset (Fin N)) :
    0 ≤ remMutualInfoBits E β A B :=
  InformationTheory.mutualInfoRVBitsReal_nonneg _ _ _

/-- Mutual information $I(\sigma_A; \sigma_B)$ never exceeds the entropy of either subsystem:
$I(\sigma_A; \sigma_B) \le \min(S(\sigma_A), S(\sigma_B))$. -/
theorem remMutualInfoBits_le_min {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A B : Finset (Fin N)) :
    remMutualInfoBits E β A B ≤
      min (remSubsystemEntropyBits E β A) (remSubsystemEntropyBits E β B) :=
  InformationTheory.mutualInfoRVBitsReal_le_min (aemeasurable_subsystemRestrict A _)
    (aemeasurable_subsystemRestrict B _)

private def restrictSubset {N : ℕ} {B₁ B₂ : Finset (Fin N)} (hsub : B₁ ⊆ B₂)
    (τ : SpinConfig B₂.card) : SpinConfig B₁.card :=
  fun i ↦ τ ((B₂.orderIsoOfFin rfl).symm ⟨((B₁.orderIsoOfFin rfl) i).1,
    hsub ((B₁.orderIsoOfFin rfl) i).2⟩)

private lemma restrictSubset_comp {N : ℕ} {B₁ B₂ : Finset (Fin N)} (hsub : B₁ ⊆ B₂) :
    restrictSubset hsub ∘ subsystemRestrict B₂ = subsystemRestrict B₁ := by
  ext σ i
  simp only [Function.comp_apply, restrictSubset, subsystemRestrict_apply,
    OrderIso.apply_symm_apply]

/-- **Conditioning on larger share sets cannot increase conditional entropy**: if $B_1 \subseteq
B_2$, then $S(\sigma_A \mid \sigma_{B_2}) \le S(\sigma_A \mid \sigma_{B_1})$. -/
theorem remCondEntropyBits_anti_right {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A : Finset (Fin N)) {B₁ B₂ : Finset (Fin N)} (hsub : B₁ ⊆ B₂) :
    remCondEntropyBits E β A B₂ ≤ remCondEntropyBits E β A B₁ := by
  rw [remCondEntropyBits_def, remCondEntropyBits_def, ← restrictSubset_comp hsub]
  exact InformationTheory.condEntropyRVBitsReal_le_comp_right
    (aemeasurable_subsystemRestrict A _) (aemeasurable_subsystemRestrict B₂ _)
    Measurable.of_discrete

/-- **Data-processing monotonicity in the share set**: if $B_1 \subseteq B_2$, then
$I(\sigma_A; \sigma_{B_1}) \le I(\sigma_A; \sigma_{B_2})$. -/
theorem remMutualInfoBits_mono_right {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A : Finset (Fin N)) {B₁ B₂ : Finset (Fin N)} (hsub : B₁ ⊆ B₂) :
    remMutualInfoBits E β A B₁ ≤ remMutualInfoBits E β A B₂ := by
  rw [remMutualInfoBits_def, remMutualInfoBits_def, ← restrictSubset_comp hsub]
  exact InformationTheory.mutualInfoRVBitsReal_comp_right_le
    (aemeasurable_subsystemRestrict A _) (aemeasurable_subsystemRestrict B₂ _)
    Measurable.of_discrete

/-- **Secrecy heredity under fewer shares**: if $B_1 \subseteq B_2$ and $B_2$ leaks zero mutual
information about $A$, then $B_1$ also leaks zero mutual information about $A$. -/
theorem remMutualInfoBits_eq_zero_of_subset {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A : Finset (Fin N)) {B₁ B₂ : Finset (Fin N)} (hsub : B₁ ⊆ B₂)
    (hzero : remMutualInfoBits E β A B₂ = 0) :
    remMutualInfoBits E β A B₁ = 0 :=
  le_antisymm ((remMutualInfoBits_mono_right E β A hsub).trans_eq hzero)
    (remMutualInfoBits_nonneg E β A B₁)

/-- **Correctness heredity under additional shares**: if $B_1 \subseteq B_2$ and $B_1$ reveals
the full entropy $S(\sigma_A)$ of $A$, then $B_2$ also reveals $S(\sigma_A)$. -/
theorem remMutualInfoBits_eq_entropy_of_subset {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    (A : Finset (Fin N)) {B₁ B₂ : Finset (Fin N)} (hsub : B₁ ⊆ B₂)
    (heq : remMutualInfoBits E β A B₁ = remSubsystemEntropyBits E β A) :
    remMutualInfoBits E β A B₂ = remSubsystemEntropyBits E β A :=
  le_antisymm ((remMutualInfoBits_le_min E β A B₂).trans (min_le_left _ _))
    (heq ▸ remMutualInfoBits_mono_right E β A hsub)

end SubsystemEntropiesAndMonotonicity

section FiniteSpinNonFreezingAndRecoveryGap

/-- **Finite-spin non-freezing**: for any nonempty spin subsystem $A$ ($|A| > 0$), any energy
realization $E$, and any finite inverse temperature $\beta \in \mathbb{R}$, the marginal entropy
$S(\sigma_A)$ in bits is strictly positive. -/
theorem remSubsystemEntropyBits_pos {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    {A : Finset (Fin N)} (hA : 0 < A.card) :
    0 < remSubsystemEntropyBits E β A := by
  refine lt_of_le_of_ne (remSubsystemEntropyBits_nonneg E β A) (Ne.symm fun h0 ↦ ?_)
  rw [remSubsystemEntropyBits_def, InformationTheory.shannonEntropyRVBitsReal_def,
    div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyReal_eq_zero_iff] at h0
  obtain ⟨τ₀, hdirac⟩ := h0
  let τ₁ : SpinConfig A.card := fun i ↦ !τ₀ i
  have hne : τ₁ ≠ τ₀ := by
    intro heq
    have h0' := congrFun heq ⟨0, hA⟩
    cases hval : τ₀ ⟨0, hA⟩ <;> simp [τ₁, hval] at h0'
  obtain ⟨σ₁, hσ₁⟩ := subsystemRestrict_surjective A τ₁
  have hmem : σ₁ ∈ (subsystemRestrict A) ⁻¹' {τ₁} := hσ₁
  have hle : remGibbsMeasure E β {σ₁} ≤
      ((remGibbsMeasure E β).map (subsystemRestrict A)) {τ₁} := by
    rw [Measure.map_apply (measurable_subsystemRestrict A) (measurableSet_singleton τ₁)]
    exact measure_mono (Set.singleton_subset_iff.2 hmem)
  rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton τ₁),
    Set.indicator_of_notMem (by simp [hne.symm])] at hle
  exact not_lt_of_ge hle (remGibbsMeasure_singleton_pos E β σ₁)

/-- **Finite-spin non-determinism outside conditioning set**: whenever $A \not\subseteq B$, the
conditional entropy $S(\sigma_A \mid \sigma_B)$ in bits is strictly positive at every finite $N$
and every finite inverse temperature $\beta \in \mathbb{R}$. -/
theorem remCondEntropyBits_pos {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    {A B : Finset (Fin N)} (hnot : ¬ A ⊆ B) :
    0 < remCondEntropyBits E β A B := by
  refine lt_of_le_of_ne (remCondEntropyBits_nonneg E β A B) (Ne.symm fun h0 ↦ ?_)
  rw [remCondEntropyBits_def,
    InformationTheory.condEntropyRVBitsReal_eq_zero_iff
      (aemeasurable_subsystemRestrict A _) (aemeasurable_subsystemRestrict B _)] at h0
  let y₀ : SpinConfig B.card := fun _ ↦ false
  obtain ⟨σ₀, hσ₀⟩ := subsystemRestrict_surjective B y₀
  have hy₀_ne : (remGibbsMeasure E β).map (subsystemRestrict B) {y₀} ≠ 0 := by
    intro hzero
    rw [Measure.map_apply (measurable_subsystemRestrict B) (measurableSet_singleton y₀)] at hzero
    have hle : remGibbsMeasure E β {σ₀} ≤
        remGibbsMeasure E β ((subsystemRestrict B) ⁻¹' {y₀}) :=
      measure_mono (Set.singleton_subset_iff.2 hσ₀)
    rw [hzero] at hle
    exact not_lt_of_ge hle (remGibbsMeasure_singleton_pos E β σ₀)
  obtain ⟨x₀, hx₀⟩ := h0 y₀ hy₀_ne
  obtain ⟨j₀, hj₀A, hj₀B⟩ := Finset.not_subset.1 hnot
  let i₀ : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨j₀, hj₀A⟩
  let σ₁ : SpinConfig N := fun j ↦ if j = j₀ then !x₀ i₀ else false
  have hσ₁_B : subsystemRestrict B σ₁ = y₀ := by
    ext k
    have hne : ((B.orderIsoOfFin rfl) k).1 ≠ j₀ := fun heq ↦
      hj₀B (heq ▸ ((B.orderIsoOfFin rfl) k).2)
    rw [subsystemRestrict_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hσ₁_A : subsystemRestrict A σ₁ ≠ x₀ := by
    intro heq
    have hi : ((A.orderIsoOfFin rfl) i₀).1 = j₀ :=
      congrArg Subtype.val (OrderIso.apply_symm_apply (A.orderIsoOfFin rfl) ⟨j₀, hj₀A⟩)
    have hval := congrFun heq i₀
    rw [subsystemRestrict_apply] at hval
    have hval' : (!x₀ i₀) = x₀ i₀ :=
      (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm.trans hval
    cases hx : x₀ i₀ <;> simp [hx] at hval'
  let S_joint : Set (SpinConfig N) :=
    (fun σ ↦ (subsystemRestrict A σ, subsystemRestrict B σ)) ⁻¹' {(x₀, y₀)}
  let S_B : Set (SpinConfig N) := (subsystemRestrict B) ⁻¹' {y₀}
  have hsub : insert σ₁ S_joint ⊆ S_B := by
    intro σ hσ
    rcases Set.mem_insert_iff.1 hσ with rfl | hmem
    · exact hσ₁_B
    · simp only [S_joint, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.2
  have hnot_mem : σ₁ ∉ S_joint := by
    intro hmem
    simp only [S_joint, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact hσ₁_A hmem.1
  have hle : remGibbsMeasure E β {σ₁} + remGibbsMeasure E β S_joint ≤ remGibbsMeasure E β S_B := by
    rw [← measure_union (Set.disjoint_singleton_left.2 hnot_mem) MeasurableSet.of_discrete,
      Set.singleton_union]
    exact measure_mono hsub
  have hjoint_eq : remGibbsMeasure E β S_joint =
      (remGibbsMeasure E β).map (fun σ ↦ (subsystemRestrict A σ, subsystemRestrict B σ))
        {(x₀, y₀)} := by
    rw [Measure.map_apply
      ((measurable_subsystemRestrict A).prodMk (measurable_subsystemRestrict B))
      (measurableSet_singleton (x₀, y₀))]
  have hB_eq : remGibbsMeasure E β S_B =
      (remGibbsMeasure E β).map (subsystemRestrict B) {y₀} := by
    rw [Measure.map_apply (measurable_subsystemRestrict B) (measurableSet_singleton y₀)]
  rw [hjoint_eq, hB_eq, hx₀] at hle
  have hB_ne_top : (remGibbsMeasure E β).map (subsystemRestrict B) {y₀} ≠ ∞ :=
    measure_ne_top _ _
  have hzero1 : remGibbsMeasure E β {σ₁} = 0 := by
    by_contra hne0
    have hpos1 : 0 < remGibbsMeasure E β {σ₁} := pos_iff_ne_zero.2 hne0
    exact not_lt_of_ge hle ((ENNReal.lt_add_right hB_ne_top hpos1.ne').trans_eq (add_comm _ _))
  exact (remGibbsMeasure_singleton_pos E β σ₁).ne' hzero1

/-- **Strict gap to exact secret recovery at finite $N$ and finite $\beta$**: whenever
$A \not\subseteq B$, the mutual information $I(\sigma_A; \sigma_B)$ is strictly less than the
subsystem entropy $S(\sigma_A)$. -/
theorem remMutualInfoBits_lt_subsystemEntropyBits {N : ℕ} (E : SpinConfig N → ℝ) (β : ℝ)
    {A B : Finset (Fin N)} (hnot : ¬ A ⊆ B) :
    remMutualInfoBits E β A B < remSubsystemEntropyBits E β A := by
  linarith [remMutualInfoBits_eq_sub_cond E β A B, remCondEntropyBits_pos E β hnot]

end FiniteSpinNonFreezingAndRecoveryGap

end Papers.arxiv_2309_14047

end

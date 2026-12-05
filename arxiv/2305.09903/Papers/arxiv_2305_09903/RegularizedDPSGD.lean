module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahab Asoodeh and Mario Diaz,
"Privacy Loss of Noisy Stochastic Gradient Descent Might Converge Even for Non-Convex Losses",
arXiv:2305.09903 (v1), https://arxiv.org/abs/2305.09903.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2305.09903/README.md.
-/

public import Papers.arxiv_2305_09903.GaussianContraction
public import Papers.arxiv_2305_09903.HockeyStick
public import TauCeti.Probability.Distributions.Chi.Gaussian

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regularized DP-SGD: Coupling Control, Coupled Non-Linear SDPI, and Privacy Loss Bounds

This module formalizes Section III.C (*Regularized DP-SGD*, lines 336–418) and the corresponding
proofs in Appendix B (lines 606–718) of arXiv:2305.09903 (*Privacy Loss of Noisy Stochastic
Gradient Descent Might Converge Even for Non-Convex Losses* by Shahab Asoodeh and Mario Diaz):

1. **Regularized DP-SGD Operators and Iterates** (Section III.C, Eqs. (16)–(20), lines 336–376):
   `regBatchFinset` ($\mathcal{B}_b = \{B \subseteq [n] : |B| = b\}$),
   `regularizedSWRSubsamplingOp` ($\Psi(\mu) = \binom{n}{b}^{-1} \sum_{B \in \mathcal{B}_b}
   (\psi_B)_* \mu$), `regularizedUnprojectedStepOp` ($\tilde{\mathsf{K}} =
   \mathsf{K}_{\mathrm{G}}^\sigma \circ \Psi$), `regularizedUnprojectedIterates` ($\tilde{\mu}_t$),
   `regularizedProjectedStepOp` ($\mathsf{K}_t = (\Pi_{r_t})_* \circ \mathsf{K}_{\mathrm{G}}^\sigma
   \circ \Psi$), `regularizedProjectedIterates` ($\mu_t$), and
   `regularizedProjectedIterates_compl_closedBall_eq_zero` ($\mu_t(\mathbb{B}_d(r_t)^c) = 0$).
2. **Proposition 4 (`\label{Prop:RegularizedCouplingControl}`, lines 378–381, proof lines
   606–660)**: `chiSqCDF` ($F_{\chi^2_d}(c) = \mathbb{P}(\chi^2_d \le c)$),
   `stdGaussian_real_closedBall_eq_chiSqCDF` ($G(\mathbb{B}_d(\kappa)) = F_{\chi^2_d}(\kappa^2)$),
   `tvDistProb_regularizedUnprojectedIterates_succ_le`, and
   `tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le`
   ($\|\tilde{\mu}_t - \mu_t\|_{\mathrm{TV}} \le 1 - F_{\chi^2_d}(\kappa^2)^t$).
3. **Proposition 5 (`\label{Proposition:RegularizedCoupledNonLinearSDPI}`, lines 385–391) and
   Theorem 3 (`\label{Theorem:RegularizedDPSGD}`, Eq. (21), lines 395–403) — Repaired Statements
   and Compiling Counterexamples**: because $\psi_B(\mathbb{B}_d(r_{t-1})) \subseteq
   \mathbb{B}_d(r_t - \sigma\kappa)$ has radius $r_t - \sigma\kappa$ and diameter
   $2(r_t - \sigma\kappa)$, Proposition 1 requires argument $2(r_t - \sigma\kappa)/\sigma$. We
   prove the repaired Proposition 5 (`hockeyStickDiv_regularizedProjectedStepOp_le`), the repaired
   Theorem 3 in both the sharp $b/n$ prefactor form
   (`hockeyStickDiv_regularizedUnprojectedIterates_le`,
   `isDifferentiallyPrivate_regularizedUnprojectedIterates`) and the paper's $b/(n - b)$ prefactor
   form for $b < n$ (`hockeyStickDiv_regularizedUnprojectedIterates_le_div_sub`,
   `isDifferentiallyPrivate_regularizedUnprojectedIterates_div_sub`), and compiling counterexamples
   (`not_proposition5_undoubled`, `not_theorem3_undoubled`) refuting the un-doubled statements.
4. **Joint Intended-Domain Non-Vacuity**: a non-degenerate 2D regularized DP-SGD benchmark
   ($d = 2, n = 4, b = 2$) simultaneously satisfying all standing hypotheses of Propositions 4–5
   and Theorem 3.

## Main declarations

- `regBatchFinset`, `regularizedSWRSubsamplingOp`, `regularizedUnprojectedStepOp`,
  `regularizedUnprojectedIterates`, `regularizedProjectedStepOp`, `regularizedProjectedIterates`,
  `regularizedProjectedIterates_compl_closedBall_eq_zero`, `chiSqCDF`,
  `stdGaussian_real_closedBall_eq_chiSqCDF`, `tvDistProb_regularizedUnprojectedIterates_succ_le`,
  `tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le`.
- `norm_regularizedBatchUpdate_sub_le`, `hockeyStickDiv_regularizedProjectedStepOp_le`,
  `hockeyStickDiv_regularizedUnprojectedIterates_le`,
  `hockeyStickDiv_regularizedUnprojectedIterates_le_div_sub`,
  `isDifferentiallyPrivate_regularizedUnprojectedIterates`,
  `isDifferentiallyPrivate_regularizedUnprojectedIterates_div_sub`,
  `not_proposition5_undoubled`, `not_theorem3_undoubled`.

## Source correspondence

- `arXiv.tex`, Eqs. (16), (18), (19) (lines 342–359):
  `regBatchFinset`, `regularizedSWRSubsamplingOp`, `regularizedUnprojectedStepOp`,
  `regularizedUnprojectedIterates`, `regularizedProjectedStepOp`, `regularizedProjectedIterates`.
- Proposition 4 `\label{Prop:RegularizedCouplingControl}` (lines 378–381, proof lines 606–660):
  `chiSqCDF`, `stdGaussian_real_closedBall_eq_chiSqCDF`,
  `tvDistProb_regularizedUnprojectedIterates_succ_le`,
  `tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le`.
- Proposition 5 `\label{Proposition:RegularizedCoupledNonLinearSDPI}` (lines 385–391, proof lines
  662–699) and Theorem 3 `\label{Theorem:RegularizedDPSGD}` (Eq. (21), lines 395–403, proof lines
  701–717): `hockeyStickDiv_regularizedProjectedStepOp_le`,
  `hockeyStickDiv_regularizedUnprojectedIterates_le`,
  `hockeyStickDiv_regularizedUnprojectedIterates_le_div_sub`,
  `isDifferentiallyPrivate_regularizedUnprojectedIterates`,
  `isDifferentiallyPrivate_regularizedUnprojectedIterates_div_sub`,
  `not_proposition5_undoubled`, `not_theorem3_undoubled`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2305_09903

/-! ### 1. Regularized DP-SGD Operators and Iterates (Section III.C) -/

/-- Family $\mathcal{B}_b = \{B \subseteq [n] : |B| = b\}$ of all size-$b$ minibatches drawn from
an $n$-sample dataset without replacement (Section III.C, Eq. (18)). -/
def regBatchFinset (n b : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun B : Finset (Fin n) ↦ B.card = b)

/-- Defining formula for `regBatchFinset`. -/
theorem regBatchFinset_def (n b : ℕ) :
    regBatchFinset n b = Finset.univ.filter (fun B : Finset (Fin n) ↦ B.card = b) := rfl

/-- Membership in `regBatchFinset n b` is equivalent to having cardinality $b$. -/
@[simp, grind =]
theorem mem_regBatchFinset {n b : ℕ} {B : Finset (Fin n)} :
    B ∈ regBatchFinset n b ↔ B.card = b := by simp [regBatchFinset]

/-- `regBatchFinset n b` coincides with `Finset.powersetCard b Finset.univ`. -/
theorem regBatchFinset_eq_powersetCard (n b : ℕ) :
    regBatchFinset n b = Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by
  ext B; simp [Finset.mem_powersetCard]

/-- There are $\binom{n}{b}$ minibatches in `regBatchFinset n b`. -/
@[simp, grind =]
theorem card_regBatchFinset (n b : ℕ) : (regBatchFinset n b).card = n.choose b := by
  rw [regBatchFinset_eq_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For $b \le n$, `regBatchFinset n b` is nonempty. -/
theorem regBatchFinset_nonempty {n b : ℕ} (hbn : b ≤ n) : (regBatchFinset n b).Nonempty := by
  rw [← Finset.card_pos, card_regBatchFinset]; exact Nat.choose_pos hbn

/-- Number of size-$b$ minibatches not containing $i_0 \in \mathrm{Fin}\,n$:
$|\{B \in \mathcal{B}_b : i_0 \notin B\}| = \binom{n - 1}{b}$. -/
theorem card_regBatchFinset_filter_notMem (n b : ℕ) (i₀ : Fin n) :
    ((regBatchFinset n b).filter (fun B ↦ i₀ ∉ B)).card = (n - 1).choose b := by
  have h_eq : (regBatchFinset n b).filter (fun B ↦ i₀ ∉ B) =
      Finset.powersetCard b (Finset.univ.erase i₀) := by
    ext B
    simp only [Finset.mem_filter, mem_regBatchFinset, Finset.mem_powersetCard,
      Finset.subset_erase, Finset.subset_univ, true_and, and_comm]
  rw [h_eq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

/-- Number of size-$b$ minibatches containing $i_0 \in \mathrm{Fin}\,n$ for $1 \le b$:
$|\{B \in \mathcal{B}_b : i_0 \in B\}| = \binom{n - 1}{b - 1}$. -/
theorem card_regBatchFinset_filter_mem {n b : ℕ} (hb : 1 ≤ b) (i₀ : Fin n) :
    ((regBatchFinset n b).filter (fun B ↦ i₀ ∈ B)).card = (n - 1).choose (b - 1) := by
  have h_part := Finset.card_filter_add_card_filter_not
    (s := regBatchFinset n b) (p := fun B : Finset (Fin n) ↦ i₀ ∈ B)
  rw [card_regBatchFinset, card_regBatchFinset_filter_notMem] at h_part
  have hn1 : 1 ≤ n := Fin.pos i₀
  have h_pascal : n.choose b = (n - 1).choose (b - 1) + (n - 1).choose b := by
    have h := Nat.choose_succ_succ' (n - 1) (b - 1)
    rwa [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hb] at h
  omega

/-- Fraction of size-$b$ minibatches containing $i_0 \in \mathrm{Fin}\,n$: for $1 \le b \le n$,
$\binom{n}{b}^{-1} |\{B \in \mathcal{B}_b : i_0 \in B\}| = \frac{b}{n}$. -/
theorem sum_regBatchFinset_filter_mem_inv_choose {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (i₀ : Fin n) :
    (((regBatchFinset n b).filter (fun B ↦ i₀ ∈ B)).card : ℝ) * (n.choose b : ℝ)⁻¹ =
      (b : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := hb.trans hbn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hchoose_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  rw [card_regBatchFinset_filter_mem hb i₀]
  have h_nat : n * (n - 1).choose (b - 1) = n.choose b * b := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
    rwa [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hb] at h
  have h_real : (n : ℝ) * ((n - 1).choose (b - 1) : ℝ) = (n.choose b : ℝ) * (b : ℝ) := by
    exact_mod_cast h_nat
  rw [← div_eq_mul_inv, div_eq_div_iff hchoose_pos.ne' hn_pos.ne']; linarith

/-- Fraction of size-$b$ minibatches not containing $i_0 \in \mathrm{Fin}\,n$: for $1 \le b \le n$,
$\binom{n}{b}^{-1} |\{B \in \mathcal{B}_b : i_0 \notin B\}| = 1 - \frac{b}{n}$. -/
theorem sum_regBatchFinset_filter_notMem_inv_choose {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (i₀ : Fin n) :
    (((regBatchFinset n b).filter (fun B ↦ i₀ ∉ B)).card : ℝ) * (n.choose b : ℝ)⁻¹ =
      1 - (b : ℝ) / (n : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have h_part := Finset.card_filter_add_card_filter_not
    (s := regBatchFinset n b) (p := fun B : Finset (Fin n) ↦ i₀ ∈ B)
  rw [card_regBatchFinset] at h_part
  have h_part_real :
      (((regBatchFinset n b).filter (fun B ↦ i₀ ∈ B)).card : ℝ) +
        (((regBatchFinset n b).filter (fun B ↦ i₀ ∉ B)).card : ℝ) = (n.choose b : ℝ) := by
    exact_mod_cast h_part
  have h_mem := sum_regBatchFinset_filter_mem_inv_choose hb hbn i₀
  calc
    (((regBatchFinset n b).filter (fun B ↦ i₀ ∉ B)).card : ℝ) * (n.choose b : ℝ)⁻¹ =
        ((n.choose b : ℝ) - (((regBatchFinset n b).filter (fun B ↦ i₀ ∈ B)).card : ℝ)) *
          (n.choose b : ℝ)⁻¹ := by rw [← h_part_real, add_sub_cancel_left]
    _ = (n.choose b : ℝ) * (n.choose b : ℝ)⁻¹ -
          (((regBatchFinset n b).filter (fun B ↦ i₀ ∈ B)).card : ℝ) * (n.choose b : ℝ)⁻¹ :=
      sub_mul _ _ _
    _ = 1 - (b : ℝ) / (n : ℝ) := by rw [mul_inv_cancel₀ hchoose_pos.ne', h_mem]

private lemma finset_sum_measure_apply {W ι : Type*} [MeasurableSpace W]
    (s : Finset ι) (μ : ι → Measure W) (A : Set W) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma map_regularizedBatchUpdate_compl_closedBall_eq_zero {d n : ℕ} {X : Type*}
    {lam η C r : ℝ} (hlam1 : lam ≤ 1) (hη : 0 ≤ η) (hC : 0 ≤ C)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x : Fin n → X) (B : Finset (Fin n)) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) :
    (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
      (Metric.closedBall 0 ((1 - lam) * r + η * C))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_regularizedBatchUpdate lam η C hgrad x B)
    measurableSet_closedBall.compl]
  have h_sub : regularizedBatchUpdate lam η C gradLoss x B ⁻¹'
      (Metric.closedBall 0 ((1 - lam) * r + η * C))ᶜ ⊆ (Metric.closedBall 0 r)ᶜ := by
    intro w hw hw_in; apply hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw_in ⊢
    exact norm_regularizedBatchUpdate_le hlam1 hη hC gradLoss x B hw_in
  exact measure_mono_null h_sub hμ

/-- Sampling-without-replacement batch update mixture operator
$\Psi(\mu) = \binom{n}{b}^{-1} \sum_{B \in \mathcal{B}_b} (\psi_B)_* \mu$ for regularized DP-SGD
(Section III.C, Eq. (18), `\label{eq:RegularizedDefPsi}`). -/
def regularizedSWRSubsamplingOp {d n : ℕ} {X : Type*} (lam η C : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ B ∈ regBatchFinset n b,
    ENNReal.ofReal ((n.choose b : ℝ)⁻¹) • μ.map (regularizedBatchUpdate lam η C gradLoss x B)

/-- Defining formula for `regularizedSWRSubsamplingOp`. -/
theorem regularizedSWRSubsamplingOp_def {d n : ℕ} {X : Type*} (lam η C : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    regularizedSWRSubsamplingOp lam η C b gradLoss x μ =
      ∑ B ∈ regBatchFinset n b,
        ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
          μ.map (regularizedBatchUpdate lam η C gradLoss x B) := rfl

/-- `regularizedSWRSubsamplingOp` preserves finite measures. -/
instance isFiniteMeasure_regularizedSWRSubsamplingOp {d n : ℕ} {X : Type*} (lam η C : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (regularizedSWRSubsamplingOp lam η C b gradLoss x μ) := by
  rw [regularizedSWRSubsamplingOp_def]; infer_instance

/-- For $b \le n$, `regularizedSWRSubsamplingOp` maps probability measures to probability
measures. -/
theorem isProbabilityMeasure_regularizedSWRSubsamplingOp {d n : ℕ} {X : Type*}
    (lam η C : ℝ) {b : ℕ} (hbn : b ≤ n)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (regularizedSWRSubsamplingOp lam η C b gradLoss x μ) := by
  refine ⟨?_⟩
  rw [regularizedSWRSubsamplingOp_def, finset_sum_measure_apply]
  have hchoose_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  simp_rw [smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, card_regBatchFinset,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_inv_cancel₀ hchoose_pos.ne', ENNReal.ofReal_one]

/-- Support contraction under `regularizedSWRSubsamplingOp` (Appendix B, lines 631–633):
if $\mu(\mathbb{B}_d(r)^c) = 0$ with $\lambda \le 1$, $\eta \ge 0$, $C \ge 0$, then
$(\Psi \mu)(\mathbb{B}_d((1 - \lambda)r + \eta C)^c) = 0$. -/
theorem regularizedSWRSubsamplingOp_compl_closedBall_eq_zero {d n : ℕ} {X : Type*}
    {lam η C r : ℝ} (hlam1 : lam ≤ 1) (hη : 0 ≤ η) (hC : 0 ≤ C) (b : ℕ)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x : Fin n → X) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (Metric.closedBall 0 r)ᶜ = 0) :
    regularizedSWRSubsamplingOp lam η C b gradLoss x μ
      (Metric.closedBall 0 ((1 - lam) * r + η * C))ᶜ = 0 := by
  rw [regularizedSWRSubsamplingOp_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [smul_apply, smul_eq_mul,
    map_regularizedBatchUpdate_compl_closedBall_eq_zero hlam1 hη hC hgrad x B hμ, mul_zero]

/-- Non-expansiveness of `regularizedSWRSubsamplingOp` under `hockeyStickDiv`. -/
theorem hockeyStickDiv_regularizedSWRSubsamplingOp_le {d n : ℕ} {X : Type*}
    (ε : ℝ) (lam η C : ℝ) {b : ℕ} (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x : Fin n → X) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hockeyStickDiv ε (regularizedSWRSubsamplingOp lam η C b gradLoss x μ)
      (regularizedSWRSubsamplingOp lam η C b gradLoss x ν) ≤ hockeyStickDiv ε μ ν := by
  rw [regularizedSWRSubsamplingOp_def, regularizedSWRSubsamplingOp_def]
  have hchoose_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  refine (hockeyStickDiv_finset_sum_smul_le ε (regBatchFinset n b)
    (fun _ ↦ (n.choose b : ℝ)⁻¹) (fun _ _ ↦ inv_nonneg.mpr hchoose_pos.le) _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ (n.choose b : ℝ)⁻¹ * hockeyStickDiv ε μ ν) fun B _ ↦
    mul_le_mul_of_nonneg_left
      (hockeyStickDiv_map_le ε μ ν (measurable_regularizedBatchUpdate lam η C hgrad x B))
      (inv_nonneg.mpr hchoose_pos.le)).trans_eq ?_
  rw [Finset.sum_const, card_regBatchFinset, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hchoose_pos.ne', one_mul]

/-- One-step transition operator
$\tilde{\mathsf{K}}(\mu) = \mathsf{K}_{\mathrm{G}}^\sigma(\Psi(\mu))$ of unprojected regularized
DP-SGD (Section III.C, Eq. (18), `\label{eq:RegularizedDefPsi}`). -/
def regularizedUnprojectedStepOp {d n : ℕ} {X : Type*} (lam η C σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianKernel d σ ∘ₘ regularizedSWRSubsamplingOp lam η C b gradLoss x μ

/-- Defining formula for `regularizedUnprojectedStepOp`. -/
theorem regularizedUnprojectedStepOp_def {d n : ℕ} {X : Type*} (lam η C σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    regularizedUnprojectedStepOp lam η C σ b gradLoss x μ =
      gaussianKernel d σ ∘ₘ regularizedSWRSubsamplingOp lam η C b gradLoss x μ := rfl

/-- `regularizedUnprojectedStepOp` preserves finite measures. -/
instance isFiniteMeasure_regularizedUnprojectedStepOp {d n : ℕ} {X : Type*}
    (lam η C σ : ℝ) (b : ℕ) (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (regularizedUnprojectedStepOp lam η C σ b gradLoss x μ) := by
  rw [regularizedUnprojectedStepOp_def]; infer_instance

/-- For $b \le n$, `regularizedUnprojectedStepOp` preserves probability measures. -/
theorem isProbabilityMeasure_regularizedUnprojectedStepOp {d n : ℕ} {X : Type*}
    (lam η C σ : ℝ) {b : ℕ} (hbn : b ≤ n)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (regularizedUnprojectedStepOp lam η C σ b gradLoss x μ) := by
  rw [regularizedUnprojectedStepOp_def]
  have := isProbabilityMeasure_regularizedSWRSubsamplingOp lam η C hbn gradLoss x μ
  infer_instance

/-- Law $\tilde{\mu}_t$ of the $t$-th iterate $\tilde{W}_t$ of unprojected regularized DP-SGD
starting from $\tilde{W}_0 = 0$ ($\tilde{\mu}_0 = \delta_0$, Section III.C, Eq. (16)). -/
def regularizedUnprojectedIterates {d n : ℕ} {X : Type*} (lam η C σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  iteratedKernelPushforward
    (fun _ ↦ regularizedUnprojectedStepOp lam η C σ b gradLoss x) (Measure.dirac 0) t

/-- Defining formula for `regularizedUnprojectedIterates`. -/
theorem regularizedUnprojectedIterates_def {d n : ℕ} {X : Type*} (lam η C σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    regularizedUnprojectedIterates lam η C σ b gradLoss x t =
      iteratedKernelPushforward
        (fun _ ↦ regularizedUnprojectedStepOp lam η C σ b gradLoss x) (Measure.dirac 0) t := rfl

/-- At $t = 0$, $\tilde{\mu}_0 = \delta_0$. -/
@[simp, grind =]
theorem regularizedUnprojectedIterates_zero {d n : ℕ} {X : Type*} (lam η C σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) :
    regularizedUnprojectedIterates lam η C σ b gradLoss x 0 = Measure.dirac 0 := rfl

/-- One-step recursion $\tilde{\mu}_{t+1} = \tilde{\mathsf{K}}(\tilde{\mu}_t)$. -/
@[simp, grind =]
theorem regularizedUnprojectedIterates_succ {d n : ℕ} {X : Type*} (lam η C σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    regularizedUnprojectedIterates lam η C σ b gradLoss x (t + 1) =
      regularizedUnprojectedStepOp lam η C σ b gradLoss x
        (regularizedUnprojectedIterates lam η C σ b gradLoss x t) := rfl

/-- `regularizedUnprojectedIterates` is a finite measure for every $t \in \mathbb{N}$. -/
instance isFiniteMeasure_regularizedUnprojectedIterates {d n : ℕ} {X : Type*}
    (lam η C σ : ℝ) (b : ℕ) (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    IsFiniteMeasure (regularizedUnprojectedIterates lam η C σ b gradLoss x t) := by
  induction t with
  | zero => rw [regularizedUnprojectedIterates_zero]; infer_instance
  | succ t _ih => rw [regularizedUnprojectedIterates_succ]; infer_instance

/-- For $b \le n$, every iterate law $\tilde{\mu}_t$ of unprojected regularized DP-SGD is a
probability measure. -/
theorem isProbabilityMeasure_regularizedUnprojectedIterates {d n : ℕ} {X : Type*}
    (lam η C σ : ℝ) {b : ℕ} (hbn : b ≤ n)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) (t : ℕ) :
    IsProbabilityMeasure (regularizedUnprojectedIterates lam η C σ b gradLoss x t) :=
  isProbabilityMeasure_iteratedKernelPushforward _
    (fun _ μ hμ ↦ @isProbabilityMeasure_regularizedUnprojectedStepOp d n X lam η C σ b hbn
      gradLoss x μ hμ) (Measure.dirac 0) t

/-- Time-$t$ transition operator $\mathsf{K}_t(\mu) = (\Pi_{r_t})_*(\mathsf{K}_{\mathrm{G}}^\sigma
(\Psi(\mu)))$ of the auxiliary ball-projected regularized DP-SGD process
(Section III.C, Eq. (19)). -/
def regularizedProjectedStepOp {d n : ℕ} {X : Type*} (lam η C κ σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (regularizedUnprojectedStepOp lam η C σ b gradLoss x μ).map
    (ballProj (regularizedRadius lam η C κ σ t))

/-- Defining formula for `regularizedProjectedStepOp`. -/
theorem regularizedProjectedStepOp_def {d n : ℕ} {X : Type*} (lam η C κ σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    regularizedProjectedStepOp lam η C κ σ b gradLoss x t μ =
      (regularizedUnprojectedStepOp lam η C σ b gradLoss x μ).map
        (ballProj (regularizedRadius lam η C κ σ t)) := rfl

/-- `regularizedProjectedStepOp` preserves finite measures. -/
instance isFiniteMeasure_regularizedProjectedStepOp {d n : ℕ} {X : Type*}
    (lam η C κ σ : ℝ) (b : ℕ) (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (regularizedProjectedStepOp lam η C κ σ b gradLoss x t μ) := by
  rw [regularizedProjectedStepOp_def]; infer_instance

/-- For $b \le n$, `regularizedProjectedStepOp` preserves probability measures. -/
theorem isProbabilityMeasure_regularizedProjectedStepOp {d n : ℕ} {X : Type*}
    (lam η C κ σ : ℝ) {b : ℕ} (hbn : b ≤ n)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (regularizedProjectedStepOp lam η C κ σ b gradLoss x t μ) := by
  rw [regularizedProjectedStepOp_def]
  have := isProbabilityMeasure_regularizedUnprojectedStepOp lam η C σ hbn gradLoss x μ
  infer_instance

/-- Law $\mu_t$ of the $t$-th iterate $W_t$ of the auxiliary ball-projected regularized DP-SGD
process starting from $W_0 = 0$ ($\mu_0 = \delta_0$, Section III.C, Eq. (19)). -/
def regularizedProjectedIterates {d n : ℕ} {X : Type*} (lam η C κ σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  iteratedKernelPushforward
    (regularizedProjectedStepOp lam η C κ σ b gradLoss x) (Measure.dirac 0) t

/-- Defining formula for `regularizedProjectedIterates`. -/
theorem regularizedProjectedIterates_def {d n : ℕ} {X : Type*} (lam η C κ σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    regularizedProjectedIterates lam η C κ σ b gradLoss x t =
      iteratedKernelPushforward
        (regularizedProjectedStepOp lam η C κ σ b gradLoss x) (Measure.dirac 0) t := rfl

/-- At $t = 0$, $\mu_0 = \delta_0$. -/
@[simp, grind =]
theorem regularizedProjectedIterates_zero {d n : ℕ} {X : Type*} (lam η C κ σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) :
    regularizedProjectedIterates lam η C κ σ b gradLoss x 0 = Measure.dirac 0 := rfl

/-- One-step recursion $\mu_{t+1} = \mathsf{K}_{t+1}(\mu_t)$. -/
@[simp, grind =]
theorem regularizedProjectedIterates_succ {d n : ℕ} {X : Type*} (lam η C κ σ : ℝ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    regularizedProjectedIterates lam η C κ σ b gradLoss x (t + 1) =
      regularizedProjectedStepOp lam η C κ σ b gradLoss x (t + 1)
        (regularizedProjectedIterates lam η C κ σ b gradLoss x t) := rfl

/-- `regularizedProjectedIterates` is a finite measure for every $t \in \mathbb{N}$. -/
instance isFiniteMeasure_regularizedProjectedIterates {d n : ℕ} {X : Type*}
    (lam η C κ σ : ℝ) (b : ℕ) (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    IsFiniteMeasure (regularizedProjectedIterates lam η C κ σ b gradLoss x t) := by
  induction t with
  | zero => rw [regularizedProjectedIterates_zero]; infer_instance
  | succ t _ih => rw [regularizedProjectedIterates_succ]; infer_instance

/-- For $b \le n$, every iterate law $\mu_t$ of the auxiliary ball-projected regularized DP-SGD
process is a probability measure. -/
theorem isProbabilityMeasure_regularizedProjectedIterates {d n : ℕ} {X : Type*}
    (lam η C κ σ : ℝ) {b : ℕ} (hbn : b ≤ n)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (x : Fin n → X) (t : ℕ) :
    IsProbabilityMeasure (regularizedProjectedIterates lam η C κ σ b gradLoss x t) :=
  isProbabilityMeasure_iteratedKernelPushforward _
    (fun s μ hμ ↦ @isProbabilityMeasure_regularizedProjectedStepOp d n X lam η C κ σ b hbn
      gradLoss x s μ hμ) (Measure.dirac 0) t

/-- Closed-ball support invariant for `regularizedProjectedIterates` (Appendix B, line 629):
for $\lambda \in (0, 1]$ and $\eta, C, \kappa, \sigma \ge 0$, $\mu_t(\mathbb{B}_d(r_t)^c) = 0$. -/
theorem regularizedProjectedIterates_compl_closedBall_eq_zero {d n : ℕ} {X : Type*}
    {lam η C κ σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (b : ℕ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (t : ℕ) :
    regularizedProjectedIterates lam η C κ σ b gradLoss x t
      (Metric.closedBall 0 (regularizedRadius lam η C κ σ t))ᶜ = 0 := by
  cases t with
  | zero =>
    rw [regularizedProjectedIterates_zero, regularizedRadius_zero,
      Measure.dirac_apply' 0 measurableSet_closedBall.compl]
    exact Set.indicator_of_notMem (by simp) _
  | succ t =>
    set r := regularizedRadius lam η C κ σ (t + 1)
    have hr : 0 ≤ r := regularizedRadius_nonneg hlam0 hlam1 hη hC hκ hσ (t + 1)
    rw [regularizedProjectedIterates_succ, regularizedProjectedStepOp_def,
      Measure.map_apply (measurable_ballProj r) measurableSet_closedBall.compl]
    have h_empty : ballProj r ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ = ∅ := by
      ext w; simp [ballProj_mem_closedBall hr w]
    simp [h_empty]

/-! ### 2. Proposition 4: Coupling Control Between Unprojected and Projected Iterates -/

/-- Cumulative distribution function $F_{\chi^2_d}(c) = \mathbb{P}(\chi^2_d \le c)$ of the
chi-squared distribution with $d$ degrees of freedom (Section III.C, Proposition 4, line 380). -/
def chiSqCDF (d : ℕ) (c : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure d).real (Set.Iic c)

/-- Defining formula for `chiSqCDF`. -/
theorem chiSqCDF_def (d : ℕ) (c : ℝ) :
    chiSqCDF d c = (TauCeti.Probability.chiSquaredMeasure d).real (Set.Iic c) := rfl

/-- `chiSqCDF d c` is nonnegative. -/
theorem chiSqCDF_nonneg (d : ℕ) (c : ℝ) : 0 ≤ chiSqCDF d c := measureReal_nonneg

/-- `chiSqCDF d c` is bounded above by $1$. -/
theorem chiSqCDF_le_one (d : ℕ) (c : ℝ) : chiSqCDF d c ≤ 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- For $\kappa \ge 0$, the standard Gaussian measure of $\mathbb{B}_d(\kappa)$ in $\mathbb{R}^d$
equals $F_{\chi^2_d}(\kappa^2) = \mathbb{P}(\chi^2_d \le \kappa^2)$ (Appendix B, line 657). -/
theorem stdGaussian_real_closedBall_eq_chiSqCDF (d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 κ) = chiSqCDF d (κ ^ 2) := by
  have h_law := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h_law
  rw [chiSqCDF_def, ← h_law, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1; ext z
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_preimage, Set.mem_Iic]
  refine ⟨fun hz ↦ pow_le_pow_left₀ (norm_nonneg z) hz 2, fun hz ↦ ?_⟩
  have h_abs : |‖z‖| ≤ |κ| := sq_le_sq.mp hz
  rwa [abs_of_nonneg (norm_nonneg z), abs_of_nonneg hκ] at h_abs

/-- For $\kappa \ge 0$, the standard Gaussian measure of $\mathbb{B}_d(\kappa)^c$ in $\mathbb{R}^d$
equals $1 - F_{\chi^2_d}(\kappa^2)$ (Appendix B, line 657). -/
theorem stdGaussian_real_compl_closedBall_eq_one_sub_chiSqCDF (d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 κ)ᶜ =
      1 - chiSqCDF d (κ ^ 2) := by
  rw [measureReal_compl measurableSet_closedBall, probReal_univ,
    stdGaussian_real_closedBall_eq_chiSqCDF d hκ]

/-- Gaussian convolution representation of `gaussianKernel d σ ∘ₘ ν` (Appendix B, line 613):
$(\mathsf{K}_{\mathrm{G}}^\sigma \nu)(A) =
\int_{\mathbb{R}^d} (\nu * \delta_{\sigma z})(A)\,\mathrm{d}G(z)$. -/
theorem gaussianKernel_comp_real_eq_integral (d : ℕ) (σ : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (gaussianKernel d σ ∘ₘ ν).real A =
      ∫ z, (ν.map (fun w ↦ w + σ • z)).real A ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let addMap : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + σ • p.2
  have hadd_meas : Measurable addMap := by fun_prop
  have h_prod : (gaussianKernel d σ ∘ₘ ν) A =
      (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) (addMap ⁻¹' A) := by
    rw [Measure.bind_apply hA (gaussianKernel d σ).aemeasurable,
      Measure.prod_apply (hA.preimage hadd_meas)]
    refine lintegral_congr fun w ↦ ?_
    rw [gaussianKernel_apply, gaussianMeasure_def, Measure.map_apply (by fun_prop) hA]; rfl
  rw [measureReal_def, h_prod, Measure.prod_apply_symm (hA.preimage hadd_meas),
    ← integral_toReal (measurable_measure_prodMk_right (hA.preimage hadd_meas)).aemeasurable
      (ae_of_all _ fun z ↦ measure_lt_top ν _)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [measureReal_def, Measure.map_apply (by fun_prop) hA]; rfl

/-- Projected Gaussian convolution representation of `(gaussianKernel d σ ∘ₘ ν).map (ballProj r)`
(Appendix B, line 626). -/
theorem map_ballProj_gaussianKernel_comp_real_eq_integral (d : ℕ) (σ r : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ((gaussianKernel d σ ∘ₘ ν).map (ballProj r)).real A =
      ∫ z, ((ν.map (fun w ↦ w + σ • z)).map (ballProj r)).real A
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [map_measureReal_apply (measurable_ballProj r) hA,
    gaussianKernel_comp_real_eq_integral d σ ν (hA.preimage (measurable_ballProj r))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [map_measureReal_apply (measurable_ballProj r) hA]

/-- Projection invariance on $\mathbb{B}_d(\kappa)$ (Appendix B, line 639):
if $\nu$ is supported on $\mathbb{B}_d(R)$ and $z \in \mathbb{B}_d(\kappa)$ with $\sigma \ge 0$
and $R + \sigma\kappa \le r$, then
$(\Pi_r)_*(\nu * \delta_{\sigma z}) = \nu * \delta_{\sigma z}$. -/
theorem map_ballProj_add_smul_eq_self {d : ℕ} {R σ κ r : ℝ}
    (hσ : 0 ≤ σ) (hr : 0 ≤ r) (hR : R + σ * κ ≤ r)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν (Metric.closedBall 0 R)ᶜ = 0)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.closedBall 0 κ) :
    (ν.map (fun w ↦ w + σ • z)).map (ballProj r) = ν.map (fun w ↦ w + σ • z) := by
  rw [Measure.map_map (measurable_ballProj r) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [ae_iff.mpr hν] with w hw
  rw [Function.comp_apply]
  refine ballProj_of_mem_closedBall hr ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hw hz ⊢
  calc
    ‖w + σ • z‖ ≤ ‖w‖ + ‖σ • z‖ := norm_add_le _ _
    _ = ‖w‖ + σ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hσ]
    _ ≤ R + σ * κ := add_le_add hw (mul_le_mul_of_nonneg_left hz hσ)
    _ ≤ r := hR

private lemma integrable_map_measureReal {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Measurable F) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    Integrable (fun z ↦ (ν.map (fun w ↦ F (w, z))).real A)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
  · have h_eq : (fun z ↦ (ν.map (fun w ↦ F (w, z))).real A) =
        fun z ↦ (ν ((fun w ↦ (w, z)) ⁻¹' (F ⁻¹' A))).toReal := by
      ext z
      have h_meas : Measurable (fun w ↦ F (w, z)) :=
        hF.comp (Measurable.prodMk measurable_id measurable_const)
      rw [measureReal_def, Measure.map_apply h_meas hA]; rfl
    rw [h_eq]
    exact (measurable_measure_prodMk_right (hA.preimage hF)).ennreal_toReal.aestronglyMeasurable
  · rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans probReal_univ.le

/-- One-step coupling recursion for Proposition 4 (Appendix B, lines 646–658):
$\|\tilde{\mu}_{t+1} - \mu_{t+1}\|_{\mathrm{TV}} \le
\|\tilde{\mu}_t - \mu_t\|_{\mathrm{TV}}\,F_{\chi^2_d}(\kappa^2) +
(1 - F_{\chi^2_d}(\kappa^2))$. -/
theorem tvDistProb_regularizedUnprojectedIterates_succ_le {d n : ℕ} {X : Type*}
    {lam η C κ σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) {b : ℕ} (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a)) (x : Fin n → X) (t : ℕ) :
    tvDistProb (regularizedUnprojectedIterates lam η C σ b gradLoss x (t + 1))
      (regularizedProjectedIterates lam η C κ σ b gradLoss x (t + 1)) ≤
      tvDistProb (regularizedUnprojectedIterates lam η C σ b gradLoss x t)
        (regularizedProjectedIterates lam η C κ σ b gradLoss x t) * chiSqCDF d (κ ^ 2) +
      (1 - chiSqCDF d (κ ^ 2)) := by
  set μU := regularizedUnprojectedIterates lam η C σ b gradLoss x t
  set μP := regularizedProjectedIterates lam η C κ σ b gradLoss x t
  have hμU := isProbabilityMeasure_regularizedUnprojectedIterates lam η C σ hbn gradLoss x t
  have hμP := isProbabilityMeasure_regularizedProjectedIterates lam η C κ σ hbn gradLoss x t
  set ΨμU := regularizedSWRSubsamplingOp lam η C b gradLoss x μU
  set ΨμP := regularizedSWRSubsamplingOp lam η C b gradLoss x μP
  have hΨμU := isProbabilityMeasure_regularizedSWRSubsamplingOp lam η C hbn gradLoss x μU
  have hΨμP := isProbabilityMeasure_regularizedSWRSubsamplingOp lam η C hbn gradLoss x μP
  have hμU_succ :=
    isProbabilityMeasure_regularizedUnprojectedIterates lam η C σ hbn gradLoss x (t + 1)
  have hμP_succ :=
    isProbabilityMeasure_regularizedProjectedIterates lam η C κ σ hbn gradLoss x (t + 1)
  set r_t := regularizedRadius lam η C κ σ t
  set r_succ := regularizedRadius lam η C κ σ (t + 1)
  have hr_succ : 0 ≤ r_succ := regularizedRadius_nonneg hlam0 hlam1 hη hC hκ hσ (t + 1)
  have hΨμP_supp : ΨμP (Metric.closedBall 0 ((1 - lam) * r_t + η * C))ᶜ = 0 :=
    regularizedSWRSubsamplingOp_compl_closedBall_eq_zero hlam1 hη hC b hgrad x
      (regularizedProjectedIterates_compl_closedBall_eq_zero hlam0 hlam1 hη hC hκ hσ b
        gradLoss x t)
  have h_rhs_nonneg :
      0 ≤ tvDistProb μU μP * chiSqCDF d (κ ^ 2) + (1 - chiSqCDF d (κ ^ 2)) :=
    add_nonneg (mul_nonneg (tvDistProb_nonneg _ _) (chiSqCDF_nonneg d (κ ^ 2)))
      (sub_nonneg.mpr (chiSqCDF_le_one d (κ ^ 2)))
  rw [← hockeyStickDiv_zero_eq_tvDistProb, hockeyStickDiv_le_iff 0 _ _ h_rhs_nonneg]
  intro A hA
  rw [Real.exp_zero, one_mul, regularizedUnprojectedIterates_succ,
    regularizedProjectedIterates_succ]
  change (regularizedUnprojectedStepOp lam η C σ b gradLoss x μU).real A -
    (regularizedProjectedStepOp lam η C κ σ b gradLoss x (t + 1) μP).real A ≤ _
  rw [regularizedProjectedStepOp_def, regularizedUnprojectedStepOp_def,
    regularizedUnprojectedStepOp_def]
  change (gaussianKernel d σ ∘ₘ ΨμU).real A -
    ((gaussianKernel d σ ∘ₘ ΨμP).map (ballProj r_succ)).real A ≤ _
  rw [gaussianKernel_comp_real_eq_integral d σ ΨμU hA,
    map_ballProj_gaussianKernel_comp_real_eq_integral d σ r_succ ΨμP hA]
  set G := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint₁ : Integrable (fun z ↦ (ΨμU.map (fun w ↦ w + σ • z)).real A) G :=
    integrable_map_measureReal ΨμU (F := fun p ↦ p.1 + σ • p.2) (by fun_prop) hA
  have hint₂ : Integrable
      (fun z ↦ ((ΨμP.map (fun w ↦ w + σ • z)).map (ballProj r_succ)).real A) G := by
    have h_comp : (fun z ↦ ((ΨμP.map (fun w ↦ w + σ • z)).map (ballProj r_succ)).real A) =
        fun z ↦ (ΨμP.map (fun w ↦ ballProj r_succ (w + σ • z))).real A := by
      ext z; rw [Measure.map_map (measurable_ballProj r_succ) (by fun_prop)]; rfl
    rw [h_comp]
    exact integrable_map_measureReal ΨμP (F := fun p ↦ ballProj r_succ (p.1 + σ • p.2))
      (by fun_prop) hA
  rw [← integral_sub hint₁ hint₂]
  let Bκ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 κ
  have hBκ : MeasurableSet Bκ := measurableSet_closedBall
  have h_pointwise (z : EuclideanSpace ℝ (Fin d)) :
      (ΨμU.map (fun w ↦ w + σ • z)).real A -
        ((ΨμP.map (fun w ↦ w + σ • z)).map (ballProj r_succ)).real A ≤
      Bκ.indicator (fun _ ↦ tvDistProb μU μP) z + Bκᶜ.indicator (fun _ ↦ (1 : ℝ)) z := by
    by_cases hz : z ∈ Bκ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (not_not.mpr hz), add_zero,
        map_ballProj_add_smul_eq_self hσ hr_succ (regularizedRadius_succ hlam0.ne' t).le
          hΨμP_supp hz]
      calc
        (ΨμU.map (fun w ↦ w + σ • z)).real A - (ΨμP.map (fun w ↦ w + σ • z)).real A ≤
            tvDistProb (ΨμU.map (fun w ↦ w + σ • z)) (ΨμP.map (fun w ↦ w + σ • z)) :=
          sub_le_tvDistProb _ _ hA
        _ = hockeyStickDiv 0 (ΨμU.map (fun w ↦ w + σ • z)) (ΨμP.map (fun w ↦ w + σ • z)) :=
          (hockeyStickDiv_zero_eq_tvDistProb _ _).symm
        _ ≤ hockeyStickDiv 0 ΨμU ΨμP := hockeyStickDiv_map_le 0 ΨμU ΨμP (by fun_prop)
        _ ≤ hockeyStickDiv 0 μU μP :=
          hockeyStickDiv_regularizedSWRSubsamplingOp_le 0 lam η C hbn hgrad x μU μP
        _ = tvDistProb μU μP := hockeyStickDiv_zero_eq_tvDistProb μU μP
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hz, zero_add]
      have h1 : (ΨμU.map (fun w ↦ w + σ • z)).real A ≤ 1 :=
        (measureReal_mono (subset_univ A)).trans_eq probReal_univ
      have h2 : 0 ≤ ((ΨμP.map (fun w ↦ w + σ • z)).map (ballProj r_succ)).real A :=
        measureReal_nonneg
      linarith
  have hint_ind₁ : Integrable (Bκ.indicator (fun _ ↦ tvDistProb μU μP)) G :=
    (integrable_const _).indicator hBκ
  have hint_ind₂ : Integrable (Bκᶜ.indicator (fun _ ↦ (1 : ℝ))) G :=
    (integrable_const _).indicator hBκ.compl
  refine (integral_mono (hint₁.sub hint₂) (hint_ind₁.add hint_ind₂) h_pointwise).trans_eq ?_
  rw [Pi.add_def, integral_add hint_ind₁ hint_ind₂, integral_indicator hBκ,
    integral_indicator hBκ.compl, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm (G.real Bκ), stdGaussian_real_closedBall_eq_chiSqCDF d hκ,
    stdGaussian_real_compl_closedBall_eq_one_sub_chiSqCDF d hκ]

/-- **Proposition 4 (`\label{Prop:RegularizedCouplingControl}`, lines 378–381, proof lines
606–660)**:
for $\lambda \in (0, 1]$, $\eta, C, \kappa, \sigma \ge 0$, $b \le n$, and measurable sample
gradients, $\|\tilde{\mu}_t - \mu_t\|_{\mathrm{TV}} \le 1 - \mathbb{P}(\chi^2_d \le \kappa^2)^t$
for all $t \ge 0$. -/
theorem tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le
    {d n : ℕ} {X : Type*} {lam η C κ σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) {b : ℕ} (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a)) (x : Fin n → X) (t : ℕ) :
    tvDistProb (regularizedUnprojectedIterates lam η C σ b gradLoss x t)
      (regularizedProjectedIterates lam η C κ σ b gradLoss x t) ≤
      1 - chiSqCDF d (κ ^ 2) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h_step := tvDistProb_regularizedUnprojectedIterates_succ_le hlam0 hlam1 hη hC hκ hσ
      hbn hgrad x t
    have h_mul := mul_le_mul_of_nonneg_right ih (chiSqCDF_nonneg d (κ ^ 2))
    have h_id : (1 - chiSqCDF d (κ ^ 2) ^ t) * chiSqCDF d (κ ^ 2) + (1 - chiSqCDF d (κ ^ 2)) =
        1 - chiSqCDF d (κ ^ 2) ^ (t + 1) := by rw [pow_succ]; ring
    linarith

/-! ### 3. Proposition 5 & Theorem 3: Repaired Statements and Compiling Counterexamples -/

private lemma regularizedRadius_sub_mul_pred {lam η C κ σ : ℝ} (hlam0 : 0 < lam)
    {t : ℕ} (ht : 1 ≤ t) :
    (1 - lam) * regularizedRadius lam η C κ σ (t - 1) + η * C =
      regularizedRadius lam η C κ σ t - σ * κ := by
  have h := regularizedRadius_sub_mul (η := η) (C := C) (κ := κ) (σ := σ) hlam0.ne' (t - 1)
  rwa [Nat.sub_add_cancel ht] at h

private lemma regularizedRadius_sub_mul_nonneg {lam η C κ σ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ regularizedRadius lam η C κ σ t - σ * κ := by
  rw [← regularizedRadius_sub_mul_pred hlam0 ht]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hlam1)
      (regularizedRadius_nonneg hlam0 hlam1 hη hC hκ hσ (t - 1))) (mul_nonneg hη hC)

private lemma theta_two_mul_regularizedRadius_sub_nonneg {ε lam η C κ σ : ℝ}
    (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ theta ε (2 * (regularizedRadius lam η C κ σ t - σ * κ) / σ) :=
  theta_nonneg hε (div_nonneg
    (mul_nonneg zero_le_two (regularizedRadius_sub_mul_nonneg hlam0 hlam1 hη hC hκ hσ.le ht))
    hσ.le)

/-- Pairwise diameter bound on $\psi_B(\mathbb{B}_d(r_{t-1}))$ for $t \ge 1$ (repaired Appendix B,
lines 674–677): $\|\psi_B(w_1) - \psi'_{B'}(w_2)\| \le 2(r_t - \sigma\kappa)$ for all
$w_1, w_2 \in \mathbb{B}_d(r_{t-1})$. -/
theorem norm_regularizedBatchUpdate_sub_le {d n : ℕ} {X : Type*}
    {lam η C κ σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) {t : ℕ} (ht : 1 ≤ t)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x x' : Fin n → X) (B B' : Finset (Fin n)) {w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (hw₁ : w₁ ∈ Metric.closedBall 0 (regularizedRadius lam η C κ σ (t - 1)))
    (hw₂ : w₂ ∈ Metric.closedBall 0 (regularizedRadius lam η C κ σ (t - 1))) :
    ‖regularizedBatchUpdate lam η C gradLoss x B w₁ -
      regularizedBatchUpdate lam η C gradLoss x' B' w₂‖ ≤
      2 * (regularizedRadius lam η C κ σ t - σ * κ) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
  have h_rad := regularizedRadius_sub_mul_pred (η := η) (C := C) (κ := κ) (σ := σ) hlam0 ht
  have h1 := (norm_regularizedBatchUpdate_le hlam1 hη hC gradLoss x B hw₁).trans_eq h_rad
  have h2 := (norm_regularizedBatchUpdate_le hlam1 hη hC gradLoss x' B' hw₂).trans_eq h_rad
  linarith [norm_sub_le (regularizedBatchUpdate lam η C gradLoss x B w₁)
    (regularizedBatchUpdate lam η C gradLoss x' B' w₂)]

/-- Single-batch Gaussian kernel contraction on $\mathbb{B}_d(r_{t-1})$ (repaired Appendix B,
line 679). -/
theorem hockeyStickDiv_gaussianKernel_regularizedBatchUpdate_le {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x x' : Fin n → X) (B : Finset (Fin n))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Metric.closedBall 0 (regularizedRadius lam η C κ σ (t - 1)))ᶜ = 0)
    (hν : ν (Metric.closedBall 0 (regularizedRadius lam η C κ σ (t - 1)))ᶜ = 0) :
    hockeyStickDiv ε
      (gaussianKernel d σ ∘ₘ μ.map (regularizedBatchUpdate lam η C gradLoss x B))
      (gaussianKernel d σ ∘ₘ ν.map (regularizedBatchUpdate lam η C gradLoss x' B)) ≤
      theta ε (2 * (regularizedRadius lam η C κ σ t - σ * κ) / σ) *
        hockeyStickDiv ε (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
          (ν.map (regularizedBatchUpdate lam η C gradLoss x' B)) := by
  set R := regularizedRadius lam η C κ σ t - σ * κ
  have h_rad := regularizedRadius_sub_mul_pred (η := η) (C := C) (κ := κ) (σ := σ) hlam0 ht
  have hR_nonneg := regularizedRadius_sub_mul_nonneg hlam0 hlam1 hη hC hκ hσ.le ht
  have hθ_nonneg := theta_two_mul_regularizedRadius_sub_nonneg hε hlam0 hlam1 hη hC hκ hσ ht
  have hμ_map_supp :
      (μ.map (regularizedBatchUpdate lam η C gradLoss x B)) (Metric.closedBall 0 R)ᶜ = 0 := by
    dsimp [R]; rw [← h_rad]
    exact map_regularizedBatchUpdate_compl_closedBall_eq_zero hlam1 hη hC hgrad x B hμ
  have hν_map_supp :
      (ν.map (regularizedBatchUpdate lam η C gradLoss x' B)) (Metric.closedBall 0 R)ᶜ = 0 := by
    dsimp [R]; rw [← h_rad]
    exact map_regularizedBatchUpdate_compl_closedBall_eq_zero hlam1 hη hC hgrad x' B hν
  refine hockeyStickDiv_comp_le_of_pairwise_le hε
    (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
    (ν.map (regularizedBatchUpdate lam η C gradLoss x' B))
    hμ_map_supp hν_map_supp (gaussianKernel d σ) hθ_nonneg fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂
  have h_dist : ‖u₁ - u₂‖ / σ ≤ 2 * R / σ :=
    div_le_div_of_nonneg_right (by linarith [norm_sub_le u₁ u₂]) hσ.le
  have h_theta_mono : theta ε (‖u₁ - u₂‖ / σ) ≤ theta ε (2 * R / σ) :=
    monotoneOn_theta_Ici hε
      (Set.mem_Ici.mpr (div_nonneg (norm_nonneg _) hσ.le))
      (Set.mem_Ici.mpr (div_nonneg (mul_nonneg zero_le_two hR_nonneg) hσ.le)) h_dist
  rw [hockeyStickDiv_le_iff ε _ _ hθ_nonneg]
  intro A hA
  exact (gaussianKernel_sub_exp_mul_le_theta hσ ε hε u₁ u₂ hA).trans h_theta_mono

private lemma comp_finset_sum {W W' ι : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (K : Kernel W W') (s : Finset ι) (μ : ι → Measure W) :
    K ∘ₘ (∑ i ∈ s, μ i) = ∑ i ∈ s, (K ∘ₘ μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Measure.comp_add, ih, Finset.sum_insert ha]

/-- **Proposition 5 (`\label{Proposition:RegularizedCoupledNonLinearSDPI}`, repaired with diameter
factor $2$, lines 385–391, proof lines 662–699)**:
for adjacent datasets $x, x'$, $1 \le b \le n$, $t \ge 1$, $\varepsilon \ge 0$,
$\lambda \in (0, 1]$, $\eta, C, \kappa \ge 0$, $\sigma > 0$, measurable sample gradients, and
probability measures $\mu, \nu$ supported on $\mathcal{W}_{t-1} = \mathbb{B}_d(r_{t-1})$,
$$\mathsf{E}_\varepsilon(\mathsf{K}_t \mu \Vert \mathsf{K}'_t \nu) \le
  \left(1 - \frac{b}{n}\right)
    \theta_\varepsilon\!\left(\frac{2(r_t - \sigma\kappa)}{\sigma}\right)
    \mathsf{E}_\varepsilon(\mu \Vert \nu) +
  \frac{b}{n} \theta_\varepsilon\!\left(\frac{2(r_t - \sigma\kappa)}{\sigma}\right).$$ -/
theorem hockeyStickDiv_regularizedProjectedStepOp_le {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x') {t : ℕ} (ht : 1 ≤ t)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Metric.closedBall 0 (regularizedRadius lam η C κ σ (t - 1)))ᶜ = 0)
    (hν : ν (Metric.closedBall 0 (regularizedRadius lam η C κ σ (t - 1)))ᶜ = 0) :
    hockeyStickDiv ε (regularizedProjectedStepOp lam η C κ σ b gradLoss x t μ)
      (regularizedProjectedStepOp lam η C κ σ b gradLoss x' t ν) ≤
      (1 - (b : ℝ) / (n : ℝ)) *
        theta ε (2 * (regularizedRadius lam η C κ σ t - σ * κ) / σ) * hockeyStickDiv ε μ ν +
      ((b : ℝ) / (n : ℝ)) * theta ε (2 * (regularizedRadius lam η C κ σ t - σ * κ) / σ) := by
  rcases (InformationTheory.adjacentDatasets_iff x x').mp hxx' with ⟨i₀, hi₀⟩
  set r_t := regularizedRadius lam η C κ σ t
  set θ := theta ε (2 * (r_t - σ * κ) / σ)
  have hθ_nonneg : 0 ≤ θ :=
    theta_two_mul_regularizedRadius_sub_nonneg hε hlam0 hlam1 hη hC hκ hσ ht
  have hchoose_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have h_step_dpi :
      hockeyStickDiv ε (regularizedProjectedStepOp lam η C κ σ b gradLoss x t μ)
        (regularizedProjectedStepOp lam η C κ σ b gradLoss x' t ν) ≤
      hockeyStickDiv ε (regularizedUnprojectedStepOp lam η C σ b gradLoss x μ)
        (regularizedUnprojectedStepOp lam η C σ b gradLoss x' ν) :=
    hockeyStickDiv_map_le ε _ _ (measurable_ballProj r_t)
  have h_unproj_sum (y : Fin n → X) (m : Measure (EuclideanSpace ℝ (Fin d))) :
      regularizedUnprojectedStepOp lam η C σ b gradLoss y m =
        ∑ B ∈ regBatchFinset n b, ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
          (gaussianKernel d σ ∘ₘ m.map (regularizedBatchUpdate lam η C gradLoss y B)) := by
    rw [regularizedUnprojectedStepOp_def, regularizedSWRSubsamplingOp_def,
      comp_finset_sum (gaussianKernel d σ)]
    exact Finset.sum_congr rfl fun B _ ↦ Measure.comp_smul _
  have h_sum_le :
      hockeyStickDiv ε (regularizedUnprojectedStepOp lam η C σ b gradLoss x μ)
        (regularizedUnprojectedStepOp lam η C σ b gradLoss x' ν) ≤
      ∑ B ∈ regBatchFinset n b, (n.choose b : ℝ)⁻¹ *
        (θ * hockeyStickDiv ε (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
          (ν.map (regularizedBatchUpdate lam η C gradLoss x' B))) := by
    rw [h_unproj_sum x μ, h_unproj_sum x' ν]
    refine (hockeyStickDiv_finset_sum_smul_le ε (regBatchFinset n b)
      (fun _ ↦ (n.choose b : ℝ)⁻¹) (fun _ _ ↦ inv_nonneg.mpr hchoose_pos.le) _ _).trans ?_
    refine Finset.sum_le_sum fun B _ ↦
      mul_le_mul_of_nonneg_left
        (hockeyStickDiv_gaussianKernel_regularizedBatchUpdate_le hε hlam0 hlam1 hη hC hκ hσ ht
          hgrad x x' B μ ν hμ hν) (inv_nonneg.mpr hchoose_pos.le)
  have h_split :
      (∑ B ∈ regBatchFinset n b, (n.choose b : ℝ)⁻¹ *
        (θ * hockeyStickDiv ε (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
          (ν.map (regularizedBatchUpdate lam η C gradLoss x' B)))) ≤
      (1 - (b : ℝ) / (n : ℝ)) * θ * hockeyStickDiv ε μ ν + ((b : ℝ) / (n : ℝ)) * θ := by
    rw [← Finset.sum_filter_add_sum_filter_not (regBatchFinset n b)
      (fun B : Finset (Fin n) ↦ i₀ ∉ B)]
    have h_notMem :
        (∑ B ∈ (regBatchFinset n b).filter (fun B ↦ i₀ ∉ B), (n.choose b : ℝ)⁻¹ *
          (θ * hockeyStickDiv ε (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
            (ν.map (regularizedBatchUpdate lam η C gradLoss x' B)))) ≤
        (1 - (b : ℝ) / (n : ℝ)) * θ * hockeyStickDiv ε μ ν := by
      refine (Finset.sum_le_sum
        (g := fun _ ↦ (n.choose b : ℝ)⁻¹ * (θ * hockeyStickDiv ε μ ν)) fun B hB ↦ ?_).trans_eq ?_
      · have hi₀_notMem : i₀ ∉ B := (Finset.mem_filter.mp hB).2
        have h_eq : regularizedBatchUpdate lam η C gradLoss x B =
            regularizedBatchUpdate lam η C gradLoss x' B :=
          regularizedBatchUpdate_eq_of_forall_mem lam η C gradLoss fun i hi ↦
            hi₀ i fun h_eq_i₀ ↦ hi₀_notMem (h_eq_i₀ ▸ hi)
        rw [← h_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (hockeyStickDiv_map_le ε μ ν
              (measurable_regularizedBatchUpdate lam η C hgrad x B)) hθ_nonneg)
          (inv_nonneg.mpr hchoose_pos.le)
      · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          sum_regBatchFinset_filter_notMem_inv_choose hb hbn i₀, mul_assoc]
    have h_mem :
        (∑ B ∈ (regBatchFinset n b).filter (fun B ↦ ¬i₀ ∉ B), (n.choose b : ℝ)⁻¹ *
          (θ * hockeyStickDiv ε (μ.map (regularizedBatchUpdate lam η C gradLoss x B))
            (ν.map (regularizedBatchUpdate lam η C gradLoss x' B)))) ≤
        ((b : ℝ) / (n : ℝ)) * θ := by
      rw [Finset.filter_congr (fun _ _ ↦ not_not)]
      refine (Finset.sum_le_sum (g := fun _ ↦ (n.choose b : ℝ)⁻¹ * (θ * 1)) fun B _ ↦
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hockeyStickDiv_le_one ε _ _) hθ_nonneg)
          (inv_nonneg.mpr hchoose_pos.le)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← mul_assoc,
        sum_regBatchFinset_filter_mem_inv_choose hb hbn i₀]
    exact add_le_add h_notMem h_mem
  exact h_step_dpi.trans (h_sum_le.trans h_split)

/-- Bound on $\mathsf{E}_\varepsilon(\mu_T \Vert \mu'_T)$ for the auxiliary ball-projected
regularized DP-SGD iterates by combining Repaired Proposition 5 with Lemma 1
(Appendix B, line 716). -/
theorem hockeyStickDiv_regularizedProjectedIterates_le {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x') (T : ℕ) :
    hockeyStickDiv ε (regularizedProjectedIterates lam η C κ σ b gradLoss x T)
      (regularizedProjectedIterates lam η C κ σ b gradLoss x' T) ≤
      ((b : ℝ) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (1 - (b : ℝ) / (n : ℝ)) ^ (T - t) *
        ∏ s ∈ Finset.Icc t T, theta ε (2 * (regularizedRadius lam η C κ σ s - σ * κ) / σ) := by
  set θ : ℕ → ℝ := fun s ↦ theta ε (2 * (regularizedRadius lam η C κ σ s - σ * κ) / σ)
  set p : ℝ := (b : ℝ) / (n : ℝ)
  have hp_le_one : p ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (hb.trans hbn))).mpr (Nat.cast_le.mpr hbn)
  have hθ_nonneg (s : ℕ) (hs : 1 ≤ s) : 0 ≤ θ s :=
    theta_two_mul_regularizedRadius_sub_nonneg hε hlam0 hlam1 hη hC hκ hσ hs
  have h_lemma1 :=
    hockeyStickDiv_iteratedKernelPushforward_le ε
      (regularizedProjectedStepOp lam η C κ σ b gradLoss x)
      (regularizedProjectedStepOp lam η C κ σ b gradLoss x')
      (Measure.dirac 0) (Measure.dirac 0) (fun s ↦ (1 - p) * θ s) (fun s ↦ p * θ s) T
      (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hp_le_one) (hθ_nonneg s (Finset.mem_Icc.mp hs).1))
      (fun t ht ↦ by
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hμ_prob := isProbabilityMeasure_regularizedProjectedIterates lam η C κ σ hbn gradLoss
          x (t - 1)
        have hν_prob := isProbabilityMeasure_regularizedProjectedIterates lam η C κ σ hbn gradLoss
          x' (t - 1)
        exact hockeyStickDiv_regularizedProjectedStepOp_le hε hlam0 hlam1 hη hC hκ hσ hb hbn
          hgrad hxx' ht1 (regularizedProjectedIterates lam η C κ σ b gradLoss x (t - 1))
          (regularizedProjectedIterates lam η C κ σ b gradLoss x' (t - 1))
          (regularizedProjectedIterates_compl_closedBall_eq_zero hlam0 hlam1 hη hC hκ hσ.le b
            gradLoss x (t - 1))
          (regularizedProjectedIterates_compl_closedBall_eq_zero hlam0 hlam1 hη hC hκ hσ.le b
            gradLoss x' (t - 1)))
  rw [hockeyStickDiv_self_of_nonneg hε (Measure.dirac 0), mul_zero, zero_add] at h_lemma1
  refine h_lemma1.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
  have h_prod_split :
      (∏ j ∈ Finset.Icc (t + 1) T, (1 - p) * θ j) =
        (1 - p) ^ (T - t) * ∏ j ∈ Finset.Icc (t + 1) T, θ j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have h_card : T + 1 - (t + 1) = T - t := by omega
    rw [h_card]
  have h_insert : insert t (Finset.Icc (t + 1) T) = Finset.Icc t T := by
    ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have ht_notMem : t ∉ Finset.Icc (t + 1) T := by simp only [Finset.mem_Icc]; omega
  have h_prod_theta :
      θ t * (∏ j ∈ Finset.Icc (t + 1) T, θ j) = ∏ s ∈ Finset.Icc t T, θ s := by
    rw [← Finset.prod_insert ht_notMem, h_insert]
  rw [h_prod_split, ← h_prod_theta]; ring

/-- **Theorem 3 (`\label{Theorem:RegularizedDPSGD}`, repaired with diameter factor $2$ and sharp
$b / n$ prefactor, Eq. (21), lines 395–403, proof lines 701–717)**:
for adjacent datasets $x, x'$, $1 \le b \le n$, $\varepsilon \ge 0$, $\lambda \in (0, 1]$,
$\eta, C, \kappa \ge 0$, $\sigma > 0$, measurable sample gradients, and $T \in \mathbb{N}$
iterations, the unprojected regularized DP-SGD iterate laws $\tilde{\mu}_T, \tilde{\mu}'_T$ satisfy
$$\mathsf{E}_\varepsilon(\tilde{\mu}_T \Vert \tilde{\mu}'_T) \le
  (1 + e^\varepsilon)\Big[1 - \mathbb{P}(\chi^2_d \le \kappa^2)^T\Big] +
  \frac{b}{n} \sum_{t=1}^T \left(1 - \frac{b}{n}\right)^{T-t}
    \prod_{s=t}^T \theta_\varepsilon\!\left(\frac{2(r_s - \sigma\kappa)}{\sigma}\right).$$ -/
theorem hockeyStickDiv_regularizedUnprojectedIterates_le {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x') (T : ℕ) :
    hockeyStickDiv ε (regularizedUnprojectedIterates lam η C σ b gradLoss x T)
      (regularizedUnprojectedIterates lam η C σ b gradLoss x' T) ≤
      (1 + Real.exp ε) * (1 - chiSqCDF d (κ ^ 2) ^ T) +
        ((b : ℝ) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (1 - (b : ℝ) / (n : ℝ)) ^ (T - t) *
          ∏ s ∈ Finset.Icc t T, theta ε (2 * (regularizedRadius lam η C κ σ s - σ * κ) / σ) := by
  have h1 := isProbabilityMeasure_regularizedUnprojectedIterates lam η C σ hbn gradLoss x T
  have h2 := isProbabilityMeasure_regularizedUnprojectedIterates lam η C σ hbn gradLoss x' T
  have h3 := isProbabilityMeasure_regularizedProjectedIterates lam η C κ σ hbn gradLoss x T
  have h4 := isProbabilityMeasure_regularizedProjectedIterates lam η C κ σ hbn gradLoss x' T
  have h_liu := hockeyStickDiv_le_tvDistProb_add_add_exp_mul_tvDistProb ε
    (regularizedUnprojectedIterates lam η C σ b gradLoss x T)
    (regularizedUnprojectedIterates lam η C σ b gradLoss x' T)
    (regularizedProjectedIterates lam η C κ σ b gradLoss x T)
    (regularizedProjectedIterates lam η C κ σ b gradLoss x' T)
  have h_tv₁ := tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le
    hlam0 hlam1 hη hC hκ hσ.le hbn hgrad x T
  have h_tv₂ := tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le
    hlam0 hlam1 hη hC hκ hσ.le hbn hgrad x' T
  have h_proj := hockeyStickDiv_regularizedProjectedIterates_le hε hlam0 hlam1 hη hC hκ hσ
    hb hbn hgrad hxx' T
  have h_exp_tv₂ := mul_le_mul_of_nonneg_left h_tv₂ (Real.exp_nonneg ε)
  linarith

/-- **Theorem 3 (`\label{Theorem:RegularizedDPSGD}`, repaired with diameter factor $2$ and the
paper's $b / (n - b)$ prefactor for $1 \le b < n$, Eq. (21), lines 395–403)**:
since $\frac{b}{n} \le \frac{b}{n - b}$ for $1 \le b < n$, the unprojected regularized DP-SGD
iterate laws also satisfy the paper's $b / (n - b)$-prefactor bound. -/
theorem hockeyStickDiv_regularizedUnprojectedIterates_le_div_sub {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x') (T : ℕ) :
    hockeyStickDiv ε (regularizedUnprojectedIterates lam η C σ b gradLoss x T)
      (regularizedUnprojectedIterates lam η C σ b gradLoss x' T) ≤
      (1 + Real.exp ε) * (1 - chiSqCDF d (κ ^ 2) ^ T) +
        ((b : ℝ) / ((n : ℝ) - (b : ℝ))) * ∑ t ∈ Finset.Icc 1 T,
          (1 - (b : ℝ) / (n : ℝ)) ^ (T - t) *
            ∏ s ∈ Finset.Icc t T, theta ε (2 * (regularizedRadius lam η C κ σ s - σ * κ) / σ) := by
  refine (hockeyStickDiv_regularizedUnprojectedIterates_le hε hlam0 hlam1 hη hC hκ hσ
    hb hbn.le hgrad hxx' T).trans ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ ?_) _
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg b)
      (sub_pos.mpr (Nat.cast_lt.mpr hbn)) (by linarith)
  · have hp_le_one : (b : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (hb.trans hbn.le))).mpr (Nat.cast_le.mpr hbn.le)
    refine Finset.sum_nonneg fun t ht ↦
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hp_le_one) _) (Finset.prod_nonneg fun s hs ↦
        theta_two_mul_regularizedRadius_sub_nonneg hε hlam0 hlam1 hη hC hκ hσ
          ((Finset.mem_Icc.mp ht).1.trans (Finset.mem_Icc.mp hs).1))

/-- **Theorem 3 (`\label{Theorem:RegularizedDPSGD}`, `InformationTheory.IsDifferentiallyPrivate`
form with sharp $b / n$ prefactor, Eq. (21), lines 395–403)**. -/
theorem isDifferentiallyPrivate_regularizedUnprojectedIterates {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a)) (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ regularizedUnprojectedIterates lam η C σ b gradLoss x T) ε
      ((1 + Real.exp ε) * (1 - chiSqCDF d (κ ^ 2) ^ T) +
        ((b : ℝ) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (1 - (b : ℝ) / (n : ℝ)) ^ (T - t) *
          ∏ s ∈ Finset.Icc t T, theta ε (2 * (regularizedRadius lam η C κ σ s - σ * κ) / σ)) := by
  refine (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun x x' hxx' ↦ ?_
  have h1 := hockeyStickDiv_regularizedUnprojectedIterates_le hε hlam0 hlam1 hη hC hκ hσ
    hb hbn hgrad hxx' T
  exact (isApproxIndistinguishable_iff_hockeyStickDiv_le ((hockeyStickDiv_nonneg _ _ _).trans h1)
    _ _).mpr ⟨h1, hockeyStickDiv_regularizedUnprojectedIterates_le hε hlam0 hlam1 hη hC hκ hσ
      hb hbn hgrad hxx'.symm T⟩

/-- **Theorem 3 (`\label{Theorem:RegularizedDPSGD}`, `InformationTheory.IsDifferentiallyPrivate`
form with the paper's $b / (n - b)$ prefactor for $1 \le b < n$, Eq. (21), lines 395–403)**. -/
theorem isDifferentiallyPrivate_regularizedUnprojectedIterates_div_sub {d n : ℕ} {X : Type*}
    {ε lam η C κ σ : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hσ : 0 < σ) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a)) (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ regularizedUnprojectedIterates lam η C σ b gradLoss x T) ε
      ((1 + Real.exp ε) * (1 - chiSqCDF d (κ ^ 2) ^ T) +
        ((b : ℝ) / ((n : ℝ) - (b : ℝ))) * ∑ t ∈ Finset.Icc 1 T,
          (1 - (b : ℝ) / (n : ℝ)) ^ (T - t) * ∏ s ∈ Finset.Icc t T,
            theta ε (2 * (regularizedRadius lam η C κ σ s - σ * κ) / σ)) := by
  refine (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun x x' hxx' ↦ ?_
  have h1 := hockeyStickDiv_regularizedUnprojectedIterates_le_div_sub hε hlam0 hlam1 hη hC hκ hσ
    hb hbn hgrad hxx' T
  exact (isApproxIndistinguishable_iff_hockeyStickDiv_le ((hockeyStickDiv_nonneg _ _ _).trans h1)
    _ _).mpr ⟨h1, hockeyStickDiv_regularizedUnprojectedIterates_le_div_sub hε hlam0 hlam1 hη hC hκ
      hσ hb hbn hgrad hxx'.symm T⟩

/-! #### Compiling Counterexamples to Un-Doubled Proposition 5 and Un-Doubled Theorem 3 -/
/-- Sample gradient $\nabla_w \ell(w, a) = a e_0$ of $\ell(w, a) = a w_0$ on $\mathbb{R}^1$
witnessing the missing diameter factor of $2$ in Proposition 5 and Theorem 3. -/
def ceGradLoss (_w : EuclideanSpace ℝ (Fin 1)) (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  a • EuclideanSpace.single 0 1

/-- `ceGradLoss` is measurable in $w$ for every sample $a \in \mathbb{R}$. -/
theorem measurable_ceGradLoss (a : ℝ) : Measurable (fun w ↦ ceGradLoss w a) := measurable_const

/-- Reference 4-sample 1D dataset $x = (1, 1, 1, 1)$. -/
def ceDatasetX : Fin 4 → ℝ := fun _ ↦ 1

/-- Neighboring 4-sample 1D dataset $x' = (-1, 1, 1, 1)$ differing from `ceDatasetX` at $0$. -/
def ceDatasetX' : Fin 4 → ℝ := Function.update ceDatasetX 0 (-1)

/-- `ceDatasetX'` and `ceDatasetX` are adjacent datasets (`InformationTheory.AdjacentDatasets`). -/
theorem adjacentDatasets_ceDatasetX'_ceDatasetX :
    InformationTheory.AdjacentDatasets ceDatasetX' ceDatasetX :=
  (InformationTheory.adjacentDatasets_iff _ _).mpr ⟨0, fun _ hi ↦ Function.update_of_ne hi _ _⟩

private def ceVecPos : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
private def ceVecNeg : EuclideanSpace ℝ (Fin 1) := (-1 / 2 : ℝ) • EuclideanSpace.single 0 1

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  simp [PiLp.norm_single]

private lemma ceVecPos_sub_ceVecNeg :
    ceVecPos - ceVecNeg = EuclideanSpace.single 0 (1 : ℝ) := by
  dsimp [ceVecPos, ceVecNeg]; rw [← sub_smul]; norm_num

private lemma norm_ceVecPos_sub_ceVecNeg : ‖ceVecPos - ceVecNeg‖ = 1 := by
  rw [ceVecPos_sub_ceVecNeg, norm_single_zero_one]

private lemma ceVecPos_ne_ceVecNeg : ceVecPos ≠ ceVecNeg := by
  intro h; have hnorm : ‖ceVecPos - ceVecNeg‖ = 0 := by simp [h]
  linarith [norm_ceVecPos_sub_ceVecNeg]

private lemma regularizedBatchUpdate_ceGradLoss_singleton (x : Fin 4 → ℝ) (i : Fin 4)
    (hxi : |x i| ≤ 1) :
    regularizedBatchUpdate (1 / 2) (1 / 2) 1 ceGradLoss x {i} 0 =
      (-(1 / 2 : ℝ) * x i) • EuclideanSpace.single 0 1 := by
  rw [regularizedBatchUpdate_def, smul_zero, zero_sub, Finset.card_singleton, Nat.cast_one,
    div_one, Finset.sum_singleton]
  have hclip : clip 1 (ceGradLoss 0 (x i)) = (x i) • EuclideanSpace.single 0 1 := by
    dsimp [ceGradLoss]; refine clip_of_norm_le zero_le_one ?_
    rw [norm_smul, norm_single_zero_one, Real.norm_eq_abs, mul_one]; exact hxi
  change -((1 / 2 : ℝ) • clip 1 (ceGradLoss 0 (x i))) = _
  rw [hclip, smul_smul, ← neg_smul]; ring_nf

private lemma map_dirac_regularizedBatchUpdate_ceGradLoss (x : Fin 4 → ℝ) (i : Fin 4)
    (hxi : |x i| ≤ 1) :
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map
      (regularizedBatchUpdate (1 / 2) (1 / 2) 1 ceGradLoss x {i}) =
      Measure.dirac ((-(1 / 2 : ℝ) * x i) • EuclideanSpace.single 0 1) := by
  rw [Measure.map_dirac' (measurable_regularizedBatchUpdate _ _ _ measurable_ceGradLoss _ {i}),
    regularizedBatchUpdate_ceGradLoss_singleton x i hxi]

private lemma regularizedSWRSubsamplingOp_ceDatasetX_dirac_zero :
    regularizedSWRSubsamplingOp (1 / 2) (1 / 2) 1 1 ceGradLoss ceDatasetX (Measure.dirac 0) =
      Measure.dirac ceVecNeg := by
  rw [regularizedSWRSubsamplingOp_def]
  have h_term : ∀ B ∈ regBatchFinset 4 1,
      ENNReal.ofReal (((4 : ℕ).choose 1 : ℝ)⁻¹) •
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map
          (regularizedBatchUpdate (1 / 2) (1 / 2) 1 ceGradLoss ceDatasetX B) =
      ENNReal.ofReal (4⁻¹ : ℝ) • Measure.dirac ceVecNeg := fun B hB ↦ by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_regBatchFinset.mp hB)
    rw [map_dirac_regularizedBatchUpdate_ceGradLoss ceDatasetX i (by simp [ceDatasetX])]
    dsimp [ceDatasetX, ceVecNeg]; norm_num
  have h_four : ((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4⁻¹ : ℝ) = 1 := by
    rw [← ENNReal.ofReal_natCast 4, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  rw [Finset.sum_congr rfl h_term, Finset.sum_const, card_regBatchFinset,
    show (4 : ℕ).choose 1 = 4 by decide, ← smul_assoc, nsmul_eq_mul, h_four, one_smul]

private lemma regularizedSWRSubsamplingOp_ceDatasetX'_dirac_zero :
    regularizedSWRSubsamplingOp (1 / 2) (1 / 2) 1 1 ceGradLoss ceDatasetX' (Measure.dirac 0) =
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac ceVecPos +
        ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac ceVecNeg := by
  rw [regularizedSWRSubsamplingOp_def]
  have h0_mem : ({0} : Finset (Fin 4)) ∈ regBatchFinset 4 1 := by
    rw [mem_regBatchFinset, Finset.card_singleton]
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hx'0 : ceDatasetX' 0 = -1 := Function.update_self 0 (-1) ceDatasetX
  have h_first :
      ENNReal.ofReal (((4 : ℕ).choose 1 : ℝ)⁻¹) •
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map
          (regularizedBatchUpdate (1 / 2) (1 / 2) 1 ceGradLoss ceDatasetX' {0}) =
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac ceVecPos := by
    rw [map_dirac_regularizedBatchUpdate_ceGradLoss ceDatasetX' 0 (by rw [hx'0]; norm_num), hx'0]
    dsimp [ceVecPos]; norm_num
  have h_rest :
      (∑ B ∈ (regBatchFinset 4 1).erase {0},
        ENNReal.ofReal (((4 : ℕ).choose 1 : ℝ)⁻¹) •
          (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map
            (regularizedBatchUpdate (1 / 2) (1 / 2) 1 ceGradLoss ceDatasetX' B)) =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac ceVecNeg := by
    have h_term : ∀ B ∈ (regBatchFinset 4 1).erase {0},
        ENNReal.ofReal (((4 : ℕ).choose 1 : ℝ)⁻¹) •
          (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map
            (regularizedBatchUpdate (1 / 2) (1 / 2) 1 ceGradLoss ceDatasetX' B) =
        ENNReal.ofReal (4⁻¹ : ℝ) • Measure.dirac ceVecNeg := fun B hB ↦ by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_regBatchFinset.mp (Finset.mem_erase.mp hB).2)
      have hx'i : ceDatasetX' i = 1 :=
        Function.update_of_ne (fun h ↦ (Finset.mem_erase.mp hB).1 (by rw [h])) (-1) ceDatasetX
      rw [map_dirac_regularizedBatchUpdate_ceGradLoss ceDatasetX' i (by rw [hx'i]; norm_num), hx'i]
      dsimp [ceVecNeg]; norm_num
    have h_three : ((3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4⁻¹ : ℝ) = ENNReal.ofReal (3 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_natCast 3, ← ENNReal.ofReal_mul (by positivity)]; norm_num
    rw [Finset.sum_congr rfl h_term, Finset.sum_const, Finset.card_erase_of_mem h0_mem,
      card_regBatchFinset, show (4 : ℕ).choose 1 - 1 = 3 by decide, ← smul_assoc, nsmul_eq_mul,
      h_three]
  rw [h_first, h_rest]

private lemma regularizedUnprojectedStepOp_ceDatasetX_dirac_zero :
    regularizedUnprojectedStepOp (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX (Measure.dirac 0) =
      gaussianKernel 1 1 ceVecNeg := by
  rw [regularizedUnprojectedStepOp_def, regularizedSWRSubsamplingOp_ceDatasetX_dirac_zero,
    Measure.dirac_bind (gaussianKernel 1 1).measurable]

private lemma regularizedUnprojectedStepOp_ceDatasetX'_dirac_zero :
    regularizedUnprojectedStepOp (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX' (Measure.dirac 0) =
      ENNReal.ofReal (1 / 4 : ℝ) • gaussianKernel 1 1 ceVecPos +
        ENNReal.ofReal (3 / 4 : ℝ) • gaussianKernel 1 1 ceVecNeg := by
  rw [regularizedUnprojectedStepOp_def, regularizedSWRSubsamplingOp_ceDatasetX'_dirac_zero,
    Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
    Measure.dirac_bind (gaussianKernel 1 1).measurable,
    Measure.dirac_bind (gaussianKernel 1 1).measurable]

private def ceProjMap (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 : ℝ)⁻¹ * ⟪‖ceVecPos - ceVecNeg‖⁻¹ • (ceVecPos - ceVecNeg), w - ceVecNeg⟫

private def ceHalfSpace : Set (EuclideanSpace ℝ (Fin 1)) :=
  ceProjMap ⁻¹' Set.Ioi (0 / 1 + (1 : ℝ) / 2)

private lemma measurableSet_ceHalfSpace : MeasurableSet ceHalfSpace :=
  measurableSet_Ioi.preimage (by unfold ceProjMap; fun_prop)

private lemma mem_ceHalfSpace_iff (w : EuclideanSpace ℝ (Fin 1)) :
    w ∈ ceHalfSpace ↔ 0 < ⟪EuclideanSpace.single 0 (1 : ℝ), w⟫ := by
  rw [ceHalfSpace, Set.mem_preimage, Set.mem_Ioi, ceProjMap, norm_ceVecPos_sub_ceVecNeg,
    ceVecPos_sub_ceVecNeg, inv_one, one_smul, one_mul, inner_sub_right]
  have h_inner_neg : ⟪EuclideanSpace.single 0 (1 : ℝ), ceVecNeg⟫ = -1 / 2 := by
    dsimp [ceVecNeg]; rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_single_zero_one]
    norm_num
  rw [h_inner_neg]; constructor <;> intro h <;> linarith

private lemma ballProj_preimage_ceHalfSpace {r : ℝ} (hr : 0 < r) :
    ballProj r ⁻¹' ceHalfSpace = ceHalfSpace := by
  ext w
  simp only [Set.mem_preimage, mem_ceHalfSpace_iff, ballProj_def, clip_def, inner_smul_right]
  by_cases hw0 : w = 0
  · subst hw0; simp
  · exact mul_pos_iff_of_pos_left (lt_min zero_lt_one (div_pos hr (norm_pos_iff.mpr hw0)))

private lemma gaussianKernel_ceVecPos_sub_ceVecNeg_ceHalfSpace :
    (gaussianKernel 1 1 ceVecPos).real ceHalfSpace -
      (gaussianKernel 1 1 ceVecNeg).real ceHalfSpace = theta 0 1 := by
  have hP : Measurable ceProjMap := by unfold ceProjMap; fun_prop
  have h1 := map_gaussianKernel_proj_first (d := 1) (σ := 1) zero_lt_one ceVecPos_ne_ceVecNeg
  have h2 := map_gaussianKernel_proj_second (d := 1) (σ := 1) zero_lt_one ceVecPos_ne_ceVecNeg
  change (gaussianKernel 1 1 ceVecPos).map ceProjMap =
    gaussianReal (‖ceVecPos - ceVecNeg‖ / 1) 1 at h1
  change (gaussianKernel 1 1 ceVecNeg).map ceProjMap = gaussianReal 0 1 at h2
  rw [norm_ceVecPos_sub_ceVecNeg, div_one] at h1
  have h3 := gaussianReal_sub_exp_mul_Ioi_eq_theta (ε := 0) (r := 1) zero_lt_one
  rw [Real.exp_zero, one_mul] at h3
  dsimp [ceHalfSpace]
  rw [← map_measureReal_apply hP measurableSet_Ioi,
    ← map_measureReal_apply hP measurableSet_Ioi, h1, h2, h3]

private lemma measureReal_ofReal_smul_apply {W : Type*} [MeasurableSpace W]
    {c : ℝ} (hc : 0 ≤ c) (μ : Measure W) (A : Set W) :
    (ENNReal.ofReal c • μ).real A = c * μ.real A := by
  simp [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_ofReal hc]

private lemma regularizedUnprojectedStepOp_ceHalfSpace_sub :
    (regularizedUnprojectedStepOp (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX'
      (Measure.dirac 0)).real ceHalfSpace -
    (regularizedUnprojectedStepOp (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX
      (Measure.dirac 0)).real ceHalfSpace = (1 / 4 : ℝ) * theta 0 1 := by
  rw [regularizedUnprojectedStepOp_ceDatasetX'_dirac_zero,
    regularizedUnprojectedStepOp_ceDatasetX_dirac_zero, measureReal_add_apply,
    measureReal_ofReal_smul_apply (by norm_num), measureReal_ofReal_smul_apply (by norm_num)]
  linarith [gaussianKernel_ceVecPos_sub_ceVecNeg_ceHalfSpace]

private lemma quarter_theta_le_hockeyStickDiv_projectedStepOp {κ : ℝ} (hκ : 0 < κ) :
    (1 / 4 : ℝ) * theta 0 1 ≤
      hockeyStickDiv 0
        (regularizedProjectedStepOp (1 / 2) (1 / 2) 1 κ 1 1 ceGradLoss ceDatasetX' 1
          (Measure.dirac 0))
        (regularizedProjectedStepOp (1 / 2) (1 / 2) 1 κ 1 1 ceGradLoss ceDatasetX 1
          (Measure.dirac 0)) := by
  set r₁ := regularizedRadius (1 / 2) (1 / 2) 1 κ 1 1
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; rw [regularizedRadius_def]; positivity
  have h_sub := sub_exp_mul_le_hockeyStickDiv 0
    (regularizedProjectedStepOp (1 / 2) (1 / 2) 1 κ 1 1 ceGradLoss ceDatasetX' 1
      (Measure.dirac 0))
    (regularizedProjectedStepOp (1 / 2) (1 / 2) 1 κ 1 1 ceGradLoss ceDatasetX 1
      (Measure.dirac 0)) measurableSet_ceHalfSpace
  rw [Real.exp_zero, one_mul, regularizedProjectedStepOp_def, regularizedProjectedStepOp_def,
    map_measureReal_apply (measurable_ballProj r₁) measurableSet_ceHalfSpace,
    map_measureReal_apply (measurable_ballProj r₁) measurableSet_ceHalfSpace,
    ballProj_preimage_ceHalfSpace hr₁_pos, regularizedUnprojectedStepOp_ceHalfSpace_sub] at h_sub
  exact h_sub

private lemma quarter_theta_le_hockeyStickDiv_unprojectedIterates_one :
    (1 / 4 : ℝ) * theta 0 1 ≤
      hockeyStickDiv 0
        (regularizedUnprojectedIterates (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX' 1)
        (regularizedUnprojectedIterates (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX 1) := by
  have h_sub := sub_exp_mul_le_hockeyStickDiv 0
    (regularizedUnprojectedIterates (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX' 1)
    (regularizedUnprojectedIterates (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX 1)
    measurableSet_ceHalfSpace
  rw [Real.exp_zero, one_mul, regularizedUnprojectedIterates_succ,
    regularizedUnprojectedIterates_succ, regularizedUnprojectedIterates_zero,
    regularizedUnprojectedIterates_zero, regularizedUnprojectedStepOp_ceHalfSpace_sub] at h_sub
  exact h_sub

/-- **Compiling Counterexample to Un-Doubled Proposition 5 (`not_proposition5_undoubled`)**:
on $d = 1, n = 4, b = 1, \lambda = 1/2, \eta = 1/2, C = 1, \sigma = 1, \varepsilon = 0, t = 1$
with $\mu = \nu = \delta_0 \in \mathcal{P}(\mathcal{W}_0)$ and neighboring datasets
`ceDatasetX'`, `ceDatasetX`, the un-doubled Proposition 5 bound fails for every $\kappa > 0$. -/
theorem not_proposition5_undoubled {κ : ℝ} (hκ : 0 < κ) :
    ¬ (hockeyStickDiv 0
        (regularizedProjectedStepOp (1 / 2) (1 / 2) 1 κ 1 1 ceGradLoss ceDatasetX' 1
          (Measure.dirac 0))
        (regularizedProjectedStepOp (1 / 2) (1 / 2) 1 κ 1 1 ceGradLoss ceDatasetX 1
          (Measure.dirac 0)) ≤
      (1 - (1 : ℝ) / (4 : ℝ)) *
        theta 0 ((regularizedRadius (1 / 2) (1 / 2) 1 κ 1 1 - 1 * κ) / 1) *
        hockeyStickDiv 0 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (Measure.dirac 0) +
      ((1 : ℝ) / (4 : ℝ)) *
        theta 0 ((regularizedRadius (1 / 2) (1 / 2) 1 κ 1 1 - 1 * κ) / 1)) := by
  rw [not_le]
  have h_rad : (regularizedRadius (1 / 2) (1 / 2) 1 κ 1 1 - 1 * κ) / 1 = 1 / 2 := by
    rw [regularizedRadius_def]; ring
  rw [h_rad, hockeyStickDiv_self_of_nonneg le_rfl (Measure.dirac 0), mul_zero, zero_add]
  have h_strict : theta 0 (1 / 2) < theta 0 1 :=
    strictMonoOn_theta_Ici le_rfl (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr zero_le_one) (by norm_num)
  linarith [quarter_theta_le_hockeyStickDiv_projectedStepOp hκ]

private lemma theta_zero_half_le :
    theta 0 (1 / 2) ≤ (1 / 2) * (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h_mvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) (1 / 2))
    ((continuousOn_theta_Ici le_rfl).mono Icc_subset_Ici_self)
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      exact (hasDerivAt_theta_right 0 hr.1).differentiableAt.differentiableWithinAt)
    (C := (Real.sqrt (2 * Real.pi))⁻¹)
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hasDerivAt_theta_right 0 hr.1).deriv, TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : Real.exp (-((0 / r - r / 2) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (0 / r - r / 2)])
      have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith) 0 (by simp) (1 / 2) (by simp) (by norm_num)
  rw [theta_zero_right] at h_mvt; linarith

private lemma seven_eighths_le_theta_zero_one :
    (7 / 8) * (Real.sqrt (2 * Real.pi))⁻¹ ≤ theta 0 1 := by
  have h_mvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) 1)
    ((continuousOn_theta_Ici le_rfl).mono Icc_subset_Ici_self)
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      exact (hasDerivAt_theta_right 0 hr.1).differentiableAt.differentiableWithinAt)
    (C := (7 / 8) * (Real.sqrt (2 * Real.pi))⁻¹)
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hasDerivAt_theta_right 0 hr.1).deriv, TauCeti.Probability.gaussianPDFReal_zero_one]
      have hr_sq : -((0 / r - r / 2) ^ 2 / 2) ≥ -1 / 8 := by
        rw [zero_div, zero_sub]; nlinarith [hr.1, hr.2]
      have hexp : (7 : ℝ) / 8 ≤ Real.exp (-((0 / r - r / 2) ^ 2 / 2)) := by
        linarith [Real.add_one_le_exp (-1 / 8 : ℝ), Real.exp_le_exp.mpr hr_sq]
      have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith) 0 (by simp) 1 (by simp) zero_le_one
  rw [theta_zero_right] at h_mvt; linarith

private lemma one_sub_chiSqCDF_one_le_exp {κ : ℝ} (hκ : 0 ≤ κ) :
    1 - chiSqCDF 1 (κ ^ 2) ≤ Real.exp (-κ ^ 2 / 2) := by
  have h_prob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (1 : ℕ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg 1)
  have h_compl : 1 - chiSqCDF 1 (κ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure (1 : ℕ)).real (Set.Iic (κ ^ 2))ᶜ := by
    rw [measureReal_compl measurableSet_Iic, probReal_univ, chiSqCDF_def]
  rw [h_compl, Nat.cast_one, ← TauCeti.Probability.gaussianReal_map_sq,
    map_measureReal_apply (by fun_prop) measurableSet_Iic.compl]
  have h_sub : (fun x : ℝ ↦ x ^ 2) ⁻¹' (Set.Iic (κ ^ 2))ᶜ ⊆
      Set.Ioi κ ∪ (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi κ := fun x hx ↦ by
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_union,
      Set.mem_Ioi] at hx ⊢
    have h_abs : |κ| < |x| := sq_lt_sq.mp hx; rwa [abs_of_nonneg hκ, lt_abs] at h_abs
  have h_neg : (gaussianReal 0 1).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi κ) = gaussianQ κ := by
    rw [← map_measureReal_apply measurable_neg measurableSet_Ioi,
      gaussianReal_map_neg, neg_zero, ← gaussianQ_eq_measureReal_Ioi]
  refine (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [← gaussianQ_eq_measureReal_Ioi, h_neg]
  linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two hκ]

/-- **Compiling Counterexample to Un-Doubled Theorem 3 (`not_theorem3_undoubled`)**:
on $d = 1, n = 4, b = 1, \lambda = 1/2, \eta = 1/2, C = 1, \sigma = 1, \varepsilon = 0,
\kappa = 10, T = 1$ with neighboring datasets `ceDatasetX'`, `ceDatasetX`, the un-doubled
Theorem 3 inequality (Eq. (21)) is false. -/
theorem not_theorem3_undoubled :
    ¬ (hockeyStickDiv 0
        (regularizedUnprojectedIterates (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX' 1)
        (regularizedUnprojectedIterates (1 / 2) (1 / 2) 1 1 1 ceGradLoss ceDatasetX 1) ≤
      (1 + Real.exp 0) * (1 - chiSqCDF 1 ((10 : ℝ) ^ 2) ^ 1) +
        ((1 : ℝ) / ((4 : ℝ) - (1 : ℝ))) *
          ∑ t ∈ Finset.Icc 1 1, (1 - (1 : ℝ) / (4 : ℝ)) ^ (1 - t) *
            ∏ s ∈ Finset.Icc t 1,
              theta 0 ((regularizedRadius (1 / 2) (1 / 2) 1 10 1 s - 1 * 10) / 1)) := by
  rw [not_le]
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.sub_self,
    pow_zero, one_mul, pow_one, Real.exp_zero]
  have h_rad : (regularizedRadius (1 / 2) (1 / 2) 1 10 1 1 - 10) / 1 = 1 / 2 := by
    rw [regularizedRadius_def]; norm_num
  rw [h_rad]
  have h_chi : 1 - chiSqCDF 1 ((10 : ℝ) ^ 2) ≤ 1 / 1000 := by
    have h1 := one_sub_chiSqCDF_one_le_exp (by norm_num : (0 : ℝ) ≤ 10)
    have h2 : (1000 : ℝ) ≤ Real.exp 50 := by
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 50)]
    have h3 : Real.exp (-(10 : ℝ) ^ 2 / 2) * Real.exp 50 = 1 := by
      rw [← Real.exp_add, show -(10 : ℝ) ^ 2 / 2 + 50 = 0 by norm_num, Real.exp_zero]
    nlinarith [Real.exp_pos (-(10 : ℝ) ^ 2 / 2)]
  have h_sp_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
  have h_sp_inv_gt : (1 : ℝ) / 3 < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    nlinarith [inv_mul_cancel₀ hpos.ne', inv_pos.mpr hpos]
  have h_gap :
      (1 + 1) * (1 - chiSqCDF 1 ((10 : ℝ) ^ 2)) +
        ((1 : ℝ) / ((4 : ℝ) - (1 : ℝ))) * theta 0 (1 / 2) < (1 / 4 : ℝ) * theta 0 1 := by
    linarith [theta_zero_half_le, seven_eighths_le_theta_zero_one, h_chi, h_sp_inv_gt]
  exact h_gap.trans_le quarter_theta_le_hockeyStickDiv_unprojectedIterates_one

/-! ### 4. Joint Intended-Domain Non-Vacuity ($d = 2, n = 4, b = 2$) -/

/-- Non-degenerate 2D sample gradient $\nabla_w \ell(w, a) = w - a$ on $\mathbb{R}^2$. -/
def benchmarkRegGradLoss (w a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := w - a

/-- `benchmarkRegGradLoss` is measurable in $w$ for every sample $a \in \mathbb{R}^2$. -/
theorem measurable_benchmarkRegGradLoss (a : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun w ↦ benchmarkRegGradLoss w a) := by unfold benchmarkRegGradLoss; fun_prop

/-- First 4-sample 2D benchmark dataset. -/
def benchmarkRegDataset1 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (i.1 : ℝ) • EuclideanSpace.single 0 1

/-- Neighboring 4-sample 2D benchmark dataset differing from `benchmarkRegDataset1` at index $0$. -/
def benchmarkRegDataset2 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  Function.update benchmarkRegDataset1 0 (EuclideanSpace.single 1 1)

/-- `benchmarkRegDataset2` and `benchmarkRegDataset1` are adjacent datasets. -/
theorem adjacentDatasets_benchmarkRegDataset2_benchmarkRegDataset1 :
    InformationTheory.AdjacentDatasets benchmarkRegDataset2 benchmarkRegDataset1 :=
  (InformationTheory.adjacentDatasets_iff _ _).mpr ⟨0, fun _ hi ↦ Function.update_of_ne hi _ _⟩

/-- Joint intended-domain non-vacuity witness: the 2D regularized DP-SGD configuration with
$d = 2, n = 4, b = 2, \lambda = 1/2, \eta = 1/4, C = 1, \kappa = 2, \sigma = 1, \varepsilon = 1,
T = 3$ simultaneously satisfies Proposition 4, Repaired Proposition 5, and Repaired Theorem 3. -/
theorem benchmarkReg_joint_satisfaction :
    tvDistProb
      (regularizedUnprojectedIterates (1 / 2) (1 / 4) 1 1 2
        benchmarkRegGradLoss benchmarkRegDataset2 3)
      (regularizedProjectedIterates (1 / 2) (1 / 4) 1 2 1 2
        benchmarkRegGradLoss benchmarkRegDataset2 3) ≤
      1 - chiSqCDF 2 ((2 : ℝ) ^ 2) ^ 3 ∧
    hockeyStickDiv 1
      (regularizedUnprojectedIterates (1 / 2) (1 / 4) 1 1 2
        benchmarkRegGradLoss benchmarkRegDataset2 3)
      (regularizedUnprojectedIterates (1 / 2) (1 / 4) 1 1 2
        benchmarkRegGradLoss benchmarkRegDataset1 3) ≤
      (1 + Real.exp 1) * (1 - chiSqCDF 2 ((2 : ℝ) ^ 2) ^ 3) +
        ((2 : ℝ) / (4 : ℝ)) * ∑ t ∈ Finset.Icc 1 3, (1 - (2 : ℝ) / (4 : ℝ)) ^ (3 - t) *
          ∏ s ∈ Finset.Icc t 3,
            theta 1 (2 * (regularizedRadius (1 / 2) (1 / 4) 1 2 1 s - 1 * 2) / 1) :=
  ⟨tvDistProb_regularizedUnprojectedIterates_regularizedProjectedIterates_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) measurable_benchmarkRegGradLoss benchmarkRegDataset2 3,
    hockeyStickDiv_regularizedUnprojectedIterates_le
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one (by decide) (by decide) measurable_benchmarkRegGradLoss
      adjacentDatasets_benchmarkRegDataset2_benchmarkRegDataset1 3⟩

end Papers.arxiv_2305_09903

end

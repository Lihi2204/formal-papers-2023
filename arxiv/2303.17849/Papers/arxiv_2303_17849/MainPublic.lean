module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Miura, Toshiki Shibahara, Masanobu
   Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida, "On R\'{e}nyi Differential Privacy in
   Statistics-Based Synthetic Data Generation", arXiv:2303.17849 (v1),
   https://arxiv.org/abs/2303.17849v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiPrivacy
public import PaperLib.InformationTheory.Renyi.WeakTriangle
public import Papers.arxiv_2303_17849.MainPrivate

import PaperLib.InformationTheory.Renyi.Divergence
import PaperLib.InformationTheory.Renyi.GaussianMultivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Condition RDP, Cited Preliminaries, and Disproof of Literal `cor:main-public`

Paper-level preliminary wrappers, bounded-condition $(\alpha, \varepsilon_\alpha)$-RDP and
$(\varepsilon, \delta)$-DP theorems for $\mathcal{M}_G$ and $\mathcal{M}_G^n$ under the repaired
threshold $1 < c$, explicit disproof of the literal `cor:main-public` statement when $1 < c$ is
omitted, and a joint bounded-condition non-vacuity witness for `arXiv:2303.17849v1`, under
standard Lean axioms.

## Main declarations

- **Paper-level preliminary wrappers**: `prop_composition_paper`,
  `prop_composition_relation_paper`, `prop_composition_pi_const_paper`, `prop_rdp_dp_paper`,
  `prop_rdp_dp_relation_paper`, `lem_triangle_paper`, `prop_rdiv_bound_paper`.
- **Bounded threshold projections**: `pos_n_of_one_lt_cParam`,
  `tau_mul_add_one_sub_pos_of_one_lt_cParam`, `tau_gt_of_one_lt_cParam`, `pos_d_of_one_lt_cParam`,
  `pos_sigma_of_one_lt_cParam`.
- **Bounded domain & mechanisms**: `BoundedSigmaDataset`, `BoundedSigmaAdj`,
  `syntheticMechanismBounded`, `syntheticMechanismKBounded`, `syntheticMechanismNBounded`.
- **Repaired bounded-condition RDP and DP theorems**: `renyiDiv_syntheticMechanism_bounded_le`,
  `cor_main_public_repaired`, `cor_main_public_k_repaired`, `cor_main_public_n_repaired`,
  `cor_main_public_dp_repaired`, `cor_main_public_n_dp_repaired`.
- **Disproof of literal `cor:main-public` and non-vacuity witness**:
  `cor_main_public_literal_false`, `exists_bounded_main_public_witness`.

## Source correspondence (`main.tex`, `arXiv:2303.17849v1`)

- Proposition `\label{prop:composition}` (`main.tex:224-227, 257-258, 586`):
  `prop_composition_paper`, `prop_composition_relation_paper`, `prop_composition_pi_const_paper`,
  `cor_main_public_k_repaired`, `cor_main_public_n_repaired`.
- Proposition `\label{prop:rdp-dp}` (`main.tex:229-231`): `prop_rdp_dp_paper`,
  `prop_rdp_dp_relation_paper`, `cor_main_public_dp_repaired`, `cor_main_public_n_dp_repaired`.
- Lemma `\label{lem:triangle}` (`main.tex:234-240`): `lem_triangle_paper`.
- Proposition `\label{prop:rdiv-bound}` (`main.tex:391-401`): `prop_rdiv_bound_paper`.
- Corollary `\label{cor:main-public}` (`main.tex:351-379`):
  `renyiDiv_syntheticMechanism_bounded_le`, `cor_main_public_repaired`, and
  `cor_main_public_literal_false`.

## Formalization Notes

In `main.tex:351-366`, Corollary `\label{cor:main-public}` omits the threshold hypothesis $1 < c$.
When $\frac{1}{2} < c \le 1 < \alpha < \frac{c^2}{2c - 1}$, the feasible interval
$\bigl(\frac{c - 1}{c - \alpha}, \frac{c}{\alpha}\bigr)$ is empty so `corBound d σ α n = 0`, while
distinct adjacent datasets in $\mathcal{D}_\sigma$ produce distinct clipped Gaussian laws with
strictly positive Rényi divergence (`cor_main_public_literal_false`). Adding $1 < c$ repairs the
corollary (`cor_main_public_repaired`).
-/

public section

open MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability
open scoped Matrix InnerProductSpace ENNReal

namespace Papers.arxiv_2303_17849

/-! ### Paper-Level Wrappers for Cited Preliminaries -/

section PreliminaryWrappers

/-- Adaptive composition of Rényi differential privacy for adjacent-dataset mechanisms. -/
theorem prop_composition_paper {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {n : ℕ} {α : ℝ≥0∞} (hα : 1 ≤ α) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : Y₁ → (Fin n → Z) → Measure Y₂} (hM₂ : ∀ S, Measurable (fun y₁ ↦ M₂ y₁ S))
    (hProb₂ : ∀ y₁ S, IsProbabilityMeasure (M₂ y₁ S))
    (h₁ : InformationTheory.IsRenyiDP α ε₁ M₁)
    (h₂ : ∀ y₁ : Y₁, InformationTheory.IsRenyiDP α ε₂ (M₂ y₁)) :
    InformationTheory.IsRenyiDP α (ε₁ + ε₂)
      (fun S ↦ M₁ S ⊗ₘ ⟨fun y₁ ↦ M₂ y₁ S, hM₂ S⟩) :=
  _root_.InformationTheory.IsRenyiDP.compProd hα hε₁ hε₂ hM₂ hProb₂ h₁ h₂

/-- Adaptive composition of relational Rényi differential privacy. -/
theorem prop_composition_relation_paper {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {R : D → D → Prop} {α : ℝ≥0∞} (hα : 1 ≤ α)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {M₁ : D → Measure Y₁} [∀ d, IsProbabilityMeasure (M₁ d)]
    {M₂ : Y₁ → D → Measure Y₂} (hM₂ : ∀ d, Measurable (fun y₁ ↦ M₂ y₁ d))
    (hProb₂ : ∀ y₁ d, IsProbabilityMeasure (M₂ y₁ d))
    (h₁ : InformationTheory.IsRelationRenyiDP R α ε₁ M₁)
    (h₂ : ∀ y₁ : Y₁, InformationTheory.IsRelationRenyiDP R α ε₂ (M₂ y₁)) :
    InformationTheory.IsRelationRenyiDP R α (ε₁ + ε₂)
      (fun d ↦ M₁ d ⊗ₘ ⟨fun y₁ ↦ M₂ y₁ d, hM₂ d⟩) :=
  h₁.compProd hα hε₁ hε₂ hM₂ hProb₂ h₂

/-- Uniform $k$-fold independent product composition for relational Rényi differential privacy. -/
theorem prop_composition_pi_const_paper {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} (k : ℕ) {α : ℝ≥0∞} (hα : α ≠ 0) {ε : ℝ}
    {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : InformationTheory.IsRelationRenyiDP R α ε M) :
    InformationTheory.IsRelationRenyiDP R α ((k : ℝ) * ε)
      (fun d ↦ Measure.pi fun _ : Fin k ↦ M d) := by
  simpa only [Fintype.card_fin] using
    InformationTheory.IsRelationRenyiDP.pi_const (D := D) (ι := Fin k)
      (X := fun _ ↦ Y) (M := fun _ ↦ M) hα fun _ ↦ hM

/-- Conversion from $(\alpha, \varepsilon)$-RDP to $(\varepsilon_{\mathrm{DP}}, \delta)$-DP. -/
theorem prop_rdp_dp_paper {Z Y : Type*} {n : ℕ} [MeasurableSpace Y]
    {α ε : ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (hM : InformationTheory.IsRenyiDP (ENNReal.ofReal α) ε M)
    (hα : 1 < α) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    InformationTheory.IsDifferentiallyPrivate M (rdpToDpEps α ε δ) δ := by
  rw [rdpToDpEps_def]
  exact _root_.InformationTheory.IsRenyiDP.isDifferentiallyPrivate hM hα hε hδ

/-- Conversion from relational $(\alpha, \varepsilon)$-RDP to relational
$(\varepsilon_{\mathrm{DP}}, \delta)$-DP under a symmetric adjacency relation. -/
theorem prop_rdp_dp_relation_paper {D Y : Type*} [MeasurableSpace Y]
    {R : D → D → Prop} {α ε : ℝ} {M : D → Measure Y} [∀ d, IsProbabilityMeasure (M d)]
    (hM : InformationTheory.IsRelationRenyiDP R (ENNReal.ofReal α) ε M)
    (hR : ∀ d d' : D, R d d' → R d' d) (hα : 1 < α) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    InformationTheory.IsRelationDP R M (rdpToDpEps α ε δ) δ := by
  rw [rdpToDpEps_def]
  exact hM.isRelationDP hR hα hε hδ

/-- Weak triangle inequality for supercritical Rényi divergence with Hölder conjugates $p, q > 1$
satisfying $p^{-1} + q^{-1} = 1$. -/
theorem lem_triangle_paper {X : Type*} [MeasurableSpace X]
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {α p q : ℝ} (hα : 1 < α) (hp : 1 < p) (hq : 1 < q)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤
      ENNReal.ofReal ((α - p⁻¹) / (α - 1)) *
          InformationTheory.renyiDiv (ENNReal.ofReal (p * α)) P R +
        InformationTheory.renyiDiv (ENNReal.ofReal (q * (α - p⁻¹))) R Q :=
  InformationTheory.renyiDiv_le_weakTriangle P Q R hα hp hq hpq

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Closed-form Rényi divergence between nondegenerate multivariate Gaussian distributions when
$T_\alpha = \alpha \Sigma_1^{-1} + (1 - \alpha) \Sigma_2^{-1}$ is positive definite. -/
theorem prop_rdiv_bound_paper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 1 < α)
    (hT : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (ProbabilityTheory.multivariateGaussian m₁ S₁)
        (ProbabilityTheory.multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (α / 2 *
          ((m₁ - m₂).ofLp ⬝ᵥ (((1 - α) • S₁ + α • S₂)⁻¹ *ᵥ (m₁ - m₂).ofLp)) -
        1 / (2 * (α - 1)) * Real.log
          (((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α))) := by
  rw [InformationTheory.renyiDiv_multivariateGaussian_of_inv_posDef m₁ m₂ hS₁ hS₂
    (zero_lt_one.trans hα) hα.ne' hT, inner_toEuclideanLin_eq_dotProduct_mulVec']

end PreliminaryWrappers

/-! ### Bounded Threshold Projections, Domain, and Repaired `cor:main-public` -/

section BoundedCondition

/-- The threshold condition $1 < c$ forces $n > 0$. -/
theorem pos_n_of_one_lt_cParam {d n : ℕ} {σ : ℝ} (hc : 1 < cParam d σ n) : 0 < n := by
  by_contra hn
  obtain rfl := Nat.eq_zero_of_not_pos hn
  have hc0 : cParam d σ 0 = 0 := by rw [cParam_def]; simp
  linarith

/-- The threshold condition $1 < c$ forces $\tau (n + 1) - n > 0$. -/
theorem tau_mul_add_one_sub_pos_of_one_lt_cParam {d n : ℕ} {σ : ℝ}
    (hc : 1 < cParam d σ n) : 0 < tauParam d σ * ((n : ℝ) + 1) - (n : ℝ) := by
  have hlt : 1 < (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ)) :=
    hc.trans_le (by rw [cParam_def]; exact min_le_right _ _)
  by_contra hle
  push Not at hle
  have hnp : (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
  linarith

/-- The threshold condition $1 < c$ forces $\frac{n}{n + 1} < \tau$. -/
theorem tau_gt_of_one_lt_cParam {d n : ℕ} {σ : ℝ} (hc : 1 < cParam d σ n) :
    (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ := by
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  linarith [tau_mul_add_one_sub_pos_of_one_lt_cParam hc]

/-- The threshold condition $1 < c$ forces $d > 0$. -/
theorem pos_d_of_one_lt_cParam {d n : ℕ} {σ : ℝ} (hc : 1 < cParam d σ n) : 0 < d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (pos_n_of_one_lt_cParam hc)
  have hτ_pos : 0 < tauParam d σ :=
    lt_trans (by positivity : 0 < (n : ℝ) / ((n : ℝ) + 1)) (tau_gt_of_one_lt_cParam hc)
  by_contra hd
  obtain rfl := Nat.eq_zero_of_not_pos hd
  have hτ0 : tauParam 0 σ = 0 := by rw [tauParam_def]; simp
  linarith

/-- The threshold condition $1 < c$ forces $\sigma > 0$. -/
theorem pos_sigma_of_one_lt_cParam {d n : ℕ} {σ : ℝ} (hc : 1 < cParam d σ n) : 0 < σ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (pos_n_of_one_lt_cParam hc)
  have hτ_pos : 0 < tauParam d σ :=
    lt_trans (by positivity : 0 < (n : ℝ) / ((n : ℝ) + 1)) (tau_gt_of_one_lt_cParam hc)
  by_contra hσ
  have hτ_le : tauParam d σ ≤ 0 := by
    rw [tauParam_def]
    exact div_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hσ)
  linarith

/-- Bounded-condition dataset domain $\mathcal{D}_\sigma$ of normalized $n$-record datasets
whose empirical covariance quadratic form is bounded below by $\sigma$ on the unit sphere. -/
@[expose] def BoundedSigmaDataset (d : ℕ) (σ : ℝ) (n : ℕ) : Type :=
  {D : Fin n → EuclideanSpace ℝ (Fin d) // InSigmaClass d n σ D}

/-- Definitional unfolding for `BoundedSigmaDataset`. -/
theorem boundedSigmaDataset_def (d : ℕ) (σ : ℝ) (n : ℕ) :
    BoundedSigmaDataset d σ n =
      {D : Fin n → EuclideanSpace ℝ (Fin d) // InSigmaClass d n σ D} := by rfl

/-- Bounded adjacency relation on `BoundedSigmaDataset d σ n`. -/
def BoundedSigmaAdj {d n : ℕ} {σ : ℝ} (D₁ D₂ : BoundedSigmaDataset d σ n) : Prop :=
  InformationTheory.AdjacentDatasets D₁.1 D₂.1

/-- Definitional unfolding for `BoundedSigmaAdj`. -/
theorem boundedSigmaAdj_def {d n : ℕ} {σ : ℝ} (D₁ D₂ : BoundedSigmaDataset d σ n) :
    BoundedSigmaAdj D₁ D₂ = InformationTheory.AdjacentDatasets D₁.1 D₂.1 := by rfl

/-- Equivalence characterization for `BoundedSigmaAdj`. -/
@[grind =] theorem boundedSigmaAdj_iff {d n : ℕ} {σ : ℝ}
    (D₁ D₂ : BoundedSigmaDataset d σ n) :
    BoundedSigmaAdj D₁ D₂ ↔ InformationTheory.AdjacentDatasets D₁.1 D₂.1 := Iff.rfl

/-- Symmetry of `BoundedSigmaAdj`. -/
theorem boundedSigmaAdj_symm {d n : ℕ} {σ : ℝ} {D₁ D₂ : BoundedSigmaDataset d σ n}
    (hAdj : BoundedSigmaAdj D₁ D₂) : BoundedSigmaAdj D₂ D₁ := by
  rw [boundedSigmaAdj_def] at hAdj ⊢
  exact hAdj.symm

/-- Single-record synthetic data generation mechanism on `BoundedSigmaDataset d σ n`. -/
noncomputable def syntheticMechanismBounded {d n : ℕ} {σ : ℝ}
    (D : BoundedSigmaDataset d σ n) : Measure (EuclideanSpace ℝ (Fin d)) :=
  syntheticMechanism D.1

/-- Definitional unfolding for `syntheticMechanismBounded`. -/
theorem syntheticMechanismBounded_def {d n : ℕ} {σ : ℝ} (D : BoundedSigmaDataset d σ n) :
    syntheticMechanismBounded D = syntheticMechanism D.1 := by rfl

/-- `syntheticMechanismBounded D` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismBounded {d n : ℕ} {σ : ℝ}
    (D : BoundedSigmaDataset d σ n) :
    IsProbabilityMeasure (syntheticMechanismBounded D) := by
  rw [syntheticMechanismBounded_def]
  infer_instance

/-- $k$-record product synthetic mechanism on `BoundedSigmaDataset d σ n`. -/
noncomputable def syntheticMechanismKBounded {d n : ℕ} {σ : ℝ} (k : ℕ)
    (D : BoundedSigmaDataset d σ n) : Measure (Fin k → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin k ↦ syntheticMechanismBounded D

/-- Definitional unfolding for `syntheticMechanismKBounded`. -/
theorem syntheticMechanismKBounded_def {d n : ℕ} {σ : ℝ} (k : ℕ)
    (D : BoundedSigmaDataset d σ n) :
    syntheticMechanismKBounded k D = Measure.pi fun _ : Fin k ↦ syntheticMechanismBounded D :=
  by rfl

/-- `syntheticMechanismKBounded k D` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismKBounded {d n : ℕ} {σ : ℝ} (k : ℕ)
    (D : BoundedSigmaDataset d σ n) :
    IsProbabilityMeasure (syntheticMechanismKBounded k D) := by
  rw [syntheticMechanismKBounded_def]
  infer_instance

/-- $n$-record product synthetic mechanism on `BoundedSigmaDataset d σ n`. -/
noncomputable def syntheticMechanismNBounded {d n : ℕ} {σ : ℝ}
    (D : BoundedSigmaDataset d σ n) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  syntheticMechanismKBounded n D

/-- Definitional unfolding for `syntheticMechanismNBounded`. -/
theorem syntheticMechanismNBounded_def {d n : ℕ} {σ : ℝ} (D : BoundedSigmaDataset d σ n) :
    syntheticMechanismNBounded D = syntheticMechanismKBounded n D := by rfl

/-- `syntheticMechanismNBounded D` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismNBounded {d n : ℕ} {σ : ℝ}
    (D : BoundedSigmaDataset d σ n) :
    IsProbabilityMeasure (syntheticMechanismNBounded D) := by
  rw [syntheticMechanismNBounded_def]
  infer_instance

/-- Repaired pairwise bounded-condition Rényi divergence bound for $\mathcal{M}_G$ under
$1 < c$ and $1 < \alpha < \frac{c^2}{2c - 1}$. -/
theorem renyiDiv_syntheticMechanism_bounded_le {d n : ℕ} {σ α : ℝ}
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1))
    {D₁ D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hD₂ : InSigmaClass d n σ D₂)
    (hAdj : InformationTheory.AdjacentDatasets D₁ D₂) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticMechanism D₁) (syntheticMechanism D₂) ≤
      ENNReal.ofReal (corBound d σ α n) := by
  have hn_pos : 0 < n := pos_n_of_one_lt_cParam hc
  have hd_pos : 0 < d := pos_d_of_one_lt_cParam hc
  have hσ_pos : 0 < σ := pos_sigma_of_one_lt_cParam hc
  have hσ_le_one : σ ≤ 1 := hD₁.sigma_le_one hd_pos
  have hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ := tau_gt_of_one_lt_cParam hc
  have hα_lt_c : α < cParam d σ n := lt_of_lt_sq_div hc hαc
  have hmem : ∀ v ∈ corBoundSet d σ α n,
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticMechanism D₁) (syntheticMechanism D₂) ≤ ENNReal.ofReal v := by
    intro v hv
    rw [corBoundSet_def] at hv
    obtain ⟨p, hlo, hhi, rfl⟩ := hv
    obtain ⟨hp1, hpα, hpβ⟩ := (cor_interval_iff hc hα hαc p).mp ⟨hlo, hhi⟩
    obtain ⟨D₃, hD₃_norm, hAdj₁, hAdj₂⟩ :=
      unboundedAddAdj_bounded_bridge_normalized
        hD₁.isNormalizedDataset hD₂.isNormalizedDataset hAdj
    have htri := InformationTheory.renyiDiv_le_weakTriangle_of_lt
      (syntheticMechanism D₁) (syntheticMechanism D₂) (syntheticMechanism D₃) hα hp1
    have hcond1 : UnboundedCond d σ (p * α) n :=
      (unboundedCond_iff d σ (p * α) n).mpr ⟨hτ, by nlinarith, hpα⟩
    have hleft : InformationTheory.renyiDiv (ENNReal.ofReal (p * α))
          (syntheticMechanism D₁) (syntheticMechanism D₃) ≤
        ENNReal.ofReal (epsUnbounded d σ (p * α) n) := by
      rw [epsUnbounded_def]
      exact (renyiDiv_syntheticMechanism_add_le hn_pos hσ_pos hD₁ hD₃_norm hAdj₁
        hcond1.one_lt_alpha hcond1.alpha_lt_add_one).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hβ_gt1 : 1 < (p * α - 1) / (p - 1) := by
      rw [one_lt_div (sub_pos.mpr hp1)]; nlinarith
    have hcond2 : UnboundedCond d σ ((p * α - 1) / (p - 1)) n :=
      (unboundedCond_iff d σ ((p * α - 1) / (p - 1)) n).mpr ⟨hτ, hβ_gt1, hpβ⟩
    have hright : InformationTheory.renyiDiv (ENNReal.ofReal ((p * α - 1) / (p - 1)))
          (syntheticMechanism D₃) (syntheticMechanism D₂) ≤
        ENNReal.ofReal (epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1)) :=
      renyiDiv_syntheticMechanism_rev_le_epsUnbounded hD₂ hD₃_norm hAdj₂ hcond2
    have hcoeff_nn : 0 ≤ (α - 1 / p) / (α - 1) := by
      have h1p : 1 / p < 1 := by rw [div_lt_one (zero_lt_one.trans hp1)]; exact hp1
      exact div_nonneg (by linarith) (sub_pos.mpr hα).le
    have hcond2_succ : UnboundedCond d σ ((p * α - 1) / (p - 1)) (n + 1) :=
      unboundedCond_succ_of_unboundedCond hcond2 hσ_le_one
    have hmul_nn : 0 ≤ (α - 1 / p) / (α - 1) * epsUnbounded d σ (p * α) n :=
      mul_nonneg hcoeff_nn (epsUnbounded_nonneg hcond1)
    have hr_nn : 0 ≤ epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1) :=
      epsUnbounded_nonneg hcond2_succ
    calc
      InformationTheory.renyiDiv (ENNReal.ofReal α)
          (syntheticMechanism D₁) (syntheticMechanism D₂)
          ≤ ENNReal.ofReal ((α - p⁻¹) / (α - 1)) *
              InformationTheory.renyiDiv (ENNReal.ofReal (p * α))
                (syntheticMechanism D₁) (syntheticMechanism D₃) +
              InformationTheory.renyiDiv (ENNReal.ofReal ((p * α - 1) / (p - 1)))
                (syntheticMechanism D₃) (syntheticMechanism D₂) := htri
      _ ≤ ENNReal.ofReal ((α - 1 / p) / (α - 1)) *
            ENNReal.ofReal (epsUnbounded d σ (p * α) n) +
            ENNReal.ofReal (epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1)) := by
          rw [one_div]
          exact add_le_add (mul_le_mul_of_nonneg_left hleft zero_le) hright
      _ = ENNReal.ofReal ((α - 1 / p) / (α - 1) * epsUnbounded d σ (p * α) n +
            epsUnbounded d σ ((p * α - 1) / (p - 1)) (n + 1)) := by
          rw [← ENNReal.ofReal_mul hcoeff_nn, ← ENNReal.ofReal_add hmul_nn hr_nn]
  obtain ⟨v₀, hv₀⟩ := corBoundSet_nonempty hc hα hαc
  have hdiv_ne_top : InformationTheory.renyiDiv (ENNReal.ofReal α)
      (syntheticMechanism D₁) (syntheticMechanism D₂) ≠ ⊤ :=
    ((hmem v₀ hv₀).trans_lt ENNReal.ofReal_lt_top).ne
  have htoReal_le : (InformationTheory.renyiDiv (ENNReal.ofReal α)
      (syntheticMechanism D₁) (syntheticMechanism D₂)).toReal ≤ corBound d σ α n := by
    rw [corBound_def]
    refine le_csInf (corBoundSet_nonempty hc hα hαc) fun v hv ↦ ?_
    exact ENNReal.toReal_le_of_le_ofReal
      (corBoundSet_nonneg hα hα_lt_c hτ v hv) (hmem v hv)
  calc
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticMechanism D₁) (syntheticMechanism D₂)
        = ENNReal.ofReal (InformationTheory.renyiDiv (ENNReal.ofReal α)
            (syntheticMechanism D₁) (syntheticMechanism D₂)).toReal :=
          (ENNReal.ofReal_toReal hdiv_ne_top).symm
    _ ≤ ENNReal.ofReal (corBound d σ α n) := ENNReal.ofReal_le_ofReal htoReal_le

/-- Repaired main bounded-condition theorem: assuming $1 < c$ and
$1 < \alpha < \frac{c^2}{2c - 1}$, $\mathcal{M}_G$ satisfies relational
$(\alpha, \varepsilon_\alpha)$-RDP on `BoundedSigmaDataset d σ n` with respect to
`BoundedSigmaAdj`. -/
theorem cor_main_public_repaired {d n : ℕ} {σ α : ℝ}
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) :
    InformationTheory.IsRelationRenyiDP
      (BoundedSigmaAdj (d := d) (σ := σ) (n := n))
      (ENNReal.ofReal α) (corBound d σ α n) syntheticMechanismBounded := by
  rw [InformationTheory.isRelationRenyiDP_iff]
  intro D₁ D₂ hAdj
  rw [boundedSigmaAdj_def] at hAdj
  rw [syntheticMechanismBounded_def, syntheticMechanismBounded_def]
  exact renyiDiv_syntheticMechanism_bounded_le hc hα hαc D₁.2 D₂.2 hAdj

/-- $k$-fold composition of `cor_main_public_repaired` under the bounded condition. -/
theorem cor_main_public_k_repaired {d n : ℕ} {σ α : ℝ} (k : ℕ)
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) :
    InformationTheory.IsRelationRenyiDP
      (BoundedSigmaAdj (d := d) (σ := σ) (n := n))
      (ENNReal.ofReal α) ((k : ℝ) * corBound d σ α n)
      (syntheticMechanismKBounded k) := by
  have hα₀ : ENNReal.ofReal α ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα)).ne'
  have hpi := prop_composition_pi_const_paper k hα₀ (cor_main_public_repaired hc hα hαc)
  convert hpi using 1
  ext D : 1
  exact syntheticMechanismKBounded_def k D

/-- $n$-fold composition for $\mathcal{M}_G^n$ under the repaired bounded condition. -/
theorem cor_main_public_n_repaired {d n : ℕ} {σ α : ℝ}
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) :
    InformationTheory.IsRelationRenyiDP
      (BoundedSigmaAdj (d := d) (σ := σ) (n := n))
      (ENNReal.ofReal α) ((n : ℝ) * corBound d σ α n)
      syntheticMechanismNBounded := by
  have heq : (syntheticMechanismNBounded (d := d) (n := n) (σ := σ)) =
      syntheticMechanismKBounded n := funext syntheticMechanismNBounded_def
  rw [heq]
  exact cor_main_public_k_repaired n hc hα hαc

/-- Conversion of `cor_main_public_repaired` to $(\varepsilon_{\mathrm{DP}}, \delta)$-DP for
$\mathcal{M}_G$ under the repaired bounded condition. -/
theorem cor_main_public_dp_repaired {d n : ℕ} {σ α δ : ℝ}
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) (hδ : 0 < δ) :
    InformationTheory.IsRelationDP
      (BoundedSigmaAdj (d := d) (σ := σ) (n := n))
      syntheticMechanismBounded (rdpToDpEps α (corBound d σ α n) δ) δ :=
  prop_rdp_dp_relation_paper (cor_main_public_repaired hc hα hαc)
    (fun _ _ hAdj ↦ boundedSigmaAdj_symm hAdj) hα
    (corBound_nonneg hα (lt_of_lt_sq_div hc hαc) (tau_gt_of_one_lt_cParam hc)) hδ

/-- Conversion of `cor_main_public_n_repaired` to $(\varepsilon_{\mathrm{DP}}, \delta)$-DP for
$\mathcal{M}_G^n$ under the repaired bounded condition. -/
theorem cor_main_public_n_dp_repaired {d n : ℕ} {σ α δ : ℝ}
    (hc : 1 < cParam d σ n) (hα : 1 < α)
    (hαc : α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1)) (hδ : 0 < δ) :
    InformationTheory.IsRelationDP
      (BoundedSigmaAdj (d := d) (σ := σ) (n := n))
      syntheticMechanismNBounded
      (rdpToDpEps α ((n : ℝ) * corBound d σ α n) δ) δ :=
  prop_rdp_dp_relation_paper (cor_main_public_n_repaired hc hα hαc)
    (fun _ _ hAdj ↦ boundedSigmaAdj_symm hAdj) hα
    (mul_nonneg (Nat.cast_nonneg n)
      (corBound_nonneg hα (lt_of_lt_sq_div hc hαc) (tau_gt_of_one_lt_cParam hc))) hδ

end BoundedCondition

/-! ### Disproof of Literal `cor:main-public` When `1 < c` Is Omitted -/

section LiteralCounterexample

private def vec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ r

private lemma vec1_apply (r : ℝ) (j : Fin 1) : vec1 r j = r := rfl

private lemma clipToCube_preimage_Ioo_pos :
    clipToCube ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, clipToCube_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨h0, h1⟩
    have hmin_pos : 0 < min 1 (x 0) := by
      rcases max_choice (-1 : ℝ) (min 1 (x 0)) with h | h
      · linarith
      · linarith
    have hmax_le : min 1 (x 0) < 1 := (le_max_right _ _).trans_lt h1
    rcases lt_min_iff.mp hmin_pos with ⟨_, hx0⟩
    have hx1 : x 0 < 1 := by
      by_contra hge
      rw [min_eq_left (not_lt.mp hge)] at hmax_le
      exact lt_irrefl 1 hmax_le
    exact ⟨hx0, hx1⟩
  · rintro ⟨h0, h1⟩
    rw [min_eq_right h1.le, max_eq_right (by linarith)]
    exact ⟨h0, h1⟩

private lemma clipToCube_preimage_Ioo_neg :
    clipToCube ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1 : ℝ) 0} =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1 : ℝ) 0} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, clipToCube_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨hm1, h0⟩
    have hmin_lt : min 1 (x 0) < 0 := (le_max_right _ _).trans_lt h0
    have hx_lt : x 0 < 0 := by
      rcases min_lt_iff.mp hmin_lt with h | h
      · linarith
      · exact h
    have hmin_eq : min 1 (x 0) = x 0 := min_eq_right (by linarith)
    rw [hmin_eq] at hm1
    have hx_gt : -1 < x 0 := by
      by_contra hle
      rw [max_eq_left (not_lt.mp hle)] at hm1
      exact lt_irrefl (-1 : ℝ) hm1
    exact ⟨hx_gt, hx_lt⟩
  · rintro ⟨hm1, h0⟩
    rw [min_eq_right (by linarith), max_eq_right hm1.le]
    exact ⟨hm1, h0⟩

/-- Disproof of the literal bounded-condition RDP corollary when $1 < c$ is omitted: there exist
parameters $d = 1, n = 4, \sigma = \frac{3}{4}, \alpha = \frac{11}{10}$ satisfying
$\frac{n}{n + 1} < \tau$, $1 < \alpha < \frac{c^2}{2c - 1}$, $2c - 1 > 0$, and neighboring
datasets $D_1, D_2 \in \mathcal{D}_\sigma$ at Hamming distance $1$ such that
`corBound d σ α n = 0` while $D_\alpha(\mathcal{M}_G(D_1) \Vert \mathcal{M}_G(D_2)) > 0$. -/
theorem cor_main_public_literal_false :
    ∃ (d n : ℕ) (σ α : ℝ) (D₁ D₂ : Fin n → EuclideanSpace ℝ (Fin d)),
      0 < d ∧ 0 < n ∧ 0 < σ ∧ (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ ∧
      1 < α ∧ 0 < 2 * cParam d σ n - 1 ∧
      α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1) ∧
      InSigmaClass d n σ D₁ ∧ InSigmaClass d n σ D₂ ∧
      InformationTheory.HammingDistOne D₁ D₂ ∧
      InformationTheory.AdjacentDatasets D₁ D₂ ∧
      corBound d σ α n = 0 ∧
      ENNReal.ofReal (corBound d σ α n) <
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (syntheticMechanism D₁) (syntheticMechanism D₂) := by
  let D₁ : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    ![vec1 (-1), vec1 (-1), vec1 1, vec1 1]
  let D₂ : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    ![vec1 (-1), vec1 (-1), vec1 1, vec1 (1 / 2)]
  have hpars := corBoundSet_witness_empty_c_le_one
  have hτ_eq : tauParam 1 (3 / 4) = 16 / 3 := hpars.1
  have hc_eq : cParam 1 (3 / 4) 4 = 12 / 17 := hpars.2.1
  have hcor0 : corBound 1 (3 / 4) (11 / 10) 4 = 0 := hpars.2.2.2.2.2.2.2
  have hmean₁ : sampleMean D₁ = 0 := by
    ext j; fin_cases j
    simp [sampleMean_apply, Fin.sum_univ_four, D₁, vec1]
  have hcov₁ : sampleCov D₁ = 1 := by
    ext j k; fin_cases j; fin_cases k
    simp [sampleCov_apply, Fin.sum_univ_four, sampleMean_apply, D₁, vec1]; norm_num
  have hmean₂ : sampleMean D₂ = vec1 (-1 / 8) := by
    ext j; fin_cases j
    simp [sampleMean_apply, Fin.sum_univ_four, D₂, vec1]; norm_num
  have hcov₂ : sampleCov D₂ = (51 / 64 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j k; fin_cases j; fin_cases k
    simp [sampleCov_apply, Fin.sum_univ_four, sampleMean_apply, D₂, vec1]; norm_num
  have hnorm₁ : IsNormalizedDataset D₁ := by
    rw [isNormalizedDataset_iff]; intro i; rw [isNormalizedRecord_iff]; intro j
    fin_cases i <;> fin_cases j <;> simp [D₁, vec1]
  have hnorm₂ : IsNormalizedDataset D₂ := by
    rw [isNormalizedDataset_iff]; intro i; rw [isNormalizedRecord_iff]; intro j
    fin_cases i <;> fin_cases j <;> simp [D₂, vec1]; norm_num
  have hIn₁ : InSigmaClass 1 4 (3 / 4) D₁ := by
    rw [inSigmaClass_iff]; refine ⟨hnorm₁, fun z hz ↦ ?_⟩
    have hz0 : (z 0) ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      linarith [(by rw [hz, one_pow] : ‖z‖ ^ 2 = 1)]
    have hq : z.ofLp ⬝ᵥ (sampleCov D₁ *ᵥ z.ofLp) = (z 0) ^ 2 := by
      rw [hcov₁, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]; ring
    rw [hq, hz0]; norm_num
  have hIn₂ : InSigmaClass 1 4 (3 / 4) D₂ := by
    rw [inSigmaClass_iff]; refine ⟨hnorm₂, fun z hz ↦ ?_⟩
    have hz0 : (z 0) ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      linarith [(by rw [hz, one_pow] : ‖z‖ ^ 2 = 1)]
    have hq : z.ofLp ⬝ᵥ (sampleCov D₂ *ᵥ z.ofLp) = 51 / 64 * (z 0) ^ 2 := by
      rw [hcov₂, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct, Fin.sum_univ_one]; ring
    rw [hq, hz0]; norm_num
  have hHam : InformationTheory.HammingDistOne D₁ D₂ := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨3, fun heq ↦ ?_, fun i hi ↦ ?_⟩
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      simp [D₁, D₂, vec1] at h0
    · fin_cases i <;> first | rfl | exact absurd rfl hi
  have hAdj : InformationTheory.AdjacentDatasets D₁ D₂ := hHam.adjacentDatasets
  let Spos : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  let Sneg : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 0}
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hSpos_open : IsOpen Spos := isOpen_Ioo.preimage hcoord
  have hSneg_open : IsOpen Sneg := isOpen_Ioo.preimage hcoord
  have hSpos_meas : MeasurableSet Spos := hSpos_open.measurableSet
  have hSneg_meas : MeasurableSet Sneg := hSneg_open.measurableSet
  have hSpos_ne : Spos.Nonempty := ⟨vec1 (1 / 2), by simp [Spos, vec1]; norm_num⟩
  have hneg_pre_pos : Neg.neg ⁻¹' Spos = Sneg := by
    ext x; simp only [Set.mem_preimage, Spos, Sneg, Set.mem_Ioo]
    change 0 < -(x.ofLp 0) ∧ -(x.ofLp 0) < 1 ↔ -1 < x.ofLp 0 ∧ x.ofLp 0 < 0
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have hneg_pre_neg : Neg.neg ⁻¹' Sneg = Spos := by
    ext x; simp only [Set.mem_preimage, Spos, Sneg, Set.mem_Ioo]
    change -1 < -(x.ofLp 0) ∧ -(x.ofLp 0) < 0 ↔ 0 < x.ofLp 0 ∧ x.ofLp 0 < 1
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmp : MeasurePreserving Neg.neg (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
    Measure.measurePreserving_neg volume
  have hneg_emb : MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin 1) → _) :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).measurableEmbedding
  have hS₁_pd : (sampleCov D₁).PosDef := hIn₁.posDef (by norm_num)
  have hS₂_pd : (sampleCov D₂).PosDef := hIn₂.posDef (by norm_num)
  have hsym₁ : syntheticGaussian D₁ Spos = syntheticGaussian D₁ Sneg := by
    rw [syntheticGaussian_def,
      multivariateGaussian_eq_withDensity hS₁_pd (sampleMean D₁),
      withDensity_apply _ hSpos_meas, withDensity_apply _ hSneg_meas]
    have hpdf_even : ∀ x : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDF (sampleMean D₁) (sampleCov D₁) (-x) =
          multivariateGaussianPDF (sampleMean D₁) (sampleCov D₁) x := by
      intro x
      simp only [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, hmean₁, sub_zero]
      congr 3
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    calc
      ∫⁻ x in Spos, multivariateGaussianPDF (sampleMean D₁) (sampleCov D₁) x
          = ∫⁻ x in Neg.neg ⁻¹' Sneg,
              multivariateGaussianPDF (sampleMean D₁) (sampleCov D₁) (-x) := by
              rw [hneg_pre_neg]; exact lintegral_congr fun x ↦ (hpdf_even x).symm
      _ = ∫⁻ x in Sneg, multivariateGaussianPDF (sampleMean D₁) (sampleCov D₁) x :=
            hmp.setLIntegral_comp_preimage_emb hneg_emb _ Sneg
  have hcov₂_inv : (sampleCov D₂)⁻¹ = (64 / 51 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hcov₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hpt₂ : ∀ x ∈ Spos,
      multivariateGaussianPDFReal (sampleMean D₂) (sampleCov D₂) x <
        multivariateGaussianPDFReal (sampleMean D₂) (sampleCov D₂) (-x) := by
    intro x hx
    have hx0 : 0 < x 0 := hx.1
    simp only [multivariateGaussianPDFReal_def]
    have hcoef_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        (sampleCov D₂).det ^ (-(1 : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS₂_pd.det_pos _)
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hcoef_pos
    have hquad_eq : ∀ v : EuclideanSpace ℝ (Fin 1),
        ⟪v - sampleMean D₂, (sampleCov D₂)⁻¹.toEuclideanLin (v - sampleMean D₂)⟫_ℝ =
          (64 / 51 : ℝ) * (v 0 + 1 / 8) ^ 2 := fun v ↦ by
      rw [inner_toEuclideanLin_eq_dotProduct_mulVec', hcov₂_inv, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, Fin.sum_univ_one]
      have hvm : (v - sampleMean D₂).ofLp 0 = v 0 + 1 / 8 := by
        change v 0 - sampleMean D₂ 0 = _; rw [hmean₂, vec1_apply]; ring
      rw [hvm]; ring
    rw [hquad_eq x, hquad_eq (-x)]
    have hneg0 : (-x) 0 = -(x 0) := rfl
    rw [hneg0]; linarith
  let g₂ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    multivariateGaussianPDFReal (sampleMean D₂) (sampleCov D₂)
  have hg₂_meas : Measurable g₂ := measurable_multivariateGaussianPDFReal _ _
  have hlaw₂ : syntheticGaussian D₂ =
      volume.withDensity (multivariateGaussianPDF (sampleMean D₂) (sampleCov D₂)) := by
    rw [syntheticGaussian_def, multivariateGaussian_eq_withDensity hS₂_pd (sampleMean D₂)]
  have hfin_pos : IntegrableOn g₂ Spos volume := by
    refine ⟨hg₂_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ x in Spos, ‖g₂ x‖ₑ ∂volume = syntheticGaussian D₂ Spos := by
      rw [hlaw₂, withDensity_apply _ hSpos_meas]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
        multivariateGaussianPDF_def]
    rw [hle]
    exact (measure_mono (Set.subset_univ Spos)).trans_lt (measure_lt_top _ Set.univ)
  have hfin_neg : IntegrableOn (fun x ↦ g₂ (-x)) Spos volume := by
    refine ⟨(hg₂_meas.comp measurable_neg).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x in Spos, ‖g₂ (-x)‖ₑ ∂volume = syntheticGaussian D₂ Sneg := by
      rw [hlaw₂, withDensity_apply _ hSneg_meas, ← hneg_pre_neg]
      calc
        ∫⁻ x in Neg.neg ⁻¹' Sneg, ‖g₂ (-x)‖ₑ ∂volume
            = ∫⁻ x in Neg.neg ⁻¹' Sneg,
                multivariateGaussianPDF (sampleMean D₂) (sampleCov D₂) (-x) := by
                refine lintegral_congr fun x ↦ ?_
                rw [Real.eNorm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _),
                  multivariateGaussianPDF_def]
        _ = ∫⁻ x in Sneg, multivariateGaussianPDF (sampleMean D₂) (sampleCov D₂) x :=
              hmp.setLIntegral_comp_preimage_emb hneg_emb _ Sneg
    rw [heq]
    exact (measure_mono (Set.subset_univ Sneg)).trans_lt (measure_lt_top _ Set.univ)
  have hdiff_pos : 0 < ∫ x in Spos, (g₂ (-x) - g₂ x) ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun x ↦ g₂ (-x) - g₂ x) ∩ Spos = Spos := by
        ext x; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq]
        refine ⟨fun h ↦ h.2, fun hx ↦ ⟨(sub_pos.mpr (hpt₂ x hx)).ne', hx⟩⟩
      rw [hsupp]
      exact hSpos_open.measure_pos volume hSpos_ne
    · filter_upwards [ae_restrict_mem hSpos_meas] with x hx
      exact (sub_pos.mpr (hpt₂ x hx)).le
    · exact hfin_neg.sub hfin_pos
  have hint_lt : ∫ x in Spos, g₂ x ∂volume < ∫ x in Spos, g₂ (-x) ∂volume := by
    rw [integral_sub hfin_neg hfin_pos] at hdiff_pos
    linarith
  have hint_pos_rhs : 0 < ∫ x in Spos, g₂ (-x) ∂volume := by
    have hnn : 0 ≤ ∫ x in Spos, g₂ x ∂volume :=
      setIntegral_nonneg hSpos_meas fun x _ ↦ multivariateGaussianPDFReal_nonneg _ _ _
    linarith
  have hlt₂ : syntheticGaussian D₂ Spos < syntheticGaussian D₂ Sneg := by
    have hofReal_lt : ENNReal.ofReal (∫ x in Spos, g₂ x ∂volume) <
        ENNReal.ofReal (∫ x in Spos, g₂ (-x) ∂volume) :=
      (ENNReal.ofReal_lt_ofReal_iff hint_pos_rhs).mpr hint_lt
    have hlhs : ENNReal.ofReal (∫ x in Spos, g₂ x ∂volume) = syntheticGaussian D₂ Spos := by
      rw [ofReal_integral_eq_lintegral_ofReal hfin_pos
        (ae_of_all _ fun x ↦ multivariateGaussianPDFReal_nonneg _ _ _),
        hlaw₂, withDensity_apply _ hSpos_meas]
      refine lintegral_congr fun x ↦ ?_
      rw [multivariateGaussianPDF_def]
    have hrhs : ENNReal.ofReal (∫ x in Spos, g₂ (-x) ∂volume) = syntheticGaussian D₂ Sneg := by
      rw [ofReal_integral_eq_lintegral_ofReal hfin_neg
        (ae_of_all _ fun x ↦ multivariateGaussianPDFReal_nonneg _ _ _),
        hlaw₂, withDensity_apply _ hSneg_meas, ← hneg_pre_neg]
      calc
        ∫⁻ x in Neg.neg ⁻¹' Sneg, ENNReal.ofReal (g₂ (-x)) ∂volume
            = ∫⁻ x in Neg.neg ⁻¹' Sneg,
                multivariateGaussianPDF (sampleMean D₂) (sampleCov D₂) (-x) := by
                refine lintegral_congr fun x ↦ ?_
                rw [multivariateGaussianPDF_def]
        _ = ∫⁻ x in Sneg, multivariateGaussianPDF (sampleMean D₂) (sampleCov D₂) x :=
              hmp.setLIntegral_comp_preimage_emb hneg_emb
                (multivariateGaussianPDF (sampleMean D₂) (sampleCov D₂)) Sneg
    rwa [hlhs, hrhs] at hofReal_lt
  have hmech_ne : syntheticMechanism D₁ ≠ syntheticMechanism D₂ := by
    intro heq
    have hpos_eq : syntheticMechanism D₁ Spos = syntheticMechanism D₂ Spos :=
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ Spos) heq
    have hneg_eq : syntheticMechanism D₁ Sneg = syntheticMechanism D₂ Sneg :=
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ Sneg) heq
    rw [syntheticMechanism_def, syntheticMechanism_def,
      Measure.map_apply measurable_clipToCube hSpos_meas,
      Measure.map_apply measurable_clipToCube hSpos_meas,
      show clipToCube ⁻¹' Spos = Spos from clipToCube_preimage_Ioo_pos] at hpos_eq
    rw [syntheticMechanism_def, syntheticMechanism_def,
      Measure.map_apply measurable_clipToCube hSneg_meas,
      Measure.map_apply measurable_clipToCube hSneg_meas,
      show clipToCube ⁻¹' Sneg = Sneg from clipToCube_preimage_Ioo_neg] at hneg_eq
    rw [hsym₁, hneg_eq] at hpos_eq
    exact hlt₂.ne hpos_eq.symm
  have hdiv_pos : 0 < InformationTheory.renyiDiv (ENNReal.ofReal (11 / 10))
      (syntheticMechanism D₁) (syntheticMechanism D₂) := by
    rw [pos_iff_ne_zero]
    intro h0
    have hα_ne0 : ENNReal.ofReal (11 / 10 : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact hmech_ne ((InformationTheory.renyiDiv_eq_zero_iff hα_ne0).mp h0)
  refine ⟨1, 4, 3 / 4, 11 / 10, D₁, D₂, by norm_num, by norm_num, by norm_num,
    by rw [hτ_eq]; norm_num, by norm_num, by rw [hc_eq]; norm_num, hpars.2.2.2.2.2.1,
    hIn₁, hIn₂, hHam, hAdj, hcor0, ?_⟩
  rw [hcor0, ENNReal.ofReal_zero]
  exact hdiv_pos

end LiteralCounterexample

/-! ### Bounded Non-Vacuity Witness -/

section BoundedWitness

/-- Joint non-vacuity witness for the repaired bounded theorem (`cor_main_public_repaired`):
there exist $d = 1, n = 24, \sigma = \frac{1}{2}, \alpha = \frac{3}{2}$ and neighboring datasets
$D_1, D_2 \in \mathcal{D}_\sigma$ at Hamming distance $1$ satisfying $1 < c$ and
$1 < \alpha < \frac{c^2}{2c - 1}$. -/
theorem exists_bounded_main_public_witness :
    ∃ (d n : ℕ) (σ α : ℝ) (D₁ D₂ : Fin n → EuclideanSpace ℝ (Fin d)),
      1 < cParam d σ n ∧ 1 < α ∧
      α < cParam d σ n ^ 2 / (2 * cParam d σ n - 1) ∧
      InSigmaClass d n σ D₁ ∧ InSigmaClass d n σ D₂ ∧
      InformationTheory.HammingDistOne D₁ D₂ ∧
      InformationTheory.AdjacentDatasets D₁ D₂ := by
  let D₁ : Fin 24 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if i.val < 12 then vec1 1 else vec1 (-1)
  let D₂ : Fin 24 → EuclideanSpace ℝ (Fin 1) :=
    Function.update D₁ 0 (vec1 (-1))
  have hτ : tauParam 1 (1 / 2) = 8 := by rw [tauParam_def]; norm_num
  have hc_eq : cParam 1 (1 / 2) 24 = 36 / 11 := by rw [cParam_def, hτ]; norm_num
  have hc1 : (1 : ℝ) < cParam 1 (1 / 2) 24 := by rw [hc_eq]; norm_num
  have hαc : (3 / 2 : ℝ) < cParam 1 (1 / 2) 24 ^ 2 / (2 * cParam 1 (1 / 2) 24 - 1) := by
    rw [hc_eq]; norm_num
  have hcard_lt : (Finset.univ.filter (fun i : Fin 24 ↦ i.val < 12)).card = 12 := by decide
  have hcard_ge : (Finset.univ.filter (fun i : Fin 24 ↦ ¬ i.val < 12)).card = 12 := by decide
  have hsum₁ : ∑ i : Fin 24, D₁ i 0 = 0 := by
    have hcoord : ∀ i : Fin 24, D₁ i 0 = if i.val < 12 then (1 : ℝ) else -1 := fun i ↦ by
      dsimp only [D₁]; split_ifs <;> rfl
    simp_rw [hcoord, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard_lt, hcard_ge]
    norm_num
  have hsumsq₁ : ∑ i : Fin 24, D₁ i 0 * D₁ i 0 = 24 := by
    have hsq : ∀ i : Fin 24, D₁ i 0 * D₁ i 0 = (1 : ℝ) := fun i ↦ by
      dsimp only [D₁]; split_ifs <;> simp [vec1]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmean₁ : sampleMean D₁ 0 = 0 := by
    rw [sampleMean_apply, hsum₁, mul_zero]
  have hcov₁ : sampleCov D₁ 0 0 = 1 := by
    rw [sampleCov_apply, hmean₁, hsumsq₁]; norm_num
  have hsum₂ : ∑ i : Fin 24, D₂ i 0 = -2 := by
    have hupd : ∑ i : Fin 24, D₂ i 0 =
        (∑ i : Fin 24, D₁ i 0) - D₁ 0 0 + vec1 (-1) 0 := by
      have h := Finset.sum_update_of_mem (Finset.mem_univ (0 : Fin 24))
        (fun i ↦ D₁ i 0) (vec1 (-1) 0)
      have hsplit : D₁ 0 0 + ∑ x ∈ Finset.univ \ {0}, D₁ x 0 = ∑ i : Fin 24, D₁ i 0 := by
        rw [Finset.sdiff_singleton_eq_erase]
        exact (Finset.univ : Finset (Fin 24)).add_sum_erase (fun i ↦ D₁ i 0)
          (Finset.mem_univ (0 : Fin 24))
      have heq : (fun i : Fin 24 ↦ D₂ i 0) =
          Function.update (fun i ↦ D₁ i 0) 0 (vec1 (-1) 0) := by
        ext i; by_cases hi : i = 0 <;> simp [D₂, hi]
      rw [heq, h]; linarith
    have hD₁0 : D₁ 0 0 = 1 := by simp [D₁, vec1]
    rw [hupd, hsum₁, hD₁0, vec1_apply]; norm_num
  have hsumsq₂ : ∑ i : Fin 24, D₂ i 0 * D₂ i 0 = 24 := by
    have hsq : ∀ i : Fin 24, D₂ i 0 * D₂ i 0 = (1 : ℝ) := fun i ↦ by
      dsimp only [D₂, D₁]
      by_cases hi : i = 0
      · subst hi; simp [vec1]
      · rw [Function.update_of_ne hi]; split_ifs <;> simp [vec1]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmean₂ : sampleMean D₂ 0 = -1 / 12 := by
    rw [sampleMean_apply, hsum₂]; norm_num
  have hcov₂ : sampleCov D₂ 0 0 = 143 / 144 := by
    rw [sampleCov_apply, hmean₂, hsumsq₂]; norm_num
  have hnorm₁ : IsNormalizedDataset D₁ := by
    rw [isNormalizedDataset_iff]; intro i; rw [isNormalizedRecord_iff]; intro j
    fin_cases j; dsimp only [D₁]; split_ifs <;> simp [vec1]
  have hnorm₂ : IsNormalizedDataset D₂ := by
    rw [isNormalizedDataset_iff]; intro i; rw [isNormalizedRecord_iff]; intro j
    fin_cases j; dsimp only [D₂]
    by_cases hi : i = 0
    · subst hi; simp [vec1]
    · rw [Function.update_of_ne hi]; exact (isNormalizedRecord_iff _).mp (hnorm₁.apply i) 0
  have hIn₁ : InSigmaClass 1 24 (1 / 2) D₁ := by
    rw [inSigmaClass_iff]; refine ⟨hnorm₁, fun z hz ↦ ?_⟩
    have hz0 : (z 0) ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      linarith [(by rw [hz, one_pow] : ‖z‖ ^ 2 = 1)]
    have hq : z.ofLp ⬝ᵥ (sampleCov D₁ *ᵥ z.ofLp) = sampleCov D₁ 0 0 * (z 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hq, hcov₁, hz0]; norm_num
  have hIn₂ : InSigmaClass 1 24 (1 / 2) D₂ := by
    rw [inSigmaClass_iff]; refine ⟨hnorm₂, fun z hz ↦ ?_⟩
    have hz0 : (z 0) ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      linarith [(by rw [hz, one_pow] : ‖z‖ ^ 2 = 1)]
    have hq : z.ofLp ⬝ᵥ (sampleCov D₂ *ᵥ z.ofLp) = sampleCov D₂ 0 0 * (z 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hq, hcov₂, hz0]; norm_num
  have hHam : InformationTheory.HammingDistOne D₁ D₂ :=
    InformationTheory.hammingDistOne_update (fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      simp [D₁, vec1] at h0; norm_num at h0)
  exact ⟨1, 24, 1 / 2, 3 / 2, D₁, D₂, hc1, by norm_num, hαc,
    hIn₁, hIn₂, hHam, hHam.adjacentDatasets⟩

end BoundedWitness

end Papers.arxiv_2303_17849

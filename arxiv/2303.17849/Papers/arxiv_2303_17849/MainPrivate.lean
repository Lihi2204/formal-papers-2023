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
public import Papers.arxiv_2303_17849.BoundedAlgebra
public import Papers.arxiv_2303_17849.DifferenceBounds

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.GaussianMultivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-Condition RDP and DP Theorems for Synthetic Gaussian Generation

Gaussian Rényi divergence bounds (`s = 1`, `s = -1`, and the reverse bounded bridge
$D_3 \to D_2$), unbounded-condition $(\alpha, \varepsilon_\alpha)$-RDP for $\mathcal{M}_G$,
$k$-fold and $n$-fold composition for $\mathcal{M}_G^n$, $(\varepsilon, \delta)$-DP translation,
and a joint unbounded non-vacuity witness for `arXiv:2303.17849v1`, under standard Lean axioms.

## Main declarations

- **Gaussian & mechanism Rényi divergence bounds**:
  `renyiDiv_syntheticGaussian_add_le`, `renyiDiv_syntheticMechanism_add_le`,
  `renyiDiv_syntheticGaussian_remove_le`, `renyiDiv_syntheticMechanism_remove_le`,
  `renyiDiv_syntheticGaussian_rev_le`, `renyiDiv_syntheticMechanism_rev_le`,
  `renyiDiv_syntheticMechanism_rev_le_epsUnbounded`.
- **Unbounded domain & relational mechanisms**:
  `UnboundedSigmaDataset`, `UnboundedSigmaAdj`, `syntheticMechanismUnbounded`,
  `syntheticMechanismUnboundedK`, `syntheticMechanismUnboundedN`.
- **Main unbounded theorems (`thm:main-private`, `prop:composition`, `prop:rdp-dp`)**:
  `thm_main_private_unbounded_pair`, `thm_main_private`, `thm_main_private_k`,
  `thm_main_private_n`, `thm_main_private_dp`, `thm_main_private_n_dp`.
- **Non-vacuity witness**: `exists_unbounded_main_private_witness`.

## Source correspondence (`main.tex`, `arXiv:2303.17849v1`)

- Theorem `\label{thm:main-private}` (`main.tex:328-347`): `renyiDiv_syntheticGaussian_add_le`,
  `renyiDiv_syntheticMechanism_add_le`, `renyiDiv_syntheticGaussian_remove_le`,
  `renyiDiv_syntheticMechanism_remove_le`, `thm_main_private_unbounded_pair`,
  `thm_main_private`.
- Proposition `\label{prop:composition}` (`main.tex:224-227, 257-258, 586`):
  `thm_main_private_k`, `thm_main_private_n`.
- Proposition `\label{prop:rdp-dp}` (`main.tex:229-231`):
  `thm_main_private_dp`, `thm_main_private_n_dp`.
- Corollary `\label{cor:main-public}` reverse $D_3 \to D_2$ bridge (`main.tex:351-368`):
  `renyiDiv_syntheticGaussian_rev_le`, `renyiDiv_syntheticMechanism_rev_le`,
  `renyiDiv_syntheticMechanism_rev_le_epsUnbounded`.

## Formalization Notes

None in this unbounded-condition privacy module.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace ENNReal

namespace Papers.arxiv_2303_17849

/-! ### Inner-Product Bridge and Gaussian Rényi Divergence Bounds -/

section GaussianBounds

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

private lemma renyiDiv_multivariateGaussian_le_of_l1_l2 {d : ℕ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 1 < α)
    (hSα : ((1 - α) • S₁ + α • S₂).PosDef)
    {rhs1 a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hl1 : (m₁ - m₂).ofLp ⬝ᵥ (((1 - α) • S₁ + α • S₂)⁻¹ *ᵥ (m₁ - m₂).ofLp) ≤ rhs1)
    (hl2 : a ^ d / b ^ (α * (d : ℝ)) * min 1 q ≤
      ((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α)) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (ProbabilityTheory.multivariateGaussian m₁ S₁)
        (ProbabilityTheory.multivariateGaussian m₂ S₂) ≤
      ENNReal.ofReal (α / 2 * rhs1 +
        α * (d : ℝ) / (2 * (α - 1)) * Real.log b -
        (d : ℝ) / (2 * (α - 1)) * Real.log a -
        1 / (2 * (α - 1)) * Real.log (min 1 q)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  rw [InformationTheory.renyiDiv_multivariateGaussian_of_posDef m₁ m₂ hS₁ hS₂ hα₀ hα.ne' hSα]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hterm1 :
      α / 2 * ((m₁ - m₂).ofLp ⬝ᵥ (((1 - α) • S₁ + α • S₂)⁻¹ *ᵥ (m₁ - m₂).ofLp)) ≤
        α / 2 * rhs1 :=
    mul_le_mul_of_nonneg_left hl1 (by positivity)
  have hmin_pos : 0 < a ^ d / b ^ (α * (d : ℝ)) * min 1 q :=
    mul_pos (div_pos (pow_pos ha d) (Real.rpow_pos_of_pos hb _)) (lt_min zero_lt_one hq)
  have hlog_le := Real.log_le_log hmin_pos hl2
  have hlog_eq : Real.log (a ^ d / b ^ (α * (d : ℝ)) * min 1 q) =
      (d : ℝ) * Real.log a - α * (d : ℝ) * Real.log b + Real.log (min 1 q) := by
    rw [Real.log_mul (div_pos (pow_pos ha d) (Real.rpow_pos_of_pos hb _)).ne'
        (lt_min zero_lt_one hq).ne',
      Real.log_div (pow_pos ha d).ne' (Real.rpow_pos_of_pos hb _).ne',
      Real.log_pow, Real.log_rpow hb]
  rw [hlog_eq] at hlog_le
  have hterm2 := mul_le_mul_of_nonneg_left hlog_le
    (by positivity : 0 ≤ 1 / (2 * (α - 1)))
  have hrew :
      1 / (2 * (α - 1)) * ((d : ℝ) * Real.log a - α * (d : ℝ) * Real.log b + Real.log (min 1 q)) =
        (d : ℝ) / (2 * (α - 1)) * Real.log a -
        α * (d : ℝ) / (2 * (α - 1)) * Real.log b +
        1 / (2 * (α - 1)) * Real.log (min 1 q) := by
    ring
  linarith

/-- Gaussian Rényi divergence upper bound $\varepsilon_{\alpha 1}$ under record addition
($s = 1$). -/
theorem renyiDiv_syntheticGaussian_add_le {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hD₂ : IsNormalizedDataset D₂)
    (hAdj : UnboundedAddAdj D₁ D₂) (hα₁ : 1 < α) (hα₂ : α < (n : ℝ) + 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticGaussian D₁) (syntheticGaussian D₂) ≤
      ENNReal.ofReal (epsAlpha1 d σ α n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  have hsub1 : 0 < 1 - α / ((n : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hα₂
  have hsub2 : 0 < (n : ℝ) + 1 - α := sub_pos.mpr hα₂
  have hτ : 0 ≤ tauParam d σ := by rw [tauParam_def]; positivity
  have hq : 0 < (1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
      (1 + tauParam d σ / ((n : ℝ) + 1)) ^ α :=
    div_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) α)
  rw [syntheticGaussian_def, syntheticGaussian_def, epsAlpha1_def]
  exact renyiDiv_multivariateGaussian_le_of_l1_l2
    (hD₁.posDef hσ) (posDef_sampleCov_of_unboundedAddAdj hn hσ hD₁ hAdj) hα₁
    (posDef_comb_of_unboundedAddAdj hn hσ hD₁ hAdj hα₀.le hα₂)
    hsub1 (by positivity) hq
    (l1_add_le hn hσ hD₁ hD₂ hAdj hα₀.le hα₂)
    (l2_add_ge hn hσ hD₁ hD₂ hAdj hα₁ hα₂)

/-- Synthetic-mechanism Rényi divergence upper bound $\varepsilon_{\alpha 1}$ under record
addition ($s = 1$). -/
theorem renyiDiv_syntheticMechanism_add_le {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hD₂ : IsNormalizedDataset D₂)
    (hAdj : UnboundedAddAdj D₁ D₂) (hα₁ : 1 < α) (hα₂ : α < (n : ℝ) + 1) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticMechanism D₁) (syntheticMechanism D₂) ≤
      ENNReal.ofReal (epsAlpha1 d σ α n) := by
  rw [syntheticMechanism_def, syntheticMechanism_def]
  exact (InformationTheory.renyiDiv_map_le _ measurable_clipToCube).trans
    (renyiDiv_syntheticGaussian_add_le hn hσ hD₁ hD₂ hAdj hα₁ hα₂)

/-- Gaussian Rényi divergence upper bound $\varepsilon_{\alpha 2}$ under record removal
($s = -1$). -/
theorem renyiDiv_syntheticGaussian_remove_le {d n : ℕ} {σ α : ℝ}
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (h : UnboundedCond d σ α n) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticGaussian D₁) (syntheticGaussian D₂) ≤
      ENNReal.ofReal (epsAlpha2 d σ α n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hα₀ : 0 < α := zero_lt_one.trans h.one_lt_alpha
  have hα₂ : α < (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ)) :=
    (cParam_def d σ n ▸ h.lt_cParam).trans_le (min_le_right _ _)
  have hq : 0 < (1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ))) /
      (1 - tauParam d σ / (n : ℝ)) ^ α :=
    div_pos h.one_sub_num2_pos (Real.rpow_pos_of_pos h.one_sub_tau_div_pos α)
  rw [syntheticGaussian_def, syntheticGaussian_def, epsAlpha2_def]
  exact renyiDiv_multivariateGaussian_le_of_l1_l2
    (hD₁.posDef h.pos_sigma)
    (posDef_sampleCov_of_unboundedRemoveAdj h.pos_n h.pos_sigma hD₁ hAdj h.tau_lt_n)
    h.one_lt_alpha
    (posDef_comb_of_unboundedRemoveAdj h.pos_n h.pos_sigma hD₁ hAdj h.tau_gt hα₀.le hα₂)
    (by positivity) (by positivity) hq
    (l1_remove_le hD₁ hAdj h)
    (l2_remove_ge hD₁ hAdj h)

/-- Synthetic-mechanism Rényi divergence upper bound $\varepsilon_{\alpha 2}$ under record
removal ($s = -1$). -/
theorem renyiDiv_syntheticMechanism_remove_le {d n : ℕ} {σ α : ℝ}
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (h : UnboundedCond d σ α n) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (syntheticMechanism D₁) (syntheticMechanism D₂) ≤
      ENNReal.ofReal (epsAlpha2 d σ α n) := by
  rw [syntheticMechanism_def, syntheticMechanism_def]
  exact (InformationTheory.renyiDiv_map_le _ measurable_clipToCube).trans
    (renyiDiv_syntheticGaussian_remove_le hD₁ hAdj h)

/-- Direct Gaussian Rényi divergence bound from the $(n + 1)$-record bridge dataset $D_3$ to
$D_2$ using only $D_2 \in \mathcal{D}_\sigma$. -/
theorem renyiDiv_syntheticGaussian_rev_le {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃)
    (hAdj : UnboundedAddAdj D₂ D₃) (hβ : UnboundedCond d σ β n) :
    InformationTheory.renyiDiv (ENNReal.ofReal β)
        (syntheticGaussian D₃) (syntheticGaussian D₂) ≤
      ENNReal.ofReal (actualD32Bound d σ β n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hβ.pos_n
  have hβ_pos : 0 < β := zero_lt_one.trans hβ.one_lt_alpha
  have hmin_pos : 0 < min 1
      ((1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ (β - 1)) :=
    pos_of_mul_pos_right (l2_rev_lower_pos hβ) (by positivity)
  have hq : 0 < (1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
      (1 + tauParam d σ / ((n : ℝ) + 1)) ^ (β - 1) :=
    lt_of_lt_of_le hmin_pos (min_le_right _ _)
  rw [syntheticGaussian_def, syntheticGaussian_def, actualD32Bound_def]
  exact renyiDiv_multivariateGaussian_le_of_l1_l2
    (posDef_sampleCov_of_unboundedAddAdj hβ.pos_n hβ.pos_sigma hD₂ hAdj)
    (hD₂.posDef hβ.pos_sigma) hβ.one_lt_alpha
    (posDef_revComb_of_unboundedAddAdj hD₂ hD₃ hAdj hβ)
    (by positivity) (by positivity) hq
    (l1_rev_le hD₂ hD₃ hAdj hβ)
    (l2_rev_ge hD₂ hD₃ hAdj hβ)

/-- Direct synthetic-mechanism Rényi divergence bound from the $(n + 1)$-record bridge dataset
$D_3$ to $D_2$ using only $D_2 \in \mathcal{D}_\sigma$. -/
theorem renyiDiv_syntheticMechanism_rev_le {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃)
    (hAdj : UnboundedAddAdj D₂ D₃) (hβ : UnboundedCond d σ β n) :
    InformationTheory.renyiDiv (ENNReal.ofReal β)
        (syntheticMechanism D₃) (syntheticMechanism D₂) ≤
      ENNReal.ofReal (actualD32Bound d σ β n) := by
  rw [syntheticMechanism_def, syntheticMechanism_def]
  exact (InformationTheory.renyiDiv_map_le _ measurable_clipToCube).trans
    (renyiDiv_syntheticGaussian_rev_le hD₂ hD₃ hAdj hβ)

/-- Reverse bridge bound bounded above by $\varepsilon_\beta(d, \sigma, \beta, n + 1)$ without
assuming $D_3 \in \mathcal{D}_\sigma$. -/
theorem renyiDiv_syntheticMechanism_rev_le_epsUnbounded {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃)
    (hAdj : UnboundedAddAdj D₂ D₃) (hβ : UnboundedCond d σ β n) :
    InformationTheory.renyiDiv (ENNReal.ofReal β)
        (syntheticMechanism D₃) (syntheticMechanism D₂) ≤
      ENNReal.ofReal (epsUnbounded d σ β (n + 1)) := by
  have hσ₁ : σ ≤ 1 := hD₂.sigma_le_one hβ.pos_d
  exact (renyiDiv_syntheticMechanism_rev_le hD₂ hD₃ hAdj hβ).trans
    (ENNReal.ofReal_le_ofReal (actualD32Bound_le_epsUnbounded hβ hσ₁))

end GaussianBounds

/-! ### Main Unbounded Theorem (`thm:main-private`) -/

section UnboundedMainTheorem

/-- Symmetric pair of Rényi divergence bounds between neighboring datasets $D_1$ (size $n$) and
$D_2$ (size $n + 1$) in $\mathcal{D}_\sigma$. -/
theorem thm_main_private_unbounded_pair {d n : ℕ} {σ α : ℝ}
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hD₂ : InSigmaClass d (n + 1) σ D₂)
    (hAdj : UnboundedAddAdj D₁ D₂) (h : UnboundedCond d σ α n) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
          (syntheticMechanism D₁) (syntheticMechanism D₂) ≤
        ENNReal.ofReal (epsUnbounded d σ α n) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal α)
          (syntheticMechanism D₂) (syntheticMechanism D₁) ≤
        ENNReal.ofReal (epsUnbounded d σ α n) := by
  rw [epsUnbounded_def]
  refine ⟨?_, ?_⟩
  · exact (renyiDiv_syntheticMechanism_add_le h.pos_n h.pos_sigma hD₁ hD₂.isNormalizedDataset
      hAdj h.one_lt_alpha h.alpha_lt_add_one).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact (renyiDiv_syntheticMechanism_remove_le hD₂ hAdj h).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Disjoint union of $\mathcal{D}_\sigma$-datasets of sizes $n$ and $n + 1$. -/
@[expose] def UnboundedSigmaDataset (d : ℕ) (σ : ℝ) (n : ℕ) : Type :=
  {D : Fin n → EuclideanSpace ℝ (Fin d) // InSigmaClass d n σ D} ⊕
    {D : Fin (n + 1) → EuclideanSpace ℝ (Fin d) // InSigmaClass d (n + 1) σ D}

/-- Definitional unfolding for `UnboundedSigmaDataset`. -/
theorem unboundedSigmaDataset_def (d : ℕ) (σ : ℝ) (n : ℕ) :
    UnboundedSigmaDataset d σ n =
      ({D : Fin n → EuclideanSpace ℝ (Fin d) // InSigmaClass d n σ D} ⊕
        {D : Fin (n + 1) → EuclideanSpace ℝ (Fin d) // InSigmaClass d (n + 1) σ D}) := by rfl

/-- Symmetric unbounded adjacency on `UnboundedSigmaDataset d σ n`. -/
def UnboundedSigmaAdj {d n : ℕ} {σ : ℝ} (A B : UnboundedSigmaDataset d σ n) : Prop :=
  match A, B with
  | Sum.inl D₁, Sum.inr D₂ => UnboundedAddAdj D₁.1 D₂.1
  | Sum.inr D₂, Sum.inl D₁ => UnboundedAddAdj D₁.1 D₂.1
  | _, _ => False

/-- Definitional unfolding for `UnboundedSigmaAdj`. -/
theorem unboundedSigmaAdj_def {d n : ℕ} {σ : ℝ} (A B : UnboundedSigmaDataset d σ n) :
    UnboundedSigmaAdj A B =
      match A, B with
      | Sum.inl D₁, Sum.inr D₂ => UnboundedAddAdj D₁.1 D₂.1
      | Sum.inr D₂, Sum.inl D₁ => UnboundedAddAdj D₁.1 D₂.1
      | _, _ => False := by rfl

/-- Symmetry of `UnboundedSigmaAdj`. -/
theorem unboundedSigmaAdj_symm {d n : ℕ} {σ : ℝ} {A B : UnboundedSigmaDataset d σ n}
    (hAB : UnboundedSigmaAdj A B) : UnboundedSigmaAdj B A := by
  rw [unboundedSigmaAdj_def] at hAB ⊢
  cases A <;> cases B <;> exact hAB

/-- Single-record synthetic data generation mechanism on `UnboundedSigmaDataset d σ n`. -/
noncomputable def syntheticMechanismUnbounded {d n : ℕ} {σ : ℝ}
    (A : UnboundedSigmaDataset d σ n) : Measure (EuclideanSpace ℝ (Fin d)) :=
  match A with
  | Sum.inl D₁ => syntheticMechanism D₁.1
  | Sum.inr D₂ => syntheticMechanism D₂.1

/-- Definitional unfolding for `syntheticMechanismUnbounded`. -/
theorem syntheticMechanismUnbounded_def {d n : ℕ} {σ : ℝ}
    (A : UnboundedSigmaDataset d σ n) :
    syntheticMechanismUnbounded A =
      match A with
      | Sum.inl D₁ => syntheticMechanism D₁.1
      | Sum.inr D₂ => syntheticMechanism D₂.1 := by rfl

/-- `syntheticMechanismUnbounded A` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismUnbounded {d n : ℕ} {σ : ℝ}
    (A : UnboundedSigmaDataset d σ n) :
    IsProbabilityMeasure (syntheticMechanismUnbounded A) := by
  rw [syntheticMechanismUnbounded_def]
  cases A with
  | inl D₁ => infer_instance
  | inr D₂ => infer_instance

/-- $k$-record product synthetic mechanism on `UnboundedSigmaDataset d σ n`. -/
noncomputable def syntheticMechanismUnboundedK {d n : ℕ} {σ : ℝ} (k : ℕ)
    (A : UnboundedSigmaDataset d σ n) : Measure (Fin k → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin k ↦ syntheticMechanismUnbounded A

/-- Definitional unfolding for `syntheticMechanismUnboundedK`. -/
theorem syntheticMechanismUnboundedK_def {d n : ℕ} {σ : ℝ} (k : ℕ)
    (A : UnboundedSigmaDataset d σ n) :
    syntheticMechanismUnboundedK k A =
      Measure.pi fun _ : Fin k ↦ syntheticMechanismUnbounded A := by rfl

/-- `syntheticMechanismUnboundedK k A` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismUnboundedK {d n : ℕ} {σ : ℝ} (k : ℕ)
    (A : UnboundedSigmaDataset d σ n) :
    IsProbabilityMeasure (syntheticMechanismUnboundedK k A) := by
  rw [syntheticMechanismUnboundedK_def]
  infer_instance

/-- $n$-record product synthetic mechanism on `UnboundedSigmaDataset d σ n`. -/
noncomputable def syntheticMechanismUnboundedN {d n : ℕ} {σ : ℝ}
    (A : UnboundedSigmaDataset d σ n) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  syntheticMechanismUnboundedK n A

/-- Definitional unfolding for `syntheticMechanismUnboundedN`. -/
theorem syntheticMechanismUnboundedN_def {d n : ℕ} {σ : ℝ}
    (A : UnboundedSigmaDataset d σ n) :
    syntheticMechanismUnboundedN A = syntheticMechanismUnboundedK n A := by rfl

/-- `syntheticMechanismUnboundedN A` is a probability measure. -/
instance isProbabilityMeasure_syntheticMechanismUnboundedN {d n : ℕ} {σ : ℝ}
    (A : UnboundedSigmaDataset d σ n) :
    IsProbabilityMeasure (syntheticMechanismUnboundedN A) := by
  rw [syntheticMechanismUnboundedN_def]
  infer_instance

/-- Main theorem under the unbounded condition (`thm:main-private`): $\mathcal{M}_G$ satisfies
relational $(\alpha, \varepsilon_\alpha)$-RDP on `UnboundedSigmaDataset d σ n` with respect to
`UnboundedSigmaAdj`. -/
theorem thm_main_private {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    InformationTheory.IsRelationRenyiDP
      (UnboundedSigmaAdj (d := d) (σ := σ) (n := n))
      (ENNReal.ofReal α) (epsUnbounded d σ α n) syntheticMechanismUnbounded := by
  rw [InformationTheory.isRelationRenyiDP_iff]
  intro A B hAB
  rw [unboundedSigmaAdj_def] at hAB
  rw [syntheticMechanismUnbounded_def, syntheticMechanismUnbounded_def]
  cases A with
  | inl D₁ =>
    cases B with
    | inl D₁' => exact False.elim hAB
    | inr D₂ => exact (thm_main_private_unbounded_pair D₁.2 D₂.2 hAB h).1
  | inr D₂ =>
    cases B with
    | inl D₁ => exact (thm_main_private_unbounded_pair D₁.2 D₂.2 hAB h).2
    | inr D₂' => exact False.elim hAB

/-- $k$-fold composition of `thm_main_private`: outputting $k$ i.i.d. records satisfies
$(\alpha, k \varepsilon_\alpha)$-RDP under `UnboundedSigmaAdj`. -/
theorem thm_main_private_k {d n : ℕ} {σ α : ℝ} (k : ℕ) (h : UnboundedCond d σ α n) :
    InformationTheory.IsRelationRenyiDP
      (UnboundedSigmaAdj (d := d) (σ := σ) (n := n))
      (ENNReal.ofReal α) ((k : ℝ) * epsUnbounded d σ α n)
      (syntheticMechanismUnboundedK k) := by
  have hα : ENNReal.ofReal α ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans h.one_lt_alpha)).ne'
  have hpi := InformationTheory.IsRelationRenyiDP.pi_const
    (D := UnboundedSigmaDataset d σ n) (ι := Fin k)
    (X := fun _ ↦ EuclideanSpace ℝ (Fin d))
    (M := fun _ ↦ syntheticMechanismUnbounded) hα fun _ ↦ thm_main_private h
  simpa only [Fintype.card_fin] using
    (show InformationTheory.IsRelationRenyiDP
        (UnboundedSigmaAdj (d := d) (σ := σ) (n := n))
        (ENNReal.ofReal α) ((Fintype.card (Fin k) : ℝ) * epsUnbounded d σ α n)
        (syntheticMechanismUnboundedK k) from by
      convert hpi using 1
      ext A : 1
      exact syntheticMechanismUnboundedK_def k A)

/-- $n$-fold composition for $\mathcal{M}_G^n$ (`main.tex:258, 586`): outputting $n$ i.i.d.
records satisfies $(\alpha, n \varepsilon_\alpha)$-RDP under `UnboundedSigmaAdj`. -/
theorem thm_main_private_n {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    InformationTheory.IsRelationRenyiDP
      (UnboundedSigmaAdj (d := d) (σ := σ) (n := n))
      (ENNReal.ofReal α) ((n : ℝ) * epsUnbounded d σ α n)
      syntheticMechanismUnboundedN := by
  have heq : (syntheticMechanismUnboundedN (d := d) (n := n) (σ := σ)) =
      syntheticMechanismUnboundedK n := funext syntheticMechanismUnboundedN_def
  rw [heq]
  exact thm_main_private_k n h

/-- Conversion to $(\varepsilon_{\mathrm{DP}}, \delta)$-DP for $\mathcal{M}_G$ under the unbounded
condition (`prop:rdp-dp`). -/
theorem thm_main_private_dp {d n : ℕ} {σ α δ : ℝ}
    (h : UnboundedCond d σ α n) (hδ : 0 < δ) :
    InformationTheory.IsRelationDP
      (UnboundedSigmaAdj (d := d) (σ := σ) (n := n))
      syntheticMechanismUnbounded (rdpToDpEps α (epsUnbounded d σ α n) δ) δ := by
  rw [rdpToDpEps_def]
  exact (thm_main_private h).isRelationDP
    (fun _ _ hAB ↦ unboundedSigmaAdj_symm hAB)
    h.one_lt_alpha (epsUnbounded_nonneg h) hδ

/-- Conversion to $(\varepsilon_{\mathrm{DP}}, \delta)$-DP for $\mathcal{M}_G^n$ under the
unbounded condition (`prop:rdp-dp`). -/
theorem thm_main_private_n_dp {d n : ℕ} {σ α δ : ℝ}
    (h : UnboundedCond d σ α n) (hδ : 0 < δ) :
    InformationTheory.IsRelationDP
      (UnboundedSigmaAdj (d := d) (σ := σ) (n := n))
      syntheticMechanismUnboundedN
      (rdpToDpEps α ((n : ℝ) * epsUnbounded d σ α n) δ) δ := by
  rw [rdpToDpEps_def]
  exact (thm_main_private_n h).isRelationDP
    (fun _ _ hAB ↦ unboundedSigmaAdj_symm hAB)
    h.one_lt_alpha (mul_nonneg (Nat.cast_nonneg n) (epsUnbounded_nonneg h)) hδ

end UnboundedMainTheorem

/-! ### Unbounded Non-Vacuity Witness -/

section UnboundedWitness

private def finLastOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun o := Option.elim o (Fin.last n) Fin.castSucc
  left_inv j := Fin.lastCases (by simp) (fun _ ↦ by simp) j
  right_inv o := by cases o <;> simp

/-- Joint non-vacuity witness for `thm_main_private`: there exist neighboring datasets $D_1$ of
size $40$ and $D_2$ of size $41$ in $\mathcal{D}_{1/2}$ with distinct empirical covariances
satisfying `UnboundedCond 2 (1 / 2) 2 40` and `UnboundedAddAdj D₁ D₂`. -/
theorem exists_unbounded_main_private_witness :
    ∃ (D₁ : Fin 40 → EuclideanSpace ℝ (Fin 2)) (D₂ : Fin 41 → EuclideanSpace ℝ (Fin 2)),
      UnboundedCond 2 (1 / 2) 2 40 ∧
      InSigmaClass 2 40 (1 / 2) D₁ ∧
      InSigmaClass 2 41 (1 / 2) D₂ ∧
      UnboundedAddAdj D₁ D₂ ∧
      sampleCov D₁ ≠ sampleCov D₂ := by
  have hcond : UnboundedCond 2 (1 / 2) 2 40 := by
    rw [unboundedCond_iff, cParam_def, tauParam_def]
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num
  obtain ⟨D₁', hD₁', hmean₁', hcov₁'⟩ :=
    exists_inSigmaClass_mul 2 (by norm_num : 0 < 10) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let D₁ : Fin 40 → EuclideanSpace ℝ (Fin 2) := D₁'
  have hD₁ : InSigmaClass 2 40 (1 / 2) D₁ := hD₁'
  have hmean₁ : sampleMean D₁ = 0 := hmean₁'
  have hcov₁ : sampleCov D₁ = 1 := hcov₁'
  let D₂ : Fin 41 → EuclideanSpace ℝ (Fin 2) := Fin.snoc D₁ 0
  have he : ∀ j : Fin 41, D₂ j = Option.elim (finLastOptionEquiv 40 j) 0 D₁ :=
    Fin.lastCases
      (by simp [D₂, finLastOptionEquiv, Fin.snoc]; rfl)
      (fun _ ↦ by simp [D₂, finLastOptionEquiv])
  have hcov_sub := sampleCov_sub_smul_of_unboundedAddAdj (by norm_num : 0 < 40) he
  have hcov₂ : sampleCov D₂ = (40 / 41 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hzero : (0 - sampleMean D₁).ofLp = 0 := by
      rw [hmean₁, sub_zero]; rfl
    rw [hzero, Matrix.vecMulVec_zero, smul_zero] at hcov_sub
    have hsub_eq := sub_eq_zero.mp hcov_sub
    rw [hsub_eq, hcov₁]
    norm_num
  have hnorm₂ : IsNormalizedDataset D₂ := by
    rw [isNormalizedDataset_iff]
    refine Fin.lastCases ?_ fun i ↦ ?_
    · rw [isNormalizedRecord_iff]; intro j; simp [D₂, Fin.snoc]
    · dsimp [D₂]; rw [Fin.snoc_castSucc]; exact hD₁.isNormalizedDataset.apply i
  have hD₂ : InSigmaClass 2 41 (1 / 2) D₂ := by
    rw [inSigmaClass_iff]
    refine ⟨hnorm₂, fun z hz ↦ ?_⟩
    rw [hcov₂, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnsq : z.ofLp ⬝ᵥ z.ofLp = 1 := by
      have hsq : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      rw [← hsq, hz, one_pow]
    rw [hnsq, mul_one]
    norm_num
  have hne : sampleCov D₁ ≠ sampleCov D₂ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hcov₁, hcov₂] at h00
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
    norm_num at h00
  exact ⟨D₁, D₂, hcond, hD₁, hD₂, unboundedAddAdj_snoc D₁ 0, hne⟩

end UnboundedWitness

end Papers.arxiv_2303_17849

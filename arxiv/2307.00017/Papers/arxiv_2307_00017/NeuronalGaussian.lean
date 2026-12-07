module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v2), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_00017.NeuronalLognormal

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Neuronal Activity Model and Comparison Bounds (Section IV.B, Eqs. (36)–(39))

This module formalizes Section IV.B of Chwiłka and Karbowski (`arXiv:2307.00017v2`) for normally
distributed correlated presynaptic firing rates `f` and independent finite-variance synaptic
weights `w`:

- Exact postsynaptic variance and its weak-correlation expansion (Eq. (36)), plus a proof that
  the paper's omission of `+ O(κ^2)` in Eq. (36) is strictly inaccurate for `3 ≤ n` and
  `0 < κ < 1`.
- Exact cross-covariances `Cov(Y, f_i)` and weak-correlation expansion (Eq. (37)).
- Exact Schur quadratic form `Cov_{Yf}ᵀ Σ_f⁻¹ Cov_{Yf}` and its expansion (Eq. (38)).
- Exact cancellation `Σ_Y - Q = n (⟨f⟩^2 + Var(f)) Var(w)`, exact Gaussian mutual information,
  weak-correlation and large-`n` expansion (Eq. (39)), and the finite upper bound
  `(1 / ln 4) ln (1 + ⟨w⟩^2 / Var(w))` at `κ = 0`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2307_00017

/-! ### 0. KMS boundary factor and elementary `O(κ^2)` helpers -/

section KMSBoundaryAndAsymptotics

private lemma natAbs_sub_symm (a b : ℤ) : Int.natAbs (a - b) = Int.natAbs (b - a) := by
  rw [← Int.natAbs_neg (a - b), neg_sub]

private lemma natAbs_fin_sub {n : ℕ} (i j : Fin n) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) =
      if (j : ℕ) ≤ (i : ℕ) then (i : ℕ) - (j : ℕ) else (j : ℕ) - (i : ℕ) := by
  have hi : (i : ℤ) = ((i : ℕ) : ℤ) := rfl
  have hj : (j : ℤ) = ((j : ℕ) : ℤ) := rfl
  rw [hi, hj]
  split_ifs <;> omega

/-- Boundary factor in weak-correlation KMS row sums: `1` at the endpoints `0` and `n - 1`, and
`2` in the interior. Equals `δ_{i,0} + δ_{i,n-1} + 2(1 - δ_{i,0})(1 - δ_{i,n-1})` for `2 ≤ n`. -/
def kmsBoundaryFactor (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then 1 else 2

/-- Definitional equation for `kmsBoundaryFactor`. -/
theorem kmsBoundaryFactor_def (n : ℕ) (i : Fin n) :
    kmsBoundaryFactor n i = if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then 1 else 2 := (rfl)

/-- Equivalence between `kmsBoundaryFactor n i` and the Kronecker-delta formula
`δ_{i,0} + δ_{i,n-1} + 2(1 - δ_{i,0})(1 - δ_{i,n-1})` for `2 ≤ n`. -/
theorem kmsBoundaryFactor_eq_kronecker {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    kmsBoundaryFactor n i =
      (if (i : ℕ) = 0 then (1 : ℝ) else 0) +
        (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) +
        2 * (1 - if (i : ℕ) = 0 then (1 : ℝ) else 0) *
          (1 - if (i : ℕ) = n - 1 then (1 : ℝ) else 0) := by
  rw [kmsBoundaryFactor_def]
  by_cases hi0 : (i : ℕ) = 0 <;> by_cases hil : (i : ℕ) = n - 1
  · exfalso; omega
  · have h0n : (0 : ℕ) ≠ n - 1 := by omega
    simp [hi0, h0n]
  · have hn0 : n - 1 ≠ 0 := by omega
    simp [hil, hn0]
  · simp [hi0, hil]

/-- Sum of `kmsBoundaryFactor n i` over `i : Fin n` equals `2 * (n - 1)` when `2 ≤ n`. -/
theorem sum_kmsBoundaryFactor {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, kmsBoundaryFactor n i) = 2 * ((n : ℝ) - 1) := by
  have hterm : ∀ i : Fin n, kmsBoundaryFactor n i =
      2 - (if (i : ℕ) = 0 then (1 : ℝ) else 0) -
        (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) := by
    intro i
    rw [kmsBoundaryFactor_def]
    by_cases hi0 : (i : ℕ) = 0 <;> by_cases hil : (i : ℕ) = n - 1
    · exfalso; omega
    · have h0n : (0 : ℕ) ≠ n - 1 := by omega
      simp [hi0, h0n]; norm_num
    · have hn0 : n - 1 ≠ 0 := by omega
      simp [hil, hn0]; norm_num
    · simp [hi0, hil]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hz : (∑ i : Fin n, if (i : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi; have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hl : (∑ i : Fin n, if (i : ℕ) = n - 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp
    · intro i _ hi; have : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hz, hl]
  ring

private lemma sum_erase_kms_pow_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (γ : ℝ) :
    (∑ j ∈ Finset.univ.erase i, γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) =
      kmsBoundaryFactor n i * γ +
        ∑ j ∈ (Finset.univ.erase i).filter
            (fun j : Fin n ↦ 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ))),
          γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  let adj : Finset (Fin n) :=
    (Finset.univ.erase i).filter
      (fun j : Fin n ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) = 1)
  let far : Finset (Fin n) :=
    (Finset.univ.erase i).filter
      (fun j : Fin n ↦ 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)))
  have hdisj : Disjoint adj far := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [adj, far, Finset.mem_filter] at hj1 hj2
    omega
  have hunion : Finset.univ.erase i = adj ∪ far := by
    ext j
    simp only [adj, far, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, natAbs_fin_sub]
    split_ifs <;> omega
  have hadj_sum : (∑ j ∈ adj, γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) =
      kmsBoundaryFactor n i * γ := by
    have hpow : ∀ j ∈ adj, γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) = γ := by
      intro j hj
      simp only [adj, Finset.mem_filter] at hj
      rw [hj.2, pow_one]
    rw [Finset.sum_congr rfl hpow, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [kmsBoundaryFactor_def]
    by_cases hi0 : (i : ℕ) = 0
    · have hadj_eq : adj = {⟨1, by omega⟩} := by
        ext j
        simp only [adj, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          Finset.mem_singleton, and_true, ne_eq, Fin.ext_iff, natAbs_fin_sub]
        rw [hi0]
        split_ifs <;> omega
      rw [hadj_eq, Finset.card_singleton, Nat.cast_one, ite_eq_left (Or.inl hi0)]
    · by_cases hil : (i : ℕ) = n - 1
      · have hadj_eq : adj = {⟨n - 2, by omega⟩} := by
          ext j
          simp only [adj, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            Finset.mem_singleton, and_true, ne_eq, Fin.ext_iff, natAbs_fin_sub]
          have hj_lt : (j : ℕ) < n := j.isLt
          rw [hil]
          split_ifs <;> omega
        rw [hadj_eq, Finset.card_singleton, Nat.cast_one, ite_eq_left (Or.inr hil)]
      · have hi_lt : (i : ℕ) < n := i.isLt
        have hiv1 : 1 ≤ (i : ℕ) := by omega
        have hiv_lt : (i : ℕ) + 1 < n := by omega
        have hnot : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = n - 1) := not_or.mpr ⟨hi0, hil⟩
        have hne_pair : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ≠ ⟨(i : ℕ) + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hadj_eq : adj = {⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, by omega⟩} := by
          ext j
          simp only [adj, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, and_true, ne_eq, Fin.ext_iff, natAbs_fin_sub]
          have hj_lt : (j : ℕ) < n := j.isLt
          split_ifs <;> omega
        rw [hadj_eq, Finset.card_pair hne_pair, Nat.cast_two, ite_eq_right hnot]
  conv_lhs => rw [hunion, Finset.sum_union hdisj, hadj_sum]

private lemma isBigO_pow_sq {k : ℕ} (hk : 2 ≤ k) :
    (fun γ : ℝ ↦ γ ^ k) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with γ hγ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hγ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
  have hk_eq : |γ| ^ k = |γ| ^ 2 * |γ| ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  rw [hk_eq]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hγ.le)

/-- Weak-correlation row sum expansion: for `2 ≤ n` and `i : Fin n`,
`∑_{j ≠ i} γ^{|i - j|} = kmsBoundaryFactor n i * γ + O(γ^2)`. -/
theorem sum_erase_kms_pow_isBigO {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (fun γ : ℝ ↦ (∑ j ∈ Finset.univ.erase i, γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) -
        kmsBoundaryFactor n i * γ) =O[nhds 0] (fun γ ↦ γ ^ 2) := by
  let far := (Finset.univ.erase i).filter
    (fun j : Fin n ↦ 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)))
  have heq : (fun γ : ℝ ↦ (∑ j ∈ Finset.univ.erase i, γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) -
      kmsBoundaryFactor n i * γ) =
      ∑ j ∈ far, fun γ : ℝ ↦ γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := funext fun γ ↦ by
    rw [sum_erase_kms_pow_eq hn i γ, add_sub_cancel_left, Finset.sum_apply]
  rw [heq]
  exact Asymptotics.IsBigO.sum fun j hj ↦ isBigO_pow_sq (Finset.mem_filter.mp hj).2

/-- Weak-correlation double sum expansion: for `2 ≤ n`,
`∑_{i ≠ j} γ^{|i - j|} = 2 * (n - 1) * γ + O(γ^2)`. -/
theorem double_sum_erase_kms_pow_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun γ : ℝ ↦ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) - 2 * ((n : ℝ) - 1) * γ) =O[nhds 0]
      (fun γ ↦ γ ^ 2) := by
  have heq : (fun γ : ℝ ↦ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) - 2 * ((n : ℝ) - 1) * γ) =
      ∑ i : Fin n, fun γ : ℝ ↦ (∑ j ∈ Finset.univ.erase i,
        γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) - kmsBoundaryFactor n i * γ := funext fun γ ↦ by
    rw [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_kmsBoundaryFactor hn]
  rw [heq]
  exact Asymptotics.IsBigO.sum fun i _ ↦ sum_erase_kms_pow_isBigO hn i

private lemma log_one_add_sub_id_isBigO_sq :
    (fun y : ℝ ↦ Real.log (1 + y) - y) =O[nhds 0] (fun y ↦ y ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  have hy_lo : (1 : ℝ) / 2 ≤ 1 + y := by linarith [(abs_lt.mp hy).1]
  have hy_pos : 0 < 1 + y := by linarith
  have hup : Real.log (1 + y) ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlo_aux : Real.log ((1 + y)⁻¹) ≤ (1 + y)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
  rw [Real.log_inv] at hlo_aux
  have hdiff : y - Real.log (1 + y) ≤ 2 * y ^ 2 := by
    have h1 : y - Real.log (1 + y) ≤ y + ((1 + y)⁻¹ - 1) := by linarith
    have h2 : y + ((1 + y)⁻¹ - 1) = y ^ 2 / (1 + y) := by
      field_simp [hy_pos.ne']
      ring
    have h3 : y ^ 2 / (1 + y) ≤ 2 * y ^ 2 := by
      rw [div_le_iff₀ hy_pos]
      nlinarith [sq_nonneg y]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith),
    abs_of_nonneg (sq_nonneg y)]
  exact hdiff

end KMSBoundaryAndAsymptotics

/-! ### 1. Gaussian presynaptic rates and finite-variance weights (Eqs. (36)–(39)) -/

section GaussianNeuronalModel

/-- Joint probability measure for `n` Gaussian presynaptic firing rates
`f ~ N(mf 1, kmsMatrix n vf κ)` and `n` independent identically distributed synaptic weights
`w ~ μw^⊗n`. -/
def neuronalGaussianJointMeasure (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  (multivariateGaussian (WithLp.toLp 2 fun _ ↦ mf) (kmsMatrix n vf κ)).prod
    (Measure.pi fun _ : Fin n ↦ μw)

/-- Definitional equation for `neuronalGaussianJointMeasure`. -/
theorem neuronalGaussianJointMeasure_def (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) :
    neuronalGaussianJointMeasure n mf vf κ μw =
      (multivariateGaussian (WithLp.toLp 2 fun _ ↦ mf) (kmsMatrix n vf κ)).prod
        (Measure.pi fun _ : Fin n ↦ μw) := (rfl)

/-- Postsynaptic firing rate `Y = ∑ i, w_i * f_i` on the joint Gaussian-weight sample space. -/
def gaussianPostsynapticRate (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin n, p.2 i * p.1 i

/-- Definitional equation for `gaussianPostsynapticRate`. -/
theorem gaussianPostsynapticRate_def (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    gaussianPostsynapticRate n p = ∑ i : Fin n, p.2 i * p.1 i := (rfl)

private lemma memLp_two_eval_gaussian {n : ℕ} (mf vf κ : ℝ) (hvf : 0 ≤ vf) (hκ : |κ| < 1)
    (i : Fin n) :
    MemLp (fun f : EuclideanSpace ℝ (Fin n) ↦ f i) 2
      (multivariateGaussian (WithLp.toLp 2 fun _ ↦ mf) (kmsMatrix n vf κ)) := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := WithLp.toLp 2 fun _ : Fin n ↦ mf) (kmsMatrix_posSemidef hvf hκ) (i := i)
  exact (IsGaussian.memLp_two_id (μ := gaussianReal _ _)).comp_measurePreserving hmp

private lemma integrable_eval_gaussian {n : ℕ} (mf vf κ : ℝ) (hvf : 0 ≤ vf) (hκ : |κ| < 1)
    (i : Fin n) :
    Integrable (fun f : EuclideanSpace ℝ (Fin n) ↦ f i)
      (multivariateGaussian (WithLp.toLp 2 fun _ ↦ mf) (kmsMatrix n vf κ)) :=
  (memLp_two_eval_gaussian mf vf κ hvf hκ i).integrable one_le_two

private lemma integrable_mul_eval_gaussian {n : ℕ} (mf vf κ : ℝ) (hvf : 0 ≤ vf) (hκ : |κ| < 1)
    (i j : Fin n) :
    Integrable (fun f : EuclideanSpace ℝ (Fin n) ↦ f i * f j)
      (multivariateGaussian (WithLp.toLp 2 fun _ ↦ mf) (kmsMatrix n vf κ)) :=
  (memLp_two_eval_gaussian mf vf κ hvf hκ i).integrable_mul
    (memLp_two_eval_gaussian mf vf κ hvf hκ j)

private lemma memLp_two_eval_pi {n : ℕ} {μw : Measure ℝ} [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) (i : Fin n) :
    MemLp (fun w : Fin n → ℝ ↦ w i) 2 (Measure.pi fun _ : Fin n ↦ μw) :=
  hw_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μw) i)

private lemma integrable_eval_pi {n : ℕ} {μw : Measure ℝ} [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) (i : Fin n) :
    Integrable (fun w : Fin n → ℝ ↦ w i) (Measure.pi fun _ : Fin n ↦ μw) :=
  (memLp_two_eval_pi hw_mem i).integrable one_le_two

private lemma integrable_mul_eval_pi {n : ℕ} {μw : Measure ℝ} [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) (i j : Fin n) :
    Integrable (fun w : Fin n → ℝ ↦ w i * w j) (Measure.pi fun _ : Fin n ↦ μw) :=
  (memLp_two_eval_pi hw_mem i).integrable_mul (memLp_two_eval_pi hw_mem j)

private lemma integral_mul_eval_gaussian {n : ℕ} (mf vf κ : ℝ) (hvf : 0 ≤ vf) (hκ : |κ| < 1)
    (i j : Fin n) :
    ∫ f, f i * f j ∂multivariateGaussian (WithLp.toLp 2 fun _ ↦ mf) (kmsMatrix n vf κ) =
      mf ^ 2 + vf * κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  let μf := multivariateGaussian (WithLp.toLp 2 fun _ : Fin n ↦ mf) (kmsMatrix n vf κ)
  have hcov := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 fun _ : Fin n ↦ mf)
    (kmsMatrix_posSemidef hvf hκ) i j
  rw [covariance_eq_sub (memLp_two_eval_gaussian mf vf κ hvf hκ i)
    (memLp_two_eval_gaussian mf vf κ hvf hκ j)] at hcov
  have hprod : (fun f : EuclideanSpace ℝ (Fin n) ↦ f i) * (fun f ↦ f j) =
      fun f ↦ f i * f j := rfl
  rw [hprod, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian, kmsMatrix_apply] at hcov
  change _ - mf * mf = _ at hcov
  linarith

private lemma integral_eval_pi {n : ℕ} {μw : Measure ℝ} [IsProbabilityMeasure μw]
    {mw : ℝ} (hmw : ∫ w, w ∂μw = mw) (i : Fin n) :
    ∫ w, w i ∂Measure.pi (fun _ : Fin n ↦ μw) = mw := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μw) i
  calc
    ∫ w, w i ∂Measure.pi (fun _ : Fin n ↦ μw) =
        ∫ x : ℝ, x ∂((Measure.pi fun _ : Fin n ↦ μw).map (Function.eval i)) :=
      (integral_map hmp.measurable.aemeasurable
        (by fun_prop : Measurable (id : ℝ → ℝ)).aestronglyMeasurable).symm
    _ = ∫ x : ℝ, x ∂μw := by rw [hmp.map_eq]
    _ = mw := hmw

private lemma integral_sq_eval_pi {n : ℕ} {μw : Measure ℝ} [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) {mw vw : ℝ} (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (i : Fin n) :
    ∫ w, (w i) ^ 2 ∂Measure.pi (fun _ : Fin n ↦ μw) = mw ^ 2 + vw := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μw) i
  have hsq : ∫ w, (w i) ^ 2 ∂Measure.pi (fun _ : Fin n ↦ μw) = ∫ x : ℝ, x ^ 2 ∂μw := by
    calc
      ∫ w, (w i) ^ 2 ∂Measure.pi (fun _ : Fin n ↦ μw) =
          ∫ x : ℝ, x ^ 2 ∂((Measure.pi fun _ : Fin n ↦ μw).map (Function.eval i)) :=
        (integral_map hmp.measurable.aemeasurable
          (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 2 ∂μw := by rw [hmp.map_eq]
  rw [hsq]
  have hvar := variance_eq_sub (μ := μw) hw_mem
  have hmw' : ∫ x : ℝ, id x ∂μw = mw := hmw
  rw [hvw, hmw'] at hvar
  have hsq2 : (id ^ 2 : ℝ → ℝ) = fun x ↦ x ^ 2 := rfl
  rw [hsq2] at hvar
  linarith

private lemma integral_mul_eval_pi_of_ne {n : ℕ} {μw : Measure ℝ} [IsProbabilityMeasure μw]
    {mw : ℝ} (hmw : ∫ w, w ∂μw = mw) {i j : Fin n} (hij : i ≠ j) :
    ∫ w, w i * w j ∂Measure.pi (fun _ : Fin n ↦ μw) = mw ^ 2 := by
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μw) hij
  have hmul : ∫ w, w i * w j ∂Measure.pi (fun _ : Fin n ↦ μw) =
      ∫ q : ℝ × ℝ, q.1 * q.2 ∂(μw.prod μw) := by
    calc
      ∫ w, w i * w j ∂Measure.pi (fun _ : Fin n ↦ μw) =
          ∫ q : ℝ × ℝ, q.1 * q.2 ∂((Measure.pi fun _ : Fin n ↦ μw).map
            (fun w : Fin n → ℝ ↦ (w i, w j))) :=
        (integral_map hmp.measurable.aemeasurable
          (by fun_prop : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2)).aestronglyMeasurable).symm
      _ = ∫ q : ℝ × ℝ, q.1 * q.2 ∂(μw.prod μw) := by rw [hmp.map_eq]
  rw [hmul, MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x), hmw, sq]

private lemma memLp_two_prod_term (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) (hvf : 0 ≤ vf) (hκ : |κ| < 1) (i : Fin n) :
    MemLp (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.2 i * p.1 i) 2
      (neuronalGaussianJointMeasure n mf vf κ μw) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ (p.2 i * p.1 i) ^ 2) =
      fun p ↦ (p.1 i * p.1 i) * (p.2 i * p.2 i) := funext fun p ↦ by ring
  rw [heq, neuronalGaussianJointMeasure_def]
  exact (integrable_mul_eval_gaussian mf vf κ hvf hκ i i).mul_prod
    (integrable_mul_eval_pi hw_mem i i)

private lemma memLp_two_gaussianPostsynapticRate (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) (hvf : 0 ≤ vf) (hκ : |κ| < 1) :
    MemLp (gaussianPostsynapticRate n) 2 (neuronalGaussianJointMeasure n mf vf κ μw) := by
  have heq : gaussianPostsynapticRate n =
      fun p ↦ ∑ i : Fin n, p.2 i * p.1 i := funext fun p ↦ gaussianPostsynapticRate_def n p
  rw [heq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_two_prod_term n mf vf κ μw hw_mem hvf hκ i

private lemma memLp_two_gaussian_f (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) [IsProbabilityMeasure μw]
    (hvf : 0 ≤ vf) (hκ : |κ| < 1) (i : Fin n) :
    MemLp (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.1 i) 2
      (neuronalGaussianJointMeasure n mf vf κ μw) := by
  rw [neuronalGaussianJointMeasure_def]
  exact (memLp_two_eval_gaussian mf vf κ hvf hκ i).comp_measurePreserving measurePreserving_fst

/-- First moment of the Gaussian-weight postsynaptic firing rate `⟨Y⟩ = n * mw * mf`. -/
theorem gaussian_postsynaptic_mean (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) {mw : ℝ} (hmw : ∫ w, w ∂μw = mw) (hvf : 0 ≤ vf) (hκ : |κ| < 1) :
    ∫ p, gaussianPostsynapticRate n p ∂neuronalGaussianJointMeasure n mf vf κ μw =
      (n : ℝ) * mw * mf := by
  let μ := neuronalGaussianJointMeasure n mf vf κ μw
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ]; rw [neuronalGaussianJointMeasure_def]; infer_instance
  have hint_term : ∀ i : Fin n,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.2 i * p.1 i) μ := fun i ↦
    (memLp_two_prod_term n mf vf κ μw hw_mem hvf hκ i).integrable one_le_two
  simp_rw [gaussianPostsynapticRate_def]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have hterm : ∀ i : Fin n,
      ∫ p, p.2 i * p.1 i ∂μ = mw * mf := fun i ↦ by
    have hcomm : (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.2 i * p.1 i) =
        fun p ↦ p.1 i * p.2 i := funext fun p ↦ mul_comm _ _
    dsimp only [μ]
    rw [hcomm, neuronalGaussianJointMeasure_def,
      MeasureTheory.integral_prod_mul (fun f : EuclideanSpace ℝ (Fin n) ↦ f i)
        (fun w : Fin n → ℝ ↦ w i),
      TauCeti.Probability.integral_eval_multivariateGaussian, integral_eval_pi hmw i]
    change mf * mw = mw * mf
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact variance of the postsynaptic firing rate `Y` for Gaussian presynaptic firing rates and
arbitrary independent finite-variance synaptic weights (exact form underlying Eq. (36)). -/
theorem gaussian_postsynaptic_var_exact (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw) (hvf : 0 ≤ vf) (hκ : |κ| < 1) :
    Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] =
      (n : ℝ) * ((mw ^ 2 + vw) * (mf ^ 2 + vf) - mw ^ 2 * mf ^ 2) +
        mw ^ 2 * vf * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  let μ := neuronalGaussianJointMeasure n mf vf κ μw
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ]; rw [neuronalGaussianJointMeasure_def]; infer_instance
  have hmemY := memLp_two_gaussianPostsynapticRate n mf vf κ μw hw_mem hvf hκ
  rw [variance_eq_sub hmemY]
  have hint_prod : ∀ i j : Fin n,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        (p.2 i * p.1 i) * (p.2 j * p.1 j)) μ := fun i j ↦
    (memLp_two_prod_term n mf vf κ μw hw_mem hvf hκ i).integrable_mul
      (memLp_two_prod_term n mf vf κ μw hw_mem hvf hκ j)
  have hY2 : ∫ p, (gaussianPostsynapticRate n ^ 2) p ∂μ =
      (n : ℝ) * ((mw ^ 2 + vw) * (mf ^ 2 + vf)) +
        mw ^ 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (mf ^ 2 + vf * κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    have heq : (gaussianPostsynapticRate n ^ 2) =
        fun p ↦ ∑ i : Fin n, ∑ j : Fin n, (p.2 i * p.1 i) * (p.2 j * p.1 j) := funext fun p ↦ by
      change (gaussianPostsynapticRate n p) ^ 2 = _
      simp_rw [gaussianPostsynapticRate_def, sq, Finset.sum_mul, Finset.mul_sum]
    rw [heq, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    have hinner : ∀ i : Fin n,
        (∫ p, (∑ j : Fin n, (p.2 i * p.1 i) * (p.2 j * p.1 j)) ∂μ) =
          ∑ j : Fin n, ∫ p, (p.2 i * p.1 i) * (p.2 j * p.1 j) ∂μ :=
      fun i ↦ MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j
    simp_rw [hinner]
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, ∫ p, (p.2 i * p.1 i) * (p.2 j * p.1 j) ∂μ) =
          (∫ p, (p.2 i * p.1 i) * (p.2 i * p.1 i) ∂μ) +
            ∑ j ∈ Finset.univ.erase i, ∫ p, (p.2 i * p.1 i) * (p.2 j * p.1 j) ∂μ :=
      fun i ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∀ i : Fin n,
        ∫ p, (p.2 i * p.1 i) * (p.2 i * p.1 i) ∂μ = (mw ^ 2 + vw) * (mf ^ 2 + vf) := fun i ↦ by
      have hcomm : (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
          (p.2 i * p.1 i) * (p.2 i * p.1 i)) =
          fun p ↦ (p.1 i * p.1 i) * ((p.2 i) ^ 2) := funext fun p ↦ by ring
      dsimp only [μ]
      rw [hcomm, neuronalGaussianJointMeasure_def,
        MeasureTheory.integral_prod_mul (fun f : EuclideanSpace ℝ (Fin n) ↦ f i * f i)
          (fun w : Fin n → ℝ ↦ (w i) ^ 2),
        integral_mul_eval_gaussian mf vf κ hvf hκ i i,
        integral_sq_eval_pi hw_mem hmw hvw i]
      simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one]
      ring
    have hoff : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        ∫ p, (p.2 i * p.1 i) * (p.2 j * p.1 j) ∂μ =
          mw ^ 2 * (mf ^ 2 + vf * κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hcomm : (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
          (p.2 i * p.1 i) * (p.2 j * p.1 j)) =
          fun p ↦ (p.1 i * p.1 j) * (p.2 i * p.2 j) := funext fun p ↦ by ring
      dsimp only [μ]
      rw [hcomm, neuronalGaussianJointMeasure_def,
        MeasureTheory.integral_prod_mul (fun f : EuclideanSpace ℝ (Fin n) ↦ f i * f j)
          (fun w : Fin n → ℝ ↦ w i * w j),
        integral_mul_eval_gaussian mf vf κ hvf hκ i j, integral_mul_eval_pi_of_ne hmw hij]
      ring
    have hdiag_sum : (∑ i : Fin n, ∫ p, (p.2 i * p.1 i) * (p.2 i * p.1 i) ∂μ) =
        (n : ℝ) * ((mw ^ 2 + vw) * (mf ^ 2 + vf)) := by
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hoff_sum : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ∫ p, (p.2 i * p.1 i) * (p.2 j * p.1 j) ∂μ) =
        mw ^ 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (mf ^ 2 + vf * κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ hoff i j hj
    rw [hdiag_sum, hoff_sum]
    simp_rw [Finset.sum_add_distrib]
  have hconst_sum : (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, (mf ^ 2)) =
      ((n : ℝ) ^ 2 - (n : ℝ)) * mf ^ 2 := by
    have h1 : ∀ i : Fin n, (∑ _j ∈ Finset.univ.erase i, mf ^ 2) = ((n : ℝ) - 1) * mf ^ 2 := by
      intro i
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i).ne'
      rw [Nat.cast_sub hn1, Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hY2
  rw [hY2, gaussian_postsynaptic_mean n mf vf κ μw hw_mem hmw hvf hκ, hconst_sum]
  ring

/-- Weak-correlation expansion of Gaussian postsynaptic variance (Eq. (36) with `+ O(κ^2)`). -/
theorem gaussian_postsynaptic_var_expansion {n : ℕ} (hn : 2 ≤ n) (mf vf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw) (hvf : 0 ≤ vf) :
    (fun κ : ℝ ↦
        Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] -
          ((n : ℝ) * ((mw ^ 2 + vw) * (mf ^ 2 + vf) - mw ^ 2 * mf ^ 2) +
            2 * ((n : ℝ) - 1) * κ * mw ^ 2 * vf)) =O[nhds 0] (fun κ ↦ κ ^ 2) := by
  have hbase := (double_sum_erase_kms_pow_isBigO hn).const_mul_left (mw ^ 2 * vf)
  refine hbase.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with κ hκ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hκ
  rw [gaussian_postsynaptic_var_exact n mf vf κ μw hw_mem hmw hvw hvf hκ]
  ring

/-- Compiled-source erratum in Eq. (36): for `3 ≤ n`, `0 < vf`, `mw ≠ 0`, and `0 < κ < 1`,
the exact Gaussian postsynaptic variance differs strictly from the unperturbed + linear Eq. (36)
expression (missing `+ O(κ^2)`). -/
theorem erratum_eq36_ne_exact {n : ℕ} (hn : 3 ≤ n) (mf vf κ : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (hvf : 0 < vf) (hmw0 : mw ≠ 0) (hκ_pos : 0 < κ) (hκ_lt : κ < 1) :
    Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] ≠
      (n : ℝ) * ((mw ^ 2 + vw) * (mf ^ 2 + vf) - mw ^ 2 * mf ^ 2) +
        2 * ((n : ℝ) - 1) * κ * mw ^ 2 * vf := by
  have hκ_abs : |κ| < 1 := abs_lt.mpr ⟨by linarith, hκ_lt⟩
  rw [gaussian_postsynaptic_var_exact n mf vf κ μw hw_mem hmw hvw hvf.le hκ_abs]
  have hdiff_eq :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) -
        2 * ((n : ℝ) - 1) * κ =
      ∑ i : Fin n, ∑ j ∈ (Finset.univ.erase i).filter
          (fun j : Fin n ↦ 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ))),
        κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    rw [← sum_kmsBoundaryFactor (by omega : 2 ≤ n), Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_erase_kms_pow_eq (by omega : 2 ≤ n) i κ, add_sub_cancel_left]
  have hterm_pos : 0 < ∑ i : Fin n, ∑ j ∈ (Finset.univ.erase i).filter
        (fun j : Fin n ↦ 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ))),
      κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    have hnonneg : ∀ i : Fin n, 0 ≤ ∑ j ∈ (Finset.univ.erase i).filter
        (fun j : Fin n ↦ 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ))),
        κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ_pos.le _
    have h0_pos : 0 < ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).filter
        (fun j : Fin n ↦ 2 ≤ Int.natAbs (((⟨0, by omega⟩ : Fin n) : ℤ) - (j : ℤ))),
        κ ^ Int.natAbs (((⟨0, by omega⟩ : Fin n) : ℤ) - (j : ℤ)) := by
      refine Finset.sum_pos' (fun _ _ ↦ pow_nonneg hκ_pos.le _) ⟨⟨2, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨Fin.ne_of_val_ne (by simp), ?_⟩
        norm_num
      · exact pow_pos hκ_pos _
    exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨⟨0, by omega⟩, Finset.mem_univ _, h0_pos⟩
  have hsum_gt : 2 * ((n : ℝ) - 1) * κ <
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    linarith
  have hcoeff : 0 < mw ^ 2 * vf := mul_pos (sq_pos_of_ne_zero hmw0) hvf
  nlinarith

/-- Exact covariance `Cov(Y, f_i) = mw * vf * ∑ j, κ ^ |i - j|` in the Gaussian model. -/
theorem gaussian_postsynaptic_cov_exact (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvf : 0 ≤ vf) (hκ : |κ| < 1) (i : Fin n) :
    cov[gaussianPostsynapticRate n, fun p ↦ p.1 i;
        neuronalGaussianJointMeasure n mf vf κ μw] =
      mw * vf * ∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  let μ := neuronalGaussianJointMeasure n mf vf κ μw
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ]; rw [neuronalGaussianJointMeasure_def]; infer_instance
  have hmemY := memLp_two_gaussianPostsynapticRate n mf vf κ μw hw_mem hvf hκ
  have hmemf := memLp_two_gaussian_f n mf vf κ μw hvf hκ i
  rw [covariance_eq_sub hmemY hmemf]
  have hprod_eq : (gaussianPostsynapticRate n *
        fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.1 i) =
      fun p ↦ ∑ j : Fin n, (p.1 j * p.1 i) * p.2 j := funext fun p ↦ by
    change gaussianPostsynapticRate n p * p.1 i = _
    rw [gaussianPostsynapticRate_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j : Fin n,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        (p.1 j * p.1 i) * p.2 j) μ := fun j ↦ by
    dsimp only [μ]
    rw [neuronalGaussianJointMeasure_def]
    exact (integrable_mul_eval_gaussian mf vf κ hvf hκ j i).mul_prod (integrable_eval_pi hw_mem j)
  have hEYf : ∫ p, (gaussianPostsynapticRate n *
        fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.1 i) p ∂μ =
      mw * ∑ j : Fin n, (mf ^ 2 + vf * κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    rw [hprod_eq, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [μ]
    rw [neuronalGaussianJointMeasure_def,
      MeasureTheory.integral_prod_mul (fun f : EuclideanSpace ℝ (Fin n) ↦ f j * f i)
        (fun w : Fin n → ℝ ↦ w j),
      integral_mul_eval_gaussian mf vf κ hvf hκ j i, integral_eval_pi hmw j,
      natAbs_sub_symm j i]
    ring
  have hEf : ∫ p, p.1 i ∂μ = mf := by
    have h1 : (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ p.1 i) =
        fun p ↦ p.1 i * (1 : ℝ) := funext fun p ↦ (mul_one _).symm
    dsimp only [μ]
    rw [h1, neuronalGaussianJointMeasure_def,
      MeasureTheory.integral_prod_mul (fun f : EuclideanSpace ℝ (Fin n) ↦ f i)
        (fun _ : Fin n → ℝ ↦ (1 : ℝ)),
      TauCeti.Probability.integral_eval_multivariateGaussian, integral_const, probReal_univ,
      one_smul, mul_one]
  rw [hEYf, gaussian_postsynaptic_mean n mf vf κ μw hw_mem hmw hvf hκ, hEf]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Weak-correlation expansion of `Cov(Y, f_i)` (Eq. (37)). -/
theorem gaussian_postsynaptic_cov_expansion {n : ℕ} (hn : 2 ≤ n) (mf vf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvf : 0 ≤ vf) (i : Fin n) :
    (fun κ : ℝ ↦
        cov[gaussianPostsynapticRate n, fun p ↦ p.1 i;
            neuronalGaussianJointMeasure n mf vf κ μw] -
          mw * vf * (1 + κ * kmsBoundaryFactor n i)) =O[nhds 0] (fun κ ↦ κ ^ 2) := by
  have hbase := (sum_erase_kms_pow_isBigO hn i).const_mul_left (mw * vf)
  refine hbase.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with κ hκ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hκ
  rw [gaussian_postsynaptic_cov_exact n mf vf κ μw hw_mem hmw hvf hκ i,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, Int.natAbs_zero, pow_zero]
  ring

/-- Cross-covariance column vector `Cov(Y, f) ∈ ℝ^{n × 1}` for the Gaussian neuronal model. -/
def gaussianCovYf (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin n) (_ : Fin 1) ↦
    cov[gaussianPostsynapticRate n, fun p ↦ p.1 i;
      neuronalGaussianJointMeasure n mf vf κ μw]

/-- Definitional equation for `gaussianCovYf`. -/
theorem gaussianCovYf_def (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) :
    gaussianCovYf n mf vf κ μw =
      Matrix.of fun (i : Fin n) (_ : Fin 1) ↦
        cov[gaussianPostsynapticRate n, fun p ↦ p.1 i;
          neuronalGaussianJointMeasure n mf vf κ μw] := (rfl)

@[simp]
theorem gaussianCovYf_apply (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) (i : Fin n) (j : Fin 1) :
    gaussianCovYf n mf vf κ μw i j =
      cov[gaussianPostsynapticRate n, fun p ↦ p.1 i;
        neuronalGaussianJointMeasure n mf vf κ μw] := (rfl)

/-- Exact Schur quadratic form `Cov(Y, f)ᵀ Σ_f⁻¹ Cov(Y, f) = mw^2 * vf * ∑_{i,j} κ^|i - j|`
for `0 < vf` and `|κ| < 1`. -/
theorem gaussian_postsynaptic_quadForm_exact (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw : ℝ} (hmw : ∫ w, w ∂μw = mw)
    (hvf : 0 < vf) (hκ : |κ| < 1) :
    ((gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
        gaussianCovYf n mf vf κ μw) 0 0 =
      mw ^ 2 * vf * ∑ i : Fin n, ∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  let onesCol : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hC : gaussianCovYf n mf vf κ μw = mw • (kmsMatrix n vf κ * onesCol) := by
    ext i j
    fin_cases j
    rw [gaussianCovYf_apply, gaussian_postsynaptic_cov_exact n mf vf κ μw hw_mem hmw hvf.le hκ i,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [onesCol, Matrix.of_apply, kmsMatrix_apply, mul_one, ← Finset.mul_sum]
    ring
  have hκ2 : 1 - κ ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hκ]
  have hmul : kmsMatrix n vf κ * (kmsMatrix n vf κ)⁻¹ = 1 := by
    rw [inv_kmsMatrix_eq hvf.ne' hκ2, kmsMatrix_mul_kmsInv hvf.ne' hκ2]
  have hmat : (gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
      gaussianCovYf n mf vf κ μw =
      (mw ^ 2) • (onesColᵀ * kmsMatrix n vf κ * onesCol) := by
    rw [hC, Matrix.transpose_smul, Matrix.transpose_mul, kmsMatrix_transpose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc (onesColᵀ) (kmsMatrix n vf κ),
      Matrix.mul_assoc (onesColᵀ) (kmsMatrix n vf κ * (kmsMatrix n vf κ)⁻¹) _,
      hmul, Matrix.one_mul, ← Matrix.mul_assoc]
    congr 1; ring
  rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [onesCol, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, one_mul, mul_one,
    kmsMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- Weak-correlation expansion of `Cov(Y, f)ᵀ Σ_f⁻¹ Cov(Y, f)` (Eq. (38)). -/
theorem gaussian_postsynaptic_quadForm_expansion {n : ℕ} (hn : 2 ≤ n) (mf vf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvf : 0 < vf) :
    (fun κ : ℝ ↦
        ((gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
            gaussianCovYf n mf vf κ μw) 0 0 -
          mw ^ 2 * vf * ((n : ℝ) + 2 * ((n : ℝ) - 1) * κ)) =O[nhds 0] (fun κ ↦ κ ^ 2) := by
  have hbase := (double_sum_erase_kms_pow_isBigO hn).const_mul_left (mw ^ 2 * vf)
  refine hbase.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with κ hκ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hκ
  rw [gaussian_postsynaptic_quadForm_exact n mf vf κ μw hw_mem hmw hvf hκ]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) =
      (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) =
          1 + ∑ j ∈ Finset.univ.erase i, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, Int.natAbs_zero,
        pow_zero]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsplit]
  ring

/-- Gaussian-model neuronal mutual information `(1 / ln 4) ln (Σ_Y / (Σ_Y - Q))`. -/
def neuronalGaussianMI (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) : ℝ :=
  let varY := Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw]
  let Q := ((gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
    gaussianCovYf n mf vf κ μw) 0 0
  (1 / Real.log 4) * Real.log (varY / (varY - Q))

/-- Definitional equation for `neuronalGaussianMI`. -/
theorem neuronalGaussianMI_def (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) :
    neuronalGaussianMI n mf vf κ μw =
      (1 / Real.log 4) * Real.log
        (Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] /
          (Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] -
            ((gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
              gaussianCovYf n mf vf κ μw) 0 0)) := (rfl)

/-- Exact cancellation of the `κ`-dependent sum in the Schur complement denominator:
`Σ_Y - Cov(Y, f)ᵀ Σ_f⁻¹ Cov(Y, f) = n * (mf^2 + vf) * vw`. -/
theorem gaussian_schur_den_eq (n : ℕ) (mf vf κ : ℝ) (μw : Measure ℝ) [IsProbabilityMeasure μw]
    (hw_mem : MemLp id 2 μw) {mw vw : ℝ} (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (hvf : 0 < vf) (hκ : |κ| < 1) :
    Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] -
        ((gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
          gaussianCovYf n mf vf κ μw) 0 0 =
      (n : ℝ) * (mf ^ 2 + vf) * vw := by
  rw [gaussian_postsynaptic_var_exact n mf vf κ μw hw_mem hmw hvw hvf.le hκ,
    gaussian_postsynaptic_quadForm_exact n mf vf κ μw hw_mem hmw hvf hκ]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) =
      (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) =
          1 + ∑ j ∈ Finset.univ.erase i, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, Int.natAbs_zero,
        pow_zero]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsplit]
  ring

/-- Exact closed form for `neuronalGaussianMI` for all `1 ≤ n`, `0 < vf`, `0 < vw`, `|κ| < 1`. -/
theorem neuronalGaussianMI_eq_exact {n : ℕ} (hn : 1 ≤ n) (mf vf κ : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (hvf : 0 < vf) (hvw_pos : 0 < vw) (hκ : |κ| < 1) :
    neuronalGaussianMI n mf vf κ μw =
      (1 / Real.log 4) * Real.log (1 + (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw) *
        (1 + (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hef2_pos : 0 < mf ^ 2 + vf := by positivity
  rw [neuronalGaussianMI_def, gaussian_schur_den_eq n mf vf κ μw hw_mem hmw hvw hvf hκ,
    gaussian_postsynaptic_var_exact n mf vf κ μw hw_mem hmw hvw hvf.le hκ]
  congr 2
  field_simp [hn_pos.ne', hef2_pos.ne', hvw_pos.ne']
  ring

/-- Weak-correlation expansion of `neuronalGaussianMI` for `2 ≤ n` (finite-`n` form of Eq. (39)). -/
theorem neuronalGaussianMI_expansion {n : ℕ} (hn : 2 ≤ n) (mf vf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (hvf : 0 < vf) (hvw_pos : 0 < vw) :
    let c := (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw)
    (fun κ : ℝ ↦ neuronalGaussianMI n mf vf κ μw -
        (1 / Real.log 4) * (Real.log (1 + c) +
          (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ)) =O[nhds 0] (fun κ ↦ κ ^ 2) := by
  intro c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_nonneg : 0 ≤ c := by positivity
  have h1c_pos : 0 < 1 + c := by linarith
  let S : ℝ → ℝ := fun κ ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    κ ^ Int.natAbs ((i : ℤ) - (j : ℤ))
  let y : ℝ → ℝ := fun κ ↦ (c / (1 + c)) * ((1 / (n : ℝ)) * S κ)
  have hy_lim : Tendsto y (nhds 0) (nhds 0) := by
    have hS_lim : Tendsto S (nhds 0) (nhds 0) := by
      have hsub := double_sum_erase_kms_pow_isBigO hn
      have h0 : Tendsto (fun κ : ℝ ↦ S κ - 2 * ((n : ℝ) - 1) * κ) (nhds 0) (nhds 0) :=
        hsub.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
      have hlin : Tendsto (fun κ : ℝ ↦ 2 * ((n : ℝ) - 1) * κ) (nhds 0) (nhds 0) := by
        simpa using (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).const_mul
          (2 * ((n : ℝ) - 1))
      simpa using h0.add hlin
    simpa [y] using (hS_lim.const_mul (1 / (n : ℝ))).const_mul (c / (1 + c))
  have hy_lin : (fun κ ↦ y κ - (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) =O[nhds 0]
      (fun κ ↦ κ ^ 2) := by
    have hbase := ((double_sum_erase_kms_pow_isBigO hn).const_mul_left
      ((c / (1 + c)) * (1 / (n : ℝ))))
    refine hbase.congr (fun κ ↦ ?_) (fun _ ↦ rfl)
    dsimp only [y, S]
    field_simp [hn_pos.ne', h1c_pos.ne']
  have hy_O : y =O[nhds 0] (fun κ : ℝ ↦ κ) := by
    have hpow : (fun κ : ℝ ↦ κ ^ 2) =O[nhds 0] (fun κ ↦ κ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with κ hκ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hκ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) hκ.le
    have hlin : (fun κ : ℝ ↦ (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) =O[nhds 0]
        (fun κ ↦ κ) := (Asymptotics.isBigO_refl _ _).const_mul_left _
    have heq : y = fun κ ↦ (y κ - (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) +
        (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ := funext fun κ ↦ by ring
    rw [heq]
    exact (hy_lin.trans hpow).add hlin
  have hy2 : (fun κ ↦ (y κ) ^ 2) =O[nhds 0] (fun κ ↦ κ ^ 2) := by
    simpa [sq] using hy_O.mul hy_O
  have hlog : (fun κ ↦ Real.log (1 + y κ) - (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) =O[nhds 0]
      (fun κ ↦ κ ^ 2) := by
    have h1 := (log_one_add_sub_id_isBigO_sq.comp_tendsto hy_lim).trans hy2
    have heq : (fun κ ↦ Real.log (1 + y κ) - (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) =
        fun κ ↦ (Real.log (1 + y κ) - y κ) +
          (y κ - (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) := funext fun κ ↦ by ring
    rw [heq]
    exact h1.add hy_lin
  have hscaled := hlog.const_mul_left (1 / Real.log 4)
  refine hscaled.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with κ hκ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hκ
  rw [neuronalGaussianMI_eq_exact (by omega : 1 ≤ n) mf vf κ μw hw_mem hmw hvw hvf hvw_pos hκ]
  have harg : 1 + c * (1 + (1 / (n : ℝ)) * S κ) = (1 + c) * (1 + y κ) := by
    dsimp only [y, S]; field_simp [h1c_pos.ne']; ring
  have hpos : 0 < 1 + y κ := by
    have hvar_pos : 0 < (n : ℝ) * (mf ^ 2 + vf) * vw *
        (1 + c * (1 + (1 / (n : ℝ)) * S κ)) := by
      have heq_var : (n : ℝ) * (mf ^ 2 + vf) * vw * (1 + c * (1 + (1 / (n : ℝ)) * S κ)) =
          Var[gaussianPostsynapticRate n; neuronalGaussianJointMeasure n mf vf κ μw] := by
        rw [gaussian_postsynaptic_var_exact n mf vf κ μw hw_mem hmw hvw hvf.le hκ]
        dsimp only [c, S]
        field_simp [hn_pos.ne', (by positivity : mf ^ 2 + vf ≠ 0), hvw_pos.ne']
        ring
      rw [heq_var]
      have hschur := gaussian_schur_den_eq n mf vf κ μw hw_mem hmw hvw hvf hκ
      have hQ_nonneg : 0 ≤ ((gaussianCovYf n mf vf κ μw)ᵀ * (kmsMatrix n vf κ)⁻¹ *
          gaussianCovYf n mf vf κ μw) 0 0 := by
        rw [gaussian_postsynaptic_quadForm_exact n mf vf κ μw hw_mem hmw hvf hκ]
        have hpsd := kmsMatrix_posSemidef (n := n) hvf.le hκ
        have hquad := hpsd.dotProduct_mulVec_nonneg (fun _ ↦ 1)
        have hsum_eq : star (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ
            (kmsMatrix n vf κ).mulVec (fun _ ↦ 1) =
            vf * ∑ i : Fin n, ∑ j : Fin n, κ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
          simp [dotProduct, Matrix.mulVec, kmsMatrix_apply, Finset.mul_sum]
        rw [hsum_eq] at hquad
        rw [mul_assoc]
        exact mul_nonneg (sq_nonneg mw) hquad
      have hden_pos : 0 < (n : ℝ) * (mf ^ 2 + vf) * vw := by positivity
      linarith
    have hprod_pos : 0 < (1 + c) * (1 + y κ) := by
      rw [← harg]
      exact pos_of_mul_pos_right hvar_pos (by positivity)
    exact pos_of_mul_pos_right hprod_pos h1c_pos.le
  change (1 / Real.log 4) * (Real.log (1 + y κ) - (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ) =
    (1 / Real.log 4) * Real.log (1 + c * (1 + (1 / (n : ℝ)) * S κ)) -
      (1 / Real.log 4) * (Real.log (1 + c) + (2 * (1 - 1 / (n : ℝ)) * c / (1 + c)) * κ)
  rw [harg, Real.log_mul h1c_pos.ne' hpos.ne']
  ring

/-- Large-`n` limit of the linear `κ`-coefficient in Eq. (39):
`2 * (1 - 1 / n) * c / (1 + c) → 2 * c / (1 + c)` as `n → ∞`. -/
theorem tendsto_gaussian_kappa_coeff_atTop (mf vf mw vw : ℝ) :
    let c := (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw)
    Tendsto (fun n : ℕ ↦ 2 * (1 - 1 / (n : ℝ)) * c / (1 + c))
      Filter.atTop (nhds (2 * c / (1 + c))) := by
  intro c
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simpa only [mul_one] using ((h1.const_mul 2).mul_const c).div_const (1 + c)

/-- Exact Gaussian neuronal MI at `κ = 0` (independent presynaptic firing rates). -/
theorem neuronalGaussianMI_zero_eq {n : ℕ} (hn : 1 ≤ n) (mf vf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (hvf : 0 < vf) (hvw_pos : 0 < vw) :
    neuronalGaussianMI n mf vf 0 μw =
      (1 / Real.log 4) * Real.log (1 + (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw)) := by
  rw [neuronalGaussianMI_eq_exact hn mf vf 0 μw hw_mem hmw hvw hvf hvw_pos (by simp)]
  have hS0 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (0 : ℝ) ^ Int.natAbs ((i : ℤ) - (j : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hpos : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.mpr fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
    exact zero_pow hpos
  rw [hS0, mul_zero, add_zero, mul_one]

/-- Uniform upper bound on uncorrelated Gaussian neuronal MI for all finite variances `vf > 0`:
`MI_g(0) ≤ (1 / ln 4) ln (1 + mw^2 / vw)` (strict whenever `mf ≠ 0` and `mw ≠ 0`). -/
theorem neuronalGaussianMI_zero_le {n : ℕ} (hn : 1 ≤ n) (mf vf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw)
    (hvf : 0 < vf) (hvw_pos : 0 < vw) :
    neuronalGaussianMI n mf vf 0 μw ≤
      (1 / Real.log 4) * Real.log (1 + mw ^ 2 / vw) := by
  rw [neuronalGaussianMI_zero_eq hn mf vf μw hw_mem hmw hvw hvf hvw_pos]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (one_div_pos.mpr hlog4).le
  have hle : vf / (mf ^ 2 + vf) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hrewrite : (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw) =
      (mw ^ 2 / vw) * (vf / (mf ^ 2 + vf)) := by
    field_simp [hvw_pos.ne', (by positivity : mf ^ 2 + vf ≠ 0)]
  rw [hrewrite]
  linarith [mul_le_of_le_one_right (div_nonneg (sq_nonneg mw) hvw_pos.le) hle]

/-- As `vf → ∞`, the uncorrelated Gaussian neuronal MI converges to
`(1 / ln 4) ln (1 + mw^2 / vw)`. -/
theorem tendsto_neuronalGaussianMI_zero_atTop_vf {n : ℕ} (hn : 1 ≤ n) (mf : ℝ) (μw : Measure ℝ)
    [IsProbabilityMeasure μw] (hw_mem : MemLp id 2 μw) {mw vw : ℝ}
    (hmw : ∫ w, w ∂μw = mw) (hvw : Var[id; μw] = vw) (hvw_pos : 0 < vw) :
    Tendsto (fun vf ↦ neuronalGaussianMI n mf vf 0 μw) Filter.atTop
      (nhds ((1 / Real.log 4) * Real.log (1 + mw ^ 2 / vw))) := by
  have hlim_ratio : Tendsto (fun vf : ℝ ↦ 1 + (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw))
      Filter.atTop (nhds (1 + mw ^ 2 / vw)) := by
    have hfrac : Tendsto (fun vf : ℝ ↦ vf / (mf ^ 2 + vf)) Filter.atTop (nhds 1) := by
      have hinv : Tendsto (fun vf : ℝ ↦ mf ^ 2 * vf⁻¹ + 1) Filter.atTop (nhds 1) := by
        simpa using (tendsto_inv_atTop_zero.const_mul (mf ^ 2)).add_const 1
      have hinv' : Tendsto (fun vf : ℝ ↦ (mf ^ 2 * vf⁻¹ + 1)⁻¹) Filter.atTop (nhds 1) := by
        simpa using hinv.inv₀ one_ne_zero
      refine hinv'.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with vf hvf
      field_simp [hvf.ne', (by positivity : mf ^ 2 + vf ≠ 0)]
    have hmul : Tendsto (fun vf : ℝ ↦ 1 + (mw ^ 2 / vw) * (vf / (mf ^ 2 + vf)))
        Filter.atTop (nhds (1 + mw ^ 2 / vw)) := by
      simpa using (hfrac.const_mul (mw ^ 2 / vw)).const_add 1
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with vf hvf
    field_simp [hvw_pos.ne', (by positivity : mf ^ 2 + vf ≠ 0)]
  have hlog : Tendsto (fun vf : ℝ ↦ (1 / Real.log 4) *
        Real.log (1 + (mw ^ 2 * vf) / ((mf ^ 2 + vf) * vw)))
      Filter.atTop (nhds ((1 / Real.log 4) * Real.log (1 + mw ^ 2 / vw))) :=
    ((Real.continuousAt_log (by positivity)).tendsto.comp hlim_ratio).const_mul (1 / Real.log 4)
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with vf hvf
  exact (neuronalGaussianMI_zero_eq hn mf vf μw hw_mem hmw hvw hvf hvw_pos).symm

end GaussianNeuronalModel

end Papers.arxiv_2307_00017

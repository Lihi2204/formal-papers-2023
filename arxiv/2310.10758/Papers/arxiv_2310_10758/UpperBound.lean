module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10758.Algorithm
public import Papers.arxiv_2310_10758.BousquetAux
public import Papers.arxiv_2310_10758.ContractionAux
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.UniformOn
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Affine-Equivariant Bucketed Estimator and Upper Bounds

Formalizes Section 5 (`content/upper_bound.tex`) and `thm:ub_afeq` (`content/intro.tex:30-37`)
for Chen–Cherapanamjeri (`arXiv:2310.10758v1`), including the thresholding operator `ψ_τ`, the
bucketed affine-equivariant estimator (`alg:est_afeq`), disproofs of the literal `log (1 / δ)`
formulations of `lem:conc_afeq` and `thm:ub_afeq`, and sharp repaired theorems under `log (2 / δ)`.

## Main declarations

- **Thresholding operator**: `truncThresh` with `_def`, `_eq_self`, `abs_truncThresh_le`,
  `abs_truncThresh_le_abs`, `truncThresh_lipschitz`, `abs_truncThresh_lipschitz`, `_zero`,
  `_eq_of_gt`, `_eq_of_lt`.
- **Estimator (`alg:est_afeq`)**: `bucketMean`, `estAfeq`, `estAfeq_affineEquiv`, `afeqBuckets`.
- **Concentration (`lem:conc_afeq`)**: `concAfeq_literal_counterexample`, `concAfeq_repaired`.
- **Main upper bound (`thm:ub_afeq`)**: `ubAfeq_literal_counterexample`, `ubAfeq_repaired`.

## Formalization Notes

The literal `d log (1 / δ)` sample-complexity condition in `lem:conc_afeq` and `thm:ub_afeq`
fails as `δ → 1⁻` (disproved by `concAfeq_literal_counterexample` and
`ubAfeq_literal_counterexample`). Replacing `log (1 / δ)` with `log (2 / δ)` repairs both
results (`concAfeq_repaired` and `ubAfeq_repaired`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped RealInnerProductSpace BigOperators ENNReal MatrixOrder

namespace Papers.arxiv_2310_10758

section TruncThresh

/-- Thresholding (clamping) operator `ψ_τ(x) = max (-τ) (min τ x)` (`content/upper_bound.tex`). -/
def truncThresh (τ x : ℝ) : ℝ := max (-τ) (min τ x)

/-- Definitional unfolding lemma for `truncThresh`. -/
theorem truncThresh_def (τ x : ℝ) : truncThresh τ x = max (-τ) (min τ x) := by rfl

/-- Inside `[-τ, τ]`, `truncThresh τ` acts as the identity. -/
theorem truncThresh_eq_self {τ x : ℝ} (hx : |x| ≤ τ) : truncThresh τ x = x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rw [truncThresh_def, min_eq_right hx2, max_eq_right hx1]

/-- For `τ ≥ 0`, `|truncThresh τ x| ≤ τ` everywhere. -/
theorem abs_truncThresh_le {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |truncThresh τ x| ≤ τ := by
  rw [truncThresh_def]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For `τ ≥ 0`, `|truncThresh τ x| ≤ |x|` everywhere. -/
theorem abs_truncThresh_le_abs {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |truncThresh τ x| ≤ |x| := by
  rcases le_total |x| τ with hx | hx
  · rw [truncThresh_eq_self hx]
  · exact (abs_truncThresh_le hτ x).trans hx

/-- `truncThresh τ` is 1-Lipschitz for every threshold `τ`. -/
theorem truncThresh_lipschitz (τ x y : ℝ) : |truncThresh τ x - truncThresh τ y| ≤ |x - y| := by
  rw [truncThresh_def, truncThresh_def]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))

/-- `fun x ↦ |truncThresh τ x|` is 1-Lipschitz for every threshold `τ`. -/
theorem abs_truncThresh_lipschitz (τ x y : ℝ) :
    |(|truncThresh τ x| - |truncThresh τ y|)| ≤ |x - y| :=
  (abs_abs_sub_abs_le_abs_sub _ _).trans (truncThresh_lipschitz τ x y)

/-- For `τ ≥ 0`, `truncThresh τ 0 = 0`. -/
theorem truncThresh_zero {τ : ℝ} (hτ : 0 ≤ τ) : truncThresh τ 0 = 0 :=
  truncThresh_eq_self (by simpa using hτ)

/-- Above `τ` (with `0 ≤ τ`), `truncThresh τ x = τ`. -/
theorem truncThresh_eq_of_gt {τ x : ℝ} (hτ : 0 ≤ τ) (hx : τ < x) : truncThresh τ x = τ := by
  rw [truncThresh_def, min_eq_left hx.le, max_eq_right (by linarith)]

/-- Below `-τ` (with `0 ≤ τ`), `truncThresh τ x = -τ`. -/
theorem truncThresh_eq_of_lt {τ x : ℝ} (hτ : 0 ≤ τ) (hx : x < -τ) : truncThresh τ x = -τ := by
  rw [truncThresh_def, min_eq_right (by linarith), max_eq_left hx.le]

private lemma continuous_truncThresh (τ : ℝ) : Continuous (truncThresh τ) :=
  continuous_const.max (continuous_const.min continuous_id)

end TruncThresh

section EstAfeq

private def bucketIdx (n k : ℕ) (i : Fin k) (m : Fin (n / k)) : Fin n :=
  ⟨i.val * (n / k) + m.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left m.isLt _)
    (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ i.isLt).trans (Nat.mul_div_le n k))⟩

private lemma bucketIdx_injective (n k : ℕ) :
    Function.Injective (Function.uncurry (bucketIdx n k)) := by
  rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ h
  have hval : i₁.val * (n / k) + m₁.val = i₂.val * (n / k) + m₂.val := congrArg Fin.val h
  have h1 : m₁.val < n / k := m₁.isLt; have h2 : m₂.val < n / k := m₂.isLt
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (i₁.val + 1) * (n / k) ≤ i₂.val * (n / k) := Nat.mul_le_mul_right _ hlt; nlinarith
    · have : (i₂.val + 1) * (n / k) ≤ i₁.val * (n / k) := Nat.mul_le_mul_right _ hlt; nlinarith
  have hm : m₁.val = m₂.val := by rw [hi] at hval; omega
  ext <;> assumption

/-- Sample mean of the `i`-th disjoint bucket `{i*b, ..., i*b + b - 1}` of size `b = n / k`
(`alg:est_afeq`, `content/upper_bound.tex:11-12`). -/
noncomputable def bucketMean {d n : ℕ} (k : ℕ) (i : Fin k)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n / k : ℕ) : ℝ)⁻¹ • ∑ m : Fin (n / k), X ⟨i.val * (n / k) + m.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left m.isLt _)
      (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ i.isLt).trans (Nat.mul_div_le n k))⟩

/-- Definitional unfolding lemma for `bucketMean`. -/
theorem bucketMean_def {d n : ℕ} (k : ℕ) (i : Fin k)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    bucketMean k i X = ((n / k : ℕ) : ℝ)⁻¹ • ∑ m : Fin (n / k), X ⟨i.val * (n / k) + m.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left m.isLt _) (by
        rw [← Nat.succ_mul]
        exact (Nat.mul_le_mul_right _ i.isLt).trans (Nat.mul_div_le n k))⟩ := by rfl

private lemma bucketMean_eq_bucketIdx {d n : ℕ} (k : ℕ) (i : Fin k)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    bucketMean k i X = ((n / k : ℕ) : ℝ)⁻¹ • ∑ m : Fin (n / k), X (bucketIdx n k i m) := rfl

/-- Bucketed affine-equivariant estimator (`alg:est_afeq`, `content/upper_bound.tex:5-16`):
returns the high-dimensional median of the `k` disjoint bucket means. -/
noncomputable def estAfeq (d n k : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  highDimMedian (fun i : Fin k ↦ bucketMean k i X)

/-- Definitional unfolding lemma for `estAfeq`. -/
theorem estAfeq_def (d n k : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    estAfeq d n k X = highDimMedian (fun i : Fin k ↦ bucketMean k i X) := by rfl

private lemma bucketMean_affineEquiv {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    bucketMean k i (fun j ↦ e (X j)) = e (bucketMean k i X) := by
  have hb_ne : ((n / k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hkn hk).ne'
  have he_apply : ∀ z : EuclideanSpace ℝ (Fin d), e z = e.linear z + e 0 := fun z ↦ by
    simpa [vadd_eq_add, add_comm] using e.map_vadd 0 z
  rw [bucketMean_eq_bucketIdx, bucketMean_eq_bucketIdx,
    Finset.sum_congr rfl fun m _ ↦ he_apply (X (bucketIdx n k i m)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul, ← map_sum, ← map_smul]
  exact (he_apply _).symm

/-- **Affine equivariance of `estAfeq`**: for `1 ≤ k ≤ n` and every invertible affine
transformation `e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`,
`estAfeq d n k (fun j ↦ e (X j)) = e (estAfeq d n k X)`. -/
theorem estAfeq_affineEquiv {d n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    estAfeq d n k (fun j ↦ e (X j)) = e (estAfeq d n k X) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd.ne'⟩; have : NeZero k := ⟨(lt_of_lt_of_le Nat.zero_lt_one hk).ne'⟩
    simp_rw [estAfeq_def, bucketMean_affineEquiv hk hkn]
    exact highDimMedian_affineEquiv (fun i : Fin k ↦ bucketMean k i X) e

end EstAfeq

section SharedHelpers

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs] using hC x)

private lemma bddAbove_range_of_le {ι : Type*} {f : ι → ℝ} {C : ℝ} (hC : ∀ v, f v ≤ C) :
    BddAbove (Set.range f) :=
  ⟨C, by rintro _ ⟨v, rfl⟩; exact hC v⟩

private lemma covMatrix_eq_integral_mul {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    (r s : Fin d) :
    covMatrix D r s = ∫ x : EuclideanSpace ℝ (Fin d), x r * x s ∂D := by
  have h1 := TauCeti.covarianceBilin_eq_covMatrix D hD_mem (EuclideanSpace.single r 1)
    (EuclideanSpace.single s 1)
  have h2 := covarianceBilin_apply (μ := D) hD_mem (EuclideanSpace.single r 1)
    (EuclideanSpace.single s 1)
  simp only [id_eq, hD_mean, sub_zero] at h2
  have hl : ⟪EuclideanSpace.single r (1 : ℝ),
      (covMatrix D).toEuclideanLin (EuclideanSpace.single s 1)⟫ = covMatrix D r s := by
    simp [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
  rw [← hl, ← h1, h2]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [EuclideanSpace.inner_single_left])

private lemma integral_sub_integral_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - (∫ ω, f ω ∂μ) ^ 2 := by
  let c := ∫ ω, f ω ∂μ
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hf1' : Integrable (fun ω ↦ 2 * c * f ω) μ := by simpa [mul_assoc] using hf1.const_mul (2 * c)
  have heq : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by ext ω; ring
  have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) μ := hf2.sub hf1'
  rw [heq, integral_add hsub_int (integrable_const _), integral_sub hf2 hf1',
    integral_const_mul, integral_const, probReal_univ, one_smul]
  change ∫ ω, f ω ^ 2 ∂μ - 2 * c * c + c ^ 2 = ∫ ω, f ω ^ 2 ∂μ - c ^ 2; ring

private lemma integral_sq_le_sq_of_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  linarith [integral_sub_integral_sq_eq hf,
    integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (f ω - ∫ ω', f ω' ∂μ)]

private lemma integral_inner_sq_of_covMatrix {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    {σ : ℝ} (hD_cov : covMatrix D = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∫ x, ⟪v, x⟫ ^ 2 ∂D = σ ^ 2 := by
  have h1 := TauCeti.covarianceBilin_eq_covMatrix D hD_mem v v
  have h2 := covarianceBilin_apply (μ := D) hD_mem v v
  simp only [id_eq, hD_mean, sub_zero] at h2
  have heq : ∫ x, ⟪v, x⟫ ^ 2 ∂D = covarianceBilin D v v := by
    rw [h2]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hlin : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = (σ ^ 2) • v := by
    ext i; simp [smul_eq_mul]
  rw [heq, h1, hD_cov, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring

private lemma integral_norm_sq_of_covMatrix {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    {σ : ℝ} (hD_cov : covMatrix D = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∫ x, ‖x‖ ^ 2 ∂D = (d : ℝ) * σ ^ 2 := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix D hD_mem 0
  simp only [sub_zero, hD_mean, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, hD_cov, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at h; linarith

private lemma memLp_pi_coord {d b : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hD_mem : MemLp id 2 D) (r : Fin d) (m : Fin b) :
    MemLp (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u m r) 2 (Measure.pi fun _ ↦ D) := by
  have hcl : (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u m r) =
      fun u ↦ innerSL ℝ (EuclideanSpace.single r 1) (u m) :=
    funext fun u ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [hcl]
  exact (innerSL ℝ (EuclideanSpace.single r 1)).comp_memLp'
    (hD_mem.comp_measurePreserving (measurePreserving_eval _ m))

private lemma integral_pi_coord_mul_eq_zero {d b : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    {m m' : Fin b} (hmm : m ≠ m') (r s : Fin d) :
    ∫ u : Fin b → EuclideanSpace ℝ (Fin d), u m r * u m' s ∂(Measure.pi fun _ ↦ D) = 0 := by
  let πb : Measure (Fin b → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ ↦ D)
  have hind₀ : IndepFun (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u m) (fun u ↦ u m') πb :=
    (iIndepFun_pi (μ := fun _ : Fin b ↦ D) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun hmm
  have hind : IndepFun (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u m r)
      (fun u ↦ u m' s) πb :=
    hind₀.comp (PiLp.continuous_apply 2 _ r).measurable (PiLp.continuous_apply 2 _ s).measurable
  have hcoord : ∀ (q : Fin b) (l : Fin d),
      AEStronglyMeasurable (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u q l) πb := fun q l ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) l).measurable.comp
      (measurable_pi_apply q)).aestronglyMeasurable
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind (hcoord m r) (hcoord m' s)]
  have hm0 : ∀ (l : Fin d) (q : Fin b),
      ∫ u : Fin b → EuclideanSpace ℝ (Fin d), u q l ∂πb = 0 := fun l q ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin b ↦ D) q
    have hm_l : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x l) D :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).measurable.aestronglyMeasurable
    have h_eq := (integral_map (μ := πb) hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hm_l)).symm
    rw [hmp.map_eq] at h_eq
    refine h_eq.trans ?_
    have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦ x l) =
        fun x ↦ ⟪EuclideanSpace.single l 1, x⟫ :=
      funext fun x ↦ by simp [EuclideanSpace.inner_single_left]
    have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) D :=
      hD_mem.integrable one_le_two
    rw [hlin, integral_inner hint_id, hD_mean, inner_zero_right]
  simp [hm0]

end SharedHelpers

section Counterexamples

private def rademacherVec (d : ℕ) (ω : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if ω j then 1 else -1

private lemma rademacherVec_norm_sq (d : ℕ) (ω : Fin d → Bool) :
    ‖rademacherVec d ω‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ j : Fin d, (rademacherVec d ω j) ^ 2 = 1 := fun j ↦ by
    cases ω j <;> simp [rademacherVec]
  simp [hcoord]

private lemma rademacherUniform_props (d : ℕ) :
    let Ω : Type := Fin d → Bool
    let P : Measure Ω := uniformOn Set.univ
    let X0 : Ω → EuclideanSpace ℝ (Fin d) := rademacherVec d
    let D : Measure (EuclideanSpace ℝ (Fin d)) := P.map X0
    IsProbabilityMeasure P ∧ Measurable X0 ∧ IsProbabilityMeasure D ∧
      MemLp id 2 D ∧ (∫ x, x ∂D) = 0 ∧ covMatrix D = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro Ω P X0 D
  have hP_prob : IsProbabilityMeasure P := ⟨uniformOn_self Set.finite_univ Set.univ_nonempty⟩
  have hX0_meas : Measurable X0 := measurable_of_finite X0
  have hD_prob : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hX0_meas.aemeasurable).mpr hP_prob
  have hnorm : ∀ ω : Ω, ‖X0 ω‖ = Real.sqrt d := fun ω ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (X0 ω)), rademacherVec_norm_sq d ω]
  have hD_mem : MemLp id 2 D := by
    refine MemLp.of_bound aestronglyMeasurable_id (Real.sqrt d) ?_
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ Real.sqrt d} :=
      (isClosed_Iic.preimage continuous_norm).measurableSet
    rw [ae_iff, show {x : EuclideanSpace ℝ (Fin d) | ¬ ‖id x‖ ≤ Real.sqrt d} =
        {x | ‖x‖ ≤ Real.sqrt d}ᶜ from rfl]
    dsimp [D]
    rw [Measure.map_apply hX0_meas hset.compl]
    have hpre : X0 ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ Real.sqrt d}ᶜ = ∅ := by
      ext ω; simp [hnorm ω]
    rw [hpre, measure_empty]
  have hD_mean : (∫ x, x ∂D) = 0 := by
    dsimp [D]; change ∫ x, id x ∂P.map X0 = 0
    rw [integral_map hX0_meas.aemeasurable aestronglyMeasurable_id,
      TauCeti.Probability.integral_uniformOn_univ]
    simp only [id_eq]
    let inv : Ω → Ω := fun ω j ↦ !(ω j)
    have hinv_sum : ∑ ω : Ω, X0 (inv ω) = ∑ ω : Ω, X0 ω :=
      Fintype.sum_equiv ⟨inv, inv, fun ω ↦ by ext j; simp [inv],
        fun ω ↦ by ext j; simp [inv]⟩ _ _ fun _ ↦ rfl
    have hneg_sum : ∑ ω : Ω, X0 (inv ω) = -∑ ω : Ω, X0 ω := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      ext j; cases h : ω j <;> simp [inv, X0, rademacherVec, h]
    have h0 : (2 : ℝ) • ∑ ω : Ω, X0 ω = 0 := by
      rw [two_smul]; nth_rw 2 [← hinv_sum]; rw [hneg_sum, add_neg_cancel]
    rw [(smul_eq_zero.mp h0).resolve_left (by norm_num), smul_zero]
  have hD_cov : covMatrix D = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [covMatrix_eq_integral_mul hD_mem hD_mean i j]
    dsimp [D]
    have hm_eq :
        AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j) (P.map X0) :=
      ((PiLp.continuous_apply 2 _ i).measurable.mul
        (PiLp.continuous_apply 2 _ j).measurable).aestronglyMeasurable
    rw [integral_map hX0_meas.aemeasurable hm_eq,
      TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ ω : Ω, X0 ω i * X0 ω i = 1 := fun ω ↦ by
        cases h : ω i <;> simp [X0, rademacherVec, h]
      simp [h1]
    · let flip : Ω ≃ Ω := ⟨fun ω a ↦ if a = i then !(ω a) else ω a,
          fun ω a ↦ if a = i then !(ω a) else ω a,
          fun ω ↦ by ext a; by_cases h : a = i <;> simp [h],
          fun ω ↦ by ext a; by_cases h : a = i <;> simp [h]⟩
      have hflip : ∑ ω : Ω, X0 (flip ω) i * X0 (flip ω) j = ∑ ω : Ω, X0 ω i * X0 ω j :=
        Fintype.sum_equiv flip _ _ fun _ ↦ rfl
      have hneg : ∑ ω : Ω, X0 (flip ω) i * X0 (flip ω) j = -∑ ω : Ω, X0 ω i * X0 ω j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        cases h1 : ω i <;> cases h2 : ω j <;> simp [flip, X0, rademacherVec, Ne.symm hij, h1, h2]
      have hsum0 : ∑ ω : Ω, X0 ω i * X0 ω j = 0 := by linarith
      simp [hij, hsum0]
  exact ⟨hP_prob, hX0_meas, hD_prob, hD_mem, hD_mean, hD_cov⟩

private lemma iIndepFun_fin_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Fin 1 → Type*} [∀ i, MeasurableSpace (β i)]
    (Y : ∀ i : Fin 1, Ω → β i) : iIndepFun Y P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S _ _
  by_cases h0 : (0 : Fin 1) ∈ S
  · rw [show S = {0} from by ext i; rw [Subsingleton.elim i 0]; simp [h0]]; simp
  · rw [show S = ∅ from by ext i; rw [Subsingleton.elim i 0]; simp [h0]]; simp

/-- Disproof of the literal `log (1 / δ)` formulation of `lem:conc_afeq`
(`content/upper_bound.tex:27-33`): for every `C > 0`, taking `d = 5`, `k = 1`, `σ = 1`,
`δ = Real.exp (-1 / (C * 5)) ∈ (0, 1)`, and `D = Unif({±1}^5)` satisfies `k ≥ C d log (1 / δ)`,
mean `0`, and covariance `1 • I`, yet `max_{v ∈ S^{d-1}} |ψ_τ(⟪v, Y⟫)| = √5 > 2σ` everywhere,
so the concentration event has probability `0 < 1 - δ`. -/
theorem concAfeq_literal_counterexample :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 0 < d → 0 < k → ∀ (σ δ : ℝ), 0 < σ → 0 < δ → δ < 1 →
        C * (d : ℝ) * Real.log (1 / δ) ≤ (k : ℝ) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
          (Y : Fin k → Ω → EuclideanSpace ℝ (Fin d)),
          (∀ i, Measurable (Y i)) → iIndepFun Y P → (∀ i, P.map (Y i) = D) →
          MemLp id 2 D → (∫ x, x ∂D) = 0 →
          covMatrix D = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) →
          1 - δ ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
            (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh (24 * σ * d) ⟪v, Y i ω⟫| ≤ 2 * σ} := by
  rintro ⟨C, hC, hlem⟩
  let δ : ℝ := Real.exp (-1 / (C * 5)); have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hk_bound : C * ((5 : ℕ) : ℝ) * Real.log (1 / δ) ≤ ((1 : ℕ) : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_exp]; norm_num; field_simp [hC.ne']; norm_num
  obtain ⟨hP_prob, hY0_meas, hD_prob, hD_mem, hD_mean, hD_cov⟩ := rademacherUniform_props 5
  let Y0 := rademacherVec 5
  let Y : Fin 1 → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 5) := fun _ ω ↦ Y0 ω
  have hres := @hlem 5 1 (by norm_num) (by norm_num) 1 δ (by norm_num) hδ0 hδ1 hk_bound
    (Fin 5 → Bool) _ (uniformOn Set.univ) hP_prob _ hD_prob Y (fun _ ↦ hY0_meas)
    (iIndepFun_fin_one Y) (fun _ ↦ rfl) hD_mem hD_mean (by simpa using hD_cov)
  have hempty : {ω : Fin 5 → Bool | ∀ v : EuclideanSpace ℝ (Fin 5), ‖v‖ = 1 →
      ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, |truncThresh (24 * 1 * ((5 : ℕ) : ℝ)) ⟪v, Y i ω⟫| ≤
        2 * 1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    have hnorm : ‖Y0 ω‖ = Real.sqrt 5 := by
      have hsq : ‖Y0 ω‖ ^ 2 = 5 := by simpa using rademacherVec_norm_sq 5 ω
      rw [← Real.sqrt_sq (norm_nonneg (Y0 ω)), hsq]
    have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨(Real.sqrt 5)⁻¹ • Y0 ω, by simp [norm_smul, abs_of_pos hs5, hnorm, hs5.ne'], ?_⟩
    have hinner : ⟪(Real.sqrt 5)⁻¹ • Y0 ω, Y0 ω⟫ = Real.sqrt 5 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, sq, ← mul_assoc,
        inv_mul_cancel₀ hs5.ne', one_mul]
    have hlt : Real.sqrt 5 ≤ 24 * 1 * ((5 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hgt : 2 * 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Y, hinner]
    rwa [truncThresh_eq_self (by rw [abs_of_pos hs5]; exact hlt), abs_of_pos hs5]
  rw [hempty, measureReal_empty] at hres; linarith

private lemma affineEquiv_const_eq {d n : ℕ}
    (μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (heq : ∀ (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) S,
      μ_hat (fun j ↦ e (S j)) = e (μ_hat S))
    (x : EuclideanSpace ℝ (Fin d)) : μ_hat (fun _ ↦ x) = x := by
  let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := (- ·), invFun := (- ·), left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun r z ↦ by simp }
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ -z + (2 : ℝ) • x, invFun := fun z ↦ -z + (2 : ℝ) • x,
      left_inv := fun z ↦ by simp, right_inv := fun z ↦ by simp,
      linear := L, map_vadd' := fun p v ↦ by simp [L, vadd_eq_add]; abel }
  have hex : e x = x := by change -x + (2 : ℝ) • x = x; rw [two_smul]; abel
  have hfix : μ_hat (fun _ ↦ x) = -μ_hat (fun _ ↦ x) + (2 : ℝ) • x := by
    have h := heq e (fun _ ↦ x); rwa [hex] at h
  have h2 : (2 : ℝ) • μ_hat (fun _ ↦ x) = (2 : ℝ) • x := by
    rw [two_smul]; nth_rw 1 [hfix]; abel
  exact smul_right_injective _ (by norm_num) h2

/-- Disproof of the literal `log (1 / δ)` formulation of `thm:ub_afeq`
(`content/intro.tex:30-37`): for every `C₁, C₂ > 0`, taking `d = 1`, `n = 1`, `η = 0`,
`δ = Real.exp (-(1 / 2) * min (1 / C₂) (1 / C₁ ^ 2)) ∈ (0, 1)`, and `D = Unif({±1})`, any
affine-equivariant estimator satisfies `μ̂(fun _ ↦ x) = x`, so its Mahalanobis error is `1`
everywhere while the claimed bound is at most `1 / √2 < 1`. -/
theorem ubAfeq_literal_counterexample :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (δ η : ℝ), 0 < δ → δ < 1 →
        0 ≤ η → η ≤ 1 / (6 * (d : ℝ)) → C₂ * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
          (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
          (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
          S.PosDef → (∀ j, Measurable (X j)) → iIndepFun X P → (∀ j, P.map (X j) = D) →
          MemLp id 2 D → (∫ x, x ∂D) = μ → covMatrix D = S →
          ∃ μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
            (∀ (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) A,
              μ_hat (fun j ↦ e (A j)) = e (μ_hat A)) ∧
            ∀ X_cor : Ω → Fin n → EuclideanSpace ℝ (Fin d),
              (∀ ω, ((Finset.univ.filter fun j ↦ X_cor ω j ≠ X j ω).card : ℝ) ≤
                η * (n : ℝ)) →
              1 - δ ≤ P.real {ω | mahalanobisDist S μ (μ_hat (X_cor ω)) ≤
                C₁ * (Real.sqrt ((d : ℝ) * Real.log (1 / δ) / (n : ℝ)) +
                  Real.sqrt ((d : ℝ) * η))} := by
  rintro ⟨C₁, C₂, hC₁, hC₂, hthm⟩
  let m : ℝ := min (1 / C₂) (1 / C₁ ^ 2)
  have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
  let δ : ℝ := Real.exp (-(1 / 2) * m)
  have hδ0 : 0 < δ := Real.exp_pos _; have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog : Real.log (1 / δ) = (1 / 2) * m := by rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hn_bound : C₂ * ((1 : ℕ) : ℝ) * Real.log (1 / δ) ≤ ((1 : ℕ) : ℝ) := by
    rw [hlog, Nat.cast_one, mul_one]
    calc C₂ * ((1 / 2 : ℝ) * m) ≤ C₂ * ((1 / 2 : ℝ) * (1 / C₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
            hC₂.le
      _ = 1 / 2 := by field_simp [hC₂.ne']
      _ ≤ 1 := by norm_num
  obtain ⟨hP_prob, hX0_meas, hD_prob, hD_mem, hD_mean, hD_cov⟩ := rademacherUniform_props 1
  let X0 := rademacherVec 1
  let X : Fin 1 → (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦ X0 ω
  obtain ⟨μ_hat, heq, hprob⟩ := @hthm 1 1 (by norm_num) (by norm_num) δ 0 hδ0 hδ1 le_rfl
    (by norm_num) hn_bound (Fin 1 → Bool) _ (uniformOn Set.univ) hP_prob _ hD_prob X 0 1
    Matrix.PosDef.one (fun _ ↦ hX0_meas) (iIndepFun_fin_one X) (fun _ ↦ rfl)
    hD_mem hD_mean hD_cov
  have hres := hprob (fun ω j ↦ X j ω) (fun ω ↦ by simp)
  have hconst : ∀ ω, μ_hat (fun j ↦ X j ω) = X0 ω := fun ω ↦ affineEquiv_const_eq μ_hat heq _
  have hrhs_lt : C₁ * (Real.sqrt (((1 : ℕ) : ℝ) * Real.log (1 / δ) / ((1 : ℕ) : ℝ)) +
      Real.sqrt (((1 : ℕ) : ℝ) * 0)) < 1 := by
    rw [Nat.cast_one, hlog, one_mul, div_one, mul_zero, Real.sqrt_zero, add_zero]
    have hm_le : (1 / 2 : ℝ) * m ≤ 1 / (2 * C₁ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (1 / C₂) (1 / C₁ ^ 2))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [show (1 / 2 : ℝ) * (1 / C₁ ^ 2) = 1 / (2 * C₁ ^ 2) by ring]
    have h1 : C₁ * Real.sqrt ((1 / 2 : ℝ) * m) ≤ 1 / Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_le) hC₁.le).trans_eq <| by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hC₁.le]; field_simp [hC₁.ne']
    have h2 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hempty : {ω : Fin 1 → Bool | mahalanobisDist 1 0 (μ_hat (fun j ↦ X j ω)) ≤
      C₁ * (Real.sqrt (((1 : ℕ) : ℝ) * Real.log (1 / δ) / ((1 : ℕ) : ℝ)) +
        Real.sqrt (((1 : ℕ) : ℝ) * 0))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      hconst ω, mahalanobisDist_one, sub_zero]
    have hnorm : ‖X0 ω‖ = 1 := by
      have hsq : ‖X0 ω‖ ^ 2 = 1 := by simpa using rademacherVec_norm_sq 1 ω
      rw [← Real.sqrt_sq (norm_nonneg (X0 ω)), hsq, Real.sqrt_one]
    linarith
  rw [hempty, measureReal_empty] at hres; linarith

end Counterexamples

section ConcAfeqRepaired

private lemma measurePreserving_swapFin {E : Type*} [MeasurableSpace E] (D : Measure E)
    [IsProbabilityMeasure D] (k : ℕ) (ε : Fin k → ℤˣ) :
    let μ₀ : Measure (Fin k → E) := Measure.pi (fun _ ↦ D)
    let swapFin : (Fin k → E) × (Fin k → E) → (Fin k → E) × (Fin k → E) :=
      fun p ↦ (fun i ↦ if ε i = 1 then p.1 i else p.2 i,
        fun i ↦ if ε i = 1 then p.2 i else p.1 i)
    MeasurePreserving swapFin (μ₀.prod μ₀) (μ₀.prod μ₀) := by
  intro μ₀ swapFin
  let π₂ : Measure (Fin k ⊕ Fin k → E) := Measure.pi (fun _ ↦ D)
  let eSum : (Fin k ⊕ Fin k → E) ≃ᵐ (Fin k → E) × (Fin k → E) :=
    { toFun := fun z ↦ (fun i ↦ z (.inl i), fun i ↦ z (.inr i))
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun z ↦ by ext j; cases j <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
        cases j with
        | inl i => exact (measurable_pi_apply i).comp measurable_fst
        | inr i => exact (measurable_pi_apply i).comp measurable_snd }
  have hpi : (μ₀.prod μ₀).map eSum.symm = π₂ := by
    refine (Measure.pi_eq fun r hr ↦ ?_).symm
    rw [Measure.map_apply eSum.symm.measurable (MeasurableSet.univ_pi hr)]
    have hpre : eSum.symm ⁻¹' (Set.univ.pi r) =
        (Set.univ.pi fun i ↦ r (.inl i)) ×ˢ (Set.univ.pi fun i ↦ r (.inr i)) := by
      ext p; simp [eSum, Set.mem_pi, Sum.forall]
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  have hmp_e : MeasurePreserving eSum.symm (μ₀.prod μ₀) π₂ := ⟨eSum.symm.measurable, hpi⟩
  let swapIdx : Fin k ⊕ Fin k → Fin k ⊕ Fin k := fun j ↦ match j with
    | .inl i => if ε i = 1 then .inl i else .inr i
    | .inr i => if ε i = 1 then .inr i else .inl i
  have hinv : ∀ j, swapIdx (swapIdx j) = j := fun j ↦ by
    cases j <;> dsimp [swapIdx] <;> split_ifs <;> simp_all
  let σ : (Fin k ⊕ Fin k) ≃ (Fin k ⊕ Fin k) := ⟨swapIdx, swapIdx, hinv, hinv⟩
  have hpi_apply : ∀ (f : Fin k ⊕ Fin k → E) j,
      MeasurableEquiv.piCongrLeft (fun _ ↦ E) σ f j = f (swapIdx j) := fun f j ↦ by
    nth_rw 1 [← hinv j]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ E) σ f (swapIdx j)
  have hcomp : swapFin = (eSum ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ E) σ ∘ eSum.symm) := by
    ext p i <;>
    · dsimp [Function.comp_apply, eSum, swapFin]
      rw [hpi_apply]; dsimp [swapIdx]; split_ifs <;> rfl
  rw [hcomp]
  exact (hmp_e.symm.comp (measurePreserving_piCongrLeft (fun _ ↦ D) σ)).comp hmp_e

private lemma concAfeq_symm_le {E ι : Type*} [MeasurableSpace E] [Countable ι] [Nonempty ι]
    (k : ℕ) {D : Measure E} [IsProbabilityMeasure D] {g : ι → E → ℝ}
    (hg_meas : ∀ v, Measurable (g v)) {τ : ℝ} (hg_bdd : ∀ v x, |g v x| ≤ τ) :
    let μ₀ : Measure (Fin k → E) := Measure.pi fun _ ↦ D
    let H : (Fin k → E) → ℝ := fun y ↦ ⨆ v : ι, ∑ i : Fin k, (g v (y i) - ∫ z, g v z ∂D)
    let R : (Fin k → ℤˣ) → (Fin k → E) → ℝ :=
      fun ε y ↦ ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * g v (y i)|
    Integrable (fun y ↦ 𝔼 ε : Fin k → ℤˣ, R ε y) μ₀ ∧
      ∫ y, H y ∂μ₀ ≤ 2 * ∫ y, (𝔼 ε : Fin k → ℤˣ, R ε y) ∂μ₀ := by
  intro μ₀ H R
  have hH_meas : Measurable H := Measurable.iSup fun v ↦ Finset.measurable_sum _ fun i _ ↦
    ((hg_meas v).comp (measurable_pi_apply i)).sub measurable_const
  let S_sym : (Fin k → E) × (Fin k → E) → ℝ :=
    fun p ↦ ⨆ v : ι, |∑ i : Fin k, (g v (p.1 i) - g v (p.2 i))|
  have hS_meas : Measurable S_sym := Measurable.iSup fun v ↦
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      ((hg_meas v).comp ((measurable_pi_apply i).comp measurable_fst)).sub
      ((hg_meas v).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hS_pt : ∀ (y y' : Fin k → E) (v : ι),
      |∑ i : Fin k, (g v (y i) - g v (y' i))| ≤ 2 * (k : ℝ) * τ := fun y y' v ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ 2 * τ) fun i _ ↦
      ((abs_sub _ _).trans (add_le_add (hg_bdd v (y i)) (hg_bdd v (y' i)))).trans_eq
        (by ring)).trans_eq (by simp; ring)
  have hS_bdd : ∀ p, |S_sym p| ≤ 2 * (k : ℝ) * τ := fun p ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty ι›
    rw [abs_of_nonneg ((abs_nonneg _).trans (le_ciSup (bddAbove_range_of_le (hS_pt p.1 p.2)) v₀))]
    exact ciSup_le (hS_pt p.1 p.2)
  have hS_int : Integrable S_sym (μ₀.prod μ₀) := integrable_of_abs_le hS_meas hS_bdd
  have hH_le : ∀ y, H y ≤ ∫ y', S_sym (y, y') ∂μ₀ := fun y ↦ ciSup_le fun v ↦ by
    have hi_int : ∀ i : Fin k, Integrable (fun y' ↦ g v (y i) - g v (y' i)) μ₀ := fun i ↦
      integrable_of_abs_le (C := 2 * τ)
        (measurable_const.sub ((hg_meas v).comp (measurable_pi_apply i))) fun y' ↦
          ((abs_sub _ _).trans (add_le_add (hg_bdd v (y i)) (hg_bdd v (y' i)))).trans_eq (by ring)
    have hsum_eq : ∑ i : Fin k, (g v (y i) - ∫ z, g v z ∂D) =
        ∫ y', ∑ i : Fin k, (g v (y i) - g v (y' i)) ∂μ₀ := by
      rw [integral_finsetSum _ fun i _ ↦ hi_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ D) i
      have hm_eq : ∫ y', g v (y' i) ∂μ₀ = ∫ z, g v z ∂D := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hg_meas v).aestronglyMeasurable]
      have hgi : Integrable (fun y'' ↦ g v (y'' i)) μ₀ :=
        integrable_of_abs_le ((hg_meas v).comp (measurable_pi_apply i)) fun y'' ↦ hg_bdd v (y'' i)
      rw [integral_sub (integrable_const _) hgi]; simp [hm_eq]
    have hSy_int : Integrable (fun y' ↦ S_sym (y, y')) μ₀ :=
      integrable_of_abs_le (hS_meas.comp (measurable_const.prodMk measurable_id))
        fun y' ↦ hS_bdd (y, y')
    rw [hsum_eq]; exact integral_mono (integrable_finsetSum _ fun i _ ↦ hi_int i) hSy_int fun y' ↦
      (le_abs_self _).trans (le_ciSup (bddAbove_range_of_le (hS_pt y y')) v)
  have hH_int : Integrable H μ₀ := integrable_of_abs_le hH_meas (C := 2 * (k : ℝ) * τ) fun y ↦ by
    have hpt : ∀ v, |∑ i : Fin k, (g v (y i) - ∫ z, g v z ∂D)| ≤ 2 * (k : ℝ) * τ := fun v ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ 2 * τ) fun i _ ↦ by
          have hg_i : Integrable (g v) D := integrable_of_abs_le (hg_meas v) (hg_bdd v)
          have h2 : |∫ z, g v z ∂D| ≤ τ := abs_le.mpr
            ⟨by simpa using (integral_mono (integrable_const (-τ)) hg_i fun z ↦
                (abs_le.mp (hg_bdd v z)).1),
              by simpa using (integral_mono hg_i (integrable_const τ) fun z ↦
                (abs_le.mp (hg_bdd v z)).2)⟩
          exact ((abs_sub _ _).trans (add_le_add (hg_bdd v (y i)) h2)).trans_eq
            (by ring)).trans_eq (by simp; ring)
    obtain ⟨v₀⟩ := ‹Nonempty ι›
    exact abs_le.mpr ⟨(neg_le.mp ((neg_le_abs _).trans (hpt v₀))).trans
      (le_ciSup (bddAbove_range_of_le fun v ↦ (le_abs_self _).trans (hpt v)) v₀),
      ciSup_le fun v ↦ (le_abs_self _).trans (hpt v)⟩
  have h1 : ∫ y, H y ∂μ₀ ≤ ∫ p, S_sym p ∂(μ₀.prod μ₀) :=
    (integral_mono hH_int hS_int.integral_prod_left hH_le).trans_eq
      (integral_prod S_sym hS_int).symm
  have hR_pt : ∀ (ε : Fin k → ℤˣ) (y : Fin k → E) (v : ι),
      |∑ i : Fin k, ((ε i : ℤ) : ℝ) * g v (y i)| ≤ (k : ℝ) * τ := fun ε y v ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simpa [h] using hg_bdd v (y i)).trans
      (by simp)
  have hR_int : ∀ ε, Integrable (R ε) μ₀ := fun ε ↦ integrable_of_abs_le
    (Measurable.iSup fun v ↦ continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((hg_meas v).comp (measurable_pi_apply i))))
    fun y ↦ by
      rw [abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
      exact ciSup_le (hR_pt ε y)
  have hS_swap_int : ∀ ε : Fin k → ℤˣ, Integrable (fun p : (Fin k → E) × (Fin k → E) ↦
      ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * (g v (p.1 i) - g v (p.2 i))|) (μ₀.prod μ₀) :=
    fun ε ↦ (measurePreserving_swapFin D k ε).integrable_comp_of_integrable hS_int |>.congr
      (ae_of_all _ fun p ↦ iSup_congr fun v ↦ congrArg abs (Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]))
  have hint_E : Integrable (fun y ↦ 𝔼 ε : Fin k → ℤˣ, R ε y) μ₀ := by
    simp only [Finset.expect_univ, NNRat.smul_def]
    exact (integrable_finsetSum _ fun ε _ ↦ hR_int ε).const_mul _
  have hexp_prod : ∀ (F : (Fin k → ℤˣ) → (Fin k → E) × (Fin k → E) → ℝ),
      (∀ ε, Integrable (F ε) (μ₀.prod μ₀)) →
      Integrable (fun p ↦ 𝔼 ε : Fin k → ℤˣ, F ε p) (μ₀.prod μ₀) := fun F hF ↦ by
    simp only [Finset.expect_univ, NNRat.smul_def]
    exact (integrable_finsetSum _ fun ε _ ↦ hF ε).const_mul _
  have h2 : ∫ p, S_sym p ∂(μ₀.prod μ₀) ≤ 2 * ∫ y, (𝔼 ε : Fin k → ℤˣ, R ε y) ∂μ₀ := by
    have hsym_eq : ∀ ε : Fin k → ℤˣ, ∫ p, S_sym p ∂(μ₀.prod μ₀) = ∫ p,
        ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * (g v (p.1 i) - g v (p.2 i))| ∂(μ₀.prod μ₀) :=
      fun ε ↦ by
        have hmp := measurePreserving_swapFin D k ε
        have h_eq := integral_map (μ := μ₀.prod μ₀) hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hS_int.aestronglyMeasurable)
        rw [hmp.map_eq] at h_eq
        refine h_eq.trans (integral_congr_ae (ae_of_all _ fun p ↦ iSup_congr fun v ↦
          congrArg abs (Finset.sum_congr rfl fun i _ ↦ ?_)))
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    have havg : ∫ p, S_sym p ∂(μ₀.prod μ₀) = ∫ p, (𝔼 ε : Fin k → ℤˣ,
        ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * (g v (p.1 i) - g v (p.2 i))|) ∂(μ₀.prod μ₀) := by
      rw [← show (𝔼 ε : Fin k → ℤˣ, ∫ p, S_sym p ∂(μ₀.prod μ₀)) =
          ∫ p, S_sym p ∂(μ₀.prod μ₀) by simp, Finset.expect_congr rfl fun ε _ ↦ hsym_eq ε]
      simp_rw [Finset.expect_univ, NNRat.smul_def]
      rw [← integral_finsetSum _ fun ε _ ↦ hS_swap_int ε, integral_const_mul]
    rw [havg]
    have hint_lhs := hexp_prod (fun ε p ↦
      ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * (g v (p.1 i) - g v (p.2 i))|) hS_swap_int
    have hint_r1 := hexp_prod (fun ε p ↦ R ε p.1) fun ε ↦ (hR_int ε).comp_fst (ν := μ₀)
    have hint_r2 := hexp_prod (fun ε p ↦ R ε p.2) fun ε ↦ (hR_int ε).comp_snd (μ := μ₀)
    have hpt : ∀ p : (Fin k → E) × (Fin k → E),
        (𝔼 ε : Fin k → ℤˣ,
          ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * (g v (p.1 i) - g v (p.2 i))|) ≤
        (𝔼 ε : Fin k → ℤˣ, R ε p.1) + (𝔼 ε : Fin k → ℤˣ, R ε p.2) := fun p ↦ by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun ε _ ↦ ciSup_le fun v ↦ ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      exact (abs_sub _ _).trans (add_le_add
        (le_ciSup (bddAbove_range_of_le (hR_pt ε p.1)) v)
        (le_ciSup (bddAbove_range_of_le (hR_pt ε p.2)) v))
    calc ∫ p, _ ∂(μ₀.prod μ₀)
        ≤ ∫ p, ((𝔼 ε : Fin k → ℤˣ, R ε p.1) + (𝔼 ε : Fin k → ℤˣ, R ε p.2)) ∂(μ₀.prod μ₀) :=
          integral_mono hint_lhs (hint_r1.add hint_r2) hpt
      _ = 2 * ∫ y, (𝔼 ε : Fin k → ℤˣ, R ε y) ∂μ₀ := by
          have hfst := integral_fun_fst (μ := μ₀) (ν := μ₀) (fun y ↦ 𝔼 ε : Fin k → ℤˣ, R ε y)
          have hsnd := integral_fun_snd (μ := μ₀) (ν := μ₀) (fun y ↦ 𝔼 ε : Fin k → ℤˣ, R ε y)
          rw [integral_add hint_r1 hint_r2, hfst, hsnd]; simp [two_mul]
  exact ⟨hint_E, h1.trans h2⟩

private lemma rademacher_norm_integral_le {d k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    (hD_cov : covMatrix D = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (ε : Fin k → ℤˣ) :
    ∫ y : Fin k → EuclideanSpace ℝ (Fin d), ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖
      ∂(Measure.pi fun _ ↦ D) ≤ Real.sqrt ((k : ℝ) * (d : ℝ)) * σ := by
  let μ₀ : Measure (Fin k → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ ↦ D)
  let G : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦
    ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖
  have hG_mem : MemLp G 2 μ₀ :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      (hD_mem.comp_measurePreserving (measurePreserving_eval (fun _ ↦ D) i)).const_smul
        ((ε i : ℤ) : ℝ)).norm
  have hcs := integral_sq_le_sq_of_integral_eq hG_mem
  have hint_r : ∀ i j : Fin k, ∀ r : Fin d,
      Integrable (fun y : Fin k → EuclideanSpace ℝ (Fin d) ↦ y i r * y j r) μ₀ :=
    fun i j r ↦ (memLp_pi_coord hD_mem r i).integrable_mul (memLp_pi_coord hD_mem r j)
  have hint_ij : ∀ i j : Fin k, Integrable (fun y ↦
      (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪y i, y j⟫) μ₀ := fun i j ↦ by
    rw [show (fun y : Fin k → EuclideanSpace ℝ (Fin d) ↦
        (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪y i, y j⟫) = fun y ↦
        (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ∑ r : Fin d, y i r * y j r from
      funext fun y ↦ by rw [PiLp.inner_apply]; simp [mul_comm]]
    exact (integrable_finsetSum _ fun r _ ↦ hint_r i j r).const_mul _
  have hexpand : ∀ y : Fin k → EuclideanSpace ℝ (Fin d), G y ^ 2 = ∑ i : Fin k, ∑ j : Fin k,
      (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪y i, y j⟫ := fun y ↦ by
    dsimp [G]; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hterm : ∀ i j : Fin k, ∫ y, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪y i, y j⟫ ∂μ₀ =
      if i = j then (d : ℝ) * σ ^ 2 else 0 := fun i j ↦ by
    rw [integral_const_mul]
    split_ifs with hij
    · subst hij
      have he1 : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      rw [he1, one_mul]; simp_rw [real_inner_self_eq_norm_sq]
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ D) i
      have hm_sq : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) D :=
        (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
      have h_eq := (integral_map (μ := μ₀) hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hm_sq)).symm
      rw [hmp.map_eq] at h_eq
      exact h_eq.trans (integral_norm_sq_of_covMatrix hD_mem hD_mean hD_cov)
    · have hinner_eq : ∀ y : Fin k → EuclideanSpace ℝ (Fin d),
          ⟪y i, y j⟫ = ∑ r : Fin d, y i r * y j r := fun y ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
      simp_rw [hinner_eq]
      rw [integral_finsetSum _ fun r _ ↦ hint_r i j r, Finset.sum_eq_zero fun r _ ↦
        integral_pi_coord_mul_eq_zero hD_mem hD_mean hij r r, mul_zero]
  have hsq_eq : ∫ y, G y ^ 2 ∂μ₀ = (k : ℝ) * ((d : ℝ) * σ ^ 2) := by
    simp_rw [hexpand]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, hterm]; simp
  rw [hsq_eq] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _),
    show (k : ℝ) * ((d : ℝ) * σ ^ 2) = ((k : ℝ) * (d : ℝ)) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le] at hsqrt

private lemma concAfeq_expect_bound {d k : ℕ} (hd : 0 < d) (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {Y : Fin k → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i, Measurable (Y i)) (h_indep : iIndepFun Y P) (hiid : ∀ i, P.map (Y i) = D)
    (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    (hD_cov : covMatrix D = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    {ι : Type*} [Countable ι] [Nonempty ι] (u : ι → EuclideanSpace ℝ (Fin d))
    (hu : ∀ v, ‖u v‖ = 1) :
    let τ : ℝ := 24 * σ * (d : ℝ)
    let f : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun v x ↦
      τ⁻¹ * (|truncThresh τ ⟪u v, x⟫| - ∫ y, |truncThresh τ ⟪u v, y⟫| ∂D)
    ∫ ω, (⨆ v : ι, ∑ i : Fin k, f v (Y i ω)) ∂P ≤ (1 / 6 : ℝ) * Real.sqrt ((k : ℝ) / (d : ℝ)) := by
  intro τ f
  have hτ : 0 < τ := by positivity
  let g : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun v x ↦ |truncThresh τ ⟪u v, x⟫|
  have hg_meas : ∀ v, Measurable (g v) := fun v ↦
    ((continuous_truncThresh τ).comp (continuous_const.inner continuous_id)).abs.measurable
  have hg_bdd : ∀ v x, |g v x| ≤ τ := fun v x ↦ by rw [abs_abs]; exact abs_truncThresh_le hτ.le _
  let μ₀ : Measure (Fin k → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ ↦ D)
  have hmap_pi : P.map (fun ω i ↦ Y i ω) = μ₀ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hY i).aemeasurable)] at h_indep
    simp_rw [hiid] at h_indep; exact h_indep
  let H : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun y ↦ ⨆ v : ι, ∑ i : Fin k, (g v (y i) - ∫ z, g v z ∂D)
  have hH_meas : Measurable H := Measurable.iSup fun v ↦ Finset.measurable_sum _ fun i _ ↦
    ((hg_meas v).comp (measurable_pi_apply i)).sub measurable_const
  have hZ_eq : ∫ ω, (⨆ v : ι, ∑ i : Fin k, f v (Y i ω)) ∂P = τ⁻¹ * ∫ y, H y ∂μ₀ := by
    have hpull : ∀ y : Fin k → EuclideanSpace ℝ (Fin d),
        (⨆ v : ι, ∑ i : Fin k, f v (y i)) = τ⁻¹ * H y := fun y ↦ by
      simp_rw [show ∀ v, ∑ i : Fin k, f v (y i) =
        τ⁻¹ * ∑ i : Fin k, (g v (y i) - ∫ z, g v z ∂D) from
        fun v ↦ by simp only [f, g, Finset.mul_sum]]
      rw [Real.mul_iSup_of_nonneg (inv_nonneg.mpr hτ.le)]
    simp_rw [hpull, integral_const_mul]
    rw [← hmap_pi, integral_map (aemeasurable_pi_iff.mpr fun i ↦ (hY i).aemeasurable)
      hH_meas.aestronglyMeasurable]
  obtain ⟨hint_E, hsymm⟩ := concAfeq_symm_le (D := D) k hg_meas hg_bdd
  let R : (Fin k → ℤˣ) → (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun ε y ↦ ⨆ v : ι, |∑ i : Fin k, ((ε i : ℤ) : ℝ) * g v (y i)|
  change Integrable (fun y ↦ 𝔼 ε : Fin k → ℤˣ, R ε y) μ₀ at hint_E
  have hpt_contr : ∀ y : Fin k → EuclideanSpace ℝ (Fin d),
      𝔼 ε : Fin k → ℤˣ, R ε y ≤ 2 * 𝔼 ε : Fin k → ℤˣ, ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖ :=
    fun y ↦ by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ ‖y i‖
      have hxbdd : ∃ M₀, ∀ i (v : ι), |⟪u v, y i⟫| ≤ M₀ := ⟨M, fun i v ↦
        (abs_real_inner_le_norm (u v) (y i)).trans
          (by rw [hu v, one_mul]; exact Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_univ i))⟩
      refine (ledoux_talagrand_abs_expect hxbdd (φ := fun _ t ↦ |truncThresh τ t|)
        (fun _ a b ↦ abs_truncThresh_lipschitz τ a b)
        (fun _ ↦ by simp [truncThresh_zero hτ.le])).trans
        (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun ε _ ↦ ciSup_le fun v ↦ ?_)
          (by positivity))
      rw [show ∑ i : Fin k, ((ε i : ℤ) : ℝ) * ⟪u v, y i⟫ =
        ⟪u v, ∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i⟫ by simp_rw [← real_inner_smul_right, inner_sum]]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hu v, one_mul])
  have hint_norm : ∀ ε : Fin k → ℤˣ, Integrable (fun y : Fin k → EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖) μ₀ := fun ε ↦
    (integrable_finsetSum Finset.univ fun i _ ↦ (Integrable.smul ((ε i : ℤ) : ℝ)
      ((hD_mem.comp_measurePreserving (measurePreserving_eval (fun _ ↦ D) i)).integrable
        one_le_two) : Integrable (fun y : Fin k → EuclideanSpace ℝ (Fin d) ↦
          ((ε i : ℤ) : ℝ) • y i) μ₀)).norm
  have hint_rhs : Integrable (fun y ↦ 2 * 𝔼 ε : Fin k → ℤˣ,
      ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖) μ₀ := by
    simp only [Finset.expect_univ, NNRat.smul_def]
    exact ((integrable_finsetSum Finset.univ fun ε _ ↦ hint_norm ε).const_mul _).const_mul _
  have hstep : ∫ y, (𝔼 ε : Fin k → ℤˣ, R ε y) ∂μ₀ ≤ 2 * ((Fintype.card (Fin k → ℤˣ) : ℝ)⁻¹ *
      ∑ ε : Fin k → ℤˣ, ∫ y, ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖ ∂μ₀) := by
    refine (integral_mono hint_E hint_rhs hpt_contr).trans_eq ?_
    simp_rw [Finset.expect_univ, NNRat.smul_def, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun ε _ ↦ hint_norm ε]
    simp only [NNRat.cast_inv, NNRat.cast_natCast]
  have hsum_le : ∑ ε : Fin k → ℤˣ, ∫ y, ‖∑ i : Fin k, ((ε i : ℤ) : ℝ) • y i‖ ∂μ₀ ≤
      (Fintype.card (Fin k → ℤˣ) : ℝ) * (Real.sqrt ((k : ℝ) * (d : ℝ)) * σ) :=
    (Finset.sum_le_sum fun ε _ ↦
      rademacher_norm_integral_le hσ hD_mem hD_mean hD_cov ε).trans_eq (by simp)
  have hcard : (0 : ℝ) < Fintype.card (Fin k → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  have h3 : ∫ y, (𝔼 ε : Fin k → ℤˣ, R ε y) ∂μ₀ ≤ 2 * Real.sqrt ((k : ℝ) * (d : ℝ)) * σ :=
    hstep.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by norm_num) |>.trans_eq
      (by field_simp [hcard.ne']))
  rw [hZ_eq]
  have hcomb : τ⁻¹ * ∫ y, H y ∂μ₀ ≤ τ⁻¹ * (4 * Real.sqrt ((k : ℝ) * (d : ℝ)) * σ) :=
    mul_le_mul_of_nonneg_left (by linarith [hsymm, h3]) (inv_nonneg.mpr hτ.le)
  refine hcomb.trans_eq ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  dsimp [τ]; rw [Real.sqrt_div hk_pos.le, Real.sqrt_mul hk_pos.le]
  field_simp [hσ.ne', hd_pos.ne']; rw [Real.sq_sqrt hd_pos.le]; ring

/-- **Sharp repaired `lem:conc_afeq`** (`content/upper_bound.tex:27-67`, Erratum 1a):
with `k ≥ 300 d log (2 / δ)` and i.i.d. vectors `Y_1, ..., Y_k` of mean `0` and covariance `σ^2 I`,
for `τ = 24 σ d`, `max_{v ∈ S^{d-1}} k⁻¹ ∑ i |ψ_τ(⟪v, Y_i⟫)| ≤ 2 σ` holds with probability at
least `1 - δ`. -/
theorem concAfeq_repaired {d k : ℕ} (hd : 0 < d) {σ δ : ℝ} (hσ : 0 ≤ σ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 300 * (d : ℝ) * Real.log (2 / δ) ≤ (k : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure (EuclideanSpace ℝ (Fin d))}
    {Y : Fin k → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i, Measurable (Y i)) (h_indep : iIndepFun Y P) (hiid : ∀ i, P.map (Y i) = D)
    (hD_mem : MemLp id 2 D) (hD_mean : (∫ x, x ∂D) = 0)
    (hD_cov : covMatrix D = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    1 - δ ≤ P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh (24 * σ * d) ⟪v, Y i ω⟫| ≤ 2 * σ} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : 0.6931471803 < Real.log (2 / δ) := lt_of_lt_of_le Real.log_two_gt_d9
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).mpr (by linarith)))
  have hk_64 : 64 * (d : ℝ) ≤ (k : ℝ) := by nlinarith
  have hk_rpos : (0 : ℝ) < k := by nlinarith
  have hk_pos : 0 < k := by exact_mod_cast hk_rpos
  have hD_prob : IsProbabilityMeasure D := by
    rw [← hiid ⟨0, hk_pos⟩]
    exact (Measure.isProbabilityMeasure_map_iff (hY _).aemeasurable).mpr ‹_›
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hnorm_sq : ∫ x, ‖x‖ ^ 2 ∂D = 0 := by
      simpa using integral_norm_sq_of_covMatrix hD_mem hD_mean hD_cov
    have hD_ae : ∀ᵐ x ∂D, x = 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hD_mem.norm.integrable_sq).mp hnorm_sq
      filter_upwards [hae] with x hx; simpa using hx
    have hY_ae : ∀ᵐ ω ∂P, ∀ i : Fin k, Y i ω = 0 :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (hY i).aemeasurable (hiid i ▸ hD_ae)
    have hsub : {ω | ∀ i : Fin k, Y i ω = 0} ⊆
        {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
          (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh (24 * 0 * d) ⟪v, Y i ω⟫| ≤ 2 * 0} := by
      intro ω (hω : ∀ i, Y i ω = 0) v _; simp [hω, truncThresh_zero le_rfl]
    have h1 : P.real {ω | ∀ i : Fin k, Y i ω = 0} = 1 := by
      rw [← probReal_univ (μ := P)]
      exact measureReal_congr (by filter_upwards [hY_ae] with ω hω; simp [hω])
    exact (by linarith : 1 - δ ≤ 1).trans (h1.symm.trans_le (measureReal_mono hsub))
  · let τ : ℝ := 24 * σ * (d : ℝ)
    have hτ : 0 < τ := by positivity
    obtain ⟨S₀, hS₀_count, hS₀_dense⟩ :=
      TopologicalSpace.exists_countable_dense (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hS₀_ne : S₀.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h
      have hcl := hS₀_dense.closure_eq; rw [closure_empty] at hcl
      let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [PiLp.norm_single]⟩
      exact (hcl ▸ Set.mem_univ v₀ : v₀ ∈ (∅ : Set _))
    let ι := ↥S₀
    have : Countable ι := hS₀_count.to_subtype; have : Nonempty ι := hS₀_ne.to_subtype
    let u : ι → EuclideanSpace ℝ (Fin d) := fun v ↦ v.1.1
    have hu : ∀ v : ι, ‖u v‖ = 1 := fun v ↦ mem_sphere_zero_iff_norm.mp v.1.2
    let g : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun v x ↦ |truncThresh τ ⟪u v, x⟫|
    have hg_meas : ∀ v, Measurable (g v) := fun v ↦
      ((continuous_truncThresh τ).comp (continuous_const.inner continuous_id)).abs.measurable
    have hg_bdd : ∀ v x, |g v x| ≤ τ := fun v x ↦ by rw [abs_abs]; exact abs_truncThresh_le hτ.le _
    have hg_mem : ∀ v, MemLp (g v) 2 D := fun v ↦ MemLp.of_bound
      (hg_meas v).aestronglyMeasurable τ (ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd v y)
    let m_exp : ι → ℝ := fun v ↦ ∫ y, g v y ∂D
    have hsq_le : ∀ v, ∫ y, g v y ^ 2 ∂D ≤ σ ^ 2 := fun v ↦ by
      have hint2 : Integrable (fun y ↦ ⟪u v, y⟫ ^ 2) D := by
        change Integrable (fun y ↦ (innerSL ℝ (u v) y) ^ 2) D
        exact ((innerSL ℝ (u v)).comp_memLp' hD_mem).integrable_sq
      refine (integral_mono (hg_mem v).integrable_sq hint2 fun y ↦ ?_).trans_eq
        (integral_inner_sq_of_covMatrix hD_mem hD_mean hD_cov (hu v))
      dsimp [g]; rw [sq_abs]; exact sq_le_sq.mpr (abs_truncThresh_le_abs hτ.le _)
    have hm_bound : ∀ v, 0 ≤ m_exp v ∧ m_exp v ≤ σ := fun v ↦ by
      refine ⟨integral_nonneg fun _ ↦ abs_nonneg _, ?_⟩
      have hsqrt :=
        Real.sqrt_le_sqrt ((integral_sq_le_sq_of_integral_eq (hg_mem v)).trans (hsq_le v))
      rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _), Real.sqrt_sq hσ_pos.le] at hsqrt
    let f : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun v x ↦ τ⁻¹ * (g v x - m_exp v)
    have hf_meas : ∀ v, Measurable (f v) := fun v ↦ ((hg_meas v).sub measurable_const).const_mul τ⁻¹
    have hf_bdd : ∀ v x, |f v x| ≤ 1 := fun v x ↦ by
      dsimp [f]; rw [abs_mul, abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ, mul_one, abs_le]
      have h1 : 0 ≤ g v x := abs_nonneg _; have h3 : 0 ≤ m_exp v := (hm_bound v).1
      have h2 : g v x ≤ τ := (le_abs_self _).trans (hg_bdd v x)
      have h4 : m_exp v ≤ τ := (hm_bound v).2.trans (by dsimp [τ]; nlinarith)
      constructor <;> linarith
    have hf_mean : ∀ v, ∫ x, f v x ∂D = 0 := fun v ↦ by
      simp [f, integral_const_mul,
        integral_sub (integrable_of_abs_le (hg_meas v) (hg_bdd v)) (integrable_const _), m_exp]
    have hf_mem : ∀ v, MemLp (f v) 2 D := fun v ↦ MemLp.of_bound
      (hf_meas v).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hf_bdd v x)
    have hpt : ∀ v : ι, ∫ x, (f v x) ^ 2 ∂D ≤ σ ^ 2 / τ ^ 2 := fun v ↦ by
      have hvar_le : ∫ x, (g v x - m_exp v) ^ 2 ∂D ≤ ∫ x, g v x ^ 2 ∂D := by
        linarith [integral_sub_integral_sq_eq (hg_mem v), sq_nonneg (m_exp v)]
      rw [show (fun x ↦ (f v x) ^ 2) = fun x ↦ τ⁻¹ ^ 2 * (g v x - m_exp v) ^ 2 from
          funext fun x ↦ by dsimp [f]; ring, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hvar_le.trans (hsq_le v)) (sq_nonneg _)).trans_eq (by ring)
    have hbousq := bousquet_tail_le_of_iid hY h_indep hiid hf_meas hf_mem
      ⟨σ ^ 2 / τ ^ 2, by rintro _ ⟨v, rfl⟩; exact hpt v⟩
      (fun v x ↦ (abs_le.mp (hf_bdd v x)).2) hf_mean
    let Z : Ω → ℝ := fun ω ↦ ⨆ v : ι, ∑ i : Fin k, f v (Y i ω)
    let σsq : ℝ := (k : ℝ) * ⨆ v : ι, ∫ x, (f v x) ^ 2 ∂D
    let ν : ℝ := 2 * ∫ ω, Z ω ∂P + σsq
    have hEZ_le : ∫ ω, Z ω ∂P ≤ (1 / 6 : ℝ) * Real.sqrt ((k : ℝ) / (d : ℝ)) :=
      concAfeq_expect_bound hd hk_pos hσ_pos hY h_indep hiid hD_mem hD_mean hD_cov u hu
    have hσsq_le : σsq ≤ (k : ℝ) / (576 * (d : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left (ciSup_le hpt) hk_rpos.le).trans_eq <| by
        dsimp [τ]; field_simp [hσ_pos.ne', hd_pos.ne']; ring
    let t : ℝ := (k : ℝ) / (48 * (d : ℝ))
    have htail := hbousq.2.2.1 t (by positivity)
    have hsqrt_kd : Real.sqrt ((k : ℝ) / (d : ℝ)) ≤ (k : ℝ) / (8 * (d : ℝ)) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [div_pow, div_le_div_iff₀ hd_pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hk_64 (mul_nonneg hk_rpos.le hd_pos.le)]
    have h576 : (k : ℝ) / (576 * (d : ℝ) ^ 2) ≤ (1 / 576 : ℝ) * ((k : ℝ) / (d : ℝ)) := by
      rw [show (k : ℝ) / (576 * (d : ℝ) ^ 2) = (1 / 576 : ℝ) * ((k : ℝ) / (d : ℝ)) / d by ring]
      exact div_le_self (by positivity) hd1
    have hν_le : ν ≤ (25 / 576 : ℝ) * ((k : ℝ) / (d : ℝ)) := by
      have hEz : (1 / 6 : ℝ) * Real.sqrt ((k : ℝ) / (d : ℝ)) ≤ (1 / 48 : ℝ) * ((k : ℝ) / (d : ℝ)) :=
        (mul_le_mul_of_nonneg_left hsqrt_kd (by norm_num)).trans_eq (by ring)
      dsimp [ν]; linarith [hEZ_le, hσsq_le, h576]
    have hden_le : 2 * (ν + t / 3) ≤ (29 / 288 : ℝ) * ((k : ℝ) / (d : ℝ)) := by
      have ht_eq : t = (1 / 48 : ℝ) * ((k : ℝ) / (d : ℝ)) := by dsimp [t]; ring
      rw [ht_eq]; linarith
    have hν_nn : 0 ≤ ν := by
      obtain ⟨v₀⟩ := ‹Nonempty ι›
      have hZ_pt : ∀ ω v, |∑ i : Fin k, f v (Y i ω)| ≤ (k : ℝ) := fun ω v ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hf_bdd v (Y i ω)).trans (by simp))
      have hf_i : ∀ i, Integrable (fun ω ↦ f v₀ (Y i ω)) P := fun i ↦
        integrable_of_abs_le ((hf_meas v₀).comp (hY i)) fun ω ↦ hf_bdd v₀ (Y i ω)
      have h0 : ∫ ω, ∑ i, f v₀ (Y i ω) ∂P = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ hf_i i, Finset.sum_eq_zero fun i _ ↦ ?_]
        rw [← integral_map (hY i).aemeasurable (hf_meas v₀).aestronglyMeasurable,
          hiid i, hf_mean v₀]
      have hZ_int : Integrable Z P := integrable_of_abs_le
        (Measurable.iSup fun v ↦ Finset.measurable_sum _ fun i _ ↦ (hf_meas v).comp (hY i))
        fun ω ↦ abs_le.mpr ⟨(neg_le.mp ((neg_le_abs _).trans (hZ_pt ω v₀))).trans
          (le_ciSup (bddAbove_range_of_le fun v ↦ (le_abs_self _).trans (hZ_pt ω v)) v₀),
          ciSup_le fun v ↦ (le_abs_self _).trans (hZ_pt ω v)⟩
      have hEZ_nn : 0 ≤ ∫ ω, Z ω ∂P := h0 ▸ integral_mono (integrable_finsetSum _ fun i _ ↦ hf_i i)
        hZ_int fun ω ↦ le_ciSup (bddAbove_range_of_le fun v ↦ (le_abs_self _).trans (hZ_pt ω v)) v₀
      have hσsq_nn : 0 ≤ σsq :=
        mul_nonneg hk_rpos.le (Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      exact add_nonneg (mul_nonneg (by norm_num) hEZ_nn) hσsq_nn
    have hexp_le : Real.exp (-(t ^ 2 / (2 * (ν + t / 3)))) ≤ δ := by
      refine (Real.exp_le_exp.mpr (neg_le_neg (a := Real.log (2 / δ)) ?_)).trans ?_
      · have hden_pos : 0 < 2 * (ν + t / 3) := by linarith [hν_nn, show (0 : ℝ) < t by positivity]
        have h1 : Real.log (2 / δ) ≤ ((k : ℝ) / (d : ℝ)) / 300 := by
          rw [le_div_iff₀ (by norm_num), le_div_iff₀ hd_pos]; linarith
        have h2 : ((k : ℝ) / (d : ℝ)) / 300 ≤ t ^ 2 / ((29 / 288 : ℝ) * ((k : ℝ) / (d : ℝ))) := by
          have heq : t ^ 2 / ((29 / 288 : ℝ) * ((k : ℝ) / (d : ℝ))) = ((k : ℝ) / (d : ℝ)) / 232 :=
            by dsimp [t]; field_simp [hd_pos.ne', hk_rpos.ne']; ring
          rw [heq]; linarith [show 0 ≤ (k : ℝ) / (d : ℝ) by positivity]
        exact h1.trans (h2.trans (div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le))
      · rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        exact div_le_self hδ0.le (by norm_num)
    let G : Set Ω := {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh τ ⟪v, Y i ω⟫| ≤ 2 * σ}
    let G_dense : Set Ω := {ω | ∀ v : ι,
      (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh τ ⟪u v, Y i ω⟫| ≤ 2 * σ}
    have hG_eq : G = G_dense := by
      refine Set.Subset.antisymm (fun ω hω v ↦ hω (u v) (hu v)) fun ω hω v hv ↦ ?_
      let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun w ↦
        (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh τ ⟪(w : EuclideanSpace ℝ (Fin d)), Y i ω⟫|
      have hF_cont : Continuous F := continuous_const.mul <| continuous_finsetSum _ fun i _ ↦
        ((continuous_truncThresh τ).comp (continuous_subtype_val.inner continuous_const)).abs
      have huniv :
          {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | F w ≤ 2 * σ} = Set.univ := by
        have hcl : IsClosed {w | F w ≤ 2 * σ} := isClosed_Iic.preimage hF_cont
        rw [← hcl.closure_eq]
        exact Set.Subset.antisymm (Set.subset_univ _)
          (hS₀_dense.closure_eq ▸ closure_mono fun w hw ↦ hω ⟨w, hw⟩)
      exact (huniv.symm ▸ Set.mem_univ _ :
        (⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ : Metric.sphere _ 1) ∈ {w | F w ≤ 2 * σ})
    have hG_meas : MeasurableSet G := by
      rw [hG_eq, show G_dense = ⋂ v : ι,
        {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, |truncThresh τ ⟪u v, Y i ω⟫| ≤ 2 * σ} by ext; simp [G_dense]]
      exact MeasurableSet.iInter fun v ↦ measurableSet_le
        ((Finset.measurable_sum _ fun i _ ↦ (hg_meas v).comp (hY i)).const_mul _) measurable_const
    have hcompl_sub : Gᶜ ⊆ {ω | ∫ ω', Z ω' ∂P + t ≤ Z ω} := by
      intro ω hω; by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      apply hω; rw [hG_eq]; intro v
      have hbdd : BddAbove (Set.range fun w : ι ↦ ∑ i : Fin k, f w (Y i ω)) :=
        bddAbove_range_of_le (C := (k : ℝ)) fun w ↦ (le_abs_self _).trans <|
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ ↦ hf_bdd w (Y i ω)).trans (by simp))
      have hscale : (k : ℝ)⁻¹ * ∑ i : Fin k, (g v (Y i ω) - m_exp v) ≤
          (τ / (k : ℝ)) * (∫ ω', Z ω' ∂P + t) := by
        refine (mul_le_mul_of_nonneg_left ((le_ciSup hbdd v).trans hlt.le)
          (div_nonneg hτ.le hk_rpos.le)).trans_eq' ?_
        dsimp [f]; rw [← Finset.mul_sum]; field_simp [hτ.ne']
      have hsum_m : (k : ℝ)⁻¹ * ∑ i : Fin k, (g v (Y i ω) - m_exp v) =
          (k : ℝ)⁻¹ * ∑ i : Fin k, g v (Y i ω) - m_exp v := by
        simp [Finset.sum_sub_distrib, mul_sub, hk_rpos.ne']
      have h1 : (τ / (k : ℝ)) * ∫ ω', Z ω' ∂P ≤ (1 / 2 : ℝ) * σ := by
        have hEz := mul_le_mul_of_nonneg_left hEZ_le (div_nonneg hτ.le hk_rpos.le)
        have hsqrt_le : Real.sqrt ((d : ℝ) / (k : ℝ)) ≤ 1 / 8 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hk_rpos).mpr (by linarith)⟩
        have hkd_eq : (τ / (k : ℝ)) * ((1 / 6 : ℝ) * Real.sqrt ((k : ℝ) / (d : ℝ))) =
            4 * σ * Real.sqrt ((d : ℝ) / (k : ℝ)) := by
          dsimp [τ]; rw [Real.sqrt_div hk_rpos.le, Real.sqrt_div hd_pos.le]
          field_simp [hd_pos.ne', hk_rpos.ne']
          rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hk_rpos.le]; ring
        rw [hkd_eq] at hEz
        exact hEz.trans ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by ring))
      have h2 : (τ / (k : ℝ)) * t = (1 / 2 : ℝ) * σ := by
        dsimp [τ, t]; field_simp [hd_pos.ne', hk_rpos.ne']; ring
      rw [hsum_m, mul_add, h2] at hscale; linarith [(hm_bound v).2, h1]
    have hcompl_le : P.real Gᶜ ≤ δ := (measureReal_mono hcompl_sub).trans (htail.trans hexp_le)
    rw [probReal_compl_eq_one_sub hG_meas] at hcompl_le; linarith

end ConcAfeqRepaired

section UbAfeqRepaired

/-- Bucket count `k` for `alg:est_afeq` (`content/upper_bound.tex:10`,
`content/glossary_arxiv.tex:5`): `max ⌈6 η d n⌉₊ ⌈300 d log (2 / δ)⌉₊`. -/
noncomputable def afeqBuckets (d n : ℕ) (δ η : ℝ) : ℕ :=
  max (Nat.ceil (6 * η * (d : ℝ) * (n : ℝ))) (Nat.ceil (300 * (d : ℝ) * Real.log (2 / δ)))

/-- Definitional unfolding lemma for `afeqBuckets`. -/
theorem afeqBuckets_def (d n : ℕ) (δ η : ℝ) :
    afeqBuckets d n δ η =
      max (Nat.ceil (6 * η * (d : ℝ) * (n : ℝ)))
        (Nat.ceil (300 * (d : ℝ) * Real.log (2 / δ))) := by rfl

private lemma afeqBuckets_props {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (6 * (d : ℝ)))
    (hn_bound : 300 * (d : ℝ) * Real.log (2 / δ) ≤ (n : ℝ)) :
    let k := afeqBuckets d n δ η
    1 ≤ k ∧ k ≤ n ∧ 6 * η * (d : ℝ) * (n : ℝ) ≤ (k : ℝ) ∧
      300 * (d : ℝ) * Real.log (2 / δ) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 12 * η * (d : ℝ) * (n : ℝ) + 600 * (d : ℝ) * Real.log (2 / δ) := by
  intro k
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : 0.6931471803 < Real.log (2 / δ) := lt_of_lt_of_le Real.log_two_gt_d9
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).mpr (by linarith)))
  have hc_ge_one : 1 ≤ 300 * (d : ℝ) * Real.log (2 / δ) := by nlinarith
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_cast (α := ℝ).mp <|
    hc_ge_one.trans (Nat.le_ceil _)) (le_max_right _ _)
  have hk_eta_le : Nat.ceil (6 * η * (d : ℝ) * (n : ℝ)) ≤ n := Nat.ceil_le.mpr <| by
    have h6 : 6 * η * (d : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hη1 (by positivity : 0 ≤ 6 * (d : ℝ))
      field_simp [hd_pos.ne'] at this; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hk_up : (k : ℝ) ≤ 12 * η * (d : ℝ) * (n : ℝ) + 600 * (d : ℝ) * Real.log (2 / δ) := by
    have ha := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * η * (d : ℝ) * (n : ℝ))).le
    have hb := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 300 * (d : ℝ) * Real.log (2 / δ))).le
    dsimp [k, afeqBuckets]; rw [Nat.cast_max]
    refine (max_le_max ha hb).trans (max_le ?_ ?_) <;>
      linarith [hc_ge_one, show 0 ≤ η * (d : ℝ) * (n : ℝ) by positivity]
  exact ⟨hk1, max_le hk_eta_le (Nat.ceil_le.mpr hn_bound),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _)),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)), hk_up⟩

private lemma inv_cfcSqrt_mul_cov_mul_transpose {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹).transpose = 1 := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  rw [(isSymm_inv_cfcSqrt hS).eq]; nth_rw 2 [← hsq]
  rw [← Matrix.mul_assoc _ (CFC.sqrt S) (CFC.sqrt S), Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

private lemma whitened_law_props {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hD_mem : MemLp id 2 D) {μ : EuclideanSpace ℝ (Fin d)}
    (hD_mean : (∫ x, x ∂D) = μ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hD_cov : covMatrix D = S) :
    let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (((CFC.sqrt S)⁻¹).toEuclideanCLE
        (posDef_inv_cfcSqrt hS).det_pos.ne').toLinearEquiv.toAffineEquiv.trans
        (AffineEquiv.vaddConst ℝ (-((CFC.sqrt S)⁻¹).toEuclideanLin μ))
    let Dw := D.map e
    (∀ x, e x = ((CFC.sqrt S)⁻¹).toEuclideanLin (x - μ)) ∧ Continuous e ∧
      MemLp id 2 Dw ∧ (∫ z, z ∂Dw) = 0 ∧ covMatrix Dw = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro e Dw
  let L := (CFC.sqrt S)⁻¹
  have he_apply : ∀ x, e x = L.toEuclideanLin (x - μ) := fun x ↦ by
    simp [e, L, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add,
      Matrix.toEuclideanCLE_apply, sub_eq_add_neg]
  have he_cont : Continuous e := by
    rw [show (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L (x - μ) from
      funext fun x ↦ by rw [he_apply, Matrix.toEuclideanCLM_apply]]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.comp (continuous_id.sub continuous_const)
  have he_mem : MemLp e 2 D := by
    rw [show (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L x - L.toEuclideanLin μ from
      funext fun x ↦ by rw [he_apply, map_sub, Matrix.toEuclideanCLM_apply]]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) L).comp_memLp' hD_mem).sub (memLp_const _)
  have hDw_mem : MemLp id 2 Dw :=
    (memLp_map_measure_iff aestronglyMeasurable_id he_cont.measurable.aemeasurable).mpr he_mem
  have hDw_mean : (∫ z, z ∂Dw) = 0 := by
    change ∫ z, id z ∂D.map e = 0
    have hint_id : Integrable (fun x ↦ x) D := hD_mem.integrable one_le_two
    have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ) D :=
      hint_id.sub (integrable_const μ)
    rw [integral_map he_cont.measurable.aemeasurable aestronglyMeasurable_id,
      show (fun x ↦ id (e x)) = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L (x - μ) from
        funext fun x ↦ by simp [he_apply, Matrix.toEuclideanCLM_apply],
      ContinuousLinearMap.integral_comp_comm _ hint_sub,
      integral_sub hint_id (integrable_const μ),
      integral_const, probReal_univ, one_smul, hD_mean, sub_self, map_zero]
  have hDw_cov : covMatrix Dw = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hDw_prob : IsProbabilityMeasure Dw :=
      (Measure.isProbabilityMeasure_map_iff he_cont.measurable.aemeasurable).mpr ‹_›
    have hL_sym : L.IsSymm := isSymm_inv_cfcSqrt hS
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) L
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hL_sym.eq] at hadj
    have hinner_eq : ∀ u w : EuclideanSpace ℝ (Fin d),
        ⟪u, L.toEuclideanLin w⟫ = ⟪L.toEuclideanLin u, w⟫ := fun u w ↦ by
      rw [← LinearMap.adjoint_inner_left, ← hadj]
    ext r s
    rw [covMatrix_eq_integral_mul hDw_mem hDw_mean r s]
    dsimp [Dw]
    have hm_eq : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x r * x s) (D.map e) :=
      ((PiLp.continuous_apply 2 _ r).measurable.mul
        (PiLp.continuous_apply 2 _ s).measurable).aestronglyMeasurable
    rw [integral_map he_cont.measurable.aemeasurable hm_eq]
    have hintegrand : (fun x ↦ (e x) r * (e x) s) = fun x ↦
        ⟪L.toEuclideanLin (EuclideanSpace.single r 1), x - μ⟫ *
          ⟪L.toEuclideanLin (EuclideanSpace.single s 1), x - μ⟫ := funext fun x ↦ by
      rw [show (e x) r = ⟪EuclideanSpace.single r 1, L.toEuclideanLin (x - μ)⟫ from by
          rw [he_apply]; simp [EuclideanSpace.inner_single_left],
        show (e x) s = ⟪EuclideanSpace.single s 1, L.toEuclideanLin (x - μ)⟫ from by
          rw [he_apply]; simp [EuclideanSpace.inner_single_left],
        hinner_eq, hinner_eq]
    rw [hintegrand]
    have hcb := covarianceBilin_apply (μ := D) hD_mem (L.toEuclideanLin (EuclideanSpace.single r 1))
      (L.toEuclideanLin (EuclideanSpace.single s 1))
    simp only [id_eq] at hcb; rw [hD_mean] at hcb
    rw [← hcb, TauCeti.covarianceBilin_eq_covMatrix D hD_mem, hD_cov]
    have hmat2 : ⟪L.toEuclideanLin (EuclideanSpace.single r 1),
        S.toEuclideanLin (L.toEuclideanLin (EuclideanSpace.single s 1))⟫ =
        ⟪EuclideanSpace.single r (1 : ℝ),
          (L * S * L.transpose).toEuclideanLin (EuclideanSpace.single s 1)⟫ := by
      nth_rw 1 [hadj]; rw [LinearMap.adjoint_inner_left]
      congr 1
      have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)),
          (A * B).toEuclideanLin z = A.toEuclideanLin (B.toEuclideanLin z) := fun A B z ↦ by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hL_sym.eq, hmul (L * S) L, hmul L S]
    rw [hmat2, inv_cfcSqrt_mul_cov_mul_transpose hS]
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply]
  exact ⟨he_apply, he_cont, hDw_mem, hDw_mean, hDw_cov⟩

/-- **Sharp repaired `thm:ub_afeq`** (`content/intro.tex:30-37`, `content/upper_bound.tex:69-103`,
Erratum 1b): there exist absolute constants `C₁, C₂ > 0` (`C₁ = 525`, `C₂ = 300`) such that
for all `d, n ≥ 1`, `δ ∈ (0, 1]`, `η ∈ [0, 1 / (6 d)]` with `n ≥ C₂ d log (2 / δ)`, the
affine-equivariant estimator `estAfeq d n (afeqBuckets d n δ η)` achieves Mahalanobis error at
most `C₁ (√(d log (2 / δ) / n) + √(d η))` with probability at least `1 - δ` against any
(possibly non-measurable) adversarial `η`-corruption. -/
theorem ubAfeq_repaired :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {d n : ℕ}, 0 < d → 0 < n → ∀ {δ η : ℝ}, 0 < δ → δ ≤ 1 →
        0 ≤ η → η ≤ 1 / (6 * (d : ℝ)) → C₂ * (d : ℝ) * Real.log (2 / δ) ≤ (n : ℝ) →
        ∃ μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
          (∀ (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) S,
            μ_hat (fun j ↦ e (S j)) = e (μ_hat S)) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {D : Measure (EuclideanSpace ℝ (Fin d))}
            {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
            {μ : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ},
            S.PosDef → (∀ j, Measurable (X j)) → iIndepFun X P →
            (∀ j, P.map (X j) = D) → MemLp id 2 D → (∫ x, x ∂D) = μ →
            covMatrix D = S →
            ∀ X_cor : Ω → Fin n → EuclideanSpace ℝ (Fin d),
              (∀ ω, ((Finset.univ.filter fun j ↦ X_cor ω j ≠ X j ω).card : ℝ) ≤
                η * (n : ℝ)) →
              1 - δ ≤ P.real {ω | mahalanobisDist S μ (μ_hat (X_cor ω)) ≤
                C₁ * (Real.sqrt ((d : ℝ) * Real.log (2 / δ) / (n : ℝ)) +
                  Real.sqrt ((d : ℝ) * η))} := by
  refine ⟨525, 300, by norm_num, by norm_num, fun {d n} hd hn {δ η} hδ0 hδ1 hη0 hη1 hn_b ↦ ?_⟩
  let k := afeqBuckets d n δ η
  obtain ⟨hk1, hkn, hk_eta, hk_conc, hk_up⟩ := afeqBuckets_props hd hn hδ0 hδ1 hη0 hη1 hn_b
  refine ⟨estAfeq d n k, fun e A ↦ estAfeq_affineEquiv hk1 hkn A e, ?_⟩
  intro Ω _ P _ D X μ S hS hX h_indep hiid hD_mem hD_mean hD_cov X_cor hcor
  have hD_prob : IsProbabilityMeasure D := by
    rw [← hiid ⟨0, hn⟩]; exact (Measure.isProbabilityMeasure_map_iff (hX _).aemeasurable).mpr ‹_›
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (((CFC.sqrt S)⁻¹).toEuclideanCLE
      (posDef_inv_cfcSqrt hS).det_pos.ne').toLinearEquiv.toAffineEquiv.trans
      (AffineEquiv.vaddConst ℝ (-((CFC.sqrt S)⁻¹).toEuclideanLin μ))
  let Dw := D.map e
  obtain ⟨he_apply, he_cont, hDw_mem, hDw_mean, hDw_cov⟩ :=
    whitened_law_props hD_mem hD_mean hS hD_cov
  have hDw_prob : IsProbabilityMeasure Dw :=
    (Measure.isProbabilityMeasure_map_iff he_cont.measurable.aemeasurable).mpr hD_prob
  let W : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ e (X j ω)
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦ he_cont.measurable.comp (hX j)
  have hW_indep : iIndepFun W P := h_indep.comp (fun _ ↦ (e : _ → _)) fun _ ↦ he_cont.measurable
  have hW_iid : ∀ j, P.map (W j) = Dw := fun j ↦ by
    dsimp [W, Dw]; change Measure.map (e ∘ X j) P = Measure.map e D
    rw [← Measure.map_map he_cont.measurable (hX j), hiid j]
  let b := n / k
  have hb_pos : 0 < b := Nat.div_pos hkn hk1; have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  let avg : (Fin b → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (b : ℝ)⁻¹ • ∑ m : Fin b, u m
  have havg_cont : Continuous avg :=
    (continuous_finsetSum Finset.univ fun m _ ↦ continuous_apply m).const_smul (b : ℝ)⁻¹
  let Y : Fin k → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ bucketMean k i (fun j ↦ W j ω)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    havg_cont.measurable.comp (measurable_pi_iff.mpr fun m ↦ hW_meas _)
  let πb : Measure (Fin b → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ ↦ Dw)
  let D_bucket : Measure (EuclideanSpace ℝ (Fin d)) := πb.map avg
  have hDb_prob : IsProbabilityMeasure D_bucket :=
    (Measure.isProbabilityMeasure_map_iff havg_cont.measurable.aemeasurable).mpr inferInstance
  have hmp_blocks : MeasurePreserving (fun ω (i : Fin k) (m : Fin b) ↦ W (bucketIdx n k i m) ω)
      P (Measure.pi fun _ : Fin k ↦ πb) := by
    let mp1 : MeasurePreserving (fun ω j ↦ W j ω) P (Measure.pi fun _ : Fin n ↦ Dw) :=
      ⟨measurable_pi_iff.mpr hW_meas, (hW_indep.map_fun_eq_pi_map fun j ↦
        (hW_meas j).aemeasurable).trans (by simp_rw [hW_iid])⟩
    let idxS : (Σ _ : Fin k, Fin b) ↪ Fin n := ⟨fun p ↦ bucketIdx n k p.1 p.2, fun p q h ↦ by
      rcases p with ⟨i₁, m₁⟩; rcases q with ⟨i₂, m₂⟩
      have hp := @bucketIdx_injective n k (i₁, m₁) (i₂, m₂) h; simp_all⟩
    exact (TauCeti.measurePreserving_piCurry fun _ _ ↦ Dw).comp
      ((TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ Dw) idxS).comp mp1)
  have hY_iid : ∀ i, P.map (Y i) = D_bucket := fun i ↦
    ((⟨havg_cont.measurable, rfl⟩ : MeasurePreserving avg πb D_bucket).comp
      ((measurePreserving_eval _ i).comp hmp_blocks)).map_eq
  have hY_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable]
    have hmp_avg := (measurePreserving_pi (fun _ : Fin k ↦ πb) (fun _ ↦ D_bucket)
      fun _ ↦ ⟨havg_cont.measurable, rfl⟩).comp hmp_blocks
    have hfun : (fun ω i ↦ Y i ω) =
        ((fun a i ↦ avg (a i)) ∘ fun ω i m ↦ W (bucketIdx n k i m) ω) := rfl
    rw [hfun, hmp_avg.map_eq]; simp_rw [hY_iid]
  have hDb_mem : MemLp id 2 D_bucket := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id havg_cont.measurable.aemeasurable]
    have hsum : MemLp (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ ∑ m : Fin b, u m) 2 πb :=
      memLp_finsetSum Finset.univ fun m _ ↦
        hDw_mem.comp_measurePreserving (measurePreserving_eval (fun _ ↦ Dw) m)
    change MemLp (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ (b : ℝ)⁻¹ • ∑ m : Fin b, u m) 2 πb
    exact hsum.const_smul (b : ℝ)⁻¹
  have hDb_mean : (∫ z, z ∂D_bucket) = 0 := by
    change ∫ z, id z ∂πb.map avg = 0
    rw [integral_map havg_cont.measurable.aemeasurable aestronglyMeasurable_id]
    simp_rw [id_eq, avg, integral_smul]
    have hint_m : ∀ m : Fin b, Integrable (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u m) πb :=
      fun m ↦ (hDw_mem.comp_measurePreserving (measurePreserving_eval _ m)).integrable one_le_two
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
    have hm0 : ∀ m : Fin b, ∫ u : Fin b → EuclideanSpace ℝ (Fin d), u m ∂πb = 0 := fun m ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin b ↦ Dw) m
      have h_eq := (integral_map (μ := πb) hmp.measurable.aemeasurable
        (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x) aestronglyMeasurable_id).symm
      rw [hmp.map_eq] at h_eq; exact h_eq.trans hDw_mean
    simp [hm0]
  let σ_tilde : ℝ := (Real.sqrt (b : ℝ))⁻¹; have hσ_tilde_nn : 0 ≤ σ_tilde := by positivity
  have hDb_cov : covMatrix D_bucket = (σ_tilde ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext r s
    have hm_eq : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x r * x s) D_bucket :=
      ((PiLp.continuous_apply 2 _ r).measurable.mul
        (PiLp.continuous_apply 2 _ s).measurable).aestronglyMeasurable
    rw [covMatrix_eq_integral_mul hDb_mem hDb_mean r s,
      integral_map havg_cont.measurable.aemeasurable hm_eq]
    have hexpand : ∀ u : Fin b → EuclideanSpace ℝ (Fin d),
        (avg u) r * (avg u) s = (b : ℝ)⁻¹ ^ 2 * ∑ m : Fin b, ∑ m' : Fin b, u m r * u m' s :=
      fun u ↦ by
        simp only [avg, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        rw [show ((b : ℝ)⁻¹ * ∑ m, u m r) * ((b : ℝ)⁻¹ * ∑ m', u m' s) =
          (b : ℝ)⁻¹ ^ 2 * ((∑ m, u m r) * ∑ m', u m' s) by ring]
        congr 1; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [hexpand, integral_const_mul]
    have hint_mm : ∀ m m' : Fin b,
        Integrable (fun u : Fin b → EuclideanSpace ℝ (Fin d) ↦ u m r * u m' s) πb :=
      fun m m' ↦ (memLp_pi_coord hDw_mem r m).integrable_mul (memLp_pi_coord hDw_mem s m')
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hint_mm m m']
    have hterm : ∀ m m' : Fin b, ∫ u : Fin b → EuclideanSpace ℝ (Fin d), u m r * u m' s ∂πb =
        if m = m' then (if r = s then 1 else 0) else 0 := fun m m' ↦ by
      by_cases hmm : m = m'
      · subst hmm
        have hmp := measurePreserving_eval (fun _ : Fin b ↦ Dw) m
        have hm_dw : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x r * x s) Dw :=
          ((PiLp.continuous_apply 2 _ r).measurable.mul
            (PiLp.continuous_apply 2 _ s).measurable).aestronglyMeasurable
        have h_eq := (integral_map (μ := πb) hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hm_dw)).symm
        rw [hmp.map_eq, ← covMatrix_eq_integral_mul hDw_mem hDw_mean r s, hDw_cov] at h_eq
        exact h_eq.trans (by simp [Matrix.one_apply])
      · simp only [hmm, ↓reduceIte]; exact integral_pi_coord_mul_eq_zero hDw_mem hDw_mean hmm r s
    have hsum_eq : (∑ m : Fin b, ∫ u, ∑ m' : Fin b, u m r * u m' s ∂πb) =
        (b : ℝ) * (if r = s then 1 else 0) := by
      simp_rw [integral_finsetSum _ fun m' _ ↦ hint_mm _ m', hterm]; simp
    rw [hsum_eq, show σ_tilde ^ 2 = (b : ℝ)⁻¹ by
      dsimp [σ_tilde]; rw [inv_pow, Real.sq_sqrt hb_rpos.le]]
    split_ifs with hrs
    · subst hrs; simp [sq]; field_simp [hb_rpos.ne']
    · simp [hrs]
  refine (concAfeq_repaired hd hσ_tilde_nn hδ0 hδ1 hk_conc hY_meas hY_indep hY_iid
    hDb_mem hDb_mean hDb_cov).trans (measureReal_mono fun ω hω ↦ ?_)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hk_pos : 0 < k := by omega
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < σ_tilde := by dsimp [σ_tilde]; positivity
  have hmaha : mahalanobisDist S μ (estAfeq d n k (X_cor ω)) =
      ‖estAfeq d n k (fun j ↦ e (X_cor ω j))‖ := by
    rw [estAfeq_affineEquiv hk1 hkn (X_cor ω) e, mahalanobisDist_def,
      mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS, ← he_apply, Real.sqrt_sq (norm_nonneg _)]
  rw [Set.mem_ofPred_eq, hmaha]
  let wh_vec : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ bucketMean k i (fun j ↦ e (X_cor ω j))
  let wt_vec : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ Y i ω
  let wh_μ : EuclideanSpace ℝ (Fin d) := estAfeq d n k (fun j ↦ e (X_cor ω j))
  have hwh_norm : ‖wh_μ‖ ≤ 15 * σ_tilde := by
    suffices hdir : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → |⟪wh_μ, v⟫| ≤ 15 * σ_tilde by
      by_cases h0 : wh_μ = 0
      · rw [h0, norm_zero]; positivity
      · have hn_pos : 0 < ‖wh_μ‖ := norm_pos_iff.mpr h0
        have h1 := hdir (‖wh_μ‖⁻¹ • wh_μ) (by simp [norm_smul, inv_mul_cancel₀ hn_pos.ne'])
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h1
        exact h1.trans_eq' (by field_simp [hn_pos.ne'])
    intro v hv
    let τ : ℝ := 24 * σ_tilde * (d : ℝ); have hτ_pos : 0 < τ := by positivity
    let Cb : Finset (Fin k) := Finset.univ.filter fun i ↦ wh_vec i ≠ wt_vec i
    let Bv : Finset (Fin k) := Finset.univ.filter fun i ↦ τ < |⟪v, wt_vec i⟫|
    let Gv : Finset (Fin k) := (Cb ∪ Bv)ᶜ
    have hCb_le : (Cb.card : ℝ) ≤ (k : ℝ) / (6 * (d : ℝ)) := by
      let corruptSet : Finset (Fin n) := Finset.univ.filter fun j ↦ X_cor ω j ≠ X j ω
      have hsub : ∀ i ∈ Cb, ∃ m : Fin b, bucketIdx n k i m ∈ corruptSet := fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        by_contra hnone; push Not at hnone; apply hi.2
        dsimp [wh_vec, wt_vec, Y, W]; rw [bucketMean_eq_bucketIdx, bucketMean_eq_bucketIdx]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hmem : X_cor ω (bucketIdx n k i m) = X (bucketIdx n k i m) ω := by
          simpa [corruptSet] using hnone m
        rw [hmem]
      let φ : Fin k → Fin n := fun i ↦ if h : ∃ m : Fin b, bucketIdx n k i m ∈ corruptSet
        then bucketIdx n k i (Classical.choose h) else ⟨0, hn⟩
      have hCb_card : Cb.card ≤ corruptSet.card := Finset.card_le_card_of_injOn φ
        (fun i hi ↦ by have h := hsub i hi; dsimp [φ]; split_ifs; exact Classical.choose_spec h)
        (fun i₁ hi₁ i₂ hi₂ hφ ↦ by
          have := hsub i₁ hi₁; have := hsub i₂ hi₂; dsimp [φ] at hφ; split_ifs at hφ
          exact congrArg Prod.fst (@bucketIdx_injective n k (i₁, _) (i₂, _) hφ))
      have h_eta_k : η * (n : ℝ) ≤ (k : ℝ) / (6 * (d : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith [hk_eta]
      exact (Nat.cast_le.mpr hCb_card).trans ((hcor ω).trans h_eta_k)
    have hconc_sum : ∑ i : Fin k, |truncThresh τ ⟪v, wt_vec i⟫| ≤ (k : ℝ) * (2 * σ_tilde) := by
      have hωv := hω v hv; rw [inv_mul_le_iff₀ hk_rpos] at hωv; linarith
    have hBv_le : (Bv.card : ℝ) ≤ (k : ℝ) / (12 * (d : ℝ)) := by
      have hsum_τ : (Bv.card : ℝ) * τ ≤ ∑ i : Fin k, |truncThresh τ ⟪v, wt_vec i⟫| :=
        calc (Bv.card : ℝ) * τ = ∑ _i ∈ Bv, τ := by simp [nsmul_eq_mul]
          _ ≤ ∑ i ∈ Bv, |truncThresh τ ⟪v, wt_vec i⟫| := Finset.sum_le_sum fun i hi ↦ by
              rw [Finset.mem_filter] at hi
              rcases lt_or_ge ⟪v, wt_vec i⟫ 0 with hneg | hpos
              · rw [abs_of_neg hneg] at hi
                rw [truncThresh_eq_of_lt hτ_pos.le (by linarith), abs_neg, abs_of_pos hτ_pos]
              · rw [abs_of_nonneg hpos] at hi
                rw [truncThresh_eq_of_gt hτ_pos.le hi.2, abs_of_pos hτ_pos]
          _ ≤ ∑ i : Fin k, |truncThresh τ ⟪v, wt_vec i⟫| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * σ_tilde)
      calc (Bv.card : ℝ) * (12 * (d : ℝ)) * (2 * σ_tilde)
          = (Bv.card : ℝ) * τ := by dsimp [τ]; ring
        _ ≤ (k : ℝ) * (2 * σ_tilde) := hsum_τ.trans hconc_sum
    have hGv_ge : (k : ℝ) - 1 / (4 * (d : ℝ)) * (k : ℝ) ≤ (Gv.card : ℝ) := by
      have h : ((Cb ∪ Bv).card : ℝ) + (Gv.card : ℝ) = (k : ℝ) := by
        exact_mod_cast (Finset.card_add_card_compl (Cb ∪ Bv)).trans (Fintype.card_fin k)
      have hunion : ((Cb ∪ Bv).card : ℝ) ≤ (Cb.card : ℝ) + (Bv.card : ℝ) := by
        exact_mod_cast Finset.card_union_le Cb Bv
      have hq : (k : ℝ) / (6 * (d : ℝ)) + (k : ℝ) / (12 * (d : ℝ)) =
          1 / (4 * (d : ℝ)) * (k : ℝ) := by field_simp [hd_pos.ne']; ring
      linarith
    have hGv_valid : Gv ∈ trimmedValidSets d k := by
      rw [mem_trimmedValidSets_iff, sub_mul, one_mul]
      have hdiv : 1 / (4 * (d : ℝ)) ≤ 1 / (3 * (d : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [mul_le_mul_of_nonneg_right hdiv hk_rpos.le]
    have hGv_34 : (3 / 4 : ℝ) * (k : ℝ) ≤ (Gv.card : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hdiv : 1 / (4 * (d : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [mul_le_mul_of_nonneg_right hdiv hk_rpos.le]
    have hGv_pos : 0 < (Gv.card : ℝ) := by nlinarith
    have : NeZero d := ⟨hd.ne'⟩; have : NeZero k := ⟨hk_pos.ne'⟩
    have hmed := highDimMedian_trimmed_bound wh_vec v hv hGv_valid
    let y : Fin k → ℝ := fun i ↦ ⟪v, wh_vec i⟫
    have hsum_y : ∑ i ∈ Gv, |y i| ≤ (k : ℝ) * (2 * σ_tilde) := by
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ abs_nonneg _).trans hconc_sum)
      simp only [Gv, Cb, Bv, Finset.mem_compl, Finset.mem_union, not_or, Finset.mem_filter,
        Finset.mem_univ, true_and, not_not, not_lt] at hi
      dsimp [y]; rw [hi.1, truncThresh_eq_self hi.2]
    have hinv_sum : (Gv.card : ℝ)⁻¹ * ∑ i ∈ Gv, |y i| ≤ (8 / 3 : ℝ) * σ_tilde :=
      (mul_le_mul (inv_anti₀ (by positivity) hGv_34) hsum_y
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hk_rpos.ne']; ring)
    have hmean_abs : |subsetMean Gv y| ≤ 3 * σ_tilde := by
      rw [subsetMean_apply, abs_mul, abs_of_pos (inv_pos.mpr hGv_pos)]
      exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (by positivity)).trans hinv_sum).trans (by linarith)
    have hdev_abs : subsetAbsDev Gv y ≤ 6 * σ_tilde := by
      rw [subsetAbsDev_apply]
      calc (Gv.card : ℝ)⁻¹ * ∑ i ∈ Gv, |y i - subsetMean Gv y|
          ≤ (Gv.card : ℝ)⁻¹ * ((∑ i ∈ Gv, |y i|) + (Gv.card : ℝ) * |subsetMean Gv y|) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ abs_sub _ _).trans_eq <|
              by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]) (by positivity)
        _ = (Gv.card : ℝ)⁻¹ * ∑ i ∈ Gv, |y i| + |subsetMean Gv y| := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hGv_pos.ne', one_mul]
        _ ≤ 6 * σ_tilde := by linarith
    have htri : |⟪wh_μ, v⟫| ≤ |⟪wh_μ, v⟫ - subsetMean Gv y| + |subsetMean Gv y| := by
      simpa using abs_add_le (⟪wh_μ, v⟫ - subsetMean Gv y) (subsetMean Gv y)
    change |⟪wh_μ, v⟫ - subsetMean Gv y| ≤ 2 * subsetAbsDev Gv y at hmed; linarith
  have hb_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (b : ℝ) := (div_le_iff₀ (by positivity)).mpr <| by
    have hnat : n ≤ b * (2 * k) := (Nat.lt_mul_div_succ n hk_pos).le.trans
      (by change k * (b + 1) ≤ b * (2 * k); nlinarith [hb_pos])
    exact_mod_cast hnat
  have hσ_tilde_le : σ_tilde ≤ 35 * (Real.sqrt ((d : ℝ) * Real.log (2 / δ) / (n : ℝ)) +
      Real.sqrt ((d : ℝ) * η)) := by
    have hinv_b : (b : ℝ)⁻¹ ≤ 2 * (k : ℝ) / (n : ℝ) :=
      (inv_anti₀ (by positivity) hb_ge).trans_eq (inv_div _ _)
    have h2k_le : 2 * (k : ℝ) / (n : ℝ) ≤
        1200 * ((d : ℝ) * Real.log (2 / δ) / (n : ℝ)) + 24 * ((d : ℝ) * η) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_up (by norm_num))
        hn_rpos.le).trans_eq (by field_simp [hn_rpos.ne']; ring)
    have hadd := (Real.sqrt_le_sqrt (hinv_b.trans h2k_le)).trans (Real.sqrt_add_le_add_sqrt _ _)
    rw [Real.sqrt_inv, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)] at hadd
    change σ_tilde ≤ _ at hadd
    have hs1200 : Real.sqrt 1200 ≤ 35 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs24 : Real.sqrt 24 ≤ 35 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [hs1200, hs24, Real.sqrt_nonneg ((d : ℝ) * Real.log (2 / δ) / (n : ℝ)),
      Real.sqrt_nonneg ((d : ℝ) * η)]
  exact hwh_norm.trans (by linarith)

end UbAfeqRepaired

end Papers.arxiv_2310_10758

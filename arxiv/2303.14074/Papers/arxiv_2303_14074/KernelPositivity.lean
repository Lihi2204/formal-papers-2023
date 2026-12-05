module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Random sampling and unisolvent interpolation by almost everywhere analytic
   functions", arXiv:2303.14074, https://arxiv.org/abs/2303.14074. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14074.KernelAnalyticity

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Strict Positive Definiteness, Micchelli Invertibility, and Punctured Domains

This module establishes the kernel positivity and topological connectedness results needed for
random sampling unisolvency with radial basis functions (RBFs):

1. **Strict positive definiteness and Micchelli invertibility**:
   * Strict positive definiteness of the inverse multiquadric kernel
     (`isStrictlyCPD_bot_inverseMultiquadric` and `posDef_vandermondeLike_inverseMultiquadric`)
     via its Gaussian Laplace-transform representation.
   * Strict conditional positive definiteness of order $1$ of the negated multiquadric kernel
     (`isStrictlyCPD_neg_multiquadricKernel`) and invertibility of the multiquadric center matrix
     (`isUnit_vandermondeLike_unnormalizedMultiquadric`) via Micchelli's saddle-point theorem.
   * Reduction of linear independence on $\Omega$ to invertibility of the center matrix
     (`linearIndependent_of_isUnit_vandermondeLike_centers`).
2. **Connectedness of finitely punctured open connected sets in $\mathbb{R}^d$ ($d \ge 2$)**:
   * Proves `isConnected_sdiff_finset_of_two_le` by induction on the removed finite set using local
     punctured balls and connectedness of punctured Euclidean space.

## Main declarations

* `Papers.arxiv_2303_14074.isStrictlyCPD_bot_inverseMultiquadric`,
  `Papers.arxiv_2303_14074.posDef_vandermondeLike_inverseMultiquadric`: strict positive
  definiteness of the inverse multiquadric kernel and center matrix.
* `Papers.arxiv_2303_14074.isStrictlyCPD_neg_multiquadricKernel`,
  `Papers.arxiv_2303_14074.isUnit_vandermondeLike_unnormalizedMultiquadric`: Micchelli
  conditional positive definiteness and center-matrix invertibility for multiquadrics.
* `Papers.arxiv_2303_14074.linearIndependent_of_isUnit_vandermondeLike_centers`: linear
  independence on any set containing pairwise distinct centers with an invertible evaluation
  matrix.
* `Papers.arxiv_2303_14074.isConnected_sdiff_finset_of_two_le`: connectedness of
  $\Omega \setminus S$ for any open connected $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$) and
  finite $S$.

## Source correspondence

`mainAML.tex` (`arXiv:2303.14074`):
* Lines 217–225 (proof of Corollary 0.1 for Gaussians, MQ, IMQ, and multivariate RP/TPS):
  `posDef_vandermondeLike_inverseMultiquadric`, `isStrictlyCPD_neg_multiquadricKernel`,
  `isUnit_vandermondeLike_unnormalizedMultiquadric`,
  `linearIndependent_of_isUnit_vandermondeLike_centers`, `isConnected_sdiff_finset_of_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Topology Matrix Filter
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2303_14074

/-! ### 1. Kernel Strict Positive Definiteness and Micchelli Invertibility -/

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert a s ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0)) :
    (∫ t in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in Set.Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [heq]
    refine (integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans ?_
    simp [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rpow_mul_pow_eq_pos {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) :
    t ^ a * t ^ n = t ^ (a + (n : ℝ)) := by
  rw [← Real.rpow_natCast t n, ← Real.rpow_add ht]

private lemma integrableOn_imq_integrand (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t))
      (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((Real.continuousAt_rpow_const t _ (Or.inl (Set.mem_Ioi.mp ht).ne')).mul
        (by fun_prop)).continuousWithinAt) measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hIoo : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    refine hIoo.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    nlinarith [Real.rpow_pos_of_pos ht.1 (-(1 / 2 : ℝ))]
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht1) _),
      abs_of_pos (Real.exp_pos _)]
    have hrpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    nlinarith [Real.exp_pos (-u * t)]

private lemma integral_imq_laplace (r : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
      (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
        Real.exp (-t * r ^ 2) =
      RadialBasis.inverseMultiquadric 1 r := by
  let u : ℝ := 1 + r ^ 2
  have hu : 0 < u := by positivity
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := u)
    zero_lt_one (by norm_num) hu
  have hcongr :
      (∫ t in Set.Ioi (0 : ℝ),
        (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
          Real.exp (-t * r ^ 2)) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t ^ (1 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_one, mul_assoc (_ * _), ← Real.exp_add]
    dsimp [u]
    ring_nf
  rw [hcongr, hgam, show (-(1 / 2 : ℝ) + 1) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show -(-(1 / 2 : ℝ) + 1) / 1 = -(1 / 2 : ℝ) by norm_num]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [RadialBasis.inverseMultiquadric_def, RadialBasis.unnormalizedMultiquadric_def]
  have h1 : (1 : ℝ) ^ 2 + r ^ 2 = u := by dsimp [u]; ring
  rw [h1, show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num]
  field_simp [hpi_ne]

/-- **Strict positive definiteness of the inverse multiquadric kernel**: on
`EuclideanSpace ℝ (Fin d)`, the inverse multiquadric kernel
$(x, y) \mapsto (1 + \|x - y\|_2^2)^{-1/2}$ is strictly conditionally positive definite with
respect to $\bot$, i.e. unconditionally strictly positive definite. -/
theorem isStrictlyCPD_bot_inverseMultiquadric (d : ℕ) :
    Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.inverseMultiquadric 1 ‖x - y‖) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨fun x y ↦ by simp [RadialBasis.inverseMultiquadric_def, norm_sub_rev],
    fun N x hx c hc _ ↦ ?_⟩
  let w : ℝ → ℝ := fun t ↦ (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)
  let Q : ℝ → ℝ := fun t ↦ ∑ a, ∑ b, c a * c b * RadialBasis.gaussianKernel t (x a) (x b)
  have hint_pair : ∀ a b : Fin (N + 1),
      IntegrableOn
        (fun t : ℝ ↦ c a * c b * (w t * RadialBasis.gaussianKernel t (x a) (x b)))
        (Set.Ioi 0) := by
    intro a b
    have heq :
        (fun t : ℝ ↦ c a * c b * (w t * RadialBasis.gaussianKernel t (x a) (x b))) =
        fun t : ℝ ↦
          c a * c b * (Real.sqrt Real.pi)⁻¹ *
            (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + ‖x a - x b‖ ^ 2) * t)) := by
      ext t
      dsimp [w]
      rw [RadialBasis.gaussianKernel_def, mul_assoc (_ * _), ← Real.exp_add]
      ring_nf
    rw [heq]
    exact (integrableOn_imq_integrand (1 + ‖x a - x b‖ ^ 2) (by positivity)).const_mul _
  have hsum_eq :
      (∑ a, ∑ b, c a * c b * RadialBasis.inverseMultiquadric 1 ‖x a - x b‖) =
        ∫ t in Set.Ioi (0 : ℝ), w t * Q t := by
    have hterm : ∀ a b : Fin (N + 1),
        c a * c b * RadialBasis.inverseMultiquadric 1 ‖x a - x b‖ =
          ∫ t in Set.Ioi (0 : ℝ), c a * c b * (w t * RadialBasis.gaussianKernel t (x a) (x b)) := by
      intro a b
      rw [integral_const_mul, ← integral_imq_laplace ‖x a - x b‖]
      congr 1
    have hinner : ∀ a : Fin (N + 1),
        (∑ b : Fin (N + 1),
          ∫ t in Set.Ioi (0 : ℝ), c a * c b * (w t * RadialBasis.gaussianKernel t (x a) (x b))) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ b : Fin (N + 1), c a * c b * (w t * RadialBasis.gaussianKernel t (x a) (x b)) :=
      fun a ↦ (integral_finset_sum_Ioi Finset.univ fun b _ ↦ hint_pair a b).symm
    simp_rw [hterm, hinner]
    rw [← integral_finset_sum_Ioi Finset.univ fun a _ ↦
      integrableOn_finset_sum_Ioi Finset.univ fun b _ ↦ hint_pair a b]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum_eq]
  have hint_Q : IntegrableOn (fun t : ℝ ↦ w t * Q t) (Set.Ioi 0) := by
    have h1 := integrableOn_finset_sum_Ioi Finset.univ fun a _ ↦
      integrableOn_finset_sum_Ioi Finset.univ fun b _ ↦ hint_pair a b
    have heq :
        (fun t : ℝ ↦ ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b * (w t * RadialBasis.gaussianKernel t (x a) (x b))) =
        fun t : ℝ ↦ w t * Q t := by
      ext t
      dsimp [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rwa [← heq]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_Q).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have hw_pos : 0 < w t := by
      dsimp [w]
      have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    have hQ_pos : 0 < Q t :=
      (Matrix.isStrictlyCPD_iff.mp (RadialBasis.isStrictlyCPD_bot_gaussianKernel htpos)).2
        N x hx c hc (by simp)
    exact mul_nonneg hw_pos.le hQ_pos.le
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support fun t : ℝ ↦ w t * Q t := by
      intro t ht
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      have hw_pos : 0 < w t := by
        dsimp [w]
        have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        positivity
      have hQ_pos : 0 < Q t :=
        (Matrix.isStrictlyCPD_iff.mp (RadialBasis.isStrictlyCPD_bot_gaussianKernel htpos)).2
          N x hx c hc (by simp)
      exact mul_ne_zero hw_pos.ne' hQ_pos.ne'
    have hinter : Function.support (fun t : ℝ ↦ w t * Q t) ∩ Set.Ioi 0 = Set.Ioi 0 :=
      inter_eq_right.mpr hsub
    rw [hinter]
    simp

/-- For pairwise distinct centers $\xi_0, \dots, \xi_{m-1} \in \mathbb{R}^d$, the inverse
multiquadric interpolation matrix $U_{i,j} = (1 + \|\xi_i - \xi_j\|_2^2)^{-1/2}$ is positive
definite (`Matrix.PosDef`). -/
theorem posDef_vandermondeLike_inverseMultiquadric {d m : ℕ}
    {ξ : Fin m → EuclideanSpace ℝ (Fin d)} (hξ : Function.Injective ξ) :
    (vandermondeLikeMatrix
      (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        RadialBasis.inverseMultiquadric 1 ‖x - ξ j‖) ξ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun c hc ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, RadialBasis.inverseMultiquadric_def, norm_sub_rev]
  · cases m with
    | zero => exact absurd (Subsingleton.elim c 0) hc
    | succ N =>
      have hcpd := (Matrix.isStrictlyCPD_iff.mp (isStrictlyCPD_bot_inverseMultiquadric d)).2
        N ξ hξ c hc (by simp)
      have hquad :
          star c ⬝ᵥ ((vandermondeLikeMatrix
            (fun j : Fin (N + 1) ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
              RadialBasis.inverseMultiquadric 1 ‖x - ξ j‖) ξ) *ᵥ c) =
          ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            c i * c j * RadialBasis.inverseMultiquadric 1 ‖ξ i - ξ j‖ := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, vandermondeLikeMatrix_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rwa [hquad]

private lemma integrableOn_mq_integrand (r : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + r ^ 2))))
      (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + r ^ 2))))
      (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((Real.continuousAt_rpow_const t _ (Or.inl (Set.mem_Ioi.mp ht).ne')).mul
        (by fun_prop)).continuousWithinAt) measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hIoo : IntegrableOn (fun t : ℝ ↦ r ^ 2 * t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul _
    refine hIoo.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    have hdiff_nonneg : 0 ≤ Real.exp (-t) - Real.exp (-t * (1 + r ^ 2)) := by
      apply sub_nonneg.mpr
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
    rw [abs_of_nonneg hdiff_nonneg]
    have hdiff_le : Real.exp (-t) - Real.exp (-t * (1 + r ^ 2)) ≤ t * r ^ 2 := by
      have hfactor : Real.exp (-t) - Real.exp (-t * (1 + r ^ 2)) =
          Real.exp (-t) * (1 - Real.exp (-(t * r ^ 2))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have h1 : 1 - Real.exp (-(t * r ^ 2)) ≤ t * r ^ 2 := by
        linarith [Real.add_one_le_exp (-(t * r ^ 2))]
      have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [hfactor]
      nlinarith [Real.exp_pos (-t), mul_nonneg htpos.le (sq_nonneg r)]
    calc t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + r ^ 2)))
        ≤ t ^ (-(3 / 2 : ℝ)) * (t * r ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = r ^ 2 * (t ^ (-(3 / 2 : ℝ)) * t ^ (1 : ℕ)) := by rw [pow_one]; ring
      _ = r ^ 2 * t ^ (-(1 / 2 : ℝ)) := by
          rw [rpow_mul_pow_eq_pos htpos, show -(3 / 2 : ℝ) + (1 : ℕ) = -(1 / 2 : ℝ) by norm_num]
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) 0).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    have htpos : 0 < t := zero_lt_one.trans_le ht1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    have hdiff_nonneg : 0 ≤ Real.exp (-t) - Real.exp (-t * (1 + r ^ 2)) := by
      apply sub_nonneg.mpr
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
    rw [abs_of_nonneg hdiff_nonneg]
    have hrpow : t ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have hle : Real.exp (-t) - Real.exp (-t * (1 + r ^ 2)) ≤ Real.exp (-1 * t) := by
      rw [show (-1 : ℝ) * t = -t by ring]
      linarith [Real.exp_pos (-t * (1 + r ^ 2))]
    nlinarith [Real.exp_pos (-1 * t)]

private lemma integral_mq_laplace (r : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
      t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + r ^ 2))) =
      2 * Real.sqrt Real.pi * (RadialBasis.unnormalizedMultiquadric 1 1 r - 1) := by
  let u : ℝ := 1 + r ^ 2
  have hu : 0 < u := by positivity
  let F : ℝ → ℝ := fun t ↦ -2 * t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * u))
  let f' : ℝ → ℝ := fun t ↦
    t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * u)) +
      (2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) -
        (2 * u) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t)))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f' t) t := by
    intro t ht
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t := by
      have hr := (Real.hasDerivAt_rpow_const (Or.inl htpos.ne') (p := -(1 / 2 : ℝ))).const_mul (-2)
      convert hr using 1
      ring_nf
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - Real.exp (-s * u))
        (-Real.exp (-t) + u * Real.exp (-u * t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have hb : HasDerivAt (fun s : ℝ ↦ -s * u) (-u) t := by
        convert ha.mul_const u using 1; ring
      convert (ha.exp).sub (hb.exp) using 1
      ring_nf
    convert h1.mul h2 using 1
    dsimp [f']
    ring
  have hint0 := integrableOn_mq_integrand r
  have hint1 : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t))) (Set.Ioi 0) := by
    have heq :
        (fun t : ℝ ↦ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t))) =
        fun t : ℝ ↦ 2 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * t)) := by ext t; ring_nf
    rw [heq]
    exact (integrableOn_imq_integrand 1 zero_lt_one).const_mul 2
  have hint2 := (integrableOn_imq_integrand u hu).const_mul (2 * u)
  have hf'_int : IntegrableOn f' (Set.Ioi 0) := hint0.add (hint1.sub hint2)
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (2 * r ^ 2) * t ^ ((1 / 2 : ℝ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      dsimp [F]
      rw [abs_mul, abs_mul, abs_neg, Nat.abs_ofNat,
        abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      have hdiff_nonneg : 0 ≤ Real.exp (-t) - Real.exp (-t * u) := by
        apply sub_nonneg.mpr
        exact Real.exp_le_exp.mpr (by dsimp [u]; nlinarith [sq_nonneg r])
      rw [abs_of_nonneg hdiff_nonneg]
      have hdiff_le : Real.exp (-t) - Real.exp (-t * u) ≤ t * r ^ 2 := by
        have hfactor : Real.exp (-t) - Real.exp (-t * u) =
            Real.exp (-t) * (1 - Real.exp (-(t * r ^ 2))) := by
          dsimp [u]; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h1 : 1 - Real.exp (-(t * r ^ 2)) ≤ t * r ^ 2 := by
          linarith [Real.add_one_le_exp (-(t * r ^ 2))]
        have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [hfactor]
        nlinarith [Real.exp_pos (-t), mul_nonneg htpos.le (sq_nonneg r)]
      calc 2 * t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * u))
          ≤ 2 * t ^ (-(1 / 2 : ℝ)) * (t * r ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = (2 * r ^ 2) * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℕ)) := by rw [pow_one]; ring
        _ = (2 * r ^ 2) * t ^ ((1 / 2 : ℝ)) := by
            rw [rpow_mul_pow_eq_pos htpos, show -(1 / 2 : ℝ) + (1 : ℕ) = 1 / 2 by norm_num]
    · simpa using (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul (2 * r ^ 2)
  have hFtop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * Real.exp (-t)) ?_ ?_
    · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have htpos : 0 < t := zero_lt_one.trans_le ht1
      dsimp [F]
      rw [abs_mul, abs_mul, abs_neg, Nat.abs_ofNat,
        abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      have hdiff_nonneg : 0 ≤ Real.exp (-t) - Real.exp (-t * u) := by
        apply sub_nonneg.mpr
        exact Real.exp_le_exp.mpr (by dsimp [u]; nlinarith [sq_nonneg r])
      rw [abs_of_nonneg hdiff_nonneg]
      have hrpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hle : Real.exp (-t) - Real.exp (-t * u) ≤ Real.exp (-t) := by
        linarith [Real.exp_pos (-t * u)]
      nlinarith [Real.exp_pos (-t)]
    · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
  let G : ℝ → ℝ := fun t ↦ if t = 0 then 0 else F t
  have hG_cont : ContinuousWithinAt G (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show G 0 = 0 by simp [G]]
    refine hF0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [G, (Set.mem_Ioi.mp ht).ne']
  have hG_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G (f' t) t := fun t ht ↦
    (hderiv t ht).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; simp [G, (Set.mem_Ioi.mp hs).ne']
  have hG_top : Tendsto G atTop (𝓝 0) := hFtop.congr' <| by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht; simp [G, (Set.mem_Ioi.mp ht).ne']
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hf'_int hG_top
  have hftc_expand :
      (∫ t in Set.Ioi (0 : ℝ),
        t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * u))) +
        (2 * (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) -
          (2 * u) * (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t))) = 0 := by
    have hsplit :
        (∫ t in Set.Ioi (0 : ℝ), f' t) =
          (∫ t in Set.Ioi (0 : ℝ),
            t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * u))) +
            (2 * (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) -
              (2 * u) * (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t))) := by
      have hint0u : IntegrableOn
          (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * u))) (Set.Ioi 0) :=
        hint0
      have hint2u : IntegrableOn
          (fun t : ℝ ↦ (2 * u) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t))) (Set.Ioi 0) := hint2
      have h1 := integral_add hint0u (hint1.sub hint2u)
      have h2 := integral_sub hint1 hint2u
      dsimp only [Pi.sub_apply] at h1
      rw [h2, integral_const_mul, integral_const_mul] at h1
      exact h1
    rw [hsplit] at hftc
    simpa [G] using hftc
  have hI1 : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) = Real.sqrt Real.pi := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := 1)
      zero_lt_one (by norm_num) zero_lt_one
    have hc : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * t ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]; congr 2; ring
    rw [hc, h, show (-(1 / 2 : ℝ) + 1) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    simp
  have hIu : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t) =
      Real.sqrt Real.pi * u ^ (-(1 / 2 : ℝ)) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := u)
      zero_lt_one (by norm_num) hu
    have hc : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]
    rw [hc, h, show (-(1 / 2 : ℝ) + 1) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      show -(-(1 / 2 : ℝ) + 1) / 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  rw [hI1, hIu] at hftc_expand
  have hu_half : u * u ^ (-(1 / 2 : ℝ)) = u ^ ((1 : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    congr 1; norm_num
  have hterm_u : 2 * u * (Real.sqrt Real.pi * u ^ (-(1 / 2 : ℝ))) =
      2 * Real.sqrt Real.pi * u ^ ((1 : ℝ) / 2) := by
    calc 2 * u * (Real.sqrt Real.pi * u ^ (-(1 / 2 : ℝ)))
        = 2 * Real.sqrt Real.pi * (u * u ^ (-(1 / 2 : ℝ))) := by ring
      _ = 2 * Real.sqrt Real.pi * u ^ ((1 : ℝ) / 2) := by rw [hu_half]
  rw [hterm_u] at hftc_expand
  have hmq_eq : RadialBasis.unnormalizedMultiquadric 1 1 r = u ^ ((1 : ℝ) / 2) := by
    rw [RadialBasis.unnormalizedMultiquadric_def]
    dsimp [u]; ring_nf
  rw [hmq_eq]
  linarith

/-- **Strict conditional positive definiteness of order $1$ for the negated multiquadric kernel**:
on `EuclideanSpace ℝ (Fin d)`, the negated multiquadric kernel
`-RadialBasis.multiquadricKernel 1 1` is strictly conditionally positive definite with respect to
the constant polynomials `RadialBasis.euclideanPolySubspace d 0`. -/
theorem isStrictlyCPD_neg_multiquadricKernel (d : ℕ) :
    Matrix.IsStrictlyCPD (RadialBasis.euclideanPolySubspace d 0)
      (-RadialBasis.multiquadricKernel 1 1 (E := EuclideanSpace ℝ (Fin d))) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨fun x y ↦ by simp [RadialBasis.multiquadricKernel_symm], fun N x hx c hc hann ↦ ?_⟩
  have hsum_c : ∑ a : Fin (N + 1), c a = 0 := by
    have h1 := hann (fun _ ↦ (1 : ℝ)) (RadialBasis.const_mem_euclideanPolySubspace d 0 1)
    simpa using h1
  have hker : ∀ a b : Fin (N + 1),
      (-RadialBasis.multiquadricKernel 1 1 (E := EuclideanSpace ℝ (Fin d))) (x a) (x b) =
        -(∫ t in Set.Ioi (0 : ℝ),
          t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) -
          2 * Real.sqrt Real.pi := by
    intro a b
    simp only [Pi.neg_apply]
    rw [integral_mq_laplace ‖x a - x b‖, RadialBasis.multiquadricKernel_def,
      RadialBasis.generalizedMultiquadric_one, RadialBasis.unnormalizedMultiquadric_one]
    have h1 : (1 : ℝ) ^ 2 + ‖x a - x b‖ ^ 2 = 1 + ‖x a - x b‖ ^ 2 := by ring
    rw [h1]
    ring
  let w : ℝ → ℝ := fun t ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-t)
  let Q : ℝ → ℝ := fun t ↦ ∑ a, ∑ b, c a * c b * RadialBasis.gaussianKernel t (x a) (x b)
  have hint_pair : ∀ a b : Fin (N + 1),
      IntegrableOn
        (fun t : ℝ ↦ c a * c b *
          (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))))
        (Set.Ioi 0) :=
    fun a b ↦ (integrableOn_mq_integrand ‖x a - x b‖).const_mul (c a * c b)
  have hintegrand_eq : ∀ t : ℝ,
      -(∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        c a * c b *
          (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2))))) =
      w t * Q t := by
    intro t
    have hkill :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), c a * c b * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t))) =
          0 := by
      have hfactor :
          (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), c a * c b * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t))) =
            (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t)) * ((∑ a, c a) * (∑ b, c b)) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hfactor, hsum_c]; ring
    dsimp [w, Q]
    have hexp :
        -(∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b *
            (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2))))) =
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) -
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hexp, hkill, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RadialBasis.gaussianKernel_def]
    calc c a * c b * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))
        = t ^ (-(3 / 2 : ℝ)) * (c a * c b * Real.exp (-t + -t * ‖x a - x b‖ ^ 2)) := by
            ring_nf
      _ = t ^ (-(3 / 2 : ℝ)) * Real.exp (-t) * (c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2)) := by
            rw [Real.exp_add]; ring
  have hquad :
      (∑ a, ∑ b, c a * c b *
        (-RadialBasis.multiquadricKernel 1 1 (E := EuclideanSpace ℝ (Fin d))) (x a) (x b)) =
        ∫ t in Set.Ioi (0 : ℝ), w t * Q t := by
    have h1 :
        (∑ a, ∑ b, c a * c b *
          (-RadialBasis.multiquadricKernel 1 1 (E := EuclideanSpace ℝ (Fin d))) (x a) (x b)) =
          -(∑ a, ∑ b, c a * c b *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) := by
      simp_rw [hker]
      have hsplit :
          (∑ a, ∑ b, c a * c b *
            (-(∫ t in Set.Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) -
              2 * Real.sqrt Real.pi)) =
          -(∑ a, ∑ b, c a * c b *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) -
            (2 * Real.sqrt Real.pi) * ((∑ a, c a) * (∑ b, c b)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hsplit, hsum_c]; ring
    have hterm_int : ∀ a b : Fin (N + 1),
        c a * c b *
          (∫ t in Set.Ioi (0 : ℝ),
            t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) =
        ∫ t in Set.Ioi (0 : ℝ),
          c a * c b *
            (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) :=
      fun a b ↦ (integral_const_mul _ _).symm
    have hinner : ∀ a : Fin (N + 1),
        (∑ b : Fin (N + 1),
          ∫ t in Set.Ioi (0 : ℝ),
            c a * c b *
              (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2))))) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ b : Fin (N + 1),
            c a * c b *
              (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))) :=
      fun a ↦ (integral_finset_sum_Ioi Finset.univ fun b _ ↦ hint_pair a b).symm
    rw [h1]
    simp_rw [hterm_int, hinner]
    rw [← integral_finset_sum_Ioi Finset.univ fun a _ ↦
      integrableOn_finset_sum_Ioi Finset.univ fun b _ ↦ hint_pair a b, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hintegrand_eq t
  rw [hquad]
  have hint_wQ : IntegrableOn (fun t : ℝ ↦ w t * Q t) (Set.Ioi 0) := by
    have h1 := integrableOn_finset_sum_Ioi Finset.univ fun a _ ↦
      integrableOn_finset_sum_Ioi Finset.univ fun b _ ↦ hint_pair a b
    have heq :
        (fun t : ℝ ↦ -(∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b *
            (t ^ (-(3 / 2 : ℝ)) * (Real.exp (-t) - Real.exp (-t * (1 + ‖x a - x b‖ ^ 2)))))) =
        fun t : ℝ ↦ w t * Q t := funext hintegrand_eq
    rw [← heq]; exact h1.neg
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_wQ).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have hw_pos : 0 < w t := by dsimp [w]; positivity
    have hQ_pos : 0 < Q t :=
      (Matrix.isStrictlyCPD_iff.mp (RadialBasis.isStrictlyCPD_bot_gaussianKernel htpos)).2
        N x hx c hc (by simp)
    exact mul_nonneg hw_pos.le hQ_pos.le
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support fun t : ℝ ↦ w t * Q t := by
      intro t ht
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      have hw_pos : 0 < w t := by dsimp [w]; positivity
      have hQ_pos : 0 < Q t :=
        (Matrix.isStrictlyCPD_iff.mp (RadialBasis.isStrictlyCPD_bot_gaussianKernel htpos)).2
          N x hx c hc (by simp)
      exact mul_ne_zero hw_pos.ne' hQ_pos.ne'
    rw [inter_eq_right.mpr hsub]; simp

/-- **Micchelli Invertibility Theorem for Multiquadrics**: for $m \ge 1$ pairwise distinct centers
$\xi_0, \dots, \xi_{m-1} \in \mathbb{R}^d$, the multiquadric interpolation matrix
$U_{i,j} = (1 + \|\xi_i - \xi_j\|_2^2)^{1/2}$ is invertible (`IsUnit U`). -/
theorem isUnit_vandermondeLike_unnormalizedMultiquadric {d m : ℕ} (hm : 1 ≤ m)
    {ξ : Fin m → EuclideanSpace ℝ (Fin d)} (hξ : Function.Injective ξ) :
    IsUnit (vandermondeLikeMatrix
      (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ j‖) ξ) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    vandermondeLikeMatrix
      (fun j : Fin (N + 1) ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ j‖) ξ
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    vandermondeLikeMatrix
      (fun j : Fin (N + 1) ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        (-RadialBasis.multiquadricKernel 1 1 (E := EuclideanSpace ℝ (Fin d))) x (ξ j)) ξ
  have hMU : ∀ i j : Fin (N + 1), M i j = -(2 * Real.sqrt Real.pi) * U i j := by
    intro i j
    simp only [M, U, vandermondeLikeMatrix_apply, Pi.neg_apply, RadialBasis.multiquadricKernel_def,
      RadialBasis.generalizedMultiquadric_one, RadialBasis.unnormalizedMultiquadric_one]
    ring
  have hM_cpd : ∀ c : Fin (N + 1) → ℝ, c ≠ 0 → ∑ i : Fin (N + 1), c i = 0 →
      0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * M i j := by
    intro c hc hsum0
    have hann : ∀ p ∈ RadialBasis.euclideanPolySubspace d 0, ∑ i, c i * p (ξ i) = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨α, rfl⟩ := hu
        have hα0 : α.1 = 0 := funext fun j ↦ by
          have hj : α.1 j ≤ ∑ r : Fin d, α.1 r :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hsum : ∑ r : Fin d, α.1 r ≤ 0 := by simpa [Finsupp.sum_fintype] using α.2
          simp only [Pi.zero_apply]
          omega
        simp [RadialBasis.euclideanMonomial_def, hα0, hsum0]
      | zero => simp
      | add u v _ _ hu hv => simp [mul_add, Finset.sum_add_distrib, hu, hv]
      | smul r u _ hu =>
        have hpull : (∑ i : Fin (N + 1), c i * (r • u) (ξ i)) =
            r * ∑ i : Fin (N + 1), c i * u (ξ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hpull, hu, mul_zero]
    exact (Matrix.isStrictlyCPD_iff.mp (isStrictlyCPD_neg_multiquadricKernel d)).2 N ξ hξ c hc hann
  let L : ((Fin (N + 1) → ℝ) × ℝ) →ₗ[ℝ] ((Fin (N + 1) → ℝ) × ℝ) :=
    { toFun := fun wlam ↦
        (fun i ↦ ∑ j : Fin (N + 1), M i j * wlam.1 j + wlam.2,
         ∑ j : Fin (N + 1), wlam.1 j)
      map_add' := fun a b ↦ by
        ext i <;> simp [mul_add, Finset.sum_add_distrib, add_add_add_comm]
      map_smul' := fun r a ↦ by
        ext i <;> simp [Finset.mul_sum, mul_left_comm, mul_add] }
  have hL_inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun ⟨w, lam⟩ hwl ↦ ?_
    have h1 : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), M i j * w j + lam = 0 :=
      congrFun (congrArg Prod.fst hwl)
    have h2 : ∑ j : Fin (N + 1), w j = 0 := congrArg Prod.snd hwl
    have hw0 : w = 0 := by
      by_contra hwne
      have hpos := hM_cpd w hwne h2
      have hquad0 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * w j * M i j = 0 := by
        have h0 : ∑ i : Fin (N + 1), w i * (∑ j : Fin (N + 1), M i j * w j + lam) = 0 := by
          simp [h1]
        have hexp :
            ∑ i : Fin (N + 1), w i * (∑ j : Fin (N + 1), M i j * w j + lam) =
              (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * w j * M i j) +
                lam * ∑ i : Fin (N + 1), w i := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hexp, h2, mul_zero, add_zero] at h0; exact h0
      linarith
    have hlam0 : lam = 0 := by
      have h0 := h1 0; rw [hw0] at h0; simpa using h0
    exact Prod.ext hw0 hlam0
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  obtain ⟨⟨w, lam⟩, hwl⟩ := hL_surj (0, 1)
  have hw_eq : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), M i j * w j + lam = 0 :=
    congrFun (congrArg Prod.fst hwl)
  have hw_sum : ∑ j : Fin (N + 1), w j = 1 := congrArg Prod.snd hwl
  let cpi : ℝ := 2 * Real.sqrt Real.pi
  have hcpi_pos : 0 < cpi := by
    dsimp [cpi]; have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos; positivity
  let mu : ℝ := lam / cpi
  have hUw : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), U i j * w j = mu := by
    intro i
    have hi := hw_eq i
    have hsum_M : ∑ j : Fin (N + 1), M i j * w j = -cpi * ∑ j : Fin (N + 1), U i j * w j := by
      simp_rw [hMU]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [cpi]; ring
    rw [hsum_M] at hi; dsimp [mu]; field_simp [hcpi_pos.ne']; linarith
  have hU_symm : ∀ i j : Fin (N + 1), U i j = U j i := fun i j ↦ by
    simp [U, RadialBasis.unnormalizedMultiquadric_def, norm_sub_rev]
  have hU_diag : ∀ i : Fin (N + 1), U i i = 1 := fun i ↦ by
    simp [U, RadialBasis.unnormalizedMultiquadric_def]
  have hmu_ge : 1 ≤ mu := by
    let e0 : Fin (N + 1) → ℝ := Pi.single 0 1
    let v : Fin (N + 1) → ℝ := fun j ↦ w j - e0 j
    have hv_sum : ∑ j : Fin (N + 1), v j = 0 := by simp [v, e0, Finset.sum_sub_distrib, hw_sum]
    have hv_nonpos : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * v j * U i j ≤ 0 := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hpos := hM_cpd v hv0 hv_sum
        have hrel :
            ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * v j * M i j =
              -cpi * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * v j * U i j := by
          simp_rw [hMU]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [cpi]; ring
        rw [hrel] at hpos; nlinarith
    have hexp_v :
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * v j * U i j) =
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * w j * U i j) -
            (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * (U i j * e0 j)) -
            (∑ i : Fin (N + 1), e0 i * ∑ j : Fin (N + 1), U i j * w j) +
            (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), e0 i * e0 j * U i j) := by
      dsimp [v]
      have hterm : ∀ i j : Fin (N + 1),
          (w i - e0 i) * (w j - e0 j) * U i j =
            w i * w j * U i j - w i * (U i j * e0 j) - e0 i * (U i j * w j) +
              e0 i * e0 j * U i j := fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hww : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * w j * U i j = mu := by
      have h1 :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * w j * U i j) =
            ∑ i : Fin (N + 1), w i * ∑ j : Fin (N + 1), U i j * w j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; simp_rw [hUw]; rw [← Finset.sum_mul, hw_sum, one_mul]
    have hwe : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), w i * (U i j * e0 j) = mu := by
      rw [Finset.sum_comm]
      have h1 :
          (∑ j : Fin (N + 1), ∑ i : Fin (N + 1), w i * (U i j * e0 j)) =
            ∑ j : Fin (N + 1), e0 j * ∑ i : Fin (N + 1), U j i * w i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hU_symm i j]; ring
      rw [h1]; simp_rw [hUw]
      refine (Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)).trans
        (by simp [e0])
      simp [e0, Pi.single_eq_of_ne hj]
    have hew : ∑ i : Fin (N + 1), e0 i * ∑ j : Fin (N + 1), U i j * w j = mu := by
      simp_rw [hUw]
      refine (Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)).trans
        (by simp [e0])
      simp [e0, Pi.single_eq_of_ne hi]
    have hee : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), e0 i * e0 j * U i j = 1 := by
      refine (Finset.sum_eq_single 0 (fun i _ hi ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ 0) h)).trans ?_
      · simp [e0, Pi.single_eq_of_ne hi]
      · refine (Finset.sum_eq_single 0 (fun j _ hj ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ 0) h)).trans ?_
        · simp [e0, Pi.single_eq_of_ne hj]
        · simp [e0, hU_diag 0]
    rw [hexp_v, hww, hwe, hew, hee] at hv_nonpos; linarith
  have hU_inj : Function.Injective U.mulVec := by
    change Function.Injective (Matrix.mulVecLin U)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hUc : U *ᵥ c = 0 := LinearMap.mem_ker.mp hc
    have hcsum : ∑ i : Fin (N + 1), c i = 0 := by
      have h0 : ∑ i : Fin (N + 1), w i * (U *ᵥ c) i = 0 := by simp [hUc]
      have hswap :
          (∑ i : Fin (N + 1), w i * (U *ᵥ c) i) =
            mu * ∑ j : Fin (N + 1), c j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∑ i : Fin (N + 1), w i * (U i j * c j) =
            c j * ∑ i : Fin (N + 1), U j i * w i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hU_symm i j]; ring
        rw [hcol, hUw j]; ring
      rw [hswap] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by linarith)
    by_contra hcne
    have hpos := hM_cpd c hcne hcsum
    have hMc0 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * M i j = 0 := by
      have h0 : ∑ i : Fin (N + 1), c i * (U *ᵥ c) i = 0 := by simp [hUc]
      have hrel :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * M i j) =
            -cpi * ∑ i : Fin (N + 1), c i * (U *ᵥ c) i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hMU i j]; ring
      rw [hrel, h0, mul_zero]
    linarith
  exact Matrix.mulVec_injective_iff_isUnit.mp hU_inj

/-- **Linear independence from invertible center evaluation**: if $\{f_0, \dots, f_{m-1}\}$ has an
invertible evaluation matrix $[f_j(\xi_i)]_{i,j < m}$ at nodes $\xi_i \in S$, then the
restrictions of $f_0, \dots, f_{m-1}$ to $S$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_of_isUnit_vandermondeLike_centers {X : Type*} {S : Set X} {m : ℕ}
    {f : ℕ → X → ℝ} {ξ : Fin m → X} (hξS : ∀ i : Fin m, ξ i ∈ S)
    (hU : IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ)) :
    LinearIndependent ℝ (fun j : Fin m ↦ fun x : S ↦ f j.1 x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hUc : (vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) ξ) *ᵥ c = 0 := by
    ext i
    have hi := congrFun hc ⟨ξ i, hξS i⟩
    simpa [Matrix.mulVec, dotProduct, vandermondeLikeMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hU (hUc.trans (Matrix.mulVec_zero _).symm))

/-! ### 2. Connectedness of Finitely Punctured Open Connected Domains ($d \ge 2$) -/

private lemma isPreconnected_iff_disjoint_open {X : Type*} [TopologicalSpace X] {S : Set X} :
    IsPreconnected S ↔
      ∀ U V : Set X, IsOpen U → IsOpen V → S ⊆ U ∪ V → Disjoint S (U ∩ V) → S ⊆ U ∨ S ⊆ V := by
  refine ⟨fun hS U V hU hV hsub hdisj ↦ ?_, fun h U V hU hV hsub hSU hSV ↦ ?_⟩
  · by_cases hSU : (S ∩ U).Nonempty
    · by_cases hSV : (S ∩ V).Nonempty
      · obtain ⟨x, hxS, hxUV⟩ := hS U V hU hV hsub hSU hSV
        exact absurd hxUV (Set.disjoint_left.mp hdisj hxS)
      · rw [not_nonempty_iff_eq_empty] at hSV
        left; intro x hx
        rcases hsub hx with hxU | hxV
        · exact hxU
        · exfalso; exact hSV.subset ⟨hx, hxV⟩
    · rw [not_nonempty_iff_eq_empty] at hSU
      right; intro x hx
      rcases hsub hx with hxU | hxV
      · exfalso; exact hSU.subset ⟨hx, hxU⟩
      · exact hxV
  · by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S (U ∩ V) := Set.disjoint_iff_inter_eq_empty.mpr hemp
    rcases h U V hU hV hsub hdisj with hU' | hV'
    · obtain ⟨x, hxS, hxV⟩ := hSV; exact hemp.subset ⟨hxS, hU' hxS, hxV⟩
    · obtain ⟨x, hxS, hxU⟩ := hSU; exact hemp.subset ⟨hxS, hxU, hV' hxS⟩

private lemma isConnected_ball_sdiff_singleton {d : ℕ} (hd : 2 ≤ d)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball p r \ {p}) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
  have hcompl_conn : IsConnected ({p}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
    isConnected_compl_singleton_of_one_lt_rank hrank p
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ p + (r / (2 * ‖x - p‖)) • (x - p)
  have hρ_cont : ContinuousOn ρ ({p}ᶜ) := by
    refine continuousOn_const.add
      (ContinuousOn.smul (f := fun x ↦ r / (2 * ‖x - p‖)) (g := fun x ↦ x - p) ?_
        (continuousOn_id.sub continuousOn_const))
    refine continuousOn_const.div (continuousOn_const.mul (continuous_norm.comp
      (continuous_id.sub continuous_const)).continuousOn) fun x hx ↦ ?_
    have hxp : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    positivity
  have hρ_mem : ∀ x ∈ ({p}ᶜ : Set (EuclideanSpace ℝ (Fin d))), ρ x ∈ Metric.ball p r \ {p} := by
    intro x hx
    have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hnorm : ‖ρ x - p‖ = r / 2 := by
      simp only [ρ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hpos_scale : 0 < r / (2 * ‖x - p‖) := by positivity
      rw [abs_of_pos hpos_scale]; field_simp [hxp_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, hnorm]; linarith
    · intro hEq; rw [hEq, sub_self, norm_zero] at hnorm; linarith
  let Sph : Set (EuclideanSpace ℝ (Fin d)) := ρ '' ({p}ᶜ)
  have hSph_sub : Sph ⊆ Metric.ball p r \ {p} := by
    rintro _ ⟨x, hx, rfl⟩; exact hρ_mem x hx
  have hSph_conn : IsConnected Sph := hcompl_conn.image ρ hρ_cont
  let seg : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun x t ↦ p + ((1 - t) + t * (r / (2 * ‖x - p‖))) • (x - p)
  have hseg_mem : ∀ x ∈ Metric.ball p r \ {p}, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      seg x t ∈ Metric.ball p r \ {p} := by
    intro x hx t ht
    have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.2)
    have hxp_lt : ‖x - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
    have hscale_pos : 0 < (1 - t) + t * (r / (2 * ‖x - p‖)) := by
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h2' : 0 < t * (r / (2 * ‖x - p‖)) :=
          mul_pos htpos (div_pos hr (mul_pos two_pos hxp_pos))
        linarith
    have hnorm : ‖seg x t - p‖ = (1 - t) * ‖x - p‖ + t * (r / 2) := by
      simp only [seg, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
      rw [add_mul]; congr 1; field_simp [hxp_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, hnorm]
      by_cases ht1 : t = 1
      · subst ht1; linarith
      · have h1 : (1 - t) * ‖x - p‖ < (1 - t) * r :=
          mul_lt_mul_of_pos_left hxp_lt (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1))
        have h2 : t * (r / 2) ≤ t * r := mul_le_mul_of_nonneg_left (by linarith) ht.1
        linarith
    · intro hEq
      rw [hEq, sub_self, norm_zero] at hnorm
      have hr2 : 0 < r / 2 := by linarith
      have h1 : 0 ≤ (1 - t) * ‖x - p‖ := mul_nonneg (sub_nonneg.mpr ht.2) hxp_pos.le
      have h2 : 0 ≤ t * (r / 2) := mul_nonneg ht.1 hr2.le
      by_cases ht1 : t = 1
      · subst ht1; linarith
      · have h1' : 0 < (1 - t) * ‖x - p‖ :=
          mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)) hxp_pos
        linarith
  refine ⟨hSph_conn.nonempty.mono hSph_sub, ?_⟩
  rw [isPreconnected_iff_disjoint_open]
  intro A B hA_open hB_open hsub hdisj
  rcases isPreconnected_iff_disjoint_open.mp hSph_conn.isPreconnected A B
    hA_open hB_open (hSph_sub.trans hsub) (hdisj.mono_left hSph_sub) with hSphA | hSphB
  · left; intro x hx
    have hcont_seg : Continuous (seg x) := by unfold seg; fun_prop
    have hseg_conn : IsPreconnected (seg x '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ hcont_seg.continuousOn
    have hseg_sub : seg x '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball p r \ {p} := by
      rintro _ ⟨t, ht, rfl⟩; exact hseg_mem x hx t ht
    rcases isPreconnected_iff_disjoint_open.mp hseg_conn A B hA_open hB_open
      (hseg_sub.trans hsub) (hdisj.mono_left hseg_sub) with hsegA | hsegB
    · exact hsegA ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [seg]⟩
    · exfalso
      have h1_mem : ρ x ∈ seg x '' Set.Icc (0 : ℝ) 1 :=
        ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [seg, ρ]⟩
      have h1_Sph : ρ x ∈ Sph := ⟨x, hx.2, rfl⟩
      exact Set.disjoint_left.mp hdisj (hSph_sub h1_Sph) ⟨hSphA h1_Sph, hsegB h1_mem⟩
  · right; intro x hx
    have hcont_seg : Continuous (seg x) := by unfold seg; fun_prop
    have hseg_conn : IsPreconnected (seg x '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ hcont_seg.continuousOn
    have hseg_sub : seg x '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball p r \ {p} := by
      rintro _ ⟨t, ht, rfl⟩; exact hseg_mem x hx t ht
    rcases isPreconnected_iff_disjoint_open.mp hseg_conn A B hA_open hB_open
      (hseg_sub.trans hsub) (hdisj.mono_left hseg_sub) with hsegA | hsegB
    · exfalso
      have h1_mem : ρ x ∈ seg x '' Set.Icc (0 : ℝ) 1 :=
        ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [seg, ρ]⟩
      have h1_Sph : ρ x ∈ Sph := ⟨x, hx.2, rfl⟩
      exact Set.disjoint_left.mp hdisj (hSph_sub h1_Sph) ⟨hsegA h1_mem, hSphB h1_Sph⟩
    · exact hsegB ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [seg]⟩

private lemma isConnected_sdiff_singleton_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (p : EuclideanSpace ℝ (Fin d)) :
    IsConnected (U \ {p}) := by
  by_cases hpU : p ∈ U
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hpU)
    have hball_sub : Metric.ball p r \ {p} ⊆ U \ {p} :=
      sdiff_subset_sdiff (Metric.ball_subset_closedBall.trans hr_sub) Subset.rfl
    have hball_conn := isConnected_ball_sdiff_singleton hd p hr_pos
    refine ⟨hball_conn.nonempty.mono hball_sub, ?_⟩
    rw [isPreconnected_iff_disjoint_open]
    intro A B hA_open hB_open hsub hdisj
    have hball_cases :=
      isPreconnected_iff_disjoint_open.mp hball_conn.isPreconnected A B
        hA_open hB_open (hball_sub.trans hsub) (hdisj.mono_left hball_sub)
    rcases hball_cases with hball_A | hball_B
    · left
      let A' : Set (EuclideanSpace ℝ (Fin d)) := A ∪ Metric.ball p r
      let B' : Set (EuclideanSpace ℝ (Fin d)) := B \ Metric.closedBall p (r / 2)
      have hA'_open : IsOpen A' := hA_open.union Metric.isOpen_ball
      have hB'_open : IsOpen B' := hB_open.sdiff Metric.isClosed_closedBall
      have hU_sub : U ⊆ A' ∪ B' := by
        intro x hxU
        by_cases hxp : x = p
        · subst hxp; exact Or.inl (Or.inr (Metric.mem_ball_self hr_pos))
        · rcases hsub ⟨hxU, hxp⟩ with hxA | hxB
          · exact Or.inl (Or.inl hxA)
          · right
            refine ⟨hxB, fun hx_cb ↦ ?_⟩
            have hx_ball : x ∈ Metric.ball p r \ {p} := by
              refine ⟨?_, hxp⟩
              rw [Metric.mem_ball] at *; rw [Metric.mem_closedBall] at hx_cb; linarith
            exact Set.disjoint_left.mp hdisj ⟨hxU, hxp⟩ ⟨hball_A hx_ball, hxB⟩
      have hAB'_disj : Disjoint U (A' ∩ B') := by
        rw [Set.disjoint_left]
        rintro x hxU ⟨hxA', hxB'⟩
        have hxp : x ≠ p := by
          rintro rfl; exact hxB'.2 (Metric.mem_closedBall_self (by linarith))
        rcases hxA' with hxA | hx_ball
        · exact Set.disjoint_left.mp hdisj ⟨hxU, hxp⟩ ⟨hxA, hxB'.1⟩
        · exact Set.disjoint_left.mp hdisj ⟨hxU, hxp⟩ ⟨hball_A ⟨hx_ball, hxp⟩, hxB'.1⟩
      rcases isPreconnected_iff_disjoint_open.mp hU_conn.isPreconnected A' B'
        hA'_open hB'_open hU_sub hAB'_disj with hUA' | hUB'
      · intro x hx
        rcases hUA' hx.1 with hxA | hx_ball
        · exact hxA
        · exact hball_A ⟨hx_ball, hx.2⟩
      · exfalso
        obtain ⟨x₀, hx₀⟩ := hball_conn.nonempty
        exact Set.disjoint_left.mp hAB'_disj (hball_sub hx₀).1
          ⟨Or.inl (hball_A hx₀), hUB' (hball_sub hx₀).1⟩
    · right
      let A' : Set (EuclideanSpace ℝ (Fin d)) := A \ Metric.closedBall p (r / 2)
      let B' : Set (EuclideanSpace ℝ (Fin d)) := B ∪ Metric.ball p r
      have hA'_open : IsOpen A' := hA_open.sdiff Metric.isClosed_closedBall
      have hB'_open : IsOpen B' := hB_open.union Metric.isOpen_ball
      have hU_sub : U ⊆ A' ∪ B' := by
        intro x hxU
        by_cases hxp : x = p
        · subst hxp; exact Or.inr (Or.inr (Metric.mem_ball_self hr_pos))
        · rcases hsub ⟨hxU, hxp⟩ with hxA | hxB
          · left
            refine ⟨hxA, fun hx_cb ↦ ?_⟩
            have hx_ball : x ∈ Metric.ball p r \ {p} := by
              refine ⟨?_, hxp⟩
              rw [Metric.mem_ball] at *; rw [Metric.mem_closedBall] at hx_cb; linarith
            exact Set.disjoint_left.mp hdisj ⟨hxU, hxp⟩ ⟨hxA, hball_B hx_ball⟩
          · exact Or.inr (Or.inl hxB)
      have hAB'_disj : Disjoint U (A' ∩ B') := by
        rw [Set.disjoint_left]
        rintro x hxU ⟨hxA', hxB'⟩
        have hxp : x ≠ p := by
          rintro rfl; exact hxA'.2 (Metric.mem_closedBall_self (by linarith))
        rcases hxB' with hxB | hx_ball
        · exact Set.disjoint_left.mp hdisj ⟨hxU, hxp⟩ ⟨hxA'.1, hxB⟩
        · exact Set.disjoint_left.mp hdisj ⟨hxU, hxp⟩ ⟨hxA'.1, hball_B ⟨hx_ball, hxp⟩⟩
      rcases isPreconnected_iff_disjoint_open.mp hU_conn.isPreconnected A' B'
        hA'_open hB'_open hU_sub hAB'_disj with hUA' | hUB'
      · exfalso
        obtain ⟨x₀, hx₀⟩ := hball_conn.nonempty
        exact Set.disjoint_left.mp hAB'_disj (hball_sub hx₀).1
          ⟨hUA' (hball_sub hx₀).1, Or.inl (hball_B hx₀)⟩
      · intro x hx
        rcases hUB' hx.1 with hxB | hx_ball
        · exact hxB
        · exact hball_B ⟨hx_ball, hx.2⟩
  · have heq : U \ {p} = U := by ext x; simp [hpU]
    rwa [heq]

/-- **Connectedness of finitely punctured open connected domains in $\mathbb{R}^d$ ($d \ge 2$)**:
removing any finite set $S$ from an open connected subset $\Omega \subseteq \mathbb{R}^d$ with
$d \ge 2$ leaves a connected open subset $\Omega \setminus S$. -/
theorem isConnected_sdiff_finset_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsConnected (Ω \ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hΩ_conn
  | @insert p s _ ih =>
    have hs_open : IsOpen (Ω \ (s : Set (EuclideanSpace ℝ (Fin d)))) :=
      hΩ_open.sdiff s.finite_toSet.isClosed
    have heq : Ω \ ((insert p s : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) =
        (Ω \ (s : Set (EuclideanSpace ℝ (Fin d)))) \ {p} := by
      ext x
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [heq]
    exact isConnected_sdiff_singleton_of_two_le hd hs_open ih p

end Papers.arxiv_2303_14074

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02988.Defs
public import Papers.arxiv_2301_02988.HaarMoments
public import Papers.arxiv_2301_02988.Lemma6
public import Papers.arxiv_2301_02988.SchattenAndNets

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2301_02988.Concentration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Theorem 1: Existence of `ε`-Randomizing Random Unitary Channels

This module proves **Theorem 1** (`main.tex:137-142, 277-282`, Eq. (8)) of `arXiv:2301.02988`
unconditionally under standard Lean axioms, together with the existential-in-`m` corollary for all
`ε > 0`, the rank lower bound explaining why `ε ≤ 1` is required for the universal-in-`m` reading
when `p > 2`, and concrete non-degenerate joint-hypothesis witnesses:

- `prob_epsRandomizing_p1`: Claim A (`p = 1` trace-norm randomization via Lemma 2, Lemma 6(i),
  and Lemma 7 / McDiarmid's inequality).
- `prob_epsRandomizing_pinf`: Claim B (`p = ∞` spectral-norm randomization via Beta(1, d-1)
  Chernoff concentration `haar_overlap_chernoff` and a `δ / (8 d)`-net over `N × N`).
- `theorem_1`: explicit universal constant `κ = 2048` valid for all `p ≥ 1`, `0 < ε ≤ 1`,
  `d ≥ 1`, and all `m ≥ (2048 / ε²) * d * log (10 * d^((p - 1) / p) / ε)`.
- `theorem_1_exists_card`: existential-in-`m` form valid for all `p ≥ 1`, `ε > 0`, `d ≥ 1`.
- `theorem_1_rank_lower_bound` & `theorem_1_large_eps_counterexample`: proof that any
  `ε`-randomizing `m`-unitary channel requires `d ≤ m * (ε + 1)^(p / (p - 1))`, showing that the
  universal-in-`m` reading fails for unrestricted `ε > 1` when `p > 2`.
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators Matrix Real NNReal ENNReal ComplexOrder
open Cslib.Quantum Matrix Matrix.OrderedSVD MeasureTheory ProbabilityTheory
open TauCeti TauCeti.Probability

/-! ### Spectral norm and density matrix helpers -/

/-- For a Hermitian matrix `H`, if `|⟪χ, H χ⟫| ≤ B` for every unit vector `χ`, then
`spectralOpNorm H ≤ B`. -/
private theorem spectralOpNorm_le_of_quad_form {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hquad : ∀ χ : EuclideanSpace ℂ (Fin d), ‖χ‖ = 1 →
      ‖inner ℂ χ (Matrix.toEuclideanLin H χ)‖ ≤ B) :
    spectralOpNorm H ≤ B := by
  have heig : ∀ i : Fin d, |hH.eigenvalues i| ≤ B := by
    intro i
    let e := hH.eigenvectorBasis i
    have he1 : ‖e‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hmv : Matrix.toEuclideanLin H e = (hH.eigenvalues i : ℂ) • e := by
      have h1 := hH.mulVec_eigenvectorBasis i
      ext k
      change (H *ᵥ e.ofLp) k = ((hH.eigenvalues i : ℂ) • e).ofLp k
      simpa [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply] using congrFun h1 k
    have hq := hquad e he1
    rw [hmv, inner_smul_right, inner_self_eq_norm_sq_to_K, he1, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs] at hq
    exact hq
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  have hsq : ‖Matrix.toEuclideanLin H x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [← hH.eigenvectorBasis.repr.norm_map (Matrix.toEuclideanLin H x),
      ← hH.eigenvectorBasis.repr.norm_map x, mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoeff : (hH.eigenvectorBasis.repr (Matrix.toEuclideanLin H x)).ofLp i =
        (hH.eigenvalues i : ℂ) * (hH.eigenvectorBasis.repr x).ofLp i := by
      rw [hH.eigenvectorBasis.repr_apply_apply, hH.eigenvectorBasis.repr_apply_apply]
      have hmv : Matrix.toEuclideanLin H (hH.eigenvectorBasis i) =
          (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
        have h1 := hH.mulVec_eigenvectorBasis i
        ext k
        change (H *ᵥ (hH.eigenvectorBasis i).ofLp) k = _
        simpa [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply] using congrFun h1 k
      have hadj : inner ℂ (hH.eigenvectorBasis i) (Matrix.toEuclideanLin H x) =
          inner ℂ (Matrix.toEuclideanLin H (hH.eigenvectorBasis i)) x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        change (H *ᵥ x.ofLp) ⬝ᵥ star (hH.eigenvectorBasis i).ofLp =
          x.ofLp ⬝ᵥ star (H *ᵥ (hH.eigenvectorBasis i).ofLp)
        rw [Matrix.star_mulVec, hH.eq, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [hadj, hmv, inner_smul_left, Complex.conj_ofReal]
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (heig i) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (mul_nonneg hB (norm_nonneg x)) hsq

/-- For any density matrix `ρ`, `spectralOpNorm (ρ - 𝟙_d / d) ≤ 1`. -/
private theorem spectralOpNorm_densityMatrix_sub_maxMixed_le_one {d : ℕ} (hd : 0 < d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    spectralOpNorm (ρ - maximallyMixedState d) ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hsum_eig : ∑ i : Fin d, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    simpa using (congrArg Complex.re htr).symm
  have heig_le1 : ∀ i : Fin d, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum_eig]
    exact Finset.single_le_sum (fun j _ => hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hHsub : (ρ - maximallyMixedState d).IsHermitian :=
    hH.sub (isDensityMatrix_maximallyMixedState hd).posSemidef.isHermitian
  refine spectralOpNorm_le_of_quad_form hHsub zero_le_one fun χ hχ => ?_
  have hmax : maximallyMixedState d = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [maximallyMixedState_eq_smul_one]; push_cast; rfl
  have hq : inner ℂ χ (Matrix.toEuclideanLin (ρ - maximallyMixedState d) χ) =
      ((∑ i : Fin d, (hH.eigenvalues i - (d : ℝ)⁻¹) *
        ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    have hρχ : Matrix.toEuclideanLin ρ χ =
        ∑ i : Fin d, ((hH.eigenvalues i : ℂ) * (hH.eigenvectorBasis.repr χ).ofLp i) •
          hH.eigenvectorBasis i := by
      have hdecomp := (hH.eigenvectorBasis.sum_repr' χ).symm
      conv_lhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hmv : Matrix.toEuclideanLin ρ (hH.eigenvectorBasis i) =
          (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
        have h1 := hH.mulVec_eigenvectorBasis i
        ext k
        change (ρ *ᵥ (hH.eigenvectorBasis i).ofLp) k = _
        simpa [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply] using congrFun h1 k
      rw [hmv, smul_smul, mul_comm, ← hH.eigenvectorBasis.repr_apply_apply]
    have hsub_lin : Matrix.toEuclideanLin (ρ - maximallyMixedState d) χ =
        Matrix.toEuclideanLin ρ χ - (((d : ℝ)⁻¹ : ℝ) : ℂ) • χ := by
      ext k
      change ((ρ - maximallyMixedState d) *ᵥ χ.ofLp) k = _
      rw [hmax, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hsub_lin, inner_sub_right, hρχ, inner_sum, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hχ, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one]
    have hsum_norm : ∑ i : Fin d, ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.repr.norm_map χ, hχ, one_pow]
    have hterm : ∀ i : Fin d,
        inner ℂ χ (((hH.eigenvalues i : ℂ) * (hH.eigenvectorBasis.repr χ).ofLp i) •
          hH.eigenvectorBasis i) =
        ((hH.eigenvalues i * ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [inner_smul_right]
      have hconj : inner ℂ χ (hH.eigenvectorBasis i) =
          (starRingEnd ℂ) ((hH.eigenvectorBasis.repr χ).ofLp i) := by
        rw [hH.eigenvectorBasis.repr_apply_apply]
        exact (inner_conj_symm (𝕜 := ℂ) χ (hH.eigenvectorBasis i)).symm
      rw [hconj, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    simp_rw [hterm]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_norm, mul_one]
    push_cast
    rfl
  rw [hq, Complex.norm_real, Real.norm_eq_abs]
  have hsum_norm : ∑ i : Fin d, ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.repr.norm_map χ, hχ, one_pow]
  have hd_inv_le : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  calc |∑ i : Fin d, (hH.eigenvalues i - (d : ℝ)⁻¹) *
          ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2|
      ≤ ∑ i : Fin d, |(hH.eigenvalues i - (d : ℝ)⁻¹) *
          ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, 1 * ‖(hH.eigenvectorBasis.repr χ).ofLp i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(hH.eigenvectorBasis.repr χ).ofLp i‖)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [abs_le]
        have hnn := hρ.posSemidef.eigenvalues_nonneg i
        have hle := heig_le1 i
        have hd_inv_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hd_pos.le
        constructor <;> linarith
    _ = 1 := by simp only [one_mul, hsum_norm]

/-- Spectral norm is bounded by Schatten `1`-norm (`‖A‖_∞ ≤ ‖A‖_1`). -/
private theorem spectralOpNorm_le_schattenNorm_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    spectralOpNorm A ≤ schattenNorm 1 A := by
  rw [schattenNorm_one]
  exact spectralOpNorm_le_nuclearNorm A

/-- Exact quadratic form of `Λ(φ) - 𝟙_d / d` at unit vector `ω`:
`⟪ω, (Λ(φ) - 𝟙_d / d) ω⟫ = (1 / d) * ((1 / m) ∑_j d |⟪ω, U_j φ⟫|² - 1)`. -/
private theorem inner_randomUnitaryChannel_sub_maxMixed {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    {φ ω : EuclideanSpace ℂ (Fin d)} (hω : ‖ω‖ = 1) :
    inner ℂ ω (Matrix.toEuclideanLin
        (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) ω) =
      ((((d : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m,
        (d : ℝ) * ‖inner ℂ ω (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ)‖ ^ 2 -
        1) : ℝ)) : ℂ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmax : maximallyMixedState d = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [maximallyMixedState_eq_smul_one]; push_cast; rfl
  have hlin : Matrix.toEuclideanLin
      (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) ω =
      (((m : ℝ)⁻¹ : ℝ) : ℂ) • (∑ j : Fin m,
        inner ℂ (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ) ω •
          Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ) -
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • ω := by
    ext i
    change ((randomUnitaryChannel U (pureState φ) - maximallyMixedState d) *ᵥ ω.ofLp) i = _
    rw [hmax, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
    congr 1
    simp only [randomUnitaryChannel_eq, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    congr 1
    · push_cast; rfl
    · rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      let v := Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ
      have hconj : ((U j : Matrix (Fin d) (Fin d) ℂ) * pureState φ *
          (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ) = pureState v := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply]
        have h1 : v.ofLp a = ∑ k : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) a k * φ.ofLp k := rfl
        have h2 : v.ofLp b = ∑ l : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) b l * φ.ofLp l := rfl
        rw [h1, h2, star_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [star_mul']; ring
      rw [hconj]
      simp only [Matrix.mulVec, dotProduct, pureState_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlin, inner_sub_right, inner_smul_right, inner_sum, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hω, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow,
    mul_one]
  have hterm : ∀ j : Fin m,
      inner ℂ ω (inner ℂ (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ) ω •
        Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ) =
      ((‖inner ℂ ω (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ)‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    let v := Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ
    rw [inner_smul_right]
    have hconj : inner ℂ v ω = (starRingEnd ℂ) (inner ℂ ω v) :=
      (inner_conj_symm (𝕜 := ℂ) v ω).symm
    rw [hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  rw [← Finset.mul_sum]
  field_simp

/-! ### Claim A (`p = 1` trace-norm) and Claim B (`p = ∞` spectral-norm) randomization -/

/-- Auxiliary numerical bound: `e² < 10`. -/
private theorem exp_two_lt_ten : Real.exp (2 : ℝ) < 10 := by
  have he1 : Real.exp (1 : ℝ) < 3 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

/-- **Claim A (`p = 1` trace-norm randomization)**:
For `d ≥ 2`, `0 < δ ≤ 1`, and `m ≥ (256 / δ²) * d * log (10 / δ)`, a Haar-random sequence
`(U_j)_{j=1}^m` fails to be `(p = 1, δ)`-randomizing with probability `< 1 / 4`. -/
private theorem prob_not_epsRandomizing_p1_lt {d m : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm_ge : (256 / δ ^ 2) * (d : ℝ) * Real.log (10 / δ) ≤ (m : ℝ)) :
    (Measure.pi fun _ : Fin m => unitaryHaarMeasure d).real
        {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          ¬ IsEpsRandomizing 1 δ (randomUnitaryChannel U)} < 1 / 4 := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge2 : (2 : ℝ) < Real.log (10 / δ) := by
    have h10 : Real.exp (2 : ℝ) < 10 / δ := by
      have he2 : Real.exp (2 : ℝ) < 10 := exp_two_lt_ten
      have hdiv : (10 : ℝ) ≤ 10 / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h10
  have hm_pos_r : (0 : ℝ) < m := by
    have h1 : 0 < (256 / δ ^ 2) * (d : ℝ) * Real.log (10 / δ) := by positivity
    linarith
  have hm : 0 < m := by exact_mod_cast hm_pos_r
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryGroup_pi_borelSpace d m
  let μProd : Measure (Fin m → Matrix.unitaryGroup (Fin d) ℂ) := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure μProd := inferInstance
  -- Take a `(δ / 2)`-net `N` of pure states with `|N| ≤ (10 / δ)^(2d)`.
  obtain ⟨N, hN_net, hN_card⟩ :=
    lemma_2_eps_net_le_one (d := d) (ε := δ / 2) (by linarith) (by linarith)
  have hN_card' : (N.card : ℝ) ≤ (10 / δ) ^ (2 * d) := by
    have : 5 / (δ / 2) = 10 / δ := by ring
    rwa [this] at hN_card
  have hN_props := (isPureStateEpsNet_iff d (δ / 2) N).mp hN_net
  -- If every net point satisfies `randomizingDeviation 1 φ U ≤ δ / 2`, then `U` is `δ`-randomizing.
  have hsub_bad :
      {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
        ¬ IsEpsRandomizing 1 δ (randomUnitaryChannel U)} ⊆
      ⋃ φ ∈ (N : Set (EuclideanSpace ℂ (Fin d))),
        {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ | δ / 2 < randomizingDeviation 1 φ U} := by
    intro U hU
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    apply hU
    refine isEpsRandomizing_randomUnitaryChannel_of_pureStates le_rfl hm U fun ψ hψ => ?_
    obtain ⟨φ, hφN, hdist⟩ := hN_props.2 ψ hψ
    have hnet_le : randomizingDeviation 1 φ U ≤ δ / 2 := hnot φ hφN
    rw [randomizingDeviation_eq] at hnet_le
    have hexp0 : ((1 : ℝ) - 1) / 1 = 0 := by norm_num
    rw [hexp0, Real.rpow_zero, div_one]
    have hdecomp : randomUnitaryChannel U (pureState ψ) - maximallyMixedState d =
        randomUnitaryChannel U (pureState ψ - pureState φ) +
          (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) := by
      rw [randomUnitaryChannel_sub]; abel
    rw [hdecomp]
    calc schattenNorm 1 (randomUnitaryChannel U (pureState ψ - pureState φ) +
            (randomUnitaryChannel U (pureState φ) - maximallyMixedState d))
        ≤ schattenNorm 1 (randomUnitaryChannel U (pureState ψ - pureState φ)) +
            schattenNorm 1 (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) :=
          schattenNorm_add_le le_rfl _ _
      _ ≤ schattenNorm 1 (pureState ψ - pureState φ) + δ / 2 :=
          add_le_add (schattenNorm_randomUnitaryChannel_le le_rfl hm U _) hnet_le
      _ ≤ δ / 2 + δ / 2 := add_le_add hdist le_rfl
      _ = δ := by ring
  -- Bound each net point's failure probability by `exp(-m * δ^2 / 32)` via Lemma 6(i) + Lemma 7.
  have hpoint : ∀ φ ∈ N,
      μProd.real {U | δ / 2 < randomizingDeviation 1 φ U} ≤
        Real.exp (-(m : ℝ) * δ ^ 2 / 32) := by
    intro φ hφN
    have hφ : ‖φ‖ = 1 := hN_props.1 φ hφN
    have hmean : ∫ U, randomizingDeviation 1 φ U ∂μProd ≤ δ / 4 := by
      have h6 := lemma_6_case_p1_r2 hd0 hm hφ
      have hdm : (d : ℝ) / (m : ℝ) ≤ (δ / 4) ^ 2 := by
        rw [div_le_iff₀ hm_pos_r]
        have h16 : (16 / δ ^ 2) * (d : ℝ) ≤ (256 / δ ^ 2) * (d : ℝ) * Real.log (10 / δ) := by
          have h16_pos : (0 : ℝ) < (16 / δ ^ 2) * (d : ℝ) := by positivity
          nlinarith [show (256 : ℝ) / δ ^ 2 * (d : ℝ) = 16 * ((16 / δ ^ 2) * (d : ℝ)) by ring]
        have h1 : (16 / δ ^ 2) * (d : ℝ) ≤ (m : ℝ) := le_trans h16 hm_ge
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (δ / 4))
        have hrew : (δ / 4) ^ 2 * ((16 / δ ^ 2) * (d : ℝ)) = (d : ℝ) := by
          have hδ_ne : δ ≠ 0 := hδ0.ne'
          field_simp; ring
        nlinarith
      calc ∫ U, randomizingDeviation 1 φ U ∂μProd
          ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) := h6
        _ ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt hdm
        _ = δ / 4 := Real.sqrt_sq (by linarith)
    have hsub_ev : {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          δ / 2 < randomizingDeviation 1 φ U} ⊆
        {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          δ / 4 ≤ randomizingDeviation 1 φ U - ∫ U', randomizingDeviation 1 φ U' ∂μProd} := by
      intro U hU
      dsimp only [Set.mem_ofPred_eq] at *
      linarith
    have hind : iIndepFun (fun (i : Fin m) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) => U i)
        μProd :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hmeas_dev : Measurable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
        randomizingDeviation 1 φ U) := by
      let P : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
        fun u => (u : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ
      have hP_cont : Continuous P :=
        (continuous_subtype_val.mul continuous_const).mul
          (continuous_star.comp continuous_subtype_val)
      have hchan_cont : Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
          randomUnitaryChannel U (pureState φ) - maximallyMixedState d) := by
        have hrew : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
            randomUnitaryChannel U (pureState φ) - maximallyMixedState d) =
            fun U => ((m : ℂ)⁻¹) • (∑ j : Fin m, P (U j)) - maximallyMixedState d := by
          funext U; rw [randomUnitaryChannel_eq]
        rw [hrew]
        exact ((continuous_const (y := ((m : ℂ)⁻¹))).smul (continuous_finsetSum _ fun j _ =>
          hP_cont.comp (continuous_apply j))).sub continuous_const
      have hdev_eq : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
          randomizingDeviation 1 φ U) =
          fun U => schattenNorm 1 (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) :=
        funext fun U => randomizingDeviation_eq 1 φ U
      rw [hdev_eq]
      exact ((continuous_schattenNorm (d := d) le_rfl).comp hchan_cont).measurable
    let c : Fin m → ℝ≥0 := fun _ => ⟨2 / (m : ℝ), by positivity⟩
    have hbd : ∀ (j : Fin m) (U U' : Fin m → Matrix.unitaryGroup (Fin d) ℂ),
        (∀ l, l ≠ j → U l = U' l) →
        |randomizingDeviation 1 φ U - randomizingDeviation 1 φ U'| ≤ (c j : ℝ) := by
      intro j U U' hdiff
      have h := bounded_diff_randomizingDeviation hm le_rfl hφ j U U' hdiff
      change |randomizingDeviation 1 φ U - randomizingDeviation 1 φ U'| ≤ 2 / (m : ℝ)
      simpa [div_one, Real.rpow_one] using h
    have hmcd := lemma_7_mcdiarmid_upper hind (fun i => (measurable_pi_apply i).aemeasurable)
      (fun U => randomizingDeviation 1 φ U) hmeas_dev c hbd (by linarith : 0 ≤ δ / 4)
    have hsum_c : ∑ i : Fin m, (c i : ℝ) ^ 2 = 4 / (m : ℝ) := by
      have hc : ∀ i : Fin m, (c i : ℝ) = 2 / (m : ℝ) := fun _ => rfl
      simp_rw [hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos_r.ne'
      field_simp; ring
    have hexp_eq : -2 * (δ / 4) ^ 2 / (∑ i : Fin m, (c i : ℝ) ^ 2) = -(m : ℝ) * δ ^ 2 / 32 := by
      rw [hsum_c]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos_r.ne'
      field_simp; ring
    rw [hexp_eq] at hmcd
    exact le_trans (measureReal_mono hsub_ev) hmcd
  -- Union bound over `N`.
  have hunion : μProd.real
      (⋃ φ ∈ (N : Set (EuclideanSpace ℂ (Fin d))),
        {U | δ / 2 < randomizingDeviation 1 φ U}) ≤
      ∑ φ ∈ N, μProd.real {U | δ / 2 < randomizingDeviation 1 φ U} := by
    exact measureReal_biUnion_finset_le N _
  have hsum_le : ∑ φ ∈ N, μProd.real {U | δ / 2 < randomizingDeviation 1 φ U} ≤
      (10 / δ) ^ (2 * d) * Real.exp (-(m : ℝ) * δ ^ 2 / 32) := by
    calc ∑ φ ∈ N, μProd.real {U | δ / 2 < randomizingDeviation 1 φ U}
        ≤ ∑ _φ ∈ N, Real.exp (-(m : ℝ) * δ ^ 2 / 32) := Finset.sum_le_sum hpoint
      _ = (N.card : ℝ) * Real.exp (-(m : ℝ) * δ ^ 2 / 32) := by simp
      _ ≤ (10 / δ) ^ (2 * d) * Real.exp (-(m : ℝ) * δ ^ 2 / 32) :=
          mul_le_mul_of_nonneg_right hN_card' (Real.exp_pos _).le
  have hpow_exp : (10 / δ) ^ (2 * d) = Real.exp ((2 * d : ℝ) * Real.log (10 / δ)) := by
    rw [mul_comm (2 * (d : ℝ)) (Real.log (10 / δ)), Real.exp_mul, Real.exp_log (by positivity),
      show (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hfinal_lt : (10 / δ) ^ (2 * d) * Real.exp (-(m : ℝ) * δ ^ 2 / 32) < 1 / 4 := by
    rw [hpow_exp, ← Real.exp_add]
    have hexp_le : (2 * d : ℝ) * Real.log (10 / δ) + -(m : ℝ) * δ ^ 2 / 32 ≤ -24 := by
      have hm_mul : 256 * (d : ℝ) * Real.log (10 / δ) ≤ (m : ℝ) * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg δ)
        have hrew : (256 / δ ^ 2) * (d : ℝ) * Real.log (10 / δ) * δ ^ 2 =
            256 * (d : ℝ) * Real.log (10 / δ) := by
          have hne : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ0).ne'
          field_simp
        linarith
      nlinarith
    have hexp24 : Real.exp (-24 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      have h1 : (4 : ℝ) < Real.exp (24 : ℝ) := by
        have := Real.add_one_le_exp (24 : ℝ)
        linarith
      exact one_div_lt_one_div_of_lt (by norm_num) h1
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr hexp_le) hexp24
  exact lt_of_le_of_lt
    (le_trans (measureReal_mono hsub_bad (measure_ne_top μProd _)) (le_trans hunion hsum_le))
    hfinal_lt

/-- **Claim B (`p = ∞` spectral-norm randomization)**:
For `d ≥ 2`, `0 < δ < d`, and `m ≥ (128 / min δ δ²) * d * log (20 * d / δ)`, a Haar-random
sequence `(U_j)_{j=1}^m` fails to satisfy
`∀ ψ, ‖ψ‖ = 1 → spectralOpNorm (randomUnitaryChannel U (pureState ψ) - 𝟙_d / d) ≤ δ / d`
with probability `< 1 / 4`. -/
private theorem prob_not_spectral_lt {d m : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδd : δ < (d : ℝ))
    (hm_ge : (128 / min δ (δ ^ 2)) * (d : ℝ) * Real.log (20 * (d : ℝ) / δ) ≤ (m : ℝ)) :
    (Measure.pi fun _ : Fin m => unitaryHaarMeasure d).real
        {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          ¬ (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
            spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
              δ / (d : ℝ))} < 1 / 4 := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmin_pos : 0 < min δ (δ ^ 2) := lt_min hδ0 (sq_pos_of_pos hδ0)
  have hlog_ge2 : (2 : ℝ) < Real.log (20 * (d : ℝ) / δ) := by
    have h20 : Real.exp (2 : ℝ) < 20 * (d : ℝ) / δ := by
      have he2 : Real.exp (2 : ℝ) < 10 := exp_two_lt_ten
      have hdiv : (20 : ℝ) < 20 * (d : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by nlinarith)
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h20
  have hm_pos_r : (0 : ℝ) < m := by
    have h1 : 0 < (128 / min δ (δ ^ 2)) * (d : ℝ) * Real.log (20 * (d : ℝ) / δ) := by positivity
    linarith
  have hm : 0 < m := by exact_mod_cast hm_pos_r
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  let μProd : Measure (Fin m → Matrix.unitaryGroup (Fin d) ℂ) := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure μProd := inferInstance
  -- Take a `η = δ / (8 d)`-net `N` of the unit sphere in `EuclideanSpace ℂ (Fin d)`.
  let η : ℝ≥0 := ⟨δ / (8 * (d : ℝ)), by positivity⟩
  have hη_pos : (0 : ℝ≥0) < η := by change (0 : ℝ) < δ / (8 * (d : ℝ)); positivity
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℂ (Fin d)) hη_pos.ne'
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))
    simp [Complex.finrank_real_complex] at h1
    omega
  rw [hdim] at hN_card
  have hN_card' : (N.card : ℝ) ≤ (20 * (d : ℝ) / δ) ^ (2 * d) := by
    have hbase : 1 + 2 / (η : ℝ) ≤ 20 * (d : ℝ) / δ := by
      change 1 + 2 / (δ / (8 * (d : ℝ))) ≤ 20 * (d : ℝ) / δ
      have h1 : 2 / (δ / (8 * (d : ℝ))) = 16 * (d : ℝ) / δ := by
        have hne : δ ≠ 0 := hδ0.ne'
        field_simp; ring
      rw [h1]
      have hle : (1 : ℝ) ≤ (d : ℝ) / δ := (one_le_div hδ0).mpr hδd.le
      linarith [show 20 * (d : ℝ) / δ = 4 * ((d : ℝ) / δ) + 16 * (d : ℝ) / δ by ring]
    exact le_trans hN_card (pow_le_pow_left₀ (by positivity) hbase (2 * d))
  -- If every pair `(φ, ω) ∈ N × N` has overlap deviation `≤ δ / 2`, then spectral norm `≤ δ / d`
  -- for all unit `ψ`.
  let badPair : EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d) →
      Set (Fin m → Matrix.unitaryGroup (Fin d) ℂ) := fun p =>
    {U | δ / 2 < |(m : ℝ)⁻¹ * ∑ j : Fin m,
      (d : ℝ) * ‖inner ℂ p.2 (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) p.1)‖ ^ 2 - 1|}
  have hsub_bad :
      {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
        ¬ (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
          spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
            δ / (d : ℝ))} ⊆
      ⋃ p ∈ ((N ×ˢ N : Finset _) : Set _), badPair p := by
    intro U hU
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_product, badPair, Set.mem_ofPred_eq,
      not_exists, not_lt] at hnot
    apply hU
    intro ψ hψ
    -- First, for every `φ ∈ N`, show `spectralOpNorm (Λ(φ) - 𝟙_d / d) ≤ (2 / 3) * (δ / d)`.
    have hnet_spec : ∀ φ ∈ N,
        spectralOpNorm (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) ≤
          2 / 3 * (δ / (d : ℝ)) := by
      intro φ hφN
      let H := randomUnitaryChannel U (pureState φ) - maximallyMixedState d
      have hφ1 : ‖φ‖ = 1 := by simpa [Metric.mem_sphere] using hN_sub hφN
      have hH : H.IsHermitian :=
        (isDensityMatrix_randomUnitaryChannel hm U
          (isDensityMatrix_pureState hφ1)).posSemidef.isHermitian.sub
          (isDensityMatrix_maximallyMixedState hd0).posSemidef.isHermitian
      have hstep : spectralOpNorm H ≤ δ / (2 * (d : ℝ)) + 2 * (η : ℝ) * spectralOpNorm H := by
        refine spectralOpNorm_le_of_quad_form hH
          (by positivity [spectralOpNorm_nonneg H]) fun χ hχ => ?_
        have hχ_mem : χ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
          simpa [Metric.mem_sphere] using hχ
        obtain ⟨ω, hωN, hdist⟩ := hN_cov hχ_mem
        have hω1 : ‖ω‖ = 1 := by simpa [Metric.mem_sphere] using hN_sub hωN
        have hnorm_diff : ‖χ - ω‖ ≤ (η : ℝ) := by
          have hed : dist χ ω ≤ (η : ℝ) := by
            simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using
              (show edist χ ω ≤ (η : ℝ≥0∞) from hdist)
          rwa [dist_eq_norm] at hed
        have hω_bound : ‖inner ℂ ω (Matrix.toEuclideanLin H ω)‖ ≤ δ / (2 * (d : ℝ)) := by
          rw [inner_randomUnitaryChannel_sub_maxMixed hd0 hm U hω1, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
          have hpair := hnot (φ, ω) ⟨hφN, hωN⟩
          have hmul := mul_le_mul_of_nonneg_left hpair (inv_nonneg.mpr hd_pos.le)
          linarith [show (d : ℝ)⁻¹ * (δ / 2) = δ / (2 * (d : ℝ)) by ring]
        have hquad_diff :
            ‖inner ℂ χ (Matrix.toEuclideanLin H χ) - inner ℂ ω (Matrix.toEuclideanLin H ω)‖ ≤
              2 * (η : ℝ) * spectralOpNorm H := by
          have hsplit : inner ℂ χ (Matrix.toEuclideanLin H χ) -
              inner ℂ ω (Matrix.toEuclideanLin H ω) =
              inner ℂ (χ - ω) (Matrix.toEuclideanLin H χ) +
                inner ℂ ω (Matrix.toEuclideanLin H (χ - ω)) := by
            rw [inner_sub_left, (Matrix.toEuclideanLin H).map_sub χ ω, inner_sub_right]; ring
          rw [hsplit]
          have hop := spectralOpNorm_eq_opNorm_toEuclideanLin H
          let T := (Matrix.toEuclideanLin H).toContinuousLinearMap
          have h1 : ‖inner ℂ (χ - ω) (Matrix.toEuclideanLin H χ)‖ ≤
              (η : ℝ) * spectralOpNorm H := by
            calc ‖inner ℂ (χ - ω) (Matrix.toEuclideanLin H χ)‖
                ≤ ‖χ - ω‖ * ‖Matrix.toEuclideanLin H χ‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
              _ ≤ (η : ℝ) * (‖T‖ * ‖χ‖) :=
                  mul_le_mul hnorm_diff (ContinuousLinearMap.le_opNorm T _)
                    (norm_nonneg _) (by positivity)
              _ = (η : ℝ) * spectralOpNorm H := by rw [hχ, mul_one, ← hop]
          have h2 : ‖inner ℂ ω (Matrix.toEuclideanLin H (χ - ω))‖ ≤
              (η : ℝ) * spectralOpNorm H := by
            calc ‖inner ℂ ω (Matrix.toEuclideanLin H (χ - ω))‖
                ≤ ‖ω‖ * ‖Matrix.toEuclideanLin H (χ - ω)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
              _ ≤ 1 * (‖T‖ * ‖χ - ω‖) := by
                  rw [hω1]
                  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T _) zero_le_one
              _ ≤ (η : ℝ) * spectralOpNorm H := by
                  rw [one_mul, ← hop, mul_comm]
                  exact mul_le_mul_of_nonneg_right hnorm_diff (spectralOpNorm_nonneg H)
          calc ‖inner ℂ (χ - ω) (Matrix.toEuclideanLin H χ) +
                  inner ℂ ω (Matrix.toEuclideanLin H (χ - ω))‖
              ≤ ‖inner ℂ (χ - ω) (Matrix.toEuclideanLin H χ)‖ +
                  ‖inner ℂ ω (Matrix.toEuclideanLin H (χ - ω))‖ := norm_add_le _ _
            _ ≤ (η : ℝ) * spectralOpNorm H + (η : ℝ) * spectralOpNorm H := add_le_add h1 h2
            _ = 2 * (η : ℝ) * spectralOpNorm H := by ring
        calc ‖inner ℂ χ (Matrix.toEuclideanLin H χ)‖
            = ‖(inner ℂ χ (Matrix.toEuclideanLin H χ) - inner ℂ ω (Matrix.toEuclideanLin H ω)) +
                inner ℂ ω (Matrix.toEuclideanLin H ω)‖ := by congr 1; ring
          _ ≤ ‖inner ℂ χ (Matrix.toEuclideanLin H χ) - inner ℂ ω (Matrix.toEuclideanLin H ω)‖ +
                ‖inner ℂ ω (Matrix.toEuclideanLin H ω)‖ := norm_add_le _ _
          _ ≤ 2 * (η : ℝ) * spectralOpNorm H + δ / (2 * (d : ℝ)) :=
              add_le_add hquad_diff hω_bound
          _ = δ / (2 * (d : ℝ)) + 2 * (η : ℝ) * spectralOpNorm H := add_comm _ _
      have h2η : 2 * (η : ℝ) ≤ 1 / 4 := by
        change 2 * (δ / (8 * (d : ℝ))) ≤ 1 / 4
        have : 2 * (δ / (8 * (d : ℝ))) = δ / (4 * (d : ℝ)) := by ring
        rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h34 : 3 / 4 * spectralOpNorm H ≤ δ / (2 * (d : ℝ)) := by
        nlinarith [spectralOpNorm_nonneg H]
      have hdiv : δ / (2 * (d : ℝ)) = 1 / 2 * (δ / (d : ℝ)) := by ring
      linarith
    -- Now approximate arbitrary unit `ψ` by `φ ∈ N`.
    have hψ_mem : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
      simpa [Metric.mem_sphere] using hψ
    obtain ⟨φ, hφN, hdist⟩ := hN_cov hψ_mem
    have hφ1 : ‖φ‖ = 1 := by simpa [Metric.mem_sphere] using hN_sub hφN
    have hnorm_diff : ‖ψ - φ‖ ≤ δ / (8 * (d : ℝ)) := by
      have hed : dist ψ φ ≤ (η : ℝ) := by
        simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using
          (show edist ψ φ ≤ (η : ℝ≥0∞) from hdist)
      rwa [dist_eq_norm] at hed
    have hdecomp : randomUnitaryChannel U (pureState ψ) - maximallyMixedState d =
        randomUnitaryChannel U (pureState ψ - pureState φ) +
          (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) := by
      rw [randomUnitaryChannel_sub]; abel
    have hspec_add : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
        spectralOpNorm (A + B) ≤ spectralOpNorm A + spectralOpNorm B := fun A B => by
      rw [spectralOpNorm_eq_opNorm_toEuclideanLin, spectralOpNorm_eq_opNorm_toEuclideanLin,
        spectralOpNorm_eq_opNorm_toEuclideanLin]
      have hadd : (Matrix.toEuclideanLin (A + B)).toContinuousLinearMap =
          (Matrix.toEuclideanLin A).toContinuousLinearMap +
            (Matrix.toEuclideanLin B).toContinuousLinearMap := by
        ext x i
        change ((A + B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i + (B *ᵥ x.ofLp) i
        rw [Matrix.add_mulVec, Pi.add_apply]
      rw [hadd]
      exact norm_add_le _ _
    have hdiff_spec : spectralOpNorm (randomUnitaryChannel U (pureState ψ - pureState φ)) ≤
        1 / 4 * (δ / (d : ℝ)) := by
      calc spectralOpNorm (randomUnitaryChannel U (pureState ψ - pureState φ))
          ≤ schattenNorm 1 (randomUnitaryChannel U (pureState ψ - pureState φ)) :=
            spectralOpNorm_le_schattenNorm_one _
        _ ≤ schattenNorm 1 (pureState ψ - pureState φ) :=
            schattenNorm_randomUnitaryChannel_le le_rfl hm U _
        _ ≤ 2 * ‖ψ - φ‖ := schattenNorm_one_pureState_sub_le hψ hφ1
        _ ≤ 2 * (δ / (8 * (d : ℝ))) := by linarith
        _ = 1 / 4 * (δ / (d : ℝ)) := by ring
    rw [hdecomp]
    calc spectralOpNorm (randomUnitaryChannel U (pureState ψ - pureState φ) +
            (randomUnitaryChannel U (pureState φ) - maximallyMixedState d))
        ≤ spectralOpNorm (randomUnitaryChannel U (pureState ψ - pureState φ)) +
            spectralOpNorm (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) :=
          hspec_add _ _
      _ ≤ 1 / 4 * (δ / (d : ℝ)) + 2 / 3 * (δ / (d : ℝ)) :=
          add_le_add hdiff_spec (hnet_spec φ hφN)
      _ ≤ δ / (d : ℝ) := by linarith [div_pos hδ0 hd_pos]
  -- Bound each pair `(φ, ω) ∈ N × N` via `haar_overlap_chernoff`.
  have hpair_prob : ∀ p ∈ N ×ˢ N,
      μProd.real (badPair p) ≤ 2 * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16) := by
    rintro ⟨φ, ω⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hφN, hωN⟩
    have hφ1 : ‖φ‖ = 1 := by simpa [Metric.mem_sphere] using hN_sub hφN
    have hω1 : ‖ω‖ = 1 := by simpa [Metric.mem_sphere] using hN_sub hωN
    have hsub_le : badPair (φ, ω) ⊆
        {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          δ / 2 ≤ |(m : ℝ)⁻¹ * ∑ j : Fin m,
            (d : ℝ) * ‖inner ℂ ω (Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ)‖ ^ 2 -
            1|} := fun U (hU : δ / 2 < _) => le_of_lt hU
    have hch := haar_overlap_chernoff hd hm hω1 hφ1 (t := δ / 2) (by linarith)
    have hmin_ge : min δ (δ ^ 2) / 4 ≤ min (δ / 2) ((δ / 2) ^ 2) := by
      refine le_min ?_ ?_
      · exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by linarith)
      · have h1 : min δ (δ ^ 2) / 4 ≤ δ ^ 2 / 4 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith [show (δ / 2) ^ 2 = δ ^ 2 / 4 by ring]
    have hexp_le : -(m : ℝ) * min (δ / 2) ((δ / 2) ^ 2) / 4 ≤ -(m : ℝ) * min δ (δ ^ 2) / 16 := by
      have := mul_le_mul_of_nonneg_left hmin_ge hm_pos_r.le
      linarith
    exact le_trans (measureReal_mono hsub_le)
      (le_trans hch (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)))
  -- Union bound over `N ×ˢ N`.
  have hunion : μProd.real (⋃ p ∈ ((N ×ˢ N : Finset _) : Set _), badPair p) ≤
      ∑ p ∈ N ×ˢ N, μProd.real (badPair p) :=
    measureReal_biUnion_finset_le (N ×ˢ N) badPair
  have hsum_le : ∑ p ∈ N ×ˢ N, μProd.real (badPair p) ≤
      2 * (20 * (d : ℝ) / δ) ^ (4 * d) * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16) := by
    have hcard_prod : ((N ×ˢ N).card : ℝ) ≤ (20 * (d : ℝ) / δ) ^ (4 * d) := by
      rw [Finset.card_product, Nat.cast_mul, ← sq]
      calc (N.card : ℝ) ^ 2 ≤ ((20 * (d : ℝ) / δ) ^ (2 * d)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN_card' 2
        _ = (20 * (d : ℝ) / δ) ^ (4 * d) := by rw [← pow_mul]; congr 1; ring
    calc ∑ p ∈ N ×ˢ N, μProd.real (badPair p)
        ≤ ∑ _p ∈ N ×ˢ N, 2 * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16) :=
          Finset.sum_le_sum hpair_prob
      _ = ((N ×ˢ N).card : ℝ) * (2 * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16)) := by simp
      _ = 2 * ((N ×ˢ N).card : ℝ) * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16) := by ring
      _ ≤ 2 * (20 * (d : ℝ) / δ) ^ (4 * d) * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16) := by
          gcongr
  have hpow_exp : (20 * (d : ℝ) / δ) ^ (4 * d) =
      Real.exp ((4 * d : ℝ) * Real.log (20 * (d : ℝ) / δ)) := by
    rw [mul_comm (4 * (d : ℝ)) (Real.log (20 * (d : ℝ) / δ)), Real.exp_mul,
      Real.exp_log (by positivity),
      show (4 * d : ℝ) = ((4 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hfinal_lt :
      2 * (20 * (d : ℝ) / δ) ^ (4 * d) * Real.exp (-(m : ℝ) * min δ (δ ^ 2) / 16) < 1 / 4 := by
    rw [mul_assoc, hpow_exp, ← Real.exp_add]
    have hexp_le : (4 * d : ℝ) * Real.log (20 * (d : ℝ) / δ) +
        -(m : ℝ) * min δ (δ ^ 2) / 16 ≤ -16 := by
      have hm_mul : 128 * (d : ℝ) * Real.log (20 * (d : ℝ) / δ) ≤ (m : ℝ) * min δ (δ ^ 2) := by
        have := mul_le_mul_of_nonneg_right hm_ge hmin_pos.le
        have hrew : (128 / min δ (δ ^ 2)) * (d : ℝ) * Real.log (20 * (d : ℝ) / δ) *
            min δ (δ ^ 2) = 128 * (d : ℝ) * Real.log (20 * (d : ℝ) / δ) := by
          have hne : min δ (δ ^ 2) ≠ 0 := hmin_pos.ne'
          field_simp
        linarith
      nlinarith
    have hexp16 : 2 * Real.exp (-16 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      have h1 : (8 : ℝ) < Real.exp (16 : ℝ) := by
        have := Real.add_one_le_exp (16 : ℝ)
        linarith
      rw [div_lt_div_iff₀ (Real.exp_pos 16) (by norm_num)]
      linarith
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)) hexp16
  exact lt_of_le_of_lt
    (le_trans (measureReal_mono hsub_bad (measure_ne_top μProd _)) (le_trans hunion hsum_le))
    hfinal_lt

/-! ### Theorem 1 (`main.tex:137-142, 277-282`, Eq. (8)) -/

/-- Auxiliary: `α ≤ 2 ^ α` for all `1 ≤ α`. -/
private theorem le_two_rpow_of_one_le {α : ℝ} (hα : 1 ≤ α) : α ≤ (2 : ℝ) ^ α := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (2 : ℝ) ^ α = Real.exp (α * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [h1]
  have h2 : 1 + α * Real.log 2 + (α * Real.log 2) ^ 2 / 2 ≤ Real.exp (α * Real.log 2) := by
    have hu : 0 ≤ α * Real.log 2 := mul_nonneg (by linarith) (by linarith)
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, div_one, Nat.cast_mul] at hsum
    linarith
  have h3 : α * Real.log 2 ≥ α / 2 := by nlinarith
  have h4 : (α * Real.log 2) ^ 2 / 2 ≥ α ^ 2 / 8 := by nlinarith
  have h5 : 1 + α / 2 + α ^ 2 / 8 - α = (α - 2) ^ 2 / 8 + 1 / 2 := by ring
  nlinarith [sq_nonneg (α - 2)]

/-- **Theorem 1 (`main.tex:137-142, 277-282`, Eq. (8))**:
With explicit universal constant `κ = 2048`, for every `p ≥ 1`, `0 < ε ≤ 1`, dimension `d ≥ 1`,
and every sample size
`m ≥ (2048 / ε²) * d * log (10 * d^((p - 1) / p) / ε)`,
there exists a random unitary channel `Λ(ρ) = (1 / m) ∑_{j=1}^m U_j ρ U_jᴴ` that is
`ε`-randomizing with respect to the Schatten `p`-norm. -/
theorem theorem_1 {p ε : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d m : ℕ} (hd : 1 ≤ d)
    (hm_ge : (2048 / ε ^ 2) * (d : ℝ) *
      Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤ (m : ℝ)) :
    ∃ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      IsEpsRandomizing p ε (randomUnitaryChannel U) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hd0 : 0 < d := hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_rpow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((p - 1) / p) :=
    Real.one_le_rpow hd_ge1 (div_nonneg (by linarith) hp0.le)
  have hlog_ge2 : (2 : ℝ) < Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
    have h10 : Real.exp (2 : ℝ) < 10 * (d : ℝ) ^ ((p - 1) / p) / ε := by
      have he2 : Real.exp (2 : ℝ) < 10 := exp_two_lt_ten
      have hnum : (10 : ℝ) ≤ 10 * (d : ℝ) ^ ((p - 1) / p) := by linarith
      have hdiv : (10 : ℝ) ≤ 10 * (d : ℝ) ^ ((p - 1) / p) / ε :=
        (le_div_iff₀ hε0).mpr (by nlinarith)
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h10
  have hm_pos_r : (0 : ℝ) < m := by
    have h1 : 0 < (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
      positivity
    linarith
  have hm : 0 < m := by exact_mod_cast hm_pos_r
  -- Case 0: `d = 1` is trivial since every `1 × 1` density matrix equals `𝟙_1`.
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨fun _ => 1, (isEpsRandomizing_iff p ε _).mpr
      ⟨isCPT_randomUnitaryChannel hm _, fun ρ hρ => ?_⟩⟩
    have hρ1 : ρ = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi hj
      have htr := hρ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag_apply] using htr
    have hmax1 : maximallyMixedState 1 = 1 := by
      rw [maximallyMixedState_eq_smul_one]; norm_num
    have hchan1 : randomUnitaryChannel (fun _ : Fin m => (1 : Matrix.unitaryGroup (Fin 1) ℂ)) 1 =
        1 := by
      have hhm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [randomUnitaryChannel_eq]
      simp only [OneMemClass.coe_one, Matrix.mul_one, Matrix.conjTranspose_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ hhm, one_smul]
    rw [hρ1, hchan1, hmax1, sub_self, schattenNorm_zero hp0]
    positivity
  have hd2 : 2 ≤ d := by omega
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  let μProd : Measure (Fin m → Matrix.unitaryGroup (Fin d) ℂ) := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure μProd := inferInstance
  -- Case 1: `p = 1`.
  by_cases hp1 : p = 1
  · subst hp1
    have hge_A : (256 / ε ^ 2) * (d : ℝ) * Real.log (10 / ε) ≤ (m : ℝ) := by
      have h1 : (10 * (d : ℝ) ^ (((1 : ℝ) - 1) / 1) / ε) = 10 / ε := by simp
      rw [h1] at hm_ge hlog_ge2
      have h0 : 0 ≤ (d : ℝ) * Real.log (10 / ε) := by positivity
      have h256 : 256 / ε ^ 2 ≤ 2048 / ε ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
      nlinarith
    have hprob := prob_not_epsRandomizing_p1_lt hd2 hε0 hε1 hge_A
    by_contra hno
    push Not at hno
    have huniv : {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
        ¬ IsEpsRandomizing 1 ε (randomUnitaryChannel U)} = Set.univ := by
      ext U; simp [hno U]
    rw [huniv] at hprob
    simp [Measure.real, μProd, measure_univ] at hprob
    linarith
  -- Case 2: `2 ≤ p`.
  by_cases hp2 : 2 ≤ p
  · have hεd : ε < (d : ℝ) := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    have hlog_le : Real.log (20 * (d : ℝ) / ε) ≤
        2 * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
      have hexp_ge : (1 : ℝ) / 2 ≤ (p - 1) / p := by
        rw [div_le_div_iff₀ (by norm_num) hp0]; linarith
      have hd_half : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ ((p - 1) / p) :=
        Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp_ge
      have hbase_le : 20 * (d : ℝ) / ε ≤ (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ^ 2 := by
        have hsq_half : (10 * (d : ℝ) ^ (1 / 2 : ℝ) / ε) ^ 2 = 100 * (d : ℝ) / ε ^ 2 := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul hd_pos.le]
          norm_num
        have hpow_le : (10 * (d : ℝ) ^ (1 / 2 : ℝ) / ε) ^ 2 ≤
            (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by linarith) hε0.le) 2
        have h20_le : 20 * (d : ℝ) / ε ≤ 100 * (d : ℝ) / ε ^ 2 := by
          rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
          nlinarith [mul_pos hd_pos hε0]
        linarith
      calc Real.log (20 * (d : ℝ) / ε)
          ≤ Real.log ((10 * (d : ℝ) ^ ((p - 1) / p) / ε) ^ 2) :=
            Real.log_le_log (by positivity) hbase_le
        _ = 2 * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
            rw [Real.log_pow]; norm_num
    have hmin_eq : min ε (ε ^ 2) = ε ^ 2 := min_eq_right (by nlinarith)
    have hge_B : (128 / min ε (ε ^ 2)) * (d : ℝ) * Real.log (20 * (d : ℝ) / ε) ≤ (m : ℝ) := by
      rw [hmin_eq]
      have h1 : (128 / ε ^ 2) * (d : ℝ) * Real.log (20 * (d : ℝ) / ε) ≤
          (256 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (128 / ε ^ 2) * (d : ℝ))
        linarith [show (128 / ε ^ 2) * (d : ℝ) * (2 * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε)) =
          (256 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) by ring]
      have h2 : (256 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤
          (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
        have hpos : 0 ≤ (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by positivity
        have h256 : 256 / ε ^ 2 ≤ 2048 / ε ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
        nlinarith
      linarith
    have hprob := prob_not_spectral_lt hd2 hε0 hεd hge_B
    have hexists : ∃ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
          spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
            ε / (d : ℝ) := by
      by_contra hno
      push Not at hno
      have huniv : {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          ¬ (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
            spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
              ε / (d : ℝ))} = Set.univ := by
        ext U; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h; obtain ⟨ψ, hψ, hlt⟩ := hno U; exact not_le.mpr hlt (h ψ hψ)
      rw [huniv] at hprob
      simp [Measure.real, μProd, measure_univ] at hprob
      linarith only [hprob]
    obtain ⟨U, hU⟩ := hexists
    refine ⟨U, isEpsRandomizing_randomUnitaryChannel_of_pureStates hp hm U fun ψ hψ => ?_⟩
    have hsch := schattenNorm_le_dim_rpow_mul_spectralOpNorm hp
      (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d)
    have hmul := le_trans hsch
      (mul_le_mul_of_nonneg_left (hU ψ hψ) (Real.rpow_nonneg hd_pos.le _))
    have hrew : (d : ℝ) ^ (1 / p) * (ε / (d : ℝ)) = ε / (d : ℝ) ^ ((p - 1) / p) := by
      have hd1_rpow : (d : ℝ) = (d : ℝ) ^ (1 / p) * (d : ℝ) ^ ((p - 1) / p) := by
        rw [← Real.rpow_add hd_pos]
        have : 1 / p + (p - 1) / p = 1 := by field_simp; ring
        rw [this, Real.rpow_one]
      have hne2 : (d : ℝ) ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
      rw [mul_div_assoc', div_eq_div_iff hd_pos.ne' hne2]
      linear_combination -ε * hd1_rpow
    rwa [hrew] at hmul
  -- Case 3: `1 < p < 2`. Interpolate Claim A (`δ₁ = ε / 2`) with Claim B (`δ_∞ = ε * 2^(1/(p-1))`).
  have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hp_lt2 : p < 2 := not_le.mp hp2
  let δ₁ : ℝ := ε / 2
  let α : ℝ := 1 / (p - 1)
  let δ_inf : ℝ := ε * (2 : ℝ) ^ α
  have hα_gt1 : 1 < α := (one_lt_div (by linarith)).mpr (by linarith)
  have h2α_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_gt1.le
  have h2α_ge_α : α ≤ (2 : ℝ) ^ α := le_two_rpow_of_one_le hα_gt1.le
  -- Claim A applies with `δ₁ = ε / 2`.
  have hge_A : (256 / δ₁ ^ 2) * (d : ℝ) * Real.log (10 / δ₁) ≤ (m : ℝ) := by
    have hlog20 : Real.log (10 / δ₁) ≤ 2 * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
      have hbase : 10 / δ₁ ≤ (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ^ 2 := by
        have h1 : 10 / δ₁ = 20 / ε := by dsimp only [δ₁]; ring
        rw [h1]
        have h2 : (10 / ε) ^ 2 ≤ (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by linarith) hε0.le) 2
        have h3 : 20 / ε ≤ (10 / ε) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
          nlinarith
        linarith
      calc Real.log (10 / δ₁)
          ≤ Real.log ((10 * (d : ℝ) ^ ((p - 1) / p) / ε) ^ 2) :=
            Real.log_le_log (by positivity) hbase
        _ = 2 * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
            rw [Real.log_pow]; norm_num
    have hcoeff : 256 / δ₁ ^ 2 = 1024 / ε ^ 2 := by dsimp only [δ₁]; ring
    rw [hcoeff]
    have hmul := mul_le_mul_of_nonneg_left hlog20 (by positivity : 0 ≤ (1024 / ε ^ 2) * (d : ℝ))
    linarith [show (1024 / ε ^ 2) * (d : ℝ) * (2 * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε)) =
      (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) by ring]
  have hprob_A := prob_not_epsRandomizing_p1_lt hd2 (by dsimp only [δ₁]; linarith)
    (by dsimp only [δ₁]; linarith) hge_A
  -- Helper: from `p = 1` (`δ₁`) and `p = ∞` (`δ_inf / d`), conclude `IsEpsRandomizing p ε`.
  have hinterp : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      IsEpsRandomizing 1 δ₁ (randomUnitaryChannel U) →
      (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
        spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
          δ_inf / (d : ℝ)) →
      IsEpsRandomizing p ε (randomUnitaryChannel U) := by
    intro U hA hB
    refine isEpsRandomizing_randomUnitaryChannel_of_pureStates hp hm U fun ψ hψ => ?_
    let M := randomUnitaryChannel U (pureState ψ) - maximallyMixedState d
    have hM1 : schattenNorm 1 M ≤ δ₁ := by
      have h := hA.schattenNorm_le (isDensityMatrix_pureState hψ)
      simpa using h
    have hMinf : spectralOpNorm M ≤ δ_inf / (d : ℝ) := hB ψ hψ
    have hint := schattenNorm_le_one_rpow_mul_spectralOpNorm_rpow hp M
    have hmul : schattenNorm 1 M ^ (1 / p) * spectralOpNorm M ^ ((p - 1) / p) ≤
        δ₁ ^ (1 / p) * (δ_inf / (d : ℝ)) ^ ((p - 1) / p) :=
      mul_le_mul
        (Real.rpow_le_rpow (schattenNorm_nonneg 1 M) hM1 (by positivity))
        (Real.rpow_le_rpow (spectralOpNorm_nonneg M) hMinf (div_nonneg (by linarith) hp0.le))
        (Real.rpow_nonneg (spectralOpNorm_nonneg M) _)
        (Real.rpow_nonneg (by dsimp only [δ₁]; positivity) _)
    have hcancel : δ₁ ^ (1 / p) * (δ_inf / (d : ℝ)) ^ ((p - 1) / p) =
        ε / (d : ℝ) ^ ((p - 1) / p) := by
      dsimp only [δ₁, δ_inf, α]
      rw [Real.div_rpow hε0.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.div_rpow (by positivity) hd_pos.le,
        Real.mul_rpow hε0.le (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp2 : 1 / (p - 1) * ((p - 1) / p) = 1 / p := by
        have hne : p - 1 ≠ 0 := by linarith
        field_simp
      rw [hexp2]
      have h2ne : (2 : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hdne : (d : ℝ) ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
      have hε_comb : ε ^ (1 / p) * ε ^ ((p - 1) / p) = ε := by
        rw [← Real.rpow_add hε0]
        have : 1 / p + (p - 1) / p = 1 := by field_simp; ring
        rw [this, Real.rpow_one]
      calc ε ^ (1 / p) / (2 : ℝ) ^ (1 / p) *
            (ε ^ ((p - 1) / p) * (2 : ℝ) ^ (1 / p) / (d : ℝ) ^ ((p - 1) / p))
          = (ε ^ (1 / p) * ε ^ ((p - 1) / p)) * ((2 : ℝ) ^ (1 / p) / (2 : ℝ) ^ (1 / p)) /
              (d : ℝ) ^ ((p - 1) / p) := by ring
        _ = ε / (d : ℝ) ^ ((p - 1) / p) := by rw [hε_comb, div_self h2ne, mul_one]
    exact le_trans hint (hmul.trans_eq hcancel)
  -- Subcase 3a: `d ≤ δ_inf` — `spectralOpNorm ≤ 1 ≤ δ_inf / d` holds automatically.
  by_cases hd_le : (d : ℝ) ≤ δ_inf
  · have hexists_A : ∃ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        IsEpsRandomizing 1 δ₁ (randomUnitaryChannel U) := by
      by_contra hno
      push Not at hno
      have huniv : {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
          ¬ IsEpsRandomizing 1 δ₁ (randomUnitaryChannel U)} = Set.univ := by
        ext U; simp [hno U]
      rw [huniv] at hprob_A
      simp [Measure.real, μProd, measure_univ] at hprob_A
      linarith
    obtain ⟨U, hU⟩ := hexists_A
    refine ⟨U, hinterp U hU fun ψ hψ => ?_⟩
    have h1 := spectralOpNorm_densityMatrix_sub_maxMixed_le_one hd0
      (isDensityMatrix_randomUnitaryChannel hm U (isDensityMatrix_pureState hψ))
    have h2 : (1 : ℝ) ≤ δ_inf / (d : ℝ) := (one_le_div hd_pos).mpr hd_le
    linarith
  -- Subcase 3b: `δ_inf < d` — apply Claim B with `δ_inf`, union-bound failure prob `< 1/2`.
  push Not at hd_le
  have hδinf_pos : 0 < δ_inf := by dsimp only [δ_inf]; positivity
  have hlog_B : Real.log (20 * (d : ℝ) / δ_inf) ≤
      2 * α * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
    let t : ℝ := (p - 1) / p
    have ht_pos : 0 < t := div_pos (by linarith) hp0
    have h1t_gt2 : (2 : ℝ) < 1 / t := by
      dsimp only [t]
      rw [one_div_div]
      have : p - 1 < p / 2 := by linarith
      exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have h1t_le2α : 1 / t ≤ 2 * α := by
      dsimp only [t, α]
      rw [one_div_div, mul_one_div]
      exact div_le_div_of_nonneg_right hp_lt2.le (by linarith)
    have hpow_ge : 20 * (d : ℝ) / δ_inf ≤ (10 * (d : ℝ) ^ t / ε) ^ (1 / t) := by
      rw [show 10 * (d : ℝ) ^ t / ε = (10 / ε) * (d : ℝ) ^ t by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_pos.le t),
        ← Real.rpow_mul hd_pos.le, mul_one_div_cancel ht_pos.ne', Real.rpow_one]
      have h10_ge : (10 / ε) ^ (2 : ℝ) ≤ (10 / ε) ^ (1 / t) :=
        Real.rpow_le_rpow_of_exponent_le (by
          rw [one_le_div hε0]; linarith) h1t_gt2.le
      have h10_sq : (10 / ε) ^ (2 : ℝ) = 100 / ε ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]; norm_num
      have hδ_gt : ε ≤ δ_inf := by dsimp only [δ_inf]; nlinarith
      have h20_le : 20 / δ_inf ≤ 100 / ε ^ 2 := by
        rw [div_le_div_iff₀ hδinf_pos (sq_pos_of_pos hε0)]
        nlinarith
      have hstep : 20 / δ_inf ≤ (10 / ε) ^ (1 / t) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hstep hd_pos.le
      linarith [show 20 / δ_inf * (d : ℝ) = 20 * (d : ℝ) / δ_inf by ring]
    calc Real.log (20 * (d : ℝ) / δ_inf)
        ≤ Real.log ((10 * (d : ℝ) ^ t / ε) ^ (1 / t)) := Real.log_le_log (by positivity) hpow_ge
      _ = (1 / t) * Real.log (10 * (d : ℝ) ^ t / ε) := Real.log_rpow (by positivity) (1 / t)
      _ ≤ (2 * α) * Real.log (10 * (d : ℝ) ^ t / ε) :=
          mul_le_mul_of_nonneg_right h1t_le2α (by linarith)
  have hge_B : (128 / min δ_inf (δ_inf ^ 2)) * (d : ℝ) * Real.log (20 * (d : ℝ) / δ_inf) ≤
      (m : ℝ) := by
    have hcoeff : (128 / min δ_inf (δ_inf ^ 2)) * (2 * α) ≤ 256 / ε ^ 2 := by
      have hmin_ge : ε ^ 2 * α ≤ min δ_inf (δ_inf ^ 2) := by
        refine le_min ?_ ?_
        · dsimp only [δ_inf]
          have h1 : ε ^ 2 ≤ ε := by nlinarith
          have h2 := mul_le_mul h1 h2α_ge_α (by linarith) hε0.le
          exact h2
        · dsimp only [δ_inf]
          rw [mul_pow]
          have h1 : α ≤ ((2 : ℝ) ^ α) ^ 2 := by nlinarith [h2α_ge_α, h2α_ge2]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      have hdiv : 128 / min δ_inf (δ_inf ^ 2) ≤ 128 / (ε ^ 2 * α) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hmin_ge
      have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 2 * α)
      have hrew : 128 / (ε ^ 2 * α) * (2 * α) = 256 / ε ^ 2 := by
        have hα_ne : α ≠ 0 := by linarith
        have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε0).ne'
        field_simp; ring
      linarith
    have h1 : (128 / min δ_inf (δ_inf ^ 2)) * (d : ℝ) * Real.log (20 * (d : ℝ) / δ_inf) ≤
        ((128 / min δ_inf (δ_inf ^ 2)) * (2 * α)) * (d : ℝ) *
          Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_B
        (by positivity : 0 ≤ (128 / min δ_inf (δ_inf ^ 2)) * (d : ℝ))
      linarith
    have h2 : ((128 / min δ_inf (δ_inf ^ 2)) * (2 * α)) * (d : ℝ) *
        Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤
        (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by
      have hpos : 0 ≤ (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) := by positivity
      have hle : (128 / min δ_inf (δ_inf ^ 2)) * (2 * α) ≤ 2048 / ε ^ 2 := by
        have : 256 / ε ^ 2 ≤ 2048 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
        linarith
      nlinarith
    linarith
  have hprob_B := prob_not_spectral_lt hd2 hδinf_pos hd_le hge_B
  -- Both events hold simultaneously with probability `> 1 / 2 > 0`.
  have hexists_AB : ∃ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      IsEpsRandomizing 1 δ₁ (randomUnitaryChannel U) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
        spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
          δ_inf / (d : ℝ)) := by
    by_contra hno
    push Not at hno
    let badA := {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
      ¬ IsEpsRandomizing 1 δ₁ (randomUnitaryChannel U)}
    let badB := {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ |
      ¬ (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
        spectralOpNorm (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
          δ_inf / (d : ℝ))}
    have huniv : badA ∪ badB = Set.univ := by
      ext U
      simp only [Set.mem_union, badA, badB, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hA : IsEpsRandomizing 1 δ₁ (randomUnitaryChannel U)
      · right
        intro hB
        obtain ⟨ψ, hψ, hlt⟩ := hno U hA
        exact not_le.mpr hlt (hB ψ hψ)
      · exact Or.inl hA
    have h1 : (1 : ℝ) = μProd.real (badA ∪ badB) := by
      rw [huniv]; simp [Measure.real, μProd, measure_univ]
    have h2 : μProd.real (badA ∪ badB) ≤ μProd.real badA + μProd.real badB :=
      measureReal_union_le badA badB
    have hA_lt : μProd.real badA < 1 / 4 := hprob_A
    have hB_lt : μProd.real badB < 1 / 4 := hprob_B
    linarith only [h1, h2, hA_lt, hB_lt]
  obtain ⟨U, hA, hB⟩ := hexists_AB
  exact ⟨U, hinterp U hA hB⟩

/-- **Theorem 1 (existential-in-`m` form for all `ε > 0`)**:
For every `p ≥ 1`, every `ε > 0`, and every `d ≥ 1`, there exists `m ≥ 1` satisfying
`m ≥ (2048 / ε²) * d * log (10 * d^((p - 1) / p) / ε)` and an `m`-unitary CPT channel that is
`ε`-randomizing with respect to the Schatten `p`-norm. -/
theorem theorem_1_exists_card {p ε : ℝ} (hp : 1 ≤ p) (hε0 : 0 < ε) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (m : ℕ) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ),
      1 ≤ m ∧
      (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤ (m : ℝ) ∧
      IsEpsRandomizing p ε (randomUnitaryChannel U) := by
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε0 zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let B' : ℝ := (2048 / ε' ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε')
  let m : ℕ := Nat.ceil B'
  have hm' : B' ≤ (m : ℝ) := Nat.le_ceil B'
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hd_rpow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((p - 1) / p) :=
    Real.one_le_rpow hd_ge1 (div_nonneg (by linarith) hp0.le)
  have hlog'_pos : 0 < Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε') := by
    refine Real.log_pos ?_
    rw [one_lt_div hε'0]
    linarith
  have hm1 : 1 ≤ m := by
    have hB'_pos : 0 < B' := by dsimp only [B']; positivity
    have hm_pos_r : (0 : ℝ) < m := lt_of_lt_of_le hB'_pos hm'
    exact Nat.succ_le_of_lt (by exact_mod_cast hm_pos_r)
  obtain ⟨U, hU⟩ := theorem_1 hp hε'0 hε'1 hd hm'
  refine ⟨m, U, hm1, ?_, ?_⟩
  · have hlog_le : Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤
        Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε') :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hε'0 hε'_le)
    have hcoeff_le : 2048 / ε ^ 2 ≤ 2048 / ε' ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hε'0)
        (pow_le_pow_left₀ hε'0.le hε'_le 2)
    have hB_le : (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤ B' := by
      dsimp only [B']
      calc (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε)
          ≤ (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε') :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ (2048 / ε' ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε') := by
            have : 0 ≤ (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε') := by positivity
            nlinarith
    exact le_trans hB_le hm'
  · exact (isEpsRandomizing_iff p ε _).mpr ⟨hU.cpt, fun ρ hρ =>
      le_trans (hU.schattenNorm_le hρ)
        (div_le_div_of_nonneg_right hε'_le (Real.rpow_nonneg (Nat.cast_nonneg d) _))⟩

/-! ### Rank Lower Bound Explaining the `ε ≤ 1` Scope of Theorem 1 -/

/-- **Rank lower bound for `ε`-randomizing random unitary channels (`p > 1`)**:
Any `m`-unitary channel that is `ε`-randomizing in Schatten `p`-norm (`p > 1`) necessarily
satisfies `d ≤ m * (ε + 1)^(p / (p - 1))`. -/
theorem theorem_1_rank_lower_bound {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {p ε : ℝ} (hp : 1 < p) (hε0 : 0 < ε)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : IsEpsRandomizing p ε (randomUnitaryChannel U)) :
    (d : ℝ) ≤ (m : ℝ) * (ε + 1) ^ (p / (p - 1)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let φ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hφ : ‖φ‖ = 1 := by simp [φ]
  let ρ := randomUnitaryChannel U (pureState φ)
  have hρ : IsDensityMatrix ρ :=
    isDensityMatrix_randomUnitaryChannel hm U (isDensityMatrix_pureState hφ)
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  -- Step 1: Upper bound `‖ρ‖_p ≤ (ε + 1) / d^((p - 1) / p)`.
  have hρ_p_le : schattenNorm p ρ ≤ (ε + 1) / (d : ℝ) ^ ((p - 1) / p) := by
    have h1 := hU.schattenNorm_le (isDensityMatrix_pureState hφ)
    have hmax_p : schattenNorm p (maximallyMixedState d) = 1 / (d : ℝ) ^ ((p - 1) / p) := by
      have hsing1 : singVal (1 : Matrix (Fin d) (Fin d) ℂ) = fun _ => (1 : ℝ) := by
        refine singVal_eq_of_svd_factorization (1 : Matrix (Fin d) (Fin d) ℂ) (fun _ => 1)
          (fun _ => zero_le_one) (fun _ _ _ => le_rfl) 1 1 ?_
        ext i j
        simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Matrix.one_apply, rectDiag_apply, Fin.ext_iff]
        by_cases hij : (i : ℕ) = (j : ℕ) <;> simp [hij]
      have hnorm1 : schattenNorm p (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℝ) ^ (1 / p) := by
        rw [schattenNorm_def, hsing1]
        simp [Real.one_rpow]
      rw [maximallyMixedState_eq_smul_one, schattenNorm_smul hp0, hnorm1, norm_inv,
        Complex.norm_natCast]
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have h1 : (d : ℝ) ^ (1 / p) = (d : ℝ) * (d : ℝ) ^ (-((p - 1) / p)) := by
        conv_rhs => lhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]
        congr 1; field_simp; ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul, Real.rpow_neg hd_pos.le, one_div]
    have htri : schattenNorm p ρ ≤
        schattenNorm p (ρ - maximallyMixedState d) + schattenNorm p (maximallyMixedState d) := by
      have hsplit : ρ = (ρ - maximallyMixedState d) + maximallyMixedState d := by abel
      conv_lhs => rw [hsplit]
      exact schattenNorm_add_le hp.le _ _
    calc schattenNorm p ρ
        ≤ ε / (d : ℝ) ^ ((p - 1) / p) + 1 / (d : ℝ) ^ ((p - 1) / p) := by
          linarith [h1, hmax_p]
      _ = (ε + 1) / (d : ℝ) ^ ((p - 1) / p) := by ring
  -- Step 2: `ρ` has rank at most `m`, hence at most `m` nonzero eigenvalues.
  have hrank : ρ.rank ≤ m := by
    let vecs : Fin m → EuclideanSpace ℂ (Fin d) :=
      fun j => Matrix.toEuclideanLin (U j : Matrix (Fin d) (Fin d) ℂ) φ
    have hrange : LinearMap.range (Matrix.toEuclideanLin ρ) ≤
        Submodule.span ℂ (Set.range vecs) := by
      rintro y ⟨x, rfl⟩
      have hρx : Matrix.toEuclideanLin ρ x =
          (((m : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j : Fin m, inner ℂ (vecs j) x • vecs j := by
        ext i
        change (ρ *ᵥ x.ofLp) i = _
        simp only [ρ, randomUnitaryChannel_eq, Matrix.smul_mulVec, Matrix.sum_mulVec,
          Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        congr 1
        · push_cast; rfl
        · rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconj : (U j : Matrix (Fin d) (Fin d) ℂ) * pureState φ *
              (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ = pureState (vecs j) := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply]
            have h1 : (vecs j).ofLp a =
                ∑ k : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) a k * φ.ofLp k := rfl
            have h2 : (vecs j).ofLp b =
                ∑ l : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) b l * φ.ofLp l := rfl
            rw [h1, h2, star_sum, Finset.sum_mul]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            simp only [star_mul']; ring
          rw [hconj]
          simp only [Matrix.mulVec, dotProduct, pureState_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      rw [hρx]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hspan_le : Module.finrank ℂ (Submodule.span ℂ (Set.range vecs)) ≤ m := by
      have h1 := finrank_span_le_card (R := ℂ) (Set.range vecs)
      have h2 : (Set.range vecs).toFinset.card ≤ m := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      exact h1.trans h2
    exact le_trans (Submodule.finrank_mono hrange) hspan_le
  -- Step 3: Let `S = {i : Fin d | hH.eigenvalues i ≠ 0}`; then `S.card ≤ ρ.rank ≤ m`.
  let S : Finset (Fin d) := Finset.univ.filter fun i => hH.eigenvalues i ≠ 0
  have hS_card : S.card ≤ m := by
    have hS_le_rank : S.card ≤ ρ.rank := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      have hsub : Submodule.span ℂ (Set.range fun i : S => hH.eigenvectorBasis i.1) ≤
          LinearMap.range (Matrix.toEuclideanLin ρ) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        have hne : (hH.eigenvalues i : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2
        refine ⟨(hH.eigenvalues i : ℂ)⁻¹ • hH.eigenvectorBasis i, ?_⟩
        rw [map_smul]
        have hmv : Matrix.toEuclideanLin ρ (hH.eigenvectorBasis i) =
            (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
          have h1 := hH.mulVec_eigenvectorBasis i
          ext k
          change (ρ *ᵥ (hH.eigenvectorBasis i).ofLp) k = _
          simpa [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply] using congrFun h1 k
        rw [hmv, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have hli : LinearIndependent ℂ (fun i : S => hH.eigenvectorBasis i.1) :=
        hH.eigenvectorBasis.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      have hfin : Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun i : S => hH.eigenvectorBasis i.1)) = S.card := by
        rw [finrank_span_eq_card hli, Fintype.card_coe]
      exact hfin ▸ Submodule.finrank_mono hsub
    exact le_trans hS_le_rank hrank
  -- Step 4: Hölder on `S`: `1 = ∑ λ_i ≤ |S|^((p-1)/p) * (∑ λ_i^p)^(1/p) ≤ m^((p-1)/p) * ‖ρ‖_p`.
  have hsum_S : ∑ i ∈ S, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hfull : ∑ i : Fin d, hH.eigenvalues i = 1 := by
      simpa using (congrArg Complex.re htr).symm
    rw [← hfull]
    exact Finset.sum_filter_ne_zero Finset.univ
  let q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp only [q]
    have h1 : p - 1 ≠ 0 := by linarith
    field_simp; ring
  have hholder := Real.inner_le_Lp_mul_Lq S (fun i => hH.eigenvalues i) (fun _ => (1 : ℝ)) hconj
  simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hholder
  have h1_le : (1 : ℝ) ≤ schattenNorm p ρ * (m : ℝ) ^ ((p - 1) / p) := by
    rw [hsum_S] at hholder
    have hLp : (∑ i ∈ S, |hH.eigenvalues i| ^ p) ^ (1 / p) ≤ schattenNorm p ρ := by
      have hpow := schattenNorm_rpow_eq_sum_abs_eigenvalues_rpow hp0 hH
      have hsum_le : ∑ i ∈ S, |hH.eigenvalues i| ^ p ≤ schattenNorm p ρ ^ p := by
        rw [hpow]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) p
      have hr := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) p) hsum_le
        (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (schattenNorm_nonneg p ρ),
        mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    have hLq : (S.card : ℝ) ^ (1 / q) ≤ (m : ℝ) ^ ((p - 1) / p) := by
      have hq_eq : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp
      rw [hq_eq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_card)
        (div_nonneg (by linarith) hp0.le)
    calc (1 : ℝ) ≤ (∑ i ∈ S, |hH.eigenvalues i| ^ p) ^ (1 / p) * (S.card : ℝ) ^ (1 / q) := hholder
      _ ≤ schattenNorm p ρ * (m : ℝ) ^ ((p - 1) / p) :=
          mul_le_mul hLp hLq (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg p ρ)
  -- Combine `1 ≤ ‖ρ‖_p * m^((p-1)/p) ≤ ((ε + 1) / d^((p-1)/p)) * m^((p-1)/p)`.
  have hcomb : (d : ℝ) ^ ((p - 1) / p) ≤ (ε + 1) * (m : ℝ) ^ ((p - 1) / p) := by
    have hmul := mul_le_mul_of_nonneg_right hρ_p_le (Real.rpow_nonneg hm_pos.le ((p - 1) / p))
    have h2 : (1 : ℝ) ≤ (ε + 1) / (d : ℝ) ^ ((p - 1) / p) * (m : ℝ) ^ ((p - 1) / p) :=
      le_trans h1_le hmul
    rw [div_mul_eq_mul_div, one_le_div (Real.rpow_pos_of_pos hd_pos _)] at h2
    exact h2
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hcomb
    (div_nonneg hp0.le (by linarith) : 0 ≤ p / (p - 1))
  rw [← Real.rpow_mul hd_pos.le,
    Real.mul_rpow (by linarith : 0 ≤ ε + 1) (Real.rpow_nonneg hm_pos.le _),
    ← Real.rpow_mul hm_pos.le] at hrpow
  have hcancel : (p - 1) / p * (p / (p - 1)) = 1 := by
    have hne : p - 1 ≠ 0 := by linarith
    field_simp
  rw [hcancel, Real.rpow_one, Real.rpow_one, mul_comm] at hrpow
  exact hrpow

/-- **Counterexample to the universal-in-`m` reading of Theorem 1 for unrestricted `ε > 1`**:
For any universal constant `κ > 0` and any threshold `D : ℕ`, taking `p = 3`, `d ≥ max D 2`
sufficiently large, `ε = √d > 1`, and
`m = max 1 ⌈(κ / ε²) * d * log (10 * d^((p - 1)/p) / ε)⌉`, the sample-size lower bound of
Eq. (8) holds yet no `m`-unitary channel is `ε`-randomizing in Schatten `3`-norm (since
`m * (ε + 1)^(3/2) < d`, violating `theorem_1_rank_lower_bound`). -/
theorem theorem_1_large_eps_counterexample {κ : ℝ} (hκ : 0 < κ) (D : ℕ) :
    ∃ (d m : ℕ) (ε : ℝ),
      D ≤ d ∧ 1 ≤ d ∧ 1 ≤ m ∧ 1 < ε ∧
      (κ / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ (((3 : ℝ) - 1) / 3) / ε) ≤ (m : ℝ) ∧
      ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        ¬ IsEpsRandomizing 3 ε (randomUnitaryChannel U) := by
  let C : ℝ := (1 + 10 * κ) * 4 + 1
  let d : ℕ := max D (Nat.ceil (C ^ 12) + 2)
  have hdD : D ≤ d := le_max_left _ _
  have hd2 : 2 ≤ d := by
    have : 2 ≤ Nat.ceil (C ^ 12) + 2 := Nat.le_add_left 2 _
    exact le_trans this (le_max_right _ _)
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd_gt_C12 : C ^ 12 < (d : ℝ) := by
    have h1 : Nat.ceil (C ^ 12) + 2 ≤ d := le_max_right _ _
    have h2 : C ^ 12 ≤ (Nat.ceil (C ^ 12) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (C ^ 12) : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast h1
    linarith
  let ε : ℝ := Real.sqrt d
  have hε_gt1 : 1 < ε := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  have hε_pos : 0 < ε := by linarith
  have hε_sq : ε ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  let B : ℝ := (κ / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ (((3 : ℝ) - 1) / 3) / ε)
  have hε_rpow : ε = (d : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow d
  have harg_eq : 10 * (d : ℝ) ^ (((3 : ℝ) - 1) / 3) / ε = 10 * (d : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [hε_rpow]
    have hdiv : (d : ℝ) ^ (((3 : ℝ) - 1) / 3) / (d : ℝ) ^ ((1 : ℝ) / 2) =
        (d : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_sub hd_pos]
      congr 1; norm_num
    rw [mul_div_assoc, hdiv]
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd16_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.one_le_rpow hd_ge1 (by norm_num)
  have hB_eq : B = κ * Real.log (10 * (d : ℝ) ^ ((1 : ℝ) / 6)) := by
    dsimp only [B]
    rw [harg_eq, hε_sq, div_mul_cancel₀ _ hd_pos.ne']
  have hB_nn : 0 ≤ B := by
    rw [hB_eq]
    exact mul_nonneg hκ.le (Real.log_nonneg (by linarith))
  have hB_le : B ≤ 10 * κ * (d : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [hB_eq]
    have hlog : Real.log (10 * (d : ℝ) ^ ((1 : ℝ) / 6)) ≤ 10 * (d : ℝ) ^ ((1 : ℝ) / 6) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 10 * (d : ℝ) ^ ((1 : ℝ) / 6))
      linarith
    have := mul_le_mul_of_nonneg_left hlog hκ.le
    linarith
  let m : ℕ := max 1 (Nat.ceil B)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_ge : B ≤ (m : ℝ) := by
    have : Nat.ceil B ≤ m := le_max_right _ _
    exact le_trans (Nat.le_ceil B) (by exact_mod_cast this)
  have hm_le : (m : ℝ) ≤ (1 + 10 * κ) * (d : ℝ) ^ ((1 : ℝ) / 6) := by
    have hm_ceil : (m : ℝ) ≤ max 1 (B + 1) := by
      rcases le_total 1 (Nat.ceil B) with h | h
      · have : m = Nat.ceil B := max_eq_right h
        rw [this]
        have := Nat.ceil_lt_add_one hB_nn
        exact le_max_of_le_right this.le
      · have : m = 1 := max_eq_left h
        rw [this, Nat.cast_one]
        exact le_max_left (1 : ℝ) (B + 1)
    have hm_le1 : (m : ℝ) ≤ 1 + B := by
      rcases le_max_iff.mp (hm_ceil) with h1 | h2
      · linarith
      · exact by linarith
    calc (m : ℝ) ≤ 1 + 10 * κ * (d : ℝ) ^ ((1 : ℝ) / 6) := by linarith
      _ ≤ 1 * (d : ℝ) ^ ((1 : ℝ) / 6) + 10 * κ * (d : ℝ) ^ ((1 : ℝ) / 6) := by linarith
      _ = (1 + 10 * κ) * (d : ℝ) ^ ((1 : ℝ) / 6) := by ring
  have hε_add1 : ε + 1 ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← hε_rpow]
    linarith
  have hexp_eq : ((3 : ℝ) / (3 - 1)) = 3 / 2 := by norm_num
  have hpow_le : (ε + 1) ^ ((3 : ℝ) / (3 - 1)) ≤ 4 * (d : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [hexp_eq]
    have h1 := Real.rpow_le_rpow (by positivity) hε_add1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hd_pos.le] at h1
    have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hpow_eq : (1 : ℝ) / 2 * (3 / 2) = 3 / 4 := by norm_num
    rw [hpow_eq] at h1
    calc (ε + 1) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 4) := h1
      _ ≤ 4 * (d : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h2_32 (Real.rpow_nonneg hd_pos.le _)
  have hd_112 : (1 + 10 * κ) * 4 < (d : ℝ) ^ ((1 : ℝ) / 12) := by
    have hC_pos : 0 ≤ C := by dsimp only [C]; positivity
    have hC_lt : C < (d : ℝ) ^ ((1 : ℝ) / 12) := by
      have hr := Real.rpow_lt_rpow (by positivity) hd_gt_C12 (by norm_num : (0 : ℝ) < 1 / 12)
      rw [← Real.rpow_natCast C 12, ← Real.rpow_mul hC_pos] at hr
      norm_num at hr
      exact hr
    dsimp only [C] at hC_lt
    linarith
  have hprod_lt : (m : ℝ) * (ε + 1) ^ ((3 : ℝ) / (3 - 1)) < (d : ℝ) := by
    have hmul := mul_le_mul hm_le hpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hcomb : ((1 + 10 * κ) * (d : ℝ) ^ ((1 : ℝ) / 6)) * (4 * (d : ℝ) ^ ((3 : ℝ) / 4)) =
        ((1 + 10 * κ) * 4) * (d : ℝ) ^ ((11 : ℝ) / 12) := by
      have hd_add : (d : ℝ) ^ ((1 : ℝ) / 6) * (d : ℝ) ^ ((3 : ℝ) / 4) =
          (d : ℝ) ^ ((11 : ℝ) / 12) := by
        rw [← Real.rpow_add hd_pos]
        congr 1; norm_num
      calc ((1 + 10 * κ) * (d : ℝ) ^ ((1 : ℝ) / 6)) * (4 * (d : ℝ) ^ ((3 : ℝ) / 4))
          = ((1 + 10 * κ) * 4) * ((d : ℝ) ^ ((1 : ℝ) / 6) * (d : ℝ) ^ ((3 : ℝ) / 4)) := by ring
        _ = ((1 + 10 * κ) * 4) * (d : ℝ) ^ ((11 : ℝ) / 12) := by rw [hd_add]
    have hlt_d : ((1 + 10 * κ) * 4) * (d : ℝ) ^ ((11 : ℝ) / 12) < (d : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hd_112 (Real.rpow_pos_of_pos hd_pos ((11 : ℝ) / 12))
      have hd_split : (d : ℝ) ^ ((1 : ℝ) / 12) * (d : ℝ) ^ ((11 : ℝ) / 12) = (d : ℝ) := by
        rw [← Real.rpow_add hd_pos]
        norm_num
      rwa [hd_split] at h1
    exact lt_of_le_of_lt (hmul.trans_eq hcomb) hlt_d
  refine ⟨d, m, ε, hdD, hd1, hm1, hε_gt1, hm_ge, fun U hU => ?_⟩
  have hlb := theorem_1_rank_lower_bound hd1 hm1 (by norm_num : (1 : ℝ) < 3) hε_pos U hU
  linarith

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate joint-hypothesis witness for `theorem_1` at `d = 2`, `p = 2`, `ε = 1`. -/
theorem witness_theorem_1_nondegenerate :
    let d : ℕ := 2
    let p : ℝ := 2
    let ε : ℝ := 1
    let m : ℕ := Nat.ceil ((2048 / ε ^ 2) * (d : ℝ) *
      Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε))
    (1 ≤ p) ∧ (0 < ε) ∧ (ε ≤ 1) ∧ (1 ≤ d) ∧
      ((2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤ (m : ℝ)) ∧
      ∃ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        IsEpsRandomizing p ε (randomUnitaryChannel U) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Nat.le_ceil _, ?_⟩
  exact theorem_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Nat.le_ceil _)

/-- Non-degenerate joint-hypothesis witness for `theorem_1_exists_card` in the large-`ε` regime
(`p = 1`, `ε = 100`, `d = 2`), verifying `1 ≤ m`, CPTness, and density-matrix preservation. -/
theorem witness_theorem_1_exists_card_nondegenerate :
    let d : ℕ := 2
    let p : ℝ := 1
    let ε : ℝ := 100
    ∃ (m : ℕ) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ),
      1 ≤ m ∧
      (2048 / ε ^ 2) * (d : ℝ) * Real.log (10 * (d : ℝ) ^ ((p - 1) / p) / ε) ≤ (m : ℝ) ∧
      IsEpsRandomizing p ε (randomUnitaryChannel U) ∧
      IsCPT (randomUnitaryChannel U) ∧
      IsDensityMatrix (randomUnitaryChannel U (maximallyMixedState d)) := by
  obtain ⟨m, U, hm1, hcard, hrand⟩ :=
    theorem_1_exists_card (p := 1) (ε := 100) (d := 2) le_rfl (by norm_num) (by norm_num)
  exact ⟨m, U, hm1, hcard, hrand, hrand.cpt,
    hrand.cpt.isDensityMatrix (isDensityMatrix_maximallyMixedState (by norm_num))⟩

/-- Non-degenerate joint-hypothesis witness for `lemma_2_eps_net` at `d = 16`, `ε = 3 / 2`. -/
theorem witness_lemma_2_nondegenerate :
    ∃ N : Finset (EuclideanSpace ℂ (Fin 16)),
      IsPureStateEpsNet 16 (3 / 2) N ∧ (N.card : ℝ) ≤ (5 / (3 / 2 : ℝ)) ^ (2 * 16) :=
  lemma_2_eps_net le_rfl (by norm_num) (by norm_num)

/-- Non-degenerate joint-hypothesis witness for `lemma_5_repaired` at `d = 2`, `p = 2`, `r = 3`
and a pure state `|0⟩⟨0|`. -/
theorem witness_lemma_5_nondegenerate :
    let φ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    IsDensityMatrix (pureState φ) ∧
      schattenNorm 2 (pureState φ - maximallyMixedState 2) ^ (3 : ℝ) ≤
        (2 : ℝ) ^ (((3 : ℝ) - 2) / 2) * schattenNorm 3 (pureState φ) ^ (3 : ℝ) -
          (2 : ℝ) ^ (((3 : ℝ) - 2) / 2) / (2 : ℝ) ^ ((3 : ℝ) - 1) := by
  let φ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hφ : ‖φ‖ = 1 := by simp [φ]
  have hρ := isDensityMatrix_pureState hφ
  exact ⟨hρ, lemma_5_repaired (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρ⟩

end Papers.arxiv_2301_02988

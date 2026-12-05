module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.CombinatorialIdentity
public import Papers.arxiv_2312_12931.OldSchauderBasis
public import Papers.arxiv_2312_12931.PoissonOrthogonality
public import Papers.arxiv_2312_12931.ShadowAlgebras

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Poisson Fourier Modes as an Unconditional and Absolute Schauder Basis of $\mathcal{H}(\Omega)$

Formalization of the mutual finite-sum basis-change identities between the Poisson Fourier modes
$P_n^{-m} \in \mathcal{H}(\Omega)$ (`|n| ≤ m`) and the rational basis $(f_{p,q})_{p,q \ge 0}$,
the uniform compact exponential bound on $P_n^{-m}$, the unconditional and absolute Schauder
basis theorem for $\{P_n^{-m} : m \in \mathbb{N}_0, |n| \le m\}$ in $\mathcal{H}(\Omega)$, the
rescaled orthonormal Schauder basis $\{Y_n^{-m}\}$, and the induced Schauder bases on the shadow
spaces $\mathcal{A}(\widehat{\mathbb{C}})$ and $\mathcal{A}(\mathbb{D})$ from Annika Moucha,
*Spectral synthesis of the invariant Laplacian and complexified spherical harmonics*
(`arXiv:2312.12931`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.compOmegaSwapCLM_pfmOmega`, `compOmegaSwapCLM_oldBasisOmega`,
  `pfmOmega_eq_sum_oldBasisOmega_nonneg`, `pfmOmega_eq_sum_oldBasisOmega_nonpos`,
  `pfmOmega_eq_sum_oldBasisOmega`, `exists_norm_pfmFun_le_of_isCompact`.
* `Papers.arxiv_2312_12931.oldBasisOmega_eq_sum_pfmOmega_le`,
  `oldBasisOmega_eq_sum_pfmOmega_ge`, `oldBasisOmega_eq_sum_pfmOmega`.
* `Papers.arxiv_2312_12931.pfmIndex`, `pfmCoeff`, `pfmCoordCLM`, `pfmCoordCLM_pfmOmega`,
  `summable_norm_pfmCoeff_mul_restrict`, `hasSum_pfmOmega`, `tendstoLocallyUniformly_pfmOmega`,
  `pfmSchauderBasis`, `isAbsolute_pfmSchauderBasis`, `eq_pfmCoeff_of_hasSum`,
  `hasSum_degree_pfmOmega`.
* `Papers.arxiv_2312_12931.abs_aCoeff_le_choose`, `orthonormalPFMScale`,
  `orthonormalPFMScale_ne_zero`, `norm_sq_orthonormalPFMScale`, `orthonormalPFMScale_sq`,
  `orthonormalPFM`, `omegaPairing_orthonormalPFM`, `orthonormalPFMCoordCLM`,
  `orthonormalPFMSchauderBasis`, `isAbsolute_orthonormalPFMSchauderBasis`.
* `Papers.arxiv_2312_12931.pfmShadowSphereBasis`, `isAbsolute_pfmShadowSphereBasis`,
  `pfmShadowDiscBasis`, `isAbsolute_pfmShadowDiscBasis`.

## Source correspondence

* `\label{lem:PFMwithOldSchauder}`, `\label{eq:PFMwithOldSchauder}` (`l.673–761`):
  `pfmOmega_eq_sum_oldBasisOmega_nonneg`, `pfmOmega_eq_sum_oldBasisOmega_nonpos`,
  `pfmOmega_eq_sum_oldBasisOmega`, `exists_norm_pfmFun_le_of_isCompact`.
* `\label{lem:OldSchauderasPFM}`, `\label{eq:OldSchauderasPFM}` (`l.765–800`):
  `oldBasisOmega_eq_sum_pfmOmega_le`, `oldBasisOmega_eq_sum_pfmOmega_ge`,
  `oldBasisOmega_eq_sum_pfmOmega`.
* `\label{thm:SchauderbasisIntro}`, `\label{eq:Schaudercoefficient}`
  (`l.551–560`, `l.637–648`, `l.815–996`): `pfmIndex`, `pfmCoeff`, `pfmCoordCLM`,
  `pfmCoordCLM_pfmOmega`, `hasSum_pfmOmega`, `tendstoLocallyUniformly_pfmOmega`,
  `pfmSchauderBasis`, `isAbsolute_pfmSchauderBasis`, `eq_pfmCoeff_of_hasSum`,
  `hasSum_degree_pfmOmega`.
* `\label{rem:PFMSchauderbasis}` (`l.998–1005`) & `\label{eq:orthonormalPoissonFourier}`
  (`l.1380–1382`): `abs_aCoeff_le_choose`, `orthonormalPFMScale`, `orthonormalPFM`,
  `omegaPairing_orthonormalPFM`, `orthonormalPFMSchauderBasis`,
  `isAbsolute_orthonormalPFMSchauderBasis`.
* `\label{cor:starproductspaces}` (`l.570–575`): `pfmShadowSphereBasis`,
  `isAbsolute_pfmShadowSphereBasis`, `pfmShadowDiscBasis`, `isAbsolute_pfmShadowDiscBasis`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric OnePoint Polynomial Set TopologicalSpace
open scoped ComplexConjugate Nat Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Change of basis $P_n^{-m}$ in terms of $f_{p,q}$ and compact exponential bound -/

/-- Action of `compOmegaSwapCLM` on the Poisson Fourier mode `pfmOmega m n`. -/
@[simp] theorem compOmegaSwapCLM_pfmOmega (m : ℕ) (n : ℤ) :
    compOmegaSwapCLM (pfmOmega m n) = pfmOmega m (-n) := by
  ext1; ext1 p
  rw [compOmegaSwapCLM_apply, coe_pfmOmega_apply, coe_pfmOmega_apply, pfmFun_omegaSwap]

/-- Action of `compOmegaSwapCLM` on the rational basis element `oldBasisOmega p q`. -/
@[simp] theorem compOmegaSwapCLM_oldBasisOmega (p q : ℕ) :
    compOmegaSwapCLM (oldBasisOmega p q) = oldBasisOmega q p := by
  ext1; ext1 x
  rw [compOmegaSwapCLM_apply, coe_oldBasisOmega_apply, coe_oldBasisOmega_apply,
    oldBasisFun_omegaSwap]

private lemma choose_mul_sub_choose {m d ℓ j : ℕ} (hjℓ : j ≤ ℓ) (hℓm : d + ℓ ≤ m) :
    m.choose (d + j) * (m - d - j).choose (ℓ - j) =
      m.choose (d + ℓ) * (d + ℓ).choose (d + j) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : d + j ≤ m)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : ℓ - j ≤ m - d - j)
  have h3 := Nat.choose_mul_factorial_mul_factorial hℓm
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : d + j ≤ d + ℓ)
  have hsub1 : m - (d + j) = m - d - j := by omega
  have hsub2 : m - d - j - (ℓ - j) = m - (d + ℓ) := by omega
  have hsub3 : d + ℓ - (d + j) = ℓ - j := by omega
  rw [hsub1] at h1; rw [hsub2] at h2; rw [hsub3] at h4
  refine Nat.eq_of_mul_eq_mul_right
    (mul_pos (mul_pos (Nat.factorial_pos (d + j)) (Nat.factorial_pos (ℓ - j)))
      (Nat.factorial_pos (m - (d + ℓ)))) ?_
  calc m.choose (d + j) * (m - d - j).choose (ℓ - j) *
        ((d + j)! * (ℓ - j)! * (m - (d + ℓ))!)
      = m.choose (d + j) * (d + j)! *
          ((m - d - j).choose (ℓ - j) * (ℓ - j)! * (m - (d + ℓ))!) := by ring
    _ = m ! := by rw [h2, h1]
    _ = m.choose (d + ℓ) * ((d + ℓ).choose (d + j) * (d + j)! * (ℓ - j)!) *
          (m - (d + ℓ))! := by rw [h4, h3]
    _ = m.choose (d + ℓ) * (d + ℓ).choose (d + j) *
          ((d + j)! * (ℓ - j)! * (m - (d + ℓ))!) := by ring

private lemma choose_add_mul_choose {d ℓ j : ℕ} (hjℓ : j ≤ ℓ) :
    (d + ℓ).choose d * ℓ.choose j = (d + ℓ).choose (d + j) * (d + j).choose j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d ℓ)
  have h2 := Nat.choose_mul_factorial_mul_factorial hjℓ
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : d + j ≤ d + ℓ)
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j d)
  have hs1 : d + ℓ - d = ℓ := by omega
  have hs2 : d + ℓ - (d + j) = ℓ - j := by omega
  have hs3 : d + j - j = d := by omega
  rw [hs1] at h1; rw [hs2] at h3; rw [hs3] at h4
  refine Nat.eq_of_mul_eq_mul_right
    (mul_pos (mul_pos d.factorial_pos j.factorial_pos) (ℓ - j).factorial_pos) ?_
  calc (d + ℓ).choose d * ℓ.choose j * (d ! * j ! * (ℓ - j)!)
      = (d + ℓ).choose d * d ! * (ℓ.choose j * j ! * (ℓ - j)!) := by ring
    _ = (d + ℓ)! := by rw [h2, h1]
    _ = (d + ℓ).choose (d + j) * ((d + j).choose j * j ! * d !) * (ℓ - j)! := by rw [h4, h3]
    _ = (d + ℓ).choose (d + j) * (d + j).choose j * (d ! * j ! * (ℓ - j)!) := by ring

private lemma ascPochhammer_eval_nat_succ (a k : ℕ) :
    (ascPochhammer ℂ k).eval ((a + 1 : ℕ) : ℂ) = (k ! : ℂ) * ((a + k).choose k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih]
    have hnat : (a + k).choose k * (a + k + 1) * a ! * k ! =
        (a + (k + 1)).choose (k + 1) * (k + 1)! * a ! := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k a)
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (k + 1) a)
      rw [Nat.add_sub_cancel] at h1 h2
      calc (a + k).choose k * (a + k + 1) * a ! * k !
          = (a + k + 1) * ((a + k).choose k * k ! * a !) := by ring
        _ = (a + (k + 1))! := by rw [h1, show a + (k + 1) = a + k + 1 by omega, Nat.factorial_succ]
        _ = (a + (k + 1)).choose (k + 1) * (k + 1)! * a ! := h2.symm
    have hC : ((a + k).choose k : ℂ) * ((a + k + 1 : ℕ) : ℂ) * (a ! : ℂ) * (k ! : ℂ) =
        ((a + (k + 1)).choose (k + 1) : ℂ) * ((k + 1)! : ℂ) * (a ! : ℂ) := by exact_mod_cast hnat
    have ha_ne : (a ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    apply mul_right_cancel₀ ha_ne
    calc (k ! : ℂ) * ((a + k).choose k : ℂ) * (((a + 1 : ℕ) : ℂ) + (k : ℂ)) * (a ! : ℂ)
        = ((a + k).choose k : ℂ) * ((a + k + 1 : ℕ) : ℂ) * (a ! : ℂ) * (k ! : ℂ) := by
            push_cast; ring
      _ = ((a + (k + 1)).choose (k + 1) : ℂ) * ((k + 1)! : ℂ) * (a ! : ℂ) := hC
      _ = ((k + 1)! : ℂ) * ((a + (k + 1)).choose (k + 1) : ℂ) * (a ! : ℂ) := by ring

private lemma ascPochhammer_eval_neg_nat (m k : ℕ) :
    (ascPochhammer ℂ k).eval (-(m : ℂ)) = (-1 : ℂ) ^ k * (k ! : ℂ) * (m.choose k : ℂ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℂ (m : ℂ) k,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

private lemma chu_vandermonde_pfm_sum (m d ℓ : ℕ) :
    ∑ j ∈ range (ℓ + 1),
        (-1 : ℂ) ^ (ℓ - j) * ((m + d + j).choose j : ℂ) * ((d + ℓ).choose (d + j) : ℂ) =
      (m.choose ℓ : ℂ) := by
  have hc : ∀ k < ℓ, ((d + 1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := fun k _ ↦ by
    exact_mod_cast (by omega : d + 1 + k ≠ 0)
  have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℂ) ℓ ((m + d + 1 : ℕ) : ℂ) hc
  have hdiff : ((d + 1 : ℕ) : ℂ) - ((m + d + 1 : ℕ) : ℂ) = -(m : ℂ) := by push_cast; ring
  rw [hdiff, ascPochhammer_eval_neg_nat m ℓ, ascPochhammer_eval_nat_succ d ℓ] at hcv
  have hℓ_ne : (ℓ ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.factorial_ne_zero
  have hd_ne : ((d + ℓ).choose ℓ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left ℓ d)).ne'
  have hcv' : (-1 : ℂ) ^ ℓ * ((d + ℓ).choose d : ℂ) *
      ordinaryHypergeometric (-(ℓ : ℂ)) ((m + d + 1 : ℕ) : ℂ) ((d + 1 : ℕ) : ℂ) (1 : ℂ) =
      (m.choose ℓ : ℂ) := by
    have hsym : (d + ℓ).choose d = (d + ℓ).choose ℓ := by
      simpa using Nat.choose_symm_add (a := d) (b := ℓ)
    rw [hsym, hcv]
    have hsign : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    field_simp [hℓ_ne, hd_ne]
    linear_combination (m.choose ℓ : ℂ) * hsign
  rw [← hcv', ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := range (ℓ + 1)), mul_sum]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ascPochhammer_eval_neg_nat ℓ j, ascPochhammer_eval_nat_succ (m + d) j,
      ascPochhammer_eval_nat_succ d j]
    have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hdj_ne : ((d + j).choose j : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left j d)).ne'
    have hchC : ((d + ℓ).choose d : ℂ) * (ℓ.choose j : ℂ) =
        ((d + ℓ).choose (d + j) : ℂ) * ((d + j).choose j : ℂ) := by
      exact_mod_cast choose_add_mul_choose hjℓ
    have hpow : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (ℓ - j) := by
      have h1 : (-1 : ℂ) ^ ℓ = (-1 : ℂ) ^ (ℓ - j) * (-1 : ℂ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjℓ]
      rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [smul_eq_mul, one_pow, mul_one]
    field_simp [hj_ne, hdj_ne]
    rw [show ((-1 : ℂ) ^ (ℓ - j) * ((m + d + j).choose j : ℂ) * ((d + ℓ).choose (d + j) : ℂ) *
          ((d + j).choose j : ℂ)) =
        ((m + d + j).choose j : ℂ) * ((-1 : ℂ) ^ (ℓ - j)) *
          (((d + ℓ).choose (d + j) : ℂ) * ((d + j).choose j : ℂ)) by ring,
      ← hpow, ← hchC]
    ring
  · intro j hj
    have hlt : ℓ < j := by rw [Finset.mem_range, not_lt] at hj; exact hj
    have h0 : (ascPochhammer ℂ j).eval (-(ℓ : ℂ)) = 0 := by
      rw [ascPochhammer_eval_neg_nat ℓ j, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    simp [h0]

/-- **Change of basis (`\label{lem:PFMwithOldSchauder}`, `n ≥ 0` case)**: for `d ≤ m`,
$$P_d^{-m} = (-1)^d \sum_{j=0}^{m-d} \binom{m}{d+j} \binom{m+d+j}{j} f_{j, j+d}.$$ -/
theorem pfmOmega_eq_sum_oldBasisOmega_nonneg {m d : ℕ} (hd : d ≤ m) :
    pfmOmega m (d : ℤ) =
      (-1 : ℂ) ^ d • ∑ j ∈ range (m - d + 1),
        ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) • oldBasisOmega j (j + d) := by
  refine sub_eq_zero.mp (eq_zero_of_eqOn_affine _ fun z w hzw ↦ ?_)
  have h1zw : 1 - z * w ≠ 0 := sub_ne_zero.mpr hzw.symm
  simp only [Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  have hsum_apply :
      ((∑ j ∈ range (m - d + 1),
          ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) • oldBasisOmega j (j + d) :
          holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw) =
        ∑ j ∈ range (m - d + 1),
          ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) *
            oldBasisFun j (j + d) (coeProdOmega z w hzw) := by
    simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
  rw [pfmOmega_coeProd_nonneg hd hzw, hsum_apply]
  have hrewrite : ∀ j ∈ range (m - d + 1),
      ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) *
        oldBasisFun j (j + d) (coeProdOmega z w hzw) =
      ∑ ℓ ∈ range (m - d + 1),
        (if j ≤ ℓ then
          (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
            ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
            (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m)
        else 0) := by
    intro j hj
    have hjm : j ≤ m - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [oldBasisFun_coeProdOmega, max_eq_right (Nat.le_add_right j d)]
    have hpow : (1 - z * w) ^ m = (1 - z * w) ^ (j + d) * (1 - z * w) ^ (m - d - j) := by
      rw [← pow_add, show j + d + (m - d - j) = m by omega]
    have hdiv : z ^ j * w ^ (j + d) / (1 - z * w) ^ (j + d) =
        z ^ j * w ^ (j + d) * (1 - z * w) ^ (m - d - j) / (1 - z * w) ^ m := by
      rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ h1zw)]
    have hbin : (1 - z * w) ^ (m - d - j) =
        ∑ k ∈ range (m - d - j + 1),
          ((m - d - j).choose k : ℂ) * (-1 : ℂ) ^ k * (z * w) ^ k := by
      rw [sub_eq_add_neg, add_comm (1 : ℂ) (-(z * w)), add_pow]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hdiv, hbin, mul_div_assoc', mul_sum, mul_sum, sum_div]
    have hsplit :
        ∑ k ∈ range (m - d - j + 1),
          ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) *
            ((m - d - j).choose k : ℂ) * (-1 : ℂ) ^ k *
            ((z ^ j * w ^ (j + d) * (z * w) ^ k) / (1 - z * w) ^ m) =
        ∑ ℓ ∈ range (m - d + 1),
          (if j ≤ ℓ then
            (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
              ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
              (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m)
          else 0) := by
      let femb : ℕ ↪ ℕ := ⟨fun k ↦ j + k, fun _ _ h ↦ Nat.add_left_cancel h⟩
      have hfemb : ∀ k, femb k = j + k := fun _ ↦ rfl
      have hsub :
          ∑ ℓ ∈ range (m - d + 1),
            (if j ≤ ℓ then
              (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
                ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
                (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m)
            else 0) =
          ∑ ℓ ∈ (range (m - d - j + 1)).map femb,
            (if j ≤ ℓ then
              (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
                ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
                (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m)
            else 0) := by
        rw [← Finset.sum_subset]
        · intro ℓ hℓ
          rcases Finset.mem_map.mp hℓ with ⟨k, hk, rfl⟩
          rw [hfemb]
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
        · intro ℓ hℓ hnot
          have hjℓ : ¬ j ≤ ℓ := by
            intro hle
            apply hnot
            refine Finset.mem_map.mpr ⟨ℓ - j, Finset.mem_range.mpr ?_, ?_⟩
            · have := Finset.mem_range.mp hℓ; omega
            · rw [hfemb]; omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hjℓ
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hjk : j ≤ j + k := Nat.le_add_right j k
      rw [hfemb]
      simp only [hjk, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [mul_pow, pow_add z j k, show j + k + d = (j + d) + k by omega, pow_add w (j + d) k]
      ring
    rw [← hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc']; ring
  rw [sum_congr rfl hrewrite, sum_comm]
  have hcol : ∀ ℓ ∈ range (m - d + 1),
      ∑ j ∈ range (m - d + 1),
        (if j ≤ ℓ then
          (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
            ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
            (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m)
        else 0) =
      (m.choose (ℓ + d) : ℂ) * (m.choose ℓ : ℂ) * (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m) := by
    intro ℓ hℓ
    have hℓm : ℓ ≤ m - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hsub_sum :
        ∑ j ∈ range (m - d + 1),
          (if j ≤ ℓ then
            (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
              ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
              (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m)
          else 0) =
        ∑ j ∈ range (ℓ + 1),
          (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
            ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
            (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m) := by
      rw [← sum_subset (range_mono (Nat.succ_le_succ hℓm))]
      · refine sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h]
      · intro j _ hjnot
        have hjℓ : ¬ j ≤ ℓ := fun h ↦ hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjℓ]
    rw [hsub_sum]
    have hterm : ∀ j ∈ range (ℓ + 1),
        (m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ) *
          ((m - d - j).choose (ℓ - j) : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
          (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m) =
        (m.choose (ℓ + d) : ℂ) * (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m) *
          ((-1 : ℂ) ^ (ℓ - j) * ((m + d + j).choose j : ℂ) * ((d + ℓ).choose (d + j) : ℂ)) := by
      intro j hj
      have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchC : (m.choose (d + j) : ℂ) * ((m - d - j).choose (ℓ - j) : ℂ) =
          (m.choose (d + ℓ) : ℂ) * ((d + ℓ).choose (d + j) : ℂ) := by
        exact_mod_cast choose_mul_sub_choose hjℓ (by omega)
      rw [add_comm ℓ d]
      linear_combination ((m + d + j).choose j : ℂ) * (-1 : ℂ) ^ (ℓ - j) *
        (z ^ ℓ * w ^ (ℓ + d) / (1 - z * w) ^ m) * hchC
    rw [sum_congr rfl hterm, ← mul_sum, chu_vandermonde_pfm_sum m d ℓ]; ring
  rw [sum_congr rfl hcol, sub_self]

/-- **Change of basis (`\label{lem:PFMwithOldSchauder}`, `n ≤ 0` case)**: for `d ≤ m`,
$$P_{-d}^{-m} = (-1)^d \sum_{j=0}^{m-d} \binom{m}{d+j} \binom{m+d+j}{j} f_{j+d, j}.$$ -/
theorem pfmOmega_eq_sum_oldBasisOmega_nonpos {m d : ℕ} (hd : d ≤ m) :
    pfmOmega m (-(d : ℤ)) =
      (-1 : ℂ) ^ d • ∑ j ∈ range (m - d + 1),
        ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) • oldBasisOmega (j + d) j := by
  have h := congrArg compOmegaSwapCLM (pfmOmega_eq_sum_oldBasisOmega_nonneg hd)
  simpa only [compOmegaSwapCLM_pfmOmega, _root_.map_smul, map_sum,
    compOmegaSwapCLM_oldBasisOmega] using h

/-- **Change of basis**:
every Poisson Fourier mode $P_n^{-m}$ (`|n| ≤ m`) is a finite linear combination of the rational
basis functions $f_{p,q}$. -/
theorem pfmOmega_eq_sum_oldBasisOmega {m : ℕ} {n : ℤ} (hn : n.natAbs ≤ m) :
    pfmOmega m n =
      (-1 : ℂ) ^ n • ∑ j ∈ range (m - n.natAbs + 1),
        ((m.choose (n.natAbs + j) : ℂ) * ((m + n.natAbs + j).choose j : ℂ)) •
          (if 0 ≤ n then oldBasisOmega j (j + n.natAbs)
           else oldBasisOmega (j + n.natAbs) j) := by
  rcases le_or_gt 0 n with hnonneg | hneg
  · have hnd : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
    conv_lhs => rw [hnd]
    rw [pfmOmega_eq_sum_oldBasisOmega_nonneg hn]
    have hzpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
      conv_lhs => rw [hnd, zpow_natCast]
    rw [hzpow]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h]
  · have hnd : n = -(n.natAbs : ℤ) := by omega
    conv_lhs => rw [hnd]
    rw [pfmOmega_eq_sum_oldBasisOmega_nonpos hn]
    have hzpow : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
      conv_lhs => rw [hnd, zpow_neg, zpow_natCast]
      rw [← inv_pow]; norm_num
    rw [hzpow]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)]

/-- On every compact subset $K \subseteq \Omega$, the Poisson Fourier modes satisfy a uniform
exponential sup-norm bound $\|P_n^{-m}\|_K \le B^{m + 1}$ for some $B \ge 1$. -/
theorem exists_norm_pfmFun_le_of_isCompact {K : Set OmegaDomain} (hK : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ) (n : ℤ) (x : OmegaDomain), x ∈ K →
      ‖pfmFun m n x‖ ≤ B ^ (m + 1) := by
  obtain ⟨C, hC1, hCK⟩ := exists_norm_oldBasisFun_le_of_isCompact hK
  have hC0 : 0 ≤ C := by linarith
  refine ⟨16 * C ^ 2, by nlinarith, fun m n x hx ↦ ?_⟩
  by_cases hn : n.natAbs ≤ m
  · have heval := congrArg (fun F : holomorphicFunctionsOmega ↦ (F : C(OmegaDomain, ℂ)) x)
      (pfmOmega_eq_sum_oldBasisOmega hn)
    simp only [coe_pfmOmega_apply, Subalgebra.coe_smul, ContinuousMap.smul_apply,
      smul_eq_mul] at heval
    have hsum_eval :
        ((∑ j ∈ range (m - n.natAbs + 1),
            ((m.choose (n.natAbs + j) : ℂ) * ((m + n.natAbs + j).choose j : ℂ)) •
              (if 0 ≤ n then oldBasisOmega j (j + n.natAbs)
               else oldBasisOmega (j + n.natAbs) j) :
            holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x =
          ∑ j ∈ range (m - n.natAbs + 1),
            ((m.choose (n.natAbs + j) : ℂ) * ((m + n.natAbs + j).choose j : ℂ)) *
              ((if 0 ≤ n then oldBasisOmega j (j + n.natAbs) else oldBasisOmega (j + n.natAbs) j :
                holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x := by
      split_ifs <;> simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [hsum_eval] at heval
    rw [heval, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    set d := n.natAbs
    have hterm : ∀ j ∈ range (m - d + 1),
        ‖((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) *
          ((if 0 ≤ n then oldBasisOmega j (j + d) else oldBasisOmega (j + d) j :
            holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x‖ ≤
        (8 : ℝ) ^ m * C ^ (2 * m + 1) := by
      intro j hj
      have hjm : j ≤ m - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hch1 : (m.choose (d + j) : ℝ) ≤ 2 ^ m := by
        exact_mod_cast Nat.choose_le_two_pow m (d + j)
      have hch2 : ((m + d + j).choose j : ℝ) ≤ 4 ^ m := by
        have h1 : (m + d + j).choose j ≤ 2 ^ (m + d + j) := Nat.choose_le_two_pow (m + d + j) j
        have h2 : (2 : ℝ) ^ (m + d + j) ≤ 2 ^ (2 * m) :=
          pow_le_pow_right₀ one_le_two (by omega)
        calc ((m + d + j).choose j : ℝ) ≤ 2 ^ (m + d + j) := by exact_mod_cast h1
          _ ≤ 2 ^ (2 * m) := h2
          _ = 4 ^ m := by rw [pow_mul]; norm_num
      have hold : ‖((if 0 ≤ n then oldBasisOmega j (j + d) else oldBasisOmega (j + d) j :
          holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x‖ ≤ C ^ (2 * m + 1) := by
        split_ifs
        · rw [coe_oldBasisOmega_apply]
          exact (hCK j (j + d) x hx).trans (pow_le_pow_right₀ hC1 (by omega))
        · rw [coe_oldBasisOmega_apply]
          exact (hCK (j + d) j x hx).trans (pow_le_pow_right₀ hC1 (by omega))
      calc (m.choose (d + j) : ℝ) * ((m + d + j).choose j : ℝ) *
              ‖((if 0 ≤ n then oldBasisOmega j (j + d) else oldBasisOmega (j + d) j :
                holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x‖
          ≤ (2 ^ m * 4 ^ m) * C ^ (2 * m + 1) :=
            mul_le_mul (mul_le_mul hch1 hch2 (Nat.cast_nonneg _) (by positivity))
              hold (norm_nonneg _) (by positivity)
        _ = 8 ^ m * C ^ (2 * m + 1) := by rw [← mul_pow]; norm_num
    have hcard : ((m - d + 1 : ℕ) : ℝ) ≤ 2 ^ m := by
      have hlt : m < 2 ^ m := m.lt_two_pow_self
      exact_mod_cast (by omega : m - d + 1 ≤ 2 ^ m)
    calc ‖∑ j ∈ range (m - d + 1),
            ((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) *
              ((if 0 ≤ n then oldBasisOmega j (j + d) else oldBasisOmega (j + d) j :
                holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x‖
        ≤ ∑ j ∈ range (m - d + 1),
            ‖((m.choose (d + j) : ℂ) * ((m + d + j).choose j : ℂ)) *
              ((if 0 ≤ n then oldBasisOmega j (j + d) else oldBasisOmega (j + d) j :
                holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (m - d + 1), (8 : ℝ) ^ m * C ^ (2 * m + 1) := sum_le_sum hterm
      _ = ((m - d + 1 : ℕ) : ℝ) * (8 ^ m * C ^ (2 * m + 1)) := by simp
      _ ≤ 2 ^ m * (8 ^ m * C ^ (2 * m + 1)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (16 * C ^ 2) ^ m * C := by
          rw [mul_pow, pow_add C (2 * m) 1, pow_one, pow_mul C 2 m, ← mul_assoc,
            ← mul_pow (2 : ℝ) 8 m]
          ring
      _ ≤ (16 * C ^ 2) ^ m * (16 * C ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (16 * C ^ 2) ^ (m + 1) := (pow_succ _ m).symm
  · rw [pfmFun_eq_zero_of_lt (not_le.mp hn), norm_zero]
    positivity

/-! ### 2. Inverse change of basis $f_{p,q}$ in terms of $P_n^{-m}$ -/

/-- **Inverse change of basis (`\label{lem:OldSchauderasPFM}`, `n ≤ m` case)**:
$$f_{n, m} = (-1)^{m - n} \sum_{s=0}^n a_{s, m, n}\, P_{m - n}^{-(m - s)}.$$ -/
theorem oldBasisOmega_eq_sum_pfmOmega_le {n m : ℕ} (hn : n ≤ m) :
    oldBasisOmega n m =
      (-1 : ℂ) ^ (m - n) • ∑ s ∈ range (n + 1),
        ((aCoeff s m n : ℚ) : ℂ) • pfmOmega (m - s) ((m : ℤ) - (n : ℤ)) := by
  refine sub_eq_zero.mp (eq_zero_of_eqOn_affine _ fun z w hzw ↦ ?_)
  have h1zw : 1 - z * w ≠ 0 := sub_ne_zero.mpr hzw.symm
  have hint_sub : (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) := (Int.ofNat_sub hn).symm
  simp only [Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, coe_oldBasisOmega_apply, oldBasisFun_coeProdOmega,
    max_eq_right hn, hint_sub]
  have hsum_apply :
      ((∑ s ∈ range (n + 1),
          ((aCoeff s m n : ℚ) : ℂ) • pfmOmega (m - s) ((m - n : ℕ) : ℤ) :
          holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw) =
        ∑ s ∈ range (n + 1),
          ((aCoeff s m n : ℚ) : ℂ) *
            ((pfmOmega (m - s) ((m - n : ℕ) : ℤ) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) := by
    simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
  rw [hsum_apply]
  have hs_term : ∀ s ∈ range (n + 1),
      ((aCoeff s m n : ℚ) : ℂ) *
        ((pfmOmega (m - s) ((m - n : ℕ) : ℤ) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      (-1 : ℂ) ^ (m - n) * (w ^ (m - n) / (1 - z * w) ^ m) *
        ∑ d ∈ range (n + 1),
          (∑ t ∈ range (d + 1),
            (-1 : ℂ) ^ (s + t) * (m.choose s : ℂ) * (s.choose t : ℂ) *
              ((2 * m - s).choose n : ℂ)⁻¹ * ((m - s).choose (d - t + m - n) : ℂ) *
              ((m - s).choose (d - t) : ℂ) *
              ((2 * (m : ℂ) - 2 * s + 1) / (2 * (m : ℂ) - s + 1))) * (z * w) ^ d := by
    intro s hs
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsm : s ≤ m := hsn.trans hn
    have hmn_le : m - n ≤ m - s := by omega
    have hsub_len : (m - s) - (m - n) = n - s := by omega
    rw [pfmOmega_coeProd_nonneg hmn_le hzw, hsub_len, aCoeff_def]
    push_cast [Nat.cast_sub (by omega : s ≤ 2 * m), Nat.cast_sub (by omega : 2 * s ≤ 2 * m)]
    have hpow_den : ∀ k : ℕ,
        z ^ k * w ^ (k + (m - n)) / (1 - z * w) ^ (m - s) =
        (w ^ (m - n) / (1 - z * w) ^ m) *
          ((z * w) ^ k * ∑ t ∈ range (s + 1), (-1 : ℂ) ^ t * (s.choose t : ℂ) * (z * w) ^ t) := by
      intro k
      have hm_split : (1 - z * w) ^ m = (1 - z * w) ^ (m - s) * (1 - z * w) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hsm]
      have hbin : (1 - z * w) ^ s =
          ∑ t ∈ range (s + 1), (-1 : ℂ) ^ t * (s.choose t : ℂ) * (z * w) ^ t := by
        rw [sub_eq_add_neg, add_comm (1 : ℂ) (-(z * w)), add_pow]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
      rw [← hbin, hm_split, pow_add w k (m - n), mul_pow z w k]
      field_simp [pow_ne_zero (m - s) h1zw, pow_ne_zero s h1zw]
    simp_rw [hpow_den, mul_sum]
    have hreidx :
        ∑ k ∈ range (n - s + 1),
          ∑ t ∈ range (s + 1),
            ((m - s).choose (k + (m - n)) : ℂ) * ((m - s).choose k : ℂ) *
              ((w ^ (m - n) / (1 - z * w) ^ m) *
                ((z * w) ^ k * ((-1 : ℂ) ^ t * (s.choose t : ℂ) * (z * w) ^ t))) =
        (w ^ (m - n) / (1 - z * w) ^ m) *
          ∑ d ∈ range (n + 1), ∑ t ∈ range (d + 1),
            (-1 : ℂ) ^ t * (s.choose t : ℂ) * ((m - s).choose (d - t + m - n) : ℂ) *
              ((m - s).choose (d - t) : ℂ) * (z * w) ^ d := by
      let F : ℕ → ℕ → ℂ := fun d t ↦
        (-1 : ℂ) ^ t * (s.choose t : ℂ) * ((m - s).choose (d - t + m - n) : ℂ) *
          ((m - s).choose (d - t) : ℂ) * (z * w) ^ d
      have hstep1 :
          ∑ d ∈ range (n + 1), ∑ t ∈ range (d + 1), F d t =
          ∑ d ∈ range (n + 1), ∑ t ∈ range (n + 1), if t ≤ d then F d t else 0 := by
        refine sum_congr rfl fun d hd ↦ ?_
        have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        calc ∑ t ∈ range (d + 1), F d t
            = ∑ t ∈ range (d + 1), if t ≤ d then F d t else 0 :=
              sum_congr rfl fun t ht ↦
                (ite_eq_left_iff.mpr fun h ↦ absurd
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) h).symm
          _ = ∑ t ∈ range (n + 1), if t ≤ d then F d t else 0 := by
              refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdn)) ?_
              intro t _ ht
              exact ite_eq_right_iff.mpr fun hle ↦
                absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) ht
      have hstep2 :
          ∑ d ∈ range (n + 1), ∑ t ∈ range (n + 1), (if t ≤ d then F d t else 0) =
          ∑ t ∈ range (s + 1), ∑ d ∈ range (n + 1), (if t ≤ d then F d t else 0) := by
        rw [Finset.sum_comm]
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hsn)) ?_
        intro t _ hts
        have hst : s < t := Nat.le_of_not_lt (fun h ↦ hts (Finset.mem_range.mpr h))
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        split_ifs
        · simp [F, Nat.choose_eq_zero_of_lt hst]
        · rfl
      have hstep3 :
          ∑ t ∈ range (s + 1), ∑ d ∈ range (n + 1), (if t ≤ d then F d t else 0) =
          ∑ t ∈ range (s + 1), ∑ k ∈ range (n - s + 1), F (t + k) t := by
        refine sum_congr rfl fun t ht ↦ ?_
        have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsub_ico : Finset.Ico t (t + (n - s + 1)) ⊆ range (n + 1) := by
          intro d hd
          rcases Finset.mem_Ico.mp hd with ⟨_, hlt⟩
          exact Finset.mem_range.mpr (by omega)
        calc ∑ d ∈ range (n + 1), (if t ≤ d then F d t else 0)
            = ∑ d ∈ Finset.Ico t (t + (n - s + 1)), (if t ≤ d then F d t else 0) := by
              symm
              refine Finset.sum_subset hsub_ico ?_
              intro d _ hdnot
              by_cases htd : t ≤ d
              · have hge : t + (n - s + 1) ≤ d := by
                  by_contra hlt
                  exact hdnot (Finset.mem_Ico.mpr ⟨htd, Nat.lt_of_not_ge hlt⟩)
                have hgt : m - s < d - t + m - n := by omega
                rw [ite_eq_left_iff.mpr fun h ↦ absurd htd h]
                simp [F, Nat.choose_eq_zero_of_lt hgt]
              · exact ite_eq_right_iff.mpr fun h ↦ absurd h htd
          _ = ∑ d ∈ Finset.Ico t (t + (n - s + 1)), F d t :=
              sum_congr rfl fun d hd ↦
                ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hd).1 h
          _ = ∑ k ∈ range (n - s + 1), F (t + k) t := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hrhs :
          (w ^ (m - n) / (1 - z * w) ^ m) * ∑ d ∈ range (n + 1), ∑ t ∈ range (d + 1), F d t =
          ∑ k ∈ range (n - s + 1), ∑ t ∈ range (s + 1),
            (w ^ (m - n) / (1 - z * w) ^ m) * F (t + k) t := by
        rw [hstep1, hstep2, hstep3, Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_sum]
      rw [hrhs]
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun t _ ↦ ?_
      dsimp only [F]
      rw [Nat.add_sub_cancel_left, Nat.add_sub_assoc hn k, pow_add (z * w) t k]
      ring
    rw [← mul_sum]
    calc ∑ k ∈ range (n - s + 1), ∑ t ∈ range (s + 1),
            (-1 : ℂ) ^ s * (m.choose s : ℂ) * ((2 * m - s).choose n : ℂ)⁻¹ *
              ((2 * (m : ℂ) - 2 * (s : ℂ) + 1) / (2 * (m : ℂ) - (s : ℂ) + 1)) *
            ((-1 : ℂ) ^ (m - n) *
              (((m - s).choose (k + (m - n)) : ℂ) * ((m - s).choose k : ℂ) *
                (w ^ (m - n) / (1 - z * w) ^ m *
                  ((z * w) ^ k * ((-1 : ℂ) ^ t * (s.choose t : ℂ) * (z * w) ^ t)))))
        = (-1 : ℂ) ^ s * (m.choose s : ℂ) * ((2 * m - s).choose n : ℂ)⁻¹ *
            ((2 * (m : ℂ) - 2 * (s : ℂ) + 1) / (2 * (m : ℂ) - (s : ℂ) + 1)) *
            (-1 : ℂ) ^ (m - n) *
            ∑ k ∈ range (n - s + 1), ∑ t ∈ range (s + 1),
              ((m - s).choose (k + (m - n)) : ℂ) * ((m - s).choose k : ℂ) *
                (w ^ (m - n) / (1 - z * w) ^ m *
                  ((z * w) ^ k * ((-1 : ℂ) ^ t * (s.choose t : ℂ) * (z * w) ^ t))) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
          rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_; ring
      _ = (-1 : ℂ) ^ s * (m.choose s : ℂ) * ((2 * m - s).choose n : ℂ)⁻¹ *
            ((2 * (m : ℂ) - 2 * (s : ℂ) + 1) / (2 * (m : ℂ) - (s : ℂ) + 1)) *
            (-1 : ℂ) ^ (m - n) *
            ((w ^ (m - n) / (1 - z * w) ^ m) *
              ∑ d ∈ range (n + 1), ∑ t ∈ range (d + 1),
                (-1 : ℂ) ^ t * (s.choose t : ℂ) * ((m - s).choose (d - t + m - n) : ℂ) *
                  ((m - s).choose (d - t) : ℂ) * (z * w) ^ d) := by rw [hreidx]
      _ = (-1 : ℂ) ^ (m - n) * (w ^ (m - n) / (1 - z * w) ^ m) *
            ((-1 : ℂ) ^ s * (m.choose s : ℂ) * ((2 * m - s).choose n : ℂ)⁻¹ *
              ((2 * (m : ℂ) - 2 * (s : ℂ) + 1) / (2 * (m : ℂ) - (s : ℂ) + 1)) *
              ∑ d ∈ range (n + 1), ∑ t ∈ range (d + 1),
                (-1 : ℂ) ^ t * (s.choose t : ℂ) * ((m - s).choose (d - t + m - n) : ℂ) *
                  ((m - s).choose (d - t) : ℂ) * (z * w) ^ d) := by ring
      _ = _ := by
          congr 1
          rw [mul_sum]
          refine sum_congr rfl fun d _ ↦ ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun t _ ↦ ?_
          rw [pow_add (-1 : ℂ) s t]; ring
  rw [sum_congr rfl hs_term, ← mul_sum, ← mul_assoc]
  have hsign_sq : (-1 : ℂ) ^ (m - n) * (-1 : ℂ) ^ (m - n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← mul_assoc ((-1 : ℂ) ^ (m - n)) ((-1 : ℂ) ^ (m - n)), hsign_sq, one_mul, sum_comm]
  have hd_eval : ∀ d ∈ range (n + 1),
      ∑ s ∈ range (n + 1),
        (∑ t ∈ range (d + 1),
          (-1 : ℂ) ^ (s + t) * (m.choose s : ℂ) * (s.choose t : ℂ) *
            ((2 * m - s).choose n : ℂ)⁻¹ * ((m - s).choose (d - t + m - n) : ℂ) *
            ((m - s).choose (d - t) : ℂ) *
            ((2 * (m : ℂ) - 2 * s + 1) / (2 * (m : ℂ) - s + 1))) * (z * w) ^ d =
      (if n = d then 1 else 0) * (z * w) ^ d := by
    intro d hd
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [← sum_mul, ← combinatorialIdentity_complex hdn hn]
  rw [sum_congr rfl hd_eval, sum_eq_single n]
  · simp only [↓reduceIte, one_mul]
    rw [mul_pow, ← mul_div_right_comm, mul_comm (w ^ (m - n)), mul_assoc, ← pow_add,
      Nat.add_sub_of_le hn, sub_self]
  · intro d _ hdn; simp [Ne.symm hdn]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- **Inverse change of basis (`\label{lem:OldSchauderasPFM}`, `m ≥ n` swapped case)**:
$$f_{m, n} = (-1)^{m - n} \sum_{s=0}^n a_{s, m, n}\, P_{n - m}^{-(m - s)}.$$ -/
theorem oldBasisOmega_eq_sum_pfmOmega_ge {n m : ℕ} (hn : n ≤ m) :
    oldBasisOmega m n =
      (-1 : ℂ) ^ (m - n) • ∑ s ∈ range (n + 1),
        ((aCoeff s m n : ℚ) : ℂ) • pfmOmega (m - s) ((n : ℤ) - (m : ℤ)) := by
  have h := congrArg compOmegaSwapCLM (oldBasisOmega_eq_sum_pfmOmega_le hn)
  simpa only [compOmegaSwapCLM_oldBasisOmega, _root_.map_smul, map_sum,
    compOmegaSwapCLM_pfmOmega, neg_sub] using h

/-- Unified inverse change of basis valid for all `p, q : ℕ`:
$$f_{p, q} = (-1)^{\max(p,q) - \min(p,q)} \sum_{s=0}^{\min(p,q)}
  a_{s, \max(p,q), \min(p,q)}\, P_{q - p}^{-(\max(p,q) - s)}.$$ -/
theorem oldBasisOmega_eq_sum_pfmOmega (p q : ℕ) :
    oldBasisOmega p q =
      (-1 : ℂ) ^ (max p q - min p q) • ∑ s ∈ range (min p q + 1),
        ((aCoeff s (max p q) (min p q) : ℚ) : ℂ) •
          pfmOmega (max p q - s) ((q : ℤ) - (p : ℤ)) := by
  rcases le_total p q with hpq | hqp
  · rw [max_eq_right hpq, min_eq_left hpq]
    exact oldBasisOmega_eq_sum_pfmOmega_le hpq
  · rw [max_eq_left hqp, min_eq_right hqp]
    exact oldBasisOmega_eq_sum_pfmOmega_ge hqp

/-! ### 3. Unconditional and absolute PFM Schauder basis of $\mathcal{H}(\Omega)$ -/

private def restrictLinearHol (K : Compacts OmegaDomain) : C(OmegaDomain, ℂ) →ₗ[ℂ] C(K, ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K, OmegaDomain))).toLinearMap

private lemma restrictLinearHol_apply (K : Compacts OmegaDomain) (f : C(OmegaDomain, ℂ)) :
    restrictLinearHol K f = f.restrict (K : Set OmegaDomain) := by ext x; rfl

private def compactSeminormCHol : SeminormFamily ℂ C(OmegaDomain, ℂ) (Compacts OmegaDomain) :=
  fun K ↦ (normSeminorm ℂ C(K, ℂ)).comp (restrictLinearHol K)

private def compactSeminormOmega :
    SeminormFamily ℂ holomorphicFunctionsOmega (Compacts OmegaDomain) :=
  compactSeminormCHol.comp holomorphicFunctionsOmega.toSubmodule.subtype

private lemma compactSeminormOmega_apply (K : Compacts OmegaDomain)
    (F : holomorphicFunctionsOmega) :
    compactSeminormOmega K F = ‖(F : C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖ := by
  simp [compactSeminormOmega, SeminormFamily.comp_apply, compactSeminormCHol,
    restrictLinearHol_apply]

private lemma withSeminorms_compactSeminormOmega : WithSeminorms compactSeminormOmega := by
  have hC : WithSeminorms compactSeminormCHol := by
    have hgrp : IsTopologicalAddGroup C(OmegaDomain, ℂ) :=
      PolynormableSpace.isTopologicalAddGroup ℂ C(OmegaDomain, ℂ)
    rw [@SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf _ _ _ _ _ _ _ hgrp]
    have ht : (ContinuousMap.compactOpen : TopologicalSpace C(OmegaDomain, ℂ)) =
        ⨅ K : Compacts OmegaDomain, TopologicalSpace.induced
          (ContinuousMap.restrict (K : Set OmegaDomain)) ContinuousMap.compactOpen := by
      rw [ContinuousMap.compactOpen_eq_iInf_induced]
      exact le_antisymm (le_iInf fun K ↦ iInf₂_le K.1 K.2)
        (le_iInf fun K ↦ le_iInf fun hK ↦ iInf_le _ (⟨K, hK⟩ : Compacts OmegaDomain))
    refine ht.trans (iInf_congr fun K ↦ ?_)
    have hind := (restrictLinearHol K).withSeminorms_induced (norm_withSeminorms ℂ C(K, ℂ))
    have htop := @WithSeminorms.topologicalSpace_eq_iInf _ _ _ _ _ _
      (TopologicalSpace.induced (restrictLinearHol K) ContinuousMap.compactOpen) _ hind
    have hfun : (restrictLinearHol K : C(OmegaDomain, ℂ) → C(K, ℂ)) =
        ContinuousMap.restrict (K : Set OmegaDomain) := funext (restrictLinearHol_apply K)
    rw [← hfun]; exact htop.trans (iInf_const (a :=
      (compactSeminormCHol K).toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace))
  exact Topology.IsInducing.subtypeVal.withSeminorms hC

/-- Index set `{(m, n) ∈ ℕ × ℤ // |n| ≤ m}` parametrizing the nonzero Poisson Fourier modes
$P_n^{-m} \in \mathcal{H}(\Omega)$. -/
@[expose] def pfmIndex : Type := {p : ℕ × ℤ // p.2.natAbs ≤ p.1}

instance instDecidableEqPfmIndex : DecidableEq pfmIndex :=
  inferInstanceAs (DecidableEq {p : ℕ × ℤ // p.2.natAbs ≤ p.1})

/-- Degree projection `m : ℕ` of an index `u : pfmIndex`. -/
def pfmIndex.deg (u : pfmIndex) : ℕ := u.1.1

/-- Order projection `n : ℤ` of an index `u : pfmIndex`. -/
def pfmIndex.ord (u : pfmIndex) : ℤ := u.1.2

@[simp] theorem pfmIndex.deg_apply (u : pfmIndex) : u.deg = u.1.1 := by rw [pfmIndex.deg]

@[simp] theorem pfmIndex.ord_apply (u : pfmIndex) : u.ord = u.1.2 := by rw [pfmIndex.ord]

/-- Defining bound `|u.ord| ≤ u.deg` for `u : pfmIndex`. -/
theorem pfmIndex.natAbs_ord_le_deg (u : pfmIndex) : u.ord.natAbs ≤ u.deg := by
  rw [pfmIndex.ord_apply, pfmIndex.deg_apply]; exact u.2

@[ext] theorem pfmIndex.ext {u v : pfmIndex} (hdeg : u.1.1 = v.1.1) (hord : u.1.2 = v.1.2) :
    u = v :=
  Subtype.ext (Prod.ext hdeg hord)

/-- Schauder coefficient $c_{n, m}(F)$ of $F \in \mathcal{H}(\Omega)$:
$$c_{n, m}(F) = (2 m + 1) \binom{m + |n|}{|n|} \binom{m}{|n|}^{-1}
  \langle F, P_n^{-m} \rangle_\Omega.$$ -/
def pfmCoeff (m : ℕ) (n : ℤ) (F : holomorphicFunctionsOmega) : ℂ :=
  ((2 * (m : ℂ) + 1) * (((m + n.natAbs).choose n.natAbs : ℕ) : ℂ) *
    ((m.choose n.natAbs : ℕ) : ℂ)⁻¹) * omegaPairing F (pfmOmega m n)

theorem pfmCoeff_def (m : ℕ) (n : ℤ) (F : holomorphicFunctionsOmega) :
    pfmCoeff m n F =
      ((2 * (m : ℂ) + 1) * (((m + n.natAbs).choose n.natAbs : ℕ) : ℂ) *
        ((m.choose n.natAbs : ℕ) : ℂ)⁻¹) * omegaPairing F (pfmOmega m n) := by
  rw [pfmCoeff]

@[simp] theorem pfmCoeff_eq_zero_of_lt {m : ℕ} {n : ℤ} (h : m < n.natAbs)
    (F : holomorphicFunctionsOmega) : pfmCoeff m n F = 0 := by
  rw [pfmCoeff_def, pfmOmega_eq_zero_of_lt h, omegaPairing_zero_right, mul_zero]

/-- Continuous biorthogonal coordinate functional $\varphi_u \in \mathcal{H}(\Omega)'$ associated
to `u : pfmIndex`. -/
def pfmCoordCLM (u : pfmIndex) : StrongDual ℂ holomorphicFunctionsOmega :=
  ((2 * (u.1.1 : ℂ) + 1) * (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) *
    ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ)⁻¹) • omegaLinearLeft (pfmOmega u.1.1 u.1.2)

theorem pfmCoordCLM_def (u : pfmIndex) :
    pfmCoordCLM u =
      ((2 * (u.1.1 : ℂ) + 1) * (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) *
        ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ)⁻¹) • omegaLinearLeft (pfmOmega u.1.1 u.1.2) := by
  rw [pfmCoordCLM]

@[simp] theorem pfmCoordCLM_apply (u : pfmIndex) (F : holomorphicFunctionsOmega) :
    pfmCoordCLM u F = pfmCoeff u.1.1 u.1.2 F := by
  rw [pfmCoordCLM_def, smul_apply, omegaLinearLeft_apply, smul_eq_mul, pfmCoeff_def]

/-- Biorthogonality of `pfmCoeff` and `pfmOmega` on `pfmIndex`. -/
@[simp] theorem pfmCoeff_pfmOmega (u v : pfmIndex) :
    pfmCoeff u.1.1 u.1.2 (pfmOmega v.1.1 v.1.2) = if u = v then 1 else 0 := by
  rw [pfmCoeff_def, omegaPairing_pfmOmega]
  by_cases huv : u = v
  · subst huv
    have hch1 : ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos u.2).ne'
    have h2m1 : 2 * (u.1.1 : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (2 * (u.1.1 : ℝ) + 1) ≠ 0)
    have hch2 : (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    simp only [and_self, ↓reduceIte]
    field_simp [hch1, h2m1, hch2]
  · have hne : ¬ (v.1.1 = u.1.1 ∧ v.1.2 = u.1.2) :=
      fun ⟨h1, h2⟩ ↦ huv (pfmIndex.ext h1.symm h2.symm)
    simp only [hne, huv, ↓reduceIte, mul_zero]

/-- Biorthogonality of `pfmCoordCLM` and `pfmOmega` on `pfmIndex`. -/
theorem pfmCoordCLM_pfmOmega (u v : pfmIndex) :
    pfmCoordCLM u (pfmOmega v.1.1 v.1.2) = if u = v then 1 else 0 := by
  rw [pfmCoordCLM_apply, pfmCoeff_pfmOmega]

private abbrev pfmLiftIdx : Type := Σ pq : ℕ × ℕ, Fin (min pq.1 pq.2 + 1)

private def pfmIdxOf (t : pfmLiftIdx) : pfmIndex :=
  ⟨(max t.1.1 t.1.2 - t.2.1, (t.1.2 : ℤ) - (t.1.1 : ℤ)), by
    have hs : t.2.1 ≤ min t.1.1 t.1.2 := Nat.lt_succ_iff.mp t.2.2
    omega⟩

private def pfmCoeffOf (F : holomorphicFunctionsOmega) (t : pfmLiftIdx) : ℂ :=
  oldBasisCoeff t.1.1 t.1.2 F * (-1 : ℂ) ^ (max t.1.1 t.1.2 - min t.1.1 t.1.2) *
    ((aCoeff t.2.1 (max t.1.1 t.1.2) (min t.1.1 t.1.2) : ℚ) : ℂ)

private lemma norm_pfmCoeffOf_le (F : holomorphicFunctionsOmega) (t : pfmLiftIdx) :
    ‖pfmCoeffOf F t‖ ≤ ‖oldBasisCoeff t.1.1 t.1.2 F‖ := by
  rw [pfmCoeffOf, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hs : t.2.1 ≤ min t.1.1 t.1.2 := Nat.lt_succ_iff.mp t.2.2
  have hle : ‖((aCoeff t.2.1 (max t.1.1 t.1.2) (min t.1.1 t.1.2) : ℚ) : ℂ)‖ ≤ 1 :=
    norm_aCoeff_complex_le_one hs (min_le_max)
  exact mul_le_of_le_one_right (norm_nonneg _) hle

private lemma summable_pfmLift_weighted (F : holomorphicFunctionsOmega) {B : ℝ} (hB : 1 ≤ B) :
    Summable (fun t : pfmLiftIdx ↦ ‖pfmCoeffOf F t‖ * B ^ ((pfmIdxOf t).1.1 + 1)) := by
  obtain ⟨M, hM0, hMF⟩ := norm_oldBasisCoeff_le F (by linarith : 0 < 4 * B)
    (by linarith : 0 < 4 * B)
  have hB0 : 0 < B := by linarith
  have hdom : Summable (fun t : pfmLiftIdx ↦
      (M * B) * ((1 / 4 : ℝ) ^ t.1.1 * (1 / 2 : ℝ) ^ t.1.2)) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have h4 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := summable_geometric_two
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun ⟨p, q⟩ ↦ ?_)
      ((h4.mul_of_nonneg h4 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (M * B))
    rw [tsum_fintype,
      show (∑ _b : Fin (min p q + 1),
          (M * B) * ((1 / 4 : ℝ) ^ (⟨(p, q), _b⟩ : pfmLiftIdx).1.1 *
            (1 / 2 : ℝ) ^ (⟨(p, q), _b⟩ : pfmLiftIdx).1.2)) =
          ∑ _b ∈ Finset.univ, (M * B) * ((1 / 4 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) from rfl,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((min p q + 1 : ℕ) : ℝ) ≤ 2 ^ p := by
      have h1 : min p q + 1 ≤ p + 1 := Nat.succ_le_succ (min_le_left p q)
      have h2 : p + 1 ≤ 2 ^ p := Nat.succ_le_of_lt p.lt_two_pow_self
      exact_mod_cast h1.trans h2
    calc ((min p q + 1 : ℕ) : ℝ) * ((M * B) * ((1 / 4 : ℝ) ^ p * (1 / 2 : ℝ) ^ q))
        ≤ 2 ^ p * ((M * B) * ((1 / 4 : ℝ) ^ p * (1 / 2 : ℝ) ^ q)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (M * B) * ((2 * (1 / 4 : ℝ)) ^ p * (1 / 2 : ℝ) ^ q) := by
          rw [mul_pow]; ring
      _ = (M * B) * ((1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by norm_num
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨⟨p, q⟩, s⟩ ↦ ?_) hdom
  have hdeg : (pfmIdxOf ⟨(p, q), s⟩).1.1 + 1 ≤ p + q + 1 := by
    change max p q - s.1 + 1 ≤ p + q + 1; omega
  have hpow : B ^ ((pfmIdxOf ⟨(p, q), s⟩).1.1 + 1) ≤ B ^ (p + q + 1) :=
    pow_le_pow_right₀ hB hdeg
  have hcoef : ‖pfmCoeffOf F ⟨(p, q), s⟩‖ ≤ M / ((4 * B) ^ p * (4 * B) ^ q) :=
    (norm_pfmCoeffOf_le F ⟨(p, q), s⟩).trans (hMF p q)
  calc ‖pfmCoeffOf F ⟨(p, q), s⟩‖ * B ^ ((pfmIdxOf ⟨(p, q), s⟩).1.1 + 1)
      ≤ (M / ((4 * B) ^ p * (4 * B) ^ q)) * B ^ (p + q + 1) :=
        mul_le_mul hcoef hpow (by positivity) (by positivity)
    _ ≤ (M * B) * ((1 / 4 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by
        have h1 : (M / ((4 * B) ^ p * (4 * B) ^ q)) * B ^ (p + q + 1) =
            (M * B) * ((1 / 4 : ℝ) ^ p * (1 / 4 : ℝ) ^ q) := by
          rw [pow_add, pow_add, pow_one, mul_pow, mul_pow, one_div, inv_pow, inv_pow]
          field_simp [hB0.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) q)
            (by positivity))
          (by positivity)

private lemma summable_pfmLift_seminorm (F : holomorphicFunctionsOmega)
    (K : Compacts OmegaDomain) :
    Summable (fun t : pfmLiftIdx ↦ ‖pfmCoeffOf F t‖ *
      compactSeminormOmega K (pfmOmega (pfmIdxOf t).1.1 (pfmIdxOf t).1.2)) := by
  obtain ⟨B, hB1, hBK⟩ := exists_norm_pfmFun_le_of_isCompact K.2
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (norm_nonneg _) (apply_nonneg (compactSeminormOmega K) _))
    (fun t ↦ ?_) (summable_pfmLift_weighted F hB1)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [compactSeminormOmega_apply]
  exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
    rw [ContinuousMap.restrict_apply, coe_pfmOmega_apply]
    exact hBK _ _ x.1 x.2

private lemma hasSum_pfmLift (F : holomorphicFunctionsOmega) :
    HasSum (fun t : pfmLiftIdx ↦
      pfmCoeffOf F t • pfmOmega (pfmIdxOf t).1.1 (pfmIdxOf t).1.2) F := by
  have hsum : Summable (fun t : pfmLiftIdx ↦
      pfmCoeffOf F t • pfmOmega (pfmIdxOf t).1.1 (pfmIdxOf t).1.2) :=
    summable_holomorphicFunctionsOmega_of_norm_le _ fun K ↦
      ⟨fun t ↦ ‖pfmCoeffOf F t‖ *
          compactSeminormOmega K (pfmOmega (pfmIdxOf t).1.1 (pfmIdxOf t).1.2),
        summable_pfmLift_seminorm F K, fun t x hx ↦ by
          simp only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, norm_mul,
            compactSeminormOmega_apply]
          rw [← ContinuousMap.restrict_apply
            ((pfmOmega (pfmIdxOf t).1.1 (pfmIdxOf t).1.2 : holomorphicFunctionsOmega) :
              C(OmegaDomain, ℂ)) (K : Set OmegaDomain) ⟨x, hx⟩]
          exact mul_le_mul_of_nonneg_left
            (ContinuousMap.norm_coe_le_norm
              (((pfmOmega (pfmIdxOf t).1.1 (pfmIdxOf t).1.2 : holomorphicFunctionsOmega) :
                C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)) ⟨x, hx⟩)
            (norm_nonneg _)⟩
  obtain ⟨H, hH⟩ := hsum
  have hfib : ∀ pq : ℕ × ℕ, HasSum (fun s : Fin (min pq.1 pq.2 + 1) ↦
      pfmCoeffOf F ⟨pq, s⟩ • pfmOmega (pfmIdxOf ⟨pq, s⟩).1.1 (pfmIdxOf ⟨pq, s⟩).1.2)
      (oldBasisCoeff pq.1 pq.2 F • oldBasisOmega pq.1 pq.2) := by
    rintro ⟨p, q⟩
    have hsum_eq :
        (∑ s : Fin (min p q + 1),
          pfmCoeffOf F ⟨(p, q), s⟩ • pfmOmega (pfmIdxOf ⟨(p, q), s⟩).1.1
            (pfmIdxOf ⟨(p, q), s⟩).1.2) =
        oldBasisCoeff p q F • oldBasisOmega p q := by
      have hterm :
          (fun s : Fin (min p q + 1) ↦
            pfmCoeffOf F ⟨(p, q), s⟩ •
              pfmOmega (pfmIdxOf ⟨(p, q), s⟩).1.1 (pfmIdxOf ⟨(p, q), s⟩).1.2) =
          fun s : Fin (min p q + 1) ↦
            (oldBasisCoeff p q F * (-1 : ℂ) ^ (max p q - min p q) *
              ((aCoeff s.1 (max p q) (min p q) : ℚ) : ℂ)) •
              pfmOmega (max p q - s.1) ((q : ℤ) - (p : ℤ)) := by
        ext s; rfl
      rw [hterm, Fin.sum_univ_eq_sum_range
        (fun s ↦ (oldBasisCoeff p q F * (-1 : ℂ) ^ (max p q - min p q) *
          ((aCoeff s (max p q) (min p q) : ℚ) : ℂ)) •
          pfmOmega (max p q - s) ((q : ℤ) - (p : ℤ))) (min p q + 1),
        oldBasisOmega_eq_sum_pfmOmega p q, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul]
    rw [← hsum_eq]
    exact hasSum_fintype (fun s : Fin (min p q + 1) ↦
      pfmCoeffOf F ⟨(p, q), s⟩ • pfmOmega (pfmIdxOf ⟨(p, q), s⟩).1.1
        (pfmIdxOf ⟨(p, q), s⟩).1.2)
  have hHF : H = F := (hH.sigma hfib).unique (hasSum_oldBasisOmega F)
  rwa [hHF] at hH

private def pfmFiberCoeff (F : holomorphicFunctionsOmega) (u : pfmIndex) : ℂ :=
  ∑' x : {t : pfmLiftIdx // pfmIdxOf t = u}, pfmCoeffOf F x.1

private lemma summable_pfmFiberCoeff (F : holomorphicFunctionsOmega) (u : pfmIndex) :
    Summable (fun x : {t : pfmLiftIdx // pfmIdxOf t = u} ↦ ‖pfmCoeffOf F x.1‖) := by
  have h1 : Summable (fun t : pfmLiftIdx ↦ ‖pfmCoeffOf F t‖) := by
    simpa using summable_pfmLift_weighted F (B := 1) le_rfl
  exact h1.comp_injective Subtype.val_injective

private lemma hasSum_pfmFiberCoeff_pfmOmega (F : holomorphicFunctionsOmega) :
    HasSum (fun u : pfmIndex ↦ pfmFiberCoeff F u • pfmOmega u.1.1 u.1.2) F := by
  have htotal : HasSum
      (fun x : (Σ u : pfmIndex, {t : pfmLiftIdx // pfmIdxOf t = u}) ↦
        pfmCoeffOf F x.2.1 • pfmOmega (pfmIdxOf x.2.1).1.1 (pfmIdxOf x.2.1).1.2) F :=
    (Equiv.sigmaFiberEquiv pfmIdxOf).hasSum_iff.mpr (hasSum_pfmLift F)
  refine htotal.sigma fun u ↦ ?_
  have hc : HasSum (fun x : {t : pfmLiftIdx // pfmIdxOf t = u} ↦ pfmCoeffOf F x.1)
      (pfmFiberCoeff F u) :=
    (Summable.of_norm (summable_pfmFiberCoeff F u)).hasSum
  let L : ℂ →L[ℂ] holomorphicFunctionsOmega :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (pfmOmega u.1.1 u.1.2)
  refine (L.hasSum hc).congr_fun fun x ↦ ?_
  simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, x.2]

private lemma pfmFiberCoeff_eq_pfmCoeff (F : holomorphicFunctionsOmega) (u : pfmIndex) :
    pfmFiberCoeff F u = pfmCoeff u.1.1 u.1.2 F := by
  have hmap := (pfmCoordCLM u).hasSum (hasSum_pfmFiberCoeff_pfmOmega F)
  have hcongr : (fun v : pfmIndex ↦ (pfmCoordCLM u) (pfmFiberCoeff F v • pfmOmega v.1.1 v.1.2)) =
      fun v : pfmIndex ↦ if v = u then pfmFiberCoeff F u else 0 := by
    ext v
    rw [_root_.map_smul, pfmCoordCLM_pfmOmega, smul_eq_mul]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu, Ne.symm hvu]
  change HasSum (fun v : pfmIndex ↦ (pfmCoordCLM u) (pfmFiberCoeff F v • pfmOmega v.1.1 v.1.2))
    (pfmCoordCLM u F) at hmap
  rw [hcongr, pfmCoordCLM_apply] at hmap
  exact (hasSum_ite_eq u (pfmFiberCoeff F u)).unique hmap

/-- Absolute compact-seminorm summability of the PFM Schauder expansion of
$F \in \mathcal{H}(\Omega)$. -/
theorem summable_norm_pfmCoeff_mul_restrict (F : holomorphicFunctionsOmega)
    (K : Compacts OmegaDomain) :
    Summable (fun u : pfmIndex ↦ ‖pfmCoeff u.1.1 u.1.2 F‖ *
      ‖((pfmOmega u.1.1 u.1.2 : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖) := by
  have hsigma : Summable
      (fun x : (Σ u : pfmIndex, {t : pfmLiftIdx // pfmIdxOf t = u}) ↦
        ‖pfmCoeffOf F x.2.1‖ *
          compactSeminormOmega K (pfmOmega (pfmIdxOf x.2.1).1.1 (pfmIdxOf x.2.1).1.2)) :=
    (Equiv.sigmaFiberEquiv pfmIdxOf).summable_iff.mpr (summable_pfmLift_seminorm F K)
  rw [summable_sigma_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _)
    (apply_nonneg (compactSeminormOmega K) _))] at hsigma
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun u ↦ ?_) hsigma.2
  rw [← pfmFiberCoeff_eq_pfmCoeff F u, ← compactSeminormOmega_apply]
  have hnorm_le : ‖pfmFiberCoeff F u‖ ≤
      ∑' x : {t : pfmLiftIdx // pfmIdxOf t = u}, ‖pfmCoeffOf F x.1‖ :=
    norm_tsum_le_tsum_norm (summable_pfmFiberCoeff F u)
  calc ‖pfmFiberCoeff F u‖ * compactSeminormOmega K (pfmOmega u.1.1 u.1.2)
      ≤ (∑' x : {t : pfmLiftIdx // pfmIdxOf t = u}, ‖pfmCoeffOf F x.1‖) *
          compactSeminormOmega K (pfmOmega u.1.1 u.1.2) :=
        mul_le_mul_of_nonneg_right hnorm_le (apply_nonneg (compactSeminormOmega K) _)
    _ = ∑' x : {t : pfmLiftIdx // pfmIdxOf t = u},
          ‖pfmCoeffOf F x.1‖ * compactSeminormOmega K (pfmOmega u.1.1 u.1.2) :=
        (tsum_mul_right).symm
    _ = ∑' x : {t : pfmLiftIdx // pfmIdxOf t = u},
          ‖pfmCoeffOf F x.1‖ *
            compactSeminormOmega K (pfmOmega (pfmIdxOf x.1).1.1 (pfmIdxOf x.1).1.2) := by
        refine tsum_congr fun x ↦ by rw [x.2]

/-- **Unconditional PFM Schauder expansion**: every
$F \in \mathcal{H}(\Omega)$ expands unconditionally as $\sum_{(m,n) \in \mathrm{pfmIndex}}
c_{n,m}(F)\, P_n^{-m}$ in `holomorphicFunctionsOmega`. -/
theorem hasSum_pfmOmega (F : holomorphicFunctionsOmega) :
    HasSum (fun u : pfmIndex ↦ pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2) F := by
  refine (hasSum_pfmFiberCoeff_pfmOmega F).congr_fun fun u ↦ ?_
  rw [pfmFiberCoeff_eq_pfmCoeff F u]

/-- Locally uniform convergence on `OmegaDomain` of the PFM Schauder expansion of
$F \in \mathcal{H}(\Omega)$. -/
theorem tendstoLocallyUniformly_pfmOmega (F : holomorphicFunctionsOmega) :
    TendstoLocallyUniformly (fun (s : Finset pfmIndex) (x : OmegaDomain) ↦
        ∑ u ∈ s, pfmCoeff u.1.1 u.1.2 F * pfmFun u.1.1 u.1.2 x)
      (F : C(OmegaDomain, ℂ)) atTop := by
  simpa only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, coe_pfmOmega_apply] using
    (hasSum_holomorphicFunctionsOmega_iff_tendstoLocallyUniformly _ F).mp (hasSum_pfmOmega F)

/-- **Theorem `\label{thm:SchauderbasisIntro}`**: the Poisson Fourier modes
$\{P_n^{-m} : m \in \mathbb{N}_0, |n| \le m\}$ form an unconditional Schauder basis of
$\mathcal{H}(\Omega)$. -/
def pfmSchauderBasis :
    LocallyConvex.UnconditionalSchauderBasis pfmIndex ℂ holomorphicFunctionsOmega where
  basis u := pfmOmega u.1.1 u.1.2
  coord := pfmCoordCLM
  ortho u v := by
    classical
    rw [pfmCoordCLM_pfmOmega]
    by_cases h : u = v
    · subst h; rw [@Pi.single_eq_same pfmIndex (fun _ ↦ ℂ) _ (Classical.decEq _) u 1]; simp
    · rw [@Pi.single_eq_of_ne pfmIndex (fun _ ↦ ℂ) _ (Classical.decEq _) v u h 1,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  expansion F := by simpa only [pfmCoordCLM_apply] using hasSum_pfmOmega F

theorem pfmSchauderBasis_def :
    (pfmSchauderBasis : pfmIndex → holomorphicFunctionsOmega) =
      fun u ↦ pfmOmega u.1.1 u.1.2 := by
  ext u x
  show (pfmSchauderBasis.basis u : C(OmegaDomain, ℂ)) x =
    (pfmOmega u.1.1 u.1.2 : C(OmegaDomain, ℂ)) x
  rw [pfmSchauderBasis]

@[simp] theorem pfmSchauderBasis_apply (u : pfmIndex) :
    pfmSchauderBasis u = pfmOmega u.1.1 u.1.2 := by
  ext x
  show (pfmSchauderBasis.basis u : C(OmegaDomain, ℂ)) x =
    (pfmOmega u.1.1 u.1.2 : C(OmegaDomain, ℂ)) x
  rw [pfmSchauderBasis]

@[simp] theorem pfmSchauderBasis_coord_apply (u : pfmIndex) (F : holomorphicFunctionsOmega) :
    pfmSchauderBasis.coord u F = pfmCoeff u.1.1 u.1.2 F := by
  show pfmSchauderBasis.coord u F = pfmCoeff u.1.1 u.1.2 F
  rw [pfmSchauderBasis]
  exact pfmCoordCLM_apply u F

/-- `pfmSchauderBasis` is an absolute Schauder basis of `holomorphicFunctionsOmega`. -/
theorem isAbsolute_pfmSchauderBasis : pfmSchauderBasis.IsAbsolute := by
  rw [pfmSchauderBasis.isAbsolute_iff_withSeminorms withSeminorms_compactSeminormOmega]
  intro K F
  simpa only [pfmSchauderBasis_coord_apply, pfmSchauderBasis_apply, compactSeminormOmega_apply]
    using summable_norm_pfmCoeff_mul_restrict F K

/-- Uniqueness of coefficients in any unconditionally convergent PFM expansion in
`holomorphicFunctionsOmega` (`l.637–648`). -/
theorem eq_pfmCoeff_of_hasSum {c : pfmIndex → ℂ} {F : holomorphicFunctionsOmega}
    (h : HasSum (fun u : pfmIndex ↦ c u • pfmOmega u.1.1 u.1.2) F) (u : pfmIndex) :
    c u = pfmCoeff u.1.1 u.1.2 F := by
  have h' : HasSum (fun v : pfmIndex ↦ c v • pfmSchauderBasis v) F := by
    simpa only [pfmSchauderBasis_apply] using h
  simpa only [pfmSchauderBasis_coord_apply] using
    (pfmSchauderBasis.coord_eq_of_hasSum h' u).symm

private def pfmSigmaIccEquiv :
    (Σ m : ℕ, {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)}) ≃ pfmIndex where
  toFun mn := ⟨(mn.1, mn.2.1), by
    rcases Finset.mem_Icc.mp mn.2.2 with ⟨h1, h2⟩; omega⟩
  invFun u := ⟨u.1.1, ⟨u.1.2, Finset.mem_Icc.mpr ⟨by have := u.2; omega,
    by have := u.2; omega⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Iterated degree-by-degree PFM expansion**: for every
$F \in \mathcal{H}(\Omega)$,
$$F = \sum_{m=0}^\infty \sum_{n=-m}^m c_{n,m}(F)\, P_n^{-m}$$
converges in `holomorphicFunctionsOmega`. -/
theorem hasSum_degree_pfmOmega (F : holomorphicFunctionsOmega) :
    HasSum (fun m : ℕ ↦ ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      pfmCoeff m n F • pfmOmega m n) F := by
  have hsig : HasSum
      (fun mn : (Σ m : ℕ, {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)}) ↦
        pfmCoeff mn.1 mn.2.1 F • pfmOmega mn.1 mn.2.1) F :=
    pfmSigmaIccEquiv.hasSum_iff.mpr (hasSum_pfmOmega F)
  refine hsig.sigma fun m ↦ ?_
  have hsum_eq :
      (∑ n : {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)}, pfmCoeff m n.1 F • pfmOmega m n.1) =
      ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), pfmCoeff m n F • pfmOmega m n := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.Icc (-(m : ℤ)) (m : ℤ))
      (fun n ↦ pfmCoeff m n F • pfmOmega m n)
  rw [← hsum_eq]
  exact hasSum_fintype
    (fun n : {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)} ↦ pfmCoeff m n.1 F • pfmOmega m n.1)

/-! ### 4. Orthonormal PFM Schauder basis $\{Y_n^{-m}\}$ -/

/-- Binomial upper bound $|a_{s, m, n}| \le \binom{m - s}{n - s}$ (`\label{rem:PFMSchauderbasis}`,
`l.1003`) for `s ≤ n ≤ m`. -/
theorem abs_aCoeff_le_choose {s m n : ℕ} (hs : s ≤ n) (hn : n ≤ m) :
    |(aCoeff s m n : ℝ)| ≤ ((m - s).choose (n - s) : ℝ) := by
  have h1 : |(aCoeff s m n : ℝ)| ≤ 1 := abs_aCoeff_real_le_one hs hn
  have h2 : (1 : ℝ) ≤ ((m - s).choose (n - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - s ≤ m - s)
  exact h1.trans h2

private lemma ring_choose_neg_succ_nat (m d : ℕ) :
    Ring.choose (-(m : ℂ) - 1) d = (-1 : ℂ) ^ d * ((m + d).choose d : ℂ) := by
  have h := Ring.choose_neg ((m : ℂ) + 1) d
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    show -((m : ℂ) + 1) = -(m : ℂ) - 1 by ring,
    show (m : ℂ) + 1 + (d : ℂ) - 1 = ((m + d : ℕ) : ℂ) by push_cast; ring,
    Ring.choose_natCast] at h
  exact h

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]; norm_num
  · rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have hadd : Complex.log z * (1 / 2 : ℂ) + Complex.log z * (1 / 2 : ℂ) = Complex.log z := by
      ring
    rw [hadd, Complex.exp_log hz]

private lemma norm_cpow_half_sq (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), norm_zero]; norm_num
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, sq, ← Real.exp_add]
    have hre : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h12, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re]
      ring
    rw [hre, add_halves, Real.exp_log (norm_pos_iff.mpr hz)]

/-- Normalization factor $\sqrt{2m+1}\, \binom{m}{|n|}^{-1/2} \binom{-m-1}{|n|}^{1/2}$ defining
the orthonormal Poisson Fourier mode $Y_n^{-m}$ (`\label{rem:PFMSchauderbasis}`, `l.1001`,
`l.1381`). -/
def orthonormalPFMScale (m : ℕ) (n : ℤ) : ℂ :=
  (Real.sqrt (2 * (m : ℝ) + 1) : ℂ) *
    (((m.choose n.natAbs : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (Ring.choose (-(m : ℂ) - 1) n.natAbs) ^ (1 / 2 : ℂ)

theorem orthonormalPFMScale_def (m : ℕ) (n : ℤ) :
    orthonormalPFMScale m n =
      (Real.sqrt (2 * (m : ℝ) + 1) : ℂ) *
        (((m.choose n.natAbs : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (Ring.choose (-(m : ℂ) - 1) n.natAbs) ^ (1 / 2 : ℂ) := by
  rw [orthonormalPFMScale]

@[simp] theorem orthonormalPFMScale_neg (m : ℕ) (n : ℤ) :
    orthonormalPFMScale m (-n) = orthonormalPFMScale m n := by
  simp [orthonormalPFMScale_def]

/-- Squared modulus of `orthonormalPFMScale` on `pfmIndex`. -/
theorem norm_sq_orthonormalPFMScale (u : pfmIndex) :
    ‖orthonormalPFMScale u.1.1 u.1.2‖ ^ 2 =
      (2 * (u.1.1 : ℝ) + 1) * ((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℝ) /
        (u.1.1.choose u.1.2.natAbs : ℝ) := by
  set m := u.1.1
  set d := u.1.2.natAbs
  have hd : d ≤ m := u.2
  have h2m1 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  have hch_pos : 0 < (m.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hrpow_pos : 0 ≤ (m.choose d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hch_pos.le _
  rw [orthonormalPFMScale_def, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hrpow_pos, mul_pow, mul_pow,
    Real.sq_sqrt h2m1, norm_cpow_half_sq, ring_choose_neg_succ_nat, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  have hrpow_sq : ((m.choose d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (m.choose d : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hch_pos.le]
    norm_num [Real.rpow_neg_one]
  rw [hrpow_sq]; ring

/-- Nonvanishing of `orthonormalPFMScale` for every `u : pfmIndex`. -/
theorem orthonormalPFMScale_ne_zero (u : pfmIndex) :
    orthonormalPFMScale u.1.1 u.1.2 ≠ 0 := by
  intro h0
  have hsq := norm_sq_orthonormalPFMScale u
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < (2 * (u.1.1 : ℝ) + 1) * ((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℝ) /
      (u.1.1.choose u.1.2.natAbs : ℝ) := by
    have h1 : 0 < (u.1.1.choose u.1.2.natAbs : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos u.2)
    have h2 : 0 < ((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
    positivity
  linarith

/-- Complex square of `orthonormalPFMScale` on `pfmIndex` (preserving the `(-1)^|n|` phase used in
complex zonal harmonics). -/
theorem orthonormalPFMScale_sq (u : pfmIndex) :
    orthonormalPFMScale u.1.1 u.1.2 ^ 2 =
      (-1 : ℂ) ^ u.1.2.natAbs * (2 * (u.1.1 : ℂ) + 1) *
        ((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℂ) /
        (u.1.1.choose u.1.2.natAbs : ℂ) := by
  set m := u.1.1
  set d := u.1.2.natAbs
  have hd : d ≤ m := u.2
  have h2m1 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  have hch_pos : 0 < (m.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [orthonormalPFMScale_def, mul_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt h2m1,
    ← Complex.ofReal_pow, cpow_half_sq, ring_choose_neg_succ_nat]
  have hrpow_sq : ((m.choose d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (m.choose d : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hch_pos.le]
    norm_num [Real.rpow_neg_one]
  rw [hrpow_sq]; push_cast; ring

/-- Orthonormal Poisson Fourier mode $Y_n^{-m} \in \mathcal{H}(\Omega)$ for `u = ⟨(m, n), hn⟩`. -/
def orthonormalPFM (u : pfmIndex) : holomorphicFunctionsOmega :=
  orthonormalPFMScale u.1.1 u.1.2 • pfmOmega u.1.1 u.1.2

theorem orthonormalPFM_def (u : pfmIndex) :
    orthonormalPFM u = orthonormalPFMScale u.1.1 u.1.2 • pfmOmega u.1.1 u.1.2 := by
  rw [orthonormalPFM]

@[simp] theorem coe_orthonormalPFM_apply (u : pfmIndex) (x : OmegaDomain) :
    ((orthonormalPFM u : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x =
      orthonormalPFMScale u.1.1 u.1.2 * pfmFun u.1.1 u.1.2 x := by
  rw [orthonormalPFM_def, Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul,
    coe_pfmOmega_apply]

/-- Orthonormality of $\{Y_n^{-m}\}$ with respect to `omegaPairing`:
$\langle Y_u, Y_v \rangle_\Omega = \delta_{u, v}$. -/
@[simp] theorem omegaPairing_orthonormalPFM (u v : pfmIndex) :
    omegaPairing (orthonormalPFM u) (orthonormalPFM v) = if u = v then 1 else 0 := by
  rw [orthonormalPFM_def, orthonormalPFM_def, omegaPairing_smul_left, omegaPairing_smul_right,
    omegaPairing_pfmOmega]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, norm_sq_orthonormalPFMScale u]
    push_cast
    have hch1 : ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos u.2).ne'
    have h2m1 : 2 * (u.1.1 : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (2 * (u.1.1 : ℝ) + 1) ≠ 0)
    have hch2 : (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    field_simp [hch1, h2m1, hch2]
  · have hne : ¬ (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) :=
      fun ⟨h1, h2⟩ ↦ huv (pfmIndex.ext h1 h2)
    simp only [hne, huv, ↓reduceIte, mul_zero]

/-- Continuous coordinate functional $F \mapsto \langle F, Y_u \rangle_\Omega$ for the orthonormal
PFM basis. -/
def orthonormalPFMCoordCLM (u : pfmIndex) : StrongDual ℂ holomorphicFunctionsOmega :=
  omegaLinearLeft (orthonormalPFM u)

theorem orthonormalPFMCoordCLM_def (u : pfmIndex) :
    orthonormalPFMCoordCLM u = omegaLinearLeft (orthonormalPFM u) := by
  rw [orthonormalPFMCoordCLM]

@[simp] theorem orthonormalPFMCoordCLM_apply (u : pfmIndex) (F : holomorphicFunctionsOmega) :
    orthonormalPFMCoordCLM u F = omegaPairing F (orthonormalPFM u) := by
  rw [orthonormalPFMCoordCLM_def, omegaLinearLeft_apply]

/-- Relation between `orthonormalPFMCoordCLM` and `pfmCoordCLM`. -/
theorem orthonormalPFMCoordCLM_eq_inv_smul (u : pfmIndex) :
    orthonormalPFMCoordCLM u = (orthonormalPFMScale u.1.1 u.1.2)⁻¹ • pfmCoordCLM u := by
  ext F
  rw [orthonormalPFMCoordCLM_apply, orthonormalPFM_def, omegaPairing_smul_right,
    smul_apply, pfmCoordCLM_apply, pfmCoeff_def, smul_eq_mul]
  have hmul : orthonormalPFMScale u.1.1 u.1.2 * conj (orthonormalPFMScale u.1.1 u.1.2) =
      (2 * (u.1.1 : ℂ) + 1) * (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) *
        ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ)⁻¹ := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_sq_orthonormalPFMScale u]
    push_cast; ring
  have hne : orthonormalPFMScale u.1.1 u.1.2 ≠ 0 := orthonormalPFMScale_ne_zero u
  apply mul_left_cancel₀ hne
  calc orthonormalPFMScale u.1.1 u.1.2 *
          (conj (orthonormalPFMScale u.1.1 u.1.2) * omegaPairing F (pfmOmega u.1.1 u.1.2))
      = (orthonormalPFMScale u.1.1 u.1.2 * conj (orthonormalPFMScale u.1.1 u.1.2)) *
          omegaPairing F (pfmOmega u.1.1 u.1.2) := by ring
    _ = ((2 * (u.1.1 : ℂ) + 1) * (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) *
          ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ)⁻¹) * omegaPairing F (pfmOmega u.1.1 u.1.2) := by
        rw [hmul]
    _ = orthonormalPFMScale u.1.1 u.1.2 *
          ((orthonormalPFMScale u.1.1 u.1.2)⁻¹ *
            (((2 * (u.1.1 : ℂ) + 1) * (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) *
              ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ)⁻¹) *
              omegaPairing F (pfmOmega u.1.1 u.1.2))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **Remark `\label{rem:PFMSchauderbasis}`**: the orthonormal Poisson Fourier modes
$\{Y_n^{-m} : m \in \mathbb{N}_0, |n| \le m\}$ form an unconditional Schauder basis of
$\mathcal{H}(\Omega)$. -/
def orthonormalPFMSchauderBasis :
    LocallyConvex.UnconditionalSchauderBasis pfmIndex ℂ holomorphicFunctionsOmega where
  basis := orthonormalPFM
  coord := orthonormalPFMCoordCLM
  ortho u v := by
    classical
    rw [orthonormalPFMCoordCLM_apply, omegaPairing_orthonormalPFM]
    by_cases h : u = v
    · subst h; rw [@Pi.single_eq_same pfmIndex (fun _ ↦ ℂ) _ (Classical.decEq _) u 1]; simp
    · rw [@Pi.single_eq_of_ne pfmIndex (fun _ ↦ ℂ) _ (Classical.decEq _) v u h 1]
      simp [Ne.symm h]
  expansion F := by
    refine (hasSum_pfmOmega F).congr_fun fun u ↦ ?_
    rw [orthonormalPFMCoordCLM_eq_inv_smul, smul_apply, pfmCoordCLM_apply,
      orthonormalPFM_def, smul_eq_mul, smul_smul, mul_right_comm,
      inv_mul_cancel₀ (orthonormalPFMScale_ne_zero u), one_mul]

@[simp] theorem orthonormalPFMSchauderBasis_apply (u : pfmIndex) :
    orthonormalPFMSchauderBasis u = orthonormalPFM u := by rw [orthonormalPFMSchauderBasis]

@[simp] theorem orthonormalPFMSchauderBasis_coord_apply (u : pfmIndex)
    (F : holomorphicFunctionsOmega) :
    orthonormalPFMSchauderBasis.coord u F = omegaPairing F (orthonormalPFM u) := by
  rw [orthonormalPFMSchauderBasis, orthonormalPFMCoordCLM_apply]

/-- `orthonormalPFMSchauderBasis` is an absolute Schauder basis of `holomorphicFunctionsOmega`. -/
theorem isAbsolute_orthonormalPFMSchauderBasis : orthonormalPFMSchauderBasis.IsAbsolute := by
  rw [LocallyConvex.SchauderBasis.isAbsolute_iff (b := orthonormalPFMSchauderBasis)]
  intro p hp F
  refine ((LocallyConvex.SchauderBasis.isAbsolute_iff (b := pfmSchauderBasis)).mp
    isAbsolute_pfmSchauderBasis p hp F).congr fun u ↦ ?_
  have hc : orthonormalPFMSchauderBasis.coord u F =
      (orthonormalPFMScale u.1.1 u.1.2)⁻¹ * pfmSchauderBasis.coord u F := by
    rw [orthonormalPFMSchauderBasis_coord_apply, ← orthonormalPFMCoordCLM_apply,
      orthonormalPFMCoordCLM_eq_inv_smul, smul_apply, pfmCoordCLM_apply,
      pfmSchauderBasis_coord_apply, smul_eq_mul]
  rw [hc, orthonormalPFMSchauderBasis_apply, orthonormalPFM_def, map_smul_eq_mul, norm_mul,
    norm_inv, pfmSchauderBasis_apply]
  have hne : ‖orthonormalPFMScale u.1.1 u.1.2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (orthonormalPFMScale_ne_zero u)
  field_simp [hne]

/-! ### 5. Induced Schauder bases on $\mathcal{A}(\widehat{\mathbb{C}})$ and
$\mathcal{A}(\mathbb{D})$ -/

/-- **Corollary `\label{cor:starproductspaces}`(a)**: the restrictions
$\{P_n^{-m}|_{\mathrm{L}_{\widehat{\mathbb{C}}}} : m \in \mathbb{N}_0, |n| \le m\}$ form an
unconditional Schauder basis of the spherical shadow space `ShadowSpaceSphere`. -/
def pfmShadowSphereBasis :
    LocallyConvex.UnconditionalSchauderBasis pfmIndex ℂ ShadowSpaceSphere :=
  pfmSchauderBasis.map holomorphicOmegaEquivShadowSphere

theorem pfmShadowSphereBasis_def :
    pfmShadowSphereBasis = pfmSchauderBasis.map holomorphicOmegaEquivShadowSphere := by
  rw [pfmShadowSphereBasis]

@[simp] theorem pfmShadowSphereBasis_apply (u : pfmIndex) :
    pfmShadowSphereBasis u = holomorphicOmegaEquivShadowSphere (pfmOmega u.1.1 u.1.2) := by
  rw [pfmShadowSphereBasis_def, LocallyConvex.SchauderBasis.map_apply, pfmSchauderBasis_apply]

@[simp] theorem pfmShadowSphereBasis_coord_apply (u : pfmIndex) (f : ShadowSpaceSphere) :
    pfmShadowSphereBasis.coord u f =
      pfmCoeff u.1.1 u.1.2 (holomorphicOmegaEquivShadowSphere.symm f) := by
  rw [pfmShadowSphereBasis_def, LocallyConvex.SchauderBasis.map_coord_apply,
    pfmSchauderBasis_coord_apply]

/-- `pfmShadowSphereBasis` is an absolute Schauder basis of `ShadowSpaceSphere`. -/
theorem isAbsolute_pfmShadowSphereBasis : pfmShadowSphereBasis.IsAbsolute := by
  rw [pfmShadowSphereBasis_def, LocallyConvex.SchauderBasis.isAbsolute_map_iff]
  exact isAbsolute_pfmSchauderBasis

/-- **Corollary `\label{cor:starproductspaces}`(b)**: the restrictions
$\{P_n^{-m}|_{\mathrm{L}_{\mathbb{D}}} : m \in \mathbb{N}_0, |n| \le m\}$ form an unconditional
Schauder basis of the hyperbolic shadow space `ShadowSpaceDisc`. -/
def pfmShadowDiscBasis :
    LocallyConvex.UnconditionalSchauderBasis pfmIndex ℂ ShadowSpaceDisc :=
  pfmSchauderBasis.map holomorphicOmegaEquivShadowDisc

theorem pfmShadowDiscBasis_def :
    pfmShadowDiscBasis = pfmSchauderBasis.map holomorphicOmegaEquivShadowDisc := by
  rw [pfmShadowDiscBasis]

@[simp] theorem pfmShadowDiscBasis_apply (u : pfmIndex) :
    pfmShadowDiscBasis u = holomorphicOmegaEquivShadowDisc (pfmOmega u.1.1 u.1.2) := by
  rw [pfmShadowDiscBasis_def, LocallyConvex.SchauderBasis.map_apply, pfmSchauderBasis_apply]

@[simp] theorem pfmShadowDiscBasis_coord_apply (u : pfmIndex) (f : ShadowSpaceDisc) :
    pfmShadowDiscBasis.coord u f =
      pfmCoeff u.1.1 u.1.2 (holomorphicOmegaEquivShadowDisc.symm f) := by
  rw [pfmShadowDiscBasis_def, LocallyConvex.SchauderBasis.map_coord_apply,
    pfmSchauderBasis_coord_apply]

/-- `pfmShadowDiscBasis` is an absolute Schauder basis of `ShadowSpaceDisc`. -/
theorem isAbsolute_pfmShadowDiscBasis : pfmShadowDiscBasis.IsAbsolute := by
  rw [pfmShadowDiscBasis_def, LocallyConvex.SchauderBasis.isAbsolute_map_iff]
  exact isAbsolute_pfmSchauderBasis

end

end Papers.arxiv_2312_12931

end

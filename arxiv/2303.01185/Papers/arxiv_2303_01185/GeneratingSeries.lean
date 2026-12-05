module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoce Xin, Xinyu Xu, "A polynomial time
   algorithm for calculating Fourier-Dedekind sums", arXiv:2303.01185,
   https://arxiv.org/abs/2303.01185v1, DOI: https://doi.org/10.1080/10586458.2024.2364264.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01185.SimplicialCone
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental-Parallelepiped Generating Series, Simple-Cone Terms, and Step 3 Limits

This module formalizes Section 2.2 and Algorithm 5 (lines 261–288) of Guoce Xin and Xinyu Xu,
*A polynomial time algorithm for calculating Fourier-Dedekind sums* (`arXiv:2303.01185`,
`arXiv:2303.01185v1`):

- Discrete Fourier orthogonality of $b$-th roots of unity over $\mathbb{Z}$ and $\mathbb{N}$, and
  rational formulas for $\widetilde{Q}_z(z_0, z)$ and $Q_z(z)$ over $\{0, \dots, b - 1\}^d$.
- The exact generating-series identity $\widetilde{Q}_z(z_0, z) = \sum_{\alpha \in P \cap
  \mathbb{Z}^{d+1}} z_0^{\alpha_0} \prod_j z_j^{\alpha_j}$ (`hasSum_coneLatticePoints_eq_slackCT`).
- Barvinok simple-cone summands `simpleConeTerm`, moment-curve directions `momentDirection`, and
  spurious-pole-safe Step 3 sequential slack-elimination limit theorems.

## Main declarations

- `Papers.arxiv_2303_01185.avg_rootOfUnity_zpow_eq_ite_dvd`,
  `Papers.arxiv_2303_01185.slackCT_eq_finiteBox_div`,
  `Papers.arxiv_2303_01185.paramCT_eq_finiteBox_div`,
  `Papers.arxiv_2303_01185.hasSum_coneLatticePoints_eq_slackCT`
- `Papers.arxiv_2303_01185.simpleConeTerm`, `Papers.arxiv_2303_01185.momentDirection`,
  `Papers.arxiv_2303_01185.momentDirection_dot_ne_zero`,
  `Papers.arxiv_2303_01185.exists_momentDirection_forall_dot_ne_zero`
- `Papers.arxiv_2303_01185.tendsto_slackCT_at_one`,
  `Papers.arxiv_2303_01185.tendsto_slackDecomp_iterated_eq_fourierDedekindSum`,
  `Papers.arxiv_2303_01185.tendsto_slackDecomp_sub_eq_fourierDedekindSum`,
  `Papers.arxiv_2303_01185.tendsto_decomp_sub_eq_fourierDedekindSum`,
  `Papers.arxiv_2303_01185.tendsto_paramCT_linearPath_eq_fourierDedekindSum`

## Source correspondence

- `FDsums4.tex`, Section 2.2 & Algorithm 5 (lines 261–288):
  `Papers.arxiv_2303_01185.slackCT_eq_finiteBox_div`,
  `Papers.arxiv_2303_01185.hasSum_coneLatticePoints_eq_slackCT`,
  `Papers.arxiv_2303_01185.simpleConeTerm`,
  `Papers.arxiv_2303_01185.momentDirection_dot_ne_zero`,
  `Papers.arxiv_2303_01185.tendsto_slackDecomp_iterated_eq_fourierDedekindSum`,
  `Papers.arxiv_2303_01185.tendsto_paramCT_linearPath_eq_fourierDedekindSum`.

## Formalization Notes

None for the results in this module. (See `README.md#formalization-notes` for Example 6.)
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2303_01185

/-! ### 1. Fundamental-parallelepiped rational formula and lattice-point generating series -/

section LatticePointSeries

/-- Discrete Fourier orthogonality of `b`-th roots of unity for integer exponents `m : ℤ`:
`b⁻¹ * ∑ k ∈ range b, ξ_b^{k * m} = if (b : ℤ) ∣ m then 1 else 0` for `b ≥ 1`. -/
theorem avg_rootOfUnity_zpow_eq_ite_dvd {b : ℕ} (hb : 1 ≤ b) (m : ℤ) :
    ((b : ℂ)⁻¹) * ∑ k ∈ Finset.range b, (rootOfUnity b) ^ ((k : ℤ) * m) =
      if (b : ℤ) ∣ m then 1 else 0 := by
  have hb0 : b ≠ 0 := by omega
  have hbZ : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hprim := isPrimitiveRoot_rootOfUnity hb0
  have hsum : ∑ k ∈ Finset.range b, (rootOfUnity b) ^ ((k : ℤ) * m) =
      ∑ k ∈ Finset.range b, ((rootOfUnity b) ^ m) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, zpow_mul, zpow_natCast]
  rw [hsum]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have h1 : (rootOfUnity b) ^ ((b : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, rootOfUnity_pow_self hb0, one_zpow]
    simp [h1, inv_mul_cancel₀ hbC]
  · have hpow : ((rootOfUnity b) ^ m) ^ b = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, rootOfUnity_pow_self hb0,
        one_zpow]
    have hne : (rootOfUnity b) ^ m ≠ 1 := by
      intro h1
      have hdiv_mod : (b : ℤ) * (m / (b : ℤ)) + m % (b : ℤ) = m := Int.mul_ediv_add_emod m b
      have hmod_nn : 0 ≤ m % (b : ℤ) := Int.emod_nonneg m hbZ
      set r : ℕ := (m % (b : ℤ)).toNat
      have hr_cast : (r : ℤ) = m % (b : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hm_eq : m = (b : ℤ) * (m / (b : ℤ)) + (r : ℤ) := by rw [hr_cast, hdiv_mod]
      have hr1 : (rootOfUnity b) ^ r = 1 := by
        rw [hm_eq, zpow_add₀ (rootOfUnity_ne_zero b), zpow_mul, zpow_natCast, zpow_natCast,
          rootOfUnity_pow_self hb0, one_zpow, one_mul] at h1
        exact h1
      have hdvd_nat : b ∣ r := hprim.dvd_of_pow_eq_one r hr1
      have hdvd_r : (b : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hdvd_nat
      exact hdvd (by rw [hm_eq]; exact dvd_add (dvd_mul_right _ _) hdvd_r)
    have hmul := geom_sum_mul ((rootOfUnity b) ^ m) b
    rw [hpow, sub_self] at hmul
    rw [(mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne), mul_zero]

/-- Specialization of `avg_rootOfUnity_zpow_eq_ite_dvd` to natural exponents `m : ℕ`. -/
theorem avg_rootOfUnity_pow_eq_ite_dvd {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    ((b : ℂ)⁻¹) * ∑ k ∈ Finset.range b, (rootOfUnity b) ^ (k * m) =
      if b ∣ m then 1 else 0 := by
  have h := avg_rootOfUnity_zpow_eq_ite_dvd hb (m : ℤ)
  have hsum : ∑ k ∈ Finset.range b, (rootOfUnity b) ^ ((k : ℤ) * (m : ℤ)) =
      ∑ k ∈ Finset.range b, (rootOfUnity b) ^ (k * m) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Nat.cast_mul, zpow_natCast]
  rw [hsum] at h
  rw [h]
  simp only [Int.ofNat_dvd]

/-- Fundamental-parallelepiped rational formula for $\widetilde{Q}_z$: for $b \ge 1$,
$n \in \mathbb{Z}$, $z_0 \ne 0$, and $z \in \mathbb{C}^d$ such that
$1 - z_j^b z_0^{-a_j} \ne 0$ for all $j$,
$$\widetilde{Q}_z(z_0, z) = \frac{\sum_{r \in (\mathrm{Fin}\,b)^d,\; b \mid n + \sum a_j r_j}
    z_0^{-(n + \sum a_j r_j)/b} \prod_{j=1}^d z_j^{r_j}}
  {\prod_{j=1}^d (1 - z_0^{-a_j} z_j^b)}.$$ -/
theorem slackCT_eq_finiteBox_div {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (z : Fin d → ℂ)
    (hz : ∀ j : Fin d, 1 - z₀⁻¹ ^ a j * (z j) ^ b ≠ 0) :
    slackCT n a b z₀ z =
      (∑ r : Fin d → Fin b,
        if (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ) then
          z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) *
            ∏ j : Fin d, (z j) ^ (r j : ℕ)
        else 0) /
        ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) := by
  have hb0 : b ≠ 0 := by omega
  set w₀ : ℂ := invRootOf b z₀
  have hw₀_ne : w₀ ≠ 0 := invRootOf_ne_zero b z₀
  have hw₀_pow : w₀ ^ b = z₀⁻¹ := invRootOf_pow hb hz₀
  have hfactor_ne : ∀ j : Fin d, ∀ k < b,
      1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j ≠ 0 := by
    intro j k _ hzero
    have hpow : (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ b =
        z₀⁻¹ ^ a j * (z j) ^ b := by
      rw [mul_pow, ← pow_mul, mul_comm (a j) b, pow_mul, mul_pow, ← pow_mul, mul_comm k b,
        pow_mul, rootOfUnity_pow_self hb0, one_pow, one_mul, hw₀_pow, mul_comm]
    have h1 : z j * ((rootOfUnity b) ^ k * w₀) ^ a j = 1 := (sub_eq_zero.mp hzero).symm
    rw [h1, one_pow] at hpow
    exact hz j (by rw [← hpow, sub_self])
  rw [slackCT_eq_avg_rootOfUnity n a hb hz₀ z hfactor_ne]
  have hdenom_ne : ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
  have hgeom : ∀ (j : Fin d) (k : ℕ),
      (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j) *
        (∑ r : Fin b, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r : ℕ)) =
      1 - z₀⁻¹ ^ a j * (z j) ^ b := by
    intro j k
    set u : ℂ := z j * ((rootOfUnity b) ^ k * w₀) ^ a j
    have hu_pow : u ^ b = z₀⁻¹ ^ a j * (z j) ^ b := by
      dsimp only [u]
      rw [mul_pow, ← pow_mul, mul_comm (a j) b, pow_mul, mul_pow, ← pow_mul, mul_comm k b,
        pow_mul, rootOfUnity_pow_self hb0, one_pow, one_mul, hw₀_pow, mul_comm]
    have hfin : ∑ r : Fin b, u ^ (r : ℕ) = ∑ r ∈ Finset.range b, u ^ r :=
      Fin.sum_univ_eq_sum_range (fun r ↦ u ^ r) b
    rw [hfin, mul_comm, geom_sum_mul_neg, hu_pow]
  have hterm : ∀ k ∈ Finset.range b,
      ((rootOfUnity b) ^ k * w₀) ^ n /
          ∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j) =
      (((rootOfUnity b) ^ k * w₀) ^ n *
          ∑ r : Fin d → Fin b,
            ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ)) /
        ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) := by
    intro k hk
    have hprod_ne : ∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfactor_ne j k (Finset.mem_range.mp hk)
    rw [div_eq_div_iff hprod_ne hdenom_ne]
    have hprod_sum_aux :
        ∏ j : Fin d, (∑ r : Fin b, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r : ℕ)) =
          ∑ r : Fin d → Fin b,
            ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ) :=
      Fintype.prod_sum fun (j : Fin d) (r : Fin b) ↦
        (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r : ℕ)
    have hprod_sum : (∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j)) *
        (∑ r : Fin d → Fin b,
          ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ)) =
        ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) := by
      rw [← hprod_sum_aux, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ hgeom j k
    calc ((rootOfUnity b) ^ k * w₀) ^ n * ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)
        = ((rootOfUnity b) ^ k * w₀) ^ n *
            ((∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j)) *
              (∑ r : Fin d → Fin b,
                ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ))) := by
            rw [hprod_sum]
      _ = ((rootOfUnity b) ^ k * w₀) ^ n *
            (∑ r : Fin d → Fin b,
              ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ)) *
            ∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j) := by ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_div :
      ∑ k ∈ Finset.range b,
        (((rootOfUnity b) ^ k * w₀) ^ n *
          ∑ r : Fin d → Fin b,
            ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ)) /
          ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) =
      (∑ k ∈ Finset.range b,
        ((rootOfUnity b) ^ k * w₀) ^ n *
          ∑ r : Fin d → Fin b,
            ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ)) /
        ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_div, ← mul_div_assoc]
  congr 1
  have hinner : ∀ k : ℕ,
      ((rootOfUnity b) ^ k * w₀) ^ n *
        (∑ r : Fin d → Fin b,
          ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ)) =
      ∑ r : Fin d → Fin b,
        (rootOfUnity b) ^ ((k : ℤ) * (n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ))) *
          (w₀ ^ (n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) * ∏ j : Fin d, (z j) ^ (r j : ℕ)) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set S : ℕ := ∑ j : Fin d, a j * (r j : ℕ)
    have hSZ : (S : ℤ) = ∑ j : Fin d, (a j : ℤ) * (r j : ℕ) := by
      simp [S]
    have hprod_split :
        ∏ j : Fin d, (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ) =
          (∏ j : Fin d, (z j) ^ (r j : ℕ)) *
            ((rootOfUnity b) ^ (k * S) * w₀ ^ S) := by
      have h1 : ∀ j : Fin d,
          (z j * ((rootOfUnity b) ^ k * w₀) ^ a j) ^ (r j : ℕ) =
            (z j) ^ (r j : ℕ) *
              ((rootOfUnity b) ^ (k * (a j * (r j : ℕ))) * w₀ ^ (a j * (r j : ℕ))) := fun j ↦ by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      rfl
    have hxi : ((rootOfUnity b) ^ k) ^ n * (rootOfUnity b) ^ (k * S) =
        (rootOfUnity b) ^ ((k : ℤ) * (n + (S : ℤ))) := by
      rw [← zpow_natCast (rootOfUnity b) k, ← zpow_mul, ← zpow_natCast (rootOfUnity b) (k * S),
        Nat.cast_mul, ← zpow_add₀ (rootOfUnity_ne_zero b), mul_add]
    have hw : w₀ ^ n * w₀ ^ S = w₀ ^ (n + (S : ℤ)) := by
      rw [← zpow_natCast w₀ S, ← zpow_add₀ hw₀_ne]
    rw [hprod_split, mul_zpow, ← hSZ]
    calc (((rootOfUnity b) ^ k) ^ n * w₀ ^ n) *
            ((∏ j : Fin d, (z j) ^ (r j : ℕ)) * ((rootOfUnity b) ^ (k * S) * w₀ ^ S))
        = (((rootOfUnity b) ^ k) ^ n * (rootOfUnity b) ^ (k * S)) *
            ((w₀ ^ n * w₀ ^ S) * ∏ j : Fin d, (z j) ^ (r j : ℕ)) := by ring
      _ = _ := by rw [hxi, hw]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, avg_rootOfUnity_zpow_eq_ite_dvd hb]
  split_ifs with hdvd
  · rw [one_mul]
    congr 1
    set m : ℤ := n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)
    have hm : m = (b : ℤ) * (m / (b : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
    conv_lhs => rw [hm, zpow_mul, zpow_natCast, hw₀_pow]
    rw [zpow_neg, inv_zpow]
  · rw [zero_mul]

/-- Exact finite rational-function formula for `paramFourierDedekindCT` (`Q_z`, i.e. `z₀ = 1`)
for arbitrary `n : ℤ`. -/
theorem paramCT_eq_finiteBox_div {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (z : Fin d → ℂ) (hz : ∀ j : Fin d, 1 - (z j) ^ b ≠ 0) :
    paramFourierDedekindCT n a b z =
      (∑ r : Fin d → Fin b,
        if (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ) then
          ∏ j : Fin d, (z j) ^ (r j : ℕ)
        else 0) /
        ∏ j : Fin d, (1 - (z j) ^ b) := by
  have h := slackCT_eq_finiteBox_div n a hb one_ne_zero z (by simpa using hz)
  simpa using h

private lemma hasSum_fin_prod_geometric :
    ∀ (m : ℕ) (u : Fin m → ℂ), (∀ j, ‖u j‖ < 1) →
      HasSum (fun q : Fin m → ℕ ↦ ∏ j : Fin m, (u j) ^ q j) (∏ j : Fin m, (1 - u j)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro u _
    simp
  | succ m ih =>
    intro u hu
    have h0 : HasSum (fun q0 : ℕ ↦ (u 0) ^ q0) ((1 - u 0)⁻¹) :=
      hasSum_geometric_of_norm_lt_one (hu 0)
    have h0_norm : Summable (fun q0 : ℕ ↦ ‖(u 0) ^ q0‖) := by
      simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) (hu 0)
    have htail : HasSum (fun qt : Fin m → ℕ ↦ ∏ j : Fin m, (u j.succ) ^ qt j)
        (∏ j : Fin m, (1 - u j.succ)⁻¹) := ih (fun j ↦ u j.succ) (fun j ↦ hu j.succ)
    have htail_norm : Summable (fun qt : Fin m → ℕ ↦ ‖∏ j : Fin m, (u j.succ) ^ qt j‖) := by
      have hreal : HasSum (fun qt : Fin m → ℕ ↦ ∏ j : Fin m, (‖u j.succ‖ : ℂ) ^ qt j)
          (∏ j : Fin m, (1 - (‖u j.succ‖ : ℂ))⁻¹) :=
        ih (fun j ↦ (‖u j.succ‖ : ℂ)) (fun j ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; exact hu j.succ)
      have hnorm_eq : ∀ qt : Fin m → ℕ,
          (‖∏ j : Fin m, (u j.succ) ^ qt j‖ : ℂ) = ∏ j : Fin m, (‖u j.succ‖ : ℂ) ^ qt j := by
        intro qt
        rw [norm_prod]; push_cast
        refine Finset.prod_congr rfl fun j _ ↦ by rw [norm_pow]; push_cast; rfl
      have hsC : Summable (fun qt : Fin m → ℕ ↦ (‖∏ j : Fin m, (u j.succ) ^ qt j‖ : ℂ)) := by
        simp_rw [hnorm_eq]; exact hreal.summable
      exact Complex.summable_ofReal.mp hsC
    have hprod_summable : Summable (fun x : ℕ × (Fin m → ℕ) ↦
        (u 0) ^ x.1 * ∏ j : Fin m, (u j.succ) ^ x.2 j) :=
      Summable.of_norm <| by
        simp_rw [norm_mul]
        exact h0_norm.mul_of_nonneg htail_norm
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hprod := HasSum.mul h0 htail hprod_summable
    let eCons : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun q ↦ (q 0, fun j ↦ q j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun q ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fin.prod_univ_succ]
    refine (eCons.hasSum_iff (f := fun p : ℕ × (Fin m → ℕ) ↦
      (u 0) ^ p.1 * ∏ j : Fin m, (u j.succ) ^ p.2 j)).mpr hprod |>.congr_fun fun q ↦ ?_
    simp [eCons, Fin.prod_univ_succ]

/-- Exact lattice-point generating-function identity: for $b \ge 1$, $n \in \mathbb{Z}$,
$z_0 \in \mathbb{C} \setminus \{0\}$, and $z \in \mathbb{C}^d$ satisfying the convergence
condition $\|z_0^{-a_j} z_j^b\| < 1$ for all $j \in \mathrm{Fin}\,d$ (equivalently
$\|z_j\|^b < \|z_0\|^{a_j}$), the lattice-point generating series over the vertex simplicial cone
$P \cap \mathbb{Z}^{d+1}$ converges to $\widetilde{Q}_z(z_0, z)$:
$$\sum_{\alpha \in P \cap \mathbb{Z}^{d+1}} z_0^{\alpha_0} \prod_{j=1}^d z_j^{\alpha_j}
  = \widetilde{Q}_z(z_0, z).$$ -/
theorem hasSum_coneLatticePoints_eq_slackCT {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (z : Fin d → ℂ)
    (hconv : ∀ j : Fin d, ‖z₀⁻¹ ^ a j * (z j) ^ b‖ < 1) :
    HasSum (fun α : coneLatticePoints n a b ↦
        z₀ ^ (α.1 0) * ∏ j : Fin d, (z j) ^ (α.1 j.succ))
      (slackCT n a b z₀ z) := by
  have hbZ_ne : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ne : ∀ j : Fin d, 1 - z₀⁻¹ ^ a j * (z j) ^ b ≠ 0 := fun j h0 ↦ by
    have h1 : z₀⁻¹ ^ a j * (z j) ^ b = 1 := (sub_eq_zero.mp h0).symm
    have := hconv j; rw [h1, norm_one] at this; exact lt_irrefl 1 this
  rw [slackCT_eq_finiteBox_div n a hb hz₀ z hz_ne]
  let e₁ := coneLatticePointsEquiv n a hb
  let eDiv : (Fin d → ℕ) ≃ (Fin d → Fin b) × (Fin d → ℕ) :=
    { toFun := fun m ↦ (fun j ↦ ⟨m j % b, Nat.mod_lt _ (by omega)⟩, fun j ↦ m j / b)
      invFun := fun rq j ↦ b * rq.2 j + (rq.1 j : ℕ)
      left_inv := fun m ↦ funext fun j ↦ Nat.div_add_mod (m j) b
      right_inv := fun ⟨r, q⟩ ↦ Prod.ext
        (funext fun j ↦ Fin.ext (by
          simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (r j).isLt]))
        (funext fun j ↦ by
          simp only [Nat.mul_add_div (by omega : 0 < b),
            Nat.div_eq_of_lt (r j).isLt, add_zero]) }
  have hnd : HasSum (fun q : Fin d → ℕ ↦ ∏ j : Fin d, (z₀⁻¹ ^ a j * (z j) ^ b) ^ q j)
      (∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)⁻¹) :=
    hasSum_fin_prod_geometric d (fun j ↦ z₀⁻¹ ^ a j * (z j) ^ b) hconv
  let c : (Fin d → Fin b) → ℂ := fun r ↦
    if (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ) then
      z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) *
        ∏ j : Fin d, (z j) ^ (r j : ℕ)
    else 0
  have hsum_pair :
      HasSum (fun rq : (Fin d → Fin b) × (Fin d → ℕ) ↦
          c rq.1 * ∏ j : Fin d, (z₀⁻¹ ^ a j * (z j) ^ b) ^ rq.2 j)
        ((∑ r : Fin d → Fin b, c r) * ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)⁻¹) := by
    have hfib : ∀ r : Fin d → Fin b,
        HasSum (fun q : Fin d → ℕ ↦ c r * ∏ j : Fin d, (z₀⁻¹ ^ a j * (z j) ^ b) ^ q j)
          (c r * ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)⁻¹) :=
      fun r ↦ hnd.mul_left (c r)
    rw [Finset.sum_mul]
    have hfin_sum := hasSum_sum (s := (Finset.univ : Finset (Fin d → Fin b)))
      (f := fun (r : Fin d → Fin b) (rq : (Fin d → Fin b) × (Fin d → ℕ)) ↦
        if rq.1 = r then c r * ∏ j : Fin d, (z₀⁻¹ ^ a j * (z j) ^ b) ^ rq.2 j else 0)
      (a := fun r ↦ c r * ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)⁻¹)
      (fun r _ ↦ by
        have hinj : Function.Injective (fun q : Fin d → ℕ ↦ (r, q)) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        refine (Function.Injective.hasSum_iff hinj (fun rq hrq ↦ ?_)).mp ?_
        · have hne : rq.1 ≠ r := fun h ↦ hrq ⟨rq.2, Prod.ext h.symm rfl⟩
          simp [hne]
        · exact (hfib r).congr_fun fun q ↦ by simp)
    exact hfin_sum.congr_fun fun rq ↦ by simp
  have hrhs_eq :
      (∑ r : Fin d → Fin b, c r) / ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b) =
        (∑ r : Fin d → Fin b, c r) * ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)⁻¹ := by
    rw [div_eq_mul_inv, Finset.prod_inv_distrib]
  rw [hrhs_eq]
  let F : (Fin d → ℕ) → ℂ := fun m ↦
    c (eDiv m).1 * ∏ j : Fin d, (z₀⁻¹ ^ a j * (z j) ^ b) ^ (eDiv m).2 j
  have hsum_nat : HasSum F
      ((∑ r : Fin d → Fin b, c r) * ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)⁻¹) :=
    eDiv.hasSum_iff.mpr hsum_pair
  have hF_eval : ∀ m : Fin d → ℕ,
      F m = if (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ) then
        z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ)) / (b : ℤ))) *
          ∏ j : Fin d, (z j) ^ (m j : ℤ)
      else 0 := by
    intro m
    set r : Fin d → Fin b := (eDiv m).1
    set q : Fin d → ℕ := (eDiv m).2
    have hm_eq : ∀ j : Fin d, m j = b * q j + (r j : ℕ) := fun j ↦
      (Nat.div_add_mod (m j) b).symm
    have hsum_m : n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ) =
        (b : ℤ) * (∑ j : Fin d, (a j : ℤ) * (q j : ℤ)) +
          (n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) := by
      have h1 : ∑ j : Fin d, (a j : ℤ) * (m j : ℤ) =
          ∑ j : Fin d, ((b : ℤ) * ((a j : ℤ) * (q j : ℤ)) + (a j : ℤ) * (r j : ℕ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hm_eq j]; push_cast; ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hdvd_eq : ((b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ)) ↔
        ((b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) := by
      rw [hsum_m]; exact dvd_add_right (dvd_mul_right (b : ℤ) _)
    simp only [F, c]
    split_ifs with h1 h2 h2
    · have hdiv_add : (n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ)) / (b : ℤ) =
          (∑ j : Fin d, (a j : ℤ) * (q j : ℤ)) +
            (n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ) := by
        rw [hsum_m, Int.mul_add_ediv_left _ _ hbZ_ne]
      rw [hdiv_add]
      have hprod_q : ∏ j : Fin d, (z₀⁻¹ ^ a j * (z j) ^ b) ^ q j =
          z₀ ^ (-(∑ j : Fin d, (a j : ℤ) * (q j : ℤ))) *
            ∏ j : Fin d, (z j) ^ (b * q j) := by
        have hterm_j : ∀ j : Fin d,
            (z₀⁻¹ ^ a j * (z j) ^ b) ^ q j =
              z₀⁻¹ ^ (a j * q j) * (z j) ^ (b * q j) := fun j ↦ by
          rw [mul_pow, ← pow_mul, ← pow_mul]
        have hcast_q : ((∑ j : Fin d, a j * q j : ℕ) : ℤ) =
            ∑ j : Fin d, (a j : ℤ) * (q j : ℤ) := by simp
        simp_rw [hterm_j, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hcast_q,
          zpow_neg, zpow_natCast, inv_pow]
      rw [hprod_q]
      have hz₀_pow : z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) *
            z₀ ^ (-(∑ j : Fin d, (a j : ℤ) * (q j : ℤ))) =
          z₀ ^ (-((∑ j : Fin d, (a j : ℤ) * (q j : ℤ)) +
            (n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) := by
        rw [← zpow_add₀ hz₀]; congr 1; ring
      have hprod_z : (∏ j : Fin d, (z j) ^ (r j : ℕ)) * (∏ j : Fin d, (z j) ^ (b * q j)) =
          ∏ j : Fin d, (z j) ^ (m j : ℤ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [zpow_natCast, hm_eq j, pow_add, mul_comm]
      calc z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) *
              (∏ j : Fin d, (z j) ^ (r j : ℕ)) *
              (z₀ ^ (-(∑ j : Fin d, (a j : ℤ) * (q j : ℤ))) * ∏ j : Fin d, (z j) ^ (b * q j))
          = (z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) *
              z₀ ^ (-(∑ j : Fin d, (a j : ℤ) * (q j : ℤ)))) *
              ((∏ j : Fin d, (z j) ^ (r j : ℕ)) * ∏ j : Fin d, (z j) ^ (b * q j)) := by ring
        _ = _ := by rw [hz₀_pow, hprod_z]
    · exact absurd (hdvd_eq.mpr h1) h2
    · exact absurd (hdvd_eq.mp h2) h1
    · rw [zero_mul]
  have hinj : Function.Injective (fun α : coneLatticePoints n a b ↦ (e₁ α).1) :=
    Subtype.val_injective.comp e₁.injective
  have hcomp : (fun α : coneLatticePoints n a b ↦
        z₀ ^ (α.1 0) * ∏ j : Fin d, (z j) ^ (α.1 j.succ)) =
      F ∘ (fun α : coneLatticePoints n a b ↦ (e₁ α).1) := by
    funext α
    simp only [Function.comp_apply, hF_eval, (e₁ α).2, ↓reduceIte]
    have hα_eq := e₁.left_inv α
    have h0 : α.1 0 = -((n + ∑ j : Fin d, (a j : ℤ) * ((e₁ α).1 j : ℤ)) / (b : ℤ)) :=
      (congrArg (fun x : coneLatticePoints n a b ↦ x.1 0) hα_eq.symm).trans
        (coneLatticePointsEquiv_symm_apply_zero n a hb (e₁ α))
    have hsucc : ∀ j : Fin d, α.1 j.succ = ((e₁ α).1 j : ℤ) := fun j ↦
      (congrArg (fun x : coneLatticePoints n a b ↦ x.1 j.succ) hα_eq.symm).trans
        (coneLatticePointsEquiv_symm_apply_succ n a hb (e₁ α) j)
    rw [h0]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hsucc j]
  rw [hcomp]
  exact (Function.Injective.hasSum_iff hinj (fun m hm ↦ by
    rw [hF_eval m]
    split_ifs with hdvd
    · exact absurd ⟨e₁.symm ⟨m, hdvd⟩, by simp [e₁]⟩ hm
    · rfl)).mpr hsum_nat

end LatticePointSeries

/-! ### 2. Simple-cone rational summands, moment-curve directions, and Step 3 limits -/

section BarvinokAndStep3

private lemma continuousAt_finset_sum_cone {α ι : Type*} [TopologicalSpace α] {x : α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod_cone {α ι : Type*} [TopologicalSpace α] {x : α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Explicit Barvinok simple-cone rational generating-function summand
$$\frac{c \prod_{r=0}^{N-1} z_r^{u_r}}{\prod_{k=0}^{d-1}
  \bigl(1 - \prod_{r=0}^{N-1} z_r^{\beta_{k, r}}\bigr)}$$
over any field $K$, parameterized by coefficient $c \in K$, numerator shift $u \in \mathbb{Z}^N$,
and integer denominator ray exponents $\beta : \mathrm{Fin}\,d \to \mathrm{Fin}\,N \to \mathbb{Z}$
(matching the rational terms $\widetilde{Q}_i$ in Section 2.2, lines 275–277, for $N = d + 1$, and
the specialized $z_0 = 1$ terms in Example 6 for $N = d$). -/
def simpleConeTerm {K : Type*} [Field K] {N d : ℕ} (c : K) (u : Fin N → ℤ)
    (β : Fin d → Fin N → ℤ) (z : Fin N → K) : K :=
  (c * ∏ r : Fin N, (z r) ^ (u r)) /
    ∏ k : Fin d, (1 - ∏ r : Fin N, (z r) ^ (β k r))

/-- Definitional unfolding of `simpleConeTerm`. -/
theorem simpleConeTerm_def {K : Type*} [Field K] {N d : ℕ} (c : K) (u : Fin N → ℤ)
    (β : Fin d → Fin N → ℤ) (z : Fin N → K) :
    simpleConeTerm c u β z =
      (c * ∏ r : Fin N, (z r) ^ (u r)) /
        ∏ k : Fin d, (1 - ∏ r : Fin N, (z r) ^ (β k r)) := by
  rfl

/-- Integer moment-curve direction `(1, M, M², …, M^{N-1}) ∈ ℤ^N` used in Barvinok / `LattE`
rational-function evaluation to avoid spurious denominator hyperplanes simultaneously. -/
def momentDirection (M : ℤ) (N : ℕ) : Fin N → ℤ :=
  fun r ↦ M ^ (r : ℕ)

/-- Definitional unfolding of `momentDirection`. -/
theorem momentDirection_def (M : ℤ) (N : ℕ) :
    momentDirection M N = fun r : Fin N ↦ M ^ (r : ℕ) := by
  rfl

@[simp, grind =]
theorem momentDirection_apply (M : ℤ) (N : ℕ) (r : Fin N) :
    momentDirection M N r = M ^ (r : ℕ) := by
  rfl

/-- For any nonzero integer exponent vector `β ∈ ℤ^N \ {0}` and any integer `M > ∑ r, |β r|`, the
inner product `∑ r, β r * M^r` with `momentDirection M N` is strictly nonzero. -/
theorem momentDirection_dot_ne_zero :
    ∀ {N : ℕ} {β : Fin N → ℤ}, β ≠ 0 → ∀ {M : ℤ}, ∑ r : Fin N, |β r| < M →
      ∑ r : Fin N, β r * momentDirection M N r ≠ 0
  | 0, β, hβ, _, _ => absurd (Subsingleton.elim β 0) hβ
  | N + 1, β, hβ, M, hM => by
    rw [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc] at hM
    by_cases hlast : β (Fin.last N) = 0
    · rw [hlast, abs_zero, add_zero] at hM
      rw [hlast, zero_mul, add_zero]
      have hβ' : (fun r : Fin N ↦ β r.castSucc) ≠ 0 := by
        intro h0
        apply hβ
        ext i
        refine Fin.lastCases hlast (fun r ↦ ?_) i
        exact congrFun h0 r
      exact momentDirection_dot_ne_zero hβ' hM
    · have hlast_ge : 1 ≤ |β (Fin.last N)| := Int.one_le_abs hlast
      have htail_nn : 0 ≤ ∑ r : Fin N, |β r.castSucc| :=
        Finset.sum_nonneg fun r _ ↦ abs_nonneg _
      have hM_pos : 1 ≤ M := by linarith
      have hM0 : 0 ≤ M := by linarith
      cases N with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.last,
          momentDirection_apply, pow_zero, mul_one]
        exact hlast
      | succ m =>
        have hlt : |∑ r : Fin (m + 1), β r.castSucc * momentDirection M (m + 2) r.castSucc| <
            |β (Fin.last (m + 1)) * momentDirection M (m + 2) (Fin.last (m + 1))| := by
          have htri : |∑ r : Fin (m + 1), β r.castSucc * momentDirection M (m + 2) r.castSucc| ≤
              ∑ r : Fin (m + 1), |β r.castSucc * momentDirection M (m + 2) r.castSucc| :=
            Finset.abs_sum_le_sum_abs _ _
          have hbound : ∑ r : Fin (m + 1), |β r.castSucc * momentDirection M (m + 2) r.castSucc| ≤
              (∑ r : Fin (m + 1), |β r.castSucc|) * M ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            simp only [momentDirection_apply, Fin.val_castSucc, abs_mul, abs_of_nonneg
              (pow_nonneg hM0 _)]
            have hr_le : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM_pos hr_le) (abs_nonneg _)
          have hstrict : (∑ r : Fin (m + 1), |β r.castSucc|) * M ^ m < M ^ (m + 1) := by
            have hlt_sum : ∑ r : Fin (m + 1), |β r.castSucc| < M := by linarith
            calc (∑ r : Fin (m + 1), |β r.castSucc|) * M ^ m
                < M * M ^ m := mul_lt_mul_of_pos_right hlt_sum (pow_pos (by linarith) m)
              _ = M ^ (m + 1) := by rw [pow_succ']
          have hrhs : M ^ (m + 1) ≤
              |β (Fin.last (m + 1)) * momentDirection M (m + 2) (Fin.last (m + 1))| := by
            simp only [momentDirection_apply, Fin.val_last, abs_mul,
              abs_of_nonneg (pow_nonneg hM0 _)]
            exact le_mul_of_one_le_left (pow_nonneg hM0 _) hlast_ge
          linarith
        intro hsum0
        have heq_neg : ∑ r : Fin (m + 1), β r.castSucc * momentDirection M (m + 2) r.castSucc =
            -(β (Fin.last (m + 1)) * momentDirection M (m + 2) (Fin.last (m + 1))) :=
          eq_neg_of_add_eq_zero_left hsum0
        rw [heq_neg, abs_neg] at hlt
        exact lt_irrefl _ hlt

/-- For any finite collection `B` of nonzero integer denominator exponent vectors `β ∈ ℤ^N \ {0}`
in a Barvinok rational decomposition, choosing `M = 1 + ∑ β ∈ B, ∑ r, |β r|` produces an explicit
integer direction `momentDirection M N` with nonzero inner product against every `β ∈ B`. -/
theorem exists_momentDirection_forall_dot_ne_zero {N : ℕ} (B : Finset (Fin N → ℤ))
    (hB : ∀ β ∈ B, β ≠ 0) :
    let M : ℤ := 1 + ∑ β ∈ B, ∑ r : Fin N, |β r|
    ∀ β ∈ B, ∑ r : Fin N, β r * momentDirection M N r ≠ 0 := by
  intro M β hβ_mem
  refine momentDirection_dot_ne_zero (hB β hβ_mem) ?_
  have hle : ∑ r : Fin N, |β r| ≤ ∑ β' ∈ B, ∑ r : Fin N, |β' r| :=
    Finset.single_le_sum (f := fun β' : Fin N → ℤ ↦ ∑ r : Fin N, |β' r|)
      (fun β' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ_mem
  dsimp only [M]
  linarith

/-- Continuity of $\widetilde{Q}_z$ at $z_0 = 1$ away from the coordinate poles:
for $b \ge 1$, $n \in \mathbb{Z}$, and $z \in \mathbb{C}^d$ such that $1 - z_j^b \ne 0$ for every
$j$, $\widetilde{Q}_z(z_0, z) \to Q_z(z)$ as $z_0 \to 1$. -/
theorem tendsto_slackCT_at_one {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (z : Fin d → ℂ) (hz : ∀ j : Fin d, 1 - (z j) ^ b ≠ 0) :
    Tendsto (fun z₀ : ℂ ↦ slackCT n a b z₀ z) (𝓝 1) (𝓝 (paramFourierDedekindCT n a b z)) := by
  let num : ℂ → ℂ := fun z₀ ↦
    ∑ r : Fin d → Fin b,
      if (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ) then
        z₀ ^ (-((n + ∑ j : Fin d, (a j : ℤ) * (r j : ℕ)) / (b : ℤ))) *
          ∏ j : Fin d, (z j) ^ (r j : ℕ)
      else 0
  let den : ℂ → ℂ := fun z₀ ↦ ∏ j : Fin d, (1 - z₀⁻¹ ^ a j * (z j) ^ b)
  have hden1 : den 1 ≠ 0 := by
    simp only [den, inv_one, one_pow, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
  have hnum_cont : ContinuousAt num 1 := by
    refine continuousAt_finset_sum_cone Finset.univ fun r _ ↦ ?_
    split_ifs
    · exact (continuousAt_zpow₀ _ _ (Or.inl one_ne_zero)).mul continuousAt_const
    · exact continuousAt_const
  have hden_cont : ContinuousAt den 1 := by
    refine continuousAt_finset_prod_cone Finset.univ fun j _ ↦ ?_
    exact continuousAt_const.sub
      (((continuousAt_inv₀ one_ne_zero).pow (a j)).mul continuousAt_const)
  have hdiv_cont : ContinuousAt (fun z₀ ↦ num z₀ / den z₀) 1 := hnum_cont.div hden_cont hden1
  have hU_mem : {z₀ : ℂ | z₀ ≠ 0 ∧ ∀ j : Fin d, 1 - z₀⁻¹ ^ a j * (z j) ^ b ≠ 0} ∈ 𝓝 (1 : ℂ) := by
    have h1 : {z₀ : ℂ | z₀ ≠ 0} ∈ 𝓝 (1 : ℂ) := isOpen_ne.mem_nhds one_ne_zero
    have h2 : (⋂ j : Fin d, {z₀ : ℂ | 1 - z₀⁻¹ ^ a j * (z j) ^ b ≠ 0}) ∈ 𝓝 (1 : ℂ) := by
      refine Filter.iInter_mem.mpr fun j ↦ ?_
      have hc : ContinuousAt (fun z₀ : ℂ ↦ 1 - z₀⁻¹ ^ a j * (z j) ^ b) 1 :=
        continuousAt_const.sub
          (((continuousAt_inv₀ one_ne_zero).pow (a j)).mul continuousAt_const)
      have hval : (1 : ℂ) - (1 : ℂ)⁻¹ ^ a j * (z j) ^ b ≠ 0 := by simpa using hz j
      exact hc.eventually_ne hval
    filter_upwards [h1, h2] with z₀ hz₀ hzj
    refine ⟨hz₀, fun j ↦ ?_⟩
    exact (Set.mem_iInter.mp hzj) j
  have hev : (fun z₀ : ℂ ↦ slackCT n a b z₀ z) =ᶠ[𝓝 1] (fun z₀ ↦ num z₀ / den z₀) := by
    filter_upwards [hU_mem] with z₀ ⟨hz₀, hzj⟩
    exact slackCT_eq_finiteBox_div n a hb hz₀ z hzj
  have hval1 : num 1 / den 1 = paramFourierDedekindCT n a b z := by
    rw [paramCT_eq_finiteBox_div n a hb z hz]
    simp [num, den]
  rw [← hval1]
  exact hdiv_cont.tendsto.congr' hev.symm

/-- Exact limit evaluation from any finite rational decomposition at $z_0 = 1$: if
$\sum_{i \in I} \widetilde{Q}_i(1, z) = \widetilde{Q}_z(1, z)$ near $\mathbf{1}$ ($z_j \ne 1$),
then subtracting $\frac{1}{b \prod_j (1 - z_j)}$ tends to $s_n(a_1, \dots, a_d; b)$. -/
theorem tendsto_decomp_sub_eq_fourierDedekindSum {d : ℕ} {ι : Type*} (I : Finset ι)
    (Qtilde : ι → ℂ → (Fin d → ℂ) → ℂ) (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hcop : ∀ j : Fin d, Nat.Coprime (a j) b)
    (hdecomp : ∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
      ∑ i ∈ I, Qtilde i 1 z = slackCT n a b 1 z) :
    Tendsto (fun z : Fin d → ℂ ↦
        (∑ i ∈ I, Qtilde i 1 z) - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j)))
      (𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)))
      (𝓝 (fourierDedekindSum n a b)) := by
  have hev : (fun z : Fin d → ℂ ↦
        (∑ i ∈ I, Qtilde i 1 z) - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j))) =ᶠ[
        𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ))]
      (fun z : Fin d → ℂ ↦
        paramFourierDedekindCT n a b z - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j))) := by
    filter_upwards [hdecomp] with z hz
    rw [hz, slackCT_one_eq_paramCT]
  exact (tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum n a hb hcop).congr' hev.symm

/-- **Step 3 sequential slack elimination (spurious-pole-safe iterated limit):**
Suppose $\sum_{i \in I} \widetilde{Q}_i(z_0, z) = \widetilde{Q}_z(z_0, z)$ holds on $z_0 \in
\mathcal{N}_{\ne}(1)$ for $z$ near $\mathbf{1}$ ($z_j \ne 1$) without requiring individual summands
$\widetilde{Q}_i(\cdot, z)$ to be continuous at $z_0 = 1$. Then (1) the punctured limit
$\lim_{z_0 \to 1,\, z_0 \ne 1} \sum_{i \in I} \widetilde{Q}_i(z_0, z) = Q_z(z)$ holds near
$\mathbf{1}$, and (2) any $Q_{\mathrm{elim}}(z)$ realizing that punctured limit satisfies
$\lim_{z \to \mathbf{1},\, z_j \ne 1} (Q_{\mathrm{elim}}(z) - \frac{1}{b \prod_j (1 - z_j)}) =
s_n(a_1, \dots, a_d; b)$. -/
theorem tendsto_slackDecomp_iterated_eq_fourierDedekindSum {d : ℕ} {ι : Type*} (I : Finset ι)
    (Qtilde : ι → ℂ → (Fin d → ℂ) → ℂ) (Qelim : (Fin d → ℂ) → ℂ)
    (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hcop : ∀ j : Fin d, Nat.Coprime (a j) b)
    (hdecomp : ∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
      ∀ᶠ z₀ : ℂ in 𝓝[≠] (1 : ℂ), ∑ i ∈ I, Qtilde i z₀ z = slackCT n a b z₀ z)
    (helim : ∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
      Tendsto (fun z₀ : ℂ ↦ ∑ i ∈ I, Qtilde i z₀ z) (𝓝[≠] (1 : ℂ)) (𝓝 (Qelim z))) :
    (∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
        Tendsto (fun z₀ : ℂ ↦ ∑ i ∈ I, Qtilde i z₀ z) (𝓝[≠] (1 : ℂ))
          (𝓝 (paramFourierDedekindCT n a b z))) ∧
      Tendsto (fun z : Fin d → ℂ ↦
          Qelim z - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j)))
        (𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)))
        (𝓝 (fourierDedekindSum n a b)) := by
  have hb0 : b ≠ 0 := by omega
  let U : Set (Fin d → ℂ) :=
    ⋂ j : Fin d, {z : Fin d → ℂ | ∑ m ∈ Finset.range b, (z j) ^ m ≠ 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (by fun_prop)
  have hU_mem : (fun _ : Fin d ↦ (1 : ℂ)) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ne_eq, Nat.cast_eq_zero]
    exact fun _ ↦ hb0
  have hpart1 : ∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
      Tendsto (fun z₀ : ℂ ↦ ∑ i ∈ I, Qtilde i z₀ z) (𝓝[≠] (1 : ℂ))
        (𝓝 (paramFourierDedekindCT n a b z)) := by
    filter_upwards [hdecomp, nhdsWithin_le_nhds (hU_open.mem_nhds hU_mem),
      self_mem_nhdsWithin] with z hdz hzU hzne
    have hz_pow : ∀ j : Fin d, 1 - (z j) ^ b ≠ 0 := fun j ↦ by
      rw [show 1 - (z j) ^ b = (1 - z j) * ∑ m ∈ Finset.range b, (z j) ^ m by
        rw [mul_comm, geom_sum_mul_neg]]
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hzU
      exact mul_ne_zero (sub_ne_zero.mpr (hzne j).symm) (hzU j)
    exact ((tendsto_slackCT_at_one n a hb z hz_pow).mono_left nhdsWithin_le_nhds).congr'
      (Filter.EventuallyEq.symm hdz)
  refine ⟨hpart1, ?_⟩
  have hev : (fun z : Fin d → ℂ ↦ Qelim z - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j))) =ᶠ[
        𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ))]
      (fun z : Fin d → ℂ ↦
        paramFourierDedekindCT n a b z - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j))) := by
    filter_upwards [hpart1, helim] with z hp1 hp2
    rw [tendsto_nhds_unique hp2 hp1]
  exact (tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum n a hb hcop).congr' hev.symm

/-- Specialization of `tendsto_slackDecomp_iterated_eq_fourierDedekindSum` when each summand
$\widetilde{Q}_i(\cdot, z)$ is continuous at $z_0 = 1$. -/
theorem tendsto_slackDecomp_sub_eq_fourierDedekindSum {d : ℕ} {ι : Type*} (I : Finset ι)
    (Qtilde : ι → ℂ → (Fin d → ℂ) → ℂ) (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hcop : ∀ j : Fin d, Nat.Coprime (a j) b)
    (hcont : ∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
      ∀ i ∈ I, ContinuousAt (fun z₀ : ℂ ↦ Qtilde i z₀ z) 1)
    (hdecomp : ∀ᶠ z : Fin d → ℂ in 𝓝[{z | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)),
      ∀ᶠ z₀ : ℂ in 𝓝 1, ∑ i ∈ I, Qtilde i z₀ z = slackCT n a b z₀ z) :
    Tendsto (fun z : Fin d → ℂ ↦
        (∑ i ∈ I, Qtilde i 1 z) - 1 / ((b : ℂ) * ∏ j : Fin d, (1 - z j)))
      (𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ)))
      (𝓝 (fourierDedekindSum n a b)) := by
  refine (tendsto_slackDecomp_iterated_eq_fourierDedekindSum I Qtilde
    (fun z ↦ ∑ i ∈ I, Qtilde i 1 z) n a hb hcop ?_ ?_).2
  · filter_upwards [hdecomp] with z hz
    exact hz.filter_mono nhdsWithin_le_nhds
  · filter_upwards [hcont] with z hcz
    exact (continuousAt_finset_sum_cone I hcz).tendsto.mono_left nhdsWithin_le_nhds

/-- Univariate diagonal-substitution evaluation: for any nonzero direction
$c : \mathrm{Fin}\,d \to \mathbb{C}$ ($c_j \ne 0$ for all $j$) and $n \in \mathbb{Z}$, substituting
$z_j = 1 + c_j t$ into $Q_z(z) - \frac{1}{b \prod_j (1 - z_j)}$ tends to $s_n(a_1, \dots, a_d; b)$
as $t \to 0$ ($t \ne 0$). -/
theorem tendsto_paramCT_linearPath_eq_fourierDedekindSum {d : ℕ} (n : ℤ) (a : Fin d → ℕ)
    {b : ℕ} (hb : 1 ≤ b) (hcop : ∀ j : Fin d, Nat.Coprime (a j) b)
    (c : Fin d → ℂ) (hc : ∀ j : Fin d, c j ≠ 0) :
    Tendsto (fun t : ℂ ↦
        paramFourierDedekindCT n a b (fun j ↦ 1 + c j * t) -
          1 / ((b : ℂ) * ∏ j : Fin d, (1 - (1 + c j * t))))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (fourierDedekindSum n a b)) := by
  have hpath : Tendsto (fun t : ℂ ↦ (fun j : Fin d ↦ 1 + c j * t)) (𝓝[≠] (0 : ℂ))
      (𝓝[{z : Fin d → ℂ | ∀ j : Fin d, z j ≠ 1}] (fun _ ↦ (1 : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℂ ↦ (fun j : Fin d ↦ 1 + c j * t)) 0 :=
        continuousAt_pi.mpr fun j ↦
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht j h1
      exact mul_ne_zero (hc j) ht (by linear_combination h1)
  exact (tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum n a hb hcop).comp hpath

end BarvinokAndStep3

end Papers.arxiv_2303_01185

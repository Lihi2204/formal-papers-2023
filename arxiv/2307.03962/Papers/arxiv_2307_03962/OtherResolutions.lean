module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.ResolutionScheme
public import PaperLib.Combinatorics.Design.AffineGeometry
public import PaperLib.Combinatorics.Design.HadamardDesign
public import PaperLib.Combinatorics.Configuration.HermitianUnitalResolvable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Resolutions: Affine Geometry, Hadamard `3`-Designs, Unitals, and Round-Robin

Formalizes Section 6 (`Dec_other.tex`):

1. **General `1`- and $\alpha$-resolution bridge** (`Dec_other.tex:7-9`): matching Baranyai's
   communication cost when $\alpha = k/\gcd(v, k)$ and $k \mid v$ for `1`-resolutions.
2. **Affine geometry $\mathrm{AG}_m(d, q)$** (`\label{lem:affine}`, `\eqref{eq:opt_eps_AG}`):
   $(q^d, q^{d-m}\binom{d}{m}_q, \binom{d}{m}_q, q^m, \binom{d-1}{m-1}_q)$ design, parallel-class
   `1`-resolution, $C = (d - m)\log_2 q$ bits, optimality window
   $[E(q^m, q^m + 1; q^d), E(q^m - 1, q^m; q^d)]$, and large-$q$ limit $(d - m)\ln q = \ln(v/k)$.
3. **Hadamard `3`-design $H_3(t)$** (`\eqref{eq:inc_H3}`): incidence matrix
   $\begin{pmatrix} H_1 & H_2 \\ \mathbf{1} & \mathbf{0} \end{pmatrix}$, parameters
   $(4t, 8t - 2, 4t - 1, 2t, 2t - 1)$, `1`-bit optimal scheme for
   $\varepsilon \le \frac{1}{2}\ln\frac{2t + 1}{2t - 1}$, strict SS improvement, Sylvester and Paley
   families, and conditional existence under `Matrix.HadamardConjecture` /
   `Matrix.HadamardConjectureAt`.
4. **Hermitian unitals and round-robin tournaments** (Remark 4, `Dec_other.tex:110-116`):
   - Hermitian unital $(q^3 + 1, q^2(q^3 + 1)/(q + 1), q^2, q + 1, 1)$ schemes for prime powers
     $q$, $C = \log_2(q^2 - q + 1)$ on $[E(q + 1, q + 2; q^3 + 1), E(q, q + 1; q^3 + 1)]$,
     repaired $\frac{2}{3}\log_2 v$ and $\frac{2}{3}\ln v$ limits, and refutations of literal
     $\frac{1}{3}$ claims.
   - Round-robin $(v, \lambda v(v - 1)/2, \lambda(v - 1), 2, \lambda)$ schemes for even $v \ge 4$,
     $\lambda \ge 1$, $C = \log_2(v/2)$ on $[E(2, 3; v), E(1, 2; v)]$, and large-$v$ limits.

## Main declarations (`Papers.arxiv_2307_03962`)

- Intro (`Dec_other.tex:8-9`): `commCost_alphaRes_eq_baranyai_of_eq`,
  `oneResolution_dvd_card_points`, `oneResolution_scheme_properties`.
- Affine geometry (`lem:affine`, `eq:opt_eps_AG`): `ag_qChoose_formula`,
  `ag_parallel_iff_mem_part`, `ag_mem_part_iff_exists_vadd`, `ag_params_and_oneResolution`,
  `ag_params_and_oneResolution_of_isPrimePow`, `ag_resolutionScheme_of_isResolution`,
  `exists_ag_resolutionScheme_of_isPrimePow`, `ag_optThresh_eq_coe`, `ag_log_div_eq`,
  `ag_optThresh_lower_sub_tendsto`, `ag_optThresh_upper_sub_tendsto`.
- Hadamard `3`-design (`eq:inc_H3`, `cor:H3_res`): `hadamard_exists_iff_normalized`,
  `hadamardThreeIncidence_eq_blockMatrix`, `hadamardThree_params_and_oneResolution`,
  `hadamardThree_resolutionScheme`, `hadamardThree_strict_ss_comm_improvement`,
  `exists_hadamardThree_scheme_sylvester`, `exists_hadamardThree_scheme_paley`,
  `exists_hadamardThree_scheme_of_hadamardConjectureAt`,
  `exists_hadamardThree_scheme_of_hadamardConjecture`.
- Remark 4 (`Dec_other.tex:110-116`): `exists_hermitianUnital_resolutionScheme_of_isPrimePow`,
  `hermitianUnital_optThresh_eq_coe`, `hermitianUnital_commCost_sub_two_thirds_tendsto`,
  `hermitianUnital_optThresh_lower_sub_two_thirds_tendsto`,
  `hermitianUnital_optThresh_upper_sub_two_thirds_tendsto`, `hermitianUnital_one_third_logb_lt`,
  `hermitianUnital_not_tendsto_commCost_div_one_third`,
  `hermitianUnital_one_third_log_lt_lowerThresh`, `hermitianUnital_one_third_log_not_optimal`,
  `hermitianUnital_not_tendsto_thresh_div_one_third`, `roundRobin_resolutionScheme`,
  `roundRobin_two_not_strict_blockDesign`, `roundRobin_optThresh_eq_coe`,
  `roundRobin_commCost_div_tendsto`, `roundRobin_optThresh_lower_div_tendsto`,
  `roundRobin_optThresh_upper_div_tendsto`.

## Formalization Notes

In Remark 4 (`Dec_other.tex:113`), for Hermitian unitals ($v = q^3 + 1$, $k = q + 1$), the
source literally writes $\epsilon \approx \frac{1}{3}\ln v$ and cost $\frac{1}{3}\log v$. Because
$v / k = q^2 - q + 1 \sim v^{2/3}$, the true limits are $\frac{2}{3}\log_2 v$ and
$\frac{2}{3}\ln v$, while $\frac{1}{3}\log_2 v$ is strictly below the true cost for all $q \ge 2$
and $\frac{1}{3}\ln v$ lies strictly below the optimal interval for all $q \ge 3$. Also
(`Dec_other.tex:114`), round-robin tournaments require even $v \ge 4$ for $v > k$ and
$b > r > \lambda$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration Filter Topology

/-! ### General `1`-resolution and $\alpha$-resolution scheme optimality bridge -/

section ResolutionSchemeBridge

/-- Communication cost of an `α`-resolution with `α = k / gcd(v, k)` and `k = kStar v ε` matches
Baranyai's optimal-SS resolution cost `log₂(v / gcd(v, kStar v ε))`. -/
theorem commCost_alphaRes_eq_baranyai_of_eq {v k α : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty (Fin v)] [Nonempty L] [IsLineRegular (Fin v) L k]
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsAlphaResolution (Fin v) R α)
    {ε : ℝ} (hε : 0 ≤ ε) (hk : k = kStar v ε) (hα : α = k / Nat.gcd v k) (hk_pos : 0 < k) :
    commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ α) ε) =
      Real.logb 2 ((v : ℝ) / (Nat.gcd v (kStar v ε) : ℝ)) := by
  rw [commCost_blockResMech_fin_of_isAlphaResolution (k := k) hR hε, hα, hk]
  have hdvd := Nat.gcd_dvd_right v (kStar v ε)
  have hgcd_pos := Nat.gcd_pos_of_pos_right v (hk ▸ hk_pos)
  have hk_ne : ((kStar v ε : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk ▸ hk_pos).ne'
  have hgcd_ne : ((Nat.gcd v (kStar v ε) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgcd_pos.ne'
  rw [Nat.cast_div hdvd hgcd_ne]; congr 1; field_simp [hk_ne, hgcd_ne]

/-- If a `k`-line-regular design `(Fin v, L)` admits a `1`-resolution (`0 < k`), then `k ∣ v`. -/
theorem oneResolution_dvd_card_points {v k : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty L] [IsLineRegular (Fin v) L k] (hk : 0 < k)
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsAlphaResolution (Fin v) R 1) :
    k ∣ v := by
  have hres := (isResolvable_iff (Fin v) L).mpr ((isAlphaResolvable_iff (Fin v) L 1).mpr ⟨R, hR⟩)
  simpa only [Fintype.card_fin] using hres.dvd_card_points hk

/-- Complete scheme summary for any `1`-resolution `R` of a `(Fin v, L)` block design (`0 < k < v`,
`0 < n`, `0 < ε`): decomposition, unbiasedness, loss `blockDesignRisk n v k ε`, communication cost
`log₂(v / k)`, and exact threshold iff for achieving `unbiasedOptimalPUT n v ε`. -/
theorem oneResolution_scheme_properties {n v k r m : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsAlphaResolution (Fin v) R 1)
    {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition (blockResPrior R)
        (blockResMech (Fin v) L R (fun _ ↦ 1) ε) (blockDesignMech (Fin v) L r ε) ε ∧
      IsUnbiasedShared (blockResPrior R)
        (blockResMech (Fin v) L R (fun _ ↦ 1) ε) (blockResEstimator n v k L R ε) ∧
      schemeLoss (blockResPrior R)
        (blockResMech (Fin v) L R (fun _ ↦ 1) ε) (blockResEstimator n v k L R ε) =
          blockDesignRisk n v k ε ∧
      commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε) =
          Real.logb 2 ((v : ℝ) / (k : ℝ)) ∧
      (schemeLoss (blockResPrior R)
          (blockResMech (Fin v) L R (fun _ ↦ 1) ε) (blockResEstimator n v k L R ε) =
            unbiasedOptimalPUT n v ε ↔
        optThresh v (k : ℤ) ((k : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ)) := by
  have : Nonempty (Fin v) := ⟨⟨0, lt_trans hk hkv⟩⟩
  have hRC : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C 1 := fun _ hC ↦ hR.isResolutionClass hC
  have hdec := isMechanismDecomposition_blockResMech (r := r) (k := k) hRC hε
  have hunb := isUnbiasedShared_blockResMech (r := r) (k := k) (m := m) hn hk hkv hRC hε
  have hloss := schemeLoss_blockResMech (r := r) (k := k) (m := m) hn hk hkv hRC hε
  have hcomm := commCost_blockResMech_fin_of_isAlphaResolution (k := k) hR hε.le
  rw [Nat.cast_one, mul_one] at hcomm
  have hput := blockDesignScheme_achieves_unbiasedOptimalPUT_iff_thresh
    (L := L) (r := r) (m := m) hn hk hkv hε
  rw [noSharedSchemeLoss_blockDesign (m := m) hn hk hkv hε, ← hloss] at hput
  exact ⟨hdec, hunb, hloss, hcomm, hput⟩

private lemma kStar_eq_of_mem_optKSets_of_coprime {v k : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hk_mem : k ∈ optKSets v ε) (hdvd : k ∣ v) (hk2 : 2 ≤ k)
    (hcop_lo : (∃ t : ℕ, 1 ≤ t ∧ t + 1 < v ∧ (ε : EReal) = optThresh v (t : ℤ) ((t : ℤ) + 1) ∧
      k = t) → Nat.Coprime v (k + 1))
    (hcop_hi : (∃ t : ℕ, 1 ≤ t ∧ t + 1 < v ∧ (ε : EReal) = optThresh v (t : ℤ) ((t : ℤ) + 1) ∧
      k = t + 1) → Nat.Coprime v (k - 1)) : kStar v ε = k := by
  have hlt_k : v / k < v := Nat.div_lt_self (by omega) (by omega)
  have hle : v / Nat.gcd v (kStar v ε) ≤ v / k := by
    rw [← Nat.gcd_eq_right hdvd]; exact div_gcd_kStar_le hv hε hk_mem
  have hstar_mem := kStar_mem_optKSets hv hε
  rcases optKSets_eq_pair_or_singleton hv hε with
    ⟨t, ht1, htv, heq, hset⟩ | ⟨⟨k₀, hset⟩, _⟩
  · rw [hset, Finset.mem_insert, Finset.mem_singleton] at hk_mem hstar_mem
    rcases hk_mem with rfl | rfl <;> rcases hstar_mem with h | h
    · exact h
    · have hcop := hcop_lo ⟨k, ht1, htv, heq, rfl⟩
      rw [h, hcop.gcd_eq_one, Nat.div_one] at hle; omega
    · have hcop := hcop_hi ⟨t, ht1, htv, heq, rfl⟩
      rw [Nat.add_sub_cancel] at hcop
      rw [h, hcop.gcd_eq_one, Nat.div_one] at hle; omega
    · exact h
  · rw [hset, Finset.mem_singleton] at hk_mem hstar_mem; exact hstar_mem.trans hk_mem.symm

private lemma kStar_eq_of_strict_lower_thresh {v k : ℕ} (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) (hdvd : k ∣ v) (hcop : Nat.Coprime v (k - 1))
    (hlt : optThresh v (k : ℤ) ((k : ℤ) + 1) < (ε : EReal))
    (hle : (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ)) : kStar v ε = k := by
  have hmem : k ∈ optKSets v ε := mem_optKSets_iff.mpr ⟨⟨hk1, hkv⟩, hlt.le, hle⟩
  have hstar_mem := kStar_mem_optKSets hv hε
  rcases optKSets_eq_pair_or_singleton hv hε with
    ⟨t, _, _, heq, hset⟩ | ⟨⟨k₀, hset⟩, _⟩
  · rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem hstar_mem
    rcases hmem with rfl | h_eq
    · exfalso; rw [heq] at hlt; exact lt_irrefl _ hlt
    · rw [show t = k - 1 by omega] at hstar_mem
      have hle' := div_gcd_kStar_le hv hε (by rw [hset, h_eq]; simp : k ∈ optKSets v ε)
      rw [Nat.gcd_eq_right hdvd] at hle'
      rcases hstar_mem with h1 | h2
      · rw [h1, hcop.gcd_eq_one, Nat.div_one] at hle'
        have : v / k < v := Nat.div_lt_self (by omega) (by omega); omega
      · exact h2.trans (by omega)
  · rw [hset, Finset.mem_singleton] at hmem hstar_mem; exact hstar_mem.trans hmem.symm

private lemma optThresh_eq_coe_real {v k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : k₂ = k₁ + 1)
    (hk₂v : k₂ < v) : optThresh v k₁ k₂ =
      ((((1 / 2 : ℝ) * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂))) : ℝ) :
        EReal) := by rw [optThresh_eq_coe hk₁ hk₂ hk₂v]; norm_cast

end ResolutionSchemeBridge

/-! ### Asymptotic and arithmetic helper lemmas -/

section AsymptoticsHelpers

private lemma two_le_pow {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 2 ≤ q ^ k :=
  hq.trans (Nat.le_self_pow (by omega) q)

private lemma le_cube_of_two_le {q : ℕ} (hq : 2 ≤ q) : 4 * q ≤ q ^ 3 := by
  have : 4 ≤ q ^ 2 := by nlinarith
  nlinarith [show q ^ 3 = q ^ 2 * q by ring]

private lemma real_pow_div_pow_sub {x : ℝ} (hx : x ≠ 0) {a b : ℕ} (hab : b ≤ a) :
    x ^ a / x ^ b = x ^ (a - b) :=
  div_eq_of_eq_mul (pow_ne_zero b hx) (by rw [← pow_add, Nat.sub_add_cancel hab])

private lemma real_pow_mul_inv_pow {x : ℝ} (hx : x ≠ 0) {a b : ℕ} (hab : b ≤ a) :
    x ^ a * (x⁻¹) ^ b = x ^ (a - b) := by
  rw [inv_pow, ← div_eq_mul_inv, real_pow_div_pow_sub hx hab]

private lemma tendsto_inv_nat_zero : Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_pow_zero {c : ℕ} (hc : 0 < c) :
    Tendsto (fun q : ℕ ↦ ((q : ℝ)⁻¹) ^ c) atTop (nhds 0) := by
  simpa [zero_pow hc.ne'] using tendsto_inv_nat_zero.pow c

private lemma tendsto_one_sub_inv_pow {c : ℕ} (hc : 0 < c) :
    Tendsto (fun q : ℕ ↦ (1 : ℝ) - ((q : ℝ)⁻¹) ^ c) atTop (nhds 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_pow_zero hc)

private lemma tendsto_one_add_inv_pow {c : ℕ} (hc : 0 < c) :
    Tendsto (fun q : ℕ ↦ (1 : ℝ) + ((q : ℝ)⁻¹) ^ c) atTop (nhds 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_pow_zero hc)

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_cube_add_one_atTop :
    Tendsto (fun q : ℕ ↦ Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun q ↦ ?_) tendsto_log_natCast_atTop
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq0) <| by
      exact_mod_cast le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) q) (Nat.le_succ _)

private lemma tendsto_div_of_sub_tendsto {f g : ℕ → ℝ} {c L : ℝ}
    (hsub : Tendsto (fun n ↦ f n - c * g n) atTop (nhds L))
    (hg : Tendsto g atTop atTop) : Tendsto (fun n ↦ f n / g n) atTop (nhds c) := by
  have hmul : Tendsto (fun n ↦ c + (f n - c * g n) * (g n)⁻¹) atTop (nhds c) := by
    simpa using (tendsto_const_nhds (x := c)).add (hsub.mul (tendsto_inv_atTop_zero.comp hg))
  refine hmul.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with n hn; field_simp [hn.ne']; ring

private lemma tendsto_half_log_mul_pow_sub_log_div {arg r : ℕ → ℝ} {a : ℕ} {c : ℝ}
    (hc : c = (a : ℝ) / 2) (hc_pos : 0 < c) (hr : Tendsto r atTop (nhds 1))
    (heq : ∀ᶠ q in atTop, 0 < r q ∧ arg q = (q : ℝ) ^ a * r q) :
    Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log (arg q) - c * Real.log (q : ℝ))
        atTop (nhds 0) ∧
      Tendsto (fun q : ℕ ↦ ((1 / 2 : ℝ) * Real.log (arg q)) / (c * Real.log (q : ℝ)))
        atTop (nhds 1) := by
  have hlog : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log (r q)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hr.log one_ne_zero)
  have hsub : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log (arg q) - c * Real.log (q : ℝ))
      atTop (nhds 0) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 2, heq] with q _ ⟨hr_pos, harg⟩
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [harg, Real.log_mul (pow_pos hq_pos a).ne' hr_pos.ne', Real.log_pow, hc]; ring
  exact ⟨hsub, tendsto_div_of_sub_tendsto (by simpa using hsub)
    (Tendsto.const_mul_atTop hc_pos tendsto_log_natCast_atTop)⟩

private lemma tendsto_half_log_sub_two_thirds_cube {arg r₁ : ℕ → ℝ}
    (hr₁ : Tendsto r₁ atTop (nhds 1))
    (heq : ∀ᶠ q in atTop, 0 < r₁ q ∧ arg q = (q : ℝ) ^ 4 * r₁ q) :
    Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log (arg q) -
        (2 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun q : ℕ ↦ ((1 / 2 : ℝ) * Real.log (arg q)) /
        Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds (2 / 3 : ℝ)) := by
  let r₂ : ℕ → ℝ := fun q ↦ 1 + ((q : ℝ)⁻¹) ^ 3
  have hr₂ : Tendsto r₂ atTop (nhds 1) := tendsto_one_add_inv_pow (by decide)
  have hlog : Tendsto (fun q : ℕ ↦
      (1 / 2 : ℝ) * Real.log (r₁ q) - (2 / 3 : ℝ) * Real.log (r₂ q)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hr₁.log one_ne_zero)).sub
      ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (hr₂.log one_ne_zero))
  have hsub : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log (arg q) -
      (2 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 2, heq] with q _ ⟨hr₁_pos, harg⟩
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hr₂_pos : 0 < r₂ q := by dsimp only [r₂]; positivity
    have hcube : ((q ^ 3 + 1 : ℕ) : ℝ) = (q : ℝ) ^ 3 * r₂ q := by
      dsimp only [r₂]; push_cast; field_simp [hq_pos.ne']
    rw [harg, hcube, Real.log_mul (pow_pos hq_pos 4).ne' hr₁_pos.ne',
      Real.log_mul (pow_pos hq_pos 3).ne' hr₂_pos.ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  exact ⟨hsub, tendsto_div_of_sub_tendsto hsub tendsto_log_cube_add_one_atTop⟩

private lemma tendsto_half_log_sub_log_of_mul_sq {arg r : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hr : Tendsto r atTop (nhds L))
    (heq : ∀ᶠ v in atTop, 0 < r v ∧ arg v = (v : ℝ) ^ 2 * r v) :
    Tendsto (fun v : ℕ ↦ (1 / 2 : ℝ) * Real.log (arg v) - Real.log (v : ℝ))
        atTop (nhds ((1 / 2 : ℝ) * Real.log L)) ∧
      Tendsto (fun v : ℕ ↦ ((1 / 2 : ℝ) * Real.log (arg v)) / Real.log (v : ℝ))
        atTop (nhds 1) := by
  have hsub : Tendsto (fun v : ℕ ↦ (1 / 2 : ℝ) * Real.log (arg v) - Real.log (v : ℝ))
      atTop (nhds ((1 / 2 : ℝ) * Real.log L)) := by
    refine ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hr.log hL.ne')).congr' ?_
    filter_upwards [eventually_ge_atTop 2, heq] with v _ ⟨hr_pos, harg⟩
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    rw [harg, Real.log_mul (pow_pos hv_pos 2).ne' hr_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring
  exact ⟨hsub, tendsto_div_of_sub_tendsto (by simpa using hsub) tendsto_log_natCast_atTop⟩

end AsymptoticsHelpers

/-! ### Subsection 6.1: Resolution from Affine Geometry (`lem:affine`, `eq:opt_eps_AG`) -/

section AffineGeometryScheme

/-- Product formula for Gaussian binomial coefficients (`Dec_other.tex`, Eq. (33)):
$\binom{d}{m}_q = \frac{\prod_{i=0}^{m-1} (q^{d-i} - 1)}{\prod_{i=0}^{m-1} (q^{m-i} - 1)}$
in any characteristic-zero field `R` when `1 < q` and `m ≤ d`. -/
theorem ag_qChoose_formula {R : Type*} [Field R] [CharZero R] {q d m : ℕ} (hq : 1 < q)
    (hm : m ≤ d) :
    (Combinatorics.QAnalogue.qChoose q d m : R) =
      (∏ i ∈ Finset.range m, ((q : R) ^ (d - i) - 1)) /
        (∏ i ∈ Finset.range m, ((q : R) ^ (m - i) - 1)) :=
  qChoose_cast_eq_prod_div q hq hm

section AffineParallelBridge
open scoped Affine

/-- Two nonempty `m`-flats `s₁, s₂ : AffineSubspaceDim F P m` lie in the same parallel class of
`affineGeometryResolution F P m` if and only if they are parallel (`s₁.1 ∥ s₂.1`). -/
theorem ag_parallel_iff_mem_part {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ)
    (s₁ s₂ : AffineSubspaceDim F P m) :
    s₁ ∈ (affineGeometryResolution F P m).part s₂ ↔ s₁.1 ∥ s₂.1 := by
  rw [part_affineGeometryResolution_eq, mem_parallelClass_affineSubspaceDim_iff]
  have hne₁ : s₁.1 ≠ ⊥ := s₁.ne_bot
  have hne₂ : s₂.1 ≠ ⊥ := s₂.ne_bot
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact ⟨fun h ↦ ⟨h, by simp [hne₁, hne₂]⟩, fun h ↦ h.1⟩

/-- Translation-coset characterization of `ag_parallel_iff_mem_part` (`Dec_other.tex` footnote):
two `m`-flats lie in the same parallel class iff one is a vector translate of the other. -/
theorem ag_mem_part_iff_exists_vadd {F P V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddTorsor V P] [Finite F] [FiniteDimensional F V] (m : ℕ)
    (s₁ s₂ : AffineSubspaceDim F P m) :
    s₁ ∈ (affineGeometryResolution F P m).part s₂ ↔
      ∃ v : V, s₂.1 = s₁.1.map (AffineEquiv.constVAdd F P v) :=
  ag_parallel_iff_mem_part m s₁ s₂

end AffineParallelBridge

/-- Lemma `\label{lem:affine}` (`Dec_other.tex:25-36`): over any finite field `F` of size `q` and
any `d`-dimensional affine space `(P, V)` (`1 ≤ m < d`), `(P, AffineSubspaceDim F P m)` is a
tactical block design with parameters
`(q^d, q^(d - m) * qChoose q d m, qChoose q d m, q^m, qChoose q (d - 1) (m - 1))`, satisfying the
strict design inequalities and admitting the parallel-class `1`-resolution
`affineGeometryResolution F P m`. -/
theorem ag_params_and_oneResolution (F P : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddTorsor V P] [Fintype F] [FiniteDimensional F V] [Nonempty P]
    {q d m : ℕ} (hq : Fintype.card F = q) (hd : Module.finrank F V = d)
    (hm : 1 ≤ m) (hmd : m < d) :
    Nat.card P = q ^ d ∧
      Nat.card (AffineSubspaceDim F P m) =
        q ^ (d - m) * Combinatorics.QAnalogue.qChoose q d m ∧
      IsTactical P (AffineSubspaceDim F P m)
        (Combinatorics.QAnalogue.qChoose q d m) (q ^ m) ∧
      IsBlockDesign P (AffineSubspaceDim F P m)
        (q ^ m) (Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1)) ∧
      (q ^ m < q ^ d ∧
        Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1) <
          Combinatorics.QAnalogue.qChoose q d m ∧
        Combinatorics.QAnalogue.qChoose q d m <
          q ^ (d - m) * Combinatorics.QAnalogue.qChoose q d m) ∧
      IsAlphaResolution P (affineGeometryResolution F P m) 1 ∧
      (affineGeometryResolution F P m).parts.card = Combinatorics.QAnalogue.qChoose q d m ∧
      (∀ C ∈ (affineGeometryResolution F P m).parts, C.card = q ^ (d - m)) := by
  have hq1 : 1 < q := hq ▸ Fintype.one_lt_card
  have hP := natCard_points_eq_pow F P; have hL := natCard_affineSubspaceDim F P m
  have htac := isTactical_affineSubspaceDim (F := F) (P := P) m
  have hbd := isBlockDesign_affineSubspaceDim (F := F) (P := P) hm
  have hparts := card_parts_affineGeometryResolution F P m
  rw [hq, hd] at hP hL htac hbd hparts
  refine ⟨hP, hL, htac, hbd, affineGeometry_strict_ineq hq1 hm hmd,
    isAlphaResolution_affineGeometryResolution F P m, hparts, fun C hC ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := mem_parts_affineGeometryResolution_iff.mp hC
  have hc := card_parallelClass_affineSubspaceDim (F := F) (P := P) hW
  rwa [hq, hd] at hc

/-- Prime-power realization of Lemma `\label{lem:affine}` on `Fin (q ^ d)` via
`exists_affineGeometry_of_isPrimePow`. -/
theorem ag_params_and_oneResolution_of_isPrimePow {q m d : ℕ} (hq : IsPrimePow q)
    (hm : 1 ≤ m) (hmd : m < d) :
    ∃ (L : Type) (_ : Membership (Fin (q ^ d)) L) (_ : Fintype L) (_ : DecidableEq L)
      (R : Finpartition (Finset.univ : Finset L)),
      Nat.card L = q ^ (d - m) * Combinatorics.QAnalogue.qChoose q d m ∧
      IsTactical (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q d m) (q ^ m) ∧
      IsBlockDesign (Fin (q ^ d)) L (q ^ m) (Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1)) ∧
      IsAlphaResolution (Fin (q ^ d)) R 1 ∧
      (q ^ m < q ^ d ∧
        Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1) <
          Combinatorics.QAnalogue.qChoose q d m ∧
        Combinatorics.QAnalogue.qChoose q d m <
          q ^ (d - m) * Combinatorics.QAnalogue.qChoose q d m) := by
  obtain ⟨L, hmem, hfin, hdec, hcard, htac, hbd, hres, hi1, hi2, hi3⟩ :=
    exists_affineGeometry_of_isPrimePow hq hm hmd
  obtain ⟨R, hR⟩ := (isAlphaResolvable_iff (Fin (q ^ d)) L 1).mp
    ((isResolvable_iff (Fin (q ^ d)) L).mp hres)
  exact ⟨L, hmem, hfin, hdec, R, hcard, htac, hbd, hR, hi1, hi2, hi3⟩

private lemma kStar_ag_eq {q m d : ℕ} (hq : 1 < q) (hm : 1 ≤ m) (hmd : m < d) {ε : ℝ}
    (hε : 0 < ε) (hmem : q ^ m ∈ optKSets (q ^ d) ε) : kStar (q ^ d) ε = q ^ m := by
  have hv2 := two_le_pow hq (by omega : 1 ≤ d); have hk2 := two_le_pow hq hm
  have hdvd : q ∣ q ^ m := dvd_pow_self q (by omega)
  refine kStar_eq_of_mem_optKSets_of_coprime hv2 hε hmem (Nat.pow_dvd_pow q hmd.le) hk2 ?_ ?_
  · rintro ⟨t, _, _, _, rfl⟩
    have hcop := (Nat.coprime_self_add_right (m := q ^ m) (n := 1)).mpr (Nat.coprime_one_right _)
    exact (hcop.coprime_dvd_left hdvd).pow_left d
  · rintro ⟨t, _, _, _, _⟩
    have h1 := (Nat.coprime_self_add_right (m := q ^ m - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    have hcop : Nat.Coprime (q ^ m) (q ^ m - 1) := (show q ^ m - 1 + 1 = q ^ m by omega) ▸ h1.symm
    exact (hcop.coprime_dvd_left hdvd).pow_left d

/-- Corollary (`Dec_other.tex:40-54`, `\eqref{eq:opt_eps_AG}`): for any `1`-resolution `R` of a
block design on `Fin (q ^ d)` realizing `AG_m(d, q)` (`1 < q`, `1 ≤ m < d`), the resulting
resolution scheme has communication cost `(d - m) * Real.logb 2 q` (`= log₂(q^d / q^m)`), preserves
the exact unbiased risk `blockDesignRisk n (q ^ d) (q ^ m) ε`, and achieves `unbiasedOptimalPUT`
if and only if `ε ∈ [E(q^m, q^m + 1; q^d), E(q^m - 1, q^m; q^d)]`, where moreover
`kStar (q ^ d) ε = q ^ m` and the communication cost matches Baranyai's optimal-SS resolution. -/
theorem ag_resolutionScheme_of_isResolution {n q m d : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin (q ^ d)) L] [Nonempty L]
    [IsTactical (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q d m) (q ^ m)]
    [IsPairwiseBalanced (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1))]
    (hn : 0 < n) (hq : 1 < q) (hm : 1 ≤ m) (hmd : m < d)
    {R : Finpartition (Finset.univ : Finset L)} (hR : IsAlphaResolution (Fin (q ^ d)) R 1)
    {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
        (blockDesignMech (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q d m) ε) ε ∧
      IsUnbiasedShared (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (q ^ d) (q ^ m) L R ε) ∧
      schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (q ^ d) (q ^ m) L R ε) = blockDesignRisk n (q ^ d) (q ^ m) ε ∧
      commCost (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε) =
        ((d : ℝ) - (m : ℝ)) * Real.logb 2 (q : ℝ) ∧
      (schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
          (blockResEstimator n (q ^ d) (q ^ m) L R ε) = unbiasedOptimalPUT n (q ^ d) ε ↔
        optThresh (q ^ d) ((q ^ m : ℕ) : ℤ) (((q ^ m : ℕ) : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh (q ^ d) (((q ^ m : ℕ) : ℤ) - 1) ((q ^ m : ℕ) : ℤ)) ∧
      (optThresh (q ^ d) ((q ^ m : ℕ) : ℤ) (((q ^ m : ℕ) : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh (q ^ d) (((q ^ m : ℕ) : ℤ) - 1) ((q ^ m : ℕ) : ℤ) →
        kStar (q ^ d) ε = q ^ m ∧
          commCost (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε) =
            Real.logb 2 (((q ^ d : ℕ) : ℝ) / (Nat.gcd (q ^ d) (kStar (q ^ d) ε) : ℝ))) := by
  have hk_pos : 0 < q ^ m := pow_pos (by omega) m
  have hk_lt : q ^ m < q ^ d := Nat.pow_lt_pow_right hq hmd
  have : Nonempty (Fin (q ^ d)) := ⟨⟨0, lt_trans hk_pos hk_lt⟩⟩
  obtain ⟨hdec, hunb, hloss, hcomm, hopt⟩ :=
    oneResolution_scheme_properties (L := L) (r := Combinatorics.QAnalogue.qChoose q d m)
      (m := Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1)) hn hk_pos hk_lt hR hε
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hcomm_eq : Real.logb 2 (((q ^ d : ℕ) : ℝ) / ((q ^ m : ℕ) : ℝ)) =
      ((d : ℝ) - (m : ℝ)) * Real.logb 2 (q : ℝ) := by
    have hpow : (((q ^ d : ℕ) : ℝ) / ((q ^ m : ℕ) : ℝ)) = (q : ℝ) ^ (d - m) := by
      push_cast; exact real_pow_div_pow_sub hq_pos.ne' hmd.le
    rw [hpow, Real.logb_pow, Nat.cast_sub hmd.le]
  rw [hcomm_eq] at hcomm
  refine ⟨hdec, hunb, hloss, hcomm, hopt, fun hthresh ↦ ?_⟩
  have hkstar := kStar_ag_eq hq hm hmd hε (mem_optKSets_iff.mpr ⟨⟨hk_pos, hk_lt⟩, hthresh⟩)
  have hgcd : Nat.gcd (q ^ d) (kStar (q ^ d) ε) = q ^ m := by
    rw [hkstar, Nat.gcd_eq_right (Nat.pow_dvd_pow q hmd.le)]
  exact ⟨hkstar, by rw [hcomm, hgcd, ← hcomm_eq]⟩

/-- Unconditional existence of the `AG_m(d, q)` resolution scheme for every prime power `q` and
integers `1 ≤ m < d`, `0 < n`, `0 < ε`. -/
theorem exists_ag_resolutionScheme_of_isPrimePow {n q m d : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m)
    (hmd : m < d) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Type) (_ : Membership (Fin (q ^ d)) L) (_ : Fintype L) (_ : DecidableEq L)
      (_ : Nonempty L)
      (_ : IsTactical (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q d m) (q ^ m))
      (_ : IsPairwiseBalanced (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q (d - 1) (m - 1)))
      (R : Finpartition (Finset.univ : Finset L)),
      IsAlphaResolution (Fin (q ^ d)) R 1 ∧
      IsMechanismDecomposition (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
        (blockDesignMech (Fin (q ^ d)) L (Combinatorics.QAnalogue.qChoose q d m) ε) ε ∧
      IsUnbiasedShared (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (q ^ d) (q ^ m) L R ε) ∧
      schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (q ^ d) (q ^ m) L R ε) = blockDesignRisk n (q ^ d) (q ^ m) ε ∧
      commCost (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε) =
        ((d : ℝ) - (m : ℝ)) * Real.logb 2 (q : ℝ) ∧
      (schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ d)) L R (fun _ ↦ 1) ε)
          (blockResEstimator n (q ^ d) (q ^ m) L R ε) = unbiasedOptimalPUT n (q ^ d) ε ↔
        optThresh (q ^ d) ((q ^ m : ℕ) : ℤ) (((q ^ m : ℕ) : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh (q ^ d) (((q ^ m : ℕ) : ℤ) - 1) ((q ^ m : ℕ) : ℤ)) ∧
      (optThresh (q ^ d) ((q ^ m : ℕ) : ℤ) (((q ^ m : ℕ) : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh (q ^ d) (((q ^ m : ℕ) : ℤ) - 1) ((q ^ m : ℕ) : ℤ) →
        kStar (q ^ d) ε = q ^ m) := by
  obtain ⟨L, hmem, hfin, hdec, R, hcard, htac, hbd, hR, _, _, _⟩ :=
    ag_params_and_oneResolution_of_isPrimePow hq hm hmd
  have hne : Nonempty L := Fintype.card_pos_iff.mp <| by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact Nat.mul_pos (pow_pos hq.pos _) (Combinatorics.QAnalogue.qChoose_pos q hmd.le)
  have hpb := hbd.toIsPairwiseBalanced
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ag_resolutionScheme_of_isResolution hn hq.one_lt hm hmd hR hε
  exact ⟨L, hmem, hfin, hdec, hne, htac, hpb, R, hR, h1, h2, h3, h4, h5, fun ht ↦ (h6 ht).1⟩

/-- Exact real-number representation of the lower and upper `AG_m(d, q)` optimality thresholds
`\eqref{eq:opt_eps_AG}` for `q ≥ 2` and `1 ≤ m < d`. -/
lemma ag_optThresh_eq_coe {q m d : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hmd : m < d) :
    optThresh (q ^ d) ((q ^ m : ℕ) : ℤ) (((q ^ m : ℕ) : ℤ) + 1) =
        ((((1 / 2 : ℝ) * Real.log ((((q ^ d : ℕ) : ℝ) - ((q ^ m : ℕ) : ℝ)) *
          (((q ^ d : ℕ) : ℝ) - (((q ^ m + 1 : ℕ) : ℝ))) /
          (((q ^ m : ℕ) : ℝ) * ((q ^ m + 1 : ℕ) : ℝ)))) : ℝ) : EReal) ∧
      optThresh (q ^ d) (((q ^ m : ℕ) : ℤ) - 1) ((q ^ m : ℕ) : ℤ) =
        ((((1 / 2 : ℝ) * Real.log ((((q ^ d : ℕ) : ℝ) - ((q ^ m - 1 : ℕ) : ℝ)) *
          (((q ^ d : ℕ) : ℝ) - ((q ^ m : ℕ) : ℝ)) /
          (((q ^ m - 1 : ℕ) : ℝ) * ((q ^ m : ℕ) : ℝ)))) : ℝ) : EReal) := by
  have hqm_ge := two_le_pow hq hm
  have hqd_ge : 2 * q ^ m ≤ q ^ d := by
    have hm1 := Nat.mul_le_mul_left (q ^ m) (two_le_pow hq (by omega : 1 ≤ d - m))
    rw [← pow_add, Nat.add_sub_of_le hmd.le] at hm1; linarith
  refine ⟨?_, ?_⟩
  · rw [show ((q ^ m : ℕ) : ℤ) + 1 = ((q ^ m + 1 : ℕ) : ℤ) by push_cast; rfl,
      optThresh_eq_coe_real (v := q ^ d) (k₁ := q ^ m) (k₂ := q ^ m + 1)
        (by omega) rfl (by omega)]
  · rw [show ((q ^ m : ℕ) : ℤ) - 1 = ((q ^ m - 1 : ℕ) : ℤ) by omega,
      optThresh_eq_coe_real (v := q ^ d) (k₁ := q ^ m - 1) (k₂ := q ^ m)
        (by omega) (by omega) (by omega)]

/-- Algebraic identity `(d - m) * Real.log q = Real.log ((q ^ d : ℝ) / (q ^ m : ℝ))` matching
the remark at `Dec_other.tex:55` (`(d - m) ln q = ln(v / k)`). -/
lemma ag_log_div_eq {q m d : ℕ} (hq : 1 < q) (hmd : m ≤ d) :
    ((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ) =
      Real.log (((q ^ d : ℕ) : ℝ) / ((q ^ m : ℕ) : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [show (((q ^ d : ℕ) : ℝ) / ((q ^ m : ℕ) : ℝ)) = (q : ℝ) ^ (d - m) by
    push_cast; exact real_pow_div_pow_sub hq_pos.ne' hmd, Real.log_pow, Nat.cast_sub hmd]

private lemma ag_thresh_asymp {m d : ℕ} (hm : 1 ≤ m) (hmd : m < d) {s : ℝ} (hs : |s| ≤ 1) :
    Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log (((q : ℝ) ^ d - (q : ℝ) ^ m) *
        ((q : ℝ) ^ d - ((q : ℝ) ^ m + s)) / ((q : ℝ) ^ m * ((q : ℝ) ^ m + s))) -
        ((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun q : ℕ ↦ ((1 / 2 : ℝ) * Real.log (((q : ℝ) ^ d - (q : ℝ) ^ m) *
        ((q : ℝ) ^ d - ((q : ℝ) ^ m + s)) / ((q : ℝ) ^ m * ((q : ℝ) ^ m + s)))) /
        (((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ))) atTop (nhds 1) := by
  let r : ℕ → ℝ := fun q ↦
    ((1 - ((q : ℝ)⁻¹) ^ (d - m)) * (1 - ((q : ℝ)⁻¹) ^ (d - m) - s * ((q : ℝ)⁻¹) ^ d)) /
      (1 + s * ((q : ℝ)⁻¹) ^ m)
  have hr : Tendsto r atTop (nhds 1) := by
    have h1 := tendsto_one_sub_inv_pow (c := d - m) (by omega)
    have h2 : Tendsto (fun q : ℕ ↦ 1 - ((q : ℝ)⁻¹) ^ (d - m) - s * ((q : ℝ)⁻¹) ^ d)
        atTop (nhds 1) := by
      simpa using h1.sub ((tendsto_inv_pow_zero (by omega : 0 < d)).const_mul s)
    have h3 : Tendsto (fun q : ℕ ↦ 1 + s * ((q : ℝ)⁻¹) ^ m) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_inv_pow_zero hm).const_mul s)
    simpa [r, Pi.div_def] using (h1.mul h2).div h3 one_ne_zero
  have hc : (d : ℝ) - (m : ℝ) = ((2 * (d - m) : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hmd.le]; ring
  refine tendsto_half_log_mul_pow_sub_log_div hc (sub_pos.mpr (Nat.cast_lt.mpr hmd)) hr ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hq_pos d
  have hqm_ge : (2 : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast two_le_pow hq hm
  have hqd_ge : 2 * (q : ℝ) ^ m ≤ (q : ℝ) ^ d := by
    have hm1 := Nat.mul_le_mul_left (q ^ m) (two_le_pow hq (by omega : 1 ≤ d - m))
    rw [← pow_add, Nat.add_sub_of_le hmd.le, mul_comm] at hm1; exact_mod_cast hm1
  have ⟨hs1, hs2⟩ := abs_le.mp hs
  have hpow_dm : (q : ℝ) ^ d * ((q : ℝ)⁻¹) ^ (d - m) = (q : ℝ) ^ m := by
    rw [real_pow_mul_inv_pow hq_pos.ne' (by omega), Nat.sub_sub_self hmd.le]
  have hpow_d : (q : ℝ) ^ d * ((q : ℝ)⁻¹) ^ d = 1 := by rw [inv_pow, mul_inv_cancel₀ hqd_pos.ne']
  have hpow_m : (q : ℝ) ^ m * ((q : ℝ)⁻¹) ^ m = 1 := by rw [inv_pow, mul_inv_cancel₀ hqm_pos.ne']
  have hf1 : (q : ℝ) ^ d - (q : ℝ) ^ m = (q : ℝ) ^ d * (1 - ((q : ℝ)⁻¹) ^ (d - m)) := by
    linear_combination hpow_dm
  have hf2 : (q : ℝ) ^ d - ((q : ℝ) ^ m + s) =
      (q : ℝ) ^ d * (1 - ((q : ℝ)⁻¹) ^ (d - m) - s * ((q : ℝ)⁻¹) ^ d) := by
    linear_combination hpow_dm + s * hpow_d
  have hf3 : (q : ℝ) ^ m * ((q : ℝ) ^ m + s) = (q : ℝ) ^ (2 * m) * (1 + s * ((q : ℝ)⁻¹) ^ m) := by
    rw [two_mul, pow_add]; linear_combination -s * ((q : ℝ) ^ m * hpow_m)
  have hdiv : (q : ℝ) ^ d * (q : ℝ) ^ d / (q : ℝ) ^ (2 * m) = (q : ℝ) ^ (2 * (d - m)) := by
    rw [← pow_add, ← two_mul, real_pow_div_pow_sub hq_pos.ne' (by omega),
      ← Nat.mul_sub_left_distrib]
  have hn1 : 0 < 1 - ((q : ℝ)⁻¹) ^ (d - m) :=
    pos_of_mul_pos_right (by rw [← hf1]; linarith) hqd_pos.le
  have hn2 : 0 < 1 - ((q : ℝ)⁻¹) ^ (d - m) - s * ((q : ℝ)⁻¹) ^ d :=
    pos_of_mul_pos_right (by rw [← hf2]; linarith) hqd_pos.le
  have hd : 0 < 1 + s * ((q : ℝ)⁻¹) ^ m :=
    pos_of_mul_pos_right (by rw [← hf3]; exact mul_pos hqm_pos (by linarith))
      (pow_pos hq_pos (2 * m)).le
  refine ⟨by dsimp only [r]; positivity, ?_⟩
  rw [hf1, hf2, hf3]; dsimp only [r]; rw [← hdiv]; field_simp [(pow_pos hq_pos (2 * m)).ne', hd.ne']

/-- Large-`q` asymptotic limit (`Dec_other.tex:55`): the lower endpoint
$E(q^m, q^m + 1; q^d)$ satisfies $E(q^m, q^m + 1; q^d) - (d - m)\ln q \to 0$ (and ratio $\to 1$)
as $q \to \infty$, where $(d - m)\ln q = \ln(q^d / q^m)$. -/
theorem ag_optThresh_lower_sub_tendsto {m d : ℕ} (hm : 1 ≤ m) (hmd : m < d) :
    Tendsto (fun q : ℕ ↦
      (1 / 2 : ℝ) * Real.log ((((q ^ d : ℕ) : ℝ) - ((q ^ m : ℕ) : ℝ)) *
        (((q ^ d : ℕ) : ℝ) - ((q ^ m + 1 : ℕ) : ℝ)) /
        (((q ^ m : ℕ) : ℝ) * ((q ^ m + 1 : ℕ) : ℝ))) -
      ((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun q : ℕ ↦
      ((1 / 2 : ℝ) * Real.log ((((q ^ d : ℕ) : ℝ) - ((q ^ m : ℕ) : ℝ)) *
        (((q ^ d : ℕ) : ℝ) - ((q ^ m + 1 : ℕ) : ℝ)) /
        (((q ^ m : ℕ) : ℝ) * ((q ^ m + 1 : ℕ) : ℝ)))) /
      (((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ))) atTop (nhds 1) := by
  simpa using ag_thresh_asymp hm hmd (s := 1) (by norm_num)

/-- Large-`q` asymptotic limit (`Dec_other.tex:55`): the upper endpoint
$E(q^m - 1, q^m; q^d)$ satisfies $E(q^m - 1, q^m; q^d) - (d - m)\ln q \to 0$ (and ratio $\to 1$)
as $q \to \infty$, where $(d - m)\ln q = \ln(q^d / q^m)$. -/
theorem ag_optThresh_upper_sub_tendsto {m d : ℕ} (hm : 1 ≤ m) (hmd : m < d) :
    Tendsto (fun q : ℕ ↦
      (1 / 2 : ℝ) * Real.log ((((q ^ d : ℕ) : ℝ) - ((q ^ m - 1 : ℕ) : ℝ)) *
        (((q ^ d : ℕ) : ℝ) - ((q ^ m : ℕ) : ℝ)) /
        (((q ^ m - 1 : ℕ) : ℝ) * ((q ^ m : ℕ) : ℝ))) -
      ((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun q : ℕ ↦
      ((1 / 2 : ℝ) * Real.log ((((q ^ d : ℕ) : ℝ) - ((q ^ m - 1 : ℕ) : ℝ)) *
        (((q ^ d : ℕ) : ℝ) - ((q ^ m : ℕ) : ℝ)) /
        (((q ^ m - 1 : ℕ) : ℝ) * ((q ^ m : ℕ) : ℝ)))) /
      (((d : ℝ) - (m : ℝ)) * Real.log (q : ℝ))) atTop (nhds 1) := by
  have h := ag_thresh_asymp hm hmd (s := -1) (by norm_num)
  refine ⟨h.1.congr' ?_, h.2.congr' ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have := two_le_pow hq hm
    rw [Nat.cast_sub (by omega : 1 ≤ q ^ m)]; push_cast; ring_nf

end AffineGeometryScheme

/-! ### Subsection 6.2: Resolution from Hadamard `3`-Design (`eq:inc_H3`, `cor:H3_res`) -/

section HadamardThreeDesignScheme

/-- Equivalence between the existence of a Hadamard matrix of order `m` and the existence of a
normalized Hadamard matrix of order `m` (`Dec_other.tex:67`). -/
theorem hadamard_exists_iff_normalized {m : ℕ} (hm : 0 < m) :
    (∃ H : Matrix (Fin m) (Fin m) ℤ, H.IsHadamard) ↔
      ∃ H : Matrix (Fin m) (Fin m) ℤ, H.IsNormalizedHadamard :=
  Matrix.exists_isHadamard_iff_exists_isNormalizedHadamard hm

/-- Block incidence matrix formula (`Dec_other.tex`, `\eqref{eq:inc_H3}`): for any normalized
Hadamard matrix `H` of order `4 * t` (`1 ≤ t`), `Matrix.hadamardThreeIncidence H` has `{0, 1}`
entries matching `[[(1/2)(J + A), (1/2)(J - A)], [1, 0]]` where `A = Matrix.hadamardCore H`, and
represents `Matrix.hadamardThreeFinset H`. -/
theorem hadamardThreeIncidence_eq_blockMatrix {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    (∀ r : Fin (4 * t), ∀ c : Fin (8 * t - 2),
      Matrix.hadamardThreeIncidence H r c = 0 ∨ Matrix.hadamardThreeIncidence H r c = 1) ∧
    (∀ i j : Fin (4 * t - 1),
      ((Matrix.hadamardThreeIncidence H ⟨i.val, by omega⟩
          (Matrix.hadamardThreeColEquiv t (0, j)) : ℤ) : ℝ) =
        (1 / 2 : ℝ) * (1 + (Matrix.hadamardCore H i j : ℝ)) ∧
      ((Matrix.hadamardThreeIncidence H ⟨i.val, by omega⟩
          (Matrix.hadamardThreeColEquiv t (1, j)) : ℤ) : ℝ) =
        (1 / 2 : ℝ) * (1 - (Matrix.hadamardCore H i j : ℝ))) ∧
    (∀ j : Fin (4 * t - 1),
      Matrix.hadamardThreeIncidence H ⟨4 * t - 1, by omega⟩
          (Matrix.hadamardThreeColEquiv t (0, j)) = 1 ∧
      Matrix.hadamardThreeIncidence H ⟨4 * t - 1, by omega⟩
          (Matrix.hadamardThreeColEquiv t (1, j)) = 0) ∧
    (∀ r : Fin (4 * t), ∀ s : Fin 2, ∀ j : Fin (4 * t - 1),
      r ∈ Matrix.hadamardThreeBlock H s j ↔
        Matrix.hadamardThreeIncidence H r (Matrix.hadamardThreeColEquiv t (s, j)) = 1) := by
  refine ⟨Matrix.hadamardThreeIncidence_mem_zero_one H, fun i j ↦ ⟨?_, ?_⟩, fun j ↦ ?_,
    fun r s j ↦ Matrix.mem_hadamardThreeBlock_iff_hadamardThreeIncidence_eq_one H r s j⟩
  · rw [Matrix.hadamardThreeIncidence_apply_zero_eq_div hH.isHadamard]
    rcases hH.hadamardCore_entry_pm i j with h | h <;> rw [h] <;> norm_num
  · rw [Matrix.hadamardThreeIncidence_apply_one_eq_div hH.isHadamard]
    rcases hH.hadamardCore_entry_pm i j with h | h <;> rw [h] <;> norm_num
  · exact ⟨Matrix.hadamardThreeIncidence_last_zero ht H j,
      Matrix.hadamardThreeIncidence_last_one ht H j⟩

/-- Hadamard `3`-design `H_3(t)` parameter theorem and `1`-resolution (`Dec_other.tex:69-81`):
every normalized Hadamard matrix `H` of order `4 * t` (`1 ≤ t`) yields a `(4t, 8t - 2, 4t - 1, 2t,
2t - 1)`-block design `(Fin (4 * t), ↥(Matrix.hadamardThreeFinset H))` satisfying the strict design
inequalities and admitting the complement `1`-resolution `hH.hadamardThreeResolution ht` pairing
column `j` with column `j + (4 * t - 1)`. -/
theorem hadamardThree_params_and_oneResolution {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) :
    Fintype.card (Fin (4 * t)) = 4 * t ∧
      Fintype.card ↥(Matrix.hadamardThreeFinset H) = 8 * t - 2 ∧
      IsTactical (Fin (4 * t)) ↥(Matrix.hadamardThreeFinset H) (4 * t - 1) (2 * t) ∧
      IsBlockDesign (Fin (4 * t)) ↥(Matrix.hadamardThreeFinset H) (2 * t) (2 * t - 1) ∧
      (0 < 2 * t ∧ 2 * t < 4 * t ∧ 2 * t - 1 < 4 * t - 1 ∧ 4 * t - 1 < 8 * t - 2) ∧
      IsAlphaResolution (Fin (4 * t)) (hH.hadamardThreeResolution ht) 1 ∧
      (hH.hadamardThreeResolution ht).parts.card = 4 * t - 1 ∧
      (∀ j : Fin (4 * t - 1),
        (Matrix.hadamardThreeColEquiv t (0, j)).1 = j.1 ∧
        (Matrix.hadamardThreeColEquiv t (1, j)).1 = j.1 + (4 * t - 1) ∧
        Matrix.hadamardThreeBlock H 1 j = Finset.univ \ Matrix.hadamardThreeBlock H 0 j) := by
  refine ⟨Fintype.card_fin (4 * t), ?_, hH.isTactical_hadamardThreeFinset ht,
    hH.isBlockDesign_hadamardThreeFinset ht, ⟨by omega, by omega, by omega, by omega⟩,
    hH.isAlphaResolution_hadamardThreeResolution ht, hH.card_parts_hadamardThreeResolution ht,
    fun j ↦ ?_⟩
  · rw [Fintype.card_coe, hH.card_hadamardThreeFinset ht]
  · simp

/-- Corollary `\label{cor:H3_res}` (`Dec_other.tex:95-107`): the `1`-resolution scheme built from
`H_3(t)` (`1 ≤ t`) decomposes `blockDesignMech`, preserves unbiasedness and worst-case risk
`blockDesignRisk n (4 * t) (2 * t) ε`, has communication cost `1` bit, and achieves
`unbiasedOptimalPUT n (4 * t) ε` if and only if
`ε ≤ (1 / 2) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1))`, in which case
`kStar (4 * t) ε = 2 * t` and the communication cost matches Baranyai's optimal-SS resolution. -/
theorem hadamardThree_resolutionScheme {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard)
    {ε : ℝ} (hε : 0 < ε) :
    let L := ↥(Matrix.hadamardThreeFinset H)
    let R := hH.hadamardThreeResolution ht
    have : Nonempty L := ⟨⟨Matrix.hadamardThreeBlock H 0 ⟨0, by omega⟩,
      (Matrix.mem_hadamardThreeFinset_iff H).mpr ⟨0, ⟨0, by omega⟩, rfl⟩⟩⟩
    have : IsTactical (Fin (4 * t)) L (4 * t - 1) (2 * t) := hH.isTactical_hadamardThreeFinset ht
    have : IsPairwiseBalanced (Fin (4 * t)) L (2 * t - 1) :=
      (hH.isBlockDesign_hadamardThreeFinset ht).toIsPairwiseBalanced
    IsMechanismDecomposition (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
        (blockDesignMech (Fin (4 * t)) L (4 * t - 1) ε) ε ∧
      IsUnbiasedShared (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (4 * t) (2 * t) L R ε) ∧
      schemeLoss (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (4 * t) (2 * t) L R ε) = blockDesignRisk n (4 * t) (2 * t) ε ∧
      commCost (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε) = 1 ∧
      optThresh (4 * t) ((2 * t : ℕ) : ℤ) (((2 * t : ℕ) : ℤ) + 1) < (0 : EReal) ∧
      optThresh (4 * t) (((2 * t : ℕ) : ℤ) - 1) ((2 * t : ℕ) : ℤ) =
        ((((1 / 2 : ℝ) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1))) : ℝ) : EReal) ∧
      (schemeLoss (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
          (blockResEstimator n (4 * t) (2 * t) L R ε) = unbiasedOptimalPUT n (4 * t) ε ↔
        ε ≤ (1 / 2 : ℝ) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1))) ∧
      (ε ≤ (1 / 2 : ℝ) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1)) →
        kStar (4 * t) ε = 2 * t ∧
          commCost (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε) =
            Real.logb 2 (((4 * t : ℕ) : ℝ) / (Nat.gcd (4 * t) (kStar (4 * t) ε) : ℝ))) := by
  intro L R
  have : Nonempty L := ⟨⟨Matrix.hadamardThreeBlock H 0 ⟨0, by omega⟩,
    (Matrix.mem_hadamardThreeFinset_iff H).mpr ⟨0, ⟨0, by omega⟩, rfl⟩⟩⟩
  have : IsTactical (Fin (4 * t)) L (4 * t - 1) (2 * t) := hH.isTactical_hadamardThreeFinset ht
  have : IsPairwiseBalanced (Fin (4 * t)) L (2 * t - 1) :=
    (hH.isBlockDesign_hadamardThreeFinset ht).toIsPairwiseBalanced
  obtain ⟨hdec, hunb, hloss, hcomm, _⟩ :=
    oneResolution_scheme_properties (L := L) (k := 2 * t) (r := 4 * t - 1) (m := 2 * t - 1)
      hn (by omega) (by omega) (hH.isAlphaResolution_hadamardThreeResolution ht) hε
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have h2t1 : 2 * (t : ℝ) - 1 ≠ 0 := by linarith
  have h4t2 : 4 * (t : ℝ) - 2 ≠ 0 := by linarith
  have htwo : (((4 * t : ℕ) : ℝ) / ((2 * t : ℕ) : ℝ)) = 2 := by
    push_cast; field_simp [ht_pos.ne']; ring
  have hcomm_one : commCost (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε) = 1 :=
    by rw [hcomm, htwo, Real.logb_self_eq_one one_lt_two]
  have hlo_lt_zero : optThresh (4 * t) ((2 * t : ℕ) : ℤ) (((2 * t : ℕ) : ℤ) + 1) < (0 : EReal) := by
    rw [show ((2 * t : ℕ) : ℤ) + 1 = ((2 * t + 1 : ℕ) : ℤ) by push_cast; rfl,
      optThresh_eq_coe_real (v := 4 * t) (k₁ := 2 * t) (k₂ := 2 * t + 1) (by omega) rfl (by omega),
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    have hpos : 0 < (((4 * t : ℕ) : ℝ) - ((2 * t : ℕ) : ℝ)) *
        (((4 * t : ℕ) : ℝ) - ((2 * t + 1 : ℕ) : ℝ)) /
        (((2 * t : ℕ) : ℝ) * ((2 * t + 1 : ℕ) : ℝ)) := by
      push_cast; have : (0 : ℝ) < 4 * t - (2 * t + 1) := by linarith
      have : (0 : ℝ) < 4 * (t : ℝ) - 2 * t := by linarith
      positivity
    have hlt1 : (((4 * t : ℕ) : ℝ) - ((2 * t : ℕ) : ℝ)) *
        (((4 * t : ℕ) : ℝ) - ((2 * t + 1 : ℕ) : ℝ)) /
        (((2 * t : ℕ) : ℝ) * ((2 * t + 1 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; nlinarith
    linarith [Real.log_neg hpos hlt1]
  have hhi_eq : optThresh (4 * t) (((2 * t : ℕ) : ℤ) - 1) ((2 * t : ℕ) : ℤ) =
      ((((1 / 2 : ℝ) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1))) : ℝ) : EReal) := by
    rw [show ((2 * t : ℕ) : ℤ) - 1 = ((2 * t - 1 : ℕ) : ℤ) by omega,
      optThresh_eq_coe_real (v := 4 * t) (k₁ := 2 * t - 1) (k₂ := 2 * t)
        (by omega) (by omega) (by omega)]
    refine congrArg (fun x : ℝ ↦ (((1 / 2 : ℝ) * Real.log x : ℝ) : EReal)) ?_
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)]; push_cast
    rw [div_eq_div_iff (by positivity) h2t1]; ring
  have hfrac : (((4 * t : ℕ) : ℝ) + 2) / (((4 * t : ℕ) : ℝ) - 2) =
      ((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1) := by
    push_cast; rw [div_eq_div_iff h4t2 h2t1]; ring
  have hput_iff : schemeLoss (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (4 * t) (2 * t) L R ε) = unbiasedOptimalPUT n (4 * t) ε ↔
      ε ≤ (1 / 2 : ℝ) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1)) := by
    rw [hloss, ← noSharedSchemeLoss_blockDesign (L := L) (r := 4 * t - 1) (m := 2 * t - 1)
        hn (by omega : 0 < 2 * t) (by omega : 2 * t < 4 * t) hε,
      blockDesignScheme_achieves_unbiasedOptimalPUT_iff (m := 2 * t - 1)
        hn (by omega : 0 < 2 * t) (by omega : 2 * t < 4 * t) hε]
    have hm_iff := mem_optKSets_div_two_iff_of_even ⟨2 * t, by ring⟩ (by omega : 4 ≤ 4 * t) hε
    rw [show (4 * t) / 2 = 2 * t by omega] at hm_iff; rw [hm_iff, hfrac]
  refine ⟨hdec, hunb, hloss, hcomm_one, hlo_lt_zero, hhi_eq, hput_iff, fun hhi ↦ ?_⟩
  have hkstar := kStar_div_two_of_even ⟨2 * t, by ring⟩ (by omega : 4 ≤ 4 * t) hε (hfrac ▸ hhi)
  rw [show (4 * t) / 2 = 2 * t by omega] at hkstar
  exact ⟨hkstar, by rw [hcomm_one, hkstar, Nat.gcd_eq_right ⟨2, by ring⟩, htwo,
    Real.logb_self_eq_one one_lt_two]⟩

private lemma eight_mul_sub_two_lt_choose_four_mul {t : ℕ} (ht : 2 ≤ t) :
    8 * t - 2 < (4 * t).choose (2 * t) := by
  have hstep : ∀ k : ℕ, 2 ≤ k → 8 * k - 2 < Nat.centralBinom (2 * k) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm _ =>
      have h1 := Nat.succ_mul_centralBinom_succ (2 * m + 1)
      have h2 := Nat.centralBinom_strictMono (by omega : 2 * m < 2 * m + 1)
      have hmul : (2 * m + 2) * (2 * Nat.centralBinom (2 * m)) <
          (2 * m + 2) * Nat.centralBinom (2 * (m + 1)) := by
        have := Nat.centralBinom_pos (2 * m + 1)
        calc (2 * m + 2) * (2 * Nat.centralBinom (2 * m))
            < (2 * m + 2) * (2 * Nat.centralBinom (2 * m + 1)) := by gcongr
          _ < 2 * (2 * (2 * m + 1) + 1) * Nat.centralBinom (2 * m + 1) := by nlinarith
          _ = (2 * m + 2) * Nat.centralBinom (2 * (m + 1)) := by rw [← h1]; ring_nf
      have := Nat.lt_of_mul_lt_mul_left hmul; omega
  rw [show 4 * t = 2 * (2 * t) by ring, ← Nat.centralBinom_eq_two_mul_choose]; exact hstep t ht

/-- Strict communication improvement of `H_3(t)` over `(4t, 2t)`-SS (`Dec_other.tex:82`):
1. The `1`-resolution of `H_3(t)` achieves `1 < commCost (subsetSelectionMech (4 * t) (2 * t) ε)`
   for every `1 ≤ t` and `ε > 0`.
2. For `2 ≤ t`, even the uncoded `H_3(t)` block design has strictly fewer blocks (`8t - 2`) and
   strictly lower communication cost than uncoded `(4t, 2t)`-SS. -/
theorem hadamardThree_strict_ss_comm_improvement {t : ℕ} (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard)
    {ε : ℝ} (hε : 0 < ε) :
    let L := ↥(Matrix.hadamardThreeFinset H)
    let R := hH.hadamardThreeResolution ht
    commCost (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε) <
        commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ subsetSelectionMech (4 * t) (2 * t) ε) ∧
      (2 ≤ t →
        8 * t - 2 < (4 * t).choose (2 * t) ∧
        commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ blockDesignMech (Fin (4 * t)) L (4 * t - 1) ε) <
          commCost (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ subsetSelectionMech (4 * t) (2 * t) ε)) := by
  intro L R
  have : Nonempty L := ⟨⟨Matrix.hadamardThreeBlock H 0 ⟨0, by omega⟩,
    (Matrix.mem_hadamardThreeFinset_iff H).mpr ⟨0, ⟨0, by omega⟩, rfl⟩⟩⟩
  have : Nonempty (Fin (4 * t)) := ⟨⟨0, by omega⟩⟩
  have : IsTactical (Fin (4 * t)) L (4 * t - 1) (2 * t) := hH.isTactical_hadamardThreeFinset ht
  have hcomm_res : commCost (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε) = 1 :=
    by
      have h := commCost_blockResMech_fin_of_isAlphaResolution (k := 2 * t)
        (hH.isAlphaResolution_hadamardThreeResolution ht) hε.le
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
      have htwo : (((4 * t : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 * t : ℕ) : ℝ)) = 2 := by
        push_cast; field_simp [ht_pos.ne']; ring
      rwa [htwo, Real.logb_self_eq_one one_lt_two] at h
  have hcomm_ss := commCost_subsetSelection (v := 4 * t) (k := 2 * t) (by omega) (by omega) hε.le
  have hcho_ge : 6 ≤ (4 * t).choose (2 * t) := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · decide
    · have := eight_mul_sub_two_lt_choose_four_mul ht2; omega
  refine ⟨?_, fun ht2 ↦ ?_⟩
  · rw [hcomm_res, hcomm_ss, ← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_lt_logb one_lt_two zero_lt_two
      (by exact_mod_cast (by omega : 2 < (4 * t).choose (2 * t)))
  · have hlt := eight_mul_sub_two_lt_choose_four_mul ht2
    refine ⟨hlt, ?_⟩
    rw [commCost_blockDesignMech (r := 4 * t - 1) hε.le, hcomm_ss, Fintype.card_coe,
      hH.card_hadamardThreeFinset ht]
    exact Real.logb_lt_logb one_lt_two
      (by exact_mod_cast (by omega : 0 < 8 * t - 2)) (by exact_mod_cast hlt)

/-- Combined optimality, decomposition, and communication-cost specification for a `1`-resolution
of a Hadamard `3`-design `H_3(t)` (`Dec_other.tex:95-107`). -/
abbrev HadamardThreeSchemeSpec (n t : ℕ) (ht : 1 ≤ t)
    {H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ} (hH : H.IsNormalizedHadamard) (ε : ℝ) : Prop :=
  let L := ↥(Matrix.hadamardThreeFinset H); let R := hH.hadamardThreeResolution ht
  IsMechanismDecomposition (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
      (blockDesignMech (Fin (4 * t)) L (4 * t - 1) ε) ε ∧
    IsUnbiasedShared (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
      (blockResEstimator n (4 * t) (2 * t) L R ε) ∧
    schemeLoss (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
      (blockResEstimator n (4 * t) (2 * t) L R ε) = blockDesignRisk n (4 * t) (2 * t) ε ∧
    commCost (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε) = 1 ∧
    (schemeLoss (blockResPrior R) (blockResMech (Fin (4 * t)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (4 * t) (2 * t) L R ε) = unbiasedOptimalPUT n (4 * t) ε ↔
      ε ≤ (1 / 2 : ℝ) * Real.log (((2 * t : ℝ) + 1) / ((2 * t : ℝ) - 1)))

private lemma exists_hadamardThree_scheme_of_exists {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε)
    (hex : ∃ H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ, H.IsNormalizedHadamard) :
    ∃ (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (hH : H.IsNormalizedHadamard),
      HadamardThreeSchemeSpec n t ht hH ε := by
  obtain ⟨H, hH⟩ := hex
  obtain ⟨h1, h2, h3, h4, _, _, h7, _⟩ := hadamardThree_resolutionScheme hn ht hH hε
  exact ⟨H, hH, h1, h2, h3, h4, h7⟩

/-- **Sylvester infinite family** (`Dec_other.tex:78`): `1`-bit optimal `H_3(2^s)` scheme at
`v = 4 * 2 ^ s` (`0 < ε ≤ 1/2 * ln ((2 * 2^s + 1) / (2 * 2^s - 1))`). -/
theorem exists_hadamardThree_scheme_sylvester {n s : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Matrix (Fin (4 * 2 ^ s)) (Fin (4 * 2 ^ s)) ℤ) (hH : H.IsNormalizedHadamard),
      HadamardThreeSchemeSpec n (2 ^ s) Nat.one_le_two_pow hH ε :=
  exists_hadamardThree_scheme_of_exists hn Nat.one_le_two_pow hε
    (Matrix.exists_isNormalizedHadamard_two_pow s)

/-- **Paley Type I infinite family** (`Dec_other.tex:78`): `1`-bit `H_3(t)` scheme whenever
`1 ≤ t` and `4 * t - 1` is a prime power. -/
theorem exists_hadamardThree_scheme_paley {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    (hq : IsPrimePow (4 * t - 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (hH : H.IsNormalizedHadamard),
      HadamardThreeSchemeSpec n t ht hH ε :=
  exists_hadamardThree_scheme_of_exists hn ht hε
    (Matrix.exists_isNormalizedHadamard_paley_order ht hq)

/-- **Conditional Hadamard conjecture scheme at `t`** (`Dec_other.tex:67`): assuming
`Matrix.HadamardConjectureAt t` and `1 ≤ t`, gives a `1`-bit `H_3(t)` scheme at `v = 4 * t`. -/
theorem exists_hadamardThree_scheme_of_hadamardConjectureAt {n t : ℕ}
    (hHC : Matrix.HadamardConjectureAt t) (hn : 0 < n) (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (hH : H.IsNormalizedHadamard),
      HadamardThreeSchemeSpec n t ht hH ε := by
  obtain ⟨H₀, hH₀⟩ := hHC ht
  exact exists_hadamardThree_scheme_of_exists hn ht hε
    ⟨Matrix.normalizeHadamard (by omega : 0 < 4 * t) H₀,
      hH₀.isNormalizedHadamard_normalizeHadamard (by omega)⟩

/-- **Conditional global Hadamard conjecture scheme** (`Dec_other.tex:67`): assuming
`Matrix.HadamardConjecture`, a `1`-bit `H_3(t)` resolution scheme exists for every `1 ≤ t`. -/
theorem exists_hadamardThree_scheme_of_hadamardConjecture
    (hHC : Matrix.HadamardConjecture) {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ) (hH : H.IsNormalizedHadamard),
      HadamardThreeSchemeSpec n t ht hH ε :=
  exists_hadamardThree_scheme_of_hadamardConjectureAt (hHC t) hn ht hε

end HadamardThreeDesignScheme

/-! ### Final Remark (`Dec_other.tex:110-116`): Hermitian Unitals and Round-Robin Tournaments -/

section FinalRemark

private noncomputable def finIsoOfSteinerTwoDesign {P L : Type*} [Fintype P] [Fintype L]
    [Membership P L] [∀ (p : P) (l : L), Decidable (p ∈ l)] {v k : ℕ} (hk : 2 ≤ k)
    [IsBlockDesign P L k 1] (e : P ≃ Fin v) : Iso P L (Fin v)
      ↥(Finset.univ.image fun l : L ↦ Finset.univ.filter fun x : Fin v ↦ e.symm x ∈ l) := by
  let f : L → Finset (Fin v) := fun l ↦ Finset.univ.filter fun x : Fin v ↦ e.symm x ∈ l
  have hinj : Function.Injective f := by
    intro l₁ l₂ h
    have hcard₁ : Fintype.card {p : P // p ∈ l₁} = k := by
      rw [← Nat.card_eq_fintype_card, ← pointCount]; exact IsLineRegular.pointCount_eq (P := P) l₁
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {p : P // p ∈ l₁})
    have ha₂ : a.1 ∈ l₂ := by simpa [f] using (Finset.ext_iff.mp h (e a.1)).mp (by simp [f, a.2])
    have hb₂ : b.1 ∈ l₂ := by simpa [f] using (Finset.ext_iff.mp h (e b.1)).mp (by simp [f, b.2])
    have hpair : pairLineCount L a.1 b.1 = 1 :=
      IsPairwiseBalanced.pairLineCount_eq (m := 1) (fun heq ↦ hab (Subtype.ext heq))
    rw [pairLineCount_def, Nat.card_eq_one_iff_exists] at hpair
    obtain ⟨_, huniq⟩ := hpair
    exact congrArg Subtype.val ((huniq ⟨l₁, a.2, b.2⟩).trans (huniq ⟨l₂, ha₂, hb₂⟩).symm)
  let lineEq : L ≃ ↥(Finset.univ.image f) :=
    { toFun := fun l ↦ ⟨f l, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
      invFun := fun b ↦ (Finset.mem_image.mp b.2).choose
      left_inv := fun l ↦ hinj (Finset.mem_image.mp (Finset.mem_image_of_mem f
        (Finset.mem_univ l))).choose_spec.2
      right_inv := fun b ↦ Subtype.ext (Finset.mem_image.mp b.2).choose_spec.2 }
  exact ⟨e, lineEq, fun {p l} ↦ by change e p ∈ (lineEq l).1 ↔ p ∈ l; simp [lineEq, f]⟩

private lemma hermitianUnital_factor {q : ℕ} (hq : 2 ≤ q) :
    q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) ∧
      ((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 - (q : ℝ) + 1 ∧
      q ^ 2 * (q ^ 3 + 1) / (q + 1) = q ^ 2 * (q ^ 2 - q + 1) := by
  have hle : q ≤ q ^ 2 := by nlinarith
  have hfac : q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) := by zify [hle]; ring
  have hdiv : q ^ 2 * (q ^ 3 + 1) / (q + 1) = q ^ 2 * (q ^ 2 - q + 1) := by
    rw [show q ^ 2 * (q ^ 3 + 1) = q ^ 2 * (q ^ 2 - q + 1) * (q + 1) by rw [hfac]; ring,
      Nat.mul_div_cancel _ (by omega)]
  exact ⟨hfac, by push_cast; field_simp [show ((q + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring, hdiv⟩

/-- **Hermitian unital resolution scheme** (Remark 4a, `Dec_other.tex:112-113`): for any prime power
`q`, `0 < n`, `0 < ε`, there exists a resolvable `(q^3 + 1, q^2 * (q^3 + 1)/(q + 1), q^2, q + 1,
1)`-block design on `Fin (q ^ 3 + 1)` whose `1`-resolution yields a valid decomposition achieving
risk `blockDesignRisk n (q ^ 3 + 1) (q + 1) ε`, communication cost
`Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) = Real.logb 2 (q^2 - q + 1)` bits,
and exact unbiased minimax optimality iff
`optThresh (q ^ 3 + 1) (q + 1) (q + 2) ≤ (ε : EReal) ≤ optThresh (q ^ 3 + 1) q (q + 1)`. -/
theorem exists_hermitianUnital_resolutionScheme_of_isPrimePow {n q : ℕ} (hq : IsPrimePow q)
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Type) (_ : Membership (Fin (q ^ 3 + 1)) L) (_ : Fintype L) (_ : DecidableEq L)
      (_ : Nonempty L) (_ : IsTactical (Fin (q ^ 3 + 1)) L (q ^ 2) (q + 1))
      (_ : IsPairwiseBalanced (Fin (q ^ 3 + 1)) L 1)
      (R : Finpartition (Finset.univ : Finset L)),
      Fintype.card L = q ^ 2 * (q ^ 3 + 1) / (q + 1) ∧
      IsAlphaResolution (Fin (q ^ 3 + 1)) R 1 ∧
      IsMechanismDecomposition (blockResPrior R)
        (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε)
        (blockDesignMech (Fin (q ^ 3 + 1)) L (q ^ 2) ε) ε ∧
      IsUnbiasedShared (blockResPrior R) (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (q ^ 3 + 1) (q + 1) L R ε) ∧
      schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε)
        (blockResEstimator n (q ^ 3 + 1) (q + 1) L R ε) =
          blockDesignRisk n (q ^ 3 + 1) (q + 1) ε ∧
      commCost (blockResPrior R) (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε) =
        Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) ∧
      commCost (blockResPrior R) (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε) =
        Real.logb 2 ((q : ℝ) ^ 2 - (q : ℝ) + 1) ∧
      (schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε)
          (blockResEstimator n (q ^ 3 + 1) (q + 1) L R ε) =
            unbiasedOptimalPUT n (q ^ 3 + 1) ε ↔
        optThresh (q ^ 3 + 1) ((q + 1 : ℕ) : ℤ) (((q + 1 : ℕ) : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh (q ^ 3 + 1) (((q + 1 : ℕ) : ℤ) - 1) ((q + 1 : ℕ) : ℤ)) ∧
      (optThresh (q ^ 3 + 1) ((q + 1 : ℕ) : ℤ) (((q + 1 : ℕ) : ℤ) + 1) < (ε : EReal) ∧
          (ε : EReal) ≤ optThresh (q ^ 3 + 1) (((q + 1 : ℕ) : ℤ) - 1) ((q + 1 : ℕ) : ℤ) →
        kStar (q ^ 3 + 1) ε = q + 1) := by
  classical
  have hq2 : 2 ≤ q := hq.two_le; have hcube := le_cube_of_two_le hq2
  obtain ⟨P, L₀, _, _, _, _, hbd₀, htac₀, hres₀, hcardP₀, hcardL₀⟩ :=
    exists_resolvable_hermitianUnital_of_isPrimePow hq
  have hP_card : Fintype.card P = q ^ 3 + 1 := by rwa [← Nat.card_eq_fintype_card]
  let eP : P ≃ Fin (q ^ 3 + 1) :=
    Fintype.equivOfCardEq (hP_card.trans (Fintype.card_fin (q ^ 3 + 1)).symm)
  let B := Finset.univ.image fun l : L₀ ↦ Finset.univ.filter fun x : Fin (q ^ 3 + 1) ↦ eP.symm x ∈ l
  let iso : Iso P L₀ (Fin (q ^ 3 + 1)) ↥B := finIsoOfSteinerTwoDesign (by omega : 2 ≤ q + 1) eP
  have htac : IsTactical (Fin (q ^ 3 + 1)) ↥B (q ^ 2) (q + 1) := (iso.isTactical_iff).mp htac₀
  have hpb : IsPairwiseBalanced (Fin (q ^ 3 + 1)) ↥B 1 :=
    ((iso.isBlockDesign_iff).mp hbd₀).toIsPairwiseBalanced
  obtain ⟨hfac, hr_real, hdiv_nat⟩ := hermitianUnital_factor hq2
  have hcardB : Fintype.card ↥B = q ^ 2 * (q ^ 3 + 1) / (q + 1) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr iso.lineEquiv, hcardL₀, hdiv_nat]
  have hne : Nonempty ↥B := Fintype.card_pos_iff.mp <| by
    rw [hcardB, hdiv_nat]; have : q ≤ q ^ 2 := by nlinarith
    exact Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  obtain ⟨R₀, hR₀⟩ := (isAlphaResolvable_iff P L₀ 1).mp ((isResolvable_iff P L₀).mp hres₀)
  let R : Finpartition (Finset.univ : Finset ↥B) := iso.mapFinpartition R₀
  have hR : IsAlphaResolution (Fin (q ^ 3 + 1)) R 1 := (iso.isAlphaResolution_iff R₀ 1).mp hR₀
  have hk_lt : q + 1 < q ^ 3 + 1 := by omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := oneResolution_scheme_properties (L := ↥B) (k := q + 1)
    (r := q ^ 2) (m := 1) hn (by omega) hk_lt hR hε
  refine ⟨↥B, inferInstance, inferInstance, inferInstance, hne, htac, hpb, R, hcardB, hR,
    h1, h2, h3, h4, h4.trans (by rw [hr_real]), h5, fun ⟨hlt, hle⟩ ↦ ?_⟩
  have hcop : Nat.Coprime (q ^ 3 + 1) (q + 1 - 1) := by
    rw [Nat.add_sub_cancel, show q ^ 3 + 1 = 1 + q * q ^ 2 by ring]
    exact (Nat.coprime_add_mul_left_left 1 q (q ^ 2)).mpr (Nat.coprime_one_left q)
  exact kStar_eq_of_strict_lower_thresh (by omega) (by omega) hk_lt hε
    ⟨q ^ 2 - q + 1, hfac⟩ hcop hlt hle

/-- Exact real-number formulas for the Hermitian unital optimality thresholds for `q ≥ 2`. -/
lemma hermitianUnital_optThresh_eq_coe {q : ℕ} (hq : 2 ≤ q) :
    optThresh (q ^ 3 + 1) ((q + 1 : ℕ) : ℤ) (((q + 1 : ℕ) : ℤ) + 1) =
        ((((1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
          (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
          (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ)))) : ℝ) : EReal) ∧
      optThresh (q ^ 3 + 1) (((q + 1 : ℕ) : ℤ) - 1) ((q + 1 : ℕ) : ℤ) =
        ((((1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - (q : ℝ)) *
          (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) /
          ((q : ℝ) * ((q + 1 : ℕ) : ℝ)))) : ℝ) : EReal) := by
  have hcube := le_cube_of_two_le hq
  refine ⟨?_, ?_⟩
  · rw [show ((q + 1 : ℕ) : ℤ) + 1 = ((q + 2 : ℕ) : ℤ) by push_cast; rfl,
      optThresh_eq_coe_real (v := q ^ 3 + 1) (k₁ := q + 1) (k₂ := q + 2) (by omega) rfl (by omega)]
  · rw [show ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) by omega,
      optThresh_eq_coe_real (v := q ^ 3 + 1) (k₁ := q) (k₂ := q + 1) (by omega) rfl (by omega)]

/-- Repaired Hermitian unital communication-cost asymptotic (Remark 4a, `Dec_other.tex:113`):
with $v = q^3 + 1$ and $k = q + 1$, $C(P_U, Q) - \frac{2}{3}\log_2(q^3 + 1) \to 0$ and
$C(P_U, Q) / \log_2(q^3 + 1) \to \frac{2}{3}$ as $q \to \infty$ (correcting $\frac{1}{3}\log v$). -/
theorem hermitianUnital_commCost_sub_two_thirds_tendsto :
    Tendsto (fun q : ℕ ↦
      Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) -
        (2 / 3 : ℝ) * Real.logb 2 ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun q : ℕ ↦
      Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) /
        Real.logb 2 ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds (2 / 3 : ℝ)) := by
  let r₁ : ℕ → ℝ := fun q ↦ 1 - (q : ℝ)⁻¹ + ((q : ℝ)⁻¹) ^ 2
  let r₂ : ℕ → ℝ := fun q ↦ 1 + ((q : ℝ)⁻¹) ^ 3
  have hr₁ : Tendsto r₁ atTop (nhds 1) := by
    simpa [r₁] using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_nat_zero).add
      (tendsto_inv_pow_zero (by decide))
  have hr₂ : Tendsto r₂ atTop (nhds 1) := tendsto_one_add_inv_pow (by decide)
  have hlog : Tendsto (fun q : ℕ ↦
      Real.log (r₁ q) / Real.log 2 - (2 / 3 : ℝ) * (Real.log (r₂ q) / Real.log 2))
      atTop (nhds 0) := by
    simpa using ((hr₁.log one_ne_zero).div_const (Real.log 2)).sub
      ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul ((hr₂.log one_ne_zero).div_const (Real.log 2)))
  have hsub : Tendsto (fun q : ℕ ↦
      Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) -
        (2 / 3 : ℝ) * Real.logb 2 ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [(hermitianUnital_factor hq).2.1]
    have hf1 : (q : ℝ) ^ 2 - (q : ℝ) + 1 = (q : ℝ) ^ 2 * r₁ q := by
      dsimp only [r₁]; field_simp [hq_pos.ne']
    have hf2 : ((q ^ 3 + 1 : ℕ) : ℝ) = (q : ℝ) ^ 3 * r₂ q := by
      dsimp only [r₂]; push_cast; field_simp [hq_pos.ne']
    have hr₁_pos : 0 < r₁ q := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith [hf1, pow_pos hq_pos 2]
    have hr₂_pos : 0 < r₂ q := by dsimp only [r₂]; positivity
    rw [hf1, hf2, Real.logb, Real.logb, Real.log_mul (pow_pos hq_pos 2).ne' hr₁_pos.ne',
      Real.log_mul (pow_pos hq_pos 3).ne' hr₂_pos.ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  have hden : Tendsto (fun q : ℕ ↦ Real.logb 2 ((q ^ 3 + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa [Real.logb, div_eq_mul_inv] using
      Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two)) tendsto_log_cube_add_one_atTop
  exact ⟨hsub, tendsto_div_of_sub_tendsto hsub hden⟩

private lemma hermitianUnital_thresh_asymp {s : ℝ} (hs : |s| ≤ 1) :
    Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * Real.log ((((q : ℝ) ^ 3 - (q : ℝ)) *
        ((q : ℝ) ^ 3 - (q : ℝ) - s)) / (((q : ℝ) + 1) * ((q : ℝ) + 1 + s))) -
        (2 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun q : ℕ ↦ ((1 / 2 : ℝ) * Real.log ((((q : ℝ) ^ 3 - (q : ℝ)) *
        ((q : ℝ) ^ 3 - (q : ℝ) - s)) / (((q : ℝ) + 1) * ((q : ℝ) + 1 + s)))) /
        Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds (2 / 3 : ℝ)) := by
  let r₁ : ℕ → ℝ := fun q ↦
    ((1 - ((q : ℝ)⁻¹) ^ 2) * (1 - ((q : ℝ)⁻¹) ^ 2 - s * ((q : ℝ)⁻¹) ^ 3)) /
      ((1 + (q : ℝ)⁻¹) * (1 + (1 + s) * (q : ℝ)⁻¹))
  have hr₁ : Tendsto r₁ atTop (nhds 1) := by
    have ha := tendsto_one_sub_inv_pow (by decide : 0 < 2)
    have hb : Tendsto (fun q : ℕ ↦ 1 - ((q : ℝ)⁻¹) ^ 2 - s * ((q : ℝ)⁻¹) ^ 3) atTop (nhds 1) := by
      simpa using ha.sub ((tendsto_inv_pow_zero (by decide : 0 < 3)).const_mul s)
    have hc : Tendsto (fun q : ℕ ↦ 1 + (q : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_nat_zero
    have hd : Tendsto (fun q : ℕ ↦ 1 + (1 + s) * (q : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_nat_zero.const_mul (1 + s))
    simpa [r₁, Pi.div_def] using (ha.mul hb).div (hc.mul hd) (by norm_num)
  refine tendsto_half_log_sub_two_thirds_cube hr₁ ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hinv_le : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr; exact_mod_cast hq
  have hinv_nn : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hq_pos.le
  have hsq : ((q : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by nlinarith
  have hcb : ((q : ℝ)⁻¹) ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ hinv_nn hinv_le 3; norm_num at this ⊢; exact this
  have hcb_nn : 0 ≤ ((q : ℝ)⁻¹) ^ 3 := pow_nonneg hinv_nn 3
  have ⟨hs1, hs2⟩ := abs_le.mp hs
  have hnum2 : 0 < 1 - ((q : ℝ)⁻¹) ^ 2 - s * ((q : ℝ)⁻¹) ^ 3 := by nlinarith
  have hden2 : 0 < 1 + (1 + s) * (q : ℝ)⁻¹ := by nlinarith
  refine ⟨by dsimp only [r₁]; exact div_pos (mul_pos (by linarith) hnum2) (by positivity), ?_⟩
  dsimp only [r₁]; field_simp [hq_pos.ne']; ring

/-- Repaired Hermitian unital lower threshold asymptotic (Remark 4a, `Dec_other.tex:113`):
$E(q + 1, q + 2; q^3 + 1) - \frac{2}{3}\ln(q^3 + 1) \to 0$ and
$E(q + 1, q + 2; q^3 + 1) / \ln(q^3 + 1) \to \frac{2}{3}$ as $q \to \infty$ (correcting
$\frac{1}{3}\ln v$). -/
theorem hermitianUnital_optThresh_lower_sub_two_thirds_tendsto :
    Tendsto (fun q : ℕ ↦
      (1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ))) -
      (2 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun q : ℕ ↦
      ((1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ)))) /
      Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds (2 / 3 : ℝ)) := by
  have heq : ∀ q : ℕ, (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ)) =
      ((q : ℝ) ^ 3 - (q : ℝ)) * ((q : ℝ) ^ 3 - (q : ℝ) - 1) /
        (((q : ℝ) + 1) * ((q : ℝ) + 1 + 1)) := fun q ↦ by push_cast; ring
  simpa only [heq] using hermitianUnital_thresh_asymp (s := 1) (by norm_num)

/-- Repaired Hermitian unital upper threshold asymptotic (Remark 4a, `Dec_other.tex:113`):
$E(q, q + 1; q^3 + 1) - \frac{2}{3}\ln(q^3 + 1) \to 0$ and
$E(q, q + 1; q^3 + 1) / \ln(q^3 + 1) \to \frac{2}{3}$ as $q \to \infty$ (correcting
$\frac{1}{3}\ln v$). -/
theorem hermitianUnital_optThresh_upper_sub_two_thirds_tendsto :
    Tendsto (fun q : ℕ ↦
      (1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - (q : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) /
        ((q : ℝ) * ((q + 1 : ℕ) : ℝ))) -
      (2 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun q : ℕ ↦
      ((1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - (q : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) /
        ((q : ℝ) * ((q + 1 : ℕ) : ℝ)))) /
      Real.log ((q ^ 3 + 1 : ℕ) : ℝ)) atTop (nhds (2 / 3 : ℝ)) := by
  have heq : ∀ q : ℕ, (((q ^ 3 + 1 : ℕ) : ℝ) - (q : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) / ((q : ℝ) * ((q + 1 : ℕ) : ℝ)) =
      ((q : ℝ) ^ 3 - (q : ℝ)) * ((q : ℝ) ^ 3 - (q : ℝ) - (-1)) /
        (((q : ℝ) + 1) * ((q : ℝ) + 1 + (-1))) := fun q ↦ by push_cast; ring
  simpa only [heq] using hermitianUnital_thresh_asymp (s := -1) (by norm_num)

/-- Refutation of the literal $\frac{1}{3} \log_2 v$ communication-cost claim in Remark 4
(`Dec_other.tex:113`): for every `q ≥ 2`, $\frac{1}{3}\log_2(q^3 + 1) < \log_2((q^3 + 1)/(q + 1))$.
-/
theorem hermitianUnital_one_third_logb_lt {q : ℕ} (hq : 2 ≤ q) :
    (1 / 3 : ℝ) * Real.logb 2 ((q ^ 3 + 1 : ℕ) : ℝ) <
      Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) := by
  rw [(hermitianUnital_factor hq).2.1, Real.logb, Real.logb, mul_div_assoc',
    div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  have hpow_lt : ((q ^ 3 + 1 : ℕ) : ℝ) < ((q : ℝ) ^ 2 - (q : ℝ) + 1) ^ 3 := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : ((q ^ 3 + 1 : ℕ) : ℝ) < ((q : ℝ) + 1) ^ 3 := by push_cast; nlinarith
    exact h1.trans_le (pow_le_pow_left₀ (by positivity) (by nlinarith) 3)
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < ((q ^ 3 + 1 : ℕ) : ℝ)) hpow_lt
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma not_tendsto_div_one_third_of_two_thirds {f g : ℕ → ℝ}
    (hlim : Tendsto (fun q ↦ f q / g q) atTop (nhds (2 / 3 : ℝ))) :
    ¬ Tendsto (fun q ↦ f q / ((1 / 3 : ℝ) * g q)) atTop (nhds 1) := by
  intro h
  have hdiv := hlim.div_const (1 / 3 : ℝ)
  rw [show (2 / 3 : ℝ) / (1 / 3 : ℝ) = 2 by norm_num] at hdiv
  have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique h (hdiv.congr fun _ ↦ by ring)
  norm_num at h12

/-- Negation of the literal asymptotic equivalence $C(P_U, Q) \sim \frac{1}{3}\log_2 v$ from
Remark 4 (`Dec_other.tex:113`). -/
theorem hermitianUnital_not_tendsto_commCost_div_one_third :
    ¬ Tendsto (fun q : ℕ ↦
      Real.logb 2 (((q ^ 3 + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) /
        ((1 / 3 : ℝ) * Real.logb 2 ((q ^ 3 + 1 : ℕ) : ℝ))) atTop (nhds 1) :=
  not_tendsto_div_one_third_of_two_thirds hermitianUnital_commCost_sub_two_thirds_tendsto.2

/-- Refutation of the literal $\varepsilon \approx \frac{1}{3}\ln v$ claim in Remark 4
(`Dec_other.tex:113`): for every `q ≥ 3`, $\frac{1}{3}\ln(q^3 + 1) < E(q + 1, q + 2; q^3 + 1)$, so
$\varepsilon = \frac{1}{3}\ln v$ lies strictly below the optimal PUT interval. -/
theorem hermitianUnital_one_third_log_lt_lowerThresh {q : ℕ} (hq : 3 ≤ q) :
    (1 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ) <
      (1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ))) := by
  have hpow : (((q ^ 3 + 1 : ℕ) : ℝ)) ^ 2 <
      ((((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ))) ^ 3 := by
    rw [div_pow, lt_div_iff₀ (pow_pos (by positivity) 3)]; push_cast
    rcases eq_or_lt_of_le hq with rfl | hq4
    · norm_num
    · have hq4_r : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      have hsq : (16 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hn1 : (2 : ℝ) / 3 * (q : ℝ) ^ 3 < (q : ℝ) ^ 3 + 1 - ((q : ℝ) + 1) := by nlinarith
      have hn2 : (2 : ℝ) / 3 * (q : ℝ) ^ 3 < (q : ℝ) ^ 3 + 1 - ((q : ℝ) + 2) := by nlinarith
      have hprod := pow_le_pow_left₀ (by positivity)
        (mul_le_mul hn1.le hn2.le (by positivity) (by linarith)) 3
      have hl1 : (q : ℝ) ^ 3 + 1 ≤ 2 * (q : ℝ) ^ 3 := by nlinarith
      have hl2 : ((q : ℝ) + 1) * ((q : ℝ) + 2) ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
      have hlhs := mul_le_mul (pow_le_pow_left₀ (by positivity) hl1 2)
        (pow_le_pow_left₀ (by positivity) hl2 3) (by positivity) (by positivity)
      have hgap : (2 * (q : ℝ) ^ 3) ^ 2 * (2 * (q : ℝ) ^ 2) ^ 3 <
          ((2 / 3 : ℝ) * (q : ℝ) ^ 3 * ((2 / 3 : ℝ) * (q : ℝ) ^ 3)) ^ 3 := by
        rw [show (2 * (q : ℝ) ^ 3) ^ 2 * (2 * (q : ℝ) ^ 2) ^ 3 = 32 * (q : ℝ) ^ 12 by ring,
          show ((2 / 3 : ℝ) * (q : ℝ) ^ 3 * ((2 / 3 : ℝ) * (q : ℝ) ^ 3)) ^ 3 =
            (64 / 729 : ℝ) * (q : ℝ) ^ 18 by ring]
        have : 365 < (q : ℝ) ^ 6 := by
          have := pow_le_pow_left₀ (by norm_num) hq4_r 6
          linarith [show (4 : ℝ) ^ 6 = 4096 by norm_num]
        have : (0 : ℝ) < (q : ℝ) ^ 12 := pow_pos (by linarith) 12
        nlinarith [show (q : ℝ) ^ 18 = (q : ℝ) ^ 12 * (q : ℝ) ^ 6 by ring]
      linarith
  have hlog := Real.log_lt_log (pow_pos (by positivity : (0 : ℝ) < ((q ^ 3 + 1 : ℕ) : ℝ)) 2) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog; linarith

/-- For every prime power `q ≥ 3` (including `q = 3`, `v = 28`), setting
`ε = (1 / 3) * Real.log (q ^ 3 + 1)` violates the Hermitian unital optimality condition:
`q + 1 ∉ optKSets (q ^ 3 + 1) ε`, so the Hermitian unital scheme strictly fails to achieve
`unbiasedOptimalPUT`. -/
theorem hermitianUnital_one_third_log_not_optimal {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) :
    let ε : ℝ := (1 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ)
    0 < ε ∧ (q + 1) ∉ optKSets (q ^ 3 + 1) ε ∧
      (∀ (n : ℕ) (L : Type) [Fintype L] [DecidableEq L] [Membership (Fin (q ^ 3 + 1)) L]
        [Nonempty L] [IsTactical (Fin (q ^ 3 + 1)) L (q ^ 2) (q + 1)]
        [IsPairwiseBalanced (Fin (q ^ 3 + 1)) L 1]
        (R : Finpartition (Finset.univ : Finset L)),
        0 < n → IsAlphaResolution (Fin (q ^ 3 + 1)) R 1 →
        unbiasedOptimalPUT n (q ^ 3 + 1) ε <
          schemeLoss (blockResPrior R) (blockResMech (Fin (q ^ 3 + 1)) L R (fun _ ↦ 1) ε)
            (blockResEstimator n (q ^ 3 + 1) (q + 1) L R ε)) := by
  intro ε
  have hcube := le_cube_of_two_le hq.two_le
  have hε : 0 < ε :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < q ^ 3 + 1)))
  have hlt := hermitianUnital_one_third_log_lt_lowerThresh hq3
  have hnot : (q + 1) ∉ optKSets (q ^ 3 + 1) ε := by
    intro hmem
    have hlo := (mem_optKSets_iff.mp hmem).2.1
    rw [(hermitianUnital_optThresh_eq_coe hq.two_le).1, EReal.coe_le_coe_iff] at hlo
    dsimp only [ε] at hlo; linarith
  refine ⟨hε, hnot, fun n L _ _ _ _ _ _ R hn hR ↦ ?_⟩
  rw [schemeLoss_blockResMech (r := q ^ 2) (k := q + 1) (m := 1)
      hn (by omega) (by omega) (fun _ hC ↦ hR.isResolutionClass hC) hε,
    unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn (by omega : 2 ≤ q ^ 3 + 1) hε]
  refine lt_of_le_of_ne (blockDesignRisk_kStar_le hn (by omega : 2 ≤ q ^ 3 + 1) hε
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ : q + 1 ∈ Finset.Ico 1 (q ^ 3 + 1)))
    fun heq ↦ hnot ?_
  have hmin : blockDesignRisk n (q ^ 3 + 1) (q + 1) ε = unbiasedOptimalPUT n (q ^ 3 + 1) ε := by
    rw [unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn (by omega : 2 ≤ q ^ 3 + 1) hε, heq]
  rwa [← noSharedSchemeLoss_blockDesign (L := L) (r := q ^ 2) (m := 1) hn (by omega) (by omega) hε,
    blockDesignScheme_achieves_unbiasedOptimalPUT_iff (m := 1) hn (by omega) (by omega) hε] at hmin

/-- Negation of the literal asymptotic equivalence $\epsilon_{\mathrm{opt}} \sim \frac{1}{3}\ln v$
from Remark 4 (`Dec_other.tex:113`) for both threshold endpoints. -/
theorem hermitianUnital_not_tendsto_thresh_div_one_third :
    ¬ Tendsto (fun q : ℕ ↦
      ((1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 2 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ)))) /
      ((1 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ))) atTop (nhds 1) ∧
    ¬ Tendsto (fun q : ℕ ↦
      ((1 / 2 : ℝ) * Real.log ((((q ^ 3 + 1 : ℕ) : ℝ) - (q : ℝ)) *
        (((q ^ 3 + 1 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) /
        ((q : ℝ) * ((q + 1 : ℕ) : ℝ)))) /
      ((1 / 3 : ℝ) * Real.log ((q ^ 3 + 1 : ℕ) : ℝ))) atTop (nhds 1) :=
  ⟨not_tendsto_div_one_third_of_two_thirds
      hermitianUnital_optThresh_lower_sub_two_thirds_tendsto.2,
    not_tendsto_div_one_third_of_two_thirds
      hermitianUnital_optThresh_upper_sub_two_thirds_tendsto.2⟩

section RoundRobinScheme
open scoped Configuration

/-- **Round-robin resolution scheme** (Remark 4b, `Dec_other.tex:114-115`): for any even `v ≥ 4`,
`λ ≥ 1`, `n ≥ 1`, `ε > 0`, the replicated-pair design
`L := Fin lam × ↥((Finset.univ : Finset (Fin v)).powersetCard 2)` with parameters
`(v, λv(v - 1)/2, λ(v - 1), 2, λ)` and `roundRobinResolution` yields a valid decomposition
achieving risk `blockDesignRisk n v 2 ε`, communication cost
`Real.logb 2 ((v : ℝ) / 2) = Real.logb 2 v - 1` bits, and exact unbiased minimax optimality iff
`optThresh v 2 3 ≤ (ε : EReal) ≤ optThresh v 1 2` (with `kStar v ε = 2` on the interior/upper
sub-interval). -/
theorem roundRobin_resolutionScheme {n v lam : ℕ} (hn : 0 < n) (heven : Even v) (hv : 4 ≤ v)
    (hlam : 1 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    let L := Fin lam × ↥((Finset.univ : Finset (Fin v)).powersetCard 2)
    have hv_card : Fintype.card (Fin v) = v := Fintype.card_fin v
    have heven' : Even (Fintype.card (Fin v)) := by rwa [hv_card]
    let R := roundRobinResolution (V := Fin v) heven' (by omega) lam
    have : IsTactical (Fin v) L (lam * (v - 1)) 2 := by
      simpa only [hv_card] using isTactical_replicatedPair (Fin v) lam
    have : IsBlockDesign (Fin v) L 2 lam := isBlockDesign_replicatedPair (Fin v) lam
    have : Nonempty L := ⟨(⟨0, hlam⟩, ⟨{⟨0, by omega⟩, ⟨1, by omega⟩},
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair (mt (congrArg Fin.val) (by simp))⟩⟩)⟩
    Fintype.card L = lam * v * (v - 1) / 2 ∧
      (0 < 2 ∧ 2 < v ∧ 1 ≤ lam ∧ lam < lam * (v - 1) ∧ lam * (v - 1) < Fintype.card L) ∧
      IsAlphaResolution (Fin v) R 1 ∧
      IsMechanismDecomposition (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε)
        (blockDesignMech (Fin v) L (lam * (v - 1)) ε) ε ∧
      IsUnbiasedShared (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε)
        (blockResEstimator n v 2 L R ε) ∧
      schemeLoss (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε)
        (blockResEstimator n v 2 L R ε) = blockDesignRisk n v 2 ε ∧
      commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε) =
        Real.logb 2 ((v : ℝ) / 2) ∧
      commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε) =
        Real.logb 2 (v : ℝ) - 1 ∧
      (schemeLoss (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε)
          (blockResEstimator n v 2 L R ε) = unbiasedOptimalPUT n v ε ↔
        optThresh v 2 3 ≤ (ε : EReal) ∧ (ε : EReal) ≤ optThresh v 1 2) ∧
      (optThresh v 2 3 < (ε : EReal) ∧ (ε : EReal) ≤ optThresh v 1 2 → kStar v ε = 2) := by
  intro L hv_card heven' R
  have htac : IsTactical (Fin v) L (lam * (v - 1)) 2 := by
    simpa only [hv_card] using isTactical_replicatedPair (Fin v) lam
  have hpb : IsPairwiseBalanced (Fin v) L lam :=
    (isBlockDesign_replicatedPair (Fin v) lam).toIsPairwiseBalanced
  have hne : Nonempty L := ⟨(⟨0, hlam⟩, ⟨{⟨0, by omega⟩, ⟨1, by omega⟩},
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair (mt (congrArg Fin.val) (by simp))⟩⟩)⟩
  have hcardL : Fintype.card L = lam * v * (v - 1) / 2 := by
    simpa only [hv_card] using card_replicatedPair (Fin v) lam
  have hineq := roundRobin_strict_ineq (V := Fin v) (by rw [Fintype.card_fin]; exact hv) hlam
  rw [hv_card] at hineq
  have hR := isAlphaResolution_roundRobinResolution heven' (by omega) lam
  obtain ⟨hdec, hunb, hloss, hcomm, hopt⟩ :=
    oneResolution_scheme_properties (L := L) (k := 2) (r := lam * (v - 1)) (m := lam)
      hn (by decide) (by omega) hR hε
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hcomm' : commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε) =
      Real.logb 2 ((v : ℝ) / 2) := by simpa only [Nat.cast_ofNat] using hcomm
  have hcomm2 : commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε) =
      Real.logb 2 (v : ℝ) - 1 := by
    rw [hcomm', Real.logb_div hv_pos.ne' (by norm_num), Real.logb_self_eq_one one_lt_two]
  have hopt' : schemeLoss (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ 1) ε)
        (blockResEstimator n v 2 L R ε) = unbiasedOptimalPUT n v ε ↔
      optThresh v 2 3 ≤ (ε : EReal) ∧ (ε : EReal) ≤ optThresh v 1 2 := by
    simpa only [Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub] using hopt
  exact ⟨hcardL, hineq, hR, hdec, hunb, hloss, hcomm', hcomm2, hopt', fun ⟨hlt, hle⟩ ↦
    kStar_eq_of_strict_lower_thresh (by omega) (by decide) (by omega) hε
      heven.two_dvd (Nat.coprime_one_right v) hlt hle⟩

/-- Boundary note at `v = 2` for Remark 4b (`Dec_other.tex:114`): at `v = 2`, the replicated-pair
design has `k = 2 = v` and `λ = r = b`, violating the strict block-design inequalities `v > k` and
`b > r > λ` (`block.tex:36`). -/
theorem roundRobin_two_not_strict_blockDesign (lam : ℕ) :
    Fintype.card (Fin lam × ↥((Finset.univ : Finset (Fin 2)).powersetCard 2)) = lam ∧
      lam * (2 - 1) = lam := by
  have hcard := card_replicatedPair (Fin 2) lam; rw [Fintype.card_fin] at hcard
  exact ⟨by rw [hcard]; omega, by omega⟩

/-- Exact real-number representation of the round-robin optimality thresholds `[E(2, 3; v),
E(1, 2; v)]` for `v ≥ 4`. -/
lemma roundRobin_optThresh_eq_coe {v : ℕ} (hv : 4 ≤ v) :
    optThresh v 2 3 =
        ((((1 / 2 : ℝ) * Real.log (((v : ℝ) - 2) * ((v : ℝ) - 3) / 6)) : ℝ) : EReal) ∧
      optThresh v 1 2 =
        ((((1 / 2 : ℝ) * Real.log (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2)) : ℝ) : EReal) := by
  have h1 := optThresh_eq_coe_real (v := v) (k₁ := 2) (k₂ := 3) (by decide) rfl (by omega)
  have h2 := optThresh_eq_coe_real (v := v) (k₁ := 1) (k₂ := 2) le_rfl rfl (by omega)
  exact ⟨by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, h1]; congr 3; norm_num,
    by rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, h2]; congr 3; norm_num⟩

/-- Large-`v` communication cost asymptotic for the round-robin scheme (Remark 4b,
`Dec_other.tex:115`): $C(P_U, Q) - \log_2 v = -1$ and $C(P_U, Q) / \log_2 v \to 1$ as $v \to \infty$
(including along even $v = 2m \to \infty$). -/
theorem roundRobin_commCost_div_tendsto :
    (∀ v : ℕ, 1 ≤ v → Real.logb 2 ((v : ℝ) / 2) - Real.logb 2 (v : ℝ) = -1) ∧
    Tendsto (fun v : ℕ ↦ Real.logb 2 ((v : ℝ) / 2) / Real.logb 2 (v : ℝ)) atTop (nhds 1) := by
  have hdiff : ∀ v : ℕ, 1 ≤ v → Real.logb 2 ((v : ℝ) / 2) - Real.logb 2 (v : ℝ) = -1 := by
    intro v hv; have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv
    rw [Real.logb_div hv_pos.ne' (by norm_num), Real.logb_self_eq_one one_lt_two]; ring
  have hden : Tendsto (fun v : ℕ ↦ Real.logb 2 (v : ℝ)) atTop atTop := by
    simpa [Real.logb, div_eq_mul_inv] using
      Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two)) tendsto_log_natCast_atTop
  have hsub : Tendsto (fun v : ℕ ↦ Real.logb 2 ((v : ℝ) / 2) - 1 * Real.logb 2 (v : ℝ))
      atTop (nhds (-1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with v hv
    rw [one_mul, hdiff v hv]
  exact ⟨hdiff, tendsto_div_of_sub_tendsto hsub hden⟩

private lemma roundRobin_thresh_asymp {a b c : ℝ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : 0 < c) :
    Tendsto (fun v : ℕ ↦ (1 / 2 : ℝ) * Real.log (((v : ℝ) - a) * ((v : ℝ) - b) / c) -
        Real.log (v : ℝ)) atTop (nhds (-(1 / 2 : ℝ) * Real.log c)) ∧
      Tendsto (fun v : ℕ ↦
        ((1 / 2 : ℝ) * Real.log (((v : ℝ) - a) * ((v : ℝ) - b) / c)) / Real.log (v : ℝ))
        atTop (nhds 1) := by
  let r : ℕ → ℝ := fun v ↦ (1 - a * (v : ℝ)⁻¹) * (1 - b * (v : ℝ)⁻¹) / c
  have hr : Tendsto r atTop (nhds (1 / c : ℝ)) := by
    have hA := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_nat_zero.const_mul a)
    have hB := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_nat_zero.const_mul b)
    simpa [r] using (hA.mul hB).div_const c
  have hmain := tendsto_half_log_sub_log_of_mul_sq
      (arg := fun v : ℕ ↦ ((v : ℝ) - a) * ((v : ℝ) - b) / c) (by positivity) hr <| by
    filter_upwards [eventually_ge_atTop 4] with v hv
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have hv4 : (4 : ℝ) ≤ v := by exact_mod_cast hv
    have h1 : 0 < 1 - a * (v : ℝ)⁻¹ := by rw [sub_pos, mul_inv_lt_iff₀ hv_pos]; linarith
    have h2 : 0 < 1 - b * (v : ℝ)⁻¹ := by rw [sub_pos, mul_inv_lt_iff₀ hv_pos]; linarith
    refine ⟨by dsimp only [r]; positivity, ?_⟩
    dsimp only [r]; field_simp [hv_pos.ne']
  rw [show (1 / 2 : ℝ) * Real.log (1 / c) = -(1 / 2 : ℝ) * Real.log c by
    rw [Real.log_div one_ne_zero hc.ne', Real.log_one]; ring] at hmain
  exact hmain

/-- Large-`v` lower-threshold asymptotic for the round-robin scheme (Remark 4b,
`Dec_other.tex:115`): $E(2, 3; v) - \ln v \to -\frac{1}{2}\ln 6$ and $E(2, 3; v) / \ln v \to 1$ as
$v \to \infty$ (and hence along even $v = 2m \to \infty$). -/
theorem roundRobin_optThresh_lower_div_tendsto :
    Tendsto (fun v : ℕ ↦
      (1 / 2 : ℝ) * Real.log (((v : ℝ) - 2) * ((v : ℝ) - 3) / 6) - Real.log (v : ℝ))
      atTop (nhds (-(1 / 2 : ℝ) * Real.log 6)) ∧
    Tendsto (fun v : ℕ ↦
      ((1 / 2 : ℝ) * Real.log (((v : ℝ) - 2) * ((v : ℝ) - 3) / 6)) / Real.log (v : ℝ))
      atTop (nhds 1) :=
  roundRobin_thresh_asymp (by norm_num) (by norm_num) (by norm_num)

/-- Large-`v` upper-threshold asymptotic for the round-robin scheme (Remark 4b,
`Dec_other.tex:115`): $E(1, 2; v) - \ln v \to -\frac{1}{2}\ln 2$ and $E(1, 2; v) / \ln v \to 1$ as
$v \to \infty$ (and hence along even $v = 2m \to \infty$). -/
theorem roundRobin_optThresh_upper_div_tendsto :
    Tendsto (fun v : ℕ ↦
      (1 / 2 : ℝ) * Real.log (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2) - Real.log (v : ℝ))
      atTop (nhds (-(1 / 2 : ℝ) * Real.log 2)) ∧
    Tendsto (fun v : ℕ ↦
      ((1 / 2 : ℝ) * Real.log (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2)) / Real.log (v : ℝ))
      atTop (nhds 1) :=
  roundRobin_thresh_asymp (by norm_num) (by norm_num) (by norm_num)

end RoundRobinScheme

end FinalRemark

end Papers.arxiv_2307_03962

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.TreeAsymptotics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential Growth Spherically Symmetric Tree Examples

Formalization of Example 6.5 (`lines 1221–1249`) of *Harris' criterion and Hardy inequalities on
graphs* (`arXiv:2303.07092`): exponential growth spherically symmetric trees (`k(n) ≍ γ^n`,
`m(n) ≍ η^n` with `γ > 1 ≥ η > 0`), the weighted Hardy inequality and `H_0^{1,p}`
characterizations (indexed from both `n = 0` and `n = 1`), and a nondegenerate joint witness on the
binary tree.

## Main declarations

* `hardy_of_exponential_growth`
* `inH01p_iff_of_exponential_growth_nat`, `inH01p_iff_of_exponential_growth`
* `exists_exponential_growth_nondegenerate_witness`

## Source correspondence

* Example 6.5 (`lines 1221–1249`): exponential growth trees (`k(n) ≍ γ^n`, `m(n) ≍ η^n`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

section ExponentialGrowth

variable {X : Type*}

private lemma exponential_treeAlpha_asymp {k : ℕ → ℕ} {m_rad : ℕ → ℝ} (hm_nn : ∀ n, 0 ≤ m_rad n)
    {p γ η : ℝ} (hp : 0 < p) (hγ : 1 < γ) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hm_anti : Antitone m_rad) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n))
    (hm_asymp : IsAsympFrom 0 m_rad (fun n ↦ η ^ n)) :
    let ξ : ℝ := (η / γ) ^ (1 / p)
    0 < ξ ∧ ξ < 1 ∧ ∃ c > 0, ∃ C > 0, ∀ n : ℕ,
      c * ξ ^ n ≤ treeAlpha k m_rad p n ∧ treeAlpha k m_rad p n ≤ C * ξ ^ n := by
  intro ξ
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos (div_pos hη_pos (zero_lt_one.trans hγ)) _
  have hξ_lt : ξ < 1 := by
    have hratio : η / γ < 1 := (div_lt_one (zero_lt_one.trans hγ)).mpr (hη_le.trans_lt hγ)
    exact Real.rpow_lt_one (div_pos hη_pos (zero_lt_one.trans hγ)).le hratio (one_div_pos.mpr hp)
  obtain ⟨ck, hck, Ck, hCk, hk_b⟩ := (isAsympFrom_iff ..).mp hk_asymp.symm
  obtain ⟨cm, hcm, Cm, hCm, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  let c₀ : ℝ := (cm * η / ((Ck + 1) * γ)) ^ (1 / p)
  let C₀ : ℝ := (Cm * η / (ck * γ)) ^ (1 / p)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos
    (div_pos (mul_pos hcm hη_pos) (mul_pos (by positivity) (zero_lt_one.trans hγ))) _
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos
    (div_pos (mul_pos hCm hη_pos) (mul_pos hck (zero_lt_one.trans hγ))) _
  refine ⟨hξ_pos, hξ_lt, c₀, hc₀, C₀, hC₀, fun n ↦ ?_⟩
  have hk_bound := hk_b (n + 1) (Nat.zero_le _)
  have hm_bound := hm_b (n + 1) (Nat.zero_le _)
  have hγ_ge1 : 1 ≤ γ ^ (n + 1) := one_le_pow₀ hγ.le
  have hk1_le : (k (n + 1) : ℝ) + 1 ≤ (Ck + 1) * γ ^ (n + 1) := by
    linarith [hk_bound.2, hγ_ge1]
  have hk1_ge : ck * γ ^ (n + 1) ≤ (k (n + 1) : ℝ) + 1 := by linarith [hk_bound.1]
  have hα_eq := treeAlpha_eq_of_antitone_monotone hm_nn hp hm_anti hk_mono n
  have hξ_eq : ((η / γ) ^ n) ^ (1 / p) = ξ ^ n := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hη_pos.le (zero_lt_one.trans hγ).le),
      mul_comm, Real.rpow_mul (div_nonneg hη_pos.le (zero_lt_one.trans hγ).le), Real.rpow_natCast]
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  refine ⟨?_, ?_⟩
  · have hdiv : (cm * η / ((Ck + 1) * γ)) * (η / γ) ^ n ≤
        m_rad (n + 1) / ((k (n + 1) : ℝ) + 1) := by
      calc (cm * η / ((Ck + 1) * γ)) * (η / γ) ^ n
          = (cm * (η * (η / γ) ^ n)) / ((Ck + 1) * γ) := by ring
        _ = (cm * η ^ (n + 1)) / ((Ck + 1) * γ ^ (n + 1)) := by
            rw [div_pow, pow_succ, pow_succ]; field_simp [(zero_lt_one.trans hγ).ne']
        _ ≤ m_rad (n + 1) / ((k (n + 1) : ℝ) + 1) :=
            div_le_div₀ (hm_nn (n + 1)) hm_bound.1 (by positivity) hk1_le
    have hp_le := Real.rpow_le_rpow (mul_nonneg (by positivity) (pow_nonneg (by positivity) _))
      hdiv hp_inv
    rw [Real.mul_rpow (by positivity) (pow_nonneg (by positivity) _), hξ_eq, ← hα_eq] at hp_le
    exact hp_le
  · have hdiv : m_rad (n + 1) / ((k (n + 1) : ℝ) + 1) ≤
        (Cm * η / (ck * γ)) * (η / γ) ^ n := by
      calc m_rad (n + 1) / ((k (n + 1) : ℝ) + 1)
          ≤ (Cm * η ^ (n + 1)) / (ck * γ ^ (n + 1)) :=
            div_le_div₀ (by positivity) hm_bound.2 (mul_pos hck (pow_pos (zero_lt_one.trans hγ) _))
              hk1_ge
        _ = (Cm * η / (ck * γ)) * (η / γ) ^ n := by
            rw [div_pow, pow_succ, pow_succ]; field_simp [(zero_lt_one.trans hγ).ne']
    have hp_le := Real.rpow_le_rpow (div_nonneg (hm_nn (n + 1)) (by positivity)) hdiv hp_inv
    rw [Real.mul_rpow (by positivity) (pow_nonneg (by positivity) _), hξ_eq, ← hα_eq] at hp_le
    exact hp_le

private lemma exponential_summable_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 0 < p) (hγ : 1 < γ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n)) :
    Summable (treeAlpha k (sphericalRep G o m) p) := by
  have hm_nn : ∀ n, 0 ≤ sphericalRep G o m n := fun n ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm n).le
  obtain ⟨hξ_pos, hξ_lt, _, _, Cα, _, hα_b⟩ := exponential_treeAlpha_asymp hm_nn hp hγ hη_pos
    hη_le hm_anti hk_mono hk_asymp hm_asymp
  exact Summable.of_nonneg_of_le (fun n ↦ treeAlpha_nonneg k hm_nn p n)
    (fun n ↦ (hα_b n).2) ((summable_geometric_of_lt_one hξ_pos.le hξ_lt).mul_left Cα)

private lemma exponential_hardy_setup {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 1 < γ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n)) :
    let δ_rad : X → ℝ := fun x ↦
      ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j)
    ((∃ C' > 0, ∀ f, InH01p G m p f →
        Summable (fun x ↦ |f x / δ_rad x| ^ p * m x) ∧
          C' * ∑' x, |f x / δ_rad x| ^ p * m x ≤ pEnergy G p f + ellPNorm m p f ^ p) ∧
      ∀ f, InH01p G m p f ↔ InH1p G m p f ∧ MemEllP m p (fun x ↦ f x / δ_rad x)) ∧
    (∃ cδ > 0, ∃ Cδ > 0, ∀ n : ℕ,
      cδ * γ ^ n ≤
        sphericalRep G o m n /
          (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ^ p ∧
      sphericalRep G o m n /
          (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ^ p ≤
        Cδ * γ ^ n) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let m_rad := sphericalRep G o m
  have hm_pos : ∀ n, 0 < m_rad n := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hm_nn : ∀ n, 0 ≤ m_rad n := fun n ↦ (hm_pos n).le
  set ξ : ℝ := (η / γ) ^ (1 / p)
  obtain ⟨hξ_pos, hξ_lt, cα, hcα, Cα, hCα, hα_b⟩ := exponential_treeAlpha_asymp hm_nn hp0 hγ
    hη_pos hη_le hm_anti hk_mono hk_asymp hm_asymp
  have hsum_ξ : Summable (fun n : ℕ ↦ ξ ^ n) := summable_geometric_of_lt_one hξ_pos.le hξ_lt
  have hsum : Summable (treeAlpha k m_rad p) :=
    Summable.of_nonneg_of_le (fun n ↦ treeAlpha_nonneg k hm_nn p n)
      (fun n ↦ (hα_b n).2) (hsum_ξ.mul_left Cα)
  have htail_asymp : ∀ n : ℕ,
      (cα * (1 - ξ)⁻¹) * ξ ^ n ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + j) ∧
      ∑' j : ℕ, treeAlpha k m_rad p (n + j) ≤ (Cα * (1 - ξ)⁻¹) * ξ ^ n := by
    intro n
    have hs_n : Summable fun j ↦ treeAlpha k m_rad p (n + j) := by
      simpa [Nat.add_comm n] using (summable_nat_add_iff n).mpr hsum
    have hsum_shift : Summable fun j : ℕ ↦ ξ ^ (n + j) :=
      (summable_nat_add_iff n).mpr hsum_ξ |>.congr fun j ↦ by rw [Nat.add_comm]
    have htsum_ξ : ∑' j : ℕ, ξ ^ (n + j) = (1 - ξ)⁻¹ * ξ ^ n := by
      have heq : (fun j : ℕ ↦ ξ ^ (n + j)) = fun j : ℕ ↦ ξ ^ n * ξ ^ j :=
        funext fun j ↦ pow_add _ _ _
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hξ_pos.le hξ_lt, mul_comm]
    refine ⟨?_, ?_⟩
    · calc (cα * (1 - ξ)⁻¹) * ξ ^ n = cα * ∑' j : ℕ, ξ ^ (n + j) := by rw [htsum_ξ]; ring
        _ = ∑' j : ℕ, cα * ξ ^ (n + j) := by rw [← tsum_mul_left]
        _ ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + j) :=
            (hsum_shift.mul_left cα).tsum_le_tsum (fun j ↦ (hα_b (n + j)).1) hs_n
    · calc ∑' j : ℕ, treeAlpha k m_rad p (n + j)
          ≤ ∑' j : ℕ, Cα * ξ ^ (n + j) :=
            hs_n.tsum_le_tsum (fun j ↦ (hα_b (n + j)).2) (hsum_shift.mul_left Cα)
        _ = Cα * ∑' j : ℕ, ξ ^ (n + j) := tsum_mul_left
        _ = (Cα * (1 - ξ)⁻¹) * ξ ^ n := by rw [htsum_ξ]; ring
  have hratio : ∃ C : ℝ, ∀ n ≥ 1,
      treeAlpha k m_rad p n / (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) ≤ C := by
    have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ_lt
    refine ⟨Cα / (cα * (1 - ξ)⁻¹ * ξ), fun n _hn ↦ ?_⟩
    have htail_lo := (htail_asymp (n + 1)).1
    have hden_pos : 0 < (cα * (1 - ξ)⁻¹) * ξ ^ (n + 1) :=
      mul_pos (mul_pos hcα (inv_pos.mpr h1ξ)) (pow_pos hξ_pos _)
    have hxn : ξ ^ n ≠ 0 := pow_ne_zero n hξ_pos.ne'
    calc treeAlpha k m_rad p n / ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)
        ≤ (Cα * ξ ^ n) / ((cα * (1 - ξ)⁻¹) * ξ ^ (n + 1)) :=
          div_le_div₀ (by positivity) (hα_b n).2 hden_pos htail_lo
      _ = Cα / (cα * (1 - ξ)⁻¹ * ξ) := by
          rw [pow_succ]; field_simp [hξ_pos.ne', hcα.ne', h1ξ.ne', hxn]
  obtain ⟨ck, hck, Ck, hCk, hk_b⟩ := (isAsympFrom_iff ..).mp hk_asymp.symm
  obtain ⟨cm, hcm, Cm, hCm, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hsucc_m : ∃ c_m > 0, ∀ n : ℕ, 1 ≤ n → c_m ≤ m_rad (n + 1) / m_rad n := by
    refine ⟨cm * η / Cm, div_pos (mul_pos hcm hη_pos) hCm, fun n _hn ↦ ?_⟩
    have hmn := hm_b n (Nat.zero_le _)
    have hmn1 := hm_b (n + 1) (Nat.zero_le _)
    calc cm * η / Cm = (cm * η ^ (n + 1)) / (Cm * η ^ n) := by
          rw [pow_succ]; field_simp [hη_pos.ne', hCm.ne']
      _ ≤ m_rad (n + 1) / m_rad n := div_le_div₀ (hm_nn _) hmn1.1 (hm_pos n) hmn.2
  have hsucc_k : ∃ c_k > 0, ∀ n : ℕ, 1 ≤ n →
      c_k ≤ (k n : ℝ) / (k (n + 1) + 1 : ℝ) := by
    let ck' : ℝ := ck / ((Ck + 1) * γ)
    refine ⟨ck', div_pos hck (mul_pos (by positivity) (zero_lt_one.trans hγ)), fun n _hn ↦ ?_⟩
    have hkn := hk_b n (Nat.zero_le _)
    have hkn1 := hk_b (n + 1) (Nat.zero_le _)
    have hγ_ge1 : 1 ≤ γ ^ (n + 1) := one_le_pow₀ hγ.le
    have hden_le : (k (n + 1) : ℝ) + 1 ≤ ((Ck + 1) * γ) * γ ^ n := by
      calc (k (n + 1) : ℝ) + 1 ≤ Ck * γ ^ (n + 1) + 1 := by linarith [hkn1.2]
        _ ≤ Ck * γ ^ (n + 1) + γ ^ (n + 1) := by linarith
        _ = (Ck + 1) * (γ ^ n * γ) := by rw [pow_succ]; ring
        _ = ((Ck + 1) * γ) * γ ^ n := by ring
    calc ck' = (ck * γ ^ n) / (((Ck + 1) * γ) * γ ^ n) := by
            dsimp only [ck']; field_simp [(zero_lt_one.trans hγ).ne']
      _ ≤ (k n : ℝ) / (k (n + 1) + 1 : ℝ) :=
            div_le_div₀ (Nat.cast_nonneg _) hkn.1 (by positivity) hden_le
  obtain ⟨c_m, hc_m, hm_step⟩ := hsucc_m
  obtain ⟨c_k, hc_k, hk_step⟩ := hsucc_k
  have hgrad : ∃ c₁ > 0, ∀ n ≥ 1,
      c₁ ≤ (k n : ℝ) * m_rad (n + 1) / (m_rad n * (k (n + 1) + 1 : ℝ)) + 1 / (k n + 1 : ℝ) := by
    refine ⟨c_k * c_m, mul_pos hc_k hc_m, fun n hn ↦ ?_⟩
    have h1 : c_k * c_m ≤ ((k n : ℝ) / (k (n + 1) + 1 : ℝ)) * (m_rad (n + 1) / m_rad n) :=
      mul_le_mul (hk_step n hn) (hm_step n hn) hc_m.le (by positivity)
    have h2 : ((k n : ℝ) / (k (n + 1) + 1 : ℝ)) * (m_rad (n + 1) / m_rad n) =
        (k n : ℝ) * m_rad (n + 1) / (m_rad n * (k (n + 1) + 1 : ℝ)) := by
      rw [div_mul_div_comm, mul_comm (k (n + 1) + 1 : ℝ) (m_rad n)]
    linarith [show (0 : ℝ) ≤ 1 / (k n + 1 : ℝ) by positivity]
  have hlap : ∃ N ≥ 1, ∀ n ≥ N,
      0 ≤ (k n : ℝ) * m_rad (n + 1) ^ ((p - 1) / p) /
          (m_rad n * (k (n + 1) + 1 : ℝ) ^ ((p - 1) / p)) -
        1 / ((k n + 1 : ℝ) ^ ((p - 1) / p) * m_rad n ^ (1 / p)) := by
    have hq_pos : 0 < (p - 1) / p := div_pos (by linarith) hp0
    let cr : ℝ := (c_m * c_k) ^ ((p - 1) / p)
    have hcr : 0 < cr := Real.rpow_pos_of_pos (mul_pos hc_m hc_k) _
    have htend : Tendsto (fun n : ℕ ↦ (ck * cr) * γ ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hγ).const_mul_atTop (mul_pos hck hcr)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
    refine ⟨max N₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hkn_ge : ck * γ ^ n ≤ (k n : ℝ) := (hk_b n (Nat.zero_le _)).1
    have hk_ratio : c_k ≤ (k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ) :=
      (hk_step n hn1).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hprod_le : c_m * c_k ≤ (m_rad (n + 1) / m_rad n) * ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ)) :=
      mul_le_mul (hm_step n hn1) hk_ratio hc_k.le (div_nonneg (hm_nn _) (hm_pos n).le)
    have hrpow_le : cr ≤
        ((m_rad (n + 1) / m_rad n) * ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ))) ^ ((p - 1) / p) :=
      Real.rpow_le_rpow (mul_pos hc_m hc_k).le hprod_le hq_pos.le
    have h1_le : 1 ≤ (k n : ℝ) *
        ((m_rad (n + 1) / m_rad n) * ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ))) ^ ((p - 1) / p) := by
      calc (1 : ℝ) ≤ (ck * cr) * γ ^ n := hN₀ n ((le_max_left N₀ 1).trans hn)
        _ = (ck * γ ^ n) * cr := by ring
        _ ≤ (k n : ℝ) *
            ((m_rad (n + 1) / m_rad n) *
              ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ))) ^ ((p - 1) / p) :=
          mul_le_mul hkn_ge hrpow_le hcr.le (Nat.cast_nonneg _)
    exact nonneg_rpow_laplacian_of_one_le_mul hp0 (hm_pos n) (hm_nn (n + 1))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1_le
  have hmain := hardy_and_inH01p_iff_of_isSphericallySymmetricTree hG hm hm_symm hp hm_anti
    hk_mono hsum hratio hgrad hlap
  refine ⟨hmain, ?_⟩
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ_lt
  let cd_t : ℝ := cα * (1 - ξ)⁻¹
  let Cd_t : ℝ := Cα * (1 - ξ)⁻¹
  have hcd_t : 0 < cd_t := mul_pos hcα (inv_pos.mpr h1ξ)
  have hCd_t : 0 < Cd_t := mul_pos hCα (inv_pos.mpr h1ξ)
  let cδ : ℝ := cm / Cd_t ^ p
  let Cδ : ℝ := Cm / cd_t ^ p
  refine ⟨cδ, div_pos hcm (Real.rpow_pos_of_pos hCd_t p),
    Cδ, div_pos hCm (Real.rpow_pos_of_pos hcd_t p), fun n ↦ ?_⟩
  have htail := htail_asymp n
  have hmn := hm_b n (Nat.zero_le _)
  have hlo_p : cd_t ^ p * (η / γ) ^ n ≤ (∑' j : ℕ, treeAlpha k m_rad p (n + j)) ^ p := by
    have h1 := Real.rpow_le_rpow (mul_nonneg hcd_t.le (pow_nonneg hξ_pos.le _)) htail.1 hp0.le
    rw [Real.mul_rpow hcd_t.le (pow_nonneg hξ_pos.le _)] at h1
    have hξ_p : (ξ ^ n) ^ p = (η / γ) ^ n := by
      dsimp only [ξ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hη_pos.le (zero_lt_one.trans hγ).le),
        ← Real.rpow_mul (div_nonneg hη_pos.le (zero_lt_one.trans hγ).le),
        show (1 / p) * (n : ℝ) * p = (n : ℝ) by field_simp [hp0.ne'], Real.rpow_natCast]
    rwa [hξ_p] at h1
  have hhi_p : (∑' j : ℕ, treeAlpha k m_rad p (n + j)) ^ p ≤ Cd_t ^ p * (η / γ) ^ n := by
    have hnn : 0 ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + j) :=
      tsum_nonneg fun j ↦ treeAlpha_nonneg k hm_nn p _
    have h1 := Real.rpow_le_rpow hnn htail.2 hp0.le
    rw [Real.mul_rpow hCd_t.le (pow_nonneg hξ_pos.le _)] at h1
    have hξ_p : (ξ ^ n) ^ p = (η / γ) ^ n := by
      dsimp only [ξ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hη_pos.le (zero_lt_one.trans hγ).le),
        ← Real.rpow_mul (div_nonneg hη_pos.le (zero_lt_one.trans hγ).le),
        show (1 / p) * (n : ℝ) * p = (n : ℝ) by field_simp [hp0.ne'], Real.rpow_natCast]
    rwa [hξ_p] at h1
  have htail_pos : 0 < ∑' j : ℕ, treeAlpha k m_rad p (n + j) :=
    lt_of_lt_of_le (mul_pos hcd_t (pow_pos hξ_pos _)) htail.1
  have hratio_pow : η ^ n / (η / γ) ^ n = γ ^ n := by
    rw [div_pow]; field_simp [hη_pos.ne', (zero_lt_one.trans hγ).ne']
  refine ⟨?_, ?_⟩
  · calc cδ * γ ^ n = (cm * η ^ n) / (Cd_t ^ p * (η / γ) ^ n) := by
            rw [← hratio_pow]; dsimp only [cδ]; ring
      _ ≤ m_rad n / (∑' j : ℕ, treeAlpha k m_rad p (n + j)) ^ p :=
          div_le_div₀ (hm_nn n) hmn.1 (Real.rpow_pos_of_pos htail_pos p) hhi_p
  · calc m_rad n / (∑' j : ℕ, treeAlpha k m_rad p (n + j)) ^ p
        ≤ (Cm * η ^ n) / (cd_t ^ p * (η / γ) ^ n) :=
          div_le_div₀ (by positivity) hmn.2
            (mul_pos (Real.rpow_pos_of_pos hcd_t p) (pow_pos (div_pos hη_pos
              (zero_lt_one.trans hγ)) _)) hlo_p
      _ = Cδ * γ ^ n := by rw [← hratio_pow]; dsimp only [Cδ]; ring

/-- Example 6.5 (boundary Hardy inequality for exponential growth): on a spherically symmetric
tree with monotone branching `k(n) ≍ γ^n` (`1 < γ`) and antitone vertex weight `m(n) ≍ η^n`
(`0 < η ≤ 1`) and `1 < p`, there exists `C > 0` such that for all `f ∈ H_0^{1,p}(X, m)`,
`C * ∑_{n=0}^∞ A|f|^p(n) γ^n ≤ Q(f) + ∑_{n=0}^∞ A|f|^p(n) η^n`. -/
theorem hardy_of_exponential_growth {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 1 < γ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n)) :
    ∃ C > 0, ∀ f : X → ℝ, InH01p G m p f →
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) ∧
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) ∧
      C * (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) ≤
        pEnergy G p f + ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨⟨⟨C', hC', hH⟩, _⟩, ⟨cδ, hcδ, _, _, hδ_b⟩⟩ := exponential_hardy_setup hG hm hm_symm hp hγ
    hη_pos hη_le hk_mono hk_asymp hm_anti hm_asymp
  obtain ⟨cm, hcm, Cm, hCm, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hsum := exponential_summable_treeAlpha hG hm hm_symm hp0 hγ hη_pos hη_le hk_mono
    hk_asymp hm_anti hm_asymp
  let δ_rad : X → ℝ := fun x ↦
    ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j)
  obtain ⟨hδ_symm, hδ_pos, hδ_rep⟩ := treeAlphaTail_props hG hm hm_symm hsum
  let M : ℝ := max 1 Cm
  have hM : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let c₀ : ℝ := C' * cδ / M
  refine ⟨c₀, div_pos (mul_pos hC' hcδ) hM_pos, fun f hf ↦ ?_⟩
  obtain ⟨hsum_δ, hle_δ⟩ := hH f hf
  obtain ⟨hsum_n, htsum_eq⟩ := sphereSum_abs_rpow_div_delta_eq hG.isTree.connected
    hG.isLocallyFinite hm hm_symm f δ_rad hδ_symm hδ_pos hsum_δ
  rw [show (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p)) =
      fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n /
          (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ^ p) from
    funext fun n ↦ by rw [hδ_rep n]] at hsum_n htsum_eq
  have hA_nn : ∀ n : ℕ, 0 ≤ sphereSum G o (fun x ↦ |f x| ^ p) n := fun n ↦
    sphereSum_nonneg G o (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) n
  have hsum_γ : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _) (by positivity))
      (fun n ↦ ?_) (hsum_n.mul_left cδ⁻¹)
    have h1 := mul_le_mul_of_nonneg_left (hδ_b n).1 (hA_nn n)
    exact (le_inv_mul_iff₀ hcδ).mpr (by linarith)
  have hsum_ellp : Summable (fun n : ℕ ↦
      sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) := by
    have hmem := (memEllP_iff_summable hm p f).mp hf.1.2
    exact (summable_mul_iff_summable_sphereSum_mul G hG.isTree.connected hG.isLocallyFinite o
      hm_symm (fun x ↦ (hm x).le) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hmem
  have hsum_η : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _) (by positivity))
      (fun n ↦ ?_) (hsum_ellp.mul_left cm⁻¹)
    have hb := (hm_b n (Nat.zero_le _)).1
    have hle : η ^ n ≤ cm⁻¹ * sphericalRep G o m n := (le_inv_mul_iff₀ hcm).mpr hb
    calc sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n
        ≤ sphereSum G o (fun x ↦ |f x| ^ p) n * (cm⁻¹ * sphericalRep G o m n) :=
          mul_le_mul_of_nonneg_left hle (hA_nn _)
      _ = cm⁻¹ * (sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) := by ring
  refine ⟨hsum_γ, hsum_η, ?_⟩
  have hellp_eq : ellPNorm m p f ^ p =
      ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n := by
    have hmem := (memEllP_iff_summable hm p f).mp hf.1.2
    rw [ellPNorm_rpow_eq_tsum (fun x ↦ (hm x).le) hp0 hmem,
      tsum_mul_eq_tsum_sphereSum G hG.isTree.connected hG.isLocallyFinite o hm_symm
        (fun x ↦ (hm x).le) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have hellp_le : ellPNorm m p f ^ p ≤
      M * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n := by
    rw [hellp_eq]
    calc ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n
        ≤ ∑' n : ℕ, M * (sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) := by
          refine hsum_ellp.tsum_le_tsum (fun n ↦ ?_) (hsum_η.mul_left M)
          have hmM : sphericalRep G o m n ≤ M * η ^ n :=
            (hm_b n (Nat.zero_le _)).2.trans
              (mul_le_mul_of_nonneg_right (le_max_right 1 Cm) (by positivity))
          calc sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n
              ≤ sphereSum G o (fun x ↦ |f x| ^ p) n * (M * η ^ n) :=
                mul_le_mul_of_nonneg_left hmM (hA_nn _)
            _ = M * (sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) := by ring
      _ = M * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n := tsum_mul_left
  have hC'_lo : C' * cδ * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n ≤
      C' * ∑' x, |f x / δ_rad x| ^ p * m x := by
    have hle_sum : cδ * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n ≤
        ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n *
          (sphericalRep G o m n / (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ^ p) := by
      rw [← tsum_mul_left]
      refine (hsum_γ.mul_left cδ).tsum_le_tsum (fun n ↦ ?_) hsum_n
      have h1 := mul_le_mul_of_nonneg_left (hδ_b n).1 (hA_nn n)
      linarith
    rw [htsum_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle_sum hC'.le
  have hrhs_le : pEnergy G p f + ellPNorm m p f ^ p ≤
      M * (pEnergy G p f + ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) := by
    have hQ : pEnergy G p f ≤ M * pEnergy G p f := le_mul_of_one_le_left (pEnergy_nonneg G p f) hM
    linarith
  have hcombined : M * (c₀ * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) ≤
      M * (pEnergy G p f + ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) := by
    have hmc : M * c₀ = C' * cδ := by dsimp only [c₀]; field_simp [hM_pos.ne']
    rw [← mul_assoc, hmc]
    exact (hC'_lo.trans hle_δ).trans hrhs_le
  exact le_of_mul_le_mul_left hcombined hM_pos

/-- Example 6.5 (Sobolev space characterization, `n ≥ 0` sum): under exponential growth,
`f ∈ H_0^{1,p}(X, m)` if and only if `f ∈ \mathcal{D}` and `∑_{n=0}^∞ A|f|^p(n) γ^n < ∞`. -/
theorem inH01p_iff_of_exponential_growth_nat {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 1 < γ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n)) (f : X → ℝ) :
    InH01p G m p f ↔ HasFiniteEnergy G p f ∧
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨⟨_, hiff⟩, ⟨_, _, Cδ, _, hδ_b⟩⟩ := exponential_hardy_setup hG hm hm_symm hp hγ
    hη_pos hη_le hk_mono hk_asymp hm_anti hm_asymp
  obtain ⟨_, _, Cm, _, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hsum := exponential_summable_treeAlpha hG hm hm_symm hp0 hγ hη_pos hη_le hk_mono
    hk_asymp hm_anti hm_asymp
  let δ_rad : X → ℝ := fun x ↦
    ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j)
  obtain ⟨hδ_symm, hδ_pos, hδ_rep⟩ := treeAlphaTail_props hG hm hm_symm hsum
  have hδ_rep_pos : ∀ n : ℕ, 0 < sphericalRep G o δ_rad n := fun n ↦ by
    obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
    rw [sphericalRep_eq_of_isSphericallySymmetric G hδ_symm hx]
    exact hδ_pos x
  have hA_nn : ∀ n : ℕ, 0 ≤ sphereSum G o (fun x ↦ |f x| ^ p) n := fun n ↦
    sphereSum_nonneg G o (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) n
  constructor
  · intro hf
    obtain ⟨hγ_sum, _, _⟩ := (hardy_of_exponential_growth hG hm hm_symm hp hγ hη_pos hη_le hk_mono
      hk_asymp hm_anti hm_asymp).choose_spec.2 f hf
    exact ⟨hf.1.1, hγ_sum⟩
  · rintro ⟨hfin, hsum_γ⟩
    have hη_le_γ : ∀ n : ℕ, η ^ n ≤ γ ^ n := fun n ↦
      pow_le_pow_left₀ hη_pos.le (hη_le.trans hγ.le) n
    have hsum_η : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _) (by positivity))
        (fun n ↦ mul_le_mul_of_nonneg_left (hη_le_γ n) (hA_nn _)) hsum_γ
    have hsum_ellp_n : Summable (fun n : ℕ ↦
        sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _)
        (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm _).le) (fun n ↦ ?_)
        (hsum_η.mul_left Cm)
      calc sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n
          ≤ sphereSum G o (fun x ↦ |f x| ^ p) n * (Cm * η ^ n) :=
            mul_le_mul_of_nonneg_left (hm_b n (Nat.zero_le _)).2 (hA_nn _)
        _ = Cm * (sphereSum G o (fun x ↦ |f x| ^ p) n * η ^ n) := by ring
    have hmem : MemEllP m p f := (memEllP_iff_summable hm p f).mpr <|
      (summable_mul_iff_summable_sphereSum_mul G hG.isTree.connected hG.isLocallyFinite o
        hm_symm (fun x ↦ (hm x).le) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mpr hsum_ellp_n
    have hsum_δ_n : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _)
        (div_nonneg (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm _).le
          (Real.rpow_nonneg (hδ_rep_pos n).le p)))
        (fun n ↦ ?_) (hsum_γ.mul_left Cδ)
      rw [hδ_rep n]
      calc sphereSum G o (fun x ↦ |f x| ^ p) n *
            (sphericalRep G o m n / (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ^ p)
          ≤ sphereSum G o (fun x ↦ |f x| ^ p) n * (Cδ * γ ^ n) :=
            mul_le_mul_of_nonneg_left (hδ_b n).2 (hA_nn _)
        _ = Cδ * (sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) := by ring
    have hmem_δ := memEllP_div_of_summable_sphereSum_ratio hG hm hm_symm hδ_symm hδ_pos hsum_δ_n
    exact (hiff f).mpr ⟨⟨hfin, hmem⟩, hmem_δ⟩

/-- Example 6.5 (Sobolev space characterization, `n ≥ 1` sum matching line 1228): under
exponential growth, `f ∈ H_0^{1,p}(X, m)` if and only if `f ∈ \mathcal{D}` and
`∑_{n=1}^∞ A|f|^p(n) γ^n < ∞`. -/
theorem inH01p_iff_of_exponential_growth {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 1 < γ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n)) (f : X → ℝ) :
    InH01p G m p f ↔ HasFiniteEnergy G p f ∧
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * γ ^ (n + 1)) := by
  rw [inH01p_iff_of_exponential_growth_nat hG hm hm_symm hp hγ hη_pos hη_le hk_mono hk_asymp
    hm_anti hm_asymp f, ← summable_nat_add_iff 1]

/-- Joint non-vacuity witness for Example 6.5: on the binary tree `sphericallySymmetricTreeGraph`
with `k n = 2 ^ n`, `p = 2`, `γ = 2`, `η = 1 / 2`, `m x = (1 / 2) ^ d(o, x)`, and `f = 1_{S_1}`,
all hypotheses of `hardy_of_exponential_growth` hold jointly with `InH01p G m p f` and strictly
positive boundary sum `0 < ∑_{n=0}^∞ A|f|^p(n) γ^n`. -/
theorem exists_exponential_growth_nondegenerate_witness :
    let k : ℕ → ℕ := fun n ↦ 2 ^ n
    let G := sphericallySymmetricTreeGraph k
    let o := SimpleGraph.SphericallySymmetricVertex.root k
    let p : ℝ := 2
    let γ : ℝ := 2
    let η : ℝ := 1 / 2
    let m : SimpleGraph.SphericallySymmetricVertex k → ℝ := fun x ↦
      η ^ (G.toSimpleGraph.dist o x)
    let f : SimpleGraph.SphericallySymmetricVertex k → ℝ := fun x ↦
      if G.toSimpleGraph.dist o x = 1 then 1 else 0
    1 < p ∧ 1 < γ ∧ 0 < η ∧ η ≤ 1 ∧
      IsSphericallySymmetricTree G o k ∧ (∀ x, 0 < m x) ∧ IsSphericallySymmetric G o m ∧
      Monotone k ∧ IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n) ∧
      Antitone (sphericalRep G o m) ∧ IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n) ∧
      InH01p G m p f ∧
      0 < ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n := by
  intro k G o p γ η m f
  have hk_pos : ∀ n, 0 < k n := fun n ↦ pow_pos zero_lt_two n
  have hG : IsSphericallySymmetricTree G o k :=
    isSphericallySymmetricTree_sphericallySymmetricTreeGraph hk_pos
  have hm_pos : ∀ x, 0 < m x := fun x ↦ pow_pos (by norm_num [η]) _
  have hm_symm : IsSphericallySymmetric G o m := fun x y hxy ↦ by dsimp only [m]; rw [hxy]
  have hm_rep : ∀ n : ℕ, sphericalRep G o m n = η ^ n := fun n ↦ by
    obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
    rw [sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx]
    dsimp only [m]; rw [hx]
  have hk_mono : Monotone k := fun a b hab ↦ Nat.pow_le_pow_right Nat.zero_lt_two hab
  have hk_asymp : IsAsympFrom 0 (fun n ↦ (k n : ℝ)) (fun n ↦ γ ^ n) := by
    refine (isAsympFrom_iff ..).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun n _ ↦ ?_⟩
    dsimp only [k, γ]; push_cast; simp
  have hm_anti : Antitone (sphericalRep G o m) := fun a b hab ↦ by
    rw [hm_rep a, hm_rep b]
    exact pow_le_pow_of_le_one (by norm_num [η]) (by norm_num [η]) hab
  have hm_asymp : IsAsympFrom 0 (sphericalRep G o m) (fun n ↦ η ^ n) := by
    refine (isAsympFrom_iff ..).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun n _ ↦ ?_⟩
    rw [hm_rep n]; simp
  obtain ⟨hf_in, hS1, hS_ne⟩ :=
    sphereSum_rpow_indicator_sphere_one hG (by norm_num [k]) m (p := p) (by norm_num [p])
  have hsum_pos : 0 < ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n := by
    have hsingle : (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * γ ^ n) =
        fun n : ℕ ↦ if n = 1 then (2 : ℝ) else 0 := by
      ext n
      by_cases h1 : n = 1
      · subst h1
        change sphereSum G o (fun x ↦ |f x| ^ p) 1 * γ ^ 1 = 2
        rw [hS1, one_mul]; norm_num [γ]
      · simp only [ite_eq_right h1]
        rw [hS_ne n h1, zero_mul]
    rw [hsingle, tsum_ite_eq]
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hG, hm_pos, hm_symm,
    hk_mono, hk_asymp, hm_anti, hm_asymp, hf_in, hsum_pos⟩

end ExponentialGrowth

end Papers.arxiv_2303_07092

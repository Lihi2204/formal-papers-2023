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

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial Growth Spherically Symmetric Tree Examples

Formalization of Example 6.4 (`lines 1179–1218`) of *Harris' criterion and Hardy inequalities on
graphs* (`arXiv:2303.07092`): polynomial growth spherically symmetric trees (`k(n) ≍ n^γ`,
`m(n) ≍ n^η` with `γ > 0 > η`), covering coincidence `H_0^{1,p}(X, m) = H^{1,p}(X, m)` for
`γ ≤ η + p`, the weighted Hardy inequality and `H_0^{1,p}` characterization for `η + p < γ`, the
erratum counterexample showing the un-absoluted root term `f(o)^p m(o)` fails for `p = 3` and
`f(o) = -1`, and a nondegenerate joint witness on `sphericallySymmetricTreeGraph`.

## Main declarations

* `inH01p_iff_inH1p_of_polynomial_growth`, `h01p_eq_top_of_polynomial_growth`
* `hardy_of_polynomial_growth`, `inH01p_iff_of_polynomial_growth`
* `exists_polynomial_growth_not_unabs_root_term`
* `exists_polynomial_growth_nondegenerate_witness`

## Source correspondence

* Example 6.4 (`lines 1179–1218`): polynomial growth trees (`k(n) ≍ n^γ`, `m(n) ≍ n^η`).

## Formalization Notes

* Example 6.4 (`line 1182`) writes `f(0)^p m(0)` without absolute values on the right-hand side of
  the Hardy inequality; for odd `p = 3` and `f(o) = -1` (supported at the root), the left-hand side
  is `0` while `Q(f) + ∑ A|f|^p(n) n^η + f(o)^p m(o) < 0`
  (`exists_polynomial_growth_not_unabs_root_term`). Replacing `f(o)^p` with `|f(o)|^p` yields the
  true inequality (`hardy_of_polynomial_growth`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

section PolynomialGrowth

variable {X : Type*}

private lemma polynomial_treeAlpha_asymp {k : ℕ → ℕ} {m_rad : ℕ → ℝ} (hm_nn : ∀ n, 0 ≤ m_rad n)
    {p γ η : ℝ} (hp : 0 < p) (hm_anti : Antitone m_rad) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_asymp : IsAsympFrom 1 m_rad (fun n ↦ (n : ℝ) ^ η)) (hγ : 0 < γ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ,
      c * (n + 1 : ℝ) ^ (-((γ - η) / p)) ≤ treeAlpha k m_rad p n ∧
        treeAlpha k m_rad p n ≤ C * (n + 1 : ℝ) ^ (-((γ - η) / p)) := by
  obtain ⟨ck, hck, Ck, hCk, hk_b⟩ := (isAsympFrom_iff ..).mp hk_asymp.symm
  obtain ⟨cm, hcm, Cm, hCm, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
  let c₀ : ℝ := (cm / (Ck + 1)) ^ (1 / p)
  let C₀ : ℝ := (Cm / ck) ^ (1 / p)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hcm (by positivity)) _
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos (div_pos hCm hck) _
  refine ⟨c₀, hc₀, C₀, hC₀, fun n ↦ ?_⟩
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hn1
  have hrpow_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ γ := Real.one_le_rpow hn_ge1 hγ.le
  have hk_bound := hk_b (n + 1) hn1
  have hm_bound := hm_b (n + 1) hn1
  rw [Nat.cast_add, Nat.cast_one] at hk_bound hm_bound
  have hk1_le : (k (n + 1) : ℝ) + 1 ≤ (Ck + 1) * (n + 1 : ℝ) ^ γ := by
    linarith [hk_bound.2, hrpow_ge1]
  have hk1_ge : ck * (n + 1 : ℝ) ^ γ ≤ (k (n + 1) : ℝ) + 1 := by
    linarith [hk_bound.1]
  have hα_eq := treeAlpha_eq_of_antitone_monotone hm_nn hp hm_anti hk_mono n
  have hratio_eq : (n + 1 : ℝ) ^ η / (n + 1 : ℝ) ^ γ = (n + 1 : ℝ) ^ (-(γ - η)) := by
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  have hrpow_eq : ((n + 1 : ℝ) ^ (-(γ - η))) ^ (1 / p) = (n + 1 : ℝ) ^ (-((γ - η) / p)) := by
    rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  refine ⟨?_, ?_⟩
  · have hdiv : (cm / (Ck + 1)) * (n + 1 : ℝ) ^ (-(γ - η)) ≤
        m_rad (n + 1) / ((k (n + 1) : ℝ) + 1) := by
      rw [← hratio_eq]
      calc (cm / (Ck + 1)) * ((n + 1 : ℝ) ^ η / (n + 1 : ℝ) ^ γ)
          = (cm * (n + 1 : ℝ) ^ η) / ((Ck + 1) * (n + 1 : ℝ) ^ γ) := by
              rw [div_mul_div_comm]
        _ ≤ m_rad (n + 1) / ((k (n + 1) : ℝ) + 1) :=
            div_le_div₀ (hm_nn (n + 1)) hm_bound.1 (by positivity) hk1_le
    have hp_le := Real.rpow_le_rpow
      (mul_nonneg (div_pos hcm (by positivity)).le (Real.rpow_nonneg hn_pos.le _)) hdiv hp_inv.le
    rw [Real.mul_rpow (div_pos hcm (by positivity)).le (Real.rpow_nonneg hn_pos.le _),
      hrpow_eq, ← hα_eq] at hp_le
    exact hp_le
  · have hdiv : m_rad (n + 1) / ((k (n + 1) : ℝ) + 1) ≤
        (Cm / ck) * (n + 1 : ℝ) ^ (-(γ - η)) := by
      rw [← hratio_eq]
      calc m_rad (n + 1) / ((k (n + 1) : ℝ) + 1)
          ≤ (Cm * (n + 1 : ℝ) ^ η) / (ck * (n + 1 : ℝ) ^ γ) :=
            div_le_div₀ (by positivity) hm_bound.2 (mul_pos hck (Real.rpow_pos_of_pos hn_pos _))
              hk1_ge
        _ = (Cm / ck) * ((n + 1 : ℝ) ^ η / (n + 1 : ℝ) ^ γ) := by ring
    have hp_le := Real.rpow_le_rpow (div_nonneg (hm_nn (n + 1)) (by positivity)) hdiv hp_inv.le
    rw [Real.mul_rpow (div_pos hCm hck).le (Real.rpow_nonneg hn_pos.le _),
      hrpow_eq, ← hα_eq] at hp_le
    exact hp_le

private lemma polynomial_summable_treeAlpha {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hk_mono : Monotone k) (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η))
    (hgt : η + p < γ) :
    Summable (treeAlpha k (sphericalRep G o m) p) := by
  have hm_nn : ∀ n, 0 ≤ sphericalRep G o m n := fun n ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm n).le
  obtain ⟨_, _, Cα, _, hα_b⟩ := polynomial_treeAlpha_asymp hm_nn hp hm_anti hk_mono hk_asymp
    hm_asymp hγ
  have hsum_pow : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-((γ - η) / p))) :=
    summable_succ_rpow_iff.mpr (by rw [neg_lt_neg_iff, one_lt_div hp]; linarith)
  exact Summable.of_nonneg_of_le (fun n ↦ treeAlpha_nonneg k hm_nn p n)
    (fun n ↦ (hα_b n).2) (hsum_pow.mul_left Cα)

/-- Example 6.4 (coincidence regime `γ ≤ η + p`): on a spherically symmetric tree with monotone
branching `k(n) ≍ n^γ` (`γ > 0`) and antitone vertex weight `m(n) ≍ n^η` (`η < 0`), if
`γ ≤ η + p` (`1 < p`), then `H_0^{1,p}(X, m) = H^{1,p}(X, m)`. -/
theorem inH01p_iff_inH1p_of_polynomial_growth {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 0 < γ) (_hη : η < 0)
    (hk_mono : Monotone k) (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η))
    (hle : γ ≤ η + p) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm_nn : ∀ n, 0 ≤ sphericalRep G o m n := fun n ↦
    (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm n).le
  obtain ⟨c, hc, _, _, hα⟩ := polynomial_treeAlpha_asymp hm_nn hp0 hm_anti hk_mono hk_asymp
    hm_asymp hγ
  have hnsum : ¬ Summable (treeAlpha k (sphericalRep G o m) p) := by
    intro hsum
    have hpow_sum : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-((γ - η) / p))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
        (hsum.mul_left c⁻¹)
      exact (le_inv_mul_iff₀ hc).mpr (hα n).1
    have hr : -1 ≤ -((γ - η) / p) := by
      rw [neg_le_neg_iff, div_le_one hp0]
      linarith
    exact not_summable_succ_rpow_of_neg_one_le hr hpow_sum
  exact inH01p_iff_inH1p_of_not_summable_treeAlpha hG hm hm_symm hp hnsum f

/-- Example 6.4 (coincidence regime submodule equality): `H01p G m p = ⊤` under polynomial
growth when `γ ≤ η + p`. -/
theorem h01p_eq_top_of_polynomial_growth {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hm_symm : IsSphericallySymmetric G o m)
    {γ η : ℝ} (hp : 1 < p) (hγ : 0 < γ) (hη : η < 0) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η))
    (hle : γ ≤ η + p) :
    H01p G m p = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ ((inH01p_iff_mem_H01p G m p f).mp
    ((inH01p_iff_inH1p_of_polynomial_growth hG hm.out hm_symm hp hγ hη hk_mono hk_asymp hm_anti
      hm_asymp hle f).mpr ⟨f.2, f.3⟩)).2

private lemma polynomial_hardy_setup {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hη : η < 0) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η))
    (hgt : η + p < γ) :
    let δ_rad : X → ℝ := fun x ↦
      ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j)
    ((∃ C' > 0, ∀ f, InH01p G m p f →
        Summable (fun x ↦ |f x / δ_rad x| ^ p * m x) ∧
          C' * ∑' x, |f x / δ_rad x| ^ p * m x ≤ pEnergy G p f + ellPNorm m p f ^ p) ∧
      ∀ f, InH01p G m p f ↔ InH1p G m p f ∧ MemEllP m p (fun x ↦ f x / δ_rad x)) ∧
    (∃ cδ > 0, ∃ Cδ > 0, ∀ n : ℕ,
      cδ * (n + 1 : ℝ) ^ (γ - p) ≤
        sphericalRep G o m (n + 1) /
          (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p ∧
      sphericalRep G o m (n + 1) /
          (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p ≤
        Cδ * (n + 1 : ℝ) ^ (γ - p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let m_rad := sphericalRep G o m
  have hm_pos : ∀ n, 0 < m_rad n := sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hm_nn : ∀ n, 0 ≤ m_rad n := fun n ↦ (hm_pos n).le
  set s : ℝ := (γ - η) / p
  have hs : 1 < s := (one_lt_div hp0).mpr (by linarith)
  have hs1 : 0 < s - 1 := by linarith
  obtain ⟨cα, hcα, Cα, hCα, hα_b⟩ := polynomial_treeAlpha_asymp hm_nn hp0 hm_anti hk_mono hk_asymp
    hm_asymp hγ
  have hsum_pow : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-s)) :=
    summable_succ_rpow_iff.mpr (by linarith)
  have hsum : Summable (treeAlpha k m_rad p) :=
    Summable.of_nonneg_of_le (fun n ↦ treeAlpha_nonneg k hm_nn p n)
      (fun n ↦ (hα_b n).2) (hsum_pow.mul_left Cα)
  have htail_asymp : ∀ (n : ℕ), 1 ≤ n →
      (cα * (s - 1)⁻¹) * (n + 1 : ℝ) ^ (1 - s) ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + j) ∧
      ∑' j : ℕ, treeAlpha k m_rad p (n + j) ≤ (Cα * (s - 1)⁻¹) * (n : ℝ) ^ (1 - s) := by
    intro n hn
    have hbounds := tsum_shift_rpow_bounds hs n
    have hs_n : Summable fun j ↦ treeAlpha k m_rad p (n + j) := by
      simpa [Nat.add_comm n] using (summable_nat_add_iff n).mpr hsum
    have hs_p : Summable fun j : ℕ ↦ (n + j + 1 : ℝ) ^ (-s) := by
      refine (summable_nat_add_iff n).mpr hsum_pow |>.congr fun j ↦ ?_
      congr 1; push_cast; ring
    refine ⟨?_, ?_⟩
    · calc (cα * (s - 1)⁻¹) * (n + 1 : ℝ) ^ (1 - s)
          = cα * ((s - 1)⁻¹ * (n + 1 : ℝ) ^ (1 - s)) := by ring
        _ ≤ cα * ∑' j : ℕ, (n + j + 1 : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_left hbounds.1 hcα.le
        _ = ∑' j : ℕ, cα * (n + j + 1 : ℝ) ^ (-s) := by rw [← tsum_mul_left]
        _ ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + j) := by
            refine (hs_p.mul_left cα).tsum_le_tsum (fun j ↦ ?_) hs_n
            have hj := (hα_b (n + j)).1
            have hcast : ((n + j : ℕ) : ℝ) + 1 = (n + j + 1 : ℝ) := by push_cast; ring
            rwa [hcast] at hj
    · calc ∑' j : ℕ, treeAlpha k m_rad p (n + j)
          ≤ ∑' j : ℕ, Cα * (n + j + 1 : ℝ) ^ (-s) := by
            refine hs_n.tsum_le_tsum (fun j ↦ ?_) (hs_p.mul_left Cα)
            have hj := (hα_b (n + j)).2
            have hcast : ((n + j : ℕ) : ℝ) + 1 = (n + j + 1 : ℝ) := by push_cast; ring
            rwa [hcast] at hj
        _ = Cα * ∑' j : ℕ, (n + j + 1 : ℝ) ^ (-s) := tsum_mul_left
        _ ≤ Cα * ((s - 1)⁻¹ * (n : ℝ) ^ (1 - s)) :=
            mul_le_mul_of_nonneg_left (hbounds.2 hn) hCα.le
        _ = (Cα * (s - 1)⁻¹) * (n : ℝ) ^ (1 - s) := by ring
  have hratio : ∃ C : ℝ, ∀ n ≥ 1,
      treeAlpha k m_rad p n / (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) ≤ C := by
    let Cr : ℝ := Cα / (cα * (s - 1)⁻¹) * 2 ^ s
    refine ⟨Cr, fun n _hn ↦ ?_⟩
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have htail_lo := (htail_asymp (n + 1) hn1).1
    have hcast2 : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast2] at htail_lo
    have hpow_ge : (2 : ℝ) ^ (-s) * (n + 1 : ℝ) ^ (1 - s) ≤ (n + 2 : ℝ) ^ (1 - s) := by
      have h12 : (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
      have hneg := Real.rpow_le_rpow_of_nonpos (by positivity) h12 (by linarith : 1 - s ≤ 0)
      rw [Real.mul_rpow zero_le_two (by positivity)] at hneg
      have hexp : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (1 - s) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      exact (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by positivity) _)).trans hneg
    have hden_lo : (cα * (s - 1)⁻¹ * 2 ^ (-s)) * (n + 1 : ℝ) ^ (1 - s) ≤
        ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j) := by
      have h1 : cα * (s - 1)⁻¹ * ((2 : ℝ) ^ (-s) * (n + 1 : ℝ) ^ (1 - s)) ≤
          cα * (s - 1)⁻¹ * (n + 2 : ℝ) ^ (1 - s) :=
        mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hcα.le (inv_nonneg.mpr hs1.le))
      have heq : (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) =
          ∑' j : ℕ, treeAlpha k m_rad p ((n + 1 : ℕ) + j) := rfl
      rw [heq]; linarith [htail_lo]
    have hnum_hi := (hα_b n).2
    have hn_le1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hn1
    have hpow_div : (n + 1 : ℝ) ^ (-s) / (n + 1 : ℝ) ^ (1 - s) ≤ 1 := by
      rw [← Real.rpow_sub (by positivity : (0 : ℝ) < n + 1)]
      have hexp : -s - (1 - s) = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hn_le1
    have hden_pos : 0 < (cα * (s - 1)⁻¹ * 2 ^ (-s)) * (n + 1 : ℝ) ^ (1 - s) :=
      mul_pos (mul_pos (mul_pos hcα (inv_pos.mpr hs1)) (Real.rpow_pos_of_pos zero_lt_two _))
        (Real.rpow_pos_of_pos (by positivity) _)
    calc treeAlpha k m_rad p n / ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)
        ≤ (Cα * (n + 1 : ℝ) ^ (-s)) /
            ((cα * (s - 1)⁻¹ * 2 ^ (-s)) * (n + 1 : ℝ) ^ (1 - s)) :=
          div_le_div₀ (by positivity) hnum_hi hden_pos hden_lo
      _ = (Cα / (cα * (s - 1)⁻¹ * 2 ^ (-s))) *
            ((n + 1 : ℝ) ^ (-s) / (n + 1 : ℝ) ^ (1 - s)) := by ring
      _ ≤ (Cα / (cα * (s - 1)⁻¹ * 2 ^ (-s))) * 1 :=
          mul_le_mul_of_nonneg_left hpow_div (by positivity)
      _ = Cr := by
          simp only [Cr, mul_one, Real.rpow_neg zero_le_two, div_eq_mul_inv, mul_inv, inv_inv]
          ring
  obtain ⟨ck, hck, Ck, hCk, hk_b⟩ := (isAsympFrom_iff ..).mp hk_asymp.symm
  obtain ⟨cm, hcm, Cm, hCm, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hsucc_m : ∃ c_m > 0, ∀ n : ℕ, 1 ≤ n → c_m ≤ m_rad (n + 1) / m_rad n := by
    refine ⟨cm / Cm * 2 ^ η,
      mul_pos (div_pos hcm hCm) (Real.rpow_pos_of_pos zero_lt_two _), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn := hm_b n hn
    have hmn1 := hm_b (n + 1) (Nat.le_succ_of_le hn)
    rw [Nat.cast_add, Nat.cast_one] at hmn1
    have h2 : (2 : ℝ) ^ η * (n : ℝ) ^ η ≤ (n + 1 : ℝ) ^ η := by
      have h12 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := (natCast_le_succ_le_two_mul hn).2
      have hneg := Real.rpow_le_rpow_of_nonpos (by positivity) h12 hη.le
      rwa [Real.mul_rpow zero_le_two hn_pos.le] at hneg
    calc cm / Cm * (2 : ℝ) ^ η
        = (cm * ((2 : ℝ) ^ η * (n : ℝ) ^ η)) / (Cm * (n : ℝ) ^ η) := by
            have hne : (n : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            field_simp [hCm.ne', hne]
      _ ≤ (cm * (n + 1 : ℝ) ^ η) / (Cm * (n : ℝ) ^ η) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcm.le)
              (mul_nonneg hCm.le (Real.rpow_nonneg hn_pos.le _))
      _ ≤ m_rad (n + 1) / m_rad n :=
            div_le_div₀ (hm_nn (n + 1)) hmn1.1 (hm_pos n) hmn.2
  have hsucc_k : ∃ c_k > 0, ∀ n : ℕ, 1 ≤ n →
      c_k ≤ (k n : ℝ) / (k (n + 1) + 1 : ℝ) := by
    let ck' : ℝ := ck / ((Ck + 1) * 2 ^ γ)
    refine ⟨ck', div_pos hck (mul_pos (by positivity) (Real.rpow_pos_of_pos zero_lt_two _)),
      fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hkn := hk_b n hn
    have hkn1 := hk_b (n + 1) (Nat.le_succ_of_le hn)
    rw [Nat.cast_add, Nat.cast_one] at hkn1
    have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) ^ γ := Real.one_le_rpow hn1_ge1 hγ.le
    have hpow2 : (n + 1 : ℝ) ^ γ ≤ 2 ^ γ * (n : ℝ) ^ γ := by
      have h12 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := (natCast_le_succ_le_two_mul hn).2
      exact (Real.rpow_le_rpow (by positivity) h12 hγ.le).trans_eq
        (Real.mul_rpow zero_le_two hn_pos.le)
    have hden_le : (k (n + 1) : ℝ) + 1 ≤ ((Ck + 1) * 2 ^ γ) * (n : ℝ) ^ γ := by
      calc (k (n + 1) : ℝ) + 1 ≤ Ck * (n + 1 : ℝ) ^ γ + 1 := by linarith [hkn1.2]
        _ ≤ Ck * (n + 1 : ℝ) ^ γ + (n + 1 : ℝ) ^ γ := by linarith
        _ = (Ck + 1) * (n + 1 : ℝ) ^ γ := by ring
        _ ≤ (Ck + 1) * (2 ^ γ * (n : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = ((Ck + 1) * 2 ^ γ) * (n : ℝ) ^ γ := by ring
    calc ck' = (ck * (n : ℝ) ^ γ) / (((Ck + 1) * 2 ^ γ) * (n : ℝ) ^ γ) := by
            have hne : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            dsimp only [ck']; field_simp [hne]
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
    have htend : Tendsto (fun n : ℕ ↦ (ck * cr) * (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_natCast_rpow_atTop hγ).const_mul_atTop (mul_pos hck hcr)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
    refine ⟨max N₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hkn_ge : ck * (n : ℝ) ^ γ ≤ (k n : ℝ) := (hk_b n hn1).1
    have hk_ratio : c_k ≤ (k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ) :=
      (hk_step n hn1).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hprod_le : c_m * c_k ≤ (m_rad (n + 1) / m_rad n) * ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ)) :=
      mul_le_mul (hm_step n hn1) hk_ratio hc_k.le (div_nonneg (hm_nn _) (hm_pos n).le)
    have hrpow_le : cr ≤
        ((m_rad (n + 1) / m_rad n) * ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ))) ^ ((p - 1) / p) :=
      Real.rpow_le_rpow (mul_pos hc_m hc_k).le hprod_le hq_pos.le
    have h1_le : 1 ≤ (k n : ℝ) *
        ((m_rad (n + 1) / m_rad n) * ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ))) ^ ((p - 1) / p) := by
      calc (1 : ℝ) ≤ (ck * cr) * (n : ℝ) ^ γ := hN₀ n ((le_max_left N₀ 1).trans hn)
        _ = (ck * (n : ℝ) ^ γ) * cr := by ring
        _ ≤ (k n : ℝ) *
            ((m_rad (n + 1) / m_rad n) *
              ((k n + 1 : ℝ) / (k (n + 1) + 1 : ℝ))) ^ ((p - 1) / p) :=
          mul_le_mul hkn_ge hrpow_le hcr.le (Nat.cast_nonneg _)
    exact nonneg_rpow_laplacian_of_one_le_mul hp0 (hm_pos n) (hm_nn (n + 1))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1_le
  have hmain := hardy_and_inH01p_iff_of_isSphericallySymmetricTree hG hm hm_symm hp hm_anti
    hk_mono hsum hratio hgrad hlap
  refine ⟨hmain, ?_⟩
  let cd_t : ℝ := cα * (s - 1)⁻¹ * 2 ^ (1 - s)
  let Cd_t : ℝ := Cα * (s - 1)⁻¹
  have hcd_t : 0 < cd_t :=
    mul_pos (mul_pos hcα (inv_pos.mpr hs1)) (Real.rpow_pos_of_pos zero_lt_two _)
  have hCd_t : 0 < Cd_t := mul_pos hCα (inv_pos.mpr hs1)
  let cδ : ℝ := cm / Cd_t ^ p
  let Cδ : ℝ := Cm / cd_t ^ p
  refine ⟨cδ, div_pos hcm (Real.rpow_pos_of_pos hCd_t p),
    Cδ, div_pos hCm (Real.rpow_pos_of_pos hcd_t p), fun n ↦ ?_⟩
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have htail := htail_asymp (n + 1) hn1
  have hm_b1 := hm_b (n + 1) hn1
  rw [Nat.cast_add, Nat.cast_one] at hm_b1
  have hcast2 : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
  rw [hcast2] at htail
  have htail_eq : (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) =
      ∑' j : ℕ, treeAlpha k m_rad p ((n + 1 : ℕ) + j) := rfl
  have hlo_t : cd_t * (n + 1 : ℝ) ^ (1 - s) ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j) := by
    have h12 : (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h12 (by linarith : 1 - s ≤ 0)
    rw [Real.mul_rpow zero_le_two hn_pos.le] at hpow
    rw [htail_eq]
    calc cd_t * (n + 1 : ℝ) ^ (1 - s)
        = (cα * (s - 1)⁻¹) * (2 ^ (1 - s) * (n + 1 : ℝ) ^ (1 - s)) := by dsimp [cd_t]; ring
      _ ≤ (cα * (s - 1)⁻¹) * (n + 2 : ℝ) ^ (1 - s) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hcα.le (inv_nonneg.mpr hs1.le))
      _ ≤ ∑' j : ℕ, treeAlpha k m_rad p ((n + 1 : ℕ) + j) := htail.1
  have hhi_t : ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j) ≤ Cd_t * (n + 1 : ℝ) ^ (1 - s) := by
    rw [htail_eq]
    simpa only [Cd_t, Nat.cast_add, Nat.cast_one] using htail.2
  have hlo_p : cd_t ^ p * (n + 1 : ℝ) ^ (p * (1 - s)) ≤
      (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) ^ p := by
    have hp_le := Real.rpow_le_rpow (mul_nonneg hcd_t.le (Real.rpow_nonneg hn_pos.le _))
      hlo_t hp0.le
    rw [Real.mul_rpow hcd_t.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, mul_comm (1 - s) p] at hp_le
    exact hp_le
  have hhi_p : (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) ^ p ≤
      Cd_t ^ p * (n + 1 : ℝ) ^ (p * (1 - s)) := by
    have hnn : 0 ≤ ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j) :=
      tsum_nonneg fun j ↦ treeAlpha_nonneg k hm_nn p _
    have hp_le := Real.rpow_le_rpow hnn hhi_t hp0.le
    rw [Real.mul_rpow hCd_t.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, mul_comm (1 - s) p] at hp_le
    exact hp_le
  have hexp_eq : η - p * (1 - s) = γ - p := by
    dsimp only [s]; field_simp [hp0.ne']; ring
  have hratio_pow : (n + 1 : ℝ) ^ η / (n + 1 : ℝ) ^ (p * (1 - s)) = (n + 1 : ℝ) ^ (γ - p) := by
    rw [← Real.rpow_sub hn_pos, hexp_eq]
  have htail_pos : 0 < ∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j) :=
    lt_of_lt_of_le (mul_pos hcd_t (Real.rpow_pos_of_pos hn_pos _)) hlo_t
  refine ⟨?_, ?_⟩
  · calc cδ * (n + 1 : ℝ) ^ (γ - p)
        = (cm * (n + 1 : ℝ) ^ η) / (Cd_t ^ p * (n + 1 : ℝ) ^ (p * (1 - s))) := by
            rw [← hratio_pow]; dsimp only [cδ]; ring
      _ ≤ m_rad (n + 1) / (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) ^ p :=
          div_le_div₀ (hm_nn (n + 1)) hm_b1.1 (Real.rpow_pos_of_pos htail_pos p) hhi_p
  · calc m_rad (n + 1) / (∑' j : ℕ, treeAlpha k m_rad p (n + 1 + j)) ^ p
        ≤ (Cm * (n + 1 : ℝ) ^ η) / (cd_t ^ p * (n + 1 : ℝ) ^ (p * (1 - s))) :=
          div_le_div₀ (by positivity) hm_b1.2
            (mul_pos (Real.rpow_pos_of_pos hcd_t p) (Real.rpow_pos_of_pos hn_pos _)) hlo_p
      _ = Cδ * (n + 1 : ℝ) ^ (γ - p) := by rw [← hratio_pow]; dsimp only [Cδ]; ring

/-- Example 6.4 (boundary Hardy inequality for `η + p < γ`): on a spherically symmetric tree
with monotone branching `k(n) ≍ n^γ` (`γ > 0`) and antitone vertex weight `m(n) ≍ n^η` (`η < 0`),
when `η + p < γ` (`1 < p`), there exists `C > 0` such that for every `f ∈ H_0^{1,p}(X, m)`,
`C * ∑_{n=1}^∞ A|f|^p(n) n^{γ-p} ≤ Q(f) + ∑_{n=1}^∞ A|f|^p(n) n^η + |f(o)|^p m(o)`. -/
theorem hardy_of_polynomial_growth {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hη : η < 0) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η))
    (hgt : η + p < γ) :
    ∃ C > 0, ∀ f : X → ℝ, InH01p G m p f →
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) ∧
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) ∧
      C * (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) ≤
        pEnergy G p f +
          (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) +
          |f o| ^ p * m o := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨⟨⟨C', hC', hH⟩, _⟩, ⟨cδ, hcδ, _, _, hδ_b⟩⟩ := polynomial_hardy_setup hG hm hm_symm hp hγ
    hη hk_mono hk_asymp hm_anti hm_asymp hgt
  obtain ⟨cm, hcm, Cm, hCm, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hsum := polynomial_summable_treeAlpha hG hm hm_symm hp0 hγ hk_mono hk_asymp hm_anti
    hm_asymp hgt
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
  have hsum_succ : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
      (sphericalRep G o m (n + 1) /
        (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p)) :=
    (summable_nat_add_iff 1).mpr hsum_n |>.congr fun n ↦ by rw [Nat.add_comm]
  have hA_nn : ∀ n : ℕ, 0 ≤ sphereSum G o (fun x ↦ |f x| ^ p) n := fun n ↦
    sphereSum_nonneg G o (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) n
  have hsum_gp : Summable (fun n : ℕ ↦
      sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _) (by positivity))
      (fun n ↦ ?_) (hsum_succ.mul_left cδ⁻¹)
    have h2 : cδ * (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) ≤
        sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
          (sphericalRep G o m (n + 1) /
            (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p) := by
      have hmul := mul_le_mul_of_nonneg_left (hδ_b n).1 (hA_nn (n + 1))
      linarith
    exact (le_inv_mul_iff₀ hcδ).mpr h2
  have hsum_ellp : Summable (fun n : ℕ ↦
      sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) := by
    have hmem := (memEllP_iff_summable hm p f).mp hf.1.2
    exact (summable_mul_iff_summable_sphereSum_mul G hG.isTree.connected hG.isLocallyFinite o
      hm_symm (fun x ↦ (hm x).le) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hmem
  have hsum_ellp_succ : Summable (fun n : ℕ ↦
      sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_ellp |>.congr fun n ↦ by rw [Nat.add_comm]
  have hm_succ_le : ∀ n : ℕ, sphericalRep G o m (n + 1) ≤ Cm * (n + 1 : ℝ) ^ η := fun n ↦ by
    have hb := (hm_b (n + 1) (Nat.succ_pos n)).2
    rwa [Nat.cast_add, Nat.cast_one] at hb
  have hm_rpow_le : ∀ n : ℕ, (n + 1 : ℝ) ^ η ≤ cm⁻¹ * sphericalRep G o m (n + 1) := fun n ↦ by
    have hb := (hm_b (n + 1) (Nat.succ_pos n)).1
    rw [Nat.cast_add, Nat.cast_one] at hb
    exact (le_inv_mul_iff₀ hcm).mpr hb
  have hsum_η : Summable (fun n : ℕ ↦
      sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _) (by positivity))
      (fun n ↦ ?_) (hsum_ellp_succ.mul_left cm⁻¹)
    calc sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η
        ≤ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (cm⁻¹ * sphericalRep G o m (n + 1)) :=
          mul_le_mul_of_nonneg_left (hm_rpow_le n) (hA_nn _)
      _ = cm⁻¹ * (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1)) := by ring
  refine ⟨hsum_gp, hsum_η, ?_⟩
  have hellp_eq : ellPNorm m p f ^ p =
      ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n := by
    have hmem := (memEllP_iff_summable hm p f).mp hf.1.2
    rw [ellPNorm_rpow_eq_tsum (fun x ↦ (hm x).le) hp0 hmem,
      tsum_mul_eq_tsum_sphereSum G hG.isTree.connected hG.isLocallyFinite o hm_symm
        (fun x ↦ (hm x).le) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have hellp_split : ellPNorm m p f ^ p =
      |f o| ^ p * m o +
        ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1) := by
    rw [hellp_eq, hsum_ellp.tsum_eq_zero_add, sphereSum_zero_eq G hG.isTree.connected o]
    have hmo : sphericalRep G o m 0 = m o :=
      sphericalRep_eq_of_isSphericallySymmetric G hm_symm SimpleGraph.dist_self
    rw [hmo]
  have hellp_tail_le : (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
        sphericalRep G o m (n + 1)) ≤
      M * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η := by
    calc ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1)
        ≤ ∑' n : ℕ, M * (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) := by
          refine hsum_ellp_succ.tsum_le_tsum (fun n ↦ ?_) (hsum_η.mul_left M)
          have hmM : sphericalRep G o m (n + 1) ≤ M * (n + 1 : ℝ) ^ η :=
            (hm_succ_le n).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cm) (by positivity))
          calc sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1)
              ≤ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (M * (n + 1 : ℝ) ^ η) :=
                mul_le_mul_of_nonneg_left hmM (hA_nn _)
            _ = M * (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) := by ring
      _ = M * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η :=
          tsum_mul_left
  have hC'_lo : C' * cδ * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
        (n + 1 : ℝ) ^ (γ - p) ≤
      C' * ∑' x, |f x / δ_rad x| ^ p * m x := by
    have hm0_nn : 0 ≤ sphericalRep G o m 0 :=
      (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm 0).le
    have htail_nn : 0 ≤ ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (0 + j) :=
      tsum_nonneg fun j ↦ treeAlpha_nonneg k
        (fun l ↦ (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm l).le) p _
    have htail_le : cδ * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
          (n + 1 : ℝ) ^ (γ - p) ≤
        ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n *
          (sphericalRep G o m n /
            (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j)) ^ p) := by
      rw [← tsum_mul_left, hsum_n.tsum_eq_zero_add]
      have h0_nn : 0 ≤ sphereSum G o (fun x ↦ |f x| ^ p) 0 *
          (sphericalRep G o m 0 /
            (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (0 + j)) ^ p) :=
        mul_nonneg (hA_nn 0) (div_nonneg hm0_nn (Real.rpow_nonneg htail_nn p))
      have hsucc_le : (∑' n : ℕ, cδ *
            (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p))) ≤
          ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
            (sphericalRep G o m (n + 1) /
              (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p) := by
        refine (hsum_gp.mul_left cδ).tsum_le_tsum (fun n ↦ ?_) hsum_succ
        have h1 := mul_le_mul_of_nonneg_left (hδ_b n).1 (hA_nn (n + 1))
        linarith
      have htail_eq : (∑' b : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (b + 1) *
            (sphericalRep G o m (b + 1) /
              (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (b + 1 + j)) ^ p)) =
          ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
            (sphericalRep G o m (n + 1) /
              (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p) :=
        tsum_congr fun n ↦ by simp [Nat.add_comm n 1]
      linarith
    rw [htsum_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left htail_le hC'.le
  have hQ_nn : 0 ≤ pEnergy G p f := pEnergy_nonneg G p f
  have hroot_nn : 0 ≤ |f o| ^ p * m o := mul_nonneg (by positivity) (hm o).le
  have hrhs_le : pEnergy G p f + ellPNorm m p f ^ p ≤
      M * (pEnergy G p f +
        (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) +
        |f o| ^ p * m o) := by
    rw [hellp_split]
    have hQ : pEnergy G p f ≤ M * pEnergy G p f := le_mul_of_one_le_left hQ_nn hM
    have hrt : |f o| ^ p * m o ≤ M * (|f o| ^ p * m o) := le_mul_of_one_le_left hroot_nn hM
    linarith
  have hcombined : M * (c₀ * ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
        (n + 1 : ℝ) ^ (γ - p)) ≤
      M * (pEnergy G p f +
        (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) +
        |f o| ^ p * m o) := by
    have hmc : M * c₀ = C' * cδ := by dsimp only [c₀]; field_simp [hM_pos.ne']
    rw [← mul_assoc, hmc]
    exact (hC'_lo.trans hle_δ).trans hrhs_le
  exact le_of_mul_le_mul_left hcombined hM_pos

/-- Example 6.4 (Sobolev space characterization for `η + p < γ`): under polynomial growth with
`η + p < γ`, `f ∈ H_0^{1,p}(X, m)` if and only if `f ∈ \mathcal{D}` (`HasFiniteEnergy G p f`)
and `∑_{n=1}^∞ A|f|^p(n) n^{γ-p} < ∞`. -/
theorem inH01p_iff_of_polynomial_growth {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p γ η : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hη : η < 0) (hk_mono : Monotone k)
    (hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ))
    (hm_anti : Antitone (sphericalRep G o m))
    (hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η))
    (hgt : η + p < γ) (f : X → ℝ) :
    InH01p G m p f ↔ HasFiniteEnergy G p f ∧
      Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨⟨_, hiff⟩, ⟨_, _, Cδ, hCδ, hδ_b⟩⟩ := polynomial_hardy_setup hG hm hm_symm hp hγ
    hη hk_mono hk_asymp hm_anti hm_asymp hgt
  obtain ⟨_, _, Cm, _, hm_b⟩ := (isAsympFrom_iff ..).mp hm_asymp.symm
  have hsum := polynomial_summable_treeAlpha hG hm hm_symm hp0 hγ hk_mono hk_asymp hm_anti
    hm_asymp hgt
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
    obtain ⟨hgp, _, _⟩ := (hardy_of_polynomial_growth hG hm hm_symm hp hγ hη hk_mono hk_asymp
      hm_anti hm_asymp hgt).choose_spec.2 f hf
    exact ⟨hf.1.1, hgp⟩
  · rintro ⟨hfin, hsum_gp⟩
    have hm_rpow_le : ∀ n : ℕ, (n + 1 : ℝ) ^ η ≤ (n + 1 : ℝ) ^ (γ - p) := fun n ↦
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by linarith)
    have hsum_η : Summable (fun n : ℕ ↦
        sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _) (by positivity))
        (fun n ↦ mul_le_mul_of_nonneg_left (hm_rpow_le n) (hA_nn _)) hsum_gp
    have hsum_ellp_succ : Summable (fun n : ℕ ↦
        sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _)
        (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm _).le) (fun n ↦ ?_)
        (hsum_η.mul_left Cm)
      have hb := (hm_b (n + 1) (Nat.succ_pos n)).2
      rw [Nat.cast_add, Nat.cast_one] at hb
      calc sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * sphericalRep G o m (n + 1)
          ≤ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (Cm * (n + 1 : ℝ) ^ η) :=
            mul_le_mul_of_nonneg_left hb (hA_nn _)
        _ = Cm * (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) := by ring
    have hsum_ellp_n : Summable (fun n : ℕ ↦
        sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) :=
      (summable_nat_add_iff 1).mp <| by
        simpa [Nat.add_comm] using hsum_ellp_succ
    have hmem : MemEllP m p f := (memEllP_iff_summable hm p f).mpr <|
      (summable_mul_iff_summable_sphereSum_mul G hG.isTree.connected hG.isLocallyFinite o
        hm_symm (fun x ↦ (hm x).le) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mpr hsum_ellp_n
    have hsum_δ_succ : Summable (fun n : ℕ ↦
        sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
          (sphericalRep G o m (n + 1) / sphericalRep G o δ_rad (n + 1) ^ p)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hA_nn _)
        (div_nonneg (sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm _).le
          (Real.rpow_nonneg (hδ_rep_pos _).le p)))
        (fun n ↦ ?_) (hsum_gp.mul_left Cδ)
      have hb := (hδ_b n).2
      rw [hδ_rep (n + 1)]
      calc sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) *
            (sphericalRep G o m (n + 1) /
              (∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + 1 + j)) ^ p)
          ≤ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (Cδ * (n + 1 : ℝ) ^ (γ - p)) :=
            mul_le_mul_of_nonneg_left hb (hA_nn _)
        _ = Cδ * (sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) := by ring
    have hsum_δ_n : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p)) :=
      (summable_nat_add_iff 1).mp (hsum_δ_succ.congr fun n ↦ by rw [Nat.add_comm])
    have hmem_δ := memEllP_div_of_summable_sphereSum_ratio hG hm hm_symm hδ_symm hδ_pos hsum_δ_n
    exact (hiff f).mpr ⟨⟨hfin, hmem⟩, hmem_δ⟩

/-- Erratum counterexample for Example 6.4 (`line 1182`): without absolute values on the root
term `f(o)^p m(o)`, the right-hand side `Q(f) + ∑_{n=1}^∞ A|f|^p(n) n^η + f(o)^p m(o)` can be
strictly negative for odd `p = 3` and `f(o) = -1` while `∑_{n=1}^∞ A|f|^p(n) n^{γ-p} = 0`, so
the un-absoluted inequality fails for every `C > 0`. -/
theorem exists_polynomial_growth_not_unabs_root_term :
    let k : ℕ → ℕ := fun n ↦ max 1 (n ^ 5)
    let G := sphericallySymmetricTreeGraph k
    let o := SimpleGraph.SphericallySymmetricVertex.root k
    let p : ℝ := 3
    let γ : ℝ := 5
    let η : ℝ := -1
    let m : SimpleGraph.SphericallySymmetricVertex k → ℝ := fun x ↦
      if x = o then 2 else (G.toSimpleGraph.dist o x : ℝ) ^ η
    let f : SimpleGraph.SphericallySymmetricVertex k → ℝ := fun x ↦ if x = o then -1 else 0
    1 < p ∧ 0 < γ ∧ η < 0 ∧ η + p < γ ∧
      IsSphericallySymmetricTree G o k ∧ (∀ x, 0 < m x) ∧ IsSphericallySymmetric G o m ∧
      Monotone k ∧ IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ) ∧
      Antitone (sphericalRep G o m) ∧ IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η) ∧
      InH01p G m p f ∧
      ∀ C : ℝ, 0 < C →
        pEnergy G p f +
            (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) +
            (f o) ^ p * m o <
          C * (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) ∧
        pEnergy G p f +
            (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ η) +
            (f o) ^ (3 : ℕ) * m o <
          C * (∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) := by
  intro k G o p γ η m f
  have hk_pos : ∀ n, 0 < k n := fun n ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (n ^ 5))
  have hG : IsSphericallySymmetricTree G o k :=
    isSphericallySymmetricTree_sphericallySymmetricTreeGraph hk_pos
  have hm_pos : ∀ x, 0 < m x := fun x ↦ by
    dsimp only [m]
    split_ifs with hx
    · norm_num
    · have hdist : 0 < G.toSimpleGraph.dist o x :=
        hG.isTree.connected.pos_dist_of_ne (Ne.symm hx)
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdist) _
  obtain ⟨hm_symm, hm_rep⟩ := isSphericallySymmetric_dist_ite hG 2 (fun n ↦ (n : ℝ) ^ η)
  have hk_mono : Monotone k := fun a b hab ↦ by
    dsimp only [k]
    exact max_le_max le_rfl (Nat.pow_le_pow_left hab 5)
  have hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ) := by
    refine (isAsympFrom_iff ..).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have hge1 : 1 ≤ n ^ 5 := one_le_pow₀ hn
    have hkn : k n = n ^ 5 := max_eq_right hge1
    have hrpow : (n : ℝ) ^ γ = (n : ℝ) ^ (5 : ℕ) := by
      dsimp only [γ]; rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hkn, hrpow]; push_cast; simp
  have hm_anti : Antitone (sphericalRep G o m) := by
    intro a b hab
    rw [hm_rep a, hm_rep b]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b' =>
        have h1 : ((b' + 1 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos b')
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, η]
        linarith
    | succ a' =>
      have hb : b ≠ 0 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hb, η]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hab) (by norm_num)
  have hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η) := by
    refine (isAsympFrom_iff ..).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have hne : n ≠ 0 := by omega
    rw [hm_rep n]; simp [hne]
  have hf_supp : Function.support f ⊆ {o} := fun x hx ↦ by
    by_contra hne
    rw [Function.mem_support] at hx
    dsimp only [f] at hx
    rw [ite_eq_right (Set.mem_singleton_iff.not.mp hne)] at hx
    exact hx rfl
  have hf_fin : Set.Finite (Function.support f) := (Set.finite_singleton o).subset hf_supp
  have hf_in : InH01p G m p f := inH01p_of_finite_support G m (by norm_num [p]) hf_fin
  have hS_zero : ∀ n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) = 0 := fun n ↦ by
    rw [sphereSum_def]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    have hne : x.1 ≠ o := fun h ↦ by have hd := x.2; rw [h, SimpleGraph.dist_self] at hd; omega
    dsimp only [f]
    rw [ite_eq_right hne, abs_zero, Real.zero_rpow (by norm_num [p])]
  have hQ_val : pEnergy G p f = 2 / 3 := by
    have hG_deg : G.deg o = 1 := by
      rw [deg_root_of_isSphericallySymmetricTree hG]
      norm_num [k]
    have hterm_eq : ∀ xy : SimpleGraph.SphericallySymmetricVertex k ×
          SimpleGraph.SphericallySymmetricVertex k,
        G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p =
          (if xy.1 = o then G.b o xy.2 else 0) + (if xy.2 = o then G.b o xy.1 else 0) := by
      rintro ⟨x, y⟩
      by_cases hx : x = o <;> by_cases hy : y = o
      · subst hx hy; simp [G.b_diag]
      · subst hx; simp [f, hy, Real.one_rpow]
      · subst hy; simp [f, hx, G.b_symm, Real.one_rpow]
      · simp [f, hx, hy, Real.zero_rpow (by norm_num [p] : p ≠ 0)]
    let h1 : SimpleGraph.SphericallySymmetricVertex k ×
        SimpleGraph.SphericallySymmetricVertex k → ℝ :=
      fun xy ↦ if xy.1 = o then G.b o xy.2 else 0
    let h2 : SimpleGraph.SphericallySymmetricVertex k ×
        SimpleGraph.SphericallySymmetricVertex k → ℝ :=
      fun xy ↦ if xy.2 = o then G.b o xy.1 else 0
    let e1 : SimpleGraph.SphericallySymmetricVertex k →
        SimpleGraph.SphericallySymmetricVertex k × SimpleGraph.SphericallySymmetricVertex k :=
      fun y ↦ (o, y)
    have hsum1 : Summable h1 := by
      have he1 : Summable (h1 ∘ e1) := (G.summable_b o).congr fun y ↦ by simp [h1, e1]
      refine (Function.Injective.summable_iff (fun _ _ h ↦ (Prod.ext_iff.mp h).2) ?_).mp he1
      intro xy hxy
      exact ite_eq_right fun h ↦ hxy ⟨xy.2, Prod.ext h.symm rfl⟩
    let e2 : SimpleGraph.SphericallySymmetricVertex k →
        SimpleGraph.SphericallySymmetricVertex k × SimpleGraph.SphericallySymmetricVertex k :=
      fun x ↦ (x, o)
    have hsum2 : Summable h2 := by
      have he2 : Summable (h2 ∘ e2) := (G.summable_b o).congr fun x ↦ by simp [h2, e2]
      refine (Function.Injective.summable_iff (fun _ _ h ↦ (Prod.ext_iff.mp h).1) ?_).mp he2
      intro xy hxy
      exact ite_eq_right fun h ↦ hxy ⟨xy.1, Prod.ext rfl h.symm⟩
    have hsum_prod : Summable (fun xy : SimpleGraph.SphericallySymmetricVertex k ×
        SimpleGraph.SphericallySymmetricVertex k ↦ G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) := by
      simpa only [hterm_eq] using hsum1.add hsum2
    have htsum1 : ∑' xy, h1 xy = G.deg o := by
      have h1_supp : Function.support h1 ⊆ Set.range e1 := fun xy hxy ↦ by
        rw [Function.mem_support] at hxy
        by_contra hr
        exact hxy (ite_eq_right fun h ↦ hr ⟨xy.2, Prod.ext h.symm rfl⟩)
      rw [G.deg_def o, ← Function.Injective.tsum_eq (g := e1) (f := h1)
        (fun _ _ h ↦ (Prod.ext_iff.mp h).2) h1_supp]
      exact tsum_congr fun y ↦ by simp [h1, e1]
    have htsum2 : ∑' xy, h2 xy = G.deg o := by
      have h2_supp : Function.support h2 ⊆ Set.range e2 := fun xy hxy ↦ by
        rw [Function.mem_support] at hxy
        by_contra hr
        exact hxy (ite_eq_right fun h ↦ hr ⟨xy.1, Prod.ext rfl h.symm⟩)
      rw [G.deg_def o, ← Function.Injective.tsum_eq (g := e2) (f := h2)
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1) h2_supp]
      exact tsum_congr fun x ↦ by simp [h2, e2]
    rw [pEnergy_eq_tsum G (by norm_num [p]) hsum_prod]
    simp_rw [hterm_eq]
    rw [hsum1.tsum_add hsum2, htsum1, htsum2, hG_deg]
    norm_num [p]
  have hrpow3 : (-1 : ℝ) ^ (3 : ℝ) = -1 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hG, hm_pos, hm_symm,
    hk_mono, hk_asymp, hm_anti, hm_asymp, hf_in, fun C hC ↦ ?_⟩
  simp_rw [hS_zero, zero_mul, tsum_zero]
  have hfo : f o = -1 := by simp [f]
  have hmo : m o = 2 := by simp [m]
  rw [hQ_val, hfo, hmo, hrpow3]
  constructor <;> norm_num

/-- Joint non-vacuity witness for Example 6.4 (`η + p < γ`): on `sphericallySymmetricTreeGraph`
with `k n = max 1 (n ^ 4)`, `p = 2`, `γ = 4`, `η = -1`, `m(o) = 1`, `m(x) = d(o, x)⁻¹` (`x ≠ o`),
and `f = 1_{S_1}`, all hypotheses of `hardy_of_polynomial_growth` hold jointly with `InH01p G m p f`
and strictly positive boundary sum `0 < ∑_{n=1}^∞ A|f|^p(n) n^{γ-p}`. -/
theorem exists_polynomial_growth_nondegenerate_witness :
    let k : ℕ → ℕ := fun n ↦ max 1 (n ^ 4)
    let G := sphericallySymmetricTreeGraph k
    let o := SimpleGraph.SphericallySymmetricVertex.root k
    let p : ℝ := 2
    let γ : ℝ := 4
    let η : ℝ := -1
    let m : SimpleGraph.SphericallySymmetricVertex k → ℝ := fun x ↦
      if x = o then 1 else (G.toSimpleGraph.dist o x : ℝ) ^ η
    let f : SimpleGraph.SphericallySymmetricVertex k → ℝ := fun x ↦
      if G.toSimpleGraph.dist o x = 1 then 1 else 0
    1 < p ∧ 0 < γ ∧ η < 0 ∧ η + p < γ ∧
      IsSphericallySymmetricTree G o k ∧ (∀ x, 0 < m x) ∧ IsSphericallySymmetric G o m ∧
      Monotone k ∧ IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ) ∧
      Antitone (sphericalRep G o m) ∧ IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η) ∧
      InH01p G m p f ∧
      0 < ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p) := by
  intro k G o p γ η m f
  have hk_pos : ∀ n, 0 < k n := fun n ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (n ^ 4))
  have hG : IsSphericallySymmetricTree G o k :=
    isSphericallySymmetricTree_sphericallySymmetricTreeGraph hk_pos
  have hm_pos : ∀ x, 0 < m x := fun x ↦ by
    dsimp only [m]
    split_ifs with hx
    · norm_num
    · have hdist : 0 < G.toSimpleGraph.dist o x :=
        hG.isTree.connected.pos_dist_of_ne (Ne.symm hx)
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdist) _
  obtain ⟨hm_symm, hm_rep⟩ := isSphericallySymmetric_dist_ite hG 1 (fun n ↦ (n : ℝ) ^ η)
  have hk_mono : Monotone k := fun a b hab ↦ by
    dsimp only [k]
    exact max_le_max le_rfl (Nat.pow_le_pow_left hab 4)
  have hk_asymp : IsAsympFrom 1 (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ γ) := by
    refine (isAsympFrom_iff ..).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have hge1 : 1 ≤ n ^ 4 := one_le_pow₀ hn
    have hkn : k n = n ^ 4 := max_eq_right hge1
    have hrpow : (n : ℝ) ^ γ = (n : ℝ) ^ (4 : ℕ) := by
      dsimp only [γ]; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hkn, hrpow]; push_cast; simp
  have hm_anti : Antitone (sphericalRep G o m) := by
    intro a b hab
    rw [hm_rep a, hm_rep b]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b' =>
        have h1 : ((b' + 1 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos b')
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, η]
        exact h1
    | succ a' =>
      have hb : b ≠ 0 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hb, η]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hab) (by norm_num)
  have hm_asymp : IsAsympFrom 1 (sphericalRep G o m) (fun n ↦ (n : ℝ) ^ η) := by
    refine (isAsympFrom_iff ..).mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have hne : n ≠ 0 := by omega
    rw [hm_rep n]; simp [hne]
  obtain ⟨hf_in, hS1, hS_ne⟩ :=
    sphereSum_rpow_indicator_sphere_one hG (by norm_num [k]) m (p := p) (by norm_num [p])
  have hsum_pos :
      0 < ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p) := by
    have hsingle : (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) (n + 1) * (n + 1 : ℝ) ^ (γ - p)) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      cases n with
      | zero =>
        simp only [zero_add, Nat.cast_zero, ↓reduceIte]
        rw [hS1, Real.one_rpow, mul_one]
      | succ d =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [hS_ne (d + 2) (by omega), zero_mul]
    rw [hsingle, tsum_ite_eq]
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hG, hm_pos, hm_symm,
    hk_mono, hk_asymp, hm_anti, hm_asymp, hf_in, hsum_pos⟩

end PolynomialGrowth

end Papers.arxiv_2303_07092

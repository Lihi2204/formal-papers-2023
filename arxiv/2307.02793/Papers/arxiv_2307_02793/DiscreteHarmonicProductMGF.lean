module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.DiscreteHarmonicMGF

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Harmonic Model (`s = 1/2`): Multivariate Generating Functions and Fubini Cancellation

This module formalizes the multivariate product-geometric generating-function identities, the
factored left- and right-hand sides of the discrete stationarity condition, the multivariate
stationarity difference identity (`\eqref{uno}`), and the ordered-simplex Fubini slice
cancellation (`\eqref{azzerare}`) from Section 3 of Gioia Carinci, Chiara
Franceschini, Davide Gabrielli, Cristian Giardinà, and Dimitrios Tsagkarogiannis, *Solvable
stationary non equilibrium states* (`arXiv:2307.02793v2`).

## Main declarations

- `Papers.arxiv_2307_02793.discreteStationaryLHS`,
  `Papers.arxiv_2307_02793.discreteStationaryRHS`, and
  `Papers.arxiv_2307_02793.isDiscreteStationary_succ_iff_eq`: factored stationarity operators on
  $n + 1$ sites.
- `Papers.arxiv_2307_02793.hasSum_prodGeometricWeight_mul_prod_pow`: multivariate geometric
  moment generating function identity.
- `Papers.arxiv_2307_02793.prodGeometricStationaryLHSMGF`,
  `Papers.arxiv_2307_02793.prodGeometricStationaryRHSMGF`,
  `Papers.arxiv_2307_02793.hasSum_prodGeometricWeight_discreteStationaryLHS`, and
  `Papers.arxiv_2307_02793.hasSum_prodGeometricWeight_discreteStationaryRHS`: exact generating
  functions of both sides of the stationarity equation against product geometric weights.
- `Papers.arxiv_2307_02793.setIntegral_orderSimplex_log_geometricMGF_telescoping`: Fubini
  slice cancellation on the ordered simplex (`\eqref{azzerare}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ## Section 1: Multivariate Product MGF and Single-Coordinate Factorization -/

private lemma hasSum_pi_prod_of_nonneg {N : ℕ} {f : Fin N → ℕ → ℝ} {s : Fin N → ℝ}
    (hf0 : ∀ x k, 0 ≤ f x k) (hf : ∀ x, HasSum (f x) (s x)) :
    HasSum (fun η : Fin N → ℕ ↦ ∏ x : Fin N, f x (η x)) (∏ x : Fin N, s x) := by
  induction N with
  | zero =>
    have h1 : (fun η : Fin 0 → ℕ ↦ ∏ x : Fin 0, f x (η x)) = fun _ ↦ 1 := by
      ext η; simp
    rw [h1, Finset.univ_eq_empty, Finset.prod_empty]
    simp
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    have hs_tail := ih (f := fun j k ↦ f j.succ k) (s := fun j ↦ s j.succ)
      (fun j k ↦ hf0 j.succ k) (fun j ↦ hf j.succ)
    have hn0 : Summable fun k : ℕ ↦ ‖f 0 k‖ := by
      refine (hf 0).summable.congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 0 k)]
    have hn_tail : Summable fun η' : Fin n → ℕ ↦ ‖∏ j : Fin n, f j.succ (η' j)‖ := by
      refine hs_tail.summable.congr fun η' ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hf0 j.succ (η' j))]
    have hsum := summable_mul_of_summable_norm hn0 hn_tail
    have htsum :
        (∑' p : ℕ × (Fin n → ℕ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) =
          s 0 * ∏ j : Fin n, s j.succ := by
      rw [← tsum_mul_tsum_of_summable_norm hn0 hn_tail, (hf 0).tsum_eq, hs_tail.tsum_eq]
    have hprod : HasSum
        (fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
        (s 0 * ∏ j : Fin n, s j.succ) := by
      rw [← htsum]
      exact hsum.hasSum
    rw [← e.hasSum_iff, Fin.prod_univ_succ]
    refine hprod.congr_fun fun ⟨k₀, η'⟩ ↦ ?_
    dsimp only [Function.comp_def, e]
    rw [Fin.prod_univ_succ]
    rfl

/-- Multivariate product-geometric moment generating function identity:
$\sum_\eta \mathcal{G}_{\underline m}(\eta) \prod_x \lambda_x^{\eta_x} =
\mathcal{F}_{\underline m}(\underline \lambda)$. -/
lemma hasSum_prodGeometricWeight_mul_prod_pow {N : ℕ} {m lam : Fin N → ℝ}
    (hm : ∀ x, 0 ≤ m x) (hlam0 : ∀ x, 0 ≤ lam x)
    (hlam1 : ∀ x, lam x < (1 + m x) / m x) :
    HasSum (fun η : Fin N → ℕ ↦ prodGeometricWeight m η * ∏ x : Fin N, lam x ^ η x)
      (prodGeometricMGF m lam) := by
  have hcongr :
      (fun η : Fin N → ℕ ↦ prodGeometricWeight m η * ∏ x : Fin N, lam x ^ η x) =
      fun η : Fin N → ℕ ↦ ∏ x : Fin N, (geometricMeanWeight (m x) (η x) * lam x ^ η x) := by
    ext η
    rw [prodGeometricWeight_apply, Finset.prod_mul_distrib]
  rw [hcongr, prodGeometricMGF_apply]
  exact hasSum_pi_prod_of_nonneg
    (f := fun x k ↦ geometricMeanWeight (m x) k * lam x ^ k)
    (s := fun x ↦ geometricMGF (m x) (lam x))
    (fun x k ↦ mul_nonneg (geometricMeanWeight_nonneg (hm x) k) (pow_nonneg (hlam0 x) k))
    (fun x ↦ hasSum_geometricMeanWeight_mul_pow (hm x) (hlam0 x) (hlam1 x))

private lemma hasSum_prodGeometricWeight_singleSite {n : ℕ} (x : Fin (n + 1))
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z)
    {φ : ℕ → ℝ} {Sx : ℝ} (hφ0 : ∀ k₀, 0 ≤ φ k₀)
    (hφ : HasSum (fun k₀ : ℕ ↦ φ k₀ * lam x ^ k₀) Sx) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (∏ z : Fin (n + 1), lam z ^ η z) *
          (φ (η x) * ∏ j : Fin n, geometricMeanWeight (m (x.succAbove j)) (η (x.succAbove j))))
      (Sx * ∏ j : Fin n, geometricMGF (m (x.succAbove j)) (lam (x.succAbove j))) := by
  let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
    { toFun := fun p ↦ x.insertNth (α := fun _ ↦ ℕ) p.1 p.2
      invFun := fun η ↦ (η x, fun j ↦ η (x.succAbove j))
      left_inv := fun ⟨k₀, η'⟩ ↦ Prod.ext
        (@Fin.insertNth_apply_same n (fun _ ↦ ℕ) x k₀ η')
        (funext fun j ↦ @Fin.insertNth_apply_succAbove n (fun _ ↦ ℕ) x k₀ η' j)
      right_inv := fun η ↦ funext <| Fin.succAboveCases x
        (@Fin.insertNth_apply_same n (fun _ ↦ ℕ) x (η x) (fun j ↦ η (x.succAbove j)))
        (fun j ↦ @Fin.insertNth_apply_succAbove n (fun _ ↦ ℕ) x (η x)
          (fun j ↦ η (x.succAbove j)) j) }
  have hs_tail := hasSum_prodGeometricWeight_mul_prod_pow
    (m := fun j : Fin n ↦ m (x.succAbove j)) (lam := fun j : Fin n ↦ lam (x.succAbove j))
    (fun j ↦ hm (x.succAbove j)) (fun j ↦ hlam0 (x.succAbove j))
    (fun j ↦ hlam1 (x.succAbove j))
  rw [prodGeometricMGF_apply] at hs_tail
  have hn0 : Summable fun k₀ : ℕ ↦ ‖φ k₀ * lam x ^ k₀‖ := by
    refine hφ.summable.congr fun k₀ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 k₀) (pow_nonneg (hlam0 x) k₀))]
  have hn_tail : Summable fun η' : Fin n → ℕ ↦
      ‖prodGeometricWeight (fun j ↦ m (x.succAbove j)) η' *
        ∏ j : Fin n, lam (x.succAbove j) ^ η' j‖ := by
    refine hs_tail.summable.congr fun η' ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (prodGeometricWeight_nonneg (fun j ↦ hm (x.succAbove j)) η')
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hlam0 (x.succAbove j)) (η' j)))]
  have hsum := summable_mul_of_summable_norm hn0 hn_tail
  have htsum :
      (∑' p : ℕ × (Fin n → ℕ), (φ p.1 * lam x ^ p.1) *
        (prodGeometricWeight (fun j ↦ m (x.succAbove j)) p.2 *
          ∏ j : Fin n, lam (x.succAbove j) ^ p.2 j)) =
        Sx * ∏ j : Fin n, geometricMGF (m (x.succAbove j)) (lam (x.succAbove j)) := by
    rw [← tsum_mul_tsum_of_summable_norm hn0 hn_tail, hφ.tsum_eq, hs_tail.tsum_eq]
  have hprod : HasSum
      (fun p : ℕ × (Fin n → ℕ) ↦ (φ p.1 * lam x ^ p.1) *
        (prodGeometricWeight (fun j ↦ m (x.succAbove j)) p.2 *
          ∏ j : Fin n, lam (x.succAbove j) ^ p.2 j))
      (Sx * ∏ j : Fin n, geometricMGF (m (x.succAbove j)) (lam (x.succAbove j))) := by
    rw [← htsum]
    exact hsum.hasSum
  rw [← e.hasSum_iff]
  refine hprod.congr_fun fun ⟨k₀, η'⟩ ↦ ?_
  have hex : e (k₀, η') x = k₀ := @Fin.insertNth_apply_same n (fun _ ↦ ℕ) x k₀ η'
  have hej : ∀ j : Fin n, e (k₀, η') (x.succAbove j) = η' j := fun j ↦
    @Fin.insertNth_apply_succAbove n (fun _ ↦ ℕ) x k₀ η' j
  have hlam_prod : (∏ z : Fin (n + 1), lam z ^ (e (k₀, η') z)) =
      lam x ^ k₀ * ∏ j : Fin n, lam (x.succAbove j) ^ (η' j) := by
    rw [Fin.prod_univ_succAbove (fun z : Fin (n + 1) ↦ lam z ^ (e (k₀, η') z)) x, hex]
    simp_rw [hej]
  dsimp only [Function.comp_def]
  rw [prodGeometricWeight_apply, hlam_prod, hex]
  simp_rw [hej]
  ring

private lemma prodGeometricWeight_sub_singleSite {n : ℕ} (x : Fin (n + 1))
    (m : Fin (n + 1) → ℝ) (η : Fin (n + 1) → ℕ) (r : ℕ) :
    prodGeometricWeight m (η - r • siteDelta x) =
      geometricMeanWeight (m x) (η x - r) *
        ∏ j : Fin n, geometricMeanWeight (m (x.succAbove j)) (η (x.succAbove j)) := by
  rw [prodGeometricWeight_apply,
    Fin.prod_univ_succAbove (fun z ↦ geometricMeanWeight (m z) ((η - r • siteDelta x) z)) x]
  have hx : (η - r • siteDelta x) x = η x - r := by simp [siteDelta_apply_self]
  have hj : ∀ j : Fin n, (η - r • siteDelta x) (x.succAbove j) = η (x.succAbove j) := fun j ↦ by
    simp [Fin.succAbove_ne x j]
  rw [hx]
  simp_rw [hj]

/-- Factorization of `prodGeometricWeight` when `k + 1` particles are added at site `x`. -/
lemma prodGeometricWeight_add_singleSite {n : ℕ} (x : Fin (n + 1))
    (m : Fin (n + 1) → ℝ) (η : Fin (n + 1) → ℕ) (k : ℕ) :
    prodGeometricWeight m (η + (k + 1) • siteDelta x) =
      geometricMeanWeight (m x) (η x + (k + 1)) *
        ∏ j : Fin n, geometricMeanWeight (m (x.succAbove j)) (η (x.succAbove j)) := by
  rw [prodGeometricWeight_apply,
    Fin.prod_univ_succAbove
      (fun z ↦ geometricMeanWeight (m z) ((η + (k + 1) • siteDelta x) z)) x]
  have hx : (η + (k + 1) • siteDelta x) x = η x + (k + 1) := by simp [siteDelta_apply_self]
  have hj : ∀ j : Fin n,
      (η + (k + 1) • siteDelta x) (x.succAbove j) = η (x.succAbove j) := fun j ↦ by
    simp [Fin.succAbove_ne x j]
  rw [hx]
  simp_rw [hj]

/-- Single-site shifted harmonic sum against a product geometric weight:
$\sum_{k=0}^\infty \mathcal{G}_{\underline m}(\eta + (k+1)\delta_z) \frac{1}{k+1} =
\log(1 + m_z) \mathcal{G}_{\underline m}(\eta)$. -/
lemma hasSum_prodGeometricWeight_shift_div {n : ℕ} {m : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z)
    (z : Fin (n + 1)) (η : Fin (n + 1) → ℕ) :
    HasSum (fun k : ℕ ↦
        prodGeometricWeight m (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)))
      (Real.log (1 + m z) * prodGeometricWeight m η) := by
  have h1 := (hasSum_geometricMeanWeight_shift_div (hm z) (η z)).mul_right
    (∏ j : Fin n, geometricMeanWeight (m (z.succAbove j)) (η (z.succAbove j)))
  have hcongr :
      (fun k : ℕ ↦
        geometricMeanWeight (m z) (η z + (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ)) *
          ∏ j : Fin n, geometricMeanWeight (m (z.succAbove j)) (η (z.succAbove j))) =
      fun k : ℕ ↦
        prodGeometricWeight m (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    ext k
    rw [prodGeometricWeight_add_singleSite z m η k]
    ring
  rw [hcongr] at h1
  have hval :
      geometricMeanWeight (m z) (η z) * Real.log (1 + m z) *
          ∏ j : Fin n, geometricMeanWeight (m (z.succAbove j)) (η (z.succAbove j)) =
        Real.log (1 + m z) * prodGeometricWeight m η := by
    rw [prodGeometricWeight_apply,
      Fin.prod_univ_succAbove (fun w ↦ geometricMeanWeight (m w) (η w)) z]
    ring
  rwa [hval] at h1

private lemma prodGeometricWeight_hop_eq_sub {N : ℕ} (m : Fin N → ℝ)
    {x y : Fin N} (hxy : x ≠ y) (η : Fin N → ℕ) (r : ℕ) :
    prodGeometricWeight m (η + r • siteDelta x - r • siteDelta y) =
      prodGeometricWeight m (η - r • siteDelta y) * (m x / (1 + m x)) ^ r := by
  rw [prodGeometricWeight_apply, prodGeometricWeight_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hx1 : (η + r • siteDelta x - r • siteDelta y) x = η x + r := by
    simp [siteDelta_apply_self, siteDelta_apply_ne hxy]
  have hx2 : (η - r • siteDelta y) x = η x := by
    simp [siteDelta_apply_ne hxy]
  have hrest :
      (∏ z ∈ Finset.univ.erase x,
        geometricMeanWeight (m z) ((η + r • siteDelta x - r • siteDelta y) z)) =
      ∏ z ∈ Finset.univ.erase x, geometricMeanWeight (m z) ((η - r • siteDelta y) z) := by
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    have hcoord : (η + r • siteDelta x - r • siteDelta y) z = (η - r • siteDelta y) z := by
      simp [siteDelta_apply_ne hzx]
    rw [hcoord]
  rw [hx1, hx2, hrest, geometricMeanWeight_apply, geometricMeanWeight_apply, pow_add]
  ring

private lemma hasSum_prodGeometricWeight_diagExit {n : ℕ} (x : Fin (n + 1))
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (∏ z : Fin (n + 1), lam z ^ η z) *
          (prodGeometricWeight m η * ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)))
      ((2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
        prodGeometricMGF m lam) := by
  have hφ : HasSum (fun k₀ : ℕ ↦
      (geometricMeanWeight (m x) k₀ * ∑ r ∈ Finset.Icc 1 k₀, (2 : ℝ) / (r : ℝ)) * lam x ^ k₀)
      ((2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
        geometricMGF (m x) (lam x)) := by
    have hs := (hasSum_geometricMeanWeight_mul_pow_mul_harmonic
      (hm x) (hlam0 x) (hlam1 x)).mul_left 2
    have hcongr :
        (fun k₀ : ℕ ↦ 2 * ((geometricMeanWeight (m x) k₀ * lam x ^ k₀) *
          ∑ r ∈ Finset.Icc 1 k₀, (1 : ℝ) / (r : ℝ))) =
        fun k₀ : ℕ ↦
          (geometricMeanWeight (m x) k₀ * ∑ r ∈ Finset.Icc 1 k₀, (2 : ℝ) / (r : ℝ)) *
            lam x ^ k₀ := by
      ext k₀
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hcongr] at hs
    convert hs using 1
    ring
  have hmain := hasSum_prodGeometricWeight_singleSite x hm hlam0 hlam1
    (fun k₀ ↦ mul_nonneg (geometricMeanWeight_nonneg (hm x) k₀)
      (Finset.sum_nonneg fun r _ ↦ by positivity)) hφ
  have hval :
      ((2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
        geometricMGF (m x) (lam x)) *
        ∏ j : Fin n, geometricMGF (m (x.succAbove j)) (lam (x.succAbove j)) =
      (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
        prodGeometricMGF m lam := by
    rw [prodGeometricMGF_apply, Fin.prod_univ_succAbove (fun z ↦ geometricMGF (m z) (lam z)) x]
    ring
  rw [hval] at hmain
  refine hmain.congr_fun fun η ↦ ?_
  rw [prodGeometricWeight_apply,
    Fin.prod_univ_succAbove (fun z ↦ geometricMeanWeight (m z) (η z)) x]
  ring

private lemma hasSum_prodGeometricWeight_exitIn {n : ℕ} (x : Fin (n + 1))
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (∏ z : Fin (n + 1), lam z ^ η z) *
          ∑' k : ℕ, prodGeometricWeight m (η + (k + 1) • siteDelta x) *
            (1 / ((k + 1 : ℕ) : ℝ)))
      (Real.log (1 + m x) * prodGeometricMGF m lam) := by
  have hφ : HasSum (fun k₀ : ℕ ↦
      (∑' k : ℕ, geometricMeanWeight (m x) (k₀ + (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ))) *
        lam x ^ k₀) (Real.log (1 + m x) * geometricMGF (m x) (lam x)) :=
    (hasSum_geometricMeanWeight_mul_pow_tsum_shift (hm x) (hlam0 x) (hlam1 x)).congr_fun
      fun _ ↦ mul_comm _ _
  have hmain := hasSum_prodGeometricWeight_singleSite x hm hlam0 hlam1
    (fun k₀ ↦ tsum_nonneg fun k ↦
      mul_nonneg (geometricMeanWeight_nonneg (hm x) _) (by positivity)) hφ
  have hval :
      (Real.log (1 + m x) * geometricMGF (m x) (lam x)) *
        ∏ j : Fin n, geometricMGF (m (x.succAbove j)) (lam (x.succAbove j)) =
      Real.log (1 + m x) * prodGeometricMGF m lam := by
    rw [prodGeometricMGF_apply, Fin.prod_univ_succAbove (fun z ↦ geometricMGF (m z) (lam z)) x]
    ring
  rw [hval] at hmain
  refine hmain.congr_fun fun η ↦ ?_
  congr 1
  simp_rw [prodGeometricWeight_add_singleSite x m η]
  rw [← tsum_mul_right]
  refine tsum_congr fun k ↦ by ring

private lemma hasSum_prodGeometricWeight_createIn {n : ℕ} (x : Fin (n + 1))
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlamβ : lam x < (1 + reservoirDensity β) / reservoirDensity β) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (∏ z : Fin (n + 1), lam z ^ η z) *
          ∑ r ∈ Finset.Icc 1 (η x), prodGeometricWeight m (η - r • siteDelta x) *
            (β ^ r / (r : ℝ)))
      ((Real.log (1 + reservoirDensity β) +
        Real.log (geometricMGF (reservoirDensity β) (lam x))) * prodGeometricMGF m lam) := by
  have hφ : HasSum (fun k₀ : ℕ ↦
      (∑ r ∈ Finset.Icc 1 k₀, geometricMeanWeight (m x) (k₀ - r) * (β ^ r / (r : ℝ))) *
        lam x ^ k₀)
      ((Real.log (1 + reservoirDensity β) +
        Real.log (geometricMGF (reservoirDensity β) (lam x))) * geometricMGF (m x) (lam x)) :=
    (hasSum_geometricMeanWeight_sub_mul_pow_div
      (hm x) hβ0 hβ1 (hlam0 x) (hlam1 x) hlamβ).congr_fun fun _ ↦ mul_comm _ _
  have hmain := hasSum_prodGeometricWeight_singleSite x hm hlam0 hlam1
    (fun k₀ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (geometricMeanWeight_nonneg (hm x) _)
      (by positivity)) hφ
  have hval :
      ((Real.log (1 + reservoirDensity β) +
        Real.log (geometricMGF (reservoirDensity β) (lam x))) * geometricMGF (m x) (lam x)) *
        ∏ j : Fin n, geometricMGF (m (x.succAbove j)) (lam (x.succAbove j)) =
      (Real.log (1 + reservoirDensity β) +
        Real.log (geometricMGF (reservoirDensity β) (lam x))) * prodGeometricMGF m lam := by
    rw [prodGeometricMGF_apply, Fin.prod_univ_succAbove (fun z ↦ geometricMGF (m z) (lam z)) x]
    ring
  rw [hval] at hmain
  refine hmain.congr_fun fun η ↦ ?_
  congr 1
  simp_rw [prodGeometricWeight_sub_singleSite x m η]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma hasSum_prodGeometricWeight_hopIn {n : ℕ} {x y : Fin (n + 1)} (hxy : x ≠ y)
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 < m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z)
    (hlam_xy : lam y < (1 + m x) / m x) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (∏ z : Fin (n + 1), lam z ^ η z) *
          ∑ r ∈ Finset.Icc 1 (η y),
            prodGeometricWeight m (η + r • siteDelta x - r • siteDelta y) * (1 / (r : ℝ)))
      ((Real.log (1 + m x) + Real.log (geometricMGF (m x) (lam y))) * prodGeometricMGF m lam) := by
  have h1mx : 0 < 1 + m x := by linarith [hm x]
  have hq0 : 0 < m x / (1 + m x) := div_pos (hm x) h1mx
  have hq1 : m x / (1 + m x) < 1 := by rw [div_lt_one h1mx]; linarith
  have hρ : reservoirDensity (m x / (1 + m x)) = m x :=
    reservoirDensity_div_one_add_self (hm x).le
  have hs := hasSum_prodGeometricWeight_createIn y (fun z ↦ (hm z).le) hlam0 hlam1
    hq0 hq1 (by rwa [hρ])
  rw [hρ] at hs
  refine hs.congr_fun fun η ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [prodGeometricWeight_hop_eq_sub m hxy η r]
  ring

/-! ## Section 2: Factored Stationarity Operators and Multivariate Generating Functions -/

/-- Left-hand side of the discrete harmonic stationarity equation on `n + 1` sites. -/
def discreteStationaryLHS {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ)
    (η : Fin (n + 1) → ℕ) : ℝ :=
  μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
    (∑ x : Fin (n + 1), ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)) +
    (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))

/-- Definitional characterization of `discreteStationaryLHS`. -/
theorem discreteStationaryLHS_def {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ) :
    discreteStationaryLHS βA βB μ = fun η : Fin (n + 1) → ℕ ↦
      μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin (n + 1), ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
  ext η; rw [discreteStationaryLHS]

@[simp]
theorem discreteStationaryLHS_apply {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ)
    (η : Fin (n + 1) → ℕ) :
    discreteStationaryLHS βA βB μ η =
      μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin (n + 1), ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
  rw [discreteStationaryLHS_def]

/-- Right-hand side of the discrete harmonic stationarity equation on `n + 1` sites. -/
def discreteStationaryRHS {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ)
    (η : Fin (n + 1) → ℕ) : ℝ :=
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  (∑ r ∈ Finset.Icc 1 (η x₀), μ (η - r • siteDelta x₀) * (βA ^ r / (r : ℝ))) +
  (∑' k : ℕ, μ (η + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
  (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
    μ (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
      (1 / (r : ℝ))) +
  (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
    μ (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
      (1 / (r : ℝ))) +
  (∑ r ∈ Finset.Icc 1 (η xN), μ (η - r • siteDelta xN) * (βB ^ r / (r : ℝ))) +
  (∑' k : ℕ, μ (η + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ)))

/-- Definitional characterization of `discreteStationaryRHS`. -/
theorem discreteStationaryRHS_def {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ) :
    discreteStationaryRHS βA βB μ = fun η : Fin (n + 1) → ℕ ↦
      let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      (∑ r ∈ Finset.Icc 1 (η x₀), μ (η - r • siteDelta x₀) * (βA ^ r / (r : ℝ))) +
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
      (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
        μ (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (r : ℝ))) +
      (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
        μ (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
          (1 / (r : ℝ))) +
      (∑ r ∈ Finset.Icc 1 (η xN), μ (η - r • siteDelta xN) * (βB ^ r / (r : ℝ))) +
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ))) := by
  ext η; rw [discreteStationaryRHS]

@[simp]
theorem discreteStationaryRHS_apply {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ)
    (η : Fin (n + 1) → ℕ) :
    discreteStationaryRHS βA βB μ η =
      let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      (∑ r ∈ Finset.Icc 1 (η x₀), μ (η - r • siteDelta x₀) * (βA ^ r / (r : ℝ))) +
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
      (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
        μ (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (r : ℝ))) +
      (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
        μ (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
          (1 / (r : ℝ))) +
      (∑ r ∈ Finset.Icc 1 (η xN), μ (η - r • siteDelta xN) * (βB ^ r / (r : ℝ))) +
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ))) := by
  rw [discreteStationaryRHS_def]

/-- Equivalence between `IsDiscreteStationary (n + 1)` and equality of `discreteStationaryLHS`
and `discreteStationaryRHS`. -/
theorem isDiscreteStationary_succ_iff_eq {n : ℕ} (βA βB : ℝ) (μ : (Fin (n + 1) → ℕ) → ℝ) :
    IsDiscreteStationary (n + 1) (Nat.succ_pos n) βA βB μ ↔
      discreteStationaryLHS βA βB μ = discreteStationaryRHS βA βB μ := by
  rw [isDiscreteStationary_def, funext_iff]
  refine forall_congr' fun η ↦ ?_
  rw [discreteStationaryLHS_apply, discreteStationaryRHS_apply]
  rfl

/-- Nonnegativity of `discreteStationaryLHS` for nonnegative weights `μ` and `0 ≤ βA, βB`. -/
lemma discreteStationaryLHS_nonneg {n : ℕ} {βA βB : ℝ} (hβA0 : 0 ≤ βA) (hβB0 : 0 ≤ βB)
    {μ : (Fin (n + 1) → ℕ) → ℝ} (hμ : ∀ ζ, 0 ≤ μ ζ) (η : Fin (n + 1) → ℕ) :
    0 ≤ discreteStationaryLHS βA βB μ η := by
  rw [discreteStationaryLHS_apply]
  have hA : 0 ≤ ∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ ∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  exact mul_nonneg (hμ η) (by positivity)

/-- Nonnegativity of `discreteStationaryRHS` for nonnegative weights `μ` and `0 ≤ βA, βB`. -/
lemma discreteStationaryRHS_nonneg {n : ℕ} {βA βB : ℝ} (hβA0 : 0 ≤ βA) (hβB0 : 0 ≤ βB)
    {μ : (Fin (n + 1) → ℕ) → ℝ} (hμ : ∀ ζ, 0 ≤ μ ζ) (η : Fin (n + 1) → ℕ) :
    0 ≤ discreteStationaryRHS βA βB μ η := by
  rw [discreteStationaryRHS_apply]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (by positivity)
  · exact tsum_nonneg fun _ ↦ mul_nonneg (hμ _) (by positivity)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (by positivity)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (by positivity)
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (by positivity)
  · exact tsum_nonneg fun _ ↦ mul_nonneg (hμ _) (by positivity)

/-- Pointwise domination `discreteStationaryLHS βA βB μ₁ η ≤ c * discreteStationaryLHS βA βB μ₂ η`
when `μ₁ ≤ c * μ₂`. -/
lemma discreteStationaryLHS_le_mul {n : ℕ} {βA βB c : ℝ} (hβA0 : 0 ≤ βA) (hβB0 : 0 ≤ βB)
    {μ₁ μ₂ : (Fin (n + 1) → ℕ) → ℝ} (hμ : ∀ ζ, μ₁ ζ ≤ c * μ₂ ζ) (η : Fin (n + 1) → ℕ) :
    discreteStationaryLHS βA βB μ₁ η ≤ c * discreteStationaryLHS βA βB μ₂ η := by
  rw [discreteStationaryLHS_apply, discreteStationaryLHS_apply]
  have hA : 0 ≤ ∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ ∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  have hfac : 0 ≤ (∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
      (∑ x : Fin (n + 1), ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)) +
      (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by positivity
  calc
    μ₁ η * _ ≤ (c * μ₂ η) * _ := mul_le_mul_of_nonneg_right (hμ η) hfac
    _ = c * (μ₂ η * _) := by ring

/-- Pointwise domination `discreteStationaryRHS βA βB μ₁ η ≤ c * discreteStationaryRHS βA βB μ₂ η`
when `0 ≤ μ₁ ≤ c * μ₂` and the boundary exit series of `μ₂` converge. -/
lemma discreteStationaryRHS_le_mul {n : ℕ} {βA βB c : ℝ} (hβA0 : 0 ≤ βA) (hβB0 : 0 ≤ βB)
    {μ₁ μ₂ : (Fin (n + 1) → ℕ) → ℝ} (hμ_nn : ∀ ζ, 0 ≤ μ₁ ζ) (hμ : ∀ ζ, μ₁ ζ ≤ c * μ₂ ζ)
    {η : Fin (n + 1) → ℕ}
    (hsum₂ : ∀ z : Fin (n + 1),
      Summable fun k : ℕ ↦ c * (μ₂ (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)))) :
    discreteStationaryRHS βA βB μ₁ η ≤ c * discreteStationaryRHS βA βB μ₂ η := by
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hts : ∀ z : Fin (n + 1),
      (∑' k : ℕ, μ₁ (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ))) ≤
      c * ∑' k : ℕ, μ₂ (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro z
    have hle_k : ∀ k : ℕ, μ₁ (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
        c * (μ₂ (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ))) := fun k ↦ by
      have h := mul_le_mul_of_nonneg_right (hμ (η + (k + 1) • siteDelta z))
        (by positivity : 0 ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
      linarith
    have hs₁ : Summable fun k : ℕ ↦
        μ₁ (η + (k + 1) • siteDelta z) * (1 / ((k + 1 : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hμ_nn _) (by positivity)) hle_k (hsum₂ z)
    rw [← tsum_mul_left]
    exact hs₁.tsum_le_tsum hle_k (hsum₂ z)
  have h1 : (∑ r ∈ Finset.Icc 1 (η x₀), μ₁ (η - r • siteDelta x₀) * (βA ^ r / (r : ℝ))) ≤
      c * ∑ r ∈ Finset.Icc 1 (η x₀), μ₂ (η - r • siteDelta x₀) * (βA ^ r / (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hμ (η - r • siteDelta x₀))
      (by positivity : 0 ≤ βA ^ r / (r : ℝ))
    linarith
  have h5 : (∑ r ∈ Finset.Icc 1 (η xN), μ₁ (η - r • siteDelta xN) * (βB ^ r / (r : ℝ))) ≤
      c * ∑ r ∈ Finset.Icc 1 (η xN), μ₂ (η - r • siteDelta xN) * (βB ^ r / (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hμ (η - r • siteDelta xN))
      (by positivity : 0 ≤ βB ^ r / (r : ℝ))
    linarith
  have h3 : (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
        μ₁ (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (r : ℝ))) ≤
      c * ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
        μ₂ (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (r : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (hμ (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩))
      (by positivity : 0 ≤ (1 : ℝ) / (r : ℝ))
    linarith
  have h4 : (∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
        μ₁ (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
          (1 / (r : ℝ))) ≤
      c * ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
        μ₂ (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
          (1 / (r : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (hμ (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩))
      (by positivity : 0 ≤ (1 : ℝ) / (r : ℝ))
    linarith
  have h2 := hts x₀
  have h6 := hts xN
  rw [discreteStationaryRHS_apply, discreteStationaryRHS_apply]
  linarith

/-- Generating-function sum corresponding to `discreteStationaryLHS` evaluated against
`prodGeometricWeight m`. -/
def prodGeometricStationaryLHSMGF {n : ℕ} (βA βB : ℝ) (m lam : Fin (n + 1) → ℝ) : ℝ :=
  (Real.log (1 + reservoirDensity βA) +
    (∑ x : Fin (n + 1), (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x)))) +
    Real.log (1 + reservoirDensity βB)) * prodGeometricMGF m lam

/-- Definitional characterization of `prodGeometricStationaryLHSMGF`. -/
theorem prodGeometricStationaryLHSMGF_def {n : ℕ} (βA βB : ℝ) (m lam : Fin (n + 1) → ℝ) :
    prodGeometricStationaryLHSMGF βA βB m lam =
      (Real.log (1 + reservoirDensity βA) +
        (∑ x : Fin (n + 1),
          (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x)))) +
        Real.log (1 + reservoirDensity βB)) * prodGeometricMGF m lam := by
  rw [prodGeometricStationaryLHSMGF]

@[simp]
theorem prodGeometricStationaryLHSMGF_apply {n : ℕ} (βA βB : ℝ) (m lam : Fin (n + 1) → ℝ) :
    prodGeometricStationaryLHSMGF βA βB m lam =
      (Real.log (1 + reservoirDensity βA) +
        (∑ x : Fin (n + 1),
          (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x)))) +
        Real.log (1 + reservoirDensity βB)) * prodGeometricMGF m lam := by
  rw [prodGeometricStationaryLHSMGF_def]

/-- Generating-function sum corresponding to `discreteStationaryRHS` evaluated against
`prodGeometricWeight m`. -/
def prodGeometricStationaryRHSMGF {n : ℕ} (βA βB : ℝ) (m lam : Fin (n + 1) → ℝ) : ℝ :=
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  ((Real.log (1 + reservoirDensity βA) +
      Real.log (geometricMGF (reservoirDensity βA) (lam x₀))) +
    Real.log (1 + m x₀) +
    (∑ x : Fin n, (Real.log (1 + m ⟨x.val, by omega⟩) +
      Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩)))) +
    (∑ x : Fin n, (Real.log (1 + m ⟨x.val + 1, by omega⟩) +
      Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩)))) +
    (Real.log (1 + reservoirDensity βB) +
      Real.log (geometricMGF (reservoirDensity βB) (lam xN))) +
    Real.log (1 + m xN)) * prodGeometricMGF m lam

/-- Definitional characterization of `prodGeometricStationaryRHSMGF`. -/
theorem prodGeometricStationaryRHSMGF_def {n : ℕ} (βA βB : ℝ) (m lam : Fin (n + 1) → ℝ) :
    prodGeometricStationaryRHSMGF βA βB m lam =
      let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      ((Real.log (1 + reservoirDensity βA) +
          Real.log (geometricMGF (reservoirDensity βA) (lam x₀))) +
        Real.log (1 + m x₀) +
        (∑ x : Fin n, (Real.log (1 + m ⟨x.val, by omega⟩) +
          Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩)))) +
        (∑ x : Fin n, (Real.log (1 + m ⟨x.val + 1, by omega⟩) +
          Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩)))) +
        (Real.log (1 + reservoirDensity βB) +
          Real.log (geometricMGF (reservoirDensity βB) (lam xN))) +
        Real.log (1 + m xN)) * prodGeometricMGF m lam := by
  rw [prodGeometricStationaryRHSMGF]

@[simp]
theorem prodGeometricStationaryRHSMGF_apply {n : ℕ} (βA βB : ℝ) (m lam : Fin (n + 1) → ℝ) :
    prodGeometricStationaryRHSMGF βA βB m lam =
      let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      ((Real.log (1 + reservoirDensity βA) +
          Real.log (geometricMGF (reservoirDensity βA) (lam x₀))) +
        Real.log (1 + m x₀) +
        (∑ x : Fin n, (Real.log (1 + m ⟨x.val, by omega⟩) +
          Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩)))) +
        (∑ x : Fin n, (Real.log (1 + m ⟨x.val + 1, by omega⟩) +
          Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩)))) +
        (Real.log (1 + reservoirDensity βB) +
          Real.log (geometricMGF (reservoirDensity βB) (lam xN))) +
        Real.log (1 + m xN)) * prodGeometricMGF m lam := by
  rw [prodGeometricStationaryRHSMGF_def]

/-- Generating function of `discreteStationaryLHS` evaluated on `prodGeometricWeight m`. -/
lemma hasSum_prodGeometricWeight_discreteStationaryLHS {n : ℕ} {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβA1 : βA < 1) (hβB0 : 0 < βB) (hβB1 : βB < 1)
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        discreteStationaryLHS βA βB (prodGeometricWeight m) η * ∏ z : Fin (n + 1), lam z ^ η z)
      (prodGeometricStationaryLHSMGF βA βB m lam) := by
  have hβA_abs : |βA| < 1 := by rwa [abs_of_pos hβA0]
  have hβB_abs : |βB| < 1 := by rwa [abs_of_pos hβB0]
  have h1A : (1 - βA)⁻¹ = 1 + reservoirDensity βA := by
    have h1 : 1 - βA ≠ 0 := (sub_pos.mpr hβA1).ne'
    rw [reservoirDensity_apply]; field_simp [h1]; ring
  have h1B : (1 - βB)⁻¹ = 1 + reservoirDensity βB := by
    have h1 : 1 - βB ≠ 0 := (sub_pos.mpr hβB1).ne'
    rw [reservoirDensity_apply]; field_simp [h1]; ring
  have hsumA : (∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      Real.log (1 + reservoirDensity βA) := by
    rw [(hasSum_pow_succ_div_log_of_abs_lt_one hβA_abs).tsum_eq, h1A]
  have hsumB : (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      Real.log (1 + reservoirDensity βB) := by
    rw [(hasSum_pow_succ_div_log_of_abs_lt_one hβB_abs).tsum_eq, h1B]
  have hbase := hasSum_prodGeometricWeight_mul_prod_pow hm hlam0 hlam1
  have hL1 : HasSum (fun η : Fin (n + 1) → ℕ ↦
      (∏ z : Fin (n + 1), lam z ^ η z) *
        (prodGeometricWeight m η * ∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
      (Real.log (1 + reservoirDensity βA) * prodGeometricMGF m lam) := by
    have hs := hbase.mul_left (Real.log (1 + reservoirDensity βA))
    refine hs.congr_fun fun η ↦ ?_
    rw [hsumA]
    ring
  have hL3 : HasSum (fun η : Fin (n + 1) → ℕ ↦
      (∏ z : Fin (n + 1), lam z ^ η z) *
        (prodGeometricWeight m η * ∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
      (Real.log (1 + reservoirDensity βB) * prodGeometricMGF m lam) := by
    have hs := hbase.mul_left (Real.log (1 + reservoirDensity βB))
    refine hs.congr_fun fun η ↦ ?_
    rw [hsumB]
    ring
  have hL2 : HasSum (fun η : Fin (n + 1) → ℕ ↦
      (∏ z : Fin (n + 1), lam z ^ η z) *
        (prodGeometricWeight m η *
          ∑ x : Fin (n + 1), ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)))
      (∑ x : Fin (n + 1),
        (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
          prodGeometricMGF m lam) := by
    have hs : HasSum (fun η : Fin (n + 1) → ℕ ↦
        ∑ x : Fin (n + 1), (∏ z : Fin (n + 1), lam z ^ η z) *
          (prodGeometricWeight m η * ∑ r ∈ Finset.Icc 1 (η x), (2 : ℝ) / (r : ℝ)))
        (∑ x : Fin (n + 1),
          (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
            prodGeometricMGF m lam) :=
      hasSum_sum fun (x : Fin (n + 1)) _ ↦
        hasSum_prodGeometricWeight_diagExit x hm hlam0 hlam1
    refine hs.congr_fun fun η ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have htot := (hL1.add hL2).add hL3
  rw [prodGeometricStationaryLHSMGF_apply]
  have hrhs :
      (Real.log (1 + reservoirDensity βA) * prodGeometricMGF m lam +
        ∑ x : Fin (n + 1),
          (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x))) *
            prodGeometricMGF m lam) +
        Real.log (1 + reservoirDensity βB) * prodGeometricMGF m lam =
      (Real.log (1 + reservoirDensity βA) +
        (∑ x : Fin (n + 1), (2 * Real.log (1 + m x) + 2 * Real.log (geometricMGF (m x) (lam x)))) +
        Real.log (1 + reservoirDensity βB)) * prodGeometricMGF m lam := by
    rw [← Finset.sum_mul]; ring
  rw [hrhs] at htot
  refine htot.congr_fun fun η ↦ ?_
  rw [discreteStationaryLHS_apply, hsumA, hsumB]; ring

/-- Summability of the generating-function series of `discreteStationaryLHS`. -/
lemma summable_prodGeometricWeight_discreteStationaryLHS {n : ℕ} {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβA1 : βA < 1) (hβB0 : 0 < βB) (hβB1 : βB < 1)
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 ≤ m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z) :
    Summable fun η : Fin (n + 1) → ℕ ↦
      discreteStationaryLHS βA βB (prodGeometricWeight m) η * ∏ z : Fin (n + 1), lam z ^ η z :=
  (hasSum_prodGeometricWeight_discreteStationaryLHS hβA0 hβA1 hβB0 hβB1 hm hlam0 hlam1).summable

/-- Generating function of `discreteStationaryRHS` evaluated on `prodGeometricWeight m`. -/
lemma hasSum_prodGeometricWeight_discreteStationaryRHS {n : ℕ} {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβA1 : βA < 1) (hβB0 : 0 < βB) (hβB1 : βB < 1)
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 < m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z)
    (hlamA : lam ⟨0, Nat.succ_pos n⟩ < (1 + reservoirDensity βA) / reservoirDensity βA)
    (hlamB : lam ⟨n, Nat.lt_succ_self n⟩ < (1 + reservoirDensity βB) / reservoirDensity βB)
    (hlam_adj : ∀ x : Fin n,
      lam ⟨x.val + 1, by omega⟩ < (1 + m ⟨x.val, by omega⟩) / m ⟨x.val, by omega⟩ ∧
      lam ⟨x.val, by omega⟩ < (1 + m ⟨x.val + 1, by omega⟩) / m ⟨x.val + 1, by omega⟩) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        discreteStationaryRHS βA βB (prodGeometricWeight m) η * ∏ z : Fin (n + 1), lam z ^ η z)
      (prodGeometricStationaryRHSMGF βA βB m lam) := by
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hR1 := hasSum_prodGeometricWeight_createIn x₀ (fun z ↦ (hm z).le) hlam0 hlam1
    hβA0 hβA1 hlamA
  have hR2 := hasSum_prodGeometricWeight_exitIn x₀ (fun z ↦ (hm z).le) hlam0 hlam1
  have hR5 := hasSum_prodGeometricWeight_createIn xN (fun z ↦ (hm z).le) hlam0 hlam1
    hβB0 hβB1 hlamB
  have hR6 := hasSum_prodGeometricWeight_exitIn xN (fun z ↦ (hm z).le) hlam0 hlam1
  have hR3 : HasSum (fun η : Fin (n + 1) → ℕ ↦
      (∏ z : Fin (n + 1), lam z ^ η z) *
        ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
          prodGeometricWeight m
            (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
            (1 / (r : ℝ)))
      (∑ x : Fin n,
        (Real.log (1 + m ⟨x.val, by omega⟩) +
          Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩))) *
          prodGeometricMGF m lam) := by
    have hs : HasSum (fun η : Fin (n + 1) → ℕ ↦
        ∑ x : Fin n, (∏ z : Fin (n + 1), lam z ^ η z) *
          ∑ r ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
            prodGeometricWeight m
              (η + r • siteDelta ⟨x.val, by omega⟩ - r • siteDelta ⟨x.val + 1, by omega⟩) *
              (1 / (r : ℝ)))
        (∑ x : Fin n,
          (Real.log (1 + m ⟨x.val, by omega⟩) +
            Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩))) *
            prodGeometricMGF m lam) :=
      hasSum_sum fun (x : Fin n) _ ↦
        hasSum_prodGeometricWeight_hopIn (x := ⟨x.val, by omega⟩) (y := ⟨x.val + 1, by omega⟩)
          (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)
          hm hlam0 hlam1 (hlam_adj x).1
    refine hs.congr_fun fun η ↦ by rw [Finset.mul_sum]
  have hR4 : HasSum (fun η : Fin (n + 1) → ℕ ↦
      (∏ z : Fin (n + 1), lam z ^ η z) *
        ∑ x : Fin n, ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
          prodGeometricWeight m
            (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
            (1 / (r : ℝ)))
      (∑ x : Fin n,
        (Real.log (1 + m ⟨x.val + 1, by omega⟩) +
          Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩))) *
          prodGeometricMGF m lam) := by
    have hs : HasSum (fun η : Fin (n + 1) → ℕ ↦
        ∑ x : Fin n, (∏ z : Fin (n + 1), lam z ^ η z) *
          ∑ r ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
            prodGeometricWeight m
              (η + r • siteDelta ⟨x.val + 1, by omega⟩ - r • siteDelta ⟨x.val, by omega⟩) *
              (1 / (r : ℝ)))
        (∑ x : Fin n,
          (Real.log (1 + m ⟨x.val + 1, by omega⟩) +
            Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩))) *
            prodGeometricMGF m lam) :=
      hasSum_sum fun (x : Fin n) _ ↦
        hasSum_prodGeometricWeight_hopIn (x := ⟨x.val + 1, by omega⟩) (y := ⟨x.val, by omega⟩)
          (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)
          hm hlam0 hlam1 (hlam_adj x).2
    refine hs.congr_fun fun η ↦ by rw [Finset.mul_sum]
  have htot := (((hR1.add hR2).add hR3).add hR4).add (hR5.add hR6)
  have hrhs :
      ((((Real.log (1 + reservoirDensity βA) +
            Real.log (geometricMGF (reservoirDensity βA) (lam x₀))) * prodGeometricMGF m lam +
          Real.log (1 + m x₀) * prodGeometricMGF m lam +
          ∑ x : Fin n, (Real.log (1 + m ⟨x.val, by omega⟩) +
            Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩))) *
            prodGeometricMGF m lam) +
          ∑ x : Fin n, (Real.log (1 + m ⟨x.val + 1, by omega⟩) +
            Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩))) *
            prodGeometricMGF m lam) +
        ((Real.log (1 + reservoirDensity βB) +
            Real.log (geometricMGF (reservoirDensity βB) (lam xN))) * prodGeometricMGF m lam +
          Real.log (1 + m xN) * prodGeometricMGF m lam)) =
      prodGeometricStationaryRHSMGF βA βB m lam := by
    rw [prodGeometricStationaryRHSMGF_apply]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hrhs] at htot
  refine htot.congr_fun fun η ↦ ?_
  rw [discreteStationaryRHS_apply]; ring

/-- Summability of the generating-function series of `discreteStationaryRHS`. -/
lemma summable_prodGeometricWeight_discreteStationaryRHS {n : ℕ} {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβA1 : βA < 1) (hβB0 : 0 < βB) (hβB1 : βB < 1)
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 < m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z)
    (hlamA : lam ⟨0, Nat.succ_pos n⟩ < (1 + reservoirDensity βA) / reservoirDensity βA)
    (hlamB : lam ⟨n, Nat.lt_succ_self n⟩ < (1 + reservoirDensity βB) / reservoirDensity βB)
    (hlam_adj : ∀ x : Fin n,
      lam ⟨x.val + 1, by omega⟩ < (1 + m ⟨x.val, by omega⟩) / m ⟨x.val, by omega⟩ ∧
      lam ⟨x.val, by omega⟩ < (1 + m ⟨x.val + 1, by omega⟩) / m ⟨x.val + 1, by omega⟩) :
    Summable fun η : Fin (n + 1) → ℕ ↦
      discreteStationaryRHS βA βB (prodGeometricWeight m) η * ∏ z : Fin (n + 1), lam z ^ η z :=
  (hasSum_prodGeometricWeight_discreteStationaryRHS hβA0 hβA1 hβB0 hβB1 hm hlam0 hlam1
    hlamA hlamB hlam_adj).summable

/-! ## Section 3: Multivariate Stationarity Difference and Fubini Slice Cancellation -/

/-- Left-neighbor mean parameter `m_{x-1}` with left boundary condition `m_0 = ρA`. -/
def leftNeighborParam {n : ℕ} (ρA : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin (n + 1)) : ℝ :=
  if x.val = 0 then ρA
  else m ⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le x.val 1) x.isLt⟩

/-- Definitional characterization of `leftNeighborParam`. -/
theorem leftNeighborParam_def {n : ℕ} (ρA : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    leftNeighborParam ρA m x =
      if x.val = 0 then ρA
      else m ⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le x.val 1) x.isLt⟩ := by
  rw [leftNeighborParam]

@[simp]
theorem leftNeighborParam_zero {n : ℕ} (ρA : ℝ) (m : Fin (n + 1) → ℝ) :
    leftNeighborParam ρA m 0 = ρA := by
  rw [leftNeighborParam_def]
  simp

@[simp]
theorem leftNeighborParam_succ {n : ℕ} (ρA : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin n) :
    leftNeighborParam ρA m x.succ = m x.castSucc := by
  rw [leftNeighborParam_def]
  simp
  rfl

/-- Right-neighbor mean parameter `m_{x+1}` with right boundary condition `m_{n+1} = ρB`. -/
def rightNeighborParam {n : ℕ} (ρB : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin (n + 1)) : ℝ :=
  if hxN : x.val + 1 = n + 1 then ρB
  else m ⟨x.val + 1, Nat.lt_of_le_of_ne x.isLt hxN⟩

/-- Definitional characterization of `rightNeighborParam`. -/
theorem rightNeighborParam_def {n : ℕ} (ρB : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    rightNeighborParam ρB m x =
      if hxN : x.val + 1 = n + 1 then ρB
      else m ⟨x.val + 1, Nat.lt_of_le_of_ne x.isLt hxN⟩ := by
  rw [rightNeighborParam]

@[simp]
theorem rightNeighborParam_last {n : ℕ} (ρB : ℝ) (m : Fin (n + 1) → ℝ) :
    rightNeighborParam ρB m (Fin.last n) = ρB := by
  rw [rightNeighborParam_def]
  simp

@[simp]
theorem rightNeighborParam_castSucc {n : ℕ} (ρB : ℝ) (m : Fin (n + 1) → ℝ) (x : Fin n) :
    rightNeighborParam ρB m x.castSucc = m x.succ := by
  rw [rightNeighborParam_def]
  have hne : x.castSucc.val + 1 ≠ n + 1 := by simp [Nat.ne_of_lt x.isLt]
  simp only [hne, ↓reduceDIte]
  rfl

/-- Telescoping sum representation of the stationarity generating-function difference. -/
lemma prodGeometricStationaryRHSMGF_sub_LHSMGF {n : ℕ} (βA βB : ℝ)
    (m lam : Fin (n + 1) → ℝ) :
    prodGeometricStationaryRHSMGF βA βB m lam - prodGeometricStationaryLHSMGF βA βB m lam =
      ∑ x : Fin (n + 1),
        (Real.log (geometricMGF (leftNeighborParam (reservoirDensity βA) m x) (lam x)) -
          2 * Real.log (geometricMGF (m x) (lam x)) +
          Real.log (geometricMGF (rightNeighborParam (reservoirDensity βB) m x) (lam x))) *
          prodGeometricMGF m lam := by
  rw [prodGeometricStationaryRHSMGF_apply, prodGeometricStationaryLHSMGF_apply]
  let ρA := reservoirDensity βA
  let ρB := reservoirDensity βB
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let xN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have h1 : Real.log (1 + m x₀) + (∑ x : Fin n, Real.log (1 + m ⟨x.val + 1, by omega⟩)) =
      ∑ x : Fin (n + 1), Real.log (1 + m x) := by
    rw [Fin.sum_univ_succ]; dsimp only [x₀]; rfl
  have h2 : (∑ x : Fin n, Real.log (1 + m ⟨x.val, by omega⟩)) + Real.log (1 + m xN) =
      ∑ x : Fin (n + 1), Real.log (1 + m x) := by
    rw [Fin.sum_univ_castSucc]; dsimp only [xN]; rfl
  have h3 : Real.log (geometricMGF ρA (lam x₀)) +
      (∑ x : Fin n,
        Real.log (geometricMGF (m ⟨x.val, by omega⟩) (lam ⟨x.val + 1, by omega⟩))) =
      ∑ x : Fin (n + 1), Real.log (geometricMGF (leftNeighborParam ρA m x) (lam x)) := by
    rw [Fin.sum_univ_succ]
    simp only [x₀, leftNeighborParam_zero, leftNeighborParam_succ]
    rfl
  have h4 : (∑ x : Fin n,
        Real.log (geometricMGF (m ⟨x.val + 1, by omega⟩) (lam ⟨x.val, by omega⟩))) +
      Real.log (geometricMGF ρB (lam xN)) =
      ∑ x : Fin (n + 1), Real.log (geometricMGF (rightNeighborParam ρB m x) (lam x)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [xN, rightNeighborParam_last, rightNeighborParam_castSucc]
    rfl
  rw [← Finset.sum_mul, ← sub_mul]
  congr 1
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only [ρA, ρB, x₀, xN] at h1 h2 h3 h4 ⊢
  have hsum2 : (∑ x : Fin (n + 1), 2 * Real.log (1 + m x)) =
      2 * ∑ x : Fin (n + 1), Real.log (1 + m x) := by
    rw [← Finset.mul_sum]
  have hsum2g : (∑ x : Fin (n + 1), 2 * Real.log (geometricMGF (m x) (lam x))) =
      2 * ∑ x : Fin (n + 1), Real.log (geometricMGF (m x) (lam x)) := by
    rw [← Finset.mul_sum]
  have htwo : 2 * ∑ x : Fin (n + 1), Real.log (1 + m x) =
      (Real.log (1 + m ⟨0, Nat.succ_pos n⟩) +
        ∑ x : Fin n, Real.log (1 + m ⟨x.val + 1, by omega⟩)) +
      ((∑ x : Fin n, Real.log (1 + m ⟨x.val, by omega⟩)) +
        Real.log (1 + m ⟨n, Nat.lt_succ_self n⟩)) := by
    linarith [h1, h2]
  rw [hsum2, hsum2g, htwo, ← h3, ← h4]
  ring

/-- Multivariate stationarity generating-function difference identity for product geometric
weights. -/
theorem hasSum_prodGeometricWeight_stationary_diff {n : ℕ} {βA βB : ℝ}
    (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    {m lam : Fin (n + 1) → ℝ} (hm : ∀ z, 0 < m z) (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + m z) / m z)
    (hlamA : lam ⟨0, Nat.succ_pos n⟩ < (1 + reservoirDensity βA) / reservoirDensity βA)
    (hlamB : lam ⟨n, Nat.lt_succ_self n⟩ < (1 + reservoirDensity βB) / reservoirDensity βB)
    (hlam_adj : ∀ x : Fin n,
      lam ⟨x.val + 1, by omega⟩ < (1 + m ⟨x.val, by omega⟩) / m ⟨x.val, by omega⟩ ∧
      lam ⟨x.val, by omega⟩ < (1 + m ⟨x.val + 1, by omega⟩) / m ⟨x.val + 1, by omega⟩) :
    HasSum (fun η : Fin (n + 1) → ℕ ↦
        (discreteStationaryRHS βA βB (prodGeometricWeight m) η -
          discreteStationaryLHS βA βB (prodGeometricWeight m) η) *
            ∏ z : Fin (n + 1), lam z ^ η z)
      (∑ x : Fin (n + 1),
        (Real.log (geometricMGF (leftNeighborParam (reservoirDensity βA) m x) (lam x)) -
          2 * Real.log (geometricMGF (m x) (lam x)) +
          Real.log (geometricMGF (rightNeighborParam (reservoirDensity βB) m x) (lam x))) *
          prodGeometricMGF m lam) := by
  have hR := hasSum_prodGeometricWeight_discreteStationaryRHS hβA0 (hβAB.trans hβB1)
    (hβA0.trans hβAB) hβB1 hm hlam0 hlam1 hlamA hlamB hlam_adj
  have hL := hasSum_prodGeometricWeight_discreteStationaryLHS hβA0 (hβAB.trans hβB1)
    (hβA0.trans hβAB) hβB1 (fun z ↦ (hm z).le) hlam0 hlam1
  have hdiff := hR.sub hL
  rw [prodGeometricStationaryRHSMGF_sub_LHSMGF] at hdiff
  refine hdiff.congr_fun fun η ↦ ?_
  ring

private lemma continuousOn_orderSimplex_geometricMGF {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 < ρA) (hρB0 : 0 < ρB) {lam : Fin (n + 1) → ℝ}
    (hlam0 : ∀ z, 0 ≤ lam z) (hlam1 : ∀ z, lam z < (1 + ρB) / ρB)
    {f : (Fin (n + 1) → ℝ) → ℝ} (z : Fin (n + 1))
    (hf : ContinuousOn f (orderSimplex (n + 1) ρA ρB))
    (hfb : ∀ m ∈ orderSimplex (n + 1) ρA ρB, f m ∈ Set.Icc ρA ρB) :
    ContinuousOn (fun m ↦ geometricMGF (f m) (lam z)) (orderSimplex (n + 1) ρA ρB) := by
  have hR_le : ∀ {u : ℝ}, 0 < u → u ≤ ρB → (1 + ρB) / ρB ≤ (1 + u) / u := fun hu0 huB ↦ by
    rw [div_le_div_iff₀ hρB0 hu0]; nlinarith
  intro m hm
  simp_rw [geometricMGF_def]
  have hpos : 0 < 1 + (1 - lam z) * f m :=
    one_add_one_sub_mul_pos (hρA0.le.trans (hfb m hm).1) (hlam0 z)
      (lt_of_lt_of_le (hlam1 z) (hR_le (lt_of_lt_of_le hρA0 (hfb m hm).1) (hfb m hm).2))
  have hinner : ContinuousWithinAt (fun m' ↦ 1 + (1 - lam z) * f m')
      (orderSimplex (n + 1) ρA ρB) m :=
    continuousWithinAt_const.add (continuousWithinAt_const.mul (hf m hm))
  exact hinner.inv₀ hpos.ne'

private lemma orderSimplex_geometricMGF_ne_zero {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 < ρA) (hρB0 : 0 < ρB) {lam : Fin (n + 1) → ℝ}
    (hlam0 : ∀ z, 0 ≤ lam z) (hlam1 : ∀ z, lam z < (1 + ρB) / ρB)
    {f : (Fin (n + 1) → ℝ) → ℝ} (z : Fin (n + 1))
    (hfb : ∀ m ∈ orderSimplex (n + 1) ρA ρB, f m ∈ Set.Icc ρA ρB) :
    ∀ m ∈ orderSimplex (n + 1) ρA ρB, geometricMGF (f m) (lam z) ≠ 0 := by
  have hR_le : ∀ {u : ℝ}, 0 < u → u ≤ ρB → (1 + ρB) / ρB ≤ (1 + u) / u := fun hu0 huB ↦ by
    rw [div_le_div_iff₀ hρB0 hu0]; nlinarith
  intro m hm
  rw [geometricMGF_def]
  exact (inv_pos.mpr (one_add_one_sub_mul_pos (hρA0.le.trans (hfb m hm).1) (hlam0 z)
    (lt_of_lt_of_le (hlam1 z)
      (hR_le (lt_of_lt_of_le hρA0 (hfb m hm).1) (hfb m hm).2)))).ne'

private lemma continuousOn_orderSimplex_prodGeometricMGF {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 < ρA) (hρB0 : 0 < ρB) {lam : Fin (n + 1) → ℝ}
    (hlam0 : ∀ z, 0 ≤ lam z) (hlam1 : ∀ z, lam z < (1 + ρB) / ρB) :
    ContinuousOn (fun m : Fin (n + 1) → ℝ ↦ prodGeometricMGF m lam)
      (orderSimplex (n + 1) ρA ρB) := by
  simp_rw [prodGeometricMGF_def]
  exact continuousOn_finsetProd Finset.univ fun z _ ↦
    continuousOn_orderSimplex_geometricMGF hρA0 hρB0 hlam0 hlam1 z
      (continuous_apply z).continuousOn (fun m hm ↦ hm.2 z)

private lemma continuousOn_orderSimplex_log1p {n : ℕ} {ρA ρB : ℝ} (hρA0 : 0 < ρA)
    (x : Fin (n + 1)) :
    ContinuousOn (fun m : Fin (n + 1) → ℝ ↦ Real.log (1 + m x))
      (orderSimplex (n + 1) ρA ρB) :=
  Real.continuousOn_log.comp (continuousOn_const.add (continuous_apply x).continuousOn)
    fun m hm ↦ ne_of_gt (by linarith [hρA0.le.trans (hm.2 x).1])

private lemma continuousOn_orderSimplex_log_geometricMGF {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 < ρA) (hρB0 : 0 < ρB) {lam : Fin (n + 1) → ℝ}
    (hlam0 : ∀ z, 0 ≤ lam z) (hlam1 : ∀ z, lam z < (1 + ρB) / ρB)
    (x z : Fin (n + 1)) :
    ContinuousOn (fun m : Fin (n + 1) → ℝ ↦ Real.log (geometricMGF (m x) (lam z)))
      (orderSimplex (n + 1) ρA ρB) :=
  Real.continuousOn_log.comp
    (continuousOn_orderSimplex_geometricMGF hρA0 hρB0 hlam0 hlam1 z
      (continuous_apply x).continuousOn (fun _ hm ↦ hm.2 x))
    (orderSimplex_geometricMGF_ne_zero hρA0 hρB0 hlam0 hlam1 z (fun _ hm ↦ hm.2 x))

private lemma continuousOn_orderSimplex_log_telescoping_term {n : ℕ}
    {βA βB : ℝ} (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    (x : Fin (n + 1)) {lam : Fin (n + 1) → ℝ} (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + reservoirDensity βB) / reservoirDensity βB) :
    let ρA := reservoirDensity βA
    let ρB := reservoirDensity βB
    ContinuousOn (fun m : Fin (n + 1) → ℝ ↦
      (Real.log (geometricMGF (leftNeighborParam ρA m x) (lam x)) -
        2 * Real.log (geometricMGF (m x) (lam x)) +
        Real.log (geometricMGF (rightNeighborParam ρB m x) (lam x))) *
        prodGeometricMGF m lam) (orderSimplex (n + 1) ρA ρB) := by
  intro ρA ρB
  have hρA0 : 0 < ρA := reservoirDensity_pos hβA0 (hβAB.trans hβB1)
  have hρB0 : 0 < ρB := reservoirDensity_pos (hβA0.trans hβAB) hβB1
  have hρAB : ρA < ρB := reservoirDensity_lt_of_lt hβAB hβB1
  have hleft_cont : ContinuousOn (fun m : Fin (n + 1) → ℝ ↦ leftNeighborParam ρA m x)
      (orderSimplex (n + 1) ρA ρB) := by
    simp_rw [leftNeighborParam_def]
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte]; exact continuousOn_const
    · simp only [hx0, ↓reduceIte]; exact (continuous_apply _).continuousOn
  have hleft_b : ∀ m ∈ orderSimplex (n + 1) ρA ρB,
      leftNeighborParam ρA m x ∈ Set.Icc ρA ρB := by
    intro m hm
    rw [leftNeighborParam_def]
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte]; exact Set.left_mem_Icc.mpr hρAB.le
    · simp only [hx0, ↓reduceIte]; exact hm.2 _
  have hright_cont : ContinuousOn (fun m : Fin (n + 1) → ℝ ↦ rightNeighborParam ρB m x)
      (orderSimplex (n + 1) ρA ρB) := by
    simp_rw [rightNeighborParam_def]
    by_cases hxN : x.val + 1 = n + 1
    · simp only [hxN, ↓reduceDIte]; exact continuousOn_const
    · simp only [hxN, ↓reduceDIte]; exact (continuous_apply _).continuousOn
  have hright_b : ∀ m ∈ orderSimplex (n + 1) ρA ρB,
      rightNeighborParam ρB m x ∈ Set.Icc ρA ρB := by
    intro m hm
    rw [rightNeighborParam_def]
    by_cases hxN : x.val + 1 = n + 1
    · simp only [hxN, ↓reduceDIte]; exact Set.right_mem_Icc.mpr hρAB.le
    · simp only [hxN, ↓reduceDIte]; exact hm.2 _
  have hprod_cont := continuousOn_orderSimplex_prodGeometricMGF hρA0 hρB0 hlam0 hlam1
  exact (((Real.continuousOn_log.comp
      (continuousOn_orderSimplex_geometricMGF hρA0 hρB0 hlam0 hlam1 x hleft_cont hleft_b)
      (orderSimplex_geometricMGF_ne_zero hρA0 hρB0 hlam0 hlam1 x hleft_b)).sub
    (continuousOn_const.mul
      (continuousOn_orderSimplex_log_geometricMGF hρA0 hρB0 hlam0 hlam1 x x))).add
    (Real.continuousOn_log.comp
      (continuousOn_orderSimplex_geometricMGF hρA0 hρB0 hlam0 hlam1 x hright_cont hright_b)
      (orderSimplex_geometricMGF_ne_zero hρA0 hρB0 hlam0 hlam1 x hright_b))).mul hprod_cont

/-- Integrability on `orderSimplex` of each coordinate-wise logarithmic telescoping term. -/
lemma integrableOn_orderSimplex_log_telescoping_term {n : ℕ}
    {βA βB : ℝ} (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    (x : Fin (n + 1)) {lam : Fin (n + 1) → ℝ} (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + reservoirDensity βB) / reservoirDensity βB) :
    let ρA := reservoirDensity βA
    let ρB := reservoirDensity βB
    IntegrableOn (fun m : Fin (n + 1) → ℝ ↦
      (Real.log (geometricMGF (leftNeighborParam ρA m x) (lam x)) -
        2 * Real.log (geometricMGF (m x) (lam x)) +
        Real.log (geometricMGF (rightNeighborParam ρB m x) (lam x))) *
        prodGeometricMGF m lam) (orderSimplex (n + 1) ρA ρB) volume :=
  (continuousOn_orderSimplex_log_telescoping_term hβA0 hβAB hβB1 x hlam0 hlam1).integrableOn_compact
    (isCompact_orderSimplex (n + 1) (reservoirDensity βA) (reservoirDensity βB))

/-- Integrability of `prodGeometricStationaryLHSMGF` on `orderSimplex (n + 1) ρA ρB`. -/
lemma integrableOn_orderSimplex_prodGeometricStationaryLHSMGF {n : ℕ}
    {βA βB : ℝ} (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    {lam : Fin (n + 1) → ℝ} (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + reservoirDensity βB) / reservoirDensity βB) :
    IntegrableOn (fun m ↦ prodGeometricStationaryLHSMGF βA βB m lam)
      (orderSimplex (n + 1) (reservoirDensity βA) (reservoirDensity βB)) volume := by
  set ρA := reservoirDensity βA
  set ρB := reservoirDensity βB
  have hρA0 : 0 < ρA := reservoirDensity_pos hβA0 (hβAB.trans hβB1)
  have hρB0 : 0 < ρB := reservoirDensity_pos (hβA0.trans hβAB) hβB1
  have hcont : ContinuousOn (fun m ↦ prodGeometricStationaryLHSMGF βA βB m lam)
      (orderSimplex (n + 1) ρA ρB) := by
    simp_rw [prodGeometricStationaryLHSMGF_def]
    have hlog1p := continuousOn_orderSimplex_log1p (n := n) (ρB := ρB) hρA0
    have hmgf := fun x ↦ continuousOn_orderSimplex_log_geometricMGF hρA0 hρB0 hlam0 hlam1 x x
    have hprod := continuousOn_orderSimplex_prodGeometricMGF hρA0 hρB0 hlam0 hlam1
    refine (((continuousOn_const.add (continuousOn_finsetSum Finset.univ fun x _ ↦
      (continuousOn_const.mul (hlog1p x)).add (continuousOn_const.mul (hmgf x)))).add
      continuousOn_const).mul hprod)
  exact hcont.integrableOn_compact (isCompact_orderSimplex (n + 1) ρA ρB)

/-- Integrability of `prodGeometricStationaryRHSMGF` on `orderSimplex (n + 1) ρA ρB`. -/
lemma integrableOn_orderSimplex_prodGeometricStationaryRHSMGF {n : ℕ}
    {βA βB : ℝ} (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    {lam : Fin (n + 1) → ℝ} (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + reservoirDensity βB) / reservoirDensity βB) :
    IntegrableOn (fun m ↦ prodGeometricStationaryRHSMGF βA βB m lam)
      (orderSimplex (n + 1) (reservoirDensity βA) (reservoirDensity βB)) volume := by
  set ρA := reservoirDensity βA
  set ρB := reservoirDensity βB
  have hρA0 : 0 < ρA := reservoirDensity_pos hβA0 (hβAB.trans hβB1)
  have hρB0 : 0 < ρB := reservoirDensity_pos (hβA0.trans hβAB) hβB1
  have hcont : ContinuousOn (fun m ↦ prodGeometricStationaryRHSMGF βA βB m lam)
      (orderSimplex (n + 1) ρA ρB) := by
    simp_rw [prodGeometricStationaryRHSMGF_def]
    have hlog1p := continuousOn_orderSimplex_log1p (n := n) (ρB := ρB) hρA0
    have hmgf := continuousOn_orderSimplex_log_geometricMGF hρA0 hρB0 hlam0 hlam1
    have hprod := continuousOn_orderSimplex_prodGeometricMGF hρA0 hρB0 hlam0 hlam1
    refine ((((((continuousOn_const.add (hlog1p ⟨0, Nat.succ_pos n⟩)).add
      (continuousOn_finsetSum Finset.univ fun x _ ↦
        (hlog1p ⟨x.val, by omega⟩).add
          (hmgf ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩))).add
      (continuousOn_finsetSum Finset.univ fun x _ ↦
        (hlog1p ⟨x.val + 1, by omega⟩).add
          (hmgf ⟨x.val + 1, by omega⟩ ⟨x.val, by omega⟩))).add
      continuousOn_const).add (hlog1p ⟨n, Nat.lt_succ_self n⟩)).mul hprod)
  exact hcont.integrableOn_compact (isCompact_orderSimplex (n + 1) ρA ρB)

/-- Continuity on `orderSimplex (n + 1) ρA ρB` of the shifted harmonic exit-rate series. -/
lemma continuousOn_orderSimplex_prodGeometricWeight_shift_div {n : ℕ} {ρA ρB : ℝ}
    (hρA0 : 0 ≤ ρA) (z : Fin (n + 1)) (η : Fin (n + 1) → ℕ) :
    ContinuousOn
      (fun m : Fin (n + 1) → ℝ ↦
        ∑' k : ℕ, prodGeometricWeight m (η + (k + 1) • siteDelta z) *
          (1 / ((k + 1 : ℕ) : ℝ)))
      (orderSimplex (n + 1) ρA ρB) := by
  have hcongr : Set.EqOn
      (fun m : Fin (n + 1) → ℝ ↦
        ∑' k : ℕ, prodGeometricWeight m (η + (k + 1) • siteDelta z) *
          (1 / ((k + 1 : ℕ) : ℝ)))
      (fun m : Fin (n + 1) → ℝ ↦ Real.log (1 + m z) * prodGeometricWeight m η)
      (orderSimplex (n + 1) ρA ρB) := fun m hm ↦
    (hasSum_prodGeometricWeight_shift_div (fun w ↦ hρA0.trans (hm.2 w).1) z η).tsum_eq
  have h1z : ∀ m ∈ orderSimplex (n + 1) ρA ρB, 1 + m z ≠ 0 := fun m hm ↦
    ne_of_gt (by linarith [hρA0.trans (hm.2 z).1])
  exact ((Real.continuousOn_log.comp (continuousOn_const.add (continuous_apply z).continuousOn)
    h1z).mul ((continuousOn_prodGeometricWeight η).mono
      (fun _ hm y _ ↦ hρA0.trans (hm.2 y).1))).congr hcongr

/-- Fubini slice cancellation on the ordered simplex: for every coordinate $x \in \{0, \dots, n\}$,
the simplex integral of
$[\log \mathcal{F}_{m_{x-1}}(\lambda_x) - 2 \log \mathcal{F}_{m_x}(\lambda_x) +
\log \mathcal{F}_{m_{x+1}}(\lambda_x)] \mathcal{F}_{\underline m}(\underline \lambda)$
vanishes. -/
theorem setIntegral_orderSimplex_log_geometricMGF_telescoping {n : ℕ}
    {βA βB : ℝ} (hβA0 : 0 < βA) (hβAB : βA < βB) (hβB1 : βB < 1)
    (x : Fin (n + 1)) {lam : Fin (n + 1) → ℝ} (hlam0 : ∀ z, 0 ≤ lam z)
    (hlam1 : ∀ z, lam z < (1 + reservoirDensity βB) / reservoirDensity βB) :
    let ρA := reservoirDensity βA
    let ρB := reservoirDensity βB
    ∫ m in orderSimplex (n + 1) ρA ρB,
      (Real.log (geometricMGF (leftNeighborParam ρA m x) (lam x)) -
        2 * Real.log (geometricMGF (m x) (lam x)) +
        Real.log (geometricMGF (rightNeighborParam ρB m x) (lam x))) *
        prodGeometricMGF m lam = 0 := by
  intro ρA ρB
  have hρA0 : 0 < ρA := reservoirDensity_pos hβA0 (hβAB.trans hβB1)
  have hρB0 : 0 < ρB := reservoirDensity_pos (hβA0.trans hβAB) hβB1
  have hρAB : ρA < ρB := reservoirDensity_lt_of_lt hβAB hβB1
  have hR_le : ∀ {u : ℝ}, 0 < u → u ≤ ρB → (1 + ρB) / ρB ≤ (1 + u) / u := fun hu0 huB ↦ by
    rw [div_le_div_iff₀ hρB0 hu0]; nlinarith
  have hpos_of_mem : ∀ {u : ℝ} (z : Fin (n + 1)), ρA ≤ u → u ≤ ρB →
      0 < 1 + (1 - lam z) * u := fun {u} z huA huB ↦
    one_add_one_sub_mul_pos (hρA0.le.trans huA) (hlam0 z)
      (lt_of_lt_of_le (hlam1 z) (hR_le (lt_of_lt_of_le hρA0 huA) huB))
  have hint := integrableOn_orderSimplex_log_telescoping_term hβA0 hβAB hβB1 x hlam0 hlam1
  rw [setIntegral_orderSimplex_succ x hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun m' hm' ↦ ?_
  let l : ℝ := orderSimplexLowerBound ρA m' x
  let r : ℝ := orderSimplexUpperBound ρB m' x
  have hlr : l ≤ r := orderSimplexLowerBound_le_upperBound hρAB.le hm' x
  have hlA : ρA ≤ l := by
    dsimp only [l]
    by_cases hx0 : x.val = 0
    · rw [show x = 0 from Fin.ext hx0, orderSimplexLowerBound_zero]
    · rw [orderSimplexLowerBound_of_pos _ _ _ (Nat.pos_of_ne_zero hx0)]
      exact (hm'.2 _).1
  have hrB : r ≤ ρB := by
    dsimp only [r]
    by_cases hxN : x.val = n
    · rw [show x = Fin.last n from Fin.ext hxN, orderSimplexUpperBound_last]
    · rw [orderSimplexUpperBound_of_lt _ _ _ (lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) hxN)]
      exact (hm'.2 _).2
  let C : ℝ := ∏ j : Fin n, geometricMGF (m' j) (lam (x.succAbove j))
  let mFull : ℝ → Fin (n + 1) → ℝ := fun u ↦ x.insertNth (α := fun _ ↦ ℝ) u m'
  have hcongr : Set.EqOn
      (fun u : ℝ ↦
        (Real.log (geometricMGF (leftNeighborParam ρA (mFull u) x) (lam x)) -
          2 * Real.log (geometricMGF (mFull u x) (lam x)) +
          Real.log (geometricMGF (rightNeighborParam ρB (mFull u) x) (lam x))) *
          prodGeometricMGF (mFull u) lam)
      (fun u : ℝ ↦
        C * ((Real.log (geometricMGF l (lam x)) - 2 * Real.log (geometricMGF u (lam x)) +
          Real.log (geometricMGF r (lam x))) * geometricMGF u (lam x)))
      (Set.Icc l r) := by
    intro u _
    dsimp only [C]
    have hl_eq : leftNeighborParam ρA (mFull u) x = l := by
      dsimp only [l, mFull]
      rw [leftNeighborParam_def]
      by_cases hx0 : x.val = 0
      · simp only [hx0, ↓reduceIte]
        rw [show x = 0 from Fin.ext hx0, orderSimplexLowerBound_zero]
      · simp only [hx0, ↓reduceIte]
        rw [orderSimplexLowerBound_of_pos _ _ _ (Nat.pos_of_ne_zero hx0)]
        have hxpos : 0 < x.val := Nat.pos_of_ne_zero hx0
        let j : Fin n := ⟨x.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hxpos zero_lt_one)
          (Nat.lt_succ_iff.mp x.isLt)⟩
        have hs : x.succAbove j =
            ⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le x.val 1) x.isLt⟩ := by
          ext
          exact congr_arg Fin.val <| Fin.succAbove_of_castSucc_lt x j
            (Fin.lt_def.mpr (Nat.sub_lt hxpos zero_lt_one))
        rw [← hs, Fin.insertNth_apply_succAbove]
    have hr_eq : rightNeighborParam ρB (mFull u) x = r := by
      dsimp only [r, mFull]
      rw [rightNeighborParam_def]
      by_cases hxN : x.val + 1 = n + 1
      · simp only [hxN, ↓reduceDIte]
        have hxlast : x.val = n := Nat.succ_inj.mp hxN
        rw [show x = Fin.last n from Fin.ext hxlast, orderSimplexUpperBound_last]
      · simp only [hxN, ↓reduceDIte]
        have hxlt : x.val < n :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h ↦ hxN (by simp [h]))
        rw [orderSimplexUpperBound_of_lt _ _ _ hxlt]
        let j : Fin n := ⟨x.val, hxlt⟩
        have hs : x.succAbove j = ⟨x.val + 1, Nat.lt_of_le_of_ne x.isLt hxN⟩ := by
          ext
          exact congr_arg Fin.val <| Fin.succAbove_of_le_castSucc x j (Fin.le_def.mpr le_rfl)
        rw [← hs, Fin.insertNth_apply_succAbove]
    have hprod_eq : prodGeometricMGF (mFull u) lam =
        geometricMGF u (lam x) * ∏ j : Fin n, geometricMGF (m' j) (lam (x.succAbove j)) := by
      dsimp only [mFull]
      rw [prodGeometricMGF_apply, Fin.prod_univ_succAbove
          (fun z ↦ geometricMGF (x.insertNth (α := fun _ ↦ ℝ) u m' z) (lam z)) x,
        Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove]
    have hx_eq : mFull u x = u := @Fin.insertNth_apply_same n (fun _ ↦ ℝ) x u m'
    rw [hl_eq, hr_eq, hx_eq, hprod_eq]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    intervalIntegral_log_geometricMGF_telescoping]
  · ring
  · intro u hu
    rw [Set.uIcc_of_le hlr] at hu
    exact hpos_of_mem x (hlA.trans hu.1) (hu.2.trans hrB)

end Papers.arxiv_2307_02793

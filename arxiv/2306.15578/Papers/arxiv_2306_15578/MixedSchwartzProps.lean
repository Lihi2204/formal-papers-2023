module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Papers.arxiv_2306_15578.TorusEuclidSchwartz

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Mixed Schwartz Dual $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$, Tensor Products, and Slices

This module formalizes the Euclidean slice inclusion
$\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n) \to \mathcal{S}(\mathbb{R}^n)$,
$L^1$ integrability of mixed Schwartz functions, the continuous dual
`TorusEuclidDistrib m n` characterized by graded seminorm bounds, canonical distributions from
polynomially bounded continuous functions (`distribOfTempGrowthContinuous`), smooth
torus–Schwartz tensor products (`tensorTorusSchwartz`, `charTensorSchwartz`), and the explicit
counterexample `remarkCounterexample` showing that
$\mathcal{S}(\mathbb{T}^1 \times \mathbb{R}) \subsetneq
\{f \in C^\infty(\mathbb{T}^1 \times \mathbb{R}) :
  \forall t,\, f(t, \cdot) \in \mathcal{S}(\mathbb{R})\}$.

## Main declarations

* `Papers.«arxiv-2306.15578».sliceSchwartz`
* `Papers.«arxiv-2306.15578».integrable_torusEuclidSchwartz`
* `Papers.«arxiv-2306.15578».TorusEuclidDistrib`
* `Papers.«arxiv-2306.15578».continuous_linearMap_torusEuclidSchwartz_iff`
* `Papers.«arxiv-2306.15578».distribOfTempGrowthContinuous`
* `Papers.«arxiv-2306.15578».tensorTorusSchwartz`, `Papers.«arxiv-2306.15578».charTensorSchwartz`
* `Papers.«arxiv-2306.15578».remarkCounterexample`

## Source correspondence

* Section 2, lines 135–163 of `main_atual.tex`:
  tempered distributions $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$,
  polynomially bounded continuous embeddings, tensor products, and strictness of slice-Schwartz
  inclusion.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold NNReal Real SchwartzMap
  Uniformity
open scoped Papers.arxiv_2306_15578

private lemma slice_dirTuple_perm_coverDirList {m n d : ℕ} (r : Fin d → Fin n) :
    let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card
    (List.ofFn fun u ↦ euclidCoverBasis (m := m) (r u)).Perm (coverDirList 0 β) := by
  classical
  intro β
  refine List.perm_iff_count.mpr fun w ↦ ?_
  rw [List.count_ofFn, coverDirList_count_zero_left]
  let S := Finset.univ.filter fun u : Fin d ↦ euclidCoverBasis (m := m) (r u) = w
  have hbij : S.card = ∑ j : Fin n, (S.filter fun u ↦ r u = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp [S]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hpart : S.card = ∑ j : Fin n, if euclidCoverBasis (m := m) j = w then β j else 0 := by
    rw [hbij]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : euclidCoverBasis (m := m) j = w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h, hj], h⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro u hu hru
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
      rw [hru] at hu; exact hj hu
  simpa [S, beq_iff_eq] using hpart

private lemma weighted_iteratedFDeriv_slice_le {m n d : ℕ}
    (f : TorusEuclidSchwartz m n) (τ : Fin m → ℝ) (x : Euclid n) (γ : Fin n → ℕ) :
    |euclidMonomial γ x| * ‖iteratedFDeriv ℝ d (fun y : Euclid n ↦ f (torusMk τ, y)) x‖ ≤
      (n : ℝ) ^ d * gradedSeminorm m n (d + multiIndexLen γ) f := by
  let inrCLM : Euclid n →L[ℝ] (Fin m → ℝ) × Euclid n := ContinuousLinearMap.inr ℝ _ _
  let gτ : (Fin m → ℝ) × Euclid n → ℂ := fun p ↦ liftTorusEuclid f ((τ, 0) + p)
  have hgτ : ContDiff ℝ ∞ gτ := by
    change ContDiff ℝ ∞ (liftTorusEuclid f ∘ fun p ↦ (τ, 0) + p)
    exact ContDiff.comp f.smooth (contDiff_const.add contDiff_id)
  let M := iteratedFDeriv ℝ d (fun y : Euclid n ↦ f (torusMk τ, y)) x
  have hM_eq : M = (iteratedFDeriv ℝ d (liftTorusEuclid f) (τ, x)).compContinuousLinearMap
      (fun _ ↦ inrCLM) := by
    have hfn : (fun y : Euclid n ↦ f (torusMk τ, y)) = gτ ∘ inrCLM := by
      ext y; simp [gτ, inrCLM]
    change iteratedFDeriv ℝ d (fun y : Euclid n ↦ f (torusMk τ, y)) x = _
    rw [hfn, inrCLM.iteratedFDeriv_comp_right hgτ x (by simp),
      show iteratedFDeriv ℝ d gτ (inrCLM x) =
        iteratedFDeriv ℝ d (liftTorusEuclid f) (τ, x) from by
        change iteratedFDeriv ℝ d (fun p ↦ liftTorusEuclid f ((τ, 0) + p)) (inrCLM x) = _
        rw [iteratedFDeriv_comp_add_left d (τ, 0) (inrCLM x)]
        simp [inrCLM]]
  have hM_bound : ‖M‖ ≤
      ∑ r : Fin d → Fin n,
        ‖partialDerivTorusEuclid (0 : Fin m → ℕ)
          (fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card) f (torusMk τ, x)‖ := by
    refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
    have hv : v = fun u : Fin d ↦ ∑ j : Fin n, v u j • EuclideanSpace.single j (1 : ℝ) :=
      funext fun u ↦ by
        simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v u)).symm
    conv_lhs => rw [hv, M.map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod, hM_eq,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card
    have hperm := slice_dirTuple_perm_coverDirList (m := m) r
    have hval : iteratedFDeriv ℝ d (liftTorusEuclid f) (τ, x)
        (fun u ↦ inrCLM (EuclideanSpace.single (r u) (1 : ℝ))) =
        partialDerivTorusEuclid (0 : Fin m → ℕ) β f (torusMk τ, x) := by
      have harg : (fun u ↦ inrCLM (EuclideanSpace.single (r u) (1 : ℝ))) =
          fun u ↦ euclidCoverBasis (m := m) (r u) := by
        ext u : 1
        refine Prod.ext rfl (by simp [inrCLM, euclidCoverBasis_def])
      rw [harg]
      have h1 := (TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (ContDiff.of_le f.smooth (by simp))
        (fun u ↦ euclidCoverBasis (m := m) (r u)) (τ, x)).symm
      have h2 := congr_fun (hperm.iteratedFDerivAlong_eq (ContDiff.of_le f.smooth le_rfl)
        (by simp)) (τ, x)
      have h3 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid f.smooth 0 β) (τ, x)
      rw [liftTorusEuclid_apply] at h3
      exact h1.trans (h2.trans h3.symm)
    rw [hval, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    gcongr with u _
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (v u) (r u)
  calc |euclidMonomial γ x| * ‖M‖
      ≤ |euclidMonomial γ x| * ∑ r : Fin d → Fin n,
          ‖partialDerivTorusEuclid (0 : Fin m → ℕ)
            (fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card) f (torusMk τ, x)‖ :=
        mul_le_mul_of_nonneg_left hM_bound (abs_nonneg _)
    _ = ∑ r : Fin d → Fin n,
          |euclidMonomial γ x| *
            ‖partialDerivTorusEuclid (0 : Fin m → ℕ)
              (fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card) f (torusMk τ, x)‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _r : Fin d → Fin n, gradedSeminorm m n (d + multiIndexLen γ) f := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        let β : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun u ↦ r u = j).card
        have hlen : multiIndexLen β = d := by
          have hl := (slice_dirTuple_perm_coverDirList (m := m) r).length_eq
          rw [List.length_ofFn, coverDirList_length, multiIndexLen_zero, zero_add] at hl
          exact hl.symm
        exact (le_schwartzTorusSeminorm 0 β γ f (torusMk τ) x).trans
          (schwartzTorusSeminorm_le_gradedSeminorm
            (by rw [multiIndexLen_zero, zero_add, hlen]) f)
    _ = (n : ℝ) ^ d * gradedSeminorm m n (d + multiIndexLen γ) f := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Euclidean slice $x \mapsto f(t, x)$ of $f \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$
as an element of Mathlib's `𝓢(Euclid n, ℂ)`. -/
@[expose] def sliceSchwartz {m n : ℕ} (f : TorusEuclidSchwartz m n) (t : Torus m) :
    𝓢(Euclid n, ℂ) where
  toFun x := f (t, x)
  smooth' := by
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    change ContDiff ℝ ∞ (liftTorusEuclid f ∘ fun x ↦ (τ, x))
    exact ContDiff.comp f.smooth (contDiff_const.prodMk contDiff_id)
  decay' k d := by
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    let boxG := Fintype.piFinset (fun _ : Fin n ↦ Finset.range (2 * k + 1))
    refine ⟨(1 + (n : ℝ) ^ k) * ((n : ℝ) ^ d) *
        ∑ γ ∈ boxG, gradedSeminorm m n (d + multiIndexLen γ) f, fun x ↦ ?_⟩
    have hpow := norm_pow_le_one_add_sum_monomial k x
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun y : Euclid n ↦ f (torusMk τ, y)) x‖
        ≤ ((1 + (n : ℝ) ^ k) * ∑ γ ∈ boxG, |euclidMonomial γ x|) *
            ‖iteratedFDeriv ℝ d (fun y : Euclid n ↦ f (torusMk τ, y)) x‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (1 + (n : ℝ) ^ k) * ∑ γ ∈ boxG,
            (|euclidMonomial γ x| *
              ‖iteratedFDeriv ℝ d (fun y : Euclid n ↦ f (torusMk τ, y)) x‖) := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ (1 + (n : ℝ) ^ k) * ∑ γ ∈ boxG,
            ((n : ℝ) ^ d * gradedSeminorm m n (d + multiIndexLen γ) f) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ ↦ ?_) (by positivity)
          exact weighted_iteratedFDeriv_slice_le f τ x γ
      _ = (1 + (n : ℝ) ^ k) * ((n : ℝ) ^ d) *
            ∑ γ ∈ boxG, gradedSeminorm m n (d + multiIndexLen γ) f := by
          rw [← Finset.mul_sum, mul_assoc]

@[simp]
theorem sliceSchwartz_apply {m n : ℕ} (f : TorusEuclidSchwartz m n) (t : Torus m) (x : Euclid n) :
    sliceSchwartz f t x = f (t, x) := rfl

/-- Polynomial-weight decay bound: for every $k \in \mathbb{N}$ and
$f \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$,
$(1 + \|x\|^2)^k \|f(t, x)\| \le C_k(f)$ uniformly in $(t, x)$, with explicit graded seminorm
control. -/
theorem norm_le_one_add_norm_sq_pow_mul_gradedSeminorm {m n : ℕ} (k : ℕ)
    (f : TorusEuclidSchwartz m n) (t : Torus m) (x : Euclid n) :
    (1 + ‖x‖ ^ 2) ^ (k : ℝ) * ‖f (t, x)‖ ≤
      (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
        (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card *
          gradedSeminorm m n (4 * k * n) f := by
  let boxG := Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))
  have h1 : (1 + ‖x‖ ^ 2) ^ (k : ℝ) ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ (2 * k)) := by
    rw [Real.rpow_natCast]
    by_cases hx : ‖x‖ ≤ 1
    · have hle : 1 + ‖x‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg x]
      calc (1 + ‖x‖ ^ 2) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) hle k
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ (2 * k)) :=
            le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · push Not at hx
      have hle : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
      calc (1 + ‖x‖ ^ 2) ^ k ≤ (2 * ‖x‖ ^ 2) ^ k := pow_le_pow_left₀ (by positivity) hle k
        _ = 2 ^ k * ‖x‖ ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm 2 k]
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ (2 * k)) := by gcongr; linarith
  have hpow := norm_pow_le_one_add_sum_monomial (2 * k) x
  have h1' : 1 + ‖x‖ ^ (2 * k) ≤
      2 * (1 + (n : ℝ) ^ (2 * k)) * ∑ γ ∈ boxG, |euclidMonomial γ x| := by
    have hzero : (1 : ℝ) ≤ ∑ γ ∈ boxG, |euclidMonomial γ x| := by
      have hmem : (0 : Fin n → ℕ) ∈ boxG := by rw [Fintype.mem_piFinset]; intro i; simp
      simpa using Finset.single_le_sum (f := fun γ : Fin n → ℕ ↦ |euclidMonomial γ x|)
        (fun γ _ ↦ abs_nonneg (euclidMonomial γ x)) hmem
    have hle1 : (1 : ℝ) ≤ (1 + (n : ℝ) ^ (2 * k)) * ∑ γ ∈ boxG, |euclidMonomial γ x| :=
      one_le_mul_of_one_le_of_one_le
        (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2 * k)]) hzero
    have hpow' : ‖x‖ ^ (2 * k) ≤
        (1 + (n : ℝ) ^ (2 * k)) * ∑ γ ∈ boxG, |euclidMonomial γ x| := by
      simpa only [boxG, show 2 * (2 * k) + 1 = 4 * k + 1 by omega] using hpow
    linarith
  have hsum_bound :
      ∑ γ ∈ boxG, |euclidMonomial γ x| * ‖f (t, x)‖ ≤
        (boxG.card : ℝ) * gradedSeminorm m n (4 * k * n) f := by
    calc ∑ γ ∈ boxG, |euclidMonomial γ x| * ‖f (t, x)‖
        ≤ ∑ _γ ∈ boxG, gradedSeminorm m n (4 * k * n) f := by
          refine Finset.sum_le_sum fun γ hγ ↦ ?_
          rw [Fintype.mem_piFinset] at hγ
          have hlen : multiIndexLen γ ≤ 4 * k * n := by
            calc multiIndexLen γ = ∑ j : Fin n, γ j := rfl
              _ ≤ ∑ _j : Fin n, 4 * k := Finset.sum_le_sum fun j _ ↦
                  Nat.le_of_lt_succ (Finset.mem_range.mp (hγ j))
              _ = n * (4 * k) := by simp
              _ = 4 * k * n := mul_comm _ _
          have hle1 : |euclidMonomial γ x| * ‖f (t, x)‖ ≤ schwartzTorusSeminorm m n 0 0 γ f := by
            simpa only [partialDerivTorusEuclid_zero_zero] using
              le_schwartzTorusSeminorm 0 0 γ f t x
          exact hle1.trans (schwartzTorusSeminorm_le_gradedSeminorm
            (by rw [multiIndexLen_zero, multiIndexLen_zero, zero_add, zero_add]; exact hlen) f)
      _ = (boxG.card : ℝ) * gradedSeminorm m n (4 * k * n) f := by simp [nsmul_eq_mul]
  calc (1 + ‖x‖ ^ 2) ^ (k : ℝ) * ‖f (t, x)‖
      ≤ ((2 : ℝ) ^ k * (1 + ‖x‖ ^ (2 * k))) * ‖f (t, x)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ ((2 : ℝ) ^ k * (2 * (1 + (n : ℝ) ^ (2 * k)) * ∑ γ ∈ boxG, |euclidMonomial γ x|)) *
          ‖f (t, x)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity)) (norm_nonneg _)
    _ = ((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k))) *
          (∑ γ ∈ boxG, |euclidMonomial γ x|) * ‖f (t, x)‖ := by ring
    _ = ((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k))) *
          ∑ γ ∈ boxG, |euclidMonomial γ x| * ‖f (t, x)‖ := by
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
          ((boxG.card : ℝ) * gradedSeminorm m n (4 * k * n) f) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) * (boxG.card : ℝ) *
          gradedSeminorm m n (4 * k * n) f := by ring

/-- Integrability of every $f \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ on
$\mathbb{T}^m \times \mathbb{R}^n$. -/
theorem integrable_torusEuclidSchwartz {m n : ℕ} (f : TorusEuclidSchwartz m n) :
    Integrable (f : Torus m × Euclid n → ℂ) := by
  let k : ℕ := n + 1
  let w : Euclid n → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(k : ℝ))
  have hw_int : Integrable w volume := by
    have hdeg : ((Module.finrank ℝ (Euclid n) : ℝ)) < (2 * k : ℝ) := by
      rw [finrank_euclideanSpace_fin]; norm_cast; omega
    have hbase : Integrable (fun x : Euclid n ↦ (1 + ‖x‖ ^ 2) ^ (-(2 * (k : ℝ)) / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq hdeg
    refine hbase.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [w]
    rw [show -(2 * (k : ℝ)) / 2 = -(k : ℝ) by ring]
  have hprod : Integrable (fun p : Torus m × Euclid n ↦ (1 : ℝ) * w p.2) volume := by
    rw [Measure.volume_eq_prod (Torus m) (Euclid n)]
    exact (integrable_const (1 : ℝ)).mul_prod hw_int
  let C : ℝ := (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ) *
      gradedSeminorm m n (4 * k * n) f
  refine (hprod.const_mul C).mono' f.continuous.aestronglyMeasurable (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
  have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (k : ℝ) := by positivity
  have hpt := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k f t x
  rw [one_mul]
  calc ‖f (t, x)‖ = ((1 + ‖x‖ ^ 2) ^ (k : ℝ) * ‖f (t, x)‖) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg (by positivity), mul_comm _ ((1 + ‖x‖ ^ 2) ^ (k : ℝ))⁻¹,
          ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ C * w x := mul_le_mul_of_nonneg_right hpt (by positivity)

/-- Space of tempered distributions $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ as the
complex continuous dual `StrongDual ℂ (TorusEuclidSchwartz m n)`. -/
abbrev TorusEuclidDistrib (m n : ℕ) : Type := StrongDual ℂ (TorusEuclidSchwartz m n)

/-- Continuity of a complex linear functional on `TorusEuclidSchwartz m n` is equivalent to
being bounded by a constant multiple of a single graded seminorm `gradedSeminorm m n N`. -/
theorem continuous_linearMap_torusEuclidSchwartz_iff {m n : ℕ}
    (u : TorusEuclidSchwartz m n →ₗ[ℂ] ℂ) :
    Continuous u ↔ ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ, ‖u φ‖ ≤ C * gradedSeminorm m n N φ := by
  have hnorm : WithSeminorms (fun _ : Unit ↦ normSeminorm ℂ ℂ) := norm_withSeminorms ℂ ℂ
  constructor
  · intro hu
    have hcont : Continuous ((normSeminorm ℂ ℂ).comp u) :=
      (hnorm.continuous_seminorm ()).comp hu
    have hmem : {φ : TorusEuclidSchwartz m n | ‖u φ‖ < 1} ∈ 𝓝 (0 : TorusEuclidSchwartz m n) :=
      hcont.tendsto' 0 0 (map_zero _) (Iio_mem_nhds one_pos)
    rw [TorusEuclidSchwartz.withSeminorms_graded.mem_nhds_iff (0 : TorusEuclidSchwartz m n) _]
      at hmem
    obtain ⟨s, r, hr, hsub⟩ := hmem
    let N : ℕ := s.sup id
    refine ⟨N, (2 * (s.card : ℝ)) / r, by positivity, fun φ ↦ ?_⟩
    have hsup : (s.sup (gradedSeminormFamily m n)) φ ≤ (s.card : ℝ) * gradedSeminorm m n N φ := by
      by_cases hs : s.Nonempty
      · rw [Seminorm.finset_sup_apply]
        obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup s hs
          (fun i ↦ (⟨gradedSeminormFamily m n i φ, apply_nonneg _ _⟩ : ℝ≥0))
        have hle_k : (s.sup fun i ↦ (⟨gradedSeminormFamily m n i φ, apply_nonneg _ _⟩ : ℝ≥0)) ≤
            ⟨gradedSeminormFamily m n k φ, apply_nonneg _ _⟩ := hmax.le
        have hle_r : ((s.sup fun i ↦ (⟨gradedSeminormFamily m n i φ, apply_nonneg _ _⟩ : ℝ≥0) :
            ℝ≥0) : ℝ) ≤ gradedSeminormFamily m n k φ := hle_k
        have hmono : gradedSeminorm m n k φ ≤ gradedSeminorm m n N φ :=
          gradedSeminorm_mono (Finset.le_sup (f := id) hk) φ
        calc ((s.sup fun i ↦ (⟨gradedSeminormFamily m n i φ, apply_nonneg _ _⟩ : ℝ≥0) :
              ℝ≥0) : ℝ) ≤ gradedSeminorm m n N φ := hle_r.trans hmono
          _ ≤ (s.card : ℝ) * gradedSeminorm m n N φ :=
              le_mul_of_one_le_left (apply_nonneg _ _) (by exact_mod_cast hs.card_pos)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
    by_cases h0 : (s.sup (gradedSeminormFamily m n)) φ = 0
    · have hsc : ∀ c : ℝ, 0 < c → ‖u ((c : ℂ) • φ)‖ < 1 := fun c _ ↦ by
        refine hsub ?_
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul, h0, mul_zero]; exact hr
      have hu0 : ‖u φ‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖u φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hlt := hsc (2 / ‖u φ‖) (by positivity)
        have hnorm_smul : ‖u (((2 / ‖u φ‖ : ℝ) : ℂ) • φ)‖ = 2 := by
          rw [map_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
        linarith
      rw [hu0]; exact mul_nonneg (by positivity) (apply_nonneg _ _)
    · have hpos : 0 < (s.sup (gradedSeminormFamily m n)) φ :=
        lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm h0)
      let c : ℝ := r / (2 * (s.sup (gradedSeminormFamily m n)) φ)
      have hc : 0 < c := by positivity
      have hball : (c : ℂ) • φ ∈ (s.sup (gradedSeminormFamily m n)).ball 0 r := by
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        dsimp only [c]
        have hmul : r / (2 * (s.sup (gradedSeminormFamily m n)) φ) *
            (s.sup (gradedSeminormFamily m n)) φ = r / 2 := by
          field_simp [hpos.ne']
        rw [hmul]; exact half_lt_self hr
      have hlt : ‖u ((c : ℂ) • φ)‖ < 1 := hsub hball
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hlt
      have hbd : ‖u φ‖ ≤ c⁻¹ := by
        rw [← one_div, le_div_iff₀' hc]; exact hlt.le
      calc ‖u φ‖ ≤ c⁻¹ := hbd
        _ = (2 / r) * (s.sup (gradedSeminormFamily m n)) φ := by
            dsimp only [c]; field_simp [hr.ne', hpos.ne']
        _ ≤ (2 * (s.card : ℝ)) / r * gradedSeminorm m n N φ := by
            calc (2 / r) * (s.sup (gradedSeminormFamily m n)) φ
                ≤ (2 / r) * ((s.card : ℝ) * gradedSeminorm m n N φ) :=
                  mul_le_mul_of_nonneg_left hsup (by positivity)
              _ = ((2 * (s.card : ℝ)) / r) * gradedSeminorm m n N φ := by ring
  · rintro ⟨N, C, hC0, hC⟩
    refine WithSeminorms.continuous_normedSpace_rng ℂ TorusEuclidSchwartz.withSeminorms_graded u
      ⟨{N}, ⟨C, hC0⟩, Seminorm.le_def.mpr fun φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
    change ‖u φ‖ ≤ ((⟨C, hC0⟩ : ℝ≥0) : ℝ) * gradedSeminorm m n N φ
    exact hC φ

/-! ### Section 4: Tempered continuous functions, tensor products, and counterexample -/

/-- Polynomial-growth continuous functions on $\mathbb{T}^m \times \mathbb{R}^n$:
$|f(t, x)| \le C (1 + \|x\|^2)^M$ uniformly in $t \in \mathbb{T}^m$. -/
structure TempGrowthContinuous (m n : ℕ) where
  /-- Underlying function `Torus m × Euclid n → ℂ`. -/
  toFun : Torus m × Euclid n → ℂ
  /-- Continuity on `Torus m × Euclid n`. -/
  continuous' : Continuous toFun
  /-- Uniform polynomial growth exponent $M \in \mathbb{N}$ and constant $C \ge 0$. -/
  growth' : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t x, ‖toFun (t, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (M : ℝ)

/-- Canonical tempered distribution `TorusEuclidDistrib m n` induced by integrating against a
polynomially bounded continuous function $f \in C(\mathbb{T}^m \times \mathbb{R}^n)$. -/
@[expose] def distribOfTempGrowthContinuous {m n : ℕ} (f : TempGrowthContinuous m n) :
    TorusEuclidDistrib m n := by
  classical
  let M := f.growth'.choose
  let C := f.growth'.choose_spec.choose
  have hC0 : 0 ≤ C := f.growth'.choose_spec.choose_spec.1
  have hCf : ∀ t x, ‖f.toFun (t, x)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (M : ℝ) :=
    f.growth'.choose_spec.choose_spec.2
  let k : ℕ := M + n + 1
  let w : Euclid n → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))
  have hw_int : Integrable w volume := by
    have hdeg : ((Module.finrank ℝ (Euclid n) : ℝ)) < (2 * (n + 1) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    have hbase : Integrable (fun x : Euclid n ↦
        (1 + ‖x‖ ^ 2) ^ (-(2 * ((n : ℝ) + 1)) / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq hdeg
    refine hbase.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [w]
    rw [show -(2 * ((n : ℝ) + 1)) / 2 = -((n : ℝ) + 1) by ring]
  have hprod_w : Integrable (fun p : Torus m × Euclid n ↦ (1 : ℝ) * w p.2) volume := by
    rw [Measure.volume_eq_prod (Torus m) (Euclid n)]
    exact (integrable_const (1 : ℝ)).mul_prod hw_int
  let I₀ : ℝ := ∫ p : Torus m × Euclid n, (1 : ℝ) * w p.2
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun p ↦ by positivity
  let Kconst : ℝ := C * (2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ)
  have hKconst0 : 0 ≤ Kconst := by positivity
  have hint_prod : ∀ φ : TorusEuclidSchwartz m n,
      Integrable (fun p : Torus m × Euclid n ↦ f.toFun p * φ p) := fun φ ↦ by
    refine (hprod_w.const_mul (Kconst * gradedSeminorm m n (4 * k * n) φ)).mono'
      (f.continuous'.mul φ.continuous).aestronglyMeasurable (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
    have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (k : ℝ) := by positivity
    have hpt := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k φ t x
    have hpow_split : (1 + ‖x‖ ^ 2) ^ (M : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ)) = w x := by
      rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [k]; push_cast; ring
    rw [norm_mul, one_mul]
    calc ‖f.toFun (t, x)‖ * ‖φ (t, x)‖
        ≤ (C * (1 + ‖x‖ ^ 2) ^ (M : ℝ)) *
            (((1 + ‖x‖ ^ 2) ^ (k : ℝ) * ‖φ (t, x)‖) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ))) := by
          refine mul_le_mul (hCf t x) ?_ (norm_nonneg _) (by positivity)
          rw [Real.rpow_neg (by positivity), mul_comm _ ((1 + ‖x‖ ^ 2) ^ (k : ℝ))⁻¹,
            ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (C * (1 + ‖x‖ ^ 2) ^ (M : ℝ)) *
            (((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
              ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ) *
                gradedSeminorm m n (4 * k * n) φ) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ))) := by
          gcongr
      _ = (Kconst * gradedSeminorm m n (4 * k * n) φ) *
            ((1 + ‖x‖ ^ 2) ^ (M : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ))) := by
          dsimp only [Kconst]; ring
      _ = (Kconst * gradedSeminorm m n (4 * k * n) φ) * w x := by rw [hpow_split]
  let L : TorusEuclidSchwartz m n →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ p : Torus m × Euclid n, f.toFun p * φ p
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [TorusEuclidSchwartz.add_apply, mul_add]
        exact integral_add (hint_prod φ₁) (hint_prod φ₂)
      map_smul' := fun c φ ↦ by
        simp_rw [TorusEuclidSchwartz.smul_apply, smul_eq_mul, mul_left_comm (f.toFun _),
          integral_const_mul]; rfl }
  refine ⟨L, (continuous_linearMap_torusEuclidSchwartz_iff L).mpr ⟨4 * k * n, Kconst * I₀,
    mul_nonneg hKconst0 hI₀, fun φ ↦ ?_⟩⟩
  calc ‖L φ‖ ≤ ∫ p : Torus m × Euclid n, ‖f.toFun p * φ p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : Torus m × Euclid n,
          (Kconst * gradedSeminorm m n (4 * k * n) φ) * ((1 : ℝ) * w p.2) := by
        refine integral_mono (hint_prod φ).norm (hprod_w.const_mul _) fun ⟨t, x⟩ ↦ ?_
        have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (k : ℝ) := by positivity
        have hpt := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k φ t x
        have hpow_split : (1 + ‖x‖ ^ 2) ^ (M : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ)) = w x := by
          rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [k]; push_cast; ring
        rw [norm_mul, one_mul]
        calc ‖f.toFun (t, x)‖ * ‖φ (t, x)‖
            ≤ (C * (1 + ‖x‖ ^ 2) ^ (M : ℝ)) *
                (((1 + ‖x‖ ^ 2) ^ (k : ℝ) * ‖φ (t, x)‖) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ))) := by
              refine mul_le_mul (hCf t x) ?_ (norm_nonneg _) (by positivity)
              rw [Real.rpow_neg (by positivity), mul_comm _ ((1 + ‖x‖ ^ 2) ^ (k : ℝ))⁻¹,
                ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ (C * (1 + ‖x‖ ^ 2) ^ (M : ℝ)) *
                (((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
                  ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ) *
                    gradedSeminorm m n (4 * k * n) φ) * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ))) := by
              gcongr
          _ = (Kconst * gradedSeminorm m n (4 * k * n) φ) * w x := by
              rw [← hpow_split]; dsimp only [Kconst]; ring
    _ = Kconst * I₀ * gradedSeminorm m n (4 * k * n) φ := by
        rw [integral_const_mul]; dsimp only [I₀]; ring

theorem distribOfTempGrowthContinuous_apply {m n : ℕ} (f : TempGrowthContinuous m n)
    (φ : TorusEuclidSchwartz m n) :
    distribOfTempGrowthContinuous f φ = ∫ p : Torus m × Euclid n, f.toFun p * φ p := rfl

private lemma cover_tensor_deriv {m n : ℕ}
    {φ : Torus m → ℂ} (hφ : IsSmoothTorus φ) {ψ : Euclid n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    ∃ (φ' : Torus m → ℂ) (ψ' : Euclid n → ℂ) (d : ℕ) (L : List (Euclid n)),
      IsSmoothTorus φ' ∧ ContDiff ℝ ∞ ψ' ∧ L.length = d ∧
      (∀ x : Euclid n, ‖ψ' x‖ ≤ ‖iteratedFDeriv ℝ d ψ x‖ * 1) ∧
      (∀ t x, partialDerivTorusEuclid α β (fun p ↦ φ p.1 * ψ p.2) (t, x) = φ' t * ψ' x) := by
  have hEuclid_iter : ∀ (j : Fin n) (r : ℕ) (u : Torus m → ℂ) (w : Euclid n → ℂ),
      ContDiff ℝ ∞ w →
      ∃ w' : Euclid n → ℂ, ContDiff ℝ ∞ w' ∧
        w' = TauCeti.iteratedFDerivAlong ℝ (List.replicate r (EuclideanSpace.single j (1 : ℝ))) w ∧
        (pderivX j)^[r] (fun p : Torus m × Euclid n ↦ u p.1 * w p.2) =
          fun p ↦ u p.1 * w' p.2 := fun j r u ↦ by
    induction r with
    | zero => intro w hw; exact ⟨w, hw, by simp, rfl⟩
    | succ r ih =>
      intro w hw
      obtain ⟨w₁, hw₁, hw₁_eq, hrec⟩ := ih w hw
      refine ⟨fun x ↦ fderiv ℝ w₁ x (EuclideanSpace.single j 1),
        (hw₁.fderiv_right le_rfl).clm_apply contDiff_const, ?_, ?_⟩
      · ext x; rw [hw₁_eq, List.replicate_succ, TauCeti.iteratedFDerivAlong_cons_apply]
      · rw [Function.iterate_succ_apply', hrec]
        ext ⟨t, x⟩; rw [pderivX_def]
        have h1 : HasFDerivAt w₁ (fderiv ℝ w₁ x)
            (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
          simpa using ((hw₁.differentiable (by simp)) x).hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j 1) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
        exact ((h1.comp_hasDerivAt (0 : ℝ) h2).const_mul (u t)).deriv
  have hEuclid_fold : ∀ (l : List (Fin n)) (u : Torus m → ℂ) (w : Euclid n → ℂ),
      ContDiff ℝ ∞ w →
      ∃ L : List (Euclid n), (∀ v ∈ L, ‖v‖ = 1) ∧
        l.foldr (fun j h ↦ (pderivX j)^[β j] h) (fun p : Torus m × Euclid n ↦ u p.1 * w p.2) =
          fun p ↦ u p.1 * TauCeti.iteratedFDerivAlong ℝ L w p.2 := by
    intro l u w hw
    induction l with
    | nil => exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
    | cons j ls ih =>
      obtain ⟨L₁, hL₁, hrec⟩ := ih
      have hw₁ : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ L₁ w) :=
        hw.iteratedFDerivAlong L₁ (by simp)
      obtain ⟨w₂, _, hw₂_eq, hstep⟩ := hEuclid_iter j (β j) u _ hw₁
      refine ⟨List.replicate (β j) (EuclideanSpace.single j 1) ++ L₁, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · obtain ⟨_, rfl⟩ := List.eq_of_mem_replicate hv1; simp
        · exact hL₁ v hv2
      · rw [List.foldr_cons, hrec, hstep, hw₂_eq, TauCeti.iteratedFDerivAlong_append]
  obtain ⟨L, hL_unit, hXeq⟩ := hEuclid_fold (List.finRange n) φ ψ hψ
  have hTorus_fold : ∀ (l : List (Fin m)) (u : Torus m → ℂ) (v : Euclid n → ℂ),
      IsSmoothTorus u →
      ∃ u' : Torus m → ℂ, IsSmoothTorus u' ∧
        l.foldr (fun i h ↦ (pderivT i)^[α i] h) (fun p ↦ u p.1 * v p.2) =
          fun p ↦ u' p.1 * v p.2 := by
    intro l u v hu
    induction l generalizing u with
    | nil => exact ⟨u, hu, rfl⟩
    | cons i ls ih =>
      obtain ⟨u₁, hu₁, hrec⟩ := ih u hu
      have hstep : ∀ (r : ℕ) (w : Torus m → ℂ), IsSmoothTorus w →
          ∃ w' : Torus m → ℂ, IsSmoothTorus w' ∧
            (pderivT i)^[r] (fun p : Torus m × Euclid n ↦ w p.1 * v p.2) =
              fun p ↦ w' p.1 * v p.2 := fun r ↦ by
        induction r with
        | zero => intro w hw; exact ⟨w, hw, rfl⟩
        | succ r ihr =>
          intro w hw
          obtain ⟨w₁, hw₁, hr⟩ := ihr w hw
          let w' : Torus m → ℂ := fun t ↦
            deriv (fun s : ℝ ↦ w₁ (Function.update t i (t i + (s : AddCircle (2 * Real.pi))))) 0
          have hw' : IsSmoothTorus w' := by
            rw [isSmoothTorus_iff]
            have hderiv_eq : (fun τ : Fin m → ℝ ↦ w' (torusMk τ)) =
                fun τ ↦ fderiv ℝ (fun σ : Fin m → ℝ ↦ w₁ (torusMk σ)) τ (Pi.single i 1) := by
              ext τ
              have hcurve : (fun s : ℝ ↦
                  w₁ (Function.update (torusMk τ) i
                    (torusMk τ i + (s : AddCircle (2 * Real.pi))))) =
                  fun s : ℝ ↦ w₁ (torusMk (τ + s • Pi.single i 1)) := by
                ext s; rw [torusMk_update_add]; congr 1; ext k
                by_cases hk : k = i
                · subst hk; simp
                · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
              change deriv _ 0 = _; rw [hcurve]
              have h1 : HasFDerivAt (fun σ : Fin m → ℝ ↦ w₁ (torusMk σ))
                  (fderiv ℝ (fun σ : Fin m → ℝ ↦ w₁ (torusMk σ)) τ)
                  (τ + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin m → ℝ)) := by
                simpa using ((hw₁.differentiable (by simp)) τ).hasFDerivAt
              have h2 : HasDerivAt (fun s : ℝ ↦ τ + s • (Pi.single i (1 : ℝ) : Fin m → ℝ))
                  (Pi.single i 1) 0 := by
                simpa using
                  ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add τ
              exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv
            rw [hderiv_eq]
            exact (hw₁.fderiv_right le_rfl).clm_apply contDiff_const
          refine ⟨w', hw', ?_⟩
          rw [Function.iterate_succ_apply', hr]
          ext ⟨t, x⟩; rw [pderivT_def]
          change deriv (fun s : ℝ ↦
            w₁ (Function.update t i (t i + (s : AddCircle (2 * Real.pi)))) * v x) 0 = _
          obtain ⟨τ, rfl⟩ := surjective_torusMk t
          have hcurve : (fun s : ℝ ↦
              w₁ (Function.update (torusMk τ) i
                (torusMk τ i + (s : AddCircle (2 * Real.pi))))) =
              fun s : ℝ ↦ w₁ (torusMk (τ + s • Pi.single i 1)) := by
            ext s; rw [torusMk_update_add]; congr 1; ext k
            by_cases hk : k = i
            · subst hk; simp
            · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
          have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦
              w₁ (Function.update (torusMk τ) i
                (torusMk τ i + (s : AddCircle (2 * Real.pi))))) 0 := by
            rw [hcurve]
            exact ((hw₁.differentiable (by simp)) _).comp 0
              ((differentiableAt_id.smul_const _).const_add τ)
          exact deriv_mul_const hdiff (v x)
      obtain ⟨u₂, hu₂, hres⟩ := hstep (α i) u₁ hu₁
      refine ⟨u₂, hu₂, ?_⟩
      rw [List.foldr_cons, hrec, hres]
  let ψ' := TauCeti.iteratedFDerivAlong ℝ L ψ
  have hψ' : ContDiff ℝ ∞ ψ' := hψ.iteratedFDerivAlong L (by simp)
  obtain ⟨φ', hφ', hTeq⟩ := hTorus_fold (List.finRange m) φ ψ' hφ
  refine ⟨φ', ψ', L.length, L, hφ', hψ', rfl, fun x ↦ ?_, fun t x ↦ ?_⟩
  · have hofFn : L = List.ofFn (fun r : Fin L.length ↦ L.get r) := (List.ofFn_get L).symm
    have hval : ψ' x = iteratedFDeriv ℝ L.length ψ x (fun r ↦ L.get r) := by
      change TauCeti.iteratedFDerivAlong ℝ L ψ x = _
      conv_lhs => rw [hofFn]
      exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (ContDiff.of_le hψ (by simp))
        (fun r ↦ L.get r) x
    rw [hval, mul_one]
    calc ‖iteratedFDeriv ℝ L.length ψ x (fun r ↦ L.get r)‖
        ≤ ‖iteratedFDeriv ℝ L.length ψ x‖ * ∏ r : Fin L.length, ‖L.get r‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ L.length ψ x‖ := by
          have hprod1 : ∏ r : Fin L.length, ‖L.get r‖ = 1 :=
            Finset.prod_eq_one fun r _ ↦ hL_unit (L.get r) (List.get_mem L r)
          rw [hprod1, mul_one]
  · change ((List.finRange m).foldr _
      ((List.finRange n).foldr _ (fun p ↦ φ p.1 * ψ p.2))) (t, x) = _
    rw [hXeq, hTeq]

/-- Tensor product $(t, x) \mapsto \varphi(t) \psi(x)$ of a smooth torus function $\varphi$ and
a Schwartz function $\psi \in \mathcal{S}(\mathbb{R}^n)$ as an element of
`TorusEuclidSchwartz m n`. -/
@[expose] def tensorTorusSchwartz {m n : ℕ} (φ : Torus m → ℂ) (hφ : IsSmoothTorus φ)
    (ψ : 𝓢(Euclid n, ℂ)) : TorusEuclidSchwartz m n where
  toFun p := φ p.1 * ψ p.2
  smooth' := by
    rw [isSmoothTorusEuclid_def]
    exact (hφ.comp contDiff_fst).mul ((ψ.smooth ⊤).comp contDiff_snd)
  decay' α β γ := by
    obtain ⟨φ', ψ', d, _, hφ', _, _, hnorm, hEq⟩ := cover_tensor_deriv hφ (ψ.smooth ⊤) α β
    let img := (fun s : Fin m → ℝ ↦ ‖φ' (torusMk s)‖) '' torusCube m
    have hcomp : IsCompact img :=
      (isCompact_torusCube m).image (hφ'.continuous.comp continuous_torusMk).norm
    obtain ⟨M₁, hM₁⟩ := hcomp.bddAbove
    let C₁ : ℝ := max M₁ 0
    have hC₁ : ∀ t : Torus m, ‖φ' t‖ ≤ C₁ := fun t ↦ by
      obtain ⟨τ, hτ, rfl⟩ := exists_mem_torusCube t
      exact (hM₁ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
    obtain ⟨C₂, hC₂⟩ := ψ.decay' (multiIndexLen γ) d
    refine ⟨C₁ * max C₂ 0, fun t x ↦ ?_⟩
    rw [hEq, norm_mul, ← mul_assoc, mul_comm |euclidMonomial γ x| ‖φ' t‖, mul_assoc]
    refine mul_le_mul (hC₁ t) ?_ (by positivity) (le_max_right _ _)
    calc |euclidMonomial γ x| * ‖ψ' x‖
        ≤ ‖x‖ ^ multiIndexLen γ * ‖iteratedFDeriv ℝ d ψ x‖ := by
          refine mul_le_mul (abs_euclidMonomial_le_norm_pow γ x) ?_ (norm_nonneg _)
            (by positivity)
          simpa only [mul_one] using hnorm x
      _ ≤ max C₂ 0 := (hC₂ x).trans (le_max_left _ _)

@[simp]
theorem tensorTorusSchwartz_apply {m n : ℕ} (φ : Torus m → ℂ) (hφ : IsSmoothTorus φ)
    (ψ : 𝓢(Euclid n, ℂ)) (p : Torus m × Euclid n) :
    tensorTorusSchwartz φ hφ ψ p = φ p.1 * ψ p.2 := rfl

/-- Tensor product of a Fourier character $e^{i k \cdot t}$ on $\mathbb{T}^m$ and a Schwartz
function $\psi \in \mathcal{S}(\mathbb{R}^n)$ as an element of `TorusEuclidSchwartz m n`. -/
@[expose] def charTensorSchwartz {m n : ℕ} (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ)) :
    TorusEuclidSchwartz m n :=
  tensorTorusSchwartz (torusChar k) (isSmoothTorus_torusChar k) ψ

@[simp]
theorem charTensorSchwartz_apply {m n : ℕ} (k : Fin m → ℤ) (ψ : 𝓢(Euclid n, ℂ))
    (p : Torus m × Euclid n) :
    charTensorSchwartz k ψ p = torusChar k p.1 * ψ p.2 := rfl

private lemma pderivT_torusChar_mul {m n : ℕ} (i : Fin m) (k : Fin m → ℤ)
    (v : Euclid n → ℂ) (t : Torus m) (x : Euclid n) :
    pderivT i (fun p ↦ torusChar k p.1 * v p.2) (t, x) =
      (Complex.I * (k i : ℂ)) * (torusChar k t * v x) := by
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  rw [pderivT_def]
  have hcurve : (fun s : ℝ ↦
      torusChar k (Function.update (torusMk τ) i (torusMk τ i + (s : AddCircle (2 * Real.pi)))) *
        v x) =
      fun s : ℝ ↦ (torusChar k (torusMk τ) * v x) * Complex.exp (Complex.I * (k i : ℂ) * s) := by
    ext s
    rw [torusMk_update_add, torusChar_torusMk, torusChar_torusMk]
    have hsum : ∑ j : Fin m, (k j : ℂ) * (Function.update τ i (τ i + s) j : ℂ) =
        (∑ j : Fin m, (k j : ℂ) * (τ j : ℂ)) + (k i : ℂ) * (s : ℂ) := by
      have hdiff : ∑ j : Fin m,
          ((k j : ℂ) * (Function.update τ i (τ i + s) j : ℂ) - (k j : ℂ) * (τ j : ℂ)) =
          (k i : ℂ) * (s : ℂ) := by
        rw [Finset.sum_eq_single i]
        · simp [mul_add]
        · intro j _ hj; simp [Function.update_of_ne hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [← hdiff, Finset.sum_sub_distrib]
      ring
    have hexp : Complex.exp (Complex.I * ∑ j : Fin m, (k j : ℂ) * (τ j : ℂ)) =
        Complex.exp (∑ j : Fin m, Complex.I * ((k j : ℂ) * (τ j : ℂ))) := by
      rw [Finset.mul_sum]
    rw [hsum, mul_add (Complex.I : ℂ), Complex.exp_add, hexp]; ring_nf
  rw [hcurve]
  have hd : HasDerivAt (fun s : ℝ ↦ (torusChar k (torusMk τ) * v x) *
      Complex.exp (Complex.I * (k i : ℂ) * (s : ℂ)))
      ((torusChar k (torusMk τ) * v x) * (Complex.I * (k i : ℂ))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (k i : ℂ) * (s : ℂ))
        (Complex.I * (k i : ℂ)) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * (k i : ℂ)))
    simpa using ((h1.cexp).const_mul (torusChar k (torusMk τ) * v x))
  exact hd.deriv.trans (mul_comm _ _)

private lemma partialDerivTorusEuclid_charTensor {m n : ℕ} (k : Fin m → ℤ)
    {ψ : Euclid n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    ∃ L : List (Euclid n), L.length = multiIndexLen β ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
      ∀ t x, partialDerivTorusEuclid α β (fun p ↦ torusChar k p.1 * ψ p.2) (t, x) =
        (∏ i : Fin m, (Complex.I * (k i : ℂ)) ^ (α i)) *
          (torusChar k t * TauCeti.iteratedFDerivAlong ℝ L ψ x) := by
  have hEuclid_iter : ∀ (j : Fin n) (r : ℕ) (u : Torus m → ℂ) (w : Euclid n → ℂ),
      ContDiff ℝ ∞ w →
      ∃ w' : Euclid n → ℂ,
        w' = TauCeti.iteratedFDerivAlong ℝ (List.replicate r (EuclideanSpace.single j (1 : ℝ))) w ∧
        (pderivX j)^[r] (fun p : Torus m × Euclid n ↦ u p.1 * w p.2) =
          fun p ↦ u p.1 * w' p.2 := fun j r u ↦ by
    induction r with
    | zero => intro w _; exact ⟨w, by simp, rfl⟩
    | succ r ih =>
      intro w hw
      obtain ⟨w₁, hw₁_eq, hrec⟩ := ih w hw
      have hw₁ : ContDiff ℝ ∞ w₁ := hw₁_eq ▸ hw.iteratedFDerivAlong _ (by simp)
      refine ⟨fun x ↦ fderiv ℝ w₁ x (EuclideanSpace.single j 1), ?_, ?_⟩
      · ext x; rw [hw₁_eq, List.replicate_succ, TauCeti.iteratedFDerivAlong_cons_apply]
      · rw [Function.iterate_succ_apply', hrec]
        ext ⟨t, x⟩; rw [pderivX_def]
        have h1 : HasFDerivAt w₁ (fderiv ℝ w₁ x)
            (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
          simpa using ((hw₁.differentiable (by simp)) x).hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j 1) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
        exact ((h1.comp_hasDerivAt (0 : ℝ) h2).const_mul (u t)).deriv
  have hEuclid_fold : ∀ (l : List (Fin n)) (u : Torus m → ℂ) (w : Euclid n → ℂ),
      ContDiff ℝ ∞ w →
      ∃ L : List (Euclid n), L.length = (l.map β).sum ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
        l.foldr (fun j h ↦ (pderivX j)^[β j] h) (fun p : Torus m × Euclid n ↦ u p.1 * w p.2) =
          fun p ↦ u p.1 * TauCeti.iteratedFDerivAlong ℝ L w p.2 := by
    intro l u w hw
    induction l with
    | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
    | cons j ls ih =>
      obtain ⟨L₁, hlen₁, hL₁, hrec⟩ := ih
      have hw₁ : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ L₁ w) :=
        hw.iteratedFDerivAlong L₁ (by simp)
      obtain ⟨w₂, hw₂_eq, hstep⟩ := hEuclid_iter j (β j) u _ hw₁
      refine ⟨List.replicate (β j) (EuclideanSpace.single j 1) ++ L₁, ?_, ?_, ?_⟩
      · simp [hlen₁]
      · intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · obtain ⟨_, rfl⟩ := List.eq_of_mem_replicate hv1; simp
        · exact hL₁ v hv2
      · rw [List.foldr_cons, hrec, hstep, hw₂_eq, TauCeti.iteratedFDerivAlong_append]
  obtain ⟨L, hL_len, hL_unit, hXeq⟩ := hEuclid_fold (List.finRange n) (torusChar k) ψ hψ
  let ψ' := TauCeti.iteratedFDerivAlong ℝ L ψ
  have hTorus_iter : ∀ (i : Fin m) (r : ℕ) (c : ℂ),
      (pderivT i)^[r] (fun p : Torus m × Euclid n ↦ c * (torusChar k p.1 * ψ' p.2)) =
        fun p ↦ (c * (Complex.I * (k i : ℂ)) ^ r) * (torusChar k p.1 * ψ' p.2) := by
    intro i r c
    induction r generalizing c with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have ihc := ih c
      have heq : (pderivT i) ((pderivT i)^[r]
          (fun p : Torus m × Euclid n ↦ c * (torusChar k p.1 * ψ' p.2))) =
          pderivT i (fun p ↦ (c * (Complex.I * (k i : ℂ)) ^ r) *
            (torusChar k p.1 * ψ' p.2)) := by rw [ihc]
      rw [heq]
      ext ⟨t, x⟩
      rw [pderivT_def]
      have hderiv : deriv (fun s : ℝ ↦ (c * (Complex.I * (k i : ℂ)) ^ r) *
          (torusChar k (Function.update t i (t i + (s : AddCircle (2 * Real.pi)))) * ψ' x)) 0 =
          (c * (Complex.I * (k i : ℂ)) ^ r) *
            pderivT i (fun p ↦ torusChar k p.1 * ψ' p.2) (t, x) := by
        rw [pderivT_def, deriv_const_mul_field]
      change deriv (fun s : ℝ ↦ (c * (Complex.I * (k i : ℂ)) ^ r) *
          (torusChar k (Function.update t i (t i + (s : AddCircle (2 * Real.pi)))) *
            ψ' x)) 0 = _
      rw [hderiv, pderivT_torusChar_mul i k ψ' t x, pow_succ]; ring
  have hTorus_fold : ∀ (l : List (Fin m)),
      l.foldr (fun i h ↦ (pderivT i)^[α i] h) (fun p ↦ torusChar k p.1 * ψ' p.2) =
        fun p ↦ (l.map fun i ↦ (Complex.I * (k i : ℂ)) ^ (α i)).prod *
          (torusChar k p.1 * ψ' p.2) := by
    intro l
    induction l with
    | nil => simp
    | cons i ls ih =>
      rw [List.foldr_cons, ih]
      have hstep := hTorus_iter i (α i) (ls.map fun j ↦ (Complex.I * (k j : ℂ)) ^ (α j)).prod
      rw [hstep]
      ext ⟨t, x⟩; simp [mul_comm ((Complex.I * (k i : ℂ)) ^ α i)]
  refine ⟨L, hL_len.trans (by
    rw [multiIndexLen_def, ← Fin.sum_ofFn β]; congr 1
    exact List.ext_get (by simp) fun i _ _ ↦ by simp), hL_unit, fun t x ↦ ?_⟩
  change ((List.finRange m).foldr _ ((List.finRange n).foldr _
    (fun p ↦ torusChar k p.1 * ψ p.2))) (t, x) = _
  rw [hXeq]
  have hf := congr_fun (hTorus_fold (List.finRange m)) (t, x)
  have hprod : ((List.finRange m).map fun i ↦ (Complex.I * (k i : ℂ)) ^ (α i)).prod =
      ∏ i : Fin m, (Complex.I * (k i : ℂ)) ^ (α i) := by
    rw [← Fin.prod_ofFn]; congr 1; exact List.ext_get (by simp) fun i _ _ ↦ by simp
  rw [hf, hprod]

/-- Explicit seminorm bound for character tensor products `charTensorSchwartz k ψ` in terms of
`(1 + ‖k‖)^N` and Schwartz seminorms of `ψ`. -/
theorem schwartzTorusSeminorm_charTensorSchwartz_le {m n : ℕ} (k : Fin m → ℤ)
    (ψ : 𝓢(Euclid n, ℂ)) (α : Fin m → ℕ) (β γ : Fin n → ℕ) :
    schwartzTorusSeminorm m n α β γ (charTensorSchwartz k ψ) ≤
      (∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i)) *
        SchwartzMap.seminorm ℝ (multiIndexLen γ) (multiIndexLen β) ψ := by
  obtain ⟨L, hL_len, hL_unit, hEq⟩ := partialDerivTorusEuclid_charTensor k (ψ.smooth ⊤) α β
  refine schwartzTorusSeminorm_le_bound α β γ (charTensorSchwartz k ψ)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (apply_nonneg _ _)) fun t x ↦ ?_
  change |euclidMonomial γ x| *
      ‖partialDerivTorusEuclid α β (fun p ↦ torusChar k p.1 * ψ p.2) (t, x)‖ ≤ _
  rw [hEq t x, norm_mul, norm_mul, norm_torusChar, one_mul, norm_prod]
  have hnorm_prod : ∏ i : Fin m, ‖(Complex.I * (k i : ℂ)) ^ (α i)‖ =
      ∏ i : Fin m, ‖(k i : ℂ)‖ ^ (α i) := by
    refine Finset.prod_congr rfl fun i _ ↦ by simp [norm_pow]
  have hderiv_norm : ‖TauCeti.iteratedFDerivAlong ℝ L (ψ : Euclid n → ℂ) x‖ ≤
      ‖iteratedFDeriv ℝ (multiIndexLen β) (ψ : Euclid n → ℂ) x‖ := by
    have hofFn : L = List.ofFn (fun r : Fin L.length ↦ L.get r) := (List.ofFn_get L).symm
    have hval : TauCeti.iteratedFDerivAlong ℝ L (ψ : Euclid n → ℂ) x =
        iteratedFDeriv ℝ L.length (ψ : Euclid n → ℂ) x (fun r ↦ L.get r) := by
      conv_lhs => rw [hofFn]
      exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (ContDiff.of_le (ψ.smooth ⊤) (by simp)) (fun r ↦ L.get r) x
    rw [hval, ← hL_len]
    calc ‖iteratedFDeriv ℝ L.length (ψ : Euclid n → ℂ) x (fun r ↦ L.get r)‖
        ≤ ‖iteratedFDeriv ℝ L.length (ψ : Euclid n → ℂ) x‖ * ∏ r : Fin L.length, ‖L.get r‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ L.length (ψ : Euclid n → ℂ) x‖ := by
          have hprod1 : ∏ r : Fin L.length, ‖L.get r‖ = 1 :=
            Finset.prod_eq_one fun r _ ↦ hL_unit (L.get r) (List.get_mem L r)
          rw [hprod1, mul_one]
  rw [hnorm_prod, ← mul_assoc, mul_comm |euclidMonomial γ x| _, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  calc |euclidMonomial γ x| * ‖TauCeti.iteratedFDerivAlong ℝ L (ψ : Euclid n → ℂ) x‖
      ≤ ‖x‖ ^ multiIndexLen γ * ‖iteratedFDeriv ℝ (multiIndexLen β) (ψ : Euclid n → ℂ) x‖ :=
        mul_le_mul (abs_euclidMonomial_le_norm_pow γ x) hderiv_norm (norm_nonneg _) (by positivity)
    _ ≤ SchwartzMap.seminorm ℝ (multiIndexLen γ) (multiIndexLen β) ψ :=
        ψ.le_seminorm ℝ (multiIndexLen γ) (multiIndexLen β) x

/-- Smooth bump function $\chi \in C_c^\infty(\mathbb{R})$ supported in $[-1, 1]$ with
$\chi(0) = 1$. -/
def remarkBump (r : ℝ) : ℝ :=
  Real.smoothTransition (r + 1) * Real.smoothTransition (1 - r)

theorem contDiff_remarkBump : ContDiff ℝ ∞ remarkBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem remarkBump_zero : remarkBump 0 = 1 := by
  simp [remarkBump, Real.smoothTransition.one]

theorem remarkBump_eq_zero_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) : remarkBump r = 0 := by
  rcases abs_cases r with ⟨_, h0⟩ | ⟨_, h0⟩
  · have h1 : 1 - r ≤ 0 := by linarith
    simp [remarkBump, Real.smoothTransition.zero_of_nonpos h1]
  · have h2 : r + 1 ≤ 0 := by linarith
    simp [remarkBump, Real.smoothTransition.zero_of_nonpos h2]

theorem hasCompactSupport_remarkBump : HasCompactSupport remarkBump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
    fun r hr ↦ ?_
  rw [Function.mem_support] at hr
  by_contra hnot
  apply hr
  refine remarkBump_eq_zero_of_one_le_abs (not_lt.mp fun hlt ↦ hnot (abs_lt.mp hlt |>.imp le_of_lt
    le_of_lt))

private lemma contDiff_one_sub_cos_inv_bump :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      if 1 - Real.cos p.1 = 0 then (0 : ℝ)
      else (1 - Real.cos p.1)⁻¹ * remarkBump (p.2 - (1 - Real.cos p.1)⁻¹)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨θ, x⟩
  by_cases hc : 1 - Real.cos θ = 0
  · have hopen : IsOpen
        {q : ℝ × ℝ | 1 - Real.cos q.1 < (|x| + 2)⁻¹ ∧ |q.2| < |x| + 1} :=
      (isOpen_lt (continuous_const.sub (Real.continuous_cos.comp continuous_fst))
        continuous_const).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ, x),
        (if 1 - Real.cos q.1 = 0 then (0 : ℝ) else
          (1 - Real.cos q.1)⁻¹ * remarkBump (q.2 - (1 - Real.cos q.1)⁻¹)) = 0 := by
      refine Filter.Eventually.mono
        (hopen.mem_nhds ⟨by rw [hc]; positivity, by linarith [abs_nonneg x]⟩)
        fun q ⟨hq1, hq2⟩ ↦ ?_
      by_cases hq0 : 1 - Real.cos q.1 = 0
      · simp [hq0]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hq0 h).elim]
        have hpos : 0 < 1 - Real.cos q.1 :=
          lt_of_le_of_ne (sub_nonneg.mpr (Real.cos_le_one q.1)) (Ne.symm hq0)
        have hinv : |x| + 2 < (1 - Real.cos q.1)⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) hpos]; exact hq1
        have hdiff : 1 ≤ |q.2 - (1 - Real.cos q.1)⁻¹| := by
          have := neg_le_abs q.2
          have := le_abs_self ((1 - Real.cos q.1)⁻¹ - q.2)
          rw [abs_sub_comm]
          linarith [abs_le.mp hq2.le]
        rw [remarkBump_eq_zero_of_one_le_abs hdiff, mul_zero]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hopen : IsOpen {q : ℝ × ℝ | 1 - Real.cos q.1 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (Real.continuous_cos.comp continuous_fst))
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ, x),
        (if 1 - Real.cos q.1 = 0 then (0 : ℝ) else
          (1 - Real.cos q.1)⁻¹ * remarkBump (q.2 - (1 - Real.cos q.1)⁻¹)) =
        (1 - Real.cos q.1)⁻¹ * remarkBump (q.2 - (1 - Real.cos q.1)⁻¹) :=
      Filter.Eventually.mono (hopen.mem_nhds hc) fun q hq ↦ by simp [hq]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hsub : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 1 - Real.cos q.1) (θ, x) :=
      contDiffAt_const.sub (Real.contDiff_cos.contDiffAt.comp _ contDiffAt_fst)
    have hinv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (1 - Real.cos q.1)⁻¹) (θ, x) :=
      hsub.inv hc
    exact hinv.mul (contDiff_remarkBump.contDiffAt.comp _ (contDiffAt_snd.sub hinv))

/-- Smooth slice-compactly-supported counterexample
$f(t, x) = (1 - \cos t_0)^{-1} \chi(x_0 - (1 - \cos t_0)^{-1})$ (zero on $t_0 = 0$)
showing that $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R}) \subsetneq
\{f \in C^\infty(\mathbb{T}^1 \times \mathbb{R}) :
  \forall t,\, f(t, \cdot) \in \mathcal{S}(\mathbb{R})\}$. -/
def remarkCounterexample (p : Torus 1 × Euclid 1) : ℂ :=
  let θ : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 (p.1 0)).1
  let c : ℝ := 1 - Real.cos θ
  if c = 0 then 0 else ((c⁻¹ * remarkBump (p.2 0 - c⁻¹)) : ℂ)

private lemma remarkCounterexample_lift (τ : Fin 1 → ℝ) (x : Euclid 1) :
    liftTorusEuclid remarkCounterexample (τ, x) =
      if 1 - Real.cos (τ 0) = 0 then 0
      else (((1 - Real.cos (τ 0))⁻¹ * remarkBump (x 0 - (1 - Real.cos (τ 0))⁻¹) : ℝ) : ℂ) := by
  rw [liftTorusEuclid_apply]
  dsimp only [remarkCounterexample]
  simp only [torusMk_apply]
  have hcos : Real.cos ((AddCircle.equivIoc (2 * Real.pi) 0
      ((τ 0 : AddCircle (2 * Real.pi))) : ℝ)) = Real.cos (τ 0) := by
    let θ := (AddCircle.equivIoc (2 * Real.pi) 0 ((τ 0 : AddCircle (2 * Real.pi))) : ℝ)
    have hcoe : (θ : AddCircle (2 * Real.pi)) = (τ 0 : AddCircle (2 * Real.pi)) :=
      (AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply _
    have hsub : ((θ - τ 0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hcoe, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    have hθ : θ = τ 0 + (k : ℝ) * (2 * Real.pi) := by
      have : (k : ℝ) * (2 * Real.pi) = θ - τ 0 := by simpa [zsmul_eq_mul] using hk
      linarith
    change Real.cos θ = Real.cos (τ 0)
    rw [hθ]
    simpa [mul_comm (2 : ℝ) Real.pi, mul_assoc] using Real.cos_add_int_mul_two_pi (τ 0) k
  simp only [hcos]
  split_ifs <;> simp

theorem isSmooth_remarkCounterexample : IsSmoothTorusEuclid remarkCounterexample := by
  rw [isSmoothTorusEuclid_def]
  let pr : (Fin 1 → ℝ) × Euclid 1 → ℝ × ℝ := fun p ↦ (p.1 0, p.2 0)
  have hpr : ContDiff ℝ ∞ pr :=
    ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_fst).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd)
  have hfun : liftTorusEuclid remarkCounterexample =
      fun p ↦ ((if 1 - Real.cos (pr p).1 = 0 then (0 : ℝ)
        else (1 - Real.cos (pr p).1)⁻¹ * remarkBump ((pr p).2 - (1 - Real.cos (pr p).1)⁻¹) : ℝ) :
        ℂ) := by
    ext ⟨τ, x⟩
    rw [remarkCounterexample_lift τ x]
    split_ifs <;> simp [pr]
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_one_sub_cos_inv_bump.comp hpr)

theorem remarkCounterexample_slice_compactSupport (t : Torus 1) :
    HasCompactSupport (fun x : Euclid 1 ↦ remarkCounterexample (t, x)) ∧
      ContDiff ℝ ∞ (fun x : Euclid 1 ↦ remarkCounterexample (t, x)) := by
  let θ : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 (t 0) : ℝ)
  let c : ℝ := 1 - Real.cos θ
  have hsmooth : ContDiff ℝ ∞ (fun x : Euclid 1 ↦ remarkCounterexample (t, x)) := by
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    change ContDiff ℝ ∞ (liftTorusEuclid remarkCounterexample ∘ fun x ↦ (τ, x))
    exact isSmooth_remarkCounterexample.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨?_, hsmooth⟩
  by_cases hc : c = 0
  · have hzero : (fun x : Euclid 1 ↦ remarkCounterexample (t, x)) = 0 := by
      ext x; simp [remarkCounterexample, θ, c, hc]
    rw [hzero]; exact HasCompactSupport.zero
  · have hsub : Function.support (fun x : Euclid 1 ↦ remarkCounterexample (t, x)) ⊆
        Metric.closedBall (0 : Euclid 1) (|c⁻¹| + 1) := by
      intro x hx
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hfar
      push Not at hfar
      have hcoord : |c⁻¹| + 1 < |x 0| := by
        simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hfar
      have hdiff : 1 ≤ |x 0 - c⁻¹| := by
        have := abs_sub_abs_le_abs_sub (x 0) c⁻¹
        linarith
      apply hx
      simp only [remarkCounterexample]
      rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
      have hbd_zero :
          remarkBump (x 0 - (1 - Real.cos (AddCircle.equivIoc (2 * Real.pi) 0 (t 0)).1)⁻¹) = 0 :=
        remarkBump_eq_zero_of_one_le_abs hdiff
      rw [hbd_zero, Complex.ofReal_zero, mul_zero]
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _) hsub

theorem remarkCounterexample_not_bounded :
    ¬ ∃ C : ℝ, ∀ p : Torus 1 × Euclid 1, ‖remarkCounterexample p‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hpos_seq : ∀ n : ℕ, 0 < 1 - Real.cos (1 / (n + 1 : ℝ)) := fun n ↦ by
    have h0 : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hlt : 1 / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; norm_cast; omega
    have hpi : 1 / (n + 1 : ℝ) ≤ Real.pi := hlt.trans (by linarith [Real.two_le_pi])
    have hcos : Real.cos (1 / (n + 1 : ℝ)) < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
    linarith
  have hex : ∃ n : ℕ, C < (1 - Real.cos (1 / (n + 1 : ℝ)))⁻¹ := by
    have htend : Tendsto (fun n : ℕ ↦ (1 - Real.cos (1 / (n + 1 : ℝ)))⁻¹) atTop atTop := by
      have hzero : Tendsto (fun n : ℕ ↦ 1 - Real.cos (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ ↦ Real.cos (1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.cos 0)) :=
          (Real.continuous_cos.tendsto 0).comp h1
        simpa [Real.cos_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
      exact tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
          (Filter.Eventually.of_forall hpos_seq))
    exact (htend.eventually_gt_atTop C).exists
  obtain ⟨n, hn⟩ := hex
  let θ : ℝ := 1 / (n + 1 : ℝ)
  let c : ℝ := 1 - Real.cos θ
  have hc_pos : 0 < c := hpos_seq n
  let τ : Fin 1 → ℝ := fun _ ↦ θ
  let x : Euclid 1 := EuclideanSpace.single 0 c⁻¹
  have hval : remarkCounterexample (torusMk τ, x) = (c⁻¹ : ℂ) := by
    have h1 := remarkCounterexample_lift τ x
    rw [liftTorusEuclid_apply] at h1
    have hx0 : x 0 = c⁻¹ := by simp [x]
    have hc_def : 1 - Real.cos (τ 0) = c := rfl
    rw [h1, hc_def, ite_eq_right_iff.mpr fun h ↦ (hc_pos.ne' h).elim, hx0, sub_self,
      remarkBump_zero, mul_one, Complex.ofReal_inv]
  have hnorm : ‖remarkCounterexample (torusMk τ, x)‖ = c⁻¹ := by
    rw [hval, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  linarith [hC (torusMk τ, x)]

theorem remarkCounterexample_not_torusEuclidSchwartz :
    ¬ ∃ f : TorusEuclidSchwartz 1 1, (f : Torus 1 × Euclid 1 → ℂ) = remarkCounterexample := by
  rintro ⟨f, hf⟩
  apply remarkCounterexample_not_bounded
  refine ⟨schwartzTorusSeminorm 1 1 0 0 0 f, fun ⟨t, x⟩ ↦ ?_⟩
  rw [← hf]
  exact norm_apply_le_schwartzTorusSeminorm f t x


end

end Papers.arxiv_2306_15578

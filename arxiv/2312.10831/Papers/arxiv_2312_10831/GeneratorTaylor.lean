module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.DirichletStein
public import Papers.arxiv_2312_10831.InterpolatorDerivs
public import Papers.arxiv_2312_10831.SteinFactors

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Probability.Distributions.Multinomial.Marginal

/-!
# Trimmed-Simplex Localization, Boundary Bounds, and Third-Order Taylor Expansion

Formalizes the trimmed-simplex stencil localization (`\label{eq:inside}`), boundary and Stein
generator bounds (`\label{lem:secondterm}`), third-order multivariate Taylor expansion of the
discrete Wright–Fisher generator (`\label{eq:AGX}`), third-moment error bound (`\label{eq:v3}`),
and the sharp binomial lower-tail bound for `\label{eq:v4}` from
`Prelimit_WF.tex` (`arXiv:2312.10831v1`), all proved under standard
Lean axioms.

## Main declarations

- **Trimmed-simplex stencil localization** (`\label{eq:inside}`):
  `gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex`,
  `one_sub_sum_gridPoint_ge_of_mem_closedTrimmedSimplex`,
  `wfGenerator_congr_interpOp_steinSol`, `interpOp_wfGenerator_interpOp_steinSol_eq`.
- **Boundary and Stein generator bounds** (`\label{lem:secondterm}`):
  `abs_le_abs_zero_add_of_mem_discreteSmoothClass`, `exists_abs_interpOp_le_abs_zero_add`,
  `exists_abs_dirichletGenerator_interpOp_steinSol_le`,
  `exists_abs_dirichletGenerator_interpOp_steinSol_dirichletMutProb_le`.
- **Third-order Taylor expansion** (`\label{eq:AGX}`): `taylor3Rem`, `exists_taylor3Rem_eq_segment`,
  `wfTaylorRem`, `wfGenerator_eq_taylor3`, `interpOp_wfGenerator_eq_taylor3`.
- **Third-moment error and binomial tail bounds** (`\label{eq:v3}`, `\label{eq:v4}`):
  `exists_abs_interpOp_wfStepThird_partDeriv_le`, `exists_pow_five_mul_wfStepLaw_last_tail_le`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`):
  Lemma 2.6, eqs. (B.1), (B.2), (B.5), (B.6).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_10831

/-! ### Trimmed-simplex stencil localization (`\label{eq:inside}`) -/

private lemma sum_gridPoint_add_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N)
    {idx : Fin (K - 1) → ℕ} {M : ℕ} (hidx : ∀ j, idx j ≤ M) :
    ∑ j : Fin (K - 1),
        gridPoint (1 / (N : ℝ)) (gridFloor (1 / (N : ℝ)) x + fun j ↦ (idx j : ℤ)) j ≤
      1 - 10 * (K : ℝ) / Real.sqrt (N : ℝ) + (M : ℝ) * (K : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKsub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by rw [Nat.cast_sub hK, Nat.cast_one]; linarith
  have hsum : ∑ j : Fin (K - 1),
        gridPoint (1 / (N : ℝ)) (gridFloor (1 / (N : ℝ)) x + fun j ↦ (idx j : ℤ)) j ≤
      ∑ j : Fin (K - 1), (x j + (M : ℝ) / (N : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦ by
      simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast, mul_add]
      refine add_le_add (mul_gridFloor_le (one_div_pos.mpr hNpos) x j) ?_
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hidx j)) hNpos.le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have h2 := add_le_add (sum_le_of_mem_closedTrimmedSimplex hx).2
    (mul_le_mul_of_nonneg_right hKsub (by positivity : 0 ≤ (M : ℝ) / (N : ℝ)))
  linarith [show (K : ℝ) * ((M : ℝ) / (N : ℝ)) = (M : ℝ) * (K : ℝ) / (N : ℝ) by ring]

/-- Stencil localization (`\label{eq:inside}`): for `x ∈ closedTrimmedSimplex K N` and any
nonnegative integer offset `idx ≤ 10`, $\delta(\bm{k}(\bm{x}) + \bm{i}) \in \nabla^K$. -/
theorem gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex {K N : ℕ} (hK : 1 ≤ K)
    (hN : 0 < N) {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N)
    {idx : Fin (K - 1) → ℕ} (hidx : ∀ j, idx j ≤ 10) :
    gridPoint (1 / (N : ℝ)) (gridFloor (1 / (N : ℝ)) x + fun j ↦ (idx j : ℤ)) ∈
      wfSimplexGrid K N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  have hx0 := (mem_closedSimplex_iff.mp (closedTrimmedSimplex_subset_closedSimplex K N hx)).1
  rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
  refine ⟨⟨fun j ↦ ?_, ?_⟩, gridPoint_mem_scaledGrid _ _⟩
  · have hfl : (0 : ℝ) ≤ (gridFloor (1 / (N : ℝ)) x j : ℝ) := by
      rw [gridFloor_apply]; exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (hx0 j) hδ.le)
    simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast]
    exact mul_nonneg hδ.le (add_nonneg hfl (Nat.cast_nonneg _))
  · have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have hdiv_le : 10 * (K : ℝ) / (N : ℝ) ≤ 10 * (K : ℝ) / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hNpos)
        (by nlinarith [Real.mul_self_sqrt hNpos.le])
    have hsum := sum_gridPoint_add_le hK hN hx hidx; push_cast at hsum; linarith

/-- Lower margin bound on the $K$-th coordinate at any active 4-stencil point of
`x ∈ closedTrimmedSimplex K N`. -/
theorem one_sub_sum_gridPoint_ge_of_mem_closedTrimmedSimplex {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N)
    {idx : Fin (K - 1) → ℕ} (hidx : ∀ j, idx j ≤ 4) :
    10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤
      1 - ∑ j, gridPoint (1 / (N : ℝ)) (gridFloor (1 / (N : ℝ)) x + fun j ↦ (idx j : ℤ)) j := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := sum_gridPoint_add_le hK hN hx hidx; push_cast at hsum
  have h4le10 : (4 : ℝ) * (K : ℝ) / (N : ℝ) ≤ 10 * (K : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ K by positivity]) hNpos.le
  have hrew : 10 * (K : ℝ) / Real.sqrt (N : ℝ) - 10 * (K : ℝ) / (N : ℝ) =
      10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) := by
    field_simp [hNpos.ne', (Real.sqrt_pos.mpr hNpos).ne']; nlinarith [Real.mul_self_sqrt hNpos.le]
  linarith

private lemma interpOp_congr_of_mem_closedTrimmedSimplex {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {f₁ f₂ : (Fin (K - 1) → ℝ) → ℝ} (heq : Set.EqOn f₁ f₂ (wfSimplexGrid K N))
    {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N) :
    interpOp (1 / (N : ℝ)) f₁ x = interpOp (1 / (N : ℝ)) f₂ x := by
  rw [interpOp_def, interpOp_def]
  exact Finset.sum_congr rfl fun idx _ ↦ congrArg _ (heq
    (gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
      (idx := fun j ↦ (idx j : ℕ)) fun j ↦ by have := (idx j).2; omega))

/-- On $\nabla^K$, $\mathcal{G}_{\bm{U}}(A f_h)$ agrees with $\mathcal{G}_{\bm{U}} f_h$. -/
theorem wfGenerator_congr_interpOp_steinSol {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum
        (interpOp (1 / (N : ℝ)) (steinSol hK hN hp_pos hp_sum h)) u =
      wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum (steinSol hK hN hp_pos hp_sum h) u :=
  wfGenerator_congr_of_eqOn hK hN (fun m ↦ (hp_pos m).le) hp_sum
    (fun _ hy ↦ interpOp_eq_self_of_mem_scaledGrid (one_div_pos.mpr (Nat.cast_pos.mpr hN)) _
      (mem_wfSimplexGrid_iff.mp hy).2) hu

/-- On $\bar{\nabla}^K_N$, $A(\mathcal{G}_{\bm{U}} A f_h)(\bm{x}) = \mathbb{E}[h(\bm{U})] -
A h(\bm{x})$. -/
theorem interpOp_wfGenerator_interpOp_steinSol_eq {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N) :
    interpOp (1 / (N : ℝ))
        (wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum
          (interpOp (1 / (N : ℝ)) (steinSol hK hN hp_pos hp_sum h))) x =
      (∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) - interpOp (1 / (N : ℝ)) h x := by
  have heq : Set.EqOn
      (wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum
        (interpOp (1 / (N : ℝ)) (steinSol hK hN hp_pos hp_sum h)))
      (fun u ↦ (∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) - h u) (wfSimplexGrid K N) :=
    fun u hu ↦ by
      rw [wfGenerator_congr_interpOp_steinSol hK hN hp_pos hp_sum h hu,
        wfGenerator_steinSol hK hN hp_pos hp_sum h hu]
  rw [interpOp_congr_of_mem_closedTrimmedSimplex hK hN heq hx, interpOp_fun_sub, interpOp_const]

/-! ### Boundary and Stein generator bounds (`\label{lem:secondterm}`) -/

/-- Uniform bound $|h(\bm{u})| \le |h(0)| + c$ on $\nabla^K$ for
$h \in \mathcal{M}_{\mathrm{disc}, 4}(c)$. -/
theorem abs_le_abs_zero_add_of_mem_discreteSmoothClass {K N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : 0 ≤ c) {h : (Fin (K - 1) → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) 4 c) {u : Fin (K - 1) → ℝ}
    (hu : u ∈ wfSimplexGrid K N) :
    |h u| ≤ |h 0| + c := by
  have hu' := mem_wfSimplexGrid_iff.mp hu
  obtain ⟨k, rfl⟩ := mem_scaledGrid_iff.mp hu'.2
  have h1 := (abs_sub_zero_le_of_mem_discreteSmoothClass
    (one_div_pos.mpr (Nat.cast_pos.mpr hN)) (by decide : 1 ≤ 4) hh k).trans
    ((mul_le_mul_of_nonneg_left (vecL1Norm_le_one_of_mem_closedSimplex hu'.1) hc).trans_eq
      (mul_one c))
  linarith [abs_sub_abs_le_abs_sub (h (gridPoint (1 / (N : ℝ)) k)) (h 0)]

/-- Uniform bound $|A h(\bm{z})| \le |h(0)| + C(K)\, c$ on $\bar{\nabla}^K$ for
$h \in \mathcal{M}_{\mathrm{disc}, 4}(c)$ (`\label{lem:secondterm}`). -/
theorem exists_abs_interpOp_le_abs_zero_add (K : ℕ) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N → ∀ {c : ℝ}, 0 ≤ c → ∀ {h : (Fin (K - 1) → ℝ) → ℝ},
      h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) 4 c →
      ∀ z ∈ closedSimplex (K - 1),
        |interpOp (1 / (N : ℝ)) h z| ≤ |h 0| + C * c := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_multiPartDeriv_interpOp (K - 1)
  refine ⟨C, hC, fun {N} hN {c} hc {h} hh z hz ↦ ?_⟩
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hpd (i : Fin (K - 1)) (w : Fin (K - 1) → ℝ) :
      |partDeriv i (interpOp (1 / (N : ℝ)) h) w| ≤ C * c := by
    rw [show partDeriv i (interpOp (1 / (N : ℝ)) h) w =
        multiPartDeriv (Pi.single i 1) (interpOp (1 / (N : ℝ)) h) w by
      rw [multiPartDeriv_single, Function.iterate_one]]
    have h1 := hbound hδ h (Pi.single i 1) (by simp) w (M := c * (1 / (N : ℝ)))
      (mul_nonneg hc hδ.le) fun idx _ ↦ by
        simpa using (mem_discreteSmoothClass_iff.mp hh) (Pi.single i 1) (by simp) (by simp)
          (gridFloor (1 / (N : ℝ)) w + fun j ↦ (idx j : ℤ))
    simpa [hδ.ne'] using h1.trans_eq (by rw [multiIdxOrder_single, pow_one]; field_simp [hδ.ne'])
  have hmv := abs_sub_le_of_partDeriv_le ((contDiff_three_interpOp hδ h).differentiable
    (by norm_num)) z 0 fun i w _ _ ↦ hpd i w
  rw [show interpOp (1 / (N : ℝ)) h 0 = h 0 by
      simpa [gridPoint_zero] using interpOp_gridPoint hδ h 0, sub_zero] at hmv
  have h1 := hmv.trans ((mul_le_mul_of_nonneg_left (vecL1Norm_le_one_of_mem_closedSimplex hz)
    (mul_nonneg hC.le hc)).trans_eq (mul_one _))
  linarith [abs_sub_abs_le_abs_sub (interpOp (1 / (N : ℝ)) h z) (h 0)]

/-- Uniform bound $|\mathcal{G}_{\bm{Z}} A f_h(\bm{z})| \le C(\bm{\beta}, K)\, N^3 B_1(f_h)$
on $\bar{\nabla}^K$ (`\label{lem:secondterm}`). -/
theorem exists_abs_dirichletGenerator_interpOp_steinSol_le {K : ℕ} (hK : 1 ≤ K)
    {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
      (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) {z : Fin (K - 1) → ℝ},
      z ∈ closedSimplex (K - 1) →
      |dirichletGenerator β (interpOp (1 / (N : ℝ)) (steinSol hK hN hp_pos hp_sum h)) z| ≤
        C * (N : ℝ) ^ 3 * wfDiffSeminorm K N 1 (steinSol hK hN hp_pos hp_sum h) := by
  let s : ℝ := ∑ m : Fin K, β m
  have hs_pos : 0 < s := Finset.sum_pos (fun m _ ↦ hβ m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨C₁, hC₁, hbound⟩ := exists_bound_multiPartDeriv_interpOp (K - 1)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  refine ⟨(2 * (K : ℝ) ^ 2 + s * (K : ℝ)) * (K : ℝ) * C₁, by positivity,
    fun {N} hN {p} hp_pos hp_sum h {z} hz ↦ ?_⟩
  let δ : ℝ := 1 / (N : ℝ); let f := steinSol hK hN hp_pos hp_sum h
  let B₁ := wfDiffSeminorm K N 1 f; let M : ℝ := C₁ * (K : ℝ) * (N : ℝ) ^ 3 * B₁
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  have hB₁ : 0 ≤ B₁ := wfDiffSeminorm_nonneg K N 1 f
  have hM : 0 ≤ M := by positivity
  have hpd (a : Fin (K - 1) → ℕ) (ha : multiIdxOrder a ≤ 2) :
      |multiPartDeriv a (interpOp δ f) z| ≤ 2 ^ multiIdxOrder a * M := by
    have h1 := hbound hδ f a (by omega) z (M := 2 ^ multiIdxOrder a * ((K : ℝ) * (N : ℝ) * B₁))
      (by positivity) fun idx _ ↦
        abs_multiFwdDiff_le_two_pow_mul (M := (K : ℝ) * (N : ℝ) * B₁) fun _ _ ↦
          abs_steinSol_le_mul_wfDiffSeminorm hK hN hp_pos hp_sum h _
    rw [show δ⁻¹ = (N : ℝ) by simp [δ]] at h1
    calc |multiPartDeriv a (interpOp δ f) z|
        ≤ C₁ * (N : ℝ) ^ multiIdxOrder a *
            (2 ^ multiIdxOrder a * ((K : ℝ) * (N : ℝ) * B₁)) := h1
      _ = 2 ^ multiIdxOrder a * (C₁ * (K : ℝ) * B₁) * (N : ℝ) ^ (multiIdxOrder a + 1) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ multiIdxOrder a * (C₁ * (K : ℝ) * B₁) * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hNge1 (by omega)) (by positivity)
      _ = 2 ^ multiIdxOrder a * M := by dsimp [M]; ring
  have hpd1 (i : Fin (K - 1)) : |partDeriv i (interpOp δ f) z| ≤ 2 * M := by
    simpa [multiPartDeriv_single, multiIdxOrder_single] using hpd (Pi.single i 1) (by simp)
  have hpd2 (i j : Fin (K - 1)) : |partDeriv i (partDeriv j (interpOp δ f)) z| ≤ 4 * M := by
    rw [show partDeriv j (interpOp δ f) = multiPartDeriv (Pi.single j 1) (interpOp δ f) from
        funext fun w ↦ by rw [multiPartDeriv_single, Function.iterate_one],
      partDeriv_multiPartDeriv_of_contDiff
        ((contDiff_three_interpOp hδ f).of_le (by rw [multiIdxOrder_single]; norm_num))]
    have h2 := hpd (Pi.single j 1 + Pi.single i 1)
      (by simp [multiIdxOrder_add, multiIdxOrder_single])
    rw [multiIdxOrder_add, multiIdxOrder_single, multiIdxOrder_single] at h2
    simpa [show (2 : ℝ) ^ (1 + 1) = 4 by norm_num] using h2
  have hz' := mem_closedSimplex_iff.mp hz
  have hz_le1 (i : Fin (K - 1)) : z i ≤ 1 :=
    (Finset.single_le_sum (fun r _ ↦ hz'.1 r) (Finset.mem_univ i)).trans hz'.2
  have hcoef1 (i : Fin (K - 1)) : |β ⟨i.1, by omega⟩ - s * z i| ≤ s := by
    have hβi_le := Finset.single_le_sum (fun m _ ↦ (hβ m).le) (Finset.mem_univ ⟨i.1, by omega⟩)
    rw [abs_le]; constructor <;> nlinarith [hβ ⟨i.1, by omega⟩, hz'.1 i, hz_le1 i]
  have hcoef2 (i j : Fin (K - 1)) : |z i * ((if i = j then (1 : ℝ) else 0) - z j)| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith [hz'.1 i, hz_le1 i, hz'.1 j, hz_le1 j]
  have hKsub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by rw [Nat.cast_sub hK, Nat.cast_one]; linarith
  have hsum2 : |∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
        z i * ((if i = j then (1 : ℝ) else 0) - z j) *
        partDeriv i (partDeriv j (interpOp δ f)) z| ≤ 4 * (K : ℝ) ^ 2 * M := by
    have h1 : |∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          z i * ((if i = j then (1 : ℝ) else 0) - z j) *
          partDeriv i (partDeriv j (interpOp δ f)) z| ≤
        ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1), (4 * M) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hcoef2 i j) (hpd2 i j) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hsq : ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
    nlinarith
  have hsum1 : |∑ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - s * z i) *
        partDeriv i (interpOp δ f) z| ≤ 2 * s * (K : ℝ) * M := by
    have h1 : |∑ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - s * z i) *
          partDeriv i (interpOp δ f) z| ≤
        ∑ _i : Fin (K - 1), (s * (2 * M)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hcoef1 i) (hpd1 i) (abs_nonneg _) hs_pos.le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg hs_pos.le hM]
  rw [dirichletGenerator_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri := (abs_add_le _ _).trans (add_le_add hsum2 hsum1)
  dsimp [M] at htri; nlinarith

/-- Specialization of `exists_abs_dirichletGenerator_interpOp_steinSol_le` to Dirichlet-scaled
mutation probabilities $p_m = \beta_m / (2 N)$ (`\label{lem:secondterm}`). -/
theorem exists_abs_dirichletGenerator_interpOp_steinSol_dirichletMutProb_le {K : ℕ} (hK : 1 ≤ K)
    {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N)
      (hp_pos : ∀ m, 0 < dirichletMutProb β N m)
      (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1)
      (h : (Fin (K - 1) → ℝ) → ℝ) {z : Fin (K - 1) → ℝ},
      z ∈ closedSimplex (K - 1) →
      |dirichletGenerator β
          (interpOp (1 / (N : ℝ)) (steinSol hK hN hp_pos hp_sum h)) z| ≤
        C * (1 / (N : ℝ))⁻¹ ^ 3 *
          wfDiffSeminorm K N 1 (steinSol hK hN hp_pos hp_sum h) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_dirichletGenerator_interpOp_steinSol_le hK hβ
  exact ⟨C, hC, fun {N} hN hp_pos hp_sum h {z} hz ↦ by
    simpa [one_div, inv_inv] using hbound hN hp_pos hp_sum h hz⟩

/-! ### Third-order multivariate Taylor expansion (`\label{eq:AGX}`) -/

/-- Pointwise third-order multivariate Taylor remainder of `F` around `u` evaluated at `y`. -/
def taylor3Rem {d : ℕ} (F : (Fin d → ℝ) → ℝ) (u y : Fin d → ℝ) : ℝ :=
  F y - F u
    - ∑ i : Fin d, (y i - u i) * partDeriv i F u
    - (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (y i - u i) * (y j - u j) * partDeriv i (partDeriv j F) u
    - (1 / 6 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        (y i - u i) * (y j - u j) * (y k - u k) *
          partDeriv i (partDeriv j (partDeriv k F)) u

/-- Definitional expansion of `taylor3Rem`. -/
theorem taylor3Rem_def {d : ℕ} (F : (Fin d → ℝ) → ℝ) (u y : Fin d → ℝ) :
    taylor3Rem F u y =
      F y - F u
        - ∑ i : Fin d, (y i - u i) * partDeriv i F u
        - (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            (y i - u i) * (y j - u j) * partDeriv i (partDeriv j F) u
        - (1 / 6 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            (y i - u i) * (y j - u j) * (y k - u k) *
              partDeriv i (partDeriv j (partDeriv k F)) u := by rfl

/-- The third-order Taylor remainder vanishes when `y = u`. -/
@[simp]
theorem taylor3Rem_self {d : ℕ} (F : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :
    taylor3Rem F u u = 0 := by simp [taylor3Rem_def]

private lemma hasDerivAt_comp_line {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (u v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (u + s • v))
      (∑ i : Fin d, v i * partDeriv i g (u + t • v)) t := by
  classical
  have hcomp := (hg (u + t • v)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const v).const_add u :
      HasDerivAt (fun s : ℝ ↦ u + s • v) v t)
  have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hval : fderiv ℝ g (u + t • v) v = ∑ i : Fin d, v i * partDeriv i g (u + t • v) := by
    conv_lhs => arg 2; rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, partDeriv_eq_fderiv (hg (u + t • v))]
  rwa [hval] at hcomp

/-- Lagrange-type third-order Taylor remainder representation for a `C^3` function on
$\mathbb{R}^d$ along the segment joining `u` and `y`. -/
theorem exists_taylor3Rem_eq_segment {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (u y : Fin d → ℝ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      taylor3Rem F u y =
        (1 / 6 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (y i - u i) * (y j - u j) * (y k - u k) *
            (partDeriv i (partDeriv j (partDeriv k F)) (u + θ • (y - u)) -
              partDeriv i (partDeriv j (partDeriv k F)) u) := by
  let v : Fin d → ℝ := y - u
  let φ : ℝ → ℝ := fun s ↦ F (u + s • v)
  have hφ_cd : ContDiff ℝ (2 + 1 : ℕ) φ :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hF1_cd (k : Fin d) : ContDiff ℝ 2 (partDeriv k F) := contDiff_partDeriv (n := 2) hF
  have hd1 : iteratedDeriv 1 φ = fun t ↦ ∑ k : Fin d, v k * partDeriv k F (u + t • v) := by
    ext t; rw [iteratedDeriv_one]
    exact (hasDerivAt_comp_line (hF.differentiable (by norm_num)) u v t).deriv
  have hd2 : iteratedDeriv 2 φ = fun t ↦
      ∑ j : Fin d, ∑ k : Fin d, v j * v k * partDeriv j (partDeriv k F) (u + t • v) := by
    ext t; rw [iteratedDeriv_succ, hd1]
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_comp_line ((hF1_cd k).differentiable (by norm_num)) u v t).const_mul (v k)
    rw [hsum.deriv]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hd3 (t : ℝ) : iteratedDeriv 3 φ t =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        v i * v j * v k * partDeriv i (partDeriv j (partDeriv k F)) (u + t • v) := by
    rw [iteratedDeriv_succ, hd2]
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hasDerivAt_comp_line ((contDiff_partDeriv (i := j) (n := 1) (hF1_cd k)).differentiable
          (by norm_num)) u v t).const_mul (v j * v k)
    rw [hsum.deriv]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨θ, hθ_mem, hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x₀ := 0) (x := 1) (n := 2)
      (by norm_num) hφ_cd.contDiffOn
  have hwithin (m : ℕ) (hm : m ≤ 2) :
      iteratedDerivWithin m φ (Set.uIcc (0 : ℝ) 1) 0 = iteratedDeriv m φ 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact uniqueDiffOn_Icc (by norm_num))
      (hφ_cd.contDiffAt.of_le (by exact_mod_cast (by omega : m ≤ 2 + 1))) Set.left_mem_uIcc
  have htay : taylorWithinEval φ 2 (Set.uIcc (0 : ℝ) 1) 0 1 =
      φ 0 + iteratedDeriv 1 φ 0 + (1 / 2 : ℝ) * iteratedDeriv 2 φ 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hwithin 0 (by decide), hwithin 1 (by decide), hwithin 2 (by decide),
      iteratedDeriv_zero, Nat.factorial, sub_zero, one_pow, smul_eq_mul]; norm_num
  refine ⟨θ, Set.Ioo_subset_Icc_self
    (by rwa [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ_mem), ?_⟩
  rw [htay, show φ 0 = F u by simp [φ], show φ 1 = F y by simp [φ, v],
    show iteratedDeriv 1 φ 0 = ∑ i, (y i - u i) * partDeriv i F u by simpa [v] using congrFun hd1 0,
    show iteratedDeriv 2 φ 0 = ∑ i, ∑ j, (y i - u i) * (y j - u j) * partDeriv i (partDeriv j F) u
      by simpa [v] using congrFun hd2 0] at hlag
  have h3_0 : iteratedDeriv 3 φ 0 = ∑ i, ∑ j, ∑ k,
      (y i - u i) * (y j - u j) * (y k - u k) * partDeriv i (partDeriv j (partDeriv k F)) u := by
    simpa [v] using hd3 0
  have hrem : taylor3Rem F u y = (1 / 6 : ℝ) * (iteratedDeriv 3 φ θ - iteratedDeriv 3 φ 0) := by
    rw [taylor3Rem_def, ← h3_0]; norm_num [Nat.factorial] at hlag; linarith
  rw [hrem, show iteratedDeriv 3 φ θ = ∑ i, ∑ j, ∑ k, (y i - u i) * (y j - u j) * (y k - u k) *
      partDeriv i (partDeriv j (partDeriv k F)) (u + θ • (y - u)) by simpa [v] using hd3 θ, h3_0]
  congr 1; simp only [← Finset.sum_sub_distrib, ← mul_sub]

/-- Expected third-order Taylor remainder
$\epsilon(\bm{u}) = \mathbb{E}_{\bm{u}}[\mathrm{taylor3Rem}(F, \bm{u}, \bm{U}(1))]$. -/
def wfTaylorRem {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (F : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) : ℝ :=
  ∫ y, taylor3Rem F u y ∂wfStepLaw hK N hp_nonneg hp_sum u

/-- Definitional expansion of `wfTaylorRem`. -/
theorem wfTaylorRem_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (F : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) :
    wfTaylorRem hK N hp_nonneg hp_sum F u =
      ∫ y, taylor3Rem F u y ∂wfStepLaw hK N hp_nonneg hp_sum u := by rfl

/-- Exact third-order Taylor expansion of the discrete Wright–Fisher generator
$\mathcal{G}_{\bm{U}} F(\bm{u})$. -/
theorem wfGenerator_eq_taylor3 {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (F : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum F u =
      (∑ i, wfStepMean hK N hp_nonneg hp_sum i u * partDeriv i F u) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, wfStepCov hK N hp_nonneg hp_sum i j u *
        partDeriv i (partDeriv j F) u) +
      (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, wfStepThird hK N hp_nonneg hp_sum i j k u *
        partDeriv i (partDeriv j (partDeriv k F)) u) +
      wfTaylorRem hK N hp_nonneg hp_sum F u := by
  let _ := isProbabilityMeasure_wfStepLaw hK N hp_nonneg hp_sum u
  have hint := fun g : (Fin (K - 1) → ℝ) → ℝ ↦ integrable_wfStepLaw hK N hp_nonneg hp_sum u g
  have hrem : wfTaylorRem hK N hp_nonneg hp_sum F u =
      ((∫ y, F y ∂wfStepLaw hK N hp_nonneg hp_sum u) - F u)
      - (∑ i, wfStepMean hK N hp_nonneg hp_sum i u * partDeriv i F u)
      - (1 / 2 : ℝ) * (∑ i, ∑ j, wfStepCov hK N hp_nonneg hp_sum i j u *
          partDeriv i (partDeriv j F) u)
      - (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, wfStepThird hK N hp_nonneg hp_sum i j k u *
          partDeriv i (partDeriv j (partDeriv k F)) u) := by
    rw [wfTaylorRem_def]; simp_rw [taylor3Rem_def]
    rw [integral_sub (hint _) (hint _), integral_sub (hint _) (hint _),
      integral_sub (hint _) (hint _), integral_sub (hint _) (hint _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    simp_rw [integral_finsetSum _ fun _ _ ↦ hint _, integral_mul_const,
      ← wfStepMean_def, ← wfStepCov_def, ← wfStepThird_def]
  rw [wfGenerator_apply, hrem]; ring

private lemma interpOp_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (δ : ℝ)
    (g : ι → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun u ↦ ∑ i ∈ s, g i u) x = ∑ i ∈ s, interpOp δ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [interpOp_fun_add, ih]

/-- Spline-interpolated third-order generator expansion (`\label{eq:AGX}`) on $\bar{\nabla}^K_N$,
with first- and second-order moments replaced by `wfDriftPoly` and `wfDiffPoly`. -/
theorem interpOp_wfGenerator_eq_taylor3 {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (F : (Fin (K - 1) → ℝ) → ℝ) {x : Fin (K - 1) → ℝ} (hx : x ∈ closedTrimmedSimplex K N) :
    interpOp (1 / (N : ℝ)) (wfGenerator hK N hp_nonneg hp_sum F) x =
      (∑ i, interpOp (1 / (N : ℝ)) (fun u ↦ wfDriftPoly p i u * partDeriv i F u) x) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, interpOp (1 / (N : ℝ))
        (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j F) u) x) +
      (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, interpOp (1 / (N : ℝ))
        (fun u ↦ wfStepThird hK N hp_nonneg hp_sum i j k u *
          partDeriv i (partDeriv j (partDeriv k F)) u) x) +
      interpOp (1 / (N : ℝ)) (wfTaylorRem hK N hp_nonneg hp_sum F) x := by
  have heq : Set.EqOn (wfGenerator hK N hp_nonneg hp_sum F)
      (fun u ↦ (∑ i, wfDriftPoly p i u * partDeriv i F u) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, wfDiffPoly N p i j u * partDeriv i (partDeriv j F) u) +
        (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, wfStepThird hK N hp_nonneg hp_sum i j k u *
          partDeriv i (partDeriv j (partDeriv k F)) u) +
        wfTaylorRem hK N hp_nonneg hp_sum F u) (wfSimplexGrid K N) := fun u hu ↦ by
    have hu_simp := (mem_wfSimplexGrid_iff.mp hu).1
    rw [wfGenerator_eq_taylor3]
    simp_rw [wfStepMean_eq_wfDriftPoly hK hN hp_nonneg hp_sum _ hu_simp,
      wfStepCov_eq_wfDiffPoly hK hN hp_nonneg hp_sum _ _ hu_simp]
  rw [interpOp_congr_of_mem_closedTrimmedSimplex hK hN heq hx, interpOp_fun_add, interpOp_fun_add,
    interpOp_fun_add, interpOp_const_mul, interpOp_const_mul, interpOp_finset_sum,
    interpOp_finset_sum, interpOp_finset_sum]
  simp_rw [interpOp_finset_sum]

/-! ### Third-moment error bound (`\label{eq:v3}`) -/

/-- Third-moment error bound (`\label{eq:v3}`): on $\bar{\nabla}^K_N$,
$|A(c_{ijk}\,\partial_i \partial_j \partial_k A f)(\bm{x})| \le
C(K)(1/N + \Sigma)^2 \delta^{-3} B_3(f)$. -/
theorem exists_abs_interpOp_wfStepThird_partDeriv_le (K : ℕ) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N → ∀ (hK : 1 ≤ K) {p : Fin K → ℝ}
      (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
      (f : (Fin (K - 1) → ℝ) → ℝ) (i j k : Fin (K - 1)) {x : Fin (K - 1) → ℝ},
      x ∈ closedTrimmedSimplex K N →
      |interpOp (1 / (N : ℝ))
        (fun u ↦ wfStepThird hK N hp_nonneg hp_sum i j k u *
          partDeriv i (partDeriv j (partDeriv k (interpOp (1 / (N : ℝ)) f))) u) x| ≤
        C * (1 / (N : ℝ) + mutTotal p) ^ 2 * (1 / (N : ℝ))⁻¹ ^ 3 * wfDiffSeminorm K N 3 f := by
  obtain ⟨Cw, hCw, hweight⟩ := abs_interpWeight_le
  obtain ⟨Cd, hCd, hderiv⟩ := exists_bound_multiPartDeriv_interpOp (K - 1)
  refine ⟨5 ^ (K - 1) * Cw ^ (K - 1) * 2 * Cd, by positivity,
    fun {N} hN hK {p} hp_nonneg hp_sum f i j k {x} hx ↦ ?_⟩
  let δ : ℝ := 1 / (N : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hcd : ContDiff ℝ 3 (interpOp δ f) := contDiff_three_interpOp hδ f
  let a : Fin (K - 1) → ℕ := Pi.single k 1 + Pi.single j 1 + Pi.single i 1
  have ha_ord : multiIdxOrder a = 3 := by simp [a, multiIdxOrder_add, multiIdxOrder_single]
  have hpd3_eq (u : Fin (K - 1) → ℝ) :
      partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u =
        multiPartDeriv a (interpOp δ f) u := by
    have hk : partDeriv k (interpOp δ f) = multiPartDeriv (Pi.single k 1) (interpOp δ f) :=
      funext fun w ↦ by rw [multiPartDeriv_single, Function.iterate_one]
    have hcd2 : ContDiff ℝ (multiIdxOrder (Pi.single k 1) + 1) (interpOp δ f) :=
      hcd.of_le (by rw [multiIdxOrder_single]; norm_num)
    have hcd3 : ContDiff ℝ (multiIdxOrder (Pi.single k 1 + Pi.single j 1) + 1) (interpOp δ f) :=
      hcd.of_le (by rw [multiIdxOrder_add, multiIdxOrder_single, multiIdxOrder_single]; norm_num)
    rw [hk, partDeriv_multiPartDeriv_of_contDiff hcd2, partDeriv_multiPartDeriv_of_contDiff hcd3]
  rw [interpOp_def]
  let B : ℝ := Cw ^ (K - 1) * (2 * (1 / (N : ℝ) + mutTotal p) ^ 2 *
    (Cd * δ⁻¹ ^ 3 * wfDiffSeminorm K N 3 f))
  have hsum : |∑ idx : Fin (K - 1) → Fin 5,
        (∏ r : Fin (K - 1), interpWeight δ (gridFloor δ x r) (idx r) (x r)) *
          (wfStepThird hK N hp_nonneg hp_sum i j k
              (gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ))) *
            partDeriv i (partDeriv j (partDeriv k (interpOp δ f)))
              (gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ))))| ≤
      ∑ _idx : Fin (K - 1) → Fin 5, B :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun idx _ ↦ by
      let u := gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ))
      have hu : u ∈ wfSimplexGrid K N :=
        gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
          (idx := fun r ↦ (idx r : ℕ)) fun r ↦ by have := (idx r).2; omega
      have hw : |∏ r : Fin (K - 1), interpWeight δ (gridFloor δ x r) (idx r) (x r)| ≤
          Cw ^ (K - 1) := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (g := fun _ ↦ Cw) (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
          rw [gridFloor_apply]; exact hweight hδ (x r) (idx r)).trans_eq (by simp)
      have h3 := abs_wfStepThird_le hK hN hp_nonneg hp_sum i j k (mem_wfSimplexGrid_iff.mp hu).1
      have hpd : |partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u| ≤
          Cd * δ⁻¹ ^ 3 * wfDiffSeminorm K N 3 f := by
        rw [hpd3_eq u]
        have hbound := hderiv hδ f a (by omega) u (wfDiffSeminorm_nonneg K N 3 f)
          fun idx' hidx' ↦ by
          have hv : gridPoint δ (gridFloor δ u + fun r ↦ (idx' r : ℤ)) =
              gridPoint δ (gridFloor δ x + fun r ↦ ((idx r + idx' r : ℕ) : ℤ)) := by
            rw [show gridFloor δ u = gridFloor δ x + fun r ↦ (idx r : ℤ) from
              gridFloor_gridPoint hδ _]; ext r; simp [gridPoint_apply, add_assoc]
          have hva : gridPoint δ (gridFloor δ u + fun r ↦ (idx' r : ℤ)) +
              (fun r ↦ δ * (a r : ℝ)) =
              gridPoint δ (gridFloor δ x + fun r ↦ ((idx r + idx' r + a r : ℕ) : ℤ)) := by
            rw [hv]; ext r; simp [gridPoint_apply]; ring
          exact abs_multiFwdDiff_le_wfDiffSeminorm hN ha_ord
            (hv ▸ gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
              fun r ↦ by have := (idx r).2; have := hidx' r; omega)
            (hva ▸ gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
              fun r ↦ by have := (idx r).2; have := hidx' r; omega)
        rwa [ha_ord] at hbound
      rw [abs_mul, abs_mul]
      exact mul_le_mul hw (mul_le_mul h3 hpd (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)
  exact hsum.trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, B, δ, Nat.cast_pow, Nat.cast_ofNat]; ring)

/-! ### Sharp binomial lower-tail bound for `\label{eq:v4}` -/

private lemma sum_fin_split {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℕ) :
    ∑ m : Fin K, f m = (∑ i : Fin (K - 1), f ⟨i.1, by omega⟩) + f ⟨K - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩; exact Fin.sum_univ_castSucc f

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    (a + b) ^ j ≤ 2 ^ j * (a ^ j + b ^ j) := by
  rcases le_total a b with hab | hba
  · exact ((pow_le_pow_left₀ (add_nonneg ha hb) (by linarith : a + b ≤ 2 * b) j).trans_eq
      (mul_pow 2 b j)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha j)) (by positivity))
  · exact ((pow_le_pow_left₀ (add_nonneg ha hb) (by linarith : a + b ≤ 2 * a) j).trans_eq
      (mul_pow 2 a j)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb j)) (by positivity))

private lemma pow_five_mul_binomial_term_le {K N j : ℕ} (hK : 2 ≤ K) (hN : 0 < N) (hj : j ≤ 4 * K)
    {uK σ pK : ℝ} (huK_le1 : uK ≤ 1) (hσ1 : σ ≤ 1) (hpK0 : 0 < pK)
    (hδp : 0 < σ - pK) (hu_ge : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤ uK)
    (q : unitInterval) (hq : (q : ℝ) = uK * (1 - σ) + pK) :
    (N : ℝ) ^ 5 * (ProbabilityTheory.binomial N q {j}).toReal ≤
      (2 : ℝ) ^ j * ((10 * (K : ℝ)) ^ j + (j.factorial : ℝ)) *
        ((N : ℝ) ^ (4 * K + 1) / (σ - pK) ^ (4 * K)) *
        (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - σ)) ^ N := by
  rw [← measureReal_def, binomial_real_singleton]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let s : ℝ := Real.sqrt (N : ℝ); let u₀ : ℝ := 10 * (K : ℝ) * (s - 1) / (N : ℝ)
  let A : ℝ := 1 - u₀ * (1 - σ); let t : ℝ := (uK - u₀) * (1 - σ) + pK
  let P : ℝ := (N : ℝ) ^ (4 * K + 1) * A ^ N
  let c : ℝ := (2 : ℝ) ^ j * ((10 * (K : ℝ)) ^ j + (j.factorial : ℝ))
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr hNge1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hNpos
  have hs_sq : s ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have h1σ : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
  have hu₀0 : 0 ≤ u₀ := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs_ge1)) hNpos.le
  have ht0 : 0 ≤ t := add_nonneg (mul_nonneg (sub_nonneg.mpr hu_ge) h1σ) hpK0.le
  have hq_split : (q : ℝ) = u₀ * (1 - σ) + t := by rw [hq]; dsimp [t]; ring
  have h1q_split : 1 - (q : ℝ) = A - t := by rw [hq_split]; dsimp [A]; ring
  have h1q_ge : σ - pK ≤ 1 - (q : ℝ) := by rw [hq]; nlinarith
  have h1q_pos : 0 < 1 - (q : ℝ) := lt_of_lt_of_le hδp h1q_ge
  have h1q_le_A : 1 - (q : ℝ) ≤ A := by linarith
  have hA_pos : 0 < A := lt_of_lt_of_le h1q_pos h1q_le_A
  have hA_le1 : A ≤ 1 := by dsimp [A]; nlinarith
  change _ ≤ c * ((N : ℝ) ^ (4 * K + 1) / (σ - pK) ^ (4 * K)) * A ^ N
  by_cases hjN : j ≤ N
  · have hchoose : (N.choose j : ℝ) ≤ (N : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow N j
    have h1q_pow : (1 - (q : ℝ)) ^ (N - j) = (1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j := by
      rw [eq_div_iff (pow_ne_zero j h1q_pos.ne'), ← pow_add, Nat.sub_add_cancel hjN]
    have hinv_le : ((1 - (q : ℝ)) ^ j)⁻¹ ≤ ((σ - pK) ^ (4 * K))⁻¹ :=
      inv_anti₀ (pow_pos hδp (4 * K)) ((pow_le_pow_of_le_one hδp.le (by linarith) hj).trans
        (pow_le_pow_left₀ hδp.le h1q_ge j))
    have ha0 : 0 ≤ u₀ * (1 - σ) := mul_nonneg hu₀0 h1σ
    have hterm_a : (N : ℝ) ^ 5 * (N : ℝ) ^ j * (u₀ * (1 - σ)) ^ j * (1 - (q : ℝ)) ^ N ≤
        (10 * (K : ℝ)) ^ j * P := by
      have hu₀_le : u₀ ≤ 10 * (K : ℝ) / s := (le_div_iff₀ hs_pos).mpr <| by
        have h1 : 10 * (K : ℝ) * (s - 1) / (N : ℝ) * s ≤ 10 * (K : ℝ) * s / (N : ℝ) * s := by
          gcongr; linarith
        have h2 : 10 * (K : ℝ) * s / (N : ℝ) * s = 10 * (K : ℝ) := by
          rw [div_mul_eq_mul_div, mul_assoc, ← sq, hs_sq, mul_div_cancel_right₀ _ hNpos.ne']
        dsimp [u₀]; linarith
      have ha_pow : (N : ℝ) ^ j * (u₀ * (1 - σ)) ^ j ≤ (10 * (K : ℝ)) ^ j * s ^ j := by
        have hNs : (N : ℝ) / s = s := by rw [div_eq_iff hs_pos.ne', ← sq, hs_sq]
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0
          ((mul_le_of_le_one_right hu₀0 (by linarith)).trans hu₀_le) j) (by positivity)).trans_eq ?_
        rw [div_pow, ← mul_div_assoc, mul_comm ((N : ℝ) ^ j), mul_div_assoc, ← div_pow, hNs]
      have hN_pow : (N : ℝ) ^ 5 * s ^ j ≤ (N : ℝ) ^ (4 * K + 1) :=
        ((mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs_ge1 hj).trans_eq (by
          rw [show 4 * K = 2 * (2 * K) by omega, pow_mul, hs_sq])) (by positivity)).trans_eq
          (pow_add (N : ℝ) 5 (2 * K)).symm).trans (pow_le_pow_right₀ hNge1 (by omega))
      calc _ = (N : ℝ) ^ 5 * ((N : ℝ) ^ j * (u₀ * (1 - σ)) ^ j) * (1 - (q : ℝ)) ^ N := by ring
        _ ≤ (N : ℝ) ^ 5 * ((10 * (K : ℝ)) ^ j * s ^ j) * A ^ N :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by positivity))
              (pow_le_pow_left₀ h1q_pos.le h1q_le_A N) (pow_nonneg h1q_pos.le N) (by positivity)
        _ = (10 * (K : ℝ)) ^ j * ((N : ℝ) ^ 5 * s ^ j) * A ^ N := by ring
        _ ≤ (10 * (K : ℝ)) ^ j * P :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_pow (by positivity))
              (pow_nonneg hA_pos.le N)).trans_eq (by dsimp [P]; ring)
    have hterm_t : (N : ℝ) ^ 5 * (N : ℝ) ^ j * t ^ j * (1 - (q : ℝ)) ^ N ≤
        (j.factorial : ℝ) * P := by
      have h1q_exp : (1 - (q : ℝ)) ^ N ≤ A ^ N * Real.exp (-((N : ℝ) * t)) := by
        have hfac : 1 - (q : ℝ) = A * (1 - t / A) := by rw [h1q_split]; field_simp [hA_pos.ne']
        have h1mt_nn : 0 ≤ 1 - t / A := by have : 0 < A * (1 - t / A) := hfac ▸ h1q_pos; nlinarith
        have hpow_exp : (1 - t / A) ^ N ≤ Real.exp (-((N : ℝ) * t)) :=
          ((pow_le_pow_left₀ h1mt_nn (by linarith [Real.add_one_le_exp (-(t / A))]) N).trans_eq
            (Real.exp_nat_mul (-(t / A)) N).symm).trans (Real.exp_le_exp.mpr (by
              have htA : t ≤ t / A := (le_div_iff₀ hA_pos).mpr (by nlinarith); nlinarith))
        rw [hfac, mul_pow]; exact mul_le_mul_of_nonneg_left hpow_exp (pow_nonneg hA_pos.le N)
      have hNt_exp : ((N : ℝ) * t) ^ j * Real.exp (-((N : ℝ) * t)) ≤ (j.factorial : ℝ) :=
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp
          (Real.pow_div_factorial_le_exp ((N : ℝ) * t) (mul_nonneg hNpos.le ht0) j))
          (Real.exp_pos _).le).trans_eq (by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
      calc _ ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ j * t ^ j * (A ^ N * Real.exp (-((N : ℝ) * t))) :=
            mul_le_mul_of_nonneg_left h1q_exp (by positivity)
        _ = (N : ℝ) ^ 5 * (((N : ℝ) * t) ^ j * Real.exp (-((N : ℝ) * t))) * A ^ N := by
            rw [mul_pow]; ring
        _ ≤ (j.factorial : ℝ) * P :=
            (mul_le_mul_of_nonneg_right (mul_le_mul
              (show (N : ℝ) ^ 5 ≤ (N : ℝ) ^ (4 * K + 1) from pow_le_pow_right₀ hNge1 (by omega))
              hNt_exp (by positivity) (by positivity)) (pow_nonneg hA_pos.le N)).trans_eq (by
              dsimp [P]; ring)
    have hnum : (N : ℝ) ^ 5 * (N : ℝ) ^ j * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ N ≤ c * P :=
      calc _ ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ j * (2 ^ j * ((u₀ * (1 - σ)) ^ j + t ^ j)) *
              (1 - (q : ℝ)) ^ N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hq_split ▸ add_pow_le_two_pow_mul ha0 ht0 j) (by positivity))
              (pow_nonneg h1q_pos.le N)
        _ = 2 ^ j * ((N : ℝ) ^ 5 * (N : ℝ) ^ j * (u₀ * (1 - σ)) ^ j * (1 - (q : ℝ)) ^ N +
              (N : ℝ) ^ 5 * (N : ℝ) ^ j * t ^ j * (1 - (q : ℝ)) ^ N) := by ring
        _ ≤ c * P := (mul_le_mul_of_nonneg_left (add_le_add hterm_a hterm_t)
              (by positivity)).trans_eq (by dsimp [c]; ring)
    have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
    calc _ = (N : ℝ) ^ 5 * (N.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ N *
            ((1 - (q : ℝ)) ^ j)⁻¹ := by rw [h1q_pow, div_eq_mul_inv]; ring
      _ ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ j * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ N *
            ((σ - pK) ^ (4 * K))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hchoose (by positivity))
            (pow_nonneg hq0 j)) (pow_nonneg h1q_pos.le N)) hinv_le (by positivity) (by positivity)
      _ ≤ c * ((N : ℝ) ^ (4 * K + 1) / (σ - pK) ^ (4 * K)) * A ^ N :=
          (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by
            dsimp [P]; rw [div_eq_mul_inv]; ring)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjN), Nat.cast_zero, zero_mul, zero_mul,
      mul_zero]
    have hAN : 0 ≤ A ^ N := pow_nonneg hA_pos.le N; dsimp [c]; positivity

/-- Sharp binomial lower-tail bound for the $K$-th allele frequency coordinate: absorbs the
prefactor $N^5$ into the exact $N^{4K+1} / (\Sigma - p_K)^{4K}$ scale of `\label{eq:v4}` whenever
$1 - \sum_j u_j \ge 10 K (\sqrt{N} - 1) / N$. -/
theorem exists_pow_five_mul_wfStepLaw_last_tail_le {K : ℕ} (hK : 2 ≤ K) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
      (hp_sum : mutTotal p ≤ 1) {u : Fin (K - 1) → ℝ}, u ∈ wfSimplexGrid K N →
      10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤ 1 - ∑ j, u j →
      (N : ℝ) ^ 5 *
          (wfStepLaw (by omega) N (fun m ↦ (hp_pos m).le) hp_sum u
            {y | 1 - ∑ j, y j ≤ 4 * (K : ℝ) / (N : ℝ)}).toReal ≤
        C * ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
          (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N := by
  let coeff : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * ((10 * (K : ℝ)) ^ j + (j.factorial : ℝ))
  let C : ℝ := ∑ j ∈ Finset.range (4 * K + 1), coeff j
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num [coeff] : (0 : ℝ) < coeff 0)
    (Finset.single_le_sum (f := coeff) (fun j _ ↦ by dsimp [coeff]; positivity)
      (Finset.mem_range.mpr (by omega)))
  refine ⟨C, hC_pos, fun {N} hN {p} hp_pos hp_sum {u} hu hu_ge ↦ ?_⟩
  have hK1 : 1 ≤ K := by omega
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  let q := wfOffspringSimplex hK1 (fun m ↦ (hp_pos m).le) hp_sum u
  let q_last : unitInterval := q.multinomialCellProbability lastIdx
  let _ := isProbabilityMeasure_multinomialMeasure N q
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmeas_eq :
      wfStepLaw hK1 N (fun m ↦ (hp_pos m).le) hp_sum u
          {y | 1 - ∑ j, y j ≤ 4 * (K : ℝ) / (N : ℝ)} =
        ProbabilityTheory.binomial N q_last
          {j : ℕ | (j : ℝ) / (N : ℝ) ≤ ((4 * K : ℕ) : ℝ) / (N : ℝ)} := by
    have hS_meas : MeasurableSet {y : Fin (K - 1) → ℝ |
        1 - ∑ j : Fin (K - 1), y j ≤ 4 * (K : ℝ) / (N : ℝ)} :=
      isClosed_Iic.measurableSet.preimage
        (by fun_prop : Continuous fun y : Fin (K - 1) → ℝ ↦ 1 - ∑ j : Fin (K - 1), y j).measurable
    rw [wfStepLaw_def, Measure.map_apply (measurable_countsToSimplex K N) hS_meas,
      ← map_eval_multinomialMeasure N q lastIdx,
      Measure.map_apply (measurable_pi_apply lastIdx) MeasurableSet.of_discrete]
    have hfull : ∀ᵐ c ∂multinomialMeasure N q, ∑ m : Fin K, c m = N := by
      rw [ae_iff]; change multinomialMeasure N q {c : Fin K → ℕ | ∑ m, c m = N}ᶜ = 0
      rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact multinomialMeasure_sum_eq N q
    refine measure_congr ?_
    filter_upwards [hfull] with c hc
    have hsum_cast : (∑ i : Fin (K - 1), (c ⟨i.1, by omega⟩ : ℝ)) + (c lastIdx : ℝ) = (N : ℝ) := by
      have hnat := sum_fin_split hK1 c; rw [hc] at hnat; exact_mod_cast hnat.symm
    have hcoord : 1 - ∑ i : Fin (K - 1), countsToSimplex K N c i = (c lastIdx : ℝ) / (N : ℝ) := by
      simp only [countsToSimplex_apply, ← Finset.sum_div]; field_simp [hNpos.ne']; linarith
    have h4K : ((4 * K : ℕ) : ℝ) = 4 * (K : ℝ) := by push_cast; ring
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcoord, h4K]
  have hset : {j : ℕ | (j : ℝ) / (N : ℝ) ≤ ((4 * K : ℕ) : ℝ) / (N : ℝ)} =
      ⋃ j ∈ Finset.range (4 * K + 1), ({j} : Set ℕ) := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff]
    refine ⟨fun hj ↦ ⟨j, ?_, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸
      (div_le_div_iff_of_pos_right hNpos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hk)⟩
    have : j ≤ 4 * K := by exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp hj
    omega
  rw [hmeas_eq, hset, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ .of_discrete), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.mul_sum,
    show C * ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p lastIdx) ^ (4 * K)) *
        (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N =
      ∑ j ∈ Finset.range (4 * K + 1), coeff j *
        ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p lastIdx) ^ (4 * K)) *
        (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N by
      simp only [C, Finset.sum_mul]]
  have hu_simp : u ∈ closedSimplex (K - 1) := (mem_wfSimplexGrid_iff.mp hu).1
  have huK_le1 : 1 - ∑ j : Fin (K - 1), u j ≤ 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ (mem_closedSimplex_iff.mp hu_simp).1 j]
  have hq_val : (q_last : ℝ) = (1 - ∑ j : Fin (K - 1), u j) * (1 - mutTotal p) + p lastIdx := by
    rw [StdSimplex.coe_multinomialCellProbability,
      wfOffspringSimplex_weights_of_mem hK1 (fun m ↦ (hp_pos m).le) hp_sum hu_simp,
      wfOffspringProb_apply, wfFullCoord_last hK1]
  exact Finset.sum_le_sum fun j hj ↦ pow_five_mul_binomial_term_le hK hN
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) huK_le1 hp_sum (hp_pos lastIdx)
    (mutTotal_sub_pos hK hp_pos lastIdx) hu_ge q_last hq_val

end Papers.arxiv_2312_10831

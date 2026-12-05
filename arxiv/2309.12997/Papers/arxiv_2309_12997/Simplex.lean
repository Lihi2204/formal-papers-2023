module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.BalanceLaplace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cumulative Tail Coordinates, Lattice Spacings, and Scaling-Limit Matrices

This module develops the coordinate bijection between cumulative tail parameters
`θ : Fin n → ℝ` (`1 = θ₀ > θ₁ > ⋯ > θ_n > θ_{n+1} = 0`) and the interior of the canonical
probability simplex `Convexity.StdSimplex ℝ (Fin (n + 1))`, the homogeneous and variance-matched
inhomogeneous spacing assumptions, the scaling-limit predicate, asymptotic scaling factors, and
limiting Fisher and Wasserstein matrices for `arXiv:2309.12997v1`.

## Main declarations

- `Papers.arxiv_2309_12997.thetaExt`, `Papers.arxiv_2309_12997.IsValidTheta`,
  `Papers.arxiv_2309_12997.weightsOfTheta`, `Papers.arxiv_2309_12997.stdSimplexOfTheta`,
  `Papers.arxiv_2309_12997.thetaOfWeights`, `Papers.arxiv_2309_12997.thetaSimplexEquiv`:
  cumulative tail parameterization and its bijection onto strictly positive elements of
  `Convexity.StdSimplex ℝ (Fin (n + 1))`.
- `Papers.arxiv_2309_12997.sum_theta_mul_sub_add_zero`,
  `Papers.arxiv_2309_12997.hasDerivAt_sum_weightsOfTheta_mul`: summation-by-parts
  reparameterization identity and coordinate differentiation in `θ`.
- `Papers.arxiv_2309_12997.IsHomogeneousMeans`, `Papers.arxiv_2309_12997.IsHomogeneousGMM`,
  `Papers.arxiv_2309_12997.IsInhomogeneousMatched`: homogeneous and variance-matched
  inhomogeneous mean/scale conditions.
- `Papers.arxiv_2309_12997.IsScalingLimit`, `Papers.arxiv_2309_12997.homogScalingFactor`,
  `Papers.arxiv_2309_12997.inhomogScalingFactor`,
  `Papers.arxiv_2309_12997.laplaceScalingFactor`,
  `Papers.arxiv_2309_12997.fisherLimitMatrix`,
  `Papers.arxiv_2309_12997.wassersteinLimitMatrix`,
  `Papers.arxiv_2309_12997.inhomogWassersteinLimitMatrix`: scaling limit predicate, normalization
  factors, and target limit matrices.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - `\label{equ:GMM}` and simplex reparameterization (Section 1 L72–78, Section 2.1 L130–138):
    `thetaExt`, `IsValidTheta`, `weightsOfTheta`, `stdSimplexOfTheta`, `thetaOfWeights`,
    `thetaSimplexEquiv`, `sum_theta_mul_sub_add_zero`, `hasDerivAt_sum_weightsOfTheta_mul`.
  - `\label{assm}` (Assumption 1, Homogeneity, L139–147): `IsHomogeneousMeans`, `IsHomogeneousGMM`.
  - `\label{def:scaling}`, `\label{equ:scaling-limit}` (Definition 2, L191–201): `IsScalingLimit`,
    `homogScalingFactor`, `inhomogScalingFactor`, `laplaceScalingFactor`, `fisherLimitMatrix`,
    `wassersteinLimitMatrix`, `inhomogWassersteinLimitMatrix`.
  - `\label{equ:match-cond}` (Section 3.1, L520 & L535–539): `IsInhomogeneousMatched`,
    `homogScalingFactor_two_mul_eq`, `inhomogWassersteinLimitMatrix_ones`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Convexity Filter Set
open scoped Matrix Topology

/-! ### 1. Cumulative Tail Coordinates `θ` and Simplex Bijection -/

/-- Boundary-extended cumulative tail vector `(1, θ₀, …, θ_{n-1}, 0) : Fin (n + 2) → ℝ`
corresponding to `1 = θ₀ > θ₁ > ⋯ > θ_{N-1} > θ_N = 0` for `N = n + 1` components. -/
def thetaExt {n : ℕ} (θ : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if k.val = 0 then 1
  else if hkn : k.val - 1 < n then θ ⟨k.val - 1, hkn⟩
  else 0

lemma thetaExt_def {n : ℕ} (θ : Fin n → ℝ) :
    thetaExt θ = fun k ↦
      if k.val = 0 then 1
      else if hkn : k.val - 1 < n then θ ⟨k.val - 1, hkn⟩
      else 0 := by rfl

@[simp, grind =]
theorem thetaExt_zero {n : ℕ} (θ : Fin n → ℝ) : thetaExt θ 0 = 1 := by
  simp [thetaExt]

@[simp, grind =]
theorem thetaExt_last {n : ℕ} (θ : Fin n → ℝ) : thetaExt θ (Fin.last (n + 1)) = 0 := by
  simp [thetaExt]

@[simp, grind =]
theorem thetaExt_succ_castSucc {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    thetaExt θ i.castSucc.succ = θ i := by
  simp [thetaExt]

/-- Admissibility of cumulative tail parameters `1 > θ₀ > ⋯ > θ_{n-1} > 0`, expressed as strict
antitonicity of `thetaExt θ`. -/
def IsValidTheta {n : ℕ} (θ : Fin n → ℝ) : Prop :=
  StrictAnti (thetaExt θ)

lemma isValidTheta_def {n : ℕ} (θ : Fin n → ℝ) :
    IsValidTheta θ = StrictAnti (thetaExt θ) := by rfl

@[simp, grind =]
theorem isValidTheta_iff {n : ℕ} {θ : Fin n → ℝ} :
    IsValidTheta θ ↔ StrictAnti θ ∧ ∀ i : Fin n, θ i ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · simpa using h (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))
    · have hlt : i.castSucc.succ < Fin.last (n + 1) := by
        rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        exact Nat.succ_lt_succ i.isLt
      simpa using h hlt
    · have hlt : (0 : Fin (n + 2)) < i.castSucc.succ := Fin.succ_pos _
      simpa using h hlt
  · rintro ⟨hanti, hmem⟩ a b hab
    have hab_val : a.val < b.val := Fin.lt_def.mp hab
    have hb_ne0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · have ha_eq : a = 0 := Fin.ext ha0
      rw [ha_eq, thetaExt_zero]
      by_cases hbn : b.val - 1 < n
      · simp only [thetaExt, hb_ne0, ↓reduceIte, hbn, ↓reduceDIte]
        exact (hmem ⟨b.val - 1, hbn⟩).2
      · simp only [thetaExt, hb_ne0, ↓reduceIte, hbn, ↓reduceDIte]
        exact zero_lt_one
    · have han : a.val - 1 < n := by omega
      simp only [thetaExt, ha0, hb_ne0, ↓reduceIte, han, ↓reduceDIte]
      by_cases hbn : b.val - 1 < n
      · simp only [hbn, ↓reduceDIte]
        have hij : (⟨a.val - 1, han⟩ : Fin n) < ⟨b.val - 1, hbn⟩ := by
          rw [Fin.lt_def]; dsimp; omega
        exact hanti hij
      · simp only [hbn, ↓reduceDIte]
        exact (hmem ⟨a.val - 1, han⟩).1

/-- Component mixture weights `p_k = θ_{k-1} - θ_k` associated with cumulative tail coordinates
`θ : Fin n → ℝ`. -/
def weightsOfTheta {n : ℕ} (θ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  thetaExt θ k.castSucc - thetaExt θ k.succ

lemma weightsOfTheta_def {n : ℕ} (θ : Fin n → ℝ) :
    weightsOfTheta θ = fun k ↦ thetaExt θ k.castSucc - thetaExt θ k.succ := by rfl

@[simp, grind =]
theorem weightsOfTheta_apply {n : ℕ} (θ : Fin n → ℝ) (k : Fin (n + 1)) :
    weightsOfTheta θ k = thetaExt θ k.castSucc - thetaExt θ k.succ := by rfl

private lemma sum_sub_succ_fin :
    ∀ (m : ℕ) (g : Fin (m + 2) → ℝ),
      (∑ k : Fin (m + 1), (g k.castSucc - g k.succ)) = g 0 - g (Fin.last (m + 1))
  | 0, g => by simp
  | m + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_succ_fin m (fun j : Fin (m + 2) ↦ g j.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih ⊢
      rw [ih, Fin.succ_last]
      ring

/-- Total mass of `weightsOfTheta θ` equals `1` for every `θ : Fin n → ℝ`. -/
theorem sum_weightsOfTheta {n : ℕ} (θ : Fin n → ℝ) :
    (∑ k : Fin (n + 1), weightsOfTheta θ k) = 1 := by
  simp only [weightsOfTheta_apply]
  rw [sum_sub_succ_fin, thetaExt_zero, thetaExt_last, sub_zero]

/-- Strict positivity of every component weight `weightsOfTheta θ k` is equivalent to
`IsValidTheta θ`. -/
theorem forall_pos_weightsOfTheta_iff {n : ℕ} {θ : Fin n → ℝ} :
    (∀ k : Fin (n + 1), 0 < weightsOfTheta θ k) ↔ IsValidTheta θ := by
  rw [isValidTheta_def]
  constructor
  · intro hpos
    have hstep : ∀ m : ℕ, ∀ (a b : Fin (n + 2)), a.val + m + 1 = b.val →
        thetaExt θ b < thetaExt θ a := by
      intro m
      induction m with
      | zero =>
        intro a b hab
        let k : Fin (n + 1) := ⟨a.val, by omega⟩
        have ha : k.castSucc = a := Fin.ext rfl
        have hb : k.succ = b := Fin.ext (by simp [k, hab])
        have hk := hpos k
        rw [weightsOfTheta_apply, ha, hb, sub_pos] at hk
        exact hk
      | succ m ih =>
        intro a b hab
        have h1 : thetaExt θ ⟨a.val + m + 1, by omega⟩ < thetaExt θ a :=
          ih a ⟨a.val + m + 1, by omega⟩ rfl
        let k : Fin (n + 1) := ⟨a.val + m + 1, by omega⟩
        have hc : k.castSucc = ⟨a.val + m + 1, by omega⟩ := Fin.ext rfl
        have hb : k.succ = b := Fin.ext (by simp [k]; omega)
        have hk := hpos k
        rw [weightsOfTheta_apply, hc, hb, sub_pos] at hk
        exact hk.trans h1
    exact fun a b hab ↦ hstep (b.val - a.val - 1) a b (by omega)
  · intro h k
    rw [weightsOfTheta_apply, sub_pos]
    exact h k.castSucc_lt_succ

/-- Bundled point in `Convexity.StdSimplex ℝ (Fin (n + 1))` associated with admissible `θ`,
lying strictly outside `TauCeti.stdSimplexBoundary`. -/
def stdSimplexOfTheta {n : ℕ} (θ : Fin n → ℝ) (hθ : IsValidTheta θ) :
    StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (weightsOfTheta θ)
  nonneg k := by
    simpa using (forall_pos_weightsOfTheta_iff.mpr hθ k).le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using sum_weightsOfTheta θ

@[simp, grind =]
theorem stdSimplexOfTheta_weights_apply {n : ℕ} (θ : Fin n → ℝ) (hθ : IsValidTheta θ)
    (k : Fin (n + 1)) :
    (stdSimplexOfTheta θ hθ).weights k = weightsOfTheta θ k := by
  simp [stdSimplexOfTheta]

/-- For admissible `θ`, `weightsOfTheta θ` lies in the canonical simplex weight range and outside
`TauCeti.stdSimplexBoundary`. -/
theorem weightsOfTheta_notMem_stdSimplexBoundary {n : ℕ} {θ : Fin n → ℝ} (hθ : IsValidTheta θ) :
    weightsOfTheta θ ∈ Set.range (fun s : StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights) ∧
      weightsOfTheta θ ∉ TauCeti.stdSimplexBoundary (Fin (n + 1)) := by
  refine ⟨⟨stdSimplexOfTheta θ hθ, by ext k; simp⟩, ?_⟩
  rw [TauCeti.mem_stdSimplexBoundary]
  rintro ⟨_, k, hk⟩
  exact (forall_pos_weightsOfTheta_iff.mpr hθ k).ne' hk

/-- Inverse coordinate map converting simplex weights `p : Fin (n + 1) → ℝ` into cumulative tail
sums `θ_i = ∑_{k > i} p_k`. -/
def thetaOfWeights {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin (n + 1), if i.castSucc < k then p k else 0

lemma thetaOfWeights_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    thetaOfWeights p = fun i ↦ ∑ k : Fin (n + 1), if i.castSucc < k then p k else 0 := by rfl

@[simp, grind =]
theorem thetaOfWeights_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) :
    thetaOfWeights p i = ∑ k : Fin (n + 1), if i.castSucc < k then p k else 0 := by rfl

private lemma thetaExt_thetaOfWeights_eq_tail_sum {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : (∑ k : Fin (n + 1), p k) = 1) (m : Fin (n + 2)) :
    thetaExt (thetaOfWeights p) m = ∑ k : Fin (n + 1), if m.val ≤ k.val then p k else 0 := by
  by_cases hm0 : m.val = 0
  · have hm_eq : m = 0 := Fin.ext hm0
    rw [hm_eq, thetaExt_zero]
    simp [hp]
  · by_cases hmn : m.val - 1 < n
    · simp only [thetaExt, hm0, ↓reduceIte, hmn, ↓reduceDIte, thetaOfWeights_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hlt hk hk
      · rfl
      · exfalso; rw [Fin.lt_def, Fin.val_castSucc] at hlt; dsimp at hlt; omega
      · exfalso; rw [Fin.lt_def, Fin.val_castSucc] at hlt; dsimp at hlt; omega
      · rfl
    · simp only [thetaExt, hm0, ↓reduceIte, hmn, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : ¬ (m.val ≤ k.val) := by omega
      simp [hk]

/-- Left inverse property `thetaOfWeights (weightsOfTheta θ) = θ`. -/
@[simp]
theorem thetaOfWeights_weightsOfTheta {n : ℕ} (θ : Fin n → ℝ) :
    thetaOfWeights (weightsOfTheta θ) = θ := by
  ext i
  rw [thetaOfWeights_apply]
  have hsplit :
      (∑ k : Fin (n + 1), (if k.val ≤ i.val then weightsOfTheta θ k else 0)) +
        (∑ k : Fin (n + 1), (if i.castSucc < k then weightsOfTheta θ k else 0)) =
      ∑ k : Fin (n + 1), weightsOfTheta θ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val ≤ i.val
    · have hnot : ¬ (i.castSucc < k) := by simp [Fin.lt_def]; omega
      simp [hk, hnot]
    · have hlt : i.castSucc < k := by simp [Fin.lt_def]; omega
      simp [hk, hlt]
  have hprefix :
      ∀ (m : ℕ) (hm : m < n),
        (∑ k : Fin (n + 1), if k.val ≤ m then weightsOfTheta θ k else 0) =
          1 - θ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hsingle :
          (∑ k : Fin (n + 1), if k.val ≤ 0 then weightsOfTheta θ k else 0) =
            weightsOfTheta θ 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          have hb0 : ¬ (b.val ≤ 0) := by
            have : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
            omega
          simp [hb0]
        · simp
      rw [hsingle, weightsOfTheta_apply]
      have h0 : (0 : Fin (n + 1)).succ = (⟨0, hm⟩ : Fin n).castSucc.succ := rfl
      rw [Fin.castSucc_zero, thetaExt_zero, h0, thetaExt_succ_castSucc]
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hstep :
          (∑ k : Fin (n + 1), if k.val ≤ m + 1 then weightsOfTheta θ k else 0) =
            (∑ k : Fin (n + 1), if k.val ≤ m then weightsOfTheta θ k else 0) +
              weightsOfTheta θ ⟨m + 1, by omega⟩ := by
        have hadd :
            (∑ k : Fin (n + 1), if k.val ≤ m + 1 then weightsOfTheta θ k else 0) =
              (∑ k : Fin (n + 1), if k.val ≤ m then weightsOfTheta θ k else 0) +
                ∑ k : Fin (n + 1), if k.val = m + 1 then weightsOfTheta θ k else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h1 : k.val ≤ m
          · have h2 : k.val ≤ m + 1 := by omega
            have h3 : k.val ≠ m + 1 := by omega
            simp [h1, h2, h3]
          · by_cases h3 : k.val = m + 1
            · simp [h3]
            · have h2 : ¬ (k.val ≤ m + 1) := by omega
              simp [h1, h2, h3]
        rw [hadd]
        congr 1
        rw [Finset.sum_eq_single ⟨m + 1, by omega⟩]
        · simp
        · intro b _ hb
          have hbne : b.val ≠ m + 1 := fun h ↦ hb (Fin.ext h)
          simp [hbne]
        · simp
      rw [hstep, ih hm', weightsOfTheta_apply]
      have hcs : (⟨m + 1, by omega⟩ : Fin (n + 1)).castSucc = (⟨m, hm'⟩ : Fin n).castSucc.succ :=
        Fin.ext rfl
      have hs : (⟨m + 1, by omega⟩ : Fin (n + 1)).succ = (⟨m + 1, hm⟩ : Fin n).castSucc.succ :=
        Fin.ext rfl
      rw [hcs, hs, thetaExt_succ_castSucc, thetaExt_succ_castSucc]
      ring
  have hp := hprefix i.val i.isLt
  rw [sum_weightsOfTheta, hp] at hsplit
  linarith

/-- Right inverse property `weightsOfTheta (thetaOfWeights p) = p` whenever `∑ k, p k = 1`. -/
@[simp]
theorem weightsOfTheta_thetaOfWeights {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : (∑ k : Fin (n + 1), p k) = 1) :
    weightsOfTheta (thetaOfWeights p) = p := by
  ext k
  rw [weightsOfTheta_apply, thetaExt_thetaOfWeights_eq_tail_sum hp,
    thetaExt_thetaOfWeights_eq_tail_sum hp, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    by_cases h1 : k.val ≤ j.val
    · have hne : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm)
      have h2 : k.val + 1 ≤ j.val := by omega
      simp [h1, h2]
    · have h2 : ¬ (k.val + 1 ≤ j.val) := by omega
      simp [h1, h2]
  · simp

/-- Strictly positive probability-simplex weights map to admissible cumulative tail vectors. -/
theorem isValidTheta_thetaOfWeights {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp_sum : (∑ k : Fin (n + 1), p k) = 1) (hp_pos : ∀ k, 0 < p k) :
    IsValidTheta (thetaOfWeights p) := by
  rw [← forall_pos_weightsOfTheta_iff, weightsOfTheta_thetaOfWeights hp_sum]
  exact hp_pos

/-- Explicit bijection between admissible cumulative tail parameters `θ` and the interior of
`Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
def thetaSimplexEquiv (n : ℕ) :
    {θ : Fin n → ℝ // IsValidTheta θ} ≃
      {s : StdSimplex ℝ (Fin (n + 1)) // ∀ k, 0 < s.weights k} where
  toFun θ := ⟨stdSimplexOfTheta θ.1 θ.2, fun k ↦ by
    rw [stdSimplexOfTheta_weights_apply]
    exact forall_pos_weightsOfTheta_iff.mpr θ.2 k⟩
  invFun s := ⟨thetaOfWeights ⇑s.1.weights, isValidTheta_thetaOfWeights
    (by
      have ht := s.1.total
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht) s.2⟩
  left_inv θ := Subtype.ext (by
    dsimp only
    have hw : (⇑(stdSimplexOfTheta θ.1 θ.2).weights : Fin (n + 1) → ℝ) = weightsOfTheta θ.1 := by
      ext k; exact stdSimplexOfTheta_weights_apply θ.1 θ.2 k
    rw [hw, thetaOfWeights_weightsOfTheta])
  right_inv s := Subtype.ext (StdSimplex.weights_inj.mp (by
    ext k
    dsimp only
    rw [stdSimplexOfTheta_weights_apply]
    have hsum : (∑ j : Fin (n + 1), s.1.weights j) = 1 := by
      have ht := s.1.total
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
    exact congrFun (weightsOfTheta_thetaOfWeights hsum) k))

@[simp]
theorem thetaSimplexEquiv_weights_apply {n : ℕ} (θ : {θ : Fin n → ℝ // IsValidTheta θ})
    (k : Fin (n + 1)) :
    (thetaSimplexEquiv n θ).1.weights k = weightsOfTheta θ.1 k :=
  stdSimplexOfTheta_weights_apply θ.1 θ.2 k

@[simp]
theorem thetaSimplexEquiv_symm_apply {n : ℕ}
    (s : {s : StdSimplex ℝ (Fin (n + 1)) // ∀ k, 0 < s.weights k}) :
    ((thetaSimplexEquiv n).symm s).1 = thetaOfWeights ⇑s.1.weights := by rfl

/-- Summation-by-parts reparameterization identity
`∑_{i=0}^{n-1} θ_i (f_{i+1} - f_i) + f_0 = ∑_{k=0}^n p_k(θ) f_k`. -/
theorem sum_theta_mul_sub_add_zero {n : ℕ} (θ : Fin n → ℝ) (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, θ i * (f i.succ - f i.castSucc)) + f 0 =
      ∑ k : Fin (n + 1), weightsOfTheta θ k * f k := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    have hw0 : weightsOfTheta θ 0 = 1 := by
      rw [weightsOfTheta_apply, Fin.castSucc_zero, thetaExt_zero]
      have h0 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h0, thetaExt_last, sub_zero]
    rw [hw0]
    simp
  | succ m ih =>
    let θ' : Fin m → ℝ := fun i ↦ θ i.castSucc
    let f' : Fin (m + 1) → ℝ := fun k ↦ f k.castSucc
    have hlhs :
        (∑ i : Fin (m + 1), θ i * (f i.succ - f i.castSucc)) + f 0 =
          ((∑ i : Fin m, θ' i * (f' i.succ - f' i.castSucc)) + f' 0) +
            θ (Fin.last m) * (f (Fin.last (m + 1)) - f' (Fin.last m)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [θ', f', Fin.castSucc_zero, Fin.castSucc_succ]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [hlast]
      ring
    rw [hlhs, ih θ' f', Fin.sum_univ_castSucc (n := m + 1),
      Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ weightsOfTheta θ i.castSucc * f i.castSucc),
      Fin.sum_univ_castSucc (n := m)]
    have hinit :
        (∑ i : Fin m, weightsOfTheta θ' i.castSucc * f' i.castSucc) =
          ∑ i : Fin m, weightsOfTheta θ i.castSucc.castSucc * f i.castSucc.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : thetaExt θ' i.castSucc.castSucc = thetaExt θ i.castSucc.castSucc.castSucc := by
        by_cases hi0 : i.val = 0
        · simp [thetaExt, hi0]
        · have him : i.val - 1 < m := by omega
          have him1 : i.val - 1 < m + 1 := by omega
          simp [thetaExt, hi0, him, him1, θ']
      have h2 : thetaExt θ' i.castSucc.succ = thetaExt θ i.castSucc.castSucc.succ := by
        rw [thetaExt_succ_castSucc, thetaExt_succ_castSucc]
      simp only [weightsOfTheta_apply, h1, h2, f']
    rw [hinit]
    have hw_last' :
        weightsOfTheta θ' (Fin.last m) = thetaExt θ' (Fin.last m).castSucc := by
      rw [weightsOfTheta_apply, Fin.succ_last, thetaExt_last, sub_zero]
    have hw_penult :
        weightsOfTheta θ (Fin.last m).castSucc =
          thetaExt θ' (Fin.last m).castSucc - θ (Fin.last m) := by
      rw [weightsOfTheta_apply, thetaExt_succ_castSucc]
      congr 1
      by_cases hm0 : m = 0
      · subst hm0; simp [thetaExt]
      · have hm1 : m - 1 < m := by omega
        have hm2 : m - 1 < m + 1 := by omega
        simp [thetaExt, hm0, hm1, hm2, θ']
    have hw_last :
        weightsOfTheta θ (Fin.last (m + 1)) = θ (Fin.last m) := by
      rw [weightsOfTheta_apply, Fin.succ_last, thetaExt_last, sub_zero]
      have hc : (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ := rfl
      rw [hc, thetaExt_succ_castSucc]
    have hf_penult : f (Fin.last m).castSucc = f' (Fin.last m) := rfl
    rw [hw_last', hw_penult, hw_last, hf_penult]
    ring

/-- Coordinate derivative of `t ↦ ∑ k, weightsOfTheta (Function.update θ i t) k * f k` with
respect to `θ_i` equals `f_{i+1} - f_i`. -/
theorem hasDerivAt_sum_weightsOfTheta_mul {n : ℕ} (θ : Fin n → ℝ) (f : Fin (n + 1) → ℝ)
    (i : Fin n) :
    HasDerivAt (fun t ↦ ∑ k : Fin (n + 1), weightsOfTheta (Function.update θ i t) k * f k)
      (f i.succ - f i.castSucc) (θ i) := by
  have heq :
      (fun t ↦ ∑ k : Fin (n + 1), weightsOfTheta (Function.update θ i t) k * f k) =
        fun t ↦ (∑ j : Fin n, Function.update θ i t j * (f j.succ - f j.castSucc)) + f 0 := by
    ext t
    exact (sum_theta_mul_sub_add_zero (Function.update θ i t) f).symm
  rw [heq]
  have hsum :
      HasDerivAt (fun t ↦ ∑ j : Fin n, Function.update θ i t j * (f j.succ - f j.castSucc))
        (∑ j : Fin n, if j = i then f j.succ - f j.castSucc else 0) (θ i) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Function.update_self]
      simpa only [one_mul] using (hasDerivAt_id' (θ j)).mul_const (f j.succ - f j.castSucc)
    · simp only [hji, ↓reduceIte, Function.update_of_ne hji]
      exact hasDerivAt_const (θ i) (θ j * (f j.succ - f j.castSucc))
  simpa using hsum.add_const (f 0)

/-! ### 2. Homogeneity, Inhomogeneous Variance Matching, and Scaling-Limit Framework -/

/-- Homogeneous spacing of component means: `μ_{i+1} - μ_i = d` for every `i : Fin n`. -/
def IsHomogeneousMeans {n : ℕ} (μ : Fin (n + 1) → ℝ) (d : ℝ) : Prop :=
  ∀ i : Fin n, μ i.succ - μ i.castSucc = d

lemma isHomogeneousMeans_def {n : ℕ} (μ : Fin (n + 1) → ℝ) (d : ℝ) :
    IsHomogeneousMeans μ d = ∀ i : Fin n, μ i.succ - μ i.castSucc = d := by rfl

@[simp, grind =]
theorem isHomogeneousMeans_iff {n : ℕ} {μ : Fin (n + 1) → ℝ} {d : ℝ} :
    IsHomogeneousMeans μ d ↔ ∀ i : Fin n, μ i.succ - μ i.castSucc = d := by rfl

/-- Explicit affine formula `μ_k = μ_0 + k * d` under `IsHomogeneousMeans μ d`. -/
theorem IsHomogeneousMeans.apply_eq {n : ℕ} {μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (k : Fin (n + 1)) :
    μ k = μ 0 + (k.val : ℝ) * d := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    change μ 0 = μ 0 + ((0 : ℕ) : ℝ) * d
    simp
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have hstep := hμ ⟨m, hm'⟩
    have ih' := ih (Nat.lt_succ_of_lt hm')
    have hcs : (⟨m, hm'⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_lt hm'⟩ := rfl
    have hs : (⟨m, hm'⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
    rw [hcs, hs] at hstep
    push_cast
    linarith

/-- Strict monotonicity of homogeneous means when `0 < d`. -/
theorem IsHomogeneousMeans.strictMono {n : ℕ} {μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) :
    StrictMono μ := by
  intro a b hab
  rw [hμ.apply_eq a, hμ.apply_eq b]
  have hlt : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
  nlinarith

/-- Full homogeneity assumption (`Assumption 1`): equal component scales `σ_k = σ₀`
and uniform adjacent mean spacing `μ_{i+1} - μ_i = d`. -/
def IsHomogeneousGMM {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (d σ₀ : ℝ) : Prop :=
  (∀ k : Fin (n + 1), σ k = σ₀) ∧ IsHomogeneousMeans μ d

lemma isHomogeneousGMM_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (d σ₀ : ℝ) :
    IsHomogeneousGMM μ σ d σ₀ = ((∀ k, σ k = σ₀) ∧ IsHomogeneousMeans μ d) := by rfl

@[simp, grind =]
theorem isHomogeneousGMM_iff {n : ℕ} {μ σ : Fin (n + 1) → ℝ} {d σ₀ : ℝ} :
    IsHomogeneousGMM μ σ d σ₀ ↔ (∀ k, σ k = σ₀) ∧ IsHomogeneousMeans μ d := by rfl

/-- Inhomogeneous gap-to-scale matching condition `(μ_{i+1} - μ_i) / (s_i + s_{i+1}) = d`
(`equ:match-cond`, Section 3.1). -/
def IsInhomogeneousMatched {n : ℕ} (μ s : Fin (n + 1) → ℝ) (d : ℝ) : Prop :=
  ∀ i : Fin n, (μ i.succ - μ i.castSucc) / (s i.castSucc + s i.succ) = d

lemma isInhomogeneousMatched_def {n : ℕ} (μ s : Fin (n + 1) → ℝ) (d : ℝ) :
    IsInhomogeneousMatched μ s d =
      ∀ i : Fin n, (μ i.succ - μ i.castSucc) / (s i.castSucc + s i.succ) = d := by rfl

@[simp, grind =]
theorem isInhomogeneousMatched_iff {n : ℕ} {μ s : Fin (n + 1) → ℝ} {d : ℝ} :
    IsInhomogeneousMatched μ s d ↔
      ∀ i : Fin n, (μ i.succ - μ i.castSucc) / (s i.castSucc + s i.succ) = d := by rfl

/-- Under `IsInhomogeneousMatched μ s d` with positive multipliers `s_k > 0`, adjacent gaps satisfy
`μ_{i+1} - μ_i = (s_i + s_{i+1}) * d`. -/
theorem IsInhomogeneousMatched.sub_eq {n : ℕ} {μ s : Fin (n + 1) → ℝ} {d : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hs : ∀ k, 0 < s k) (i : Fin n) :
    μ i.succ - μ i.castSucc = (s i.castSucc + s i.succ) * d := by
  have hden : s i.castSucc + s i.succ ≠ 0 := (add_pos (hs _) (hs _)).ne'
  exact ((div_eq_iff hden).mp (hm i)).trans (mul_comm d _)

/-- Strict monotonicity of `μ` under `IsInhomogeneousMatched μ s d` when `s_k > 0` and `0 < d`. -/
theorem IsInhomogeneousMatched.strictMono {n : ℕ} {μ s : Fin (n + 1) → ℝ} {d : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hs : ∀ k, 0 < s k) (hd : 0 < d) :
    StrictMono μ := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  have hsub := hm.sub_eq hs i
  have hpos : 0 < (s i.castSucc + s i.succ) * d := mul_pos (add_pos (hs _) (hs _)) hd
  linarith

/-- Definition 2: `Glim` is the scaling limit
of a scale-indexed matrix family `G(σ)` with scaling factor `K(σ)` as `σ → 0⁺`. -/
def IsScalingLimit {ι : Type*} (G : ℝ → Matrix ι ι ℝ) (K : ℝ → ℝ) (Glim : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Tendsto (fun σ : ℝ ↦ G σ i j / K σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Glim i j))

lemma isScalingLimit_def {ι : Type*} (G : ℝ → Matrix ι ι ℝ) (K : ℝ → ℝ) (Glim : Matrix ι ι ℝ) :
    IsScalingLimit G K Glim =
      ∀ i j, Tendsto (fun σ : ℝ ↦ G σ i j / K σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Glim i j)) := by
  rfl

@[simp, grind =]
theorem isScalingLimit_iff {ι : Type*} {G : ℝ → Matrix ι ι ℝ} {K : ℝ → ℝ}
    {Glim : Matrix ι ι ℝ} :
    IsScalingLimit G K Glim ↔
      ∀ i j, Tendsto (fun σ : ℝ ↦ G σ i j / K σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Glim i j)) := by
  rfl

/-- Equivalence of entrywise `IsScalingLimit` with convergence in the product matrix topology. -/
theorem isScalingLimit_iff_tendsto_matrix {ι : Type*} {G : ℝ → Matrix ι ι ℝ} {K : ℝ → ℝ}
    {Glim : Matrix ι ι ℝ} :
    IsScalingLimit G K Glim ↔
      Tendsto (fun σ : ℝ ↦ (K σ)⁻¹ • G σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Glim) := by
  rw [isScalingLimit_iff]
  constructor
  · intro h
    have hpi :
        Tendsto (fun σ : ℝ ↦ fun i j : ι ↦ (K σ)⁻¹ * G σ i j) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (fun i j : ι ↦ Glim i j)) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
        simpa only [inv_mul_eq_div] using h i j
    exact (continuous_id.matrixOf.tendsto (fun i j : ι ↦ Glim i j)).comp hpi
  · intro h i j
    have helem := ((continuous_id.matrix_elem i j).tendsto Glim).comp h
    simpa only [Function.comp_def, id_eq, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div] using
      helem

/-- Homogeneous Gaussian Wasserstein scaling factor
`K(σ) = √(2π³) (σ³ / d) exp(d² / (8 σ²))` (`equ:W-limit`). -/
def homogScalingFactor (d σ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) * Real.exp (d ^ 2 / (8 * σ ^ 2))

lemma homogScalingFactor_def (d σ : ℝ) :
    homogScalingFactor d σ =
      Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by rfl

@[simp, grind =]
theorem homogScalingFactor_apply (d σ : ℝ) :
    homogScalingFactor d σ =
      Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by rfl

/-- Strict positivity of `homogScalingFactor d σ` for `d > 0` and `σ > 0`. -/
theorem homogScalingFactor_pos {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) :
    0 < homogScalingFactor d σ := by
  rw [homogScalingFactor_apply]; positivity

/-- Inhomogeneous Gaussian Wasserstein scaling factor
`K_in(σ) = √(2π) (σ³ / d) exp((d / σ)² / 2)` (Theorem 3, Section 3.1). -/
def inhomogScalingFactor (d σ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * (σ ^ 3 / d) * Real.exp ((d / σ) ^ 2 / 2)

lemma inhomogScalingFactor_def (d σ : ℝ) :
    inhomogScalingFactor d σ =
      Real.sqrt (2 * Real.pi) * (σ ^ 3 / d) * Real.exp ((d / σ) ^ 2 / 2) := by rfl

@[simp, grind =]
theorem inhomogScalingFactor_apply (d σ : ℝ) :
    inhomogScalingFactor d σ =
      Real.sqrt (2 * Real.pi) * (σ ^ 3 / d) * Real.exp ((d / σ) ^ 2 / 2) := by rfl

/-- Strict positivity of `inhomogScalingFactor d σ` for `d > 0` and `σ > 0`. -/
theorem inhomogScalingFactor_pos {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) :
    0 < inhomogScalingFactor d σ := by
  rw [inhomogScalingFactor_apply]; positivity

/-- Relation `K(2d; σ) = (π / 2) K_in(d; σ)` connecting the homogeneous and inhomogeneous scaling
factors when `s_k = 1` and `d_i = 2d` (Section 3.1, L535–539). -/
theorem homogScalingFactor_two_mul_eq (d σ : ℝ) :
    homogScalingFactor (2 * d) σ = (Real.pi / 2) * inhomogScalingFactor d σ := by
  rw [homogScalingFactor_apply, inhomogScalingFactor_apply]
  have hpi : Real.sqrt (2 * Real.pi ^ 3) = Real.pi * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi ^ 3 = Real.pi ^ 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hexp : (2 * d) ^ 2 / (8 * σ ^ 2) = (d / σ) ^ 2 / 2 := by ring
  rw [hpi, hexp]
  ring

/-- Laplace Wasserstein scaling factor `K_Lap(σ) = π σ² exp(d / (2 σ))` (`Remark L-limit`). -/
def laplaceScalingFactor (d σ : ℝ) : ℝ :=
  Real.pi * σ ^ 2 * Real.exp (d / (2 * σ))

lemma laplaceScalingFactor_def (d σ : ℝ) :
    laplaceScalingFactor d σ = Real.pi * σ ^ 2 * Real.exp (d / (2 * σ)) := by rfl

@[simp, grind =]
theorem laplaceScalingFactor_apply (d σ : ℝ) :
    laplaceScalingFactor d σ = Real.pi * σ ^ 2 * Real.exp (d / (2 * σ)) := by rfl

/-- Strict positivity of `laplaceScalingFactor d σ` for `σ > 0`. -/
theorem laplaceScalingFactor_pos {σ : ℝ} (d : ℝ) (hσ : 0 < σ) :
    0 < laplaceScalingFactor d σ := by
  rw [laplaceScalingFactor_apply]; positivity

/-- Limiting tridiagonal Fisher information matrix `G_{F̃}(θ)` (`Fisher-limit`,
`equ:Fisher-limit-matrix`). -/
def fisherLimitMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (p i.castSucc)⁻¹ + (p i.succ)⁻¹
    else if i.val = j.val + 1 then -(p i.castSucc)⁻¹
    else if j.val = i.val + 1 then -(p i.succ)⁻¹
    else 0

lemma fisherLimitMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    fisherLimitMatrix p = Matrix.of fun i j ↦
      if i = j then (p i.castSucc)⁻¹ + (p i.succ)⁻¹
      else if i.val = j.val + 1 then -(p i.castSucc)⁻¹
      else if j.val = i.val + 1 then -(p i.succ)⁻¹
      else 0 := by rfl

@[simp, grind =]
theorem fisherLimitMatrix_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (i j : Fin n) :
    fisherLimitMatrix p i j =
      if i = j then (p i.castSucc)⁻¹ + (p i.succ)⁻¹
      else if i.val = j.val + 1 then -(p i.castSucc)⁻¹
      else if j.val = i.val + 1 then -(p i.succ)⁻¹
      else 0 := by rfl

/-- Limiting diagonal homogeneous scaling Wasserstein matrix
`G_{W̃}(θ) = diag((p₁ p₂)^{-1/2}, …, (p_{N-1} p_N)^{-1/2})` (`equ:W-limit-matrix`). -/
def wassersteinLimitMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ 1 / Real.sqrt (p i.castSucc * p i.succ)

lemma wassersteinLimitMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    wassersteinLimitMatrix p =
      Matrix.diagonal fun i ↦ 1 / Real.sqrt (p i.castSucc * p i.succ) := by rfl

@[simp, grind =]
theorem wassersteinLimitMatrix_apply_self {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) :
    wassersteinLimitMatrix p i i = 1 / Real.sqrt (p i.castSucc * p i.succ) := by
  simp [wassersteinLimitMatrix]

@[simp, grind =]
theorem wassersteinLimitMatrix_apply_of_ne {n : ℕ} (p : Fin (n + 1) → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    wassersteinLimitMatrix p i j = 0 := by
  simp [wassersteinLimitMatrix, hij]

/-- Limiting diagonal inhomogeneous scaling Wasserstein matrix (`equ:inWasserstein-limit`). -/
def inhomogWassersteinLimitMatrix {n : ℕ} (p s : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦
    Asymptotics.balanceIntegral (s i.succ / s i.castSucc) *
      (s i.succ / p i.succ) ^ (s i.succ / (s i.succ + s i.castSucc)) *
      (s i.castSucc / p i.castSucc) ^ (s i.castSucc / (s i.succ + s i.castSucc)) *
      s i.castSucc

lemma inhomogWassersteinLimitMatrix_def {n : ℕ} (p s : Fin (n + 1) → ℝ) :
    inhomogWassersteinLimitMatrix p s =
      Matrix.diagonal fun i ↦
        Asymptotics.balanceIntegral (s i.succ / s i.castSucc) *
          (s i.succ / p i.succ) ^ (s i.succ / (s i.succ + s i.castSucc)) *
          (s i.castSucc / p i.castSucc) ^ (s i.castSucc / (s i.succ + s i.castSucc)) *
          s i.castSucc := by rfl

@[simp, grind =]
theorem inhomogWassersteinLimitMatrix_apply_self {n : ℕ} (p s : Fin (n + 1) → ℝ) (i : Fin n) :
    inhomogWassersteinLimitMatrix p s i i =
      Asymptotics.balanceIntegral (s i.succ / s i.castSucc) *
        (s i.succ / p i.succ) ^ (s i.succ / (s i.succ + s i.castSucc)) *
        (s i.castSucc / p i.castSucc) ^ (s i.castSucc / (s i.succ + s i.castSucc)) *
        s i.castSucc := by
  simp [inhomogWassersteinLimitMatrix]

@[simp, grind =]
theorem inhomogWassersteinLimitMatrix_apply_of_ne {n : ℕ} (p s : Fin (n + 1) → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    inhomogWassersteinLimitMatrix p s i j = 0 := by
  simp [inhomogWassersteinLimitMatrix, hij]

/-- Specialization of `inhomogWassersteinLimitMatrix p (fun _ ↦ 1)` to `(π / 2)` times
`wassersteinLimitMatrix p` (Section 3.1, L535–539). -/
theorem inhomogWassersteinLimitMatrix_ones {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) :
    inhomogWassersteinLimitMatrix p (fun _ ↦ 1) =
      (Real.pi / 2) • wassersteinLimitMatrix p := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [inhomogWassersteinLimitMatrix_apply_self, Matrix.smul_apply,
      wassersteinLimitMatrix_apply_self, smul_eq_mul, div_one, Asymptotics.balanceIntegral_one,
      mul_one, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
    have h1 : (1 / p i.succ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (p i.succ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h2 : (1 / p i.castSucc) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (p i.castSucc) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [h1, h2, Real.sqrt_mul (hp i.castSucc).le]
    ring
  · simp [hij]

/-! ### 3. Unconditional Non-Degenerate Domain Witnesses -/

/-- Unconditional non-degenerate witness on a 3-component (`n = 2`) homogeneous Gaussian mixture
model with `θ = (2/3, 1/3)`, `p = (1/3, 1/3, 1/3)`, `μ = (0, 1, 2)`, and `σ_k = 1`. -/
theorem exists_validTheta_and_isHomogeneousGMM :
    ∃ (θ : Fin 2 → ℝ) (μ σ : Fin 3 → ℝ),
      IsValidTheta θ ∧ IsHomogeneousGMM μ σ 1 1 ∧ ∀ k : Fin 3, 0 < weightsOfTheta θ k := by
  refine ⟨![2 / 3, 1 / 3], ![0, 1, 2], fun _ ↦ 1, ?_, ?_, ?_⟩
  · refine isValidTheta_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all; norm_num
    · fin_cases i <;> simp <;> norm_num
  · refine isHomogeneousGMM_iff.mpr ⟨fun _ ↦ rfl, isHomogeneousMeans_iff.mpr fun i ↦ ?_⟩
    fin_cases i <;> simp; norm_num
  · intro k
    fin_cases k <;> simp [weightsOfTheta_apply, thetaExt] <;> norm_num

/-- Unconditional non-degenerate witness on a 3-component (`n = 2`) variance-matched inhomogeneous
Gaussian mixture model with distinct adjacent gaps `μ₁ - μ₀ = 1 ≠ 2 = μ₂ - μ₁` and scale
multipliers `s = (1, 1, 3)`. -/
theorem exists_validTheta_and_isInhomogeneousMatched :
    ∃ (θ : Fin 2 → ℝ) (μ s : Fin 3 → ℝ),
      IsValidTheta θ ∧ IsInhomogeneousMatched μ s (1 / 2) ∧
        μ 1 - μ 0 ≠ μ 2 - μ 1 ∧ ∀ k : Fin 3, 0 < s k := by
  refine ⟨![3 / 4, 1 / 4], ![-1, 0, 2], ![1, 1, 3], ?_, ?_, ?_, ?_⟩
  · refine isValidTheta_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all; norm_num
    · fin_cases i <;> simp <;> norm_num
  · refine isInhomogeneousMatched_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp <;> norm_num
  · simp
  · intro k
    fin_cases k <;> simp

end Papers.arxiv_2309_12997

end

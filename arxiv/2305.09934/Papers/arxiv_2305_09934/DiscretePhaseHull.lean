module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.PhaseHull
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Discrete Phase Angle Hulls and Uniform Phase Constellations

This module formalizes the polyhedral convex hull characterization of circular phase-constrained
sets $\mathcal{G}_{ij}(R_{ij})$ over discrete phase sets $\mathcal{A} = \{\theta_1, \dots,
\theta_M\}$ with $M \ge 3$, its specialization to uniform $M$-PSK constellations $\mathcal{A}^M$,
the exact disk-intersected hull for $M \ge 2$, zero-containment for uniform constellations, a
counterexample showing that the unbounded halfspace intersection fails at $M = 2$, and a
non-degenerate hexagonal constellation witness.

## Main declarations

- **Discrete phase geometry**: `discreteNextAngle`, `discreteNextAngle_def`, `discreteCosMid`,
  `discreteCosMid_def`, `discreteSinMid`, `discreteSinMid_def`, `discreteCosHalfGap`,
  `discreteCosHalfGap_def`, `gHullDiscreteDesc`, `mem_gHullDiscreteDesc_iff`.
- **Discrete & uniform convex hulls**: `convexHull_gSet_discrete`,
  `convexHull_gSet_uniformPhaseSet`, `convexHull_gSet_discrete_inter_ball`,
  `zero_mem_convexHull_gSet_uniformPhaseSet`.
- **Counterexample & non-degenerate witness**: `gHullDiscreteDesc_two_counterexample`,
  `gHullDiscreteDesc_hexagon_witness`.

## Source correspondence

- `CSDR.tex` (`arXiv:2305.09934v1`):
  - Section 2 (lines 240–254): Proposition 2 and Figure 1
    (`\label{fig1}`, right panel).
  - Section 4 (lines 652–692): Case 2 zero-in-hull property for uniform discrete phase
    constellations $\mathcal{A}^M$ ($M \ge 3$).
-/

public section

namespace Papers.arxiv_2305_09934

open Complex Real Set
open scoped Pointwise

section DiscreteHull

/-- Cyclic next angle in a discrete sorted list `θ : Fin M → ℝ`, wrapping around by `2 * π`. -/
noncomputable def discreteNextAngle {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) : ℝ :=
  if h : t.val + 1 < M then θ ⟨t.val + 1, h⟩
  else θ ⟨0, Nat.pos_of_ne_zero (Fin.pos t).ne'⟩ + 2 * Real.pi

/-- Definitional characterization of `discreteNextAngle`. -/
theorem discreteNextAngle_def {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) :
    discreteNextAngle θ t =
      if h : t.val + 1 < M then θ ⟨t.val + 1, h⟩
      else θ ⟨0, Nat.pos_of_ne_zero (Fin.pos t).ne'⟩ + 2 * Real.pi := by rfl

/-- Cosine of the midpoint angle `(θ t + discreteNextAngle θ t) / 2`. -/
noncomputable def discreteCosMid {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) : ℝ :=
  Real.cos ((θ t + discreteNextAngle θ t) / 2)

/-- Definitional characterization of `discreteCosMid`. -/
theorem discreteCosMid_def {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) :
    discreteCosMid θ t = Real.cos ((θ t + discreteNextAngle θ t) / 2) := by rfl

/-- Sine of the midpoint angle `(θ t + discreteNextAngle θ t) / 2`. -/
noncomputable def discreteSinMid {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) : ℝ :=
  Real.sin ((θ t + discreteNextAngle θ t) / 2)

/-- Definitional characterization of `discreteSinMid`. -/
theorem discreteSinMid_def {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) :
    discreteSinMid θ t = Real.sin ((θ t + discreteNextAngle θ t) / 2) := by rfl

/-- Cosine of the half-gap `(discreteNextAngle θ t - θ t) / 2`. -/
noncomputable def discreteCosHalfGap {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) : ℝ :=
  Real.cos ((discreteNextAngle θ t - θ t) / 2)

/-- Definitional characterization of `discreteCosHalfGap`. -/
theorem discreteCosHalfGap_def {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) :
    discreteCosHalfGap θ t = Real.cos ((discreteNextAngle θ t - θ t) / 2) := by rfl

/-- Polyhedral halfspace intersection describing the discrete phase hull. -/
noncomputable def gHullDiscreteDesc {M : ℕ} (θ : Fin M → ℝ) (r : ℝ) : Set ℂ :=
  {z : ℂ | ∀ t : Fin M,
    discreteCosMid θ t * z.re + discreteSinMid θ t * z.im ≤ discreteCosHalfGap θ t * r}

/-- Simp and grind membership characterization of `gHullDiscreteDesc`. -/
@[simp, grind =]
theorem mem_gHullDiscreteDesc_iff {M : ℕ} (θ : Fin M → ℝ) (r : ℝ) (z : ℂ) :
    z ∈ gHullDiscreteDesc θ r ↔
      ∀ t : Fin M,
        discreteCosMid θ t * z.re + discreteSinMid θ t * z.im ≤ discreteCosHalfGap θ t * r :=
  Iff.rfl

private theorem discrete_halfGap_bounds {M : ℕ} (hM : 2 ≤ M) {θ : Fin M → ℝ}
    (h0 : 0 ≤ θ ⟨0, by omega⟩) (hmono : StrictMono θ) (h2pi : ∀ t, θ t < 2 * Real.pi)
    (t : Fin M) :
    0 < (discreteNextAngle θ t - θ t) / 2 ∧ (discreteNextAngle θ t - θ t) / 2 < Real.pi := by
  unfold discreteNextAngle
  split_ifs with ht
  · have h1 : θ t < θ ⟨t.val + 1, ht⟩ := hmono (Nat.lt_succ_self t.val)
    have h2 : θ ⟨0, by omega⟩ ≤ θ t := hmono.monotone (Fin.le_def.mpr (Nat.zero_le _))
    have h3 : θ ⟨t.val + 1, ht⟩ < 2 * Real.pi := h2pi _
    constructor <;> linarith
  · have hlt_m : t.val < M := t.isLt
    have h1 : θ ⟨0, by omega⟩ < θ t := hmono (Fin.lt_def.mpr (by change 0 < t.val; omega))
    have h2 : θ t < 2 * Real.pi := h2pi t
    constructor <;> linarith

private theorem cos_le_cos_of_mem_Icc_symm {δ α : ℝ}
    (hδ0 : 0 ≤ δ) (h1 : δ ≤ α) (h2 : α ≤ 2 * Real.pi - δ) :
    Real.cos α ≤ Real.cos δ := by
  rcases le_or_gt α Real.pi with hαπ | hπα
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 hαπ h1
  · rw [← Real.cos_two_pi_sub α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)

private theorem cos_lt_cos_of_mem_Ioo_symm {δ α : ℝ}
    (hδ0 : 0 ≤ δ) (h1 : δ < α) (h2 : α < 2 * Real.pi - δ) :
    Real.cos α < Real.cos δ := by
  rcases le_or_gt α Real.pi with hαπ | hπα
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 hαπ h1
  · rw [← Real.cos_two_pi_sub α]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0 (by linarith) (by linarith)

private theorem convexHull_gSet_subset_gHullDiscreteDesc {M : ℕ} (hM : 2 ≤ M)
    {θ : Fin M → ℝ} (h0 : 0 ≤ θ ⟨0, by omega⟩) (hmono : StrictMono θ)
    (h2pi : ∀ t, θ t < 2 * Real.pi) {r : ℝ} (hr : 0 ≤ r) :
    convexHull ℝ (gSet (Set.range θ) r) ⊆ gHullDiscreteDesc θ r := by
  have hconv : Convex ℝ (gHullDiscreteDesc θ r) := by
    have heq : gHullDiscreteDesc θ r = ⋂ t : Fin M,
        {z : ℂ | discreteCosMid θ t * z.re + discreteSinMid θ t * z.im ≤
          discreteCosHalfGap θ t * r} := by ext z; simp [gHullDiscreteDesc]
    rw [heq]
    refine convex_iInter fun t ↦ convex_halfSpace_le ?_ _
    refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
    · simp only [Complex.add_re, Complex.add_im]; ring
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  refine convexHull_min ?_ hconv
  have hne : (Set.range θ).Nonempty := ⟨θ ⟨0, by omega⟩, Set.mem_range_self _⟩
  rw [gSet_eq_polar hne hr]
  rintro z ⟨_, ⟨s, rfl⟩, rfl⟩ t
  rw [real_mul_exp_re, real_mul_exp_im]
  have hdot :
      discreteCosMid θ t * (r * Real.cos (θ s)) + discreteSinMid θ t * (r * Real.sin (θ s)) =
        r * Real.cos ((θ t + discreteNextAngle θ t) / 2 - θ s) := by
    unfold discreteCosMid discreteSinMid; rw [Real.cos_sub]; ring
  rw [hdot]
  have ⟨hδ0, _⟩ := discrete_halfGap_bounds hM h0 hmono h2pi t
  have hcos_le :
      Real.cos ((θ t + discreteNextAngle θ t) / 2 - θ s) ≤
        Real.cos ((discreteNextAngle θ t - θ t) / 2) := by
    have hδ0' : 0 ≤ (discreteNextAngle θ t - θ t) / 2 := hδ0.le
    by_cases ht : t.val + 1 < M
    · have hnext : discreteNextAngle θ t = θ ⟨t.val + 1, ht⟩ := by simp [discreteNextAngle, ht]
      rw [hnext] at hδ0' ⊢
      rcases le_or_gt s.val t.val with hst | hts
      · have hle : θ s ≤ θ t := hmono.monotone hst
        have hs0 : θ ⟨0, by omega⟩ ≤ θ s := hmono.monotone (Fin.le_def.mpr (Nat.zero_le _))
        have hlt2 : θ ⟨t.val + 1, ht⟩ < 2 * Real.pi := h2pi _
        exact cos_le_cos_of_mem_Icc_symm hδ0' (by linarith) (by linarith)
      · have hle : θ ⟨t.val + 1, ht⟩ ≤ θ s := hmono.monotone (Nat.succ_le_of_lt hts)
        have ht0 : θ ⟨0, by omega⟩ ≤ θ t := hmono.monotone (Fin.le_def.mpr (Nat.zero_le _))
        have hs2 : θ s < 2 * Real.pi := h2pi s
        rw [← Real.cos_neg ((θ t + θ ⟨t.val + 1, ht⟩) / 2 - θ s), neg_sub]
        exact cos_le_cos_of_mem_Icc_symm hδ0' (by linarith) (by linarith)
    · have hnext : discreteNextAngle θ t =
          θ ⟨0, Nat.pos_of_ne_zero (Fin.pos t).ne'⟩ + 2 * Real.pi := by
        simp [discreteNextAngle, ht]
      rw [hnext] at hδ0' ⊢
      have ht_lt : t.val < M := t.isLt; have hs_lt : s.val < M := s.isLt
      have hs_le : θ s ≤ θ t := hmono.monotone (Fin.le_def.mpr (by omega))
      have hs_ge : θ ⟨0, by omega⟩ ≤ θ s := hmono.monotone (Fin.le_def.mpr (Nat.zero_le _))
      exact cos_le_cos_of_mem_Icc_symm hδ0' (by linarith) (by linarith)
  exact (mul_le_mul_of_nonneg_left hcos_le hr).trans_eq (mul_comm r _)

private def nextFin {M : ℕ} (t : Fin M) : Fin M :=
  if h : t.val + 1 < M then ⟨t.val + 1, h⟩
  else ⟨0, Nat.pos_of_ne_zero (Fin.pos t).ne'⟩

private def prevFin {M : ℕ} (t : Fin M) : Fin M :=
  if h : 0 < t.val then ⟨t.val - 1, by omega⟩
  else ⟨M - 1, Nat.sub_lt (Fin.pos t) Nat.zero_lt_one⟩

private def nextFinEquiv (M : ℕ) : Fin M ≃ Fin M where
  toFun := nextFin
  invFun := prevFin
  left_inv t := by
    have ht_lt : t.val < M := t.isLt
    by_cases h1 : t.val + 1 < M
    · rw [show nextFin t = ⟨t.val + 1, h1⟩ from by simp [nextFin, h1]]
      apply Fin.ext; simp [prevFin]
    · rw [show nextFin t = ⟨0, Nat.pos_of_ne_zero (Fin.pos t).ne'⟩ from by simp [nextFin, h1]]
      apply Fin.ext; simp only [prevFin, Nat.lt_irrefl, ↓reduceDIte]; omega
  right_inv t := by
    have ht_lt : t.val < M := t.isLt
    by_cases h1 : 0 < t.val
    · rw [show prevFin t = ⟨t.val - 1, by omega⟩ from by simp [prevFin, h1]]
      have hlt : t.val - 1 + 1 < M := by omega
      apply Fin.ext; simp only [nextFin, hlt, ↓reduceDIte]; omega
    · rw [show prevFin t = ⟨M - 1, Nat.sub_lt (Fin.pos t) Nat.zero_lt_one⟩ from by
        simp [prevFin, h1]]
      have hnot : ¬(M - 1 + 1 < M) := by omega
      apply Fin.ext; simp only [nextFin, hnot, ↓reduceDIte]; omega

private theorem discreteNextAngle_eq_nextFin {M : ℕ} (θ : Fin M → ℝ) (t : Fin M) :
    Real.sin (discreteNextAngle θ t) = Real.sin (θ (nextFin t)) ∧
      Real.cos (discreteNextAngle θ t) = Real.cos (θ (nextFin t)) := by
  unfold discreteNextAngle nextFin
  split_ifs with ht
  · exact ⟨rfl, rfl⟩
  · exact ⟨Real.sin_add_two_pi _, Real.cos_add_two_pi _⟩

private theorem sum_discrete_sin_cos_diff_zero {M : ℕ} (θ : Fin M → ℝ) (z : ℂ) :
    ∑ t : Fin M,
      2 * Real.sin ((discreteNextAngle θ t - θ t) / 2) *
        (discreteCosMid θ t * z.re + discreteSinMid θ t * z.im) = 0 := by
  have hterm : ∀ t : Fin M,
      2 * Real.sin ((discreteNextAngle θ t - θ t) / 2) *
        (discreteCosMid θ t * z.re + discreteSinMid θ t * z.im) =
      (Real.sin (discreteNextAngle θ t) - Real.sin (θ t)) * z.re +
        (Real.cos (θ t) - Real.cos (discreteNextAngle θ t)) * z.im := by
    intro t; unfold discreteCosMid discreteSinMid
    have hsin : Real.sin (discreteNextAngle θ t) - Real.sin (θ t) =
        2 * Real.sin ((discreteNextAngle θ t - θ t) / 2) *
          Real.cos ((θ t + discreteNextAngle θ t) / 2) := by rw [Real.sin_sub_sin]; ring_nf
    have hcos : Real.cos (θ t) - Real.cos (discreteNextAngle θ t) =
        2 * Real.sin ((discreteNextAngle θ t - θ t) / 2) *
          Real.sin ((θ t + discreteNextAngle θ t) / 2) := by
      rw [Real.cos_sub_cos]
      have hneg : Real.sin ((θ t - discreteNextAngle θ t) / 2) =
          -Real.sin ((discreteNextAngle θ t - θ t) / 2) := by rw [← Real.sin_neg]; ring_nf
      rw [hneg]; ring
    rw [hsin, hcos]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  let e : Fin M ≃ Fin M := nextFinEquiv M
  have hsin_sum : ∑ t : Fin M, Real.sin (discreteNextAngle θ t) = ∑ t : Fin M, Real.sin (θ t) :=
    (Finset.sum_congr rfl fun t _ ↦ (discreteNextAngle_eq_nextFin θ t).1).trans
      (e.sum_comp (fun t ↦ Real.sin (θ t)))
  have hcos_sum : ∑ t : Fin M, Real.cos (discreteNextAngle θ t) = ∑ t : Fin M, Real.cos (θ t) :=
    (Finset.sum_congr rfl fun t _ ↦ (discreteNextAngle_eq_nextFin θ t).2).trans
      (e.sum_comp (fun t ↦ Real.cos (θ t)))
  rw [hsin_sum, hcos_sum, sub_self, sub_self, zero_mul, zero_mul, add_zero]

private theorem eq_zero_of_mem_gHullDiscreteDesc_zero {M : ℕ} (hM : 3 ≤ M)
    {θ : Fin M → ℝ} (h0 : 0 ≤ θ ⟨0, by omega⟩) (hmono : StrictMono θ)
    (h2pi : ∀ t, θ t < 2 * Real.pi) {z : ℂ} (hz : z ∈ gHullDiscreteDesc θ 0) :
    z = 0 := by
  let f : Fin M → ℝ := fun t ↦
    2 * Real.sin ((discreteNextAngle θ t - θ t) / 2) *
      (discreteCosMid θ t * z.re + discreteSinMid θ t * z.im)
  have hf_sum : ∑ t : Fin M, f t = 0 := sum_discrete_sin_cos_diff_zero θ z
  have hsin_pos : ∀ t : Fin M, 0 < 2 * Real.sin ((discreteNextAngle θ t - θ t) / 2) := by
    intro t
    have ⟨hd0, hdπ⟩ := discrete_halfGap_bounds (by omega) h0 hmono h2pi t
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hd0 hdπ)
  have hf_nonpos : ∀ t ∈ (Finset.univ : Finset (Fin M)), f t ≤ 0 := by
    intro t _
    have hdot : discreteCosMid θ t * z.re + discreteSinMid θ t * z.im ≤ 0 := by simpa using hz t
    exact mul_nonpos_of_nonneg_of_nonpos (hsin_pos t).le hdot
  have hf_zero : ∀ t : Fin M, f t = 0 := by
    intro t
    have hle := hf_nonpos t (Finset.mem_univ t)
    by_contra hne
    have hlt : 0 < -f t := neg_pos.mpr (lt_of_le_of_ne hle hne)
    have hsum_pos : 0 < ∑ s : Fin M, (-f s) :=
      Finset.sum_pos' (fun s hs ↦ neg_nonneg.mpr (hf_nonpos s hs)) ⟨t, Finset.mem_univ t, hlt⟩
    rw [Finset.sum_neg_distrib, hf_sum, neg_zero] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  have hdot_zero : ∀ t : Fin M,
      discreteCosMid θ t * z.re + discreteSinMid θ t * z.im = 0 := fun t ↦
    (mul_eq_zero.mp (hf_zero t)).resolve_left (hsin_pos t).ne'
  let t₀ : Fin M := ⟨0, by omega⟩; let t₁ : Fin M := ⟨1, by omega⟩; let t₂ : Fin M := ⟨2, by omega⟩
  have h0eq := hdot_zero t₀; have h1eq := hdot_zero t₁
  have hdet_eq :
      discreteCosMid θ t₀ * discreteSinMid θ t₁ - discreteCosMid θ t₁ * discreteSinMid θ t₀ =
        Real.sin ((θ t₂ - θ t₀) / 2) := by
    unfold discreteCosMid discreteSinMid discreteNextAngle
    have h0lt : t₀.val + 1 < M := by simp [t₀]; omega
    have h1lt : t₁.val + 1 < M := by simp [t₁]; omega
    simp only [h0lt, h1lt, dite_true]
    rw [show (⟨t₀.val + 1, h0lt⟩ : Fin M) = t₁ from Fin.ext rfl,
      show (⟨t₁.val + 1, h1lt⟩ : Fin M) = t₂ from Fin.ext rfl]
    have harg : (θ t₁ + θ t₂) / 2 - (θ t₀ + θ t₁) / 2 = (θ t₂ - θ t₀) / 2 := by ring
    rw [← harg, Real.sin_sub]; ring
  have hdet_pos :
      0 < discreteCosMid θ t₀ * discreteSinMid θ t₁ -
        discreteCosMid θ t₁ * discreteSinMid θ t₀ := by
    rw [hdet_eq]
    have h0lt2 : θ t₀ < θ t₂ := hmono (by simp [t₀, t₂] : t₀ < t₂)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2pi t₂])
  have hre : (discreteCosMid θ t₀ * discreteSinMid θ t₁ -
      discreteCosMid θ t₁ * discreteSinMid θ t₀) * z.re = 0 := by
    linear_combination discreteSinMid θ t₁ * h0eq - discreteSinMid θ t₀ * h1eq
  have him : (discreteCosMid θ t₀ * discreteSinMid θ t₁ -
      discreteCosMid θ t₁ * discreteSinMid θ t₀) * z.im = 0 := by
    linear_combination discreteCosMid θ t₀ * h1eq - discreteCosMid θ t₁ * h0eq
  exact Complex.ext ((mul_eq_zero.mp hre).resolve_left hdet_pos.ne')
    ((mul_eq_zero.mp him).resolve_left hdet_pos.ne')

private def cross2D (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

private theorem cross2D_cramer (a b y : ℂ) :
    (cross2D a b) • y = (cross2D y b) • a + (cross2D a y) • b := by
  apply Complex.ext <;> simp only [cross2D, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private theorem cross2D_exp (α β : ℝ) :
    cross2D (Complex.exp ((α : ℂ) * Complex.I)) (Complex.exp ((β : ℂ) * Complex.I)) =
      Real.sin (β - α) := by
  simp only [cross2D, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.sin_sub]; ring

private theorem discrete_diff_exp {M : ℕ} (hM : 0 < M) (θ : Fin M → ℝ) (t : Fin M) :
    Complex.exp ((θ t : ℂ) * Complex.I) - Complex.exp ((θ ⟨0, hM⟩ : ℂ) * Complex.I) =
      (2 * Real.sin ((θ t - θ ⟨0, hM⟩) / 2)) •
        Complex.exp ((((θ t + θ ⟨0, hM⟩ + Real.pi) / 2 : ℝ) : ℂ) * Complex.I) := by
  let t₀ : Fin M := ⟨0, hM⟩
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero]
    have hcos : Real.cos (θ t) - Real.cos (θ t₀) =
        -2 * Real.sin ((θ t + θ t₀) / 2) * Real.sin ((θ t - θ t₀) / 2) :=
      Real.cos_sub_cos _ _
    have harg : (θ t + θ t₀ + Real.pi) / 2 = (θ t + θ t₀) / 2 + Real.pi / 2 := by ring
    rw [hcos, harg, Real.cos_add_pi_div_two]; ring
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, add_zero]
    have hsin : Real.sin (θ t) - Real.sin (θ t₀) =
        2 * Real.sin ((θ t - θ t₀) / 2) * Real.cos ((θ t + θ t₀) / 2) :=
      Real.sin_sub_sin _ _
    have harg : (θ t + θ t₀ + Real.pi) / 2 = (θ t + θ t₀) / 2 + Real.pi / 2 := by ring
    rw [hsin, harg, Real.sin_add_pi_div_two]

private theorem discrete_cross_start {M : ℕ} (hM : 2 ≤ M) (θ : Fin M → ℝ) {w : ℂ}
    (hw : w ∈ gHullDiscreteDesc θ 1) :
    0 ≤ cross2D
      (Complex.exp ((((θ ⟨1, by omega⟩ + θ ⟨0, by omega⟩ + Real.pi) / 2 : ℝ) : ℂ) * Complex.I))
      (w - Complex.exp ((θ ⟨0, by omega⟩ : ℂ) * Complex.I)) := by
  let t₀ : Fin M := ⟨0, by omega⟩; let t₁ : Fin M := ⟨1, by omega⟩
  let y : ℂ := w - Complex.exp ((θ t₀ : ℂ) * Complex.I)
  have hdot0 : discreteCosMid θ t₀ * w.re + discreteSinMid θ t₀ * w.im ≤
      discreteCosHalfGap θ t₀ := by simpa using hw t₀
  have hcos_eq : discreteCosHalfGap θ t₀ =
      discreteCosMid θ t₀ * (Complex.exp ((θ t₀ : ℂ) * Complex.I)).re +
        discreteSinMid θ t₀ * (Complex.exp ((θ t₀ : ℂ) * Complex.I)).im := by
    unfold discreteCosHalfGap discreteCosMid discreteSinMid
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [← Real.cos_sub]; congr 1; ring
  have hdot_y : discreteCosMid θ t₀ * y.re + discreteSinMid θ t₀ * y.im ≤ 0 := by
    simp only [y, Complex.sub_re, Complex.sub_im]; linarith [hdot0, hcos_eq]
  have hlt0 : t₀.val + 1 < M := by simp [t₀]; omega
  have hnext0 : discreteNextAngle θ t₀ = θ t₁ := by simp [discreteNextAngle, t₀, t₁, hlt0]
  have hψ1 :
      (θ t₁ + θ t₀ + Real.pi) / 2 = (θ t₀ + discreteNextAngle θ t₀) / 2 + Real.pi / 2 := by
    rw [hnext0]; ring
  have hcross_eq :
      cross2D (Complex.exp ((((θ t₁ + θ t₀ + Real.pi) / 2 : ℝ) : ℂ) * Complex.I)) y =
        -(discreteCosMid θ t₀ * y.re + discreteSinMid θ t₀ * y.im) := by
    simp only [cross2D, hψ1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    unfold discreteCosMid discreteSinMid; ring
  linarith

private theorem discrete_cross_end {M : ℕ} (hM : 2 ≤ M) (θ : Fin M → ℝ) {w : ℂ}
    (hw : w ∈ gHullDiscreteDesc θ 1) :
    cross2D
        (Complex.exp ((((θ ⟨M - 1, by omega⟩ + θ ⟨0, by omega⟩ + Real.pi) / 2 : ℝ) : ℂ) *
          Complex.I))
        (w - Complex.exp ((θ ⟨0, by omega⟩ : ℂ) * Complex.I)) ≤ 0 := by
  let t₀ : Fin M := ⟨0, by omega⟩; let tLast : Fin M := ⟨M - 1, by omega⟩
  let y : ℂ := w - Complex.exp ((θ t₀ : ℂ) * Complex.I)
  have hdotLast : discreteCosMid θ tLast * w.re + discreteSinMid θ tLast * w.im ≤
      discreteCosHalfGap θ tLast := by simpa using hw tLast
  have hnot : ¬(tLast.val + 1 < M) := by simp [tLast]; omega
  have hnextL : discreteNextAngle θ tLast = θ t₀ + 2 * Real.pi := by
    simp [discreteNextAngle, tLast, t₀, hnot]
  have hcos_eq : discreteCosHalfGap θ tLast =
      discreteCosMid θ tLast * (Complex.exp ((θ t₀ : ℂ) * Complex.I)).re +
        discreteSinMid θ tLast * (Complex.exp ((θ t₀ : ℂ) * Complex.I)).im := by
    unfold discreteCosHalfGap discreteCosMid discreteSinMid
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [← Real.cos_sub, hnextL]
    have harg1 : (θ t₀ + 2 * Real.pi - θ tLast) / 2 =
        2 * Real.pi - ((θ tLast + (θ t₀ + 2 * Real.pi)) / 2 - θ t₀) := by ring
    rw [harg1, Real.cos_two_pi_sub]
  have hdot_y : discreteCosMid θ tLast * y.re + discreteSinMid θ tLast * y.im ≤ 0 := by
    simp only [y, Complex.sub_re, Complex.sub_im]; linarith [hdotLast, hcos_eq]
  have hψL :
      (θ tLast + θ t₀ + Real.pi) / 2 = (θ tLast + discreteNextAngle θ tLast) / 2 - Real.pi / 2 := by
    rw [hnextL]; ring
  have hcross_eq :
      cross2D (Complex.exp ((((θ tLast + θ t₀ + Real.pi) / 2 : ℝ) : ℂ) * Complex.I)) y =
        discreteCosMid θ tLast * y.re + discreteSinMid θ tLast * y.im := by
    simp only [cross2D, hψL, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    unfold discreteCosMid discreteSinMid; ring
  linarith

private theorem mem_convexHull_gSet_discrete_one {M : ℕ} (hM : 3 ≤ M)
    {θ : Fin M → ℝ} (h0 : 0 ≤ θ ⟨0, by omega⟩) (hmono : StrictMono θ)
    (h2pi : ∀ t, θ t < 2 * Real.pi) {w : ℂ} (hw : w ∈ gHullDiscreteDesc θ 1) :
    w ∈ convexHull ℝ (gSet (Set.range θ) 1) := by
  let u : Fin M → ℂ := fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I)
  have hu_mem : ∀ t : Fin M, u t ∈ convexHull ℝ (gSet (Set.range θ) 1) := by
    intro t; apply subset_convexHull ℝ
    rw [gSet_eq_polar ⟨θ t, Set.mem_range_self t⟩ zero_le_one]
    exact ⟨θ t, Set.mem_range_self t, by simp [u]⟩
  let t₀ : Fin M := ⟨0, by omega⟩; let t₁ : Fin M := ⟨1, by omega⟩
  let tLast : Fin M := ⟨M - 1, by omega⟩
  let ψ : Fin M → ℝ := fun t ↦ (θ t + θ t₀ + Real.pi) / 2
  let e : Fin M → ℂ := fun t ↦ Complex.exp ((ψ t : ℂ) * Complex.I)
  let y : ℂ := w - u t₀
  have hcross_start : 0 ≤ cross2D (e t₁) y := discrete_cross_start (by omega) θ hw
  have hcross_end : cross2D (e tLast) y ≤ 0 := discrete_cross_end (by omega) θ hw
  let S : Finset (Fin M) := Finset.univ.filter fun t ↦
    1 ≤ t.val ∧ t.val + 1 < M ∧ 0 ≤ cross2D (e t) y
  have hS_ne : S.Nonempty :=
    ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t₁], by simp [t₁]; omega, hcross_start⟩⟩
  obtain ⟨t, htS, htmax⟩ := S.exists_max_image (fun s : Fin M ↦ s.val) hS_ne
  have ht_mem := Finset.mem_filter.mp htS
  have ht1 : 1 ≤ t.val := ht_mem.2.1
  have ht_lt : t.val + 1 < M := ht_mem.2.2.1
  have hcross_t : 0 ≤ cross2D (e t) y := ht_mem.2.2.2
  let tNext : Fin M := ⟨t.val + 1, ht_lt⟩
  have hcross_next : cross2D (e tNext) y ≤ 0 := by
    rcases Nat.lt_or_eq_of_le (show t.val + 1 ≤ M - 1 by omega) with hlt | heq
    · by_contra hgt
      push Not at hgt
      have hmemNext : tNext ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [tNext]; omega,
          by dsimp [tNext]; omega, hgt.le⟩
      have hle := htmax tNext hmemNext
      dsimp [tNext] at hle
      omega
    · have htN_eq : tNext = tLast := Fin.ext (by simp [tNext, tLast, heq])
      exact htN_eq ▸ hcross_end
  have hD_pos : 0 < cross2D (e t) (e tNext) := by
    have hD_eq : cross2D (e t) (e tNext) = Real.sin ((θ tNext - θ t) / 2) := by
      rw [cross2D_exp]; congr 1; simp only [ψ]; ring
    rw [hD_eq]
    have hlt : θ t < θ tNext := hmono (Nat.lt_succ_self t.val)
    have ht_ge : θ ⟨0, by omega⟩ ≤ θ t := hmono.monotone (Fin.le_def.mpr (Nat.zero_le _))
    have hnext_lt : θ tNext < 2 * Real.pi := h2pi tNext
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hct_pos : 0 < 2 * Real.sin ((θ t - θ t₀) / 2) := by
    have hlt : θ t₀ < θ t := hmono (Fin.lt_def.mpr (by change 0 < t.val; omega))
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2pi t]))
  have hcnext_pos : 0 < 2 * Real.sin ((θ tNext - θ t₀) / 2) := by
    have hlt : θ t₀ < θ tNext := hmono (Fin.lt_def.mpr (by dsimp [t₀, tNext]; omega))
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2pi tNext]))
  let D : ℝ := cross2D (e t) (e tNext)
  let ct : ℝ := 2 * Real.sin ((θ t - θ t₀) / 2)
  let cnext : ℝ := 2 * Real.sin ((θ tNext - θ t₀) / 2)
  let α : ℝ := cross2D y (e tNext) / (D * ct)
  let β : ℝ := cross2D (e t) y / (D * cnext)
  have hα_nonneg : 0 ≤ α := by
    have hneg_y : cross2D y (e tNext) = -cross2D (e tNext) y := by simp only [cross2D]; ring
    exact div_nonneg (by linarith) (mul_pos hD_pos hct_pos).le
  have hβ_nonneg : 0 ≤ β := div_nonneg hcross_t (mul_pos hD_pos hcnext_pos).le
  have hy_comb : y = α • (u t - u t₀) + β • (u tNext - u t₀) := by
    rw [discrete_diff_exp (by omega) θ t, discrete_diff_exp (by omega) θ tNext]
    have h1 : α • (ct • e t) = (cross2D y (e tNext) / D) • e t := by
      rw [smul_smul]; congr 1; dsimp [α]; rw [← div_div, div_mul_cancel₀ _ hct_pos.ne']
    have h2 : β • (cnext • e tNext) = (cross2D (e t) y / D) • e tNext := by
      rw [smul_smul]; congr 1; dsimp [β]; rw [← div_div, div_mul_cancel₀ _ hcnext_pos.ne']
    rw [h1, h2]
    have hinv := congrArg (D⁻¹ • ·) (cross2D_cramer (e t) (e tNext) y)
    rw [smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul, smul_add, smul_smul, smul_smul,
      inv_mul_eq_div, inv_mul_eq_div] at hinv
    exact hinv
  let dotN : ℂ → ℝ := fun z ↦ discreteCosMid θ t * z.re + discreteSinMid θ t * z.im
  have hnext_t : discreteNextAngle θ t = θ tNext := by simp [discreteNextAngle, ht_lt, tNext]
  have hdot_u : ∀ s : Fin M, dotN (u s) = Real.cos ((θ t + θ tNext) / 2 - θ s) := by
    intro s; dsimp [dotN, discreteCosMid, discreteSinMid]; rw [hnext_t, Real.cos_sub]
    simp only [u, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hdot_t : dotN (u t) = discreteCosHalfGap θ t := by
    rw [hdot_u t]; dsimp [discreteCosHalfGap]; rw [hnext_t]; congr 1; ring
  have hdot_tNext : dotN (u tNext) = discreteCosHalfGap θ t := by
    rw [hdot_u tNext]; dsimp [discreteCosHalfGap]
    rw [hnext_t, ← Real.cos_neg ((θ t + θ tNext) / 2 - θ tNext)]; congr 1; ring
  have hdot_t0_lt : dotN (u t₀) < discreteCosHalfGap θ t := by
    rw [hdot_u t₀]; dsimp [discreteCosHalfGap]; rw [hnext_t]
    have hlt_0t : θ t₀ < θ t := hmono (Fin.lt_def.mpr (by change 0 < t.val; omega))
    have hlt_tN : θ t < θ tNext := hmono (Nat.lt_succ_self t.val)
    exact cos_lt_cos_of_mem_Ioo_symm (by linarith) (by linarith) (by linarith [h2pi tNext])
  have hdot_diff :
      dotN w - dotN (u t₀) = (α + β) * (discreteCosHalfGap θ t - dotN (u t₀)) := by
    have hwy : w = u t₀ + y := by dsimp [y]; ring
    have hcomb_dot :
        dotN y = α * (dotN (u t) - dotN (u t₀)) + β * (dotN (u tNext) - dotN (u t₀)) := by
      rw [hy_comb]
      simp only [dotN, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]; ring
    have hw_dot : dotN w = dotN (u t₀) + dotN y := by
      rw [hwy]; simp only [dotN, Complex.add_re, Complex.add_im]; ring
    rw [hw_dot, hcomb_dot, hdot_t, hdot_tNext]; ring
  have hsum_le : α + β ≤ 1 := by
    have hdot_w : dotN w ≤ discreteCosHalfGap θ t := by simpa [dotN] using hw t
    have hmul_le : (α + β) * (discreteCosHalfGap θ t - dotN (u t₀)) ≤
        1 * (discreteCosHalfGap θ t - dotN (u t₀)) := by linarith [hdot_diff, hdot_w]
    exact le_of_mul_le_mul_right hmul_le (sub_pos.mpr hdot_t0_lt)
  rcases (add_nonneg hα_nonneg hβ_nonneg).eq_or_lt with hsum0 | hsum_pos
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hw_eq : w = u t₀ := by
      have hy0 : y = 0 := by rw [hy_comb, hα0, hβ0, zero_smul, zero_smul, add_zero]
      dsimp [y] at hy0; exact sub_eq_zero.mp hy0
    exact hw_eq ▸ hu_mem t₀
  · let s : ℝ := α + β
    let p : ℂ := (α / s) • u t + (β / s) • u tNext
    have hp_mem : p ∈ convexHull ℝ (gSet (Set.range θ) 1) := by
      refine (convex_convexHull ℝ _).segment_subset (hu_mem t) (hu_mem tNext) ?_
      refine ⟨α / s, β / s, div_nonneg hα_nonneg hsum_pos.le,
        div_nonneg hβ_nonneg hsum_pos.le, ?_, rfl⟩
      dsimp [s]; field_simp [hsum_pos.ne']
    have hw_seg : w = (1 - s) • u t₀ + s • p := by
      have hwy : w = u t₀ + y := by dsimp [y]; ring
      rw [hwy, hy_comb]; dsimp [p, s]
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
      have hs_ne : (α : ℂ) + (β : ℂ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
      field_simp [hs_ne]; ring
    rw [hw_seg]
    exact (convex_convexHull ℝ _).segment_subset (hu_mem t₀) hp_mem
      ⟨1 - s, s, sub_nonneg.mpr hsum_le, hsum_pos.le, sub_add_cancel _ _, rfl⟩

/-- Exact polyhedral convex hull characterization for discrete phase sets of size `3 ≤ M`. -/
theorem convexHull_gSet_discrete {M : ℕ} (hM : 3 ≤ M) {θ : Fin M → ℝ}
    (h0 : 0 ≤ θ ⟨0, by omega⟩) (hmono : StrictMono θ) (h2pi : ∀ t, θ t < 2 * Real.pi)
    {r : ℝ} (hr : 0 ≤ r) :
    convexHull ℝ (gSet (Set.range θ) r) = gHullDiscreteDesc θ r := by
  apply Set.Subset.antisymm (convexHull_gSet_subset_gHullDiscreteDesc (by omega) h0 hmono h2pi hr)
  intro z hz
  rcases hr.eq_or_lt with rfl | hrpos
  · have hz0 := eq_zero_of_mem_gHullDiscreteDesc_zero hM h0 hmono h2pi hz
    subst hz0; exact subset_convexHull ℝ _ (by simp [gSet_zero])
  · let w : ℂ := r⁻¹ • z
    have hw_desc : w ∈ gHullDiscreteDesc θ 1 := by
      intro t; have hzt := hz t
      have hwre : w.re = r⁻¹ * z.re := by simp [w, Complex.real_smul]
      have hwim : w.im = r⁻¹ * z.im := by simp [w, Complex.real_smul]
      rw [hwre, hwim, mul_one]
      have hmul : r⁻¹ * (discreteCosMid θ t * z.re + discreteSinMid θ t * z.im) ≤
          r⁻¹ * (discreteCosHalfGap θ t * r) :=
        mul_le_mul_of_nonneg_left hzt (inv_nonneg.mpr hrpos.le)
      calc
        discreteCosMid θ t * (r⁻¹ * z.re) + discreteSinMid θ t * (r⁻¹ * z.im)
            = r⁻¹ * (discreteCosMid θ t * z.re + discreteSinMid θ t * z.im) := by ring
        _ ≤ r⁻¹ * (discreteCosHalfGap θ t * r) := hmul
        _ = discreteCosHalfGap θ t := by field_simp [hrpos.ne']
    have hw_hull := mem_convexHull_gSet_discrete_one hM h0 hmono h2pi hw_desc
    have hsmul_g : (r / 1) • gSet (Set.range θ) 1 = gSet (Set.range θ) r :=
      gSet_smul_eq zero_lt_one hrpos
    rw [div_one] at hsmul_g
    have hz_smul : z = r • w := by
      dsimp [w]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne',
        Complex.ofReal_one, one_mul]
    rw [hz_smul, ← hsmul_g, convexHull_smul]
    exact Set.smul_mem_smul_set hw_hull

/-- Polyhedral convex hull characterization for the uniform discrete phase set `uniformPhaseSet M`
when `3 ≤ M` and `0 ≤ r`. -/
theorem convexHull_gSet_uniformPhaseSet {M : ℕ} (hM : 3 ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    convexHull ℝ (gSet (uniformPhaseSet M) r) = gHullDiscreteDesc (uniformAngle M) r := by
  rw [uniformPhaseSet_eq_range]
  exact convexHull_gSet_discrete hM (uniformAngle_nonneg M ⟨0, by omega⟩)
    (strictMono_uniformAngle M) (uniformAngle_lt_two_pi (by omega)) hr

private theorem discrete_two_mem_segment {θ : Fin 2 → ℝ} (h0 : 0 ≤ θ ⟨0, by omega⟩)
    (hmono : StrictMono θ) (h2pi : ∀ t, θ t < 2 * Real.pi) {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z ∈ gHullDiscreteDesc θ r) (hnorm : ‖z‖ ≤ r) :
    z ∈ convexHull ℝ (gSet (Set.range θ) r) := by
  let t₀ : Fin 2 := ⟨0, by omega⟩; let t₁ : Fin 2 := ⟨1, by omega⟩
  let μ : ℝ := (θ t₀ + θ t₁) / 2; let δ : ℝ := (θ t₁ - θ t₀) / 2
  have hlt01 : θ t₀ < θ t₁ := hmono (by simp [t₀, t₁])
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδπ : δ < Real.pi := by dsimp [δ]; linarith [h2pi t₁]
  have h0eq : Real.cos μ * z.re + Real.sin μ * z.im ≤ Real.cos δ * r := by
    have hnext : discreteNextAngle θ t₀ = θ t₁ := by simp [discreteNextAngle, t₀, t₁]
    simpa [discreteCosMid, discreteSinMid, discreteCosHalfGap, hnext, μ, δ] using hz t₀
  have h1eq : -(Real.cos μ * z.re + Real.sin μ * z.im) ≤ -(Real.cos δ * r) := by
    have h := hz t₁
    have hnext : discreteNextAngle θ t₁ = θ t₀ + 2 * Real.pi := by simp [discreteNextAngle, t₀, t₁]
    have hc : discreteCosMid θ t₁ = -Real.cos μ := by
      unfold discreteCosMid
      rw [hnext, show (θ t₁ + (θ t₀ + 2 * Real.pi)) / 2 = μ + Real.pi by dsimp [μ]; ring,
        Real.cos_add_pi]
    have hs : discreteSinMid θ t₁ = -Real.sin μ := by
      unfold discreteSinMid
      rw [hnext, show (θ t₁ + (θ t₀ + 2 * Real.pi)) / 2 = μ + Real.pi by dsimp [μ]; ring,
        Real.sin_add_pi]
    have hg : discreteCosHalfGap θ t₁ = -Real.cos δ := by
      unfold discreteCosHalfGap
      rw [hnext, show (θ t₀ + 2 * Real.pi - θ t₁) / 2 = Real.pi - δ by dsimp [δ]; ring,
        Real.cos_pi_sub]
    rw [hc, hs, hg] at h; linarith
  have hre_eq : Real.cos μ * z.re + Real.sin μ * z.im = Real.cos δ * r :=
    le_antisymm h0eq (by linarith)
  let R : ℂ ≃ₗ[ℝ] ℂ := rotateLinEquiv (-μ); let w : ℂ := R z
  have hw_re : w.re = r * Real.cos δ := by dsimp [w, R]; rw [rotateLinEquiv_re, hre_eq]; ring
  have hw_norm : ‖w‖ ≤ r := by simpa [w, R, rotateLinEquiv_norm] using hnorm
  let h : ℝ := r * Real.sin δ
  have hh_pos : 0 < h := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)
  have hw_im_sq : w.im ^ 2 ≤ h ^ 2 := by
    have hnorm_sq : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
      have hw_ns : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
      have hsq := Complex.sq_norm w; rw [Complex.normSq_apply, ← sq, ← sq] at hsq; linarith
    have hid : w.re ^ 2 + h ^ 2 = r ^ 2 := by
      rw [hw_re]; dsimp [h]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq δ
    linarith
  have h_abs_im : |w.im| ≤ h := by
    rw [← Real.sqrt_sq hh_pos.le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw_im_sq
  let u₀ : ℂ := (r : ℂ) * Complex.exp ((θ t₀ : ℂ) * Complex.I)
  let u₁ : ℂ := (r : ℂ) * Complex.exp ((θ t₁ : ℂ) * Complex.I)
  have hu₀_mem : u₀ ∈ convexHull ℝ (gSet (Set.range θ) r) := by
    apply subset_convexHull ℝ; rw [gSet_eq_polar ⟨θ t₀, Set.mem_range_self _⟩ hr.le]
    exact ⟨θ t₀, Set.mem_range_self _, rfl⟩
  have hu₁_mem : u₁ ∈ convexHull ℝ (gSet (Set.range θ) r) := by
    apply subset_convexHull ℝ; rw [gSet_eq_polar ⟨θ t₁, Set.mem_range_self _⟩ hr.le]
    exact ⟨θ t₁, Set.mem_range_self _, rfl⟩
  have hRu₀ : R u₀ = ((r * Real.cos δ : ℝ) : ℂ) - (h : ℂ) * Complex.I := by
    have hpol := rotateLinEquiv_polar (-μ) r (θ t₀)
    have harg : θ t₀ + -μ = -δ := by dsimp [μ, δ]; ring
    rw [harg] at hpol; change R u₀ = _ at hpol; rw [hpol]; apply Complex.ext
    · rw [real_mul_exp_re, Real.cos_neg]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    · rw [real_mul_exp_im, Real.sin_neg, mul_neg]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, h]; ring
  have hRu₁ : R u₁ = ((r * Real.cos δ : ℝ) : ℂ) + (h : ℂ) * Complex.I := by
    have hpol := rotateLinEquiv_polar (-μ) r (θ t₁)
    have harg : θ t₁ + -μ = δ := by dsimp [μ, δ]; ring
    rw [harg] at hpol; change R u₁ = _ at hpol; rw [hpol]; apply Complex.ext
    · rw [real_mul_exp_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    · rw [real_mul_exp_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, h]; ring
  have hw_seg := mem_segment_vertical hh_pos.le hw_re h_abs_im
  rw [← hRu₀, ← hRu₁] at hw_seg
  obtain ⟨a, b, ha0, hb0, hab, hseg⟩ := hw_seg
  have hz_seg : z = a • u₀ + b • u₁ := by
    apply R.injective
    rw [map_add, map_smul, map_smul]
    exact hseg.symm
  rw [hz_seg]
  exact (convex_convexHull ℝ _).segment_subset hu₀_mem hu₁_mem ⟨a, b, ha0, hb0, hab, rfl⟩

/-- Convex hull characterization for discrete phase sets of size `2 ≤ M`, intersecting the
polyhedral description with the closed disk `{z : ℂ | ‖z‖ ≤ r}`. -/
theorem convexHull_gSet_discrete_inter_ball {M : ℕ} (hM : 2 ≤ M) {θ : Fin M → ℝ}
    (h0 : 0 ≤ θ ⟨0, by omega⟩) (hmono : StrictMono θ) (h2pi : ∀ t, θ t < 2 * Real.pi)
    {r : ℝ} (hr : 0 ≤ r) :
    convexHull ℝ (gSet (Set.range θ) r) = gHullDiscreteDesc θ r ∩ {z : ℂ | ‖z‖ ≤ r} := by
  apply Set.Subset.antisymm
  · refine Set.subset_inter (convexHull_gSet_subset_gHullDiscreteDesc hM h0 hmono h2pi hr) ?_
    intro z hz
    have hball := convexHull_gSet_subset_closedBall hr hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hball
  · rcases Nat.eq_or_lt_of_le hM with rfl | hM3
    · rintro z ⟨hz_desc, hz_norm⟩
      rcases hr.eq_or_lt with rfl | hrpos
      · have hz0 : z = 0 := norm_le_zero_iff.mp hz_norm
        subst hz0
        exact subset_convexHull ℝ _ (by simp [gSet_zero])
      · exact discrete_two_mem_segment h0 hmono h2pi hrpos hz_desc hz_norm
    · rintro z ⟨hz_desc, _⟩
      rw [convexHull_gSet_discrete hM3 h0 hmono h2pi hr]
      exact hz_desc

/-- For `3 ≤ M` and `0 ≤ r`, zero lies in the convex hull of `gSet (uniformPhaseSet M) r`. -/
theorem zero_mem_convexHull_gSet_uniformPhaseSet {M : ℕ} (hM : 3 ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    (0 : ℂ) ∈ convexHull ℝ (gSet (uniformPhaseSet M) r) := by
  rw [convexHull_gSet_uniformPhaseSet hM hr]
  intro t
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
  have hgap : (discreteNextAngle (uniformAngle M) t - uniformAngle M t) / 2 = Real.pi / M := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [discreteNextAngle_def, uniformAngle_def]
    split_ifs with ht
    · push_cast
      field_simp
      ring
    · have ht_lt : t.val < M := t.isLt
      have ht_eq : t.val + 1 = M := by omega
      have hcast : (t.val : ℝ) = (M : ℝ) - 1 := by
        have h1 : (t.val + 1 : ℝ) = (M : ℝ) := by exact_mod_cast ht_eq
        linarith
      rw [hcast]
      simp only [CharP.cast_eq_zero, zero_div, zero_mul, zero_add]
      field_simp
      ring
  have hcos : 0 ≤ discreteCosHalfGap (uniformAngle M) t := by
    unfold discreteCosHalfGap
    rw [hgap]
    have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hle : Real.pi / (M : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have h0 : 0 ≤ Real.pi / (M : ℝ) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
  exact mul_nonneg hcos hr

/-- Counterexample showing that at `M = 2` on `θ = ![0, Real.pi]` and `r = 1`, all standing
hypotheses hold while the unbounded real-axis halfspace intersection
`gHullDiscreteDesc ![0, Real.pi] 1` strictly contains the true convex hull `[-1, 1]`. -/
theorem gHullDiscreteDesc_two_counterexample :
    0 ≤ (![0, Real.pi] : Fin 2 → ℝ) ⟨0, by omega⟩ ∧
      StrictMono (![0, Real.pi] : Fin 2 → ℝ) ∧
      (∀ t : Fin 2, (![0, Real.pi] : Fin 2 → ℝ) t < 2 * Real.pi) ∧
      (0 : ℝ) < 1 ∧
      (2 : ℂ) ∈ gHullDiscreteDesc ![0, Real.pi] 1 ∧
      (2 : ℂ) ∉ convexHull ℝ (gSet (Set.range ![0, Real.pi]) 1) ∧
      convexHull ℝ (gSet (Set.range ![0, Real.pi]) 1) ≠ gHullDiscreteDesc ![0, Real.pi] 1 := by
  have h0 : 0 ≤ (![0, Real.pi] : Fin 2 → ℝ) ⟨0, by omega⟩ := by simp
  have hmono : StrictMono (![0, Real.pi] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Real.pi_pos]
  have h2pi : ∀ t : Fin 2, (![0, Real.pi] : Fin 2 → ℝ) t < 2 * Real.pi := by
    intro t
    fin_cases t <;> simp <;> linarith [Real.pi_pos]
  have hmem : (2 : ℂ) ∈ gHullDiscreteDesc ![0, Real.pi] 1 := by
    intro t
    fin_cases t
    · have hnext : discreteNextAngle ![0, Real.pi] 0 = Real.pi := by simp [discreteNextAngle]
      simp [discreteCosMid, discreteSinMid, discreteCosHalfGap, hnext]
    · have hnext : discreteNextAngle ![0, Real.pi] 1 = 0 + 2 * Real.pi := by
        simp [discreteNextAngle]
      have harg1 : (![0, Real.pi] 1 + (0 + 2 * Real.pi)) / 2 = Real.pi / 2 + Real.pi := by
        simp; ring
      have harg2 : (0 + 2 * Real.pi - ![0, Real.pi] 1) / 2 = Real.pi / 2 := by
        simp; ring
      have hc : discreteCosMid ![0, Real.pi] 1 = 0 := by
        unfold discreteCosMid
        rw [hnext, harg1, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      have hs : discreteSinMid ![0, Real.pi] 1 = -1 := by
        unfold discreteSinMid
        rw [hnext, harg1, Real.sin_add_pi, Real.sin_pi_div_two]
      have hg : discreteCosHalfGap ![0, Real.pi] 1 = 0 := by
        unfold discreteCosHalfGap
        rw [hnext, harg2, Real.cos_pi_div_two]
      change discreteCosMid ![0, Real.pi] 1 * (2 : ℂ).re +
          discreteSinMid ![0, Real.pi] 1 * (2 : ℂ).im ≤
        discreteCosHalfGap ![0, Real.pi] 1 * 1
      rw [hc, hs, hg]
      simp
  have hnot : (2 : ℂ) ∉ convexHull ℝ (gSet (Set.range ![0, Real.pi]) 1) := by
    intro h2
    have hball := convexHull_gSet_subset_closedBall zero_le_one h2
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_two] at hball
    linarith
  exact ⟨h0, hmono, h2pi, zero_lt_one, hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- Non-degenerate joint-hypothesis witness on `uniformPhaseSet 6` at `r = 1` illustrating the
regular hexagonal discrete constellation: `0` lies in the convex hull, `1 / 2 + (√3 / 2) * I`
lies in `gSet (uniformPhaseSet 6) 1`, and `0` does not lie in `gSet (uniformPhaseSet 6) 1`. -/
theorem gHullDiscreteDesc_hexagon_witness :
    (0 : ℂ) ∈ convexHull ℝ (gSet (uniformPhaseSet 6) 1) ∧
      ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∈
        gSet (uniformPhaseSet 6) 1 ∧
      (0 : ℂ) ∉ gSet (uniformPhaseSet 6) 1 := by
  have h0_hull : (0 : ℂ) ∈ convexHull ℝ (gSet (uniformPhaseSet 6) 1) :=
    zero_mem_convexHull_gSet_uniformPhaseSet (by decide) zero_le_one
  have hv_mem :
      ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∈
        gSet (uniformPhaseSet 6) 1 := by
    rw [gSet_eq_polar (uniformPhaseSet_nonempty (by decide)) zero_le_one]
    refine ⟨Real.pi / 3, ?_, ?_⟩
    · rw [uniformPhaseSet_def]
      exact ⟨1, by decide, by push_cast; ring⟩
    · apply Complex.ext
      · rw [real_mul_exp_re, Real.cos_pi_div_three]
        simp
      · rw [real_mul_exp_im, Real.sin_pi_div_three]
        simp
  have h0_not : (0 : ℂ) ∉ gSet (uniformPhaseSet 6) 1 := by
    rw [mem_gSet_of_pos zero_lt_one]
    norm_num
  exact ⟨h0_hull, hv_mem, h0_not⟩

end DiscreteHull

end Papers.arxiv_2305_09934

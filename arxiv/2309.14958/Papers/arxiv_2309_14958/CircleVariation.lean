module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2309_14958.CircleConst

/-!
# Variational Setup for the Unit-Circle Chord Inequality

This module formalizes the compact domain $\mathcal{X}$, rotational/order normalization,
weight-deletion and point-merging reductions, and first-order weight and angular optimality
conditions in Section 6 (`\label{clem2sec}`, Steps 1–3) of Mostafa Einollahzadeh, *Minimum trace
norm of real symmetric and Hermitian matrices with zero diagonal* (`arXiv:2309.14958v1`).

## Main declarations

- `chordSum`, `chordSum_def`: the weighted chord-length objective
  $F(\mathbf{d}, \boldsymbol{\omega}) = \sum_{i,j} d_i d_j |\omega_i - \omega_j|$.
- `chordConfigSet`, `mem_chordConfigSet_iff`, `isCompact_chordConfigSet`: the compact
  configuration space $\mathcal{X} = \{(\mathbf{d}, \boldsymbol{\omega}) : d_i \ge 0,\;
  \sum_i d_i = 1,\; |\omega_i| = 1\}$.
- `exists_normalized_maximizer`: rotational and angular sorting normalization of a maximizer.
- `chordSum_delete_zero`, `chordSum_merge_equal`: dimension-reduction lemmas eliminating zero
  weights and coincident unit-circle points.
- `chordSum_rowSum_eq_of_isMaxOn`, `skewSign`, `skewSign_def`, `skewSign_apply`,
  `skewSign_succ_sub_castSucc`, `norm_exp_eq_two_skewSign_sin`, `chordSum_cos_eq_zero_of_isMaxOn`:
  first-order weight and angle variation conditions and skew-sign matrix entries.

## Source correspondence

Formalizes Section 6 (`\label{clem2sec}`, Steps 1–3 up to equation `\label{second}`) of
`arXiv:2309.14958v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Complex Filter Set

/-! ### Weighted Chord Objective and Compact Configuration Domain -/

/-- Weighted pairwise chord-length sum
$F(\mathbf{d}, \boldsymbol{\omega}) = \sum_{i,j} d_i d_j \|\omega_i - \omega_j\|$. -/
noncomputable def chordSum {n : ℕ} (d : Fin n → ℝ) (ω : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, d i * d j * ‖ω i - ω j‖

/-- Definitional expansion of `chordSum`. -/
theorem chordSum_def {n : ℕ} (d : Fin n → ℝ) (ω : Fin n → ℂ) :
    chordSum d ω = ∑ i : Fin n, ∑ j : Fin n, d i * d j * ‖ω i - ω j‖ := (rfl)

/-- The compact configuration space $\mathcal{X}$ of nonnegative normalized weight vectors `d`
and unit-circle tuples `ω`. -/
def chordConfigSet (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℂ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∑ i, p.1 i = 1) ∧ (∀ i, ‖p.2 i‖ = 1)}

/-- Membership criterion for `chordConfigSet`. -/
@[simp, grind =]
theorem mem_chordConfigSet_iff {n : ℕ} {p : (Fin n → ℝ) × (Fin n → ℂ)} :
    p ∈ chordConfigSet n ↔ (∀ i, 0 ≤ p.1 i) ∧ (∑ i, p.1 i = 1) ∧ (∀ i, ‖p.2 i‖ = 1) := Iff.rfl

/-- Compactness of `chordConfigSet n`. -/
theorem isCompact_chordConfigSet (n : ℕ) : IsCompact (chordConfigSet n) := by
  let S₁ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  let S₂ : Set (Fin n → ℂ) := Set.pi Set.univ fun _ ↦ Metric.sphere (0 : ℂ) 1
  have hS₁ : IsCompact S₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS₂ : IsCompact S₂ := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  have hclosed : IsClosed {p : (Fin n → ℝ) × (Fin n → ℂ) | ∑ i, p.1 i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have heq : chordConfigSet n = (S₁ ×ˢ S₂) ∩ {p | ∑ i, p.1 i = 1} := by
    ext ⟨d, ω⟩
    simp only [chordConfigSet, S₁, S₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ_pi, Set.mem_Icc, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨hd, hsum, hω⟩
      refine ⟨⟨fun i ↦ ⟨hd i, ?_⟩, hω⟩, hsum⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    · rintro ⟨⟨hd, hω⟩, hsum⟩
      exact ⟨fun i ↦ (hd i).1, hsum, hω⟩
  rw [heq]
  exact (hS₁.prod hS₂).inter_right hclosed

/-! ### Normalization and Dimension-Reduction Lemmas -/

private noncomputable def unitHalfAngle (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg / 2 else (z.arg + 2 * Real.pi) / 2

private lemma unitHalfAngle_one : unitHalfAngle 1 = 0 := by
  simp [unitHalfAngle]

private lemma unitHalfAngle_nonneg (z : ℂ) : 0 ≤ unitHalfAngle z := by
  rw [unitHalfAngle]
  split_ifs with h
  · positivity
  · have hgt := neg_pi_lt_arg z
    linarith [Real.pi_pos]

private lemma unitHalfAngle_lt_pi (z : ℂ) : unitHalfAngle z < Real.pi := by
  rw [unitHalfAngle]
  split_ifs with h
  · have hle := arg_le_pi z
    linarith [Real.pi_pos]
  · linarith

private lemma exp_two_mul_unitHalfAngle {z : ℂ} (hz : ‖z‖ = 1) :
    exp ((2 * unitHalfAngle z : ℝ) * I) = z := by
  have harg : exp (z.arg * I) = z := by
    simpa [hz] using norm_mul_exp_arg_mul_I z
  rw [unitHalfAngle]
  split_ifs with h
  · have h2 : 2 * (z.arg / 2) = z.arg := by ring
    simpa [h2] using harg
  · have h2 : 2 * ((z.arg + 2 * Real.pi) / 2) = z.arg + 2 * Real.pi := by ring
    rw [h2]
    simpa using (exp_mul_I_periodic z.arg).trans harg

private lemma chordSum_perm {n : ℕ} (d : Fin n → ℝ) (ω : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    chordSum (d ∘ σ) (ω ∘ σ) = chordSum d ω := by
  dsimp [chordSum]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  exact Fintype.sum_equiv σ _ _ fun j ↦ rfl

private lemma chordSum_rotate {n : ℕ} (d : Fin n → ℝ) (ω : Fin n → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    chordSum d (fun k ↦ u * ω k) = chordSum d ω := by
  dsimp [chordSum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, norm_mul, hu, one_mul]

/-- Rotational and sorting normalization of a maximizer on `chordConfigSet (m + 1)`. -/
theorem exists_normalized_maximizer {m : ℕ}
    (p₀ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ))
    (hp₀ : p₀ ∈ chordConfigSet (m + 1))
    (hmax₀ : IsMaxOn (fun p ↦ chordSum p.1 p.2) (chordConfigSet (m + 1)) p₀) :
    ∃ (d : Fin (m + 1) → ℝ) (ω : Fin (m + 1) → ℂ) (θ : Fin (m + 1) → ℝ),
      (d, ω) ∈ chordConfigSet (m + 1) ∧
      IsMaxOn (fun p ↦ chordSum p.1 p.2) (chordConfigSet (m + 1)) (d, ω) ∧
      chordSum d ω = chordSum p₀.1 p₀.2 ∧
      (∀ k, ω k = exp ((2 * θ k : ℝ) * I)) ∧
      θ 0 = 0 ∧ Monotone θ ∧ (∀ k, 0 ≤ θ k ∧ θ k < Real.pi) := by
  rcases p₀ with ⟨d₀, ω₀⟩
  rcases hp₀ with ⟨hd₀, hsum₀, hω₀⟩
  dsimp only at hd₀ hsum₀ hω₀
  let u : ℂ := starRingEnd ℂ (ω₀ 0)
  have hu : ‖u‖ = 1 := by simp [u, hω₀ 0]
  let ω₁ : Fin (m + 1) → ℂ := fun k ↦ u * ω₀ k
  have hω₁ : ∀ k, ‖ω₁ k‖ = 1 := fun k ↦ by rw [norm_mul, hu, hω₀ k, one_mul]
  have hω₁_zero : ω₁ 0 = 1 := by
    dsimp [ω₁, u]
    rw [mul_comm, mul_conj', hω₀ 0]
    norm_num
  let θ₁ : Fin (m + 1) → ℝ := fun k ↦ unitHalfAngle (ω₁ k)
  have hθ₁_zero : θ₁ 0 = 0 := by simp [θ₁, hω₁_zero, unitHalfAngle_one]
  let σ : Equiv.Perm (Fin (m + 1)) := Tuple.sort θ₁
  let d : Fin (m + 1) → ℝ := d₀ ∘ σ
  let ω : Fin (m + 1) → ℂ := ω₁ ∘ σ
  let θ : Fin (m + 1) → ℝ := θ₁ ∘ σ
  have hmono : Monotone θ := Tuple.monotone_sort θ₁
  have hθ_bounds : ∀ k, 0 ≤ θ k ∧ θ k < Real.pi := fun k ↦
    ⟨unitHalfAngle_nonneg _, unitHalfAngle_lt_pi _⟩
  have hθ_zero : θ 0 = 0 := by
    refine le_antisymm ?_ (hθ_bounds 0).1
    calc θ 0 ≤ θ (σ.symm 0) := hmono (Fin.zero_le _)
      _ = θ₁ 0 := by simp [θ]
      _ = 0 := hθ₁_zero
  have hmem : (d, ω) ∈ chordConfigSet (m + 1) := by
    refine ⟨fun i ↦ hd₀ (σ i), ?_, fun i ↦ hω₁ (σ i)⟩
    simpa [d] using (Equiv.sum_comp σ d₀).trans hsum₀
  have hval : chordSum d ω = chordSum d₀ ω₀ := by
    calc chordSum d ω = chordSum d₀ ω₁ := chordSum_perm d₀ ω₁ σ
      _ = chordSum d₀ ω₀ := chordSum_rotate d₀ ω₀ hu
  have hmax : IsMaxOn (fun p ↦ chordSum p.1 p.2) (chordConfigSet (m + 1)) (d, ω) := by
    intro q hq
    simpa [hval] using hmax₀ hq
  refine ⟨d, ω, θ, hmem, hmax, hval, ?_, hθ_zero, hmono, hθ_bounds⟩
  intro k
  exact (exp_two_mul_unitHalfAngle (hω₁ (σ k))).symm

/-- Deleting a zero-weight coordinate contracts `(d, ω)` from `Fin (m + 1)` to `Fin m` while
preserving membership in `chordConfigSet` and the value of `chordSum`. -/
theorem chordSum_delete_zero {m : ℕ}
    {d : Fin (m + 1) → ℝ} {ω : Fin (m + 1) → ℂ}
    (hp : (d, ω) ∈ chordConfigSet (m + 1)) {k : Fin (m + 1)} (hdk : d k = 0) :
    (d ∘ k.succAbove, ω ∘ k.succAbove) ∈ chordConfigSet m ∧
      chordSum (d ∘ k.succAbove) (ω ∘ k.succAbove) = chordSum d ω := by
  rcases hp with ⟨hd, hsum, hω⟩
  dsimp only at hd hsum hω
  refine ⟨⟨fun i ↦ hd (k.succAbove i), ?_, fun i ↦ hω (k.succAbove i)⟩, ?_⟩
  · dsimp only [Function.comp_apply]
    have hsplit := Fin.sum_univ_succAbove d k
    linarith
  · dsimp [chordSum]
    rw [Fin.sum_univ_succAbove _ k]
    have hzero_row : (∑ j : Fin (m + 1), d k * d j * ‖ω k - ω j‖) = 0 := by
      simp [hdk]
    rw [hzero_row, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ k]
    simp [hdk]

/-- Merging two equal unit-circle points preserves `chordConfigSet` and `chordSum` while creating a
zero weight coordinate. -/
theorem chordSum_merge_equal {m : ℕ}
    {d : Fin (m + 1) → ℝ} {ω : Fin (m + 1) → ℂ}
    (hp : (d, ω) ∈ chordConfigSet (m + 1)) {k₁ k₂ : Fin (m + 1)}
    (hne : k₁ ≠ k₂) (hω_eq : ω k₁ = ω k₂) :
    ∃ d' : Fin (m + 1) → ℝ,
      (d', ω) ∈ chordConfigSet (m + 1) ∧ d' k₂ = 0 ∧ chordSum d' ω = chordSum d ω := by
  rcases hp with ⟨hd, hsum, hω⟩
  dsimp only at hd hsum hω
  let d' : Fin (m + 1) → ℝ := fun i ↦
    if i = k₁ then d k₁ + d k₂ else if i = k₂ then 0 else d i
  have hlin : ∀ g : ℂ → ℝ, (∑ i : Fin (m + 1), d' i * g (ω i)) = ∑ i, d i * g (ω i) := by
    intro g
    have hsub : (∑ i : Fin (m + 1), (d' i * g (ω i) - d i * g (ω i))) = 0 := by
      have hfilter : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          i ∉ ({k₁, k₂} : Finset (Fin (m + 1))) → d' i * g (ω i) - d i * g (ω i) = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [d', hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) hfilter, Finset.sum_pair hne]
      simp [d', hne.symm, hω_eq]
      ring
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsub
    exact hsub
  refine ⟨d', ⟨?_, ?_, hω⟩, by simp [d', hne.symm], ?_⟩
  · intro i
    dsimp [d']
    split_ifs <;> linarith [hd k₁, hd k₂, hd i]
  · have h1 := hlin fun _ ↦ (1 : ℝ)
    simp only [mul_one] at h1
    exact h1.trans hsum
  · dsimp [chordSum]
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), d' i * d' j * ‖ω i - ω j‖) =
          d' i * ∑ j : Fin (m + 1), d j * ‖ω i - ω j‖ := by
      intro i
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      exact hlin fun z ↦ ‖ω i - z‖
    simp_rw [hinner]
    calc (∑ i : Fin (m + 1), d' i * ∑ j : Fin (m + 1), d j * ‖ω i - ω j‖)
        = ∑ i : Fin (m + 1), d i * ∑ j : Fin (m + 1), d j * ‖ω i - ω j‖ :=
          hlin fun z ↦ ∑ j : Fin (m + 1), d j * ‖z - ω j‖
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d i * d j * ‖ω i - ω j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### First-Order Weight and Angular Optimality Conditions -/

/-- First-order variation in weights: at an interior-weight maximizer, all rows of the chord
distance matrix weighted by `d` have equal row sums. -/
theorem chordSum_rowSum_eq_of_isMaxOn {n : ℕ}
    {d : Fin n → ℝ} {ω : Fin n → ℂ}
    (hp : (d, ω) ∈ chordConfigSet n)
    (hmax : IsMaxOn (fun p ↦ chordSum p.1 p.2) (chordConfigSet n) (d, ω))
    (hd_pos : ∀ k, 0 < d k) (i j : Fin n) :
    (∑ k : Fin n, d k * ‖ω i - ω k‖) = ∑ k : Fin n, d k * ‖ω j - ω k‖ := by
  by_cases hij : i = j
  · subst hij; rfl
  let δ : Fin n → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hsum_δ : (∑ k : Fin n, δ k) = 0 := by simp [δ]
  let ε : ℝ := min (d i) (d j)
  have hε : 0 < ε := lt_min (hd_pos i) (hd_pos j)
  let dt : ℝ → Fin n → ℝ := fun t k ↦ d k + t * δ k
  have hmem : ∀ t ∈ Set.Icc (-ε) ε, (dt t, ω) ∈ chordConfigSet n := by
    intro t ht
    rcases hp with ⟨hd, hsum, hω⟩
    refine ⟨?_, ?_, hω⟩
    · intro k
      dsimp [dt, δ]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, hij, sub_zero, mul_one]
        have : -d k ≤ -ε := neg_le_neg (min_le_left _ _)
        linarith [ht.1]
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ↓reduceIte, zero_sub, mul_neg, mul_one]
          have : ε ≤ d k := min_le_right _ _
          linarith [ht.2]
        · simp [hki, hkj, hd k]
    · simp only [dt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ, mul_zero, add_zero, hsum]
  set Δ : ℝ := (∑ k : Fin n, d k * ‖ω i - ω k‖) - ∑ k : Fin n, d k * ‖ω j - ω k‖
  have hexpand : ∀ t : ℝ,
      chordSum (dt t) ω = chordSum d ω + (2 * Δ) * t + chordSum δ ω * t ^ 2 := by
    intro t
    have hquad : chordSum (dt t) ω =
        chordSum d ω +
          t * ((∑ k : Fin n, ∑ l : Fin n, δ k * d l * ‖ω k - ω l‖) +
            ∑ k : Fin n, ∑ l : Fin n, d k * δ l * ‖ω k - ω l‖) +
          chordSum δ ω * t ^ 2 := by
      dsimp [chordSum, dt]
      simp_rw [show ∀ (k l : Fin n),
          (d k + t * δ k) * (d l + t * δ l) * ‖ω k - ω l‖ =
            d k * d l * ‖ω k - ω l‖ +
              (t * (δ k * d l * ‖ω k - ω l‖) + t * (d k * δ l * ‖ω k - ω l‖)) +
              (δ k * δ l * ‖ω k - ω l‖) * t ^ 2 from fun _ _ ↦ by ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have h1 : (∑ k : Fin n, ∑ l : Fin n, δ k * d l * ‖ω k - ω l‖) = Δ := by
      dsimp [δ, Δ]
      simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
      congr 1 <;> simp [Finset.sum_ite_eq']
    have h2 : (∑ k : Fin n, ∑ l : Fin n, d k * δ l * ‖ω k - ω l‖) = Δ := by
      rw [Finset.sum_comm]
      have hsymm : ∀ l k : Fin n, d k * δ l * ‖ω k - ω l‖ = δ l * d k * ‖ω l - ω k‖ := by
        intro l k; rw [norm_sub_rev]; ring
      simp_rw [hsymm]
      exact h1
    rw [hquad, h1, h2]
    ring
  have hloc : IsLocalMax (fun t : ℝ ↦ chordSum (dt t) ω) 0 := by
    refine Filter.eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hε) hε) fun t ht ↦ ?_
    have hdt0 : dt 0 = d := by ext k; simp [dt]
    simpa [hdt0] using hmax (hmem t ht)
  have hderiv : HasDerivAt (fun t : ℝ ↦ chordSum (dt t) ω) (2 * Δ) 0 := by
    have hfun : (fun t : ℝ ↦ chordSum (dt t) ω) =
        fun t ↦ (chordSum d ω + (2 * Δ) * t) + chordSum δ ω * (t * t) := by
      ext t; rw [hexpand]; ring
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ ↦ chordSum d ω + (2 * Δ) * t) (0 + (2 * Δ) * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (chordSum d ω)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Δ))
    have hd2 : HasDerivAt (fun t : ℝ ↦ chordSum δ ω * (t * t))
        (chordSum δ ω * (1 * (0 : ℝ) + (0 : ℝ) * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).const_mul (chordSum δ ω)
    exact (hd1.fun_add hd2).congr_deriv (by ring)
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  dsimp [Δ] at hzero
  linarith

/-- Skew-sign entries `e_{ij}` equal `1` below the diagonal (`j < i`), `-1` above the diagonal
(`i < j`), and `0` on the diagonal. -/
def skewSign {n : ℕ} (i j : Fin n) : ℝ :=
  if j < i then 1 else if i < j then -1 else 0

/-- Definitional expansion of `skewSign`. -/
theorem skewSign_def {n : ℕ} (i j : Fin n) :
    skewSign i j = if j < i then 1 else if i < j then -1 else 0 := (rfl)

@[simp, grind =]
theorem skewSign_apply {n : ℕ} (i j : Fin n) :
    skewSign i j = if j < i then 1 else if i < j then -1 else 0 := (rfl)

private lemma skewSign_swap {n : ℕ} (i j : Fin n) : skewSign j i = -skewSign i j := by
  dsimp [skewSign]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

/-- Row-difference identity between adjacent rows `k + 1` and `k` of `skewSign`. -/
theorem skewSign_succ_sub_castSucc {m : ℕ} (k : Fin m) (j : Fin (m + 1)) :
    skewSign k.succ j - skewSign k.castSucc j =
      (if j = k.castSucc then 1 else 0) + (if j = k.succ then 1 else 0) := by
  dsimp [skewSign]
  rcases lt_trichotomy j k.castSucc with hlt | rfl | hgt
  · have hlt2 : j < k.succ := lt_trans hlt k.castSucc_lt_succ
    simp [hlt, hlt2, hlt.ne, hlt2.ne]
  · simp [k.castSucc_lt_succ, k.castSucc_lt_succ.ne]
  · have hle : k.succ ≤ j := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt)
    rcases eq_or_lt_of_le hle with hj_eq | hgt2
    · rw [← hj_eq]
      simp [k.castSucc_lt_succ, not_lt_of_gt k.castSucc_lt_succ, k.castSucc_lt_succ.ne']
    · have hgt1 : k.castSucc < j := lt_trans k.castSucc_lt_succ hgt2
      simp [hgt1, hgt2, not_lt_of_gt hgt1, not_lt_of_gt hgt2, hgt1.ne', hgt2.ne']

/-- Chord-length identity `‖exp (2 * σ a * I) - exp (2 * σ b * I)‖ = 2 * e_{ab} * sin (σ a - σ b)`
for ordered angles with pairwise differences in `[0, π]`. -/
theorem norm_exp_eq_two_skewSign_sin {n : ℕ} {σ : Fin n → ℝ}
    (hord : ∀ a b : Fin n, a < b → 0 ≤ σ b - σ a ∧ σ b - σ a ≤ Real.pi) (a b : Fin n) :
    ‖exp ((2 * σ a : ℝ) * I) - exp ((2 * σ b : ℝ) * I)‖ =
      2 * skewSign a b * Real.sin (σ a - σ b) := by
  dsimp [skewSign]
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨h0, hpi⟩ := hord a b hab
    rw [norm_exp_two_mul_I_sub (σ a) (σ b) h0 hpi]
    simp only [not_lt_of_gt hab, ↓reduceIte, hab]
    have hneg : σ a - σ b = -(σ b - σ a) := by ring
    rw [hneg, Real.sin_neg]
    ring
  · simp
  · obtain ⟨h0, hpi⟩ := hord b a hba
    rw [norm_sub_rev, norm_exp_two_mul_I_sub (σ b) (σ a) h0 hpi]
    simp [hba]

/-- First-order variation in angles: differentiating with respect to `θ_i` gives the cosine
balance equation at an ordered interior-weight maximizer. -/
theorem chordSum_cos_eq_zero_of_isMaxOn {n : ℕ}
    {d : Fin n → ℝ} {ω : Fin n → ℂ} {θ : Fin n → ℝ}
    (hp : (d, ω) ∈ chordConfigSet n)
    (hmax : IsMaxOn (fun p ↦ chordSum p.1 p.2) (chordConfigSet n) (d, ω))
    (hd_pos : ∀ k, 0 < d k)
    (hω_eq : ∀ k, ω k = exp ((2 * θ k : ℝ) * I))
    (hstrict : StrictMono θ) (hθ_bounds : ∀ k, 0 ≤ θ k ∧ θ k < Real.pi)
    (i : Fin n) :
    (∑ j : Fin n, skewSign i j * d j * Real.cos (θ i - θ j)) = 0 := by
  let δ : Fin n → ℝ := fun k ↦ if k = i then 1 else 0
  let σt : ℝ → Fin n → ℝ := fun t k ↦ θ k + δ k * t
  let ωt : ℝ → Fin n → ℂ := fun t k ↦ exp ((2 * σt t k : ℝ) * I)
  have hωt0 : ωt 0 = ω := by
    ext k; simp [ωt, σt, hω_eq k]
  have hmem : ∀ t : ℝ, (d, ωt t) ∈ chordConfigSet n := by
    intro t
    exact ⟨hp.1, hp.2.1, fun k ↦ norm_exp_ofReal_mul_I _⟩
  have hev_ord : ∀ᶠ t : ℝ in nhds 0,
      ∀ a b : Fin n, a < b → 0 ≤ σt t b - σt t a ∧ σt t b - σt t a ≤ Real.pi := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    by_cases hab : a < b
    · have hgap0 : θ b - θ a ∈ Set.Ioo 0 Real.pi := by
        refine ⟨sub_pos.mpr (hstrict hab), ?_⟩
        linarith [(hθ_bounds a).1, (hθ_bounds b).2]
      have hcont : ContinuousAt (fun t : ℝ ↦ σt t b - σt t a) 0 := by
        dsimp [σt]; fun_prop
      have h0_eq : σt 0 b - σt 0 a = θ b - θ a := by simp [σt]
      have htend : Filter.Tendsto (fun t : ℝ ↦ σt t b - σt t a) (nhds 0) (nhds (θ b - θ a)) := by
        simpa [ContinuousAt, h0_eq] using hcont
      have hev := htend.eventually (Ioo_mem_nhds hgap0.1 hgap0.2)
      filter_upwards [hev] with t ht _
      exact ⟨ht.1.le, ht.2.le⟩
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hab
  let G : ℝ → ℝ := fun t ↦
    ∑ a : Fin n, ∑ b : Fin n, d a * d b * (2 * skewSign a b * Real.sin (σt t a - σt t b))
  have hG_eq : G =ᶠ[nhds 0] fun t ↦ chordSum d (ωt t) := by
    filter_upwards [hev_ord] with t ht
    dsimp [G, chordSum, ωt]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [norm_exp_eq_two_skewSign_sin ht a b]
  have hloc : IsLocalMax G 0 := by
    have hloc_ω : IsLocalMax (fun t : ℝ ↦ chordSum d (ωt t)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa [hωt0] using hmax (hmem t)
    exact hloc_ω.congr hG_eq.symm
  have hderiv : HasDerivAt G
      (∑ a : Fin n, ∑ b : Fin n,
        d a * d b * (2 * skewSign a b * (Real.cos (θ a - θ b) * (δ a - δ b)))) 0 := by
    refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ σt t a - σt t b) (δ a - δ b) 0 := by
      have hfun : (fun t : ℝ ↦ σt t a - σt t b) = fun t ↦ (θ a - θ b) + (δ a - δ b) * t := by
        ext t; dsimp [σt]; ring
      rw [hfun]
      exact ((hasDerivAt_const (0 : ℝ) (θ a - θ b)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (δ a - δ b))).congr_deriv (by ring)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (σt t a - σt t b))
        (Real.cos (θ a - θ b) * (δ a - δ b)) 0 := by
      have h0 : σt 0 a - σt 0 b = θ a - θ b := by simp [σt]
      have hsin0 := hlin.sin
      rwa [h0] at hsin0
    exact (hsin.const_mul (2 * skewSign a b)).const_mul (d a * d b)
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  set S : ℝ := ∑ j : Fin n, skewSign i j * d j * Real.cos (θ i - θ j)
  have hsimp :
      (∑ a : Fin n, ∑ b : Fin n,
        d a * d b * (2 * skewSign a b * (Real.cos (θ a - θ b) * (δ a - δ b)))) =
      4 * d i * S := by
    simp_rw [show ∀ a b : Fin n,
        d a * d b * (2 * skewSign a b * (Real.cos (θ a - θ b) * (δ a - δ b))) =
          δ a * (2 * d a * (skewSign a b * d b * Real.cos (θ a - θ b))) -
            δ b * (2 * d b * (skewSign a b * d a * Real.cos (θ a - θ b)))
        from fun _ _ ↦ by ring]
    simp only [Finset.sum_sub_distrib]
    have hp1 :
        (∑ a : Fin n, ∑ b : Fin n,
          δ a * (2 * d a * (skewSign a b * d b * Real.cos (θ a - θ b)))) =
        2 * d i * S := by
      simp_rw [← Finset.mul_sum]
      simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have hp2 :
        (∑ a : Fin n, ∑ b : Fin n,
          δ b * (2 * d b * (skewSign a b * d a * Real.cos (θ a - θ b)))) =
        -(2 * d i * S) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hneg : ∀ a : Fin n,
          skewSign a i * d a * Real.cos (θ a - θ i) =
            -(skewSign i a * d a * Real.cos (θ i - θ a)) := by
        intro a
        have hcos_symm : Real.cos (θ a - θ i) = Real.cos (θ i - θ a) := by
          rw [← Real.cos_neg, neg_sub]
        rw [skewSign_swap i a, hcos_symm]
        ring
      simp_rw [hneg, Finset.sum_neg_distrib]
      dsimp [S]
      ring
    rw [hp1, hp2]
    ring
  rw [hsimp] at hzero
  have hdi_ne : d i ≠ 0 := (hd_pos i).ne'
  exact mul_eq_zero.mp hzero |>.resolve_left (by positivity)

end Papers.arxiv_2309_14958

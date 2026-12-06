module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Lattice Minimum Distance, Repaired LLL Bound, and Integer Dual Verifiers

This module formalizes in Lean with standard axioms the lattice minimum distance $l(\mathcal{L}, y)$
and its Gram–Schmidt lower bound from Section 2.3 of Batte and Luca (`arXiv:2311.13047v1`), the
floor-rounded and nearest-integer de Weger / Smart LLL approximation bounds together with a `k = 1`
counterexample for floor rounding under Smart's half-sum threshold, and exact integer dual-adjugate
and single-row Cauchy–Schwarz shortest-vector verifiers.

## Main declarations

- `Papers.arxiv_2311_13047.latticeSpan`, `Papers.arxiv_2311_13047.latticeMinDist`,
  `Papers.arxiv_2311_13047.latticeMinDist_sq_ge`.
- `Papers.arxiv_2311_13047.approxLatticeVec`, `Papers.arxiv_2311_13047.deWeger_lll_bound_floor`,
  `Papers.arxiv_2311_13047.exists_counterexample_floor_lll_half_threshold`.
- `Papers.arxiv_2311_13047.homogeneous_adjugate_bound`,
  `Papers.arxiv_2311_13047.inhomogeneous_five_row_bound`.

## Source correspondence

- `\label{lem2.5}`: `Papers.arxiv_2311_13047.latticeMinDist_sq_ge`.
- `\label{lem2.6}`: `Papers.arxiv_2311_13047.deWeger_lll_bound_floor`,
  `Papers.arxiv_2311_13047.round_approx_error_le`.

## Formalization notes

In `arXiv:2311.13047v1`, `\label{lem2.6}` pairs floor rounding $\lfloor C \eta_i \rfloor$,
$\lfloor C \eta_0 \rfloor$ with Smart's nearest-integer threshold $T = (1 + \sum_{i=1}^k X_i)/2$.
`Papers.arxiv_2311_13047.exists_counterexample_floor_lll_half_threshold` gives a `k = 1`
counterexample satisfying all standing and local hypotheses of `\label{lem2.6}`;
`Papers.arxiv_2311_13047.deWeger_lll_bound_floor` proves the repaired bound with
$T_{\mathrm{floor}} = 1 + \sum_{i=1}^k X_i$.
-/

@[expose] public section

open Finset Matrix ZLattice

namespace Papers.arxiv_2311_13047

/-! ### Lattice Minimum Distance and Gram–Schmidt Lower Bound -/

/-- Integer lattice spanned by a family of basis vectors `b : Fin k → EuclideanSpace ℝ (Fin k)`. -/
def latticeSpan {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {v | ∃ z : Fin k → ℤ, v = ∑ j : Fin k, (z j : ℝ) • b j}

/-- Membership in `latticeSpan b` holds if and only if the vector is an integer linear combination
of the basis vectors `b`. -/
theorem mem_latticeSpan_iff {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) :
    v ∈ latticeSpan b ↔ ∃ z : Fin k → ℤ, v = ∑ j : Fin k, (z j : ℝ) • b j := Iff.rfl

/-- Lattice minimum distance $l(\mathcal{L}, y)$: the infimum of $\|x - y\|$ over
$x \in \mathcal{L}$ when $y \notin \mathcal{L}$, and of $\|x\|$ over nonzero $x \in \mathcal{L}$
when $y \in \mathcal{L}$. -/
noncomputable def latticeMinDist {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  @ite ℝ (y ∈ latticeSpan b) (Classical.propDecidable _)
    (⨅ x : {x : Fin k → ℤ // x ≠ 0}, ‖∑ j : Fin k, (x.1 j : ℝ) • b j‖)
    (⨅ x : Fin k → ℤ, ‖(∑ j : Fin k, (x j : ℝ) • b j) - y‖)

/-- When $y \notin \mathcal{L}$, the lattice minimum distance $l(\mathcal{L}, y)$ is at most the
distance from $y$ to any integer linear combination of the basis vectors. -/
theorem latticeMinDist_le_of_not_mem {k : ℕ} {b : Fin k → EuclideanSpace ℝ (Fin k)}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∉ latticeSpan b) (x : Fin k → ℤ) :
    latticeMinDist b y ≤ ‖(∑ j : Fin k, (x j : ℝ) • b j) - y‖ := by
  rw [latticeMinDist, ite_eq_right hy]
  exact ciInf_le (f := fun z : Fin k → ℤ ↦ ‖(∑ j : Fin k, (z j : ℝ) • b j) - y‖)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ x

/-- When $y \in \mathcal{L}$ and $k \ge 1$, the lattice minimum distance $l(\mathcal{L}, y)$ is at
most the norm of any nonzero integer linear combination of the basis vectors. -/
theorem latticeMinDist_le_of_mem {k : ℕ} (hk : 1 ≤ k) {b : Fin k → EuclideanSpace ℝ (Fin k)}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∈ latticeSpan b) {x : Fin k → ℤ} (hx : x ≠ 0) :
    latticeMinDist b y ≤ ‖∑ j : Fin k, (x j : ℝ) • b j‖ := by
  rw [latticeMinDist, ite_eq_left hy]
  have : Nonempty {x : Fin k → ℤ // x ≠ 0} :=
    ⟨⟨fun j ↦ if j.1 = 0 then 1 else 0, fun h0 ↦ by
      have hval := congrFun h0 ⟨0, hk⟩
      simp at hval⟩⟩
  exact ciInf_le (f := fun z : {x : Fin k → ℤ // x ≠ 0} ↦ ‖∑ j : Fin k, (z.1 j : ℝ) • b j‖)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨x, hx⟩

private lemma exists_gsoVec_mul_dist_le {k : ℕ} {b : Fin k → EuclideanSpace ℝ (Fin k)}
    (hb : LinearIndependent ℝ b) {u : Fin k → ℝ} (hu : u ≠ 0) :
    ∃ i₀ : Fin k, u i₀ ≠ 0 ∧ (∀ j : Fin k, i₀ < j → u j = 0) ∧
      |u i₀| * ‖gsoVec b i₀‖ ≤ ‖∑ j : Fin k, u j • b j‖ := by
  classical
  let s : Finset (Fin k) := Finset.univ.filter fun j ↦ u j ≠ 0
  have hs : s.Nonempty := by
    by_contra hne
    apply hu
    ext j
    by_contra huj
    exact hne ⟨j, mem_filter.mpr ⟨mem_univ j, huj⟩⟩
  let i₀ : Fin k := s.max' hs
  have hi₀ : u i₀ ≠ 0 := (mem_filter.mp (max'_mem s hs)).2
  refine ⟨i₀, hi₀, ?_, ?_⟩
  · intro j hij
    by_contra huj
    exact not_lt_of_ge (le_max' s j (mem_filter.mpr ⟨mem_univ j, huj⟩)) hij
  · set v : EuclideanSpace ℝ (Fin k) := ∑ j : Fin k, u j • b j
    have hinner_self : inner ℝ (b i₀) (gsoVec b i₀) = ‖gsoVec b i₀‖ ^ 2 := by
      have h := gsoMu_self hb i₀
      rw [gsoMu_def, div_eq_one_iff_eq (gsoVec_norm_sq_pos hb i₀).ne'] at h
      exact h
    have hinner_lt : ∀ j : Fin k, j < i₀ → inner ℝ (b j) (gsoVec b i₀) = 0 := fun j hlt ↦ by
      have h := gsoMu_eq_zero_of_lt b hlt
      rw [gsoMu_def, div_eq_zero_iff] at h
      exact h.resolve_right (gsoVec_norm_sq_pos hb i₀).ne'
    have hinner : inner ℝ v (gsoVec b i₀) = u i₀ * ‖gsoVec b i₀‖ ^ 2 := by
      simp only [v, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_eq_single i₀]
      · rw [hinner_self]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hinner_lt j hlt, mul_zero]
        · have huj : u j = 0 := by
            by_contra hne
            exact not_lt_of_ge (le_max' s j (mem_filter.mpr ⟨mem_univ j, hne⟩)) hgt
          rw [huj, zero_mul]
      · intro h; exact absurd (mem_univ i₀) h
    have hnorm_pos : 0 < ‖gsoVec b i₀‖ := norm_pos_iff.mpr (gsoVec_ne_zero hb i₀)
    refine le_of_mul_le_mul_right ?_ hnorm_pos
    calc |u i₀| * ‖gsoVec b i₀‖ * ‖gsoVec b i₀‖
        = |u i₀| * ‖gsoVec b i₀‖ ^ 2 := by ring
      _ = |inner ℝ v (gsoVec b i₀)| := by
          rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖gsoVec b i₀‖)]
      _ ≤ ‖v‖ * ‖gsoVec b i₀‖ := abs_real_inner_le_norm v (gsoVec b i₀)

private lemma abs_int_sub_ge_abs_sub_round (m : ℤ) (r : ℝ) :
    |r - round r| ≤ |(m : ℝ) - r| := by
  have hhalf : |r - round r| ≤ 1 / 2 := abs_sub_round r
  have hbounds := abs_le.mp hhalf
  rcases lt_trichotomy m (round r) with hlt | rfl | hgt
  · have hm1 : (m : ℝ) + 1 ≤ round r := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hle : (1 : ℝ) / 2 ≤ r - m := by linarith
    exact hhalf.trans (hle.trans (le_abs_self _ |>.trans_eq (abs_sub_comm _ _)))
  · rw [abs_sub_comm]
  · have hm1 : (round r : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hle : (1 : ℝ) / 2 ≤ (m : ℝ) - r := by linarith
    exact hhalf.trans (hle.trans (le_abs_self _))

/-- Lower bound on the squared lattice minimum distance: for a linearly independent basis
$b_1, \ldots, b_k$ of $\mathbb{R}^k$, $y = \sum_{j=1}^k z_j b_j$,
$\sigma = |z_{i_0} - \mathrm{round}(z_{i_0})|$ (where $i_0$ is the largest index with
$z_{i_0} \ne 0$) if $y \notin \mathcal{L}$ and $\sigma = 1$ if $y \in \mathcal{L}$, and
$c_2 \ge \max_j \|b_1\|^2 / \|b_j^*\|^2 > 0$, we have
$l(\mathcal{L}, y)^2 \ge c_2^{-1} \sigma^2 \|b_1\|^2$. -/
theorem latticeMinDist_sq_ge {k : ℕ} (hk : 1 ≤ k) {b : Fin k → EuclideanSpace ℝ (Fin k)}
    (hb : LinearIndependent ℝ b) {y : EuclideanSpace ℝ (Fin k)} {z : Fin k → ℝ}
    (hyz : y = ∑ j : Fin k, z j • b j) {σ c₂ : ℝ}
    (hσ : (y ∈ latticeSpan b → σ = 1) ∧
      (y ∉ latticeSpan b → ∃ i₀ : Fin k, (∀ j : Fin k, i₀ < j → z j = 0) ∧
        σ = |z i₀ - round (z i₀)|))
    (hc₂_pos : 0 < c₂)
    (hc₂ : ∀ j : Fin k, ‖b ⟨0, hk⟩‖ ^ 2 / ‖gsoVec b j‖ ^ 2 ≤ c₂) :
    c₂⁻¹ * σ ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2 ≤ latticeMinDist b y ^ 2 := by
  have hgso_ge : ∀ j : Fin k, c₂⁻¹ * ‖b ⟨0, hk⟩‖ ^ 2 ≤ ‖gsoVec b j‖ ^ 2 := fun j ↦ by
    have hj_pos : 0 < ‖gsoVec b j‖ ^ 2 := gsoVec_norm_sq_pos hb j
    have hdiv := (div_le_iff₀ hj_pos).mp (hc₂ j)
    rw [inv_mul_eq_div, div_le_iff₀ hc₂_pos]; linarith
  by_cases hy : y ∈ latticeSpan b
  · have hσ1 : σ = 1 := hσ.1 hy
    have hle : √(c₂⁻¹ * σ ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2) ≤ latticeMinDist b y := by
      rw [latticeMinDist, ite_eq_left hy]
      have : Nonempty {x : Fin k → ℤ // x ≠ 0} :=
        ⟨⟨fun j ↦ if j.1 = 0 then 1 else 0, fun h0 ↦ by have := congrFun h0 ⟨0, hk⟩; simp at this⟩⟩
      refine le_ciInf (f := fun z : {x : Fin k → ℤ // x ≠ 0} ↦ ‖∑ j : Fin k, (z.1 j : ℝ) • b j‖)
        fun ⟨x, hx⟩ ↦ ?_
      have hu : (fun j ↦ (x j : ℝ)) ≠ 0 :=
        fun h ↦ hx (funext fun j ↦ Int.cast_eq_zero.mp (congrFun h j))
      obtain ⟨i₁, hi₁_ne, _, hi₁⟩ := exists_gsoVec_mul_dist_le hb hu
      have hx_ge : (1 : ℝ) ≤ |(x i₁ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (fun h0 ↦ hi₁_ne (by simp [h0]))
      have hsq : c₂⁻¹ * σ ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2 ≤ ‖∑ j : Fin k, (x j : ℝ) • b j‖ ^ 2 := by
        rw [hσ1, one_pow, mul_one]
        calc c₂⁻¹ * ‖b ⟨0, hk⟩‖ ^ 2 ≤ (1 * ‖gsoVec b i₁‖) ^ 2 := by linarith [hgso_ge i₁]
          _ ≤ (|(x i₁ : ℝ)| * ‖gsoVec b i₁‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hx_ge (norm_nonneg _)) 2
          _ ≤ ‖∑ j : Fin k, (x j : ℝ) • b j‖ ^ 2 := pow_le_pow_left₀ (by positivity) hi₁ 2
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
    calc c₂⁻¹ * σ ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2
        = (√(c₂⁻¹ * σ ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ latticeMinDist b y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  · obtain ⟨i₀, hi₀_max, rfl⟩ := hσ.2 hy
    have hle : √(c₂⁻¹ * |z i₀ - round (z i₀)| ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2) ≤ latticeMinDist b y := by
      rw [latticeMinDist, ite_eq_right hy]
      refine le_ciInf (f := fun x : Fin k → ℤ ↦ ‖(∑ j : Fin k, (x j : ℝ) • b j) - y‖) fun x ↦ ?_
      let u : Fin k → ℝ := fun j ↦ (x j : ℝ) - z j
      have hu : u ≠ 0 := fun h0 ↦ hy ⟨x, by
        rw [hyz]; exact sum_congr rfl fun j _ ↦ by rw [sub_eq_zero.mp (congrFun h0 j)]⟩
      obtain ⟨i₁, hi₁_ne, hi₁_max, hi₁⟩ := exists_gsoVec_mul_dist_le hb hu
      have hvec : (∑ j : Fin k, (x j : ℝ) • b j) - y = ∑ j : Fin k, u j • b j := by
        rw [hyz, ← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by simp [u, sub_smul]
      rw [hvec]
      have hu_ge : |z i₀ - round (z i₀)| ≤ |u i₁| := by
        rcases lt_trichotomy i₁ i₀ with hlt | rfl | hgt
        · rw [(sub_eq_zero.mp (hi₁_max i₀ hlt)).symm, round_intCast, sub_self, abs_zero]
          exact abs_nonneg _
        · exact abs_int_sub_ge_abs_sub_round (x i₁) (z i₁)
        · have hzi : z i₁ = 0 := hi₀_max i₁ hgt
          have h1 : (1 : ℝ) ≤ |u i₁| := by
            rw [show u i₁ = (x i₁ : ℝ) by simp [u, hzi]]
            exact_mod_cast Int.one_le_abs fun h0 ↦ hi₁_ne (by simp [u, h0, hzi])
          linarith [abs_sub_round (z i₀)]
      have hsq : c₂⁻¹ * |z i₀ - round (z i₀)| ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2 ≤
          ‖∑ j : Fin k, u j • b j‖ ^ 2 := by
        calc c₂⁻¹ * |z i₀ - round (z i₀)| ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2
            ≤ (|z i₀ - round (z i₀)| * ‖gsoVec b i₁‖) ^ 2 := by
              nlinarith [hgso_ge i₁, sq_nonneg |z i₀ - round (z i₀)|]
          _ ≤ (|u i₁| * ‖gsoVec b i₁‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hu_ge (norm_nonneg _)) 2
          _ ≤ ‖∑ j : Fin k, u j • b j‖ ^ 2 := pow_le_pow_left₀ (by positivity) hi₁ 2
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
    calc c₂⁻¹ * |z i₀ - round (z i₀)| ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2
        = (√(c₂⁻¹ * |z i₀ - round (z i₀)| ^ 2 * ‖b ⟨0, hk⟩‖ ^ 2)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ latticeMinDist b y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

/-! ### Repaired de Weger / Smart LLL Approximation Bound -/

/-- Approximation lattice columns for `a : Fin k → ℤ`: column `j < k - 1` is `e_j + a_j e_{k-1}`
and column `k - 1` is `a_{k-1} e_{k-1}`. -/
def approxLatticeVec {k : ℕ} (_hk : 1 ≤ k) (a : Fin k → ℤ) (j : Fin k) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.equiv 2 (Fin k → ℝ) |>.symm fun i : Fin k ↦
    (if i.1 = k - 1 then (a j : ℝ) else 0) +
      (if j.1 < k - 1 ∧ i.1 = j.1 then 1 else 0)

/-- Coordinate `i < k - 1` of the `j`-th approximation lattice basis vector equals `1` when
`j.1 = i.1` and `0` otherwise. -/
theorem approxLatticeVec_apply_lt {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℤ) (j : Fin k)
    {i : Fin k} (hi : i.1 < k - 1) :
    approxLatticeVec hk a j i = if j.1 = i.1 then 1 else 0 := by
  change (if i.1 = k - 1 then (a j : ℝ) else 0) +
      (if j.1 < k - 1 ∧ i.1 = j.1 then 1 else 0) = if j.1 = i.1 then 1 else 0
  have hne : i.1 ≠ k - 1 := by omega
  rw [ite_eq_right hne, zero_add]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- Last coordinate `k - 1` of the `j`-th approximation lattice basis vector equals `a j`. -/
theorem approxLatticeVec_apply_last {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℤ) (j : Fin k) :
    approxLatticeVec hk a j ⟨k - 1, Nat.sub_lt hk one_pos⟩ = (a j : ℝ) := by
  change (if (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).1 = k - 1 then (a j : ℝ) else 0) +
      (if j.1 < k - 1 ∧ (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).1 = j.1 then 1 else 0) =
    (a j : ℝ)
  have hnot : ¬ (j.1 < k - 1 ∧ k - 1 = j.1) := by omega
  rw [ite_eq_left rfl, ite_eq_right hnot, add_zero]

/-- Squared Euclidean distance from `∑ j, x j • approxLatticeVec hk a j` to `(0, …, 0, -y₀)`
splits as `(∑_{j < k - 1} x_j^2) + (y₀ + ∑_j x_j a_j)^2`. -/
theorem approxLattice_norm_sq {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℤ) (y₀ : ℤ) (x : Fin k → ℤ) :
    ‖(∑ j : Fin k, (x j : ℝ) • approxLatticeVec hk a j) -
      (WithLp.equiv 2 (Fin k → ℝ) |>.symm fun i : Fin k ↦
        if i.1 = k - 1 then (-y₀ : ℝ) else 0)‖ ^ 2 =
      (∑ j : Fin (k - 1), (x ⟨j.1, by omega⟩ : ℝ) ^ 2) +
        ((y₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (a j : ℝ)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let y : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.equiv 2 (Fin (m + 1) → ℝ) |>.symm fun i : Fin (m + 1) ↦ if i.1 = m then (-y₀ : ℝ) else 0
  let v : EuclideanSpace ℝ (Fin (m + 1)) :=
    (∑ j : Fin (m + 1), (x j : ℝ) • approxLatticeVec hk a j) - y
  have hv_norm : ‖v‖ ^ 2 = ∑ i : Fin (m + 1), (v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  change ‖v‖ ^ 2 = _; rw [hv_norm, Fin.sum_univ_castSucc]
  have hsum_app : ∀ (u : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (r : Fin (m + 1)),
      (∑ j : Fin (m + 1), u j) r = ∑ j : Fin (m + 1), u j r := fun u r ↦ by
    change (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)) (∑ j : Fin (m + 1), u j) r = _
    rw [map_sum, Finset.sum_apply]; rfl
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    have hvi : v i.castSucc = (x ⟨i.1, by omega⟩ : ℝ) := by
      dsimp only [v, y]; rw [PiLp.sub_apply, hsum_app]
      have hne : i.castSucc.1 ≠ m := by simp; omega
      have hyi : ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (fun r : Fin (m + 1) ↦ if r.1 = m then (-y₀ : ℝ) else 0)) i.castSucc = 0 :=
        ite_eq_right hne
      rw [hyi, sub_zero]
      have hterm : ∀ j : Fin (m + 1), ((x j : ℝ) • approxLatticeVec hk a j) i.castSucc =
          if j = i.castSucc then (x i.castSucc : ℝ) else 0 := fun j ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, approxLatticeVec_apply_lt hk a j (by simp [i.isLt])]
        split_ifs with h1 h2 h2
        · rw [h2, mul_one]
        · exact absurd (Fin.ext h1) h2
        · exact absurd (congrArg Fin.val h2) h1
        · rw [mul_zero]
      rw [sum_congr rfl (fun j _ ↦ hterm j), sum_ite_eq', ite_eq_left (mem_univ _)]; rfl
    rw [hvi]
  · have hv_last : v (Fin.last m) = (y₀ : ℝ) + ∑ j : Fin (m + 1), (x j : ℝ) * (a j : ℝ) := by
      dsimp only [v, y]; rw [PiLp.sub_apply, hsum_app]
      have hyl : ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (fun r : Fin (m + 1) ↦ if r.1 = m then (-y₀ : ℝ) else 0)) (Fin.last m) = (-y₀ : ℝ) :=
        ite_eq_left rfl
      rw [hyl]
      have hterm : ∀ j : Fin (m + 1),
          ((x j : ℝ) • approxLatticeVec hk a j) (Fin.last m) =
            (x j : ℝ) * (a j : ℝ) := fun j ↦ by
        rw [PiLp.smul_apply, smul_eq_mul]
        exact congrArg ((x j : ℝ) * ·) (approxLatticeVec_apply_last hk a j)
      rw [sum_congr rfl (fun j _ ↦ hterm j)]
      ring
    rw [hv_last]

/-- Core de Weger / Smart LLL bound: if $\|(A x - y)\|^2 \ge c_1^2 \ge T^2 + S$ where
$|(y_0 - C \eta_0) + \sum x_j (a_j - C \eta_j)| \le T$ and
$|\eta_0 + \sum x_j \eta_j| \le c_3 e^{-c_4 H}$, then
$H \le \frac{1}{c_4}(\log(C c_3) - \log(\sqrt{c_1^2 - S} - T))$. -/
theorem deWeger_bound_of_norm_sq_ge {k : ℕ} (hk : 1 ≤ k)
    {η₀ : ℝ} {η : Fin k → ℝ} {a : Fin k → ℤ} {y₀ : ℤ} {x : Fin k → ℤ}
    {C c₁ c₃ c₄ H T S : ℝ}
    (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hS : (∑ j : Fin (k - 1), (x ⟨j.1, by omega⟩ : ℝ) ^ 2) ≤ S)
    (hround : |(y₀ : ℝ) - C * η₀ + ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)| ≤ T)
    (hform : |η₀ + ∑ j : Fin k, (x j : ℝ) * η j| ≤ c₃ * Real.exp (-c₄ * H))
    (hnorm : c₁ ^ 2 ≤ ‖(∑ j : Fin k, (x j : ℝ) • approxLatticeVec hk a j) -
      (WithLp.equiv 2 (Fin k → ℝ) |>.symm fun i : Fin k ↦
        if i.1 = k - 1 then (-y₀ : ℝ) else 0)‖ ^ 2)
    (_hc₁_ge : T ^ 2 + S ≤ c₁ ^ 2)
    (hT_lt : T < Real.sqrt (c₁ ^ 2 - S)) :
    H ≤ (Real.log (C * c₃) - Real.log (Real.sqrt (c₁ ^ 2 - S) - T)) / c₄ := by
  rw [approxLattice_norm_sq] at hnorm
  set L : ℝ := (y₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (a j : ℝ)
  have hL_sq : c₁ ^ 2 - S ≤ L ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (c₁ ^ 2 - S) ≤ |L| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hL_sq
  have hdiff_pos : 0 < Real.sqrt (c₁ ^ 2 - S) - T := sub_pos.mpr hT_lt
  have hdecomp : L = C * (η₀ + ∑ j : Fin k, (x j : ℝ) * η j) +
      ((y₀ : ℝ) - C * η₀ + ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)) := by
    have hsum : ∑ j : Fin k, (x j : ℝ) * (a j : ℝ) =
        C * (∑ j : Fin k, (x j : ℝ) * η j) +
          ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    calc L = (y₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (a j : ℝ) := rfl
      _ = (y₀ : ℝ) + (C * (∑ j : Fin k, (x j : ℝ) * η j) +
            ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)) := by rw [hsum]
      _ = C * (η₀ + ∑ j : Fin k, (x j : ℝ) * η j) +
            ((y₀ : ℝ) - C * η₀ + ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)) := by ring
  have htri : |L| ≤ C * |η₀ + ∑ j : Fin k, (x j : ℝ) * η j| + T := by
    calc |L|
        ≤ |C * (η₀ + ∑ j : Fin k, (x j : ℝ) * η j)| +
            |(y₀ : ℝ) - C * η₀ + ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)| := by
          rw [hdecomp]
          exact abs_add_le _ _
      _ ≤ C * |η₀ + ∑ j : Fin k, (x j : ℝ) * η j| + T := by
          rw [abs_mul, abs_of_pos hC]
          linarith
  have hCform : Real.sqrt (c₁ ^ 2 - S) - T ≤ C * (c₃ * Real.exp (-c₄ * H)) := by
    have h1 : C * |η₀ + ∑ j : Fin k, (x j : ℝ) * η j| ≤ C * (c₃ * Real.exp (-c₄ * H)) :=
      mul_le_mul_of_nonneg_left hform hC.le
    linarith
  have hCform' : Real.sqrt (c₁ ^ 2 - S) - T ≤ (C * c₃) * Real.exp (-c₄ * H) := by
    linarith
  have hlog : Real.log (Real.sqrt (c₁ ^ 2 - S) - T) ≤ Real.log (C * c₃) - c₄ * H := by
    calc Real.log (Real.sqrt (c₁ ^ 2 - S) - T)
        ≤ Real.log ((C * c₃) * Real.exp (-c₄ * H)) := Real.log_le_log hdiff_pos hCform'
      _ = Real.log (C * c₃) + Real.log (Real.exp (-c₄ * H)) :=
          Real.log_mul (mul_pos hC hc₃).ne' (Real.exp_pos _).ne'
      _ = Real.log (C * c₃) - c₄ * H := by rw [Real.log_exp]; ring
  rw [le_div_iff₀ hc₄]
  linarith

private lemma abs_sub_floor_le_one (r : ℝ) : |r - (⌊r⌋ : ℝ)| ≤ 1 := by
  have h1 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
  have h2 : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- Rounding error bound for floor approximation $a_j = \lfloor C \eta_j \rfloor$,
$y_0 = \lfloor C \eta_0 \rfloor$: the total approximation error is at most
$T_{\mathrm{floor}} = 1 + \sum_{j=1}^k X_j$. -/
theorem floor_approx_error_le {k : ℕ} {η₀ : ℝ} {η : Fin k → ℝ} {x : Fin k → ℤ} {X : Fin k → ℝ}
    (C : ℝ) (hx : ∀ j : Fin k, |(x j : ℝ)| ≤ X j) :
    |((⌊C * η₀⌋ : ℤ) : ℝ) - C * η₀ +
      ∑ j : Fin k, (x j : ℝ) * ((⌊C * η j⌋ : ℝ) - C * η j)| ≤ 1 + ∑ j : Fin k, X j := by
  have h0 : |((⌊C * η₀⌋ : ℤ) : ℝ) - C * η₀| ≤ 1 := by
    rw [abs_sub_comm]
    exact abs_sub_floor_le_one (C * η₀)
  have hj : ∀ j : Fin k, |(x j : ℝ) * ((⌊C * η j⌋ : ℝ) - C * η j)| ≤ X j := by
    intro j
    rw [abs_mul, abs_sub_comm]
    calc |(x j : ℝ)| * |C * η j - (⌊C * η j⌋ : ℝ)|
        ≤ X j * 1 := mul_le_mul (hx j) (abs_sub_floor_le_one _) (abs_nonneg _)
            ((abs_nonneg _).trans (hx j))
      _ = X j := mul_one _
  calc |((⌊C * η₀⌋ : ℤ) : ℝ) - C * η₀ +
          ∑ j : Fin k, (x j : ℝ) * ((⌊C * η j⌋ : ℝ) - C * η j)|
      ≤ |((⌊C * η₀⌋ : ℤ) : ℝ) - C * η₀| +
          |∑ j : Fin k, (x j : ℝ) * ((⌊C * η j⌋ : ℝ) - C * η j)| := abs_add_le _ _
    _ ≤ 1 + ∑ j : Fin k, |(x j : ℝ) * ((⌊C * η j⌋ : ℝ) - C * η j)| :=
        add_le_add h0 (abs_sum_le_sum_abs _ _)
    _ ≤ 1 + ∑ j : Fin k, X j := by gcongr with j; exact hj j

/-- Rounding error bound for nearest-integer approximation $|a_j - C \eta_j| \le 1/2$,
$|y_0 - C \eta_0| \le 1/2$: the total approximation error is at most
$T = \frac{1 + \sum_{j=1}^k X_j}{2}$. -/
theorem round_approx_error_le {k : ℕ} {η₀ : ℝ} {η : Fin k → ℝ} {a : Fin k → ℤ} {y₀ : ℤ}
    {x : Fin k → ℤ} {X : Fin k → ℝ} (C : ℝ)
    (hy₀ : |(y₀ : ℝ) - C * η₀| ≤ 1 / 2)
    (ha : ∀ j : Fin k, |(a j : ℝ) - C * η j| ≤ 1 / 2)
    (hx : ∀ j : Fin k, |(x j : ℝ)| ≤ X j) :
    |(y₀ : ℝ) - C * η₀ + ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)| ≤
      (1 + ∑ j : Fin k, X j) / 2 := by
  have hj : ∀ j : Fin k, |(x j : ℝ) * ((a j : ℝ) - C * η j)| ≤ X j / 2 := by
    intro j
    rw [abs_mul]
    calc |(x j : ℝ)| * |(a j : ℝ) - C * η j|
        ≤ X j * (1 / 2) := mul_le_mul (hx j) (ha j) (abs_nonneg _) ((abs_nonneg _).trans (hx j))
      _ = X j / 2 := by ring
  calc |(y₀ : ℝ) - C * η₀ + ∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)|
      ≤ |(y₀ : ℝ) - C * η₀| + |∑ j : Fin k, (x j : ℝ) * ((a j : ℝ) - C * η j)| :=
        abs_add_le _ _
    _ ≤ 1 / 2 + ∑ j : Fin k, |(x j : ℝ) * ((a j : ℝ) - C * η j)| :=
        add_le_add hy₀ (abs_sum_le_sum_abs _ _)
    _ ≤ 1 / 2 + ∑ j : Fin k, X j / 2 := by gcongr with j; exact hj j
    _ = (1 + ∑ j : Fin k, X j) / 2 := by
        rw [← sum_div]
        ring

/-- Floor-rounded de Weger LLL upper bound: for $a_j = \lfloor C \eta_j \rfloor$ and
$y_0 = \lfloor C \eta_0 \rfloor$, with threshold $T_{\mathrm{floor}} = 1 + \sum_{i=1}^k X_i$,
the inequality $|\eta_0 + \sum_{j=1}^k x_j \eta_j| \le c_3 e^{-c_4 H}$ with $|x_j| \le X_j$
implies either $x_1 = \cdots = x_{k-1} = 0$ and
$x_k \lfloor C \eta_k \rfloor = -\lfloor C \eta_0 \rfloor$, or
$H \le c_4^{-1}(\log(C c_3) - \log(\sqrt{c_1^2 - S} - T_{\mathrm{floor}}))$. -/
theorem deWeger_lll_bound_floor {k : ℕ} (hk : 1 ≤ k)
    {η₀ : ℝ} {η : Fin k → ℝ} {x : Fin k → ℤ} {X : Fin k → ℝ}
    {C c₁ c₃ c₄ H : ℝ}
    (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ j : Fin k, |(x j : ℝ)| ≤ X j)
    (hform : |η₀ + ∑ j : Fin k, (x j : ℝ) * η j| ≤ c₃ * Real.exp (-c₄ * H))
    (hmin : c₁ ≤ latticeMinDist (approxLatticeVec hk fun j ↦ ⌊C * η j⌋)
      (WithLp.equiv 2 (Fin k → ℝ) |>.symm fun i : Fin k ↦
        if i.1 = k - 1 then -((⌊C * η₀⌋ : ℤ) : ℝ) else 0))
    (hc₁_nn : 0 ≤ c₁)
    (hc₁_ge : (1 + ∑ j : Fin k, X j) ^ 2 + (∑ j : Fin (k - 1), X ⟨j.1, by omega⟩ ^ 2) ≤ c₁ ^ 2)
    (hT_lt : 1 + ∑ j : Fin k, X j <
      Real.sqrt (c₁ ^ 2 - ∑ j : Fin (k - 1), X ⟨j.1, by omega⟩ ^ 2)) :
    (∀ j : Fin (k - 1), x ⟨j.1, by omega⟩ = 0) ∧
        (x ⟨k - 1, Nat.sub_lt hk one_pos⟩ : ℝ) * (⌊C * η ⟨k - 1, Nat.sub_lt hk one_pos⟩⌋ : ℝ) =
          -(⌊C * η₀⌋ : ℝ) ∨
      H ≤ (Real.log (C * c₃) - Real.log
        (Real.sqrt (c₁ ^ 2 - ∑ j : Fin (k - 1), X ⟨j.1, by omega⟩ ^ 2) -
          (1 + ∑ j : Fin k, X j))) / c₄ := by
  let a : Fin k → ℤ := fun j ↦ ⌊C * η j⌋
  let y₀ : ℤ := ⌊C * η₀⌋
  let b := approxLatticeVec hk a
  let y : EuclideanSpace ℝ (Fin k) :=
    WithLp.equiv 2 (Fin k → ℝ) |>.symm fun i : Fin k ↦ if i.1 = k - 1 then (-y₀ : ℝ) else 0
  have hy_eq : y = (WithLp.equiv 2 (Fin k → ℝ)).symm fun i : Fin k ↦
      if i.1 = k - 1 then -((⌊C * η₀⌋ : ℤ) : ℝ) else 0 := rfl
  rw [← hy_eq] at hmin
  by_cases h_eq : (∑ j : Fin k, (x j : ℝ) • b j) = y
  · left
    have hS : (∑ j : Fin (k - 1), (x ⟨j.1, by omega⟩ : ℝ) ^ 2) +
        ((y₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (a j : ℝ)) ^ 2 = 0 := by
      rw [← approxLattice_norm_sq hk a y₀ x, h_eq, sub_self, norm_zero, sq, mul_zero]
    have hS_nn : 0 ≤ ∑ j : Fin (k - 1), (x ⟨j.1, by omega⟩ : ℝ) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have hL_nn : 0 ≤ ((y₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (a j : ℝ)) ^ 2 := sq_nonneg _
    have hS0 : ∑ j : Fin (k - 1), (x ⟨j.1, by omega⟩ : ℝ) ^ 2 = 0 := by linarith
    have hL0 : (y₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (a j : ℝ) = 0 := sq_eq_zero_iff.mp (by linarith)
    have hx_lt : ∀ j : Fin (k - 1), x ⟨j.1, by omega⟩ = 0 := fun j ↦ by
      have hsq : (x ⟨j.1, by omega⟩ : ℝ) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hS0 j (mem_univ j)
      exact_mod_cast sq_eq_zero_iff.mp hsq
    refine ⟨hx_lt, ?_⟩
    have hsum_last : ∑ j : Fin k, (x j : ℝ) * (a j : ℝ) =
        (x ⟨k - 1, Nat.sub_lt hk one_pos⟩ : ℝ) * (a ⟨k - 1, Nat.sub_lt hk one_pos⟩ : ℝ) := by
      rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk one_pos⟩]
      · intro j _ hj
        have hj_lt : j.1 < k - 1 :=
          Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2) fun h ↦ hj (Fin.ext h)
        simp [hx_lt ⟨j.1, hj_lt⟩]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum_last] at hL0; simp only [y₀, a] at hL0; linarith
  · right
    have hnorm_ge : c₁ ≤ ‖(∑ j : Fin k, (x j : ℝ) • b j) - y‖ := by
      by_cases hy : y ∈ latticeSpan b
      · obtain ⟨x₀, hy_eq'⟩ := hy
        have hdiff : (∑ j : Fin k, (x j : ℝ) • b j) - y =
            ∑ j : Fin k, ((x - x₀) j : ℝ) • b j := by
          rw [hy_eq', ← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by simp [sub_smul]
        have hne : x - x₀ ≠ 0 := fun h0 ↦ h_eq (by rw [sub_eq_zero.mp h0, hy_eq'])
        rw [hdiff]; exact hmin.trans (latticeMinDist_le_of_mem hk ⟨x₀, hy_eq'⟩ hne)
      · exact hmin.trans (latticeMinDist_le_of_not_mem hy x)
    have hS : (∑ j : Fin (k - 1), (x ⟨j.1, by omega⟩ : ℝ) ^ 2) ≤
        ∑ j : Fin (k - 1), X ⟨j.1, by omega⟩ ^ 2 :=
      sum_le_sum fun j _ ↦ by
        rw [← sq_abs (x ⟨j.1, by omega⟩ : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx _) 2
    exact deWeger_bound_of_norm_sq_ge hk hC hc₃ hc₄ hS (floor_approx_error_le C hx) hform
      (pow_le_pow_left₀ hc₁_nn hnorm_ge 2) hc₁_ge hT_lt

/-! ### Exact Integer Dual Verifiers for LLL Certification -/

/-- **Homogeneous integer dual-adjugate shortest-vector verifier**:
If `B_red = A * U`, `U * V = 1`, and `M * B_red = D • 1` over `ℤ` with `D ≠ 0`, then for every
nonzero integer vector `x : Fin d → ℤ`, `D ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) * (∑ j, (A *ᵥ x) j ^ 2)`.
Cast to `ℝ`, this gives `(D : ℝ) ^ 2 / (∑ i, ∑ j, (M i j : ℝ) ^ 2) ≤ ∑ j, ((A *ᵥ x) j : ℝ) ^ 2`. -/
theorem homogeneous_adjugate_bound {d : ℕ} (A U V B_red M : Matrix (Fin d) (Fin d) ℤ) (D : ℤ)
    (hB : B_red = A * U) (hUV : U * V = 1) (hMB : M * B_red = D • (1 : Matrix (Fin d) (Fin d) ℤ))
    (_hD : D ≠ 0) {x : Fin d → ℤ} (hx : x ≠ 0) :
    D ^ 2 ≤ (∑ i : Fin d, ∑ j : Fin d, M i j ^ 2) * (∑ j : Fin d, (A *ᵥ x) j ^ 2) := by
  set v : Fin d → ℤ := A *ᵥ x
  set w : Fin d → ℤ := V *ᵥ x
  have hw_ne : w ≠ 0 := fun hw0 ↦ hx <| by
    calc x = (1 : Matrix (Fin d) (Fin d) ℤ) *ᵥ x := (one_mulVec x).symm
      _ = U *ᵥ w := by rw [← hUV, ← mulVec_mulVec]
      _ = 0 := by rw [hw0, mulVec_zero]
  have hMv : M *ᵥ v = D • w := by
    calc M *ᵥ v = M *ᵥ (A *ᵥ ((U * V) *ᵥ x)) := by rw [hUV, one_mulVec]
      _ = (M * B_red) *ᵥ w := by
          rw [← mulVec_mulVec x U V, mulVec_mulVec w A U, ← hB, mulVec_mulVec]
      _ = D • w := by rw [hMB, smul_mulVec, one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hD_le : D ^ 2 ≤ ∑ i : Fin d, (M *ᵥ v) i ^ 2 := by
    refine (?_ : D ^ 2 ≤ (M *ᵥ v) i₀ ^ 2).trans
      (single_le_sum (fun i _ ↦ sq_nonneg ((M *ᵥ v) i)) (mem_univ i₀))
    rw [hMv, Pi.smul_apply, smul_eq_mul, mul_pow]
    have hw1 : 1 ≤ w i₀ ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (Int.one_le_abs hi₀)
    nlinarith [sq_nonneg D]
  refine hD_le.trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ ↦ by
    rw [mulVec, dotProduct]; exact sum_mul_sq_le_sq_mul_sq univ (fun j ↦ M i j) v

private lemma cs_five_int (m0 m1 m2 m3 m4 x0 x1 x2 x3 x4 : ℤ) :
    (m0 * x0 + m1 * x1 + m2 * x2 + m3 * x3 + m4 * x4) ^ 2 ≤
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 + m4 ^ 2) *
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 5))
    ![m0, m1, m2, m3, m4] ![x0, x1, x2, x3, x4]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  ring_nf at h ⊢; exact h

/-- **Inhomogeneous `d = 5` single-row Cauchy–Schwarz verifier**:
For `a : Fin 5 → ℤ`, `y₀ : ℤ`, `w : Fin 5 → ℤ`, `q : ℤ` satisfying
`2 * |w 4 * y₀ - q * a 4| ≤ |a 4|`, define
`m := ![w 0 * a 4 - w 4 * a 0, ..., w 3 * a 4 - w 4 * a 3, w 4]`.
Then `m ⬝ᵥ A = a 4 • w` identically, so for EVERY `x : Fin 5 → ℤ`,
`|w 4 * y₀ - q * a 4| ^ 2 ≤ (∑ j, m j ^ 2) * ((∑ j : Fin 4, x j ^ 2) + (y₀ + x ⬝ᵥ a) ^ 2)`. -/
theorem inhomogeneous_five_row_bound (a : Fin 5 → ℤ) (y₀ : ℤ) (w : Fin 5 → ℤ) (q : ℤ)
    (hq : 2 * |w 4 * y₀ - q * a 4| ≤ |a 4|) (x : Fin 5 → ℤ) :
    (w 4 * y₀ - q * a 4) ^ 2 ≤
      ((w 0 * a 4 - w 4 * a 0) ^ 2 + (w 1 * a 4 - w 4 * a 1) ^ 2 +
        (w 2 * a 4 - w 4 * a 2) ^ 2 + (w 3 * a 4 - w 4 * a 3) ^ 2 + w 4 ^ 2) *
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
        (y₀ + (x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4)) ^ 2) := by
  let m0 := w 0 * a 4 - w 4 * a 0; let m1 := w 1 * a 4 - w 4 * a 1
  let m2 := w 2 * a 4 - w 4 * a 2; let m3 := w 3 * a 4 - w 4 * a 3; let m4 := w 4
  let v4 := y₀ + (x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4)
  let s : ℤ := w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 + w 4 * x 4
  have hdot : m0 * x 0 + m1 * x 1 + m2 * x 2 + m3 * x 3 + m4 * v4 = a 4 * s + w 4 * y₀ := by
    simp only [m0, m1, m2, m3, m4, v4, s]; ring
  have hdelta_le : |w 4 * y₀ - q * a 4| ≤ |a 4 * s + w 4 * y₀| := by
    rcases eq_or_ne s (-q) with hs | hne
    · rw [hs, show a 4 * -q + w 4 * y₀ = w 4 * y₀ - q * a 4 by ring]
    · have ha_le : |a 4| ≤ |a 4 * (s + q)| := by
        rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs (by omega))
      have htri : |a 4 * (s + q)| ≤ |a 4 * s + w 4 * y₀| + |w 4 * y₀ - q * a 4| := by
        rw [show a 4 * (s + q) = (a 4 * s + w 4 * y₀) - (w 4 * y₀ - q * a 4) by ring]
        exact abs_sub _ _
      linarith
  have hsq_le :
      (w 4 * y₀ - q * a 4) ^ 2 ≤ (m0 * x 0 + m1 * x 1 + m2 * x 2 + m3 * x 3 + m4 * v4) ^ 2 := by
    rw [hdot, ← sq_abs (w 4 * y₀ - q * a 4), ← sq_abs (a 4 * s + w 4 * y₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdelta_le 2
  exact hsq_le.trans (cs_five_int m0 m1 m2 m3 m4 (x 0) (x 1) (x 2) (x 3) v4)

private lemma rat_sq_ne_two (q : ℚ) : (q : ℝ) ^ 2 ≠ 2 := by
  intro h
  have hq : q ^ 2 = 2 := by exact_mod_cast h
  have hnum : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      exact_mod_cast (show (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 by
        rw [← Rat.mul_den_eq_num, mul_pow, hq])
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hz
  obtain ⟨m, hm⟩ : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnum⟩
  have hden_sq : q.den ^ 2 = 2 * m ^ 2 := by
    have h4 : 4 * m ^ 2 = 2 * q.den ^ 2 := by rw [hm] at hnum; ring_nf at hnum ⊢; exact hnum
    omega
  have hden2 : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow ⟨m ^ 2, hden_sq⟩
  exact absurd (Nat.dvd_gcd ⟨m, hm⟩ hden2) (by rw [q.reduced]; decide)

private lemma linearIndependent_counterexample_etas :
    LinearIndependent ℚ ![( -19 / 2 - (4613 / 20000) * Real.sqrt 3 : ℝ),
      (7 / 2) * Real.sqrt 2] := by
  let s2 := Real.sqrt 2; let s3 := Real.sqrt 3
  let η₀ : ℝ := -19 / 2 - (4613 / 20000) * s3
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hrel : (g 0 : ℝ) * η₀ + (g 1 : ℝ) * ((7 / 2) * s2) = 0 := by
    simpa [Fin.sum_univ_two, η₀, s2, s3, Rat.smul_def] using hg
  have hor : g 0 = 0 ∨ g 1 = 0 := by
    by_contra hboth; push Not at hboth; rcases hboth with ⟨hg0, hg1⟩
    have hsq : ((g 1 : ℝ) * (7 / 2) * s2 - (g 0 : ℝ) * (19 / 2)) ^ 2 =
        ((g 0 : ℝ) * (4613 / 20000) * s3) ^ 2 :=
      congrArg (· ^ 2) (by dsimp [η₀] at hrel; linarith)
    have hlhs : ((g 1 : ℝ) * (7 / 2) * s2 - (g 0 : ℝ) * (19 / 2)) ^ 2 =
        (g 1 : ℝ) ^ 2 * (49 / 2) - (g 0 : ℝ) * (g 1 : ℝ) * (133 / 2) * s2 +
          (g 0 : ℝ) ^ 2 * (361 / 4) := by
      calc ((g 1 : ℝ) * (7 / 2) * s2 - (g 0 : ℝ) * (19 / 2)) ^ 2
          = (g 1 : ℝ) ^ 2 * (49 / 4) * s2 ^ 2 - (g 0 : ℝ) * (g 1 : ℝ) * (133 / 2) * s2 +
              (g 0 : ℝ) ^ 2 * (361 / 4) := by ring
        _ = _ := by rw [hs2_sq]; ring
    have hrhs : ((g 0 : ℝ) * (4613 / 20000) * s3) ^ 2 =
        (g 0 : ℝ) ^ 2 * (63839307 / 400000000) := by
      calc ((g 0 : ℝ) * (4613 / 20000) * s3) ^ 2
          = (g 0 : ℝ) ^ 2 * (21279769 / 400000000) * s3 ^ 2 := by ring
        _ = _ := by rw [hs3_sq]; ring
    rw [hlhs, hrhs] at hsq
    let r : ℚ := (g 1 ^ 2 * (49 / 2) + g 0 ^ 2 * (361 / 4) -
        g 0 ^ 2 * (63839307 / 400000000)) / (g 0 * g 1 * (133 / 2))
    have hne : (g 0 : ℝ) * (g 1 : ℝ) * (133 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr hg0) (Rat.cast_ne_zero.mpr hg1)) (by norm_num)
    have hr : (r : ℝ) = s2 := by
      dsimp [r]; push_cast; rw [div_eq_iff hne]; linear_combination hsq
    exact rat_sq_ne_two r (by rw [hr, hs2_sq])
  have hg01 : g 0 = 0 ∧ g 1 = 0 := by
    rcases hor with h0 | h1
    · refine ⟨h0, ?_⟩; rw [h0, Rat.cast_zero, zero_mul, zero_add] at hrel
      exact_mod_cast (mul_eq_zero.mp hrel).resolve_right (by linarith)
    · refine ⟨?_, h1⟩; rw [h1, Rat.cast_zero, zero_mul, add_zero] at hrel
      exact_mod_cast (mul_eq_zero.mp hrel).resolve_right (by dsimp [η₀]; linarith)
  intro i; fin_cases i <;> simp [hg01]

/-- Counterexample showing that when floor approximation $\lfloor C \eta_i \rfloor$,
$\lfloor C \eta_0 \rfloor$ is paired with the nearest-integer threshold
$T = (1 + \sum_{i=1}^k X_i) / 2$, all standing and local hypotheses ($\mathbb{Q}$-linear
independence, $C = X_0^k > 0$, Lovász-reduced basis, $l(\mathcal{L}, y) \ge c_1$, and
$c_1^2 \ge T^2 + S$) can hold while both stated conclusions fail simultaneously. -/
theorem exists_counterexample_floor_lll_half_threshold :
    ∃ (η₀ : ℝ) (η : Fin 1 → ℝ) (x : Fin 1 → ℤ) (X : Fin 1 → ℝ) (C c₁ c₃ c₄ H : ℝ),
      LinearIndependent ℚ ![η₀, η 0] ∧
      0 < C ∧ C = X 0 ^ 1 ∧ 0 < c₁ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      (∀ j : Fin 1, |(x j : ℝ)| ≤ X j) ∧
      |η₀ + ∑ j : Fin 1, (x j : ℝ) * η j| ≤ c₃ * Real.exp (-c₄ * H) ∧
      LinearIndependent ℝ (approxLatticeVec (by decide : 1 ≤ 1) fun j ↦ ⌊C * η j⌋) ∧
      IsLovaszReduced (3 / 4) (approxLatticeVec (by decide : 1 ≤ 1) fun j ↦ ⌊C * η j⌋) ∧
      c₁ ≤ latticeMinDist (approxLatticeVec (by decide : 1 ≤ 1) fun j ↦ ⌊C * η j⌋)
        (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm fun i : Fin 1 ↦
          if i.1 = 0 then -((⌊C * η₀⌋ : ℤ) : ℝ) else 0) ∧
      ((1 + ∑ j : Fin 1, X j) / 2) ^ 2 +
          (∑ j : Fin 0, X ⟨j.1, by omega⟩ ^ 2) ≤ c₁ ^ 2 ∧
      (x 0 : ℝ) ≠ -((⌊C * η₀⌋ : ℝ) / (⌊C * η 0⌋ : ℝ)) ∧
      ¬ (H ≤ (Real.log (C * c₃) - Real.log
          (Real.sqrt (c₁ ^ 2 - ∑ j : Fin 0, X ⟨j.1, by omega⟩ ^ 2) -
            (1 + ∑ j : Fin 1, X j) / 2)) / c₄) := by
  let s2 := Real.sqrt 2; let s3 := Real.sqrt 3
  let η₀ : ℝ := -19 / 2 - (4613 / 20000) * s3
  let η : Fin 1 → ℝ := fun _ ↦ (7 / 2) * s2
  have hs2_lo : (9899494 : ℝ) / 7000000 < s2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hs2_hi : s2 < (9899495 : ℝ) / 7000000 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hs3_lo : (1732050 : ℝ) / 1000000 < s3 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hs3_hi : s3 < (1732052 : ℝ) / 1000000 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hf1 : ⌊(2 : ℝ) * η 0⌋ = 9 := Int.floor_eq_iff.mpr ⟨by dsimp [η]; linarith,
    by dsimp [η]; linarith⟩
  have hf0 : ⌊(2 : ℝ) * η₀⌋ = -20 := Int.floor_eq_iff.mpr ⟨by dsimp [η₀]; linarith,
    by dsimp [η₀]; linarith⟩
  have hexp : (1 : ℝ) / 200000 ≤ Real.exp (-10) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3)]
    have h30 : (2 / 3 : ℝ) ^ 30 ≤ Real.exp (-1 / 3) ^ 30 := pow_le_pow_left₀ (by norm_num) h1 30
    rw [← Real.exp_nat_mul, show (30 : ℕ) * (-1 / 3 : ℝ) = -10 by norm_num] at h30
    exact (by norm_num : (1 : ℝ) / 200000 ≤ (2 / 3) ^ 30).trans h30
  have hform : |η₀ + ∑ j : Fin 1, ((2 : ℤ) : ℝ) * η j| ≤ 1 * Real.exp (-1 * 10) := by
    simp only [Fin.sum_univ_one, Int.cast_ofNat, one_mul, neg_mul]
    exact (abs_le.mpr ⟨by dsimp [η₀, η]; linarith, by dsimp [η₀, η]; linarith⟩).trans hexp
  set b := approxLatticeVec (by decide : 1 ≤ 1) fun j ↦ ⌊(2 : ℝ) * η j⌋
  set y : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun i : Fin 1 ↦
    if i.1 = 0 then -((⌊(2 : ℝ) * η₀⌋ : ℤ) : ℝ) else 0
  have hlin_b : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc
    simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0
    have hb0 := approxLatticeVec_apply_last (by decide : 1 ≤ 1) (fun j ↦ ⌊(2 : ℝ) * η j⌋) 0
    change _ = ((⌊(2 : ℝ) * η 0⌋ : ℤ) : ℝ) at hb0; rw [hf1] at hb0
    exact (mul_eq_zero.mp (hb0 ▸ h0)).resolve_right (by norm_num)
  have hmin : (2 : ℝ) ≤ latticeMinDist b y := by
    have hy : y ∉ latticeSpan b := by
      rintro ⟨z, hz⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
      have hy0 : y 0 = 20 := by
        change (if (0 : ℕ) = 0 then -((⌊(2 : ℝ) * η₀⌋ : ℤ) : ℝ) else 0) = 20
        rw [hf0]; norm_num
      have hb0 := approxLatticeVec_apply_last (by decide : 1 ≤ 1) (fun j ↦ ⌊(2 : ℝ) * η j⌋) 0
      simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul] at h0
      rw [hy0, show b 0 0 = 9 by simpa [b, hf1] using hb0] at h0
      have hz0 : (20 : ℤ) = z 0 * 9 := by exact_mod_cast h0
      omega
    rw [latticeMinDist, ite_eq_right hy]
    refine le_ciInf fun z ↦ ?_
    have hnsq := approxLattice_norm_sq (by decide : 1 ≤ 1) (fun j ↦ ⌊(2 : ℝ) * η j⌋)
      ⌊(2 : ℝ) * η₀⌋ z
    change ‖(∑ j : Fin 1, (z j : ℝ) • b j) - y‖ ^ 2 = _ at hnsq
    have hempty : (∑ j : Fin (1 - 1), (z ⟨j.1, by omega⟩ : ℝ) ^ 2) = 0 :=
      sum_eq_zero fun j _ ↦ Fin.elim0 j
    have hz_sq : (4 : ℤ) ≤ (-20 + z 0 * 9) ^ 2 := by
      rcases le_or_gt (z 0) 2 with hz | hz <;> nlinarith
    have h4 : (2 : ℝ) ^ 2 ≤ ‖(∑ j : Fin 1, (z j : ℝ) • b j) - y‖ ^ 2 := by
      rw [hnsq, hempty, zero_add, Fin.sum_univ_one, hf0, hf1]
      exact_mod_cast hz_sq
    exact le_of_sq_le_sq h4 (norm_nonneg _)
  have hnot_H : ¬ ((10 : ℝ) ≤ (Real.log (2 * 1) - Real.log
      (Real.sqrt (2 ^ 2 - ∑ j : Fin 0, (2 : ℝ) ^ 2) -
        (1 + ∑ _ : Fin 1, (2 : ℝ)) / 2)) / 1) := by
    simp only [Finset.univ_eq_empty, sum_empty, sub_zero, Fin.sum_univ_one, div_one, mul_one]
    rw [show Real.sqrt ((2 : ℝ) ^ 2) = 2 from Real.sqrt_sq (by norm_num),
      show (2 : ℝ) - (1 + 2) / 2 = 2⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨η₀, η, fun _ ↦ 2, fun _ ↦ 2, 2, 2, 1, 1, 10, linearIndependent_counterexample_etas,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num,
    hform, hlin_b, ⟨fun _ _ h ↦ absurd h (by omega), fun _ h ↦ absurd h (by omega)⟩,
    hmin, by norm_num, by rw [hf0, hf1]; norm_num, hnot_H⟩

end Papers.arxiv_2311_13047

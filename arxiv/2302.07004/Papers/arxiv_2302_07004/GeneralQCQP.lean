module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola, "On
   global solvability of a class of possibly nonconvex QCQP problems in Hilbert spaces",
   arXiv:2302.07004 (v1), https://arxiv.org/abs/2302.07004. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_07004.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Convex.Cone.Alternative
import Papers.arxiv_2302_07004.HilbertSeparation

/-!
# Generalized S-Lemma and Global Minima Characterization for General QCQP Problems

This module formalizes the Jakubovich S-lemma, Dines' two-quadratic convexity theorem, the
generalized S-lemma in real Hilbert spaces, and the Fritz-John and Karush-Kuhn-Tucker (KKT)
characterizations of global minima for general (possibly nonconvex) quadratically constrained
quadratic programming (QCQP) problems from Sections 2 and 3 of Bednarczuk and Bruccola
(`arXiv:2302.07004v1`) under standard Lean axioms.

First, for any real vector space `W` and any two bilinear forms `B₀, B₁` on `W`, we prove Dines'
convexity theorem (`convex_range_pair_bilinear_diag`) asserting that the joint range of
`w ↦ (B₀ w w, B₁ w w)` in `ℝ²` is convex. Via homogenization on `H × ℝ` and finite-dimensional
proper hyperplane separation, we derive both the Jakubovich S-lemma on real inner product spaces
(`jakubovich_s_lemma_hilbert`) and on `ℝⁿ` (`jakubovich_s_lemma`), as well as unconditional
convexity of the generalized image set of any pair of quadratic functionals
(`convex_generalizedImageSet_pair_quadFunctional`).

Second, for finite collections of functionals `f : Fin (m + 1) → α → ℝ` whose generalized image set
`generalizedImageSet f` is convex, we establish the generalized theorem of the alternative
(`generalized_s_lemma_of_convex_gis`) and its Hilbert-space specialization to self-adjoint
quadratic functionals (`generalized_s_lemma_hilbert`).

Third, for general `QCQPProblem H m`, we prove necessity of the Fritz-John conditions under
convexity of `Ω₀(x*)` (`QCQPProblem.isFritzJohnPoint_of_isGlobalMin`), positivity of the objective
multiplier `γ₀` under Slater's condition
(`QCQPProblem.pos_of_isFritzJohnMultiplier_of_hasSlaterPoint`,
`QCQPProblem.isKKTPoint_of_isFritzJohnPoint`), necessity and sufficiency of the KKT conditions
(`QCQPProblem.isKKTPoint_of_isGlobalMin`, `QCQPProblem.isGlobalMin_of_isKKTPoint`,
`QCQPProblem.isGlobalMin_iff_isKKTPoint`, `QCQPProblem.exists_isGlobalMin_and_isKKTPoint`), and
automatic nontriviality `γ ≠ 0` of KKT multipliers when the objective quadratic form is nonconvex
(`QCQPProblem.ne_zero_of_isKKTMultiplier_of_not_isNonnegQuadForm`).

Finally, we formalize the convex QCQP and single-constraint (`m = 1`) QCQP applications
(`QCQPProblem.convex_omega0_of_convex`, `QCQPProblem.convex_qcqp_isFritzJohnPoint_of_isGlobalMin`,
`QCQPProblem.convex_qcqp_isGlobalMin_iff_isKKTPoint`, `QCQPProblem.convex_omega0_one_constraint`,
`QCQPProblem.one_constraint_isFritzJohnPoint_of_isGlobalMin`,
`QCQPProblem.one_constraint_isGlobalMin_iff_isKKTPoint`), the Slater-free local and global KKT
necessity and equivalence for convex quadratic programming with linear constraints
(`QCQPProblem.linear_constraints_exists_kkt_stationarity_of_isLocalMinOn`,
`QCQPProblem.convex_qp_isKKTPoint_of_isLocalMinOn`,
`QCQPProblem.convex_qp_isKKTPoint_of_isGlobalMin`,
`QCQPProblem.convex_qp_isGlobalMin_iff_isKKTPoint`), and three-dimensional counterexamples
(`exists_qcqp_globalMin_slater_no_nonzero_kkt`, `exists_convex_qp_globalMin_no_nonzero_kkt`)
documenting why `γ = 0` must be permitted in KKT conditions when an unconstrained global minimizer
is strictly feasible.

## Main declarations

* `convex_range_pair_bilinear_diag` — Dines' convexity theorem for the joint diagonal range of two
  bilinear forms on an arbitrary real vector space.
* `jakubovich_s_lemma_hilbert`, `jakubovich_s_lemma` — Jakubovich S-lemma on real inner product
  spaces and on `EuclideanSpace ℝ (Fin n)`.
* `convex_generalizedImageSet_pair_quadFunctional` — convexity of `generalizedImageSet` for any
  pair of quadratic functionals on a real inner product space.
* `generalized_s_lemma_of_convex_gis`, `generalized_s_lemma_hilbert` — generalized S-lemma
  exclusive-or alternative under convexity of `generalizedImageSet`.
* `QCQPProblem.isFritzJohnPoint_of_isGlobalMin` — Fritz-John necessary global optimality conditions
  under convexity of `P.omega0 xStar`.
* `QCQPProblem.pos_of_isFritzJohnMultiplier_of_hasSlaterPoint`,
  `QCQPProblem.isKKTPoint_of_isFritzJohnPoint` — upgrade from Fritz-John multipliers to KKT
  multipliers under `P.HasSlaterPoint`.
* `QCQPProblem.isKKTPoint_of_isGlobalMin`, `QCQPProblem.isGlobalMin_of_isKKTPoint`,
  `QCQPProblem.isGlobalMin_iff_isKKTPoint`, `QCQPProblem.exists_isGlobalMin_and_isKKTPoint` — KKT
  characterization of global minimizers for general QCQP problems.
* `QCQPProblem.ne_zero_of_isKKTMultiplier_of_not_isNonnegQuadForm` — every KKT multiplier vector is
  nonzero when `P.quadObj` does not define a nonnegative quadratic form.
* `QCQPProblem.convex_omega0_of_convex`,
  `QCQPProblem.convex_qcqp_isFritzJohnPoint_of_isGlobalMin`,
  `QCQPProblem.convex_qcqp_isGlobalMin_iff_isKKTPoint` — convexity of `Ω₀` and optimality
  characterizations for convex QCQP problems.
* `QCQPProblem.convex_omega0_one_constraint`,
  `QCQPProblem.one_constraint_isFritzJohnPoint_of_isGlobalMin`,
  `QCQPProblem.one_constraint_isGlobalMin_iff_isKKTPoint` — unconditional convexity of `Ω₀` and
  optimality characterizations for single-constraint (`m = 1`) QCQP problems.
* `QCQPProblem.linear_constraints_exists_kkt_stationarity_of_isLocalMinOn`,
  `QCQPProblem.convex_qp_isKKTPoint_of_isLocalMinOn`,
  `QCQPProblem.convex_qp_isGlobalMin_iff_isKKTPoint` — Slater-free KKT necessity and global
  optimality equivalence for convex QP problems with linear constraints.
* `exists_qcqp_globalMin_slater_no_nonzero_kkt`, `exists_convex_qp_globalMin_no_nonzero_kkt` —
  concrete QCQP and convex QP examples on `ℝ³`
  satisfying `PreliminaryAssumption`, `IsPosQuadForm`, convexity of `Ω₀(0)`, and `HasSlaterPoint`
  whose global minimizer `0` admits `γ = 0` as its unique KKT multiplier.

## Source correspondence

* Theorem 1 (`\label{Slemma}`, Section 2.1): `convex_range_pair_bilinear_diag`,
  `jakubovich_s_lemma_hilbert`, `jakubovich_s_lemma`.
* Theorem 7 (`\label{th:shilbert}`, Section 3): `generalized_s_lemma_of_convex_gis`,
  `generalized_s_lemma_hilbert`.
* Theorem 8 (`\label{globalminchar}`, Equations `\label{fritzjohn}`, Section 3):
  `QCQPProblem.isFritzJohnPoint_of_isGlobalMin`,
  `QCQPProblem.isKKTPoint_of_isGlobalMin`, `QCQPProblem.isGlobalMin_of_isKKTPoint`,
  `QCQPProblem.isGlobalMin_iff_isKKTPoint`, `QCQPProblem.exists_isGlobalMin_and_isKKTPoint`,
  `QCQPProblem.ne_zero_of_isKKTMultiplier_of_not_isNonnegQuadForm`.
* Example 9 (Section 3): `QCQPProblem.convex_omega0_of_convex`,
  `QCQPProblem.convex_qcqp_isFritzJohnPoint_of_isGlobalMin`,
  `QCQPProblem.convex_qcqp_isGlobalMin_iff_isKKTPoint`.
* Example 10 (Section 3): `convex_generalizedImageSet_pair_quadFunctional`,
  `QCQPProblem.convex_omega0_one_constraint`,
  `QCQPProblem.one_constraint_isFritzJohnPoint_of_isGlobalMin`,
  `QCQPProblem.one_constraint_isGlobalMin_iff_isKKTPoint`.
* Remark 2 (Section 3): `QCQPProblem.pos_of_isFritzJohnMultiplier_of_hasSlaterPoint`,
  `QCQPProblem.isKKTPoint_of_isFritzJohnPoint`, `QCQPProblem.isKKTMultiplier_of_convex_qp`,
  `QCQPProblem.isGlobalMin_of_convex_qp`,
  `QCQPProblem.linear_constraints_exists_kkt_stationarity_of_isLocalMinOn`,
  `QCQPProblem.convex_qp_isKKTPoint_of_isLocalMinOn`,
  `QCQPProblem.convex_qp_isKKTPoint_of_isGlobalMin`,
  `QCQPProblem.convex_qp_isGlobalMin_iff_isKKTPoint`.

## Formalization Notes

* **Theorem 8 (`\label{globalminchar}`, Equation `\label{kkt}`), Examples 9–10, and Remark 2,
  `arXiv:2302.07004v1`**: In Section 3, the KKT multiplier condition writes
  `γ ∈ ℝ^m_+ \ {0}` (and `γ₁ > 0` in Example 10), whereas `\label{kkt0}` in Section 1 allows
  `γ ∈ ℝ^m_+` including `γ = 0`. When an unconstrained global minimizer `x*` of `J` satisfies
  strict inequality `f_k(x*) < 0` on all constraints, complementarity `γ_k f_k(x*) = 0` forces
  `γ = 0`, even when `PreliminaryAssumption`, `IsPosQuadForm` of `A_J`, convexity of `Ω₀(x*)`, and
  Slater's condition all hold (`exists_qcqp_globalMin_slater_no_nonzero_kkt`,
  `exists_convex_qp_globalMin_no_nonzero_kkt`). Accordingly, `QCQPProblem.IsKKTMultiplier` allows
  `γ = 0` as in `\label{kkt0}`, while
  `QCQPProblem.ne_zero_of_isKKTMultiplier_of_not_isNonnegQuadForm` establishes `γ ≠ 0` whenever the
  objective quadratic form is nonconvex.
-/

public section

noncomputable section

open scoped InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2302_07004

/-! ### Dines' convexity theorem, Jakubovich S-lemma, and two-quadratic GIS convexity -/

private def hopfMap (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2)

private lemma mem_range_hopfMap_iff {q : ℝ × ℝ × ℝ} :
    q ∈ Set.range hopfMap ↔ 0 ≤ q.1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = q.1 ^ 2 := by
  rcases q with ⟨r, u, v⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hxy⟩
    simp only [hopfMap, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl, rfl⟩
    exact ⟨by positivity, by ring⟩
  · rintro ⟨hr, huv⟩
    have hu_sq : u ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg v]
    have hadd : 0 ≤ (r + u) / 2 := by nlinarith
    have hsub : 0 ≤ (r - u) / 2 := by nlinarith
    let s : ℝ := if 0 ≤ v then 1 else -1
    have hs_sq : s ^ 2 = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    let x : ℝ := √((r + u) / 2)
    let y : ℝ := s * √((r - u) / 2)
    have hx_sq : x ^ 2 = (r + u) / 2 := Real.sq_sqrt hadd
    have hy_sq : y ^ 2 = (r - u) / 2 := by
      dsimp [y]
      rw [mul_pow, hs_sq, one_mul, Real.sq_sqrt hsub]
    have hxy_sq : (2 * x * y) ^ 2 = v ^ 2 := by
      calc
        (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
        _ = 4 * ((r + u) / 2) * ((r - u) / 2) := by rw [hx_sq, hy_sq]
        _ = r ^ 2 - u ^ 2 := by ring
        _ = v ^ 2 := by linarith
    refine ⟨(x, y), ?_⟩
    simp only [hopfMap, Prod.mk.injEq]
    refine ⟨by linarith, by linarith, ?_⟩
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hrt_nn : 0 ≤ √((r - u) / 2) := Real.sqrt_nonneg _
    dsimp [y, s] at hxy_sq ⊢
    split_ifs at hxy_sq ⊢ with hv
    · have hprod_nn : 0 ≤ 2 * x * (1 * √((r - u) / 2)) := by positivity
      nlinarith
    · have hprod_np : 2 * x * (-1 * √((r - u) / 2)) ≤ 0 := by nlinarith
      nlinarith

private lemma exists_nonzero_ortho_pair_r3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ∃ d : ℝ × ℝ × ℝ, d ≠ (0, 0, 0) ∧
      a₁ * d.1 + a₂ * d.2.1 + a₃ * d.2.2 = 0 ∧
      b₁ * d.1 + b₂ * d.2.1 + b₃ * d.2.2 = 0 := by
  let c : ℝ × ℝ × ℝ := (a₂ * b₃ - a₃ * b₂, a₃ * b₁ - a₁ * b₃, a₁ * b₂ - a₂ * b₁)
  rcases ne_or_eq c (0, 0, 0) with hc | hc
  · exact ⟨c, hc, by dsimp [c]; ring, by dsimp [c]; ring⟩
  · have hc₃ : a₁ * b₂ - a₂ * b₁ = 0 := congrArg (fun p ↦ p.2.2) hc
    by_cases ha : a₁ = 0 ∧ a₂ = 0
    · by_cases hb : b₁ = 0 ∧ b₂ = 0
      · exact ⟨(1, 0, 0), by simp, by simp [ha.1], by simp [hb.1]⟩
      · refine ⟨(-b₂, b₁, 0), ?_, by simp [ha.1, ha.2], by ring⟩
        intro h0
        simp only [Prod.mk.injEq, neg_eq_zero] at h0
        exact hb ⟨h0.2.1, h0.1⟩
    · refine ⟨(-a₂, a₁, 0), ?_, by ring, by linarith [hc₃]⟩
      intro h0
      simp only [Prod.mk.injEq, neg_eq_zero] at h0
      exact ha ⟨h0.2.1, h0.1⟩

private lemma exists_ray_mem_range_hopfMap_of_neg {r u v : ℝ} (hr : 0 ≤ r)
    (huv : u ^ 2 + v ^ 2 ≤ r ^ 2) {d₁ d₂ d₃ : ℝ} (hd₁ : d₁ < 0) :
    ∃ t : ℝ, (r + t * d₁, u + t * d₂, v + t * d₃) ∈ Set.range hopfMap := by
  have hd₁_pos : 0 < -d₁ := neg_pos.mpr hd₁
  let t₀ : ℝ := r / -d₁
  have ht₀_nn : 0 ≤ t₀ := div_nonneg hr hd₁_pos.le
  have ht₀_eq : r + t₀ * d₁ = 0 := by
    have hmul : t₀ * -d₁ = r := div_mul_cancel₀ r (ne_of_gt hd₁_pos)
    linarith
  let P : ℝ → ℝ := fun t ↦ (r + t * d₁) ^ 2 - (u + t * d₂) ^ 2 - (v + t * d₃) ^ 2
  have hP0 : 0 ≤ P 0 := by
    dsimp [P]
    linarith
  have hPt₀ : P t₀ ≤ 0 := by
    dsimp [P]
    rw [ht₀_eq]
    nlinarith [sq_nonneg (u + t₀ * d₂), sq_nonneg (v + t₀ * d₃)]
  have hcont : ContinuousOn P (Set.Icc 0 t₀) := by
    dsimp [P]
    fun_prop
  have hmem : (0 : ℝ) ∈ P '' Set.Icc 0 t₀ := intermediate_value_Icc' ht₀_nn hcont ⟨hPt₀, hP0⟩
  obtain ⟨t, ⟨_, htt₀⟩, htP⟩ := hmem
  refine ⟨t, mem_range_hopfMap_iff.mpr ⟨?_, ?_⟩⟩
  · have hmul : t * -d₁ ≤ t₀ * -d₁ := mul_le_mul_of_nonneg_right htt₀ hd₁_pos.le
    linarith
  · dsimp [P] at htP
    linarith

private lemma exists_ray_mem_range_hopfMap {r u v : ℝ} (hr : 0 ≤ r)
    (huv : u ^ 2 + v ^ 2 ≤ r ^ 2) {d : ℝ × ℝ × ℝ} (hd : d ≠ (0, 0, 0)) :
    ∃ t : ℝ, (r + t * d.1, u + t * d.2.1, v + t * d.2.2) ∈ Set.range hopfMap := by
  rcases lt_trichotomy d.1 0 with hd₁ | hd₁ | hd₁
  · exact exists_ray_mem_range_hopfMap_of_neg hr huv hd₁
  · have hd₂₃ : d.2.1 ≠ 0 ∨ d.2.2 ≠ 0 := by
      by_contra! h0
      exact hd (Prod.ext hd₁ (Prod.ext h0.1 h0.2))
    let α : ℝ := d.2.1 ^ 2 + d.2.2 ^ 2
    have hα_pos : 0 < α := by
      rcases hd₂₃ with h₂ | h₃
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₂) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₃)
    let β : ℝ := u * d.2.1 + v * d.2.2
    let C : ℝ := r ^ 2 - u ^ 2 - v ^ 2
    have hC_nn : 0 ≤ C := by dsimp [C]; linarith
    let disc : ℝ := β ^ 2 + α * C
    have hdisc_nn : 0 ≤ disc := by positivity
    let t : ℝ := (-β + √disc) / α
    have hlin : α * t + β = √disc := by
      dsimp [t]
      rw [mul_div_cancel₀ _ (ne_of_gt hα_pos)]
      ring
    have hsq : (α * t + β) ^ 2 = β ^ 2 + α * C := by
      rw [hlin, Real.sq_sqrt hdisc_nn]
    have hquad : α * t ^ 2 + 2 * β * t - C = 0 := by
      have hmul : α * (α * t ^ 2 + 2 * β * t - C) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hα_pos)
    refine ⟨t, mem_range_hopfMap_iff.mpr ⟨by simp [hd₁, hr], ?_⟩⟩
    simp only [hd₁, mul_zero, add_zero]
    dsimp [α, β, C] at hquad
    linarith
  · obtain ⟨t, ht⟩ := exists_ray_mem_range_hopfMap_of_neg hr huv (d₁ := -d.1) (d₂ := -d.2.1)
      (d₃ := -d.2.2) (neg_lt_zero.mpr hd₁)
    refine ⟨-t, ?_⟩
    simpa [neg_mul, mul_neg] using ht

/-- Dines' convexity theorem: for any real vector space `W` and any two bilinear maps
`B₀ B₁ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ`, the joint range of the associated quadratic forms
`w ↦ (B₀ w w, B₁ w w)` in `EuclideanSpace ℝ (Fin 2)` is convex. -/
theorem convex_range_pair_bilinear_diag {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B₀ B₁ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    Convex ℝ (Set.range (fun w : W ↦ WithLp.toLp 2 ![B₀ w w, B₁ w w])) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ a b ha hb _
  let a₁ : ℝ := (B₀ w₁ w₁ + B₀ w₂ w₂) / 2
  let a₂ : ℝ := (B₀ w₁ w₁ - B₀ w₂ w₂) / 2
  let a₃ : ℝ := (B₀ w₁ w₂ + B₀ w₂ w₁) / 2
  let b₁ : ℝ := (B₁ w₁ w₁ + B₁ w₂ w₂) / 2
  let b₂ : ℝ := (B₁ w₁ w₁ - B₁ w₂ w₂) / 2
  let b₃ : ℝ := (B₁ w₁ w₂ + B₁ w₂ w₁) / 2
  obtain ⟨d, hd_ne, hd_a, hd_b⟩ := exists_nonzero_ortho_pair_r3 a₁ a₂ a₃ b₁ b₂ b₃
  have hr : 0 ≤ a + b := add_nonneg ha hb
  have huv : (a - b) ^ 2 + (0 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  obtain ⟨t, ⟨x, y⟩, hxy⟩ := exists_ray_mem_range_hopfMap hr huv hd_ne
  simp only [hopfMap, Prod.mk.injEq, zero_add] at hxy
  rcases hxy with ⟨hxy₁, hxy₂, hxy₃⟩
  refine ⟨x • w₁ + y • w₂, ?_⟩
  ext k
  fin_cases k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    calc
      x * (x * B₀ w₁ w₁ + y * B₀ w₂ w₁) + y * (x * B₀ w₁ w₂ + y * B₀ w₂ w₂) =
          a₁ * (x ^ 2 + y ^ 2) + a₂ * (x ^ 2 - y ^ 2) + a₃ * (2 * x * y) := by
        dsimp [a₁, a₂, a₃]
        ring
      _ = a₁ * (a + b + t * d.1) + a₂ * (a - b + t * d.2.1) + a₃ * (t * d.2.2) := by
        rw [hxy₁, hxy₂, hxy₃]
      _ = (a₁ * (a + b) + a₂ * (a - b)) + t * (a₁ * d.1 + a₂ * d.2.1 + a₃ * d.2.2) := by ring
      _ = a * B₀ w₁ w₁ + b * B₀ w₂ w₂ := by
        rw [hd_a, mul_zero, add_zero]
        dsimp [a₁, a₂]
        ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    calc
      x * (x * B₁ w₁ w₁ + y * B₁ w₂ w₁) + y * (x * B₁ w₁ w₂ + y * B₁ w₂ w₂) =
          b₁ * (x ^ 2 + y ^ 2) + b₂ * (x ^ 2 - y ^ 2) + b₃ * (2 * x * y) := by
        dsimp [b₁, b₂, b₃]
        ring
      _ = b₁ * (a + b + t * d.1) + b₂ * (a - b + t * d.2.1) + b₃ * (t * d.2.2) := by
        rw [hxy₁, hxy₂, hxy₃]
      _ = (b₁ * (a + b) + b₂ * (a - b)) + t * (b₁ * d.1 + b₂ * d.2.1 + b₃ * d.2.2) := by ring
      _ = a * B₁ w₁ w₁ + b * B₁ w₂ w₂ := by
        rw [hd_b, mul_zero, add_zero]
        dsimp [b₁, b₂]
        ring

private lemma euclidean_inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = ∑ k : Fin n, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

private lemma mem_posOrthant_and_nonneg_of_neg_strictPosOrthant_le {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (h : ∀ z ∈ -strictPosOrthant n, ⟪a, z⟫_ℝ ≤ β) :
    a ∈ posOrthant n ∧ 0 ≤ β := by
  have hβ : 0 ≤ β := by
    by_contra hβ_neg
    push Not at hβ_neg
    let S : ℝ := ∑ k : Fin n, |a k| + 1
    have hS_pos : 0 < S := by positivity
    let ε : ℝ := -β / (2 * S)
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hβ_neg) (by positivity)
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ -ε)
    have hz : z ∈ -strictPosOrthant n := by
      rw [Set.mem_neg, mem_strictPosOrthant_iff]
      intro k
      simpa [z] using hε_pos
    have hle := h z hz
    rw [euclidean_inner_eq_sum] at hle
    have hsum_le : ∑ k : Fin n, a k ≤ S := by
      have habs : ∑ k : Fin n, a k ≤ ∑ k : Fin n, |a k| :=
        Finset.sum_le_sum fun k _ ↦ le_abs_self (a k)
      dsimp [S]
      linarith
    have hval : ∑ k : Fin n, a k * z k = -ε * ∑ k : Fin n, a k := by
      calc
        ∑ k : Fin n, a k * z k = ∑ k : Fin n, -ε * a k :=
          Finset.sum_congr rfl fun k _ ↦ by simp [z, mul_comm]
        _ = -ε * ∑ k : Fin n, a k := (Finset.mul_sum _ _ _).symm
    have hmul : -ε * S ≤ -ε * ∑ k : Fin n, a k := by nlinarith
    have hεS : -ε * S = β / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt hS_pos]
    linarith
  refine ⟨mem_posOrthant_iff.mpr fun j ↦ ?_, hβ⟩
  by_contra haj
  push Not at haj
  let S : ℝ := ∑ k ∈ Finset.univ.erase j, |a k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg (a k)
  let t : ℝ := (β + S + 1) / -a j
  have ht_pos : 0 < t := div_pos (by linarith) (neg_pos.mpr haj)
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ if k = j then -t else -1)
  have hz : z ∈ -strictPosOrthant n := by
    rw [Set.mem_neg, mem_strictPosOrthant_iff]
    intro k
    dsimp [z]
    split_ifs
    · linarith
    · norm_num
  have hle := h z hz
  rw [euclidean_inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hle
  have hj_val : a j * z j = β + S + 1 := by
    dsimp [z, t]
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
    have hne : -a j ≠ 0 := ne_of_gt (neg_pos.mpr haj)
    calc
      a j * -((β + S + 1) / -a j) = -a j * ((β + S + 1) / -a j) := by ring
      _ = β + S + 1 := mul_div_cancel₀ (β + S + 1) hne
  have herase : -S ≤ ∑ k ∈ Finset.univ.erase j, a k * z k := by
    have hterm : ∀ k ∈ Finset.univ.erase j, -|a k| ≤ a k * z k := by
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hzk : z k = -1 := by simp [z, hkj]
      rw [hzk, mul_neg_one, neg_le_neg_iff]
      exact le_abs_self (a k)
    simpa [S, Finset.sum_neg_distrib] using Finset.sum_le_sum hterm
  linarith

private def homogBilin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (b : H) (c : ℝ) : (H × ℝ) →ₗ[ℝ] (H × ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun v := ⟪u.1, A v.1⟫_ℝ + u.2 * ⟪b, v.1⟫_ℝ + v.2 * ⟪b, u.1⟫_ℝ + c * u.2 * v.2
      map_add' v₁ v₂ := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right]
        ring
      map_smul' r v := by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_right, smul_eq_mul,
          RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.add_apply]
    ring
  map_smul' r u := by
    apply LinearMap.ext
    intro v
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, inner_smul_right, smul_eq_mul,
      LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    ring

private lemma homogBilin_diag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) (t : ℝ) :
    homogBilin A b c (x, t) (x, t) = ⟪x, A x⟫_ℝ + 2 * t * ⟪b, x⟫_ℝ + c * t ^ 2 := by
  dsimp [homogBilin]
  ring

private lemma homogBilin_diag_eq_sq_mul_quadFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →L[ℝ] H) (b : H) (c : ℝ) (x : H) {t : ℝ} (ht : t ≠ 0) :
    homogBilin A b c (x, t) (x, t) = t ^ 2 * quadFunctional A b c (t⁻¹ • x) := by
  have ht_inv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  simp only [homogBilin_diag, quadFunctional_apply, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (-(t * t⁻¹ + 1) * ⟪x, A x⟫_ℝ - 2 * t * ⟪b, x⟫_ℝ) * ht_inv

private lemma exists_nonneg_combo_of_not_exists_neg_pair_quadFunctional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A₀ A₁ : H →L[ℝ] H) (b₀ b₁ : H) (c₀ c₁ : ℝ)
    (hIncons : ¬ ∃ x : H, quadFunctional A₀ b₀ c₀ x < 0 ∧ quadFunctional A₁ b₁ c₁ x < 0) :
    ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ (μ₀ ≠ 0 ∨ μ₁ ≠ 0) ∧
      ∀ x : H, 0 ≤ μ₀ * quadFunctional A₀ b₀ c₀ x + μ₁ * quadFunctional A₁ b₁ c₁ x := by
  let B₀ := homogBilin A₀ b₀ c₀
  let B₁ := homogBilin A₁ b₁ c₁
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Set.range (fun w : H × ℝ ↦ WithLp.toLp 2 ![B₀ w w, B₁ w w])
  let N : Set (EuclideanSpace ℝ (Fin 2)) := -strictPosOrthant 2
  have hKne : K.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hKconv : Convex ℝ K := convex_range_pair_bilinear_diag B₀ B₁
  have hNne : N.Nonempty := (strictPosOrthant_nonempty 2).neg
  have hNconv : Convex ℝ N := (convex_strictPosOrthant 2).neg
  have hdisj : Disjoint N K := by
    rw [Set.disjoint_left]
    rintro _ hzN ⟨⟨x, t⟩, rfl⟩
    rw [Set.mem_neg, mem_strictPosOrthant_iff, Fin.forall_fin_two] at hzN
    have hB₀ : B₀ (x, t) (x, t) < 0 := by simpa using hzN.1
    have hB₁ : B₁ (x, t) (x, t) < 0 := by simpa using hzN.2
    rcases ne_or_eq t 0 with ht | rfl
    · have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      rw [homogBilin_diag_eq_sq_mul_quadFunctional A₀ b₀ c₀ x ht] at hB₀
      rw [homogBilin_diag_eq_sq_mul_quadFunctional A₁ b₁ c₁ x ht] at hB₁
      exact hIncons ⟨t⁻¹ • x, neg_of_mul_neg_right hB₀ htsq.le,
        neg_of_mul_neg_right hB₁ htsq.le⟩
    · let φ₀ : ℝ → ℝ := fun s ↦ ⟪x, A₀ x⟫_ℝ + 2 * s * ⟪b₀, x⟫_ℝ + c₀ * s ^ 2
      let φ₁ : ℝ → ℝ := fun s ↦ ⟪x, A₁ x⟫_ℝ + 2 * s * ⟪b₁, x⟫_ℝ + c₁ * s ^ 2
      have hφ₀_0 : φ₀ 0 < 0 := by simpa [B₀, homogBilin_diag, φ₀] using hB₀
      have hφ₁_0 : φ₁ 0 < 0 := by simpa [B₁, homogBilin_diag, φ₁] using hB₁
      have hcont₀ : Continuous φ₀ := by dsimp [φ₀]; fun_prop
      have hcont₁ : Continuous φ₁ := by dsimp [φ₁]; fun_prop
      have h_ev₀ : ∀ᶠ s : ℝ in 𝓝 0, φ₀ s < 0 :=
        hcont₀.tendsto 0 |>.eventually (gt_mem_nhds hφ₀_0)
      have h_ev₁ : ∀ᶠ s : ℝ in 𝓝 0, φ₁ s < 0 :=
        hcont₁.tendsto 0 |>.eventually (gt_mem_nhds hφ₁_0)
      obtain ⟨s, ⟨hs₀, hs₁⟩, hs_pos⟩ :=
        (((h_ev₀.and h_ev₁).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hssq : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have hsB₀ : s ^ 2 * quadFunctional A₀ b₀ c₀ (s⁻¹ • x) < 0 := by
        rw [← homogBilin_diag_eq_sq_mul_quadFunctional A₀ b₀ c₀ x hs_ne, homogBilin_diag]
        exact hs₀
      have hsB₁ : s ^ 2 * quadFunctional A₁ b₁ c₁ (s⁻¹ • x) < 0 := by
        rw [← homogBilin_diag_eq_sq_mul_quadFunctional A₁ b₁ c₁ x hs_ne, homogBilin_diag]
        exact hs₁
      exact hIncons ⟨s⁻¹ • x, neg_of_mul_neg_right hsB₀ hssq.le,
        neg_of_mul_neg_right hsB₁ hssq.le⟩
  have hdisj_ri : Disjoint (intrinsicInterior ℝ N) (intrinsicInterior ℝ K) :=
    hdisj.mono intrinsicInterior_subset intrinsicInterior_subset
  have hsep : ExistsProperSeparatingHyperplane N K :=
    (existsProperSeparatingHyperplane_iff_disjoint_intrinsicInterior
      hNne hKne hNconv hKconv).mpr hdisj_ri
  obtain ⟨μ, β, hμ_ne, hleN, hgeK, -⟩ :=
    exists_separatesProperly_le_ge (existsProperSeparatingHyperplane_iff.mp hsep)
  obtain ⟨hμ_pos, hβ_nn⟩ := mem_posOrthant_and_nonneg_of_neg_strictPosOrthant_le hleN
  rw [mem_posOrthant_iff] at hμ_pos
  have hμ_or : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := by
    by_contra! h0
    apply hμ_ne
    apply PiLp.ext
    intro k
    fin_cases k
    · simpa using h0.1
    · simpa using h0.2
  refine ⟨μ 0, μ 1, hμ_pos 0, hμ_pos 1, hμ_or, fun x ↦ ?_⟩
  have hyK : WithLp.toLp 2 ![B₀ (x, 1) (x, 1), B₁ (x, 1) (x, 1)] ∈ K := ⟨(x, 1), rfl⟩
  have hge := hβ_nn.trans (hgeK _ hyK)
  rw [euclidean_inner_eq_sum, Fin.sum_univ_two] at hge
  have h0 : B₀ (x, 1) (x, 1) = quadFunctional A₀ b₀ c₀ x := by
    simp [B₀, homogBilin_diag, quadFunctional_apply]
  have h1 : B₁ (x, 1) (x, 1) = quadFunctional A₁ b₁ c₁ x := by
    simp [B₁, homogBilin_diag, quadFunctional_apply]
  simpa [h0, h1] using hge

/-- Jakubovich S-lemma on a real inner product space `H`: given two quadratic functionals `f` and
`g` on `H` such that `g x₀ < 0` for some `x₀ : H`, there is no `x : H` with `f x < 0` and
`g x ≤ 0` if and only if there exists `γ ≥ 0` with `0 ≤ f x + γ * g x` for every `x : H`. -/
theorem jakubovich_s_lemma_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A_f A_g : H →L[ℝ] H) (b_f b_g : H) (c_f c_g : ℝ)
    (hSlater : ∃ x₀ : H, quadFunctional A_g b_g c_g x₀ < 0) :
    (¬ ∃ x : H, quadFunctional A_f b_f c_f x < 0 ∧ quadFunctional A_g b_g c_g x ≤ 0) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧
        ∀ x : H, 0 ≤ quadFunctional A_f b_f c_f x + γ * quadFunctional A_g b_g c_g x := by
  refine ⟨fun hno ↦ ?_, fun ⟨γ, hγ, hnn⟩ ⟨x, hfx, hgx⟩ ↦ ?_⟩
  · have hstrict :
        ¬ ∃ x : H, quadFunctional A_f b_f c_f x < 0 ∧ quadFunctional A_g b_g c_g x < 0 :=
      fun ⟨x, hfx, hgx⟩ ↦ hno ⟨x, hfx, hgx.le⟩
    obtain ⟨μ₀, μ₁, hμ₀, hμ₁, hμ_ne, hcomb⟩ :=
      exists_nonneg_combo_of_not_exists_neg_pair_quadFunctional A_f A_g b_f b_g c_f c_g hstrict
    obtain ⟨x₀, hx₀⟩ := hSlater
    have hμ₀_pos : 0 < μ₀ := by
      rcases hμ₀.eq_or_lt with rfl | hpos
      · have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁ (hμ_ne.resolve_left (by simp)).symm
        have hval := hcomb x₀
        nlinarith
      · exact hpos
    refine ⟨μ₁ / μ₀, div_nonneg hμ₁ hμ₀, fun x ↦ ?_⟩
    have hval := hcomb x
    have hdiv : 0 ≤ (μ₀ * quadFunctional A_f b_f c_f x + μ₁ * quadFunctional A_g b_g c_g x) / μ₀ :=
      div_nonneg hval hμ₀
    have heq :
        (μ₀ * quadFunctional A_f b_f c_f x + μ₁ * quadFunctional A_g b_g c_g x) / μ₀ =
          quadFunctional A_f b_f c_f x + (μ₁ / μ₀) * quadFunctional A_g b_g c_g x := by
      field_simp [ne_of_gt hμ₀_pos]
    rwa [heq] at hdiv
  · have hx := hnn x
    nlinarith

/-- Jakubovich S-lemma on `EuclideanSpace ℝ (Fin n)`: for two quadratic functionals `f` and `g` on
`ℝ^n` such that `g x₀ < 0` at some point `x₀`, the system `f x < 0 ∧ g x ≤ 0` has no solution if
and only if there exists `γ ≥ 0` with `0 ≤ f x + γ * g x` for all `x`. -/
theorem jakubovich_s_lemma {n : ℕ}
    (A_f A_g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b_f b_g : EuclideanSpace ℝ (Fin n)) (c_f c_g : ℝ)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ (Fin n), quadFunctional A_g b_g c_g x₀ < 0) :
    (¬ ∃ x : EuclideanSpace ℝ (Fin n),
        quadFunctional A_f b_f c_f x < 0 ∧ quadFunctional A_g b_g c_g x ≤ 0) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        0 ≤ quadFunctional A_f b_f c_f x + γ * quadFunctional A_g b_g c_g x :=
  jakubovich_s_lemma_hilbert A_f A_g b_f b_g c_f c_g hSlater

/-- For any real inner product space `H` and any pair of quadratic functionals on `H`, the
generalized image set `generalizedImageSet (fun k : Fin 2 ↦ quadFunctional (A k) (b k) (c k))` in
`EuclideanSpace ℝ (Fin 2)` is convex. -/
theorem convex_generalizedImageSet_pair_quadFunctional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Fin 2 → H →L[ℝ] H) (b : Fin 2 → H) (c : Fin 2 → ℝ) :
    Convex ℝ (generalizedImageSet (fun k : Fin 2 ↦ quadFunctional (A k) (b k) (c k))) := by
  intro v hv w hw a₀ b₀ ha₀ hb₀ hab
  rcases ha₀.eq_or_lt with rfl | ha₀_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hw
  rcases hb₀.eq_or_lt with rfl | hb₀_pos
  · rw [add_zero] at hab
    subst hab
    simpa using hv
  rw [mem_generalizedImageSet_iff] at hv hw ⊢
  obtain ⟨xv, hxv⟩ := hv
  obtain ⟨xw, hxw⟩ := hw
  let u : EuclideanSpace ℝ (Fin 2) := a₀ • v + b₀ • w
  by_contra hnot
  have hIncons : ¬ ∃ x : H,
      quadFunctional (A 0) (b 0) (c 0 - u 0) x < 0 ∧
        quadFunctional (A 1) (b 1) (c 1 - u 1) x < 0 := by
    rintro ⟨x, hx₀, hx₁⟩
    apply hnot
    refine ⟨x, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [quadFunctional_apply] at hx₀ ⊢
      linarith
    · simp only [quadFunctional_apply] at hx₁ ⊢
      linarith
  obtain ⟨μ₀, μ₁, hμ₀, hμ₁, hμ_ne, hcomb⟩ :=
    exists_nonneg_combo_of_not_exists_neg_pair_quadFunctional
      (A 0) (A 1) (b 0) (b 1) (c 0 - u 0) (c 1 - u 1) hIncons
  have h_at_v := hcomb xv
  have h_at_w := hcomb xw
  simp only [quadFunctional_apply] at hxv hxw h_at_v h_at_w
  have hv₀ := hxv 0
  have hv₁ := hxv 1
  have hw₀ := hxw 0
  have hw₁ := hxw 1
  have hu₀ : u 0 = a₀ * v 0 + b₀ * w 0 := by simp [u]
  have hu₁ : u 1 = a₀ * v 1 + b₀ * w 1 := by simp [u]
  let δ₀ : ℝ :=
    a₀ * (⟪xv, (A 0) xv⟫_ℝ + 2 * ⟪b 0, xv⟫_ℝ + c 0 - v 0) +
      b₀ * (⟪xw, (A 0) xw⟫_ℝ + 2 * ⟪b 0, xw⟫_ℝ + c 0 - w 0)
  let δ₁ : ℝ :=
    a₀ * (⟪xv, (A 1) xv⟫_ℝ + 2 * ⟪b 1, xv⟫_ℝ + c 1 - v 1) +
      b₀ * (⟪xw, (A 1) xw⟫_ℝ + 2 * ⟪b 1, xw⟫_ℝ + c 1 - w 1)
  have hδ₀_neg : δ₀ < 0 := by
    dsimp [δ₀]
    nlinarith
  have hδ₁_neg : δ₁ < 0 := by
    dsimp [δ₁]
    nlinarith
  have hsum_nn : 0 ≤ μ₀ * δ₀ + μ₁ * δ₁ := by
    have hlin :
        μ₀ * δ₀ + μ₁ * δ₁ =
          a₀ * (μ₀ * (⟪xv, (A 0) xv⟫_ℝ + 2 * ⟪b 0, xv⟫_ℝ + (c 0 - u 0)) +
              μ₁ * (⟪xv, (A 1) xv⟫_ℝ + 2 * ⟪b 1, xv⟫_ℝ + (c 1 - u 1))) +
            b₀ * (μ₀ * (⟪xw, (A 0) xw⟫_ℝ + 2 * ⟪b 0, xw⟫_ℝ + (c 0 - u 0)) +
              μ₁ * (⟪xw, (A 1) xw⟫_ℝ + 2 * ⟪b 1, xw⟫_ℝ + (c 1 - u 1))) := by
      dsimp [δ₀, δ₁]
      rw [hu₀, hu₁]
      linear_combination
        (μ₀ * (a₀ * v 0 + b₀ * w 0) + μ₁ * (a₀ * v 1 + b₀ * w 1)) * hab
    rw [hlin]
    nlinarith
  rcases hμ_ne with hμ₀_ne | hμ₁_ne
  · have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀ hμ₀_ne.symm
    nlinarith
  · have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁ hμ₁_ne.symm
    nlinarith

/-! ### Generalized S-lemma in Hilbert spaces -/

private lemma sum_neg_of_mem_posOrthant_diff_zero {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ posOrthant n \ {0})
    {v : Fin n → ℝ} (hv : ∀ k : Fin n, v k < 0) :
    ∑ k : Fin n, γ k * v k < 0 := by
  rcases hγ with ⟨hγ_pos, hγ_ne⟩
  rw [mem_posOrthant_iff] at hγ_pos
  have hex : ∃ k₀ : Fin n, γ k₀ ≠ 0 := by
    by_contra! hall
    apply hγ_ne
    ext k
    exact hall k
  obtain ⟨k₀, hk₀_ne⟩ := hex
  have hk₀_pos : 0 < γ k₀ := lt_of_le_of_ne (hγ_pos k₀) hk₀_ne.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hterm : γ k₀ * v k₀ < 0 := mul_neg_of_pos_of_neg hk₀_pos (hv k₀)
  have hrest : ∑ k ∈ Finset.univ.erase k₀, γ k * v k ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hγ_pos k) (hv k).le
  linarith

/-- Generalized theorem of the alternative for a finite family `f : Fin (m + 1) → α → ℝ` on a
nonempty domain `α`: whenever `generalizedImageSet f` is convex, exactly one of the strict
inequality system `∃ xBar, ∀ k, f k xBar < 0` and the nonzero nonnegative combination condition
`∃ γ ∈ posOrthant (m + 1) \ {0}, ∀ x, 0 ≤ ∑ k, γ k * f k x` holds. -/
theorem generalized_s_lemma_of_convex_gis {α : Type*} [Nonempty α] {m : ℕ}
    {f : Fin (m + 1) → α → ℝ} (hConv : Convex ℝ (generalizedImageSet f)) :
    Xor (∃ xBar : α, ∀ k : Fin (m + 1), f k xBar < 0)
      (∃ γ : EuclideanSpace ℝ (Fin (m + 1)),
        γ ∈ posOrthant (m + 1) \ {0} ∧ ∀ x : α, 0 ≤ ∑ k : Fin (m + 1), γ k * f k x) := by
  have hmut :
      ¬ ((∃ xBar : α, ∀ k : Fin (m + 1), f k xBar < 0) ∧
        (∃ γ : EuclideanSpace ℝ (Fin (m + 1)),
          γ ∈ posOrthant (m + 1) \ {0} ∧ ∀ x : α, 0 ≤ ∑ k : Fin (m + 1), γ k * f k x)) := by
    rintro ⟨⟨xBar, hxBar⟩, ⟨γ, hγ, hsum⟩⟩
    have hlt := sum_neg_of_mem_posOrthant_diff_zero hγ hxBar
    linarith [hsum xBar]
  rw [xor_def]
  by_cases hsys : ∃ xBar : α, ∀ k : Fin (m + 1), f k xBar < 0
  · exact Or.inl ⟨hsys, fun hcomb ↦ hmut ⟨hsys, hcomb⟩⟩
  · refine Or.inr ⟨?_, hsys⟩
    let Ω : Set (EuclideanSpace ℝ (Fin (m + 1))) := generalizedImageSet f
    let N : Set (EuclideanSpace ℝ (Fin (m + 1))) := -strictPosOrthant (m + 1)
    have hNne : N.Nonempty := (strictPosOrthant_nonempty (m + 1)).neg
    have hΩne : Ω.Nonempty := generalizedImageSet_nonempty f
    have hNconv : Convex ℝ N := (convex_strictPosOrthant (m + 1)).neg
    have hNopen : IsOpen N := (isOpen_strictPosOrthant (m + 1)).neg
    have hNaff : affineSpan ℝ N = ⊤ := hNopen.affineSpan_eq_top hNne
    have hΩaff : affineSpan ℝ Ω = ⊤ := affineSpan_generalizedImageSet f
    have hdisj : Disjoint N Ω := by
      rw [Set.disjoint_left]
      intro y hyN hyΩ
      rw [Set.mem_neg, mem_strictPosOrthant_iff] at hyN
      rw [mem_generalizedImageSet_iff] at hyΩ
      obtain ⟨x₀, hx₀⟩ := hyΩ
      refine hsys ⟨x₀, fun k ↦ (hx₀ k).trans ?_⟩
      have hk := hyN k
      simp only [PiLp.neg_apply, Left.neg_pos_iff] at hk
      exact hk
    have hsep : ExistsProperSeparatingHyperplane N Ω :=
      (existsProperSeparatingHyperplane_iff_disjoint_interior
        hNne hΩne hNconv hConv hNaff hΩaff).mpr
        (hdisj.mono interior_subset interior_subset)
    obtain ⟨γ, β, hγ_ne, hleN, hgeΩ, -⟩ :=
      exists_separatesProperly_le_ge (existsProperSeparatingHyperplane_iff.mp hsep)
    obtain ⟨hγ_pos, hβ_nn⟩ := mem_posOrthant_and_nonneg_of_neg_strictPosOrthant_le hleN
    refine ⟨γ, ⟨hγ_pos, hγ_ne⟩, fun x ↦ ?_⟩
    by_contra hneg
    push Not at hneg
    rw [mem_posOrthant_iff] at hγ_pos
    let S : ℝ := ∑ k : Fin (m + 1), γ k + 1
    have hS_pos : 0 < S :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ hγ_pos k) one_pos
    let ε : ℝ := -(∑ k : Fin (m + 1), γ k * f k x) / (2 * S)
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
    let y : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun k ↦ f k x + ε)
    have hyΩ : y ∈ Ω := by
      rw [mem_generalizedImageSet_iff]
      exact ⟨x, fun k ↦ by simp [y, hε_pos]⟩
    have hge : 0 ≤ ⟪γ, y⟫_ℝ := hβ_nn.trans (hgeΩ y hyΩ)
    rw [euclidean_inner_eq_sum] at hge
    have hval : ∑ k : Fin (m + 1), γ k * y k =
        (∑ k : Fin (m + 1), γ k * f k x) + ε * ∑ k : Fin (m + 1), γ k := by
      calc
        ∑ k : Fin (m + 1), γ k * y k = ∑ k : Fin (m + 1), (γ k * f k x + ε * γ k) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [y]; ring
        _ = (∑ k : Fin (m + 1), γ k * f k x) + ε * ∑ k : Fin (m + 1), γ k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hε_bound : ε * ∑ k : Fin (m + 1), γ k ≤ ε * S := by
      refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
      dsimp [S]
      linarith
    have hεS : ε * S = -(∑ k : Fin (m + 1), γ k * f k x) / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt hS_pos]
    linarith

/-- Generalized S-lemma in real Hilbert spaces: for a finite family of `m + 1` quadratic functionals
`f_k(x) = ⟪x, A_k x⟫_ℝ + ⟪b_k, x⟫_ℝ + c_k` with self-adjoint operators `A_k` on a real Hilbert space
`H`, if `generalizedImageSet f` is convex, then either there exists `xBar : H` with `f_k(xBar) < 0`
for all `k`, or there exists `γ ∈ posOrthant (m + 1) \ {0}` with `0 ≤ ∑ k, γ_k * f_k(x)` for all
`x : H`, and not both. -/
theorem generalized_s_lemma_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (A : Fin (m + 1) → selfAdjoint (H →L[ℝ] H))
    (b : Fin (m + 1) → H) (c : Fin (m + 1) → ℝ)
    (hConv : Convex ℝ (generalizedImageSet
      (fun k : Fin (m + 1) ↦ quadFunctionalRaw (A k : H →L[ℝ] H) (b k) (c k)))) :
    Xor
      (∃ xBar : H, ∀ k : Fin (m + 1),
        quadFunctionalRaw (A k : H →L[ℝ] H) (b k) (c k) xBar < 0)
      (∃ γ : EuclideanSpace ℝ (Fin (m + 1)),
        γ ∈ posOrthant (m + 1) \ {0} ∧
          ∀ x : H, 0 ≤ ∑ k : Fin (m + 1),
            γ k * quadFunctionalRaw (A k : H →L[ℝ] H) (b k) (c k) x) :=
  generalized_s_lemma_of_convex_gis hConv

/-! ### Global minima characterization for general QCQP problems -/

namespace QCQPProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Fritz-John necessary global optimality condition: if `xStar` is a global minimizer of `P` and
the generalized image set `P.omega0 xStar` is convex, then `xStar` satisfies `P.IsFritzJohnPoint`.
-/
theorem isFritzJohnPoint_of_isGlobalMin (P : QCQPProblem H m) {xStar : H}
    (hMin : P.IsGlobalMin xStar) (hConv : Convex ℝ (P.omega0 xStar)) :
    P.IsFritzJohnPoint xStar := by
  rw [P.isGlobalMin_iff] at hMin
  rcases hMin with ⟨hFeas, hOpt⟩
  rw [P.isFeasible_iff] at hFeas
  rw [P.omega0_def] at hConv
  have hno : ¬ ∃ xBar : H, ∀ k : Fin (m + 1), P.shiftedCollection xStar k xBar < 0 := by
    rintro ⟨xBar, hxBar⟩
    have hxBarFeas : P.IsFeasible xBar := by
      rw [P.isFeasible_iff]
      intro k
      simpa [P.shiftedCollection_succ] using (hxBar k.succ).le
    have hle := hOpt xBar hxBarFeas
    have hlt : P.objective xBar - P.objective xStar < 0 := by
      simpa [P.shiftedCollection_zero] using hxBar 0
    linarith
  have hxor := generalized_s_lemma_of_convex_gis hConv
  rw [xor_def] at hxor
  obtain ⟨γFull, ⟨hγFull_pos, hγFull_ne⟩, hAlt⟩ :=
    (hxor.resolve_left fun h₁ ↦ hno h₁.1).1
  rw [mem_posOrthant_iff] at hγFull_pos
  let γ₀ : ℝ := γFull 0
  let γ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ γFull k.succ)
  have hγ₀_nn : 0 ≤ γ₀ := hγFull_pos 0
  have hγ_nn : ∀ k : Fin m, 0 ≤ γ k := fun k ↦ hγFull_pos k.succ
  have hne : γ₀ ≠ 0 ∨ γ ≠ 0 := by
    by_contra! h0
    apply hγFull_ne
    ext k
    refine Fin.cases ?_ ?_ k
    · exact h0.1
    · intro i
      have hi : γ i = 0 := by simp [h0.2]
      exact hi
  have hAlt' : ∀ x : H,
      0 ≤ γ₀ * (P.objective x - P.objective xStar) + ∑ k : Fin m, γ k * P.constraint k x := by
    intro x
    have hx := hAlt x
    rw [Fin.sum_univ_succ, P.shiftedCollection_zero] at hx
    simpa [γ₀, γ, P.shiftedCollection_succ] using hx
  have hComp : ∀ k : Fin m, γ k * P.constraint k xStar = 0 := by
    have hsum_nn : 0 ≤ ∑ k : Fin m, γ k * P.constraint k xStar := by
      simpa using hAlt' xStar
    have hterm_np : ∀ k ∈ (Finset.univ : Finset (Fin m)), γ k * P.constraint k xStar ≤ 0 :=
      fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (hFeas k)
    have hsum_eq : ∑ k : Fin m, γ k * P.constraint k xStar = 0 :=
      le_antisymm (Finset.sum_nonpos hterm_np) hsum_nn
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonpos hterm_np).mp hsum_eq k (Finset.mem_univ k)
  have hMinL : ∀ x : H, P.fritzJohnLagrangian xStar γ₀ γ ≤ P.fritzJohnLagrangian x γ₀ γ := by
    intro x
    rw [P.fritzJohnLagrangian_apply, P.fritzJohnLagrangian_apply]
    have hsum0 : ∑ k : Fin m, γ k * P.constraint k xStar = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hComp k
    linarith [hAlt' x]
  have hQuad : IsNonnegQuadForm
      (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) := by
    apply isNonnegQuadForm_of_bddBelow_quadFunctional
      (b := γ₀ • P.linObj + ∑ k : Fin m, γ k • P.linConstr k)
      (c := γ₀ * P.constObj + ∑ k : Fin m, γ k * P.constConstr k)
      (lb := P.fritzJohnLagrangian xStar γ₀ γ)
    intro x
    have hfun := congrFun (P.fritzJohnLagrangian_eq_quadFunctional γ₀ γ) x
    rw [← hfun]
    exact hMinL x
  have hConvL : ConvexOn ℝ Set.univ (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) :=
    (P.convexOn_univ_fritzJohnLagrangian_iff γ₀ γ).mpr hQuad
  have hDiffL : DifferentiableAt ℝ (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) xStar :=
    (P.hasGradientAt_fritzJohnLagrangian γ₀ γ xStar).differentiableAt
  have hGrad : gradient (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) xStar = 0 :=
    (isMinOn_univ_iff_gradient_eq_zero hConvL hDiffL).mp (isMinOn_univ_iff.mpr hMinL)
  rw [P.isFritzJohnPoint_iff]
  exact ⟨γ₀, γ, P.isFritzJohnMultiplier_iff.mpr ⟨hγ₀_nn, hγ_nn, hne, hGrad, hComp, hQuad⟩⟩

/-- Under Slater's strict feasibility condition `P.HasSlaterPoint`, every Fritz-John multiplier
`(γ₀, γ)` at `xStar` has strictly positive objective multiplier `0 < γ₀`. -/
theorem pos_of_isFritzJohnMultiplier_of_hasSlaterPoint (P : QCQPProblem H m) {xStar : H}
    {γ₀ : ℝ} {γ : EuclideanSpace ℝ (Fin m)}
    (hFJ : P.IsFritzJohnMultiplier xStar γ₀ γ) (hSlater : P.HasSlaterPoint) :
    0 < γ₀ := by
  rw [P.isFritzJohnMultiplier_iff] at hFJ
  rcases hFJ with ⟨hγ₀_nn, hγ_nn, hne, hGrad, hComp, hQuad⟩
  rcases hγ₀_nn.eq_or_lt with rfl | hpos
  · exfalso
    have hγ_ne : γ ≠ 0 := hne.resolve_left (by simp)
    have hConvL : ConvexOn ℝ Set.univ (fun x ↦ P.fritzJohnLagrangian x 0 γ) :=
      (P.convexOn_univ_fritzJohnLagrangian_iff 0 γ).mpr hQuad
    have hDiffL : DifferentiableAt ℝ (fun x ↦ P.fritzJohnLagrangian x 0 γ) xStar :=
      (P.hasGradientAt_fritzJohnLagrangian 0 γ xStar).differentiableAt
    have hMinL : ∀ x : H, P.fritzJohnLagrangian xStar 0 γ ≤ P.fritzJohnLagrangian x 0 γ :=
      isMinOn_univ_iff.mp ((isMinOn_univ_iff_gradient_eq_zero hConvL hDiffL).mpr hGrad)
    obtain ⟨x₀, hx₀⟩ := P.hasSlaterPoint_iff.mp hSlater
    have hxStar0 : P.fritzJohnLagrangian xStar 0 γ = 0 := by
      rw [P.fritzJohnLagrangian_apply, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun k _ ↦ hComp k
    have hx₀_neg : P.fritzJohnLagrangian x₀ 0 γ < 0 := by
      rw [P.fritzJohnLagrangian_apply, zero_mul, zero_add]
      exact sum_neg_of_mem_posOrthant_diff_zero ⟨mem_posOrthant_iff.mpr hγ_nn, hγ_ne⟩ hx₀
    linarith [hMinL x₀]
  · exact hpos

/-- Under Slater's strict feasibility condition `P.HasSlaterPoint`, every Fritz-John point of `P`
is a KKT point of `P`. -/
theorem isKKTPoint_of_isFritzJohnPoint (P : QCQPProblem H m) {xStar : H}
    (hFJ : P.IsFritzJohnPoint xStar) (hSlater : P.HasSlaterPoint) :
    P.IsKKTPoint xStar := by
  obtain ⟨γ₀, γ, hMult⟩ := P.isFritzJohnPoint_iff.mp hFJ
  have hγ₀_pos : 0 < γ₀ := P.pos_of_isFritzJohnMultiplier_of_hasSlaterPoint hMult hSlater
  have hγ₀_ne : γ₀ ≠ 0 := ne_of_gt hγ₀_pos
  rw [P.isFritzJohnMultiplier_iff] at hMult
  rcases hMult with ⟨_, hγ_nn, _, hGrad, hComp, hQuad⟩
  let γ' : EuclideanSpace ℝ (Fin m) := γ₀⁻¹ • γ
  have hop_eq :
      (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ' k • (P.quadConstr k : H →L[ℝ] H) =
        γ₀⁻¹ •
          (γ₀ • (P.quadObj : H →L[ℝ] H) + ∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hγ₀_ne, one_smul, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [γ', mul_smul]
  have hlin_eq :
      P.linObj + ∑ k : Fin m, γ' k • P.linConstr k =
        γ₀⁻¹ • (γ₀ • P.linObj + ∑ k : Fin m, γ k • P.linConstr k) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hγ₀_ne, one_smul, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [γ', mul_smul]
  rw [P.isKKTPoint_iff]
  refine ⟨γ', P.isKKTMultiplier_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro k
    exact mul_nonneg (inv_nonneg.mpr hγ₀_pos.le) (hγ_nn k)
  · have hscale :
        gradient (fun x ↦ P.lagrangian x γ') xStar =
          γ₀⁻¹ • gradient (fun x ↦ P.fritzJohnLagrangian x γ₀ γ) xStar := by
      rw [P.gradient_lagrangian, P.gradient_fritzJohnLagrangian, hop_eq, hlin_eq, smul_apply]
      module
    rw [hscale, hGrad, smul_zero]
  · intro k
    simp only [γ', PiLp.smul_apply, smul_eq_mul, mul_assoc, hComp k, mul_zero]
  · rw [hop_eq]
    exact hQuad.smul (inv_nonneg.mpr hγ₀_pos.le)

/-- KKT necessary global optimality condition: if `xStar` is a global minimizer of `P`, the
generalized image set `P.omega0 xStar` is convex, and `P.HasSlaterPoint` holds, then `xStar`
satisfies `P.IsKKTPoint`. -/
theorem isKKTPoint_of_isGlobalMin (P : QCQPProblem H m) {xStar : H}
    (hMin : P.IsGlobalMin xStar) (hConv : Convex ℝ (P.omega0 xStar))
    (hSlater : P.HasSlaterPoint) :
    P.IsKKTPoint xStar :=
  P.isKKTPoint_of_isFritzJohnPoint (P.isFritzJohnPoint_of_isGlobalMin hMin hConv) hSlater

/-- KKT sufficient global optimality condition: every feasible point `xStar` of `P` satisfying
`P.IsKKTPoint xStar` is a global minimizer of `P` (without requiring convexity of `P.omega0 xStar`
or Slater's condition). -/
theorem isGlobalMin_of_isKKTPoint (P : QCQPProblem H m) {xStar : H}
    (hFeas : P.IsFeasible xStar) (hKKT : P.IsKKTPoint xStar) :
    P.IsGlobalMin xStar := by
  obtain ⟨γ, hMult⟩ := P.isKKTPoint_iff.mp hKKT
  rw [P.isKKTMultiplier_iff] at hMult
  rcases hMult with ⟨hγ_nn, hGrad, hComp, hQuad⟩
  have hConvL : ConvexOn ℝ Set.univ (fun x ↦ P.lagrangian x γ) :=
    (P.convexOn_univ_lagrangian_iff γ).mpr hQuad
  have hDiffL : DifferentiableAt ℝ (fun x ↦ P.lagrangian x γ) xStar :=
    (P.hasGradientAt_lagrangian γ xStar).differentiableAt
  have hMinL : ∀ x : H, P.lagrangian xStar γ ≤ P.lagrangian x γ :=
    isMinOn_univ_iff.mp ((isMinOn_univ_iff_gradient_eq_zero hConvL hDiffL).mpr hGrad)
  rw [P.isGlobalMin_iff]
  refine ⟨hFeas, fun x hxFeas ↦ ?_⟩
  rw [P.isFeasible_iff] at hxFeas
  have hxStarL : P.lagrangian xStar γ = P.objective xStar := by
    rw [P.lagrangian_apply, Finset.sum_eq_zero fun k _ ↦ hComp k, add_zero]
  have hxL : P.lagrangian x γ ≤ P.objective x := by
    rw [P.lagrangian_apply]
    have hsum_np : ∑ k : Fin m, γ k * P.constraint k x ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (hxFeas k)
    linarith
  linarith [hMinL x]

/-- Necessary and sufficient KKT characterization of global optimality: for a feasible point
`xStar` of `P`, assuming `Convex ℝ (P.omega0 xStar)` and `P.HasSlaterPoint`, `xStar` is a global
minimizer of `P` if and only if `P.IsKKTPoint xStar`. -/
theorem isGlobalMin_iff_isKKTPoint (P : QCQPProblem H m) {xStar : H}
    (hFeas : P.IsFeasible xStar) (hConv : Convex ℝ (P.omega0 xStar))
    (hSlater : P.HasSlaterPoint) :
    P.IsGlobalMin xStar ↔ P.IsKKTPoint xStar :=
  ⟨fun hMin ↦ P.isKKTPoint_of_isGlobalMin hMin hConv hSlater,
   fun hKKT ↦ P.isGlobalMin_of_isKKTPoint hFeas hKKT⟩

/-- Under `P.PreliminaryAssumption`, convexity of `P.omega0` at global minimizers, and
`P.HasSlaterPoint`, `P` admits a global minimizer that simultaneously satisfies the KKT conditions.
-/
theorem exists_isGlobalMin_and_isKKTPoint (P : QCQPProblem H m)
    (hPrelim : P.PreliminaryAssumption)
    (hConv : ∀ xStar : H, P.IsGlobalMin xStar → Convex ℝ (P.omega0 xStar))
    (hSlater : P.HasSlaterPoint) :
    ∃ xStar : H, P.IsGlobalMin xStar ∧ P.IsKKTPoint xStar := by
  obtain ⟨⟨xStar, hMin⟩, -⟩ := P.preliminaryAssumption_iff.mp hPrelim
  exact ⟨xStar, hMin, P.isKKTPoint_of_isGlobalMin hMin (hConv xStar hMin) hSlater⟩

/-- Whenever the objective operator `P.quadObj` does not define a nonnegative quadratic form (i.e.
the objective is nonconvex), every KKT multiplier vector `γ` at `xStar` is automatically nonzero. -/
theorem ne_zero_of_isKKTMultiplier_of_not_isNonnegQuadForm (P : QCQPProblem H m)
    {xStar : H} {γ : EuclideanSpace ℝ (Fin m)}
    (hKKT : P.IsKKTMultiplier xStar γ)
    (hNonconv : ¬ IsNonnegQuadForm (P.quadObj : H →L[ℝ] H)) :
    γ ≠ 0 := by
  rintro rfl
  obtain ⟨-, -, -, hQuad⟩ := P.isKKTMultiplier_iff.mp hKKT
  apply hNonconv
  simpa using hQuad

/-! ### Convex QCQP, single-constraint QCQP, and convex QP applications -/

/-- For a convex QCQP problem (where both `P.quadObj` and every `P.quadConstr k` define nonnegative
quadratic forms), the generalized image set `P.omega0 xStar` is convex at every reference point
`xStar : H`. -/
theorem convex_omega0_of_convex (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hConstr : ∀ k : Fin m, IsNonnegQuadForm (P.quadConstr k : H →L[ℝ] H))
    (xStar : H) :
    Convex ℝ (P.omega0 xStar) := by
  intro v hv w hw a b ha hb hab
  rw [P.mem_omega0_iff_zero_succ] at hv hw ⊢
  obtain ⟨xv, hxv₀, hxv⟩ := hv
  obtain ⟨xw, hxw₀, hxw⟩ := hw
  have hConvObj : ConvexOn ℝ Set.univ P.objective := P.convexOn_univ_objective_iff.mpr hObj
  refine ⟨a • xv + b • xw, ?_, fun k ↦ ?_⟩
  · have hle := hConvObj.2 (Set.mem_univ xv) (Set.mem_univ xw) ha hb hab
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hle ⊢
    have hstrict :
        a * (P.objective xv - P.objective xStar) + b * (P.objective xw - P.objective xStar) <
          a * v 0 + b * w 0 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    have hshift :
        a * P.objective xv + b * P.objective xw - P.objective xStar =
          a * (P.objective xv - P.objective xStar) + b * (P.objective xw - P.objective xStar) := by
      linear_combination P.objective xStar * hab
    linarith
  · have hConvC : ConvexOn ℝ Set.univ (P.constraint k) :=
      (P.convexOn_univ_constraint_iff k).mpr (hConstr k)
    have hle := hConvC.2 (Set.mem_univ xv) (Set.mem_univ xw) ha hb hab
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hle ⊢
    have hvk := hxv k
    have hwk := hxw k
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      linarith
    · nlinarith

/-- For a convex QCQP problem, every global minimizer satisfies the Fritz-John conditions. -/
theorem convex_qcqp_isFritzJohnPoint_of_isGlobalMin (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hConstr : ∀ k : Fin m, IsNonnegQuadForm (P.quadConstr k : H →L[ℝ] H))
    {xStar : H} (hMin : P.IsGlobalMin xStar) :
    P.IsFritzJohnPoint xStar :=
  P.isFritzJohnPoint_of_isGlobalMin hMin (P.convex_omega0_of_convex hObj hConstr xStar)

/-- For a convex QCQP problem satisfying Slater's strict feasibility condition, a feasible point
`xStar` is a global minimizer if and only if it is a KKT point. -/
theorem convex_qcqp_isGlobalMin_iff_isKKTPoint (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hConstr : ∀ k : Fin m, IsNonnegQuadForm (P.quadConstr k : H →L[ℝ] H))
    {xStar : H} (hFeas : P.IsFeasible xStar) (hSlater : P.HasSlaterPoint) :
    P.IsGlobalMin xStar ↔ P.IsKKTPoint xStar :=
  P.isGlobalMin_iff_isKKTPoint hFeas (P.convex_omega0_of_convex hObj hConstr xStar) hSlater

/-- For any single-constraint QCQP problem `P : QCQPProblem H 1` on any real Hilbert space `H`, the
generalized image set `P.omega0 xStar` is unconditionally convex at every `xStar : H`. -/
theorem convex_omega0_one_constraint (P : QCQPProblem H 1) (xStar : H) :
    Convex ℝ (P.omega0 xStar) := by
  let A : Fin 2 → H →L[ℝ] H :=
    Fin.cases (P.quadObj : H →L[ℝ] H) (fun i ↦ (P.quadConstr i : H →L[ℝ] H))
  let b : Fin 2 → H := Fin.cases P.linObj P.linConstr
  let c : Fin 2 → ℝ := Fin.cases (P.constObj - P.objective xStar) P.constConstr
  have hEq : P.shiftedCollection xStar = fun k : Fin 2 ↦ quadFunctional (A k) (b k) (c k) := by
    ext k x
    refine Fin.cases ?_ ?_ k
    · have h0 := congrFun (P.shiftedCollection_zero_eq_quadFunctional xStar) x
      simpa [A, b, c] using h0
    · intro i
      simp [A, b, c, P.shiftedCollection_succ]
  rw [P.omega0_def, hEq]
  exact convex_generalizedImageSet_pair_quadFunctional A b c

/-- For any single-constraint QCQP problem `P : QCQPProblem H 1`, every global minimizer satisfies
the Fritz-John conditions unconditionally. -/
theorem one_constraint_isFritzJohnPoint_of_isGlobalMin (P : QCQPProblem H 1)
    {xStar : H} (hMin : P.IsGlobalMin xStar) :
    P.IsFritzJohnPoint xStar :=
  P.isFritzJohnPoint_of_isGlobalMin hMin (P.convex_omega0_one_constraint xStar)

/-- For any single-constraint QCQP problem `P : QCQPProblem H 1` satisfying `P.HasSlaterPoint`, a
feasible point `xStar` is a global minimizer if and only if it satisfies `P.IsKKTPoint xStar`. -/
theorem one_constraint_isGlobalMin_iff_isKKTPoint (P : QCQPProblem H 1)
    {xStar : H} (hFeas : P.IsFeasible xStar) (hSlater : P.HasSlaterPoint) :
    P.IsGlobalMin xStar ↔ P.IsKKTPoint xStar :=
  P.isGlobalMin_iff_isKKTPoint hFeas (P.convex_omega0_one_constraint xStar) hSlater

/-- For a convex quadratic programming problem with linear constraints (`IsNonnegQuadForm` of
`P.quadObj` and `P.quadConstr k = 0` for all `k`), second-order Lagrangian nonnegativity holds
automatically, so nonnegativity of `γ`, stationarity, and complementarity suffice for
`P.IsKKTMultiplier xStar γ`. -/
theorem isKKTMultiplier_of_convex_qp (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hLin : ∀ k : Fin m, P.quadConstr k = 0)
    {xStar : H} {γ : EuclideanSpace ℝ (Fin m)}
    (hγ : ∀ k : Fin m, 0 ≤ γ k)
    (hGrad : gradient (fun x ↦ P.lagrangian x γ) xStar = 0)
    (hComp : ∀ k : Fin m, γ k * P.constraint k xStar = 0) :
    P.IsKKTMultiplier xStar γ := by
  rw [P.isKKTMultiplier_iff]
  refine ⟨hγ, hGrad, hComp, ?_⟩
  have hsum : (∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hLin k]
  simpa [hsum] using hObj

/-- For a convex quadratic programming problem with linear constraints, any feasible point admitting
a nonnegative multiplier vector satisfying Lagrangian stationarity and complementarity is a global
minimizer without requiring Slater's condition. -/
theorem isGlobalMin_of_convex_qp (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hLin : ∀ k : Fin m, P.quadConstr k = 0)
    {xStar : H} (hFeas : P.IsFeasible xStar)
    {γ : EuclideanSpace ℝ (Fin m)}
    (hγ : ∀ k : Fin m, 0 ≤ γ k)
    (hGrad : gradient (fun x ↦ P.lagrangian x γ) xStar = 0)
    (hComp : ∀ k : Fin m, γ k * P.constraint k xStar = 0) :
    P.IsGlobalMin xStar :=
  P.isGlobalMin_of_isKKTPoint hFeas
    (P.isKKTPoint_iff.mpr ⟨γ, P.isKKTMultiplier_of_convex_qp hObj hLin hγ hGrad hComp⟩)

/-- Under purely linear constraints (`P.quadConstr k = 0` for all `k`), any feasible local
minimizer `xStar` of `P.objective` on `P.feasibleSet` admits a nonnegative Lagrange multiplier
vector `γ` satisfying Lagrangian stationarity and complementarity, without requiring Slater's
condition or convexity of `P.objective`. -/
theorem linear_constraints_exists_kkt_stationarity_of_isLocalMinOn (P : QCQPProblem H m)
    (hLin : ∀ k : Fin m, P.quadConstr k = 0)
    {xStar : H} (hFeas : P.IsFeasible xStar)
    (hLoc : IsLocalMinOn P.objective P.feasibleSet xStar) :
    ∃ γ : EuclideanSpace ℝ (Fin m),
      (∀ k : Fin m, 0 ≤ γ k) ∧
      gradient (fun x ↦ P.lagrangian x γ) xStar = 0 ∧
      ∀ k : Fin m, γ k * P.constraint k xStar = 0 := by
  classical
  let I : Finset (Fin m) := Finset.univ.filter fun k ↦ P.constraint k xStar = 0
  have hDir : ∀ d : H, (∀ k ∈ I, ⟪(2 : ℝ) • P.linConstr k, d⟫_ℝ ≤ 0) →
      0 ≤ ⟪gradient P.objective xStar, d⟫_ℝ := by
    intro d hd
    have hLine : Continuous fun t : ℝ ↦ xStar + t • d := by fun_prop
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hLoc)
    have hLocT : ∀ᶠ t : ℝ in nhds (0 : ℝ), dist (xStar + t • d) xStar < ε := by
      have h0 : dist ((fun t : ℝ ↦ xStar + t • d) 0) xStar < ε := by simpa using hε_pos
      exact (hLine.dist continuous_const).continuousAt.eventually (gt_mem_nhds h0)
    have hInact : ∀ k : Fin m, k ∉ I →
        ∀ᶠ t : ℝ in nhds (0 : ℝ), P.constraint k (xStar + t • d) ≤ 0 := by
      intro k hk
      have hne : P.constraint k xStar ≠ 0 :=
        fun h0 ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0⟩)
      have hlt : P.constraint k xStar < 0 :=
        lt_of_le_of_ne (P.isFeasible_iff.mp hFeas k) hne
      have hlt0 : (fun t : ℝ ↦ P.constraint k (xStar + t • d)) 0 < 0 := by simpa using hlt
      have hCont : Continuous fun t : ℝ ↦ P.constraint k (xStar + t • d) :=
        (P.differentiable_constraint k).continuous.comp hLine
      exact (hCont.continuousAt.eventually (gt_mem_nhds hlt0)).mono fun _ ht ↦ ht.le
    have hAllInact : ∀ᶠ t : ℝ in nhds (0 : ℝ),
        ∀ k : Fin m, k ∉ I → P.constraint k (xStar + t • d) ≤ 0 :=
      Filter.eventually_all.mpr fun k ↦
        if hk : k ∈ I then Filter.Eventually.of_forall fun _ hnot ↦ (hnot hk).elim
        else Filter.Eventually.mono (hInact k hk) fun _ ht _ ↦ ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hLocT.and hAllInact)
    have hFeasPos : ∀ t : ℝ, 0 ≤ t → t < δ → xStar + t • d ∈ P.feasibleSet := by
      intro t ht0 htδ
      rw [P.mem_feasibleSet_iff]
      intro k
      by_cases hk : k ∈ I
      · have hk0 : P.constraint k xStar = 0 := (Finset.mem_filter.mp hk).2
        have hExp : P.constraint k (xStar + t • d) =
            P.constraint k xStar + t * ⟪(2 : ℝ) • P.linConstr k, d⟫_ℝ := by
          rw [P.constraint_apply, P.constraint_apply, hLin k]
          simp only [ZeroMemClass.coe_zero, zero_apply, inner_zero_right, zero_add,
            inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
          ring
        rw [hExp, hk0, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ht0 (hd k hk)
      · exact (hδ (by simpa [Real.dist_eq, abs_of_nonneg ht0] using htδ)).2 k hk
    by_contra hNeg
    push Not at hNeg
    set η : ℝ := -⟪gradient P.objective xStar, d⟫_ℝ
    have hη_pos : 0 < η := neg_pos.mpr hNeg
    set M : ℝ := |⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ| + 1
    have hM_pos : 0 < M := by positivity
    set t : ℝ := min (δ / 2) (η / (2 * M))
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hη_pos (by positivity))
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have ht_le_η : t ≤ η / (2 * M) := min_le_right _ _
    have hObjLe : P.objective xStar ≤ P.objective (xStar + t • d) :=
      hε (hδ (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ)).1
        (hFeasPos t ht_pos.le ht_lt_δ)
    have hSA : IsSelfAdjoint (P.quadObj : H →L[ℝ] H) := selfAdjoint.isSelfAdjoint (x := P.quadObj)
    have hSymm1 : ⟪(P.quadObj : H →L[ℝ] H) xStar, d⟫_ℝ =
        ⟪xStar, (P.quadObj : H →L[ℝ] H) d⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA) xStar d
    have hSymm2 : ⟪d, (P.quadObj : H →L[ℝ] H) xStar⟫_ℝ =
        ⟪xStar, (P.quadObj : H →L[ℝ] H) d⟫_ℝ := by
      rw [real_inner_comm, hSymm1]
    have hDiff : P.objective (xStar + t • d) - P.objective xStar =
        t * ⟪gradient P.objective xStar, d⟫_ℝ + t ^ 2 * ⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ := by
      rw [P.objective_apply, P.objective_apply, P.gradient_objective]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hSymm1, hSymm2]
      ring
    have hQuadBound : t * ⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ ≤ η / 2 := by
      have h1 : ⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ ≤ M :=
        (le_abs_self _).trans (by simp [M])
      calc t * ⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ
          ≤ t * M := mul_le_mul_of_nonneg_left h1 ht_pos.le
        _ ≤ (η / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le_η hM_pos.le
        _ = η / 2 := by field_simp
    have hStrictNeg : P.objective (xStar + t • d) - P.objective xStar < 0 := by
      rw [hDiff]
      have hFactor :
          t * ⟪gradient P.objective xStar, d⟫_ℝ + t ^ 2 * ⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ =
            t * (-η + t * ⟪d, (P.quadObj : H →L[ℝ] H) d⟫_ℝ) := by
        simp only [η]
        ring
      rw [hFactor]
      exact mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith
  let ι := Option {k : Fin m // k ∈ I}
  let a₀ : ι → H
    | none => -gradient P.objective xStar
    | some k => -((2 : ℝ) • P.linConstr k.1)
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range a₀)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range a₀)
  let a : ι → W := fun j ↦ ⟨a₀ j, Submodule.subset_span ⟨j, rfl⟩⟩
  obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) a none
  let yCLM : W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap y
  let w : W := (InnerProductSpace.toDual ℝ W).symm yCLM
  have hy_inner : ∀ u : W, y u = ⟪(w : H), (u : H)⟫_ℝ := by
    intro u
    have h1 : yCLM u = ⟪w, u⟫_ℝ := by simp [w]
    exact h1
  have hd_active : ∀ k ∈ I, ⟪(2 : ℝ) • P.linConstr k, (w : H)⟫_ℝ ≤ 0 := by
    intro k hk
    have h0 := hy (some ⟨k, hk⟩)
    rw [hy_inner] at h0
    simp only [a, a₀, inner_neg_right] at h0
    rw [real_inner_comm]
    linarith
  have hd_obj : 0 ≤ ⟪gradient P.objective xStar, (w : H)⟫_ℝ := hDir (w : H) hd_active
  have hy_none : y (a none) ≤ 0 := by
    rw [hy_inner]
    simp only [a, a₀, inner_neg_right]
    rw [real_inner_comm] at hd_obj
    linarith
  have hx0_pos : 0 < x none := by linarith [hpos]
  let γ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun k ↦ if hk : k ∈ I then x (some ⟨k, hk⟩) / x none else 0
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro k
    simp only [γ]
    split_ifs with hk
    · exact div_nonneg (hx _) hx0_pos.le
    · exact le_rfl
  · have hsumH : ∑ j : ι, x j • a₀ j = 0 := by
      simpa [a] using congrArg Subtype.val hsum
    rw [Fintype.sum_option] at hsumH
    have hsumSub : ∑ k : {k : Fin m // k ∈ I}, x (some k) • ((2 : ℝ) • P.linConstr k.1) =
        -(x none • gradient P.objective xStar) := by
      simp only [a₀, smul_neg, Finset.sum_neg_distrib] at hsumH
      have hEq : x none • gradient P.objective xStar +
          ∑ k : {k : Fin m // k ∈ I}, x (some k) • ((2 : ℝ) • P.linConstr k.1) = 0 := by
        simpa [neg_add_rev, add_comm] using neg_eq_zero.mpr hsumH
      exact eq_neg_of_add_eq_zero_right hEq
    have hγSum : ∑ k : Fin m, γ k • ((2 : ℝ) • P.linConstr k) = -gradient P.objective xStar := by
      have hFilter : ∑ k : Fin m, γ k • ((2 : ℝ) • P.linConstr k) =
          ∑ k : {k : Fin m // k ∈ I}, (x (some k) / x none) • ((2 : ℝ) • P.linConstr k.1) := by
        calc ∑ k : Fin m, γ k • ((2 : ℝ) • P.linConstr k)
            = ∑ k ∈ I, γ k • ((2 : ℝ) • P.linConstr k) :=
              (Finset.sum_subset (Finset.subset_univ I) fun k _ hk ↦ by simp [γ, hk]).symm
          _ = ∑ k ∈ I.attach, γ k.1 • ((2 : ℝ) • P.linConstr k.1) := (Finset.sum_attach I _).symm
          _ = ∑ k : {k : Fin m // k ∈ I}, (x (some k) / x none) • ((2 : ℝ) • P.linConstr k.1) := by
              rw [Finset.attach_eq_univ]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [γ, k.2]
      rw [hFilter]
      calc ∑ k : {k : Fin m // k ∈ I}, (x (some k) / x none) • ((2 : ℝ) • P.linConstr k.1)
          = (x none)⁻¹ • ∑ k : {k : Fin m // k ∈ I}, x (some k) • ((2 : ℝ) • P.linConstr k.1) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [div_eq_inv_mul, mul_smul]
        _ = (x none)⁻¹ • (-(x none • gradient P.objective xStar)) := by rw [hsumSub]
        _ = -gradient P.objective xStar := by
            rw [smul_neg, smul_smul, inv_mul_cancel₀ hx0_pos.ne', one_smul]
    rw [P.gradient_lagrangian]
    have hZeroQ : (∑ k : Fin m, γ k • (P.quadConstr k : H →L[ℝ] H)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hLin k]
    have hLinSum : (2 : ℝ) • (P.linObj + ∑ k : Fin m, γ k • P.linConstr k) =
        (2 : ℝ) • P.linObj + ∑ k : Fin m, γ k • ((2 : ℝ) • P.linConstr k) := by
      rw [smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_comm]
    rw [hZeroQ, add_zero, hLinSum, ← add_assoc, ← P.gradient_objective, hγSum, add_neg_cancel]
  · intro k
    simp only [γ]
    split_ifs with hk
    · rw [(Finset.mem_filter.mp hk).2, mul_zero]
    · rw [zero_mul]

/-- For a convex quadratic programming problem with linear constraints (`IsNonnegQuadForm` of
`P.quadObj` and `P.quadConstr k = 0` for all `k`), every feasible local minimizer `xStar` satisfies
`P.IsKKTPoint xStar` without requiring Slater's condition. -/
theorem convex_qp_isKKTPoint_of_isLocalMinOn (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hLin : ∀ k : Fin m, P.quadConstr k = 0)
    {xStar : H} (hFeas : P.IsFeasible xStar)
    (hLoc : IsLocalMinOn P.objective P.feasibleSet xStar) :
    P.IsKKTPoint xStar := by
  obtain ⟨γ, hγ, hGrad, hComp⟩ :=
    P.linear_constraints_exists_kkt_stationarity_of_isLocalMinOn hLin hFeas hLoc
  exact P.isKKTPoint_iff.mpr ⟨γ, P.isKKTMultiplier_of_convex_qp hObj hLin hγ hGrad hComp⟩

/-- For a convex quadratic programming problem with linear constraints (`IsNonnegQuadForm` of
`P.quadObj` and `P.quadConstr k = 0` for all `k`), every global minimizer `xStar` satisfies
`P.IsKKTPoint xStar` without requiring Slater's condition. -/
theorem convex_qp_isKKTPoint_of_isGlobalMin (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hLin : ∀ k : Fin m, P.quadConstr k = 0)
    {xStar : H} (hMin : P.IsGlobalMin xStar) :
    P.IsKKTPoint xStar := by
  obtain ⟨hFeas, hGlobal⟩ := P.isGlobalMin_iff.mp hMin
  have hMinOn : IsMinOn P.objective P.feasibleSet xStar :=
    fun x hx ↦ hGlobal x (P.isFeasible_iff.mpr (P.mem_feasibleSet_iff.mp hx))
  exact P.convex_qp_isKKTPoint_of_isLocalMinOn hObj hLin hFeas hMinOn.isLocalMinOn

/-- For a convex quadratic programming problem with linear constraints (`IsNonnegQuadForm` of
`P.quadObj` and `P.quadConstr k = 0` for all `k`), a feasible point `xStar` is a global minimizer
if and only if it satisfies `P.IsKKTPoint xStar`, without requiring Slater's condition. -/
theorem convex_qp_isGlobalMin_iff_isKKTPoint (P : QCQPProblem H m)
    (hObj : IsNonnegQuadForm (P.quadObj : H →L[ℝ] H))
    (hLin : ∀ k : Fin m, P.quadConstr k = 0)
    {xStar : H} (hFeas : P.IsFeasible xStar) :
    P.IsGlobalMin xStar ↔ P.IsKKTPoint xStar :=
  ⟨P.convex_qp_isKKTPoint_of_isGlobalMin hObj hLin, P.isGlobalMin_of_isKKTPoint hFeas⟩

end QCQPProblem

/-! ### Counterexamples for nonzero KKT multipliers at strictly feasible global minima -/

/-- There exists a single-constraint QCQP problem `P` on `EuclideanSpace ℝ (Fin 3)` (with
`J(x) = ‖x‖ ^ 2` and `f₁(x) = ‖x‖ ^ 2 + 2 x₀ - 4`) satisfying `P.PreliminaryAssumption`,
`IsPosQuadForm` of `P.quadObj`, `Convex ℝ (P.omega0 0)`, `P.HasSlaterPoint`, `P.IsGlobalMin 0`,
and `P.IsKKTPoint 0`, for which no nonzero multiplier `γ : EuclideanSpace ℝ (Fin 1)` satisfies
`P.IsKKTMultiplier 0 γ`. -/
theorem exists_qcqp_globalMin_slater_no_nonzero_kkt :
    ∃ P : QCQPProblem (EuclideanSpace ℝ (Fin 3)) 1,
      P.PreliminaryAssumption ∧
      IsPosQuadForm (P.quadObj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      Convex ℝ (P.omega0 0) ∧
      P.HasSlaterPoint ∧
      P.IsGlobalMin 0 ∧
      P.IsKKTPoint 0 ∧
      ¬ ∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ P.IsKKTMultiplier 0 γ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e₀ : E := WithLp.toLp 2 ![1, 0, 0]
  let P : QCQPProblem E 1 :=
    { quadObj := (1 : selfAdjoint (E →L[ℝ] E))
      linObj := 0
      constObj := 0
      quadConstr := fun _ ↦ (1 : selfAdjoint (E →L[ℝ] E))
      linConstr := fun _ ↦ e₀
      constConstr := fun _ ↦ -4 }
  have hPosObj : IsPosQuadForm (P.quadObj : E →L[ℝ] E) := isPosQuadForm_id
  have hConstr0 : P.constraint 0 0 = -4 := by
    rw [P.constraint_apply]
    simp [P]
  have hSlater : P.HasSlaterPoint := by
    rw [P.hasSlaterPoint_iff]
    refine ⟨0, fun k ↦ ?_⟩
    rw [Subsingleton.elim k 0, hConstr0]
    norm_num
  have hFeas0 : P.IsFeasible 0 := by
    rw [P.isFeasible_iff]
    intro k
    rw [Subsingleton.elim k 0, hConstr0]
    norm_num
  have hMin0 : P.IsGlobalMin 0 := by
    rw [P.isGlobalMin_iff]
    refine ⟨hFeas0, fun x _ ↦ ?_⟩
    rw [P.objective_apply, P.objective_apply]
    simp [P]
  have hConv0 : Convex ℝ (P.omega0 0) := P.convex_omega0_one_constraint 0
  have hKKT0 : P.IsKKTPoint 0 :=
    (P.one_constraint_isGlobalMin_iff_isKKTPoint hFeas0 hSlater).mp hMin0
  have hPrelim : P.PreliminaryAssumption := by
    rw [P.preliminaryAssumption_iff]
    refine ⟨⟨0, hMin0⟩, WithLp.toLp 2 ![1], ⟨?_, ?_⟩, ?_⟩
    · rw [mem_posOrthant_iff]
      intro k
      fin_cases k
      simp
    · intro h0
      rw [Set.mem_singleton_iff] at h0
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp at hval
    · rw [Fin.sum_univ_one]
      exact hPosObj.isNonnegQuadForm.add (isPosQuadForm_id.isNonnegQuadForm.smul (by simp))
  have hNoNonzero : ¬ ∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ P.IsKKTMultiplier 0 γ := by
    rintro ⟨γ, hγ_ne, hKKT⟩
    obtain ⟨-, -, hComp, -⟩ := P.isKKTMultiplier_iff.mp hKKT
    have h0 := hComp 0
    rw [hConstr0] at h0
    have hγ0 : γ 0 = 0 := by linarith
    apply hγ_ne
    apply PiLp.ext
    intro k
    rw [Subsingleton.elim k 0, PiLp.zero_apply]
    exact hγ0
  exact ⟨P, hPrelim, hPosObj, hConv0, hSlater, hMin0, hKKT0, hNoNonzero⟩

/-- There exists a convex quadratic programming problem `P` with a single linear constraint on
`EuclideanSpace ℝ (Fin 3)` (with `J(x) = ‖x‖ ^ 2` and `f₁(x) = 2 x₀ - 4`) satisfying
`P.PreliminaryAssumption`, `IsPosQuadForm` of `P.quadObj`, `∀ k, P.quadConstr k = 0`,
`Convex ℝ (P.omega0 0)`, `P.HasSlaterPoint`, `P.IsGlobalMin 0`, and `P.IsKKTPoint 0`, for which no
nonzero multiplier `γ : EuclideanSpace ℝ (Fin 1)` satisfies `P.IsKKTMultiplier 0 γ`. -/
theorem exists_convex_qp_globalMin_no_nonzero_kkt :
    ∃ P : QCQPProblem (EuclideanSpace ℝ (Fin 3)) 1,
      P.PreliminaryAssumption ∧
      IsPosQuadForm (P.quadObj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      (∀ k : Fin 1, P.quadConstr k = 0) ∧
      Convex ℝ (P.omega0 0) ∧
      P.HasSlaterPoint ∧
      P.IsGlobalMin 0 ∧
      P.IsKKTPoint 0 ∧
      ¬ ∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ P.IsKKTMultiplier 0 γ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e₀ : E := WithLp.toLp 2 ![1, 0, 0]
  let P : QCQPProblem E 1 :=
    { quadObj := (1 : selfAdjoint (E →L[ℝ] E))
      linObj := 0
      constObj := 0
      quadConstr := fun _ ↦ 0
      linConstr := fun _ ↦ e₀
      constConstr := fun _ ↦ -4 }
  have hPosObj : IsPosQuadForm (P.quadObj : E →L[ℝ] E) := isPosQuadForm_id
  have hLin : ∀ k : Fin 1, P.quadConstr k = 0 := fun _ ↦ rfl
  have hConstr0 : P.constraint 0 0 = -4 := by
    rw [P.constraint_apply]
    simp [P]
  have hSlater : P.HasSlaterPoint := by
    rw [P.hasSlaterPoint_iff]
    refine ⟨0, fun k ↦ ?_⟩
    rw [Subsingleton.elim k 0, hConstr0]
    norm_num
  have hFeas0 : P.IsFeasible 0 := by
    rw [P.isFeasible_iff]
    intro k
    rw [Subsingleton.elim k 0, hConstr0]
    norm_num
  have hMin0 : P.IsGlobalMin 0 := by
    rw [P.isGlobalMin_iff]
    refine ⟨hFeas0, fun x _ ↦ ?_⟩
    rw [P.objective_apply, P.objective_apply]
    simp [P]
  have hConv0 : Convex ℝ (P.omega0 0) := P.convex_omega0_one_constraint 0
  have hKKT0 : P.IsKKTPoint 0 :=
    P.convex_qp_isKKTPoint_of_isGlobalMin hPosObj.isNonnegQuadForm hLin hMin0
  have hPrelim : P.PreliminaryAssumption := by
    rw [P.preliminaryAssumption_iff]
    refine ⟨⟨0, hMin0⟩, WithLp.toLp 2 ![1], ⟨?_, ?_⟩, ?_⟩
    · rw [mem_posOrthant_iff]
      intro k
      fin_cases k
      simp
    · intro h0
      rw [Set.mem_singleton_iff] at h0
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp at hval
    · rw [Fin.sum_univ_one]
      simp [P]
  have hNoNonzero : ¬ ∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ P.IsKKTMultiplier 0 γ := by
    rintro ⟨γ, hγ_ne, hKKT⟩
    obtain ⟨-, -, hComp, -⟩ := P.isKKTMultiplier_iff.mp hKKT
    have h0 := hComp 0
    rw [hConstr0] at h0
    have hγ0 : γ 0 = 0 := by linarith
    apply hγ_ne
    apply PiLp.ext
    intro k
    rw [Subsingleton.elim k 0, PiLp.zero_apply]
    exact hγ0
  exact ⟨P, hPrelim, hPosObj, hLin, hConv0, hSlater, hMin0, hKKT0, hNoNonzero⟩

end Papers.arxiv_2302_07004

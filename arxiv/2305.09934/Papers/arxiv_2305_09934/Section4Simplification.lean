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

public import Papers.arxiv_2305_09934.EnhancedRelaxation
public import Papers.arxiv_2305_09934.DiscretePhaseHull

import Mathlib.Analysis.Matrix.Order

/-!
# Section 4 Simplifications of `(ECSDP)` for Uniform Constellations and Wide Phase Intervals

This module formalizes the two specialized constraint-dropping simplifications of the enhanced
semidefinite relaxation `(ECSDP)` established in Section 4 of `arXiv:2305.09934v1`:

1. **Case 1 (Uniform discrete phase constellations $\mathcal{A}^M$, $M \ge 3$)**:
   - Membership in the polyhedral halfspace intersection `gHullDiscreteDesc (uniformAngle M) r`
     automatically forces $0 \le r$.
   - Dropping the McCormick inequalities yields a purely polyhedral formulation
     `IsECSDPCase1Feasible` with identical $X$-projection, identical objective-value set, and
     identical optimal value `sInf` whenever $0 \le l_i \le u_i$.
2. **Case 2 (Wide continuous phase intervals $[\underline{\theta}_{ij}, \bar{\theta}_{ij}]$ with
   $\pi \le \bar{\theta}_{ij} - \underline{\theta}_{ij} < 2\pi$)**:
   - Dropping both the McCormick inequalities and the second-order cone norm constraints
     $\|X_{ij}\| \le R_{ij}$ yields a linear-plus-PSD formulation `IsECSDPCase2Feasible` with
     identical $X$-projection, identical objective-value set, and identical optimal value `sInf`
     whenever $0 \le l_i \le u_i$.

We also provide a non-degenerate joint-satisfiability witness
`Papers.arxiv_2305_09934.section4Simplification_nonempty_witness` on `Fin 2` demonstrating
simultaneous feasibility for `(ECSDP)`, `(ECSDP)` Case 1 ($M = 3$), and `(ECSDP)` Case 2
($[0, \pi]$) with non-diagonal complex Hermitian objective/constraint matrices, strict positive
modulus bounds $0 < l_i < u_i$, and non-real off-diagonal entry $X_{01}$.

## Main declarations

- **Case 1 polyhedral simplification (`3 ≤ M`)**:
  `Papers.arxiv_2305_09934.nonneg_of_mem_gHullDiscreteDesc_uniformAngle`,
  `Papers.arxiv_2305_09934.IsECSDPCase1Feasible`,
  `Papers.arxiv_2305_09934.isECSDPCase1Feasible_def`,
  `Papers.arxiv_2305_09934.isECSDPCase1Feasible_iff`,
  `Papers.arxiv_2305_09934.ecsdpCase1FeasibleSet`,
  `Papers.arxiv_2305_09934.ecsdpCase1FeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpCase1FeasibleSet_iff`,
  `Papers.arxiv_2305_09934.ecsdpCase1ObjValues`,
  `Papers.arxiv_2305_09934.ecsdpCase1ObjValues_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpCase1ObjValues_iff`,
  `Papers.arxiv_2305_09934.isECSDPDropMcCormickFeasible_uniformPhaseSet_iff_case1`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_uniformPhaseSet_iff`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_uniformPhaseSet_eq`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_uniformPhaseSet_eq`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_uniformPhaseSet_iff_case1`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_uniformPhaseSet_eq_case1`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_uniformPhaseSet_eq_case1`.
- **Case 2 linear wide-interval simplification (`π ≤ θ₂ - θ₁ < 2π`)**:
  `Papers.arxiv_2305_09934.IsECSDPCase2Feasible`,
  `Papers.arxiv_2305_09934.isECSDPCase2Feasible_def`,
  `Papers.arxiv_2305_09934.isECSDPCase2Feasible_iff`,
  `Papers.arxiv_2305_09934.ecsdpCase2FeasibleSet`,
  `Papers.arxiv_2305_09934.ecsdpCase2FeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpCase2FeasibleSet_iff`,
  `Papers.arxiv_2305_09934.ecsdpCase2ObjValues`,
  `Papers.arxiv_2305_09934.ecsdpCase2ObjValues_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpCase2ObjValues_iff`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_wide_Icc_iff_case2`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_wide_Icc_eq_case2`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_wide_Icc_eq_case2`.
- **Non-vacuity witness**:
  `Papers.arxiv_2305_09934.section4Simplification_nonempty_witness`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Section 4, Case 1 (lines 689–692): `Papers.arxiv_2305_09934.IsECSDPCase1Feasible`,
  `Papers.arxiv_2305_09934.nonneg_of_mem_gHullDiscreteDesc_uniformAngle`,
  `Papers.arxiv_2305_09934.isECSDPDropMcCormickFeasible_uniformPhaseSet_iff_case1`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_uniformPhaseSet_iff`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_uniformPhaseSet_eq`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_uniformPhaseSet_eq`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_uniformPhaseSet_iff_case1`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_uniformPhaseSet_eq_case1`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_uniformPhaseSet_eq_case1`.
- Section 4, Case 2 (lines 694–701): `Papers.arxiv_2305_09934.IsECSDPCase2Feasible`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_wide_Icc_iff_case2`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_wide_Icc_eq_case2`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_wide_Icc_eq_case2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Case 1: Uniform discrete constellations (`3 ≤ M`) -/

section Case1Simplification

private lemma uniformAngle_halfGap {M : ℕ} (hM : 0 < M) (t : Fin M) :
    (discreteNextAngle (uniformAngle M) t - uniformAngle M t) / 2 = Real.pi / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [discreteNextAngle_def]
  split_ifs with ht
  · rw [uniformAngle_def, uniformAngle_def]
    push_cast
    field_simp [hM_ne]
    ring
  · rw [uniformAngle_def, uniformAngle_def]
    have ht_lt : t.val < M := t.isLt
    have ht_eq : t.val + 1 = M := by omega
    have hcast : (t.val : ℝ) = (M : ℝ) - 1 := by
      have h1 : (t.val + 1 : ℝ) = (M : ℝ) := by exact_mod_cast ht_eq
      linarith
    rw [hcast]
    simp only [CharP.cast_eq_zero, zero_div, zero_mul, zero_add]
    field_simp [hM_ne]
    ring

/-- For `3 ≤ M`, membership in the polyhedral halfspace intersection
`gHullDiscreteDesc (uniformAngle M) r` automatically forces `0 ≤ r` without an explicit
nonnegativity constraint. -/
theorem nonneg_of_mem_gHullDiscreteDesc_uniformAngle {M : ℕ} (hM : 3 ≤ M) {r : ℝ} {z : ℂ}
    (hz : z ∈ gHullDiscreteDesc (uniformAngle M) r) : 0 ≤ r := by
  rw [mem_gHullDiscreteDesc_iff] at hz
  have hM_pos : 0 < M := by omega
  have hgap : ∀ t : Fin M,
      (discreteNextAngle (uniformAngle M) t - uniformAngle M t) / 2 = Real.pi / (M : ℝ) :=
    uniformAngle_halfGap hM_pos
  have hsin_pos : 0 < 2 * Real.sin (Real.pi / (M : ℝ)) := by
    have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos (by linarith)
    have h2 : Real.pi / (M : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by linarith)
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hcos_pos : 0 < Real.cos (Real.pi / (M : ℝ)) := by
    have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : -(Real.pi / 2) < Real.pi / (M : ℝ) :=
      lt_trans (neg_neg_of_pos (div_pos Real.pi_pos two_pos))
        (div_pos Real.pi_pos (by linarith))
    have h2 : Real.pi / (M : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hterm : ∀ t : Fin M,
      2 * Real.sin (Real.pi / (M : ℝ)) *
          (discreteCosMid (uniformAngle M) t * z.re +
            discreteSinMid (uniformAngle M) t * z.im) =
        (Real.sin (discreteNextAngle (uniformAngle M) t) -
            Real.sin (uniformAngle M t)) * z.re +
          (Real.cos (uniformAngle M t) -
            Real.cos (discreteNextAngle (uniformAngle M) t)) * z.im := by
    intro t
    rw [← hgap t, discreteCosMid_def, discreteSinMid_def]
    have hs : Real.sin (discreteNextAngle (uniformAngle M) t) - Real.sin (uniformAngle M t) =
        2 * Real.sin ((discreteNextAngle (uniformAngle M) t - uniformAngle M t) / 2) *
          Real.cos ((uniformAngle M t + discreteNextAngle (uniformAngle M) t) / 2) := by
      rw [Real.sin_sub_sin]
      ring_nf
    have hc : Real.cos (uniformAngle M t) - Real.cos (discreteNextAngle (uniformAngle M) t) =
        2 * Real.sin ((discreteNextAngle (uniformAngle M) t - uniformAngle M t) / 2) *
          Real.sin ((uniformAngle M t + discreteNextAngle (uniformAngle M) t) / 2) := by
      rw [Real.cos_sub_cos]
      have hneg : Real.sin ((uniformAngle M t - discreteNextAngle (uniformAngle M) t) / 2) =
          -Real.sin ((discreteNextAngle (uniformAngle M) t - uniformAngle M t) / 2) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [hneg]
      ring
    rw [hs, hc]
    ring
  let nextEquiv : Fin M ≃ Fin M :=
    { toFun := fun t ↦ if h : t.val + 1 < M then ⟨t.val + 1, h⟩ else ⟨0, hM_pos⟩
      invFun := fun t ↦ if 0 < t.val then ⟨t.val - 1, by omega⟩ else ⟨M - 1, by omega⟩
      left_inv := fun t ↦ by
        have ht_lt : t.val < M := t.isLt
        by_cases h1 : t.val + 1 < M
        · apply Fin.ext; simp [h1]
        · apply Fin.ext; simp [h1]; omega
      right_inv := fun t ↦ by
        have ht_lt : t.val < M := t.isLt
        by_cases h1 : 0 < t.val
        · have hlt : t.val - 1 + 1 < M := by omega
          apply Fin.ext; simp [h1, hlt]; omega
        · have hnot : ¬(M - 1 + 1 < M) := by omega
          apply Fin.ext; simp [h1, hnot]; omega }
  have hnext_trig : ∀ t : Fin M,
      Real.sin (discreteNextAngle (uniformAngle M) t) =
          Real.sin (uniformAngle M (nextEquiv t)) ∧
        Real.cos (discreteNextAngle (uniformAngle M) t) =
          Real.cos (uniformAngle M (nextEquiv t)) := by
    intro t
    rw [discreteNextAngle_def]
    split_ifs with ht
    · simp [nextEquiv, ht]
    · simp [nextEquiv, ht, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hsum0 : ∑ t : Fin M,
      2 * Real.sin (Real.pi / (M : ℝ)) *
        (discreteCosMid (uniformAngle M) t * z.re +
          discreteSinMid (uniformAngle M) t * z.im) = 0 := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have hs_sum : ∑ t : Fin M, Real.sin (discreteNextAngle (uniformAngle M) t) =
        ∑ t : Fin M, Real.sin (uniformAngle M t) :=
      (Finset.sum_congr rfl fun t _ ↦ (hnext_trig t).1).trans
        (nextEquiv.sum_comp fun t ↦ Real.sin (uniformAngle M t))
    have hc_sum : ∑ t : Fin M, Real.cos (discreteNextAngle (uniformAngle M) t) =
        ∑ t : Fin M, Real.cos (uniformAngle M t) :=
      (Finset.sum_congr rfl fun t _ ↦ (hnext_trig t).2).trans
        (nextEquiv.sum_comp fun t ↦ Real.cos (uniformAngle M t))
    rw [hs_sum, hc_sum, sub_self, sub_self, zero_mul, zero_mul, add_zero]
  have hub : ∑ t : Fin M,
      2 * Real.sin (Real.pi / (M : ℝ)) *
        (discreteCosMid (uniformAngle M) t * z.re +
          discreteSinMid (uniformAngle M) t * z.im) ≤
      (M : ℝ) * (2 * Real.sin (Real.pi / (M : ℝ)) * (Real.cos (Real.pi / (M : ℝ)) * r)) := by
    calc
      ∑ t : Fin M, 2 * Real.sin (Real.pi / (M : ℝ)) *
          (discreteCosMid (uniformAngle M) t * z.re +
            discreteSinMid (uniformAngle M) t * z.im)
          ≤ ∑ _t : Fin M,
              2 * Real.sin (Real.pi / (M : ℝ)) * (Real.cos (Real.pi / (M : ℝ)) * r) := by
            refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ hsin_pos.le
            have hzt := hz t
            rwa [discreteCosHalfGap_def, hgap t] at hzt
      _ = (M : ℝ) * (2 * Real.sin (Real.pi / (M : ℝ)) * (Real.cos (Real.pi / (M : ℝ)) * r)) := by
            simp
  rw [hsum0] at hub
  have hcoeff_pos : 0 < (M : ℝ) * (2 * Real.sin (Real.pi / (M : ℝ)) *
      Real.cos (Real.pi / (M : ℝ))) :=
    mul_pos (Nat.cast_pos.mpr hM_pos) (mul_pos hsin_pos hcos_pos)
  have hub' : 0 ≤ ((M : ℝ) * (2 * Real.sin (Real.pi / (M : ℝ)) *
      Real.cos (Real.pi / (M : ℝ)))) * r := by linarith
  exact nonneg_of_mul_nonneg_right hub' hcoeff_pos

/-- Polyhedral simplified feasibility predicate for uniform discrete constellations of size `M`,
dropping McCormick inequalities and explicit nonnegativity of `R p.1 p.2`. -/
def IsECSDPCase1Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (M : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, X p.1 p.2 ∈ gHullDiscreteDesc (uniformAngle M) (R p.1 p.2)) ∧
    X.PosSemidef ∧ R.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDPCase1Feasible`. -/
lemma isECSDPCase1Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (M : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsECSDPCase1Feasible Q b l u E M X R =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ gHullDiscreteDesc (uniformAngle M) (R p.1 p.2)) ∧
        X.PosSemidef ∧ R.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsECSDPCase1Feasible`. -/
@[simp, grind =]
lemma isECSDPCase1Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {M : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsECSDPCase1Feasible Q b l u E M X R ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ gHullDiscreteDesc (uniformAngle M) (R p.1 p.2)) ∧
        X.PosSemidef ∧ R.PosSemidef := by rfl

/-- Feasible set of the polyhedral simplified `(ECSDP)` relaxation for uniform constellations. -/
def ecsdpCase1FeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (M : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ) :=
  {XR | IsECSDPCase1Feasible Q b l u E M XR.1 XR.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpCase1FeasibleSet`. -/
lemma ecsdpCase1FeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (M : ℕ) :
    ecsdpCase1FeasibleSet Q b l u E M = {XR | IsECSDPCase1Feasible Q b l u E M XR.1 XR.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpCase1FeasibleSet`. -/
@[simp, grind =]
lemma mem_ecsdpCase1FeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {M : ℕ}
    {XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ} :
    XR ∈ ecsdpCase1FeasibleSet Q b l u E M ↔ IsECSDPCase1Feasible Q b l u E M XR.1 XR.2 := by rfl

/-- Set of objective values of the polyhedral simplified `(ECSDP)` relaxation for uniform
constellations. -/
noncomputable def ecsdpCase1ObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (M : ℕ) : Set ℝ :=
  (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpCase1FeasibleSet Q b l u E M

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpCase1ObjValues`. -/
lemma ecsdpCase1ObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (M : ℕ) :
    ecsdpCase1ObjValues Q₀ Q b l u E M =
      (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpCase1FeasibleSet Q b l u E M := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpCase1ObjValues`. -/
@[simp, grind =]
lemma mem_ecsdpCase1ObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {M : ℕ} {v : ℝ} :
    v ∈ ecsdpCase1ObjValues Q₀ Q b l u E M ↔
      ∃ XR ∈ ecsdpCase1FeasibleSet Q b l u E M, frobInner Q₀ XR.1 = v := by rfl

/-- For `3 ≤ M`, `IsECSDPDropMcCormickFeasible` on `uniformPhaseSet M` is pointwise equivalent to
the purely polyhedral formulation `IsECSDPCase1Feasible` without `0 ≤ R p.1 p.2`. -/
theorem isECSDPDropMcCormickFeasible_uniformPhaseSet_iff_case1 {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {M : ℕ} (hM : 3 ≤ M)
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsECSDPDropMcCormickFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet M) X R ↔
      IsECSDPCase1Feasible Q b l u E M X R := by
  rw [isECSDPDropMcCormickFeasible_iff, isECSDPCase1Feasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun p _ ↦ ?_
  constructor
  · rintro ⟨hr, hmem⟩
    rwa [convexHull_gSet_uniformPhaseSet hM hr] at hmem
  · intro hdesc
    have hr : 0 ≤ R p.1 p.2 := nonneg_of_mem_gHullDiscreteDesc_uniformAngle hM hdesc
    rw [convexHull_gSet_uniformPhaseSet hM hr]
    exact ⟨hr, hdesc⟩

/-- For uniform discrete constellations `uniformPhaseSet M` with `3 ≤ M` and nonnegative bounds
`0 ≤ l i ≤ u i`, dropping the McCormick inequalities preserves the `X`-projection of `(ECSDP)`. -/
theorem exists_isECSDPFeasible_uniformPhaseSet_iff {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {M : ℕ} (hM : 3 ≤ M) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    {X : Matrix (Fin n) (Fin n) ℂ} :
    (∃ R, IsECSDPFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet M) X R) ↔
      (∃ R, IsECSDPDropMcCormickFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet M) X R) :=
  exists_isECSDPFeasible_iff_exists_dropMcCormick hl
    (fun _ _ _ hr ↦ zero_mem_convexHull_gSet_uniformPhaseSet hM hr)

/-- For uniform discrete constellations `uniformPhaseSet M` with `3 ≤ M` and nonnegative bounds
`0 ≤ l i ≤ u i`, `(ECSDP)` and its McCormick-dropped simplification have equal objective value
sets. -/
theorem ecsdpObjValues_uniformPhaseSet_eq {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {M : ℕ}
    (hM : 3 ≤ M) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    ecsdpObjValues Q₀ Q b l u E (fun _ _ ↦ uniformPhaseSet M) =
      ecsdpDropMcCormickObjValues Q₀ Q b l u E (fun _ _ ↦ uniformPhaseSet M) :=
  ecsdpObjValues_eq_ecsdpDropMcCormickObjValues Q₀ hl
    (fun _ _ _ hr ↦ zero_mem_convexHull_gSet_uniformPhaseSet hM hr)

/-- For uniform discrete constellations `uniformPhaseSet M` with `3 ≤ M` and nonnegative bounds
`0 ≤ l i ≤ u i`, `(ECSDP)` and its McCormick-dropped simplification have equal optimal values
(`sInf`). -/
theorem sInf_ecsdpObjValues_uniformPhaseSet_eq {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {M : ℕ}
    (hM : 3 ≤ M) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    sInf (ecsdpObjValues Q₀ Q b l u E (fun _ _ ↦ uniformPhaseSet M)) =
      sInf (ecsdpDropMcCormickObjValues Q₀ Q b l u E (fun _ _ ↦ uniformPhaseSet M)) := by
  rw [ecsdpObjValues_uniformPhaseSet_eq Q₀ hM hl]

/-- For `3 ≤ M` and `0 ≤ l i ≤ u i`, `(ECSDP)` on `uniformPhaseSet M` has the same `X`-projection
as the polyhedral relaxation `IsECSDPCase1Feasible`. -/
theorem exists_isECSDPFeasible_uniformPhaseSet_iff_case1 {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {M : ℕ} (hM : 3 ≤ M) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    {X : Matrix (Fin n) (Fin n) ℂ} :
    (∃ R, IsECSDPFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet M) X R) ↔
      (∃ R, IsECSDPCase1Feasible Q b l u E M X R) :=
  (exists_isECSDPFeasible_uniformPhaseSet_iff hM hl).trans
    (exists_congr fun _ ↦ isECSDPDropMcCormickFeasible_uniformPhaseSet_iff_case1 hM)

/-- For `3 ≤ M` and `0 ≤ l i ≤ u i`, `(ECSDP)` on `uniformPhaseSet M` and `IsECSDPCase1Feasible`
have identical objective value sets. -/
theorem ecsdpObjValues_uniformPhaseSet_eq_case1 {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {M : ℕ}
    (hM : 3 ≤ M) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    ecsdpObjValues Q₀ Q b l u E (fun _ _ ↦ uniformPhaseSet M) =
      ecsdpCase1ObjValues Q₀ Q b l u E M := by
  rw [ecsdpObjValues_def, ecsdpFeasibleSet_def, ecsdpCase1ObjValues_def,
    ecsdpCase1FeasibleSet_def]
  exact image_frobInner_fst_eq Q₀ fun _ ↦ exists_isECSDPFeasible_uniformPhaseSet_iff_case1 hM hl

/-- For `3 ≤ M` and `0 ≤ l i ≤ u i`, `(ECSDP)` on `uniformPhaseSet M` and `IsECSDPCase1Feasible`
have identical optimal values (`sInf`). -/
theorem sInf_ecsdpObjValues_uniformPhaseSet_eq_case1 {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {M : ℕ}
    (hM : 3 ≤ M) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    sInf (ecsdpObjValues Q₀ Q b l u E (fun _ _ ↦ uniformPhaseSet M)) =
      sInf (ecsdpCase1ObjValues Q₀ Q b l u E M) := by
  rw [ecsdpObjValues_uniformPhaseSet_eq_case1 Q₀ hM hl]

end Case1Simplification

/-! ### Case 2: Wide phase intervals (`π ≤ θ₂ - θ₁ < 2π`) -/

section Case2Simplification

/-- Simplified feasibility predicate for wide continuous phase intervals, dropping both McCormick
inequalities and the second-order cone norm constraints `‖X p.1 p.2‖ ≤ R p.1 p.2`. -/
def IsECSDPCase2Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E,
      intervalCosHalfWidth (θ₁ p.1 p.2) (θ₂ p.1 p.2) * R p.1 p.2 ≤
        intervalCosMid (θ₁ p.1 p.2) (θ₂ p.1 p.2) * (X p.1 p.2).re +
          intervalSinMid (θ₁ p.1 p.2) (θ₂ p.1 p.2) * (X p.1 p.2).im) ∧
    X.PosSemidef ∧ R.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDPCase2Feasible`. -/
lemma isECSDPCase2Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsECSDPCase2Feasible Q b l u E θ₁ θ₂ X R =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E,
          intervalCosHalfWidth (θ₁ p.1 p.2) (θ₂ p.1 p.2) * R p.1 p.2 ≤
            intervalCosMid (θ₁ p.1 p.2) (θ₂ p.1 p.2) * (X p.1 p.2).re +
              intervalSinMid (θ₁ p.1 p.2) (θ₂ p.1 p.2) * (X p.1 p.2).im) ∧
        X.PosSemidef ∧ R.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsECSDPCase2Feasible`. -/
@[simp, grind =]
lemma isECSDPCase2Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsECSDPCase2Feasible Q b l u E θ₁ θ₂ X R ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E,
          intervalCosHalfWidth (θ₁ p.1 p.2) (θ₂ p.1 p.2) * R p.1 p.2 ≤
            intervalCosMid (θ₁ p.1 p.2) (θ₂ p.1 p.2) * (X p.1 p.2).re +
              intervalSinMid (θ₁ p.1 p.2) (θ₂ p.1 p.2) * (X p.1 p.2).im) ∧
        X.PosSemidef ∧ R.PosSemidef := by rfl

/-- Feasible set of the wide-interval linear simplified `(ECSDP)` relaxation. -/
def ecsdpCase2FeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ) :=
  {XR | IsECSDPCase2Feasible Q b l u E θ₁ θ₂ XR.1 XR.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpCase2FeasibleSet`. -/
lemma ecsdpCase2FeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    ecsdpCase2FeasibleSet Q b l u E θ₁ θ₂ =
      {XR | IsECSDPCase2Feasible Q b l u E θ₁ θ₂ XR.1 XR.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpCase2FeasibleSet`. -/
@[simp, grind =]
lemma mem_ecsdpCase2FeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    {XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ} :
    XR ∈ ecsdpCase2FeasibleSet Q b l u E θ₁ θ₂ ↔
      IsECSDPCase2Feasible Q b l u E θ₁ θ₂ XR.1 XR.2 := by rfl

/-- Set of objective values of the wide-interval linear simplified `(ECSDP)` relaxation. -/
noncomputable def ecsdpCase2ObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) : Set ℝ :=
  (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpCase2FeasibleSet Q b l u E θ₁ θ₂

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpCase2ObjValues`. -/
lemma ecsdpCase2ObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (θ₁ θ₂ : Fin n → Fin n → ℝ) :
    ecsdpCase2ObjValues Q₀ Q b l u E θ₁ θ₂ =
      (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpCase2FeasibleSet Q b l u E θ₁ θ₂ := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpCase2ObjValues`. -/
@[simp, grind =]
lemma mem_ecsdpCase2ObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ} {v : ℝ} :
    v ∈ ecsdpCase2ObjValues Q₀ Q b l u E θ₁ θ₂ ↔
      ∃ XR ∈ ecsdpCase2FeasibleSet Q b l u E θ₁ θ₂, frobInner Q₀ XR.1 = v := by rfl

/-- When `0 ≤ l i ≤ u i` and every constrained phase interval `[θ₁ i j, θ₂ i j]` has width in
`[π, 2 * π)`, dropping both McCormick inequalities and the norm constraints `‖X i j‖ ≤ R i j`
preserves the `X`-projection of the `(ECSDP)` feasible region. -/
theorem exists_isECSDPFeasible_wide_Icc_iff_case2 {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hθ : ∀ p ∈ E,
      Real.pi ≤ θ₂ p.1 p.2 - θ₁ p.1 p.2 ∧ θ₂ p.1 p.2 - θ₁ p.1 p.2 < 2 * Real.pi) :
    (∃ R, IsECSDPFeasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) X R) ↔
      (∃ R, IsECSDPCase2Feasible Q b l u E θ₁ θ₂ X R) := by
  constructor
  · rintro ⟨R, h⟩
    have hnonneg : ∀ p ∈ E, 0 ≤ R p.1 p.2 := fun p hp ↦ nonneg_entry_of_isECSDPFeasible hl h hp
    rw [isECSDPFeasible_iff] at h
    rcases h with ⟨hquad, hdiag, hg, _, hX, hR⟩
    refine ⟨R, isECSDPCase2Feasible_iff.mpr ⟨hquad, hdiag, ?_, hX, hR⟩⟩
    intro p hp
    obtain ⟨hpi, hw⟩ := hθ p hp
    have hle_θ : θ₁ p.1 p.2 ≤ θ₂ p.1 p.2 := by linarith [Real.pi_pos]
    have hmem := hg p hp
    rw [convexHull_gSet_Icc hle_θ hw (hnonneg p hp), mem_gHullIntervalDesc_iff] at hmem
    exact hmem.1
  · rintro ⟨R, h⟩
    rw [isECSDPCase2Feasible_iff] at h
    rcases h with ⟨hquad, hdiag, hlin, hX, hR⟩
    obtain ⟨hdiag', hr0', hle, hnorm, hmc', hpsd'⟩ := diagSqrtOuter_properties hl hdiag hX hR
    refine ⟨diagSqrtOuter X, isECSDPFeasible_iff.mpr
      ⟨hquad, hdiag', ?_, fun p _ ↦ hmc' p.1 p.2, hX, hpsd'⟩⟩
    intro p hp
    obtain ⟨hpi, hw⟩ := hθ p hp
    have hle_θ : θ₁ p.1 p.2 ≤ θ₂ p.1 p.2 := by linarith [Real.pi_pos]
    rw [convexHull_gSet_Icc hle_θ hw (hr0' p.1 p.2), mem_gHullIntervalDesc_iff]
    have hcos_nonpos := intervalCosHalfWidth_nonpos_of_pi_le hpi hw
    have hmul : intervalCosHalfWidth (θ₁ p.1 p.2) (θ₂ p.1 p.2) * diagSqrtOuter X p.1 p.2 ≤
        intervalCosHalfWidth (θ₁ p.1 p.2) (θ₂ p.1 p.2) * R p.1 p.2 :=
      mul_le_mul_of_nonpos_left (hle p.1 p.2) hcos_nonpos
    exact ⟨hmul.trans (hlin p hp), hnorm p.1 p.2⟩

/-- When `0 ≤ l i ≤ u i` and every constrained phase interval `[θ₁ i j, θ₂ i j]` has width in
`[π, 2 * π)`, `(ECSDP)` and the wide-interval linear simplified formulation achieve identical sets
of objective values. -/
theorem ecsdpObjValues_wide_Icc_eq_case2 {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hθ : ∀ p ∈ E,
      Real.pi ≤ θ₂ p.1 p.2 - θ₁ p.1 p.2 ∧ θ₂ p.1 p.2 - θ₁ p.1 p.2 < 2 * Real.pi) :
    ecsdpObjValues Q₀ Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) =
      ecsdpCase2ObjValues Q₀ Q b l u E θ₁ θ₂ := by
  rw [ecsdpObjValues_def, ecsdpFeasibleSet_def, ecsdpCase2ObjValues_def,
    ecsdpCase2FeasibleSet_def]
  exact image_frobInner_fst_eq Q₀ fun _ ↦ exists_isECSDPFeasible_wide_Icc_iff_case2 hl hθ

/-- When `0 ≤ l i ≤ u i` and every constrained phase interval `[θ₁ i j, θ₂ i j]` has width in
`[π, 2 * π)`, `(ECSDP)` and the wide-interval linear simplified formulation achieve identical
optimal values (`sInf`). -/
theorem sInf_ecsdpObjValues_wide_Icc_eq_case2 {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {θ₁ θ₂ : Fin n → Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hθ : ∀ p ∈ E,
      Real.pi ≤ θ₂ p.1 p.2 - θ₁ p.1 p.2 ∧ θ₂ p.1 p.2 - θ₁ p.1 p.2 < 2 * Real.pi) :
    sInf (ecsdpObjValues Q₀ Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j))) =
      sInf (ecsdpCase2ObjValues Q₀ Q b l u E θ₁ θ₂) := by
  rw [ecsdpObjValues_wide_Icc_eq_case2 Q₀ hl hθ]

end Case2Simplification

/-! ### Non-degenerate joint feasibility witness -/

section NonVacuity

/-- Non-degenerate joint feasibility witness on `Fin 2` with non-diagonal complex Hermitian
objective and constraint matrices `Q₀` and `Q 0`, strict positive modulus bounds `0 < l i < u i`,
ternary discrete phase constellation `M = 3`, wide continuous phase interval `[0, π]`, non-real
off-diagonal entry `(X 0 1).im ≠ 0`, and simultaneous feasibility for `(ECSDP)`, `(ECSDP)`
Case 1, and `(ECSDP)` Case 2. -/
theorem section4Simplification_nonempty_witness :
    ∃ (Q₀ : Matrix (Fin 2) (Fin 2) ℂ) (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 1 → ℝ) (l u : Fin 2 → ℝ) (E : Set (Fin 2 × Fin 2))
      (θ₁ θ₂ : Fin 2 → Fin 2 → ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      Q₀.IsHermitian ∧ Q₀ 0 1 ≠ 0 ∧ (Q₀ 0 1).im ≠ 0 ∧
      (∀ k, (Q k).IsHermitian) ∧ Q 0 0 1 ≠ 0 ∧ (Q 0 0 1).im ≠ 0 ∧
      (∀ i, 0 < l i ∧ l i < u i) ∧
      E.Nonempty ∧
      (∀ p ∈ E, Real.pi ≤ θ₂ p.1 p.2 - θ₁ p.1 p.2 ∧ θ₂ p.1 p.2 - θ₁ p.1 p.2 < 2 * Real.pi) ∧
      (X 0 1).im ≠ 0 ∧ X 0 1 ≠ 0 ∧ 0 < R 0 1 ∧
      IsECSDPFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet 3) X R ∧
      IsECSDPCase1Feasible Q b l u E 3 X R ∧
      IsECSDPFeasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) X R ∧
      IsECSDPCase2Feasible Q b l u E θ₁ θ₂ X R ∧
      (ecsdpCase1ObjValues Q₀ Q b l u E 3).Nonempty ∧
      (ecsdpCase2ObjValues Q₀ Q b l u E θ₁ θ₂).Nonempty := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := !![2, Complex.I; -Complex.I, 2]
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![1, -Complex.I; Complex.I, 1]
  let b : Fin 1 → ℝ := fun _ ↦ 10
  let l : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let E : Set (Fin 2 × Fin 2) := {(0, 1)}
  let θ₁ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let θ₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ Real.pi
  let x : Fin 2 → ℂ := ![Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I), 1]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec x (star x)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)
  have hQ₀_herm : Q₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₀]
  have hQ_herm : ∀ k, (Q k).IsHermitian := by
    intro _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hl_bounds : ∀ i, 0 ≤ l i ∧ l i ≤ u i := fun _ ↦ by norm_num [l, u]
  have hx_norm0 : ‖x 0‖ = 1 := by
    change ‖Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ = 1
    exact Complex.norm_exp_ofReal_mul_I _
  have hx_norm1 : ‖x 1‖ = 1 := by
    simp [x]
  have hquad_x : ∀ k, quadForm (Q k) x ≤ b k := fun _ ↦ by
    rw [quadForm_def]
    simp only [Q, b, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    have hx1 : x 1 = 1 := rfl
    rw [hx1, star_one]
    refine (Complex.re_le_norm _).trans ?_
    calc
      ‖star (x 0) * (1 * x 0 + -Complex.I * 1) + 1 * (Complex.I * x 0 + 1 * 1)‖
          ≤ ‖star (x 0) * (1 * x 0 + -Complex.I * 1)‖ + ‖1 * (Complex.I * x 0 + 1 * 1)‖ :=
        norm_add_le _ _
      _ ≤ 1 * (1 + 1) + 1 * (1 + 1) := by
        rw [norm_mul, norm_mul, norm_star, hx_norm0, norm_one]
        gcongr
        · exact (norm_add_le _ _).trans (by simp [hx_norm0])
        · exact (norm_add_le _ _).trans (by simp [hx_norm0])
      _ ≤ 10 := by norm_num
  have hx01_eq : x 0 * star (x 1) = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    simp [x]
  have hx_cqp_case1 : IsCQPFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet 3) x := by
    rw [isCQPFeasible_iff]
    refine ⟨hquad_x, ?_, ?_⟩
    · intro i
      fin_cases i
      · change l 0 ≤ ‖x 0‖ ∧ ‖x 0‖ ≤ u 0
        rw [hx_norm0]
        norm_num [l, u]
      · change l 1 ≤ ‖x 1‖ ∧ ‖x 1‖ ≤ u 1
        rw [hx_norm1]
        norm_num [l, u]
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rw [hx01_eq, phaseMem_iff_exists_polar (uniformPhaseSet_nonempty (by decide))]
      refine ⟨2 * Real.pi / 3, ?_, ?_⟩
      · rw [uniformPhaseSet_def]
        exact ⟨1, by decide, by push_cast; ring⟩
      · rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]
  have hx_cqp_case2 : IsCQPFeasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) x := by
    rw [isCQPFeasible_iff]
    refine ⟨hquad_x, ?_, ?_⟩
    · intro i
      fin_cases i
      · change l 0 ≤ ‖x 0‖ ∧ ‖x 0‖ ≤ u 0
        rw [hx_norm0]
        norm_num [l, u]
      · change l 1 ≤ ‖x 1‖ ∧ ‖x 1‖ ≤ u 1
        rw [hx_norm1]
        norm_num [l, u]
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      have hne : (Set.Icc (θ₁ 0 1) (θ₂ 0 1)).Nonempty := ⟨0, le_rfl, Real.pi_pos.le⟩
      rw [hx01_eq, phaseMem_iff_exists_polar hne]
      refine ⟨2 * Real.pi / 3, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]
  have hXR_ecsdp1 : IsECSDPFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet 3) X R :=
    isECSDPFeasible_of_isCQPFeasible hQ_herm hl_bounds hx_cqp_case1
  have hXR_drop1 : IsECSDPDropMcCormickFeasible Q b l u E (fun _ _ ↦ uniformPhaseSet 3) X R := by
    have hnonneg : ∀ p ∈ E, 0 ≤ R p.1 p.2 := fun p hp ↦
      nonneg_entry_of_isECSDPFeasible hl_bounds hXR_ecsdp1 hp
    have h1 := isECSDPFeasible_iff.mp hXR_ecsdp1
    exact isECSDPDropMcCormickFeasible_iff.mpr
      ⟨h1.1, h1.2.1, fun p hp ↦ ⟨hnonneg p hp, h1.2.2.1 p hp⟩, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
  have hXR_case1 : IsECSDPCase1Feasible Q b l u E 3 X R :=
    (isECSDPDropMcCormickFeasible_uniformPhaseSet_iff_case1 (by decide)).mp hXR_drop1
  have hXR_ecsdp2 : IsECSDPFeasible Q b l u E (fun i j ↦ Set.Icc (θ₁ i j) (θ₂ i j)) X R :=
    isECSDPFeasible_of_isCQPFeasible hQ_herm hl_bounds hx_cqp_case2
  have hθ_wide : ∀ p ∈ E,
      Real.pi ≤ θ₂ p.1 p.2 - θ₁ p.1 p.2 ∧ θ₂ p.1 p.2 - θ₁ p.1 p.2 < 2 * Real.pi := by
    intro _ _
    simp only [θ₁, θ₂, sub_zero]
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hXR_case2 : IsECSDPCase2Feasible Q b l u E θ₁ θ₂ X R := by
    have hnonneg : ∀ p ∈ E, 0 ≤ R p.1 p.2 := fun p hp ↦
      nonneg_entry_of_isECSDPFeasible hl_bounds hXR_ecsdp2 hp
    have h1 := isECSDPFeasible_iff.mp hXR_ecsdp2
    refine isECSDPCase2Feasible_iff.mpr ⟨h1.1, h1.2.1, ?_, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
    intro p hp
    obtain ⟨hpi, hw⟩ := hθ_wide p hp
    have hmem := h1.2.2.1 p hp
    rw [convexHull_gSet_Icc (by linarith [Real.pi_pos]) hw (hnonneg p hp),
      mem_gHullIntervalDesc_iff] at hmem
    exact hmem.1
  have hX01_im : (X 0 1).im ≠ 0 := by
    have h01 : X 0 1 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := hx01_eq
    rw [h01, Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
  have hX01_ne : X 0 1 ≠ 0 := fun h ↦ hX01_im (by simp [h])
  have hR01_pos : 0 < R 0 1 := by
    simp [R, Matrix.vecMulVec_apply, hx_norm0, hx_norm1]
  refine ⟨Q₀, Q, b, l, u, E, θ₁, θ₂, X, R, hQ₀_herm, by simp [Q₀], by simp [Q₀], hQ_herm,
    by simp [Q], by simp [Q], fun _ ↦ by norm_num [l, u], ⟨(0, 1), rfl⟩, hθ_wide,
    hX01_im, hX01_ne, hR01_pos, hXR_ecsdp1, hXR_case1, hXR_ecsdp2, hXR_case2,
    ⟨frobInner Q₀ X, mem_ecsdpCase1ObjValues_iff.mpr
      ⟨(X, R), mem_ecsdpCase1FeasibleSet_iff.mpr hXR_case1, rfl⟩⟩,
    ⟨frobInner Q₀ X, mem_ecsdpCase2ObjValues_iff.mpr
      ⟨(X, R), mem_ecsdpCase2FeasibleSet_iff.mpr hXR_case2, rfl⟩⟩⟩

end NonVacuity

end Papers.arxiv_2305_09934

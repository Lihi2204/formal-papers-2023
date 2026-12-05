module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transfer Matrix Asymptotics and Secular Equation

This module formalizes the transfer-matrix asymptotic analysis of Alexopoulos and Davies
(`arXiv:2311.05998`), establishing:

1. **Determinant identities & ODE propagation**: `det_mat2`, `det_segmentMatrix`,
   `det_fluxSegmentMatrix`, `det_transferMatrix`, `det_cellFluxTransferMatrix`,
   `segmentMatrix_mulVec_ode`, `fluxSegmentMatrix_mulVec_ode`, `transferMatrix_mulVec`, and
   `cellFluxTransferMatrix_mulVec`.
2. **Spatial reflection symmetry**: `reflectionMatrix_sq`,
   `reflectionMatrix_conj_segmentMatrix`, `reflectionMatrix_conj_fluxSegmentMatrix`,
   `reflectionMatrix_conj_transferMatrix_reverse`, `layers_reverse_eq`,
   `reflectionMatrix_conj_cellFluxTransferMatrix_reverse`, and
   `reflectionMatrix_conj_cellFluxTransferMatrix`.
3. **Hyperbolic spectrum in band gaps**: `abs_trace_gt_two_of_det_sub_exp_ne_zero`,
   `exists_hyperbolic_eigenvalues`, `pow_mul_eigenvector_matrix`, and the passband
   counterexample `counterexample_lemma5_1_passband`.
4. **Secular equation & exponential decay**: `transfer_state_nonneg`, `transfer_state_nonpos`,
   `localized_mode_secular_eq`, `localized_mode_secular_eq_of_band_gap`,
   `localized_mode_exp_decay_right`, `localized_mode_exp_decay_left`,
   `localized_mode_exp_decay_right_components`, and `localized_mode_exp_decay_left_components`.

## Main results

* `Papers.arxiv_2311_05998.det_mat2`, `Papers.arxiv_2311_05998.det_segmentMatrix`,
  `Papers.arxiv_2311_05998.det_fluxSegmentMatrix`
* `Papers.arxiv_2311_05998.det_transferMatrix`,
  `Papers.arxiv_2311_05998.det_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.segmentMatrix_mulVec_ode`,
  `Papers.arxiv_2311_05998.fluxSegmentMatrix_mulVec_ode`
* `Papers.arxiv_2311_05998.transferMatrix_mulVec`,
  `Papers.arxiv_2311_05998.cellFluxTransferMatrix_mulVec`
* `Papers.arxiv_2311_05998.reflectionMatrix_sq`,
  `Papers.arxiv_2311_05998.reflectionMatrix_conj_segmentMatrix`
* `Papers.arxiv_2311_05998.reflectionMatrix_conj_fluxSegmentMatrix`,
  `Papers.arxiv_2311_05998.reflectionMatrix_conj_transferMatrix_reverse`
* `Papers.arxiv_2311_05998.layers_reverse_eq`,
  `Papers.arxiv_2311_05998.reflectionMatrix_conj_cellFluxTransferMatrix_reverse`,
  `Papers.arxiv_2311_05998.reflectionMatrix_conj_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.abs_trace_gt_two_of_det_sub_exp_ne_zero`,
  `Papers.arxiv_2311_05998.exists_hyperbolic_eigenvalues`,
  `Papers.arxiv_2311_05998.pow_mul_eigenvector_matrix`
* `Papers.arxiv_2311_05998.transfer_state_nonneg`,
  `Papers.arxiv_2311_05998.transfer_state_nonpos`,
  `Papers.arxiv_2311_05998.localized_mode_secular_eq`,
  `Papers.arxiv_2311_05998.localized_mode_secular_eq_of_band_gap`
* `Papers.arxiv_2311_05998.fluxSegmentMatrix_mulVec_ode_of_secondOrder`,
  `Papers.arxiv_2311_05998.continuousAt_fluxSegmentMatrix`
* `Papers.arxiv_2311_05998.localized_mode_exp_decay_right`,
  `Papers.arxiv_2311_05998.localized_mode_exp_decay_left`
* `Papers.arxiv_2311_05998.localized_mode_exp_decay_right_components`,
  `Papers.arxiv_2311_05998.localized_mode_exp_decay_left_components`
* `Papers.arxiv_2311_05998.nonvacuity_localized_mode_band_gap`,
  `Papers.arxiv_2311_05998.counterexample_lemma5_1_passband`

## References

- `main.tex` (`\label{section:AB}`, and the subsequent spectral
  lemma and decay corollary).
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Matrix Arithmetic Helpers and Determinants -/

private theorem mat2_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat2_apply]

private theorem mat2_mulVec {R : Type*} [CommRing R] (a b c d x y : R) :
    mat2 a b c d *ᵥ ![x, y] = ![a * x + b * y, c * x + d * y] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2_apply]

/-- Determinant of a `2 × 2` matrix constructed via `mat2`. -/
theorem det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  simp [mat2_apply]

/-- Every homogeneous segment matrix `𝒯(l, k)` has determinant `1`. -/
theorem det_segmentMatrix (l k : ℝ) (hk : k ≠ 0) :
    (segmentMatrix l k).det = 1 := by
  rw [segmentMatrix_def, det_mat2]
  have h : Real.cos (k * l) * Real.cos (k * l) -
      Real.sin (k * l) / k * (-k * Real.sin (k * l)) =
      Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2 := by
    field_simp [hk]
    ring
  rw [h, Real.cos_sq_add_sin_sq]

/-- Every flux-coordinate segment matrix has determinant `1`. -/
theorem det_fluxSegmentMatrix (l ε k : ℝ) (hε : ε ≠ 0) (hk : k ≠ 0) :
    (fluxSegmentMatrix l ε k).det = 1 := by
  rw [fluxSegmentMatrix_def, det_mat2]
  have h : Real.cos (k * l) * Real.cos (k * l) -
      ε * Real.sin (k * l) / k * (-(k / ε) * Real.sin (k * l)) =
      Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2 := by
    field_simp [hε, hk]
    ring
  rw [h, Real.cos_sq_add_sin_sq]

private theorem det_list_prod_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (L : List (Matrix n n ℝ)) (hL : ∀ M ∈ L, M.det = 1) :
    L.prod.det = 1 := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    rw [List.prod_cons, Matrix.det_mul, hL M List.mem_cons_self,
      ih (fun A hA ↦ hL A (List.mem_cons_of_mem M hA)), mul_one]

/-- Every piecewise-constant transfer matrix `T_I` has determinant `1`. -/
theorem det_transferMatrix (segs : List (ℝ × ℝ)) (hsegs : ∀ p ∈ segs, p.2 ≠ 0) :
    (transferMatrix segs).det = 1 := by
  rw [transferMatrix_def]
  apply det_list_prod_eq_one
  intro M hM
  rcases List.mem_map.mp hM with ⟨p, hp, rfl⟩
  exact det_segmentMatrix p.1 p.2 (hsegs p (List.mem_reverse.mp hp))

/-- Every flux-coordinate unit-cell transfer matrix has determinant `1`. -/
theorem det_cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    {ε₁ ε₂ k₁ k₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂).det = 1 := by
  rw [LayeredCell.cellFluxTransferMatrix_def]
  apply det_list_prod_eq_one
  intro M hM
  rcases List.mem_map.mp hM with ⟨p, _, rfl⟩
  split_ifs
  · exact det_fluxSegmentMatrix p.1 ε₁ k₁ hε₁ hk₁
  · exact det_fluxSegmentMatrix p.1 ε₂ k₂ hε₂ hk₂

private theorem segmentMatrix_mulVec_ode_within {a b k : ℝ} {u u' : ℝ → ℝ}
    (hab : a ≤ b) (hk : k ≠ 0)
    (hode : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt u (u' x) (Set.Icc a b) x ∧
        HasDerivWithinAt u' (-k ^ 2 * u x) (Set.Icc a b) x) :
    segmentMatrix (b - a) k *ᵥ ![u a, u' a] = ![u b, u' b] := by
  let g₁ : ℝ → ℝ := fun x ↦
    Real.cos (k * (b - x)) * u x + (Real.sin (k * (b - x)) / k) * u' x
  let g₂ : ℝ → ℝ := fun x ↦
    -k * Real.sin (k * (b - x)) * u x + Real.cos (k * (b - x)) * u' x
  have hlin : ∀ x, HasDerivAt (fun t : ℝ ↦ k * (b - t)) (-k) x := fun x ↦ by
    simpa [mul_neg, mul_one] using ((hasDerivAt_id x).const_sub b).const_mul k
  have hcos : ∀ x, HasDerivAt (fun t : ℝ ↦ Real.cos (k * (b - t)))
      (k * Real.sin (k * (b - x))) x := fun x ↦
    (hlin x).cos.congr_deriv (by ring)
  have hg₁ : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g₁ 0 (Set.Icc a b) x := by
    intro x hx
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (k * (b - t)) / k)
        (-Real.cos (k * (b - x))) x :=
      ((hlin x).sin.div_const k).congr_deriv (by field_simp [hk])
    refine (((hcos x).hasDerivWithinAt.mul (hode x hx).1).add
      (hsin.hasDerivWithinAt.mul (hode x hx).2)).congr_deriv ?_
    field_simp [hk]; ring
  have hg₂ : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g₂ 0 (Set.Icc a b) x := by
    intro x hx
    have hksin : HasDerivAt (fun t : ℝ ↦ -k * Real.sin (k * (b - t)))
        (k ^ 2 * Real.cos (k * (b - x))) x :=
      ((hlin x).sin.const_mul (-k)).congr_deriv (by ring)
    refine (((hksin.hasDerivWithinAt.mul (hode x hx).1).add
      ((hcos x).hasDerivWithinAt.mul (hode x hx).2))).congr_deriv (by ring)
  have hconst₁ : g₁ b = g₁ a := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg₁
      (fun _ _ ↦ by simp) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
  have hconst₂ : g₂ b = g₂ a := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg₂
      (fun _ _ ↦ by simp) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
  have hb₁ : g₁ b = u b := by simp [g₁]
  have hb₂ : g₂ b = u' b := by simp [g₂]
  rw [segmentMatrix_def, mat2_mulVec]
  ext i
  fin_cases i <;> dsimp <;> [linarith [hconst₁, hb₁]; linarith [hconst₂, hb₂]]

/-- On any homogeneous interval `[a, b]` where `u'' = -k² u`, the segment transfer matrix
`𝒯(b - a, k)` maps `(u(a), u'(a))ᵀ` to `(u(b), u'(b))ᵀ`. -/
theorem segmentMatrix_mulVec_ode {a b k : ℝ} {u u' : ℝ → ℝ}
    (hab : a ≤ b) (hk : k ≠ 0)
    (hode : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x ∧ HasDerivAt u' (-k ^ 2 * u x) x) :
    segmentMatrix (b - a) k *ᵥ ![u a, u' a] = ![u b, u' b] :=
  segmentMatrix_mulVec_ode_within hab hk
    (fun x hx ↦ ⟨(hode x hx).1.hasDerivWithinAt, (hode x hx).2.hasDerivWithinAt⟩)

private theorem fluxSegmentMatrix_mulVec_ode_within {a b ε k μ₀ ω : ℝ} {u v : ℝ → ℝ}
    (hab : a ≤ b) (hε : ε ≠ 0) (hk : k ≠ 0) (hdisp : μ₀ * ε * ω ^ 2 = k ^ 2)
    (hode : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt u (ε * v x) (Set.Icc a b) x ∧
        HasDerivWithinAt v (-μ₀ * ω ^ 2 * u x) (Set.Icc a b) x) :
    fluxSegmentMatrix (b - a) ε k *ᵥ ![u a, v a] = ![u b, v b] := by
  have hseg : segmentMatrix (b - a) k *ᵥ ![u a, ε * v a] = ![u b, ε * v b] := by
    refine segmentMatrix_mulVec_ode_within hab hk (u' := fun x ↦ ε * v x) ?_
    intro x hx
    refine ⟨(hode x hx).1, ?_⟩
    have hv := (hode x hx).2.const_mul ε
    refine hv.congr_deriv ?_
    calc
      ε * (-μ₀ * ω ^ 2 * u x) = -(μ₀ * ε * ω ^ 2) * u x := by ring
      _ = -k ^ 2 * u x := by rw [hdisp]
  have h0 : (segmentMatrix (b - a) k *ᵥ ![u a, ε * v a]) 0 = u b := by
    rw [hseg]
    rfl
  have h1 : (segmentMatrix (b - a) k *ᵥ ![u a, ε * v a]) 1 = ε * v b := by
    rw [hseg]
    rfl
  rw [segmentMatrix_def, mat2_mulVec] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [fluxSegmentMatrix_def, mat2_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linarith [show ε * Real.sin (k * (b - a)) / k * v a =
        Real.sin (k * (b - a)) / k * (ε * v a) by ring]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    have hmul : ε * (-(k / ε) * Real.sin (k * (b - a)) * u a +
        Real.cos (k * (b - a)) * v a) = ε * v b := by
      have heq : ε * (-(k / ε) * Real.sin (k * (b - a)) * u a +
          Real.cos (k * (b - a)) * v a) =
          -k * Real.sin (k * (b - a)) * u a + Real.cos (k * (b - a)) * (ε * v a) := by
        field_simp [hε]
      linarith
    exact mul_left_cancel₀ hε hmul

/-- On any homogeneous interval `[a, b]` with nonzero permittivity `ε` and wavenumber `k`
satisfying `μ₀ * ε * ω² = k²`, if `(u, v)` solves `u' = ε v` and `v' = -μ₀ ω² u`, then
`fluxSegmentMatrix (b - a) ε k` maps `(u(a), v(a))ᵀ` to `(u(b), v(b))ᵀ`. -/
theorem fluxSegmentMatrix_mulVec_ode {a b ε k μ₀ ω : ℝ} {u v : ℝ → ℝ}
    (hab : a ≤ b) (hε : ε ≠ 0) (hk : k ≠ 0) (hdisp : μ₀ * ε * ω ^ 2 = k ^ 2)
    (hode : ∀ x ∈ Set.Icc a b,
      HasDerivAt u (ε * v x) x ∧ HasDerivAt v (-μ₀ * ω ^ 2 * u x) x) :
    fluxSegmentMatrix (b - a) ε k *ᵥ ![u a, v a] = ![u b, v b] :=
  fluxSegmentMatrix_mulVec_ode_within hab hε hk hdisp
    (fun x hx ↦ ⟨(hode x hx).1.hasDerivWithinAt, (hode x hx).2.hasDerivWithinAt⟩)

/-- On any homogeneous interval `[a, b]` with nonzero permittivity `ε ≠ 0` and wavenumber `k ≠ 0`
where `u'' = -k² u`, `fluxSegmentMatrix (b - a) ε k` maps the flux state `(u(a), (1/ε) u'(a))ᵀ`
to `(u(b), (1/ε) u'(b))ᵀ`. -/
theorem fluxSegmentMatrix_mulVec_ode_of_secondOrder {a b ε k : ℝ} {u u' : ℝ → ℝ}
    (hab : a ≤ b) (hε : ε ≠ 0) (hk : k ≠ 0)
    (hode : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x ∧ HasDerivAt u' (-k ^ 2 * u x) x) :
    fluxSegmentMatrix (b - a) ε k *ᵥ ![u a, (1 / ε) * u' a] = ![u b, (1 / ε) * u' b] := by
  have hseg := segmentMatrix_mulVec_ode hab hk hode
  have h0 : (segmentMatrix (b - a) k *ᵥ ![u a, u' a]) 0 = u b := by rw [hseg]; rfl
  have h1 : (segmentMatrix (b - a) k *ᵥ ![u a, u' a]) 1 = u' b := by rw [hseg]; rfl
  rw [segmentMatrix_def, mat2_mulVec] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [fluxSegmentMatrix_def, mat2_mulVec]
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [← h0]; field_simp [hε]
  · rw [← h1]; field_simp [hε]

/-- Continuity of `fluxSegmentMatrix l ε k` in `(ε, k)` away from `ε = 0` and `k = 0`. -/
theorem continuousAt_fluxSegmentMatrix (l : ℝ) {ε₀ k₀ : ℝ} (hε₀ : ε₀ ≠ 0) (hk₀ : k₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ fluxSegmentMatrix l p.1 p.2) (ε₀, k₀) := by
  simp_rw [fluxSegmentMatrix_def, mat2_def]
  change ContinuousAt (fun p : ℝ × ℝ ↦ fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (p.2 * l) else p.1 * Real.sin (p.2 * l) / p.2)
    else (if j = 0 then -(p.2 / p.1) * Real.sin (p.2 * l) else Real.cos (p.2 * l))) (ε₀, k₀)
  rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
  · fun_prop
  · fun_prop (disch := assumption)
  · fun_prop (disch := assumption)
  · fun_prop

/-- Propagation of `(u, u')ᵀ` across a piecewise-constant segment list `segs` starting at
`x₀`, assuming interface continuity of `(u, u')` and the segment ODE on each `[aᵢ, bᵢ]`. -/
theorem transferMatrix_mulVec (segs : List (ℝ × ℝ)) (x₀ : ℝ) (u u' : ℝ → ℝ)
    (hlen : ∀ p ∈ segs, 0 ≤ p.1) (hk : ∀ p ∈ segs, p.2 ≠ 0)
    (hode : ∀ (i : ℕ) (hi : i < segs.length),
      let a := x₀ + ((segs.take i).map Prod.fst).sum
      let b := a + segs[i].1
      ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt u (u' x) (Set.Icc a b) x ∧
          HasDerivWithinAt u' (-segs[i].2 ^ 2 * u x) (Set.Icc a b) x) :
    transferMatrix segs *ᵥ ![u x₀, u' x₀] =
      ![u (x₀ + (segs.map Prod.fst).sum), u' (x₀ + (segs.map Prod.fst).sum)] := by
  induction segs generalizing x₀ with
  | nil =>
    rw [transferMatrix_def]
    simp
  | cons seg rest ih =>
    have hsplit : transferMatrix (seg :: rest) =
        transferMatrix rest * segmentMatrix seg.1 seg.2 := by
      rw [transferMatrix_def, List.reverse_cons, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, transferMatrix_def]
    have hseg0_len : 0 ≤ seg.1 := hlen seg List.mem_cons_self
    have hseg0_k : seg.2 ≠ 0 := hk seg List.mem_cons_self
    have hseg0 : segmentMatrix seg.1 seg.2 *ᵥ ![u x₀, u' x₀] =
        ![u (x₀ + seg.1), u' (x₀ + seg.1)] := by
      have hode0 := hode 0 (by simp)
      simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero,
        List.getElem_cons_zero] at hode0
      have h := segmentMatrix_mulVec_ode_within (le_add_of_nonneg_right hseg0_len)
        hseg0_k hode0
      rwa [add_sub_cancel_left] at h
    have hrest := ih (x₀ + seg.1)
      (fun p hp ↦ hlen p (List.mem_cons_of_mem seg hp))
      (fun p hp ↦ hk p (List.mem_cons_of_mem seg hp))
      (fun i hi ↦ by
        have hode_i := hode (i + 1) (Nat.succ_lt_succ hi)
        have hsum : x₀ + (((seg :: rest).take (i + 1)).map Prod.fst).sum =
            x₀ + seg.1 + ((rest.take i).map Prod.fst).sum := by
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          ring
        simpa only [hsum, List.getElem_cons_succ] using hode_i)
    rw [hsplit, ← mulVec_mulVec, hseg0, hrest]
    simp only [List.map_cons, List.sum_cons, add_assoc]

private theorem list_fluxTransferMatrix_mulVec (segs : List (ℝ × Bool))
    (x₀ ε₁ ε₂ k₁ k₂ μ₀ ω : ℝ) (u v : ℝ → ℝ)
    (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hdisp₁ : μ₀ * ε₁ * ω ^ 2 = k₁ ^ 2) (hdisp₂ : μ₀ * ε₂ * ω ^ 2 = k₂ ^ 2)
    (hlen : ∀ p ∈ segs, 0 ≤ p.1)
    (hode : ∀ (i : ℕ) (hi : i < segs.length),
      let a := x₀ + ((segs.take i).map Prod.fst).sum
      let b := a + segs[i].1
      let ε := if segs[i].2 then ε₁ else ε₂
      ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt u (ε * v x) (Set.Icc a b) x ∧
          HasDerivWithinAt v (-μ₀ * ω ^ 2 * u x) (Set.Icc a b) x) :
    (segs.reverse.map fun p ↦
      if p.2 then fluxSegmentMatrix p.1 ε₁ k₁ else fluxSegmentMatrix p.1 ε₂ k₂).prod *ᵥ
        ![u x₀, v x₀] =
      ![u (x₀ + (segs.map Prod.fst).sum), v (x₀ + (segs.map Prod.fst).sum)] := by
  induction segs generalizing x₀ with
  | nil => simp
  | cons seg rest ih =>
    have hsplit : ((seg :: rest).reverse.map fun p ↦
        if p.2 then fluxSegmentMatrix p.1 ε₁ k₁ else fluxSegmentMatrix p.1 ε₂ k₂).prod =
        (rest.reverse.map fun p ↦
          if p.2 then fluxSegmentMatrix p.1 ε₁ k₁ else fluxSegmentMatrix p.1 ε₂ k₂).prod *
          (if seg.2 then fluxSegmentMatrix seg.1 ε₁ k₁
            else fluxSegmentMatrix seg.1 ε₂ k₂) := by
      simp [List.reverse_cons]
    have hseg0_len : 0 ≤ seg.1 := hlen seg List.mem_cons_self
    have hode0 := hode 0 (by simp)
    simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero,
      List.getElem_cons_zero] at hode0
    have hseg0 : (if seg.2 then fluxSegmentMatrix seg.1 ε₁ k₁
        else fluxSegmentMatrix seg.1 ε₂ k₂) *ᵥ ![u x₀, v x₀] =
        ![u (x₀ + seg.1), v (x₀ + seg.1)] := by
      cases hty : seg.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [hty, Bool.false_eq_true, ↓reduceIte] at hode0
        have h := fluxSegmentMatrix_mulVec_ode_within (le_add_of_nonneg_right hseg0_len)
          hε₂ hk₂ hdisp₂ hode0
        rwa [add_sub_cancel_left] at h
      · simp only [↓reduceIte]
        simp only [hty, ↓reduceIte] at hode0
        have h := fluxSegmentMatrix_mulVec_ode_within (le_add_of_nonneg_right hseg0_len)
          hε₁ hk₁ hdisp₁ hode0
        rwa [add_sub_cancel_left] at h
    have hrest := ih (x₀ + seg.1)
      (fun p hp ↦ hlen p (List.mem_cons_of_mem seg hp))
      (fun i hi ↦ by
        have hode_i := hode (i + 1) (Nat.succ_lt_succ hi)
        have hsum : x₀ + (((seg :: rest).take (i + 1)).map Prod.fst).sum =
            x₀ + seg.1 + ((rest.take i).map Prod.fst).sum := by
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          ring
        simpa only [hsum, List.getElem_cons_succ] using hode_i)
    rw [hsplit, ← mulVec_mulVec, hseg0, hrest]
    simp only [List.map_cons, List.sum_cons, add_assoc]

private theorem list_flatMap_pair_sum {α : Type*} (f g : α → ℝ) (l : List α) :
    (l.flatMap fun j ↦ [f j, g j]).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [ih]
    ring

private theorem layers_sum_fst {N : ℕ} (c : LayeredCell N) :
    (c.layers.map Prod.fst).sum = c.totalLength := by
  rw [LayeredCell.layers_def, LayeredCell.totalLength_def]
  simp only [List.map_append, List.map_flatMap, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [list_flatMap_pair_sum, ← Fin.sum_univ_def, ← Fin.sum_univ_def, Fin.sum_univ_castSucc]
  ring

/-- Propagation of flux coordinates `(u, v)ᵀ` (with `v = (1 / ε) u'` continuous across
interfaces) across an entire `LayeredCell N` starting at `x₀`. -/
theorem cellFluxTransferMatrix_mulVec {N : ℕ} (c : LayeredCell N)
    {x₀ ε₁ ε₂ k₁ k₂ μ₀ ω : ℝ} {u v : ℝ → ℝ}
    (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hdisp₁ : μ₀ * ε₁ * ω ^ 2 = k₁ ^ 2) (hdisp₂ : μ₀ * ε₂ * ω ^ 2 = k₂ ^ 2)
    (hlen₁ : ∀ i : Fin (N + 1), 0 ≤ c.lengths₁ i)
    (hlen₂ : ∀ j : Fin N, 0 ≤ c.lengths₂ j)
    (hode : ∀ (i : ℕ) (hi : i < c.layers.length),
      let a := x₀ + ((c.layers.take i).map Prod.fst).sum
      let b := a + c.layers[i].1
      let ε := if c.layers[i].2 then ε₁ else ε₂
      ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt u (ε * v x) (Set.Icc a b) x ∧
          HasDerivWithinAt v (-μ₀ * ω ^ 2 * u x) (Set.Icc a b) x) :
    c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂ *ᵥ ![u x₀, v x₀] =
      ![u (x₀ + c.totalLength), v (x₀ + c.totalLength)] := by
  have hlen : ∀ p ∈ c.layers, 0 ≤ p.1 := by
    intro p hp
    rw [LayeredCell.layers_def] at hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_cons,
      List.not_mem_nil, or_false, true_and] at hp
    rcases hp with ⟨j, rfl | rfl⟩ | rfl
    · exact hlen₁ j.castSucc
    · exact hlen₂ j
    · exact hlen₁ (Fin.last N)
  rw [LayeredCell.cellFluxTransferMatrix_def, ← layers_sum_fst c]
  exact list_fluxTransferMatrix_mulVec c.layers x₀ ε₁ ε₂ k₁ k₂ μ₀ ω u v
    hε₁ hε₂ hk₁ hk₂ hdisp₁ hdisp₂ hlen hode

/-! ### Spatial Reflection Matrix Symmetry -/

/-- The spatial reflection matrix `S = diag(1, -1)` satisfies `S² = I`. -/
theorem reflectionMatrix_sq :
    reflectionMatrix * reflectionMatrix = 1 := by
  rw [reflectionMatrix_def, mat2_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2_apply]

/-- Reflection conjugation inverts every homogeneous segment matrix:
`S * 𝒯(l, k) * S * 𝒯(l, k) = I`. -/
theorem reflectionMatrix_conj_segmentMatrix (l k : ℝ) (hk : k ≠ 0) :
    reflectionMatrix * segmentMatrix l k * reflectionMatrix * segmentMatrix l k = 1 := by
  have hM : reflectionMatrix * segmentMatrix l k * reflectionMatrix * segmentMatrix l k =
      mat2 (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) 0 0
        (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) := by
    rw [reflectionMatrix_def, segmentMatrix_def, mat2_mul, mat2_mul, mat2_mul]
    congr 1
    · field_simp [hk]; ring
    · ring
    · ring
    · field_simp [hk]; ring
  rw [hM, Real.cos_sq_add_sin_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2_apply]

/-- Reflection conjugation inverts every flux-coordinate segment matrix. -/
theorem reflectionMatrix_conj_fluxSegmentMatrix (l ε k : ℝ) (hε : ε ≠ 0) (hk : k ≠ 0) :
    reflectionMatrix * fluxSegmentMatrix l ε k * reflectionMatrix *
      fluxSegmentMatrix l ε k = 1 := by
  have hM : reflectionMatrix * fluxSegmentMatrix l ε k * reflectionMatrix *
      fluxSegmentMatrix l ε k =
      mat2 (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) 0 0
        (Real.cos (k * l) ^ 2 + Real.sin (k * l) ^ 2) := by
    rw [reflectionMatrix_def, fluxSegmentMatrix_def, mat2_mul, mat2_mul, mat2_mul]
    congr 1
    · field_simp [hε, hk]; ring
    · ring
    · ring
    · field_simp [hε, hk]; ring
  rw [hM, Real.cos_sq_add_sin_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2_apply]

private theorem reflectionMatrix_conj_list_prod (L : List (Matrix (Fin 2) (Fin 2) ℝ))
    (hL : ∀ M ∈ L, reflectionMatrix * M * reflectionMatrix * M = 1) :
    reflectionMatrix * L.reverse.prod * reflectionMatrix * L.prod = 1 := by
  induction L with
  | nil =>
    simp [reflectionMatrix_sq]
  | cons M Ms ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons]
    have hM := hL M List.mem_cons_self
    have hMs := ih (fun A hA ↦ hL A (List.mem_cons_of_mem M hA))
    have hMSM : M * reflectionMatrix * M = reflectionMatrix := by
      calc M * reflectionMatrix * M
          = (reflectionMatrix * reflectionMatrix) * (M * reflectionMatrix * M) := by
            rw [reflectionMatrix_sq, one_mul]
        _ = reflectionMatrix * (reflectionMatrix * M * reflectionMatrix * M) := by
            simp only [mul_assoc]
        _ = reflectionMatrix := by rw [hM, mul_one]
    calc reflectionMatrix * (Ms.reverse.prod * M) * reflectionMatrix * (M * Ms.prod)
        = reflectionMatrix * Ms.reverse.prod * (M * reflectionMatrix * M) * Ms.prod := by
          simp only [mul_assoc]
      _ = reflectionMatrix * Ms.reverse.prod * reflectionMatrix * Ms.prod := by rw [hMSM]
      _ = 1 := hMs

/-- Reflection conjugation relates forward and reversed segment transfer matrices:
`S * T_{segs.reverse} * S * T_{segs} = I`. -/
theorem reflectionMatrix_conj_transferMatrix_reverse (segs : List (ℝ × ℝ))
    (hsegs : ∀ p ∈ segs, p.2 ≠ 0) :
    reflectionMatrix * transferMatrix segs.reverse * reflectionMatrix *
      transferMatrix segs = 1 := by
  rw [transferMatrix_def, transferMatrix_def, List.reverse_reverse]
  have h := reflectionMatrix_conj_list_prod
    (segs.reverse.map fun p ↦ segmentMatrix p.1 p.2)
    (by
      intro M hM
      rcases List.mem_map.mp hM with ⟨p, hp, rfl⟩
      exact reflectionMatrix_conj_segmentMatrix p.1 p.2 (hsegs p (List.mem_reverse.mp hp)))
  rwa [← List.map_reverse, List.reverse_reverse] at h

private theorem finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [List.length_finRange] at hi₁
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      simp
    · have hieq : i = n := by omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp
      rfl

private def altList (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : List (ℝ × Bool) :=
  ((List.finRange n).flatMap fun j ↦ [(a j.castSucc, true), (b j, false)]) ++
    [(a (Fin.last n), true)]

private theorem altList_succ (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ) :
    altList (n + 1) a b =
      (a 0, true) :: (b 0, false) :: altList n (fun i ↦ a i.succ) (fun j ↦ b j.succ) := by
  simp only [altList, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
    Fin.castSucc_zero, List.cons_append, List.nil_append]
  rfl

private theorem altList_succ_last (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ) :
    altList (n + 1) a b =
      altList n (fun i ↦ a i.castSucc) (fun j ↦ b j.castSucc) ++
        [(b (Fin.last n), false), (a (Fin.last (n + 1)), true)] := by
  simp only [altList, finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.append_assoc]

private theorem altList_reverse (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (altList n a b).reverse = altList n (fun i ↦ a i.rev) (fun j ↦ b j.rev) := by
  induction n with
  | zero =>
    simp [altList]
  | succ n ih =>
    rw [altList_succ, List.reverse_cons, List.reverse_cons, ih, altList_succ_last]
    have ha : (fun i : Fin (n + 1) ↦ a i.rev.succ) = fun i ↦ a i.castSucc.rev := by
      ext i
      congr 1
      ext
      simp [Fin.rev]
      omega
    have hb : (fun j : Fin n ↦ b j.rev.succ) = fun j ↦ b j.castSucc.rev := by
      ext j
      congr 1
      ext
      simp [Fin.rev]
      omega
    have hb0 : b 0 = b (Fin.last n).rev := by
      congr 1
      ext
      simp [Fin.rev]
    have ha0 : a 0 = a (Fin.last (n + 1)).rev := by
      congr 1
      ext
      simp [Fin.rev]
    rw [ha, hb, hb0, ha0, List.append_assoc, List.singleton_append]

/-- Reversing a `LayeredCell` reverses its alternating layer list. -/
theorem layers_reverse_eq {N : ℕ} (c : LayeredCell N) :
    c.reverse.layers = c.layers.reverse := by
  have h1 : c.reverse.layers = altList N c.reverse.lengths₁ c.reverse.lengths₂ :=
    LayeredCell.layers_def c.reverse
  have h2 : c.layers = altList N c.lengths₁ c.lengths₂ := LayeredCell.layers_def c
  rw [h1, h2, altList_reverse]
  congr 1 <;> ext k <;> simp

/-- For any (possibly asymmetric) layered unit cell, reflection conjugation relates the reversed
and forward flux transfer matrices: `S * T_rev * S * T = I` and
`(S * T_rev * S)^m * T^m = I` for all `m : ℕ`. -/
theorem reflectionMatrix_conj_cellFluxTransferMatrix_reverse {N : ℕ} (c : LayeredCell N)
    {ε₁ ε₂ k₁ k₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    let T := c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂
    let T_rev := c.reverse.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂
    reflectionMatrix * T_rev * reflectionMatrix * T = 1 ∧
      ∀ m : ℕ, (reflectionMatrix * T_rev * reflectionMatrix) ^ m * T ^ m = 1 := by
  intro T T_rev
  have h1 : reflectionMatrix * T_rev * reflectionMatrix * T = 1 := by
    dsimp [T, T_rev]
    rw [LayeredCell.cellFluxTransferMatrix_def, LayeredCell.cellFluxTransferMatrix_def,
      layers_reverse_eq, List.reverse_reverse]
    let L := c.layers.reverse.map fun p ↦
      if p.2 then fluxSegmentMatrix p.1 ε₁ k₁ else fluxSegmentMatrix p.1 ε₂ k₂
    have hconj := reflectionMatrix_conj_list_prod L (by
      intro M hM
      rcases List.mem_map.mp hM with ⟨p, _, rfl⟩
      split_ifs
      · exact reflectionMatrix_conj_fluxSegmentMatrix p.1 ε₁ k₁ hε₁ hk₁
      · exact reflectionMatrix_conj_fluxSegmentMatrix p.1 ε₂ k₂ hε₂ hk₂)
    dsimp only [L] at hconj
    rw [← List.map_reverse, List.reverse_reverse] at hconj
    exact hconj
  refine ⟨h1, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    calc (reflectionMatrix * T_rev * reflectionMatrix) ^ (m + 1) * T ^ (m + 1)
        = (reflectionMatrix * T_rev * reflectionMatrix) ^ m *
            ((reflectionMatrix * T_rev * reflectionMatrix) * T) * T ^ m := by
          rw [pow_succ, pow_succ']
          simp only [mul_assoc]
      _ = (reflectionMatrix * T_rev * reflectionMatrix) ^ m * T ^ m := by
          rw [h1, mul_one]
      _ = 1 := ih

/-- For a mirror-symmetric layered unit cell, `S * T * S * T = I` and
`(S * T * S)^m * T^m = I` for all `m : ℕ`. -/
theorem reflectionMatrix_conj_cellFluxTransferMatrix {N : ℕ} {c : LayeredCell N}
    (hsym : c.IsSymmetric) {ε₁ ε₂ k₁ k₂ : ℝ}
    (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    let T := c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂
    reflectionMatrix * T * reflectionMatrix * T = 1 ∧
      ∀ m : ℕ, (reflectionMatrix * T * reflectionMatrix) ^ m * T ^ m = 1 := by
  have h := reflectionMatrix_conj_cellFluxTransferMatrix_reverse c hε₁ hε₂ hk₁ hk₂
  simpa only [c.reverse_eq_self_of_isSymmetric hsym] using h

/-! ### Spectral Properties of Transfer Matrices in Band Gaps -/

private theorem det_complex_sub_scalar (T : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (T.map Complex.ofReal - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      z ^ 2 - (T.trace : ℂ) * z + (T.det : ℂ) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul, mul_one, zero_ne_one, one_ne_zero, mul_zero, sub_zero,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- Discriminant bound in a band gap: if `det(T) = 1` and `det(T - e^{iκ} I) ≠ 0` for all
real `κ`, then `|tr(T)| > 2`. -/
theorem abs_trace_gt_two_of_det_sub_exp_ne_zero (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : T.det = 1)
    (hgap : ∀ κ : ℝ,
      (T.map Complex.ofReal -
        Complex.exp (Complex.I * κ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0) :
    2 < |T.trace| := by
  by_contra hle
  push Not at hle
  obtain ⟨hlo, hhi⟩ := abs_le.mp hle
  have hlo' : -1 ≤ T.trace / 2 := by linarith
  have hhi' : T.trace / 2 ≤ 1 := by linarith
  let κ : ℝ := Real.arccos (T.trace / 2)
  have hcos : Real.cos κ = T.trace / 2 := Real.cos_arccos hlo' hhi'
  have hcosC : (2 : ℂ) * Complex.cos κ = (T.trace : ℂ) := by
    have h1 : (2 : ℝ) * Real.cos κ = T.trace := by linarith
    exact_mod_cast h1
  let z : ℂ := Complex.exp (Complex.I * κ)
  have hz_quad : z ^ 2 - (T.trace : ℂ) * z + 1 = 0 := by
    have hexp : z + Complex.exp (-(Complex.I * κ)) = 2 * Complex.cos κ := by
      dsimp [z]
      rw [Complex.cos, mul_comm (κ : ℂ) Complex.I]
      ring
    have hinv : z * Complex.exp (-(Complex.I * κ)) = 1 := by
      dsimp [z]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc z ^ 2 - (T.trace : ℂ) * z + 1
        = z ^ 2 - (z + Complex.exp (-(Complex.I * κ))) * z +
            z * Complex.exp (-(Complex.I * κ)) := by
          rw [hexp, hcosC, hinv]
      _ = 0 := by ring
  have hdet0 : (T.map Complex.ofReal - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [det_complex_sub_scalar, hdet, Complex.ofReal_one, hz_quad]
  exact hgap κ hdet0

private noncomputable def eigvec2 (T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : ℝ × ℝ :=
  if T 0 1 ≠ 0 ∨ T 0 0 ≠ lam then (T 0 1, lam - T 0 0)
  else (lam - T 1 1, T 1 0)

private theorem eigvec2_spec (T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (hchar : lam ^ 2 - T.trace * lam + T.det = 0) :
    (T 0 0 * (eigvec2 T lam).1 + T 0 1 * (eigvec2 T lam).2 = lam * (eigvec2 T lam).1) ∧
    (T 1 0 * (eigvec2 T lam).1 + T 1 1 * (eigvec2 T lam).2 = lam * (eigvec2 T lam).2) := by
  have hchar' : (lam - T 0 0) * (lam - T 1 1) - T 0 1 * T 1 0 = 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hchar
    linarith
  dsimp [eigvec2]
  split_ifs with h
  · constructor
    · ring
    · linarith
  · push Not at h
    rcases h with ⟨h01, h00⟩
    constructor
    · rw [h01, h00]
      ring
    · ring

private theorem eigvec2_ne_zero (T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (htr : 2 < |T.trace|) (hdet : T.det = 1) :
    (eigvec2 T lam).1 ≠ 0 ∨ (eigvec2 T lam).2 ≠ 0 := by
  dsimp [eigvec2]
  split_ifs with h
  · rcases h with h01 | h00
    · exact Or.inl h01
    · exact Or.inr (sub_ne_zero.mpr (Ne.symm h00))
  · push Not at h
    rcases h with ⟨h01, h00⟩
    by_contra hzero
    push Not at hzero
    rcases hzero with ⟨h11, h10⟩
    dsimp at h11 h10
    have h11' : T 1 1 = lam := (sub_eq_zero.mp h11).symm
    have htr_eq : T.trace = 2 * lam := by
      rw [Matrix.trace_fin_two, h00, h11']
      ring
    have hdet_eq : T.det = lam ^ 2 := by
      rw [Matrix.det_fin_two, h00, h11', h01, h10]
      ring
    have hsq : lam ^ 2 = 1 := by linarith
    have habs : |T.trace| = 2 := by
      rw [htr_eq, abs_mul, Nat.abs_ofNat]
      have hlam1 : |lam| = 1 := by
        nlinarith [sq_abs lam, abs_nonneg lam]
      linarith
    linarith

/-- Hyperbolic diagonalization: if `det(T) = 1` and `|tr(T)| > 2`, then `T` diagonalizes
over `ℝ` with real eigenvalues `|lam₁| < 1 < |lam₂|` satisfying `lam₁ * lam₂ = 1`. -/
theorem exists_hyperbolic_eigenvalues (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : T.det = 1) (htr : 2 < |T.trace|) :
    ∃ (lam₁ lam₂ : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ),
      |lam₁| < 1 ∧ 1 < |lam₂| ∧ lam₁ * lam₂ = 1 ∧ lam₁ + lam₂ = T.trace ∧ lam₁ ≠ lam₂ ∧
      V.det ≠ 0 ∧ T * V = V * mat2 lam₁ 0 0 lam₂ := by
  set t := T.trace
  have ht2 : 4 < t ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  set s := Real.sqrt (t ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by linarith)
  let rp := (t + s) / 2
  let rm := (t - s) / 2
  have hsum : rp + rm = t := by dsimp [rp, rm]; ring
  have hprod : rp * rm = 1 := by
    dsimp [rp, rm]
    nlinarith [hs_sq]
  have hrp_char : rp ^ 2 - t * rp + T.det = 0 := by
    rw [hdet]
    calc rp ^ 2 - t * rp + 1
        = rp ^ 2 - (rp + rm) * rp + rp * rm := by rw [← hsum, hprod]
      _ = 0 := by ring
  have hrm_char : rm ^ 2 - t * rm + T.det = 0 := by
    rw [hdet]
    calc rm ^ 2 - t * rm + 1
        = rm ^ 2 - (rp + rm) * rm + rp * rm := by rw [← hsum, hprod]
      _ = 0 := by ring
  have hroots : ∃ lam₁ lam₂ : ℝ,
      |lam₁| < 1 ∧ 1 < |lam₂| ∧ lam₁ * lam₂ = 1 ∧ lam₁ + lam₂ = t ∧
      lam₁ ^ 2 - t * lam₁ + T.det = 0 ∧ lam₂ ^ 2 - t * lam₂ + T.det = 0 := by
    have ht_ne : t ≠ 0 := by
      intro h0
      simp only [t, h0, abs_zero] at htr
      norm_num at htr
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have ht_lt : t < -2 := by
        have := (abs_of_neg ht_neg) ▸ htr
        linarith
      have hrm_abs : 1 < |rm| := by
        have h1 : rm < -1 := by dsimp [rm]; linarith
        rw [abs_of_neg (by linarith)]
        linarith
      have hrp_abs : |rp| < 1 := by
        have h1 : |rp| * |rm| = 1 := by rw [← abs_mul, hprod, abs_one]
        nlinarith [abs_nonneg rp]
      exact ⟨rp, rm, hrp_abs, hrm_abs, hprod, hsum, hrp_char, hrm_char⟩
    · have ht_gt : 2 < t := by
        have := (abs_of_pos ht_pos) ▸ htr
        linarith
      have hrp_abs : 1 < |rp| := by
        have h1 : 1 < rp := by dsimp [rp]; linarith
        rw [abs_of_pos (by linarith)]
        exact h1
      have hrm_abs : |rm| < 1 := by
        have h1 : |rm| * |rp| = 1 := by rw [← abs_mul, mul_comm, hprod, abs_one]
        nlinarith [abs_nonneg rm]
      exact ⟨rm, rp, hrm_abs, hrp_abs, by linarith [mul_comm rm rp, hprod],
        by linarith [hsum], hrm_char, hrp_char⟩
  obtain ⟨lam₁, lam₂, h1, h2, hp, hs, hc1, hc2⟩ := hroots
  have hne : lam₁ ≠ lam₂ := by
    intro heq
    subst heq
    linarith
  let v₁ := eigvec2 T lam₁
  let v₂ := eigvec2 T lam₂
  let V := mat2 v₁.1 v₂.1 v₁.2 v₂.2
  have hv₁ := eigvec2_spec T lam₁ hc1
  have hv₂ := eigvec2_spec T lam₂ hc2
  have hv₁_ne := eigvec2_ne_zero T lam₁ htr hdet
  have hv₂_ne := eigvec2_ne_zero T lam₂ htr hdet
  have hdiag : T * V = V * mat2 lam₁ 0 0 lam₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mat2_apply, V]
    · linarith [hv₁.1]
    · linarith [hv₂.1]
    · linarith [hv₁.2]
    · linarith [hv₂.2]
  have hVdet : V.det ≠ 0 := by
    rw [det_mat2]
    intro hdet0
    have hcross : v₁.1 * v₂.2 = v₂.1 * v₁.2 := sub_eq_zero.mp hdet0
    have hdiff1 : (lam₁ - lam₂) * (v₁.1 * v₂.1) = 0 := by
      calc (lam₁ - lam₂) * (v₁.1 * v₂.1)
          = (lam₁ * v₁.1) * v₂.1 - v₁.1 * (lam₂ * v₂.1) := by ring
        _ = (T 0 0 * v₁.1 + T 0 1 * v₁.2) * v₂.1 -
              v₁.1 * (T 0 0 * v₂.1 + T 0 1 * v₂.2) := by rw [hv₁.1, hv₂.1]
        _ = T 0 1 * (v₂.1 * v₁.2 - v₁.1 * v₂.2) := by ring
        _ = 0 := by rw [hcross, sub_self, mul_zero]
    have hdiff2 : (lam₁ - lam₂) * (v₁.2 * v₂.2) = 0 := by
      calc (lam₁ - lam₂) * (v₁.2 * v₂.2)
          = (lam₁ * v₁.2) * v₂.2 - v₁.2 * (lam₂ * v₂.2) := by ring
        _ = (T 1 0 * v₁.1 + T 1 1 * v₁.2) * v₂.2 -
              v₁.2 * (T 1 0 * v₂.1 + T 1 1 * v₂.2) := by rw [hv₁.2, hv₂.2]
        _ = T 1 0 * (v₁.1 * v₂.2 - v₂.1 * v₁.2) := by ring
        _ = 0 := by rw [hcross, sub_self, mul_zero]
    have hsub_ne : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
    have hp1 : v₁.1 * v₂.1 = 0 := (mul_eq_zero.mp hdiff1).resolve_left hsub_ne
    have hp2 : v₁.2 * v₂.2 = 0 := (mul_eq_zero.mp hdiff2).resolve_left hsub_ne
    rcases hv₁_ne with h11 | h12
    · have h21 : v₂.1 = 0 := (mul_eq_zero.mp hp1).resolve_left h11
      rw [h21, zero_mul] at hcross
      have h22 : v₂.2 = 0 := (mul_eq_zero.mp hcross).resolve_left h11
      rcases hv₂_ne with h | h <;> exact h (by assumption)
    · have h22 : v₂.2 = 0 := (mul_eq_zero.mp hp2).resolve_left h12
      rw [h22, mul_zero] at hcross
      have h21 : v₂.1 = 0 := (mul_eq_zero.mp hcross.symm).resolve_right h12
      rcases hv₂_ne with h | h <;> exact h (by assumption)
  exact ⟨lam₁, lam₂, V, h1, h2, hp, hs, hne, hVdet, hdiag⟩

/-- Iteration of hyperbolic diagonalization: `T^n * V = V * diag(lam₁^n, lam₂^n)`. -/
theorem pow_mul_eigenvector_matrix {T V : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    (hdiag : T * V = V * mat2 lam₁ 0 0 lam₂) (n : ℕ) :
    T ^ n * V = V * mat2 (lam₁ ^ n) 0 0 (lam₂ ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    have hid : mat2 (1 : ℝ) 0 0 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat2_apply]
    rw [hid, mul_one]
  | succ n ih =>
    calc T ^ (n + 1) * V
        = T ^ n * (T * V) := by rw [pow_succ, mul_assoc]
      _ = (T ^ n * V) * mat2 lam₁ 0 0 lam₂ := by rw [hdiag, mul_assoc]
      _ = V * (mat2 (lam₁ ^ n) 0 0 (lam₂ ^ n) * mat2 lam₁ 0 0 lam₂) := by rw [ih, mul_assoc]
      _ = V * mat2 (lam₁ ^ (n + 1)) 0 0 (lam₂ ^ (n + 1)) := by
          rw [mat2_mul]
          simp [pow_succ]

/-! ### Secular Equation and Exponential Decay -/

/-- Forward transfer propagation for `n ≥ 0`: `y(n) = T_B^n y(0)`. -/
theorem transfer_state_nonneg {T_B : Matrix (Fin 2) (Fin 2) ℝ} {y : ℤ → Fin 2 → ℝ}
    (hstep : ∀ n : ℤ, 0 ≤ n → y (n + 1) = T_B *ᵥ y n) (n : ℕ) :
    y (n : ℤ) = T_B ^ n *ᵥ y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    rw [Nat.cast_succ, hstep (n : ℤ) hn, ih, pow_succ', mulVec_mulVec]

/-- Backward transfer propagation for `n ≤ 0`: `y(-n) = S T_A^n S y(0)`. -/
theorem transfer_state_nonpos {T_A : Matrix (Fin 2) (Fin 2) ℝ} {y : ℤ → Fin 2 → ℝ}
    (hstep : ∀ n : ℤ, n ≤ 0 → y (n - 1) = (reflectionMatrix * T_A * reflectionMatrix) *ᵥ y n)
    (n : ℕ) :
    y (-(n : ℤ)) = (reflectionMatrix * T_A ^ n * reflectionMatrix) *ᵥ y 0 := by
  induction n with
  | zero =>
    simp [reflectionMatrix_sq]
  | succ n ih =>
    have hn : -(n : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)
    have hcast : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
    rw [hcast, hstep (-(n : ℤ)) hn, ih, mulVec_mulVec]
    congr 1
    calc (reflectionMatrix * T_A * reflectionMatrix) *
            (reflectionMatrix * T_A ^ n * reflectionMatrix)
        = reflectionMatrix * T_A * (reflectionMatrix * reflectionMatrix) *
            T_A ^ n * reflectionMatrix := by simp only [mul_assoc]
      _ = reflectionMatrix * (T_A * T_A ^ n) * reflectionMatrix := by
          rw [reflectionMatrix_sq, mul_one]
          simp only [mul_assoc]
      _ = reflectionMatrix * T_A ^ (n + 1) * reflectionMatrix := by
          rw [← pow_succ']

private theorem reflectionMatrix_mulVec_apply (v : Fin 2 → ℝ) :
    reflectionMatrix *ᵥ v = ![v 0, -v 1] := by
  ext i
  fin_cases i <;>
    simp [reflectionMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2_apply]

private theorem decay_mode_coordinates
    {T V : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ} {z : ℕ → Fin 2 → ℝ}
    (h2 : 1 < |lam₂|) (hV : V.det ≠ 0)
    (hdiag : T * V = V * mat2 lam₁ 0 0 lam₂)
    (hpow : ∀ n : ℕ, z n = T ^ n *ᵥ z 0)
    (htend : Tendsto z atTop (𝓝 0)) :
    ∃ c₀ : ℝ, z 0 = ![V 0 0 * c₀, V 1 0 * c₀] ∧
      ∀ n : ℕ, z n = (lam₁ ^ n) • z 0 := by
  have hinv : IsUnit V.det := Ne.isUnit hV
  let c : Fin 2 → ℝ := V⁻¹ *ᵥ z 0
  have hVc : V *ᵥ c = z 0 := by
    dsimp [c]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv V hinv, Matrix.one_mulVec]
  have hzn : ∀ n : ℕ, z n = V *ᵥ ![lam₁ ^ n * c 0, lam₂ ^ n * c 1] := by
    intro n
    rw [hpow n, ← hVc, mulVec_mulVec, pow_mul_eigenvector_matrix hdiag n, ← mulVec_mulVec]
    congr 1
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2_apply]
  have hc1 : c 1 = 0 := by
    by_contra hc1_ne
    have hlin : Tendsto (fun n : ℕ ↦ (V⁻¹ *ᵥ z n) 1) atTop (𝓝 0) := by
      have hcont : Continuous (fun v : Fin 2 → ℝ ↦ V⁻¹ *ᵥ v) :=
        continuous_const.matrix_mulVec continuous_id
      have h1' : Tendsto (fun n : ℕ ↦ V⁻¹ *ᵥ z n) atTop (𝓝 (V⁻¹ *ᵥ (0 : Fin 2 → ℝ))) :=
        hcont.continuousAt.tendsto.comp htend
      rw [Matrix.mulVec_zero] at h1'
      exact (continuous_apply 1).continuousAt.tendsto.comp h1'
    have heq1 : ∀ n : ℕ, (V⁻¹ *ᵥ z n) 1 = lam₂ ^ n * c 1 := by
      intro n
      rw [hzn n, mulVec_mulVec, Matrix.nonsing_inv_mul V hinv, Matrix.one_mulVec]
      rfl
    simp_rw [heq1] at hlin
    have hnorm : Tendsto (fun n : ℕ ↦ ‖lam₂ ^ n * c 1‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hlin
    have hgrow : Tendsto (fun n : ℕ ↦ |lam₂| ^ n * |c 1|) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (abs_pos.mpr hc1_ne)
        (tendsto_pow_atTop_atTop_of_one_lt h2)
    have hnorm_eq : (fun n : ℕ ↦ ‖lam₂ ^ n * c 1‖) = (fun n : ℕ ↦ |lam₂| ^ n * |c 1|) := by
      ext n
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
    rw [hnorm_eq] at hnorm
    exact not_tendsto_atTop_of_tendsto_nhds hnorm hgrow
  have hz0 : z 0 = ![V 0 0 * c 0, V 1 0 * c 0] := by
    rw [← hVc]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc1]
  refine ⟨c 0, hz0, ?_⟩
  intro n
  rw [hzn n, hc1, mul_zero, hz0]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Secular matching equations for any nontrivial exponentially decaying interface state
`y : ℤ → Fin 2 → ℝ`:
`-V^{[B]}_{21} y_1(0) + V^{[B]}_{11} y_2(0) = 0`,
`-V^{[A]}_{21} y_1(0) - V^{[A]}_{11} y_2(0) = 0`, and
`-V^{[B]}_{21} V^{[A]}_{11} - V^{[B]}_{11} V^{[A]}_{21} = 0`. -/
theorem localized_mode_secular_eq
    {T_A T_B V_A V_B : Matrix (Fin 2) (Fin 2) ℝ} {lamA₁ lamA₂ lamB₁ lamB₂ : ℝ}
    {y : ℤ → Fin 2 → ℝ}
    (_hA1 : |lamA₁| < 1) (hA2 : 1 < |lamA₂|)
    (_hB1 : |lamB₁| < 1) (hB2 : 1 < |lamB₂|)
    (hVA : V_A.det ≠ 0) (hVB : V_B.det ≠ 0)
    (hdiagA : T_A * V_A = V_A * mat2 lamA₁ 0 0 lamA₂)
    (hdiagB : T_B * V_B = V_B * mat2 lamB₁ 0 0 lamB₂)
    (hstepR : ∀ n : ℤ, 0 ≤ n → y (n + 1) = T_B *ᵥ y n)
    (hstepL : ∀ n : ℤ, n ≤ 0 → y (n - 1) = (reflectionMatrix * T_A * reflectionMatrix) *ᵥ y n)
    (hy0 : y 0 ≠ 0)
    (htendR : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 0))
    (htendL : Tendsto (fun n : ℕ ↦ y (-(n : ℤ))) atTop (𝓝 0)) :
    (-V_B 1 0 * y 0 0 + V_B 0 0 * y 0 1 = 0 ∧
      -V_A 1 0 * y 0 0 - V_A 0 0 * y 0 1 = 0) ∧
    -V_B 1 0 * V_A 0 0 - V_B 0 0 * V_A 1 0 = 0 := by
  obtain ⟨cB, hy0B, _⟩ :=
    decay_mode_coordinates hB2 hVB hdiagB (transfer_state_nonneg hstepR) htendR
  simp only [Nat.cast_zero] at hy0B
  let z : ℕ → Fin 2 → ℝ := fun n ↦ reflectionMatrix *ᵥ y (-(n : ℤ))
  have hzpow : ∀ n : ℕ, z n = T_A ^ n *ᵥ z 0 := by
    intro n
    dsimp [z]
    rw [transfer_state_nonpos hstepL n, mulVec_mulVec, mulVec_mulVec]
    congr 1
    calc reflectionMatrix * (reflectionMatrix * T_A ^ n * reflectionMatrix)
        = (reflectionMatrix * reflectionMatrix) * T_A ^ n * reflectionMatrix := by
          simp only [mul_assoc]
      _ = T_A ^ n * reflectionMatrix := by rw [reflectionMatrix_sq, one_mul]
  have hztend : Tendsto z atTop (𝓝 0) := by
    have hcont : Continuous (fun v : Fin 2 → ℝ ↦ reflectionMatrix *ᵥ v) :=
      continuous_const.matrix_mulVec continuous_id
    have h1 := hcont.continuousAt.tendsto.comp htendL
    rwa [Matrix.mulVec_zero] at h1
  obtain ⟨cA, hz0A, _⟩ :=
    decay_mode_coordinates hA2 hVA hdiagA hzpow hztend
  have hy0A : y 0 = ![V_A 0 0 * cA, -(V_A 1 0 * cA)] := by
    have h1 : reflectionMatrix *ᵥ z 0 = y 0 := by
      dsimp [z]
      rw [mulVec_mulVec, reflectionMatrix_sq, Matrix.one_mulVec]
    rw [← h1, hz0A, reflectionMatrix_mulVec_apply]
    simp
  have heqB : -V_B 1 0 * y 0 0 + V_B 0 0 * y 0 1 = 0 := by
    rw [hy0B]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have heqA : -V_A 1 0 * y 0 0 - V_A 0 0 * y 0 1 = 0 := by
    rw [hy0A]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcA_ne : cA ≠ 0 := by
    intro hc0
    apply hy0
    rw [hy0A, hc0]
    ext i
    fin_cases i <;> simp
  have hsec : -V_B 1 0 * V_A 0 0 - V_B 0 0 * V_A 1 0 = 0 := by
    have hsub : (-V_B 1 0 * V_A 0 0 - V_B 0 0 * V_A 1 0) * cA = 0 := by
      have hB' := heqB
      rw [hy0A] at hB'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hB'
      linarith
    exact (mul_eq_zero.mp hsub).resolve_right hcA_ne
  exact ⟨⟨heqB, heqA⟩, hsec⟩

/-- End-to-end secular equation in band gaps: if `T_A` and `T_B` have determinant `1` and no
unit-modulus Floquet multiplier `e^{iκ}`, then they admit real hyperbolic eigenvalues
`|lamA₁| < 1 < |lamA₂|`, `|lamB₁| < 1 < |lamB₂|` and invertible eigenvector matrices `V_A, V_B`
satisfying the secular matching equations for any nontrivial decaying interface state `y`. -/
theorem localized_mode_secular_eq_of_band_gap
    {T_A T_B : Matrix (Fin 2) (Fin 2) ℝ} {y : ℤ → Fin 2 → ℝ}
    (hdetA : T_A.det = 1) (hdetB : T_B.det = 1)
    (hgapA : ∀ κ : ℝ,
      (T_A.map Complex.ofReal -
        Complex.exp (Complex.I * κ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0)
    (hgapB : ∀ κ : ℝ,
      (T_B.map Complex.ofReal -
        Complex.exp (Complex.I * κ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0)
    (hstepR : ∀ n : ℤ, 0 ≤ n → y (n + 1) = T_B *ᵥ y n)
    (hstepL : ∀ n : ℤ, n ≤ 0 → y (n - 1) = (reflectionMatrix * T_A * reflectionMatrix) *ᵥ y n)
    (hy0 : y 0 ≠ 0)
    (htendR : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 0))
    (htendL : Tendsto (fun n : ℕ ↦ y (-(n : ℤ))) atTop (𝓝 0)) :
    ∃ (lamA₁ lamA₂ lamB₁ lamB₂ : ℝ) (V_A V_B : Matrix (Fin 2) (Fin 2) ℝ),
      |lamA₁| < 1 ∧ 1 < |lamA₂| ∧ lamA₁ * lamA₂ = 1 ∧
      |lamB₁| < 1 ∧ 1 < |lamB₂| ∧ lamB₁ * lamB₂ = 1 ∧
      V_A.det ≠ 0 ∧ V_B.det ≠ 0 ∧
      T_A * V_A = V_A * mat2 lamA₁ 0 0 lamA₂ ∧
      T_B * V_B = V_B * mat2 lamB₁ 0 0 lamB₂ ∧
      (-V_B 1 0 * y 0 0 + V_B 0 0 * y 0 1 = 0 ∧
        -V_A 1 0 * y 0 0 - V_A 0 0 * y 0 1 = 0) ∧
      -V_B 1 0 * V_A 0 0 - V_B 0 0 * V_A 1 0 = 0 := by
  have htrA := abs_trace_gt_two_of_det_sub_exp_ne_zero T_A hdetA hgapA
  have htrB := abs_trace_gt_two_of_det_sub_exp_ne_zero T_B hdetB hgapB
  obtain ⟨lamA₁, lamA₂, V_A, hA1, hA2, hAp, _, _, hVAdet, hdiagA⟩ :=
    exists_hyperbolic_eigenvalues T_A hdetA htrA
  obtain ⟨lamB₁, lamB₂, V_B, hB1, hB2, hBp, _, _, hVBdet, hdiagB⟩ :=
    exists_hyperbolic_eigenvalues T_B hdetB htrB
  have hsec := localized_mode_secular_eq hA1 hA2 hB1 hB2 hVAdet hVBdet hdiagA hdiagB
    hstepR hstepL hy0 htendR htendL
  exact ⟨lamA₁, lamA₂, lamB₁, lamB₂, V_A, V_B,
    hA1, hA2, hAp, hB1, hB2, hBp, hVAdet, hVBdet, hdiagA, hdiagB, hsec⟩

/-- Right-hand asymptotic exponential decay: `‖y(n)‖ = O(|lam^{[B]}_1|^{|n|})` as
`n → +∞`. -/
theorem localized_mode_exp_decay_right
    {T_B V_B : Matrix (Fin 2) (Fin 2) ℝ} {lamB₁ lamB₂ : ℝ} {y : ℤ → Fin 2 → ℝ}
    (_hB1 : |lamB₁| < 1) (hB2 : 1 < |lamB₂|) (hVB : V_B.det ≠ 0)
    (hdiagB : T_B * V_B = V_B * mat2 lamB₁ 0 0 lamB₂)
    (hstepR : ∀ n : ℤ, 0 ≤ n → y (n + 1) = T_B *ᵥ y n)
    (htendR : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 0)) :
    (fun n : ℤ ↦ ‖y n‖) =O[atTop] (fun n : ℤ ↦ |lamB₁| ^ n.natAbs) := by
  obtain ⟨_, _, hpow⟩ :=
    decay_mode_coordinates hB2 hVB hdiagB (transfer_state_nonneg hstepR) htendR
  simp only [Nat.cast_zero] at hpow
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖y 0‖, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  have hcast : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
  have hyn : y n = y (n.natAbs : ℤ) := by rw [hcast]
  have hy_n : y n = lamB₁ ^ n.natAbs • y 0 := by rw [hyn, hpow n.natAbs]
  rw [norm_norm, hy_n, norm_smul, Real.norm_eq_abs, abs_pow,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), mul_comm]

/-- Left-hand asymptotic exponential decay: `‖y(n)‖ = O(|lam^{[A]}_1|^{|n|})` as
`n → -∞`. -/
theorem localized_mode_exp_decay_left
    {T_A V_A : Matrix (Fin 2) (Fin 2) ℝ} {lamA₁ lamA₂ : ℝ} {y : ℤ → Fin 2 → ℝ}
    (_hA1 : |lamA₁| < 1) (hA2 : 1 < |lamA₂|) (hVA : V_A.det ≠ 0)
    (hdiagA : T_A * V_A = V_A * mat2 lamA₁ 0 0 lamA₂)
    (hstepL : ∀ n : ℤ, n ≤ 0 → y (n - 1) = (reflectionMatrix * T_A * reflectionMatrix) *ᵥ y n)
    (htendL : Tendsto (fun n : ℕ ↦ y (-(n : ℤ))) atTop (𝓝 0)) :
    (fun n : ℤ ↦ ‖y n‖) =O[atBot] (fun n : ℤ ↦ |lamA₁| ^ n.natAbs) := by
  let z : ℕ → Fin 2 → ℝ := fun n ↦ reflectionMatrix *ᵥ y (-(n : ℤ))
  have hzpow : ∀ n : ℕ, z n = T_A ^ n *ᵥ z 0 := by
    intro n
    dsimp [z]
    rw [transfer_state_nonpos hstepL n, mulVec_mulVec, mulVec_mulVec]
    congr 1
    calc reflectionMatrix * (reflectionMatrix * T_A ^ n * reflectionMatrix)
        = (reflectionMatrix * reflectionMatrix) * T_A ^ n * reflectionMatrix := by
          simp only [mul_assoc]
      _ = T_A ^ n * reflectionMatrix := by rw [reflectionMatrix_sq, one_mul]
  have hztend : Tendsto z atTop (𝓝 0) := by
    have hcont : Continuous (fun v : Fin 2 → ℝ ↦ reflectionMatrix *ᵥ v) :=
      continuous_const.matrix_mulVec continuous_id
    have h1 := hcont.continuousAt.tendsto.comp htendL
    rwa [Matrix.mulVec_zero] at h1
  obtain ⟨_, _, hpow⟩ := decay_mode_coordinates hA2 hVA hdiagA hzpow hztend
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖z 0‖, ?_⟩
  filter_upwards [eventually_le_atBot (0 : ℤ)] with n hn
  have hcast : -(n.natAbs : ℤ) = n := by omega
  have hy_eq : y n = reflectionMatrix *ᵥ z n.natAbs := by
    dsimp [z]
    rw [hcast, mulVec_mulVec, reflectionMatrix_sq, Matrix.one_mulVec]
  have hrefl_norm : ‖y n‖ = ‖z n.natAbs‖ := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      rw [hy_eq, reflectionMatrix_mulVec_apply]
      fin_cases i <;> simpa using norm_le_pi_norm (z n.natAbs) _
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have hz_eq : z n.natAbs = reflectionMatrix *ᵥ y n := by dsimp [z]; rw [hcast]
      rw [hz_eq, reflectionMatrix_mulVec_apply]
      fin_cases i <;> simpa using norm_le_pi_norm (y n) _
  rw [norm_norm, hrefl_norm, hpow n.natAbs, norm_smul, Real.norm_eq_abs, abs_pow,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), mul_comm]

/-- Componentwise right-hand asymptotic exponential decay: both `|y(n)₀|` and `|y(n)₁|` are
`O(|lam^{[B]}_1|^{|n|})` as `n → +∞`. -/
theorem localized_mode_exp_decay_right_components
    {T_B V_B : Matrix (Fin 2) (Fin 2) ℝ} {lamB₁ lamB₂ : ℝ} {y : ℤ → Fin 2 → ℝ}
    (hB1 : |lamB₁| < 1) (hB2 : 1 < |lamB₂|) (hVB : V_B.det ≠ 0)
    (hdiagB : T_B * V_B = V_B * mat2 lamB₁ 0 0 lamB₂)
    (hstepR : ∀ n : ℤ, 0 ≤ n → y (n + 1) = T_B *ᵥ y n)
    (htendR : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 0)) :
    (fun n : ℤ ↦ |y n 0|) =O[atTop] (fun n : ℤ ↦ |lamB₁| ^ n.natAbs) ∧
      (fun n : ℤ ↦ |y n 1|) =O[atTop] (fun n : ℤ ↦ |lamB₁| ^ n.natAbs) := by
  have hnorm := localized_mode_exp_decay_right hB1 hB2 hVB hdiagB hstepR htendR
  have hcomp : ∀ i : Fin 2,
      (fun n : ℤ ↦ |y n i|) =O[atTop] (fun n : ℤ ↦ ‖y n‖) := fun i ↦
    Asymptotics.isBigO_of_le atTop fun n ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (y n) i
  exact ⟨(hcomp 0).trans hnorm, (hcomp 1).trans hnorm⟩

/-- Componentwise left-hand asymptotic exponential decay: both `|y(n)₀|` and `|y(n)₁|` are
`O(|lam^{[A]}_1|^{|n|})` as `n → -∞`. -/
theorem localized_mode_exp_decay_left_components
    {T_A V_A : Matrix (Fin 2) (Fin 2) ℝ} {lamA₁ lamA₂ : ℝ} {y : ℤ → Fin 2 → ℝ}
    (hA1 : |lamA₁| < 1) (hA2 : 1 < |lamA₂|) (hVA : V_A.det ≠ 0)
    (hdiagA : T_A * V_A = V_A * mat2 lamA₁ 0 0 lamA₂)
    (hstepL : ∀ n : ℤ, n ≤ 0 → y (n - 1) = (reflectionMatrix * T_A * reflectionMatrix) *ᵥ y n)
    (htendL : Tendsto (fun n : ℕ ↦ y (-(n : ℤ))) atTop (𝓝 0)) :
    (fun n : ℤ ↦ |y n 0|) =O[atBot] (fun n : ℤ ↦ |lamA₁| ^ n.natAbs) ∧
      (fun n : ℤ ↦ |y n 1|) =O[atBot] (fun n : ℤ ↦ |lamA₁| ^ n.natAbs) := by
  have hnorm := localized_mode_exp_decay_left hA1 hA2 hVA hdiagA hstepL htendL
  have hcomp : ∀ i : Fin 2,
      (fun n : ℤ ↦ |y n i|) =O[atBot] (fun n : ℤ ↦ ‖y n‖) := fun i ↦
    Asymptotics.isBigO_of_le atBot fun n ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (y n) i
  exact ⟨(hcomp 0).trans hnorm, (hcomp 1).trans hnorm⟩

/-! ### Passband Counterexample -/

/-- Mirror-symmetric five-particle Drude unit cell at a passband frequency away from all
resonance poles, witnessing `|tr(T)| < 2`, `det(T - lam • I) = lam^2 + 1 > 0` for all real
`lam`, and the absence of real hyperbolic eigenvalues `|lam₁| < 1 < |lam₂|` when the
band-gap condition fails. -/
theorem counterexample_lemma5_1_passband :
    let c := fiveParticleCellA (1 / 16 : ℝ) (1 / 8) (5 / 16)
    let ε₀ : ℝ := 1 / 2
    let α₁ : ℝ := 1 / 4
    let β₁ : ℝ := 1 / (32 * Real.pi ^ 2)
    let α₂ : ℝ := 7 / 4
    let β₂ : ℝ := 1 / (32 * Real.pi ^ 2)
    let μ₀ : ℝ := 1
    let ω : ℝ := 4 * Real.pi
    let ε₁ := drudePermittivity ε₀ α₁ β₁ ω
    let ε₂ := drudePermittivity ε₀ α₂ β₂ ω
    let k₁ := 4 * Real.pi
    let k₂ := 8 * Real.pi
    let T := c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂
    c.IsSymmetric ∧
    c.totalLength = 1 ∧
    (∀ i : Fin 3, 0 < c.lengths₁ i) ∧
    (∀ j : Fin 2, 0 < c.lengths₂ j) ∧
    0 < ω ∧
    ω ≠ drudePolePos β₁ ∧ ω ≠ drudePoleNeg β₁ ∧
    ω ≠ drudePolePos β₂ ∧ ω ≠ drudePoleNeg β₂ ∧
    ε₁ = 1 ∧ ε₂ = 4 ∧
    μ₀ * ε₁ * ω ^ 2 = k₁ ^ 2 ∧ μ₀ * ε₂ * ω ^ 2 = k₂ ^ 2 ∧
    T.det = 1 ∧
    T = mat2 0 (1 / (4 * Real.pi)) (-4 * Real.pi) 0 ∧
    T.trace = 0 ∧ |T.trace| < 2 ∧
    (∀ lam : ℝ, (T - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 + 1 ∧
      0 < (T - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) ∧
    (T.map Complex.ofReal -
      Complex.exp (Complex.I * (Real.pi / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
    ¬ ∃ lam₁ lam₂ : ℝ, |lam₁| < 1 ∧ 1 < |lam₂| ∧
      (T - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (T - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  intro c ε₀ α₁ β₁ α₂ β₂ μ₀ ω ε₁ ε₂ k₁ k₂ T
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsym : c.IsSymmetric := by
    rw [LayeredCell.isSymmetric_iff]
    dsimp [c]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [fiveParticleCellA_lengths₁]; fin_cases i <;> simp
    · rw [fiveParticleCellA_lengths₂]; fin_cases j <;> simp
  have htot : c.totalLength = 1 := by
    rw [LayeredCell.totalLength_def]
    dsimp [c]
    rw [fiveParticleCellA_lengths₁, fiveParticleCellA_lengths₂,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hlen1 : ∀ i : Fin 3, 0 < c.lengths₁ i := by
    intro i; dsimp [c]; rw [fiveParticleCellA_lengths₁]; fin_cases i <;> norm_num
  have hlen2 : ∀ j : Fin 2, 0 < c.lengths₂ j := by
    intro j; dsimp [c]; rw [fiveParticleCellA_lengths₂]; fin_cases j <;> norm_num
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have hβ_pos : 0 < β₁ := by dsimp [β₁]; positivity
  have hden : 1 - β₁ * ω ^ 2 = 1 / 2 := by
    dsimp [β₁, ω]; field_simp [hpi_ne]; ring
  have hpole_pos : ω ≠ drudePolePos β₁ := by
    intro h
    rw [drudePolePos_def] at h
    have hsq : β₁ * ω ^ 2 = 1 := by
      rw [h, div_pow, Real.sq_sqrt hβ_pos.le]; field_simp [hβ_pos.ne']
    linarith
  have hpole_neg : ω ≠ drudePoleNeg β₁ := by
    intro h
    rw [drudePoleNeg_def] at h
    have hsq : β₁ * ω ^ 2 = 1 := by
      rw [h, neg_sq, div_pow, Real.sq_sqrt hβ_pos.le]; field_simp [hβ_pos.ne']
    linarith
  have hε₁ : ε₁ = 1 := by
    dsimp [ε₁, ε₀, α₁]; rw [drudePermittivity_apply, hden]; norm_num
  have hε₂ : ε₂ = 4 := by
    dsimp [ε₂, ε₀, α₂, β₂]; rw [drudePermittivity_apply]; dsimp [β₁] at hden
    rw [hden]; norm_num
  have hdisp₁ : μ₀ * ε₁ * ω ^ 2 = k₁ ^ 2 := by rw [hε₁]; dsimp [μ₀, ω, k₁]; ring
  have hdisp₂ : μ₀ * ε₂ * ω ^ 2 = k₂ ^ 2 := by rw [hε₂]; dsimp [μ₀, ω, k₂]; ring
  have hlayers : c.layers =
      [(1 / 16, true), (5 / 16, false), (1 / 4, true), (5 / 16, false), (1 / 16, true)] := by
    dsimp [c]
    rw [LayeredCell.layers_def, fiveParticleCellA_lengths₁, fiveParticleCellA_lengths₂]
    simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.cons_append,
      List.nil_append, Fin.castSucc_zero, Fin.last, Matrix.cons_val_zero]
    norm_num
  have hM1 : fluxSegmentMatrix (1 / 16) 1 (4 * Real.pi) =
      mat2 (Real.sqrt 2 / 2) (Real.sqrt 2 / (8 * Real.pi))
        (-2 * Real.sqrt 2 * Real.pi) (Real.sqrt 2 / 2) := by
    rw [fluxSegmentMatrix_def]
    have harg : 4 * Real.pi * (1 / 16) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    congr 1 <;> ring
  have hM2 : fluxSegmentMatrix (5 / 16) 4 (8 * Real.pi) =
      mat2 0 (1 / (2 * Real.pi)) (-2 * Real.pi) 0 := by
    rw [fluxSegmentMatrix_def]
    have harg : 8 * Real.pi * (5 / 16) = Real.pi / 2 + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    congr 1 <;> ring
  have hM3 : fluxSegmentMatrix (1 / 4) 1 (4 * Real.pi) = mat2 (-1) 0 0 (-1) := by
    rw [fluxSegmentMatrix_def]
    have harg : 4 * Real.pi * (1 / 4) = Real.pi := by ring
    rw [harg, Real.cos_pi, Real.sin_pi]
    congr 1 <;> ring
  have hmid : mat2 0 (1 / (2 * Real.pi)) (-2 * Real.pi) 0 * mat2 (-1) 0 0 (-1) *
      mat2 0 (1 / (2 * Real.pi)) (-2 * Real.pi) 0 = mat2 1 0 0 1 := by
    rw [mat2_mul, mat2_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2_apply] <;> field_simp [hpi_ne]
  have hT_eq : T = mat2 0 (1 / (4 * Real.pi)) (-4 * Real.pi) 0 := by
    have hprod : T = fluxSegmentMatrix (1 / 16) 1 (4 * Real.pi) *
        (fluxSegmentMatrix (5 / 16) 4 (8 * Real.pi) *
          fluxSegmentMatrix (1 / 4) 1 (4 * Real.pi) *
          fluxSegmentMatrix (5 / 16) 4 (8 * Real.pi)) *
        fluxSegmentMatrix (1 / 16) 1 (4 * Real.pi) := by
      dsimp [T]; rw [LayeredCell.cellFluxTransferMatrix_def, hlayers, hε₁, hε₂]
      dsimp [k₁, k₂]; simp [mul_assoc]
    rw [hprod, hM1, hM2, hM3, hmid, mat2_mul, mat2_mul]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2_apply]
    · field_simp [hpi_ne]; ring_nf
    · field_simp [hpi_ne]; ring_nf; rw [hsq2]; ring
    · ring_nf; rw [hsq2]; ring
    · field_simp [hpi_ne]; ring_nf
  have hT_det : T.det = 1 := by rw [hT_eq, det_mat2]; field_simp [hpi_ne]; ring
  have hT_trace : T.trace = 0 := by rw [hT_eq, Matrix.trace_fin_two]; simp [mat2_apply]
  have hT_abs : |T.trace| < 2 := by rw [hT_trace, abs_zero]; norm_num
  have hchar : ∀ lam : ℝ,
      (T - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 + 1 ∧
        0 < (T - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    intro lam
    have hdet_lam : (T - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 + 1 := by
      rw [hT_eq, Matrix.det_fin_two]; simp [mat2_apply]; field_simp [hpi_ne]
    exact ⟨hdet_lam, by rw [hdet_lam]; positivity⟩
  have hpass : (T.map Complex.ofReal -
      Complex.exp (Complex.I * (Real.pi / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [det_complex_sub_scalar, hT_trace, hT_det, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, sub_zero]
    have hexp : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    rw [hexp, Complex.I_sq]; ring
  have hno : ¬ ∃ lam₁ lam₂ : ℝ, |lam₁| < 1 ∧ 1 < |lam₂| ∧
      (T - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (T - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rintro ⟨lam₁, _, _, _, h0, _⟩
    exact (hchar lam₁).2.ne' h0
  exact ⟨hsym, htot, hlen1, hlen2, hω_pos, hpole_pos, hpole_neg, hpole_pos, hpole_neg,
    hε₁, hε₂, hdisp₁, hdisp₂, hT_det, hT_eq, hT_trace, hT_abs, hchar, hpass, hno⟩

/-- Non-vacuity witness for `localized_mode_secular_eq_of_band_gap`,
`localized_mode_exp_decay_right`, and `localized_mode_exp_decay_left`: explicit hyperbolic
unit-cell transfer matrices `T_A, T_B ∈ SL_2(ℝ)` satisfying reflection symmetry `S T S T = I`
and the band-gap condition `∀ κ, det(T - e^{iκ} I) ≠ 0`, together with a nontrivial
exponentially decaying interface state `y : ℤ → Fin 2 → ℝ`. -/
theorem nonvacuity_localized_mode_band_gap :
    let T_A : Matrix (Fin 2) (Fin 2) ℝ := mat2 (5 / 4) (3 / 4) (3 / 4) (5 / 4)
    let T_B : Matrix (Fin 2) (Fin 2) ℝ := mat2 (5 / 4) (-3 / 4) (-3 / 4) (5 / 4)
    let y : ℤ → Fin 2 → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n.natAbs • ![1, 1]
    T_A.det = 1 ∧ T_B.det = 1 ∧
    reflectionMatrix * T_A * reflectionMatrix * T_A = 1 ∧
    reflectionMatrix * T_B * reflectionMatrix * T_B = 1 ∧
    (∀ κ : ℝ, (T_A.map Complex.ofReal -
      Complex.exp (Complex.I * κ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0) ∧
    (∀ κ : ℝ, (T_B.map Complex.ofReal -
      Complex.exp (Complex.I * κ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0) ∧
    (∃ (lamA₁ lamA₂ lamB₁ lamB₂ : ℝ) (V_A V_B : Matrix (Fin 2) (Fin 2) ℝ),
      |lamA₁| < 1 ∧ 1 < |lamA₂| ∧ lamA₁ * lamA₂ = 1 ∧
      |lamB₁| < 1 ∧ 1 < |lamB₂| ∧ lamB₁ * lamB₂ = 1 ∧
      V_A.det ≠ 0 ∧ V_B.det ≠ 0 ∧
      T_A * V_A = V_A * mat2 lamA₁ 0 0 lamA₂ ∧
      T_B * V_B = V_B * mat2 lamB₁ 0 0 lamB₂ ∧
      (-V_B 1 0 * y 0 0 + V_B 0 0 * y 0 1 = 0 ∧
        -V_A 1 0 * y 0 0 - V_A 0 0 * y 0 1 = 0) ∧
      -V_B 1 0 * V_A 0 0 - V_B 0 0 * V_A 1 0 = 0 ∧
      (fun n : ℤ ↦ ‖y n‖) =O[atTop] (fun n : ℤ ↦ |lamB₁| ^ n.natAbs) ∧
      (fun n : ℤ ↦ ‖y n‖) =O[atBot] (fun n : ℤ ↦ |lamA₁| ^ n.natAbs)) := by
  intro T_A T_B y
  have hdetA : T_A.det = 1 := by dsimp [T_A]; rw [det_mat2]; norm_num
  have hdetB : T_B.det = 1 := by dsimp [T_B]; rw [det_mat2]; norm_num
  have htrA : T_A.trace = 5 / 2 := by
    dsimp [T_A]; rw [Matrix.trace_fin_two]; simp [mat2_apply]; norm_num
  have htrB : T_B.trace = 5 / 2 := by
    dsimp [T_B]; rw [Matrix.trace_fin_two]; simp [mat2_apply]; norm_num
  have hSTA : reflectionMatrix * T_A * reflectionMatrix = T_B := by
    dsimp [T_A, T_B]; rw [reflectionMatrix_def, mat2_mul, mat2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2_apply] <;> norm_num
  have hSTB : reflectionMatrix * T_B * reflectionMatrix = T_A := by
    dsimp [T_A, T_B]; rw [reflectionMatrix_def, mat2_mul, mat2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2_apply] <;> norm_num
  have hAB : T_B * T_A = 1 := by
    dsimp [T_A, T_B]; rw [mat2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2_apply] <;> norm_num
  have hBA : T_A * T_B = 1 := by
    dsimp [T_A, T_B]; rw [mat2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2_apply] <;> norm_num
  have hgap : ∀ (T : Matrix (Fin 2) (Fin 2) ℝ), T.det = 1 → T.trace = 5 / 2 →
      ∀ κ : ℝ, (T.map Complex.ofReal -
        Complex.exp (Complex.I * κ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    intro T hdet htr κ h0
    rw [det_complex_sub_scalar, hdet, htr] at h0
    set z : ℂ := Complex.exp (Complex.I * κ)
    have hz_eq : (5 / 2 : ℂ) * z = z ^ 2 + 1 := by
      have hcast : ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) := by norm_num
      rw [hcast, Complex.ofReal_one] at h0
      linear_combination -h0
    have hnorm_z : ‖z‖ = 1 := by
      dsimp [z]
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I κ
    have hnorm_lhs : ‖(5 / 2 : ℂ) * z‖ = 5 / 2 := by
      rw [norm_mul, hnorm_z, mul_one]; norm_num
    have hnorm_rhs : ‖z ^ 2 + 1‖ ≤ 2 := by
      calc ‖z ^ 2 + 1‖ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hnorm_z]; norm_num
    have heq_norm := congrArg norm hz_eq
    linarith
  have hgapA := hgap T_A hdetA htrA
  have hgapB := hgap T_B hdetB htrB
  have hBvec : T_B *ᵥ (![1, 1] : Fin 2 → ℝ) = (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
    dsimp [T_B]; rw [mat2_mulVec]
    ext i; fin_cases i <;> simp <;> norm_num
  have hstepR : ∀ n : ℤ, 0 ≤ n → y (n + 1) = T_B *ᵥ y n := by
    intro n hn
    dsimp [y]
    have habs : (n + 1).natAbs = n.natAbs + 1 := by omega
    rw [habs, pow_succ, mul_smul, Matrix.mulVec_smul]
    congr 1
    exact hBvec.symm
  have hstepL : ∀ n : ℤ, n ≤ 0 →
      y (n - 1) = (reflectionMatrix * T_A * reflectionMatrix) *ᵥ y n := by
    intro n hn
    rw [hSTA]
    dsimp [y]
    have habs : (n - 1).natAbs = n.natAbs + 1 := by omega
    rw [habs, pow_succ, mul_smul, Matrix.mulVec_smul]
    congr 1
    exact hBvec.symm
  have hy0 : y 0 ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [y] at hval
  have htend_pow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htendR : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ y (n : ℤ)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ n • (![1, 1] : Fin 2 → ℝ) := by
      ext n i; fin_cases i <;> simp [y]
    rw [hfun]
    simpa using htend_pow.smul (tendsto_const_nhds (x := (![1, 1] : Fin 2 → ℝ)))
  have htendL : Tendsto (fun n : ℕ ↦ y (-(n : ℤ))) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ y (-(n : ℤ))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ n • (![1, 1] : Fin 2 → ℝ) := by
      ext n i; fin_cases i <;> simp [y]
    rw [hfun]
    simpa using htend_pow.smul (tendsto_const_nhds (x := (![1, 1] : Fin 2 → ℝ)))
  obtain ⟨lamA₁, lamA₂, lamB₁, lamB₂, V_A, V_B, hA1, hA2, hAp, hB1, hB2, hBp,
      hVA, hVB, hdiagA, hdiagB, hsec1, hsec2⟩ :=
    localized_mode_secular_eq_of_band_gap hdetA hdetB hgapA hgapB hstepR hstepL hy0 htendR htendL
  exact ⟨hdetA, hdetB, by rw [hSTA, hAB], by rw [hSTB, hBA], hgapA, hgapB,
    lamA₁, lamA₂, lamB₁, lamB₂, V_A, V_B, hA1, hA2, hAp, hB1, hB2, hBp,
    hVA, hVB, hdiagA, hdiagB, hsec1, hsec2,
    localized_mode_exp_decay_right hB1 hB2 hVB hdiagB hstepR htendR,
    localized_mode_exp_decay_left hA1 hA2 hVA hdiagA hstepL htendL⟩

end Papers.arxiv_2311_05998

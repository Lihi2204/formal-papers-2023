module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.EigenvectorStability

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 4.1 Erratum Counterexample and Physical Skin-Effect Non-Vacuity

This module provides:

- `Papers.arxiv_2308_06124.errata_c2_counterexample`: explicit `N = 12` standard-Lean-axioms
  counterexample proving that the unsharpened constant `eigvecStabConstTwoSource` (`C_2`) in
  Theorem 4.1 underestimates the spectral shift across all
  12 perturbed eigenvalues.
- `Papers.arxiv_2308_06124.nonvacuity_physical_skin_system`: joint intended-domain inhabitation
  witness on the physical subwavelength chain `ODE.gaugeCapMat 50 3 1 1` (`N = 50, γ = 3, ℓ = 1,
  s = 1`) with non-constant perturbations of amplitude `1 / 100`.

## Main declarations

- `Papers.arxiv_2308_06124.errata_c2_counterexample`
- `Papers.arxiv_2308_06124.nonvacuity_physical_skin_system`

## Source correspondence

- `\label{thm:eigenvectorstability1}` (`C_2` erratum, Theorem 4.1): `errata_c2_counterexample`.
- Section 4 physical example (`N = 50, γ = 3, ℓ = s = 1`): `nonvacuity_physical_skin_system`.
-/

public section

open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2308_06124

/-! ### 1. `N = 12` Counterexample to the Unsharpened `C_2` Constant in Theorem 4.1 -/

section TheoremThreeOneErrata

private lemma symTridiag_dotProduct_mulVec {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (v : Fin N → ℝ) :
    v ⬝ᵥ (Matrix.symTridiag N a b *ᵥ v) =
      (∑ i : Fin N, a i * v i ^ 2) +
        2 * ∑ j : Fin (N - 1), b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩) := by
  rcases N with _ | m
  · simp [dotProduct]
  · simp only [dotProduct, Matrix.symTridiag_mulVec_apply]
    have hsplit : (∑ i : Fin (m + 1), v i * ((if h0 : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ *
          v ⟨i.1 - 1, by omega⟩ else 0) + a i * v i +
          (if h1 : i.1 + 1 < m + 1 then b ⟨i.1, by omega⟩ *
            v ⟨i.1 + 1, by omega⟩ else 0))) =
        (∑ i : Fin (m + 1), if h0 : 0 < i.1 then
          b ⟨i.1 - 1, by omega⟩ * (v ⟨i.1 - 1, by omega⟩ * v i) else 0) +
        (∑ i : Fin (m + 1), a i * v i ^ 2) +
        (∑ i : Fin (m + 1), if h1 : i.1 + 1 < m + 1 then
          b ⟨i.1, by omega⟩ * (v i * v ⟨i.1 + 1, by omega⟩) else 0) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    have hsub : (∑ i : Fin (m + 1), if h0 : 0 < i.1 then
        b ⟨i.1 - 1, by omega⟩ * (v ⟨i.1 - 1, by omega⟩ * v i) else 0) =
        ∑ j : Fin m, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.zero_lt_succ, add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : (⟨j.1, by omega⟩ : Fin m) = j := Fin.ext rfl
      have hj2 : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
      rw [hj1, hj2]
    have hsup : (∑ i : Fin (m + 1), if h1 : i.1 + 1 < m + 1 then
        b ⟨i.1, by omega⟩ * (v i * v ⟨i.1 + 1, by omega⟩) else 0) =
        ∑ j : Fin m, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc,
        Fin.is_lt, Nat.add_lt_add_iff_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : (⟨j.1, by omega⟩ : Fin m) = j := Fin.ext rfl
      have hj2 : (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext rfl
      rw [hj1, hj2]
    rw [hsplit, hsub, hsup]
    change (∑ j : Fin m, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)) +
        (∑ i : Fin (m + 1), a i * v i ^ 2) +
        (∑ j : Fin m, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)) =
      (∑ i : Fin (m + 1), a i * v i ^ 2) +
        2 * ∑ j : Fin m, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)
    ring

private lemma fin12_symTridiag_quad_le_of_zero {M : Matrix (Fin 12) (Fin 12) ℝ}
    {εη εα εβ : Fin 12 → ℝ}
    (hM_eq : M = perturbedSymTridiagCorner 12 100 (-101) 1 100 1 εη εα εβ)
    (hεη : εη = fun _ ↦ -1 / 2) (hεα : εα = fun _ ↦ -1 / 2) (hεβ : εβ = fun _ ↦ -1 / 2)
    {v : Fin 12 → ℝ} (hv0 : v 0 = 0) :
    v ⬝ᵥ (M *ᵥ v) ≤ (-8638 / 100) * (v ⬝ᵥ v) := by
  let a : Fin 12 → ℝ := fun i ↦
    (-101 : ℝ) + (if i.1 = 0 then 100 else 0) + (if i.1 + 1 = 12 then 1 else 0) + εα i
  let b : Fin 11 → ℝ := fun j ↦
    Real.sqrt ((1 + εβ ⟨j.1, by omega⟩) * (100 + εη ⟨j.1 + 1, by omega⟩))
  have hsym : M = Matrix.symTridiag 12 a b := by
    rw [hM_eq, perturbedSymTridiagCorner_def]
  rw [hsym, symTridiag_dotProduct_mulVec]
  have hb_nn : ∀ j : Fin 11, 0 ≤ b j := fun _ ↦ Real.sqrt_nonneg _
  have hb_le : ∀ j : Fin 11, b j ≤ 706 / 100 := fun j ↦ by
    dsimp [b]; rw [hεβ, hεη, Real.sqrt_le_iff]; norm_num
  have hdiag_le : ∑ i : Fin 12, a i * v i ^ 2 ≤ (-201 / 2 : ℝ) * ∑ i : Fin 12, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · have hieq : i = 0 := Fin.ext hi0
      rw [hieq, hv0]; norm_num
    · have ha_le : a i ≤ -201 / 2 := by
        dsimp [a]; rw [hεα]; simp only [hi0, ↓reduceIte, add_zero]
        split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)
  have hoff_term : ∀ j : Fin 11,
      2 * (b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)) ≤
        (706 / 100) * (v j.castSucc ^ 2 + v j.succ ^ 2) := fun j ↦ by
    have h2ab : 2 * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩) ≤
        v j.castSucc ^ 2 + v j.succ ^ 2 := by
      have heq1 : v ⟨j.1, by omega⟩ = v j.castSucc := rfl
      have heq2 : v ⟨j.1 + 1, by omega⟩ = v j.succ := rfl
      rw [heq1, heq2]
      nlinarith only [sq_nonneg (v j.castSucc - v j.succ)]
    have h1 : 2 * (b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)) ≤
        b j * (v j.castSucc ^ 2 + v j.succ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2ab (hb_nn j)
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (hb_le j) (by positivity))
  have hsum_cast : ∑ j : Fin 11, v j.castSucc ^ 2 ≤ ∑ i : Fin 12, v i ^ 2 := by
    have h := Fin.sum_univ_castSucc (fun i : Fin 12 ↦ v i ^ 2)
    have hnn : 0 ≤ v (Fin.last 11) ^ 2 := sq_nonneg _
    linarith
  have hsum_succ : ∑ j : Fin 11, v j.succ ^ 2 ≤ ∑ i : Fin 12, v i ^ 2 := by
    have h := Fin.sum_univ_succ (fun i : Fin 12 ↦ v i ^ 2)
    have hnn : 0 ≤ v 0 ^ 2 := sq_nonneg _
    linarith
  have hsum_off : 2 * ∑ j : Fin 11, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩) ≤
      (1412 / 100 : ℝ) * ∑ i : Fin 12, v i ^ 2 := by
    calc 2 * ∑ j : Fin 11, b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)
        = ∑ j : Fin 11, 2 * (b j * (v ⟨j.1, by omega⟩ * v ⟨j.1 + 1, by omega⟩)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin 11, (706 / 100 : ℝ) * (v j.castSucc ^ 2 + v j.succ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hoff_term j
      _ = (706 / 100 : ℝ) * ((∑ j : Fin 11, v j.castSucc ^ 2) + ∑ j : Fin 11, v j.succ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (706 / 100 : ℝ) * ((∑ i : Fin 12, v i ^ 2) + ∑ i : Fin 12, v i ^ 2) := by
          gcongr
      _ = (1412 / 100 : ℝ) * ∑ i : Fin 12, v i ^ 2 := by ring
  have hdot_eq : v ⬝ᵥ v = ∑ i : Fin 12, v i ^ 2 := by
    simp only [dotProduct, sq]
  rw [hdot_eq]
  linarith

private lemma hermitian_fin12_eigenvalues₀_one_le {M : Matrix (Fin 12) (Fin 12) ℝ}
    (hM : M.IsHermitian) {B : ℝ}
    (hquad : ∀ v : Fin 12 → ℝ, v 0 = 0 → v ⬝ᵥ (M *ᵥ v) ≤ B * (v ⬝ᵥ v)) :
    hM.eigenvalues₀ ⟨1, by decide⟩ ≤ B := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 12)))
  let i0 := e ⟨0, by decide⟩
  let i1 := e ⟨1, by decide⟩
  let u0 := hM.eigenvectorBasis i0
  let u1 := hM.eigenvectorBasis i1
  have hi01 : i0 ≠ i1 := by
    intro heq
    have := e.injective heq
    exact absurd (congrArg Fin.val this) (by decide)
  have hu0_mv : M *ᵥ u0.ofLp = hM.eigenvalues i0 • u0.ofLp := by
    simpa [u0] using hM.mulVec_eigenvectorBasis i0
  have hu1_mv : M *ᵥ u1.ofLp = hM.eigenvalues i1 • u1.ofLp := by
    simpa [u1] using hM.mulVec_eigenvectorBasis i1
  have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal
  have hinner00 : u0.ofLp ⬝ᵥ u0.ofLp = 1 := by
    have h1 : ⟪u0, u0⟫ = (1 : ℝ) := by rw [horth i0 i0]; simp
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hinner11 : u1.ofLp ⬝ᵥ u1.ofLp = 1 := by
    have h1 : ⟪u1, u1⟫ = (1 : ℝ) := by rw [horth i1 i1]; simp
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hinner01 : u0.ofLp ⬝ᵥ u1.ofLp = 0 := by
    have h1 : ⟪u1, u0⟫ = (0 : ℝ) := by rw [horth i1 i0]; simp [hi01.symm]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hinner10 : u1.ofLp ⬝ᵥ u0.ofLp = 0 := by
    rw [dotProduct_comm, hinner01]
  have heig0 : hM.eigenvalues i0 = hM.eigenvalues₀ ⟨0, by decide⟩ :=
    hM.eigenvalues_apply_equivOfCardEq ⟨0, by decide⟩
  have heig1 : hM.eigenvalues i1 = hM.eigenvalues₀ ⟨1, by decide⟩ :=
    hM.eigenvalues_apply_equivOfCardEq ⟨1, by decide⟩
  have heig_le : hM.eigenvalues i1 ≤ hM.eigenvalues i0 := by
    rw [heig0, heig1]
    exact hM.eigenvalues₀_antitone (by decide)
  let c0 : ℝ := if u0.ofLp 0 = 0 then 1 else u1.ofLp 0
  let c1 : ℝ := if u0.ofLp 0 = 0 then 0 else -u0.ofLp 0
  let v : Fin 12 → ℝ := c0 • u0.ofLp + c1 • u1.ofLp
  have hv0 : v 0 = 0 := by
    dsimp [v, c0, c1]
    by_cases h : u0.ofLp 0 = 0
    · simp [h]
    · simp [h]; ring
  have hvv : v ⬝ᵥ v = c0 ^ 2 + c1 ^ 2 := by
    dsimp [v]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hinner00, hinner11, hinner01, hinner10]
    ring
  have hvv_pos : 0 < v ⬝ᵥ v := by
    rw [hvv]
    by_cases h : u0.ofLp 0 = 0
    · dsimp [c0, c1]; simp [h]
    · dsimp [c0, c1]; simp only [h, ↓reduceIte, neg_sq]
      nlinarith only [sq_pos_iff.mpr h, sq_nonneg (u1.ofLp 0)]
  have hvMv : v ⬝ᵥ (M *ᵥ v) = c0 ^ 2 * hM.eigenvalues i0 + c1 ^ 2 * hM.eigenvalues i1 := by
    have hMv : M *ᵥ v =
        (c0 * hM.eigenvalues i0) • u0.ofLp + (c1 * hM.eigenvalues i1) • u1.ofLp := by
      dsimp [v]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu0_mv, hu1_mv,
        smul_smul, smul_smul]
    dsimp [v]
    rw [hMv]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hinner00, hinner11, hinner01, hinner10]
    ring
  have hlow : hM.eigenvalues₀ ⟨1, by decide⟩ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
    rw [hvv, hvMv, ← heig1]
    have hmul : c0 ^ 2 * hM.eigenvalues i1 ≤ c0 ^ 2 * hM.eigenvalues i0 :=
      mul_le_mul_of_nonneg_left heig_le (sq_nonneg c0)
    linarith
  have hupp := hquad v hv0
  have hle_mul : hM.eigenvalues₀ ⟨1, by decide⟩ * (v ⬝ᵥ v) ≤ B * (v ⬝ᵥ v) := le_trans hlow hupp
  exact le_of_mul_le_mul_right hle_mul hvv_pos

/-- Explicit `N = 12` counterexample showing that the unsharpened constant
`eigvecStabConstTwoSource` (`C_2` in `\label{thm:eigenvectorstability1}`) does not hold for all
matched modes: for `η = 100`, `α = -101`, `β = 1` (`η + α + β = 0`), and uniform perturbations
`ε_η = ε_α = ε_β = -1 / 2` (`ε = 1 / 2 < min |β| |η|`), every eigenvalue of
`\widehat{T}_{12}^{(100, 1)}` lies strictly farther than `eigvecStabConstTwoSource * ε = 243 / 80`
from `λ_1`. -/
theorem errata_c2_counterexample :
    let εη : Fin 12 → ℝ := fun _ ↦ -1 / 2
    let εα : Fin 12 → ℝ := fun _ ↦ -1 / 2
    let εβ : Fin 12 → ℝ := fun _ ↦ -1 / 2
    let ε := perturbationLevel εη εα εβ
    ((100 : ℝ) + (-101) + 1 = 0 ∧ (0 : ℝ) < 100 * 1) ∧
      ε < min |(1 : ℝ)| |(100 : ℝ)| ∧
      ∀ m : Fin (Fintype.card (Fin 12)),
        eigvecStabConstTwoSource 100 1 ε * ε <
          |(isHermitian_perturbedSymTridiagCorner 12 100 (-101) 1 100 1 εη εα εβ).eigenvalues₀ m -
            signedUnperturbedEig 12 100 (-101) 1 ⟨1, by decide⟩| := by
  dsimp only
  set εη : Fin 12 → ℝ := fun _ ↦ -1 / 2
  set εα : Fin 12 → ℝ := fun _ ↦ -1 / 2
  set εβ : Fin 12 → ℝ := fun _ ↦ -1 / 2
  have hε_eq : perturbationLevel εη εα εβ = 1 / 2 := by
    apply le_antisymm
    · rw [perturbationLevel_def]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      dsimp [εη, εα, εβ]; norm_num
    · have h0 := (abs_le_perturbationLevel εη εα εβ 0).1
      have habs : |εη 0| = 1 / 2 := by dsimp [εη]; norm_num
      rwa [habs] at h0
  have hε_lt : perturbationLevel εη εα εβ < min |(1 : ℝ)| |(100 : ℝ)| := by
    rw [hε_eq]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, hε_lt, fun m ↦ ?_⟩
  rw [hε_eq]
  have hc2_src : eigvecStabConstTwoSource 100 1 (1 / 2) * (1 / 2) = 243 / 80 := by
    rw [eigvecStabConstTwoSource_def]
    have hsq : Real.sqrt (1 * 100) = 10 := by
      rw [show (1 : ℝ) * 100 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  rw [hc2_src]
  set M := perturbedSymTridiagCorner 12 100 (-101) 1 100 1 εη εα εβ
  set hM := isHermitian_perturbedSymTridiagCorner 12 100 (-101) 1 100 1 εη εα εβ
  set lam1 := signedUnperturbedEig 12 100 (-101) 1 ⟨1, by decide⟩
  have hlam1_eq : lam1 = -101 + 20 * Real.cos (Real.pi / 12) := by
    dsimp [lam1]
    rw [signedUnperturbedEig_def]
    have hpos100 : (0 : ℝ) < 100 := by norm_num
    simp only [↓reduceIte, hpos100]
    have hsq100 : Real.sqrt ((100 : ℝ) * 1) = 10 := by
      rw [mul_one, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq100]
    norm_num
  have hcos_lb : 9 / 10 ≤ Real.cos (Real.pi / 12) := by
    have h2 : 2 * Real.cos (Real.pi / 12) ^ 2 - 1 = Real.cos (Real.pi / 6) := by
      rw [← Real.cos_two_mul]
      congr 1; ring
    rw [Real.cos_pi_div_six] at h2
    have hsqrt3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hsq_lb : (9 / 10 : ℝ) ^ 2 ≤ Real.cos (Real.pi / 12) ^ 2 := by linarith
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 12) := by
      apply Real.cos_nonneg_of_mem_Icc
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith only [sq_nonneg (Real.cos (Real.pi / 12) - 9 / 10), hsq_lb, hcos_nn]
  have hcos_ub : Real.cos (Real.pi / 12) ≤ 1 := Real.cos_le_one _
  have hlam1_lb : -83 ≤ lam1 := by rw [hlam1_eq]; linarith
  have hlam1_ub : lam1 ≤ -81 := by rw [hlam1_eq]; linarith
  by_cases hm0 : m.1 = 0
  · have hm_eq : m = ⟨0, by decide⟩ := Fin.ext hm0
    have h00 : M 0 0 = -3 / 2 := by
      simp [M, perturbedSymTridiagCorner_apply, εα]; norm_num
    have htop : -3 / 2 ≤ hM.eigenvalues₀ ⟨0, by decide⟩ := by
      rw [← h00, ← Matrix.IsHermitian.maxEigenvalue_def]
      exact hM.apply_self_le_maxEigenvalue 0
    rw [hm_eq]
    have hdiff : (243 : ℝ) / 80 < hM.eigenvalues₀ ⟨0, by decide⟩ - lam1 := by linarith
    exact lt_of_lt_of_le hdiff (le_abs_self _)
  · have hm1 : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 12))) ≤ m := by
      rw [Fin.le_def]; dsimp; omega
    have hant := hM.eigenvalues₀_antitone hm1
    have h1_le : hM.eigenvalues₀ ⟨1, by decide⟩ ≤ -8638 / 100 :=
      hermitian_fin12_eigenvalues₀_one_le hM
        (fun v hv0 ↦ fin12_symTridiag_quad_le_of_zero rfl rfl rfl rfl hv0)
    have hdiff : (243 : ℝ) / 80 < lam1 - hM.eigenvalues₀ m := by linarith
    calc (243 : ℝ) / 80
        < lam1 - hM.eigenvalues₀ m := hdiff
      _ ≤ |lam1 - hM.eigenvalues₀ m| := le_abs_self _
      _ = |hM.eigenvalues₀ m - lam1| := abs_sub_comm _ _

end TheoremThreeOneErrata

/-! ### 2. Joint Intended-Domain Non-Vacuity on a Physical Skin-Effect System -/

section NonVacuity

private lemma physical_skin_decay_bound {η β : ℝ} (hηβ : 0 < η * β)
    (hη_lb : 3 / 20 < |η|) (hη_ub : |η| < 4 / 25)
    (hβ_lb : 63 / 20 < |β|) (hβ_ub : |β| < 79 / 25)
    (hsqrt_ub : Real.sqrt (η / β) < 1 / 4) (hprod_lb : 3 / 5 < Real.sqrt (η * β))
    (k : Fin 50) :
    modeDecayRate 50 η β (1 / 100) k ≤ 33 / 40 := by
  rw [modeDecayRate_def]
  have hβ_sub : 0 < |β| - 1 / 100 := by linarith
  have hη_pos : 0 < |η| := by linarith
  have hρ1 : |β| / (|β| - 1 / 100) < 101 / 100 := by
    rw [div_lt_iff₀ hβ_sub]
    linarith
  have hρ2 : (|η| + 1 / 100) / |η| < 16 / 15 := by
    rw [div_lt_iff₀ hη_pos]
    linarith
  have hρ_eq : |β| * (|η| + 1 / 100) / ((|β| - 1 / 100) * |η|) =
      (|β| / (|β| - 1 / 100)) * ((|η| + 1 / 100) / |η|) := by
    field_simp [ne_of_gt hβ_sub, ne_of_gt hη_pos]
  have hρ_ub : |β| * (|η| + 1 / 100) / ((|β| - 1 / 100) * |η|) < 11 / 10 := by
    rw [hρ_eq]
    have h1 : (|β| / (|β| - 1 / 100)) * ((|η| + 1 / 100) / |η|) <
        (101 / 100) * (16 / 15) :=
      mul_lt_mul' (le_of_lt hρ1) hρ2 (by positivity) (by norm_num)
    linarith
  have hc2_ub : eigvecStabConstTwo η β (1 / 100) < 121 / 10 := by
    rw [eigvecStabConstTwo_def, eigStabConstSharp_def]
    have hdiv_ub : 2 * (|β| + |η| + 1 / 100) / Real.sqrt (β * η) < 111 / 10 := by
      rw [mul_comm β η, div_lt_iff₀ (by linarith)]
      nlinarith only [hβ_ub, hη_ub, hprod_lb]
    linarith
  have hb_ub : recurrenceHalfCoeff 50 η β (1 / 100) k < 5 / 4 := by
    rw [recurrenceHalfCoeff_def]
    have hcos : |Real.cos ((k.1 : ℝ) * Real.pi / (50 : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    have h2 : eigvecStabConstTwo η β (1 / 100) * (1 / 100) / Real.sqrt (η * β) < 1 / 4 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith only [hc2_ub, hprod_lb]
    linarith
  have hb_nn : 0 ≤ recurrenceHalfCoeff 50 η β (1 / 100) k :=
    recurrenceHalfCoeff_nonneg 50 hηβ (by norm_num) k
  have hsqrt_b : Real.sqrt (recurrenceHalfCoeff 50 η β (1 / 100) k ^ 2 + 1) < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith only [hb_ub, hb_nn]
  have hrp_ub : charRootPlus 50 η β (1 / 100) k < 3 := by
    rw [charRootPlus_def]; linarith
  have hs_nn : 0 ≤ Real.sqrt (η / β) := Real.sqrt_nonneg _
  have hrp_nn : 0 ≤ charRootPlus 50 η β (1 / 100) k :=
    le_of_lt (charRootPlus_pos 50 hηβ (by norm_num) k)
  have hmul1 : Real.sqrt (η / β) * (|β| * (|η| + 1 / 100) / ((|β| - 1 / 100) * |η|)) <
      (1 / 4) * (11 / 10) :=
    mul_lt_mul' (le_of_lt hsqrt_ub) hρ_ub (by positivity) (by norm_num)
  have hmul2 : Real.sqrt (η / β) * (|β| * (|η| + 1 / 100) / ((|β| - 1 / 100) * |η|)) *
      charRootPlus 50 η β (1 / 100) k < ((1 / 4) * (11 / 10)) * 3 :=
    mul_lt_mul' (le_of_lt hmul1) hrp_ub hrp_nn (by norm_num)
  linarith

/-- Joint intended-domain non-vacuity witness on the physical subwavelength resonator model
(`N = 50, γ = 3, ℓ = 1, s = 1`) under explicit non-constant perturbations of amplitude `1 / 100`:
`ODE.gaugeCapMat 50 3 1 1` matches `cornerPerturbedToeplitz`, `√(η / β) < √2 - 1`,
`modeDecayRate ≤ 33 / 40 < 1` uniformly across all `50` modes, and the eigenvector stability
theorem exhibits all `49` nonzero exponentially localized
perturbed eigenpairs. -/
theorem nonvacuity_physical_skin_system :
    let γ : ℝ := 3
    let ℓ : ℝ := 1
    let s : ℝ := 1
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let α := (γ / s) * Real.coth (γ * ℓ / 2)
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    let εη : Fin 50 → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 / 100 else -1 / 100
    let εα : Fin 50 → ℝ := fun i ↦ if i.1 % 3 = 0 then 1 / 100 else 0
    let εβ : Fin 50 → ℝ := fun _ ↦ -1 / 100
    let ε := perturbationLevel εη εα εβ
    let T := perturbedCornerToeplitz 50 η α β η β εη εα εβ
    let hT := isHermitian_perturbedSymTridiagCorner 50 η α β η β εη εα εβ
    (η + α + β = 0 ∧ 0 < η * β) ∧
      ODE.gaugeCapMat 50 γ ℓ s = cornerPerturbedToeplitz 50 η α β η β ∧
      Real.sqrt (η / β) < Real.sqrt 2 - 1 ∧
      ε = 1 / 100 ∧
      ε < min |β| |η| ∧
      (∀ k : Fin 50, modeDecayRate 50 η β ε k ≤ 33 / 40) ∧
      ∃ π : Equiv.Perm (Fin 50), ∀ k : Fin 50, k.1 ≠ 0 →
        let lamHat := hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin 50).symm (π k))
        let xHat := perturbedEigvec 50 η α β εη εα εβ k lamHat
        let q := modeDecayRate 50 η β ε k
        xHat ≠ 0 ∧
        T *ᵥ xHat = lamHat • xHat ∧
        |lamHat - signedUnperturbedEig 50 η α β k| ≤ eigvecStabConstTwo η β ε * ε ∧
        (0 < q ∧ q ≤ 33 / 40 ∧ q < 1) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin 50, |xHat j| ≤ C * q ^ j.1 := by
  dsimp only
  set γ : ℝ := 3
  set ℓ : ℝ := 1
  set s : ℝ := 1
  set η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
  set α := (γ / s) * Real.coth (γ * ℓ / 2)
  set β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
  set εη : Fin 50 → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 / 100 else -1 / 100
  set εα : Fin 50 → ℝ := fun i ↦ if i.1 % 3 = 0 then 1 / 100 else 0
  set εβ : Fin 50 → ℝ := fun _ ↦ -1 / 100
  have hsum := gaugeCapMat_params_sum_zero (s := s) (by norm_num : γ ≠ 0) (by norm_num : ℓ ≠ 0)
  have hpos_rat := gaugeCapMat_params_pos_and_ratio
    (by norm_num : γ ≠ 0) (by norm_num : ℓ ≠ 0) (by norm_num : s ≠ 0)
  dsimp only at hsum hpos_rat
  have hηβ : 0 < η * β := hpos_rat.1
  have hratio : η / β = Real.exp (-3) := by
    have h2 := hpos_rat.2
    have hgl : -γ * ℓ = -3 := by dsimp [γ, ℓ]; norm_num
    rw [hgl] at h2
    dsimp only [η, β]
    rw [hgl]
    exact h2
  have hexp3_eq : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp3_gt : 20 < Real.exp 3 := by
    rw [hexp3_eq]
    have h1 := Real.exp_one_gt_d9
    have hsq : (738 / 100 : ℝ) < Real.exp 1 ^ 2 := by nlinarith only [h1, Real.exp_pos 1]
    nlinarith only [h1, hsq]
  have hexp3_lt : Real.exp 3 < 21 := by
    rw [hexp3_eq]
    have h1 := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : Real.exp 1 ^ 2 < (739 / 100 : ℝ) := by nlinarith only [h1, hpos]
    nlinarith only [h1, hsq, hpos]
  have hη_eq : η = 3 / (1 - Real.exp 3) := by
    dsimp [η, γ, ℓ, s]; norm_num; ring
  have hη_neg : η < 0 := by
    rw [hη_eq]
    exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hη_abs_eq : |η| = 3 / (Real.exp 3 - 1) := by
    rw [abs_of_neg hη_neg, hη_eq]
    have hne : Real.exp 3 - 1 ≠ 0 := by linarith
    have hne1 : 1 - Real.exp 3 ≠ 0 := by linarith
    field_simp [hne, hne1]
    ring
  have hη_abs_lb : 3 / 20 < |η| := by
    rw [hη_abs_eq, div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hη_abs_ub : |η| < 4 / 25 := by
    rw [hη_abs_eq, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hβ_eq : β = -(3 / (1 - (Real.exp 3)⁻¹)) := by
    dsimp [β, γ, ℓ, s]
    norm_num
    rw [Real.exp_neg]
    ring
  have hβ_neg : β < 0 := by
    have : 0 < η * β := hηβ
    nlinarith only [this, hη_neg]
  have hβ_abs_eq : |β| = 3 * Real.exp 3 / (Real.exp 3 - 1) := by
    rw [abs_of_neg hβ_neg, hβ_eq]
    have he0 : Real.exp 3 ≠ 0 := ne_of_gt (Real.exp_pos 3)
    have h1 : 1 - (Real.exp 3)⁻¹ ≠ 0 := by
      intro h0
      have : Real.exp 3 = 1 := (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
      linarith
    have h2 : Real.exp 3 - 1 ≠ 0 := by linarith
    field_simp
  have hβ_abs_lb : 63 / 20 < |β| := by
    rw [hβ_abs_eq, div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hβ_abs_ub : |β| < 79 / 25 := by
    rw [hβ_abs_eq, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hε_eq : perturbationLevel εη εα εβ = 1 / 100 := by
    apply le_antisymm
    · rw [perturbationLevel_def]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      dsimp [εη, εα, εβ]
      split_ifs <;> norm_num
    · have h0 := (abs_le_perturbationLevel εη εα εβ 0).2.2
      have habs : |εβ 0| = 1 / 100 := by dsimp [εβ]; norm_num
      rwa [habs] at h0
  have hε_lt : perturbationLevel εη εα εβ < min |β| |η| := by
    rw [hε_eq]
    exact lt_min (by linarith) (by linarith)
  have hsqrt_rat_ub : Real.sqrt (η / β) < 1 / 4 := by
    rw [hratio, Real.exp_neg, Real.sqrt_lt' (by norm_num)]
    have hinv : (Real.exp 3)⁻¹ < 1 / 20 := by
      rw [inv_eq_one_div, one_div_lt_one_div (by linarith) (by norm_num)]
      exact hexp3_gt
    linarith
  have hsqrt2_sub : 4 / 10 < Real.sqrt 2 - 1 := by
    have hlt : (14 / 10 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hsqrt_skin : Real.sqrt (η / β) < Real.sqrt 2 - 1 :=
    lt_trans hsqrt_rat_ub (by linarith)
  have hprod_lb : 3 / 5 < Real.sqrt (η * β) := by
    have hprod_abs : η * β = |η| * |β| := by rw [← abs_mul, abs_of_pos hηβ]
    have hgt : (3 / 5 : ℝ) ^ 2 < η * β := by
      rw [hprod_abs]
      nlinarith only [hη_abs_lb, hβ_abs_lb]
    exact Real.lt_sqrt_of_sq_lt hgt
  have hmode_ub : ∀ k : Fin 50,
      modeDecayRate 50 η β (perturbationLevel εη εα εβ) k ≤ 33 / 40 := fun k ↦ by
    rw [hε_eq]
    exact physical_skin_decay_bound hηβ hη_abs_lb hη_abs_ub hβ_abs_lb hβ_abs_ub
      hsqrt_rat_ub hprod_lb k
  have hcap := gaugeCapMat_eq_cornerPerturbedToeplitz (N := 50) (s := s)
    (by decide) (by norm_num : γ ≠ 0) (by norm_num : ℓ ≠ 0)
  dsimp only at hcap
  refine ⟨⟨hsum, hηβ⟩, hcap, hsqrt_skin, hε_eq, hε_lt, hmode_ub, ?_⟩
  obtain ⟨π, hπ⟩ := eigenvector_stability_gauge (N := 50) (by decide) hsum hηβ εη εα εβ hε_lt
  refine ⟨π, fun k hk ↦ ?_⟩
  obtain ⟨hx_ne, hmv, heig, -, -, hdec⟩ := hπ k hk
  have hq_pos := modeDecayRate_pos 50 hηβ (perturbationLevel_nonneg εη εα εβ) hε_lt k
  have hq_le := hmode_ub k
  have hq_abs : |modeDecayRate 50 η β (perturbationLevel εη εα εβ) k| < 1 := by
    rw [abs_of_pos hq_pos]; linarith
  obtain ⟨⟨-, hq_lt⟩, C, hC, hvec⟩ := hdec hq_abs
  exact ⟨hx_ne, hmv, heig, ⟨hq_pos, hq_le, hq_lt⟩, C, hC, hvec⟩

end NonVacuity

end Papers.arxiv_2308_06124

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.SecularRoots
public import Papers.arxiv_2310_14141.SpectralDecomposition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Continuous-Time Quantum Search: IVT Root Perturbation & Optimal-Time Approximation

This module builds on `Papers.arxiv_2310_14141.SecularRoots` and `SpectralDecomposition` to
establish the unitary `O(ε / Δ_min)` optimal-time success probability approximation for
4-eigenvalue continuous-time quantum search (both at `t_{\mathrm{opt}} = π / (2ε)` and at nearby
approximate times), together with the bridge packaging a symmetric `t`-design into
`IsSpectralDecomp4`.

## Main declarations

- `Papers.arxiv_2310_14141.abs_reducedSuccessProb_at_tOpt_sub_le_of_eta`
- `Papers.arxiv_2310_14141.abs_reducedSuccessProb_at_tOpt_sub_le`
- `Papers.arxiv_2310_14141.abs_searchSuccessProb_at_tOpt_sub_le`
- `Papers.arxiv_2310_14141.abs_reducedSuccessProb_at_approxTime_sub_le`
- `Papers.arxiv_2310_14141.abs_searchSuccessProb_at_approxTime_sub_le`
- `Papers.arxiv_2310_14141.isSpectralDecomp4_design`
- `Papers.arxiv_2310_14141.designSpectralProj_zero_eq`

## Source correspondence

Corresponds to the spectral-gap perturbation and optimal-time success probability analysis in
Section 3 of Lugão and Portugal (arXiv:2310.14141v1,
`sn-article.tex`), justifying the asymptotic approximations in
Sections 3.1–3.2 rigorously under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Finset Matrix ComplexConjugate

section OptimalTimeApproximation

/-- **Rigorous IVT + 4×4 spectral approximation theorem**: for a 4-eigenvalue search system with
positive spectral gaps `Δ_j = γ (φ_0 - φ_{j+1}) ≥ Δ_min > 0`, `μ_0 > 0`, `∑ l, μ_l = 1`,
optimality condition `∑ j, μ_{j+1} / Δ_j = 1`, and `ε = √(μ_0 / ∑ j, μ_{j+1} / Δ_j²)`, whenever
`ε ≤ (1 / 4) Δ_min` and `η := 4 ε⁴ M_3 / μ_0 ≤ (1 / 2) ε` (with `M_3 = ∑ j, μ_{j+1} / Δ_j³`),
the reduced success probability at `t_{\mathrm{opt}} = π / (2ε)` satisfies
`|reducedSuccessProb φ μ γ (π / (2ε)) - ε² / μ_0| ≤ 64 * (ε / Δ_min)`. -/
theorem abs_reducedSuccessProb_at_tOpt_sub_le_of_eta (φ μ : Fin 4 → ℝ) (γ Δ_min : ℝ)
    (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j : Fin 3, Δ_min ≤ γ * (φ 0 - φ j.succ))
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ₀ : 0 < μ 0) (hμ_sum : ∑ l : Fin 4, μ l = 1)
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1)
    (heps_le : Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) ≤
      (1 / 4) * Δ_min)
    (hη_le : 4 * Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2) ^ 4 *
        (∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 3) / μ 0 ≤
      (1 / 2) * Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)) :
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    |reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) - eps ^ 2 / μ 0| ≤ 64 * (eps / Δ_min) := by
  intro eps
  let Δ : Fin 3 → ℝ := fun j ↦ γ * (φ 0 - φ j.succ)
  have hΔ_pos : ∀ j : Fin 3, 0 < Δ j := fun j ↦ hΔ_min.trans_le (hΔ_le j)
  let S₂ : ℝ := ∑ j : Fin 3, μ j.succ / Δ j ^ 2
  have hS₂_ge_one : 1 ≤ S₂ := by
    have hcs : (∑ j : Fin 3, μ j.succ / Δ j) ^ 2 ≤ (∑ j : Fin 3, μ j.succ) * S₂ := by
      have hid : ∑ j : Fin 3, μ j.succ / Δ j =
          ∑ j : Fin 3, Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / Δ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_div_assoc, Real.mul_self_sqrt (hμ_nonneg j.succ)]
      rw [hid]
      calc
        (∑ j : Fin 3, Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / Δ j)) ^ 2
            ≤ (∑ j : Fin 3, Real.sqrt (μ j.succ) ^ 2) *
                (∑ j : Fin 3, (Real.sqrt (μ j.succ) / Δ j) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j : Fin 3, μ j.succ) * S₂ := by
              congr 1
              · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hμ_nonneg j.succ)
              · refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [div_pow, Real.sq_sqrt (hμ_nonneg j.succ)]
    rw [hγ_opt, one_pow] at hcs
    have hsum_ex : ∑ j : Fin 3, μ j.succ ≤ 1 := by
      have h4 := hμ_sum; rw [Fin.sum_univ_succ] at h4; linarith
    have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun j _ ↦
      div_nonneg (hμ_nonneg j.succ) (sq_nonneg _)
    nlinarith only [hcs, hsum_ex, hS₂_nonneg]
  have hS₂_pos : 0 < S₂ := by linarith
  have heps_pos : 0 < eps := Real.sqrt_pos.mpr (div_pos hμ₀ hS₂_pos)
  have heps_sq : eps ^ 2 = μ 0 / S₂ := Real.sq_sqrt (div_pos hμ₀ hS₂_pos).le
  have htarget_nonneg : 0 ≤ eps ^ 2 / μ 0 := by positivity
  have htarget_le_one : eps ^ 2 / μ 0 ≤ 1 := by
    rw [heps_sq, div_div, mul_comm S₂ (μ 0), ← div_div, div_self hμ₀.ne', one_div]
    exact inv_le_one_of_one_le₀ hS₂_ge_one
  have heps_div_sqrt_le : eps / Real.sqrt (μ 0) ≤ 1 := by
    have hsq : (eps / Real.sqrt (μ 0)) ^ 2 ≤ 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt hμ₀.le, one_pow]; exact htarget_le_one
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  let x : ℝ := eps / Δ_min
  have hx_pos : 0 < x := div_pos heps_pos hΔ_min
  by_cases hx : x < 1 / 64
  · let M₃ : ℝ := ∑ j : Fin 3, μ j.succ / Δ j ^ 3
    let η : ℝ := 4 * eps ^ 4 * M₃ / μ 0
    have hM₃_nonneg : 0 ≤ M₃ := Finset.sum_nonneg fun j _ ↦
      div_nonneg (hμ_nonneg j.succ) (pow_nonneg (hΔ_pos j).le 3)
    have hM₃_le : M₃ ≤ S₂ / Δ_min := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : μ j.succ / Δ j ^ 3 ≤ μ j.succ / (Δ_min * Δ j ^ 2) :=
        div_le_div_of_nonneg_left (hμ_nonneg j.succ)
          (mul_pos hΔ_min (sq_pos_of_pos (hΔ_pos j)))
          ((mul_le_mul_of_nonneg_right (hΔ_le j) (sq_nonneg (Δ j))).trans_eq (by ring))
      exact h1.trans_eq (by rw [div_div, mul_comm Δ_min (Δ j ^ 2)])
    have hη_le_4ex : η ≤ 4 * eps * x := by
      calc η = 4 * eps ^ 4 * M₃ / μ 0 := rfl
        _ ≤ 4 * eps ^ 4 * (S₂ / Δ_min) / μ 0 := by gcongr
        _ = 4 * eps ^ 2 * (eps ^ 2 * S₂ / μ 0) / Δ_min := by ring
        _ = 4 * eps ^ 2 * 1 / Δ_min := by
            rw [heps_sq, div_mul_cancel₀ _ hS₂_pos.ne', div_self hμ₀.ne']
        _ = 4 * eps * x := by simp only [x]; ring
    obtain ⟨⟨δ_pos, hδp_mem, hFp⟩, ⟨δ_neg, hδn_mem, hFn⟩⟩ :=
      exists_secular_roots hμ₀ heps_pos hΔ_min hΔ_le (fun j ↦ hμ_nonneg j.succ) heps_le hη_le
    have hδp_pos : 0 < δ_pos := by linarith only [hδp_mem.1, hη_le, heps_pos]
    have hδn_neg : δ_neg < 0 := by linarith only [hδn_mem.2, heps_pos]
    have hδ_gap : ∀ δ : ℝ, |δ| ≤ (3 / 2) * eps → ∀ j : Fin 3, (1 / 2) * Δ j ≤ Δ j - δ := by
      intro δ hδ j; have h1 : δ ≤ (3 / 2) * eps := (abs_le.mp hδ).2; linarith [hΔ_le j]
    have hδp_abs : |δ_pos| ≤ (3 / 2) * eps := by
      rw [abs_of_pos hδp_pos]; linarith only [hδp_mem.2, heps_pos]
    have hδn_abs : |δ_neg| ≤ (3 / 2) * eps := by
      rw [abs_of_neg hδn_neg]; linarith only [hδn_mem.1, hη_le, heps_pos]
    have hδp_gap_ne : ∀ j : Fin 3, Δ j - δ_pos ≠ 0 := fun j ↦ by
      linarith [hδ_gap δ_pos hδp_abs j, hΔ_pos j]
    have hδn_gap_ne : ∀ j : Fin 3, Δ j - δ_neg ≠ 0 := fun j ↦ by
      linarith [hδ_gap δ_neg hδn_abs j, hΔ_pos j]
    let vp := reducedEigenvector φ μ γ δ_pos
    let vn := reducedEigenvector φ μ γ δ_neg
    have hvp_eig := reducedEigenvector_mulVec hμ_nonneg hμ₀ heps_pos hΔ_pos hγ_opt heps_sq
      hδp_pos.ne' hδp_gap_ne hFp
    have hvn_eig := reducedEigenvector_mulVec hμ_nonneg hμ₀ heps_pos hΔ_pos hγ_opt heps_sq
      hδn_neg.ne hδn_gap_ne hFn
    have hvp_dot_w := reducedEigenvector_dot_weights hμ_nonneg hμ₀ heps_pos hΔ_pos hγ_opt
      heps_sq hδp_pos.ne' hδp_gap_ne hFp
    have hvn_dot_w := reducedEigenvector_dot_weights hμ_nonneg hμ₀ heps_pos hΔ_pos hγ_opt
      heps_sq hδn_neg.ne hδn_gap_ne hFn
    let D : ℝ → ℝ := fun δ ↦ secularNormFactor (μ 0) (fun j ↦ μ j.succ) Δ δ
    have hD_nonneg : ∀ δ : ℝ, 0 ≤ D δ := fun δ ↦ by
      dsimp only [D]; rw [secularNormFactor_def]
      exact mul_nonneg (div_nonneg (sq_nonneg δ) hμ₀.le)
        (Finset.sum_nonneg fun j _ ↦ div_nonneg (hμ_nonneg j.succ) (sq_nonneg _))
    have hv_norm_sq : ∀ δ : ℝ, δ ≠ 0 →
        reducedEigenvector φ μ γ δ ⬝ᵥ reducedEigenvector φ μ γ δ = (μ 0 / δ ^ 2) * (1 + D δ) := by
      intro δ hδ0
      rw [dotProduct, Fin.sum_univ_succ, reducedEigenvector_def]
      simp only [D, secularNormFactor_def, Fin.cases_zero, Fin.cases_succ]
      have h0 : (-Real.sqrt (μ 0) / δ) * (-Real.sqrt (μ 0) / δ) = μ 0 / δ ^ 2 := by
        rw [div_mul_div_comm, neg_mul_neg, Real.mul_self_sqrt hμ₀.le, sq]
      have hj : ∀ j : Fin 3,
          (Real.sqrt (μ j.succ) / (Δ j - δ)) * (Real.sqrt (μ j.succ) / (Δ j - δ)) =
            μ j.succ / (Δ j - δ) ^ 2 := fun j ↦ by
        rw [div_mul_div_comm, Real.mul_self_sqrt (hμ_nonneg j.succ), sq]
      rw [h0, Finset.sum_congr rfl fun j _ ↦ hj j]
      field_simp [hμ₀.ne', hδ0]
    have hvp_nonneg : 0 ≤ vp ⬝ᵥ vp := by
      rw [hv_norm_sq δ_pos hδp_pos.ne']
      exact mul_nonneg (div_nonneg hμ₀.le (sq_nonneg _)) (by linarith only [hD_nonneg δ_pos])
    have hvn_nonneg : 0 ≤ vn ⬝ᵥ vn := by
      rw [hv_norm_sq δ_neg hδn_neg.ne]
      exact mul_nonneg (div_nonneg hμ₀.le (sq_nonneg _)) (by linarith only [hD_nonneg δ_neg])
    let np := Real.sqrt (vp ⬝ᵥ vp)
    let nn := Real.sqrt (vn ⬝ᵥ vn)
    have hnp_pos : 0 < np := by
      rw [Real.sqrt_pos, hv_norm_sq δ_pos hδp_pos.ne']
      exact mul_pos (div_pos hμ₀ (sq_pos_of_pos hδp_pos)) (by linarith only [hD_nonneg δ_pos])
    have hnn_pos : 0 < nn := by
      rw [Real.sqrt_pos, hv_norm_sq δ_neg hδn_neg.ne]
      exact mul_pos (div_pos hμ₀ (sq_pos_of_neg hδn_neg)) (by linarith only [hD_nonneg δ_neg])
    let vhp : Fin 4 → ℝ := np⁻¹ • vp
    let vhn : Fin 4 → ℝ := nn⁻¹ • vn
    have hvhp_unit : vhp ⬝ᵥ vhp = 1 := by
      have hid : vhp ⬝ᵥ vhp = (vp ⬝ᵥ vp) * (np⁻¹ * np⁻¹) := by
        simp only [vhp, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hid, ← mul_inv, Real.mul_self_sqrt hvp_nonneg]
      exact mul_inv_cancel₀ (Real.sqrt_pos.mp hnp_pos).ne'
    have hvhn_unit : vhn ⬝ᵥ vhn = 1 := by
      have hid : vhn ⬝ᵥ vhn = (vn ⬝ᵥ vn) * (nn⁻¹ * nn⁻¹) := by
        simp only [vhn, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hid, ← mul_inv, Real.mul_self_sqrt hvn_nonneg]
      exact mul_inv_cancel₀ (Real.sqrt_pos.mp hnn_pos).ne'
    have hvhpn_ortho : vhp ⬝ᵥ vhn = 0 := by
      have hsym : (reducedSearchHamiltonian φ μ γ *ᵥ vp) ⬝ᵥ vn =
          vp ⬝ᵥ (reducedSearchHamiltonian φ μ γ *ᵥ vn) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (reducedSearchHamiltonian_isSymm φ μ γ).eq]
      rw [hvp_eig, hvn_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym
      have hne : -γ * φ 0 + δ_pos ≠ -γ * φ 0 + δ_neg := by linarith only [hδp_pos, hδn_neg]
      have hvpn : vp ⬝ᵥ vn = 0 := by
        by_contra h0; exact hne (mul_right_cancel₀ h0 hsym)
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hvpn, mul_zero, mul_zero]
    let αp : ℝ := vhp 0
    let αn : ℝ := vhn 0
    have hαp_sq : αp ^ 2 = (1 + D δ_pos)⁻¹ := by
      simp only [αp, vhp, Pi.smul_apply, smul_eq_mul, vp, reducedEigenvector_def, Fin.cases_zero]
      rw [mul_pow, inv_pow, Real.sq_sqrt hvp_nonneg, hv_norm_sq δ_pos hδp_pos.ne',
        div_pow, neg_sq, Real.sq_sqrt hμ₀.le]
      field_simp [hμ₀.ne', hδp_pos.ne']
    have hαn_sq : αn ^ 2 = (1 + D δ_neg)⁻¹ := by
      simp only [αn, vhn, Pi.smul_apply, smul_eq_mul, vn, reducedEigenvector_def, Fin.cases_zero]
      rw [mul_pow, inv_pow, Real.sq_sqrt hvn_nonneg, hv_norm_sq δ_neg hδn_neg.ne,
        div_pow, neg_sq, Real.sq_sqrt hμ₀.le]
      field_simp [hμ₀.ne', hδn_neg.ne]
    have hw_vhp : (∑ l : Fin 4, Real.sqrt (μ l) * vhp l) * αp =
        -(δ_pos / Real.sqrt (μ 0)) * αp ^ 2 := by
      have h1 : ∑ l : Fin 4, Real.sqrt (μ l) * vhp l = np⁻¹ := by
        simp only [vhp, Pi.smul_apply, smul_eq_mul, mul_left_comm (Real.sqrt _)]
        rw [← Finset.mul_sum, hvp_dot_w, mul_one]
      have hnp_sq : np ^ 2 = (μ 0 / δ_pos ^ 2) * (1 + D δ_pos) := by
        simp only [np]; rw [Real.sq_sqrt hvp_nonneg, hv_norm_sq δ_pos hδp_pos.ne']
      have hsqrt_ne : Real.sqrt (μ 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hμ₀
      have h1D_ne : 1 + D δ_pos ≠ 0 := by linarith only [hD_nonneg δ_pos]
      rw [h1]
      simp only [αp, vhp, Pi.smul_apply, smul_eq_mul, vp, reducedEigenvector_def, Fin.cases_zero]
      rw [← mul_assoc, ← sq, inv_pow, mul_pow, inv_pow, hnp_sq, div_pow, neg_sq,
        Real.sq_sqrt hμ₀.le]
      field_simp [hμ₀.ne', hδp_pos.ne', hsqrt_ne, h1D_ne]
      rw [Real.sq_sqrt hμ₀.le]
    have hw_vhn : (∑ l : Fin 4, Real.sqrt (μ l) * vhn l) * αn =
        -(δ_neg / Real.sqrt (μ 0)) * αn ^ 2 := by
      have h1 : ∑ l : Fin 4, Real.sqrt (μ l) * vhn l = nn⁻¹ := by
        simp only [vhn, Pi.smul_apply, smul_eq_mul, mul_left_comm (Real.sqrt _)]
        rw [← Finset.mul_sum, hvn_dot_w, mul_one]
      have hnn_sq : nn ^ 2 = (μ 0 / δ_neg ^ 2) * (1 + D δ_neg) := by
        simp only [nn]; rw [Real.sq_sqrt hvn_nonneg, hv_norm_sq δ_neg hδn_neg.ne]
      have hsqrt_ne : Real.sqrt (μ 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hμ₀
      have h1D_ne : 1 + D δ_neg ≠ 0 := by linarith only [hD_nonneg δ_neg]
      rw [h1]
      simp only [αn, vhn, Pi.smul_apply, smul_eq_mul, vn, reducedEigenvector_def, Fin.cases_zero]
      rw [← mul_assoc, ← sq, inv_pow, mul_pow, inv_pow, hnn_sq, div_pow, neg_sq,
        Real.sq_sqrt hμ₀.le]
      field_simp [hμ₀.ne', hδn_neg.ne, hsqrt_ne, h1D_ne]
      rw [Real.sq_sqrt hμ₀.le]
    let u : ℝ := eps * M₃ / S₂
    have hu_nonneg : 0 ≤ u := by positivity
    have hu_le : u ≤ x := by
      calc u = eps * M₃ / S₂ := rfl
        _ ≤ eps * (S₂ / Δ_min) / S₂ := by gcongr
        _ = x := by simp only [x]; field_simp [hS₂_pos.ne']
    have hδp_near : |δ_pos - 1 * eps| ≤ 4 * eps * x := by
      rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hδp_mem.2)]
      linarith only [hδp_mem.1, hη_le_4ex]
    have hδn_near : |δ_neg - (-1) * eps| ≤ 4 * eps * x := by
      rw [neg_one_mul, sub_neg_eq_add, abs_of_nonpos (by linarith only [hδn_mem.2])]
      linarith only [hδn_mem.1, hη_le_4ex]
    have hEp : |D δ_pos - (1 + u)| ≤ 92 * x ^ 2 := by
      simpa only [one_mul] using
        abs_secularNormFactor_sub_le hμ₀ heps_pos hΔ_min hΔ_le (fun j ↦ hμ_nonneg j.succ)
          heps_le hx heps_sq (δ := δ_pos) (σ := 1) (by norm_num) hδp_abs hδp_near hFp
    have hEn : |D δ_neg - (1 - u)| ≤ 92 * x ^ 2 := by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using
        abs_secularNormFactor_sub_le hμ₀ heps_pos hΔ_min hΔ_le (fun j ↦ hμ_nonneg j.succ)
          heps_le hx heps_sq (δ := δ_neg) (σ := -1) (by norm_num) hδn_abs hδn_near hFn
    have h92 : 92 * x ^ 2 ≤ 2 * x := by
      calc 92 * x ^ 2 = (92 * x) * x := by ring
        _ ≤ (92 * (1 / 64)) * x := by gcongr
        _ ≤ 2 * x := mul_le_mul_of_nonneg_right (by norm_num) hx_pos.le
    have hDp_err3 : |D δ_pos - 1| ≤ 3 * x := by
      have h1 : |D δ_pos - 1| ≤ |D δ_pos - (1 + u)| + u := by
        rw [show D δ_pos - 1 = (D δ_pos - (1 + u)) + u by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hu_nonneg])
      linarith only [h1, hEp, h92, hu_le]
    have hDn_err3 : |D δ_neg - 1| ≤ 3 * x := by
      have h1 : |D δ_neg - 1| ≤ |D δ_neg - (1 - u)| + u := by
        rw [show D δ_neg - 1 = (D δ_neg - (1 - u)) - u by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hu_nonneg])
      linarith only [h1, hEn, h92, hu_le]
    have hαp_err : |αp ^ 2 - 1 / 2| ≤ (3 / 2) * x := by
      rw [hαp_sq]
      have hpos : 0 < 1 + D δ_pos := by linarith only [hD_nonneg δ_pos]
      have hid : (1 + D δ_pos)⁻¹ - 1 / 2 = -(D δ_pos - 1) / (2 * (1 + D δ_pos)) := by
        field_simp [hpos.ne']; ring
      rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos zero_lt_two hpos : 0 < 2 * (1 + D δ_pos))]
      calc |D δ_pos - 1| / (2 * (1 + D δ_pos)) ≤ (3 * x) / 2 :=
            div_le_div₀ (by positivity) hDp_err3 zero_lt_two (by linarith only [hD_nonneg δ_pos])
        _ = (3 / 2) * x := by ring
    have hαn_err : |αn ^ 2 - 1 / 2| ≤ (3 / 2) * x := by
      rw [hαn_sq]
      have hpos : 0 < 1 + D δ_neg := by linarith only [hD_nonneg δ_neg]
      have hid : (1 + D δ_neg)⁻¹ - 1 / 2 = -(D δ_neg - 1) / (2 * (1 + D δ_neg)) := by
        field_simp [hpos.ne']; ring
      rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos zero_lt_two hpos : 0 < 2 * (1 + D δ_neg))]
      calc |D δ_neg - 1| / (2 * (1 + D δ_neg)) ≤ (3 * x) / 2 :=
            div_le_div₀ (by positivity) hDn_err3 zero_lt_two (by linarith only [hD_nonneg δ_neg])
        _ = (3 / 2) * x := by ring
    let Ep := D δ_pos - (1 + u)
    let En := D δ_neg - (1 - u)
    have hr_norm_sq : 1 - αp ^ 2 - αn ^ 2 ≤ (14 * x) ^ 2 := by
      rw [hαp_sq, hαn_sq]
      have hp1 : 0 < 1 + D δ_pos := by linarith only [hD_nonneg δ_pos]
      have hn1 : 0 < 1 + D δ_neg := by linarith only [hD_nonneg δ_neg]
      have hid : 1 - (1 + D δ_pos)⁻¹ - (1 + D δ_neg)⁻¹ =
          (D δ_pos * D δ_neg - 1) / ((1 + D δ_pos) * (1 + D δ_neg)) := by
        field_simp [hp1.ne', hn1.ne']; ring
      have hprod : D δ_pos * D δ_neg - 1 = -u ^ 2 + Ep + En + u * (En - Ep) + Ep * En := by
        rw [show D δ_pos = 1 + u + Ep by ring, show D δ_neg = 1 - u + En by ring]; ring
      have hprod_le : D δ_pos * D δ_neg - 1 ≤ 196 * x ^ 2 := by
        rw [hprod]
        have h1 : Ep ≤ 92 * x ^ 2 := (abs_le.mp hEp).2
        have h2 : En ≤ 92 * x ^ 2 := (abs_le.mp hEn).2
        have h3 : u * (En - Ep) ≤ 4 * x ^ 2 := by
          have hsub_abs : |En - Ep| ≤ 184 * x ^ 2 := by
            calc |En - Ep| ≤ |En| + |Ep| := abs_sub En Ep
              _ ≤ 92 * x ^ 2 + 92 * x ^ 2 := add_le_add hEn hEp
              _ = 184 * x ^ 2 := by ring
          calc u * (En - Ep) ≤ u * |En - Ep| := mul_le_mul_of_nonneg_left (le_abs_self _) hu_nonneg
            _ ≤ x * (184 * x ^ 2) := mul_le_mul hu_le hsub_abs (abs_nonneg _) hx_pos.le
            _ = (184 * x) * x ^ 2 := by ring
            _ ≤ (184 * (1 / 64)) * x ^ 2 := by gcongr
            _ ≤ 4 * x ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)
        have h4 : Ep * En ≤ 8 * x ^ 2 := by
          calc Ep * En ≤ |Ep * En| := le_abs_self _
            _ = |Ep| * |En| := abs_mul Ep En
            _ ≤ (92 * x ^ 2) * (92 * x ^ 2) := by gcongr
            _ = (8464 * x ^ 2) * x ^ 2 := by ring
            _ ≤ (8464 * (1 / 64) ^ 2) * x ^ 2 := by gcongr
            _ ≤ 8 * x ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)
        have hu2 : -u ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg u)
        linarith only [hu2, h1, h2, h3, h4]
      rw [hid]
      calc (D δ_pos * D δ_neg - 1) / ((1 + D δ_pos) * (1 + D δ_neg))
            ≤ (196 * x ^ 2) / 1 :=
              div_le_div₀ (by positivity) hprod_le zero_lt_one
                (by nlinarith only [hD_nonneg δ_pos, hD_nonneg δ_neg])
        _ = (14 * x) ^ 2 := by ring
    let t_opt := Real.pi / (2 * eps)
    let r : Fin 4 → ℝ := Pi.single 0 1 - αp • vhp - αn • vhn
    have hr_dot : r ⬝ᵥ r = 1 - αp ^ 2 - αn ^ 2 := by
      have h0p : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ⬝ᵥ vhp = αp := by simp [αp]
      have h0n : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ⬝ᵥ vhn = αn := by simp [αn]
      have hp0 : vhp ⬝ᵥ (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = αp := by simp [αp]
      have hn0 : vhn ⬝ᵥ (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = αn := by simp [αn]
      have h00 : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
      have hnp : vhn ⬝ᵥ vhp = 0 := by rw [dotProduct_comm, hvhpn_ortho]
      simp only [r, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        h00, h0p, h0n, hp0, hn0, hvhp_unit, hvhn_unit, hvhpn_ortho, hnp]
      ring
    let HredC := (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom
    let U := NormedSpace.exp ((-Complex.I * (t_opt : ℂ)) • HredC)
    let vhpC : Fin 4 → ℂ := fun l ↦ (vhp l : ℂ)
    let vhnC : Fin 4 → ℂ := fun l ↦ (vhn l : ℂ)
    let rC : Fin 4 → ℂ := fun l ↦ (r l : ℂ)
    have hvhp_eig : reducedSearchHamiltonian φ μ γ *ᵥ vhp = (-γ * φ 0 + δ_pos) • vhp := by
      rw [Matrix.mulVec_smul, hvp_eig, smul_comm]
    have hvhn_eig : reducedSearchHamiltonian φ μ γ *ᵥ vhn = (-γ * φ 0 + δ_neg) • vhn := by
      rw [Matrix.mulVec_smul, hvn_eig, smul_comm]
    have hU_vhp : U *ᵥ vhpC =
        Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ)) • vhpC :=
      exp_mulVec_of_eigenvector (reducedSearchHamiltonian φ μ γ) vhp (-γ * φ 0 + δ_pos) t_opt
        hvhp_eig
    have hU_vhn : U *ᵥ vhnC =
        Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ)) • vhnC :=
      exp_mulVec_of_eigenvector (reducedSearchHamiltonian φ μ γ) vhn (-γ * φ 0 + δ_neg) t_opt
        hvhn_eig
    have he0_split : (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) =
        (αp : ℂ) • vhpC + (αn : ℂ) • vhnC + rC := by
      ext l
      have hl : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) l = αp * vhp l + αn * vhn l + r l := by
        simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vhpC, vhnC, rC]
      by_cases h0 : l = 0
      · subst h0; simp only [Pi.single_eq_same] at hl ⊢; exact_mod_cast hl
      · simp only [Pi.single_eq_of_ne h0] at hl ⊢; exact_mod_cast hl
    have hstate_split : reducedSearchState φ μ γ t_opt =
        ((αp : ℂ) * Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ))) •
          vhpC +
        ((αn : ℂ) * Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ))) •
          vhnC +
        U *ᵥ rC := by
      rw [reducedSearchState_def]
      change U *ᵥ Pi.single 0 (1 : ℂ) = _
      rw [he0_split, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hU_vhp, hU_vhn, smul_smul, smul_smul]
    let wC : Fin 4 → ℂ := fun l ↦ (Real.sqrt (μ l) : ℂ)
    let z : ℂ := ∑ l : Fin 4, wC l * reducedSearchState φ μ γ t_opt l
    let z_main : ℂ :=
      (-(αp ^ 2 * δ_pos / Real.sqrt (μ 0)) : ℝ) *
        Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ)) +
      (-(αn ^ 2 * δ_neg / Real.sqrt (μ 0)) : ℝ) *
        Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ))
    let z_rem : ℂ := ∑ l : Fin 4, wC l * (U *ᵥ rC) l
    have hz_eq : z = z_main + z_rem := by
      simp only [z, hstate_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      congr 1; congr 1
      · have hsum : ∑ l : Fin 4, wC l *
            ((αp : ℂ) * Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ)) *
              vhpC l) =
            ((∑ l : Fin 4, Real.sqrt (μ l) * vhp l) * αp : ℝ) *
              Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ)) := by
          push_cast; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by simp only [wC, vhpC]; ring
        rw [hsum, hw_vhp]; congr 1; push_cast; ring
      · have hsum : ∑ l : Fin 4, wC l *
            ((αn : ℂ) * Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ)) *
              vhnC l) =
            ((∑ l : Fin 4, Real.sqrt (μ l) * vhn l) * αn : ℝ) *
              Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ)) := by
          push_cast; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by simp only [wC, vhnC]; ring
        rw [hsum, hw_vhn]; congr 1; push_cast; ring
    have hz_rem_le : ‖z_rem‖ ≤ 14 * x := by
      have hU_unit : Uᴴ * U = 1 := by
        rw [exp_neg_I_smul_conjTranspose (reducedSearchHamiltonianC_isHermitian φ μ γ),
          ← exp_neg_I_smul_add, neg_add_cancel]
        simp
      have hcs : ‖z_rem‖ ^ 2 ≤ (∑ l : Fin 4, ‖wC l‖ ^ 2) * (∑ l : Fin 4, ‖(U *ᵥ rC) l‖ ^ 2) := by
        calc ‖z_rem‖ ^ 2 ≤ (∑ l : Fin 4, ‖wC l * (U *ᵥ rC) l‖) ^ 2 := by
              gcongr; exact norm_sum_le _ _
          _ = (∑ l : Fin 4, ‖wC l‖ * ‖(U *ᵥ rC) l‖) ^ 2 := by simp_rw [norm_mul]
          _ ≤ (∑ l : Fin 4, ‖wC l‖ ^ 2) * (∑ l : Fin 4, ‖(U *ᵥ rC) l‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hw_sq : ∑ l : Fin 4, ‖wC l‖ ^ 2 = 1 := by
        simp only [wC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hμ_nonneg _)]
        exact hμ_sum
      have hr_sq : ∑ l : Fin 4, ‖(U *ᵥ rC) l‖ ^ 2 = r ⬝ᵥ r := by
        rw [sum_norm_sq_unitary_mulVec hU_unit, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [rC, Complex.norm_real, Real.norm_eq_abs, sq, abs_mul_abs_self]
      rw [hw_sq, one_mul, hr_sq, hr_dot] at hcs
      exact (abs_le_of_sq_le_sq' (hcs.trans hr_norm_sq) (by positivity)).2
    have hz_main_err : |‖z_main‖ - eps / Real.sqrt (μ 0)| ≤ 16 * x := by
      let α := (Real.pi / (2 * eps)) * (δ_pos - eps)
      let β := (Real.pi / (2 * eps)) * (δ_neg + eps)
      let pp := αp ^ 2 * δ_pos
      let pn := αn ^ 2 * (-δ_neg)
      have hphase_p : Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ)) =
          (-Complex.I) * Complex.exp (Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (α : ℂ)) := by
        have harg : -Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_pos : ℝ) : ℂ) =
            (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) +
              (Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ)) +
              (-Complex.I * (α : ℂ)) := by
          simp only [t_opt, α]; push_cast; field_simp [heps_pos.ne']; ring
        rw [harg, Complex.exp_add, Complex.exp_add]
        have hpi2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
          rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_mul_I]
          simp
        rw [hpi2]
      have hphase_n : Complex.exp (-Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ)) =
          Complex.I * Complex.exp (Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (β : ℂ)) := by
        have harg : -Complex.I * (t_opt : ℂ) * ((-γ * φ 0 + δ_neg : ℝ) : ℂ) =
            (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) +
              (Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ)) +
              (-Complex.I * (β : ℂ)) := by
          simp only [t_opt, β]; push_cast; field_simp [heps_pos.ne']; ring
        rw [harg, Complex.exp_add, Complex.exp_add]
        have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
          rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
            ring, Complex.exp_mul_I]
          simp
        rw [hpi2]
      have hz_main_eq : z_main =
          (Complex.I * Complex.exp (Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ))) *
            (((pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
              (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ))) /
              ((Real.sqrt (μ 0) : ℝ) : ℂ)) := by
        simp only [z_main, pp, pn, hphase_p, hphase_n]; push_cast; ring
      have hunit_norm : ‖Complex.I * Complex.exp (Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ))‖ =
          1 := by
        rw [norm_mul, Complex.norm_I, one_mul,
          show Complex.I * ((t_opt * (γ * φ 0) : ℝ) : ℂ) =
            ((t_opt * (γ * φ 0) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
      have hnorm_zmain : ‖z_main‖ =
          ‖(pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ))‖ / Real.sqrt (μ 0) := by
        rw [hz_main_eq, norm_mul, hunit_norm, one_mul, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hμ₀)]
      have hpp_pn_sum : |pp - (1 / 2) * eps| + |pn - (1 / 2) * eps| ≤ 8 * eps * x := by
        have hid_p : pp - (1 / 2) * eps = (αp ^ 2 - 1 / 2) * δ_pos + (1 / 2) * (δ_pos - eps) := by
          simp only [pp]; ring
        have hid_n : pn - (1 / 2) * eps =
            (αn ^ 2 - 1 / 2) * (-δ_neg) + (1 / 2) * (-δ_neg - eps) := by
          simp only [pn]; ring
        have hpp_tight : |pp - (1 / 2) * eps| ≤ (7 / 2) * eps * x := by
          rw [hid_p]
          calc |(αp ^ 2 - 1 / 2) * δ_pos + (1 / 2) * (δ_pos - eps)|
                ≤ |(αp ^ 2 - 1 / 2) * δ_pos| + |(1 / 2) * (δ_pos - eps)| := abs_add_le _ _
            _ = |αp ^ 2 - 1 / 2| * δ_pos + (1 / 2) * |δ_pos - eps| := by
                rw [abs_mul, abs_of_pos hδp_pos, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            _ ≤ ((3 / 2) * x) * eps + (1 / 2) * (4 * eps * x) := by
                gcongr
                · exact hδp_mem.2
                · simpa [one_mul] using hδp_near
            _ = (7 / 2) * eps * x := by ring
        have hpn_tight : |pn - (1 / 2) * eps| ≤ (17 / 4) * eps * x := by
          rw [hid_n]
          have hdn_le : -δ_neg ≤ (3 / 2) * eps := by linarith only [hδn_mem.1, hη_le, heps_pos]
          have hdn_nn : 0 ≤ -δ_neg := (neg_pos.mpr hδn_neg).le
          have hdn_near : |-δ_neg - eps| ≤ 4 * eps * x := by
            rw [show -δ_neg - eps = -(δ_neg - (-1) * eps) by ring, abs_neg]; exact hδn_near
          calc |(αn ^ 2 - 1 / 2) * (-δ_neg) + (1 / 2) * (-δ_neg - eps)|
                ≤ |(αn ^ 2 - 1 / 2) * (-δ_neg)| + |(1 / 2) * (-δ_neg - eps)| := abs_add_le _ _
            _ = |αn ^ 2 - 1 / 2| * (-δ_neg) + (1 / 2) * |-δ_neg - eps| := by
                rw [abs_mul, abs_of_pos (neg_pos.mpr hδn_neg), abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            _ ≤ ((3 / 2) * x) * ((3 / 2) * eps) + (1 / 2) * (4 * eps * x) := by gcongr
            _ = (17 / 4) * eps * x := by ring
        linarith only [hpp_tight, hpn_tight, mul_nonneg heps_pos.le hx_pos.le]
      have hα_abs : |α| ≤ 8 * x := by
        rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]
        calc Real.pi / (2 * eps) * |δ_pos - eps|
              ≤ 4 / (2 * eps) * (4 * eps * x) := by
                gcongr
                · exact Real.pi_le_four
                · simpa [one_mul] using hδp_near
          _ = 8 * x := by field_simp [heps_pos.ne']; ring
      have hβ_abs : |β| ≤ 8 * x := by
        rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]
        calc Real.pi / (2 * eps) * |δ_neg + eps|
              ≤ 4 / (2 * eps) * (4 * eps * x) := by
                gcongr
                · exact Real.pi_le_four
                · simpa [neg_one_mul, sub_neg_eq_add] using hδn_near
          _ = 8 * x := by field_simp [heps_pos.ne']; ring
      have hamp_diff : ‖(pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
          (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) - (eps : ℂ)‖ ≤ 16 * eps * x := by
        have hsplit : (pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) - (eps : ℂ) =
            ((pp - (1 / 2) * eps : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            (((1 / 2) * eps : ℝ) : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1) +
            (((pn - (1 / 2) * eps : ℝ) : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) +
            (((1 / 2) * eps : ℝ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) - 1)) := by
          push_cast; ring
        have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
          rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hsplit]
        calc
          ‖((pp - (1 / 2) * eps : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
              (((1 / 2) * eps : ℝ) : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1) +
              (((pn - (1 / 2) * eps : ℝ) : ℂ) * Complex.exp (-Complex.I * (β : ℂ)) +
              (((1 / 2) * eps : ℝ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) - 1))‖
              ≤ ‖((pp - (1 / 2) * eps : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ))‖ +
                ‖(((1 / 2) * eps : ℝ) : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1)‖ +
                (‖((pn - (1 / 2) * eps : ℝ) : ℂ) * Complex.exp (-Complex.I * (β : ℂ))‖ +
                ‖(((1 / 2) * eps : ℝ) : ℂ) * (Complex.exp (-Complex.I * (β : ℂ)) - 1)‖) :=
                  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          _ = |pp - (1 / 2) * eps| + (1 / 2) * eps * ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ +
                (|pn - (1 / 2) * eps| +
                  (1 / 2) * eps * ‖Complex.exp (-Complex.I * (β : ℂ)) - 1‖) := by
                simp only [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_div, abs_one, abs_two, abs_of_pos heps_pos]
          _ ≤ |pp - (1 / 2) * eps| + (1 / 2) * eps * |α| +
                (|pn - (1 / 2) * eps| + (1 / 2) * eps * |β|) := by
                gcongr
                · exact norm_exp_neg_I_mul_ofReal_sub_one α
                · exact norm_exp_neg_I_mul_ofReal_sub_one β
          _ ≤ 8 * eps * x + (1 / 2) * eps * (8 * x) + (1 / 2) * eps * (8 * x) := by
                linarith only [hpp_pn_sum,
                  mul_le_mul_of_nonneg_left hα_abs (by positivity : 0 ≤ (1 / 2) * eps),
                  mul_le_mul_of_nonneg_left hβ_abs (by positivity : 0 ≤ (1 / 2) * eps)]
          _ = 16 * eps * x := by ring
      rw [hnorm_zmain, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hμ₀)]
      have htri : |‖(pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
          (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ))‖ - eps| ≤ 16 * eps * x := by
        have h1 := abs_norm_sub_norm_le
          ((pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ))) (eps : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos heps_pos] at h1
        exact h1.trans hamp_diff
      calc |‖(pp : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            (pn : ℂ) * Complex.exp (-Complex.I * (β : ℂ))‖ - eps| / Real.sqrt (μ 0)
            ≤ (16 * eps * x) / Real.sqrt (μ 0) := by gcongr
        _ = 16 * (eps / Real.sqrt (μ 0)) * x := by ring
        _ ≤ 16 * 1 * x := by gcongr
        _ = 16 * x := by ring
    have hz_amp_err : |‖z‖ - eps / Real.sqrt (μ 0)| ≤ 30 * x := by
      have hid : ‖z‖ - eps / Real.sqrt (μ 0) =
          (‖z‖ - ‖z_main‖) + (‖z_main‖ - eps / Real.sqrt (μ 0)) := by ring
      have h1 : |‖z‖ - ‖z_main‖| ≤ 14 * x := by
        rw [hz_eq]
        have hsub : ‖z_main + z_rem - z_main‖ ≤ 14 * x := by
          simpa [add_sub_cancel_left] using hz_rem_le
        exact (abs_norm_sub_norm_le _ _).trans hsub
      rw [hid]
      linarith only [abs_add_le (‖z‖ - ‖z_main‖) (‖z_main‖ - eps / Real.sqrt (μ 0)), h1,
        hz_main_err]
    have hz_prob : reducedSuccessProb φ μ γ t_opt = ‖z‖ ^ 2 :=
      reducedSuccessProb_def φ μ γ t_opt
    have hz_norm_le_one : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
        rw [one_pow, ← hz_prob]
        exact reducedSuccessProb_le_one φ μ γ t_opt hμ_nonneg hμ_sum
      exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
    rw [hz_prob]
    have hid : ‖z‖ ^ 2 - eps ^ 2 / μ 0 =
        (‖z‖ - eps / Real.sqrt (μ 0)) * (‖z‖ + eps / Real.sqrt (μ 0)) := by
      rw [show eps ^ 2 / μ 0 = (eps / Real.sqrt (μ 0)) ^ 2 by rw [div_pow, Real.sq_sqrt hμ₀.le]]
      ring
    rw [hid, abs_mul]
    have hsum_pos : 0 ≤ ‖z‖ + eps / Real.sqrt (μ 0) := by positivity
    calc |‖z‖ - eps / Real.sqrt (μ 0)| * |‖z‖ + eps / Real.sqrt (μ 0)|
          ≤ (30 * x) * (1 + 1) := by
            gcongr; rw [abs_of_nonneg hsum_pos]; linarith only [hz_norm_le_one, heps_div_sqrt_le]
      _ = 60 * x := by ring
      _ ≤ 64 * x := mul_le_mul_of_nonneg_right (by norm_num) hx_pos.le
  · have hx_ge : 1 / 64 ≤ x := le_of_not_gt hx
    have hp_nonneg : 0 ≤ reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) :=
      reducedSuccessProb_nonneg _ _ _ _
    have hp_le : reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) ≤ 1 :=
      reducedSuccessProb_le_one φ μ γ (Real.pi / (2 * eps)) hμ_nonneg hμ_sum
    have habs_le_one : |reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) - eps ^ 2 / μ 0| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hp_nonneg, htarget_le_one],
        by linarith only [hp_le, htarget_nonneg]⟩
    linarith only [hx_ge, habs_le_one]

/-- **Unconditional gap-ratio spectral approximation theorem**: for any 4-eigenvalue search system
with positive spectral gaps `Δ_j = γ (φ_0 - φ_{j+1}) ≥ Δ_min > 0`, `μ_0 > 0`, `∑ l, μ_l = 1`, and
optimality condition `∑ j, μ_{j+1} / Δ_j = 1`, the reduced success probability at
`t_{\mathrm{opt}} = π / (2ε)` satisfies
`|reducedSuccessProb φ μ γ (π / (2ε)) - ε² / μ_0| ≤ 64 * (ε / Δ_min)` (dropping any explicit
smallness hypothesis on `ε / Δ_min`, since unitarity covers the regime `ε / Δ_min ≥ 1 / 8`). -/
theorem abs_reducedSuccessProb_at_tOpt_sub_le (φ μ : Fin 4 → ℝ) (γ Δ_min : ℝ)
    (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j : Fin 3, Δ_min ≤ γ * (φ 0 - φ j.succ))
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ₀ : 0 < μ 0) (hμ_sum : ∑ l : Fin 4, μ l = 1)
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1) :
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    |reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) - eps ^ 2 / μ 0| ≤ 64 * (eps / Δ_min) := by
  intro eps
  let Δ : Fin 3 → ℝ := fun j ↦ γ * (φ 0 - φ j.succ)
  let S₂ : ℝ := ∑ j : Fin 3, μ j.succ / Δ j ^ 2
  let M₃ : ℝ := ∑ j : Fin 3, μ j.succ / Δ j ^ 3
  have hS₂_pos : 0 < S₂ := by
    have hsum_ne : (∑ j : Fin 3, μ j.succ / Δ j) ≠ 0 := by rw [hγ_opt]; exact one_ne_zero
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hΔj : 0 < Δ j := hΔ_min.trans_le (hΔ_le j)
    have hμj : 0 < μ j.succ := lt_of_le_of_ne (hμ_nonneg j.succ) fun h ↦ hj (by simp [← h])
    exact Finset.sum_pos' (fun k _ ↦ div_nonneg (hμ_nonneg k.succ) (sq_nonneg _))
      ⟨j, Finset.mem_univ j, div_pos hμj (sq_pos_of_pos hΔj)⟩
  have hS₂_ge_one : 1 ≤ S₂ := by
    have hcs : (∑ j : Fin 3, μ j.succ / Δ j) ^ 2 ≤ (∑ j : Fin 3, μ j.succ) * S₂ := by
      have hid : ∑ j : Fin 3, μ j.succ / Δ j =
          ∑ j : Fin 3, Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / Δ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_div_assoc, Real.mul_self_sqrt (hμ_nonneg j.succ)]
      rw [hid]
      calc (∑ j : Fin 3, Real.sqrt (μ j.succ) * (Real.sqrt (μ j.succ) / Δ j)) ^ 2
            ≤ (∑ j : Fin 3, Real.sqrt (μ j.succ) ^ 2) *
                (∑ j : Fin 3, (Real.sqrt (μ j.succ) / Δ j) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j : Fin 3, μ j.succ) * S₂ := by
              congr 1
              · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hμ_nonneg j.succ)
              · refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [div_pow, Real.sq_sqrt (hμ_nonneg j.succ)]
    rw [hγ_opt, one_pow] at hcs
    have hsum_ex : ∑ j : Fin 3, μ j.succ ≤ 1 := by
      have h4 := hμ_sum; rw [Fin.sum_univ_succ] at h4; linarith
    nlinarith only [hcs, hsum_ex, hS₂_pos]
  have heps_pos : 0 < eps := Real.sqrt_pos.mpr (div_pos hμ₀ hS₂_pos)
  have heps_sq : eps ^ 2 = μ 0 / S₂ := Real.sq_sqrt (div_pos hμ₀ hS₂_pos).le
  by_cases heps_le : eps ≤ (1 / 8) * Δ_min
  · have hM₃_le : M₃ ≤ S₂ / Δ_min := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : μ j.succ / Δ j ^ 3 ≤ μ j.succ / (Δ_min * Δ j ^ 2) :=
        div_le_div_of_nonneg_left (hμ_nonneg j.succ)
          (mul_pos hΔ_min (sq_pos_of_pos (hΔ_min.trans_le (hΔ_le j))))
          ((mul_le_mul_of_nonneg_right (hΔ_le j) (sq_nonneg (Δ j))).trans_eq (by ring))
      exact h1.trans_eq (by rw [div_div, mul_comm Δ_min (Δ j ^ 2)])
    have hdiv : eps / Δ_min ≤ 1 / 8 := (div_le_iff₀ hΔ_min).mpr (by linarith)
    have hη_le : 4 * eps ^ 4 * M₃ / μ 0 ≤ (1 / 2) * eps := by
      calc 4 * eps ^ 4 * M₃ / μ 0 ≤ 4 * eps ^ 4 * (S₂ / Δ_min) / μ 0 := by gcongr
        _ = 4 * eps ^ 2 * (eps ^ 2 * S₂ / μ 0) / Δ_min := by ring
        _ = 4 * eps ^ 2 * 1 / Δ_min := by
            rw [heps_sq, div_mul_cancel₀ _ hS₂_pos.ne', div_self hμ₀.ne']
        _ = 4 * eps * (eps / Δ_min) := by ring
        _ ≤ 4 * eps * (1 / 8) := by gcongr
        _ = (1 / 2) * eps := by ring
    exact abs_reducedSuccessProb_at_tOpt_sub_le_of_eta φ μ γ Δ_min hΔ_min hΔ_le hμ_nonneg hμ₀
      hμ_sum hγ_opt (by linarith) hη_le
  · have hgt : (1 / 8) * Δ_min < eps := lt_of_not_ge heps_le
    have hratio : 1 / 8 ≤ eps / Δ_min := (le_div_iff₀ hΔ_min).mpr hgt.le
    have htarget_nonneg : 0 ≤ eps ^ 2 / μ 0 := by positivity
    have htarget_le_one : eps ^ 2 / μ 0 ≤ 1 := by
      rw [heps_sq, div_div, mul_comm S₂ (μ 0), ← div_div, div_self hμ₀.ne', one_div]
      exact inv_le_one_of_one_le₀ hS₂_ge_one
    have hp_nonneg : 0 ≤ reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) :=
      reducedSuccessProb_nonneg _ _ _ _
    have hp_le : reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) ≤ 1 :=
      reducedSuccessProb_le_one φ μ γ (Real.pi / (2 * eps)) hμ_nonneg hμ_sum
    have habs_le_one : |reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) - eps ^ 2 / μ 0| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hp_nonneg, htarget_le_one],
        by linarith only [hp_le, htarget_nonneg]⟩
    linarith only [hratio, habs_le_one]

/-- **Full-graph optimal-time success probability approximation**: combines the exact `4 × 4`
invariant-subspace unitary reduction (`searchSuccessProb_eq_reducedSuccessProb`) with
`abs_reducedSuccessProb_at_tOpt_sub_le`. -/
theorem abs_searchSuccessProb_at_tOpt_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} (hW : Finset.Nonempty W)
    {φ μ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E)
    (hE0 : E 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1)
    (hbal : IsSpectrallyRowBalanced E W μ) (γ Δ_min : ℝ) (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j : Fin 3, Δ_min ≤ γ * (φ 0 - φ j.succ))
    (hμ₀ : 0 < μ 0) (hμ_sum : ∑ l : Fin 4, μ l = 1)
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1) :
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    |searchSuccessProb G γ W (Real.pi / (2 * eps)) - eps ^ 2 / μ 0| ≤ 64 * (eps / Δ_min) := by
  intro eps
  rw [searchSuccessProb_eq_reducedSuccessProb hW hdecomp hE0 hbal]
  exact abs_reducedSuccessProb_at_tOpt_sub_le φ μ γ Δ_min hΔ_min hΔ_le
    ((isSpectrallyRowBalanced_def E W μ).mp hbal).1 hμ₀ hμ_sum hγ_opt

/-- **Approximate-time perturbation bound** for `reducedSuccessProb` at any time `t_approx` near
`t_{\mathrm{opt}} = π / (2ε)`. -/
theorem abs_reducedSuccessProb_at_approxTime_sub_le (φ μ : Fin 4 → ℝ) (γ Δ_min t_approx : ℝ)
    (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j : Fin 3, Δ_min ≤ γ * (φ 0 - φ j.succ))
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ₀ : 0 < μ 0) (hμ_sum : ∑ l : Fin 4, μ l = 1)
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1) :
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    |reducedSuccessProb φ μ γ t_approx - eps ^ 2 / μ 0| ≤
      2 * Real.sqrt (μ 0) * |t_approx - Real.pi / (2 * eps)| + 64 * (eps / Δ_min) := by
  intro eps
  have h1 := abs_reducedSuccessProb_sub_le φ μ γ t_approx (Real.pi / (2 * eps)) hμ_nonneg hμ_sum
  have h2 := abs_reducedSuccessProb_at_tOpt_sub_le φ μ γ Δ_min hΔ_min hΔ_le hμ_nonneg hμ₀
    hμ_sum hγ_opt
  dsimp only at h2
  have htri : |reducedSuccessProb φ μ γ t_approx - eps ^ 2 / μ 0| ≤
      |reducedSuccessProb φ μ γ t_approx - reducedSuccessProb φ μ γ (Real.pi / (2 * eps))| +
      |reducedSuccessProb φ μ γ (Real.pi / (2 * eps)) - eps ^ 2 / μ 0| :=
    abs_sub_le _ _ _
  exact htri.trans (add_le_add h1 h2)

/-- **Full-graph approximate-time success probability bound** at any time `t_approx` near
`t_{\mathrm{opt}} = π / (2ε)`. -/
theorem abs_searchSuccessProb_at_approxTime_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} (hW : Finset.Nonempty W)
    {φ μ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E)
    (hE0 : E 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1)
    (hbal : IsSpectrallyRowBalanced E W μ) (γ Δ_min t_approx : ℝ) (hΔ_min : 0 < Δ_min)
    (hΔ_le : ∀ j : Fin 3, Δ_min ≤ γ * (φ 0 - φ j.succ))
    (hμ₀ : 0 < μ 0) (hμ_sum : ∑ l : Fin 4, μ l = 1)
    (hγ_opt : ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) = 1) :
    let eps := Real.sqrt (μ 0 / ∑ j : Fin 3, μ j.succ / (γ * (φ 0 - φ j.succ)) ^ 2)
    |searchSuccessProb G γ W t_approx - eps ^ 2 / μ 0| ≤
      2 * Real.sqrt (μ 0) * |t_approx - Real.pi / (2 * eps)| + 64 * (eps / Δ_min) := by
  intro eps
  rw [searchSuccessProb_eq_reducedSuccessProb hW hdecomp hE0 hbal]
  exact abs_reducedSuccessProb_at_approxTime_sub_le φ μ γ Δ_min t_approx hΔ_min hΔ_le
    ((isSpectrallyRowBalanced_def E W μ).mp hbal).1 hμ₀ hμ_sum hγ_opt

/-- Packages the 4-eigenvalue spectral decomposition of a symmetric `t`-design (`2 ≤ t ≤ v`,
`#B = v`) into `IsSpectralDecomp4`. -/
theorem isSpectralDecomp4_design {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    IsSpectralDecomp4 (designLeviGraph V B) (designEigenvalue t v k l)
      (designSpectralProj V B t v k l) where
  symm i := designSpectralProj_isSymm B t v k l i
  idem i := designSpectralProj_mul_self ht htv hB hsym i
  ortho _ _ hne := designSpectralProj_mul_of_ne ht htv hB hsym hne
  sum_eq_one := sum_designSpectralProj_eq_one ht htv hB hsym
  adj_eq := adjMatrix_designLeviGraph_eq_sum_smul ht htv hB hsym

/-- Identifies the `0`-th spectral projector `E_k` of `designLeviGraph V B` with the normalized
all-ones matrix `|V ⊕ B|⁻¹ J`. -/
theorem designSpectralProj_zero_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    designSpectralProj V B t v k l 0 =
      (Fintype.card (V ⊕ B) : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1 := by
  ext x y
  have hcard : Fintype.card (V ⊕ B) = 2 * v := by
    rw [Fintype.card_sum, hB.card_ground, Fintype.card_coe, hsym]; ring
  rw [designSpectralProj_zero, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, hcard]
  push_cast
  rcases x with p₁ | β₁ <;> rcases y with p₂ | β₂ <;>
    simp [projTop_apply_inl_inl, projTop_apply_inl_inr, projTop_apply_inr_inl,
      projTop_apply_inr_inr]

end OptimalTimeApproximation

end Papers.arxiv_2310_14141

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.AntiConcentration
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Appendix A Parameter Bounds, Projection Norm Bounds, and Whitening Double-Counting

This module provides:

* **Appendix A (`paramR`, `paramK`, `paramL`)** (`appendix_missing_proof.tex:1-26`,
  `main.tex:386-394`): concrete parameter inequalities `eq_qr`, `eq_lr`, `eq_m` under explicit
  thresholds `15 ≤ k'`, `660 ≤ ℓ'`, `28 ≤ r'`.
* **Linear-algebraic & trace-norm helpers**: `quadForm_re_le_trace_of_posSemidef`,
  `traceNorm_sub_proj_le_eight_fifths`, `PosSemidef.mulVec_eq_zero_of_quadForm_eq_zero`.
* **Whitening & anti-concentration double-counting engine**:
  `exists_whitening_of_posSemidef` and `card_bad_rows_of_whitened_hermitian`, shared by both
  Lemma 4.10 (`lemma_g_a`) and Lemma 5.2 (`lemma_badness`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Parameter Definitions and Appendix A Inequalities -/

section Parameters

/-- Derived error parameter `r = min { r' / 4, ℓ' / 26 + 1 / 6, (k' - 1) / 2 }`
(`main.tex:386`). -/
noncomputable def paramR (k' ℓ' r' : ℝ) : ℝ :=
  min (r' / 4) (min (ℓ' / 26 + 1 / 6) ((k' - 1) / 2))

/-- Derived row-entropy parameter `k = k' - 1` (`main.tex:389`). -/
def paramK (k' : ℝ) : ℝ := k' - 1

/-- Derived column-entropy parameter `ℓ = (ℓ' - 13 r - 2) / 5` (`main.tex:389`). -/
noncomputable def paramL (k' ℓ' r' : ℝ) : ℝ :=
  (ℓ' - 13 * paramR k' ℓ' r' - 2) / 5

theorem paramR_eq (k' ℓ' r' : ℝ) :
    paramR k' ℓ' r' = min (r' / 4) (min (ℓ' / 26 + 1 / 6) ((k' - 1) / 2)) := by rfl

theorem paramK_eq (k' : ℝ) : paramK k' = k' - 1 := by rfl

theorem paramL_eq (k' ℓ' r' : ℝ) :
    paramL k' ℓ' r' = (ℓ' - 13 * paramR k' ℓ' r' - 2) / 5 := by rfl

theorem paramR_le_quarter (k' ℓ' r' : ℝ) : paramR k' ℓ' r' ≤ r' / 4 :=
  min_le_left _ _

theorem paramR_le_l_term (k' ℓ' r' : ℝ) : paramR k' ℓ' r' ≤ ℓ' / 26 + 1 / 6 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem paramR_le_k_term (k' ℓ' r' : ℝ) : paramR k' ℓ' r' ≤ (k' - 1) / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem paramR_ge_seven {k' ℓ' r' : ℝ} (hk' : 15 ≤ k') (hℓ' : 660 ≤ ℓ') (hr' : 28 ≤ r') :
    7 ≤ paramR k' ℓ' r' := by
  unfold paramR
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

theorem paramL_ge_three {k' ℓ' r' : ℝ} (hℓ' : 660 ≤ ℓ') :
    3 ≤ paramL k' ℓ' r' := by
  unfold paramL
  have hr := paramR_le_l_term k' ℓ' r'
  linarith

theorem paramL_add_one_le {k' ℓ' r' : ℝ} (hk' : 15 ≤ k') (hℓ' : 660 ≤ ℓ') (hr' : 28 ≤ r') :
    paramL k' ℓ' r' + 1 ≤ ℓ' := by
  unfold paramL
  have hr := paramR_ge_seven hk' hℓ' hr'
  linarith

/-- **Appendix A, Eq. (2)** (`eq:qr`, `main.tex:391`, `appendix_missing_proof.tex:5`):
`q + r + 1 - r' ≤ -2 r - 6`. -/
theorem eq_qr_strong {k' ℓ' r' : ℝ} {q : ℕ} (hq : (q : ℝ) ≤ paramR k' ℓ' r' - 7) :
    (q : ℝ) + paramR k' ℓ' r' + 1 - r' ≤ -2 * paramR k' ℓ' r' - 6 := by
  have hr := paramR_le_quarter k' ℓ' r'
  linarith

/-- **Appendix A, Eq. (2)** (`eq:qr`, `main.tex:391`). -/
theorem eq_qr {k' ℓ' r' : ℝ} {q : ℕ} (hq : (q : ℝ) ≤ paramR k' ℓ' r' - 7) :
    (q : ℝ) + paramR k' ℓ' r' + 1 - r' ≤ -2 * paramR k' ℓ' r' := by
  linarith [eq_qr_strong hq]

/-- **Appendix A, Eq. (3)** (`eq:lr`, `main.tex:392`, `appendix_missing_proof.tex:7-12`):
`2 ℓ + 9 r - n ≤ -r`. -/
theorem eq_lr {k' ℓ' r' n : ℝ} (hℓ' : 0 ≤ ℓ') (hℓ'n : ℓ' ≤ n) :
    2 * paramL k' ℓ' r' + 9 * paramR k' ℓ' r' - n ≤ -paramR k' ℓ' r' := by
  unfold paramL
  have hr := paramR_le_l_term k' ℓ' r'
  linarith

/-- **Appendix A, Eq. (4)** (`eq:m`, `main.tex:393`, `appendix_missing_proof.tex:14-25`):
`(k - r) ℓ ≥ 2 m + 4 r + 1`. -/
theorem eq_m {k' ℓ' r' : ℝ} {m : ℕ} (hk' : 15 ≤ k') (hℓ' : 660 ≤ ℓ') (hr' : 28 ≤ r')
    (hm : (m : ℝ) ≤ (k' - 1) * ℓ' / 44) :
    2 * (m : ℝ) + 4 * paramR k' ℓ' r' + 1 ≤
      (paramK k' - paramR k' ℓ' r') * paramL k' ℓ' r' := by
  have hr_k := paramR_le_k_term k' ℓ' r'
  have hr_l := paramR_le_l_term k' ℓ' r'
  have hr7 := paramR_ge_seven hk' hℓ' hr'
  have hkr : (k' - 1) / 2 ≤ paramK k' - paramR k' ℓ' r' := by
    unfold paramK
    linarith
  have hl : ℓ' / 11 + 5 ≤ paramL k' ℓ' r' := by
    unfold paramL
    linarith
  have hprod : ((k' - 1) / 2) * (ℓ' / 11 + 5) ≤
      (paramK k' - paramR k' ℓ' r') * paramL k' ℓ' r' :=
    mul_le_mul hkr hl (by linarith) (by linarith)
  linarith

/-- `2 ^ (-log₂ |X|) = |X|⁻¹` for finite nonempty `X`. -/
theorem two_rpow_neg_logb_card {X : Type*} [Fintype X] [Nonempty X] :
    (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) = (Fintype.card X : ℝ)⁻¹ := by
  have hc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hc]

theorem two_rpow_neg_half_logb_card_sq {X : Type*} [Fintype X] [Nonempty X] :
    ((2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) ^ 2 = (Fintype.card X : ℝ)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have heq : -(Real.logb 2 (Fintype.card X)) / 2 * (2 : ℕ) = -Real.logb 2 (Fintype.card X) := by
    push_cast; ring
  rw [heq, two_rpow_neg_logb_card]

theorem exp_neg_one_le : Real.exp (-1) ≤ 27 / 64 := by
  have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
    have := Real.add_one_le_exp (1 / 3 : ℝ)
    linarith
  have hcube : (64 / 27 : ℝ) ≤ Real.exp 1 := by
    calc (64 / 27 : ℝ) = (4 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp (1 / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 27 / 64)]
  linarith

end Parameters

/-! ### Linear-Algebraic Helpers, Whitening, and Anti-Concentration Double-Counting -/

section Helpers

variable {X : Type*}

/-- For any PSD matrix `A` and unit vector `v`, `Re ⟨v, A v⟩ ≤ Re Tr[A]`. -/
theorem quadForm_re_le_trace_of_posSemidef {V : Type*} [Fintype V]
    {A : Matrix V V ℂ} (hA : A.PosSemidef) {v : EuclideanSpace ℂ V} (hv : ‖v‖ = 1) :
    (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)).re ≤ A.trace.re := by
  classical
  let P : Matrix V V ℂ := pureState v
  have hP_herm : Pᴴ = P := (posSemidef_pureState v).isHermitian.eq
  have hP_sq : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, pureState_apply]
    have hnorm : ∑ k : V, star (v.ofLp k) * v.ofLp k = 1 := by
      have hsq : ∑ k : V, ‖v.ofLp k‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
      have hterm (k : V) : star (v.ofLp k) * v.ofLp k = ((‖v.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    calc ∑ k : V, v.ofLp i * star (v.ofLp k) * (v.ofLp k * star (v.ofLp j))
        = v.ofLp i * (∑ k : V, star (v.ofLp k) * v.ofLp k) * star (v.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = v.ofLp i * star (v.ofLp j) := by rw [hnorm, mul_one]
  have hP : IsOrthProj P := ⟨hP_herm, hP_sq⟩
  have htr_P : (P * A).trace = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, P, pureState_apply, dotProduct, mulVec,
      Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hcomp : 0 ≤ ((1 - P) * A).trace.re :=
    (Complex.nonneg_iff.mp (hP.one_sub.posSemidef.trace_mul_nonneg hA)).1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr_P] at hcomp
  linarith

/-- For any PSD matrix `ρ` and orthogonal projection `P`, `‖ρ - P ρ P‖_Tr ≤ (8 / 5) Tr[ρ]`,
combining the triangle inequality with Proposition 4.2 (`prop_distance_weight`). -/
theorem traceNorm_sub_proj_le_eight_fifths {V : Type*} [Fintype V] [DecidableEq V]
    {ρ P : Matrix V V ℂ} (hρ : ρ.PosSemidef) (hP : IsOrthProj P) :
    (ρ - P * ρ * P).traceNorm ≤ (8 / 5 : ℝ) * ρ.trace.re := by
  have hρ_nn : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  have hσ_psd : (P * ρ * P).PosSemidef := by
    have heq : P * ρ * P = P * ρ * Pᴴ := by rw [hP.herm]
    rw [heq]
    exact hρ.mul_mul_conjTranspose_same P
  have htr_σ : (P * ρ * P).trace = (P * ρ).trace := by
    rw [trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hP.idemp]
  have hPρ_nn : 0 ≤ (P * ρ).trace.re := by
    rw [← htr_σ]
    exact (Complex.nonneg_iff.mp hσ_psd.trace_nonneg).1
  by_cases hle : 5 * (P * ρ).trace.re ≤ 3 * ρ.trace.re
  · have htri : (ρ - P * ρ * P).traceNorm ≤ ρ.traceNorm + (P * ρ * P).traceNorm := by
      have hsub : ρ - P * ρ * P = ρ + (-(P * ρ * P)) := sub_eq_add_neg _ _
      rw [hsub]
      refine (traceNorm_add_le ρ (-(P * ρ * P))).trans ?_
      have hneg : (-(P * ρ * P)).traceNorm = (P * ρ * P).traceNorm := by
        rw [show -(P * ρ * P) = (-1 : ℂ) • (P * ρ * P) by simp, traceNorm_smul]
        simp
      rw [hneg]
    rw [traceNorm_of_posSemidef hρ, traceNorm_of_posSemidef hσ_psd, htr_σ] at htri
    linarith
  · push Not at hle
    have hdw := prop_distance_weight hρ hP
    have hsq : (ρ - P * ρ * P).traceNorm ^ 2 ≤ ((8 / 5 : ℝ) * ρ.trace.re) ^ 2 := by
      nlinarith
    nlinarith [traceNorm_nonneg (ρ - P * ρ * P)]

/-- For a PSD matrix `A` and vector `w`, if `wᴴ A w = 0` then `A *ᵥ w = 0`. -/
theorem posSemidef_mulVec_eq_zero_of_quadForm_eq_zero {V : Type*} [Fintype V]
    {A : Matrix V V ℂ} (hA : A.PosSemidef) {w : V → ℂ} (hw : star w ⬝ᵥ (A *ᵥ w) = 0) :
    A *ᵥ w = 0 := by
  classical
  let S := CFC.sqrt A
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSw_norm : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = 0 := by
    have h1 : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = star w ⬝ᵥ ((Sᴴ * S) *ᵥ w) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, Matrix.mul_apply,
        conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      let F : V × V × V → ℂ := fun ⟨i, j, k⟩ => star (w j) * star (S i j) * (S i k * w k)
      have hL : (∑ i : V, ∑ k : V, ∑ j : V, star (w j) * star (S i j) * (S i k * w k)) =
          ∑ t : V × V × V, F t := by
        let e : (V × V × V) ≃ (V × V × V) :=
          { toFun := fun ⟨i, k, j⟩ => ⟨i, j, k⟩
            invFun := fun ⟨i, j, k⟩ => ⟨i, k, j⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
        simp only [Fintype.sum_prod_type, F, e, Equiv.coe_fn_mk]
      have hR : (∑ j : V, ∑ k : V, ∑ i : V, star (w j) * (star (S i j) * S i k * w k)) =
          ∑ t : V × V × V, F t := by
        let e : (V × V × V) ≃ (V × V × V) :=
          { toFun := fun ⟨j, k, i⟩ => ⟨i, j, k⟩
            invFun := fun ⟨i, j, k⟩ => ⟨j, k, i⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
        simp only [Fintype.sum_prod_type, F, e, Equiv.coe_fn_mk]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by ring
      exact hL.trans hR.symm
    rw [h1, hS_herm, hS_sq, hw]
  have hSw : S *ᵥ w = 0 := by
    funext i
    have hsum : ∑ j : V, ‖(S *ᵥ w) j‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hSw_norm
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      have hterm (j : V) : (star ((S *ᵥ w) j) * (S *ᵥ w) j).re = ‖(S *ᵥ w) j‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simpa only [hterm] using hre
    have hi : ‖(S *ᵥ w) i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [← hS_sq, ← mulVec_mulVec, hSw, mulVec_zero]

/-- For a PSD matrix `τ` on `X × V`, whitening onto the positive-eigenvalue subspace `V'` of
`H = Tr_X[τ]`: returns the index subtype `V'`, whitening matrix `Q : Matrix V V' ℂ`, and
whitened PSD matrix `τ' = (1_X ⊗ Q)ᴴ τ (1_X ⊗ Q)` with `Tr_X[τ'] = 1`. -/
theorem exists_whitening_of_posSemidef.{u} {V : Type u} [Fintype X] [Fintype V]
    {τ : Matrix (X × V) (X × V) ℂ} (hτ : τ.PosSemidef) :
    ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V')
      (Q : Matrix V V' ℂ) (τ' : Matrix (X × V') (X × V') ℂ),
      Fintype.card V' ≤ Fintype.card V ∧
      τ'.PosSemidef ∧
      partialTraceLeft τ' = 1 ∧
      (∀ u : EuclideanSpace ℂ V',
        condXOfVecBip τ' u = condXOfVecBip τ (WithLp.toLp 2 (Q *ᵥ u.ofLp))) ∧
      (∀ v : EuclideanSpace ℂ V, 0 < (condXOfVecBip τ v).trace.re →
        ∃ u : EuclideanSpace ℂ V', ‖u‖ = 1 ∧
          inducedDistBip τ v = inducedDistBip τ' u) := by
  classical
  let H : Matrix V V ℂ := partialTraceLeft τ
  have hH_psd : H.PosSemidef := posSemidef_partialTraceLeft hτ
  have hH : H.IsHermitian := hH_psd.isHermitian
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hlam_nn : ∀ i : V, 0 ≤ lam i := fun i => hH_psd.eigenvalues_nonneg i
  let V' : Type u := {i : V // 0 < lam i}
  let Q : Matrix V V' ℂ := fun a j => (((Real.sqrt (lam j.1))⁻¹ : ℝ) : ℂ) * (b j.1).ofLp a
  let τ' : Matrix (X × V') (X × V') ℂ := fun p q =>
    ∑ a : V, ∑ c : V, star (Q a p.2) * τ (p.1, a) (q.1, c) * Q c q.2
  have hcard : Fintype.card V' ≤ Fintype.card V := Fintype.card_subtype_le _
  have hτ'_eq : τ' = ((1 : Matrix X X ℂ) ⊗ₖ Q)ᴴ * τ * ((1 : Matrix X X ℂ) ⊗ₖ Q) := by
    ext ⟨x, j⟩ ⟨x', j'⟩
    simp only [τ', Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x']
    · simp only [ite_true, one_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.sum_eq_single x]
      · simp only [ite_true, one_mul, Finset.sum_mul]
      · intro y _ hy
        simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hτ'_psd : τ'.PosSemidef := by
    rw [hτ'_eq]
    exact hτ.conjTranspose_mul_mul_same _
  have hH_bv : ∀ i : V, H *ᵥ (b i).ofLp = (lam i : ℂ) • (b i).ofLp := fun i => by
    simpa [b, lam, Complex.real_smul] using hH.mulVec_eigenvectorBasis i
  have hpt : partialTraceLeft τ' = 1 := by
    ext j j'
    rw [partialTraceLeft_apply]
    simp only [τ', Matrix.one_apply]
    have hsum : (∑ x : X, ∑ a : V, ∑ c : V, star (Q a j) * τ (x, a) (x, c) * Q c j') =
        ∑ a : V, star (Q a j) * (H *ᵥ (fun c => Q c j')) a := by
      simp only [H, mulVec, dotProduct, partialTraceLeft_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    have hQcol : (fun c => Q c j') = (((Real.sqrt (lam j'.1))⁻¹ : ℝ) : ℂ) • (b j'.1).ofLp := by
      funext c; rfl
    rw [hQcol, mulVec_smul, hH_bv j'.1]
    have hinner : ∑ a : V, star (Q a j) *
        ((((Real.sqrt (lam j'.1))⁻¹ : ℝ) : ℂ) • ((lam j'.1 : ℂ) • (b j'.1).ofLp)) a =
        (((Real.sqrt (lam j.1))⁻¹ * (Real.sqrt (lam j'.1))⁻¹ * lam j'.1 : ℝ) : ℂ) *
          inner ℂ (b j.1) (b j'.1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Q, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
        Pi.star_apply]
      push_cast; ring
    rw [hinner]
    by_cases hjj : j = j'
    · subst hjj
      simp only [ite_true]
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j.1]
      have hpos : 0 < lam j.1 := j.2
      have hval : (Real.sqrt (lam j.1))⁻¹ * (Real.sqrt (lam j.1))⁻¹ * lam j.1 = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      simp [hval]
    · have hne : j.1 ≠ j'.1 := fun h => hjj (Subtype.ext h)
      simp only [hjj, ite_false, b.orthonormal.2 hne, mul_zero]
  have hcond_eq : ∀ u : EuclideanSpace ℂ V',
      condXOfVecBip τ' u = condXOfVecBip τ (WithLp.toLp 2 (Q *ᵥ u.ofLp)) := by
    intro u
    ext x x'
    rw [condXOfVecBip_apply, condXOfVecBip_apply]
    simp only [τ', mulVec, dotProduct]
    have hstar (a : V) : star (∑ j : V', Q a j * u.ofLp j) =
        ∑ j : V', star (u.ofLp j) * star (Q a j) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun j _ => star_mul _ _
    simp_rw [hstar, Finset.mul_sum, Finset.sum_mul]
    let F : V' × V' × V × V → ℂ := fun ⟨j, j', a, c⟩ =>
      star (u.ofLp j) * (star (Q a j) * τ (x, a) (x', c) * Q c j') * u.ofLp j'
    have hL : (∑ j : V', ∑ j' : V', ∑ a : V, ∑ c : V,
        star (u.ofLp j) * (star (Q a j) * τ (x, a) (x', c) * Q c j') * u.ofLp j') =
        ∑ t : V' × V' × V × V, F t := by
      simp only [Fintype.sum_prod_type, F]
    have hR : (∑ a : V, ∑ c : V, ∑ j' : V', ∑ j : V',
        star (u.ofLp j) * star (Q a j) * τ (x, a) (x', c) * (Q c j' * u.ofLp j')) =
        ∑ t : V' × V' × V × V, F t := by
      let e : (V × V × V' × V') ≃ (V' × V' × V × V) :=
        { toFun := fun ⟨a, c, j', j⟩ => ⟨j, j', a, c⟩
          invFun := fun ⟨j, j', a, c⟩ => ⟨a, c, j', j⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
      simp only [Fintype.sum_prod_type, F, e, Equiv.coe_fn_mk]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => by ring
    exact hL.trans hR.symm
  have hsurj : ∀ v : EuclideanSpace ℂ V, 0 < (condXOfVecBip τ v).trace.re →
      ∃ u : EuclideanSpace ℂ V', ‖u‖ = 1 ∧ inducedDistBip τ v = inducedDistBip τ' u := by
    intro v hpos
    let u0 : EuclideanSpace ℂ V' :=
      WithLp.toLp 2 fun j : V' => ((Real.sqrt (lam j.1) : ℝ) : ℂ) * inner ℂ (b j.1) v
    let vrng : EuclideanSpace ℂ V := WithLp.toLp 2 (Q *ᵥ u0.ofLp)
    let vker : EuclideanSpace ℂ V := v - vrng
    have hvrng_eq : vrng = ∑ i : V, if 0 < lam i then inner ℂ (b i) v • b i else 0 := by
      ext a
      simp only [vrng, mulVec, dotProduct, Q, u0, Finset.sum_apply, WithLp.ofLp_sum]
      have hsub : (∑ j : V', (((Real.sqrt (lam j.1))⁻¹ : ℝ) : ℂ) * (b j.1).ofLp a *
          (((Real.sqrt (lam j.1) : ℝ) : ℂ) * inner ℂ (b j.1) v)) =
          ∑ i ∈ Finset.univ.filter (fun i : V => 0 < lam i),
            (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * (b i).ofLp a *
              (((Real.sqrt (lam i) : ℝ) : ℂ) * inner ℂ (b i) v) :=
        Finset.sum_nbij (fun j : V' => j.1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp only [hi, ite_true, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hsq : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
        have hinv : (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hsq
        calc (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * (b i).ofLp a *
              (((Real.sqrt (lam i) : ℝ) : ℂ) * inner ℂ (b i) v)
            = ((((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ)) *
                (inner ℂ (b i) v * (b i).ofLp a) := by ring
          _ = inner ℂ (b i) v * (b i).ofLp a := by rw [hinv, one_mul]
      · simp [hi]
    have hvker_eq : vker = ∑ i : V, if ¬ 0 < lam i then inner ℂ (b i) v • b i else 0 := by
      have hdecomp : v = ∑ i : V, inner ℂ (b i) v • b i := (b.sum_repr' v).symm
      rw [show vker = v - vrng from rfl, hvrng_eq]
      conv_lhs => arg 1; rw [hdecomp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i <;> simp [hi]
    have hH_vker : H *ᵥ vker.ofLp = 0 := by
      have hvker_ofLp : vker.ofLp =
          ∑ i : V, if ¬ 0 < lam i then inner ℂ (b i) v • (b i).ofLp else 0 := by
        funext a
        have h := congrArg (fun w : EuclideanSpace ℂ V => w.ofLp a) hvker_eq
        rw [h]
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < lam i <;> simp [hi]
      rw [hvker_ofLp, mulVec_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi]
      · have hl0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam_nn i)
        simp only [hi, not_false_eq_true, ite_true]
        rw [mulVec_smul, hH_bv i, hl0, Complex.ofReal_zero, zero_smul, smul_zero]
    have hblk_vker : ∀ x : X,
        (τ.submatrix (fun i => (x, i)) (fun i => (x, i))) *ᵥ vker.ofLp = 0 := by
      intro x
      have hsum0 : ∑ y : X,
          (star vker.ofLp ⬝ᵥ
            ((τ.submatrix (fun i => (y, i)) (fun i => (y, i))) *ᵥ vker.ofLp)).re = 0 := by
        have h1 : (∑ y : X,
            star vker.ofLp ⬝ᵥ
              ((τ.submatrix (fun i => (y, i)) (fun i => (y, i))) *ᵥ vker.ofLp)) =
            star vker.ofLp ⬝ᵥ (H *ᵥ vker.ofLp) := by
          simp only [H, dotProduct, mulVec, partialTraceLeft_apply, submatrix_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
        rw [← Complex.re_sum, h1, hH_vker, dotProduct_zero, Complex.zero_re]
      have hre0 : (star vker.ofLp ⬝ᵥ
          ((τ.submatrix (fun i => (x, i)) (fun i => (x, i))) *ᵥ vker.ofLp)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
          (Complex.nonneg_iff.mp ((hτ.submatrix (fun i => (y, i))).dotProduct_mulVec_nonneg
            vker.ofLp)).1).mp hsum0 x (Finset.mem_univ x)
      have him0 : (star vker.ofLp ⬝ᵥ
          ((τ.submatrix (fun i => (x, i)) (fun i => (x, i))) *ᵥ vker.ofLp)).im = 0 :=
        (Complex.nonneg_iff.mp ((hτ.submatrix (fun i => (x, i))).dotProduct_mulVec_nonneg
          vker.ofLp)).2.symm
      exact posSemidef_mulVec_eq_zero_of_quadForm_eq_zero (hτ.submatrix (fun i => (x, i)))
        (Complex.ext hre0 him0)
    have hdiag_eq : ∀ x : X, condXOfVecBip τ v x x = condXOfVecBip τ' u0 x x := by
      intro x
      rw [hcond_eq u0, condXOfVecBip_diag_eq_quadForm, condXOfVecBip_diag_eq_quadForm]
      let A : Matrix V V ℂ := τ.submatrix (fun i => (x, i)) (fun i => (x, i))
      have hA : A.IsHermitian := (hτ.submatrix (fun i => (x, i))).isHermitian
      have hv_split : v.ofLp = vrng.ofLp + vker.ofLp := by
        funext a; simp [vker]
      have hAv : A *ᵥ v.ofLp = A *ᵥ vrng.ofLp := by
        rw [hv_split, mulVec_add, hblk_vker x, add_zero]
      have hker_left : star vker.ofLp ⬝ᵥ (A *ᵥ vrng.ofLp) = 0 := by
        have h1 : star vker.ofLp ⬝ᵥ (A *ᵥ vrng.ofLp) =
            star (star vrng.ofLp ⬝ᵥ (A *ᵥ vker.ofLp)) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : star (A i j) = A j i := by
            simpa only [conjTranspose_apply] using congrFun (congrFun hA.eq j) i
          rw [hij]; ring
        rw [h1, hblk_vker x, dotProduct_zero, star_zero]
      rw [hAv, hv_split, star_add, add_dotProduct, hker_left, add_zero]
    have htr_u0 : (condXOfVecBip τ' u0).trace.re = (condXOfVecBip τ v).trace.re := by
      simp only [Matrix.trace, diag_apply, Complex.re_sum, hdiag_eq]
    have hu0_ne : u0 ≠ 0 := by
      intro hu0
      have h0 : (condXOfVecBip τ' u0).trace.re = 0 := by
        rw [hu0, trace_condXOfVecBip_eq_quadForm, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
          Complex.zero_re]
      linarith
    have hu0_pos : 0 < ‖u0‖ := norm_pos_iff.mpr hu0_ne
    let u : EuclideanSpace ℂ V' := ((‖u0‖⁻¹ : ℝ) : ℂ) • u0
    refine ⟨u, ?_, ?_⟩
    · simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hu0_pos)]
      exact inv_mul_cancel₀ hu0_pos.ne'
    · have hdist_u0 : inducedDistBip τ v = inducedDistBip τ' u0 := by
        funext x
        simp only [inducedDistBip_apply, hdiag_eq x, htr_u0]
      rw [hdist_u0]
      have hc : (((‖u0‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hu0_pos.ne'
      exact (inducedDistBip_smul τ' u0 hc).symm
  exact ⟨V', inferInstance, inferInstance, Q, τ', hcard, hτ'_psd, hpt, hcond_eq, hsurj⟩

/-- Shared anti-concentration double-counting engine (used for both Lemma 4.10 `lemma_g_a` and
Lemma 5.2 `lemma_badness`): on a whitened bipartite PSD system `τ'` (`Tr_X[τ'] = I_{V'}`),
if every unit `u ∈ ℂ^{V'}` satisfies the `L₂` extractor hypothesis, and every `a ∈ S` has a unit
vector `u` with `|⟨M a, P^{τ'}_{X|u}⟩| ≥ θ`, then `(1 - δ) |S| ≤ 2^{-k'} |A|`. -/
theorem card_bad_rows_of_whitened_hermitian {A V' : Type*} [Fintype X] [Fintype A]
    [Fintype V'] [DecidableEq V'] [Nonempty V']
    {M : A → X → ℝ} {k' ℓ' r' θ δ : ℝ}
    (hM : IsL2Extractor M k' ℓ' r')
    {τ' : Matrix (X × V') (X × V') ℂ} (hτ' : τ'.PosSemidef) (hpt : partialTraceLeft τ' = 1)
    (hl2 : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      vecL2Norm (inducedDistBip τ' u) ≤
        (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
    (S : Finset A) (hθ : 0 < θ) (hθ_ge : (2 : ℝ) ^ (-r') ≤ θ)
    (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1)
    (hδ : Fintype.card V' = 1 ∨
      4 * Real.sqrt ((Fintype.card V' : ℝ) * ((2 : ℝ) ^ (-r') / θ)) +
        Real.exp (-(Fintype.card V' : ℝ)) ≤ δ)
    (hS : ∀ a ∈ S, ∃ u : EuclideanSpace ℂ V', ‖u‖ = 1 ∧
      θ ≤ |realInner (M a) (inducedDistBip τ' u)|) :
    (1 - δ) * (S.card : ℝ) ≤ (2 : ℝ) ^ (-k') * (Fintype.card A : ℝ) := by
  classical
  by_cases hS_empty : S = ∅
  · subst hS_empty
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  -- For each `a ∈ A`, define the Hermitian operator `σ_a = Tr_X[(Diag M_a ⊗ I) τ']`.
  let σ : A → Matrix V' V' ℂ := fun a i j => ∑ x : X, (M a x : ℂ) * τ' (x, i) (x, j)
  have hσ_herm : ∀ a : A, (σ a).IsHermitian := by
    intro a
    apply Matrix.ext
    intro i j
    rw [conjTranspose_apply]
    simp only [σ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hH := congrFun (congrFun hτ'.isHermitian.eq (x, i)) (x, j)
    simp only [conjTranspose_apply, Complex.star_def] at hH
    rw [hH]
  have htr_one : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 → (condXOfVecBip τ' u).trace.re = 1 := by
    intro u hu
    rw [trace_condXOfVecBip_eq_quadForm, hpt, one_mulVec]
    have hnorm : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have hsq : ∑ i : V', ‖u.ofLp i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
      have hterm (i : V') : star (u.ofLp i) * u.ofLp i = ((‖u.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [dotProduct, Pi.star_apply, hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    rw [hnorm, Complex.one_re]
  have hquad_eq : ∀ (a : A) (u : EuclideanSpace ℂ V'), ‖u‖ = 1 →
      inner ℂ u ((σ a).toEuclideanLin u) = ((realInner (M a) (inducedDistBip τ' u) : ℝ) : ℂ) := by
    intro a u hu
    have htr1 := htr_one u hu
    have hdiag_im : ∀ x : X, (condXOfVecBip τ' u x x).im = 0 := by
      intro x
      rw [condXOfVecBip_diag_eq_quadForm]
      exact (Complex.nonneg_iff.mp ((hτ'.submatrix (fun i => (x, i))).dotProduct_mulVec_nonneg
        u.ofLp)).2.symm
    have hreal_diag : ∀ x : X, condXOfVecBip τ' u x x = ((inducedDistBip τ' u x : ℝ) : ℂ) := by
      intro x
      apply Complex.ext
      · simp [inducedDistBip_apply, htr1]
      · simp [hdiag_im x]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, realInner_eq_sum]
    change ∑ i : V', ((σ a *ᵥ u.ofLp) i) * star (u.ofLp i) = _
    simp only [mulVec, dotProduct, σ, Complex.ofReal_sum, Complex.ofReal_mul]
    calc ∑ i : V', (∑ j : V', (∑ x : X, (M a x : ℂ) * τ' (x, i) (x, j)) * u.ofLp j) *
            star (u.ofLp i)
        = ∑ x : X, (M a x : ℂ) * condXOfVecBip τ' u x x := by
          simp_rw [condXOfVecBip_apply, Finset.sum_mul, Finset.mul_sum]
          let F : X × V' × V' → ℂ := fun ⟨x, i, j⟩ =>
            (M a x : ℂ) * (star (u.ofLp i) * τ' (x, i) (x, j) * u.ofLp j)
          have hL : (∑ i : V', ∑ j : V', ∑ x : X,
              (M a x : ℂ) * τ' (x, i) (x, j) * u.ofLp j * star (u.ofLp i)) =
              ∑ t : X × V' × V', F t := by
            let e : (V' × V' × X) ≃ (X × V' × V') :=
              { toFun := fun ⟨i, j, x⟩ => ⟨x, i, j⟩
                invFun := fun ⟨x, i, j⟩ => ⟨i, j, x⟩
                left_inv := fun ⟨_, _, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
            rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
            simp only [Fintype.sum_prod_type, F, e, Equiv.coe_fn_mk]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun x _ => by ring
          have hR : (∑ x : X, ∑ i : V', ∑ j : V',
              (M a x : ℂ) * (star (u.ofLp i) * τ' (x, i) (x, j) * u.ofLp j)) =
              ∑ t : X × V' × V', F t := by
            simp only [Fintype.sum_prod_type, F]
          exact hL.trans hR.symm
      _ = ∑ x : X, (M a x : ℂ) * ((inducedDistBip τ' u x : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun x _ => by rw [hreal_diag x]
  -- Define measurable good-detection event `E a` on the unit sphere.
  let E : A → Set (EuclideanSpace ℂ V') := fun a =>
    {u | ‖u‖ = 1 ∧ (2 : ℝ) ^ (-r') ≤ ‖inner ℂ u ((σ a).toEuclideanLin u)‖}
  have hE_meas : ∀ a : A, MeasurableSet (E a) := by
    intro a
    have h1 : MeasurableSet {u : EuclideanSpace ℂ V' | ‖u‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    have h2 : MeasurableSet {u : EuclideanSpace ℂ V' |
        (2 : ℝ) ^ (-r') ≤ ‖inner ℂ u ((σ a).toEuclideanLin u)‖} := by
      have hcont : Continuous fun u : EuclideanSpace ℂ V' =>
          ‖inner ℂ u ((σ a).toEuclideanLin u)‖ :=
        (continuous_id.inner
          (LinearMap.toContinuousLinearMap (σ a).toEuclideanLin).continuous).norm
      exact measurableSet_le measurable_const hcont.measurable
    exact h1.inter h2
  -- Show `(complexSphereMeasure V').real (E a) ≥ 1 - δ` for every `a ∈ S`.
  have hE_prob : ∀ a ∈ S, 1 - δ ≤ (complexSphereMeasure V').real (E a) := by
    intro a ha
    obtain ⟨u0, hu0, hinner0⟩ := hS a ha
    have hspec : θ ≤ spectralNorm (σ a) := by
      have hq := abs_quadForm_le_spectralNorm_of_unit (σ a) hu0
      rw [hquad_eq a u0 hu0, Complex.norm_real, Real.norm_eq_abs] at hq
      exact hinner0.trans hq
    have hσ_ne : σ a ≠ 0 := by
      intro h0
      rw [h0, spectralNorm_zero] at hspec
      linarith
    rcases hδ with hcard1 | hδ_bound
    · -- Dimension 1: every unit vector achieves the same quadratic-form norm `‖σ a i0 i0‖`.
      have hsub : Subsingleton V' := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have i0 : V' := Classical.arbitrary V'
      have huniv : (Finset.univ : Finset V') = {i0} := by
        ext j; simp [Subsingleton.elim j i0]
      have hquad_1d : ∀ w : EuclideanSpace ℂ V', ‖w‖ = 1 →
          ‖inner ℂ w ((σ a).toEuclideanLin w)‖ = ‖σ a i0 i0‖ := by
        intro w hw
        have hw_i0 : ‖w.ofLp i0‖ ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq w
          rw [hw, one_pow, huniv, Finset.sum_singleton] at this
          exact this.symm
        have h1 : inner ℂ w ((σ a).toEuclideanLin w) = σ a i0 i0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          change ∑ i : V', ((σ a *ᵥ w.ofLp) i) * star (w.ofLp i) = _
          rw [huniv, Finset.sum_singleton]
          simp only [mulVec, dotProduct, huniv, Finset.sum_singleton]
          have hcc : w.ofLp i0 * star (w.ofLp i0) = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_i0,
              Complex.ofReal_one]
          rw [mul_assoc, hcc, mul_one]
        rw [h1]
      have hunit_sub : {u : EuclideanSpace ℂ V' | ‖u‖ = 1} ⊆ E a := by
        intro u hu
        rw [Set.mem_ofPred_eq] at hu
        refine ⟨hu, ?_⟩
        rw [hquad_1d u hu, ← hquad_1d u0 hu0, hquad_eq a u0 hu0, Complex.norm_real,
          Real.norm_eq_abs]
        exact hθ_ge.trans hinner0
      have hprob1 : (complexSphereMeasure V').real (E a) = 1 := by
        have hge : 1 ≤ (complexSphereMeasure V').real (E a) := by
          have h1 : (complexSphereMeasure V').real {u | ‖u‖ = 1} = 1 := by
            rw [Measure.real, complexSphereMeasure_unit_sphere, ENNReal.toReal_one]
          rw [← h1]
          exact measureReal_mono hunit_sub
        have hle : (complexSphereMeasure V').real (E a) ≤ 1 := by
          rw [Measure.real]
          calc ((complexSphereMeasure V') (E a)).toReal
              ≤ ((complexSphereMeasure V') Set.univ).toReal :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
            _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
        exact le_antisymm hle hge
      rw [hprob1]
      linarith
    · -- General dimension: apply `lemma_anticc_explicit`.
      let ε : ℝ := (Fintype.card V' : ℝ) * ((2 : ℝ) ^ (-r') / θ)
      have hε : 0 < ε := by
        have hc : (0 : ℝ) < Fintype.card V' := Nat.cast_pos.mpr Fintype.card_pos
        positivity
      have hanticc := lemma_anticc_explicit (hσ_herm a) hσ_ne hε
      let Bad : Set (EuclideanSpace ℂ V') :=
        {u | ‖inner ℂ u ((σ a).toEuclideanLin u)‖ ≤ ε * spectralNorm (σ a) / Fintype.card V'}
      have hsub_compl : (E a)ᶜ ⊆ ({u | ‖u‖ = 1})ᶜ ∪ Bad := by
        intro u hu
        by_cases hnorm : ‖u‖ = 1
        · right
          have hlt : ‖inner ℂ u ((σ a).toEuclideanLin u)‖ < (2 : ℝ) ^ (-r') := by
            by_contra hge
            push Not at hge
            exact hu ⟨hnorm, hge⟩
          have hbound : (2 : ℝ) ^ (-r') ≤ ε * spectralNorm (σ a) / Fintype.card V' := by
            have hc : (Fintype.card V' : ℝ) ≠ 0 :=
              (Nat.cast_pos.mpr Fintype.card_pos).ne'
            have h1 : ε * spectralNorm (σ a) / Fintype.card V' =
                (2 : ℝ) ^ (-r') * (spectralNorm (σ a) / θ) := by
              dsimp only [ε]; field_simp [hc, hθ.ne']
            rw [h1]
            have hratio : 1 ≤ spectralNorm (σ a) / θ := (one_le_div hθ).mpr hspec
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-r')]
          exact hlt.le.trans hbound
        · exact Or.inl hnorm
      have hcompl_zero : (complexSphereMeasure V').real ({u | ‖u‖ = 1})ᶜ = 0 := by
        have hm : MeasurableSet ({u : EuclideanSpace ℂ V' | ‖u‖ = 1}) :=
          (isClosed_eq continuous_norm continuous_const).measurableSet
        rw [Measure.real, measure_compl hm (measure_ne_top _ _), measure_univ,
          complexSphereMeasure_unit_sphere, tsub_self, ENNReal.toReal_zero]
      have hcompl_le : (complexSphereMeasure V').real (E a)ᶜ ≤ δ := by
        calc (complexSphereMeasure V').real (E a)ᶜ
            ≤ (complexSphereMeasure V').real (({u | ‖u‖ = 1})ᶜ ∪ Bad) :=
              measureReal_mono hsub_compl
          _ ≤ (complexSphereMeasure V').real ({u | ‖u‖ = 1})ᶜ +
              (complexSphereMeasure V').real Bad := measureReal_union_le _ _
          _ = (complexSphereMeasure V').real Bad := by rw [hcompl_zero, zero_add]
          _ ≤ 4 * Real.sqrt ε + Real.exp (-(Fintype.card V' : ℝ)) := hanticc
          _ ≤ δ := hδ_bound
      have hsum1 : (complexSphereMeasure V').real (E a) +
          (complexSphereMeasure V').real (E a)ᶜ = 1 := by
        rw [Measure.real, Measure.real,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl (hE_meas a), measure_univ, ENNReal.toReal_one]
      linarith
  -- Double counting: integrate `f u = ∑ a ∈ S, 1_{E a}(u)` over `complexSphereMeasure V'`.
  let f : EuclideanSpace ℂ V' → ℝ := fun u =>
    ∑ a ∈ S, (E a).indicator (fun _ => (1 : ℝ)) u
  have hint_ind : ∀ a : A, Integrable ((E a).indicator (fun _ => (1 : ℝ)))
      (complexSphereMeasure V') := fun a =>
    (integrable_const (1 : ℝ)).indicator (hE_meas a)
  have hint_f : Integrable f (complexSphereMeasure V') :=
    integrable_finsetSum S fun a _ => hint_ind a
  have havg : (1 - δ) * (S.card : ℝ) ≤ ∫ u, f u ∂complexSphereMeasure V' := by
    have hsum_int : ∫ u, f u ∂complexSphereMeasure V' =
        ∑ a ∈ S, (complexSphereMeasure V').real (E a) := by
      dsimp only [f]
      rw [integral_finsetSum S fun a _ => hint_ind a]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_indicator_const _ (hE_meas a), smul_eq_mul, mul_one]
    rw [hsum_int]
    calc (1 - δ) * (S.card : ℝ)
        = ∑ _a ∈ S, (1 - δ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S, (complexSphereMeasure V').real (E a) :=
          Finset.sum_le_sum fun a ha => hE_prob a ha
  -- Since `f u` takes only integer values `0, 1, ..., |S|`, some `u` achieves `f u ≥ (1-δ)|S|`.
  have hex_u : ∃ u : EuclideanSpace ℂ V', (1 - δ) * (S.card : ℝ) ≤ f u := by
    by_contra hall
    push Not at hall
    let c : ℝ := (1 - δ) * (S.card : ℝ)
    have hc_pos : 0 < c := mul_pos (sub_pos.mpr hδ_lt) (Nat.cast_pos.mpr hS_ne.card_pos)
    let K : Finset (Fin (S.card + 1)) := Finset.univ.filter fun k => (k.1 : ℝ) < c
    have hK_ne : K.Nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [K, hc_pos]⟩
    let M : ℝ := K.sup' hK_ne (fun k => (k.1 : ℝ))
    have hM_lt : M < c :=
      (Finset.sup'_lt_iff hK_ne).mpr fun k hk => (Finset.mem_filter.mp hk).2
    have hf_le_M : ∀ u : EuclideanSpace ℂ V', f u ≤ M := by
      intro u
      let nu : ℕ := (S.filter fun a => u ∈ E a).card
      have hfu_eq_nu : f u = (nu : ℝ) := by
        dsimp only [f, nu]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : u ∈ E a <;> simp [h]
      have hnu_lt : nu < S.card + 1 :=
        Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
      have hmem : (⟨nu, hnu_lt⟩ : Fin (S.card + 1)) ∈ K := by
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hfu_eq_nu]
        exact hall u
      rw [hfu_eq_nu]
      exact Finset.le_sup' (fun k : Fin (S.card + 1) => (k.1 : ℝ)) hmem
    have hint_le : ∫ u, f u ∂complexSphereMeasure V' ≤ M := by
      calc ∫ u, f u ∂complexSphereMeasure V'
          ≤ ∫ _u, M ∂complexSphereMeasure V' :=
            integral_mono hint_f (integrable_const M) hf_le_M
        _ = M := by rw [integral_const, probReal_univ, one_smul]
    linarith
  obtain ⟨u, hu_ge⟩ := hex_u
  have hpos_fu : 0 < f u :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ_lt) (Nat.cast_pos.mpr hS_ne.card_pos)) hu_ge
  have hu_norm : ‖u‖ = 1 := by
    by_contra hne
    have hf0 : f u = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      exact Set.indicator_of_notMem (fun (h : u ∈ E a) => hne h.1) _
    linarith
  have hfu_eq : f u =
      ((S.filter fun a => (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)|).card : ℝ) := by
    dsimp only [f]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : u ∈ E a ↔ (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)| := by
      simp only [E, Set.mem_ofPred_eq, hu_norm, true_and, hquad_eq a u hu_norm, Complex.norm_real,
        Real.norm_eq_abs]
    by_cases h : u ∈ E a
    · simp [Set.indicator_of_mem h, heq.mp h]
    · simp [Set.indicator_of_notMem h, mt heq.mpr h]
  have hcard_le :
      ((S.filter fun a => (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)|).card : ℝ) ≤
        (2 : ℝ) ^ (-k') * (Fintype.card A : ℝ) := by
    have hsub : (S.filter fun a => (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)|) ⊆
        Finset.univ.filter fun a => (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)| :=
      fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.2
    have h1 : ((S.filter fun a =>
          (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)|).card : ℝ) ≤
        ((Finset.univ.filter fun a =>
          (2 : ℝ) ^ (-r') ≤ |realInner (M a) (inducedDistBip τ' u)|).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hdist : IsDistribution (inducedDistBip τ' u) :=
      isDistribution_inducedDistBip hτ' (by linarith [htr_one u hu_norm])
    exact h1.trans (hM.bad_card_le (inducedDistBip τ' u) hdist (hl2 u hu_norm))
  linarith

end Helpers

end Papers.arxiv_2303_00209

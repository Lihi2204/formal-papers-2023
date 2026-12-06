module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404v1, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.NominalFiniteHorizon

/-!
# Lossless Finite-Horizon SDP Relaxation (`arXiv:2310.11404v1`)

Formalization of Theorem 2.4 (`thm:losslessCase`) and Appendix A of `arXiv:2310.11404v1`
(*Synthesis of constrained robust feedback policies and model predictive control*): in the
uncertainty-free finite-horizon setting, the open-loop problem Eq. (3) admits a strictly
feasible input sequence if and only if the convexified SDP Eq. (8) is strictly
feasible.

## Main declarations

- `Papers.arxiv_2310_11404.IsRelaxedNominalStrictlyFeasible`: strict feasibility of the
  convexified SDP Eq. (8).
- `Papers.arxiv_2310_11404.exists_strictly_feasible_from_c_seq`: rank-one plus backward-Riccati
  convex-combination construction lifting a valid scalar cost-to-go sequence `(c_k)` to a
  strictly feasible SDP tuple `(\widetilde{P}_k, \widetilde{K}_k, \tilde{\nu}, Z)`.
- `Papers.arxiv_2310_11404.thm_lossless_case`: Theorem 2.4 (`thm:losslessCase`, Appendix A),
  proving that Eq. (3) is strictly feasible if and only if Eq. (8) is
  strictly feasible.

## Source correspondence

- Theorem 2.4 (`thm:losslessCase`, `main.tex:416-422`) and Appendix A (`main.tex:929-1171`).

## Formalization notes

- In Appendix A (`main.tex:1131`), `\tilde{\nu}^{-1} = (1 - \varepsilon)^{-1} c_N` with
  `\varepsilon = 1 - \max_{k,i} v_{ki}ᵀ v_{ki}` divides by zero when all `v_{ki} = 0`; we choose a
  strict slack `\varepsilon ∈ (0, 1)` with `v_{ki} ⬝ᵥ v_{ki} ≤ 1 - \varepsilon` and set
  `\tilde{\nu}^{-1} = c_0 + 1`.
- In Appendix A (`main.tex:1164`), `\widetilde{K}_k(\alpha)\alpha` is a misprint for
  `\widetilde{K}_k(\alpha)`.
-/

public section

namespace Papers.arxiv_2310_11404

open Matrix
open scoped MatrixOrder

section StrictSchurHelpers

/-- If `D.PosDef` and `(A - Bᵀ * D⁻¹ * B).PosDef`, then `fromBlocks D B Bᵀ A` is `PosDef`. -/
private lemma posDef_fromBlocks_of_schur₁₁ {a b : Type*} [Fintype a] [DecidableEq a] [Finite b]
    {D : Matrix a a ℝ} {B : Matrix a b ℝ}
    {A : Matrix b b ℝ} (hD : D.PosDef) (hS : (A - Bᵀ * D⁻¹ * B).PosDef) :
    (fromBlocks D B Bᵀ A).PosDef := by
  have : Fintype b := Fintype.ofFinite b
  have hDsymm : Dᵀ = D := by simpa using hD.1.eq
  have hSsymm : (A - Bᵀ * D⁻¹ * B)ᵀ = A - Bᵀ * D⁻¹ * B := by simpa using hS.1.eq
  have hDinv_symm : D⁻¹ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hDsymm]
  have hAsymm : Aᵀ = A := by
    have h1 : (A - Bᵀ * D⁻¹ * B)ᵀ + (Bᵀ * D⁻¹ * B)ᵀ = Aᵀ := by
      rw [← Matrix.transpose_add, sub_add_cancel]
    have h2 : (Bᵀ * D⁻¹ * B)ᵀ = Bᵀ * D⁻¹ * B := by
      simp [Matrix.transpose_mul, hDinv_symm, Matrix.mul_assoc]
    rw [← h1, hSsymm, h2, sub_add_cancel]
  have hsymm : (fromBlocks D B Bᵀ A).IsSymm := by
    simp [IsSymm, Matrix.fromBlocks_transpose, hDsymm, hAsymm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa using hsymm, fun v hv0 ↦ ?_⟩
  let v1 : a → ℝ := fun i ↦ v (Sum.inl i)
  let v2 : b → ℝ := fun j ↦ v (Sum.inr j)
  let u : a → ℝ := v1 + (D⁻¹ * B) *ᵥ v2
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hdecomp : star v ⬝ᵥ (fromBlocks D B Bᵀ A *ᵥ v) =
      star u ⬝ᵥ (D *ᵥ u) + star v2 ⬝ᵥ ((A - Bᵀ * D⁻¹ * B) *ᵥ v2) := by
    have h1 : star u ⬝ᵥ (D *ᵥ u) =
        v1 ⬝ᵥ (D *ᵥ v1) + 2 * (v1 ⬝ᵥ (B *ᵥ v2)) + v2 ⬝ᵥ ((Bᵀ * D⁻¹ * B) *ᵥ v2) := by
      have hDu : D *ᵥ u = D *ᵥ v1 + B *ᵥ v2 := by
        simp only [u, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDDinv,
          Matrix.one_mul]
      let w2 : a → ℝ := (D⁻¹ * B) *ᵥ v2
      have hcross : w2 ⬝ᵥ (D *ᵥ v1) = v1 ⬝ᵥ (B *ᵥ v2) := by
        calc
          w2 ⬝ᵥ (D *ᵥ v1)
              = (D *ᵥ v1) ⬝ᵥ w2 := dotProduct_comm _ _
          _ = v1 ⬝ᵥ (Dᵀ *ᵥ w2) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = v1 ⬝ᵥ ((D * D⁻¹ * B) *ᵥ v2) := by
              dsimp [w2]
              rw [hDsymm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = v1 ⬝ᵥ (B *ᵥ v2) := by rw [hDDinv, Matrix.one_mul]
      have hquad2 : w2 ⬝ᵥ (B *ᵥ v2) = v2 ⬝ᵥ ((Bᵀ * D⁻¹ * B) *ᵥ v2) := by
        calc
          w2 ⬝ᵥ (B *ᵥ v2)
              = (B *ᵥ v2) ⬝ᵥ w2 := dotProduct_comm _ _
          _ = v2 ⬝ᵥ (Bᵀ *ᵥ w2) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = v2 ⬝ᵥ ((Bᵀ * D⁻¹ * B) *ᵥ v2) := by
              dsimp [w2]
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      simp only [star_trivial, u, hDu, add_dotProduct, dotProduct_add]
      dsimp [w2] at hcross hquad2
      linarith
    have hsplit : star v ⬝ᵥ (fromBlocks D B Bᵀ A *ᵥ v) =
        v1 ⬝ᵥ (D *ᵥ v1) + 2 * (v1 ⬝ᵥ (B *ᵥ v2)) + v2 ⬝ᵥ (A *ᵥ v2) := by
      have hcross' : v2 ⬝ᵥ (Bᵀ *ᵥ v1) = v1 ⬝ᵥ (B *ᵥ v2) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
      have h1' : ∑ i, v1 i * (∑ j, D i j * v1 j + ∑ j, B i j * v2 j) =
          v1 ⬝ᵥ (D *ᵥ v1) + v1 ⬝ᵥ (B *ᵥ v2) := by
        simp only [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib]
      have h2' : ∑ i, v2 i * (∑ j, B j i * v1 j + ∑ j, A i j * v2 j) =
          v2 ⬝ᵥ (Bᵀ *ᵥ v1) + v2 ⬝ᵥ (A *ᵥ v2) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_add,
          Finset.sum_add_distrib]
      dsimp [v1, v2, dotProduct, Matrix.mulVec] at h1' h2' hcross' ⊢
      linarith
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1 hsplit ⊢
    linarith
  rw [hdecomp]
  have hu_nonneg : 0 ≤ star u ⬝ᵥ (D *ᵥ u) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD.posSemidef).2 u
  have hv2_nonneg : 0 ≤ star v2 ⬝ᵥ ((A - Bᵀ * D⁻¹ * B) *ᵥ v2) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.posSemidef).2 v2
  by_cases hv2 : v2 = 0
  · have hu_ne : u ≠ 0 := by
      intro hu0
      apply hv0
      ext (i | j)
      · have hi := congrFun hu0 i
        simpa [u, hv2] using hi
      · exact congrFun hv2 j
    have hu_pos : 0 < star u ⬝ᵥ (D *ᵥ u) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hu_ne
    linarith
  · have hv2_pos : 0 < star v2 ⬝ᵥ ((A - Bᵀ * D⁻¹ * B) *ᵥ v2) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hv2
    linarith

/-- If `R.PosDef` and `(A - B * R⁻¹ * Bᵀ).PosDef`, then `fromBlocks A B Bᵀ R` is `PosDef`. -/
private lemma posDef_fromBlocks_of_schur₂₂ {a b : Type*} [Finite a] [Fintype b] [DecidableEq b]
    {A : Matrix a a ℝ} {B : Matrix a b ℝ}
    {R : Matrix b b ℝ} (hR : R.PosDef) (hS : (A - B * R⁻¹ * Bᵀ).PosDef) :
    (fromBlocks A B Bᵀ R).PosDef := by
  have : Fintype a := Fintype.ofFinite a
  let e : b ⊕ a ≃ a ⊕ b := Equiv.sumComm b a
  have hS' : (A - Bᵀᵀ * R⁻¹ * Bᵀ).PosDef := by
    simpa [Matrix.transpose_transpose] using hS
  have hsub : (fromBlocks R Bᵀ B A).PosDef := by
    simpa [Matrix.transpose_transpose] using posDef_fromBlocks_of_schur₁₁ hR hS'
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv0 ↦ ?_⟩
  · have hRs : Rᵀ = R := by simpa using hR.1.eq
    have hSs : (A - B * R⁻¹ * Bᵀ)ᵀ = A - B * R⁻¹ * Bᵀ := by simpa using hS.1.eq
    have hRinv_symm : R⁻¹ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRs]
    have hAs : Aᵀ = A := by
      have h1 : (A - B * R⁻¹ * Bᵀ)ᵀ + (B * R⁻¹ * Bᵀ)ᵀ = Aᵀ := by
        rw [← Matrix.transpose_add, sub_add_cancel]
      have h2 : (B * R⁻¹ * Bᵀ)ᵀ = B * R⁻¹ * Bᵀ := by
        simp [Matrix.transpose_mul, hRinv_symm, Matrix.mul_assoc]
      rw [← h1, hSs, h2, sub_add_cancel]
    have hsym : (fromBlocks A B Bᵀ R).IsSymm := by
      simp [IsSymm, Matrix.fromBlocks_transpose, hRs, hAs]
    simpa using hsym
  · let w : b ⊕ a → ℝ := fun k ↦ v (e k)
    have hw0 : w ≠ 0 := by
      intro hw0
      apply hv0
      ext k
      have hk := congrFun hw0 (e.symm k)
      simpa [w] using hk
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsub).2 hw0
    have hval : star v ⬝ᵥ (fromBlocks A B Bᵀ R *ᵥ v) =
        star w ⬝ᵥ (fromBlocks R Bᵀ B A *ᵥ w) := by
      simp [w, e, Equiv.sumComm_apply, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, add_comm]
    rw [hval]
    exact hpos

end StrictSchurHelpers

/-! ### 1. Appendix A: Lossless Finite-Horizon Relaxation (Theorem 2.4) -/

section AppendixA

variable {n m p r s : ℕ}

/-- Strict feasibility of the convexified finite-horizon SDP Eq. (8). -/
@[expose] def IsRelaxedNominalStrictlyFeasible
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) : Prop :=
  ∃ (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (ν_tilde : ℝ)
    (Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
    0 < ν_tilde ∧
    (∀ k ≤ N, (P_tilde k).PosDef) ∧
    (∀ k < N, (linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k)).PosDef) ∧
    (linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde).PosDef ∧
    Z.trace < ν_tilde ∧
    (Pf⁻¹ - P_tilde N).PosDef ∧
    (∀ k < N, ∀ i : Fin s,
      (linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i).PosDef)

private lemma dotProduct_smul_vecMulVec_mulVec {ι : Type*} [Fintype ι]
    (c : ℝ) (z r : ι → ℝ) :
    r ⬝ᵥ ((c • vecMulVec z z) *ᵥ r) = c * (z ⬝ᵥ r) ^ 2 := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sq]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma smul_vecMulVec_mulVec {ι κ : Type*} [Fintype κ]
    (c : ℝ) (u : ι → ℝ) (z r : κ → ℝ) :
    (c • vecMulVec u z) *ᵥ r = (c * (z ⬝ᵥ r)) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rankOne_linearCost_posSemidef (step : NominalStepData n m p r s)
    (z z_next : Unit ⊕ Fin n → ℝ) (y : Fin p → ℝ) (u : Fin m → ℝ)
    (hstep_z : fromRows
        (fromCols (fromCols (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit (Fin n) ℝ))
          (0 : Matrix Unit (Fin m) ℝ))
        (fromCols (fromCols (Matrix.replicateCol Unit step.f) step.A) step.B1) *ᵥ
        Sum.elim z u = z_next)
    (hstep_y : fromCols (fromCols (Matrix.replicateCol Unit step.g1) step.C1) step.D11 *ᵥ
        Sum.elim z u = y)
    {c c_next : ℝ} (hc : 0 < c) (hc_next : 0 < c_next)
    (hdiss : c_next + y ⬝ᵥ y ≤ c) :
    (linearCostMatrix step (c⁻¹ • vecMulVec z z) (c_next⁻¹ • vecMulVec z_next z_next)
      (c⁻¹ • vecMulVec u z)).PosSemidef := by
  have hsym : (linearCostMatrix step (c⁻¹ • vecMulVec z z)
      (c_next⁻¹ • vecMulVec z_next z_next) (c⁻¹ • vecMulVec u z)).IsSymm := by
    ext ((a1 | a2) | a3) ((b1 | b2) | b3) <;>
      simp [linearCostMatrix_def, linearCostOffDiag_def, Matrix.vecMulVec_apply, Matrix.one_apply,
        mul_comm, eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using hsym, fun w ↦ ?_⟩
  let r1 : Unit ⊕ Fin n → ℝ := fun i ↦ w (Sum.inl (Sum.inl i))
  let r2 : Fin p → ℝ := fun j ↦ w (Sum.inl (Sum.inr j))
  let r3 : Unit ⊕ Fin n → ℝ := fun i ↦ w (Sum.inr i)
  let h1 : ℝ := z_next ⬝ᵥ r1
  let h2 : ℝ := z ⬝ᵥ r3
  have hz_row : (c⁻¹ • vecMulVec z z).submatrix Sum.inl id *ᵥ r3 =
      (c⁻¹ * h2) • (fun u0 : Unit ↦ z (Sum.inl u0)) := by
    have hsub : (c⁻¹ • vecMulVec z z).submatrix Sum.inl id =
        c⁻¹ • vecMulVec (fun u0 : Unit ↦ z (Sum.inl u0)) z := by
      ext u0 j; simp [Matrix.vecMulVec_apply]
    rw [hsub]
    exact smul_vecMulVec_mulVec c⁻¹ _ z r3
  have htilde_x : tildeClStateMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) *ᵥ r3 =
      (c⁻¹ * h2) • (fun i : Fin n ↦ z_next (Sum.inr i)) := by
    have hrow : fromRows (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) *ᵥ r3 =
        (c⁻¹ * h2) • Sum.elim z u := by
      have hfr : fromRows (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) =
          c⁻¹ • vecMulVec (Sum.elim z u) z := by
        ext (a | b) j <;> simp [Matrix.vecMulVec_apply]
      rw [hfr]
      exact smul_vecMulVec_mulVec c⁻¹ _ z r3
    rw [tildeClStateMat_def, ← Matrix.mulVec_mulVec, hrow, Matrix.mulVec_smul]
    ext i
    have hi := congrFun hstep_z (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, mul_eq_mul_left_iff] at hi ⊢
    exact Or.inl hi
  have htilde_y : tildeClPerfMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) *ᵥ r3 =
      (c⁻¹ * h2) • y := by
    have hrow : fromRows (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) *ᵥ r3 =
        (c⁻¹ * h2) • Sum.elim z u := by
      have hfr : fromRows (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) =
          c⁻¹ • vecMulVec (Sum.elim z u) z := by
        ext (a | b) j <;> simp [Matrix.vecMulVec_apply]
      rw [hfr]
      exact smul_vecMulVec_mulVec c⁻¹ _ z r3
    rw [tildeClPerfMat_def, ← Matrix.mulVec_mulVec, hrow, Matrix.mulVec_smul, hstep_y]
  have hquad_eq : star w ⬝ᵥ (linearCostMatrix step (c⁻¹ • vecMulVec z z)
      (c_next⁻¹ • vecMulVec z_next z_next) (c⁻¹ • vecMulVec u z) *ᵥ w) =
      c_next⁻¹ * h1 ^ 2 + 2 * c⁻¹ * h1 * h2 + r2 ⬝ᵥ r2 +
        2 * c⁻¹ * (r2 ⬝ᵥ y) * h2 + c⁻¹ * h2 ^ 2 := by
    have h1_part : r1 ⬝ᵥ ((c_next⁻¹ • vecMulVec z_next z_next) *ᵥ r1) = c_next⁻¹ * h1 ^ 2 :=
      dotProduct_smul_vecMulVec_mulVec c_next⁻¹ z_next r1
    have h3_part : r3 ⬝ᵥ ((c⁻¹ • vecMulVec z z) *ᵥ r3) = c⁻¹ * h2 ^ 2 :=
      dotProduct_smul_vecMulVec_mulVec c⁻¹ z r3
    have h13_part : r1 ⬝ᵥ (fromRows ((c⁻¹ • vecMulVec z z).submatrix Sum.inl id)
        (tildeClStateMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z)) *ᵥ r3) =
        c⁻¹ * h1 * h2 := by
      have hvec : fromRows ((c⁻¹ • vecMulVec z z).submatrix Sum.inl id)
          (tildeClStateMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z)) *ᵥ r3 =
          (c⁻¹ * h2) • z_next := by
        ext (u0 | i)
        · have hu := congrFun hz_row u0
          have hz0 : z_next (Sum.inl u0) = z (Sum.inl u0) := by
            have h0 := congrFun hstep_z (Sum.inl u0)
            simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h0.symm
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
            Pi.smul_apply, smul_eq_mul, hz0] at hu ⊢
          exact hu
        · have hx := congrFun htilde_x i
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inr,
            Pi.smul_apply, smul_eq_mul] at hx ⊢
          exact hx
      rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm]; dsimp [h1]; ring
    have h23_part :
        r2 ⬝ᵥ (tildeClPerfMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) *ᵥ r3) =
        c⁻¹ * (r2 ⬝ᵥ y) * h2 := by
      rw [htilde_y, dotProduct_smul, smul_eq_mul]; ring
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      linearCostMatrix_def, linearCostOffDiag_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
      mul_add, Finset.sum_add_distrib]
    have h2_part : ∑ i, r2 i * ∑ j, (if i = j then (1 : ℝ) else 0) * r2 j = r2 ⬝ᵥ r2 := by
      simp [dotProduct]
    have h31_part : ∑ i, r3 i * ∑ j,
        fromRows ((c⁻¹ • vecMulVec z z).submatrix Sum.inl id)
          (tildeClStateMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z)) j i * r1 j =
        c⁻¹ * h1 * h2 := by
      rw [← h13_part]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h32_part : ∑ i, r3 i * ∑ j,
        tildeClPerfMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) j i * r2 j =
        c⁻¹ * (r2 ⬝ᵥ y) * h2 := by
      rw [← h23_part]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [r1, r2, r3, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      mul_add, Finset.sum_add_distrib, sq]
      at h1_part h2_part h3_part h13_part h23_part h31_part h32_part ⊢
    linarith
  rw [hquad_eq]
  have hcomplete_sq :
      c_next⁻¹ * h1 ^ 2 + 2 * c⁻¹ * h1 * h2 + r2 ⬝ᵥ r2 +
        2 * c⁻¹ * (r2 ⬝ᵥ y) * h2 + c⁻¹ * h2 ^ 2 =
      c_next⁻¹ * (h1 + (c_next / c) * h2) ^ 2 +
        (r2 + (c⁻¹ * h2) • y) ⬝ᵥ (r2 + (c⁻¹ * h2) • y) +
        (c⁻¹ - c_next / c ^ 2 - (y ⬝ᵥ y) / c ^ 2) * h2 ^ 2 := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm y r2]
    field_simp [hc.ne', hc_next.ne']
    ring
  rw [hcomplete_sq]
  have ht1 : 0 ≤ c_next⁻¹ * (h1 + (c_next / c) * h2) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hc_next.le) (sq_nonneg _)
  have ht2 : 0 ≤ (r2 + (c⁻¹ * h2) • y) ⬝ᵥ (r2 + (c⁻¹ * h2) • y) :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hcoeff : 0 ≤ c⁻¹ - c_next / c ^ 2 - (y ⬝ᵥ y) / c ^ 2 := by
    rw [sub_sub, sub_nonneg, ← add_div]
    have hdiv : (c_next + y ⬝ᵥ y) / c ^ 2 ≤ c / c ^ 2 :=
      div_le_div_of_nonneg_right hdiss (sq_nonneg c)
    have hc_div : c / c ^ 2 = c⁻¹ := by field_simp [hc.ne']
    linarith
  linarith [mul_nonneg hcoeff (sq_nonneg h2)]

private lemma rankOne_linearConstraint_posSemidef (step : NominalStepData n m p r s)
    (z : Unit ⊕ Fin n → ℝ) (u : Fin m → ℝ) (i : Fin s) (v : Fin r → ℝ)
    (hstep_v :
      fromCols (fromCols (Matrix.replicateCol Unit (step.g2 i)) (step.C2 i)) (step.D21 i) *ᵥ
        Sum.elim z u = v)
    {c ν_tilde : ℝ} (hc : 0 < c) (hν : 0 < ν_tilde)
    (hbound : ν_tilde⁻¹ * (v ⬝ᵥ v) ≤ c) :
    (linearConstraintMatrix step (c⁻¹ • vecMulVec z z)
      (c⁻¹ • vecMulVec u z) ν_tilde i).PosSemidef := by
  have hsym :
      (linearConstraintMatrix step (c⁻¹ • vecMulVec z z)
        (c⁻¹ • vecMulVec u z) ν_tilde i).IsSymm := by
    ext (a1 | a2) (b1 | b2) <;>
      simp [linearConstraintMatrix_def, Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm, eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using hsym, fun w ↦ ?_⟩
  let r1 : Unit ⊕ Fin n → ℝ := fun a ↦ w (Sum.inl a)
  let r2 : Fin r → ℝ := fun b ↦ w (Sum.inr b)
  let h : ℝ := z ⬝ᵥ r1
  have htilde_v : tildeClConstrMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) i *ᵥ r1 =
      (c⁻¹ * h) • v := by
    have hrow : fromRows (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) *ᵥ r1 =
        (c⁻¹ * h) • Sum.elim z u := by
      have hfr : fromRows (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) =
          c⁻¹ • vecMulVec (Sum.elim z u) z := by
        ext (a | b) j <;> simp [Matrix.vecMulVec_apply]
      rw [hfr]
      exact smul_vecMulVec_mulVec c⁻¹ _ z r1
    rw [tildeClConstrMat_def, ← Matrix.mulVec_mulVec, hrow, Matrix.mulVec_smul, hstep_v]
  have hquad_eq : star w ⬝ᵥ (linearConstraintMatrix step (c⁻¹ • vecMulVec z z)
      (c⁻¹ • vecMulVec u z) ν_tilde i *ᵥ w) =
      c⁻¹ * h ^ 2 + 2 * c⁻¹ * (r2 ⬝ᵥ v) * h + ν_tilde * (r2 ⬝ᵥ r2) := by
    have h1_part : r1 ⬝ᵥ ((c⁻¹ • vecMulVec z z) *ᵥ r1) = c⁻¹ * h ^ 2 :=
      dotProduct_smul_vecMulVec_mulVec c⁻¹ z r1
    have h21_part :
        r2 ⬝ᵥ (tildeClConstrMat step (c⁻¹ • vecMulVec z z) (c⁻¹ • vecMulVec u z) i *ᵥ r1) =
        c⁻¹ * (r2 ⬝ᵥ v) * h := by
      rw [htilde_v, dotProduct_smul, smul_eq_mul]
      ring
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      linearConstraintMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1_part' : ∑ a, r1 a * ∑ b, (c⁻¹ • vecMulVec z z) a b * r1 b = c⁻¹ * h ^ 2 := h1_part
    have h21_part' : ∑ a, r2 a * ∑ b, tildeClConstrMat step (c⁻¹ • vecMulVec z z)
        (c⁻¹ • vecMulVec u z) i a b * r1 b = c⁻¹ * (r2 ⬝ᵥ v) * h := h21_part
    have h12_part' : ∑ a, r1 a * ∑ b, tildeClConstrMat step (c⁻¹ • vecMulVec z z)
        (c⁻¹ • vecMulVec u z) i b a * r2 b = c⁻¹ * (r2 ⬝ᵥ v) * h := by
      rw [← h21_part']
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h2_part' : ∑ a, r2 a * ∑ b, ν_tilde * (if a = b then (1 : ℝ) else 0) * r2 b =
        ν_tilde * (r2 ⬝ᵥ r2) := by
      simp only [dotProduct, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [r1, r2, dotProduct, Fintype.sum_sum_type, Matrix.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib] at h1_part' h21_part' h12_part' h2_part' ⊢
    linarith
  rw [hquad_eq]
  have hcomplete_sq :
      c⁻¹ * h ^ 2 + 2 * c⁻¹ * (r2 ⬝ᵥ v) * h + ν_tilde * (r2 ⬝ᵥ r2) =
      ν_tilde * ((r2 + (ν_tilde⁻¹ * c⁻¹ * h) • v) ⬝ᵥ (r2 + (ν_tilde⁻¹ * c⁻¹ * h) • v)) +
        (c⁻¹ - ν_tilde⁻¹ * (v ⬝ᵥ v) / c ^ 2) * h ^ 2 := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm v r2]
    field_simp [hc.ne', hν.ne']
    ring
  rw [hcomplete_sq]
  have ht1 : 0 ≤ ν_tilde * ((r2 + (ν_tilde⁻¹ * c⁻¹ * h) • v) ⬝ᵥ (r2 + (ν_tilde⁻¹ * c⁻¹ * h) • v)) :=
    mul_nonneg hν.le (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
  have hcoeff : 0 ≤ c⁻¹ - ν_tilde⁻¹ * (v ⬝ᵥ v) / c ^ 2 := by
    rw [sub_nonneg]
    have hdiv : ν_tilde⁻¹ * (v ⬝ᵥ v) / c ^ 2 ≤ c / c ^ 2 :=
      div_le_div_of_nonneg_right hbound (sq_nonneg c)
    have hc_div : c / c ^ 2 = c⁻¹ := by field_simp [hc.ne']
    linarith
  exact add_nonneg ht1 (mul_nonneg hcoeff (sq_nonneg _))

/-- Backward Riccati recursion constructing strict Lyapunov certificates `\widehat{P}_k ≻ 0`
for the zero feedback policy `\widehat{K}_k = 0` (`main.tex:1138-1157`). -/
private def backwardStrictLyap (sys : ℕ → NominalStepData n m p r s)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) :
    ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ
  | k =>
    if _h : N ≤ k then
      Pf + (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    else
      let Pnext := backwardStrictLyap sys Pf N (k + 1)
      (liftClStateMat (sys k) 0)ᵀ * Pnext * liftClStateMat (sys k) 0 +
        (clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0 +
        (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
termination_by k => N - k

private lemma backwardStrictLyap_posDef (sys : ℕ → NominalStepData n m p r s)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N k : ℕ) :
    (backwardStrictLyap sys Pf N k).PosDef := by
  induction hd : (N - k) using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rw [backwardStrictLyap]
    split_ifs with hk
    · exact Matrix.PosDef.one.posSemidef_add hPf.posSemidef
    · push Not at hk
      have hnext : (backwardStrictLyap sys Pf N (k + 1)).PosDef :=
        ih (N - (k + 1)) (by omega) (k + 1) rfl
      have h1 : ((liftClStateMat (sys k) 0)ᵀ * backwardStrictLyap sys Pf N (k + 1) *
          liftClStateMat (sys k) 0).PosSemidef := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hnext.posSemidef.conjTranspose_mul_mul_same (liftClStateMat (sys k) 0)
      have h2 : ((clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0).PosSemidef := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosDef.one (n := Fin p)).posSemidef.conjTranspose_mul_mul_same
            (clPerfMat (sys k) 0)
      exact Matrix.PosDef.one.posSemidef_add (h1.add h2)

private lemma backwardStrictLyap_ge_one (sys : ℕ → NominalStepData n m p r s)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N k : ℕ) :
    (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) ≤ backwardStrictLyap sys Pf N k := by
  rw [backwardStrictLyap]
  split_ifs with hk
  · rw [Matrix.le_iff, add_sub_cancel_right]
    exact hPf.posSemidef
  · push Not at hk
    have hnext := backwardStrictLyap_posDef sys hPf N (k + 1)
    have h1 : ((liftClStateMat (sys k) 0)ᵀ * backwardStrictLyap sys Pf N (k + 1) *
        liftClStateMat (sys k) 0).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hnext.posSemidef.conjTranspose_mul_mul_same (liftClStateMat (sys k) 0)
    have h2 : ((clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosDef.one (n := Fin p)).posSemidef.conjTranspose_mul_mul_same (clPerfMat (sys k) 0)
    rw [Matrix.le_iff, add_sub_cancel_right]
    exact h1.add h2

private lemma rankOne_candidate_feasible (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (u : ℕ → Fin m → ℝ) (c : ℕ → ℝ) (ν_tilde : ℝ)
    (hc_pos : ∀ j, 0 < c j) (hν_tilde_pos : 0 < ν_tilde)
    (hc_diss : ∀ k < N, c (k + 1) + nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k ≤ c k)
    (hc_constr : ∀ k < N, ∀ i : Fin s,
      ν_tilde⁻¹ * (nominalConstrOut sys x₀ u k i ⬝ᵥ nominalConstrOut sys x₀ u k i) ≤ c k)
    (hc0_lt : c 0 * ν_tilde < 1)
    (hcN_ge : quadForm Pf (augVec (nominalState sys x₀ u N)) ≤ c N) :
    ∃ (P0_cand : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
      (K0_cand : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
      (Z0_cand : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      (∀ k, (P0_cand k).PosSemidef) ∧
      (∀ k < N, (linearCostMatrix (sys k) (P0_cand k) (P0_cand (k + 1)) (K0_cand k)).PosSemidef) ∧
      (linearInitialMatrix x₀ (P0_cand 0) Z0_cand ν_tilde).PosSemidef ∧
      Z0_cand.trace < ν_tilde ∧
      (Pf⁻¹ - P0_cand N).PosSemidef ∧
      (∀ k < N, ∀ i : Fin s,
        (linearConstraintMatrix (sys k) (P0_cand k) (K0_cand k) ν_tilde i).PosSemidef) := by
  let x := nominalState sys x₀ u
  let y := nominalPerfOut sys x₀ u
  let v := nominalConstrOut sys x₀ u
  let z : ℕ → Unit ⊕ Fin n → ℝ := fun k ↦ augVec (x k)
  let P0_cand : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    fun k ↦ (c k)⁻¹ • vecMulVec (z k) (z k)
  let K0_cand : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ :=
    fun k ↦ (c k)⁻¹ • vecMulVec (u k) (z k)
  let Z0_cand : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    (c 0 * ν_tilde ^ 2 * (1 + x₀ ⬝ᵥ x₀)⁻¹) • vecMulVec (z 0) (z 0)
  refine ⟨P0_cand, K0_cand, Z0_cand, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (Matrix.posSemidef_vecMulVec_self_star (z k)).smul (inv_nonneg.mpr (hc_pos k).le)
  · intro k hk
    refine rankOne_linearCost_posSemidef (sys k) (z k) (z (k + 1)) (y k) (u k) ?_ ?_
      (hc_pos k) (hc_pos (k + 1)) (hc_diss k hk)
    · ext (u0 | j)
      · simp [z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augVec_def]
      · have hj := congrFun (nominalState_succ sys x₀ u k) j
        simp [z, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augVec_def, add_assoc] at hj ⊢
    · ext j
      have hj := congrFun (rfl : y k = nominalPerfOut sys x₀ u k) j
      simp [z, x, y, nominalPerfOut_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        augVec_def, add_assoc] at hj ⊢
  · have hsym : (linearInitialMatrix x₀ (P0_cand 0) Z0_cand ν_tilde).IsSymm := by
      ext (a1 | a2) (b1 | b2) <;>
        simp [linearInitialMatrix_def, P0_cand, Z0_cand, sqrtSigmaZero_def, sigmaZero_def,
          Matrix.vecMulVec_apply, mul_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa using hsym, fun w ↦ ?_⟩
    let r1 : Unit ⊕ Fin n → ℝ := fun a ↦ w (Sum.inl a)
    let r2 : Unit ⊕ Fin n → ℝ := fun a ↦ w (Sum.inr a)
    let h1 : ℝ := z 0 ⬝ᵥ r1
    let h2 : ℝ := z 0 ⬝ᵥ r2
    let s0 : ℝ := Real.sqrt (1 + x₀ ⬝ᵥ x₀)
    have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by
      have h0 : 0 ≤ x₀ ⬝ᵥ x₀ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x₀ i)
      linarith)
    have hs0_sq : s0 ^ 2 = 1 + x₀ ⬝ᵥ x₀ := Real.sq_sqrt (by
      have h0 : 0 ≤ x₀ ⬝ᵥ x₀ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x₀ i)
      linarith)
    have hquad_eq : star w ⬝ᵥ (linearInitialMatrix x₀ (P0_cand 0) Z0_cand ν_tilde *ᵥ w) =
        (c 0)⁻¹ * h1 ^ 2 + 2 * ν_tilde * s0⁻¹ * h1 * h2 +
          (c 0 * ν_tilde ^ 2 * (1 + x₀ ⬝ᵥ x₀)⁻¹) * h2 ^ 2 := by
      have h1_part : r1 ⬝ᵥ (((c 0)⁻¹ • vecMulVec (z 0) (z 0)) *ᵥ r1) = (c 0)⁻¹ * h1 ^ 2 := by
        dsimp [h1]; exact dotProduct_smul_vecMulVec_mulVec (c 0)⁻¹ (z 0) r1
      have h2_part : r2 ⬝ᵥ (((c 0 * ν_tilde ^ 2 * (1 + x₀ ⬝ᵥ x₀)⁻¹) •
          vecMulVec (z 0) (z 0)) *ᵥ r2) =
          (c 0 * ν_tilde ^ 2 * (1 + x₀ ⬝ᵥ x₀)⁻¹) * h2 ^ 2 := by
        dsimp [h2]
        exact dotProduct_smul_vecMulVec_mulVec (c 0 * ν_tilde ^ 2 * (1 + x₀ ⬝ᵥ x₀)⁻¹) (z 0) r2
      have h12_part : r1 ⬝ᵥ ((ν_tilde • sqrtSigmaZero x₀) *ᵥ r2) = ν_tilde * s0⁻¹ * h1 * h2 := by
        have hsm : ν_tilde • sqrtSigmaZero x₀ = (ν_tilde * s0⁻¹) • vecMulVec (z 0) (z 0) := by
          ext i j
          simp [sqrtSigmaZero_def, sigmaZero_def, z, x, s0, Matrix.vecMulVec_apply, mul_assoc]
        rw [hsm, smul_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm r1 (z 0)]
        dsimp [h1, h2]; ring
      have h21_part : r2 ⬝ᵥ ((ν_tilde • (sqrtSigmaZero x₀)ᵀ) *ᵥ r1) = ν_tilde * s0⁻¹ * h1 * h2 := by
        have hsm : ν_tilde • (sqrtSigmaZero x₀)ᵀ = (ν_tilde * s0⁻¹) • vecMulVec (z 0) (z 0) := by
          ext i j
          simp [sqrtSigmaZero_def, sigmaZero_def, z, x, s0, Matrix.vecMulVec_apply, mul_assoc]
        rw [hsm, smul_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm r2 (z 0)]
      have hsplit : star w ⬝ᵥ (linearInitialMatrix x₀ (P0_cand 0) Z0_cand ν_tilde *ᵥ w) =
          r1 ⬝ᵥ (P0_cand 0 *ᵥ r1) + r1 ⬝ᵥ ((ν_tilde • sqrtSigmaZero x₀) *ᵥ r2) +
            r2 ⬝ᵥ ((ν_tilde • (sqrtSigmaZero x₀)ᵀ) *ᵥ r1) + r2 ⬝ᵥ (Z0_cand *ᵥ r2) := by
        simp only [star_trivial, r1, r2, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          linearInitialMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, mul_add, Finset.sum_add_distrib]
        ring
      rw [hsplit]
      dsimp [P0_cand, Z0_cand]
      rw [h1_part, h2_part, h12_part, h21_part]
      ring
    rw [hquad_eq, ← hs0_sq]
    have hsq : (c 0)⁻¹ * h1 ^ 2 + 2 * ν_tilde * s0⁻¹ * h1 * h2 +
        (c 0 * ν_tilde ^ 2 * (s0 ^ 2)⁻¹) * h2 ^ 2 =
        (c 0)⁻¹ * (h1 + c 0 * ν_tilde * s0⁻¹ * h2) ^ 2 := by
      field_simp [(hc_pos 0).ne', hs0_pos.ne']
      ring
    rw [hsq]
    exact mul_nonneg (inv_nonneg.mpr (hc_pos 0).le) (sq_nonneg _)
  · have htr_vv : (vecMulVec (z 0) (z 0)).trace = 1 + x₀ ⬝ᵥ x₀ := by
      simp [Matrix.trace, Matrix.vecMulVec_apply, z, x, Fintype.sum_sum_type, augVec_def,
        dotProduct]
    have hpos_x : 0 < 1 + x₀ ⬝ᵥ x₀ := by
      have h0 : 0 ≤ x₀ ⬝ᵥ x₀ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x₀ i)
      linarith
    rw [Matrix.trace_smul, smul_eq_mul, htr_vv]
    have htr_eq : c 0 * ν_tilde ^ 2 * (1 + x₀ ⬝ᵥ x₀)⁻¹ * (1 + x₀ ⬝ᵥ x₀) = c 0 * ν_tilde ^ 2 := by
      field_simp [hpos_x.ne']
    rw [htr_eq]
    nlinarith [sq_nonneg ν_tilde]
  · let B_vec : Matrix (Unit ⊕ Fin n) Unit ℝ := Matrix.replicateCol Unit (z N)
    let C_mat : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ c N
    have hC_posDef : C_mat.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; rfl, fun v hv0 ↦ ?_⟩
      have hv_ne : v () ≠ 0 := fun h ↦ hv0 (funext fun () ↦ h)
      have hpos : 0 < v () * (c N * v ()) := by
        have : 0 < v () * v () := mul_self_pos.mpr hv_ne
        nlinarith [hc_pos N]
      simpa [C_mat, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial] using hpos
    let _ : Invertible C_mat := hC_posDef.isUnit.invertible
    let _ : Invertible Pf⁻¹ := hPf.inv.isUnit.invertible
    have hC_inv : C_mat⁻¹ = Matrix.of fun _ _ ↦ (c N)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp [C_mat, Matrix.mul_apply, mul_inv_cancel₀ (hc_pos N).ne']
    have hPf_det : IsUnit Pf.det := (Matrix.isUnit_iff_isUnit_det Pf).mp hPf.isUnit
    have hPfinv_inv : Pf⁻¹⁻¹ = Pf := Matrix.nonsing_inv_nonsing_inv Pf hPf_det
    have hPf_symm : ∀ a b, Pf a b = Pf b a := fun a b ↦ congrFun (congrFun hPf.1.eq b) a
    have hblock : (fromBlocks Pf⁻¹ B_vec B_vecᴴ C_mat).PosSemidef := by
      rw [Matrix.PosDef.fromBlocks₁₁ B_vec C_mat hPf.inv, hPfinv_inv,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; rfl, fun v ↦ ?_⟩
      have hval : star v ⬝ᵥ ((C_mat - B_vecᴴ * Pf * B_vec) *ᵥ v) =
          (c N - quadForm Pf (z N)) * v () ^ 2 := by
        have h11 : (B_vecᵀ * Pf * B_vec) () () = quadForm Pf (z N) := by
          simp only [B_vec, quadForm_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.replicateCol_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        simp [dotProduct, Matrix.mulVec, C_mat, h11]
        ring
      rw [hval]
      exact mul_nonneg (sub_nonneg.mpr hcN_ge) (sq_nonneg _)
    rw [Matrix.PosDef.fromBlocks₂₂ Pf⁻¹ B_vec hC_posDef, hC_inv] at hblock
    have houter : B_vec * (Matrix.of fun _ _ ↦ (c N)⁻¹) * B_vecᴴ = P0_cand N := by
      ext i j
      simp [B_vec, P0_cand, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.vecMulVec_apply]
      ring
    rwa [houter] at hblock
  · intro k hk i
    refine rankOne_linearConstraint_posSemidef (sys k) (z k) (u k) i (v k i) ?_
      (hc_pos k) hν_tilde_pos (hc_constr k hk i)
    ext j
    have hj := congrFun (rfl : v k i = nominalConstrOut sys x₀ u k i) j
    simp [z, x, v, nominalConstrOut_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      augVec_def, add_assoc] at hj ⊢

private lemma backward_perturbation_strict (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    {ν_tilde : ℝ} (hν_tilde_pos : 0 < ν_tilde) :
    ∃ (P_hat_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
      (K_hat_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
      (Z_hat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      (∀ k, (P_hat_tilde k).PosDef) ∧
      (∀ k < N,
        (linearCostMatrix (sys k) (P_hat_tilde k) (P_hat_tilde (k + 1)) (K_hat_tilde k)).PosDef) ∧
      (linearInitialMatrix x₀ (P_hat_tilde 0) Z_hat ν_tilde).PosDef ∧
      (Pf⁻¹ - P_hat_tilde N).PosDef ∧
      (∀ k < N, ∀ i : Fin s,
        (linearConstraintMatrix (sys k) (P_hat_tilde k) (K_hat_tilde k) ν_tilde i).PosDef) := by
  obtain ⟨P_base, hP_base⟩ : ∃ P_base, P_base = backwardStrictLyap sys Pf N := ⟨_, rfl⟩
  let S_bound : ℝ := ∑ k ∈ Finset.range N, ∑ i : Fin s,
    ∑ a : Fin r, ∑ b : Unit ⊕ Fin n, (clConstrMat (sys k) 0 i a b) ^ 2
  let lam : ℝ := 1 + ν_tilde⁻¹ * S_bound
  have hlam_ge_one : 1 ≤ lam := by
    have hsum_nn : 0 ≤ S_bound := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hν_inv_pos : 0 < ν_tilde⁻¹ := inv_pos.mpr hν_tilde_pos
    dsimp [lam]; nlinarith
  have hlam_pos : 0 < lam := by linarith
  let P_hat : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := fun k ↦ lam • P_base k
  have hP_hat_posDef : ∀ k, (P_hat k).PosDef := fun k ↦ by
    dsimp [P_hat]; rw [hP_base]; exact (backwardStrictLyap_posDef sys hPf N k).smul hlam_pos
  let P_hat_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := fun k ↦ (P_hat k)⁻¹
  let K_hat_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ := fun _ ↦ 0
  let Z_hat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    (ν_tilde ^ 2) • (sqrtSigmaZero x₀ * P_hat 0 * sqrtSigmaZero x₀) + 1
  have hP_hat_tilde_posDef : ∀ k, (P_hat_tilde k).PosDef := fun k ↦ (hP_hat_posDef k).inv
  refine ⟨P_hat_tilde, K_hat_tilde, Z_hat, hP_hat_tilde_posDef, ?_, ?_, ?_, ?_⟩
  · intro k hk
    let D : Matrix ((Unit ⊕ Fin n) ⊕ Fin p) ((Unit ⊕ Fin n) ⊕ Fin p) ℝ :=
      fromBlocks (P_hat_tilde (k + 1)) 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)
    have hD_symm : D.IsSymm := by
      have hPs : (P_hat_tilde (k + 1))ᵀ = P_hat_tilde (k + 1) := by
        simpa using (hP_hat_tilde_posDef (k + 1)).1.eq
      simp [D, IsSymm, Matrix.fromBlocks_transpose, hPs]
    have hD_posDef : D.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by simpa using hD_symm, fun v hv0 ↦ ?_⟩
      let v1 : Unit ⊕ Fin n → ℝ := fun i ↦ v (Sum.inl i)
      let v2 : Fin p → ℝ := fun j ↦ v (Sum.inr j)
      have h1 : 0 ≤ star v1 ⬝ᵥ (P_hat_tilde (k + 1) *ᵥ v1) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hP_hat_tilde_posDef (k + 1)).posSemidef).2 v1
      have h2 : 0 ≤ v2 ⬝ᵥ v2 := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
      have hsplit : star v ⬝ᵥ (D *ᵥ v) = star v1 ⬝ᵥ (P_hat_tilde (k + 1) *ᵥ v1) + v2 ⬝ᵥ v2 := by
        simp [D, v1, v2, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [hsplit]
      by_cases hv1 : v1 = 0
      · have hv2 : v2 ≠ 0 := fun hv2 ↦ hv0 (by
          ext (i | j)
          · exact congrFun hv1 i
          · exact congrFun hv2 j)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv2
        have h2_pos : 0 < v2 ⬝ᵥ v2 :=
          Finset.sum_pos' (fun l _ ↦ mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
        linarith
      · have h1_pos : 0 < star v1 ⬝ᵥ (P_hat_tilde (k + 1) *ᵥ v1) :=
          (Matrix.posDef_iff_dotProduct_mulVec.mp (hP_hat_tilde_posDef (k + 1))).2 hv1
        linarith
    let _ : Invertible D := hD_posDef.isUnit.invertible
    have hD_inv : D⁻¹ = fromBlocks (P_hat (k + 1)) 0 0 (1 : Matrix (Fin p) (Fin p) ℝ) := by
      have hP_hat_k1_det : IsUnit (P_hat (k + 1)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hP_hat_posDef (k + 1)).isUnit
      apply Matrix.inv_eq_right_inv
      rw [Matrix.fromBlocks_multiply]
      have h1 : P_hat_tilde (k + 1) * P_hat (k + 1) = 1 := Matrix.nonsing_inv_mul _ hP_hat_k1_det
      simp [h1, Matrix.fromBlocks_one]
    have hP_hat_k_det : IsUnit (P_hat k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hP_hat_posDef k).isUnit
    have hP_hat_tilde_k_symm : (P_hat_tilde k)ᵀ = P_hat_tilde k := by
      simpa using (hP_hat_tilde_posDef k).1.eq
    have hPP : P_hat_tilde k * P_hat k * P_hat_tilde k = P_hat_tilde k := by
      simp [P_hat_tilde, Matrix.nonsing_inv_mul _ hP_hat_k_det]
    have hL : liftClStateMat (sys k) 0 * P_hat_tilde k =
        fromRows ((P_hat_tilde k).submatrix Sum.inl id)
          (tildeClStateMat (sys k) (P_hat_tilde k) (K_hat_tilde k)) := by
      rw [liftClStateMat_mul_P_tilde, Matrix.zero_mul]
    have hC : clPerfMat (sys k) 0 * P_hat_tilde k =
        tildeClPerfMat (sys k) (P_hat_tilde k) (K_hat_tilde k) := by
      rw [clPerfMat_mul_P_tilde, Matrix.zero_mul]
    have hblock_mul :
        (linearCostOffDiag (sys k) (P_hat_tilde k) (K_hat_tilde k))ᵀ * D⁻¹ *
          linearCostOffDiag (sys k) (P_hat_tilde k) (K_hat_tilde k) =
        (fromRows ((P_hat_tilde k).submatrix Sum.inl id)
            (tildeClStateMat (sys k) (P_hat_tilde k) (K_hat_tilde k)))ᵀ *
            P_hat (k + 1) *
            fromRows ((P_hat_tilde k).submatrix Sum.inl id)
              (tildeClStateMat (sys k) (P_hat_tilde k) (K_hat_tilde k)) +
          (tildeClPerfMat (sys k) (P_hat_tilde k) (K_hat_tilde k))ᵀ *
            tildeClPerfMat (sys k) (P_hat_tilde k) (K_hat_tilde k) := by
      rw [hD_inv]
      ext i j
      simp only [linearCostOffDiag_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.add_apply,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hschur_id :
        P_hat_tilde k - (linearCostOffDiag (sys k) (P_hat_tilde k) (K_hat_tilde k))ᵀ * D⁻¹ *
          linearCostOffDiag (sys k) (P_hat_tilde k) (K_hat_tilde k) =
        (P_hat_tilde k)ᵀ * (P_hat k - ((liftClStateMat (sys k) 0)ᵀ * P_hat (k + 1) *
          liftClStateMat (sys k) 0 + (clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0)) *
          P_hat_tilde k := by
      rw [hblock_mul, ← hL, ← hC, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc, hP_hat_tilde_k_symm, hPP]
    have hstrict_bell :
        (P_hat k - ((liftClStateMat (sys k) 0)ᵀ * P_hat (k + 1) * liftClStateMat (sys k) 0 +
          (clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0)).PosDef := by
      have hrec : P_base k =
          (liftClStateMat (sys k) 0)ᵀ * P_base (k + 1) * liftClStateMat (sys k) 0 +
          (clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0 + 1 := by
        rw [hP_base, backwardStrictLyap]
        split_ifs with h
        · omega
        · rfl
      have hdiff_eq :
          P_hat k - ((liftClStateMat (sys k) 0)ᵀ * P_hat (k + 1) * liftClStateMat (sys k) 0 +
          (clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0) =
          (lam - 1) • ((clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0) + lam • 1 := by
        dsimp [P_hat]
        rw [hrec, Matrix.mul_smul, Matrix.smul_mul]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]
        ring
      rw [hdiff_eq]
      have h2 : ((clPerfMat (sys k) 0)ᵀ * clPerfMat (sys k) 0).PosSemidef := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosDef.one (n := Fin p)).posSemidef.conjTranspose_mul_mul_same
            (clPerfMat (sys k) 0)
      exact Matrix.PosDef.posSemidef_add
        (h2.smul (sub_nonneg.mpr hlam_ge_one)) (Matrix.PosDef.one.smul hlam_pos)
    have hschur_pos :
        (P_hat_tilde k - (linearCostOffDiag (sys k) (P_hat_tilde k) (K_hat_tilde k))ᵀ * D⁻¹ *
          linearCostOffDiag (sys k) (P_hat_tilde k) (K_hat_tilde k)).PosDef := by
      rw [hschur_id]
      exact (IsUnit.posDef_transpose_mul_self_iff (hP_hat_tilde_posDef k).isUnit).mpr hstrict_bell
    rw [linearCostMatrix_def]
    exact posDef_fromBlocks_of_schur₁₁ hD_posDef hschur_pos
  · let _ : Invertible (P_hat_tilde 0) := (hP_hat_tilde_posDef 0).isUnit.invertible
    have hP0_inv : (P_hat_tilde 0)⁻¹ = P_hat 0 :=
      Matrix.nonsing_inv_nonsing_inv (P_hat 0)
        ((Matrix.isUnit_iff_isUnit_det _).mp (hP_hat_posDef 0).isUnit)
    have hschur_pos : (Z_hat - (ν_tilde • sqrtSigmaZero x₀)ᵀ * (P_hat_tilde 0)⁻¹ *
        (ν_tilde • sqrtSigmaZero x₀)).PosDef := by
      have heq : Z_hat - (ν_tilde • sqrtSigmaZero x₀)ᵀ * (P_hat_tilde 0)⁻¹ *
          (ν_tilde • sqrtSigmaZero x₀) = 1 := by
        rw [hP0_inv, Matrix.transpose_smul, (sqrtSigmaZero_isSymm x₀).eq,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
        dsimp [Z_hat]
        exact add_sub_cancel_left _ _
      rw [heq]
      exact Matrix.PosDef.one
    rw [linearInitialMatrix_def]
    exact posDef_fromBlocks_of_schur₁₁ (hP_hat_tilde_posDef 0) hschur_pos
  · have hP_N_gt : (P_hat N - Pf).PosDef := by
      have hrec : P_base N = Pf + 1 := by
        rw [hP_base, backwardStrictLyap]
        split_ifs with h
        · rfl
        · omega
      have heq : P_hat N - Pf = (lam - 1) • Pf + lam • 1 := by
        dsimp [P_hat]
        rw [hrec]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]
        ring
      rw [heq]
      exact Matrix.PosDef.posSemidef_add
        (hPf.posSemidef.smul (sub_nonneg.mpr hlam_ge_one)) (Matrix.PosDef.one.smul hlam_pos)
    let _ : Invertible Pf := hPf.isUnit.invertible
    let _ : Invertible (P_hat N) := (hP_hat_posDef N).isUnit.invertible
    have hPhatN_det : IsUnit (P_hat N).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hP_hat_posDef N).isUnit
    have hPf_det : IsUnit Pf.det := (Matrix.isUnit_iff_isUnit_det _).mp hPf.isUnit
    have hblock : (fromBlocks (P_hat N) (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
        (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)ᵀ Pf⁻¹).PosDef := by
      refine posDef_fromBlocks_of_schur₂₂ hPf.inv ?_
      have hPfinv_inv : Pf⁻¹⁻¹ = Pf := Matrix.nonsing_inv_nonsing_inv Pf hPf_det
      simpa [hPfinv_inv, Matrix.mul_one, Matrix.one_mul] using hP_N_gt
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w hw0 ↦ ?_⟩
    · have hPf_symm : Pf⁻¹ᵀ = Pf⁻¹ := by simpa using hPf.inv.1.eq
      have hPhat_symm : (P_hat_tilde N)ᵀ = P_hat_tilde N := by
        simpa using (hP_hat_tilde_posDef N).1.eq
      change (Pf⁻¹ - P_hat_tilde N)ᴴ = Pf⁻¹ - P_hat_tilde N
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hPf_symm, hPhat_symm]
    let v : (Unit ⊕ Fin n) ⊕ (Unit ⊕ Fin n) → ℝ := Sum.elim (-(P_hat_tilde N *ᵥ w)) w
    have hv0 : v ≠ 0 := fun hv0 ↦ hw0 (by ext i; exact congrFun hv0 (Sum.inr i))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hblock).2 hv0
    have hPhat_mul : P_hat N *ᵥ (P_hat_tilde N *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPhatN_det, Matrix.one_mulVec]
    have hval : star v ⬝ᵥ (fromBlocks (P_hat N) (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
        (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)ᵀ Pf⁻¹ *ᵥ v) =
        star w ⬝ᵥ ((Pf⁻¹ - P_hat_tilde N) *ᵥ w) := by
      have hmul_blk : fromBlocks (P_hat N) (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
          (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)ᵀ Pf⁻¹ *ᵥ
          Sum.elim (-(P_hat_tilde N *ᵥ w)) w =
          Sum.elim (0 : Unit ⊕ Fin n → ℝ) (-(P_hat_tilde N *ᵥ w) + Pf⁻¹ *ᵥ w) := by
        ext (i | i)
        · have hi := congrFun hPhat_mul i
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
            Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi ⊢
          change _ + _ = (0 : ℝ)
          linarith
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      rw [show star v = v from rfl, show star w = w from rfl]
      dsimp [v]
      rw [hmul_blk, Matrix.sub_mulVec, dotProduct_sub]
      simp [dotProduct, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib]
      ring
    rw [hval] at hpos
    exact hpos
  · intro k hk i
    let R : Matrix (Fin r) (Fin r) ℝ := ν_tilde • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hR_posDef : R.PosDef := Matrix.PosDef.one.smul hν_tilde_pos
    let _ : Invertible R := hR_posDef.isUnit.invertible
    have hR_inv : R⁻¹ = ν_tilde⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext a b
      simp [R, Matrix.mul_apply, Matrix.one_apply, mul_inv_cancel₀ hν_tilde_pos.ne']
    have hC_rel : tildeClConstrMat (sys k) (P_hat_tilde k) (K_hat_tilde k) i =
        clConstrMat (sys k) 0 i * P_hat_tilde k := by
      rw [clConstrMat_mul_P_tilde, Matrix.zero_mul]
    have hP_hat_k_det : IsUnit (P_hat k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hP_hat_posDef k).isUnit
    have hP_hat_tilde_k_symm : (P_hat_tilde k)ᵀ = P_hat_tilde k := by
      simpa using (hP_hat_tilde_posDef k).1.eq
    have hPP : P_hat_tilde k * P_hat k * P_hat_tilde k = P_hat_tilde k := by
      simp [P_hat_tilde, Matrix.nonsing_inv_mul _ hP_hat_k_det]
    have hstrict_con :
        (P_hat k - ν_tilde⁻¹ • ((clConstrMat (sys k) 0 i)ᵀ * clConstrMat (sys k) 0 i)).PosDef := by
      have hge1 : (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) ≤ P_base k := by
        rw [hP_base]
        exact backwardStrictLyap_ge_one sys hPf N k
      have hbound_C : ν_tilde⁻¹ • ((clConstrMat (sys k) 0 i)ᵀ * clConstrMat (sys k) 0 i) ≤
          (lam - 1) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) := by
        rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun w ↦ ?_⟩
        · ext a b
          simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
            Matrix.transpose_apply, eq_comm, mul_comm]
        · let C := clConstrMat (sys k) 0 i
          have hCw_sq : (C *ᵥ w) ⬝ᵥ (C *ᵥ w) ≤
              (∑ a : Fin r, ∑ b : Unit ⊕ Fin n, C a b ^ 2) * (w ⬝ᵥ w) := by
            calc
              (C *ᵥ w) ⬝ᵥ (C *ᵥ w)
                  = ∑ a : Fin r, (∑ b : Unit ⊕ Fin n, C a b * w b) ^ 2 := by
                    simp [dotProduct, Matrix.mulVec, sq]
              _ ≤ ∑ a : Fin r, (∑ b : Unit ⊕ Fin n, C a b ^ 2) * (∑ b : Unit ⊕ Fin n, w b ^ 2) := by
                    refine Finset.sum_le_sum fun a _ ↦ ?_
                    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ C a b) w
              _ = (∑ a : Fin r, ∑ b : Unit ⊕ Fin n, C a b ^ 2) * (w ⬝ᵥ w) := by
                    simp only [dotProduct, sq, Finset.sum_mul]
          have hsum_le : ν_tilde⁻¹ * (∑ a : Fin r, ∑ b : Unit ⊕ Fin n, C a b ^ 2) ≤ lam - 1 := by
            have hterm_le : ∑ a : Fin r, ∑ b : Unit ⊕ Fin n, C a b ^ 2 ≤ S_bound := by
              dsimp [S_bound, C]
              have h1 : (∑ a : Fin r, ∑ b : Unit ⊕ Fin n, (clConstrMat (sys k) 0 i a b) ^ 2) ≤
                  ∑ i' : Fin s, ∑ a : Fin r, ∑ b : Unit ⊕ Fin n,
                    (clConstrMat (sys k) 0 i' a b) ^ 2 :=
                Finset.single_le_sum (f := fun i' ↦ ∑ a : Fin r, ∑ b : Unit ⊕ Fin n,
                  (clConstrMat (sys k) 0 i' a b) ^ 2)
                  (fun i' _ ↦ Finset.sum_nonneg fun a _ ↦
                    Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i)
              have h2 : (∑ i' : Fin s, ∑ a : Fin r, ∑ b : Unit ⊕ Fin n,
                  (clConstrMat (sys k) 0 i' a b) ^ 2) ≤
                  ∑ k' ∈ Finset.range N, ∑ i' : Fin s, ∑ a : Fin r, ∑ b : Unit ⊕ Fin n,
                    (clConstrMat (sys k') 0 i' a b) ^ 2 :=
                Finset.single_le_sum (f := fun k' ↦ ∑ i' : Fin s, ∑ a : Fin r,
                  ∑ b : Unit ⊕ Fin n, (clConstrMat (sys k') 0 i' a b) ^ 2)
                  (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦
                    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
                  (Finset.mem_range.mpr hk)
              exact le_trans h1 h2
            have hν_inv_pos : 0 < ν_tilde⁻¹ := inv_pos.mpr hν_tilde_pos
            dsimp [lam]
            nlinarith
          have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
          have h1_rhs :
              w ⬝ᵥ (((lam - 1) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)) *ᵥ w) =
              (lam - 1) * (w ⬝ᵥ w) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
          have h2_lhs : w ⬝ᵥ ((ν_tilde⁻¹ • (Cᵀ * C)) *ᵥ w) =
              ν_tilde⁻¹ * ((C *ᵥ w) ⬝ᵥ (C *ᵥ w)) := by
            have hq := quadForm_conjTranspose_mul_mul (1 : Matrix (Fin r) (Fin r) ℝ) C w
            simp only [quadForm_def, Matrix.mul_one, Matrix.one_mulVec] at hq
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hq]
          rw [show star w = w from rfl, Matrix.sub_mulVec, dotProduct_sub]
          dsimp [C] at h2_lhs hCw_sq hsum_le
          have hb1 := mul_le_mul_of_nonneg_right hsum_le hw_nn
          have hb2 := mul_le_mul_of_nonneg_left hCw_sq (inv_pos.mpr hν_tilde_pos).le
          linarith
      have hdecomp :
          P_hat k - ν_tilde⁻¹ • ((clConstrMat (sys k) 0 i)ᵀ * clConstrMat (sys k) 0 i) =
          (lam • (P_base k - 1) +
            ((lam - 1) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) -
              ν_tilde⁻¹ • ((clConstrMat (sys k) 0 i)ᵀ * clConstrMat (sys k) 0 i))) +
            (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) := by
        dsimp [P_hat]
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        ring
      rw [hdecomp]
      have hpsd1 : (lam • (P_base k - 1)).PosSemidef :=
        (Matrix.le_iff.mp hge1).smul hlam_pos.le
      have hpsd2 : ((lam - 1) • (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) -
          ν_tilde⁻¹ • ((clConstrMat (sys k) 0 i)ᵀ * clConstrMat (sys k) 0 i)).PosSemidef :=
        Matrix.le_iff.mp hbound_C
      exact Matrix.PosDef.posSemidef_add (hpsd1.add hpsd2) Matrix.PosDef.one
    have hschur_pos :
        (P_hat_tilde k - (tildeClConstrMat (sys k) (P_hat_tilde k) (K_hat_tilde k) i)ᵀ * R⁻¹ *
          tildeClConstrMat (sys k) (P_hat_tilde k) (K_hat_tilde k) i).PosDef := by
      have hPP_base : lam • (P_hat_tilde k * P_base k * P_hat_tilde k) = P_hat_tilde k := by
        simpa [P_hat, Matrix.mul_smul, Matrix.smul_mul] using hPP
      have heq :
          P_hat_tilde k - (tildeClConstrMat (sys k) (P_hat_tilde k) (K_hat_tilde k) i)ᵀ * R⁻¹ *
            tildeClConstrMat (sys k) (P_hat_tilde k) (K_hat_tilde k) i =
          (P_hat_tilde k)ᵀ * (P_hat k - ν_tilde⁻¹ • ((clConstrMat (sys k) 0 i)ᵀ *
            clConstrMat (sys k) 0 i)) * P_hat_tilde k := by
        rw [hR_inv, hC_rel, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          hP_hat_tilde_k_symm, hPP_base]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [heq]
      exact (IsUnit.posDef_transpose_mul_self_iff (hP_hat_tilde_posDef k).isUnit).mpr hstrict_con
    rw [linearConstraintMatrix_def]
    exact posDef_fromBlocks_of_schur₂₂ hR_posDef hschur_pos

/-- Convex combination of the rank-one trajectory candidate and the backward-Riccati strict
Lyapunov perturbation producing a strictly feasible SDP solution from any valid scalar sequence
`(c_k)` (`main.tex:1060-1168`). -/
theorem exists_strictly_feasible_from_c_seq
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (u : ℕ → Fin m → ℝ) (c : ℕ → ℝ) (ν_tilde : ℝ)
    (hc_pos : ∀ j, 0 < c j) (hν_tilde_pos : 0 < ν_tilde)
    (hc_diss : ∀ k < N, c (k + 1) + nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k ≤ c k)
    (hc_constr : ∀ k < N, ∀ i : Fin s,
      ν_tilde⁻¹ * (nominalConstrOut sys x₀ u k i ⬝ᵥ nominalConstrOut sys x₀ u k i) ≤ c k)
    (hc0_lt : c 0 * ν_tilde < 1)
    (hcN_ge : quadForm Pf (augVec (nominalState sys x₀ u N)) ≤ c N) :
    ∃ (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
      (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
      (Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      (∀ k ≤ N, (P_tilde k).PosDef) ∧
      (∀ k < N, (linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k)).PosDef) ∧
      (linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde).PosDef ∧
      Z.trace < ν_tilde ∧
      (Pf⁻¹ - P_tilde N).PosDef ∧
      (∀ k < N, ∀ i : Fin s,
        (linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i).PosDef) := by
  obtain ⟨P0_cand, K0_cand, Z0_cand, hP0_cand_psd, hcost0_psd, hinit0_psd,
    hZ0_trace, hterm0_psd, hconstr0_psd⟩ :=
    rankOne_candidate_feasible sys x₀ hPf N u c ν_tilde hc_pos hν_tilde_pos
      hc_diss hc_constr hc0_lt hcN_ge
  obtain ⟨P_hat_tilde, K_hat_tilde, Z_hat, hP_hat_tilde_posDef, hcost_hat_posDef,
    hinit_hat_posDef, hterm_hat_posDef, hconstr_hat_posDef⟩ :=
    backward_perturbation_strict sys x₀ hPf N hν_tilde_pos
  let gap : ℝ := ν_tilde - Z0_cand.trace
  have hgap_pos : 0 < gap := sub_pos.mpr hZ0_trace
  let denom : ℝ := 2 * (|Z_hat.trace - Z0_cand.trace| + 1)
  have hdenom_pos : 0 < denom := by positivity
  let α : ℝ := min (1 / 2) (gap / denom)
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hgap_pos hdenom_pos)
  have hα_lt_one : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt_one
  let P_α : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    fun k ↦ (1 - α) • P0_cand k + α • P_hat_tilde k
  let K_α : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ :=
    fun k ↦ (1 - α) • K0_cand k + α • K_hat_tilde k
  let Z_α : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    (1 - α) • Z0_cand + α • Z_hat
  refine ⟨P_α, K_α, Z_α, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    exact Matrix.PosDef.posSemidef_add
      ((hP0_cand_psd k).smul h1α_pos.le) ((hP_hat_tilde_posDef k).smul hα_pos)
  · intro k hk
    have hlin : linearCostMatrix (sys k) (P_α k) (P_α (k + 1)) (K_α k) =
        (1 - α) • linearCostMatrix (sys k) (P0_cand k) (P0_cand (k + 1)) (K0_cand k) +
          α • linearCostMatrix (sys k) (P_hat_tilde k) (P_hat_tilde (k + 1)) (K_hat_tilde k) := by
      have hmul_α : ∀ a b : ℝ, a * (α * b) = α * (a * b) := fun a b ↦ by ring
      ext (((a1 | a2) | a3) | (a4 | a5)) (((b1 | b2) | b3) | (b4 | b5)) <;>
        simp only [P_α, K_α, linearCostMatrix_def, linearCostOffDiag_def,
          tildeClStateMat_def, tildeClPerfMat_def,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
          Matrix.transpose_apply, Matrix.zero_apply, Matrix.one_apply,
          Matrix.mul_apply, Fintype.sum_sum_type, smul_eq_mul,
          mul_add, mul_sub, sub_mul, one_mul, hmul_α,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] <;>
        ring
    rw [hlin]
    exact Matrix.PosDef.posSemidef_add
      ((hcost0_psd k hk).smul h1α_pos.le) ((hcost_hat_posDef k hk).smul hα_pos)
  · have hlin : linearInitialMatrix x₀ (P_α 0) Z_α ν_tilde =
        (1 - α) • linearInitialMatrix x₀ (P0_cand 0) Z0_cand ν_tilde +
          α • linearInitialMatrix x₀ (P_hat_tilde 0) Z_hat ν_tilde := by
      ext (a1 | a2) (b1 | b2) <;> simp [P_α, Z_α, linearInitialMatrix_def] <;> ring
    rw [hlin]
    exact Matrix.PosDef.posSemidef_add (hinit0_psd.smul h1α_pos.le) (hinit_hat_posDef.smul hα_pos)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hdiff : Z_α.trace - Z0_cand.trace = α * (Z_hat.trace - Z0_cand.trace) := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
    have habs : α * (Z_hat.trace - Z0_cand.trace) ≤ α * |Z_hat.trace - Z0_cand.trace| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hα_pos.le
    have hmul_le : α * |Z_hat.trace - Z0_cand.trace| < gap := by
      have h1 : α * denom ≤ gap := (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
      have h2 : |Z_hat.trace - Z0_cand.trace| < denom := by
        have := abs_nonneg (Z_hat.trace - Z0_cand.trace); dsimp [denom]; linarith
      nlinarith
    linarith
  · have hlin : Pf⁻¹ - P_α N = (1 - α) • (Pf⁻¹ - P0_cand N) + α • (Pf⁻¹ - P_hat_tilde N) := by
      ext a b; simp [P_α]; ring
    rw [hlin]
    exact Matrix.PosDef.posSemidef_add (hterm0_psd.smul h1α_pos.le) (hterm_hat_posDef.smul hα_pos)
  · intro k hk i
    have hlin : linearConstraintMatrix (sys k) (P_α k) (K_α k) ν_tilde i =
        (1 - α) • linearConstraintMatrix (sys k) (P0_cand k) (K0_cand k) ν_tilde i +
          α • linearConstraintMatrix (sys k) (P_hat_tilde k) (K_hat_tilde k) ν_tilde i := by
      have hmul_α : ∀ a b : ℝ, a * (α * b) = α * (a * b) := fun a b ↦ by ring
      ext ((a1 | a2) | a3) ((b1 | b2) | b3) <;>
        simp only [P_α, K_α, linearConstraintMatrix_def, tildeClConstrMat_def,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Fintype.sum_sum_type, smul_eq_mul,
          mul_add, mul_sub, sub_mul, one_mul, hmul_α,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] <;>
        ring
    rw [hlin]
    exact Matrix.PosDef.posSemidef_add
      ((hconstr0_psd k hk i).smul h1α_pos.le) ((hconstr_hat_posDef k hk i).smul hα_pos)

/-- **Theorem 2.4 (`thm:losslessCase`, Appendix A)**:
For `Pf.PosDef`, the open-loop finite-horizon problem Eq. (3) admits a strictly feasible
input sequence if and only if the convexified SDP Eq. (8) is strictly feasible. -/
theorem thm_lossless_case (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ) :
    (∃ u : ℕ → Fin m → ℝ, IsNominalStrictlyFeasible sys x₀ N u) ↔
      IsRelaxedNominalStrictlyFeasible sys x₀ Pf N := by
  refine ⟨?_, ?_⟩
  · -- Forward direction: strictly feasible open-loop trajectory → strictly feasible SDP relaxation
    rintro ⟨u, hu_strict⟩
    let x := nominalState sys x₀ u
    let y := nominalPerfOut sys x₀ u
    let v := nominalConstrOut sys x₀ u
    let z : ℕ → Unit ⊕ Fin n → ℝ := fun k ↦ augVec (x k)
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        ∀ k < N, ∀ i : Fin s, v k i ⬝ᵥ v k i ≤ 1 - ε := by
      by_cases h_empty : IsEmpty (Fin N × Fin s)
      · refine ⟨1 / 2, by norm_num, by norm_num, fun k hk i ↦ ?_⟩
        exact False.elim (h_empty.false (⟨k, hk⟩, i))
      · rw [not_isEmpty_iff] at h_empty
        let S_pairs : Finset (Fin N × Fin s) := Finset.univ
        have hS_ne : S_pairs.Nonempty := Finset.univ_nonempty
        let m_max : ℝ := S_pairs.sup' hS_ne fun p0 ↦ v p0.1.1 p0.2 ⬝ᵥ v p0.1.1 p0.2
        have hm_lt : m_max < 1 := by
          rw [Finset.sup'_lt_iff]
          intro p0 _
          exact hu_strict p0.1.1 p0.1.2 p0.2
        have hm_nonneg : 0 ≤ m_max := by
          obtain ⟨p0, hp0⟩ := hS_ne
          exact le_trans (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
            (Finset.le_sup' (fun q0 : Fin N × Fin s ↦ v q0.1.1 q0.2 ⬝ᵥ v q0.1.1 q0.2) hp0)
        refine ⟨(1 - m_max) / 2, by linarith, by linarith, fun k hk i ↦ ?_⟩
        have hle : v k i ⬝ᵥ v k i ≤ m_max :=
          Finset.le_sup' (fun q0 : Fin N × Fin s ↦ v q0.1.1 q0.2 ⬝ᵥ v q0.1.1 q0.2)
            (Finset.mem_univ (⟨k, hk⟩, i))
        linarith
    obtain ⟨ε, hε_pos, hε_lt, hv_eps⟩ := hε_exists
    let SY : ℝ := ∑ k ∈ Finset.range N, y k ⬝ᵥ y k
    have hSY_nonneg : 0 ≤ SY :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hPf_zN_pos : 0 < quadForm Pf (z N) := by
      rw [quadForm_def]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hPf).2 (augVec_ne_zero (x N))
    let M0 : ℝ := max (ε⁻¹ * SY) (quadForm Pf (z N)) + ε⁻¹ + 1
    have hM0_gt_Pf : quadForm Pf (z N) < M0 := by
      have h1 : quadForm Pf (z N) ≤ max (ε⁻¹ * SY) (quadForm Pf (z N)) := le_max_right _ _
      have h2 : 0 < ε⁻¹ := inv_pos.mpr hε_pos
      linarith
    have hM0_pos : 0 < M0 := lt_trans hPf_zN_pos hM0_gt_Pf
    let c : ℕ → ℝ := fun j ↦ (∑ k ∈ Finset.Ico j N, y k ⬝ᵥ y k) + 2 * M0
    have hc_pos : ∀ j, 0 < c j := by
      intro j
      have hs : 0 ≤ ∑ k ∈ Finset.Ico j N, y k ⬝ᵥ y k :=
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _
      dsimp [c]
      linarith
    have hc_ge_2M0 : ∀ j, 2 * M0 ≤ c j := by
      intro j
      have hs : 0 ≤ ∑ k ∈ Finset.Ico j N, y k ⬝ᵥ y k :=
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _
      dsimp [c]
      linarith
    have hc_diss : ∀ k < N, c (k + 1) + y k ⬝ᵥ y k ≤ c k := by
      intro k hk
      have hico : Finset.Ico k N = insert k (Finset.Ico (k + 1) N) := by
        ext a
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      dsimp [c]
      rw [hico, Finset.sum_insert (by simp)]
      linarith
    let ν_tilde : ℝ := (c 0 + 1)⁻¹
    have hc0_add_pos : 0 < c 0 + 1 := by linarith [hc_pos 0]
    have hν_tilde_pos : 0 < ν_tilde := inv_pos.mpr hc0_add_pos
    have hc_constr : ∀ k < N, ∀ i : Fin s, ν_tilde⁻¹ * (v k i ⬝ᵥ v k i) ≤ c k := by
      intro k hk i
      have hν_inv : ν_tilde⁻¹ = c 0 + 1 := inv_inv (c 0 + 1)
      rw [hν_inv]
      have h1 : (c 0 + 1) * (v k i ⬝ᵥ v k i) ≤ (c 0 + 1) * (1 - ε) :=
        mul_le_mul_of_nonneg_left (hv_eps k hk i) hc0_add_pos.le
      have hc0_eq : c 0 = SY + 2 * M0 := by
        simp [c, SY, Nat.Ico_zero_eq_range]
      have h2 : (c 0 + 1) * (1 - ε) ≤ 2 * M0 := by
        rw [hc0_eq]
        have hεM : SY + 1 + ε * M0 ≤ ε * (2 * M0) := by
          have hmul : ε * (ε⁻¹ * SY + ε⁻¹ + 1) ≤ ε * M0 := by
            apply mul_le_mul_of_nonneg_left _ hε_pos.le
            have hmax : ε⁻¹ * SY ≤ max (ε⁻¹ * SY) (quadForm Pf (z N)) := le_max_left _ _
            dsimp [M0]
            linarith
          have hsimpl : ε * (ε⁻¹ * SY + ε⁻¹ + 1) = SY + 1 + ε := by
            field_simp [hε_pos.ne']
          linarith
        nlinarith
      linarith [hc_ge_2M0 k]
    have hc0_lt : c 0 * ν_tilde < 1 := by
      dsimp [ν_tilde]
      rw [← div_eq_mul_inv, div_lt_one hc0_add_pos]
      linarith
    obtain ⟨P_α, K_α, Z_α, hP, hcost, hinit, hZtr, hterm, hconstr⟩ :=
      exists_strictly_feasible_from_c_seq sys x₀ hPf N u c ν_tilde hc_pos hν_tilde_pos
        hc_diss hc_constr hc0_lt (by linarith [hc_ge_2M0 N])
    exact ⟨P_α, K_α, ν_tilde, Z_α, hν_tilde_pos, hP, hcost, hinit, hZtr, hterm, hconstr⟩
  · -- Reverse direction: strictly feasible SDP relaxation → strictly feasible open-loop policy
    rintro ⟨P_tilde, K_tilde, ν_tilde, Z, hν_tilde, hP_tilde, hcost, hinit, hZtr, hterm, hconstr⟩
    let P : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := fun k ↦ (P_tilde k)⁻¹
    let K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ := fun k ↦ K_tilde k * P k
    let ν : ℝ := ν_tilde⁻¹
    have hν_pos : 0 < ν := inv_pos.mpr hν_tilde
    have hP_symm : ∀ k ≤ N, (P k).IsSymm := fun k hk ↦ (hP_tilde k hk).inv.1.eq
    have hPf_symm : Pf.IsSymm := hPf.1.eq
    have hbell : ∀ k < N, bellmanLMI (sys k) (P k) (P (k + 1)) (K k) := by
      intro k hk
      have hthm := thm_peak_gain_controller_synthesis (sys k)
        (hP_tilde k (Nat.le_of_lt hk)) (hP_tilde (k + 1) (Nat.succ_le_of_lt hk))
        (hP_tilde N (le_refl N)) hPf (K_tilde k) hν_tilde x₀
      exact hthm.1.mpr (Matrix.le_iff.mpr (by simpa using (hcost k hk).posSemidef))
    have hinit' : initialLMI (P 0) x₀ ν := by
      have hthm := thm_peak_gain_controller_synthesis (sys 0)
        (hP_tilde 0 (Nat.zero_le N)) (hP_tilde 0 (Nat.zero_le N))
        (hP_tilde N (le_refl N)) hPf (K_tilde 0) hν_tilde x₀
      exact hthm.2.1.mpr ⟨Z, Matrix.le_iff.mpr (by simpa using hinit.posSemidef), hZtr.le⟩
    have hterm' : terminalLMI (P N) Pf := by
      have hthm := thm_peak_gain_controller_synthesis (sys 0)
        (hP_tilde N (le_refl N)) (hP_tilde N (le_refl N))
        (hP_tilde N (le_refl N)) hPf (K_tilde 0) hν_tilde x₀
      exact hthm.2.2.1.mpr (Matrix.le_iff.mpr hterm.posSemidef)
    have hconstr' : ∀ k < N, constraintLMI (sys k) (P k) (K k) ν := by
      intro k hk
      have hthm := thm_peak_gain_controller_synthesis (sys k)
        (hP_tilde k (Nat.le_of_lt hk)) (hP_tilde k (Nat.le_of_lt hk))
        (hP_tilde N (le_refl N)) hPf (K_tilde k) hν_tilde x₀
      exact hthm.2.2.2.mpr fun i ↦
        Matrix.le_iff.mpr (by simpa using (hconstr k hk i).posSemidef)
    let u : ℕ → Fin m → ℝ := fun k ↦ K k *ᵥ augVec (closedLoopState sys x₀ K k)
    have hcl := nominal_closedLoop_performance_and_feasibility sys x₀ hPf_symm N P hP_symm
      K hν_pos hbell hinit' hterm' hconstr'
    refine ⟨u, fun k hk i ↦ ?_⟩
    have hx_eq : ∀ j, nominalState sys x₀ u j = closedLoopState sys x₀ K j := by
      intro j
      induction j with
      | zero => rw [nominalState_zero, closedLoopState_zero]
      | succ j ih =>
        rw [nominalState_succ, ih, closedLoopState_succ, clStateMat_mulVec_augVec]
    have hV_le : lyapEval (P k) (nominalState sys x₀ u k) ≤ ν := by
      have hdec : ∀ j < N,
          lyapEval (P (j + 1)) (nominalState sys x₀ u (j + 1)) +
            (nominalPerfOut sys x₀ u j ⬝ᵥ nominalPerfOut sys x₀ u j) ≤
          lyapEval (P j) (nominalState sys x₀ u j) := by
        intro j hj
        have hp1 := (prop_preliminary_inequalities (sys j) (P 0) (hP_symm j (Nat.le_of_lt hj))
          (hP_symm (j + 1) (Nat.succ_le_of_lt hj)) (hP_symm N (le_refl N)) hPf_symm
          (K j) x₀ hν_pos).1.mp (hbell j hj)
        have hu_j : u j = K j *ᵥ augVec (nominalState sys x₀ u j) := by
          dsimp [u]
          rw [hx_eq j]
        have hstep : nominalState sys x₀ u (j + 1) =
            clStateMat (sys j) (K j) *ᵥ augVec (nominalState sys x₀ u j) := by
          rw [nominalState_succ, clStateMat_mulVec_augVec, hu_j]
        have hy_step : nominalPerfOut sys x₀ u j =
            clPerfMat (sys j) (K j) *ᵥ augVec (nominalState sys x₀ u j) := by
          rw [nominalPerfOut_def, clPerfMat_mulVec_augVec, hu_j]
        rw [hstep, hy_step]
        exact hp1 (nominalState sys x₀ u j)
      have hk_le : k ≤ N := Nat.le_of_lt hk
      induction k with
      | zero =>
        rw [nominalState_zero]
        exact (prop_preliminary_inequalities (sys 0) (P 0) (hP_symm 0 (Nat.zero_le N))
          (hP_symm 0 (Nat.zero_le N)) (hP_symm N (le_refl N)) hPf_symm
          (K 0) x₀ hν_pos).2.1.mp hinit'
      | succ j ih =>
        have hj_lt : j < N := Nat.lt_of_succ_le hk_le
        have hy_nn : 0 ≤ nominalPerfOut sys x₀ u j ⬝ᵥ nominalPerfOut sys x₀ u j :=
          Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _
        linarith [ih hj_lt (Nat.le_of_lt hj_lt), hdec j hj_lt]
    let zk : Unit ⊕ Fin n → ℝ := augVec (nominalState sys x₀ u k)
    let vk : Fin r → ℝ := nominalConstrOut sys x₀ u k i
    have hvk_eq : vk = clConstrMat (sys k) (K k) i *ᵥ zk := by
      have hu_k : u k = K k *ᵥ zk := by
        dsimp [u, zk]
        rw [hx_eq k]
      rw [show vk = nominalConstrOut sys x₀ u k i from rfl, nominalConstrOut_def,
        clConstrMat_mulVec_augVec, hu_k]
    let w : (Unit ⊕ Fin n) ⊕ Fin r → ℝ := Sum.elim (P k *ᵥ zk) (-(ν • vk))
    have hw0 : w ≠ 0 := by
      intro hw0
      have hPk_det : IsUnit (P k).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hP_tilde k (Nat.le_of_lt hk)).inv.isUnit
      have hPz0 : P k *ᵥ zk = 0 := funext fun a ↦ congrFun hw0 (Sum.inl a)
      have hz0 : zk = 0 :=
        (Matrix.mulVec_injective_of_det_ne_zero hPk_det.ne_zero)
          (hPz0.trans (Matrix.mulVec_zero _).symm)
      exact augVec_ne_zero (nominalState sys x₀ u k) hz0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hconstr k hk i)).2 hw0
    have hPt_det : IsUnit (P_tilde k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hP_tilde k (Nat.le_of_lt hk)).isUnit
    have hPtP : P_tilde k *ᵥ (P k *ᵥ zk) = zk := by
      rw [Matrix.mulVec_mulVec, show P k = (P_tilde k)⁻¹ from rfl,
        Matrix.mul_nonsing_inv _ hPt_det, Matrix.one_mulVec]
    have hC_rel : tildeClConstrMat (sys k) (P_tilde k) (K_tilde k) i *ᵥ (P k *ᵥ zk) = vk := by
      have hKP : K k * P_tilde k = K_tilde k := by
        rw [show K k = K_tilde k * (P_tilde k)⁻¹ from rfl, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hPt_det, Matrix.mul_one]
      rw [← hKP, ← clConstrMat_mul_P_tilde, ← Matrix.mulVec_mulVec, hPtP, hvk_eq]
    have hquad_val :
        star w ⬝ᵥ (linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i *ᵥ w) =
        lyapEval (P k) (nominalState sys x₀ u k) - ν * (vk ⬝ᵥ vk) := by
      have h1 : (P k *ᵥ zk) ⬝ᵥ (P_tilde k *ᵥ (P k *ᵥ zk)) =
          lyapEval (P k) (nominalState sys x₀ u k) := by
        rw [hPtP, dotProduct_comm, lyapEval_def, quadForm_def]
      have h21 :
          (-(ν • vk)) ⬝ᵥ (tildeClConstrMat (sys k) (P_tilde k) (K_tilde k) i *ᵥ (P k *ᵥ zk)) =
          -(ν * (vk ⬝ᵥ vk)) := by
        rw [hC_rel, neg_dotProduct, smul_dotProduct, smul_eq_mul]
      have h12 :
          (P k *ᵥ zk) ⬝ᵥ ((tildeClConstrMat (sys k) (P_tilde k) (K_tilde k) i)ᵀ *ᵥ (-(ν • vk))) =
          -(ν * (vk ⬝ᵥ vk)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm, h21]
      have h22 : (-(ν • vk)) ⬝ᵥ ((ν_tilde • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ (-(ν • vk))) =
          ν * (vk ⬝ᵥ vk) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg,
          neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hνν : -(ν_tilde * (ν * -(ν * (vk ⬝ᵥ vk)))) = ν * (vk ⬝ᵥ vk) := by
          dsimp [ν]
          field_simp [hν_tilde.ne']
        exact hνν
      simp only [w, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, linearConstraintMatrix_def, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, mul_add, add_mul, Finset.sum_add_distrib] at h1 h21 h12 h22 ⊢
      linarith
    rw [hquad_val] at hpos
    nlinarith

end AppendixA

end Papers.arxiv_2310_11404

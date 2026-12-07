module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oussama Sifour, Soulaimane Berkane,
   Abdelhamid Tayebi, "Modeling of Four-Winged Micro Ornithopters Inspired by Dragonflies",
   arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03187.FullModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Passivity and Energy Balance of the Full 18-DOF Ornithopter Model

Formalizes the structural skew-symmetry / passivity identity
$\xi^\top (\dot{\mathbf{C}}(\mathfrak{g}, \xi) - 2 \mathbf{D}(\mathfrak{g}, \xi)) \xi = 0$
and the instantaneous mechanical energy balance
$\frac{d}{dt}(T + U) = \xi^\top F_{\mathrm{ext}}$ for both the paper and physical full dynamical
models of `arXiv:2301.03187v2`, proved under standard Lean axioms:

- **Structural passivity**: `passivity_quadForm`.
- **Potential & mechanical energy balance**: `hasDerivAt_totalPotentialEnergy`,
  `hasDerivAt_totalMechanicalEnergy`, `hasDerivAt_totalMechanicalEnergy_paper`,
  `hasDerivAt_totalMechanicalEnergy_phys`.
- **Witness**: `passivity_nonidentity_witness`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Structural Passivity (`\dot{C} - 2D` Quadratic Form) -/

section PassivityAndEnergyBalance

private lemma dotProduct_cross_eq (a b c : Fin 3 → ℝ) : a ⬝ᵥ (b ⨯₃ c) = (c ⨯₃ a) ⬝ᵥ b := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma dotProduct_mat_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma add_cross3 (x y z : Fin 3 → ℝ) : (x + y) ⨯₃ z = x ⨯₃ z + y ⨯₃ z := by
  rw [← TauCeti.crossProductMatrix_mulVec, ← TauCeti.crossProductMatrix_mulVec,
    ← TauCeti.crossProductMatrix_mulVec, map_add, Matrix.add_mulVec]

private lemma passivity_wing_contrib (AB Ai J : Matrix (Fin 3) (Fin 3) ℝ)
    (hJ : Jᵀ = J) (μ κ v ΩB Ωi : Fin 3 → ℝ) (m : ℝ) :
    let μhat := crossProductMatrix ℝ μ; let κhat := crossProductMatrix ℝ κ
    let Aκhat := crossProductMatrix ℝ (Ai *ᵥ κ)
    let AΩκhat := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ κ))
    let ΩBhat := crossProductMatrix ℝ ΩB; let Ωhat := crossProductMatrix ℝ Ωi
    v ⬝ᵥ ((-(m • (AB * ΩBhat * (μhat + Aκhat))) - m • (AB * AΩκhat)) *ᵥ ΩB) +
      v ⬝ᵥ ((-(m • (AB * (ΩBhat * Ai + Ai * Ωhat) * κhat))) *ᵥ Ωi) +
      ΩB ⬝ᵥ ((m • (AΩκhat * ABᵀ) - m • ((μhat + Aκhat) * ΩBhat * ABᵀ)) *ᵥ v) +
      ΩB ⬝ᵥ ((Ai * Ωhat * J * Aiᵀ - Ai * J * Ωhat * Aiᵀ -
        m • (μhat * AΩκhat + AΩκhat * μhat)) *ᵥ ΩB) +
      ΩB ⬝ᵥ ((Ai * Ωhat * J - m • (μhat * Ai * Ωhat * κhat)) *ᵥ Ωi) +
      Ωi ⬝ᵥ ((-(m • (κhat * (Ωhat * Aiᵀ + Aiᵀ * ΩBhat) * ABᵀ))) *ᵥ v) +
      Ωi ⬝ᵥ ((-(J * Ωhat * Aiᵀ) + m • (κhat * Ωhat * Aiᵀ * μhat)) *ᵥ ΩB) +
      2 * (ΩB ⬝ᵥ (m • ((μhat *ᵥ ΩB + Aκhat *ᵥ ΩB + (Ai * κhat) *ᵥ Ωi) ⨯₃ (ABᵀ *ᵥ v))) +
        Ωi ⬝ᵥ ((Aiᵀ *ᵥ ΩB) ⨯₃ (J *ᵥ (Aiᵀ *ᵥ ΩB)) + (Aiᵀ *ᵥ ΩB) ⨯₃ (J *ᵥ Ωi) +
          m • ((κhat *ᵥ Ωi) ⨯₃ (Aiᵀ *ᵥ (ABᵀ *ᵥ v))) +
          m • (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ (ABᵀ *ᵥ v)))) +
          m • (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ μ)))) +
          m • ((κhat *ᵥ Ωi) ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ μ))))) = 0 := by
  intro μhat κhat Aκhat AΩκhat ΩBhat Ωhat
  set vB := ABᵀ *ᵥ v; set wB := Aiᵀ *ᵥ ΩB; set wv := Aiᵀ *ᵥ vB
  have hJ_dot : ∀ x y, x ⬝ᵥ (J *ᵥ y) = y ⬝ᵥ (J *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mat_mulVec, hJ, dotProduct_comm]
  have hμT : μhatᵀ = -μhat := TauCeti.transpose_crossProductMatrix _
  have hκT : κhatᵀ = -κhat := TauCeti.transpose_crossProductMatrix _
  have hAκT : Aκhatᵀ = -Aκhat := TauCeti.transpose_crossProductMatrix _
  have hAΩκT : AΩκhatᵀ = -AΩκhat := TauCeti.transpose_crossProductMatrix _
  have hΩBT : ΩBhatᵀ = -ΩBhat := TauCeti.transpose_crossProductMatrix _
  have hΩT : Ωhatᵀ = -Ωhat := TauCeti.transpose_crossProductMatrix _
  have hrot : ΩB ⬝ᵥ ((Ai * Ωhat * J * Aiᵀ - Ai * J * Ωhat * Aiᵀ) *ᵥ ΩB) +
      ΩB ⬝ᵥ ((Ai * Ωhat * J) *ᵥ Ωi) + Ωi ⬝ᵥ ((-(J * Ωhat * Aiᵀ)) *ᵥ ΩB) +
      2 * (Ωi ⬝ᵥ (wB ⨯₃ (J *ᵥ wB) + wB ⨯₃ (J *ᵥ Ωi))) = 0 := by
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg,
      dotProduct_add, ← Matrix.mulVec_mulVec]
    rw [dotProduct_mat_mulVec Ai, dotProduct_mat_mulVec Ai, dotProduct_mat_mulVec Ai,
      show Ωhat *ᵥ (J *ᵥ wB) = Ωi ⨯₃ (J *ᵥ wB) from TauCeti.crossProductMatrix_mulVec _ _,
      show Ωhat *ᵥ wB = Ωi ⨯₃ wB from TauCeti.crossProductMatrix_mulVec _ _,
      show Ωhat *ᵥ (J *ᵥ Ωi) = Ωi ⨯₃ (J *ᵥ Ωi) from TauCeti.crossProductMatrix_mulVec _ _,
      hJ_dot wB (Ωi ⨯₃ wB), hJ_dot Ωi (Ωi ⨯₃ wB)]
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hT_vB : v ⬝ᵥ ((-(m • (AB * ΩBhat * (μhat + Aκhat))) - m • (AB * AΩκhat)) *ᵥ ΩB) +
      v ⬝ᵥ ((-(m • (AB * (ΩBhat * Ai + Ai * Ωhat) * κhat))) *ᵥ Ωi) +
      ΩB ⬝ᵥ ((m • (AΩκhat * ABᵀ) - m • ((μhat + Aκhat) * ΩBhat * ABᵀ)) *ᵥ v) +
      Ωi ⬝ᵥ ((-(m • (κhat * (Ωhat * Aiᵀ + Aiᵀ * ΩBhat) * ABᵀ))) *ᵥ v) +
      2 * (ΩB ⬝ᵥ (m • ((μhat *ᵥ ΩB + Aκhat *ᵥ ΩB + (Ai * κhat) *ᵥ Ωi) ⨯₃ vB)) +
        Ωi ⬝ᵥ (m • ((κhat *ᵥ Ωi) ⨯₃ wv) + m • (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ vB))))) = 0 := by
    have h01_sym : ΩB ⬝ᵥ ((m • (AΩκhat * ABᵀ) - m • ((μhat + Aκhat) * ΩBhat * ABᵀ)) *ᵥ v) =
        v ⬝ᵥ ((-(m • (AB * ΩBhat * (μhat + Aκhat))) - m • (AB * AΩκhat)) *ᵥ ΩB) := by
      rw [dotProduct_mat_mulVec, dotProduct_comm]; congr 2
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_add, Matrix.transpose_transpose, hμT, hAκT, hAΩκT, hΩBT,
        ← neg_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, smul_neg]; abel
    have h0w_sym : Ωi ⬝ᵥ ((-(m • (κhat * (Ωhat * Aiᵀ + Aiᵀ * ΩBhat) * ABᵀ))) *ᵥ v) =
        v ⬝ᵥ ((-(m • (AB * (ΩBhat * Ai + Ai * Ωhat) * κhat))) *ᵥ Ωi) := by
      rw [dotProduct_mat_mulVec, dotProduct_comm]; congr 2
      simp only [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_add, Matrix.transpose_transpose, hκT, hΩT, hΩBT, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
        smul_add, neg_add]; abel
    rw [h01_sym, h0w_sym]
    have hinner : -(vB ⬝ᵥ ((ΩBhat * (μhat + Aκhat)) *ᵥ ΩB)) - vB ⬝ᵥ (AΩκhat *ᵥ ΩB) -
        vB ⬝ᵥ (((ΩBhat * Ai + Ai * Ωhat) * κhat) *ᵥ Ωi) +
        ΩB ⬝ᵥ ((μhat *ᵥ ΩB + Aκhat *ᵥ ΩB + (Ai * κhat) *ᵥ Ωi) ⨯₃ vB) +
        Ωi ⬝ᵥ ((κhat *ᵥ Ωi) ⨯₃ wv) + Ωi ⬝ᵥ (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ vB))) = 0 := by
      have h1 : ∀ u : Fin 3 → ℝ, vB ⬝ᵥ (ΩBhat *ᵥ u) = ΩB ⬝ᵥ (u ⨯₃ vB) := fun u ↦ by
        rw [TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq, dotProduct_comm]
      have h3 : vB ⬝ᵥ ((Ai * Ωhat * κhat) *ᵥ Ωi) = Ωi ⬝ᵥ ((κhat *ᵥ Ωi) ⨯₃ wv) := by
        rw [Matrix.mul_assoc Ai, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec Ai,
          ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq,
          dotProduct_comm]
      have h4 : Ωi ⬝ᵥ (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ vB))) = vB ⬝ᵥ (AΩκhat *ᵥ ΩB) := by
        rw [dotProduct_comm Ωi, ← dotProduct_cross_eq, dotProduct_comm,
          dotProduct_mat_mulVec Aiᵀ, Matrix.transpose_transpose, TauCeti.crossProductMatrix_mulVec]
        exact ((dotProduct_cross_eq _ _ _).trans (dotProduct_comm _ _)).symm
      have h2 : vB ⬝ᵥ (((ΩBhat * Ai + Ai * Ωhat) * κhat) *ᵥ Ωi) =
          ΩB ⬝ᵥ (((Ai * κhat) *ᵥ Ωi) ⨯₃ vB) + Ωi ⬝ᵥ ((κhat *ᵥ Ωi) ⨯₃ wv) := by
        rw [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc ΩBhat,
          ← Matrix.mulVec_mulVec, h1, h3]
      rw [← Matrix.mulVec_mulVec, h1, h2, Matrix.add_mulVec, h4]
      simp_rw [add_cross3, dotProduct_add]; ring
    have ha1 : v ⬝ᵥ ((AB * ΩBhat * (μhat + Aκhat)) *ᵥ ΩB) =
        vB ⬝ᵥ ((ΩBhat * (μhat + Aκhat)) *ᵥ ΩB) := by
      rw [Matrix.mul_assoc AB, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec AB]
    have ha2 : v ⬝ᵥ ((AB * AΩκhat) *ᵥ ΩB) = vB ⬝ᵥ (AΩκhat *ᵥ ΩB) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec AB]
    have ha3 : v ⬝ᵥ ((AB * (ΩBhat * Ai + Ai * Ωhat) * κhat) *ᵥ Ωi) =
        vB ⬝ᵥ (((ΩBhat * Ai + Ai * Ωhat) * κhat) *ᵥ Ωi) := by
      rw [Matrix.mul_assoc AB, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec AB]
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_neg, dotProduct_smul, dotProduct_add, smul_eq_mul, ha1, ha2, ha3]
    linear_combination 2 * m * hinner
  have hT_μκ : ΩB ⬝ᵥ ((-(m • (μhat * AΩκhat + AΩκhat * μhat))) *ᵥ ΩB) +
      ΩB ⬝ᵥ ((-(m • (μhat * Ai * Ωhat * κhat))) *ᵥ Ωi) +
      Ωi ⬝ᵥ ((m • (κhat * Ωhat * Aiᵀ * μhat)) *ᵥ ΩB) +
      2 * (Ωi ⬝ᵥ (m • (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ μ)))) +
        m • ((κhat *ᵥ Ωi) ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ μ))))) = 0 := by
    have h1w_sym : Ωi ⬝ᵥ ((m • (κhat * Ωhat * Aiᵀ * μhat)) *ᵥ ΩB) =
        ΩB ⬝ᵥ ((-(m • (μhat * Ai * Ωhat * κhat))) *ᵥ Ωi) := by
      rw [dotProduct_mat_mulVec, dotProduct_comm]; congr 2
      simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hμT, hκT, hΩT, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, smul_neg]
    have h11_sym : ΩB ⬝ᵥ ((AΩκhat * μhat) *ᵥ ΩB) = ΩB ⬝ᵥ ((μhat * AΩκhat) *ᵥ ΩB) := by
      rw [dotProduct_mat_mulVec, Matrix.transpose_mul, hμT, hAΩκT, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, dotProduct_comm]
    have h11_eq : ΩB ⬝ᵥ ((μhat * AΩκhat) *ᵥ ΩB) =
        Ωi ⬝ᵥ (κ ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ μ)))) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec μhat, hμT, Matrix.neg_mulVec,
        TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
        show -(μ ⨯₃ ΩB) = ΩB ⨯₃ μ by rw [crossProduct_anticomm, neg_neg], dotProduct_cross_eq,
        dotProduct_mat_mulVec Ai, dotProduct_cross_eq, dotProduct_comm]
    have h1w_eq : ΩB ⬝ᵥ ((μhat * Ai * Ωhat * κhat) *ᵥ Ωi) =
        Ωi ⬝ᵥ ((κhat *ᵥ Ωi) ⨯₃ (Aiᵀ *ᵥ (ΩB ⨯₃ μ))) := by
      rw [Matrix.mul_assoc μhat, Matrix.mul_assoc μhat, ← Matrix.mulVec_mulVec,
        dotProduct_mat_mulVec μhat, hμT, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec,
        show -(μ ⨯₃ ΩB) = ΩB ⨯₃ μ by rw [crossProduct_anticomm, neg_neg],
        Matrix.mul_assoc Ai, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec Ai,
        ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq,
        dotProduct_comm]
    rw [h1w_sym]
    simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_neg,
      dotProduct_smul, dotProduct_add, smul_eq_mul, h11_sym, h11_eq, h1w_eq]; ring
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    at hrot hT_vB hT_μκ ⊢
  linear_combination hrot + hT_vB + hT_μκ

private lemma gravityForceBlocks_wing (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (w : Fin 4) :
    gravityForceBlocks p geom cfg ⟨w.val + 2, by omega⟩ =
      (p.wingMass w * p.gravity) • (crossProductMatrix ℝ (geom.kappa w) *ᵥ
        ((cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
          ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 2))) := by
  fin_cases w <;> rfl

/-- **Structural passivity (skew-symmetry of $\dot{\mathbf{C}} - 2\mathbf{D}$ on the diagonal)**:
for every configuration $\mathfrak{g}$, velocity $\xi$, and symmetric wing inertia tensors $J_i$,
$$\xi^\top \bigl(\dot{\mathbf{C}}(\mathfrak{g}, \xi) - 2 \mathbf{D}(\mathfrak{g}, \xi)\bigr) \xi
= 0.$$ -/
theorem passivity_quadForm (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    vel.toVec ⬝ᵥ ((massMatrixDeriv p geom cfg vel -
      (2 : ℝ) • dampingMat p geom cfg vel) *ᵥ vel.toVec) = 0 := by
  have hEL := eulerLagrange_eq_fullModel p geom cfg vel
    { body := ⟨0, 0⟩, wings := ⟨fun _ ↦ 0⟩ } hJ
  have hzero : ({ body := ⟨0, 0⟩, wings := ⟨fun _ ↦ 0⟩ } : MultibodyVelocity).toVec = 0 := by
    ext k; fin_cases k <;> rfl
  rw [hzero, Matrix.mulVec_zero, zero_add, zero_add] at hEL
  have hSv : coriolisSkewMat vel *ᵥ vel.toVec = 0 := by
    have hblk : ∀ br : Fin 6, ∑ j : Fin 6, coriolisSkewBlock vel br j *ᵥ vel.toBlocks j = 0 := by
      intro br; fin_cases br <;>
        simp [Fin.sum_univ_six, coriolisSkewBlock_apply, vel.toBlocks_def,
          TauCeti.crossProductMatrix_mulVec]
    rw [coriolisSkewMat_def, vel.toVec_eq_blockVec3, blockMat3_mulVec]
    ext k; simp only [blockVec3_apply, Pi.zero_apply, hblk]
  have hSC0 : vel.toVec ⬝ᵥ (coriolisSkewMat vel *ᵥ (massMatrix p geom cfg *ᵥ vel.toVec)) = 0 := by
    rw [dotProduct_mat_mulVec (coriolisSkewMat vel), coriolisSkewMat_transpose, Matrix.neg_mulVec,
      neg_dotProduct, hSv, zero_dotProduct, neg_zero]
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  have hD : dampingMat p geom cfg vel *ᵥ vel.toVec =
      massMatrixDeriv p geom cfg vel *ᵥ vel.toVec +
        coriolisSkewMat vel *ᵥ (massMatrix p geom cfg *ᵥ vel.toVec) +
        (blockVec3 ![-((p.totalMass * p.gravity) • stdBasis3 2),
          rowCrossGrad (bodyAttLagrangian p geom cfg vel) AB,
          rowCrossGrad (wingAttLagrangian p geom cfg vel 0) (Ai 0),
          rowCrossGrad (wingAttLagrangian p geom cfg vel 1) (Ai 1),
          rowCrossGrad (wingAttLagrangian p geom cfg vel 2) (Ai 2),
          rowCrossGrad (wingAttLagrangian p geom cfg vel 3) (Ai 3)] +
        gravityForceVec p geom cfg) := by
    dsimp only at hEL; have hsub := congrArg (fun x ↦ x + gravityForceVec p geom cfg) hEL
    rw [sub_add_cancel] at hsub; rw [← hsub]; abel
  have hkey : vel.toVec ⬝ᵥ (massMatrixDeriv p geom cfg vel *ᵥ vel.toVec) +
      2 * (vel.toVec ⬝ᵥ (blockVec3 ![-((p.totalMass * p.gravity) • stdBasis3 2),
          rowCrossGrad (bodyAttLagrangian p geom cfg vel) AB,
          rowCrossGrad (wingAttLagrangian p geom cfg vel 0) (Ai 0),
          rowCrossGrad (wingAttLagrangian p geom cfg vel 1) (Ai 1),
          rowCrossGrad (wingAttLagrangian p geom cfg vel 2) (Ai 2),
          rowCrossGrad (wingAttLagrangian p geom cfg vel 3) (Ai 3)] +
        gravityForceVec p geom cfg)) = 0 := by
    have hm0 : ∀ w : Fin 4, massBlockDeriv p geom cfg vel 0 ⟨w.val + 2, by omega⟩ =
        -(p.wingMass w • (AB * (crossProductMatrix ℝ vel.body.angVel * Ai w +
          Ai w * crossProductMatrix ℝ (vel.wings.wingAngVel w)) *
          crossProductMatrix ℝ (geom.kappa w))) := fun w ↦ by fin_cases w <;> rfl
    have hm1 : ∀ w : Fin 4, massBlockDeriv p geom cfg vel 1 ⟨w.val + 2, by omega⟩ =
        Ai w * crossProductMatrix ℝ (vel.wings.wingAngVel w) * p.wingInertia w -
          p.wingMass w • (crossProductMatrix ℝ (geom.mu w) * Ai w *
            crossProductMatrix ℝ (vel.wings.wingAngVel w) *
            crossProductMatrix ℝ (geom.kappa w)) := fun w ↦ by fin_cases w <;> rfl
    have hmW0 : ∀ w : Fin 4, massBlockDeriv p geom cfg vel ⟨w.val + 2, by omega⟩ 0 =
        -(p.wingMass w • (crossProductMatrix ℝ (geom.kappa w) *
          (crossProductMatrix ℝ (vel.wings.wingAngVel w) * (Ai w)ᵀ +
            (Ai w)ᵀ * crossProductMatrix ℝ vel.body.angVel) * ABᵀ)) := fun w ↦ by
      fin_cases w <;> rfl
    have hmW1 : ∀ w : Fin 4, massBlockDeriv p geom cfg vel ⟨w.val + 2, by omega⟩ 1 =
        -(p.wingInertia w * crossProductMatrix ℝ (vel.wings.wingAngVel w) * (Ai w)ᵀ) +
          p.wingMass w • (crossProductMatrix ℝ (geom.kappa w) *
            crossProductMatrix ℝ (vel.wings.wingAngVel w) * (Ai w)ᵀ *
            crossProductMatrix ℝ (geom.mu w)) := fun w ↦ by fin_cases w <;> rfl
    rw [vel.toVec_eq_blockVec3, massMatrixDeriv_def, blockMat3_mulVec, dotProduct_blockVec3,
      gravityForceVec_def, ← blockVec3_add, dotProduct_blockVec3]
    simp only [Fin.sum_univ_six, Fin.isValue, vel.toBlocks_def, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show gravityForceBlocks p geom cfg 2 = _ from gravityForceBlocks_wing p geom cfg 0,
      show gravityForceBlocks p geom cfg 3 = _ from gravityForceBlocks_wing p geom cfg 1,
      show gravityForceBlocks p geom cfg 4 = _ from gravityForceBlocks_wing p geom cfg 2,
      show gravityForceBlocks p geom cfg 5 = _ from gravityForceBlocks_wing p geom cfg 3,
      show massBlockDeriv p geom cfg vel 0 2 = _ from hm0 0,
      show massBlockDeriv p geom cfg vel 0 3 = _ from hm0 1,
      show massBlockDeriv p geom cfg vel 0 4 = _ from hm0 2,
      show massBlockDeriv p geom cfg vel 0 5 = _ from hm0 3,
      show massBlockDeriv p geom cfg vel 1 2 = _ from hm1 0,
      show massBlockDeriv p geom cfg vel 1 3 = _ from hm1 1,
      show massBlockDeriv p geom cfg vel 1 4 = _ from hm1 2,
      show massBlockDeriv p geom cfg vel 1 5 = _ from hm1 3,
      show massBlockDeriv p geom cfg vel 2 0 = _ from hmW0 0,
      show massBlockDeriv p geom cfg vel 3 0 = _ from hmW0 1,
      show massBlockDeriv p geom cfg vel 4 0 = _ from hmW0 2,
      show massBlockDeriv p geom cfg vel 5 0 = _ from hmW0 3,
      show massBlockDeriv p geom cfg vel 2 1 = _ from hmW1 0,
      show massBlockDeriv p geom cfg vel 3 1 = _ from hmW1 1,
      show massBlockDeriv p geom cfg vel 4 1 = _ from hmW1 2,
      show massBlockDeriv p geom cfg vel 5 1 = _ from hmW1 3]
    simp only [massBlockDeriv_apply, gravityForceBlocks_apply, Matrix.zero_mulVec, dotProduct_zero,
      zero_add, add_zero, neg_add_cancel]
    rw [rowCrossGrad_bodyAttLagrangian,
      rowCrossGrad_wingAttLagrangian p geom cfg vel 0 (hJ 0),
      rowCrossGrad_wingAttLagrangian p geom cfg vel 1 (hJ 1),
      rowCrossGrad_wingAttLagrangian p geom cfg vel 2 (hJ 2),
      rowCrossGrad_wingAttLagrangian p geom cfg vel 3 (hJ 3)]
    simp only [sub_add_cancel, Fin.sum_univ_four, dotProduct_add]
    have hsum : ∀ w : Fin 4, _ = (0 : ℝ) := fun w ↦ passivity_wing_contrib AB (Ai w)
      (p.wingInertia w) (hJ w) (geom.mu w) (geom.kappa w) vel.body.linVel vel.body.angVel
      (vel.wings.wingAngVel w) (p.wingMass w)
    have h0 := hsum 0; have h1 := hsum 1; have h2 := hsum 2; have h3 := hsum 3
    simp only [Matrix.add_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0 h1 h2 h3 ⊢
    dsimp only [AB, Ai] at h0 h1 h2 h3 ⊢; linear_combination h0 + h1 + h2 + h3
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hD,
    dotProduct_add, dotProduct_add, hSC0]
  linear_combination -hkey

/-! ### 2. Potential and Mechanical Energy Balance -/

/-- Time derivative of the total potential energy $U(\mathfrak{g}(t))$ along a trajectory equals
$-\xi(t)^\top F_g(\mathfrak{g}(t))$. -/
theorem hasDerivAt_totalPotentialEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : MultibodyVelocity) (t : ℝ)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) vel.body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ vel.body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i = (cfg t).wings.wing i * crossProductMatrix ℝ (vel.wings.wingAngVel i)) :
    HasDerivAt (fun s ↦ totalPotentialEnergy p geom (cfg s))
      (-(vel.toVec ⬝ᵥ gravityForceVec p geom (cfg t))) t := by
  have hU_eq : (fun s ↦ totalPotentialEnergy p geom (cfg s)) =
      fun s ↦ bodyPotentialEnergy p (cfg s) + ∑ i : Fin 4, wingPotentialEnergy p geom (cfg s) i :=
    funext fun s ↦ by rw [← prop2_potentialEnergy, totalPotentialEnergySum_def]
  rw [hU_eq]
  have hB : HasDerivAt (fun s ↦ bodyPotentialEnergy p (cfg s))
      (-p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ vel.body.linVel)) t := by
    simp only [bodyPotentialEnergy_def]
    exact ((Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis3 2)) hp).const_mul _
      ).congr_deriv (by simp)
  have hW : ∀ i : Fin 4, HasDerivAt (fun s ↦ wingPotentialEnergy p geom (cfg s) i)
      (-p.wingMass i * p.gravity * (stdBasis3 2 ⬝ᵥ wingComVelInertial geom (cfg t) vel i)) t := by
    intro i; simp only [wingPotentialEnergy_def]
    have hΩB' := Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix
      (cfg t).body.attitude.2.1 hΩB
    have hΩi' := Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix
      ((cfg t).wings.wing i).2.1 (hΩi i)
    have hpos := hasDerivAt_wingComPosInertial geom cfg vel i t hp hAB hΩB' (hAi i) hΩi'
    exact ((Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis3 2)) hpos).const_mul _
      ).congr_deriv (by simp)
  refine (hB.add (HasDerivAt.fun_sum fun i _ ↦ hW i)).congr_deriv ?_
  let AB : Matrix (Fin 3) (Fin 3) ℝ := (cfg t).body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ (cfg t).wings.wing i
  set e3 := stdBasis3 2
  have hdot : ∀ i : Fin 4,
      e3 ⬝ᵥ wingComVelInertial geom (cfg t) vel i = vel.body.linVel ⬝ᵥ e3 +
        vel.body.angVel ⬝ᵥ ((crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ (ABᵀ *ᵥ e3)) +
        vel.wings.wingAngVel i ⬝ᵥ
          (crossProductMatrix ℝ (geom.kappa i) *ᵥ ((Ai i)ᵀ *ᵥ (ABᵀ *ᵥ e3))) := fun i ↦ by
    rw [wingComVelInertial_def, dotProduct_add, dotProduct_add,
      dotProduct_comm e3 vel.body.linVel]
    have h1 : e3 ⬝ᵥ ((AB * crossProductMatrix ℝ vel.body.angVel) *ᵥ
        (geom.mu i + Ai i *ᵥ geom.kappa i)) = vel.body.angVel ⬝ᵥ
          ((crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ
            (ABᵀ *ᵥ e3)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, TauCeti.crossProductMatrix_mulVec,
        Matrix.add_mulVec, TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
        ← add_cross3, dotProduct_cross_eq, dotProduct_comm]
    have h2 : e3 ⬝ᵥ ((AB * Ai i * crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ
        geom.kappa i) = vel.wings.wingAngVel i ⬝ᵥ
          (crossProductMatrix ℝ (geom.kappa i) *ᵥ ((Ai i)ᵀ *ᵥ (ABᵀ *ᵥ e3))) := by
      rw [Matrix.mul_assoc AB, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec AB,
        ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec (Ai i), TauCeti.crossProductMatrix_mulVec,
        TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq, dotProduct_comm]
    rw [h1, h2]
  simp_rw [hdot]
  rw [vel.toVec_eq_blockVec3, gravityForceVec_def, dotProduct_blockVec3,
    dotProduct_comm e3 vel.body.linVel]
  simp only [Fin.sum_univ_six, Fin.isValue, vel.toBlocks_def,
    show gravityForceBlocks p geom (cfg t) 2 = _ from gravityForceBlocks_wing p geom (cfg t) 0,
    show gravityForceBlocks p geom (cfg t) 3 = _ from gravityForceBlocks_wing p geom (cfg t) 1,
    show gravityForceBlocks p geom (cfg t) 4 = _ from gravityForceBlocks_wing p geom (cfg t) 2,
    show gravityForceBlocks p geom (cfg t) 5 = _ from gravityForceBlocks_wing p geom (cfg t) 3]
  simp only [gravityForceBlocks_apply, BodyInertiaParams.totalMass_def, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  dsimp only [AB, Ai, e3]; ring

/-- **Energy balance for the full dynamical model**: along any differentiable
trajectory satisfying $\mathbf{C}\dot{\xi} + \mathbf{D}\xi = F_{\mathrm{ext}} + F_g$, the rate of
change of total mechanical energy $T + U$ equals the instantaneous mechanical power
$\xi^\top F_{\mathrm{ext}}$. -/
theorem hasDerivAt_totalMechanicalEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity)
    (Fext : Fin 18 → ℝ) (t : ℝ)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i = (cfg t).wings.wing i * crossProductMatrix ℝ ((vel t).wings.wingAngVel i))
    (hvel : HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t)
    (hdyn : massMatrix p geom (cfg t) *ᵥ vel'.toVec +
      dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
      Fext + gravityForceVec p geom (cfg t)) :
    HasDerivAt (fun s ↦ totalKineticEnergy p geom (cfg s) (vel s) +
        totalPotentialEnergy p geom (cfg s))
      ((vel t).toVec ⬝ᵥ Fext) t := by
  have hT_eq : (fun s ↦ totalKineticEnergy p geom (cfg s) (vel s)) =
      fun s ↦ (1 / 2 : ℝ) * ((vel s).toVec ⬝ᵥ (massMatrix p geom (cfg s) *ᵥ (vel s).toVec)) :=
    funext fun s ↦ totalKineticEnergy_eq_quadForm p geom (cfg s) (vel s)
  have hMom := hasDerivAt_massMatrix_mulVec p geom cfg vel vel' t hAB hΩB hAi hΩi hvel
  have hT : HasDerivAt (fun s ↦ totalKineticEnergy p geom (cfg s) (vel s))
      ((vel t).toVec ⬝ᵥ (massMatrix p geom (cfg t) *ᵥ vel'.toVec) +
        (1 / 2 : ℝ) * ((vel t).toVec ⬝ᵥ
          (massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec))) t := by
    rw [hT_eq]
    refine ((Dynamics.hasDerivAt_dotProduct hvel hMom).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hsym : vel'.toVec ⬝ᵥ (massMatrix p geom (cfg t) *ᵥ (vel t).toVec) =
        (vel t).toVec ⬝ᵥ (massMatrix p geom (cfg t) *ᵥ vel'.toVec) := by
      rw [dotProduct_mat_mulVec (massMatrix p geom (cfg t)),
        massMatrix_transpose p geom (cfg t) hJB hJ, dotProduct_comm]
    rw [hsym, dotProduct_add]; ring
  have hU := hasDerivAt_totalPotentialEnergy p geom cfg (vel t) t hp hAB hΩB hAi hΩi
  refine (hT.add hU).congr_deriv ?_
  have hpass := passivity_quadForm p geom (cfg t) (vel t) hJ
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hpass
  have hpower : (vel t).toVec ⬝ᵥ (massMatrix p geom (cfg t) *ᵥ vel'.toVec) +
      (vel t).toVec ⬝ᵥ (dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec) =
      (vel t).toVec ⬝ᵥ Fext + (vel t).toVec ⬝ᵥ gravityForceVec p geom (cfg t) := by
    rw [← dotProduct_add, ← dotProduct_add, hdyn]
  linarith

/-- Specialization of `hasDerivAt_totalMechanicalEnergy` to the paper's full model
$\mathbf{C}\dot{\xi} + \mathbf{D}\xi = F_a + H_c \tau + F_g$. -/
theorem hasDerivAt_totalMechanicalEnergy_paper (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity)
    (τ : Fin 12 → ℝ) (t : ℝ)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i = (cfg t).wings.wing i * crossProductMatrix ℝ ((vel t).wings.wingAngVel i))
    (hvel : HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t)
    (hdyn : massMatrix p geom (cfg t) *ᵥ vel'.toVec +
      dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
      aeroForceVec aero w geom (cfg t) (vel t) + torqueInputMatrix (cfg t) *ᵥ τ +
        gravityForceVec p geom (cfg t)) :
    HasDerivAt (fun s ↦ totalKineticEnergy p geom (cfg s) (vel s) +
        totalPotentialEnergy p geom (cfg s))
      ((vel t).toVec ⬝ᵥ
        (aeroForceVec aero w geom (cfg t) (vel t) + torqueInputMatrix (cfg t) *ᵥ τ)) t :=
  hasDerivAt_totalMechanicalEnergy p geom cfg vel vel' _ t hJB hJ hp hAB hΩB hAi hΩi hvel hdyn

/-- Specialization of `hasDerivAt_totalMechanicalEnergy` to the physically exact model
$\mathbf{C}\dot{\xi} + \mathbf{D}\xi = F_a^{\mathrm{phys}} + H_c^{\mathrm{phys}} \tau + F_g$. -/
theorem hasDerivAt_totalMechanicalEnergy_phys (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity)
    (τ : Fin 12 → ℝ) (t : ℝ)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i = (cfg t).wings.wing i * crossProductMatrix ℝ ((vel t).wings.wingAngVel i))
    (hvel : HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t)
    (hdyn : massMatrix p geom (cfg t) *ᵥ vel'.toVec +
      dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
      aeroForceVecPhys aero w geom (cfg t) (vel t) + torqueInputMatrixPhys (cfg t) *ᵥ τ +
        gravityForceVec p geom (cfg t)) :
    HasDerivAt (fun s ↦ totalKineticEnergy p geom (cfg s) (vel s) +
        totalPotentialEnergy p geom (cfg s))
      ((vel t).toVec ⬝ᵥ
        (aeroForceVecPhys aero w geom (cfg t) (vel t) + torqueInputMatrixPhys (cfg t) *ᵥ τ)) t :=
  hasDerivAt_totalMechanicalEnergy p geom cfg vel vel' _ t hJB hJ hp hAB hΩB hAi hΩi hvel hdyn

end PassivityAndEnergyBalance

/-! ### 3. Non-Triviality Witness -/

section Witnesses

/-- Concrete passivity witness with non-identity body and wing $\mathrm{SO}(3)$ attitudes and
non-zero linear and angular velocities. -/
theorem passivity_nonidentity_witness :
    let geom : OrnithopterGeometry :=
      { mu := ![![0.00271, 0.0038, 0], ![0.00271, -0.0038, 0],
                ![-0.00271, 0.0038, 0], ![-0.00271, -0.0038, 0]]
        kappa := ![![0.007978, 0.004975, 0], ![0.007978, -0.004975, 0],
                   ![0.001175, 0.00589, 0], ![0.001175, -0.00589, 0]]
        wingLength := ![0.0185, 0.0185, 0.025, 0.025] }
    let p : BodyInertiaParams :=
      { bodyMass := 5.4483e-5
        wingMass := ![1.9069e-6, 1.9069e-6, 2.3126e-6, 2.3126e-6]
        bodyInertia := Matrix.diagonal ![0.0109e-8, 0.2847e-8, 0.2847e-8]
        wingInertia := ![Matrix.diagonal ![0.23e-3, 0.17e-3, 0.40e-3],
                         Matrix.diagonal ![0.23e-3, 0.17e-3, 0.40e-3],
                         Matrix.diagonal ![0.41e-3, 0.03e-3, 0.44e-3],
                         Matrix.diagonal ![0.41e-3, 0.03e-3, 0.44e-3]]
        gravity := 9.81 }
    let cfg : MultibodyConfig :=
      { body :=
          { position := ![1, -2, 3]
            attitude := ⟨Dynamics.rotMatZ (Real.pi / 4),
              Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩ }
        wings :=
          { wing := ![wingAttitude 0 0 (Real.pi / 3) 0 0, wingAttitude 1 0 (Real.pi / 4) 0 0,
                      wingAttitude 2 0 (Real.pi / 6) 0 0, wingAttitude 3 0 (Real.pi / 3) 0 0] } }
    let vel : MultibodyVelocity :=
      { body := { linVel := ![1, 2, -1], angVel := ![0.5, -0.3, 0.7] }
        wings := { wingAngVel := ![![10, -2, 1], ![-10, 2, -1], ![8, 3, 0.5], ![-8, -3, -0.5]] } }
    (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (cfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧ vel.toVec ≠ 0 ∧
      vel.toVec ⬝ᵥ
        ((massMatrixDeriv p geom cfg vel - (2 : ℝ) • dampingMat p geom cfg vel) *ᵥ vel.toVec) =
        0 := by
  intro geom p cfg vel
  refine ⟨fun h ↦ ?_, wingAttitude_nonidentity_witness, fun h ↦ ?_,
    passivity_quadForm p geom cfg vel fun i ↦ ?_⟩
  · have h00 := congrFun₂ h 0 0; simp [cfg, Dynamics.rotMatZ_apply] at h00
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have h0 : vel.toVec 0 = 0 := congrFun h 0; change (1 : ℝ) = 0 at h0; norm_num at h0
  · fin_cases i <;> exact Matrix.diagonal_transpose _

end Witnesses

end Papers.arxiv_2301_03187

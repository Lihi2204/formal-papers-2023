module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09566.Defs

/-!
# Algebraic Helper Lemmas for `Hyperbolicity` (`arXiv:2310.09566`)

Internal real-algebra, determinant, `x ↔ y` swap, Jacobian chain-rule, and eigenvalue-bound
helpers supporting `Papers/arxiv_2310_09566/Hyperbolicity.lean`.

## Main declarations
- `fin5_ext`, `fin5_forall`: componentwise extensionality and universal quantification on `Fin 5`.
- `fluid_eigval_bounds`: strict subluminality and ordering of relativistic acoustic wavespeeds.
- `det_five_cols_X`, `det_five_cols_Y`: exact `5 × 5` determinants for the primitive fluid
  right eigenvector matrices.
- `eig_core_vdv_dU0_dq`, `eig_core_relations`: core algebraic identities verifying the acoustic
  right eigenvector equation.
- `swapXY`, `fluidConsOfPrim_swapXY`, `fluidPrimToConsCLM_swapXY`: `x ↔ y` symmetry helpers.
- `fluidFluxJacobian_mul_helper`: chain-rule matrix helper for conservative flux Jacobians.
- `fluid_momentumNorm_eq`, `fluid_q_one_sub_velSq`, `cons2Prim_quartic_algebra`: algebraic
  identities for the Appendix A conservative-to-primitive quartic.
-/

@[expose] public section

namespace Papers.arxiv_2310_09566.Internal

open scoped Matrix Topology

/-- Componentwise equality on `Fin 5 → ℝ`. -/
lemma fin5_ext {f g : Fin 5 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  ext i; fin_cases i <;> assumption

/-- Universal quantification over `Fin 5` via explicit cases `0..4`. -/
lemma fin5_forall {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) : ∀ k, P k := fun k ↦ by fin_cases k <;> assumption

/-- Strict subluminality and strict ordering `-1 < \lambda_- < v_d < \lambda_+ < 1` for the
relativistic acoustic eigenvalues under subluminal flow and subluminal sound speed. -/
lemma fluid_eigval_bounds
    {vd vt2 csq Γ : ℝ} (hvd2 : vd ^ 2 < 1) (hvt2 : 0 ≤ vt2) (hv2 : vd ^ 2 + vt2 < 1)
    (hcsq0 : 0 < csq) (hcsq1 : csq < 1) (hΓ0 : 0 < Γ) (hΓ2 : (1 - (vd ^ 2 + vt2)) * Γ ^ 2 = 1) :
    -1 < ((1 - csq) * vd - (Real.sqrt csq / Γ) *
        Real.sqrt (1 - vd ^ 2 - csq * vt2)) / (1 - csq * (vd ^ 2 + vt2)) ∧
      ((1 - csq) * vd - (Real.sqrt csq / Γ) *
        Real.sqrt (1 - vd ^ 2 - csq * vt2)) / (1 - csq * (vd ^ 2 + vt2)) < vd ∧
      vd < ((1 - csq) * vd + (Real.sqrt csq / Γ) *
        Real.sqrt (1 - vd ^ 2 - csq * vt2)) / (1 - csq * (vd ^ 2 + vt2)) ∧
      ((1 - csq) * vd + (Real.sqrt csq / Γ) *
        Real.sqrt (1 - vd ^ 2 - csq * vt2)) / (1 - csq * (vd ^ 2 + vt2)) < 1 := by
  have h1mv2 : 0 < 1 - (vd ^ 2 + vt2) := sub_pos.mpr hv2
  have hdenom : 0 < 1 - csq * (vd ^ 2 + vt2) := by
    rw [show 1 - csq * (vd ^ 2 + vt2) = (1 - (vd ^ 2 + vt2)) + (1 - csq) * (vd ^ 2 + vt2) by ring]
    nlinarith [sq_nonneg vd]
  have hQ : 0 < 1 - vd ^ 2 - csq * vt2 := by
    rw [show 1 - vd ^ 2 - csq * vt2 = (1 - (vd ^ 2 + vt2)) + (1 - csq) * vt2 by ring]
    nlinarith [h1mv2, hcsq1, hvt2]
  have hΓne : Γ ≠ 0 := hΓ0.ne'
  set B := (Real.sqrt csq / Γ) * Real.sqrt (1 - vd ^ 2 - csq * vt2)
  have hB0 : 0 < B := mul_pos (div_pos (Real.sqrt_pos.mpr hcsq0) hΓ0) (Real.sqrt_pos.mpr hQ)
  have hB2 : B ^ 2 = csq * (1 - (vd ^ 2 + vt2)) * (1 - vd ^ 2 - csq * vt2) := by
    dsimp only [B]; rw [mul_pow, div_pow, Real.sq_sqrt hcsq0.le, Real.sq_sqrt hQ.le]
    calc csq / Γ ^ 2 * (1 - vd ^ 2 - csq * vt2)
        = csq * ((1 - (vd ^ 2 + vt2)) * Γ ^ 2) * (1 - vd ^ 2 - csq * vt2) / Γ ^ 2 := by
          rw [hΓ2, mul_one]; ring
      _ = csq * (1 - (vd ^ 2 + vt2)) * (1 - vd ^ 2 - csq * vt2) := by field
  have hord_sq : (csq * vd / Γ ^ 2) ^ 2 < B ^ 2 := by
    have hdiff : B ^ 2 - (csq * vd / Γ ^ 2) ^ 2 =
        (csq / Γ ^ 2) * (1 - vd ^ 2) * (1 - csq * (vd ^ 2 + vt2)) := by
      dsimp only [B]; rw [mul_pow, div_pow, Real.sq_sqrt hcsq0.le, Real.sq_sqrt hQ.le]
      have hq : (1 - vd ^ 2 - csq * vt2) * Γ ^ 2 - csq * vd ^ 2 * ((1 - (vd ^ 2 + vt2)) * Γ ^ 2) =
          (1 - vd ^ 2) * (1 - csq * (vd ^ 2 + vt2)) * Γ ^ 2 := by ring
      rw [hΓ2, mul_one] at hq
      calc csq / Γ ^ 2 * (1 - vd ^ 2 - csq * vt2) - (csq * vd / Γ ^ 2) ^ 2
          = csq * ((1 - vd ^ 2 - csq * vt2) * Γ ^ 2 - csq * vd ^ 2) / Γ ^ 4 := by field
        _ = csq * ((1 - vd ^ 2) * (1 - csq * (vd ^ 2 + vt2)) * Γ ^ 2) / Γ ^ 4 := by rw [hq]
        _ = (csq / Γ ^ 2) * (1 - vd ^ 2) * (1 - csq * (vd ^ 2 + vt2)) := by field
    have hpos : 0 < (csq / Γ ^ 2) * (1 - vd ^ 2) * (1 - csq * (vd ^ 2 + vt2)) :=
      mul_pos (mul_pos (div_pos hcsq0 (sq_pos_of_pos hΓ0)) (sub_pos.mpr hvd2)) hdenom
    linarith only [hdiff, hpos]
  have hord1 : -B < csq * vd / Γ ^ 2 := by nlinarith [abs_lt.mp (sq_lt_sq.mp hord_sq), hB0]
  have hord2 : csq * vd / Γ ^ 2 < B := by nlinarith [abs_lt.mp (sq_lt_sq.mp hord_sq), hB0]
  have hrel : vd * (1 - csq * (vd ^ 2 + vt2)) - (1 - csq) * vd = csq * vd / Γ ^ 2 := by
    calc vd * (1 - csq * (vd ^ 2 + vt2)) - (1 - csq) * vd
        = csq * vd * (1 - (vd ^ 2 + vt2)) := by ring
      _ = csq * vd * ((1 - (vd ^ 2 + vt2)) * Γ ^ 2) / Γ ^ 2 := by field
      _ = csq * vd / Γ ^ 2 := by rw [hΓ2, mul_one]
  have habs_vd : |vd| < 1 := abs_lt.mpr ⟨by nlinarith only [hvd2], by nlinarith only [hvd2]⟩
  have hBp : B < 1 - csq * (vd ^ 2 + vt2) - (1 - csq) * vd := by
    have hAp : 0 < 1 - csq * (vd ^ 2 + vt2) - (1 - csq) * vd := by
      nlinarith only [(abs_lt.mp habs_vd).2, hcsq0, hcsq1, hv2, hvt2, sq_nonneg vd]
    have hsq : (1 - csq * (vd ^ 2 + vt2) - (1 - csq) * vd) ^ 2 - B ^ 2 =
        (1 - csq) * (1 - vd) ^ 2 * (1 - csq * (vd ^ 2 + vt2)) := by rw [hB2]; ring
    have hpos : 0 < (1 - csq) * (1 - vd) ^ 2 * (1 - csq * (vd ^ 2 + vt2)) := mul_pos
      (mul_pos (sub_pos.mpr hcsq1) (sq_pos_of_ne_zero (by linarith only [(abs_lt.mp habs_vd).2])))
      hdenom
    nlinarith only [hsq, hpos, hAp, hB0]
  have hBm : B < 1 - csq * (vd ^ 2 + vt2) + (1 - csq) * vd := by
    have hAm : 0 < 1 - csq * (vd ^ 2 + vt2) + (1 - csq) * vd := by
      nlinarith only [(abs_lt.mp habs_vd).1, hcsq0, hcsq1, hv2, hvt2, sq_nonneg vd]
    have hsq : (1 - csq * (vd ^ 2 + vt2) + (1 - csq) * vd) ^ 2 - B ^ 2 =
        (1 - csq) * (1 + vd) ^ 2 * (1 - csq * (vd ^ 2 + vt2)) := by rw [hB2]; ring
    have hpos : 0 < (1 - csq) * (1 + vd) ^ 2 * (1 - csq * (vd ^ 2 + vt2)) := mul_pos
      (mul_pos (sub_pos.mpr hcsq1) (sq_pos_of_ne_zero (by linarith only [(abs_lt.mp habs_vd).1])))
      hdenom
    nlinarith only [hsq, hpos, hAm, hB0]
  refine ⟨(lt_div_iff₀ hdenom).mpr (by linarith only [hBm]),
    (div_lt_iff₀ hdenom).mpr (by linarith only [hord1, hrel]),
    (lt_div_iff₀ hdenom).mpr (by linarith only [hord2, hrel]),
    (div_lt_iff₀ hdenom).mpr (by linarith only [hBp])⟩

private lemma det_five_cols_aux (M : Matrix (Fin 5) (Fin 5) ℝ) (σ : Equiv.Perm (Fin 5))
    (e : Fin 3 ⊕ Fin 2 ≃ Fin 5) (a b d1 d2 e1 e2 : ℝ)
    (hb : (M.submatrix id σ).submatrix e e =
      Matrix.fromBlocks 1 (Matrix.of ![![a, a], ![d1, d2], ![e1, e2]]) 0
        (Matrix.of ![![-b, b], ![1, 1]])) : (M.submatrix id σ).det = -(2 * b) := by
  rw [← Matrix.det_submatrix_equiv_self e, hb, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, Matrix.det_fin_two]; simp [Matrix.of_apply]; ring

/-- Determinant `2 * b` of the `5 × 5` template matching `\mathbf{R}_{\alpha,\mathbf{W}}^x`. -/
lemma det_five_cols_X (a b d1 d2 e1 e2 : ℝ) :
    (Matrix.of ![![a, 1, 0, 0, a], ![-b, 0, 0, 0, b], ![d1, 0, 1, 0, d2],
      ![e1, 0, 0, 1, e2], ![1, 0, 0, 0, 1]] : Matrix (Fin 5) (Fin 5) ℝ).det = 2 * b := by
  let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![![a, 1, 0, 0, a], ![-b, 0, 0, 0, b],
    ![d1, 0, 1, 0, d2], ![e1, 0, 0, 1, e2], ![1, 0, 0, 0, 1]]
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
    { toFun := Sum.elim ![0, 2, 3] ![1, 4]
      invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1]
      left_inv := fun x ↦ by rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hp : (M.submatrix id (Equiv.swap (0 : Fin 5) 1)).det = -M.det := by
    rw [Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]; norm_num
  have hd := det_five_cols_aux M (Equiv.swap 0 1) e a b d1 d2 e1 e2 (by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl)
  linarith

/-- Determinant `-(2 * b)` of the `5 × 5` template matching `\mathbf{R}_{\alpha,\mathbf{W}}^y`. -/
lemma det_five_cols_Y (a b d1 d2 e1 e2 : ℝ) :
    (Matrix.of ![![a, 1, 0, 0, a], ![d1, 0, 1, 0, d2], ![-b, 0, 0, 0, b],
      ![e1, 0, 0, 1, e2], ![1, 0, 0, 0, 1]] : Matrix (Fin 5) (Fin 5) ℝ).det = -(2 * b) := by
  let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![![a, 1, 0, 0, a], ![d1, 0, 1, 0, d2],
    ![-b, 0, 0, 0, b], ![e1, 0, 0, 1, e2], ![1, 0, 0, 0, 1]]
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
    { toFun := Sum.elim ![0, 1, 3] ![2, 4]
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1]
      left_inv := fun x ↦ by rcases x with x | x <;> fin_cases x <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hp : (M.submatrix id σ).det = M.det := by
    rw [Matrix.det_permute', map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]; norm_num
  have hd := det_five_cols_aux M σ e a b d1 d2 e1 e2 (by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl)
  linarith

/-- Algebraic reduction of `v ⋅ dv`, `dU₀`, and `dq` for the relativistic acoustic right
eigenvectors. -/
lemma eig_core_vdv_dU0_dq {ρ vx vy vz k h c Γ g σ : ℝ}
    (hc : c ≠ 0) (hh : h ≠ 0) (hΓ : Γ ≠ 0) (hρ : ρ ≠ 0) (hvx : 1 - vx ^ 2 ≠ 0)
    (hg : g * Γ = 1) (hg2 : g ^ 2 = 1 - (vx ^ 2 + vy ^ 2 + vz ^ 2))
    (hσ2 : σ ^ 2 = 1 - vx ^ 2 - c ^ 2 * (vy ^ 2 + vz ^ 2))
    (hr0k : 1 / (c ^ 2 * h) + k = (1 + c ^ 2) / c ^ 2) :
    let r0 := 1 / (c ^ 2 * h); let r1 := σ / (c * h * Γ * ρ)
    let r2 := (c + Γ * σ * vx) * vy / (c * h * Γ ^ 2 * ρ * (vx ^ 2 - 1))
    let r3 := (c + Γ * σ * vx) * vz / (c * h * Γ ^ 2 * ρ * (vx ^ 2 - 1))
    let vdv := vx * r1 + vy * r2 + vz * r3
    vdv = (σ * vx * g - c * (vy ^ 2 + vz ^ 2)) / (c * h * Γ ^ 2 * ρ * (1 - vx ^ 2)) ∧
      r0 * Γ + ρ * Γ ^ 3 * vdv = Γ * σ * (σ + c * vx * g) / (c ^ 2 * h * (1 - vx ^ 2)) ∧
      (r0 + k) * Γ ^ 2 + 2 * (ρ * h) * Γ ^ 4 * vdv =
        Γ ^ 2 * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g) / (c ^ 2 * (1 - vx ^ 2)) := by
  intro r0 r1 r2 r3 vdv
  have hvx1 : vx ^ 2 - 1 ≠ 0 := fun h0 ↦ hvx (by linarith)
  have hvdv : vdv = (σ * vx * g - c * (vy ^ 2 + vz ^ 2)) / (c * h * Γ ^ 2 * ρ * (1 - vx ^ 2)) := by
    dsimp only [vdv, r1, r2, r3]
    have hnum : -((c + Γ * σ * vx) * (vy ^ 2 + vz ^ 2)) + σ * vx * Γ * (1 - vx ^ 2) =
        σ * vx * g - c * (vy ^ 2 + vz ^ 2) := by
      have hid1 : vy ^ 2 + vz ^ 2 = 1 - vx ^ 2 - g ^ 2 := by linarith [hg2]
      calc -((c + Γ * σ * vx) * (vy ^ 2 + vz ^ 2)) + σ * vx * Γ * (1 - vx ^ 2)
          = -c * (vy ^ 2 + vz ^ 2) + (g * Γ) * σ * vx * g := by rw [hid1]; ring
        _ = σ * vx * g - c * (vy ^ 2 + vz ^ 2) := by rw [hg]; ring
    rw [← hnum]; field
  refine ⟨hvdv, ?_, ?_⟩
  · dsimp only [r0]; rw [hvdv]
    have hnum : 1 - vx ^ 2 + c * σ * vx * g - c ^ 2 * (vy ^ 2 + vz ^ 2) = σ * (σ + c * vx * g) := by
      rw [show 1 - vx ^ 2 + c * σ * vx * g - c ^ 2 * (vy ^ 2 + vz ^ 2) =
        (1 - vx ^ 2 - c ^ 2 * (vy ^ 2 + vz ^ 2)) + c * σ * vx * g by ring, ← hσ2]; ring
    calc 1 / (c ^ 2 * h) * Γ + ρ * Γ ^ 3 * ((σ * vx * g - c * (vy ^ 2 + vz ^ 2)) /
          (c * h * Γ ^ 2 * ρ * (1 - vx ^ 2)))
        = Γ * (1 - vx ^ 2 + c * σ * vx * g - c ^ 2 * (vy ^ 2 + vz ^ 2)) /
            (c ^ 2 * h * (1 - vx ^ 2)) := by field
      _ = Γ * σ * (σ + c * vx * g) / (c ^ 2 * h * (1 - vx ^ 2)) := by rw [hnum]; ring
  · dsimp only [r0]; rw [hr0k, hvdv]
    have hnum : (1 + c ^ 2) * (1 - vx ^ 2) - 2 * c ^ 2 * (vy ^ 2 + vz ^ 2) =
        σ ^ 2 + c ^ 2 * g ^ 2 := by rw [hσ2, hg2]; ring
    calc ((1 + c ^ 2) / c ^ 2) * Γ ^ 2 + 2 * (ρ * h) * Γ ^ 4 *
          ((σ * vx * g - c * (vy ^ 2 + vz ^ 2)) / (c * h * Γ ^ 2 * ρ * (1 - vx ^ 2)))
        = Γ ^ 2 * ((1 + c ^ 2) * (1 - vx ^ 2) - 2 * c ^ 2 * (vy ^ 2 + vz ^ 2) +
            2 * c * σ * vx * g) / (c ^ 2 * (1 - vx ^ 2)) := by field
      _ = Γ ^ 2 * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g) / (c ^ 2 * (1 - vx ^ 2)) := by
          rw [hnum]

/-- Componentwise verification of the five acoustic right eigenvector identities for relativistic
Euler fluids. -/
lemma eig_core_relations
    {ρ vx vy vz h c Γ g σ lam dU0 dq : ℝ}
    (hc : c ≠ 0) (hh : h ≠ 0) (hΓ : Γ ≠ 0) (hρ : ρ ≠ 0)
    (hvx : 1 - vx ^ 2 ≠ 0) (h1mcv2 : 1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2) ≠ 0)
    (hg : g * Γ = 1) (hg2 : g ^ 2 = 1 - (vx ^ 2 + vy ^ 2 + vz ^ 2))
    (hσ2 : σ ^ 2 = 1 - vx ^ 2 - c ^ 2 * (vy ^ 2 + vz ^ 2))
    (hlam : lam = ((1 - c ^ 2) * vx + c * g * σ) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)))
    (hdU0 : dU0 = Γ * σ * (σ + c * vx * g) / (c ^ 2 * h * (1 - vx ^ 2)))
    (hdq : dq = Γ ^ 2 * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g) / (c ^ 2 * (1 - vx ^ 2))) :
    let q := ρ * h * Γ ^ 2; let r1 := σ / (c * h * Γ * ρ)
    let r2 := (c + Γ * σ * vx) * vy / (c * h * Γ ^ 2 * ρ * (vx ^ 2 - 1))
    let r3 := (c + Γ * σ * vx) * vz / (c * h * Γ ^ 2 * ρ * (vx ^ 2 - 1))
    let dU1 := dq * vx + q * r1; let dU2 := dq * vy + q * r2
    let dU3 := dq * vz + q * r3; let dU4 := dq - 1
    dU0 * vx + (ρ * Γ) * r1 = lam * dU0 ∧ dU1 * vx + (q * vx) * r1 + 1 = lam * dU1 ∧
      dU2 * vx + (q * vy) * r1 = lam * dU2 ∧ dU3 * vx + (q * vz) * r1 = lam * dU3 ∧
      dU1 = lam * dU4 := by
  intro q r1 r2 r3 dU1 dU2 dU3 dU4
  have hvx1 : vx ^ 2 - 1 ≠ 0 := fun h0 ↦ hvx (by linarith)
  have hconj : σ ^ 2 - c ^ 2 * vx ^ 2 * g ^ 2 =
      (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := by rw [hσ2, hg2]; ring
  have hdiffc : σ ^ 2 - c ^ 2 * g ^ 2 = (1 - c ^ 2) * (1 - vx ^ 2) := by rw [hσ2, hg2]; ring
  have hlam_sub : lam - vx =
      c * g * (σ - c * vx * g) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := by
    rw [hlam]
    have hnum : (1 - c ^ 2) * vx + c * g * σ - vx * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) =
        c * g * (σ - c * vx * g) := by
      calc (1 - c ^ 2) * vx + c * g * σ - vx * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))
          = c * g * σ - c ^ 2 * (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2)) * vx := by ring
        _ = c * g * (σ - c * vx * g) := by rw [← hg2]; ring
    calc ((1 - c ^ 2) * vx + c * g * σ) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) - vx
        = ((1 - c ^ 2) * vx + c * g * σ - vx * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) /
            (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := by field
      _ = c * g * (σ - c * vx * g) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := by rw [hnum]
  have heq0 : dU0 * vx + (ρ * Γ) * r1 = lam * dU0 := by
    rw [← sub_eq_zero, show dU0 * vx + (ρ * Γ) * r1 - lam * dU0 = (ρ * Γ) * r1 - (lam - vx) * dU0
      by ring, show (ρ * Γ) * r1 = σ / (c * h) by dsimp only [r1]; field, hlam_sub, hdU0]
    calc σ / (c * h) - (c * g * (σ - c * vx * g) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) *
          (Γ * σ * (σ + c * vx * g) / (c ^ 2 * h * (1 - vx ^ 2)))
        = σ * ((1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) -
            (g * Γ) * (σ ^ 2 - c ^ 2 * vx ^ 2 * g ^ 2)) /
            (c * h * (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) := by field
      _ = 0 := by rw [hg, hconj]; ring
  have hqr1 : q * r1 = Γ * σ / c := by dsimp only [q, r1]; field
  have hlam_num : (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * lam =
      (1 - c ^ 2) * vx + c * g * σ := by rw [hlam]; field
  have heq4 : (lam - vx) * dq = q * r1 + lam := by
    rw [hlam_sub, hdq, hqr1]
    have hfac : (σ - c * vx * g) * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g) =
        (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * (σ + c * g * lam) := by
      have h1 : (σ - c * vx * g) * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g) =
          (σ ^ 2 - c ^ 2 * vx ^ 2 * g ^ 2) * σ +
            c * g * ((1 - vx ^ 2) * (c * g) * σ + (σ ^ 2 - c ^ 2 * g ^ 2) * vx) := by ring
      rw [h1, hconj, hdiffc]; linear_combination -(1 - vx ^ 2) * (c * g) * hlam_num
    calc (c * g * (σ - c * vx * g) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) *
          (Γ ^ 2 * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g) / (c ^ 2 * (1 - vx ^ 2)))
        = (g * Γ) * Γ * ((σ - c * vx * g) * (σ ^ 2 + c ^ 2 * g ^ 2 + 2 * c * σ * vx * g)) /
            (c * (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) := by field
      _ = (1 * Γ) * ((1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * (σ + c * g * lam)) /
            (c * (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) := by rw [hg, hfac]
      _ = Γ * σ / c + (g * Γ) * lam := by field
      _ = Γ * σ / c + lam := by rw [hg, one_mul]
  have heq1_aux : lam * vx + (lam - vx) * (q * r1) = 1 := by
    rw [hlam_sub, hqr1, hlam]
    calc ((1 - c ^ 2) * vx + c * g * σ) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * vx +
          c * g * (σ - c * vx * g) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * (Γ * σ / c)
        = ((1 - c ^ 2) * vx ^ 2 + (1 - g * Γ) * c * g * σ * vx + (g * Γ) * σ ^ 2) /
            (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := by field
      _ = 1 := by rw [hg, hσ2]; field
  have htrans (vt rt : ℝ) (hrt : rt = (c + Γ * σ * vx) * vt / (c * h * Γ ^ 2 * ρ * (vx ^ 2 - 1))) :
      (lam - vx) * (q * rt) + lam * vt = 0 := by
    rw [hrt, hlam_sub]
    have hfac : (c * vx * g - σ) * (c + Γ * σ * vx) =
        -(1 - vx ^ 2) * (c * σ + Γ * (1 - c ^ 2) * vx) := by
      have h1 : Γ * σ ^ 2 - c ^ 2 * g = Γ * (1 - vx ^ 2) * (1 - c ^ 2) := by
        calc Γ * σ ^ 2 - c ^ 2 * g = Γ * σ ^ 2 - c ^ 2 * (g * Γ) * g := by rw [hg]; ring
          _ = Γ * (σ ^ 2 - c ^ 2 * g ^ 2) := by ring
          _ = Γ * (1 - vx ^ 2) * (1 - c ^ 2) := by rw [hdiffc]; ring
      calc (c * vx * g - σ) * (c + Γ * σ * vx)
          = -(Γ * σ ^ 2 - c ^ 2 * g) * vx + c * σ * (vx ^ 2 - 1) +
              c * vx ^ 2 * σ * (g * Γ - 1) := by ring
        _ = -(1 - vx ^ 2) * (c * σ + Γ * (1 - c ^ 2) * vx) := by rw [h1, hg]; ring
    have hden_eq : q * ((c + Γ * σ * vx) * vt / (c * h * Γ ^ 2 * ρ * (vx ^ 2 - 1))) =
        -((c + Γ * σ * vx) * vt / (c * (1 - vx ^ 2))) := by
      dsimp only [q]; rw [show vx ^ 2 - 1 = -(1 - vx ^ 2) by ring]; field
    rw [hden_eq]
    calc c * g * (σ - c * vx * g) / (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) *
          (-((c + Γ * σ * vx) * vt / (c * (1 - vx ^ 2)))) + lam * vt
        = vt * (g * ((c * vx * g - σ) * (c + Γ * σ * vx)) +
            (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * lam) /
            ((1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) := by field
      _ = vt * (-((g * Γ) * (1 - vx ^ 2) * ((1 - c ^ 2) * vx + c * g * σ)) +
            (1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2)) * lam +
            (g * Γ - 1) * (1 - vx ^ 2) * c * g * σ) /
            ((1 - vx ^ 2) * (1 - c ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2))) := by rw [hfac]; ring
      _ = 0 := by rw [hg, mul_assoc (1 - vx ^ 2), hlam_num]; ring
  exact ⟨heq0, by dsimp only [dU1]; linear_combination -vx * heq4 - heq1_aux,
    by dsimp only [dU2]; linear_combination -vy * heq4 - htrans vy r2 rfl,
    by dsimp only [dU3]; linear_combination -vz * heq4 - htrans vz r3 rfl,
    by dsimp only [dU1, dU4]; linarith⟩

/-- Swap of the `x` and `y` coordinates in a 5-component primitive or conservative fluid vector. -/
def swapXY (W : Fin 5 → ℝ) : Fin 5 → ℝ := ![W 0, W 2, W 1, W 3, W 4]
@[simp] lemma swapXY_zero (W : Fin 5 → ℝ) : swapXY W 0 = W 0 := rfl
@[simp] lemma swapXY_one (W : Fin 5 → ℝ) : swapXY W 1 = W 2 := rfl
@[simp] lemma swapXY_two (W : Fin 5 → ℝ) : swapXY W 2 = W 1 := rfl
@[simp] lemma swapXY_three (W : Fin 5 → ℝ) : swapXY W 3 = W 3 := rfl
@[simp] lemma swapXY_four (W : Fin 5 → ℝ) : swapXY W 4 = W 4 := rfl
lemma swapXY_swapXY (W : Fin 5 → ℝ) : swapXY (swapXY W) = W := by apply fin5_ext <;> rfl

/-- Admissibility is invariant under `swapXY`. -/
lemma admissibleFluidPrim_swapXY {W : Fin 5 → ℝ} :
    AdmissibleFluidPrim (swapXY W) ↔ AdmissibleFluidPrim W := by
  simp only [admissibleFluidPrim_iff, fluidVelSq_apply, swapXY_zero, swapXY_one, swapXY_two,
    swapXY_three, swapXY_four]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by linarith, c⟩

/-- Speed squared is invariant under `swapXY`. -/
lemma fluidVelSq_swapXY (W : Fin 5 → ℝ) : fluidVelSq (swapXY W) = fluidVelSq W := by
  simp only [fluidVelSq_apply, swapXY_one, swapXY_two, swapXY_three]; ring

/-- Lorentz factor is invariant under `swapXY`. -/
lemma lorentzFactor_swapXY (W : Fin 5 → ℝ) : lorentzFactor (swapXY W) = lorentzFactor W := by
  simp only [lorentzFactor_apply, fluidVelSq_swapXY]

/-- Enthalpy is invariant under `swapXY`. -/
lemma fluidEnthalpy_swapXY (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEnthalpy γ (swapXY W) = fluidEnthalpy γ W := by
  simp only [fluidEnthalpy_apply, swapXY_zero, swapXY_four]

/-- Sound speed squared is invariant under `swapXY`. -/
lemma fluidSoundSpeedSq_swapXY (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidSoundSpeedSq γ (swapXY W) = fluidSoundSpeedSq γ W := by
  simp only [fluidSoundSpeedSq_apply, fluidEnthalpy_swapXY, swapXY_zero, swapXY_four]

/-- Conservative state map commutes with `swapXY`. -/
lemma fluidConsOfPrim_swapXY (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidConsOfPrim γ (swapXY W) = swapXY (fluidConsOfPrim γ W) := by
  apply fin5_ext <;> simp only [fluidConsOfPrim_zero, fluidConsOfPrim_one, fluidConsOfPrim_two,
    fluidConsOfPrim_three, fluidConsOfPrim_four, lorentzFactor_swapXY, fluidEnthalpy_swapXY,
    swapXY_zero, swapXY_one, swapXY_two, swapXY_three, swapXY_four]

/-- Linearization `fluidPrimToConsCLM` commutes with `swapXY`. -/
lemma fluidPrimToConsCLM_swapXY (γ : ℝ) (W dW : Fin 5 → ℝ) :
    fluidPrimToConsCLM γ (swapXY W) (swapXY dW) = swapXY (fluidPrimToConsCLM γ W dW) := by
  apply fin5_ext <;> (simp only [fluidPrimToConsCLM_zero, fluidPrimToConsCLM_one,
    fluidPrimToConsCLM_two, fluidPrimToConsCLM_three, fluidPrimToConsCLM_four,
    lorentzFactor_swapXY, swapXY_zero, swapXY_one, swapXY_two, swapXY_three, swapXY_four]; ring)

/-- Chain-rule factorization helper for fluid flux Jacobians `(∂f/∂U)(∂U/∂W) = ∂f/∂W`. -/
lemma fluidFluxJacobian_mul_helper {γ : ℝ} {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) {fCons fPrim : (Fin 5 → ℝ) → Fin 5 → ℝ}
    {fPrimCLM : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)}
    (hfCons : DifferentiableAt ℝ fCons (fluidConsOfPrim γ W))
    (hfPrim : HasFDerivAt fPrim fPrimCLM W)
    (heq : ∀ x, AdmissibleFluidPrim x → fCons (fluidConsOfPrim γ x) = fPrim x) :
    LinearMap.toMatrix' (fderiv ℝ fCons (fluidConsOfPrim γ W) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) *
        LinearMap.toMatrix' (fluidPrimToConsCLM γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) =
      LinearMap.toMatrix' (fPrimCLM : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) := by
  have hcomp : HasFDerivAt (fun x ↦ fCons (fluidConsOfPrim γ x))
      ((fderiv ℝ fCons (fluidConsOfPrim γ W)).comp (fluidPrimToConsCLM γ W)) W :=
    hfCons.hasFDerivAt.comp W (hasStrictFDerivAt_fluidConsOfPrim γ hW).hasFDerivAt
  have hev : (fun x ↦ fCons (fluidConsOfPrim γ x)) =ᶠ[𝓝 W] fPrim := by
    filter_upwards [isOpen_admissibleFluidPrimSet.mem_nhds hW] with x hx
    exact heq x ((mem_admissibleFluidPrimSet x).mp hx)
  have hclm := hcomp.unique (hfPrim.congr_of_eventuallyEq hev)
  rw [← LinearMap.toMatrix'_comp]; congr 1; exact congrArg ContinuousLinearMap.toLinearMap hclm

/-- Relativistic momentum norm identity `M = (\rho h \Gamma^2) |\mathbf{v}|`. -/
lemma fluid_momentumNorm_eq {γ : ℝ} {W : Fin 5 → ℝ} (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) :
    let U := fluidConsOfPrim γ W; let q := W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2
    Real.sqrt (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) = q * Real.sqrt (fluidVelSq W) := by
  intro U q
  have hq : 0 < q := mul_pos (mul_pos hW.rho_pos (fluidEnthalpy_pos hγ hW))
    (sq_pos_of_pos (lorentzFactor_pos hW))
  have hv2 : Real.sqrt (fluidVelSq W) ^ 2 = fluidVelSq W := Real.sq_sqrt (fluidVelSq_nonneg W)
  have hsum : U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 = (q * Real.sqrt (fluidVelSq W)) ^ 2 := by
    dsimp only [U, q]; rw [fluidConsOfPrim_one, fluidConsOfPrim_two, fluidConsOfPrim_three]
    calc (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 1) ^ 2 +
          (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 2) ^ 2 +
          (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 3) ^ 2
        = (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2) ^ 2 * fluidVelSq W := by
          rw [fluidVelSq_apply]; ring
      _ = (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * Real.sqrt (fluidVelSq W)) ^ 2 := by
          conv_lhs => rw [← hv2]
          ring
  rw [hsum, Real.sqrt_sq (mul_nonneg hq.le (Real.sqrt_nonneg _))]

/-- Identity `(\rho h \Gamma^2)(1 - |\mathbf{v}|^2) = \rho + (\gamma/(\gamma - 1)) p`. -/
lemma fluid_q_one_sub_velSq {γ : ℝ} {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2) * (1 - fluidVelSq W) =
      W 0 + fluidAdiabaticRatio γ * W 4 := by
  calc (W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2) * (1 - fluidVelSq W)
      = (W 0 * fluidEnthalpy γ W) * ((1 - fluidVelSq W) * lorentzFactor W ^ 2) := by ring
    _ = W 0 * fluidEnthalpy γ W := by rw [one_sub_velSq_mul_lorentzFactor_sq hW, mul_one]
    _ = W 0 + fluidAdiabaticRatio γ * W 4 := rho_mul_fluidEnthalpy hW.rho_pos.ne'

/-- Algebraic identity showing the normalized conservative-to-primitive quartic vanishes at speed
`v` when `(γ - 1) * ρ = γ * E - q * (1 + (γ - 1) * v^2)` and `M = q * v`. -/
lemma cons2Prim_quartic_algebra {γ ρ D E q v : ℝ} (hγ : γ - 1 ≠ 0) (hD : 0 < D)
    (hD2 : D ^ 2 * (1 - v ^ 2) = ρ ^ 2)
    (hrel : (γ - 1) * ρ = γ * E - q * (1 + (γ - 1) * v ^ 2)) :
    let M := q * v
    v ^ 4 + (-(2 * γ * (γ - 1) * M * E) / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v ^ 3 +
      ((γ ^ 2 * E ^ 2 + 2 * (γ - 1) * M ^ 2 - (γ - 1) ^ 2 * D ^ 2) /
        ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v ^ 2 +
      (-(2 * γ * M * E) / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v +
      M ^ 2 / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2)) = 0 := by
  intro M
  have hden : (γ - 1) ^ 2 * ((q * v) ^ 2 + D ^ 2) ≠ 0 :=
    (mul_pos (sq_pos_of_ne_zero hγ) (by positivity)).ne'
  calc v ^ 4 + (-(2 * γ * (γ - 1) * M * E) / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v ^ 3 +
        ((γ ^ 2 * E ^ 2 + 2 * (γ - 1) * M ^ 2 - (γ - 1) ^ 2 * D ^ 2) /
          ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v ^ 2 +
        (-(2 * γ * M * E) / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v +
        M ^ 2 / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))
      = v ^ 2 * ((γ * E - q * (1 + (γ - 1) * v ^ 2)) ^ 2 -
          (γ - 1) ^ 2 * (D ^ 2 * (1 - v ^ 2))) /
          ((γ - 1) ^ 2 * ((q * v) ^ 2 + D ^ 2)) := by dsimp only [M]; field
    _ = 0 := by rw [← hrel, hD2]; ring

end Papers.arxiv_2310_09566.Internal

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.IntegratingFactor
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Papers.arxiv_2305_17136.AmbientMechanics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Examples of Linear Nonholonomic Systems

Formalizes Section 2.4 ("Examples of linear nonholonomic systems") of Talamucci's paper
`arXiv:2305.17136v1`, built on `PaperLib.Dynamics.Nonholonomic` and
`Papers.arxiv_2305_17136.AmbientMechanics` (nonholonomic chains from Section 3.2 reside in
`NonholonomicChains.lean`).

## Main declarations

- **Introductory linearizations**: `fixedDirCoeff`, `fixedDirConstraint`,
  `fixedDirConstraint_iff_crossProduct_zero`, `rank_velJacobian_fixedDirConstraint`,
  `twoPointMixedLinearConstraint`.
- **Two-point planar kinematics (Example 6 & Remark `\label{2pti}`)**: `ex6ConstraintA`,
  `ex6ConstraintB`, `ex6ConstraintC`, `ex6_I`, `ex6_II`, `ex6_III`, `twoPointRodParam`,
  `twoPointRodParam_dist_sq`, `printed_twoPointRodParam_dist_sq_ne`,
  `twoPointRodParam_cond_a_zero`, `twoPointRodParam_cond_b_eq`, `twoPointRodParam_cond_c_eq`.
- **Two-point planar kinematics (Example 7)**: `ex7ConstraintB1`, `ex7ConstraintC1`,
  `ex7ConstraintD1_1`, `ex7ConstraintD1_2`, `ex7_I`, `ex7_II`, `ex7_III`, `ex7_IV`.
- **Two-point planar kinematics (Example 8)**: `ex8ConstraintA2`, `ex8ConstraintB2`,
  `ex8ConstraintC2`, `ex8_I`, `ex8_II`, `ex8_III`.
- **Spatial and surface pursuit (Example 9, `\label{constrpurs}`–`\label{purssupexpl}`)**:
  `freePursuitCoeff`, `freePursuitConstraint`, `freePursuitAlpha`,
  `freePursuitConstraint_iff_crossProduct_zero`, `freePursuitConstraint_iff_explicitLinearAlpha`,
  `rank_velJacobian_freePursuitConstraint`, `projTangentVec`, `pursuitProjVec`,
  `dotProduct_pursuitProj_grad_eq_zero`, `surfacePursuit_iff_purssupexpl`,
  `surfacePursuitVelMatrix`, `det_surfacePursuitVelMatrix`,
  `det_surfacePursuitVelMatrix_pursuitProj_eq_zero`, `surfacePursuitParamCoeffB`,
  `surfacePursuitParamCoeffC`, `surfacePursuit_param_reduction_g2`,
  `surfacePursuit_param_reduction_g1`, `surfacePursuit_flat_plane_constraints`,
  `surfacePursuit_flat_plane_param`.

## Source correspondence

`nonolesempi.tex`, Section 2.4.

## Formalization Notes

- `nonolesempi.tex`: prints $y_1 = q_2 + \frac{\ell}{2} \cos q_3$ instead of
  $\sin q_3$; repaired in `twoPointRodParam` and refuted in `printed_twoPointRodParam_dist_sq_ne`.
- `nonolesempi.tex` (Example 7 prose): writes "statement $III$ fails ... ${\dot P}_1 =
  {\dot P}_2$" instead of statement $IV$.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix

/-! ### Auxiliary coordinate and algebraic helpers -/

section Helpers

private lemma full_rank_of_rightInverse {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m) ℝ) (hBG : B * G = 1) : B.rank = m := by
  refine le_antisymm (by simpa [Fintype.card_fin] using B.rank_le_card_height) ?_
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = (1 : Matrix (Fin m) (Fin m) ℝ).rank := Matrix.rank_one.symm
    _ = (B * G).rank := by rw [hBG]
    _ ≤ B.rank := Matrix.rank_mul_le_left B G

private lemma cross_zero (u w : Fin 3 → ℝ) : (u ⨯₃ w) 0 = u 1 * w 2 - u 2 * w 1 := by
  simp [cross_apply]

private lemma cross_one (u w : Fin 3 → ℝ) : (u ⨯₃ w) 1 = u 2 * w 0 - u 0 * w 2 := by
  simp [cross_apply]

private lemma cross_two (u w : Fin 3 → ℝ) : (u ⨯₃ w) 2 = u 0 * w 1 - u 1 * w 0 := by
  simp [cross_apply]

private lemma fin2_ne_iff {a₁ b₁ a₂ b₂ : ℝ} :
    (![a₁, b₁] : Fin 2 → ℝ) ≠ ![a₂, b₂] ↔ a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
  rw [ne_eq, funext_iff, not_forall]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi], ?_⟩
  rintro (h | h)
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private lemma fin2_ne_zero_iff {a b : ℝ} : (![a, b] : Fin 2 → ℝ) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  have hz : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
  rw [hz, fin2_ne_iff]

private lemma fin3_dotProduct_pos_of_ne_zero {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    0 < dotProduct g g := by
  have hnn : 0 ≤ dotProduct g g := by
    simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hg ?_)
  simp only [dotProduct, Fin.sum_univ_three, ← sq] at h0
  ext i; fin_cases i <;> exact sq_eq_zero_iff.mp (by
    dsimp; nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)])

private lemma sum_two_coeff {n : ℕ} (f v : Fin n → ℝ) {k0 k1 : Fin n} (hne : k0 ≠ k1)
    (hrest : ∀ j : Fin n, j ≠ k0 → j ≠ k1 → f j = 0) :
    ∑ j : Fin n, f j * v j = f k0 * v k0 + f k1 * v k1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k1⟩),
    Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
  have hj1 := (Finset.mem_erase.mp hj).1
  have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  rw [hrest j hj0 hj1, zero_mul]

end Helpers

/-! ### Introductory linearizations of parallelism and two-point kinematics -/

section IntroLinearizations

/-- Linear constraint matrix coefficients for fixed-direction parallelism
`β * ẋᵢ - α * ẏᵢ = 0` (`ν < N`) and `γ * ẋᵢ - α * żᵢ = 0` (`N ≤ ν`). -/
def fixedDirCoeff (N : ℕ) (vDir : Fin 3 → ℝ) :
    Fin (2 * N) → Fin (3 * N) → (Fin (3 * N) → ℝ) → ℝ → ℝ :=
  fun ν k _ _ ↦
    if ν.val < N then
      if k.val = 3 * ν.val then vDir 1 else if k.val = 3 * ν.val + 1 then -vDir 0 else 0
    else
      if k.val = 3 * (ν.val - N) then vDir 2
      else if k.val = 3 * (ν.val - N) + 2 then -vDir 0 else 0

theorem fixedDirCoeff_def (N : ℕ) (vDir : Fin 3 → ℝ) :
    fixedDirCoeff N vDir = fun ν k _ _ ↦
      if ν.val < N then
        if k.val = 3 * ν.val then vDir 1 else if k.val = 3 * ν.val + 1 then -vDir 0 else 0
      else
        if k.val = 3 * (ν.val - N) then vDir 2
        else if k.val = 3 * (ν.val - N) + 2 then -vDir 0 else 0 := by rfl

@[simp] theorem fixedDirCoeff_apply (N : ℕ) (vDir : Fin 3 → ℝ) (ν : Fin (2 * N))
    (k : Fin (3 * N)) (q : Fin (3 * N) → ℝ) (t : ℝ) :
    fixedDirCoeff N vDir ν k q t =
      if ν.val < N then
        if k.val = 3 * ν.val then vDir 1 else if k.val = 3 * ν.val + 1 then -vDir 0 else 0
      else
        if k.val = 3 * (ν.val - N) then vDir 2
        else if k.val = 3 * (ν.val - N) + 2 then -vDir 0 else 0 := by rfl

/-- The `2N` linear kinematic constraints expressing velocities parallel to `vDir = (α, β, γ)`
via `Dynamics.linearConstraint`. -/
noncomputable def fixedDirConstraint (N : ℕ) (vDir : Fin 3 → ℝ) :
    Fin (2 * N) → (Fin (3 * N) → ℝ) → (Fin (3 * N) → ℝ) → ℝ → ℝ :=
  linearConstraint (fixedDirCoeff N vDir) (fun _ _ _ ↦ 0)

theorem fixedDirConstraint_def (N : ℕ) (vDir : Fin 3 → ℝ) :
    fixedDirConstraint N vDir = linearConstraint (fixedDirCoeff N vDir) (fun _ _ _ ↦ 0) := by rfl

@[simp] theorem fixedDirConstraint_apply (N : ℕ) (vDir : Fin 3 → ℝ) (ν : Fin (2 * N))
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    fixedDirConstraint N vDir ν q v t =
      ∑ j : Fin (3 * N), fixedDirCoeff N vDir ν j q t * v j := by
  simp [fixedDirConstraint, linearConstraint_apply]

theorem fixedDirConstraint_apply_left {N : ℕ} {vDir : Fin 3 → ℝ} {ν : Fin (2 * N)}
    (hν : ν.val < N) (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    fixedDirConstraint N vDir ν q v t =
      vDir 1 * (particleVecEquiv N).symm v ⟨ν.val, hν⟩ 0 -
        vDir 0 * (particleVecEquiv N).symm v ⟨ν.val, hν⟩ 1 := by
  have hνlt := ν.isLt
  let k0 : Fin (3 * N) := ⟨3 * ν.val, by omega⟩
  let k1 : Fin (3 * N) := ⟨3 * ν.val + 1, by omega⟩
  have hne : k0 ≠ k1 := Fin.ext_iff.not.mpr (by dsimp [k0, k1]; omega)
  rw [fixedDirConstraint_apply, sum_two_coeff _ v hne fun j hj0 hj1 ↦ by
    have h0 : j.val ≠ 3 * ν.val := Fin.ext_iff.not.mp hj0
    have h1 : j.val ≠ 3 * ν.val + 1 := Fin.ext_iff.not.mp hj1
    simp only [fixedDirCoeff_apply, hν, ↓reduceIte, h0, h1]]
  have hk0 : k0.val = 3 * ν.val := rfl
  have hk1 : k1.val = 3 * ν.val + 1 := rfl
  have hne1 : ¬(3 * ν.val + 1 = 3 * ν.val) := by omega
  simp only [fixedDirCoeff_apply, hν, ↓reduceIte, hk0, hk1, hne1,
    particleVecEquiv_symm_apply, Fin.val_zero, Fin.val_one, add_zero]
  dsimp [k0, k1]; ring

theorem fixedDirConstraint_apply_right {N : ℕ} {vDir : Fin 3 → ℝ} {ν : Fin (2 * N)}
    (hν : N ≤ ν.val) (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    fixedDirConstraint N vDir ν q v t =
      vDir 2 * (particleVecEquiv N).symm v ⟨ν.val - N, by have := ν.isLt; omega⟩ 0 -
        vDir 0 * (particleVecEquiv N).symm v ⟨ν.val - N, by have := ν.isLt; omega⟩ 2 := by
  have hνlt := ν.isLt; have hnot : ¬ν.val < N := not_lt.mpr hν
  let k0 : Fin (3 * N) := ⟨3 * (ν.val - N), by omega⟩
  let k2 : Fin (3 * N) := ⟨3 * (ν.val - N) + 2, by omega⟩
  have hne : k0 ≠ k2 := Fin.ext_iff.not.mpr (by dsimp [k0, k2]; omega)
  rw [fixedDirConstraint_apply, sum_two_coeff _ v hne fun j hj0 hj2 ↦ by
    have h0 : j.val ≠ 3 * (ν.val - N) := Fin.ext_iff.not.mp hj0
    have h2 : j.val ≠ 3 * (ν.val - N) + 2 := Fin.ext_iff.not.mp hj2
    simp only [fixedDirCoeff_apply, hnot, ↓reduceIte, h0, h2]]
  have hk0 : k0.val = 3 * (ν.val - N) := rfl
  have hk2 : k2.val = 3 * (ν.val - N) + 2 := rfl
  have hne2 : ¬(3 * (ν.val - N) + 2 = 3 * (ν.val - N)) := by omega
  simp only [fixedDirCoeff_apply, hnot, ↓reduceIte, hk0, hk2, hne2,
    particleVecEquiv_symm_apply, Fin.val_zero, Fin.val_two, add_zero]
  dsimp [k0, k2]; ring

/-- When `vDir 0 ≠ 0`, the `2N` linear constraints `fixedDirConstraint N vDir` are equivalent to
vanishing of all cross products `Ṗᵢ ×₃ vDir = 0`. -/
theorem fixedDirConstraint_iff_crossProduct_zero (N : ℕ) {vDir : Fin 3 → ℝ} (hα : vDir 0 ≠ 0)
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    (∀ ν : Fin (2 * N), fixedDirConstraint N vDir ν q v t = 0) ↔
      ∀ i : Fin N, (particleVecEquiv N).symm v i ⨯₃ vDir = 0 := by
  let V := (particleVecEquiv N).symm v
  constructor
  · intro h i; have hi := i.isLt
    have h1 := h ⟨i.val, by omega⟩
    have h2 := h ⟨N + i.val, by omega⟩
    rw [fixedDirConstraint_apply_left (by dsimp; omega)] at h1
    rw [fixedDirConstraint_apply_right (by dsimp; omega)] at h2
    have hid : (⟨N + i.val - N, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    rw [hid] at h2
    ext c; fin_cases c <;> simp only [Pi.zero_apply]
    · change (V i ⨯₃ vDir) 0 = 0; rw [cross_zero]
      have hmul : vDir 0 * (V i 1 * vDir 2 - V i 2 * vDir 1) = 0 := by
        have heq : vDir 0 * (V i 1 * vDir 2 - V i 2 * vDir 1) =
            vDir 1 * (vDir 2 * V i 0 - vDir 0 * V i 2) -
              vDir 2 * (vDir 1 * V i 0 - vDir 0 * V i 1) := by ring
        rw [heq, h2, h1]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hα
    · change (V i ⨯₃ vDir) 1 = 0; rw [cross_one]; linarith [h2]
    · change (V i ⨯₃ vDir) 2 = 0; rw [cross_two]; linarith [h1]
  · intro h ν; have hν := ν.isLt
    by_cases hlt : ν.val < N
    · rw [fixedDirConstraint_apply_left hlt]
      have hc := congrFun (h ⟨ν.val, hlt⟩) 2; rw [cross_two, Pi.zero_apply] at hc
      linarith [hc]
    · have hge : N ≤ ν.val := not_lt.mp hlt
      rw [fixedDirConstraint_apply_right hge]
      have hc := congrFun (h ⟨ν.val - N, by omega⟩) 1; rw [cross_one, Pi.zero_apply] at hc
      linarith [hc]

/-- Full rank `2 * N` of the velocity Jacobian of `fixedDirConstraint N vDir` when
`vDir 0 ≠ 0`. -/
theorem rank_velJacobian_fixedDirConstraint (N : ℕ) {vDir : Fin 3 → ℝ} (hα : vDir 0 ≠ 0)
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    (velJacobian (fixedDirConstraint N vDir) q v t).rank = 2 * N := by
  let dep : Fin (2 * N) → Fin (3 * N) := fun ν ↦
    if hν : ν.val < N then ⟨3 * ν.val + 1, by omega⟩
    else ⟨3 * (ν.val - N) + 2, by have := ν.isLt; omega⟩
  have hvp : ∀ i j : Fin (2 * N),
      velPartial (dep j) (fixedDirConstraint N vDir i) q v t =
        if i = j then -vDir 0 else 0 := by
    intro i j; have hi := i.isLt; have hj := j.isLt
    rw [fixedDirConstraint, velPartial_linearConstraint, fixedDirCoeff_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hlt : i.val < N
      · have hdep : (dep i).val = 3 * i.val + 1 := by simp [dep, hlt]
        simp only [hlt, ↓reduceIte, hdep]; split_ifs <;> first | omega | rfl
      · have hdep : (dep i).val = 3 * (i.val - N) + 2 := by simp [dep, hlt]
        simp only [hlt, ↓reduceIte, hdep]; split_ifs <;> first | omega | rfl
    · have hne : i.val ≠ j.val := Fin.ext_iff.not.mp hij
      simp only [hij, ↓reduceIte]
      by_cases hi1 : i.val < N <;> by_cases hj1 : j.val < N
      · have hdep : (dep j).val = 3 * j.val + 1 := by simp [dep, hj1]
        simp only [hi1, ↓reduceIte, hdep]; split_ifs <;> first | omega | rfl
      · have hdep : (dep j).val = 3 * (j.val - N) + 2 := by simp [dep, hj1]
        simp only [hi1, ↓reduceIte, hdep]; split_ifs <;> first | omega | rfl
      · have hdep : (dep j).val = 3 * j.val + 1 := by simp [dep, hj1]
        simp only [hi1, ↓reduceIte, hdep]; split_ifs <;> first | omega | rfl
      · have hdep : (dep j).val = 3 * (j.val - N) + 2 := by simp [dep, hj1]
        simp only [hi1, ↓reduceIte, hdep]; split_ifs <;> first | omega | rfl
  let G : Matrix (Fin (3 * N)) (Fin (2 * N)) ℝ :=
    Matrix.of fun k ν ↦ if k = dep ν then (-vDir 0)⁻¹ else 0
  refine full_rank_of_rightInverse _ G ?_
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (dep j)
    (fun k _ hkj ↦ by simp [G, hkj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hG : G (dep j) j = (-vDir 0)⁻¹ := by simp [G]
  rw [hG, velJacobian_apply, hvp i j]
  split_ifs with hij
  · subst hij; rw [Matrix.one_apply_eq]; exact mul_inv_cancel₀ (neg_ne_zero.mpr hα)
  · rw [zero_mul, Matrix.one_apply_ne hij]

/-- Linear two-point constraints `Ṗ₂ · (P₂ - P₁) = 0` and `Ṗ₁ ×₃ (P₂ - P₁) = 0` for `N = 2`
particles in `ℝ³`. -/
def twoPointMixedLinearConstraint :
    Fin 4 → (Fin 6 → ℝ) → (Fin 6 → ℝ) → ℝ → ℝ :=
  fun ν q v _ ↦
    let P1 := (particleVecEquiv 2).symm q 0
    let P2 := (particleVecEquiv 2).symm q 1
    let V1 := (particleVecEquiv 2).symm v 0
    let V2 := (particleVecEquiv 2).symm v 1
    let d := P2 - P1
    match ν with
    | 0 => dotProduct V2 d
    | 1 => (V1 ⨯₃ d) 0
    | 2 => (V1 ⨯₃ d) 1
    | 3 => (V1 ⨯₃ d) 2

theorem twoPointMixedLinearConstraint_def :
    twoPointMixedLinearConstraint = fun ν q v _ ↦
      let P1 := (particleVecEquiv 2).symm q 0
      let P2 := (particleVecEquiv 2).symm q 1
      let V1 := (particleVecEquiv 2).symm v 0
      let V2 := (particleVecEquiv 2).symm v 1
      let d := P2 - P1
      match ν with
      | 0 => dotProduct V2 d
      | 1 => (V1 ⨯₃ d) 0
      | 2 => (V1 ⨯₃ d) 1
      | 3 => (V1 ⨯₃ d) 2 := by rfl

@[simp] theorem twoPointMixedLinearConstraint_apply (ν : Fin 4) (q v : Fin 6 → ℝ) (t : ℝ) :
    twoPointMixedLinearConstraint ν q v t =
      let P1 := (particleVecEquiv 2).symm q 0
      let P2 := (particleVecEquiv 2).symm q 1
      let V1 := (particleVecEquiv 2).symm v 0
      let V2 := (particleVecEquiv 2).symm v 1
      let d := P2 - P1
      match ν with
      | 0 => dotProduct V2 d
      | 1 => (V1 ⨯₃ d) 0
      | 2 => (V1 ⨯₃ d) 1
      | 3 => (V1 ⨯₃ d) 2 := by rfl

theorem twoPointMixedLinearConstraint_iff (q v : Fin 6 → ℝ) (t : ℝ) :
    (∀ ν : Fin 4, twoPointMixedLinearConstraint ν q v t = 0) ↔
      dotProduct ((particleVecEquiv 2).symm v 1)
          ((particleVecEquiv 2).symm q 1 - (particleVecEquiv 2).symm q 0) = 0 ∧
        (particleVecEquiv 2).symm v 0 ⨯₃
          ((particleVecEquiv 2).symm q 1 - (particleVecEquiv 2).symm q 0) = 0 := by
  constructor
  · intro h
    refine ⟨h 0, ?_⟩
    ext c; fin_cases c
    · exact h 1
    · exact h 2
    · exact h 3
  · rintro ⟨h0, hcross⟩ ν
    fin_cases ν
    · exact h0
    · exact congrFun hcross 0
    · exact congrFun hcross 1
    · exact congrFun hcross 2

end IntroLinearizations

/-! ### Two-point planar kinematics (Example 6) and the rod parametrization -/

section Example6

/-- Planar two-point constant-distance kinematic constraint
`(x₁ - x₂)(ẋ₁ - ẋ₂) + (y₁ - y₂)(ẏ₁ - ẏ₂) = 0`. -/
def ex6ConstraintA : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * (v 0 - v 2) + (q 1 - q 3) * (v 1 - v 3)
theorem ex6ConstraintA_def :
    ex6ConstraintA = fun q v _ ↦ (q 0 - q 2) * (v 0 - v 2) + (q 1 - q 3) * (v 1 - v 3) := by rfl
@[simp] theorem ex6ConstraintA_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex6ConstraintA q v t = (q 0 - q 2) * (v 0 - v 2) + (q 1 - q 3) * (v 1 - v 3) := by rfl

/-- Planar two-point equal-speed kinematic constraint `‖Ṗ₁‖² - ‖Ṗ₂‖² = 0`. -/
def ex6ConstraintB : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun _ v _ ↦ (v 0 ^ 2 + v 1 ^ 2) - (v 2 ^ 2 + v 3 ^ 2)
theorem ex6ConstraintB_def :
    ex6ConstraintB = fun _ v _ ↦ (v 0 ^ 2 + v 1 ^ 2) - (v 2 ^ 2 + v 3 ^ 2) := by rfl
@[simp] theorem ex6ConstraintB_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex6ConstraintB q v t = (v 0 ^ 2 + v 1 ^ 2) - (v 2 ^ 2 + v 3 ^ 2) := by rfl

theorem ex6ConstraintB_eq_factor (q v : Fin 4 → ℝ) (t : ℝ) :
    ex6ConstraintB q v t = (v 0 + v 2) * (v 0 - v 2) + (v 1 + v 3) * (v 1 - v 3) := by
  simp only [ex6ConstraintB_apply]; ring

/-- Planar two-point midpoint-parallelism constraint
`(x₁ - x₂)(ẏ₁ + ẏ₂) - (y₁ - y₂)(ẋ₁ + ẋ₂) = 0`. -/
def ex6ConstraintC : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * (v 1 + v 3) - (q 1 - q 3) * (v 0 + v 2)
theorem ex6ConstraintC_def :
    ex6ConstraintC = fun q v _ ↦ (q 0 - q 2) * (v 1 + v 3) - (q 1 - q 3) * (v 0 + v 2) := by rfl
@[simp] theorem ex6ConstraintC_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex6ConstraintC q v t = (q 0 - q 2) * (v 1 + v 3) - (q 1 - q 3) * (v 0 + v 2) := by rfl

/-- Constant-distance and midpoint-parallelism constraints imply equal speeds whenever
`P₁ ≠ P₂`. -/
theorem ex6_I {q v : Fin 4 → ℝ} {t : ℝ} (ha : ex6ConstraintA q v t = 0)
    (hc : ex6ConstraintC q v t = 0) (hne : (![q 0, q 1] : Fin 2 → ℝ) ≠ ![q 2, q 3]) :
    ex6ConstraintB q v t = 0 := by
  simp only [ex6ConstraintA_apply] at ha
  simp only [ex6ConstraintC_apply] at hc
  rw [ex6ConstraintB_eq_factor]
  rcases fin2_ne_iff.mp hne with hx | hy
  · have hdx : q 0 - q 2 ≠ 0 := sub_ne_zero.mpr hx
    exact mul_left_cancel₀ hdx
      (by linear_combination (v 0 + v 2) * ha + (v 1 - v 3) * hc)
  · have hdy : q 1 - q 3 ≠ 0 := sub_ne_zero.mpr hy
    exact mul_left_cancel₀ hdy
      (by linear_combination (v 1 + v 3) * ha - (v 0 - v 2) * hc)

/-- Constant-distance and equal-speed constraints imply midpoint parallelism whenever
`Ṗ₁ ≠ Ṗ₂`. -/
theorem ex6_II {q v : Fin 4 → ℝ} {t : ℝ} (ha : ex6ConstraintA q v t = 0)
    (hb : ex6ConstraintB q v t = 0) (hne : (![v 0, v 1] : Fin 2 → ℝ) ≠ ![v 2, v 3]) :
    ex6ConstraintC q v t = 0 := by
  simp only [ex6ConstraintA_apply] at ha
  rw [ex6ConstraintB_eq_factor] at hb
  simp only [ex6ConstraintC_apply]
  rcases fin2_ne_iff.mp hne with hx | hy
  · have hdv : v 0 - v 2 ≠ 0 := sub_ne_zero.mpr hx
    exact mul_left_cancel₀ hdv
      (by linear_combination (v 1 + v 3) * ha - (q 1 - q 3) * hb)
  · have hdv : v 1 - v 3 ≠ 0 := sub_ne_zero.mpr hy
    exact mul_left_cancel₀ hdv
      (by linear_combination -(v 0 + v 2) * ha + (q 0 - q 2) * hb)

/-- Equal-speed and midpoint-parallelism constraints imply constant distance whenever
`Ṗ₁ + Ṗ₂ ≠ 0`. -/
theorem ex6_III {q v : Fin 4 → ℝ} {t : ℝ} (hb : ex6ConstraintB q v t = 0)
    (hc : ex6ConstraintC q v t = 0) (hne : (![v 0 + v 2, v 1 + v 3] : Fin 2 → ℝ) ≠ 0) :
    ex6ConstraintA q v t = 0 := by
  rw [ex6ConstraintB_eq_factor] at hb
  simp only [ex6ConstraintC_apply] at hc
  simp only [ex6ConstraintA_apply]
  rcases fin2_ne_zero_iff.mp hne with hx | hy
  · exact mul_left_cancel₀ hx
      (by linear_combination (q 0 - q 2) * hb - (v 1 - v 3) * hc)
  · exact mul_left_cancel₀ hy
      (by linear_combination (q 1 - q 3) * hb + (v 0 - v 2) * hc)

/-- Repaired holonomic parametrization of two planar points at constant distance `ℓ`,
setting `y₁ = q₂ + (ℓ / 2) * sin q₃`. -/
noncomputable def twoPointRodParam (ℓ : ℝ) (q : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![q 0 + (ℓ / 2) * Real.cos (q 2), q 1 + (ℓ / 2) * Real.sin (q 2),
    q 0 - (ℓ / 2) * Real.cos (q 2), q 1 - (ℓ / 2) * Real.sin (q 2)]

theorem twoPointRodParam_def (ℓ : ℝ) (q : Fin 3 → ℝ) :
    twoPointRodParam ℓ q =
      ![q 0 + (ℓ / 2) * Real.cos (q 2), q 1 + (ℓ / 2) * Real.sin (q 2),
        q 0 - (ℓ / 2) * Real.cos (q 2), q 1 - (ℓ / 2) * Real.sin (q 2)] := by rfl

@[simp] theorem twoPointRodParam_apply (ℓ : ℝ) (q : Fin 3 → ℝ) (a : Fin 4) :
    twoPointRodParam ℓ q a =
      ![q 0 + (ℓ / 2) * Real.cos (q 2), q 1 + (ℓ / 2) * Real.sin (q 2),
        q 0 - (ℓ / 2) * Real.cos (q 2), q 1 - (ℓ / 2) * Real.sin (q 2)] a := by rfl

/-- Squared Euclidean distance `(x₁ - x₂)² + (y₁ - y₂)²` along `twoPointRodParam ℓ q` equals `ℓ²`.
-/
theorem twoPointRodParam_dist_sq (ℓ : ℝ) (q : Fin 3 → ℝ) :
    (twoPointRodParam ℓ q 0 - twoPointRodParam ℓ q 2) ^ 2 +
      (twoPointRodParam ℓ q 1 - twoPointRodParam ℓ q 3) ^ 2 = ℓ ^ 2 := by
  simp only [twoPointRodParam_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (q 0 + ℓ / 2 * Real.cos (q 2) - (q 0 - ℓ / 2 * Real.cos (q 2))) ^ 2 +
        (q 1 + ℓ / 2 * Real.sin (q 2) - (q 1 - ℓ / 2 * Real.sin (q 2))) ^ 2
      = ℓ ^ 2 * (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2) := by ring
    _ = ℓ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Counterexample showing the `y₁ = q₂ + (ℓ / 2) * cos q₃` formula fails the constant-length
invariant whenever `ℓ ≠ 0` at `q₃ = 0`. -/
theorem printed_twoPointRodParam_dist_sq_ne {ℓ : ℝ} (hℓ : ℓ ≠ 0) (q₀ q₁ : ℝ) :
    let x₁ := q₀ + (ℓ / 2) * Real.cos 0
    let y₁ := q₁ + (ℓ / 2) * Real.cos 0
    let x₂ := q₀ - (ℓ / 2) * Real.cos 0
    let y₂ := q₁ - (ℓ / 2) * Real.sin 0
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≠ ℓ ^ 2 := by
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
  intro h
  have hsq : ℓ ^ 2 = 0 := by linarith
  exact hℓ (sq_eq_zero_iff.mp hsq)

private lemma partialDeriv_rod_cos {ℓ : ℝ} (q : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    partialDeriv i (fun q' : Fin 3 → ℝ ↦ q' 0 + s * (ℓ / 2) * Real.cos (q' 2)) q =
      (if i = 0 then 1 else 0) +
        (if i = 2 then -s * (ℓ / 2) * Real.sin (q 2) else 0) := by
  have h0 : HasFDerivAt (fun q' : Fin 3 → ℝ ↦ q' 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) q :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 q
  have h2 : HasFDerivAt (fun q' : Fin 3 → ℝ ↦ q' 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) q :=
    hasFDerivAt_apply (𝕜 := ℝ) 2 q
  have hcos : HasFDerivAt (Real.cos ∘ fun q' : Fin 3 → ℝ ↦ q' 2)
      ((-Real.sin (q 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) q :=
    (Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt q h2
  have hsum : HasFDerivAt (fun q' : Fin 3 → ℝ ↦ q' 0 + s * (ℓ / 2) * Real.cos (q' 2))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (s * (ℓ / 2)) • ((-Real.sin (q 2)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)) q :=
    h0.add (hcos.const_mul (s * (ℓ / 2)))
  rw [partialDeriv_apply, hsum.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  fin_cases i <;> simp

private lemma partialDeriv_rod_sin {ℓ : ℝ} (q : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    partialDeriv i (fun q' : Fin 3 → ℝ ↦ q' 1 + s * (ℓ / 2) * Real.sin (q' 2)) q =
      (if i = 1 then 1 else 0) +
        (if i = 2 then s * (ℓ / 2) * Real.cos (q 2) else 0) := by
  have h1 : HasFDerivAt (fun q' : Fin 3 → ℝ ↦ q' 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) q :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 q
  have h2 : HasFDerivAt (fun q' : Fin 3 → ℝ ↦ q' 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) q :=
    hasFDerivAt_apply (𝕜 := ℝ) 2 q
  have hsin : HasFDerivAt (Real.sin ∘ fun q' : Fin 3 → ℝ ↦ q' 2)
      ((Real.cos (q 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) q :=
    (Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q h2
  have hsum : HasFDerivAt (fun q' : Fin 3 → ℝ ↦ q' 1 + s * (ℓ / 2) * Real.sin (q' 2))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        (s * (ℓ / 2)) • ((Real.cos (q 2)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)) q :=
    h1.add (hsin.const_mul (s * (ℓ / 2)))
  rw [partialDeriv_apply, hsum.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  fin_cases i <;> simp

/-- Induced ambient velocity along `twoPointRodParam ℓ` via `AmbientMechanics.lagrangianVel`. -/
theorem lagrangianVel_twoPointRodParam (ℓ : ℝ) (q dq : Fin 3 → ℝ) (t : ℝ) :
    lagrangianVel (fun q' _ ↦ twoPointRodParam ℓ q') q dq t =
      ![dq 0 - (ℓ / 2) * Real.sin (q 2) * dq 2,
        dq 1 + (ℓ / 2) * Real.cos (q 2) * dq 2,
        dq 0 + (ℓ / 2) * Real.sin (q 2) * dq 2,
        dq 1 - (ℓ / 2) * Real.cos (q 2) * dq 2] := by
  ext a
  rw [lagrangianVel_apply, timeParamPartial_apply, deriv_const, add_zero, Fin.sum_univ_three]
  simp only [posParamPartial_apply]
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
  · have hf : (fun q' ↦ twoPointRodParam ℓ q' 0) =
        fun q' ↦ q' 0 + (1 : ℝ) * (ℓ / 2) * Real.cos (q' 2) :=
      funext fun q' ↦ by simp [twoPointRodParam_apply]
    simp only [hf, partialDeriv_rod_cos]; simp; ring
  · have hf : (fun q' ↦ twoPointRodParam ℓ q' 1) =
        fun q' ↦ q' 1 + (1 : ℝ) * (ℓ / 2) * Real.sin (q' 2) :=
      funext fun q' ↦ by simp [twoPointRodParam_apply]
    simp only [hf, partialDeriv_rod_sin]; simp
  · have hf : (fun q' ↦ twoPointRodParam ℓ q' 2) =
        fun q' ↦ q' 0 + (-1 : ℝ) * (ℓ / 2) * Real.cos (q' 2) :=
      funext fun q' ↦ by simp [twoPointRodParam_apply]; ring
    simp only [hf, partialDeriv_rod_cos]; simp
  · have hf : (fun q' ↦ twoPointRodParam ℓ q' 3) =
        fun q' ↦ q' 1 + (-1 : ℝ) * (ℓ / 2) * Real.sin (q' 2) :=
      funext fun q' ↦ by simp [twoPointRodParam_apply]; ring
    simp only [hf, partialDeriv_rod_sin]; simp; ring

/-- The constant-distance constraint vanishes identically along every velocity induced by
`twoPointRodParam ℓ`. -/
theorem twoPointRodParam_cond_a_zero (ℓ : ℝ) (q dq : Fin 3 → ℝ) (t : ℝ) :
    ex6ConstraintA (twoPointRodParam ℓ q)
      (lagrangianVel (fun q' _ ↦ twoPointRodParam ℓ q') q dq t) t = 0 := by
  rw [lagrangianVel_twoPointRodParam, ex6ConstraintA_apply]
  simp only [twoPointRodParam_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Equal-speed constraint in `(q₁, q₂, q₃, q̇₁, q̇₂, q̇₃)` coordinates along
`twoPointRodParam ℓ`. -/
theorem twoPointRodParam_cond_b_eq (ℓ : ℝ) (q dq : Fin 3 → ℝ) (t : ℝ) :
    ex6ConstraintB (twoPointRodParam ℓ q)
        (lagrangianVel (fun q' _ ↦ twoPointRodParam ℓ q') q dq t) t =
      -2 * ℓ * (dq 2 * (dq 0 * Real.sin (q 2) - dq 1 * Real.cos (q 2))) := by
  rw [lagrangianVel_twoPointRodParam, ex6ConstraintB_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Midpoint-parallelism constraint in `(q₁, q₂, q₃, q̇₁, q̇₂, q̇₃)` coordinates along
`twoPointRodParam ℓ`. -/
theorem twoPointRodParam_cond_c_eq (ℓ : ℝ) (q dq : Fin 3 → ℝ) (t : ℝ) :
    ex6ConstraintC (twoPointRodParam ℓ q)
        (lagrangianVel (fun q' _ ↦ twoPointRodParam ℓ q') q dq t) t =
      -2 * ℓ * (dq 0 * Real.sin (q 2) - dq 1 * Real.cos (q 2)) := by
  rw [lagrangianVel_twoPointRodParam, ex6ConstraintC_apply]
  simp only [twoPointRodParam_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem twoPointRodParam_cond_b_iff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (q dq : Fin 3 → ℝ) (t : ℝ) :
    ex6ConstraintB (twoPointRodParam ℓ q)
        (lagrangianVel (fun q' _ ↦ twoPointRodParam ℓ q') q dq t) t = 0 ↔
      dq 2 * (dq 0 * Real.sin (q 2) - dq 1 * Real.cos (q 2)) = 0 := by
  rw [twoPointRodParam_cond_b_eq, mul_eq_zero]
  simp [hℓ]

theorem twoPointRodParam_cond_c_iff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (q dq : Fin 3 → ℝ) (t : ℝ) :
    ex6ConstraintC (twoPointRodParam ℓ q)
        (lagrangianVel (fun q' _ ↦ twoPointRodParam ℓ q') q dq t) t = 0 ↔
      dq 0 * Real.sin (q 2) - dq 1 * Real.cos (q 2) = 0 := by
  rw [twoPointRodParam_cond_c_eq, mul_eq_zero]
  simp [hℓ]

end Example6

/-! ### Two planar points with parallel or orthogonal velocities (Example 7) -/

section Example7

/-- Planar two-point parallel-velocities constraint `ẋ₁ ẏ₂ - ẋ₂ ẏ₁ = 0`. -/
def ex7ConstraintB1 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun _ v _ ↦ v 0 * v 3 - v 2 * v 1
theorem ex7ConstraintB1_def :
    ex7ConstraintB1 = fun _ v _ ↦ v 0 * v 3 - v 2 * v 1 := by rfl
@[simp] theorem ex7ConstraintB1_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex7ConstraintB1 q v t = v 0 * v 3 - v 2 * v 1 := by rfl

/-- Planar two-point constraint expressing midpoint velocity orthogonal to the segment:
`(x₁ - x₂)(ẋ₁ + ẋ₂) + (y₁ - y₂)(ẏ₁ + ẏ₂) = 0`. -/
def ex7ConstraintC1 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * (v 0 + v 2) + (q 1 - q 3) * (v 1 + v 3)
theorem ex7ConstraintC1_def :
    ex7ConstraintC1 = fun q v _ ↦ (q 0 - q 2) * (v 0 + v 2) + (q 1 - q 3) * (v 1 + v 3) := by rfl
@[simp] theorem ex7ConstraintC1_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex7ConstraintC1 q v t = (q 0 - q 2) * (v 0 + v 2) + (q 1 - q 3) * (v 1 + v 3) := by rfl

/-- Planar two-point constraint expressing first-particle velocity orthogonal to the segment:
`(x₁ - x₂) ẋ₁ + (y₁ - y₂) ẏ₁ = 0`. -/
def ex7ConstraintD1_1 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1
theorem ex7ConstraintD1_1_def :
    ex7ConstraintD1_1 = fun q v _ ↦ (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1 := by rfl
@[simp] theorem ex7ConstraintD1_1_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex7ConstraintD1_1 q v t = (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1 := by rfl

/-- Planar two-point constraint expressing second-particle velocity orthogonal to the segment:
`(x₁ - x₂) ẋ₂ + (y₁ - y₂) ẏ₂ = 0`. -/
def ex7ConstraintD1_2 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * v 2 + (q 1 - q 3) * v 3
theorem ex7ConstraintD1_2_def :
    ex7ConstraintD1_2 = fun q v _ ↦ (q 0 - q 2) * v 2 + (q 1 - q 3) * v 3 := by rfl
@[simp] theorem ex7ConstraintD1_2_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex7ConstraintD1_2 q v t = (q 0 - q 2) * v 2 + (q 1 - q 3) * v 3 := by rfl

/-- Individual orthogonality of both velocities to the segment implies constant distance, parallel
velocities, and orthogonal midpoint velocity whenever `P₁ ≠ P₂`. -/
theorem ex7_I {q v : Fin 4 → ℝ} {t : ℝ} (hd1 : ex7ConstraintD1_1 q v t = 0)
    (hd2 : ex7ConstraintD1_2 q v t = 0) (hne : (![q 0, q 1] : Fin 2 → ℝ) ≠ ![q 2, q 3]) :
    ex6ConstraintA q v t = 0 ∧ ex7ConstraintB1 q v t = 0 ∧ ex7ConstraintC1 q v t = 0 := by
  simp only [ex7ConstraintD1_1_apply] at hd1
  simp only [ex7ConstraintD1_2_apply] at hd2
  refine ⟨?_, ?_, ?_⟩
  · simp only [ex6ConstraintA_apply]; linarith
  · simp only [ex7ConstraintB1_apply]
    rcases fin2_ne_iff.mp hne with hx | hy
    · exact mul_left_cancel₀ (sub_ne_zero.mpr hx)
        (by linear_combination v 3 * hd1 - v 1 * hd2)
    · exact mul_left_cancel₀ (sub_ne_zero.mpr hy)
        (by linear_combination -v 2 * hd1 + v 0 * hd2)
  · simp only [ex7ConstraintC1_apply]; linarith

/-- Constant distance and orthogonal midpoint velocity imply parallel velocities and individual
orthogonality whenever `P₁ ≠ P₂`. -/
theorem ex7_II {q v : Fin 4 → ℝ} {t : ℝ} (ha : ex6ConstraintA q v t = 0)
    (hc1 : ex7ConstraintC1 q v t = 0) (hne : (![q 0, q 1] : Fin 2 → ℝ) ≠ ![q 2, q 3]) :
    ex7ConstraintB1 q v t = 0 ∧ ex7ConstraintD1_1 q v t = 0 ∧ ex7ConstraintD1_2 q v t = 0 := by
  simp only [ex6ConstraintA_apply] at ha
  simp only [ex7ConstraintC1_apply] at hc1
  have hd1 : ex7ConstraintD1_1 q v t = 0 := by
    simp only [ex7ConstraintD1_1_apply]; linarith
  have hd2 : ex7ConstraintD1_2 q v t = 0 := by
    simp only [ex7ConstraintD1_2_apply]; linarith
  exact ⟨(ex7_I hd1 hd2 hne).2.1, hd1, hd2⟩

/-- Parallel velocities and orthogonal midpoint velocity imply individual orthogonality whenever
`Ṗ₁ + Ṗ₂ ≠ 0`. -/
theorem ex7_III {q v : Fin 4 → ℝ} {t : ℝ} (hb1 : ex7ConstraintB1 q v t = 0)
    (hc1 : ex7ConstraintC1 q v t = 0) (hne : (![v 0 + v 2, v 1 + v 3] : Fin 2 → ℝ) ≠ 0) :
    ex7ConstraintD1_1 q v t = 0 ∧ ex7ConstraintD1_2 q v t = 0 := by
  simp only [ex7ConstraintB1_apply] at hb1
  simp only [ex7ConstraintC1_apply] at hc1
  have hfac1 : (v 0 + v 2) * ((q 0 - q 2) * v 0 + (q 1 - q 3) * v 1) = 0 := by
    linear_combination v 0 * hc1 - (q 1 - q 3) * hb1
  have hfac2 : (v 1 + v 3) * ((q 0 - q 2) * v 2 + (q 1 - q 3) * v 3) = 0 := by
    linear_combination v 3 * hc1 - (q 0 - q 2) * hb1
  rcases fin2_ne_zero_iff.mp hne with hx | hy
  · have hd1 : ex7ConstraintD1_1 q v t = 0 := by
      simp only [ex7ConstraintD1_1_apply]
      exact (mul_eq_zero.mp hfac1).resolve_left hx
    have hd2 : ex7ConstraintD1_2 q v t = 0 := by
      simp only [ex7ConstraintD1_1_apply] at hd1
      simp only [ex7ConstraintD1_2_apply]
      linear_combination hc1 - hd1
    exact ⟨hd1, hd2⟩
  · have hd2 : ex7ConstraintD1_2 q v t = 0 := by
      simp only [ex7ConstraintD1_2_apply]
      exact (mul_eq_zero.mp hfac2).resolve_left hy
    have hd1 : ex7ConstraintD1_1 q v t = 0 := by
      simp only [ex7ConstraintD1_2_apply] at hd2
      simp only [ex7ConstraintD1_1_apply]
      linear_combination hc1 - hd2
    exact ⟨hd1, hd2⟩

/-- Constant distance and parallel velocities imply individual orthogonality whenever
`Ṗ₁ ≠ Ṗ₂`. -/
theorem ex7_IV {q v : Fin 4 → ℝ} {t : ℝ} (ha : ex6ConstraintA q v t = 0)
    (hb1 : ex7ConstraintB1 q v t = 0) (hne : (![v 0, v 1] : Fin 2 → ℝ) ≠ ![v 2, v 3]) :
    ex7ConstraintD1_1 q v t = 0 ∧ ex7ConstraintD1_2 q v t = 0 := by
  simp only [ex6ConstraintA_apply] at ha
  simp only [ex7ConstraintB1_apply] at hb1
  rcases fin2_ne_iff.mp hne with hx | hy
  · have hdx : v 0 - v 2 ≠ 0 := sub_ne_zero.mpr hx
    have hd1 : ex7ConstraintD1_1 q v t = 0 := by
      simp only [ex7ConstraintD1_1_apply]
      exact mul_left_cancel₀ hdx (by linear_combination v 0 * ha + (q 1 - q 3) * hb1)
    have hd2 : ex7ConstraintD1_2 q v t = 0 := by
      simp only [ex7ConstraintD1_1_apply] at hd1
      simp only [ex7ConstraintD1_2_apply]
      linear_combination hd1 - ha
    exact ⟨hd1, hd2⟩
  · have hdy : v 1 - v 3 ≠ 0 := sub_ne_zero.mpr hy
    have hd1 : ex7ConstraintD1_1 q v t = 0 := by
      simp only [ex7ConstraintD1_1_apply]
      exact mul_left_cancel₀ hdy (by linear_combination v 1 * ha - (q 0 - q 2) * hb1)
    have hd2 : ex7ConstraintD1_2 q v t = 0 := by
      simp only [ex7ConstraintD1_1_apply] at hd1
      simp only [ex7ConstraintD1_2_apply]
      linear_combination hd1 - ha
    exact ⟨hd1, hd2⟩

end Example7

/-! ### Two planar points with perpendicular velocities (Example 8) -/

section Example8

/-- Planar two-point perpendicular-velocities constraint `ẋ₁ ẋ₂ + ẏ₁ ẏ₂ = 0`. -/
def ex8ConstraintA2 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun _ v _ ↦ v 0 * v 2 + v 1 * v 3
theorem ex8ConstraintA2_def :
    ex8ConstraintA2 = fun _ v _ ↦ v 0 * v 2 + v 1 * v 3 := by rfl
@[simp] theorem ex8ConstraintA2_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex8ConstraintA2 q v t = v 0 * v 2 + v 1 * v 3 := by rfl

/-- Planar two-point constraint expressing first velocity orthogonal to the segment:
`(x₁ - x₂) ẋ₁ + (y₁ - y₂) ẏ₁ = 0`. -/
def ex8ConstraintB2 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1
theorem ex8ConstraintB2_def :
    ex8ConstraintB2 = fun q v _ ↦ (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1 := by rfl
@[simp] theorem ex8ConstraintB2_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex8ConstraintB2 q v t = (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1 := by rfl

/-- Planar two-point constraint expressing second velocity parallel to the segment:
`(x₁ - x₂) ẏ₂ - (y₁ - y₂) ẋ₂ = 0`. -/
def ex8ConstraintC2 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ (q 0 - q 2) * v 3 - (q 1 - q 3) * v 2
theorem ex8ConstraintC2_def :
    ex8ConstraintC2 = fun q v _ ↦ (q 0 - q 2) * v 3 - (q 1 - q 3) * v 2 := by rfl
@[simp] theorem ex8ConstraintC2_apply (q v : Fin 4 → ℝ) (t : ℝ) :
    ex8ConstraintC2 q v t = (q 0 - q 2) * v 3 - (q 1 - q 3) * v 2 := by rfl

/-- Perpendicular velocities and first velocity orthogonal to the segment imply second velocity
parallel to the segment whenever `Ṗ₁ ≠ 0`. -/
theorem ex8_I {q v : Fin 4 → ℝ} {t : ℝ} (ha2 : ex8ConstraintA2 q v t = 0)
    (hb2 : ex8ConstraintB2 q v t = 0) (hne : (![v 0, v 1] : Fin 2 → ℝ) ≠ 0) :
    ex8ConstraintC2 q v t = 0 := by
  simp only [ex8ConstraintA2_apply] at ha2
  simp only [ex8ConstraintB2_apply] at hb2
  simp only [ex8ConstraintC2_apply]
  rcases fin2_ne_zero_iff.mp hne with hx | hy
  · exact mul_left_cancel₀ hx (by linear_combination -(q 1 - q 3) * ha2 + v 3 * hb2)
  · exact mul_left_cancel₀ hy (by linear_combination (q 0 - q 2) * ha2 - v 2 * hb2)

/-- Perpendicular velocities and second velocity parallel to the segment imply first velocity
orthogonal to the segment whenever `Ṗ₂ ≠ 0`. -/
theorem ex8_II {q v : Fin 4 → ℝ} {t : ℝ} (ha2 : ex8ConstraintA2 q v t = 0)
    (hc2 : ex8ConstraintC2 q v t = 0) (hne : (![v 2, v 3] : Fin 2 → ℝ) ≠ 0) :
    ex8ConstraintB2 q v t = 0 := by
  simp only [ex8ConstraintA2_apply] at ha2
  simp only [ex8ConstraintC2_apply] at hc2
  simp only [ex8ConstraintB2_apply]
  rcases fin2_ne_zero_iff.mp hne with hx | hy
  · exact mul_left_cancel₀ hx (by linear_combination (q 0 - q 2) * ha2 - v 1 * hc2)
  · exact mul_left_cancel₀ hy (by linear_combination (q 1 - q 3) * ha2 + v 0 * hc2)

/-- First velocity orthogonal to the segment and second velocity parallel to the segment imply
perpendicular velocities whenever `P₁ ≠ P₂`. -/
theorem ex8_III {q v : Fin 4 → ℝ} {t : ℝ} (hb2 : ex8ConstraintB2 q v t = 0)
    (hc2 : ex8ConstraintC2 q v t = 0) (hne : (![q 0, q 1] : Fin 2 → ℝ) ≠ ![q 2, q 3]) :
    ex8ConstraintA2 q v t = 0 := by
  simp only [ex8ConstraintB2_apply] at hb2
  simp only [ex8ConstraintC2_apply] at hc2
  simp only [ex8ConstraintA2_apply]
  rcases fin2_ne_iff.mp hne with hx | hy
  · exact mul_left_cancel₀ (sub_ne_zero.mpr hx)
      (by linear_combination v 2 * hb2 + v 1 * hc2)
  · exact mul_left_cancel₀ (sub_ne_zero.mpr hy)
      (by linear_combination v 3 * hb2 - v 0 * hc2)

end Example8

/-! ### Free pursuit and surface-constrained pursuit (Example 9) -/

section Example9

/-- Linear constraint coefficients for free spatial pursuit:
`(y_Q(t) - y) ẋ - (x_Q(t) - x) ẏ = 0` and `(z_Q(t) - z) ẋ - (x_Q(t) - x) ż = 0`. -/
def freePursuitCoeff (Q : ℝ → Fin 3 → ℝ) :
    Fin 2 → Fin 3 → (Fin 3 → ℝ) → ℝ → ℝ :=
  fun ν j q t ↦
    if ν.val = 0 then
      if j.val = 0 then Q t 1 - q 1 else if j.val = 1 then -(Q t 0 - q 0) else 0
    else
      if j.val = 0 then Q t 2 - q 2 else if j.val = 2 then -(Q t 0 - q 0) else 0

theorem freePursuitCoeff_def (Q : ℝ → Fin 3 → ℝ) :
    freePursuitCoeff Q = fun ν j q t ↦
      if ν.val = 0 then
        if j.val = 0 then Q t 1 - q 1 else if j.val = 1 then -(Q t 0 - q 0) else 0
      else
        if j.val = 0 then Q t 2 - q 2 else if j.val = 2 then -(Q t 0 - q 0) else 0 := by rfl

@[simp] theorem freePursuitCoeff_apply (Q : ℝ → Fin 3 → ℝ) (ν : Fin 2) (j : Fin 3)
    (q : Fin 3 → ℝ) (t : ℝ) :
    freePursuitCoeff Q ν j q t =
      if ν.val = 0 then
        if j.val = 0 then Q t 1 - q 1 else if j.val = 1 then -(Q t 0 - q 0) else 0
      else
        if j.val = 0 then Q t 2 - q 2 else if j.val = 2 then -(Q t 0 - q 0) else 0 := by rfl

/-- Free spatial pursuit constraint expressed via `Dynamics.linearConstraint`. -/
noncomputable def freePursuitConstraint (Q : ℝ → Fin 3 → ℝ) :
    Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
  linearConstraint (freePursuitCoeff Q) (fun _ _ _ ↦ 0)

theorem freePursuitConstraint_def (Q : ℝ → Fin 3 → ℝ) :
    freePursuitConstraint Q = linearConstraint (freePursuitCoeff Q) (fun _ _ _ ↦ 0) := by rfl

@[simp] theorem freePursuitConstraint_apply (Q : ℝ → Fin 3 → ℝ) (ν : Fin 2)
    (q v : Fin 3 → ℝ) (t : ℝ) :
    freePursuitConstraint Q ν q v t =
      if ν.val = 0 then (Q t 1 - q 1) * v 0 - (Q t 0 - q 0) * v 1
      else (Q t 2 - q 2) * v 0 - (Q t 0 - q 0) * v 2 := by
  fin_cases ν <;>
  · simp only [freePursuitConstraint, linearConstraint_apply, Fin.sum_univ_three,
      freePursuitCoeff_apply, add_zero]
    norm_num; ring

/-- Explicit linear coefficient matrix `α_{1,1}(q,t)` and `α_{2,1}(q,t)` for free pursuit. -/
noncomputable def freePursuitAlpha (Q : ℝ → Fin 3 → ℝ) :
    Fin 2 → Fin 1 → (Fin (1 + 2) → ℝ) → ℝ → ℝ :=
  fun ν _ q t ↦
    if ν.val = 0 then (Q t 1 - q 1) / (Q t 0 - q 0)
    else (Q t 2 - q 2) / (Q t 0 - q 0)

theorem freePursuitAlpha_def (Q : ℝ → Fin 3 → ℝ) :
    freePursuitAlpha Q = fun ν _ q t ↦
      if ν.val = 0 then (Q t 1 - q 1) / (Q t 0 - q 0)
      else (Q t 2 - q 2) / (Q t 0 - q 0) := by rfl

@[simp] theorem freePursuitAlpha_apply (Q : ℝ → Fin 3 → ℝ) (ν : Fin 2) (j : Fin 1)
    (q : Fin (1 + 2) → ℝ) (t : ℝ) :
    freePursuitAlpha Q ν j q t =
      if ν.val = 0 then (Q t 1 - q 1) / (Q t 0 - q 0)
      else (Q t 2 - q 2) / (Q t 0 - q 0) := by rfl

/-- When `x ≠ x_Q(t)`, `freePursuitConstraint Q` is equivalent to `v ×₃ (Q t - q) = 0`. -/
theorem freePursuitConstraint_iff_crossProduct_zero (Q : ℝ → Fin 3 → ℝ) (q v : Fin 3 → ℝ)
    (t : ℝ) (hx : q 0 ≠ Q t 0) :
    (∀ ν : Fin 2, freePursuitConstraint Q ν q v t = 0) ↔ v ⨯₃ (Q t - q) = 0 := by
  have hdx : Q t 0 - q 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [freePursuitConstraint_apply, Fin.val_zero, Fin.val_one, ↓reduceIte] at h0 h1
    norm_num at h1
    ext c; fin_cases c <;> simp only [Pi.zero_apply]
    · change (v ⨯₃ (Q t - q)) 0 = 0; rw [cross_zero]; simp only [Pi.sub_apply]
      exact mul_left_cancel₀ hdx (by linear_combination (Q t 1 - q 1) * h1 - (Q t 2 - q 2) * h0)
    · change (v ⨯₃ (Q t - q)) 1 = 0; rw [cross_one]; simp only [Pi.sub_apply]; linarith [h1]
    · change (v ⨯₃ (Q t - q)) 2 = 0; rw [cross_two]; simp only [Pi.sub_apply]; linarith [h0]
  · intro h ν; fin_cases ν
    · simp only [freePursuitConstraint_apply]; dsimp
      have hc := congrFun h 2; rw [cross_two, Pi.zero_apply] at hc
      simp only [Pi.sub_apply] at hc; linarith [hc]
    · simp only [freePursuitConstraint_apply]; dsimp
      have hc := congrFun h 1; rw [cross_one, Pi.zero_apply] at hc
      simp only [Pi.sub_apply] at hc; linarith [hc]

/-- When `x ≠ x_Q(t)`, `freePursuitConstraint Q` agrees with the explicit linear form
`explicitLinearAlpha (freePursuitAlpha Q)`. -/
theorem freePursuitConstraint_iff_explicitLinearAlpha (Q : ℝ → Fin 3 → ℝ) (q v : Fin 3 → ℝ)
    (t : ℝ) (hx : q 0 ≠ Q t 0) :
    (∀ ν : Fin 2, freePursuitConstraint Q ν q v t = 0) ↔
      ∀ ν : Fin 2,
        explicitConstraint (explicitLinearAlpha (freePursuitAlpha Q) (fun _ _ _ ↦ 0))
          ν q v t = 0 := by
  have hdx : Q t 0 - q 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  have h00 : Fin.castAdd 2 (0 : Fin 1) = (0 : Fin 3) := by decide
  have h10 : Fin.natAdd 1 (0 : Fin 2) = (1 : Fin 3) := by decide
  have h11 : Fin.natAdd 1 (1 : Fin 2) = (2 : Fin 3) := by decide
  refine forall_congr' fun ν ↦ ?_
  rcases (by fin_cases ν <;> simp : ν = 0 ∨ ν = 1) with rfl | rfl
  · simp only [freePursuitConstraint_apply, explicitConstraint_apply, explicitLinearAlpha_apply,
      freePursuitAlpha_apply, Fin.sum_univ_one, projFirst_apply, add_zero, sub_eq_zero,
      Fin.val_zero, ↓reduceIte, h00, h10]
    rw [eq_comm (a := v 1), div_mul_eq_mul_div, div_eq_iff hdx]
    constructor <;> intro h <;> linarith
  · simp only [freePursuitConstraint_apply, explicitConstraint_apply, explicitLinearAlpha_apply,
      freePursuitAlpha_apply, Fin.sum_univ_one, projFirst_apply, add_zero, sub_eq_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte, h00, h11]
    rw [eq_comm (a := v 2), div_mul_eq_mul_div, div_eq_iff hdx]
    constructor <;> intro h <;> linarith

/-- Full rank `2` of the velocity Jacobian of `freePursuitConstraint Q` when `x ≠ x_Q(t)`. -/
theorem rank_velJacobian_freePursuitConstraint (Q : ℝ → Fin 3 → ℝ) (q v : Fin 3 → ℝ) (t : ℝ)
    (hx : q 0 ≠ Q t 0) :
    (velJacobian (freePursuitConstraint Q) q v t).rank = 2 := by
  have hdx' : q 0 - Q t 0 ≠ 0 := sub_ne_zero.mpr hx
  let G : Matrix (Fin 3) (Fin 2) ℝ :=
    ![ ![0, 0], ![(-(Q t 0 - q 0))⁻¹, 0], ![0, (-(Q t 0 - q 0))⁻¹] ]
  refine full_rank_of_rightInverse _ G ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [velJacobian_apply, freePursuitConstraint_def, velPartial_linearConstraint,
    freePursuitCoeff_apply]
  fin_cases i <;> fin_cases j <;>
    first | (simp [G]; done) | simpa [G] using mul_inv_cancel₀ hdx'

/-- Orthogonal projection `PQ_π` of `Q - P` onto the plane orthogonal to `g = ∇f|_P`. -/
noncomputable def projTangentVec (P Q g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Q - P) - (dotProduct (Q - P) g / dotProduct g g) • g

theorem projTangentVec_def (P Q g : Fin 3 → ℝ) :
    projTangentVec P Q g = (Q - P) - (dotProduct (Q - P) g / dotProduct g g) • g := by rfl

@[simp] theorem projTangentVec_apply (P Q g : Fin 3 → ℝ) (i : Fin 3) :
    projTangentVec P Q g i =
      (Q i - P i) - (dotProduct (Q - P) g / dotProduct g g) * g i := by rfl

/-- Scaled tangent-plane projection `(A, B, C) = ‖g‖² * projTangentVec P Q g`. -/
def pursuitProjVec (P Q g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dotProduct g g • (Q - P) - dotProduct (Q - P) g • g

theorem pursuitProjVec_def (P Q g : Fin 3 → ℝ) :
    pursuitProjVec P Q g = dotProduct g g • (Q - P) - dotProduct (Q - P) g • g := by rfl

@[simp] theorem pursuitProjVec_apply (P Q g : Fin 3 → ℝ) (i : Fin 3) :
    pursuitProjVec P Q g i =
      dotProduct g g * (Q i - P i) - dotProduct (Q - P) g * g i := by rfl

/-- When `g ≠ 0`, `pursuitProjVec P Q g = ‖g‖² • projTangentVec P Q g`. -/
theorem pursuitProjVec_eq_smul_projTangentVec (P Q : Fin 3 → ℝ) {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    pursuitProjVec P Q g = dotProduct g g • projTangentVec P Q g := by
  have hgnz : dotProduct g g ≠ 0 := ne_of_gt (fin3_dotProduct_pos_of_ne_zero hg)
  ext i
  simp only [pursuitProjVec_apply, Pi.smul_apply, smul_eq_mul, projTangentVec_apply]
  field_simp [hgnz]

/-- Explicit coordinate formulas for `(A, B, C) = pursuitProjVec P Q g`. -/
theorem pursuitProjVec_eq_ABC (P Q g : Fin 3 → ℝ) :
    pursuitProjVec P Q g 0 =
      (g 1 ^ 2 + g 2 ^ 2) * (Q 0 - P 0) -
        g 0 * (g 1 * (Q 1 - P 1) + g 2 * (Q 2 - P 2)) ∧
    pursuitProjVec P Q g 1 =
      (g 0 ^ 2 + g 2 ^ 2) * (Q 1 - P 1) -
        g 1 * (g 0 * (Q 0 - P 0) + g 2 * (Q 2 - P 2)) ∧
    pursuitProjVec P Q g 2 =
      (g 0 ^ 2 + g 1 ^ 2) * (Q 2 - P 2) -
        g 2 * (g 0 * (Q 0 - P 0) + g 1 * (Q 1 - P 1)) := by
  simp only [pursuitProjVec_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- Orthogonality `(A, B, C) · ∇f = 0`. -/
theorem dotProduct_pursuitProj_grad_eq_zero (P Q g : Fin 3 → ℝ) :
    dotProduct (pursuitProjVec P Q g) g = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, pursuitProjVec_apply, Pi.sub_apply]
  ring

/-- Orthogonality `projTangentVec P Q g · ∇f = 0` whenever `∇f ≠ 0`. -/
theorem dotProduct_projTangentVec_grad_eq_zero (P Q : Fin 3 → ℝ) {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    dotProduct (projTangentVec P Q g) g = 0 := by
  have hgnz : dotProduct g g ≠ 0 := ne_of_gt (fin3_dotProduct_pos_of_ne_zero hg)
  have h := dotProduct_pursuitProj_grad_eq_zero P Q g
  rw [pursuitProjVec_eq_smul_projTangentVec P Q hg, smul_dotProduct, smul_eq_mul,
    mul_eq_zero] at h
  exact h.resolve_left hgnz

/-- Surface pursuit equivalence: when `g ≠ 0` and `A = pursuitProjVec P Q g 0 ≠ 0`,
`v ×₃ projTangentVec P Q g = 0` iff `B v₀ - A v₁ = 0` and `C v₀ - A v₂ = 0`. -/
theorem surfacePursuit_iff_purssupexpl (P Q v : Fin 3 → ℝ) {g : Fin 3 → ℝ} (hg : g ≠ 0)
    (hA : pursuitProjVec P Q g 0 ≠ 0) :
    let w := pursuitProjVec P Q g
    v ⨯₃ projTangentVec P Q g = 0 ↔
      w 1 * v 0 - w 0 * v 1 = 0 ∧ w 2 * v 0 - w 0 * v 2 = 0 := by
  intro w
  have hgnz : dotProduct g g ≠ 0 := ne_of_gt (fin3_dotProduct_pos_of_ne_zero hg)
  have hw : w = dotProduct g g • projTangentVec P Q g :=
    pursuitProjVec_eq_smul_projTangentVec P Q hg
  have hscale : v ⨯₃ projTangentVec P Q g = 0 ↔ v ⨯₃ w = 0 := by
    rw [hw, LinearMap.map_smul, smul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hgnz⟩
  rw [hscale]
  constructor
  · intro h
    have hc2 := congrFun h 2; rw [cross_two, Pi.zero_apply] at hc2
    have hc1 := congrFun h 1; rw [cross_one, Pi.zero_apply] at hc1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hb, hc⟩
    ext i; fin_cases i <;> simp only [Pi.zero_apply]
    · change (v ⨯₃ w) 0 = 0; rw [cross_zero]
      exact mul_left_cancel₀ hA (by linear_combination w 1 * hc - w 2 * hb)
    · change (v ⨯₃ w) 1 = 0; rw [cross_one]; linarith [hc]
    · change (v ⨯₃ w) 2 = 0; rw [cross_two]; linarith [hb]

/-- The `3 × 3` velocity Jacobian matrix `[[C, 0, -A], [B, -A, 0], [f_x, f_y, f_z]]` of the
surface-pursuit and holonomic-surface velocity equations. -/
def surfacePursuitVelMatrix (A B C : ℝ) (g : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![C, 0, -A], ![B, -A, 0], ![g 0, g 1, g 2] ]

theorem surfacePursuitVelMatrix_def (A B C : ℝ) (g : Fin 3 → ℝ) :
    surfacePursuitVelMatrix A B C g =
      ![ ![C, 0, -A], ![B, -A, 0], ![g 0, g 1, g 2] ] := by rfl

@[simp] theorem surfacePursuitVelMatrix_apply (A B C : ℝ) (g : Fin 3 → ℝ) (i j : Fin 3) :
    surfacePursuitVelMatrix A B C g i j =
      ![ ![C, 0, -A], ![B, -A, 0], ![g 0, g 1, g 2] ] i j := by rfl

/-- Exact determinant formula `det = -A * (A * f_x + B * f_y + C * f_z)` for the `3 × 3` surface
pursuit velocity Jacobian. -/
theorem det_surfacePursuitVelMatrix (A B C : ℝ) (g : Fin 3 → ℝ) :
    (surfacePursuitVelMatrix A B C g).det = -A * (A * g 0 + B * g 1 + C * g 2) := by
  rw [Matrix.det_fin_three]
  simp [surfacePursuitVelMatrix_apply]
  ring

/-- Vanishing of the `3 × 3` surface pursuit velocity Jacobian determinant along
`(A, B, C) = pursuitProjVec P Q g`. -/
theorem det_surfacePursuitVelMatrix_pursuitProj_eq_zero (P Q g : Fin 3 → ℝ) :
    let w := pursuitProjVec P Q g
    (surfacePursuitVelMatrix (w 0) (w 1) (w 2) g).det = 0 := by
  intro w
  rw [det_surfacePursuitVelMatrix]
  have hd := dotProduct_pursuitProj_grad_eq_zero P Q g
  simp only [dotProduct, Fin.sum_univ_three] at hd
  rw [show w 0 * g 0 + w 1 * g 1 + w 2 * g 2 = 0 from hd, mul_zero]

/-- Flat-plane specialization `z = 0`, `z_Q = 0`, `g = ![0, 0, 1]` of `pursuitProjVec`. -/
theorem pursuitProjVec_flat_plane (x y xQ yQ : ℝ) :
    pursuitProjVec ![x, y, 0] ![xQ, yQ, 0] ![0, 0, 1] = ![xQ - x, yQ - y, 0] := by
  ext i; fin_cases i <;>
  · simp [pursuitProjVec_apply, dotProduct, Fin.sum_univ_three]

/-- Flat-plane reduction (`nonolesempi.tex:961-963`): on `z = 0`, `z_Q = 0`, `∇f = (0,0,1)`, the
surface-pursuit and holonomic-plane velocity conditions reduce exactly to
`(y_Q - y) ẋ - (x_Q - x) ẏ = 0` and `ż = 0`. -/
theorem surfacePursuit_flat_plane_constraints (x y xQ yQ vx vy vz : ℝ) :
    ((![vx, vy, vz] : Fin 3 → ℝ) ⨯₃ projTangentVec ![x, y, 0] ![xQ, yQ, 0] ![0, 0, 1] = 0 ∧
      dotProduct ![0, 0, 1] ![vx, vy, vz] = 0) ↔
      ((yQ - y) * vx - (xQ - x) * vy = 0 ∧ vz = 0) := by
  have hproj : projTangentVec ![x, y, 0] ![xQ, yQ, 0] ![0, 0, 1] = ![xQ - x, yQ - y, 0] := by
    ext i; fin_cases i <;> simp [projTangentVec_apply, dotProduct, Fin.sum_univ_three]
  have hdot : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![vx, vy, vz] = vz := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hproj, hdot]
  constructor
  · rintro ⟨hc, hvz⟩
    have hc2 := congrFun hc 2
    rw [cross_two, Pi.zero_apply] at hc2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc2
    exact ⟨by linarith [hc2], hvz⟩
  · rintro ⟨heq, rfl⟩
    refine ⟨?_, rfl⟩
    ext i; fin_cases i <;> simp only [Pi.zero_apply]
    · change ((![vx, vy, 0] : Fin 3 → ℝ) ⨯₃ ![xQ - x, yQ - y, 0]) 0 = 0
      rw [cross_zero]; simp
    · change ((![vx, vy, 0] : Fin 3 → ℝ) ⨯₃ ![xQ - x, yQ - y, 0]) 1 = 0
      rw [cross_one]; simp
    · change ((![vx, vy, 0] : Fin 3 → ℝ) ⨯₃ ![xQ - x, yQ - y, 0]) 2 = 0
      rw [cross_two]; simp; linarith

/-- Coefficient `B x_{q_r} - A y_{q_r}` of `q̇_r` (`r = 0, 1`) obtained by substituting a
two-parameter surface parametrization `X(q₁, q₂)` (`h = 1`) into `B ẋ - A ẏ = 0`. -/
noncomputable def surfacePursuitParamCoeffB (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 2) : ℝ :=
  let w := pursuitProjVec P Q g
  w 1 * posParamPartial (fun q' _ ↦ X q') q 0 r 0 -
    w 0 * posParamPartial (fun q' _ ↦ X q') q 0 r 1

theorem surfacePursuitParamCoeffB_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 2) :
    surfacePursuitParamCoeffB X P Q g q r =
      let w := pursuitProjVec P Q g
      w 1 * posParamPartial (fun q' _ ↦ X q') q 0 r 0 -
        w 0 * posParamPartial (fun q' _ ↦ X q') q 0 r 1 := by rfl

@[simp] theorem surfacePursuitParamCoeffB_apply (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 2) :
    surfacePursuitParamCoeffB X P Q g q r =
      pursuitProjVec P Q g 1 * posParamPartial (fun q' _ ↦ X q') q 0 r 0 -
        pursuitProjVec P Q g 0 * posParamPartial (fun q' _ ↦ X q') q 0 r 1 := by rfl

/-- Coefficient `C x_{q_r} - A z_{q_r}` of `q̇_r` (`r = 0, 1`) obtained by substituting a
two-parameter surface parametrization `X(q₁, q₂)` (`h = 1`) into `C ẋ - A ż = 0`. -/
noncomputable def surfacePursuitParamCoeffC (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 2) : ℝ :=
  let w := pursuitProjVec P Q g
  w 2 * posParamPartial (fun q' _ ↦ X q') q 0 r 0 -
    w 0 * posParamPartial (fun q' _ ↦ X q') q 0 r 2

theorem surfacePursuitParamCoeffC_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 2) :
    surfacePursuitParamCoeffC X P Q g q r =
      let w := pursuitProjVec P Q g
      w 2 * posParamPartial (fun q' _ ↦ X q') q 0 r 0 -
        w 0 * posParamPartial (fun q' _ ↦ X q') q 0 r 2 := by rfl

@[simp] theorem surfacePursuitParamCoeffC_apply (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 2) :
    surfacePursuitParamCoeffC X P Q g q r =
      pursuitProjVec P Q g 2 * posParamPartial (fun q' _ ↦ X q') q 0 r 0 -
        pursuitProjVec P Q g 0 * posParamPartial (fun q' _ ↦ X q') q 0 r 2 := by rfl

private lemma lagrangianVel_stationary_fin2 (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (q v_q : Fin 2 → ℝ) (a : Fin 3) :
    lagrangianVel (fun q' _ ↦ X q') q v_q 0 a =
      posParamPartial (fun q' _ ↦ X q') q 0 0 a * v_q 0 +
        posParamPartial (fun q' _ ↦ X q') q 0 1 a * v_q 1 := by
  have htm : timeParamPartial (fun q' _ ↦ X q') q 0 a = 0 := by
    rw [timeParamPartial_apply, deriv_const]
  rw [lagrangianVel_apply, htm, add_zero, Fin.sum_univ_two]

/-- Linear dependence between the two surface-pursuit equations (`nonolesempi.tex:957-958`):
whenever `g · ∂_{q_r} X = 0` (`r = 0, 1`), the Lagrangian velocity `v_X = X_{q₁} q̇₁ + X_{q₂} q̇₂`
satisfies `g · v_X = 0` and `g₁(B v_X0 - A v_X1) + g₂(C v_X0 - A v_X2) = 0`, dropping the rank
to `k = 1`. -/
theorem surfacePursuit_param_linear_dep (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (P Q g : Fin 3 → ℝ) (q v_q : Fin 2 → ℝ)
    (hg_perp : ∀ r : Fin 2, dotProduct g (posParamPartial (fun q' _ ↦ X q') q 0 r) = 0) :
    let v_X := lagrangianVel (fun q' _ ↦ X q') q v_q 0
    let w := pursuitProjVec P Q g
    dotProduct g v_X = 0 ∧
      g 1 * (w 1 * v_X 0 - w 0 * v_X 1) + g 2 * (w 2 * v_X 0 - w 0 * v_X 2) = 0 := by
  intro v_X w
  have hv0 := lagrangianVel_stationary_fin2 X q v_q 0
  have hv1 := lagrangianVel_stationary_fin2 X q v_q 1
  have hv2 := lagrangianVel_stationary_fin2 X q v_q 2
  have hp0 := hg_perp 0
  have hp1 := hg_perp 1
  simp only [dotProduct, Fin.sum_univ_three] at hp0 hp1
  have hgv : dotProduct g v_X = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, v_X, hv0, hv1, hv2]
    linear_combination v_q 0 * hp0 + v_q 1 * hp1
  have hwg := dotProduct_pursuitProj_grad_eq_zero P Q g
  simp only [dotProduct, Fin.sum_univ_three] at hwg hgv
  refine ⟨by simpa only [dotProduct, Fin.sum_univ_three] using hgv, ?_⟩
  linear_combination v_X 0 * hwg - w 0 * hgv

/-- First surface-pursuit equation `B ẋ - A ẏ = 0` in Lagrangian coordinates `(q₁, q₂)` is
equivalent to the explicit `k = 1` equation `q̇₂ = α_{1,1}(q₁, q₂, t) q̇₁` whenever
`B x_{q₂} - A y_{q₂} ≠ 0`. -/
theorem surfacePursuit_param_first_eq_iff (X : (Fin (1 + 1) → ℝ) → Fin 3 → ℝ)
    (Q g : Fin 3 → ℝ) (q v_q : Fin (1 + 1) → ℝ) (t : ℝ)
    (hc : surfacePursuitParamCoeffB X (X q) Q g q 1 ≠ 0) :
    let v_X := lagrangianVel (fun q' _ ↦ X q') q v_q 0
    let w := pursuitProjVec (X q) Q g
    let αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ :=
      fun _ _ q' _ ↦
        -(surfacePursuitParamCoeffB X (X q') Q g q' 0 /
          surfacePursuitParamCoeffB X (X q') Q g q' 1)
    w 1 * v_X 0 - w 0 * v_X 1 = 0 ↔
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) 0 q v_q t = 0 := by
  intro v_X w αMat
  have hlin : w 1 * v_X 0 - w 0 * v_X 1 =
      surfacePursuitParamCoeffB X (X q) Q g q 0 * v_q 0 +
        surfacePursuitParamCoeffB X (X q) Q g q 1 * v_q 1 := by
    simp only [v_X, lagrangianVel_stationary_fin2, surfacePursuitParamCoeffB_apply, w]
    ring
  rw [hlin, explicitConstraint_apply, explicitLinearAlpha_apply, Fin.sum_univ_one]
  simp only [projFirst_apply, add_zero, sub_eq_zero, αMat]
  change _ ↔ v_q 1 = -(surfacePursuitParamCoeffB X (X q) Q g q 0 /
    surfacePursuitParamCoeffB X (X q) Q g q 1) * v_q 0
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hc]
  constructor <;> intro h <;> linarith

/-- Second surface-pursuit equation `C ẋ - A ż = 0` in Lagrangian coordinates `(q₁, q₂)` is
equivalent to the explicit `k = 1` equation `q̇₂ = α_{1,1}(q₁, q₂, t) q̇₁` whenever
`C x_{q₂} - A z_{q₂} ≠ 0`. -/
theorem surfacePursuit_param_second_eq_iff (X : (Fin (1 + 1) → ℝ) → Fin 3 → ℝ)
    (Q g : Fin 3 → ℝ) (q v_q : Fin (1 + 1) → ℝ) (t : ℝ)
    (hc : surfacePursuitParamCoeffC X (X q) Q g q 1 ≠ 0) :
    let v_X := lagrangianVel (fun q' _ ↦ X q') q v_q 0
    let w := pursuitProjVec (X q) Q g
    let αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ :=
      fun _ _ q' _ ↦
        -(surfacePursuitParamCoeffC X (X q') Q g q' 0 /
          surfacePursuitParamCoeffC X (X q') Q g q' 1)
    w 2 * v_X 0 - w 0 * v_X 2 = 0 ↔
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) 0 q v_q t = 0 := by
  intro v_X w αMat
  have hlin : w 2 * v_X 0 - w 0 * v_X 2 =
      surfacePursuitParamCoeffC X (X q) Q g q 0 * v_q 0 +
        surfacePursuitParamCoeffC X (X q) Q g q 1 * v_q 1 := by
    simp only [v_X, lagrangianVel_stationary_fin2, surfacePursuitParamCoeffC_apply, w]
    ring
  rw [hlin, explicitConstraint_apply, explicitLinearAlpha_apply, Fin.sum_univ_one]
  simp only [projFirst_apply, add_zero, sub_eq_zero, αMat]
  change _ ↔ v_q 1 = -(surfacePursuitParamCoeffC X (X q) Q g q 0 /
    surfacePursuitParamCoeffC X (X q) Q g q 1) * v_q 0
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hc]
  constructor <;> intro h <;> linarith

/-- Complete `h = 1, k = 1` surface-pursuit reduction (`nonolesempi.tex:957-958`, `f_z ≠ 0`
branch): on a two-parameter surface parametrization `X(q₁, q₂)` orthogonal to `g = ∇f ≠ 0` with
`A ≠ 0`, `g₂ ≠ 0`, and `B x_{q₂} - A y_{q₂} ≠ 0`, the two surface-pursuit equations reduce to the
single explicit constraint `q̇₂ = α_{1,1}(q₁, q₂, t) q̇₁`. -/
theorem surfacePursuit_param_reduction_g2 (X : (Fin (1 + 1) → ℝ) → Fin 3 → ℝ)
    (Q g : Fin 3 → ℝ) (q v_q : Fin (1 + 1) → ℝ) (t : ℝ)
    (hg : g ≠ 0) (hA : pursuitProjVec (X q) Q g 0 ≠ 0)
    (hg_perp : ∀ r : Fin 2, dotProduct g (posParamPartial (fun q' _ ↦ X q') q 0 r) = 0)
    (hg2 : g 2 ≠ 0) (hc : surfacePursuitParamCoeffB X (X q) Q g q 1 ≠ 0) :
    let v_X := lagrangianVel (fun q' _ ↦ X q') q v_q 0
    let αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ :=
      fun _ _ q' _ ↦
        -(surfacePursuitParamCoeffB X (X q') Q g q' 0 /
          surfacePursuitParamCoeffB X (X q') Q g q' 1)
    v_X ⨯₃ projTangentVec (X q) Q g = 0 ↔
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) 0 q v_q t = 0 := by
  intro v_X αMat
  have hsurf := surfacePursuit_iff_purssupexpl (X q) Q v_X hg hA
  dsimp only at hsurf
  have hs : pursuitProjVec (X q) Q g 1 * v_X 0 - pursuitProjVec (X q) Q g 0 * v_X 1 = 0 ↔
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) 0 q v_q t = 0 :=
    surfacePursuit_param_first_eq_iff X Q g q v_q t hc
  rw [hsurf, ← hs]
  have hdep := (surfacePursuit_param_linear_dep X (X q) Q g q v_q hg_perp).2
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  rw [h1, mul_zero, zero_add, mul_eq_zero] at hdep
  exact hdep.resolve_left hg2

/-- Complete `h = 1, k = 1` surface-pursuit reduction (`nonolesempi.tex:957-958`, `f_y ≠ 0`
branch): symmetrically, when `g₁ ≠ 0` and `C x_{q₂} - A z_{q₂} ≠ 0`, the two surface-pursuit
equations reduce to the single explicit constraint `q̇₂ = α_{1,1}(q₁, q₂, t) q̇₁`. -/
theorem surfacePursuit_param_reduction_g1 (X : (Fin (1 + 1) → ℝ) → Fin 3 → ℝ)
    (Q g : Fin 3 → ℝ) (q v_q : Fin (1 + 1) → ℝ) (t : ℝ)
    (hg : g ≠ 0) (hA : pursuitProjVec (X q) Q g 0 ≠ 0)
    (hg_perp : ∀ r : Fin 2, dotProduct g (posParamPartial (fun q' _ ↦ X q') q 0 r) = 0)
    (hg1 : g 1 ≠ 0) (hc : surfacePursuitParamCoeffC X (X q) Q g q 1 ≠ 0) :
    let v_X := lagrangianVel (fun q' _ ↦ X q') q v_q 0
    let αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ :=
      fun _ _ q' _ ↦
        -(surfacePursuitParamCoeffC X (X q') Q g q' 0 /
          surfacePursuitParamCoeffC X (X q') Q g q' 1)
    v_X ⨯₃ projTangentVec (X q) Q g = 0 ↔
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) 0 q v_q t = 0 := by
  intro v_X αMat
  have hsurf := surfacePursuit_iff_purssupexpl (X q) Q v_X hg hA
  dsimp only at hsurf
  have hs : pursuitProjVec (X q) Q g 2 * v_X 0 - pursuitProjVec (X q) Q g 0 * v_X 2 = 0 ↔
      explicitConstraint (explicitLinearAlpha αMat (fun _ _ _ ↦ 0)) 0 q v_q t = 0 :=
    surfacePursuit_param_second_eq_iff X Q g q v_q t hc
  rw [hsurf, ← hs]
  have hdep := (surfacePursuit_param_linear_dep X (X q) Q g q v_q hg_perp).2
  refine ⟨fun h ↦ h.2, fun h2 ↦ ⟨?_, h2⟩⟩
  rw [h2, mul_zero, add_zero, mul_eq_zero] at hdep
  exact hdep.resolve_left hg1

/-- Flat-plane Lagrangian parametrization `X(q₁, q₂) = (q₁, q₂, 0)` (`nonolesempi.tex:961-963`):
automatically satisfies `ż = 0` and reduces surface pursuit to
`(y_Q - q₁) q̇₁ - (x_Q - q₀) q̇₂ = 0`. -/
theorem surfacePursuit_flat_plane_param (xQ yQ : ℝ) (q v_q : Fin (1 + 1) → ℝ) :
    let X : (Fin (1 + 1) → ℝ) → Fin 3 → ℝ := fun q' ↦ ![q' 0, q' 1, 0]
    let v_X := lagrangianVel (fun q' _ ↦ X q') q v_q 0
    v_X = ![v_q 0, v_q 1, 0] ∧
      (v_X ⨯₃ projTangentVec (X q) ![xQ, yQ, 0] ![0, 0, 1] = 0 ↔
        (yQ - q 1) * v_q 0 - (xQ - q 0) * v_q 1 = 0) := by
  intro X v_X
  have hpos : ∀ r : Fin 2, posParamPartial (fun q' _ ↦ X q') q 0 r =
      match r with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] := fun r ↦ by
    ext a; rw [posParamPartial_apply]
    fin_cases r <;> fin_cases a
    · exact partialDeriv_coord (d := 2) 0 0 q
    · exact partialDeriv_coord (d := 2) 0 1 q
    · simp [X]
    · exact partialDeriv_coord (d := 2) 1 0 q
    · exact partialDeriv_coord (d := 2) 1 1 q
    · simp [X]
  have hvx : v_X = ![v_q 0, v_q 1, 0] := by
    ext a
    change lagrangianVel (fun q' _ ↦ X q') q v_q 0 a = _
    rw [lagrangianVel_stationary_fin2, hpos 0, hpos 1]
    fin_cases a <;> simp
  refine ⟨hvx, ?_⟩
  rw [hvx]
  have hflat := surfacePursuit_flat_plane_constraints (q 0) (q 1) xQ yQ (v_q 0) (v_q 1) 0
  have hdot : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![v_q 0, v_q 1, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  simp only [hdot, and_true] at hflat
  exact hflat

end Example9

end Papers.arxiv_2305_17136

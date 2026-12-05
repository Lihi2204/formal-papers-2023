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
public import Papers.arxiv_2305_17136.AmbientMechanics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Nonholonomic Chains and Holonomic Orthogonality Non-Equivalence

Formalizes the Section 3.2 Remark (`\label{ichain}`, lines 1342–1379) of
Talamucci's paper `arXiv:2305.17136v1`:

- `nonholonomicChainCoeff`, `nonholonomicChainConstraints`: the `2(N - 1)` planar nonholonomic
  chain constraints (repairing the `(x_i - x_{i-1})` typo at lines 1355 and 1361).
- `chain_orthogonality_of_nonholonomicChain`, `chain_orthogonality_2d`,
  `nonholonomicChainConstraints_orthogonality`: derivation of the consecutive-link holonomic
  orthogonality conditions `\label{olprob}`.
- `deriv_chain_orthogonality_eq`, `chain_orthogonality_velocity_eq_zero`: differentiated
  velocity equations (`nonolesempi.tex:1374-1377`).
- `nonholonomicChain_olprob_not_imp_ichain`: explicit `N = 3` non-degenerate witness proving
  `\label{olprob}` plus its differentiated velocity equations do not imply `\label{ichain}`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix

section Helpers

private lemma cross_zero' (u w : Fin 3 → ℝ) : (u ⨯₃ w) 0 = u 1 * w 2 - u 2 * w 1 := by
  simp [cross_apply]

private lemma cross_one' (u w : Fin 3 → ℝ) : (u ⨯₃ w) 1 = u 2 * w 0 - u 0 * w 2 := by
  simp [cross_apply]

private lemma cross_two' (u w : Fin 3 → ℝ) : (u ⨯₃ w) 2 = u 0 * w 1 - u 1 * w 0 := by
  simp [cross_apply]

private lemma fin2_ne_iff' {a₁ b₁ a₂ b₂ : ℝ} :
    (![a₁, b₁] : Fin 2 → ℝ) ≠ ![a₂, b₂] ↔ a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
  rw [ne_eq, funext_iff, not_forall]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi], ?_⟩
  rintro (h | h)
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private lemma fin2_ne_zero_iff' {a b : ℝ} : (![a, b] : Fin 2 → ℝ) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  have hz : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
  rw [hz, fin2_ne_iff']

private lemma sum_two_coeff' {n : ℕ} (f v : Fin n → ℝ) {k0 k1 : Fin n} (hne : k0 ≠ k1)
    (hrest : ∀ j : Fin n, j ≠ k0 → j ≠ k1 → f j = 0) :
    ∑ j : Fin n, f j * v j = f k0 * v k0 + f k1 * v k1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k1⟩),
    Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
  have hj1 := (Finset.mem_erase.mp hj).1
  have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  rw [hrest j hj0 hj1, zero_mul]

end Helpers

/-! ### Nonholonomic chains (Section 3.2 Remark) -/

section NonholonomicChains

/-- Linear constraint coefficients for a planar `N`-point nonholonomic chain (with the index
`x_{i-1}` repaired to `x_{i+1}`). The `2N` ambient coordinates are
`(x₀, y₀, ..., x_{N-1}, y_{N-1})`. -/
def nonholonomicChainCoeff (N : ℕ) :
    Fin (2 * (N - 1)) → Fin (2 * N) → (Fin (2 * N) → ℝ) → ℝ → ℝ :=
  fun ν j q _ ↦
    if hν : ν.val < N - 1 then
      if j.val = 2 * ν.val then
        q ⟨2 * ν.val, by have := ν.isLt; omega⟩ -
          q ⟨2 * (ν.val + 1), by have := ν.isLt; omega⟩
      else if j.val = 2 * ν.val + 1 then
        q ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩ -
          q ⟨2 * (ν.val + 1) + 1, by have := ν.isLt; omega⟩
      else 0
    else
      if j.val = 2 * (ν.val - (N - 1) + 1) then
        q ⟨2 * (ν.val - (N - 1)) + 1, by have := ν.isLt; omega⟩ -
          q ⟨2 * (ν.val - (N - 1) + 1) + 1, by have := ν.isLt; omega⟩
      else if j.val = 2 * (ν.val - (N - 1) + 1) + 1 then
        -(q ⟨2 * (ν.val - (N - 1)), by have := ν.isLt; omega⟩ -
          q ⟨2 * (ν.val - (N - 1) + 1), by have := ν.isLt; omega⟩)
      else 0

theorem nonholonomicChainCoeff_def (N : ℕ) :
    nonholonomicChainCoeff N = fun ν j q _ ↦
      if hν : ν.val < N - 1 then
        if j.val = 2 * ν.val then
          q ⟨2 * ν.val, by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val + 1), by have := ν.isLt; omega⟩
        else if j.val = 2 * ν.val + 1 then
          q ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val + 1) + 1, by have := ν.isLt; omega⟩
        else 0
      else
        if j.val = 2 * (ν.val - (N - 1) + 1) then
          q ⟨2 * (ν.val - (N - 1)) + 1, by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val - (N - 1) + 1) + 1, by have := ν.isLt; omega⟩
        else if j.val = 2 * (ν.val - (N - 1) + 1) + 1 then
          -(q ⟨2 * (ν.val - (N - 1)), by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val - (N - 1) + 1), by have := ν.isLt; omega⟩)
        else 0 := by rfl

@[simp] theorem nonholonomicChainCoeff_apply (N : ℕ) (ν : Fin (2 * (N - 1))) (j : Fin (2 * N))
    (q : Fin (2 * N) → ℝ) (t : ℝ) :
    nonholonomicChainCoeff N ν j q t =
      if hν : ν.val < N - 1 then
        if j.val = 2 * ν.val then
          q ⟨2 * ν.val, by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val + 1), by have := ν.isLt; omega⟩
        else if j.val = 2 * ν.val + 1 then
          q ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val + 1) + 1, by have := ν.isLt; omega⟩
        else 0
      else
        if j.val = 2 * (ν.val - (N - 1) + 1) then
          q ⟨2 * (ν.val - (N - 1)) + 1, by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val - (N - 1) + 1) + 1, by have := ν.isLt; omega⟩
        else if j.val = 2 * (ν.val - (N - 1) + 1) + 1 then
          -(q ⟨2 * (ν.val - (N - 1)), by have := ν.isLt; omega⟩ -
            q ⟨2 * (ν.val - (N - 1) + 1), by have := ν.isLt; omega⟩)
        else 0 := by rfl

/-- The `2(N - 1)` linear kinematic constraints of a planar nonholonomic chain via
`Dynamics.linearConstraint`. -/
noncomputable def nonholonomicChainConstraints (N : ℕ) :
    Fin (2 * (N - 1)) → (Fin (2 * N) → ℝ) → (Fin (2 * N) → ℝ) → ℝ → ℝ :=
  linearConstraint (nonholonomicChainCoeff N) (fun _ _ _ ↦ 0)

theorem nonholonomicChainConstraints_def (N : ℕ) :
    nonholonomicChainConstraints N =
      linearConstraint (nonholonomicChainCoeff N) (fun _ _ _ ↦ 0) := by rfl

@[simp] theorem nonholonomicChainConstraints_apply (N : ℕ) (ν : Fin (2 * (N - 1)))
    (q v : Fin (2 * N) → ℝ) (t : ℝ) :
    nonholonomicChainConstraints N ν q v t =
      ∑ j : Fin (2 * N), nonholonomicChainCoeff N ν j q t * v j := by
  simp [nonholonomicChainConstraints, linearConstraint_apply]

theorem nonholonomicChainConstraints_apply_dot {N : ℕ} {ν : Fin (2 * (N - 1))}
    (hν : ν.val < N - 1) (q v : Fin (2 * N) → ℝ) (t : ℝ) :
    nonholonomicChainConstraints N ν q v t =
      (q ⟨2 * ν.val, by have := ν.isLt; omega⟩ -
          q ⟨2 * (ν.val + 1), by have := ν.isLt; omega⟩) *
        v ⟨2 * ν.val, by have := ν.isLt; omega⟩ +
      (q ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩ -
          q ⟨2 * (ν.val + 1) + 1, by have := ν.isLt; omega⟩) *
        v ⟨2 * ν.val + 1, by have := ν.isLt; omega⟩ := by
  have hνlt := ν.isLt
  let k0 : Fin (2 * N) := ⟨2 * ν.val, by omega⟩
  let k1 : Fin (2 * N) := ⟨2 * ν.val + 1, by omega⟩
  have hne : k0 ≠ k1 := Fin.ext_iff.not.mpr (by dsimp [k0, k1]; omega)
  rw [nonholonomicChainConstraints_apply, sum_two_coeff' _ v hne fun j hj0 hj1 ↦ by
    have h0 : j.val ≠ 2 * ν.val := Fin.ext_iff.not.mp hj0
    have h1 : j.val ≠ 2 * ν.val + 1 := Fin.ext_iff.not.mp hj1
    simp only [nonholonomicChainCoeff_apply, hν, ↓reduceDIte, h0, ↓reduceIte, h1]]
  have hk0 : k0.val = 2 * ν.val := rfl
  have hne1 : ¬(2 * ν.val + 1 = 2 * ν.val) := by omega
  have hk1b : k1.val = 2 * ν.val + 1 := rfl
  simp only [nonholonomicChainCoeff_apply, hν, ↓reduceDIte, hk0, ↓reduceIte, hk1b, hne1]
  dsimp [k0, k1]

theorem nonholonomicChainConstraints_apply_cross {N : ℕ} {ν : Fin (2 * (N - 1))}
    (hν : N - 1 ≤ ν.val) (q v : Fin (2 * N) → ℝ) (t : ℝ) :
    let i := ν.val - (N - 1)
    nonholonomicChainConstraints N ν q v t =
      (q ⟨2 * i + 1, by have := ν.isLt; omega⟩ -
          q ⟨2 * (i + 1) + 1, by have := ν.isLt; omega⟩) *
        v ⟨2 * (i + 1), by have := ν.isLt; omega⟩ -
      (q ⟨2 * i, by have := ν.isLt; omega⟩ -
          q ⟨2 * (i + 1), by have := ν.isLt; omega⟩) *
        v ⟨2 * (i + 1) + 1, by have := ν.isLt; omega⟩ := by
  have hνlt := ν.isLt; have hnot : ¬ν.val < N - 1 := not_lt.mpr hν
  let i := ν.val - (N - 1)
  let k0 : Fin (2 * N) := ⟨2 * (i + 1), by omega⟩
  let k1 : Fin (2 * N) := ⟨2 * (i + 1) + 1, by omega⟩
  have hne : k0 ≠ k1 := Fin.ext_iff.not.mpr (by dsimp [k0, k1]; omega)
  rw [nonholonomicChainConstraints_apply, sum_two_coeff' _ v hne fun j hj0 hj1 ↦ by
    have h0 : j.val ≠ 2 * (ν.val - (N - 1) + 1) := Fin.ext_iff.not.mp hj0
    have h1 : j.val ≠ 2 * (ν.val - (N - 1) + 1) + 1 := Fin.ext_iff.not.mp hj1
    simp only [nonholonomicChainCoeff_apply, hnot, ↓reduceDIte, h0, ↓reduceIte, h1]]
  have hk0 : k0.val = 2 * (ν.val - (N - 1) + 1) := rfl
  have hne1 : ¬(2 * (ν.val - (N - 1) + 1) + 1 = 2 * (ν.val - (N - 1) + 1)) := by omega
  have hk1b : k1.val = 2 * (ν.val - (N - 1) + 1) + 1 := rfl
  simp only [nonholonomicChainCoeff_apply, hnot, ↓reduceDIte, hk0, ↓reduceIte, hk1b, hne1]
  dsimp [k0, k1, i]; ring

/-- Vector orthogonality in `ℝ³`: if `Ṗ_{i+1} ≠ 0`, `Ṗ_{i+1} ×₃ (Pᵢ - P_{i+1}) = 0`, and
`Ṗ_{i+1} · (P_{i+1} - P_{i+2}) = 0`, then `(Pᵢ - P_{i+1}) · (P_{i+1} - P_{i+2}) = 0`. -/
theorem chain_orthogonality_of_nonholonomicChain (P0 P1 P2 dP1 : Fin 3 → ℝ)
    (hdP : dP1 ≠ 0) (hcross : dP1 ⨯₃ (P0 - P1) = 0) (hdot : dotProduct dP1 (P1 - P2) = 0) :
    dotProduct (P0 - P1) (P1 - P2) = 0 := by
  have hc0 := congrFun hcross 0; rw [cross_zero', Pi.zero_apply] at hc0
  have hc1 := congrFun hcross 1; rw [cross_one', Pi.zero_apply] at hc1
  have hc2 := congrFun hcross 2; rw [cross_two', Pi.zero_apply] at hc2
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hdot hc0 hc1 hc2 ⊢
  have hex : ∃ c : Fin 3, dP1 c ≠ 0 := by
    by_contra h
    push Not at h
    exact hdP (funext h)
  obtain ⟨c, hc⟩ := hex
  fin_cases c
  · have hc0' : dP1 0 ≠ 0 := by simpa using hc
    exact mul_left_cancel₀ hc0' (by
      linear_combination (P0 0 - P1 0) * hdot + (P1 1 - P2 1) * hc2 - (P1 2 - P2 2) * hc1)
  · have hc1' : dP1 1 ≠ 0 := by simpa using hc
    exact mul_left_cancel₀ hc1' (by
      linear_combination (P0 1 - P1 1) * hdot - (P1 0 - P2 0) * hc2 + (P1 2 - P2 2) * hc0)
  · have hc2' : dP1 2 ≠ 0 := by simpa using hc
    exact mul_left_cancel₀ hc2' (by
      linear_combination (P0 2 - P1 2) * hdot + (P1 0 - P2 0) * hc1 - (P1 1 - P2 1) * hc0)

/-- Planar scalar-coordinate chain orthogonality: if `Ṗ_{i+1} ≠ 0`, then
`ẋ_{i+1}(yᵢ - y_{i+1}) - ẏ_{i+1}(xᵢ - x_{i+1}) = 0` and
`ẋ_{i+1}(x_{i+1} - x_{i+2}) + ẏ_{i+1}(y_{i+1} - y_{i+2}) = 0` imply
`(xᵢ - x_{i+1})(x_{i+1} - x_{i+2}) + (yᵢ - y_{i+1})(y_{i+1} - y_{i+2}) = 0`. -/
theorem chain_orthogonality_2d {x0 y0 x1 y1 x2 y2 vx1 vy1 : ℝ}
    (hne : (![vx1, vy1] : Fin 2 → ℝ) ≠ 0)
    (hcross : vx1 * (y0 - y1) - vy1 * (x0 - x1) = 0)
    (hdot : vx1 * (x1 - x2) + vy1 * (y1 - y2) = 0) :
    (x0 - x1) * (x1 - x2) + (y0 - y1) * (y1 - y2) = 0 := by
  rcases fin2_ne_zero_iff'.mp hne with hx | hy
  · exact mul_left_cancel₀ hx (by linear_combination (x0 - x1) * hdot + (y1 - y2) * hcross)
  · exact mul_left_cancel₀ hy (by linear_combination (y0 - y1) * hdot - (x1 - x2) * hcross)

/-- Consecutive nonholonomic chain constraints `nonholonomicChainConstraints N` imply the
holonomic orthogonality condition whenever `Ṗ_{i+1} ≠ 0`. -/
theorem nonholonomicChainConstraints_orthogonality {N : ℕ} (i : ℕ) (hi : i + 2 < N)
    {q v : Fin (2 * N) → ℝ} {t : ℝ}
    (hcon : ∀ ν : Fin (2 * (N - 1)), nonholonomicChainConstraints N ν q v t = 0)
    (hne : (![v ⟨2 * (i + 1), by omega⟩, v ⟨2 * (i + 1) + 1, by omega⟩] : Fin 2 → ℝ) ≠ 0) :
    (q ⟨2 * i, by omega⟩ - q ⟨2 * (i + 1), by omega⟩) *
        (q ⟨2 * (i + 1), by omega⟩ - q ⟨2 * (i + 2), by omega⟩) +
      (q ⟨2 * i + 1, by omega⟩ - q ⟨2 * (i + 1) + 1, by omega⟩) *
        (q ⟨2 * (i + 1) + 1, by omega⟩ - q ⟨2 * (i + 2) + 1, by omega⟩) = 0 := by
  have h1 := hcon ⟨(N - 1) + i, by omega⟩
  rw [nonholonomicChainConstraints_apply_cross (by dsimp; omega)] at h1
  have h2 := hcon ⟨i + 1, by omega⟩
  rw [nonholonomicChainConstraints_apply_dot (by dsimp; omega)] at h2
  have hid : (N - 1) + i - (N - 1) = i := by omega
  simp only [hid] at h1
  refine chain_orthogonality_2d hne (by linarith [h1]) (by linarith [h2])

/-- Differentiation of the holonomic chain orthogonality relation yields
`Ṗ_{i+1} · (P_{i+2} - P_{i+1}) - Ṗᵢ · (P_{i+2} - P_{i+1}) + Ṗ_{i+2} · (P_{i+1} - Pᵢ) -
Ṗ_{i+1} · (P_{i+1} - Pᵢ)`. -/
theorem deriv_chain_orthogonality_eq {d : ℕ} (P : ℕ → ℝ → Fin d → ℝ) (i : ℕ) (t : ℝ)
    (hP0 : DifferentiableAt ℝ (P i) t) (hP1 : DifferentiableAt ℝ (P (i + 1)) t)
    (hP2 : DifferentiableAt ℝ (P (i + 2)) t) :
    deriv (fun τ ↦ dotProduct (P i τ - P (i + 1) τ) (P (i + 1) τ - P (i + 2) τ)) t =
      dotProduct (deriv (P (i + 1)) t) (P (i + 2) t - P (i + 1) t) -
        dotProduct (deriv (P i) t) (P (i + 2) t - P (i + 1) t) +
        dotProduct (deriv (P (i + 2)) t) (P (i + 1) t - P i t) -
        dotProduct (deriv (P (i + 1)) t) (P (i + 1) t - P i t) := by
  have hrew : (fun τ ↦ dotProduct (P i τ - P (i + 1) τ) (P (i + 1) τ - P (i + 2) τ)) =
      fun τ ↦ dotProduct (P (i + 1) τ - P i τ) (P (i + 2) τ - P (i + 1) τ) := by
    ext τ; simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; ring
  have hd1 : DifferentiableAt ℝ (fun τ ↦ P (i + 1) τ - P i τ) t := hP1.sub hP0
  have hd2 : DifferentiableAt ℝ (fun τ ↦ P (i + 2) τ - P (i + 1) τ) t := hP2.sub hP1
  have hd1_eq : deriv (fun τ ↦ P (i + 1) τ - P i τ) t =
      deriv (P (i + 1)) t - deriv (P i) t := deriv_sub hP1 hP0
  have hd2_eq : deriv (fun τ ↦ P (i + 2) τ - P (i + 1) τ) t =
      deriv (P (i + 2)) t - deriv (P (i + 1)) t := deriv_sub hP2 hP1
  rw [hrew, deriv_dotProduct hd1 hd2, hd1_eq, hd2_eq]
  simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Differentiated orthogonality velocity equation when the chain orthogonality condition holds
identically in time. -/
theorem chain_orthogonality_velocity_eq_zero {d : ℕ} (P : ℕ → ℝ → Fin d → ℝ) (i : ℕ) (t : ℝ)
    (hP0 : DifferentiableAt ℝ (P i) t) (hP1 : DifferentiableAt ℝ (P (i + 1)) t)
    (hP2 : DifferentiableAt ℝ (P (i + 2)) t)
    (horth : ∀ τ, dotProduct (P i τ - P (i + 1) τ) (P (i + 1) τ - P (i + 2) τ) = 0) :
    dotProduct (deriv (P (i + 1)) t) (P (i + 2) t - P (i + 1) t) -
      dotProduct (deriv (P i) t) (P (i + 2) t - P (i + 1) t) +
      dotProduct (deriv (P (i + 2)) t) (P (i + 1) t - P i t) -
      dotProduct (deriv (P (i + 1)) t) (P (i + 1) t - P i t) = 0 := by
  have hz : (fun τ ↦ dotProduct (P i τ - P (i + 1) τ) (P (i + 1) τ - P (i + 2) τ)) =
      fun _ ↦ 0 := funext horth
  have hderiv := deriv_chain_orthogonality_eq P i t hP0 hP1 hP2
  rw [hz, deriv_const] at hderiv
  exact hderiv.symm

/-- Non-equivalence between the holonomic orthogonality system `\label{olprob}` (together with its
differentiated velocity equations) and the nonholonomic chain constraints `\label{ichain}`
(`nonolesempi.tex:1371-1378`): exhibits an explicit `N = 3` smooth non-degenerate trajectory with
distinct points and nonzero velocities satisfying `\label{olprob}` and its differentiated velocity
equation identically in time while violating `nonholonomicChainConstraints 3 0`
(`Ṗ₀ · (P₀ - P₁) = 0`). -/
theorem nonholonomicChain_olprob_not_imp_ichain :
    ∃ (P : ℕ → ℝ → Fin 2 → ℝ) (q : ℝ → Fin (2 * 3) → ℝ),
      (∀ τ, P 0 τ = ![q τ 0, q τ 1] ∧ P 1 τ = ![q τ 2, q τ 3] ∧ P 2 τ = ![q τ 4, q τ 5]) ∧
      (∀ τ, P 0 τ ≠ P 1 τ ∧ P 1 τ ≠ P 2 τ ∧ P 0 τ ≠ P 2 τ) ∧
      (∀ τ, ∀ i : Fin 3, DifferentiableAt ℝ (P i.val) τ ∧ deriv (P i.val) τ ≠ 0) ∧
      (∀ τ, DifferentiableAt ℝ q τ) ∧
      (∀ τ, dotProduct (P 0 τ - P 1 τ) (P 1 τ - P 2 τ) = 0) ∧
      (∀ t, dotProduct (deriv (P 1) t) (P 2 t - P 1 t) -
        dotProduct (deriv (P 0) t) (P 2 t - P 1 t) +
        dotProduct (deriv (P 2) t) (P 1 t - P 0 t) -
        dotProduct (deriv (P 1) t) (P 1 t - P 0 t) = 0) ∧
      ¬ (∀ ν : Fin (2 * (3 - 1)), nonholonomicChainConstraints 3 ν (q 0) (deriv q 0) 0 = 0) := by
  let P : ℕ → ℝ → Fin 2 → ℝ := fun i τ ↦ match i with
    | 0 => ![τ + 1, 0]
    | 1 => ![τ, 0]
    | _ => ![τ, -1]
  let q : ℝ → Fin (2 * 3) → ℝ := fun τ ↦ ![τ + 1, 0, τ, 0, τ, -1]
  have hP_diff : ∀ τ : ℝ, ∀ i : Fin 3, DifferentiableAt ℝ (P i.val) τ := fun τ i ↦
    differentiableAt_pi.mpr fun c ↦ by
      fin_cases i <;> fin_cases c <;>
        first | exact differentiableAt_id.add (differentiableAt_const 1) |
          exact differentiableAt_id | exact differentiableAt_const _
  have hP_deriv : ∀ τ : ℝ, ∀ i : Fin 3, deriv (P i.val) τ = ![1, 0] := fun τ i ↦ by
    ext c
    rw [← deriv_coord_apply (hP_diff τ i) c]
    fin_cases i <;> fin_cases c <;> simp [P]
  have hq_diff : ∀ τ : ℝ, DifferentiableAt ℝ q τ := fun τ ↦
    differentiableAt_pi.mpr fun j ↦ by
      fin_cases j <;>
        first | exact differentiableAt_id.add (differentiableAt_const 1) |
          exact differentiableAt_id | exact differentiableAt_const _
  have hdq0 : deriv q 0 = ![1, 0, 1, 0, 1, 0] := by
    ext j
    rw [← deriv_coord_apply (hq_diff 0) j]
    fin_cases j <;> simp [q]
  have horth : ∀ τ, dotProduct (P 0 τ - P 1 τ) (P 1 τ - P 2 τ) = 0 := fun τ ↦ by
    simp [P, dotProduct, Fin.sum_univ_two]
  refine ⟨P, q, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun τ ↦ ⟨?_, ?_, ?_⟩,
    fun τ i ↦ ⟨hP_diff τ i, ?_⟩, hq_diff, horth, fun t ↦ ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; simp [P] at h0
  · intro h; have h1 := congrFun h 1; simp [P] at h1
  · intro h; have h0 := congrFun h 0; simp [P] at h0
  · rw [hP_deriv τ i]; intro h; have h0 := congrFun h 0; simp at h0
  · exact chain_orthogonality_velocity_eq_zero P 0 t (hP_diff t 0) (hP_diff t 1) (hP_diff t 2) horth
  · intro h
    have h0 := h 0
    rw [nonholonomicChainConstraints_apply_dot (by decide), hdq0] at h0
    simp [q] at h0

end NonholonomicChains

end Papers.arxiv_2305_17136

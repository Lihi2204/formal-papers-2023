module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v2), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.GapEigenvalueConvergence

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2312_09667.HelmholtzShooting

/-!
# Exponential Eigenfrequency Convergence for the Defect Chain

This module formalizes Section 5.3 (Theorem 5.5) of arXiv:2312.09667v2 under standard Lean
axioms:

- Exact `(5.13)` padded `ℓ²` residual `‖(C_{m+k} - λ I) pad(v)‖₂ = 2 |β₂| |v 0|` (together with
  a counterexample refuting the `4 β₂² (v₁)²` and `0_{N-6}` typos in `(5.13)`).
- Theorem 5.5: exponential convergence
  `|λ_m - λ₀| < A e^{-B (4m + 1)}` via normal-matrix pseudospectra (`Appendix A`), together with
  exponential convergence of both the leading-order frequency `v_b √(δ λ_m / ℓ)` and genuine
  small-`δ` coupled Helmholtz resonance branches `ω_m(δ)` for general `ℓ > 0`.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix Polynomial Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ## Exact `(5.13)` Padded Residual and Erratum Counterexample -/

/-- Zero-padded embedding of a `(4m + 1)`-dimensional vector into `ℝ^{4(m + k) + 1}` with `2k`
leading and `2k` trailing zero coordinates. -/
def padDefectVec (m k : ℕ) (v : Fin (4 * m + 1) → ℝ) (i : Fin (4 * (m + k) + 1)) : ℝ :=
  if h1 : 2 * k ≤ i.1 then
    if h2 : i.1 < 2 * k + (4 * m + 1) then v ⟨i.1 - 2 * k, by omega⟩ else 0
  else 0

theorem padDefectVec_def (m k : ℕ) (v : Fin (4 * m + 1) → ℝ) :
    padDefectVec m k v = fun i ↦
      if h1 : 2 * k ≤ i.1 then
        if h2 : i.1 < 2 * k + (4 * m + 1) then v ⟨i.1 - 2 * k, by omega⟩ else 0
      else 0 := by rfl

@[simp]
theorem padDefectVec_apply (m k : ℕ) (v : Fin (4 * m + 1) → ℝ) (i : Fin (4 * (m + k) + 1)) :
    padDefectVec m k v i =
      if h1 : 2 * k ≤ i.1 then
        if h2 : i.1 < 2 * k + (4 * m + 1) then v ⟨i.1 - 2 * k, by omega⟩ else 0
      else 0 := by rfl

/-- Zero-padding preserves the Euclidean `ℓ²` norm. -/
theorem norm_padDefectVec (m k : ℕ) (v : Fin (4 * m + 1) → ℝ) :
    ‖(WithLp.toLp 2 (padDefectVec m k v) : EuclideanSpace ℝ (Fin (4 * (m + k) + 1)))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (4 * m + 1)))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let f : Fin (4 * m + 1) → Fin (4 * (m + k) + 1) := fun r ↦ ⟨2 * k + r.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
  let s : Finset (Fin (4 * (m + k) + 1)) := Finset.univ.image f
  have hzero : ∀ i ∈ Finset.univ \ s, ‖padDefectVec m k v i‖ ^ 2 = 0 := fun i hi ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image] at hi
    have hnot : ¬ (2 * k ≤ i.1 ∧ i.1 < 2 * k + (4 * m + 1)) := fun ⟨h1, h2⟩ ↦
      hi.2 ⟨⟨i.1 - 2 * k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    have hp0 : padDefectVec m k v i = 0 := by
      rw [padDefectVec_apply]; split_ifs with h1 h2
      · exact (hnot ⟨h1, h2⟩).elim
      · rfl
      · rfl
    rw [hp0, norm_zero, zero_pow two_ne_zero]
  have hs_sub : s ⊆ Finset.univ := Finset.subset_univ s
  rw [← Finset.sum_sdiff hs_sub, Finset.sum_eq_zero hzero, zero_add,
    Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hidx : (⟨2 * k + r.1 - 2 * k, by omega⟩ : Fin (4 * m + 1)) = r := Fin.ext (by dsimp; omega)
  simp only [padDefectVec_apply, f, le_add_iff_nonneg_right, zero_le, ↓reduceDIte,
    add_lt_add_iff_left, r.2]
  rw [hidx]

private theorem padded_defectCapacitanceMatrix_sub_mulVec (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    {s₁ s₂ lam : ℝ} {v : Fin (4 * m + 1) → ℝ}
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) (i : Fin (4 * (m + k) + 1)) :
    ((defectCapacitanceMatrix (m + k) s₁ s₂ - lam • 1) *ᵥ padDefectVec m k v) i =
      if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
      else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
      else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
      else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩
      else 0 := by
  have hpad_zero : ∀ j : Fin (4 * (m + k) + 1),
      ¬ (2 * k ≤ j.1 ∧ j.1 < 2 * k + (4 * m + 1)) → padDefectVec m k v j = 0 := fun j hj ↦ by
    rw [padDefectVec_apply]; split_ifs with h1 h2
    · exact (hj ⟨h1, h2⟩).elim
    · rfl
    · rfl
  have hs_shift : ∀ e : Fin (4 * m),
      defectDimerSpacings (m + k) s₁ s₂ ⟨2 * k + e.1, by omega⟩ =
        defectDimerSpacings m s₁ s₂ e := fun e ↦ by
    have hlt : 2 * k + e.1 < 2 * (m + k) ↔ e.1 < 2 * m := by omega
    have hev : Even (2 * k + e.1) ↔ Even e.1 := by rw [Nat.even_iff, Nat.even_iff]; omega
    simp only [defectDimerSpacings_apply, hlt, hev]
  have hs_left_gap : defectDimerSpacings (m + k) s₁ s₂ ⟨2 * k - 1, by omega⟩ = s₂ := by
    simp [defectDimerSpacings_apply, show 2 * k - 1 < 2 * (m + k) by omega, Nat.even_iff]; omega
  have hs_right_gap : defectDimerSpacings (m + k) s₁ s₂ ⟨2 * k + 4 * m, by omega⟩ = s₂ := by
    simp [defectDimerSpacings_apply, show ¬ (2 * k + 4 * m < 2 * (m + k)) by omega,
      show Even (2 * k + 4 * m) from ⟨k + 2 * m, by omega⟩]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_apply_flux]
  by_cases hA : i.1 + 1 < 2 * k
  · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
        else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
        else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
        else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) = 0 by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]]
    have hp0 : padDefectVec m k v i = 0 := hpad_zero _ (by omega)
    have hpL : ∀ h : 0 < i.1, padDefectVec m k v ⟨i.1 - 1, by omega⟩ = 0 := fun _ ↦
      hpad_zero _ (by dsimp; omega)
    have hpR : ∀ h : i.1 < 4 * (m + k) + 1 - 1, padDefectVec m k v ⟨i.1 + 1, by omega⟩ = 0 :=
      fun _ ↦ hpad_zero _ (by dsimp; omega)
    by_cases h1 : 0 < i.1 <;> by_cases h2 : i.1 < 4 * (m + k) + 1 - 1
    · rw [dite_eq_left h1, dite_eq_left h2, hp0, hpL h1, hpR h2]; ring
    · rw [dite_eq_left h1, dite_eq_right h2, hp0, hpL h1]; ring
    · rw [dite_eq_right h1, dite_eq_left h2, hp0, hpR h2]; ring
    · rw [dite_eq_right h1, dite_eq_right h2, hp0]; ring
  · by_cases hB : i.1 + 1 = 2 * k
    · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
          else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
          else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
          else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) =
          beta2 s₂ * v ⟨0, by omega⟩ by rw [ite_eq_left hB]]
      have h1 : 0 < i.1 := by omega
      have h2 : i.1 < 4 * (m + k) + 1 - 1 := by omega
      have hp0 : padDefectVec m k v i = 0 := hpad_zero _ (by omega)
      have hpL : padDefectVec m k v ⟨i.1 - 1, by omega⟩ = 0 := hpad_zero _ (by dsimp; omega)
      have hpR : padDefectVec m k v ⟨i.1 + 1, by omega⟩ = v ⟨0, by omega⟩ := by
        rw [padDefectVec_apply]
        simp only [show 2 * k ≤ i.1 + 1 by omega, show i.1 + 1 < 2 * k + (4 * m + 1) by omega,
          ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      have he_eq : (⟨i.1, h2⟩ : Fin (4 * (m + k))) = ⟨2 * k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [dite_eq_left h1, dite_eq_left h2, hp0, hpL, hpR, he_eq, hs_left_gap, beta2_apply]
      ring
    · by_cases hC : i.1 = 2 * k
      · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
            else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
            else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
            else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) =
            -beta2 s₂ * v ⟨0, by omega⟩ by rw [ite_eq_right hB, ite_eq_left hC]]
        have h1 : 0 < i.1 := by omega
        have h2 : i.1 < 4 * (m + k) + 1 - 1 := by omega
        have hp0 : padDefectVec m k v i = v ⟨0, by omega⟩ := by
          rw [padDefectVec_apply]
          simp only [show 2 * k ≤ i.1 by omega,
            show i.1 < 2 * k + (4 * m + 1) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        have hpL : padDefectVec m k v ⟨i.1 - 1, by omega⟩ = 0 := hpad_zero _ (by dsimp; omega)
        have hpR : padDefectVec m k v ⟨i.1 + 1, by omega⟩ = v ⟨1, by omega⟩ := by
          rw [padDefectVec_apply]
          simp only [show 2 * k ≤ i.1 + 1 by omega,
            show i.1 + 1 < 2 * k + (4 * m + 1) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        have heL : (⟨i.1 - 1, by omega⟩ : Fin (4 * (m + k))) = ⟨2 * k - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heR : (⟨i.1, h2⟩ : Fin (4 * (m + k))) = ⟨2 * k + 0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hrow0 := congrFun hv ⟨0, by omega⟩
        rw [defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_apply_flux,
          dite_eq_right (Nat.not_lt_zero _),
          dite_eq_left (by omega : (0 : ℕ) < 4 * m + 1 - 1)] at hrow0
        simp only [Pi.smul_apply, smul_eq_mul, zero_add] at hrow0
        rw [dite_eq_left h1, dite_eq_left h2, hp0, hpL, hpR, heL, heR, hs_left_gap,
          hs_shift ⟨0, by omega⟩, beta2_apply]
        linarith
      · by_cases hD : i.1 < 2 * k + 4 * m
        · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
              else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
              else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
              else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) = 0 by
            rw [ite_eq_right hB, ite_eq_right hC, ite_eq_right (by omega),
              ite_eq_right (by omega)]]
          let r := i.1 - 2 * k
          have hr_pos : 0 < r := by omega
          have hr_lt : r < 4 * m := by omega
          have h1 : 0 < i.1 := by omega
          have h2 : i.1 < 4 * (m + k) + 1 - 1 := by omega
          have hp0 : padDefectVec m k v i = v ⟨r, by omega⟩ := by
            rw [padDefectVec_apply]
            simp only [show 2 * k ≤ i.1 by omega, show i.1 < 2 * k + (4 * m + 1) by omega,
              ↓reduceDIte]
            congr 1
          have hpL : padDefectVec m k v ⟨i.1 - 1, by omega⟩ = v ⟨r - 1, by omega⟩ := by
            rw [padDefectVec_apply]
            simp only [show 2 * k ≤ i.1 - 1 by omega, show i.1 - 1 < 2 * k + (4 * m + 1) by omega,
              ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp [r]; omega)
          have hpR : padDefectVec m k v ⟨i.1 + 1, by omega⟩ = v ⟨r + 1, by omega⟩ := by
            rw [padDefectVec_apply]
            simp only [show 2 * k ≤ i.1 + 1 by omega, show i.1 + 1 < 2 * k + (4 * m + 1) by omega,
              ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp [r]; omega)
          have heL : (⟨i.1 - 1, by omega⟩ : Fin (4 * (m + k))) = ⟨2 * k + (r - 1), by omega⟩ :=
            Fin.ext (by dsimp [r]; omega)
          have heR : (⟨i.1, h2⟩ : Fin (4 * (m + k))) = ⟨2 * k + r, by omega⟩ :=
            Fin.ext (by dsimp [r]; omega)
          have hrow_r := congrFun hv ⟨r, by omega⟩
          rw [defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_apply_flux,
            dite_eq_left hr_pos, dite_eq_left (by omega : r < 4 * m + 1 - 1)] at hrow_r
          simp only [Pi.smul_apply, smul_eq_mul] at hrow_r
          rw [dite_eq_left h1, dite_eq_left h2, hp0, hpL, hpR, heL, heR,
            hs_shift ⟨r - 1, by omega⟩, hs_shift ⟨r, hr_lt⟩]
          linarith
        · by_cases hE : i.1 = 2 * k + 4 * m
          · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
                else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
                else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
                else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) =
                -beta2 s₂ * v ⟨4 * m, by omega⟩ by
                  rw [ite_eq_right hB, ite_eq_right hC, ite_eq_left hE]]
            have h1 : 0 < i.1 := by omega
            have h2 : i.1 < 4 * (m + k) + 1 - 1 := by omega
            have hp0 : padDefectVec m k v i = v ⟨4 * m, by omega⟩ := by
              rw [padDefectVec_apply]
              simp only [show 2 * k ≤ i.1 by omega, show i.1 < 2 * k + (4 * m + 1) by omega,
                ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            have hpL : padDefectVec m k v ⟨i.1 - 1, by omega⟩ = v ⟨4 * m - 1, by omega⟩ := by
              rw [padDefectVec_apply]
              simp only [show 2 * k ≤ i.1 - 1 by omega,
                show i.1 - 1 < 2 * k + (4 * m + 1) by omega, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            have hpR : padDefectVec m k v ⟨i.1 + 1, by omega⟩ = 0 := hpad_zero _ (by dsimp; omega)
            have heL : (⟨i.1 - 1, by omega⟩ : Fin (4 * (m + k))) =
                ⟨2 * k + (4 * m - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have heR : (⟨i.1, h2⟩ : Fin (4 * (m + k))) = ⟨2 * k + 4 * m, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hrow_last := congrFun hv ⟨4 * m, by omega⟩
            rw [defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_apply_flux,
              dite_eq_left (by omega : 0 < 4 * m),
              dite_eq_right (by omega : ¬ (4 * m < 4 * m + 1 - 1))] at hrow_last
            simp only [Pi.smul_apply, smul_eq_mul, add_zero] at hrow_last
            rw [dite_eq_left h1, dite_eq_left h2, hp0, hpL, hpR, heL, heR,
              hs_shift ⟨4 * m - 1, by omega⟩, hs_right_gap, beta2_apply]
            linarith
          · by_cases hF : i.1 = 2 * k + 4 * m + 1
            · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
                  else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
                  else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
                  else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) =
                  beta2 s₂ * v ⟨4 * m, by omega⟩ by
                    rw [ite_eq_right hB, ite_eq_right hC, ite_eq_right hE, ite_eq_left hF]]
              have h1 : 0 < i.1 := by omega
              have hp0 : padDefectVec m k v i = 0 := hpad_zero _ (by omega)
              have hpL : padDefectVec m k v ⟨i.1 - 1, by omega⟩ = v ⟨4 * m, by omega⟩ := by
                rw [padDefectVec_apply]
                simp only [show 2 * k ≤ i.1 - 1 by omega,
                  show i.1 - 1 < 2 * k + (4 * m + 1) by omega, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              have hpR : ∀ h : i.1 < 4 * (m + k) + 1 - 1,
                  padDefectVec m k v ⟨i.1 + 1, by omega⟩ = 0 := fun _ ↦
                hpad_zero _ (by dsimp; omega)
              have heL : (⟨i.1 - 1, by omega⟩ : Fin (4 * (m + k))) = ⟨2 * k + 4 * m, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [dite_eq_left h1]
              by_cases h2' : i.1 < 4 * (m + k) + 1 - 1
              · rw [dite_eq_left h2', hp0, hpL, hpR h2', heL, hs_right_gap, beta2_apply]; ring
              · rw [dite_eq_right h2', hp0, hpL, heL, hs_right_gap, beta2_apply]; ring
            · rw [show (if i.1 + 1 = 2 * k then beta2 s₂ * v ⟨0, by omega⟩
                  else if i.1 = 2 * k then -beta2 s₂ * v ⟨0, by omega⟩
                  else if i.1 = 2 * k + 4 * m then -beta2 s₂ * v ⟨4 * m, by omega⟩
                  else if i.1 = 2 * k + 4 * m + 1 then beta2 s₂ * v ⟨4 * m, by omega⟩ else 0) =
                  0 by rw [ite_eq_right hB, ite_eq_right hC, ite_eq_right hE, ite_eq_right hF]]
              have hp0 : padDefectVec m k v i = 0 := hpad_zero _ (by omega)
              have hpL : ∀ h : 0 < i.1, padDefectVec m k v ⟨i.1 - 1, by omega⟩ = 0 := fun _ ↦
                hpad_zero _ (by dsimp; omega)
              have hpR : ∀ h : i.1 < 4 * (m + k) + 1 - 1,
                  padDefectVec m k v ⟨i.1 + 1, by omega⟩ = 0 := fun _ ↦
                hpad_zero _ (by dsimp; omega)
              by_cases h1' : 0 < i.1 <;> by_cases h2' : i.1 < 4 * (m + k) + 1 - 1
              · rw [dite_eq_left h1', dite_eq_left h2', hp0, hpL h1', hpR h2']; ring
              · rw [dite_eq_left h1', dite_eq_right h2', hp0, hpL h1']; ring
              · rw [dite_eq_right h1', dite_eq_left h2', hp0, hpR h2']; ring
              · rw [dite_eq_right h1', dite_eq_right h2', hp0]; ring

/-- Exact `(5.13)` `ℓ²` pseudoeigenvector residual norm for `padDefectVec m k v` on
`defectCapacitanceMatrix (m + k) s₁ s₂`: `‖(C_{m+k} - λ I) pad(v)‖₂ = 2 |β₂| |v 0|`. -/
theorem norm_padded_defect_residual (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) {s₁ s₂ lam : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) {v : Fin (4 * m + 1) → ℝ} (hv_nz : v ≠ 0)
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) :
    ‖(WithLp.toLp 2 ((lam • (1 : Matrix (Fin (4 * (m + k) + 1)) (Fin (4 * (m + k) + 1)) ℝ) -
        defectCapacitanceMatrix (m + k) s₁ s₂) *ᵥ padDefectVec m k v) :
        EuclideanSpace ℝ (Fin (4 * (m + k) + 1)))‖ =
      2 * |beta2 s₂| * |v ⟨0, by omega⟩| := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hneg : ((lam • (1 : Matrix (Fin (4 * (m + k) + 1)) (Fin (4 * (m + k) + 1)) ℝ) -
      defectCapacitanceMatrix (m + k) s₁ s₂) *ᵥ padDefectVec m k v) =
      -((defectCapacitanceMatrix (m + k) s₁ s₂ - lam • 1) *ᵥ padDefectVec m k v) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, neg_sub]
  rw [show (WithLp.toLp 2 ((lam • (1 : Matrix (Fin (4 * (m + k) + 1))
      (Fin (4 * (m + k) + 1)) ℝ) - defectCapacitanceMatrix (m + k) s₁ s₂) *ᵥ
      padDefectVec m k v) : EuclideanSpace ℝ (Fin (4 * (m + k) + 1))) =
      -(WithLp.toLp 2 ((defectCapacitanceMatrix (m + k) s₁ s₂ - lam • 1) *ᵥ
        padDefectVec m k v)) from WithLp.ofLp_injective 2 hneg, norm_neg]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  let i₁ : Fin (4 * (m + k) + 1) := ⟨2 * k - 1, by omega⟩
  let i₂ : Fin (4 * (m + k) + 1) := ⟨2 * k, by omega⟩
  let i₃ : Fin (4 * (m + k) + 1) := ⟨2 * k + 4 * m, by omega⟩
  let i₄ : Fin (4 * (m + k) + 1) := ⟨2 * k + 4 * m + 1, by omega⟩
  have hdisj : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
      dsimp [i₁, i₂, i₃, i₄] at this <;> omega
  let w := (defectCapacitanceMatrix (m + k) s₁ s₂ - lam • 1) *ᵥ padDefectVec m k v
  have hsub :
      ∑ i : Fin (4 * (m + k) + 1), ‖w i‖ ^ 2 =
        ‖w i₁‖ ^ 2 + ‖w i₂‖ ^ 2 + ‖w i₃‖ ^ 2 + ‖w i₄‖ ^ 2 := by
    have hs_sub : ({i₁, i₂, i₃, i₄} : Finset (Fin (4 * (m + k) + 1))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hzero : ∀ i ∈ Finset.univ \ ({i₁, i₂, i₃, i₄} : Finset _), ‖w i‖ ^ 2 = 0 := fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton, not_or, not_or, not_or] at hi
      have hne1 : i.1 + 1 ≠ 2 * k := fun h ↦ hi.2.1 (Fin.ext (by dsimp [i₁]; omega))
      have hne2 : i.1 ≠ 2 * k := fun h ↦ hi.2.2.1 (Fin.ext h)
      have hne3 : i.1 ≠ 2 * k + 4 * m := fun h ↦ hi.2.2.2.1 (Fin.ext h)
      have hne4 : i.1 ≠ 2 * k + 4 * m + 1 := fun h ↦ hi.2.2.2.2 (Fin.ext h)
      have hw0 : w i = 0 := by
        dsimp only [w]
        rw [padded_defectCapacitanceMatrix_sub_mulVec m k hm hk hv i]
        simp [hne1, hne2, hne3, hne4]
      rw [hw0, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_sdiff hs_sub, Finset.sum_eq_zero hzero, zero_add]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2.1, hdisj.2.2.2.2.1, hdisj.2.2.2.2.2,
      not_false_eq_true, or_self]
    ring
  have hw1 : w i₁ = beta2 s₂ * v ⟨0, by omega⟩ := by
    dsimp only [w]; rw [padded_defectCapacitanceMatrix_sub_mulVec m k hm hk hv]
    split_ifs <;> first | (exfalso; dsimp [i₁] at *; omega) | rfl
  have hw2 : w i₂ = -beta2 s₂ * v ⟨0, by omega⟩ := by
    dsimp only [w]; rw [padded_defectCapacitanceMatrix_sub_mulVec m k hm hk hv]
    split_ifs <;> first | (exfalso; dsimp [i₂] at *; omega) | rfl
  have hw3 : w i₃ = -beta2 s₂ * v ⟨4 * m, by omega⟩ := by
    dsimp only [w]; rw [padded_defectCapacitanceMatrix_sub_mulVec m k hm hk hv]
    split_ifs <;> first | (exfalso; dsimp [i₃] at *; omega) | rfl
  have hw4 : w i₄ = beta2 s₂ * v ⟨4 * m, by omega⟩ := by
    dsimp only [w]; rw [padded_defectCapacitanceMatrix_sub_mulVec m k hm hk hv]
    split_ifs <;> first | (exfalso; dsimp [i₄] at *; omega) | rfl
  have hlast_abs := abs_eigenvector_rev_last_eq_zero hm hs₁ hs₁₂ hv_nz hv
  have hlast_sq : (v ⟨4 * m, by omega⟩) ^ 2 = (v ⟨0, by omega⟩) ^ 2 := by
    rw [← sq_abs, hlast_abs, sq_abs]
  rw [hsub, hw1, hw2, hw3, hw4]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]
  rw [hlast_sq]
  ring

/-- Counterexample for the `(5.13)` typos: at `m = 1, k = 1, s₁ = 1, s₂ = 2` (`N = 5`),
`v = (1/√6) (1, 0, -2, 0, 1)ᵀ` is an `ℓ²`-unit eigenvector of `defectCapacitanceMatrix 1 1 2` with
eigenvalue `λ = 1` (boundary of `Γ`), yet `‖(C_9 - I) pad(v)‖₂ = 1/√6 ≠ 1/6 = 4 β₂² (v₁)²`
(missing square root on `(5.13)`), and `N + 4 = 9` whereas `(5 - 6)` in the middle `0_{N - 6}` entry
leaves `0` zeros (`6 + (N - 6) < N + 4`). -/
theorem padded_residual_erratum_counterexample :
    let v₀ : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 (fun i : Fin 5 ↦ (1 / Real.sqrt 6) * (![1, 0, -2, 0, 1] : Fin 5 → ℝ) i)
    ‖v₀‖ = 1 ∧
      defectCapacitanceMatrix 1 1 2 *ᵥ v₀.ofLp = (1 : ℝ) • v₀.ofLp ∧
      ‖(WithLp.toLp 2 (((1 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ) -
          defectCapacitanceMatrix 2 1 2) *ᵥ padDefectVec 1 1 v₀.ofLp) :
          EuclideanSpace ℝ (Fin 9))‖ = 1 / Real.sqrt 6 ∧
      ‖(WithLp.toLp 2 (((1 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ) -
          defectCapacitanceMatrix 2 1 2) *ᵥ padDefectVec 1 1 v₀.ofLp) :
          EuclideanSpace ℝ (Fin 9))‖ ≠ 4 * beta2 2 ^ 2 * (v₀.ofLp ⟨0, by decide⟩) ^ 2 := by
  let vraw : Fin 5 → ℝ := ![1, 0, -2, 0, 1]
  let v₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i : Fin 5 ↦ (1 / Real.sqrt 6) * vraw i)
  have h6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnorm1 : ‖v₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [v₀, vraw, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    field_simp [h6_pos.ne']; rw [h6_sq]; norm_num
  have hv_nz : v₀.ofLp ≠ 0 := fun h0 ↦ by
    have := hnorm1; rw [show v₀ = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at this
    exact zero_ne_one this
  have heig : defectCapacitanceMatrix 1 1 2 *ᵥ v₀.ofLp = (1 : ℝ) • v₀.ofLp := by
    have hraw := defect_chain_stability_m1_witness.2.2.2
    have hsmul : v₀.ofLp = (1 / Real.sqrt 6) • vraw := rfl
    rw [hsmul, Matrix.mulVec_smul, hraw, smul_comm]
  have hv0_0 : v₀.ofLp ⟨0, by decide⟩ = 1 / Real.sqrt 6 := by
    change (1 / Real.sqrt 6) * vraw 0 = 1 / Real.sqrt 6
    simp [vraw]
  have hres := norm_padded_defect_residual 1 1 le_rfl le_rfl (by norm_num) (by norm_num) hv_nz heig
  have hres_val : 2 * |beta2 2| * |v₀.ofLp ⟨0, by decide⟩| = 1 / Real.sqrt 6 := by
    rw [hv0_0]
    simp only [beta2_apply]
    rw [abs_neg, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (div_pos one_pos h6_pos), one_div]
    ring
  have hneq : (1 / Real.sqrt 6 : ℝ) ≠ 4 * beta2 2 ^ 2 * (v₀.ofLp ⟨0, by decide⟩) ^ 2 := by
    rw [hv0_0]
    simp only [beta2_apply, one_div]
    rw [neg_sq, inv_pow, inv_pow, h6_sq]
    intro heq
    have h6_inv : (Real.sqrt 6)⁻¹ = (6 : ℝ)⁻¹ := by linarith
    have h6' : Real.sqrt 6 = 6 := inv_injective h6_inv
    rw [h6'] at h6_sq
    norm_num at h6_sq
  refine ⟨hnorm1, heig, hres.trans hres_val, ?_⟩
  rw [hres.trans hres_val]
  exact hneq

/-! ## Exponential Convergence of Eigenvalue and Eigenfrequency (Theorem 5.5) -/

private theorem ofReal_mem_spectrum_complex_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {w : ℂ}
    (hw : w ∈ spectrum ℂ (A.map Complex.ofReal)) :
    w.re ∈ spectrum ℝ A ∧ (w.re : ℂ) = w := by
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hAC : AC.IsHermitian := by
    ext i j
    simp only [AC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (by simpa using hA.apply i j)
  have hw_root : AC.charpoly.eval w = 0 := by
    rw [← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hw
  have hw_img : w ∈ RCLike.ofReal '' Set.range hAC.eigenvalues := by
    rw [← hAC.spectrum_eq_image_range]
    exact hw
  obtain ⟨r, _, rfl⟩ := hw_img
  have hre : (RCLike.ofReal r : ℂ).re = r := Complex.ofReal_re r
  refine ⟨?_, rfl⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  have hAC_map : AC = A.map Complex.ofRealHom := rfl
  have hchar : AC.charpoly = A.charpoly.map Complex.ofRealHom := by
    rw [hAC_map, Matrix.charpoly_map]
  rw [hchar, show (RCLike.ofReal r : ℂ) = Complex.ofRealHom r from rfl,
    Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at hw_root
  simpa [hre] using hw_root

/-- **Theorem 5.5 (capacitance gap eigenvalue convergence)**: for `0 < s₁ < s₂`, there exist
constants `A > 0` and `B > 0` independent of `m` such that for all sufficiently large `m : ℕ`,
`|defectGapEigenvalue m s₁ s₂ - defectGapLimit s₁ s₂| < A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))`.
-/
theorem defectGapEigenvalue_exponential_convergence {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    ∃ A > 0, ∃ B > 0, ∀ᶠ m : ℕ in atTop,
      |defectGapEigenvalue m s₁ s₂ - defectGapLimit s₁ s₂| <
        A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by
  have hloc0 := isLocalisedInterfaceEigenvector_defectGapEigenvector hs₁ hs₁₂
  rw [isLocalisedInterfaceEigenvector_iff] at hloc0
  obtain ⟨m₁, C_e, hC_e, γ, hγ, hloc⟩ := hloc0
  set lam0 := defectGapLimit s₁ s₂
  have hmem0 : lam0 ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
    rw [← asymptoticSpectralGap_eq hs₁ hs₁₂]
    exact (defectGapLimit_mem_gap hs₁ hs₁₂).2
  set ζ := min (lam0 - 2 / s₂) (2 / s₁ - lam0) / 2
  have hζ : 0 < ζ := half_pos (lt_min (sub_pos.mpr hmem0.1) (sub_pos.mpr hmem0.2))
  have hsub : Set.Icc (lam0 - ζ) (lam0 + ζ) ⊆ asymptoticSpectralGap s₁ s₂ := fun t ht ↦ by
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
    have h1 : 2 * ζ ≤ lam0 - 2 / s₂ := by
      dsimp [ζ]; linarith [min_le_left (lam0 - 2 / s₂) (2 / s₁ - lam0)]
    have h2 : 2 * ζ ≤ 2 / s₁ - lam0 := by
      dsimp [ζ]; linarith [min_le_right (lam0 - 2 / s₂) (2 / s₁ - lam0)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp
    (eventually_defectGapEigenvalue_near_limit hs₁ hs₁₂ hζ hsub)
  set K := 2 * |beta2 s₂| * C_e + 1
  have hK_pos : 0 < K := by positivity
  have htend_eps : Tendsto (fun m : ℕ ↦ K * Real.exp (-γ * (2 * (m : ℝ)))) atTop (nhds 0) := by
    have hlin : Tendsto (fun m : ℕ ↦ -γ * (2 * (m : ℝ))) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith)
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun m : ℕ ↦ K * Real.exp (-γ * (2 * (m : ℝ)))) atTop (nhds (K * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    simpa only [mul_zero] using hmul
  obtain ⟨m₃, hm₃⟩ := Filter.eventually_atTop.mp (htend_eps.eventually (Iio_mem_nhds hζ))
  set B := γ / 2
  have hB : 0 < B := half_pos hγ
  set A := K * Real.exp (γ / 2) + 1
  have hA : 0 < A := by positivity
  refine ⟨A, hA, B, hB, Filter.eventually_atTop.mpr ⟨max (max m₁ m₂) (max m₃ 1), fun m hm ↦ ?_⟩⟩
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_m2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_m3 : m₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_ge1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  obtain ⟨hIoo, hgap, hspec⟩ := hm₂ m hm_m2
  set lam_m := defectGapEigenvalue m s₁ s₂
  let v_m := (defectGapEigenvector m s₁ s₂).ofLp
  have hv_nz : v_m ≠ 0 := (hloc m hm_m1).1
  have hv_eig : defectCapacitanceMatrix m s₁ s₂ *ᵥ v_m = lam_m • v_m :=
    defectCapacitanceMatrix_mulVec_defectGapEigenvector ⟨lam_m, hgap, hspec⟩
  have hv_pi_le : ‖v_m‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    exact (PiLp.norm_apply_le (defectGapEigenvector m s₁ s₂) j).trans
      (norm_defectGapEigenvector m s₁ s₂).le
  have hv0_bd : |v_m ⟨0, by omega⟩| ≤ C_e * Real.exp (-γ * (2 * (m : ℝ))) := by
    have hpt := (hloc m hm_m1).2 ⟨0, by omega⟩
    have hdist0 : |((0 : ℕ) : ℝ) - (2 * (m : ℝ))| = 2 * (m : ℝ) := by
      simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
    rw [hdist0] at hpt
    exact hpt.trans (mul_le_of_le_one_right (by positivity) hv_pi_le)
  set ε_m := K * Real.exp (-γ * (2 * (m : ℝ)))
  have hε_pos : 0 < ε_m := by positivity
  have hε_lt_ζ : ε_m < ζ := hm₃ m hm_m3
  have hres_lt : 2 * |beta2 s₂| * |v_m ⟨0, by omega⟩| < ε_m := by
    have h1 : 2 * |beta2 s₂| * |v_m ⟨0, by omega⟩| ≤
        (2 * |beta2 s₂| * C_e) * Real.exp (-γ * (2 * (m : ℝ))) := by
      calc 2 * |beta2 s₂| * |v_m ⟨0, by omega⟩|
          ≤ 2 * |beta2 s₂| * (C_e * Real.exp (-γ * (2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left hv0_bd (by positivity)
        _ = (2 * |beta2 s₂| * C_e) * Real.exp (-γ * (2 * (m : ℝ))) := by ring
    have hexp_pos : 0 < Real.exp (-γ * (2 * (m : ℝ))) := Real.exp_pos _
    calc 2 * |beta2 s₂| * |v_m ⟨0, by omega⟩|
        ≤ (2 * |beta2 s₂| * C_e) * Real.exp (-γ * (2 * (m : ℝ))) := h1
      _ < (2 * |beta2 s₂| * C_e + 1) * Real.exp (-γ * (2 * (m : ℝ))) := by
          rw [add_mul, one_mul]; exact lt_add_of_pos_right _ hexp_pos
      _ = ε_m := rfl
  have hk_bound : ∀ k : ℕ, 1 ≤ k → |lam_m - defectGapEigenvalue (m + k) s₁ s₂| ≤ ε_m := by
    intro k hk
    let N := 4 * (m + k) + 1
    let Cmk := defectCapacitanceMatrix (m + k) s₁ s₂
    let AC : Matrix (Fin N) (Fin N) ℂ := Cmk.map Complex.ofReal
    have hCmk : Cmk.IsHermitian := isHermitian_defectCapacitanceMatrix (m + k) s₁ s₂
    have hAC : AC.IsHermitian := by
      ext i j
      simp only [AC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
      exact congrArg Complex.ofReal (by simpa using hCmk.apply i j)
    have hnormAC : IsStarNormal AC := ⟨by rw [Commute, SemiconjBy, star_eq_conjTranspose, hAC.eq]⟩
    let u_real := padDefectVec m k v_m
    let u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i ↦ (u_real i : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hreal : ∑ i : Fin N, ‖(u_real i : ℂ)‖ ^ 2 =
          ‖(WithLp.toLp 2 u_real : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Complex.norm_real]
      rw [hreal, norm_padDefectVec m k v_m, show (WithLp.toLp 2 v_m : EuclideanSpace ℝ
        (Fin (4 * m + 1))) = defectGapEigenvector m s₁ s₂ from rfl, norm_defectGapEigenvector,
        one_pow]
    have hmul_eq : ((lam_m : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - AC) *ᵥ u.ofLp =
        fun i ↦ (((lam_m • (1 : Matrix (Fin N) (Fin N) ℝ) - Cmk) *ᵥ u_real) i : ℂ) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, AC, Matrix.map_apply, u]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hres_norm :
        ‖(WithLp.toLp 2 (((lam_m : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - AC) *ᵥ u.ofLp) :
          EuclideanSpace ℂ (Fin N))‖ < ε_m := by
      have hnorm_eq :
          ‖(WithLp.toLp 2 (((lam_m : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - AC) *ᵥ u.ofLp) :
            EuclideanSpace ℂ (Fin N))‖ =
          ‖(WithLp.toLp 2 ((lam_m • (1 : Matrix (Fin N) (Fin N) ℝ) - Cmk) *ᵥ u_real) :
            EuclideanSpace ℝ (Fin N))‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, congrFun hmul_eq i, Complex.norm_real]
      rw [hnorm_eq, norm_padded_defect_residual m k hm_ge1 hk hs₁ hs₁₂ hv_nz hv_eig]
      exact hres_lt
    have hpseudo : (lam_m : ℂ) ∈ AC.pseudospectrum ε_m :=
      Matrix.mem_pseudospectrum_iff_exists_norm_one.mpr ⟨hε_pos, u, hu_norm, hres_norm⟩
    rw [@Matrix.pseudospectrum_eq_spectrum_add_ball_of_isStarNormal _ _ _ AC hnormAC ε_m,
      Matrix.mem_spectrum_add_ball_iff] at hpseudo
    obtain ⟨w, hw_spec, hw_lt⟩ := hpseudo
    obtain ⟨hw_re_spec, hw_eq⟩ := ofReal_mem_spectrum_complex_iff hCmk hw_spec
    have hdist_re : |lam_m - w.re| < ε_m := by
      rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hw_eq]
    have hw_gap : w.re ∈ asymptoticSpectralGap s₁ s₂ := by
      rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
      have h1 : 2 * ζ ≤ lam0 - 2 / s₂ := by
        dsimp [ζ]; linarith [min_le_left (lam0 - 2 / s₂) (2 / s₁ - lam0)]
      have h2 : 2 * ζ ≤ 2 / s₁ - lam0 := by
        dsimp [ζ]; linarith [min_le_right (lam0 - 2 / s₂) (2 / s₁ - lam0)]
      have hI := abs_lt.mp (hdist_re.trans hε_lt_ζ)
      exact ⟨by linarith [hIoo.1, hI.1], by linarith [hIoo.2, hI.2]⟩
    have hw_eq_gap := defectGapEigenvalue_eq_of_mem hs₁ hs₁₂ hw_gap hw_re_spec
    rw [← hw_eq_gap]
    exact hdist_re.le
  have htend_dist : Tendsto (fun k : ℕ ↦ |lam_m - defectGapEigenvalue (m + k) s₁ s₂|)
      atTop (nhds |lam_m - lam0|) := by
    have hsub_t : Tendsto (fun k : ℕ ↦ lam_m - defectGapEigenvalue (m + k) s₁ s₂)
        atTop (nhds (lam_m - lam0)) := by
      have hcomp := (tendsto_defectGapEigenvalue hs₁ hs₁₂).comp (tendsto_add_atTop_nat m)
      exact (tendsto_const_nhds.sub hcomp).congr fun k ↦ by simp [add_comm m k]
    exact hsub_t.abs
  have hle_eps : |lam_m - lam0| ≤ ε_m :=
    le_of_tendsto htend_dist (Filter.eventually_atTop.mpr ⟨1, hk_bound⟩)
  have hexp_eq : Real.exp (-γ * (2 * (m : ℝ))) =
      Real.exp (γ / 2) * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast [B]
    ring
  have hlt_final : ε_m < A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by
    dsimp only [ε_m, A]
    rw [hexp_eq, ← mul_assoc, add_mul, one_mul]
    linarith [Real.exp_pos (-B * ((4 * m + 1 : ℕ) : ℝ))]
  exact hle_eps.trans_lt hlt_final

/-- **Theorem 5.5 (general resonator length `ℓ > 0`)**: for `0 < s₁ < s₂`, `ℓ > 0`, and
material parameters `mat`, there exist constants `A > 0, B > 0` independent of `m` and `δ`, and
branches `ω m, u m` for the defect chain `c m` of `4m + 1` resonators such that for all large `m`:
1. `defectGapEigenvalue m s₁ s₂` is the unique capacitance eigenvalue in `Γ`,
2. `ω m` is a genuine `IsSubwavelengthResonance` branch with
   `ω m δ = v_b √(δ λ_m / ℓ) + O_m(δ)` and uniform leading-order exponential convergence
   `|v_b √(δ λ₀ / ℓ) - v_b √(δ λ_m / ℓ)| < (v_b √δ A) e^{-B (4m + 1)}` for all `δ > 0`,
3. genuine small-`δ` Helmholtz eigenfrequency convergence
   `‖v_b √(δ λ₀ / ℓ) - ω m δ‖ < (v_b √δ A) e^{-B (4m + 1)}` holds eventually as `δ → 0⁺`, and
4. eventually as `δ → 0⁺`, `u m δ` is a non-trivial Helmholtz eigenmode decaying exponentially away
   from the interface `x₀ m` with `m`- and `δ`-independent rate and constant. -/
theorem subwavelength_interface_frequency_convergence_of_ell {s₁ s₂ ell : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) (hell : 0 < ell) (mat : MaterialParams) :
    let c : ∀ m : ℕ, ResonatorChain (4 * m + 1) := fun m ↦
      { ell := ell
        spacing := defectDimerSpacings m s₁ s₂
        hell := hell
        hspacing := defectDimerSpacings_pos hs₁ (lt_trans hs₁ hs₁₂) }
    let x₀ : ℕ → ℝ := fun m ↦ (c m).xL ⟨2 * m, by omega⟩
    ∃ A > 0, ∃ B > 0, ∃ C_x > 0, ∃ γ_x > 0, ∃ ω : ℕ → ℝ → ℂ, ∃ u : ℕ → ℝ → ℝ → ℂ,
      ∀ᶠ m : ℕ in atTop,
        (∃! lam ∈ asymptoticSpectralGap s₁ s₂,
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) ∧
        IsSubwavelengthResonance (c m) mat (ω m) ∧
        (∃ C_m > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖ω m δ - (mat.waveSpeedB * Real.sqrt (δ * (defectGapEigenvalue m s₁ s₂ / ell)) : ℂ)‖ ≤
            C_m * δ) ∧
        (∀ δ > 0,
          |mat.waveSpeedB * Real.sqrt (δ * (defectGapLimit s₁ s₂ / ell)) -
              mat.waveSpeedB * Real.sqrt (δ * (defectGapEigenvalue m s₁ s₂ / ell))| <
            mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))) ∧
        (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖(mat.waveSpeedB * Real.sqrt (δ * (defectGapLimit s₁ s₂ / ell)) : ℂ) - ω m δ‖ <
            mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) ∧
          u m δ ≠ 0 ∧
          IsHelmholtzSolution (c m) mat.waveSpeed mat.waveSpeedB δ (ω m δ) (u m δ) ∧
          ∃ M > 0, (∃ x ∈ (c m).resonatorSet, M ≤ ‖u m δ x‖) ∧
            ∀ x ∈ (c m).resonatorSet, ‖u m δ x‖ ≤ C_x * Real.exp (-γ_x * |x - x₀ m|) * M) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  let c : ∀ m : ℕ, ResonatorChain (4 * m + 1) := fun m ↦
    { ell := ell
      spacing := defectDimerSpacings m s₁ s₂
      hell := hell
      hspacing := defectDimerSpacings_pos hs₁ hs₂ }
  let x₀ : ℕ → ℝ := fun m ↦ (c m).xL ⟨2 * m, by omega⟩
  obtain ⟨A_lam, hA_lam, B, hB, hev_conv⟩ := defectGapEigenvalue_exponential_convergence hs₁ hs₁₂
  obtain ⟨m_loc, C_e, hC_e, γ, hγ, _, hdecay⟩ := defectGapEigenvector_center_decay hs₁ hs₁₂
  have hev_uniq := existsUnique_eigenvalue_defectCapacitanceMatrix_mem_gap hs₁ hs₁₂
  set lam0 := defectGapLimit s₁ s₂
  have hmem0 : lam0 ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
    rw [← asymptoticSpectralGap_eq hs₁ hs₁₂]
    exact (defectGapLimit_mem_gap hs₁ hs₁₂).2
  set denom := 2 * ell * Real.sqrt (2 / (s₂ * ell))
  have hdenom_pos : 0 < denom := mul_pos (mul_pos two_pos hell)
    (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hs₂ hell)))
  set A := A_lam / denom
  have hA : 0 < A := div_pos hA_lam hdenom_pos
  set γ_x := γ / (ell + s₂)
  have hγ_x : 0 < γ_x := div_pos hγ (by positivity)
  set C_x := 2 * (C_e * Real.exp γ) + 1
  have hC_x : 0 < C_x := by positivity
  have hdist_le : ∀ (m : ℕ) (j : Fin (4 * m + 1)) {x : ℝ},
      x ∈ Set.Ioo ((c m).xL j) ((c m).xR j) →
      |x - x₀ m| ≤ (|(j.1 : ℝ) - (2 * m : ℝ)| + 1) * (ell + s₂) := by
    intro m j x hx
    have hsp_le : ∀ e : Fin (4 * m), (c m).spacing e ≤ s₂ := fun e ↦ by
      simp only [c, defectDimerSpacings_apply]; split_ifs <;> linarith
    rcases le_or_gt j.1 (2 * m) with hjle | hjgt
    · have hxL_le : x₀ m - (c m).xL j ≤ ((2 * m : ℝ) - (j.1 : ℝ)) * (ell + s₂) := by
        have hsum_sub :
            (∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) -
              (∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) =
              ∑ e : Fin (4 * m), if j.1 ≤ e.1 ∧ e.1 < 2 * m then (c m).spacing e else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> first | omega | ring
        have hsum_bd :
            (∑ e : Fin (4 * m), if j.1 ≤ e.1 ∧ e.1 < 2 * m then (c m).spacing e else 0) ≤
              ((2 * m : ℝ) - (j.1 : ℝ)) * s₂ := by
          let S : Finset (Fin (4 * m)) := Finset.univ.filter fun e ↦ j.1 ≤ e.1 ∧ e.1 < 2 * m
          have hcard : S.card ≤ 2 * m - j.1 := by
            have hinj : ∀ a ∈ S, a.1 ∈ Finset.Ico j.1 (2 * m) := fun a ha ↦
              Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
            simpa [Nat.card_Ico] using
              Finset.card_le_card_of_injOn Fin.val hinj fun a _ b _ hab ↦ Fin.ext hab
          rw [← Finset.sum_filter]
          calc ∑ e ∈ S, (c m).spacing e
              ≤ ∑ _e ∈ S, s₂ := Finset.sum_le_sum fun e _ ↦ hsp_le e
            _ = (S.card : ℝ) * s₂ := by simp
            _ ≤ ((2 * m - j.1 : ℕ) : ℝ) * s₂ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs₂.le
            _ = ((2 * m : ℝ) - (j.1 : ℝ)) * s₂ := by rw [Nat.cast_sub hjle]; push_cast; rfl
        have halg : x₀ m - (c m).xL j =
            (2 * (m : ℝ) - (j.1 : ℝ)) * ell +
              ((∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) -
                ∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) := by
          dsimp only [x₀]
          simp only [ResonatorChain.xL_apply]
          have hcell : (c m).ell = ell := rfl
          change ((2 * m : ℕ) : ℝ) * (c m).ell +
              (∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) -
            ((j.1 : ℝ) * (c m).ell +
              ∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) = _
          rw [hcell]; push_cast; ring
        rw [halg, hsum_sub]
        linarith [hsum_bd]
      have hx_le : (c m).xL j < x ∧ x < (c m).xL ⟨2 * m, by omega⟩ + ell := by
        refine ⟨hx.1, hx.2.trans_le ?_⟩
        rw [ResonatorChain.xR_apply]
        linarith [xL_mono (c m) (show j ≤ ⟨2 * m, by omega⟩ from hjle)]
      have hsub_abs : |x - x₀ m| ≤ max ell (((2 * m : ℝ) - (j.1 : ℝ)) * (ell + s₂)) := by
        rw [abs_le]
        exact ⟨by linarith [hell.le, le_max_right ell (((2 * m : ℝ) - j.1) * (ell + s₂))],
          by linarith [le_max_left ell (((2 * m : ℝ) - j.1) * (ell + s₂))]⟩
      refine hsub_abs.trans (max_le ?_ ?_)
      · have h0 : 0 ≤ |(j.1 : ℝ) - (2 * m : ℝ)| := abs_nonneg _
        nlinarith [hs₂.le]
      · have hje : ((2 * m : ℝ) - (j.1 : ℝ)) = |(j.1 : ℝ) - (2 * m : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjle))]
        rw [hje]; nlinarith [hell.le, hs₂.le]
    · have hx_ge : x₀ m ≤ x := (xL_mono (c m) (show ⟨2 * m, by omega⟩ ≤ j from hjgt.le)).trans
        hx.1.le
      have hxR_le : (c m).xR j - x₀ m ≤ ((j.1 : ℝ) - (2 * m : ℝ) + 1) * (ell + s₂) := by
        have hsum_sub :
            (∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) -
              (∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) =
              ∑ e : Fin (4 * m), if 2 * m ≤ e.1 ∧ e.1 < j.1 then (c m).spacing e else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> first | omega | ring
        have hsum_bd :
            (∑ e : Fin (4 * m), if 2 * m ≤ e.1 ∧ e.1 < j.1 then (c m).spacing e else 0) ≤
              ((j.1 : ℝ) - (2 * m : ℝ)) * s₂ := by
          let S : Finset (Fin (4 * m)) := Finset.univ.filter fun e ↦ 2 * m ≤ e.1 ∧ e.1 < j.1
          have hcard : S.card ≤ j.1 - 2 * m := by
            have hinj : ∀ a ∈ S, a.1 ∈ Finset.Ico (2 * m) j.1 := fun a ha ↦
              Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
            simpa [Nat.card_Ico] using
              Finset.card_le_card_of_injOn Fin.val hinj fun a _ b _ hab ↦ Fin.ext hab
          rw [← Finset.sum_filter]
          calc ∑ e ∈ S, (c m).spacing e
              ≤ ∑ _e ∈ S, s₂ := Finset.sum_le_sum fun e _ ↦ hsp_le e
            _ = (S.card : ℝ) * s₂ := by simp
            _ ≤ ((j.1 - 2 * m : ℕ) : ℝ) * s₂ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs₂.le
            _ = ((j.1 : ℝ) - (2 * m : ℝ)) * s₂ := by rw [Nat.cast_sub hjgt.le]; push_cast; rfl
        have halg : (c m).xR j - x₀ m =
            ((j.1 : ℝ) - (2 * m : ℝ) + 1) * ell +
              ((∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) -
                ∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) := by
          dsimp only [x₀]
          simp only [ResonatorChain.xR_apply, ResonatorChain.xL_apply]
          have hcell : (c m).ell = ell := rfl
          change (j.1 : ℝ) * (c m).ell +
              (∑ e : Fin (4 * m), if e.1 < j.1 then (c m).spacing e else 0) + (c m).ell -
            (((2 * m : ℕ) : ℝ) * (c m).ell +
              ∑ e : Fin (4 * m), if e.1 < 2 * m then (c m).spacing e else 0) = _
          rw [hcell]; push_cast; ring
        rw [halg, hsum_sub]
        linarith [hsum_bd, hs₂.le]
      rw [abs_of_nonneg (sub_nonneg.mpr hx_ge)]
      have hje : (j.1 : ℝ) - (2 * m : ℝ) = |(j.1 : ℝ) - (2 * m : ℝ)| :=
        (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjgt.le))).symm
      rw [← hje]; linarith [hx.2]
  have hbranch : ∀ m : ℕ, ∃ ωm : ℝ → ℂ, ∃ um : ℝ → ℝ → ℂ,
      (m_loc ≤ m →
        (∃! lam ∈ asymptoticSpectralGap s₁ s₂,
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) →
        |defectGapEigenvalue m s₁ s₂ - lam0| < A_lam * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) →
        (∃! lam ∈ asymptoticSpectralGap s₁ s₂,
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) ∧
        IsSubwavelengthResonance (c m) mat ωm ∧
        (∃ C_m > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖ωm δ - (mat.waveSpeedB * Real.sqrt (δ * (defectGapEigenvalue m s₁ s₂ / ell)) : ℂ)‖ ≤
            C_m * δ) ∧
        (∀ δ > 0,
          |mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) -
              mat.waveSpeedB * Real.sqrt (δ * (defectGapEigenvalue m s₁ s₂ / ell))| <
            mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))) ∧
        (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖(mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) - ωm δ‖ <
            mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) ∧
          um δ ≠ 0 ∧
          IsHelmholtzSolution (c m) mat.waveSpeed mat.waveSpeedB δ (ωm δ) (um δ) ∧
          ∃ M > 0, (∃ x ∈ (c m).resonatorSet, M ≤ ‖um δ x‖) ∧
            ∀ x ∈ (c m).resonatorSet, ‖um δ x‖ ≤ C_x * Real.exp (-γ_x * |x - x₀ m|) * M)) := by
    intro m
    by_cases hcond : m_loc ≤ m ∧
        (∃! lam ∈ asymptoticSpectralGap s₁ s₂,
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) ∧
        |defectGapEigenvalue m s₁ s₂ - lam0| < A_lam * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))
    · obtain ⟨hm_loc, huniq, hconv_m⟩ := hcond
      obtain ⟨lam_ex, ⟨hgap_ex, hspec_ex⟩, _⟩ := huniq
      set lam_m := defectGapEigenvalue m s₁ s₂
      have heq_lam : lam_m = lam_ex :=
        (defectGapEigenvalue_eq_of_mem hs₁ hs₁₂ hgap_ex hspec_ex).symm
      have hgap_m : lam_m ∈ asymptoticSpectralGap s₁ s₂ := heq_lam ▸ hgap_ex
      have hspec_m : lam_m ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := heq_lam ▸ hspec_ex
      have hm_Ioo : lam_m ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
        rwa [← asymptoticSpectralGap_eq hs₁ hs₁₂]
      let v_m := (defectGapEigenvector m s₁ s₂).ofLp
      have hv_nz : v_m ≠ 0 := fun h0 ↦ by
        have hn := norm_defectGapEigenvector m s₁ s₂
        rw [show defectGapEigenvector m s₁ s₂ = 0 from WithLp.ofLp_injective 2 h0,
          norm_zero] at hn
        exact zero_ne_one hn
      have hv_eig_defect : defectCapacitanceMatrix m s₁ s₂ *ᵥ v_m = lam_m • v_m :=
        defectCapacitanceMatrix_mulVec_defectGapEigenvector ⟨lam_ex, hgap_ex, hspec_ex⟩
      have hv_eig : capacitanceMatrix (c m).spacing *ᵥ v_m =
          ((lam_m / ell) * (c m).ell) • v_m := by
        have hmul : (lam_m / ell) * (c m).ell = lam_m := div_mul_cancel₀ _ hell.ne'
        rwa [hmul, ← defectCapacitanceMatrix_def]
      obtain ⟨_, ωf, uf, hsub, ⟨C_m, hCm, hev_freq⟩, hev_mode, ⟨C', hC', hev_approx⟩, _⟩ :=
        subwavelength_resonance_of_eigenpair (by omega) (c m) mat hv_nz hv_eig
      have hsqrt_diff : |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)| <
          A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by
        have hlo0 : 2 / (s₂ * ell) < lam0 / ell := by
          rw [show (2 / (s₂ * ell) : ℝ) = (2 / s₂) / ell by ring]
          exact div_lt_div_of_pos_right hmem0.1 hell
        have hlom : 2 / (s₂ * ell) < lam_m / ell := by
          rw [show (2 / (s₂ * ell) : ℝ) = (2 / s₂) / ell by ring]
          exact div_lt_div_of_pos_right hm_Ioo.1 hell
        have hrt0 : Real.sqrt (2 / (s₂ * ell)) < Real.sqrt (lam0 / ell) :=
          Real.sqrt_lt_sqrt (by positivity) hlo0
        have hrtm : Real.sqrt (2 / (s₂ * ell)) < Real.sqrt (lam_m / ell) :=
          Real.sqrt_lt_sqrt (by positivity) hlom
        have hsum_gt : 2 * Real.sqrt (2 / (s₂ * ell)) <
            Real.sqrt (lam0 / ell) + Real.sqrt (lam_m / ell) := by linarith
        have hsum_pos : 0 < Real.sqrt (lam0 / ell) + Real.sqrt (lam_m / ell) := by
          have := Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hs₂ hell)); linarith
        have hdiff_id : (Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)) *
            (Real.sqrt (lam0 / ell) + Real.sqrt (lam_m / ell)) = (lam0 - lam_m) / ell := by
          have h0_nn : 0 ≤ lam0 / ell := (div_pos (lt_trans (div_pos two_pos hs₂) hmem0.1) hell).le
          have hm_nn : 0 ≤ lam_m / ell :=
            (div_pos (lt_trans (div_pos two_pos hs₂) hm_Ioo.1) hell).le
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt h0_nn, Real.sq_sqrt hm_nn]
          ring
        have hdiv_eq : |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)| =
            |(lam0 - lam_m) / ell| / (Real.sqrt (lam0 / ell) + Real.sqrt (lam_m / ell)) := by
          rw [← hdiff_id, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
        have hnum_lt : |(lam0 - lam_m) / ell| <
            (A_lam * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))) / ell := by
          rw [abs_div, abs_of_pos hell, abs_sub_comm]
          exact div_lt_div_of_pos_right hconv_m hell
        rw [hdiv_eq]
        calc |(lam0 - lam_m) / ell| / (Real.sqrt (lam0 / ell) + Real.sqrt (lam_m / ell))
            ≤ |(lam0 - lam_m) / ell| / (2 * Real.sqrt (2 / (s₂ * ell))) :=
              div_le_div_of_nonneg_left (abs_nonneg _)
                (mul_pos two_pos (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hs₂ hell))))
                hsum_gt.le
          _ < ((A_lam * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))) / ell) /
                (2 * Real.sqrt (2 / (s₂ * ell))) :=
              div_lt_div_of_pos_right hnum_lt
                (mul_pos two_pos (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hs₂ hell))))
          _ = A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by
              dsimp [A, denom]; ring
      refine ⟨ωf, uf, fun _ huniq' _ ↦ ⟨huniq', hsub, ⟨C_m, hCm, hev_freq⟩, ?_, ?_⟩⟩
      · intro δ hδ
        have hfac : mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) -
            mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell)) =
            mat.waveSpeedB * Real.sqrt δ * (Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)) := by
          rw [Real.sqrt_mul hδ.le, Real.sqrt_mul hδ.le]; ring
        rw [hfac, abs_mul, abs_of_pos (mul_pos mat.waveSpeedB_pos (Real.sqrt_pos.mpr hδ))]
        nlinarith [mul_pos mat.waveSpeedB_pos (Real.sqrt_pos.mpr hδ)]
      · let uHat : ℝ → ℂ := fun x ↦
          ∑ j : Fin (4 * m + 1), (v_m j : ℂ) * (hatBasis (c m) j x : ℂ)
        have huHat_eval : ∀ (j : Fin (4 * m + 1)) {x : ℝ},
            x ∈ Set.Ioo ((c m).xL j) ((c m).xR j) → uHat x = (v_m j : ℂ) := fun j x hx ↦ by
          dsimp only [uHat]
          have hxIcc : x ∈ Set.Icc ((c m).xL j) ((c m).xR j) := ⟨hx.1.le, hx.2.le⟩
          refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_)
            (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
            (by rw [hatBasis_of_mem_Icc (c m) j hxIcc, Complex.ofReal_one, mul_one])
          rw [hatBasis_eq_zero_of_mem_other_Icc (c m) hk hxIcc, Complex.ofReal_zero, mul_zero]
        have hv_mid_pos : 0 < |v_m ⟨2 * m, by omega⟩| := (hdecay m hm_loc).1
        set M_raw := |v_m ⟨2 * m, by omega⟩|
        set diam := ((4 * (m : ℝ) + 1) * (ell + s₂))
        set tol := (M_raw / 2) * Real.exp (-γ_x * diam)
        have htol_pos : 0 < tol := mul_pos (half_pos hv_mid_pos) (Real.exp_pos _)
        set margin := mat.waveSpeedB * (A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) -
          |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)|)
        have hmargin_pos : 0 < margin := mul_pos mat.waveSpeedB_pos (sub_pos.mpr hsqrt_diff)
        have ht_sqrt : Tendsto (fun δ : ℝ ↦ Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
        have ht_C' :
            Tendsto (fun δ : ℝ ↦ C' * Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul ht_sqrt
        have hev_tol : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), C' * Real.sqrt δ ≤ tol :=
          (ht_C'.eventually (Iio_mem_nhds htol_pos)).mono fun _ h ↦ h.le
        have ht_Cm :
            Tendsto (fun δ : ℝ ↦ C_m * Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul ht_sqrt
        have hev_margin : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), C_m * Real.sqrt δ < margin :=
          ht_Cm.eventually (Iio_mem_nhds hmargin_pos)
        have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        filter_upwards [eventually_mem_nhdsWithin, hev_freq, hev_mode, hev_approx, hev_tol,
          hev_margin] with δ hδ_pos hω_bd ⟨hu_nz, hsol, _⟩ happrox_x hδ_tol hδ_margin
        refine ⟨?_, hu_nz, hsol, M_raw / 2, half_pos hv_mid_pos, ?_, ?_⟩
        · have htri : ‖(mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) - ωf δ‖ ≤
              |mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) -
                mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell))| +
              ‖ωf δ - (mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell)) : ℂ)‖ := by
            have hadd := norm_add_le
              ((mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) -
                (mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell)) : ℂ))
              (-((ωf δ - (mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell)) : ℂ))))
            have heq : (mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) - ωf δ =
                ((mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) -
                  (mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell)) : ℂ)) +
                (-((ωf δ - (mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell)) : ℂ)))) := by ring
            have hn_eq :
                ‖(mat.waveSpeedB : ℂ) * (Real.sqrt (δ * (lam0 / ell)) : ℂ) -
                  (mat.waveSpeedB : ℂ) * (Real.sqrt (δ * (lam_m / ell)) : ℂ)‖ =
                |mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) -
                  mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell))| := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
                Complex.norm_real, Real.norm_eq_abs]
            rw [← heq, norm_neg, hn_eq] at hadd
            exact hadd
          have hlead : |mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) -
              mat.waveSpeedB * Real.sqrt (δ * (lam_m / ell))| = Real.sqrt δ *
                (mat.waveSpeedB * |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)|) := by
            rw [Real.sqrt_mul hδ_pos.le, Real.sqrt_mul hδ_pos.le, show
              mat.waveSpeedB * (Real.sqrt δ * Real.sqrt (lam0 / ell)) -
                mat.waveSpeedB * (Real.sqrt δ * Real.sqrt (lam_m / ell)) =
                Real.sqrt δ *
                  (mat.waveSpeedB * (Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)))
              by ring, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg δ),
              abs_of_pos mat.waveSpeedB_pos]
          have hCm_eq : C_m * δ = Real.sqrt δ * (C_m * Real.sqrt δ) := by
            have := Real.mul_self_sqrt hδ_pos.le
            calc C_m * δ = C_m * (Real.sqrt δ * Real.sqrt δ) := by rw [this]
              _ = Real.sqrt δ * (C_m * Real.sqrt δ) := by ring
          have hrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
          have hsum_lt : mat.waveSpeedB * |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)| +
              C_m * Real.sqrt δ <
              mat.waveSpeedB * (A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))) := by
            dsimp [margin] at hδ_margin; linarith
          have hcomb : ‖(mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) - ωf δ‖ ≤
              Real.sqrt δ * (mat.waveSpeedB *
                |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)| + C_m * Real.sqrt δ) := by
            rw [mul_add, ← hlead, ← hCm_eq]; linarith
          calc ‖(mat.waveSpeedB * Real.sqrt (δ * (lam0 / ell)) : ℂ) - ωf δ‖
              ≤ Real.sqrt δ * (mat.waveSpeedB *
                  |Real.sqrt (lam0 / ell) - Real.sqrt (lam_m / ell)| + C_m * Real.sqrt δ) := hcomb
            _ < Real.sqrt δ * (mat.waveSpeedB * (A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)))) :=
                mul_lt_mul_of_pos_left hsum_lt hrt_pos
            _ = mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by ring
        · let xm := ((c m).xL ⟨2 * m, by omega⟩ + (c m).xR ⟨2 * m, by omega⟩) / 2
          have hxm_ioo : xm ∈ Set.Ioo ((c m).xL ⟨2 * m, by omega⟩)
              ((c m).xR ⟨2 * m, by omega⟩) := by
            have hlt := (c m).xL_lt_xR ⟨2 * m, by omega⟩
            dsimp only [xm]; exact ⟨by linarith, by linarith⟩
          have hxm_res : xm ∈ (c m).resonatorSet := by
            rw [ResonatorChain.resonatorSet_def]
            exact Set.mem_iUnion.mpr ⟨⟨2 * m, by omega⟩, hxm_ioo⟩
          have hxm_Icc : xm ∈ Set.Icc ((c m).xL ⟨0, by omega⟩) ((c m).xR ⟨4 * m, by omega⟩) :=
            ⟨(xL_mono (c m) (Nat.zero_le _)).trans hxm_ioo.1.le,
              hxm_ioo.2.le.trans (xR_mono (c m) (show (⟨2 * m, by omega⟩ : Fin (4 * m + 1)) ≤
                ⟨4 * m, by omega⟩ by change 2 * m ≤ 4 * m; omega))⟩
          have herr := happrox_x xm hxm_Icc
          have htol_le : C' * Real.sqrt δ ≤ M_raw / 2 :=
            hδ_tol.trans (mul_le_of_le_one_right (half_pos hv_mid_pos).le
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
                (by positivity))))
          have hu_eq : ‖uHat xm‖ = M_raw := by
            rw [huHat_eval ⟨2 * m, by omega⟩ hxm_ioo, Complex.norm_real, Real.norm_eq_abs]
          have htri := norm_sub_norm_le (uHat xm) (uf δ xm)
          rw [norm_sub_rev (uHat xm) (uf δ xm)] at htri
          exact ⟨xm, hxm_res, by linarith⟩
        · intro x hx
          rw [ResonatorChain.resonatorSet_def, Set.mem_iUnion] at hx
          obtain ⟨j, hj⟩ := hx
          have hx_Icc : x ∈ Set.Icc ((c m).xL ⟨0, by omega⟩) ((c m).xR ⟨4 * m, by omega⟩) :=
            ⟨(xL_mono (c m) (Nat.zero_le _)).trans hj.1.le,
              hj.2.le.trans (xR_mono (c m) (show j ≤ ⟨4 * m, by omega⟩ from
                Nat.le_of_lt_succ j.2))⟩
          have hdist := hdist_le m j hj
          have hj_diam : |x - x₀ m| ≤ diam := by
            have hj_le : |(j.1 : ℝ) - (2 * m : ℝ)| ≤ 4 * (m : ℝ) := by
              have : (j.1 : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
              rw [abs_le]; constructor <;> linarith
            have h1 : |(j.1 : ℝ) - (2 * m : ℝ)| + 1 ≤ 4 * (m : ℝ) + 1 := by linarith
            exact hdist.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
          have herr : ‖uf δ x - uHat x‖ ≤ (M_raw / 2) * Real.exp (-γ_x * |x - x₀ m|) :=
            (happrox_x x hx_Icc).trans (hδ_tol.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj_diam (by linarith)))
              (half_pos hv_mid_pos).le))
          have hu_bd :
              ‖uHat x‖ ≤ (C_e * Real.exp γ) * Real.exp (-γ_x * |x - x₀ m|) * M_raw := by
            rw [huHat_eval j hj, Complex.norm_real, Real.norm_eq_abs]
            have hpt := (hdecay m hm_loc).2 j
            have hexp : Real.exp (-γ * |(j.1 : ℝ) - (2 * m : ℝ)|) ≤
                Real.exp γ * Real.exp (-γ_x * |x - x₀ m|) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hdiv : |x - x₀ m| / (ell + s₂) - 1 ≤ |(j.1 : ℝ) - (2 * m : ℝ)| := by
                rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
                exact hdist
              have hmul : -γ * |(j.1 : ℝ) - (2 * m : ℝ)| ≤
                  -γ * (|x - x₀ m| / (ell + s₂) - 1) :=
                mul_le_mul_of_nonpos_left hdiv (by linarith)
              have heq : -γ * (|x - x₀ m| / (ell + s₂) - 1) = γ + -γ_x * |x - x₀ m| := by
                dsimp [γ_x]; ring
              linarith
            calc |v_m j|
                ≤ C_e * Real.exp (-γ * |(j.1 : ℝ) - (2 * m : ℝ)|) * M_raw := hpt
              _ ≤ C_e * (Real.exp γ * Real.exp (-γ_x * |x - x₀ m|)) * M_raw :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC_e.le)
                    hv_mid_pos.le
              _ = (C_e * Real.exp γ) * Real.exp (-γ_x * |x - x₀ m|) * M_raw := by ring
          have htri : ‖uf δ x‖ ≤ ‖uHat x‖ + ‖uf δ x - uHat x‖ := by
            calc ‖uf δ x‖ = ‖uHat x + (uf δ x - uHat x)‖ := by ring_nf
              _ ≤ ‖uHat x‖ + ‖uf δ x - uHat x‖ := norm_add_le _ _
          calc ‖uf δ x‖
              ≤ ‖uHat x‖ + ‖uf δ x - uHat x‖ := htri
            _ ≤ (C_e * Real.exp γ) * Real.exp (-γ_x * |x - x₀ m|) * M_raw +
                  (M_raw / 2) * Real.exp (-γ_x * |x - x₀ m|) := add_le_add hu_bd herr
            _ = C_x * Real.exp (-γ_x * |x - x₀ m|) * (M_raw / 2) := by
                  dsimp [C_x]; ring
    · exact ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun hm_loc huniq hconv ↦
        absurd ⟨hm_loc, huniq, hconv⟩ hcond⟩
  let ω : ℕ → ℝ → ℂ := fun m ↦ (hbranch m).choose
  let u : ℕ → ℝ → ℝ → ℂ := fun m ↦ (hbranch m).choose_spec.choose
  refine ⟨A, hA, B, hB, C_x, hC_x, γ_x, hγ_x, ω, u, ?_⟩
  filter_upwards [eventually_ge_atTop m_loc, hev_uniq, hev_conv] with m hm_loc huniq hconv
  exact (hbranch m).choose_spec.choose_spec hm_loc huniq hconv

end Papers.arxiv_2312_09667

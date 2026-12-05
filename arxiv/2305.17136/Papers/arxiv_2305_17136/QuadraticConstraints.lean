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
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.NonlinearConstraintExamples

/-!
# Homogeneous Quadratic Kinematic Constraints

Formalizes the unified identification of the equal-speed, parallel-velocity,
perpendicular-chain, and nonholonomic pendulum constraints with `Dynamics.quadraticVelConstraint`
and degree-2 positive homogeneity (`Dynamics.IsPositiveHomogeneousVel 2`), matching
Section 2.2 (`\label{quadrom}`, lines 647–653) of `arXiv:2305.17136v1`.

## Main declarations

- `sameSpeedQuadCoeff`, `sameSpeedConstraint_eq_quadraticVelConstraint`
- `parallelVelQuadCoeff`, `parallelVelConstraint_eq_quadraticVelConstraint`
- `perpVelQuadCoeff`, `perpVelConstraint_eq_quadraticVelConstraint`
- `nonolPendQuadCoeff`, `nonolPendConstraint_eq_quadraticVelConstraint`
- `quadCoeffs_const_in_pos`, `examples_isPositiveHomogeneousVel_two`
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics

section Helpers

private def threeMulEquiv' (N : ℕ) : Fin N × Fin 3 ≃ Fin (3 * N) where
  toFun p := ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun k := (⟨k.val / 3, by have := k.isLt; omega⟩, ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    rcases p with ⟨i, c⟩; have := i.isLt; have := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

private lemma sum_fin_three_mul' {N : ℕ} (f : Fin (3 * N) → ℝ) :
    (∑ k : Fin (3 * N), f k) = ∑ i : Fin N, ∑ c : Fin 3,
      f ⟨3 * i.val + c.val, by have := i.isLt; have := c.isLt; omega⟩ := by
  rw [← Equiv.sum_comp (threeMulEquiv' N) f, Fintype.sum_prod_type]; rfl

private lemma sum_diag_fin3' {N : ℕ} (c : Fin N → ℝ) (v : Fin (3 * N) → ℝ) :
    (∑ r : Fin (3 * N), ∑ s : Fin (3 * N),
      (if r = s then c ⟨r.val / 3, by have := r.isLt; omega⟩ else 0) * v r * v s) =
      ∑ j : Fin N, c j *
        dotProduct ((particleVecEquiv N).symm v j) ((particleVecEquiv N).symm v j) := by
  have hdiag : (∑ r : Fin (3 * N), ∑ s : Fin (3 * N),
      (if r = s then c ⟨r.val / 3, by have := r.isLt; omega⟩ else 0) * v r * v s) =
      ∑ r : Fin (3 * N), c ⟨r.val / 3, by have := r.isLt; omega⟩ * v r ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp; ring
  rw [hdiag, sum_fin_three_mul']; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv : ∀ a : Fin 3,
      (⟨(3 * j.val + a.val) / 3, by have := j.isLt; have := a.isLt; omega⟩ : Fin N) = j :=
    fun a ↦ Fin.ext (by have := a.isLt; dsimp; omega)
  simp only [hdiv, ← Finset.mul_sum, dotProduct, Fin.sum_univ_three,
    particleVecEquiv_symm_apply, ← sq]

private lemma sum_two_entries {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (hne : a₁ ≠ a₂) (v : Fin n → ℝ) :
    (∑ r : Fin n, ∑ s : Fin n,
      (if r.val = a₁.val ∧ s.val = b₁.val then (1 : ℝ)
       else if r.val = a₂.val ∧ s.val = b₂.val then -1 else 0) * v r * v s) =
      v a₁ * v b₁ - v a₂ * v b₂ := by
  have hnea : a₁.val ≠ a₂.val := Fin.ext_iff.not.mp hne
  have hr : ∀ r : Fin n, (∑ s : Fin n,
      (if r.val = a₁.val ∧ s.val = b₁.val then (1 : ℝ)
       else if r.val = a₂.val ∧ s.val = b₂.val then -1 else 0) * v r * v s) =
      (if r = a₁ then v a₁ * v b₁ else 0) - (if r = a₂ then v a₂ * v b₂ else 0) := by
    intro r; by_cases h1 : r = a₁
    · subst h1; rw [Finset.sum_eq_single b₁
        (fun s _ hs ↦ by simp [Fin.ext_iff.not.mp hs, hnea])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hne]
    · by_cases h2 : r = a₂
      · subst h2; rw [Finset.sum_eq_single b₂
          (fun s _ hs ↦ by simp [Fin.ext_iff.not.mp hs, Fin.ext_iff.not.mp h1])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [h1, Fin.ext_iff.not.mp h1]
      · simp only [h1, h2, ↓reduceIte, sub_self]
        exact Finset.sum_eq_zero fun s _ ↦ by
          simp [Fin.ext_iff.not.mp h1, Fin.ext_iff.not.mp h2]
  simp_rw [hr]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

/-! ### Homogeneous quadratic kinematic constraints (`quadraticVelConstraint`) -/

section QuadraticClass

/-- Constant quadratic matrix coefficients for `sameSpeedConstraint N i`. -/
def sameSpeedQuadCoeff (N : ℕ) (i : Fin (N - 1)) :
    Fin (3 * N) → Fin (3 * N) → (Fin (3 * N) → ℝ) → ℝ := fun r s _ ↦
  if r = s then if r.val < 3 then 1 else if r.val / 3 = i.val + 1 then -1 else 0 else 0

theorem sameSpeedQuadCoeff_def (N : ℕ) (i : Fin (N - 1)) :
    sameSpeedQuadCoeff N i = fun r s _ ↦
      if r = s then if r.val < 3 then 1 else if r.val / 3 = i.val + 1 then -1 else 0 else 0 :=
  by rfl

@[simp] theorem sameSpeedQuadCoeff_apply (N : ℕ) (i : Fin (N - 1))
    (r s : Fin (3 * N)) (q : Fin (3 * N) → ℝ) :
    sameSpeedQuadCoeff N i r s q =
      if r = s then if r.val < 3 then 1 else if r.val / 3 = i.val + 1 then -1 else 0 else 0 :=
  by rfl

/-- `sameSpeedConstraint N i` is an instance of `Dynamics.quadraticVelConstraint`. -/
theorem sameSpeedConstraint_eq_quadraticVelConstraint (N : ℕ) (i : Fin (N - 1)) :
    sameSpeedConstraint N i = quadraticVelConstraint (sameSpeedQuadCoeff N i) := by
  have hi := i.isLt; ext q v t; rw [sameSpeedConstraint_apply, quadraticVelConstraint_apply]
  let c : Fin N → ℝ := fun j ↦ if j.val = 0 then 1 else if j.val = i.val + 1 then -1 else 0
  have hrew : (∑ r : Fin (3 * N), ∑ s : Fin (3 * N),
      sameSpeedQuadCoeff N i r s q * v r * v s) = ∑ r : Fin (3 * N), ∑ s : Fin (3 * N),
        (if r = s then c ⟨r.val / 3, by have := r.isLt; omega⟩ else 0) * v r * v s := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [sameSpeedQuadCoeff_apply, c]; have hr := r.isLt
    have h0 : r.val < 3 ↔ r.val / 3 = 0 := by omega
    by_cases hrs : r = s
    · subst hrs; by_cases hr0 : r.val < 3
      · simp [hr0, h0.mp hr0]
      · simp [hr0, mt h0.mpr hr0]
    · simp [hrs]
  rw [hrew, sum_diag_fin3']
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  have h01 : (⟨i.val + 1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ :=
    Fin.ext_iff.not.mpr (by dsimp; omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ _⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨i.val + 1, by omega⟩,
      c j * dotProduct ((particleVecEquiv N).symm v j) ((particleVecEquiv N).symm v j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj1 := (Finset.mem_erase.mp hj).1
      have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hne1 : j.val ≠ i.val + 1 := fun h ↦ hj1 (Fin.ext h); simp [c, hne0, hne1]
  have hc0 : c ⟨0, by omega⟩ = 1 := by simp [c]
  have hc1 : c ⟨i.val + 1, by omega⟩ = -1 := by simp [c]
  rw [hrest, add_zero, hc0, hc1]; ring

/-- Constant quadratic matrix coefficients for `parallelVelConstraint N ν`. -/
def parallelVelQuadCoeff (N : ℕ) (ν : Fin (2 * (N - 1))) :
    Fin (3 * N) → Fin (3 * N) → (Fin (3 * N) → ℝ) → ℝ := fun r s _ ↦
  if ν.val < N - 1 then if r.val = 0 ∧ s.val = 3 * (ν.val + 1) + 1 then 1
    else if r.val = 3 * (ν.val + 1) ∧ s.val = 1 then -1 else 0
  else if r.val = 0 ∧ s.val = 3 * (ν.val - (N - 1) + 1) + 2 then 1
  else if r.val = 3 * (ν.val - (N - 1) + 1) ∧ s.val = 2 then -1 else 0

theorem parallelVelQuadCoeff_def (N : ℕ) (ν : Fin (2 * (N - 1))) :
    parallelVelQuadCoeff N ν = fun r s _ ↦
      if ν.val < N - 1 then if r.val = 0 ∧ s.val = 3 * (ν.val + 1) + 1 then 1
        else if r.val = 3 * (ν.val + 1) ∧ s.val = 1 then -1 else 0
      else if r.val = 0 ∧ s.val = 3 * (ν.val - (N - 1) + 1) + 2 then 1
      else if r.val = 3 * (ν.val - (N - 1) + 1) ∧ s.val = 2 then -1 else 0 := by rfl

@[simp] theorem parallelVelQuadCoeff_apply (N : ℕ) (ν : Fin (2 * (N - 1)))
    (r s : Fin (3 * N)) (q : Fin (3 * N) → ℝ) :
    parallelVelQuadCoeff N ν r s q =
      if ν.val < N - 1 then if r.val = 0 ∧ s.val = 3 * (ν.val + 1) + 1 then 1
        else if r.val = 3 * (ν.val + 1) ∧ s.val = 1 then -1 else 0
      else if r.val = 0 ∧ s.val = 3 * (ν.val - (N - 1) + 1) + 2 then 1
      else if r.val = 3 * (ν.val - (N - 1) + 1) ∧ s.val = 2 then -1 else 0 := by rfl

/-- `parallelVelConstraint N ν` is an instance of `Dynamics.quadraticVelConstraint`. -/
theorem parallelVelConstraint_eq_quadraticVelConstraint (N : ℕ) (ν : Fin (2 * (N - 1))) :
    parallelVelConstraint N ν = quadraticVelConstraint (parallelVelQuadCoeff N ν) := by
  have hνlt := ν.isLt; ext q v t; rw [quadraticVelConstraint_apply]
  by_cases hν : ν.val < N - 1
  · rw [parallelVelConstraint_apply_left hν]
    simp only [parallelVelQuadCoeff_apply, hν, ↓reduceIte, particleVecEquiv_symm_apply]
    exact (sum_two_entries ⟨0, by omega⟩ ⟨3 * (ν.val + 1) + 1, by omega⟩
      ⟨3 * (ν.val + 1), by omega⟩ ⟨1, by omega⟩ (Fin.ext_iff.not.mpr (by dsimp; omega)) v).symm
  · rw [parallelVelConstraint_apply_right (by omega)]
    simp only [parallelVelQuadCoeff_apply, hν, ↓reduceIte, particleVecEquiv_symm_apply]
    exact (sum_two_entries ⟨0, by omega⟩ ⟨3 * (ν.val - (N - 1) + 1) + 2, by omega⟩
      ⟨3 * (ν.val - (N - 1) + 1), by omega⟩ ⟨2, by omega⟩
      (Fin.ext_iff.not.mpr (by dsimp; omega)) v).symm

/-- Constant quadratic matrix coefficients for `perpVelConstraint N i`. -/
def perpVelQuadCoeff (N : ℕ) (i : Fin (N - 1)) :
    Fin (3 * N) → Fin (3 * N) → (Fin (3 * N) → ℝ) → ℝ := fun r s _ ↦
  if r.val / 3 = i.val ∧ s.val / 3 = i.val + 1 ∧ r.val % 3 = s.val % 3 then 1 else 0

theorem perpVelQuadCoeff_def (N : ℕ) (i : Fin (N - 1)) :
    perpVelQuadCoeff N i = fun r s _ ↦
      if r.val / 3 = i.val ∧ s.val / 3 = i.val + 1 ∧ r.val % 3 = s.val % 3 then 1 else 0 :=
  by rfl

@[simp] theorem perpVelQuadCoeff_apply (N : ℕ) (i : Fin (N - 1)) (r s : Fin (3 * N))
    (q : Fin (3 * N) → ℝ) :
    perpVelQuadCoeff N i r s q =
      if r.val / 3 = i.val ∧ s.val / 3 = i.val + 1 ∧ r.val % 3 = s.val % 3 then 1 else 0 :=
  by rfl

/-- `perpVelConstraint N i` is an instance of `Dynamics.quadraticVelConstraint`. -/
theorem perpVelConstraint_eq_quadraticVelConstraint (N : ℕ) (i : Fin (N - 1)) :
    perpVelConstraint N i = quadraticVelConstraint (perpVelQuadCoeff N i) := by
  have hi := i.isLt; ext q v t
  rw [perpVelConstraint_apply, quadraticVelConstraint_apply, sum_fin_three_mul']
  simp_rw [sum_fin_three_mul' (fun s ↦ _)]; rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
  · have step : ∀ c₁ : Fin 3, (∑ j₂ : Fin N, ∑ c₂ : Fin 3,
        perpVelQuadCoeff N i ⟨3 * i.val + c₁.val, by have := c₁.isLt; omega⟩
          ⟨3 * j₂.val + c₂.val, by have := j₂.isLt; have := c₂.isLt; omega⟩ q *
          v ⟨3 * i.val + c₁.val, by have := c₁.isLt; omega⟩ *
          v ⟨3 * j₂.val + c₂.val, by have := j₂.isLt; have := c₂.isLt; omega⟩) =
        v ⟨3 * i.val + c₁.val, by have := c₁.isLt; omega⟩ *
          v ⟨3 * (i.val + 1) + c₁.val, by have := c₁.isLt; omega⟩ := fun c₁ ↦ by
      rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · rw [Finset.sum_eq_single c₁]
        · have hc₁ := c₁.isLt
          have hq : perpVelQuadCoeff N i ⟨3 * i.val + c₁.val, by omega⟩
              ⟨3 * (i.val + 1) + c₁.val, by omega⟩ q = 1 := by
            simp [perpVelQuadCoeff_apply]; omega
          rw [hq, one_mul]
        · intro c₂ _ hc₂; have hc₁ := c₁.isLt; have hc₂lt := c₂.isLt
          have hm : c₁.val % 3 ≠ c₂.val % 3 := by have := Fin.ext_iff.not.mp hc₂; omega
          simp [perpVelQuadCoeff_apply, hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j₂ _ hj₂; refine Finset.sum_eq_zero fun c₂ _ ↦ ?_; have hc₂ := c₂.isLt
        have hd : (3 * j₂.val + c₂.val) / 3 ≠ i.val + 1 := by
          have := Fin.ext_iff.not.mp hj₂; dsimp at this; omega
        simp [perpVelQuadCoeff_apply, hd]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [step]; simp only [dotProduct, Fin.sum_univ_three, particleVecEquiv_symm_apply]
  · intro j₁ _ hj₁
    refine Finset.sum_eq_zero fun c₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦
      Finset.sum_eq_zero fun c₂ _ ↦ ?_
    have hc₁ := c₁.isLt; have hd : (3 * j₁.val + c₁.val) / 3 ≠ i.val := by
      have := Fin.ext_iff.not.mp hj₁; dsimp at this; omega
    simp [perpVelQuadCoeff_apply, hd]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Position-dependent quadratic matrix coefficients for `nonolPendConstraint a b`. -/
def nonolPendQuadCoeff (a b : ℝ) : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ := fun i j q ↦
  if i = 0 ∧ j = 2 then b * (q 2 - q 0) else if i = 0 ∧ j = 3 then a * q 0 + b * q 3
  else if i = 1 ∧ j = 2 then -(a * q 2 + b * q 1)
  else if i = 1 ∧ j = 3 then a * (q 1 - q 3) else 0

theorem nonolPendQuadCoeff_def (a b : ℝ) :
    nonolPendQuadCoeff a b = fun i j q ↦
      if i = 0 ∧ j = 2 then b * (q 2 - q 0) else if i = 0 ∧ j = 3 then a * q 0 + b * q 3
      else if i = 1 ∧ j = 2 then -(a * q 2 + b * q 1)
      else if i = 1 ∧ j = 3 then a * (q 1 - q 3) else 0 := by rfl

@[simp] theorem nonolPendQuadCoeff_apply (a b : ℝ) (i j : Fin 4) (q : Fin 4 → ℝ) :
    nonolPendQuadCoeff a b i j q = if i = 0 ∧ j = 2 then b * (q 2 - q 0)
      else if i = 0 ∧ j = 3 then a * q 0 + b * q 3
      else if i = 1 ∧ j = 2 then -(a * q 2 + b * q 1)
      else if i = 1 ∧ j = 3 then a * (q 1 - q 3) else 0 := by rfl

/-- `nonolPendConstraint a b` is an instance of `Dynamics.quadraticVelConstraint`. -/
theorem nonolPendConstraint_eq_quadraticVelConstraint (a b : ℝ) :
    nonolPendConstraint a b = quadraticVelConstraint (nonolPendQuadCoeff a b) := by
  ext q v t; rw [nonolPendConstraint_apply, quadraticVelConstraint_apply]
  simp only [Fin.sum_univ_four, nonolPendQuadCoeff_apply]; norm_num; ring

/-- Constancy in `q` of `sameSpeedQuadCoeff`, `parallelVelQuadCoeff`, and `perpVelQuadCoeff`. -/
theorem quadCoeffs_const_in_pos (N : ℕ) (q₁ q₂ : Fin (3 * N) → ℝ) :
    (∀ i r s, sameSpeedQuadCoeff N i r s q₁ = sameSpeedQuadCoeff N i r s q₂) ∧
      (∀ ν r s, parallelVelQuadCoeff N ν r s q₁ = parallelVelQuadCoeff N ν r s q₂) ∧
      (∀ i r s, perpVelQuadCoeff N i r s q₁ = perpVelQuadCoeff N i r s q₂) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Each of the equal-speed, parallel-velocity, perpendicular-chain, and nonholonomic pendulum
constraints is positively homogeneous of degree `2` in velocity via
`Dynamics.isPositiveHomogeneousVel_two_quadraticVelConstraint`. -/
theorem examples_isPositiveHomogeneousVel_two (N : ℕ) (a b : ℝ) :
    (∀ i, IsPositiveHomogeneousVel 2 (sameSpeedConstraint N i)) ∧
      (∀ ν, IsPositiveHomogeneousVel 2 (parallelVelConstraint N ν)) ∧
      (∀ i, IsPositiveHomogeneousVel 2 (perpVelConstraint N i)) ∧
      IsPositiveHomogeneousVel 2 (nonolPendConstraint a b) :=
  ⟨fun i ↦ sameSpeedConstraint_eq_quadraticVelConstraint N i ▸
      isPositiveHomogeneousVel_two_quadraticVelConstraint _,
   fun ν ↦ parallelVelConstraint_eq_quadraticVelConstraint N ν ▸
      isPositiveHomogeneousVel_two_quadraticVelConstraint _,
   fun i ↦ perpVelConstraint_eq_quadraticVelConstraint N i ▸
      isPositiveHomogeneousVel_two_quadraticVelConstraint _,
   nonolPendConstraint_eq_quadraticVelConstraint a b ▸
      isPositiveHomogeneousVel_two_quadraticVelConstraint _⟩

end QuadraticClass

end Papers.arxiv_2305_17136

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08574.PbwOrdering

import Mathlib.Tactic

/-!
# Fundamental Representation and Linear Independence of Cartan–Weyl Root Vectors

This module constructs the fundamental vector representation `fundRep` (and `fundRepEnd`) of
`U_q(gl_{M|N})` on `ℂ_{M|N}` at any generic parameter `q = exp ħ`, shows that
`ρ(E_{ij}) = \mathbb{E}_{ij}` and `ρ(F_{ij}) = \mathbb{E}_{ji}` for all `i < j`, establishes
nontriviality of `U_q(gl_{M|N})` for `1 ≤ M + N`, and proves `ℂ`-linear independence of the
Cartan–Weyl root vectors `{E_{ij}, F_{ij} | i < j}` (`arXiv.tex` line 261).

## Main declarations

- `fundE`, `fundF`, `fundK`: matrix images of the generators `E_i, F_i, q^X` in `M_{M+N}(ℂ)`.
- `fundRep`, `fundRepEnd`, `fundRep_rootE`, `fundRep_rootF`: fundamental representation
  `ρ : U_q(gl_{M|N}) →ₐ[ℂ] M_{M+N}(ℂ)` and its action on `E_{ij}, F_{ij}`.
- `nontrivial_uqGlMN`, `rootE_ne_zero`, `rootF_ne_zero`, `linearIndependent_rootE_rootF`:
  nontriviality of `U_q(gl_{M|N})` and `ℂ`-linear independence of `{E_{ij}, F_{ij}}`.

## Source correspondence

- `arXiv.tex`, Section 2 (lines 102–113) and Section 4 (line 261).

## Formalization Notes

- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Fundamental representation `ρ` on `ℂ_{M|N}` -/

/-- Fundamental raising matrix `fundE M N i = \mathbb{E}_{i, i+1}`. -/
def fundE (M N : ℕ) (i : Fin (M + N - 1)) :
    Matrix (Fin (M + N)) (Fin (M + N)) ℂ :=
  matUnit M N ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Fundamental lowering matrix `fundF M N i = \mathbb{E}_{i+1, i}`. -/
def fundF (M N : ℕ) (i : Fin (M + N - 1)) :
    Matrix (Fin (M + N)) (Fin (M + N)) ℂ :=
  matUnit M N ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩

/-- Fundamental Cartan diagonal matrix `fundK ħ M N X = diag(r ↦ q^{X_{rr}})`. -/
noncomputable def fundK (ħ : ℂ) (M N : ℕ) (X : Cartan M N) :
    Matrix (Fin (M + N)) (Fin (M + N)) ℂ :=
  Matrix.diagonal fun r : Fin (M + N) ↦
    qPow ħ ((X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) r r)

theorem fundE_def (M N : ℕ) (i : Fin (M + N - 1)) :
    fundE M N i = matUnit M N ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := rfl

theorem fundF_def (M N : ℕ) (i : Fin (M + N - 1)) :
    fundF M N i = matUnit M N ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ := rfl

theorem fundK_def (ħ : ℂ) (M N : ℕ) (X : Cartan M N) :
    fundK ħ M N X = Matrix.diagonal fun r : Fin (M + N) ↦
      qPow ħ ((X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) r r) := rfl

theorem fundE_mem_glMNGrading (M N : ℕ) (i : Fin (M + N - 1)) :
    fundE M N i ∈ glMNGrading M N (rootParity M N (simpleLatticeRoot i)) := by
  rw [← latticePosRoot_succ i,
    rootParity_latticePosRoot_all M N (by simp [Fin.lt_def])]
  exact matUnit_mem_glMNGrading M N ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem fundF_mem_glMNGrading (M N : ℕ) (i : Fin (M + N - 1)) :
    fundF M N i ∈ glMNGrading M N (rootParity M N (simpleLatticeRoot i)) := by
  rw [← latticePosRoot_succ i,
    rootParity_latticePosRoot_all M N (by simp [Fin.lt_def]),
    add_comm (parityIdx M ⟨i.val, _⟩)]
  exact matUnit_mem_glMNGrading M N ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩

theorem fundK_mem_glMNGrading (ħ : ℂ) (M N : ℕ) (X : Cartan M N) :
    fundK ħ M N X ∈ glMNGrading M N 0 := by
  rw [mem_glMNGrading_iff]
  intro a b hab
  have hne : a ≠ b := by
    rintro rfl
    exact hab (parityIdx_add_self M a)
  simp [fundK, hne]

theorem fundE_mul (M N : ℕ) (i j : Fin (M + N - 1)) :
    fundE M N i * fundE M N j =
      if i.val + 1 = j.val then matUnit M N ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ else 0 := by
  rw [fundE, fundE, matUnit_mul]
  simp only [Fin.ext_iff]

theorem fundF_mul (M N : ℕ) (i j : Fin (M + N - 1)) :
    fundF M N i * fundF M N j =
      if j.val + 1 = i.val then matUnit M N ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ else 0 := by
  rw [fundF, fundF, matUnit_mul]
  simp only [Fin.ext_iff, eq_comm]

theorem fundE_mul_self (M N : ℕ) (i : Fin (M + N - 1)) :
    fundE M N i * fundE M N i = 0 := by
  rw [fundE_mul]; simp

theorem fundF_mul_self (M N : ℕ) (i : Fin (M + N - 1)) :
    fundF M N i * fundF M N i = 0 := by
  rw [fundF_mul]; simp

theorem fundE_mul_fundF (M N : ℕ) (i j : Fin (M + N - 1)) :
    fundE M N i * fundF M N j =
      if i = j then matUnit M N ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ else 0 := by
  rw [fundE, fundF, matUnit_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (⟨i.val + 1, by omega⟩ : Fin (M + N)) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; apply hij; ext; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [hij, hne]

theorem fundF_mul_fundE (M N : ℕ) (i j : Fin (M + N - 1)) :
    fundF M N j * fundE M N i =
      if i = j then matUnit M N ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ else 0 := by
  rw [fundF, fundE, matUnit_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (⟨j.val, by omega⟩ : Fin (M + N)) ≠ ⟨i.val, by omega⟩ := by
      intro h; apply hij; ext; exact (congrArg Fin.val h).symm
    simp [hij, hne]

theorem fundK_zero (ħ : ℂ) (M N : ℕ) : fundK ħ M N 0 = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [fundK]
  · simp [fundK, hab]

theorem fundK_add (ħ : ℂ) {M N : ℕ} (X₁ X₂ : Cartan M N) :
    fundK ħ M N X₁ * fundK ħ M N X₂ = fundK ħ M N (X₁ + X₂) := by
  rw [fundK, fundK, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun r ↦ ?_)
  simp [qPow_add]

theorem fundK_mul_comm (ħ : ℂ) {M N : ℕ} (X Y : Cartan M N) :
    fundK ħ M N X * fundK ħ M N Y = fundK ħ M N Y * fundK ħ M N X := by
  rw [fundK_add, fundK_add, add_comm X Y]

private lemma coe_cartan_neg {M N : ℕ} (X : Cartan M N) :
    ((-X : Cartan M N) : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) =
      -(X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) := rfl

theorem fundK_conj_matUnit (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (a b : Fin (M + N)) :
    fundK ħ M N X * matUnit M N a b * fundK ħ M N (-X) =
      qPow ħ (rootVec M N a b X) • matUnit M N a b := by
  ext r s
  simp only [fundK, Matrix.diagonal_mul, Matrix.mul_diagonal, matUnit_apply, Matrix.smul_apply,
    smul_eq_mul, rootVec_apply, coe_cartan_neg, Matrix.neg_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  by_cases h : a = r ∧ b = s
  · rcases h with ⟨rfl, rfl⟩
    simp [qPow_sub]
  · simp [h]

theorem fundK_mul_matUnit (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (a b : Fin (M + N)) :
    fundK ħ M N X * matUnit M N a b =
      qPow ħ (rootVec M N a b X) • (matUnit M N a b * fundK ħ M N X) := by
  have hinv : fundK ħ M N (-X) * fundK ħ M N X = 1 := by
    rw [fundK_add, neg_add_cancel, fundK_zero]
  calc fundK ħ M N X * matUnit M N a b
      = (fundK ħ M N X * matUnit M N a b * fundK ħ M N (-X)) * fundK ħ M N X := by
        rw [mul_assoc, mul_assoc, hinv, mul_one]
    _ = qPow ħ (rootVec M N a b X) • (matUnit M N a b * fundK ħ M N X) := by
        rw [fundK_conj_matUnit, smul_mul_assoc]

theorem fundK_mul_fundE (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (i : Fin (M + N - 1)) :
    fundK ħ M N X * fundE M N i =
      qPow ħ (simpleRoot M N i X) • (fundE M N i * fundK ħ M N X) := by
  simpa [fundE, simpleRoot_def] using
    fundK_mul_matUnit ħ X ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem fundK_mul_fundF (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (i : Fin (M + N - 1)) :
    fundK ħ M N X * fundF M N i =
      qPow ħ (-simpleRoot M N i X) • (fundF M N i * fundK ħ M N X) := by
  have hroot : rootVec M N ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ X =
      -simpleRoot M N i X := by
    simp only [rootVec_apply, simpleRoot_apply]; ring
  simpa [fundF, hroot] using
    fundK_mul_matUnit ħ X ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩

private lemma cartanCoroot_diag (M N : ℕ) (i : Fin (M + N - 1)) (a : Fin (M + N)) :
    (cartanCoroot M N i : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) a a =
      (if a.val = i.val then
        (dIdx M (⟨i.val, by have := i.isLt; omega⟩ : Fin (M + N)) : ℂ) else 0) -
        if a.val = i.val + 1 then
          (dIdx M (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (M + N)) : ℂ) else 0 := by
  simp only [cartanCoroot_def, AddSubgroupClass.coe_sub, SetLike.val_smul, Matrix.sub_apply,
    Matrix.smul_apply, coe_cartanUnit, matUnit_apply, smul_eq_mul, and_self, Fin.ext_iff,
    mul_ite, mul_one, mul_zero]
  have h0 : (i.val = a.val) ↔ (a.val = i.val) := eq_comm
  have h1 : (i.val + 1 = a.val) ↔ (a.val = i.val + 1) := eq_comm
  simp only [h0, h1]

private lemma dIdx_eq_succ_of_ne_M' {M N : ℕ} (i : Fin (M + N - 1)) (hiM : i.val + 1 ≠ M) :
    dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) =
      dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
  by_cases h : i.val < M
  · rw [dIdx_of_lt (by dsimp; omega), dIdx_of_lt h]
  · rw [dIdx_of_le (by dsimp; omega), dIdx_of_le (Nat.not_lt.mp h)]

theorem fund_ef_comm {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i j : Fin (M + N - 1)) :
    qSupercommAt ħ M N (simpleLatticeRoot i) (-simpleLatticeRoot j) (fundE M N i) (fundF M N j) =
      if i = j then
        (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) -
          (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹)⁻¹ •
          (fundK ħ M N (cartanCoroot M N i) - fundK ħ M N (-cartanCoroot M N i))
      else 0 := by
  rw [qSupercommAt_def, qSupercommCoeff_pos_neg ħ (zero_rootLt_simple i) (neg_simple_rootLt_zero j),
    rootParity_neg, fundE_mul_fundF, fundF_mul_fundE]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let i0 : Fin (M + N) := ⟨i.val, by omega⟩
    let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
    have hden : qParam ħ M i0 - (qParam ħ M i0)⁻¹ ≠ 0 := qParam_sub_inv_ne_zero hq M i0
    have hkos : ((Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot i))
          (rootParity M N (simpleLatticeRoot i)) : ℤ) : ℂ) =
        ((dIdx M i0 * dIdx M i1 : ℤ) : ℂ) := by
      rw [rootParity_simple]
      by_cases hiM : i.val + 1 = M
      · have h0 : dIdx M i0 = 1 := dIdx_of_lt (by dsimp [i0]; omega)
        have h1 : dIdx M i1 = -1 := dIdx_of_le (by dsimp [i1]; omega)
        simp [hiM, h0, h1]
      · have h1 : dIdx M i1 = dIdx M i0 := dIdx_eq_succ_of_ne_M' i hiM
        rw [h1, dIdx_mul_self]
        simp [hiM]
    rw [hkos]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply, fundK,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      have hcor := cartanCoroot_diag M N i a
      have hneg : ((-cartanCoroot M N i : Cartan M N) : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) a a =
          -((cartanCoroot M N i : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) a a) := rfl
      have heq0 : ((⟨i.val, by omega⟩ : Fin (M + N)) = a) ↔ a.val = i.val := by
        simp [Fin.ext_iff, eq_comm]
      have heq1 : ((⟨i.val + 1, by omega⟩ : Fin (M + N)) = a) ↔ a.val = i.val + 1 := by
        simp [Fin.ext_iff, eq_comm]
      simp only [↓reduceIte, and_self, heq0, heq1]
      rw [hneg, hcor]
      by_cases ha0 : a.val = i.val
      · have ha1 : a.val ≠ i.val + 1 := by omega
        simp only [eq_true ha0, eq_false ha1, ↓reduceIte, mul_zero, sub_zero, qPow_neg]
        change (1 : ℂ) = (qParam ħ M i0 - (qParam ħ M i0)⁻¹)⁻¹ *
          (qPow ħ (dIdx M i0 : ℂ) - (qPow ħ (dIdx M i0 : ℂ))⁻¹)
        rw [← qParam_def, inv_mul_cancel₀ hden]
      · by_cases ha1 : a.val = i.val + 1
        · simp only [eq_false ha0, eq_true ha1, ↓reduceIte, zero_sub, mul_one, qPow_neg]
          by_cases hiM : i.val + 1 = M
          · have h0 : dIdx M i0 = 1 := dIdx_of_lt (by dsimp [i0]; omega)
            have h1 : dIdx M i1 = -1 := dIdx_of_le (by dsimp [i1]; omega)
            rw [show dIdx M ⟨i.val, by omega⟩ = dIdx M i0 from rfl,
              show dIdx M ⟨i.val + 1, by omega⟩ = dIdx M i1 from rfl, h0, h1]
            simp only [Int.cast_one, Int.cast_neg, mul_neg, mul_one, neg_neg, qPow_neg, inv_inv]
            have hq0 : qParam ħ M i0 = qPow ħ (1 : ℂ) := by
              simpa [h0] using qParam_def ħ M i0
            rw [← hq0, inv_mul_cancel₀ hden]
          · have h1 : dIdx M i1 = dIdx M i0 := dIdx_eq_succ_of_ne_M' i hiM
            rw [show dIdx M ⟨i.val, by omega⟩ = dIdx M i0 from rfl,
              show dIdx M ⟨i.val + 1, by omega⟩ = dIdx M i1 from rfl, h1, dIdx_mul_self,
              Int.cast_one, inv_inv, ← qParam_def,
              ← neg_sub (qParam ħ M i0) (qParam ħ M i0)⁻¹, mul_neg, inv_mul_cancel₀ hden]
        · simp only [eq_false ha0, eq_false ha1, ↓reduceIte, neg_zero, qPow_zero,
            sub_self, mul_zero]
    · have hne0 : ¬ ((⟨i.val, by omega⟩ : Fin (M + N)) = a ∧
          (⟨i.val, by omega⟩ : Fin (M + N)) = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
      have hne1 : ¬ ((⟨i.val + 1, by omega⟩ : Fin (M + N)) = a ∧
          (⟨i.val + 1, by omega⟩ : Fin (M + N)) = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
      simp [hab, hne0, hne1]
  · simp [hij]

/-- The fundamental representation generators satisfy all defining relations `UqRel` of
`U_q(gl_{M|N})` at any generic parameter `q = exp ħ`. -/
theorem fund_rel {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) (a b : FreeAlgebra ℂ (UqGen M N)) (hab : UqRel ħ M N a b) :
    FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
      | .e i => fundE M N i | .f i => fundF M N i | .k X => fundK ħ M N X) a =
    FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
      | .e i => fundE M N i | .f i => fundF M N i | .k X => fundK ħ M N X) b := by
  set φ := FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
    | .e i => fundE M N i | .f i => fundF M N i | .k X => fundK ħ M N X)
  cases hab with
  | cartan_zero => simp [φ, fundK_zero]
  | cartan_add X₁ X₂ => simp [φ, fundK_add]
  | cartan_e X i =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, AlgHom.map_smul_of_tower]
    simpa [fundE, simpleRoot_def] using
      fundK_conj_matUnit ħ X ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  | cartan_f X i =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, AlgHom.map_smul_of_tower]
    have hr : rootVec M N ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ X = -simpleRoot M N i X := by
      simp only [rootVec_apply, simpleRoot_apply]; ring
    simpa [fundF, hr] using fundK_conj_matUnit ħ X ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
  | ef_comm i j =>
    simp only [φ, map_qSupercommAt, FreeAlgebra.lift_ι_apply]
    convert fund_ef_comm hq i j using 1
    split_ifs <;> simp
  | serre_orth_e i j h =>
    simp only [φ, map_qSupercommAt, FreeAlgebra.lift_ι_apply, map_zero]
    rw [qSupercommAt_def, fundE_mul, fundE_mul]
    rcases (rootBilin_simple_eq_zero_iff M N i j).mp h with ⟨rfl, _⟩ | ⟨_, h1, h2⟩
    · simp
    · simp [h1, h2]
  | serre_orth_f i j h =>
    simp only [φ, map_qSupercommAt, FreeAlgebra.lift_ι_apply, map_zero]
    rw [qSupercommAt_def, fundF_mul, fundF_mul]
    rcases (rootBilin_simple_eq_zero_iff M N i j).mp h with ⟨rfl, _⟩ | ⟨_, h1, h2⟩
    · simp
    · simp [h1, h2]
  | serre_cubic_e_left i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_e_left_iff hq hi h]
    have hm1 : fundE M N i * fundE M N ⟨i.val - 1, by omega⟩ = 0 := by
      rw [fundE_mul]
      split_ifs with h'
      · dsimp only at h'; omega
      · rfl
    rw [fundE_mul_self, mul_zero, zero_mul, add_zero, hm1, zero_mul, smul_zero, sub_zero]
  | serre_cubic_f_left i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_f_left_iff hq hi h]
    have hm1 : fundF M N ⟨i.val - 1, by omega⟩ * fundF M N i = 0 := by
      rw [fundF_mul]
      split_ifs with h'
      · dsimp only at h'; omega
      · rfl
    rw [fundF_mul_self, zero_mul, mul_zero, add_zero, mul_assoc (fundF M N i), hm1, mul_zero,
      smul_zero, sub_zero]
  | serre_cubic_e_right i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_e_right_iff hq hi h]
    have hp1 : fundE M N ⟨i.val + 1, hi⟩ * fundE M N i = 0 := by
      rw [fundE_mul]
      split_ifs with h'
      · dsimp only at h'; omega
      · rfl
    rw [fundE_mul_self, zero_mul, mul_zero, add_zero, mul_assoc (fundE M N i), hp1, mul_zero,
      smul_zero, sub_zero]
  | serre_cubic_f_right i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_f_right_iff hq hi h]
    have hp1 : fundF M N i * fundF M N ⟨i.val + 1, hi⟩ = 0 := by
      rw [fundF_mul]
      split_ifs with h'
      · dsimp only at h'; omega
      · rfl
    rw [fundF_mul_self, mul_zero, zero_mul, add_zero, hp1, zero_mul, smul_zero, sub_zero]
  | serre_quartic_e hM hN =>
    simp only [φ, map_zero, qSupercommAt_def, map_sub, map_mul, AlgHom.map_smul_of_tower,
      FreeAlgebra.lift_ι_apply]
    have h01 : fundE M N ⟨M - 2, by omega⟩ * fundE M N ⟨M - 1, by omega⟩ =
        matUnit M N ⟨M - 2, by omega⟩ ⟨M, by omega⟩ := by
      rw [fundE_mul]
      have hcond : (⟨M - 2, by omega⟩ : Fin (M + N - 1)).val + 1 =
          (⟨M - 1, by omega⟩ : Fin (M + N - 1)).val := by dsimp; omega
      simp only [hcond, ↓reduceIte]
      congr 1; ext; dsimp; omega
    have h10 : fundE M N ⟨M - 1, by omega⟩ * fundE M N ⟨M - 2, by omega⟩ = 0 := by
      rw [fundE_mul]
      split_ifs with h'
      · dsimp only at h'; omega
      · rfl
    have h02 : matUnit M N ⟨M - 2, by omega⟩ ⟨M, by omega⟩ * fundE M N ⟨M, by omega⟩ =
        matUnit M N ⟨M - 2, by omega⟩ ⟨M + 1, by omega⟩ := by
      rw [fundE, matUnit_mul]
      simp only [↓reduceIte]
    have h20 : fundE M N ⟨M, by omega⟩ * matUnit M N ⟨M - 2, by omega⟩ ⟨M, by omega⟩ = 0 := by
      rw [fundE, matUnit_mul]
      split_ifs with h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    have h31 : matUnit M N ⟨M - 2, by omega⟩ ⟨M + 1, by omega⟩ *
        fundE M N ⟨M - 1, by omega⟩ = 0 := by
      rw [fundE, matUnit_mul]
      split_ifs with h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    have h13 : fundE M N ⟨M - 1, by omega⟩ *
        matUnit M N ⟨M - 2, by omega⟩ ⟨M + 1, by omega⟩ = 0 := by
      rw [fundE, matUnit_mul]
      split_ifs with h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    rw [h01, h10, smul_zero, sub_zero, h02, h20, smul_zero, sub_zero, h31, h13, smul_zero, sub_zero]
  | serre_quartic_f hM hN =>
    simp only [φ, map_zero, qSupercommAt_def, map_sub, map_mul, AlgHom.map_smul_of_tower,
      FreeAlgebra.lift_ι_apply]
    have h10 : fundF M N ⟨M - 1, by omega⟩ * fundF M N ⟨M - 2, by omega⟩ =
        matUnit M N ⟨M, by omega⟩ ⟨M - 2, by omega⟩ := by
      rw [fundF_mul]
      have hcond : (⟨M - 2, by omega⟩ : Fin (M + N - 1)).val + 1 =
          (⟨M - 1, by omega⟩ : Fin (M + N - 1)).val := by dsimp; omega
      simp only [hcond, ↓reduceIte]
      congr 1; ext; dsimp; omega
    have h01 : fundF M N ⟨M - 2, by omega⟩ * fundF M N ⟨M - 1, by omega⟩ = 0 := by
      rw [fundF_mul]
      split_ifs with h'
      · dsimp only at h'; omega
      · rfl
    have h20 : fundF M N ⟨M, by omega⟩ * matUnit M N ⟨M, by omega⟩ ⟨M - 2, by omega⟩ =
        matUnit M N ⟨M + 1, by omega⟩ ⟨M - 2, by omega⟩ := by
      rw [fundF, matUnit_mul]
      simp only [↓reduceIte]
    have h02 : matUnit M N ⟨M, by omega⟩ ⟨M - 2, by omega⟩ * fundF M N ⟨M, by omega⟩ = 0 := by
      rw [fundF, matUnit_mul]
      split_ifs with h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    have h13 : fundF M N ⟨M - 1, by omega⟩ *
        matUnit M N ⟨M + 1, by omega⟩ ⟨M - 2, by omega⟩ = 0 := by
      rw [fundF, matUnit_mul]
      split_ifs with h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    have h31 : matUnit M N ⟨M + 1, by omega⟩ ⟨M - 2, by omega⟩ *
        fundF M N ⟨M - 1, by omega⟩ = 0 := by
      rw [fundF, matUnit_mul]
      split_ifs with h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    rw [h10, h01, smul_zero, sub_zero, h20, h02, smul_zero, sub_zero, h13, h31, smul_zero, sub_zero]

/-- The fundamental representation `ρ : U_q(gl_{M|N}) →ₐ[ℂ] M_{M+N}(ℂ)` at a generic parameter
`q = exp ħ`. -/
noncomputable def fundRep {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) : UqGlMN ħ M N →ₐ[ℂ] Matrix (Fin (M + N)) (Fin (M + N)) ℂ :=
  lift ħ (fundE M N) (fundF M N) (fundK ħ M N) (fund_rel hq M N)

/-- The fundamental representation realized as `ℂ`-linear endomorphisms on `ℂ_{M|N}`. -/
noncomputable def fundRepEnd {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) : UqGlMN ħ M N →ₐ[ℂ] Module.End ℂ (Fin (M + N) → ℂ) :=
  (Matrix.toLinAlgEquiv' :
    Matrix (Fin (M + N)) (Fin (M + N)) ℂ ≃ₐ[ℂ] _).toAlgHom.comp (fundRep hq M N)

@[simp] theorem fundRep_eGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i : Fin (M + N - 1)) :
    fundRep hq M N (eGen ħ i) = fundE M N i :=
  lift_eGen ħ (fundE M N) (fundF M N) (fundK ħ M N) (fund_rel hq M N) i

@[simp] theorem fundRep_fGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i : Fin (M + N - 1)) :
    fundRep hq M N (fGen ħ i) = fundF M N i :=
  lift_fGen ħ (fundE M N) (fundF M N) (fundK ħ M N) (fund_rel hq M N) i

@[simp] theorem fundRep_kGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (X : Cartan M N) :
    fundRep hq M N (kGen ħ X) = fundK ħ M N X :=
  lift_kGen ħ (fundE M N) (fundF M N) (fundK ħ M N) (fund_rel hq M N) X

/-- Image of raising root vector `E_{ij}` under `fundRep`: `ρ(E_{ij}) = \mathbb{E}_{ij}`. -/
theorem fundRep_rootE {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    fundRep hq M N (rootE ħ i j) = matUnit M N i j := by
  refine fin_pair_right_rec (motive := fun a b ↦ fundRep hq M N (rootE ħ a b) = matUnit M N a b)
    (fun k ↦ ?_) (fun a b hab hb ih ↦ ?_) hij
  · rw [rootE_succ ħ k, fundRep_eGen, fundE]
  · rw [rootE_step_explicit ħ hab hb, map_sub, map_mul, AlgHom.map_smul_of_tower, map_mul, ih,
      fundRep_eGen, fundE, matUnit_mul, matUnit_mul]
    have h1 : (⟨b.val, by omega⟩ : Fin (M + N)) = b := Fin.ext rfl
    have h2 : (⟨b.val + 1, by omega⟩ : Fin (M + N)) ≠ a := fun h ↦ by
      have ha : a.val < b.val := hab
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    simp only [h1, h2, ↓reduceIte, smul_zero, sub_zero]

/-- Image of lowering root vector `F_{ij}` under `fundRep`: `ρ(F_{ij}) = \mathbb{E}_{ji}`. -/
theorem fundRep_rootF {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    fundRep hq M N (rootF ħ i j) = matUnit M N j i := by
  refine fin_pair_right_rec (motive := fun a b ↦ fundRep hq M N (rootF ħ a b) = matUnit M N b a)
    (fun k ↦ ?_) (fun a b hab hb ih ↦ ?_) hij
  · rw [rootF_succ ħ k, fundRep_fGen, fundF]
  · rw [rootF_step_explicit ħ hab hb, map_sub, map_mul, AlgHom.map_smul_of_tower, map_mul, ih,
      fundRep_fGen, fundF, matUnit_mul, matUnit_mul]
    have h1 : (⟨b.val, by omega⟩ : Fin (M + N)) = b := Fin.ext rfl
    have h2 : a ≠ ⟨b.val + 1, by omega⟩ := fun h ↦ by
      have ha : a.val < b.val := hab
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    simp only [h1, h2, ↓reduceIte, smul_zero, sub_zero]

/-! ### Nontriviality and linear independence of Cartan–Weyl root vectors -/

/-- `U_q(gl_{M|N})` is nontrivial whenever `1 ≤ M + N` and `q = exp ħ` is generic. -/
theorem nontrivial_uqGlMN {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (hMN : 1 ≤ M + N) : Nontrivial (UqGlMN ħ M N) := by
  refine nontrivial_of_ne (1 : UqGlMN ħ M N) 0 fun h10 ↦ ?_
  have h := congrArg (fun x ↦ fundRep hq M N x ⟨0, hMN⟩ ⟨0, hMN⟩) h10
  simp at h

/-- Every raising Cartan–Weyl root vector `E_{ij}` (`i < j`) is nonzero. -/
theorem rootE_ne_zero {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) : rootE ħ i j ≠ 0 := by
  intro h
  have h0 := congrArg (fun x ↦ fundRep hq M N x i j) h
  rw [fundRep_rootE hq hij, map_zero] at h0
  simp at h0

/-- Every lowering Cartan–Weyl root vector `F_{ij}` (`i < j`) is nonzero. -/
theorem rootF_ne_zero {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) : rootF ħ i j ≠ 0 := by
  intro h
  have h0 := congrArg (fun x ↦ fundRep hq M N x j i) h
  rw [fundRep_rootF hq hij, map_zero] at h0
  simp at h0

/-- Linear independence of the Cartan–Weyl root vectors `{E_{ij}, F_{ij} | i < j}` over `ℂ`
(`arXiv.tex` line 261). -/
theorem linearIndependent_rootE_rootF {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) (M N : ℕ) :
    LinearIndependent ℂ (fun x : PosRootIdx M N ⊕ PosRootIdx M N ↦
      match x with
      | .inl p => rootE ħ p.fst p.snd
      | .inr p => rootF ħ p.fst p.snd) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc x₀ hx₀
  let idx : PosRootIdx M N ⊕ PosRootIdx M N → Fin (M + N) × Fin (M + N)
    | .inl p => (p.fst, p.snd)
    | .inr p => (p.snd, p.fst)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    cases a with
    | inl p =>
      cases b with
      | inl q =>
        congr 1
        exact PosRootIdx.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
      | inr q =>
        exfalso
        have hp : p.fst < p.snd := p.lt
        have hq : q.fst < q.snd := q.lt
        have h1 : p.fst = q.snd := congrArg Prod.fst hab
        have h2 : p.snd = q.fst := congrArg Prod.snd hab
        exact absurd (h1 ▸ h2 ▸ hp) (lt_asymm hq)
    | inr p =>
      cases b with
      | inl q =>
        exfalso
        have hp : p.fst < p.snd := p.lt
        have hq : q.fst < q.snd := q.lt
        have h1 : p.snd = q.fst := congrArg Prod.fst hab
        have h2 : p.fst = q.snd := congrArg Prod.snd hab
        exact absurd (h1 ▸ h2 ▸ hq) (lt_asymm hp)
      | inr q =>
        congr 1
        exact PosRootIdx.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  have hmap : fundRep hq M N (∑ x ∈ s, c x • match x with
      | .inl p => rootE ħ p.fst p.snd | .inr p => rootF ħ p.fst p.snd) = 0 := by
    rw [hc, map_zero]
  rw [map_sum] at hmap
  have hentry := congrArg (fun A : Matrix (Fin (M + N)) (Fin (M + N)) ℂ ↦
    A (idx x₀).1 (idx x₀).2) hmap
  simp only [Matrix.sum_apply, AlgHom.map_smul_of_tower, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hentry
  have hterm : ∀ x : PosRootIdx M N ⊕ PosRootIdx M N,
      (fundRep hq M N (match x with
        | .inl p => rootE ħ p.fst p.snd | .inr p => rootF ħ p.fst p.snd))
          (idx x₀).1 (idx x₀).2 = if x = x₀ then 1 else 0 := fun x ↦ by
    cases x with
    | inl p =>
      rw [fundRep_rootE hq p.lt, matUnit_apply]
      have hiff : (p.fst = (idx x₀).1 ∧ p.snd = (idx x₀).2) ↔ Sum.inl p = x₀ := by
        constructor
        · intro ⟨h1, h2⟩; exact hidx_inj (Prod.ext h1 h2)
        · intro h; subst h; exact ⟨rfl, rfl⟩
      simp [hiff]
    | inr p =>
      rw [fundRep_rootF hq p.lt, matUnit_apply]
      have hiff : (p.snd = (idx x₀).1 ∧ p.fst = (idx x₀).2) ↔ Sum.inr p = x₀ := by
        constructor
        · intro ⟨h1, h2⟩; exact hidx_inj (Prod.ext h1 h2)
        · intro h; subst h; exact ⟨rfl, rfl⟩
      simp [hiff]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hx₀, ↓reduceIte] at hentry
  exact hentry

end Papers.arxiv_2301_08574

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.QuantumStateProjectors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Internal Lemma for Bosonic, Antisymmetric, and Symmetric Quantum States

Projector absorption identities for `limitSym1`, `limitAlt2`, and `limitHermSym3`, second-moment
calculations in `limitSkProbSpace`, and the full five-part $\mathfrak{S}_k$-conditional
expectation computation of Lemma `\label{InternalLemma}`.

## Main declarations

- `limitSym1_mul_symProjAlg`, `symProjAlg_mul_limitSym1`, `star_limitSym1_mul_symProjAlg`,
  `symProjAlg_mul_star_limitSym1`, `limitAlt2_mul_altProjAlg`, `altProjAlg_mul_limitAlt2`,
  `star_limitAlt2_mul_altProjAlg`, `altProjAlg_mul_star_limitAlt2`,
  `limitHermSym3_mul_symProjAlg`, `symProjAlg_mul_limitHermSym3`: projector absorption laws.
- `limitCondExp_limitSym1_mul_unit`, `limitCondExp_star_limitSym1_mul_unit`,
  `limitCondExp_limitAlt2_mul_unit`, `limitCondExp_star_limitAlt2_mul_unit`,
  `limitCondExp_limitHermSym3_mul_unit`: Lemma `\label{InternalLemma}`.

## Source correspondence

Formalizes Lemma `\label{InternalLemma}` of `arXiv:2307.11439v1`.

## Formalization Notes

None (the positivity hypothesis $0 < c + \Re c'$ in part 3 is recorded explicitly; see
`QuantumStateErrata.lean` for the $c + \Re c' = 0$ counterexample).
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2307_11439

section InternalLemmaSection

open scoped SkGroupAlgStar

private lemma limitSym1_mul_limitIncl (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    limitSym1 k c * limitIncl k (groupAlgBasis k η) = limitSym1 k c := by
  rw [limitSym1_def, smul_mul_assoc, Finset.sum_mul]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      limitGen k σ * limitIncl k (groupAlgBasis k η) =
        limitGen k (permGluing 1 η⁻¹ * σ) := fun σ ↦ by
    have h := limitIncl_mul_limitGen_mul_star k 1 η⁻¹ σ
    simpa [groupAlgBasis_one, ← map_star, groupAlgBasis_star] using h
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft (permGluing 1 η⁻¹)) _ _ fun _ ↦ rfl

private lemma limitIncl_mul_limitSym1 (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    limitIncl k (groupAlgBasis k η) * limitSym1 k c = limitSym1 k c := by
  rw [limitSym1_def, mul_smul_comm, Finset.mul_sum]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      limitIncl k (groupAlgBasis k η) * limitGen k σ =
        limitGen k (permGluing η 1 * σ) := fun σ ↦ by
    have h := limitIncl_mul_limitGen_mul_star k η 1 σ
    simpa [groupAlgBasis_one] using h
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft (permGluing η 1)) _ _ fun _ ↦ rfl

private lemma star_limitSym1_mul_limitIncl (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    star (limitSym1 k c) * limitIncl k (groupAlgBasis k η) = star (limitSym1 k c) := by
  have h := congrArg star (limitIncl_mul_limitSym1 k c η⁻¹)
  simpa [star_mul, ← map_star, groupAlgBasis_star] using h

private lemma limitIncl_mul_star_limitSym1 (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    limitIncl k (groupAlgBasis k η) * star (limitSym1 k c) = star (limitSym1 k c) := by
  have h := congrArg star (limitSym1_mul_limitIncl k c η⁻¹)
  simpa [star_mul, ← map_star, groupAlgBasis_star] using h

private lemma sign_cast_mul_self {k : ℕ} (η : Equiv.Perm (Fin k)) :
    ((Equiv.Perm.sign η : ℤ) : ℂ) * ((Equiv.Perm.sign η : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign η) with h | h <;> simp [h]

private lemma limitAlt2_mul_limitIncl (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    limitAlt2 k c * limitIncl k (groupAlgBasis k η) =
      ((Equiv.Perm.sign η : ℤ) : ℂ) • limitAlt2 k c := by
  rw [limitAlt2_def, smul_mul_assoc, Finset.sum_mul, smul_comm]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • limitGen k σ * limitIncl k (groupAlgBasis k η) =
        ((Equiv.Perm.sign η : ℤ) : ℂ) •
          (((Equiv.Perm.sign (permGluing 1 η⁻¹ * σ) : ℤ) : ℂ) •
            limitGen k (permGluing 1 η⁻¹ * σ)) := fun σ ↦ by
    have h := limitIncl_mul_limitGen_mul_star k 1 η⁻¹ σ
    simp only [groupAlgBasis_one, map_one, one_mul, ← map_star, groupAlgBasis_star, inv_inv] at h
    rw [smul_mul_assoc, h, smul_smul]
    congr 1
    have hsgn : Equiv.Perm.sign (permGluing 1 η⁻¹ * σ) =
        Equiv.Perm.sign η * Equiv.Perm.sign σ := by
      rw [map_mul, sign_permGluing, map_one, one_mul, map_inv, Int.units_inv_eq_self]
    rw [hsgn, Units.val_mul, Int.cast_mul, ← mul_assoc, sign_cast_mul_self η, one_mul]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (permGluing 1 η⁻¹)) _ _ fun _ ↦ rfl

private lemma limitIncl_mul_limitAlt2 (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    limitIncl k (groupAlgBasis k η) * limitAlt2 k c =
      ((Equiv.Perm.sign η : ℤ) : ℂ) • limitAlt2 k c := by
  rw [limitAlt2_def, mul_smul_comm, Finset.mul_sum, smul_comm]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      limitIncl k (groupAlgBasis k η) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) • limitGen k σ) =
        ((Equiv.Perm.sign η : ℤ) : ℂ) •
          (((Equiv.Perm.sign (permGluing η 1 * σ) : ℤ) : ℂ) •
            limitGen k (permGluing η 1 * σ)) := fun σ ↦ by
    have h := limitIncl_mul_limitGen_mul_star k η 1 σ
    simp only [groupAlgBasis_one, map_one, star_one, mul_one] at h
    rw [mul_smul_comm, h, smul_smul]
    congr 1
    have hsgn : Equiv.Perm.sign (permGluing η 1 * σ) =
        Equiv.Perm.sign η * Equiv.Perm.sign σ := by
      rw [map_mul, sign_permGluing, map_one, mul_one]
    rw [hsgn, Units.val_mul, Int.cast_mul, ← mul_assoc, sign_cast_mul_self η, one_mul]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (permGluing η 1)) _ _ fun _ ↦ rfl

private lemma star_limitAlt2_mul_limitIncl (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    star (limitAlt2 k c) * limitIncl k (groupAlgBasis k η) =
      ((Equiv.Perm.sign η : ℤ) : ℂ) • star (limitAlt2 k c) := by
  have h := congrArg star (limitIncl_mul_limitAlt2 k c η⁻¹)
  simp only [star_mul, ← map_star, groupAlgBasis_star, inv_inv, star_smul, Complex.star_def,
    map_intCast, map_inv, Int.units_inv_eq_self] at h
  exact h

private lemma limitIncl_mul_star_limitAlt2 (k : ℕ) (c : ℝ) (η : Equiv.Perm (Fin k)) :
    limitIncl k (groupAlgBasis k η) * star (limitAlt2 k c) =
      ((Equiv.Perm.sign η : ℤ) : ℂ) • star (limitAlt2 k c) := by
  have h := congrArg star (limitAlt2_mul_limitIncl k c η⁻¹)
  simp only [star_mul, ← map_star, groupAlgBasis_star, inv_inv, star_smul, Complex.star_def,
    map_intCast, map_inv, Int.units_inv_eq_self] at h
  exact h

private lemma limitHermSym3_mul_limitIncl (k : ℕ) (c : ℝ) (c' : ℂ) (η : Equiv.Perm (Fin k)) :
    limitHermSym3 k c c' * limitIncl k (groupAlgBasis k η) = limitHermSym3 k c c' := by
  rw [limitHermSym3_def, smul_mul_assoc, Finset.sum_mul]
  congr 1
  have hsum1 : ∑ σ : Equiv.Perm (Fin (2 * k)), limitGen k σ * limitIncl k (groupAlgBasis k η) =
      ∑ σ : Equiv.Perm (Fin (2 * k)), limitGen k σ := by
    have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
        limitGen k σ * limitIncl k (groupAlgBasis k η) = limitGen k (permGluing 1 η⁻¹ * σ) :=
      fun σ ↦ by
        simpa [groupAlgBasis_one, ← map_star, groupAlgBasis_star] using
          limitIncl_mul_limitGen_mul_star k 1 η⁻¹ σ
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulLeft (permGluing 1 η⁻¹)) _ _ fun _ ↦ rfl
  have hsum2 :
      ∑ σ : Equiv.Perm (Fin (2 * k)), star (limitGen k σ) * limitIncl k (groupAlgBasis k η) =
        ∑ σ : Equiv.Perm (Fin (2 * k)), star (limitGen k σ) := by
    have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
        star (limitGen k σ) * limitIncl k (groupAlgBasis k η) =
          star (limitGen k (permGluing η⁻¹ 1 * σ)) := fun σ ↦ by
      simpa [groupAlgBasis_one, ← map_star, groupAlgBasis_star] using
        limitIncl_mul_star_limitGen_mul_star k 1 η⁻¹ σ
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulLeft (permGluing η⁻¹ 1)) _ _ fun _ ↦ rfl
  simp_rw [add_mul, Finset.sum_add_distrib, hsum1, hsum2]

private lemma limitIncl_mul_limitHermSym3 (k : ℕ) (c : ℝ) (c' : ℂ) (η : Equiv.Perm (Fin k)) :
    limitIncl k (groupAlgBasis k η) * limitHermSym3 k c c' = limitHermSym3 k c c' := by
  have h := congrArg star (limitHermSym3_mul_limitIncl k c c' η⁻¹)
  simpa [star_mul, ← map_star, groupAlgBasis_star] using h

private lemma mul_symProjAlg_of_action {k : ℕ} (x : LimitAlg k)
    (hact : ∀ η : Equiv.Perm (Fin k), x * limitIncl k (groupAlgBasis k η) = x) :
    x * limitIncl k (symProjAlg k) = x := by
  rw [symProjAlg_def, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  simp_rw [hact]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), one_smul]

private lemma symProjAlg_mul_of_action {k : ℕ} (x : LimitAlg k)
    (hact : ∀ η : Equiv.Perm (Fin k), limitIncl k (groupAlgBasis k η) * x = x) :
    limitIncl k (symProjAlg k) * x = x := by
  rw [symProjAlg_def, map_smul, map_sum, smul_mul_assoc, Finset.sum_mul]
  simp_rw [hact]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), one_smul]

private lemma mul_altProjAlg_of_action {k : ℕ} (x : LimitAlg k)
    (hact : ∀ η : Equiv.Perm (Fin k),
      x * limitIncl k (groupAlgBasis k η) = ((Equiv.Perm.sign η : ℤ) : ℂ) • x) :
    x * limitIncl k (altProjAlg k) = x := by
  rw [altProjAlg_def, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  have hterm : ∀ η : Equiv.Perm (Fin k),
      x * limitIncl k (((Equiv.Perm.sign η : ℤ) : ℂ) • groupAlgBasis k η) = x := fun η ↦ by
    rw [map_smul, mul_smul_comm, hact η, smul_smul, sign_cast_mul_self η, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), one_smul]

private lemma altProjAlg_mul_of_action {k : ℕ} (x : LimitAlg k)
    (hact : ∀ η : Equiv.Perm (Fin k),
      limitIncl k (groupAlgBasis k η) * x = ((Equiv.Perm.sign η : ℤ) : ℂ) • x) :
    limitIncl k (altProjAlg k) * x = x := by
  rw [altProjAlg_def, map_smul, map_sum, smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ η : Equiv.Perm (Fin k),
      limitIncl k (((Equiv.Perm.sign η : ℤ) : ℂ) • groupAlgBasis k η) * x = x := fun η ↦ by
    rw [map_smul, smul_mul_assoc, hact η, smul_smul, sign_cast_mul_self η, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), one_smul]

/-- Right absorption of `symProjAlg k` by `limitSym1 k c`. -/
theorem limitSym1_mul_symProjAlg (k : ℕ) (c : ℝ) :
    limitSym1 k c * limitIncl k (symProjAlg k) = limitSym1 k c :=
  mul_symProjAlg_of_action (limitSym1 k c) (limitSym1_mul_limitIncl k c)

/-- Left absorption of `symProjAlg k` by `limitSym1 k c`. -/
theorem symProjAlg_mul_limitSym1 (k : ℕ) (c : ℝ) :
    limitIncl k (symProjAlg k) * limitSym1 k c = limitSym1 k c :=
  symProjAlg_mul_of_action (limitSym1 k c) (limitIncl_mul_limitSym1 k c)

/-- Right absorption of `symProjAlg k` by `star (limitSym1 k c)`. -/
theorem star_limitSym1_mul_symProjAlg (k : ℕ) (c : ℝ) :
    star (limitSym1 k c) * limitIncl k (symProjAlg k) = star (limitSym1 k c) :=
  mul_symProjAlg_of_action (star (limitSym1 k c)) (star_limitSym1_mul_limitIncl k c)

/-- Left absorption of `symProjAlg k` by `star (limitSym1 k c)`. -/
theorem symProjAlg_mul_star_limitSym1 (k : ℕ) (c : ℝ) :
    limitIncl k (symProjAlg k) * star (limitSym1 k c) = star (limitSym1 k c) :=
  symProjAlg_mul_of_action (star (limitSym1 k c)) (limitIncl_mul_star_limitSym1 k c)

/-- Right absorption of `altProjAlg k` by `limitAlt2 k c`. -/
theorem limitAlt2_mul_altProjAlg (k : ℕ) (c : ℝ) :
    limitAlt2 k c * limitIncl k (altProjAlg k) = limitAlt2 k c :=
  mul_altProjAlg_of_action (limitAlt2 k c) (limitAlt2_mul_limitIncl k c)

/-- Left absorption of `altProjAlg k` by `limitAlt2 k c`. -/
theorem altProjAlg_mul_limitAlt2 (k : ℕ) (c : ℝ) :
    limitIncl k (altProjAlg k) * limitAlt2 k c = limitAlt2 k c :=
  altProjAlg_mul_of_action (limitAlt2 k c) (limitIncl_mul_limitAlt2 k c)

/-- Right absorption of `altProjAlg k` by `star (limitAlt2 k c)`. -/
theorem star_limitAlt2_mul_altProjAlg (k : ℕ) (c : ℝ) :
    star (limitAlt2 k c) * limitIncl k (altProjAlg k) = star (limitAlt2 k c) :=
  mul_altProjAlg_of_action (star (limitAlt2 k c)) (star_limitAlt2_mul_limitIncl k c)

/-- Left absorption of `altProjAlg k` by `star (limitAlt2 k c)`. -/
theorem altProjAlg_mul_star_limitAlt2 (k : ℕ) (c : ℝ) :
    limitIncl k (altProjAlg k) * star (limitAlt2 k c) = star (limitAlt2 k c) :=
  altProjAlg_mul_of_action (star (limitAlt2 k c)) (limitIncl_mul_star_limitAlt2 k c)

/-- Right absorption of `symProjAlg k` by `limitHermSym3 k c c'`. -/
theorem limitHermSym3_mul_symProjAlg (k : ℕ) (c : ℝ) (c' : ℂ) :
    limitHermSym3 k c c' * limitIncl k (symProjAlg k) = limitHermSym3 k c c' :=
  mul_symProjAlg_of_action (limitHermSym3 k c c') (limitHermSym3_mul_limitIncl k c c')

/-- Left absorption of `symProjAlg k` by `limitHermSym3 k c c'`. -/
theorem symProjAlg_mul_limitHermSym3 (k : ℕ) (c : ℝ) (c' : ℂ) :
    limitIncl k (symProjAlg k) * limitHermSym3 k c c' = limitHermSym3 k c c' :=
  symProjAlg_mul_of_action (limitHermSym3 k c c') (limitIncl_mul_limitHermSym3 k c c')

private lemma pairTwistMatch_one_iff (k : ℕ) (σ σ' : Equiv.Perm (Fin (2 * k))) (ε ε' : Bool) :
    pairTwistMatch k σ ε σ' ε' 1 ↔
      (if ε then swapPerm k else 1) * σ = (if ε' then 1 else swapPerm k) * σ' := by
  rw [pairTwistMatch_iff, permGluing_one, one_mul]

private lemma canonicalState_weighted_sum_withStar_mul
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (w : Equiv.Perm (Fin (2 * k)) → ℤ)
    (hw : ∀ σ, ((w σ : ℤ) : ℂ) * ((w σ : ℤ) : ℂ) = 1) (ε₁ ε₂ : Bool) (hε : ε₁ ≠ ε₂) :
    let d : ℝ := ((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c
    let x : LimitAlg k := (((d.sqrt)⁻¹ : ℝ) : ℂ) •
      ∑ σ : Equiv.Perm (Fin (2 * k)), ((w σ : ℤ) : ℂ) • limitGen k σ
    (limitSkProbSpace hk hM).canonicalState
        (StarPolynomial.withStar (fun _ : Unit ↦ x) ((), ε₁) *
          StarPolynomial.withStar (fun _ : Unit ↦ x) ((), ε₂)) =
      (Nat.factorial k : ℂ)⁻¹ := by
  intro d x
  let S := limitSkProbSpace hk hM
  have hd_pos : 0 < d := mul_pos (Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _)
    (Nat.factorial_pos _))) hM.hc_pos
  have hr : ((((d.sqrt)⁻¹ : ℝ) : ℂ) * (((d.sqrt)⁻¹ : ℝ) : ℂ)) = ((d : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
  have hnorm : ∀ (a : Bool → LimitAlg k),
      StarPolynomial.withStar (fun _ : Unit ↦ x) ((), ε₁) *
        StarPolynomial.withStar (fun _ : Unit ↦ x) ((), ε₂) =
      ((d : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin (2 * k)), ∑ σ' : Equiv.Perm (Fin (2 * k)),
        (((w σ : ℤ) : ℂ) * ((w σ' : ℤ) : ℂ)) •
          (StarPolynomial.withStar (fun σ₀ ↦ limitGen k σ₀) (σ, ε₁) *
            StarPolynomial.withStar (fun σ₀ ↦ limitGen k σ₀) (σ', ε₂)) := by
    intro _; cases ε₁ <;> cases ε₂
    · exact absurd rfl hε
    · simp only [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true, x, star_smul,
        Complex.star_def, Complex.conj_ofReal, star_sum, map_intCast]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hr]
      congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    · simp only [StarPolynomial.withStar_mk_true, StarPolynomial.withStar_mk_false, x, star_smul,
        Complex.star_def, Complex.conj_ofReal, star_sum, map_intCast]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hr]
      congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    · exact absurd rfl hε
  rw [hnorm (fun _ ↦ x), map_smul, map_sum]
  have hsum : (∑ σ : Equiv.Perm (Fin (2 * k)),
      S.canonicalState (∑ σ' : Equiv.Perm (Fin (2 * k)),
        (((w σ : ℤ) : ℂ) * ((w σ' : ℤ) : ℂ)) •
          (StarPolynomial.withStar (fun σ₀ ↦ limitGen k σ₀) (σ, ε₁) *
            StarPolynomial.withStar (fun σ₀ ↦ limitGen k σ₀) (σ', ε₂)))) =
      ((Nat.factorial (2 * k) : ℂ) * (c : ℂ)) := by
    simp_rw [map_sum, map_smul, smul_eq_mul]
    have hcov : ∀ σ σ' : Equiv.Perm (Fin (2 * k)),
        (((w σ : ℤ) : ℂ) * ((w σ' : ℤ) : ℂ)) *
            S.canonicalState (StarPolynomial.withStar (fun σ₀ ↦ limitGen k σ₀) (σ, ε₁) *
              StarPolynomial.withStar (fun σ₀ ↦ limitGen k σ₀) (σ', ε₂)) =
          if σ = σ' then (c : ℂ) else 0 := fun σ σ' ↦ by
      have h := limitCanonicalState_withStar_mul hk hM σ σ' ε₁ ε₂
      simp only [pairTwistMatch_one_iff] at h
      have hperm : (if ε₁ then swapPerm k else 1) = if ε₂ then 1 else swapPerm k := by
        cases ε₁ <;> cases ε₂ <;> simp_all
      have heq : ((if ε₁ then swapPerm k else 1) * σ =
          (if ε₂ then 1 else swapPerm k) * σ') ↔ σ = σ' := by
        rw [hperm]; exact ⟨fun hm ↦ mul_left_cancel hm, fun hm ↦ congrArg _ hm⟩
      dsimp only [S]
      rw [h, if_congr heq rfl rfl, ite_eq_right hε]
      by_cases hσ : σ = σ'
      · subst hσ; simp [hw σ]
      · simp [hσ]
    simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [S] at hsum
  rw [hsum, smul_eq_mul]
  have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have h2k0 : (Nat.factorial (2 * k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * k)).ne'
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.hc_pos.ne'
  dsimp only [d]; push_cast; field_simp [hk0, h2k0, hc0]

private lemma canonicalState_limitSym1_mul_star {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    (limitSkProbSpace hk hM).canonicalState (limitSym1 k c * star (limitSym1 k c)) =
      (Nat.factorial k : ℂ)⁻¹ := by
  have h := canonicalState_weighted_sum_withStar_mul hk hM (fun _ ↦ 1) (fun _ ↦ by simp)
    false true (by decide)
  simpa [limitSym1_def, StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true] using h

private lemma canonicalState_star_limitSym1_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    (limitSkProbSpace hk hM).canonicalState (star (limitSym1 k c) * limitSym1 k c) =
      (Nat.factorial k : ℂ)⁻¹ := by
  have h := canonicalState_weighted_sum_withStar_mul hk hM (fun _ ↦ 1) (fun _ ↦ by simp)
    true false (by decide)
  simpa [limitSym1_def, StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true] using h

private lemma canonicalState_limitAlt2_mul_star {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    (limitSkProbSpace hk hM).canonicalState (limitAlt2 k c * star (limitAlt2 k c)) =
      (Nat.factorial k : ℂ)⁻¹ := by
  have h := canonicalState_weighted_sum_withStar_mul hk hM (fun σ ↦ (Equiv.Perm.sign σ : ℤ))
    (fun σ ↦ by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
    false true (by decide)
  simpa [limitAlt2_def, StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true] using h

private lemma canonicalState_star_limitAlt2_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    (limitSkProbSpace hk hM).canonicalState (star (limitAlt2 k c) * limitAlt2 k c) =
      (Nat.factorial k : ℂ)⁻¹ := by
  have h := canonicalState_weighted_sum_withStar_mul hk hM (fun σ ↦ (Equiv.Perm.sign σ : ℤ))
    (fun σ ↦ by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
    true false (by decide)
  simpa [limitAlt2_def, StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true] using h

private lemma canonicalState_limitHermSym3_mul_self {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hre : 0 < c + c'.re) :
    (limitSkProbSpace hk hM).canonicalState (limitHermSym3 k c c' * limitHermSym3 k c c') =
      (Nat.factorial k : ℂ)⁻¹ := by
  let S := limitSkProbSpace hk hM
  let d : ℝ := ((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * 2 * (c + c'.re)
  have hd_pos : 0 < d := mul_pos (mul_pos (Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _)
    (Nat.factorial_pos _))) two_pos) hre
  have hr : ((((d.sqrt)⁻¹ : ℝ) : ℂ) * (((d.sqrt)⁻¹ : ℝ) : ℂ)) = ((d : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
  rw [limitHermSym3_def, smul_mul_assoc, mul_smul_comm, smul_smul, hr, map_smul,
    Finset.sum_mul, map_sum]
  have hsum : (∑ σ : Equiv.Perm (Fin (2 * k)),
      S.canonicalState ((limitGen k σ + star (limitGen k σ)) *
        ∑ σ', (limitGen k σ' + star (limitGen k σ')))) =
      ((Nat.factorial (2 * k) : ℂ) * (2 * ((c : ℂ) + (c'.re : ℂ)))) := by
    simp_rw [Finset.mul_sum, map_sum]
    have hpair : ∀ σ σ' : Equiv.Perm (Fin (2 * k)),
        S.canonicalState ((limitGen k σ + star (limitGen k σ)) *
            (limitGen k σ' + star (limitGen k σ'))) =
          (if σ = swapPerm k * σ' then c' + star c' else 0) +
            (if σ = σ' then 2 * (c : ℂ) else 0) := fun σ σ' ↦ by
      rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
      have h00 := limitCanonicalState_withStar_mul hk hM σ σ' false false
      have h01 := limitCanonicalState_withStar_mul hk hM σ σ' false true
      have h10 := limitCanonicalState_withStar_mul hk hM σ σ' true false
      have h11 := limitCanonicalState_withStar_mul hk hM σ σ' true true
      simp only [StarPolynomial.withStar_mk_false, StarPolynomial.withStar_mk_true,
        pairTwistMatch_one_iff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul]
        at h00 h01 h10 h11
      have hswap : (swapPerm k * σ = σ') ↔ σ = swapPerm k * σ' :=
        ⟨fun hm ↦ by rw [← hm, ← mul_assoc, swapPerm_mul_self, one_mul],
         fun hm ↦ by rw [hm, ← mul_assoc, swapPerm_mul_self, one_mul]⟩
      have heq : (swapPerm k * σ = swapPerm k * σ') ↔ σ = σ' :=
        ⟨fun hm ↦ mul_left_cancel hm, fun hm ↦ congrArg _ hm⟩
      dsimp only [S]
      rw [h00, h01, h10, h11]
      simp only [hswap, heq]
      split_ifs with h1 h2 <;> ring
    simp only [hpair, Finset.sum_add_distrib]
    have hs1 : (∑ σ : Equiv.Perm (Fin (2 * k)), ∑ σ' : Equiv.Perm (Fin (2 * k)),
        if σ = swapPerm k * σ' then c' + star c' else 0) =
        (Nat.factorial (2 * k) : ℂ) * (c' + star c') := by
      have hi : ∀ σ : Equiv.Perm (Fin (2 * k)),
          (∑ σ' : Equiv.Perm (Fin (2 * k)),
            if σ = swapPerm k * σ' then c' + star c' else 0) = c' + star c' := fun σ ↦ by
        have hcond : ∀ σ', (σ = swapPerm k * σ') ↔ (σ' = swapPerm k * σ) := fun σ' ↦
          ⟨fun hm ↦ by rw [hm, ← mul_assoc, swapPerm_mul_self, one_mul],
           fun hm ↦ by rw [hm, ← mul_assoc, swapPerm_mul_self, one_mul]⟩
        simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hi]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hs2 : (∑ σ : Equiv.Perm (Fin (2 * k)), ∑ σ' : Equiv.Perm (Fin (2 * k)),
        if σ = σ' then 2 * (c : ℂ) else 0) =
        (Nat.factorial (2 * k) : ℂ) * (2 * (c : ℂ)) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2, Complex.star_def, Complex.add_conj]
    push_cast; ring
  dsimp only [S] at hsum
  rw [hsum, smul_eq_mul]
  have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have h2k0 : (Nat.factorial (2 * k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * k)).ne'
  have hre0 : (c : ℂ) + (c'.re : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hre.ne'
  dsimp only [d]; push_cast; field_simp [hk0, h2k0, hre0]

/-- Lemma `\label{InternalLemma}` (part 1a):
$\mathcal{E}(s_1 u_\eta s_1^*) = (k!)^{-1} \sum_{\eta' \in \mathfrak{S}_k} u_{\eta'}$. -/
theorem limitCondExp_limitSym1_mul_unit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (limitSym1 k c * limitIncl k (groupAlgBasis k η) * star (limitSym1 k c)) =
      (Nat.factorial k : ℂ)⁻¹ • ∑ η' : Equiv.Perm (Fin k), groupAlgBasis k η' := by
  let S := limitSkProbSpace hk hM
  rw [limitSym1_mul_limitIncl, ← limitSkProbSpace_condExp hk hM, S.condExp_eq_sum_canonicalState,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun η' _ ↦ congrArg (· • groupAlgBasis k η') ?_
  rw [limitSkProbSpace_incl hk hM, groupAlgBasis_star, mul_assoc, star_limitSym1_mul_limitIncl,
    canonicalState_limitSym1_mul_star hk hM]

/-- Lemma `\label{InternalLemma}` (part 1b):
$\mathcal{E}(s_1^* u_\eta s_1) = (k!)^{-1} \sum_{\eta' \in \mathfrak{S}_k} u_{\eta'}$. -/
theorem limitCondExp_star_limitSym1_mul_unit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (star (limitSym1 k c) * limitIncl k (groupAlgBasis k η) * limitSym1 k c) =
      (Nat.factorial k : ℂ)⁻¹ • ∑ η' : Equiv.Perm (Fin k), groupAlgBasis k η' := by
  let S := limitSkProbSpace hk hM
  rw [star_limitSym1_mul_limitIncl, ← limitSkProbSpace_condExp hk hM,
    S.condExp_eq_sum_canonicalState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η' _ ↦ congrArg (· • groupAlgBasis k η') ?_
  rw [limitSkProbSpace_incl hk hM, groupAlgBasis_star, mul_assoc, limitSym1_mul_limitIncl,
    canonicalState_star_limitSym1_mul hk hM]

/-- Lemma `\label{InternalLemma}` (part 2a):
$\mathcal{E}(s_2 u_\eta s_2^*) = \mathrm{sg}(\eta)(k!)^{-1} \sum_{\eta' \in \mathfrak{S}_k}
\mathrm{sg}(\eta') u_{\eta'}$. -/
theorem limitCondExp_limitAlt2_mul_unit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (limitAlt2 k c * limitIncl k (groupAlgBasis k η) * star (limitAlt2 k c)) =
      ((Equiv.Perm.sign η : ℤ) : ℂ) • (Nat.factorial k : ℂ)⁻¹ •
        ∑ η' : Equiv.Perm (Fin k), ((Equiv.Perm.sign η' : ℤ) : ℂ) • groupAlgBasis k η' := by
  let S := limitSkProbSpace hk hM
  rw [limitAlt2_mul_limitIncl, smul_mul_assoc, map_smul, ← limitSkProbSpace_condExp hk hM]
  congr 1
  rw [S.condExp_eq_sum_canonicalState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η' _ ↦ ?_
  rw [limitSkProbSpace_incl hk hM, groupAlgBasis_star, mul_assoc, star_limitAlt2_mul_limitIncl,
    mul_smul_comm, map_smul, canonicalState_limitAlt2_mul_star hk hM, map_inv,
    Int.units_inv_eq_self, smul_eq_mul, smul_smul, mul_comm]

/-- Lemma `\label{InternalLemma}` (part 2b):
$\mathcal{E}(s_2^* u_\eta s_2) = \mathrm{sg}(\eta)(k!)^{-1} \sum_{\eta' \in \mathfrak{S}_k}
\mathrm{sg}(\eta') u_{\eta'}$. -/
theorem limitCondExp_star_limitAlt2_mul_unit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM (star (limitAlt2 k c) * limitIncl k (groupAlgBasis k η) * limitAlt2 k c) =
      ((Equiv.Perm.sign η : ℤ) : ℂ) • (Nat.factorial k : ℂ)⁻¹ •
        ∑ η' : Equiv.Perm (Fin k), ((Equiv.Perm.sign η' : ℤ) : ℂ) • groupAlgBasis k η' := by
  let S := limitSkProbSpace hk hM
  rw [star_limitAlt2_mul_limitIncl, smul_mul_assoc, map_smul, ← limitSkProbSpace_condExp hk hM]
  congr 1
  rw [S.condExp_eq_sum_canonicalState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η' _ ↦ ?_
  rw [limitSkProbSpace_incl hk hM, groupAlgBasis_star, mul_assoc, limitAlt2_mul_limitIncl,
    mul_smul_comm, map_smul, canonicalState_star_limitAlt2_mul hk hM, map_inv,
    Int.units_inv_eq_self, smul_eq_mul, smul_smul, mul_comm]

/-- Lemma `\label{InternalLemma}` (part 3, under $0 < c + \Re c'$):
$\mathcal{E}(s_3 u_\eta s_3) = (k!)^{-1} \sum_{\eta' \in \mathfrak{S}_k} u_{\eta'}$. -/
theorem limitCondExp_limitHermSym3_mul_unit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hre : 0 < c + c'.re) (η : Equiv.Perm (Fin k)) :
    limitCondExp hk hM
        (limitHermSym3 k c c' * limitIncl k (groupAlgBasis k η) * limitHermSym3 k c c') =
      (Nat.factorial k : ℂ)⁻¹ • ∑ η' : Equiv.Perm (Fin k), groupAlgBasis k η' := by
  let S := limitSkProbSpace hk hM
  rw [limitHermSym3_mul_limitIncl, ← limitSkProbSpace_condExp hk hM,
    S.condExp_eq_sum_canonicalState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η' _ ↦ congrArg (· • groupAlgBasis k η') ?_
  rw [limitSkProbSpace_incl hk hM, groupAlgBasis_star, mul_assoc, limitHermSym3_mul_limitIncl,
    canonicalState_limitHermSym3_mul_self hk hM hre]

end InternalLemmaSection

end Papers.arxiv_2307_11439

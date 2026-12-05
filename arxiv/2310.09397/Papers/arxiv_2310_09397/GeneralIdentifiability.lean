module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_09397.GeneralJacBounds
public import Papers.arxiv_2310_09397.GeneralRecurrence
public import Papers.arxiv_2310_09397.Model
public import Papers.arxiv_2310_09397.PerturbedRoots
public import Papers.arxiv_2310_09397.SymmetricMethod

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# General-Prior Jacobian Determinant Estimate and Identifiability (`thm:ind-inf-genl`)

Formalizes the remainder of the general-prior identifiability proof (`E10`, `L06`, and
`thm:ind-inf-genl`) under standard Lean axioms, together with the free-scale identifiability
theorem including $q_1$.
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open Polynomial MeasureTheory

/-! ### Block-diagonal subgroup determinant (`H`) and off-diagonal estimate (`E10`, `L06`) -/

private def blockEquiv (ℓ : ℕ) : Fin ℓ × Fin 2 ≃ Fin (2 * ℓ) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.2.2; omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv p := Prod.ext (Fin.ext (by have := p.2.2; dsimp; omega))
    (Fin.ext (by have := p.2.2; dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private def pairPermMap {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm (Fin 2)) :
    Equiv.Perm (Fin (2 * ℓ)) :=
  (blockEquiv ℓ).permCongr (Equiv.prodCongrRight fun n ↦ σ n)

private lemma pairPermMap_apply_block {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm (Fin 2))
    (n : Fin ℓ) (a : Fin 2) :
    pairPermMap σ (blockEquiv ℓ (n, a)) = blockEquiv ℓ (n, σ n a) := by
  rw [pairPermMap, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodCongrRight_apply]

private lemma pairPermMap_mem {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm (Fin 2)) :
    pairPermMap σ ∈ pairPermSubgroup ℓ :=
  (mem_pairPermSubgroup_iff_div _).mpr fun i ↦ by
    obtain ⟨⟨n, a⟩, rfl⟩ := (blockEquiv ℓ).surjective i
    rw [pairPermMap_apply_block]
    dsimp [blockEquiv]
    have := a.2; have := (σ n a).2; omega

private lemma pairPermMap_injective {ℓ : ℕ} : Function.Injective (pairPermMap (ℓ := ℓ)) := by
  intro σ₁ σ₂ h; ext n a
  have h1 := congrArg (· (blockEquiv ℓ (n, a))) h
  rw [pairPermMap_apply_block, pairPermMap_apply_block] at h1
  exact congrArg (Fin.val ∘ Prod.snd) ((blockEquiv ℓ).injective h1)

private lemma pairPermMap_surjective {ℓ : ℕ} {π : Equiv.Perm (Fin (2 * ℓ))}
    (hπ : π ∈ pairPermSubgroup ℓ) : ∃ σ : Fin ℓ → Equiv.Perm (Fin 2), pairPermMap σ = π := by
  let π' : Equiv.Perm (Fin ℓ × Fin 2) := (blockEquiv ℓ).symm.permCongr π
  have hfst : ∀ p : Equiv.Perm (Fin (2 * ℓ)), p ∈ pairPermSubgroup ℓ →
      ∀ n a, ((blockEquiv ℓ).symm (p (blockEquiv ℓ (n, a)))).1 = n := fun p hp n a ↦ by
    have hd := (mem_pairPermSubgroup_iff_div p).mp hp (blockEquiv ℓ (n, a))
    ext; dsimp [blockEquiv] at hd ⊢; have := a.2; omega
  have h1 := hfst π hπ
  have h2 := hfst π⁻¹ ((pairPermSubgroup ℓ).inv_mem hπ)
  refine ⟨fun n ↦ {
    toFun := fun a ↦ (π' (n, a)).2
    invFun := fun a ↦ (π'⁻¹ (n, a)).2
    left_inv := fun a ↦ by
      dsimp only
      have hp : (n, (π' (n, a)).2) = π' (n, a) := Prod.ext (h1 n a).symm rfl
      rw [hp, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    right_inv := fun a ↦ by
      dsimp only
      have hp : (n, (π'⁻¹ (n, a)).2) = π'⁻¹ (n, a) := Prod.ext (h2 n a).symm rfl
      rw [hp, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] }, ?_⟩
  ext i; obtain ⟨⟨n, a⟩, rfl⟩ := (blockEquiv ℓ).surjective i
  rw [pairPermMap_apply_block]
  have hp : (n, ((blockEquiv ℓ).symm (π (blockEquiv ℓ (n, a)))).2) =
      (blockEquiv ℓ).symm (π (blockEquiv ℓ (n, a))) := Prod.ext (h1 n a).symm rfl
  exact congrArg Fin.val ((congrArg (blockEquiv ℓ) hp).trans (Equiv.apply_symm_apply _ _))

private lemma sum_pairPermFinset_block_det {ℓ : ℕ}
    (B : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℝ) :
    ∑ π ∈ pairPermFinset ℓ,
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), B i (π i) =
      ∏ n : Fin ℓ, Matrix.det (Matrix.of fun a b : Fin 2 ↦
        B ⟨2 * n.1 + a.1, by have := a.2; omega⟩ ⟨2 * n.1 + b.1, by have := b.2; omega⟩) := by
  let f : Fin ℓ → Equiv.Perm (Fin 2) → ℝ := fun n τ ↦
    ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∏ a : Fin 2, B ⟨2 * n.1 + a.1, by have := a.2; omega⟩
        ⟨2 * n.1 + (τ a).1, by have := (τ a).2; omega⟩
  have hsum_eq : ∑ π ∈ pairPermFinset ℓ,
      ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), B i (π i) =
      ∑ σ : Fin ℓ → Equiv.Perm (Fin 2), ∏ n : Fin ℓ, f n (σ n) := by
    refine (Finset.sum_nbij (fun σ ↦ pairPermMap σ)
      (fun σ _ ↦ (mem_pairPermFinset_iff _).mpr (pairPermMap_mem σ))
      (fun σ₁ _ σ₂ _ h ↦ pairPermMap_injective h)
      (fun π hπ ↦ let ⟨σ, hσ⟩ := pairPermMap_surjective ((mem_pairPermFinset_iff π).mp hπ)
        ⟨σ, Finset.mem_univ σ, hσ⟩)
      fun σ _ ↦ ?_).symm
    have hsign : ((Equiv.Perm.sign (pairPermMap σ) : ℤ) : ℝ) =
        ∏ n : Fin ℓ, ((Equiv.Perm.sign (σ n) : ℤ) : ℝ) := by
      rw [pairPermMap, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight,
        Units.coe_prod, Int.cast_prod]
    have hprod : ∏ i : Fin (2 * ℓ), B i (pairPermMap σ i) =
        ∏ n : Fin ℓ, ∏ a : Fin 2, B ⟨2 * n.1 + a.1, by have := a.2; omega⟩
          ⟨2 * n.1 + (σ n a).1, by have := (σ n a).2; omega⟩ := by
      rw [← Equiv.prod_comp (blockEquiv ℓ) (fun i ↦ B i (pairPermMap σ i)), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      rw [pairPermMap_apply_block]; rfl
    rw [hsign, hprod, ← Finset.prod_mul_distrib]
  rw [hsum_eq, ← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [f, Matrix.transpose_apply, Matrix.of_apply]

/-- Sum of determinant terms over `pairPermSubgroup ℓ`. -/
theorem sum_pairPermSubgroup_eq {γ : ℝ} (hγ : 0 < γ) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (hd : ∀ n k : Fin ℓ, k ∈ genRSet hγ ℓ n →
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0) :
    ∑ π ∈ pairPermFinset ℓ,
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), scaledGenJac hγ d i (π i) =
      ∏ n : Fin ℓ, (Matrix.det (polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d n]) *
        ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
          ((lineS γ (2 * (n.1 + 1) + 1)).eval (d k) *
            (lineS γ (4 * (n.1 + 1) + 2)).eval (d k))) := by
  rw [sum_pairPermFinset_block_det]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hnR := L01_self_mem_RSet hγ n
  rw [scaledGenJac_block_eq hγ d n n (hd n) (hd n n hnR).1 (hd n n hnR).2, Matrix.det_mul,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_self (hd n n hnR).1,
    div_self (hd n n hnR).2, one_mul, Finset.prod_mul_distrib]
  ring

/-- Equation `E10`: lower and upper bounds on the product of off-`R_n` polynomial factors. -/
theorem E10_offRSet_prod_bounds {γ A M : ℝ} (hγ : 0 < γ) (hA : A ∈ Set.Ioc (0 : ℝ) 1)
    (hM : 1 ≤ M) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (hbound : ∀ n k : Fin ℓ, k ∉ genRSet hγ ℓ n →
      A ≤ |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ∧
      |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| ≤ M ∧
      A ≤ |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| ∧
      |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| ≤ M) :
    A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card) ≤
        |∏ n : Fin ℓ, ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
          ((lineS γ (2 * (n.1 + 1) + 1)).eval (d k) *
            (lineS γ (4 * (n.1 + 1) + 2)).eval (d k))| ∧
      |∏ n : Fin ℓ, ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
          ((lineS γ (2 * (n.1 + 1) + 1)).eval (d k) *
            (lineS γ (4 * (n.1 + 1) + 2)).eval (d k))| ≤ M ^ (2 * ℓ ^ 2) := by
  have hsum_card : ∑ n : Fin ℓ, 2 * (Finset.univ \ genRSet hγ ℓ n).card =
      2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card := by
    have hle : ∀ n : Fin ℓ, (genRSet hγ ℓ n).card ≤ ℓ :=
      fun n ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ)
    have hcard : ∀ n : Fin ℓ, (Finset.univ \ genRSet hγ ℓ n).card = ℓ - (genRSet hγ ℓ n).card :=
      fun n ↦ by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    simp_rw [hcard, ← Finset.mul_sum]
    have hsub : ∑ n : Fin ℓ, (ℓ - (genRSet hγ ℓ n).card) +
        ∑ n : Fin ℓ, (genRSet hγ ℓ n).card = ℓ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ n : Fin ℓ, (ℓ - (genRSet hγ ℓ n).card + (genRSet hγ ℓ n).card)
          = ∑ _n : Fin ℓ, ℓ := Finset.sum_congr rfl fun n _ ↦ Nat.sub_add_cancel (hle n)
        _ = ℓ ^ 2 := by simp [pow_two]
    omega
  have hle_exp : ∑ n : Fin ℓ, 2 * (Finset.univ \ genRSet hγ ℓ n).card ≤ 2 * ℓ ^ 2 := by
    rw [hsum_card]; exact Nat.sub_le _ _
  have hA0 : 0 ≤ A := le_of_lt hA.1
  have hM0 : 0 ≤ M := by linarith
  simp only [Finset.abs_prod, abs_mul]
  constructor
  · have hlow : ∀ n : Fin ℓ, A ^ (2 * (Finset.univ \ genRSet hγ ℓ n).card) ≤
        ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
          |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| *
            |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| := fun n ↦ by
      calc A ^ (2 * (Finset.univ \ genRSet hγ ℓ n).card)
          = ∏ _k ∈ Finset.univ \ genRSet hγ ℓ n, (A * A) := by
            rw [Finset.prod_const, ← pow_two, ← pow_mul, mul_comm]
        _ ≤ ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
              |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| *
                |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hA0 hA0) fun k hk ↦
              mul_le_mul (hbound n k (Finset.mem_sdiff.mp hk).2).1
                (hbound n k (Finset.mem_sdiff.mp hk).2).2.2.1 hA0 (abs_nonneg _)
    calc A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card)
        = A ^ ∑ n : Fin ℓ, 2 * (Finset.univ \ genRSet hγ ℓ n).card := by rw [hsum_card]
      _ = ∏ n : Fin ℓ, A ^ (2 * (Finset.univ \ genRSet hγ ℓ n).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ n : Fin ℓ, ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
            |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| *
              |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hA0 _) (fun n _ ↦ hlow n)
  · have hup : ∀ n : Fin ℓ, ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
        |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| *
          |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)| ≤
        M ^ (2 * (Finset.univ \ genRSet hγ ℓ n).card) := fun n ↦ by
      calc ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
            |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| *
              |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)|
          ≤ ∏ _k ∈ Finset.univ \ genRSet hγ ℓ n, (M * M) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) fun k hk ↦
              mul_le_mul (hbound n k (Finset.mem_sdiff.mp hk).2).2.1
                (hbound n k (Finset.mem_sdiff.mp hk).2).2.2.2 (abs_nonneg _) hM0
        _ = M ^ (2 * (Finset.univ \ genRSet hγ ℓ n).card) := by
            rw [Finset.prod_const, ← pow_two, ← pow_mul, mul_comm]
    calc ∏ n : Fin ℓ, ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
          |(lineS γ (2 * (n.1 + 1) + 1)).eval (d k)| *
            |(lineS γ (4 * (n.1 + 1) + 2)).eval (d k)|
        ≤ ∏ n : Fin ℓ, M ^ (2 * (Finset.univ \ genRSet hγ ℓ n).card) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
            mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun n _ ↦ hup n)
      _ = M ^ (∑ n : Fin ℓ, 2 * (Finset.univ \ genRSet hγ ℓ n).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ M ^ (2 * ℓ ^ 2) := pow_le_pow_right₀ hM hle_exp

/-- Lemma `L06`: lower bound on `|∏ n, det (J_{2(n+1)}(γ/2, d_n))|`. -/
theorem L06_prod_det_J2n_lower_bound {γ A M ε : ℝ} (hA : 0 ≤ A)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hM : 1 ≤ M) {ℓ : ℕ} (d : Fin ℓ → ℝ)
    (hlow : ∀ n : Fin ℓ,
      A ≤ |(lineS γ (2 * (n.1 + 1))).eval (d n)| ∧
      A ≤ |(lineS γ (2 * (n.1 + 1) + 2)).eval (d n)| ∧
      A ≤ |(Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))).eval (d n)|)
    (hup : ∀ n : Fin ℓ,
      |(lineS γ (2 * (n.1 + 1))).eval (d n)| ≤ M ∧
      |(lineS γ (2 * (n.1 + 1) + 2)).eval (d n)| ≤ M ∧
      |(Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))).eval (d n)| ≤ M ∧
      |(lineS γ (2 * (n.1 + 1) + 1)).eval (d n)| ≤ ε ∧
      |MvPolynomial.eval ![γ / 2, d n] (genF γ (2 * (n.1 + 1)))| ≤ M ∧
      |MvPolynomial.eval ![γ / 2, d n] (genG γ (2 * (n.1 + 1)))| ≤ M) :
    2 ^ ℓ * A ^ (3 * ℓ) - ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2) ≤
      |∏ n : Fin ℓ, Matrix.det (polyJacobianEval (genPairMap γ (2 * (n.1 + 1)))
        ![γ / 2, d n])| := by
  let a : Fin ℓ → ℝ := fun n ↦ -2 * (lineS γ (2 * (n.1 + 1) + 2)).eval (d n) *
    (lineS γ (2 * (n.1 + 1))).eval (d n) *
    (Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))).eval (d n)
  let b : Fin ℓ → ℝ := fun n ↦ (lineS γ (2 * (n.1 + 1) + 1)).eval (d n) *
    (MvPolynomial.eval ![γ / 2, d n] (genF γ (2 * (n.1 + 1))) +
      MvPolynomial.eval ![γ / 2, d n] (genG γ (2 * (n.1 + 1))))
  have hM0 : 0 ≤ M := by linarith
  have hdet (n : Fin ℓ) :
      Matrix.det (polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d n]) = a n + b n :=
    L02_genPairMap_det_eval_line γ (by omega : 2 ≤ 2 * (n.1 + 1)) (d n)
  have ha_low : 2 ^ ℓ * A ^ (3 * ℓ) ≤ |∏ n : Fin ℓ, a n| := by
    rw [Finset.abs_prod]
    calc 2 ^ ℓ * A ^ (3 * ℓ) = ∏ _n : Fin ℓ, (2 * A ^ 3) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
            mul_comm 3 ℓ]
      _ ≤ ∏ n : Fin ℓ, |a n| := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun n _ ↦ by
          dsimp [a]; simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : A ^ 3 ≤ |(lineS γ (2 * (n.1 + 1) + 2)).eval (d n)| *
              |(lineS γ (2 * (n.1 + 1))).eval (d n)| *
              |(Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))).eval (d n)| := by
            rw [show A ^ 3 = A * A * A by ring]
            exact mul_le_mul (mul_le_mul (hlow n).2.1 (hlow n).1 hA (abs_nonneg _))
              (hlow n).2.2 hA (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          linarith
  have ha_up (n : Fin ℓ) : |a n| ≤ 2 * M ^ 3 := by
    dsimp [a]; simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |(lineS γ (2 * (n.1 + 1) + 2)).eval (d n)| *
        |(lineS γ (2 * (n.1 + 1))).eval (d n)| *
        |(Polynomial.derivative (lineS γ (2 * (n.1 + 1) + 1))).eval (d n)| ≤ M ^ 3 := by
      rw [show M ^ 3 = M * M * M by ring]
      exact mul_le_mul (mul_le_mul (hup n).2.1 (hup n).1 (abs_nonneg _) hM0)
        (hup n).2.2.1 (abs_nonneg _) (mul_nonneg hM0 hM0)
    linarith
  have hb_up (n : Fin ℓ) : |b n| ≤ ε * (2 * M) := by
    dsimp [b]; rw [abs_mul]
    exact mul_le_mul (hup n).2.2.2.1 ((abs_add_le _ _).trans
      (by linarith [(hup n).2.2.2.2.1, (hup n).2.2.2.2.2])) (abs_nonneg _) (le_of_lt hε.1)
  simp_rw [hdet]
  rw [Finset.prod_add]
  have hmem : Finset.univ ∈ (Finset.univ : Finset (Fin ℓ)).powerset :=
    Finset.mem_powerset.mpr Finset.Subset.rfl
  rw [← Finset.add_sum_erase _ _ hmem, Finset.sdiff_self, Finset.prod_empty, mul_one]
  have htail : |∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.erase Finset.univ,
      (∏ n ∈ S, a n) * ∏ n ∈ Finset.univ \ S, b n| ≤
      ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.erase Finset.univ,
        |(∏ n ∈ S, a n) * ∏ n ∈ Finset.univ \ S, b n| ≤ ε * 2 ^ ℓ * M ^ (3 * ℓ - 2) := by
      intro S hS
      obtain ⟨hSne, hSsub⟩ := Finset.mem_erase.mp hS
      have hSsub' : S ⊆ Finset.univ := Finset.mem_powerset.mp hSsub
      have hk_pos : 1 ≤ (Finset.univ \ S).card := Finset.card_pos.mpr (by
        rw [Finset.sdiff_nonempty]; intro h; exact hSne (Finset.Subset.antisymm hSsub' h))
      have hcard_add : S.card + (Finset.univ \ S).card = ℓ := by
        rw [Finset.card_sdiff_of_subset hSsub', Finset.card_univ, Fintype.card_fin]
        exact Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin ℓ))
      have hεk : ε ^ (Finset.univ \ S).card ≤ ε := by
        simpa using pow_le_pow_of_le_one (le_of_lt hε.1) hε.2 hk_pos
      have hM_exp : M ^ (3 * S.card + (Finset.univ \ S).card) ≤ M ^ (3 * ℓ - 2) :=
        pow_le_pow_right₀ hM (by omega)
      rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
      have haS : ∏ n ∈ S, |a n| ≤ (2 * M ^ 3) ^ S.card :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun n _ ↦ ha_up n)).trans_eq
          (Finset.prod_const _)
      have hbS : ∏ n ∈ Finset.univ \ S, |b n| ≤ (ε * (2 * M)) ^ (Finset.univ \ S).card :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun n _ ↦ hb_up n)).trans_eq
          (Finset.prod_const _)
      calc (∏ n ∈ S, |a n|) * ∏ n ∈ Finset.univ \ S, |b n|
          ≤ (2 * M ^ 3) ^ S.card * (ε * (2 * M)) ^ (Finset.univ \ S).card :=
            mul_le_mul haS hbS (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ = ε ^ (Finset.univ \ S).card * 2 ^ (S.card + (Finset.univ \ S).card) *
              M ^ (3 * S.card + (Finset.univ \ S).card) := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]; ring
        _ ≤ ε * 2 ^ ℓ * M ^ (3 * ℓ - 2) := by
            rw [hcard_add]
            have hε0 : 0 ≤ ε := le_of_lt hε.1
            exact mul_le_mul (mul_le_mul_of_nonneg_right hεk (by positivity)) hM_exp
              (pow_nonneg hM0 _) (mul_nonneg hε0 (by positivity))
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_powerset, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring_nf; rfl
  have hrev := abs_sub_abs_le_abs_sub (∏ n : Fin ℓ, a n)
    (-∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset.erase Finset.univ,
      (∏ n ∈ S, a n) * ∏ n ∈ Finset.univ \ S, b n)
  rw [sub_neg_eq_add, abs_neg] at hrev
  linarith

/-! ### Main general-prior identifiability theorems (`thm:ind-inf-genl` and free-scale) -/

/-- Existence of a point `evalPointOfLine γ d` where `genPoeMap ℓ γ` has nonsingular Jacobian. -/
theorem exists_det_ne_zero_genPoeMap (ℓ : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ d : Fin ℓ → ℝ,
      Matrix.det (polyJacobianEval (genPoeMap ℓ γ) (evalPointOfLine γ d)) ≠ 0 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  obtain ⟨δ, hδ, A, hA, M, hM, hlow_pt, hbound_pt, hup_pt⟩ :=
    exists_perturbation_bounds (ℓ := ℓ) hγ
  have hA0 : 0 ≤ A := le_of_lt hA.1
  have hM0 : 0 ≤ M := by linarith
  let C₁ : ℝ := 2 ^ ℓ * A ^ (2 * ℓ ^ 2 + 3 * ℓ)
  let C₂ : ℝ := 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2) +
    (Nat.factorial (2 * ℓ) : ℝ) * M ^ (2 * ℓ ^ 2 - 1) + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity [hA.1]
  have hC₂ : 0 < C₂ := by
    dsimp [C₂]
    have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  let ε : ℝ := min 1 (C₁ / (2 * C₂))
  have hε : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hεC₂ : ε * C₂ ≤ C₁ / 2 := by
    calc ε * C₂ ≤ (C₁ / (2 * C₂)) * C₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hC₂.le
      _ = C₁ / 2 := by field_simp
  obtain ⟨d, hd_int, hd_pt⟩ := exists_perturbation_points (ℓ := ℓ) hγ hδ hε.1
  have hd_nz : ∀ n k : Fin ℓ, k ∈ genRSet hγ ℓ n →
      (lineS γ (2 * (n.1 + 1) + 1)).eval (d k) ≠ 0 ∧
      (lineS γ (4 * (n.1 + 1) + 2)).eval (d k) ≠ 0 := fun n k hk ↦
    ⟨abs_pos.mp (hd_pt n k hk).1, abs_pos.mp (hd_pt n k hk).2.1⟩
  have hM_line : ∀ r k : Fin ℓ,
      |(lineS γ (2 * (r.1 + 1) + 1)).eval (d k)| ≤ M ∧
      |(lineS γ (4 * (r.1 + 1) + 2)).eval (d k)| ≤ M := fun r k ↦
    ⟨by simpa [show 2 * r.1 + 3 = 2 * (r.1 + 1) + 1 by omega] using
        (hup_pt r k (d k) (hd_int k)).2.1,
      by simpa [show 4 * r.1 + 6 = 4 * (r.1 + 1) + 2 by omega] using
        (hup_pt r k (d k) (hd_int k)).2.2.2.1⟩
  have hM_jac : ∀ r k : Fin ℓ, ∀ a b : Fin 2,
      |polyJacobianEval (genPairMap γ (2 * (r.1 + 1))) ![γ / 2, d k] a b| ≤ M := fun r k a b ↦ by
    have hu := hup_pt r k (d k) (hd_int k)
    rw [polyJacobianEval_apply, genPairMap_apply]
    fin_cases a <;> fin_cases b
    · simpa [show 2 * (r.1 + 1) = 2 * r.1 + 2 by omega] using hu.2.2.2.2.1
    · simpa [show 2 * (r.1 + 1) = 2 * r.1 + 2 by omega] using hu.2.2.2.2.2.1
    · simpa [show 2 * (2 * (r.1 + 1)) + 1 = 4 * r.1 + 5 by omega] using hu.2.2.2.2.2.2.1
    · simpa [show 2 * (2 * (r.1 + 1)) + 1 = 4 * r.1 + 5 by omega] using hu.2.2.2.2.2.2.2.1
  have hB_entry := L04_scaledGenJac_entry_bound hγ (le_of_lt hε.1) hM d hM_line hM_jac hd_nz
    (fun r k hk ↦ ⟨(hd_pt r k hk).2.2.2.2.1, (hd_pt r k hk).2.2.2.2.2⟩)
    (fun r ↦ let h := hd_pt r r (L01_self_mem_RSet hγ r); ⟨le_of_lt h.2.2.1, le_of_lt h.2.2.2.1⟩)
  have hE10 := E10_offRSet_prod_bounds hγ hA hM d fun n k hk ↦
    let hb := hbound_pt n k hk (d k) (hd_int k); let hm := hM_line n k
    ⟨hb.1, hm.1, hb.2, hm.2⟩
  have hL06 := L06_prod_det_J2n_lower_bound hA0 hε hM d
    (fun n ↦ hlow_pt n (d n) (hd_int n))
    fun n ↦
      let hu := hup_pt n n (d n) (hd_int n)
      let hp := hd_pt n n (L01_self_mem_RSet hγ n)
      ⟨by simpa [show 2 * n.1 + 2 = 2 * (n.1 + 1) by omega] using hu.1,
        by simpa [show 2 * n.1 + 4 = 2 * (n.1 + 1) + 2 by omega] using hu.2.2.1,
        by simpa [show 2 * n.1 + 3 = 2 * (n.1 + 1) + 1 by omega] using hu.2.2.2.2.2.2.2.2.2.2,
        le_of_lt hp.2.2.1,
        by simpa [show 2 * n.1 + 2 = 2 * (n.1 + 1) by omega] using hu.2.2.2.2.2.2.2.2.1,
        by simpa [show 2 * n.1 + 2 = 2 * (n.1 + 1) by omega] using hu.2.2.2.2.2.2.2.2.2.1⟩
  let B := scaledGenJac hγ d
  let S_diag := ∑ π ∈ pairPermFinset ℓ,
    ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), B i (π i)
  let S_off := ∑ π ∈ Finset.univ \ pairPermFinset ℓ,
    ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), B i (π i)
  have hdet_split : Matrix.det B = S_diag + S_off := by
    rw [← Matrix.det_transpose B, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ (pairPermFinset ℓ)), add_comm]
  have hS_diag_eq : |S_diag| =
      |∏ n : Fin ℓ, Matrix.det (polyJacobianEval (genPairMap γ (2 * (n.1 + 1))) ![γ / 2, d n])| *
      |∏ n : Fin ℓ, ∏ k ∈ Finset.univ \ genRSet hγ ℓ n,
        ((lineS γ (2 * (n.1 + 1) + 1)).eval (d k) *
          (lineS γ (4 * (n.1 + 1) + 2)).eval (d k))| := by
    dsimp [S_diag]
    rw [sum_pairPermSubgroup_eq hγ d hd_nz, Finset.prod_mul_distrib, abs_mul]
  have hL06_nn : 0 ≤ 2 ^ ℓ * A ^ (3 * ℓ) - ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2) := by
    have hA_le1 : A ^ (2 * ℓ ^ 2 + 3 * ℓ) ≤ A ^ (3 * ℓ) := by
      rw [pow_add]; exact mul_le_of_le_one_left (pow_nonneg hA0 _) (pow_le_one₀ hA0 hA.2)
    have hM_le : M ^ (3 * ℓ - 2) ≤ M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2) :=
      pow_le_pow_right₀ hM (by omega)
    have hterm : ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2) ≤ C₁ / 2 := by
      have h1 : ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2) ≤ ε * C₂ := by
        have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        calc ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2)
            ≤ ε * (2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2)) := by
              rw [mul_assoc ε, mul_assoc ε]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hM_le (by positivity)) hε.1.le
          _ ≤ ε * C₂ := mul_le_mul_of_nonneg_left (by
              dsimp [C₂]; linarith [show 0 ≤ (Nat.factorial (2 * ℓ) : ℝ) * M ^ (2 * ℓ ^ 2 - 1) by
                positivity]) hε.1.le
      linarith
    have hC1_le : C₁ ≤ 2 ^ ℓ * A ^ (3 * ℓ) :=
      mul_le_mul_of_nonneg_left hA_le1 (by positivity)
    linarith
  have hS_diag_low :
      C₁ - ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2) ≤ |S_diag| := by
    have hmul := mul_le_mul hL06 hE10.1 (pow_nonneg hA0 _) (by positivity)
    rw [← hS_diag_eq] at hmul
    have hA_exp : A ^ (2 * ℓ ^ 2 + 3 * ℓ) ≤
        A ^ (3 * ℓ) * A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hA.1.le hA.2 (by omega)
    have hA_le1 : A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card) ≤ M ^ (2 * ℓ ^ 2) :=
      (pow_le_one₀ hA0 hA.2).trans (one_le_pow₀ hM)
    have hM_exp : M ^ (3 * ℓ - 2) * M ^ (2 * ℓ ^ 2) = M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2) := by
      rw [← pow_add, show 3 * ℓ - 2 + 2 * ℓ ^ 2 = 2 * ℓ ^ 2 + 3 * ℓ - 2 by omega]
    have h2 : 0 ≤ ε * 2 ^ ℓ * (2 ^ ℓ - 1) := by
      have : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2); positivity [hε.1]
    calc C₁ - ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2)
        ≤ 2 ^ ℓ * (A ^ (3 * ℓ) * A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card)) -
            ε * 2 ^ ℓ * (2 ^ ℓ - 1) *
              (M ^ (3 * ℓ - 2) * A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card)) := by
          dsimp [C₁]; rw [← hM_exp]
          have h1 := mul_le_mul_of_nonneg_left hA_exp (by positivity : (0 : ℝ) ≤ 2 ^ ℓ)
          have h2' := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA_le1 (pow_nonneg hM0 (3 * ℓ - 2))) h2
          linarith [h1, h2']
      _ = (2 ^ ℓ * A ^ (3 * ℓ) - ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (3 * ℓ - 2)) *
            A ^ (2 * ℓ ^ 2 - 2 * ∑ n : Fin ℓ, (genRSet hγ ℓ n).card) := by ring
      _ ≤ |S_diag| := hmul
  have hS_off_up : |S_off| ≤ ε * (Nat.factorial (2 * ℓ) : ℝ) * M ^ (2 * ℓ ^ 2 - 1) := by
    have hterm : ∀ π ∈ Finset.univ \ pairPermFinset ℓ,
        |((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (2 * ℓ), B i (π i)| ≤
          ε * M ^ (2 * ℓ ^ 2 - 1) := fun π hπ ↦
      L05_offDiag_perm_bound hγ hε.1.le hε.2 hM B hB_entry
        ((mem_pairPermFinset_iff π).not.mp (Finset.mem_sdiff.mp hπ).2)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ \ pairPermFinset ℓ).card : ℝ) ≤ (Nat.factorial (2 * ℓ) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq
        (by rw [Fintype.card_perm, Fintype.card_fin])
    calc ((Finset.univ \ pairPermFinset ℓ).card : ℝ) * (ε * M ^ (2 * ℓ ^ 2 - 1))
        ≤ (Nat.factorial (2 * ℓ) : ℝ) * (ε * M ^ (2 * ℓ ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hε.1.le (pow_nonneg hM0 _))
      _ = ε * (Nat.factorial (2 * ℓ) : ℝ) * M ^ (2 * ℓ ^ 2 - 1) := by ring
  have hdet_pos : 0 < |Matrix.det B| := by
    have htri := abs_sub_abs_le_abs_sub S_diag (-S_off)
    rw [sub_neg_eq_add, abs_neg, ← hdet_split] at htri
    have hC₂_eq : ε * C₂ = ε * 2 ^ ℓ * (2 ^ ℓ - 1) * M ^ (2 * ℓ ^ 2 + 3 * ℓ - 2) +
        ε * (Nat.factorial (2 * ℓ) : ℝ) * M ^ (2 * ℓ ^ 2 - 1) + ε := by
      dsimp [C₂]; ring
    have hsum : C₁ / 2 ≤ |S_diag| - |S_off| := by
      have : C₁ - ε * C₂ ≤ |S_diag| - |S_off| := by
        linarith [hS_diag_low, hS_off_up, hC₂_eq, hε.1]
      linarith
    linarith
  exact ⟨d, (scaledGenJac_det_ne_zero_iff hγ d hd_nz).mp (abs_pos.mp hdet_pos)⟩

/-- Theorem `thm:ind-inf-genl` (single point): for $\gamma > 0$, `polyMapEval (genPoeMap ℓ γ)` is
locally identifiable at some point of $\mathbb{R}^{2\ell}$. -/
theorem thm_ind_inf_genl_at_point (ℓ : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ z₀ : Fin (2 * ℓ) → ℝ, LocallyIdentifiableAt (polyMapEval (genPoeMap ℓ γ)) z₀ := by
  obtain ⟨d, hd⟩ := exists_det_ne_zero_genPoeMap ℓ hγ
  exact ⟨evalPointOfLine γ d, locallyIdentifiableAt_polyMapEval_of_det_ne_zero _ _ hd⟩

/-- Theorem `thm:ind-inf-genl`: for $\gamma > 0$, the moment map
$(\mathbf{x}_1, \mathbf{y}_1, \dots, \mathbf{x}_\ell, \mathbf{y}_\ell) \mapsto
(q_2, q_5, \dots, q_{2\ell}, q_{4\ell+1})$ is Lebesgue-a.e. locally identifiable. -/
theorem thm_ind_inf_genl (ℓ : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ z ∂(volume : Measure (Fin (2 * ℓ) → ℝ)),
      LocallyIdentifiableAt (polyMapEval (genPoeMap ℓ γ)) z :=
  ae_locallyIdentifiableAt_polyMapEval_of_exists_det_ne_zero _
    (let ⟨d, hd⟩ := exists_det_ne_zero_genPoeMap ℓ hγ; ⟨evalPointOfLine γ d, hd⟩)

/-- Three-term recurrence polynomial in variables $(\gamma, \mathbf{x}_j, \mathbf{y}_j)$
for the free-scale moment map. -/
def genRecMvPoly {ℓ : ℕ} (G X Y : MvPolynomial (Fin (2 * ℓ + 1)) ℝ) :
    ℕ → MvPolynomial (Fin (2 * ℓ + 1)) ℝ
  | 0 => 1
  | 1 => G
  | n + 2 => 2 * X * genRecMvPoly G X Y (n + 1) - (X ^ 2 - Y) * genRecMvPoly G X Y n

/-- Evaluating `genRecMvPoly` at `(γ, x₁, y₁, ..., x_ℓ, y_ℓ)` matches `genR γ n`. -/
theorem eval_genRecMvPoly {ℓ : ℕ} (z : Fin (2 * ℓ + 1) → ℝ) (j : Fin ℓ) (n : ℕ) :
    MvPolynomial.eval z (genRecMvPoly (MvPolynomial.X 0)
      (MvPolynomial.X (Fin.succ ⟨2 * j.1, by omega⟩))
      (MvPolynomial.X (Fin.succ ⟨2 * j.1 + 1, by omega⟩)) n) =
      MvPolynomial.eval ![z (Fin.succ ⟨2 * j.1, by omega⟩),
        z (Fin.succ ⟨2 * j.1 + 1, by omega⟩)] (genR (z 0) n) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases n with _ | _ | n
  · simp [genRecMvPoly]
  · simp [genRecMvPoly]
  · rw [genRecMvPoly, genR_succ_succ]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [ih (n + 1) (by omega), ih n (by omega)]
    simp

/-- Free-scale general-prior moment map
$(\gamma, \mathbf{x}_1, \mathbf{y}_1, \dots, \mathbf{x}_\ell, \mathbf{y}_\ell) \mapsto
(q_1, q_2, q_5, \dots, q_{2\ell}, q_{4\ell+1})$. -/
def freeScaleGenPoeMap (ℓ : ℕ) : Fin (2 * ℓ + 1) → MvPolynomial (Fin (2 * ℓ + 1)) ℝ :=
  Fin.cases (∏ _j : Fin ℓ, MvPolynomial.X 0)
    (fun i ↦ ∏ j : Fin ℓ, genRecMvPoly (MvPolynomial.X 0)
      (MvPolynomial.X (Fin.succ ⟨2 * j.1, by omega⟩))
      (MvPolynomial.X (Fin.succ ⟨2 * j.1 + 1, by omega⟩))
      (if i.1 % 2 = 0 then 2 * (i.1 / 2 + 1) else 4 * (i.1 / 2 + 1) + 1))

/-- Evaluating `genPoeMap ℓ γ` at the transformed PoE parameters equals the observable moments
`generalMoment α π`. -/
theorem genPoeMap_eq_generalMoment {ℓ : ℕ} {α : Fin ℓ → Bool → ℝ} {π : Fin ℓ → ℝ} {γ : ℝ}
    (hγ : ∀ j, singleGeneralMoment (α j false) (α j true) (π j) 1 = γ) :
    let z : Fin (2 * ℓ) → ℝ := fun k ↦
      genParamsOfModel γ (α ⟨k.1 / 2, by omega⟩ false) (α ⟨k.1 / 2, by omega⟩ true)
        (π ⟨k.1 / 2, by omega⟩) ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩
    ∀ i : Fin (2 * ℓ), polyMapEval (genPoeMap ℓ γ) z i =
      generalMoment α π (if i.1 % 2 = 0 then 2 * (i.1 / 2 + 1) else 4 * (i.1 / 2 + 1) + 1) := by
  intro z i
  rw [polyMapEval_apply, genPoeMap_apply, map_prod, generalMoment_eq_prod_genR hγ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hv : ![z ⟨2 * j.1, by omega⟩, z ⟨2 * j.1 + 1, by omega⟩] =
      genParamsOfModel γ (α j false) (α j true) (π j) := by
    ext a; fin_cases a <;> simp [z, Nat.mul_div_right _ (by decide : 0 < 2),
      show (2 * j.1 + 1) / 2 = j.1 by omega, show (2 * j.1 + 1) % 2 = 1 by omega]
  rw [eval_pairEmbed, hv]

/-- Evaluating `freeScaleGenPoeMap ℓ` at `(γ, z)` equals `(q_1, q_2, q_5, ..., q_{4ℓ+1})` for
PoE parameters normalized to `q_1^{1/\ell} = γ`. -/
theorem freeScaleGenPoeMap_eq_generalMoment {ℓ : ℕ} {α : Fin ℓ → Bool → ℝ} {π : Fin ℓ → ℝ} {γ : ℝ}
    (hγ : ∀ j, singleGeneralMoment (α j false) (α j true) (π j) 1 = γ) :
    let z : Fin (2 * ℓ) → ℝ := fun k ↦
      genParamsOfModel γ (α ⟨k.1 / 2, by omega⟩ false) (α ⟨k.1 / 2, by omega⟩ true)
        (π ⟨k.1 / 2, by omega⟩) ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩
    polyMapEval (freeScaleGenPoeMap ℓ) (Fin.cons γ z) 0 = generalMoment α π 1 ∧
      ∀ i : Fin (2 * ℓ), polyMapEval (freeScaleGenPoeMap ℓ) (Fin.cons γ z) (Fin.succ i) =
        generalMoment α π (if i.1 % 2 = 0 then 2 * (i.1 / 2 + 1) else 4 * (i.1 / 2 + 1) + 1) := by
  intro z
  constructor
  · rw [polyMapEval_apply, freeScaleGenPoeMap, Fin.cases_zero, map_prod, generalMoment_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [MvPolynomial.eval_X, Fin.cons_zero]
    exact (hγ j).symm
  · intro i
    rw [← genPoeMap_eq_generalMoment hγ i, polyMapEval_apply, polyMapEval_apply,
      freeScaleGenPoeMap, Fin.cases_succ, genPoeMap_apply, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [eval_genRecMvPoly, eval_pairEmbed, Fin.cons_zero, Fin.cons_succ, Fin.cons_succ]

/-- Free-scale general-prior identifiability: for $\ell \ge 1$, the map
$(\gamma, \mathbf{x}_1, \mathbf{y}_1, \dots, \mathbf{x}_\ell, \mathbf{y}_\ell) \mapsto
(q_1, q_2, q_5, \dots, q_{2\ell}, q_{4\ell+1})$ is Lebesgue-a.e. locally identifiable. -/
theorem thm_ind_inf_genl_free_scale {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ᵐ x ∂(volume : Measure (Fin (2 * ℓ + 1) → ℝ)),
      LocallyIdentifiableAt (polyMapEval (freeScaleGenPoeMap ℓ)) x := by
  obtain ⟨d, hd⟩ := exists_det_ne_zero_genPoeMap ℓ one_pos
  let y₀ : Fin (2 * ℓ) → ℝ := evalPointOfLine 1 d
  let x₀ : Fin (2 * ℓ + 1) → ℝ := Fin.cons 1 y₀
  let φ : MvPolynomial (Fin (2 * ℓ + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (2 * ℓ)) ℝ :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.C 1) MvPolynomial.X)
  have hφ_rec (j : Fin ℓ) (n : ℕ) :
      φ (genRecMvPoly (MvPolynomial.X 0)
        (MvPolynomial.X (Fin.succ ⟨2 * j.1, by omega⟩))
        (MvPolynomial.X (Fin.succ ⟨2 * j.1 + 1, by omega⟩)) n) = pairEmbed j (genR 1 n) := by
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | n
    · rw [pairEmbed_def]; simp [genRecMvPoly]
    · rw [pairEmbed_def]; simp [genRecMvPoly, φ]
    · simp only [genRecMvPoly, genR_succ_succ, map_sub, map_mul, map_pow, map_ofNat]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      simp only [φ, MvPolynomial.aeval_X]
      simp_rw [Fin.cons_succ]
      rw [pairEmbed_def]; simp
  have hφ_eval (Q : MvPolynomial (Fin (2 * ℓ + 1)) ℝ) :
      MvPolynomial.eval y₀ (φ Q) = MvPolynomial.eval x₀ Q := by
    induction Q using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ hP hQ => simp [map_add, hP, hQ]
    | mul_X _ k hP =>
      simp only [map_mul, hP, MvPolynomial.eval_X]
      exact Fin.cases (by simp [φ, x₀]) (fun _ ↦ by simp [φ, x₀]) k
  have hsub : (polyJacobianEval (freeScaleGenPoeMap ℓ) x₀).submatrix Fin.succ Fin.succ =
      polyJacobianEval (genPoeMap ℓ 1) y₀ := by
    ext i j
    have hpd : MvPolynomial.pderiv j (φ (freeScaleGenPoeMap ℓ (Fin.succ i))) =
        φ (MvPolynomial.pderiv (Fin.succ j) (freeScaleGenPoeMap ℓ (Fin.succ i))) := by
      rw [MvPolynomial.pderiv_aeval, Fin.sum_univ_succ]
      simp [φ, MvPolynomial.pderiv_X, Pi.single_apply]
    have hq : φ (freeScaleGenPoeMap ℓ (Fin.succ i)) = genPoeMap ℓ 1 i := by
      rw [freeScaleGenPoeMap, Fin.cases_succ, map_prod, genPoeMap_apply]
      exact Finset.prod_congr rfl fun k _ ↦ hφ_rec k _
    rw [Matrix.submatrix_apply, polyJacobianEval_apply, polyJacobianEval_apply, ← hφ_eval,
      ← hpd, hq]
  have hpoly0 : freeScaleGenPoeMap ℓ 0 = (MvPolynomial.X 0) ^ ℓ := by
    rw [freeScaleGenPoeMap, Fin.cases_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrow0 (j : Fin (2 * ℓ)) :
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (Fin.succ j) (freeScaleGenPoeMap ℓ 0)) = 0 := by
    simp [hpoly0, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j).symm]
  have h00 : MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 (freeScaleGenPoeMap ℓ 0)) ≠ 0 := by
    rw [hpoly0, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    simp only [map_mul, map_natCast, map_pow, MvPolynomial.eval_X, x₀, Fin.cons_zero, one_pow,
      mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdet_ne : Matrix.det (polyJacobianEval (freeScaleGenPoeMap ℓ) x₀) ≠ 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [polyJacobianEval_apply, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
      Fin.val_succ, hrow0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    change MvPolynomial.eval x₀ (MvPolynomial.pderiv 0 (freeScaleGenPoeMap ℓ 0)) *
      Matrix.det ((polyJacobianEval (freeScaleGenPoeMap ℓ) x₀).submatrix Fin.succ Fin.succ) ≠ 0
    rw [hsub]; exact mul_ne_zero h00 hd
  exact ae_locallyIdentifiableAt_polyMapEval_of_exists_det_ne_zero _ ⟨x₀, hdet_ne⟩

end Papers.arxiv_2310_09397

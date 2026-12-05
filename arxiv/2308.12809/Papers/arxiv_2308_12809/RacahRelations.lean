module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
import Papers.arxiv_2308_12809.RacahAlgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Racah Algebra Relations and Special Racah Identity in `U(sl₃)`

This module formalizes the Racah algebra commutation relations and special Racah identity in
`U(sl₃(K))` over arbitrary fields `K` of characteristic zero:
- Central elements `a`, `b±` (both the repaired formulas and counterexamples to the printed `b±`
  with swapped `(y ∓ h)` final factor), and the Casimir element `Γ`,
- Triple-product expansion of `K = [J, J̄]` and centrality of `C₂, C₃` in `U(sl₃)`,
- Action of the rotation automorphism `Ψ_T` on `J`, `y`, and `h` (`Ψ_T(h) = -h`),
- Racah commutation relations `[J, K]` and `[K, J̄]`, and mutual commutativity of the Racah
  central elements with `J`, `J̄`, `K` and with each other.
-/

namespace Papers.arxiv_2308_12809

open scoped BigOperators Matrix

public section
noncomputable section

/-! ### Racah Algebra Central Elements and Casimir Element `Γ` -/

/-- Racah central parameter `a = h² + 3y² + C₂` in `U(sl₃(K))`. -/
def racahA (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  uh K ^ 2 + (3 : K) • uy K ^ 2 + uC2 K

theorem racahA_def (K : Type*) [Field K] [CharZero K] :
    racahA K = uh K ^ 2 + (3 : K) • uy K ^ 2 + uC2 K := by rfl

/-- Repaired Racah central parameter `b⁺` with final factor `(y + h)`. -/
def racahBPlus (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  ((3 : K) • uy K - uh K) *
    ((4 : K)⁻¹ • ((2 - uy K - uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
      (8 : K)⁻¹ • ((uy K - 2 + uh K) * (uy K + 2 + uh K) * (uy K + uh K)))

theorem racahBPlus_def (K : Type*) [Field K] [CharZero K] :
    racahBPlus K = ((3 : K) • uy K - uh K) *
      ((4 : K)⁻¹ • ((2 - uy K - uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
        (8 : K)⁻¹ • ((uy K - 2 + uh K) * (uy K + 2 + uh K) * (uy K + uh K))) := by rfl

/-- Repaired Racah central parameter `b⁻` with final factor `(y - h)`. -/
def racahBMinus (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  ((3 : K) • uy K + uh K) *
    ((4 : K)⁻¹ • ((2 - uy K + uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
      (8 : K)⁻¹ • ((uy K - 2 - uh K) * (uy K + 2 - uh K) * (uy K - uh K)))

theorem racahBMinus_def (K : Type*) [Field K] [CharZero K] :
    racahBMinus K = ((3 : K) • uy K + uh K) *
      ((4 : K)⁻¹ • ((2 - uy K + uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
        (8 : K)⁻¹ • ((uy K - 2 - uh K) * (uy K + 2 - uh K) * (uy K - uh K))) := by rfl

/-- Paper's printed formula for `b⁺` with `(y - h)` as final factor. -/
def racahBPlusPaper (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  ((3 : K) • uy K - uh K) *
    ((4 : K)⁻¹ • ((2 - uy K - uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
      (8 : K)⁻¹ • ((uy K - 2 + uh K) * (uy K + 2 + uh K) * (uy K - uh K)))

theorem racahBPlusPaper_def (K : Type*) [Field K] [CharZero K] :
    racahBPlusPaper K = ((3 : K) • uy K - uh K) *
      ((4 : K)⁻¹ • ((2 - uy K - uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
        (8 : K)⁻¹ • ((uy K - 2 + uh K) * (uy K + 2 + uh K) * (uy K - uh K))) := by rfl

/-- Paper's printed formula for `b⁻` with `(y + h)` as final factor. -/
def racahBMinusPaper (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  ((3 : K) • uy K + uh K) *
    ((4 : K)⁻¹ • ((2 - uy K + uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
      (8 : K)⁻¹ • ((uy K - 2 - uh K) * (uy K + 2 - uh K) * (uy K + uh K)))

theorem racahBMinusPaper_def (K : Type*) [Field K] [CharZero K] :
    racahBMinusPaper K = ((3 : K) • uy K + uh K) *
      ((4 : K)⁻¹ • ((2 - uy K + uh K) * uC2 K) - (3 : K)⁻¹ • uC3 K +
        (8 : K)⁻¹ • ((uy K - 2 - uh K) * (uy K + 2 - uh K) * (uy K + uh K))) := by rfl

/-- Central Casimir element `Γ` of the Racah algebra. -/
def racahGamma (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (2 : K) • (uJ K ^ 2 * uJbar K + uJbar K * uJ K ^ 2) +
    (2 : K) • (uJ K * uJbar K ^ 2 + uJbar K ^ 2 * uJ K) -
    uK K ^ 2 - (4 : K) • (uJ K + uJbar K) ^ 2 -
    racahA K * (uJ K * uJbar K + uJbar K * uJ K) +
    (2 : K) • (racahBMinus K + racahA K) * uJ K +
    (2 : K) • (racahBPlus K + racahA K) * uJbar K

theorem racahGamma_def (K : Type*) [Field K] [CharZero K] :
    racahGamma K = (2 : K) • (uJ K ^ 2 * uJbar K + uJbar K * uJ K ^ 2) +
      (2 : K) • (uJ K * uJbar K ^ 2 + uJbar K ^ 2 * uJ K) -
      uK K ^ 2 - (4 : K) • (uJ K + uJbar K) ^ 2 -
      racahA K * (uJ K * uJbar K + uJbar K * uJ K) +
      (2 : K) • (racahBMinus K + racahA K) * uJ K +
      (2 : K) • (racahBPlus K + racahA K) * uJbar K := by rfl

/-- Right-hand side of the special Racah relation for `Γ` in terms of `h, y, C₂, C₃`. -/
def racahGammaRHS (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (2 : K)⁻¹ • (uy K ^ 2 + uh K ^ 2) ^ 2 * (1 - uC2 K) -
    (8 : K)⁻¹ • (uh K ^ 2 - uy K ^ 2) ^ 3 +
    (2 : K) • (uh K ^ 2 * uy K ^ 2) -
    ((3 : K)⁻¹ • uC3 K + (2 : K) • uy K + uy K * uC2 K) *
      ((3 : K)⁻¹ • uC3 K + (2 : K) • uy K + uy K * uC2 K - uC2 K) -
    (6 : K)⁻¹ • uy K * ((3 : K) • uh K ^ 2 - (11 : K) • uy K ^ 2) *
      ((3 : K) • uC2 K - (2 : K) • uC3 K) +
    (8 : K)⁻¹ • uC2 K * (uh K ^ 2 + (3 : K) • uy K ^ 2) *
      ((5 : K) • uh K ^ 2 - uy K ^ 2 + 4)

theorem racahGammaRHS_def (K : Type*) [Field K] [CharZero K] :
    racahGammaRHS K = (2 : K)⁻¹ • (uy K ^ 2 + uh K ^ 2) ^ 2 * (1 - uC2 K) -
      (8 : K)⁻¹ • (uh K ^ 2 - uy K ^ 2) ^ 3 +
      (2 : K) • (uh K ^ 2 * uy K ^ 2) -
      ((3 : K)⁻¹ • uC3 K + (2 : K) • uy K + uy K * uC2 K) *
        ((3 : K)⁻¹ • uC3 K + (2 : K) • uy K + uy K * uC2 K - uC2 K) -
      (6 : K)⁻¹ • uy K * ((3 : K) • uh K ^ 2 - (11 : K) • uy K ^ 2) *
        ((3 : K) • uC2 K - (2 : K) • uC3 K) +
      (8 : K)⁻¹ • uC2 K * (uh K ^ 2 + (3 : K) • uy K ^ 2) *
        ((5 : K) • uh K ^ 2 - uy K ^ 2 + 4) := by rfl

/-! ### Centrality of `C₂, C₃` -/

private lemma sl3E_val_local (K : Type*) [Field K] [CharZero K] (i j : Fin 3) :
    (sl3E K i j).1 = Matrix.single i j (1 : K) -
      if i = j then (3 : K)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K) else 0 := by
  rw [sl3E_val]; split_ifs with h
  · subst h; simp
  · simp

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma sl3E_bracket_local (K : Type*) [Field K] [CharZero K] (i j k l : Fin 3) :
    ⁅sl3E K i j, sl3E K k l⁆ =
      (if j = k then sl3E K i l else 0) - (if i = l then sl3E K k j else 0) := by
  apply Subtype.ext
  change (sl3E K i j).1 * (sl3E K k l).1 - (sl3E K k l).1 * (sl3E K i j).1 =
    ((if j = k then sl3E K i l else 0) - (if i = l then sl3E K k j else 0)).1
  rw [sl3E_val_local, sl3E_val_local]
  have hLHS :
      (Matrix.single i j (1 : K) - if i = j then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) *
      (Matrix.single k l (1 : K) - if k = l then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) -
      (Matrix.single k l (1 : K) - if k = l then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) *
      (Matrix.single i j (1 : K) - if i = j then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) =
      Matrix.single i j (1 : K) * Matrix.single k l (1 : K) -
        Matrix.single k l (1 : K) * Matrix.single i j (1 : K) := by
    split_ifs <;> simp only [sub_zero, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] <;> abel
  rw [hLHS]; ext a b
  have hsmul : ∀ p q r s : Fin 3, (Matrix.single p q (1 : K) * Matrix.single r s (1 : K)) a b =
      if q = r then Matrix.single p s (1 : K) a b else 0 := fun p q r s => by
    rw [Matrix.mul_apply]; by_cases hqr : q = r
    · subst hqr; rw [Finset.sum_eq_single q]
      · simp [Matrix.single_apply]; split_ifs <;> simp_all
      · intro x _ hx; simp [Ne.symm hx]
      · exact fun h => absurd (Finset.mem_univ q) h
    · simp only [hqr, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hxq : x = q
        · subst hxq; simp [Matrix.single_apply, Ne.symm hqr]
        · simp [Matrix.single_apply, Ne.symm hxq]
  simp only [Matrix.sub_apply, hsmul]
  by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [hjk, hil, sl3E_val_local, eq_comm]

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma sl3_eq_sum_sl3E_local (K : Type*) [Field K] [CharZero K] (X : Sl3 K) :
    X = ∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • sl3E K i j := by
  apply Subtype.ext; have htr : Matrix.trace X.1 = 0 := X.2
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • sl3E K i j).1 =
      ∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • (sl3E K i j).1 := by
    simp only [Submodule.coe_sum (LieAlgebra.SpecialLinear.sl (Fin 3) K).toSubmodule]; rfl
  rw [hsum]; ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sl3E_val_local]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single_apply] <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr <;>
    linear_combination (3 : K)⁻¹ * htr

/-- Commutation relation `[e_{ij}, e_{kl}] = δ_{jk} e_{il} - δ_{il} e_{kj}` in `U(sl₃(K))`. -/
theorem uE_comm (K : Type*) [Field K] [CharZero K] (i j k l : Fin 3) :
    uE K i j * uE K k l - uE K k l * uE K i j =
      (if j = k then uE K i l else 0) - (if i = l then uE K k j else 0) := by
  have h := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie (R := K) (L := Sl3 K)
    (AlgHom.id K (Usl3 K)) (sl3E K i j) (sl3E K k l)
  simp only [AlgHom.id_apply, ← uE_def] at h
  rw [h, sl3E_bracket_local, map_sub]
  congr 1 <;> split_ifs <;> simp [uE_def]

theorem uC2_comm_uE (K : Type*) [Field K] [CharZero K] (a b : Fin 3) :
    uC2 K * uE K a b = uE K a b * uC2 K := by
  simp only [uC2_def]; refine sub_eq_zero.mp ?_
  calc _ = ∑ i : Fin 3, ∑ j : Fin 3,
            (uE K i j * (uE K j i * uE K a b - uE K a b * uE K j i) +
              (uE K i j * uE K a b - uE K a b * uE K i j) * uE K j i) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by noncomm_ring
    _ = 0 := by
          simp_rw [uE_comm]; simp only [mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
            Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel

theorem uC3_comm_uE (K : Type*) [Field K] [CharZero K] (a b : Fin 3) :
    uC3 K * uE K a b = uE K a b * uC3 K := by
  simp only [uC3_def]; refine sub_eq_zero.mp ?_
  calc _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (uE K i j * uE K j k * (uE K k i * uE K a b - uE K a b * uE K k i) +
            uE K i j * (uE K j k * uE K a b - uE K a b * uE K j k) * uE K k i +
            (uE K i j * uE K a b - uE K a b * uE K i j) * uE K j k * uE K k i) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by noncomm_ring
    _ = 0 := by
          simp_rw [uE_comm]; simp only [mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
            Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel

private lemma mem_center_of_comm_uE (K : Type*) [Field K] [CharZero K] {u : Usl3 K}
    (hu : ∀ i j : Fin 3, u * uE K i j = uE K i j * u) :
    u ∈ Subalgebra.center K (Usl3 K) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro x
  rw [sl3_eq_sum_sl3E_local K x, Ring.lie_def]
  simp only [map_sum, map_smul, ← uE_def, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hu i j, sub_self]

/-- Quadratic Casimir `C₂` lies in the center of `U(sl₃(K))`. -/
theorem uC2_mem_center (K : Type*) [Field K] [CharZero K] :
    uC2 K ∈ Subalgebra.center K (Usl3 K) :=
  mem_center_of_comm_uE K (uC2_comm_uE K)

/-- Cubic Casimir `C₃` lies in the center of `U(sl₃(K))`. -/
theorem uC3_mem_center (K : Type*) [Field K] [CharZero K] :
    uC3 K ∈ Subalgebra.center K (Usl3 K) :=
  mem_center_of_comm_uE K (uC3_comm_uE K)

/-! ### Action of the Rotation Automorphism `Ψ_T` on `J, y, h` -/

private lemma psi_rotT_uE_00 (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uE ℝ 0 0) = uE ℝ 0 0 := by
  rw [hψ]; simp [Fin.sum_univ_three, rotT_val, rotTMat_def]

private lemma psi_rotT_uE_11 (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uE ℝ 1 1) = uE ℝ 2 2 := by
  rw [hψ]; simp [Fin.sum_univ_three, rotT_val, rotTMat_def]

private lemma psi_rotT_uE_22 (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uE ℝ 2 2) = uE ℝ 1 1 := by
  rw [hψ]; simp [Fin.sum_univ_three, rotT_val, rotTMat_def]

private lemma psi_rotT_uE_10 (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uE ℝ 1 0) = -uE ℝ 2 0 := by
  rw [hψ]; simp [Fin.sum_univ_three, rotT_val, rotTMat_def]

private lemma psi_rotT_uE_01 (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uE ℝ 0 1) = -uE ℝ 0 2 := by
  rw [hψ]; simp [Fin.sum_univ_three, rotT_val, rotTMat_def]

/-- Action of `Ψ_T` on `J`: `Ψ_T(J) = J̄`. -/
theorem psi_rotT_uJ (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uJ ℝ) = uJbar ℝ := by
  rw [uJ_def, uH_def, uJbar_def]
  simp only [map_add, map_smul, map_pow, map_sub, map_mul,
    psi_rotT_uE_00 ψ hψ, psi_rotT_uE_11 ψ hψ, psi_rotT_uE_10 ψ hψ, psi_rotT_uE_01 ψ hψ,
    neg_mul_neg]

/-- Action of `Ψ_T` on `y`: `Ψ_T(y) = y`. -/
theorem psi_rotT_uy (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uy ℝ) = uy ℝ := by
  rw [uy_def]
  simp only [map_smul, map_sub,
    psi_rotT_uE_00 ψ hψ, psi_rotT_uE_11 ψ hψ, psi_rotT_uE_22 ψ hψ]
  congr 1; abel

/-- Action of `Ψ_T` on `h`: `Ψ_T(h) = -h` (correcting the prose remark that `h` is fixed). -/
theorem psi_rotT_uh (ψ : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ)
    (hψ : ∀ i j : Fin 3, ψ (uE ℝ i j) =
      ∑ k : Fin 3, ∑ l : Fin 3, (rotT.1 k i * rotT.1 l j) • uE ℝ k l) :
    ψ (uh ℝ) = -uh ℝ := by
  rw [uh_def, uH2_def]
  simp only [map_smul, map_sub, psi_rotT_uE_11 ψ hψ, psi_rotT_uE_22 ψ hψ, ← smul_neg, neg_sub]

/-! ### `ScaledPBW` Canonical Reduction and Exact PBW Algebra Helpers -/

private def pbwGcd (g : ℕ) : PBWPoly → ℕ
  | [] => g
  | (_, c) :: ps => pbwGcd (Nat.gcd g c.natAbs) ps

private lemma pbwGcd_dvd (g : ℕ) (p : PBWPoly) : pbwGcd g p ∣ g := by
  induction p generalizing g with
  | nil => exact dvd_rfl
  | cons x ps ih => exact dvd_trans (ih (Nat.gcd g x.2.natAbs)) (Nat.gcd_dvd_left g x.2.natAbs)

private lemma pbwGcd_pos {g : ℕ} (hg : 0 < g) (p : PBWPoly) : 0 < pbwGcd g p := by
  induction p generalizing g with
  | nil => exact hg
  | cons x ps ih => exact ih (Nat.gcd_pos_of_pos_left x.2.natAbs hg)

private lemma pbwGcd_dvd_list (g : ℕ) (p : PBWPoly) :
    ∀ x ∈ p, (pbwGcd g p : ℤ) ∣ x.2 := by
  induction p generalizing g with
  | nil => intro x hx; cases hx
  | cons y ps ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hxy | hmem
    · rw [hxy]
      exact Int.natCast_dvd.mpr
        (dvd_trans (pbwGcd_dvd (Nat.gcd g y.2.natAbs) ps) (Nat.gcd_dvd_right g y.2.natAbs))
    · exact ih (Nat.gcd g y.2.natAbs) x hmem

private def scaledCanon (s : ScaledPBW) : ScaledPBW :=
  let g := pbwGcd s.2.1 s.1
  (s.1.map fun (m, c) => (m, c / (g : ℤ)),
    ⟨s.2.1 / g, Nat.div_pos (Nat.le_of_dvd s.2.2 (pbwGcd_dvd s.2.1 s.1))
      (pbwGcd_pos s.2.2 s.1)⟩)

private lemma evalScaled_scaledCanon (K : Type*) [Field K] [CharZero K] (s : ScaledPBW) :
    evalScaled K (scaledCanon s) = evalScaled K s := by
  refine evalScaled_eq_of_eq K ?_
  set g := pbwGcd s.2.1 s.1
  have hdvd_s2 : g ∣ s.2.1 := pbwGcd_dvd s.2.1 s.1
  have hd_ne : (((scaledCanon s).2 : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (scaledCanon s).2.ne_zero
  have hs2_ne : (s.2 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr s.2.ne_zero
  have hm : (s.2 : ℤ) = ((s.2.1 / g : ℕ) : ℤ) * (g : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd_s2).symm
  simp only [pbwScale_def, hs2_ne, hd_ne, ↓reduceIte]
  simp only [scaledCanon, PNat.mk_coe, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  rcases x with ⟨m, c⟩
  have hcx : (g : ℤ) ∣ c := pbwGcd_dvd_list s.2.1 s.1 (m, c) hx
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [hm]
  calc (((s.2.1 / g : ℕ) : ℤ) * (g : ℤ)) * (c / (g : ℤ))
      = ((s.2.1 / g : ℕ) : ℤ) * ((g : ℤ) * (c / (g : ℤ))) := by ring
    _ = ((s.2.1 / g : ℕ) : ℤ) * c := by rw [Int.mul_ediv_cancel' hcx]

private def sInt (n : ℤ) : ScaledPBW := scaledCanon (scaledSmulRat n 1 ([([], 1)], 1))
private def sChev (i : Fin 8) : ScaledPBW := ([([i], 1)], 1)
private def sAdd (a b : ScaledPBW) : ScaledPBW := scaledCanon (scaledAdd a b)
private def sSub (a b : ScaledPBW) : ScaledPBW := scaledCanon (scaledSub a b)
private def sMul (a b : ScaledPBW) : ScaledPBW := scaledCanon (scaledMul a b)
private def sRat (n : ℤ) (d : ℕ+) (a : ScaledPBW) : ScaledPBW :=
  scaledCanon (scaledSmulRat n d a)
private def sSq (a : ScaledPBW) : ScaledPBW := sMul a a
private def sCube (a : ScaledPBW) : ScaledPBW := sMul a (sSq a)
private def sSum3 (f : Fin 3 → ScaledPBW) : ScaledPBW := sAdd (f 0) (sAdd (f 1) (f 2))

private lemma evalScaled_sChev (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    evalScaled K (sChev i) = uChev K i := evalScaled_uChev K i

private lemma evalScaled_sInt (K : Type*) [Field K] [CharZero K] (n : ℤ) :
    evalScaled K (sInt n) = (n : Usl3 K) := by
  rw [sInt, evalScaled_scaledCanon, evalScaled_scaledSmulRat, evalScaled_one]
  simp [Algebra.smul_def]

private lemma evalScaled_sAdd (K : Type*) [Field K] [CharZero K] (a b : ScaledPBW) :
    evalScaled K (sAdd a b) = evalScaled K a + evalScaled K b := by
  rw [sAdd, evalScaled_scaledCanon, evalScaled_scaledAdd]

private lemma evalScaled_sSub (K : Type*) [Field K] [CharZero K] (a b : ScaledPBW) :
    evalScaled K (sSub a b) = evalScaled K a - evalScaled K b := by
  rw [sSub, evalScaled_scaledCanon, evalScaled_scaledSub]

private lemma evalScaled_sMul (K : Type*) [Field K] [CharZero K] (a b : ScaledPBW) :
    evalScaled K (sMul a b) = evalScaled K a * evalScaled K b := by
  rw [sMul, evalScaled_scaledCanon, evalScaled_scaledMul]

private lemma evalScaled_sRat (K : Type*) [Field K] [CharZero K]
    (n : ℤ) (d : ℕ+) (a : ScaledPBW) :
    evalScaled K (sRat n d a) = ((n : K) / ((d : ℕ) : K)) • evalScaled K a := by
  rw [sRat, evalScaled_scaledCanon, evalScaled_scaledSmulRat]

private lemma evalScaled_invSmul (K : Type*) [Field K] [CharZero K] (d : ℕ+) (a : ScaledPBW) :
    evalScaled K (sRat 1 d a) = ((d : ℕ) : K)⁻¹ • evalScaled K a := by
  rw [evalScaled_sRat, Int.cast_one, one_div]

private lemma evalScaled_zSmul (K : Type*) [Field K] [CharZero K] (n : ℤ) (a : ScaledPBW) :
    evalScaled K (sRat n 1 a) = (n : K) • evalScaled K a := by
  rw [evalScaled_sRat]; simp

private lemma evalScaled_sSq (K : Type*) [Field K] [CharZero K] (a : ScaledPBW) :
    evalScaled K (sSq a) = evalScaled K a ^ 2 := by
  rw [sSq, evalScaled_sMul, sq]

private lemma evalScaled_sCube (K : Type*) [Field K] [CharZero K] (a : ScaledPBW) :
    evalScaled K (sCube a) = evalScaled K a ^ 3 := by
  rw [sCube, evalScaled_sMul, evalScaled_sSq, ← pow_succ']

private lemma evalScaled_sSum3 (K : Type*) [Field K] [CharZero K] (f : Fin 3 → ScaledPBW) :
    evalScaled K (sSum3 f) = ∑ i : Fin 3, evalScaled K (f i) := by
  simp only [sSum3, evalScaled_sAdd, Fin.sum_univ_three, Fin.isValue, add_assoc]

private def sUh : ScaledPBW := scaledSmulRat 1 2 ([([1], 1)], 1)
private def sUy : ScaledPBW := scaledSmulRat 1 2 (scaledUE 0 0)
private def sU02 : ScaledPBW := sSub (scaledUE 0 0) (scaledUE 2 2)
private def sJ : ScaledPBW :=
  sAdd (sRat 1 4 (sAdd (sSq (sChev 0)) (sRat 2 1 (sChev 0)))) (sMul (sChev 2) (sChev 3))
private def sJbar : ScaledPBW :=
  sAdd (sRat 1 4 (sAdd (sSq sU02) (sRat 2 1 sU02))) (sMul (sChev 6) (sChev 7))
private def sK : ScaledPBW := sSub (sMul sJ sJbar) (sMul sJbar sJ)
private def sKTriple : ScaledPBW :=
  sSub (sMul (sMul (scaledUE 2 0) (scaledUE 0 1)) (scaledUE 1 2))
    (sMul (sMul (scaledUE 2 1) (scaledUE 1 0)) (scaledUE 0 2))
private def sC2 : ScaledPBW :=
  sSum3 fun i => sSum3 fun j => sMul (scaledUE i j) (scaledUE j i)
private def sC3 : ScaledPBW :=
  sSum3 fun i => sSum3 fun j => sSum3 fun k =>
    sMul (sMul (scaledUE i j) (scaledUE j k)) (scaledUE k i)
private def sA : ScaledPBW := sAdd (sAdd (sSq sUh) (sRat 3 1 (sSq sUy))) sC2
private def sBp : ScaledPBW :=
  sMul (sSub (sRat 3 1 sUy) sUh)
    (sAdd (sSub (sRat 1 4 (sMul (sSub (sSub (sInt 2) sUy) sUh) sC2)) (sRat 1 3 sC3))
      (sRat 1 8 (sMul (sMul (sAdd (sSub sUy (sInt 2)) sUh) (sAdd (sAdd sUy (sInt 2)) sUh))
        (sAdd sUy sUh))))
private def sBm : ScaledPBW :=
  sMul (sAdd (sRat 3 1 sUy) sUh)
    (sAdd (sSub (sRat 1 4 (sMul (sAdd (sSub (sInt 2) sUy) sUh) sC2)) (sRat 1 3 sC3))
      (sRat 1 8 (sMul (sMul (sSub (sSub sUy (sInt 2)) sUh) (sSub (sAdd sUy (sInt 2)) sUh))
        (sSub sUy sUh))))
private def sGamma : ScaledPBW :=
  sAdd
    (sAdd
      (sSub
        (sSub
          (sSub
            (sAdd (sRat 2 1 (sAdd (sMul (sSq sJ) sJbar) (sMul sJbar (sSq sJ))))
              (sRat 2 1 (sAdd (sMul sJ (sSq sJbar)) (sMul (sSq sJbar) sJ))))
            (sSq sK))
          (sRat 4 1 (sSq (sAdd sJ sJbar))))
        (sMul sA (sAdd (sMul sJ sJbar) (sMul sJbar sJ))))
      (sMul (sRat 2 1 (sAdd sBm sA)) sJ))
    (sMul (sRat 2 1 (sAdd sBp sA)) sJbar)
private def sGammaRHS : ScaledPBW :=
  let c3term := sAdd (sAdd (sRat 1 3 sC3) (sRat 2 1 sUy)) (sMul sUy sC2)
  sAdd
    (sSub
      (sSub
        (sAdd (sSub (sRat 1 2 (sMul (sSq (sAdd (sSq sUy) (sSq sUh))) (sSub (sInt 1) sC2)))
            (sRat 1 8 (sCube (sSub (sSq sUh) (sSq sUy)))))
          (sRat 2 1 (sMul (sSq sUh) (sSq sUy))))
        (sMul c3term (sSub c3term sC2)))
      (sMul (sMul (sRat 1 6 sUy) (sSub (sRat 3 1 (sSq sUh)) (sRat 11 1 (sSq sUy))))
        (sSub (sRat 3 1 sC2) (sRat 2 1 sC3))))
    (sMul (sMul (sRat 1 8 sC2) (sAdd (sSq sUh) (sRat 3 1 (sSq sUy))))
      (sAdd (sSub (sRat 5 1 (sSq sUh)) (sSq sUy)) (sInt 4)))

private lemma evalScaled_sUh (K : Type*) [Field K] [CharZero K] :
    evalScaled K sUh = uh K := by
  rw [sUh, evalScaled_scaledSmulRat, evalScaled_uChev, uh_def, uH2_def, uChev_def, sl3Chevalley_def]
  simp [uE_def]

private lemma evalScaled_sUy (K : Type*) [Field K] [CharZero K] :
    evalScaled K sUy = uy K := by
  rw [sUy, evalScaled_scaledSmulRat, evalScaled_scaledUE, uy_def]
  have h2 : uE K 2 2 = -(uE K 0 0 + uE K 1 1) := eq_neg_of_add_eq_zero_right (uE_sum_diag K)
  have h6 : (6 : K) ≠ 0 := by norm_num
  rw [eq_comm, inv_smul_eq_iff₀ h6, smul_smul,
    show (6 : K) * (((1 : ℤ) : K) / (((2 : ℕ+) : ℕ) : K)) = 3 by norm_num, h2]
  simp only [Algebra.smul_def, map_ofNat]
  noncomm_ring

private lemma evalScaled_sH (K : Type*) [Field K] [CharZero K] :
    evalScaled K (sChev 0) = uH K := by
  rw [uH_def, evalScaled_sChev, uChev_def, sl3Chevalley_def]; simp [uE_def]

private lemma evalScaled_sJ (K : Type*) [Field K] [CharZero K] :
    evalScaled K sJ = uJ K := by
  rw [uJ_def, sJ, evalScaled_sAdd, evalScaled_invSmul, evalScaled_sAdd, evalScaled_sSq,
    evalScaled_zSmul, evalScaled_sH, evalScaled_sMul, evalScaled_sChev, evalScaled_sChev]
  simp only [PNat.val_ofNat, Nat.cast_ofNat, Int.cast_ofNat]
  simp [uChev_def, sl3Chevalley_def, uE_def]

private lemma evalScaled_sJbar (K : Type*) [Field K] [CharZero K] :
    evalScaled K sJbar = uJbar K := by
  rw [uJbar_def, sJbar, evalScaled_sAdd, evalScaled_invSmul, evalScaled_sAdd, evalScaled_sSq,
    evalScaled_zSmul, sU02, evalScaled_sSub, evalScaled_scaledUE, evalScaled_scaledUE,
    evalScaled_sMul, evalScaled_sChev, evalScaled_sChev]
  simp only [PNat.val_ofNat, Nat.cast_ofNat, Int.cast_ofNat]
  simp [uChev_def, sl3Chevalley_def, uE_def]

private lemma evalScaled_sK (K : Type*) [Field K] [CharZero K] :
    evalScaled K sK = uK K := by
  rw [uK_def, sK, evalScaled_sSub, evalScaled_sMul, evalScaled_sMul,
    evalScaled_sJ, evalScaled_sJbar]

private lemma evalScaled_sC2 (K : Type*) [Field K] [CharZero K] :
    evalScaled K sC2 = uC2 K := by
  rw [uC2_def, sC2, evalScaled_sSum3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalScaled_sSum3]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalScaled_sMul, evalScaled_scaledUE, evalScaled_scaledUE]

private lemma evalScaled_sC3 (K : Type*) [Field K] [CharZero K] :
    evalScaled K sC3 = uC3 K := by
  rw [uC3_def, sC3, evalScaled_sSum3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalScaled_sSum3]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalScaled_sSum3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalScaled_sMul, evalScaled_sMul, evalScaled_scaledUE, evalScaled_scaledUE,
    evalScaled_scaledUE]

private lemma evalScaled_sA (K : Type*) [Field K] [CharZero K] :
    evalScaled K sA = racahA K := by
  rw [racahA_def, sA, evalScaled_sAdd, evalScaled_sAdd, evalScaled_sSq, evalScaled_zSmul,
    evalScaled_sSq, evalScaled_sUh, evalScaled_sUy, evalScaled_sC2]
  simp

private lemma evalScaled_sBp (K : Type*) [Field K] [CharZero K] :
    evalScaled K sBp = racahBPlus K := by
  rw [racahBPlus_def, sBp]
  simp only [evalScaled_sMul, evalScaled_sAdd, evalScaled_sSub, evalScaled_zSmul,
    evalScaled_invSmul, evalScaled_sInt, evalScaled_sUh, evalScaled_sUy, evalScaled_sC2,
    evalScaled_sC3, PNat.val_ofNat, Nat.cast_ofNat, Int.cast_ofNat]

private lemma evalScaled_sBm (K : Type*) [Field K] [CharZero K] :
    evalScaled K sBm = racahBMinus K := by
  rw [racahBMinus_def, sBm]
  simp only [evalScaled_sMul, evalScaled_sAdd, evalScaled_sSub, evalScaled_zSmul,
    evalScaled_invSmul, evalScaled_sInt, evalScaled_sUh, evalScaled_sUy, evalScaled_sC2,
    evalScaled_sC3, PNat.val_ofNat, Nat.cast_ofNat, Int.cast_ofNat]

private lemma evalScaled_sGamma (K : Type*) [Field K] [CharZero K] :
    evalScaled K sGamma = racahGamma K := by
  rw [racahGamma_def, sGamma]
  simp only [evalScaled_sAdd, evalScaled_sSub, evalScaled_sMul, evalScaled_sSq,
    evalScaled_zSmul, evalScaled_sJ, evalScaled_sJbar, evalScaled_sK, evalScaled_sA,
    evalScaled_sBp, evalScaled_sBm, Int.cast_ofNat]

private lemma evalScaled_sGammaRHS (K : Type*) [Field K] [CharZero K] :
    evalScaled K sGammaRHS = racahGammaRHS K := by
  rw [racahGammaRHS_def, sGammaRHS]
  simp only [evalScaled_sAdd, evalScaled_sSub, evalScaled_sMul, evalScaled_sSq, evalScaled_sCube,
    evalScaled_zSmul, evalScaled_invSmul, evalScaled_sInt, evalScaled_sUh, evalScaled_sUy,
    evalScaled_sC2, evalScaled_sC3, PNat.val_ofNat, Nat.cast_ofNat, Int.cast_one, Int.cast_ofNat,
    smul_mul_assoc]

/-! ### Racah Algebra Relations and Special Racah Identity -/

/-- Triple-product formula `K = [J, J̄] = e₃₁e₁₂e₂₃ - e₃₂e₂₁e₁₃`. -/
theorem uK_eq_triple (K : Type*) [Field K] [CharZero K] :
    uK K = uE K 2 0 * uE K 0 1 * uE K 1 2 - uE K 2 1 * uE K 1 0 * uE K 0 2 := by
  rw [← evalScaled_sK K]
  have hr : evalScaled K sKTriple =
      uE K 2 0 * uE K 0 1 * uE K 1 2 - uE K 2 1 * uE K 1 0 * uE K 0 2 := by
    simp only [sKTriple, evalScaled_sSub, evalScaled_sMul, evalScaled_scaledUE]
  rw [← hr]
  exact evalScaled_eq_of_eq K (by decide)

/-- First Racah commutation relation `[J, K] = 2J² + 2{J, J̄} - a J + b⁺`. -/
theorem racah_comm_J_K (K : Type*) [Field K] [CharZero K] :
    uJ K * uK K - uK K * uJ K =
      (2 : K) • uJ K ^ 2 + (2 : K) • (uJ K * uJbar K + uJbar K * uJ K) -
        racahA K * uJ K + racahBPlus K := by
  let lhs : ScaledPBW := sSub (sMul sJ sK) (sMul sK sJ)
  let rhs : ScaledPBW :=
    sAdd (sSub (sAdd (sRat 2 1 (sSq sJ))
      (sRat 2 1 (sAdd (sMul sJ sJbar) (sMul sJbar sJ)))) (sMul sA sJ)) sBp
  have hl : evalScaled K lhs = uJ K * uK K - uK K * uJ K := by
    simp only [lhs, evalScaled_sSub, evalScaled_sMul, evalScaled_sJ, evalScaled_sK]
  have hr : evalScaled K rhs =
      (2 : K) • uJ K ^ 2 + (2 : K) • (uJ K * uJbar K + uJbar K * uJ K) -
        racahA K * uJ K + racahBPlus K := by
    simp only [rhs, evalScaled_sAdd, evalScaled_sSub, evalScaled_sMul, evalScaled_sSq,
      evalScaled_zSmul, evalScaled_sJ, evalScaled_sJbar, evalScaled_sA, evalScaled_sBp,
      Int.cast_ofNat]
  rw [← hl, ← hr]
  exact evalScaled_eq_of_eq K (by decide)

/-- Second Racah commutation relation `[K, J̄] = 2J̄² + 2{J, J̄} - a J̄ + b⁻`. -/
theorem racah_comm_K_Jbar (K : Type*) [Field K] [CharZero K] :
    uK K * uJbar K - uJbar K * uK K =
      (2 : K) • uJbar K ^ 2 + (2 : K) • (uJ K * uJbar K + uJbar K * uJ K) -
        racahA K * uJbar K + racahBMinus K := by
  let lhs : ScaledPBW := sSub (sMul sK sJbar) (sMul sJbar sK)
  let rhs : ScaledPBW :=
    sAdd (sSub (sAdd (sRat 2 1 (sSq sJbar))
      (sRat 2 1 (sAdd (sMul sJ sJbar) (sMul sJbar sJ)))) (sMul sA sJbar)) sBm
  have hl : evalScaled K lhs = uK K * uJbar K - uJbar K * uK K := by
    simp only [lhs, evalScaled_sSub, evalScaled_sMul, evalScaled_sK, evalScaled_sJbar]
  have hr : evalScaled K rhs =
      (2 : K) • uJbar K ^ 2 + (2 : K) • (uJ K * uJbar K + uJbar K * uJ K) -
        racahA K * uJbar K + racahBMinus K := by
    simp only [rhs, evalScaled_sAdd, evalScaled_sSub, evalScaled_sMul, evalScaled_sSq,
      evalScaled_zSmul, evalScaled_sJ, evalScaled_sJbar, evalScaled_sA, evalScaled_sBm,
      Int.cast_ofNat]
  rw [← hl, ← hr]
  exact evalScaled_eq_of_eq K (by decide)

/-- Special Racah algebra relation expressing `Γ` in terms of `h, y, C₂, C₃`. -/
theorem racah_Gamma_eq_rhs (K : Type*) [Field K] [CharZero K] :
    racahGamma K = racahGammaRHS K := by
  rw [← evalScaled_sGamma K, ← evalScaled_sGammaRHS K]
  exact evalScaled_eq_of_eq K (by decide)

/-! ### Counterexamples to the Paper's Printed `b±` Formulas -/

attribute [local instance 100] LieRing.ofAssociativeRing in
private def sl3Inclusion : Sl3 ℝ →ₗ⁅ℝ⁆ Matrix (Fin 3) (Fin 3) ℝ where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def defRep : Usl3 ℝ →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  UniversalEnvelopingAlgebra.lift ℝ sl3Inclusion

private lemma defRep_uE (i j : Fin 3) : defRep (uE ℝ i j) = (sl3E ℝ i j).1 := by
  rw [defRep, uE_def, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

private lemma defRep_uh :
    defRep (uh ℝ) = Matrix.diagonal ![0, (2 : ℝ)⁻¹, -(2 : ℝ)⁻¹] := by
  rw [uh_def, uH2_def, map_smul, map_sub, defRep_uE, defRep_uE]
  ext a b; rw [sl3E_val_local, sl3E_val_local]
  fin_cases a <;> fin_cases b <;> simp

private lemma defRep_uy :
    defRep (uy ℝ) = Matrix.diagonal ![(3 : ℝ)⁻¹, -(6 : ℝ)⁻¹, -(6 : ℝ)⁻¹] := by
  rw [uy_def, map_smul, map_sub, map_sub, map_smul, defRep_uE, defRep_uE, defRep_uE]
  ext a b; rw [sl3E_val_local, sl3E_val_local, sl3E_val_local]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

private lemma mat3_smul_diag (c : ℝ) (f : Fin 3 → ℝ) :
    c • Matrix.diagonal f = Matrix.diagonal (fun i => c * f i) := by
  ext a b; simp [Matrix.diagonal_apply]

private lemma defRep_two :
    defRep (2 : Usl3 ℝ) = Matrix.diagonal (fun _ => (2 : ℝ)) := by
  rw [show (2 : Usl3 ℝ) = (2 : ℝ) • (1 : Usl3 ℝ) by
    rw [Algebra.smul_def, mul_one, map_ofNat], map_smul, map_one]
  ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Counterexample showing the paper's printed `b⁺` formula fails the `[J, K]` Racah relation. -/
theorem racah_bPlus_paper_counterexample :
    uJ ℝ * uK ℝ - uK ℝ * uJ ℝ ≠
      (2 : ℝ) • uJ ℝ ^ 2 + (2 : ℝ) • (uJ ℝ * uJbar ℝ + uJbar ℝ * uJ ℝ) -
        racahA ℝ * uJ ℝ + racahBPlusPaper ℝ := by
  intro h
  have hbp : racahBPlus ℝ - racahBPlusPaper ℝ = 0 := by
    have h1 := racah_comm_J_K ℝ
    rw [h] at h1
    exact sub_eq_zero.mpr (add_left_cancel h1).symm
  have hdiff : racahBPlus ℝ - racahBPlusPaper ℝ =
      ((3 : ℝ) • uy ℝ - uh ℝ) *
        ((8 : ℝ)⁻¹ • ((uy ℝ - 2 + uh ℝ) * (uy ℝ + 2 + uh ℝ) * (uy ℝ + uh ℝ)) -
          (8 : ℝ)⁻¹ • ((uy ℝ - 2 + uh ℝ) * (uy ℝ + 2 + uh ℝ) * (uy ℝ - uh ℝ))) := by
    rw [racahBPlus_def, racahBPlusPaper_def, ← mul_sub]
    congr 1; abel
  rw [hdiff] at hbp
  have hm := congrFun (congrFun (congrArg defRep hbp) 1) 1
  simp only [map_zero, map_mul, map_add, map_sub, map_smul, defRep_uh, defRep_uy, defRep_two,
    mat3_smul_diag, Matrix.diagonal_add, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.zero_apply] at hm
  norm_num at hm

/-- Counterexample showing the paper's printed `b⁻` formula fails the `[K, J̄]` Racah relation. -/
theorem racah_bMinus_paper_counterexample :
    uK ℝ * uJbar ℝ - uJbar ℝ * uK ℝ ≠
      (2 : ℝ) • uJbar ℝ ^ 2 + (2 : ℝ) • (uJ ℝ * uJbar ℝ + uJbar ℝ * uJ ℝ) -
        racahA ℝ * uJbar ℝ + racahBMinusPaper ℝ := by
  intro h
  have hbm : racahBMinus ℝ - racahBMinusPaper ℝ = 0 := by
    have h1 := racah_comm_K_Jbar ℝ
    rw [h] at h1
    exact sub_eq_zero.mpr (add_left_cancel h1).symm
  have hdiff : racahBMinus ℝ - racahBMinusPaper ℝ =
      ((3 : ℝ) • uy ℝ + uh ℝ) *
        ((8 : ℝ)⁻¹ • ((uy ℝ - 2 - uh ℝ) * (uy ℝ + 2 - uh ℝ) * (uy ℝ - uh ℝ)) -
          (8 : ℝ)⁻¹ • ((uy ℝ - 2 - uh ℝ) * (uy ℝ + 2 - uh ℝ) * (uy ℝ + uh ℝ))) := by
    rw [racahBMinus_def, racahBMinusPaper_def, ← mul_sub]
    congr 1; abel
  rw [hdiff] at hbm
  have hm := congrFun (congrFun (congrArg defRep hbm) 2) 2
  simp only [map_zero, map_mul, map_add, map_sub, map_smul, defRep_uh, defRep_uy, defRep_two,
    mat3_smul_diag, Matrix.diagonal_add, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.zero_apply] at hm
  norm_num at hm

/-! ### Centrality of `Γ` and Commutativity of Racah Central Elements -/

private lemma uChev_0_comm_uChev_1 (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 0) (uChev K 1) := by
  rw [Commute, SemiconjBy, ← evalScaled_uChev K 0, ← evalScaled_uChev K 1,
    ← evalScaled_scaledMul, ← evalScaled_scaledMul]
  exact evalScaled_eq_of_eq K (by decide)

private lemma uChev_0_comm_uJ (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 0) (uJ K) := by
  rw [Commute, SemiconjBy, ← evalScaled_uChev K 0, ← evalScaled_sJ K,
    ← evalScaled_scaledMul, ← evalScaled_scaledMul]
  exact evalScaled_eq_of_eq K (by decide)

private lemma uChev_1_comm_uJ (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 1) (uJ K) := by
  rw [Commute, SemiconjBy, ← evalScaled_uChev K 1, ← evalScaled_sJ K,
    ← evalScaled_scaledMul, ← evalScaled_scaledMul]
  exact evalScaled_eq_of_eq K (by decide)

private lemma uChev_0_comm_uJbar (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 0) (uJbar K) := by
  rw [Commute, SemiconjBy, ← evalScaled_uChev K 0, ← evalScaled_sJbar K,
    ← evalScaled_scaledMul, ← evalScaled_scaledMul]
  exact evalScaled_eq_of_eq K (by decide)

private lemma uChev_1_comm_uJbar (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 1) (uJbar K) := by
  rw [Commute, SemiconjBy, ← evalScaled_uChev K 1, ← evalScaled_sJbar K,
    ← evalScaled_scaledMul, ← evalScaled_scaledMul]
  exact evalScaled_eq_of_eq K (by decide)

private lemma uChev_0_comm_uK (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 0) (uK K) := by
  rw [uK_def]
  exact ((uChev_0_comm_uJ K).mul_right (uChev_0_comm_uJbar K)).sub_right
    ((uChev_0_comm_uJbar K).mul_right (uChev_0_comm_uJ K))

private lemma uChev_1_comm_uK (K : Type*) [Field K] [CharZero K] :
    Commute (uChev K 1) (uK K) := by
  rw [uK_def]
  exact ((uChev_1_comm_uJ K).mul_right (uChev_1_comm_uJbar K)).sub_right
    ((uChev_1_comm_uJbar K).mul_right (uChev_1_comm_uJ K))

private def racahCenterSubalg (K : Type*) [Field K] [CharZero K] : Subalgebra K (Usl3 K) :=
  Algebra.adjoin K {uChev K 0, uChev K 1, uC2 K, uC3 K}

private lemma mem_racahCenter_comm_gen (K : Type*) [Field K] [CharZero K]
    {x : Usl3 K} (hx : x ∈ ({uChev K 0, uChev K 1, uC2 K, uC3 K} : Set (Usl3 K))) :
    (Commute x (uJ K) ∧ Commute x (uJbar K) ∧ Commute x (uK K)) ∧
      (Commute x (uChev K 0) ∧ Commute x (uChev K 1) ∧
        Commute x (uC2 K) ∧ Commute x (uC3 K)) := by
  have hc2 : ∀ z : Usl3 K, Commute z (uC2 K) := fun z => by
    rw [Commute, SemiconjBy]; exact (Subalgebra.mem_center_iff.mp (uC2_mem_center K)) z
  have hc3 : ∀ z : Usl3 K, Commute z (uC3 K) := fun z => by
    rw [Commute, SemiconjBy]; exact (Subalgebra.mem_center_iff.mp (uC3_mem_center K)) z
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨⟨uChev_0_comm_uJ K, uChev_0_comm_uJbar K, uChev_0_comm_uK K⟩,
      ⟨Commute.refl _, uChev_0_comm_uChev_1 K, hc2 _, hc3 _⟩⟩
  · exact ⟨⟨uChev_1_comm_uJ K, uChev_1_comm_uJbar K, uChev_1_comm_uK K⟩,
      ⟨(uChev_0_comm_uChev_1 K).symm, Commute.refl _, hc2 _, hc3 _⟩⟩
  · exact ⟨⟨(hc2 _).symm, (hc2 _).symm, (hc2 _).symm⟩,
      ⟨(hc2 _).symm, (hc2 _).symm, Commute.refl _, hc3 _⟩⟩
  · exact ⟨⟨(hc3 _).symm, (hc3 _).symm, (hc3 _).symm⟩,
      ⟨(hc3 _).symm, (hc3 _).symm, (hc3 _).symm, Commute.refl _⟩⟩

private lemma racahCenterSubalg_comm_J_Jbar_K (K : Type*) [Field K] [CharZero K]
    {x : Usl3 K} (hx : x ∈ racahCenterSubalg K) :
    Commute x (uJ K) ∧ Commute x (uJbar K) ∧ Commute x (uK K) := by
  refine Algebra.adjoin_induction (p := fun x _ =>
    Commute x (uJ K) ∧ Commute x (uJbar K) ∧ Commute x (uK K)) ?_ ?_ ?_ ?_ hx
  · intro g hg; exact (mem_racahCenter_comm_gen K hg).1
  · intro r; exact ⟨Algebra.commute_algebraMap_left _ _,
      Algebra.commute_algebraMap_left _ _, Algebra.commute_algebraMap_left _ _⟩
  · intro a b _ _ ha hb
    exact ⟨ha.1.add_left hb.1, ha.2.1.add_left hb.2.1, ha.2.2.add_left hb.2.2⟩
  · intro a b _ _ ha hb
    exact ⟨ha.1.mul_left hb.1, ha.2.1.mul_left hb.2.1, ha.2.2.mul_left hb.2.2⟩

private lemma racahCenterSubalg_comm (K : Type*) [Field K] [CharZero K]
    {x y : Usl3 K} (hx : x ∈ racahCenterSubalg K) (hy : y ∈ racahCenterSubalg K) :
    Commute x y := by
  have hgen : ∀ g ∈ ({uChev K 0, uChev K 1, uC2 K, uC3 K} : Set (Usl3 K)), Commute g y := by
    intro g hg
    refine Algebra.adjoin_induction (p := fun y _ => Commute g y) ?_ ?_ ?_ ?_ hy
    · intro g' hg'
      have h := (mem_racahCenter_comm_gen K hg).2
      rcases hg' with rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    · intro r; exact Algebra.commute_algebraMap_right _ _
    · intro a b _ _ ha hb; exact ha.add_right hb
    · intro a b _ _ ha hb; exact ha.mul_right hb
  refine Algebra.adjoin_induction (p := fun x _ => Commute x y) ?_ ?_ ?_ ?_ hx
  · exact hgen
  · intro r; exact Algebra.commute_algebraMap_left _ _
  · intro a b _ _ ha hb; exact ha.add_left hb
  · intro a b _ _ ha hb; exact ha.mul_left hb

private lemma uH1_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    uH1 K ∈ racahCenterSubalg K := by
  have h : uH1 K = (2 : K)⁻¹ • uChev K 0 := by
    rw [uH1_def, uChev_def, sl3Chevalley_def]; simp [uE_def]
  rw [h]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _

private lemma uH2_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    uH2 K ∈ racahCenterSubalg K := by
  have h : uH2 K = (2 : K)⁻¹ • uChev K 1 := by
    rw [uH2_def, uChev_def, sl3Chevalley_def]; simp [uE_def]
  rw [h]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _

private lemma uh_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    uh K ∈ racahCenterSubalg K := by
  rw [uh_def]; exact uH2_mem_racahCenter K

private lemma uy_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    uy K ∈ racahCenterSubalg K := by
  have h2 : uE K 2 2 = -(uE K 0 0 + uE K 1 1) := eq_neg_of_add_eq_zero_right (uE_sum_diag K)
  have h : uy K = (6 : K)⁻¹ • ((2 : K) • uChev K 0 + uChev K 1) := by
    rw [uy_def]; congr 1
    simp only [uChev_def, sl3Chevalley_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_sub, ← uE_def, h2, Algebra.smul_def, map_ofNat]
    noncomm_ring
  rw [h]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
    (Algebra.subset_adjoin (by simp))) _

private lemma uC2_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    uC2 K ∈ racahCenterSubalg K := Algebra.subset_adjoin (by simp)

private lemma uC3_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    uC3 K ∈ racahCenterSubalg K := Algebra.subset_adjoin (by simp)

private lemma racahA_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    racahA K ∈ racahCenterSubalg K := by
  rw [racahA_def]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (uh_mem_racahCenter K) 2)
    (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (uy_mem_racahCenter K) 2) _))
    (uC2_mem_racahCenter K)

private lemma racahBPlus_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    racahBPlus K ∈ racahCenterSubalg K := by
  rw [racahBPlus_def]
  have hy := uy_mem_racahCenter K
  have hh := uh_mem_racahCenter K
  have hc2 := uC2_mem_racahCenter K
  have hc3 := uC3_mem_racahCenter K
  have h2 : (2 : Usl3 K) ∈ racahCenterSubalg K :=
    by simpa only [map_ofNat] using Subalgebra.algebraMap_mem (racahCenterSubalg K) (2 : K)
  exact Subalgebra.mul_mem _
    (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hy _) hh)
    (Subalgebra.add_mem _
      (Subalgebra.sub_mem _
        (Subalgebra.smul_mem _ (Subalgebra.mul_mem _
          (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ h2 hy) hh) hc2) _)
        (Subalgebra.smul_mem _ hc3 _))
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (Subalgebra.add_mem _ (Subalgebra.sub_mem _ hy h2) hh)
          (Subalgebra.add_mem _ (Subalgebra.add_mem _ hy h2) hh))
        (Subalgebra.add_mem _ hy hh)) _))

private lemma racahBMinus_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    racahBMinus K ∈ racahCenterSubalg K := by
  rw [racahBMinus_def]
  have hy := uy_mem_racahCenter K
  have hh := uh_mem_racahCenter K
  have hc2 := uC2_mem_racahCenter K
  have hc3 := uC3_mem_racahCenter K
  have h2 : (2 : Usl3 K) ∈ racahCenterSubalg K :=
    by simpa only [map_ofNat] using Subalgebra.algebraMap_mem (racahCenterSubalg K) (2 : K)
  exact Subalgebra.mul_mem _
    (Subalgebra.add_mem _ (Subalgebra.smul_mem _ hy _) hh)
    (Subalgebra.add_mem _
      (Subalgebra.sub_mem _
        (Subalgebra.smul_mem _ (Subalgebra.mul_mem _
          (Subalgebra.add_mem _ (Subalgebra.sub_mem _ h2 hy) hh) hc2) _)
        (Subalgebra.smul_mem _ hc3 _))
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hy h2) hh)
          (Subalgebra.sub_mem _ (Subalgebra.add_mem _ hy h2) hh))
        (Subalgebra.sub_mem _ hy hh)) _))

private lemma racahGamma_mem_racahCenter (K : Type*) [Field K] [CharZero K] :
    racahGamma K ∈ racahCenterSubalg K := by
  rw [racah_Gamma_eq_rhs, racahGammaRHS_def]
  have hy := uy_mem_racahCenter K
  have hh := uh_mem_racahCenter K
  have hc2 := uC2_mem_racahCenter K
  have hc3 := uC3_mem_racahCenter K
  have h1 : (1 : Usl3 K) ∈ racahCenterSubalg K := Subalgebra.one_mem _
  have h4 : (4 : Usl3 K) ∈ racahCenterSubalg K :=
    by simpa only [map_ofNat] using Subalgebra.algebraMap_mem (racahCenterSubalg K) (4 : K)
  have hc3t : (3 : K)⁻¹ • uC3 K + (2 : K) • uy K + uy K * uC2 K ∈ racahCenterSubalg K :=
    Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ hc3 _)
      (Subalgebra.smul_mem _ hy _)) (Subalgebra.mul_mem _ hy hc2)
  refine Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _
    (Subalgebra.add_mem _ (Subalgebra.sub_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  · exact Subalgebra.mul_mem _
      (Subalgebra.smul_mem _ (Subalgebra.pow_mem _
        (Subalgebra.add_mem _ (Subalgebra.pow_mem _ hy 2) (Subalgebra.pow_mem _ hh 2)) 2) _)
      (Subalgebra.sub_mem _ h1 hc2)
  · exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hh 2) (Subalgebra.pow_mem _ hy 2)) 3) _
  · exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ hh 2) (Subalgebra.pow_mem _ hy 2)) _
  · exact Subalgebra.mul_mem _ hc3t (Subalgebra.sub_mem _ hc3t hc2)
  · exact Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.smul_mem _ hy _)
        (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hh 2) _)
          (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hy 2) _)))
      (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hc2 _) (Subalgebra.smul_mem _ hc3 _))
  · exact Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.smul_mem _ hc2 _)
        (Subalgebra.add_mem _ (Subalgebra.pow_mem _ hh 2)
          (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hy 2) _)))
      (Subalgebra.add_mem _ (Subalgebra.sub_mem _
        (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hh 2) _) (Subalgebra.pow_mem _ hy 2)) h4)

private lemma mem_racahCenter_of_mem_list (K : Type*) [Field K] [CharZero K] {x : Usl3 K}
    (hx : x ∈ [uh K, uy K, uH1 K, uH2 K, uC2 K, uC3 K,
      racahA K, racahBPlus K, racahBMinus K, racahGamma K]) :
    x ∈ racahCenterSubalg K := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact uh_mem_racahCenter K
  · exact uy_mem_racahCenter K
  · exact uH1_mem_racahCenter K
  · exact uH2_mem_racahCenter K
  · exact uC2_mem_racahCenter K
  · exact uC3_mem_racahCenter K
  · exact racahA_mem_racahCenter K
  · exact racahBPlus_mem_racahCenter K
  · exact racahBMinus_mem_racahCenter K
  · exact racahGamma_mem_racahCenter K

/-- `Γ` commutes with `J`. -/
theorem racahGamma_comm_uJ (K : Type*) [Field K] [CharZero K] :
    Commute (racahGamma K) (uJ K) :=
  (racahCenterSubalg_comm_J_Jbar_K K (racahGamma_mem_racahCenter K)).1

/-- `Γ` commutes with `J̄`. -/
theorem racahGamma_comm_uJbar (K : Type*) [Field K] [CharZero K] :
    Commute (racahGamma K) (uJbar K) :=
  (racahCenterSubalg_comm_J_Jbar_K K (racahGamma_mem_racahCenter K)).2.1

/-- `Γ` commutes with `K`. -/
theorem racahGamma_comm_uK (K : Type*) [Field K] [CharZero K] :
    Commute (racahGamma K) (uK K) :=
  (racahCenterSubalg_comm_J_Jbar_K K (racahGamma_mem_racahCenter K)).2.2

/-- All central parameters `h, y, H₁, H₂, C₂, C₃, a, b⁺, b⁻, Γ` commute with `J, J̄, K` and
pairwise with each other. -/
theorem racah_central_elements_comm (K : Type*) [Field K] [CharZero K] :
    let S : List (Usl3 K) := [uh K, uy K, uH1 K, uH2 K, uC2 K, uC3 K,
      racahA K, racahBPlus K, racahBMinus K, racahGamma K]
    (∀ x ∈ S, Commute x (uJ K) ∧ Commute x (uJbar K) ∧ Commute x (uK K)) ∧
      (∀ x ∈ S, ∀ y ∈ S, Commute x y) := by
  intro S
  refine ⟨fun x hx => racahCenterSubalg_comm_J_Jbar_K K (mem_racahCenter_of_mem_list K hx),
    fun x hx y hy => racahCenterSubalg_comm K (mem_racahCenter_of_mem_list K hx)
      (mem_racahCenter_of_mem_list K hy)⟩

end
end
end Papers.arxiv_2308_12809

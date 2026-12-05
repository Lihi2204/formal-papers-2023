module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Toan Nguyen, "A short proof of
   Lagrange-Good formula using Dirac delta function", arXiv:2311.05654v1,
   https://arxiv.org/abs/2311.05654v1. Original paper copyright (c) 2023 Minh-Toan Nguyen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.CoordAuto
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Power Series Machinery for the Lagrange–Good Formula

This module develops the formal power series side of Theorem 1.1 in Minh-Toan Nguyen's
*A short proof of Lagrange-Good formula using Dirac delta function* (`arXiv:2311.05654v1`):

- Existence and uniqueness of the formal solution `g : Fin n → MvPowerSeries (Fin n) R` to
  `g i = X i * subst g (f i)` via `MvPowerSeries.existsUnique_implicitSolution`.
- The Lagrange–Good Jacobian matrix `δ_{ij} - X_i · (∂_j f_i)(g)` and invertibility of its
  determinant over any commutative ring `R`.
- Total-degree polynomial truncation invariance at degree `m = k.degree` for both sides of the
  Lagrange–Good formula.
- Functorial base-change along ring homomorphisms `R →+* S` and universal polynomial transfer
  from real polynomials (`MvPolynomial.funext` over `ℝ`) to arbitrary commutative rings `R`.

## Main declarations

- `Papers.arxiv_2311_05654.lagrangeGoodJac`: the matrix `δ_{ij} - X_i (∂_j f_i)(g)`.
- `Papers.arxiv_2311_05654.isUnit_det_lagrangeGoodJac`: invertibility of `det(lagrangeGoodJac)`.
- `Papers.arxiv_2311_05654.lagrangeGoodLHS`: the left-hand side `φ(g) · det(lagrangeGoodJac)⁻¹`.
- `Papers.arxiv_2311_05654.lagrangeGoodSol`: canonical solution to `g_i = X_i f_i(g)`.
- `Papers.arxiv_2311_05654.existsUnique_lagrangeGoodSol`: existence and uniqueness of `g`.
- `Papers.arxiv_2311_05654.lagrangeGood_of_real_poly`: universal transfer of the Lagrange–Good
  coefficient identity from real multivariate polynomials to any commutative ring `R`.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 1, Theorem 1.1 (Eq. (1), Eq. (2) `\label{lhs}`): formal power series formulation and
    algebraic transfer.
-/

@[expose] public section

namespace Papers.arxiv_2311_05654

open MvPowerSeries

/-! ### Lagrange–Good Jacobian, LHS expression, and implicit equation -/

section Defs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The Lagrange–Good Jacobian matrix `J_{ij} = δ_{ij} - X_i · (∂_j f_i)(g)` in
`Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) R)`. -/
noncomputable def lagrangeGoodJac (f g : Fin n → MvPowerSeries (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) R) :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - X i * subst g (pderiv j (f i))

/-- Definitional formula for `lagrangeGoodJac`. -/
theorem lagrangeGoodJac_def (f g : Fin n → MvPowerSeries (Fin n) R) :
    lagrangeGoodJac f g =
      Matrix.of fun i j ↦ (if i = j then 1 else 0) - X i * subst g (pderiv j (f i)) :=
  rfl

@[simp, grind =]
theorem lagrangeGoodJac_apply (f g : Fin n → MvPowerSeries (Fin n) R) (i j : Fin n) :
    lagrangeGoodJac f g i j = (if i = j then 1 else 0) - X i * subst g (pderiv j (f i)) :=
  rfl

/-- Applying `constantCoeff` entrywise to `lagrangeGoodJac f g` yields the identity matrix. -/
@[simp]
theorem map_constantCoeff_lagrangeGoodJac (f g : Fin n → MvPowerSeries (Fin n) R) :
    (lagrangeGoodJac f g).map constantCoeff = (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [Matrix.map_apply, lagrangeGoodJac_apply, map_sub, map_mul, constantCoeff_X, zero_mul,
    sub_zero, Matrix.one_apply]
  split_ifs <;> simp

/-- The constant coefficient of `(lagrangeGoodJac f g).det` is `1`. -/
@[simp]
theorem constantCoeff_det_lagrangeGoodJac (f g : Fin n → MvPowerSeries (Fin n) R) :
    constantCoeff (lagrangeGoodJac f g).det = 1 := by
  rw [RingHom.map_det]
  have hmat : constantCoeff.mapMatrix (lagrangeGoodJac f g) = (1 : Matrix (Fin n) (Fin n) R) :=
    map_constantCoeff_lagrangeGoodJac f g
  rw [hmat, Matrix.det_one]

/-- Over any commutative ring `R`, `(lagrangeGoodJac f g).det` is a unit in `MvPowerSeries`. -/
theorem isUnit_det_lagrangeGoodJac (f g : Fin n → MvPowerSeries (Fin n) R) :
    IsUnit (lagrangeGoodJac f g).det :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_det_lagrangeGoodJac]; exact isUnit_one)

/-- The left-hand side `φ(g) / det(δ_{ij} - X_i ∂_j f_i(g))` of the Lagrange–Good formula,
expressed via `Ring.inverse` over any commutative ring `R`. -/
noncomputable def lagrangeGoodLHS (f g : Fin n → MvPowerSeries (Fin n) R)
    (φ : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  subst g φ * Ring.inverse (lagrangeGoodJac f g).det

/-- Definitional formula for `lagrangeGoodLHS`. -/
theorem lagrangeGoodLHS_def (f g : Fin n → MvPowerSeries (Fin n) R)
    (φ : MvPowerSeries (Fin n) R) :
    lagrangeGoodLHS f g φ = subst g φ * Ring.inverse (lagrangeGoodJac f g).det :=
  rfl

/-- Multiplying `lagrangeGoodLHS f g φ` by `(lagrangeGoodJac f g).det` recovers `subst g φ`. -/
theorem lagrangeGoodLHS_mul_det (f g : Fin n → MvPowerSeries (Fin n) R)
    (φ : MvPowerSeries (Fin n) R) :
    lagrangeGoodLHS f g φ * (lagrangeGoodJac f g).det = subst g φ := by
  rw [lagrangeGoodLHS_def, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_det_lagrangeGoodJac f g), mul_one]

end Defs

/-! ### Existence and uniqueness of the implicit solution `g_i = X_i f_i(g)` -/

section ImplicitSol

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The augmented implicit system `F_i(X, Y) = Y_i - X_i f_i(Y)` on `Fin n ⊕ Fin n`. -/
noncomputable def lagrangeImplicitSystem (f : Fin n → MvPowerSeries (Fin n) R) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) R :=
  fun i ↦ X (Sum.inr i) - X (Sum.inl i) * rename Sum.inr (f i)

/-- Definitional formula for `lagrangeImplicitSystem`. -/
theorem lagrangeImplicitSystem_def (f : Fin n → MvPowerSeries (Fin n) R) :
    lagrangeImplicitSystem f =
      fun i ↦ X (Sum.inr i) - X (Sum.inl i) * rename Sum.inr (f i) :=
  rfl

@[simp, grind =]
theorem lagrangeImplicitSystem_apply (f : Fin n → MvPowerSeries (Fin n) R) (i : Fin n) :
    lagrangeImplicitSystem f i = X (Sum.inr i) - X (Sum.inl i) * rename Sum.inr (f i) :=
  rfl

private theorem constantCoeff_lagrangeImplicitSystem (f : Fin n → MvPowerSeries (Fin n) R)
    (i : Fin n) : constantCoeff (lagrangeImplicitSystem f i) = 0 := by
  simp [lagrangeImplicitSystem]

private theorem verticalOriginJacobian_lagrangeImplicitSystem
    (f : Fin n → MvPowerSeries (Fin n) R) :
    verticalOriginJacobian (lagrangeImplicitSystem f) = 1 := by
  ext i j
  rw [verticalOriginJacobian_apply, lagrangeImplicitSystem, map_sub, Derivation.leibniz, pderiv_X,
    Pi.single_apply, Matrix.one_apply]
  have h1 : constantCoeff ((X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) R) •
      pderiv (Sum.inr j) (rename (Sum.inr : Fin n → Fin n ⊕ Fin n) (f i))) = 0 := by
    rw [smul_eq_mul, map_mul, constantCoeff_X, zero_mul]
  have h2 : constantCoeff (rename (Sum.inr : Fin n → Fin n ⊕ Fin n) (f i) •
      pderiv (Sum.inr j) (X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) R)) = 0 := by
    rw [smul_eq_mul, pderiv_X_of_ne (by simp), mul_zero, map_zero]
  rw [map_sub, map_add, h1, h2, add_zero, sub_zero]
  by_cases hij : j = i
  · subst hij; simp
  · rw [ite_eq_right (fun h ↦ hij (Sum.inr.inj h.symm)), ite_eq_right (Ne.symm hij), map_zero]

private theorem subst_rename_inr (g : Fin n → MvPowerSeries (Fin n) R)
    (hg : ∀ i, constantCoeff (g i) = 0) (s : MvPowerSeries (Fin n) R) :
    subst (Sum.elim X g) (rename Sum.inr s) = subst g s := by
  have hXgs : HasSubst (Sum.elim (X : Fin n → MvPowerSeries (Fin n) R) g) :=
    hasSubst_of_constantCoeff_zero (by rintro (k | k) <;> simp [hg])
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hXgs]
  congr 1
  funext i
  exact subst_X hXgs (Sum.inr i)

private theorem subst_sumElim_lagrangeImplicitSystem (f g : Fin n → MvPowerSeries (Fin n) R)
    (hg : ∀ i, constantCoeff (g i) = 0) (i : Fin n) :
    subst (Sum.elim X g) (lagrangeImplicitSystem f i) = g i - X i * subst g (f i) := by
  have hgs : HasSubst (Sum.elim (X : Fin n → MvPowerSeries (Fin n) R) g) :=
    hasSubst_of_constantCoeff_zero (by rintro (k | k) <;> simp [hg])
  rw [lagrangeImplicitSystem, ← substAlgHom_apply hgs, map_sub, map_mul, substAlgHom_apply,
    substAlgHom_apply, substAlgHom_apply, subst_X hgs, subst_X hgs, Sum.elim_inr, Sum.elim_inl,
    subst_rename_inr g hg]

/-- The canonical formal power series family `g` solving `g i = X i * subst g (f i)`. -/
noncomputable def lagrangeGoodSol (f : Fin n → MvPowerSeries (Fin n) R) :
    Fin n → MvPowerSeries (Fin n) R :=
  implicitSolution (lagrangeImplicitSystem f)

/-- Definitional formula for `lagrangeGoodSol`. -/
theorem lagrangeGoodSol_def (f : Fin n → MvPowerSeries (Fin n) R) :
    lagrangeGoodSol f = implicitSolution (lagrangeImplicitSystem f) := rfl

/-- Every component of `lagrangeGoodSol f` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_lagrangeGoodSol (f : Fin n → MvPowerSeries (Fin n) R) (i : Fin n) :
    constantCoeff (lagrangeGoodSol f i) = 0 :=
  constantCoeff_implicitSolution (constantCoeff_lagrangeImplicitSystem f)
    (by rw [verticalOriginJacobian_lagrangeImplicitSystem, Matrix.det_one]; exact isUnit_one) i

/-- `lagrangeGoodSol f` satisfies `g i = X i * subst g (f i)`. -/
theorem lagrangeGoodSol_eq (f : Fin n → MvPowerSeries (Fin n) R) (i : Fin n) :
    lagrangeGoodSol f i = X i * subst (lagrangeGoodSol f) (f i) := by
  have h := subst_sumElim_implicitSolution (constantCoeff_lagrangeImplicitSystem f)
    (by rw [verticalOriginJacobian_lagrangeImplicitSystem, Matrix.det_one]; exact isUnit_one) i
  change subst (Sum.elim X (lagrangeGoodSol f)) (lagrangeImplicitSystem f i) = 0 at h
  rw [subst_sumElim_lagrangeImplicitSystem f _ (constantCoeff_lagrangeGoodSol f) i] at h
  exact sub_eq_zero.mp h

/-- Any family `g` satisfying `∀ i, g i = X i * subst g (f i)` is automatically constant-free and
equals `lagrangeGoodSol f`. -/
theorem eq_lagrangeGoodSol {f g : Fin n → MvPowerSeries (Fin n) R}
    (hg : ∀ i, g i = X i * subst g (f i)) : g = lagrangeGoodSol f := by
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i ↦ by
    rw [hg i, map_mul, constantCoeff_X, zero_mul]
  refine eq_implicitSolution_of_subst_sumElim_eq_zero (constantCoeff_lagrangeImplicitSystem f)
    (by rw [verticalOriginJacobian_lagrangeImplicitSystem, Matrix.det_one]; exact isUnit_one)
    hg0 fun i ↦ ?_
  rw [subst_sumElim_lagrangeImplicitSystem f g hg0 i, hg i, sub_self]

/-- **Existence and uniqueness** of the formal power series family `g` solving
`g_i = X_i f_i(g_1, …, g_n)` over any commutative ring `R`. -/
theorem existsUnique_lagrangeGoodSol (f : Fin n → MvPowerSeries (Fin n) R) :
    ∃! g : Fin n → MvPowerSeries (Fin n) R, ∀ i, g i = X i * subst g (f i) :=
  ⟨lagrangeGoodSol f, lagrangeGoodSol_eq f, fun _ hg ↦ eq_lagrangeGoodSol hg⟩

end ImplicitSol

/-! ### Order preservation and total-degree truncation invariance -/

section TruncationInvariance

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem le_order_mul_X {s : MvPowerSeries (Fin n) R} {m : ℕ}
    (hs : ((m : ℕ) : ℕ∞) ≤ s.order) (i : Fin n) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (X i * s).order := by
  have hX : ((1 : ℕ) : ℕ∞) ≤ (X i : MvPowerSeries (Fin n) R).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)
  have hsum : ((1 : ℕ) : ℕ∞) + ((m : ℕ) : ℕ∞) ≤ (X i : MvPowerSeries (Fin n) R).order + s.order :=
    add_le_add hX hs
  refine le_trans ?_ (le_trans hsum le_order_mul)
  exact_mod_cast (Nat.add_comm m 1).le

private theorem le_order_subst_of_le_order {g : Fin n → MvPowerSeries (Fin n) R}
    (hg : ∀ i, constantCoeff (g i) = 0) {h : MvPowerSeries (Fin n) R} {m : ℕ}
    (hh : ((m : ℕ) : ℕ∞) ≤ h.order) :
    ((m : ℕ) : ℕ∞) ≤ (subst g h).order := by
  refine nat_le_order fun d hd ↦ ?_
  have hgs := hasSubst_of_constantCoeff_zero hg
  have htrunc := MvPolynomial.ext_iff.mp
    (truncTotal_subst_eq_truncTotal_truncTotal_subst (f := h) (k := m) hg) d
  rw [coeff_truncTotal _ hd] at htrunc
  have hz : h.truncTotal m = 0 := by
    ext e
    rw [coeff_truncTotal_eq_ite]
    simp only [AddMonoidAlgebra.coeff_zero]
    split_ifs with he
    · exact coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr he) hh)
    · rfl
  have hz_subst : subst g (0 : MvPowerSeries (Fin n) R) = 0 := by
    rw [← substAlgHom_apply hgs, map_zero]
  rw [hz, MvPolynomial.coe_zero, hz_subst, map_zero, AddMonoidAlgebra.coeff_zero] at htrunc
  simpa [substAlgHom_apply] using htrunc

private theorem le_order_subst_sub_subst_zero_base {f : MvPowerSeries (Fin n) R}
    {g₁ g₂ : Fin n → MvPowerSeries (Fin n) R}
    (hg₁ : ∀ i, constantCoeff (g₁ i) = 0) (hg₂ : ∀ i, constantCoeff (g₂ i) = 0)
    {d : ℕ} (hdiff : ∀ i, ((d : ℕ) : ℕ∞) ≤ (g₁ i - g₂ i).order) :
    ((d : ℕ) : ℕ∞) ≤ (subst g₁ f - subst g₂ f).order := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hf1 : ((1 : ℕ) : ℕ∞) ≤ (f - C (constantCoeff f)).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
    have hlip := le_order_subst_sub_subst (n := d) (k := 1) hf1
      (hasSubst_of_constantCoeff_zero hg₁) (hasSubst_of_constantCoeff_zero hg₂) hg₁ hg₂ hdiff
    have hf_sub : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
    have hsub_eq : subst g₁ f - subst g₂ f =
        subst g₁ (f - C (constantCoeff f)) - subst g₂ (f - C (constantCoeff f)) := by
      conv_lhs => rw [hf_sub]
      rw [subst_add (hasSubst_of_constantCoeff_zero hg₁),
        subst_add (hasSubst_of_constantCoeff_zero hg₂), subst_C, subst_C]
      ring
    rw [hsub_eq]
    simpa [Nat.add_sub_cancel] using hlip

private theorem le_order_lagrangeGoodSol_sub (f₁ f₂ : Fin n → MvPowerSeries (Fin n) R)
    {m : ℕ} (hf : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (f₁ i - f₂ i).order) :
    ∀ d ≤ m + 1, ∀ i, ((d : ℕ) : ℕ∞) ≤ (lagrangeGoodSol f₁ i - lagrangeGoodSol f₂ i).order := by
  intro d hd
  induction d with
  | zero => intro i; simp
  | succ d ih =>
    intro i
    have ihd := ih (by omega)
    set g₁ := lagrangeGoodSol f₁
    set g₂ := lagrangeGoodSol f₂
    have hg₁ := constantCoeff_lagrangeGoodSol f₁
    have hg₂ := constantCoeff_lagrangeGoodSol f₂
    have h1 : ((d : ℕ) : ℕ∞) ≤ (subst g₁ (f₁ i) - subst g₂ (f₁ i)).order :=
      le_order_subst_sub_subst_zero_base hg₁ hg₂ ihd
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ (subst g₂ (f₁ i) - subst g₂ (f₂ i)).order := by
      have hsub : subst g₂ (f₁ i) - subst g₂ (f₂ i) = subst g₂ (f₁ i - f₂ i) := by
        rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hg₂),
          ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hg₂),
          ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hg₂), map_sub]
      rw [hsub]
      exact le_order_subst_of_le_order hg₂ (hf i)
    have h2' : ((d : ℕ) : ℕ∞) ≤ (subst g₂ (f₁ i) - subst g₂ (f₂ i)).order :=
      le_trans (Nat.cast_le.mpr (by omega)) h2
    have hsum : ((d : ℕ) : ℕ∞) ≤ (subst g₁ (f₁ i) - subst g₂ (f₂ i)).order := by
      rw [show subst g₁ (f₁ i) - subst g₂ (f₂ i) =
          (subst g₁ (f₁ i) - subst g₂ (f₁ i)) + (subst g₂ (f₁ i) - subst g₂ (f₂ i)) by ring]
      exact le_order_add h1 h2'
    change ((d + 1 : ℕ) : ℕ∞) ≤ (lagrangeGoodSol f₁ i - lagrangeGoodSol f₂ i).order
    rw [lagrangeGoodSol_eq f₁ i, lagrangeGoodSol_eq f₂ i, ← mul_sub]
    exact le_order_mul_X hsum i

private theorem le_order_ringInverse_sub {a b : MvPowerSeries (Fin n) R}
    (ha : IsUnit a) (hb : IsUnit b) {m : ℕ} (hab : ((m : ℕ) : ℕ∞) ≤ (a - b).order) :
    ((m : ℕ) : ℕ∞) ≤ (Ring.inverse a - Ring.inverse b).order := by
  have heq : Ring.inverse a - Ring.inverse b = Ring.inverse a * (b - a) * Ring.inverse b := by
    calc Ring.inverse a - Ring.inverse b
        = Ring.inverse a * (1 - a * Ring.inverse b) := by
          rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel a ha, one_mul]
      _ = Ring.inverse a * (b * Ring.inverse b - a * Ring.inverse b) := by
          rw [Ring.mul_inverse_cancel b hb]
      _ = Ring.inverse a * (b - a) * Ring.inverse b := by rw [← sub_mul, mul_assoc]
  rw [heq]
  have hba : ((m : ℕ) : ℕ∞) ≤ (b - a).order := by rw [← order_neg, neg_sub]; exact hab
  calc ((m : ℕ) : ℕ∞) = 0 + (m : ℕ∞) + 0 := by simp
    _ ≤ (Ring.inverse a).order + (b - a).order + (Ring.inverse b).order :=
        add_le_add (add_le_add bot_le hba) bot_le
    _ ≤ (Ring.inverse a * (b - a)).order + (Ring.inverse b).order :=
        add_le_add (le_order_mul (f := Ring.inverse a) (g := b - a)) le_rfl
    _ ≤ (Ring.inverse a * (b - a) * Ring.inverse b).order := le_order_mul

private theorem le_order_prod_sub {ι : Type*} (s : Finset ι)
    {a b : ι → MvPowerSeries (Fin n) R} {m : ℕ}
    (hab : ∀ i ∈ s, ((m : ℕ) : ℕ∞) ≤ (a i - b i).order) :
    ((m : ℕ) : ℕ∞) ≤ (∏ i ∈ s, a i - ∏ i ∈ s, b i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hj_ord := hab j (Finset.mem_insert_self j s)
    have hs_ord := ih fun i hi ↦ hab i (Finset.mem_insert_of_mem hi)
    rw [show a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) by ring]
    refine le_order_add ?_ ?_
    · calc ((m : ℕ) : ℕ∞) = (m : ℕ∞) + 0 := by simp
        _ ≤ (a j - b j).order + (∏ i ∈ s, a i).order :=
            add_le_add hj_ord bot_le
        _ ≤ ((a j - b j) * ∏ i ∈ s, a i).order := le_order_mul
    · calc ((m : ℕ) : ℕ∞) = 0 + (m : ℕ∞) := by simp
        _ ≤ (b j).order + (∏ i ∈ s, a i - ∏ i ∈ s, b i).order :=
            add_le_add bot_le hs_ord
        _ ≤ (b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)).order := le_order_mul

private theorem le_order_det_sub {A B : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) R)}
    {m : ℕ} (hAB : ∀ i j, ((m : ℕ) : ℕ∞) ≤ (A i j - B i j).order) :
    ((m : ℕ) : ℕ∞) ≤ (A.det - B.det).order := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine nat_le_order fun d hd ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hprod := le_order_prod_sub Finset.univ fun i _ ↦ hAB (σ i) i
  have hcoeff := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hprod)
  rw [← mul_sub, ← zsmul_eq_mul, map_zsmul, hcoeff, smul_zero]

/-- Truncating `f` and `φ` at total degree `≤ m` preserves all coefficients of total degree `≤ m`
on the left-hand side `lagrangeGoodLHS f (lagrangeGoodSol f) φ`. -/
theorem coeff_lagrangeGoodLHS_truncTotal (f : Fin n → MvPowerSeries (Fin n) R)
    (φ : MvPowerSeries (Fin n) R) {m : ℕ} {k : Fin n →₀ ℕ} (hk : k.degree ≤ m) :
    coeff k (lagrangeGoodLHS (fun i ↦ ((f i).truncTotal (m + 1) : MvPowerSeries (Fin n) R))
        (lagrangeGoodSol fun i ↦ ((f i).truncTotal (m + 1) : MvPowerSeries (Fin n) R))
        ((φ.truncTotal (m + 1) : MvPowerSeries (Fin n) R))) =
      coeff k (lagrangeGoodLHS f (lagrangeGoodSol f) φ) := by
  set f_t : Fin n → MvPowerSeries (Fin n) R :=
    fun i ↦ ((f i).truncTotal (m + 1) : MvPowerSeries (Fin n) R)
  set φ_t : MvPowerSeries (Fin n) R := (φ.truncTotal (m + 1) : MvPowerSeries (Fin n) R)
  have hf_ord : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (f i - f_t i).order := fun i ↦ by
    refine nat_le_order fun d hd ↦ ?_
    have hlt : d.degree < m + 1 := Nat.cast_lt.mp hd
    rw [map_sub, sub_eq_zero]
    exact (coeff_truncTotal (f i) hlt).symm
  have hφ_ord : ((m + 1 : ℕ) : ℕ∞) ≤ (φ - φ_t).order := by
    refine nat_le_order fun d hd ↦ ?_
    have hlt : d.degree < m + 1 := Nat.cast_lt.mp hd
    rw [map_sub, sub_eq_zero]
    exact (coeff_truncTotal φ hlt).symm
  set g := lagrangeGoodSol f
  set g_t := lagrangeGoodSol f_t
  have hg0 := constantCoeff_lagrangeGoodSol f
  have hgt0 := constantCoeff_lagrangeGoodSol f_t
  have hg_ord : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (g i - g_t i).order :=
    le_order_lagrangeGoodSol_sub f f_t hf_ord (m + 1) le_rfl
  have hnum_ord : ((m + 1 : ℕ) : ℕ∞) ≤ (subst g φ - subst g_t φ_t).order := by
    have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (subst g φ - subst g_t φ).order :=
      le_order_subst_sub_subst_zero_base hg0 hgt0 hg_ord
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ (subst g_t φ - subst g_t φ_t).order := by
      have hsub : subst g_t φ - subst g_t φ_t = subst g_t (φ - φ_t) := by
        rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hgt0),
          ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hgt0),
          ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hgt0), map_sub]
      rw [hsub]
      exact le_order_subst_of_le_order hgt0 hφ_ord
    rw [show subst g φ - subst g_t φ_t = (subst g φ - subst g_t φ) + (subst g_t φ - subst g_t φ_t)
      by ring]
    exact le_order_add h1 h2
  have hjac_ord : ∀ i j,
      ((m + 1 : ℕ) : ℕ∞) ≤ (lagrangeGoodJac f g i j - lagrangeGoodJac f_t g_t i j).order := by
    intro i j
    rw [lagrangeGoodJac_apply, lagrangeGoodJac_apply]
    have hsub : ((if i = j then 1 else 0) - X i * subst g (pderiv j (f i))) -
        ((if i = j then 1 else 0) - X i * subst g_t (pderiv j (f_t i))) =
        -(X i * (subst g (pderiv j (f i)) - subst g_t (pderiv j (f_t i)))) := by ring
    rw [hsub, order_neg]
    have h1 : ((m : ℕ) : ℕ∞) ≤ (subst g (pderiv j (f i)) - subst g_t (pderiv j (f i))).order :=
      le_order_subst_sub_subst_zero_base hg0 hgt0
        (fun l ↦ le_trans (Nat.cast_le.mpr (Nat.le_succ m)) (hg_ord l))
    have h2 : ((m : ℕ) : ℕ∞) ≤
        (subst g_t (pderiv j (f i)) - subst g_t (pderiv j (f_t i))).order := by
      have hp_ord : ((m : ℕ) : ℕ∞) ≤ (pderiv j (f i) - pderiv j (f_t i)).order := by
        rw [← map_sub]
        exact le_order_pderiv (hf_ord i) j
      have hsub2 : subst g_t (pderiv j (f i)) - subst g_t (pderiv j (f_t i)) =
          subst g_t (pderiv j (f i) - pderiv j (f_t i)) := by
        rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hgt0),
          ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hgt0),
          ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hgt0), map_sub]
      rw [hsub2]
      exact le_order_subst_of_le_order hgt0 hp_ord
    have hsum : ((m : ℕ) : ℕ∞) ≤
        (subst g (pderiv j (f i)) - subst g_t (pderiv j (f_t i))).order := by
      rw [show subst g (pderiv j (f i)) - subst g_t (pderiv j (f_t i)) =
          (subst g (pderiv j (f i)) - subst g_t (pderiv j (f i))) +
          (subst g_t (pderiv j (f i)) - subst g_t (pderiv j (f_t i))) by ring]
      exact le_order_add h1 h2
    exact le_order_mul_X hsum i
  have hinv_ord : ((m + 1 : ℕ) : ℕ∞) ≤
      (Ring.inverse (lagrangeGoodJac f g).det - Ring.inverse (lagrangeGoodJac f_t g_t).det).order :=
    le_order_ringInverse_sub (isUnit_det_lagrangeGoodJac f g)
      (isUnit_det_lagrangeGoodJac f_t g_t) (le_order_det_sub hjac_ord)
  have hlhs_ord : ((m + 1 : ℕ) : ℕ∞) ≤
      (lagrangeGoodLHS f g φ - lagrangeGoodLHS f_t g_t φ_t).order := by
    rw [lagrangeGoodLHS_def, lagrangeGoodLHS_def,
      show subst g φ * Ring.inverse (lagrangeGoodJac f g).det -
        subst g_t φ_t * Ring.inverse (lagrangeGoodJac f_t g_t).det =
        (subst g φ - subst g_t φ_t) * Ring.inverse (lagrangeGoodJac f g).det +
        subst g_t φ_t * (Ring.inverse (lagrangeGoodJac f g).det -
          Ring.inverse (lagrangeGoodJac f_t g_t).det) by ring]
    refine le_order_add ?_ ?_
    · calc ((m + 1 : ℕ) : ℕ∞) = (m + 1 : ℕ∞) + 0 := by simp
        _ ≤ (subst g φ - subst g_t φ_t).order + (Ring.inverse (lagrangeGoodJac f g).det).order :=
            add_le_add hnum_ord bot_le
        _ ≤ _ := le_order_mul
    · calc ((m + 1 : ℕ) : ℕ∞) = 0 + (m + 1 : ℕ∞) := by simp
        _ ≤ (subst g_t φ_t).order + (Ring.inverse (lagrangeGoodJac f g).det -
              Ring.inverse (lagrangeGoodJac f_t g_t).det).order :=
            add_le_add bot_le hinv_ord
        _ ≤ _ := le_order_mul
  have h0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le hk)) hlhs_ord)
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- Truncating `f` and `φ` at total degree `≤ m` preserves all coefficients of total degree `≤ m`
on the right-hand side `φ * ∏ i, f i ^ k i`. -/
theorem coeff_lagrangeGoodRHS_truncTotal (f : Fin n → MvPowerSeries (Fin n) R)
    (φ : MvPowerSeries (Fin n) R) {m : ℕ} {k : Fin n →₀ ℕ} (hk : k.degree ≤ m) :
    coeff k (((φ.truncTotal (m + 1) : MvPowerSeries (Fin n) R)) *
        ∏ i : Fin n, ((f i).truncTotal (m + 1) : MvPowerSeries (Fin n) R) ^ k i) =
      coeff k (φ * ∏ i : Fin n, f i ^ k i) := by
  set f_t : Fin n → MvPowerSeries (Fin n) R :=
    fun i ↦ ((f i).truncTotal (m + 1) : MvPowerSeries (Fin n) R)
  set φ_t : MvPowerSeries (Fin n) R := (φ.truncTotal (m + 1) : MvPowerSeries (Fin n) R)
  have hf_ord : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (f i - f_t i).order := fun i ↦ by
    refine nat_le_order fun d hd ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact (coeff_truncTotal (f i) (Nat.cast_lt.mp hd)).symm
  have hφ_ord : ((m + 1 : ℕ) : ℕ∞) ≤ (φ - φ_t).order := by
    refine nat_le_order fun d hd ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact (coeff_truncTotal φ (Nat.cast_lt.mp hd)).symm
  have hpow_ord : ∀ i, ((m + 1 : ℕ) : ℕ∞) ≤ (f i ^ k i - f_t i ^ k i).order := fun i ↦ by
    have hpow := le_order_prod_sub (Finset.range (k i)) (a := fun _ ↦ f i) (b := fun _ ↦ f_t i)
      fun _ _ ↦ hf_ord i
    simpa [Finset.prod_const, Finset.card_range] using hpow
  have hprod_ord : ((m + 1 : ℕ) : ℕ∞) ≤
      (∏ i : Fin n, f i ^ k i - ∏ i : Fin n, f_t i ^ k i).order :=
    le_order_prod_sub Finset.univ fun i _ ↦ hpow_ord i
  have hrhs_ord : ((m + 1 : ℕ) : ℕ∞) ≤
      (φ * ∏ i : Fin n, f i ^ k i - φ_t * ∏ i : Fin n, f_t i ^ k i).order := by
    rw [show φ * ∏ i, f i ^ k i - φ_t * ∏ i, f_t i ^ k i =
        (φ - φ_t) * ∏ i, f i ^ k i + φ_t * (∏ i, f i ^ k i - ∏ i, f_t i ^ k i) by ring]
    refine le_order_add ?_ ?_
    · calc ((m + 1 : ℕ) : ℕ∞) = (m + 1 : ℕ∞) + 0 := by simp
        _ ≤ (φ - φ_t).order + (∏ i, f i ^ k i).order :=
            add_le_add hφ_ord bot_le
        _ ≤ _ := le_order_mul
    · calc ((m + 1 : ℕ) : ℕ∞) = 0 + (m + 1 : ℕ∞) := by simp
        _ ≤ φ_t.order + (∏ i, f i ^ k i - ∏ i, f_t i ^ k i).order :=
            add_le_add bot_le hprod_ord
        _ ≤ _ := le_order_mul
  have h0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le hk)) hrhs_ord)
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

end TruncationInvariance

/-! ### Base change and universal transfer from real polynomials -/

section BaseChangeAndTransfer

/-- Coefficientwise base change along `α : R →+* S` commutes with `lagrangeGoodSol`. -/
theorem map_lagrangeGoodSol {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (f : Fin n → MvPowerSeries (Fin n) R) (i : Fin n) :
    MvPowerSeries.map α (lagrangeGoodSol f i) =
      lagrangeGoodSol (fun j ↦ MvPowerSeries.map α (f j)) i := by
  have hg0 := constantCoeff_lagrangeGoodSol f
  have hgs : HasSubst (lagrangeGoodSol f) := hasSubst_of_constantCoeff_zero hg0
  have heq : ∀ j, MvPowerSeries.map α (lagrangeGoodSol f j) =
      X j * subst (fun l ↦ MvPowerSeries.map α (lagrangeGoodSol f l))
        (MvPowerSeries.map α (f j)) := fun j ↦ by
    conv_lhs => rw [lagrangeGoodSol_eq f j]
    rw [map_mul, map_X, map_subst hgs]
  exact congrFun (eq_lagrangeGoodSol heq) i

/-- Coefficientwise base change commutes with `pderiv`. -/
private theorem map_pderiv_eq {σ R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) (j : σ)
    (s : MvPowerSeries σ R) :
    MvPowerSeries.map α (pderiv j s) = pderiv j (MvPowerSeries.map α s) := by
  ext d
  rw [coeff_map, coeff_pderiv, coeff_pderiv, map_mul, map_add, map_natCast, map_one, coeff_map]

/-- Coefficientwise base change commutes with `lagrangeGoodLHS`. -/
theorem map_lagrangeGoodLHS {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (f : Fin n → MvPowerSeries (Fin n) R) (φ : MvPowerSeries (Fin n) R) :
    MvPowerSeries.map α (lagrangeGoodLHS f (lagrangeGoodSol f) φ) =
      lagrangeGoodLHS (fun i ↦ MvPowerSeries.map α (f i))
        (lagrangeGoodSol fun i ↦ MvPowerSeries.map α (f i)) (MvPowerSeries.map α φ) := by
  have hg0 := constantCoeff_lagrangeGoodSol f
  have hgs : HasSubst (lagrangeGoodSol f) := hasSubst_of_constantCoeff_zero hg0
  have hsol : (fun l ↦ MvPowerSeries.map α (lagrangeGoodSol f l)) =
      lagrangeGoodSol (fun j ↦ MvPowerSeries.map α (f j)) :=
    funext (map_lagrangeGoodSol α f)
  have hjac : ∀ i j, MvPowerSeries.map α (lagrangeGoodJac f (lagrangeGoodSol f) i j) =
      lagrangeGoodJac (fun i ↦ MvPowerSeries.map α (f i))
        (lagrangeGoodSol fun i ↦ MvPowerSeries.map α (f i)) i j := by
    intro i j
    rw [lagrangeGoodJac_apply, lagrangeGoodJac_apply, map_sub]
    have hdelta : MvPowerSeries.map α (if i = j then (1 : MvPowerSeries (Fin n) R) else 0) =
        if i = j then 1 else 0 := by split_ifs <;> simp
    rw [hdelta, map_mul, map_X, map_subst hgs, hsol, map_pderiv_eq]
  have hdet : MvPowerSeries.map α (lagrangeGoodJac f (lagrangeGoodSol f)).det =
      (lagrangeGoodJac (fun i ↦ MvPowerSeries.map α (f i))
        (lagrangeGoodSol fun i ↦ MvPowerSeries.map α (f i))).det := by
    rw [RingHom.map_det]
    congr 1
    exact Matrix.ext fun i j ↦ hjac i j
  have hunit := isUnit_det_lagrangeGoodJac f (lagrangeGoodSol f)
  have hunitS := isUnit_det_lagrangeGoodJac (fun i ↦ MvPowerSeries.map α (f i))
    (lagrangeGoodSol fun i ↦ MvPowerSeries.map α (f i))
  have hinv : MvPowerSeries.map α (Ring.inverse (lagrangeGoodJac f (lagrangeGoodSol f)).det) =
      Ring.inverse (lagrangeGoodJac (fun i ↦ MvPowerSeries.map α (f i))
        (lagrangeGoodSol fun i ↦ MvPowerSeries.map α (f i))).det := by
    have hmul : (lagrangeGoodJac (fun i ↦ MvPowerSeries.map α (f i))
          (lagrangeGoodSol fun i ↦ MvPowerSeries.map α (f i))).det *
        MvPowerSeries.map α (Ring.inverse (lagrangeGoodJac f (lagrangeGoodSol f)).det) = 1 := by
      rw [← hdet, ← map_mul, Ring.mul_inverse_cancel _ hunit, map_one]
    exact (hunitS.mul_left_cancel (hmul.trans (Ring.mul_inverse_cancel _ hunitS).symm))
  rw [lagrangeGoodLHS_def, lagrangeGoodLHS_def, map_mul, map_subst hgs, hsol, hinv]

private noncomputable def univDegFinset (n m : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_lt (n := m + 1) (σ := Fin n)).toFinset

private lemma mem_univDegFinset {n m : ℕ} {e : Fin n →₀ ℕ} :
    e ∈ univDegFinset n m ↔ e.degree < m + 1 := by
  simp [univDegFinset]

private noncomputable def univF (n m : ℕ) :
    Fin n → MvPolynomial (Fin n)
      (MvPolynomial ((Fin n × univDegFinset n m) ⊕ univDegFinset n m) ℤ) :=
  fun i ↦ ∑ d : univDegFinset n m, MvPolynomial.monomial d.1 (MvPolynomial.X (Sum.inl (i, d)))

private noncomputable def univPhi (n m : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial ((Fin n × univDegFinset n m) ⊕ univDegFinset n m) ℤ) :=
  ∑ d : univDegFinset n m, MvPolynomial.monomial d.1 (MvPolynomial.X (Sum.inr d))

private noncomputable def univPDiff {n : ℕ} (k : Fin n →₀ ℕ) :
    MvPolynomial ((Fin n × univDegFinset n k.degree) ⊕ univDegFinset n k.degree) ℤ :=
  coeff k (lagrangeGoodLHS (fun i ↦ (univF n k.degree i : MvPowerSeries (Fin n) _))
    (lagrangeGoodSol fun i ↦ (univF n k.degree i : MvPowerSeries (Fin n) _))
    (univPhi n k.degree : MvPowerSeries (Fin n) _)) -
  coeff k ((univPhi n k.degree : MvPowerSeries (Fin n) _) *
    ∏ i : Fin n, (univF n k.degree i : MvPowerSeries (Fin n) _) ^ k i)

private theorem eval_univPDiff {n : ℕ} (k : Fin n →₀ ℕ) {A : Type*} [CommRing A]
    (c : ((Fin n × univDegFinset n k.degree) ⊕ univDegFinset n k.degree) → A)
    (fA : Fin n → MvPowerSeries (Fin n) A) (φA : MvPowerSeries (Fin n) A)
    (hcf : ∀ i (d : univDegFinset n k.degree), c (Sum.inl (i, d)) = coeff d.1 (fA i))
    (hcφ : ∀ d : univDegFinset n k.degree, c (Sum.inr d) = coeff d.1 φA) :
    MvPolynomial.eval c (MvPolynomial.map (Int.castRingHom A) (univPDiff k)) =
      coeff k (lagrangeGoodLHS fA (lagrangeGoodSol fA) φA) -
        coeff k (φA * ∏ i : Fin n, fA i ^ k i) := by
  classical
  let α : MvPolynomial ((Fin n × univDegFinset n k.degree) ⊕ univDegFinset n k.degree) ℤ →+* A :=
    MvPolynomial.eval₂Hom (Int.castRingHom A) c
  have hf_map : ∀ i, MvPowerSeries.map α (univF n k.degree i : MvPowerSeries (Fin n) _) =
      ((fA i).truncTotal (k.degree + 1) : MvPowerSeries (Fin n) A) := fun i ↦ by
    ext e
    rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
    simp only [univF, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : e.degree ≤ k.degree
    · have he_lt : e.degree < k.degree + 1 := Nat.lt_succ_of_le he
      have heS : e ∈ univDegFinset n k.degree := mem_univDegFinset.mpr he_lt
      rw [ite_eq_left he_lt]
      have hsum : (∑ d : univDegFinset n k.degree,
            if d.1 = e then MvPolynomial.X (Sum.inl (i, d))
            else (0 : MvPolynomial ((Fin n × univDegFinset n k.degree) ⊕
              univDegFinset n k.degree) ℤ)) =
          MvPolynomial.X (Sum.inl (i, ⟨e, heS⟩)) := by
        rw [Finset.sum_eq_single ⟨e, heS⟩]
        · simp
        · intro d _ hd
          exact ite_eq_right (fun h ↦ hd (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      simpa only [α, MvPolynomial.eval₂Hom_X'] using hcf i ⟨e, heS⟩
    · rw [ite_eq_right (by omega)]
      have hsum : (∑ d : univDegFinset n k.degree,
            if d.1 = e then MvPolynomial.X (Sum.inl (i, d))
            else (0 : MvPolynomial ((Fin n × univDegFinset n k.degree) ⊕
              univDegFinset n k.degree) ℤ)) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun h ↦ by
          have hdS : d.1.degree < k.degree + 1 := mem_univDegFinset.mp d.2
          subst h
          omega
      rw [hsum, map_zero]
  have hφ_map : MvPowerSeries.map α (univPhi n k.degree : MvPowerSeries (Fin n) _) =
      ((φA.truncTotal (k.degree + 1) : MvPowerSeries (Fin n) A)) := by
    ext e
    rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
    simp only [univPhi, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : e.degree ≤ k.degree
    · have he_lt : e.degree < k.degree + 1 := Nat.lt_succ_of_le he
      have heS : e ∈ univDegFinset n k.degree := mem_univDegFinset.mpr he_lt
      rw [ite_eq_left he_lt]
      have hsum : (∑ d : univDegFinset n k.degree,
            if d.1 = e then MvPolynomial.X (Sum.inr d)
            else (0 : MvPolynomial ((Fin n × univDegFinset n k.degree) ⊕
              univDegFinset n k.degree) ℤ)) =
          MvPolynomial.X (Sum.inr ⟨e, heS⟩) := by
        rw [Finset.sum_eq_single ⟨e, heS⟩]
        · simp
        · intro d _ hd
          exact ite_eq_right (fun h ↦ hd (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      simpa only [α, MvPolynomial.eval₂Hom_X'] using hcφ ⟨e, heS⟩
    · rw [ite_eq_right (by omega)]
      have hsum : (∑ d : univDegFinset n k.degree,
            if d.1 = e then MvPolynomial.X (Sum.inr d)
            else (0 : MvPolynomial ((Fin n × univDegFinset n k.degree) ⊕
              univDegFinset n k.degree) ℤ)) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun h ↦ by
          have hdS : d.1.degree < k.degree + 1 := mem_univDegFinset.mp d.2
          subst h
          omega
      rw [hsum, map_zero]
  have hlhs : α (coeff k (lagrangeGoodLHS (fun i ↦ (univF n k.degree i : MvPowerSeries (Fin n) _))
      (lagrangeGoodSol fun i ↦ (univF n k.degree i : MvPowerSeries (Fin n) _))
      (univPhi n k.degree : MvPowerSeries (Fin n) _))) =
      coeff k (lagrangeGoodLHS fA (lagrangeGoodSol fA) φA) := by
    rw [← coeff_map, map_lagrangeGoodLHS α]
    simp_rw [hf_map, hφ_map]
    exact coeff_lagrangeGoodLHS_truncTotal fA φA le_rfl
  have hrhs : α (coeff k ((univPhi n k.degree : MvPowerSeries (Fin n) _) *
      ∏ i : Fin n, (univF n k.degree i : MvPowerSeries (Fin n) _) ^ k i)) =
      coeff k (φA * ∏ i : Fin n, fA i ^ k i) := by
    rw [← coeff_map, map_mul, map_prod]
    simp_rw [map_pow, hf_map, hφ_map]
    exact coeff_lagrangeGoodRHS_truncTotal fA φA le_rfl
  have hα : α (univPDiff k) =
      MvPolynomial.eval c (MvPolynomial.map (Int.castRingHom A) (univPDiff k)) := by
    rw [MvPolynomial.eval_map]
    rfl
  rw [← hα, univPDiff, map_sub, hlhs, hrhs]

/-- **Universal transfer of the Lagrange–Good formula**: if the coefficient identity holds for all
multivariate polynomials `f, φ` over `ℝ`, then it holds for all formal power series `f, φ` over any
commutative ring `R`. -/
theorem lagrangeGood_of_real_poly {n : ℕ} (k : Fin n →₀ ℕ)
    (hreal : ∀ (f : Fin n → MvPolynomial (Fin n) ℝ) (φ : MvPolynomial (Fin n) ℝ),
      coeff k (lagrangeGoodLHS (fun i ↦ (f i : MvPowerSeries (Fin n) ℝ))
        (lagrangeGoodSol fun i ↦ (f i : MvPowerSeries (Fin n) ℝ)) (φ : MvPowerSeries (Fin n) ℝ)) =
      coeff k ((φ : MvPowerSeries (Fin n) ℝ) *
        ∏ i : Fin n, (f i : MvPowerSeries (Fin n) ℝ) ^ k i))
    {R : Type*} [CommRing R] (f : Fin n → MvPowerSeries (Fin n) R)
    (φ : MvPowerSeries (Fin n) R) :
    coeff k (lagrangeGoodLHS f (lagrangeGoodSol f) φ) =
      coeff k (φ * ∏ i : Fin n, f i ^ k i) := by
  classical
  let S := univDegFinset n k.degree
  have hP_real : MvPolynomial.map (Int.castRingHom ℝ) (univPDiff k) = 0 := by
    refine MvPolynomial.funext fun c ↦ ?_
    let fR : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦
      ∑ d : S, MvPolynomial.monomial d.1 (c (Sum.inl (i, d)))
    let φR : MvPolynomial (Fin n) ℝ := ∑ d : S, MvPolynomial.monomial d.1 (c (Sum.inr d))
    have hcf : ∀ i (d : S), c (Sum.inl (i, d)) = coeff d.1 (fR i : MvPowerSeries (Fin n) ℝ) := by
      intro i d
      rw [MvPolynomial.coeff_coe]
      simp only [fR, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; exact ite_eq_right (fun h ↦ hed (Subtype.ext h))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcφ : ∀ d : S, c (Sum.inr d) = coeff d.1 (φR : MvPowerSeries (Fin n) ℝ) := by
      intro d
      rw [MvPolynomial.coeff_coe]
      simp only [φR, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; exact ite_eq_right (fun h ↦ hed (Subtype.ext h))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [eval_univPDiff k c (fun i ↦ (fR i : MvPowerSeries (Fin n) ℝ))
      (φR : MvPowerSeries (Fin n) ℝ) hcf hcφ, hreal fR φR, sub_self, map_zero]
  have hP0 : univPDiff k = 0 := MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    (by simpa using hP_real)
  let cR : ((Fin n × S) ⊕ S) → R := Sum.elim (fun p ↦ coeff p.2.1 (f p.1)) (fun d ↦ coeff d.1 φ)
  have hres := eval_univPDiff k cR f φ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  rw [hP0, map_zero, map_zero] at hres
  exact sub_eq_zero.mp hres.symm

end BaseChangeAndTransfer

end Papers.arxiv_2311_05654


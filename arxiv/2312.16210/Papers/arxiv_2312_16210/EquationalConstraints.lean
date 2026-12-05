module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v1), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.InertiaForm
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Geometry.RealAlgebraic.Projection.McCallum.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import TauCeti.RingTheory.Polynomial.Resultant.Product
public import TauCeti.RingTheory.Polynomial.SquarefreeBasis

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Topology.Algebra.MvPolynomial.OrderAt

/-!
# Equational Constraints, Semi-Restricted Projection, and Degree Bounds

Formalization of Subsections 4.1, 4.3 (`\label{subsec:simpleMres}` &
`\label{subsec:Issue}`), and Section 7.1 of Davenport, England, McCallum, and
Uncu, *Iterated Resultants and Rational Functions in Real Quantifier Elimination*
(`arXiv:2312.16210v1`), including the resultant-discriminant redundancy
`resultant_sq_dvd_discr_mul`, Remark 4.2 Issues C/D, and general variable-degree bounds for
univariate resultants and discriminants. All results hold strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). See
`Papers/arxiv_2312_16210/EquationalComplexity.lean` for Subsections 4.2, 4.4, 4.5, and 4.6.
-/

public section

namespace Papers.arxiv_2312_16210

open MvPolynomial

/-! ### 1. Equational Constraints and Implicit Resultant Constraints (Subsections 4.1 & 4.3) -/

/-- Definition 4.1: `f` is an *equational constraint* for `Φ` if
`Φ x → f(x) = 0`. -/
def IsEquationalConstraint {n : ℕ} (Φ : (Fin n → ℝ) → Prop)
    (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x, Φ x → MvPolynomial.eval x f = 0

@[simp] theorem isEquationalConstraint_iff {n : ℕ} (Φ : (Fin n → ℝ) → Prop)
    (f : MvPolynomial (Fin n) ℝ) :
    IsEquationalConstraint Φ f ↔ ∀ x, Φ x → MvPolynomial.eval x f = 0 := by rfl

/-- An explicit conjunct `f(x) = 0` in `Φ` is an equational constraint of `Φ`. -/
theorem isEquationalConstraint_of_conj {n : ℕ} {Φ Ψ : (Fin n → ℝ) → Prop}
    {f : MvPolynomial (Fin n) ℝ} (h : ∀ x, Φ x → MvPolynomial.eval x f = 0 ∧ Ψ x) :
    IsEquationalConstraint Φ f := fun x hx ↦ (h x hx).1

/-- Any polynomial multiple of an equational constraint is an equational constraint. -/
theorem isEquationalConstraint_mul_left {n : ℕ} {Φ : (Fin n → ℝ) → Prop}
    {f g : MvPolynomial (Fin n) ℝ} (hf : IsEquationalConstraint Φ f) :
    IsEquationalConstraint Φ (g * f) := fun x hx ↦ by simp [hf x hx]

/-- Any multiple `A` of an equational constraint `B` (`B ∣ A`) is an equational constraint. -/
theorem isEquationalConstraint_of_dvd {n : ℕ} {Φ : (Fin n → ℝ) → Prop}
    {B A : MvPolynomial (Fin n) ℝ} (hB : IsEquationalConstraint Φ B) (hdvd : B ∣ A) :
    IsEquationalConstraint Φ A := by rcases hdvd with ⟨Q, rfl⟩; intro x hx; simp [hB x hx]

/-- View `f ∈ R[x₀, …, xₙ]` as a univariate polynomial in `xₙ` over `R[x₀, …, xₙ₋₁]`. -/
noncomputable def elimLast {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.finSuccEquiv' R (Fin.last n) f

theorem elimLast_def {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R) :
    elimLast f = MvPolynomial.finSuccEquiv' R (Fin.last n) f := by rfl

@[simp] theorem elimLast_zero {R : Type*} [CommRing R] {n : ℕ} :
    elimLast (0 : MvPolynomial (Fin (n + 1)) R) = 0 := map_zero _
@[simp] theorem elimLast_one {R : Type*} [CommRing R] {n : ℕ} :
    elimLast (1 : MvPolynomial (Fin (n + 1)) R) = 1 := map_one _
@[simp] theorem elimLast_add {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) R) :
    elimLast (f + g) = elimLast f + elimLast g := map_add _ f g
@[simp] theorem elimLast_sub {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) R) :
    elimLast (f - g) = elimLast f - elimLast g := map_sub _ f g
@[simp] theorem elimLast_neg {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R) :
    elimLast (-f) = -elimLast f := map_neg _ f
@[simp] theorem elimLast_mul {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) R) :
    elimLast (f * g) = elimLast f * elimLast g := map_mul _ f g
@[simp] theorem elimLast_pow {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R)
    (k : ℕ) : elimLast (f ^ k) = elimLast f ^ k := map_pow _ f k
@[simp] theorem elimLast_C {R : Type*} [CommRing R] {n : ℕ} (r : R) :
    elimLast (C r : MvPolynomial (Fin (n + 1)) R) = Polynomial.C (C r) := by simp [elimLast_def]
@[simp] theorem elimLast_X_last {R : Type*} [CommRing R] {n : ℕ} :
    elimLast (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) = Polynomial.X := by
  simp [elimLast_def]
@[simp] theorem elimLast_X_castSucc {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    elimLast (X i.castSucc : MvPolynomial (Fin (n + 1)) R) = Polynomial.C (X i) := by
  simpa [elimLast_def] using MvPolynomial.finSuccEquiv'_X_succAbove (R := R) (Fin.last n) i
@[simp] theorem elimLast_rename_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (g : MvPolynomial (Fin n) R) : elimLast (rename Fin.castSucc g) = Polynomial.C g := by
  simpa [elimLast_def] using MvPolynomial.finSuccEquiv'_rename_succAbove (R := R) (Fin.last n) g

@[simp] theorem eval_elimLast_map {R : Type*} [CommRing R] {n : ℕ}
    (x' : Fin n → R) (t : R) (f : MvPolynomial (Fin (n + 1)) R) :
    ((elimLast f).map (MvPolynomial.eval x')).eval t = MvPolynomial.eval (Fin.snoc x' t) f := by
  have h := MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id R) (Fin.last n) x' t f
  have hev : eval₂Hom (RingHom.id R) x' = MvPolynomial.eval x' := by ext <;> simp
  rwa [← elimLast_def, hev, Fin.insertNth_last] at h

private lemma elimLast_eq_finSuccEquiv_rename {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    elimLast f = MvPolynomial.finSuccEquiv R n (rename (finRotate (n + 1)) f) := by
  have h : (MvPolynomial.finSuccEquiv' R (Fin.last n)).toAlgHom =
      (MvPolynomial.finSuccEquiv R n).toAlgHom.comp (rename (finRotate (n + 1))) := by
    refine algHom_ext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv'_X_self, MvPolynomial.finSuccEquiv_X_zero]
    · rw [AlgHom.coe_comp, Function.comp_apply, rename_X, AlgEquiv.coe_toAlgHom,
        AlgEquiv.coe_toAlgHom, show finRotate (n + 1) j.castSucc = j.succ by simp,
        MvPolynomial.finSuccEquiv_X_succ, ← Fin.succAbove_last,
        MvPolynomial.finSuccEquiv'_X_succAbove]
  exact DFunLike.congr_fun h f

@[simp] theorem natDegree_elimLast {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : (elimLast f).natDegree = f.degreeOf (Fin.last n) := by
  rw [elimLast_eq_finSuccEquiv_rename, MvPolynomial.natDegree_finSuccEquiv,
    ← show finRotate (n + 1) (Fin.last n) = 0 by simp,
    MvPolynomial.degreeOf_rename_of_injective (finRotate (n + 1)).injective]

theorem degreeOf_coeff_elimLast_le {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (v : Fin n) (k : ℕ) :
    ((elimLast f).coeff k).degreeOf v ≤ f.degreeOf v.castSucc := by
  rw [elimLast_eq_finSuccEquiv_rename]
  refine (MvPolynomial.degreeOf_coeff_finSuccEquiv _ v k).trans ?_
  rw [← show finRotate (n + 1) v.castSucc = v.succ by simp,
    MvPolynomial.degreeOf_rename_of_injective (finRotate (n + 1)).injective]

/-- Univariate Sylvester resultant `res_{xₙ}(f, g)` eliminating `xₙ`. -/
noncomputable def mvResLast {R : Type*} [CommRing R] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  Polynomial.resultant (elimLast f) (elimLast g)
theorem mvResLast_def {R : Type*} [CommRing R] {n : ℕ} (f g : MvPolynomial (Fin (n + 1)) R) :
    mvResLast f g = Polynomial.resultant (elimLast f) (elimLast g) := by rfl

/-- Univariate discriminant `disc_{xₙ}(f)` eliminating `xₙ`. -/
noncomputable def mvDiscLast {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R := (elimLast f).discr
theorem mvDiscLast_def {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R) :
    mvDiscLast f = (elimLast f).discr := by rfl

/-- **Implicit equational constraint via univariate resultant**: if `f₁, f₂` constrain `Φ` and one
has positive `xₙ`-degree, then `res_{xₙ}(f₁, f₂)` constrains `∃ xₙ, Φ(x', xₙ)`. -/
theorem isEquationalConstraint_mvResLast {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → Prop}
    {f₁ f₂ : MvPolynomial (Fin (n + 1)) ℝ}
    (hf₁ : IsEquationalConstraint Φ f₁) (hf₂ : IsEquationalConstraint Φ f₂)
    (hdeg : 0 < f₁.degreeOf (Fin.last n) ∨ 0 < f₂.degreeOf (Fin.last n)) :
    IsEquationalConstraint (fun x' ↦ ∃ t : ℝ, Φ (Fin.snoc x' t)) (mvResLast f₁ f₂) := by
  intro x' ⟨t, ht⟩
  have h1 : ((elimLast f₁).map (MvPolynomial.eval x')).eval t = 0 := by
    rw [eval_elimLast_map]; exact hf₁ _ ht
  have h2 : ((elimLast f₂).map (MvPolynomial.eval x')).eval t = 0 := by
    rw [eval_elimLast_map]; exact hf₂ _ ht
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    ((elimLast f₁).map (MvPolynomial.eval x')) ((elimLast f₂).map (MvPolynomial.eval x'))
    Polynomial.natDegree_map_le Polynomial.natDegree_map_le (by
      rcases hdeg with h | h <;> [left; right] <;> rw [natDegree_elimLast] <;> exact h.ne')
  have hC := congrArg (Polynomial.eval t) hpq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, h1, h2, zero_mul, add_zero,
    Polynomial.eval_C, Polynomial.resultant_map_map] at hC
  rw [mvResLast_def]; exact hC.symm

/-- Ambient-variable form of `isEquationalConstraint_mvResLast`. -/
theorem isEquationalConstraint_rename_mvResLast {n : ℕ} {Φ : (Fin (n + 1) → ℝ) → Prop}
    {f₁ f₂ : MvPolynomial (Fin (n + 1)) ℝ}
    (hf₁ : IsEquationalConstraint Φ f₁) (hf₂ : IsEquationalConstraint Φ f₂)
    (hdeg : 0 < f₁.degreeOf (Fin.last n) ∨ 0 < f₂.degreeOf (Fin.last n)) :
    IsEquationalConstraint Φ (rename Fin.castSucc (mvResLast f₁ f₂)) := fun x hx ↦ by
  have hsnoc : Fin.snoc (x ∘ Fin.castSucc) (x (Fin.last n)) = x := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [MvPolynomial.eval_rename]
  exact isEquationalConstraint_mvResLast hf₁ hf₂ hdeg _ ⟨x (Fin.last n), by rwa [hsnoc]⟩

private def finSplitSumEquiv (s r : ℕ) : Fin (s + r) ≃ Fin r ⊕ Fin s :=
  finSumFinEquiv.symm.trans (Equiv.sumComm (Fin s) (Fin r))

/-- Canonical `R`-algebra isomorphism `R[x₀, …, x_{s-1}, y₀, …, y_{r-1}] ≃ₐ R[x][y]`. -/
noncomputable def splitLastEquiv (R : Type*) [CommRing R] (s r : ℕ) :
    MvPolynomial (Fin (s + r)) R ≃ₐ[R] MvPolynomial (Fin r) (MvPolynomial (Fin s) R) :=
  (renameEquiv R (finSplitSumEquiv s r)).trans (sumAlgEquiv R (Fin r) (Fin s))

@[simp] theorem splitLastEquiv_C {R : Type*} [CommRing R] {s r : ℕ} (a : R) :
    splitLastEquiv R s r (C a) = C (C a) := by simp [splitLastEquiv]
@[simp] theorem splitLastEquiv_X_castAdd {R : Type*} [CommRing R] {s r : ℕ} (i : Fin s) :
    splitLastEquiv R s r (X (Fin.castAdd r i)) = C (X i) := by
  simp [splitLastEquiv, finSplitSumEquiv]
@[simp] theorem splitLastEquiv_X_natAdd {R : Type*} [CommRing R] {s r : ℕ} (j : Fin r) :
    splitLastEquiv R s r (X (Fin.natAdd s j)) = X j := by simp [splitLastEquiv, finSplitSumEquiv]

theorem eval_map_eval_splitLastEquiv {R : Type*} [CommRing R] {s r : ℕ}
    (x' : Fin s → R) (y : Fin r → R) (f : MvPolynomial (Fin (s + r)) R) :
    MvPolynomial.eval y (MvPolynomial.map (MvPolynomial.eval x') (splitLastEquiv R s r f)) =
      MvPolynomial.eval (Fin.append x' y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, eval_mul, eval_mul, hp]; congr 1; induction k using Fin.addCases <;> simp

/-- Multivariate resultant `res_{y₀, …, y_{r-1}}(f₀, …, fᵣ)` eliminating the last `r` vars. -/
noncomputable def mvMultiResLast {R : Type*} [CommRing R] {s r : ℕ}
    (d : Fin (r + 1) → ℕ) (hd : ∀ k, 0 < d k)
    (f : Fin (r + 1) → MvPolynomial (Fin (s + r)) R) : MvPolynomial (Fin s) R :=
  MvPolynomial.affineMultivariateResultant d hd (fun k ↦ splitLastEquiv R s r (f k))

theorem mvMultiResLast_def {R : Type*} [CommRing R] {s r : ℕ}
    (d : Fin (r + 1) → ℕ) (hd : ∀ k, 0 < d k)
    (f : Fin (r + 1) → MvPolynomial (Fin (s + r)) R) :
    mvMultiResLast d hd f =
      MvPolynomial.affineMultivariateResultant d hd (fun k ↦ splitLastEquiv R s r (f k)) := by
  rfl

private lemma totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm ↦ MvPolynomial.le_totalDegree ?_
  rw [mem_support_iff, coeff_map] at hm
  exact mem_support_iff.mpr fun h ↦ hm (by rw [h, map_zero])

/-- **Implicit equational constraint via multivariate resultant** (Section 4.3, line 375). -/
theorem isEquationalConstraint_mvMultiResLast {s r : ℕ}
    {Φ : (Fin (s + r) → ℝ) → Prop} {d : Fin (r + 1) → ℕ} (hd : ∀ k, 0 < d k)
    {f : Fin (r + 1) → MvPolynomial (Fin (s + r)) ℝ}
    (hf : ∀ k, IsEquationalConstraint Φ (f k))
    (hdeg : ∀ k, (splitLastEquiv ℝ s r (f k)).totalDegree ≤ d k) :
    IsEquationalConstraint (fun x' ↦ ∃ y : Fin r → ℝ, Φ (Fin.append x' y))
      (mvMultiResLast d hd f) := by
  intro x' ⟨y, hy⟩
  rw [mvMultiResLast_def]
  change (MvPolynomial.eval x' : MvPolynomial (Fin s) ℝ →+* ℝ)
      (MvPolynomial.affineMultivariateResultant d hd fun k ↦ splitLastEquiv ℝ s r (f k)) = 0
  rw [MvPolynomial.map_affineMultivariateResultant]
  refine (MvPolynomial.affineMultivariateResultant_eq_zero_iff (K := ℝ) (L := ℂ) hd
    (fun k ↦ (totalDegree_map_le' _ _).trans (hdeg k))).2
      (Or.inr ⟨fun j ↦ (y j : ℂ), fun k ↦ ?_⟩)
  have hzero : MvPolynomial.eval y (MvPolynomial.map (MvPolynomial.eval x')
      (splitLastEquiv ℝ s r (f k))) = 0 := by rw [eval_map_eval_splitLastEquiv]; exact hf k _ hy
  rw [MvPolynomial.eval_map] at hzero; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  change MvPolynomial.eval₂ ((algebraMap ℝ ℂ).comp (MvPolynomial.eval x'))
    (fun j ↦ algebraMap ℝ ℂ (y j)) (splitLastEquiv ℝ s r (f k)) = 0
  rw [← MvPolynomial.hom_eval₂, hzero, map_zero]

/-- Ambient-variable form of `isEquationalConstraint_mvMultiResLast`. -/
theorem isEquationalConstraint_rename_mvMultiResLast {s r : ℕ}
    {Φ : (Fin (s + r) → ℝ) → Prop} {d : Fin (r + 1) → ℕ} (hd : ∀ k, 0 < d k)
    {f : Fin (r + 1) → MvPolynomial (Fin (s + r)) ℝ}
    (hf : ∀ k, IsEquationalConstraint Φ (f k))
    (hdeg : ∀ k, (splitLastEquiv ℝ s r (f k)).totalDegree ≤ d k) :
    IsEquationalConstraint Φ (rename (Fin.castAdd r) (mvMultiResLast d hd f)) := fun x hx ↦ by
  have happ : Fin.append (x ∘ Fin.castAdd r) (x ∘ Fin.natAdd s) = x := by
    ext k; induction k using Fin.addCases <;> simp
  rw [MvPolynomial.eval_rename]
  exact isEquationalConstraint_mvMultiResLast hd hf hdeg _ ⟨x ∘ Fin.natAdd s, by rwa [happ]⟩

/-! ### 2. McCallum's Semi-Restricted Projection, Irreducible-Basis Remedy & Redundancy -/

section SemiRestricted

open Polynomial

/-- McCallum's semi-restricted projection `P*_E(F)` relative to basis `B` of `F` and `E`. -/
noncomputable def semiRestrictedProjection {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    (F B E : Finset (Polynomial R)) : Finset R := by
  classical
  exact F.image content ∪
    (B.biUnion fun b ↦ (Finset.range (b.natDegree + 1)).image b.coeff) ∪ B.image discr ∪
    ((E ×ˢ B).filter fun eb ↦ eb.1 ≠ eb.2).image (fun eb ↦ resultant eb.1 eb.2) ∪
    E.offDiag.image (fun ee ↦ resultant ee.1 ee.2)

theorem mem_semiRestrictedProjection {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    {F B E : Finset (Polynomial R)} {a : R} :
    a ∈ semiRestrictedProjection F B E ↔
      (∃ f ∈ F, f.content = a) ∨ (∃ b ∈ B, ∃ i ≤ b.natDegree, b.coeff i = a) ∨
      (∃ b ∈ B, b.discr = a) ∨ (∃ e ∈ E, ∃ b ∈ B, e ≠ b ∧ resultant e b = a) ∨
      (∃ e₁ ∈ E, ∃ e₂ ∈ E, e₁ ≠ e₂ ∧ resultant e₁ e₂ = a) := by
  classical
  simp only [semiRestrictedProjection, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
    Prod.exists, or_assoc]
  grind

/-- **Containment in unrestricted McCallum projection** (lines 377–378): when `E ⊆ B`,
`semiRestrictedProjection F B E ⊆ F.mcCallumProjection B`. -/
theorem semiRestrictedProjection_subset_mcCallumProjection {R : Type*} [CommRing R]
    [NormalizedGCDMonoid R] {F B E : Finset (Polynomial R)} (hEB : E ⊆ B) :
    semiRestrictedProjection F B E ⊆ F.mcCallumProjection B := fun a ha ↦ by
  rw [mem_semiRestrictedProjection] at ha; rw [Finset.mem_mcCallumProjection]
  rcases ha with ⟨f, hf, rfl⟩ | ⟨b, hb, i, hi, rfl⟩ | ⟨b, hb, rfl⟩ |
    ⟨e, he, b, hb, hne, rfl⟩ | ⟨e₁, he₁, e₂, he₂, hne, rfl⟩
  exacts [.inl ⟨f, hf, rfl⟩, .inr (.inl ⟨b, hb, i, hi, rfl⟩),
    .inr (.inr (.inl ⟨b, hb, rfl⟩)), .inr (.inr (.inr ⟨e, hEB he, b, hb, hne, rfl⟩)),
    .inr (.inr (.inr ⟨e₁, hEB he₁, e₂, hEB he₂, hne, rfl⟩))]

/-- **Irreducible-basis remedy (lines 377–383)**: if `B_J` is an irreducible basis of `J` and
every positive-degree irreducible factor of `e ≠ 0` divides a nonzero element of `J`, then
`B_J.filter (· ∣ e)` is an irreducible basis of `{e}`. -/
theorem isIrreducibleBasis_singleton_filter_of_dvd {D : Type*} [CommRing D] [IsDomain D]
    [IsGCDMonoid D] {J B_J : Finset D[X]} (hBJ : J.IsIrreducibleBasis B_J) {e : D[X]}
    [DecidablePred (· ∣ e)] (he0 : e ≠ 0)
    (hirr_dvd : ∀ q : D[X], Irreducible q → 0 < q.natDegree → q ∣ e → ∃ f ∈ J, f ≠ 0 ∧ q ∣ f) :
    ({e} : Finset D[X]).IsIrreducibleBasis (B_J.filter (· ∣ e)) := by
  classical
  refine ⟨fun b hb ↦ hBJ.irreducible b (Finset.mem_filter.mp hb).1,
    fun b hb ↦ hBJ.natDegree_pos b (Finset.mem_filter.mp hb).1,
    fun b hb b' hb' h ↦ hBJ.eq_of_associated b (Finset.mem_filter.mp hb).1 b'
      (Finset.mem_filter.mp hb').1 h,
    fun f hf ↦ ?_, fun b hb ↦ ⟨e, Finset.mem_singleton_self e, he0, (Finset.mem_filter.mp hb).2⟩⟩
  rw [Finset.mem_singleton] at hf; subst f
  obtain ⟨c, s, hs, he⟩ := Polynomial.exists_eq_C_mul_prod_irreducible e
  have hrep : ∀ q : {q // q ∈ s}, ∃ b ∈ B_J.filter (· ∣ e), Associated q.1 b := fun q ↦ by
    have hqdvd : q.1 ∣ e := by rw [he]; exact (Multiset.dvd_prod q.2).mul_left _
    obtain ⟨b, hbJ, hqb⟩ := (hBJ.exists_associated_iff (hs q.1 q.2).1 (hs q.1 q.2).2).2
      (hirr_dvd q.1 (hs q.1 q.2).1 (hs q.1 q.2).2 hqdvd)
    exact ⟨b, Finset.mem_filter.mpr ⟨hbJ, hqb.symm.dvd.trans hqdvd⟩, hqb⟩
  choose rep hrep_mem hrep_assoc using hrep
  let s' : Multiset D[X] := s.attach.map rep
  have hassoc : Associated s'.prod s.prod := by
    rw [← Associates.mk_eq_mk_iff_associated, ← Associates.prod_mk, ← Associates.prod_mk,
      Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val s, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun q _ ↦
      (Associates.mk_eq_mk_iff_associated.2 (hrep_assoc q)).symm)
  obtain ⟨u, hu⟩ := hassoc; obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hprod : s'.prod = ∏ b ∈ B_J.filter (· ∣ e), b ^ s'.count b :=
    Finset.prod_multiset_count_of_subset s' _ fun b hb ↦ by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hb); exact hrep_mem q
  refine ⟨c * r, fun b ↦ s'.count b, ?_⟩
  conv_lhs => rw [he]
  rw [← hu, ← hr, ← hprod, Polynomial.C_mul]; ring

/-- **Containment under `e ∣ A` (`0 ≠ A ∈ J`)** in `J.mcCallumProjection B_J`. -/
theorem semiRestrictedProjection_filter_subset_mcCallumProjection_of_dvd {D : Type*} [CommRing D]
    [IsDomain D] [NormalizedGCDMonoid D] {J B_J : Finset D[X]}
    (hBJ : J.IsIrreducibleBasis B_J) {e A : D[X]} [DecidablePred (· ∣ e)]
    (hA : A ∈ J) (hA0 : A ≠ 0) (he0 : e ≠ 0) (heA : e ∣ A) :
    ({e} : Finset D[X]).IsIrreducibleBasis (B_J.filter (· ∣ e)) ∧
      semiRestrictedProjection J B_J (B_J.filter (· ∣ e)) ⊆ J.mcCallumProjection B_J :=
  ⟨isIrreducibleBasis_singleton_filter_of_dvd hBJ he0
      fun _ _ _ hqe ↦ ⟨A, hA, hA0, hqe.trans heA⟩,
    semiRestrictedProjection_subset_mcCallumProjection (Finset.filter_subset _ _)⟩

private lemma associated_resultant_left {R : Type*} [CommRing R] [IsDomain R]
    {a a' b : Polynomial R} (h : Associated a a') :
    Associated (resultant a b) (resultant a' b) := by
  obtain ⟨u, hu⟩ := h.symm; obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← hu, ← hru, mul_comm a', natDegree_C_mul_of_isUnit hr, resultant_C_mul_left]
  exact associated_unit_mul_left _ _ (hr.pow _)

/-- **Up-to-associates compatibility for an arbitrary irreducible basis `B_E` of `{e}`**. -/
theorem exists_associated_of_isIrreducibleBasis_dvd {D : Type*} [CommRing D] [IsDomain D]
    [NormalizedGCDMonoid D] {J B_J B_E : Finset D[X]} (hBJ : J.IsIrreducibleBasis B_J)
    {e A : D[X]} (hA : A ∈ J) (hA0 : A ≠ 0) (heA : e ∣ A)
    (hBE : ({e} : Finset D[X]).IsIrreducibleBasis B_E) :
    (∀ b ∈ B_E, ∃ b' ∈ B_J, Associated b b') ∧
      (∀ {e₁ e₂}, e₁ ∈ B_E → e₂ ∈ B_E → e₁ ≠ e₂ →
        ∃ a' ∈ J.mcCallumProjection B_J, Associated (resultant e₁ e₂) a') ∧
      (∀ {e₀ b}, e₀ ∈ B_E → b ∈ B_J → ¬ Associated e₀ b →
        ∃ a' ∈ J.mcCallumProjection B_J, Associated (resultant e₀ b) a') := by
  have hBE_mem : ∀ b ∈ B_E, ∃ b' ∈ B_J, Associated b b' := fun b hb ↦ by
    obtain ⟨f, hf, -, hbf⟩ := hBE.exists_dvd b hb; rw [Finset.mem_singleton] at hf; subst hf
    exact (hBJ.exists_associated_iff (hBE.irreducible b hb) (hBE.natDegree_pos b hb)).2
      ⟨A, hA, hA0, hbf.trans heA⟩
  refine ⟨hBE_mem, fun {e₁ e₂} he₁ he₂ hne ↦ ?_, fun {e₀ b} he₀ hb hna ↦ ?_⟩
  · obtain ⟨b₁, hb₁, h1⟩ := hBE_mem e₁ he₁; obtain ⟨b₂, hb₂, h2⟩ := hBE_mem e₂ he₂
    obtain ⟨u₂, hu₂⟩ := h2.symm; obtain ⟨r₂, hr₂, hr₂u⟩ := Polynomial.isUnit_iff.1 u₂.isUnit
    refine ⟨resultant b₁ b₂, Finset.resultant_mem_mcCallumProjection hb₁ hb₂ fun heq ↦
      hne <| hBE.eq_of_associated e₁ he₁ e₂ he₂ (h1.trans (heq ▸ h2.symm)), ?_⟩
    refine (associated_resultant_left h1).trans ?_
    rw [← hu₂, ← hr₂u, mul_comm b₂, natDegree_C_mul_of_isUnit hr₂, resultant_C_mul_right]
    exact associated_unit_mul_left _ _ (hr₂.pow _)
  · obtain ⟨b', hb', h0⟩ := hBE_mem e₀ he₀
    exact ⟨resultant b' b, Finset.resultant_mem_mcCallumProjection hb' hb fun h ↦ hna (h ▸ h0),
      associated_resultant_left h0⟩

/-- **Discriminant redundancy (lines 385–392)**: `B.discr ∣ (B * Q).discr` (`Q ≠ 0`). -/
theorem discr_dvd_discr_mul {R : Type*} [CommRing R] [IsDomain R]
    (B Q : Polynomial R) (hQ : Q ≠ 0) : B.discr ∣ (B * Q).discr := by
  by_cases hBdeg : B.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hBdeg; simp [Polynomial.discr_C]
  by_cases hQdeg : Q.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hQdeg
    rw [mul_comm, TauCeti.discr_C_mul c (by rintro rfl; simp at hQ)]; exact dvd_mul_left _ _
  rw [Polynomial.discr_mul_of_natDegree_pos B Q (Nat.pos_of_ne_zero hBdeg)
    (Nat.pos_of_ne_zero hQdeg)]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- **Resultant redundancy (lines 389–392)**: `(B.resultant Q) ^ 2 ∣ (B * Q).discr`. -/
theorem resultant_sq_dvd_discr_mul {R : Type*} [CommRing R] [IsDomain R]
    {B Q : Polynomial R} (hB : 0 < B.natDegree) (hQ : 0 < Q.natDegree) :
    B.resultant Q ^ 2 ∣ (B * Q).discr := by
  rw [Polynomial.discr_mul_of_natDegree_pos B Q hB hQ]; exact dvd_mul_left _ _

/-- Any specialization vanishing on `res(B, Q)` also vanishes on `disc(B * Q)`. -/
theorem map_discr_mul_eq_zero_of_resultant_eq_zero {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] (φ : R →+* S) {B Q : Polynomial R} (hB : 0 < B.natDegree) (hQ : 0 < Q.natDegree)
    (hres : φ (B.resultant Q) = 0) : φ (B * Q).discr = 0 := by
  obtain ⟨k, hk⟩ := resultant_sq_dvd_discr_mul hB hQ
  rw [hk, map_mul, map_pow, hres, zero_pow two_ne_zero, zero_mul]

/-- **Order-invariance transfer (lines 385–392)**: order-invariance of `(B * Q).discr` on a
preconnected set `S` implies order-invariance of both `B.discr` and `B.resultant Q`. -/
theorem orderAt_discr_and_resultant_const_of_orderAt_discr_mul {σ Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (hS : IsPreconnected S) {f : Y → (σ → ℝ)} (hf : ContinuousOn f S)
    {B Q : Polynomial (MvPolynomial σ ℝ)} (hB : 0 < B.natDegree) (hQ : 0 < Q.natDegree)
    (hdiscr : (B * Q).discr ≠ 0)
    (hord : ∀ x ∈ S, ∀ y ∈ S, (B * Q).discr.orderAt (f x) = (B * Q).discr.orderAt (f y)) :
    (∀ x ∈ S, ∀ y ∈ S, B.discr.orderAt (f x) = B.discr.orderAt (f y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, (B.resultant Q).orderAt (f x) = (B.resultant Q).orderAt (f y)) := by
  refine ⟨fun x hx y hy ↦ B.discr.orderAt_eq_of_dvd hdiscr
      (discr_dvd_discr_mul B Q (Polynomial.ne_zero_of_natDegree_gt hQ)) hS hf hord hx hy,
    fun x hx y hy ↦ ?_⟩
  have hxy := (B.resultant Q ^ 2).orderAt_eq_of_dvd hdiscr (resultant_sq_dvd_discr_mul hB hQ)
    hS hf hord hx hy
  simp only [MvPolynomial.orderAt_pow, two_nsmul] at hxy
  cases hx' : (B.resultant Q).orderAt (f x) <;> cases hy' : (B.resultant Q).orderAt (f y) <;>
    simp_all [← Nat.cast_add]; omega

end SemiRestricted

/-! ### 3. Remark 4.2: `A = B * C * D` and Issues C & D -/

private lemma prime_dvd_multiset_prod {R : Type*} [CommMonoidWithZero R] {p : R}
    (hp : Prime p) : ∀ {s : Multiset R}, p ∣ s.prod → ∃ q ∈ s, p ∣ q := by
  intro s hs; induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero] at hs; exact absurd (isUnit_of_dvd_one hs) hp.not_isUnit
  | cons a s ih =>
    rw [Multiset.prod_cons] at hs
    rcases hp.dvd_or_dvd hs with h | h
    · exact ⟨a, Multiset.mem_cons_self a s, h⟩
    · obtain ⟨q, hq, hpq⟩ := ih h; exact ⟨q, Multiset.mem_cons_of_mem hq, hpq⟩

/-- **Remark 4.2 UFD Decomposition**: if `B ∣ A` (`A ≠ 0`), then `A = B * C * D` with
`IsRelPrime B D` and every irreducible factor of `C` dividing `B`. -/
theorem exists_decomposition_mul_mul_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {A B : R} (hBA : B ∣ A) (hA : A ≠ 0) :
    ∃ C D : R, A = B * C * D ∧ IsRelPrime B D ∧ ∀ p : R, Irreducible p → p ∣ C → p ∣ B := by
  classical
  obtain ⟨Q, rfl⟩ := hBA
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (right_ne_zero_of_mul hA)
  let sC := (UniqueFactorizationMonoid.factors Q).filter (· ∣ B)
  let sD := (UniqueFactorizationMonoid.factors Q).filter (¬ · ∣ B)
  refine ⟨(u : R) * sC.prod, sD.prod, ?_, ?_, ?_⟩
  · rw [← hu, ← Multiset.filter_add_not (· ∣ B) (UniqueFactorizationMonoid.factors Q),
      Multiset.prod_add]; ring
  · rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (left_ne_zero_of_mul hA)]
    intro p hpB hpD hprime
    obtain ⟨q, hqD, hpq⟩ := prime_dvd_multiset_prod hprime hpD
    exact (Multiset.mem_filter.1 hqD).2 ((hprime.irreducible.associated_of_dvd
      (UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_filter.1 hqD).1)
        hpq).symm.dvd.trans hpB)
  · intro p hp hpC
    have hp_prime := UniqueFactorizationMonoid.irreducible_iff_prime.1 hp
    obtain ⟨q, hqC, hpq⟩ := prime_dvd_multiset_prod hp_prime ((hp_prime.dvd_or_dvd hpC).resolve_left
      fun hu_dvd ↦ hp_prime.not_isUnit (isUnit_of_dvd_unit hu_dvd u.isUnit))
    exact (hp.associated_of_dvd (UniqueFactorizationMonoid.irreducible_of_factor q
      (Multiset.mem_filter.1 hqC).1) hpq).dvd.trans (Multiset.mem_filter.1 hqC).2

private lemma squarefree_of_totalDegree_eq_one {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree = 1) : Squarefree p := fun q ⟨r, hr⟩ ↦ by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp only [zero_mul] at hr; exact hp0 hr
  have hr0 : r ≠ 0 := by rintro rfl; simp only [mul_zero] at hr; exact hp0 hr
  have hmul : q.totalDegree + q.totalDegree ≤ p.totalDegree := by
    rw [hr, MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hq0 hq0) hr0,
      MvPolynomial.totalDegree_mul_of_isDomain hq0 hq0]; exact Nat.le_add_right _ _
  exact (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).2 (by omega)

/-- **Issue C counterexample** in `ℝ[x, y]`: `B = y * (y - 1)` has constant order `1` on `V(B)`,
whereas `A = y * (y - 1)^2` has order `1` on `y = 0` and `2` on `y = 1`. -/
theorem issueC_counterexample :
    let b₁ : MvPolynomial (Fin 2) ℝ := X 1
    let b₂ : MvPolynomial (Fin 2) ℝ := X 1 - 1
    let B : MvPolynomial (Fin 2) ℝ := b₁ * b₂
    let A : MvPolynomial (Fin 2) ℝ := b₁ * b₂ ^ 2
    B ∣ A ∧ Squarefree B ∧
      (∀ p : Fin 2 → ℝ, eval p B = 0 → B.orderAt p = 1) ∧
      eval ![0, 0] B = 0 ∧ eval ![0, 1] B = 0 ∧
      A.orderAt ![0, 0] = 1 ∧ A.orderAt ![0, 1] = 2 ∧
      (∀ p : Fin 2 → ℝ, eval p b₁ = 0 → A.orderAt p = 1) ∧
      (∀ p : Fin 2 → ℝ, eval p b₂ = 0 → A.orderAt p = 2) := by
  intro b₁ b₂ B A
  have hb₁ : ∀ p, eval p b₁ = 0 → b₁.orderAt p = 1 := fun p hp ↦
    MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hp (i := 1) (by simp [b₁])
  have hb₂ : ∀ p, eval p b₂ = 0 → b₂.orderAt p = 1 := fun p hp ↦
    MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hp (i := 1) (by simp [b₂])
  have h10 : ∀ p, eval p b₁ = 0 → b₂.orderAt p = 0 := fun p h ↦
    MvPolynomial.orderAt_eq_zero_iff.2 (by simp [b₂, show p 1 = 0 by simpa [b₁] using h])
  have h20 : ∀ p, eval p b₂ = 0 → b₁.orderAt p = 0 := fun p h ↦
    MvPolynomial.orderAt_eq_zero_iff.2 (by simp [b₁, sub_eq_zero.1 (by simpa [b₂] using h)])
  have hB : ∀ p, eval p B = 0 → B.orderAt p = 1 := fun p hp ↦ by
    rcases mul_eq_zero.1 (by simpa only [B, eval_mul] using hp) with h | h <;>
      simp [B, MvPolynomial.orderAt_mul, hb₁, hb₂, h10, h20, h]
  have hA1 : ∀ p, eval p b₁ = 0 → A.orderAt p = 1 := fun p h ↦ by
    simp [A, MvPolynomial.orderAt_mul, MvPolynomial.orderAt_pow, hb₁ p h, h10 p h]
  have hA2 : ∀ p, eval p b₂ = 0 → A.orderAt p = 2 := fun p h ↦ by
    simp [A, MvPolynomial.orderAt_mul, MvPolynomial.orderAt_pow, hb₂ p h, h20 p h]
  have hb₂_deg : b₂.totalDegree = 1 := le_antisymm ((MvPolynomial.totalDegree_sub _ _).trans
    (by simp)) (by
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by simpa using congrArg (· 1) h
      have hm : Finsupp.single (1 : Fin 2) 1 ∈ (X 1 - 1 : MvPolynomial (Fin 2) ℝ).support := by
        rw [mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, ← map_one C, coeff_C]
        simp [hne]
      rw [show (1 : ℕ) = (Finsupp.single (1 : Fin 2) 1).sum fun _ e ↦ e by simp]
      exact MvPolynomial.le_totalDegree hm)
  exact ⟨⟨b₂, by simp only [B, A]; ring⟩, squarefree_mul_iff.2 ⟨fun q hq1 hq2 ↦
      isUnit_of_dvd_one (by simpa [b₁, b₂] using dvd_sub hq1 hq2),
      squarefree_of_totalDegree_eq_one (by simp [b₁]), squarefree_of_totalDegree_eq_one hb₂_deg⟩,
    hB, by simp [B, b₁, b₂], by simp [B, b₁, b₂], hA1 ![0, 0] (by simp [b₁]),
    hA2 ![0, 1] (by simp [b₂]), hA1, hA2⟩

/-- **Issue D counterexample** in `ℝ[x, y]`: `B = y` and `D = y - x` are relatively prime, yet
intersect at `(0, 0)`, so `A = B * D` changes order from `1` at `(1, 0)` to `2` at `(0, 0)`. -/
theorem issueD_counterexample :
    let B : MvPolynomial (Fin 2) ℝ := X 1
    let D : MvPolynomial (Fin 2) ℝ := X 1 - X 0
    let A : MvPolynomial (Fin 2) ℝ := B * D
    IsRelPrime B D ∧ eval ![0, 0] B = 0 ∧ eval ![0, 0] D = 0 ∧
      (∀ p : Fin 2 → ℝ, eval p B = 0 → B.orderAt p = 1) ∧
      eval ![1, 0] B = 0 ∧ A.orderAt ![1, 0] = 1 ∧ A.orderAt ![0, 0] = 2 := by
  intro B D A
  have hrel : IsRelPrime B D := fun q ⟨r₁, hr₁⟩ hqD ↦ by
    obtain ⟨r₀, hr₀⟩ : q ∣ X 0 := by simpa [B, D] using dvd_sub ⟨r₁, hr₁⟩ hqD
    have hq0 : q ≠ 0 := by rintro rfl; simp [B] at hr₁
    have hr₁0 : r₁ ≠ 0 := by rintro rfl; simp [B] at hr₁
    by_cases hq_deg : q.totalDegree = 0
    · exact (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).2 hq_deg
    · have hd1 : q.totalDegree + r₁.totalDegree = 1 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain hq0 hr₁0, ← hr₁]; simp [B]
      have hr₁c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega : r₁.totalDegree = 0)
      have hev : 0 = r₁.coeff 0 := by
        have h0 := congrArg (MvPolynomial.eval ![1, 0])
          (show r₀ * B = r₁ * X 0 by rw [hr₁, hr₀]; ring)
        rw [eval_mul, eval_mul, hr₁c] at h0; simpa [B] using h0
      exact absurd (by rw [hr₁c, ← hev, map_zero]) hr₁0
  have hB : ∀ p : Fin 2 → ℝ, eval p B = 0 → B.orderAt p = 1 := fun p hp ↦
    MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hp (i := 1) (by simp [B])
  have hA10 : A.orderAt ![1, 0] = 1 := by
    change (B * D).orderAt ![1, 0] = 1
    rw [MvPolynomial.orderAt_mul, hB ![1, 0] (by simp [B]),
      MvPolynomial.orderAt_eq_zero_iff.2 (by simp [D]), add_zero]
  have hA00 : A.orderAt ![0, 0] = 2 := by
    change (B * D).orderAt ![0, 0] = 2
    rw [MvPolynomial.orderAt_mul, hB ![0, 0] (by simp [B]),
      MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero (by simp [D]) (i := 1) (by simp [D])]
    norm_num
  exact ⟨hrel, by simp [B], by simp [D], hB, by simp [B], hA10, hA00⟩

/-! ### 4. Degree-Growth Recurrences and Bounds (Subsections 4.2 & 4.5) -/

private lemma natDegree_aeval_le_totalDegree {n : ℕ} (v : Fin n → Polynomial ℤ)
    (hv : ∀ i, (v i).natDegree ≤ 1) (p : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.aeval v p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i ∈ m.support, (aeval v (X i ^ m i)).natDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ by
        rw [map_pow, aeval_X]
        exact Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left (m i) (hv i)).trans (mul_one _).le)
    _ ≤ p.totalDegree := by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm

private lemma totalDegree_fin1_le_degreeOf {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 1) R) : p.totalDegree ≤ p.degreeOf 0 :=
  Finset.sup_le fun m hm ↦ by
    simpa [Finsupp.sum_fintype] using MvPolynomial.le_degreeOf_of_mem_support 0 hm

private lemma td_add {σ R : Type*} [CommSemiring R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a + b).totalDegree ≤ max m n :=
  (MvPolynomial.totalDegree_add a b).trans (max_le_max ha hb)
private lemma td_sub {σ R : Type*} [CommRing R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a - b).totalDegree ≤ max m n :=
  (MvPolynomial.totalDegree_sub a b).trans (max_le_max ha hb)
private lemma td_mul {σ R : Type*} [CommSemiring R] {a b : MvPolynomial σ R} {m n : ℕ}
    (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) : (a * b).totalDegree ≤ m + n :=
  (MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb)
private lemma td_pow {σ R : Type*} [CommSemiring R] {a : MvPolynomial σ R} {m k : ℕ}
    (ha : a.totalDegree ≤ m) : (a ^ k).totalDegree ≤ k * m :=
  (MvPolynomial.totalDegree_pow a k).trans (Nat.mul_le_mul_left k ha)
private lemma td_neg {σ R : Type*} [CommRing R] {a : MvPolynomial σ R} {m : ℕ}
    (ha : a.totalDegree ≤ m) : (-a).totalDegree ≤ m := by simpa using ha
private lemma td_ofNat {σ R : Type*} [CommSemiring R] (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat (C : R →+* MvPolynomial σ R) k]; simp

private lemma degreeOf_zsmul_le {σ S : Type*} [CommRing S] (n : ℤ) (p : MvPolynomial σ S)
    (v : σ) : (n • p).degreeOf v ≤ p.degreeOf v := by
  rw [zsmul_eq_mul, show (n : MvPolynomial σ S) = C (n : S) by simp]
  exact MvPolynomial.degreeOf_C_mul_le p v (n : S)

private lemma degreeOf_mul_natCast_le {σ S : Type*} [CommRing S] (p : MvPolynomial σ S)
    (n : ℕ) (v : σ) : (p * (n : MvPolynomial σ S)).degreeOf v ≤ p.degreeOf v := by
  rw [mul_comm, show (n : MvPolynomial σ S) = C (n : S) by simp]
  exact MvPolynomial.degreeOf_C_mul_le p v (n : S)

private lemma natDegree_linear_eq_one {A : Type*} [CommRing A] {a b : A} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [ha])

private lemma natDegree_cubic_eq_three {A : Type*} [CommRing A] {c₃ c₂ c₁ c₀ : A} (hc₃ : c₃ ≠ 0) :
    (Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree = 3 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [hc₃])

/-- **Sylvester resultant degree bound**: `(Polynomial.resultant f g d₁ d₂).degreeOf v ≤
d₁ * e₂ + d₂ * e₁`, from `Matrix.det_apply`. -/
theorem degreeOf_resultant_le {σ S : Type*} [CommRing S]
    (f g : Polynomial (MvPolynomial σ S)) {d₁ d₂ e₁ e₂ : ℕ} (v : σ)
    (hf : ∀ i, (f.coeff i).degreeOf v ≤ e₁) (hg : ∀ i, (g.coeff i).degreeOf v ≤ e₂) :
    (Polynomial.resultant f g d₁ d₂).degreeOf v ≤ d₁ * e₂ + d₂ * e₁ := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun τ _ ↦
    (degreeOf_zsmul_le _ _ v).trans ?_)
  rw [Fin.prod_univ_add]
  refine (MvPolynomial.degreeOf_mul_le v _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (MvPolynomial.degreeOf_prod_le v _ _).trans ((Finset.sum_le_sum fun j₁ _ ↦ ?_).trans
      (show ∑ _ : Fin d₁, e₂ ≤ d₁ * e₂ by simp))
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> [exact hg _; simp]
  · refine (MvPolynomial.degreeOf_prod_le v _ _).trans ((Finset.sum_le_sum fun j₂ _ ↦ ?_).trans
      (show ∑ _ : Fin d₂, e₁ ≤ d₂ * e₁ by simp))
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> [exact hf _; simp]

/-- Variable-degree bound on `mvResLast f g` for `f, g ∈ S[x₀, …, xₙ]`. -/
theorem degreeOf_mvResLast_le {S : Type*} [CommRing S] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) S) (v : Fin n) :
    (mvResLast f g).degreeOf v ≤
      f.degreeOf (Fin.last n) * g.degreeOf v.castSucc +
        g.degreeOf (Fin.last n) * f.degreeOf v.castSucc := by
  rw [mvResLast_def]
  refine (degreeOf_resultant_le (elimLast f) (elimLast g) v
    (degreeOf_coeff_elimLast_le f v) (degreeOf_coeff_elimLast_le g v)).trans ?_
  rw [natDegree_elimLast, natDegree_elimLast]

/-- Symmetric bound `deg_v(res_{xₙ}(f, g)) ≤ 2 * d^2`. -/
theorem degreeOf_mvResLast_le_two_mul_sq {S : Type*} [CommRing S] {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) S} {d : ℕ}
    (hf : ∀ w, f.degreeOf w ≤ d) (hg : ∀ w, g.degreeOf w ≤ d) (v : Fin n) :
    (mvResLast f g).degreeOf v ≤ 2 * d ^ 2 := by
  have h1 := Nat.mul_le_mul (hf (Fin.last n)) (hg v.castSucc)
  have h2 := Nat.mul_le_mul (hg (Fin.last n)) (hf v.castSucc)
  exact (degreeOf_mvResLast_le f g v).trans (by linarith [show d * d = d ^ 2 by ring])

/-- **Sylvester discriminant degree bound**: `f.discr.degreeOf v ≤ 2 * (f.natDegree - 1) * e`,
from `Matrix.det_apply` of `f.sylvesterDeriv`. -/
theorem degreeOf_discr_le {σ S : Type*} [CommRing S]
    (f : Polynomial (MvPolynomial σ S)) {e : ℕ} (v : σ)
    (hf : ∀ i, (f.coeff i).degreeOf v ≤ e) :
    f.discr.degreeOf v ≤ 2 * (f.natDegree - 1) * e := by
  by_cases hn : f.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hn; simp [Polynomial.discr_C]
  rw [Polynomial.discr]
  refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
  have hneg :
      ((-1 : MvPolynomial σ S) ^ (f.natDegree * (f.natDegree - 1) / 2)).degreeOf v = 0 := by
    rw [show (-1 : MvPolynomial σ S) = C (-1 : S) by simp, ← map_pow]
    exact MvPolynomial.degreeOf_C _ _
  rw [hneg, add_zero, Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun τ _ ↦
    (degreeOf_zsmul_le _ _ v).trans ?_)
  let r₀ : Fin (f.natDegree - 1 + f.natDegree) := ⟨2 * f.natDegree - 2, by omega⟩
  let j₀ : Fin (f.natDegree - 1 + f.natDegree) := τ⁻¹ r₀
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hr₀_apply : τ j₀ = r₀ := Equiv.apply_symm_apply τ r₀
  have hr₀_deg : (f.sylvesterDeriv (τ j₀) j₀).degreeOf v = 0 := by
    rw [hr₀_apply, Polynomial.sylvesterDeriv, dite_eq_right hn, Matrix.updateRow_self]
    split_ifs <;> try simp
    rw [show (f.natDegree : MvPolynomial σ S) = C (f.natDegree : S) by simp,
      MvPolynomial.degreeOf_C]
  refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
  rw [hr₀_deg, zero_add]
  have hcard : (Finset.univ.erase j₀).card = 2 * (f.natDegree - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]; omega
  refine (MvPolynomial.degreeOf_prod_le v _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans
    (by rw [Finset.sum_const, hcard, smul_eq_mul]))
  have hne : τ j ≠ r₀ := fun h ↦ Finset.ne_of_mem_erase hj (τ.injective (h.trans hr₀_apply.symm))
  rw [Polynomial.sylvesterDeriv, dite_eq_right hn, Matrix.updateRow_ne hne]
  induction j using Fin.addCases with
  | left _ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> [exact hf _; simp]
  | right _ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
      exact (degreeOf_mul_natCast_le _ _ v).trans (hf _)
    · simp

/-- Variable-degree bound on `mvDiscLast f` for `f ∈ S[x₀, …, xₙ]`. -/
theorem degreeOf_mvDiscLast_le {S : Type*} [CommRing S] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) S) (v : Fin n) :
    (mvDiscLast f).degreeOf v ≤ 2 * (f.degreeOf (Fin.last n) - 1) * f.degreeOf v.castSucc := by
  rw [mvDiscLast_def, ← natDegree_elimLast]
  exact degreeOf_discr_le (elimLast f) v (degreeOf_coeff_elimLast_le f v)

/-- Symmetric bound `deg_v(disc_{xₙ}(f)) ≤ 2 * d * (d - 1)`. -/
theorem degreeOf_mvDiscLast_le_two_mul_pred {S : Type*} [CommRing S] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) S} {d : ℕ} (hf : ∀ w, f.degreeOf w ≤ d) (v : Fin n) :
    (mvDiscLast f).degreeOf v ≤ 2 * d * (d - 1) :=
  (degreeOf_mvDiscLast_le f v).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (hf _) 1)) (hf _)).trans_eq
      (by ring))

/-! ### 7. Section 7.1: Resultant-Discriminant Common-Zero Locus -/

private lemma sum_Icc_coeff_pow_eq_eval {K : Type*} [CommRing K] {N k j : ℕ}
    {p : Polynomial K} (hp : p.natDegree < k + 1) (hN : j + k < N) (z : K) :
    ∑ i : Fin N, z ^ i.1 * (if j ≤ i.1 ∧ i.1 ≤ j + k then p.coeff (i.1 - j) else 0) =
      z ^ j * p.eval z := by
  have hsub : ∀ i : Fin N, z ^ i.1 *
      (if j ≤ i.1 ∧ i.1 ≤ j + k then p.coeff (i.1 - j) else 0) =
      if i.1 ∈ Finset.Icc j (j + k) then z ^ j * (p.coeff (i.1 - j) * z ^ (i.1 - j)) else 0 :=
    fun i ↦ by
      simp only [Finset.mem_Icc]; split_ifs with h
      · rw [← mul_assoc, mul_comm (z ^ j), mul_assoc, ← pow_add,
          Nat.add_sub_cancel' h.1, mul_comm]
      · rw [mul_zero]
  simp_rw [hsub, ← Finset.sum_filter]
  rw [Polynomial.eval_eq_sum_range' hp, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i.1 - j)
    (fun _ hi ↦ Finset.mem_range.2
      (by have := Finset.mem_Icc.1 (Finset.mem_filter.1 hi).2; omega))
    (fun _ hi₁ _ hi₂ _ ↦ by
      have h1 := Finset.mem_Icc.1 (Finset.mem_filter.1 hi₁).2
      have h2 := Finset.mem_Icc.1 (Finset.mem_filter.1 hi₂).2; ext; omega)
    (fun m hm ↦ ⟨⟨j + m, by have := Finset.mem_range.1 hm; omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2
        ⟨by dsimp; omega, by have := Finset.mem_range.1 hm; dsimp; omega⟩⟩,
      by dsimp; omega⟩) (fun _ _ ↦ rfl)

/-- If `P ∈ R[X]` (`2 ≤ P.natDegree`) and `φ : R →+* K` gives `P.map φ` and `P'.map φ` a common
root `z ∈ K`, then `φ (P.discr) = 0` unconditionally (even when `φ P.leadingCoeff = 0`). -/
theorem map_discr_eq_zero_of_isRoot {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    (φ : R →+* K) {P : Polynomial R} (hP : 2 ≤ P.natDegree) {z : K}
    (hz : (P.map φ).IsRoot z) (hz' : (P.derivative.map φ).IsRoot z) : φ P.discr = 0 := by
  by_cases hlc : φ P.leadingCoeff ≠ 0
  · obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (P.map φ)
      (P.derivative.map φ) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_derivative_le _)) (Or.inl (by omega))
    have hC := congrArg (Polynomial.eval z) hpq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hz.eq_zero, hz'.eq_zero, zero_mul,
      add_zero, Polynomial.eval_C, Polynomial.resultant_map_map] at hC
    rw [Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)),
      map_mul, map_mul, map_pow, map_neg, map_one] at hC
    exact (mul_eq_zero.1 hC.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) hlc)
  · push Not at hlc
    let n := P.natDegree
    let M : Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) K := φ.mapMatrix P.sylvesterDeriv
    let v : Fin (n - 1 + n) → K := fun i ↦ if i.1 < 2 * n - 2 then z ^ i.1 else 0
    have hP0_deg : (P.map φ).natDegree ≤ n - 1 := by
      by_cases h0 : P.map φ = 0; · simp [h0]
      have hle : (P.map φ).natDegree ≤ n := Polynomial.natDegree_map_le
      have hne : (P.map φ).natDegree ≠ n := fun heq ↦ (Polynomial.leadingCoeff_ne_zero.2 h0)
        (by rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_map]; exact hlc)
      omega
    have hP0'_deg : (P.derivative.map φ).natDegree ≤ n - 2 := by
      rw [← Polynomial.derivative_map]
      exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hP0_deg 1)
    have hker : ∀ j : Fin (n - 1 + n), ∑ i : Fin (n - 1 + n), v i * M i j = 0 := fun j ↦ by
      have hM_eq : ∀ i : Fin (n - 1 + n), v i * M i j =
          z ^ i.1 * ((P.derivative.map φ).sylvester (P.map φ) (n - 1) n i j) := fun i ↦ by
        by_cases hi : i.1 < 2 * n - 2
        · have hne : i ≠ ⟨2 * n - 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [v, hi, ↓reduceIte, M, RingHom.mapMatrix_apply, Matrix.map_apply]
          rw [Polynomial.sylvesterDeriv, dite_eq_right (by omega), Matrix.updateRow_ne hne]
          dsimp only [n]
          rw [Polynomial.sylvester_map_map, RingHom.mapMatrix_apply, Matrix.map_apply]
        · have hieq : i.1 = 2 * n - 2 := by omega
          simp only [v, hi, ↓reduceIte, zero_mul]
          induction j using Fin.addCases <;>
            (simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
               Fin.addCases_right, Set.mem_Icc, hieq]; split_ifs <;> try rw [mul_zero]
             rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero])
      simp_rw [hM_eq]
      induction j using Fin.addCases with
      | left j₁ =>
        have hlt := j₁.isLt
        simp_rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        rw [sum_Icc_coeff_pow_eq_eval (by omega) (by omega) z, hz.eq_zero, mul_zero]
      | right j₂ =>
        have hlt := j₂.isLt
        simp_rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        rw [sum_Icc_coeff_pow_eq_eval (k := n - 1) (N := n - 1 + n) (j := j₂.1)
          (p := P.derivative.map φ) (by omega) (by omega) z, hz'.eq_zero, mul_zero]
    have hdet : M.det = 0 := Matrix.det_eq_zero_of_not_linearIndependent_rows fun H ↦ by
      have hv0 := funext fun i ↦ (Fintype.linearIndependent_iff.1 H) v
        (by ext j; simpa [Finset.sum_apply, Pi.smul_apply] using hker j) i
      have h0 := congrFun hv0 ⟨0, by omega⟩; simp [v, show 0 < 2 * n - 2 by omega] at h0
    rw [Polynomial.discr, map_mul, RingHom.map_det]; change M.det * _ = 0; rw [hdet, zero_mul]

/-- **Section 7.1 (`\label{eq:disc}`, lines 782–794)**: at any common zero `(x, y, z)` of
`f, g, ∂f/∂z` (`2 ≤ f.degreeOf 2`), `res_z(f, g)` and `disc_z(f)` vanish at `(x, y)`, and
`res_y(res_z(f, g), disc_z(f))` and `res_{y,z}(f, g, ∂f/∂z)` vanish at `x`. -/
theorem sec71_res_disc_eq_zero_of_common_zero
    {f g : MvPolynomial (Fin 3) ℝ} (hf2 : 2 ≤ f.degreeOf 2)
    (hres_deg : 0 < (mvResLast f g).degreeOf 1 ∨ 0 < (mvDiscLast f).degreeOf 1)
    {d : Fin 3 → ℕ} (hd : ∀ k, 0 < d k)
    (hdeg : ∀ k, (splitLastEquiv ℝ 1 2 (![f, g, pderiv 2 f] k)).totalDegree ≤ d k)
    {x y z : ℝ} (hf0 : eval ![x, y, z] f = 0) (hg0 : eval ![x, y, z] g = 0)
    (hfz0 : eval ![x, y, z] (pderiv 2 f) = 0) :
    eval ![x, y] (mvResLast f g) = 0 ∧ eval ![x, y] (mvDiscLast f) = 0 ∧
      eval ![x] (mvResLast (mvResLast f g) (mvDiscLast f)) = 0 ∧
      eval ![x] (mvMultiResLast d hd ![f, g, pderiv 2 f]) = 0 := by
  have hsnoc3 : Fin.snoc ![x, y] z = ![x, y, z] := by ext i; fin_cases i <;> rfl
  have hres1 : eval ![x, y] (mvResLast f g) = 0 := isEquationalConstraint_mvResLast
    (Φ := fun v ↦ eval v f = 0 ∧ eval v g = 0) (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    (Or.inl (by simpa [Fin.last] using Nat.lt_of_lt_of_le (by decide) hf2))
    ![x, y] ⟨z, by rw [hsnoc3]; exact ⟨hf0, hg0⟩⟩
  have hdisc1 : eval ![x, y] (mvDiscLast f) = 0 := map_discr_eq_zero_of_isRoot
    (MvPolynomial.eval ![x, y]) (by rw [natDegree_elimLast]; exact hf2)
    (by rw [Polynomial.IsRoot, eval_elimLast_map, hsnoc3]; exact hf0)
    (by rw [Polynomial.IsRoot, elimLast_def, ← MvPolynomial.finSuccEquiv'_pderiv (R := ℝ) f _,
      ← elimLast_def, eval_elimLast_map, hsnoc3]; exact hfz0)
  have hres2 : eval ![x] (mvResLast (mvResLast f g) (mvDiscLast f)) = 0 :=
    isEquationalConstraint_mvResLast (Φ := fun v' ↦ eval v' (mvResLast f g) = 0 ∧
      eval v' (mvDiscLast f) = 0) (fun _ h ↦ h.1) (fun _ h ↦ h.2) hres_deg ![x]
      ⟨y, by
        rw [show Fin.snoc ![x] y = ![x, y] by ext i; fin_cases i <;> rfl]; exact ⟨hres1, hdisc1⟩⟩
  have hmres : eval ![x] (mvMultiResLast d hd ![f, g, pderiv 2 f]) = 0 :=
    isEquationalConstraint_mvMultiResLast
      (Φ := fun v ↦ eval v f = 0 ∧ eval v g = 0 ∧ eval v (pderiv 2 f) = 0) hd
      (fun k v hv ↦ by fin_cases k <;> [exact hv.1; exact hv.2.1; exact hv.2.2]) hdeg ![x]
      ⟨![y, z], by rw [show Fin.append ![x] ![y, z] = ![x, y, z] by ext i; fin_cases i <;> rfl]
                   exact ⟨hf0, hg0, hfz0⟩⟩
  exact ⟨hres1, hdisc1, hres2, hmres⟩

end Papers.arxiv_2312_16210

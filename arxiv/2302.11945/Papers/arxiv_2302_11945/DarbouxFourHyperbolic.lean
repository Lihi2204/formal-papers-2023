module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v1), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Tactic.NoncommRing

/-!
# Hyperbolic Companion Algebra for 2D Darboux Space $D_{\mathrm{IV}}$

Real-eigenvalue hyperbolic companion cubic algebra `DarbouxFourHyperbolicAlgebra k q` with
commutation relations `[X₁, X₂] = X₂`, `[X₁, F] = -F`, and `[X₂, F] = 4 X₁³ + q X₁`, its
central Casimir element, and its infinite-dimensional representation on `(ℕ × ℕ) →₀ k`.

## Main declarations

- `DarbouxFour.IsDarbouxFourHyperbolicTriple`,
  `DarbouxFour.DarbouxFourHyperbolicAlgebra`: universal hyperbolic companion algebra over
  `[CommRing k]`, with `lift`, `algHom_ext`, and `induction_on`.
- `DarbouxFour.DarbouxFourHyperbolicAlgebra.casimirDouble`,
  `DarbouxFour.DarbouxFourHyperbolicAlgebra.casimir`,
  `DarbouxFour.DarbouxFourHyperbolicAlgebra.casimir_mem_center`: central Casimir.
- `DarbouxFour.hyperbolicRep`, `DarbouxFour.hyperbolicRep_monomial_single`: infinite-dimensional
  representation on `(ℕ × ℕ) →₀ k`.

## Source correspondence

- Source `.tex` (`arXiv:2302.11945`):
  hyperbolic companion to Section 3.4, lines 686–735.

## Formalization Notes

None (contrast with `DarbouxFourRep` for the Section 3.4 trigonometric/complex ladder algebra).
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxFour

section HyperbolicCompanion

/-- A triple `(x₁, x₂, f)` in an associative `k`-algebra `A` (`[CommRing k] [Ring A] [Algebra k A]`)
satisfies the hyperbolic Darboux $D_{\mathrm{IV}}$ companion relations with parameter `q : k` if
`[x₁, x₂] = x₂`, `[x₁, f] = -f`, and `[x₂, f] = (4 : k) • x₁ ^ 3 + q • x₁`. -/
@[expose] def IsDarbouxFourHyperbolicTriple {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (q : k) (x₁ x₂ f : A) : Prop :=
  x₁ * x₂ - x₂ * x₁ = x₂ ∧
    x₁ * f - f * x₁ = -f ∧
    x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁

/-- Definitional equality for `IsDarbouxFourHyperbolicTriple`. -/
theorem isDarbouxFourHyperbolicTriple_def {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (q : k) (x₁ x₂ f : A) :
    IsDarbouxFourHyperbolicTriple q x₁ x₂ f =
      (x₁ * x₂ - x₂ * x₁ = x₂ ∧
        x₁ * f - f * x₁ = -f ∧
        x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁) :=
  rfl

/-- Characterization of `IsDarbouxFourHyperbolicTriple` by its three defining relations. -/
@[grind =]
theorem isDarbouxFourHyperbolicTriple_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {q : k} {x₁ x₂ f : A} :
    IsDarbouxFourHyperbolicTriple q x₁ x₂ f ↔
      x₁ * x₂ - x₂ * x₁ = x₂ ∧
        x₁ * f - f * x₁ = -f ∧
        x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁ :=
  Iff.rfl

/-- Any $k$-algebra homomorphism `φ : A →ₐ[k] B` pushes a hyperbolic Darboux triple forward. -/
theorem IsDarbouxFourHyperbolicTriple.map {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A →ₐ[k] B) {q : k} {x₁ x₂ f : A}
    (h : IsDarbouxFourHyperbolicTriple q x₁ x₂ f) :
    IsDarbouxFourHyperbolicTriple q (φ x₁) (φ x₂) (φ f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul] using congrArg φ h.1
  · simpa only [map_sub, map_mul, map_neg] using congrArg φ h.2.1
  · simpa only [map_sub, map_mul, map_add, map_smul, map_pow] using congrArg φ h.2.2

namespace DarbouxFourHyperbolicAlgebra

/-- Generating relation on `FreeAlgebra k (Fin 3)` defining `DarbouxFourHyperbolicAlgebra k q`. -/
inductive Rel (k : Type*) [CommRing k] (q : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  /-- First hyperbolic relation $[X_1, X_2] = X_2$. -/
  | x₁_x₂ : Rel k q
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (FreeAlgebra.ι k 1)
  /-- Second hyperbolic relation $[X_1, F] = -F$. -/
  | x₁_f : Rel k q
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0)
      (-FreeAlgebra.ι k 2)
  /-- Cubic commutator relation $[X_2, F] = 4 X_1^3 + q X_1$. -/
  | x₂_f : Rel k q
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1)
      ((4 : k) • FreeAlgebra.ι k 0 ^ 3 + q • FreeAlgebra.ι k 0)

end DarbouxFourHyperbolicAlgebra

/-- Hyperbolic real-eigenvalue companion algebra to `DarbouxFourAlgebra k q` over `[CommRing k]`
with relations `[X₁, X₂] = X₂`, `[X₁, F] = -F`, and `[X₂, F] = (4 : k) • X₁ ^ 3 + q • X₁`. -/
abbrev DarbouxFourHyperbolicAlgebra (k : Type*) [CommRing k] (q : k) : Type _ :=
  RingQuot (DarbouxFourHyperbolicAlgebra.Rel k q)

namespace DarbouxFourHyperbolicAlgebra

section Presentation

variable {k : Type*} [CommRing k] {q : k}

/-- First canonical generator $X_1$ in `DarbouxFourHyperbolicAlgebra k q`. -/
@[expose] def X₁ : DarbouxFourHyperbolicAlgebra k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 0)

/-- Definitional equality for `DarbouxFourHyperbolicAlgebra.X₁`. -/
theorem X₁_def :
    (X₁ : DarbouxFourHyperbolicAlgebra k q) =
      RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 0) :=
  rfl

/-- Second canonical generator $X_2$ in `DarbouxFourHyperbolicAlgebra k q`. -/
@[expose] def X₂ : DarbouxFourHyperbolicAlgebra k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 1)

/-- Definitional equality for `DarbouxFourHyperbolicAlgebra.X₂`. -/
theorem X₂_def :
    (X₂ : DarbouxFourHyperbolicAlgebra k q) =
      RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 1) :=
  rfl

/-- Third canonical generator $F$ in `DarbouxFourHyperbolicAlgebra k q`. -/
@[expose] def F : DarbouxFourHyperbolicAlgebra k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 2)

/-- Definitional equality for `DarbouxFourHyperbolicAlgebra.F`. -/
theorem F_def :
    (F : DarbouxFourHyperbolicAlgebra k q) =
      RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 2) :=
  rfl

/-- The canonical generators `(X₁, X₂, F)` satisfy `IsDarbouxFourHyperbolicTriple q X₁ X₂ F`. -/
theorem isDarbouxFourHyperbolicTriple_generators :
    IsDarbouxFourHyperbolicTriple q (X₁ : DarbouxFourHyperbolicAlgebra k q) X₂ F := by
  refine ⟨?_, ?_, ?_⟩
  · have h := RingQuot.mkAlgHom_rel k (Rel.x₁_x₂ (k := k) (q := q))
    simpa [X₁_def, X₂_def, map_sub, map_mul] using h
  · have h := RingQuot.mkAlgHom_rel k (Rel.x₁_f (k := k) (q := q))
    simpa [X₁_def, F_def, map_sub, map_mul, map_neg] using h
  · have h := RingQuot.mkAlgHom_rel k (Rel.x₂_f (k := k) (q := q))
    simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_add, map_smul, map_pow] using h

/-- First hyperbolic relation $[X_1, X_2] = X_2$ in `DarbouxFourHyperbolicAlgebra k q`. -/
theorem X₁_mul_X₂_sub : (X₁ : DarbouxFourHyperbolicAlgebra k q) * X₂ - X₂ * X₁ = X₂ :=
  isDarbouxFourHyperbolicTriple_generators.1

/-- Second hyperbolic relation $[X_1, F] = -F$ in `DarbouxFourHyperbolicAlgebra k q`. -/
theorem X₁_mul_F_sub : (X₁ : DarbouxFourHyperbolicAlgebra k q) * F - F * X₁ = -F :=
  isDarbouxFourHyperbolicTriple_generators.2.1

/-- Cubic relation $[X_2, F] = 4 X_1^3 + q X_1$ in `DarbouxFourHyperbolicAlgebra k q`. -/
theorem X₂_mul_F_sub :
    (X₂ : DarbouxFourHyperbolicAlgebra k q) * F - F * X₂ = (4 : k) • X₁ ^ 3 + q • X₁ :=
  isDarbouxFourHyperbolicTriple_generators.2.2

/-- Generator evaluation map `Fin 3 → A` sending `0 ↦ x₁`, `1 ↦ x₂`, `2 ↦ f`. -/
@[expose] def tripleFn {A : Type*} (x₁ x₂ f : A) : Fin 3 → A
  | 0 => x₁
  | 1 => x₂
  | 2 => f

@[simp]
theorem tripleFn_zero {A : Type*} (x₁ x₂ f : A) : tripleFn x₁ x₂ f 0 = x₁ := rfl

@[simp]
theorem tripleFn_one {A : Type*} (x₁ x₂ f : A) : tripleFn x₁ x₂ f 1 = x₂ := rfl

@[simp]
theorem tripleFn_two {A : Type*} (x₁ x₂ f : A) : tripleFn x₁ x₂ f 2 = f := rfl

lemma lift_freeAlgebra_rel {A : Type*} [Ring A] [Algebra k A] {x₁ x₂ f : A}
    (h : IsDarbouxFourHyperbolicTriple q x₁ x₂ f) {u v : FreeAlgebra k (Fin 3)}
    (hrel : Rel k q u v) :
    FreeAlgebra.lift k (tripleFn x₁ x₂ f) u = FreeAlgebra.lift k (tripleFn x₁ x₂ f) v := by
  cases hrel with
  | x₁_x₂ => simp [h.1]
  | x₁_f => simp [h.2.1]
  | x₂_f => simp [h.2.2]

/-- Universal property of `DarbouxFourHyperbolicAlgebra k q` over `[CommRing k]`. -/
@[expose] def lift {A : Type*} [Ring A] [Algebra k A] :
    {p : A × A × A // IsDarbouxFourHyperbolicTriple q p.1 p.2.1 p.2.2} ≃
      (DarbouxFourHyperbolicAlgebra k q →ₐ[k] A) where
  toFun p :=
    RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2),
        fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel⟩
  invFun φ :=
    ⟨(φ X₁, φ X₂, φ F), isDarbouxFourHyperbolicTriple_generators.map φ⟩
  left_inv p := by
    ext
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 0)).trans (by simp)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 1)).trans (by simp)
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 2)).trans (by simp)
  right_inv φ := by
    let φ' : RingQuot (Rel k q) →ₐ[k] A := φ
    change RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)),
        fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourHyperbolicTriple_generators.map φ)
          hrel⟩ = φ'
    apply RingQuot.ringQuot_ext' k
    apply FreeAlgebra.hom_ext
    ext i
    fin_cases i
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourHyperbolicTriple_generators.map φ) hrel)
        (FreeAlgebra.ι k 0)).trans (by dsimp only [φ']; simp [X₁_def])
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourHyperbolicTriple_generators.map φ) hrel)
        (FreeAlgebra.ι k 1)).trans (by dsimp only [φ']; simp [X₂_def])
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourHyperbolicTriple_generators.map φ) hrel)
        (FreeAlgebra.ι k 2)).trans (by dsimp only [φ']; simp [F_def])

/-- Evaluating `lift p` at `X₁` returns `p.1.1`. -/
@[simp, grind =]
theorem lift_X₁ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxFourHyperbolicTriple q p.1 p.2.1 p.2.2}) :
    lift p X₁ = p.1.1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
    (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 0)).trans (by simp)

/-- Evaluating `lift p` at `X₂` returns `p.1.2.1`. -/
@[simp, grind =]
theorem lift_X₂ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxFourHyperbolicTriple q p.1 p.2.1 p.2.2}) :
    lift p X₂ = p.1.2.1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
    (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 1)).trans (by simp)

/-- Evaluating `lift p` at `F` returns `p.1.2.2`. -/
@[simp, grind =]
theorem lift_F {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxFourHyperbolicTriple q p.1 p.2.1 p.2.2}) :
    lift p F = p.1.2.2 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
    (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 2)).trans (by simp)

/-- Applying `lift.symm` to an algebra homomorphism `φ` extracts `(φ X₁, φ X₂, φ F)`. -/
@[simp, grind =]
theorem lift_symm_apply {A : Type*} [Ring A] [Algebra k A]
    (φ : DarbouxFourHyperbolicAlgebra k q →ₐ[k] A) :
    (lift.symm φ : A × A × A) = (φ X₁, φ X₂, φ F) :=
  rfl

/-- Two `k`-algebra homomorphisms out of `DarbouxFourHyperbolicAlgebra k q` agree if they agree
on `X₁`, `X₂`, and `F`. -/
@[ext (iff := false)]
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A]
    {φ ψ : DarbouxFourHyperbolicAlgebra k q →ₐ[k] A}
    (h₁ : φ X₁ = ψ X₁) (h₂ : φ X₂ = ψ X₂) (hF : φ F = ψ F) : φ = ψ := by
  apply lift.symm.injective
  ext <;> assumption

/-- Structural induction principle for `DarbouxFourHyperbolicAlgebra k q`. -/
theorem induction_on {motive : DarbouxFourHyperbolicAlgebra k q → Prop}
    (w : DarbouxFourHyperbolicAlgebra k q)
    (halg : ∀ r : k, motive (algebraMap k (DarbouxFourHyperbolicAlgebra k q) r))
    (hX₁ : motive X₁) (hX₂ : motive X₂) (hF : motive F)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  let mkA : FreeAlgebra k (Fin 3) →ₐ[k] DarbouxFourHyperbolicAlgebra k q :=
    RingQuot.mkAlgHom k (Rel k q)
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q) w
  induction u with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact halg r
  | grade1 i =>
    fin_cases i
    · exact hX₁
    · exact hX₂
    · exact hF
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb

/-- Any element of `DarbouxFourHyperbolicAlgebra k q` commuting with `X₁`, `X₂`, and `F` lies in
`Subalgebra.center k (DarbouxFourHyperbolicAlgebra k q)`. -/
theorem mem_center_of_commute_generators {z : DarbouxFourHyperbolicAlgebra k q}
    (h₁ : X₁ * z = z * X₁) (h₂ : X₂ * z = z * X₂) (hF : F * z = z * F) :
    z ∈ Subalgebra.center k (DarbouxFourHyperbolicAlgebra k q) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  induction w using induction_on with
  | halg r => exact Algebra.commutes r z
  | hX₁ => exact h₁
  | hX₂ => exact h₂
  | hF => exact hF
  | hadd a b ha hb => rw [add_mul, mul_add, ha, hb]
  | hmul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end Presentation

section Casimir

/-- Twice the hyperbolic Casimir element, $X_2 F + F X_2 + 2 X_1^4 + (2 + q) X_1^2$, well-defined
and central over any commutative ring `k` (`[CommRing k]`). -/
@[expose] def casimirDouble {k : Type*} [CommRing k] {q : k} : DarbouxFourHyperbolicAlgebra k q :=
  X₂ * F + F * X₂ + (2 : k) • X₁ ^ 4 + (2 + q) • X₁ ^ 2

/-- Definitional equality for `DarbouxFourHyperbolicAlgebra.casimirDouble`. -/
theorem casimirDouble_def {k : Type*} [CommRing k] {q : k} :
    (casimirDouble : DarbouxFourHyperbolicAlgebra k q) =
      X₂ * F + F * X₂ + (2 : k) • X₁ ^ 4 + (2 + q) • X₁ ^ 2 :=
  rfl

private lemma X₁_mul_casimirDouble {k : Type*} [CommRing k] {q : k} :
    (X₁ : DarbouxFourHyperbolicAlgebra k q) * casimirDouble = casimirDouble * X₁ := by
  have h12 : (X₁ : DarbouxFourHyperbolicAlgebra k q) * X₂ = X₂ * X₁ + X₂ := by
    calc X₁ * X₂ = (X₁ * X₂ - X₂ * X₁) + X₂ * X₁ := by abel
      _ = X₂ + X₂ * X₁ := by rw [X₁_mul_X₂_sub]
      _ = X₂ * X₁ + X₂ := by abel
  have h1f : (X₁ : DarbouxFourHyperbolicAlgebra k q) * F = F * X₁ - F := by
    calc X₁ * F = (X₁ * F - F * X₁) + F * X₁ := by abel
      _ = -F + F * X₁ := by rw [X₁_mul_F_sub]
      _ = F * X₁ - F := by abel
  have hx2 : (X₁ : DarbouxFourHyperbolicAlgebra k q) * X₁ ^ 2 = X₁ ^ 2 * X₁ := by
    simp [sq, mul_assoc]
  have hx4 : (X₁ : DarbouxFourHyperbolicAlgebra k q) * X₁ ^ 4 = X₁ ^ 4 * X₁ := by
    simp [pow_succ, mul_assoc]
  rw [casimirDouble_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hx2, hx4]
  calc
    X₁ * (X₂ * F) + X₁ * (F * X₂) + (2 : k) • (X₁ ^ 4 * X₁) + (2 + q) • (X₁ ^ 2 * X₁)
      = (X₁ * X₂) * F + (X₁ * F) * X₂ + (2 : k) • (X₁ ^ 4 * X₁) +
          (2 + q) • (X₁ ^ 2 * X₁) := by simp only [mul_assoc]
    _ = (X₂ * X₁ + X₂) * F + (F * X₁ - F) * X₂ + (2 : k) • (X₁ ^ 4 * X₁) +
          (2 + q) • (X₁ ^ 2 * X₁) := by rw [h12, h1f]
    _ = ((X₂ * (X₁ * F) + X₂ * F + F * (X₁ * X₂) - F * X₂) + (2 : k) • (X₁ ^ 4 * X₁)) +
          (2 + q) • (X₁ ^ 2 * X₁) := by
        have hm : ((X₂ : DarbouxFourHyperbolicAlgebra k q) * X₁ + X₂) * F + (F * X₁ - F) * X₂ =
            X₂ * (X₁ * F) + X₂ * F + F * (X₁ * X₂) - F * X₂ := by noncomm_ring
        rw [hm]
    _ = ((X₂ * (F * X₁ - F) + X₂ * F + F * (X₂ * X₁ + X₂) - F * X₂) +
          (2 : k) • (X₁ ^ 4 * X₁)) + (2 + q) • (X₁ ^ 2 * X₁) := by rw [h12, h1f]
    _ = X₂ * F * X₁ + F * X₂ * X₁ + (2 : k) • (X₁ ^ 4 * X₁) +
          (2 + q) • (X₁ ^ 2 * X₁) := by
        have hm : (X₂ : DarbouxFourHyperbolicAlgebra k q) * (F * X₁ - F) + X₂ * F +
            F * (X₂ * X₁ + X₂) - F * X₂ = X₂ * F * X₁ + F * X₂ * X₁ := by noncomm_ring
        rw [hm]

private lemma X₂_mul_casimirDouble {k : Type*} [CommRing k] {q : k} :
    (X₂ : DarbouxFourHyperbolicAlgebra k q) * casimirDouble = casimirDouble * X₂ := by
  have hx1_shift : (X₂ : DarbouxFourHyperbolicAlgebra k q) * X₁ = (X₁ - 1) * X₂ := by
    calc X₂ * X₁ = X₁ * X₂ - (X₁ * X₂ - X₂ * X₁) := by abel
      _ = X₁ * X₂ - X₂ := by rw [X₁_mul_X₂_sub]
      _ = (X₁ - 1) * X₂ := by rw [sub_mul, one_mul]
  have hx1_pow : ∀ n : ℕ,
      (X₂ : DarbouxFourHyperbolicAlgebra k q) * X₁ ^ n = (X₁ - 1) ^ n * X₂ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, hx1_shift, mul_assoc, ih, ← mul_assoc, ← pow_succ']
  have h2f : (X₂ : DarbouxFourHyperbolicAlgebra k q) * F =
      F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁) := by
    rw [← X₂_mul_F_sub]; abel
  have hf2 : F * (X₂ : DarbouxFourHyperbolicAlgebra k q) =
      X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁) := by
    rw [← X₂_mul_F_sub]
    noncomm_ring
  have hcomm_anti : (X₂ : DarbouxFourHyperbolicAlgebra k q) * (X₂ * F + F * X₂) -
      (X₂ * F + F * X₂) * X₂ =
      X₂ * ((4 : k) • X₁ ^ 3 + q • X₁) + ((4 : k) • X₁ ^ 3 + q • X₁) * X₂ := by
    calc
      X₂ * (X₂ * F + F * X₂) - (X₂ * F + F * X₂) * X₂
        = X₂ * (X₂ * F - F * X₂) + (X₂ * F - F * X₂) * X₂ := by noncomm_ring
      _ = X₂ * ((4 : k) • X₁ ^ 3 + q • X₁) + ((4 : k) • X₁ ^ 3 + q • X₁) * X₂ := by
          rw [X₂_mul_F_sub]
  have hshift_poly :
      X₂ * ((4 : k) • (X₁ : DarbouxFourHyperbolicAlgebra k q) ^ 3 + q • X₁) +
        ((4 : k) • X₁ ^ 3 + q • X₁) * X₂ +
        (2 : k) • (X₂ * X₁ ^ 4 - X₁ ^ 4 * X₂) +
        (2 + q) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) = 0 := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      hx1_pow 3, hx1_shift, hx1_pow 4, hx1_pow 2]
    simp only [Algebra.smul_def, map_add, map_ofNat]
    have htwo : (2 : DarbouxFourHyperbolicAlgebra k q) = 1 + 1 := one_add_one_eq_two.symm
    have hfour : (4 : DarbouxFourHyperbolicAlgebra k q) = 1 + 1 + 1 + 1 := by norm_num
    rw [hfour, htwo]
    noncomm_ring
  apply sub_eq_zero.mp
  calc
    X₂ * casimirDouble - casimirDouble * X₂
      = (X₂ * (X₂ * F + F * X₂) - (X₂ * F + F * X₂) * X₂) +
          (2 : k) • (X₂ * X₁ ^ 4 - X₁ ^ 4 * X₂) +
          (2 + q) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) := by
        rw [casimirDouble_def]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = 0 := by rw [hcomm_anti]; exact hshift_poly

private lemma F_mul_casimirDouble {k : Type*} [CommRing k] {q : k} :
    (F : DarbouxFourHyperbolicAlgebra k q) * casimirDouble = casimirDouble * F := by
  have hx1_shift : (F : DarbouxFourHyperbolicAlgebra k q) * X₁ = (X₁ + 1) * F := by
    calc F * X₁ = -(X₁ * F - F * X₁) + X₁ * F := by abel
      _ = -(-F) + X₁ * F := by rw [X₁_mul_F_sub]
      _ = (X₁ + 1) * F := by noncomm_ring
  have hx1_pow : ∀ n : ℕ,
      (F : DarbouxFourHyperbolicAlgebra k q) * X₁ ^ n = (X₁ + 1) ^ n * F := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, hx1_shift, mul_assoc, ih, ← mul_assoc, ← pow_succ']
  have hcomm_anti : (F : DarbouxFourHyperbolicAlgebra k q) * (X₂ * F + F * X₂) -
      (X₂ * F + F * X₂) * F =
      -(F * ((4 : k) • X₁ ^ 3 + q • X₁) + ((4 : k) • X₁ ^ 3 + q • X₁) * F) := by
    calc
      F * (X₂ * F + F * X₂) - (X₂ * F + F * X₂) * F
        = -(F * (X₂ * F - F * X₂) + (X₂ * F - F * X₂) * F) := by noncomm_ring
      _ = -(F * ((4 : k) • X₁ ^ 3 + q • X₁) + ((4 : k) • X₁ ^ 3 + q • X₁) * F) := by
          rw [X₂_mul_F_sub]
  have hshift_poly :
      -(F * ((4 : k) • (X₁ : DarbouxFourHyperbolicAlgebra k q) ^ 3 + q • X₁) +
          ((4 : k) • X₁ ^ 3 + q • X₁) * F) +
        (2 : k) • (F * X₁ ^ 4 - X₁ ^ 4 * F) +
        (2 + q) • (F * X₁ ^ 2 - X₁ ^ 2 * F) = 0 := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      hx1_pow 3, hx1_shift, hx1_pow 4, hx1_pow 2]
    simp only [Algebra.smul_def, map_add, map_ofNat]
    have htwo : (2 : DarbouxFourHyperbolicAlgebra k q) = 1 + 1 := one_add_one_eq_two.symm
    have hfour : (4 : DarbouxFourHyperbolicAlgebra k q) = 1 + 1 + 1 + 1 := by norm_num
    rw [hfour, htwo]
    noncomm_ring
  apply sub_eq_zero.mp
  calc
    F * casimirDouble - casimirDouble * F
      = (F * (X₂ * F + F * X₂) - (X₂ * F + F * X₂) * F) +
          (2 : k) • (F * X₁ ^ 4 - X₁ ^ 4 * F) +
          (2 + q) • (F * X₁ ^ 2 - X₁ ^ 2 * F) := by
        rw [casimirDouble_def]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = 0 := by rw [hcomm_anti]; exact hshift_poly

/-- Over any commutative ring `k` (`[CommRing k]`), `casimirDouble` belongs to
`Subalgebra.center k (DarbouxFourHyperbolicAlgebra k q)`. -/
theorem casimirDouble_mem_center {k : Type*} [CommRing k] {q : k} :
    (casimirDouble : DarbouxFourHyperbolicAlgebra k q) ∈
      Subalgebra.center k (DarbouxFourHyperbolicAlgebra k q) :=
  mem_center_of_commute_generators X₁_mul_casimirDouble X₂_mul_casimirDouble F_mul_casimirDouble

/-- The central Casimir element $\frac{1}{2}(X_2 F + F X_2) + X_1^4 + (1 + \frac{q}{2}) X_1^2$
of `DarbouxFourHyperbolicAlgebra k q` over `[Field k]`. (Note that this carries the
positive `+1/2` sign matching `[X₁, X₂] = X₂`, `[X₁, F] = -F`, and `[X₂, F] = 4 X₁³ + q X₁`.) -/
@[expose] def casimir {k : Type*} [Field k] {q : k} :
    DarbouxFourHyperbolicAlgebra k q :=
  (1 / 2 : k) • (X₂ * F + F * X₂) + X₁ ^ 4 + (1 + q / 2) • X₁ ^ 2

/-- Definitional equality for `DarbouxFourHyperbolicAlgebra.casimir`. -/
theorem casimir_def {k : Type*} [Field k] {q : k} :
    (casimir : DarbouxFourHyperbolicAlgebra k q) =
      (1 / 2 : k) • (X₂ * F + F * X₂) + X₁ ^ 4 + (1 + q / 2) • X₁ ^ 2 :=
  rfl

/-- Over `[Field k] [CharZero k]`, `DarbouxFourHyperbolicAlgebra.casimir` belongs to the center of
`DarbouxFourHyperbolicAlgebra k q`. -/
theorem casimir_mem_center {k : Type*} [Field k] [CharZero k] {q : k} :
    (casimir : DarbouxFourHyperbolicAlgebra k q) ∈
      Subalgebra.center k (DarbouxFourHyperbolicAlgebra k q) := by
  have hhalf : (casimir : DarbouxFourHyperbolicAlgebra k q) = (1 / 2 : k) • casimirDouble := by
    rw [casimir_def, casimirDouble_def, smul_add, smul_add, smul_add, smul_smul, smul_smul]
    have hc1 : (1 / 2 : k) * (2 : k) = 1 := by norm_num
    have hc2 : (1 / 2 : k) * (2 + q) = 1 + q / 2 := by ring
    rw [hc1, hc2, one_smul, ← smul_add]
  rw [hhalf]
  exact Subalgebra.smul_mem (Subalgebra.center k (DarbouxFourHyperbolicAlgebra k q))
    casimirDouble_mem_center (1 / 2 : k)

end Casimir

end DarbouxFourHyperbolicAlgebra

section ConcreteHyperbolicRep

open DarbouxFourHyperbolicAlgebra

/-- Lowering coefficient appearing in the action of `F` on `(ℕ × ℕ) →₀ k` in `hyperbolicRep`. -/
@[expose] def hyperbolicCoeff {k : Type*} [CommRing k] (q s : k) (n m : ℕ) : k :=
  ∑ j ∈ Finset.range n,
    ((4 : k) * (s + (j : k) - (m : k)) ^ 3 + q * (s + (j : k) - (m : k)))

/-- Definitional equality for `hyperbolicCoeff`. -/
theorem hyperbolicCoeff_def {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    hyperbolicCoeff q s n m =
      ∑ j ∈ Finset.range n,
        ((4 : k) * (s + (j : k) - (m : k)) ^ 3 + q * (s + (j : k) - (m : k))) :=
  rfl

/-- At `n = 0`, `hyperbolicCoeff q s 0 m = 0`. -/
@[simp, grind =]
theorem hyperbolicCoeff_zero {k : Type*} [CommRing k] (q s : k) (m : ℕ) :
    hyperbolicCoeff q s 0 m = 0 := by
  simp [hyperbolicCoeff_def]

/-- Recurrence relation for `hyperbolicCoeff q s (n + 1) m`. -/
theorem hyperbolicCoeff_succ {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    hyperbolicCoeff q s (n + 1) m =
      hyperbolicCoeff q s n m +
        ((4 : k) * (s + (n : k) - (m : k)) ^ 3 + q * (s + (n : k) - (m : k))) := by
  simp only [hyperbolicCoeff_def, Finset.sum_range_succ]

private noncomputable def hypX₁End {k : Type*} [CommRing k] (s : k) :
    Module.End k ((ℕ × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun nm : ℕ × ℕ ↦
    (s + (nm.1 : k) - (nm.2 : k)) • Finsupp.single nm 1

private noncomputable def hypX₂End {k : Type*} [CommRing k] :
    Module.End k ((ℕ × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun nm : ℕ × ℕ ↦ Finsupp.single (nm.1 + 1, nm.2) 1

private noncomputable def hypFEnd {k : Type*} [CommRing k] (q s : k) :
    Module.End k ((ℕ × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun nm : ℕ × ℕ ↦
    Finsupp.single (nm.1, nm.2 + 1) 1 -
      hyperbolicCoeff q s nm.1 nm.2 • Finsupp.single (nm.1 - 1, nm.2) 1

private lemma hypX₁End_single {k : Type*} [CommRing k] (s : k) (n m : ℕ) :
    hypX₁End s (Finsupp.single (n, m) 1) =
      (s + (n : k) - (m : k)) • Finsupp.single (n, m) 1 := by
  simp [hypX₁End]

private lemma hypX₂End_single {k : Type*} [CommRing k] (n m : ℕ) :
    (hypX₂End : Module.End k ((ℕ × ℕ) →₀ k)) (Finsupp.single (n, m) 1) =
      Finsupp.single (n + 1, m) 1 := by
  simp [hypX₂End]

private lemma hypFEnd_single {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    hypFEnd q s (Finsupp.single (n, m) 1) =
      Finsupp.single (n, m + 1) 1 -
        hyperbolicCoeff q s n m • Finsupp.single (n - 1, m) 1 := by
  simp [hypFEnd]

private lemma isDarbouxFourHyperbolicTriple_hypEnd {k : Type*} [CommRing k] (q s : k) :
    IsDarbouxFourHyperbolicTriple q (hypX₁End s) hypX₂End (hypFEnd q s) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finsupp.lhom_ext' fun ⟨n, m⟩ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    rw [hypX₂End_single, hypX₁End_single, hypX₁End_single, map_smul, hypX₂End_single, ← sub_smul]
    have hcoef : s + ((n + 1 : ℕ) : k) - (m : k) - (s + (n : k) - (m : k)) = 1 := by
      push_cast
      ring
    rw [hcoef, one_smul]
  · refine Finsupp.lhom_ext' fun ⟨n, m⟩ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      Finsupp.lsingle_apply]; rw [mul_apply_eq_comp, mul_apply_eq_comp]
    rw [hypFEnd_single, map_sub, map_smul, hypX₁End_single, hypX₁End_single, hypX₁End_single,
      map_smul, hypFEnd_single]
    cases n with
    | zero =>
      simp only [hyperbolicCoeff_zero, zero_smul, sub_zero]
      rw [← sub_smul]
      have hcoef : s + ((0 : ℕ) : k) - ((m + 1 : ℕ) : k) - (s + ((0 : ℕ) : k) - (m : k)) = -1 := by
        push_cast
        ring
      rw [hcoef, neg_one_smul]
    | succ r =>
      simp only [Nat.add_sub_cancel, smul_sub, smul_smul]
      have hsub : (s + ((r + 1 : ℕ) : k) - ((m + 1 : ℕ) : k)) -
          (s + ((r + 1 : ℕ) : k) - (m : k)) = -1 := by
        push_cast
        ring
      have hcoef : hyperbolicCoeff q s (r + 1) m * (s + (r : k) - (m : k)) -
          (s + ((r + 1 : ℕ) : k) - (m : k)) * hyperbolicCoeff q s (r + 1) m =
          -hyperbolicCoeff q s (r + 1) m := by
        push_cast
        ring
      calc
        ((s + ((r + 1 : ℕ) : k) - ((m + 1 : ℕ) : k)) • Finsupp.single (r + 1, m + 1) (1 : k) -
            (hyperbolicCoeff q s (r + 1) m * (s + (r : k) - (m : k))) •
              Finsupp.single (r, m) (1 : k)) -
            ((s + ((r + 1 : ℕ) : k) - (m : k)) • Finsupp.single (r + 1, m + 1) (1 : k) -
              ((s + ((r + 1 : ℕ) : k) - (m : k)) * hyperbolicCoeff q s (r + 1) m) •
                Finsupp.single (r, m) (1 : k))
          = (s + ((r + 1 : ℕ) : k) - ((m + 1 : ℕ) : k) -
                (s + ((r + 1 : ℕ) : k) - (m : k))) • Finsupp.single (r + 1, m + 1) (1 : k) -
              (hyperbolicCoeff q s (r + 1) m * (s + (r : k) - (m : k)) -
                (s + ((r + 1 : ℕ) : k) - (m : k)) * hyperbolicCoeff q s (r + 1) m) •
                  Finsupp.single (r, m) (1 : k) := by
            simp only [sub_smul]
            abel
        _ = -Finsupp.single (r + 1, m + 1) (1 : k) -
              (-hyperbolicCoeff q s (r + 1) m) • Finsupp.single (r, m) (1 : k) := by
            rw [hsub, hcoef, neg_one_smul]
        _ = -(Finsupp.single (r + 1, m + 1) (1 : k) -
              hyperbolicCoeff q s (r + 1) m • Finsupp.single (r, m) (1 : k)) := by
            rw [neg_smul]
            abel
  · refine Finsupp.lhom_ext' fun ⟨n, m⟩ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Finsupp.lsingle_apply]; rw [mul_apply_eq_comp, mul_apply_eq_comp]
    have hpow3 : (hypX₁End s ^ 3) (Finsupp.single (n, m) 1) =
        (s + (n : k) - (m : k)) ^ 3 • Finsupp.single (n, m) 1 := by
      rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp]
      simp only [hypX₁End_single, map_smul, smul_smul]
      congr 1
      ring
    rw [hypFEnd_single, map_sub, map_smul, hypX₂End_single, hypX₂End_single, hypX₂End_single,
      hypFEnd_single, hpow3, hypX₁End_single, smul_smul, smul_smul]
    have hdiff : hyperbolicCoeff q s (n + 1) m • Finsupp.single (n, m) (1 : k) -
        hyperbolicCoeff q s n m • Finsupp.single (n - 1 + 1, m) (1 : k) =
        ((4 : k) * (s + (n : k) - (m : k)) ^ 3 + q * (s + (n : k) - (m : k))) •
          Finsupp.single (n, m) (1 : k) := by
      cases n with
      | zero => simp [hyperbolicCoeff_succ]
      | succ r =>
        simp only [Nat.add_sub_cancel, hyperbolicCoeff_succ, add_smul]
        abel
    calc
      Finsupp.single (n + 1, m + 1) 1 -
          hyperbolicCoeff q s n m • Finsupp.single (n - 1 + 1, m) 1 -
          (Finsupp.single (n + 1, m + 1) 1 -
            hyperbolicCoeff q s (n + 1) m • Finsupp.single (n, m) 1)
        = hyperbolicCoeff q s (n + 1) m • Finsupp.single (n, m) 1 -
            hyperbolicCoeff q s n m • Finsupp.single (n - 1 + 1, m) 1 := by abel
      _ = ((4 : k) * (s + (n : k) - (m : k)) ^ 3 + q * (s + (n : k) - (m : k))) •
            Finsupp.single (n, m) 1 := hdiff
      _ = ((4 : k) * (s + (n : k) - (m : k)) ^ 3) • Finsupp.single (n, m) 1 +
            (q * (s + (n : k) - (m : k))) • Finsupp.single (n, m) 1 := by
          rw [add_smul]

/-- Infinite-dimensional representation of `DarbouxFourHyperbolicAlgebra k q` on `(ℕ × ℕ) →₀ k`
over any commutative ring `k` (`[CommRing k]`) with parameter `q : k` and highest-weight eigenvalue
`s : k`. -/
noncomputable def hyperbolicRep {k : Type*} [CommRing k] (q s : k) :
    DarbouxFourHyperbolicAlgebra k q →ₐ[k] Module.End k ((ℕ × ℕ) →₀ k) :=
  DarbouxFourHyperbolicAlgebra.lift ⟨(hypX₁End s, hypX₂End, hypFEnd q s),
    isDarbouxFourHyperbolicTriple_hypEnd q s⟩

/-- Action of `hyperbolicRep q s X₁` on the basis vector `Finsupp.single (n, m) 1`. -/
@[simp]
theorem hyperbolicRep_X₁_single {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    hyperbolicRep q s X₁ (Finsupp.single (n, m) 1) =
      (s + (n : k) - (m : k)) • Finsupp.single (n, m) 1 := by
  simp [hyperbolicRep, hypX₁End_single]

/-- Action of `hyperbolicRep q s X₂` on the basis vector `Finsupp.single (n, m) 1`. -/
@[simp]
theorem hyperbolicRep_X₂_single {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    hyperbolicRep q s X₂ (Finsupp.single (n, m) 1) = Finsupp.single (n + 1, m) 1 := by
  simp [hyperbolicRep, hypX₂End_single]

/-- Action of `hyperbolicRep q s F` on the basis vector `Finsupp.single (n, m) 1`. -/
@[simp]
theorem hyperbolicRep_F_single {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    hyperbolicRep q s F (Finsupp.single (n, m) 1) =
      Finsupp.single (n, m + 1) 1 -
        hyperbolicCoeff q s n m • Finsupp.single (n - 1, m) 1 := by
  simp [hyperbolicRep, hypFEnd_single]

/-- The highest-weight vector `Finsupp.single (0, 0) 1` is an `X₁`-eigenvector of eigenvalue `s`
under `hyperbolicRep q s`. -/
theorem hyperbolicRep_X₁_base {k : Type*} [CommRing k] (q s : k) :
    hyperbolicRep q s X₁ (Finsupp.single (0, 0) 1) = s • Finsupp.single (0, 0) 1 := by
  simp

/-- In `hyperbolicRep q s`, the monomial `(X₂ ^ n * F ^ m)` acting on `Finsupp.single (0, 0) 1`
equals `Finsupp.single (n, m) 1`. -/
theorem hyperbolicRep_monomial_single {k : Type*} [CommRing k] (q s : k) (n m : ℕ) :
    (hyperbolicRep q s X₂ ^ n * hyperbolicRep q s F ^ m) (Finsupp.single (0, 0) 1) =
      Finsupp.single (n, m) 1 := by
  have hm : ∀ r : ℕ, (hyperbolicRep q s F ^ r) (Finsupp.single (0, 0) 1) =
      Finsupp.single (0, r) 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hyperbolicRep_F_single]
      simp
  have hn : ∀ n : ℕ, (hyperbolicRep q s X₂ ^ n) (Finsupp.single (0, m) 1) =
      Finsupp.single (n, m) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih,
        hyperbolicRep_X₂_single]
  rw [mul_apply_eq_comp, hm m, hn n]

end ConcreteHyperbolicRep

end HyperbolicCompanion

end Papers.arxiv_2302_11945.DarbouxFour

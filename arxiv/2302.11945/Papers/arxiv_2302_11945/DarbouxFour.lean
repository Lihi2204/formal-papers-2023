module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Cubic Symmetry Algebra of the 2D Darboux Space $D_{\mathrm{IV}}$ (`arXiv:2302.11945`)

Self-contained Lean 4 formalization of the abstract cubic symmetry algebra $Q_4(3)$ of Section 3.4
(2D Darboux space $D_{\mathrm{IV}}$) of Ian Marquette, Junze Zhang, and Yao-Zhong Zhang,
*Infinite-dimensional representations of cubic and quintic algebras and special functions*
(`arXiv:2302.11945v2`).

## Main declarations

- `DarbouxFour.IsDarbouxFourTriple`, `DarbouxFour.DarbouxFourAlgebra`,
  `DarbouxFour.darbouxFourParam`: universal cubic algebra $Q_4(3)$ over `[CommRing k]` with
  parameter `q : k`, canonical generators `X₁`, `X₂`, `F`, universal property `lift`,
  extensionality `algHom_ext`, and structural induction `induction_on`.
- `DarbouxFour.DarbouxFourAlgebra.casimir`, `DarbouxFour.DarbouxFourAlgebra.casimir_mem_center`:
  the true central Casimir $X_2^2 + F^2 + 2 X_1^4 + (q - 2) X_1^2 \in Z(Q_4(3))$.
- `DarbouxFour.DarbouxFourAlgebra.jPlus`, `DarbouxFour.DarbouxFourAlgebra.jMinus`,
  `DarbouxFour.kVec`, `DarbouxFour.kVec_jPlus`, `DarbouxFour.kVec_X₁`, `DarbouxFour.kVec_jMinus`,
  `DarbouxFour.kVec_X₂`, `DarbouxFour.kVec_F`: complexified ladder operators
  $J_{\pm} = X_2 \pm i F$ and the repaired abstract ladder representation on
  `kVec ρ Ψ n m = (ρ jPlus ^ n * ρ jMinus ^ m) Ψ`.

## Source correspondence

- Source `.tex` (`arXiv:2302.11945`):
  Section 3.4, lines 678–735 (`\label{eq:44}` and Proposition on line 713).

## Formalization Notes

See `Papers/arxiv_2302_11945/DarbouxFourRep.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxFour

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

section UniversalAlgebra

/-- Specialization parameter $q = -2 \beta E + \frac{1}{2} - 2 \alpha c_4$ relating the physical
constants $(\alpha, \beta, c_4, E)$ of the $D_{\mathrm{IV}}$ superintegrable system to the
abstract cubic algebra parameter $q$ over a field `k`. -/
@[expose] def darbouxFourParam {k : Type*} [Field k] (α β c₄ E : k) : k :=
  -2 * β * E + 1 / 2 - 2 * α * c₄

/-- Definitional equality for `darbouxFourParam` over `[Field k]`. -/
theorem darbouxFourParam_def {k : Type*} [Field k] (α β c₄ E : k) :
    darbouxFourParam α β c₄ E = -2 * β * E + 1 / 2 - 2 * α * c₄ :=
  rfl

/-- A triple `(x₁, x₂, f)` in an associative `k`-algebra `A` (`[CommRing k] [Ring A] [Algebra k A]`)
satisfies the $D_{\mathrm{IV}}$ cubic algebra relations with parameter `q : k` if
`[x₁, x₂] = f`, `[x₁, f] = -x₂`, and `[x₂, f] = (4 : k) • x₁ ^ 3 + q • x₁`. -/
@[expose] def IsDarbouxFourTriple {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (q : k) (x₁ x₂ f : A) : Prop :=
  x₁ * x₂ - x₂ * x₁ = f ∧
    x₁ * f - f * x₁ = -x₂ ∧
    x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁

/-- Definitional equality for `IsDarbouxFourTriple`. -/
theorem isDarbouxFourTriple_def {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (q : k) (x₁ x₂ f : A) :
    IsDarbouxFourTriple q x₁ x₂ f =
      (x₁ * x₂ - x₂ * x₁ = f ∧
        x₁ * f - f * x₁ = -x₂ ∧
        x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁) :=
  rfl

/-- Characterization of `IsDarbouxFourTriple` by its three defining commutator identities. -/
@[grind =]
theorem isDarbouxFourTriple_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {q : k} {x₁ x₂ f : A} :
    IsDarbouxFourTriple q x₁ x₂ f ↔
      x₁ * x₂ - x₂ * x₁ = f ∧
        x₁ * f - f * x₁ = -x₂ ∧
        x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁ :=
  Iff.rfl

/-- Any $k$-algebra homomorphism `φ : A →ₐ[k] B` pushes a `DarbouxFour` triple forward. -/
theorem IsDarbouxFourTriple.map {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A →ₐ[k] B) {q : k} {x₁ x₂ f : A}
    (h : IsDarbouxFourTriple q x₁ x₂ f) :
    IsDarbouxFourTriple q (φ x₁) (φ x₂) (φ f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul] using congrArg φ h.1
  · simpa only [map_sub, map_mul, map_neg] using congrArg φ h.2.1
  · simpa only [map_sub, map_mul, map_add, map_smul, map_pow] using congrArg φ h.2.2

namespace DarbouxFourAlgebra

/-- Generating relation on `FreeAlgebra k (Fin 3)` (`[CommRing k]`) defining the cubic algebra
`DarbouxFourAlgebra k q`, where `0 ↦ X₁`, `1 ↦ X₂`, and `2 ↦ F`. -/
inductive Rel (k : Type*) [CommRing k] (q : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  /-- First commutator relation $[X_1, X_2] = F$. -/
  | x₁_x₂ : Rel k q
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (FreeAlgebra.ι k 2)
  /-- Second commutator relation $[X_1, F] = -X_2$. -/
  | x₁_f : Rel k q
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0)
      (-FreeAlgebra.ι k 1)
  /-- Cubic commutator relation $[X_2, F] = 4 X_1^3 + q X_1$. -/
  | x₂_f : Rel k q
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1)
      ((4 : k) • FreeAlgebra.ι k 0 ^ 3 + q • FreeAlgebra.ι k 0)

end DarbouxFourAlgebra

/-- The universal cubic symmetry algebra $Q_4(3)$ of the 2D Darboux space $D_{\mathrm{IV}}$ over
`[CommRing k]` with parameter `q : k`, constructed as `RingQuot` of `FreeAlgebra k (Fin 3)`. -/
abbrev DarbouxFourAlgebra (k : Type*) [CommRing k] (q : k) : Type _ :=
  RingQuot (DarbouxFourAlgebra.Rel k q)

namespace DarbouxFourAlgebra

section Presentation

variable {k : Type*} [CommRing k] {q : k}

/-- First canonical generator $X_1$ in `DarbouxFourAlgebra k q`. -/
@[expose] def X₁ : DarbouxFourAlgebra k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 0)

/-- Definitional equality for `DarbouxFourAlgebra.X₁`. -/
theorem X₁_def :
    (X₁ : DarbouxFourAlgebra k q) = RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 0) :=
  rfl

/-- Second canonical generator $X_2$ in `DarbouxFourAlgebra k q`. -/
@[expose] def X₂ : DarbouxFourAlgebra k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 1)

/-- Definitional equality for `DarbouxFourAlgebra.X₂`. -/
theorem X₂_def :
    (X₂ : DarbouxFourAlgebra k q) = RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 1) :=
  rfl

/-- Third canonical generator $F = [X_1, X_2]$ in `DarbouxFourAlgebra k q`. -/
@[expose] def F : DarbouxFourAlgebra k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 2)

/-- Definitional equality for `DarbouxFourAlgebra.F`. -/
theorem F_def :
    (F : DarbouxFourAlgebra k q) = RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k 2) :=
  rfl

/-- The canonical generators `(X₁, X₂, F)` satisfy `IsDarbouxFourTriple q X₁ X₂ F`. -/
theorem isDarbouxFourTriple_generators :
    IsDarbouxFourTriple q (X₁ : DarbouxFourAlgebra k q) X₂ F := by
  refine ⟨?_, ?_, ?_⟩
  · have h := RingQuot.mkAlgHom_rel k (Rel.x₁_x₂ (k := k) (q := q))
    simpa [X₁_def, X₂_def, F_def, map_sub, map_mul] using h
  · have h := RingQuot.mkAlgHom_rel k (Rel.x₁_f (k := k) (q := q))
    simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_neg] using h
  · have h := RingQuot.mkAlgHom_rel k (Rel.x₂_f (k := k) (q := q))
    simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_add, map_smul, map_pow] using h

/-- First defining commutation relation $[X_1, X_2] = F$ in `DarbouxFourAlgebra k q`. -/
theorem X₁_mul_X₂_sub : (X₁ : DarbouxFourAlgebra k q) * X₂ - X₂ * X₁ = F :=
  isDarbouxFourTriple_generators.1

/-- Second defining commutation relation $[X_1, F] = -X_2$ in `DarbouxFourAlgebra k q`. -/
theorem X₁_mul_F_sub : (X₁ : DarbouxFourAlgebra k q) * F - F * X₁ = -X₂ :=
  isDarbouxFourTriple_generators.2.1

/-- Third defining commutation relation $[X_2, F] = 4 X_1^3 + q X_1$ in `DarbouxFourAlgebra k q`. -/
theorem X₂_mul_F_sub :
    (X₂ : DarbouxFourAlgebra k q) * F - F * X₂ = (4 : k) • X₁ ^ 3 + q • X₁ :=
  isDarbouxFourTriple_generators.2.2

lemma lift_freeAlgebra_rel {A : Type*} [Ring A] [Algebra k A] {x₁ x₂ f : A}
    (h : IsDarbouxFourTriple q x₁ x₂ f) {u v : FreeAlgebra k (Fin 3)}
    (hrel : Rel k q u v) :
    FreeAlgebra.lift k (tripleFn x₁ x₂ f) u = FreeAlgebra.lift k (tripleFn x₁ x₂ f) v := by
  cases hrel with
  | x₁_x₂ => simp [h.1]
  | x₁_f => simp [h.2.1]
  | x₂_f => simp [h.2.2]

/-- Universal property of `DarbouxFourAlgebra k q` over `[CommRing k]` for any `[Ring A]`
`[Algebra k A]`: `k`-algebra homomorphisms out of `DarbouxFourAlgebra k q` correspond bijectively
to triples `(x₁, x₂, f)` satisfying `IsDarbouxFourTriple q x₁ x₂ f`. -/
@[expose] def lift {A : Type*} [Ring A] [Algebra k A] :
    {p : A × A × A // IsDarbouxFourTriple q p.1 p.2.1 p.2.2} ≃
      (DarbouxFourAlgebra k q →ₐ[k] A) where
  toFun p :=
    RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2),
        fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel⟩
  invFun φ :=
    ⟨(φ X₁, φ X₂, φ F), isDarbouxFourTriple_generators.map φ⟩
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
        fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourTriple_generators.map φ) hrel⟩ = φ'
    apply RingQuot.ringQuot_ext' k
    apply FreeAlgebra.hom_ext
    ext i
    fin_cases i
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourTriple_generators.map φ) hrel)
        (FreeAlgebra.ι k 0)).trans (by simp [φ', X₁_def])
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourTriple_generators.map φ) hrel)
        (FreeAlgebra.ι k 1)).trans (by simp [φ', X₂_def])
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
        (FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)))
        (fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxFourTriple_generators.map φ) hrel)
        (FreeAlgebra.ι k 2)).trans (by simp [φ', F_def])

/-- Evaluating `lift p` at the generator `X₁` returns `p.1.1`. -/
@[simp, grind =]
theorem lift_X₁ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxFourTriple q p.1 p.2.1 p.2.2}) :
    lift p X₁ = p.1.1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
    (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 0)).trans (by simp)

/-- Evaluating `lift p` at the generator `X₂` returns `p.1.2.1`. -/
@[simp, grind =]
theorem lift_X₂ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxFourTriple q p.1 p.2.1 p.2.2}) :
    lift p X₂ = p.1.2.1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
    (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 1)).trans (by simp)

/-- Evaluating `lift p` at the generator `F` returns `p.1.2.2`. -/
@[simp, grind =]
theorem lift_F {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxFourTriple q p.1 p.2.1 p.2.2}) :
    lift p F = p.1.2.2 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k q)
    (FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel) (FreeAlgebra.ι k 2)).trans (by simp)

/-- Applying `lift.symm` to an algebra homomorphism `φ` extracts `(φ X₁, φ X₂, φ F)`. -/
@[simp, grind =]
theorem lift_symm_apply {A : Type*} [Ring A] [Algebra k A]
    (φ : DarbouxFourAlgebra k q →ₐ[k] A) :
    (lift.symm φ : A × A × A) = (φ X₁, φ X₂, φ F) :=
  rfl

/-- Two `k`-algebra homomorphisms out of `DarbouxFourAlgebra k q` agree if they agree on
`X₁`, `X₂`, and `F`. -/
@[ext (iff := false)]
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A] {φ ψ : DarbouxFourAlgebra k q →ₐ[k] A}
    (h₁ : φ X₁ = ψ X₁) (h₂ : φ X₂ = ψ X₂) (hF : φ F = ψ F) : φ = ψ := by
  apply lift.symm.injective
  ext <;> assumption

/-- Structural induction principle for `DarbouxFourAlgebra k q` over `[CommRing k]`. -/
theorem induction_on {motive : DarbouxFourAlgebra k q → Prop} (w : DarbouxFourAlgebra k q)
    (halg : ∀ r : k, motive (algebraMap k (DarbouxFourAlgebra k q) r))
    (hX₁ : motive X₁) (hX₂ : motive X₂) (hF : motive F)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  let mkA : FreeAlgebra k (Fin 3) →ₐ[k] DarbouxFourAlgebra k q :=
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

/-- Any element of `DarbouxFourAlgebra k q` commuting with `X₁`, `X₂`, and `F` lies in the
center `Subalgebra.center k (DarbouxFourAlgebra k q)`. -/
theorem mem_center_of_commute_generators {z : DarbouxFourAlgebra k q}
    (h₁ : X₁ * z = z * X₁) (h₂ : X₂ * z = z * X₂) (hF : F * z = z * F) :
    z ∈ Subalgebra.center k (DarbouxFourAlgebra k q) := by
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

variable {k : Type*} [CommRing k] {q : k}

/-- The true central Casimir element $C = X_2^2 + F^2 + 2 X_1^4 + (q - 2) X_1^2$ of
`DarbouxFourAlgebra k q`. -/
@[expose] def casimir : DarbouxFourAlgebra k q :=
  X₂ ^ 2 + F ^ 2 + (2 : k) • X₁ ^ 4 + (q - 2) • X₁ ^ 2

/-- Definitional equality for `DarbouxFourAlgebra.casimir`. -/
theorem casimir_def :
    (casimir : DarbouxFourAlgebra k q) =
      X₂ ^ 2 + F ^ 2 + (2 : k) • X₁ ^ 4 + (q - 2) • X₁ ^ 2 :=
  rfl

private lemma X₁_mul_casimir :
    (X₁ : DarbouxFourAlgebra k q) * casimir = casimir * X₁ := by
  have h12 : (X₁ : DarbouxFourAlgebra k q) * X₂ = X₂ * X₁ + F :=
    eq_add_of_sub_eq' X₁_mul_X₂_sub
  have h1f : (X₁ : DarbouxFourAlgebra k q) * F = F * X₁ - X₂ := by
    calc X₁ * F = (X₁ * F - F * X₁) + F * X₁ := by abel
      _ = -X₂ + F * X₁ := by rw [X₁_mul_F_sub]
      _ = F * X₁ - X₂ := by abel
  have hX₁ : (X₁ : DarbouxFourAlgebra k q) * (X₁ ^ 2) = X₁ ^ 2 * X₁ := by
    simp [sq, mul_assoc]
  have hX₁4 : (X₁ : DarbouxFourAlgebra k q) * (X₁ ^ 4) = X₁ ^ 4 * X₁ := by
    simp [pow_succ, mul_assoc]
  rw [casimir_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hX₁, hX₁4, sq, sq]
  calc
    X₁ * (X₂ * X₂) + X₁ * (F * F) + (2 : k) • (X₁ ^ 4 * X₁) + (q - 2) • (X₁ ^ 2 * X₁)
      = (X₁ * X₂) * X₂ + (X₁ * F) * F + (2 : k) • (X₁ ^ 4 * X₁) +
          (q - 2) • (X₁ ^ 2 * X₁) := by noncomm_ring
    _ = (X₂ * X₁ + F) * X₂ + (F * X₁ - X₂) * F + (2 : k) • (X₁ ^ 4 * X₁) +
          (q - 2) • (X₁ ^ 2 * X₁) := by rw [h12, h1f]
    _ = X₂ * (X₁ * X₂) + F * X₂ + F * (X₁ * F) - X₂ * F + (2 : k) • (X₁ ^ 4 * X₁) +
          (q - 2) • (X₁ ^ 2 * X₁) := by noncomm_ring
    _ = X₂ * (X₂ * X₁ + F) + F * X₂ + F * (F * X₁ - X₂) - X₂ * F + (2 : k) • (X₁ ^ 4 * X₁) +
          (q - 2) • (X₁ ^ 2 * X₁) := by rw [h12, h1f]
    _ = X₂ * X₂ * X₁ + F * F * X₁ + (2 : k) • (X₁ ^ 4 * X₁) +
          (q - 2) • (X₁ ^ 2 * X₁) := by noncomm_ring

private lemma X₂_mul_casimir :
    (X₂ : DarbouxFourAlgebra k q) * casimir = casimir * X₂ := by
  have h12 : (X₂ : DarbouxFourAlgebra k q) * X₁ = X₁ * X₂ - F := by
    rw [← X₁_mul_X₂_sub]
    noncomm_ring
  have h1f : (X₁ : DarbouxFourAlgebra k q) * F = F * X₁ - X₂ := by
    calc X₁ * F = (X₁ * F - F * X₁) + F * X₁ := by abel
      _ = -X₂ + F * X₁ := by rw [X₁_mul_F_sub]
      _ = F * X₁ - X₂ := by abel
  have h2f : (X₂ : DarbouxFourAlgebra k q) * F = F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁) := by
    rw [← X₂_mul_F_sub]; abel
  have hf2_eq : F * (X₂ : DarbouxFourAlgebra k q) = X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁) := by
    calc F * X₂ = X₂ * F - (X₂ * F - F * X₂) := by abel
      _ = X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁) := by rw [X₂_mul_F_sub]
  rw [casimir_def]
  have hsq : (X₂ : DarbouxFourAlgebra k q) * (X₂ ^ 2) = X₂ ^ 2 * X₂ := by
    simp [sq, mul_assoc]
  have hf2 : (X₂ : DarbouxFourAlgebra k q) * F ^ 2 - F ^ 2 * X₂ =
      (4 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) + q • (X₁ * F + F * X₁) := by
    calc
      X₂ * F ^ 2 - F ^ 2 * X₂
        = (X₂ * F) * F - F * (F * X₂) := by simp [sq, mul_assoc]
      _ = (F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁)) * F - F * (F * X₂) := by rw [h2f]
      _ = (F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁)) * F -
            F * (X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁)) := by
          congr 2
      _ = (4 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) + q • (X₁ * F + F * X₁) := by
          simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc]
          abel
  have hx12 : (X₂ : DarbouxFourAlgebra k q) * X₁ ^ 2 - X₁ ^ 2 * X₂ = -(F * X₁ + X₁ * F) := by
    calc
      X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂
        = (X₂ * X₁) * X₁ - X₁ * (X₁ * X₂) := by simp [sq, mul_assoc]
      _ = (X₁ * X₂ - F) * X₁ - X₁ * (X₁ * X₂) := by rw [h12]
      _ = (X₁ * X₂ - F) * X₁ - X₁ * (X₂ * X₁ + F) := by
          have h12' : (X₁ : DarbouxFourAlgebra k q) * X₂ = X₂ * X₁ + F := by
            calc X₁ * X₂ = (X₁ * X₂ - X₂ * X₁) + X₂ * X₁ := by abel
              _ = F + X₂ * X₁ := by rw [X₁_mul_X₂_sub]
              _ = X₂ * X₁ + F := by abel
          congr 2
      _ = X₁ * (X₂ * X₁) - F * X₁ - X₁ * (X₂ * X₁) - X₁ * F := by noncomm_ring
      _ = -(F * X₁ + X₁ * F) := by noncomm_ring
  have hx14 : (2 : k) • ((X₂ : DarbouxFourAlgebra k q) * X₁ ^ 4 - X₁ ^ 4 * X₂) =
      -((2 : k) • (F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F)) := by
    have hstep : (X₂ : DarbouxFourAlgebra k q) * X₁ ^ 4 - X₁ ^ 4 * X₂ =
        -(F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F) := by
      have hcomm : (X₂ : DarbouxFourAlgebra k q) * X₁ - X₁ * X₂ = -F := by
        rw [← X₁_mul_X₂_sub]; noncomm_ring
      calc
        (X₂ : DarbouxFourAlgebra k q) * X₁ ^ 4 - X₁ ^ 4 * X₂
          = (X₂ * X₁ - X₁ * X₂) * X₁ ^ 3 + X₁ * (X₂ * X₁ - X₁ * X₂) * X₁ ^ 2 +
              X₁ ^ 2 * (X₂ * X₁ - X₁ * X₂) * X₁ + X₁ ^ 3 * (X₂ * X₁ - X₁ * X₂) := by
            noncomm_ring
        _ = (-F) * X₁ ^ 3 + X₁ * (-F) * X₁ ^ 2 + X₁ ^ 2 * (-F) * X₁ + X₁ ^ 3 * (-F) := by
            rw [hcomm]
        _ = -(F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F) := by
            noncomm_ring
    rw [hstep, smul_neg]
  have hcomb : (4 : k) • ((X₁ : DarbouxFourAlgebra k q) ^ 3 * F + F * X₁ ^ 3) -
      (2 : k) • (F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F) =
      (2 : k) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) := by
    have hsplit : ((F : DarbouxFourAlgebra k q) * X₁ - X₁ * F) * X₁ ^ 2 +
        X₁ ^ 2 * (X₁ * F - F * X₁) = X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂ := by
      have hfx1 : F * X₁ - X₁ * F = (X₂ : DarbouxFourAlgebra k q) := by
        rw [h1f]; noncomm_ring
      rw [hfx1, X₁_mul_F_sub]
      noncomm_ring
    rw [← hsplit]
    simp only [Algebra.smul_def, map_ofNat]
    noncomm_ring
  apply sub_eq_zero.mp
  calc
    X₂ * (X₂ ^ 2 + F ^ 2 + (2 : k) • X₁ ^ 4 + (q - 2) • X₁ ^ 2) -
        (X₂ ^ 2 + F ^ 2 + (2 : k) • X₁ ^ 4 + (q - 2) • X₁ ^ 2) * X₂
      = (X₂ * X₂ ^ 2 - X₂ ^ 2 * X₂) + (X₂ * F ^ 2 - F ^ 2 * X₂) +
          (2 : k) • (X₂ * X₁ ^ 4 - X₁ ^ 4 * X₂) +
          (q - 2) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = 0 + ((4 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) + q • (X₁ * F + F * X₁)) +
          -((2 : k) • (F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F)) +
          (q - 2) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) := by
        rw [hsq, sub_self, hf2, hx14]
    _ = ((4 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) -
            (2 : k) • (F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F)) +
          q • (X₁ * F + F * X₁) + (q - 2) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) := by
        simp only [sub_smul, smul_add, smul_sub]
        abel
    _ = (2 : k) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) + q • (X₁ * F + F * X₁) +
          (q - 2) • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) := by rw [hcomb]
    _ = q • (X₂ * X₁ ^ 2 - X₁ ^ 2 * X₂) + q • (X₁ * F + F * X₁) := by
        rw [sub_smul]
        abel
    _ = q • (-(F * X₁ + X₁ * F)) + q • (X₁ * F + F * X₁) := by rw [hx12]
    _ = 0 := by rw [smul_neg, add_comm (F * X₁) (X₁ * F), neg_add_cancel]

private lemma F_mul_casimir :
    (F : DarbouxFourAlgebra k q) * casimir = casimir * F := by
  have h12 : (X₁ : DarbouxFourAlgebra k q) * X₂ = X₂ * X₁ + F :=
    eq_add_of_sub_eq' X₁_mul_X₂_sub
  have h1f : (F : DarbouxFourAlgebra k q) * X₁ = X₁ * F + X₂ := by
    calc F * X₁ = -(X₁ * F - F * X₁) + X₁ * F := by abel
      _ = -(-X₂) + X₁ * F := by rw [X₁_mul_F_sub]
      _ = X₁ * F + X₂ := by abel
  have hf2 : (F : DarbouxFourAlgebra k q) * X₂ = X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁) := by
    rw [← X₂_mul_F_sub]
    noncomm_ring
  rw [casimir_def]
  have hfsq : (F : DarbouxFourAlgebra k q) * F ^ 2 = F ^ 2 * F := by
    simp [sq, mul_assoc]
  have hx2sq : (F : DarbouxFourAlgebra k q) * X₂ ^ 2 - X₂ ^ 2 * F =
      -(4 : k) • (X₁ ^ 3 * X₂ + X₂ * X₁ ^ 3) - q • (X₁ * X₂ + X₂ * X₁) := by
    calc
      F * X₂ ^ 2 - X₂ ^ 2 * F
        = (F * X₂) * X₂ - X₂ * (X₂ * F) := by simp [sq, mul_assoc]
      _ = (X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁)) * X₂ - X₂ * (X₂ * F) := by rw [hf2]
      _ = (X₂ * F - ((4 : k) • X₁ ^ 3 + q • X₁)) * X₂ -
            X₂ * (F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁)) := by
          have h2f' : (X₂ : DarbouxFourAlgebra k q) * F = F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁) := by
            calc X₂ * F = (X₂ * F - F * X₂) + F * X₂ := by abel
              _ = ((4 : k) • X₁ ^ 3 + q • X₁) + F * X₂ := by rw [X₂_mul_F_sub]
              _ = F * X₂ + ((4 : k) • X₁ ^ 3 + q • X₁) := by abel
          congr 2
      _ = -(4 : k) • (X₁ ^ 3 * X₂ + X₂ * X₁ ^ 3) - q • (X₁ * X₂ + X₂ * X₁) := by
          simp only [add_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
            mul_assoc, neg_smul]
          abel
  have hx12 : (F : DarbouxFourAlgebra k q) * X₁ ^ 2 - X₁ ^ 2 * F = X₂ * X₁ + X₁ * X₂ := by
    calc
      F * X₁ ^ 2 - X₁ ^ 2 * F
        = (F * X₁) * X₁ - X₁ * (X₁ * F) := by simp [sq, mul_assoc]
      _ = (X₁ * F + X₂) * X₁ - X₁ * (X₁ * F) := by rw [h1f]
      _ = (X₁ * F + X₂) * X₁ - X₁ * (F * X₁ - X₂) := by
          have h1f' : (X₁ : DarbouxFourAlgebra k q) * F = F * X₁ - X₂ := by
            calc X₁ * F = (X₁ * F - F * X₁) + F * X₁ := by abel
              _ = -X₂ + F * X₁ := by rw [X₁_mul_F_sub]
              _ = F * X₁ - X₂ := by abel
          congr 2
      _ = X₂ * X₁ + X₁ * X₂ := by noncomm_ring
  have hx14 : (2 : k) • ((F : DarbouxFourAlgebra k q) * X₁ ^ 4 - X₁ ^ 4 * F) =
      (2 : k) • (X₂ * X₁ ^ 3 + X₁ * X₂ * X₁ ^ 2 + X₁ ^ 2 * X₂ * X₁ + X₁ ^ 3 * X₂) := by
    have hstep : (F : DarbouxFourAlgebra k q) * X₁ ^ 4 - X₁ ^ 4 * F =
        X₂ * X₁ ^ 3 + X₁ * X₂ * X₁ ^ 2 + X₁ ^ 2 * X₂ * X₁ + X₁ ^ 3 * X₂ := by
      have hcomm : (F : DarbouxFourAlgebra k q) * X₁ - X₁ * F = X₂ := by
        rw [h1f]; noncomm_ring
      calc
        (F : DarbouxFourAlgebra k q) * X₁ ^ 4 - X₁ ^ 4 * F
          = (F * X₁ - X₁ * F) * X₁ ^ 3 + X₁ * (F * X₁ - X₁ * F) * X₁ ^ 2 +
              X₁ ^ 2 * (F * X₁ - X₁ * F) * X₁ + X₁ ^ 3 * (F * X₁ - X₁ * F) := by
            noncomm_ring
        _ = X₂ * X₁ ^ 3 + X₁ * X₂ * X₁ ^ 2 + X₁ ^ 2 * X₂ * X₁ + X₁ ^ 3 * X₂ := by
            rw [hcomm]
    rw [hstep]
  have hcomb : -(4 : k) • ((X₁ : DarbouxFourAlgebra k q) ^ 3 * X₂ + X₂ * X₁ ^ 3) +
      (2 : k) • (X₂ * X₁ ^ 3 + X₁ * X₂ * X₁ ^ 2 + X₁ ^ 2 * X₂ * X₁ + X₁ ^ 3 * X₂) =
      (2 : k) • (F * X₁ ^ 2 - X₁ ^ 2 * F) := by
    have hsplit : ((X₁ : DarbouxFourAlgebra k q) * X₂ - X₂ * X₁) * X₁ ^ 2 +
        X₁ ^ 2 * (X₂ * X₁ - X₁ * X₂) = F * X₁ ^ 2 - X₁ ^ 2 * F := by
      rw [X₁_mul_X₂_sub, show X₂ * X₁ - X₁ * X₂ = -(F : DarbouxFourAlgebra k q) by
        rw [← X₁_mul_X₂_sub]; noncomm_ring]
      noncomm_ring
    rw [← hsplit]
    simp only [Algebra.smul_def, map_neg, map_ofNat]
    noncomm_ring
  apply sub_eq_zero.mp
  calc
    F * (X₂ ^ 2 + F ^ 2 + (2 : k) • X₁ ^ 4 + (q - 2) • X₁ ^ 2) -
        (X₂ ^ 2 + F ^ 2 + (2 : k) • X₁ ^ 4 + (q - 2) • X₁ ^ 2) * F
      = (F * X₂ ^ 2 - X₂ ^ 2 * F) + (F * F ^ 2 - F ^ 2 * F) +
          (2 : k) • (F * X₁ ^ 4 - X₁ ^ 4 * F) +
          (q - 2) • (F * X₁ ^ 2 - X₁ ^ 2 * F) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = (-(4 : k) • (X₁ ^ 3 * X₂ + X₂ * X₁ ^ 3) - q • (X₁ * X₂ + X₂ * X₁)) + 0 +
          (2 : k) • (X₂ * X₁ ^ 3 + X₁ * X₂ * X₁ ^ 2 + X₁ ^ 2 * X₂ * X₁ + X₁ ^ 3 * X₂) +
          (q - 2) • (F * X₁ ^ 2 - X₁ ^ 2 * F) := by
        rw [hfsq, sub_self, hx2sq, hx14]
    _ = (-(4 : k) • (X₁ ^ 3 * X₂ + X₂ * X₁ ^ 3) +
            (2 : k) • (X₂ * X₁ ^ 3 + X₁ * X₂ * X₁ ^ 2 + X₁ ^ 2 * X₂ * X₁ + X₁ ^ 3 * X₂)) -
          q • (X₁ * X₂ + X₂ * X₁) + (q - 2) • (F * X₁ ^ 2 - X₁ ^ 2 * F) := by
        simp only [sub_smul, smul_add, smul_sub, neg_smul]
        abel
    _ = (2 : k) • (F * X₁ ^ 2 - X₁ ^ 2 * F) - q • (X₁ * X₂ + X₂ * X₁) +
          (q - 2) • (F * X₁ ^ 2 - X₁ ^ 2 * F) := by rw [hcomb]
    _ = q • (F * X₁ ^ 2 - X₁ ^ 2 * F) - q • (X₁ * X₂ + X₂ * X₁) := by
        rw [sub_smul]
        abel
    _ = q • (X₂ * X₁ + X₁ * X₂) - q • (X₁ * X₂ + X₂ * X₁) := by rw [hx12]
    _ = 0 := by rw [add_comm (X₂ * X₁) (X₁ * X₂), sub_self]

/-- Over any commutative ring `k` (`[CommRing k]`), the true Casimir element
`DarbouxFourAlgebra.casimir` lies in the center of `DarbouxFourAlgebra k q`. -/
theorem casimir_mem_center :
    (casimir : DarbouxFourAlgebra k q) ∈ Subalgebra.center k (DarbouxFourAlgebra k q) :=
  mem_center_of_commute_generators X₁_mul_casimir X₂_mul_casimir F_mul_casimir

end Casimir

end DarbouxFourAlgebra

end UniversalAlgebra

section ComplexLadder

open DarbouxFourAlgebra

namespace DarbouxFourAlgebra

variable {q : ℂ}

/-- Complexified raising operator $J_+ = X_2 + i F$ in `DarbouxFourAlgebra ℂ q`. -/
@[expose] def jPlus : DarbouxFourAlgebra ℂ q :=
  X₂ + Complex.I • F

/-- Definitional equality for `DarbouxFourAlgebra.jPlus`. -/
theorem jPlus_def : (jPlus : DarbouxFourAlgebra ℂ q) = X₂ + Complex.I • F :=
  rfl

/-- Complexified lowering operator $J_- = X_2 - i F$ in `DarbouxFourAlgebra ℂ q`. -/
@[expose] def jMinus : DarbouxFourAlgebra ℂ q :=
  X₂ - Complex.I • F

/-- Definitional equality for `DarbouxFourAlgebra.jMinus`. -/
theorem jMinus_def : (jMinus : DarbouxFourAlgebra ℂ q) = X₂ - Complex.I • F :=
  rfl

/-- Reconstruction of `X₂` from the ladder operators: $X_2 = \frac{1}{2}(J_+ + J_-)$. -/
theorem X₂_eq_half_jPlus_add_jMinus :
    (X₂ : DarbouxFourAlgebra ℂ q) = (1 / 2 : ℂ) • (jPlus + jMinus) := by
  rw [jPlus_def, jMinus_def]
  have hsum : (X₂ : DarbouxFourAlgebra ℂ q) + Complex.I • F + (X₂ - Complex.I • F) =
      (2 : ℂ) • X₂ := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

/-- Reconstruction of `F` from the ladder operators: $F = -\frac{i}{2}(J_+ - J_-)$. -/
theorem F_eq_neg_half_I_jPlus_sub_jMinus :
    (F : DarbouxFourAlgebra ℂ q) = (-(Complex.I / 2)) • (jPlus - jMinus) := by
  rw [jPlus_def, jMinus_def]
  have hdiff : (X₂ : DarbouxFourAlgebra ℂ q) + Complex.I • F - (X₂ - Complex.I • F) =
      (2 * Complex.I) • F := by
    rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]
    abel
  rw [hdiff, smul_smul]
  have hcoef : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
    calc
      -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := by norm_num
  rw [hcoef, one_smul]

/-- Commutation relation $[X_1, J_+] = -i J_+$ in `DarbouxFourAlgebra ℂ q`. -/
theorem X₁_mul_jPlus_sub :
    (X₁ : DarbouxFourAlgebra ℂ q) * jPlus - jPlus * X₁ = -Complex.I • jPlus := by
  rw [jPlus_def]
  calc
    X₁ * (X₂ + Complex.I • F) - (X₂ + Complex.I • F) * X₁
      = (X₁ * X₂ - X₂ * X₁) + Complex.I • (X₁ * F - F * X₁) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = F + Complex.I • (-X₂) := by rw [X₁_mul_X₂_sub, X₁_mul_F_sub]
    _ = -Complex.I • (X₂ + Complex.I • F) := by
        rw [smul_neg, neg_smul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
        abel

/-- Commutation relation $[X_1, J_-] = i J_-$ in `DarbouxFourAlgebra ℂ q`. -/
theorem X₁_mul_jMinus_sub :
    (X₁ : DarbouxFourAlgebra ℂ q) * jMinus - jMinus * X₁ = Complex.I • jMinus := by
  rw [jMinus_def]
  calc
    X₁ * (X₂ - Complex.I • F) - (X₂ - Complex.I • F) * X₁
      = (X₁ * X₂ - X₂ * X₁) - Complex.I • (X₁ * F - F * X₁) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = F - Complex.I • (-X₂) := by rw [X₁_mul_X₂_sub, X₁_mul_F_sub]
    _ = Complex.I • (X₂ - Complex.I • F) := by
        rw [smul_neg, sub_neg_eq_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
          sub_neg_eq_add]
        abel

/-- Commutation relation $[J_+, J_-] = (-2 i) \cdot (4 X_1^3 + q X_1)$ in
`DarbouxFourAlgebra ℂ q`. -/
theorem jPlus_mul_jMinus_sub :
    (jPlus : DarbouxFourAlgebra ℂ q) * jMinus - jMinus * jPlus =
      (-2 * Complex.I) • ((4 : ℂ) • X₁ ^ 3 + q • X₁) := by
  rw [jPlus_def, jMinus_def]
  calc
    (X₂ + Complex.I • F) * (X₂ - Complex.I • F) -
        (X₂ - Complex.I • F) * (X₂ + Complex.I • F)
      = (-2 * Complex.I) • (X₂ * F - F * X₂) := by
        have hcalc : ((X₂ : DarbouxFourAlgebra ℂ q) + Complex.I • F) * (X₂ - Complex.I • F) -
            (X₂ - Complex.I • F) * (X₂ + Complex.I • F) =
            (-(2 * Complex.I)) • (X₂ * F - F * X₂) := by
          rw [show (-(2 * Complex.I) : ℂ) = -(Complex.I + Complex.I) by ring, neg_smul, add_smul,
            smul_sub]
          simp only [add_mul, mul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
            smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
          abel
        rw [hcalc]
        congr 1; ring
    _ = (-2 * Complex.I) • ((4 : ℂ) • X₁ ^ 3 + q • X₁) := by rw [X₂_mul_F_sub]

end DarbouxFourAlgebra

/-- Ladder shift vectors `kVec ρ Ψ n m = (ρ jPlus ^ n * ρ jMinus ^ m) Ψ` generated from an
`X₁`-eigenvector `Ψ` under a `ℂ`-algebra representation `ρ`. -/
@[expose] def kVec {q : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : DarbouxFourAlgebra ℂ q →ₐ[ℂ] Module.End ℂ V) (Ψ : V) (n m : ℕ) : V :=
  (ρ jPlus ^ n * ρ jMinus ^ m) Ψ

/-- Definitional equality for `kVec`. -/
theorem kVec_def {q : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : DarbouxFourAlgebra ℂ q →ₐ[ℂ] Module.End ℂ V) (Ψ : V) (n m : ℕ) :
    kVec ρ Ψ n m = (ρ jPlus ^ n * ρ jMinus ^ m) Ψ :=
  rfl

/-- Raising coefficient appearing in the action of `jMinus` on `kVec ρ Ψ n m`. -/
@[expose] def ladderCoeff (q s : ℂ) (n m : ℕ) : ℂ :=
  2 * Complex.I * ∑ j ∈ Finset.range n,
    (4 * (s + Complex.I * ((m : ℂ) - (j : ℂ))) ^ 3 +
      q * (s + Complex.I * ((m : ℂ) - (j : ℂ))))

/-- Definitional equality for `ladderCoeff`. -/
theorem ladderCoeff_def (q s : ℂ) (n m : ℕ) :
    ladderCoeff q s n m =
      2 * Complex.I * ∑ j ∈ Finset.range n,
        (4 * (s + Complex.I * ((m : ℂ) - (j : ℂ))) ^ 3 +
          q * (s + Complex.I * ((m : ℂ) - (j : ℂ)))) :=
  rfl

/-- At `n = 0`, `ladderCoeff q s 0 m = 0`. -/
@[simp, grind =]
theorem ladderCoeff_zero (q s : ℂ) (m : ℕ) : ladderCoeff q s 0 m = 0 := by
  simp [ladderCoeff_def]

/-- Recurrence relation for `ladderCoeff q s (n + 1) m`. -/
theorem ladderCoeff_succ (q s : ℂ) (n m : ℕ) :
    ladderCoeff q s (n + 1) m =
      ladderCoeff q s n m +
        2 * Complex.I * (4 * (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 +
          q * (s + Complex.I * ((m : ℂ) - (n : ℂ)))) := by
  simp only [ladderCoeff_def, Finset.sum_range_succ, mul_add]

section AbstractLadder

variable {q s : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : DarbouxFourAlgebra ℂ q →ₐ[ℂ] Module.End ℂ V) {Ψ : V}

/-- Action of `ρ jPlus` on `kVec ρ Ψ n m`: `ρ jPlus (kVec ρ Ψ n m) = kVec ρ Ψ (n + 1) m`. -/
theorem kVec_jPlus (n m : ℕ) :
    ρ jPlus (kVec ρ Ψ n m) = kVec ρ Ψ (n + 1) m := by
  simp only [kVec_def, pow_succ', mul_assoc, mul_apply_eq_comp]

private lemma end_X₁_mul_jPlus :
    ρ X₁ * ρ jPlus = ρ jPlus * ρ X₁ - Complex.I • ρ jPlus := by
  have h := congrArg ρ X₁_mul_jPlus_sub
  rw [map_sub, map_mul, map_mul, map_smul, neg_smul] at h
  rw [← sub_eq_zero] at h ⊢; rw [← h]; abel

private lemma end_X₁_mul_jMinus :
    ρ X₁ * ρ jMinus = ρ jMinus * ρ X₁ + Complex.I • ρ jMinus := by
  have h := congrArg ρ X₁_mul_jMinus_sub
  rw [map_sub, map_mul, map_mul, map_smul] at h
  exact eq_add_of_sub_eq' h

private lemma end_jMinus_mul_jPlus :
    ρ jMinus * ρ jPlus =
      ρ jPlus * ρ jMinus + (2 * Complex.I) • ((4 : ℂ) • ρ X₁ ^ 3 + q • ρ X₁) := by
  have h := congrArg ρ jPlus_mul_jMinus_sub
  rw [map_sub, map_mul, map_mul, map_smul, map_add, map_smul, map_smul, map_pow] at h
  calc
    ρ jMinus * ρ jPlus = ρ jPlus * ρ jMinus - (ρ jPlus * ρ jMinus - ρ jMinus * ρ jPlus) := by
      noncomm_ring
    _ = ρ jPlus * ρ jMinus - (-2 * Complex.I) • ((4 : ℂ) • ρ X₁ ^ 3 + q • ρ X₁) := by rw [h]
    _ = ρ jPlus * ρ jMinus + (2 * Complex.I) • ((4 : ℂ) • ρ X₁ ^ 3 + q • ρ X₁) := by
        rw [show (-2 * Complex.I : ℂ) = -(2 * Complex.I) by ring, neg_smul, sub_neg_eq_add]

/-- Eigenvalue action of `ρ X₁` on `kVec ρ Ψ n m` when `ρ X₁ Ψ = s • Ψ`:
`ρ X₁ (kVec ρ Ψ n m) = (s + i * (m - n)) • kVec ρ Ψ n m`. -/
theorem kVec_X₁ (hΨ : ρ X₁ Ψ = s • Ψ) (n m : ℕ) :
    ρ X₁ (kVec ρ Ψ n m) = (s + Complex.I * ((m : ℂ) - (n : ℂ))) • kVec ρ Ψ n m := by
  have hm : ∀ k : ℕ, ρ X₁ ((ρ jMinus ^ k) Ψ) = (s + Complex.I * (k : ℂ)) • ((ρ jMinus ^ k) Ψ) := by
    intro k
    induction k with
    | zero => simpa using hΨ
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc
        ρ X₁ (ρ jMinus ((ρ jMinus ^ k) Ψ))
          = (ρ X₁ * ρ jMinus) ((ρ jMinus ^ k) Ψ) := rfl
        _ = (ρ jMinus * ρ X₁ + Complex.I • ρ jMinus) ((ρ jMinus ^ k) Ψ) := by rw [end_X₁_mul_jMinus]
        _ = ρ jMinus (ρ X₁ ((ρ jMinus ^ k) Ψ)) + Complex.I • ρ jMinus ((ρ jMinus ^ k) Ψ) := rfl
        _ = ρ jMinus ((s + Complex.I * (k : ℂ)) • ((ρ jMinus ^ k) Ψ)) +
              Complex.I • ρ jMinus ((ρ jMinus ^ k) Ψ) := by rw [ih]
        _ = (s + Complex.I * ((k + 1 : ℕ) : ℂ)) • ρ jMinus ((ρ jMinus ^ k) Ψ) := by
            rw [map_smul, ← add_smul]
            congr 1
            push_cast
            ring
  have hn : ∀ n : ℕ,
      ρ X₁ (kVec ρ Ψ n m) = (s + Complex.I * ((m : ℂ) - (n : ℂ))) • kVec ρ Ψ n m := by
    intro n
    induction n with
    | zero =>
      simpa [kVec_def] using hm m
    | succ n ih =>
      rw [← kVec_jPlus]
      calc
        ρ X₁ (ρ jPlus (kVec ρ Ψ n m))
          = (ρ X₁ * ρ jPlus) (kVec ρ Ψ n m) := rfl
        _ = (ρ jPlus * ρ X₁ - Complex.I • ρ jPlus) (kVec ρ Ψ n m) := by rw [end_X₁_mul_jPlus]
        _ = ρ jPlus (ρ X₁ (kVec ρ Ψ n m)) - Complex.I • ρ jPlus (kVec ρ Ψ n m) := rfl
        _ = ρ jPlus ((s + Complex.I * ((m : ℂ) - (n : ℂ))) • kVec ρ Ψ n m) -
              Complex.I • ρ jPlus (kVec ρ Ψ n m) := by rw [ih]
        _ = (s + Complex.I * ((m : ℂ) - ((n + 1 : ℕ) : ℂ))) • ρ jPlus (kVec ρ Ψ n m) := by
            rw [map_smul, ← sub_smul]
            congr 1
            push_cast
            ring
  exact hn n

/-- Action of `ρ jMinus` on `kVec ρ Ψ n m` when `ρ X₁ Ψ = s • Ψ`. -/
theorem kVec_jMinus (hΨ : ρ X₁ Ψ = s • Ψ) (n m : ℕ) :
    ρ jMinus (kVec ρ Ψ n m) =
      kVec ρ Ψ n (m + 1) + ladderCoeff q s n m • kVec ρ Ψ (n - 1) m := by
  induction n with
  | zero =>
    simp [kVec_def, pow_succ']
  | succ n ih =>
    rw [← kVec_jPlus]
    have hpow3 : (ρ X₁ ^ 3) (kVec ρ Ψ n m) =
        (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 • kVec ρ Ψ n m := by
      have h1 := kVec_X₁ ρ hΨ n m
      calc
        (ρ X₁ ^ 3) (kVec ρ Ψ n m)
          = ρ X₁ (ρ X₁ (ρ X₁ (kVec ρ Ψ n m))) := by
            simp [pow_succ', mul_apply_eq_comp]
        _ = (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 • kVec ρ Ψ n m := by
            rw [h1, map_smul, map_smul, h1, map_smul, h1, smul_smul, smul_smul]
            congr 1
            ring
    have hpoly : ((4 : ℂ) • ρ X₁ ^ 3 + q • ρ X₁) (kVec ρ Ψ n m) =
        (4 * (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 +
          q * (s + Complex.I * ((m : ℂ) - (n : ℂ)))) • kVec ρ Ψ n m := by
      change (4 : ℂ) • (ρ X₁ ^ 3) (kVec ρ Ψ n m) + q • ρ X₁ (kVec ρ Ψ n m) = _
      rw [hpow3, kVec_X₁ ρ hΨ n m, smul_smul, smul_smul, ← add_smul]
    have hjplus_ih : ρ jPlus (ρ jMinus (kVec ρ Ψ n m)) =
        kVec ρ Ψ (n + 1) (m + 1) + ladderCoeff q s n m • kVec ρ Ψ n m := by
      rw [ih, map_add, map_smul, kVec_jPlus, kVec_jPlus]
      cases n with
      | zero => simp
      | succ k => simp
    calc
      ρ jMinus (ρ jPlus (kVec ρ Ψ n m))
        = (ρ jMinus * ρ jPlus) (kVec ρ Ψ n m) := rfl
      _ = (ρ jPlus * ρ jMinus + (2 * Complex.I) • ((4 : ℂ) • ρ X₁ ^ 3 + q • ρ X₁))
            (kVec ρ Ψ n m) := by rw [end_jMinus_mul_jPlus]
      _ = ρ jPlus (ρ jMinus (kVec ρ Ψ n m)) +
            (2 * Complex.I) • ((4 : ℂ) • ρ X₁ ^ 3 + q • ρ X₁) (kVec ρ Ψ n m) := rfl
      _ = kVec ρ Ψ (n + 1) (m + 1) + ladderCoeff q s n m • kVec ρ Ψ n m +
            (2 * Complex.I * (4 * (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 +
              q * (s + Complex.I * ((m : ℂ) - (n : ℂ))))) • kVec ρ Ψ n m := by
          rw [hjplus_ih, hpoly, smul_smul]
      _ = kVec ρ Ψ (n + 1) (m + 1) + ladderCoeff q s (n + 1) m • kVec ρ Ψ n m := by
          rw [add_assoc, ← add_smul, ← ladderCoeff_succ]

/-- Action of `ρ X₂` on `kVec ρ Ψ n m` when `ρ X₁ Ψ = s • Ψ`. -/
theorem kVec_X₂ (hΨ : ρ X₁ Ψ = s • Ψ) (n m : ℕ) :
    ρ X₂ (kVec ρ Ψ n m) =
      (1 / 2 : ℂ) • (kVec ρ Ψ (n + 1) m + kVec ρ Ψ n (m + 1) +
        ladderCoeff q s n m • kVec ρ Ψ (n - 1) m) := by
  rw [X₂_eq_half_jPlus_add_jMinus, map_smul, map_add]
  change (1 / 2 : ℂ) • (ρ jPlus (kVec ρ Ψ n m) + ρ jMinus (kVec ρ Ψ n m)) = _
  rw [kVec_jPlus, kVec_jMinus ρ hΨ n m, add_assoc]

/-- Action of `ρ F` on `kVec ρ Ψ n m` when `ρ X₁ Ψ = s • Ψ`. -/
theorem kVec_F (hΨ : ρ X₁ Ψ = s • Ψ) (n m : ℕ) :
    ρ F (kVec ρ Ψ n m) =
      (-(Complex.I / 2)) • (kVec ρ Ψ (n + 1) m -
        (kVec ρ Ψ n (m + 1) + ladderCoeff q s n m • kVec ρ Ψ (n - 1) m)) := by
  rw [F_eq_neg_half_I_jPlus_sub_jMinus, map_smul, map_sub]
  change (-(Complex.I / 2)) • (ρ jPlus (kVec ρ Ψ n m) - ρ jMinus (kVec ρ Ψ n m)) = _
  rw [kVec_jPlus, kVec_jMinus ρ hΨ n m]

end AbstractLadder

end ComplexLadder

end Papers.arxiv_2302_11945.DarbouxFour

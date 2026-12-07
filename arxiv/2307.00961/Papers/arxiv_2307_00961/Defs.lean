module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# 3-Hom-Lie Algebras, Hom-Leibniz Algebras, 3-Hom-Leibniz Algebras, and Representations

Core algebraic structures for 3-Hom-Lie algebras, Hom-Leibniz algebras, 3-Hom-Leibniz algebras,
fundamental object algebras `⋀² L`, and representations of 3-Hom-Lie algebras over a commutative
ring `K`.

## Main declarations

- `ThreeHomLieAlgebra`: 3-Hom-Lie algebra `(L, [·, ·, ·], α)` with alternating trilinear
  bracket, multiplicative twist endomorphism `α`, and the Hom-Filippov-Jacobi identity.
- `ThreeHomLieAlgebra.IsRegular`, `ThreeHomLieAlgebra.twistEquiv`: regularity
  (bijectivity of `α`) and the induced linear automorphism.
- `ThreeHomLieHom`, `ThreeHomLieEquiv`: homomorphisms and isomorphisms of
  3-Hom-Lie algebras.
- `Papers.arxiv_2307_00961.HomLeibnizAlgebra`: Hom-Leibniz algebra `(L, [·, ·], α)`.
- `ThreeHomLieAlgebra.fundamentalHomLeibniz`: the canonical Hom-Leibniz algebra
  structure on the exterior square `⋀[K]^2 L` of fundamental objects of a 3-Hom-Lie algebra.
- `Papers.arxiv_2307_00961.ThreeHomLieRep`, `Papers.arxiv_2307_00961.ThreeHomLieRep.IsRegular`,
  `ThreeHomLieAlgebra.adjointRep`: representations `(V; ρ, β)` of a 3-Hom-Lie algebra,
  regular representations, and the adjoint representation.
- `Papers.arxiv_2307_00961.ThreeHomLeibnizAlgebra`, `Papers.arxiv_2307_00961.ThreeHomLeibnizHom`,
  `ThreeHomLeibnizSubalgebra`, `ThreeHomLieAlgebra.toThreeHomLeibnizAlgebra`:
  3-Hom-Leibniz algebras, homomorphisms, subalgebras, and the forgetful coercion from 3-Hom-Lie
  algebras.

## Source correspondence

- `main.tex` (Section 2):
  - Definition 2.1 & Eq. (2.1) (lines 138–146): `ThreeHomLieAlgebra`,
    `ThreeHomLieAlgebra.IsRegular`.
  - Homomorphisms & isomorphisms (lines 148–152): `ThreeHomLieHom`, `ThreeHomLieEquiv`.
  - Definition 2.2 (lines 154–163): `HomLeibnizAlgebra`.
  - Fundamental objects `⋀² L` (lines 165–170): `ThreeHomLieAlgebra.fundamentalHomLeibniz`.
  - Definition 2.3 & Eqs. (2.2)–(2.4) (lines 172–182): `ThreeHomLieRep`,
    `ThreeHomLieRep.IsRegular`.
  - Adjoint representation (lines 184–186): `ThreeHomLieAlgebra.adjointRep`.
  - Definition 2.4 & Eq. (2.5) (lines 188–195): `ThreeHomLeibnizAlgebra`.
-/

public section

namespace Papers.arxiv_2307_00961

universe u v w

/-! ### Helper lemmas for 2-element and 3-element alternating maps -/

section AlternatingHelpers

variable {K : Type u} {L : Type v} {M : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]

/-- Convenience evaluation of a binary alternating map on two arguments. -/
@[expose] def alt2 (f : L [⋀^Fin 2]→ₗ[K] M) (x y : L) : M := f ![x, y]

/-- Convenience evaluation of a ternary alternating map on three arguments. -/
@[expose] def alt3 (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : M := f ![x, y, z]

lemma alt2_def (f : L [⋀^Fin 2]→ₗ[K] M) (x y : L) : alt2 f x y = f ![x, y] := by rfl

lemma alt3_def (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f x y z = f ![x, y, z] := by rfl

@[simp]
lemma alt2_zero (x y : L) : alt2 (0 : L [⋀^Fin 2]→ₗ[K] M) x y = 0 := by rfl

@[simp]
lemma alt3_zero (x y z : L) : alt3 (0 : L [⋀^Fin 3]→ₗ[K] M) x y z = 0 := by rfl

@[simp]
lemma alt2_add_left (f : L [⋀^Fin 2]→ₗ[K] M) (x₁ x₂ y : L) :
    alt2 f (x₁ + x₂) y = alt2 f x₁ y + alt2 f x₂ y := by
  have h : ![x₁ + x₂, y] = Function.update ![x₁, y] 0 (x₁ + x₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x₁, y] = Function.update ![x₁, y] 0 x₁ := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x₂, y] = Function.update ![x₁, y] 0 x₂ := by
    ext i; fin_cases i <;> rfl
  rw [alt2_def, alt2_def, alt2_def, h, f.map_update_add, ← h1, ← h2]

@[simp]
lemma alt2_add_right (f : L [⋀^Fin 2]→ₗ[K] M) (x y₁ y₂ : L) :
    alt2 f x (y₁ + y₂) = alt2 f x y₁ + alt2 f x y₂ := by
  have h : ![x, y₁ + y₂] = Function.update ![x, y₁] 1 (y₁ + y₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y₁] = Function.update ![x, y₁] 1 y₁ := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x, y₂] = Function.update ![x, y₁] 1 y₂ := by
    ext i; fin_cases i <;> rfl
  rw [alt2_def, alt2_def, alt2_def, h, f.map_update_add, ← h1, ← h2]

@[simp]
lemma alt2_smul_left (f : L [⋀^Fin 2]→ₗ[K] M) (c : K) (x y : L) :
    alt2 f (c • x) y = c • alt2 f x y := by
  have h : ![c • x, y] = Function.update ![x, y] 0 (c • x) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y] = Function.update ![x, y] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [alt2_def, alt2_def, h, f.map_update_smul, ← h1]

@[simp]
lemma alt2_smul_right (f : L [⋀^Fin 2]→ₗ[K] M) (c : K) (x y : L) :
    alt2 f x (c • y) = c • alt2 f x y := by
  have h : ![x, c • y] = Function.update ![x, y] 1 (c • y) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y] = Function.update ![x, y] 1 y := by
    ext i; fin_cases i <;> rfl
  rw [alt2_def, alt2_def, h, f.map_update_smul, ← h1]

@[simp]
lemma alt2_zero_left (f : L [⋀^Fin 2]→ₗ[K] M) (y : L) : alt2 f 0 y = 0 := by
  simpa using alt2_smul_left f 0 0 y

@[simp]
lemma alt2_zero_right (f : L [⋀^Fin 2]→ₗ[K] M) (x : L) : alt2 f x 0 = 0 := by
  simpa using alt2_smul_right f 0 x 0

@[simp]
lemma alt2_neg_left (f : L [⋀^Fin 2]→ₗ[K] M) (x y : L) : alt2 f (-x) y = -alt2 f x y := by
  simpa using alt2_smul_left f (-1) x y

@[simp]
lemma alt2_neg_right (f : L [⋀^Fin 2]→ₗ[K] M) (x y : L) : alt2 f x (-y) = -alt2 f x y := by
  simpa using alt2_smul_right f (-1) x y

@[simp]
lemma alt2_sub_left (f : L [⋀^Fin 2]→ₗ[K] M) (x₁ x₂ y : L) :
    alt2 f (x₁ - x₂) y = alt2 f x₁ y - alt2 f x₂ y := by
  rw [sub_eq_add_neg, alt2_add_left, alt2_neg_left, ← sub_eq_add_neg]

@[simp]
lemma alt2_sub_right (f : L [⋀^Fin 2]→ₗ[K] M) (x y₁ y₂ : L) :
    alt2 f x (y₁ - y₂) = alt2 f x y₁ - alt2 f x y₂ := by
  rw [sub_eq_add_neg, alt2_add_right, alt2_neg_right, ← sub_eq_add_neg]

@[simp]
lemma alt2_self (f : L [⋀^Fin 2]→ₗ[K] M) (x : L) : alt2 f x x = 0 :=
  f.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

lemma alt2_swap (f : L [⋀^Fin 2]→ₗ[K] M) (x y : L) : alt2 f y x = -alt2 f x y := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [alt2_def, alt2_def, h, f.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp

@[simp]
lemma alt3_add_left (f : L [⋀^Fin 3]→ₗ[K] M) (x₁ x₂ y z : L) :
    alt3 f (x₁ + x₂) y z = alt3 f x₁ y z + alt3 f x₂ y z := by
  have h : ![x₁ + x₂, y, z] = Function.update ![x₁, y, z] 0 (x₁ + x₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x₁, y, z] = Function.update ![x₁, y, z] 0 x₁ := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x₂, y, z] = Function.update ![x₁, y, z] 0 x₂ := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, alt3_def, h, f.map_update_add, ← h1, ← h2]

@[simp]
lemma alt3_add_mid (f : L [⋀^Fin 3]→ₗ[K] M) (x y₁ y₂ z : L) :
    alt3 f x (y₁ + y₂) z = alt3 f x y₁ z + alt3 f x y₂ z := by
  have h : ![x, y₁ + y₂, z] = Function.update ![x, y₁, z] 1 (y₁ + y₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y₁, z] = Function.update ![x, y₁, z] 1 y₁ := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x, y₂, z] = Function.update ![x, y₁, z] 1 y₂ := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, alt3_def, h, f.map_update_add, ← h1, ← h2]

@[simp]
lemma alt3_add_right (f : L [⋀^Fin 3]→ₗ[K] M) (x y z₁ z₂ : L) :
    alt3 f x y (z₁ + z₂) = alt3 f x y z₁ + alt3 f x y z₂ := by
  have h : ![x, y, z₁ + z₂] = Function.update ![x, y, z₁] 2 (z₁ + z₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y, z₁] = Function.update ![x, y, z₁] 2 z₁ := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x, y, z₂] = Function.update ![x, y, z₁] 2 z₂ := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, alt3_def, h, f.map_update_add, ← h1, ← h2]

@[simp]
lemma alt3_smul_left (f : L [⋀^Fin 3]→ₗ[K] M) (c : K) (x y z : L) :
    alt3 f (c • x) y z = c • alt3 f x y z := by
  have h : ![c • x, y, z] = Function.update ![x, y, z] 0 (c • x) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y, z] = Function.update ![x, y, z] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, h, f.map_update_smul, ← h1]

@[simp]
lemma alt3_smul_mid (f : L [⋀^Fin 3]→ₗ[K] M) (c : K) (x y z : L) :
    alt3 f x (c • y) z = c • alt3 f x y z := by
  have h : ![x, c • y, z] = Function.update ![x, y, z] 1 (c • y) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y, z] = Function.update ![x, y, z] 1 y := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, h, f.map_update_smul, ← h1]

@[simp]
lemma alt3_smul_right (f : L [⋀^Fin 3]→ₗ[K] M) (c : K) (x y z : L) :
    alt3 f x y (c • z) = c • alt3 f x y z := by
  have h : ![x, y, c • z] = Function.update ![x, y, z] 2 (c • z) := by
    ext i; fin_cases i <;> rfl
  have h1 : ![x, y, z] = Function.update ![x, y, z] 2 z := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, h, f.map_update_smul, ← h1]

@[simp]
lemma alt3_zero_left (f : L [⋀^Fin 3]→ₗ[K] M) (y z : L) : alt3 f 0 y z = 0 := by
  simpa using alt3_smul_left f 0 0 y z

@[simp]
lemma alt3_zero_mid (f : L [⋀^Fin 3]→ₗ[K] M) (x z : L) : alt3 f x 0 z = 0 := by
  simpa using alt3_smul_mid f 0 x 0 z

@[simp]
lemma alt3_zero_right (f : L [⋀^Fin 3]→ₗ[K] M) (x y : L) : alt3 f x y 0 = 0 := by
  simpa using alt3_smul_right f 0 x y 0

@[simp]
lemma alt3_neg_left (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f (-x) y z = -alt3 f x y z := by
  simpa using alt3_smul_left f (-1) x y z

@[simp]
lemma alt3_neg_mid (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f x (-y) z = -alt3 f x y z := by
  simpa using alt3_smul_mid f (-1) x y z

@[simp]
lemma alt3_neg_right (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f x y (-z) = -alt3 f x y z := by
  simpa using alt3_smul_right f (-1) x y z

@[simp]
lemma alt3_sub_left (f : L [⋀^Fin 3]→ₗ[K] M) (x₁ x₂ y z : L) :
    alt3 f (x₁ - x₂) y z = alt3 f x₁ y z - alt3 f x₂ y z := by
  rw [sub_eq_add_neg, alt3_add_left, alt3_neg_left, ← sub_eq_add_neg]

@[simp]
lemma alt3_sub_mid (f : L [⋀^Fin 3]→ₗ[K] M) (x y₁ y₂ z : L) :
    alt3 f x (y₁ - y₂) z = alt3 f x y₁ z - alt3 f x y₂ z := by
  rw [sub_eq_add_neg, alt3_add_mid, alt3_neg_mid, ← sub_eq_add_neg]

@[simp]
lemma alt3_sub_right (f : L [⋀^Fin 3]→ₗ[K] M) (x y z₁ z₂ : L) :
    alt3 f x y (z₁ - z₂) = alt3 f x y z₁ - alt3 f x y z₂ := by
  rw [sub_eq_add_neg, alt3_add_right, alt3_neg_right, ← sub_eq_add_neg]

lemma alt3_swap_12 (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f y x z = -alt3 f x y z := by
  have h : ![y, x, z] = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, h, f.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp

lemma alt3_swap_23 (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f x z y = -alt3 f x y z := by
  have h : ![x, z, y] = ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, h, f.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp

lemma alt3_swap_13 (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f z y x = -alt3 f x y z := by
  have h : ![z, y, x] = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 2 := by
    ext i; fin_cases i <;> rfl
  rw [alt3_def, alt3_def, h, f.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp

lemma alt3_cycle_left (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f y z x = alt3 f x y z := by
  rw [alt3_swap_23 f y x z, alt3_swap_12 f x y z, neg_neg]

lemma alt3_cycle_right (f : L [⋀^Fin 3]→ₗ[K] M) (x y z : L) : alt3 f z x y = alt3 f x y z := by
  rw [alt3_swap_12 f x z y, alt3_swap_23 f x y z, neg_neg]

/-- Construct a binary alternating map from a bilinear map that vanishes on the diagonal. -/
@[expose] def mkAlt2 (B : L →ₗ[K] L →ₗ[K] M) (hdiag : ∀ x, B x x = 0) : L [⋀^Fin 2]→ₗ[K] M where
  toFun v := B (v 0) (v 1)
  map_update_add' := by
    intro inst v i x y
    have h10 : (1 : Fin 2) ≠ 0 := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
    have h01 : (0 : Fin 2) ≠ 1 := h10.symm
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10]
      exact map_add (B.flip (v 1)) x y
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01]
      exact map_add (B (v 0)) x y
  map_update_smul' := by
    intro inst v i c x
    have h10 : (1 : Fin 2) ≠ 0 := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
    have h01 : (0 : Fin 2) ≠ 1 := h10.symm
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10]
      exact map_smul (B.flip (v 1)) c x
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01]
      exact map_smul (B (v 0)) c x
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · simp only [Fin.zero_eta, Fin.mk_one] at hij
      rw [hij]; exact hdiag (v 1)
    · simp only [Fin.zero_eta, Fin.mk_one] at hij
      rw [hij]; exact hdiag (v 0)
    · exact (hne rfl).elim

@[simp]
lemma mkAlt2_apply (B : L →ₗ[K] L →ₗ[K] M) (hdiag : ∀ x, B x x = 0) (v : Fin 2 → L) :
    mkAlt2 B hdiag v = B (v 0) (v 1) := by rfl

@[simp]
lemma alt2_mkAlt2 (B : L →ₗ[K] L →ₗ[K] M) (hdiag : ∀ x, B x x = 0) (x y : L) :
    alt2 (mkAlt2 B hdiag) x y = B x y := by rfl

end AlternatingHelpers

/-! ### 3-Hom-Lie algebras, homomorphisms, and regularity -/

section ThreeHomLie

variable (K : Type u) (L : Type v) [CommRing K] [AddCommGroup L] [Module K L]

/-- A 3-Hom-Lie algebra over a commutative ring `K` consists of a `K`-module `L`, an alternating
trilinear bracket `[·, ·, ·] : L [⋀^Fin 3]→ₗ[K] L`, and a `K`-linear map `α : L →ₗ[K] L`
preserving the bracket and satisfying the Hom-Filippov-Jacobi identity. -/
@[ext]
structure ThreeHomLieAlgebra where
  /-- The alternating trilinear bracket `[·, ·, ·]`. -/
  bracket : L [⋀^Fin 3]→ₗ[K] L
  /-- The multiplicative linear twisting map `α`. -/
  twist : L →ₗ[K] L
  /-- Multiplicativity: `α([x, y, z]) = [α(x), α(y), α(z)]`. -/
  map_bracket : ∀ x y z : L,
    twist (alt3 bracket x y z) = alt3 bracket (twist x) (twist y) (twist z)
  /-- The Hom-Filippov-Jacobi identity. -/
  homFilippovJacobi : ∀ a b x y z : L,
    alt3 bracket (twist a) (twist b) (alt3 bracket x y z) =
      alt3 bracket (alt3 bracket a b x) (twist y) (twist z) +
      alt3 bracket (twist x) (alt3 bracket a b y) (twist z) +
      alt3 bracket (twist x) (twist y) (alt3 bracket a b z)

end ThreeHomLie

namespace ThreeHomLieAlgebra

variable {K : Type u} {L : Type v} [CommRing K] [AddCommGroup L] [Module K L]

/-- Evaluation of the 3-Hom-Lie bracket on three elements `x, y, z ∈ L`. -/
@[expose] def br (A : ThreeHomLieAlgebra K L) (x y z : L) : L := alt3 A.bracket x y z

lemma br_def (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br x y z = A.bracket ![x, y, z] := by rfl

@[simp]
lemma twist_br (A : ThreeHomLieAlgebra K L) (x y z : L) :
    A.twist (A.br x y z) = A.br (A.twist x) (A.twist y) (A.twist z) :=
  A.map_bracket x y z

lemma homFilippovJacobi_br (A : ThreeHomLieAlgebra K L) (a b x y z : L) :
    A.br (A.twist a) (A.twist b) (A.br x y z) =
      A.br (A.br a b x) (A.twist y) (A.twist z) +
      A.br (A.twist x) (A.br a b y) (A.twist z) +
      A.br (A.twist x) (A.twist y) (A.br a b z) :=
  A.homFilippovJacobi a b x y z

@[simp]
lemma br_add_left (A : ThreeHomLieAlgebra K L) (x₁ x₂ y z : L) :
    A.br (x₁ + x₂) y z = A.br x₁ y z + A.br x₂ y z := alt3_add_left A.bracket x₁ x₂ y z

@[simp]
lemma br_add_mid (A : ThreeHomLieAlgebra K L) (x y₁ y₂ z : L) :
    A.br x (y₁ + y₂) z = A.br x y₁ z + A.br x y₂ z := alt3_add_mid A.bracket x y₁ y₂ z

@[simp]
lemma br_add_right (A : ThreeHomLieAlgebra K L) (x y z₁ z₂ : L) :
    A.br x y (z₁ + z₂) = A.br x y z₁ + A.br x y z₂ := alt3_add_right A.bracket x y z₁ z₂

@[simp]
lemma br_smul_left (A : ThreeHomLieAlgebra K L) (c : K) (x y z : L) :
    A.br (c • x) y z = c • A.br x y z := alt3_smul_left A.bracket c x y z

@[simp]
lemma br_smul_mid (A : ThreeHomLieAlgebra K L) (c : K) (x y z : L) :
    A.br x (c • y) z = c • A.br x y z := alt3_smul_mid A.bracket c x y z

@[simp]
lemma br_smul_right (A : ThreeHomLieAlgebra K L) (c : K) (x y z : L) :
    A.br x y (c • z) = c • A.br x y z := alt3_smul_right A.bracket c x y z

@[simp]
lemma br_zero_left (A : ThreeHomLieAlgebra K L) (y z : L) : A.br 0 y z = 0 :=
  alt3_zero_left A.bracket y z

@[simp]
lemma br_zero_mid (A : ThreeHomLieAlgebra K L) (x z : L) : A.br x 0 z = 0 :=
  alt3_zero_mid A.bracket x z

@[simp]
lemma br_zero_right (A : ThreeHomLieAlgebra K L) (x y : L) : A.br x y 0 = 0 :=
  alt3_zero_right A.bracket x y

@[simp]
lemma br_neg_left (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br (-x) y z = -A.br x y z :=
  alt3_neg_left A.bracket x y z

@[simp]
lemma br_neg_mid (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br x (-y) z = -A.br x y z :=
  alt3_neg_mid A.bracket x y z

@[simp]
lemma br_neg_right (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br x y (-z) = -A.br x y z :=
  alt3_neg_right A.bracket x y z

@[simp]
lemma br_sub_left (A : ThreeHomLieAlgebra K L) (x₁ x₂ y z : L) :
    A.br (x₁ - x₂) y z = A.br x₁ y z - A.br x₂ y z := alt3_sub_left A.bracket x₁ x₂ y z

@[simp]
lemma br_sub_mid (A : ThreeHomLieAlgebra K L) (x y₁ y₂ z : L) :
    A.br x (y₁ - y₂) z = A.br x y₁ z - A.br x y₂ z := alt3_sub_mid A.bracket x y₁ y₂ z

@[simp]
lemma br_sub_right (A : ThreeHomLieAlgebra K L) (x y z₁ z₂ : L) :
    A.br x y (z₁ - z₂) = A.br x y z₁ - A.br x y z₂ := alt3_sub_right A.bracket x y z₁ z₂

lemma br_swap_12 (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br y x z = -A.br x y z :=
  alt3_swap_12 A.bracket x y z

lemma br_swap_23 (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br x z y = -A.br x y z :=
  alt3_swap_23 A.bracket x y z

lemma br_swap_13 (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br z y x = -A.br x y z :=
  alt3_swap_13 A.bracket x y z

lemma br_cycle_left (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br y z x = A.br x y z :=
  alt3_cycle_left A.bracket x y z

lemma br_cycle_right (A : ThreeHomLieAlgebra K L) (x y z : L) : A.br z x y = A.br x y z :=
  alt3_cycle_right A.bracket x y z

@[simp]
lemma br_self_12 (A : ThreeHomLieAlgebra K L) (x z : L) : A.br x x z = 0 :=
  A.bracket.map_eq_zero_of_eq ![x, x, z] (i := 0) (j := 1) rfl (by decide)

@[simp]
lemma br_self_23 (A : ThreeHomLieAlgebra K L) (x y : L) : A.br x y y = 0 :=
  A.bracket.map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide)

@[simp]
lemma br_self_13 (A : ThreeHomLieAlgebra K L) (x y : L) : A.br x y x = 0 :=
  A.bracket.map_eq_zero_of_eq ![x, y, x] (i := 0) (j := 2) rfl (by decide)

/-- A 3-Hom-Lie algebra is regular if its twisting map `α` is a linear automorphism (bijective). -/
def IsRegular (A : ThreeHomLieAlgebra K L) : Prop := Function.Bijective A.twist

lemma isRegular_iff (A : ThreeHomLieAlgebra K L) :
    A.IsRegular ↔ Function.Bijective A.twist := by rfl

/-- The linear automorphism `α : L ≃ₗ[K] L` of a regular 3-Hom-Lie algebra. -/
noncomputable def twistEquiv {A : ThreeHomLieAlgebra K L} (hA : A.IsRegular) : L ≃ₗ[K] L :=
  LinearEquiv.ofBijective A.twist hA

@[simp]
lemma twistEquiv_apply {A : ThreeHomLieAlgebra K L} (hA : A.IsRegular) (x : L) :
    A.twistEquiv hA x = A.twist x := by rfl

@[simp]
lemma twist_twistEquiv_symm {A : ThreeHomLieAlgebra K L} (hA : A.IsRegular) (x : L) :
    A.twist ((A.twistEquiv hA).symm x) = x :=
  (A.twistEquiv hA).apply_symm_apply x

@[simp]
lemma twistEquiv_symm_twist {A : ThreeHomLieAlgebra K L} (hA : A.IsRegular) (x : L) :
    (A.twistEquiv hA).symm (A.twist x) = x :=
  (A.twistEquiv hA).symm_apply_apply x

lemma twistEquiv_symm_br {A : ThreeHomLieAlgebra K L} (hA : A.IsRegular) (x y z : L) :
    (A.twistEquiv hA).symm (A.br x y z) =
      A.br ((A.twistEquiv hA).symm x) ((A.twistEquiv hA).symm y) ((A.twistEquiv hA).symm z) := by
  apply (A.twistEquiv hA).injective
  simp [twist_br]

end ThreeHomLieAlgebra

/-- A homomorphism between two 3-Hom-Lie algebras `(L, [·, ·, ·], α)` and `(L', [·, ·, ·]', α')`
is a `K`-linear map intertwining the twists and preserving the ternary brackets. -/
@[ext]
structure ThreeHomLieHom {K : Type u} {L : Type v} {L' : Type w}
    [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    (A : ThreeHomLieAlgebra K L) (B : ThreeHomLieAlgebra K L') where
  /-- The underlying `K`-linear map. -/
  toLinearMap : L →ₗ[K] L'
  /-- Compatibility with the twisting endomorphisms: `ψ ∘ α = α' ∘ ψ`. -/
  map_twist : ∀ x : L, toLinearMap (A.twist x) = B.twist (toLinearMap x)
  /-- Compatibility with the ternary brackets: `ψ([x, y, z]) = [ψ(x), ψ(y), ψ(z)]'`. -/
  map_bracket : ∀ x y z : L,
    toLinearMap (A.br x y z) = B.br (toLinearMap x) (toLinearMap y) (toLinearMap z)

namespace ThreeHomLieHom

variable {K : Type u} {L : Type v} {L' : Type w}
  [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']

instance {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'} :
    CoeFun (ThreeHomLieHom A B) (fun _ ↦ L → L') where
  coe f := f.toLinearMap

/-- The identity homomorphism of a 3-Hom-Lie algebra. -/
def id (A : ThreeHomLieAlgebra K L) : ThreeHomLieHom A A where
  toLinearMap := LinearMap.id
  map_twist _ := rfl
  map_bracket _ _ _ := rfl

@[simp]
lemma id_apply (A : ThreeHomLieAlgebra K L) (x : L) : ThreeHomLieHom.id A x = x := by rfl

/-- Composition of 3-Hom-Lie algebra homomorphisms. -/
def comp {L'' : Type*} [AddCommGroup L''] [Module K L'']
    {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'} {C : ThreeHomLieAlgebra K L''}
    (g : ThreeHomLieHom B C) (f : ThreeHomLieHom A B) : ThreeHomLieHom A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_twist x := by simp [f.map_twist, g.map_twist]
  map_bracket x y z := by simp [f.map_bracket, g.map_bracket]

@[simp]
lemma comp_apply {L'' : Type*} [AddCommGroup L''] [Module K L'']
    {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'} {C : ThreeHomLieAlgebra K L''}
    (g : ThreeHomLieHom B C) (f : ThreeHomLieHom A B) (x : L) :
    (g.comp f) x = g (f x) := by rfl

/-- A 3-Hom-Lie algebra homomorphism is an isomorphism if its underlying linear map is bijective. -/
def IsIso {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'}
    (f : ThreeHomLieHom A B) : Prop :=
  Function.Bijective f.toLinearMap

end ThreeHomLieHom

/-- An isomorphism between two 3-Hom-Lie algebras. -/
@[ext]
structure ThreeHomLieEquiv {K : Type u} {L : Type v} {L' : Type w}
    [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    (A : ThreeHomLieAlgebra K L) (B : ThreeHomLieAlgebra K L') where
  /-- The underlying `K`-linear equivalence. -/
  toLinearEquiv : L ≃ₗ[K] L'
  /-- Compatibility with the twisting endomorphisms. -/
  map_twist : ∀ x : L, toLinearEquiv (A.twist x) = B.twist (toLinearEquiv x)
  /-- Compatibility with the ternary brackets. -/
  map_bracket : ∀ x y z : L,
    toLinearEquiv (A.br x y z) = B.br (toLinearEquiv x) (toLinearEquiv y) (toLinearEquiv z)

namespace ThreeHomLieEquiv

variable {K : Type u} {L : Type v} {L' : Type w}
  [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']

/-- Underlying homomorphism of a 3-Hom-Lie algebra isomorphism. -/
def toHom {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'}
    (e : ThreeHomLieEquiv A B) : ThreeHomLieHom A B where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_twist := e.map_twist
  map_bracket := e.map_bracket

/-- Inverse of a 3-Hom-Lie algebra isomorphism. -/
def symm {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'}
    (e : ThreeHomLieEquiv A B) : ThreeHomLieEquiv B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_twist y := by
    apply e.toLinearEquiv.injective
    simp [e.map_twist]
  map_bracket x y z := by
    apply e.toLinearEquiv.injective
    simp [e.map_bracket]

/-- Upgrade a bijective 3-Hom-Lie algebra homomorphism to an isomorphism. -/
noncomputable def ofBijective {A : ThreeHomLieAlgebra K L} {B : ThreeHomLieAlgebra K L'}
    (f : ThreeHomLieHom A B) (hf : f.IsIso) : ThreeHomLieEquiv A B where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist := f.map_twist
  map_bracket := f.map_bracket

end ThreeHomLieEquiv

/-! ### Hom-Leibniz algebras and fundamental objects `⋀² L` -/

/-- A (multiplicative left) Hom-Leibniz algebra over a commutative ring `K` consists of a
`K`-module `L`, a bilinear bracket `[·, ·] : L →ₗ[K] L →ₗ[K] L`, and a `K`-linear twist
`α : L →ₗ[K] L` satisfying `α([x, y]) = [α(x), α(y)]` and the Hom-Leibniz identity
`[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, z]]`. -/
@[ext]
structure HomLeibnizAlgebra (K : Type u) (L : Type v)
    [CommRing K] [AddCommGroup L] [Module K L] where
  /-- The bilinear bracket `[·, ·]`. -/
  bracket : L →ₗ[K] L →ₗ[K] L
  /-- The multiplicative linear twisting map `α`. -/
  twist : L →ₗ[K] L
  /-- Multiplicativity: `α([x, y]) = [α(x), α(y)]`. -/
  map_bracket : ∀ x y : L, twist (bracket x y) = bracket (twist x) (twist y)
  /-- The Hom-Leibniz identity: `[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, z]]`. -/
  homLeibniz : ∀ x y z : L,
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) + bracket (twist y) (bracket x z)

namespace ThreeHomLieAlgebra

variable {K : Type u} {L : Type v} [CommRing K] [AddCommGroup L] [Module K L]

/-- The wedge of two elements `x, y ∈ L` in the exterior square `⋀[K]^2 L`. -/
@[expose] def wedge2 (x y : L) : ⋀[K]^2 L := exteriorPower.ιMulti K 2 ![x, y]

lemma wedge2_def (x y : L) : wedge2 (K := K) x y = exteriorPower.ιMulti K 2 ![x, y] := by rfl

@[simp]
lemma wedge2_add_left (x₁ x₂ y : L) :
    wedge2 (K := K) (x₁ + x₂) y = wedge2 (K := K) x₁ y + wedge2 (K := K) x₂ y :=
  alt2_add_left (exteriorPower.ιMulti K 2) x₁ x₂ y

@[simp]
lemma wedge2_add_right (x y₁ y₂ : L) :
    wedge2 (K := K) x (y₁ + y₂) = wedge2 (K := K) x y₁ + wedge2 (K := K) x y₂ :=
  alt2_add_right (exteriorPower.ιMulti K 2) x y₁ y₂

@[simp]
lemma wedge2_smul_left (c : K) (x y : L) :
    wedge2 (K := K) (c • x) y = c • wedge2 (K := K) x y :=
  alt2_smul_left (exteriorPower.ιMulti K 2) c x y

@[simp]
lemma wedge2_smul_right (c : K) (x y : L) :
    wedge2 (K := K) x (c • y) = c • wedge2 (K := K) x y :=
  alt2_smul_right (exteriorPower.ιMulti K 2) c x y

@[simp]
lemma wedge2_zero_left (y : L) : wedge2 (K := K) 0 y = 0 :=
  alt2_zero_left (exteriorPower.ιMulti K 2) y

@[simp]
lemma wedge2_zero_right (x : L) : wedge2 (K := K) x 0 = 0 :=
  alt2_zero_right (exteriorPower.ιMulti K 2) x

@[simp]
lemma wedge2_self (x : L) : wedge2 (K := K) x x = 0 :=
  alt2_self (exteriorPower.ιMulti K 2) x

lemma wedge2_swap (x y : L) : wedge2 (K := K) y x = -wedge2 (K := K) x y :=
  alt2_swap (exteriorPower.ιMulti K 2) x y

/-- Induction principle on `⋀[K]^2 L` from pure wedges `x ∧ y`. -/
lemma wedge2_induction {P : ⋀[K]^2 L → Prop} (hzero : P 0)
    (hwedge : ∀ x y : L, P (wedge2 (K := K) x y))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : K) a, P a → P (c • a)) (X : ⋀[K]^2 L) : P X := by
  have hmem : X ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K 2 (M := L))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  refine Submodule.span_induction
    (p := fun x _ ↦ P x)
    (mem := ?_)
    (zero := hzero)
    (add := fun a b _ _ ha hb ↦ hadd a b ha hb)
    (smul := fun c a _ ha ↦ hsmul c a ha)
    hmem
  rintro _ ⟨v, rfl⟩
  have hv : exteriorPower.ιMulti K 2 v = wedge2 (K := K) (v 0) (v 1) := by
    rw [wedge2_def]; congr 1; ext i; fin_cases i <;> rfl
  rw [hv]
  exact hwedge (v 0) (v 1)

/-- The induced twisting endomorphism `α̃ : ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L` sending `x ∧ y` to
`α(x) ∧ α(y)`. -/
noncomputable def fundamentalTwist (A : ThreeHomLieAlgebra K L) :
    ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L :=
  exteriorPower.map 2 A.twist

@[simp]
lemma fundamentalTwist_wedge2 (A : ThreeHomLieAlgebra K L) (x y : L) :
    A.fundamentalTwist (wedge2 (K := K) x y) = wedge2 (K := K) (A.twist x) (A.twist y) := by
  simp only [fundamentalTwist, wedge2, exteriorPower.map_apply_ιMulti]
  congr 1
  ext i; fin_cases i <;> rfl

/-- For fixed `x₁, x₂ ∈ L`, the alternating bilinear map `(y₁, y₂) ↦ [x₁, x₂, y₁] ∧ α(y₂) +
α(y₁) ∧ [x₁, x₂, y₂]` on `L` with values in `⋀[K]^2 L`. -/
def fundamentalBracketAltInner (A : ThreeHomLieAlgebra K L) (x₁ x₂ : L) :
    L [⋀^Fin 2]→ₗ[K] ⋀[K]^2 L :=
  mkAlt2
    { toFun := fun y₁ ↦
        { toFun := fun y₂ ↦
            wedge2 (K := K) (A.br x₁ x₂ y₁) (A.twist y₂) +
              wedge2 (K := K) (A.twist y₁) (A.br x₁ x₂ y₂)
          map_add' := fun a b ↦ by
            simp only [map_add, br_add_right, wedge2_add_right]
            abel
          map_smul' := fun c a ↦ by
            simp only [map_smul, br_smul_right, wedge2_smul_right, RingHom.id_apply, smul_add] }
      map_add' := fun a b ↦ by
        ext y₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, br_add_right,
          wedge2_add_left]
        abel_nf
      map_smul' := fun c a ↦ by
        ext y₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, br_smul_right, wedge2_smul_left, smul_add] }
    (fun y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [wedge2_swap (A.twist y) (A.br x₁ x₂ y), neg_add_cancel])

/-- The linear endomorphism on `⋀[K]^2 L` induced by `(x₁, x₂)` via `fundamentalBracketAltInner`. -/
noncomputable def fundamentalBracketEnd (A : ThreeHomLieAlgebra K L) (x₁ x₂ : L) :
    ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L :=
  exteriorPower.alternatingMapLinearEquiv (A.fundamentalBracketAltInner x₁ x₂)

@[simp]
lemma fundamentalBracketEnd_wedge2 (A : ThreeHomLieAlgebra K L) (x₁ x₂ y₁ y₂ : L) :
    A.fundamentalBracketEnd x₁ x₂ (wedge2 (K := K) y₁ y₂) =
      wedge2 (K := K) (A.br x₁ x₂ y₁) (A.twist y₂) +
        wedge2 (K := K) (A.twist y₁) (A.br x₁ x₂ y₂) := by
  simp only [fundamentalBracketEnd, wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    fundamentalBracketAltInner, mkAlt2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, LinearMap.coe_mk, AddHom.coe_mk]

/-- The fundamental object bracket `[·, ·]' : ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L` on a
3-Hom-Lie algebra, characterized on pure wedges by
`[x₁ ∧ x₂, y₁ ∧ y₂]' = [x₁, x₂, y₁] ∧ α(y₂) + α(y₁) ∧ [x₁, x₂, y₂]`. -/
noncomputable def fundamentalBracket (A : ThreeHomLieAlgebra K L) :
    ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L →ₗ[K] ⋀[K]^2 L :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2
      ({ toFun := fun x₁ ↦
          { toFun := fun x₂ ↦ A.fundamentalBracketEnd x₁ x₂
            map_add' := fun a b ↦ by
              apply LinearMap.ext
              intro Y
              refine wedge2_induction (K := K) (L := L)
                (P := fun Y ↦ A.fundamentalBracketEnd x₁ (a + b) Y =
                  (A.fundamentalBracketEnd x₁ a + A.fundamentalBracketEnd x₁ b) Y)
                ?_ ?_ ?_ ?_ Y
              · simp
              · intro y₁ y₂
                simp only [LinearMap.add_apply, fundamentalBracketEnd_wedge2, br_add_mid,
                  wedge2_add_left, wedge2_add_right]
                abel
              · intro u v hu hv
                simp only [map_add, LinearMap.add_apply] at hu hv ⊢
                rw [hu, hv]
              · intro c u hu
                simp only [map_smul, LinearMap.add_apply] at hu ⊢
                rw [hu, smul_add]
            map_smul' := fun c a ↦ by
              apply LinearMap.ext
              intro Y
              refine wedge2_induction (K := K) (L := L)
                (P := fun Y ↦ A.fundamentalBracketEnd x₁ (c • a) Y =
                  ((RingHom.id K) c • A.fundamentalBracketEnd x₁ a) Y)
                ?_ ?_ ?_ ?_ Y
              · simp
              · intro y₁ y₂
                simp only [LinearMap.smul_apply, RingHom.id_apply, fundamentalBracketEnd_wedge2,
                  br_smul_mid, wedge2_smul_left, wedge2_smul_right, smul_add]
              · intro u v hu hv
                simp only [map_add, LinearMap.smul_apply] at hu hv ⊢
                rw [hu, hv]
              · intro d u hu
                simp only [map_smul, LinearMap.smul_apply] at hu ⊢
                rw [hu, smul_comm] }
         map_add' := fun a b ↦ by
          apply LinearMap.ext
          intro x₂
          apply LinearMap.ext
          intro Y
          refine wedge2_induction (K := K) (L := L)
            (P := fun Y ↦ A.fundamentalBracketEnd (a + b) x₂ Y =
              A.fundamentalBracketEnd a x₂ Y + A.fundamentalBracketEnd b x₂ Y)
            ?_ ?_ ?_ ?_ Y
          · simp
          · intro y₁ y₂
            simp only [fundamentalBracketEnd_wedge2, br_add_left, wedge2_add_left, wedge2_add_right]
            abel
          · intro u v hu hv
            simp only [map_add]
            rw [hu, hv]; abel
          · intro c u hu
            simp only [map_smul]
            rw [hu, smul_add]
         map_smul' := fun c a ↦ by
          apply LinearMap.ext
          intro x₂
          apply LinearMap.ext
          intro Y
          refine wedge2_induction (K := K) (L := L)
            (P := fun Y ↦ A.fundamentalBracketEnd (c • a) x₂ Y = c • A.fundamentalBracketEnd a x₂ Y)
            ?_ ?_ ?_ ?_ Y
          · simp
          · intro y₁ y₂
            simp only [fundamentalBracketEnd_wedge2, br_smul_left, wedge2_smul_left,
              wedge2_smul_right, smul_add]
          · intro u v hu hv
            simp only [map_add]
            rw [hu, hv, smul_add]
          · intro d u hu
            simp only [map_smul]
            rw [hu, smul_comm] } : L →ₗ[K] L →ₗ[K] (⋀[K]^2 L →ₗ[K] ⋀[K]^2 L))
      (fun x ↦ by
        apply LinearMap.ext
        intro Y
        refine wedge2_induction (K := K) (L := L)
          (P := fun Y ↦ A.fundamentalBracketEnd x x Y = 0)
          (by simp) ?_ (fun u v hu hv ↦ by simp [hu, hv])
          (fun c u hu ↦ by simp [hu]) Y
        intro y₁ y₂
        simp [fundamentalBracketEnd_wedge2])

@[simp]
lemma fundamentalBracket_wedge2 (A : ThreeHomLieAlgebra K L) (x₁ x₂ y₁ y₂ : L) :
    A.fundamentalBracket (wedge2 (K := K) x₁ x₂) (wedge2 (K := K) y₁ y₂) =
      wedge2 (K := K) (A.br x₁ x₂ y₁) (A.twist y₂) +
        wedge2 (K := K) (A.twist y₁) (A.br x₁ x₂ y₂) := by
  simp only [fundamentalBracket, wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    mkAlt2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact A.fundamentalBracketEnd_wedge2 x₁ x₂ y₁ y₂

lemma fundamentalTwist_fundamentalBracket (A : ThreeHomLieAlgebra K L)
    (X Y : ⋀[K]^2 L) :
    A.fundamentalTwist (A.fundamentalBracket X Y) =
      A.fundamentalBracket (A.fundamentalTwist X) (A.fundamentalTwist Y) := by
  refine wedge2_induction (K := K) (L := L)
    (P := fun X ↦ A.fundamentalTwist (A.fundamentalBracket X Y) =
      A.fundamentalBracket (A.fundamentalTwist X) (A.fundamentalTwist Y))
    (by simp) ?_
    (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
    (fun c a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha]) X
  intro x₁ x₂
  refine wedge2_induction (K := K) (L := L)
    (P := fun Y ↦ A.fundamentalTwist (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) Y) =
      A.fundamentalBracket (A.fundamentalTwist (wedge2 (K := K) x₁ x₂)) (A.fundamentalTwist Y))
    (by simp) ?_
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
    (fun c a ha ↦ by simp only [map_smul, ha]) Y
  intro y₁ y₂
  simp only [fundamentalBracket_wedge2, map_add, fundamentalTwist_wedge2, twist_br]

private lemma fundamental_homLeibniz_on_wedges (A : ThreeHomLieAlgebra K L)
    (x₁ x₂ y₁ y₂ z₁ z₂ : L) :
    A.fundamentalBracket (A.fundamentalTwist (wedge2 (K := K) x₁ x₂))
        (A.fundamentalBracket (wedge2 (K := K) y₁ y₂) (wedge2 (K := K) z₁ z₂)) =
      A.fundamentalBracket (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) (wedge2 (K := K) y₁ y₂))
        (A.fundamentalTwist (wedge2 (K := K) z₁ z₂)) +
      A.fundamentalBracket (A.fundamentalTwist (wedge2 (K := K) y₁ y₂))
        (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) (wedge2 (K := K) z₁ z₂)) := by
  simp only [fundamentalTwist_wedge2, fundamentalBracket_wedge2, map_add, LinearMap.add_apply,
    twist_br]
  rw [A.homFilippovJacobi_br x₁ x₂ y₁ y₂ z₁, A.homFilippovJacobi_br x₁ x₂ y₁ y₂ z₂]
  simp only [wedge2_add_left, wedge2_add_right]
  abel

/-- The canonical Hom-Leibniz algebra `(⋀[K]^2 L, [·, ·]', α̃)` of fundamental objects of a
3-Hom-Lie algebra `(L, [·, ·, ·], α)`. -/
noncomputable def fundamentalHomLeibniz (A : ThreeHomLieAlgebra K L) :
    HomLeibnizAlgebra K (⋀[K]^2 L) where
  bracket := A.fundamentalBracket
  twist := A.fundamentalTwist
  map_bracket := A.fundamentalTwist_fundamentalBracket
  homLeibniz := by
    intro X Y Z
    refine wedge2_induction (K := K) (L := L)
      (P := fun X ↦ A.fundamentalBracket (A.fundamentalTwist X) (A.fundamentalBracket Y Z) =
        A.fundamentalBracket (A.fundamentalBracket X Y) (A.fundamentalTwist Z) +
        A.fundamentalBracket (A.fundamentalTwist Y) (A.fundamentalBracket X Z))
      (by simp) ?_
      (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]; abel)
      (fun c a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha, smul_add]) X
    intro x₁ x₂
    refine wedge2_induction (K := K) (L := L)
      (P := fun Y ↦
        A.fundamentalBracket (A.fundamentalTwist (wedge2 (K := K) x₁ x₂))
          (A.fundamentalBracket Y Z) =
        A.fundamentalBracket (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) Y)
          (A.fundamentalTwist Z) +
        A.fundamentalBracket (A.fundamentalTwist Y)
          (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) Z))
      (by simp) ?_
      (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]; abel)
      (fun c a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha, smul_add]) Y
    intro y₁ y₂
    refine wedge2_induction (K := K) (L := L)
      (P := fun Z ↦
        A.fundamentalBracket (A.fundamentalTwist (wedge2 (K := K) x₁ x₂))
          (A.fundamentalBracket (wedge2 (K := K) y₁ y₂) Z) =
        A.fundamentalBracket
          (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) (wedge2 (K := K) y₁ y₂))
          (A.fundamentalTwist Z) +
        A.fundamentalBracket (A.fundamentalTwist (wedge2 (K := K) y₁ y₂))
          (A.fundamentalBracket (wedge2 (K := K) x₁ x₂) Z))
      (by simp) ?_
      (fun a b ha hb ↦ by simp only [map_add, ha, hb]; abel)
      (fun c a ha ↦ by simp only [map_smul, ha, smul_add]) Z
    intro z₁ z₂
    exact A.fundamental_homLeibniz_on_wedges x₁ x₂ y₁ y₂ z₁ z₂

end ThreeHomLieAlgebra

/-! ### Representations of 3-Hom-Lie algebras and the adjoint representation -/

/-- A representation of a 3-Hom-Lie algebra `(L, [·, ·, ·], α)` on a `K`-module `V` with respect
to `β : V →ₗ[K] V` is an alternating bilinear map `ρ : L [⋀^Fin 2]→ₗ[K] (V →ₗ[K] V)` (equivalently
a linear map `⋀[K]^2 L →ₗ[K] End_K(V)`) satisfying twist equivariance, the commutator identity,
and the cyclic action identity. -/
@[ext]
structure ThreeHomLieRep {K : Type u} {L : Type v} [CommRing K] [AddCommGroup L] [Module K L]
    (A : ThreeHomLieAlgebra K L) (V : Type w) [AddCommGroup V] [Module K V] where
  /-- The skew-symmetric action `ρ : L [⋀^Fin 2]→ₗ[K] End_K(V)`. -/
  rho : L [⋀^Fin 2]→ₗ[K] (V →ₗ[K] V)
  /-- The twisting endomorphism `β : V →ₗ[K] V`. -/
  twist : V →ₗ[K] V
  /-- Multiplicativity: `ρ(α(x), α(y)) ∘ β = β ∘ ρ(x, y)`. -/
  rho_twist : ∀ x y : L,
    (alt2 rho (A.twist x) (A.twist y)).comp twist = twist.comp (alt2 rho x y)
  /-- Commutator identity:
  `ρ(α(x), α(y)) ∘ ρ(a, b) - ρ(α(a), α(b)) ∘ ρ(x, y) = (ρ([x,y,a], α(b)) - ρ([x,y,b], α(a))) ∘ β`.
  -/
  rho_comm : ∀ x y a b : L,
    (alt2 rho (A.twist x) (A.twist y)).comp (alt2 rho a b) -
      (alt2 rho (A.twist a) (A.twist b)).comp (alt2 rho x y) =
    (alt2 rho (A.br x y a) (A.twist b) - alt2 rho (A.br x y b) (A.twist a)).comp twist
  /-- Cyclic action identity:
  `ρ([x,y,a], α(b)) ∘ β - ρ(α(y), α(a)) ∘ ρ(x, b) =`
  `ρ(α(a), α(x)) ∘ ρ(y, b) + ρ(α(x), α(y)) ∘ ρ(a, b)`. -/
  rho_jacobi : ∀ x y a b : L,
    (alt2 rho (A.br x y a) (A.twist b)).comp twist -
      (alt2 rho (A.twist y) (A.twist a)).comp (alt2 rho x b) =
    (alt2 rho (A.twist a) (A.twist x)).comp (alt2 rho y b) +
      (alt2 rho (A.twist x) (A.twist y)).comp (alt2 rho a b)

namespace ThreeHomLieRep

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLieAlgebra K L}

/-- Pointwise evaluation of a 3-Hom-Lie representation `ρ(x, y)(v)`. -/
@[expose] def act (R : ThreeHomLieRep A V) (x y : L) : V →ₗ[K] V := alt2 R.rho x y

lemma act_def (R : ThreeHomLieRep A V) (x y : L) : R.act x y = R.rho ![x, y] := by rfl

/-- The equivalent linear map `⋀[K]^2 L →ₗ[K] End_K(V)` from the exterior square. -/
noncomputable def rhoExterior (R : ThreeHomLieRep A V) : ⋀[K]^2 L →ₗ[K] (V →ₗ[K] V) :=
  exteriorPower.alternatingMapLinearEquiv R.rho

@[simp]
lemma rhoExterior_wedge2 (R : ThreeHomLieRep A V) (x y : L) :
    R.rhoExterior (ThreeHomLieAlgebra.wedge2 (K := K) x y) = R.act x y :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti R.rho ![x, y]

@[simp]
lemma act_add_left (R : ThreeHomLieRep A V) (x₁ x₂ y : L) :
    R.act (x₁ + x₂) y = R.act x₁ y + R.act x₂ y := alt2_add_left R.rho x₁ x₂ y

@[simp]
lemma act_add_right (R : ThreeHomLieRep A V) (x y₁ y₂ : L) :
    R.act x (y₁ + y₂) = R.act x y₁ + R.act x y₂ := alt2_add_right R.rho x y₁ y₂

@[simp]
lemma act_smul_left (R : ThreeHomLieRep A V) (c : K) (x y : L) :
    R.act (c • x) y = c • R.act x y := alt2_smul_left R.rho c x y

@[simp]
lemma act_smul_right (R : ThreeHomLieRep A V) (c : K) (x y : L) :
    R.act x (c • y) = c • R.act x y := alt2_smul_right R.rho c x y

@[simp]
lemma act_zero_left (R : ThreeHomLieRep A V) (y : L) : R.act 0 y = 0 := alt2_zero_left R.rho y

@[simp]
lemma act_zero_right (R : ThreeHomLieRep A V) (x : L) : R.act x 0 = 0 := alt2_zero_right R.rho x

@[simp]
lemma act_neg_left (R : ThreeHomLieRep A V) (x y : L) : R.act (-x) y = -R.act x y :=
  alt2_neg_left R.rho x y

@[simp]
lemma act_neg_right (R : ThreeHomLieRep A V) (x y : L) : R.act x (-y) = -R.act x y :=
  alt2_neg_right R.rho x y

@[simp]
lemma act_sub_left (R : ThreeHomLieRep A V) (x₁ x₂ y : L) :
    R.act (x₁ - x₂) y = R.act x₁ y - R.act x₂ y := alt2_sub_left R.rho x₁ x₂ y

@[simp]
lemma act_sub_right (R : ThreeHomLieRep A V) (x y₁ y₂ : L) :
    R.act x (y₁ - y₂) = R.act x y₁ - R.act x y₂ := alt2_sub_right R.rho x y₁ y₂

@[simp]
lemma act_self (R : ThreeHomLieRep A V) (x : L) : R.act x x = 0 := alt2_self R.rho x

lemma act_swap (R : ThreeHomLieRep A V) (x y : L) : R.act y x = -R.act x y :=
  alt2_swap R.rho x y

lemma act_twist_apply (R : ThreeHomLieRep A V) (x y : L) (v : V) :
    R.act (A.twist x) (A.twist y) (R.twist v) = R.twist (R.act x y v) :=
  LinearMap.congr_fun (R.rho_twist x y) v

lemma act_comm_apply (R : ThreeHomLieRep A V) (x y a b : L) (v : V) :
    R.act (A.twist x) (A.twist y) (R.act a b v) - R.act (A.twist a) (A.twist b) (R.act x y v) =
      R.act (A.br x y a) (A.twist b) (R.twist v) - R.act (A.br x y b) (A.twist a) (R.twist v) :=
  LinearMap.congr_fun (R.rho_comm x y a b) v

lemma act_jacobi_apply (R : ThreeHomLieRep A V) (x y a b : L) (v : V) :
    R.act (A.br x y a) (A.twist b) (R.twist v) - R.act (A.twist y) (A.twist a) (R.act x b v) =
      R.act (A.twist a) (A.twist x) (R.act y b v) + R.act (A.twist x) (A.twist y) (R.act a b v) :=
  LinearMap.congr_fun (R.rho_jacobi x y a b) v

/-- A representation `(V; ρ, β)` is regular if `β : V →ₗ[K] V` is a linear automorphism. -/
def IsRegular (R : ThreeHomLieRep A V) : Prop := Function.Bijective R.twist

lemma isRegular_iff (R : ThreeHomLieRep A V) :
    R.IsRegular ↔ Function.Bijective R.twist := by rfl

/-- The linear automorphism `β : V ≃ₗ[K] V` of a regular representation. -/
noncomputable def twistEquiv {R : ThreeHomLieRep A V} (hR : R.IsRegular) : V ≃ₗ[K] V :=
  LinearEquiv.ofBijective R.twist hR

@[simp]
lemma twistEquiv_apply {R : ThreeHomLieRep A V} (hR : R.IsRegular) (v : V) :
    R.twistEquiv hR v = R.twist v := by rfl

@[simp]
lemma twist_twistEquiv_symm {R : ThreeHomLieRep A V} (hR : R.IsRegular) (v : V) :
    R.twist ((R.twistEquiv hR).symm v) = v :=
  (R.twistEquiv hR).apply_symm_apply v

@[simp]
lemma twistEquiv_symm_twist {R : ThreeHomLieRep A V} (hR : R.IsRegular) (v : V) :
    (R.twistEquiv hR).symm (R.twist v) = v :=
  (R.twistEquiv hR).symm_apply_apply v

lemma twistEquiv_symm_act {R : ThreeHomLieRep A V} (hA : A.IsRegular) (hR : R.IsRegular)
    (x y : L) (v : V) :
    (R.twistEquiv hR).symm (R.act x y v) =
      R.act ((A.twistEquiv hA).symm x) ((A.twistEquiv hA).symm y) ((R.twistEquiv hR).symm v) := by
  apply (R.twistEquiv hR).injective
  simp only [twistEquiv_apply, twist_twistEquiv_symm]
  have h := R.act_twist_apply ((A.twistEquiv hA).symm x) ((A.twistEquiv hA).symm y)
    ((R.twistEquiv hR).symm v)
  simp only [ThreeHomLieAlgebra.twist_twistEquiv_symm, twist_twistEquiv_symm] at h
  exact h

end ThreeHomLieRep

namespace ThreeHomLieAlgebra

variable {K : Type u} {L : Type v} [CommRing K] [AddCommGroup L] [Module K L]

/-- The adjoint action map `ad(x, y)(z) = [x, y, z]` as a binary alternating map into `End_K(L)`. -/
@[expose] def adMap (A : ThreeHomLieAlgebra K L) : L [⋀^Fin 2]→ₗ[K] (L →ₗ[K] L) :=
  mkAlt2
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ A.br x y z
              map_add' := fun a b ↦ A.br_add_right x y a b
              map_smul' := fun c a ↦ A.br_smul_right c x y a }
          map_add' := fun a b ↦ by ext z; exact A.br_add_mid x a b z
          map_smul' := fun c a ↦ by ext z; exact A.br_smul_mid c x a z }
      map_add' := fun a b ↦ by ext y z; exact A.br_add_left a b y z
      map_smul' := fun c a ↦ by ext y z; exact A.br_smul_left c a y z }
    (fun x ↦ by ext z; exact A.br_self_12 x z)

@[simp]
lemma alt2_adMap (A : ThreeHomLieAlgebra K L) (x y z : L) :
    alt2 A.adMap x y z = A.br x y z := by rfl

/-- Every 3-Hom-Lie algebra `(L, [·, ·, ·], α)` carries its adjoint representation `(L; ad, α)`. -/
@[expose] def adjointRep (A : ThreeHomLieAlgebra K L) : ThreeHomLieRep A L where
  rho := A.adMap
  twist := A.twist
  rho_twist := fun x y ↦ by
    ext z
    simp only [LinearMap.comp_apply, alt2_adMap, twist_br]
  rho_comm := fun x y a b ↦ by
    ext z
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, alt2_adMap]
    have h := A.homFilippovJacobi_br x y a b z
    have hswap : A.br (A.twist a) (A.br x y b) (A.twist z) =
        -A.br (A.br x y b) (A.twist a) (A.twist z) :=
      A.br_swap_12 (A.br x y b) (A.twist a) (A.twist z)
    rw [h, hswap]
    abel
  rho_jacobi := fun x y a b ↦ by
    ext z
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, alt2_adMap]
    have h1 : A.br (A.br x y a) (A.twist b) (A.twist z) =
        A.br (A.twist b) (A.twist z) (A.br x y a) :=
      (A.br_cycle_left (A.br x y a) (A.twist b) (A.twist z)).symm
    have h2 := A.homFilippovJacobi_br b z x y a
    have hc1 : A.br (A.br b z x) (A.twist y) (A.twist a) =
        A.br (A.twist y) (A.twist a) (A.br x b z) := by
      rw [← A.br_cycle_left (A.br b z x) (A.twist y) (A.twist a), A.br_cycle_right b z x]
    have hc2 : A.br (A.twist x) (A.br b z y) (A.twist a) =
        A.br (A.twist a) (A.twist x) (A.br y b z) := by
      rw [← A.br_cycle_right (A.twist x) (A.br b z y) (A.twist a), A.br_cycle_right b z y]
    have hc3 : A.br (A.twist x) (A.twist y) (A.br b z a) =
        A.br (A.twist x) (A.twist y) (A.br a b z) := by
      rw [A.br_cycle_right b z a]
    rw [h1, h2, hc1, hc2, hc3]
    abel

@[simp]
lemma adjointRep_act (A : ThreeHomLieAlgebra K L) (x y z : L) :
    A.adjointRep.act x y z = A.br x y z := by rfl

@[simp]
lemma adjointRep_twist (A : ThreeHomLieAlgebra K L) :
    A.adjointRep.twist = A.twist := by rfl

lemma adjointRep_isRegular_iff (A : ThreeHomLieAlgebra K L) :
    A.adjointRep.IsRegular ↔ A.IsRegular := by rfl

end ThreeHomLieAlgebra

/-! ### 3-Hom-Leibniz algebras, homomorphisms, and subalgebras -/

section ThreeHomLeibniz

variable (K : Type u) (L : Type v) [CommRing K] [AddCommGroup L] [Module K L]

/-- A 3-Hom-Leibniz algebra over a commutative ring `K` consists of a `K`-module `L`, a trilinear
bracket `[·, ·, ·] : L →ₗ[K] L →ₗ[K] L →ₗ[K] L`, and a `K`-linear twisting map `α : L →ₗ[K] L`
preserving the bracket and satisfying the ternary Hom-Leibniz identity. -/
@[ext]
structure ThreeHomLeibnizAlgebra where
  /-- The trilinear bracket `[·, ·, ·]`. -/
  bracket : L →ₗ[K] L →ₗ[K] L →ₗ[K] L
  /-- The multiplicative linear twisting map `α`. -/
  twist : L →ₗ[K] L
  /-- Multiplicativity: `α([x, y, z]) = [α(x), α(y), α(z)]`. -/
  map_bracket : ∀ x y z : L,
    twist (bracket x y z) = bracket (twist x) (twist y) (twist z)
  /-- The ternary Hom-Leibniz identity. -/
  homLeibnizJacobi : ∀ a b x y z : L,
    bracket (twist a) (twist b) (bracket x y z) =
      bracket (bracket a b x) (twist y) (twist z) +
      bracket (twist x) (bracket a b y) (twist z) +
      bracket (twist x) (twist y) (bracket a b z)

end ThreeHomLeibniz

/-- Every 3-Hom-Lie algebra is canonically a 3-Hom-Leibniz algebra. -/
@[expose] def ThreeHomLieAlgebra.toThreeHomLeibnizAlgebra {K : Type u} {L : Type v}
    [CommRing K] [AddCommGroup L] [Module K L]
    (A : ThreeHomLieAlgebra K L) : ThreeHomLeibnizAlgebra K L where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ A.br x y z
              map_add' := fun a b ↦ A.br_add_right x y a b
              map_smul' := fun c a ↦ A.br_smul_right c x y a }
          map_add' := fun a b ↦ by ext z; exact A.br_add_mid x a b z
          map_smul' := fun c a ↦ by ext z; exact A.br_smul_mid c x a z }
      map_add' := fun a b ↦ by ext y z; exact A.br_add_left a b y z
      map_smul' := fun c a ↦ by ext y z; exact A.br_smul_left c a y z }
  twist := A.twist
  map_bracket := A.map_bracket
  homLeibnizJacobi := A.homFilippovJacobi

@[simp]
lemma ThreeHomLieAlgebra.toThreeHomLeibnizAlgebra_bracket {K : Type u} {L : Type v}
    [CommRing K] [AddCommGroup L] [Module K L]
    (A : ThreeHomLieAlgebra K L) (x y z : L) :
    A.toThreeHomLeibnizAlgebra.bracket x y z = A.br x y z := by rfl

@[simp]
lemma ThreeHomLieAlgebra.toThreeHomLeibnizAlgebra_twist {K : Type u} {L : Type v}
    [CommRing K] [AddCommGroup L] [Module K L]
    (A : ThreeHomLieAlgebra K L) :
    A.toThreeHomLeibnizAlgebra.twist = A.twist := by rfl

/-- A homomorphism between two 3-Hom-Leibniz algebras. -/
@[ext]
structure ThreeHomLeibnizHom {K : Type u} {L : Type v} {L' : Type w}
    [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    (A : ThreeHomLeibnizAlgebra K L) (B : ThreeHomLeibnizAlgebra K L') where
  /-- The underlying `K`-linear map. -/
  toLinearMap : L →ₗ[K] L'
  /-- Compatibility with the twisting maps. -/
  map_twist : ∀ x : L, toLinearMap (A.twist x) = B.twist (toLinearMap x)
  /-- Compatibility with the ternary brackets. -/
  map_bracket : ∀ x y z : L,
    toLinearMap (A.bracket x y z) = B.bracket (toLinearMap x) (toLinearMap y) (toLinearMap z)

instance {K : Type u} {L : Type v} {L' : Type w}
    [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    {A : ThreeHomLeibnizAlgebra K L} {B : ThreeHomLeibnizAlgebra K L'} :
    CoeFun (ThreeHomLeibnizHom A B) (fun _ ↦ L → L') where
  coe f := f.toLinearMap

/-- A 3-Hom-Leibniz subalgebra of `A` is a `K`-submodule closed under the twist and ternary
bracket. -/
@[ext]
structure ThreeHomLeibnizSubalgebra {K : Type u} {L : Type v}
    [CommRing K] [AddCommGroup L] [Module K L] (A : ThreeHomLeibnizAlgebra K L) where
  /-- The underlying `K`-submodule. -/
  toSubmodule : Submodule K L
  /-- Closure under the twisting endomorphism `α`. -/
  twist_mem : ∀ {x : L}, x ∈ toSubmodule → A.twist x ∈ toSubmodule
  /-- Closure under the ternary bracket. -/
  bracket_mem : ∀ {x y z : L},
    x ∈ toSubmodule → y ∈ toSubmodule → z ∈ toSubmodule → A.bracket x y z ∈ toSubmodule

/-- Predicate asserting that a `K`-submodule `S` is a 3-Hom-Leibniz subalgebra of `A`. -/
@[expose] def ThreeHomLeibnizAlgebra.IsSubalgebra {K : Type u} {L : Type v}
    [CommRing K] [AddCommGroup L] [Module K L]
    (A : ThreeHomLeibnizAlgebra K L) (S : Submodule K L) : Prop :=
  (∀ x ∈ S, A.twist x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, A.bracket x y z ∈ S)

/-- Induced 3-Hom-Leibniz algebra structure on a 3-Hom-Leibniz subalgebra. -/
def ThreeHomLeibnizSubalgebra.toThreeHomLeibnizAlgebra {K : Type u} {L : Type v}
    [CommRing K] [AddCommGroup L] [Module K L] {A : ThreeHomLeibnizAlgebra K L}
    (S : ThreeHomLeibnizSubalgebra A) : ThreeHomLeibnizAlgebra K S.toSubmodule where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ ⟨A.bracket x.1 y.1 z.1, S.bracket_mem x.2 y.2 z.2⟩
              map_add' := fun a b ↦ Subtype.ext (map_add (A.bracket x.1 y.1) a.1 b.1)
              map_smul' := fun c a ↦ Subtype.ext (map_smul (A.bracket x.1 y.1) c a.1) }
          map_add' := fun a b ↦ by
            ext z; exact LinearMap.congr_fun (map_add (A.bracket x.1) a.1 b.1) z.1
          map_smul' := fun c a ↦ by
            ext z; exact LinearMap.congr_fun (map_smul (A.bracket x.1) c a.1) z.1 }
      map_add' := fun a b ↦ by
        ext y z
        exact LinearMap.congr_fun (LinearMap.congr_fun (map_add A.bracket a.1 b.1) y.1) z.1
      map_smul' := fun c a ↦ by
        ext y z
        exact LinearMap.congr_fun (LinearMap.congr_fun (map_smul A.bracket c a.1) y.1) z.1 }
  twist :=
    { toFun := fun x ↦ ⟨A.twist x.1, S.twist_mem x.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add A.twist a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul A.twist c a.1) }
  map_bracket := fun x y z ↦ Subtype.ext (A.map_bracket x.1 y.1 z.1)
  homLeibnizJacobi := fun a b x y z ↦ Subtype.ext (A.homLeibnizJacobi a.1 b.1 x.1 y.1 z.1)

end Papers.arxiv_2307_00961

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Foundations for Classifying Weierstrass Elliptic Curves over Rings

This module defines the counting functions $N_r$, $N_g$, $C_r$, and $C_g$ for reduced and
generalized Weierstrass elliptic curves over commutative rings on canonical `Mathlib` and
`TauCeti` carriers (`WeierstrassCurve`, `WeierstrassCurve.IsShortNF`,
`WeierstrassCurve.IsElliptic`, `WeierstrassCurve.VariableChange`, and `WeierstrassCurve.autGroup`),
and establishes the uniform orbit-stabilizer and Chinese Remainder Theorem (CRT) decompositions.

## Main declarations

- `numReducedCurves`, `numGeneralizedCurves`: $N_r(R)$ and $N_g(R)$, counting elliptic curves in
  short normal form and arbitrary Weierstrass form over `R`.
- `numReducedClasses`, `numGeneralizedClasses`: $C_r(R)$ and $C_g(R)$, counting isomorphism
  classes under `WeierstrassCurve.VariableChange R`.
- `numIsomReducedCurves`, `numIsomGeneralizedCurves`: sizes of isomorphism orbits of a curve `W`.
- `variableChange_eq_scaleHom_of_isShortNF`, `numGeneralizedClasses_eq_numReducedClasses`: when `2`
  and `3` are units in `R`, every `VariableChange` between short equations is a pure scaling
  `scaleHom u`, and $C_g(R) = C_r(R)$.
- `numIsomGeneralizedCurves_eq`, `numIsomReducedCurves_eq`: orbit-size formulas
  $|R^\times| \cdot |R|^3 / |\mathrm{Aut}(E)|$ and $|R^\times| / |\mathrm{Aut}(E)|$.
- `numReducedCurves_zmod_prod`, `numReducedClasses_zmod_prod`,
  `numGeneralizedCurves_zmod_prod`, `numGeneralizedClasses_zmod_prod`: CRT multiplicativity over
  pairwise coprime moduli (and `Nat.primeFactors`).

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`):
  - Section 2 (, `130-185`): curve counts $N_r$, $N_g$, $C_r$, $C_g$.
  - Theorem  (`206-209`) & Theorem  (`741-752`):
    `numIsomReducedCurves_eq`.
  - Theorem  (`309-315`) & Theorem  (`1854-1862`):
    `numIsomGeneralizedCurves_eq`.
  - Theorem  (`1006-1072`): `numReducedCurves_zmod_prod`,
    `numReducedCurves_zmod_eq_prod_primeFactors`.
  - Theorem  (`1682-1763`): `numReducedClasses_zmod_prod`,
    `numReducedClasses_zmod_eq_prod_primeFactors`.
  - Theorem  (`1845-1851`): `numGeneralizedCurves_zmod_prod`,
    `numGeneralizedCurves_zmod_eq_prod_primeFactors`.
  - Open Problem  (`1864-1881`, Cases 5 & 6): `numGeneralizedClasses_zmod_prod`,
    `numGeneralizedClasses_zmod_eq_prod_primeFactors`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section Carriers

/-- Equivalence between `WeierstrassCurve R` and 5-tuples `(a₁, a₂, a₃, a₄, a₆)`. -/
def weierstrassEquivTuple (R : Type*) :
    WeierstrassCurve R ≃ R × R × R × R × R where
  toFun W := (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv W := by cases W; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

/-- Equivalence between `WeierstrassCurve.VariableChange R` and tuples `(u, r, s, t)`. -/
def variableChangeEquivTuple (R : Type*) [CommRing R] :
    VariableChange R ≃ Rˣ × R × R × R where
  toFun C := (C.u, C.r, C.s, C.t)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv C := by cases C; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

/-- Equivalence between short Weierstrass elliptic curves over `R` and pairs `(a, b)` with
`-16 * (4 * a^3 + 27 * b^2)` a unit. -/
def shortEllipticEquivPair (R : Type*) [CommRing R] :
    { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic } ≃
      { p : R × R // (shortCurve p.1 p.2).IsElliptic } where
  toFun W := ⟨(W.1.a₄, W.1.a₆), by
    have : W.1.IsShortNF := W.2.1
    have : W.1.IsElliptic := W.2.2
    rw [shortCurve_a₄_a₆ W.1]
    infer_instance⟩
  invFun p := ⟨shortCurve p.1.1 p.1.2, ⟨inferInstance, p.2⟩⟩
  left_inv W := by
    ext1
    have : W.1.IsShortNF := W.2.1
    exact shortCurve_a₄_a₆ W.1
  right_inv p := by
    ext1
    exact Prod.ext (shortCurve_a₄ _ _) (shortCurve_a₆ _ _)

lemma finite_weierstrassCurve {R : Type*} [Finite R] : Finite (WeierstrassCurve R) :=
  Finite.of_equiv _ (weierstrassEquivTuple R).symm

variable {R : Type*} [CommRing R]

lemma shortCurve_isElliptic_iff (a b : R) :
    (shortCurve a b).IsElliptic ↔ IsUnit (-16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]

lemma shortCurve_isElliptic_iff_isUnit_of_isUnit_two {a b : R} (h2 : IsUnit (2 : R)) :
    (shortCurve a b).IsElliptic ↔ IsUnit (4 * a ^ 3 + 27 * b ^ 2) := by
  rw [shortCurve_isElliptic_iff]
  have h16 : IsUnit (-16 : R) := by
    rw [show (-16 : R) = -(2 ^ 4) by norm_num]
    exact (h2.pow 4).neg
  exact ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => h16.mul h⟩

lemma finite_variableChange [Finite R] : Finite (VariableChange R) :=
  Finite.of_equiv _ (variableChangeEquivTuple R).symm

lemma card_variableChange :
    Nat.card (VariableChange R) = Nat.card Rˣ * Nat.card R ^ 3 := by
  rw [Nat.card_congr (variableChangeEquivTuple R), Nat.card_prod, Nat.card_prod, Nat.card_prod]
  ring

end Carriers

section CountingDefs

/-- Equivalence relation of Weierstrass isomorphism on elliptic curves over `R`. -/
def generalizedSetoid (R : Type*) [CommRing R] :
    Setoid { W : WeierstrassCurve R // W.IsElliptic } where
  r W₁ W₂ := ∃ C : VariableChange R, C • W₁.1 = W₂.1
  iseqv :=
    ⟨fun _ => ⟨1, one_smul _ _⟩,
     fun ⟨C, hC⟩ => ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩,
     fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩⟩

/-- Equivalence relation of Weierstrass isomorphism on reduced (short normal form) elliptic
curves over `R`. -/
def reducedSetoid (R : Type*) [CommRing R] :
    Setoid { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic } where
  r W₁ W₂ := ∃ C : VariableChange R, C • W₁.1 = W₂.1
  iseqv :=
    ⟨fun _ => ⟨1, one_smul _ _⟩,
     fun ⟨C, hC⟩ => ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩,
     fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩⟩

lemma generalizedSetoid_iff {R : Type*} [CommRing R]
    (W₁ W₂ : { W : WeierstrassCurve R // W.IsElliptic }) :
    (generalizedSetoid R).r W₁ W₂ ↔ ∃ C : VariableChange R, C • W₁.1 = W₂.1 := by
  rfl

lemma reducedSetoid_iff {R : Type*} [CommRing R]
    (W₁ W₂ : { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic }) :
    (reducedSetoid R).r W₁ W₂ ↔ ∃ C : VariableChange R, C • W₁.1 = W₂.1 := by
  rfl

/-- Number $N_R(R)$ of nonsingular reduced Weierstrass elliptic curves over `R`. -/
noncomputable def numReducedCurves (R : Type*) [CommRing R] : ℕ :=
  Nat.card { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic }

/-- Number $N_G(R)$ of nonsingular generalized Weierstrass elliptic curves over `R`. -/
noncomputable def numGeneralizedCurves (R : Type*) [CommRing R] : ℕ :=
  Nat.card { W : WeierstrassCurve R // W.IsElliptic }

/-- Number $C_R(R)$ of isomorphism classes of reduced Weierstrass elliptic curves over `R`. -/
noncomputable def numReducedClasses (R : Type*) [CommRing R] : ℕ :=
  Nat.card (Quotient (reducedSetoid R))

/-- Number $C_G(R)$ of isomorphism classes of generalized Weierstrass elliptic curves over `R`. -/
noncomputable def numGeneralizedClasses (R : Type*) [CommRing R] : ℕ :=
  Nat.card (Quotient (generalizedSetoid R))

/-- Number of reduced Weierstrass elliptic curves over `R` isomorphic to `W`. -/
noncomputable def numIsomReducedCurves {R : Type*} [CommRing R] (W : WeierstrassCurve R) : ℕ :=
  Nat.card { W' : WeierstrassCurve R //
    W'.IsShortNF ∧ W'.IsElliptic ∧ ∃ C : VariableChange R, C • W = W' }

/-- Number of generalized Weierstrass elliptic curves over `R` isomorphic to `W`. -/
noncomputable def numIsomGeneralizedCurves {R : Type*} [CommRing R] (W : WeierstrassCurve R) : ℕ :=
  Nat.card { W' : WeierstrassCurve R // W'.IsElliptic ∧ ∃ C : VariableChange R, C • W = W' }

lemma numReducedCurves_def (R : Type*) [CommRing R] :
    numReducedCurves R = Nat.card { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic } := by
  rfl

lemma numGeneralizedCurves_def (R : Type*) [CommRing R] :
    numGeneralizedCurves R = Nat.card { W : WeierstrassCurve R // W.IsElliptic } := by
  rfl

lemma numReducedClasses_def (R : Type*) [CommRing R] :
    numReducedClasses R = Nat.card (Quotient (reducedSetoid R)) := by
  rfl

lemma numGeneralizedClasses_def (R : Type*) [CommRing R] :
    numGeneralizedClasses R = Nat.card (Quotient (generalizedSetoid R)) := by
  rfl

lemma numIsomReducedCurves_def {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    numIsomReducedCurves W = Nat.card { W' : WeierstrassCurve R //
      W'.IsShortNF ∧ W'.IsElliptic ∧ ∃ C : VariableChange R, C • W = W' } := by
  rfl

lemma numIsomGeneralizedCurves_def {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    numIsomGeneralizedCurves W =
      Nat.card { W' : WeierstrassCurve R //
        W'.IsElliptic ∧ ∃ C : VariableChange R, C • W = W' } := by
  rfl

lemma numReducedCurves_eq_card_pairs (R : Type*) [CommRing R] :
    numReducedCurves R = Nat.card { p : R × R // (shortCurve p.1 p.2).IsElliptic } :=
  Nat.card_congr (shortEllipticEquivPair R)

end CountingDefs

section ShortRigidity

variable {R : Type*} [CommRing R]

/-- When `2` and `3` are units (hence regular) in `R`, any `VariableChange` carrying a short
Weierstrass curve to another short Weierstrass curve is a pure scaling `scaleHom C.u`. -/
lemma variableChange_eq_scaleHom_of_isShortNF (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (W : WeierstrassCurve R) [W.IsShortNF] (C : VariableChange R) [(C • W).IsShortNF] :
    C = VariableChange.scaleHom C.u := by
  have hr : C.r = 0 := C.r_eq_zero_of_isShortNF W h2.isRegular h3.isRegular
  have hs : C.s = 0 := C.s_eq_zero_of_isShortNF W h2.isRegular
  have ht : C.t = 0 := C.t_eq_zero_of_isShortNF W h2.isRegular
  ext <;> simp [VariableChange.scaleHom_def, hr, hs, ht]

/-- When `2` and `3` are units in `R`, two short Weierstrass curves are isomorphic via a
general `VariableChange` iff they are related by a pure scaling `scaleHom u`. -/
lemma exists_variableChange_iff_exists_scaleHom (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (W₁ W₂ : WeierstrassCurve R) [W₁.IsShortNF] [W₂.IsShortNF] :
    (∃ C : VariableChange R, C • W₁ = W₂) ↔
      ∃ u : Rˣ, VariableChange.scaleHom u • W₁ = W₂ := by
  constructor
  · rintro ⟨C, hC⟩
    have : (C • W₁).IsShortNF := hC ▸ ‹W₂.IsShortNF›
    refine ⟨C.u, ?_⟩
    rwa [← variableChange_eq_scaleHom_of_isShortNF h2 h3 W₁ C]
  · rintro ⟨u, hu⟩
    exact ⟨VariableChange.scaleHom u, hu⟩

/-- When `2` and `3` are units in `R`, every generalized Weierstrass curve is isomorphic to a
short Weierstrass curve, and therefore $C_G(R) = C_R(R)$. -/
theorem numGeneralizedClasses_eq_numReducedClasses (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    numGeneralizedClasses R = numReducedClasses R := by
  let _ : Invertible (2 : R) := h2.invertible
  let _ : Invertible (3 : R) := h3.invertible
  let f : Quotient (reducedSetoid R) → Quotient (generalizedSetoid R) :=
    Quotient.lift (fun W => Quotient.mk (generalizedSetoid R) ⟨W.1, W.2.2⟩)
      fun _ _ h => Quotient.sound h
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun W₁ W₂ h => ?_) hq
    have h1 : Quotient.mk (generalizedSetoid R) ⟨W₁.1, W₁.2.2⟩ =
        Quotient.mk (generalizedSetoid R) ⟨W₂.1, W₂.2.2⟩ := h
    have h' : (generalizedSetoid R).r ⟨W₁.1, W₁.2.2⟩ ⟨W₂.1, W₂.2.2⟩ := Quotient.exact h1
    exact Quotient.sound h'
  · intro q
    refine Quotient.inductionOn q fun W => ?_
    have : W.1.IsElliptic := W.2
    refine ⟨Quotient.mk (reducedSetoid R)
      ⟨W.1.toShortNF • W.1, W.1.toShortNF_spec, inferInstance⟩, ?_⟩
    exact Quotient.sound ⟨(W.1.toShortNF)⁻¹, by rw [inv_smul_smul]⟩

end ShortRigidity

section OrbitStabilizer

/-- Action of `VariableChange R` on elliptic Weierstrass curves over `R`. -/
scoped instance instMulActionElliptic (R : Type*) [CommRing R] :
    MulAction (VariableChange R) { W : WeierstrassCurve R // W.IsElliptic } where
  smul C W := ⟨C • W.1, by have := W.2; infer_instance⟩
  one_smul W := Subtype.ext (one_smul (VariableChange R) W.1)
  mul_smul C₁ C₂ W := Subtype.ext (mul_smul C₁ C₂ W.1)

/-- Action of `Rˣ` via `scaleHom` on short elliptic Weierstrass curves over `R`. -/
scoped instance instMulActionUnitsShort (R : Type*) [CommRing R] :
    MulAction Rˣ { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic } where
  smul u W := ⟨VariableChange.scaleHom u • W.1, by
    have : W.1.IsShortNF := W.2.1
    have : W.1.IsElliptic := W.2.2
    refine ⟨?_, inferInstance⟩
    rw [← shortCurve_a₄_a₆ W.1, VariableChange.scaleHom_smul_shortCurve]
    infer_instance⟩
  one_smul W := Subtype.ext (by
    change VariableChange.scaleHom 1 • W.1 = W.1
    rw [map_one, one_smul])
  mul_smul u v W := Subtype.ext (by
    change VariableChange.scaleHom (u * v) • W.1 =
      VariableChange.scaleHom u • (VariableChange.scaleHom v • W.1)
    rw [map_mul, mul_smul])

/-- Equivalence between `Quotient (reducedSetoid R)` and `Rˣ`-orbits on short elliptic curves. -/
noncomputable def quotientReducedEquivOrbits {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    Quotient (reducedSetoid R) ≃
      Quotient (MulAction.orbitRel Rˣ { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic }) :=
  let toOrbits : Quotient (reducedSetoid R) →
      Quotient (MulAction.orbitRel Rˣ { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic }) :=
    Quotient.lift (fun W => Quotient.mk'' W) fun W₁ W₂ h => by
      have := W₁.2.1
      have := W₂.2.1
      rcases (exists_variableChange_iff_exists_scaleHom h2 h3 W₁.1 W₂.1).mp h with ⟨u, hu⟩
      exact Quotient.sound' ⟨u⁻¹, Subtype.ext (by
        change VariableChange.scaleHom u⁻¹ • W₂.1 = W₁.1
        rw [map_inv, ← hu, inv_smul_smul])⟩
  Equiv.ofBijective toOrbits
    ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ h => by
      rcases Quotient.exact' h with ⟨u, hu⟩
      exact Quotient.sound ⟨(VariableChange.scaleHom u)⁻¹, by
        have h' : VariableChange.scaleHom u • _ = _ := congrArg Subtype.val hu
        rw [← h', inv_smul_smul]⟩) h,
     fun q => Quotient.inductionOn q fun W => ⟨Quotient.mk _ W, rfl⟩⟩

/-- Equivalence between `Quotient (generalizedSetoid R)` and `VariableChange R`-orbits. -/
noncomputable def quotientGeneralizedEquivOrbits (R : Type*) [CommRing R] :
    Quotient (generalizedSetoid R) ≃
      Quotient (MulAction.orbitRel (VariableChange R)
        { W : WeierstrassCurve R // W.IsElliptic }) :=
  let toOrbits : Quotient (generalizedSetoid R) →
      Quotient (MulAction.orbitRel (VariableChange R)
        { W : WeierstrassCurve R // W.IsElliptic }) :=
    Quotient.lift (fun W => Quotient.mk'' W) fun _ _ h =>
      Quotient.sound' (by
        rcases h with ⟨C, hC⟩
        exact ⟨C⁻¹, Subtype.ext (by change C⁻¹ • _ = _; rw [← hC, inv_smul_smul])⟩)
  Equiv.ofBijective toOrbits
    ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ h => by
      rcases Quotient.exact' h with ⟨C, hC⟩
      exact Quotient.sound ⟨C⁻¹, by
        have h' : C • _ = _ := congrArg Subtype.val hC
        rw [← h', inv_smul_smul]⟩) h,
     fun q => Quotient.inductionOn q fun W => ⟨Quotient.mk _ W, rfl⟩⟩

private noncomputable def orbitGeneralizedEquiv {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    { W' : WeierstrassCurve R // W'.IsElliptic ∧ ∃ C : VariableChange R, C • W = W' } ≃
      MulAction.orbit (VariableChange R) (⟨W, ‹W.IsElliptic›⟩ :
        { W : WeierstrassCurve R // W.IsElliptic }) where
  toFun W' := ⟨⟨W'.1, W'.2.1⟩, by
    rcases W'.2.2 with ⟨C, hC⟩
    exact ⟨C, Subtype.ext hC⟩⟩
  invFun W' := ⟨W'.1.1, W'.1.2, by
    rcases W'.2 with ⟨C, hC⟩
    exact ⟨C, congrArg Subtype.val hC⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def stabilizerGeneralizedEquiv {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    MulAction.stabilizer (VariableChange R) (⟨W, ‹W.IsElliptic›⟩ :
      { W : WeierstrassCurve R // W.IsElliptic }) ≃ W.autGroup where
  toFun C := ⟨C.1, Subtype.ext_iff.mp C.2⟩
  invFun C := ⟨C.1, Subtype.ext C.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def orbitReducedEquiv {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (h3 : IsUnit (3 : R)) (W : WeierstrassCurve R) [W.IsShortNF] [W.IsElliptic] :
    { W' : WeierstrassCurve R //
        W'.IsShortNF ∧ W'.IsElliptic ∧ ∃ C : VariableChange R, C • W = W' } ≃
      MulAction.orbit Rˣ (⟨W, ⟨‹W.IsShortNF›, ‹W.IsElliptic›⟩⟩ :
        { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic }) where
  toFun W' := ⟨⟨W'.1, W'.2.1, W'.2.2.1⟩, by
    have := W'.2.1
    rcases (exists_variableChange_iff_exists_scaleHom h2 h3 W W'.1).mp W'.2.2.2 with ⟨u, hu⟩
    exact ⟨u, Subtype.ext hu⟩⟩
  invFun W' := ⟨W'.1.1, W'.1.2.1, W'.1.2.2, by
    rcases W'.2 with ⟨u, hu⟩
    exact ⟨VariableChange.scaleHom u, congrArg Subtype.val hu⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def stabilizerReducedEquiv {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (h3 : IsUnit (3 : R)) (W : WeierstrassCurve R) [W.IsShortNF] [W.IsElliptic] :
    MulAction.stabilizer Rˣ (⟨W, ⟨‹W.IsShortNF›, ‹W.IsElliptic›⟩⟩ :
      { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic }) ≃ W.autGroup where
  toFun u := ⟨VariableChange.scaleHom u.1, Subtype.ext_iff.mp u.2⟩
  invFun C := ⟨C.1.u, by
    have hC : C.1 • W = W := C.2
    have : (C.1 • W).IsShortNF := by rw [hC]; infer_instance
    have heq := variableChange_eq_scaleHom_of_isShortNF h2 h3 W C.1
    exact Subtype.ext (by change VariableChange.scaleHom C.1.u • W = W; rwa [← heq])⟩
  left_inv u := Subtype.ext (Units.ext (congrArg Units.val (VariableChange.scaleHom_u u.1)))
  right_inv C := by
    ext1
    have hC : C.1 • W = W := C.2
    have : (C.1 • W).IsShortNF := by rw [hC]; infer_instance
    exact (variableChange_eq_scaleHom_of_isShortNF h2 h3 W C.1).symm

/-- For any elliptic Weierstrass curve `W` over a finite commutative ring `R`,
`numIsomGeneralizedCurves W * Nat.card W.autGroup = Nat.card Rˣ * Nat.card R ^ 3`. -/
theorem numIsomGeneralizedCurves_mul_card_autGroup {R : Type*} [CommRing R] [Finite R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    numIsomGeneralizedCurves W * Nat.card W.autGroup = Nat.card Rˣ * Nat.card R ^ 3 := by
  have : Finite (VariableChange R) := finite_variableChange
  let w₀ : { W : WeierstrassCurve R // W.IsElliptic } := ⟨W, ‹W.IsElliptic›⟩
  rw [numIsomGeneralizedCurves, Nat.card_congr (orbitGeneralizedEquiv W),
    ← Nat.card_congr (stabilizerGeneralizedEquiv W), ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (VariableChange R) w₀),
    card_variableChange]

/-- Orbit-size divisibility and formula for generalized Weierstrass elliptic curves over a finite
commutative ring `R`: `Nat.card W.autGroup ∣ Nat.card Rˣ * Nat.card R ^ 3` and
`numIsomGeneralizedCurves W = (Nat.card Rˣ * Nat.card R ^ 3) / Nat.card W.autGroup`. -/
theorem numIsomGeneralizedCurves_eq {R : Type*} [CommRing R] [Finite R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    Nat.card W.autGroup ∣ Nat.card Rˣ * Nat.card R ^ 3 ∧
      numIsomGeneralizedCurves W = (Nat.card Rˣ * Nat.card R ^ 3) / Nat.card W.autGroup := by
  have hmul := numIsomGeneralizedCurves_mul_card_autGroup W
  have : Finite (VariableChange R) := finite_variableChange
  have hpos : 0 < Nat.card W.autGroup := Nat.card_pos
  refine ⟨⟨numIsomGeneralizedCurves W, by rw [← hmul, mul_comm]⟩, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- For a reduced elliptic Weierstrass curve `W` over a commutative ring `R` in which
`2` and `3` are units, `numIsomReducedCurves W * Nat.card W.autGroup = Nat.card Rˣ`. -/
theorem numIsomReducedCurves_mul_card_autGroup {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (W : WeierstrassCurve R) [W.IsShortNF] [W.IsElliptic] :
    numIsomReducedCurves W * Nat.card W.autGroup = Nat.card Rˣ := by
  let w₀ : { W : WeierstrassCurve R // W.IsShortNF ∧ W.IsElliptic } :=
    ⟨W, ‹W.IsShortNF›, ‹W.IsElliptic›⟩
  rw [numIsomReducedCurves, Nat.card_congr (orbitReducedEquiv h2 h3 W),
    ← Nat.card_congr (stabilizerReducedEquiv h2 h3 W), ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Rˣ w₀)]

/-- Orbit-size divisibility and formula for reduced elliptic Weierstrass curves over a finite
commutative ring `R` with `2, 3 ∈ Rˣ`: `Nat.card W.autGroup ∣ Nat.card Rˣ` and
`numIsomReducedCurves W = Nat.card Rˣ / Nat.card W.autGroup`. -/
theorem numIsomReducedCurves_eq {R : Type*} [CommRing R] [Finite R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (W : WeierstrassCurve R) [W.IsShortNF] [W.IsElliptic] :
    Nat.card W.autGroup ∣ Nat.card Rˣ ∧
      numIsomReducedCurves W = Nat.card Rˣ / Nat.card W.autGroup := by
  have hmul := numIsomReducedCurves_mul_card_autGroup h2 h3 W
  have : Finite (VariableChange R) := finite_variableChange
  have hpos : 0 < Nat.card W.autGroup := Nat.card_pos
  refine ⟨⟨numIsomReducedCurves W, by rw [← hmul, mul_comm]⟩, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ hpos]

end OrbitStabilizer

section RingEquivAndCRT

private def weierstrassMapEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    WeierstrassCurve R ≃ WeierstrassCurve S where
  toFun W := W.map e.toRingHom
  invFun W := W.map e.symm.toRingHom
  left_inv W := by ext <;> simp [WeierstrassCurve.map]
  right_inv W := by ext <;> simp [WeierstrassCurve.map]

private lemma map_smul_weierstrass {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (C : VariableChange R) (W : WeierstrassCurve R) :
    (C.map e.toRingHom) • (W.map e.toRingHom) = (C • W).map e.toRingHom := by
  ext <;> simp [VariableChange.map, WeierstrassCurve.map, variableChange_def, map_ofNat]

private lemma map_isElliptic_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (W : WeierstrassCurve R) : (W.map e.toRingHom).IsElliptic ↔ W.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.isElliptic_iff, map_Δ]
  exact ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩

private lemma map_isShortNF_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (W : WeierstrassCurve R) : (W.map e.toRingHom).IsShortNF ↔ W.IsShortNF := by
  simp [isShortNF_iff, WeierstrassCurve.map]

private lemma weierstrassMapEquiv_apply {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (W : WeierstrassCurve R) : weierstrassMapEquiv e W = W.map e.toRingHom := rfl

lemma numReducedCurves_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    numReducedCurves R = numReducedCurves S := by
  refine Nat.card_congr ((weierstrassMapEquiv e).subtypeEquiv fun W => ?_)
  rw [weierstrassMapEquiv_apply, map_isShortNF_iff, map_isElliptic_iff]

lemma numGeneralizedCurves_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    numGeneralizedCurves R = numGeneralizedCurves S := by
  refine Nat.card_congr ((weierstrassMapEquiv e).subtypeEquiv fun W => ?_)
  rw [weierstrassMapEquiv_apply, map_isElliptic_iff]

lemma numReducedClasses_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    numReducedClasses R = numReducedClasses S := by
  refine Nat.card_congr (Quotient.congr
    ((weierstrassMapEquiv e).subtypeEquiv fun W => by
      rw [weierstrassMapEquiv_apply, map_isShortNF_iff, map_isElliptic_iff])
    fun W₁ W₂ => ?_)
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.map e.toRingHom, ?_⟩
    change (C.map e.toRingHom) • (W₁.1.map e.toRingHom) = W₂.1.map e.toRingHom
    rw [map_smul_weierstrass, hC]
  · rintro ⟨C, hC⟩
    refine ⟨C.map e.symm.toRingHom, ?_⟩
    have h := congrArg (WeierstrassCurve.map · e.symm.toRingHom) hC
    rw [← map_smul_weierstrass e.symm] at h
    simpa [weierstrassMapEquiv, VariableChange.map, WeierstrassCurve.map] using h

lemma numGeneralizedClasses_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    numGeneralizedClasses R = numGeneralizedClasses S := by
  refine Nat.card_congr (Quotient.congr
    ((weierstrassMapEquiv e).subtypeEquiv fun W => by
      rw [weierstrassMapEquiv_apply, map_isElliptic_iff])
    fun W₁ W₂ => ?_)
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.map e.toRingHom, ?_⟩
    change (C.map e.toRingHom) • (W₁.1.map e.toRingHom) = W₂.1.map e.toRingHom
    rw [map_smul_weierstrass, hC]
  · rintro ⟨C, hC⟩
    refine ⟨C.map e.symm.toRingHom, ?_⟩
    have h := congrArg (WeierstrassCurve.map · e.symm.toRingHom) hC
    rw [← map_smul_weierstrass e.symm] at h
    simpa [weierstrassMapEquiv, VariableChange.map, WeierstrassCurve.map] using h

private def weierstrassPiEquiv {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] :
    WeierstrassCurve (∀ i, R i) ≃ ∀ i, WeierstrassCurve (R i) where
  toFun W i := W.map (Pi.evalRingHom R i)
  invFun W := ⟨fun i => (W i).a₁, fun i => (W i).a₂, fun i => (W i).a₃,
    fun i => (W i).a₄, fun i => (W i).a₆⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def variableChangePiEquiv {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] :
    VariableChange (∀ i, R i) ≃* ∀ i, VariableChange (R i) where
  toFun C i := C.map (Pi.evalRingHom R i)
  invFun C := ⟨MulEquiv.piUnits.symm (fun i => (C i).u), fun i => (C i).r,
    fun i => (C i).s, fun i => (C i).t⟩
  left_inv C := by ext <;> rfl
  right_inv C := by funext i; ext <;> rfl
  map_mul' C₁ C₂ := by
    funext i
    simp

private lemma isElliptic_pi_iff {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (W : WeierstrassCurve (∀ i, R i)) :
    W.IsElliptic ↔ ∀ i, (W.map (Pi.evalRingHom R i)).IsElliptic := by
  simp only [WeierstrassCurve.isElliptic_iff, map_Δ, Pi.evalRingHom_apply, Pi.isUnit_iff]

private lemma isShortNF_pi_iff {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (W : WeierstrassCurve (∀ i, R i)) :
    W.IsShortNF ↔ ∀ i, (W.map (Pi.evalRingHom R i)).IsShortNF := by
  simp only [isShortNF_iff, WeierstrassCurve.map, Pi.evalRingHom_apply, funext_iff,
    Pi.zero_apply, forall_and]

private lemma variableChange_smul_pi {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (C : VariableChange (∀ i, R i)) (W : WeierstrassCurve (∀ i, R i)) (i : ι) :
    (C • W).map (Pi.evalRingHom R i) =
      (C.map (Pi.evalRingHom R i)) • (W.map (Pi.evalRingHom R i)) := by
  ext <;> simp [VariableChange.map, WeierstrassCurve.map, variableChange_def]

lemma numReducedCurves_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    numReducedCurves (∀ i, R i) = ∏ i, numReducedCurves (R i) := by
  have hfin : ∀ i, Finite { W : WeierstrassCurve (R i) // W.IsShortNF ∧ W.IsElliptic } := by
    intro i; have := finite_weierstrassCurve (R := R i); exact Subtype.finite
  let e : { W : WeierstrassCurve (∀ i, R i) // W.IsShortNF ∧ W.IsElliptic } ≃
      ∀ i, { W : WeierstrassCurve (R i) // W.IsShortNF ∧ W.IsElliptic } :=
    ((weierstrassPiEquiv R).subtypeEquiv fun W => by
      change W.IsShortNF ∧ W.IsElliptic ↔
        ∀ i, (W.map (Pi.evalRingHom R i)).IsShortNF ∧ (W.map (Pi.evalRingHom R i)).IsElliptic
      simp only [isShortNF_pi_iff, isElliptic_pi_iff, forall_and]).trans
      Equiv.subtypePiEquivPi
  rw [numReducedCurves, Nat.card_congr e, Nat.card_pi]
  rfl

lemma numGeneralizedCurves_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    numGeneralizedCurves (∀ i, R i) = ∏ i, numGeneralizedCurves (R i) := by
  have hfin : ∀ i, Finite { W : WeierstrassCurve (R i) // W.IsElliptic } := by
    intro i; have := finite_weierstrassCurve (R := R i); exact Subtype.finite
  let e : { W : WeierstrassCurve (∀ i, R i) // W.IsElliptic } ≃
      ∀ i, { W : WeierstrassCurve (R i) // W.IsElliptic } :=
    ((weierstrassPiEquiv R).subtypeEquiv fun W => by
      change W.IsElliptic ↔ ∀ i, (W.map (Pi.evalRingHom R i)).IsElliptic
      exact isElliptic_pi_iff R W).trans Equiv.subtypePiEquivPi
  rw [numGeneralizedCurves, Nat.card_congr e, Nat.card_pi]
  rfl

lemma numReducedClasses_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    numReducedClasses (∀ i, R i) = ∏ i, numReducedClasses (R i) := by
  have hfin : ∀ i, Finite (Quotient (reducedSetoid (R i))) := by
    intro i; have := finite_weierstrassCurve (R := R i); exact Quotient.finite _
  let e0 : { W : WeierstrassCurve (∀ i, R i) // W.IsShortNF ∧ W.IsElliptic } ≃
      ∀ i, { W : WeierstrassCurve (R i) // W.IsShortNF ∧ W.IsElliptic } :=
    ((weierstrassPiEquiv R).subtypeEquiv fun W => by
      change W.IsShortNF ∧ W.IsElliptic ↔
        ∀ i, (W.map (Pi.evalRingHom R i)).IsShortNF ∧ (W.map (Pi.evalRingHom R i)).IsElliptic
      simp only [isShortNF_pi_iff, isElliptic_pi_iff, forall_and]).trans
      Equiv.subtypePiEquivPi
  let toQ : Quotient (reducedSetoid (∀ i, R i)) → ∀ i, Quotient (reducedSetoid (R i)) :=
    Quotient.lift (fun W i => Quotient.mk (reducedSetoid (R i)) (e0 W i))
      fun W₁ W₂ ⟨C, hC⟩ => by
        funext i
        refine Quotient.sound ⟨C.map (Pi.evalRingHom R i), ?_⟩
        change (C.map (Pi.evalRingHom R i)) • (W₁.1.map (Pi.evalRingHom R i)) =
          W₂.1.map (Pi.evalRingHom R i)
        rw [← variableChange_smul_pi, hC]
  have hbij : Function.Bijective toQ := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun W₁ W₂ h => ?_) hq
      have hall : ∀ i, ∃ Cᵢ : VariableChange (R i),
          Cᵢ • (e0 W₁ i).1 = (e0 W₂ i).1 := fun i => Quotient.exact (congrFun h i)
      choose C hC using hall
      refine Quotient.sound ⟨(variableChangePiEquiv R).symm C, ?_⟩
      apply (weierstrassPiEquiv R).injective
      funext i
      have hmap : ((variableChangePiEquiv R).symm C).map (Pi.evalRingHom R i) = C i := by
        have hcomp := congrFun ((variableChangePiEquiv R).apply_symm_apply C) i
        simpa [variableChangePiEquiv] using hcomp
      change (((variableChangePiEquiv R).symm C) • W₁.1).map (Pi.evalRingHom R i) =
        W₂.1.map (Pi.evalRingHom R i)
      rw [variableChange_smul_pi, hmap]
      exact hC i
    · intro f
      refine ⟨Quotient.mk (reducedSetoid (∀ i, R i)) (e0.symm fun i => (f i).out), ?_⟩
      funext i
      change Quotient.mk (reducedSetoid (R i)) (e0 (e0.symm fun j => (f j).out) i) = f i
      rw [Equiv.apply_symm_apply]
      exact Quotient.out_eq (f i)
  rw [numReducedClasses, Nat.card_congr (Equiv.ofBijective toQ hbij), Nat.card_pi]
  rfl

lemma numGeneralizedClasses_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    numGeneralizedClasses (∀ i, R i) = ∏ i, numGeneralizedClasses (R i) := by
  have hfin : ∀ i, Finite (Quotient (generalizedSetoid (R i))) := by
    intro i; have := finite_weierstrassCurve (R := R i); exact Quotient.finite _
  let e0 : { W : WeierstrassCurve (∀ i, R i) // W.IsElliptic } ≃
      ∀ i, { W : WeierstrassCurve (R i) // W.IsElliptic } :=
    ((weierstrassPiEquiv R).subtypeEquiv fun W => by
      change W.IsElliptic ↔ ∀ i, (W.map (Pi.evalRingHom R i)).IsElliptic
      exact isElliptic_pi_iff R W).trans Equiv.subtypePiEquivPi
  let toQ : Quotient (generalizedSetoid (∀ i, R i)) → ∀ i, Quotient (generalizedSetoid (R i)) :=
    Quotient.lift (fun W i => Quotient.mk (generalizedSetoid (R i)) (e0 W i))
      fun W₁ W₂ ⟨C, hC⟩ => by
        funext i
        refine Quotient.sound ⟨C.map (Pi.evalRingHom R i), ?_⟩
        change (C.map (Pi.evalRingHom R i)) • (W₁.1.map (Pi.evalRingHom R i)) =
          W₂.1.map (Pi.evalRingHom R i)
        rw [← variableChange_smul_pi, hC]
  have hbij : Function.Bijective toQ := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun W₁ W₂ h => ?_) hq
      have hall : ∀ i, ∃ Cᵢ : VariableChange (R i),
          Cᵢ • (e0 W₁ i).1 = (e0 W₂ i).1 := fun i => Quotient.exact (congrFun h i)
      choose C hC using hall
      refine Quotient.sound ⟨(variableChangePiEquiv R).symm C, ?_⟩
      apply (weierstrassPiEquiv R).injective
      funext i
      have hmap : ((variableChangePiEquiv R).symm C).map (Pi.evalRingHom R i) = C i := by
        have hcomp := congrFun ((variableChangePiEquiv R).apply_symm_apply C) i
        simpa [variableChangePiEquiv] using hcomp
      change (((variableChangePiEquiv R).symm C) • W₁.1).map (Pi.evalRingHom R i) =
        W₂.1.map (Pi.evalRingHom R i)
      rw [variableChange_smul_pi, hmap]
      exact hC i
    · intro f
      refine ⟨Quotient.mk (generalizedSetoid (∀ i, R i)) (e0.symm fun i => (f i).out), ?_⟩
      funext i
      change Quotient.mk (generalizedSetoid (R i)) (e0 (e0.symm fun j => (f j).out) i) = f i
      rw [Equiv.apply_symm_apply]
      exact Quotient.out_eq (f i)
  rw [numGeneralizedClasses, Nat.card_congr (Equiv.ofBijective toQ hbij), Nat.card_pi]
  rfl

open scoped Function in
/-- CRT multiplicativity for $N_R(\mathbb{Z}_n)$ over pairwise coprime moduli `a i` (`a i ≠ 0`). -/
theorem numReducedCurves_zmod_prod {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) [∀ i, NeZero (a i)] :
    numReducedCurves (ZMod (∏ i, a i)) = ∏ i, numReducedCurves (ZMod (a i)) :=
  (numReducedCurves_congr (ZMod.prodEquivPi a hcop)).trans
    (numReducedCurves_pi fun i => ZMod (a i))

open scoped Function in
/-- CRT multiplicativity for $C_R(\mathbb{Z}_n)$ over pairwise coprime moduli `a i` (`a i ≠ 0`). -/
theorem numReducedClasses_zmod_prod {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) [∀ i, NeZero (a i)] :
    numReducedClasses (ZMod (∏ i, a i)) = ∏ i, numReducedClasses (ZMod (a i)) :=
  (numReducedClasses_congr (ZMod.prodEquivPi a hcop)).trans
    (numReducedClasses_pi fun i => ZMod (a i))

open scoped Function in
/-- CRT multiplicativity for $N_G(\mathbb{Z}_n)$ over pairwise coprime moduli `a i` (`a i ≠ 0`). -/
theorem numGeneralizedCurves_zmod_prod {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) [∀ i, NeZero (a i)] :
    numGeneralizedCurves (ZMod (∏ i, a i)) = ∏ i, numGeneralizedCurves (ZMod (a i)) :=
  (numGeneralizedCurves_congr (ZMod.prodEquivPi a hcop)).trans
    (numGeneralizedCurves_pi fun i => ZMod (a i))

open scoped Function in
/-- CRT multiplicativity for $C_G(\mathbb{Z}_n)$ over pairwise coprime moduli `a i` (`a i ≠ 0`). -/
theorem numGeneralizedClasses_zmod_prod {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) [∀ i, NeZero (a i)] :
    numGeneralizedClasses (ZMod (∏ i, a i)) = ∏ i, numGeneralizedClasses (ZMod (a i)) :=
  (numGeneralizedClasses_congr (ZMod.prodEquivPi a hcop)).trans
    (numGeneralizedClasses_pi fun i => ZMod (a i))

/-- Prime-power CRT decomposition of $N_R(\mathbb{Z}_n)$ over `n.primeFactors` for `n ≠ 0`. -/
theorem numReducedCurves_zmod_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    numReducedCurves (ZMod n) =
      ∏ p ∈ n.primeFactors, numReducedCurves (ZMod (p ^ n.factorization p)) := by
  have : ∀ p : n.primeFactors, NeZero ((p : ℕ) ^ n.factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [numReducedCurves_congr (ZMod.equivPi n hn), numReducedCurves_pi]
  exact Finset.prod_coe_sort n.primeFactors
    fun p => numReducedCurves (ZMod (p ^ n.factorization p))

/-- Prime-power CRT decomposition of $C_R(\mathbb{Z}_n)$ over `n.primeFactors` for `n ≠ 0`. -/
theorem numReducedClasses_zmod_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    numReducedClasses (ZMod n) =
      ∏ p ∈ n.primeFactors, numReducedClasses (ZMod (p ^ n.factorization p)) := by
  have : ∀ p : n.primeFactors, NeZero ((p : ℕ) ^ n.factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [numReducedClasses_congr (ZMod.equivPi n hn), numReducedClasses_pi]
  exact Finset.prod_coe_sort n.primeFactors
    fun p => numReducedClasses (ZMod (p ^ n.factorization p))

/-- Prime-power CRT decomposition of $N_G(\mathbb{Z}_n)$ over `n.primeFactors` for `n ≠ 0`. -/
theorem numGeneralizedCurves_zmod_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    numGeneralizedCurves (ZMod n) =
      ∏ p ∈ n.primeFactors, numGeneralizedCurves (ZMod (p ^ n.factorization p)) := by
  have : ∀ p : n.primeFactors, NeZero ((p : ℕ) ^ n.factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [numGeneralizedCurves_congr (ZMod.equivPi n hn), numGeneralizedCurves_pi]
  exact Finset.prod_coe_sort n.primeFactors
    fun p => numGeneralizedCurves (ZMod (p ^ n.factorization p))

/-- Prime-power CRT decomposition of $C_G(\mathbb{Z}_n)$ over `n.primeFactors` for `n ≠ 0`. -/
theorem numGeneralizedClasses_zmod_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    numGeneralizedClasses (ZMod n) =
      ∏ p ∈ n.primeFactors, numGeneralizedClasses (ZMod (p ^ n.factorization p)) := by
  have : ∀ p : n.primeFactors, NeZero ((p : ℕ) ^ n.factorization p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [numGeneralizedClasses_congr (ZMod.equivPi n hn), numGeneralizedClasses_pi]
  exact Finset.prod_coe_sort n.primeFactors
    fun p => numGeneralizedClasses (ZMod (p ^ n.factorization p))

end RingEquivAndCRT

end Papers.arxiv_2310_11768

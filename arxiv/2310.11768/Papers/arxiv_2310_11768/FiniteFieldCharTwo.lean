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

public import Papers.arxiv_2310_11768.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Generalized Weierstrass Curves and Classes over Finite Fields of Characteristic 2

This module establishes the curve count $N_g(\mathbb{F}_q) = q^5 - q^4$ and isomorphism class
count $C_g(\mathbb{F}_q)$ for generalized Weierstrass elliptic curves over finite fields of
characteristic $2$, proving the characteristic-$2$ cases of **Theorem `gwt1`** and
**Theorem `igw`** under standard Lean axioms, together with shared normal-form slice orbit
counting helpers used in characteristic $3$.

## Main declarations

- `numGeneralizedCurves_char_two`: over a finite field `F` of characteristic `2`,
  $N_g(F) = |F|^5 - |F|^4$.
- `exists_sq_add_self_add_one_iff_mod_three_eq_one`: over a finite field `F` of characteristic `2`,
  $X^2 + X + 1$ has a root in `F` iff $|F| \equiv 1 \pmod{3}$.
- `numGeneralizedClasses_char_two`, `numGeneralizedClasses_char_two_of_mod_three_eq_one`,
  `numGeneralizedClasses_char_two_of_mod_three_eq_two`: over a finite field `F` of
  characteristic `2`, $C_g(F) = 2|F| + 5$ when $|F| \equiv 1 \pmod{3}$ and $2|F| + 1$ when
  $|F| \equiv 2 \pmod{3}$.

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`):
  - Theorem  (`229-307`): `numGeneralizedCurves_char_two`.
  - Theorem  (`317-320`): `numGeneralizedClasses_char_two`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section CommonHelpers

lemma card_units_field (F : Type*) [Field F] [Finite F] :
    Nat.card Fˣ = Nat.card F - 1 := by
  let _ := Fintype.ofFinite F
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

lemma one_lt_card_field (F : Type*) [Field F] [Finite F] : 1 < Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

lemma card_pos_units (F : Type*) [Field F] [Finite F] : 0 < Nat.card Fˣ := by
  rw [card_units_field]
  exact Nat.sub_pos_of_lt (one_lt_card_field F)

private lemma card_bool_eq_two : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma isElliptic_iff_ne_zero {F : Type*} [Field F] (W : WeierstrassCurve F) :
    W.IsElliptic ↔ W.Δ ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]

lemma card_sub_one_mul_cube_add (q : ℕ) (hq : 1 ≤ q) :
    (q - 1) * q ^ 3 + (q - 1) ^ 2 * q ^ 3 = q ^ 5 - q ^ 4 := by
  have h1 : (q - 1) * q ^ 3 + (q - 1) ^ 2 * q ^ 3 = (q - 1) * q ^ 3 * (1 + (q - 1)) := by ring
  rw [h1, add_comm 1 (q - 1), Nat.sub_add_cancel hq]
  have h2 : (q - 1) * q ^ 3 * q = (q - 1) * q ^ 4 := by ring
  rw [h2, Nat.sub_mul, one_mul]
  ring_nf

/-- Equivalence between `{x : F // c * x + d ≠ 0}` and `Fˣ` when `c ≠ 0`. -/
def affineUnitEquiv {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (d : F) :
    { x : F // c * x + d ≠ 0 } ≃ Fˣ where
  toFun x := Units.mk0 (c * x.1 + d) x.2
  invFun u := ⟨((u : F) - d) / c, by
    rw [mul_div_cancel₀ _ hc, sub_add_cancel]
    exact Units.ne_zero u⟩
  left_inv x := Subtype.ext (by simp [add_sub_cancel_right, mul_div_cancel_left₀ _ hc])
  right_inv u := Units.ext (by simp [mul_div_cancel₀ _ hc])

/-- Equivalence between `{x : F // x ^ k ≠ 0}` and `Fˣ` when `k ≠ 0`. -/
def powNeZeroEquiv {F : Type*} [Field F] {k : ℕ} (hk : k ≠ 0) :
    { x : F // x ^ k ≠ 0 } ≃ Fˣ where
  toFun x := Units.mk0 x.1 (fun h => x.2 (by rw [h, zero_pow hk]))
  invFun u := ⟨u.1, pow_ne_zero k (Units.ne_zero u)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

/-- Fiberwise equivalence collapsing a dependent subtype to a product via uniform fiber
equivalences. -/
def sigmaCongrUnit {A B C : Type*} {P : A → B → Prop}
    (e : ∀ a, { b : B // P a b } ≃ C) : (Σ a : A, { b : B // P a b }) ≃ A × C where
  toFun p := (p.1, e p.1 p.2)
  invFun p := ⟨p.1, (e p.1).symm p.2⟩
  left_inv := fun ⟨a, b⟩ => by dsimp; rw [Equiv.symm_apply_apply]
  right_inv := fun ⟨a, c⟩ => by dsimp; rw [Equiv.apply_symm_apply]

/-- Restriction of `generalizedSetoid` to elliptic curves satisfying predicate `P`. -/
def generalizedSliceSetoid (F : Type*) [Field F] (P : WeierstrassCurve F → Prop) :
    Setoid { W : WeierstrassCurve F // W.IsElliptic ∧ P W } where
  r W₁ W₂ := ∃ C : VariableChange F, C • W₁.1 = W₂.1
  iseqv :=
    ⟨fun _ => ⟨1, one_smul _ _⟩,
     fun ⟨C, hC⟩ => ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩,
     fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩⟩

/-- Partition of `Quotient (generalizedSetoid F)` into `c₄ ≠ 0` and `c₄ = 0` slices. -/
noncomputable def quotientGeneralizedEquivSum (F : Type*) [Field F] :
    Quotient (generalizedSetoid F) ≃
      Quotient (generalizedSliceSetoid F (fun W => W.c₄ ≠ 0)) ⊕
        Quotient (generalizedSliceSetoid F (fun W => W.c₄ = 0)) := by
  classical
  let f : Quotient (generalizedSetoid F) →
      Quotient (generalizedSliceSetoid F (fun W => W.c₄ ≠ 0)) ⊕
        Quotient (generalizedSliceSetoid F (fun W => W.c₄ = 0)) :=
    Quotient.lift (fun W =>
      if hc : W.1.c₄ = 0 then
        Sum.inr (Quotient.mk (generalizedSliceSetoid F _) ⟨W.1, W.2, hc⟩)
      else
        Sum.inl (Quotient.mk (generalizedSliceSetoid F _) ⟨W.1, W.2, hc⟩))
      (fun W₁ W₂ h => by
        rcases (generalizedSetoid_iff W₁ W₂).mp h with ⟨C, hC⟩
        have hc0 : W₂.1.c₄ = 0 ↔ W₁.1.c₄ = 0 := by
          rw [← hC, variableChange_c₄, mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0),
            or_iff_right (Units.ne_zero C.u⁻¹)]
        split_ifs with h1 h2 h2
        · exact congrArg Sum.inr (Quotient.sound ⟨C, hC⟩)
        · exact absurd (hc0.mpr h1) h2
        · exact absurd (hc0.mp h2) h1
        · exact congrArg Sum.inl (Quotient.sound ⟨C, hC⟩))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun W₁ W₂ h => ?_) hq
    by_cases h1 : W₁.1.c₄ = 0 <;> by_cases h2 : W₂.1.c₄ = 0 <;>
      simp only [f, Quotient.lift_mk, h1, h2, ↓reduceDIte] at h
    · rcases Quotient.exact (Sum.inr.inj h) with ⟨C, hC⟩
      exact Quotient.sound ((generalizedSetoid_iff W₁ W₂).mpr ⟨C, hC⟩)
    · cases h
    · cases h
    · rcases Quotient.exact (Sum.inl.inj h) with ⟨C, hC⟩
      exact Quotient.sound ((generalizedSetoid_iff W₁ W₂).mpr ⟨C, hC⟩)
  · intro s
    rcases s with q | q <;> refine Quotient.inductionOn q fun W =>
      ⟨Quotient.mk (generalizedSetoid F) ⟨W.1, W.2.1⟩, ?_⟩
    · simp [f, W.2.2]
    · simp [f, W.2.2]

/-- Action of a subgroup of `VariableChange F` preserving a normal-form predicate `NF`. -/
@[expose, instance_reducible]
def sliceMulAction {F : Type*} [Field F] (NF : WeierstrassCurve F → Prop)
    (G : Subgroup (VariableChange F))
    (hAct : ∀ C ∈ G, ∀ W : WeierstrassCurve F, NF W → NF (C • W)) :
    MulAction G { W : WeierstrassCurve F // NF W ∧ W.IsElliptic } where
  smul C W := ⟨C.1 • W.1, hAct C.1 C.2 W.1 W.2.1, by have := W.2.2; infer_instance⟩
  one_smul W := Subtype.ext (one_smul (VariableChange F) W.1)
  mul_smul C₁ C₂ W := Subtype.ext (mul_smul C₁.1 C₂.1 W.1)

/-- Equivalence between `G`-orbits on a normal-form slice `NF` and `generalizedSliceSetoid F P`. -/
noncomputable def quotientSliceEquivOrbits {F : Type*} [Field F]
    (P NF : WeierstrassCurve F → Prop) (G : Subgroup (VariableChange F))
    (hP : ∀ W : WeierstrassCurve F, NF W → W.IsElliptic → P W)
    (hAct : ∀ C ∈ G, ∀ W : WeierstrassCurve F, NF W → NF (C • W))
    (hSurj : ∀ W : { W : WeierstrassCurve F // W.IsElliptic ∧ P W },
      ∃ C : VariableChange F, NF (C • W.1))
    (hCompat : ∀ W₁ W₂ : { W : WeierstrassCurve F // NF W ∧ W.IsElliptic },
      ∀ C : VariableChange F, C • W₁.1 = W₂.1 → C ∈ G) :
    Quotient (@MulAction.orbitRel G { W : WeierstrassCurve F // NF W ∧ W.IsElliptic } _
      (sliceMulAction NF G hAct)) ≃ Quotient (generalizedSliceSetoid F P) := by
  let _ := sliceMulAction NF G hAct
  let Y := { W : WeierstrassCurve F // NF W ∧ W.IsElliptic }
  let toS : Quotient (MulAction.orbitRel G Y) → Quotient (generalizedSliceSetoid F P) :=
    Quotient.lift (fun W => Quotient.mk (generalizedSliceSetoid F P)
      ⟨W.1, W.2.2, hP W.1 W.2.1 W.2.2⟩)
      (fun W₁ W₂ ⟨C, hC⟩ => Quotient.sound ⟨C.1⁻¹, by
        have h' : C.1 • W₂.1 = W₁.1 := congrArg Subtype.val hC
        rw [← h', inv_smul_smul]⟩)
  refine Equiv.ofBijective toS ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun W₁ W₂ h => ?_) hq
    rcases Quotient.exact h with ⟨C, hC⟩
    refine Quotient.sound' ⟨⟨C⁻¹, G.inv_mem (hCompat W₁ W₂ C hC)⟩, Subtype.ext ?_⟩
    change C⁻¹ • W₂.1 = W₁.1
    rw [← hC, inv_smul_smul]
  · intro q
    refine Quotient.inductionOn q fun W => ?_
    rcases hSurj W with ⟨C, hNF⟩
    have hE : W.1.IsElliptic := W.2.1
    refine ⟨Quotient.mk'' ⟨C • W.1, hNF, inferInstance⟩, Quotient.sound ⟨C⁻¹, ?_⟩⟩
    change C⁻¹ • (C • W.1) = W.1
    rw [inv_smul_smul]

lemma card_orbits_mul_card_subgroup {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] :
    Nat.card (Quotient (MulAction.orbitRel G X)) * Nat.card G =
      Nat.card { p : G × X // p.1 • p.2 = p.2 } := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite X
  let e1 : { p : G × X // p.1 • p.2 = p.2 } ≃ Σ g : G, MulAction.fixedBy X g :=
    Equiv.subtypeProdEquivSigmaSubtype fun g x => g • x = x
  let e2 : (Σ g : G, MulAction.fixedBy X g) ≃ Quotient (MulAction.orbitRel G X) × G :=
    MulAction.sigmaFixedByEquivOrbitsProdGroup G X
  rw [← Nat.card_prod, ← Nat.card_congr (e1.trans e2)]

end CommonHelpers

section CharTwo

private lemma delta_of_char_two {F : Type*} [Field F] [CharP F 2] (W : WeierstrassCurve F) :
    W.Δ = W.a₁ ^ 6 * W.a₆ + W.a₁ ^ 4 * (W.a₂ * W.a₃ ^ 2 + W.a₁ * W.a₃ * W.a₄ + W.a₄ ^ 2) +
      W.a₃ ^ 4 + W.a₁ ^ 3 * W.a₃ ^ 3 := by
  rw [W.Δ_of_char_two, W.b₈_of_char_two]
  ring

private def charTwoDeltaRem {F : Type*} [Field F] (a₁ a₂ a₃ a₄ : F) : F :=
  a₁ ^ 4 * (a₂ * a₃ ^ 2 + a₁ * a₃ * a₄ + a₄ ^ 2) + a₃ ^ 4 + a₁ ^ 3 * a₃ ^ 3

/-- Over a finite field `F` of characteristic `2`, the number of nonsingular generalized
Weierstrass elliptic curves is $|F|^5 - |F|^4$. -/
theorem numGeneralizedCurves_char_two (F : Type*) [Field F] [Finite F] [CharP F 2] :
    numGeneralizedCurves F = Nat.card F ^ 5 - Nat.card F ^ 4 := by
  classical
  rw [numGeneralizedCurves_def]
  have := finite_weierstrassCurve (R := F)
  let _ : Finite { W : WeierstrassCurve F // W.IsElliptic ∧ W.a₁ = 0 } := Subtype.finite
  let _ : Finite { W : WeierstrassCurve F // W.IsElliptic ∧ W.a₁ ≠ 0 } := Subtype.finite
  let partEquiv : { W : WeierstrassCurve F // W.IsElliptic } ≃
      { W : WeierstrassCurve F // W.IsElliptic ∧ W.a₁ = 0 } ⊕
        { W : WeierstrassCurve F // W.IsElliptic ∧ W.a₁ ≠ 0 } :=
    { toFun := fun W =>
        if ha : W.1.a₁ = 0 then Sum.inl ⟨W.1, W.2, ha⟩ else Sum.inr ⟨W.1, W.2, ha⟩
      invFun := Sum.elim (fun W => ⟨W.1, W.2.1⟩) (fun W => ⟨W.1, W.2.1⟩)
      left_inv := fun W => by dsimp; split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with W | W <;> dsimp
        · simp [W.2.2]
        · simp [W.2.2] }
  let eqZeroEquiv : { W : WeierstrassCurve F // W.IsElliptic ∧ W.a₁ = 0 } ≃
      (F × F × F) × { x : F // x ^ 4 ≠ 0 } :=
    { toFun := fun W => ((W.1.a₂, W.1.a₄, W.1.a₆), ⟨W.1.a₃, by
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.1
        rw [delta_of_char_two, W.2.2] at hd
        simpa using hd⟩)
      invFun := fun ⟨(a₂, a₄, a₆), x⟩ => ⟨⟨0, a₂, x.1, a₄, a₆⟩,
        ⟨(isElliptic_iff_ne_zero _).mpr (by rw [delta_of_char_two]; simpa using x.2), rfl⟩⟩
      left_inv := fun ⟨⟨a₁, a₂, a₃, a₄, a₆⟩, _, ha1⟩ => by cases ha1; rfl
      right_inv := fun ⟨(_, _, _), _⟩ => rfl }
  let neZeroEquiv : { W : WeierstrassCurve F // W.IsElliptic ∧ W.a₁ ≠ 0 } ≃
      Σ t : Fˣ × F × F × F,
        { a₆ : F // (t.1 : F) ^ 6 * a₆ +
            charTwoDeltaRem (t.1 : F) t.2.1 t.2.2.1 t.2.2.2 ≠ 0 } :=
    { toFun := fun W => ⟨(Units.mk0 W.1.a₁ W.2.2, W.1.a₂, W.1.a₃, W.1.a₄), ⟨W.1.a₆, by
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.1
        rw [delta_of_char_two] at hd
        simpa [charTwoDeltaRem, add_assoc] using hd⟩⟩
      invFun := fun ⟨(u₁, a₂, a₃, a₄), ⟨a₆, h⟩⟩ => ⟨⟨u₁, a₂, a₃, a₄, a₆⟩,
        ⟨(isElliptic_iff_ne_zero _).mpr (by
          rw [delta_of_char_two]
          simpa [charTwoDeltaRem, add_assoc] using h), Units.ne_zero u₁⟩⟩
      left_inv := fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨(_, _, _, _), _⟩ =>
        Sigma.ext (Prod.ext (Units.ext rfl) rfl) (heq_of_eq rfl) }
  let eqZ := eqZeroEquiv.trans (Equiv.prodCongr (Equiv.refl _) (powNeZeroEquiv (by decide : 4 ≠ 0)))
  let neZ := neZeroEquiv.trans (sigmaCongrUnit fun t =>
    affineUnitEquiv (pow_ne_zero 6 (Units.ne_zero t.1))
      (charTwoDeltaRem (t.1 : F) t.2.1 t.2.2.1 t.2.2.2))
  let _ : Finite ((F × F × F) × Fˣ) := inferInstance
  let _ : Finite ((Fˣ × F × F × F) × Fˣ) := inferInstance
  rw [Nat.card_congr partEquiv, Nat.card_sum, Nat.card_congr eqZ, Nat.card_congr neZ]
  simp only [Nat.card_prod, card_units_field]
  have hring : Nat.card F * (Nat.card F * Nat.card F) * (Nat.card F - 1) +
      (Nat.card F - 1) * (Nat.card F * (Nat.card F * Nat.card F)) * (Nat.card F - 1) =
      (Nat.card F - 1) * Nat.card F ^ 3 + (Nat.card F - 1) ^ 2 * Nat.card F ^ 3 := by ring
  rw [hring]
  exact card_sub_one_mul_cube_add (Nat.card F) (Nat.one_le_of_lt (one_lt_card_field F))

/-- In characteristic `2`, the cardinality of a finite field `F` is never divisible by `3`. -/
lemma char_two_card_mod_three_ne_zero (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card F % 3 ≠ 0 := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  obtain ⟨n, _, hcard⟩ := FiniteField.card F 2
  rw [hcard]
  exact mt Nat.dvd_of_mod_eq_zero
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp
      (Nat.Coprime.pow_right _ (by decide)))

/-- Over a finite field `F` of characteristic `2`, $X^2 + X + 1$ has a root in `F` if and
only if $|F| \equiv 1 \pmod{3}$. -/
theorem exists_sq_add_self_add_one_iff_mod_three_eq_one (F : Type*) [Field F] [Finite F]
    [CharP F 2] : (∃ ζ : F, ζ ^ 2 + ζ + 1 = 0) ↔ Nat.card F % 3 = 1 := by
  let _ := Fintype.ofFinite F
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  constructor
  · rintro ⟨ζ, hζ⟩
    let u := cubeRootUnityUnit hζ
    have hu3 : u ^ 3 = 1 := Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, coe_cubeRootUnityUnit]
      linear_combination (ζ - 1) * hζ)
    have hu1 : u ≠ 1 := fun h => one_ne_zero (α := F) (by
      have hz1 : ζ = 1 := by simpa [u] using congrArg Units.val h
      linear_combination hζ - (ζ + 2) * hz1 - h2)
    have hord : orderOf u = 3 :=
      (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hu3) |>.resolve_left
        (fun h => hu1 (orderOf_eq_one_iff.mp h))
    have hdvd : 3 ∣ Fintype.card Fˣ := by rw [← hord]; exact orderOf_dvd_card
    rw [Fintype.card_units] at hdvd
    have hlt : 1 ≤ Nat.card F := Nat.one_le_of_lt (one_lt_card_field F)
    rw [Nat.card_eq_fintype_card] at hlt ⊢
    omega
  · intro hmod
    have hlt : 1 ≤ Nat.card F := Nat.one_le_of_lt (one_lt_card_field F)
    rw [Nat.card_eq_fintype_card] at hlt hmod
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 (by rw [Fintype.card_units]; omega :
      3 ∣ Fintype.card Fˣ)
    refine ⟨(u : F), ?_⟩
    have hu3 : (u : F) ^ 3 = 1 := by
      have h := congrArg (fun x : Fˣ => (x : F)) (pow_orderOf_eq_one u)
      simpa [hu] using h
    have hu1 : (u : F) ≠ 1 := fun h => by
      have hu' : u = 1 := Units.ext (by simpa using h)
      rw [hu', orderOf_one] at hu
      omega
    exact (mul_eq_zero.mp (by linear_combination hu3 :
      ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0)).resolve_left (sub_ne_zero.mpr hu1)

private def charTwoJNeZeroSubgroup (F : Type*) [Field F] : Subgroup (VariableChange F) where
  carrier := { C | C.u = 1 ∧ C.r = 0 ∧ C.t = 0 }
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := fun h1 h2 => by
    simp only [Set.mem_ofPred_eq, VariableChange.mul_def] at h1 h2 ⊢
    simp [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  inv_mem' := fun h => by
    simp only [Set.mem_ofPred_eq, VariableChange.inv_def] at h ⊢; simp [h.1, h.2.1, h.2.2]

private lemma card_orbits_char_two_j_ne_zero (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card (Quotient (generalizedSliceSetoid F (fun W => W.c₄ ≠ 0))) = 2 * (Nat.card F - 1) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let G := charTwoJNeZeroSubgroup F
  let Y := { W : WeierstrassCurve F // W.IsCharTwoJNeZeroNF ∧ W.IsElliptic }
  let hAct : ∀ C ∈ G, ∀ W : WeierstrassCurve F,
      W.IsCharTwoJNeZeroNF → (C • W).IsCharTwoJNeZeroNF := fun C ⟨hu, hr, ht⟩ W hNF => by
    have : W.IsCharTwoJNeZeroNF := hNF
    refine ⟨by simp [variableChange_a₁, hu, h2], by simp [variableChange_a₃, hr, ht],
      by simp [variableChange_a₄, hu, hr, ht]⟩
  let eqOrbits := quotientSliceEquivOrbits (fun W => W.c₄ ≠ 0) IsCharTwoJNeZeroNF G
    (fun W hNF _ => by
      have : W.IsCharTwoJNeZeroNF := hNF
      rw [W.c₄_of_char_two, a₁_of_isCharTwoJNeZeroNF, one_pow]; exact one_ne_zero)
    hAct
    (fun W => by
      have ha1 : W.1.a₁ ≠ 0 := fun h =>
        W.2.2 (by rw [W.1.c₄_of_char_two, h, zero_pow (by decide : 4 ≠ 0)])
      exact ⟨W.1.toCharTwoJNeZeroNF ha1, W.1.toCharTwoJNeZeroNF_spec ha1⟩)
    (fun W₁ W₂ C hC => by
      have : W₁.1.IsCharTwoJNeZeroNF := W₁.2.1
      have : W₂.1.IsCharTwoJNeZeroNF := W₂.2.1
      have ha1 : C.u = 1 := by
        have e1 := congrArg a₁ hC
        rw [variableChange_a₁, a₁_of_isCharTwoJNeZeroNF, a₁_of_isCharTwoJNeZeroNF, h2,
          zero_mul, add_zero, mul_one] at e1
        exact inv_eq_one.mp (Units.ext (by simpa using e1))
      have ha3 : C.r = 0 := by
        have e3 := congrArg a₃ hC
        rw [variableChange_a₃, a₃_of_isCharTwoJNeZeroNF, a₃_of_isCharTwoJNeZeroNF,
          a₁_of_isCharTwoJNeZeroNF, ha1, inv_one, Units.val_one, one_pow, one_mul,
          mul_one, h2, zero_mul, add_zero, zero_add] at e3
        exact e3
      have ha4 : C.t = 0 := by
        have e4 := congrArg WeierstrassCurve.a₄ hC
        rw [variableChange_a₄, a₄_of_isCharTwoJNeZeroNF, a₄_of_isCharTwoJNeZeroNF,
          a₃_of_isCharTwoJNeZeroNF, a₁_of_isCharTwoJNeZeroNF, ha1, ha3, inv_one,
          Units.val_one] at e4
        linear_combination -e4 - C.s * C.t * h2
      exact ⟨ha1, ha3, ha4⟩)
  let _ := sliceMulAction IsCharTwoJNeZeroNF G hAct
  have := finite_weierstrassCurve (R := F)
  have := finite_variableChange (R := F)
  let _ : Finite G := Subtype.finite
  let _ : Finite Y := Subtype.finite
  let eG : G ≃ F :=
    { toFun := fun C => C.1.s
      invFun := fun s => ⟨⟨1, 0, s, 0⟩, rfl, rfl, rfl⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, hu, hr, ht⟩ => by dsimp at hu hr ht; subst hu hr ht; rfl
      right_inv := fun _ => rfl }
  let eY : Y ≃ F × Fˣ :=
    { toFun := fun W => (W.1.a₂, Units.mk0 W.1.a₆ (by
        have : W.1.IsCharTwoJNeZeroNF := W.2.1
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.2
        rwa [Δ_of_isCharTwoJNeZeroNF_of_char_two] at hd))
      invFun := fun (a₂, u₆) => ⟨⟨1, a₂, 0, 0, u₆⟩, ⟨rfl, rfl, rfl⟩,
        (isElliptic_iff_ne_zero _).mpr (by
          have : (⟨1, a₂, 0, 0, (u₆ : F)⟩ : WeierstrassCurve F).IsCharTwoJNeZeroNF :=
            ⟨rfl, rfl, rfl⟩
          rw [Δ_of_isCharTwoJNeZeroNF_of_char_two]; exact Units.ne_zero u₆)⟩
      left_inv := fun W => Subtype.ext (by have : W.1.IsCharTwoJNeZeroNF := W.2.1; ext <;> simp)
      right_inv := fun (_, _) => Prod.ext rfl (Units.ext rfl) }
  have hsmul : ∀ (s : F) (a₂ : F) (u₆ : Fˣ),
      eG.symm s • eY.symm (a₂, u₆) = eY.symm (a₂, u₆) ↔ s * (s + 1) = 0 := fun s a₂ u₆ => by
    rw [Subtype.ext_iff]
    constructor
    · intro h
      have ha2 := congrArg WeierstrassCurve.a₂ h
      change (({ u := 1, r := 0, s := s, t := 0 } : VariableChange F) •
        (⟨1, a₂, 0, 0, u₆⟩ : WeierstrassCurve F)).a₂ = a₂ at ha2
      rw [variableChange_a₂] at ha2
      simp only [inv_one, Units.val_one, one_pow, one_mul, mul_zero, add_zero] at ha2
      linear_combination -ha2
    · intro hs
      change ({ u := 1, r := 0, s := s, t := 0 } : VariableChange F) •
        (⟨1, a₂, 0, 0, u₆⟩ : WeierstrassCurve F) = ⟨1, a₂, 0, 0, u₆⟩
      ext <;> simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        mul_zero, zero_mul, add_zero, sub_zero, mul_one,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
      · linear_combination s * h2
      · linear_combination -hs
  let _ := Classical.decEq F
  let eProd : { p : G × Y // p.1 • p.2 = p.2 } ≃
      { q : F × (F × Fˣ) // eG.symm q.1 • eY.symm q.2 = eY.symm q.2 } :=
    (eG.prodCongr eY).subtypeEquiv (fun ⟨C, W⟩ => by
      change C • W = W ↔ eG.symm (eG C) • eY.symm (eY W) = eY.symm (eY W)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  let eFix : { q : F × (F × Fˣ) // eG.symm q.1 • eY.symm q.2 = eY.symm q.2 } ≃
      Bool × (F × Fˣ) :=
    { toFun := fun ⟨(s, a₂, u₆), _⟩ => (decide (s = 0), a₂, u₆)
      invFun := fun (b, a₂, u₆) => ⟨((if b then 0 else 1), a₂, u₆), (hsmul _ _ _).mpr (by
        cases b <;> simp; linear_combination h2)⟩
      left_inv := fun ⟨(s, a₂, u₆), hq⟩ => by
        rcases mul_eq_zero.mp ((hsmul s a₂ u₆).mp hq) with rfl | hs1
        · simp
        · have hs1' : s = 1 := by linear_combination hs1 - h2
          subst hs1'; simp [one_ne_zero]
      right_inv := fun (b, a₂, u₆) => by cases b <;> simp [one_ne_zero] }
  have hburn := @card_orbits_mul_card_subgroup G Y _ _ _ _
  rw [Nat.card_congr eG, Nat.card_congr (eProd.trans eFix), Nat.card_prod, Nat.card_prod,
    card_bool_eq_two, card_units_field] at hburn
  rw [← Nat.card_congr eqOrbits]
  apply Nat.mul_right_cancel (Nat.lt_trans Nat.zero_lt_one (one_lt_card_field F))
  calc Nat.card (Quotient (MulAction.orbitRel G Y)) * Nat.card F =
      2 * (Nat.card F * (Nat.card F - 1)) := hburn
    _ = 2 * (Nat.card F - 1) * Nat.card F := by ring

private def charTwoJEqZeroSubgroup (F : Type*) [Field F] [CharP F 2] :
    Subgroup (VariableChange F) where
  carrier := { C | C.r = C.s ^ 2 }
  one_mem' := by simp [VariableChange.one_def]
  mul_mem' := fun {C₁ C₂} h1 h2 => by
    simp only [Set.mem_ofPred_eq, VariableChange.mul_def] at h1 h2 ⊢
    linear_combination h1 * (C₂.u : F) ^ 2 + h2 - C₂.u * C₁.s * C₂.s * CharP.cast_eq_zero F 2
  inv_mem' := fun {C} h => by
    simp only [Set.mem_ofPred_eq, VariableChange.inv_def] at h ⊢
    linear_combination -h * (↑C.u⁻¹ : F) ^ 2 -
      C.s ^ 2 * (↑C.u⁻¹ : F) ^ 2 * CharP.cast_eq_zero F 2

private lemma char_two_one_fixed {F : Type*} [Field F] [CharP F 2] (s t a₃ a₄ a₆ : F) :
    ((⟨1, s ^ 2, s, t⟩ : VariableChange F) • (⟨0, 0, a₃, a₄, a₆⟩ : WeierstrassCurve F) =
        ⟨0, 0, a₃, a₄, a₆⟩) ↔
      s * (a₃ + s ^ 3) = 0 ∧ t ^ 2 + t * a₃ + s ^ 2 * a₄ + s ^ 6 = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h3 : (3 : F) = 1 := by linear_combination h2
  have hneg : ∀ x : F, -x = x := fun x => by linear_combination -x * h2
  constructor
  · intro h
    have ha4 := congrArg WeierstrassCurve.a₄ h
    have ha6 := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul, mul_zero,
      zero_mul, sub_eq_add_neg, hneg, zero_add, add_zero, h2, h3] at ha4 ha6
    exact ⟨by linear_combination ha4, by linear_combination ha6⟩
  · rintro ⟨hs, ht⟩
    ext <;> simp only [variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
      mul_zero, zero_mul, sub_eq_add_neg, hneg, zero_add, add_zero, h2, h3]
    · linear_combination s ^ 2 * h2
    · linear_combination hs
    · linear_combination ht

private lemma char_two_cube_root_fixed {F : Type*} [Field F] [CharP F 2]
    {u : Fˣ} (hu : (u : F) ^ 2 + u + 1 = 0) (s t a₃ a₄ a₆ : F) :
    ((⟨u, s ^ 2, s, t⟩ : VariableChange F) • (⟨0, 0, a₃, a₄, a₆⟩ : WeierstrassCurve F) =
        ⟨0, 0, a₃, a₄, a₆⟩) ↔
      a₄ = (u : F) * (s * a₃ + s ^ 4) ∧ (t + u * s ^ 3) * (t + u * s ^ 3 + a₃) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h3 : (3 : F) = 1 := by linear_combination h2
  have hneg : ∀ x : F, -x = x := fun x => by linear_combination -x * h2
  have hu3 : (u : F) ^ 3 = 1 := by linear_combination ((u : F) - 1) * hu
  have hu_inv : (↑u⁻¹ : F) = u ^ 2 := by
    have hinv : (u : F) * (↑u⁻¹ : F) = 1 := Units.mul_inv u
    linear_combination (u : F) ^ 2 * hinv - (↑u⁻¹ : F) * hu3
  have hu_inv3 : (↑u⁻¹ : F) ^ 3 = 1 := by
    rw [hu_inv]; linear_combination ((u : F) ^ 3 + 1) * hu3
  have hu_inv4 : (↑u⁻¹ : F) ^ 4 = u ^ 2 := by linear_combination (↑u⁻¹ : F) * hu_inv3 + hu_inv
  have hu_inv6 : (↑u⁻¹ : F) ^ 6 = 1 := by linear_combination ((↑u⁻¹ : F) ^ 3 + 1) * hu_inv3
  constructor
  · intro h
    have ha4 := congrArg WeierstrassCurve.a₄ h
    have ha6 := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_def, mul_zero, zero_mul, sub_eq_add_neg, hneg, zero_add,
      add_zero, h2, h3] at ha4 ha6
    rw [hu_inv4] at ha4; rw [hu_inv6, one_mul] at ha6
    have ha4' : a₄ = (u : F) * (s * a₃ + s ^ 4) := by
      have hu0 : (u : F) * (a₄ - (u : F) * (s * a₃ + s ^ 4)) = 0 := by
        linear_combination -ha4 + a₄ * hu - a₄ * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left (Units.ne_zero u))
    refine ⟨ha4', ?_⟩
    rw [ha4'] at ha6
    linear_combination ha6 + s ^ 6 * hu + (u * s ^ 3 * t - u * s ^ 6 - s ^ 6) * h2
  · rintro ⟨ha4, ht⟩
    subst ha4
    ext <;> simp only [variableChange_def, mul_zero, zero_mul, sub_eq_add_neg, hneg,
      zero_add, add_zero, h2, h3]
    · linear_combination (↑u⁻¹ : F) ^ 2 * s ^ 2 * h2
    · rw [hu_inv3, one_mul]
    · rw [hu_inv4]
      linear_combination (u : F) * (s * a₃ + s ^ 4) * hu - (u : F) * (s * a₃ + s ^ 4) * h2
    · rw [hu_inv6, one_mul]
      linear_combination ht - s ^ 6 * hu - (u * s ^ 3 * t - u * s ^ 6 - s ^ 6) * h2

private lemma card_orbits_char_two_j_eq_zero (F : Type*) [Field F] [Finite F] [CharP F 2] :
    Nat.card (Quotient (generalizedSliceSetoid F (fun W => W.c₄ = 0))) =
      if Nat.card F % 3 = 1 then 7 else 3 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let G := charTwoJEqZeroSubgroup F
  let Y := { W : WeierstrassCurve F // W.IsCharTwoJEqZeroNF ∧ W.IsElliptic }
  let hAct : ∀ C ∈ G, ∀ W : WeierstrassCurve F,
      W.IsCharTwoJEqZeroNF → (C • W).IsCharTwoJEqZeroNF := fun C hC W hNF => by
    have : W.IsCharTwoJEqZeroNF := hNF
    have h3 : (3 : F) = 1 := by linear_combination h2
    refine ⟨by simp [variableChange_a₁, h2], ?_⟩
    simp [variableChange_a₂, show C.r = C.s ^ 2 from hC, h3]
  let eqOrbits := quotientSliceEquivOrbits (fun W => W.c₄ = 0) IsCharTwoJEqZeroNF G
    (fun W hNF _ => by
      have : W.IsCharTwoJEqZeroNF := hNF
      rw [W.c₄_of_char_two, a₁_of_isCharTwoJEqZeroNF, zero_pow (by decide : 4 ≠ 0)])
    hAct
    (fun W => by
      have ha1 : W.1.a₁ = 0 := by
        have hc := W.2.2; rw [W.1.c₄_of_char_two] at hc
        exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hc
      exact ⟨W.1.toCharTwoJEqZeroNF, W.1.toCharTwoJEqZeroNF_spec ha1⟩)
    (fun W₁ W₂ C hC => by
      have : W₁.1.IsCharTwoJEqZeroNF := W₁.2.1
      have : W₂.1.IsCharTwoJEqZeroNF := W₂.2.1
      have ha2 := congrArg a₂ hC
      simp only [variableChange_a₂, a₁_of_isCharTwoJEqZeroNF, a₂_of_isCharTwoJEqZeroNF,
        mul_zero, sub_zero, zero_add] at ha2
      have h0 : 3 * C.r - C.s ^ 2 = 0 :=
        (mul_eq_zero.mp ha2).resolve_left (pow_ne_zero 2 (Units.ne_zero C.u⁻¹))
      change C.r = C.s ^ 2; linear_combination h0 - C.r * h2)
  let _ := sliceMulAction IsCharTwoJEqZeroNF G hAct
  have := finite_weierstrassCurve (R := F)
  have := finite_variableChange (R := F)
  let _ : Finite G := Subtype.finite
  let _ : Finite Y := Subtype.finite
  let eG : G ≃ Fˣ × F × F :=
    { toFun := fun C => (C.1.u, C.1.s, C.1.t)
      invFun := fun (u, s, t) => ⟨⟨u, s ^ 2, s, t⟩, rfl⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, hr⟩ => Subtype.ext (VariableChange.ext rfl hr.symm rfl rfl)
      right_inv := fun (_, _, _) => rfl }
  let eY : Y ≃ Fˣ × F × F :=
    { toFun := fun W => (Units.mk0 W.1.a₃ (by
        have : W.1.IsCharTwoJEqZeroNF := W.2.1
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.2
        rw [Δ_of_isCharTwoJEqZeroNF_of_char_two] at hd
        exact (pow_ne_zero_iff (by decide : 4 ≠ 0)).mp hd), W.1.a₄, W.1.a₆)
      invFun := fun (u₃, a₄, a₆) => ⟨⟨0, 0, u₃, a₄, a₆⟩, ⟨rfl, rfl⟩,
        (isElliptic_iff_ne_zero _).mpr (by
          have : (⟨0, 0, (u₃ : F), a₄, a₆⟩ : WeierstrassCurve F).IsCharTwoJEqZeroNF := ⟨rfl, rfl⟩
          rw [Δ_of_isCharTwoJEqZeroNF_of_char_two]; exact pow_ne_zero 4 (Units.ne_zero u₃))⟩
      left_inv := fun W => Subtype.ext (by have : W.1.IsCharTwoJEqZeroNF := W.2.1; ext <;> simp)
      right_inv := fun (_, _, _) => Prod.ext (Units.ext rfl) rfl }
  let P2 : (Fˣ × F × F) × (Fˣ × F × F) → Prop := fun ((u, s, t), (u₃, a₄, a₆)) =>
    (⟨u, s ^ 2, s, t⟩ : VariableChange F) • (⟨0, 0, u₃, a₄, a₆⟩ : WeierstrassCurve F) =
      ⟨0, 0, u₃, a₄, a₆⟩
  let eProd : { p : G × Y // p.1 • p.2 = p.2 } ≃
      { q : (Fˣ × F × F) × (Fˣ × F × F) // P2 q } :=
    (eG.prodCongr eY).subtypeEquiv (fun ⟨C, W⟩ => by
      change C • W = W ↔ P2 (eG C, eY W)
      have hsm : C • W = W ↔ C.1 • W.1 = W.1 := Subtype.ext_iff
      have hC1 : C.1 = (eG.symm (eG C)).1 := congrArg Subtype.val (eG.symm_apply_apply C).symm
      have hW1 : W.1 = (eY.symm (eY W)).1 := congrArg Subtype.val (eY.symm_apply_apply W).symm
      rw [hsm, hC1, hW1]; rfl)
  let R2 := { u : Fˣ // (u : F) ^ 2 + u + 1 = 0 }
  let _ : Finite R2 := Subtype.finite
  let _ := Classical.decEq F
  have hmem_of_ne : ∀ {u : Fˣ} {s t : F} {u₃ : Fˣ} {a₄ a₆ : F},
      P2 ((u, s, t), (u₃, a₄, a₆)) → u ≠ 1 → (u : F) ^ 2 + u + 1 = 0 := by
    intro u s t u₃ a₄ a₆ hCW hu1
    have ha3 := congrArg a₃ hCW
    simp only [variableChange_a₃, mul_zero, add_zero] at ha3
    have hu3_inv : (↑u⁻¹ : F) ^ 3 = 1 := by
      have : (↑u⁻¹ : F) ^ 3 * u₃ = u₃ := by linear_combination ha3 - (↑u⁻¹ : F) ^ 3 * t * h2
      exact mul_right_cancel₀ (Units.ne_zero u₃) (this.trans (one_mul _).symm)
    have hu3 : (u : F) ^ 3 = 1 := by
      have hm : (u : F) ^ 3 * (↑u⁻¹ : F) ^ 3 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
      linear_combination hm - (u : F) ^ 3 * hu3_inv
    exact (mul_eq_zero.mp (by linear_combination hu3 :
      ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0)).resolve_left
        (sub_ne_zero.mpr (fun h => hu1 (Units.ext h)))
  let eFix : { q : (Fˣ × F × F) × (Fˣ × F × F) // P2 q } ≃
      (Fin 3 ⊕ Bool × R2) × (Fˣ × F × F) :=
    { toFun := fun ⟨((u, s, t), (u₃, a₄, a₆)), hCW⟩ =>
        if hu1 : u = 1 then
          if hs0 : s = 0 then
            if ht0 : t = 0 then (Sum.inl 0, u₃, a₄, a₆)
            else (Sum.inl 1, Units.mk0 t ht0, a₄, a₆)
          else (Sum.inl 2, Units.mk0 s hs0, t, a₆)
        else
          have hu_mem := hmem_of_ne hCW hu1
          if ht : t = u * s ^ 3 then (Sum.inr (true, ⟨u, hu_mem⟩), u₃, s, a₆)
          else (Sum.inr (false, ⟨u, hu_mem⟩), Units.mk0 (t + u * s ^ 3)
            (fun h => ht (by linear_combination h - (u * s ^ 3) * h2)), s, a₆)
      invFun := fun
        | (Sum.inl 0, u₃, a₄, a₆) => ⟨((1, 0, 0), (u₃, a₄, a₆)), by
          dsimp [P2]; rw [zero_pow (by decide : 2 ≠ 0)]; exact one_smul _ _⟩
        | (Sum.inl 1, u_t, a₄, a₆) => ⟨((1, 0, u_t), (u_t, a₄, a₆)), by
          dsimp [P2]; rw [char_two_one_fixed]
          exact ⟨by simp, by linear_combination (u_t : F) ^ 2 * h2⟩⟩
        | (Sum.inl 2, u_s, t, a₆) =>
          let a₄ := (t ^ 2 + (u_s : F) ^ 3 * t + (u_s : F) ^ 6) / (u_s : F) ^ 2
          ⟨((1, u_s, t), (u_s ^ 3, a₄, a₆)), by
            dsimp [P2]; rw [char_two_one_fixed]
            refine ⟨by linear_combination (u_s : F) ^ 4 * h2, ?_⟩
            have hdiv := mul_div_cancel₀ (t ^ 2 + (u_s : F) ^ 3 * t + (u_s : F) ^ 6)
              (pow_ne_zero 2 (Units.ne_zero u_s))
            linear_combination hdiv + (t ^ 2 + (u_s : F) ^ 3 * t + (u_s : F) ^ 6) * h2⟩
        | (Sum.inr (true, ⟨u, hu⟩), u₃, s, a₆) =>
          ⟨((u, s, u * s ^ 3), (u₃, u * (s * u₃ + s ^ 4), a₆)), by
            dsimp [P2]; rw [char_two_cube_root_fixed hu]
            exact ⟨rfl, mul_eq_zero.mpr (Or.inl (by linear_combination (u : F) * s ^ 3 * h2))⟩⟩
        | (Sum.inr (false, ⟨u, hu⟩), u_c, s, a₆) =>
          ⟨((u, s, u_c + u * s ^ 3), (u_c, u * (s * u_c + s ^ 4), a₆)), by
            dsimp [P2]; rw [char_two_cube_root_fixed hu]
            exact ⟨rfl, by
              linear_combination ((u_c : F) + u * s ^ 3 + u * s ^ 3) *
                ((u_c : F) + u * s ^ 3) * h2⟩⟩
      left_inv := fun ⟨((u, s, t), (u₃, a₄, a₆)), hCW⟩ => by
        dsimp only
        split_ifs with hu1 hs0 ht0 ht
        · subst hu1 hs0 ht0; rfl
        · subst hu1 hs0
          obtain ⟨_, hteq⟩ := (char_two_one_fixed 0 t u₃ a₄ a₆).mp hCW
          have hu3t : u₃ = Units.mk0 t ht0 := Units.ext (by
            have hadd := (mul_eq_zero.mp (by linear_combination hteq :
              t * (t + u₃) = 0)).resolve_left ht0
            simp only [Units.val_mk0]; linear_combination hadd - t * h2)
          subst hu3t; rfl
        · subst hu1
          obtain ⟨hs_eq, ht_eq⟩ := (char_two_one_fixed s t u₃ a₄ a₆).mp hCW
          have hu3s : u₃ = Units.mk0 s hs0 ^ 3 := Units.ext (by
            have hadd := (mul_eq_zero.mp hs_eq).resolve_left hs0
            simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
            linear_combination hadd - s ^ 3 * h2)
          have ha4s : a₄ = (t ^ 2 + (Units.mk0 s hs0 : F) ^ 3 * t +
              (Units.mk0 s hs0 : F) ^ 6) / (Units.mk0 s hs0 : F) ^ 2 := by
            have hs2 := pow_ne_zero 2 hs0
            apply mul_left_cancel₀ hs2
            simp only [Units.val_mk0, mul_div_cancel₀ _ hs2]
            have h3 : (u₃ : F) = s ^ 3 := by
              have hval := congrArg Units.val hu3s
              simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hval
            rw [h3] at ht_eq
            linear_combination ht_eq - (t ^ 2 + t * s ^ 3 + s ^ 6) * h2
          subst hu3s ha4s; rfl
        · obtain ⟨ha4u, _⟩ := (char_two_cube_root_fixed (hmem_of_ne hCW hu1) s t u₃ a₄ a₆).mp hCW
          subst ht ha4u; rfl
        · obtain ⟨ha4u, htu⟩ := (char_two_cube_root_fixed (hmem_of_ne hCW hu1) s t u₃ a₄ a₆).mp hCW
          have hne : t + (u : F) * s ^ 3 ≠ 0 := fun h => ht (by
            linear_combination h - (u : F) * s ^ 3 * h2)
          have hu3u : u₃ = Units.mk0 (t + u * s ^ 3) hne := Units.ext (by
            have h0 := (mul_eq_zero.mp htu).resolve_left hne
            simp only [Units.val_mk0]; linear_combination h0 - (t + (u : F) * s ^ 3) * h2)
          have ht' : (Units.mk0 (t + u * s ^ 3) hne : F) + u * s ^ 3 = t := by
            simp only [Units.val_mk0]; linear_combination (u : F) * s ^ 3 * h2
          have ha4' : (u : F) * (s * (Units.mk0 (t + u * s ^ 3) hne : F) + s ^ 4) = a₄ := by
            rw [ha4u, hu3u]
          refine Subtype.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl ht'))
            (Prod.ext hu3u.symm (Prod.ext ha4' rfl)))
      right_inv := fun
        | (Sum.inl 0, u₃, a₄, a₆) => by simp
        | (Sum.inl 1, u_t, a₄, a₆) => by simp [Units.ne_zero u_t]
        | (Sum.inl 2, u_s, t, a₆) => by simp [Units.ne_zero u_s]
        | (Sum.inr (true, ⟨u, hu⟩), u₃, s, a₆) => by
          have hu1 : u ≠ 1 := fun h => one_ne_zero (α := F) (by
            have h1 : (u : F) = 1 := congrArg Units.val h
            linear_combination hu - (u + 2) * h1 - h2)
          simp [hu1]
        | (Sum.inr (false, ⟨u, hu⟩), u_c, s, a₆) => by
          have hu1 : u ≠ 1 := fun h => one_ne_zero (α := F) (by
            have h1 : (u : F) = 1 := congrArg Units.val h
            linear_combination hu - (u + 2) * h1 - h2)
          have htne : (u_c : F) + (u : F) * s ^ 3 ≠ (u : F) * s ^ 3 := fun h =>
            Units.ne_zero u_c (by linear_combination h)
          simp only [hu1, ↓reduceDIte, htne]
          exact Prod.ext rfl (Prod.ext (Units.ext (by
            dsimp; linear_combination (u : F) * s ^ 3 * h2)) (Prod.ext rfl rfl)) }
  have hR2 : Nat.card R2 = if Nat.card F % 3 = 1 then 2 else 0 := by
    by_cases hmod : Nat.card F % 3 = 1
    · simp only [hmod, ↓reduceIte]
      obtain ⟨ζ, hζ⟩ := (exists_sq_add_self_add_one_iff_mod_three_eq_one F).mpr hmod
      let uζ := cubeRootUnityUnit hζ
      have hζ1 : (uζ : F) = ζ := coe_cubeRootUnityUnit hζ
      have hne : ζ ≠ ζ ^ 2 := fun h => one_ne_zero (α := F)
        (by linear_combination hζ + h - ζ * h2)
      have hζ2_eq : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by
        linear_combination (ζ ^ 2 + ζ + 1) * hζ - (ζ ^ 3 + ζ ^ 2 + ζ) * h2
      let eR2 : R2 ≃ Bool :=
        { toFun := fun u => decide ((u.1 : F) = ζ)
          invFun := fun b => if b then ⟨uζ, by rw [hζ1]; exact hζ⟩
            else ⟨uζ ^ 2, by simp only [Units.val_pow_eq_pow_val, hζ1]; exact hζ2_eq⟩
          left_inv := fun ⟨u, hu⟩ => by
            rcases quad_roots_of_sq_add_self_add_one hζ hu with h1 | h2'
            · simp only [h1, decide_true, ↓reduceIte]
              exact Subtype.ext (Units.ext (by rw [hζ1, h1]))
            · simp only [h2', hne.symm, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Subtype.ext (Units.ext (by
                simp only [Units.val_pow_eq_pow_val, hζ1]; exact h2'.symm))
          right_inv := fun b => by cases b <;> simp [hζ1, hne.symm] }
      rw [Nat.card_congr eR2, card_bool_eq_two]
    · simp only [hmod, ↓reduceIte]
      have : IsEmpty R2 := ⟨fun ⟨u, hu⟩ =>
        hmod ((exists_sq_add_self_add_one_iff_mod_three_eq_one F).mp ⟨u, hu⟩)⟩
      exact Nat.card_of_isEmpty
  have hburn := @card_orbits_mul_card_subgroup G Y _ _ _ _
  have hG : Nat.card G = Nat.card Fˣ * Nat.card F ^ 2 := by
    rw [Nat.card_congr eG, Nat.card_prod, Nat.card_prod]; ring
  rw [hG, Nat.card_congr (eProd.trans eFix), Nat.card_prod, Nat.card_sum, Nat.card_prod,
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin,
    card_bool_eq_two, hR2] at hburn
  have hGpos : 0 < Nat.card Fˣ * Nat.card F ^ 2 :=
    mul_pos (card_pos_units F) (pow_pos (Nat.lt_trans Nat.zero_lt_one (one_lt_card_field F)) 2)
  rw [← Nat.card_congr eqOrbits]
  apply Nat.mul_right_cancel hGpos
  split_ifs at hburn ⊢
  · calc Nat.card (Quotient (MulAction.orbitRel G Y)) * (Nat.card Fˣ * Nat.card F ^ 2) =
        (3 + 2 * 2) * (Nat.card Fˣ * (Nat.card F * Nat.card F)) := hburn
      _ = 7 * (Nat.card Fˣ * Nat.card F ^ 2) := by ring
  · calc Nat.card (Quotient (MulAction.orbitRel G Y)) * (Nat.card Fˣ * Nat.card F ^ 2) =
        (3 + 2 * 0) * (Nat.card Fˣ * (Nat.card F * Nat.card F)) := hburn
      _ = 3 * (Nat.card Fˣ * Nat.card F ^ 2) := by ring

/-- Over a finite field `F` of characteristic `2`, the number of isomorphism classes of
generalized Weierstrass elliptic curves is $2|F| + 5$ if $|F| \equiv 1 \pmod{3}$, and
$2|F| + 1$ otherwise ($|F| \equiv 2 \pmod{3}$). -/
theorem numGeneralizedClasses_char_two (F : Type*) [Field F] [Finite F] [CharP F 2] :
    numGeneralizedClasses F =
      if Nat.card F % 3 = 1 then 2 * Nat.card F + 5 else 2 * Nat.card F + 1 := by
  have := finite_weierstrassCurve (R := F)
  let _ : Finite (Quotient (generalizedSliceSetoid F fun W => W.c₄ ≠ 0)) := Quotient.finite _
  let _ : Finite (Quotient (generalizedSliceSetoid F fun W => W.c₄ = 0)) := Quotient.finite _
  have h1 : 1 ≤ Nat.card F := Nat.one_le_of_lt (one_lt_card_field F)
  rw [numGeneralizedClasses_def, Nat.card_congr (quotientGeneralizedEquivSum F), Nat.card_sum,
    card_orbits_char_two_j_ne_zero F, card_orbits_char_two_j_eq_zero F]
  split_ifs <;> omega

/-- Over a finite field `F` of characteristic `2` with $|F| \equiv 1 \pmod{3}$, the number
of isomorphism classes of generalized Weierstrass elliptic curves is $2|F| + 5$. -/
theorem numGeneralizedClasses_char_two_of_mod_three_eq_one (F : Type*) [Field F] [Finite F]
    [CharP F 2] (hmod : Nat.card F % 3 = 1) :
    numGeneralizedClasses F = 2 * Nat.card F + 5 := by
  rw [numGeneralizedClasses_char_two]
  simp only [hmod, ↓reduceIte]

/-- Over a finite field `F` of characteristic `2` with $|F| \equiv 2 \pmod{3}$, the number
of isomorphism classes of generalized Weierstrass elliptic curves is $2|F| + 1$. -/
theorem numGeneralizedClasses_char_two_of_mod_three_eq_two (F : Type*) [Field F] [Finite F]
    [CharP F 2] (hmod : Nat.card F % 3 = 2) :
    numGeneralizedClasses F = 2 * Nat.card F + 1 := by
  have hne : Nat.card F % 3 ≠ 1 := by omega
  rw [numGeneralizedClasses_char_two]
  simp only [hne, ↓reduceIte]

end CharTwo

end Papers.arxiv_2310_11768

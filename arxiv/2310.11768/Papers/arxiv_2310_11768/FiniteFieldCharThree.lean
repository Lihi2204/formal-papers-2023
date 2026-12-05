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
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Papers.arxiv_2310_11768.FiniteFieldCharTwo

/-!
# Generalized Weierstrass Curves and Classes over Finite Fields of Characteristic 3

This module establishes the curve count $N_g(\mathbb{F}_q) = q^5 - q^4$ and isomorphism class
count $C_g(\mathbb{F}_q)$ for generalized Weierstrass elliptic curves over finite fields of
characteristic $3$, proving the characteristic-$3$ cases of **Theorem `gwt1`** and
**Theorem `igw`** under standard Lean axioms.

## Main declarations

- `numGeneralizedCurves_char_three`: over a finite field `F` of characteristic `3`,
  $N_g(F) = |F|^5 - |F|^4$.
- `isSquare_neg_one_iff_mod_four_eq_one`: over a finite field `F` of characteristic `3`, `-1` is
  a square iff $|F| \equiv 1 \pmod{4}$.
- `numGeneralizedClasses_char_three`, `numGeneralizedClasses_char_three_of_mod_four_eq_one`,
  `numGeneralizedClasses_char_three_of_mod_four_eq_three`: over a finite field `F` of
  characteristic `3`, $C_g(F) = 2|F| + 4$ when $|F| \equiv 1 \pmod{4}$ and $2|F| + 2$ when
  $|F| \equiv 3 \pmod{4}$.

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`):
  - Theorem  (`229-307`): `numGeneralizedCurves_char_three`.
  - Theorem  (`317-320`): `numGeneralizedClasses_char_three`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section CharThree

private lemma card_bool_eq_two : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma isElliptic_iff_ne_zero {F : Type*} [Field F] (W : WeierstrassCurve F) :
    W.IsElliptic ↔ W.Δ ≠ 0 := by rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]

private lemma delta_of_char_three {F : Type*} [Field F] [CharP F 3] (W : WeierstrassCurve F) :
    W.Δ = -W.b₂ ^ 3 * W.a₆ + (-W.b₂ ^ 3 * W.a₃ ^ 2 + W.b₂ ^ 2 * W.b₄ ^ 2 + W.b₄ ^ 3) := by
  rw [W.Δ_of_char_three, W.b_relation_of_char_three, W.b₆_of_char_three]
  linear_combination -3 * W.b₄ ^ 3 * CharP.cast_eq_zero F 3

private def charThreeDeltaRem {F : Type*} [Field F] (a₁ b₂ a₃ a₄ : F) : F :=
  -b₂ ^ 3 * a₃ ^ 2 + b₂ ^ 2 * (-a₄ + a₁ * a₃) ^ 2 + (-a₄ + a₁ * a₃) ^ 3

/-- Over a finite field `F` of characteristic `3`, the number of nonsingular generalized
Weierstrass elliptic curves is $|F|^5 - |F|^4$. -/
theorem numGeneralizedCurves_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    numGeneralizedCurves F = Nat.card F ^ 5 - Nat.card F ^ 4 := by
  classical
  rw [numGeneralizedCurves_def]
  have := finite_weierstrassCurve (R := F)
  let _ : Finite { W : WeierstrassCurve F // W.IsElliptic ∧ W.b₂ = 0 } := Subtype.finite
  let _ : Finite { W : WeierstrassCurve F // W.IsElliptic ∧ W.b₂ ≠ 0 } := Subtype.finite
  let partEquiv : { W : WeierstrassCurve F // W.IsElliptic } ≃
      { W : WeierstrassCurve F // W.IsElliptic ∧ W.b₂ = 0 } ⊕
        { W : WeierstrassCurve F // W.IsElliptic ∧ W.b₂ ≠ 0 } :=
    { toFun := fun W =>
        if hb : W.1.b₂ = 0 then Sum.inl ⟨W.1, W.2, hb⟩ else Sum.inr ⟨W.1, W.2, hb⟩
      invFun := Sum.elim (fun W => ⟨W.1, W.2.1⟩) (fun W => ⟨W.1, W.2.1⟩)
      left_inv := fun W => by dsimp; split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with W | W <;> dsimp
        · simp [W.2.2]
        · simp [W.2.2] }
  let eqZeroEquiv : { W : WeierstrassCurve F // W.IsElliptic ∧ W.b₂ = 0 } ≃
      (F × F × F) × { x : F // x ^ 3 ≠ 0 } :=
    { toFun := fun W => ((W.1.a₁, W.1.a₃, W.1.a₆), ⟨W.1.b₄, by
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.1
        rw [delta_of_char_three, W.2.2] at hd
        simpa using hd⟩)
      invFun := fun ⟨(a₁, a₃, a₆), x⟩ => ⟨⟨a₁, -a₁ ^ 2, a₃, a₁ * a₃ - x.1, a₆⟩,
        ⟨(isElliptic_iff_ne_zero _).mpr (by
          rw [delta_of_char_three]
          have hb2 : (⟨a₁, -a₁ ^ 2, a₃, a₁ * a₃ - x.1, a₆⟩ : WeierstrassCurve F).b₂ = 0 := by
            rw [b₂_of_char_three]; ring
          have hb4 : (⟨a₁, -a₁ ^ 2, a₃, a₁ * a₃ - x.1, a₆⟩ : WeierstrassCurve F).b₄ = x.1 := by
            rw [b₄_of_char_three]; ring
          rw [hb2, hb4]; simpa using x.2), by rw [b₂_of_char_three]; ring⟩⟩
      left_inv := fun W => Subtype.ext (by
        have hb2 := W.2.2; rw [W.1.b₂_of_char_three] at hb2
        ext <;> dsimp
        · linear_combination -hb2
        · rw [W.1.b₄_of_char_three]; ring)
      right_inv := fun ⟨(a₁, a₃, a₆), x⟩ =>
        Prod.ext rfl (Subtype.ext (by dsimp; rw [b₄_of_char_three]; ring)) }
  let neZeroEquiv : { W : WeierstrassCurve F // W.IsElliptic ∧ W.b₂ ≠ 0 } ≃
      Σ t : F × Fˣ × F × F,
        { a₆ : F // (-(t.2.1 : F) ^ 3) * a₆ + charThreeDeltaRem t.1 t.2.1 t.2.2.1 t.2.2.2 ≠ 0 } :=
    { toFun := fun W => ⟨(W.1.a₁, Units.mk0 W.1.b₂ W.2.2, W.1.a₃, W.1.a₄), ⟨W.1.a₆, by
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.1
        rw [delta_of_char_three, W.1.b₄_of_char_three] at hd
        simpa [charThreeDeltaRem] using hd⟩⟩
      invFun := fun ⟨(a₁, u₂, a₃, a₄), ⟨a₆, h⟩⟩ => ⟨⟨a₁, u₂ - a₁ ^ 2, a₃, a₄, a₆⟩,
        ⟨(isElliptic_iff_ne_zero _).mpr (by
          rw [delta_of_char_three]
          have hb2 : (⟨a₁, (u₂ : F) - a₁ ^ 2, a₃, a₄, a₆⟩ : WeierstrassCurve F).b₂ = u₂ := by
            rw [b₂_of_char_three]; ring
          have hb4 : (⟨a₁, (u₂ : F) - a₁ ^ 2, a₃, a₄, a₆⟩ : WeierstrassCurve F).b₄ =
              -a₄ + a₁ * a₃ := b₄_of_char_three _
          rw [hb2, hb4]; simpa [charThreeDeltaRem] using h),
          by rw [b₂_of_char_three]; dsimp; ring_nf; exact Units.ne_zero u₂⟩⟩
      left_inv := fun W => Subtype.ext (by
        ext <;> dsimp
        rw [W.1.b₂_of_char_three]; ring)
      right_inv := fun ⟨(a₁, u₂, a₃, a₄), ⟨a₆, h⟩⟩ => by
        have hb2 : (⟨a₁, (u₂ : F) - a₁ ^ 2, a₃, a₄, a₆⟩ : WeierstrassCurve F).b₂ = u₂ := by
          rw [b₂_of_char_three]; ring
        refine Sigma.ext (Prod.ext rfl (Prod.ext (Units.ext hb2) rfl)) ?_
        refine (Subtype.heq_iff_coe_eq fun x => ?_).mpr rfl
        simp only [Units.val_mk0, hb2] }
  let eqZ := eqZeroEquiv.trans (Equiv.prodCongr (Equiv.refl _) (powNeZeroEquiv (by decide : 3 ≠ 0)))
  let neZ := neZeroEquiv.trans (sigmaCongrUnit fun t =>
    affineUnitEquiv (neg_ne_zero.mpr (pow_ne_zero 3 (Units.ne_zero t.2.1)))
      (charThreeDeltaRem t.1 t.2.1 t.2.2.1 t.2.2.2))
  let _ : Finite ((F × F × F) × Fˣ) := inferInstance
  let _ : Finite ((F × Fˣ × F × F) × Fˣ) := inferInstance
  rw [Nat.card_congr partEquiv, Nat.card_sum, Nat.card_congr eqZ, Nat.card_congr neZ]
  simp only [Nat.card_prod, card_units_field]
  have hring : Nat.card F * (Nat.card F * Nat.card F) * (Nat.card F - 1) +
      Nat.card F * ((Nat.card F - 1) * (Nat.card F * Nat.card F)) * (Nat.card F - 1) =
      (Nat.card F - 1) * Nat.card F ^ 3 + (Nat.card F - 1) ^ 2 * Nat.card F ^ 3 := by ring
  rw [hring]
  exact card_sub_one_mul_cube_add (Nat.card F) (Nat.one_le_of_lt (one_lt_card_field F))

private lemma char_three_card_odd (F : Type*) [Field F] [Finite F] [CharP F 3] :
    Nat.card F % 2 = 1 := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.odd_card_of_char_ne_two (by rw [ringChar.eq F 3]; decide)

/-- Over a finite field `F` of characteristic `3`, `-1` is a square in `F` if and only if
$|F| \equiv 1 \pmod{4}$. -/
theorem isSquare_neg_one_iff_mod_four_eq_one (F : Type*) [Field F] [Finite F] [CharP F 3] :
    IsSquare (-1 : F) ↔ Nat.card F % 4 = 1 := by
  let _ := Fintype.ofFinite F
  have hodd := char_three_card_odd F
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  rw [FiniteField.isSquare_neg_one_iff]
  omega

private def charThreeJNeZeroSubgroup (F : Type*) [Field F] : Subgroup (VariableChange F) where
  carrier := { C | C.r = 0 ∧ C.s = 0 ∧ C.t = 0 }
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := fun h1 h2 => by
    simp only [Set.mem_ofPred_eq, VariableChange.mul_def] at h1 h2 ⊢
    simp [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  inv_mem' := fun h => by
    simp only [Set.mem_ofPred_eq, VariableChange.inv_def] at h ⊢
    simp [h.1, h.2.1, h.2.2]

private lemma card_orbits_char_three_j_ne_zero (F : Type*) [Field F] [Finite F] [CharP F 3] :
    Nat.card (Quotient (generalizedSliceSetoid F (fun W => W.c₄ ≠ 0))) = 2 * (Nat.card F - 1) := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2ne : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination h3 - h)
  let G := charThreeJNeZeroSubgroup F
  let Y := { W : WeierstrassCurve F // W.IsCharThreeJNeZeroNF ∧ W.IsElliptic }
  let hAct : ∀ C ∈ G, ∀ W : WeierstrassCurve F,
      W.IsCharThreeJNeZeroNF → (C • W).IsCharThreeJNeZeroNF := fun C ⟨hr, hs, ht⟩ W hNF => by
    have : W.IsCharThreeJNeZeroNF := hNF
    refine ⟨by simp [variableChange_a₁, hs], by simp [variableChange_a₃, hr, ht],
      by simp [variableChange_a₄, hr, hs, ht]⟩
  let eqOrbits := quotientSliceEquivOrbits (fun W => W.c₄ ≠ 0) IsCharThreeJNeZeroNF G
    (fun W hNF hE => by
      have : W.IsCharThreeJNeZeroNF := hNF
      have : W.IsElliptic := hE
      rw [W.c₄_of_char_three, W.b₂_of_isCharThreeJNeZeroNF_of_char_three]
      have hd := (isElliptic_iff_ne_zero W).mp hE
      rw [W.Δ_of_isCharThreeJNeZeroNF_of_char_three] at hd
      exact pow_ne_zero 2 (fun h => hd (by
        rw [h, zero_pow (by decide : 3 ≠ 0), neg_zero, zero_mul])))
    hAct
    (fun W => ⟨W.1.toCharThreeNF, W.1.toCharThreeNF_spec_of_b₂_ne_zero
      (fun h => W.2.2 (by rw [W.1.c₄_of_char_three, h, zero_pow (by decide : 2 ≠ 0)]))⟩)
    (fun W₁ W₂ C hC => by
      have : W₁.1.IsCharThreeJNeZeroNF := W₁.2.1
      have : W₂.1.IsCharThreeJNeZeroNF := W₂.2.1
      have ha2ne : W₁.1.a₂ ≠ 0 := by
        have hd := (isElliptic_iff_ne_zero W₁.1).mp W₁.2.2
        rw [Δ_of_isCharThreeJNeZeroNF_of_char_three] at hd
        exact fun h => hd (by rw [h, zero_pow (by decide : 3 ≠ 0), neg_zero, zero_mul])
      have hs : C.s = 0 := by
        have e1 := congrArg a₁ hC
        rw [variableChange_a₁, a₁_of_isCharThreeJNeZeroNF, a₁_of_isCharThreeJNeZeroNF,
          zero_add] at e1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left
          (Units.ne_zero C.u⁻¹))).resolve_left h2ne
      have ht : C.t = 0 := by
        have e3 := congrArg a₃ hC
        rw [variableChange_a₃, a₃_of_isCharThreeJNeZeroNF, a₃_of_isCharThreeJNeZeroNF,
          a₁_of_isCharThreeJNeZeroNF, mul_zero, add_zero, zero_add] at e3
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left
          (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)))).resolve_left h2ne
      have hr : C.r = 0 := by
        have e4 := congrArg a₄ hC
        simp only [variableChange_a₄, a₄_of_isCharThreeJNeZeroNF, a₃_of_isCharThreeJNeZeroNF,
          a₁_of_isCharThreeJNeZeroNF, hs, ht, mul_zero, add_zero, sub_zero] at e4
        have h0 := (mul_eq_zero.mp e4).resolve_left (pow_ne_zero 4 (Units.ne_zero C.u⁻¹))
        have h1 : 2 * C.r * W₁.1.a₂ = 0 := by linear_combination h0 - C.r ^ 2 * h3
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ha2ne)).resolve_left h2ne
      exact ⟨hr, hs, ht⟩)
  let _ := sliceMulAction IsCharThreeJNeZeroNF G hAct
  have := finite_weierstrassCurve (R := F)
  have := finite_variableChange (R := F)
  let _ : Finite G := Subtype.finite
  let _ : Finite Y := Subtype.finite
  let eG : G ≃ Fˣ :=
    { toFun := fun C => C.1.u
      invFun := fun u => ⟨⟨u, 0, 0, 0⟩, rfl, rfl, rfl⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, hr, hs, ht⟩ => by dsimp at hr hs ht; subst hr hs ht; rfl
      right_inv := fun _ => rfl }
  let eY : Y ≃ Fˣ × Fˣ :=
    { toFun := fun W =>
        have : W.1.IsCharThreeJNeZeroNF := W.2.1
        have hd : -W.1.a₂ ^ 3 * W.1.a₆ ≠ 0 := by
          have hd' := (isElliptic_iff_ne_zero W.1).mp W.2.2
          rwa [Δ_of_isCharThreeJNeZeroNF_of_char_three] at hd'
        (Units.mk0 W.1.a₂
            (fun h => hd (by rw [h, zero_pow (by decide : 3 ≠ 0), neg_zero, zero_mul])),
          Units.mk0 W.1.a₆ (fun h => hd (by rw [h, mul_zero])))
      invFun := fun (u₂, u₆) => ⟨⟨0, u₂, 0, 0, u₆⟩, ⟨rfl, rfl, rfl⟩,
        (isElliptic_iff_ne_zero _).mpr (by
          have : (⟨0, (u₂ : F), 0, 0, (u₆ : F)⟩ : WeierstrassCurve F).IsCharThreeJNeZeroNF :=
            ⟨rfl, rfl, rfl⟩
          rw [Δ_of_isCharThreeJNeZeroNF_of_char_three]
          exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (Units.ne_zero u₂)))
            (Units.ne_zero u₆))⟩
      left_inv := fun W => Subtype.ext (by have : W.1.IsCharThreeJNeZeroNF := W.2.1; ext <;> simp)
      right_inv := fun (_, _) => Prod.ext (Units.ext rfl) (Units.ext rfl) }
  have hsmul : ∀ (u : Fˣ) (u₂ u₆ : Fˣ),
      eG.symm u • eY.symm (u₂, u₆) = eY.symm (u₂, u₆) ↔ (u : F) ^ 2 = 1 := fun u u₂ u₆ => by
    rw [Subtype.ext_iff]
    constructor
    · intro h
      have ha2 := congrArg WeierstrassCurve.a₂ h
      change (({ u := u, r := 0, s := 0, t := 0 } : VariableChange F) •
        (⟨0, u₂, 0, 0, u₆⟩ : WeierstrassCurve F)).a₂ = u₂ at ha2
      rw [variableChange_a₂] at ha2
      dsimp at ha2
      have hu2_inv : (↑u⁻¹ : F) ^ 2 = 1 := mul_right_cancel₀ (Units.ne_zero u₂)
        (by linear_combination ha2)
      have hm : (u : F) ^ 2 * (↑u⁻¹ : F) ^ 2 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
      linear_combination hm - (u : F) ^ 2 * hu2_inv
    · intro hu2
      have hu2_inv : (↑u⁻¹ : F) ^ 2 = 1 := by
        have hm : (u : F) ^ 2 * (↑u⁻¹ : F) ^ 2 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
        linear_combination hm - (↑u⁻¹ : F) ^ 2 * hu2
      have hu6_inv : (↑u⁻¹ : F) ^ 6 = 1 := by
        calc (↑u⁻¹ : F) ^ 6 = ((↑u⁻¹ : F) ^ 2) ^ 3 := by ring
          _ = 1 := by rw [hu2_inv, one_pow]
      change ({ u := u, r := 0, s := 0, t := 0 } : VariableChange F) •
        (⟨0, u₂, 0, 0, u₆⟩ : WeierstrassCurve F) = ⟨0, u₂, 0, 0, u₆⟩
      ext <;> simp only [variableChange_def, mul_zero, zero_mul, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), hu2_inv, hu6_inv, one_mul]
  have hpm : (-1 : Fˣ) ≠ 1 := fun h => h2ne (by
    have hv := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at hv
    linear_combination -hv)
  let _ := Classical.decEq F
  let eProd : { p : G × Y // p.1 • p.2 = p.2 } ≃
      { q : Fˣ × (Fˣ × Fˣ) // eG.symm q.1 • eY.symm q.2 = eY.symm q.2 } :=
    (eG.prodCongr eY).subtypeEquiv (fun ⟨C, W⟩ => by
      change C • W = W ↔ eG.symm (eG C) • eY.symm (eY W) = eY.symm (eY W)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  let eFix : { q : Fˣ × (Fˣ × Fˣ) // eG.symm q.1 • eY.symm q.2 = eY.symm q.2 } ≃
      Bool × (Fˣ × Fˣ) :=
    { toFun := fun ⟨(u, u₂, u₆), _⟩ => (decide (u = 1), u₂, u₆)
      invFun := fun (b, u₂, u₆) => ⟨((if b then 1 else -1), u₂, u₆), (hsmul _ _ _).mpr (by
        cases b <;> simp)⟩
      left_inv := fun ⟨(u, u₂, u₆), hq⟩ => by
        rcases sq_eq_one_iff.mp ((hsmul u u₂ u₆).mp hq) with hu1 | hum1
        · have hu1' : u = 1 := Units.ext hu1; subst hu1'; simp
        · have hum1' : u = -1 := Units.ext hum1; subst hum1'; simp [hpm]
      right_inv := fun (b, u₂, u₆) => by cases b <;> simp [hpm] }
  have hburn := @card_orbits_mul_card_subgroup G Y _ _ _ _
  rw [Nat.card_congr eG, Nat.card_congr (eProd.trans eFix), Nat.card_prod, Nat.card_prod,
    card_bool_eq_two] at hburn
  rw [← Nat.card_congr eqOrbits, ← card_units_field F]
  apply Nat.mul_right_cancel (card_pos_units F)
  calc Nat.card (Quotient (MulAction.orbitRel G Y)) * Nat.card Fˣ =
      2 * (Nat.card Fˣ * Nat.card Fˣ) := hburn
    _ = 2 * Nat.card Fˣ * Nat.card Fˣ := by ring

private def charThreeJEqZeroSubgroup (F : Type*) [Field F] : Subgroup (VariableChange F) where
  carrier := { C | C.s = 0 ∧ C.t = 0 }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun h1 h2 => by
    simp only [Set.mem_ofPred_eq, VariableChange.mul_def] at h1 h2 ⊢
    simp [h1.1, h1.2, h2.1, h2.2]
  inv_mem' := fun h => by
    simp only [Set.mem_ofPred_eq, VariableChange.inv_def] at h ⊢
    simp [h.1, h.2]

private lemma char_three_pm_one_fixed {F : Type*} [Field F] [CharP F 3]
    {u : Fˣ} (hu : u = 1 ∨ u = -1) (r a₄ a₆ : F) :
    ((⟨u, r, 0, 0⟩ : VariableChange F) • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve F) =
        ⟨0, 0, 0, a₄, a₆⟩) ↔ r * (a₄ + r ^ 2) = 0 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hu_inv : (↑u⁻¹ : F) = 1 ∨ (↑u⁻¹ : F) = -1 := by rcases hu with rfl | rfl <;> simp
  have hu_inv4 : (↑u⁻¹ : F) ^ 4 = 1 := by rcases hu_inv with h | h <;> rw [h] <;> norm_num
  have hu_inv6 : (↑u⁻¹ : F) ^ 6 = 1 := by rcases hu_inv with h | h <;> rw [h] <;> norm_num
  constructor
  · intro h
    have ha6 := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_def, mul_zero, sub_zero, zero_add] at ha6
    rw [hu_inv6, one_mul] at ha6
    linear_combination ha6
  · intro hr
    ext <;> simp only [variableChange_def, mul_zero, sub_zero, zero_add, add_zero]
    · linear_combination ((↑u⁻¹ : F) ^ 2 * r) * h3
    · rw [hu_inv4, one_mul]; linear_combination r ^ 2 * h3
    · rw [hu_inv6, one_mul]; linear_combination hr

private lemma char_three_sq_neg_one_fixed {F : Type*} [Field F] [CharP F 3]
    {u : Fˣ} (hu : (u : F) ^ 2 = -1) (r a₄ a₆ : F) :
    ((⟨u, r, 0, 0⟩ : VariableChange F) • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve F) =
        ⟨0, 0, 0, a₄, a₆⟩) ↔ a₆ = r * a₄ + r ^ 3 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hu_inv2 : (↑u⁻¹ : F) ^ 2 = -1 := by
    have hm : (u : F) ^ 2 * (↑u⁻¹ : F) ^ 2 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination -hm + (↑u⁻¹ : F) ^ 2 * hu
  have hu_inv4 : (↑u⁻¹ : F) ^ 4 = 1 := by linear_combination ((↑u⁻¹ : F) ^ 2 - 1) * hu_inv2
  have hu_inv6 : (↑u⁻¹ : F) ^ 6 = -1 := by
    linear_combination ((↑u⁻¹ : F) ^ 4 - (↑u⁻¹ : F) ^ 2 + 1) * hu_inv2
  constructor
  · intro h
    have ha6 := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_def, mul_zero, sub_zero, zero_add] at ha6
    rw [hu_inv6] at ha6
    linear_combination ha6 + a₆ * h3
  · intro ha6
    ext <;> simp only [variableChange_def, mul_zero, sub_zero, zero_add, add_zero]
    · linear_combination ((↑u⁻¹ : F) ^ 2 * r) * h3
    · rw [hu_inv4, one_mul]; linear_combination r ^ 2 * h3
    · rw [hu_inv6]; linear_combination -2 * ha6 - (r * a₄ + r ^ 3) * h3

private lemma card_orbits_char_three_j_eq_zero (F : Type*) [Field F] [Finite F] [CharP F 3] :
    Nat.card (Quotient (generalizedSliceSetoid F (fun W => W.c₄ = 0))) =
      if Nat.card F % 4 = 1 then 6 else 4 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2ne : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination h3 - h)
  let G := charThreeJEqZeroSubgroup F
  let Y := { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic }
  let hAct : ∀ C ∈ G, ∀ W : WeierstrassCurve F, W.IsShortNF → (C • W).IsShortNF :=
    fun C ⟨hs, ht⟩ W hNF => by
      have : W.IsShortNF := hNF
      refine ⟨by simp [variableChange_a₁, hs],
        by
          simp only [variableChange_a₂, a₁_of_isShortNF, a₂_of_isShortNF, hs, mul_zero,
            sub_zero, zero_add]
          linear_combination ((↑C.u⁻¹ : F) ^ 2 * C.r) * h3,
        by simp [variableChange_a₃, ht]⟩
  let eqOrbits := quotientSliceEquivOrbits (fun W => W.c₄ = 0) IsShortNF G
    (fun W hNF _ => by have : W.IsShortNF := hNF; exact W.c₄_of_isShortNF_of_char_three)
    hAct
    (fun W => ⟨W.1.toCharThreeNF, W.1.toCharThreeNF_spec_of_b₂_eq_zero (by
      have hc := W.2.2; rw [W.1.c₄_of_char_three] at hc
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hc)⟩)
    (fun W₁ W₂ C hC => by
      have : W₁.1.IsShortNF := W₁.2.1
      have : W₂.1.IsShortNF := W₂.2.1
      have hs : C.s = 0 := by
        have e1 := congrArg a₁ hC
        rw [variableChange_a₁, a₁_of_isShortNF, a₁_of_isShortNF, zero_add] at e1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left
          (Units.ne_zero C.u⁻¹))).resolve_left h2ne
      have ht : C.t = 0 := by
        have e3 := congrArg a₃ hC
        rw [variableChange_a₃, a₃_of_isShortNF, a₃_of_isShortNF, a₁_of_isShortNF,
          mul_zero, add_zero, zero_add] at e3
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left
          (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)))).resolve_left h2ne
      exact ⟨hs, ht⟩)
  let _ := sliceMulAction IsShortNF G hAct
  have := finite_weierstrassCurve (R := F)
  have := finite_variableChange (R := F)
  let _ : Finite G := Subtype.finite
  let _ : Finite Y := Subtype.finite
  let eG : G ≃ Fˣ × F :=
    { toFun := fun C => (C.1.u, C.1.r)
      invFun := fun (u, r) => ⟨⟨u, r, 0, 0⟩, rfl, rfl⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, hs, ht⟩ => by dsimp at hs ht; subst hs ht; rfl
      right_inv := fun (_, _) => rfl }
  let eY : Y ≃ Fˣ × F :=
    { toFun := fun W => (Units.mk0 W.1.a₄ (by
        have : W.1.IsShortNF := W.2.1
        have hd := (isElliptic_iff_ne_zero W.1).mp W.2.2
        rw [Δ_of_isShortNF_of_char_three] at hd
        exact fun h => hd (by rw [h, zero_pow (by decide : 3 ≠ 0), neg_zero])), W.1.a₆)
      invFun := fun (u₄, a₆) => ⟨⟨0, 0, 0, u₄, a₆⟩, ⟨rfl, rfl, rfl⟩,
        (isElliptic_iff_ne_zero _).mpr (by
          have : (⟨0, 0, 0, (u₄ : F), a₆⟩ : WeierstrassCurve F).IsShortNF := ⟨rfl, rfl, rfl⟩
          rw [Δ_of_isShortNF_of_char_three]
          exact neg_ne_zero.mpr (pow_ne_zero 3 (Units.ne_zero u₄)))⟩
      left_inv := fun W => Subtype.ext (by have : W.1.IsShortNF := W.2.1; ext <;> simp)
      right_inv := fun (_, _) => Prod.ext (Units.ext rfl) rfl }
  let P3 : (Fˣ × F) × (Fˣ × F) → Prop := fun ((u, r), (u₄, a₆)) =>
    (⟨u, r, 0, 0⟩ : VariableChange F) • (⟨0, 0, 0, u₄, a₆⟩ : WeierstrassCurve F) =
      ⟨0, 0, 0, u₄, a₆⟩
  let eProd : { p : G × Y // p.1 • p.2 = p.2 } ≃ { q : (Fˣ × F) × (Fˣ × F) // P3 q } :=
    (eG.prodCongr eY).subtypeEquiv (fun ⟨C, W⟩ => by
      change C • W = W ↔ P3 (eG C, eY W)
      have hsm : C • W = W ↔ C.1 • W.1 = W.1 := Subtype.ext_iff
      have hC1 : C.1 = (eG.symm (eG C)).1 := congrArg Subtype.val (eG.symm_apply_apply C).symm
      have hW1 : W.1 = (eY.symm (eY W)).1 := congrArg Subtype.val (eY.symm_apply_apply W).symm
      rw [hsm, hC1, hW1]; rfl)
  let R4 := { u : Fˣ // (u : F) ^ 2 = -1 }
  let _ : Finite R4 := Subtype.finite
  let _ := Classical.decEq F
  have hpm : (-1 : Fˣ) ≠ 1 := fun h => h2ne (by
    have hv := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at hv
    linear_combination -hv)
  have hu4_of_P3 : ∀ {u u₄ : Fˣ} {r a₆ : F}, P3 ((u, r), (u₄, a₆)) → (u : F) ^ 4 = 1 := by
    intro u u₄ r a₆ hCW
    have ha4 := congrArg a₄ hCW
    simp only [variableChange_a₄, mul_zero, sub_zero, zero_add] at ha4
    have hu4_inv : (↑u⁻¹ : F) ^ 4 = 1 := by
      have : (↑u⁻¹ : F) ^ 4 * u₄ = u₄ := by
        linear_combination ha4 - (↑u⁻¹ : F) ^ 4 * r ^ 2 * h3
      exact mul_right_cancel₀ (Units.ne_zero u₄) (this.trans (one_mul _).symm)
    have hm : (u : F) ^ 4 * (↑u⁻¹ : F) ^ 4 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination hm - (u : F) ^ 4 * hu4_inv
  have hneg_of_ne : ∀ {u u₄ : Fˣ} {r a₆ : F},
      P3 ((u, r), (u₄, a₆)) → (u : F) ^ 2 ≠ 1 → (u : F) ^ 2 = -1 := by
    intro u u₄ r a₆ hCW husq
    have hfac : ((u : F) ^ 2 - 1) * ((u : F) ^ 2 + 1) = 0 := by
      linear_combination hu4_of_P3 hCW
    linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr husq)
  let eFix : { q : (Fˣ × F) × (Fˣ × F) // P3 q } ≃ ((Bool × Bool) ⊕ R4) × (Fˣ × F) :=
    { toFun := fun ⟨((u, r), (u₄, a₆)), hCW⟩ =>
        if hu_sq : (u : F) ^ 2 = 1 then
          if hr0 : r = 0 then (Sum.inl (decide (u = 1), true), u₄, a₆)
          else (Sum.inl (decide (u = 1), false), Units.mk0 r hr0, a₆)
        else (Sum.inr ⟨u, hneg_of_ne hCW hu_sq⟩, u₄, r)
      invFun := fun
        | (Sum.inl (b, true), u₄, a₆) => ⟨(((if b then 1 else -1), 0), (u₄, a₆)), by
          dsimp [P3]; rw [char_three_pm_one_fixed (by cases b <;> simp)]; simp⟩
        | (Sum.inl (b, false), u_r, a₆) => ⟨(((if b then 1 else -1), u_r), (-u_r ^ 2, a₆)), by
          dsimp [P3]; rw [char_three_pm_one_fixed (by cases b <;> simp)]; simp⟩
        | (Sum.inr ⟨u, hu⟩, u₄, r) => ⟨((u, r), (u₄, r * u₄ + r ^ 3)), by
          dsimp [P3]; exact (char_three_sq_neg_one_fixed hu r u₄ (r * u₄ + r ^ 3)).mpr rfl⟩
      left_inv := fun ⟨((u, r), (u₄, a₆)), hCW⟩ => by
        dsimp only
        by_cases hu_sq : (u : F) ^ 2 = 1
        · by_cases hr0 : r = 0
          · simp only [hu_sq, hr0, ↓reduceDIte]
            subst hr0
            rcases sq_eq_one_iff.mp hu_sq with hu1 | hum1
            · have hu1' : u = 1 := Units.ext hu1; subst hu1'; simp
            · have hum1' : u = -1 := Units.ext hum1; subst hum1'; simp [hpm]
          · simp only [hu_sq, hr0, ↓reduceDIte]
            have hu_or : u = 1 ∨ u = -1 := (sq_eq_one_iff.mp hu_sq).imp Units.ext Units.ext
            have hr_eq := (char_three_pm_one_fixed hu_or r u₄ a₆).mp hCW
            have hu4r : u₄ = -(Units.mk0 r hr0) ^ 2 := Units.ext (by
              have hadd := (mul_eq_zero.mp hr_eq).resolve_left hr0
              simpa using eq_neg_of_add_eq_zero_left hadd)
            rcases hu_or with rfl | rfl <;> (subst hu4r; simp [hpm])
        · simp only [hu_sq, ↓reduceDIte]
          have ha6r := (char_three_sq_neg_one_fixed (hneg_of_ne hCW hu_sq) r u₄ a₆).mp hCW
          subst ha6r; rfl
      right_inv := fun
        | (Sum.inl (b, true), u₄, a₆) => by cases b <;> simp [hpm]
        | (Sum.inl (b, false), u_r, a₆) => by cases b <;> simp [hpm, Units.ne_zero u_r]
        | (Sum.inr ⟨u, hu⟩, u₄, r) => by
          have husq : (u : F) ^ 2 ≠ 1 := fun h => h2ne (by
            have h' : (1 : F) = -1 := h.symm.trans hu
            linear_combination h')
          simp [husq] }
  have hR4 : Nat.card R4 = if Nat.card F % 4 = 1 then 2 else 0 := by
    by_cases hmod : Nat.card F % 4 = 1
    · simp only [hmod, ↓reduceIte]
      obtain ⟨i, hi⟩ := (isSquare_neg_one_iff_mod_four_eq_one F).mpr hmod
      have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
      let ui := unitOfSqEqNegOne hi2
      have hi1 : (ui : F) = i := coe_unitOfSqEqNegOne hi2
      have hine : i ≠ -i := fun h => h2ne (by
        have hi0 : 2 * i = 0 := by linear_combination h
        have hi_z : i = 0 := (mul_eq_zero.mp hi0).resolve_left h2ne
        rw [hi_z, zero_pow (by decide : 2 ≠ 0)] at hi2
        exact absurd (one_ne_zero (α := F) (by linear_combination hi2)) id)
      let eR4 : R4 ≃ Bool :=
        { toFun := fun u => decide ((u.1 : F) = i)
          invFun := fun b => if b then ⟨ui, by rw [hi1]; exact hi2⟩
            else ⟨-ui, by simp only [Units.val_neg, hi1, neg_sq]; exact hi2⟩
          left_inv := fun ⟨u, hu⟩ => by
            rcases mul_eq_zero.mp (by linear_combination hu - hi2 :
                ((u : F) - i) * ((u : F) + i) = 0) with h1 | h2
            · have h1' : (u : F) = i := sub_eq_zero.mp h1
              simp only [h1', decide_true, ↓reduceIte]
              exact Subtype.ext (Units.ext (by rw [hi1, h1']))
            · have h2' : (u : F) = -i := eq_neg_of_add_eq_zero_left h2
              simp only [h2', hine.symm, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Subtype.ext (Units.ext (by simp [hi1, h2']))
          right_inv := fun b => by cases b <;> simp [hi1, hine.symm] }
      rw [Nat.card_congr eR4, card_bool_eq_two]
    · simp only [hmod, ↓reduceIte]
      have hno : ¬ IsSquare (-1 : F) := by rwa [isSquare_neg_one_iff_mod_four_eq_one F]
      have : IsEmpty R4 := ⟨fun ⟨u, hu⟩ => hno ⟨u, by rw [← sq, hu]⟩⟩
      exact Nat.card_of_isEmpty
  have hburn := @card_orbits_mul_card_subgroup G Y _ _ _ _
  rw [Nat.card_congr eG, Nat.card_congr (eProd.trans eFix)] at hburn
  simp only [Nat.card_prod, Nat.card_sum, card_bool_eq_two, hR4] at hburn
  have hGpos : 0 < Nat.card Fˣ * Nat.card F :=
    mul_pos (card_pos_units F) (Nat.lt_trans Nat.zero_lt_one (one_lt_card_field F))
  rw [← Nat.card_congr eqOrbits]
  apply Nat.mul_right_cancel hGpos
  split_ifs at hburn ⊢
  · calc Nat.card (Quotient (MulAction.orbitRel G Y)) * (Nat.card Fˣ * Nat.card F) =
        (2 * 2 + 2) * (Nat.card Fˣ * Nat.card F) := hburn
      _ = 6 * (Nat.card Fˣ * Nat.card F) := by ring
  · calc Nat.card (Quotient (MulAction.orbitRel G Y)) * (Nat.card Fˣ * Nat.card F) =
        (2 * 2 + 0) * (Nat.card Fˣ * Nat.card F) := hburn
      _ = 4 * (Nat.card Fˣ * Nat.card F) := by ring

/-- Over a finite field `F` of characteristic `3`, the number of isomorphism classes of
generalized Weierstrass elliptic curves is $2|F| + 4$ if $|F| \equiv 1 \pmod{4}$, and
$2|F| + 2$ otherwise ($|F| \equiv 3 \pmod{4}$). -/
theorem numGeneralizedClasses_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    numGeneralizedClasses F =
      if Nat.card F % 4 = 1 then 2 * Nat.card F + 4 else 2 * Nat.card F + 2 := by
  have := finite_weierstrassCurve (R := F)
  let _ : Finite (Quotient (generalizedSliceSetoid F fun W => W.c₄ ≠ 0)) := Quotient.finite _
  let _ : Finite (Quotient (generalizedSliceSetoid F fun W => W.c₄ = 0)) := Quotient.finite _
  have h1 : 1 ≤ Nat.card F := Nat.one_le_of_lt (one_lt_card_field F)
  rw [numGeneralizedClasses_def, Nat.card_congr (quotientGeneralizedEquivSum F), Nat.card_sum,
    card_orbits_char_three_j_ne_zero F, card_orbits_char_three_j_eq_zero F]
  split_ifs <;> omega

/-- Over a finite field `F` of characteristic `3` with $|F| \equiv 1 \pmod{4}$, the number
of isomorphism classes of generalized Weierstrass elliptic curves is $2|F| + 4$. -/
theorem numGeneralizedClasses_char_three_of_mod_four_eq_one (F : Type*) [Field F] [Finite F]
    [CharP F 3] (hmod : Nat.card F % 4 = 1) :
    numGeneralizedClasses F = 2 * Nat.card F + 4 := by
  rw [numGeneralizedClasses_char_three]
  simp only [hmod, ↓reduceIte]

/-- Over a finite field `F` of characteristic `3` with $|F| \equiv 3 \pmod{4}$, the number
of isomorphism classes of generalized Weierstrass elliptic curves is $2|F| + 2$. -/
theorem numGeneralizedClasses_char_three_of_mod_four_eq_three (F : Type*) [Field F] [Finite F]
    [CharP F 3] (hmod : Nat.card F % 4 = 3) :
    numGeneralizedClasses F = 2 * Nat.card F + 2 := by
  have hne : Nat.card F % 4 ≠ 1 := by omega
  rw [numGeneralizedClasses_char_three]
  simp only [hne, ↓reduceIte]

end CharThree

end Papers.arxiv_2310_11768

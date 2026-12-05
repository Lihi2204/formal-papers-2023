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

public import Papers.arxiv_2310_11768.FiniteFieldReduced
public import Papers.arxiv_2310_11768.FiniteFieldCharTwo
public import Papers.arxiv_2310_11768.FiniteFieldCharThree
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Generalized Weierstrass Elliptic Curves and Isomorphism Classes over Finite Fields

This module combines the odd-characteristic ($\ne 2, 3$), characteristic-$2$, and
characteristic-$3$ analyses to establish the unified counting formulas for nonsingular generalized
Weierstrass elliptic curves $N_g(\mathbb{F}_q)$, isomorphism orbit sizes, and isomorphism classes
$C_g(\mathbb{F}_q)$ over an arbitrary finite field $\mathbb{F}_q$ under standard Lean axioms.

## Main declarations

- `numGeneralizedCurves_finiteField_of_char_ne_two_ne_three`, `numGeneralizedCurves_finiteField`,
  `numGeneralizedCurves_zmod_prime`: for every finite field `F`, $N_g(F) = |F|^5 - |F|^4$.
- `numGeneralizedCurves_char_two_card`, `numGeneralizedCurves_galoisField_two`,
  `numGeneralizedCurves_zmod_two`, `numGeneralizedCurves_galoisField_two_table`: exact curve
  counts over $\mathbb{F}_{2^m}$ for $1 \le m \le 10$.
- `numIsomGeneralizedCurves_finiteField_eq`: for any elliptic Weierstrass curve `W` over `F`,
  `Nat.card W.autGroup ∣ |F|^4 - |F|^3` and
  `numIsomGeneralizedCurves W = (|F|^4 - |F|^3) / Nat.card W.autGroup`.
- `kroneckerSym_neg_four_eq`, `kroneckerSym_neg_three_eq` and characteristic specializations:
  evaluation of the Kronecker and Jacobi symbols $\left(\frac{-4}{q}\right)$ and
  $\left(\frac{-3}{q}\right)$ across all characteristics.
- `numGeneralizedClasses_finiteField_kronecker`, `numGeneralizedClasses_finiteField_jacobi`,
  `numGeneralizedClasses_zmod_prime`: the unified formula
  $C_g(F) = 2|F| + 3 + \left(\frac{-4}{|F|}\right) + 2\left(\frac{-3}{|F|}\right)$.

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`, Section 3.2):
  - Theorem  (`229-307`): `numGeneralizedCurves_finiteField`,
    `numGeneralizedCurves_finiteField_of_char_ne_two_ne_three`, `numGeneralizedCurves_zmod_prime`.
  - Theorem  (`309-315`): `numIsomGeneralizedCurves_finiteField_eq`.
  - Theorem  (`317-320`): `numGeneralizedClasses_finiteField_kronecker`,
    `numGeneralizedClasses_finiteField_jacobi`,
    `numGeneralizedClasses_finiteField_of_char_ne_two_ne_three`,
    `numGeneralizedClasses_zmod_prime`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section GeneralizedCurvesCount

private noncomputable def shortNFChange {F : Type*} [Field F]
    [Invertible (2 : F)] [Invertible (3 : F)] (a₁ a₂ a₃ : F) : VariableChange F :=
  (⟨a₁, a₂, a₃, 0, 0⟩ : WeierstrassCurve F).toShortNF

private lemma toShortNF_eq_shortNFChange {F : Type*} [Field F]
    [Invertible (2 : F)] [Invertible (3 : F)] (W : WeierstrassCurve F) :
    W.toShortNF = shortNFChange W.a₁ W.a₂ W.a₃ := by
  simp only [shortNFChange, WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF,
    variableChange_a₂]

private lemma inv_shortNFChange_smul_shortCurve_a {F : Type*} [Field F]
    [Invertible (2 : F)] [Invertible (3 : F)] (a₁ a₂ a₃ a b : F) :
    let W' := (shortNFChange a₁ a₂ a₃)⁻¹ • shortCurve a b
    W'.a₁ = a₁ ∧ W'.a₂ = a₂ ∧ W'.a₃ = a₃ := by
  let W₀ : WeierstrassCurve F := ⟨a₁, a₂, a₃, 0, 0⟩
  have hC : shortNFChange a₁ a₂ a₃ = W₀.toShortNF := rfl
  have hshort : (W₀.toShortNF • W₀).IsShortNF := W₀.toShortNF_spec
  have h1 : ((shortNFChange a₁ a₂ a₃)⁻¹ • shortCurve a b).a₁ =
      (W₀.toShortNF⁻¹ • (W₀.toShortNF • W₀)).a₁ := by
    rw [hC]
    simp only [variableChange_a₁, a₁_of_isShortNF]
  have h2 : ((shortNFChange a₁ a₂ a₃)⁻¹ • shortCurve a b).a₂ =
      (W₀.toShortNF⁻¹ • (W₀.toShortNF • W₀)).a₂ := by
    rw [hC]
    simp only [variableChange_a₂, a₁_of_isShortNF, a₂_of_isShortNF]
  have h3 : ((shortNFChange a₁ a₂ a₃)⁻¹ • shortCurve a b).a₃ =
      (W₀.toShortNF⁻¹ • (W₀.toShortNF • W₀)).a₃ := by
    rw [hC]
    simp only [variableChange_a₃, a₁_of_isShortNF, a₃_of_isShortNF]
  rw [inv_smul_smul] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

private noncomputable def generalizedEquivShortProd (F : Type*) [Field F]
    [Invertible (2 : F)] [Invertible (3 : F)] :
    { W : WeierstrassCurve F // W.IsElliptic } ≃
      (F × F × F) × { p : F × F // (shortCurve p.1 p.2).IsElliptic } where
  toFun W :=
    let _ := W.2
    let _ : (W.1.toShortNF • W.1).IsShortNF := W.1.toShortNF_spec
    ((W.1.a₁, W.1.a₂, W.1.a₃),
      ⟨((W.1.toShortNF • W.1).a₄, (W.1.toShortNF • W.1).a₆), by
        rw [shortCurve_a₄_a₆ (W.1.toShortNF • W.1)]
        infer_instance⟩)
  invFun x :=
    let C := shortNFChange x.1.1 x.1.2.1 x.1.2.2
    let _ := x.2.2
    ⟨C⁻¹ • shortCurve x.2.1.1 x.2.1.2, inferInstance⟩
  left_inv W := by
    ext1
    dsimp only
    let _ : (W.1.toShortNF • W.1).IsShortNF := W.1.toShortNF_spec
    rw [← toShortNF_eq_shortNFChange W.1, shortCurve_a₄_a₆ (W.1.toShortNF • W.1),
      inv_smul_smul]
  right_inv x := by
    rcases x with ⟨⟨a₁, a₂, a₃⟩, ⟨⟨a, b⟩, hp⟩⟩
    obtain ⟨h1, h2, h3⟩ := inv_shortNFChange_smul_shortCurve_a a₁ a₂ a₃ a b
    have hto : ((shortNFChange a₁ a₂ a₃)⁻¹ • shortCurve a b).toShortNF =
        shortNFChange a₁ a₂ a₃ := by
      rw [toShortNF_eq_shortNFChange, h1, h2, h3]
    dsimp only at h1 h2 h3 ⊢
    refine Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) (Subtype.ext (Prod.ext ?_ ?_))
    · dsimp only
      rw [hto, smul_inv_smul, shortCurve_a₄]
    · dsimp only
      rw [hto, smul_inv_smul, shortCurve_a₆]

private lemma charP_of_prime_cast_eq_zero {F : Type*} [Field F] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : F) = 0) : CharP F p :=
  ringChar.of_eq (((Nat.dvd_prime hp).mp (ringChar.dvd hp0)).resolve_left
    CharP.ringChar_ne_one)

/-- Over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, the number of nonsingular
generalized Weierstrass elliptic curves is `Nat.card F ^ 5 - Nat.card F ^ 4`. -/
theorem numGeneralizedCurves_finiteField_of_char_ne_two_ne_three (F : Type*) [Field F]
    [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    numGeneralizedCurves F = Nat.card F ^ 5 - Nat.card F ^ 4 := by
  let _ : Invertible (2 : F) := h2.isUnit.invertible
  let _ : Invertible (3 : F) := h3.isUnit.invertible
  rw [numGeneralizedCurves_def, Nat.card_congr (generalizedEquivShortProd F), Nat.card_prod,
    ← numReducedCurves_eq_card_pairs, numReducedCurves_finiteField F h2 h3,
    Nat.card_prod, Nat.card_prod]
  have hmul : Nat.card F * (Nat.card F * Nat.card F) * (Nat.card F ^ 2 - Nat.card F) =
      Nat.card F ^ 3 * (Nat.card F ^ 2 - Nat.card F) := by ring
  rw [hmul, Nat.mul_sub, show Nat.card F ^ 3 * Nat.card F ^ 2 = Nat.card F ^ 5 by ring,
    show Nat.card F ^ 3 * Nat.card F = Nat.card F ^ 4 by ring]

/-- Over any finite field `F`, the number of nonsingular generalized Weierstrass elliptic curves
is `Nat.card F ^ 5 - Nat.card F ^ 4`. -/
theorem numGeneralizedCurves_finiteField (F : Type*) [Field F] [Finite F] :
    numGeneralizedCurves F = Nat.card F ^ 5 - Nat.card F ^ 4 := by
  by_cases h2 : (2 : F) = 0
  · let _ : CharP F 2 := charP_of_prime_cast_eq_zero Nat.prime_two (by exact_mod_cast h2)
    exact numGeneralizedCurves_char_two F
  · by_cases h3 : (3 : F) = 0
    · let _ : CharP F 3 := charP_of_prime_cast_eq_zero Nat.prime_three (by exact_mod_cast h3)
      exact numGeneralizedCurves_char_three F
    · exact numGeneralizedCurves_finiteField_of_char_ne_two_ne_three F h2 h3

/-- Over `ZMod p` for any prime `p`, the number of nonsingular generalized Weierstrass elliptic
curves is `p ^ 5 - p ^ 4`. -/
theorem numGeneralizedCurves_zmod_prime {p : ℕ} (hp : p.Prime) :
    numGeneralizedCurves (ZMod p) = p ^ 5 - p ^ 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [numGeneralizedCurves_finiteField, Nat.card_zmod]

/-- Over a finite field `F` of characteristic `2` and cardinality `2 ^ m`, the number of
nonsingular generalized Weierstrass elliptic curves is `2 ^ (5 * m) - 2 ^ (4 * m)`. -/
theorem numGeneralizedCurves_char_two_card (F : Type*) [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) :
    numGeneralizedCurves F = 2 ^ (5 * m) - 2 ^ (4 * m) := by
  rw [numGeneralizedCurves_char_two, hcard, ← pow_mul, ← pow_mul, mul_comm m 5, mul_comm m 4]

/-- Over `GaloisField 2 m` (`m ≠ 0`), the number of nonsingular generalized Weierstrass elliptic
curves is `2 ^ (5 * m) - 2 ^ (4 * m)`. -/
theorem numGeneralizedCurves_galoisField_two {m : ℕ} (hm : m ≠ 0) :
    numGeneralizedCurves (GaloisField 2 m) = 2 ^ (5 * m) - 2 ^ (4 * m) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact numGeneralizedCurves_char_two_card (GaloisField 2 m) (GaloisField.card 2 m hm)

/-- Over `ZMod 2`, there are exactly `16` nonsingular generalized Weierstrass elliptic curves. -/
theorem numGeneralizedCurves_zmod_two : numGeneralizedCurves (ZMod 2) = 16 := by
  rw [numGeneralizedCurves_zmod_prime Nat.prime_two]
  norm_num

/-- Exact curve counts for nonsingular generalized Weierstrass elliptic curves over
`GaloisField 2 m` for `1 ≤ m ≤ 10`. -/
theorem numGeneralizedCurves_galoisField_two_table :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map fun m ↦ numGeneralizedCurves (GaloisField 2 m)) =
      [16, 768, 28672, 983040, 32505856, 1056964608, 34091302912,
        1095216660480, 35115652612096, 1124800395214848] := by
  simp only [List.map_cons, List.map_nil]
  rw [numGeneralizedCurves_galoisField_two (m := 1) (by decide),
    numGeneralizedCurves_galoisField_two (m := 2) (by decide),
    numGeneralizedCurves_galoisField_two (m := 3) (by decide),
    numGeneralizedCurves_galoisField_two (m := 4) (by decide),
    numGeneralizedCurves_galoisField_two (m := 5) (by decide),
    numGeneralizedCurves_galoisField_two (m := 6) (by decide),
    numGeneralizedCurves_galoisField_two (m := 7) (by decide),
    numGeneralizedCurves_galoisField_two (m := 8) (by decide),
    numGeneralizedCurves_galoisField_two (m := 9) (by decide),
    numGeneralizedCurves_galoisField_two (m := 10) (by decide)]
  norm_num

end GeneralizedCurvesCount

section OrbitSize

/-- Over any finite field `F` and any elliptic Weierstrass curve `W` over `F`,
`numIsomGeneralizedCurves W * Nat.card W.autGroup = Nat.card F ^ 4 - Nat.card F ^ 3`. -/
theorem numIsomGeneralizedCurves_mul_card_autGroup_finiteField (F : Type*) [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    numIsomGeneralizedCurves W * Nat.card W.autGroup = Nat.card F ^ 4 - Nat.card F ^ 3 := by
  have hcard : Nat.card Fˣ * Nat.card F ^ 3 = Nat.card F ^ 4 - Nat.card F ^ 3 := by
    rw [card_units_field, Nat.sub_mul, one_mul, show Nat.card F * Nat.card F ^ 3 =
      Nat.card F ^ 4 by ring]
  simpa only [hcard] using numIsomGeneralizedCurves_mul_card_autGroup W

/-- Over any finite field `F` and any elliptic Weierstrass curve `W` over `F`,
`Nat.card W.autGroup` divides `Nat.card F ^ 4 - Nat.card F ^ 3` and
`numIsomGeneralizedCurves W = (Nat.card F ^ 4 - Nat.card F ^ 3) / Nat.card W.autGroup`. -/
theorem numIsomGeneralizedCurves_finiteField_eq (F : Type*) [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card W.autGroup ∣ Nat.card F ^ 4 - Nat.card F ^ 3 ∧
      numIsomGeneralizedCurves W = (Nat.card F ^ 4 - Nat.card F ^ 3) / Nat.card W.autGroup := by
  have hcard : Nat.card Fˣ * Nat.card F ^ 3 = Nat.card F ^ 4 - Nat.card F ^ 3 := by
    rw [card_units_field, Nat.sub_mul, one_mul, show Nat.card F * Nat.card F ^ 3 =
      Nat.card F ^ 4 by ring]
  simpa only [hcard] using numIsomGeneralizedCurves_eq W

end OrbitSize

section KroneckerAndJacobiSymbols

/-- Evaluation of the Kronecker symbol `(-4 / n)` for any natural number `n`. -/
theorem kroneckerSym_neg_four_eq (n : ℕ) :
    TauCeti.kroneckerSym (-4) n =
      if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  have hmod4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  have h4 : (n : ℤ) % (-4) = ((n % 4 : ℕ) : ℤ) := by
    rw [Int.emod_neg]
    norm_cast
  have hred : TauCeti.kroneckerSym (-4) n = TauCeti.kroneckerSym (-4) ((n % 4 : ℕ) : ℤ) := by
    refine TauCeti.kroneckerSym_mod_right' hmod4 ?_
    rw [h4, Int.emod_neg]
    norm_cast
    rw [Nat.mod_mod]
  rw [hred]
  rcases Nat.mod_lt n (by decide : 0 < 4) with hlt
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have h2 : n % 2 = 0 := by omega
    simp [h, h2, TauCeti.kroneckerSym_zero_right]
  · have h2 : n % 2 ≠ 0 := by omega
    simp [h, h2, TauCeti.kroneckerSym_one_right]
  · have h2 : n % 2 = 0 := by omega
    have hk : TauCeti.kroneckerSym (-4) 2 = 0 := by
      rw [TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
      decide
    simpa [h, h2] using hk
  · have h2 : n % 2 ≠ 0 := by omega
    have hk : TauCeti.kroneckerSym (-4) 3 = -1 := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
        TauCeti.kroneckerSym_eq_jacobiSym (-4) (by decide : Odd 3)]
      norm_num
    simpa [h, h2] using hk

/-- Evaluation of the Kronecker symbol `(-3 / n)` for any natural number `n`. -/
theorem kroneckerSym_neg_three_eq (n : ℕ) :
    TauCeti.kroneckerSym (-3) n =
      if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  have hmod4 : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  have h3 : (n : ℤ) % (-3) = ((n % 3 : ℕ) : ℤ) := by
    rw [Int.emod_neg]
    norm_cast
  have hred : TauCeti.kroneckerSym (-3) n = TauCeti.kroneckerSym (-3) ((n % 3 : ℕ) : ℤ) := by
    refine TauCeti.kroneckerSym_mod_right' hmod4 ?_
    rw [h3, Int.emod_neg]
    norm_cast
    rw [Nat.mod_mod]
  rw [hred]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide : 0 < 3)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h | h | h
  · simp [h, TauCeti.kroneckerSym_zero_right]
  · simp [h, TauCeti.kroneckerSym_one_right]
  · have hk : TauCeti.kroneckerSym (-3) 2 = -1 := by
      rw [TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
      decide
    simpa [h] using hk

private lemma jacobiSym_neg_four_of_odd {n : ℕ} (hn : Odd n) :
    jacobiSym (-4) n = if n % 4 = 1 then 1 else -1 := by
  rw [← TauCeti.kroneckerSym_eq_jacobiSym (-4) hn, kroneckerSym_neg_four_eq]
  have h2 : n % 2 ≠ 0 := by
    rw [Nat.odd_iff.mp hn]
    decide
  simp [h2]

/-- Over a finite field `F` of characteristic `2`, `TauCeti.kroneckerSym (-4) (Nat.card F) = 0`. -/
theorem kroneckerSym_neg_four_char_two (F : Type*) [Field F] [Finite F] [CharP F 2] :
    TauCeti.kroneckerSym (-4) (Nat.card F) = 0 := by
  let _ := Fintype.ofFinite F
  obtain ⟨n, _, hcard⟩ := FiniteField.card F 2
  rw [← Nat.card_eq_fintype_card] at hcard
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, TauCeti.kroneckerSym_pow_right,
    TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
  simp [n.ne_zero]

/-- Over a finite field `F` of characteristic `2`,
`TauCeti.kroneckerSym (-3) (Nat.card F) = if Nat.card F % 3 = 1 then 1 else -1`. -/
theorem kroneckerSym_neg_three_char_two (F : Type*) [Field F] [Finite F] [CharP F 2] :
    TauCeti.kroneckerSym (-3) (Nat.card F) = if Nat.card F % 3 = 1 then 1 else -1 := by
  have hne : Nat.card F % 3 ≠ 0 := char_two_card_mod_three_ne_zero F
  rw [kroneckerSym_neg_three_eq]
  simp [hne]

/-- Over a finite field `F` of characteristic `3`, `TauCeti.kroneckerSym (-3) (Nat.card F) = 0`. -/
theorem kroneckerSym_neg_three_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    TauCeti.kroneckerSym (-3) (Nat.card F) = 0 := by
  let _ := Fintype.ofFinite F
  obtain ⟨n, _, hcard⟩ := FiniteField.card F 3
  rw [← Nat.card_eq_fintype_card] at hcard
  rw [kroneckerSym_neg_three_eq, hcard, Nat.pow_mod]
  have hm : 3 ^ (n : ℕ) % 3 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact dvd_pow_self 3 n.ne_zero
  rw [← Nat.pow_mod, hm]
  simp

/-- Over a finite field `F` of characteristic `3`, `jacobiSym (-3) (Nat.card F) = 0`. -/
theorem jacobiSym_neg_three_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    jacobiSym (-3) (Nat.card F) = 0 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination h3 - h)
  have hodd : Odd (Nat.card F) := Nat.odd_iff.mpr (natCard_mod_two_eq_one F h2)
  rw [← TauCeti.kroneckerSym_eq_jacobiSym (-3) hodd]
  exact kroneckerSym_neg_three_char_three F

/-- Over a finite field `F` with `(2 : F) ≠ 0`,
`TauCeti.kroneckerSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1`. -/
theorem kroneckerSym_neg_four_of_two_ne_zero (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) :
    TauCeti.kroneckerSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1 := by
  have hodd : Nat.card F % 2 ≠ 0 := by rw [natCard_mod_two_eq_one F h2]; decide
  rw [kroneckerSym_neg_four_eq]
  simp [hodd]

/-- Over a finite field `F` with `(2 : F) ≠ 0`,
`jacobiSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1`. -/
theorem jacobiSym_neg_four_of_two_ne_zero (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) :
    jacobiSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1 := by
  have hodd : Odd (Nat.card F) := Nat.odd_iff.mpr (natCard_mod_two_eq_one F h2)
  exact jacobiSym_neg_four_of_odd hodd

/-- Over a finite field `F` of characteristic `3`,
`TauCeti.kroneckerSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1`. -/
theorem kroneckerSym_neg_four_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    TauCeti.kroneckerSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination h3 - h)
  exact kroneckerSym_neg_four_of_two_ne_zero F h2

/-- Over a finite field `F` of characteristic `3`,
`jacobiSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1`. -/
theorem jacobiSym_neg_four_char_three (F : Type*) [Field F] [Finite F] [CharP F 3] :
    jacobiSym (-4) (Nat.card F) = if Nat.card F % 4 = 1 then 1 else -1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination h3 - h)
  exact jacobiSym_neg_four_of_two_ne_zero F h2

/-- Over a finite field `F` with `(3 : F) ≠ 0`,
`TauCeti.kroneckerSym (-3) (Nat.card F) = if Nat.card F % 3 = 1 then 1 else -1`. -/
theorem kroneckerSym_neg_three_of_three_ne_zero (F : Type*) [Field F] [Finite F]
    (h3 : (3 : F) ≠ 0) :
    TauCeti.kroneckerSym (-3) (Nat.card F) = if Nat.card F % 3 = 1 then 1 else -1 := by
  have hnd : Nat.card F % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero (not_three_dvd_natCard F h3)
  rw [kroneckerSym_neg_three_eq]
  simp [hnd]

/-- Over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
`jacobiSym (-3) (Nat.card F) = if Nat.card F % 3 = 1 then 1 else -1`. -/
theorem jacobiSym_neg_three_of_two_ne_zero_of_three_ne_zero (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    jacobiSym (-3) (Nat.card F) = if Nat.card F % 3 = 1 then 1 else -1 := by
  have hodd : Odd (Nat.card F) := Nat.odd_iff.mpr (natCard_mod_two_eq_one F h2)
  rw [← TauCeti.kroneckerSym_eq_jacobiSym (-3) hodd]
  exact kroneckerSym_neg_three_of_three_ne_zero F h3

end KroneckerAndJacobiSymbols

section GeneralizedClassesCount

/-- Over a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, the number of isomorphism
classes of generalized Weierstrass elliptic curves equals `numReducedClasses F`. -/
theorem numGeneralizedClasses_finiteField_of_char_ne_two_ne_three (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    numGeneralizedClasses F = numReducedClasses F :=
  numGeneralizedClasses_eq_numReducedClasses h2.isUnit h3.isUnit

/-- Over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, the number of isomorphism
classes of generalized Weierstrass elliptic curves is given by `Nat.card F % 12`. -/
theorem numGeneralizedClasses_finiteField_of_char_ne_two_ne_three_mod (F : Type*) [Field F]
    [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    numGeneralizedClasses F =
      if Nat.card F % 12 = 1 then 2 * Nat.card F + 6
      else if Nat.card F % 12 = 5 then 2 * Nat.card F + 2
      else if Nat.card F % 12 = 7 then 2 * Nat.card F + 4
      else 2 * Nat.card F := by
  rw [numGeneralizedClasses_finiteField_of_char_ne_two_ne_three F h2 h3]
  exact numReducedClasses_finiteField F h2 h3

/-- Over any finite field `F`, the number of isomorphism classes of generalized Weierstrass
elliptic curves satisfies `(numGeneralizedClasses F : ℤ) =
2 * Nat.card F + 3 + TauCeti.kroneckerSym (-4) (Nat.card F) +
2 * TauCeti.kroneckerSym (-3) (Nat.card F)`. -/
theorem numGeneralizedClasses_finiteField_kronecker (F : Type*) [Field F] [Finite F] :
    (numGeneralizedClasses F : ℤ) =
      2 * Nat.card F + 3 + TauCeti.kroneckerSym (-4) (Nat.card F) +
        2 * TauCeti.kroneckerSym (-3) (Nat.card F) := by
  by_cases h2 : (2 : F) = 0
  · let _ : CharP F 2 := charP_of_prime_cast_eq_zero Nat.prime_two (by exact_mod_cast h2)
    rw [numGeneralizedClasses_char_two F, kroneckerSym_neg_four_char_two F,
      kroneckerSym_neg_three_char_two F]
    split_ifs <;> push_cast <;> ring
  · by_cases h3 : (3 : F) = 0
    · let _ : CharP F 3 := charP_of_prime_cast_eq_zero Nat.prime_three (by exact_mod_cast h3)
      rw [numGeneralizedClasses_char_three F, kroneckerSym_neg_three_char_three F,
        kroneckerSym_neg_four_of_two_ne_zero F h2]
      split_ifs <;> push_cast <;> ring
    · rw [numGeneralizedClasses_finiteField_of_char_ne_two_ne_three_mod F h2 h3,
        kroneckerSym_neg_four_of_two_ne_zero F h2,
        kroneckerSym_neg_three_of_three_ne_zero F h3]
      rcases natCard_mod_twelve_mem F h2 h3 with h12 | h12 | h12 | h12
      · have hm4 : Nat.card F % 4 = 1 := by omega
        have hm3 : Nat.card F % 3 = 1 := by omega
        simp [h12, hm4, hm3]
        ring
      · have hm4 : Nat.card F % 4 = 1 := by omega
        have hm3 : Nat.card F % 3 ≠ 1 := by omega
        simp [h12, hm4, hm3]
        ring
      · have hm4 : Nat.card F % 4 ≠ 1 := by omega
        have hm3 : Nat.card F % 3 = 1 := by omega
        simp [h12, hm4, hm3]
        ring
      · have hm4 : Nat.card F % 4 ≠ 1 := by omega
        have hm3 : Nat.card F % 3 ≠ 1 := by omega
        simp [h12, hm4, hm3]
        ring

/-- Over any odd-characteristic finite field `F` (`(2 : F) ≠ 0`), the number of isomorphism
classes of generalized Weierstrass elliptic curves satisfies `(numGeneralizedClasses F : ℤ) =
2 * Nat.card F + 3 + jacobiSym (-4) (Nat.card F) + 2 * jacobiSym (-3) (Nat.card F)`. -/
theorem numGeneralizedClasses_finiteField_jacobi (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) :
    (numGeneralizedClasses F : ℤ) =
      2 * Nat.card F + 3 + jacobiSym (-4) (Nat.card F) +
        2 * jacobiSym (-3) (Nat.card F) := by
  have hodd : Odd (Nat.card F) := Nat.odd_iff.mpr (natCard_mod_two_eq_one F h2)
  rw [← TauCeti.kroneckerSym_eq_jacobiSym (-4) hodd,
    ← TauCeti.kroneckerSym_eq_jacobiSym (-3) hodd]
  exact numGeneralizedClasses_finiteField_kronecker F

/-- Over `ZMod p` for any prime `p`, the number of isomorphism classes of generalized Weierstrass
elliptic curves satisfies `(numGeneralizedClasses (ZMod p) : ℤ) =
2 * p + 3 + TauCeti.kroneckerSym (-4) p + 2 * TauCeti.kroneckerSym (-3) p`. -/
theorem numGeneralizedClasses_zmod_prime {p : ℕ} (hp : p.Prime) :
    (numGeneralizedClasses (ZMod p) : ℤ) =
      2 * p + 3 + TauCeti.kroneckerSym (-4) p + 2 * TauCeti.kroneckerSym (-3) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_zmod] using numGeneralizedClasses_finiteField_kronecker (ZMod p)

/-- Over `ZMod p` for any odd prime `p`, the number of isomorphism classes of generalized
Weierstrass elliptic curves satisfies `(numGeneralizedClasses (ZMod p) : ℤ) =
2 * p + 3 + jacobiSym (-4) p + 2 * jacobiSym (-3) p`. -/
theorem numGeneralizedClasses_zmod_prime_jacobi {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (numGeneralizedClasses (ZMod p) : ℤ) =
      2 * p + 3 + jacobiSym (-4) p + 2 * jacobiSym (-3) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  simpa only [Nat.card_zmod] using numGeneralizedClasses_finiteField_jacobi (ZMod p) h2

/-- Concrete isomorphism class counts over `ZMod 2`, `ZMod 3`, `ZMod 5`, and `ZMod 7`. -/
theorem numGeneralizedClasses_zmod_examples :
    numGeneralizedClasses (ZMod 2) = 5 ∧ numGeneralizedClasses (ZMod 3) = 8 ∧
      numGeneralizedClasses (ZMod 5) = 12 ∧ numGeneralizedClasses (ZMod 7) = 18 := by
  have h2 : (numGeneralizedClasses (ZMod 2) : ℤ) = 5 := by
    rw [numGeneralizedClasses_zmod_prime Nat.prime_two, kroneckerSym_neg_four_eq,
      kroneckerSym_neg_three_eq]
    norm_num
  have h3 : (numGeneralizedClasses (ZMod 3) : ℤ) = 8 := by
    rw [numGeneralizedClasses_zmod_prime Nat.prime_three, kroneckerSym_neg_four_eq,
      kroneckerSym_neg_three_eq]
    norm_num
  have h5 : (numGeneralizedClasses (ZMod 5) : ℤ) = 12 := by
    rw [numGeneralizedClasses_zmod_prime (by decide : Nat.Prime 5), kroneckerSym_neg_four_eq,
      kroneckerSym_neg_three_eq]
    norm_num
  have h7 : (numGeneralizedClasses (ZMod 7) : ℤ) = 18 := by
    rw [numGeneralizedClasses_zmod_prime (by decide : Nat.Prime 7), kroneckerSym_neg_four_eq,
      kroneckerSym_neg_three_eq]
    norm_num
  exact ⟨by omega, by omega, by omega, by omega⟩

end GeneralizedClassesCount

end Papers.arxiv_2310_11768

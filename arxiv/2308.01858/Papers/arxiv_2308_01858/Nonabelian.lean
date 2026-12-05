module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Bowerman, Nicholas Fleece, Matt
   Insall, "Introducing n-Magic Groups and Characterizing 3-Magic Finitely Generated Abelian
   Groups", arXiv:2308.01858 (v1), https://arxiv.org/abs/2308.01858v1
   (DOI: 10.32037/agta-2025-014). Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2308_01858.PrimePowerFamilies

import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases

/-!
# Sufficient Conditions for Nonabelian `3`-Magic Groups and `C₇ ⋊ C₃`

This module formalizes Section 4 of Danielle Bowerman, Nicholas Fleece, and Matt Insall,
*Introducing `n`-Magic Groups and Characterizing `3`-Magic Finitely Generated Abelian Groups*
(`arXiv:2308.01858v1`), establishing prime-divisor sufficient conditions for arbitrary finite
groups to be `3`-magic and verifying that the nonabelian semidirect product `C₇ ⋊ C₃` (with
faithful action) is `3`-magic despite not satisfying either prime-divisor criterion.

## Main declarations

* `isMagic_three_of_prime_dvd_card`: every finite group whose order is divisible by a prime
  `p ≥ 11` is `3`-magic (Proposition 4.1(1)).
* `isMagic_three_of_odd_prime_sq_dvd_card`: every finite group whose order is divisible by `p ^ 2`
  for an odd prime `p` is `3`-magic (Proposition 4.1(2)).
* `isMagic_three_of_prime_or_odd_prime_sq_dvd_card`: combined statement of Proposition 4.1.
* `mulByFourAut`, `c7c3Action`, `c7c3Action_injective`: canonical faithful action of
  `Multiplicative (ZMod 3)` on `Multiplicative (ZMod 7)` via `a ↦ a ^ 4`.
* `c7c3Square`, `isMagicSquareWith_c7c3Square`, `isMagic_c7c3_canonical`,
  `isMagic_c7c3_of_injective`: explicit `3 × 3` magic square of magic product `1` in `C₇ ⋊ C₃`
  and `3`-magicness for any faithful action `C₃ →* Aut(C₇)` (Example 4.2).
* `not_comm_c7c3`, `card_c7c3`, `not_covered_by_prime_divisor_criteria_21`: verification that
  `C₇ ⋊ C₃` is nonabelian of order `21` and lies outside both hypotheses of Proposition 4.1.

## Source correspondence

* Proposition 4.1: `isMagic_three_of_prime_dvd_card`,
  `isMagic_three_of_odd_prime_sq_dvd_card`, `isMagic_three_of_prime_or_odd_prime_sq_dvd_card`.
* Example 4.2: `c7c3Action`, `c7c3Square`, `isMagicSquareWith_c7c3Square`,
  `isMagic_c7c3_canonical`, `isMagic_c7c3_of_injective`, `not_comm_c7c3`, `card_c7c3`,
  `not_covered_by_prime_divisor_criteria_21`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

/-! ### Proposition 4.1: Prime-divisor sufficient conditions for `3`-magic groups -/

/-- If `G` is a finite group whose order is divisible by a prime `p ≥ 11`, then `G` is
`3`-magic. -/
theorem isMagic_three_of_prime_dvd_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hdvd : p ∣ Nat.card G) :
    IsMagic G 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine isMagic_of_subgroup (Subgroup.zpowers g) ?_
  rw [isMagic_three_iff_nine_le_card_of_isCyclic, Nat.card_zpowers, hg]
  omega

private theorem isMagic_three_of_comm_card_eq_prime_sq {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card H = p ^ 2) :
    IsMagic H 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcomm : IsMulCommutative H := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  let hCG : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm.is_comm.comm }
  exact @isMagic_three_of_odd_card H hCG _ (by rw [hcard]; exact (hp.odd_of_ne_two hp2).pow)
    (by
      rw [hcard]
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      nlinarith)

/-- If `G` is a finite group whose order is divisible by `p ^ 2` for an odd prime `p`, then `G`
is `3`-magic. -/
theorem isMagic_three_of_odd_prime_sq_dvd_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ^ 2 ∣ Nat.card G) :
    IsMagic G 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hcard⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  exact isMagic_of_subgroup H (isMagic_three_of_comm_card_eq_prime_sq hp hp2 hcard)

/-- A finite group `G` is `3`-magic whenever either some prime `p ≥ 11` divides `Nat.card G` or
`p ^ 2` divides `Nat.card G` for some odd prime `p`. -/
theorem isMagic_three_of_prime_or_odd_prime_sq_dvd_card {G : Type*} [Group G] [Finite G]
    (h : (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ Nat.card G) ∨
         (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ Nat.card G)) :
    IsMagic G 3 := by
  rcases h with ⟨p, hp, hp11, hdvd⟩ | ⟨p, hp, hp2, hdvd⟩
  · exact isMagic_three_of_prime_dvd_card hp hp11 hdvd
  · exact isMagic_three_of_odd_prime_sq_dvd_card hp hp2 hdvd

/-! ### Example 4.2: The nonabelian group `C₇ ⋊ C₃` -/

/-- The order-`3` automorphism `x ↦ x ^ 4` of `Multiplicative (ZMod 7)`. -/
def mulByFourAut : MulAut (Multiplicative (ZMod 7)) where
  toFun x := Multiplicative.ofAdd (4 * x.toAdd)
  invFun x := Multiplicative.ofAdd (2 * x.toAdd)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, ← mul_assoc, show (2 : ZMod 7) * 4 = 1 by decide, one_mul]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, ← mul_assoc, show (4 : ZMod 7) * 2 = 1 by decide, one_mul]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, mul_add]

@[simp]
theorem mulByFourAut_apply (x : Multiplicative (ZMod 7)) :
    mulByFourAut x = Multiplicative.ofAdd (4 * x.toAdd) := by
  rfl

private theorem mulByFourAut_pow_three : mulByFourAut ^ 3 = 1 := by
  ext x
  apply Multiplicative.toAdd.injective
  change (4 : ZMod 7) * ((4 : ZMod 7) * ((4 : ZMod 7) * x.toAdd)) = x.toAdd
  rw [← mul_assoc, ← mul_assoc, show (4 : ZMod 7) * 4 * 4 = 1 by decide, one_mul]

private theorem mulByFourAut_pow_mod (m : ℕ) :
    mulByFourAut ^ m = mulByFourAut ^ (m % 3) := by
  conv_lhs =>
    rw [← Nat.div_add_mod m 3, pow_add, pow_mul, mulByFourAut_pow_three, one_pow, one_mul]

/-- Canonical faithful action `Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7))`
sending the generator `b = ofAdd 1` to `x ↦ x ^ 4`. -/
def c7c3Action : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun y := mulByFourAut ^ y.toAdd.val
  map_one' := by simp
  map_mul' y₁ y₂ := by
    simp only [toAdd_mul, ZMod.val_add, ← mulByFourAut_pow_mod, pow_add]

theorem c7c3Action_apply (y : Multiplicative (ZMod 3)) :
    c7c3Action y = mulByFourAut ^ y.toAdd.val := by
  rfl

/-- `c7c3Action` is injective (faithful). -/
theorem c7c3Action_injective : Function.Injective c7c3Action := by
  intro y₁ y₂ hy
  have h1 : (c7c3Action y₁ (Multiplicative.ofAdd 1)).toAdd =
      (c7c3Action y₂ (Multiplicative.ofAdd 1)).toAdd :=
    congrArg (fun f ↦ (f (Multiplicative.ofAdd 1)).toAdd) hy
  have hval : ∀ y : Multiplicative (ZMod 3),
      (c7c3Action y (Multiplicative.ofAdd 1)).toAdd = (4 : ZMod 7) ^ y.toAdd.val := by
    intro y
    rw [c7c3Action_apply]
    induction y.toAdd.val with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, mulByFourAut_apply, toAdd_ofAdd, ih, pow_succ']
  rw [hval y₁, hval y₂] at h1
  have hpow : ∀ a b : Fin 3, (4 : ZMod 7) ^ a.val = (4 : ZMod 7) ^ b.val → a = b := by
    decide
  have hfin : (⟨y₁.toAdd.val, y₁.toAdd.isLt⟩ : Fin 3) = ⟨y₂.toAdd.val, y₂.toAdd.isLt⟩ :=
    hpow _ _ h1
  exact Multiplicative.toAdd.injective (ZMod.val_injective 3 (congrArg Fin.val hfin))

/-- The generator `a` of order `7` in
`Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)`. -/
def c7c3A : Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3) :=
  SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- The generator `b` of order `3` in
`Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)`. -/
def c7c3B : Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3) :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem c7c3A_pow_seven : c7c3A ^ 7 = 1 := by decide

theorem c7c3B_pow_three : c7c3B ^ 3 = 1 := by decide

theorem c7c3_conj_rel : c7c3B * c7c3A * c7c3B⁻¹ = c7c3A ^ 4 := by decide

/-- The explicit `3 × 3` magic square in `C₇ ⋊ C₃` from Example 4.2 with rows `(a, a b, a³ b²)`,
`(a² b², 1, a⁶ b)`, and `(a² b, a⁵ b², a⁶)`. -/
def c7c3Square :
    Matrix (Fin 3) (Fin 3)
      (Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)) :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => c7c3A
    | 0, 1 => c7c3A * c7c3B
    | 0, _ => c7c3A ^ 3 * c7c3B ^ 2
    | 1, 0 => c7c3A ^ 2 * c7c3B ^ 2
    | 1, 1 => 1
    | 1, _ => c7c3A ^ 6 * c7c3B
    | _, 0 => c7c3A ^ 2 * c7c3B
    | _, 1 => c7c3A ^ 5 * c7c3B ^ 2
    | _, _ => c7c3A ^ 6

private def c7c3Coords (i j : Fin 3) : ZMod 7 × ZMod 3 :=
  match i.val, j.val with
  | 0, 0 => (1, 0)
  | 0, 1 => (1, 1)
  | 0, _ => (3, 2)
  | 1, 0 => (2, 2)
  | 1, 1 => (0, 0)
  | 1, _ => (6, 1)
  | _, 0 => (2, 1)
  | _, 1 => (5, 2)
  | _, _ => (6, 0)

private theorem c7c3Coords_injective : Function.Injective (Function.uncurry c7c3Coords) := by
  decide

private theorem c7c3Square_coords :
    ∀ i j : Fin 3, ((c7c3Square i j).left.toAdd, (c7c3Square i j).right.toAdd) =
      c7c3Coords i j := by
  decide

/-- `c7c3Square` is a `3 × 3` magic square in `C₇ ⋊ C₃` with magic product `1`. -/
theorem isMagicSquareWith_c7c3Square : IsMagicSquareWith c7c3Square 1 := by
  rw [isMagicSquareWith_three_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    apply c7c3Coords_injective
    simp only [Function.uncurry, ← c7c3Square_coords]
    exact Prod.ext (congrArg (fun z ↦ z.left.toAdd) hpq)
      (congrArg (fun z ↦ z.right.toAdd) hpq)
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide
  · decide
  · decide

/-- The canonical semidirect product `Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)`
is `3`-magic. -/
theorem isMagic_c7c3_canonical :
    IsMagic (Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)) 3 :=
  (isMagic_def _ 3).mpr ⟨c7c3Square, isMagicSquareWith_c7c3Square.isMagicSquare⟩

private theorem mulAut_zmod_seven_eq_mul (σ : MulAut (Multiplicative (ZMod 7)))
    (x : Multiplicative (ZMod 7)) :
    (σ x).toAdd = (σ (Multiplicative.ofAdd 1)).toAdd * x.toAdd := by
  have hx : x = (Multiplicative.ofAdd 1) ^ x.toAdd.val := by
    apply Multiplicative.toAdd.injective
    simp
  conv_lhs => rw [hx, map_pow]
  simp [mul_comm]

private theorem mulAut_zmod_seven_ext {σ₁ σ₂ : MulAut (Multiplicative (ZMod 7))}
    (h : ∀ x : Multiplicative (ZMod 7), (σ₁ x).toAdd = (σ₂ x).toAdd) :
    σ₁ = σ₂ :=
  MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (h x)

private theorem zmod_seven_cube_eq_one_cases :
    ∀ c : ZMod 7, c ^ 3 = 1 → c ≠ 1 → c = 4 ∨ c = 2 := by
  decide

private theorem zmod_three_neg_val :
    ∀ a : ZMod 3, (-a).val = (3 - a.val) % 3 := by
  decide

/-- For any faithful homomorphism `φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7))`,
the semidirect product `Multiplicative (ZMod 7) ⋊[φ] Multiplicative (ZMod 3)` is `3`-magic. -/
theorem isMagic_c7c3_of_injective
    (φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)))
    (hφ : Function.Injective φ) :
    IsMagic (Multiplicative (ZMod 7) ⋊[φ] Multiplicative (ZMod 3)) 3 := by
  let g3 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let σ : MulAut (Multiplicative (ZMod 7)) := φ g3
  let c : ZMod 7 := (σ (Multiplicative.ofAdd 1)).toAdd
  have hg3_cube : g3 ^ 3 = 1 := by decide
  have hσ_cube : σ ^ 3 = 1 := by
    rw [← map_pow, hg3_cube, map_one]
  have hc_cube : c ^ 3 = 1 := by
    have h1 := congrArg (fun f ↦ (f (Multiplicative.ofAdd 1)).toAdd) hσ_cube
    have hpow : ∀ n : ℕ, ((σ ^ n) (Multiplicative.ofAdd 1)).toAdd = c ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, mulAut_zmod_seven_eq_mul, ih, pow_succ']
    simpa [hpow] using h1
  have hc_ne : c ≠ 1 := by
    intro hc1
    have hσ1 : σ = 1 := mulAut_zmod_seven_ext fun x ↦ by
      rw [mulAut_zmod_seven_eq_mul]
      change c * x.toAdd = x.toAdd
      rw [hc1, one_mul]
    have hg3_eq : g3 = 1 := hφ (hσ1.trans (map_one φ).symm)
    exact absurd hg3_eq (by decide)
  have hσ_eq : ∀ y : Multiplicative (ZMod 3), φ y = σ ^ y.toAdd.val := by
    intro y
    have hy : y = g3 ^ y.toAdd.val := by
      apply Multiplicative.toAdd.injective
      simp [g3]
    conv_lhs => rw [hy, map_pow]
  rcases zmod_seven_cube_eq_one_cases c hc_cube hc_ne with hc4 | hc2
  · have hσ_four : σ = mulByFourAut := mulAut_zmod_seven_ext fun x ↦ by
      rw [mulAut_zmod_seven_eq_mul]
      change c * x.toAdd = 4 * x.toAdd
      rw [hc4]
    have hφ_eq : φ = c7c3Action := DFunLike.ext _ _ fun y ↦ by
      rw [hσ_eq y, hσ_four, c7c3Action_apply]
    subst hφ_eq
    exact isMagic_c7c3_canonical
  · have hσ_inv : σ⁻¹ = mulByFourAut := by
      apply inv_eq_of_mul_eq_one_right
      refine mulAut_zmod_seven_ext fun x ↦ ?_
      rw [MulAut.mul_apply, mulAut_zmod_seven_eq_mul, mulByFourAut_apply, toAdd_ofAdd]
      change c * (4 * x.toAdd) = x.toAdd
      rw [hc2, ← mul_assoc, show (2 : ZMod 7) * 4 = 1 by decide, one_mul]
    have hφ_eq : ∀ y : Multiplicative (ZMod 3), φ y⁻¹ = c7c3Action y := by
      intro y
      rw [hσ_eq y⁻¹, c7c3Action_apply, ← hσ_inv]
      have hy_val : y⁻¹.toAdd.val = (3 - y.toAdd.val) % 3 := by
        simpa using zmod_three_neg_val y.toAdd
      have hpow_inv : σ ^ ((3 - y.toAdd.val) % 3) = (σ⁻¹) ^ y.toAdd.val := by
        have hlt : y.toAdd.val < 3 := y.toAdd.isLt
        have h0 : y.toAdd.val = 0 ∨ y.toAdd.val = 1 ∨ y.toAdd.val = 2 := by omega
        rcases h0 with h | h | h <;> rw [h]
        · simp
        · norm_num
          exact eq_inv_of_mul_eq_one_right
            (by simpa [pow_succ, pow_zero, mul_assoc] using hσ_cube)
        · norm_num
          exact eq_inv_of_mul_eq_one_right
            (by simpa [pow_succ, pow_zero, mul_assoc] using hσ_cube)
      rw [hy_val, hpow_inv]
    let e : (Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)) ≃*
        (Multiplicative (ZMod 7) ⋊[φ] Multiplicative (ZMod 3)) :=
      { toFun := fun z ↦ ⟨z.left, z.right⁻¹⟩
        invFun := fun z ↦ ⟨z.left, z.right⁻¹⟩
        left_inv := fun z ↦ by simp
        right_inv := fun z ↦ by simp
        map_mul' := fun z₁ z₂ ↦ by
          ext
          · simp [hφ_eq z₁.right]
          · simp [mul_comm] }
    exact isMagic_c7c3_canonical.of_mulEquiv e

/-- `Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)` is nonabelian. -/
theorem not_comm_c7c3 :
    ¬ ∀ x y : Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3), x * y = y * x := by
  intro hcomm
  exact absurd (hcomm c7c3A c7c3B) (by decide)

/-- The semidirect product `Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)` has
cardinality `21`. -/
theorem card_c7c3 :
    Nat.card (Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)) = 21 := by
  let e : (Multiplicative (ZMod 7) ⋊[c7c3Action] Multiplicative (ZMod 3)) ≃
      Multiplicative (ZMod 7) × Multiplicative (ZMod 3) :=
    { toFun := fun z ↦ (z.left, z.right)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun z ↦ by ext <;> rfl
      right_inv := fun p ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod,
    Nat.card_congr (Multiplicative.toAdd (α := ZMod 7)), Nat.card_zmod,
    Nat.card_congr (Multiplicative.toAdd (α := ZMod 3)), Nat.card_zmod]

/-- Neither sufficient condition of Proposition 4.1 (`∃ p ≥ 11, p.Prime ∧ p ∣ 21` or
`∃ p ≠ 2, p.Prime ∧ p ^ 2 ∣ 21`) holds for `n = 21`. -/
theorem not_covered_by_prime_divisor_criteria_21 :
    ¬ ((∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ 21) ∨
       (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ 21)) := by
  rintro (⟨p, hp, hp11, hdvd⟩ | ⟨p, hp, _, hdvd⟩)
  · have hle : p ≤ 21 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p <;> contradiction
  · have hle : p ^ 2 ≤ 21 := Nat.le_of_dvd (by decide) hdvd
    have hp2 : p ≤ 4 := by nlinarith
    interval_cases p <;> contradiction

end Papers.arxiv_2308_01858

end

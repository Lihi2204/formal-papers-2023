module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2305_11249.WeightedCayley
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Characters and Character Sums on Powers of Cyclic Groups

Formalization of the Section 4 zero-coordinate weight setup
(`\label{section.binomial_Cayley_graphs_on_Zm^n}`), Section 4.1
(`\label{section.characters_Zm^n}`, Lemma 4.2), and the generating-function and fixed-weight
character-sum identities of Section 4.2 (Lemmas 4.3–4.4 and the algebraic core of Theorem 4.5) of
Bernat Bassols-Cornudella and Francesco Viganò, *Binomial Cayley Graphs and Applications to
Dynamics on Finite Spaces* (`accepted_arxiv.tex`), over Mathlib,
`TauCeti`, and `Papers.«arxiv-2305.11249».WeightedCayley`.

The binomial Cayley eigenvalues, bounds, graph Laplacian, eigenspace multiplicities, kernel
dimensions, and ranks appear in `Papers.«arxiv-2305.11249».CyclicPowerSpectrum`; Section 4.3 and
Remark 4.1 appear in `Papers.«arxiv-2305.11249».CyclicPowerRep`.

## Main declarations

- `zeroCoordWeight`, `instIsNormalWeightZeroCoordWeight`: zero-coordinate normal weight on
  `Multiplicative (Fin n → ZMod m)`.
- `zeta`, `cyclicChar`, `zmodEquivDual`, `sum_erase_zero_cyclicChar`, `cyclicPowerChar`,
  `cyclicPowerEquivDual`, `cyclicPowerRep`: primitive roots of unity, dual groups, punctured
  character sums, and irreducible 1-dimensional representations.
- `sum_alternating_choose_mul_choose`, `sum_powersetCard_pow_inter_card`,
  `sum_character_cyclicPowerRep_zeroCoordWeight_eq`, `sum_binomial_character_eval`,
  `card_zeroCoordWeight_eq`, `card_fin_zmod_zeroCoordWeight_eq`: generating-function, fixed-weight
  character-sum, and weight-slice counting identities.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 4 setup (lines 534–540): `zeroCoordWeight`, `zeroCoordWeight_inv`,
    `instIsNormalWeightZeroCoordWeight`, `card_zeroCoordWeight_eq`.
  - Section 4.1 & Lemma 4.2 (`\label{lemma.sum_chi_only_one_Zm^n}`, lines 559–583): `zeta`,
    `isPrimitiveRoot_zeta`, `cyclicChar`, `zmodEquivDual`, `sum_erase_zero_cyclicChar`,
    `cyclicPowerChar`, `cyclicPowerEquivDual`, `cyclicPowerRep`,
    `pairwise_isEmpty_equiv_cyclicPowerRep`, `card_fin_zmod_eq_card_conjClasses`.
  - Section 4.2 Lemmas 4.3–4.4 (`\label{lemma.generating_functions}`,
    `\label{lemma.chi_y_sum_x_m-1_-1}`, lines 587–678): `sum_alternating_choose_mul_choose`,
    `sum_powersetCard_pow_inter_card`, `sum_character_cyclicPowerRep_zeroCoordWeight_eq`,
    `sum_binomial_character_eval`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2305_11249

open RepresentationTheory

/-! ### 1. Zero-Coordinate Weight on Powers of Cyclic Groups -/

section ZeroCoordWeight

/-- The number of zero coordinates of `x : Multiplicative (Fin n → ZMod m)`. -/
def zeroCoordWeight (n m : ℕ) (x : Multiplicative (Fin n → ZMod m)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Multiplicative.toAdd x i = 0).card

theorem zeroCoordWeight_def (n m : ℕ) (x : Multiplicative (Fin n → ZMod m)) :
    zeroCoordWeight n m x =
      (Finset.univ.filter fun i : Fin n ↦ Multiplicative.toAdd x i = 0).card :=
  (rfl)

/-- The zero-coordinate weight of any `x : Multiplicative (Fin n → ZMod m)` is at most `n`. -/
theorem zeroCoordWeight_le (n m : ℕ) (x : Multiplicative (Fin n → ZMod m)) :
    zeroCoordWeight n m x ≤ n := by
  simpa [zeroCoordWeight_def] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ Multiplicative.toAdd x i = 0)

@[simp, grind =]
theorem zeroCoordWeight_one (n m : ℕ) : zeroCoordWeight n m 1 = n := by
  simp [zeroCoordWeight_def]

@[grind =]
theorem zeroCoordWeight_ofAdd_zero (n m : ℕ) :
    zeroCoordWeight n m (Multiplicative.ofAdd (0 : Fin n → ZMod m)) = n := by
  simp [zeroCoordWeight_def]

@[simp, grind =]
theorem zeroCoordWeight_inv (n m : ℕ) (x : Multiplicative (Fin n → ZMod m)) :
    zeroCoordWeight n m x⁻¹ = zeroCoordWeight n m x := by
  simp only [zeroCoordWeight_def, toAdd_inv, Pi.neg_apply, neg_eq_zero]

/-- `zeroCoordWeight n m` is a normal weight on the abelian group
`Multiplicative (Fin n → ZMod m)`. -/
instance instIsNormalWeightZeroCoordWeight (n m : ℕ) :
    IsNormalWeight (zeroCoordWeight n m) where
  inv_eq := zeroCoordWeight_inv n m
  conj_eq s t := by rw [mul_comm t s, mul_inv_cancel_right]

/-- When `2 ≤ m`, the all-ones vector has zero-coordinate weight `0`. -/
theorem zeroCoordWeight_ofAdd_one {n m : ℕ} (hm : 2 ≤ m) :
    zeroCoordWeight n m (Multiplicative.ofAdd (fun _ : Fin n ↦ (1 : ZMod m))) = 0 := by
  have _ : Fact (1 < m) := ⟨by omega⟩
  simp [zeroCoordWeight_def, one_ne_zero]

end ZeroCoordWeight

/-! ### 2. Primitive Roots of Unity, Dual Groups, and Character Sums -/

section CharactersCyclicPower

/-- The canonical primitive `m`-th root of unity $\zeta_m = \exp(2\pi i / m) \in \mathbb{C}$. -/
noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

theorem zeta_def (m : ℕ) : zeta m = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := (rfl)

/-- For `[NeZero m]`, `zeta m` is a primitive `m`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zeta (m : ℕ) [NeZero m] : IsPrimitiveRoot (zeta m) m :=
  Complex.isPrimitiveRoot_exp m (NeZero.ne m)

@[simp]
theorem zeta_pow_self (m : ℕ) [NeZero m] : (zeta m) ^ m = 1 :=
  (isPrimitiveRoot_zeta m).pow_eq_one

theorem zeta_ne_zero (m : ℕ) : zeta m ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zeta_pow_mod (m : ℕ) [NeZero m] (a : ℕ) : (zeta m) ^ (a % m) = (zeta m) ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, zeta_pow_self, one_pow, one_mul]

private lemma zeta_pow_mul_val_add (m : ℕ) (y x₁ x₂ : ZMod m) :
    (zeta m) ^ (y.val * (x₁ + x₂).val) =
      (zeta m) ^ (y.val * x₁.val) * (zeta m) ^ (y.val * x₂.val) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [zeta_def]
  · let _ : NeZero m := ⟨hm⟩
    rw [← pow_add, ← mul_add, ZMod.val_add]
    have hmod : y.val * ((x₁.val + x₂.val) % m) % m = y.val * (x₁.val + x₂.val) % m := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← zeta_pow_mod m (y.val * ((x₁.val + x₂.val) % m)), hmod, zeta_pow_mod]

private lemma zeta_pow_add_val_mul (m : ℕ) (y₁ y₂ x : ZMod m) :
    (zeta m) ^ ((y₁ + y₂).val * x.val) =
      (zeta m) ^ (y₁.val * x.val) * (zeta m) ^ (y₂.val * x.val) := by
  simpa [mul_comm] using zeta_pow_mul_val_add m x y₁ y₂

/-- Single-coordinate linear character $\chi^y(x) = \zeta_m^{y \cdot x}$ of
`Multiplicative (ZMod m)`. -/
noncomputable def cyclicChar (m : ℕ) (y : ZMod m) : Multiplicative (ZMod m) →* ℂˣ where
  toFun x := Units.mk0 ((zeta m) ^ (y.val * (Multiplicative.toAdd x).val))
    (pow_ne_zero _ (zeta_ne_zero m))
  map_one' := by apply Units.ext; simp
  map_mul' x₁ x₂ := by
    apply Units.ext
    simpa [toAdd_mul] using zeta_pow_mul_val_add m y (Multiplicative.toAdd x₁)
      (Multiplicative.toAdd x₂)

@[simp, grind =]
theorem cyclicChar_apply (m : ℕ) (y x : ZMod m) :
    (cyclicChar m y (Multiplicative.ofAdd x) : ℂ) = (zeta m) ^ (y.val * x.val) := (rfl)

@[simp]
theorem cyclicChar_zero (m : ℕ) : cyclicChar m 0 = 1 := by
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  simp [cyclicChar]

theorem cyclicChar_add (m : ℕ) (y₁ y₂ : ZMod m) :
    cyclicChar m (y₁ + y₂) = cyclicChar m y₁ * cyclicChar m y₂ := by
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  exact zeta_pow_add_val_mul m y₁ y₂ (Multiplicative.toAdd x)

/-- Group isomorphism `Multiplicative (ZMod m) ≃* (Multiplicative (ZMod m) →* ℂˣ)` between
`ZMod m` and its dual group induced by `zeta m`. -/
noncomputable def zmodEquivDual (m : ℕ) [NeZero m] :
    Multiplicative (ZMod m) ≃* (Multiplicative (ZMod m) →* ℂˣ) :=
  MulEquiv.ofBijective
    ({ toFun := fun y ↦ cyclicChar m (Multiplicative.toAdd y)
       map_one' := by simp
       map_mul' := fun y₁ y₂ ↦ by simpa [toAdd_mul] using cyclicChar_add m _ _ } :
      Multiplicative (ZMod m) →* (Multiplicative (ZMod m) →* ℂˣ))
    (by
      constructor
      · intro y₁ y₂ h
        apply Multiplicative.toAdd.injective
        rcases eq_or_ne m 1 with rfl | hm1
        · exact Subsingleton.elim _ _
        · have _ : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
          have hsub : cyclicChar m (Multiplicative.toAdd y₁ - Multiplicative.toAdd y₂) = 1 := by
            have hadd := cyclicChar_add m (Multiplicative.toAdd y₁ - Multiplicative.toAdd y₂)
              (Multiplicative.toAdd y₂)
            rw [sub_add_cancel] at hadd
            have h' : cyclicChar m (Multiplicative.toAdd y₁) =
                cyclicChar m (Multiplicative.toAdd y₂) := h
            rw [h'] at hadd
            exact mul_right_cancel (hadd.symm.trans (one_mul _).symm)
          have heval := congrArg (fun f : Multiplicative (ZMod m) →* ℂˣ ↦
            (f (Multiplicative.ofAdd (1 : ZMod m)) : ℂ)) hsub
          simp only [cyclicChar_apply, ZMod.val_one, mul_one, MonoidHom.one_apply,
            Units.val_one] at heval
          have hdvd : m ∣ (Multiplicative.toAdd y₁ - Multiplicative.toAdd y₂).val :=
            ((isPrimitiveRoot_zeta m).pow_eq_one_iff_dvd _).mp heval
          have hzero : (Multiplicative.toAdd y₁ - Multiplicative.toAdd y₂).val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
          exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hzero)
      · intro χ
        let w : ℂ := (χ (Multiplicative.ofAdd (1 : ZMod m)) : ℂ)
        have hpow : w ^ m = 1 := by
          have h1 : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
            change Multiplicative.ofAdd (m • (1 : ZMod m)) = Multiplicative.ofAdd 0
            simp
          have h2 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (map_pow χ (Multiplicative.ofAdd 1) m)
          rw [h1, map_one, Units.val_one, Units.val_pow_eq_pow_val] at h2
          exact h2.symm
        obtain ⟨i, him, hi⟩ := (isPrimitiveRoot_zeta m).eq_pow_of_pow_eq_one hpow
        refine ⟨Multiplicative.ofAdd (i : ZMod m), MonoidHom.ext fun x ↦ Units.ext ?_⟩
        change (cyclicChar m (i : ZMod m) x : ℂ) = (χ x : ℂ)
        have hx : x = (Multiplicative.ofAdd (1 : ZMod m)) ^ (Multiplicative.toAdd x).val := by
          apply Multiplicative.toAdd.injective
          simp [nsmul_eq_mul]
        conv_rhs => rw [hx, map_pow, Units.val_pow_eq_pow_val]
        have hival : ((i : ZMod m)).val = i := ZMod.val_natCast_of_lt him
        change (zeta m) ^ (((i : ZMod m)).val * (Multiplicative.toAdd x).val) =
          w ^ (Multiplicative.toAdd x).val
        rw [hival, ← hi, pow_mul])

@[simp]
theorem zmodEquivDual_apply (m : ℕ) [NeZero m] (y : ZMod m) :
    zmodEquivDual m (Multiplicative.ofAdd y) = cyclicChar m y := (rfl)

/-- Complete character sum over `ZMod m`: equals `m` if `y = 0` and `0` otherwise. -/
theorem sum_univ_cyclicChar (m : ℕ) [NeZero m] (y : ZMod m) :
    ∑ x : ZMod m, (cyclicChar m y (Multiplicative.ofAdd x) : ℂ) =
      if y = 0 then (m : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy; simp [ZMod.card]
  · rw [ite_eq_right hy]
    have hne : cyclicChar m y ≠ 1 := fun heq ↦ by
      have h1 : zmodEquivDual m (Multiplicative.ofAdd y) =
          zmodEquivDual m (Multiplicative.ofAdd (0 : ZMod m)) := by simpa using heq
      exact hy (Multiplicative.ofAdd.injective ((zmodEquivDual m).injective h1))
    have hex : ∃ x₀ : ZMod m, (cyclicChar m y (Multiplicative.ofAdd x₀) : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hne (MonoidHom.ext fun x ↦ Units.ext (hall (Multiplicative.toAdd x)))
    obtain ⟨x₀, hx₀⟩ := hex
    let S : ℂ := ∑ x : ZMod m, (cyclicChar m y (Multiplicative.ofAdd x) : ℂ)
    have hmul : (cyclicChar m y (Multiplicative.ofAdd x₀) : ℂ) * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun x ↦ ?_
      change (cyclicChar m y (Multiplicative.ofAdd x₀) : ℂ) *
          (cyclicChar m y (Multiplicative.ofAdd x) : ℂ) =
        (cyclicChar m y (Multiplicative.ofAdd (x₀ + x)) : ℂ)
      rw [← Units.val_mul, ← map_mul, ofAdd_add]
    have hzero : ((cyclicChar m y (Multiplicative.ofAdd x₀) : ℂ) - 1) * S = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hx₀)

/-- Punctured character sum over `ZMod m \ {0}`: equals `m - 1` when `y = 0` and `-1` otherwise. -/
theorem sum_erase_zero_cyclicChar (m : ℕ) [NeZero m] (y : ZMod m) :
    ∑ x ∈ Finset.univ.erase (0 : ZMod m),
        (cyclicChar m y (Multiplicative.ofAdd x) : ℂ) =
      if y = 0 then ((m - 1 : ℕ) : ℂ) else -1 := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod m))
    (fun x ↦ (cyclicChar m y (Multiplicative.ofAdd x) : ℂ)) (Finset.mem_univ (0 : ZMod m))
  rw [show (cyclicChar m y (Multiplicative.ofAdd (0 : ZMod m)) : ℂ) = 1 by simp,
    sum_univ_cyclicChar] at hsplit
  have hm1 : 1 ≤ m := NeZero.pos m
  by_cases hy : y = 0
  · rw [ite_eq_left hy] at hsplit ⊢
    rw [Nat.cast_sub hm1, Nat.cast_one]
    linear_combination hsplit
  · rw [ite_eq_right hy] at hsplit ⊢
    linear_combination hsplit

/-- Real-subtraction form of `sum_erase_zero_cyclicChar`. -/
theorem sum_erase_zero_cyclicChar_sub (m : ℕ) [NeZero m] (y : ZMod m) :
    ∑ x ∈ Finset.univ.erase (0 : ZMod m),
        (cyclicChar m y (Multiplicative.ofAdd x) : ℂ) =
      if y = 0 then (m : ℂ) - 1 else -1 := by
  rw [sum_erase_zero_cyclicChar, Nat.cast_sub (NeZero.pos m), Nat.cast_one]

/-- Product linear character $\chi^{\mathbf{y}}(\mathbf{x}) = \prod_i \chi^{y_i}(x_i)$ on
`Multiplicative (Fin n → ZMod m)`. -/
noncomputable def cyclicPowerChar (n m : ℕ) (y : Fin n → ZMod m) :
    Multiplicative (Fin n → ZMod m) →* ℂˣ where
  toFun x := ∏ i : Fin n, cyclicChar m (y i) (Multiplicative.ofAdd (Multiplicative.toAdd x i))
  map_one' := by simp
  map_mul' x₁ x₂ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [toAdd_mul, ofAdd_add]

@[simp, grind =]
theorem cyclicPowerChar_apply (n m : ℕ) (y x : Fin n → ZMod m) :
    (cyclicPowerChar n m y (Multiplicative.ofAdd x) : ℂ) =
      ∏ i : Fin n, (zeta m) ^ ((y i).val * (x i).val) := by
  change (Units.coeHom ℂ) (∏ i : Fin n, cyclicChar m (y i) (Multiplicative.ofAdd (x i))) = _
  rw [map_prod]
  rfl

/-- Exponential-dot-product form
$\chi^{\mathbf{y}}(\mathbf{x}) = \zeta_m^{\sum_i y_i \cdot x_i}$. -/
theorem cyclicPowerChar_apply_pow_sum (n m : ℕ) (y x : Fin n → ZMod m) :
    (cyclicPowerChar n m y (Multiplicative.ofAdd x) : ℂ) =
      (zeta m) ^ (∑ i : Fin n, (y i).val * (x i).val) := by
  rw [cyclicPowerChar_apply, Finset.prod_pow_eq_pow_sum]

@[simp]
theorem cyclicPowerChar_zero (n m : ℕ) : cyclicPowerChar n m 0 = 1 := by
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  let a := Multiplicative.toAdd x
  change (cyclicPowerChar n m 0 (Multiplicative.ofAdd a) : ℂ) = 1
  simp [cyclicPowerChar_apply]

theorem cyclicPowerChar_add (n m : ℕ) (y₁ y₂ : Fin n → ZMod m) :
    cyclicPowerChar n m (y₁ + y₂) = cyclicPowerChar n m y₁ * cyclicPowerChar n m y₂ := by
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  let a := Multiplicative.toAdd x
  have hx : x = Multiplicative.ofAdd a := rfl
  rw [hx, MonoidHom.mul_apply, Units.val_mul, cyclicPowerChar_apply, cyclicPowerChar_apply,
    cyclicPowerChar_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zeta_pow_add_val_mul m (y₁ i) (y₂ i) (a i)

/-- Group isomorphism between `Multiplicative (Fin n → ZMod m)` and its dual group
`Multiplicative (Fin n → ZMod m) →* ℂˣ`. -/
noncomputable def cyclicPowerEquivDual (n m : ℕ) [NeZero m] :
    Multiplicative (Fin n → ZMod m) ≃* (Multiplicative (Fin n → ZMod m) →* ℂˣ) :=
  MulEquiv.ofBijective
    ({ toFun := fun y ↦ cyclicPowerChar n m (Multiplicative.toAdd y)
       map_one' := by simp
       map_mul' := fun y₁ y₂ ↦ by simpa [toAdd_mul] using cyclicPowerChar_add n m _ _ } :
      Multiplicative (Fin n → ZMod m) →* (Multiplicative (Fin n → ZMod m) →* ℂˣ))
    (by
      constructor
      · intro y₁ y₂ h
        apply Multiplicative.toAdd.injective
        funext i
        have hchar : cyclicChar m (Multiplicative.toAdd y₁ i) =
            cyclicChar m (Multiplicative.toAdd y₂ i) := by
          refine MonoidHom.ext fun a ↦ Units.ext ?_
          have hev := congrArg (fun f : Multiplicative (Fin n → ZMod m) →* ℂˣ ↦
            (f (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd a))) : ℂ)) h
          have heval_single : ∀ y : Fin n → ZMod m,
              (cyclicPowerChar n m y
                (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd a))) : ℂ) =
                (cyclicChar m (y i) a : ℂ) := fun y ↦ by
            rw [cyclicPowerChar_apply, Finset.prod_eq_single i]
            · simp [cyclicChar]
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          change (cyclicPowerChar n m (Multiplicative.toAdd y₁)
              (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd a))) : ℂ) =
            (cyclicPowerChar n m (Multiplicative.toAdd y₂)
              (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd a))) : ℂ) at hev
          rwa [heval_single, heval_single] at hev
        have hzd : zmodEquivDual m (Multiplicative.ofAdd (Multiplicative.toAdd y₁ i)) =
            zmodEquivDual m (Multiplicative.toAdd y₂ i) := hchar
        exact Multiplicative.ofAdd.injective ((zmodEquivDual m).injective hzd)
      · intro χ
        let χi (i : Fin n) : Multiplicative (ZMod m) →* ℂˣ :=
          { toFun a := χ (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd a)))
            map_one' := by simp
            map_mul' a b := by
              rw [← map_mul]
              congr 1
              apply Multiplicative.toAdd.injective
              simp [Pi.single_add] }
        let y : Fin n → ZMod m := fun i ↦ Multiplicative.toAdd ((zmodEquivDual m).symm (χi i))
        refine ⟨Multiplicative.ofAdd y, MonoidHom.ext fun x ↦ Units.ext ?_⟩
        have hx : x = ∏ i : Fin n,
            Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd x i)) := by
          apply Multiplicative.toAdd.injective
          funext j
          simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]
        have hrhs : (χ x : ℂ) = ∏ i : Fin n, (χi i (Multiplicative.ofAdd
            (Multiplicative.toAdd x i)) : ℂ) := by
          conv_lhs => rw [hx, map_prod]
          exact map_prod (Units.coeHom ℂ) _ _
        change (cyclicPowerChar n m y (Multiplicative.ofAdd (Multiplicative.toAdd x)) : ℂ) =
          (χ x : ℂ)
        rw [hrhs, cyclicPowerChar_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hyi : cyclicChar m (y i) = χi i := by
          change zmodEquivDual m (Multiplicative.ofAdd (y i)) = χi i
          simp [y]
        rw [← cyclicChar_apply, hyi])

@[simp]
theorem cyclicPowerEquivDual_apply (n m : ℕ) [NeZero m] (y : Fin n → ZMod m) :
    cyclicPowerEquivDual n m (Multiplicative.ofAdd y) = cyclicPowerChar n m y := (rfl)

/-- One-dimensional complex irreducible representation of `Multiplicative (Fin n → ZMod m)`
associated with `y : Fin n → ZMod m`. -/
noncomputable def cyclicPowerRep (n m : ℕ) (y : Fin n → ZMod m) :
    Representation ℂ (Multiplicative (Fin n → ZMod m)) ℂ :=
  Representation.ofLinearCharacter (cyclicPowerChar n m y)

theorem cyclicPowerRep_def (n m : ℕ) (y : Fin n → ZMod m) :
    cyclicPowerRep n m y = Representation.ofLinearCharacter (cyclicPowerChar n m y) := (rfl)

@[simp, grind =]
theorem character_cyclicPowerRep (n m : ℕ) (y : Fin n → ZMod m)
    (x : Multiplicative (Fin n → ZMod m)) :
    (cyclicPowerRep n m y).character x = (cyclicPowerChar n m y x : ℂ) :=
  Representation.char_ofLinearCharacter (cyclicPowerChar n m y) x

/-- Every one-dimensional character representation `cyclicPowerRep n m y` is irreducible. -/
instance instIsIrreducibleCyclicPowerRep (n m : ℕ) (y : Fin n → ZMod m) :
    (cyclicPowerRep n m y).IsIrreducible :=
  Representation.isIrreducible_ofLinearCharacter _

/-- Distinct indices `y₁ ≠ y₂ : Fin n → ZMod m` give inequivalent representations. -/
theorem pairwise_isEmpty_equiv_cyclicPowerRep (n m : ℕ) [NeZero m] :
    Pairwise fun y₁ y₂ : Fin n → ZMod m ↦
      IsEmpty ((cyclicPowerRep n m y₁).Equiv (cyclicPowerRep n m y₂)) := by
  intro y₁ y₂ hne
  refine ⟨fun e ↦ hne ?_⟩
  have hchar : cyclicPowerEquivDual n m (Multiplicative.ofAdd y₁) =
      cyclicPowerEquivDual n m (Multiplicative.ofAdd y₂) := by
    refine MonoidHom.ext fun x ↦ Units.ext ?_
    have hc := congrFun (Representation.char_iso e) x
    simpa [character_cyclicPowerRep] using hc
  exact Multiplicative.ofAdd.injective ((cyclicPowerEquivDual n m).injective hchar)

/-- Since `Multiplicative (Fin n → ZMod m)` is abelian, `Fin n → ZMod m` has the same cardinality
as its set of conjugacy classes. -/
theorem card_fin_zmod_eq_card_conjClasses (n m : ℕ) :
    Nat.card (Fin n → ZMod m) = Nat.card (ConjClasses (Multiplicative (Fin n → ZMod m))) := by
  let e : (Fin n → ZMod m) ≃ ConjClasses (Multiplicative (Fin n → ZMod m)) :=
    Equiv.ofBijective (fun y ↦ ConjClasses.mk (Multiplicative.ofAdd y))
      ⟨fun y₁ y₂ h ↦ by
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
        obtain ⟨c, hc⟩ := h
        rw [mul_comm c, mul_inv_cancel_right] at hc
        exact Multiplicative.ofAdd.injective hc,
      fun C ↦ by
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
        exact ⟨Multiplicative.toAdd x, rfl⟩⟩
  exact Nat.card_congr e

end CharactersCyclicPower

/-! ### 3. Generating-Function Identity and Fixed-Weight Character Sums -/

section GeneratingFunctionAndCharSum

private lemma coeff_one_sub_X_pow (N p : ℕ) :
    PowerSeries.coeff p ((1 - PowerSeries.X : PowerSeries ℤ) ^ N) =
      (-1 : ℤ) ^ p * (N.choose p : ℤ) := by
  have hexp : (1 - PowerSeries.X : PowerSeries ℤ) ^ N =
      ∑ j ∈ Finset.range (N + 1),
        (-PowerSeries.X : PowerSeries ℤ) ^ j * (1 : PowerSeries ℤ) ^ (N - j) *
          (N.choose j : PowerSeries ℤ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [hexp, map_sum]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      PowerSeries.coeff p ((-PowerSeries.X : PowerSeries ℤ) ^ j * (1 : PowerSeries ℤ) ^ (N - j) *
          (N.choose j : PowerSeries ℤ)) =
        if j = p then (-1 : ℤ) ^ p * (N.choose p : ℤ) else 0 := fun j _ ↦ by
    have hrw : (-PowerSeries.X : PowerSeries ℤ) ^ j * (1 : PowerSeries ℤ) ^ (N - j) *
        (N.choose j : PowerSeries ℤ) =
        PowerSeries.C ((-1 : ℤ) ^ j * (N.choose j : ℤ)) * PowerSeries.X ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one,
        map_natCast]
      ring
    rw [hrw, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : j = p
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hp : p ∈ Finset.range (N + 1)
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hp; omega)]
    simp

/-- Generating-function binomial identity: for `N ≤ M + k`,
$\sum_{p=0}^M (-1)^p \binom{N}{p} \binom{k + M - p}{M - p} = \binom{k + M - N}{M}$. -/
theorem sum_alternating_choose_mul_choose {M N k : ℕ} (h : N ≤ M + k) :
    ∑ p ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ p * (N.choose p : ℤ) * ((k + M - p).choose (M - p) : ℤ) =
      ((k + M - N).choose M : ℤ) := by
  let A : PowerSeries ℤ := (1 - PowerSeries.X) ^ N
  let B : PowerSeries ℤ := (PowerSeries.invOneSubPow ℤ (k + 1)).val
  have hB_coeff : ∀ q : ℕ, PowerSeries.coeff q B = ((k + q).choose q : ℤ) := fun q ↦ by
    dsimp only [B]
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.choose_symm_add]
  have hlhs : PowerSeries.coeff M (A * B) =
      ∑ p ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ p * (N.choose p : ℤ) * ((k + M - p).choose (M - p) : ℤ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ PowerSeries.coeff p A * PowerSeries.coeff q B)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [coeff_one_sub_X_pow, hB_coeff, show k + (M - p) = k + M - p by omega]
  rw [← hlhs]
  by_cases hNk : k + 1 ≤ N
  · have hN_eq : N = (N - (k + 1)) + (k + 1) := by omega
    have hAB : A * B = (1 - PowerSeries.X : PowerSeries ℤ) ^ (N - (k + 1)) := by
      conv_lhs => dsimp only [A, B]; rw [hN_eq]
      exact PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℤ (N - (k + 1)) (k + 1)
    rw [hAB, coeff_one_sub_X_pow, Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have hkn : k + 1 = (k - N + 1) + N := by omega
    have hAB : A * B = (PowerSeries.invOneSubPow ℤ (k - N + 1)).val := by
      conv_lhs => dsimp only [A, B]; rw [hkn]
      exact PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ (k - N + 1) N
    rw [hAB, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.choose_symm_add, show k - N + M = k + M - N by omega]

/-- Complex cast of `sum_alternating_choose_mul_choose`. -/
theorem sum_alternating_choose_mul_choose_complex {M N k : ℕ} (h : N ≤ M + k) :
    ∑ p ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ p * (N.choose p : ℂ) * ((k + M - p).choose (M - p) : ℂ) =
      ((k + M - N).choose M : ℂ) := by
  have hZ := congrArg (Int.cast (R := ℂ)) (sum_alternating_choose_mul_choose h)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using hZ

/-- Fiberwise counting identity over `r`-element subsets of a finite type `α` grouped by the size
of their intersection with a fixed subset `Y : Finset α`. -/
theorem sum_powersetCard_pow_inter_card {α : Type*} [Fintype α] [DecidableEq α]
    (Y : Finset α) (r : ℕ) (a b : ℂ) :
    ∑ C ∈ Finset.powersetCard r (Finset.univ : Finset α),
        a ^ (C ∩ Y).card * b ^ (r - (C ∩ Y).card) =
      ∑ l ∈ Finset.range (r + 1),
        a ^ l * b ^ (r - l) * (Y.card.choose l : ℂ) *
          ((Fintype.card α - Y.card).choose (r - l) : ℂ) := by
  have hmaps : ∀ C ∈ Finset.powersetCard r (Finset.univ : Finset α),
      (C ∩ Y).card ∈ Finset.range (r + 1) := fun C hC ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← (Finset.mem_powersetCard.mp hC).2]
    exact Finset.card_le_card Finset.inter_subset_left
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hconst : ∑ C ∈ (Finset.powersetCard r (Finset.univ : Finset α)).filter
        (fun C ↦ (C ∩ Y).card = l), a ^ (C ∩ Y).card * b ^ (r - (C ∩ Y).card) =
      (((Finset.powersetCard r (Finset.univ : Finset α)).filter
        (fun C ↦ (C ∩ Y).card = l)).card : ℂ) * (a ^ l * b ^ (r - l)) := by
    rw [Finset.sum_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hconst]
  have hcard : ((Finset.powersetCard r (Finset.univ : Finset α)).filter
        (fun C ↦ (C ∩ Y).card = l)).card =
      Y.card.choose l * (Fintype.card α - Y.card).choose (r - l) := by
    have hbij : ((Finset.powersetCard r (Finset.univ : Finset α)).filter
          (fun C ↦ (C ∩ Y).card = l)).card =
        ((Y.powersetCard l) ×ˢ (Yᶜ.powersetCard (r - l))).card := by
      refine Finset.card_bij (fun C _ ↦ (C ∩ Y, C ∩ Yᶜ)) (fun C hC ↦ ?_)
        (fun C₁ _ C₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
      · rcases Finset.mem_filter.mp hC with ⟨hCr, hCl⟩
        have hCcard : C.card = r := (Finset.mem_powersetCard.mp hCr).2
        have hdisj : Disjoint (C ∩ Y) (C ∩ Yᶜ) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦
            (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hunion : (C ∩ Y) ∪ (C ∩ Yᶜ) = C := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have hsum : (C ∩ Y).card + (C ∩ Yᶜ).card = r := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hCcard]
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hCl⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩⟩
        dsimp only; omega
      · have h1 : C₁ ∩ Y = C₂ ∩ Y := congrArg Prod.fst heq
        have h2 : C₁ ∩ Yᶜ = C₂ ∩ Yᶜ := congrArg Prod.snd heq
        ext x
        by_cases hx : x ∈ Y
        · simpa [hx] using Finset.ext_iff.mp h1 x
        · simpa [hx] using Finset.ext_iff.mp h2 x
      · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
        rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
        have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_compl.mp (hsub2 hx2)) (hsub1 hx1)
        have hinter1 : (p.1 ∪ p.2) ∩ Y = p.1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hY⟩ ↦ h.resolve_right fun h2 ↦ (Finset.mem_compl.mp (hsub2 h2)) hY,
            fun h1 ↦ ⟨Or.inl h1, hsub1 h1⟩⟩
        have hinter2 : (p.1 ∪ p.2) ∩ Yᶜ = p.2 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          exact ⟨fun ⟨h, hnY⟩ ↦ h.resolve_left fun h1 ↦ hnY (hsub1 h1),
            fun h2 ↦ ⟨Or.inr h2, Finset.mem_compl.mp (hsub2 h2)⟩⟩
        have hcu : (p.1 ∪ p.2).card = r := by
          rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega
        exact ⟨p.1 ∪ p.2, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcu⟩,
            by rw [hinter1, hcard1]⟩, Prod.ext hinter1 hinter2⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_compl]
  rw [hcard, Nat.cast_mul]
  ring

private lemma filter_zeroSet_eq_piFinset (n m : ℕ) [NeZero m] {z : ℕ}
    {Z : Finset (Fin n)} (hZcard : Z.card = z) :
    (Finset.univ.filter (fun x : Fin n → ZMod m ↦
        (Finset.univ.filter fun i : Fin n ↦ x i = 0).card = z)).filter
      (fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i = 0) = Z) =
    Fintype.piFinset (fun i : Fin n ↦
      if i ∈ Z then {(0 : ZMod m)} else Finset.univ.erase (0 : ZMod m)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨_, rfl⟩ i
    by_cases hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = 0)
    · rw [ite_eq_left hi, Finset.mem_singleton]
      exact (Finset.mem_filter.mp hi).2
    · rw [ite_eq_right hi, Finset.mem_erase]
      exact ⟨fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩), Finset.mem_univ _⟩
  · intro hx
    have hzx : (Finset.univ.filter fun i : Fin n ↦ x i = 0) = Z := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxi := hx i
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, Finset.mem_singleton] at hxi; exact iff_of_true hxi hi
      · rw [ite_eq_right hi, Finset.mem_erase] at hxi; exact iff_of_false hxi.1 hi
    exact ⟨hzx ▸ hZcard, hzx⟩

/-- Fixed-weight character sum for `cyclicPowerRep n m y`: for `z ≤ n` and
`t = zeroCoordWeight n m (Multiplicative.ofAdd y)`, summing the character over all elements of
weight `z` equals $\sum_{\ell=0}^{n-z} (m-1)^\ell (-1)^{n-z-\ell} \binom{t}{\ell}
\binom{n-t}{n-z-\ell}$. -/
theorem sum_character_cyclicPowerRep_zeroCoordWeight_eq (n m : ℕ) [NeZero m]
    (y : Fin n → ZMod m) {z : ℕ} (hz : z ≤ n) :
    ∑ x ∈ Finset.univ.filter (fun x : Multiplicative (Fin n → ZMod m) ↦ zeroCoordWeight n m x = z),
        (cyclicPowerRep n m y).character x =
      ∑ l ∈ Finset.range (n - z + 1),
        (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
          ((zeroCoordWeight n m (Multiplicative.ofAdd y)).choose l : ℂ) *
          ((n - zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - z - l) : ℂ)) := by
  let zeroSet (x : Fin n → ZMod m) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = 0
  have hreindex :
      ∑ x ∈ Finset.univ.filter
          (fun x : Multiplicative (Fin n → ZMod m) ↦ zeroCoordWeight n m x = z),
          (cyclicPowerRep n m y).character x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod m ↦ (zeroSet x).card = z),
          (cyclicPowerRep n m y).character (Multiplicative.ofAdd x) :=
    Finset.sum_bij (fun x _ ↦ Multiplicative.toAdd x)
      (fun _ hx ↦ by simpa [zeroCoordWeight_def, zeroSet] using hx)
      (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective h)
      (fun x hx ↦ ⟨Multiplicative.ofAdd x, by simpa [zeroCoordWeight_def, zeroSet] using hx, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hreindex]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : Fin n → ZMod m ↦ (zeroSet x).card = z),
      zeroSet x ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)) := fun x hx ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ Z ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)),
      ∑ x ∈ (Finset.univ.filter (fun x : Fin n → ZMod m ↦ (zeroSet x).card = z)).filter
          (fun x ↦ zeroSet x = Z), (cyclicPowerRep n m y).character (Multiplicative.ofAdd x) =
        ((m - 1 : ℕ) : ℂ) ^ (Zᶜ ∩ zeroSet y).card *
          (-1 : ℂ) ^ ((n - z) - (Zᶜ ∩ zeroSet y).card) := fun Z hZ ↦ by
    have hZcard : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
    let dom (i : Fin n) : Finset (ZMod m) :=
      if i ∈ Z then {(0 : ZMod m)} else Finset.univ.erase (0 : ZMod m)
    rw [filter_zeroSet_eq_piFinset n m hZcard]
    have hchar_prod : ∑ x ∈ Fintype.piFinset dom,
          (cyclicPowerRep n m y).character (Multiplicative.ofAdd x) =
        ∏ i : Fin n, ∑ a ∈ dom i, (cyclicChar m (y i) (Multiplicative.ofAdd a) : ℂ) := by
      rw [Finset.prod_univ_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [character_cyclicPowerRep, cyclicPowerChar_apply]; rfl
    rw [hchar_prod]
    have hfactor : ∀ i : Fin n,
        ∑ a ∈ dom i, (cyclicChar m (y i) (Multiplicative.ofAdd a) : ℂ) =
          if i ∈ Z then 1 else if y i = 0 then ((m - 1 : ℕ) : ℂ) else -1 := fun i ↦ by
      dsimp only [dom]
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, ite_eq_left hi]; simp
      · rw [ite_eq_right hi, ite_eq_right hi]; exact sum_erase_zero_cyclicChar m (y i)
    rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_ite, Finset.prod_const_one, one_mul]
    have hcomp_eq : Finset.univ.filter (fun i : Fin n ↦ i ∉ Z) = Zᶜ := by ext i; simp
    rw [hcomp_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : Zᶜ.filter (fun i : Fin n ↦ y i = 0) = Zᶜ ∩ zeroSet y := by ext i; simp [zeroSet]
    have h2 : (Zᶜ.filter (fun i : Fin n ↦ ¬ y i = 0)).card = (n - z) - (Zᶜ ∩ zeroSet y).card := by
      have hsdiff : Zᶜ.filter (fun i : Fin n ↦ ¬ y i = 0) = Zᶜ \ (Zᶜ ∩ zeroSet y) := by
        ext i; simp [zeroSet]
      rw [hsdiff, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_compl,
        Fintype.card_fin, hZcard]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hfiber]
  have hcompl_sum :
      ∑ Z ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)),
          ((m - 1 : ℕ) : ℂ) ^ (Zᶜ ∩ zeroSet y).card *
            (-1 : ℂ) ^ ((n - z) - (Zᶜ ∩ zeroSet y).card) =
        ∑ C ∈ Finset.powersetCard (n - z) (Finset.univ : Finset (Fin n)),
          ((m - 1 : ℕ) : ℂ) ^ (C ∩ zeroSet y).card *
            (-1 : ℂ) ^ ((n - z) - (C ∩ zeroSet y).card) := by
    refine Finset.sum_bij (fun Z _ ↦ Zᶜ) (fun Z hZ ↦ ?_) (fun _ _ _ _ h ↦ compl_injective h)
      (fun C hC ↦ ⟨Cᶜ, ?_, compl_compl C⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_powersetCard] at hZ ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hZ.2]⟩
    · rw [Finset.mem_powersetCard] at hC ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hC.2]; omega⟩
  rw [hcompl_sum, sum_powersetCard_pow_inter_card (zeroSet y) (n - z)]
  simp only [Fintype.card_fin, zeroCoordWeight_def, zeroSet, toAdd_ofAdd]

/-- Algebraic core evaluating the double sum of binomial coefficients from
`sum_character_cyclicPowerRep_zeroCoordWeight_eq` and `sum_alternating_choose_mul_choose`. -/
theorem sum_binomial_character_eval {n m k t : ℕ} [NeZero m] (hk : k ≤ n) (ht : t ≤ n) :
    ∑ z ∈ Finset.Icc k n, (z.choose k : ℂ) *
        ∑ l ∈ Finset.range (n - z + 1),
          (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
            (t.choose l : ℂ) * ((n - t).choose (n - z - l) : ℂ)) =
      ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℂ) := by
  let f (z l : ℕ) : ℂ :=
    (z.choose k : ℂ) * (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
      (t.choose l : ℂ) * ((n - t).choose (n - z - l) : ℂ))
  have h1 :
      ∑ z ∈ Finset.Icc k n, (z.choose k : ℂ) *
          ∑ l ∈ Finset.range (n - z + 1),
            (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
              (t.choose l : ℂ) * ((n - t).choose (n - z - l) : ℂ)) =
        ∑ z ∈ Finset.Icc k n, ∑ l ∈ Finset.range (n - k + 1),
          if l ≤ n - z then f z l else 0 := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzk : k ≤ z := (Finset.mem_Icc.mp hz).1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ l ∈ Finset.range (n - k + 1), ∑ z ∈ Finset.Icc k n, (if l ≤ n - z then f z l else 0) =
        ∑ l ∈ Finset.range (n - k + 1),
          ((m - 1 : ℕ) : ℂ) ^ l * (t.choose l : ℂ) * ((t - l).choose (n - k - l) : ℂ) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlnk : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc k n).filter (fun z ↦ l ≤ n - z) = Finset.Icc k (n - l) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    have hfactor :
        ∑ z ∈ Finset.Icc k (n - l), f z l =
          ((m - 1 : ℕ) : ℂ) ^ l * (t.choose l : ℂ) *
            ∑ z ∈ Finset.Icc k (n - l),
              (-1 : ℂ) ^ (n - z - l) * ((n - t).choose (n - z - l) : ℂ) * (z.choose k : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by dsimp only [f]; ring
    rw [hfactor]
    by_cases hlt : l ≤ t
    · congr 1
      have hbij :
          ∑ z ∈ Finset.Icc k (n - l),
              (-1 : ℂ) ^ (n - z - l) * ((n - t).choose (n - z - l) : ℂ) * (z.choose k : ℂ) =
            ∑ p ∈ Finset.range ((n - k - l) + 1),
              (-1 : ℂ) ^ p * ((n - t).choose p : ℂ) *
                ((k + (n - k - l) - p).choose ((n - k - l) - p) : ℂ) := by
        refine Finset.sum_bij (fun z _ ↦ n - z - l) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
          (fun p hp ↦ ?_) (fun z hz ↦ ?_)
        · rw [Finset.mem_Icc] at hz; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at hz₁ hz₂; omega
        · rw [Finset.mem_range] at hp
          refine ⟨n - l - p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hz
          have hz_eq : z = k + (n - k - l) - (n - z - l) := by omega
          have hsymm : z.choose k = (k + (n - k - l) - (n - z - l)).choose
              ((n - k - l) - (n - z - l)) := by
            conv_lhs => rw [← Nat.choose_symm hz.1]
            congr 1; omega
          rw [hsymm]
      rw [hbij, sum_alternating_choose_mul_choose_complex (by omega)]
      have harg : k + (n - k - l) - (n - t) = t - l := by omega
      rw [harg]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]; simp
  rw [h2]
  have h3 :
      ∑ l ∈ Finset.range (n - k + 1),
          ((m - 1 : ℕ) : ℂ) ^ l * (t.choose l : ℂ) * ((t - l).choose (n - k - l) : ℂ) =
        (t.choose (n - k) : ℂ) *
          ∑ l ∈ Finset.range (n - k + 1),
            ((m - 1 : ℕ) : ℂ) ^ l * (1 : ℂ) ^ (n - k - l) * ((n - k).choose l : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlnk : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hcm := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul (n := t) (k := n - k) (s := l) hlnk)
    push_cast at hcm
    rw [one_pow, mul_one]
    linear_combination -(((m - 1 : ℕ) : ℂ) ^ l) * hcm
  rw [h3, ← add_pow, Nat.cast_sub (NeZero.pos m), Nat.cast_one, sub_add_cancel,
    Nat.cast_mul, Nat.cast_pow, mul_comm]


/-- Exact cardinality of elements of `Multiplicative (Fin n → ZMod m)` with `t` zero coordinates:
equals `n.choose t * (m - 1) ^ (n - t)` for all `t : ℕ`. -/
theorem card_zeroCoordWeight_eq (n m : ℕ) [NeZero m] (t : ℕ) :
    (Finset.univ.filter (fun x : Multiplicative (Fin n → ZMod m) ↦
        zeroCoordWeight n m x = t)).card =
      n.choose t * (m - 1) ^ (n - t) := by
  let zeroSet (x : Fin n → ZMod m) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = 0
  have h1 : (Finset.univ.filter (fun x : Multiplicative (Fin n → ZMod m) ↦
        zeroCoordWeight n m x = t)).card =
      (Finset.univ.filter (fun x : Fin n → ZMod m ↦ (zeroSet x).card = t)).card :=
    Finset.card_bij (fun x _ ↦ Multiplicative.toAdd x)
      (fun _ hx ↦ by simpa [zeroCoordWeight_def, zeroSet] using hx)
      (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective h)
      (fun x hx ↦ ⟨Multiplicative.ofAdd x, by simpa [zeroCoordWeight_def, zeroSet] using hx, rfl⟩)
  rw [h1, Finset.card_eq_sum_ones]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : Fin n → ZMod m ↦ (zeroSet x).card = t),
      zeroSet x ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)) := fun x hx ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ Z ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
      ∑ _x ∈ (Finset.univ.filter (fun x : Fin n → ZMod m ↦ (zeroSet x).card = t)).filter
          (fun x ↦ zeroSet x = Z), 1 = (m - 1) ^ (n - t) := fun Z hZ ↦ by
    have hZcard : Z.card = t := (Finset.mem_powersetCard.mp hZ).2
    let dom (i : Fin n) : Finset (ZMod m) :=
      if i ∈ Z then {(0 : ZMod m)} else Finset.univ.erase (0 : ZMod m)
    rw [← Finset.card_eq_sum_ones, filter_zeroSet_eq_piFinset n m hZcard, Fintype.card_piFinset]
    have hcard_dom : ∀ i : Fin n, (dom i).card = if i ∈ Z then 1 else m - 1 := fun i ↦ by
      dsimp only [dom]
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, ite_eq_left hi]; simp
      · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
    rw [Finset.prod_congr rfl fun i _ ↦ hcard_dom i, Finset.prod_ite, Finset.prod_const_one,
      one_mul, Finset.prod_const]
    rw [show Finset.univ.filter (fun i : Fin n ↦ i ∉ Z) = Zᶜ by ext i; simp,
      Finset.card_compl, Fintype.card_fin, hZcard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- `Fin n → ZMod m` version of `card_zeroCoordWeight_eq`. -/
theorem card_fin_zmod_zeroCoordWeight_eq (n m : ℕ) [NeZero m] (t : ℕ) :
    (Finset.univ.filter (fun y : Fin n → ZMod m ↦
        zeroCoordWeight n m (Multiplicative.ofAdd y) = t)).card =
      n.choose t * (m - 1) ^ (n - t) := by
  rw [← card_zeroCoordWeight_eq n m t]
  exact Finset.card_bij (fun y _ ↦ Multiplicative.ofAdd y)
    (fun _ hy ↦ by simpa using hy) (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h)
    (fun x hx ↦ ⟨Multiplicative.toAdd x, by simpa using hx, rfl⟩)

end GeneratingFunctionAndCharSum

end Papers.arxiv_2305_11249

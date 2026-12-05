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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2308_01858.AbelianSquares

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite, Cyclic, and Low-Rank Direct-Product `3`-Magic Abelian Groups

This module formalizes Propositions 2.5, 2.6, 2.7, and 2.8 of Danielle Bowerman, Nicholas Fleece,
and Matt Insall, *Introducing `n`-Magic Groups and Characterizing `3`-Magic Finitely Generated
Abelian Groups* (`arXiv:2308.01858v1`).

## Main declarations

* `zmodAddHomOfDvd`, `zmodAddHomOfDvd_injective`, `isMagic_multiplicative_zmod_of_dvd`:
  injective divisibility embeddings `C_d →* C_N` for `d ∣ N` (`N ≠ 0`).
* `loShuSquare`, `isMagic_multiplicative_int_three`, `isMagic_three_of_fg_infinite`: the classical
  `3 × 3` Lo Shu magic square in `ℤ` and `3`-magicness of all infinite finitely generated abelian
  groups (Proposition 2.5).
* `cyclicThreeSquare`, `isMagic_multiplicative_zmod_three_iff`,
  `isMagic_three_iff_nine_le_card_of_isCyclic`: characterization of `3`-magic finite cyclic
  groups `Cₙ` (`n ≥ 9`) (Proposition 2.6).
* `oddSqSquare`, `isMagic_prod_self_multiplicative_zmod_three_iff`,
  `isMagic_pi_fin_two_multiplicative_zmod_three_iff`,
  `isMagic_pi_fin_three_multiplicative_zmod_three_iff`: characterization of `3`-magic `Cₙ²` and
  `Cₙ³` (`n ≥ 3`), together with `not_isMagicSquare_paperOddSqMatrix` documenting the bottom-left
  entry typo in the odd-order witness matrix of the source proof (Proposition 2.7).
* `isMagic_multiplicative_zmod_prod_sq_three_iff`: characterization of `3`-magic `Cₙ × C_{n²}`
  (`n ≥ 3`) (Proposition 2.8).

## Source correspondence

* Proposition 2.5: `loShuSquare`,
  `isMagic_multiplicative_int_three`, `isMagic_three_of_fg_infinite`.
* Proposition 2.6: `cyclicThreeSquare`,
  `isMagic_multiplicative_zmod_three_iff`, `isMagic_three_iff_nine_le_card_of_isCyclic`.
* Proposition 2.7: `oddSqSquare`,
  `isMagic_prod_self_multiplicative_zmod_three_iff`,
  `isMagic_pi_fin_two_multiplicative_zmod_three_iff`,
  `isMagic_pi_fin_three_multiplicative_zmod_three_iff`, `paperOddSqMatrix`,
  `not_isMagicSquare_paperOddSqMatrix`.
* Proposition 2.8:
  `isMagic_multiplicative_zmod_prod_sq_three_iff`.

## Formalization Notes

* Proof of Proposition 2.7 (`main.tex`, lines 122–126): the matrix
  displayed for `C_{2k+1}² = ⟨x, y⟩` has bottom-left entry `x^k y` instead of `x^k y^{k+1}`;
  `not_isMagicSquare_paperOddSqMatrix` shows the printed matrix fails to be a magic square for
  every `k ≥ 1`, while `oddSqSquare` supplies the corrected centered normalized magic square.
-/

public section

namespace Papers.arxiv_2308_01858

/-! ### Divisibility embeddings between finite cyclic groups -/

/-- Canonical additive embedding `ZMod d →+ ZMod N` sending `a ↦ (N / d) * a.val` when `d ∣ N`
and `N ≠ 0`. -/
def zmodAddHomOfDvd {d N : ℕ} [NeZero N] (hd : d ∣ N) : ZMod d →+ ZMod N where
  toFun a := (((N / d) * a.val : ℕ) : ZMod N)
  map_zero' := by simp
  map_add' a b := by
    have hd0 : d ≠ 0 := fun h0 ↦ NeZero.ne N (by simpa [h0] using hd)
    have hne_d : NeZero d := ⟨hd0⟩
    have hdiv : a.val + b.val = d * ((a.val + b.val) / d) + (a.val + b.val) % d :=
      (Nat.div_add_mod (a.val + b.val) d).symm
    have hmul : (N / d) * (a.val + b.val) =
        N * ((a.val + b.val) / d) + (N / d) * (a + b).val := by
      rw [ZMod.val_add]
      calc
        (N / d) * (a.val + b.val) =
            (N / d) * (d * ((a.val + b.val) / d) + (a.val + b.val) % d) := by
          rw [← hdiv]
        _ = (d * (N / d)) * ((a.val + b.val) / d) + (N / d) * ((a.val + b.val) % d) := by ring
        _ = N * ((a.val + b.val) / d) + (N / d) * ((a.val + b.val) % d) := by
          rw [Nat.mul_div_cancel' hd]
    have hcast : (((N / d) * (a.val + b.val) : ℕ) : ZMod N) =
        ((N * ((a.val + b.val) / d) + (N / d) * (a + b).val : ℕ) : ZMod N) :=
      congrArg Nat.cast hmul
    push_cast at hcast ⊢
    simpa [ZMod.natCast_self, mul_add] using hcast.symm

/-- `zmodAddHomOfDvd hd` is injective whenever `d ∣ N` and `N ≠ 0`. -/
theorem zmodAddHomOfDvd_injective {d N : ℕ} [NeZero N] (hd : d ∣ N) :
    Function.Injective (zmodAddHomOfDvd hd) := by
  have hd0 : d ≠ 0 := fun h0 ↦ NeZero.ne N (by simpa [h0] using hd)
  have hne_d : NeZero d := ⟨hd0⟩
  have hm0 : N / d ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  change (((N / d) * a.val : ℕ) : ZMod N) = 0 at ha
  rw [ZMod.natCast_eq_zero_iff] at ha
  have ha' : (N / d) * d ∣ (N / d) * a.val := by
    rwa [Nat.mul_comm (N / d) d, Nat.mul_div_cancel' hd]
  have hdvd : d ∣ a.val := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hm0) ha'
  have hval : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt a)
  exact ZMod.val_injective d (by simpa using hval)

/-- If `d ∣ N` (`N ≠ 0`) and `Multiplicative (ZMod d)` is `3`-magic, then
`Multiplicative (ZMod N)` is `3`-magic. -/
theorem isMagic_multiplicative_zmod_of_dvd {d N : ℕ} [NeZero N] (hd : d ∣ N)
    (h : IsMagic (Multiplicative (ZMod d)) 3) :
    IsMagic (Multiplicative (ZMod N)) 3 :=
  h.of_injective_monoidHom (AddMonoidHom.toMultiplicative (zmodAddHomOfDvd hd))
    (zmodAddHomOfDvd_injective hd)

/-! ### Proposition 2.5: Infinite finitely generated abelian groups -/

private def loShuInt (i j : Fin 3) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 8
  | 0, 1 => 1
  | 0, _ => 6
  | 1, 0 => 3
  | 1, 1 => 5
  | 1, _ => 7
  | _, 0 => 4
  | _, 1 => 9
  | _, _ => 2

private theorem loShuInt_injective : Function.Injective (Function.uncurry loShuInt) := by
  decide

private theorem loShuInt_sums :
    (∀ i : Fin 3, loShuInt i 0 + loShuInt i 1 + loShuInt i 2 = 15) ∧
    (∀ j : Fin 3, loShuInt 0 j + loShuInt 1 j + loShuInt 2 j = 15) ∧
    loShuInt 0 0 + loShuInt 1 1 + loShuInt 2 2 = 15 ∧
    loShuInt 2 0 + loShuInt 1 1 + loShuInt 0 2 = 15 := by
  decide

/-- The classical `3 × 3` Lo Shu magic square in `Multiplicative ℤ` with magic product `15`. -/
def loShuSquare : Matrix (Fin 3) (Fin 3) (Multiplicative ℤ) :=
  Matrix.of fun i j ↦ Multiplicative.ofAdd (loShuInt i j)

/-- `loShuSquare` is a `3 × 3` magic square in `Multiplicative ℤ` with magic product
`Multiplicative.ofAdd 15`. -/
theorem isMagicSquareWith_loShuSquare :
    IsMagicSquareWith loShuSquare (Multiplicative.ofAdd (15 : ℤ)) := by
  rw [isMagicSquareWith_three_iff]
  obtain ⟨hrow, hcol, hdiag, hanti⟩ := loShuInt_sums
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    apply loShuInt_injective
    exact Multiplicative.ofAdd.injective hpq
  · intro i
    simp only [loShuSquare, Matrix.of_apply, ← ofAdd_add, hrow i]
  · intro j
    simp only [loShuSquare, Matrix.of_apply, ← ofAdd_add, hcol j]
  · simp only [loShuSquare, Matrix.of_apply, ← ofAdd_add, hdiag]
  · simp only [loShuSquare, Matrix.of_apply, ← ofAdd_add, hanti]

/-- `Multiplicative ℤ` is `3`-magic. -/
theorem isMagic_multiplicative_int_three : IsMagic (Multiplicative ℤ) 3 :=
  (isMagic_def _ 3).mpr ⟨loShuSquare, isMagicSquareWith_loShuSquare.isMagicSquare⟩

/-- Every infinite finitely generated abelian group is `3`-magic. -/
theorem isMagic_three_of_fg_infinite {G : Type*} [CommGroup G] [Group.FG G] [Infinite G] :
    IsMagic G 3 := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨ψ⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have hj : Nonempty j := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : IsEmpty j := hne
    have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
      inferInstance
    exact absurd (Finite.of_equiv _ ψ.symm.toEquiv) (@not_finite G _)
  obtain ⟨j₀⟩ := hj
  let φ : Multiplicative ℤ →*
      (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    { toFun := fun z ↦ (fun k ↦ if k = j₀ then z else 1, 1)
      map_one' := by
        ext k <;> simp
      map_mul' := fun z₁ z₂ ↦ by
        ext k
        · dsimp
          split_ifs <;> simp
        · simp }
  refine isMagic_multiplicative_int_three.of_injective_monoidHom (ψ.symm.toMonoidHom.comp φ) ?_
  intro z₁ z₂ hz
  have h1 := congrArg (fun g ↦ (ψ g).1 j₀) hz
  simpa [φ] using h1

/-! ### Proposition 2.6: Cyclic groups `Cₙ` -/

private def cyclicThreeInt (i j : Fin 3) : ℤ :=
  match i.val, j.val with
  | 0, 0 => -3
  | 0, 1 => 2
  | 0, _ => 1
  | 1, 0 => 4
  | 1, 1 => 0
  | 1, _ => -4
  | _, 0 => -1
  | _, 1 => -2
  | _, _ => 3

private theorem cyclicThreeInt_injective :
    Function.Injective (Function.uncurry cyclicThreeInt) := by
  decide

private theorem cyclicThreeInt_bounds :
    ∀ i j : Fin 3, -4 ≤ cyclicThreeInt i j ∧ cyclicThreeInt i j ≤ 4 := by
  decide

private theorem cyclicThreeInt_sums :
    (∀ i : Fin 3, cyclicThreeInt i 0 + cyclicThreeInt i 1 + cyclicThreeInt i 2 = 0) ∧
    (∀ j : Fin 3, cyclicThreeInt 0 j + cyclicThreeInt 1 j + cyclicThreeInt 2 j = 0) ∧
    cyclicThreeInt 0 0 + cyclicThreeInt 1 1 + cyclicThreeInt 2 2 = 0 ∧
    cyclicThreeInt 2 0 + cyclicThreeInt 1 1 + cyclicThreeInt 0 2 = 0 := by
  decide

/-- The explicit `3 × 3` centered normalized magic square in `Multiplicative (ZMod n)` with
exponents `(-3, 2, 1)`, `(4, 0, -4)`, and `(-1, -2, 3)`. -/
def cyclicThreeSquare (n : ℕ) : Matrix (Fin 3) (Fin 3) (Multiplicative (ZMod n)) :=
  Matrix.of fun i j ↦ Multiplicative.ofAdd ((cyclicThreeInt i j : ℤ) : ZMod n)

/-- For `n ≥ 9`, `cyclicThreeSquare n` is a `3 × 3` magic square in `Multiplicative (ZMod n)`
with magic product `1`. -/
theorem isMagicSquareWith_cyclicThreeSquare {n : ℕ} (hn : 9 ≤ n) :
    IsMagicSquareWith (cyclicThreeSquare n) 1 := by
  rw [isMagicSquareWith_three_iff]
  obtain ⟨hrow, hcol, hdiag, hanti⟩ := cyclicThreeInt_sums
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    apply cyclicThreeInt_injective
    have hcast :
        ((cyclicThreeInt p.1 p.2 : ℤ) : ZMod n) =
          ((cyclicThreeInt q.1 q.2 : ℤ) : ZMod n) :=
      Multiplicative.ofAdd.injective hpq
    have hsub : (((cyclicThreeInt p.1 p.2 - cyclicThreeInt q.1 q.2 : ℤ)) : ZMod n) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hcast
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    obtain ⟨hp1, hp2⟩ := cyclicThreeInt_bounds p.1 p.2
    obtain ⟨hq1, hq2⟩ := cyclicThreeInt_bounds q.1 q.2
    by_contra hne
    have hdiff_ne : cyclicThreeInt p.1 p.2 - cyclicThreeInt q.1 q.2 ≠ 0 := sub_ne_zero.mpr hne
    have habs_pos : 0 < |cyclicThreeInt p.1 p.2 - cyclicThreeInt q.1 q.2| := abs_pos.mpr hdiff_ne
    have hdvd_abs : (n : ℤ) ∣ |cyclicThreeInt p.1 p.2 - cyclicThreeInt q.1 q.2| := by
      rcases abs_cases (cyclicThreeInt p.1 p.2 - cyclicThreeInt q.1 q.2) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rwa [h1]
      · rw [h1]
        exact dvd_neg.mpr hsub
    have hle := Int.le_of_dvd habs_pos hdvd_abs
    have habs_le : |cyclicThreeInt p.1 p.2 - cyclicThreeInt q.1 q.2| ≤ 8 := by
      rw [abs_le]
      omega
    omega
  · intro i
    have h := congrArg (Int.cast : ℤ → ZMod n) (hrow i)
    push_cast at h
    simpa [cyclicThreeSquare, ← ofAdd_add] using congrArg Multiplicative.ofAdd h
  · intro j
    have h := congrArg (Int.cast : ℤ → ZMod n) (hcol j)
    push_cast at h
    simpa [cyclicThreeSquare, ← ofAdd_add] using congrArg Multiplicative.ofAdd h
  · have h := congrArg (Int.cast : ℤ → ZMod n) hdiag
    push_cast at h
    simpa [cyclicThreeSquare, ← ofAdd_add] using congrArg Multiplicative.ofAdd h
  · have h := congrArg (Int.cast : ℤ → ZMod n) hanti
    push_cast at h
    simpa [cyclicThreeSquare, ← ofAdd_add] using congrArg Multiplicative.ofAdd h

/-- For `n > 0`, `Multiplicative (ZMod n)` is `3`-magic if and only if `9 ≤ n`. -/
theorem isMagic_multiplicative_zmod_three_iff (n : ℕ) [NeZero n] :
    IsMagic (Multiplicative (ZMod n)) 3 ↔ 9 ≤ n := by
  constructor
  · intro h
    simpa using pow_two_le_card_of_isMagic h
  · intro hn
    exact (isMagic_def _ 3).mpr
      ⟨cyclicThreeSquare n, (isMagicSquareWith_cyclicThreeSquare hn).isMagicSquare⟩

/-- Any finite cyclic group `G` is multiplicatively equivalent to
`Multiplicative (ZMod (Nat.card G))`. -/
noncomputable def mulEquivMultiplicativeZModOfIsCyclic (G : Type*) [Group G] [IsCyclic G]
    [Finite G] :
    G ≃* Multiplicative (ZMod (Nat.card G)) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let g := Classical.choose (IsCyclic.exists_generator (α := G))
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g :=
    Classical.choose_spec (IsCyclic.exists_generator (α := G))
  let g' : Multiplicative (ZMod (Nat.card G)) := Multiplicative.ofAdd 1
  have hg' : ∀ y : Multiplicative (ZMod (Nat.card G)), y ∈ Subgroup.zpowers g' := by
    intro y
    refine ⟨(y.toAdd.val : ℤ), ?_⟩
    dsimp only
    rw [zpow_natCast]
    apply Multiplicative.toAdd.injective
    simp [g']
  have hord1 : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have hord2 : orderOf g' = Nat.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg',
      Nat.card_congr (Multiplicative.toAdd (α := ZMod (Nat.card G))), Nat.card_zmod]
  exact mulEquivOfOrderOfEq hg hg' (hord1.trans hord2.symm)

/-- A finite cyclic group `G` is `3`-magic if and only if `9 ≤ Nat.card G`. -/
theorem isMagic_three_iff_nine_le_card_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G] :
    IsMagic G 3 ↔ 9 ≤ Nat.card G := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [isMagic_iff_of_mulEquiv (mulEquivMultiplicativeZModOfIsCyclic G),
    isMagic_multiplicative_zmod_three_iff]

/-! ### Proposition 2.7: Direct powers `Cₙ²` and `Cₙ³` -/

/-- Corrected centered normalized `3 × 3` magic square in
`Multiplicative (ZMod (2 * k + 1)) × Multiplicative (ZMod (2 * k + 1))` for `k ≥ 1`, with
bottom-left entry `x^k y^{k+1}` (`b⁻¹` for `a = x^k`, `b = x^{k+1} y^k`). -/
def oddSqSquare (k : ℕ) :
    Matrix (Fin 3) (Fin 3)
      (Multiplicative (ZMod (2 * k + 1)) × Multiplicative (ZMod (2 * k + 1))) :=
  centeredAbelianSquare
    (Multiplicative.ofAdd (k : ZMod (2 * k + 1)), Multiplicative.ofAdd 0)
    (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (2 * k + 1)),
      Multiplicative.ofAdd (k : ZMod (2 * k + 1)))

private theorem zmod_natCast_ne_zero_of_pos_lt {m c : ℕ} (hc0 : 0 < c) (hcm : c < m) :
    (c : ZMod m) ≠ 0 := by
  have hm0 : NeZero m := ⟨by omega⟩
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hc0 h) (by omega)

private theorem zmod_odd_distinct_three {k : ℕ} (hk : 1 ≤ k) :
    (0 : ZMod (2 * k + 1)) ≠ (k : ZMod (2 * k + 1)) ∧
    (0 : ZMod (2 * k + 1)) ≠ ((k + 1 : ℕ) : ZMod (2 * k + 1)) ∧
    (k : ZMod (2 * k + 1)) ≠ ((k + 1 : ℕ) : ZMod (2 * k + 1)) := by
  have hm0 : NeZero (2 * k + 1) := ⟨by omega⟩
  refine ⟨Ne.symm (zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega)),
    Ne.symm (zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega)), ?_⟩
  intro h
  have h1 : ((k + 1 : ℕ) : ZMod (2 * k + 1)) - (k : ZMod (2 * k + 1)) = 0 := sub_eq_zero.mpr h.symm
  push_cast at h1
  have h1' : (1 : ZMod (2 * k + 1)) = 0 := by simpa using h1
  exact absurd (ZMod.one_eq_zero_iff.mp h1') (by omega)

private def oddSqAddCoords (k : ℕ) (i j : Fin 3) : ZMod (2 * k + 1) × ZMod (2 * k + 1) :=
  match i.val, j.val with
  | 0, 0 => ((k : ZMod (2 * k + 1)), 0)
  | 0, 1 => (0, ((k + 1 : ℕ) : ZMod (2 * k + 1)))
  | 0, _ => (((k + 1 : ℕ) : ZMod (2 * k + 1)), (k : ZMod (2 * k + 1)))
  | 1, 0 => (1, (k : ZMod (2 * k + 1)))
  | 1, 1 => (0, 0)
  | 1, _ => (((2 * k : ℕ) : ZMod (2 * k + 1)), ((k + 1 : ℕ) : ZMod (2 * k + 1)))
  | _, 0 => ((k : ZMod (2 * k + 1)), ((k + 1 : ℕ) : ZMod (2 * k + 1)))
  | _, 1 => (0, (k : ZMod (2 * k + 1)))
  | _, _ => (((k + 1 : ℕ) : ZMod (2 * k + 1)), 0)

private theorem oddSqAddCoords_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (Function.uncurry (oddSqAddCoords k)) := by
  have hm0 : NeZero (2 * k + 1) := ⟨by omega⟩
  obtain ⟨h0k, h0k1, hkk1⟩ := zmod_odd_distinct_three hk
  have h01 : (0 : ZMod (2 * k + 1)) ≠ 1 := by
    intro h
    exact absurd (ZMod.one_eq_zero_iff.mp h.symm) (by omega)
  have h1k1 : (1 : ZMod (2 * k + 1)) ≠ ((k + 1 : ℕ) : ZMod (2 * k + 1)) := by
    intro h
    have : (k : ZMod (2 * k + 1)) = 0 := by
      have hsub : ((k + 1 : ℕ) : ZMod (2 * k + 1)) - 1 = 0 := sub_eq_zero.mpr h.symm
      push_cast at hsub
      simpa using hsub
    exact h0k this.symm
  have h02k : (0 : ZMod (2 * k + 1)) ≠ ((2 * k : ℕ) : ZMod (2 * k + 1)) :=
    Ne.symm (zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega))
  have hk2k : (k : ZMod (2 * k + 1)) ≠ ((2 * k : ℕ) : ZMod (2 * k + 1)) := by
    intro h
    have : (k : ZMod (2 * k + 1)) = 0 := by
      have hsub : ((2 * k : ℕ) : ZMod (2 * k + 1)) - (k : ZMod (2 * k + 1)) = 0 :=
        sub_eq_zero.mpr h.symm
      push_cast at hsub
      have heq : (2 : ZMod (2 * k + 1)) * (k : ZMod (2 * k + 1)) - (k : ZMod (2 * k + 1)) =
          (k : ZMod (2 * k + 1)) := by ring
      rwa [heq] at hsub
    exact h0k this.symm
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp only [Function.uncurry, oddSqAddCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Prod.mk.injEq] at h ⊢
  all_goals
    first
    | exact absurd h.2 h0k
    | exact absurd h.2.symm h0k
    | exact absurd h.2 h0k1
    | exact absurd h.2.symm h0k1
    | exact absurd h.2 hkk1
    | exact absurd h.2.symm hkk1
    | exact absurd h.1 h0k
    | exact absurd h.1.symm h0k
    | exact absurd h.1 h0k1
    | exact absurd h.1.symm h0k1
    | exact absurd h.1 hkk1
    | exact absurd h.1.symm hkk1
    | exact absurd h.1 h01
    | exact absurd h.1.symm h01
    | exact absurd h.1 h1k1
    | exact absurd h.1.symm h1k1
    | exact absurd h.1 h02k
    | exact absurd h.1.symm h02k
    | exact absurd h.1 hk2k
    | exact absurd h.1.symm hk2k

/-- For every `k ≥ 1`, `oddSqSquare k` is a `3 × 3` magic square with magic product `1`. -/
theorem isMagicSquareWith_oddSqSquare {k : ℕ} (hk : 1 ≤ k) :
    IsMagicSquareWith (oddSqSquare k) 1 := by
  have hm0 : NeZero (2 * k + 1) := ⟨by omega⟩
  rw [oddSqSquare, isMagicSquareWith_centeredAbelianSquare_iff]
  have h2k : 2 * (k : ZMod (2 * k + 1)) + 1 = 0 := by
    have hzero : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
    push_cast at hzero
    exact hzero
  have h_e0 : -(k : ZMod (2 * k + 1)) + (k + 1) = 1 := by ring
  have h_e1 : -(k : ZMod (2 * k + 1)) = (k : ZMod (2 * k + 1)) + 1 := by
    rw [neg_eq_iff_add_eq_zero]
    calc
      (k : ZMod (2 * k + 1)) + (k + 1) = 2 * k + 1 := by ring
      _ = 0 := h2k
  have h_e2 : -(k : ZMod (2 * k + 1)) + -(k + 1) = 0 := by
    calc
      -(k : ZMod (2 * k + 1)) + -(k + 1) = -(2 * k + 1) := by ring
      _ = -0 := by rw [h2k]
      _ = 0 := neg_zero
  have h_e3 : (k : ZMod (2 * k + 1)) + -(k + 1) = 2 * k := by
    calc
      (k : ZMod (2 * k + 1)) + -(k + 1) = 2 * k - (2 * k + 1) := by ring
      _ = 2 * k - 0 := by rw [h2k]
      _ = 2 * k := sub_zero _
  have h_e4 : -((k : ZMod (2 * k + 1)) + 1) = k := by
    rw [neg_eq_iff_add_eq_zero]
    calc
      (k : ZMod (2 * k + 1)) + 1 + k = 2 * k + 1 := by ring
      _ = 0 := h2k
  have h_e5 : (k : ZMod (2 * k + 1)) + (k + 1) = 0 := by
    calc
      (k : ZMod (2 * k + 1)) + (k + 1) = 2 * k + 1 := by ring
      _ = 0 := h2k
  let S := centeredAbelianSquare
    (Multiplicative.ofAdd (k : ZMod (2 * k + 1)), Multiplicative.ofAdd (0 : ZMod (2 * k + 1)))
    (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (2 * k + 1)),
      Multiplicative.ofAdd (k : ZMod (2 * k + 1)))
  have hcoords : ∀ i j : Fin 3, ((S i j).1.toAdd, (S i j).2.toAdd) = oddSqAddCoords k i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [S, oddSqAddCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        centeredAbelianSquare_zero_zero, centeredAbelianSquare_zero_one,
        centeredAbelianSquare_zero_two, centeredAbelianSquare_one_zero,
        centeredAbelianSquare_one_one, centeredAbelianSquare_one_two,
        centeredAbelianSquare_two_zero, centeredAbelianSquare_two_one,
        centeredAbelianSquare_two_two, Prod.inv_mk, Prod.mk_mul_mk,
        toAdd_inv, toAdd_ofAdd, toAdd_mul, neg_zero, zero_add]
    all_goals apply Prod.ext <;> (try rfl) <;> push_cast
    all_goals
      first
      | exact h_e0
      | exact h_e1
      | exact h_e2
      | exact h_e3
      | exact h_e4
      | exact h_e5
  intro p q hpq
  apply oddSqAddCoords_injective hk
  simp only [Function.uncurry, ← hcoords]
  exact Prod.ext (congrArg (fun z ↦ z.1.toAdd) hpq) (congrArg (fun z ↦ z.2.toAdd) hpq)

/-- The matrix printed in the proof of Proposition 2.7 (`main.tex`, lines 122–126) for
`C_{2k+1}²`, which has bottom-left entry `x^k y` rather than `x^k y^{k+1}`. -/
def paperOddSqMatrix (k : ℕ) :
    Matrix (Fin 3) (Fin 3)
      (Multiplicative (ZMod (2 * k + 1)) × Multiplicative (ZMod (2 * k + 1))) :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => (Multiplicative.ofAdd (k : ZMod (2 * k + 1)), 1)
    | 0, 1 => (1, Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (2 * k + 1)))
    | 0, _ => (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (2 * k + 1)),
        Multiplicative.ofAdd (k : ZMod (2 * k + 1)))
    | 1, 0 => (Multiplicative.ofAdd 1, Multiplicative.ofAdd (k : ZMod (2 * k + 1)))
    | 1, 1 => (1, 1)
    | 1, _ => (Multiplicative.ofAdd ((2 * k : ℕ) : ZMod (2 * k + 1)),
        Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (2 * k + 1)))
    | _, 0 => (Multiplicative.ofAdd (k : ZMod (2 * k + 1)), Multiplicative.ofAdd 1)
    | _, 1 => (1, Multiplicative.ofAdd (k : ZMod (2 * k + 1)))
    | _, _ => (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod (2 * k + 1)), 1)

/-- For every `k ≥ 1`, `paperOddSqMatrix k` fails to be a magic square because its first and third
row products differ in the second coordinate (`1` vs `y^{k+1} ≠ 1`). -/
theorem not_isMagicSquare_paperOddSqMatrix {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsMagicSquare (paperOddSqMatrix k) := by
  rw [isMagicSquare_three_iff]
  rintro ⟨s, _, hrow, _, _, _⟩
  have hr0 := congrArg (fun z ↦ z.2.toAdd) (hrow 0)
  have hr2 := congrArg (fun z ↦ z.2.toAdd) (hrow 2)
  have hm0 : NeZero (2 * k + 1) := ⟨by omega⟩
  dsimp [paperOddSqMatrix] at hr0 hr2
  simp only [toAdd_one, toAdd_ofAdd, add_zero] at hr0 hr2
  have hk_zero : (k : ZMod (2 * k + 1)) = 0 := by
    have heq := hr2.trans hr0.symm
    push_cast at heq
    linear_combination -heq
  have hk_ne : (k : ZMod (2 * k + 1)) ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_lt (by omega) (by omega)
  exact hk_ne hk_zero

private def zmodFourSqCoords (i j : Fin 3) : ZMod 4 × ZMod 4 :=
  match i.val, j.val with
  | 0, 0 => (1, 0)
  | 0, 1 => (0, 3)
  | 0, _ => (3, 1)
  | 1, 0 => (2, 1)
  | 1, 1 => (0, 0)
  | 1, _ => (2, 3)
  | _, 0 => (1, 3)
  | _, 1 => (0, 1)
  | _, _ => (3, 0)

private theorem zmodFourSqCoords_injective :
    Function.Injective (Function.uncurry zmodFourSqCoords) := by
  decide

private theorem isMagic_zmod_four_prod_self :
    IsMagic (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) 3 := by
  let M := centeredAbelianSquare
    (Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (0 : ZMod 4))
    (Multiplicative.ofAdd (3 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 4))
  have hcoords : ∀ i j : Fin 3, ((M i j).1.toAdd, (M i j).2.toAdd) = zmodFourSqCoords i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, zmodFourSqCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        centeredAbelianSquare_zero_zero, centeredAbelianSquare_zero_one,
        centeredAbelianSquare_zero_two, centeredAbelianSquare_one_zero,
        centeredAbelianSquare_one_one, centeredAbelianSquare_one_two,
        centeredAbelianSquare_two_zero, centeredAbelianSquare_two_one,
        centeredAbelianSquare_two_two, Prod.inv_mk, Prod.mk_mul_mk,
        toAdd_inv, toAdd_ofAdd, toAdd_mul] <;>
      decide
  refine (isMagic_def _ 3).mpr
    ⟨M, ((isMagicSquareWith_centeredAbelianSquare_iff _ _).mpr ?_).isMagicSquare⟩
  intro p q hpq
  apply zmodFourSqCoords_injective
  simp only [Function.uncurry, ← hcoords]
  exact Prod.ext (congrArg (fun z ↦ z.1.toAdd) hpq) (congrArg (fun z ↦ z.2.toAdd) hpq)

/-- For `n > 0`, `Multiplicative (ZMod n) × Multiplicative (ZMod n)` is `3`-magic if and only if
`3 ≤ n`. -/
theorem isMagic_prod_self_multiplicative_zmod_three_iff (n : ℕ) [NeZero n] :
    IsMagic (Multiplicative (ZMod n) × Multiplicative (ZMod n)) 3 ↔ 3 ≤ n := by
  constructor
  · intro h
    have hcard : 9 ≤ n * n := by
      simpa [Nat.card_prod] using pow_two_le_card_of_isMagic h
    nlinarith
  · intro hn
    by_cases hn9 : 9 ≤ n
    · exact ((isMagic_multiplicative_zmod_three_iff n).mpr hn9).prod_left
    · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (isMagic_def _ 3).mpr
          ⟨oddSqSquare 1, (isMagicSquareWith_oddSqSquare le_rfl).isMagicSquare⟩
      · exact isMagic_zmod_four_prod_self
      · exact (isMagic_def _ 3).mpr
          ⟨oddSqSquare 2, (isMagicSquareWith_oddSqSquare (by decide)).isMagicSquare⟩
      · have h3 : IsMagic (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) 3 :=
          (isMagic_def _ 3).mpr
            ⟨oddSqSquare 1, (isMagicSquareWith_oddSqSquare le_rfl).isMagicSquare⟩
        let φ : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) →*
            Multiplicative (ZMod 6) × Multiplicative (ZMod 6) :=
          MonoidHom.prodMap
            (AddMonoidHom.toMultiplicative (zmodAddHomOfDvd (by decide : 3 ∣ 6)))
            (AddMonoidHom.toMultiplicative (zmodAddHomOfDvd (by decide : 3 ∣ 6)))
        exact h3.of_injective_monoidHom φ
          (Prod.map_injective.mpr
            ⟨zmodAddHomOfDvd_injective (by decide : 3 ∣ 6),
              zmodAddHomOfDvd_injective (by decide : 3 ∣ 6)⟩)
      · exact (isMagic_def _ 3).mpr
          ⟨oddSqSquare 3, (isMagicSquareWith_oddSqSquare (by decide)).isMagicSquare⟩
      · let φ : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) →*
            Multiplicative (ZMod 8) × Multiplicative (ZMod 8) :=
          MonoidHom.prodMap
            (AddMonoidHom.toMultiplicative (zmodAddHomOfDvd (by decide : 4 ∣ 8)))
            (AddMonoidHom.toMultiplicative (zmodAddHomOfDvd (by decide : 4 ∣ 8)))
        exact isMagic_zmod_four_prod_self.of_injective_monoidHom φ
          (Prod.map_injective.mpr
            ⟨zmodAddHomOfDvd_injective (by decide : 4 ∣ 8),
              zmodAddHomOfDvd_injective (by decide : 4 ∣ 8)⟩)

private def piFinTwoMulEquiv (G : Type*) [Mul G] : (Fin 2 → G) ≃* G × G where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' f₁ f₂ := rfl

/-- For `n > 0`, `Fin 2 → Multiplicative (ZMod n)` is `3`-magic if and only if `3 ≤ n`. -/
theorem isMagic_pi_fin_two_multiplicative_zmod_three_iff (n : ℕ) [NeZero n] :
    IsMagic (Fin 2 → Multiplicative (ZMod n)) 3 ↔ 3 ≤ n := by
  rw [isMagic_iff_of_mulEquiv (piFinTwoMulEquiv (Multiplicative (ZMod n))),
    isMagic_prod_self_multiplicative_zmod_three_iff]

/-- For `n > 0`, `Fin 3 → Multiplicative (ZMod n)` is `3`-magic if and only if `3 ≤ n`. -/
theorem isMagic_pi_fin_three_multiplicative_zmod_three_iff (n : ℕ) [NeZero n] :
    IsMagic (Fin 3 → Multiplicative (ZMod n)) 3 ↔ 3 ≤ n := by
  constructor
  · intro h
    have hcard : 9 ≤ n ^ 3 := by
      simpa using pow_two_le_card_of_isMagic h
    by_contra hlt
    have hn0 : n ≠ 0 := NeZero.ne n
    have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl <;> omega
  · intro hn
    exact ((isMagic_pi_fin_two_multiplicative_zmod_three_iff n).mpr hn).pi_of_le (by decide)

/-! ### Proposition 2.8: `Cₙ × C_{n²}` -/

/-- For `n > 0`, `Multiplicative (ZMod n) × Multiplicative (ZMod (n ^ 2))` is `3`-magic if and
only if `3 ≤ n`. -/
theorem isMagic_multiplicative_zmod_prod_sq_three_iff (n : ℕ) [NeZero n] :
    IsMagic (Multiplicative (ZMod n) × Multiplicative (ZMod (n ^ 2))) 3 ↔ 3 ≤ n := by
  constructor
  · intro h
    have hcard : 9 ≤ n * n ^ 2 := by
      simpa [Nat.card_prod] using pow_two_le_card_of_isMagic h
    by_contra hlt
    have hn0 : n ≠ 0 := NeZero.ne n
    have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl <;> omega
  · intro hn
    have hn9 : 9 ≤ n ^ 2 := by nlinarith
    exact ((isMagic_multiplicative_zmod_three_iff (n ^ 2)).mpr hn9).prod_right

end Papers.arxiv_2308_01858

end

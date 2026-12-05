module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan,
   "A conjecture by Bienvenu and Geroldinger on power monoids", arXiv:2310.17713,
   https://arxiv.org/abs/2310.17713 (DOI: https://doi.org/10.1090/proc/16732).
   Original paper copyright (c) 2023-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.Rigidity
public import Papers.arxiv_2310_17713.SumsetStabilization

import Mathlib.Tactic.NormNum

/-!
# Section 2 (Part II): Rigidity of Reduced Finitary Power Monoids of Puiseux and Numerical Monoids

This module formalizes the remaining results of Section 2 of Tringali and Yan's paper *A
conjecture by Bienvenu and Geroldinger on power monoids*
(`sect_2.tex`):

1. Lemma `lem:2-element-sets-to-2-elements-sets`: every additive isomorphism between the reduced
   finitary power monoids of two Puiseux monoids `S₁, S₂ : AddSubmonoid ℚ≥0` sends `{0, a}` to
   `{0, b}` (preserving $2$-element sets).
2. Lemma `lem:max-is-homomorphism`: for every isomorphism `φ` and `a₁, a₂ : S₁`, if
   `φ {0, a₁} = {0, b₁}` and `φ {0, a₂} = {0, b₂}`, then `φ {0, a₁ + a₂} = {0, b₁ + b₂}`.
3. Theorem `thm:Bienvenu-Geroldinger-conjecture`: the reduced finitary power monoids of two
   Puiseux monoids `S₁` and `S₂` are isomorphic if and only if `S₁` and `S₂` are isomorphic.
4. Corollary (unlabelled): the reduced finitary power monoids of two numerical semigroups `S₁` and
   `S₂` are isomorphic if and only if `S₁ = S₂`.
5. Concrete non-vacuity and boundary witnesses (`⟨2, 3⟩` vs `⟨3, 4, 5⟩`, and `⟨1/2, 1/3⟩` vs
   `⟨1, 2/3⟩`).

## Main declarations

- `ReducedFinAddPowerMonoid.equiv_pair_eq_pair_of_ne_zero`,
  `ReducedFinAddPowerMonoid.equiv_ncard_eq_two`: Lemma `lem:2-element-sets-to-2-elements-sets`.
- `ReducedFinAddPowerMonoid.equiv_pair_add_eq`,
  `ReducedFinAddPowerMonoid.addEquivOfPowerEquiv`: Lemma `lem:max-is-homomorphism`.
- `AddSubmonoid.puiseux_reducedFinAddPowerMonoid_equiv_iff`: Theorem
  `thm:Bienvenu-Geroldinger-conjecture`.
- `AddSubmonoid.IsNumericalSemigroup.reducedFinAddPowerMonoid_equiv_iff`: Corollary for numerical
  monoids.
- `AddSubmonoid.not_nonempty_reducedFinAddPowerMonoid_two_three_three_four_five`,
  `AddSubmonoid.exists_ne_puiseux_nonempty_reducedFinAddPowerMonoid_equiv`: concrete witnesses.

## Source correspondence

- `sect_2.tex`:
  - `\label{lem:2-element-sets-to-2-elements-sets}`:
    `ReducedFinAddPowerMonoid.equiv_pair_eq_pair_of_ne_zero`,
    `ReducedFinAddPowerMonoid.equiv_ncard_eq_two`.
  - `\label{lem:max-is-homomorphism}`:
    `ReducedFinAddPowerMonoid.equiv_pair_add_eq`,
    `ReducedFinAddPowerMonoid.addEquivOfPowerEquiv`.
  - `\label{thm:Bienvenu-Geroldinger-conjecture}`:
    `AddSubmonoid.puiseux_reducedFinAddPowerMonoid_equiv_iff`.
  - Unlabelled Corollary (numerical monoids):
    `AddSubmonoid.IsNumericalSemigroup.reducedFinAddPowerMonoid_equiv_iff`.
-/

@[expose] public section

open scoped Pointwise NNRat

namespace Papers.arxiv_2310_17713

open _root_.ReducedFinAddPowerMonoid

namespace ReducedFinAddPowerMonoid

section SubmonoidHelpers

private lemma maxElem_submonoid_add {S : AddSubmonoid ℚ≥0} (X Y : ReducedFinAddPowerMonoid S) :
    maxElem (X + Y) = maxElem X + maxElem Y := by
  apply Subtype.ext
  rw [coe_maxElem_submonoid, map_add, maxElem_add, ← coe_maxElem_submonoid,
    ← coe_maxElem_submonoid]
  rfl

private lemma maxElem_submonoid_nsmul {S : AddSubmonoid ℚ≥0} (k : ℕ)
    (X : ReducedFinAddPowerMonoid S) :
    maxElem (k • X) = k • maxElem X := by
  apply Subtype.ext
  rw [coe_maxElem_submonoid, map_nsmul, maxElem_nsmul, ← coe_maxElem_submonoid]
  simp

private lemma maxElem_submonoid_eq_zero_iff {S : AddSubmonoid ℚ≥0}
    {X : ReducedFinAddPowerMonoid S} : maxElem X = 0 ↔ X = 0 :=
  maxElem_eq_zero_iff_of_nonneg (fun x ↦ show (0 : ℚ≥0) ≤ x.1 from x.1.2)

private lemma mem_nsmul_pair {M : Type*} [AddCommMonoid M] {a x : M} {k : ℕ}
    (hx : x ∈ k • pair a) : ∃ j ≤ k, x = j • a := by
  induction k generalizing x with
  | zero =>
    rw [zero_nsmul, mem_zero_iff] at hx
    exact ⟨0, le_rfl, by simpa using hx⟩
  | succ k ih =>
    rw [succ_nsmul, mem_add] at hx
    obtain ⟨u, hu, y, hy, rfl⟩ := hx
    obtain ⟨j, hjk, rfl⟩ := ih hu
    rcases mem_pair_iff.mp hy with rfl | rfl
    · exact ⟨j, Nat.le_succ_of_le hjk, by simp⟩
    · exact ⟨j + 1, Nat.succ_le_succ hjk, by rw [succ_nsmul]⟩

end SubmonoidHelpers

/-! ### Lemma 2.3: Preservation of 2-element sets -/

section TwoElementSets

/-- **Lemma (`lem:2-element-sets-to-2-elements-sets`, pair form)**: an additive isomorphism `φ`
between reduced FPMs of Puiseux monoids `S₁, S₂ : AddSubmonoid ℚ≥0` sends `{0, a}` (`a ≠ 0`) to
`{0, b}` with `b = (φ (pair a)).maxElem ≠ 0`. -/
theorem equiv_pair_eq_pair_of_ne_zero {S₁ S₂ : AddSubmonoid ℚ≥0}
    (φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) {a : S₁} (ha : a ≠ 0) :
    ∃ b : S₂, b ≠ 0 ∧ φ (pair a) = pair b := by
  let B := φ (pair a)
  let b := maxElem B
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h0 : φ (pair a) = φ 0 := h.trans (map_zero φ).symm
    exact ha (pair_eq_zero_iff.mp (φ.injective h0))
  have hb_ne : b ≠ 0 := fun h ↦ hB_ne (maxElem_submonoid_eq_zero_iff.mp h)
  obtain ⟨k, hk⟩ := eventually_succ_nsmul_eq_add_pair_maxElem_submonoid B
  have hstab := hk k le_rfl
  let A := φ.symm (pair b)
  have hA_eq : (k + 1) • pair a = k • pair a + A := by
    apply φ.injective
    rw [map_add, map_nsmul, map_nsmul]
    simp only [A, AddEquiv.apply_symm_apply]
    exact hstab
  have ha_nn : (0 : S₁) ≤ a := show (0 : ℚ≥0) ≤ a.1 from a.1.2
  have ha_pos : (0 : ℚ≥0) < a.1 := lt_of_le_of_ne a.1.2 (fun h ↦ ha (Subtype.ext h.symm))
  have hmax_lhs : maxElem ((k + 1) • pair a) = (k + 1) • a := by
    rw [maxElem_submonoid_nsmul, maxElem_pair ha_nn]
  have hmax_rhs : maxElem (k • pair a + A) = k • a + maxElem A := by
    rw [maxElem_submonoid_add, maxElem_submonoid_nsmul, maxElem_pair ha_nn]
  have hAmax_eq : maxElem A = a := by
    have heq := congrArg maxElem hA_eq
    rw [hmax_lhs, hmax_rhs, succ_nsmul] at heq
    apply Subtype.ext
    have heq' : (k • (a : ℚ≥0)) + (a : ℚ≥0) = (k • (a : ℚ≥0)) + ((maxElem A : S₁) : ℚ≥0) := by
      simpa only [AddSubmonoidClass.coe_nsmul, AddSubmonoid.coe_add] using congrArg Subtype.val heq
    exact (add_left_cancel heq').symm
  have hA_eq_pair : A = pair a := by
    ext x
    constructor
    · intro hx
      have hx_in : x ∈ (k + 1) • pair a := by
        rw [hA_eq]
        exact mem_add.mpr ⟨0, (k • pair a).zero_mem, x, hx, zero_add x⟩
      obtain ⟨j, _, hj_eq⟩ := mem_nsmul_pair hx_in
      have hx_le : (x : ℚ≥0) ≤ a.1 := hAmax_eq ▸ (le_maxElem hx)
      have hj_le_1 : j ≤ 1 := by
        have hjmul : (j : ℚ≥0) * a.1 ≤ (1 : ℚ≥0) * a.1 := by
          simpa only [hj_eq, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, one_mul] using hx_le
        exact_mod_cast le_of_mul_le_mul_right hjmul ha_pos
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj_le_1 with rfl | rfl
      · rw [hj_eq, zero_nsmul]
        exact mem_pair_iff.mpr (Or.inl rfl)
      · rw [hj_eq, one_nsmul]
        exact mem_pair_iff.mpr (Or.inr rfl)
    · intro hx
      rcases mem_pair_iff.mp hx with rfl | rfl
      · exact A.zero_mem
      · rw [← hAmax_eq]
        exact maxElem_mem A
  refine ⟨b, hb_ne, ?_⟩
  calc φ (pair a) = φ A := by rw [hA_eq_pair]
    _ = pair b := φ.apply_symm_apply (pair b)

/-- Every additive isomorphism `φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂`
between reduced FPMs of Puiseux monoids maps any $2$-element set `X` (`X.ncard = 2`) to a
$2$-element set. -/
theorem equiv_ncard_eq_two {S₁ S₂ : AddSubmonoid ℚ≥0}
    (φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂)
    {X : ReducedFinAddPowerMonoid S₁} (hX : (X : Set S₁).ncard = 2) :
    ((φ X : ReducedFinAddPowerMonoid S₂) : Set S₂).ncard = 2 := by
  obtain ⟨a, ha, rfl⟩ := ncard_eq_two_iff.mp hX
  obtain ⟨b, hb, hfb⟩ := equiv_pair_eq_pair_of_ne_zero φ ha
  rw [hfb]
  exact ncard_pair hb

lemma equiv_pair_eq_pair_maxElem {S₁ S₂ : AddSubmonoid ℚ≥0}
    (φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) (a : S₁) :
    φ (pair a) = pair (maxElem (φ (pair a))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · obtain ⟨b, _, hb⟩ := equiv_pair_eq_pair_of_ne_zero φ ha
    have hb_nn : (0 : S₂) ≤ b := show (0 : ℚ≥0) ≤ b.1 from b.1.2
    rw [hb, maxElem_pair hb_nn]

end TwoElementSets

/-! ### Lemma 2.4: Additivity of `a ↦ max φ({0, a})` -/

section MaxHomomorphism

/-- **Lemma (`lem:max-is-homomorphism`, combined form)**: given an isomorphism
`φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂` between reduced FPMs of
Puiseux monoids and `a₁, a₂ : S₁`, there exist `b₁, b₂ : S₂` with `φ (pair a₁) = pair b₁`,
`φ (pair a₂) = pair b₂`, and `φ (pair (a₁ + a₂)) = pair (b₁ + b₂)`. -/
theorem equiv_pair_add_eq {S₁ S₂ : AddSubmonoid ℚ≥0}
    (φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) (a₁ a₂ : S₁) :
    ∃ b₁ b₂ : S₂,
      φ (pair a₁) = pair b₁ ∧
      φ (pair a₂) = pair b₂ ∧
      φ (pair (a₁ + a₂)) = pair (b₁ + b₂) := by
  let A : ReducedFinAddPowerMonoid S₁ := pair a₁ + pair a₂
  let B : ReducedFinAddPowerMonoid S₂ := φ A
  let a₀ : S₁ := a₁ + a₂
  let b₁ : S₂ := maxElem (φ (pair a₁))
  let b₂ : S₂ := maxElem (φ (pair a₂))
  let b₀ : S₂ := maxElem (φ (pair a₀))
  have h1 : φ (pair a₁) = pair b₁ := equiv_pair_eq_pair_maxElem φ a₁
  have h2 : φ (pair a₂) = pair b₂ := equiv_pair_eq_pair_maxElem φ a₂
  have h0 : φ (pair a₀) = pair b₀ := equiv_pair_eq_pair_maxElem φ a₀
  have ha₁_nn : (0 : S₁) ≤ a₁ := show (0 : ℚ≥0) ≤ a₁.1 from a₁.1.2
  have ha₂_nn : (0 : S₁) ≤ a₂ := show (0 : ℚ≥0) ≤ a₂.1 from a₂.1.2
  have hAmax : maxElem A = a₀ := by
    rw [show A = pair a₁ + pair a₂ from rfl, maxElem_submonoid_add,
      maxElem_pair ha₁_nn, maxElem_pair ha₂_nn]
  obtain ⟨k, hk⟩ := eventually_succ_nsmul_eq_add_pair_maxElem_submonoid A
  have hstabA := hk k le_rfl
  rw [hAmax] at hstabA
  have hB_eq : B = pair b₁ + pair b₂ := by
    simp only [B, A, map_add, h1, h2]
  have hstabB : (k + 1) • B = k • B + pair b₀ := by
    have := congrArg φ hstabA
    simpa only [B, map_add, map_nsmul, h0] using this
  have hb₀_nn : (0 : S₂) ≤ b₀ := show (0 : ℚ≥0) ≤ b₀.1 from b₀.1.2
  have hb₁_nn : (0 : S₂) ≤ b₁ := show (0 : ℚ≥0) ≤ b₁.1 from b₁.1.2
  have hb₂_nn : (0 : S₂) ≤ b₂ := show (0 : ℚ≥0) ≤ b₂.1 from b₂.1.2
  have hb_eq_Bmax : b₀ = maxElem B := by
    have hmax := congrArg maxElem hstabB
    rw [maxElem_submonoid_nsmul, maxElem_submonoid_add, maxElem_submonoid_nsmul,
      maxElem_pair hb₀_nn, succ_nsmul] at hmax
    apply Subtype.ext
    have hmax' :
        k • ((maxElem B : S₂) : ℚ≥0) + ((maxElem B : S₂) : ℚ≥0) =
          k • ((maxElem B : S₂) : ℚ≥0) + (b₀ : ℚ≥0) := by
      simpa only [AddSubmonoidClass.coe_nsmul, AddSubmonoid.coe_add] using
        congrArg Subtype.val hmax
    exact (add_left_cancel hmax').symm
  have hBmax : maxElem B = b₁ + b₂ := by
    rw [hB_eq, maxElem_submonoid_add, maxElem_pair hb₁_nn, maxElem_pair hb₂_nn]
  have hb₀_eq : b₀ = b₁ + b₂ := hb_eq_Bmax.trans hBmax
  refine ⟨b₁, b₂, h1, h2, ?_⟩
  rw [← hb₀_eq]
  exact h0

/-- **Lemma (`lem:max-is-homomorphism`, implication form)**: if `φ (pair a₁) = pair b₁` and
`φ (pair a₂) = pair b₂`, then `φ (pair (a₁ + a₂)) = pair (b₁ + b₂)`. -/
theorem equiv_pair_add_of_eq {S₁ S₂ : AddSubmonoid ℚ≥0}
    (φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) {a₁ a₂ : S₁}
    {b₁ b₂ : S₂} (h₁ : φ (pair a₁) = pair b₁) (h₂ : φ (pair a₂) = pair b₂) :
    φ (pair (a₁ + a₂)) = pair (b₁ + b₂) := by
  obtain ⟨b₁', b₂', h₁', h₂', hadd⟩ := equiv_pair_add_eq φ a₁ a₂
  obtain rfl : b₁ = b₁' := pair_inj.mp (h₁.symm.trans h₁')
  obtain rfl : b₂ = b₂' := pair_inj.mp (h₂.symm.trans h₂')
  exact hadd

/-- Given an additive isomorphism `φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂`
between reduced FPMs of Puiseux monoids, the map `a ↦ (φ (pair a)).maxElem` is an additive
isomorphism `S₁ ≃+ S₂`. -/
noncomputable def addEquivOfPowerEquiv {S₁ S₂ : AddSubmonoid ℚ≥0}
    (φ : ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) : S₁ ≃+ S₂ where
  toFun a := maxElem (φ (pair a))
  invFun b := maxElem (φ.symm (pair b))
  left_inv a := by
    have ha_nn : (0 : S₁) ≤ a := show (0 : ℚ≥0) ≤ a.1 from a.1.2
    dsimp only
    rw [← equiv_pair_eq_pair_maxElem φ a, φ.symm_apply_apply, maxElem_pair ha_nn]
  right_inv b := by
    have hb_nn : (0 : S₂) ≤ b := show (0 : ℚ≥0) ≤ b.1 from b.1.2
    dsimp only
    rw [← equiv_pair_eq_pair_maxElem φ.symm b, φ.apply_symm_apply, maxElem_pair hb_nn]
  map_add' a₁ a₂ := by
    have h := equiv_pair_add_of_eq φ (equiv_pair_eq_pair_maxElem φ a₁)
      (equiv_pair_eq_pair_maxElem φ a₂)
    have h₀ := equiv_pair_eq_pair_maxElem φ (a₁ + a₂)
    exact pair_inj.mp (h₀.symm.trans h)

end MaxHomomorphism

end ReducedFinAddPowerMonoid

namespace AddSubmonoid

open _root_.AddSubmonoid

/-! ### Theorem 2.5 & Corollary 2.6: Bienvenu–Geroldinger conjecture -/

/-- **Main Theorem (`thm:Bienvenu-Geroldinger-conjecture`)**: the reduced finitary power monoids
of two Puiseux monoids `S₁, S₂ : AddSubmonoid ℚ≥0` are isomorphic if and only if `S₁` and `S₂`
are isomorphic as additive monoids. -/
theorem puiseux_reducedFinAddPowerMonoid_equiv_iff (S₁ S₂ : AddSubmonoid ℚ≥0) :
    Nonempty (ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) ↔
      Nonempty (S₁ ≃+ S₂) :=
  ⟨fun ⟨φ⟩ ↦ ⟨ReducedFinAddPowerMonoid.addEquivOfPowerEquiv φ⟩,
    fun ⟨e⟩ ↦ ⟨ReducedFinAddPowerMonoid.congr e⟩⟩

/-- **Corollary (Bienvenu–Geroldinger conjecture for numerical monoids)**: the reduced finitary
power monoids of two numerical semigroups `S₁, S₂ : AddSubmonoid ℕ` are isomorphic if and only
if `S₁ = S₂`. -/
theorem IsNumericalSemigroup.reducedFinAddPowerMonoid_equiv_iff {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (h₂ : S₂.IsNumericalSemigroup) :
    Nonempty (ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) ↔ S₁ = S₂ := by
  let ι : ℕ →+ ℚ≥0 := Nat.castAddMonoidHom ℚ≥0
  have hι : Function.Injective ι := Nat.cast_injective
  let e₁ : S₁ ≃+ S₁.map ι := equivMapOfInjective S₁ ι hι
  let e₂ : S₂ ≃+ S₂.map ι := equivMapOfInjective S₂ ι hι
  have hbridge :
      Nonempty (ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) ↔
        Nonempty (ReducedFinAddPowerMonoid (S₁.map ι) ≃+
          ReducedFinAddPowerMonoid (S₂.map ι)) := by
    let F₁ := ReducedFinAddPowerMonoid.congr e₁
    let F₂ := ReducedFinAddPowerMonoid.congr e₂
    exact ⟨fun ⟨φ⟩ ↦ ⟨(F₁.symm.trans φ).trans F₂⟩, fun ⟨ψ⟩ ↦ ⟨(F₁.trans ψ).trans F₂.symm⟩⟩
  have hpuiseux := puiseux_reducedFinAddPowerMonoid_equiv_iff (S₁.map ι) (S₂.map ι)
  have hequiv_nat : Nonempty (S₁.map ι ≃+ S₂.map ι) ↔ Nonempty (S₁ ≃+ S₂) :=
    ⟨fun ⟨f⟩ ↦ ⟨(e₁.trans f).trans e₂.symm⟩, fun ⟨f⟩ ↦ ⟨(e₁.symm.trans f).trans e₂⟩⟩
  exact hbridge.trans
    (hpuiseux.trans (hequiv_nat.trans (IsNumericalSemigroup.nonempty_addEquiv_iff h₁ h₂)))

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for the numerical-monoid corollary: `⟨2, 3⟩` and `⟨3, 4, 5⟩` are distinct
numerical semigroups, so their reduced finitary power monoids are not isomorphic. -/
theorem not_nonempty_reducedFinAddPowerMonoid_two_three_three_four_five :
    IsEmpty (ReducedFinAddPowerMonoid (closure ({2, 3} : Set ℕ)) ≃+
      ReducedFinAddPowerMonoid (closure ({3, 4, 5} : Set ℕ))) := by
  refine ⟨fun φ ↦ ?_⟩
  have h₁ : (closure ({2, 3} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)
  have h₂ : (closure ({3, 4, 5} : Set ℕ)).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_closure_iff]
    apply Nat.dvd_one.mp
    have h3 : Nat.setGcd ({3, 4, 5} : Set ℕ) ∣ 3 := Nat.setGcd_dvd_of_mem (by simp)
    have h4 : Nat.setGcd ({3, 4, 5} : Set ℕ) ∣ 4 := Nat.setGcd_dvd_of_mem (by simp)
    exact (Nat.dvd_add_iff_right h3).mpr h4
  have heq := (IsNumericalSemigroup.reducedFinAddPowerMonoid_equiv_iff h₁ h₂).mp ⟨φ⟩
  have h2_in : (2 : ℕ) ∈ closure ({2, 3} : Set ℕ) := subset_closure (by simp)
  rw [heq] at h2_in
  have hge3 : ∀ x ∈ closure ({3, 4, 5} : Set ℕ), x = 0 ∨ 3 ≤ x := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add u v _ _ ihu ihv =>
      rcases ihu with rfl | hu <;> rcases ihv with rfl | hv <;> omega
  rcases hge3 2 h2_in with h | h <;> omega

/-- Sharpness witness distinguishing Puiseux monoids from numerical monoids: the Puiseux monoids
`⟨1/2, 1/3⟩` and `⟨1, 2/3⟩` are unequal subsets of `ℚ≥0`, yet are additively isomorphic (via
`x ↦ 2 * x`), and therefore have isomorphic reduced finitary power monoids. -/
theorem exists_ne_puiseux_nonempty_reducedFinAddPowerMonoid_equiv :
    let S₁ : AddSubmonoid ℚ≥0 := closure ({(1 : ℚ≥0) / 2, 1 / 3} : Set ℚ≥0)
    let S₂ : AddSubmonoid ℚ≥0 := closure ({(1 : ℚ≥0), 2 / 3} : Set ℚ≥0)
    S₁ ≠ S₂ ∧ Nonempty (ReducedFinAddPowerMonoid S₁ ≃+ ReducedFinAddPowerMonoid S₂) := by
  intro S₁ S₂
  have hne : S₁ ≠ S₂ := by
    intro heq
    have hhalf_in : ((1 : ℚ≥0) / 2) ∈ S₂ := heq ▸ subset_closure (by simp)
    have hS₂_form : ∀ x ∈ S₂, x = 0 ∨ (2 : ℚ≥0) / 3 ≤ x := by
      intro x hx
      induction hx using closure_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · right
          rw [← NNRat.coe_le_coe]
          push_cast
          norm_num
        · exact Or.inr le_rfl
      | zero => exact Or.inl rfl
      | add u v _ _ ihu ihv =>
        rcases ihu with rfl | hu <;> rcases ihv with rfl | hv
        · exact Or.inl (add_zero 0)
        · exact Or.inr (by simpa using hv)
        · exact Or.inr (by simpa using hu)
        · exact Or.inr (le_add_of_le_of_nonneg hu v.2)
    rcases hS₂_form ((1 : ℚ≥0) / 2) hhalf_in with h | h
    · rw [← NNRat.coe_inj] at h
      push_cast at h
      norm_num at h
    · rw [← NNRat.coe_le_coe] at h
      push_cast at h
      norm_num at h
  refine ⟨hne, (puiseux_reducedFinAddPowerMonoid_equiv_iff S₁ S₂).mpr ⟨?_⟩⟩
  let mulTwo : ℚ≥0 →+ ℚ≥0 := AddMonoidHom.mulLeft 2
  have hmap : S₁.map mulTwo = S₂ := by
    apply le_antisymm
    · rw [AddSubmonoid.map_le_iff_le_comap, AddSubmonoid.closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · change mulTwo ((1 : ℚ≥0) / 2) ∈ S₂
        have h1 : mulTwo ((1 : ℚ≥0) / 2) = 1 := by
          apply NNRat.ext
          change ((2 * ((1 : ℚ≥0) / 2) : ℚ≥0) : ℚ) = ((1 : ℚ≥0) : ℚ)
          push_cast
          norm_num
        rw [h1]
        exact subset_closure (by simp)
      · change mulTwo ((1 : ℚ≥0) / 3) ∈ S₂
        have h23 : mulTwo ((1 : ℚ≥0) / 3) = 2 / 3 := by
          apply NNRat.ext
          change ((2 * ((1 : ℚ≥0) / 3) : ℚ≥0) : ℚ) = (((2 : ℚ≥0) / 3 : ℚ≥0) : ℚ)
          push_cast
          norm_num
        rw [h23]
        exact subset_closure (by simp)
    · rw [AddSubmonoid.closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · refine ⟨(1 : ℚ≥0) / 2, subset_closure (by simp), ?_⟩
        apply NNRat.ext
        change ((2 * ((1 : ℚ≥0) / 2) : ℚ≥0) : ℚ) = ((1 : ℚ≥0) : ℚ)
        push_cast
        norm_num
      · refine ⟨(1 : ℚ≥0) / 3, subset_closure (by simp), ?_⟩
        apply NNRat.ext
        change ((2 * ((1 : ℚ≥0) / 3) : ℚ≥0) : ℚ) = (((2 : ℚ≥0) / 3 : ℚ≥0) : ℚ)
        push_cast
        norm_num
  have hinj : Function.Injective mulTwo := fun x y h ↦ by
    change 2 * x = 2 * y at h
    exact mul_left_cancel₀ (by decide : (2 : ℚ≥0) ≠ 0) h
  exact hmap ▸ equivMapOfInjective S₁ mulTwo hinj

end AddSubmonoid

end Papers.arxiv_2310_17713

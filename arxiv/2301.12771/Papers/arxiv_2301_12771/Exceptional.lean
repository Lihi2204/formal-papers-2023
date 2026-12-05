module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2301_12771.CharacteristicPlane

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Exceptional Classes, Characteristic Permutations, and Regular $r$-Gons

Formalization of Section 2.4 part 1 (exceptional sets and classes, characteristic permutations
$G_B$, linear-polynomial stabilizers $H_B$, regular $r$-gons, and the classification of
exceptional sets) of Riccardo Camerlo and Carla Massaza, *Reducibility by polynomial functions*
(`arXiv:2301.12771v1`, `main.tex`, lines 740–1073).

## Main declarations

- **Exceptional sets & characteristic permutations**: `IsExceptionalSet`, `IsExceptionalClass`,
  `enumPermIso`, `diffQuotient`, `isExceptionalSet_tfae`, `IsCharPerm`, `charPermGroup`,
  `charSlopeHom`, `charLinearPoly`, `charPolyGroup`, `charPolyGroup_eq_stabilizer`,
  `charPermEquivPoly`, `charSlopeHom_injective`, `charNumber_mul_card_charPermGroup_eq_factorial`,
  `eq_one_of_fix_two`, `isExceptionalSet_iff_exists_prime_charPerm`,
  `isPrimitiveRoot_charSlope_of_cycle`, `exists_cycle_length_charPerm`, `instIsCyclicCharPermGroup`,
  `card_charPermGroup_dvd`.
- **Regular $r$-gons & classification**: `IsRegularStarGon`, `IsRegularGon`, `tupleBarycenter`,
  `setBarycenter`, `isPrimitiveRoot_of_isRegularStarGon`,
  `fixedPoint_eq_tupleBarycenter_of_isRegularStarGon`, `isExceptionalSet_iff_union_regularGon`,
  `exists_finSubsetSet_card_charPermGroup_eq`, `exists_enumPermIso_charPerm_iff`,
  `range_charNumber_eq`, `mem_charPermGroup_of_orderOf_eq_two_iff`.

## Source correspondence

- `\label{defexcsetclass}`–`\label{witntwo}`: `IsExceptionalSet`, `IsExceptionalClass`,
  `charPlane_eq_charPlane_one_iff_lambdaCoord`, `enumPermIso`, `enumPermIso_conj`, `diffQuotient`,
  `isExceptionalSet_tfae`, `IsCharPerm`, `charPermGroup`, `charSlopeHom`, `charLinearPoly`,
  `charPolyGroup`, `charPolyGroup_eq_stabilizer`, `charPermEquivPoly`, `charSlopeHom_injective`,
  `charNumber_mul_card_charPermGroup_eq_factorial`, `eq_one_of_fix_two`,
  `isExceptionalSet_iff_exists_prime_charPerm`, `isPrimitiveRoot_charSlope_of_cycle`,
  `exists_cycle_length_charPerm`, `instIsCyclicCharPermGroup`, `card_charPermGroup_dvd`,
  `IsRegularStarGon`, `IsRegularGon`, `tupleBarycenter`, `setBarycenter`,
  `isPrimitiveRoot_of_isRegularStarGon`, `fixedPoint_eq_tupleBarycenter_of_isRegularStarGon`,
  `isExceptionalSet_iff_union_regularGon`, `exists_finSubsetSet_card_charPermGroup_eq`,
  `exists_enumPermIso_charPerm_iff`, `range_charNumber_eq`,
  `mem_charPermGroup_of_orderOf_eq_two_iff`.

## Formalization Notes

- `main.tex` lines 1036–1047 (proof of `\label{orderexcp}`,
  `arXiv:2301.12771v1`): regular $r$-gons require $r \ge 2$, and for $r = 1$ ($1 \mid n$) the
  formula $C_h = \{h, \varepsilon h, \dots, \varepsilon^{r-1}h\}$ yields $B = \{1, \dots, n\}$,
  which has nontrivial involution symmetry (`erratum_orderexcp_arithProg_card_ne_one` in
  `LargeAntichains.lean`); `r = 1` is proved separately via `{0, \dots, n - 2, 2n}`
  (`exists_finSubsetSet_card_charPermGroup_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open Polynomial Set

/-! ### Exceptional sets, characteristic permutations, and regular $r$-gons (Section 2.4) -/

section ExceptionalClasses

private lemma two_le_card_fin_iff {n : ℕ} (hn : 2 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]

/-- `B ∈ FinSubsetSet k n` is exceptional if `charNumber n B < n!`. -/
def IsExceptionalSet {k : Type*} [Field k] (n : ℕ) (B : Set k) : Prop :=
  3 ≤ n ∧ B ∈ FinSubsetSet k n ∧ charNumber (k := k) n B < n.factorial

lemma isExceptionalSet_def {k : Type*} [Field k] (n : ℕ) (B : Set k) :
    IsExceptionalSet (k := k) n B =
      (3 ≤ n ∧ B ∈ FinSubsetSet k n ∧ charNumber (k := k) n B < n.factorial) := rfl

@[simp, grind =] lemma isExceptionalSet_iff {k : Type*} [Field k] {n : ℕ} {B : Set k} :
    IsExceptionalSet (k := k) n B ↔
      3 ≤ n ∧ B ∈ FinSubsetSet k n ∧ charNumber (k := k) n B < n.factorial := Iff.rfl

/-- `Θ : SigmaFin k n` is an exceptional class if its representatives are exceptional sets. -/
def IsExceptionalClass {k : Type*} [Field k] {n : ℕ} (Θ : SigmaFin k n) : Prop :=
  ∃ B : Set k, PolyClass.mk B = Θ.1 ∧ IsExceptionalSet (k := k) n B

lemma isExceptionalClass_def {k : Type*} [Field k] {n : ℕ} (Θ : SigmaFin k n) :
    IsExceptionalClass Θ = ∃ B : Set k, PolyClass.mk B = Θ.1 ∧ IsExceptionalSet (k := k) n B := rfl

@[simp, grind =] lemma isExceptionalClass_mk {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsExceptionalClass (SigmaFin.mk B hB) ↔ IsExceptionalSet (k := k) n B := by
  refine ⟨fun ⟨A, hA, hex⟩ ↦ ⟨hex.1, hB, ?_⟩, fun hex ↦ ⟨B, rfl, hex⟩⟩
  rw [← charNumber_eq_of_polyBireducible hex.2.1 hB (PolyClass.eq_iff.mp (by simpa using hA))]
  exact hex.2.2

/-- Equation `\label{precrucialrel}` / `\label{crucialrel}`: `charPlane b σ = charPlane b 1` iff
`lambdaCoord hn (b ∘ σ) = lambdaCoord hn b`. -/
lemma charPlane_eq_charPlane_one_iff_lambdaCoord {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) :
    charPlane b σ = charPlane b 1 ↔ lambdaCoord hn (b ∘ σ) = lambdaCoord hn b :=
  charPlane_one_eq_iff_lambdaCoord_eq hn (hb.comp σ.injective) hb

/-- Group isomorphism `Sym(B) ≃* Sym_n` induced by an injective enumeration `b` of `B`:
`τ(b j) = b((enumPermIso hb hb_rng τ) j)`. -/
noncomputable def enumPermIso {k : Type*} {n : ℕ} {B : Set k} {b : Fin n → k}
    (hb : Function.Injective b) (hb_rng : Set.range b = B) :
    Equiv.Perm B ≃* Equiv.Perm (Fin n) :=
  let e : Fin n ≃ B :=
    Equiv.ofBijective (fun j ↦ ⟨b j, hb_rng ▸ Set.mem_range_self j⟩)
      ⟨fun _ _ h ↦ hb (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
        let ⟨j, hj⟩ := hb_rng ▸ hy; ⟨j, Subtype.ext hj⟩⟩
  { toFun := fun τ ↦ e.symm.permCongr τ
    invFun := fun σ ↦ e.permCongr σ
    left_inv := fun τ ↦ by ext ⟨x, hx⟩; simp [Equiv.permCongr_apply]
    right_inv := fun σ ↦ by ext j; simp [Equiv.permCongr_apply]
    map_mul' := fun τ₁ τ₂ ↦ by ext j; simp [Equiv.permCongr_apply] }

lemma apply_enumPermIso {k : Type*} {n : ℕ} {B : Set k} {b : Fin n → k}
    (hb : Function.Injective b) (hb_rng : Set.range b = B)
    (τ : Equiv.Perm B) (j : Fin n) :
    b (enumPermIso hb hb_rng τ j) = (τ ⟨b j, hb_rng ▸ Set.mem_range_self j⟩ : k) := by
  dsimp only [enumPermIso, MulEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.permCongr_apply]
  let e : Fin n ≃ B :=
    Equiv.ofBijective (fun i ↦ ⟨b i, hb_rng ▸ Set.mem_range_self i⟩)
      ⟨fun _ _ h ↦ hb (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
        let ⟨i, hi⟩ := hb_rng ▸ hy; ⟨i, Subtype.ext hi⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply (τ (e j)))

/-- Different enumerations of `B` induce conjugate permutations in `Equiv.Perm (Fin n)`. -/
lemma enumPermIso_conj {k : Type*} {n : ℕ} {B : Set k} {b : Fin n → k}
    (hb : Function.Injective b) (hb_rng : Set.range b = B)
    (ρ : Equiv.Perm (Fin n)) (τ : Equiv.Perm B) :
    enumPermIso (hb.comp ρ.injective)
      (by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hb_rng]) τ =
      ρ⁻¹ * enumPermIso hb hb_rng τ * ρ := by
  refine Equiv.Perm.ext fun j ↦ ρ.injective (hb ?_)
  have hL := apply_enumPermIso (hb.comp ρ.injective)
    (by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hb_rng]) τ j
  have hR := apply_enumPermIso hb hb_rng τ (ρ j)
  change b (ρ (enumPermIso (hb.comp ρ.injective) _ τ j)) = _ at hL
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  exact hL.trans hR.symm

/-- Difference quotient $Y_\tau(b, b') = (\tau(b) - \tau(b')) / (b - b')$. -/
def diffQuotient {k : Type*} [Field k] {B : Set k} (τ : Equiv.Perm B) (b b' : B) : k :=
  ((τ b : k) - (τ b' : k)) / ((b : k) - (b' : k))

lemma diffQuotient_def {k : Type*} [Field k] {B : Set k} (τ : Equiv.Perm B) (b b' : B) :
    diffQuotient τ b b' = ((τ b : k) - (τ b' : k)) / ((b : k) - (b' : k)) := rfl

/-- `τ : Equiv.Perm B` is a characteristic permutation of `B` if `diffQuotient τ b b'` is
constant over all distinct `b, b' ∈ B`. -/
def IsCharPerm {k : Type*} [Field k] (B : Set k) (τ : Equiv.Perm B) : Prop :=
  ∃ ε : k, ∀ b b' : B, b ≠ b' → diffQuotient τ b b' = ε

lemma isCharPerm_def {k : Type*} [Field k] (B : Set k) (τ : Equiv.Perm B) :
    IsCharPerm B τ = ∃ ε : k, ∀ b b' : B, b ≠ b' → diffQuotient τ b b' = ε := rfl

@[simp, grind =]
lemma isCharPerm_iff {k : Type*} [Field k] {B : Set k} {τ : Equiv.Perm B} :
    IsCharPerm B τ ↔ ∃ ε : k, ∀ b b' : B, b ≠ b' → diffQuotient τ b b' = ε := Iff.rfl

private lemma isCharPerm_of_point {k : Type*} [Field k] {B : Set k} {τ : Equiv.Perm B}
    {b : B} {ε : k} (h : ∀ b' : B, b' ≠ b → diffQuotient τ b b' = ε) :
    IsCharPerm B τ := by
  refine ⟨ε, fun x y hxy ↦ ?_⟩
  by_cases hxb : x = b
  · subst hxb; exact h y hxy.symm
  · by_cases hyb : y = b
    · subst hyb; have h1 := h x hxb; simp only [diffQuotient_def] at h1 ⊢
      rw [div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Ne.symm hxb)))] at h1
      rw [div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))]; linear_combination -h1
    · have h1 := h x hxb; have h2 := h y hyb; simp only [diffQuotient_def] at h1 h2 ⊢
      rw [div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Ne.symm hxb)))] at h1
      rw [div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Ne.symm hyb)))] at h2
      rw [div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))]; linear_combination h2 - h1

/-- Constant slope $Y_\tau$ associated to a characteristic permutation `τ`. -/
noncomputable def charSlope {k : Type*} [Field k] {B : Set k} (τ : Equiv.Perm B) : k := by
  classical exact if h : ∃ b b' : B, b ≠ b' then diffQuotient τ h.choose h.choose_spec.choose else 1

private lemma diffQuotient_eq_charSlope {k : Type*} [Field k] {B : Set k} {τ : Equiv.Perm B}
    (hτ : IsCharPerm B τ) {b b' : B} (hbb' : b ≠ b') : diffQuotient τ b b' = charSlope τ := by
  classical
  obtain ⟨ε, hε⟩ := hτ
  have hex : ∃ b₁ b₂ : B, b₁ ≠ b₂ := ⟨b, b', hbb'⟩
  simp only [charSlope, hex, ↓reduceDIte]
  exact (hε b b' hbb').trans (hε _ _ hex.choose_spec.choose_spec).symm

lemma charSlope_ne_zero {k : Type*} [Field k] {B : Set k} {τ : Equiv.Perm B}
    (hτ : IsCharPerm B τ) : charSlope τ ≠ 0 := by
  classical
  by_cases hex : ∃ b₁ b₂ : B, b₁ ≠ b₂
  · obtain ⟨b₁, b₂, hne⟩ := hex; rw [← diffQuotient_eq_charSlope hτ hne, diffQuotient_def]
    exact div_ne_zero (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (τ.injective.ne hne)))
      (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
  · simp only [charSlope, hex, ↓reduceDIte]; exact one_ne_zero

/-- Linear polynomial $P_\tau(X) = Y_\tau X - Y_\tau b + \tau(b)$ when
`B` has at least `2` points (`1 < B.ncard`). -/
noncomputable def charLinearPoly {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) {τ : Equiv.Perm B} (hτ : IsCharPerm B τ) : LinearPoly k :=
  let h := Set.one_lt_encard_iff.mp (by rw [← hBfin.cast_ncard_eq]; exact_mod_cast hB)
  let b : B := ⟨h.choose, h.choose_spec.choose_spec.1⟩
  ⟨charSlope τ, (τ b : k) - charSlope τ * (b : k), charSlope_ne_zero hτ⟩

lemma charLinearPoly_eval {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) {τ : Equiv.Perm B} (hτ : IsCharPerm B τ) (x : B) :
    (charLinearPoly hB hBfin hτ).eval (x : k) = (τ x : k) := by
  dsimp only [charLinearPoly, LinearPoly.eval_def]
  set h := Set.one_lt_encard_iff.mp (by rw [← hBfin.cast_ncard_eq]; exact_mod_cast hB)
  let b : B := ⟨h.choose, h.choose_spec.choose_spec.1⟩
  by_cases hxb : x = b
  · rw [hxb]; ring
  · have hq := diffQuotient_eq_charSlope hτ hxb
    rw [diffQuotient_def, div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxb))] at hq
    change charSlope τ * (x : k) + ((τ b : k) - charSlope τ * (b : k)) = (τ x : k)
    linear_combination -hq

private lemma charLinearPoly_pow_eval {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) {τ : Equiv.Perm B} (hτ : IsCharPerm B τ) (m : ℕ) (x : B) :
    ((τ ^ m) x : k) = ((charLinearPoly hB hBfin hτ) ^ m).eval (x : k) := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', LinearPoly.eval_mul,
      ← charLinearPoly_eval hB hBfin hτ ((τ ^ m) x), ih]

@[simp, grind =]
lemma charLinearPoly_coeff {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) {τ : Equiv.Perm B} (hτ : IsCharPerm B τ) :
    (charLinearPoly hB hBfin hτ).coeff = charSlope τ := rfl

lemma charLinearPoly_smul {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) {τ : Equiv.Perm B} (hτ : IsCharPerm B τ) :
    charLinearPoly hB hBfin hτ • B = B := by
  rw [LinearPoly.smul_set_def]; ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ (charLinearPoly_eval hB hBfin hτ ⟨x, hx⟩ ▸ (τ ⟨x, hx⟩).2),
    fun hy ↦ ⟨(τ⁻¹ ⟨y, hy⟩ : k), (τ⁻¹ ⟨y, hy⟩).2,
      by simpa using charLinearPoly_eval hB hBfin hτ (τ⁻¹ ⟨y, hy⟩)⟩⟩

/-- Characteristic permutations form the subgroup `charPermGroup B` ($G_B$) of `Equiv.Perm B`. -/
def charPermGroup {k : Type*} [Field k] (B : Set k) : Subgroup (Equiv.Perm B) where
  carrier := {τ | IsCharPerm B τ}
  one_mem' := ⟨1, fun x y hxy ↦ by
    simp [diffQuotient_def, div_self (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))]⟩
  mul_mem' {τ₁ τ₂} h₁ h₂ := by
    refine ⟨charSlope τ₁ * charSlope τ₂, fun x y hxy ↦ ?_⟩
    have hq₂ := diffQuotient_eq_charSlope h₂ hxy
    have hq₁ := diffQuotient_eq_charSlope h₁ (τ₂.injective.ne hxy)
    simp only [diffQuotient_def, Equiv.Perm.mul_apply] at hq₁ hq₂ ⊢
    have hx₁ : (τ₂ x : k) - (τ₂ y : k) ≠ 0 :=
      sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (τ₂.injective.ne hxy))
    have hx₂ : (x : k) - (y : k) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
    rw [div_eq_iff hx₁] at hq₁; rw [div_eq_iff hx₂] at hq₂; rw [div_eq_iff hx₂, hq₁, hq₂]; ring
  inv_mem' {τ} hτ := by
    refine ⟨(charSlope τ)⁻¹, fun x y hxy ↦ ?_⟩
    have hq := diffQuotient_eq_charSlope hτ (τ⁻¹.injective.ne hxy)
    have hinv_x : τ (τ⁻¹ x) = x := by simp
    have hinv_y : τ (τ⁻¹ y) = y := by simp
    simp only [diffQuotient_def, hinv_x, hinv_y] at hq
    have hne' : (x : k) - (y : k) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
    rw [div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (τ⁻¹.injective.ne hxy)))] at hq
    rw [diffQuotient_def, div_eq_iff hne', eq_inv_mul_iff_mul_eq₀ (charSlope_ne_zero hτ), ← hq]

@[simp, grind =]
lemma mem_charPermGroup_iff {k : Type*} [Field k] {B : Set k} {τ : Equiv.Perm B} :
    τ ∈ charPermGroup B ↔ IsCharPerm B τ := Iff.rfl

/-- Group homomorphism `Y : G_B →* kˣ` (`\label{charactzero}`(2)). -/
noncomputable def charSlopeHom {k : Type*} [Field k] (B : Set k) :
    charPermGroup B →* kˣ where
  toFun τ := Units.mk0 (charSlope τ.1) (charSlope_ne_zero τ.2)
  map_one' := Units.ext <| by
    classical
    change charSlope (1 : Equiv.Perm B) = 1
    by_cases hex : ∃ b₁ b₂ : B, b₁ ≠ b₂
    · obtain ⟨b₁, b₂, hne⟩ := hex
      rw [← diffQuotient_eq_charSlope (mem_charPermGroup_iff.mp (charPermGroup B).one_mem) hne,
        diffQuotient_def, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
        div_self (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))]
    · simp only [charSlope, hex, ↓reduceDIte]
  map_mul' τ₁ τ₂ := Units.ext <| by
    classical
    change charSlope (τ₁.1 * τ₂.1) = charSlope τ₁.1 * charSlope τ₂.1
    by_cases hex : ∃ b₁ b₂ : B, b₁ ≠ b₂
    · obtain ⟨b₁, b₂, hne⟩ := hex
      rw [← diffQuotient_eq_charSlope
          (mem_charPermGroup_iff.mp ((charPermGroup B).mul_mem τ₁.2 τ₂.2)) hne,
        ← diffQuotient_eq_charSlope (mem_charPermGroup_iff.mp τ₁.2) (τ₂.1.injective.ne hne),
        ← diffQuotient_eq_charSlope (mem_charPermGroup_iff.mp τ₂.2) hne,
        diffQuotient_def, diffQuotient_def, diffQuotient_def]
      field_simp [sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (τ₂.1.injective.ne hne))]; rfl
    · simp only [charSlope, hex, ↓reduceDIte, mul_one]

@[simp, grind =]
lemma coe_charSlopeHom {k : Type*} [Field k] {B : Set k} (τ : charPermGroup B) :
    ((charSlopeHom B τ : kˣ) : k) = charSlope τ.1 := rfl

lemma charLinearPoly_mul {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) (τ₁ τ₂ : charPermGroup B) :
    charLinearPoly hB hBfin (mem_charPermGroup_iff.mp (τ₁ * τ₂).2) =
      charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ₁.2) *
        charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ₂.2) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := Set.one_lt_encard_iff.mp
    (by rw [← hBfin.cast_ncard_eq]; exact_mod_cast hB)
  have key : ∀ a : B, (charLinearPoly hB hBfin (mem_charPermGroup_iff.mp (τ₁ * τ₂).2)).eval
      (a : k) = (charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ₁.2) *
      charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ₂.2)).eval (a : k) := fun a ↦ by
    rw [LinearPoly.eval_mul, charLinearPoly_eval hB hBfin τ₂.2 a,
      charLinearPoly_eval hB hBfin τ₁.2 (τ₂.1 a),
      charLinearPoly_eval hB hBfin (τ₁ * τ₂).2 a]; rfl
  exact LinearPoly.ext_of_eval_eq hne (key ⟨a₁, ha₁⟩) (key ⟨a₂, ha₂⟩)

lemma charLinearPoly_one {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) :
    charLinearPoly hB hBfin (mem_charPermGroup_iff.mp (1 : charPermGroup B).2) = 1 := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := Set.one_lt_encard_iff.mp
    (by rw [← hBfin.cast_ncard_eq]; exact_mod_cast hB)
  refine LinearPoly.ext_of_eval_eq hne ?_ ?_ <;>
    simpa [LinearPoly.eval_one] using
      charLinearPoly_eval hB hBfin (1 : charPermGroup B).2 ⟨_, by assumption⟩

/-- The subgroup $H_B = \{P_\tau \mid \tau \in G_B\}$ of `LinearPoly k`. -/
def charPolyGroup {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard) (hBfin : B.Finite) :
    Subgroup (LinearPoly k) where
  carrier := {L | ∃ τ : charPermGroup B, L = charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ.2)}
  one_mem' := ⟨1, (charLinearPoly_one hB hBfin).symm⟩
  mul_mem' {L₁ L₂} h₁ h₂ := by
    obtain ⟨τ₁, rfl⟩ := h₁; obtain ⟨τ₂, rfl⟩ := h₂
    exact ⟨τ₁ * τ₂, (charLinearPoly_mul hB hBfin τ₁ τ₂).symm⟩
  inv_mem' {L} hL := by
    obtain ⟨τ, rfl⟩ := hL
    refine ⟨τ⁻¹, ?_⟩
    apply mul_left_cancel (a := charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ.2))
    rw [mul_inv_cancel, ← charLinearPoly_mul, mul_inv_cancel, charLinearPoly_one]

/-- Proposition `\label{charactzero}`(1a): `charPolyGroup` equals the stabilizer of `B` under
the linear-polynomial action $\alpha$. -/
theorem charPolyGroup_eq_stabilizer {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) : charPolyGroup hB hBfin = MulAction.stabilizer (LinearPoly k) B := by
  ext L; simp only [charPolyGroup, Subgroup.mem_mk, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨τ, rfl⟩; exact charLinearPoly_smul hB hBfin (mem_charPermGroup_iff.mp τ.2)
  · intro hL
    have hL_mem : ∀ x ∈ B, L.eval x ∈ B := fun x hx ↦ by
      have : L.eval x ∈ L • B := ⟨x, hx, rfl⟩; rwa [hL] at this
    have hbij : Function.Bijective (fun x : B ↦ (⟨L.eval x.1, hL_mem x.1 x.2⟩ : B)) :=
      ⟨fun _ _ h ↦ Subtype.ext (L.eval_injective (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := hL.symm ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
    let τ : Equiv.Perm B := Equiv.ofBijective _ hbij
    have hτ : IsCharPerm B τ := ⟨L.coeff, fun b₁ b₂ hne ↦ by
      simp only [diffQuotient_def, τ, Equiv.ofBijective_apply, LinearPoly.eval_def]
      field_simp [sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)]; ring⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := Set.one_lt_encard_iff.mp
      (by rw [← hBfin.cast_ncard_eq]; exact_mod_cast hB)
    exact ⟨⟨τ, hτ⟩, LinearPoly.ext_of_eval_eq hne
      (by simpa [τ] using (charLinearPoly_eval hB hBfin hτ ⟨a₁, ha₁⟩).symm)
      (by simpa [τ] using (charLinearPoly_eval hB hBfin hτ ⟨a₂, ha₂⟩).symm)⟩

/-- Proposition `\label{charactzero}`(1b): group isomorphism `charPermGroup B ≃* charPolyGroup`. -/
noncomputable def charPermEquivPoly {k : Type*} [Field k] {B : Set k} (hB : 1 < B.ncard)
    (hBfin : B.Finite) : charPermGroup B ≃* charPolyGroup hB hBfin :=
  MulEquiv.ofBijective
    ({ toFun := fun τ ↦ ⟨charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ.2), ⟨τ, rfl⟩⟩
       map_one' := Subtype.ext (charLinearPoly_one hB hBfin)
       map_mul' := fun τ₁ τ₂ ↦ Subtype.ext (charLinearPoly_mul hB hBfin τ₁ τ₂) } :
      charPermGroup B →* charPolyGroup hB hBfin)
    ⟨fun τ₁ τ₂ h ↦ Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext <| by
      have h0 := congrArg (fun L : charPolyGroup hB hBfin ↦ L.1.eval (x : k)) h
      change (charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ₁.2)).eval (x : k) =
        (charLinearPoly hB hBfin (mem_charPermGroup_iff.mp τ₂.2)).eval (x : k) at h0
      rwa [charLinearPoly_eval, charLinearPoly_eval] at h0,
      fun ⟨_, τ, hτ⟩ ↦ ⟨τ, Subtype.ext hτ.symm⟩⟩

/-- Proposition `\label{charactzero}`(2): `charSlopeHom B` is injective over characteristic `0`. -/
theorem charSlopeHom_injective {k : Type*} [Field k] [CharZero k] {B : Set k} (hBfin : B.Finite) :
    Function.Injective (charSlopeHom B) := by
  have : Finite B := hBfin.to_subtype
  rw [injective_iff_map_eq_one]
  intro τ hτ
  have hslope : charSlope τ.1 = 1 := Units.ext_iff.mp hτ
  ext x
  by_cases hcard : B.ncard ≤ 1
  · have hsub : Subsingleton B :=
      Finite.card_le_one_iff_subsingleton.mp (by rwa [Nat.card_coe_set_eq])
    exact congrArg Subtype.val (Subsingleton.elim (τ.1 x) x)
  · have h1 : 1 < B.ncard := by omega
    let L := charLinearPoly h1 hBfin (mem_charPermGroup_iff.mp τ.2)
    have hcoeff : L.coeff = 1 := hslope
    have hpow : ∀ m : ℕ, ((τ.1 ^ m) x : k) = (x : k) + m * L.const := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        have hstep := charLinearPoly_eval h1 hBfin τ.2 ((τ.1 ^ m) x)
        simp only [LinearPoly.eval_def, hcoeff, one_mul, L] at hstep
        rw [pow_succ', Equiv.Perm.mul_apply, ← hstep, ih, Nat.cast_succ]; ring
    obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ.1)
    have hconst : L.const = 0 := by
      have hm0 := hpow m; rw [hm, Equiv.Perm.one_apply] at hm0
      exact (mul_eq_zero.mp (by linear_combination -hm0 : (m : k) * L.const = 0)).resolve_left
        (Nat.cast_ne_zero.mpr hmpos.ne')
    simpa [hconst] using hpow 1

/-- Remark `\label{sensstab}`: `τ` is a characteristic permutation iff `enumPermIso hb hb_rng τ`
stabilizes `charPlaneToValidPlane hn hb 1` under `planeAction`. -/
theorem mem_charPermGroup_iff_enumPermIso_mem_stabilizer {k : Type*} [Field k] {n : ℕ}
    (hn : 2 ≤ n) {B : Set k} {b : Fin n → k}
    (hb : Function.Injective b) (hb_rng : Set.range b = B) (τ : Equiv.Perm B) :
    τ ∈ charPermGroup B ↔
      enumPermIso hb hb_rng τ ∈
        MulAction.stabilizer (Equiv.Perm (Fin n)) (charPlaneToValidPlane hn hb 1) := by
  let σ := enumPermIso hb hb_rng τ
  rw [MulAction.mem_stabilizer_iff, ← planeAction_def, planeAction_charPlane, one_mul,
    ValidPlane.ext_iff, toSubmodule_charPlaneToValidPlane, toSubmodule_charPlaneToValidPlane]
  have hinv_iff : charPlane b σ⁻¹ = charPlane b 1 ↔ charPlane b σ = charPlane b 1 := by
    have hact : ∀ (ρ₁ ρ₂ : Equiv.Perm (Fin n)),
        (charPlane b ρ₂).map (permLinearEquiv k ρ₁ : (Fin n → k) →ₗ[k] (Fin n → k)) =
          charPlane b (ρ₂ * ρ₁⁻¹) := fun ρ₁ ρ₂ ↦
      congrArg ValidPlane.toSubmodule (planeAction_charPlane hn hb ρ₁ ρ₂)
    constructor <;> intro heq
    · have h := congrArg (Submodule.map (permLinearEquiv k σ⁻¹ : (Fin n → k) →ₗ[k] (Fin n → k))) heq
      rw [hact, hact, inv_inv, inv_mul_cancel, one_mul] at h; exact h.symm
    · have h := congrArg (Submodule.map (permLinearEquiv k σ : (Fin n → k) →ₗ[k] (Fin n → k))) heq
      rw [hact, hact, mul_inv_cancel, one_mul] at h; exact h.symm
  rw [hinv_iff, charPlane_eq_charPlane_one_iff_lambdaCoord hn hb σ]
  have h01 : b ⟨0, by omega⟩ ≠ b ⟨1, by omega⟩ := fun h ↦ two_le_card_fin_iff hn (hb h)
  have h01_σ : b (σ ⟨0, by omega⟩) ≠ b (σ ⟨1, by omega⟩) := fun h ↦
    two_le_card_fin_iff hn (σ.injective (hb h))
  constructor
  · intro hτ_mem
    obtain ⟨ε, hε⟩ := mem_charPermGroup_iff.mp hτ_mem
    ext j; simp only [lambdaCoord_def, Function.comp_apply]
    have hε01 : diffQuotient τ ⟨b ⟨0, by omega⟩, hb_rng ▸ Set.mem_range_self _⟩
        ⟨b ⟨1, by omega⟩, hb_rng ▸ Set.mem_range_self _⟩ = ε :=
      hε _ _ (fun h ↦ h01 (congrArg Subtype.val h))
    by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0; simp
    · have hε0j : diffQuotient τ ⟨b ⟨0, by omega⟩, hb_rng ▸ Set.mem_range_self _⟩
          ⟨b j, hb_rng ▸ Set.mem_range_self _⟩ = ε :=
        hε _ _ (fun h ↦ hj0 (hb (congrArg Subtype.val h)).symm)
      simp only [diffQuotient_def, ← apply_enumPermIso hb hb_rng τ] at hε01 hε0j
      have h1 : b (σ ⟨0, by omega⟩) - b (σ ⟨1, by omega⟩) =
          ε * (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := (div_eq_iff (sub_ne_zero.mpr h01)).mp hε01
      have h2 : b (σ ⟨0, by omega⟩) - b (σ j) = ε * (b ⟨0, by omega⟩ - b j) :=
        (div_eq_iff (sub_ne_zero.mpr fun h ↦ hj0 (hb h).symm)).mp hε0j
      rw [div_eq_div_iff (sub_ne_zero.mpr h01_σ) (sub_ne_zero.mpr h01), h1, h2]; ring
  · intro hlam
    let ε := (b (σ ⟨0, by omega⟩) - b (σ ⟨1, by omega⟩)) / (b ⟨0, by omega⟩ - b ⟨1, by omega⟩)
    refine isCharPerm_of_point (b := ⟨b ⟨0, by omega⟩, hb_rng ▸ Set.mem_range_self _⟩) (ε := ε)
      fun y hy ↦ ?_
    obtain ⟨j, hj⟩ := by simpa only [← hb_rng] using y.2
    have hy_eq : y = ⟨b j, hb_rng ▸ Set.mem_range_self j⟩ := Subtype.ext hj.symm
    have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hy (hy_eq.trans (Subtype.ext (congrArg b h)))
    have hmul := (div_eq_div_iff (sub_ne_zero.mpr h01_σ) (sub_ne_zero.mpr h01)).mp (congrFun hlam j)
    simp only [Function.comp_apply] at hmul
    rw [hy_eq]; simp only [diffQuotient_def, ← apply_enumPermIso hb hb_rng τ, ε,
      show enumPermIso hb hb_rng τ = σ from rfl]
    rw [div_eq_div_iff (sub_ne_zero.mpr fun h ↦ hj0 (hb h).symm) (sub_ne_zero.mpr h01)]
    exact hmul.trans (mul_comm _ _)

/-- Orbit-stabilizer cardinality formula `\label{sensstab}`: $\chi(B) \cdot |G_B| = n!$. -/
theorem charNumber_mul_card_charPermGroup_eq_factorial {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    charNumber (k := k) n B * Nat.card (charPermGroup B) = n.factorial := by
  obtain ⟨b, hb_inj, hb_rng⟩ := exists_enum_of_mem_finSubsetSet hB
  let π₀ := charPlaneToValidPlane hn hb_inj 1
  let orb := MulAction.orbit (Equiv.Perm (Fin n)) π₀
  let stab := MulAction.stabilizer (Equiv.Perm (Fin n)) π₀
  have hfin_orb : Finite orb := Set.Finite.subset (Set.finite_range
    (fun σ : Equiv.Perm (Fin n) ↦ planeAction σ π₀))
    (fun x hx ↦ by obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hx; exact ⟨σ, rfl⟩)
  let _ : Fintype orb := Fintype.ofFinite orb
  classical
  let _ : Fintype stab := Fintype.subtype (Finset.univ.filter (· ∈ stab)) (by simp)
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) π₀
  have hcard_orb : Fintype.card orb = charNumber (k := k) n B := by
    rw [charNumber_def, ← orbit_charPlane_eq_charPlanes hn hB hb_rng]
    have himg : ValidPlane.toSubmodule '' (orb : Set (ValidPlane k n)) =
        Set.range (fun p : orb ↦ p.1.toSubmodule) := by ext π; simp [orb]
    rw [himg, Set.ncard_range_of_injective (fun _ _ h ↦ Subtype.ext (ValidPlane.ext h)),
      Nat.card_eq_fintype_card]
  have heqv_stab : charPermGroup B ≃* stab :=
    { toFun := fun τ ↦ ⟨enumPermIso hb_inj hb_rng τ.1,
        (mem_charPermGroup_iff_enumPermIso_mem_stabilizer hn hb_inj hb_rng τ.1).mp τ.2⟩
      invFun := fun σ ↦ ⟨(enumPermIso hb_inj hb_rng).symm σ.1,
        (mem_charPermGroup_iff_enumPermIso_mem_stabilizer hn hb_inj hb_rng _).mpr (by
          rw [MulEquiv.apply_symm_apply]; exact σ.2)⟩
      left_inv := fun τ ↦ Subtype.ext ((enumPermIso hb_inj hb_rng).symm_apply_apply τ.1)
      right_inv := fun σ ↦ Subtype.ext ((enumPermIso hb_inj hb_rng).apply_symm_apply σ.1)
      map_mul' := fun τ₁ τ₂ ↦ Subtype.ext (map_mul _ τ₁.1 τ₂.1) }
  have hcard_stab : Fintype.card stab = Nat.card (charPermGroup B) :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_congr heqv_stab.toEquiv).symm
  rwa [hcard_orb, hcard_stab, Fintype.card_perm, Fintype.card_fin] at hos

/-- Prop. `\label{propexistsforall}`: five equivalent characterizations of `IsExceptionalSet`. -/
theorem isExceptionalSet_tfae {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    List.TFAE [
      IsExceptionalSet (k := k) n B,
      ∀ b : B, ∃ τ : Equiv.Perm B, τ ≠ 1 ∧ ∃ ε : k, ∀ b' : B, b' ≠ b → diffQuotient τ b b' = ε,
      ∃ (b : B) (τ : Equiv.Perm B), τ ≠ 1 ∧ ∃ ε : k, ∀ b' : B, b' ≠ b → diffQuotient τ b b' = ε,
      ∃ τ : Equiv.Perm B, τ ≠ 1 ∧ IsCharPerm B τ,
      Nontrivial (MulAction.stabilizer (LinearPoly k) B)
    ] := by
  have h1lt : 1 < B.ncard := by rw [hB.2]; omega
  have hneB : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hB.2]; omega)
  have hmul := charNumber_mul_card_charPermGroup_eq_factorial (by omega) hB
  have hpos : 0 < charNumber (k := k) n B := one_le_charNumber hB
  have hfinB : Finite B := hB.1.to_subtype
  tfae_have 1 → 4 := fun hex ↦ by
    have hlt := hex.2.2
    have hnt : Nontrivial (charPermGroup B) := Finite.one_lt_card_iff_nontrivial.mp (by nlinarith)
    obtain ⟨τ, hτ⟩ := exists_ne (1 : charPermGroup B)
    exact ⟨τ.1, fun h1 ↦ hτ (Subtype.ext h1), τ.2⟩
  tfae_have 4 → 2 := fun ⟨τ, hne, ε, hε⟩ b ↦ ⟨τ, hne, ε, fun b' hb' ↦ hε b b' hb'.symm⟩
  tfae_have 2 → 3 := fun h ↦ ⟨⟨hneB.some, hneB.some_mem⟩, h ⟨hneB.some, hneB.some_mem⟩⟩
  tfae_have 3 → 4 := fun ⟨_, τ, hne, _, hε⟩ ↦ ⟨τ, hne, isCharPerm_of_point hε⟩
  tfae_have 4 → 5 := fun ⟨τ, hne, hτ⟩ ↦ by
    rw [← charPolyGroup_eq_stabilizer h1lt hB.1]
    exact ⟨⟨charPermEquivPoly h1lt hB.1 ⟨τ, hτ⟩, 1, fun h ↦ hne (congrArg Subtype.val
      ((charPermEquivPoly h1lt hB.1).injective (by simpa using h)))⟩⟩
  tfae_have 5 → 1 := fun hnt ↦ by
    rw [← charPolyGroup_eq_stabilizer h1lt hB.1] at hnt
    let _ : Nontrivial (charPolyGroup h1lt hB.1) := hnt
    have hcard_gt : 1 < Nat.card (charPermGroup B) :=
      Finite.one_lt_card_iff_nontrivial.mpr (charPermEquivPoly h1lt hB.1).symm.injective.nontrivial
    exact ⟨hn, hB, by nlinarith⟩
  tfae_finish

/-- Lemma `\label{notwo}`: any characteristic permutation fixing two distinct points is `1`. -/
theorem eq_one_of_fix_two {k : Type*} [Field k] [CharZero k] {B : Set k} (hB : B.Finite)
    {τ : charPermGroup B} {b₁ b₂ : B} (hne : b₁ ≠ b₂) (h₁ : τ.1 b₁ = b₁) (h₂ : τ.1 b₂ = b₂) :
    τ = 1 := by
  apply charSlopeHom_injective hB; ext
  rw [coe_charSlopeHom, map_one, Units.val_one,
    ← diffQuotient_eq_charSlope (mem_charPermGroup_iff.mp τ.2) hne,
    diffQuotient_def, h₁, h₂, div_self (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))]

private lemma isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset {k : Type*} [Field k]
    [CharZero k] {B : Set k} [DecidableEq B] [Fintype B] {τ : charPermGroup B} {c : Equiv.Perm B}
    (hc : c ∈ τ.1.cycleFactorsFinset) :
    IsPrimitiveRoot (charSlope τ.1) c.support.card := by
  have hBfin : B.Finite := Set.toFinite B
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have h2le : 2 ≤ c.support.card := hcyc.two_le_card_support
  have h1ltB : 1 < B.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact h2le.trans (Finset.card_le_univ _)
  obtain ⟨b₀, hb₀⟩ := hcyc.nonempty_support
  have hcycOn : τ.1.IsCycleOn (c.support : Set B) :=
    Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc
  let L := charLinearPoly h1ltB hBfin (mem_charPermGroup_iff.mp τ.2)
  have hpow_eq : ∀ m : ℕ, ((τ.1 ^ m) b₀ : k) = (L ^ m).eval (b₀ : k) :=
    fun m ↦ charLinearPoly_pow_eval h1ltB hBfin (mem_charPermGroup_iff.mp τ.2) m b₀
  have hdistinct : ∀ m : ℕ, 0 < m → m < c.support.card → (τ.1 ^ m) b₀ ≠ b₀ := fun m hm0 hmlt h ↦
    absurd (Nat.le_of_dvd hm0 ((hcycOn.pow_apply_eq hb₀).mp h)) (not_le_of_gt hmlt)
  have hb₁ : (τ.1 b₀ : k) ≠ (b₀ : k) :=
    Subtype.coe_ne_coe.mpr (by simpa using hdistinct 1 one_pos (by omega))
  have hL_pow_r : L ^ c.support.card = 1 := by
    have hfix0 : (L ^ c.support.card).eval (b₀ : k) = (b₀ : k) := by
      rw [← hpow_eq, (hcycOn.pow_apply_eq hb₀).mpr dvd_rfl]
    have hfix1 : (L ^ c.support.card).eval (τ.1 b₀ : k) = (τ.1 b₀ : k) := by
      rw [← charLinearPoly_eval h1ltB hBfin τ.2 b₀, ← LinearPoly.eval_mul, ← pow_succ,
        pow_succ', LinearPoly.eval_mul, hfix0]
    exact LinearPoly.ext_of_eval_eq hb₁.symm
      (by simpa [LinearPoly.eval_one] using hfix0) (by simpa [LinearPoly.eval_one] using hfix1)
  have hcoeff1 : L.coeff ≠ 1 := fun hc1 ↦ by
    have hr_const : (L ^ c.support.card).const = (c.support.card : k) * L.const := by
      simp [LinearPoly.const_pow, hc1]
    rw [hL_pow_r, LinearPoly.const_one] at hr_const
    have hLconst : L.const = 0 :=
      (mul_eq_zero.mp hr_const.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact hb₁ ((charLinearPoly_eval h1ltB hBfin τ.2 b₀).symm.trans (by
      simp only [LinearPoly.eval_def]; rw [hc1, hLconst, one_mul, add_zero]))
  refine IsPrimitiveRoot.mk_of_lt _ (by omega)
    (by simpa [LinearPoly.coeff_pow, L] using congrArg LinearPoly.coeff hL_pow_r)
    fun l hl0 hlt hpow1 ↦ ?_
  have hne_fix : (L ^ l).eval (b₀ : k) ≠ (b₀ : k) := by
    rw [← hpow_eq]; exact Subtype.coe_ne_coe.mpr (hdistinct l hl0 hlt)
  have hL_pow1 : L.coeff ^ l = 1 := hpow1
  exact hne_fix (by rw [LinearPoly.eval_pow_of_ne_one L hcoeff1 l (b₀ : k), hL_pow1]; simp)

/-- Lemma `\label{lemrroot}`: over characteristic `0`, if `τ ∈ charPermGroup B` and `c` is a
cycle factor of `τ`, then `charSlope τ.1` is a primitive `(orderOf c)`-th root of unity. -/
theorem isPrimitiveRoot_charSlope_of_cycle {k : Type*} [Field k] [CharZero k]
    {B : Set k} (hBfin : B.Finite) {τ : charPermGroup B} {c : Equiv.Perm B}
    (hc : c.IsCycle) (hcf : ∀ b : B, c b ≠ b → c b = τ.1 b) :
    IsPrimitiveRoot (charSlope τ.1) (orderOf c) := by
  classical
  let _ : Fintype B := hBfin.fintype
  have hcmem : c ∈ τ.1.cycleFactorsFinset :=
    Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨hc, fun a ha ↦ hcf a (Equiv.Perm.mem_support.mp ha)⟩
  simpa [hc.orderOf] using isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset hcmem

private lemma card_subtype_eq {k : Type*} {n : ℕ} {B : Set k} [Fintype B]
    (hB : B ∈ FinSubsetSet k n) : Fintype.card B = n := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB.2]

private lemma exists_cycleFactorsFinset_length_charPerm {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {B : Set k} [DecidableEq B] [Fintype B] (hBcard : Fintype.card B = n)
    {τ : charPermGroup B} (hτ : τ ≠ 1) :
    let r := orderOf τ.1
    2 ≤ r ∧ (∀ c ∈ τ.1.cycleFactorsFinset, c.support.card = r) ∧
      (τ.1.cycleFactorsFinset.card * r = n ∨ τ.1.cycleFactorsFinset.card * r + 1 = n) := by
  have hcf_ne : τ.1.cycleFactorsFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.not.mpr fun h ↦ hτ (Subtype.ext h))
  obtain ⟨c₀, hc₀⟩ := hcf_ne
  have hprim₀ := isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset hc₀
  have hlen_eq : ∀ c ∈ τ.1.cycleFactorsFinset, c.support.card = c₀.support.card := fun c hc ↦
    (isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset hc).unique hprim₀
  have hr_eq : orderOf τ.1 = c₀.support.card := by
    rw [← Equiv.Perm.lcm_cycleType]
    have hct : τ.1.cycleType = Multiset.replicate τ.1.cycleFactorsFinset.card c₀.support.card := by
      rw [Equiv.Perm.cycleType_def]; refine Multiset.eq_replicate.mpr ⟨by simp, fun r hr ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hr; exact hlen_eq c (Finset.mem_def.mpr hc)
    exact Nat.dvd_antisymm
      (Multiset.lcm_dvd.mpr fun m hm ↦ by rw [hct] at hm; rw [Multiset.eq_of_mem_replicate hm])
      (Multiset.dvd_lcm (hct ▸ Multiset.mem_replicate.mpr ⟨Finset.card_ne_zero.mpr ⟨c₀, hc₀⟩, rfl⟩))
  have h2le : 2 ≤ orderOf τ.1 :=
    hr_eq ▸ (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₀).1.two_le_card_support
  have hlen_r : ∀ c ∈ τ.1.cycleFactorsFinset, c.support.card = orderOf τ.1 := fun c hc ↦
    (hlen_eq c hc).trans hr_eq.symm
  have hsum : τ.1.support.card = τ.1.cycleFactorsFinset.card * orderOf τ.1 := by
    rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def]
    change ∑ c ∈ τ.1.cycleFactorsFinset, c.support.card = _
    rw [Finset.sum_congr rfl hlen_r, Finset.sum_const, smul_eq_mul]
  have hfixed_sub : (Function.fixedPoints τ.1).Subsingleton := fun b₁ hb₁ b₂ hb₂ ↦ by
    by_contra hne; exact hτ (eq_one_of_fix_two (Set.toFinite B) hne hb₁ hb₂)
  have hcfix : Fintype.card (Function.fixedPoints τ.1) = n - τ.1.support.card := by
    rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, hBcard]
  have hcfix_le : Fintype.card (Function.fixedPoints τ.1) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr (Set.Subsingleton.coe_sort hfixed_sub)
  have hle_n : τ.1.support.card ≤ n := hBcard ▸ Finset.card_le_univ _
  refine ⟨h2le, hlen_r, by omega⟩

/-- Corollary `\label{cormnd}`: any non-identity `τ ∈ charPermGroup B` (`B ∈ FinSubsetSet k n`)
factors into pairwise disjoint cycles of equal length `r = orderOf τ.1` (`2 ≤ r`), with
`s * r = n` or `s * r + 1 = n` where `s` is the number of cycles. -/
theorem exists_cycle_length_charPerm {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {τ : charPermGroup B} (hτ : τ ≠ 1) :
    ∃ (S : Finset (Equiv.Perm B)) (hdisj : (S : Set (Equiv.Perm B)).Pairwise Equiv.Perm.Disjoint),
      S.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute) = τ.1 ∧
      2 ≤ orderOf τ.1 ∧
      (∀ c ∈ S, c.IsCycle ∧ orderOf c = orderOf τ.1) ∧
      (S.card * orderOf τ.1 = n ∨ S.card * orderOf τ.1 + 1 = n) := by
  classical
  let _ : Fintype B := hB.1.fintype
  have hcyc := exists_cycleFactorsFinset_length_charPerm (card_subtype_eq hB) hτ
  refine ⟨τ.1.cycleFactorsFinset, τ.1.cycleFactorsFinset_pairwise_disjoint,
    τ.1.cycleFactorsFinset_noncommProd, hcyc.1, fun c hc ↦ ?_, hcyc.2.2⟩
  have hcm : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  exact ⟨hcm, hcm.orderOf.trans (hcyc.2.1 c hc)⟩

/-- Corollary `\label{multofprime}`: `B ∈ FinSubsetSet k n` (`3 ≤ n`) is an exceptional set iff
there exists `τ ∈ charPermGroup B` of prime order `p` factoring into disjoint `p`-cycles with
`s * p = n` or `s * p + 1 = n`. -/
theorem isExceptionalSet_iff_exists_prime_charPerm {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (hn : 3 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsExceptionalSet (k := k) n B ↔
      ∃ (p : ℕ) (τ : charPermGroup B) (S : Finset (Equiv.Perm B))
        (hdisj : (S : Set (Equiv.Perm B)).Pairwise Equiv.Perm.Disjoint),
        p.Prime ∧ orderOf τ.1 = p ∧
        S.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute) = τ.1 ∧
        (∀ c ∈ S, c.IsCycle ∧ orderOf c = p) ∧
        (S.card * p = n ∨ S.card * p + 1 = n) := by
  have : Finite B := hB.1.to_subtype
  constructor
  · intro hex
    have hmul := charNumber_mul_card_charPermGroup_eq_factorial (by omega) hB
    have hpos : 0 < charNumber (k := k) n B := one_le_charNumber hB
    have hcard_gt : 1 < Nat.card (charPermGroup B) := by have := hex.2.2; nlinarith
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card (charPermGroup B) ≠ 1)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨τ, hτp⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hτ1 : τ ≠ 1 := fun h ↦ hp.ne_one (by rw [← hτp, h, orderOf_one])
    obtain ⟨S, hdisj, hprod, _, hlen, hsr⟩ := exists_cycle_length_charPerm hB hτ1
    have hord : orderOf τ.1 = p := by rw [Subgroup.orderOf_coe, hτp]
    exact ⟨p, τ, S, hdisj, hp, hord, hprod, fun c hc ↦
      ⟨(hlen c hc).1, (hlen c hc).2.trans hord⟩, hord ▸ hsr⟩
  · rintro ⟨p, τ, _, _, hp, hord, _, _, _⟩
    have hτ1 : τ.1 ≠ 1 := fun h ↦ hp.ne_one (by rw [← hord, h, orderOf_one])
    have hex_perm : ∃ σ : Equiv.Perm B, σ ≠ 1 ∧ IsCharPerm B σ := ⟨τ.1, hτ1, τ.2⟩
    exact ((isExceptionalSet_tfae hn hB).out 4 1).mp hex_perm

/-- Proposition `\label{corabel}`(1): `charPermGroup B` is cyclic for finite `B`. -/
lemma isCyclic_charPermGroup {k : Type*} [Field k] [CharZero k] {B : Set k} (hB : B.Finite) :
    IsCyclic (charPermGroup B) := by
  have : Finite B := hB.to_subtype
  let φ : charPermGroup B →* k := {
    toFun := fun τ ↦ charSlope τ.1
    map_one' := congrArg Units.val (map_one (charSlopeHom B))
    map_mul' := fun τ₁ τ₂ ↦ congrArg Units.val (map_mul (charSlopeHom B) τ₁ τ₂) }
  exact isCyclic_of_injective_ringHom φ fun τ₁ τ₂ h ↦ charSlopeHom_injective hB (Units.ext h)

instance instIsCyclicCharPermGroup {k : Type*} [Field k] [CharZero k] {B : Set k}
    [Finite B] : IsCyclic (charPermGroup B) :=
  isCyclic_charPermGroup (Set.toFinite B)

/-- Proposition `\label{corabel}`(2): for `B ∈ FinSubsetSet k n`,
`Nat.card (charPermGroup B)` divides `n` or `n - 1`. -/
theorem card_charPermGroup_dvd {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    Nat.card (charPermGroup B) ∣ n ∨ Nat.card (charPermGroup B) ∣ n - 1 := by
  have : Finite B := hB.1.to_subtype
  have : IsCyclic (charPermGroup B) := isCyclic_charPermGroup hB.1
  obtain ⟨τ, hgen⟩ := IsCyclic.exists_generator (α := charPermGroup B)
  have hord : orderOf τ = Nat.card (charPermGroup B) :=
    orderOf_eq_card_of_zpowers_eq_top (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hgen x⟩)
  by_cases hτ1 : τ = 1
  · left; rw [← hord, hτ1, orderOf_one]; exact one_dvd n
  · obtain ⟨S, _, _, _, _, hs⟩ := exists_cycle_length_charPerm hB hτ1
    rw [show orderOf τ.1 = Nat.card (charPermGroup B) by rw [Subgroup.orderOf_coe, hord]] at hs
    rcases hs with hs | hs <;> [exact Or.inl (hs ▸ dvd_mul_left _ _);
      exact Or.inr ⟨S.card, (Nat.eq_sub_of_add_eq hs).symm.trans (mul_comm _ _)⟩]

/-! ### Regular star $r$-gons, regular $r$-gons, and Theorem `\label{chrexcsets}` -/

/-- Regular star $r$-gon: injective `z : Fin r → k` (`2 ≤ r`) cyclically
permuted by some `L : LinearPoly k` (`L (z j) = z (j + 1)`). -/
def IsRegularStarGon {k : Type*} [Field k] (r : ℕ) (z : Fin r → k) : Prop :=
  ∃ hr : 2 ≤ r, Function.Injective z ∧
    ∃ L : LinearPoly k, ∀ j : Fin r,
      L.eval (z j) = z ⟨(j.1 + 1) % r, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hr)⟩

lemma isRegularStarGon_def {k : Type*} [Field k] (r : ℕ) (z : Fin r → k) :
    IsRegularStarGon r z = (∃ hr : 2 ≤ r, Function.Injective z ∧ ∃ L : LinearPoly k,
      ∀ j : Fin r, L.eval (z j) =
        z ⟨(j.1 + 1) % r, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hr)⟩) := rfl

/-- Regular $r$-gon: set of vertices of a regular star $r$-gon. -/
def IsRegularGon {k : Type*} [Field k] (r : ℕ) (C : Set k) : Prop :=
  ∃ z : Fin r → k, IsRegularStarGon r z ∧ Set.range z = C

lemma isRegularGon_def {k : Type*} [Field k] (r : ℕ) (C : Set k) :
    IsRegularGon r C = ∃ z : Fin r → k, IsRegularStarGon r z ∧ Set.range z = C := rfl

/-- Barycenter of an `r`-tuple `z : Fin r → k`. -/
def tupleBarycenter {k : Type*} [Field k] {r : ℕ} (z : Fin r → k) : k :=
  (∑ j : Fin r, z j) / (r : k)

/-- Barycenter of a finite set `C : Set k`. -/
noncomputable def setBarycenter {k : Type*} [Field k] (C : Set k) : k := by
  classical exact if hC : C.Finite then (∑ x ∈ hC.toFinset, x) / (C.ncard : k) else 0

lemma tupleBarycenter_eq_setBarycenter {k : Type*} [Field k] {r : ℕ} {z : Fin r → k}
    (hz : Function.Injective z) :
    tupleBarycenter z = setBarycenter (Set.range z) := by
  classical
  have hfin : (Set.range z).Finite := Set.finite_range z
  have hto : hfin.toFinset = Finset.univ.image z := by ext x; simp
  simp only [tupleBarycenter, setBarycenter, Set.ncard_range_of_injective hz, Nat.card_fin]
  have hd : (if h : (Set.range z).Finite then (∑ x ∈ h.toFinset, x) / (r : k) else 0) =
      (∑ x ∈ hfin.toFinset, x) / (r : k) := dite_eq_left hfin
  rw [hd, hto, Finset.sum_image (fun i _ j _ h ↦ hz h)]

private lemma eval_pow_regularStarGon {k : Type*} [Field k] {r : ℕ} {z : Fin r → k}
    (h2 : 2 ≤ r) {L : LinearPoly k}
    (hL : ∀ j : Fin r, L.eval (z j) = z ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)
    (m : ℕ) (j : Fin r) :
    (L ^ m).eval (z j) = z ⟨(j.1 + m) % r, Nat.mod_lt _ (by omega)⟩ := by
  induction m generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ m ih =>
    rw [pow_succ, LinearPoly.eval_mul, hL j, ih]
    congr 1; ext; change ((j.1 + 1) % r + m) % r = (j.1 + (m + 1)) % r
    rw [Nat.add_mod ((j.1 + 1) % r) m, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 m]

/-- Lemma `\label{30112022}`(1): for a regular star $r$-gon witnessed by `L`, `L.coeff` is a
primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_of_isRegularStarGon {k : Type*} [Field k] [CharZero k] {r : ℕ}
    {z : Fin r → k} (hz : IsRegularStarGon r z) {L : LinearPoly k}
    (hL : ∀ j : Fin r, L.eval (z j) = z ⟨(j.1 + 1) % r, Nat.mod_lt _ (by have := hz.1; omega)⟩) :
    IsPrimitiveRoot L.coeff r := by
  obtain ⟨hr2, hzinj, _⟩ := hz
  have hrpos : 0 < r := Nat.lt_of_lt_of_le (by decide) hr2
  have h01 : z ⟨0, hrpos⟩ ≠ z ⟨1, hr2⟩ := fun h ↦ by
    have hval := congrArg Fin.val (hzinj h); change 0 = 1 at hval; exact absurd hval (by decide)
  have hLr : L ^ r = 1 := by
    refine LinearPoly.ext_of_eval_eq h01 ?_ ?_
    · rw [eval_pow_regularStarGon hr2 hL, LinearPoly.eval_one]; simp
    · rw [eval_pow_regularStarGon hr2 hL, LinearPoly.eval_one]
      have hm : (1 + r) % r = 1 := by
        rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr2]
      congr 1; exact Fin.ext hm
  have hc1 : L.coeff ≠ 1 := fun h1 ↦ by
    have hr_const : (L ^ r).const = (r : k) * L.const := by simp [LinearPoly.const_pow, h1]
    rw [hLr, LinearPoly.const_one] at hr_const
    have hLconst : L.const = 0 :=
      (mul_eq_zero.mp hr_const.symm).resolve_left (Nat.cast_ne_zero.mpr hrpos.ne')
    have hev := hL ⟨0, hrpos⟩
    simp only [LinearPoly.eval_def, h1, one_mul, hLconst, add_zero, zero_add] at hev
    rw [show (⟨(0 + 1) % r, Nat.mod_lt _ hrpos⟩ : Fin r) = ⟨1, hr2⟩ from
      Fin.ext (Nat.mod_eq_of_lt hr2)] at hev
    exact h01 hev
  refine IsPrimitiveRoot.mk_of_lt _ hrpos
    (by simpa [LinearPoly.coeff_pow] using congrArg LinearPoly.coeff hLr) fun l hl0 hlt hpow1 ↦ ?_
  have hfix : (L ^ l).eval (z ⟨0, hrpos⟩) ≠ z ⟨0, hrpos⟩ := by
    rw [eval_pow_regularStarGon hr2 hL]
    intro h; have hval := congrArg Fin.val (hzinj h)
    simp only [zero_add, Nat.mod_eq_of_lt hlt] at hval; omega
  have hL_pow1 : L.coeff ^ l = 1 := hpow1
  exact hfix (by rw [LinearPoly.eval_pow_of_ne_one L hc1 l (z ⟨0, hrpos⟩), hL_pow1]; simp)

/-- Lemma `\label{30112022}`(2): the unique fixed point `L.const / (1 - L.coeff)` equals
`tupleBarycenter z`. -/
theorem fixedPoint_eq_tupleBarycenter_of_isRegularStarGon {k : Type*} [Field k] [CharZero k]
    {r : ℕ} {z : Fin r → k} (hz : IsRegularStarGon r z) {L : LinearPoly k}
    (hL : ∀ j : Fin r, L.eval (z j) = z ⟨(j.1 + 1) % r, Nat.mod_lt _ (by have := hz.1; omega)⟩) :
    L.const / (1 - L.coeff) = tupleBarycenter z := by
  have hprim := isPrimitiveRoot_of_isRegularStarGon hz hL
  have hr2 := hz.1
  have hne1 : L.coeff ≠ 1 := hprim.ne_one (by omega)
  have : NeZero r := ⟨by omega⟩
  have hsum_inv : ∑ j : Fin r, z j = ∑ j : Fin r, L.eval (z j) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Fin r)) (fun j ↦ L.eval (z j)) z fun j ↦ by
      rw [hL j]; congr 1; ext; simp [Fin.val_add, Nat.mod_eq_of_lt hr2]).symm
  have hsum_eval : ∑ j : Fin r, L.eval (z j) = L.coeff * (∑ j : Fin r, z j) + r * L.const := by
    simp only [LinearPoly.eval_def, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum_inv] at hsum_eval
  have hr0 : (r : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tupleBarycenter, div_eq_div_iff (sub_ne_zero.mpr hne1.symm) hr0]
  linear_combination -hsum_eval

private lemma isRegularStarGon_of_cycle {k : Type*} [Field k] {r : ℕ} (hr : 2 ≤ r)
    {L : LinearPoly k} (hLr : L ^ r = 1)
    {a : k} (ha : ∀ m, 0 < m → m < r → (L ^ m).eval a ≠ a) :
    IsRegularStarGon r (fun j : Fin r ↦ (L ^ j.1).eval a) := by
  refine ⟨hr, fun i j hij ↦ Fin.ext ?_, L, fun j ↦ ?_⟩
  · wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this j i hij.symm (le_of_not_ge hle)).symm
    by_cases heq : i.1 = j.1
    · exact heq
    · have hid : (L ^ (j.1 - i.1)).eval a = a := by
        apply (L ^ i.1).eval_injective
        rw [← LinearPoly.eval_mul, ← pow_add, Nat.add_sub_cancel' hle]; exact hij.symm
      exact absurd hid (ha _ (by omega) (by omega))
  · rw [← LinearPoly.eval_mul, ← pow_succ']
    by_cases hlt : j.1 + 1 < r
    · simp only [Nat.mod_eq_of_lt hlt]
    · have hj : j.1 + 1 = r := by omega
      simp only [hj, Nat.mod_self, hLr, pow_zero, LinearPoly.eval_one]

/-- Theorem `\label{chrexcsets}`: for `n ≥ 3` over `[Field k] [CharZero k]`, `B ∈ FinSubsetSet k n`
is exceptional iff `B` is a union of `s` pairwise disjoint regular `r`-gons (`r ≥ 2`) sharing a
common barycenter `b` (with `s * r = n`), or together with `{b}` (`s * r + 1 = n`). -/
theorem isExceptionalSet_iff_union_regularGon {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (hn : 3 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsExceptionalSet (k := k) n B ↔
      ∃ (r s : ℕ) (b : k) (C : Fin s → Set k),
        2 ≤ r ∧
        (∀ h : Fin s, IsRegularGon r (C h) ∧ setBarycenter (C h) = b) ∧
        Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) ∧
        ((s * r = n ∧ B = ⋃ h : Fin s, C h) ∨
         (s * r + 1 = n ∧ B = (⋃ h : Fin s, C h) ∪ {b} ∧ ∀ h : Fin s, b ∉ C h)) := by
  have h1lt : 1 < B.ncard := by rw [hB.2]; omega
  constructor
  · intro hex
    obtain ⟨τ_raw, hτ1, hτ_perm⟩ := ((isExceptionalSet_tfae hn hB).out 1 4).mp hex
    let τ : charPermGroup B := ⟨τ_raw, hτ_perm⟩
    have hτne : τ ≠ 1 := fun h ↦ hτ1 (congrArg Subtype.val h)
    classical
    let _ : Fintype B := hB.1.fintype
    have hcardB : Fintype.card B = n := card_subtype_eq hB
    have hcyc := exists_cycleFactorsFinset_length_charPerm hcardB hτne
    set r := orderOf τ.1; set s := τ.1.cycleFactorsFinset.card
    have hr2 : 2 ≤ r := hcyc.1
    let L := charLinearPoly h1lt hB.1 (mem_charPermGroup_iff.mp τ.2)
    have hprim : IsPrimitiveRoot L.coeff r := by
      obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr
        (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.not.mpr hτ1)
      have hp := isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset (τ := τ) hc₀
      rw [hcyc.2.1 c₀ hc₀] at hp; exact hp
    let b := L.const / (1 - L.coeff)
    have hne1 : L.coeff ≠ 1 := hprim.ne_one (by omega)
    have hLfix : L.eval b = b := by
      simp only [LinearPoly.eval_def, b]; field_simp [sub_ne_zero.mpr hne1.symm]; ring
    let e : Fin s ≃ τ.1.cycleFactorsFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let C : Fin s → Set k := fun h ↦ Subtype.val '' ((e h).1.support : Set B)
    have hpow_eval : ∀ (m : ℕ) (x : B), ((τ.1 ^ m) x : k) = (L ^ m).eval (x : k) :=
      charLinearPoly_pow_eval h1lt hB.1 (mem_charPermGroup_iff.mp τ.2)
    have hLr : L ^ r = 1 := by
      obtain ⟨a₁, a₂, ha₁, ha₂, hane⟩ := Set.one_lt_encard_iff.mp
        (by rw [← hB.1.cast_ncard_eq]; exact_mod_cast h1lt)
      refine LinearPoly.ext_of_eval_eq hane ?_ ?_ <;>
        [rw [← hpow_eval r ⟨a₁, ha₁⟩]; rw [← hpow_eval r ⟨a₂, ha₂⟩]] <;>
        rw [pow_orderOf_eq_one, Equiv.Perm.one_apply, LinearPoly.eval_one]
    have hC_prop : ∀ h : Fin s, IsRegularGon r (C h) ∧ setBarycenter (C h) = b := fun h ↦ by
      let ch := e h
      have hc : ch.1 ∈ τ.1.cycleFactorsFinset := ch.2
      have hcyc_h : ch.1.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have hcycOn : τ.1.IsCycleOn (ch.1.support : Set B) :=
        Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc
      have hch_len : ch.1.support.card = r := hcyc.2.1 ch.1 hc
      obtain ⟨x₀, hx₀⟩ := hcyc_h.nonempty_support
      let z : Fin r → k := fun j ↦ (L ^ j.1).eval (x₀ : k)
      have ha : ∀ m, 0 < m → m < r → (L ^ m).eval (x₀ : k) ≠ (x₀ : k) := fun m hm0 hmlt he ↦ by
        rw [← hpow_eval m x₀] at he
        have hdvd := (hcycOn.pow_apply_eq hx₀).mp (Subtype.ext he)
        rw [hch_len] at hdvd; exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hmlt)
      have hstar := isRegularStarGon_of_cycle hr2 hLr ha
      have hL_star : ∀ j : Fin r, L.eval (z j) =
          z ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := fun j ↦ by
        dsimp only [z]; rw [← LinearPoly.eval_mul, ← pow_succ']
        by_cases hlt : j.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt]
        · rw [show j.1 + 1 = r by omega, Nat.mod_self, hLr, pow_zero, LinearPoly.eval_one]
      have hmem_supp : ∀ m : ℕ, (τ.1 ^ m) x₀ ∈ ch.1.support := fun m ↦ by
        induction m with | zero => simpa using hx₀ | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (Equiv.Perm.mem_cycleFactorsFinset_support hc _).mpr ih
      have hrng : Set.range z = C h := by
        ext y; simp only [Set.mem_range, C, Set.mem_image, Finset.mem_coe]
        refine ⟨fun ⟨j, hj⟩ ↦ ⟨(τ.1 ^ j.1) x₀, hmem_supp j.1, hj ▸ hpow_eval j.1 x₀⟩,
          fun ⟨y', hy', hyy'⟩ ↦ ?_⟩
        obtain ⟨m, _, hm_eq⟩ := Equiv.Perm.IsCycleOn.exists_pow_eq hcycOn hx₀ hy'
        refine ⟨⟨m % r, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [show z ⟨m % r, _⟩ = (L ^ (m % r)).eval (x₀ : k) from rfl,
          ← hpow_eval (m % r) x₀, ← hyy', ← hm_eq]
        have hpow_rk : ∀ t : ℕ, ((τ.1 ^ r) ^ t) ((τ.1 ^ (m % r)) x₀) = (τ.1 ^ (m % r)) x₀ := by
          intro t; induction t with | zero => simp | succ t it =>
            rw [pow_succ', Equiv.Perm.mul_apply, it]
            exact (hcycOn.pow_apply_eq (hmem_supp (m % r))).mpr (by rw [hch_len])
        exact congrArg Subtype.val (by
          conv_rhs => rw [← Nat.div_add_mod m r, pow_add, pow_mul, Equiv.Perm.mul_apply]
          exact (hpow_rk (m / r)).symm)
      have hbar := fixedPoint_eq_tupleBarycenter_of_isRegularStarGon hstar hL_star
      rw [tupleBarycenter_eq_setBarycenter hstar.2.1, hrng] at hbar
      exact ⟨⟨z, hstar, hrng⟩, hbar.symm⟩
    have hdisj : Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) := fun h₁ h₂ hne ↦ by
      dsimp only; rw [Set.disjoint_left]; rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx12⟩
      obtain rfl : x₁ = x₂ := Subtype.ext hx12.symm
      exact Finset.disjoint_left.mp (τ.1.cycleFactorsFinset_pairwise_disjoint (e h₁).2 (e h₂).2
        (fun heq ↦ hne (e.injective (Subtype.ext heq)))).disjoint_support hx₁ hx₂
    have hsupp_union : (⋃ h : Fin s, C h) = Subtype.val '' (τ.1.support : Set B) := by
      ext y; simp only [Set.mem_iUnion, C, Set.mem_image, Finset.mem_coe]
      refine ⟨fun ⟨h, x, hx, hxy⟩ ↦ ⟨x, ?_, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
      · exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr
          ⟨(e h).1, (e h).2, hx⟩
      · obtain ⟨c, hc, hxc⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
        exact ⟨e.symm ⟨c, hc⟩, x, by simpa using hxc, hxy⟩
    refine ⟨r, s, b, C, hr2, hC_prop, hdisj, ?_⟩
    have hsupp_card : τ.1.support.card = s * r := by
      rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def]
      change ∑ c ∈ τ.1.cycleFactorsFinset, c.support.card = _
      rw [Finset.sum_congr rfl hcyc.2.1, Finset.sum_const, smul_eq_mul]
    rcases hcyc.2.2 with hs | hs
    · left; refine ⟨hs, ?_⟩
      have hcfix : Fintype.card (Function.fixedPoints τ.1) = 0 := by
        rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, hsupp_card, hs, hcardB,
          Nat.sub_self]
      have heq_univ : (τ.1.support : Set B) = Set.univ := by
        ext x; simp only [Finset.mem_coe, Equiv.Perm.mem_support, Set.mem_univ, iff_true]
        intro hfx
        have hlt0 : Fintype.card (Function.fixedPoints τ.1) = 0 := hcfix
        have hpos : 0 < Fintype.card (Function.fixedPoints τ.1) :=
          Fintype.card_pos_iff.mpr ⟨⟨x, hfx⟩⟩
        omega
      rw [hsupp_union, heq_univ]; exact (Subtype.coe_image_univ B).symm
    · right; refine ⟨hs, ?_, fun h ⟨x, hx, hxb⟩ ↦ ?_⟩
      · have hfix_eq : Fintype.card (Function.fixedPoints τ.1) = 1 := by
          rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, hsupp_card, hcardB]; omega
        obtain ⟨x₀, hx₀_uniq⟩ := Fintype.card_eq_one_iff.mp hfix_eq
        have hx₀_eq : (x₀.1 : k) = b := by
          have hev := charLinearPoly_eval h1lt hB.1 (mem_charPermGroup_iff.mp τ.2) x₀.1
          rw [show τ.1 x₀.1 = x₀.1 from x₀.2] at hev
          change L.eval (x₀.1 : k) = (x₀.1 : k) at hev; rw [LinearPoly.eval_def] at hev
          rw [eq_div_iff (sub_ne_zero.mpr hne1.symm)]; linear_combination -hev
        rw [hsupp_union]; ext y
        simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Equiv.Perm.mem_support,
          Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, ?_⟩
        · by_cases hfix : τ.1 ⟨y, hy⟩ = ⟨y, hy⟩
          · right; rw [← hx₀_eq]
            exact congrArg (fun p : Function.fixedPoints τ.1 ↦ (p.1 : k))
              (hx₀_uniq ⟨⟨y, hy⟩, hfix⟩)
          · left; exact ⟨⟨y, hy⟩, hfix, rfl⟩
        · rintro (⟨x, _, rfl⟩ | rfl) <;> [exact x.2; exact hx₀_eq ▸ x₀.1.2]
      · have hmem_supp : x ∈ τ.1.support :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr
            ⟨(e h).1, (e h).2, hx⟩
        have hev := charLinearPoly_eval h1lt hB.1 (mem_charPermGroup_iff.mp τ.2) x
        change L.eval (x : k) = (τ.1 x : k) at hev; rw [hxb, hLfix] at hev
        exact Equiv.Perm.mem_support.mp hmem_supp (Subtype.ext (hxb.trans hev).symm)
  · rintro ⟨r, s, b, C, hr2, hC, _, hcases⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · rcases hcases with ⟨hsr, _⟩ | ⟨hsr, _⟩ <;> omega
    · have : NeZero r := ⟨by omega⟩
      let h₀ : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
      obtain ⟨z₀, hz₀_star, hz₀_rng⟩ := (hC h₀).1; obtain ⟨L₀, hL₀⟩ := hz₀_star.2.2
      have hprim₀ := isPrimitiveRoot_of_isRegularStarGon hz₀_star hL₀
      have hfix₀ : L₀.const / (1 - L₀.coeff) = b := by
        rw [fixedPoint_eq_tupleBarycenter_of_isRegularStarGon hz₀_star hL₀,
          tupleBarycenter_eq_setBarycenter hz₀_star.2.1, hz₀_rng]; exact (hC h₀).2
      have hL₀_eval_C : ∀ h : Fin s, L₀ • C h = C h := fun h ↦ by
        obtain ⟨z, hz_star, hz_rng⟩ := (hC h).1; obtain ⟨L, hL⟩ := hz_star.2.2
        have hprim := isPrimitiveRoot_of_isRegularStarGon hz_star hL
        have hfix : L.const / (1 - L.coeff) = b := by
          rw [fixedPoint_eq_tupleBarycenter_of_isRegularStarGon hz_star hL,
            tupleBarycenter_eq_setBarycenter hz_star.2.1, hz_rng]; exact (hC h).2
        obtain ⟨l, _, hε⟩ := hprim.eq_pow_of_pow_eq_one hprim₀.pow_eq_one
        have hL₀_pow : L₀ = L ^ l := by
          have hne_c : L.coeff ≠ 1 := hprim.ne_one (by omega)
          have hne_c₀ : L₀.coeff ≠ 1 := hprim₀.ne_one (by omega)
          have hconst : L₀.const = (L ^ l).const := by
            rw [LinearPoly.const_pow_of_ne_one L hne_c l]
            have h1 : L₀.const = b * (1 - L.coeff ^ l) := by
              rw [hε, ← hfix₀, div_mul_cancel₀ _ (sub_ne_zero.mpr hne_c₀.symm)]
            have h2 : L.const = b * (1 - L.coeff) := by
              rw [← hfix, div_mul_cancel₀ _ (sub_ne_zero.mpr hne_c.symm)]
            rw [h1, h2]; field_simp [sub_ne_zero.mpr hne_c]; ring
          exact LinearPoly.ext (by simp [LinearPoly.coeff_pow, hε]) hconst
        have hL_set : L • C h = C h := by
          rw [LinearPoly.smul_set_def]
          refine Set.eq_of_subset_of_ncard_le ?_
            (by rw [Set.ncard_image_of_injective _ L.eval_injective]) (hz_rng ▸ Set.finite_range z)
          rintro _ ⟨_, hx, rfl⟩
          obtain ⟨j, rfl⟩ := hz_rng ▸ hx; exact hz_rng ▸ ⟨_, (hL j).symm⟩
        have hpow_set : ∀ m : ℕ, (L ^ m) • C h = C h := fun m ↦ by
          induction m with | zero => simp | succ m ih => rw [pow_succ, mul_smul, hL_set, ih]
        rw [hL₀_pow]; exact hpow_set l
      have hL₀_b : L₀.eval b = b := by
        have hne_c₀ : L₀.coeff ≠ 1 := hprim₀.ne_one (by omega)
        simp only [LinearPoly.eval_def, ← hfix₀]; field_simp [sub_ne_zero.mpr hne_c₀.symm]; ring
      have hL₀_stab : L₀ ∈ MulAction.stabilizer (LinearPoly k) B := by
        rw [MulAction.mem_stabilizer_iff, LinearPoly.smul_set_def]
        have hunion : L₀.eval '' (⋃ h : Fin s, C h) = ⋃ h : Fin s, C h := by
          rw [Set.image_iUnion]
          exact Set.iUnion_congr fun h ↦ by simpa [LinearPoly.smul_set_def] using hL₀_eval_C h
        rcases hcases with ⟨_, hBu⟩ | ⟨_, hBu, _⟩
        · rw [hBu, hunion]
        · rw [hBu, Set.image_union, Set.image_singleton, hunion, hL₀_b]
      have hL₀_ne : L₀ ≠ 1 := fun h1 ↦ hprim₀.ne_one (by omega) (by rw [h1, LinearPoly.coeff_one])
      have hnt_stab : Nontrivial (MulAction.stabilizer (LinearPoly k) B) :=
        ⟨⟨⟨L₀, hL₀_stab⟩, 1, fun h ↦ hL₀_ne (congrArg Subtype.val h)⟩⟩
      exact ((isExceptionalSet_tfae hn hB).out 5 1).mp hnt_stab

private lemma exists_rigid_finSubsetSet {k : Type*} [Field k] [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    ∃ B ∈ FinSubsetSet k n, Nat.card (charPermGroup B) = 1 := by
  classical
  let B : Set k := ((Finset.range (n - 1)).image (fun i : ℕ ↦ (i : k)) ∪ {2 * (n : k)} : Finset k)
  have hdisj_elem : (2 * (n : k)) ∉ (Finset.range (n - 1)).image (fun i : ℕ ↦ (i : k)) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i hi heq
    have hnat : (i : k) = ((2 * n : ℕ) : k) := by push_cast; exact heq
    have h2 := Nat.cast_injective hnat; omega
  have hcard_B : B.ncard = n := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
      hdisj_elem), Finset.card_singleton, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range]; omega
  have hB : B ∈ FinSubsetSet k n := ⟨Finset.finite_toSet _, hcard_B⟩
  refine ⟨B, hB, ?_⟩; by_contra hne1
  have : Finite B := hB.1.to_subtype
  have hnt : Nontrivial (charPermGroup B) :=
    Finite.one_lt_card_iff_nontrivial.mp (Nat.lt_of_le_of_ne Nat.card_pos (Ne.symm hne1))
  have h1lt : 1 < B.ncard := by rw [hB.2]; omega
  obtain ⟨τ, hτ1⟩ := exists_ne (1 : charPermGroup B)
  let _ : Fintype B := hB.1.fintype
  have hcyc := exists_cycleFactorsFinset_length_charPerm (card_subtype_eq hB) hτ1
  let L := charLinearPoly h1lt hB.1 (mem_charPermGroup_iff.mp τ.2)
  have hL_mem : ∀ x ∈ B, L.eval x ∈ B := fun x hx ↦
    (charLinearPoly_smul h1lt hB.1 (mem_charPermGroup_iff.mp τ.2)).subset ⟨x, hx, rfl⟩
  have hmem_iff : ∀ x : k, x ∈ B ↔ (∃ m : ℕ, m < n - 1 ∧ x = (m : k)) ∨ x = 2 * (n : k) :=
    fun x ↦ by
      simp only [B, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_singleton]
      exact ⟨by rintro (⟨m, hm, rfl⟩ | rfl) <;> [exact Or.inl ⟨m, hm, rfl⟩; exact Or.inr rfl],
        by rintro (⟨m, hm, rfl⟩ | rfl) <;> [exact Or.inl ⟨m, hm, rfl⟩; exact Or.inr rfl]⟩
  have h0B : (0 : k) ∈ B := (hmem_iff 0).mpr (Or.inl ⟨0, by omega, by simp⟩)
  have h1B : (1 : k) ∈ B := (hmem_iff 1).mpr (Or.inl ⟨1, by omega, by simp⟩)
  have h2nB : 2 * (n : k) ∈ B := (hmem_iff _).mpr (Or.inr rfl)
  have hrat_to_int : ∀ x ∈ B, ∃ m : ℤ, x = (m : k) := fun x hx ↦ by
    rcases (hmem_iff x).mp hx with ⟨m, _, rfl⟩ | rfl <;>
      [exact ⟨m, by simp⟩; exact ⟨2 * n, by push_cast; rfl⟩]
  obtain ⟨m₀, hm₀⟩ := hrat_to_int (L.eval 0) (hL_mem 0 h0B)
  obtain ⟨m₁, hm₁⟩ := hrat_to_int (L.eval 1) (hL_mem 1 h1B)
  have hcoeff_int : L.coeff = ((m₁ - m₀ : ℤ) : k) := by
    rw [show L.coeff = L.eval 1 - L.eval 0 by simp [LinearPoly.eval_def], hm₁, hm₀]; push_cast; ring
  have hprim : IsPrimitiveRoot L.coeff (orderOf τ.1) := by
    obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr
      (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.not.mpr fun h ↦ hτ1 (Subtype.ext h))
    have hp := isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset (τ := τ) hc₀
    rw [hcyc.2.1 c₀ hc₀] at hp; exact hp
  have hpow_z : ((m₁ - m₀ : ℤ) ^ orderOf τ.1 : ℤ) = 1 := Int.cast_injective (α := k) (by
    rw [Int.cast_pow, Int.cast_one, ← hcoeff_int]; exact hprim.pow_eq_one)
  have habs : m₁ - m₀ = 1 ∨ m₁ - m₀ = -1 := by
    have hle : |m₁ - m₀| ^ orderOf τ.1 = 1 := by rw [← abs_pow, hpow_z]; simp
    have h1 : (m₁ - m₀).natAbs ^ orderOf τ.1 = 1 := by
      exact_mod_cast (Int.abs_eq_natAbs _).symm ▸ hle
    have h2 := (Nat.pow_eq_one.mp h1).resolve_right (by have := hcyc.1; omega)
    omega
  rcases habs with hpos1 | hneg1
  · exact hprim.ne_one (by have := hcyc.1; omega) (by rw [hcoeff_int, hpos1]; simp)
  · have hcoeff_neg1 : L.coeff = -1 := by rw [hcoeff_int, hneg1]; simp
    have hL_eval : ∀ x : k, L.eval x = (m₀ : k) - x := fun x ↦ by
      have h0 : L.const = (m₀ : k) := by simpa [LinearPoly.eval_def] using hm₀
      simp [LinearPoly.eval_def, hcoeff_neg1, h0, sub_eq_neg_add]
    have hbd : ∀ x ∈ B, ∃ j : ℕ, j ≤ 2 * n ∧ x = (j : k) := fun x hx ↦ by
      rcases (hmem_iff x).mp hx with ⟨m, hm, rfl⟩ | rfl <;>
        [exact ⟨m, by omega, rfl⟩; exact ⟨2 * n, le_rfl, by push_cast; rfl⟩]
    obtain ⟨j₀, _, hj₀_eq⟩ := hbd (L.eval (2 * (n : k))) (hL_mem _ h2nB)
    have hm₀_ge : (2 * n : ℤ) ≤ m₀ := by
      have heq : ((m₀ - 2 * (n : ℤ) : ℤ) : k) = ((j₀ : ℤ) : k) := by
        have h := hL_eval (2 * (n : k)); rw [hj₀_eq] at h; push_cast; linear_combination -h
      have := Int.cast_injective (α := k) heq; omega
    obtain ⟨j₁, _, hj₁_eq⟩ := hbd (L.eval 0) (hL_mem 0 h0B)
    have hm₀_le : m₀ ≤ 2 * n := by
      have heq : (m₀ : k) = ((j₁ : ℤ) : k) := by simpa using hm₀.symm.trans hj₁_eq
      have := Int.cast_injective (α := k) heq; omega
    have hL1 : L.eval 1 ∈ B := hL_mem 1 h1B
    rw [hL_eval, le_antisymm hm₀_le hm₀_ge] at hL1
    rcases (hmem_iff _).mp hL1 with ⟨m, _, hmeq⟩ | h2neq
    · have := Nat.cast_injective (R := k) (by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        simpa using hmeq : ((2 * n - 1 : ℕ) : k) = (m : k))
      omega
    · have hnat : ((2 * n - 1 : ℕ) : k) = ((2 * n : ℕ) : k) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        push_cast at h2neq ⊢; exact h2neq
      have := Nat.cast_injective hnat; omega

/-- Corollary `\label{orderexcp}`: if `1 ≤ r` divides `n` or `n - 1` (`3 ≤ n`, `k` alg. closed of
char `0`), there exists `B ∈ FinSubsetSet k n` with `Nat.card (charPermGroup B) = r`. -/
theorem exists_finSubsetSet_card_charPermGroup_eq {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hdvd : r ∣ n ∨ r ∣ n - 1) :
    ∃ B ∈ FinSubsetSet k n, Nat.card (charPermGroup B) = r := by
  classical
  by_cases hr1 : r = 1
  · subst hr1; exact exists_rigid_finSubsetSet hn
  · have hr2 : 2 ≤ r := by omega
    have : NeZero (r : k) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
    obtain ⟨ε, hε⟩ := (IsSepClosed.hasEnoughRootsOfUnity k r).prim
    have hbuild : ∀ (s : ℕ), s * r = n ∨ s * r + 1 = n → ∃ B ∈ FinSubsetSet k n,
        Nat.card (charPermGroup B) = r := by
      intro s hsr; have hs0 : s ≠ 0 := by rintro rfl; simp at hsr; omega
      let L : LinearPoly k := ⟨ε, 0, hε.ne_zero (by omega)⟩
      have hLr : L ^ r = 1 :=
        LinearPoly.ext (by simp [L, hε.pow_eq_one]) (by simp [LinearPoly.const_pow, L])
      have hC_disj : ∀ (h₁ h₂ : Fin s) (j₁ j₂ : Fin r),
          ((h₁.1 + 1 : ℕ) : k) * ε ^ j₁.1 = ((h₂.1 + 1 : ℕ) : k) * ε ^ j₂.1 →
          h₁ = h₂ ∧ j₁ = j₂ := fun h₁ h₂ j₁ j₂ heq ↦ by
        have hpow := congrArg (· ^ r) heq
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j₁.1 r, mul_comm j₂.1 r,
          pow_mul, pow_mul, hε.pow_eq_one, one_pow, one_pow, mul_one, mul_one] at hpow
        have hnat : (((h₁.1 + 1) ^ r : ℕ) : k) = (((h₂.1 + 1) ^ r : ℕ) : k) := by
          rw [Nat.cast_pow, Nat.cast_pow]; exact hpow
        have hh : h₁ = h₂ := Fin.ext (by
          have := Nat.pow_left_injective (by omega : r ≠ 0) (Nat.cast_injective hnat); omega)
        subst hh
        exact ⟨rfl, Fin.ext (hε.pow_inj j₁.2 j₂.2
          (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) heq))⟩
      let C : Fin s → Set k := fun h ↦ Set.range fun j : Fin r ↦ ((h.1 + 1 : ℕ) : k) * ε ^ j.1
      let B0 : Set k := ⋃ h : Fin s, C h
      have h0_not : (0 : k) ∉ B0 := by
        simp only [B0, C, Set.mem_iUnion, Set.mem_range, not_exists]
        intro h j heq; rcases mul_eq_zero.mp heq with h1 | h2
        · exact Nat.cast_ne_zero.mpr (by omega) h1
        · exact pow_ne_zero _ (hε.ne_zero (by omega)) h2
      let B : Set k := if s * r = n then B0 else B0 ∪ {0}
      have hB0_fin : B0.Finite := Set.finite_iUnion fun _ ↦ Set.finite_range _
      have hB0_card : B0.ncard = s * r := by
        let f : Fin s × Fin r → k := fun p ↦ ((p.1.1 + 1 : ℕ) : k) * ε ^ p.2.1
        have hfinj : Function.Injective f := fun p₁ p₂ h ↦
          let ⟨h1, h2⟩ := hC_disj p₁.1 p₂.1 p₁.2 p₂.2 h; Prod.ext h1 h2
        have hrng : Set.range f = B0 := by
          ext y; simp only [Set.mem_range, Prod.exists, B0, C, Set.mem_iUnion]; tauto
        rw [← hrng, Set.ncard_range_of_injective hfinj, Nat.card_prod, Nat.card_fin, Nat.card_fin]
      have hB : B ∈ FinSubsetSet k n := by
        rcases hsr with h_eq | h_eq
        · simp only [B, h_eq, ↓reduceIte]; exact ⟨hB0_fin, hB0_card.trans h_eq⟩
        · simp only [B, show s * r ≠ n by omega, ↓reduceIte]
          exact ⟨hB0_fin.union (Set.finite_singleton 0), by
            rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr h0_not) hB0_fin
              (Set.finite_singleton 0), Set.ncard_singleton, hB0_card, h_eq]⟩
      have hL_B : L ∈ MulAction.stabilizer (LinearPoly k) B := by
        rw [MulAction.mem_stabilizer_iff, LinearPoly.smul_set_def]
        have hL_B0_sub : L.eval '' B0 ⊆ B0 := by
          rintro _ ⟨_, hx, rfl⟩; obtain ⟨h, j, rfl⟩ := Set.mem_iUnion.mp hx
          refine Set.mem_iUnion.mpr ⟨h, ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, ?_⟩
          simp only [LinearPoly.eval_def, L, add_zero]
          by_cases hj : j.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hj, pow_succ']; ring
          · have hjr : j.1 + 1 = r := by omega
            rw [hjr, Nat.mod_self, pow_zero, mul_one, mul_left_comm ε, ← pow_succ', hjr,
              hε.pow_eq_one, mul_one]
        have hL_B0 : L.eval '' B0 = B0 := Set.eq_of_subset_of_ncard_le hL_B0_sub
          (by rw [Set.ncard_image_of_injective _ L.eval_injective]) hB0_fin
        rcases hsr with h_eq | h_eq
        · simp only [B, h_eq, ↓reduceIte, hL_B0]
        · simp only [B, show s * r ≠ n by omega, ↓reduceIte, Set.image_union, Set.image_singleton,
            hL_B0, show L.eval 0 = 0 by simp [LinearPoly.eval_def, L]]
      refine ⟨B, hB, ?_⟩; have h1ltB : 1 < B.ncard := by rw [hB.2]; omega
      have hBfin : B.Finite := hB.1
      let L_elem : charPolyGroup h1ltB hBfin :=
        ⟨L, (charPolyGroup_eq_stabilizer h1ltB hBfin).symm ▸ hL_B⟩
      let τ₀ := (charPermEquivPoly h1ltB hBfin).symm L_elem
      have hτ₀_ord : orderOf τ₀ = r := by
        rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe L_elem, orderOf_eq_iff (by omega)]
        refine ⟨hLr, fun m hm hm0 h1 ↦ ?_⟩
        have hc := congrArg LinearPoly.coeff h1
        simp only [LinearPoly.coeff_pow, LinearPoly.coeff_one] at hc
        exact hε.pow_ne_one_of_pos_of_lt hm0.ne' hm hc
      have : Finite B := hB.1.to_subtype
      have : IsCyclic (charPermGroup B) := isCyclic_charPermGroup hB.1
      have hdvd_r : r ∣ Nat.card (charPermGroup B) := hτ₀_ord ▸ orderOf_dvd_natCard τ₀
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := charPermGroup B)
      have hcard_g : orderOf g = Nat.card (charPermGroup B) :=
        orderOf_eq_card_of_zpowers_eq_top (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hg x⟩)
      let M := charLinearPoly h1ltB hBfin (mem_charPermGroup_iff.mp g.2)
      have hM_B : M • B = B := charLinearPoly_smul h1ltB hBfin (mem_charPermGroup_iff.mp g.2)
      have hsum_B0 : (∑ x ∈ hB0_fin.toFinset, x) = 0 := by
        let e_p : Fin s × Fin r ≃ hB0_fin.toFinset :=
          Equiv.ofBijective (fun p ↦ ⟨((p.1.1 + 1 : ℕ) : k) * ε ^ p.2.1,
            hB0_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨p.1, ⟨p.2, rfl⟩⟩)⟩)
            ⟨fun p₁ p₂ h ↦ let ⟨a, b⟩ := hC_disj p₁.1 p₂.1 p₁.2 p₂.2 (congrArg Subtype.val h);
                Prod.ext a b, fun ⟨y, hy⟩ ↦ by
              obtain ⟨h, j, rfl⟩ := Set.mem_iUnion.mp (hB0_fin.mem_toFinset.mp hy)
              exact ⟨(h, j), rfl⟩⟩
        rw [← Finset.sum_coe_sort hB0_fin.toFinset, ← Equiv.sum_comp e_p]
        change (∑ x : Fin s × Fin r, ((x.1.1 + 1 : ℕ) : k) * ε ^ x.2.1) = 0
        rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun h _ ↦ ?_; dsimp only
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
          geom_sum_eq (hε.ne_one (by omega)), hε.pow_eq_one, sub_self, zero_div, mul_zero]
      have hsum_B : ∑ x ∈ hBfin.toFinset, x = 0 := by
        rcases hsr with h_eq | h_eq
        · rw [show hBfin.toFinset = hB0_fin.toFinset by ext x; simp [B, h_eq], hsum_B0]
        · have hne : s * r ≠ n := by omega
          rw [show hBfin.toFinset = insert 0 hB0_fin.toFinset by ext x; simp [B, hne],
            Finset.sum_insert (fun hx ↦ h0_not (hB0_fin.mem_toFinset.mp hx)), zero_add, hsum_B0]
      have hsum_img : ∑ x ∈ hBfin.toFinset, M.eval x = ∑ x ∈ hBfin.toFinset, x := by
        have himg : hBfin.toFinset.image M.eval = hBfin.toFinset := by
          ext y; simp only [Finset.mem_image, Set.Finite.mem_toFinset]
          exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ (hM_B ▸ ⟨x, hx, rfl⟩),
            fun hy ↦ by have := hM_B ▸ hy; rwa [LinearPoly.smul_set_def] at this⟩
        conv_rhs => rw [← himg]
        rw [Finset.sum_image (fun x _ y _ h ↦ M.eval_injective h)]
      have hM_const : M.const = 0 := by
        have hsum_eval : ∑ x ∈ hBfin.toFinset, M.eval x =
            M.coeff * (∑ x ∈ hBfin.toFinset, x) + hBfin.toFinset.card * M.const := by
          simp only [LinearPoly.eval_def, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
        rw [hsum_B, mul_zero, zero_add] at hsum_eval; rw [hsum_B] at hsum_img
        have hc : (hBfin.toFinset.card : k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by rw [← Set.ncard_eq_toFinset_card _ hBfin, hB.2]; omega)
        exact (mul_eq_zero.mp (hsum_eval.symm.trans hsum_img)).resolve_left hc
      have h1_mem : (1 : k) ∈ B := by
        have hmem0 : (1 : k) ∈ B0 :=
          Set.mem_iUnion.mpr ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, ⟨0, by omega⟩, by simp⟩
        rcases hsr with h_eq | h_eq
        · simp [B, h_eq, hmem0]
        · have hne : s * r ≠ n := by omega
          simp [B, hne, hmem0]
      have hM1 : M.eval 1 ∈ B := by rw [← hM_B, LinearPoly.smul_set_def]; exact ⟨1, h1_mem, rfl⟩
      rw [show M.eval 1 = M.coeff by simp [LinearPoly.eval_def, hM_const]] at hM1
      have hζ_pow : M.coeff ^ orderOf g = 1 := by
        have h_eq : (⟨M, ⟨g, rfl⟩⟩ : charPolyGroup h1ltB hBfin) =
            charPermEquivPoly h1ltB hBfin g := rfl
        have h1 : (⟨M, ⟨g, rfl⟩⟩ : charPolyGroup h1ltB hBfin) ^ orderOf g = 1 := by
          rw [h_eq, ← map_pow, pow_orderOf_eq_one, map_one]
        simpa [LinearPoly.coeff_pow] using congrArg (fun x ↦ x.1.coeff) h1
      have hM1_B0 : M.coeff ∈ B0 := by
        rcases hsr with h_eq | h_eq
        · simpa [B, h_eq] using hM1
        · simp only [B, show s * r ≠ n by omega, ↓reduceIte, Set.mem_union,
            Set.mem_singleton_iff] at hM1; exact hM1.resolve_right M.coeff_ne_zero
      obtain ⟨h₁, j₁, hj₁⟩ := Set.mem_iUnion.mp hM1_B0
      have hh₁_pow : (((h₁.1 + 1 : ℕ) : k) ^ (r * orderOf g)) = 1 := by
        have h1 : (M.coeff ^ r) ^ orderOf g = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
        rw [← hj₁, mul_pow, ← pow_mul, mul_comm j₁.1 r, pow_mul, hε.pow_eq_one, one_pow,
          mul_one] at h1; rwa [pow_mul]
      have hh₁_0 : h₁.1 = 0 := by
        have hh₁_nat : (h₁.1 + 1) ^ (r * orderOf g) = 1 :=
          Nat.cast_injective (R := k) (by rw [Nat.cast_pow, Nat.cast_one]; exact hh₁_pow)
        have := (Nat.pow_eq_one.mp hh₁_nat).resolve_right
          (Nat.mul_ne_zero (by omega) (by rw [hcard_g]; exact Nat.card_pos.ne'))
        omega
      have hζr : M.coeff ^ r = 1 := by
        have hj₁' : ((h₁.1 + 1 : ℕ) : k) * ε ^ j₁.1 = M.coeff := hj₁
        rw [← hj₁', hh₁_0, zero_add, Nat.cast_one, one_mul, ← pow_mul, mul_comm, pow_mul,
          hε.pow_eq_one, one_pow]
      have h_eq_r : orderOf g ∣ r := by
        have hgo : orderOf M.coeff = orderOf g := by
          rw [show M.coeff = ((charSlopeHom B g : kˣ) : k) from rfl, orderOf_units,
            orderOf_injective (charSlopeHom B) (charSlopeHom_injective hB.1) g]
        exact hgo ▸ orderOf_dvd_of_pow_eq_one hζr
      rw [← hcard_g]; exact Nat.dvd_antisymm h_eq_r (hcard_g ▸ hdvd_r)
    rcases hdvd with ⟨s, hs⟩ | ⟨s, hs⟩ <;>
      [exact hbuild s (Or.inl (mul_comm s r ▸ hs.symm));
       exact hbuild s (Or.inr (by rw [mul_comm s r, ← hs]; omega))]

private lemma mem_cycleFactorsFinset_permCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (e : α ≃ β) (π : Equiv.Perm α) (c : Equiv.Perm β) :
    c ∈ (e.permCongr π).cycleFactorsFinset ↔ e.symm.permCongr c ∈ π.cycleFactorsFinset := by
  simp only [Equiv.Perm.mem_cycleFactorsFinset_iff]
  let φ : Equiv.Perm β →* Equiv.Perm α :=
    { toFun := e.symm.permCongr
      map_one' := by ext u; simp [Equiv.permCongr_apply]
      map_mul' := fun x y ↦ by ext u; simp [Equiv.permCongr_apply] }
  have hpow : ∀ (m : ℤ) (z : α), ((e.symm.permCongr c) ^ m) z = e.symm ((c ^ m) (e z)) :=
    fun m z ↦ by
      have h := congrArg (· z) (map_zpow φ c m)
      simpa [φ, Equiv.permCongr_apply] using h.symm
  constructor
  · rintro ⟨⟨x, hx, hsame⟩, hc_eq⟩
    refine ⟨⟨e.symm x, by simp [Equiv.permCongr_apply, hx], fun y hy ↦ ?_⟩, fun a ha ↦ ?_⟩
    · have h1 : c (e y) ≠ e y := fun h ↦ hy (by simp [Equiv.permCongr_apply, h])
      obtain ⟨m, hm⟩ := hsame h1
      exact ⟨m, by rw [hpow, Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]⟩
    · have ha' : e a ∈ c.support := Equiv.Perm.mem_support.mpr
        fun h ↦ Equiv.Perm.mem_support.mp ha (by simp [Equiv.permCongr_apply, h])
      simp [Equiv.permCongr_apply, hc_eq (e a) ha']
  · rintro ⟨⟨x, hx, hsame⟩, hc_eq⟩
    refine ⟨⟨e x, fun h ↦ hx (by simp [Equiv.permCongr_apply, h]), fun y hy ↦ ?_⟩, fun b hb ↦ ?_⟩
    · have h1 : (e.symm.permCongr c) (e.symm y) ≠ e.symm y := by simp [Equiv.permCongr_apply, hy]
      obtain ⟨m, hm⟩ := hsame h1
      exact ⟨m, by have := congrArg e hm; rwa [hpow, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at this⟩
    · have hb' : e.symm b ∈ (e.symm.permCongr c).support :=
        Equiv.Perm.mem_support.mpr (by simp [Equiv.permCongr_apply, Equiv.Perm.mem_support.mp hb])
      simpa [Equiv.permCongr_apply] using congrArg e (hc_eq (e.symm b) hb')

private lemma card_support_permCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (e : α ≃ β) (c : Equiv.Perm β) :
    (e.symm.permCongr c).support.card = c.support.card := by
  have hbij : c.support.map e.symm.toEmbedding = (e.symm.permCongr c).support := by
    ext x; simp only [Finset.mem_map, Equiv.Perm.mem_support, Function.Embedding.coeFn_mk,
      Equiv.permCongr_apply]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨e x, fun h ↦ hx (by simp [h]), by simp⟩⟩
    subst hyx; simpa using fun h ↦ hy (e.symm.injective h)
  rw [← hbij, Finset.card_map]

private lemma card_cycleFactorsFinset_permCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (e : α ≃ β) (π : Equiv.Perm α) :
    (e.permCongr π).cycleFactorsFinset.card = π.cycleFactorsFinset.card := by
  refine Finset.card_bij (fun c _ ↦ e.symm.permCongr c)
    (fun c hc ↦ (mem_cycleFactorsFinset_permCongr e π c).mp hc)
    (fun c₁ _ c₂ _ h ↦ (Equiv.permCongr e.symm).injective h) fun d hd ↦ ?_
  have hinv : e.symm.permCongr (e.permCongr d) = d := by ext x; simp [Equiv.permCongr_apply]
  refine ⟨e.permCongr d, (mem_cycleFactorsFinset_permCongr e π (e.permCongr d)).mpr ?_, hinv⟩
  rw [hinv]; exact hd

private lemma cycleType_eq_replicate_of_forall_card {α : Type*} [DecidableEq α] [Fintype α]
    {σ : Equiv.Perm α} {r : ℕ} (h : ∀ c ∈ σ.cycleFactorsFinset, c.support.card = r) :
    σ.cycleType = Multiset.replicate σ.cycleFactorsFinset.card r := by
  rw [Equiv.Perm.cycleType_def]; refine Multiset.eq_replicate.mpr ⟨by simp, fun m hm ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hm; exact h c (Finset.mem_def.mpr hc)

/-- Corollary `\label{prescribedform}`: the permutations `σ : Equiv.Perm (Fin n)` occurring as
`enumPermIso hb hb_rng τ` for some `B ∈ FinSubsetSet k n` and `τ ∈ charPermGroup B` are those
whose disjoint cycle factors all have equal length `r` with `s * r = n` or `s * r + 1 = n`. -/
theorem exists_enumPermIso_charPerm_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∃ B ∈ FinSubsetSet k n, ∃ (b : Fin n → k)
        (hb : Function.Injective b) (hb_rng : Set.range b = B) (τ : charPermGroup B),
        enumPermIso hb hb_rng τ.1 = σ) ↔
      ∃ r : ℕ, 1 ≤ r ∧ (r ∣ n ∨ r ∣ n - 1) ∧
        (σ = 1 ∨
          ((∀ c ∈ σ.cycleFactorsFinset, c.support.card = r) ∧
          (σ.cycleFactorsFinset.card * r = n ∨ σ.cycleFactorsFinset.card * r + 1 = n))) := by
  classical
  constructor
  · rintro ⟨B, hB, b, hb, hb_rng, τ, rfl⟩
    let _ : Fintype B := hB.1.fintype
    by_cases hτ1 : τ = 1
    · refine ⟨1, le_rfl, Or.inl (one_dvd n), Or.inl (by rw [hτ1]; simp)⟩
    · have hcyc := exists_cycleFactorsFinset_length_charPerm (card_subtype_eq hB) hτ1
      have hord_dvd : orderOf τ.1 ∣ n ∨ orderOf τ.1 ∣ n - 1 := by
        rw [Subgroup.orderOf_coe]
        exact (card_charPermGroup_dvd hB).imp
          (dvd_trans (orderOf_dvd_natCard τ)) (dvd_trans (orderOf_dvd_natCard τ))
      let e : B ≃ Fin n :=
        (Equiv.ofBijective (fun j ↦ ⟨b j, hb_rng ▸ Set.mem_range_self j⟩)
          ⟨fun _ _ h ↦ hb (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
            let ⟨j, hj⟩ := hb_rng ▸ hy; ⟨j, Subtype.ext hj⟩⟩).symm
      refine ⟨orderOf τ.1, by have := hcyc.1; omega, hord_dvd, Or.inr ⟨fun c hc ↦ ?_, ?_⟩⟩
      · have hmem : e.symm.permCongr c ∈ τ.1.cycleFactorsFinset :=
          (mem_cycleFactorsFinset_permCongr e τ.1 c).mp (by simpa [enumPermIso] using hc)
        rw [← card_support_permCongr e c]; exact hcyc.2.1 (e.symm.permCongr c) hmem
      · simpa [enumPermIso, card_cycleFactorsFinset_permCongr] using hcyc.2.2
  · rintro ⟨r, hr, hdvd, hσ⟩
    rcases hσ with rfl | ⟨hlen, hsr⟩
    · obtain ⟨B, hB, _⟩ := exists_rigid_finSubsetSet (k := k) hn
      obtain ⟨b, hb, hb_rng⟩ := exists_enum_of_mem_finSubsetSet hB
      exact ⟨B, hB, b, hb, hb_rng, 1, by simp⟩
    · by_cases hcf_empty : σ.cycleFactorsFinset = ∅
      · rw [Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp hcf_empty]
        obtain ⟨B, hB, _⟩ := exists_rigid_finSubsetSet (k := k) hn
        obtain ⟨b, hb, hb_rng⟩ := exists_enum_of_mem_finSubsetSet hB
        exact ⟨B, hB, b, hb, hb_rng, 1, by simp⟩
      · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hcf_empty
        have hr2 : 2 ≤ r := by
          rw [← hlen c₀ hc₀]
          exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₀).1.two_le_card_support
        obtain ⟨B, hB, hcard⟩ := exists_finSubsetSet_card_charPermGroup_eq (k := k) hn hr hdvd
        have : Finite B := hB.1.to_subtype; let _ : Fintype B := hB.1.fintype
        have : IsCyclic (charPermGroup B) := isCyclic_charPermGroup hB.1
        obtain ⟨τ, hgen⟩ := IsCyclic.exists_generator (α := charPermGroup B)
        have hτ_ord : orderOf τ.1 = r := by
          rw [Subgroup.orderOf_coe, ← hcard]
          exact orderOf_eq_card_of_zpowers_eq_top
            (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hgen x⟩)
        have hτ1 : τ ≠ 1 := fun h ↦ by
          have h1 : orderOf τ.1 = 1 := by rw [h]; simp
          omega
        have hcyc := exists_cycleFactorsFinset_length_charPerm (card_subtype_eq hB) hτ1
        obtain ⟨b₀, hb₀, hb₀_rng⟩ := exists_enum_of_mem_finSubsetSet hB
        let σ₀ := enumPermIso hb₀ hb₀_rng τ.1
        let e : B ≃ Fin n :=
          (Equiv.ofBijective (fun j ↦ ⟨b₀ j, hb₀_rng ▸ Set.mem_range_self j⟩)
            ⟨fun _ _ h ↦ hb₀ (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
              let ⟨j, hj⟩ := hb₀_rng ▸ hy; ⟨j, Subtype.ext hj⟩⟩).symm
        have hlen₀ : ∀ c ∈ σ₀.cycleFactorsFinset, c.support.card = r := fun c hc ↦ by
          have hmem : e.symm.permCongr c ∈ τ.1.cycleFactorsFinset :=
            (mem_cycleFactorsFinset_permCongr e τ.1 c).mp (by simpa [σ₀, enumPermIso] using hc)
          rw [← card_support_permCongr e c, ← hτ_ord]; exact hcyc.2.1 (e.symm.permCongr c) hmem
        have hmap : σ₀.cycleFactorsFinset.card = τ.1.cycleFactorsFinset.card := by
          simpa [σ₀, enumPermIso] using card_cycleFactorsFinset_permCongr e τ.1
        have hcard_cf : σ₀.cycleFactorsFinset.card = σ.cycleFactorsFinset.card := by
          have hsr₀ := hcyc.2.2; rw [← hmap, hτ_ord] at hsr₀
          rcases hsr₀ with h0 | h0 <;> rcases hsr with h1 | h1 <;> nlinarith
        have hct_eq : σ₀.cycleType = σ.cycleType := by
          rw [cycleType_eq_replicate_of_forall_card hlen₀,
            cycleType_eq_replicate_of_forall_card hlen, hcard_cf]
        obtain ⟨ρ, hρ⟩ := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct_eq
        refine ⟨B, hB, b₀ ∘ (ρ⁻¹ : Equiv.Perm (Fin n)),
          hb₀.comp (ρ⁻¹ : Equiv.Perm (Fin n)).injective,
          by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hb₀_rng], τ, ?_⟩
        rw [enumPermIso_conj hb₀ hb₀_rng (ρ⁻¹ : Equiv.Perm (Fin n)) τ.1, inv_inv, hρ.eq,
          mul_inv_cancel_right]

/-- Corollary `\label{hbgeom}`: the set of characteristic numbers `charNumber n B` as `B` ranges
over `FinSubsetSet k n` (`3 ≤ n`) is `{n! / r | r ≥ 1 ∧ (r ∣ n ∨ r ∣ n - 1)}`. -/
theorem range_charNumber_eq {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 3 ≤ n) :
    {m : ℕ | ∃ B ∈ FinSubsetSet k n, charNumber (k := k) n B = m} =
      {m : ℕ | ∃ r : ℕ, 1 ≤ r ∧ (r ∣ n ∨ r ∣ n - 1) ∧ m = n.factorial / r} := by
  ext m; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨B, hB, hm⟩ ↦ ?_, fun ⟨r, hr, hdvd, hm⟩ ↦ ?_⟩
  · have : Finite B := hB.1.to_subtype
    refine ⟨Nat.card (charPermGroup B), Nat.card_pos, card_charPermGroup_dvd hB, ?_⟩
    rw [← hm, ← charNumber_mul_card_charPermGroup_eq_factorial (by omega) hB,
      Nat.mul_div_cancel _ Nat.card_pos]
  · obtain ⟨B, hB, hcard⟩ := exists_finSubsetSet_card_charPermGroup_eq (k := k) hn hr hdvd
    exact ⟨B, hB, by rw [hm, ← charNumber_mul_card_charPermGroup_eq_factorial (by omega) hB, hcard,
      Nat.mul_div_cancel _ hr]⟩

/-- Corollary `\label{witntwo}`: an involution `τ : Equiv.Perm B` of order `2` belongs to
`charPermGroup B` iff `(b : k) + (τ b : k)` is constant over `b : B`. -/
theorem mem_charPermGroup_of_orderOf_eq_two_iff {k : Type*} [Field k] [CharZero k]
    {B : Set k} (hBfin : B.Finite) {τ : Equiv.Perm B} (hord : orderOf τ = 2) :
    τ ∈ charPermGroup B ↔ ∀ b₁ b₂ : B, (b₁ : k) + (τ b₁ : k) = (b₂ : k) + (τ b₂ : k) := by
  classical
  let _ : Fintype B := hBfin.fintype
  have hτ1 : τ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  constructor
  · intro hτ
    obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr
      (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.not.mpr hτ1)
    have hc_len : c₀.support.card = 2 := by
      have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₀).1
      have hdvd : c₀.support.card ∣ orderOf τ := Equiv.Perm.dvd_of_mem_cycleType
        (by rw [Equiv.Perm.cycleType_def, Multiset.mem_map]
            exact ⟨c₀, Finset.mem_def.mpr hc₀, rfl⟩)
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) (hord ▸ hdvd)) hcyc.two_le_card_support
    have hprim := hc_len ▸ isPrimitiveRoot_charSlope_of_mem_cycleFactorsFinset (τ := ⟨τ, hτ⟩) hc₀
    have hslope : charSlope τ = -1 :=
      (sq_eq_one_iff.mp hprim.pow_eq_one).resolve_left (hprim.ne_one (by omega))
    intro b₁ b₂; by_cases h12 : b₁ = b₂
    · rw [h12]
    · have hq := diffQuotient_eq_charSlope (mem_charPermGroup_iff.mp hτ) h12
      rw [hslope, diffQuotient_def, div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr h12))] at hq
      linear_combination hq
  · intro hsum; refine ⟨-1, fun b₁ b₂ h12 ↦ ?_⟩
    rw [diffQuotient_def, div_eq_iff (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr h12))]
    linear_combination hsum b₁ b₂

end ExceptionalClasses

end Papers.arxiv_2301_12771

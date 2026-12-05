module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Davis, Sophie Huczynska, Laura
   Johnson, John Polhill, "Denniston partial difference sets exist in the odd prime case",
   arXiv:2311.00512, https://arxiv.org/abs/2311.00512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00512.Cyclotomy
public import PaperLib.Combinatorics.DifferenceSet.CharacterDuality
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

import PaperLib.Combinatorics.Additive.Bohr
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring

/-!
# Additive Characters, Ma's Characterization, and Cyclotomic Character Sums

This module formalizes Section 4 of Davis, Huczynska, Johnson, and Polhill (`arXiv:2311.00512v1`)
together with the cyclotomic trace-character sum evaluations required in Section 5, proved under
standard Lean axioms:

1. **Additive characters and trace parameterization (`main.tex:265-269`)**:
   uniqueness of `Algebra (ZMod p) R` (`algebra_zmod_eq`, `trace_zmod_eq_zmodAlgebra`),
   root-of-unity property (`addChar_pow_eq_one_of_nsmul_eq_zero`,
   `addChar_zpow_eq_one_of_zsmul_eq_zero`), finite-field trace characters
   `fieldTraceAddChar`, the isomorphism `fieldTraceAddCharEquiv : F ≃+ AddChar F ℂ`, primitive-power
   parameterization `exists_pow_eq_of_ne_zero_addChar`, and product characters
   `prodAddCharEquiv` with `prodAddCharEquiv_charSum_product`.
2. **Ma's characterization and repaired Delsarte dual PDSs (`main.tex:272-292`)**:
   `characterTHPDSs` (`\label{characterTHPDSs}`), `dualPDS_pos_repaired` (`\label{dualPDS}`) with
   its algebraic Type II certificate `dualPDS_pos_repaired_isTypeIIPDS`, and
   `dualPDS_neg_repaired` with its algebraic Type II certificate
   `dualPDS_neg_repaired_isTypeIIPDS` (the negative-eigenvalue Delsarte dual branch).
3. **Cyclotomic and trace-kernel character sums (`main.tex:325-359`)**:
   principal and nonprincipal character sums over `cyclotomicClass` and `Finset.univ.erase 0`,
   prime-subfield character sums (`sum_fieldTraceAddChar_primeSubfield`), and the trace-kernel
   dichotomy `sum_fieldTraceAddChar_cyclotomicClass`.
-/

public section

namespace Papers.arxiv_2311_00512

open Finset

/-! ### 1. `ZMod.algebra` Alignment, Trace Characters, and Product Characters -/

section ZModAlignment

/-- Any two `Algebra (ZMod p) R` structures on a ring `R` coincide (`Subsingleton` via
`Algebra.algebra_ext`). -/
theorem algebra_zmod_eq (p : ℕ) {R : Type*} [Ring R] (A₁ A₂ : Algebra (ZMod p) R) :
    A₁ = A₂ :=
  Algebra.algebra_ext A₁ A₂ (RingHom.congr_fun (Subsingleton.elim _ _))

/-- Over a ring `R` of characteristic `p`, `algebraMap (ZMod p) R` for any `[Algebra (ZMod p) R]`
instance coincides with `ZMod.castHom dvd_rfl R`. -/
theorem algebraMap_zmod_eq_castHom (p : ℕ) {R : Type*} [Ring R] [CharP R p]
    [A : Algebra (ZMod p) R] :
    algebraMap (ZMod p) R = ZMod.castHom dvd_rfl R := by
  have h := algebra_zmod_eq p A (ZMod.algebra R p)
  exact congrArg (fun inst ↦ @algebraMap (ZMod p) R _ _ inst) h

/-- `Algebra.trace (ZMod p) F` is independent of the choice of `[Algebra (ZMod p) F]`
instance. -/
theorem trace_zmod_eq (p : ℕ) {F : Type*} [Field F] (A₁ A₂ : Algebra (ZMod p) F) (x : F) :
    @Algebra.trace (ZMod p) F _ _ A₁ x = @Algebra.trace (ZMod p) F _ _ A₂ x := by
  cases algebra_zmod_eq p A₁ A₂
  rfl

/-- Any `[Algebra (ZMod p) F]` instance yields the same `Algebra.trace (ZMod p) F` as
`ZMod.algebra F p`. -/
theorem trace_zmod_eq_zmodAlgebra (p : ℕ) {F : Type*} [Field F] [CharP F p]
    [A : Algebra (ZMod p) F] (x : F) :
    Algebra.trace (ZMod p) F x = @Algebra.trace (ZMod p) F _ _ (ZMod.algebra F p) x :=
  trace_zmod_eq p A (ZMod.algebra F p) x

end ZModAlignment

section AddCharBasics

/-- If `n • g = 0` in an additive abelian group `G`, then `χ g ^ n = 1` for every additive
character `χ : AddChar G ℂ` (`main.tex:265-266`). -/
theorem addChar_pow_eq_one_of_nsmul_eq_zero {G : Type*} [AddCommGroup G] (χ : AddChar G ℂ)
    {n : ℕ} {g : G} (hg : n • g = 0) :
    χ g ^ n = 1 := by
  rw [← χ.map_nsmul_eq_pow n g, hg, χ.map_zero_eq_one]

/-- Integer-scalar form of `addChar_pow_eq_one_of_nsmul_eq_zero`: if `(n : ℤ) • g = 0`, then
`χ g ^ n = 1` (`main.tex:265-266`). -/
theorem addChar_zpow_eq_one_of_zsmul_eq_zero {G : Type*} [AddCommGroup G] (χ : AddChar G ℂ)
    {n : ℤ} {g : G} (hg : n • g = 0) :
    χ g ^ n = 1 := by
  rw [← χ.map_zsmul_eq_zpow n g, hg, χ.map_zero_eq_one]

/-- The additive character `x ↦ FiniteField.traceAddChar p F (a * x)` on a field `F` of
characteristic `p` (`main.tex:267-269`). -/
noncomputable def fieldTraceAddChar (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p]
    (a : F) : AddChar F ℂ :=
  (FiniteField.traceAddChar p F).compAddMonoidHom (AddMonoidHom.mulLeft a)

/-- Definitional unfolding of `fieldTraceAddChar`. -/
lemma fieldTraceAddChar_def (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] (a : F) :
    fieldTraceAddChar p F a =
      (FiniteField.traceAddChar p F).compAddMonoidHom (AddMonoidHom.mulLeft a) := by
  rfl

/-- Evaluation formula for `fieldTraceAddChar`. -/
@[simp, grind =]
theorem fieldTraceAddChar_apply (p : ℕ) [NeZero p] {F : Type*} [Field F] [CharP F p]
    (a x : F) :
    fieldTraceAddChar p F a x = FiniteField.traceAddChar p F (a * x) := by
  rfl

/-- `fieldTraceAddChar p F 0` is the principal character `0`. -/
@[simp]
theorem fieldTraceAddChar_zero (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] :
    fieldTraceAddChar p F 0 = 0 := by
  ext x
  simp [fieldTraceAddChar_apply]

/-- `fieldTraceAddChar p F 1` is the canonical trace character `FiniteField.traceAddChar p F`. -/
@[simp]
theorem fieldTraceAddChar_one (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] :
    fieldTraceAddChar p F 1 = FiniteField.traceAddChar p F := by
  ext x
  simp [fieldTraceAddChar_apply]

/-- Additivity of `a ↦ fieldTraceAddChar p F a`. -/
theorem fieldTraceAddChar_add (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] (a b : F) :
    fieldTraceAddChar p F (a + b) = fieldTraceAddChar p F a + fieldTraceAddChar p F b := by
  ext x
  rw [fieldTraceAddChar_apply, add_mul, AddChar.map_add_eq_mul, AddChar.add_apply,
    fieldTraceAddChar_apply, fieldTraceAddChar_apply]

/-- Negation of the parameter corresponds to negation (conjugation) of `fieldTraceAddChar`. -/
theorem fieldTraceAddChar_neg (p : ℕ) [NeZero p] (F : Type*) [Field F] [CharP F p] (a : F) :
    fieldTraceAddChar p F (-a) = -fieldTraceAddChar p F a := by
  ext x
  rw [fieldTraceAddChar_apply, neg_mul, AddChar.neg_apply, fieldTraceAddChar_apply, mul_neg]

/-- Evaluation of `fieldTraceAddChar` in terms of `ZMod.stdAddChar` and any `[Algebra (ZMod p) F]`
instance. -/
theorem fieldTraceAddChar_apply_of_algebra (p : ℕ) [NeZero p] {F : Type*} [Field F] [CharP F p]
    [A : Algebra (ZMod p) F] (a x : F) :
    fieldTraceAddChar p F a x = ZMod.stdAddChar (Algebra.trace (ZMod p) F (a * x)) := by
  rw [fieldTraceAddChar_apply, FiniteField.traceAddChar_apply]
  exact congrArg ZMod.stdAddChar (trace_zmod_eq p _ A (a * x))

/-- Exponential representation of `fieldTraceAddChar` with respect to any `[Algebra (ZMod p) F]`
instance (`main.tex:267-268`). -/
theorem fieldTraceAddChar_eq_exp_of_algebra (p : ℕ) [NeZero p] {F : Type*} [Field F] [CharP F p]
    [A : Algebra (ZMod p) F] (a x : F) :
    fieldTraceAddChar p F a x =
      Complex.exp
        (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F (a * x)).val : ℂ) / p) := by
  rw [fieldTraceAddChar_apply, FiniteField.traceAddChar_eq_exp, trace_zmod_eq p _ A (a * x)]

/-- `fieldTraceAddChar p F a x = 1` iff `Algebra.trace (ZMod p) F (a * x) = 0`, for any
`[Algebra (ZMod p) F]` instance. -/
theorem fieldTraceAddChar_eq_one_iff_of_algebra (p : ℕ) [NeZero p] {F : Type*} [Field F]
    [CharP F p] [A : Algebra (ZMod p) F] (a x : F) :
    fieldTraceAddChar p F a x = 1 ↔ Algebra.trace (ZMod p) F (a * x) = 0 := by
  rw [fieldTraceAddChar_apply, FiniteField.traceAddChar_eq_one_iff, trace_zmod_eq p _ A (a * x)]

end AddCharBasics

section FieldTraceCharEquiv

attribute [local instance] ZMod.algebra

/-- A trace character `fieldTraceAddChar p F a` is principal iff `a = 0`. -/
@[simp]
theorem fieldTraceAddChar_eq_zero_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [CharP F p] (a : F) :
    fieldTraceAddChar p F a = 0 ↔ a = 0 := by
  constructor
  · intro ha
    apply FiniteField.eq_zero_of_forall_trace_mul_eq_zero p
    intro x
    have hx := DFunLike.congr_fun ha x
    rw [AddChar.zero_apply, fieldTraceAddChar_apply, FiniteField.traceAddChar_eq_one_iff] at hx
    exact hx
  · rintro rfl
    exact fieldTraceAddChar_zero p F

private noncomputable def fieldTraceAddCharHom (p : ℕ) [NeZero p] (F : Type*) [Field F]
    [CharP F p] : F →+ AddChar F ℂ where
  toFun := fieldTraceAddChar p F
  map_zero' := fieldTraceAddChar_zero p F
  map_add' := fieldTraceAddChar_add p F

/-- Additive group isomorphism `F ≃+ AddChar F ℂ` sending `a` to `fieldTraceAddChar p F a`,
injective by trace nondegeneracy and surjective by cardinality (`AddChar.card_eq`). -/
noncomputable def fieldTraceAddCharEquiv (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [CharP F p] : F ≃+ AddChar F ℂ := by
  classical
  refine AddEquiv.ofBijective (fieldTraceAddCharHom p F) ?_
  have hinj : Function.Injective (fieldTraceAddCharHom p F) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact (fieldTraceAddChar_eq_zero_iff p a).mp ha
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, AddChar.card_eq.symm⟩

/-- Definitional unfolding of `fieldTraceAddCharEquiv`. -/
lemma fieldTraceAddCharEquiv_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [CharP F p] (a : F) :
    fieldTraceAddCharEquiv p F a = fieldTraceAddChar p F a := by
  rfl

/-- Application lemma for `fieldTraceAddCharEquiv`. -/
@[simp, grind =]
theorem fieldTraceAddCharEquiv_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [CharP F p] (a : F) :
    fieldTraceAddCharEquiv p F a = fieldTraceAddChar p F a := by
  rfl

/-- Every nonprincipal additive character of a finite field `F` of prime characteristic `p` has
the form `fieldTraceAddChar p F (ω ^ k)` for some `k < Fintype.card F - 1` whenever `ω` is a
primitive element of `F` (`main.tex:267-269`). -/
theorem exists_pow_eq_of_ne_zero_addChar (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] {ω : F} (hω : IsPrimitiveElement ω) {χ : AddChar F ℂ}
    (hχ : χ ≠ 0) :
    ∃ k < Fintype.card F - 1, χ = fieldTraceAddChar p F (ω ^ k) := by
  let a : F := (fieldTraceAddCharEquiv p F).symm χ
  have ha : a ≠ 0 := by
    intro h0
    apply hχ
    have h1 := (fieldTraceAddCharEquiv p F).apply_symm_apply χ
    change fieldTraceAddCharEquiv p F a = χ at h1
    rw [h0, map_zero] at h1
    exact h1.symm
  obtain ⟨k, hk, hka⟩ := hω.pow_surj_lt ha
  refine ⟨k, hk, ?_⟩
  rw [hka, ← fieldTraceAddCharEquiv_apply p F a]
  exact ((fieldTraceAddCharEquiv p F).apply_symm_apply χ).symm

end FieldTraceCharEquiv

section ProductCharacters

/-- Canonical isomorphism `AddChar G ℂ × AddChar H ℂ ≃+ AddChar (G × H) ℂ` sending
`(χ, ψ)` to `(x, y) ↦ χ x * ψ y` (`main.tex:322`). -/
noncomputable def prodAddCharEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    AddChar G ℂ × AddChar H ℂ ≃+ AddChar (G × H) ℂ where
  toFun p :=
    { toFun := fun q ↦ p.1 q.1 * p.2 q.2
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
        ring }
  invFun Φ :=
    (Φ.compAddMonoidHom (AddMonoidHom.inl G H), Φ.compAddMonoidHom (AddMonoidHom.inr G H))
  left_inv p := by
    ext x
    · simp
    · simp
  right_inv Φ := by
    ext q
    change Φ (q.1, 0) * Φ (0, q.2) = Φ q
    rw [← Φ.map_add_eq_mul, Prod.mk_add_mk, add_zero, zero_add]
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, AddChar.add_apply, AddChar.coe_mk]
    ring

/-- Definitional unfolding of `prodAddCharEquiv`. -/
lemma prodAddCharEquiv_def (G H : Type*) [AddCommGroup G] [AddCommGroup H]
    (p : AddChar G ℂ × AddChar H ℂ) :
    ⇑(prodAddCharEquiv G H p) = fun q : G × H ↦ p.1 q.1 * p.2 q.2 := by
  rfl

/-- Application lemma for `prodAddCharEquiv`. -/
@[simp, grind =]
theorem prodAddCharEquiv_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : AddChar G ℂ × AddChar H ℂ) (q : G × H) :
    prodAddCharEquiv G H p q = p.1 q.1 * p.2 q.2 := by
  rfl

/-- First component of `(prodAddCharEquiv G H).symm Φ`. -/
@[simp]
theorem prodAddCharEquiv_symm_fst {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (Φ : AddChar (G × H) ℂ) (x : G) :
    ((prodAddCharEquiv G H).symm Φ).1 x = Φ (x, 0) := by
  rfl

/-- Second component of `(prodAddCharEquiv G H).symm Φ`. -/
@[simp]
theorem prodAddCharEquiv_symm_snd {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (Φ : AddChar (G × H) ℂ) (y : H) :
    ((prodAddCharEquiv G H).symm Φ).2 y = Φ (0, y) := by
  rfl

/-- Characterization of when `prodAddCharEquiv G H (χ, ψ)` is principal. -/
theorem prodAddCharEquiv_eq_zero_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (χ : AddChar G ℂ) (ψ : AddChar H ℂ) :
    prodAddCharEquiv G H (χ, ψ) = 0 ↔ χ = 0 ∧ ψ = 0 := by
  rw [(prodAddCharEquiv G H).map_eq_zero_iff, Prod.mk_eq_zero]

/-- Characterization of when `prodAddCharEquiv G H (χ, ψ)` is nonprincipal. -/
theorem prodAddCharEquiv_ne_zero_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (χ : AddChar G ℂ) (ψ : AddChar H ℂ) :
    prodAddCharEquiv G H (χ, ψ) ≠ 0 ↔ χ ≠ 0 ∨ ψ ≠ 0 := by
  rw [ne_eq, prodAddCharEquiv_eq_zero_iff, not_and_or]

/-- Every additive character on `G × H` factors as `prodAddCharEquiv G H (χ, ψ)`
(`main.tex:322`). -/
theorem exists_prodAddCharEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (Φ : AddChar (G × H) ℂ) :
    ∃ (χ : AddChar G ℂ) (ψ : AddChar H ℂ), Φ = prodAddCharEquiv G H (χ, ψ) :=
  ⟨((prodAddCharEquiv G H).symm Φ).1, ((prodAddCharEquiv G H).symm Φ).2,
    ((prodAddCharEquiv G H).apply_symm_apply Φ).symm⟩

/-- Character sum of a product character over a Cartesian product `A ×ˢ B`. -/
theorem prodAddCharEquiv_charSum_product {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (χ : AddChar G ℂ) (ψ : AddChar H ℂ) (A : Finset G) (B : Finset H) :
    (prodAddCharEquiv G H (χ, ψ)).charSum (A ×ˢ B) = χ.charSum A * ψ.charSum B := by
  rw [AddChar.charSum_def, Finset.sum_product, AddChar.charSum_def, AddChar.charSum_def,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    prodAddCharEquiv_apply (χ, ψ) (x, y)

end ProductCharacters

/-! ### 2. Ma's Character-Sum Characterization and Repaired Delsarte Duality -/

section CharacterDualityWrappers

/-- **Ma's Character-Sum Characterization** (`\label{characterTHPDSs}`, `main.tex:272-275`,
general `ℕ` parameters without requiring `0 < l, 0 < m`): a subset `D ⊆ G` of size `k > 0`
with `0 ∉ D`, `-D = D`, and `k^2 = k + l*k + m*(v - k - 1)` is a regular `(v, k, l, m)`-PDS
iff every nonprincipal character sum `ψ.charSum D` lies in
`{((l - m) ± √(pdsDiscriminant k l m)) / 2}`. -/
theorem characterTHPDSs {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hv : Fintype.card G = v) (hk : #D = k) (hkpos : 0 < k)
    (h0 : (0 : G) ∉ D) (hneg : D.IsNegClosed) (hcount : k * k = k + l * k + m * (v - k - 1)) :
    D.IsRegularPDS v k l m ↔
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
        ψ.charSum D = (((l : ℂ) - m) + (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 ∨
          ψ.charSum D = (((l : ℂ) - m) - (Real.sqrt (pdsDiscriminant k l m : ℝ) : ℂ)) / 2 :=
  Finset.isRegularPDS_iff_charSum_mem hv hk hkpos h0 hneg hcount

/-- Alternative discriminant form matching `((μ - λ)^2 + 4*(k - μ))` (`main.tex:274`). -/
theorem pdsDiscriminant_eq_sub_sq (k l m : ℕ) :
    pdsDiscriminant k l m = ((m : ℤ) - l) ^ 2 + 4 * ((k : ℤ) - m) := by
  rw [Finset.pdsDiscriminant_def]
  ring

/-- **Repaired Delsarte Dual PDS Theorem (positive branch)** (`\label{dualPDS}`,
`main.tex:281-292`, repairing `γ := k - m` in place of `k - l`, `v^2 / Δ` in `λ*`, and the
grouping in `((v - 2*k + β - √Δ) / √Δ)^2`). -/
theorem dualPDS_pos_repaired {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m) (hk : 0 < k)
    (hkv : k < v - 1) :
    ∃ k' l' m' : ℕ, (Finset.dualPDSPos D k l m).IsRegularPDS v k' l' m' ∧
      0 < k' ∧ k' < v - 1 ∧
      let β : ℝ := (l : ℝ) - m
      let γ : ℝ := (k : ℝ) - m
      let Δ : ℝ := β ^ 2 + 4 * γ
      let r : ℝ := Real.sqrt Δ
      (k' : ℝ) = ((r - β) * ((v : ℝ) - 1) - 2 * k) / (2 * r) ∧
      (m' : ℝ) = (4 * k' - (v : ℝ) ^ 2 / Δ + (((v : ℝ) - 2 * k + β - r) / r) ^ 2) / 4 ∧
      (l' : ℝ) = ((v : ℝ) - 2 * k + β - r) / r + m' := by
  obtain ⟨k', l', m', hpds, hk', hk'lt, hβ', hk'eq, hm'eq, hl'eq⟩ :=
    hD.exists_isRegularPDS_dualPDSPos hk hkv
  have hΔ_eq : ((l : ℝ) - m) ^ 2 + 4 * ((k : ℝ) - m) = (Finset.pdsDiscriminant k l m : ℝ) := by
    rw [Finset.pdsDiscriminant_def]; push_cast; ring
  refine ⟨k', l', m', hpds, hk', hk'lt, ?_⟩
  dsimp only
  rw [hΔ_eq]
  refine ⟨hk'eq, ?_, ?_⟩
  · change (m' : ℝ) = _ at hm'eq
    change ((l' : ℝ) - m') = _ at hβ'
    rw [hm'eq, hβ']
  · change (l' : ℝ) = _ at hl'eq
    change ((l' : ℝ) - m') = _ at hβ'
    rw [hl'eq, hβ']

/-- Algebraic Type II certificate for `dualPDSPos` (`Finset.isTypeIIPDS_dualPDSPos_of_eq`). -/
theorem dualPDS_pos_repaired_isTypeIIPDS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l m r k' l' m' : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m) (hk : 0 < k)
    (hkv : k < v - 1) (hrpos : 0 < r) (hr : (r : ℤ) ^ 2 = Finset.pdsDiscriminant k l m)
    (hk' : 2 * (r : ℤ) * k' = ((r : ℤ) - ((l : ℤ) - m)) * ((v : ℤ) - 1) - 2 * k)
    (hlm' : (r : ℤ) * ((l' : ℤ) - m') = (v : ℤ) - 2 * k + ((l : ℤ) - m) - r)
    (hm' : 4 * (r : ℤ) ^ 2 * m' =
      4 * (r : ℤ) ^ 2 * k' - (v : ℤ) ^ 2 + ((v : ℤ) - 2 * k + ((l : ℤ) - m) - r) ^ 2) :
    (Finset.dualPDSPos D k l m).IsTypeIIPDS v k' l' m' :=
  Finset.isTypeIIPDS_dualPDSPos_of_eq hD hk hkv hrpos hr hk' hlm' hm'

/-- **Delsarte Dual PDS Theorem (negative branch)**: companion to `dualPDS_pos_repaired` for
`Finset.dualPDSNeg`, which yields the Denniston `r = m - 1` dual parameters from `r = 1`. -/
theorem dualPDS_neg_repaired {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m) (hk : 0 < k)
    (hkv : k < v - 1) :
    ∃ k' l' m' : ℕ, (Finset.dualPDSNeg D k l m).IsRegularPDS v k' l' m' ∧
      0 < k' ∧ k' < v - 1 ∧
      let β : ℝ := (l : ℝ) - m
      let γ : ℝ := (k : ℝ) - m
      let Δ : ℝ := β ^ 2 + 4 * γ
      let r : ℝ := Real.sqrt Δ
      (k' : ℝ) = ((r + β) * ((v : ℝ) - 1) + 2 * k) / (2 * r) ∧
      (m' : ℝ) = (4 * k' - (v : ℝ) ^ 2 / Δ + ((-(v : ℝ) + 2 * k - β - r) / r) ^ 2) / 4 ∧
      (l' : ℝ) = (-(v : ℝ) + 2 * k - β - r) / r + m' := by
  obtain ⟨k', l', m', hpds, hk', hk'lt, hβ', hk'eq, hm'eq, hl'eq⟩ :=
    hD.exists_isRegularPDS_dualPDSNeg hk hkv
  have hΔ_eq : ((l : ℝ) - m) ^ 2 + 4 * ((k : ℝ) - m) = (Finset.pdsDiscriminant k l m : ℝ) := by
    rw [Finset.pdsDiscriminant_def]; push_cast; ring
  refine ⟨k', l', m', hpds, hk', hk'lt, ?_⟩
  dsimp only
  rw [hΔ_eq]
  refine ⟨hk'eq, ?_, ?_⟩
  · change (m' : ℝ) = _ at hm'eq
    change ((l' : ℝ) - m') = _ at hβ'
    rw [hm'eq, hβ']
  · change (l' : ℝ) = _ at hl'eq
    change ((l' : ℝ) - m') = _ at hβ'
    rw [hl'eq, hβ']

/-- Algebraic Type II certificate for `dualPDSNeg` (`Finset.isTypeIIPDS_dualPDSNeg_of_eq`). -/
theorem dualPDS_neg_repaired_isTypeIIPDS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l m r k' l' m' : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m) (hk : 0 < k)
    (hkv : k < v - 1) (hrpos : 0 < r) (hr : (r : ℤ) ^ 2 = Finset.pdsDiscriminant k l m)
    (hk' : 2 * (r : ℤ) * k' = ((r : ℤ) + ((l : ℤ) - m)) * ((v : ℤ) - 1) + 2 * k)
    (hlm' : (r : ℤ) * ((l' : ℤ) - m') = -(v : ℤ) + 2 * k - ((l : ℤ) - m) - r)
    (hm' : 4 * (r : ℤ) ^ 2 * m' =
      4 * (r : ℤ) ^ 2 * k' - (v : ℤ) ^ 2 + (-(v : ℤ) + 2 * k - ((l : ℤ) - m) - r) ^ 2) :
    (Finset.dualPDSNeg D k l m).IsTypeIIPDS v k' l' m' :=
  Finset.isTypeIIPDS_dualPDSNeg_of_eq hD hk hkv hrpos hr hk' hlm' hm'

end CharacterDualityWrappers

/-! ### 3. Cyclotomic and Trace-Kernel Character Sums (`main.tex:325-359`) -/

section CyclotomicCharacterSums

/-- When `Fintype.card F = p ^ m` (`p` prime) and `e = (p ^ m - 1) / (p - 1)`, each cyclotomic
class of order `e` in `F` has cardinality `p - 1`. -/
theorem card_cyclotomicClass_prime_sub (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] {ω : F} (hω : IsPrimitiveElement ω) {m e : ℕ} (hm : Fintype.card F = p ^ m)
    (he : e = (p ^ m - 1) / (p - 1)) (i : ℕ) :
    #(cyclotomicClass ω e i) = p - 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp1
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exfalso
      have hcard1 : Fintype.card F = 1 := by simpa using hm
      exact Fintype.one_lt_card.ne hcard1.symm
    · exact hpos
  have hpow_gt : 1 < p ^ m := one_lt_pow₀ hp1 hm_pos.ne'
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : (p - 1) * e = Fintype.card F - 1 := by
    rw [he, hm]; exact Nat.mul_div_cancel' hdvd_pm
  have hdvd_card : e ∣ Fintype.card F - 1 := ⟨p - 1, by rw [← he_mul, mul_comm]⟩
  have he_pos : 0 < e := by
    rw [he]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hpow_gt) hdvd_pm) hp_sub_pos
  rw [card_cyclotomicClass hω hdvd_card he_pos i]
  exact Nat.div_eq_of_eq_mul_left he_pos (by rw [← he_mul, mul_comm])

/-- Character sum of a principal character over `cyclotomicClass ω e i` (`main.tex:325`). -/
theorem sum_addChar_cyclotomicClass_principal (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] {ω : F} (hω : IsPrimitiveElement ω) {m e : ℕ} (hm : Fintype.card F = p ^ m)
    (he : e = (p ^ m - 1) / (p - 1)) (i : ℕ) {χ : AddChar F ℂ} (hχ : χ = 0) :
    χ.charSum (cyclotomicClass ω e i) = (p : ℂ) - 1 := by
  subst hχ
  rw [AddChar.zero_charSum, card_cyclotomicClass_prime_sub p hω hm he i,
    Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]

/-- Every nonprincipal character on a finite abelian group sums to `-1` over `Finset.univ.erase 0`
(`main.tex:330, 337`). -/
theorem sum_addChar_erase_zero_eq_neg_one {E : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum (Finset.univ.erase 0) = -1 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset E) (fun x ↦ ψ x) (Finset.mem_univ (0 : E))
  rw [ψ.map_zero_eq_one, AddChar.sum_eq_zero_iff_ne_zero.mpr hψ] at h
  rw [AddChar.charSum_def]
  exact eq_neg_of_add_eq_zero_right h

/-- Character sum of `fieldTraceAddChar p F c` over the nonzero prime subfield `𝔽_pˣ` inside `F`:
equals `p - 1` when `Algebra.trace (ZMod p) F c = 0`, and `-1` otherwise. -/
theorem sum_fieldTraceAddChar_primeSubfield (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] (c : F) :
    ∑ u ∈ (Finset.primeSubfieldFinset F p).erase 0, fieldTraceAddChar p F c u =
      if Algebra.trace (ZMod p) F c = 0 then (p : ℂ) - 1 else -1 := by
  have hcast : ∀ t : ZMod p, algebraMap (ZMod p) F t = ZMod.castHom dvd_rfl F t :=
    fun t ↦ congrFun (congrArg DFunLike.coe (algebraMap_zmod_eq_castHom p)) t
  have hbij :
      ∑ u ∈ (Finset.primeSubfieldFinset F p).erase 0, fieldTraceAddChar p F c u =
        ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ZMod.stdAddChar (Algebra.trace (ZMod p) F c * t) := by
    refine (Finset.sum_bij (fun (t : ZMod p) _ ↦ algebraMap (ZMod p) F t)
      ?_ ?_ ?_ ?_).symm
    · intro t ht
      rw [Finset.mem_erase, Finset.mem_primeSubfieldFinset_iff]
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      exact ⟨mt (fun h ↦ (algebraMap (ZMod p) F).injective (by simpa using h)) ht0,
        ⟨t, (hcast t).symm⟩⟩
    · intro t₁ _ t₂ _ h
      exact (algebraMap (ZMod p) F).injective h
    · intro u hu
      rw [Finset.mem_erase, Finset.mem_primeSubfieldFinset_iff] at hu
      rcases hu.2 with ⟨t, rfl⟩
      refine ⟨t, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩, hcast t⟩
      intro ht0
      apply hu.1
      rw [ht0, map_zero]
    · intro t _
      rw [fieldTraceAddChar_apply_of_algebra]
      have hmul : c * algebraMap (ZMod p) F t = t • c := by
        rw [Algebra.smul_def, mul_comm]
      rw [hmul, LinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [hbij]
  split_ifs with htr
  · have hsum : ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ZMod.stdAddChar (Algebra.trace (ZMod p) F c * t) =
        ∑ _t ∈ (Finset.univ : Finset (ZMod p)).erase 0, (1 : ℂ) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [htr, zero_mul, AddChar.map_zero_eq_one]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card p,
      Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  · let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (Algebra.trace (ZMod p) F c)
    have hψ : ψ ≠ 0 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 (Algebra.trace (ZMod p) F c)⁻¹
      rw [AddChar.zero_apply] at h1
      change ZMod.stdAddChar (Algebra.trace (ZMod p) F c * (Algebra.trace (ZMod p) F c)⁻¹) = 1
        at h1
      rw [mul_inv_cancel₀ htr, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact one_ne_zero (ZMod.injective_stdAddChar h1)
    simpa [ψ, AddChar.charSum_def, AddChar.mulShift_apply] using
      sum_addChar_erase_zero_eq_neg_one hψ

/-- Vanishing of `Algebra.trace (ZMod p) F (ω ^ n)` depends only on `n % e` for
`e = (Fintype.card F - 1) / (p - 1)` when `ω` is primitive. -/
theorem trace_pow_mod_eq_zero_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [CharP F p] [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω)
    {e : ℕ} (he : e = (Fintype.card F - 1) / (p - 1)) (n : ℕ) :
    Algebra.trace (ZMod p) F (ω ^ n) = 0 ↔ Algebra.trace (ZMod p) F (ω ^ (n % e)) = 0 := by
  classical
  have hmem : (ω ^ e) ^ (n / e) ∈ (Finset.primeSubfieldFinset F p).erase 0 := by
    rw [← cyclotomicClass_zero_eq_primeSubfield_erase_zero p hω, ← he, mem_cyclotomicClass_iff]
    exact ⟨n / e, by rw [pow_zero, one_mul]⟩
  rw [Finset.mem_erase, Finset.mem_primeSubfieldFinset_iff] at hmem
  rcases hmem.2 with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    intro h0
    apply hmem.1
    rw [← hu, h0, map_zero]
  have hcast : ZMod.castHom dvd_rfl F u = algebraMap (ZMod p) F u :=
    congrFun (congrArg DFunLike.coe (algebraMap_zmod_eq_castHom p).symm) u
  have hpow : ω ^ n = (u • ω ^ (n % e)) := by
    conv_lhs => rw [← Nat.div_add_mod n e]
    rw [pow_add, pow_mul, ← hu, hcast, Algebra.smul_def]
  rw [hpow, LinearMap.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hu0]

/-- **Trace-kernel dichotomy for cyclotomic character sums (`main.tex:350-358`)**:
for `e = (Fintype.card F - 1) / (p - 1)`, the character sum of `fieldTraceAddChar p F (ω ^ k)`
over `cyclotomicClass ω e j` is `p - 1` when `Algebra.trace (ZMod p) F (ω ^ (k + j)) = 0`, and
`-1` otherwise. -/
theorem sum_fieldTraceAddChar_cyclotomicClass (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] {ω : F}
    (hω : IsPrimitiveElement ω) {e : ℕ} (he : e = (Fintype.card F - 1) / (p - 1))
    (k j : ℕ) :
    (fieldTraceAddChar p F (ω ^ k)).charSum (cyclotomicClass ω e j) =
      if Algebra.trace (ZMod p) F (ω ^ (k + j)) = 0 then (p : ℂ) - 1 else -1 := by
  classical
  rw [AddChar.charSum_def, cyclotomicClass_eq_image_mul_zero, Finset.sum_image]
  · have hshift :
        ∑ u ∈ cyclotomicClass ω e 0, fieldTraceAddChar p F (ω ^ k) (ω ^ j * u) =
          ∑ u ∈ (Finset.primeSubfieldFinset F p).erase 0,
            fieldTraceAddChar p F (ω ^ (k + j)) u := by
      rw [he, cyclotomicClass_zero_eq_primeSubfield_erase_zero p hω]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [fieldTraceAddChar_apply, fieldTraceAddChar_apply, ← mul_assoc, ← pow_add]
    rw [hshift]
    exact sum_fieldTraceAddChar_primeSubfield p (ω ^ (k + j))
  · intro x _ y _ hxy
    exact mul_left_cancel₀ (pow_ne_zero j hω.ne_zero) hxy

end CyclotomicCharacterSums

end Papers.arxiv_2311_00512

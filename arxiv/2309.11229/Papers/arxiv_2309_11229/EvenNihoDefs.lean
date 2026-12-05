module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2309_11229.WeilAndQuartic

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Even-Degree Niho-Type Trace Monomial: Definitions, Quadraticity, and Polar Equations

This module sets up the definitions, quadraticity results, and polar-kernel characterizations for
the even-degree Niho-type trace monomial $f(x) = \mathrm{tr}_n(x^{2^r + 3})$ over
$\mathbb{F}_{2^n}$ with $n = 2r$ ($r \ge 1$) from Section 3.2 (`main.tex:879-1047`) and
`Theorem \ref{theorem_2}` (`main.tex:383-393`) of `arXiv:2309.11229v1`.

## Main declarations

- `evenNihoFunc`, `evenNihoQuadPart`, `evenNihoCubeSubgroup`, `evenNihoCubes`: the trace monomial
  $\mathrm{tr}_n(x^{2^r + 3})$, the quadratic part $g_a$ of $D_a f$, and the index-$3$ subgroup
  $G$ of nonzero cubes in $\mathbb{F}_{2^r}^\times$.
- `natCard_evenNihoCubeSubgroup`, `natCard_evenNihoCubes`, `mem_evenNihoCubes_iff_primitive`:
  cardinality $(2^r - 1)/3$ and primitive-element description of $G$ when $r$ is even.
- `deriv_evenNihoFunc_eq_add_affine`, `deriv_evenNihoFunc_sub_evenNihoQuadPart_mem_rmCodeOver`,
  `isQuadraticFunction_evenNihoQuadPart`, `isQuadraticFunction_deriv_evenNihoFunc`:
  decomposition $D_a f(x) = g_a(x) + \mathrm{affine}(x)$ and quadraticity of $D_a f$.
- `polarMap_deriv_evenNihoFunc_eq_polarMap_quadPart`, `linearKernel_deriv_evenNihoFunc_eq_quadPart`,
  `mem_linearKernel_deriv_evenNihoFunc_iff`, `mem_linearKernel_deriv_evenNihoFunc_iff_E1`:
  polar-kernel identifications `\eqref{E2}` and `\eqref{E1}`.

## Source correspondence

- `main.tex:884-953` (Section 3.2, `Theorem \ref{dim_E_ga}` setup).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. Definitions and Basic Characteristic-2 Identities -/

section DefinitionsAndBasics

/-- The even-degree Niho-type trace monomial $f(x) = \mathrm{tr}_n(x^{2^r + 3})$. -/
noncomputable def evenNihoFunc (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ)
    (x : F) : ZMod 2 :=
  absTrace F (x ^ (2 ^ r + 3))

/-- Definitional unfolding of `evenNihoFunc`. -/
lemma evenNihoFunc_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    evenNihoFunc F r = fun x ↦ absTrace F (x ^ (2 ^ r + 3)) := by
  ext x; rw [evenNihoFunc]

/-- Pointwise evaluation of `evenNihoFunc`. -/
@[simp]
lemma evenNihoFunc_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) (x : F) :
    evenNihoFunc F r x = absTrace F (x ^ (2 ^ r + 3)) := by
  rw [evenNihoFunc]

/-- The quadratic part $g_a(x) = \mathrm{tr}_n(a^{2^r} x^3 + a^2 x^{2^r+1} + a x^{2^r+2})$
of the derivative $D_a f(x)$. -/
noncomputable def evenNihoQuadPart (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ)
    (a x : F) : ZMod 2 :=
  absTrace F (a ^ (2 ^ r) * x ^ 3 + a ^ 2 * x ^ (2 ^ r + 1) + a * x ^ (2 ^ r + 2))

/-- Definitional unfolding of `evenNihoQuadPart`. -/
lemma evenNihoQuadPart_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) (a : F) :
    evenNihoQuadPart F r a =
      fun x ↦ absTrace F (a ^ (2 ^ r) * x ^ 3 + a ^ 2 * x ^ (2 ^ r + 1) + a * x ^ (2 ^ r + 2)) :=
  by ext x; rw [evenNihoQuadPart]

/-- Pointwise evaluation of `evenNihoQuadPart`. -/
@[simp]
lemma evenNihoQuadPart_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) (a x : F) :
    evenNihoQuadPart F r a x =
      absTrace F (a ^ (2 ^ r) * x ^ 3 + a ^ 2 * x ^ (2 ^ r + 1) + a * x ^ (2 ^ r + 2)) := by
  rw [evenNihoQuadPart]

/-- Subgroup $G = \{u^3 \mid u \in \mathbb{F}_{2^r}^\times\} \le \mathbb{F}_{2^r}^\times$. -/
noncomputable def evenNihoCubeSubgroup (F : Type*) [Field F] [Algebra (ZMod 2) F]
    (r : ℕ) : Subgroup (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ :=
  (powMonoidHom 3).range

/-- Definitional unfolding of `evenNihoCubeSubgroup`. -/
lemma evenNihoCubeSubgroup_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    evenNihoCubeSubgroup F r =
      (powMonoidHom 3 : (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ →*
        (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ).range := by
  rw [evenNihoCubeSubgroup]

/-- Membership characterization for `evenNihoCubeSubgroup`. -/
@[simp]
lemma mem_evenNihoCubeSubgroup_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {r : ℕ}
    {a : (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ} :
    a ∈ evenNihoCubeSubgroup F r ↔
      ∃ u : (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ, u ^ 3 = a := by
  rw [evenNihoCubeSubgroup_def, MonoidHom.mem_range]
  simp

/-- Subset $G \subseteq F$ consisting of nonzero cubes in $\mathbb{F}_{2^r}^\times$. -/
def evenNihoCubes (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) : Set F :=
  {a : F | a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 ∧
    ∃ u : IntermediateField.frobeniusPow (ZMod 2) F r, (u : F) ^ 3 = a}

/-- Definitional unfolding of `evenNihoCubes`. -/
lemma evenNihoCubes_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    evenNihoCubes F r =
      {a : F | a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 ∧
        ∃ u : IntermediateField.frobeniusPow (ZMod 2) F r, (u : F) ^ 3 = a} := by
  rw [evenNihoCubes]

/-- Membership characterization for `evenNihoCubes`. -/
@[simp]
lemma mem_evenNihoCubes_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {r : ℕ} {a : F} :
    a ∈ evenNihoCubes F r ↔
      a ∈ IntermediateField.frobeniusPow (ZMod 2) F r ∧ a ≠ 0 ∧
        ∃ u : IntermediateField.frobeniusPow (ZMod 2) F r, (u : F) ^ 3 = a := by
  rw [evenNihoCubes]
  rfl

/-- An element `a : F` lies in `evenNihoCubes F r` iff it is the image of an element of
`evenNihoCubeSubgroup F r`. -/
lemma mem_evenNihoCubes_iff_mem_subgroup {F : Type*} [Field F] [Algebra (ZMod 2) F] {r : ℕ}
    {a : F} :
    a ∈ evenNihoCubes F r ↔
      ∃ u ∈ evenNihoCubeSubgroup F r,
        ((u : IntermediateField.frobeniusPow (ZMod 2) F r) : F) = a := by
  rw [mem_evenNihoCubes_iff]
  constructor
  · rintro ⟨_, ha0, u, rfl⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at ha0
    refine ⟨(Units.mk0 u hu0) ^ 3, mem_evenNihoCubeSubgroup_iff.mpr ⟨Units.mk0 u hu0, rfl⟩,
      by simp⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := mem_evenNihoCubeSubgroup_iff.mp hu
    have hmem : ((u : IntermediateField.frobeniusPow (ZMod 2) F r) : F) ∈
        IntermediateField.frobeniusPow (ZMod 2) F r :=
      (u : IntermediateField.frobeniusPow (ZMod 2) F r).2
    refine ⟨hmem, Subtype.coe_ne_coe.mpr (Units.ne_zero u), v.1, ?_⟩
    exact_mod_cast congrArg (fun z : (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ ↦
      (z : IntermediateField.frobeniusPow (ZMod 2) F r)) hv

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- Freshman's dream `(x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)` over a `ZMod 2`-field. -/
lemma evenNiho_add_pow_two_pow {F : Type*} [Field F] [Algebra (ZMod 2) F] (x y : F) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq, h2, zero_mul, zero_mul, add_zero]

private lemma add_pow_four_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] (u v : F) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using evenNiho_add_pow_two_pow u v 2

/-- Iterating Frobenius `x ↦ x ^ (2 ^ r)` twice gives the identity when `[F : F_2] = 2 * r`. -/
lemma evenNiho_pow_two_pow_mul_self {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (x : F) :
    (x ^ (2 ^ r)) ^ (2 ^ r) = x := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ (2 * r) := by
    rw [BooleanFunction.card_eq_two_pow_finrank F, hr]
  rw [← pow_mul, ← pow_add, ← two_mul, ← hcard, FiniteField.pow_card]

/-- Membership in `IntermediateField.frobeniusPow (ZMod 2) F r` iff `x ^ (2 ^ r) = x`. -/
lemma evenNiho_mem_frobeniusPow_two_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {r : ℕ}
    {x : F} : x ∈ IntermediateField.frobeniusPow (ZMod 2) F r ↔ x ^ (2 ^ r) = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]

private lemma sq_inj_charTwo {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    Function.Injective (fun x : F ↦ x ^ 2) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  intro x y hxy
  dsimp only at hxy
  have h0 : (x + y) ^ 2 = 0 := by
    rw [add_sq, h2, zero_mul, zero_mul, add_zero, hxy, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

private lemma sq_surj_finite_charTwo {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] :
    Function.Surjective (fun x : F ↦ x ^ 2) :=
  (Finite.injective_iff_bijective.mp sq_inj_charTwo).2

private lemma three_dvd_two_pow_sub_one_of_even {r : ℕ} (heven : Even r) :
    3 ∣ 2 ^ r - 1 := by
  rcases heven with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hge : 1 ≤ 2 ^ (m + m) := Nat.one_le_pow _ _ two_pos
    have hpow : 2 ^ (m + 1 + (m + 1)) - 1 = 4 * (2 ^ (m + m) - 1) + 3 := by
      rw [show m + 1 + (m + 1) = (m + m) + 2 by ring, pow_add]
      omega
    rw [hpow]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

/-- Primitive cube roots of unity in `Fr = IntermediateField.frobeniusPow (ZMod 2) F r` when
`Module.finrank (ZMod 2) F = 2 * r` and `Even r`. -/
lemma exists_cube_roots_of_even {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (heven : Even r) :
    ∃ ω : IntermediateField.frobeniusPow (ZMod 2) F r,
      ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧ ω ^ 3 = 1 ∧
        (∀ ζ : IntermediateField.frobeniusPow (ZMod 2) F r,
          ζ ^ 3 = 1 ↔ ζ = 1 ∨ ζ = ω ∨ ζ = ω ^ 2) := by
  let Fr := IntermediateField.frobeniusPow (ZMod 2) F r
  have _ : CharP Fr 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) Fr).injective 2
  have hfin_Fr : Module.finrank (ZMod 2) Fr = r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := F) (d := r)
      ⟨2, hr.trans (mul_comm 2 r)⟩
  have hdvd2 : 2 ∣ Module.finrank (ZMod 2) Fr := hfin_Fr ▸ even_iff_two_dvd.mp heven
  have hcard4 : Nat.card (IntermediateField.frobeniusPow (ZMod 2) Fr 2) = 4 := by
    have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := Fr) (d := 2) hdvd2
    rwa [Nat.card_zmod] at hc
  obtain ⟨ω₀, hω₀⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard4
  let ω : Fr := (ω₀ : Fr)
  have hω : ω ^ 2 + ω + 1 = 0 := by
    simpa [ω] using congrArg (Subtype.val : _ → Fr) hω₀
  have hω0 : ω ≠ 0 := by rintro h; rw [h] at hω; simp at hω
  have hω1 : ω ≠ 1 := by
    rintro h
    rw [h, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hω
    exact one_ne_zero hω
  have hω21 : ω ^ 2 ≠ 1 := by
    intro h
    rw [h, add_comm 1 ω, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hω
    exact hω0 hω
  have hω2ω : ω ^ 2 ≠ ω := by
    intro h
    rw [h, CharTwo.add_self_eq_zero, zero_add] at hω
    exact one_ne_zero hω
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  refine ⟨ω, hω, hω0, hω1, hω21, hω2ω, hω3, fun ζ ↦ ?_⟩
  constructor
  · intro hζ
    have hprod : (ζ + 1) * (ζ + ω) * (ζ + ω ^ 2) = 0 := by
      have h1 : (ζ + 1) * (ζ + ω) * (ζ + ω ^ 2) =
          ζ ^ 3 + ω ^ 3 + ζ ^ 2 * (ω ^ 2 + ω + 1) + ζ * (ω ^ 2 + ω + ω ^ 3) := by
        ring
      rw [h1, hζ, hω3, hω, CharTwo.add_self_eq_zero, mul_zero, mul_zero, add_zero, add_zero]
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2'
      · exact Or.inl (CharTwo.add_eq_zero.mp h1)
      · exact Or.inr (Or.inl (CharTwo.add_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (CharTwo.add_eq_zero.mp h3))
  · rintro (rfl | rfl | rfl)
    · exact one_pow 3
    · exact hω3
    · rw [← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow]

/-- Exact cardinality of `evenNihoCubeSubgroup F r` when `Even r` (`main.tex:1005`):
`Nat.card (evenNihoCubeSubgroup F r) = (2 ^ r - 1) / 3`. -/
theorem natCard_evenNihoCubeSubgroup {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (heven : Even r) :
    Nat.card (evenNihoCubeSubgroup F r) = (2 ^ r - 1) / 3 := by
  classical
  let Fr := IntermediateField.frobeniusPow (ZMod 2) F r
  let _ : Fintype Frˣ := Fintype.ofFinite Frˣ
  obtain ⟨ω, _, hω0, hω1, hω21, hω2ω, _, hroots⟩ := exists_cube_roots_of_even hr heven
  let φ : Frˣ →* Frˣ := powMonoidHom 3
  have hmul : Nat.card φ.ker * Nat.card φ.range = Nat.card Frˣ :=
    Subgroup.card_ker_mul_card_range φ
  have hcard_Fr : Nat.card Frˣ = 2 ^ r - 1 := by
    have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) (d := r)
      ⟨2, hr.trans (mul_comm 2 r)⟩
    rw [Nat.card_zmod] at hc
    rw [Nat.card_units, hc]
  let uω : Frˣ := Units.mk0 ω hω0
  have hker_set : (Finset.univ.filter fun u : Frˣ ↦ u ∈ φ.ker) = {1, uω, uω ^ 2} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker,
      Finset.mem_insert, Finset.mem_singleton, φ, powMonoidHom_apply]
    rw [Units.ext_iff, Units.ext_iff, Units.ext_iff, Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, uω]
    exact hroots (u : Fr)
  have hker_card : Nat.card φ.ker = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hker_set]
    have h1 : (1 : Frˣ) ∉ ({uω, uω ^ 2} : Finset Frˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Units.ext_iff,
        Units.val_one, Units.val_pow_eq_pow_val, Units.val_mk0, uω]
      exact ⟨hω1.symm, hω21.symm⟩
    have h2 : uω ∉ ({uω ^ 2} : Finset Frˣ) := by
      simp only [Finset.mem_singleton, Units.ext_iff, Units.val_pow_eq_pow_val,
        Units.val_mk0, uω]
      exact hω2ω.symm
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  rw [hker_card, hcard_Fr] at hmul
  rw [evenNihoCubeSubgroup_def]
  change Nat.card φ.range = (2 ^ r - 1) / 3
  rw [← hmul, Nat.mul_div_right _ (by decide)]

/-- Exact cardinality `Nat.card {a : F // a ∈ evenNihoCubes F r} = (2 ^ r - 1) / 3` when
`Even r`. -/
theorem natCard_evenNihoCubes {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (heven : Even r) :
    Nat.card {a : F // a ∈ evenNihoCubes F r} = (2 ^ r - 1) / 3 := by
  let e : evenNihoCubeSubgroup F r ≃ {a : F // a ∈ evenNihoCubes F r} :=
    { toFun := fun u ↦ ⟨((u.1 : IntermediateField.frobeniusPow (ZMod 2) F r) : F),
        mem_evenNihoCubes_iff_mem_subgroup.mpr ⟨u.1, u.2, rfl⟩⟩
      invFun := fun a ↦
        ⟨Classical.choose (mem_evenNihoCubes_iff_mem_subgroup.mp a.2),
          (Classical.choose_spec (mem_evenNihoCubes_iff_mem_subgroup.mp a.2)).1⟩
      left_inv := fun u ↦ by
        ext1
        apply Units.ext
        apply Subtype.ext
        exact (Classical.choose_spec (mem_evenNihoCubes_iff_mem_subgroup.mp
          (mem_evenNihoCubes_iff_mem_subgroup.mpr ⟨u.1, u.2, rfl⟩))).2
      right_inv := fun a ↦ Subtype.ext
        (Classical.choose_spec (mem_evenNihoCubes_iff_mem_subgroup.mp a.2)).2 }
  rw [← Nat.card_congr e]
  exact natCard_evenNihoCubeSubgroup hr heven

/-- Characterization of `G = evenNihoCubes F r` via any primitive element `g` of `Fr`
(`main.tex:900`): `G = {g ^ (3 * s) | 0 ≤ s ≤ (2 ^ r - 4) / 3}`. -/
theorem mem_evenNihoCubes_iff_primitive {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (heven : Even r)
    {g : (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ}
    (hg : Subgroup.zpowers g = ⊤) (a : F) :
    a ∈ evenNihoCubes F r ↔
      ∃ s : ℕ, s ≤ (2 ^ r - 4) / 3 ∧
        (((g ^ (3 * s) : (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ) :
          IntermediateField.frobeniusPow (ZMod 2) F r) : F) = a := by
  have hr1 : 1 ≤ r := by
    have hpos : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
    omega
  have hr2 : 2 ≤ r := by
    rcases heven with ⟨m, rfl⟩
    omega
  have hpow4 : 4 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hr2)
  have hdvd3 : 3 ∣ 2 ^ r - 1 := three_dvd_two_pow_sub_one_of_even heven
  have hcard_Fr :
      Nat.card (IntermediateField.frobeniusPow (ZMod 2) F r)ˣ = 2 ^ r - 1 := by
    have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) (d := r)
      ⟨2, hr.trans (mul_comm 2 r)⟩
    rw [Nat.card_zmod] at hc
    rw [Nat.card_units, hc]
  have hord : orderOf g = 2 ^ r - 1 := by
    rw [← hcard_Fr]
    refine orderOf_eq_card_of_forall_mem_zpowers fun u ↦ ?_
    rw [hg]
    exact Subgroup.mem_top u
  constructor
  · intro ha
    obtain ⟨u, hu, rfl⟩ := mem_evenNihoCubes_iff_mem_subgroup.mp ha
    obtain ⟨v, rfl⟩ := mem_evenNihoCubeSubgroup_iff.mp hu
    have hv : v ∈ Subgroup.zpowers g := by rw [hg]; exact Subgroup.mem_top v
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hv
    set m : ℕ := (2 ^ r - 1) / 3
    have hm3 : 3 * m = 2 ^ r - 1 := Nat.mul_div_cancel' hdvd3
    have hmpos : 0 < m := by omega
    have hord_int : (orderOf g : ℤ) = ((2 ^ r - 1 : ℕ) : ℤ) := by exact_mod_cast hord
    have hkm : g ^ ((k % ((2 ^ r - 1 : ℕ) : ℤ)).toNat) = v := by
      have hmod : g ^ (k % ((2 ^ r - 1 : ℕ) : ℤ)) = g ^ k := by
        rw [← hord_int]
        exact zpow_mod_orderOf g k
      have hnn : 0 ≤ k % ((2 ^ r - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
      rw [← hk, ← hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]
    set j : ℕ := (k % ((2 ^ r - 1 : ℕ) : ℤ)).toNat
    set s : ℕ := j % m
    have hs_lt : s < m := Nat.mod_lt j hmpos
    have hm_sub : (2 ^ r - 4) / 3 = m - 1 := by
      rw [show 2 ^ r - 4 = 3 * (m - 1) by omega, Nat.mul_div_right _ (by decide)]
    refine ⟨s, by omega, ?_⟩
    have hpow_ord : g ^ (2 ^ r - 1) = 1 := hord ▸ pow_orderOf_eq_one g
    have hpow_eq : g ^ (3 * s) = g ^ (3 * j) := by
      have hdiv := Nat.div_add_mod j m
      have hmul3 : 3 * j = 3 * s + (2 ^ r - 1) * (j / m) := by
        calc
          3 * j = 3 * (m * (j / m) + j % m) := by rw [hdiv]
          _ = 3 * s + (3 * m) * (j / m) := by ring
          _ = 3 * s + (2 ^ r - 1) * (j / m) := by rw [hm3]
      rw [hmul3, pow_add, show g ^ ((2 ^ r - 1) * (j / m)) = (g ^ (2 ^ r - 1)) ^ (j / m) from
        pow_mul g (2 ^ r - 1) (j / m), hpow_ord, one_pow, mul_one]
    rw [hpow_eq, mul_comm 3 j, pow_mul, hkm]
  · rintro ⟨s, _, rfl⟩
    rw [mem_evenNihoCubes_iff_mem_subgroup]
    exact ⟨g ^ (3 * s), mem_evenNihoCubeSubgroup_iff.mpr
      ⟨g ^ s, by rw [← pow_mul, mul_comm]⟩, rfl⟩

end DefinitionsAndBasics

/-! ### 2. Derivative Decomposition, Quadraticity, and Polar Kernel Equations -/

section DerivativeAndPolar

/-- Expansion `main.tex:886-889`: `D_a f(x) = g_a(x) + affine(x)` for
`f(x) = absTrace F (x ^ (2 ^ r + 3))`. -/
theorem deriv_evenNihoFunc_eq_add_affine {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (r : ℕ) (a x : F) :
    deriv a (evenNihoFunc F r) x =
      evenNihoQuadPart F r a x +
        absTrace F (a ^ 3 * x ^ (2 ^ r) + a ^ (2 ^ r + 1) * x ^ 2 +
          a ^ (2 ^ r + 2) * x + a ^ (2 ^ r + 3)) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [deriv_apply, evenNihoFunc_apply, evenNihoFunc_apply, evenNihoQuadPart_apply,
    ← absTrace_add, ← absTrace_add]
  congr 1
  have h1 : (x + a) ^ (2 ^ r + 3) =
      (x ^ (2 ^ r) + a ^ (2 ^ r)) * ((x ^ 2 + a ^ 2) * (x + a)) := by
    rw [pow_add, evenNiho_add_pow_two_pow, show (x + a) ^ 3 = (x + a) ^ 2 * (x + a) by ring,
      add_sq, h2, zero_mul, zero_mul, add_zero]
  rw [h1]
  have hq1 : x ^ (2 ^ r + 1) = x ^ (2 ^ r) * x := pow_succ x (2 ^ r)
  have hq2 : x ^ (2 ^ r + 2) = x ^ (2 ^ r) * x ^ 2 := by rw [pow_add]
  have hq3 : x ^ (2 ^ r + 3) = x ^ (2 ^ r) * x ^ 3 := by rw [pow_add]
  have ha1 : a ^ (2 ^ r + 1) = a ^ (2 ^ r) * a := pow_succ a (2 ^ r)
  have ha2 : a ^ (2 ^ r + 2) = a ^ (2 ^ r) * a ^ 2 := by rw [pow_add]
  have ha3 : a ^ (2 ^ r + 3) = a ^ (2 ^ r) * a ^ 3 := by rw [pow_add]
  rw [hq1, hq2, hq3, ha1, ha2, ha3]
  ring_nf
  simp only [h2, mul_zero, add_zero]

/-- `deriv a (evenNihoFunc F r) + evenNihoQuadPart F r a` is an affine Boolean function
(`∈ rmCodeOver F 1`). -/
theorem deriv_evenNihoFunc_sub_evenNihoQuadPart_mem_rmCodeOver {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (r : ℕ) (a : F) :
    deriv a (evenNihoFunc F r) + evenNihoQuadPart F r a ∈ rmCodeOver F 1 := by
  have heq : deriv a (evenNihoFunc F r) + evenNihoQuadPart F r a =
      (fun x ↦ absTrace F (a ^ 3 * x ^ (2 ^ r))) +
        (fun x ↦ absTrace F (a ^ (2 ^ r + 1) * x ^ 2)) +
        (fun x ↦ absTrace F (a ^ (2 ^ r + 2) * x)) +
        (fun _ ↦ absTrace F (a ^ (2 ^ r + 3))) := by
    ext x
    simp only [Pi.add_apply]
    rw [deriv_evenNihoFunc_eq_add_affine]
    have hadd : evenNihoQuadPart F r a x +
        absTrace F (a ^ 3 * x ^ (2 ^ r) + a ^ (2 ^ r + 1) * x ^ 2 +
          a ^ (2 ^ r + 2) * x + a ^ (2 ^ r + 3)) +
        evenNihoQuadPart F r a x =
        absTrace F (a ^ 3 * x ^ (2 ^ r) + a ^ (2 ^ r + 1) * x ^ 2 +
          a ^ (2 ^ r + 2) * x + a ^ (2 ^ r + 3)) := by
      rw [add_assoc, add_comm _ (evenNihoQuadPart F r a x), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    rw [hadd, absTrace_add, absTrace_add, absTrace_add]
  rw [heq]
  have h1 : (fun x : F ↦ absTrace F (a ^ 3 * x ^ (2 ^ r))) ∈ rmCodeOver F 1 := by
    simpa [binaryWeight_two_pow] using absTrace_mul_pow_mem_rmCodeOver (a ^ 3) (2 ^ r)
  have hbw2 : binaryWeight 2 = 1 := by simpa using binaryWeight_two_pow 1
  have h2 : (fun x : F ↦ absTrace F (a ^ (2 ^ r + 1) * x ^ 2)) ∈ rmCodeOver F 1 := by
    simpa [hbw2] using absTrace_mul_pow_mem_rmCodeOver (a ^ (2 ^ r + 1)) 2
  have h3 : (fun x : F ↦ absTrace F (a ^ (2 ^ r + 2) * x)) ∈ rmCodeOver F 1 :=
    absTrace_mul_mem_rmCodeOver_one (a ^ (2 ^ r + 2))
  have h4 : (fun _ : F ↦ absTrace F (a ^ (2 ^ r + 3))) ∈ rmCodeOver F 1 :=
    const_mem_rmCodeOver F (by omega) _
  exact (rmCodeOver F 1).add_mem
    ((rmCodeOver F 1).add_mem ((rmCodeOver F 1).add_mem h1 h2) h3) h4

private lemma binaryWeight_two_pow_add_one_le (r : ℕ) : binaryWeight (2 ^ r + 1) ≤ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hbw2 : binaryWeight 2 = 1 := by simpa using binaryWeight_two_pow 1
    rw [pow_zero, show (1 + 1 : ℕ) = 2 by rfl, hbw2]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [pow_succ', binaryWeight_two_mul_add_one, binaryWeight_two_pow]

private lemma binaryWeight_two_pow_add_two_le (r : ℕ) : binaryWeight (2 ^ r + 2) ≤ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hbw1 : binaryWeight 1 = 1 := by simpa using binaryWeight_two_pow 0
    have hbw3 : binaryWeight 3 = 2 := by
      rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, binaryWeight_two_mul_add_one, hbw1]
    rw [pow_zero, show (1 + 2 : ℕ) = 3 by rfl, hbw3]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [pow_succ', show 2 * 2 ^ k + 2 = 2 * (2 ^ k + 1) by ring, binaryWeight_two_mul]
    exact binaryWeight_two_pow_add_one_le k

/-- `evenNihoQuadPart F r a` is a quadratic Boolean function for every `r : ℕ` and `a : F`. -/
theorem isQuadraticFunction_evenNihoQuadPart (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (r : ℕ) (a : F) :
    IsQuadraticFunction F (evenNihoQuadPart F r a) := by
  rw [isQuadraticFunction_iff]
  have heq : evenNihoQuadPart F r a =
      (fun x ↦ absTrace F (a ^ (2 ^ r) * x ^ 3)) +
        (fun x ↦ absTrace F (a ^ 2 * x ^ (2 ^ r + 1))) +
        (fun x ↦ absTrace F (a * x ^ (2 ^ r + 2))) := by
    ext x
    simp only [evenNihoQuadPart_apply, Pi.add_apply, absTrace_add]
  rw [heq]
  have hbw1 : binaryWeight 1 = 1 := by simpa using binaryWeight_two_pow 0
  have hbw3 : (binaryWeight 3 : ℤ) ≤ 2 := by
    have : binaryWeight 3 = 2 := by
      rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, binaryWeight_two_mul_add_one, hbw1]
    omega
  have h1 : (fun x : F ↦ absTrace F (a ^ (2 ^ r) * x ^ 3)) ∈ rmCodeOver F 2 :=
    rmCodeOver_mono F hbw3 (absTrace_mul_pow_mem_rmCodeOver (a ^ (2 ^ r)) 3)
  have h2 : (fun x : F ↦ absTrace F (a ^ 2 * x ^ (2 ^ r + 1))) ∈ rmCodeOver F 2 :=
    rmCodeOver_mono F (by exact_mod_cast binaryWeight_two_pow_add_one_le r)
      (absTrace_mul_pow_mem_rmCodeOver (a ^ 2) (2 ^ r + 1))
  have h3 : (fun x : F ↦ absTrace F (a * x ^ (2 ^ r + 2))) ∈ rmCodeOver F 2 :=
    rmCodeOver_mono F (by exact_mod_cast binaryWeight_two_pow_add_two_le r)
      (absTrace_mul_pow_mem_rmCodeOver a (2 ^ r + 2))
  exact (rmCodeOver F 2).add_mem ((rmCodeOver F 2).add_mem h1 h2) h3

/-- `deriv a (evenNihoFunc F r)` is a quadratic Boolean function for every `r : ℕ` and `a : F`. -/
theorem isQuadraticFunction_deriv_evenNihoFunc (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (r : ℕ) (a : F) :
    IsQuadraticFunction F (deriv a (evenNihoFunc F r)) := by
  rw [isQuadraticFunction_iff]
  have hdiff := rmCodeOver_mono F (by omega : (1 : ℤ) ≤ 2)
    (deriv_evenNihoFunc_sub_evenNihoQuadPart_mem_rmCodeOver r a)
  have hq := (isQuadraticFunction_iff F).mp (isQuadraticFunction_evenNihoQuadPart F r a)
  have heq : deriv a (evenNihoFunc F r) =
      (deriv a (evenNihoFunc F r) + evenNihoQuadPart F r a) + evenNihoQuadPart F r a := by
    ext x
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [heq]
  exact (rmCodeOver F 2).add_mem hdiff hq

/-- `polarMap (deriv a f) = polarMap g_a`. -/
theorem polarMap_deriv_evenNihoFunc_eq_polarMap_quadPart {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (r : ℕ) (a x y : F) :
    polarMap (deriv a (evenNihoFunc F r)) x y = polarMap (evenNihoQuadPart F r a) x y := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h4 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, h2, mul_zero]
  let L : F → ZMod 2 := fun z ↦
    absTrace F (a ^ 3 * z ^ (2 ^ r) + a ^ (2 ^ r + 1) * z ^ 2 +
      a ^ (2 ^ r + 2) * z + a ^ (2 ^ r + 3))
  have hder : ∀ z : F, deriv a (evenNihoFunc F r) z = evenNihoQuadPart F r a z + L z :=
    fun z ↦ deriv_evenNihoFunc_eq_add_affine r a z
  have hL : L 0 + L x + L y + L (x + y) = 0 := by
    simp only [L, ← absTrace_add]
    have h0r : (0 : F) ^ (2 ^ r) = 0 := zero_pow (pow_ne_zero r two_ne_zero)
    have hsq : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [add_sq, h2, zero_mul, zero_mul, add_zero]
    have hr : (x + y) ^ (2 ^ r) = x ^ (2 ^ r) + y ^ (2 ^ r) := evenNiho_add_pow_two_pow x y r
    have hzero :
        (a ^ 3 * (0 : F) ^ (2 ^ r) + a ^ (2 ^ r + 1) * (0 : F) ^ 2 +
            a ^ (2 ^ r + 2) * 0 + a ^ (2 ^ r + 3)) +
          (a ^ 3 * x ^ (2 ^ r) + a ^ (2 ^ r + 1) * x ^ 2 +
            a ^ (2 ^ r + 2) * x + a ^ (2 ^ r + 3)) +
          (a ^ 3 * y ^ (2 ^ r) + a ^ (2 ^ r + 1) * y ^ 2 +
            a ^ (2 ^ r + 2) * y + a ^ (2 ^ r + 3)) +
          (a ^ 3 * (x + y) ^ (2 ^ r) + a ^ (2 ^ r + 1) * (x + y) ^ 2 +
            a ^ (2 ^ r + 2) * (x + y) + a ^ (2 ^ r + 3)) = 0 := by
      rw [h0r, hsq, hr]
      ring_nf
      simp only [h2, h4, mul_zero, add_zero]
    rw [hzero, absTrace_zero]
  simp only [polarMap_apply, hder]
  have hrearr :
      (evenNihoQuadPart F r a 0 + L 0) + (evenNihoQuadPart F r a x + L x) +
          (evenNihoQuadPart F r a y + L y) + (evenNihoQuadPart F r a (x + y) + L (x + y)) =
        (evenNihoQuadPart F r a 0 + evenNihoQuadPart F r a x +
            evenNihoQuadPart F r a y + evenNihoQuadPart F r a (x + y)) +
          (L 0 + L x + L y + L (x + y)) := by
    ring
  rw [hrearr, hL, add_zero]

/-- $\mathcal{E}_{D_a f} = \mathcal{E}_{g_a}$ (`main.tex:915-916`). -/
theorem linearKernel_deriv_evenNihoFunc_eq_quadPart {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (r : ℕ) (a : F) :
    linearKernel F (deriv a (evenNihoFunc F r)) = linearKernel F (evenNihoQuadPart F r a) := by
  ext x
  simp only [mem_linearKernel_iff_polarMap_eq_zero]
  refine forall_congr' fun y ↦ ?_
  rw [polarMap_comm (deriv a (evenNihoFunc F r)), polarMap_comm (evenNihoQuadPart F r a),
    polarMap_deriv_evenNihoFunc_eq_polarMap_quadPart]

private lemma polarMap_evenNihoQuadPart_eq_absTrace_sq {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (a x y : F) :
    polarMap (evenNihoQuadPart F r a) x y =
      absTrace F
        ((a ^ (2 ^ (r + 1)) * (x ^ 4 + x ^ (2 ^ (r + 2))) +
          x ^ (2 ^ (r + 1)) * (a ^ 4 + a ^ (2 ^ (r + 2))) +
          a ^ (2 ^ r) * x + a * x ^ (2 ^ r)) * y ^ 2) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h0 : evenNihoQuadPart F r a 0 = 0 := by simp [evenNihoQuadPart_apply]
  rw [polarMap_apply, h0, zero_add, evenNihoQuadPart_apply, evenNihoQuadPart_apply,
    evenNihoQuadPart_apply, ← absTrace_add, ← absTrace_add]
  have hstep1 :
      (a ^ (2 ^ r) * x ^ 3 + a ^ 2 * x ^ (2 ^ r + 1) + a * x ^ (2 ^ r + 2)) +
        (a ^ (2 ^ r) * y ^ 3 + a ^ 2 * y ^ (2 ^ r + 1) + a * y ^ (2 ^ r + 2)) +
        (a ^ (2 ^ r) * (x + y) ^ 3 + a ^ 2 * (x + y) ^ (2 ^ r + 1) +
          a * (x + y) ^ (2 ^ r + 2)) =
      (a ^ (2 ^ r) * x ^ 2 + a ^ 2 * x ^ (2 ^ r)) * y +
        (a ^ (2 ^ r) * x + a * x ^ (2 ^ r)) * y ^ 2 +
        (a * x ^ 2 + a ^ 2 * x) * y ^ (2 ^ r) := by
    have hx1 : x ^ (2 ^ r + 1) = x ^ (2 ^ r) * x := pow_succ x (2 ^ r)
    have hy1 : y ^ (2 ^ r + 1) = y ^ (2 ^ r) * y := pow_succ y (2 ^ r)
    have hxy1 : (x + y) ^ (2 ^ r + 1) = (x ^ (2 ^ r) + y ^ (2 ^ r)) * (x + y) := by
      rw [pow_succ, evenNiho_add_pow_two_pow]
    have hx2 : x ^ (2 ^ r + 2) = x ^ (2 ^ r) * x ^ 2 := by rw [pow_add]
    have hy2 : y ^ (2 ^ r + 2) = y ^ (2 ^ r) * y ^ 2 := by rw [pow_add]
    have hxy2 : (x + y) ^ (2 ^ r + 2) = (x ^ (2 ^ r) + y ^ (2 ^ r)) * (x ^ 2 + y ^ 2) := by
      rw [pow_add, evenNiho_add_pow_two_pow, show (x + y) ^ 2 = x ^ 2 + y ^ 2 by
        rw [add_sq, h2, zero_mul, zero_mul, add_zero]]
    have h3 : (3 : F) = 1 := by rw [show (3 : F) = 2 + 1 by norm_num, h2, zero_add]
    have hxy3 : (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
      ring_nf; simp only [h3, mul_one]
    rw [hx1, hy1, hxy1, hx2, hy2, hxy2, hxy3]
    ring_nf
    simp only [h2, mul_zero, add_zero, zero_add]
  rw [hstep1, absTrace_add, absTrace_add]
  have ht1 : absTrace F ((a ^ (2 ^ r) * x ^ 2 + a ^ 2 * x ^ (2 ^ r)) * y) =
      absTrace F ((a ^ (2 ^ (r + 1)) * x ^ 4 + a ^ 4 * x ^ (2 ^ (r + 1))) * y ^ 2) := by
    rw [← absTrace_sq]
    congr 1
    rw [mul_pow, add_sq, h2, zero_mul, zero_mul, add_zero, mul_pow, mul_pow, ← pow_mul,
      ← pow_mul, ← pow_succ, ← pow_mul, ← pow_mul, ← pow_succ]
  have ht3 : absTrace F ((a * x ^ 2 + a ^ 2 * x) * y ^ (2 ^ r)) =
      absTrace F ((a ^ (2 ^ (r + 1)) * x ^ (2 ^ (r + 2)) +
        a ^ (2 ^ (r + 2)) * x ^ (2 ^ (r + 1))) * y ^ 2) := by
    rw [← absTrace_pow_two_pow (r + 1)]
    congr 1
    have hxr : (x ^ 2) ^ 2 ^ (r + 1) = x ^ 2 ^ (r + 2) := by
      rw [← pow_mul, mul_comm 2, ← pow_succ]
    have har : (a ^ 2) ^ 2 ^ (r + 1) = a ^ 2 ^ (r + 2) := by
      rw [← pow_mul, mul_comm 2, ← pow_succ]
    have hyr : (y ^ 2 ^ r) ^ 2 ^ (r + 1) = y ^ 2 := by
      rw [show (2 : ℕ) ^ (r + 1) = 2 ^ r * 2 by rw [pow_succ], ← pow_mul y (2 ^ r),
        ← mul_assoc (2 ^ r), pow_mul y (2 ^ r * 2 ^ r) 2, pow_mul y (2 ^ r) (2 ^ r),
        evenNiho_pow_two_pow_mul_self hr y]
    rw [mul_pow, evenNiho_add_pow_two_pow, mul_pow, mul_pow, hxr, har, hyr]
  rw [ht1, ht3, ← absTrace_add, ← absTrace_add]
  congr 1
  ring

/-- Equation `\eqref{E2}` (`main.tex:951`): `x ∈ linearKernel F (deriv a (evenNihoFunc F r))` iff
`E2(a, x) = 0`. -/
theorem mem_linearKernel_deriv_evenNihoFunc_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (a x : F) :
    x ∈ linearKernel F (deriv a (evenNihoFunc F r)) ↔
      a ^ (2 ^ (r + 1)) * (x ^ 4 + x ^ (2 ^ (r + 2))) +
        x ^ (2 ^ (r + 1)) * (a ^ 4 + a ^ (2 ^ (r + 2))) +
        a ^ (2 ^ r) * x + a * x ^ (2 ^ r) = 0 := by
  rw [linearKernel_deriv_evenNihoFunc_eq_quadPart, mem_linearKernel_iff_polarMap_eq_zero]
  have hpol : ∀ y : F, polarMap (evenNihoQuadPart F r a) y x =
      polarMap (evenNihoQuadPart F r a) x y := fun y ↦ polarMap_comm _ y x
  simp_rw [hpol, polarMap_evenNihoQuadPart_eq_absTrace_sq hr]
  constructor
  · intro h
    refine eq_zero_of_forall_absTrace_mul_eq_zero fun z ↦ ?_
    obtain ⟨y, rfl⟩ := sq_surj_finite_charTwo z
    exact h y
  · intro h0 y
    rw [h0, zero_mul, absTrace_zero]

/-- Equation `\eqref{E1}` (`main.tex:950`): equivalent factored form in terms of
`b = a ^ (2 ^ r)` and `y = x ^ (2 ^ r)`. -/
theorem mem_linearKernel_deriv_evenNihoFunc_iff_E1 {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (a x : F) :
    x ∈ linearKernel F (deriv a (evenNihoFunc F r)) ↔
      (a ^ (2 ^ r)) ^ 2 * (x + x ^ (2 ^ r)) ^ 4 +
        (x ^ (2 ^ r)) ^ 2 * (a ^ 4 + (a ^ (2 ^ r)) ^ 4) +
        a ^ (2 ^ r) * x + a * x ^ (2 ^ r) = 0 := by
  rw [mem_linearKernel_deriv_evenNihoFunc_iff hr]
  have ha1 : a ^ (2 ^ (r + 1)) = (a ^ (2 ^ r)) ^ 2 := by rw [pow_succ, pow_mul]
  have hx1 : x ^ (2 ^ (r + 1)) = (x ^ (2 ^ r)) ^ 2 := by rw [pow_succ, pow_mul]
  have ha2 : a ^ (2 ^ (r + 2)) = (a ^ (2 ^ r)) ^ 4 := by
    rw [show r + 2 = r + 1 + 1 by rfl, pow_succ, pow_mul, ha1, ← pow_mul]
  have hx2 : x ^ (2 ^ (r + 2)) = (x ^ (2 ^ r)) ^ 4 := by
    rw [show r + 2 = r + 1 + 1 by rfl, pow_succ, pow_mul, hx1, ← pow_mul]
  rw [ha1, hx1, ha2, hx2, add_pow_four_eq x (x ^ (2 ^ r))]

/-- Fiber cardinality `Nat.card {x : F // x ^ (2 ^ r) + x = c} = 2 ^ r` for `c ∈ Fr` when
`Module.finrank (ZMod 2) F = 2 * r`. -/
lemma natCard_pow_two_pow_add_self {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r)
    {c : F} (hc : c ∈ IntermediateField.frobeniusPow (ZMod 2) F r) :
    Nat.card {x : F // x ^ (2 ^ r) + x = c} = 2 ^ r := by
  let _ : Fintype F := Fintype.ofFinite F
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have _ : ExpChar F 2 := .prime Nat.prime_two
  have hcard : Nat.card F = (2 ^ r) ^ 2 := by
    rw [Nat.card_eq_fintype_card, BooleanFunction.card_eq_two_pow_finrank F, hr, two_mul,
      pow_add, ← sq]
  have hc' : c ^ (2 ^ r) = c := evenNiho_mem_frobeniusPow_two_iff.mp hc
  exact TauCeti.FiniteField.natCard_pow_add_self_eq hcard hc'

/-- For every `x : F`, `x ^ (2 ^ r) + x` lies in `IntermediateField.frobeniusPow (ZMod 2) F r`
when `Module.finrank (ZMod 2) F = 2 * r`. -/
lemma pow_two_pow_add_self_mem {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {r : ℕ} (hr : Module.finrank (ZMod 2) F = 2 * r) (x : F) :
    x ^ (2 ^ r) + x ∈ IntermediateField.frobeniusPow (ZMod 2) F r := by
  rw [evenNiho_mem_frobeniusPow_two_iff, evenNiho_add_pow_two_pow,
    evenNiho_pow_two_pow_mul_self hr x, add_comm]

end DerivativeAndPolar

end Papers.arxiv_2309_11229

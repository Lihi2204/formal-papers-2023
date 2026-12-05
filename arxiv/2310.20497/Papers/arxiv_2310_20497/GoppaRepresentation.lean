module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco Mora, "On the matrix code of
   quadratic relationships for a Goppa code", arXiv:2310.20497 (v1),
   https://arxiv.org/abs/2310.20497. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20497.CanonicalBasis
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Section 3 Goppa Code Representations and Möbius Classification

This module formalizes Section 3 of `arXiv:2310.20497v1`: $r$-Goppa code representations
$(\mathbf{x}', \mathbf{y}')$ (`IsGoppaRepresentation`), Lagrange interpolation and binary
Patterson-squaring constructions of Goppa polynomials, the exact affine characterization of Möbius
transformations preserving $r$-Goppa code representations (`mobiusPair_isGoppaRepresentation_iff`),
the full-support vs non-full-support dichotomy, projective normalization to $(c, \lambda) = (1, 1)$,
the exact affine-orbit characterization and rational success probability
$(|E| - 1)|E| / ((|E| - 1)|E|^2) = |E|^{-1} = q^{-m}$, and concrete joint non-vacuity witnesses
over $\mathbb{F}_8$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20497.IsGoppaRepresentation`,
  `Papers.arxiv_2310_20497.isGoppaRepresentation_goppaCode`,
  `Papers.arxiv_2310_20497.exists_goppaCode_eq_of_isGoppaRepresentation`: $r$-Goppa code
  representations and equivalence with degree-$r$ Goppa presentations.
* `Papers.arxiv_2310_20497.exists_lagrange_goppaPoly_degree_lt`,
  `Papers.arxiv_2310_20497.isGoppaRepresentation_iff_degree_interpolate_eq`,
  `Papers.arxiv_2310_20497.binary_squarefree_isGoppaRepresentation_two_mul`: Lagrange
  interpolation polynomial of degree $\le n - 1$, interpolation-degree criterion, and degree-$2r$
  representation of binary square-free Goppa codes.
* `Papers.arxiv_2310_20497.IsAffineMobius`,
  `Papers.arxiv_2310_20497.isGoppaRepresentation_affine_mobius_iff`,
  `Papers.arxiv_2310_20497.mobiusPair_isGoppaRepresentation_iff`,
  `Papers.arxiv_2310_20497.mobiusPair_isGoppaRepresentation_iff_of_pos_dim`: affine Möbius maps
  and exact characterization that an admissible Möbius image of a Goppa pair is an $r$-Goppa code
  representation if and only if $c = 0$.
* `Papers.arxiv_2310_20497.fullSupport_admissible_iff_affine`,
  `Papers.arxiv_2310_20497.fullSupport_mobiusPair_isGoppaRepresentation`,
  `Papers.arxiv_2310_20497.mobiusSupport_div_c`,
  `Papers.arxiv_2310_20497.ValidNormalizedMobiusTriple`,
  `Papers.arxiv_2310_20497.AffineGroupPair`,
  `Papers.arxiv_2310_20497.isGoppaRepresentation_normalizedMobius_iff_mem_affineOrbit`,
  `Papers.arxiv_2310_20497.card_validNormalizedMobiusTriple`,
  `Papers.arxiv_2310_20497.card_affineOrbit_normalizedMobius`: full-support automatic affinity,
  projective normalization $(c, \lambda) = (1, 1)$, exact affine-orbit characterization, and
  uniform success probability $q^{-m}$.
* `Papers.arxiv_2310_20497.gf8_goppaRepresentation_witness`: concrete joint non-vacuity witness
  on full-support $[8, 2]_2$ and punctured $[7, \ge 1]_2$ binary Goppa codes over $\mathbb{F}_8$.

## Source correspondence

* `main.tex` (`arXiv:2310.20497v1`, Section 3, L533–600):
  Definition 3.1 (L536–538), Remark 3.2 (L539–541), `\label{eq: supp_mult_prime}` (L548–553),
  `\label{prop: f_affine}` (Proposition 3.3, L554–587), and full-support vs non-full-support
  candidate map analysis (L589–599).

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2310_20497

open TauCeti InformationTheory

/-! ### Goppa code representations, Lagrange interpolation, and binary squaring -/

section GoppaRepresentationDefs

/-- A support-multiplier pair `(x', y')` is an **$r$-Goppa code representation** of `C ≤ ι → F`
over `E / F` if `x'` is injective, `alternantCode F r x' y' = C`, and `y' = goppaUnit x' Γ' hΓ'`
for some `Γ' : E[X]` of exact degree `r` nonvanishing on every `x' i`. -/
def IsGoppaRepresentation (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] (r : ℕ) (C : LinearCode F ι) (x' : ι → E) (y' : ι → Eˣ) : Prop :=
  Function.Injective x' ∧ alternantCode F r x' y' = C ∧
    ∃ Γ' : E[X], Γ'.degree = (r : WithBot ℕ) ∧
      ∃ hΓ' : ∀ i, Γ'.eval (x' i) ≠ 0, y' = goppaUnit x' Γ' hΓ'

/-- Unfolding characterization of `IsGoppaRepresentation`. -/
@[simp, grind =]
theorem isGoppaRepresentation_iff (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {r : ℕ} {C : LinearCode F ι} {x' : ι → E} {y' : ι → Eˣ} :
    IsGoppaRepresentation F r C x' y' ↔
      Function.Injective x' ∧ alternantCode F r x' y' = C ∧
        ∃ Γ' : E[X], Γ'.degree = (r : WithBot ℕ) ∧
          ∃ hΓ' : ∀ i, Γ'.eval (x' i) ≠ 0, y' = goppaUnit x' Γ' hΓ' :=
  Iff.rfl

/-- The defining pair `(x, goppaUnit x Γ hΓ)` of `goppaCode F x Γ hΓ` with `x` injective and
`Γ.degree = r` is an `r`-Goppa code representation. -/
theorem isGoppaRepresentation_goppaCode (F : Type*) [Field F] {E ι : Type*} [Field E]
    [Algebra F E] [Fintype ι] {r : ℕ} {x : ι → E} (hx : Function.Injective x) {Γ : E[X]}
    (hdeg : Γ.degree = (r : WithBot ℕ)) (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    IsGoppaRepresentation F r (goppaCode F x Γ hΓ) x (goppaUnit x Γ hΓ) :=
  ⟨hx, by rw [goppaCode_def, Polynomial.natDegree_eq_of_degree_eq_some hdeg], Γ, hdeg, hΓ, rfl⟩

/-- Every `r`-Goppa code representation `(x', y')` of `C` presents `C` as `goppaCode F x' Γ' hΓ'`
for some `Γ' : E[X]` of exact degree `r` with `y' = goppaUnit x' Γ' hΓ'`. -/
theorem exists_goppaCode_eq_of_isGoppaRepresentation {F : Type*} [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] {r : ℕ} {C : LinearCode F ι} {x' : ι → E}
    {y' : ι → Eˣ} (hrep : IsGoppaRepresentation F r C x' y') :
    ∃ Γ' : E[X], Γ'.degree = (r : WithBot ℕ) ∧
      ∃ hΓ' : ∀ i, Γ'.eval (x' i) ≠ 0,
        C = goppaCode F x' Γ' hΓ' ∧ y' = goppaUnit x' Γ' hΓ' := by
  rcases hrep with ⟨_, hC, Γ', hdeg, hΓ', hy'⟩
  refine ⟨Γ', hdeg, hΓ', ?_, hy'⟩
  rw [← hC, hy', goppaCode_def, Polynomial.natDegree_eq_of_degree_eq_some hdeg]

/-- Lagrange interpolation on `(x' i, (y' i)⁻¹)` furnishes, for every injective `x' : ι → E` and
`y' : ι → Eˣ`, a polynomial `Γ' : E[X]` of degree `< Fintype.card ι` (and `≤ Fintype.card ι - 1`)
such that `y' = goppaUnit x' Γ' hΓ'`. -/
theorem exists_lagrange_goppaPoly_degree_lt {E ι : Type*} [Field E] [Fintype ι]
    {x' : ι → E} (hx' : Function.Injective x') (y' : ι → Eˣ) :
    ∃ Γ' : E[X], Γ'.degree < (Fintype.card ι : WithBot ℕ) ∧
      Γ'.degree ≤ ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) ∧
      ∃ hΓ' : ∀ i, Γ'.eval (x' i) ≠ 0, y' = goppaUnit x' Γ' hΓ' := by
  classical
  let Γ' : E[X] := Lagrange.interpolate Finset.univ x' (fun i ↦ (y' i : E)⁻¹)
  have heval : ∀ i, Γ'.eval (x' i) = (y' i : E)⁻¹ := fun i ↦
    Lagrange.eval_interpolate_at_node _ hx'.injOn (Finset.mem_univ i)
  have hΓ' : ∀ i, Γ'.eval (x' i) ≠ 0 := fun i ↦ heval i ▸ inv_ne_zero (y' i).ne_zero
  refine ⟨Γ', ?_, ?_, hΓ', ?_⟩
  · exact (Lagrange.degree_interpolate_lt _ hx'.injOn).trans_eq (by simp)
  · exact (Lagrange.degree_interpolate_le _ hx'.injOn).trans_eq (by simp)
  · ext i; simp [coe_goppaUnit, heval i]

/-- When `r < Fintype.card ι`, `(x', y')` is an `r`-Goppa code representation of `C` if and only if
`x'` is injective, `alternantCode F r x' y' = C`, and the Lagrange interpolant through
`(x' i, (y' i)⁻¹)` has exact degree `r`. -/
theorem isGoppaRepresentation_iff_degree_interpolate_eq (F : Type*) [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : r < Fintype.card ι)
    {C : LinearCode F ι} {x' : ι → E} {y' : ι → Eˣ} :
    IsGoppaRepresentation F r C x' y' ↔
      Function.Injective x' ∧ alternantCode F r x' y' = C ∧
        (Lagrange.interpolate Finset.univ x' (fun i ↦ (y' i : E)⁻¹)).degree = (r : WithBot ℕ) := by
  constructor
  · rintro ⟨hx', hC, Γ', hdeg, _, hy'⟩
    have hlt : Γ'.degree < ((Finset.univ : Finset ι).card : WithBot ℕ) := by
      rw [hdeg, Finset.card_univ]; exact Nat.cast_lt.2 hr
    have heq : Γ' = Lagrange.interpolate Finset.univ x' (fun i ↦ (y' i : E)⁻¹) :=
      Lagrange.eq_interpolate_of_eval_eq _ hx'.injOn hlt fun i _ ↦ by
        have hi : (y' i : E) = (Γ'.eval (x' i))⁻¹ := by simp [hy', coe_goppaUnit]
        rw [hi, inv_inv]
    exact ⟨hx', hC, heq ▸ hdeg⟩
  · rintro ⟨hx', hC, hdeg⟩
    let Γ' : E[X] := Lagrange.interpolate Finset.univ x' (fun i ↦ (y' i : E)⁻¹)
    have heval : ∀ i, Γ'.eval (x' i) = (y' i : E)⁻¹ := fun i ↦
      Lagrange.eval_interpolate_at_node _ hx'.injOn (Finset.mem_univ i)
    refine ⟨hx', hC, Γ', hdeg, fun i ↦ heval i ▸ inv_ne_zero (y' i).ne_zero, ?_⟩
    ext i; simp [coe_goppaUnit, heval i]

/-- Over a binary base field (`Fintype.card F = 2`), squaring the multiplier of a square-free
degree-`r` Goppa code yields a `(2 * r)`-Goppa code representation witnessed by `Γ ^ 2`. -/
theorem binary_squarefree_isGoppaRepresentation_two_mul (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {r : ℕ} {x : ι → E} (hx : Function.Injective x) {Γ : E[X]} (hsq : Squarefree Γ)
    (hdeg : Γ.degree = (r : WithBot ℕ)) (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    IsGoppaRepresentation F (2 * r) (goppaCode F x Γ hΓ) x
      (fun i ↦ goppaUnit x Γ hΓ i ^ 2) := by
  have hnat : Γ.natDegree = r := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have halt : alternantCode F (2 * r) x (fun i ↦ goppaUnit x Γ hΓ i ^ 2) = goppaCode F x Γ hΓ :=
    hnat ▸ (binary_goppa_sq_eq_alternant F hF x hsq hΓ).2.symm
  have hdeg2 : (Γ ^ 2).degree = ((2 * r : ℕ) : WithBot ℕ) := by
    rw [sq, Polynomial.degree_mul, hdeg, ← Nat.cast_add, ← two_mul]
  refine ⟨hx, halt, Γ ^ 2, hdeg2, fun i ↦ by simpa using pow_ne_zero 2 (hΓ i), ?_⟩
  ext i; simp [coe_goppaUnit, inv_pow]

end GoppaRepresentationDefs

/-! ### Affine Möbius transformations and exact characterization of Goppa representations -/

section AffineCharacterization

/-- Denominator predicate `c = 0 ∧ d ≠ 0` characterizing affine Möbius transformations
`(a z + b) / (c z + d)`. -/
def IsAffineMobius {E : Type*} [Zero E] (c d : E) : Prop :=
  c = 0 ∧ d ≠ 0

/-- Unfolding characterization of `IsAffineMobius`. -/
@[simp, grind =]
theorem isAffineMobius_iff {E : Type*} [Zero E] {c d : E} :
    IsAffineMobius c d ↔ c = 0 ∧ d ≠ 0 :=
  Iff.rfl

/-- Under `a * d - b * c ≠ 0`, `IsAffineMobius c d` holds if and only if `c = 0`. -/
theorem isAffineMobius_iff_eq_zero_of_det_ne_zero {E : Type*} [Field E] {a b c d : E}
    (hdet : a * d - b * c ≠ 0) :
    IsAffineMobius c d ↔ c = 0 :=
  ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, fun hd ↦ hdet (by simp [hc, hd])⟩⟩

/-- Affine specialization `mobiusSupport a b 0 d x i = a * d⁻¹ * x i + b * d⁻¹`. -/
theorem mobiusSupport_zero_apply {E ι : Type*} [Field E] (a b d : E) (x : ι → E) (i : ι) :
    mobiusSupport a b 0 d x i = a * d⁻¹ * x i + b * d⁻¹ := by
  rw [mobiusSupport_apply, zero_mul, zero_add, add_mul]; ring

/-- Affine specialization `(mobiusMultiplier 0 d lam r x y hden hlam i : E) =
lam * d ^ (r - 1) * y i`. -/
theorem coe_mobiusMultiplier_zero {E ι : Type*} [Field E] (d lam : E) (r : ℕ) (x : ι → E)
    (y : ι → Eˣ) (hden : ∀ i, 0 * x i + d ≠ 0) (hlam : lam ≠ 0) (i : ι) :
    (mobiusMultiplier 0 d lam r x y hden hlam i : E) =
      lam * d ^ ((r : ℤ) - 1) * (y i : E) := by
  simp [coe_mobiusMultiplier]

/-- Affine Möbius transformations (`c = 0`, `a * d - b * c ≠ 0`, `lam ≠ 0`) preserve and reflect
`IsGoppaRepresentation F r C`. -/
theorem isGoppaRepresentation_affine_mobius_iff (F : Type*) [Field F] {E ι : Type*} [Field E]
    [Algebra F E] [Fintype ι] {a b c d lam : E} (hc : c = 0) (hdet : a * d - b * c ≠ 0)
    {r : ℕ} {C : LinearCode F ι} {x : ι → E} {y : ι → Eˣ}
    (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0) :
    IsGoppaRepresentation F r C (mobiusSupport a b c d x)
        (mobiusMultiplier c d lam r x y hden hlam) ↔
      IsGoppaRepresentation F r C x y := by
  subst hc
  have had : a * d ≠ 0 := by simpa using hdet
  have ha : a ≠ 0 := left_ne_zero_of_mul had
  have hd : d ≠ 0 := right_ne_zero_of_mul had
  constructor
  · rintro ⟨hx', hC', Γ', hdeg', hΓ', hy'⟩
    have hx : Function.Injective x := fun i j hij ↦
      hx' (by simp only [mobiusSupport_zero_apply, hij])
    have hC : alternantCode F r x y = C :=
      (alternantCode_mobiusPair F a b 0 d lam r x y hdet hden hlam).symm.trans hC'
    let s : E := lam * d ^ ((r : ℤ) - 1)
    have hs : s ≠ 0 := mul_ne_zero hlam (zpow_ne_zero _ hd)
    let L : E[X] := Polynomial.C (a * d⁻¹) * Polynomial.X + Polynomial.C (b * d⁻¹)
    have hL_deg : L.degree = 1 := Polynomial.degree_linear (mul_ne_zero ha (inv_ne_zero hd))
    let Γ : E[X] := Polynomial.C s * Γ'.comp L
    have hΓ_deg : Γ.degree = (r : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_C hs,
        Polynomial.degree_comp (by rw [hL_deg]; exact zero_lt_one), hdeg', hL_deg, zero_add,
        mul_one]
    have hL_eval : ∀ i, L.eval (x i) = mobiusSupport a b 0 d x i := fun i ↦ by simp [L]; ring
    have hΓ_eval : ∀ i, Γ.eval (x i) = s * Γ'.eval (mobiusSupport a b 0 d x i) := fun i ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hL_eval i]
    refine ⟨hx, hC, Γ, hΓ_deg, fun i ↦ (hΓ_eval i).symm ▸ mul_ne_zero hs (hΓ' i), ?_⟩
    ext i
    have hy'_val : s * (y i : E) = (Γ'.eval (mobiusSupport a b 0 d x i))⁻¹ := by
      simpa [s, coe_goppaUnit] using congrArg Units.val (congrFun hy' i)
    rw [coe_goppaUnit, hΓ_eval i, mul_inv, ← hy'_val, inv_mul_cancel_left₀ hs]
  · rintro ⟨hx, hC, Γ, hdeg, hΓ, hy⟩
    have hx' : Function.Injective (mobiusSupport a b 0 d x) :=
      injective_mobiusSupport hx hdet hden
    have hC' : alternantCode F r (mobiusSupport a b 0 d x)
        (mobiusMultiplier 0 d lam r x y hden hlam) = C :=
      (alternantCode_mobiusPair F a b 0 d lam r x y hdet hden hlam).trans hC
    let s : E := lam⁻¹ * d ^ (1 - (r : ℤ))
    have hs : s ≠ 0 := mul_ne_zero (inv_ne_zero hlam) (zpow_ne_zero _ hd)
    let L : E[X] := Polynomial.C (d * a⁻¹) * Polynomial.X + Polynomial.C (-(b * a⁻¹))
    have hL_deg : L.degree = 1 := Polynomial.degree_linear (mul_ne_zero hd (inv_ne_zero ha))
    let Γ' : E[X] := Polynomial.C s * Γ.comp L
    have hΓ'_deg : Γ'.degree = (r : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_C hs,
        Polynomial.degree_comp (by rw [hL_deg]; exact zero_lt_one), hdeg, hL_deg, zero_add,
        mul_one]
    have hL_eval : ∀ i, L.eval (mobiusSupport a b 0 d x i) = x i := fun i ↦ by
      simp only [L, mobiusSupport_zero_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, ← div_eq_mul_inv]
      field_simp [ha, hd]; ring
    have hΓ'_eval : ∀ i, Γ'.eval (mobiusSupport a b 0 d x i) = s * Γ.eval (x i) := fun i ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hL_eval i]
    refine ⟨hx', hC', Γ', hΓ'_deg, fun i ↦ (hΓ'_eval i).symm ▸ mul_ne_zero hs (hΓ i), ?_⟩
    ext i
    have hy_val : (y i : E) = (Γ.eval (x i))⁻¹ := by
      simpa [coe_goppaUnit] using congrArg Units.val (congrFun hy i)
    have hs_inv : s⁻¹ = lam * d ^ ((r : ℤ) - 1) := by
      dsimp only [s]; rw [mul_inv, inv_inv, ← zpow_neg, neg_sub]
    rw [coe_mobiusMultiplier_zero, coe_goppaUnit, hΓ'_eval i, mul_inv, hs_inv, hy_val]

private theorem mobius_denom_inv {E : Type*} [Field E] {u : E} (hu : u ≠ 0) (p v s : E) :
    p * (v * u⁻¹) + s = (p * v + s * u) * u⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]; field_simp [hu]

private theorem degree_linear_pow_le {E : Type*} [Field E] (α β : E) (n : ℕ) :
    ((Polynomial.C α * Polynomial.X + Polynomial.C β) ^ n).degree ≤ (n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hadd : (k : WithBot ℕ) + (1 : WithBot ℕ) = ((k + 1 : ℕ) : WithBot ℕ) := by norm_cast
    exact (add_le_add ih Polynomial.degree_linear_le).trans_eq hadd

private theorem degree_homog_goppaDenom_le {E : Type*} [Field E] (Γ : E[X])
    (a b c d : E) (r : ℕ) :
    (∑ k ∈ Finset.range (r + 1),
      Polynomial.C (Γ.coeff k) *
        (Polynomial.C d * Polynomial.X + Polynomial.C (-b)) ^ k *
        (Polynomial.C (-c) * Polynomial.X + Polynomial.C a) ^ (r - k)).degree ≤
      (r : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkr : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hc1 : (Polynomial.C (Γ.coeff k) *
      (Polynomial.C d * Polynomial.X + Polynomial.C (-b)) ^ k).degree ≤ (k : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le (degree_linear_pow_le d (-b) k)).trans_eq (zero_add _))
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hadd : (k : WithBot ℕ) + ((r - k : ℕ) : WithBot ℕ) = (r : WithBot ℕ) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hkr]
  exact (add_le_add hc1 (degree_linear_pow_le (-c) a (r - k))).trans_eq hadd

/-- For a Goppa code `goppaCode F x Γ hΓ` with injective support `x`, `Γ.degree = r`, and support
length `r + 2 ≤ Fintype.card ι`, an admissible Möbius image
`(mobiusSupport a b c d x, mobiusMultiplier c d lam r x (goppaUnit x Γ hΓ) hden hlam)` with
`a * d - b * c ≠ 0` and `lam ≠ 0` is an `r`-Goppa code representation if and only if `c = 0`. -/
theorem mobiusPair_isGoppaRepresentation_iff (F : Type*) [Field F] {E ι : Type*} [Field E]
    [Algebra F E] [Fintype ι] {r : ℕ} {x : ι → E} (hx : Function.Injective x) {Γ : E[X]}
    (hdeg : Γ.degree = (r : WithBot ℕ)) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    {a b c d lam : E} (hdet : a * d - b * c ≠ 0) (hden : ∀ i, c * x i + d ≠ 0)
    (hlam : lam ≠ 0) (hn : r + 2 ≤ Fintype.card ι) :
    IsGoppaRepresentation F r (goppaCode F x Γ hΓ) (mobiusSupport a b c d x)
        (mobiusMultiplier c d lam r x (goppaUnit x Γ hΓ) hden hlam) ↔
      c = 0 := by
  constructor
  · rintro ⟨hx', _, Γ', hdeg', _, hy'⟩
    by_contra hc
    let x' := mobiusSupport a b c d x
    let s : E := lam * (a * d - b * c) ^ ((r : ℤ) - 1)
    have hs : s ≠ 0 := mul_ne_zero hlam (zpow_ne_zero _ hdet)
    let L₁ : E[X] := Polynomial.C (-c) * Polynomial.X + Polynomial.C a
    let L₂ : E[X] := Polynomial.C d * Polynomial.X + Polynomial.C (-b)
    let P : E[X] := Polynomial.C s * L₁ * Γ'
    let D : E[X] := ∑ k ∈ Finset.range (r + 1),
      Polynomial.C (Γ.coeff k) * L₂ ^ k * L₁ ^ (r - k)
    have hP_deg : P.degree = ((r + 1 : ℕ) : WithBot ℕ) := by
      dsimp only [P, L₁]
      rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_C hs,
        Polynomial.degree_linear (neg_ne_zero.2 hc), hdeg', zero_add, add_comm]
      norm_cast
    have hsub_deg : (P - D).degree = ((r + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt, hP_deg]
      rw [hP_deg]
      exact (degree_homog_goppaDenom_le Γ a b c d r).trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self r))
    have hΓ_nat : Γ.natDegree = r := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have heval_zero : ∀ i ∈ (Finset.univ : Finset ι), (P - D).eval (x' i) = 0 := by
      intro i _
      have hu : c * x i + d ≠ 0 := hden i
      have hL₁_eval : L₁.eval (x' i) = (a * d - b * c) * (c * x i + d)⁻¹ := by
        simp only [L₁, x', mobiusSupport_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mobius_denom_inv hu]
        ring
      have hL₂_eval : L₂.eval (x' i) = L₁.eval (x' i) * x i := by
        rw [hL₁_eval]
        simp only [L₂, x', mobiusSupport_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mobius_denom_inv hu]
        ring
      have hD_eval : D.eval (x' i) = L₁.eval (x' i) ^ r * Γ.eval (x i) := by
        dsimp only [D]
        rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range (p := Γ) (x i), hΓ_nat,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hL₂_eval]
        calc Γ.coeff k * (L₁.eval (x' i) * x i) ^ k * L₁.eval (x' i) ^ (r - k)
            = Γ.coeff k * (L₁.eval (x' i) ^ k * L₁.eval (x' i) ^ (r - k)) * x i ^ k := by ring
          _ = L₁.eval (x' i) ^ r * (Γ.coeff k * x i ^ k) := by
              rw [← pow_add, Nat.add_sub_of_le hkr]; ring
      have hΓ'_eval : Γ'.eval (x' i) =
          lam⁻¹ * ((c * x i + d) ^ ((r : ℤ) - 1))⁻¹ * Γ.eval (x i) := by
        have hy'_i : (mobiusMultiplier c d lam r x (goppaUnit x Γ hΓ) hden hlam i : E) =
            (Γ'.eval (x' i))⁻¹ := by
          simpa [x', coe_goppaUnit] using congrArg Units.val (congrFun hy' i)
        have hinv := congrArg Inv.inv hy'_i
        rw [inv_inv, coe_mobiusMultiplier, coe_goppaUnit, mul_inv, mul_inv, inv_inv] at hinv
        linear_combination -hinv
      have hP_eval : P.eval (x' i) = L₁.eval (x' i) ^ r * Γ.eval (x i) := by
        dsimp only [P, s]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, hL₁_eval, hΓ'_eval]
        have hdet_pow : (a * d - b * c) ^ ((r : ℤ) - 1) * (a * d - b * c) =
            (a * d - b * c) ^ r := by
          simpa [sub_add_cancel] using (zpow_add_one₀ hdet ((r : ℤ) - 1)).symm
        have hu_pow : ((c * x i + d) ^ ((r : ℤ) - 1))⁻¹ * (c * x i + d)⁻¹ =
            ((c * x i + d)⁻¹) ^ r := by
          have h1 := zpow_add_one₀ hu ((r : ℤ) - 1)
          rw [sub_add_cancel, zpow_natCast] at h1
          rw [← mul_inv, ← h1, inv_pow]
        calc lam * (a * d - b * c) ^ ((r : ℤ) - 1) * ((a * d - b * c) * (c * x i + d)⁻¹) *
              (lam⁻¹ * ((c * x i + d) ^ ((r : ℤ) - 1))⁻¹ * Γ.eval (x i))
            = (lam * lam⁻¹) * ((a * d - b * c) ^ ((r : ℤ) - 1) * (a * d - b * c)) *
                (((c * x i + d) ^ ((r : ℤ) - 1))⁻¹ * (c * x i + d)⁻¹) * Γ.eval (x i) := by ring
          _ = ((a * d - b * c) * (c * x i + d)⁻¹) ^ r * Γ.eval (x i) := by
              rw [mul_inv_cancel₀ hlam, one_mul, hdet_pow, hu_pow, mul_pow]
      rw [Polynomial.eval_sub, hP_eval, hD_eval, sub_self]
    have hlt_card : (P - D).degree < ((Finset.univ : Finset ι).card : WithBot ℕ) := by
      rw [hsub_deg, Finset.card_univ]; exact Nat.cast_lt.2 (by omega)
    have hPD_zero : P - D = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hx'.injOn hlt_card
        heval_zero
    rw [hPD_zero, Polynomial.degree_zero] at hsub_deg
    exact WithBot.bot_ne_coe hsub_deg
  · intro hc
    exact (isGoppaRepresentation_affine_mobius_iff F hc hdet hden hlam).2
      (isGoppaRepresentation_goppaCode F hx hdeg hΓ)

/-- Positive-dimension `[n, n - rm]` extension-field form: when `1 ≤ r`, `2 ≤ Module.finrank F E`,
and `r * Module.finrank F E < Fintype.card ι`, `r + 2 ≤ Fintype.card ι` holds automatically and an
admissible Möbius image is an `r`-Goppa code representation if and only if `IsAffineMobius c d`. -/
theorem mobiusPair_isGoppaRepresentation_iff_of_pos_dim (F : Type*) [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] {r : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ Module.finrank F E)
    (hdim : r * Module.finrank F E < Fintype.card ι) {x : ι → E} (hx : Function.Injective x)
    {Γ : E[X]} (hdeg : Γ.degree = (r : WithBot ℕ)) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    {a b c d lam : E} (hdet : a * d - b * c ≠ 0) (hden : ∀ i, c * x i + d ≠ 0)
    (hlam : lam ≠ 0) :
    IsGoppaRepresentation F r (goppaCode F x Γ hΓ) (mobiusSupport a b c d x)
        (mobiusMultiplier c d lam r x (goppaUnit x Γ hΓ) hden hlam) ↔
      IsAffineMobius c d := by
  have h2r : 2 * r ≤ r * Module.finrank F E :=
    (Nat.mul_comm 2 r).trans_le (Nat.mul_le_mul_left r hm)
  rw [mobiusPair_isGoppaRepresentation_iff F hx hdeg hΓ hdet hden hlam (by omega),
    isAffineMobius_iff_eq_zero_of_det_ne_zero hdet]

end AffineCharacterization

/-! ### Full-support vs non-full-support cases, normalization, and orbit probability -/

section SupportDichotomyAndCounting

/-- For a full-support vector `x : ι → E` (`Function.Surjective x`), `c * x i + d ≠ 0` holds for
every `i : ι` if and only if `IsAffineMobius c d`. -/
theorem fullSupport_admissible_iff_affine {E ι : Type*} [Field E] {x : ι → E}
    (hx_surj : Function.Surjective x) (c d : E) :
    (∀ i, c * x i + d ≠ 0) ↔ IsAffineMobius c d := by
  refine ⟨fun hden ↦ ?_, fun ⟨hc, hd⟩ i ↦ by simpa [hc] using hd⟩
  have hc : c = 0 := by
    by_contra hc
    obtain ⟨i₀, hi₀⟩ := hx_surj (-d * c⁻¹)
    exact hden i₀ (by rw [hi₀, ← div_eq_mul_inv]; field_simp [hc]; ring)
  obtain ⟨i₁, _⟩ := hx_surj 0
  exact ⟨hc, by simpa [hc] using hden i₁⟩

/-- For a full-support Goppa code (`Function.Bijective x` and `Γ.degree = r`), every admissible
Möbius transformation is affine and produces an `r`-Goppa code representation. -/
theorem fullSupport_mobiusPair_isGoppaRepresentation (F : Type*) [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] {r : ℕ} {x : ι → E} (hx : Function.Bijective x)
    {Γ : E[X]} (hdeg : Γ.degree = (r : WithBot ℕ)) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    {a b c d lam : E} (hdet : a * d - b * c ≠ 0) (hden : ∀ i, c * x i + d ≠ 0)
    (hlam : lam ≠ 0) :
    IsAffineMobius c d ∧
      IsGoppaRepresentation F r (goppaCode F x Γ hΓ) (mobiusSupport a b c d x)
        (mobiusMultiplier c d lam r x (goppaUnit x Γ hΓ) hden hlam) := by
  have haff := (fullSupport_admissible_iff_affine hx.2 c d).1 hden
  exact ⟨haff, (isGoppaRepresentation_affine_mobius_iff F haff.1 hdet hden hlam).2
    (isGoppaRepresentation_goppaCode F hx.1 hdeg hΓ)⟩

/-- Conversely, if `x` is surjective and some admissible Möbius image of `(x, y)` is an `r`-Goppa
code representation of `C`, then `(x, y)` was already an `r`-Goppa code representation of `C`. -/
theorem fullSupport_self_isGoppaRepresentation_of_mobiusPair {F : Type*} [Field F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] {r : ℕ} {C : LinearCode F ι}
    {x : ι → E} (hx_surj : Function.Surjective x) {y : ι → Eˣ} {a b c d lam : E}
    (hdet : a * d - b * c ≠ 0) (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0)
    (hrep : IsGoppaRepresentation F r C (mobiusSupport a b c d x)
      (mobiusMultiplier c d lam r x y hden hlam)) :
    IsAffineMobius c d ∧ IsGoppaRepresentation F r C x y := by
  have haff := (fullSupport_admissible_iff_affine hx_surj c d).1 hden
  exact ⟨haff, (isGoppaRepresentation_affine_mobius_iff F haff.1 hdet hden hlam).1 hrep⟩

private theorem one_mul_add_div_c {E : Type*} [Field E] {c : E} (hc : c ≠ 0) (z d : E) :
    1 * z + d * c⁻¹ = (c * z + d) * c⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]; field_simp [hc]

/-- Projective rescaling of `mobiusSupport` by `c⁻¹` when `c ≠ 0` normalizes `c` to `1`. -/
theorem mobiusSupport_div_c {E ι : Type*} [Field E] {a b c d : E} (hc : c ≠ 0) (x : ι → E) :
    mobiusSupport (a * c⁻¹) (b * c⁻¹) 1 (d * c⁻¹) x = mobiusSupport a b c d x := by
  ext i
  simp only [mobiusSupport_apply, one_mul_add_div_c hc]
  rw [mul_inv, inv_inv]
  calc (a * c⁻¹ * x i + b * c⁻¹) * ((c * x i + d)⁻¹ * c)
      = (a * x i + b) * (c⁻¹ * c) * (c * x i + d)⁻¹ := by ring
    _ = (a * x i + b) * (c * x i + d)⁻¹ := by rw [inv_mul_cancel₀ hc, mul_one]

/-- When `c ≠ 0`, normalizing `(a, b, c, d, lam)` to `(a * c⁻¹, b * c⁻¹, 1, d * c⁻¹, 1)` preserves
and reflects `IsGoppaRepresentation F r C`. -/
theorem isGoppaRepresentation_normalizedMobius_iff (F : Type*) [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] {a b c d lam : E} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {r : ℕ} {C : LinearCode F ι} {x : ι → E} {y : ι → Eˣ}
    (hden : ∀ i, c * x i + d ≠ 0) (hden' : ∀ i, 1 * x i + d * c⁻¹ ≠ 0) :
    IsGoppaRepresentation F r C (mobiusSupport (a * c⁻¹) (b * c⁻¹) 1 (d * c⁻¹) x)
        (mobiusMultiplier 1 (d * c⁻¹) 1 r x y hden' one_ne_zero) ↔
      IsGoppaRepresentation F r C (mobiusSupport a b c d x)
        (mobiusMultiplier c d lam r x y hden hlam) := by
  let x' := mobiusSupport a b c d x
  let y' := mobiusMultiplier c d lam r x y hden hlam
  let μ : E := lam⁻¹ * (c⁻¹) ^ ((r : ℤ) - 1)
  have hμ : μ ≠ 0 := mul_ne_zero (inv_ne_zero hlam) (zpow_ne_zero _ (inv_ne_zero hc))
  have hx_eq : mobiusSupport (a * c⁻¹) (b * c⁻¹) 1 (d * c⁻¹) x = mobiusSupport 1 0 0 1 x' := by
    rw [mobiusSupport_div_c hc]; ext i; simp [x']
  have hy_eq : mobiusMultiplier 1 (d * c⁻¹) 1 r x y hden' one_ne_zero =
      mobiusMultiplier 0 1 μ r x' y' (fun _ ↦ by simp) hμ := by
    ext i
    simp only [coe_mobiusMultiplier, zero_mul, zero_add, one_zpow, y', μ,
      one_mul_add_div_c hc (x i) d, mul_zpow]
    calc 1 * ((c * x i + d) ^ ((r : ℤ) - 1) * (c⁻¹) ^ ((r : ℤ) - 1)) * (y i : E)
        = (lam⁻¹ * lam) * (c⁻¹) ^ ((r : ℤ) - 1) * (c * x i + d) ^ ((r : ℤ) - 1) * (y i : E) := by
            rw [inv_mul_cancel₀ hlam]; ring
      _ = lam⁻¹ * (c⁻¹) ^ ((r : ℤ) - 1) * 1 *
            (lam * (c * x i + d) ^ ((r : ℤ) - 1) * (y i : E)) := by ring
  rw [hx_eq, hy_eq]
  exact isGoppaRepresentation_affine_mobius_iff F rfl (by simp) (fun _ ↦ by simp) hμ

/-- If `(x, y)` is not an `r`-Goppa code representation of `C` and some admissible Möbius map
`(a, b, c, d, lam)` yields one, then `c ≠ 0`, `(a * c⁻¹) * (d * c⁻¹) - b * c⁻¹ ≠ 0`, and the
normalized map `(a * c⁻¹, b * c⁻¹, 1, d * c⁻¹, 1)` also yields an `r`-Goppa code representation. -/
theorem exists_normalizedMobius_isGoppaRepresentation {F : Type*} [Field F] {E ι : Type*}
    [Field E] [Algebra F E] [Fintype ι] {r : ℕ} {C : LinearCode F ι} {x : ι → E} {y : ι → Eˣ}
    (hnot : ¬ IsGoppaRepresentation F r C x y) {a b c d lam : E} (hdet : a * d - b * c ≠ 0)
    (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0)
    (hrep : IsGoppaRepresentation F r C (mobiusSupport a b c d x)
      (mobiusMultiplier c d lam r x y hden hlam)) :
    c ≠ 0 ∧ (a * c⁻¹) * (d * c⁻¹) - b * c⁻¹ ≠ 0 ∧
      ∃ hden' : ∀ i, 1 * x i + d * c⁻¹ ≠ 0,
        IsGoppaRepresentation F r C (mobiusSupport (a * c⁻¹) (b * c⁻¹) 1 (d * c⁻¹) x)
          (mobiusMultiplier 1 (d * c⁻¹) 1 r x y hden' one_ne_zero) := by
  have hc : c ≠ 0 := fun hc0 ↦
    hnot ((isGoppaRepresentation_affine_mobius_iff F hc0 hdet hden hlam).1 hrep)
  have hdet' : (a * c⁻¹) * (d * c⁻¹) - b * c⁻¹ ≠ 0 := by
    have heq : (a * c⁻¹) * (d * c⁻¹) - b * c⁻¹ = (a * d - b * c) * (c⁻¹) ^ 2 := by
      simp only [← div_eq_mul_inv]; field_simp [hc]
    exact heq ▸ mul_ne_zero hdet (pow_ne_zero 2 (inv_ne_zero hc))
  have hden' : ∀ i, 1 * x i + d * c⁻¹ ≠ 0 := fun i ↦
    (one_mul_add_div_c hc (x i) d).symm ▸ mul_ne_zero (hden i) (inv_ne_zero hc)
  exact ⟨hc, hdet', hden', (isGoppaRepresentation_normalizedMobius_iff F hc hlam hden hden').2 hrep⟩

/-- Parameter space `{ (a, b, d) ∈ E³ | a * d - b ≠ 0 }` of nonsingular normalized (`c = 1`)
Möbius candidate maps `z ↦ (a z + b) / (z + d)`. -/
abbrev ValidNormalizedMobiusTriple (E : Type*) [Field E] : Type _ :=
  {t : E × E × E // t.1 * t.2.2 - t.2.1 ≠ 0}

/-- Group parameter space `{ (α, β) ∈ E² | α ≠ 0 }` of invertible affine maps `z ↦ α z + β`. -/
abbrev AffineGroupPair (E : Type*) [Field E] : Type _ :=
  {p : E × E // p.1 ≠ 0}

private def affineGroupPairEquiv (E : Type*) [Field E] : AffineGroupPair E ≃ Eˣ × E where
  toFun p := (Units.mk0 p.1.1 p.2, p.1.2)
  invFun q := ⟨((q.1 : E), q.2), q.1.ne_zero⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Units.ext rfl) rfl

private def validNormalizedMobiusTripleEquiv (E : Type*) [Field E] :
    ValidNormalizedMobiusTriple E ≃ Eˣ × E × E where
  toFun t := (Units.mk0 (t.1.1 * t.1.2.2 - t.1.2.1) t.2, (t.1.1, t.1.2.2))
  invFun q := ⟨(q.2.1, q.2.1 * q.2.2 - (q.1 : E), q.2.2), by
    simpa only [sub_sub_cancel] using q.1.ne_zero⟩
  left_inv t := Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp; ring) rfl))
  right_inv q := Prod.ext (Units.ext (by dsimp; ring)) rfl

/-- Over a finite field `E`, there are `(Fintype.card E - 1) * Fintype.card E` invertible affine
maps `z ↦ α z + β`. -/
theorem card_affineGroupPair (E : Type*) [Field E] [Fintype E] [DecidableEq E] :
    Fintype.card (AffineGroupPair E) = (Fintype.card E - 1) * Fintype.card E := by
  rw [Fintype.card_congr (affineGroupPairEquiv E), Fintype.card_prod, Fintype.card_units]

/-- Over a finite field `E`, there are `(Fintype.card E - 1) * Fintype.card E ^ 2` nonsingular
normalized Möbius triples `(a, b, d)` with `a * d - b ≠ 0`. -/
theorem card_validNormalizedMobiusTriple (E : Type*) [Field E] [Fintype E] [DecidableEq E] :
    Fintype.card (ValidNormalizedMobiusTriple E) =
      (Fintype.card E - 1) * Fintype.card E ^ 2 := by
  rw [Fintype.card_congr (validNormalizedMobiusTripleEquiv E), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_units, sq]

/-- Post-composition action of an invertible affine map `p = (α, β)` on a normalized Möbius triple
`t₀ = (a₀, b₀, d₀)`, sending `(a₀ z + b₀) / (z + d₀)` to
`((α a₀ + β) z + (α b₀ + β d₀)) / (z + d₀)`. -/
def normalizedAffineOrbitMap {E : Type*} [Field E] (t₀ : ValidNormalizedMobiusTriple E)
    (p : AffineGroupPair E) : ValidNormalizedMobiusTriple E :=
  ⟨(p.1.1 * t₀.1.1 + p.1.2, p.1.1 * t₀.1.2.1 + p.1.2 * t₀.1.2.2, t₀.1.2.2), by
    have hdet : (p.1.1 * t₀.1.1 + p.1.2) * t₀.1.2.2 -
        (p.1.1 * t₀.1.2.1 + p.1.2 * t₀.1.2.2) =
        p.1.1 * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1) := by ring
    exact hdet ▸ mul_ne_zero p.2 t₀.2⟩

/-- Free action of `AffineGroupPair E` on `ValidNormalizedMobiusTriple E`: for every `t₀`,
`normalizedAffineOrbitMap t₀` is injective. -/
theorem injective_normalizedAffineOrbitMap {E : Type*} [Field E]
    (t₀ : ValidNormalizedMobiusTriple E) :
    Function.Injective (normalizedAffineOrbitMap t₀) := by
  intro p₁ p₂ hp
  have h1 := congrArg (fun t : ValidNormalizedMobiusTriple E ↦ t.1.1) hp
  have h2 := congrArg (fun t : ValidNormalizedMobiusTriple E ↦ t.1.2.1) hp
  dsimp only [normalizedAffineOrbitMap] at h1 h2
  have hdiff : (p₁.1.1 - p₂.1.1) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1) = 0 := by
    linear_combination t₀.1.2.2 * h1 - h2
  have hα : p₁.1.1 = p₂.1.1 := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right t₀.2)
  exact Subtype.ext (Prod.ext hα (add_left_cancel (hα ▸ h1)))

/-- Exact orbit characterization of valid normalized triples: if `t₀ = (a₀, b₀, d₀)` is admissible
on `x` and yields an `r`-Goppa code representation of `C` with `r + 2 ≤ Fintype.card ι`, then a
normalized triple `t` is admissible on `x` and yields an `r`-Goppa code representation of `C` if
and only if `t ∈ Set.range (normalizedAffineOrbitMap t₀)`. -/
theorem isGoppaRepresentation_normalizedMobius_iff_mem_affineOrbit (F : Type*) [Field F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι] {r : ℕ} (hn : r + 2 ≤ Fintype.card ι)
    {C : LinearCode F ι} {x : ι → E} {y : ι → Eˣ} (t₀ : ValidNormalizedMobiusTriple E)
    (hden₀ : ∀ i, 1 * x i + t₀.1.2.2 ≠ 0)
    (hrep₀ : IsGoppaRepresentation F r C (mobiusSupport t₀.1.1 t₀.1.2.1 1 t₀.1.2.2 x)
      (mobiusMultiplier 1 t₀.1.2.2 1 r x y hden₀ one_ne_zero))
    (t : ValidNormalizedMobiusTriple E) :
    (∃ hden : ∀ i, 1 * x i + t.1.2.2 ≠ 0,
        IsGoppaRepresentation F r C (mobiusSupport t.1.1 t.1.2.1 1 t.1.2.2 x)
          (mobiusMultiplier 1 t.1.2.2 1 r x y hden one_ne_zero)) ↔
      t ∈ Set.range (normalizedAffineOrbitMap t₀) := by
  let x₀ := mobiusSupport t₀.1.1 t₀.1.2.1 1 t₀.1.2.2 x
  let y₀ := mobiusMultiplier 1 t₀.1.2.2 1 r x y hden₀ one_ne_zero
  constructor
  · rintro ⟨hden, hrep⟩
    obtain ⟨Γ₀, hdeg₀, hΓ₀, hC₀, hy₀_eq⟩ := exists_goppaCode_eq_of_isGoppaRepresentation hrep₀
    let a₀ := t₀.1.1; let b₀ := t₀.1.2.1; let d₀ := t₀.1.2.2
    let a₁ := t.1.1; let b₁ := t.1.2.1; let d₁ := t.1.2.2
    have hΔ₀ : a₀ * d₀ - b₀ ≠ 0 := t₀.2
    let A := a₁ * d₀ - b₁; let B := b₁ * a₀ - a₁ * b₀
    let Cc := d₀ - d₁; let Dd := a₀ * d₁ - b₀
    let lam := (a₀ * d₀ - b₀) ^ (1 - (r : ℤ))
    have hdet_tr : A * Dd - B * Cc ≠ 0 :=
      (by dsimp only [A, B, Cc, Dd]; ring : A * Dd - B * Cc = (a₀ * d₀ - b₀) * (a₁ * d₁ - b₁)) ▸
        mul_ne_zero hΔ₀ t.2
    have hden_eq : ∀ i, Cc * x₀ i + Dd =
        (a₀ * d₀ - b₀) * (1 * x i + d₁) * (1 * x i + d₀)⁻¹ := fun i ↦ by
      simp only [x₀, mobiusSupport_apply, mobius_denom_inv (hden₀ i), Cc, Dd, a₀, b₀, d₀]; ring
    have hden_tr : ∀ i, Cc * x₀ i + Dd ≠ 0 := fun i ↦
      (hden_eq i).symm ▸ mul_ne_zero (mul_ne_zero hΔ₀ (hden i)) (inv_ne_zero (hden₀ i))
    have hlam_tr : lam ≠ 0 := zpow_ne_zero _ hΔ₀
    have hx_tr : mobiusSupport A B Cc Dd x₀ = mobiusSupport a₁ b₁ 1 d₁ x := by
      ext i
      have hnum_eq : A * x₀ i + B = (a₀ * d₀ - b₀) * (a₁ * x i + b₁) * (1 * x i + d₀)⁻¹ := by
        simp only [x₀, mobiusSupport_apply, mobius_denom_inv (hden₀ i), A, B, a₀, b₀, d₀]; ring
      rw [mobiusSupport_apply, hnum_eq, hden_eq i, mobiusSupport_apply, mul_inv, mul_inv, inv_inv]
      calc (a₀ * d₀ - b₀) * (a₁ * x i + b₁) * (1 * x i + d₀)⁻¹ *
            ((a₀ * d₀ - b₀)⁻¹ * (1 * x i + d₁)⁻¹ * (1 * x i + d₀))
          = ((a₀ * d₀ - b₀) * (a₀ * d₀ - b₀)⁻¹) * ((1 * x i + d₀)⁻¹ * (1 * x i + d₀)) *
              ((a₁ * x i + b₁) * (1 * x i + d₁)⁻¹) := by ring
        _ = (a₁ * x i + b₁) * (1 * x i + d₁)⁻¹ := by
            rw [mul_inv_cancel₀ hΔ₀, inv_mul_cancel₀ (hden₀ i), one_mul, one_mul]
    have hy_tr : mobiusMultiplier Cc Dd lam r x₀ (goppaUnit x₀ Γ₀ hΓ₀) hden_tr hlam_tr =
        mobiusMultiplier 1 d₁ 1 r x y hden one_ne_zero := by
      ext i
      rw [← hy₀_eq]
      dsimp only [y₀, lam, d₀, d₁]
      rw [coe_mobiusMultiplier, coe_mobiusMultiplier, coe_mobiusMultiplier, hden_eq i,
        mul_zpow, mul_zpow, inv_zpow]
      have h1 : (a₀ * t₀.1.2.2 - b₀) ^ (1 - (r : ℤ)) *
          (a₀ * t₀.1.2.2 - b₀) ^ ((r : ℤ) - 1) = 1 := by rw [← zpow_add₀ hΔ₀]; simp
      have h2 : ((1 * x i + t₀.1.2.2) ^ ((r : ℤ) - 1))⁻¹ *
          (1 * x i + t₀.1.2.2) ^ ((r : ℤ) - 1) = 1 :=
        inv_mul_cancel₀ (zpow_ne_zero _ (hden₀ i))
      calc (a₀ * t₀.1.2.2 - b₀) ^ (1 - (r : ℤ)) *
            ((a₀ * t₀.1.2.2 - b₀) ^ ((r : ℤ) - 1) * (1 * x i + t.1.2.2) ^ ((r : ℤ) - 1) *
              ((1 * x i + t₀.1.2.2) ^ ((r : ℤ) - 1))⁻¹) *
            (1 * (1 * x i + t₀.1.2.2) ^ ((r : ℤ) - 1) * (y i : E))
          = ((a₀ * t₀.1.2.2 - b₀) ^ (1 - (r : ℤ)) * (a₀ * t₀.1.2.2 - b₀) ^ ((r : ℤ) - 1)) *
              (((1 * x i + t₀.1.2.2) ^ ((r : ℤ) - 1))⁻¹ *
                (1 * x i + t₀.1.2.2) ^ ((r : ℤ) - 1)) *
              (1 * (1 * x i + t.1.2.2) ^ ((r : ℤ) - 1) * (y i : E)) := by ring
        _ = 1 * (1 * x i + t.1.2.2) ^ ((r : ℤ) - 1) * (y i : E) := by
            rw [h1, h2, one_mul, one_mul]
    have hCc : Cc = 0 :=
      (mobiusPair_isGoppaRepresentation_iff F hrep₀.1 hdeg₀ hΓ₀ hdet_tr hden_tr hlam_tr hn).1
        (by rwa [hx_tr, hy_tr, ← hC₀])
    have hd_eq : d₁ = d₀ := (sub_eq_zero.1 hCc).symm
    have hα : (a₁ * d₀ - b₁) * (a₀ * d₀ - b₀)⁻¹ ≠ 0 :=
      mul_ne_zero (by have h : a₁ * d₁ - b₁ ≠ 0 := t.2; rwa [hd_eq] at h) (inv_ne_zero hΔ₀)
    refine ⟨⟨((a₁ * d₀ - b₁) * (a₀ * d₀ - b₀)⁻¹,
      (b₁ * a₀ - a₁ * b₀) * (a₀ * d₀ - b₀)⁻¹), hα⟩,
      Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hd_eq.symm))⟩
    · dsimp only [normalizedAffineOrbitMap, a₀, b₀, d₀, a₁, b₁]
      calc (a₁ * t₀.1.2.2 - b₁) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1)⁻¹ * t₀.1.1 +
            (b₁ * t₀.1.1 - a₁ * t₀.1.2.1) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1)⁻¹
          = a₁ * ((t₀.1.1 * t₀.1.2.2 - t₀.1.2.1) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1)⁻¹) := by ring
        _ = a₁ := by rw [mul_inv_cancel₀ hΔ₀, mul_one]
    · dsimp only [normalizedAffineOrbitMap, a₀, b₀, d₀, a₁, b₁]
      calc (a₁ * t₀.1.2.2 - b₁) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1)⁻¹ * t₀.1.2.1 +
            (b₁ * t₀.1.1 - a₁ * t₀.1.2.1) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1)⁻¹ * t₀.1.2.2
          = b₁ * ((t₀.1.1 * t₀.1.2.2 - t₀.1.2.1) * (t₀.1.1 * t₀.1.2.2 - t₀.1.2.1)⁻¹) := by ring
        _ = b₁ := by rw [mul_inv_cancel₀ hΔ₀, mul_one]
  · rintro ⟨p, rfl⟩
    refine ⟨hden₀, ?_⟩
    have hx_orb : mobiusSupport (normalizedAffineOrbitMap t₀ p).1.1
        (normalizedAffineOrbitMap t₀ p).1.2.1 1 (normalizedAffineOrbitMap t₀ p).1.2.2 x =
        mobiusSupport p.1.1 p.1.2 0 1 x₀ := by
      ext i
      simp only [normalizedAffineOrbitMap, mobiusSupport_apply, x₀, zero_mul, zero_add, inv_one,
        mul_one, mobius_denom_inv (hden₀ i)]
      ring
    have hy_orb : mobiusMultiplier 1 (normalizedAffineOrbitMap t₀ p).1.2.2 1 r x y hden₀
        one_ne_zero =
        mobiusMultiplier 0 1 1 r x₀ y₀ (fun _ ↦ by simp) one_ne_zero := by
      ext i; simp [normalizedAffineOrbitMap, coe_mobiusMultiplier, y₀]
    rw [hx_orb, hy_orb]
    exact (isGoppaRepresentation_affine_mobius_iff F rfl (by simpa using p.2)
      (fun _ ↦ by simp) one_ne_zero).2 hrep₀

/-- Exact affine-orbit cardinality `(Fintype.card E - 1) * Fintype.card E` and rational success
probability `((q^m - 1) q^m) / ((q^m - 1) q^{2m}) = |E|⁻¹ = q^{-m}` among nonsingular normalized
Möbius triples over a finite extension field `E / F`. -/
theorem card_affineOrbit_normalizedMobius (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (t₀ : ValidNormalizedMobiusTriple E) :
    (Finset.univ.image (normalizedAffineOrbitMap t₀)).card =
        (Fintype.card E - 1) * Fintype.card E ∧
      (Fintype.card (AffineGroupPair E) : ℚ) /
          (Fintype.card (ValidNormalizedMobiusTriple E) : ℚ) =
        (Fintype.card E : ℚ)⁻¹ ∧
      (Fintype.card (AffineGroupPair E) : ℚ) /
          (Fintype.card (ValidNormalizedMobiusTriple E) : ℚ) =
        ((Fintype.card F : ℚ) ^ Module.finrank F E)⁻¹ := by
  have horb : (Finset.univ.image (normalizedAffineOrbitMap t₀)).card =
      (Fintype.card E - 1) * Fintype.card E := by
    rw [Finset.card_image_of_injective _ (injective_normalizedAffineOrbitMap t₀),
      Finset.card_univ, card_affineGroupPair E]
  have hgt : 1 < Fintype.card E := Fintype.one_lt_card
  have hsub_ne : ((Fintype.card E - 1 : ℕ) : ℚ) ≠ 0 :=
    by exact_mod_cast (by omega : Fintype.card E - 1 ≠ 0)
  have hcard_ne : (Fintype.card E : ℚ) ≠ 0 :=
    by exact_mod_cast (by omega : Fintype.card E ≠ 0)
  have hprob : (Fintype.card (AffineGroupPair E) : ℚ) /
      (Fintype.card (ValidNormalizedMobiusTriple E) : ℚ) = (Fintype.card E : ℚ)⁻¹ := by
    rw [card_affineGroupPair E, card_validNormalizedMobiusTriple E]
    push_cast; field_simp [hsub_ne, hcard_ne]
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
  exact ⟨horb, hprob, by rw [hprob, hcardE, Nat.cast_pow]⟩

end SupportDichotomyAndCounting

/-! ### Concrete joint non-vacuity witness over GF(8) -/

section GF8NonVacuityWitness

/-- Joint non-vacuity witness on `E = GaloisField 2 3` (`q = 2, m = 3, |E| = 8`) with the
square-free degree-`2` Goppa polynomial `Γ(z) = z^2 + z + 1`: squaring the multiplier on full
support `E` gives a `4`-Goppa representation, whereas on punctured support `Eˣ` (`n = 7 > 6`) the
inversion pair `z ↦ z⁻¹` (`c = 1 ≠ 0`) is a valid degree-`2` alternant pair that is **not** a
`2`-Goppa code representation and is recovered by `t₀ = (0, 1, 0)` with orbit ratio `56 / 448 =
1 / 8`. -/
theorem gf8_goppaRepresentation_witness :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let _ : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
    let Γ : (GaloisField 2 3)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    let hΓ₀ : ∀ i : (GaloisField 2 3)ˣ, Γ.eval (i : GaloisField 2 3) ≠ 0 :=
      fun i ↦ gf8_goppaPoly_ne_zero (i : GaloisField 2 3)
    let hden₀ : ∀ i : (GaloisField 2 3)ˣ, (1 : GaloisField 2 3) * (i : GaloisField 2 3) + 0 ≠ 0 :=
      fun i ↦ by rw [one_mul, add_zero]; exact i.ne_zero
    let x := mobiusSupport (0 : GaloisField 2 3) 1 1 0
      (Units.val : (GaloisField 2 3)ˣ → GaloisField 2 3)
    let y := mobiusMultiplier (1 : GaloisField 2 3) 0 1 2
      (Units.val : (GaloisField 2 3)ˣ → GaloisField 2 3)
      (goppaUnit Units.val Γ hΓ₀) hden₀ one_ne_zero
    let t₀ : ValidNormalizedMobiusTriple (GaloisField 2 3) := ⟨(0, 1, 0), by norm_num⟩
    IsGoppaRepresentation (ZMod 2) 4
        (goppaCode (ZMod 2) (id : GaloisField 2 3 → GaloisField 2 3) Γ gf8_goppaPoly_ne_zero)
        id (fun a ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2) ∧
      alternantCode (ZMod 2) 2 x y = goppaCode (ZMod 2) Units.val Γ hΓ₀ ∧
      ¬ IsGoppaRepresentation (ZMod 2) 2 (goppaCode (ZMod 2) Units.val Γ hΓ₀) x y ∧
      (∃ hden : ∀ i : (GaloisField 2 3)ˣ, (1 : GaloisField 2 3) * x i + t₀.1.2.2 ≠ 0,
        IsGoppaRepresentation (ZMod 2) 2 (goppaCode (ZMod 2) Units.val Γ hΓ₀)
          (mobiusSupport t₀.1.1 t₀.1.2.1 1 t₀.1.2.2 x)
          (mobiusMultiplier 1 t₀.1.2.2 1 2 x y hden one_ne_zero)) ∧
      (Finset.univ.image (normalizedAffineOrbitMap t₀)).card = 56 ∧
      Fintype.card (ValidNormalizedMobiusTriple (GaloisField 2 3)) = 448 ∧
      (Fintype.card (AffineGroupPair (GaloisField 2 3)) : ℚ) /
          (Fintype.card (ValidNormalizedMobiusTriple (GaloisField 2 3)) : ℚ) = 1 / 8 := by
  let E := GaloisField 2 3
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  let Γ : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hsq : Squarefree Γ := by
    have hderiv : Γ.derivative = 1 := by
      dsimp only [Γ]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
      simp [h2]
    exact Polynomial.Separable.squarefree
      (by rw [Polynomial.Separable, hderiv]; exact isCoprime_one_right)
  have hdeg : Γ.degree = ((2 : ℕ) : WithBot ℕ) := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.X : E[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    have hnat : Γ.natDegree = 2 := by
      rw [show Γ = (Polynomial.X ^ 2 + Polynomial.X) + 1 from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; simp)]
      exact h1
    rw [Polynomial.degree_eq_natDegree hsq.ne_zero, hnat]
  have hcardE : Fintype.card E = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))
  have hm : Module.finrank (ZMod 2) E = 3 := GaloisField.finrank 2 (by norm_num)
  have hcardU : Fintype.card Eˣ = 7 := by rw [Fintype.card_units, hcardE]
  let hΓ₀ : ∀ i : Eˣ, Γ.eval (i : E) ≠ 0 := fun i ↦ gf8_goppaPoly_ne_zero (i : E)
  let hden₀ : ∀ i : Eˣ, (1 : E) * (i : E) + 0 ≠ 0 := fun i ↦ by
    rw [one_mul, add_zero]; exact i.ne_zero
  let x := mobiusSupport (0 : E) 1 1 0 (Units.val : Eˣ → E)
  let y := mobiusMultiplier (1 : E) 0 1 2 (Units.val : Eˣ → E)
    (goppaUnit Units.val Γ hΓ₀) hden₀ one_ne_zero
  let t₀ : ValidNormalizedMobiusTriple E := ⟨(0, 1, 0), by norm_num⟩
  have hdet₀ : (0 : E) * 0 - 1 * 1 ≠ 0 := by norm_num
  have hrep4 : IsGoppaRepresentation (ZMod 2) 4
      (goppaCode (ZMod 2) (id : E → E) Γ gf8_goppaPoly_ne_zero)
      id (fun a ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2) :=
    binary_squarefree_isGoppaRepresentation_two_mul (ZMod 2) (ZMod.card 2)
      Function.injective_id hsq hdeg gf8_goppaPoly_ne_zero
  have halt : alternantCode (ZMod 2) 2 x y = goppaCode (ZMod 2) Units.val Γ hΓ₀ := by
    rw [goppaCode_def, Polynomial.natDegree_eq_of_degree_eq_some hdeg]
    exact alternantCode_mobiusPair (ZMod 2) 0 1 1 0 1 2 Units.val (goppaUnit Units.val Γ hΓ₀)
      hdet₀ hden₀ one_ne_zero
  have hnot_rep : ¬ IsGoppaRepresentation (ZMod 2) 2 (goppaCode (ZMod 2) Units.val Γ hΓ₀) x y := by
    rw [mobiusPair_isGoppaRepresentation_iff_of_pos_dim (ZMod 2) (r := 2) (by decide)
      (by rw [hm]; decide) (by rw [hm, hcardU]; decide) Units.val_injective hdeg hΓ₀ hdet₀
      hden₀ one_ne_zero]
    simp [IsAffineMobius]
  have hden_rec : ∀ i : Eˣ, (1 : E) * x i + t₀.1.2.2 ≠ 0 := fun i ↦ by
    simp [x, t₀, mobiusSupport_apply]
  have hrep_rec : IsGoppaRepresentation (ZMod 2) 2 (goppaCode (ZMod 2) Units.val Γ hΓ₀)
      (mobiusSupport t₀.1.1 t₀.1.2.1 1 t₀.1.2.2 x)
      (mobiusMultiplier 1 t₀.1.2.2 1 2 x y hden_rec one_ne_zero) := by
    have hx_rec : mobiusSupport t₀.1.1 t₀.1.2.1 1 t₀.1.2.2 x = (Units.val : Eˣ → E) := by
      ext i; simp [x, t₀, mobiusSupport_apply]
    have hy_rec : mobiusMultiplier 1 t₀.1.2.2 1 2 x y hden_rec one_ne_zero =
        goppaUnit Units.val Γ hΓ₀ := by
      ext i; simp [x, y, t₀, coe_mobiusMultiplier, mobiusSupport_apply]
    rw [hx_rec, hy_rec]
    exact isGoppaRepresentation_goppaCode (ZMod 2) Units.val_injective hdeg hΓ₀
  have hcounts := card_affineOrbit_normalizedMobius (ZMod 2) t₀
  exact ⟨hrep4, halt, hnot_rep, ⟨hden_rec, hrep_rec⟩, by rw [hcounts.1, hcardE],
    by rw [card_validNormalizedMobiusTriple E, hcardE]; norm_num,
    by rw [hcounts.2.1, hcardE]; norm_num⟩

end GF8NonVacuityWitness

end Papers.arxiv_2310_20497

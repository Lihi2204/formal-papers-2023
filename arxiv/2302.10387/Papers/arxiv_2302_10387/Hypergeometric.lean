module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Duality
import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Greene's Finite-Field Hypergeometric Functions and Frobenius Traces of Legendre Curves

This module defines Greene's normalized Jacobi-sum binomial coefficient and finite-field
hypergeometric functions ${}_nF_{n-1}$ and ${}_2F_1$, proves the quadratic-character formula for
the trace of Frobenius $a_\lambda(q)$ of the Legendre elliptic curve
$E_\lambda : y^2 = x(x - 1)(x - \lambda)$, and establishes the exact complex evaluation relating
$a_\lambda(q)$ to Greene's ${}_2F_1(\phi_q, \phi_q; \varepsilon_q \mid \lambda)_q$ with the
exact sign factor $\phi_q(-1)$ (and its specialization for $q \equiv 3 \pmod 4$).

## Main declarations

* `Papers.arxiv_2302_10387.greeneBinom`: Greene's normalized binomial coefficient
  $\binom{\alpha}{\beta} = \frac{\beta(-1)}{q} J(\alpha, \bar\beta)$.
* `Papers.arxiv_2302_10387.greeneHypergeom`: Greene's finite-field hypergeometric function
  ${}_nF_{n-1}(\alpha_0, \dots, \alpha_n; \beta_0, \dots, \beta_{n-1} \mid x)_q$.
* `Papers.arxiv_2302_10387.greene2F1`,
  `Papers.arxiv_2302_10387.greene2F1_eq_greeneHypergeom`: specialization to ${}_2F_1$.
* `Papers.arxiv_2302_10387.legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar`:
  $a_\lambda(q) = -\sum_{x \in \mathbb{F}_q} \phi_q(x(x - 1)(x - \lambda))$.
* `Papers.arxiv_2302_10387.legendreCurve_frobeniusTrace_eq_greene2F1`,
  `Papers.arxiv_2302_10387.legendreCurve_frobeniusTrace_eq_greene2F1_of_card_mod_four`:
  exact evaluation $a_\lambda(q) = -\phi_q(-1) \cdot q \cdot {}_2F_1(\phi_q, \phi_q; \varepsilon_q
  \mid \lambda)_q$ and its $q \equiv 3 \pmod 4$ form $a_\lambda(q) = q \cdot {}_2F_1(\dots)_q$.

## Source correspondence

* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 153–188): Greene's normalized
  Jacobi sum and ${}_nF_{n-1}$, the quadratic-character trace formula, and Eq. (1.6) (with the
  exact sign factor $\phi_q(-1)$ documented in `README.md#formalization-notes`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

/-! ### 1. Greene's normalized binomial coefficient and finite-field hypergeometric functions -/

/-- Greene's normalized Jacobi-sum binomial coefficient
`binom α β = (β (-1) / q) * jacobiSum α β⁻¹`. -/
noncomputable def greeneBinom {F : Type*} [Field F] [Fintype F] (α β : MulChar F ℂ) : ℂ :=
  (β (-1) / (Fintype.card F : ℂ)) * jacobiSum α β⁻¹

theorem greeneBinom_def {F : Type*} [Field F] [Fintype F] (α β : MulChar F ℂ) :
    greeneBinom α β = (β (-1) / (Fintype.card F : ℂ)) * jacobiSum α β⁻¹ := by rfl

/-- Greene's finite-field hypergeometric function ${}_{n+1}F_n$ over `F`. -/
noncomputable def greeneHypergeom {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (α : Fin (n + 1) → MulChar F ℂ) (β : Fin n → MulChar F ℂ) (x : F) : ℂ :=
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  ((Fintype.card F : ℂ) / ((Fintype.card F : ℂ) - 1)) *
    ∑ χ : MulChar F ℂ,
      greeneBinom (α 0 * χ) χ *
        (∏ i : Fin n, greeneBinom (α i.succ * χ) (β i * χ)) * χ x

theorem greeneHypergeom_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (α : Fin (n + 1) → MulChar F ℂ) (β : Fin n → MulChar F ℂ) (x : F) :
    greeneHypergeom α β x =
      let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
      ((Fintype.card F : ℂ) / ((Fintype.card F : ℂ) - 1)) *
        ∑ χ : MulChar F ℂ,
          greeneBinom (α 0 * χ) χ *
            (∏ i : Fin n, greeneBinom (α i.succ * χ) (β i * χ)) * χ x := by
  rfl

/-- Greene's finite-field ${}_2F_1$ hypergeometric function over `F`. -/
noncomputable def greene2F1 {F : Type*} [Field F] [Fintype F]
    (α₁ α₂ β₁ : MulChar F ℂ) (x : F) : ℂ :=
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  ((Fintype.card F : ℂ) / ((Fintype.card F : ℂ) - 1)) *
    ∑ χ : MulChar F ℂ,
      greeneBinom (α₁ * χ) χ * greeneBinom (α₂ * χ) (β₁ * χ) * χ x

theorem greene2F1_def {F : Type*} [Field F] [Fintype F]
    (α₁ α₂ β₁ : MulChar F ℂ) (x : F) :
    greene2F1 α₁ α₂ β₁ x =
      let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
      ((Fintype.card F : ℂ) / ((Fintype.card F : ℂ) - 1)) *
        ∑ χ : MulChar F ℂ,
          greeneBinom (α₁ * χ) χ * greeneBinom (α₂ * χ) (β₁ * χ) * χ x := by
  rfl

/-- `greene2F1 α₁ α₂ β₁ x` coincides with `greeneHypergeom ![α₁, α₂] ![β₁] x`. -/
theorem greene2F1_eq_greeneHypergeom {F : Type*} [Field F] [Fintype F]
    (α₁ α₂ β₁ : MulChar F ℂ) (x : F) :
    greene2F1 α₁ α₂ β₁ x = greeneHypergeom ![α₁, α₂] ![β₁] x := by
  rw [greene2F1_def, greeneHypergeom_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-! ### 2. Quadratic character formula for the Frobenius trace of `E_λ` -/

/-- The affine Weierstrass equation of `legendreCurve lam` is `y ^ 2 = x * (x - 1) * (x - lam)`.
-/
private theorem legendreCurve_equation_iff {F : Type*} [Field F] (lam x y : F) :
    (legendreCurve lam).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + (legendreCurve lam).a₁ * x * y + (legendreCurve lam).a₃ * y =
      x ^ 3 + (legendreCurve lam).a₂ * x ^ 2 + (legendreCurve lam).a₄ * x + (legendreCurve lam).a₆
    ↔ y ^ 2 = x * (x - 1) * (x - lam)
  simp only [legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃, legendreCurve_a₄,
    legendreCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- **Quadratic character trace formula**: for any finite field `F` with `ringChar F ≠ 2` and
`lam : F`, the trace of Frobenius of the Legendre curve `E_λ` is
`a_λ(q) = -∑ x : F, quadraticChar F (x * (x - 1) * (x - lam))`. -/
theorem legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (lam : F) :
    (legendreCurve lam).frobeniusTrace =
      -∑ x : F, quadraticChar F (x * (x - 1) * (x - lam)) := by
  classical
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
    Nat.card_eq_fintype_card]
  have hpts : Nat.card { p : F × F // (legendreCurve lam).toAffine.Equation p.1 p.2 } =
      ∑ x : F, ({ y : F | y ^ 2 = x * (x - 1) * (x - lam) }.toFinset).card := by
    rw [Nat.card_eq_fintype_card]
    let e : { p : F × F // (legendreCurve lam).toAffine.Equation p.1 p.2 } ≃
        Σ x : F, { y : F // y ^ 2 = x * (x - 1) * (x - lam) } :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, (legendreCurve_equation_iff lam p.1.1 p.1.2).mp p.2⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1), (legendreCurve_equation_iff lam s.1 s.2.1).mpr s.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (Set.toFinset_card { y : F | y ^ 2 = x * (x - 1) * (x - lam) }).symm
  have hcast : ((Nat.card { p : F × F // (legendreCurve lam).toAffine.Equation p.1 p.2 } : ℕ) : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (x * (x - 1) * (x - lam)) := by
    rw [hpts, Nat.cast_sum]
    have hsum : ∑ x : F, (({ y : F | y ^ 2 = x * (x - 1) * (x - lam) }.toFinset).card : ℤ) =
        ∑ x : F, (quadraticChar F (x * (x - 1) * (x - lam)) + 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact quadraticChar_card_sqrts hF (x * (x - 1) * (x - lam))
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      add_comm]
  push_cast
  rw [hcast]
  ring

/-! ### 3. Exact Greene `${}_2F_1$` evaluation for `E_λ` -/

/-- Auxiliary complex character orthogonality sum over `MulChar F ℂ`. -/
private theorem sum_mulChar_complex_eq_ite {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype (MulChar F ℂ)] (a : F) :
    ∑ χ : MulChar F ℂ, χ a = if a = 1 then ((Fintype.card F : ℂ) - 1) else 0 := by
  have : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex (Monoid.exponent Fˣ)
  rw [MulChar.sum_apply_eq_ite (M := F) (R := ℂ) a]
  rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub hpos, Nat.cast_one]

/-- Exact Greene `${}_2F_1$` evaluation for the Frobenius trace of `E_λ`: for any finite field
`F` with `ringChar F ≠ 2` and `lam ≠ 0, 1`, letting
`φ = (quadraticChar F).ringHomComp (Int.castRingHom ℂ)`,
`((legendreCurve lam).frobeniusTrace : ℂ) = -(φ (-1)) * (Fintype.card F : ℂ) * greene2F1 φ φ 1 lam`.
-/
theorem legendreCurve_frobeniusTrace_eq_greene2F1 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    let φ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
    ((legendreCurve lam).frobeniusTrace : ℂ) =
      -(φ (-1)) * (Fintype.card F : ℂ) * greene2F1 φ φ 1 lam := by
  classical
  intro φ
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1 : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    exact sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
  have hφ_apply : ∀ a : F, φ a = (quadraticChar F a : ℂ) := fun _ ↦ by
    simp [φ, MulChar.ringHomComp]
  have hφ_neg1_sq : φ (-1) * φ (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, MulChar.map_one]
  -- Step 1: expand `greene2F1 φ φ 1 lam` as a double sum over `x, y ∈ univ \ {0, 1}` using
  -- character orthogonality.
  set S : Finset F := Finset.univ \ {0, 1}
  have hgreene : (Fintype.card F : ℂ) * greene2F1 φ φ 1 lam =
      ∑ x ∈ S, ∑ y ∈ S,
        if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 then φ (x * y) else 0 := by
    rw [greene2F1_def]
    have hterm : ∀ χ : MulChar F ℂ,
        greeneBinom (φ * χ) χ * greeneBinom (φ * χ) (1 * χ) * χ lam =
          ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ S, ∑ y ∈ S,
              φ (x * y) * χ (x * y * lam * ((1 - x) * (1 - y))⁻¹) := by
      intro χ
      rw [one_mul, greeneBinom_def, jacobiSum_eq_sum_sdiff]
      have hχ_neg1 : χ (-1) * χ (-1) = 1 := by
        rw [← map_mul, neg_mul_neg, one_mul, MulChar.map_one]
      have hcoef : (χ (-1) / (Fintype.card F : ℂ)) * (χ (-1) / (Fintype.card F : ℂ)) =
          ((Fintype.card F : ℂ) ^ 2)⁻¹ := by
        field_simp [hq0]
        linear_combination hχ_neg1
      calc (χ (-1) / (Fintype.card F : ℂ)) * (∑ x ∈ S, (φ * χ) x * χ⁻¹ (1 - x)) *
            ((χ (-1) / (Fintype.card F : ℂ)) * (∑ y ∈ S, (φ * χ) y * χ⁻¹ (1 - y))) * χ lam
          = ((χ (-1) / (Fintype.card F : ℂ)) * (χ (-1) / (Fintype.card F : ℂ))) *
            ((∑ x ∈ S, (φ * χ) x * χ⁻¹ (1 - x)) * (∑ y ∈ S, (φ * χ) y * χ⁻¹ (1 - y)) *
              χ lam) := by ring
        _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ S, ∑ y ∈ S,
              ((φ * χ) x * χ⁻¹ (1 - x)) * ((φ * χ) y * χ⁻¹ (1 - y)) * χ lam := by
            rw [hcoef, Finset.sum_mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ S, ∑ y ∈ S,
              φ (x * y) * χ (x * y * lam * ((1 - x) * (1 - y))⁻¹) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [MulChar.mul_apply, MulChar.inv_apply', map_mul, mul_inv]
            ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    -- Swap sums: `∑ χ, ∑ x ∈ S, ∑ y ∈ S, ... = ∑ x ∈ S, ∑ y ∈ S, φ (x * y) * ∑ χ, χ (...)`.
    have hswap : (∑ χ : MulChar F ℂ, ∑ x ∈ S, ∑ y ∈ S,
          φ (x * y) * χ (x * y * lam * ((1 - x) * (1 - y))⁻¹)) =
        ∑ x ∈ S, ∑ y ∈ S,
          φ (x * y) * (∑ χ : MulChar F ℂ, χ (x * y * lam * ((1 - x) * (1 - y))⁻¹)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_mulChar_complex_eq_ite]
    set D : ℂ := ∑ x ∈ S, ∑ y ∈ S,
      if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 then φ (x * y) else 0
    have hpull : (∑ x ∈ S, ∑ y ∈ S,
          φ (x * y) * (if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1
            then (Fintype.card F : ℂ) - 1 else 0)) =
        ((Fintype.card F : ℂ) - 1) * D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hpull]
    have hscal : (Fintype.card F : ℂ) *
        ((Fintype.card F : ℂ) / ((Fintype.card F : ℂ) - 1) *
          (((Fintype.card F : ℂ) ^ 2)⁻¹ * (((Fintype.card F : ℂ) - 1) * D))) = D := by
      field_simp [hq0, hq1]
    exact hscal
  -- Step 2: evaluate the inner sum over `y ∈ S` for each `x ∈ S`.
  have h1lam : (1 : F) - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  let S' : Finset F := S.erase (1 - lam)⁻¹
  have hinner : ∑ x ∈ S, ∑ y ∈ S,
        (if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 then φ (x * y) else 0) =
      ∑ x ∈ S', φ (x * ((1 - x) / (1 - (1 - lam) * x))) := by
    have hS_ne : ∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 := by
      intro u hu
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hu
      exact hu
    have hinner_x : ∀ x ∈ S,
        (∑ y ∈ S, if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 then φ (x * y) else 0) =
          if x = (1 - lam)⁻¹ then 0 else φ (x * ((1 - x) / (1 - (1 - lam) * x))) := by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hS_ne x hx
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
      by_cases hxl : x = (1 - lam)⁻¹
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxl h]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨hy0, hy1⟩ := hS_ne y hy
        have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
        have hne : x * y * lam * ((1 - x) * (1 - y))⁻¹ ≠ 1 := by
          intro heq
          have hmul : x * y * lam = (1 - x) * (1 - y) := by
            have hd : (1 - x) * (1 - y) ≠ 0 := mul_ne_zero h1x h1y
            rwa [mul_inv_eq_one₀ hd] at heq
          have hlin : y * (1 - (1 - lam) * x) = 1 - x := by linear_combination hmul
          have hzero : 1 - (1 - lam) * x = 0 := by
            rw [hxl, mul_inv_cancel₀ h1lam, sub_self]
          rw [hzero, mul_zero] at hlin
          exact h1x hlin.symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxl]
        have hden : 1 - (1 - lam) * x ≠ 0 := by
          intro hzero
          have hmul : (1 - lam) * x = 1 := sub_eq_zero.mp hzero |>.symm
          exact hxl (eq_inv_of_mul_eq_one_right hmul)
        set y₀ : F := (1 - x) / (1 - (1 - lam) * x)
        have hy₀0 : y₀ ≠ 0 := div_ne_zero h1x hden
        have hy₀1 : y₀ ≠ 1 := by
          intro hy1
          have h1' : 1 - x = 1 - (1 - lam) * x := (div_eq_one_iff_eq hden).mp hy1
          have h2' : lam * x = 0 := by linear_combination -h1'
          rcases mul_eq_zero.mp h2' with h | h
          · exact h0 h
          · exact hx0 h
        have hy₀S : y₀ ∈ S := by
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          exact ⟨hy₀0, hy₀1⟩
        have hcond : ∀ y ∈ S, x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 ↔ y = y₀ := by
          intro y hy
          obtain ⟨hy0, hy1⟩ := hS_ne y hy
          have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
          have hd : (1 - x) * (1 - y) ≠ 0 := mul_ne_zero h1x h1y
          rw [mul_inv_eq_one₀ hd]
          constructor
          · intro heq
            have hlin : y * (1 - (1 - lam) * x) = 1 - x := by linear_combination heq
            exact (eq_div_iff hden).mpr hlin
          · intro hy_eq
            have hlin : y * (1 - (1 - lam) * x) = 1 - x := (eq_div_iff hden).mp hy_eq
            linear_combination hlin
        calc ∑ y ∈ S, (if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 then φ (x * y) else 0)
            = ∑ y ∈ S, (if y = y₀ then φ (x * y) else 0) := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              rw [if_congr (hcond y hy) rfl rfl]
          _ = φ (x * y₀) := by simp [hy₀S]
    calc ∑ x ∈ S, ∑ y ∈ S,
          (if x * y * lam * ((1 - x) * (1 - y))⁻¹ = 1 then φ (x * y) else 0)
        = ∑ x ∈ S, (if x = (1 - lam)⁻¹ then 0
            else φ (x * ((1 - x) / (1 - (1 - lam) * x)))) :=
          Finset.sum_congr rfl hinner_x
      _ = ∑ x ∈ S', φ (x * ((1 - x) / (1 - (1 - lam) * x))) := by
          by_cases hmem : (1 - lam)⁻¹ ∈ S
          · rw [← Finset.add_sum_erase S _ hmem]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
          · have hS' : S' = S := Finset.erase_eq_of_notMem hmem
            rw [hS']
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx) hmem
  -- Step 3: substitute `s = -(1 - x) / x`, a bijection between `S'` and `T = univ \ {0, 1, lam}`.
  let T : Finset F := Finset.univ \ {0, 1, lam}
  have hS'_mem : ∀ x ∈ S', x ≠ 0 ∧ x ≠ 1 ∧ x ≠ (1 - lam)⁻¹ := by
    intro x hx
    have hne : x ≠ (1 - lam)⁻¹ := Finset.ne_of_mem_erase hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hxS
    exact ⟨hxS.1, hxS.2, hne⟩
  have hT_mem : ∀ s ∈ T, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ lam := by
    intro s hs
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hs
    exact ⟨hs.1, hs.2.1, hs.2.2⟩
  have hbij : ∑ x ∈ S', φ (x * ((1 - x) / (1 - (1 - lam) * x))) =
      ∑ s ∈ T, φ (-1) * φ (s * (s - 1) * (s - lam)) := by
    refine Finset.sum_bij (fun x _ ↦ -(1 - x) / x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx0, hx1, hxl⟩ := hS'_mem x hx
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      refine ⟨?_, ?_, ?_⟩
      · exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hx1.symm)) hx0
      · intro h
        have h1' : -(1 - x) = x := (div_eq_one_iff_eq hx0).mp h
        have : (1 : F) = 0 := by linear_combination -h1'
        exact one_ne_zero this
      · intro h
        have h1' : -(1 - x) = lam * x := (div_eq_iff hx0).mp h
        have h2' : (1 - lam) * x = 1 := by linear_combination h1'
        exact hxl (eq_inv_of_mul_eq_one_right h2')
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁0, -, -⟩ := hS'_mem x₁ hx₁
      obtain ⟨hx₂0, -, -⟩ := hS'_mem x₂ hx₂
      field_simp [hx₁0, hx₂0] at heq
      linear_combination heq
    · intro s hs
      obtain ⟨hs0, hs1, hsl⟩ := hT_mem s hs
      have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      refine ⟨(1 - s)⁻¹, ?_, ?_⟩
      · apply Finset.mem_erase.mpr
        refine ⟨?_, ?_⟩
        · intro heq
          have : 1 - s = 1 - lam := inv_injective heq
          exact hsl (by linear_combination -this)
        · simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          refine ⟨inv_ne_zero h1s, ?_⟩
          intro heq
          have : 1 - s = 1 := inv_eq_one.mp heq
          exact hs0 (by linear_combination -this)
      · field_simp [h1s]
        ring
    · intro x hx
      obtain ⟨hx0, hx1, hxl⟩ := hS'_mem x hx
      have hden : 1 - (1 - lam) * x ≠ 0 := by
        intro hzero
        have hmul : (1 - lam) * x = 1 := sub_eq_zero.mp hzero |>.symm
        exact hxl (eq_inv_of_mul_eq_one_right hmul)
      set s : F := -(1 - x) / x
      have hs_alg : x * ((1 - x) / (1 - (1 - lam) * x)) *
          ((1 - (1 - lam) * x) / x ^ 2) ^ 2 = -1 * (s * (s - 1) * (s - lam)) := by
        dsimp only [s]
        field_simp [hx0, hden]
        ring
      have hsq_ne : (1 - (1 - lam) * x) / x ^ 2 ≠ 0 :=
        div_ne_zero hden (pow_ne_zero 2 hx0)
      have hφ_sq : φ (((1 - (1 - lam) * x) / x ^ 2) ^ 2) = 1 := by
        rw [hφ_apply, quadraticChar_sq_one' hsq_ne, Int.cast_one]
      calc φ (x * ((1 - x) / (1 - (1 - lam) * x)))
          = φ (x * ((1 - x) / (1 - (1 - lam) * x))) *
              φ (((1 - (1 - lam) * x) / x ^ 2) ^ 2) := by rw [hφ_sq, mul_one]
        _ = φ (x * ((1 - x) / (1 - (1 - lam) * x)) *
              ((1 - (1 - lam) * x) / x ^ 2) ^ 2) := (map_mul φ _ _).symm
        _ = φ (-1 * (s * (s - 1) * (s - lam))) := by rw [hs_alg]
        _ = φ (-1) * φ (s * (s - 1) * (s - lam)) := map_mul φ _ _
  -- Step 4: extend sum from `T = univ \ {0, 1, lam}` to all `s : F` (the excluded points give `0`).
  have hfull : ∑ s ∈ T, φ (s * (s - 1) * (s - lam)) =
      ∑ s : F, φ (s * (s - 1) * (s - lam)) := by
    have hsub : ({0, 1, lam} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ s ∈ ({0, 1, lam} : Finset F), φ (s * (s - 1) * (s - lam)) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp [MulChar.map_zero]
    rw [hzero, add_zero]
  have hsum_all : (Fintype.card F : ℂ) * greene2F1 φ φ 1 lam =
      φ (-1) * ∑ s : F, φ (s * (s - 1) * (s - lam)) := by
    rw [hgreene, hinner, hbij, ← Finset.mul_sum, hfull]
  -- Step 5: combine with `legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar`.
  rw [legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hF lam]
  push_cast
  have htrace_c : -(∑ x : F, (quadraticChar F (x * (x - 1) * (x - lam)) : ℂ)) =
      -(∑ s : F, φ (s * (s - 1) * (s - lam))) :=
    congrArg Neg.neg (Finset.sum_congr rfl fun s _ ↦ (hφ_apply _).symm)
  rw [htrace_c, mul_assoc, hsum_all]
  linear_combination (∑ s : F, φ (s * (s - 1) * (s - lam))) * hφ_neg1_sq

/-- Specialization of `legendreCurve_frobeniusTrace_eq_greene2F1` when `q ≡ 3 (mod 4)`:
since `φ (-1) = -1`, `((legendreCurve lam).frobeniusTrace : ℂ) = q * greene2F1 φ φ 1 lam`. -/
theorem legendreCurve_frobeniusTrace_eq_greene2F1_of_card_mod_four {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 3) {lam : F} (h0 : lam ≠ 0)
    (h1 : lam ≠ 1) :
    let φ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
    ((legendreCurve lam).frobeniusTrace : ℂ) =
      (Fintype.card F : ℂ) * greene2F1 φ φ 1 lam := by
  intro φ
  have hnsq : ¬ IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hF : ringChar F ≠ 2 := by
    intro hchar
    apply h2
    have hnat : ((ringChar F : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
    rw [hchar] at hnat
    simpa using hnat
  have hφ_neg1 : φ (-1) = -1 := by
    have : φ (-1) = (quadraticChar F (-1) : ℂ) := by simp [φ, MulChar.ringHomComp]
    rw [this, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
    norm_num
  have hmain := legendreCurve_frobeniusTrace_eq_greene2F1 hF h0 h1
  dsimp only at hmain
  rw [hmain, hφ_neg1]
  ring

end Papers.arxiv_2302_10387

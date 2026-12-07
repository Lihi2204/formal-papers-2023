module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.PuiseuxRoot
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tropical Semiring, Puiseux Bridges, and Order of Exceptional Points

This module formalizes the foundational algebraic structures and exceptional-point definitions of
`arXiv:2301.13485v3` under standard Lean axioms:

1. **Min-plus tropical semiring arithmetic** (`MinTropical (WithTop ℝ)`): tropical addition `min`,
   tropical multiplication `+`, commutativity, associativity, distributivity, additive identity `∞`
   and multiplicative identity `0`, tropical division as classical subtraction, and absence of
   nontrivial additive inverses.
2. **Canonical Puiseux and bivariate polynomial bridges**:
   - `polyToPuiseux : ℂ[X] →ₐ[ℂ] TauCeti.puiseuxField ℂ` embedding complex polynomials in the
     perturbation parameter `ν` into `ℂ{{ν}}`, with `addVal_polyToPuiseux_of_ne_zero` identifying
     the Puiseux valuation with `Polynomial.natTrailingDegree`.
   - `puiseuxCharpoly` mapping `H : Matrix (Fin N) (Fin N) ℂ[X]` to its characteristic polynomial
     in `(TauCeti.puiseuxField ℂ)[X]`.
   - `bivarToMvPoly : (ℂ[X])[X] →ₐ[ℂ] MvPolynomial (Fin 2) ℂ` and `mvCharpoly` mapping `p(ν, λ)`
     to `ℂ[X_0, X_1]` for Newton polygon and amoeba analysis.
3. **Order of exceptional points and degenerate points**:
   - `IsNontrivialPuiseuxRoot`, `HasNontrivialPuiseuxRoot`, `IsDegeneratePoint`,
     `nontrivialRootValFinset`, and `exceptionalPointOrder`.

## Main declarations

* `Papers.arxiv_2301_13485.tropical_add_eq_min`,
  `Papers.arxiv_2301_13485.tropical_mul_eq_add`,
  `Papers.arxiv_2301_13485.tropical_semiring_identities`,
  `Papers.arxiv_2301_13485.tropical_no_additive_inverse`
* `Papers.arxiv_2301_13485.polyToPuiseux`,
  `Papers.arxiv_2301_13485.addVal_polyToPuiseux_of_ne_zero`
* `Papers.arxiv_2301_13485.puiseuxCharpoly`,
  `Papers.arxiv_2301_13485.bivarToMvPoly`,
  `Papers.arxiv_2301_13485.mvCharpoly`
* `Papers.arxiv_2301_13485.IsNontrivialPuiseuxRoot`,
  `Papers.arxiv_2301_13485.HasNontrivialPuiseuxRoot`,
  `Papers.arxiv_2301_13485.IsDegeneratePoint`,
  `Papers.arxiv_2301_13485.nontrivialRootValFinset`,
  `Papers.arxiv_2301_13485.exceptionalPointOrder`

## Source correspondence

* `main.tex` (`arXiv:2301.13485v3`):
  * Lines 83–90 and 299–318: min-plus tropical semiring identities (`tropical_add_eq_min`,
    `tropical_mul_eq_add`, `tropical_semiring_identities`, `tropical_no_additive_inverse`).
  * Lines 92–97 and 112–119: Puiseux embedding and definition of exceptional point order and
    degenerate points (`polyToPuiseux`, `addVal_polyToPuiseux_of_ne_zero`, `puiseuxCharpoly`,
    `IsNontrivialPuiseuxRoot`, `HasNontrivialPuiseuxRoot`, `IsDegeneratePoint`,
    `nontrivialRootValFinset`, `exceptionalPointOrder`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Matrix

/-! ### Min-plus tropical semiring arithmetic -/

/-- Tropical addition on `MinTropical (WithTop ℝ)` evaluates on finite reals `x, y : ℝ` as
`min x y`. -/
theorem tropical_add_eq_min (x y : ℝ) :
    MinTropical.trop ((x : WithTop ℝ)) + MinTropical.trop ((y : WithTop ℝ)) =
      MinTropical.trop ((min x y : ℝ) : WithTop ℝ) := by
  rw [← MinTropical.withTopOrderIso_apply, ← MinTropical.withTopOrderIso_apply,
    ← MinTropical.withTopOrderIso_min]
  rfl

/-- Tropical multiplication on `MinTropical (WithTop ℝ)` evaluates on finite reals `x, y : ℝ` as
`x + y`. -/
theorem tropical_mul_eq_add (x y : ℝ) :
    MinTropical.trop ((x : WithTop ℝ)) * MinTropical.trop ((y : WithTop ℝ)) =
      MinTropical.trop ((x + y : ℝ) : WithTop ℝ) := by
  rw [← MinTropical.withTopOrderIso_apply, ← MinTropical.withTopOrderIso_apply,
    ← MinTropical.withTopOrderIso_add, WithTop.coe_add]
  rfl

/-- Commutativity, associativity, distributivity, identity laws (`x ⊕ ∞ = x` and `x ⊙ 0 = x`), and
tropical division (`x ⊘ y = x - y`) on `MinTropical (WithTop ℝ)`. -/
theorem tropical_semiring_identities (x y z : MinTropical (WithTop ℝ)) (a b : ℝ) :
    x + y = y + x ∧
      x * y = y * x ∧
      x * (y + z) = x * y + x * z ∧
      x + (0 : MinTropical (WithTop ℝ)) = x ∧
      x * (1 : MinTropical (WithTop ℝ)) = x ∧
      MinTropical.trop (⊤ : WithTop ℝ) = 0 ∧
      MinTropical.trop ((0 : ℝ) : WithTop ℝ) = 1 ∧
      MinTropical.trop ((a : WithTop ℝ)) / MinTropical.trop ((b : WithTop ℝ)) =
        MinTropical.trop ((a - b : ℝ) : WithTop ℝ) :=
  ⟨add_comm x y, mul_comm x y, left_distrib x y z, add_zero x, mul_one x,
    MinTropical.withTopOrderIso_top, MinTropical.withTopOrderIso_zero,
    MinTropical.div_trop_coe a b⟩

/-- No nonzero element of the min-plus tropical semiring `MinTropical (WithTop ℝ)` admits a
tropical additive inverse. -/
theorem tropical_no_additive_inverse {x : MinTropical (WithTop ℝ)} (hx : x ≠ 0) :
    ¬ ∃ y : MinTropical (WithTop ℝ), x + y = 0 := by
  rintro ⟨y, hxy⟩
  exact hx ((IdempotentSemiring.add_eq_zero_iff.mp hxy).1)

/-! ### Canonical embedding of `ℂ[ν]` and matrix characteristic polynomials into Puiseux series -/

/-- The canonical `ℂ`-algebra embedding `ℂ[ν] →ₐ[ℂ] ℂ{{ν}}` sending the perturbation variable `X`
to the degree-`1` Puiseux monomial `TauCeti.puiseuxField.single ℂ 1 1`. -/
noncomputable def polyToPuiseux : ℂ[X] →ₐ[ℂ] TauCeti.puiseuxField ℂ :=
  Polynomial.aeval (TauCeti.puiseuxField.single ℂ 1 1)

/-- Definitional formula for `polyToPuiseux`. -/
theorem polyToPuiseux_def :
    polyToPuiseux = Polynomial.aeval (TauCeti.puiseuxField.single ℂ 1 1) := by rfl

@[simp]
theorem polyToPuiseux_X : polyToPuiseux Polynomial.X = TauCeti.puiseuxField.single ℂ 1 1 := by
  rw [polyToPuiseux_def, Polynomial.aeval_X]

@[simp]
theorem polyToPuiseux_C (c : ℂ) :
    polyToPuiseux (Polynomial.C c) = algebraMap ℂ (TauCeti.puiseuxField ℂ) c := by
  rw [polyToPuiseux_def, Polynomial.aeval_C]

theorem polyToPuiseux_monomial (n : ℕ) (c : ℂ) :
    polyToPuiseux (Polynomial.monomial n c) = TauCeti.puiseuxField.single ℂ (n : ℚ) c := by
  rw [polyToPuiseux_def, Polynomial.aeval_monomial, TauCeti.puiseuxField.single_pow, mul_one,
    TauCeti.puiseuxField.algebraMap_mul_single, one_pow, mul_one]

/-- `polyToPuiseux` is injective: viewing `ℂ[ν]` inside `ℂ{{ν}}` loses no information. -/
theorem polyToPuiseux_injective : Function.Injective polyToPuiseux := by
  refine injective_iff_map_eq_zero _ |>.mpr fun f hf ↦ ?_
  ext n
  rw [Polynomial.coeff_zero]
  have hsum : polyToPuiseux f =
      ∑ i ∈ f.support, TauCeti.puiseuxField.single ℂ (i : ℚ) (f.coeff i) := by
    conv_lhs => rw [f.as_sum_support]
    simp_rw [map_sum, polyToPuiseux_monomial]
  rw [hsum] at hf
  have hcoe : ((∑ i ∈ f.support, TauCeti.puiseuxField.single ℂ (i : ℚ) (f.coeff i) :
      TauCeti.puiseuxField ℂ) : HahnSeries ℚ ℂ) = 0 := by
    rw [hf, ZeroMemClass.coe_zero]
  push_cast at hcoe
  have hcoeff := congrArg (fun s : HahnSeries ℚ ℂ ↦ s.coeff (n : ℚ)) hcoe
  simp only [HahnSeries.coeff_sum, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single,
    HahnSeries.coeff_zero] at hcoeff
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n] at hcoeff
    · simpa using hcoeff
    · intro b _ hbn; split_ifs with h <;> [exact absurd (Nat.cast_inj.mp h.symm) hbn; rfl]
    · intro hnot; exact absurd hn hnot
  · exact Polynomial.notMem_support_iff.mp hn

@[simp]
theorem polyToPuiseux_eq_zero_iff {f : ℂ[X]} : polyToPuiseux f = 0 ↔ f = 0 :=
  map_eq_zero_iff polyToPuiseux polyToPuiseux_injective

theorem addVal_polyToPuiseux_zero :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux 0) = ⊤ := by
  simp

/-- The standard Puiseux valuation of any nonzero polynomial `f ∈ ℂ[ν]` equals its trailing degree
`(f.natTrailingDegree : ℚ)`, i.e., the lowest exponent of `ν` appearing with nonzero
coefficient. -/
theorem addVal_polyToPuiseux_of_ne_zero {f : ℂ[X]} (hf : f ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux f) = (f.natTrailingDegree : ℚ) := by
  have hsum : polyToPuiseux f =
      ∑ i ∈ f.support, TauCeti.puiseuxField.single ℂ (i : ℚ) (f.coeff i) := by
    conv_lhs => rw [f.as_sum_support]
    simp_rw [map_sum, polyToPuiseux_monomial]
  rw [hsum]
  set i₀ := f.natTrailingDegree
  have hi₀_mem : i₀ ∈ f.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.trailingCoeff_ne_zero.mpr hf)
  have hval_term : ∀ i ∈ f.support,
      TauCeti.puiseuxField.addVal ℂ (TauCeti.puiseuxField.single ℂ (i : ℚ) (f.coeff i)) =
        ((i : ℚ) : WithTop ℚ) := fun i hi ↦
    TauCeti.puiseuxField.addVal_single (i : ℚ) (Polynomial.mem_support_iff.mp hi)
  rw [AddValuation.map_sum_eq_of_lt (TauCeti.puiseuxField.addVal ℂ) hi₀_mem]
  · exact hval_term i₀ hi₀_mem
  · intro i hi hne
    rw [hval_term i₀ hi₀_mem, hval_term i hi]
    exact WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero
        (Polynomial.mem_support_iff.mp hi)) hne.symm))

/-- Valuation of a nonzero constant polynomial `C c` (`c ≠ 0`) under `polyToPuiseux` is `0`. -/
theorem addVal_polyToPuiseux_C_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux (Polynomial.C c)) = 0 := by
  rw [addVal_polyToPuiseux_of_ne_zero (Polynomial.C_ne_zero.mpr hc),
    Polynomial.natTrailingDegree_C, Nat.cast_zero, WithTop.coe_zero]

/-- If `f(0) ≠ 0`, then `polyToPuiseux f` has Puiseux valuation `0`. -/
theorem addVal_polyToPuiseux_eq_zero_of_coeff_zero_ne_zero {f : ℂ[X]} (hf0 : f.coeff 0 ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux f) = 0 := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have h0 : f.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hf0)
  rw [addVal_polyToPuiseux_of_ne_zero hf, h0, Nat.cast_zero, WithTop.coe_zero]

/-- If `f.coeff 0 = 0` and `f.coeff 1 ≠ 0`, then `polyToPuiseux f` has Puiseux valuation `1`. -/
theorem addVal_polyToPuiseux_eq_one_of_coeff {f : ℂ[X]} (hf0 : f.coeff 0 = 0)
    (hf1 : f.coeff 1 ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux f) = 1 := by
  have hf : f ≠ 0 := fun h ↦ hf1 (by simp [h])
  have hle : f.natTrailingDegree ≤ 1 := Polynomial.natTrailingDegree_le_of_ne_zero hf1
  have hne0 : f.natTrailingDegree ≠ 0 := fun h0 ↦
    Polynomial.trailingCoeff_ne_zero.mpr hf (by simpa [Polynomial.trailingCoeff, h0])
  have h1 : f.natTrailingDegree = 1 := by omega
  rw [addVal_polyToPuiseux_of_ne_zero hf, h1, Nat.cast_one, WithTop.coe_one]

/-- If `f.coeff 0 = 0`, `f.coeff 1 = 0`, and `f.coeff 2 ≠ 0`, then `polyToPuiseux f` has Puiseux
valuation `2`. -/
theorem addVal_polyToPuiseux_eq_two_of_coeff {f : ℂ[X]} (hf0 : f.coeff 0 = 0)
    (hf1 : f.coeff 1 = 0) (hf2 : f.coeff 2 ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux f) = 2 := by
  have hf : f ≠ 0 := fun h ↦ hf2 (by simp [h])
  have hle : f.natTrailingDegree ≤ 2 := Polynomial.natTrailingDegree_le_of_ne_zero hf2
  have htr : f.coeff f.natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_ne_zero.mpr hf
  have hne0 : f.natTrailingDegree ≠ 0 := fun h ↦ htr (h ▸ hf0)
  have hne1 : f.natTrailingDegree ≠ 1 := fun h ↦ htr (h ▸ hf1)
  have h2 : f.natTrailingDegree = 2 := by omega
  rw [addVal_polyToPuiseux_of_ne_zero hf, h2, Nat.cast_ofNat]
  rfl

/-- Characteristic polynomial of a one-parameter complex polynomial matrix `H(ν)`, regarded as a
univariate polynomial in `λ` over the Puiseux series field `ℂ{{ν}}`. -/
noncomputable def puiseuxCharpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    (TauCeti.puiseuxField ℂ)[X] :=
  H.charpoly.map (polyToPuiseux : ℂ[X] →+* TauCeti.puiseuxField ℂ)

/-- Definitional formula for `puiseuxCharpoly`. -/
theorem puiseuxCharpoly_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    puiseuxCharpoly H = H.charpoly.map (polyToPuiseux : ℂ[X] →+* TauCeti.puiseuxField ℂ) := by rfl

@[simp]
theorem coeff_puiseuxCharpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) (i : ℕ) :
    (puiseuxCharpoly H).coeff i = polyToPuiseux (H.charpoly.coeff i) := by
  rw [puiseuxCharpoly_def, Polynomial.coeff_map]; rfl

/-- `puiseuxCharpoly H` coincides with the characteristic polynomial of `H` after mapping entries
into `ℂ{{ν}}`. -/
theorem puiseuxCharpoly_eq_charpoly_map {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    puiseuxCharpoly H = (H.map (polyToPuiseux : ℂ[X] →+* TauCeti.puiseuxField ℂ)).charpoly := by
  rw [puiseuxCharpoly_def, Matrix.charpoly_map]

/-- `puiseuxCharpoly H` is monic of degree `N`, hence always nonzero. -/
theorem monic_puiseuxCharpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    (puiseuxCharpoly H).Monic := by
  rw [puiseuxCharpoly_def]
  exact (Matrix.charpoly_monic H).map _

theorem puiseuxCharpoly_ne_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    puiseuxCharpoly H ≠ 0 :=
  (monic_puiseuxCharpoly H).ne_zero

@[simp]
theorem natDegree_puiseuxCharpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    (puiseuxCharpoly H).natDegree = N := by
  rw [puiseuxCharpoly_eq_charpoly_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-! ### Canonical bridge from `(ℂ[ν])[λ]` to bivariate `MvPolynomial (Fin 2) ℂ` -/

/-- Canonical `ℂ`-algebra homomorphism `(ℂ[ν])[λ] →ₐ[ℂ] ℂ[X_0, X_1]` sending `ν` to `X 0` and
`λ` to `X 1`. -/
noncomputable def bivarToMvPoly : (ℂ[X])[X] →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  { toRingHom := Polynomial.eval₂RingHom
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).toRingHom
      (MvPolynomial.X (1 : Fin 2))
    commutes' := fun c ↦ by simp }

/-- Definitional formula for `bivarToMvPoly`. -/
theorem bivarToMvPoly_def (p : (ℂ[X])[X]) :
    bivarToMvPoly p = Polynomial.eval₂
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).toRingHom
      (MvPolynomial.X (1 : Fin 2)) p := by rfl

@[simp]
theorem bivarToMvPoly_X : bivarToMvPoly Polynomial.X = MvPolynomial.X 1 := by
  simp [bivarToMvPoly_def]

@[simp]
theorem bivarToMvPoly_C (f : ℂ[X]) :
    bivarToMvPoly (Polynomial.C f) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f := by
  simp [bivarToMvPoly_def]

/-- Exact monomial coefficient formula for `bivarToMvPoly`: the coefficient of `X_0^η X_1^ζ` in
`bivarToMvPoly p` equals `(p.coeff ζ).coeff η`. -/
@[simp]
theorem coeff_bivarToMvPoly (p : (ℂ[X])[X]) (u : Fin 2 →₀ ℕ) :
    (bivarToMvPoly p).coeff u = (p.coeff (u 1)).coeff (u 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m f =>
    simp only [bivarToMvPoly_def, Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    induction f using Polynomial.induction_on' with
    | add g h hg hh =>
      simp [map_add, add_mul, hg, hh, Polynomial.coeff_monomial]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      change (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ k *
        MvPolynomial.X (1 : Fin 2) ^ m).coeff u = _
      have hmon : MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ k *
          MvPolynomial.X (1 : Fin 2) ^ m =
          MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 m) c := by
        rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial]
      have heq : (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) m = u) ↔
          (m = u 1 ∧ k = u 0) := by
        rw [Finsupp.ext_iff, Fin.forall_fin_two]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Fin.isValue, ne_eq, zero_ne_one,
          not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add]
        exact and_comm
      split_ifs with h
      · rcases heq.mp h with ⟨rfl, rfl⟩
        simp
      · by_cases hm : m = u 1
        · have hk : k ≠ u 0 := fun hk0 ↦ h (heq.mpr ⟨hm, hk0⟩)
          simp [Polynomial.coeff_monomial, hm, hk]
        · simp [Polynomial.coeff_monomial, hm]

/-- `bivarToMvPoly` is injective. -/
theorem bivarToMvPoly_injective : Function.Injective bivarToMvPoly := by
  intro p q hpq
  ext j i
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have hu0 : u 0 = i := by simp [u]
  have hu1 : u 1 = j := by simp [u]
  have hc := congrArg (fun F : MvPolynomial (Fin 2) ℂ ↦ F.coeff u) hpq
  simpa [coeff_bivarToMvPoly, hu0, hu1] using hc

@[simp]
theorem bivarToMvPoly_eq_zero_iff {p : (ℂ[X])[X]} : bivarToMvPoly p = 0 ↔ p = 0 :=
  map_eq_zero_iff bivarToMvPoly bivarToMvPoly_injective

/-- Bivariate characteristic polynomial `p(ν, λ) ∈ ℂ[X_0, X_1]` of `H(ν)`. -/
noncomputable def mvCharpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    MvPolynomial (Fin 2) ℂ :=
  bivarToMvPoly H.charpoly

theorem mvCharpoly_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    mvCharpoly H = bivarToMvPoly H.charpoly := by rfl

theorem mvCharpoly_ne_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    mvCharpoly H ≠ 0 := by
  rw [mvCharpoly_def, ne_eq, bivarToMvPoly_eq_zero_iff]
  exact (Matrix.charpoly_monic H).ne_zero

/-! ### Order of exceptional points and degenerate points -/

/-- A Puiseux series `s ∈ ℂ{{ν}}` is a nontrivial Puiseux series root of `p ∈ ℂ{{ν}}[λ]` if
`s ≠ 0`, `p(s) = 0`, and the least exponent (valuation) of `s` is nonzero. -/
def IsNontrivialPuiseuxRoot (p : (TauCeti.puiseuxField ℂ)[X])
    (s : TauCeti.puiseuxField ℂ) : Prop :=
  s ≠ 0 ∧ p.IsRoot s ∧ TauCeti.puiseuxField.addVal ℂ s ≠ 0

theorem isNontrivialPuiseuxRoot_def (p : (TauCeti.puiseuxField ℂ)[X])
    (s : TauCeti.puiseuxField ℂ) :
    IsNontrivialPuiseuxRoot p s =
      (s ≠ 0 ∧ p.IsRoot s ∧ TauCeti.puiseuxField.addVal ℂ s ≠ 0) := by rfl

@[simp]
theorem isNontrivialPuiseuxRoot_iff {p : (TauCeti.puiseuxField ℂ)[X]}
    {s : TauCeti.puiseuxField ℂ} :
    IsNontrivialPuiseuxRoot p s ↔
      s ≠ 0 ∧ p.IsRoot s ∧ TauCeti.puiseuxField.addVal ℂ s ≠ 0 := by rfl

/-- `p ∈ ℂ{{ν}}[λ]` has a nontrivial Puiseux series root at `ν = 0`. -/
def HasNontrivialPuiseuxRoot (p : (TauCeti.puiseuxField ℂ)[X]) : Prop :=
  ∃ s : TauCeti.puiseuxField ℂ, IsNontrivialPuiseuxRoot p s

theorem hasNontrivialPuiseuxRoot_def (p : (TauCeti.puiseuxField ℂ)[X]) :
    HasNontrivialPuiseuxRoot p = ∃ s : TauCeti.puiseuxField ℂ, IsNontrivialPuiseuxRoot p s := by
  rfl

@[simp]
theorem hasNontrivialPuiseuxRoot_iff {p : (TauCeti.puiseuxField ℂ)[X]} :
    HasNontrivialPuiseuxRoot p ↔
      ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s ∧ TauCeti.puiseuxField.addVal ℂ s ≠ 0 := by
  rfl

/-- `ν = 0` is a degenerate point of `p ∈ ℂ{{ν}}[λ]` if `p` has at least one nonzero root and
every nonzero Puiseux root of `p` has least exponent `0`. -/
def IsDegeneratePoint (p : (TauCeti.puiseuxField ℂ)[X]) : Prop :=
  (∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s) ∧
    ∀ s : TauCeti.puiseuxField ℂ, s ≠ 0 → p.IsRoot s → TauCeti.puiseuxField.addVal ℂ s = 0

theorem isDegeneratePoint_def (p : (TauCeti.puiseuxField ℂ)[X]) :
    IsDegeneratePoint p =
      ((∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s) ∧
        ∀ s : TauCeti.puiseuxField ℂ, s ≠ 0 → p.IsRoot s →
          TauCeti.puiseuxField.addVal ℂ s = 0) := by rfl

@[simp]
theorem isDegeneratePoint_iff {p : (TauCeti.puiseuxField ℂ)[X]} :
    IsDegeneratePoint p ↔
      (∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s) ∧
        ∀ s : TauCeti.puiseuxField ℂ, s ≠ 0 → p.IsRoot s →
          TauCeti.puiseuxField.addVal ℂ s = 0 := by rfl

/-- Finite set of nonzero rational valuations (least exponents `m / n ∈ ℚ \ {0}`) of all
nontrivial Puiseux series roots of `p`. -/
noncomputable def nontrivialRootValFinset (p : (TauCeti.puiseuxField ℂ)[X]) : Finset ℚ :=
  (Polynomial.rootValuationFinset p).erase 0

theorem nontrivialRootValFinset_def (p : (TauCeti.puiseuxField ℂ)[X]) :
    nontrivialRootValFinset p = (Polynomial.rootValuationFinset p).erase 0 := by rfl

@[simp]
theorem mem_nontrivialRootValFinset_iff {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) (q : ℚ) :
    q ∈ nontrivialRootValFinset p ↔
      q ≠ 0 ∧ ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s ∧
        TauCeti.puiseuxField.addVal ℂ s = (q : WithTop ℚ) := by
  rw [nontrivialRootValFinset_def, Finset.mem_erase, Polynomial.mem_rootValuationFinset_iff hp]

theorem nontrivialRootValFinset_nonempty_iff {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) :
    (nontrivialRootValFinset p).Nonempty ↔ HasNontrivialPuiseuxRoot p := by
  constructor
  · rintro ⟨q, hq⟩
    rcases (mem_nontrivialRootValFinset_iff hp q).mp hq with ⟨hq0, s, hs0, hroot, hval⟩
    refine ⟨s, hs0, hroot, ?_⟩
    rw [hval]
    exact WithTop.coe_ne_zero.mpr hq0
  · rintro ⟨s, hs0, hroot, hval0⟩
    have htop : TauCeti.puiseuxField.addVal ℂ s ≠ ⊤ :=
      (AddValuation.ne_top_iff (TauCeti.puiseuxField.addVal ℂ)).mpr hs0
    lift TauCeti.puiseuxField.addVal ℂ s to ℚ using htop with q hq
    refine ⟨q, (mem_nontrivialRootValFinset_iff hp q).mpr ⟨?_, s, hs0, hroot, hq.symm⟩⟩
    exact fun hqz ↦ hval0 (by simp [hqz])

/-- The order of the exceptional point at `ν = 0` of `p ∈ ℂ{{ν}}[λ]`: the maximum reduced
denominator `n = q.den` (`|n| = n` since `q.den > 0`) as `q = m / n` varies over the least
exponents of all nontrivial Puiseux series roots of `p`. -/
noncomputable def exceptionalPointOrder (p : (TauCeti.puiseuxField ℂ)[X]) : ℕ :=
  (nontrivialRootValFinset p).sup Rat.den

theorem exceptionalPointOrder_def (p : (TauCeti.puiseuxField ℂ)[X]) :
    exceptionalPointOrder p = (nontrivialRootValFinset p).sup Rat.den := by rfl

/-- Guarded non-empty maximum form of `exceptionalPointOrder` when `p` has a nontrivial Puiseux
series root. -/
theorem exceptionalPointOrder_eq_sup' {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0)
    (h : HasNontrivialPuiseuxRoot p) :
    exceptionalPointOrder p =
      (nontrivialRootValFinset p).sup' ((nontrivialRootValFinset_nonempty_iff hp).mpr h)
        Rat.den := by
  rw [exceptionalPointOrder_def, Finset.sup'_eq_sup]

theorem exceptionalPointOrder_pos {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0)
    (h : HasNontrivialPuiseuxRoot p) :
    0 < exceptionalPointOrder p := by
  rcases (nontrivialRootValFinset_nonempty_iff hp).mpr h with ⟨q, hq⟩
  exact lt_of_lt_of_le q.den_pos (Finset.le_sup (f := Rat.den) hq)

end Papers.arxiv_2301_13485

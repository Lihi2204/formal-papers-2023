module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14736.LaguerrePoly
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.ZMod

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Div

/-!
# Weak Functional Equation for Mod-$p$ Generalized Laguerre Polynomials

Formalization (under standard Lean axioms) of the weak functional equation
`\eqref{eq:Laguerre_fe}` for the mod-$p$ generalized Laguerre polynomials `laguerreModPoly p α`,
both over an arbitrary `ZMod p`-algebra field `K` satisfying `1 - (α + β) ^ (p - 1) ≠ 0` and in
the canonical bivariate rational function field
`RatFunc2 p := FractionRing (MvPolynomial (Fin 2) (ZMod p))`, for Marina Avitabile and Sandro
Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*, `arXiv:2308.14736`.

## Main declarations

* `RatFunc2`: the bivariate rational function field `𝔽_p(α, β)` over `ZMod p`.
* `one_sub_add_pow_ne_zero`: nonvanishing of `1 - (α + β) ^ (p - 1)` in `RatFunc2 p`.
* `laguerreModPoly_weak_functional_eq_of_ne_zero`: weak functional equation
  `L_{p-1}^{(α)}(X) L_{p-1}^{(β)}(Y) ≡ L_{p-1}^{(α+β)}(X+Y) (c_0 + ∑_{i=1}^{p-1} c_i X^i Y^{p-i})`
  modulo `(X^p - (α^p - α), Y^p - (β^p - β))` over any field `K` with `1 - (α + β)^(p - 1) ≠ 0`.
* `laguerreModPoly_weak_functional_eq`: specialization of `\eqref{eq:Laguerre_fe}` to
  `𝔽_p(α, β)[X, Y]`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 2 (Equation (8), lines 325–331, citing `[Proposition 2]{AviMat:Laguerre}` and
    `[Theorem 1]{AviMat:gfpolylogs}`): weak functional equation for `L_{p-1}^{(α)}(X)` in
    `𝔽_p(α, β)[X, Y]` modulo `(X^p - (α^p - α), Y^p - (β^p - β))`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_14736

/-! ### Characteristic-$p$ and Euler Derivation Helpers -/

private lemma natCast_prime_eq_zero' {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] : (p : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) R) p, ZMod.natCast_self, map_zero]

private lemma add_pow_prime_of_algebra {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out x y
  rw [hr, natCast_prime_eq_zero' (p := p), zero_mul, zero_mul, zero_mul, add_zero]

private lemma neg_one_pow_prime_of_algebra {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] : (-1 : R) ^ p = -1 := by
  have ha := congrArg (algebraMap (ZMod p) R) (ZMod.pow_card (-1 : ZMod p))
  rwa [map_pow, map_neg, map_one] at ha

private lemma natCast_ne_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] {n : ℕ} (hn : ¬ p ∣ n) : (n : K) ≠ 0 := by
  rw [← map_natCast (algebraMap (ZMod p) K) n, map_ne_zero_iff _ (RingHom.injective _), Ne,
    ZMod.natCast_eq_zero_iff]
  exact hn

private noncomputable def eulerDeriv (K : Type*) [CommRing K] :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  MvPolynomial.mkDerivation K MvPolynomial.X

private lemma eulerDeriv_X {K : Type*} [CommRing K] (i : Fin 2) :
    eulerDeriv K (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.mkDerivation_X K MvPolynomial.X i

private lemma eulerDeriv_C {K : Type*} [CommRing K] (c : K) :
    eulerDeriv K (MvPolynomial.C c) = 0 :=
  MvPolynomial.derivation_C _ c

private lemma eulerDeriv_eq_pderiv {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    eulerDeriv K f =
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 f +
        MvPolynomial.X 1 * MvPolynomial.pderiv 1 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]; ring
  | mul_X f i hf =>
    simp only [Derivation.leibniz, eulerDeriv_X, MvPolynomial.pderiv_X, smul_eq_mul, hf]
    fin_cases i <;> simp <;> ring

private lemma eulerDeriv_monomial {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ) (r : K) :
    eulerDeriv K (MvPolynomial.monomial d r) =
      MvPolynomial.monomial d (((d 0 + d 1 : ℕ) : K) * r) := by
  rw [eulerDeriv_eq_pderiv, MvPolynomial.X_mul_pderiv_monomial,
    MvPolynomial.X_mul_pderiv_monomial, ← add_smul, MvPolynomial.smul_monomial, nsmul_eq_mul]

private lemma coeff_eulerDeriv {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K)
    (d : Fin 2 →₀ ℕ) :
    (eulerDeriv K f).coeff d = ((d 0 + d 1 : ℕ) : K) * f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [eulerDeriv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rw [mul_zero]
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg, mul_add]

private lemma eulerDeriv_aeval {K : Type*} [CommRing K] (u : MvPolynomial (Fin 2) K)
    (P : Polynomial K) :
    eulerDeriv K (Polynomial.aeval u P) =
      Polynomial.aeval u (Polynomial.derivative P) * eulerDeriv K u := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, eulerDeriv_C,
      Polynomial.derivative_C, map_zero, zero_mul]
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_mul]
  | monomial n a h =>
    have hderiv :
        Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (n + 1)) =
          Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X +
            Polynomial.C a * Polynomial.X ^ n := by
      rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    calc
      eulerDeriv K (Polynomial.aeval u (Polynomial.C a * Polynomial.X ^ (n + 1)))
          = eulerDeriv K (Polynomial.aeval u (Polynomial.C a * Polynomial.X ^ n) * u) := by
            rw [hmul, map_mul, Polynomial.aeval_X]
      _ = Polynomial.aeval u (Polynomial.C a * Polynomial.X ^ n) * eulerDeriv K u +
            u * (Polynomial.aeval u (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n)) *
              eulerDeriv K u) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h]
      _ = Polynomial.aeval u (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (n + 1))) *
            eulerDeriv K u := by
            simp only [hderiv, map_add, map_mul, Polynomial.aeval_X]; ring

/-! ### Ideal Preservation and Normal Form Modulo `(X^p - (α^p - α), Y^p - (β^p - β))` -/

private noncomputable abbrev lagIdeal (p : ℕ) {K : Type*} [CommRing K] (α β : K) :
    Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span
    ({MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (α ^ p - α),
      MvPolynomial.X (1 : Fin 2) ^ p - MvPolynomial.C (β ^ p - β)} :
      Set (MvPolynomial (Fin 2) K))

private lemma mem_lagIdeal_left {p : ℕ} {K : Type*} [CommRing K] (α β : K) :
    MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (α ^ p - α) ∈ lagIdeal p α β :=
  Ideal.subset_span (Set.mem_insert _ _)

private lemma mem_lagIdeal_right {p : ℕ} {K : Type*} [CommRing K] (α β : K) :
    MvPolynomial.X (1 : Fin 2) ^ p - MvPolynomial.C (β ^ p - β) ∈ lagIdeal p α β :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private lemma eulerDeriv_gen_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K]
    [Algebra (ZMod p) K] (i : Fin 2) (c : K) :
    eulerDeriv K (MvPolynomial.X i ^ p - MvPolynomial.C c) = 0 := by
  simp [Derivation.leibniz_pow, natCast_prime_eq_zero' (p := p)]

private lemma eulerDeriv_mem_ideal {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K]
    [Algebra (ZMod p) K] (α β : K) {f : MvPolynomial (Fin 2) K}
    (hf : f ∈ lagIdeal p α β) : eulerDeriv K f ∈ lagIdeal p α β := by
  obtain ⟨A, B, rfl⟩ := Ideal.mem_span_pair.mp hf
  rw [map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, eulerDeriv_gen_eq_zero (p := p) 0 (α ^ p - α),
    eulerDeriv_gen_eq_zero (p := p) 1 (β ^ p - β), mul_zero, mul_zero, zero_add, zero_add]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (mem_lagIdeal_left α β))
    (Ideal.mul_mem_right _ _ (mem_lagIdeal_right α β))

private noncomputable def bivarEquiv (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

private lemma bivarEquiv_X_zero {K : Type*} [CommRing K] :
    bivarEquiv K (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivarEquiv, MvPolynomial.finSuccEquiv_X_zero]

private lemma bivarEquiv_X_one {K : Type*} [CommRing K] :
    bivarEquiv K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map
      ((MvPolynomial.uniqueAlgEquiv K (Fin 1) : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K) :
        MvPolynomial (Fin 1) K →+* Polynomial K)
      (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (Fin.succ 0))) =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]; simp

private lemma bivarEquiv_C {K : Type*} [CommRing K] (a : K) :
    bivarEquiv K (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl

private lemma bivarEquiv_X_zero_pow_sub {K : Type*} [CommRing K] (p : ℕ) (c : K) :
    bivarEquiv K (MvPolynomial.X 0 ^ p - MvPolynomial.C c) =
      Polynomial.X ^ p - Polynomial.C (Polynomial.C c) := by
  rw [map_sub (bivarEquiv K), map_pow (bivarEquiv K), bivarEquiv_X_zero, bivarEquiv_C]

private lemma bivarEquiv_X_one_pow_sub {K : Type*} [CommRing K] (p : ℕ) (c : K) :
    bivarEquiv K (MvPolynomial.X 1 ^ p - MvPolynomial.C c) =
      Polynomial.C (Polynomial.X ^ p - Polynomial.C c) := by
  rw [map_sub (bivarEquiv K), map_pow (bivarEquiv K), bivarEquiv_X_one, bivarEquiv_C,
    ← Polynomial.C_pow, ← Polynomial.C_sub]

private lemma bivarEquiv_coeff_coeff_cons {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) (i j : ℕ) :
    ((bivarEquiv K f).coeff i).coeff j =
      f.coeff (Finsupp.cons i (Finsupp.single (0 : Fin 1) j)) := by
  change (((MvPolynomial.finSuccEquiv K 1 f).map
      ((MvPolynomial.uniqueAlgEquiv K (Fin 1) : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K) :
        MvPolynomial (Fin 1) K →+* Polynomial K)).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1)
      ((MvPolynomial.finSuccEquiv K 1 f).coeff i)).coeff j) = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]; rfl

private lemma cons_single_apply_zero (i j : ℕ) :
    (Finsupp.cons i (Finsupp.single (0 : Fin 1) j)) 0 = i := Finsupp.cons_zero _ _

private lemma cons_single_apply_one (i j : ℕ) :
    (Finsupp.cons i (Finsupp.single (0 : Fin 1) j)) 1 = j := by
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Finsupp.cons_succ, Finsupp.single_eq_same]

private lemma bivarEquiv_coeff_coeff {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K)
    (d : Fin 2 →₀ ℕ) : ((bivarEquiv K f).coeff (d 0)).coeff (d 1) = f.coeff d := by
  rw [bivarEquiv_coeff_coeff_cons]; congr 1; ext k
  fin_cases k <;> [exact cons_single_apply_zero _ _; exact cons_single_apply_one _ _]

private lemma coeff_sum_C_mul_X_pow' {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) (k : ℕ) :
    (∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j).coeff k =
      if k < N then c k else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show k ≠ j by have := Finset.mem_range.mp hj; omega]

private lemma normalForm_exists {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    (α β : K) (H : MvPolynomial (Fin 2) K) :
    ∃ R₀ : MvPolynomial (Fin 2) K, H - R₀ ∈ lagIdeal p α β ∧
      ∀ d : Fin 2 →₀ ℕ, R₀.coeff d ≠ 0 → d 0 < p ∧ d 1 < p := by
  let mY : Polynomial K := Polynomial.X ^ p - Polynomial.C (β ^ p - β)
  let mX : Polynomial (Polynomial K) :=
    Polynomial.X ^ p - Polynomial.C (Polynomial.C (α ^ p - α))
  have hmY_monic : mY.Monic := Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  have hmY_deg : mY.degree = p := Polynomial.degree_X_pow_sub_C hp.out.pos _
  have hmX_monic : mX.Monic := Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  have hmX_deg : mX.degree = p := Polynomial.degree_X_pow_sub_C hp.out.pos _
  let F := bivarEquiv K H; let R₁ := F %ₘ mX; let Q₁ := F /ₘ mX
  have hR₁_deg : R₁.degree < p := hmX_deg ▸ Polynomial.degree_modByMonic_lt F hmX_monic
  have hR₁_sum : R₁ = ∑ i ∈ Finset.range p, Polynomial.C (R₁.coeff i) * Polynomial.X ^ i := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    change R₁.coeff i = _
    rw [coeff_sum_C_mul_X_pow']
    split_ifs with hi
    · rfl
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hR₁_deg (Nat.cast_le.mpr (Nat.not_lt.mp hi)))
  let R₂ : Polynomial (Polynomial K) :=
    ∑ i ∈ Finset.range p, Polynomial.C ((R₁.coeff i) %ₘ mY) * Polynomial.X ^ i
  let Q₂ : Polynomial (Polynomial K) :=
    ∑ i ∈ Finset.range p, Polynomial.C ((R₁.coeff i) /ₘ mY) * Polynomial.X ^ i
  have hR₂_div : R₂ + Polynomial.C mY * Q₂ = R₁ := by
    dsimp [R₂, Q₂]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hR₁_sum.symm
    rw [← mul_assoc, ← Polynomial.C_mul, ← add_mul, ← Polynomial.C_add,
      Polynomial.modByMonic_add_div (R₁.coeff i) mY]
  have hF_sub : F - R₂ = mX * Q₁ + Polynomial.C mY * Q₂ := by
    have h1 : R₁ + mX * Q₁ = F := Polynomial.modByMonic_add_div F mX
    linear_combination -h1 - hR₂_div
  refine ⟨(bivarEquiv K).symm R₂, ?_, ?_⟩
  · have hmX_eq : (bivarEquiv K).symm mX =
        MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (α ^ p - α) :=
      (bivarEquiv K).injective (by rw [AlgEquiv.apply_symm_apply, bivarEquiv_X_zero_pow_sub])
    have hmY_eq : (bivarEquiv K).symm (Polynomial.C mY) =
        MvPolynomial.X (1 : Fin 2) ^ p - MvPolynomial.C (β ^ p - β) :=
      (bivarEquiv K).injective (by rw [AlgEquiv.apply_symm_apply, bivarEquiv_X_one_pow_sub])
    have hH_sub := congrArg (bivarEquiv K).symm hF_sub
    rw [map_sub, AlgEquiv.symm_apply_apply, map_add, map_mul, map_mul, hmX_eq, hmY_eq] at hH_sub
    rw [hH_sub]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (mem_lagIdeal_left α β))
      (Ideal.mul_mem_right _ _ (mem_lagIdeal_right α β))
  · intro d hd
    rw [← bivarEquiv_coeff_coeff, AlgEquiv.apply_symm_apply] at hd
    dsimp [R₂] at hd; rw [coeff_sum_C_mul_X_pow'] at hd
    split_ifs at hd with hd0
    · refine ⟨hd0, ?_⟩; by_contra! hd1
      have hdeg := hmY_deg ▸ Polynomial.degree_modByMonic_lt (R₁.coeff (d 0)) hmY_monic
      exact hd (Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hd1)))
    · simp at hd

private lemma eq_zero_of_mem_ideal_of_deg_lt {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    (α β : K) {P : MvPolynomial (Fin 2) K} (hP : P ∈ lagIdeal p α β)
    (hdeg : ∀ d : Fin 2 →₀ ℕ, P.coeff d ≠ 0 → d 0 < p ∧ d 1 < p) : P = 0 := by
  let mY : Polynomial K := Polynomial.X ^ p - Polynomial.C (β ^ p - β)
  let mX : Polynomial (Polynomial K) :=
    Polynomial.X ^ p - Polynomial.C (Polynomial.C (α ^ p - α))
  have hmY_monic : mY.Monic := Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  have hmY_deg : mY.degree = p := Polynomial.degree_X_pow_sub_C hp.out.pos _
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp hP
  have hmap : bivarEquiv K P = bivarEquiv K A * mX + bivarEquiv K B * Polynomial.C mY := by
    have h := congrArg (bivarEquiv K) hAB.symm
    rwa [map_add, map_mul, map_mul, bivarEquiv_X_zero_pow_sub, bivarEquiv_X_one_pow_sub] at h
  let S := Polynomial K ⧸ Ideal.span {mY}
  let π : Polynomial K →+* S := Ideal.Quotient.mk (Ideal.span {mY})
  have hπ_mY : π mY = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hdvd_S :
      (Polynomial.X ^ p - Polynomial.C (π (Polynomial.C (α ^ p - α)))) ∣
        (bivarEquiv K P).map π := by
    refine ⟨(bivarEquiv K A).map π, ?_⟩
    have h1 := congrArg (Polynomial.map π) hmap
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hπ_mY,
      Polynomial.C_0, mul_zero, add_zero] at h1
    dsimp only [mX] at h1
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at h1
    rw [h1]; exact mul_comm ((bivarEquiv K A).map π) _
  have hP_map_zero : (bivarEquiv K P).map π = 0 := by
    rcases subsingleton_or_nontrivial S with hsub | hnontriv
    · exact Subsingleton.elim _ _
    · let mX_S : Polynomial S := Polynomial.X ^ p - Polynomial.C (π (Polynomial.C (α ^ p - α)))
      have hmX_S_monic : mX_S.Monic := Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
      have hmX_S_deg : mX_S.degree = p := Polynomial.degree_X_pow_sub_C hp.out.pos _
      have hdeg_S : ((bivarEquiv K P).map π).degree < mX_S.degree := by
        rw [hmX_S_deg, Polynomial.degree_lt_iff_coeff_zero]; intro i hi
        rw [Polynomial.coeff_map]
        have hcoeff_i : (bivarEquiv K P).coeff i = 0 := by
          ext j; rw [bivarEquiv_coeff_coeff_cons, Polynomial.coeff_zero]; by_contra hne
          have hlt := (hdeg _ hne).1; rw [cons_single_apply_zero] at hlt; omega
        rw [hcoeff_i, map_zero]
      rw [← (Polynomial.modByMonic_eq_self_iff hmX_S_monic).mpr hdeg_S]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hmX_S_monic).mpr hdvd_S
  have hcoeff_zero : ∀ i : ℕ, (bivarEquiv K P).coeff i = 0 := fun i ↦ by
    have hmem : (bivarEquiv K P).coeff i ∈ Ideal.span {mY} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π ((bivarEquiv K P).coeff i) = 0
      rw [← Polynomial.coeff_map, hP_map_zero, Polynomial.coeff_zero]
    have hdeg_i : ((bivarEquiv K P).coeff i).degree < mY.degree := by
      rw [hmY_deg, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
      rw [bivarEquiv_coeff_coeff_cons]; by_contra hne
      have hlt := (hdeg _ hne).2; rw [cons_single_apply_one] at hlt; omega
    rw [← (Polynomial.modByMonic_eq_self_iff hmY_monic).mpr hdeg_i]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmY_monic).mpr
      (Ideal.mem_span_singleton.mp hmem)
  apply (bivarEquiv K).injective; rw [map_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  change (bivarEquiv K P).coeff i = (0 : Polynomial (Polynomial K)).coeff i
  rw [hcoeff_zero i, Polynomial.coeff_zero]

/-! ### Mod-`I` Invertibility and Euler Annihilation of `H` -/

private lemma aeval_add_mul_inv_sub_one_mem {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (α β : K) (h_ne : 1 - (α + β) ^ (p - 1) ≠ 0) :
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2))
          (laguerreModPoly p (α + β)) *
        (MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) *
          Polynomial.aeval (-(MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)))
            (laguerreModPoly p (-(α + β)))) -
      1 ∈ lagIdeal p α β := by
  set X₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  set X₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  obtain ⟨Q, hQ⟩ := X_pow_sub_dvd_laguerreModPoly_mul_comp_neg p (α + β)
  have hQ' := congrArg (Polynomial.aeval (X₀ + X₁)) hQ
  simp only [map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hQ'
  rw [← map_sub MvPolynomial.C 1 ((α + β) ^ (p - 1)),
    ← map_sub MvPolynomial.C ((α + β) ^ p) (α + β)] at hQ'
  have hmod : (X₀ + X₁) ^ p - MvPolynomial.C ((α + β) ^ p - (α + β)) =
      (X₀ ^ p - MvPolynomial.C (α ^ p - α)) + (X₁ ^ p - MvPolynomial.C (β ^ p - β)) := by
    rw [add_pow_prime_of_algebra (p := p) X₀ X₁, add_pow_prime_of_algebra (p := p) α β]
    simp only [map_sub, map_add]; ring
  have hmem0 :
      Polynomial.aeval (X₀ + X₁) (laguerreModPoly p (α + β)) *
          Polynomial.aeval (-(X₀ + X₁)) (laguerreModPoly p (-(α + β))) -
        MvPolynomial.C (1 - (α + β) ^ (p - 1)) ∈ lagIdeal p α β := by
    rw [hQ', hmod]
    exact Ideal.mul_mem_right _ _
      (Ideal.add_mem _ (mem_lagIdeal_left α β) (mem_lagIdeal_right α β))
  have hscaled := Ideal.mul_mem_left _ (MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹)) hmem0
  have hid :
      MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) *
          (Polynomial.aeval (X₀ + X₁) (laguerreModPoly p (α + β)) *
            Polynomial.aeval (-(X₀ + X₁)) (laguerreModPoly p (-(α + β))) -
            MvPolynomial.C (1 - (α + β) ^ (p - 1))) =
        Polynomial.aeval (X₀ + X₁) (laguerreModPoly p (α + β)) *
            (MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) *
              Polynomial.aeval (-(X₀ + X₁)) (laguerreModPoly p (-(α + β)))) - 1 := by
    rw [mul_sub, ← MvPolynomial.C_mul, inv_mul_cancel₀ h_ne, MvPolynomial.C_1]; ring
  rwa [← hid]

private lemma eulerDeriv_product_mem_ideal {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (α β : K) :
    let X₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let F := Polynomial.aeval X₀ (laguerreModPoly p α)
    let G := Polynomial.aeval X₁ (laguerreModPoly p β)
    let V := MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) *
      Polynomial.aeval (-(X₀ + X₁)) (laguerreModPoly p (-(α + β)))
    eulerDeriv K (F * G * V) ∈ lagIdeal p α β := by
  intro X₀ X₁ F G V
  set M_X := X₀ ^ p - MvPolynomial.C (α ^ p - α)
  set M_Y := X₁ ^ p - MvPolynomial.C (β ^ p - β)
  have hF_eq : eulerDeriv K F - (X₀ - MvPolynomial.C α) * F = M_X := by
    have hde := congrArg (Polynomial.aeval X₀) (X_mul_derivative_laguerreModPoly_add_mul p α)
    simp only [map_add, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hde
    have he : eulerDeriv K F =
        X₀ * Polynomial.aeval X₀ (Polynomial.derivative (laguerreModPoly p α)) := by
      dsimp [F]; rw [eulerDeriv_aeval, eulerDeriv_X, mul_comm]
    rw [he]; linear_combination hde
  have hG_eq : eulerDeriv K G - (X₁ - MvPolynomial.C β) * G = M_Y := by
    have hde := congrArg (Polynomial.aeval X₁) (X_mul_derivative_laguerreModPoly_add_mul p β)
    simp only [map_add, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hde
    have he : eulerDeriv K G =
        X₁ * Polynomial.aeval X₁ (Polynomial.derivative (laguerreModPoly p β)) := by
      dsimp [G]; rw [eulerDeriv_aeval, eulerDeriv_X, mul_comm]
    rw [he]; linear_combination hde
  have hV_mem : eulerDeriv K V + (X₀ + X₁ - MvPolynomial.C (α + β)) * V ∈ lagIdeal p α β := by
    set V₀ := Polynomial.aeval (-(X₀ + X₁)) (laguerreModPoly p (-(α + β)))
    have hde := congrArg (Polynomial.aeval (-(X₀ + X₁)))
      (X_mul_derivative_laguerreModPoly_add_mul p (-(α + β)))
    simp only [map_add, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hde
    rw [map_neg MvPolynomial.C] at hde
    have he0 : eulerDeriv K V₀ =
        -(X₀ + X₁) * Polynomial.aeval (-(X₀ + X₁))
          (Polynomial.derivative (laguerreModPoly p (-(α + β)))) := by
      dsimp [V₀]; rw [eulerDeriv_aeval, map_neg, map_add, eulerDeriv_X, eulerDeriv_X, mul_comm]
    have hvar : (-(X₀ + X₁)) ^ p = -(X₀ ^ p + X₁ ^ p) := by
      rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_prime_of_algebra (p := p),
        add_pow_prime_of_algebra (p := p) X₀ X₁]; ring
    have hconst : (-(α + β)) ^ p - -(α + β) = -((α ^ p - α) + (β ^ p - β)) := by
      rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_prime_of_algebra (p := p),
        add_pow_prime_of_algebra (p := p) α β]; ring
    have hpow_neg : (-(X₀ + X₁)) ^ p - MvPolynomial.C ((-(α + β)) ^ p - -(α + β)) =
        -(M_X + M_Y) := by
      rw [hvar, hconst, map_neg, map_add]; simp only [M_X, M_Y]; ring
    have hV0_eq : eulerDeriv K V₀ + (X₀ + X₁ - MvPolynomial.C (α + β)) * V₀ = -(M_X + M_Y) := by
      rw [he0, ← hpow_neg]; linear_combination hde
    have heV : eulerDeriv K V = MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) * eulerDeriv K V₀ := by
      dsimp [V, V₀]
      rw [Derivation.leibniz, eulerDeriv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [heV, show V = MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) * V₀ from rfl,
      show MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) * eulerDeriv K V₀ +
          (X₀ + X₁ - MvPolynomial.C (α + β)) *
            (MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) * V₀) =
        MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) *
          (eulerDeriv K V₀ + (X₀ + X₁ - MvPolynomial.C (α + β)) * V₀) by ring,
      hV0_eq, mul_neg]
    exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _
      (Ideal.add_mem _ (mem_lagIdeal_left α β) (mem_lagIdeal_right α β)))
  have hDF_mem : eulerDeriv K F - (X₀ - MvPolynomial.C α) * F ∈ lagIdeal p α β := by
    rw [hF_eq]; exact mem_lagIdeal_left α β
  have hDG_mem : eulerDeriv K G - (X₁ - MvPolynomial.C β) * G ∈ lagIdeal p α β := by
    rw [hG_eq]; exact mem_lagIdeal_right α β
  have hleib : eulerDeriv K (F * G * V) =
      eulerDeriv K F * G * V + F * eulerDeriv K G * V + F * G * eulerDeriv K V := by
    rw [(eulerDeriv K).leibniz (F * G) V, (eulerDeriv K).leibniz F G]
    simp only [smul_eq_mul]; ring
  have hid : eulerDeriv K (F * G * V) =
      (eulerDeriv K F - (X₀ - MvPolynomial.C α) * F) * G * V +
        F * (eulerDeriv K G - (X₁ - MvPolynomial.C β) * G) * V +
        F * G * (eulerDeriv K V + (X₀ + X₁ - MvPolynomial.C (α + β)) * V) := by
    rw [hleib, map_add MvPolynomial.C α β]; ring
  rw [hid]
  exact Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hDF_mem))
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hDG_mem)))
    (Ideal.mul_mem_left _ _ hV_mem)

/-! ### Weak Functional Equation for `laguerreModPoly` -/

/-- The bivariate rational function field `𝔽_p(α, β)` over `ZMod p`. -/
abbrev RatFunc2 (p : ℕ) : Type := FractionRing (MvPolynomial (Fin 2) (ZMod p))

/-- In `RatFunc2 p = 𝔽_p(α, β)`, `1 - (α + β) ^ (p - 1) ≠ 0`. -/
theorem one_sub_add_pow_ne_zero (p : ℕ) [hp : Fact p.Prime] :
    (1 : RatFunc2 p) -
        (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0) +
          algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 1)) ^
          (p - 1) ≠
      0 := by
  have hpoly :
      (1 : MvPolynomial (Fin 2) (ZMod p)) - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p - 1) ≠
        0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ZMod p)) h0
    have hpm1 : p - 1 ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hp.out.one_lt
    simp [zero_pow hpm1] at hev
  intro hzero; apply hpoly
  apply IsFractionRing.injective (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p)
  simpa only [map_sub, map_one, map_pow, map_add, map_zero] using hzero

/-- **Weak functional equation `\eqref{eq:Laguerre_fe}` over an arbitrary field `K`**:
for any field `K` with `[Algebra (ZMod p) K]` and any `α β : K` satisfying
`1 - (α + β) ^ (p - 1) ≠ 0`, there exist `c : ℕ → K` such that
`L_{p-1}^{(α)}(X) L_{p-1}^{(β)}(Y) ≡ L_{p-1}^{(α+β)}(X+Y) (c_0 + ∑_{i=1}^{p-1} c_i X^i Y^{p-i})`
in `K[X, Y]` modulo the ideal `(X^p - (α^p - α), Y^p - (β^p - β))`. -/
theorem laguerreModPoly_weak_functional_eq_of_ne_zero (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] (α β : K)
    (h_ne : 1 - (α + β) ^ (p - 1) ≠ 0) :
    ∃ c : ℕ → K,
      Ideal.Quotient.mk
          (Ideal.span
            ({MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (α ^ p - α),
              MvPolynomial.X (1 : Fin 2) ^ p - MvPolynomial.C (β ^ p - β)} :
              Set (MvPolynomial (Fin 2) K)))
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (laguerreModPoly p α) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (laguerreModPoly p β)) =
        Ideal.Quotient.mk
          (Ideal.span
            ({MvPolynomial.X (0 : Fin 2) ^ p - MvPolynomial.C (α ^ p - α),
              MvPolynomial.X (1 : Fin 2) ^ p - MvPolynomial.C (β ^ p - β)} :
              Set (MvPolynomial (Fin 2) K)))
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2))
              (laguerreModPoly p (α + β)) *
            (MvPolynomial.C (c 0) +
              ∑ i ∈ Finset.Ico 1 p,
                MvPolynomial.C (c i) * MvPolynomial.X (0 : Fin 2) ^ i *
                  MvPolynomial.X (1 : Fin 2) ^ (p - i))) := by
  let X₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let I := lagIdeal p α β
  let F := Polynomial.aeval X₀ (laguerreModPoly p α)
  let G := Polynomial.aeval X₁ (laguerreModPoly p β)
  let V := MvPolynomial.C ((1 - (α + β) ^ (p - 1))⁻¹) *
    Polynomial.aeval (-(X₀ + X₁)) (laguerreModPoly p (-(α + β)))
  let L := Polynomial.aeval (X₀ + X₁) (laguerreModPoly p (α + β))
  have hLV : L * V - 1 ∈ I := aeval_add_mul_inv_sub_one_mem α β h_ne
  have hDH : eulerDeriv K (F * G * V) ∈ I := eulerDeriv_product_mem_ideal α β
  obtain ⟨R₀, hHR₀, hR₀_deg⟩ := normalForm_exists (p := p) α β (F * G * V)
  have hDR₀_mem : eulerDeriv K R₀ ∈ I := by
    have hsub : eulerDeriv K (F * G * V - R₀) ∈ I := eulerDeriv_mem_ideal α β hHR₀
    rw [map_sub] at hsub
    rw [show eulerDeriv K R₀ =
        eulerDeriv K (F * G * V) - (eulerDeriv K (F * G * V) - eulerDeriv K R₀) by ring]
    exact Ideal.sub_mem _ hDH hsub
  have hDR₀_deg : ∀ d : Fin 2 →₀ ℕ, (eulerDeriv K R₀).coeff d ≠ 0 → d 0 < p ∧ d 1 < p :=
    fun d hd ↦ hR₀_deg d (right_ne_zero_of_mul (coeff_eulerDeriv R₀ d ▸ hd))
  have hDR₀_zero : eulerDeriv K R₀ = 0 := eq_zero_of_mem_ideal_of_deg_lt α β hDR₀_mem hDR₀_deg
  have hR₀_coeff_vanish : ∀ d : Fin 2 →₀ ℕ, ¬ p ∣ (d 0 + d 1) → R₀.coeff d = 0 := by
    intro d hnd
    have hc := congrArg (fun f : MvPolynomial (Fin 2) K ↦ f.coeff d) hDR₀_zero
    rw [coeff_eulerDeriv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact mul_eq_zero.mp hc |>.resolve_left (natCast_ne_zero_of_not_dvd hnd)
  let c : ℕ → K := fun i ↦
    if i = 0 then R₀.coeff 0
    else R₀.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (p - i))
  let S₀ : MvPolynomial (Fin 2) K :=
    MvPolynomial.C (c 0) +
      ∑ i ∈ Finset.Ico 1 p, MvPolynomial.C (c i) * X₀ ^ i * X₁ ^ (p - i)
  have hmono : ∀ i : ℕ,
      MvPolynomial.C (c i) * X₀ ^ i * X₁ ^ (p - i) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (p - i)) (c i) := fun i ↦ by
    simp only [X₀, X₁, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hS₀_coeff_eq : ∀ d : Fin 2 →₀ ℕ,
      S₀.coeff d = (if d = 0 then c 0 else 0) +
        ∑ i ∈ Finset.Ico 1 p,
          if Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (p - i) = d
          then c i else 0 := fun d ↦ by
    dsimp [S₀]; simp only [hmono, MvPolynomial.coeff_C, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  have hR₀_eq : R₀ = S₀ := by
    ext d; rw [hS₀_coeff_eq d]
    by_cases hd0 : d = 0
    · subst hd0
      have hsum0 :
          ∑ i ∈ Finset.Ico 1 p,
            (if Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (p - i) = 0
              then c i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi; rw [ite_eq_right_iff]; intro h0
        have hval : i = 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
        omega
      rw [ite_eq_left rfl, hsum0, add_zero]; rfl
    · rw [ite_eq_right hd0, zero_add]
      by_cases hanti : 1 ≤ d 0 ∧ d 0 < p ∧ d 1 = p - d 0
      · have hd_eq :
            Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (p - d 0) = d := by
          ext k; fin_cases k <;> simp [hanti.2.2]
        rw [Finset.sum_eq_single (d 0)]
        · rw [ite_eq_left hd_eq]; dsimp only [c]; rw [ite_eq_right (by omega), hd_eq]
        · intro i hi hid0; rw [ite_eq_right_iff]; intro hEq
          have hval : i = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          exact absurd hval hid0
        · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hanti.1, hanti.2.1⟩) hnot
      · have hsum0 :
            ∑ i ∈ Finset.Ico 1 p,
              (if Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (p - i) = d
                then c i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi; rw [ite_eq_right_iff]; intro hEq
          have hv0 : i = d 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          have hv1 : p - i = d 1 := by
            simpa [show (1 : Fin 2) ≠ 0 by decide] using
              congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          exact absurd ⟨hv0 ▸ hi.1, hv0 ▸ hi.2, hv1 ▸ hv0 ▸ rfl⟩ hanti
        rw [hsum0]; by_contra hne
        have hlt := hR₀_deg d hne
        have hdvd : p ∣ (d 0 + d 1) := by
          by_contra hnd; exact hne (hR₀_coeff_vanish d hnd)
        obtain ⟨k, hk⟩ := hdvd
        have hk_lt : k < 2 := by
          by_contra hk2
          have : 2 * p ≤ p * k := by
            rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p (not_lt.mp hk2)
          omega
        rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
        · rw [mul_zero] at hk; apply hd0; ext j; fin_cases j <;> simp <;> omega
        · rw [mul_one] at hk; exact hanti ⟨by omega, hlt.1, by omega⟩
  refine ⟨c, ?_⟩
  rw [Ideal.Quotient.eq]; change F * G - L * S₀ ∈ I; rw [← hR₀_eq]
  rw [show F * G - L * R₀ = -(F * G) * (L * V - 1) + L * (F * G * V - R₀) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hLV) (Ideal.mul_mem_left _ _ hHR₀)

/-- **Weak functional equation `\eqref{eq:Laguerre_fe}` in `𝔽_p(α, β)[X, Y]`**:
over `RatFunc2 p = FractionRing (MvPolynomial (Fin 2) (ZMod p))`, there exist rational
expressions `c_i(α, β) ∈ 𝔽_p(α, β)` such that
`L_{p-1}^{(α)}(X) L_{p-1}^{(β)}(Y) ≡ L_{p-1}^{(α+β)}(X+Y) (c_0 + ∑_{i=1}^{p-1} c_i X^i Y^{p-i})`
modulo `(X^p - (α^p - α), Y^p - (β^p - β))`. -/
theorem laguerreModPoly_weak_functional_eq (p : ℕ) [Fact p.Prime] :
    ∃ c : ℕ → RatFunc2 p,
      Ideal.Quotient.mk
          (Ideal.span
            ({MvPolynomial.X (0 : Fin 2) ^ p -
                MvPolynomial.C
                  (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0) ^
                      p -
                    algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0)),
              MvPolynomial.X (1 : Fin 2) ^ p -
                MvPolynomial.C
                  (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 1) ^
                      p -
                    algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p)
                      (MvPolynomial.X 1))} :
              Set (MvPolynomial (Fin 2) (RatFunc2 p))))
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
              (laguerreModPoly p
                (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0))) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2))
              (laguerreModPoly p
                (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 1)))) =
        Ideal.Quotient.mk
          (Ideal.span
            ({MvPolynomial.X (0 : Fin 2) ^ p -
                MvPolynomial.C
                  (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0) ^
                      p -
                    algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0)),
              MvPolynomial.X (1 : Fin 2) ^ p -
                MvPolynomial.C
                  (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 1) ^
                      p -
                    algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p)
                      (MvPolynomial.X 1))} :
              Set (MvPolynomial (Fin 2) (RatFunc2 p))))
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2))
              (laguerreModPoly p
                (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0) +
                  algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 1))) *
            (MvPolynomial.C (c 0) +
              ∑ i ∈ Finset.Ico 1 p,
                MvPolynomial.C (c i) * MvPolynomial.X (0 : Fin 2) ^ i *
                  MvPolynomial.X (1 : Fin 2) ^ (p - i))) :=
  laguerreModPoly_weak_functional_eq_of_ne_zero p
    (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 0))
    (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (RatFunc2 p) (MvPolynomial.X 1))
    (one_sub_add_pow_ne_zero p)

end Papers.arxiv_2308_14736

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2307_07823.FreePoissonField
public import Papers.arxiv_2307_07823.UniformVeroneseAut
public import Papers.arxiv_2307_07823.WeightedVeronese

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Veronese Subalgebras of Polynomial Algebras and Counterexamples

This module formalizes Section 5 (Corollaries 2–5 and both boundary counterexamples) of Bakhyt
Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev, *Automorphisms of Veronese subalgebras of
polynomial algebras and free Poisson algebras* (`arXiv:2307.07823v1`):

1. **Derivations, locally nilpotent derivations, and automorphisms of polynomial Veronese
   subalgebras (Corollaries 2–5)**:
   - `existsUnique_modGraded_derivation_extension` and
     `existsUnique_modGraded_derivation_extension_fin` (Corollary 2).
   - `existsUnique_locallyNilpotent_modGraded_derivation_extension` and
     `existsUnique_locallyNilpotent_modGraded_derivation_extension_fin` (Corollary 3).
   - `exists_isModGradedAlgEquiv_veronese_extension_fin` (Corollary 4).
   - `veroneseAlgEquivQuotientEquiv_fin` (Corollary 5).
2. **Boundary counterexamples (`n = 1` univariate polynomial algebra and free associative algebra
   `K⟨x, y⟩` at `d = 2`)**:
   - `exists_polynomial_veronese_derivation_not_extendable`: in `A = K[x]` with `2 ≤ d`, the
     locally nilpotent derivation `x^d ↦ 1` of `A_0 = K[x^d]` extends to no derivation of `A`.
   - `exists_polynomial_veronese_algEquiv_not_extendable`: in `A = K[x]` with `2 ≤ d` and
     `(d : K) ≠ 0`, the automorphism `x^d ↦ x^d + 1` of `A_0` extends to no automorphism of `A`.
   - `exists_freeAlgebra_veronese_derivation_not_extendable`: in `B = K⟨x, y⟩` at `d = 2`, the
     locally nilpotent derivation `x^2 ↦ 1, xy ↦ 0, yx ↦ 0, y^2 ↦ 0` of `B_0` extends to no
     derivation of `B`.
   - `exists_freeAlgebra_veronese_algEquiv_not_extendable`: in `B = K⟨x, y⟩` at `d = 2`, the
     automorphism `x^2 ↦ x^2 + 1, xy ↦ xy, yx ↦ yx, y^2 ↦ y^2` of `B_0` extends to no
     automorphism of `B`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Corollary 2: `existsUnique_modGraded_derivation_extension`,
  `existsUnique_modGraded_derivation_extension_fin`.
- Corollary 3: `existsUnique_locallyNilpotent_modGraded_derivation_extension`,
  `existsUnique_locallyNilpotent_modGraded_derivation_extension_fin`.
- Corollary 4: `exists_isModGradedAlgEquiv_veronese_extension_fin`.
- Corollary 5: `veroneseAlgEquivQuotientEquiv_fin`.
- Section 5 (`K[x]` and `K⟨x, y⟩` counterexamples):
  `exists_polynomial_veronese_derivation_not_extendable`,
  `exists_polynomial_veronese_algEquiv_not_extendable`,
  `exists_freeAlgebra_veronese_derivation_not_extendable`,
  `exists_freeAlgebra_veronese_algEquiv_not_extendable`.

## Formalization notes

- Corollaries 4 and 5 (`exists_isModGradedAlgEquiv_veronese_extension_fin` and
  `veroneseAlgEquivQuotientEquiv_fin`) hold over any field `K` closed under taking `d`-th roots,
  without requiring `(d : K) ≠ 0`.
- For the univariate automorphism counterexample `x^d ↦ x^d + 1` in Section 5 of
  `arXiv:2307.07823v1` (`exists_polynomial_veronese_algEquiv_not_extendable`), `(hd0 : (d : K) ≠ 0)`
  is stated explicitly (in characteristic `p = d`, `(x + 1)^p = x^p + 1`, so `x ↦ x + 1` does
  induce `x^p ↦ x^p + 1` on `K[x^p]`).
-/

@[expose] public section

namespace Papers.arxiv_2307_07823

/-! ### 1. Corollaries 2–5 (`\label{c2}`–`\label{c5}`) for polynomial Veronese subalgebras -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Comparison between `weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d` and
`GradedAlgebra.veroneseSubalgebra (MvPolynomial.homogeneousSubmodule σ K) d`. -/
theorem weightedVeroneseSubalgebra_one_eq (K σ : Type*) [Field K] (d : ℕ) :
    weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d =
      GradedAlgebra.veroneseSubalgebra (MvPolynomial.homogeneousSubmodule σ K) d :=
  rfl

/-- **Corollary 2** of `arXiv:2307.07823v1` (general index type): over a
characteristic-zero field `K`, when `[Nontrivial σ]` and `1 ≤ d`, every `K`-derivation of the
`d`-th Veronese subalgebra of `MvPolynomial σ K` extends uniquely to a `d`-graded `K`-derivation
of `MvPolynomial σ K`. -/
theorem existsUnique_modGraded_derivation_extension {K σ : Type*} [Field K] [CharZero K]
    [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d)
      (weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d)) :
    ∃! S : Derivation K (MvPolynomial σ K) (MvPolynomial σ K),
      IsModGradedDerivation (fun _ : σ ↦ 1) d S ∧
        ∀ f : weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d, S f.1 = (D f).1 := by
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne σ
  refine ⟨extendWeightedVeroneseDerivation hd hne rfl rfl D,
    ⟨extendWeightedVeroneseDerivation_isModGradedDerivation hd hne rfl rfl D,
      extendWeightedVeroneseDerivation_apply hd hne rfl rfl D⟩, ?_⟩
  rintro S ⟨_, hS⟩
  exact extendWeightedVeroneseDerivation_unique hd hne rfl rfl D hS

/-- **Corollary 2** of `arXiv:2307.07823v1` for `A = K[x_1, ..., x_n]` with
`2 ≤ n` and `2 ≤ d`. -/
theorem existsUnique_modGraded_derivation_extension_fin {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d)
    (D : Derivation K
      (weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d)
      (weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d)) :
    ∃! S : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
      IsModGradedDerivation (fun _ : Fin n ↦ 1) d S ∧
        ∀ f : weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d, S f.1 = (D f).1 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact existsUnique_modGraded_derivation_extension (by omega : 1 ≤ d) D

/-- **Corollary 3** of `arXiv:2307.07823v1` (general index type): over a
characteristic-zero field `K`, when `[Nontrivial σ]` and `1 ≤ d`, every locally nilpotent
`K`-derivation `D` of the `d`-th Veronese subalgebra of `MvPolynomial σ K` extends uniquely to a
locally nilpotent `d`-graded `K`-derivation `S` of `MvPolynomial σ K`. -/
theorem existsUnique_locallyNilpotent_modGraded_derivation_extension {K σ : Type*} [Field K]
    [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d)
      (weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d))
    (hD : D.IsLocallyNilpotent) :
    ∃! S : Derivation K (MvPolynomial σ K) (MvPolynomial σ K),
      S.IsLocallyNilpotent ∧ IsModGradedDerivation (fun _ : σ ↦ 1) d S ∧
        ∀ f : weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d, S f.1 = (D f).1 := by
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne σ
  refine ⟨extendWeightedVeroneseDerivation hd hne rfl rfl D,
    ⟨extendWeightedVeroneseDerivation_isLocallyNilpotent hd hne rfl rfl hD,
      extendWeightedVeroneseDerivation_isModGradedDerivation hd hne rfl rfl D,
      extendWeightedVeroneseDerivation_apply hd hne rfl rfl D⟩, ?_⟩
  rintro S ⟨_, _, hS_res⟩
  exact extendWeightedVeroneseDerivation_unique hd hne rfl rfl D hS_res

/-- **Corollary 3** of `arXiv:2307.07823v1` for `A = K[x_1, ..., x_n]` with
`2 ≤ n` and `2 ≤ d`. -/
theorem existsUnique_locallyNilpotent_modGraded_derivation_extension_fin {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d)
    (D : Derivation K
      (weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d)
      (weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d))
    (hD : D.IsLocallyNilpotent) :
    ∃! S : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
      S.IsLocallyNilpotent ∧ IsModGradedDerivation (fun _ : Fin n ↦ 1) d S ∧
        ∀ f : weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d, S f.1 = (D f).1 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact existsUnique_locallyNilpotent_modGraded_derivation_extension (by omega : 1 ≤ d) D hD

/-- **Corollary 4** of `arXiv:2307.07823v1` for `A = K[x_1, ..., x_n]` with
`2 ≤ n` and `2 ≤ d`. -/
theorem exists_isModGradedAlgEquiv_veronese_extension_fin {K : Type*} [Field K]
    {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c)
    (α : weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d ≃ₐ[K]
      weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d) :
    ∃ β : modGradedAlgEquivSubgroup K (fun _ : Fin n ↦ 1) d,
      veroneseRestrictAlgEquivHom K (fun _ : Fin n ↦ 1) d β = α :=
  exists_isModGradedAlgEquiv_veronese_extension (by omega : 1 ≤ d) hroot
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp) α

/-- **Corollary 5** of `arXiv:2307.07823v1` for `A = K[x_1, ..., x_n]` with
`2 ≤ n` and `2 ≤ d`: `\mathrm{Aut}\,A_0 \cong \mathrm{Aut}_d A / E`. -/
noncomputable def veroneseAlgEquivQuotientEquiv_fin (K : Type*) [Field K]
    {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c) :
    (weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d ≃ₐ[K]
        weightedVeroneseSubalgebra K (fun _ : Fin n ↦ 1) d) ≃*
      modGradedAlgEquivSubgroup K (fun _ : Fin n ↦ 1) d ⧸
        (scalarAlgEquivHom K (Fin n) d).range :=
  veroneseAlgEquivQuotientEquiv (by omega : 1 ≤ d) hroot
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)

/-! ### 2. Univariate polynomial counterexample (`A = K[x]`, `d ≥ 2`) -/

/-- The `d`-th Veronese subalgebra `K[x^d]` of the univariate polynomial algebra `K[x]`. -/
noncomputable def polyVeroneseSubalgebra (K : Type*) [Field K] (d : ℕ) :
    Subalgebra K (Polynomial K) :=
  (Polynomial.aeval (R := K) (A := Polynomial K) (Polynomial.X ^ d)).range

private noncomputable def polyVeroneseEquiv (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    Polynomial K ≃ₐ[K] polyVeroneseSubalgebra K d :=
  AlgEquiv.ofInjective (Polynomial.aeval (R := K) (A := Polynomial K) (Polynomial.X ^ d))
    (fun p q hpq ↦ Polynomial.expand_injective (by omega : 0 < d) hpq)

private lemma polyVeroneseEquiv_X (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    ((polyVeroneseEquiv K hd Polynomial.X : polyVeroneseSubalgebra K d) : Polynomial K) =
      Polynomial.X ^ d := by
  change Polynomial.aeval (R := K) (A := Polynomial K) (Polynomial.X ^ d) Polynomial.X = _
  rw [Polynomial.aeval_X]

private noncomputable def polyDerivative (K : Type*) [Field K] :
    Derivation K (Polynomial K) (Polynomial K) :=
  Derivation.mk' Polynomial.derivative fun a b ↦ by
    rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]
    ring

private lemma polyDerivative_isLocallyNilpotent (K : Type*) [Field K] :
    (polyDerivative K).IsLocallyNilpotent := by
  intro p
  refine ⟨p.natDegree + 1, ?_⟩
  have hiter : ∀ (n : ℕ) (q : Polynomial K),
      q.natDegree < n → (⇑(polyDerivative K))^[n] q = 0 := by
    intro n
    induction n with
    | zero => intro q hq; omega
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      by_cases hdeg0 : q.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
        have hderiv0 : polyDerivative K (Polynomial.C c) = 0 := by
          change Polynomial.derivative (Polynomial.C c) = 0
          exact Polynomial.derivative_C
        rw [hderiv0]
        have hzero_iter : ∀ m : ℕ, (⇑(polyDerivative K))^[m] 0 = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, (polyDerivative K).map_zero]
        exact hzero_iter n
      · have hdeg : (polyDerivative K q).natDegree < n := by
          change (Polynomial.derivative q).natDegree < n
          exact lt_of_lt_of_le (Polynomial.natDegree_derivative_lt hdeg0) (Nat.lt_succ_iff.mp hq)
        exact ih _ hdeg
  exact hiter _ p (Nat.lt_succ_self _)

/-- **Section 5 counterexample (`n = 1`, derivations)**: in the univariate polynomial algebra
`A = K[x]` with `2 ≤ d`, the locally nilpotent derivation `x^d ↦ 1` of the `d`-th Veronese
subalgebra `A_0 = K[x^d]` cannot be induced by any `K`-derivation of `A`. -/
theorem exists_polynomial_veronese_derivation_not_extendable
    {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) :
    ∃ D : Derivation K (polyVeroneseSubalgebra K d) (polyVeroneseSubalgebra K d),
      D.IsLocallyNilpotent ∧
        ∀ S : Derivation K (Polynomial K) (Polynomial K),
          ¬ ∀ f : polyVeroneseSubalgebra K d, S f.1 = (D f).1 := by
  let e := polyVeroneseEquiv K (by omega : 1 ≤ d)
  let D : Derivation K (polyVeroneseSubalgebra K d) (polyVeroneseSubalgebra K d) :=
    derivationEquivCongr e (polyDerivative K)
  refine ⟨D, (isLocallyNilpotent_derivationEquivCongr_iff e _).mpr
    (polyDerivative_isLocallyNilpotent K), fun S hS ↦ ?_⟩
  have hxd := hS (e Polynomial.X)
  rw [polyVeroneseEquiv_X] at hxd
  have hD_X : D (e Polynomial.X) = 1 := by
    change e (polyDerivative K (e.symm (e Polynomial.X))) = 1
    rw [e.symm_apply_apply]
    change e (Polynomial.derivative Polynomial.X) = 1
    rw [Polynomial.derivative_X, map_one]
  rw [hD_X, OneMemClass.coe_one] at hxd
  have hpow : ∀ k : ℕ,
      S (Polynomial.X ^ k) = (k : K) • (Polynomial.X ^ (k - 1) * S Polynomial.X) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', S.leibniz, ihk, smul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, Algebra.smul_def, Polynomial.algebraMap_eq, map_add, map_one]
        rw [pow_succ']
        ring
  rw [hpow d] at hxd
  have heval := congrArg (Polynomial.eval 0) hxd
  simp [zero_pow (by omega : d - 1 ≠ 0)] at heval

/-- **Section 5 counterexample (`n = 1`, automorphisms)**: in the univariate polynomial algebra
`A = K[x]` with `2 ≤ d` and `(d : K) ≠ 0`, the automorphism `x^d ↦ x^d + 1` of the `d`-th
Veronese subalgebra `A_0 = K[x^d]` cannot be induced by any `K`-algebra automorphism of `A`. -/
theorem exists_polynomial_veronese_algEquiv_not_extendable
    {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) (hd0 : (d : K) ≠ 0) :
    ∃ α : polyVeroneseSubalgebra K d ≃ₐ[K] polyVeroneseSubalgebra K d,
      ∀ β : Polynomial K ≃ₐ[K] Polynomial K,
        ¬ ∀ f : polyVeroneseSubalgebra K d, β f.1 = (α f).1 := by
  let e := polyVeroneseEquiv K (by omega : 1 ≤ d)
  let shift : Polynomial K ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X + 1))
      (Polynomial.aeval (Polynomial.X - 1))
      (Polynomial.algHom_ext <| by simp)
      (Polynomial.algHom_ext <| by simp)
  let α := e.symm.trans (shift.trans e)
  refine ⟨α, fun β hβ ↦ ?_⟩
  have hxd := hβ (e Polynomial.X)
  rw [polyVeroneseEquiv_X] at hxd
  have hα_X : ((α (e Polynomial.X) : polyVeroneseSubalgebra K d) : Polynomial K) =
      Polynomial.X ^ d + 1 := by
    have h1 : α (e Polynomial.X) = e (Polynomial.X + 1) := by
      change e (shift (e.symm (e Polynomial.X))) = e (Polynomial.X + 1)
      rw [e.symm_apply_apply]
      congr 1
      change Polynomial.aeval (Polynomial.X + 1) Polynomial.X = Polynomial.X + 1
      rw [Polynomial.aeval_X]
    rw [h1, map_add, map_one, Subalgebra.coe_add, OneMemClass.coe_one, polyVeroneseEquiv_X]
  rw [hα_X, map_pow] at hxd
  have hder := congrArg Polynomial.derivative hxd
  rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_one, add_zero] at hder
  have hcancel : (β Polynomial.X) ^ (d - 1) * Polynomial.derivative (β Polynomial.X) =
      Polynomial.X ^ (d - 1) := by
    have hmul : Polynomial.C (d : K) *
        ((β Polynomial.X) ^ (d - 1) * Polynomial.derivative (β Polynomial.X)) =
        Polynomial.C (d : K) * Polynomial.X ^ (d - 1) := by
      rw [← mul_assoc]
      exact hder
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd0) hmul
  have hdvd_pow : (β Polynomial.X) ^ (d - 1) ∣ Polynomial.X ^ (d - 1) :=
    ⟨Polynomial.derivative (β Polynomial.X), hcancel.symm⟩
  have hdvd_X : β Polynomial.X ∣ Polynomial.X :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : d - 1 ≠ 0)).mp hdvd_pow
  obtain ⟨q, hq⟩ := hdvd_X
  have hβX_ne0 : β Polynomial.X ≠ 0 := by
    intro h0
    have hX0 := β.injective (h0.trans (map_zero β).symm)
    exact Polynomial.X_ne_zero hX0
  have hq_ne0 : q ≠ 0 := right_ne_zero_of_mul (hq.symm ▸ Polynomial.X_ne_zero)
  have hdeg_sum := Polynomial.natDegree_mul hβX_ne0 hq_ne0
  rw [← hq, Polynomial.natDegree_X] at hdeg_sum
  have hq_deg0 : q.natDegree = 0 := by
    by_contra hq_pos
    have hβ_deg0 : (β Polynomial.X).natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hβ_deg0
    have hX_const : (Polynomial.X : Polynomial K) = Polynomial.C c := by
      have h1 := congrArg β.symm hc
      rw [β.symm_apply_apply, ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
        Polynomial.algebraMap_eq] at h1
      exact h1.symm
    have hdeg_X := congrArg Polynomial.natDegree hX_const
    rw [Polynomial.natDegree_X, Polynomial.natDegree_C] at hdeg_X
    omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hq_deg0
  have hc_ne0 : c ≠ 0 := fun h0 ↦ hq_ne0 (by rw [h0, map_zero])
  have heval_β : (β Polynomial.X).eval 0 = 0 := by
    have hev : (Polynomial.X : Polynomial K).eval 0 = (β Polynomial.X * Polynomial.C c).eval 0 :=
      congrArg (Polynomial.eval 0) hq
    rw [Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_right hc_ne0
  have heval_pow := congrArg (Polynomial.eval 0) hxd
  rw [Polynomial.eval_pow, heval_β, zero_pow (by omega : d ≠ 0), Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : d ≠ 0), zero_add,
    Polynomial.eval_one] at heval_pow
  exact zero_ne_one heval_pow

/-! ### 3. Free associative algebra counterexample (`B = K⟨x, y⟩`, `d = 2`) -/

private def pairWord (w : FreeMonoid (Fin 2 × Fin 2)) : FreeMonoid (Fin 2) :=
  FreeMonoid.ofList (w.toList.flatMap fun p ↦ [p.1, p.2])

private lemma pairWord_injective : Function.Injective pairWord := by
  intro w₁ w₂ h
  have hlist : w₁.toList.flatMap (fun p : Fin 2 × Fin 2 ↦ [p.1, p.2]) =
      w₂.toList.flatMap (fun p : Fin 2 × Fin 2 ↦ [p.1, p.2]) :=
    congrArg FreeMonoid.toList h
  suffices ∀ (l₁ l₂ : List (Fin 2 × Fin 2)),
      l₁.flatMap (fun p ↦ [p.1, p.2]) = l₂.flatMap (fun p ↦ [p.1, p.2]) → l₁ = l₂ by
    rw [← FreeMonoid.ofList_toList w₁, ← FreeMonoid.ofList_toList w₂,
      this w₁.toList w₂.toList hlist]
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hl
    cases l₂ with
    | nil => rfl
    | cons p₂ t₂ => simp at hl
  | cons p₁ t₁ ih =>
    intro l₂ hl
    cases l₂ with
    | nil => simp at hl
    | cons p₂ t₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at hl
      rcases hl with ⟨h1, h2, htail⟩
      have hp : p₁ = p₂ := Prod.ext h1 h2
      rw [hp, ih t₂ htail]

private lemma basisFreeMonoid_eq_prod (K : Type*) [Field K] {X : Type*} (w : FreeMonoid X) :
    FreeAlgebra.basisFreeMonoid K X w = (w.toList.map (FreeAlgebra.ι K)).prod := by
  have hι : ∀ x : X,
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι K x) =
        MonoidAlgebra.single (FreeMonoid.of x) (1 : K) := by
    intro x
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  have hlist : ∀ l : List X,
      FreeAlgebra.equivMonoidAlgebraFreeMonoid ((l.map (FreeAlgebra.ι K)).prod) =
        MonoidAlgebra.single (FreeMonoid.ofList l) (1 : K) := by
    intro l
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one, FreeMonoid.ofList_nil]
      rfl
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hι x, ih,
        MonoidAlgebra.single_mul_single, mul_one]
      rfl
  have hsingle : FreeAlgebra.basisFreeMonoid K X w =
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w (1 : K)) := by
    rw [FreeAlgebra.basisFreeMonoid, Module.Basis.map_apply]
    rfl
  rw [hsingle, ← FreeMonoid.ofList_toList w, ← hlist w.toList,
    AlgEquiv.symm_apply_apply]

/-- Canonical algebra map `K⟨e_{00}, e_{01}, e_{10}, e_{11}⟩ →ₐ[K] K⟨x_0, x_1⟩` sending
`e_{ij} ↦ x_i x_j`. -/
def quadToFreeAlg (K : Type*) [Field K] :
    FreeAlgebra K (Fin 2 × Fin 2) →ₐ[K] FreeAlgebra K (Fin 2) :=
  FreeAlgebra.lift K fun p ↦ FreeAlgebra.ι K p.1 * FreeAlgebra.ι K p.2

private lemma quadToFreeAlg_basis (K : Type*) [Field K] (w : FreeMonoid (Fin 2 × Fin 2)) :
    quadToFreeAlg K (FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2) w) =
      FreeAlgebra.basisFreeMonoid K (Fin 2) (pairWord w) := by
  rw [basisFreeMonoid_eq_prod, basisFreeMonoid_eq_prod]
  suffices ∀ l : List (Fin 2 × Fin 2),
      quadToFreeAlg K (l.map (FreeAlgebra.ι K)).prod =
        ((l.flatMap fun p ↦ [p.1, p.2]).map (FreeAlgebra.ι K)).prod by
    simpa [pairWord] using this w.toList
  intro l
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, map_mul, ih]
    dsimp only [quadToFreeAlg]
    rw [FreeAlgebra.lift_ι_apply, mul_assoc]

private lemma quadToFreeAlg_injective (K : Type*) [Field K] :
    Function.Injective (quadToFreeAlg K) := by
  classical
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  let b₁ := FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2)
  let b₂ := FreeAlgebra.basisFreeMonoid K (Fin 2)
  have hx_repr : ∑ w ∈ (b₁.repr x).support, (b₁.repr x w) • b₁ w = x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b₁.linearCombination_repr x
  have hx' : ∑ w ∈ (b₁.repr x).support, (b₁.repr x w) • b₂ (pairWord w) = 0 := by
    calc ∑ w ∈ (b₁.repr x).support, (b₁.repr x w) • b₂ (pairWord w)
        = ∑ w ∈ (b₁.repr x).support, (b₁.repr x w) • quadToFreeAlg K (b₁ w) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [quadToFreeAlg_basis]
      _ = quadToFreeAlg K (∑ w ∈ (b₁.repr x).support, (b₁.repr x w) • b₁ w) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [map_smul]
      _ = quadToFreeAlg K x := by rw [hx_repr]
      _ = 0 := hx
  apply b₁.repr.injective
  ext w
  rw [map_zero, Finsupp.zero_apply]
  by_cases hw : w ∈ (b₁.repr x).support
  · let s : Finset (FreeMonoid (Fin 2)) := (b₁.repr x).support.image pairWord
    let g : FreeMonoid (Fin 2) → K := fun m ↦
      if hm : ∃ w₀ ∈ (b₁.repr x).support, pairWord w₀ = m then b₁.repr x hm.choose else 0
    have hg_eq : ∀ w₀ ∈ (b₁.repr x).support, g (pairWord w₀) = b₁.repr x w₀ := by
      intro w₀ hw₀
      have hex : ∃ w₁ ∈ (b₁.repr x).support, pairWord w₁ = pairWord w₀ := ⟨w₀, hw₀, rfl⟩
      dsimp only [g]
      split_ifs
      congr 1
      exact pairWord_injective hex.choose_spec.2
    have hsum_s : ∑ m ∈ s, g m • b₂ m = 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ pairWord_injective h)]
      calc ∑ w₀ ∈ (b₁.repr x).support, g (pairWord w₀) • b₂ (pairWord w₀)
          = ∑ w₀ ∈ (b₁.repr x).support, (b₁.repr x w₀) • b₂ (pairWord w₀) := by
              refine Finset.sum_congr rfl fun w₀ hw₀ ↦ ?_
              rw [hg_eq w₀ hw₀]
        _ = 0 := hx'
    have hcoeff0 := linearIndependent_iff'.mp b₂.linearIndependent s g hsum_s (pairWord w)
      (Finset.mem_image_of_mem pairWord hw)
    rwa [hg_eq w hw] at hcoeff0
  · exact Finsupp.notMem_support_iff.mp hw

/-- The `2`-nd Veronese subalgebra `B_0 = K⟨x^2, xy, yx, y^2⟩` of the free associative algebra
`B = K⟨x, y⟩`. -/
def freeAlgVeroneseTwo (K : Type*) [Field K] :
    Subalgebra K (FreeAlgebra K (Fin 2)) :=
  (quadToFreeAlg K).range

private noncomputable def freeAlgVeroneseTwoEquiv (K : Type*) [Field K] :
    FreeAlgebra K (Fin 2 × Fin 2) ≃ₐ[K] freeAlgVeroneseTwo K :=
  AlgEquiv.ofInjective (quadToFreeAlg K) (quadToFreeAlg_injective K)

private def quadDerivList (K : Type*) [Field K] :
    List (Fin 2 × Fin 2) → FreeAlgebra K (Fin 2 × Fin 2)
  | [] => 0
  | p :: ps =>
    (if p = (0, 0) then 1 else 0) * (ps.map (FreeAlgebra.ι K)).prod +
      FreeAlgebra.ι K p * quadDerivList K ps

private lemma quadDerivList_append (K : Type*) [Field K] (l₁ l₂ : List (Fin 2 × Fin 2)) :
    quadDerivList K (l₁ ++ l₂) =
      quadDerivList K l₁ * (l₂.map (FreeAlgebra.ι K)).prod +
        (l₁.map (FreeAlgebra.ι K)).prod * quadDerivList K l₂ := by
  induction l₁ with
  | nil => simp [quadDerivList]
  | cons p ps ih =>
    simp only [List.cons_append, quadDerivList, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append]
    rw [ih, add_mul, mul_add, mul_assoc, mul_assoc, ← add_assoc, mul_assoc]

private noncomputable def quadX2Derivation (K : Type*) [Field K] :
    FreeAlgebra K (Fin 2 × Fin 2) →ₗ[K] FreeAlgebra K (Fin 2 × Fin 2) :=
  (FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2)).constr K fun w ↦ quadDerivList K w.toList

private lemma quadX2Derivation_map_one (K : Type*) [Field K] :
    quadX2Derivation K 1 = 0 := by
  have h1 : (1 : FreeAlgebra K (Fin 2 × Fin 2)) =
      FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2) 1 := by
    rw [basisFreeMonoid_eq_prod, FreeMonoid.toList_one, List.map_nil, List.prod_nil]
  dsimp only [quadX2Derivation]
  rw [h1, Module.Basis.constr_basis, FreeMonoid.toList_one, quadDerivList]

private lemma quadX2Derivation_leibniz (K : Type*) [Field K]
    (a b : FreeAlgebra K (Fin 2 × Fin 2)) :
    quadX2Derivation K (a * b) = quadX2Derivation K a * b + a * quadX2Derivation K b := by
  let b₁ := FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2)
  have ha_repr : ∑ w ∈ (b₁.repr a).support, (b₁.repr a w) • b₁ w = a := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b₁.linearCombination_repr a
  have hb_repr : ∑ w ∈ (b₁.repr b).support, (b₁.repr b w) • b₁ w = b := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b₁.linearCombination_repr b
  conv_lhs => rw [← ha_repr, ← hb_repr]
  conv_rhs => rw [← ha_repr, ← hb_repr]
  have hL : quadX2Derivation K ((∑ w₁ ∈ (b₁.repr a).support, (b₁.repr a w₁) • b₁ w₁) *
      (∑ w₂ ∈ (b₁.repr b).support, (b₁.repr b w₂) • b₁ w₂)) =
      ∑ w₁ ∈ (b₁.repr a).support, ∑ w₂ ∈ (b₁.repr b).support,
        quadX2Derivation K (((b₁.repr a w₁) • b₁ w₁) * ((b₁.repr b w₂) • b₁ w₂)) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
  have hR₁ : quadX2Derivation K (∑ w₁ ∈ (b₁.repr a).support, (b₁.repr a w₁) • b₁ w₁) *
      (∑ w₂ ∈ (b₁.repr b).support, (b₁.repr b w₂) • b₁ w₂) =
      ∑ w₁ ∈ (b₁.repr a).support, ∑ w₂ ∈ (b₁.repr b).support,
        quadX2Derivation K ((b₁.repr a w₁) • b₁ w₁) * ((b₁.repr b w₂) • b₁ w₂) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.mul_sum]
  have hR₂ : (∑ w₁ ∈ (b₁.repr a).support, (b₁.repr a w₁) • b₁ w₁) *
      quadX2Derivation K (∑ w₂ ∈ (b₁.repr b).support, (b₁.repr b w₂) • b₁ w₂) =
      ∑ w₁ ∈ (b₁.repr a).support, ∑ w₂ ∈ (b₁.repr b).support,
        ((b₁.repr a w₁) • b₁ w₁) * quadX2Derivation K ((b₁.repr b w₂) • b₁ w₂) := by
    rw [map_sum, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hL, hR₁, hR₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
  congr 1
  have hmul_b : b₁ w₁ * b₁ w₂ = b₁ (FreeMonoid.ofList (w₁.toList ++ w₂.toList)) := by
    dsimp only [b₁]
    rw [basisFreeMonoid_eq_prod, basisFreeMonoid_eq_prod, basisFreeMonoid_eq_prod,
      FreeMonoid.toList_ofList, List.map_append, List.prod_append]
  rw [hmul_b]
  dsimp only [quadX2Derivation, b₁]
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis, Module.Basis.constr_basis,
    FreeMonoid.toList_ofList, basisFreeMonoid_eq_prod, basisFreeMonoid_eq_prod]
  exact quadDerivList_append K w₁.toList w₂.toList

private lemma quadX2Derivation_ι (K : Type*) [Field K] (p : Fin 2 × Fin 2) :
    quadX2Derivation K (FreeAlgebra.ι K p) = if p = (0, 0) then 1 else 0 := by
  have hι : FreeAlgebra.ι K p =
      FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2) (FreeMonoid.of p) := by
    rw [basisFreeMonoid_eq_prod, FreeMonoid.toList_of, List.map_singleton, List.prod_singleton]
  dsimp only [quadX2Derivation]
  rw [hι, Module.Basis.constr_basis, FreeMonoid.toList_of, quadDerivList]
  simp [quadDerivList]

private lemma quadX2Derivation_isLocallyNilpotent (K : Type*) [Field K] :
    ∀ x : FreeAlgebra K (Fin 2 × Fin 2), ∃ n : ℕ, (⇑(quadX2Derivation K))^[n] x = 0 := by
  let b₁ := FreeAlgebra.basisFreeMonoid K (Fin 2 × Fin 2)
  have hcomm_ne : ∀ (p : Fin 2 × Fin 2) (_ : p ≠ (0, 0)) (k : ℕ)
      (u : FreeAlgebra K (Fin 2 × Fin 2)),
      ((⇑(quadX2Derivation K))^[k]) (FreeAlgebra.ι K p * u) =
        FreeAlgebra.ι K p * ((⇑(quadX2Derivation K))^[k]) u := by
    intro p hp k
    have hconst : quadX2Derivation K (FreeAlgebra.ι K p) = 0 := by
      rw [quadX2Derivation_ι, ite_eq_right (fun h ↦ absurd h hp)]
    induction k with
    | zero => intro u; rfl
    | succ k ihk =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
        quadX2Derivation_leibniz, hconst, zero_mul, zero_add]
  have hcomm_00 : ∀ (k : ℕ) (u : FreeAlgebra K (Fin 2 × Fin 2)),
      ((⇑(quadX2Derivation K))^[k + 1]) (FreeAlgebra.ι K (0, 0) * u) =
        ((k + 1 : ℕ) : K) • ((⇑(quadX2Derivation K))^[k]) u +
          FreeAlgebra.ι K (0, 0) * ((⇑(quadX2Derivation K))^[k + 1]) u := by
    intro k
    have h00 : quadX2Derivation K (FreeAlgebra.ι K (0, 0)) = 1 := by
      rw [quadX2Derivation_ι, ite_eq_left rfl]
    induction k with
    | zero =>
      intro u
      simp [quadX2Derivation_leibniz, h00]
    | succ k ihk =>
      intro u
      rw [Function.iterate_succ_apply' (n := k + 1), ihk, map_add, map_smul,
        quadX2Derivation_leibniz, h00, one_mul,
        ← Function.iterate_succ_apply' (f := ⇑(quadX2Derivation K)) (n := k + 1),
        ← Function.iterate_succ_apply' (f := ⇑(quadX2Derivation K)) (n := k)]
      module
  have hword_nil : ∀ (l : List (Fin 2 × Fin 2)),
      ((⇑(quadX2Derivation K))^[l.length + 1]) ((l.map (FreeAlgebra.ι K)).prod) = 0 := by
    intro l
    induction l with
    | nil =>
      simp only [List.length_nil, zero_add, Function.iterate_one, List.map_nil, List.prod_nil,
        quadX2Derivation_map_one]
    | cons p ps ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      by_cases hp : p = (0, 0)
      · subst hp
        rw [Function.iterate_succ_apply', hcomm_00, ih, mul_zero, add_zero, map_smul,
          ← Function.iterate_succ_apply' (f := ⇑(quadX2Derivation K)), ih, smul_zero]
      · rw [Function.iterate_succ_apply', hcomm_ne p hp, ih, mul_zero, map_zero]
  have hiter_sum : ∀ (k : ℕ) (s : Finset (FreeMonoid (Fin 2 × Fin 2)))
      (f : FreeMonoid (Fin 2 × Fin 2) → FreeAlgebra K (Fin 2 × Fin 2)),
      ((⇑(quadX2Derivation K))^[k]) (∑ w ∈ s, f w) =
        ∑ w ∈ s, ((⇑(quadX2Derivation K))^[k]) (f w) := by
    intro k s f
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply', ihk, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Function.iterate_succ_apply']
  have hiter_smul : ∀ (k : ℕ) (c : K) (u : FreeAlgebra K (Fin 2 × Fin 2)),
      ((⇑(quadX2Derivation K))^[k]) (c • u) = c • ((⇑(quadX2Derivation K))^[k]) u := by
    intro k c
    induction k with
    | zero => intro u; rfl
    | succ k ihk =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, map_smul]
  intro x
  have hx_repr : ∑ w ∈ (b₁.repr x).support, (b₁.repr x w) • b₁ w = x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b₁.linearCombination_repr x
  let N := ((b₁.repr x).support.sup fun w ↦ w.toList.length) + 1
  refine ⟨N, ?_⟩
  conv_lhs => rw [← hx_repr]
  rw [hiter_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [hiter_smul, basisFreeMonoid_eq_prod]
  have hle : w.toList.length + 1 ≤ N :=
    Nat.add_le_add_right
      (Finset.le_sup (f := fun w : FreeMonoid (Fin 2 × Fin 2) ↦ w.toList.length) hw) 1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  rw [hr, add_comm, Function.iterate_add_apply, hword_nil,
    Function.iterate_fixed (map_zero (quadX2Derivation K)) r, smul_zero]

/-- **Section 5 counterexample (free associative algebra, derivations)**: in `B = K⟨x, y⟩` at
`d = 2`, the locally nilpotent derivation `x^2 ↦ 1, xy ↦ 0, yx ↦ 0, y^2 ↦ 0` of the `2`-nd
Veronese subalgebra `B_0 = K⟨x^2, xy, yx, y^2⟩` cannot be induced by any `K`-derivation of `B`. -/
theorem exists_freeAlgebra_veronese_derivation_not_extendable
    {K : Type*} [Field K] :
    ∃ D : freeAlgVeroneseTwo K →ₗ[K] freeAlgVeroneseTwo K,
      (∀ a b : freeAlgVeroneseTwo K, D (a * b) = D a * b + a * D b) ∧
      (∀ a : freeAlgVeroneseTwo K, ∃ n : ℕ, (⇑D)^[n] a = 0) ∧
      ∀ S : FreeAlgebra K (Fin 2) →ₗ[K] FreeAlgebra K (Fin 2),
        (∀ u v : FreeAlgebra K (Fin 2), S (u * v) = S u * v + u * S v) →
        ¬ ∀ f : freeAlgVeroneseTwo K, S f.1 = (D f).1 := by
  let e := freeAlgVeroneseTwoEquiv K
  let D : freeAlgVeroneseTwo K →ₗ[K] freeAlgVeroneseTwo K :=
    e.toLinearMap.comp ((quadX2Derivation K).comp e.symm.toLinearMap)
  have hD_leib : ∀ a b : freeAlgVeroneseTwo K, D (a * b) = D a * b + a * D b := by
    intro a b
    apply Subtype.ext
    dsimp only [D, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [map_mul, quadX2Derivation_leibniz, map_add, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
  have hD_nil : ∀ a : freeAlgVeroneseTwo K, ∃ n : ℕ, (⇑D)^[n] a = 0 := by
    intro a
    obtain ⟨n, hn⟩ := quadX2Derivation_isLocallyNilpotent K (e.symm a)
    refine ⟨n, ?_⟩
    have hiter : ∀ k : ℕ, (⇑D)^[k] a = e ((⇑(quadX2Derivation K))^[k] (e.symm a)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]
        change e (quadX2Derivation K (e.symm (e ((⇑(quadX2Derivation K))^[k] (e.symm a))))) = _
        rw [e.symm_apply_apply]
    rw [hiter n, hn, map_zero]
  refine ⟨D, hD_leib, hD_nil, fun S hS_leib hS ↦ ?_⟩
  let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
  have hx2_eq : (e (FreeAlgebra.ι K (0, 0))).1 = x ^ 2 := by
    change quadToFreeAlg K (FreeAlgebra.ι K (0, 0)) = x ^ 2
    dsimp only [quadToFreeAlg]
    rw [FreeAlgebra.lift_ι_apply, sq]
  have hD_x2 : D (e (FreeAlgebra.ι K (0, 0))) = 1 := by
    change e (quadX2Derivation K (e.symm (e (FreeAlgebra.ι K (0, 0))))) = 1
    rw [e.symm_apply_apply, quadX2Derivation_ι, ite_eq_left rfl, map_one]
  have hSx2 := hS (e (FreeAlgebra.ι K (0, 0)))
  rw [hx2_eq, hD_x2, OneMemClass.coe_one, sq, hS_leib] at hSx2
  let aug : FreeAlgebra K (Fin 2) →ₐ[K] K := FreeAlgebra.lift K fun _ ↦ (0 : K)
  have haug_x : aug x = 0 := by dsimp only [aug, x]; rw [FreeAlgebra.lift_ι_apply]
  have heval := congrArg aug hSx2
  rw [map_add, map_mul, map_mul, haug_x, mul_zero, zero_mul, add_zero, map_one] at heval
  exact zero_ne_one heval

/-- **Section 5 counterexample (free associative algebra, automorphisms)**: in `B = K⟨x, y⟩` at
`d = 2`, the `K`-algebra automorphism `x^2 ↦ x^2 + 1, xy ↦ xy, yx ↦ yx, y^2 ↦ y^2` of the `2`-nd
Veronese subalgebra `B_0 = K⟨x^2, xy, yx, y^2⟩` cannot be induced by any `K`-algebra automorphism
of `B`. -/
theorem exists_freeAlgebra_veronese_algEquiv_not_extendable
    {K : Type*} [Field K] :
    ∃ α : freeAlgVeroneseTwo K ≃ₐ[K] freeAlgVeroneseTwo K,
      ∀ β : FreeAlgebra K (Fin 2) ≃ₐ[K] FreeAlgebra K (Fin 2),
        ¬ ∀ f : freeAlgVeroneseTwo K, β f.1 = (α f).1 := by
  let e := freeAlgVeroneseTwoEquiv K
  let α₀ : FreeAlgebra K (Fin 2 × Fin 2) ≃ₐ[K] FreeAlgebra K (Fin 2 × Fin 2) :=
    AlgEquiv.ofAlgHom
      (FreeAlgebra.lift K fun p ↦ if p = (0, 0) then FreeAlgebra.ι K (0, 0) + 1
        else FreeAlgebra.ι K p)
      (FreeAlgebra.lift K fun p ↦ if p = (0, 0) then FreeAlgebra.ι K (0, 0) - 1
        else FreeAlgebra.ι K p)
      (FreeAlgebra.hom_ext (funext fun p ↦ by
        dsimp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.coe_id, id_eq]
        rw [FreeAlgebra.lift_ι_apply]
        split_ifs with hp
        · subst hp; simp
        · rw [FreeAlgebra.lift_ι_apply, ite_eq_right (fun h ↦ absurd h hp)]))
      (FreeAlgebra.hom_ext (funext fun p ↦ by
        dsimp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.coe_id, id_eq]
        rw [FreeAlgebra.lift_ι_apply]
        split_ifs with hp
        · subst hp; simp
        · rw [FreeAlgebra.lift_ι_apply, ite_eq_right (fun h ↦ absurd h hp)]))
  let α := e.symm.trans (α₀.trans e)
  refine ⟨α, fun β hβ ↦ ?_⟩
  let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
  let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
  have h00 : (e (FreeAlgebra.ι K (0, 0))).1 = x ^ 2 := by
    change quadToFreeAlg K (FreeAlgebra.ι K (0, 0)) = x ^ 2
    dsimp only [quadToFreeAlg]; rw [FreeAlgebra.lift_ι_apply, sq]
  have h01 : (e (FreeAlgebra.ι K (0, 1))).1 = x * y := by
    change quadToFreeAlg K (FreeAlgebra.ι K (0, 1)) = x * y
    dsimp only [quadToFreeAlg]; rw [FreeAlgebra.lift_ι_apply]
  have h11 : (e (FreeAlgebra.ι K (1, 1))).1 = y ^ 2 := by
    change quadToFreeAlg K (FreeAlgebra.ι K (1, 1)) = y ^ 2
    dsimp only [quadToFreeAlg]; rw [FreeAlgebra.lift_ι_apply, sq]
  have hβ00 := hβ (e (FreeAlgebra.ι K (0, 0)))
  have hβ01 := hβ (e (FreeAlgebra.ι K (0, 1)))
  have hβ11 := hβ (e (FreeAlgebra.ι K (1, 1)))
  have hα00 : ((α (e (FreeAlgebra.ι K (0, 0))) : freeAlgVeroneseTwo K) :
      FreeAlgebra K (Fin 2)) = x ^ 2 + 1 := by
    have h1 : α (e (FreeAlgebra.ι K (0, 0))) = e (FreeAlgebra.ι K (0, 0) + 1) := by
      change e (α₀ (e.symm (e (FreeAlgebra.ι K (0, 0))))) = e (FreeAlgebra.ι K (0, 0) + 1)
      rw [e.symm_apply_apply]
      congr 1
      change (FreeAlgebra.lift K _) (FreeAlgebra.ι K (0, 0)) = _
      rw [FreeAlgebra.lift_ι_apply, ite_eq_left rfl]
    rw [h1, map_add, map_one, Subalgebra.coe_add, OneMemClass.coe_one, h00]
  have hα01 : ((α (e (FreeAlgebra.ι K (0, 1))) : freeAlgVeroneseTwo K) :
      FreeAlgebra K (Fin 2)) = x * y := by
    have h1 : α (e (FreeAlgebra.ι K (0, 1))) = e (FreeAlgebra.ι K (0, 1)) := by
      change e (α₀ (e.symm (e (FreeAlgebra.ι K (0, 1))))) = e (FreeAlgebra.ι K (0, 1))
      rw [e.symm_apply_apply]
      congr 1
      change (FreeAlgebra.lift K _) (FreeAlgebra.ι K (0, 1)) = _
      rw [FreeAlgebra.lift_ι_apply, ite_eq_right (by decide)]
    rw [h1, h01]
  have hα11 : ((α (e (FreeAlgebra.ι K (1, 1))) : freeAlgVeroneseTwo K) :
      FreeAlgebra K (Fin 2)) = y ^ 2 := by
    have h1 : α (e (FreeAlgebra.ι K (1, 1))) = e (FreeAlgebra.ι K (1, 1)) := by
      change e (α₀ (e.symm (e (FreeAlgebra.ι K (1, 1))))) = e (FreeAlgebra.ι K (1, 1))
      rw [e.symm_apply_apply]
      congr 1
      change (FreeAlgebra.lift K _) (FreeAlgebra.ι K (1, 1)) = _
      rw [FreeAlgebra.lift_ι_apply, ite_eq_right (by decide)]
    rw [h1, h11]
  rw [h00, hα00, map_pow] at hβ00
  rw [h01, hα01, map_mul] at hβ01
  rw [h11, hα11, map_pow] at hβ11
  let ab : FreeAlgebra K (Fin 2) →ₐ[K] MvPolynomial (Fin 2) K :=
    FreeAlgebra.lift K fun i ↦ MvPolynomial.X i
  let p := ab (β x)
  let q := ab (β y)
  have hp2 : p ^ 2 = MvPolynomial.X 0 ^ 2 + 1 := by
    have h := congrArg ab hβ00
    simpa [ab, p, x] using h
  have hpq : p * q = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    have h := congrArg ab hβ01
    simpa [ab, p, q, x, y] using h
  have hq2 : q ^ 2 = MvPolynomial.X 1 ^ 2 := by
    have h := congrArg ab hβ11
    simpa [ab, q, y] using h
  have hq_pm : q = MvPolynomial.X 1 ∨ q = -MvPolynomial.X 1 := by
    have hfac : (q - MvPolynomial.X 1) * (q + MvPolynomial.X 1) = 0 := by
      calc (q - MvPolynomial.X 1) * (q + MvPolynomial.X 1) = q ^ 2 - MvPolynomial.X 1 ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hq2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hX1_ne : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 :=
    MvPolynomial.X_ne_zero 1
  have hp_pm : p = MvPolynomial.X 0 ∨ p = -MvPolynomial.X 0 := by
    rcases hq_pm with hq1 | hq2'
    · left
      rw [hq1] at hpq
      exact mul_right_cancel₀ hX1_ne hpq
    · right
      rw [hq2', mul_neg] at hpq
      have hpq' : (-p) * MvPolynomial.X 1 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
        simpa [neg_mul] using hpq
      exact neg_eq_iff_eq_neg.mp (mul_right_cancel₀ hX1_ne hpq')
  have hp2_eq : p ^ 2 = MvPolynomial.X 0 ^ 2 := by
    rcases hp_pm with hp1 | hp2'
    · rw [hp1]
    · rw [hp2', neg_sq]
  rw [hp2_eq] at hp2
  simp at hp2

end Papers.arxiv_2307_07823

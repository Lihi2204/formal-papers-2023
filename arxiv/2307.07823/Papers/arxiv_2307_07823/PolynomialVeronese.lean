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
public import Mathlib.FieldTheory.Finite.Basic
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
   - `veroneseAlgEquivQuotientEquivFin` (Corollary 5).
2. **Boundary counterexamples (`n = 1` univariate polynomial algebra and free associative algebra
   `K⟨x, y⟩` at `d = 2`)**:
   - `exists_polynomial_veronese_derivation_not_extendable`: in `A = K[x]` with `2 ≤ d`, the
     locally nilpotent derivation `x^d ↦ 1` of `A_0 = K[x^d]` extends to no derivation of `A`.
   - `exists_polynomial_veronese_algEquiv_not_extendable`: in `A = K[x]` with `2 ≤ d` and `d` not
     a power of `ringChar K` (`¬ ∃ k : ℕ, d = (ringChar K) ^ k`), the automorphism `x^d ↦ x^d + 1`
     of `A_0` extends to no automorphism of `A`.
   - `exists_polynomial_veronese_algEquiv_not_extendable_zmod_two_six`: concrete `ZMod 2`, `d = 6`
     specialization showing `(d : K) ≠ 0` is not necessary (`((6 : ℕ) : ZMod 2) = 0` yet
     `x^6 ↦ x^6 + 1` still does not extend).
   - `polynomial_veronese_shift_extendable_char_p_pow`,
     `polynomial_veronese_shift_extendable_char_p`,
     `forall_polynomial_veronese_algEquiv_extendable_char_p_pow`,
     `forall_polynomial_veronese_algEquiv_extendable_char_two`, and
     `forall_polynomial_veronese_algEquiv_extendable_zmod_two`: sharpness witnesses showing that
     when `char K = p` and `d = p ^ k` (including `d = p` and `d = 2`), `x^(p^k) ↦ x^(p^k) + 1`
     extends via `x ↦ x + 1` and, when `K` is closed under `(p ^ k)`-th roots, every `K`-algebra
     automorphism of `K[x^(p^k)]` extends to `K[x]`.
   - `exists_freeAlgebra_veronese_derivation_not_extendable`: in `B = K⟨x, y⟩` at `d = 2`, the
     locally nilpotent derivation `x^2 ↦ 1, xy ↦ 0, yx ↦ 0, y^2 ↦ 0` of `B_0` extends to no
     derivation of `B`.
   - `exists_freeAlgebra_veronese_algEquiv_not_extendable`: in `B = K⟨x, y⟩` at `d = 2`, the
     automorphism `x^2 ↦ x^2 + 1, xy ↦ xy, yx ↦ yx, y^2 ↦ y^2` of `B_0` extends to no
     automorphism of `B`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Corollary 2 (`main.tex:600`): `existsUnique_modGraded_derivation_extension`,
  `existsUnique_modGraded_derivation_extension_fin`.
- Corollary 3 (`main.tex:606`): `existsUnique_locallyNilpotent_modGraded_derivation_extension`,
  `existsUnique_locallyNilpotent_modGraded_derivation_extension_fin`.
- Corollary 4 (`main.tex:610`): `exists_isModGradedAlgEquiv_veronese_extension_fin`.
- Corollary 5 (`main.tex:618`): `veroneseAlgEquivQuotientEquivFin`.
- Section 5 (`K[x]` and `K⟨x, y⟩` counterexamples, `main.tex:627–647`):
  `exists_polynomial_veronese_derivation_not_extendable`,
  `exists_polynomial_veronese_algEquiv_not_extendable`,
  `exists_polynomial_veronese_algEquiv_not_extendable_zmod_two_six`,
  `polynomial_veronese_shift_extendable_char_p_pow`,
  `polynomial_veronese_shift_extendable_char_p`,
  `forall_polynomial_veronese_algEquiv_extendable_char_p_pow`,
  `forall_polynomial_veronese_algEquiv_extendable_char_two`,
  `forall_polynomial_veronese_algEquiv_extendable_zmod_two`,
  `exists_freeAlgebra_veronese_derivation_not_extendable`,
  `exists_freeAlgebra_veronese_algEquiv_not_extendable`.

## Formalization notes

- Corollaries 4 and 5 (`exists_isModGradedAlgEquiv_veronese_extension_fin` and
  `veroneseAlgEquivQuotientEquivFin`) hold over any field `K` closed under taking `d`-th roots,
  without requiring `(d : K) ≠ 0`.
- For the univariate automorphism counterexample `x^d ↦ x^d + 1` in Section 5 of
  `arXiv:2307.07823v1` (`main.tex:632–636`), `exists_polynomial_veronese_algEquiv_not_extendable`
  states the exact sharp hypothesis `hpow : ¬ ∃ k : ℕ, d = (ringChar K) ^ k` (`d` is not a power
  of `char K`). Its necessity is witnessed by `polynomial_veronese_shift_extendable_char_p_pow`
  (showing `x^(p^k) ↦ x^(p^k) + 1` extends via `x ↦ x + 1` in characteristic `p`) and
  `forall_polynomial_veronese_algEquiv_extendable_char_p_pow` (showing every `K`-algebra
  automorphism of `K[x^(p^k)]` extends when `K` is closed under `(p^k)`-th roots), while
  `exists_polynomial_veronese_algEquiv_not_extendable_zmod_two_six` witnesses that `(d : K) ≠ 0`
  is not required when `d` has a factor prime to `p` (`d = 6` over `ZMod 2`).
-/

public section

namespace Papers.arxiv_2307_07823

/-! ### 1. Corollaries 2–5 (`main.tex:600–622`) for polynomial Veronese subalgebras -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Comparison between `weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d` and
`GradedAlgebra.veroneseSubalgebra (MvPolynomial.homogeneousSubmodule σ K) d`. -/
theorem weightedVeroneseSubalgebra_one_eq (K σ : Type*) [Field K] (d : ℕ) :
    weightedVeroneseSubalgebra K (fun _ : σ ↦ 1) d =
      GradedAlgebra.veroneseSubalgebra (MvPolynomial.homogeneousSubmodule σ K) d := by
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
noncomputable def veroneseAlgEquivQuotientEquivFin (K : Type*) [Field K]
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
@[expose]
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
`A = K[x]` with `2 ≤ d` and `d` not a power of `ringChar K` (`¬ ∃ k : ℕ, d = (ringChar K) ^ k`),
the automorphism `x^d ↦ x^d + 1` of the `d`-th Veronese subalgebra `A_0 = K[x^d]` cannot be
induced by any `K`-algebra automorphism of `A`. -/
theorem exists_polynomial_veronese_algEquiv_not_extendable
    {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (hpow : ¬ ∃ k : ℕ, d = (ringChar K) ^ k) :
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
  let p : Polynomial K := β Polynomial.X
  let q : Polynomial K := β.symm Polynomial.X
  have hp_eq : β.toAlgHom = Polynomial.aeval p :=
    Polynomial.algHom_ext (by simp [p])
  have hqp : q.comp p = Polynomial.X := by
    have h1 : Polynomial.aeval p q = Polynomial.X := by
      calc Polynomial.aeval p q
          = β q := (AlgHom.congr_fun hp_eq q).symm
        _ = β (β.symm Polynomial.X) := rfl
        _ = Polynomial.X := β.apply_symm_apply Polynomial.X
    simpa [Polynomial.aeval_def, Polynomial.comp, Polynomial.algebraMap_eq] using h1
  have hdeg_mul : q.natDegree = 1 ∧ p.natDegree = 1 := by
    simpa [Polynomial.natDegree_comp] using congrArg Polynomial.natDegree hqp
  have hp_form : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg_mul.2)
  have ha_ne : p.coeff 1 ≠ 0 := by
    intro h0
    have hle : p.natDegree ≤ 0 := by
      rw [hp_form, h0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C]
    omega
  have hsplit : ∃ q₀ m : ℕ, 1 ≤ q₀ ∧ 2 ≤ m ∧ d = q₀ * m ∧ (m : K) ≠ 0 ∧
      ∀ u v : Polynomial K, (u + v) ^ q₀ = u ^ q₀ + v ^ q₀ := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp_prime | hp0
    · let r := ringChar K
      have : CharP K r := ringChar.charP K
      have : Fact r.Prime := ⟨hp_prime⟩
      have hfac : ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, n = r ^ k * m ∧ ¬ r ∣ m := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          by_cases hrd : r ∣ n
          · obtain ⟨n', rfl⟩ := hrd
            have hn'0 : n' ≠ 0 := by
              intro h0
              subst h0
              simp at hn
            have hn'_lt : n' < r * n' :=
              lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn'0) hp_prime.one_lt
            obtain ⟨k, m, hnm, hndvd⟩ := ih n' hn'_lt hn'0
            refine ⟨k + 1, m, ?_, hndvd⟩
            rw [hnm, pow_succ']
            ring
          · exact ⟨0, n, by simp, hrd⟩
      obtain ⟨k, m, hd_eq, hm_ndvd⟩ := hfac d (by omega)
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hd_eq
        omega
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        rw [hm1, mul_one] at hd_eq
        exact hpow ⟨k, hd_eq⟩
      have hm_ge2 : 2 ≤ m := by omega
      have hm0 : (m : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K r m).mp hm_ndvd
      refine ⟨r ^ k, m, Nat.one_le_pow _ _ hp_prime.pos, hm_ge2, hd_eq, hm0, fun u v ↦ ?_⟩
      exact add_pow_char_pow (R := Polynomial K) u v r k
    · have : CharP K 0 := hp0 ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact ⟨1, d, le_rfl, hd, (one_mul d).symm, Nat.cast_ne_zero.mpr (by omega),
        fun u v ↦ by simp only [pow_one]⟩
  obtain ⟨q₀, m, hq₀, hm, hd_eq, hm0, hadd⟩ := hsplit
  let A : K := (p.coeff 1) ^ q₀
  let B : K := (p.coeff 0) ^ q₀
  have hA_ne : A ≠ 0 := pow_ne_zero q₀ ha_ne
  have hp_pow_q : p ^ q₀ = Polynomial.C A * Polynomial.X ^ q₀ + Polynomial.C B := by
    calc p ^ q₀ = (Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0)) ^ q₀ := by
          rw [← hp_form]
      _ = (Polynomial.C (p.coeff 1) * Polynomial.X) ^ q₀ + (Polynomial.C (p.coeff 0)) ^ q₀ :=
          hadd _ _
      _ = Polynomial.C A * Polynomial.X ^ q₀ + Polynomial.C B := by
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
  have hp_pow_d : (Polynomial.C A * Polynomial.X ^ q₀ + Polynomial.C B) ^ m =
      Polynomial.X ^ (q₀ * m) + 1 := by
    rw [← hp_pow_q, ← pow_mul, ← hd_eq]
    exact hxd
  have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff (q₀ * (m - 1))) hp_pow_d
  have hqm_lt : q₀ * (m - 1) < q₀ * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hqm_pos : 0 < q₀ * (m - 1) := Nat.mul_pos (by omega) (by omega)
  have hRHS : (Polynomial.X ^ (q₀ * m) + (1 : Polynomial K)).coeff (q₀ * (m - 1)) = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right (fun h ↦ absurd h (ne_of_lt hqm_lt)),
      Polynomial.coeff_one, ite_eq_right (fun h ↦ absurd h (ne_of_gt hqm_pos)), add_zero]
  have hLHS : ((Polynomial.C A * Polynomial.X ^ q₀ + Polynomial.C B) ^ m).coeff (q₀ * (m - 1)) =
      A ^ (m - 1) * B * (m : K) := by
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → Polynomial K) (n : ℕ),
        (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := fun s g n ↦ by
      simp
    rw [add_pow, hsum_coeff]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ((Polynomial.C A * Polynomial.X ^ q₀) ^ i * (Polynomial.C B) ^ (m - i) *
          (m.choose i : Polynomial K)).coeff (q₀ * (m - 1)) =
        if i = m - 1 then A ^ (m - 1) * B * (m : K) else 0 := by
      intro i _
      have hrew : (Polynomial.C A * Polynomial.X ^ q₀) ^ i * (Polynomial.C B) ^ (m - i) *
          (m.choose i : Polynomial K) =
          Polynomial.C (A ^ i * B ^ (m - i) * (m.choose i : K)) * Polynomial.X ^ (q₀ * i) := by
        rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
        simp only [map_mul]
        ring
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i = m - 1
      · subst hi
        simp only [ite_true]
        have hm1 : m - (m - 1) = 1 := by omega
        have hch : m.choose (m - 1) = m := by
          rw [← Nat.choose_symm (by omega : m - 1 ≤ m), Nat.sub_sub_self (by omega : 1 ≤ m),
            Nat.choose_one_right]
        rw [hm1, pow_one, hch]
      · have hne : q₀ * (m - 1) ≠ q₀ * i := by
          intro heq
          exact hi (Nat.mul_left_cancel (by omega : 0 < q₀) heq).symm
        rw [ite_eq_right (fun h ↦ absurd h hne), ite_eq_right (fun h ↦ absurd h hi)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (by omega : m - 1 < m + 1)]
  rw [hLHS, hRHS] at hcoeff
  have hB0 : B = 0 := by
    rcases mul_eq_zero.mp hcoeff with hAB | hm_zero
    · rcases mul_eq_zero.mp hAB with hA_pow | hB
      · exact absurd hA_pow (pow_ne_zero _ hA_ne)
      · exact hB
    · exact absurd hm_zero hm0
  rw [hB0, map_zero, add_zero] at hp_pow_d
  have heval := congrArg (Polynomial.eval 0) hp_pow_d
  rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (by omega : q₀ ≠ 0), mul_zero, zero_pow (by omega : m ≠ 0),
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.mul_ne_zero (by omega) (by omega)), Polynomial.eval_one, zero_add] at heval
  exact zero_ne_one heval

/-- Concrete `ZMod 2`, `d = 6` specialization of
`exists_polynomial_veronese_algEquiv_not_extendable`: although `((6 : ℕ) : ZMod 2) = 0`, `6` is not
a power of `ringChar (ZMod 2) = 2`, so `x^6 ↦ x^6 + 1` still does not extend to an automorphism of
`Polynomial (ZMod 2)`. -/
theorem exists_polynomial_veronese_algEquiv_not_extendable_zmod_two_six :
    ∃ α : polyVeroneseSubalgebra (ZMod 2) 6 ≃ₐ[ZMod 2] polyVeroneseSubalgebra (ZMod 2) 6,
      ∀ β : Polynomial (ZMod 2) ≃ₐ[ZMod 2] Polynomial (ZMod 2),
        ¬ ∀ f : polyVeroneseSubalgebra (ZMod 2) 6, β f.1 = (α f).1 := by
  refine exists_polynomial_veronese_algEquiv_not_extendable (by decide : 2 ≤ 6) ?_
  rintro ⟨k, hk⟩
  rw [ZMod.ringChar_zmod_n] at hk
  have hk_lt : k < 3 := by
    by_contra hge
    have hpow_ge : 8 ≤ 2 ^ k := calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp at hk

private lemma polynomial_veronese_shift_extendable_of_eq
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (k : ℕ) (hd : d = p ^ k) :
    ∃ (α : polyVeroneseSubalgebra K d ≃ₐ[K] polyVeroneseSubalgebra K d)
      (β : Polynomial K ≃ₐ[K] Polynomial K),
      ((α ⟨Polynomial.X ^ d, ⟨Polynomial.X, Polynomial.aeval_X _⟩⟩ :
        polyVeroneseSubalgebra K d) : Polynomial K) = Polynomial.X ^ d + 1 ∧
      ∀ f : polyVeroneseSubalgebra K d, β f.1 = (α f).1 := by
  subst hd
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
  let e := polyVeroneseEquiv K hpk
  let shift : Polynomial K ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X + 1))
      (Polynomial.aeval (Polynomial.X - 1))
      (Polynomial.algHom_ext <| by simp)
      (Polynomial.algHom_ext <| by simp)
  let α := e.symm.trans (shift.trans e)
  refine ⟨α, shift, ?_, fun f ↦ ?_⟩
  · have heX : e Polynomial.X = ⟨Polynomial.X ^ (p ^ k), ⟨Polynomial.X, Polynomial.aeval_X _⟩⟩ :=
      Subtype.ext (polyVeroneseEquiv_X K hpk)
    rw [← heX]
    have h1 : α (e Polynomial.X) = e (Polynomial.X + 1) := by
      change e (shift (e.symm (e Polynomial.X))) = e (Polynomial.X + 1)
      rw [e.symm_apply_apply]
      congr 1
      change Polynomial.aeval (Polynomial.X + 1) Polynomial.X = Polynomial.X + 1
      rw [Polynomial.aeval_X]
    rw [h1, map_add, map_one, Subalgebra.coe_add, OneMemClass.coe_one, polyVeroneseEquiv_X]
  · have heq : (shift.toAlgHom.comp (Polynomial.aeval (Polynomial.X ^ (p ^ k)))) =
        (Polynomial.aeval (Polynomial.X ^ (p ^ k))).comp shift.toAlgHom := by
      refine Polynomial.algHom_ext ?_
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X]
      have hsX : shift Polynomial.X = Polynomial.X + 1 := by
        change Polynomial.aeval (Polynomial.X + 1) Polynomial.X = Polynomial.X + 1
        rw [Polynomial.aeval_X]
      rw [map_pow, hsX, add_pow_char_pow (R := Polynomial K) _ _ p k, one_pow]
      simp [Polynomial.aeval_X]
    have hf := AlgHom.congr_fun heq (e.symm f)
    have h1 : Polynomial.aeval (Polynomial.X ^ (p ^ k)) (e.symm f) = f.1 := by
      change (e (e.symm f) : Polynomial K) = f.1
      rw [e.apply_symm_apply]
    have h2 : Polynomial.aeval (Polynomial.X ^ (p ^ k)) (shift (e.symm f)) = (α f).1 := by
      change Polynomial.aeval (Polynomial.X ^ (p ^ k)) (shift (e.symm f)) =
        (e (shift (e.symm f))).1
      rfl
    rw [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom] at hf
    rw [h1] at hf
    simpa [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, h2] using hf

/-- **Sharpness counterexample for `¬ ∃ k, d = (ringChar K) ^ k` in Section 5 (`A = K[x]`,
automorphisms)**: in prime characteristic `p` (`[CharP K p]`, `Fact p.Prime`) and for any `k : ℕ`,
at `d = p ^ k` the automorphism `x^d ↦ x^d + 1` of `A_0 = K[x^d]` *is* induced by the
`K`-algebra automorphism `x ↦ x + 1` of `A = K[x]`. -/
theorem polynomial_veronese_shift_extendable_char_p_pow
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    ∃ (α : polyVeroneseSubalgebra K (p ^ k) ≃ₐ[K] polyVeroneseSubalgebra K (p ^ k))
      (β : Polynomial K ≃ₐ[K] Polynomial K),
      ((α ⟨Polynomial.X ^ (p ^ k), ⟨Polynomial.X, Polynomial.aeval_X _⟩⟩ :
        polyVeroneseSubalgebra K (p ^ k)) : Polynomial K) = Polynomial.X ^ (p ^ k) + 1 ∧
      ∀ f : polyVeroneseSubalgebra K (p ^ k), β f.1 = (α f).1 :=
  polynomial_veronese_shift_extendable_of_eq p k rfl

/-- **Sharpness counterexample for `d = p` in Section 5 (`A = K[x]`, automorphisms)**:
in prime characteristic `p` (`[CharP K p]`, `Fact p.Prime`), the automorphism `x^p ↦ x^p + 1` of
`A_0 = K[x^p]` *is* induced by the `K`-algebra automorphism `x ↦ x + 1` of `A = K[x]`. -/
theorem polynomial_veronese_shift_extendable_char_p
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (α : polyVeroneseSubalgebra K p ≃ₐ[K] polyVeroneseSubalgebra K p)
      (β : Polynomial K ≃ₐ[K] Polynomial K),
      ((α ⟨Polynomial.X ^ p, ⟨Polynomial.X, Polynomial.aeval_X _⟩⟩ :
        polyVeroneseSubalgebra K p) : Polynomial K) = Polynomial.X ^ p + 1 ∧
      ∀ f : polyVeroneseSubalgebra K p, β f.1 = (α f).1 :=
  polynomial_veronese_shift_extendable_of_eq p 1 (pow_one p).symm

/-- **Strong sharpness witness for `¬ ∃ k, d = (ringChar K) ^ k` in Section 5 (`A = K[x]`,
`d = p ^ k`)**: over any prime-characteristic field `K` (`[CharP K p]`, `Fact p.Prime`) closed under
taking `(p ^ k)`-th roots, *every* `K`-algebra automorphism `α` of
`polyVeroneseSubalgebra K (p ^ k)` is induced by a `K`-algebra automorphism `β` of
`Polynomial K`. -/
theorem forall_polynomial_veronese_algEquiv_extendable_char_p_pow
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (hroot : ∀ c : K, ∃ r : K, r ^ (p ^ k) = c)
    (α : polyVeroneseSubalgebra K (p ^ k) ≃ₐ[K] polyVeroneseSubalgebra K (p ^ k)) :
    ∃ β : Polynomial K ≃ₐ[K] Polynomial K,
      ∀ f : polyVeroneseSubalgebra K (p ^ k), β f.1 = (α f).1 := by
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
  let e := polyVeroneseEquiv K hpk
  let φ : Polynomial K ≃ₐ[K] Polynomial K := e.trans (α.trans e.symm)
  let p₀ : Polynomial K := φ Polynomial.X
  let q₀ : Polynomial K := φ.symm Polynomial.X
  have hφ_eq : φ.toAlgHom = Polynomial.aeval p₀ :=
    Polynomial.algHom_ext (by simp [p₀])
  have hqp : q₀.comp p₀ = Polynomial.X := by
    have h1 : Polynomial.aeval p₀ q₀ = Polynomial.X := by
      calc Polynomial.aeval p₀ q₀
          = φ q₀ := (AlgHom.congr_fun hφ_eq q₀).symm
        _ = φ (φ.symm Polynomial.X) := rfl
        _ = Polynomial.X := φ.apply_symm_apply Polynomial.X
    simpa [Polynomial.aeval_def, Polynomial.comp, Polynomial.algebraMap_eq] using h1
  have hdeg_mul : q₀.natDegree = 1 ∧ p₀.natDegree = 1 := by
    simpa [Polynomial.natDegree_comp] using congrArg Polynomial.natDegree hqp
  have hp_form : p₀ = Polynomial.C (p₀.coeff 1) * Polynomial.X + Polynomial.C (p₀.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg_mul.2)
  have hp_coeff1_ne : p₀.coeff 1 ≠ 0 := by
    intro h0
    have hle : p₀.natDegree ≤ 0 := by
      rw [hp_form, h0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C]
    omega
  obtain ⟨a₁, ha₁⟩ := hroot (p₀.coeff 1)
  obtain ⟨b₁, hb₁⟩ := hroot (p₀.coeff 0)
  have ha₁_ne : a₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p ^ k ≠ 0)] at ha₁
    exact hp_coeff1_ne ha₁.symm
  let β : Polynomial K ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁))
      (Polynomial.aeval (Polynomial.C a₁⁻¹ * (Polynomial.X - Polynomial.C b₁)))
      (Polynomial.algHom_ext <| by
        simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.coe_id,
          id_eq, map_mul, map_sub, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha₁_ne,
          map_one, one_mul])
      (Polynomial.algHom_ext <| by
        simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.coe_id,
          id_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha₁_ne, map_one, one_mul,
          sub_add_cancel])
  refine ⟨β, fun f ↦ ?_⟩
  have hβ_X : β Polynomial.X = Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ := by
    change Polynomial.aeval (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁) Polynomial.X = _
    rw [Polynomial.aeval_X]
  have hβ_Xpk : β (Polynomial.X ^ (p ^ k)) =
      Polynomial.C (p₀.coeff 1) * Polynomial.X ^ (p ^ k) + Polynomial.C (p₀.coeff 0) := by
    rw [map_pow, hβ_X, add_pow_char_pow (R := Polynomial K) _ _ p k, mul_pow,
      ← Polynomial.C_pow, ← Polynomial.C_pow, ha₁, hb₁]
  have heq : (β.toAlgHom.comp (Polynomial.aeval (Polynomial.X ^ (p ^ k)))) =
      (Polynomial.aeval (Polynomial.X ^ (p ^ k))).comp φ.toAlgHom := by
    refine Polynomial.algHom_ext ?_
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X]
    change β (Polynomial.X ^ (p ^ k)) = Polynomial.aeval (Polynomial.X ^ (p ^ k)) p₀
    rw [hβ_Xpk, hp_form]
    simp
  have hf := AlgHom.congr_fun heq (e.symm f)
  have h1 : Polynomial.aeval (Polynomial.X ^ (p ^ k)) (e.symm f) = f.1 := by
    change (e (e.symm f) : Polynomial K) = f.1
    rw [e.apply_symm_apply]
  have h2 : Polynomial.aeval (Polynomial.X ^ (p ^ k)) (φ (e.symm f)) = (α f).1 := by
    change (e (e.symm (α (e (e.symm f)))) : Polynomial K) = (α f).1
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom] at hf
  rw [h1] at hf
  simpa [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, h2] using hf

/-- **Strong sharpness witness in characteristic `2` (`A = K[x]`, `d = 2`)**:
over any characteristic-`2` field `K` closed under taking square roots (such as `ZMod 2` or
`AlgebraicClosure (ZMod 2)`), *every* `K`-algebra automorphism `α` of `polyVeroneseSubalgebra K 2`
is induced by a `K`-algebra automorphism `β` of `Polynomial K`. -/
theorem forall_polynomial_veronese_algEquiv_extendable_char_two
    {K : Type*} [Field K] [CharP K 2] (hroot : ∀ c : K, ∃ r : K, r ^ 2 = c)
    (α : polyVeroneseSubalgebra K 2 ≃ₐ[K] polyVeroneseSubalgebra K 2) :
    ∃ β : Polynomial K ≃ₐ[K] Polynomial K,
      ∀ f : polyVeroneseSubalgebra K 2, β f.1 = (α f).1 :=
  forall_polynomial_veronese_algEquiv_extendable_char_p_pow 2 1 hroot α

/-- Concrete `ZMod 2` specialization of
`forall_polynomial_veronese_algEquiv_extendable_char_two`: every `(ZMod 2)`-algebra
automorphism of `polyVeroneseSubalgebra (ZMod 2) 2` extends to `Polynomial (ZMod 2)`. -/
theorem forall_polynomial_veronese_algEquiv_extendable_zmod_two
    (α : polyVeroneseSubalgebra (ZMod 2) 2 ≃ₐ[ZMod 2] polyVeroneseSubalgebra (ZMod 2) 2) :
    ∃ β : Polynomial (ZMod 2) ≃ₐ[ZMod 2] Polynomial (ZMod 2),
      ∀ f : polyVeroneseSubalgebra (ZMod 2) 2, β f.1 = (α f).1 :=
  forall_polynomial_veronese_algEquiv_extendable_char_two
    (fun c ↦ ⟨c, by fin_cases c <;> rfl⟩) α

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

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
public import Papers.arxiv_2304_08918.Derivations

import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# $(\sigma,\tau)$-derivations on UFDs and commutative algebras

This file formalizes the first part of Section 6.1 of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918).

## Main declarations

* `ufdRangeGcd`: greatest common divisor of a nonempty-support family `f : α → A` in a UFD.
* `hlsGcd`, `hlsGenerator`, `hls_existsUnique`, `hlsBasis`, `hls_free_rank_one`: Theorem 6.1
  (Hartwig–Larsson–Silvestrov [HLS06]), proving that for distinct algebra endomorphisms
  `σ ≠ τ` on a UFD `A`, `SigmaTauDerivation K A A σ τ` is free of rank `1` over `A`.
* `sigmaTauDerivation_delta_mul_eq`, `sigmaTauDerivation_eq_quot_of_isRegular`,
  `sigmaTauDerivation_existsUnique_quot_of_isRegular`, `sigmaTauDerivation_eq_smul_delta_of_dvd`,
  `prop62_counterexample_zero`, `prop62_counterexample_regular_pair`: repaired Proposition 6.2
  (requiring `IsRegular (τ g₀ - σ g₀)`) together with counterexamples refuting the unamended
  statement.
* `SigmaTauDerivation.IsInner.delta_dvd`, `SigmaTauDerivation.isInner_of_isRegular_delta_dvd`,
  `SigmaTauDerivation.isInner_iff_exists_isRegular_delta_dvd`,
  `cor63_counterexample_regular_pair`: repaired Corollary 6.3 and a counterexample showing
  `τ g₀ - σ g₀ ≠ 0` and `(σ, τ)` regular do not suffice without `IsRegular (τ g₀ - σ g₀)`.
* `dilation_delta_dvd`, `associated_hlsGcd_dilation`,
  `polynomial_dilation_sigmaTauDerivation_eq_smul_jackson`,
  `polynomial_dilation_isInner_iff_X_dvd`, `polynomial_dilation_isInner_iff_coeff_zero`,
  `not_isInner_jacksonDerivation_of_ne_one`: application to $q$-dilations on `Polynomial K`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

/-! ### Subset GCD in a unique factorization domain -/

section UfdRangeGcd

variable {α A : Type*} [CommRing A] [UniqueFactorizationMonoid A]

private noncomputable def ufdRangeGcdMultisetAux
    [DecidableEq { a : Associates A // Irreducible a }]
    (f : α → A) (h : ∃ a, f a ≠ 0) :
    Multiset { a : Associates A // Irreducible a } :=
  let a₀ := Classical.choose h
  let s₀ := (Associates.factors' (f a₀)).toFinset
  ∑ p ∈ s₀,
    Multiset.replicate
      (sInf { n : ℕ | ∃ a : α, f a ≠ 0 ∧ n = (Associates.factors' (f a)).count p }) p

private theorem ufdRangeGcdMultisetAux_count
    [DecidableEq { a : Associates A // Irreducible a }]
    (f : α → A) (h : ∃ a, f a ≠ 0) (q : { a : Associates A // Irreducible a }) :
    (ufdRangeGcdMultisetAux f h).count q =
      if q ∈ (Associates.factors' (f (Classical.choose h))).toFinset then
        sInf { n : ℕ | ∃ a : α, f a ≠ 0 ∧ n = (Associates.factors' (f a)).count q }
      else 0 := by
  let a₀ := Classical.choose h
  let s₀ := (Associates.factors' (f a₀)).toFinset
  let c : { a : Associates A // Irreducible a } → ℕ := fun p ↦
    sInf { n : ℕ | ∃ a : α, f a ≠ 0 ∧ n = (Associates.factors' (f a)).count p }
  change (∑ p ∈ s₀, Multiset.replicate (c p) p).count q = if q ∈ s₀ then c q else 0
  have hsum : (∑ p ∈ s₀, Multiset.replicate (c p) p).count q =
      ∑ p ∈ s₀, (Multiset.replicate (c p) p).count q := by
    induction s₀ using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.sum_insert hps, Finset.sum_insert hps, Multiset.count_add, ih]
  rw [hsum]
  simp only [Multiset.count_replicate, Finset.sum_ite_eq']

private noncomputable def ufdRangeGcdMultiset (f : α → A) (h : ∃ a, f a ≠ 0) :
    Multiset { a : Associates A // Irreducible a } := by
  classical exact ufdRangeGcdMultisetAux f h

private theorem ufdRangeGcdMultiset_eq_aux
    [inst : DecidableEq { a : Associates A // Irreducible a }]
    (f : α → A) (h : ∃ a, f a ≠ 0) :
    ufdRangeGcdMultiset f h = ufdRangeGcdMultisetAux f h := by
  dsimp only [ufdRangeGcdMultiset]
  congr 1
  exact Subsingleton.elim _ inst

private theorem ufdRangeGcdMultiset_count
    [DecidableEq { a : Associates A // Irreducible a }]
    (f : α → A) (h : ∃ a, f a ≠ 0) (q : { a : Associates A // Irreducible a }) :
    (ufdRangeGcdMultiset f h).count q =
      if q ∈ (Associates.factors' (f (Classical.choose h))).toFinset then
        sInf { n : ℕ | ∃ a : α, f a ≠ 0 ∧ n = (Associates.factors' (f a)).count q }
      else 0 := by
  rw [ufdRangeGcdMultiset_eq_aux, ufdRangeGcdMultisetAux_count]

private theorem ufdRangeGcdMultiset_le_factors' (f : α → A) (h : ∃ a, f a ≠ 0)
    {a : α} (ha : f a ≠ 0) :
    ufdRangeGcdMultiset f h ≤ Associates.factors' (f a) := by
  classical
  rw [Multiset.le_iff_count]
  intro q
  rw [ufdRangeGcdMultiset_count]
  split_ifs with hq
  · exact Nat.sInf_le ⟨a, ha, rfl⟩
  · exact Nat.zero_le _

private theorem factors'_le_ufdRangeGcdMultiset (f : α → A) (h : ∃ a, f a ≠ 0)
    {d : A} (hd : ∀ a, d ∣ f a) :
    Associates.factors' d ≤ ufdRangeGcdMultiset f h := by
  classical
  have ha₀ : f (Classical.choose h) ≠ 0 := Classical.choose_spec h
  have hd0 : d ≠ 0 := fun h0 ↦ ha₀ (zero_dvd_iff.mp (h0 ▸ hd (Classical.choose h)))
  have hle_all : ∀ a : α, f a ≠ 0 → Associates.factors' d ≤ Associates.factors' (f a) := by
    intro a ha
    have hle : (Associates.mk d).factors ≤ (Associates.mk (f a)).factors :=
      Associates.factors_mono (Associates.mk_le_mk_of_dvd (hd a))
    rw [Associates.factors_mk d hd0, Associates.factors_mk (f a) ha] at hle
    exact WithTop.coe_le_coe.mp hle
  rw [Multiset.le_iff_count]
  intro q
  rw [ufdRangeGcdMultiset_count]
  split_ifs with hq
  · refine le_csInf ⟨_, ⟨Classical.choose h, ha₀, rfl⟩⟩ ?_
    rintro n ⟨a, ha, rfl⟩
    exact Multiset.count_le_of_le q (hle_all a ha)
  · have hq0 : (Associates.factors' (f (Classical.choose h))).count q = 0 := by
      rw [Multiset.count_eq_zero]
      simpa [Multiset.mem_toFinset] using hq
    have hcount := Multiset.count_le_of_le q (hle_all (Classical.choose h) ha₀)
    omega

/-- A greatest common divisor of `{f a | a : α}` in a UFD, when at least one `f a` is nonzero. -/
noncomputable def ufdRangeGcd (f : α → A) (h : ∃ a, f a ≠ 0) : A :=
  Classical.choose
    (Associates.mk_surjective
      (Associates.FactorSet.prod (ufdRangeGcdMultiset f h : Associates.FactorSet A)))

private theorem mk_ufdRangeGcd (f : α → A) (h : ∃ a, f a ≠ 0) :
    Associates.mk (ufdRangeGcd f h) =
      Associates.FactorSet.prod (ufdRangeGcdMultiset f h : Associates.FactorSet A) :=
  Classical.choose_spec
    (Associates.mk_surjective
      (Associates.FactorSet.prod (ufdRangeGcdMultiset f h : Associates.FactorSet A)))

/-- `ufdRangeGcd f h` is nonzero. -/
theorem ufdRangeGcd_ne_zero [IsDomain A] (f : α → A) (h : ∃ a, f a ≠ 0) :
    ufdRangeGcd f h ≠ 0 := by
  intro hz
  have hmk := mk_ufdRangeGcd f h
  rw [hz, Associates.mk_zero, eq_comm, Associates.FactorSet.prod_eq_zero_iff] at hmk
  exact WithTop.coe_ne_top hmk

/-- `ufdRangeGcd f h` divides `f a` for every `a : α`. -/
theorem ufdRangeGcd_dvd (f : α → A) (h : ∃ a, f a ≠ 0) (a : α) :
    ufdRangeGcd f h ∣ f a := by
  rcases eq_or_ne (f a) 0 with ha | ha
  · rw [ha]
    exact dvd_zero _
  · refine Associates.dvd_of_mk_le_mk ?_
    rw [mk_ufdRangeGcd, ← Associates.factors_prod (Associates.mk (f a)),
      Associates.factors_mk (f a) ha]
    exact Associates.prod_mono (WithTop.coe_le_coe.mpr (ufdRangeGcdMultiset_le_factors' f h ha))

/-- Every common divisor of `{f a | a : α}` divides `ufdRangeGcd f h`. -/
theorem dvd_ufdRangeGcd (f : α → A) (h : ∃ a, f a ≠ 0) {d : A} (hd : ∀ a, d ∣ f a) :
    d ∣ ufdRangeGcd f h := by
  have ha₀ : f (Classical.choose h) ≠ 0 := Classical.choose_spec h
  have hd0 : d ≠ 0 := fun h0 ↦ ha₀ (zero_dvd_iff.mp (h0 ▸ hd (Classical.choose h)))
  refine Associates.dvd_of_mk_le_mk ?_
  rw [mk_ufdRangeGcd, ← Associates.factors_prod (Associates.mk d), Associates.factors_mk d hd0]
  exact Associates.prod_mono (WithTop.coe_le_coe.mpr (factors'_le_ufdRangeGcdMultiset f h hd))

/-- Every common divisor of the quotients `{f a / ufdRangeGcd f h}` is a unit. -/
theorem isUnit_of_dvd_quot_ufdRangeGcd [IsDomain A] (f : α → A) (h : ∃ a, f a ≠ 0)
    (q : α → A) (hq : ∀ a, ufdRangeGcd f h * q a = f a) {d : A} (hd : ∀ a, d ∣ q a) :
    IsUnit d := by
  have hdvd : ufdRangeGcd f h * d ∣ ufdRangeGcd f h := by
    refine dvd_ufdRangeGcd f h fun a ↦ ?_
    rw [← hq a]
    exact mul_dvd_mul_left (ufdRangeGcd f h) (hd a)
  rcases hdvd with ⟨k, hk⟩
  have hmul : ufdRangeGcd f h * (d * k) = ufdRangeGcd f h * 1 := by
    rw [mul_one, ← mul_assoc]
    exact hk.symm
  exact isUnit_of_dvd_one ⟨k, (mul_left_cancel₀ (ufdRangeGcd_ne_zero f h) hmul).symm⟩

end UfdRangeGcd

/-! ### Theorem 6.1 (Hartwig–Larsson–Silvestrov) -/

section TheoremHLS

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [IsDomain A] [UniqueFactorizationMonoid A] {σ τ : A →ₐ[K] A}

omit [IsDomain A] [UniqueFactorizationMonoid A] in
private theorem exists_delta_ne_zero (hσ : σ ≠ τ) : ∃ a : A, τ a - σ a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hσ (AlgHom.ext fun a ↦ (sub_eq_zero.mp (hcon a)).symm)

/-- The greatest common divisor `g = gcd((τ - σ)(A))` of the difference map in Theorem 6.1. -/
noncomputable def hlsGcd (hσ : σ ≠ τ) : A :=
  ufdRangeGcd (fun a : A ↦ τ a - σ a) (exists_delta_ne_zero hσ)

/-- `hlsGcd hσ` is nonzero whenever `σ ≠ τ`. -/
theorem hlsGcd_ne_zero (hσ : σ ≠ τ) : hlsGcd hσ ≠ 0 :=
  ufdRangeGcd_ne_zero _ (exists_delta_ne_zero hσ)

omit [IsDomain A] in
/-- `hlsGcd hσ` divides `τ a - σ a` for all `a : A`. -/
theorem hlsGcd_dvd_delta (hσ : σ ≠ τ) (a : A) : hlsGcd hσ ∣ τ a - σ a :=
  ufdRangeGcd_dvd _ (exists_delta_ne_zero hσ) a

omit [IsDomain A] in
/-- Every common divisor of `{τ a - σ a | a : A}` divides `hlsGcd hσ`. -/
theorem dvd_hlsGcd (hσ : σ ≠ τ) {d : A} (hd : ∀ a : A, d ∣ τ a - σ a) : d ∣ hlsGcd hσ :=
  dvd_ufdRangeGcd _ (exists_delta_ne_zero hσ) hd

private noncomputable def hlsGeneratorFun (hσ : σ ≠ τ) (a : A) : A :=
  Classical.choose (hlsGcd_dvd_delta hσ a)

omit [IsDomain A] in
private theorem hlsGcd_mul_hlsGeneratorFun (hσ : σ ≠ τ) (a : A) :
    hlsGcd hσ * hlsGeneratorFun hσ a = τ a - σ a :=
  (Classical.choose_spec (hlsGcd_dvd_delta hσ a)).symm

/-- The HLS generator `Δ = (τ - σ) / g` on a UFD `A` for `σ ≠ τ` (Theorem 6.1). -/
noncomputable def hlsGenerator (hσ : σ ≠ τ) : SigmaTauDerivation K A A σ τ where
  toLinearMap :=
    { toFun := hlsGeneratorFun hσ
      map_add' := fun a b ↦ by
        refine mul_left_cancel₀ (hlsGcd_ne_zero hσ) ?_
        rw [mul_add, hlsGcd_mul_hlsGeneratorFun, hlsGcd_mul_hlsGeneratorFun,
          hlsGcd_mul_hlsGeneratorFun, map_add, map_add]
        ring
      map_smul' := fun r a ↦ by
        refine mul_left_cancel₀ (hlsGcd_ne_zero hσ) ?_
        rw [RingHom.id_apply, Algebra.mul_smul_comm, hlsGcd_mul_hlsGeneratorFun,
          hlsGcd_mul_hlsGeneratorFun, map_smul, map_smul, smul_sub] }
  leibniz' f g := by
    refine mul_left_cancel₀ (hlsGcd_ne_zero hσ) ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, op_smul_eq_mul, mul_add]
    rw [hlsGcd_mul_hlsGeneratorFun]
    have hmul : hlsGcd hσ * (σ f * hlsGeneratorFun hσ g) = σ f * (τ g - σ g) := by
      rw [mul_left_comm, hlsGcd_mul_hlsGeneratorFun]
    have hmul' : hlsGcd hσ * (hlsGeneratorFun hσ f * τ g) = (τ f - σ f) * τ g := by
      rw [← mul_assoc, hlsGcd_mul_hlsGeneratorFun]
    rw [hmul, hmul', map_mul, map_mul]
    ring

/-- Multiplying `hlsGenerator hσ a` by `hlsGcd hσ` recovers `τ a - σ a`. -/
@[simp]
theorem hlsGcd_mul_hlsGenerator (hσ : σ ≠ τ) (a : A) :
    hlsGcd hσ * hlsGenerator hσ a = τ a - σ a :=
  hlsGcd_mul_hlsGeneratorFun hσ a

/-- The HLS generator `hlsGenerator hσ` is nonzero. -/
theorem hlsGenerator_ne_zero (hσ : σ ≠ τ) : hlsGenerator hσ ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := exists_delta_ne_zero hσ
  intro hz
  apply ha₀
  rw [← hlsGcd_mul_hlsGenerator hσ a₀, hz, zero_apply, mul_zero]

/-- Every common divisor of the values `{hlsGenerator hσ a | a : A}` is a unit. -/
theorem isUnit_of_dvd_hlsGenerator (hσ : σ ≠ τ) {d : A}
    (hd : ∀ a : A, d ∣ hlsGenerator hσ a) : IsUnit d :=
  isUnit_of_dvd_quot_ufdRangeGcd (fun a : A ↦ τ a - σ a) (exists_delta_ne_zero hσ)
    (hlsGenerator hσ) (hlsGcd_mul_hlsGenerator hσ) hd

/-- Theorem 6.1 (`theo HLS`, Hartwig–Larsson–Silvestrov): over a UFD `A` with `σ ≠ τ`, every
$(\sigma,\tau)$-derivation `X` is uniquely of the form `c • hlsGenerator hσ` for `c : A`. -/
theorem hls_existsUnique (hσ : σ ≠ τ) (X : SigmaTauDerivation K A A σ τ) :
    ∃! c : A, X = c • hlsGenerator hσ := by
  obtain ⟨a₀, ha₀⟩ := exists_delta_ne_zero hσ
  set Δ := hlsGenerator hσ
  have hΔa₀ : Δ a₀ ≠ 0 := by
    intro hz
    apply ha₀
    rw [← hlsGcd_mul_hlsGenerator hσ a₀]
    change hlsGcd hσ * Δ a₀ = 0
    rw [hz, mul_zero]
  have hX_symm : ∀ x : A, X x * Δ a₀ = Δ x * X a₀ := by
    intro x
    refine mul_left_cancel₀ (hlsGcd_ne_zero hσ) ?_
    have hlem := (isSymmetric_of_commRing X).mul_delta_eq_delta_mul_self x a₀
    calc
      hlsGcd hσ * (X x * Δ a₀) = X x * (hlsGcd hσ * Δ a₀) := by ring
      _ = X x * (τ a₀ - σ a₀) := by rw [hlsGcd_mul_hlsGenerator]
      _ = (τ x - σ x) * X a₀ := hlem
      _ = (hlsGcd hσ * Δ x) * X a₀ := by rw [hlsGcd_mul_hlsGenerator]
      _ = hlsGcd hσ * (Δ x * X a₀) := by ring
  obtain ⟨u, v, c, huv, hcu, hcv⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (Δ a₀) hΔa₀ (X a₀)
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hcu.symm ▸ hΔa₀)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (hcu.symm ▸ hΔa₀)
  have hnp : ∀ ⦃d⦄, d ∣ u → d ∣ v → ¬Prime d :=
    (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hu0).mp huv
  have hu_dvd_Δ : ∀ x : A, u ∣ Δ x := by
    intro x
    have hmul : u * X x = Δ x * v := by
      refine mul_left_cancel₀ hc0 ?_
      calc
        c * (u * X x) = X x * (c * u) := by ring
        _ = X x * Δ a₀ := by rw [hcu]
        _ = Δ x * X a₀ := hX_symm x
        _ = Δ x * (c * v) := by rw [hcv]
        _ = c * (Δ x * v) := by ring
    exact UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors hu0 hnp
      ⟨X x, hmul.symm⟩
  obtain ⟨u', hu'⟩ := isUnit_of_dvd_hlsGenerator hσ hu_dvd_Δ
  let c₀ : A := (u'⁻¹ : Aˣ) * v
  refine ⟨c₀, ?_, ?_⟩
  · ext x
    refine mul_right_cancel₀ hΔa₀ ?_
    rw [SigmaTauDerivation.smul_selfComm_apply, hX_symm x, ← hcv, ← hcu]
    calc
      Δ x * (c * v) = Δ x * (c * ((u' : A) * ((u'⁻¹ : Aˣ) * v))) := by
        rw [← mul_assoc (u' : A), Units.mul_inv, one_mul]
      _ = Δ x * (c * (u * ((u'⁻¹ : Aˣ) * v))) := by rw [hu']
      _ = (c₀ * Δ x) * (c * u) := by dsimp [c₀]; ring
  · rintro c₁ rfl
    have hev : (c₁ • Δ) a₀ = (c₀ • Δ) a₀ := by
      rw [← hcv, SigmaTauDerivation.smul_selfComm_apply]
      calc
        c * v = c * ((u' : A) * ((u'⁻¹ : Aˣ) * v)) := by
          rw [← mul_assoc (u' : A), Units.mul_inv, one_mul]
        _ = c * (u * c₀) := by dsimp [c₀]; rw [hu']
        _ = c₀ * (c * u) := by ring
        _ = c₀ * Δ a₀ := by rw [hcu]
    simp only [SigmaTauDerivation.smul_selfComm_apply] at hev
    exact mul_right_cancel₀ hΔa₀ hev

/-- The `A`-linear equivalence `A ≃ₗ[A] SigmaTauDerivation K A A σ τ` sending `c ↦ c • Δ`
(Theorem 6.1). -/
noncomputable def hlsEquiv (hσ : σ ≠ τ) : A ≃ₗ[A] SigmaTauDerivation K A A σ τ :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦ c • hlsGenerator hσ
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ (hlsGenerator hσ)
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    ⟨fun c₁ c₂ h ↦ by
        obtain ⟨c, _, huniq⟩ := hls_existsUnique hσ (c₁ • hlsGenerator hσ)
        exact (huniq c₁ rfl).trans (huniq c₂ h).symm,
     fun X ↦ by
        obtain ⟨c, hc, _⟩ := hls_existsUnique hσ X
        exact ⟨c, hc.symm⟩⟩

/-- Definitional formula for `hlsEquiv hσ`. -/
theorem hlsEquiv_def (hσ : σ ≠ τ) (c : A) :
    hlsEquiv hσ c = c • hlsGenerator hσ := by rfl

/-- Evaluating `hlsEquiv hσ` at `c` gives `c • hlsGenerator hσ`. -/
@[simp]
theorem hlsEquiv_apply (hσ : σ ≠ τ) (c : A) :
    hlsEquiv hσ c = c • hlsGenerator hσ := by rfl

/-- Evaluating `(hlsEquiv hσ).symm` at `hlsGenerator hσ` gives `1`. -/
@[simp]
theorem hlsEquiv_symm_apply_generator (hσ : σ ≠ τ) :
    (hlsEquiv hσ).symm (hlsGenerator hσ) = 1 := by
  simpa using (hlsEquiv hσ).symm_apply_apply (1 : A)

/-- Evaluating `(hlsEquiv hσ).symm` at `c • hlsGenerator hσ` recovers `c`. -/
theorem hlsEquiv_symm_apply_smul (hσ : σ ≠ τ) (c : A) :
    (hlsEquiv hσ).symm (c • hlsGenerator hσ) = c := by
  simp

/-- The singleton `A`-basis of `SigmaTauDerivation K A A σ τ` given by `hlsGenerator hσ`
(Theorem 6.1). -/
noncomputable def hlsBasis (hσ : σ ≠ τ) :
    Module.Basis (Fin 1) A (SigmaTauDerivation K A A σ τ) :=
  (Module.Basis.singleton (Fin 1) A).map (hlsEquiv hσ)

/-- Definitional formula for `hlsBasis hσ`. -/
theorem hlsBasis_def (hσ : σ ≠ τ) :
    hlsBasis hσ = (Module.Basis.singleton (Fin 1) A).map (hlsEquiv hσ) := by rfl

/-- Every basis vector `hlsBasis hσ i` equals `hlsGenerator hσ`. -/
@[simp]
theorem hlsBasis_apply (hσ : σ ≠ τ) (i : Fin 1) :
    hlsBasis hσ i = hlsGenerator hσ := by
  rw [hlsBasis_def]
  simp [Module.Basis.singleton_apply]

/-- The unique basis element `hlsBasis hσ 0` is `hlsGenerator hσ`. -/
theorem hlsBasis_zero (hσ : σ ≠ τ) : hlsBasis hσ 0 = hlsGenerator hσ :=
  hlsBasis_apply hσ 0

/-- Theorem 6.1 (`theo HLS`): over a UFD `A` with `σ ≠ τ`, `SigmaTauDerivation K A A σ τ` is a
free `A`-module of rank `1`. -/
theorem hls_free_rank_one (hσ : σ ≠ τ) :
    Module.Free A (SigmaTauDerivation K A A σ τ) ∧
      Module.finrank A (SigmaTauDerivation K A A σ τ) = 1 :=
  ⟨Module.Free.of_basis (hlsBasis hσ),
    (hlsEquiv hσ).symm.finrank_eq.trans (CommSemiring.finrank_self A)⟩

end TheoremHLS

/-! ### Proposition 6.2 and counterexamples -/

section Proposition62

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A] {σ τ : A →ₐ[K] A}

/-- Unconditional form of Lemma 2.7 over a commutative algebra `A`:
`(τ g₀ - σ g₀) * X f = X g₀ * (τ f - σ f)` for all `f, g₀ : A`. -/
theorem sigmaTauDerivation_delta_mul_eq (X : SigmaTauDerivation K A A σ τ) (f g₀ : A) :
    (τ g₀ - σ g₀) * X f = X g₀ * (τ f - σ f) := by
  rw [mul_comm (τ g₀ - σ g₀) (X f), mul_comm (X g₀) (τ f - σ f)]
  exact (isSymmetric_of_commRing X).mul_delta_eq_delta_mul_self f g₀

/-- The divisibility hypothesis in Proposition 6.2 holds unconditionally on any commutative
algebra `A`: `(τ g₀ - σ g₀) ∣ (τ f - σ f) * X g₀`. -/
theorem delta_dvd_delta_mul_of_comm (X : SigmaTauDerivation K A A σ τ) (f g₀ : A) :
    (τ g₀ - σ g₀) ∣ (τ f - σ f) * X g₀ :=
  ⟨X f, by rw [mul_comm (τ f - σ f) (X g₀)]; exact (sigmaTauDerivation_delta_mul_eq X f g₀).symm⟩

/-- Repaired Proposition 6.2 (`prop X der form`): if `τ g₀ - σ g₀` is regular, then any quotient
`q` solving `(τ g₀ - σ g₀) * q = X g₀ * (τ f - σ f)` equals `X f`. -/
theorem sigmaTauDerivation_eq_quot_of_isRegular {X : SigmaTauDerivation K A A σ τ} {g₀ : A}
    (hg₀ : IsRegular (τ g₀ - σ g₀)) {f q : A}
    (hq : (τ g₀ - σ g₀) * q = X g₀ * (τ f - σ f)) : X f = q :=
  hg₀.left ((sigmaTauDerivation_delta_mul_eq X f g₀).trans hq.symm)

/-- Repaired Proposition 6.2 (existence and uniqueness of quotient): when `τ g₀ - σ g₀` is
regular, there is a unique `q : A` satisfying `(τ g₀ - σ g₀) * q = X g₀ * (τ f - σ f)` (namely
`q = X f`). -/
theorem sigmaTauDerivation_existsUnique_quot_of_isRegular {X : SigmaTauDerivation K A A σ τ}
    {g₀ : A} (hg₀ : IsRegular (τ g₀ - σ g₀)) (f : A) :
    ∃! q : A, (τ g₀ - σ g₀) * q = X g₀ * (τ f - σ f) :=
  ⟨X f, sigmaTauDerivation_delta_mul_eq X f g₀,
    fun _ hq ↦ (sigmaTauDerivation_eq_quot_of_isRegular hg₀ hq).symm⟩

/-- Factoring `X` as `P₀ • deltaDerivation σ τ` from `X g₀ = P₀ * (τ g₀ - σ g₀)` when
`τ g₀ - σ g₀` is regular. -/
theorem sigmaTauDerivation_eq_smul_delta_of_dvd {X : SigmaTauDerivation K A A σ τ} {g₀ P₀ : A}
    (hg₀ : IsRegular (τ g₀ - σ g₀)) (hP₀ : X g₀ = P₀ * (τ g₀ - σ g₀)) :
    X = P₀ • deltaDerivation σ τ := by
  ext f
  refine sigmaTauDerivation_eq_quot_of_isRegular hg₀ ?_
  rw [SigmaTauDerivation.smul_selfComm_apply, deltaDerivation_apply, hP₀]
  ring

end Proposition62

section Counterexamples

/-- The product dilation endomorphism `(p, r) ↦ (p(2X), r(2X))` on `ℚ[X] × ℚ[X]`. -/
noncomputable def prodDilationSigma :
    Polynomial ℚ × Polynomial ℚ →ₐ[ℚ] Polynomial ℚ × Polynomial ℚ :=
  AlgHom.prodMap (dilationAlgHom (2 : ℚ)) (dilationAlgHom (2 : ℚ))

/-- Definitional formula for `prodDilationSigma`. -/
theorem prodDilationSigma_def :
    prodDilationSigma =
      AlgHom.prodMap (dilationAlgHom (2 : ℚ)) (dilationAlgHom (2 : ℚ)) := by rfl

/-- Evaluating `prodDilationSigma` applies `dilationAlgHom 2` to each coordinate. -/
@[simp]
theorem prodDilationSigma_apply (f : Polynomial ℚ × Polynomial ℚ) :
    prodDilationSigma f = (dilationAlgHom (2 : ℚ) f.1, dilationAlgHom (2 : ℚ) f.2) := by rfl

/-- The $(\sigma,\mathrm{id})$-derivation `(p, r) ↦ (D_2(p), 0)` on `ℚ[X] × ℚ[X]`, where
`σ = prodDilationSigma`. -/
noncomputable def prodLeftJacksonDerivation :
    SigmaTauDerivation ℚ (Polynomial ℚ × Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ)
      prodDilationSigma (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) where
  toLinearMap :=
    { toFun := fun f ↦ (jacksonDerivation (2 : ℚ) f.1, 0)
      map_add' := fun f g ↦ by ext <;> simp
      map_smul' := fun r f ↦ by ext <;> simp }
  leibniz' f g := by
    ext
    · simp
    · simp

/-- Evaluating `prodLeftJacksonDerivation` at `f` gives `(jacksonDerivation 2 f.1, 0)`. -/
@[simp]
theorem prodLeftJacksonDerivation_apply (f : Polynomial ℚ × Polynomial ℚ) :
    prodLeftJacksonDerivation f = (jacksonDerivation (2 : ℚ) f.1, 0) := by rfl

/-- Simple counterexample to unamended Proposition 6.2 when `τ g₀ - σ g₀ = 0`:
on `ℚ[X]` with `σ = dilationAlgHom 2`, `τ = id`, `X = jacksonDerivation 2`, and `g₀ = 1`, we
have `δ(1) = 0`, `δ(1) ∣ δ(f) * X(1)` for all `f`, and `0` satisfies `δ(1) * 0 = X(1) * δ(f)`,
yet `X ≠ 0` (`X X = 1`). -/
theorem prop62_counterexample_zero :
    (AlgHom.id ℚ (Polynomial ℚ) 1 - dilationAlgHom (2 : ℚ) 1 = 0) ∧
      (∀ f : Polynomial ℚ,
        (AlgHom.id ℚ (Polynomial ℚ) 1 - dilationAlgHom (2 : ℚ) 1) ∣
          (AlgHom.id ℚ (Polynomial ℚ) f - dilationAlgHom (2 : ℚ) f) *
            jacksonDerivation (2 : ℚ) 1) ∧
      (∀ f : Polynomial ℚ,
        (AlgHom.id ℚ (Polynomial ℚ) 1 - dilationAlgHom (2 : ℚ) 1) * 0 =
          jacksonDerivation (2 : ℚ) 1 *
            (AlgHom.id ℚ (Polynomial ℚ) f - dilationAlgHom (2 : ℚ) f)) ∧
      jacksonDerivation (2 : ℚ) ≠ 0 := by
  have h1 : jacksonDerivation (2 : ℚ) 1 = 0 := by simp
  have hδ1 : AlgHom.id ℚ (Polynomial ℚ) 1 - dilationAlgHom (2 : ℚ) 1 = 0 := by simp
  refine ⟨hδ1, fun f ↦ ?_, fun f ↦ ?_, fun hzero ↦ ?_⟩
  · rw [hδ1, h1, mul_zero]
  · rw [hδ1, h1, zero_mul, zero_mul]
  · have hX := congrArg (fun D : SigmaTauDerivation ℚ (Polynomial ℚ) (Polynomial ℚ)
        (dilationAlgHom (2 : ℚ)) (AlgHom.id ℚ (Polynomial ℚ)) ↦ D Polynomial.X) hzero
    simp only [jacksonDerivation_X, zero_apply] at hX
    exact one_ne_zero hX

private theorem isRegularPair_prodDilationSigma_id :
    IsRegularPair prodDilationSigma (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) := by
  rw [isRegularPair_iff]
  refine ⟨(Polynomial.X, Polynomial.X), ?_⟩
  have h1 : (-Polynomial.X : Polynomial ℚ) ≠ 0 := neg_ne_zero.mpr Polynomial.X_ne_zero
  have hreg : IsRegular (-Polynomial.X : Polynomial ℚ) := IsRegular.of_ne_zero h1
  have hval : AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) (Polynomial.X, Polynomial.X) -
      prodDilationSigma (Polynomial.X, Polynomial.X) = (-Polynomial.X, -Polynomial.X) := by
    ext <;> simp <;> ring
  rw [hval]
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · refine Prod.ext ?_ ?_
    · exact hreg.left (congrArg Prod.fst hab)
    · exact hreg.left (congrArg Prod.snd hab)
  · refine Prod.ext ?_ ?_
    · exact hreg.right (congrArg Prod.fst hab)
    · exact hreg.right (congrArg Prod.snd hab)

/-- Sharp counterexample to unamended Proposition 6.2 even for a regular pair with `δ(g₀) ≠ 0`:
on `ℚ[X] × ℚ[X]` with `σ = prodDilationSigma`, `τ = id`, and `g₀ = (0, X)`, `(σ, τ)` is regular,
`δ(g₀) ≠ 0`, `prodLeftJacksonDerivation` and `0` satisfy `X g₀ = 0`, `δ(g₀) ∣ δ(f) * X g₀`, and
`δ(g₀) * 0 = X g₀ * δ(f)`, yet `prodLeftJacksonDerivation (X, 0) = (1, 0) ≠ (0, 0)`. -/
theorem prop62_counterexample_regular_pair :
    IsRegularPair prodDilationSigma (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) ∧
      (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) (0, Polynomial.X) -
        prodDilationSigma (0, Polynomial.X) ≠ 0) ∧
      prodLeftJacksonDerivation (0, Polynomial.X) = 0 ∧
      (∀ f : Polynomial ℚ × Polynomial ℚ,
        (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) (0, Polynomial.X) -
          prodDilationSigma (0, Polynomial.X)) ∣
            (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) f - prodDilationSigma f) *
              prodLeftJacksonDerivation (0, Polynomial.X)) ∧
      (∀ f : Polynomial ℚ × Polynomial ℚ,
        (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) (0, Polynomial.X) -
          prodDilationSigma (0, Polynomial.X)) * 0 =
            prodLeftJacksonDerivation (0, Polynomial.X) *
              (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) f - prodDilationSigma f)) ∧
      prodLeftJacksonDerivation (Polynomial.X, 0) ≠
        (0 : SigmaTauDerivation ℚ (Polynomial ℚ × Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ)
          prodDilationSigma (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ))) (Polynomial.X, 0) := by
  have hg₀ : prodLeftJacksonDerivation (0, Polynomial.X) = 0 := by ext <;> simp
  refine ⟨isRegularPair_prodDilationSigma_id, ?_, hg₀, fun f ↦ ?_, fun f ↦ ?_, ?_⟩
  · intro h0
    have hsnd := congrArg Prod.snd h0
    simp only [AlgHom.coe_id, id_eq, Prod.snd_sub, prodDilationSigma_apply, dilationAlgHom_X,
      Prod.snd_zero] at hsnd
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hsnd
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_mul, mul_one,
      Polynomial.coeff_zero] at hc
    norm_num at hc
  · rw [hg₀, mul_zero]
    exact dvd_zero _
  · rw [hg₀, mul_zero, zero_mul]
  · intro heq
    have hfst := congrArg Prod.fst heq
    simp at hfst

end Counterexamples

/-! ### Corollary 6.3 and counterexample -/

section Corollary63

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A] {σ τ : A →ₐ[K] A}

/-- Forward direction of Corollary 6.3: if `X` is inner over a commutative algebra `A`, then
`τ g₀ - σ g₀` divides `X g₀` for every `g₀ : A`. -/
theorem SigmaTauDerivation.IsInner.delta_dvd {X : SigmaTauDerivation K A A σ τ}
    (hX : X.IsInner) (g₀ : A) : τ g₀ - σ g₀ ∣ X g₀ := by
  rw [SigmaTauDerivation.isInner_iff] at hX
  rcases hX with ⟨m₀, rfl⟩
  refine ⟨m₀, ?_⟩
  rw [SigmaTauDerivation.innerDerivation_self_apply]
  ring

/-- Repaired converse of Corollary 6.3 (`cor X der form`): if `τ g₀ - σ g₀` is regular and
divides `X g₀`, then `X` is inner. -/
theorem SigmaTauDerivation.isInner_of_isRegular_delta_dvd {X : SigmaTauDerivation K A A σ τ}
    {g₀ : A} (hg₀ : IsRegular (τ g₀ - σ g₀)) (hdvd : τ g₀ - σ g₀ ∣ X g₀) :
    X.IsInner := by
  rcases hdvd with ⟨P₀, hP₀⟩
  have hX : X = P₀ • deltaDerivation σ τ :=
    sigmaTauDerivation_eq_smul_delta_of_dvd hg₀ (hP₀.trans (mul_comm _ _))
  rw [SigmaTauDerivation.isInner_iff]
  refine ⟨P₀, ?_⟩
  ext f
  rw [hX, SigmaTauDerivation.smul_selfComm_apply, deltaDerivation_apply,
    SigmaTauDerivation.innerDerivation_self_apply]
  ring

/-- Characterization of innerness for a regular pair `(σ, τ)` on a commutative algebra `A`
(repaired Corollary 6.3). -/
theorem SigmaTauDerivation.isInner_iff_exists_isRegular_delta_dvd
    (hreg : IsRegularPair σ τ) (X : SigmaTauDerivation K A A σ τ) :
    X.IsInner ↔ ∃ g₀ : A, IsRegular (τ g₀ - σ g₀) ∧ τ g₀ - σ g₀ ∣ X g₀ := by
  constructor
  · intro hX
    rw [isRegularPair_iff] at hreg
    rcases hreg with ⟨g₀, hg₀⟩
    exact ⟨g₀, hg₀, hX.delta_dvd g₀⟩
  · rintro ⟨g₀, hg₀, hdvd⟩
    exact SigmaTauDerivation.isInner_of_isRegular_delta_dvd hg₀ hdvd

/-- Sharp counterexample to unamended Corollary 6.3: on `ℚ[X] × ℚ[X]` with
`σ = prodDilationSigma`, `τ = id`, and `g₀ = (0, X)`, `(σ, τ)` is regular, `δ(g₀) ≠ 0`, and
`δ(g₀) ∣ X g₀`, yet `prodLeftJacksonDerivation` is not inner. -/
theorem cor63_counterexample_regular_pair :
    IsRegularPair prodDilationSigma (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) ∧
      (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) (0, Polynomial.X) -
        prodDilationSigma (0, Polynomial.X) ≠ 0) ∧
      (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ) (0, Polynomial.X) -
        prodDilationSigma (0, Polynomial.X)) ∣
          prodLeftJacksonDerivation (0, Polynomial.X) ∧
      ¬ prodLeftJacksonDerivation.IsInner := by
  refine ⟨prop62_counterexample_regular_pair.1, prop62_counterexample_regular_pair.2.1, ?_, ?_⟩
  · rw [prop62_counterexample_regular_pair.2.2.1]
    exact dvd_zero _
  · rw [SigmaTauDerivation.isInner_iff]
    rintro ⟨m₀, hm₀⟩
    have hX := congrArg (fun D : SigmaTauDerivation ℚ (Polynomial ℚ × Polynomial ℚ)
        (Polynomial ℚ × Polynomial ℚ) prodDilationSigma
        (AlgHom.id ℚ (Polynomial ℚ × Polynomial ℚ)) ↦ (D (Polynomial.X, 0)).1.coeff 0) hm₀
    simp only [prodLeftJacksonDerivation_apply, jacksonDerivation_X,
      AddMonoidAlgebra.coeff_one_zero, SigmaTauDerivation.innerDerivation_self_apply,
      AlgHom.coe_id, id_eq, Prod.fst_sub, Prod.fst_mul, prodDilationSigma_apply,
      dilationAlgHom_X, Polynomial.coeff_sub] at hX
    have h1 : (m₀.1 * Polynomial.X).coeff 0 = 0 := by simp
    have h2 : (Polynomial.C (2 : ℚ) * Polynomial.X * m₀.1).coeff 0 = 0 := by
      rw [mul_assoc, mul_comm Polynomial.X m₀.1, ← mul_assoc]
      simp
    rw [h1, h2, sub_zero] at hX
    exact one_ne_zero hX

end Corollary63

/-! ### Application to $q$-dilations on `Polynomial K` -/

section PolynomialDilation

variable {K : Type*}

/-- Every difference `p - p(qX)` in `Polynomial K` is divisible by `(1 - q) * X`. -/
theorem dilation_delta_dvd [CommRing K] (q : K) (p : Polynomial K) :
    Polynomial.C (1 - q) * Polynomial.X ∣ p - dilationAlgHom q p := by
  refine ⟨jacksonDerivation q p, ?_⟩
  have h := mul_jacksonDerivation q p
  symm
  calc
    Polynomial.C (1 - q) * Polynomial.X * jacksonDerivation q p
        = -((Polynomial.C (q - 1) * Polynomial.X) * jacksonDerivation q p) := by
          rw [← neg_mul, ← neg_mul, ← Polynomial.C_neg, neg_sub]
    _ = -(dilationAlgHom q p - p) := by rw [h]
    _ = p - dilationAlgHom q p := neg_sub _ _

/-- For `q ≠ 1` over a commutative ring, `dilationAlgHom q` is not the identity. -/
theorem dilationAlgHom_ne_id [CommRing K] {q : K} (hq : q ≠ 1) :
    dilationAlgHom q ≠ AlgHom.id K (Polynomial K) := by
  intro heq
  have hX := congrArg (fun φ : Polynomial K →ₐ[K] Polynomial K ↦ (φ Polynomial.X).coeff 1) heq
  simp only [dilationAlgHom_X, AlgHom.coe_id, id_eq, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, mul_one] at hX
  exact hq hX

/-- In `Polynomial K` over a field `K` with `q ≠ 1`, the HLS greatest common divisor of
`(id - dilationAlgHom q)(K[X])` is associated to `(1 - q) * X`. -/
theorem associated_hlsGcd_dilation [Field K] {q : K} (hq : q ≠ 1) :
    Associated (hlsGcd (dilationAlgHom_ne_id hq)) (Polynomial.C (1 - q) * Polynomial.X) := by
  refine associated_of_dvd_dvd ?_ ?_
  · have hd := hlsGcd_dvd_delta (dilationAlgHom_ne_id hq) Polynomial.X
    simpa only [AlgHom.coe_id, id_eq, dilationAlgHom_X, Polynomial.C_sub, Polynomial.C_1,
      sub_mul, one_mul] using hd
  · refine dvd_hlsGcd (dilationAlgHom_ne_id hq) fun p ↦ ?_
    exact dilation_delta_dvd q p

private theorem isRegular_dilation_delta_X [CommRing K] [IsDomain K] {q : K} (hq : q ≠ 1) :
    IsRegular
      (AlgHom.id K (Polynomial K) Polynomial.X - dilationAlgHom q Polynomial.X) := by
  have hval : AlgHom.id K (Polynomial K) Polynomial.X - dilationAlgHom q Polynomial.X =
      Polynomial.C (1 - q) * Polynomial.X := by
    simp only [AlgHom.coe_id, id_eq, dilationAlgHom_X, Polynomial.C_sub, Polynomial.C_1,
      sub_mul, one_mul]
  rw [hval]
  refine IsRegular.of_ne_zero (mul_ne_zero ?_ Polynomial.X_ne_zero)
  exact Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hq.symm)

/-- On `Polynomial K` over a domain `K` with `q ≠ 1`, every `(dilationAlgHom q, id)`-derivation
is `X Polynomial.X • jacksonDerivation q` (eq. 6.2). -/
theorem polynomial_dilation_sigmaTauDerivation_eq_smul_jackson
    [CommRing K] [IsDomain K] {q : K} (hq : q ≠ 1)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (dilationAlgHom q) (AlgHom.id K (Polynomial K))) :
    X = X Polynomial.X • jacksonDerivation q := by
  refine SigmaTauDerivation.ext fun p ↦ ?_
  refine sigmaTauDerivation_eq_quot_of_isRegular (isRegular_dilation_delta_X hq) ?_
  have hval : AlgHom.id K (Polynomial K) Polynomial.X - dilationAlgHom q Polynomial.X =
      Polynomial.C (1 - q) * Polynomial.X := by
    simp only [AlgHom.coe_id, id_eq, dilationAlgHom_X, Polynomial.C_sub, Polynomial.C_1,
      sub_mul, one_mul]
  obtain ⟨r, hr⟩ := dilation_delta_dvd q p
  have hmul_j : Polynomial.C (1 - q) * Polynomial.X * jacksonDerivation q p =
      p - dilationAlgHom q p := by
    have hm := mul_jacksonDerivation q p
    calc
      Polynomial.C (1 - q) * Polynomial.X * jacksonDerivation q p
          = -((Polynomial.C (q - 1) * Polynomial.X) * jacksonDerivation q p) := by
            rw [← neg_mul, ← neg_mul, ← Polynomial.C_neg, neg_sub]
      _ = -(dilationAlgHom q p - p) := by rw [hm]
      _ = p - dilationAlgHom q p := neg_sub _ _
  have hr' : jacksonDerivation q p = r := by
    refine mul_left_cancel₀ (IsRegular.ne_zero (isRegular_dilation_delta_X hq)) ?_
    rw [hval, hmul_j, hr]
  rw [SigmaTauDerivation.smul_selfComm_apply, hval, hr']
  calc
    (Polynomial.C (1 - q) * Polynomial.X) * (X Polynomial.X * r)
        = X Polynomial.X * ((Polynomial.C (1 - q) * Polynomial.X) * r) := by ring
    _ = X Polynomial.X * (p - dilationAlgHom q p) := by rw [← hr]

/-- Over a field `K` with `q ≠ 1`, a `(dilationAlgHom q, id)`-derivation `X` on `Polynomial K`
is inner if and only if `Polynomial.X ∣ X Polynomial.X` (Corollary 6.3 applied to `K[X]`). -/
theorem polynomial_dilation_isInner_iff_X_dvd [Field K] {q : K} (hq : q ≠ 1)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (dilationAlgHom q) (AlgHom.id K (Polynomial K))) :
    X.IsInner ↔ Polynomial.X ∣ X Polynomial.X := by
  have hval : AlgHom.id K (Polynomial K) Polynomial.X - dilationAlgHom q Polynomial.X =
      Polynomial.C (1 - q) * Polynomial.X := by
    simp only [AlgHom.coe_id, id_eq, dilationAlgHom_X, Polynomial.C_sub, Polynomial.C_1,
      sub_mul, one_mul]
  constructor
  · intro hX
    have hd := hX.delta_dvd Polynomial.X
    rw [hval] at hd
    exact dvd_trans (dvd_mul_left _ _) hd
  · intro hd
    refine SigmaTauDerivation.isInner_of_isRegular_delta_dvd (isRegular_dilation_delta_X hq) ?_
    rw [hval]
    rcases hd with ⟨r, hr⟩
    refine ⟨Polynomial.C (1 - q)⁻¹ * r, ?_⟩
    have hq0 : (1 - q) ≠ 0 := sub_ne_zero.mpr hq.symm
    symm
    calc
      (Polynomial.C (1 - q) * Polynomial.X) * (Polynomial.C (1 - q)⁻¹ * r)
          = (Polynomial.C (1 - q) * Polynomial.C (1 - q)⁻¹) * (Polynomial.X * r) := by ring
      _ = Polynomial.C ((1 - q) * (1 - q)⁻¹) * X Polynomial.X := by rw [← Polynomial.C_mul, hr]
      _ = X Polynomial.X := by rw [mul_inv_cancel₀ hq0, Polynomial.C_1, one_mul]

/-- Over a field `K` with `q ≠ 1`, a `(dilationAlgHom q, id)`-derivation `X` on `Polynomial K`
is inner if and only if the constant term `(X Polynomial.X).coeff 0` is `0`. -/
theorem polynomial_dilation_isInner_iff_coeff_zero [Field K] {q : K} (hq : q ≠ 1)
    (X : SigmaTauDerivation K (Polynomial K) (Polynomial K)
      (dilationAlgHom q) (AlgHom.id K (Polynomial K))) :
    X.IsInner ↔ (X Polynomial.X).coeff 0 = 0 :=
  (polynomial_dilation_isInner_iff_X_dvd hq X).trans Polynomial.X_dvd_iff

/-- Recovering outerness of `jacksonDerivation q` (`q ≠ 1`) from
`polynomial_dilation_isInner_iff_coeff_zero` and
`(jacksonDerivation q Polynomial.X).coeff 0 = 1`. -/
theorem not_isInner_jacksonDerivation_of_ne_one [Field K] {q : K} (hq : q ≠ 1) :
    ¬ (jacksonDerivation q).IsInner := by
  rw [polynomial_dilation_isInner_iff_coeff_zero hq, jacksonDerivation_X,
    AddMonoidAlgebra.coeff_one_zero]
  exact one_ne_zero

end PolynomialDilation

end Papers.arxiv_2304_08918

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

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2307_07823.WeightedVeronese
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Automorphisms of Weighted Veronese Subalgebras of Polynomial Algebras

This module formalizes the polynomial automorphism core of Sections 4 and 5 of
Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev,
*Automorphisms of Veronese subalgebras of polynomial algebras and free Poisson algebras*
(`arXiv:2307.07823v1`):

1. **`ZMod d`-graded polynomial automorphisms**: `IsModGradedAlgEquiv w d β` characterizes
   `K`-algebra automorphisms `β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K` preserving each
   homogeneous component `weightedModSubmodule K w d r`, forming the subgroup
   `modGradedAlgEquivSubgroup K w d` and restricting via `veroneseRestrictAlgEquivHom` to
   `weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d`.
2. **Kernel identification**: when `1 ≤ d`, `Nonempty ι`, and `w = fun _ ↦ 1`, the kernel of
   `veroneseRestrictAlgEquivHom` is precisely the subgroup of scalar dilations `X j ↦ u • X j`
   for `d`-th roots of unity `u ∈ rootUnitSubgroup K d`.
3. **Lifting automorphisms from weighted Veronese subalgebras**: over a field `K` closed under
   taking `d`-th roots (`∀ c : K, ∃ r : K, r ^ d = c`), when `1 ≤ d` and there exist distinct
   indices `i₁ ≠ i₂` of weight `1`, every `K`-algebra automorphism `α` of
   `weightedVeroneseSubalgebra K w d` extends to a `K`-algebra automorphism `β` of
   `MvPolynomial ι K` graded up to a unit twist `r : (ZMod d)ˣ`; when `w = fun _ ↦ 1`, `r = 1`,
   so `β` is `d`-graded (`IsModGradedAlgEquiv (fun _ ↦ 1) d β`), yielding the quotient
   isomorphism `(weightedVeroneseSubalgebra K (fun _ ↦ 1) d ≃ₐ[K] ...) ≃*
   modGradedAlgEquivSubgroup K (fun _ ↦ 1) d ⧸ ...`.

## Main declarations

- `algEquivRestrictSubalgebra`, `IsModGradedAlgEquiv`, `IsModGradedAlgEquiv.iff_forall_X`,
  `modGradedAlgEquivSubgroup`, `veroneseRestrictAlgEquivHom`.
- `rootUnitSubgroup`, `scalarAlgEquivHom`, `ker_veroneseRestrictAlgEquivHom_eq_range`.
- `exists_weightedVeronese_algEquiv_extension`,
  `exists_isModGradedAlgEquiv_veronese_extension`,
  `veroneseAlgEquivQuotientEquiv`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Theorem 1 (`main.tex:435`): polynomial core (`exists_weightedVeronese_algEquiv_extension`).
- Corollary 4 (`main.tex:610`) and Corollary 5 (`main.tex:618`):
  `exists_isModGradedAlgEquiv_veronese_extension`, `veroneseAlgEquivQuotientEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07823

open MvPolynomial
open scoped nonZeroDivisors

/-! ### 1. Restricting automorphisms and `ZMod d`-graded polynomial automorphisms -/

section ModGradedAlgEquiv

/-- Restricting an `R`-algebra automorphism `β : B ≃ₐ[R] B` to an invariant `R`-subalgebra `A ≤ B`
whose inverse also preserves `A`. -/
@[expose]
def algEquivRestrictSubalgebra {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (β : B ≃ₐ[R] B) (A : Subalgebra R B)
    (hβ : ∀ a ∈ A, β a ∈ A) (hβ_inv : ∀ a ∈ A, β.symm a ∈ A) : A ≃ₐ[R] A where
  toFun a := ⟨β a.1, hβ a.1 a.2⟩
  invFun a := ⟨β.symm a.1, hβ_inv a.1 a.2⟩
  left_inv a := Subtype.ext (β.symm_apply_apply a.1)
  right_inv a := Subtype.ext (β.apply_symm_apply a.1)
  map_mul' a b := Subtype.ext (map_mul β a.1 b.1)
  map_add' a b := Subtype.ext (map_add β a.1 b.1)
  commutes' r := Subtype.ext (β.commutes r)

/-- Definitional characterization of `algEquivRestrictSubalgebra` on underlying elements. -/
@[simp, grind =]
theorem coe_algEquivRestrictSubalgebra_apply {R B : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] (β : B ≃ₐ[R] B) (A : Subalgebra R B)
    (hβ : ∀ a ∈ A, β a ∈ A) (hβ_inv : ∀ a ∈ A, β.symm a ∈ A) (a : A) :
    (algEquivRestrictSubalgebra β A hβ hβ_inv a : B) = β a := by rfl

/-- A `K`-algebra automorphism `β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K` is `d`-graded
(with respect to weights `w : ι → ℕ`) if it preserves each `ZMod d`-homogeneous submodule
`weightedModSubmodule K w d r`. -/
@[expose]
def IsModGradedAlgEquiv {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ)
    (β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) : Prop :=
  ∀ (r : ZMod d) (p : MvPolynomial ι K),
    p ∈ weightedModSubmodule K w d r → β p ∈ weightedModSubmodule K w d r

/-- Definitional characterization of `IsModGradedAlgEquiv`. -/
theorem isModGradedAlgEquiv_def {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ)
    (β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) :
    IsModGradedAlgEquiv w d β ↔
      ∀ (r : ZMod d) (p : MvPolynomial ι K),
        p ∈ weightedModSubmodule K w d r → β p ∈ weightedModSubmodule K w d r := by
  exact Iff.rfl

/-- An algebra endomorphism `φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K` satisfies
`φ (weightedModSubmodule K w d r) ≤ weightedModSubmodule K w d (u * r)` iff
`φ (X j) ∈ weightedModSubmodule K w d (u * (w j : ZMod d))` for all `j : ι`. -/
theorem algHom_maps_weightedModSubmodule_iff {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ)
    (d : ℕ) (u : ZMod d) (φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) :
    (∀ (r : ZMod d) (p : MvPolynomial ι K),
      p ∈ weightedModSubmodule K w d r → φ p ∈ weightedModSubmodule K w d (u * r)) ↔
      ∀ j : ι, φ (X j) ∈ weightedModSubmodule K w d (u * (w j : ZMod d)) := by
  constructor
  · intro h j
    exact h (w j : ZMod d) (X j) (isWeightedHomogeneous_X K (fun i ↦ (w i : ZMod d)) j)
  · intro hX r p hp
    rw [mem_weightedHomogeneousSubmodule] at hp
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ hp' hq' => rw [map_add]; exact Submodule.add_mem _ hp' hq'
    | monomial m c hm =>
      have hmon_eq : monomial m c = C c * monomial m (1 : K) := by
        rw [C_mul_monomial, mul_one]
      rw [hmon_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, ← smul_eq_C_mul]
      refine Submodule.smul_mem _ c ?_
      clear hmon_eq
      revert r
      induction m using Finsupp.induction with
      | zero =>
        intro r hm
        rw [monomial_zero', map_one C, map_one φ]
        have hr0 : r = 0 := by simpa [Finsupp.weight_apply] using hm.symm
        rw [hr0, mul_zero]
        exact isWeightedHomogeneous_one K (fun i ↦ (w i : ZMod d))
      | single_add j k m _ _ ih =>
        intro r hm
        have hsingle : Finsupp.weight (fun l ↦ (w l : ZMod d)) (Finsupp.single j k) =
            k • (w j : ZMod d) := by simp [Finsupp.weight_apply]
        have hm' : k • (w j : ZMod d) + Finsupp.weight (fun l ↦ (w l : ZMod d)) m = r := by
          simpa [map_add, hsingle] using hm
        rw [monomial_single_add, map_mul, map_pow, ← hm', mul_add]
        have hpow : φ (X j) ^ k ∈ weightedModSubmodule K w d (u * (k • (w j : ZMod d))) := by
          have hp := (hX j).pow k
          simpa [nsmul_eq_mul, mul_left_comm, mul_comm] using hp
        exact hpow.mul (ih (Finsupp.weight (fun l ↦ (w l : ZMod d)) m) rfl)

/-- `IsModGradedAlgEquiv w d β` holds iff `β (X j) ∈ weightedModSubmodule K w d (w j : ZMod d)`
for every variable `j : ι`. -/
theorem IsModGradedAlgEquiv.iff_forall_X {K : Type*} [Field K] {ι : Type*} {w : ι → ℕ} {d : ℕ}
    {β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K} :
    IsModGradedAlgEquiv w d β ↔
      ∀ j : ι, β (X j) ∈ weightedModSubmodule K w d (w j : ZMod d) := by
  simpa [IsModGradedAlgEquiv] using
    algHom_maps_weightedModSubmodule_iff w d 1 (β : MvPolynomial ι K →ₐ[K] MvPolynomial ι K)

/-- The identity automorphism is `d`-graded. -/
theorem isModGradedAlgEquiv_refl {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ) :
    IsModGradedAlgEquiv w d (AlgEquiv.refl : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) :=
  fun _ _ hp ↦ hp

/-- The composition of two `d`-graded automorphisms is `d`-graded. -/
theorem IsModGradedAlgEquiv.trans {K : Type*} [Field K] {ι : Type*} {w : ι → ℕ} {d : ℕ}
    {β₁ β₂ : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K}
    (h₁ : IsModGradedAlgEquiv w d β₁) (h₂ : IsModGradedAlgEquiv w d β₂) :
    IsModGradedAlgEquiv w d (β₁.trans β₂) :=
  fun r p hp ↦ h₂ r (β₁ p) (h₁ r p hp)

/-- The inverse of a `d`-graded automorphism is `d`-graded. -/
theorem IsModGradedAlgEquiv.symm {K : Type*} [Field K] {ι : Type*} {w : ι → ℕ} {d : ℕ}
    {β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K} (h : IsModGradedAlgEquiv w d β) :
    IsModGradedAlgEquiv w d β.symm := by
  classical
  intro r p hp
  let wm : ι → ZMod d := fun j ↦ (w j : ZMod d)
  let q := β.symm p
  have hfin : (fun s ↦ weightedHomogeneousComponent wm s q).HasFiniteSupport :=
    weightedHomogeneousComponent_finsupp q
  have hnotmem : ∀ s, s ∉ hfin.toFinset → weightedHomogeneousComponent wm s q = 0 := fun s hs ↦ by
    contrapose! hs; exact hfin.mem_toFinset.mpr hs
  have hq_sum : ∑ s ∈ hfin.toFinset, weightedHomogeneousComponent wm s q = q := by
    rw [← finsum_eq_sum _ hfin]; exact sum_weightedHomogeneousComponent wm q
  have hp_eq : ∑ s ∈ hfin.toFinset, β (weightedHomogeneousComponent wm s q) = p := by
    rw [← map_sum, hq_sum]; exact β.apply_symm_apply p
  have hzero : ∀ s ∈ hfin.toFinset, s ≠ r → weightedHomogeneousComponent wm s q = 0 := by
    intro s _ hsr
    have hcomp : weightedHomogeneousComponent wm s p = 0 :=
      IsWeightedHomogeneous.weightedHomogeneousComponent_ne s hp hsr
    rw [← hp_eq, map_sum, Finset.sum_eq_single s] at hcomp
    · have hmem : β (weightedHomogeneousComponent wm s q) ∈ weightedModSubmodule K w d s :=
        h s _ (weightedHomogeneousComponent_mem wm q s)
      rw [hmem.weightedHomogeneousComponent_same] at hcomp
      exact β.injective (hcomp.trans (map_zero β).symm)
    · intro t _ hts
      have hmem : β (weightedHomogeneousComponent wm t q) ∈ weightedModSubmodule K w d t :=
        h t _ (weightedHomogeneousComponent_mem wm q t)
      exact hmem.weightedHomogeneousComponent_ne s hts.symm
    · intro hs_not; rw [hnotmem s hs_not, map_zero, map_zero]
  have hq_eq : q = weightedHomogeneousComponent wm r q :=
    hq_sum.symm.trans (Finset.sum_eq_single r (fun s hs hsr ↦ hzero s hs hsr) (hnotmem r))
  change q ∈ weightedModSubmodule K w d r
  rw [hq_eq]
  exact weightedHomogeneousComponent_mem wm q r

/-- A `d`-graded automorphism preserves `weightedVeroneseSubalgebra K w d`. -/
theorem IsModGradedAlgEquiv.apply_mem_weightedVeroneseSubalgebra {K : Type*} [Field K] {ι : Type*}
    {w : ι → ℕ} {d : ℕ} {β : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K}
    (h : IsModGradedAlgEquiv w d β) {f : MvPolynomial ι K}
    (hf : f ∈ weightedVeroneseSubalgebra K w d) :
    β f ∈ weightedVeroneseSubalgebra K w d := by
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero] at hf ⊢
  exact h 0 f hf

/-- The subgroup of `d`-graded `K`-algebra automorphisms of `MvPolynomial ι K`. -/
@[expose]
noncomputable def modGradedAlgEquivSubgroup (K : Type*) [Field K] {ι : Type*} (w : ι → ℕ)
    (d : ℕ) :
    Subgroup (MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) where
  carrier := { β | IsModGradedAlgEquiv w d β }
  mul_mem' h₁ h₂ := h₂.trans h₁
  one_mem' := isModGradedAlgEquiv_refl w d
  inv_mem' h := h.symm

/-- Restricting `d`-graded automorphisms of `MvPolynomial ι K` to `weightedVeroneseSubalgebra K w d`
defines a group homomorphism. -/
@[expose]
noncomputable def veroneseRestrictAlgEquivHom (K : Type*) [Field K] {ι : Type*} (w : ι → ℕ)
    (d : ℕ) :
    modGradedAlgEquivSubgroup K w d →*
      (weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d) where
  toFun β := algEquivRestrictSubalgebra β.1 (weightedVeroneseSubalgebra K w d)
    (fun _ hf ↦ β.2.apply_mem_weightedVeroneseSubalgebra hf)
    (fun _ hf ↦ β.2.symm.apply_mem_weightedVeroneseSubalgebra hf)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

end ModGradedAlgEquiv

/-! ### 2. Kernel of restriction on uniform-weight Veronese subalgebras -/

section KernelUniform

/-- The subgroup of `d`-th roots of unity in `Kˣ`. -/
@[expose]
def rootUnitSubgroup (K : Type*) [Field K] (d : ℕ) : Subgroup Kˣ where
  carrier := { u | u ^ d = 1 }
  mul_mem' {u v} hu hv := show (u * v) ^ d = 1 by rw [mul_pow, hu, hv, one_mul]
  one_mem' := one_pow d
  inv_mem' {u} hu := show u⁻¹ ^ d = 1 by rw [inv_pow, hu, inv_one]

/-- The scalar dilation automorphism `X j ↦ u • X j` of `MvPolynomial ι K` for `u : Kˣ`. -/
noncomputable def scalarMvAlgEquiv (K : Type*) [Field K] (ι : Type*) (u : Kˣ) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ C (u : K) * X j)
    (aeval fun j ↦ C ((u⁻¹ : Kˣ) : K) * X j)
    (by
      ext j
      simp [← C_mul, ← mul_assoc])
    (by
      ext j
      simp [← C_mul, ← mul_assoc])

@[simp, grind =]
theorem scalarMvAlgEquiv_X (K : Type*) [Field K] (ι : Type*) (u : Kˣ) (j : ι) :
    scalarMvAlgEquiv K ι u (X j) = C (u : K) * X j := by
  simp [scalarMvAlgEquiv]

/-- For `u ∈ rootUnitSubgroup K d`, `scalarMvAlgEquiv K ι u` is `d`-graded for uniform
weight `1`. -/
theorem scalarMvAlgEquiv_isModGraded (K : Type*) [Field K] (ι : Type*) (d : ℕ)
    (u : rootUnitSubgroup K d) :
    IsModGradedAlgEquiv (fun _ : ι ↦ 1) d (scalarMvAlgEquiv K ι u.1) := by
  rw [IsModGradedAlgEquiv.iff_forall_X]
  intro j
  rw [scalarMvAlgEquiv_X, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (isWeightedHomogeneous_X K _ j)

/-- Group homomorphism embedding `rootUnitSubgroup K d` into
`modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d` via scalar dilations. -/
@[expose]
noncomputable def scalarAlgEquivHom (K : Type*) [Field K] (ι : Type*) (d : ℕ) :
    rootUnitSubgroup K d →* modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d where
  toFun u := ⟨scalarMvAlgEquiv K ι u.1, scalarMvAlgEquiv_isModGraded K ι d u⟩
  map_one' := by
    refine Subtype.ext (AlgEquiv.ext fun p ↦ ?_)
    have hhom : ((scalarMvAlgEquiv K ι (1 : rootUnitSubgroup K d).1 :
        MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) =
        AlgHom.id K (MvPolynomial ι K) := by
      refine algHom_ext fun j ↦ ?_
      simp [scalarMvAlgEquiv]
    exact DFunLike.congr_fun hhom p
  map_mul' u v := by
    refine Subtype.ext (AlgEquiv.ext fun p ↦ ?_)
    have hhom : ((scalarMvAlgEquiv K ι (u * v).1 :
        MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) =
        ((scalarMvAlgEquiv K ι v.1).trans (scalarMvAlgEquiv K ι u.1) :
          MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
      refine algHom_ext fun j ↦ ?_
      simp [scalarMvAlgEquiv, C_mul, mul_left_comm, mul_comm]
    exact DFunLike.congr_fun hhom p

theorem scalarAlgEquivHom_injective (K : Type*) [Field K] {ι : Type*} [Nonempty ι] (d : ℕ) :
    Function.Injective (scalarAlgEquivHom K ι d) := by
  classical
  intro u v huv
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hX := congrArg (fun β : modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d ↦
    (β.1 (X i₀)).coeff (Finsupp.single i₀ 1)) huv
  change (scalarMvAlgEquiv K ι u.1 (X i₀)).coeff (Finsupp.single i₀ 1) =
    (scalarMvAlgEquiv K ι v.1 (X i₀)).coeff (Finsupp.single i₀ 1) at hX
  rw [scalarMvAlgEquiv_X, scalarMvAlgEquiv_X, coeff_C_mul, coeff_C_mul,
    show (X i₀ : MvPolynomial ι K) = monomial (Finsupp.single i₀ 1) 1 by
      rw [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one],
    coeff_monomial] at hX
  simp only [↓reduceIte, mul_one] at hX
  exact Subtype.ext (Units.ext hX)

/-- Divisors of `X i ^ m` in `MvPolynomial ι K` over a field `K` are nonzero scalar multiples
of `X i ^ k` for `0 ≤ k ≤ m`. -/
theorem dvd_X_pow_iff {K : Type*} [Field K] {ι : Type*} {i : ι} {m : ℕ}
    {q : MvPolynomial ι K} :
    q ∣ X i ^ m ↔ ∃ (k : ℕ) (c : K), k ≤ m ∧ c ≠ 0 ∧ q = C c * X i ^ k := by
  rw [_root_.dvd_prime_pow (MvPolynomial.prime_X (i := i)) m]
  constructor
  · rintro ⟨k, hk, u, hu⟩
    obtain ⟨c, hc, hcu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    refine ⟨k, c⁻¹, hk, inv_ne_zero hc.ne_zero, ?_⟩
    calc q = q * (C c * C c⁻¹) := by
          rw [← C_mul, mul_inv_cancel₀ hc.ne_zero, map_one, mul_one]
      _ = (q * (u : MvPolynomial ι K)) * C c⁻¹ := by
          rw [← hcu, mul_assoc]
      _ = X i ^ k * C c⁻¹ := by rw [hu]
      _ = C c⁻¹ * X i ^ k := mul_comm _ _
  · rintro ⟨k, c, hk, hc, rfl⟩
    refine ⟨k, hk, Units.map (C : K →+* MvPolynomial ι K).toMonoidHom (Units.mk0 c hc)⁻¹, ?_⟩
    have hcoe : ((Units.map (C : K →+* MvPolynomial ι K).toMonoidHom (Units.mk0 c hc)⁻¹ :
        (MvPolynomial ι K)ˣ) : MvPolynomial ι K) = C c⁻¹ := rfl
    rw [hcoe, mul_right_comm, ← C_mul, mul_inv_cancel₀ hc, map_one, one_mul]

private theorem eq_C_mul_X_of_pow_eq_X_pow {K : Type*} [Field K] {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {i₀ : ι} {p : MvPolynomial ι K} (hp : p ^ d = X i₀ ^ d) :
    ∃ c : K, c ^ d = 1 ∧ p = C c * X i₀ := by
  classical
  have hdvd : p ∣ X i₀ ^ d := ⟨p ^ (d - 1), by
    rw [← pow_succ', Nat.sub_add_cancel hd, hp]⟩
  obtain ⟨k, c, _, hc0, rfl⟩ := dvd_X_pow_iff.mp hdvd
  rw [mul_pow, ← C_pow, ← pow_mul, C_mul_X_pow_eq_monomial, X_pow_eq_monomial] at hp
  have hcoeff := congrArg (fun f : MvPolynomial ι K ↦ f.coeff (Finsupp.single i₀ (k * d))) hp
  rw [coeff_monomial, coeff_monomial] at hcoeff
  simp only [↓reduceIte] at hcoeff
  have hne : c ^ d ≠ 0 := pow_ne_zero d hc0
  split_ifs at hcoeff with hsingle
  · have hval := DFunLike.congr_fun hsingle i₀
    simp only [Finsupp.single_eq_same] at hval
    have hk1 : k = 1 :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (hval.symm.trans (one_mul d).symm)
    subst hk1
    rw [pow_one]
    exact ⟨c, hcoeff, rfl⟩
  · exact absurd hcoeff hne

/-- For `1 ≤ d` and `Nonempty ι`, the kernel of `veroneseRestrictAlgEquivHom K (fun _ ↦ 1) d` is
precisely the image of `rootUnitSubgroup K d` under `scalarAlgEquivHom`. -/
theorem ker_veroneseRestrictAlgEquivHom_eq_range (K : Type*) [Field K] {ι : Type*} [Nonempty ι]
    {d : ℕ} (hd : 1 ≤ d) :
    (veroneseRestrictAlgEquivHom K (fun _ : ι ↦ 1) d).ker =
      (scalarAlgEquivHom K ι d).range := by
  classical
  ext β
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hker
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hfix : ∀ f ∈ weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d, β.1 f = f := by
      intro f hf
      have := congrArg (fun α : weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d ≃ₐ[K]
          weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d ↦ (α ⟨f, hf⟩ : MvPolynomial ι K)) hker
      exact this
    have hi₀_pow : β.1 (X i₀) ^ d = X i₀ ^ d := by
      rw [← map_pow]
      exact hfix (X i₀ ^ d) (X_pow_mem_weightedVeroneseSubalgebra i₀)
    obtain ⟨c, hcd, hβi₀⟩ := eq_C_mul_X_of_pow_eq_X_pow hd hi₀_pow
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hcd; exact zero_ne_one hcd
    let u : rootUnitSubgroup K d := ⟨Units.mk0 c hc_ne, Units.ext hcd⟩
    refine ⟨u, Subtype.ext (AlgEquiv.ext fun p ↦ ?_)⟩
    have hhom : (β.1 : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) =
        ((scalarAlgEquivHom K ι d u).1 : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
      refine algHom_ext fun j ↦ ?_
      change β.1 (X j) = scalarMvAlgEquiv K ι u.1 (X j)
      rw [scalarMvAlgEquiv_X]
      have hmem : X j * X i₀ ^ (d - 1) ∈ weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d := by
        rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero]
        have h1 : (X j : MvPolynomial ι K) ∈ weightedModSubmodule K (fun _ : ι ↦ 1) d 1 := by
          rw [mem_weightedHomogeneousSubmodule]
          simpa using isWeightedHomogeneous_X K (fun _ : ι ↦ ((1 : ℕ) : ZMod d)) j
        have h2 : (X i₀ : MvPolynomial ι K) ^ (d - 1) ∈
            weightedModSubmodule K (fun _ : ι ↦ 1) d ((d - 1 : ℕ) : ZMod d) := by
          rw [mem_weightedHomogeneousSubmodule]
          simpa [nsmul_eq_mul] using
            (isWeightedHomogeneous_X K (fun _ : ι ↦ ((1 : ℕ) : ZMod d)) i₀).pow (d - 1)
        have hmul := h1.mul h2
        have hsum0 : (1 : ZMod d) + ((d - 1 : ℕ) : ZMod d) = 0 := by
          norm_cast
          rw [Nat.add_sub_of_le hd, ZMod.natCast_self]
        rwa [hsum0] at hmul
      have hfj := hfix (X j * X i₀ ^ (d - 1)) hmem
      rw [map_mul, map_pow, hβi₀, mul_pow, ← C_pow] at hfj
      have hcancel : β.1 (X j) * C (c ^ (d - 1)) = X j := by
        refine mul_right_cancel₀ (pow_ne_zero (d - 1) (X_ne_zero i₀)) ?_
        rw [mul_assoc, hfj]
      calc β.1 (X j) = β.1 (X j) * C (c ^ (d - 1) * c) := by
            rw [← pow_succ, Nat.sub_add_cancel hd, hcd, map_one, mul_one]
        _ = (β.1 (X j) * C (c ^ (d - 1))) * C c := by rw [C_mul, mul_assoc]
        _ = C c * X j := by rw [hcancel, mul_comm]
    exact (DFunLike.congr_fun hhom p).symm
  · rintro ⟨u, rfl⟩
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    rcases x with ⟨f, hf⟩
    change scalarMvAlgEquiv K ι u.1 f = f
    have hf0 : IsWeightedHomogeneous (fun _ : ι ↦ ((1 : ℕ) : ZMod d)) f 0 := by
      rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero,
        mem_weightedHomogeneousSubmodule] at hf
      exact hf
    clear hf
    induction hf0 using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q _ _ hp hq => rw [map_add, hp, hq]
    | monomial m a hm =>
      have hdvd : d ∣ m.sum fun _ k ↦ k := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum] using hm
      clear hm
      suffices hmon1 : scalarMvAlgEquiv K ι u.1 (monomial m 1) =
          C ((u.1 : K) ^ (m.sum fun _ r ↦ r)) * monomial m 1 by
        obtain ⟨k, hk⟩ := hdvd
        have hu1 : ((u.1 : K) ^ (m.sum fun _ r ↦ r)) = 1 := by
          rw [hk, pow_mul, ← Units.val_pow_eq_pow_val, u.2, Units.val_one, one_pow]
        have hmon_eq : monomial m a = C a * monomial m (1 : K) := by
          rw [C_mul_monomial, mul_one]
        rw [hmon_eq, map_mul, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq, hmon1, hu1,
          map_one, one_mul]
      clear hdvd
      induction m using Finsupp.induction with
      | zero => simp
      | single_add j r m hjn hr ih =>
        rw [monomial_single_add, map_mul, map_pow, scalarMvAlgEquiv_X, ih,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, pow_add, C_mul, mul_pow, ← C_pow]
        ring

end KernelUniform

end Papers.arxiv_2307_07823

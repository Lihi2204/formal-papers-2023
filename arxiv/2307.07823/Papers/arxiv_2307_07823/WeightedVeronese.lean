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

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.RingTheory.GradedAlgebra.Veronese
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.Derivation.Algebraic
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Weighted Veronese Subalgebras and Derivation Extensions

Commutative-algebraic core for derivations and locally nilpotent derivations of weighted Veronese
subalgebras of multivariate polynomial algebras `K[X_ι]` over a field `K`:

1. **Invariant subalgebra restriction and `ZMod d`-grading bridge** (`Derivation`, `MvPolynomial`):
   `Derivation.restrictSubalgebra`, `MvPolynomial.weightedVeroneseSubalgebra`,
   `MvPolynomial.weightedModSubmodule`, homogeneous factor cancellation
   (`MvPolynomial.mem_weightedModSubmodule_of_mul_mem`), and `d`-graded derivations
   (`MvPolynomial.IsModGradedDerivation`).
2. **Unified derivation extension theorem** (`MvPolynomial`):
   over a characteristic-zero field `K` (`1 ≤ d`), every derivation preserving the weighted
   Veronese subalgebra is `d`-graded
   (`MvPolynomial.isModGradedDerivation_of_preserves_weightedVeronese`); when at least two distinct
   indeterminates have weight `1`, every `K`-derivation of `weightedVeroneseSubalgebra K w d`
   extends uniquely to a (`d`-graded) `K`-derivation of `K[X_ι]`
   (`MvPolynomial.existsUnique_weightedVeronese_derivation_extension`,
   `MvPolynomial.extendWeightedVeroneseDerivation`).
3. **Radical-extension locally nilpotent derivation ascent** (`Derivation`, `MvPolynomial`):
   for an integral extension of domains `A ⊆ B` over a characteristic-zero field `K` and a
   `K`-derivation `S` of `B` preserving `A` whose restriction to `A` is locally nilpotent, any
   `b ∈ B` with `b ^ d ∈ A` (`1 ≤ d`) is annihilated by some iterate of `S`
   (`Derivation.exists_iterate_eq_zero_of_pow_mem_integral_subalgebra`), yielding local nilpotency
   ascent from `weightedVeroneseSubalgebra K w d` to `K[X_ι]`
   (`MvPolynomial.isLocallyNilpotent_of_weightedVeronese`).

## Main declarations

- `derivationRestrictSubalgebra`, `derivationRestrictSubalgebra_def`,
  `coe_derivationRestrictSubalgebra_apply`, `coe_iterate_derivationRestrictSubalgebra`.
- `weightedVeroneseSubalgebra`, `weightedModSubmodule`,
  `mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero`,
  `X_pow_mem_weightedVeroneseSubalgebra`, `mem_weightedModSubmodule_of_mul_mem`.
- `IsModGradedDerivation`, `isModGradedDerivation_def`, `isModGradedDerivation_iff`,
  `IsModGradedDerivation.apply_mem_weightedModSubmodule`,
  `IsModGradedDerivation.apply_mem_weightedVeroneseSubalgebra`.
- `isModGradedDerivation_of_preserves_weightedVeronese`,
  `existsUnique_weightedVeronese_derivation_extension`,
  `existsUnique_isModGradedDerivation_weightedVeronese`,
  `extendWeightedVeroneseDerivation`, `extendWeightedVeroneseDerivation_def`,
  `extendWeightedVeroneseDerivation_apply`,
  `extendWeightedVeroneseDerivation_isModGradedDerivation`,
  `extendWeightedVeroneseDerivation_unique`.
- `exists_iterate_eq_zero_of_pow_mem_integral_subalgebra`,
  `isLocallyNilpotent_of_weightedVeronese`, `isLocallyNilpotent_of_extends_weightedVeronese`,
  `extendWeightedVeroneseDerivation_isLocallyNilpotent`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Equation (7) (`main.tex:253`): `ZMod d`-grading and `d`-graded derivations
  (`weightedVeroneseSubalgebra`, `weightedModSubmodule`, `IsModGradedDerivation`).
- Lemma 2 (`main.tex:332`) and Corollary 2 (`main.tex:600`): polynomial core of the unique
  derivation extension theorem (`isModGradedDerivation_of_preserves_weightedVeronese`,
  `existsUnique_weightedVeronese_derivation_extension`,
  `existsUnique_isModGradedDerivation_weightedVeronese`).
- Lemma 3 (`main.tex:413`) and Corollary 3 (`main.tex:606`): ascent of locally nilpotent
  derivations along integral radical extensions
  (`exists_iterate_eq_zero_of_pow_mem_integral_subalgebra`,
  `isLocallyNilpotent_of_weightedVeronese`,
  `extendWeightedVeroneseDerivation_isLocallyNilpotent`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07823

open MvPolynomial
open scoped nonZeroDivisors

/-! ### 1. Restricting derivations to invariant subalgebras -/

section RestrictSubalgebra

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- The restriction of an `R`-derivation `S : Derivation R B B` to an `S`-invariant
`R`-subalgebra `A ≤ B`. -/
@[expose]
def derivationRestrictSubalgebra (S : Derivation R B B) (A : Subalgebra R B)
    (hSA : ∀ a ∈ A, S a ∈ A) : Derivation R A A where
  toFun a := ⟨S a.1, hSA a.1 a.2⟩
  map_add' a b := Subtype.ext (map_add S a.1 b.1)
  map_smul' r a := Subtype.ext (S.toLinearMap.map_smul r a.1)
  map_one_eq_zero' := Subtype.ext S.map_one_eq_zero
  leibniz' a b := Subtype.ext (S.leibniz a.1 b.1)

/-- Definitional characterization of `derivationRestrictSubalgebra` on underlying elements. -/
theorem derivationRestrictSubalgebra_def (S : Derivation R B B) (A : Subalgebra R B)
    (hSA : ∀ a ∈ A, S a ∈ A) :
    (derivationRestrictSubalgebra S A hSA : A → A) = fun a ↦ ⟨S a.1, hSA a.1 a.2⟩ := by rfl

@[simp, grind =]
theorem coe_derivationRestrictSubalgebra_apply (S : Derivation R B B) (A : Subalgebra R B)
    (hSA : ∀ a ∈ A, S a ∈ A) (a : A) :
    (derivationRestrictSubalgebra S A hSA a : B) = S a := by rfl

/-- Iterates of `derivationRestrictSubalgebra S A hSA` coerce in `B` to iterates of `S`. -/
theorem coe_iterate_derivationRestrictSubalgebra (S : Derivation R B B) (A : Subalgebra R B)
    (hSA : ∀ a ∈ A, S a ∈ A) (n : ℕ) (a : A) :
    ((⇑(derivationRestrictSubalgebra S A hSA))^[n] a : B) = (⇑S)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      coe_derivationRestrictSubalgebra_apply]

end RestrictSubalgebra

/-! ### 2. Weighted Veronese subalgebras and `ZMod d`-grading bridge -/

section WeightedVeroneseBridge

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The `d`-th weighted Veronese subalgebra of `MvPolynomial ι K` with respect to weight
`w : ι → ℕ`, defined as the Veronese subalgebra of the `ℕ`-weighted grading. -/
noncomputable abbrev weightedVeroneseSubalgebra (K : Type*) [Field K] {ι : Type*}
    (w : ι → ℕ) (d : ℕ) : Subalgebra K (MvPolynomial ι K) :=
  GradedAlgebra.veroneseSubalgebra (MvPolynomial.weightedHomogeneousSubmodule K w) d

/-- The `r`-th homogeneous component submodule of `MvPolynomial ι K` for the `ZMod d`-grading
induced by `w : ι → ℕ`. -/
abbrev weightedModSubmodule (K : Type*) [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ) (r : ZMod d) :
    Submodule K (MvPolynomial ι K) :=
  MvPolynomial.weightedHomogeneousSubmodule K (fun j ↦ (w j : ZMod d)) r

private theorem weight_mod_eq_natCast {ι : Type*} (w : ι → ℕ) (d : ℕ) (m : ι →₀ ℕ) :
    Finsupp.weight (fun j ↦ (w j : ZMod d)) m = ((Finsupp.weight w m : ℕ) : ZMod d) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul]

private theorem coe_decompose_weighted {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ)
    (p : MvPolynomial ι K) (n : ℕ) :
    (DirectSum.decompose (weightedHomogeneousSubmodule K w) p n : MvPolynomial ι K) =
      weightedHomogeneousComponent w n p :=
  weightedDecomposition.decompose'_apply K w p n

/-- A polynomial belongs to `weightedVeroneseSubalgebra K w d` if and only if it is
`ZMod d`-homogeneous of degree `0`, i.e., lies in `weightedModSubmodule K w d 0`. -/
theorem mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero
    {K : Type*} [Field K] {ι : Type*} {w : ι → ℕ} {d : ℕ} {p : MvPolynomial ι K} :
    p ∈ weightedVeroneseSubalgebra K w d ↔ p ∈ weightedModSubmodule K w d 0 := by
  rw [GradedAlgebra.mem_veroneseSubalgebra_iff, mem_weightedHomogeneousSubmodule]
  constructor
  · intro hp m hm
    rw [weight_mod_eq_natCast, ZMod.natCast_eq_zero_iff]
    by_contra hndvd
    have hcomp : weightedHomogeneousComponent w (Finsupp.weight w m) p = 0 := by
      rw [← coe_decompose_weighted]; exact hp (Finsupp.weight w m) hndvd
    have hc := congrArg (fun q : MvPolynomial ι K ↦ q.coeff m) hcomp
    rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hc
    exact hm (by simpa [AddMonoidAlgebra.coeff_zero] using hc)
  · intro hp n hdn
    rw [coe_decompose_weighted]
    ext m
    rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hwm
    · by_contra hm
      have h0 : ((Finsupp.weight w m : ℕ) : ZMod d) = 0 := by
        rw [← weight_mod_eq_natCast]; exact hp hm
      rw [ZMod.natCast_eq_zero_iff, hwm] at h0
      exact hdn h0
    · rfl

/-- For every indeterminate `j : ι`, `(X j) ^ d` belongs to `weightedVeroneseSubalgebra K w d`. -/
theorem X_pow_mem_weightedVeroneseSubalgebra {K : Type*} [Field K] {ι : Type*}
    {w : ι → ℕ} {d : ℕ} (j : ι) :
    (X j : MvPolynomial ι K) ^ d ∈ weightedVeroneseSubalgebra K w d := by
  have hhom : ((X j : MvPolynomial ι K) ^ d).IsWeightedHomogeneous w (d * w j) := by
    simpa [smul_eq_mul] using (isWeightedHomogeneous_X K w j).pow d
  exact GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_mul_right d (w j)) hhom

/-- Cancellation of a nonzero `ZMod d`-homogeneous left factor: if `a` lies in
`weightedModSubmodule K w d r`, `a ≠ 0`, and `a * b ∈ weightedModSubmodule K w d s`, then
`b ∈ weightedModSubmodule K w d (s - r)`. -/
theorem mem_weightedModSubmodule_of_mul_mem {K : Type*} [Field K] {ι : Type*}
    {w : ι → ℕ} {d : ℕ} {r s : ZMod d} {a b : MvPolynomial ι K}
    (ha : a ∈ weightedModSubmodule K w d r) (ha0 : a ≠ 0)
    (hab : a * b ∈ weightedModSubmodule K w d s) :
    b ∈ weightedModSubmodule K w d (s - r) := by
  classical
  let wm : ι → ZMod d := fun j ↦ (w j : ZMod d)
  let bcomp : ZMod d → MvPolynomial ι K := fun t ↦ weightedHomogeneousComponent wm t b
  have hfin : bcomp.HasFiniteSupport := weightedHomogeneousComponent_finsupp b
  have hnotmem : ∀ u, u ∉ hfin.toFinset → bcomp u = 0 := fun u hu ↦ by
    contrapose! hu; exact hfin.mem_toFinset.mpr hu
  have hb_sum : ∑ t ∈ hfin.toFinset, bcomp t = b := by
    rw [← finsum_eq_sum _ hfin]; exact sum_weightedHomogeneousComponent wm b
  have hcomp_zero : ∀ t : ZMod d, t ≠ s - r → bcomp t = 0 := by
    intro t ht
    have hzero : weightedHomogeneousComponent wm (r + t) (a * b) = 0 :=
      IsWeightedHomogeneous.weightedHomogeneousComponent_ne (r + t) hab
        (fun h ↦ ht (eq_sub_of_add_eq' h))
    have hexpand : weightedHomogeneousComponent wm (r + t) (a * b) = a * bcomp t := by
      rw [← hb_sum, Finset.mul_sum, map_sum, Finset.sum_eq_single t]
      · exact (ha.mul (weightedHomogeneousComponent_isWeightedHomogeneous t b))
          |>.weightedHomogeneousComponent_same
      · exact fun u _ hut ↦ (ha.mul (weightedHomogeneousComponent_isWeightedHomogeneous u b))
          |>.weightedHomogeneousComponent_ne (r + t) (fun h ↦ hut (add_left_cancel h).symm)
      · exact fun hnot ↦ by rw [hnotmem t hnot, mul_zero, map_zero]
    exact (mul_eq_zero.mp (hexpand ▸ hzero)).resolve_left ha0
  have hb_eq : b = bcomp (s - r) := by
    rw [← hb_sum]
    exact Finset.sum_eq_single (s - r) (fun t _ ht ↦ hcomp_zero t ht) (hnotmem (s - r))
  exact hb_eq ▸ weightedHomogeneousComponent_mem wm b (s - r)

/-- A `K`-derivation `S` on `MvPolynomial ι K` is `d`-graded with respect to `w : ι → ℕ` if
`S (X j)` lies in `weightedModSubmodule K w d (w j : ZMod d)` for every `j : ι`. -/
def IsModGradedDerivation {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ)
    (S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) : Prop :=
  ∀ j : ι, S (X j) ∈ weightedModSubmodule K w d (w j : ZMod d)

/-- Definitional unfolding of `MvPolynomial.IsModGradedDerivation`. -/
theorem isModGradedDerivation_def {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ)
    (S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) :
    IsModGradedDerivation w d S =
      ∀ j : ι, S (X j) ∈ weightedModSubmodule K w d (w j : ZMod d) := by rfl

@[simp, grind =]
theorem isModGradedDerivation_iff {K : Type*} [Field K] {ι : Type*} (w : ι → ℕ) (d : ℕ)
    (S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) :
    IsModGradedDerivation w d S ↔
      ∀ j : ι, S (X j) ∈ weightedModSubmodule K w d (w j : ZMod d) := by exact Iff.rfl

private theorem isModGradedDerivation_apply_X_pow {K : Type*} [Field K] {ι : Type*}
    {w : ι → ℕ} {d : ℕ} {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : IsModGradedDerivation w d S) (j : ι) (k : ℕ) :
    S ((X j : MvPolynomial ι K) ^ k) ∈ weightedModSubmodule K w d (k • (w j : ZMod d)) := by
  induction k with
  | zero => rw [pow_zero, S.map_one_eq_zero]; exact Submodule.zero_mem _
  | succ k ih =>
    rw [pow_succ, S.leibniz, smul_eq_mul, smul_eq_mul, succ_nsmul]
    have hXj : (X j : MvPolynomial ι K) ∈ weightedModSubmodule K w d (w j : ZMod d) :=
      isWeightedHomogeneous_X K (fun l ↦ (w l : ZMod d)) j
    exact Submodule.add_mem _ ((hXj.pow k).mul (hS j))
      (add_comm (w j : ZMod d) (k • (w j : ZMod d)) ▸ hXj.mul ih)

private theorem isModGradedDerivation_apply_monomial_one {K : Type*} [Field K] {ι : Type*}
    {w : ι → ℕ} {d : ℕ} {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : IsModGradedDerivation w d S) (m : ι →₀ ℕ) :
    S (monomial m (1 : K)) ∈
      weightedModSubmodule K w d (Finsupp.weight (fun j ↦ (w j : ZMod d)) m) := by
  induction m using Finsupp.induction with
  | zero => rw [monomial_zero', map_one, S.map_one_eq_zero]; exact Submodule.zero_mem _
  | single_add j k m _ _ ih =>
    have hsingle : Finsupp.weight (fun l ↦ (w l : ZMod d)) (Finsupp.single j k) =
        k • (w j : ZMod d) := by simp [Finsupp.weight_apply]
    rw [monomial_single_add, map_add, hsingle, S.leibniz, smul_eq_mul, smul_eq_mul]
    have hXj : (X j : MvPolynomial ι K) ^ k ∈ weightedModSubmodule K w d (k • (w j : ZMod d)) :=
      (isWeightedHomogeneous_X K (fun l ↦ (w l : ZMod d)) j).pow k
    have hm : monomial m (1 : K) ∈
        weightedModSubmodule K w d (Finsupp.weight (fun l ↦ (w l : ZMod d)) m) :=
      isWeightedHomogeneous_monomial (fun l ↦ (w l : ZMod d)) m 1 rfl
    exact Submodule.add_mem _ (hXj.mul ih)
      (add_comm _ (k • (w j : ZMod d)) ▸ hm.mul (isModGradedDerivation_apply_X_pow hS j k))

/-- A `d`-graded derivation preserves every `ZMod d`-homogeneous component
`weightedModSubmodule K w d r`. -/
theorem IsModGradedDerivation.apply_mem_weightedModSubmodule {K : Type*} [Field K] {ι : Type*}
    {w : ι → ℕ} {d : ℕ} {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : IsModGradedDerivation w d S) {r : ZMod d} {p : MvPolynomial ι K}
    (hp : p ∈ weightedModSubmodule K w d r) :
    S p ∈ weightedModSubmodule K w d r := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp' hq' => rw [map_add]; exact Submodule.add_mem _ hp' hq'
  | monomial m c hm =>
    have hmon : monomial m c = c • monomial m (1 : K) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, S.map_smul, ← hm]
    exact Submodule.smul_mem _ c (isModGradedDerivation_apply_monomial_one hS m)

/-- Every `d`-graded derivation preserves `weightedVeroneseSubalgebra K w d`. -/
theorem IsModGradedDerivation.apply_mem_weightedVeroneseSubalgebra {K : Type*} [Field K]
    {ι : Type*} {w : ι → ℕ} {d : ℕ} {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : IsModGradedDerivation w d S) {p : MvPolynomial ι K}
    (hp : p ∈ weightedVeroneseSubalgebra K w d) :
    S p ∈ weightedVeroneseSubalgebra K w d := by
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero] at hp ⊢
  exact hS.apply_mem_weightedModSubmodule hp

end WeightedVeroneseBridge

/-! ### 3. Unified derivation extension theorem -/

section DerivationExtension

open MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Over a characteristic-zero field `K` (`1 ≤ d`), any `K`-derivation `S` of `MvPolynomial ι K`
preserving `weightedVeroneseSubalgebra K w d` is automatically `d`-graded. -/
theorem isModGradedDerivation_of_preserves_weightedVeronese
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : ∀ p ∈ weightedVeroneseSubalgebra K w d, S p ∈ weightedVeroneseSubalgebra K w d) :
    IsModGradedDerivation w d S := by
  intro j
  have hpow : S ((X j : MvPolynomial ι K) ^ d) ∈ weightedModSubmodule K w d 0 :=
    mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero.mp
      (hS _ (X_pow_mem_weightedVeroneseSubalgebra j))
  rw [S.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← mul_assoc] at hpow
  have ha_ne : ((d : MvPolynomial ι K) * (X j : MvPolynomial ι K) ^ (d - 1)) ≠ 0 := by
    have hdR : (d : MvPolynomial ι K) ≠ 0 := by
      rw [← map_natCast C d]; exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact mul_ne_zero hdR (pow_ne_zero _ (X_ne_zero j))
  have ha_deg : (d - 1) • (w j : ZMod d) = -(w j : ZMod d) := by
    rw [nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one, ZMod.natCast_self, zero_sub, neg_mul, one_mul]
  have ha_mem : ((d : MvPolynomial ι K) * (X j : MvPolynomial ι K) ^ (d - 1)) ∈
      weightedModSubmodule K w d (-(w j : ZMod d)) := by
    rw [← map_natCast C d, ← ha_deg]
    exact ((isWeightedHomogeneous_X K (fun l ↦ (w l : ZMod d)) j).pow (d - 1)).C_mul (d : K)
  simpa only [zero_sub, neg_neg] using mem_weightedModSubmodule_of_mul_mem ha_mem ha_ne hpow

private theorem exists_coprime_fraction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (x : FractionRing R) :
    ∃ f g : R, g ≠ 0 ∧ (∀ p : R, Prime p → ¬ (p ∣ f ∧ p ∣ g)) ∧
      x = algebraMap R (FractionRing R) f / algebraMap R (FractionRing R) g := by
  classical
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let c : R := gcd a b
  have hc0 : c ≠ 0 := fun h0 ↦ hb0 (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right a b))
  obtain ⟨f, hf⟩ := gcd_dvd_left a b
  obtain ⟨g, hg⟩ := gcd_dvd_right a b
  refine ⟨f, g, fun h0 ↦ hb0 (by rw [hg, h0, mul_zero]), ?_, ?_⟩
  · rintro p hp ⟨hpf, hpg⟩
    obtain ⟨u, hu⟩ := dvd_gcd (hf ▸ mul_dvd_mul_left c hpf) (hg ▸ mul_dvd_mul_left c hpg)
    have hp1 : p * u = 1 := mul_left_cancel₀ hc0 (by rw [← mul_assoc, ← hu, mul_one])
    exact hp.not_isUnit ⟨⟨p, u, hp1, mul_comm p u ▸ hp1⟩, rfl⟩
  · have hcF : algebraMap R (FractionRing R) c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hc0
    have hfa : algebraMap R (FractionRing R) a =
        algebraMap R (FractionRing R) c * algebraMap R (FractionRing R) f := by rw [← map_mul, ← hf]
    have hgb : algebraMap R (FractionRing R) b =
        algebraMap R (FractionRing R) c * algebraMap R (FractionRing R) g := by rw [← map_mul, ← hg]
    rw [hfa, hgb, mul_div_mul_left _ _ hcF]

private theorem exists_prime_dvd_of_not_isUnit {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {g : R} (hg0 : g ≠ 0) (hnu : ¬ IsUnit g) :
    ∃ p : R, Prime p ∧ p ∣ g := by
  classical
  obtain ⟨ms, hms_prime, u, hms_prod⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg0
  by_cases hms0 : ms = 0
  · rw [hms0, Multiset.prod_zero, one_mul] at hms_prod
    exact False.elim (hnu (hms_prod ▸ u.isUnit))
  · obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hms0
    exact ⟨p, hms_prime p hp_mem, hms_prod ▸ dvd_mul_of_dvd_left (Multiset.dvd_prod hp_mem) _⟩

private theorem not_X_dvd_X_of_ne {K : Type*} [Field K] {ι : Type*} {i j : ι} (hij : i ≠ j) :
    ¬ ((X j : MvPolynomial ι K) ∣ X i) := by
  classical
  rintro ⟨q, hq⟩
  have hev := congrArg (eval (fun l : ι ↦ if l = i then (1 : K) else 0)) hq
  simp [hij.symm] at hev

private theorem exists_unique_fractionRing_derivation_extension
    {K R : Type*} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
    (V : Subalgebra K R) [Algebra.IsIntegral V R] (D : Derivation K V V) :
    ∃! S_Q : Derivation K (FractionRing R) (FractionRing R),
      ∀ v : V, S_Q (algebraMap R (FractionRing R) v.1) =
        algebraMap R (FractionRing R) (D v).1 := by
  let QV := FractionRing V
  let QR := FractionRing R
  let φ : QV →ₐ[V] QR :=
    IsFractionRing.liftAlgHom (R := V) (A := V) (K := QV) (L := QR)
      (g := Algebra.ofId V QR) ((IsFractionRing.injective R QR).comp Subtype.val_injective)
  let : Algebra QV QR := φ.toRingHom.toAlgebra
  have : IsScalarTower V QV QR :=
    IsScalarTower.of_algebraMap_eq (R := V) (S := QV) (A := QR) fun v ↦ (φ.commutes v).symm
  have : IsScalarTower K QV QR :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := QV) (A := QR) fun k ↦ by
      change algebraMap K QR k = φ (algebraMap K QV k)
      rw [IsScalarTower.algebraMap_apply K V QV, φ.commutes,
        ← IsScalarTower.algebraMap_apply K V QR]
  have : Algebra.IsAlgebraic QV QR := isAlgebraic_of_isFractionRing V R QV QR
  have : CharZero QV := charZero_of_injective_algebraMap (algebraMap K QV).injective
  have : Algebra.IsSeparable QV QR := inferInstance
  have : Algebra.FormallyEtale QV QR := Algebra.FormallyEtale.of_isSeparable QV QR
  let T : Derivation K QV QV := D.localization V⁰ QV
  let T' : Derivation K QV QR := (Algebra.linearMap QV QR).compDer T
  let S_Q : Derivation K QR QR := T'.extendOfFormallyEtale QR
  refine ⟨S_Q, fun v ↦ ?_, fun S'_Q hS'_Q ↦ ?_⟩
  · have hv1 : algebraMap R QR v.1 = algebraMap QV QR (algebraMap V QV v) := by
      rw [← IsScalarTower.algebraMap_apply V QV QR]; rfl
    rw [hv1, Derivation.extendOfFormallyEtale_algebraMap]
    change algebraMap QV QR (T (algebraMap V QV v)) = algebraMap R QR (D v).1
    rw [Derivation.localization_algebraMap, ← IsScalarTower.algebraMap_apply V QV QR]; rfl
  · refine Derivation.eq_extendOfFormallyEtale T' (congrFun ?_)
    exact IsLocalization.eq_of_leibniz (T := QV) (N := QR) V⁰
      (δ₁ := fun q ↦ S'_Q (algebraMap QV QR q)) (δ₂ := fun q ↦ T' q)
      (fun x y ↦ by
        rw [map_mul, S'_Q.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def])
      (fun x y ↦ T'.leibniz x y)
      (fun v ↦ by
        rw [← IsScalarTower.algebraMap_apply V QV QR]
        change S'_Q (algebraMap R QR v.1) = algebraMap QV QR (T (algebraMap V QV v))
        rw [hS'_Q v, Derivation.localization_algebraMap,
          ← IsScalarTower.algebraMap_apply V QV QR]; rfl)

private theorem prime_dvd_X_of_pow_dvd {K : Type*} [Field K] [CharZero K] {ι : Type*}
    {d : ℕ} (hd : 1 ≤ d)
    (S_Q : Derivation K (FractionRing (MvPolynomial ι K)) (FractionRing (MvPolynomial ι K)))
    (hS_pow : ∀ j : ι, ∃ r : MvPolynomial ι K,
      S_Q (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) ((X j) ^ d)) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) r)
    {j : ι} {f g : MvPolynomial ι K} (hg0 : g ≠ 0)
    (hcop : ∀ p : MvPolynomial ι K, Prime p → ¬ (p ∣ f ∧ p ∣ g))
    (hval : S_Q (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X j)) =
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) f /
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) g)
    {p : MvPolynomial ι K} (hp : Prime p) (hpg : p ∣ g) :
    p ∣ X j := by
  let R := MvPolynomial ι K
  let ιR : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hιR_inj : Function.Injective ιR := IsFractionRing.injective R (FractionRing R)
  obtain ⟨r, hr⟩ := hS_pow j
  have hgQ : ιR g ≠ 0 := (map_ne_zero_iff ιR hιR_inj).mpr hg0
  have hmulR : g * r = (d : R) * (X j) ^ (d - 1) * f := hιR_inj <| by
    have hleib : S_Q (ιR ((X j) ^ d)) = ιR ((d : R) * (X j) ^ (d - 1)) * (ιR f / ιR g) := by
      rw [map_pow, S_Q.leibniz_pow, hval, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast, map_pow,
        mul_assoc]
    calc ιR (g * r) = ιR g * S_Q (ιR ((X j) ^ d)) := by rw [map_mul, hr]
      _ = ιR g * (ιR ((d : R) * (X j) ^ (d - 1)) * (ιR f / ιR g)) := by rw [hleib]
      _ = ιR ((d : R) * (X j) ^ (d - 1)) * ιR f := by field_simp [hgQ]
      _ = ιR ((d : R) * (X j) ^ (d - 1) * f) := by simp only [map_mul]
  have hpdvd : p ∣ (d : R) * (X j) ^ (d - 1) * f := dvd_trans hpg ⟨r, hmulR.symm⟩
  have hpdvd1 : p ∣ (d : R) * (X j) ^ (d - 1) :=
    (hp.dvd_or_dvd hpdvd).resolve_right fun hpf ↦ hcop p hp ⟨hpf, hpg⟩
  have hd_unit : IsUnit (d : R) := by
    rw [← map_natCast C d]; exact (IsUnit.mk0 (d : K) (Nat.cast_ne_zero.mpr (by omega))).map C
  have hnot_d : ¬ p ∣ (d : R) := fun hpd ↦ hp.not_isUnit (isUnit_of_dvd_unit hpd hd_unit)
  exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hpdvd1).resolve_left hnot_d)

private theorem fractionRing_derivation_X_mem_range {K : Type*} [Field K] [CharZero K]
    {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d))
    (S_Q : Derivation K (FractionRing (MvPolynomial ι K)) (FractionRing (MvPolynomial ι K)))
    (hS_Q_V : ∀ v : weightedVeroneseSubalgebra K w d,
      S_Q (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) v.1) =
        algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (D v).1)
    (j : ι) :
    ∃ y : MvPolynomial ι K,
      algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) y =
        S_Q (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X j)) := by
  let R := MvPolynomial ι K
  let QR := FractionRing R
  let V := weightedVeroneseSubalgebra K w d
  have hS_Q_pow : ∀ l : ι, ∃ r : R,
      S_Q (algebraMap R QR ((X l : R) ^ d)) = algebraMap R QR r := fun l ↦
    ⟨(D ⟨(X l) ^ d, X_pow_mem_weightedVeroneseSubalgebra l⟩).1,
      hS_Q_V ⟨(X l) ^ d, X_pow_mem_weightedVeroneseSubalgebra l⟩⟩
  obtain ⟨fj, gj, hgj0, hcopj, hvalj⟩ := exists_coprime_fraction (S_Q (algebraMap R QR (X j)))
  have hgj_unit : IsUnit gj := by
    by_contra hnu
    obtain ⟨p, hp_prime, hpgj⟩ := exists_prime_dvd_of_not_isUnit hgj0 hnu
    have hp_dvd_j : p ∣ X j :=
      prime_dvd_X_of_pow_dvd hd S_Q hS_Q_pow hgj0 hcopj hvalj hp_prime hpgj
    obtain ⟨i, hij, hwi⟩ : ∃ i : ι, i ≠ j ∧ w i = 1 := by
      by_cases h1 : i₁ = j
      · exact ⟨i₂, fun h ↦ hne (h1.trans h.symm), hw₂⟩
      · exact ⟨i₁, h1, hw₁⟩
    obtain ⟨fi, gi, hgi0, hcopi, hvali⟩ := exists_coprime_fraction (S_Q (algebraMap R QR (X i)))
    let k : ℕ := d - w j % d
    have hk_dvd : d ∣ k * w i + w j := by
      rw [hwi, mul_one]
      refine ⟨w j / d + 1, ?_⟩
      have hdm := Nat.div_add_mod (w j) d
      have hlt : w j % d < d := Nat.mod_lt (w j) (by omega)
      dsimp only [k]; rw [Nat.mul_succ]; omega
    have hmon_mem : (X i : R) ^ k * X j ∈ V := by
      have h1 : ((X i : R) ^ k).IsWeightedHomogeneous w (k * w i) := by
        simpa [smul_eq_mul] using (isWeightedHomogeneous_X K w i).pow k
      exact GradedAlgebra.mem_veroneseSubalgebra_of_mem hk_dvd
        (h1.mul (isWeightedHomogeneous_X K w j))
    let r : R := (D ⟨(X i) ^ k * X j, hmon_mem⟩).1
    have hgiQ : algebraMap R QR gi ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R QR)).mpr hgi0
    have hgjQ : algebraMap R QR gj ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R QR)).mpr hgj0
    have hmulR : gi * gj * r =
        (k : R) * (X i) ^ (k - 1) * X j * fi * gj + (X i) ^ k * fj * gi :=
      IsFractionRing.injective R QR <| by
        have hleib : S_Q (algebraMap R QR ((X i : R) ^ k * X j)) =
            algebraMap R QR ((k : R) * (X i) ^ (k - 1) * X j) *
                (algebraMap R QR fi / algebraMap R QR gi) +
              algebraMap R QR ((X i) ^ k) * (algebraMap R QR fj / algebraMap R QR gj) := by
          rw [map_mul, map_pow, S_Q.leibniz, smul_eq_mul, smul_eq_mul, S_Q.leibniz_pow, hvali,
            hvalj, nsmul_eq_mul, smul_eq_mul]
          simp only [map_mul, map_pow, map_natCast]; ring
        calc algebraMap R QR (gi * gj * r)
            = algebraMap R QR gi * algebraMap R QR gj *
                S_Q (algebraMap R QR ((X i) ^ k * X j)) := by
              rw [hS_Q_V ⟨(X i) ^ k * X j, hmon_mem⟩, map_mul, map_mul]
          _ = algebraMap R QR ((k : R) * (X i) ^ (k - 1) * X j) *
                algebraMap R QR fi * algebraMap R QR gj +
              algebraMap R QR ((X i) ^ k) * algebraMap R QR fj * algebraMap R QR gi := by
              rw [hleib]; field_simp [hgiQ, hgjQ]
          _ = algebraMap R QR
                ((k : R) * (X i) ^ (k - 1) * X j * fi * gj + (X i) ^ k * fj * gi) := by
              simp only [map_add, map_mul]
    have hp_dvd_t2 : p ∣ (X i : R) ^ k * fj * gi := by
      have hsub := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpgj gi) r)
        (dvd_mul_of_dvd_right hpgj ((k : R) * (X i) ^ (k - 1) * X j * fi))
      rwa [hmulR, add_sub_cancel_left] at hsub
    have hp_dvd_i : p ∣ X i := by
      rcases hp_prime.dvd_or_dvd hp_dvd_t2 with h1 | hgi_dvd
      · exact hp_prime.dvd_of_dvd_pow
          ((hp_prime.dvd_or_dvd h1).resolve_right fun hpf ↦ hcopj p hp_prime ⟨hpf, hpgj⟩)
      · exact prime_dvd_X_of_pow_dvd hd S_Q hS_Q_pow hgi0 hcopi hvali hp_prime hgi_dvd
    have hXj_dvd_p : (X j : R) ∣ p :=
      ((prime_X (R := K) (i := j)).irreducible.dvd_iff.mp hp_dvd_j).elim
        (fun hu ↦ False.elim (hp_prime.not_isUnit hu)) Associated.dvd
    exact not_X_dvd_X_of_ne hij (dvd_trans hXj_dvd_p hp_dvd_i)
  obtain ⟨u, hu⟩ := hgj_unit
  refine ⟨fj * (↑u⁻¹ : R), ?_⟩
  rw [hvalj, ← hu, eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R QR)).mpr
    (hu ▸ hgj0)), ← map_mul, mul_assoc, Units.inv_mul, mul_one]

/-- **Unified derivation extension theorem for weighted Veronese subalgebras**: over a field `K` of
characteristic zero, if `1 ≤ d` and there exist two distinct indeterminates `i₁ ≠ i₂` of weight
`1`, then every `K`-derivation `D` of `weightedVeroneseSubalgebra K w d` extends uniquely to a
`K`-derivation `S` of `MvPolynomial ι K`. -/
theorem existsUnique_weightedVeronese_derivation_extension
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)) :
    ∃! S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K),
      ∀ f : weightedVeroneseSubalgebra K w d, S f.1 = (D f).1 := by
  let R := MvPolynomial ι K
  let QR := FractionRing R
  have : Algebra.IsIntegral (weightedVeroneseSubalgebra K w d) R :=
    GradedAlgebra.isIntegral_of_veroneseSubalgebra (weightedHomogeneousSubmodule K w) (by omega)
  obtain ⟨S_Q, hS_Q_V, hS_Q_uniq⟩ :=
    exists_unique_fractionRing_derivation_extension (weightedVeroneseSubalgebra K w d) D
  choose gen hgen using fun j ↦ fractionRing_derivation_X_mem_range hd hne hw₁ hw₂ D S_Q hS_Q_V j
  let S : Derivation K R R := MvPolynomial.mkDerivation K gen
  have hS_compat : ∀ p : R, algebraMap R QR (S p) = S_Q (algebraMap R QR p) := by
    let δ₂ : Derivation K R QR :=
      { toFun := fun p ↦ S_Q (algebraMap R QR p)
        map_add' := fun p q ↦ by rw [map_add (algebraMap R QR), map_add]
        map_smul' := fun k p ↦ by
          change S_Q (algebraMap R QR (k • p)) = k • S_Q (algebraMap R QR p)
          rw [Algebra.smul_def, map_mul (algebraMap R QR), ← IsScalarTower.algebraMap_apply K R QR,
            ← Algebra.smul_def, S_Q.map_smul]
        map_one_eq_zero' := by
          change S_Q (algebraMap R QR 1) = 0
          rw [map_one (algebraMap R QR), S_Q.map_one_eq_zero]
        leibniz' := fun p q ↦ by
          change S_Q (algebraMap R QR (p * q)) =
            p • S_Q (algebraMap R QR q) + q • S_Q (algebraMap R QR p)
          rw [map_mul (algebraMap R QR), S_Q.leibniz, smul_eq_mul, smul_eq_mul,
            Algebra.smul_def, Algebra.smul_def] }
    have hδ : (Algebra.linearMap R QR).compDer S = δ₂ := MvPolynomial.derivation_ext fun j ↦ by
      change algebraMap R QR (MvPolynomial.mkDerivation K gen (X j)) = S_Q (algebraMap R QR (X j))
      rw [MvPolynomial.mkDerivation_X]; exact hgen j
    exact fun p ↦ DFunLike.congr_fun hδ p
  refine ⟨S, fun f ↦ IsFractionRing.injective R QR (by rw [hS_compat f.1, hS_Q_V f]),
    fun S' hS' ↦ ?_⟩
  have hS'_Q_eq : S'.localization R⁰ QR = S_Q :=
    hS_Q_uniq (S'.localization R⁰ QR) fun v ↦ by rw [Derivation.localization_algebraMap, hS' v]
  refine Derivation.ext fun p ↦ IsFractionRing.injective R QR ?_
  rw [hS_compat p, ← hS'_Q_eq]
  exact (Derivation.localization_algebraMap R⁰ QR S' p).symm

/-- Over a characteristic-zero field `K`, if `1 ≤ d` and two distinct indeterminates `i₁ ≠ i₂` have
weight `1`, then every `K`-derivation `D` of `weightedVeroneseSubalgebra K w d` extends uniquely to
a `d`-graded `K`-derivation of `MvPolynomial ι K`. -/
theorem existsUnique_isModGradedDerivation_weightedVeronese
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)) :
    ∃! S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K),
      IsModGradedDerivation w d S ∧
        ∀ f : weightedVeroneseSubalgebra K w d, S f.1 = (D f).1 := by
  obtain ⟨S, hS, huniq⟩ := existsUnique_weightedVeronese_derivation_extension hd hne hw₁ hw₂ D
  have hgr : IsModGradedDerivation w d S :=
    isModGradedDerivation_of_preserves_weightedVeronese hd fun p hp ↦ by
      rw [hS ⟨p, hp⟩]; exact (D ⟨p, hp⟩).2
  exact ⟨S, ⟨hgr, hS⟩, fun S' ⟨_, hS'⟩ ↦ huniq S' hS'⟩

/-- The canonical unique extension of a `K`-derivation `D` on `weightedVeroneseSubalgebra K w d` to
`MvPolynomial ι K`, given `1 ≤ d` and two distinct indeterminates `i₁ ≠ i₂` of weight `1`. -/
noncomputable def extendWeightedVeroneseDerivation
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)) :
    Derivation K (MvPolynomial ι K) (MvPolynomial ι K) :=
  (existsUnique_weightedVeronese_derivation_extension hd hne hw₁ hw₂ D).choose

/-- Definitional unfolding of `MvPolynomial.extendWeightedVeroneseDerivation`. -/
theorem extendWeightedVeroneseDerivation_def
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)) :
    extendWeightedVeroneseDerivation hd hne hw₁ hw₂ D =
      (existsUnique_weightedVeronese_derivation_extension hd hne hw₁ hw₂ D).choose := by rfl

@[simp, grind =]
theorem extendWeightedVeroneseDerivation_apply
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d))
    (f : weightedVeroneseSubalgebra K w d) :
    extendWeightedVeroneseDerivation hd hne hw₁ hw₂ D f.1 = (D f).1 :=
  (existsUnique_weightedVeronese_derivation_extension hd hne hw₁ hw₂ D).choose_spec.1 f

/-- The canonical extension `extendWeightedVeroneseDerivation` is a `d`-graded derivation. -/
theorem extendWeightedVeroneseDerivation_isModGradedDerivation
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)) :
    IsModGradedDerivation w d (extendWeightedVeroneseDerivation hd hne hw₁ hw₂ D) :=
  isModGradedDerivation_of_preserves_weightedVeronese hd fun p hp ↦ by
    rw [extendWeightedVeroneseDerivation_apply hd hne hw₁ hw₂ D ⟨p, hp⟩]; exact (D ⟨p, hp⟩).2

/-- Uniqueness of `extendWeightedVeroneseDerivation`: any `K`-derivation `S` agreeing with `D` on
`weightedVeroneseSubalgebra K w d` equals `extendWeightedVeroneseDerivation`. -/
theorem extendWeightedVeroneseDerivation_unique
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    (D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d))
    {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : ∀ f : weightedVeroneseSubalgebra K w d, S f.1 = (D f).1) :
    S = extendWeightedVeroneseDerivation hd hne hw₁ hw₂ D :=
  (existsUnique_weightedVeronese_derivation_extension hd hne hw₁ hw₂ D).choose_spec.2 S hS

end DerivationExtension

/-! ### 4. Vasconcelos radical-extension locally nilpotent derivation ascent -/

section RadicalAscent

private theorem apply_div_of_apply_eq_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hy0 : y ≠ 0) (hDy : D y = 0) :
    D (x / y) = D x / y := by
  have h := congrArg D (div_mul_cancel₀ x hy0)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, hDy, mul_zero, zero_add] at h
  exact (eq_div_iff hy0).mpr (by rw [mul_comm]; exact h)

private theorem iterate_div_of_apply_eq_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hy0 : y ≠ 0) (hDy : D y = 0) (n : ℕ) :
    (⇑D)^[n] (x / y) = (⇑D)^[n] x / y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      apply_div_of_apply_eq_zero D hy0 hDy, ih]

private theorem apply_eval₂_slice {K L₀ F : Type*} [Field K] [Field L₀] [Field F] [Algebra K F]
    (D : Derivation K F F) (j : L₀ →+* F) (hj : ∀ c : L₀, D (j c) = 0)
    {t : F} (ht : D t = 1) (g : Polynomial L₀) :
    D (Polynomial.eval₂ j t g) = Polynomial.eval₂ j t g.derivative := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      D.leibniz, smul_eq_mul, smul_eq_mul, hj c, mul_zero, add_zero, D.leibniz_pow, ht,
      smul_eq_mul, mul_one, nsmul_eq_mul, map_mul, _root_.map_natCast j n]
    ring

private theorem exists_iterate_eq_zero_of_poly_root
    {K L₀ F : Type*} [Field K] [CharZero K] [Field L₀] [CharZero L₀] [Field F] [Algebra K F]
    (S_F : Derivation K F F) (φ : Polynomial L₀ →+* F) (hφ_inj : Function.Injective φ)
    (hS_F_φ : ∀ g : Polynomial L₀, S_F (φ g) = φ g.derivative)
    (B_loc : Subalgebra K F) (hS_B_loc : ∀ z ∈ B_loc, S_F z ∈ B_loc)
    (hB_loc_int : ∀ u ∈ B_loc,
      let : Algebra (Polynomial L₀) F := φ.toAlgebra
      IsIntegral (Polynomial L₀) u)
    {d : ℕ} (hd : 1 ≤ d) {u : F} (hu : u ∈ B_loc) {g : Polynomial L₀} (hug : u ^ d = φ g) :
    ∃ n : ℕ, (⇑S_F)^[n] u = 0 := by
  let : Algebra (Polynomial L₀) F := φ.toAlgebra
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsIntegrallyClosed (Polynomial L₀) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let Qpoly := FractionRing (Polynomial L₀)
  let ψ : Qpoly →ₐ[Polynomial L₀] F :=
    IsFractionRing.liftAlgHom (R := Polynomial L₀) (A := Polynomial L₀) (K := Qpoly) (L := F)
      (g := Algebra.ofId (Polynomial L₀) F) hφ_inj
  have hψ_inj : Function.Injective ψ := ψ.toRingHom.injective
  have hind : ∀ N : ℕ, ∀ u : F, u ∈ B_loc → ∀ g : Polynomial L₀,
      g.natDegree ≤ N → u ^ d = φ g → ∃ n : ℕ, (⇑S_F)^[n] u = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u hu g hdeg hug
      by_cases hdeg0 : g.natDegree = 0
      · by_cases hu0 : u = 0
        · exact ⟨0, hu0⟩
        · refine ⟨1, ?_⟩
          rw [Function.iterate_one]
          have hgd0 : g.derivative = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
          have hpow0 : S_F (u ^ d) = 0 := by rw [hug, hS_F_φ, hgd0, map_zero]
          rw [S_F.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at hpow0
          exact (mul_eq_zero.mp hpow0).resolve_left
            (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hu0))
      · let u₁ : F := S_F u
        by_cases hu₁0 : u₁ = 0
        · exact ⟨1, by simpa only [Function.iterate_one] using hu₁0⟩
        · have hg_ne : g ≠ 0 := fun h0 ↦ hdeg0 (by rw [h0, Polynomial.natDegree_zero])
          have hdL₀ : ((d : L₀) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
          let q : Polynomial L₀ := Polynomial.C ((d : L₀) ^ d) * g ^ (d - 1)
          have hq_ne : q ≠ 0 :=
            mul_ne_zero (Polynomial.C_ne_zero.mpr hdL₀) (pow_ne_zero _ hg_ne)
          have hrel : φ q * u₁ ^ d = φ (g.derivative ^ d) := by
            have hS_pow : (d : F) * u ^ (d - 1) * u₁ = φ g.derivative := by
              have h := congrArg S_F hug
              rwa [S_F.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hS_F_φ] at h
            have hφC : φ (Polynomial.C (d : L₀)) = (d : F) := by
              rw [Polynomial.C_eq_natCast, _root_.map_natCast]
            calc φ q * u₁ ^ d = (d : F) ^ d * (φ g) ^ (d - 1) * u₁ ^ d := by
                  simp only [q, map_mul, map_pow, hφC]
              _ = (d : F) ^ d * (u ^ (d - 1)) ^ d * u₁ ^ d := by
                  rw [← hug, ← pow_mul, ← pow_mul, mul_comm d (d - 1)]
              _ = ((d : F) * u ^ (d - 1) * u₁) ^ d := by ring
              _ = φ (g.derivative ^ d) := by rw [hS_pow, map_pow]
          let z : Qpoly :=
            algebraMap (Polynomial L₀) Qpoly (g.derivative ^ d) /
              algebraMap (Polynomial L₀) Qpoly q
          have hψz : ψ z = u₁ ^ d := by
            rw [map_div₀, ψ.commutes, ψ.commutes]
            exact (div_eq_iff ((map_ne_zero_iff φ hφ_inj).mpr hq_ne)).mpr
              (by rw [mul_comm]; exact hrel.symm)
          have hu₁_mem : u₁ ∈ B_loc := hS_B_loc u hu
          have hz_int : IsIntegral (Polynomial L₀) z :=
            (isIntegral_algHom_iff ψ hψ_inj).mp (hψz.symm ▸ (hB_loc_int u₁ hu₁_mem).pow d)
          obtain ⟨g₁, hg₁⟩ := (IsIntegrallyClosed.isIntegral_iff (K := Qpoly)).mp hz_int
          have hu₁_eq : u₁ ^ d = φ g₁ := by rw [← hψz, ← hg₁, ψ.commutes]; rfl
          have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ pow_ne_zero d hu₁0 (by rw [hu₁_eq, h0, map_zero])
          have hpoly_eq : q * g₁ = g.derivative ^ d := hφ_inj (by rw [map_mul, ← hu₁_eq, hrel])
          have hdeg_eq : (d - 1) * g.natDegree + g₁.natDegree = d * g.derivative.natDegree := by
            rw [← Polynomial.natDegree_pow g.derivative d, ← hpoly_eq,
              Polynomial.natDegree_mul hq_ne hg₁_ne]
            dsimp only [q]; rw [Polynomial.natDegree_C_mul hdL₀, Polynomial.natDegree_pow]
          have hlt_N : g₁.natDegree < N := by
            have hder_lt := Polynomial.natDegree_derivative_lt hdeg0
            have hmul_le : d * g.derivative.natDegree ≤ d * (g.natDegree - 1) :=
              Nat.mul_le_mul_left d (by omega)
            have hsub_mul : d * (g.natDegree - 1) + d = d * g.natDegree := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg0)]
            have hd_mul : (d - 1) * g.natDegree + g.natDegree = d * g.natDegree := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hd]
            omega
          obtain ⟨m, hm⟩ := ih g₁.natDegree hlt_N u₁ hu₁_mem g₁ le_rfl hu₁_eq
          exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  exact hind g.natDegree u hu g le_rfl hug

private noncomputable def locSubalgebra {K B : Type*} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] (C R₀ : Subalgebra K B) (hR₀ : R₀ ≤ C) : Subalgebra K (FractionRing B) where
  carrier := {z : FractionRing B | ∃ (x : C) (y : R₀), y ≠ 0 ∧
    z = algebraMap B (FractionRing B) x.1 / algebraMap B (FractionRing B) y.1}
  mul_mem' := by
    rintro _ _ ⟨x₁, y₁, hy₁, rfl⟩ ⟨x₂, y₂, hy₂, rfl⟩
    exact ⟨x₁ * x₂, y₁ * y₂, mul_ne_zero hy₁ hy₂, by
      simp only [Subalgebra.coe_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, hy₁, rfl⟩ ⟨x₂, y₂, hy₂, rfl⟩
    refine ⟨x₁ * ⟨y₂.1, hR₀ y₂.2⟩ + x₂ * ⟨y₁.1, hR₀ y₁.2⟩, y₁ * y₂, mul_ne_zero hy₁ hy₂, ?_⟩
    have h1 : algebraMap B (FractionRing B) y₁.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr
        fun h0 ↦ hy₁ (Subtype.ext h0)
    have h2 : algebraMap B (FractionRing B) y₂.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr
        fun h0 ↦ hy₂ (Subtype.ext h0)
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul]; field_simp [h1, h2]
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  algebraMap_mem' k := ⟨algebraMap K C k, 1, one_ne_zero, by
    rw [Subalgebra.coe_one, map_one, div_one, Subalgebra.coe_algebraMap,
      ← IsScalarTower.algebraMap_apply K B (FractionRing B)]⟩

private noncomputable def locSubfield {K B : Type*} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] (R₀ : Subalgebra K B) : Subfield (FractionRing B) where
  __ := locSubalgebra R₀ R₀ le_rfl
  neg_mem' := by rintro _ ⟨x, y, hy, rfl⟩; exact ⟨-x, y, hy, by simp [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨x, y, hy, rfl⟩
    by_cases hx0 : x = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hx0]⟩
    · exact ⟨y, x, hx0, inv_div _ _⟩

/-- **Radical-extension locally nilpotent derivation ascent**: let `A ≤ B` be an integral extension
of domains over a characteristic-zero field `K`, and let `S` be a `K`-derivation of `B` preserving
`A` whose restriction to `A` is locally nilpotent. Then every `b ∈ B` with `b ^ d ∈ A` (`1 ≤ d`)
is annihilated by some iterate of `S`. -/
theorem exists_iterate_eq_zero_of_pow_mem_integral_subalgebra
    {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    (A : Subalgebra K B) [Algebra.IsIntegral A B]
    (S : Derivation K B B) (hSA : ∀ a ∈ A, S a ∈ A)
    (hLND : (derivationRestrictSubalgebra S A hSA).IsLocallyNilpotent)
    {b : B} {d : ℕ} (hd : 1 ≤ d) (hbd : b ^ d ∈ A) :
    ∃ n : ℕ, (⇑S)^[n] b = 0 := by
  classical
  let D : Derivation K A A := derivationRestrictSubalgebra S A hSA
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  by_cases hD0 : D = 0
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one]
    refine Derivation.apply_eq_zero_of_isAlgebraic S (fun a ha ↦ ?_)
      (Algebra.IsIntegral.isIntegral (R := A) b).isAlgebraic
    simpa only [D, zero_apply, Subtype.ext_iff, coe_derivationRestrictSubalgebra_apply,
      ZeroMemClass.coe_zero] using DFunLike.congr_fun hD0 ⟨a, ha⟩
  · obtain ⟨c, hc_mem, hc_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt (Derivation.plinthIdeal_eq_bot_iff hLND).mp hD0)
    obtain ⟨s, hs⟩ := (D.mem_plinthIdeal_iff c).mp hc_mem
    let F := FractionRing B
    let ιB : B →+* F := algebraMap B F
    have hιB_inj : Function.Injective ιB := IsFractionRing.injective B F
    let S_F : Derivation K F F := S.localization B⁰ F
    have hS_F_ιB : ∀ x : B, S_F (ιB x) = ιB (S x) := fun x ↦
      Derivation.localization_algebraMap B⁰ F S x
    let R₀ : Subalgebra K B := A ⊓ S.kerSubalgebra
    have hS_F_R₀ : ∀ y : R₀, S_F (ιB y.1) = 0 := fun y ↦ by
      rw [hS_F_ιB, (S.mem_kerSubalgebra_iff y.1).mp y.2.2, map_zero]
    have hιB_R₀_ne : ∀ {y : R₀}, y ≠ 0 → ιB y.1 ≠ 0 := fun {y} hy ↦
      (map_ne_zero_iff ιB hιB_inj).mpr fun h0 ↦ hy (Subtype.ext h0)
    let A_loc : Subalgebra K F := locSubalgebra A R₀ inf_le_left
    let B_loc : Subalgebra K F := locSubalgebra (⊤ : Subalgebra K B) R₀ le_top
    let L₀ : Subfield F := locSubfield R₀
    have hS_A_loc : ∀ z ∈ A_loc, S_F z ∈ A_loc := by
      rintro _ ⟨a, y, hy, rfl⟩
      exact ⟨D a, y, hy, by
        rw [apply_div_of_apply_eq_zero S_F (hιB_R₀_ne hy) (hS_F_R₀ y), hS_F_ιB]; rfl⟩
    have hS_B_loc : ∀ z ∈ B_loc, S_F z ∈ B_loc := by
      rintro _ ⟨x, y, hy, rfl⟩
      exact ⟨⟨S x.1, trivial⟩, y, hy, by
        rw [apply_div_of_apply_eq_zero S_F (hιB_R₀_ne hy) (hS_F_R₀ y), hS_F_ιB]⟩
    let D_loc : Derivation K A_loc A_loc := derivationRestrictSubalgebra S_F A_loc hS_A_loc
    have hD_loc_LND : D_loc.IsLocallyNilpotent := by
      rintro ⟨_, a, y, hy, rfl⟩
      obtain ⟨n, hn⟩ := hLND a
      refine ⟨n, Subtype.ext ?_⟩
      rw [coe_iterate_derivationRestrictSubalgebra, ZeroMemClass.coe_zero,
        iterate_div_of_apply_eq_zero S_F (hιB_R₀_ne hy) (hS_F_R₀ y) n,
        Derivation.iterate_localization_algebraMap]
      have hSn : (⇑S)^[n] a.1 = 0 := by
        rw [← coe_iterate_derivationRestrictSubalgebra S A hSA n a, hn]; rfl
      rw [hSn, map_zero, zero_div]
    let c₀ : R₀ := ⟨c.1.1, c.1.2, congrArg Subtype.val ((D.mem_kerSubalgebra_iff c.1).mp c.2)⟩
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
      hc_ne (Subtype.ext (Subtype.ext (congrArg (fun z : R₀ ↦ z.1) h0)))
    let t : A_loc := ⟨ιB s.1 / ιB c₀.1, ⟨s, c₀, hc₀_ne, rfl⟩⟩
    have ht : D_loc t = 1 := Subtype.ext <| by
      change S_F (ιB s.1 / ιB c₀.1) = 1
      rw [apply_div_of_apply_eq_zero S_F (hιB_R₀_ne hc₀_ne) (hS_F_R₀ c₀), hS_F_ιB,
        show S s.1 = c₀.1 from congrArg Subtype.val hs, div_self (hιB_R₀_ne hc₀_ne)]
    have hL₀_ker : ∀ z : L₀, z.1 ∈ A_loc ∧ S_F z.1 = 0 := by
      rintro ⟨_, a, y, hy, rfl⟩
      exact ⟨⟨⟨a.1, a.2.1⟩, y, hy, rfl⟩, by
        rw [apply_div_of_apply_eq_zero S_F (hιB_R₀_ne hy) (hS_F_R₀ y), hS_F_R₀ a, zero_div]⟩
    have hker_L₀ : ∀ z : D_loc.kerSubalgebra, (z.1 : F) ∈ L₀ := by
      rintro ⟨⟨z, a, y, hy, rfl⟩, hz⟩
      have hSa : S a.1 = 0 := by
        have h0 : S_F (ιB a.1 / ιB y.1) = 0 :=
          congrArg Subtype.val ((D_loc.mem_kerSubalgebra_iff _).mp hz)
        rw [apply_div_of_apply_eq_zero S_F (hιB_R₀_ne hy) (hS_F_R₀ y), hS_F_ιB,
          div_eq_zero_iff] at h0
        exact hιB_inj ((h0.resolve_right (hιB_R₀_ne hy)).trans (map_zero ιB).symm)
      exact ⟨⟨a.1, a.2, hSa⟩, y, hy, rfl⟩
    let e₀ : L₀ ≃+* D_loc.kerSubalgebra :=
      { toFun := fun z ↦ ⟨⟨z.1, (hL₀_ker z).1⟩, Subtype.ext (hL₀_ker z).2⟩
        invFun := fun z ↦ ⟨z.1.1, hker_L₀ z⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let e : Polynomial L₀ ≃+* A_loc :=
      (Polynomial.mapEquiv e₀).trans (Derivation.slicePolyAlgEquiv hD_loc_LND ht).toRingEquiv
    let φ : Polynomial L₀ →+* F := A_loc.val.toRingHom.comp e.toRingHom
    have hφ_eval₂ : ∀ g : Polynomial L₀, φ g = Polynomial.eval₂ L₀.subtype t.1 g := fun g ↦ by
      change A_loc.val.toRingHom
        (Polynomial.eval₂ (algebraMap D_loc.kerSubalgebra A_loc) t
          (Polynomial.map e₀.toRingHom g)) = Polynomial.eval₂ L₀.subtype t.1 g
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; rfl
    have hS_F_φ : ∀ g : Polynomial L₀, S_F (φ g) = φ g.derivative := fun g ↦ by
      rw [hφ_eval₂ g, hφ_eval₂ g.derivative]
      exact apply_eval₂_slice S_F L₀.subtype (fun z ↦ (hL₀_ker z).2)
        (congrArg Subtype.val ht) g
    have hφ_range : ∀ z ∈ A_loc, ∃ g : Polynomial L₀, φ g = z := fun z hz ↦
      ⟨e.symm ⟨z, hz⟩, by change (e (e.symm ⟨z, hz⟩) : F) = z; rw [e.apply_symm_apply]⟩
    have hB_loc_int : ∀ u ∈ B_loc,
        let : Algebra (Polynomial L₀) F := φ.toAlgebra
        IsIntegral (Polynomial L₀) u := by
      rintro _ ⟨x, y, hy, rfl⟩
      let : Algebra (Polynomial L₀) F := φ.toAlgebra
      obtain ⟨P, hP_monic, hPx⟩ := Algebra.IsIntegral.isIntegral (R := A) x.1
      let jA : A →+* Polynomial L₀ :=
        e.symm.toRingHom.comp
          { toFun := fun a ↦ ⟨ιB a.1, ⟨a, 1, one_ne_zero, by simp [ιB, F]⟩⟩
            map_one' := Subtype.ext (map_one ιB)
            map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul ιB a₁.1 a₂.1)
            map_zero' := Subtype.ext (map_zero ιB)
            map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add ιB a₁.1 a₂.1) }
      have hxF_int : IsIntegral (Polynomial L₀) (ιB x.1) := by
        refine ⟨P.map jA, hP_monic.map jA, ?_⟩
        rw [Polynomial.eval₂_map,
          show (algebraMap (Polynomial L₀) F).comp jA = ιB.comp (algebraMap A B) from
            RingHom.ext fun a ↦ by
              change (e (e.symm ⟨ιB a.1, _⟩) : F) = ιB a.1; rw [e.apply_symm_apply]]
        have h0 := congrArg ιB hPx
        rw [map_zero] at h0
        simpa only [Polynomial.aeval_def, Polynomial.hom_eval₂] using h0
      have hy_inv_mem : (ιB y.1)⁻¹ ∈ A_loc :=
        (hL₀_ker ⟨(ιB y.1)⁻¹, ⟨1, y, hy, by rw [Subalgebra.coe_one, map_one, one_div]⟩⟩).1
      obtain ⟨gy, hgy⟩ := hφ_range _ hy_inv_mem
      rw [div_eq_mul_inv]
      exact hxF_int.mul (hgy ▸ isIntegral_algebraMap (x := gy))
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : CharZero L₀ := ⟨fun m n h ↦ Nat.cast_injective (R := F) (congrArg Subtype.val h)⟩
    obtain ⟨g, hg⟩ := hφ_range ((ιB b) ^ d)
      ⟨⟨b ^ d, hbd⟩, 1, one_ne_zero, by simp [ιB, F, map_pow]⟩
    obtain ⟨n, hn⟩ := exists_iterate_eq_zero_of_poly_root S_F φ
      (Subtype.val_injective.comp e.injective) hS_F_φ B_loc hS_B_loc hB_loc_int
      hd ⟨⟨b, trivial⟩, 1, one_ne_zero, by simp [ιB, F]⟩ hg.symm
    refine ⟨n, hιB_inj ?_⟩
    rw [map_zero, ← Derivation.iterate_localization_algebraMap B⁰ F S n b]
    exact hn

end RadicalAscent

section WeightedVeroneseLND

open MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Over a characteristic-zero field `K` (`1 ≤ d`), if a `K`-derivation `S` of `MvPolynomial ι K`
preserves `weightedVeroneseSubalgebra K w d` and its restriction to
`weightedVeroneseSubalgebra K w d` is locally nilpotent, then `S` is locally nilpotent on
`MvPolynomial ι K`. -/
theorem isLocallyNilpotent_of_weightedVeronese
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hS : ∀ p ∈ weightedVeroneseSubalgebra K w d, S p ∈ weightedVeroneseSubalgebra K w d)
    (hLND : (derivationRestrictSubalgebra S
      (weightedVeroneseSubalgebra K w d) hS).IsLocallyNilpotent) :
    S.IsLocallyNilpotent := by
  rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
  have : Algebra.IsIntegral (weightedVeroneseSubalgebra K w d) (MvPolynomial ι K) :=
    GradedAlgebra.isIntegral_of_veroneseSubalgebra (weightedHomogeneousSubmodule K w) (by omega)
  exact fun j ↦ exists_iterate_eq_zero_of_pow_mem_integral_subalgebra
    (weightedVeroneseSubalgebra K w d) S hS hLND hd (X_pow_mem_weightedVeroneseSubalgebra j)

/-- Over a characteristic-zero field `K` (`1 ≤ d`), if a `K`-derivation `S` of `MvPolynomial ι K`
extends a locally nilpotent derivation `D` of `weightedVeroneseSubalgebra K w d`, then `S` is
locally nilpotent on `MvPolynomial ι K`. -/
theorem isLocallyNilpotent_of_extends_weightedVeronese
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)}
    (hLND : D.IsLocallyNilpotent)
    {S : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)}
    (hExt : ∀ f : weightedVeroneseSubalgebra K w d, S f.1 = (D f).1) :
    S.IsLocallyNilpotent := by
  have hS : ∀ p ∈ weightedVeroneseSubalgebra K w d, S p ∈ weightedVeroneseSubalgebra K w d :=
    fun p hp ↦ by rw [hExt ⟨p, hp⟩]; exact (D ⟨p, hp⟩).2
  have hres : derivationRestrictSubalgebra S (weightedVeroneseSubalgebra K w d) hS = D :=
    Derivation.ext fun f ↦ Subtype.ext (hExt f)
  exact isLocallyNilpotent_of_weightedVeronese hd hS (hres ▸ hLND)

/-- The canonical extension `extendWeightedVeroneseDerivation` of a locally nilpotent derivation on
`weightedVeroneseSubalgebra K w d` is locally nilpotent on `MvPolynomial ι K`. -/
theorem extendWeightedVeroneseDerivation_isLocallyNilpotent
    {K : Type*} [Field K] [CharZero K] {ι : Type*} {w : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hw₁ : w i₁ = 1) (hw₂ : w i₂ = 1)
    {D : Derivation K (weightedVeroneseSubalgebra K w d) (weightedVeroneseSubalgebra K w d)}
    (hLND : D.IsLocallyNilpotent) :
    (extendWeightedVeroneseDerivation hd hne hw₁ hw₂ D).IsLocallyNilpotent :=
  isLocallyNilpotent_of_extends_weightedVeronese hd hLND
    (extendWeightedVeroneseDerivation_apply hd hne hw₁ hw₂ D)

end WeightedVeroneseLND

end Papers.arxiv_2307_07823

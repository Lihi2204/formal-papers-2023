module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Fakhruddin's Local Algebra Rank Bound

Formalization of Fakhruddin's local-algebra rank bound cited as Theorem 3.1 in
Minchan Kang, *Integral periodic orbits on affine spaces* (`arXiv:2310.07404v1`).

## Main declarations

* `Papers.arxiv_2310_07404.cyclicShiftEquiv`, `Papers.arxiv_2310_07404.cyclicPermAlgEquiv`,
  `Papers.arxiv_2310_07404.restrictCyclicPerm`: the cyclic coordinate shift on `Fin m`, the
  induced `R`-algebra automorphism of `Fin m → R`, and its restriction to an invariant subalgebra
  `A`.
* `Papers.arxiv_2310_07404.localCotangentMap`: induced map on `IsLocalRing.CotangentSpace`
  defined via Mathlib's `Ideal.mapCotangent`.
* `Papers.arxiv_2310_07404.isLocalRing_of_forall_dvd_sub`,
  `Papers.arxiv_2310_07404.mem_maximalIdeal_of_forall_dvd_sub`,
  `Papers.arxiv_2310_07404.maximalIdeal_subalgebra_le_dvd_p`: characterization of local
  `ℤ_[p]`-subalgebras of `Fin m → ℤ_[p]` and their maximal ideals via divisibility by `p`.
* `Papers.arxiv_2310_07404.residueField_map_restrictCyclicPerm_eq_id`,
  `Papers.arxiv_2310_07404.cotangentSpace_map_restrictCyclicPerm_eq_iff`: triviality of the cyclic
  shift on the residue field and equivalence of trivial cotangent action with `(σ - 1)(𝔪) ⊆ 𝔪 ^ 2`.
* `Papers.arxiv_2310_07404.fakhruddin_local_algebra_rank_bound`: for any prime `p` and `n : ℕ`,
  if `A` is a local `ℤ_[p]`-subalgebra of `Fin (p ^ n) → ℤ_[p]` of rank `p ^ n` preserved by
  cyclic permutation `σ` acting trivially on `CotangentSpace A`, then `n = 0` for `p ≠ 2` and
  `n ≤ 1` for `p = 2`.
* `Papers.arxiv_2310_07404.witnessSubalgebraTwo`,
  `Papers.arxiv_2310_07404.instIsLocalRingWitnessSubalgebraTwo`,
  `Papers.arxiv_2310_07404.finrank_witnessSubalgebraTwo`,
  `Papers.arxiv_2310_07404.witnessSubalgebraTwo_mem_cyclicPerm`,
  `Papers.arxiv_2310_07404.cotangentSpace_map_restrictCyclicPerm_witnessSubalgebraTwo`:
  non-vacuity and sharpness witness at `p = 2`, `n = 1`.

## Source correspondence

*  (Theorem 3.1, lines 289–291 of `main.tex`,
  citing Fakhruddin Proposition 2.2 of `arXiv:2310.07404v1`):
  `fakhruddin_local_algebra_rank_bound`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

section CyclicPermutation

/-- The cyclic shift `i ↦ i + 1` on `Fin m` for `m ≠ 0`. -/
def cyclicShiftEquiv (m : ℕ) [NeZero m] : Fin m ≃ Fin m where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

@[simp]
theorem cyclicShiftEquiv_apply (m : ℕ) [NeZero m] (i : Fin m) :
    cyclicShiftEquiv m i = i + 1 := rfl

@[simp]
theorem cyclicShiftEquiv_symm_apply (m : ℕ) [NeZero m] (i : Fin m) :
    (cyclicShiftEquiv m).symm i = i - 1 := rfl

private theorem cyclicShiftEquiv_iterate (m : ℕ) [NeZero m] (k : ℕ) (i : Fin m) :
    (cyclicShiftEquiv m)^[k] i = i + Fin.ofNat m k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, cyclicShiftEquiv_apply, ih]
    have h1 : Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 :=
      Fin.ext (by simp [Fin.add_def, Nat.add_mod])
    rw [h1]; abel

private theorem cyclicShiftEquiv_iterate_card (m : ℕ) [NeZero m] (i : Fin m) :
    (cyclicShiftEquiv m)^[m] i = i := by
  rw [cyclicShiftEquiv_iterate]
  have h0 : Fin.ofNat m m = 0 := Fin.ext (by simp)
  rw [h0, add_zero]

/-- The `R`-algebra automorphism of `Fin m → R` given by cyclic permutation of coordinates
`v ↦ v ∘ cyclicShiftEquiv m`. -/
def cyclicPermAlgEquiv (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    (Fin m → R) ≃ₐ[R] (Fin m → R) where
  toFun v := v ∘ cyclicShiftEquiv m
  invFun v := v ∘ (cyclicShiftEquiv m).symm
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Definitional formula for `cyclicPermAlgEquiv`. -/
theorem cyclicPermAlgEquiv_def (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (v : Fin m → R) :
    cyclicPermAlgEquiv R m v = v ∘ cyclicShiftEquiv m := rfl

@[simp]
theorem cyclicPermAlgEquiv_apply (R : Type*) [CommRing R] (m : ℕ) [NeZero m]
    (v : Fin m → R) (i : Fin m) :
    cyclicPermAlgEquiv R m v i = v (i + 1) := rfl

@[simp]
theorem cyclicPermAlgEquiv_symm_apply (R : Type*) [CommRing R] (m : ℕ) [NeZero m]
    (v : Fin m → R) (i : Fin m) :
    (cyclicPermAlgEquiv R m).symm v i = v (i - 1) := rfl

private theorem cyclicPermAlgEquiv_iterate (R : Type*) [CommRing R] (m : ℕ) [NeZero m]
    (k : ℕ) (v : Fin m → R) (i : Fin m) :
    (cyclicPermAlgEquiv R m)^[k] v i = v (i + Fin.ofNat m k) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, cyclicPermAlgEquiv_apply]
    congr 1
    have h1 : Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 :=
      Fin.ext (by simp [Fin.add_def, Nat.add_mod])
    rw [h1]; abel

private theorem cyclicPermAlgEquiv_iterate_card (R : Type*) [CommRing R] (m : ℕ) [NeZero m]
    (v : Fin m → R) :
    (cyclicPermAlgEquiv R m)^[m] v = v := by
  ext i
  rw [cyclicPermAlgEquiv_iterate]
  have h0 : Fin.ofNat m m = 0 := Fin.ext (by simp)
  rw [h0, add_zero]

/-- Restriction of `cyclicPermAlgEquiv R m` to a `cyclicPermAlgEquiv`-invariant `R`-subalgebra
`A` of `Fin m → R`. -/
def restrictCyclicPerm {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (A : Subalgebra R (Fin m → R)) (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A) :
    A ≃ₐ[R] A where
  toFun x := ⟨cyclicPermAlgEquiv R m x.1, hpres x.1 x.2⟩
  invFun x := ⟨(cyclicPermAlgEquiv R m)^[m - 1] x.1, by
    have hmem : ∀ k : ℕ, (cyclicPermAlgEquiv R m)^[k] x.1 ∈ A := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hpres _ ih
    exact hmem (m - 1)⟩
  left_inv x := Subtype.ext <| by
    have hm : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))
    calc (cyclicPermAlgEquiv R m)^[m - 1] (cyclicPermAlgEquiv R m x.1)
        = (cyclicPermAlgEquiv R m)^[m - 1 + 1] x.1 := by rw [Function.iterate_succ_apply]
      _ = (cyclicPermAlgEquiv R m)^[m] x.1 := by rw [hm]
      _ = x.1 := cyclicPermAlgEquiv_iterate_card R m x.1
  right_inv x := Subtype.ext <| by
    have hm : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))
    calc cyclicPermAlgEquiv R m ((cyclicPermAlgEquiv R m)^[m - 1] x.1)
        = (cyclicPermAlgEquiv R m)^[m - 1 + 1] x.1 := by rw [Function.iterate_succ_apply']
      _ = (cyclicPermAlgEquiv R m)^[m] x.1 := by rw [hm]
      _ = x.1 := cyclicPermAlgEquiv_iterate_card R m x.1
  map_mul' _ _ := Subtype.ext (map_mul (cyclicPermAlgEquiv R m) _ _)
  map_add' _ _ := Subtype.ext (map_add (cyclicPermAlgEquiv R m) _ _)
  commutes' r := Subtype.ext ((cyclicPermAlgEquiv R m).commutes r)

@[simp]
theorem restrictCyclicPerm_apply_coe {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (A : Subalgebra R (Fin m → R)) (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A) (x : A) :
    ((restrictCyclicPerm A hpres x : A) : Fin m → R) = cyclicPermAlgEquiv R m x.1 := rfl

@[simp]
theorem restrictCyclicPerm_symm_apply_coe {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (A : Subalgebra R (Fin m → R)) (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A) (x : A) :
    (((restrictCyclicPerm A hpres).symm x : A) : Fin m → R) =
      (cyclicPermAlgEquiv R m).symm x.1 := by
  apply (cyclicPermAlgEquiv R m).injective
  rw [AlgEquiv.apply_symm_apply, ← restrictCyclicPerm_apply_coe A hpres, AlgEquiv.apply_symm_apply]

/-- The restricted cyclic permutation `restrictCyclicPerm A hpres` is a local ring automorphism. -/
scoped instance instIsLocalHomRestrictCyclicPerm {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (A : Subalgebra R (Fin m → R)) (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A) :
    IsLocalHom (restrictCyclicPerm A hpres : A →+* A) :=
  ⟨fun a ha ↦ by simpa using ha.map (restrictCyclicPerm A hpres).symm.toRingHom⟩

end CyclicPermutation

section LocalSubalgebra

private lemma isUnit_of_forall_isUnit_subalgebra {p m : ℕ} [Fact p.Prime] [NeZero m]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) {x : A} (hx : ∀ i : Fin m, IsUnit (x.1 i)) :
    IsUnit x := by
  let u : (Fin m → ℤ_[p])ˣ :=
    { val := x.1
      inv := fun i ↦ (((hx i).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      val_inv := funext fun i ↦ (hx i).mul_val_inv
      inv_val := funext fun i ↦ (hx i).val_inv_mul }
  have hu : (u : Fin m → ℤ_[p]) = x.1 := rfl
  have hint : IsIntegral ℤ_[p] ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) :=
    Algebra.IsIntegral.isIntegral _
  obtain ⟨P, hPmon, hPeq⟩ := hint
  have hd_pos : 1 ≤ P.natDegree := by
    by_contra! hd
    have hd0 : P.natDegree = 0 := Nat.lt_one_iff.mp hd
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmon hd0
    have h01 : (0 : Fin m → ℤ_[p]) = 1 := by simpa [hP1] using hPeq.symm
    exact zero_ne_one (congr_fun h01 (0 : Fin m))
  have hmul : x.1 ^ (P.natDegree - 1) *
      Polynomial.aeval ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) P = 0 := by
    rw [Polynomial.aeval_def, hPeq, mul_zero]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, P.coeff_natDegree,
    hPmon.leadingCoeff, one_smul, mul_add, Finset.mul_sum] at hmul
  have hpow : x.1 ^ (P.natDegree - 1) *
      ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) ^ P.natDegree =
      ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) := by
    have hd1 : P.natDegree = (P.natDegree - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
    conv_lhs => rhs; rw [hd1, pow_succ]
    rw [← mul_assoc, ← mul_pow, ← hu, Units.mul_inv, one_pow, one_mul]
  have hsum_mem : ∑ k ∈ Finset.range P.natDegree,
      x.1 ^ (P.natDegree - 1) *
        (P.coeff k • ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) ^ k) ∈ A := by
    refine A.sum_mem fun k hk ↦ ?_
    have hk_le : k ≤ P.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
    have hterm : x.1 ^ (P.natDegree - 1) *
        (P.coeff k • ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) ^ k) =
        P.coeff k • x.1 ^ (P.natDegree - 1 - k) := by
      rw [mul_smul_comm]
      congr 1
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hk_le, pow_add]
      rw [mul_assoc, ← mul_pow, ← hu, Units.mul_inv, one_pow, mul_one]
    rw [hterm]
    exact A.smul_mem (A.pow_mem x.2 _) _
  have hinv_eq : ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) =
      -(∑ k ∈ Finset.range P.natDegree,
        x.1 ^ (P.natDegree - 1) *
          (P.coeff k • ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) ^ k)) := by
    rw [hpow, add_comm] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hinv_mem : ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) ∈ A := hinv_eq ▸ A.neg_mem hsum_mem
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv_mem⟩, Subtype.ext ?_⟩
  change x.1 * ((u⁻¹ : (Fin m → ℤ_[p])ˣ) : Fin m → ℤ_[p]) = 1
  rw [← hu, Units.mul_inv]

/-- A `ℤ_[p]`-subalgebra `A` of `Fin m → ℤ_[p]` (`m ≠ 0`) whose elements have coordinates congruent
modulo `p` is a local ring. -/
theorem isLocalRing_of_forall_dvd_sub {p m : ℕ} [Fact p.Prime] [NeZero m]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p]))
    (hcong : ∀ a ∈ A, ∀ i j : Fin m, (p : ℤ_[p]) ∣ (a i - a j)) :
    IsLocalRing A := by
  have hnt : Nontrivial A :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congr_fun (congr_arg Subtype.val h) (0 : Fin m))⟩⟩
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ ?_
  have hdvd_of_nonunit : ∀ z : A, z ∈ nonunits A → ∀ i : Fin m, (p : ℤ_[p]) ∣ z.1 i := by
    intro z hz i
    by_contra hndvd
    have hunit : ∀ j : Fin m, IsUnit (z.1 j) := by
      intro j
      rw [PadicInt.isUnit_iff]
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ hndvd ?_)
      have hjdvd : (p : ℤ_[p]) ∣ z.1 j := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      have hsub := hcong z.1 z.2 i j
      simpa using dvd_add hsub hjdvd
    exact hz (isUnit_of_forall_isUnit_subalgebra A hunit)
  have hxd := hdvd_of_nonunit x hx (0 : Fin m)
  have hyd := hdvd_of_nonunit y hy (0 : Fin m)
  have hsum_dvd : (p : ℤ_[p]) ∣ (x + y).1 (0 : Fin m) := dvd_add hxd hyd
  have hunit0 : IsUnit ((x + y).1 (0 : Fin m)) :=
    hxy.map ((Pi.evalRingHom (fun _ : Fin m ↦ ℤ_[p]) (0 : Fin m)).comp A.val.toRingHom)
  rw [PadicInt.isUnit_iff] at hunit0
  have hlt : ‖(x + y).1 (0 : Fin m)‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hsum_dvd
  linarith

private lemma eval_residue_ker_eq_maximalIdeal {p m : ℕ} [Fact p.Prime]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) [IsLocalRing A] (i : Fin m) :
    RingHom.ker ((IsLocalRing.residue ℤ_[p]).comp
      ((Pi.evalRingHom (fun _ : Fin m ↦ ℤ_[p]) i).comp A.val.toRingHom)) =
      IsLocalRing.maximalIdeal A := by
  let φ : A →+* IsLocalRing.ResidueField ℤ_[p] :=
    (IsLocalRing.residue ℤ_[p]).comp
      ((Pi.evalRingHom (fun _ : Fin m ↦ ℤ_[p]) i).comp A.val.toRingHom)
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨algebraMap ℤ_[p] A r, ?_⟩
    change IsLocalRing.residue ℤ_[p] ((algebraMap ℤ_[p] (Fin m → ℤ_[p]) r) i) = _
    simp
  exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hsurj)

/-- Every element of the maximal ideal of a local `ℤ_[p]`-subalgebra `A ⊆ Fin m → ℤ_[p]` has all
coordinates divisible by `p`. -/
theorem maximalIdeal_subalgebra_le_dvd_p {p m : ℕ} [Fact p.Prime]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) [IsLocalRing A]
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) (i : Fin m) :
    (p : ℤ_[p]) ∣ x.1 i := by
  rw [← eval_residue_ker_eq_maximalIdeal A i, RingHom.mem_ker] at hx
  change IsLocalRing.residue ℤ_[p] (x.1 i) = 0 at hx
  rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at hx
  exact hx

/-- An element of a local `ℤ_[p]`-subalgebra `A ⊆ Fin m → ℤ_[p]` (`m ≠ 0`) lies in the maximal
ideal of `A` iff every coordinate is divisible by `p`. -/
theorem mem_maximalIdeal_of_forall_dvd_sub {p m : ℕ} [Fact p.Prime] [NeZero m]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) [IsLocalRing A] (x : A) :
    x ∈ IsLocalRing.maximalIdeal A ↔ ∀ i : Fin m, (p : ℤ_[p]) ∣ x.1 i := by
  refine ⟨fun hx i ↦ maximalIdeal_subalgebra_le_dvd_p A hx i, fun h ↦ ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hunit0 : IsUnit (x.1 (0 : Fin m)) :=
    hunit.map ((Pi.evalRingHom (fun _ : Fin m ↦ ℤ_[p]) (0 : Fin m)).comp A.val.toRingHom)
  rw [PadicInt.isUnit_iff] at hunit0
  have hlt : ‖x.1 (0 : Fin m)‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr (h (0 : Fin m))
  linarith

end LocalSubalgebra

section ResidueAndCotangent

/-- For a local `R`-subalgebra `A ⊆ Fin m → R` over a commutative local ring `R` (`m ≠ 0`),
`restrictCyclicPerm A hpres` acts as the identity on `IsLocalRing.ResidueField A`. -/
theorem residueField_map_restrictCyclicPerm_eq_id {R : Type*} [CommRing R] [IsLocalRing R]
    {m : ℕ} [NeZero m] (A : Subalgebra R (Fin m → R)) [IsLocalRing A]
    (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A) :
    IsLocalRing.ResidueField.map (restrictCyclicPerm A hpres : A →+* A) =
      RingHom.id (IsLocalRing.ResidueField A) := by
  let φ : A →+* IsLocalRing.ResidueField R :=
    (IsLocalRing.residue R).comp ((Pi.evalRingHom (fun _ : Fin m ↦ R) (0 : Fin m)).comp
      A.val.toRingHom)
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨algebraMap R A r, by change IsLocalRing.residue R r = _; rfl⟩
  have hker : RingHom.ker φ = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hsurj)
  ext c
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  have ha_mem : a - algebraMap R A (a.1 (0 : Fin m)) ∈ IsLocalRing.maximalIdeal A := by
    rw [← hker, RingHom.mem_ker]
    change IsLocalRing.residue R ((a - algebraMap R A (a.1 (0 : Fin m))).1 (0 : Fin m)) = 0
    simp [sub_self]
  have hres_eq :
      IsLocalRing.residue A a = IsLocalRing.residue A (algebraMap R A (a.1 (0 : Fin m))) := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact ha_mem
  rw [RingHom.id_apply, hres_eq, IsLocalRing.ResidueField.map_residue]
  congr 1

/-- Induced `ℤ`-linear map on canonical Mathlib local-ring cotangent spaces
`𝔪_R / 𝔪_R² → 𝔪_S / 𝔪_S²` for a local ring homomorphism `f : R →+* S`, defined via
`Ideal.mapCotangent`. -/
def localCotangentMap {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    IsLocalRing.CotangentSpace R →ₗ[ℤ] IsLocalRing.CotangentSpace S :=
  Ideal.mapCotangent (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S)
    f.toIntAlgHom (fun x hx ↦ map_nonunit f x hx)

/-- Action of `localCotangentMap` on `IsLocalRing.toCotangentSpace`. -/
lemma localCotangentMap_toCotangentSpace {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (x : IsLocalRing.maximalIdeal R) :
    localCotangentMap f (IsLocalRing.toCotangentSpace R x) =
      IsLocalRing.toCotangentSpace S ⟨f x.1, map_nonunit f x.1 x.2⟩ := rfl

/-- Action of `localCotangentMap` on `Ideal.toCotangent`. -/
lemma localCotangentMap_toCotangent {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (x : IsLocalRing.maximalIdeal R) :
    localCotangentMap f ((IsLocalRing.maximalIdeal R).toCotangent x) =
      (IsLocalRing.maximalIdeal S).toCotangent ⟨f x.1, map_nonunit f x.1 x.2⟩ := rfl

/-- `localCotangentMap` preserves the identity homomorphism. -/
lemma localCotangentMap_id {R : Type*} [CommRing R] [IsLocalRing R] :
    localCotangentMap (RingHom.id R) = LinearMap.id := by
  ext v
  obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R).toCotangent_surjective v
  rfl

/-- `localCotangentMap` respects composition of local ring homomorphisms. -/
lemma localCotangentMap_comp {R S U : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [CommRing U] [IsLocalRing U]
    (f : R →+* S) (g : S →+* U) [IsLocalHom f] [IsLocalHom g] :
    localCotangentMap (g.comp f) = (localCotangentMap g).comp (localCotangentMap f) := by
  ext v
  obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal R).toCotangent_surjective v
  rfl

/-- The restricted cyclic permutation `restrictCyclicPerm A hpres` acts trivially on
`IsLocalRing.CotangentSpace A` iff `σ x - x ∈ IsLocalRing.maximalIdeal A ^ 2` for all
`x ∈ IsLocalRing.maximalIdeal A`. -/
theorem cotangentSpace_map_restrictCyclicPerm_eq_iff {R : Type*} [CommRing R]
    {m : ℕ} [NeZero m] (A : Subalgebra R (Fin m → R)) [IsLocalRing A]
    (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A) :
    (∀ v : IsLocalRing.CotangentSpace A,
      localCotangentMap (restrictCyclicPerm A hpres : A →+* A) v = v) ↔
      ∀ x ∈ IsLocalRing.maximalIdeal A,
        restrictCyclicPerm A hpres x - x ∈ IsLocalRing.maximalIdeal A ^ 2 := by
  constructor
  · intro h x hx
    have hmap := h (IsLocalRing.toCotangentSpace A ⟨x, hx⟩)
    rw [localCotangentMap_toCotangentSpace,
      IsLocalRing.toCotangentSpace_apply, IsLocalRing.toCotangentSpace_apply,
      Ideal.toCotangent_eq] at hmap
    exact hmap
  · intro h v
    obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal A).toCotangent_surjective v
    rw [localCotangentMap_toCotangent, Ideal.toCotangent_eq]
    exact h x.1 x.2

end ResidueAndCotangent

section MainTheorem

private lemma dvd_pow_of_mem_maximalIdeal_pow {p m : ℕ} [Fact p.Prime]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) [IsLocalRing A] :
    ∀ k : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal A ^ k, ∀ i : Fin m, (p : ℤ_[p]) ^ k ∣ x.1 i := by
  intro k
  induction k with
  | zero => intro x _ i; simp
  | succ k ih =>
    intro x hx i
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun _ _ ha hb ↦ dvd_add ha hb)
    rw [pow_succ, Subalgebra.coe_mul, Pi.mul_apply]
    exact mul_dvd_mul (ih u hu i) (maximalIdeal_subalgebra_le_dvd_p A hv i)

private lemma delta_mem_maximalIdeal_pow {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    [IsLocalRing R] (A : Subalgebra R (Fin m → R)) [IsLocalRing A]
    (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A)
    (htriv : ∀ v : IsLocalRing.CotangentSpace A,
      localCotangentMap (restrictCyclicPerm A hpres : A →+* A) v = v) :
    ∀ k : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal A ^ k,
      restrictCyclicPerm A hpres x - x ∈ IsLocalRing.maximalIdeal A ^ (k + 1) := by
  let σ := restrictCyclicPerm A hpres
  have hbase0 : ∀ a : A, σ a - a ∈ IsLocalRing.maximalIdeal A := by
    intro a
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
    have hmap : IsLocalRing.residue A ((σ : A →+* A) a) = IsLocalRing.residue A a := by
      rw [← IsLocalRing.ResidueField.map_residue (σ : A →+* A) a,
        residueField_map_restrictCyclicPerm_eq_id A hpres, RingHom.id_apply]
    change IsLocalRing.residue A ((σ : A →+* A) a) - IsLocalRing.residue A a = 0
    rw [hmap, sub_self]
  have hbase1 : ∀ x ∈ IsLocalRing.maximalIdeal A, σ x - x ∈ IsLocalRing.maximalIdeal A ^ 2 :=
    (cotangentSpace_map_restrictCyclicPerm_eq_iff A hpres).mp htriv
  intro k
  induction k with
  | zero =>
    intro x _
    rw [zero_add, pow_one]
    exact hbase0 x
  | succ k ih =>
    intro x hx
    cases k with
    | zero =>
      rw [zero_add, pow_one] at hx
      exact hbase1 x hx
    | succ k =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun a b ha hb ↦ ?_)
      · have hleib : σ (u * v) - u * v = (σ u - u) * σ v + u * (σ v - v) := by
          rw [map_mul]; ring
        rw [hleib]
        have h1 : (σ u - u) * σ v ∈ IsLocalRing.maximalIdeal A ^ (k + 2 + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul (ih u hu) (map_nonunit (σ : A →+* A) v hv)
        have h2 : u * (σ v - v) ∈ IsLocalRing.maximalIdeal A ^ (k + 2 + 1) := by
          have hpow : IsLocalRing.maximalIdeal A ^ (k + 2 + 1) =
              IsLocalRing.maximalIdeal A ^ (k + 1) * IsLocalRing.maximalIdeal A ^ 2 := by
            rw [← pow_add]
          rw [hpow]
          exact Ideal.mul_mem_mul hu (hbase1 v hv)
        exact Ideal.add_mem _ h1 h2
      · rw [map_add]
        simpa only [add_sub_add_comm] using Ideal.add_mem _ ha hb

private lemma delta_iterate_mem_maximalIdeal_pow {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    [IsLocalRing R] (A : Subalgebra R (Fin m → R)) [IsLocalRing A]
    (hpres : ∀ x ∈ A, cyclicPermAlgEquiv R m x ∈ A)
    (htriv : ∀ v : IsLocalRing.CotangentSpace A,
      localCotangentMap (restrictCyclicPerm A hpres : A →+* A) v = v) :
    ∀ k : ℕ, ∀ a : A,
      ((restrictCyclicPerm A hpres).toLinearMap - (LinearMap.id : A →ₗ[R] A))^[k] a ∈
        IsLocalRing.maximalIdeal A ^ k := by
  let Δ : Module.End R A := (restrictCyclicPerm A hpres).toLinearMap - LinearMap.id
  change ∀ k : ℕ, ∀ a : A, Δ^[k] a ∈ IsLocalRing.maximalIdeal A ^ k
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [Function.iterate_succ_apply']
    exact delta_mem_maximalIdeal_pow A hpres htriv k _ (ih a)

private lemma exists_pow_smul_mem_subalgebra {p m : ℕ} [Fact p.Prime]
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) (hrank : Module.finrank ℤ_[p] A = m) :
    ∃ r : ℕ, ∀ v : Fin m → ℤ_[p], (p : ℤ_[p]) ^ r • v ∈ A := by
  let b0 : Module.Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p]) := Pi.basisFun ℤ_[p] (Fin m)
  have hfin : Module.finrank ℤ_[p] (Subalgebra.toSubmodule A) =
      Module.finrank ℤ_[p] (Fin m → ℤ_[p]) := by
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨b', a, ab', hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq b0 (N := Subalgebra.toSubmodule A) hfin
  have ha_ne : ∀ i : Fin m, a i ≠ 0 := by
    intro i hi
    apply ab'.ne_zero i
    apply Subtype.ext
    simpa [hi] using hsnf i
  let r : ℕ := Finset.univ.sup fun i : Fin m ↦ (a i).valuation
  refine ⟨r, fun v ↦ ?_⟩
  have hb_mem : ∀ i : Fin m, (p : ℤ_[p]) ^ r • b' i ∈ A := by
    intro i
    have hri : (a i).valuation ≤ r :=
      Finset.le_sup (f := fun i : Fin m ↦ (a i).valuation) (Finset.mem_univ i)
    let u := PadicInt.unitCoeff (ha_ne i)
    have hspec : a i = (u : ℤ_[p]) * (p : ℤ_[p]) ^ (a i).valuation :=
      PadicInt.unitCoeff_spec (ha_ne i)
    have hspec' : (p : ℤ_[p]) ^ (a i).valuation = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * a i := by
      conv_lhs => rw [← one_mul ((p : ℤ_[p]) ^ (a i).valuation), ← Units.inv_mul u, mul_assoc,
        ← hspec]
    have hpow_smul : (p : ℤ_[p]) ^ (a i).valuation • b' i ∈ A := by
      have heq : (p : ℤ_[p]) ^ (a i).valuation • b' i =
          (u⁻¹ : ℤ_[p]ˣ) • (ab' i : Fin m → ℤ_[p]) := by
        rw [hsnf i, hspec', mul_smul, Units.smul_def]
      rw [heq]
      exact A.smul_mem (ab' i).2 _
    have hdiff : (p : ℤ_[p]) ^ r • b' i =
        (p : ℤ_[p]) ^ (r - (a i).valuation) • ((p : ℤ_[p]) ^ (a i).valuation • b' i) := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel hri]
    rw [hdiff]
    exact A.smul_mem hpow_smul _
  have hv_eq : v = ∑ i : Fin m, b'.repr v i • b' i := (b'.sum_repr v).symm
  rw [hv_eq, Finset.smul_sum]
  refine A.sum_mem fun i _ ↦ ?_
  rw [smul_comm]
  exact A.smul_mem (hb_mem i) _

private lemma minpoly_cyclicPerm_linearMap (p m : ℕ) [Fact p.Prime] [NeZero m] :
    minpoly ℚ_[p] (cyclicPermAlgEquiv ℚ_[p] m).toLinearMap =
      Polynomial.X ^ m - 1 := by
  let σ : Module.End ℚ_[p] (Fin m → ℚ_[p]) := (cyclicPermAlgEquiv ℚ_[p] m).toLinearMap
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hpow : ∀ k : ℕ, ∀ v : Fin m → ℚ_[p], (σ ^ k) v = (cyclicPermAlgEquiv ℚ_[p] m)^[k] v := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      rfl
  have hσm : σ ^ m = 1 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [hpow m v, cyclicPermAlgEquiv_iterate_card, one_apply_eq_self]
  have haeval : Polynomial.aeval σ (Polynomial.X ^ m - 1 : Polynomial ℚ_[p]) = 0 := by
    simp [hσm]
  have hmon : (Polynomial.X ^ m - 1 : Polynomial ℚ_[p]).Monic := by
    refine Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hm_pos)
  refine (minpoly.unique ℚ_[p] σ hmon haeval fun q hqmon hq ↦ ?_).symm
  by_contra! hlt
  have hqdeg_le : q.natDegree < m := by
    have hdeg_m : (Polynomial.X ^ m - 1 : Polynomial ℚ_[p]).degree = m :=
      Polynomial.degree_X_pow_sub_C hm_pos 1
    rw [hdeg_m, Polynomial.degree_eq_natDegree hqmon.ne_zero] at hlt
    exact_mod_cast hlt
  let e0 : Fin m → ℚ_[p] := Pi.single (0 : Fin m) 1
  have hcoeff0 : ∀ j : ℕ, j < m → q.coeff j = 0 := by
    intro j hj
    have hev := congr_fun (congr_arg (fun f : Module.End ℚ_[p] (Fin m → ℚ_[p]) ↦ f e0) hq)
      (-Fin.ofNat m j)
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.zero_apply, Pi.zero_apply] at hev
    have hj_term : ∀ k ∈ Finset.range (q.natDegree + 1),
        (q.coeff k • σ ^ k) e0 (-Fin.ofNat m j) = if k = j then q.coeff j else 0 := by
      intro k hk
      have hk_lt : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) hqdeg_le
      rw [LinearMap.smul_apply, Pi.smul_apply, hpow k e0, cyclicPermAlgEquiv_iterate]
      have hidx : -Fin.ofNat m j + Fin.ofNat m k = 0 ↔ k = j := by
        rw [neg_add_eq_zero, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat,
          Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hj, eq_comm]
      simp only [e0, Pi.single_apply, hidx]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    rw [Finset.sum_congr rfl hj_term] at hev
    by_cases hmem : j < q.natDegree + 1
    · simpa [Finset.sum_ite_eq', hmem] using hev
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hq0 : q = 0 := by
    ext j
    by_cases hj : j < m
    · simp [hcoeff0 j hj]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hqdeg_le (not_lt.mp hj))]
  exact hqmon.ne_zero hq0

private lemma minpoly_scaled_delta (p m : ℕ) [Fact p.Prime] [NeZero m] :
    minpoly ℚ_[p]
      ((p : ℚ_[p])⁻¹ • ((cyclicPermAlgEquiv ℚ_[p] m).toLinearMap - LinearMap.id)) =
      Polynomial.C (((p : ℚ_[p]) ^ m)⁻¹) *
        ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m - 1) := by
  let σ : Module.End ℚ_[p] (Fin m → ℚ_[p]) := (cyclicPermAlgEquiv ℚ_[p] m).toLinearMap
  let B : Module.End ℚ_[p] (Fin m → ℚ_[p]) := (p : ℚ_[p])⁻¹ • (σ - LinearMap.id)
  let Q : Polynomial ℚ_[p] :=
    Polynomial.C (((p : ℚ_[p]) ^ m)⁻¹) *
      ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m - 1)
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hσ_eq : (p : ℚ_[p]) • B + 1 = σ := by
    change (p : ℚ_[p]) • ((p : ℚ_[p])⁻¹ • (σ - LinearMap.id)) + LinearMap.id = σ
    rw [smul_smul, mul_inv_cancel₀ hp_ne, one_smul, sub_add_cancel]
  have hσ_min := minpoly_cyclicPerm_linearMap p m
  have haeval_B : Polynomial.aeval B Q = 0 := by
    have h1 : Polynomial.aeval B (Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) = σ := by
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hσ_eq
    have h2 : Polynomial.aeval σ (Polynomial.X ^ m - 1 : Polynomial ℚ_[p]) = 0 := by
      rw [← hσ_min]
      exact minpoly.aeval ℚ_[p] σ
    simp only [Q, map_mul, map_sub, map_pow, map_one, h1]
    have h2' : σ ^ m - 1 = 0 := by simpa using h2
    rw [h2', mul_zero]
  have hlin_deg : (Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X (p : ℚ_[p]) hp_ne
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X (p : ℚ_[p]) hp_ne]
      exact Nat.zero_lt_one
  have hlin_lc : (Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1).leadingCoeff = (p : ℚ_[p]) := by
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
    · exact Polynomial.leadingCoeff_C_mul_X (p : ℚ_[p])
    · rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (by
        intro h0
        have := congr_arg Polynomial.leadingCoeff h0
        rw [Polynomial.leadingCoeff_C_mul_X, Polynomial.leadingCoeff_zero] at this
        exact hp_ne this), Polynomial.natDegree_C_mul_X (p : ℚ_[p]) hp_ne]
      exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one
  have hpow_deg : ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, hlin_deg, mul_one]
  have hpow_lc : ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m).leadingCoeff =
      (p : ℚ_[p]) ^ m := by
    rw [Polynomial.leadingCoeff_pow, hlin_lc]
  have hpow_ne : (Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m ≠ 0 := by
    intro h0
    have := congr_arg Polynomial.leadingCoeff h0
    rw [hpow_lc, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero m hp_ne this
  have hsub_deg : ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m - 1).natDegree = m := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hpow_deg
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one, hpow_deg]
      exact hm_pos
  have hsub_lc : ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m - 1).leadingCoeff =
      (p : ℚ_[p]) ^ m := by
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
    · exact hpow_lc
    · rw [Polynomial.degree_neg, Polynomial.degree_one, Polynomial.degree_eq_natDegree hpow_ne,
        hpow_deg]
      exact_mod_cast hm_pos
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hsub_lc,
      inv_mul_cancel₀ (pow_ne_zero m hp_ne)]
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero m hp_ne)), hsub_deg]
  refine (minpoly.unique ℚ_[p] B hQ_mon haeval_B fun R hRmon hR ↦ ?_).symm
  by_contra! hlt
  have hR_deg_lt : R.natDegree < m := by
    rw [Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg,
      Polynomial.degree_eq_natDegree hRmon.ne_zero] at hlt
    exact_mod_cast hlt
  let L : Polynomial ℚ_[p] := Polynomial.C ((p : ℚ_[p])⁻¹) * (Polynomial.X - 1)
  let R' : Polynomial ℚ_[p] := R.comp L
  have hp_inv : (p : ℚ_[p])⁻¹ ≠ 0 := inv_ne_zero hp_ne
  have hL_eq : L = Polynomial.C ((p : ℚ_[p])⁻¹) * Polynomial.X +
      Polynomial.C (-((p : ℚ_[p])⁻¹)) := by
    simp only [L, mul_sub, mul_one, map_neg, sub_eq_add_neg]
  have hL_deg : L.natDegree = 1 := by
    rw [hL_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ hp_inv
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hp_inv]
      exact Nat.zero_lt_one
  have hR'_deg : R'.natDegree = R.natDegree := by
    rw [Polynomial.natDegree_comp, hL_deg, mul_one]
  have hR'_ne : R' ≠ 0 := by
    intro h0
    have hlc := Polynomial.leadingCoeff_comp (p := R) (q := L) (by rw [hL_deg]; omega)
    rw [← show R' = R.comp L from rfl, h0, Polynomial.leadingCoeff_zero,
      hRmon.leadingCoeff, one_mul] at hlc
    have hL_lc : L.leadingCoeff ≠ 0 := by
      intro hl0
      rw [Polynomial.leadingCoeff_eq_zero] at hl0
      have h0d := congr_arg Polynomial.natDegree hl0
      rw [hL_deg, Polynomial.natDegree_zero] at h0d
      omega
    exact pow_ne_zero _ hL_lc hlc.symm
  have hR'_aeval : Polynomial.aeval σ R' = 0 := by
    rw [Polynomial.aeval_comp]
    have hL_aeval : Polynomial.aeval σ L = B := by
      simp only [L, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, map_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
    rw [hL_aeval, hR]
  have hmin_dvd : minpoly ℚ_[p] σ ∣ R' := minpoly.dvd ℚ_[p] σ hR'_aeval
  have hmin_deg : (minpoly ℚ_[p] σ).natDegree = m := by
    rw [hσ_min, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hle := Polynomial.natDegree_le_of_dvd hmin_dvd hR'_ne
  omega

private lemma fakhruddin_rank_le_add_one (p n m : ℕ) [Fact p.Prime] [NeZero m]
    (hm : m = p ^ n)
    (A : Subalgebra ℤ_[p] (Fin m → ℤ_[p])) [IsLocalRing A]
    (hrank : Module.finrank ℤ_[p] A = m)
    (hpres : ∀ x ∈ A, cyclicPermAlgEquiv ℤ_[p] m x ∈ A)
    (htriv : ∀ v : IsLocalRing.CotangentSpace A,
      localCotangentMap (restrictCyclicPerm A hpres : A →+* A) v = v) :
    p ^ n ≤ n + 1 := by
  obtain ⟨r, hr⟩ := exists_pow_smul_mem_subalgebra A hrank
  let V := Fin m → ℚ_[p]
  let σ_K : Module.End ℚ_[p] V := (cyclicPermAlgEquiv ℚ_[p] m).toLinearMap
  let B : Module.End ℚ_[p] V := (p : ℚ_[p])⁻¹ • (σ_K - LinearMap.id)
  let coeLin : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] V :=
    { toFun := fun v i ↦ (v i : ℚ_[p])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦ funext fun i ↦ by
        change ((c * v i : ℤ_[p]) : ℚ_[p]) = ((c : ℤ_[p]) : ℚ_[p]) * (v i : ℚ_[p])
        rw [PadicInt.coe_mul] }
  let Rlat : Submodule ℤ_[p] V := LinearMap.range coeLin
  let M0 : Submodule ℤ_[p] (Module.End ℚ_[p] V) :=
    { carrier := { f | ∀ v ∈ Rlat, (p : ℚ_[p]) ^ r • f v ∈ Rlat }
      add_mem' := fun {f g} hf hg v hv ↦ by
        rw [LinearMap.add_apply, smul_add]
        exact Rlat.add_mem (hf v hv) (hg v hv)
      zero_mem' := fun v _ ↦ by simp
      smul_mem' := fun c f hf v hv ↦ by
        rw [LinearMap.smul_apply]
        have hsmul : (p : ℚ_[p]) ^ r • (c • f v) = c • ((p : ℚ_[p]) ^ r • f v) :=
          smul_comm _ _ _
        rw [hsmul]
        exact Rlat.smul_mem c (hf v hv) }
  have hBk_mem : ∀ k : ℕ, B ^ k ∈ M0 := by
    intro k v hv
    obtain ⟨v0, rfl⟩ := hv
    let a : A := ⟨(p : ℤ_[p]) ^ r • v0, hr v0⟩
    have ha_coe : coeLin a.1 = (p : ℚ_[p]) ^ r • coeLin v0 := by
      ext i
      change ((p : ℤ_[p]) ^ r * v0 i : ℚ_[p]) = (p : ℚ_[p]) ^ r * (v0 i : ℚ_[p])
      simp
    let ΔA : Module.End ℤ_[p] A :=
      (restrictCyclicPerm A hpres).toLinearMap - (LinearMap.id : A →ₗ[ℤ_[p]] A)
    let ΔK : Module.End ℚ_[p] V := σ_K - LinearMap.id
    have hcompat : ∀ j : ℕ, coeLin (ΔA^[j] a).1 = (ΔK ^ j) (coeLin a.1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ← ih]
        ext i
        change ((cyclicPermAlgEquiv ℤ_[p] m (ΔA^[j] a).1 i - (ΔA^[j] a).1 i : ℤ_[p]) : ℚ_[p]) =
          ((coeLin (ΔA^[j] a).1 (i + 1)) - (coeLin (ΔA^[j] a).1 i))
        rw [PadicInt.coe_sub]
        rfl
    have hΔk : coeLin (ΔA^[k] a).1 = (ΔK ^ k) ((p : ℚ_[p]) ^ r • coeLin v0) :=
      (hcompat k).trans (by rw [ha_coe])
    have hdvd_k : ∀ i : Fin m, (p : ℤ_[p]) ^ k ∣ (ΔA^[k] a).1 i :=
      dvd_pow_of_mem_maximalIdeal_pow A k _ (delta_iterate_mem_maximalIdeal_pow A hpres htriv k a)
    choose w hw using hdvd_k
    have hBk_eq : (p : ℚ_[p]) ^ r • (B ^ k) (coeLin v0) = coeLin w := by
      have hBpow : B ^ k = ((p : ℚ_[p])⁻¹ ^ k) • (ΔK ^ k) :=
        smul_pow ((p : ℚ_[p])⁻¹) ΔK k
      rw [hBpow, LinearMap.smul_apply, smul_comm, ← map_smul, ← hΔk]
      ext i
      have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      change ((p : ℚ_[p])⁻¹ ^ k) * ((ΔA^[k] a).1 i : ℚ_[p]) = (w i : ℚ_[p])
      rw [hw i, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, inv_pow,
        inv_mul_cancel_left₀ (pow_ne_zero k hp_ne)]
    rw [hBk_eq]
    exact ⟨w, rfl⟩
  have hS_le : Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] ({B} : Set (Module.End ℚ_[p] V))) ≤
      M0 := by
    intro f hf
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hf
    obtain ⟨q, rfl⟩ := hf
    change Polynomial.aeval B q ∈ M0
    rw [Polynomial.aeval_eq_sum_range]
    exact M0.sum_mem fun k _ ↦ M0.smul_mem (q.coeff k) (hBk_mem k)
  have hRlat_noeth : IsNoetherian ℤ_[p] Rlat := by
    have hsurj : Function.Surjective coeLin.rangeRestrict := LinearMap.surjective_rangeRestrict _
    exact isNoetherian_of_surjective coeLin.rangeRestrict (LinearMap.range_eq_top.mpr hsurj)
  have hM0_noeth : IsNoetherian ℤ_[p] M0 := by
    let e : Fin m → Rlat := fun j ↦ ⟨coeLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    let Φ : M0 →ₗ[ℤ_[p]] (Fin m → Rlat) :=
      { toFun := fun f j ↦ ⟨(p : ℚ_[p]) ^ r • f.1 (e j).1, f.2 (e j).1 (e j).2⟩
        map_add' := fun f g ↦ funext fun j ↦ Subtype.ext (smul_add _ _ _)
        map_smul' := fun c f ↦ funext fun j ↦ Subtype.ext (by
          change (p : ℚ_[p]) ^ r • (c • f.1 (e j).1) = c • ((p : ℚ_[p]) ^ r • f.1 (e j).1)
          exact smul_comm _ _ _) }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      refine Subtype.ext (LinearMap.ext fun v ↦ ?_)
      have hv : v = ∑ j : Fin m, v j • (e j).1 := by
        ext i
        rw [Finset.sum_apply]
        have hterm : ∀ j : Fin m, (v j • (e j).1) i = if j = i then v i else 0 := by
          intro j
          change v j * ((Pi.single j (1 : ℤ_[p]) : Fin m → ℤ_[p]) i : ℚ_[p]) =
            if j = i then v i else 0
          by_cases hji : j = i
          · subst hji; simp
          · simp [Ne.symm hji, hji]
        simp [hterm]
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul]
      have hfj : (p : ℚ_[p]) ^ r • f.1 (e j).1 = 0 := congr_arg Subtype.val (congr_fun hf j)
      have hp_ne : (p : ℚ_[p]) ^ r ≠ 0 :=
        pow_ne_zero r (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [smul_eq_zero] at hfj
      rcases hfj with h0 | h0
      · exact (hp_ne h0).elim
      · rw [h0, smul_zero]
    exact isNoetherian_of_injective Φ hΦ_inj
  have hS_noeth :
      IsNoetherian ℤ_[p] (Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] ({B} : Set _))) :=
    isNoetherian_of_le hS_le
  have hB_int : IsIntegral ℤ_[p] B :=
    isIntegral_of_submodule_noetherian _ hS_noeth B (Algebra.subset_adjoin rfl)
  obtain ⟨f, hf_mon, hf_aeval⟩ := hB_int
  have hmin_dvd : minpoly ℚ_[p] B ∣ f.map (algebraMap ℤ_[p] ℚ_[p]) := by
    refine minpoly.dvd ℚ_[p] B ?_
    rw [Polynomial.aeval_map_algebraMap]
    exact hf_aeval
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[p] hf_mon hmin_dvd
  have hB_min := minpoly_scaled_delta p m
  have hB_int_Q : IsIntegral ℚ_[p] B :=
    ⟨f.map (algebraMap ℤ_[p] ℚ_[p]), hf_mon.map _,
      by rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap]; exact hf_aeval⟩
  have hB_mon : (minpoly ℚ_[p] B).Monic := minpoly.monic hB_int_Q
  rw [hB_mon.leadingCoeff, Polynomial.C_1, mul_one] at hg'
  have hcoeff1 : (minpoly ℚ_[p] B).coeff 1 = ((g'.coeff 1 : ℤ_[p]) : ℚ_[p]) := by
    rw [← hg', Polynomial.coeff_map, PadicInt.algebraMap_apply]
  have hQ_coeff1 : (minpoly ℚ_[p] B).coeff 1 =
      ((p : ℚ_[p]) ^ m)⁻¹ * ((m : ℚ_[p]) * (p : ℚ_[p])) := by
    rw [hB_min, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    simp only [Polynomial.coeff_one, one_ne_zero, ↓reduceIte, sub_zero]
    have hbin : ((Polynomial.C (p : ℚ_[p]) * Polynomial.X + 1) ^ m).coeff 1 =
        (m : ℚ_[p]) * (p : ℚ_[p]) := by
      rw [add_pow]
      change Polynomial.lcoeff ℚ_[p] 1 _ = _
      rw [map_sum]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          Polynomial.lcoeff ℚ_[p] 1 ((Polynomial.C (p : ℚ_[p]) * Polynomial.X) ^ k * 1 ^ (m - k) *
              (m.choose k : Polynomial ℚ_[p])) =
            if k = 1 then (p : ℚ_[p]) * (m : ℚ_[p]) else 0 := by
        intro k _
        rw [Polynomial.lcoeff_apply, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_mul_natCast, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1k hk1 hk1
        · subst h1k; simp
        · omega
        · omega
        · simp
      rw [Finset.sum_congr rfl hterm]
      have h1_lt : 1 < m + 1 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        omega
      simpa [Finset.sum_ite_eq', h1_lt] using mul_comm (p : ℚ_[p]) (m : ℚ_[p])
    rw [hbin]
  have hnorm_le : ‖((p : ℚ_[p]) ^ m)⁻¹ * ((m : ℚ_[p]) * (p : ℚ_[p]))‖ ≤ 1 := by
    rw [← hQ_coeff1, hcoeff1]
    exact PadicInt.norm_le_one _
  have hm_cast : (m : ℚ_[p]) = (p : ℚ_[p]) ^ n := by simp [hm]
  rw [hm_cast, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Padic.norm_p] at hnorm_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow_le_real : (p : ℝ) ^ m ≤ (p : ℝ) ^ (n + 1) := by
    have hnorm_eq : (((p : ℝ)⁻¹) ^ m)⁻¹ * (((p : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹) =
        (p : ℝ) ^ m / (p : ℝ) ^ (n + 1) := by
      rw [inv_pow, inv_inv, ← pow_succ, inv_pow, inv_eq_one_div, mul_one_div]
    rw [hnorm_eq, div_le_one (pow_pos hp_pos (n + 1))] at hnorm_le
    exact hnorm_le
  by_contra! hgt
  have hstrict : (p : ℝ) ^ (n + 1) < (p : ℝ) ^ (p ^ n) :=
    pow_lt_pow_right₀ hp_one_lt hgt
  rw [← hm] at hstrict
  exact hstrict.not_ge hpow_le_real

/-- **Fakhruddin's local algebra rank bound** (Theorem 3.1,  of `arXiv:2310.07404v1`):
for any prime `p` and `n : ℕ`, if `A` is a local `ℤ_[p]`-subalgebra of `Fin (p ^ n) → ℤ_[p]` of
rank `p ^ n` preserved by the cyclic coordinate permutation `σ` acting trivially on the
cotangent space `CotangentSpace A`, then `n = 0` when `p ≠ 2` and `n ≤ 1` when `p = 2`. -/
theorem fakhruddin_local_algebra_rank_bound (p n : ℕ) [Fact p.Prime]
    (A : Subalgebra ℤ_[p] (Fin (p ^ n) → ℤ_[p])) [IsLocalRing A]
    (hrank : Module.finrank ℤ_[p] A = p ^ n)
    (hpres : ∀ x ∈ A, cyclicPermAlgEquiv ℤ_[p] (p ^ n) x ∈ A)
    (htriv : ∀ v : IsLocalRing.CotangentSpace A,
      localCotangentMap (restrictCyclicPerm A hpres : A →+* A) v = v) :
    (p ≠ 2 → n = 0) ∧ (p = 2 → n ≤ 1) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ ↦ rfl, fun _ ↦ Nat.zero_le 1⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hpow_le : p ^ n ≤ n + 1 :=
    fakhruddin_rank_le_add_one p n (p ^ n) rfl A hrank hpres htriv
  constructor
  · intro hp2
    have hp3 : 3 ≤ p := by
      have hp_ge2 := (Fact.out : p.Prime).two_le
      omega
    have h3n : ∀ k : ℕ, 1 ≤ k → k + 1 < 3 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        calc k + 1 + 1 < 3 ^ k + 1 := by omega
          _ ≤ 3 ^ k * 3 := by omega
          _ = 3 ^ (k + 1) := (pow_succ 3 k).symm
    have hle3 : 3 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp3 n
    linarith [h3n n hn_pos]
  · intro hp2
    subst hp2
    by_contra! hn2
    have h2n : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        calc k + 1 + 1 < 2 ^ k + 1 := by omega
          _ ≤ 2 ^ k * 2 := by omega
          _ = 2 ^ (k + 1) := (pow_succ 2 k).symm
    linarith [h2n n hn2]

end MainTheorem

section SharpnessWitness

/-- Sharpness witness subalgebra at `p = 2, n = 1`:
`A₂ := { x : Fin 2 → ℤ_[2] | (4 : ℤ_[2]) ∣ x 0 - x 1 }`. -/
def witnessSubalgebraTwo : Subalgebra ℤ_[2] (Fin 2 → ℤ_[2]) where
  carrier := { x : Fin 2 → ℤ_[2] | (4 : ℤ_[2]) ∣ x 0 - x 1 }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change (4 : ℤ_[2]) ∣ (x 0 + y 0) - (x 1 + y 1)
    rw [show (x 0 + y 0) - (x 1 + y 1) = (x 0 - x 1) + (y 0 - y 1) by ring]
    exact dvd_add hx hy
  mul_mem' {x y} hx hy := by
    change (4 : ℤ_[2]) ∣ x 0 * y 0 - x 1 * y 1
    rw [show x 0 * y 0 - x 1 * y 1 = (x 0 - x 1) * y 0 + x 1 * (y 0 - y 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  algebraMap_mem' r := by simp

@[simp]
theorem mem_witnessSubalgebraTwo (x : Fin 2 → ℤ_[2]) :
    x ∈ witnessSubalgebraTwo ↔ (4 : ℤ_[2]) ∣ x 0 - x 1 := Iff.rfl

/-- `witnessSubalgebraTwo` is a local ring. -/
instance instIsLocalRingWitnessSubalgebraTwo : IsLocalRing witnessSubalgebraTwo := by
  refine isLocalRing_of_forall_dvd_sub witnessSubalgebraTwo fun a ha i j ↦ ?_
  rw [mem_witnessSubalgebraTwo] at ha
  have h24 : ((2 : ℕ) : ℤ_[2]) ∣ (4 : ℤ_[2]) := ⟨2, by norm_num⟩
  have h01 : ((2 : ℕ) : ℤ_[2]) ∣ a 0 - a 1 := h24.trans ha
  fin_cases i <;> fin_cases j
  · simp
  · exact h01
  · rw [← neg_sub]; exact dvd_neg.mpr h01
  · simp

/-- `witnessSubalgebraTwo` has `ℤ_[2]`-rank `2 ^ 1`. -/
theorem finrank_witnessSubalgebraTwo : Module.finrank ℤ_[2] witnessSubalgebraTwo = 2 ^ 1 := by
  let e0 : witnessSubalgebraTwo := 1
  let e1 : witnessSubalgebraTwo := ⟨![0, 4], by simp⟩
  let bvec : Fin 2 → witnessSubalgebraTwo := ![e0, e1]
  have hli : LinearIndependent ℤ_[2] bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 = 0 := by
      have hval := congr_fun (congr_arg Subtype.val hc) (0 : Fin 2)
      simpa [bvec, e0, e1] using hval
    have h1 : c 0 + c 1 * 4 = 0 := by
      have hval := congr_fun (congr_arg Subtype.val hc) (1 : Fin 2)
      simpa [bvec, e0, e1] using hval
    fin_cases i
    · exact h0
    · rw [h0, zero_add] at h1
      have h4ne : (4 : ℤ_[2]) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h1).resolve_right h4ne
  have hsp : Submodule.span ℤ_[2] (Set.range bvec) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (4 : ℤ_[2]) ∣ x.1 0 - x.1 1 := (mem_witnessSubalgebraTwo x.1).mp x.2
    obtain ⟨c, hc⟩ := dvd_neg.mpr hx
    rw [neg_sub] at hc
    have hxeq : x = x.1 0 • e0 + c • e1 := by
      refine Subtype.ext (funext fun i ↦ ?_)
      fin_cases i
      · simp [e0, e1]
      · change x.1 1 = x.1 0 * 1 + c * 4
        linear_combination hc
    rw [hxeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Module.Basis (Fin 2) ℤ_[2] witnessSubalgebraTwo := Module.Basis.mk hli hsp.ge
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, pow_one]

/-- `witnessSubalgebraTwo` is invariant under `cyclicPermAlgEquiv ℤ_[2] 2`. -/
theorem witnessSubalgebraTwo_mem_cyclicPerm :
    ∀ x ∈ witnessSubalgebraTwo, cyclicPermAlgEquiv ℤ_[2] 2 x ∈ witnessSubalgebraTwo := by
  intro x hx
  rw [mem_witnessSubalgebraTwo] at hx ⊢
  change (4 : ℤ_[2]) ∣ x 1 - x 0
  rw [← neg_sub]
  exact dvd_neg.mpr hx

/-- `restrictCyclicPerm` acts trivially on `CotangentSpace witnessSubalgebraTwo`, demonstrating
sharpness of `fakhruddin_local_algebra_rank_bound` at `p = 2`, `n = 1`. -/
theorem cotangentSpace_map_restrictCyclicPerm_witnessSubalgebraTwo :
    ∀ v : IsLocalRing.CotangentSpace witnessSubalgebraTwo,
      localCotangentMap
        (restrictCyclicPerm witnessSubalgebraTwo witnessSubalgebraTwo_mem_cyclicPerm :
          witnessSubalgebraTwo →+* witnessSubalgebraTwo) v = v := by
  rw [cotangentSpace_map_restrictCyclicPerm_eq_iff]
  intro x _
  have hx : (4 : ℤ_[2]) ∣ x.1 0 - x.1 1 := (mem_witnessSubalgebraTwo x.1).mp x.2
  obtain ⟨b, hb⟩ := dvd_neg.mpr hx
  rw [neg_sub] at hb
  let u : witnessSubalgebraTwo := ⟨![2, 2], by simp⟩
  let w : witnessSubalgebraTwo := ⟨![2 * b, -(2 * b)], by
    rw [mem_witnessSubalgebraTwo]
    refine ⟨b, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring⟩
  have hu_mem : u ∈ IsLocalRing.maximalIdeal witnessSubalgebraTwo := by
    rw [mem_maximalIdeal_of_forall_dvd_sub]
    intro i
    fin_cases i <;> exact ⟨1, by simp [u]⟩
  have hw_mem : w ∈ IsLocalRing.maximalIdeal witnessSubalgebraTwo := by
    rw [mem_maximalIdeal_of_forall_dvd_sub]
    intro i
    fin_cases i
    · exact ⟨b, by simp [w]⟩
    · exact ⟨-b, by simp [w]⟩
  have heq : restrictCyclicPerm witnessSubalgebraTwo witnessSubalgebraTwo_mem_cyclicPerm x - x =
      u * w := by
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · change x.1 1 - x.1 0 = 2 * (2 * b)
      rw [hb]; ring
    · change x.1 0 - x.1 1 = 2 * -(2 * b)
      linear_combination -hb
  rw [heq, pow_two]
  exact Ideal.mul_mem_mul hu_mem hw_mem

end SharpnessWitness

end Papers.arxiv_2310_07404

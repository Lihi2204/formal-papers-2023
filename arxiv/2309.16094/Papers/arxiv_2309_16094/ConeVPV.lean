module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/-!
# Lattice Cones, Visible Point Vectors, and Hyperpyramid Decompositions

Formalization in Lean with standard Lean axioms of the lattice-cone foundations for visible point
vectors (VPVs) and hyperpyramid regions from Geoffrey B. Campbell's *"Visible Point Vector
Partition Identities for Hyperpyramid Lattices"* (`arXiv:2309.16094`).

## Main declarations

- **Tuple GCD and VPVs**: `tupleGcd`, `natTupleGcd`, `IsVPV`, `IsNatVPV`, scaling laws, zero
  characterizations, and 2D/3D/4D/5D iterated `Nat.gcd` formulas (`tupleGcd_fin2`..`fin5`,
  `natTupleGcd_fin2`..`fin5`).
- **Primitive ray factorization**: `IsPosScaleInvariant`, `IsNatPosScaleInvariant`,
  `coneFactorEquiv`, `natConeFactorEquiv`, `IsPosRayCone`, `realLatticeConeFactorEquiv`,
  `realLatticeCone_eq_pos_smul_vpvs`, `basisConeFactorEquiv`, and
  `basisLatticeCone_eq_pos_smul_vpvs`.
- **Hyperpyramid lattice cones**: `PosStrictPyramid`, `PosNonnegStrictPyramid`, `PosLePyramid`,
  `RightPyramidAll`, `RightPyramidNonzero`, their real cone realizations (`posStrictRealCone`,
  `posNonnegStrictRealCone`, `posLeRealCone`, `rightAllRealCone`, `rightNonzeroRealSet`),
  center-axis separation lemmas, scale-invariance, unique `(v, h)` factorization equivalences,
  low-dimensional `2D`–`5D` coordinate equivalences, fixed-layer finite fibers and exact
  cardinalities (`k ^ n`, `(k - 1) ^ n`, `(2 * k + 1) ^ n`, `(2 * k) ^ n`), and 2D Euler totient
  VPV layer counts.

## Source correspondence

- `main.tex`:
  - Section 5, Lemma 5.2: `coneFactorEquiv`, `natConeFactorEquiv`,
    `realLatticeConeFactorEquiv`, `basisConeFactorEquiv`.
  - Sections 3–4 (`\eqref{21.01}`, `\eqref{21.10}`): `PosLePyramid`, `posLePyramidFactorEquiv`,
    `posLeLayer`, `card_posLeLayer`, `card_posLeLayer_one_vpv`.
  - Section 5 (`\eqref{21.13}`, `\eqref{21.14}`, `\eqref{21.17i}`–`\eqref{21.20}`):
    `PosStrictPyramid`, `PosNonnegStrictPyramid`, `posStrictPyramidFactorEquiv`,
    `posNonnegStrictPyramidFactorEquiv`, `posStrictLayer`, `posNonnegStrictLayer`.
  - Sections 6–8 (`\eqref{21.01r}`–`\eqref{21.12r1}`): `RightPyramidAll`,
    `RightPyramidNonzero`, `centerAxisVec`, `rightAllLayer`, `rightNonzeroLayer`,
    `card_rightAllLayer_one_vpv_one`, `card_rightAllLayer_one_vpv_of_two_le`,
    `card_rightNonzeroLayer_one_vpv`.

## Formalization Notes

None in this module (the distinction between `RightPyramidAll` and `RightPyramidNonzero`, relevant
to the generating-series identities in Sections 6–8, is modeled explicitly by separate cone
definitions).
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset

/-! ### 1. Tuple GCD and Visible Point Vectors -/

/-- Greatest common divisor of the coordinates of an integer vector `v : Fin n → ℤ`. -/
def tupleGcd {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  Finset.univ.gcd fun i ↦ (v i).natAbs

theorem tupleGcd_def {n : ℕ} (v : Fin n → ℤ) :
    tupleGcd v = Finset.univ.gcd fun i ↦ (v i).natAbs := rfl

/-- Greatest common divisor of the coordinates of a natural-number vector `v : Fin n → ℕ`. -/
def natTupleGcd {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  Finset.univ.gcd v

theorem natTupleGcd_def {n : ℕ} (v : Fin n → ℕ) :
    natTupleGcd v = Finset.univ.gcd v := rfl

theorem natTupleGcd_eq_tupleGcd {n : ℕ} (v : Fin n → ℕ) :
    natTupleGcd v = tupleGcd (fun i ↦ (v i : ℤ)) := by
  simp [natTupleGcd_def, tupleGcd_def]

theorem tupleGcd_natCast {n : ℕ} (v : Fin n → ℕ) :
    tupleGcd (fun i ↦ (v i : ℤ)) = natTupleGcd v :=
  (natTupleGcd_eq_tupleGcd v).symm

@[simp] theorem tupleGcd_zero {n : ℕ} : tupleGcd (0 : Fin n → ℤ) = 0 := by
  rw [tupleGcd_def, Finset.gcd_eq_zero_iff]; intro i _; rfl

@[simp] theorem natTupleGcd_zero {n : ℕ} : natTupleGcd (0 : Fin n → ℕ) = 0 := by
  rw [natTupleGcd_def, Finset.gcd_eq_zero_iff]; intro i _; rfl

@[simp] theorem tupleGcd_neg {n : ℕ} (v : Fin n → ℤ) : tupleGcd (-v) = tupleGcd v := by
  simp [tupleGcd_def]

theorem tupleGcd_dvd_natAbs {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    tupleGcd v ∣ (v i).natAbs :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem tupleGcd_natCast_dvd {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    (tupleGcd v : ℤ) ∣ v i :=
  Int.natCast_dvd.mpr (tupleGcd_dvd_natAbs v i)

theorem dvd_tupleGcd_iff {n : ℕ} {d : ℕ} {v : Fin n → ℤ} :
    d ∣ tupleGcd v ↔ ∀ i : Fin n, d ∣ (v i).natAbs := by
  simp [tupleGcd_def, Finset.dvd_gcd_iff]

theorem natTupleGcd_dvd {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    natTupleGcd v ∣ v i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem dvd_natTupleGcd_iff {n : ℕ} {d : ℕ} {v : Fin n → ℕ} :
    d ∣ natTupleGcd v ↔ ∀ i : Fin n, d ∣ v i := by
  simp [natTupleGcd_def, Finset.dvd_gcd_iff]

@[simp] theorem tupleGcd_eq_zero_iff {n : ℕ} {v : Fin n → ℤ} : tupleGcd v = 0 ↔ v = 0 := by
  simp [tupleGcd_def, Finset.gcd_eq_zero_iff, funext_iff]

@[simp] theorem natTupleGcd_eq_zero_iff {n : ℕ} {v : Fin n → ℕ} : natTupleGcd v = 0 ↔ v = 0 := by
  simp [natTupleGcd_def, Finset.gcd_eq_zero_iff, funext_iff]

@[simp] theorem tupleGcd_pos_iff {n : ℕ} {v : Fin n → ℤ} : 0 < tupleGcd v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, tupleGcd_eq_zero_iff]

@[simp] theorem natTupleGcd_pos_iff {n : ℕ} {v : Fin n → ℕ} : 0 < natTupleGcd v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, natTupleGcd_eq_zero_iff]

theorem tupleGcd_const_mul {n : ℕ} (c : ℤ) (v : Fin n → ℤ) :
    tupleGcd (fun i ↦ c * v i) = c.natAbs * tupleGcd v := by
  simp only [tupleGcd_def, Int.natAbs_mul]
  simpa using (Finset.gcd_mul_left (s := Finset.univ) (f := fun i ↦ (v i).natAbs) (a := c.natAbs))

theorem tupleGcd_smul {n : ℕ} (c : ℤ) (v : Fin n → ℤ) :
    tupleGcd (c • v) = c.natAbs * tupleGcd v := by
  have h : c • v = fun i ↦ c * v i := funext fun i ↦ zsmul_eq_mul ..
  rw [h, tupleGcd_const_mul]

theorem tupleGcd_nsmul {n : ℕ} (h : ℕ) (v : Fin n → ℤ) :
    tupleGcd (h • v) = h * tupleGcd v := by
  have hsmul : h • v = fun i ↦ (h : ℤ) * v i := funext fun i ↦ by simp
  rw [hsmul, tupleGcd_const_mul, Int.natAbs_natCast]

theorem natTupleGcd_const_mul {n : ℕ} (h : ℕ) (v : Fin n → ℕ) :
    natTupleGcd (fun i ↦ h * v i) = h * natTupleGcd v := by
  simpa [natTupleGcd_def] using (Finset.gcd_mul_left (s := Finset.univ) (f := v) (a := h))

theorem natTupleGcd_smul {n : ℕ} (h : ℕ) (v : Fin n → ℕ) :
    natTupleGcd (h • v) = h * natTupleGcd v := by
  have hsmul : h • v = fun i ↦ h * v i := funext fun i ↦ nsmul_eq_mul ..
  rw [hsmul, natTupleGcd_const_mul]

@[simp] theorem tupleGcd_fin0 (v : Fin 0 → ℤ) : tupleGcd v = 0 := by simp [tupleGcd_def]
@[simp] theorem natTupleGcd_fin0 (v : Fin 0 → ℕ) : natTupleGcd v = 0 := by simp [natTupleGcd_def]

private theorem fin_univ_eq_insert_zero (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
  ext i; cases i using Fin.cases <;> simp

private theorem fin_univ_eq_insert_last (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
  ext i; cases i using Fin.lastCases <;> simp

theorem tupleGcd_succ {n : ℕ} (v : Fin (n + 1) → ℤ) :
    tupleGcd v = Nat.gcd (v 0).natAbs (tupleGcd (Fin.tail v)) := by
  rw [tupleGcd_def, fin_univ_eq_insert_zero n, Finset.gcd_insert, Finset.gcd_image]; rfl

theorem natTupleGcd_succ {n : ℕ} (v : Fin (n + 1) → ℕ) :
    natTupleGcd v = Nat.gcd (v 0) (natTupleGcd (Fin.tail v)) := by
  rw [natTupleGcd_def, fin_univ_eq_insert_zero n, Finset.gcd_insert, Finset.gcd_image]; rfl

theorem tupleGcd_snoc {n : ℕ} (v : Fin (n + 1) → ℤ) :
    tupleGcd v = Nat.gcd (tupleGcd (Fin.init v)) (v (Fin.last n)).natAbs := by
  rw [tupleGcd_def, fin_univ_eq_insert_last n, Finset.gcd_insert, Finset.gcd_image, Nat.gcd_comm]
  rfl

theorem natTupleGcd_snoc {n : ℕ} (v : Fin (n + 1) → ℕ) :
    natTupleGcd v = Nat.gcd (natTupleGcd (Fin.init v)) (v (Fin.last n)) := by
  rw [natTupleGcd_def, fin_univ_eq_insert_last n, Finset.gcd_insert, Finset.gcd_image, Nat.gcd_comm]
  rfl

@[simp] theorem tupleGcd_fin1 (v : Fin 1 → ℤ) : tupleGcd v = (v 0).natAbs := by
  rw [tupleGcd_succ, tupleGcd_fin0, Nat.gcd_zero_right]
@[simp] theorem natTupleGcd_fin1 (v : Fin 1 → ℕ) : natTupleGcd v = v 0 := by
  rw [natTupleGcd_succ, natTupleGcd_fin0, Nat.gcd_zero_right]
@[simp] theorem tupleGcd_fin2 (v : Fin 2 → ℤ) :
    tupleGcd v = Nat.gcd (v 0).natAbs (v 1).natAbs := by rw [tupleGcd_succ, tupleGcd_fin1]; rfl
@[simp] theorem natTupleGcd_fin2 (v : Fin 2 → ℕ) :
    natTupleGcd v = Nat.gcd (v 0) (v 1) := by rw [natTupleGcd_succ, natTupleGcd_fin1]; rfl
@[simp] theorem tupleGcd_fin3 (v : Fin 3 → ℤ) :
    tupleGcd v = Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) := by
  rw [tupleGcd_succ, tupleGcd_fin2]; rfl
@[simp] theorem natTupleGcd_fin3 (v : Fin 3 → ℕ) :
    natTupleGcd v = Nat.gcd (v 0) (Nat.gcd (v 1) (v 2)) := by
  rw [natTupleGcd_succ, natTupleGcd_fin2]; rfl
@[simp] theorem tupleGcd_fin4 (v : Fin 4 → ℤ) :
    tupleGcd v =
      Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (Nat.gcd (v 2).natAbs (v 3).natAbs)) := by
  rw [tupleGcd_succ, tupleGcd_fin3]; rfl
@[simp] theorem natTupleGcd_fin4 (v : Fin 4 → ℕ) :
    natTupleGcd v = Nat.gcd (v 0) (Nat.gcd (v 1) (Nat.gcd (v 2) (v 3))) := by
  rw [natTupleGcd_succ, natTupleGcd_fin3]; rfl
@[simp] theorem tupleGcd_fin5 (v : Fin 5 → ℤ) :
    tupleGcd v = Nat.gcd (v 0).natAbs
      (Nat.gcd (v 1).natAbs (Nat.gcd (v 2).natAbs (Nat.gcd (v 3).natAbs (v 4).natAbs))) := by
  rw [tupleGcd_succ, tupleGcd_fin4]; rfl
@[simp] theorem natTupleGcd_fin5 (v : Fin 5 → ℕ) :
    natTupleGcd v = Nat.gcd (v 0) (Nat.gcd (v 1) (Nat.gcd (v 2) (Nat.gcd (v 3) (v 4)))) := by
  rw [natTupleGcd_succ, natTupleGcd_fin4]; rfl

theorem tupleGcd_vec2 (a b : ℤ) : tupleGcd ![a, b] = Int.gcd a b := by simp [Int.gcd_eq_natAbs]
theorem natTupleGcd_vec2 (a b : ℕ) : natTupleGcd ![a, b] = Nat.gcd a b := by simp
theorem tupleGcd_vec3 (a b c : ℤ) :
    tupleGcd ![a, b, c] = Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) := by simp
theorem natTupleGcd_vec3 (a b c : ℕ) :
    natTupleGcd ![a, b, c] = Nat.gcd a (Nat.gcd b c) := by simp
theorem tupleGcd_vec4 (a b c d : ℤ) :
    tupleGcd ![a, b, c, d] =
      Nat.gcd a.natAbs (Nat.gcd b.natAbs (Nat.gcd c.natAbs d.natAbs)) := by simp
theorem natTupleGcd_vec4 (a b c d : ℕ) :
    natTupleGcd ![a, b, c, d] = Nat.gcd a (Nat.gcd b (Nat.gcd c d)) := by simp
theorem tupleGcd_vec5 (a b c d e : ℤ) :
    tupleGcd ![a, b, c, d, e] = Nat.gcd a.natAbs
      (Nat.gcd b.natAbs (Nat.gcd c.natAbs (Nat.gcd d.natAbs e.natAbs))) := by simp
theorem natTupleGcd_vec5 (a b c d e : ℕ) :
    natTupleGcd ![a, b, c, d, e] =
      Nat.gcd a (Nat.gcd b (Nat.gcd c (Nat.gcd d e))) := by simp

/-- An integer lattice vector `v : Fin n → ℤ` is a visible point vector (VPV) when the greatest
common divisor of its coordinates is `1`. -/
def IsVPV {n : ℕ} (v : Fin n → ℤ) : Prop := tupleGcd v = 1
theorem isVPV_def {n : ℕ} (v : Fin n → ℤ) : IsVPV v ↔ tupleGcd v = 1 := Iff.rfl

/-- A nonnegative lattice vector `v : Fin n → ℕ` is a visible point vector (VPV) when the
greatest common divisor of its coordinates is `1`. -/
def IsNatVPV {n : ℕ} (v : Fin n → ℕ) : Prop := natTupleGcd v = 1
theorem isNatVPV_def {n : ℕ} (v : Fin n → ℕ) : IsNatVPV v ↔ natTupleGcd v = 1 := Iff.rfl

instance instDecidablePredIsVPV {n : ℕ} : DecidablePred (IsVPV (n := n)) :=
  fun v ↦ inferInstanceAs (Decidable (tupleGcd v = 1))
instance instDecidablePredIsNatVPV {n : ℕ} : DecidablePred (IsNatVPV (n := n)) :=
  fun v ↦ inferInstanceAs (Decidable (natTupleGcd v = 1))

theorem isNatVPV_iff_isVPV {n : ℕ} (v : Fin n → ℕ) :
    IsNatVPV v ↔ IsVPV (fun i ↦ (v i : ℤ)) := by
  simp [IsNatVPV, IsVPV, natTupleGcd_eq_tupleGcd]

theorem IsVPV.ne_zero {n : ℕ} {v : Fin n → ℤ} (hv : IsVPV v) : v ≠ 0 := by
  intro h0; rw [isVPV_def, h0, tupleGcd_zero] at hv; exact Nat.zero_ne_one hv
theorem IsNatVPV.ne_zero {n : ℕ} {v : Fin n → ℕ} (hv : IsNatVPV v) : v ≠ 0 := by
  intro h0; rw [isNatVPV_def, h0, natTupleGcd_zero] at hv; exact Nat.zero_ne_one hv

theorem isVPV_iff_forall_dvd {n : ℕ} (v : Fin n → ℤ) :
    IsVPV v ↔ ∀ d : ℕ, (∀ i : Fin n, (d : ℤ) ∣ v i) → d ∣ 1 := by
  simp_rw [Int.natCast_dvd, ← dvd_tupleGcd_iff]
  exact ⟨fun hv d hd ↦ hv ▸ hd, fun h ↦ Nat.eq_one_of_dvd_one (h _ dvd_rfl)⟩
theorem isNatVPV_iff_forall_dvd {n : ℕ} (v : Fin n → ℕ) :
    IsNatVPV v ↔ ∀ d : ℕ, (∀ i : Fin n, d ∣ v i) → d ∣ 1 := by
  simp_rw [← dvd_natTupleGcd_iff]
  exact ⟨fun hv d hd ↦ hv ▸ hd, fun h ↦ Nat.eq_one_of_dvd_one (h _ dvd_rfl)⟩

theorem isVPV_smul_iff {n : ℕ} (h : ℕ) (v : Fin n → ℤ) :
    IsVPV (fun i ↦ (h : ℤ) * v i) ↔ h = 1 ∧ IsVPV v := by
  rw [isVPV_def, tupleGcd_const_mul, Int.natAbs_natCast, mul_eq_one, isVPV_def]
theorem isNatVPV_smul_iff {n : ℕ} (h : ℕ) (v : Fin n → ℕ) :
    IsNatVPV (fun i ↦ h * v i) ↔ h = 1 ∧ IsNatVPV v := by
  rw [isNatVPV_def, natTupleGcd_const_mul, mul_eq_one, isNatVPV_def]

theorem isVPV_fin2_iff (v : Fin 2 → ℤ) :
    IsVPV v ↔ Nat.Coprime (v 0).natAbs (v 1).natAbs := by simp [IsVPV, Nat.Coprime]
theorem isNatVPV_fin2_iff (v : Fin 2 → ℕ) :
    IsNatVPV v ↔ Nat.Coprime (v 0) (v 1) := by simp [IsNatVPV, Nat.Coprime]
theorem isVPV_fin3_iff (v : Fin 3 → ℤ) :
    IsVPV v ↔ Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) = 1 := by simp [IsVPV]
theorem isNatVPV_fin3_iff (v : Fin 3 → ℕ) :
    IsNatVPV v ↔ Nat.gcd (v 0) (Nat.gcd (v 1) (v 2)) = 1 := by simp [IsNatVPV]
theorem isVPV_fin4_iff (v : Fin 4 → ℤ) :
    IsVPV v ↔
      Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (Nat.gcd (v 2).natAbs (v 3).natAbs)) = 1 := by
  simp [IsVPV]
theorem isNatVPV_fin4_iff (v : Fin 4 → ℕ) :
    IsNatVPV v ↔ Nat.gcd (v 0) (Nat.gcd (v 1) (Nat.gcd (v 2) (v 3))) = 1 := by simp [IsNatVPV]
theorem isVPV_fin5_iff (v : Fin 5 → ℤ) :
    IsVPV v ↔ Nat.gcd (v 0).natAbs
      (Nat.gcd (v 1).natAbs (Nat.gcd (v 2).natAbs (Nat.gcd (v 3).natAbs (v 4).natAbs))) = 1 := by
  simp [IsVPV]
theorem isNatVPV_fin5_iff (v : Fin 5 → ℕ) :
    IsNatVPV v ↔ Nat.gcd (v 0) (Nat.gcd (v 1) (Nat.gcd (v 2) (Nat.gcd (v 3) (v 4)))) = 1 := by
  simp [IsNatVPV]

/-! ### 2. Primitive Ray Factorization for Scale-Invariant Cones -/

/-- Positive `ℕ≥1`-scale invariance for a lattice subset `C ⊆ (Fin n → ℤ)`. -/
def IsPosScaleInvariant {n : ℕ} (C : Set (Fin n → ℤ)) : Prop :=
  ∀ (h : ℕ), 1 ≤ h → ∀ v : Fin n → ℤ, v ∈ C ↔ (fun i ↦ (h : ℤ) * v i) ∈ C

theorem isPosScaleInvariant_def {n : ℕ} (C : Set (Fin n → ℤ)) :
    IsPosScaleInvariant C ↔
      ∀ (h : ℕ), 1 ≤ h → ∀ v : Fin n → ℤ, v ∈ C ↔ (fun i ↦ (h : ℤ) * v i) ∈ C := Iff.rfl

/-- Positive `ℕ≥1`-scale invariance for a nonnegative lattice subset `C ⊆ (Fin n → ℕ)`. -/
def IsNatPosScaleInvariant {n : ℕ} (C : Set (Fin n → ℕ)) : Prop :=
  ∀ (h : ℕ), 1 ≤ h → ∀ v : Fin n → ℕ, v ∈ C ↔ (fun i ↦ h * v i) ∈ C

theorem isNatPosScaleInvariant_def {n : ℕ} (C : Set (Fin n → ℕ)) :
    IsNatPosScaleInvariant C ↔
      ∀ (h : ℕ), 1 ≤ h → ∀ v : Fin n → ℕ, v ∈ C ↔ (fun i ↦ h * v i) ∈ C := Iff.rfl

theorem div_tupleGcd_mul {n : ℕ} (x : Fin n → ℤ) :
    (fun i ↦ (tupleGcd x : ℤ) * (x i / (tupleGcd x : ℤ))) = x :=
  funext fun i ↦ Int.mul_ediv_cancel' (tupleGcd_natCast_dvd x i)

theorem isVPV_div_tupleGcd {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    IsVPV (fun i ↦ x i / (tupleGcd x : ℤ)) := by
  have hpos : 0 < tupleGcd x := tupleGcd_pos_iff.mpr hx
  have hmul : tupleGcd x * tupleGcd (fun i ↦ x i / (tupleGcd x : ℤ)) = tupleGcd x * 1 :=
    calc tupleGcd x * tupleGcd (fun i ↦ x i / (tupleGcd x : ℤ))
      _ = (tupleGcd x : ℤ).natAbs * tupleGcd (fun i ↦ x i / (tupleGcd x : ℤ)) := by
          rw [Int.natAbs_natCast]
      _ = tupleGcd (fun i ↦ (tupleGcd x : ℤ) * (x i / (tupleGcd x : ℤ))) :=
          (tupleGcd_const_mul _ _).symm
      _ = tupleGcd x * 1 := by rw [div_tupleGcd_mul, mul_one]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

theorem div_natTupleGcd_mul {n : ℕ} (x : Fin n → ℕ) :
    (fun i ↦ natTupleGcd x * (x i / natTupleGcd x)) = x :=
  funext fun i ↦ Nat.mul_div_cancel' (natTupleGcd_dvd x i)

theorem isNatVPV_div_natTupleGcd {n : ℕ} {x : Fin n → ℕ} (hx : x ≠ 0) :
    IsNatVPV (fun i ↦ x i / natTupleGcd x) := by
  have hpos : 0 < natTupleGcd x := natTupleGcd_pos_iff.mpr hx
  have hmul : natTupleGcd x * natTupleGcd (fun i ↦ x i / natTupleGcd x) = natTupleGcd x * 1 := by
    rw [← natTupleGcd_const_mul, div_natTupleGcd_mul, mul_one]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Unique primitive ray factorization for any positively scale-invariant integer cone `C`:
nonzero vectors in `C` correspond bijectively to pairs `(v, h)` of a VPV `v ∈ C` and `h ≥ 1`. -/
def coneFactorEquiv {n : ℕ} {C : Set (Fin n → ℤ)} (hC : IsPosScaleInvariant C) :
    {x : Fin n → ℤ // x ∈ C ∧ x ≠ 0} ≃
      {v : Fin n → ℤ // v ∈ C ∧ IsVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x :=
    let h := tupleGcd x.1
    let hh : 1 ≤ h := Nat.succ_le_of_lt (tupleGcd_pos_iff.mpr x.2.2)
    let v : Fin n → ℤ := fun i ↦ x.1 i / (h : ℤ)
    have hvC : v ∈ C := (hC h hh v).mpr (by simpa [v, h, div_tupleGcd_mul] using x.2.1)
    (⟨v, hvC, isVPV_div_tupleGcd x.2.2⟩, ⟨h, hh⟩)
  invFun p :=
    let v := p.1.1
    let h := p.2.1
    have hxC : (fun i ↦ (h : ℤ) * v i) ∈ C := (hC h p.2.2 v).mp p.1.2.1
    have hgcd : tupleGcd (fun i ↦ (h : ℤ) * v i) = h := by
      rw [tupleGcd_const_mul, Int.natAbs_natCast, p.1.2.2, mul_one]
    have hx0 : (fun i ↦ (h : ℤ) * v i) ≠ 0 := by rw [← tupleGcd_pos_iff, hgcd]; exact p.2.2
    ⟨fun i ↦ (h : ℤ) * v i, hxC, hx0⟩
  left_inv x := by ext i; exact Int.mul_ediv_cancel' (tupleGcd_natCast_dvd x.1 i)
  right_inv p := by
    obtain ⟨⟨v, hvC, hvV⟩, ⟨h, hh⟩⟩ := p
    have hgcd : tupleGcd (fun i ↦ (h : ℤ) * v i) = h := by
      rw [tupleGcd_const_mul, Int.natAbs_natCast, hvV, mul_one]
    have hnz : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hh)
    ext i
    · dsimp only; rw [hgcd]; exact Int.mul_ediv_cancel_left (v i) hnz
    · exact hgcd

@[simp] theorem coneFactorEquiv_apply_fst_coe {n : ℕ} {C : Set (Fin n → ℤ)}
    (hC : IsPosScaleInvariant C) (x : {x : Fin n → ℤ // x ∈ C ∧ x ≠ 0}) :
    ((coneFactorEquiv hC x).1 : Fin n → ℤ) = fun i ↦ x.1 i / (tupleGcd x.1 : ℤ) := rfl
@[simp] theorem coneFactorEquiv_apply_snd_coe {n : ℕ} {C : Set (Fin n → ℤ)}
    (hC : IsPosScaleInvariant C) (x : {x : Fin n → ℤ // x ∈ C ∧ x ≠ 0}) :
    ((coneFactorEquiv hC x).2 : ℕ) = tupleGcd x.1 := rfl
@[simp] theorem coneFactorEquiv_symm_apply_coe {n : ℕ} {C : Set (Fin n → ℤ)}
    (hC : IsPosScaleInvariant C)
    (p : {v : Fin n → ℤ // v ∈ C ∧ IsVPV v} × {h : ℕ // 1 ≤ h}) :
    (((coneFactorEquiv hC).symm p : {x : Fin n → ℤ // x ∈ C ∧ x ≠ 0}) : Fin n → ℤ) =
      fun i ↦ (p.2.1 : ℤ) * p.1.1 i := rfl

theorem mem_cone_ne_zero_iff_exists_vpv {n : ℕ} {C : Set (Fin n → ℤ)}
    (hC : IsPosScaleInvariant C) (x : Fin n → ℤ) :
    (x ∈ C ∧ x ≠ 0) ↔ ∃ v ∈ C, IsVPV v ∧ ∃ h : ℕ, 1 ≤ h ∧ x = fun i ↦ (h : ℤ) * v i := by
  constructor
  · rintro ⟨hxC, hx0⟩
    let p := coneFactorEquiv hC ⟨x, hxC, hx0⟩
    refine ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2, ?_⟩
    exact ((coneFactorEquiv hC).left_inv ⟨x, hxC, hx0⟩).symm |> congrArg Subtype.val
  · rintro ⟨v, hvC, hvV, h, hh, rfl⟩
    exact ((coneFactorEquiv hC).symm (⟨v, hvC, hvV⟩, ⟨h, hh⟩)).2

/-- Unique primitive ray factorization for any positively scale-invariant nonnegative cone `C`:
nonzero vectors in `C` correspond bijectively to pairs `(v, h)` of a VPV `v ∈ C` and `h ≥ 1`. -/
def natConeFactorEquiv {n : ℕ} {C : Set (Fin n → ℕ)} (hC : IsNatPosScaleInvariant C) :
    {x : Fin n → ℕ // x ∈ C ∧ x ≠ 0} ≃
      {v : Fin n → ℕ // v ∈ C ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x :=
    let h := natTupleGcd x.1
    let hh : 1 ≤ h := Nat.succ_le_of_lt (natTupleGcd_pos_iff.mpr x.2.2)
    let v : Fin n → ℕ := fun i ↦ x.1 i / h
    have hvC : v ∈ C := (hC h hh v).mpr (by simpa [v, h, div_natTupleGcd_mul] using x.2.1)
    (⟨v, hvC, isNatVPV_div_natTupleGcd x.2.2⟩, ⟨h, hh⟩)
  invFun p :=
    let v := p.1.1
    let h := p.2.1
    have hxC : (fun i ↦ h * v i) ∈ C := (hC h p.2.2 v).mp p.1.2.1
    have hgcd : natTupleGcd (fun i ↦ h * v i) = h := by
      rw [natTupleGcd_const_mul, p.1.2.2, mul_one]
    have hx0 : (fun i ↦ h * v i) ≠ 0 := by rw [← natTupleGcd_pos_iff, hgcd]; exact p.2.2
    ⟨fun i ↦ h * v i, hxC, hx0⟩
  left_inv x := by ext i; exact Nat.mul_div_cancel' (natTupleGcd_dvd x.1 i)
  right_inv p := by
    obtain ⟨⟨v, hvC, hvV⟩, ⟨h, hh⟩⟩ := p
    have hgcd : natTupleGcd (fun i ↦ h * v i) = h := by
      rw [natTupleGcd_const_mul, hvV, mul_one]
    ext i
    · dsimp only; rw [hgcd]; exact Nat.mul_div_cancel_left (v i) hh
    · exact hgcd

@[simp] theorem natConeFactorEquiv_apply_fst_coe {n : ℕ} {C : Set (Fin n → ℕ)}
    (hC : IsNatPosScaleInvariant C) (x : {x : Fin n → ℕ // x ∈ C ∧ x ≠ 0}) :
    ((natConeFactorEquiv hC x).1 : Fin n → ℕ) = fun i ↦ x.1 i / natTupleGcd x.1 := rfl
@[simp] theorem natConeFactorEquiv_apply_snd_coe {n : ℕ} {C : Set (Fin n → ℕ)}
    (hC : IsNatPosScaleInvariant C) (x : {x : Fin n → ℕ // x ∈ C ∧ x ≠ 0}) :
    ((natConeFactorEquiv hC x).2 : ℕ) = natTupleGcd x.1 := rfl
@[simp] theorem natConeFactorEquiv_symm_apply_coe {n : ℕ} {C : Set (Fin n → ℕ)}
    (hC : IsNatPosScaleInvariant C)
    (p : {v : Fin n → ℕ // v ∈ C ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h}) :
    (((natConeFactorEquiv hC).symm p : {x : Fin n → ℕ // x ∈ C ∧ x ≠ 0}) : Fin n → ℕ) =
      fun i ↦ p.2.1 * p.1.1 i := rfl

theorem mem_natCone_ne_zero_iff_exists_vpv {n : ℕ} {C : Set (Fin n → ℕ)}
    (hC : IsNatPosScaleInvariant C) (x : Fin n → ℕ) :
    (x ∈ C ∧ x ≠ 0) ↔ ∃ v ∈ C, IsNatVPV v ∧ ∃ h : ℕ, 1 ≤ h ∧ x = fun i ↦ h * v i := by
  constructor
  · rintro ⟨hxC, hx0⟩
    let p := natConeFactorEquiv hC ⟨x, hxC, hx0⟩
    refine ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2, ?_⟩
    exact ((natConeFactorEquiv hC).left_inv ⟨x, hxC, hx0⟩).symm |> congrArg Subtype.val
  · rintro ⟨v, hvC, hvV, h, hh, rfl⟩
    exact ((natConeFactorEquiv hC).symm (⟨v, hvC, hvV⟩, ⟨h, hh⟩)).2

/-! ### 3. Real Cones and Euclidean Lattice Rays -/

/-- A subset `K` of a real scalar-multiplication space is a positive ray cone when it is closed
under scaling by positive real scalars. -/
def IsPosRayCone {E : Type*} [SMul ℝ E] (K : Set E) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x ∈ K, r • x ∈ K
theorem isPosRayCone_def {E : Type*} [SMul ℝ E] (K : Set E) :
    IsPosRayCone K ↔ ∀ (r : ℝ), 0 < r → ∀ x ∈ K, r • x ∈ K := Iff.rfl

theorem IsPosRayCone.mem_iff_smul_mem {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} (hK : IsPosRayCone K) {r : ℝ} (hr : 0 < r) (x : E) :
    x ∈ K ↔ r • x ∈ K := by
  refine ⟨fun hx ↦ hK r hr x hx, fun hrx ↦ ?_⟩
  have hback := hK r⁻¹ (inv_pos.mpr hr) (r • x) hrx
  rwa [inv_smul_smul₀ hr.ne'] at hback

theorem convexCone_isPosRayCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : ConvexCone ℝ E) : IsPosRayCone (K : Set E) :=
  fun _ hr _ hx ↦ K.smul_mem hr hx

/-- Canonical embedding of `ℤ^n` into `ℝ^n`. -/
def intToReal {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (v i : ℝ)
/-- Canonical embedding of `ℕ^n` into `ℝ^n`. -/
def natToReal {n : ℕ} (v : Fin n → ℕ) : Fin n → ℝ := fun i ↦ (v i : ℝ)
@[simp] theorem intToReal_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    intToReal v i = (v i : ℝ) := rfl
@[simp] theorem natToReal_apply {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    natToReal v i = (v i : ℝ) := rfl
theorem intToReal_injective {n : ℕ} : Function.Injective (intToReal (n := n)) :=
  fun _ _ hvw ↦ funext fun i ↦ Int.cast_injective (congrFun hvw i)
theorem natToReal_injective {n : ℕ} : Function.Injective (natToReal (n := n)) :=
  fun _ _ hvw ↦ funext fun i ↦ Nat.cast_injective (congrFun hvw i)
@[simp] theorem intToReal_eq_zero_iff {n : ℕ} {v : Fin n → ℤ} :
    intToReal v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ intToReal_injective ?_, fun h ↦ by subst h; ext i; simp⟩
  ext i; simpa [intToReal] using congrFun hv i
@[simp] theorem intToReal_smul_nat {n : ℕ} (h : ℕ) (v : Fin n → ℤ) :
    intToReal (fun i ↦ (h : ℤ) * v i) = (h : ℝ) • intToReal v := by ext i; simp [intToReal]
@[simp] theorem natToReal_smul_nat {n : ℕ} (h : ℕ) (v : Fin n → ℕ) :
    natToReal (fun i ↦ h * v i) = (h : ℝ) • natToReal v := by ext i; simp [natToReal]

/-- Integer lattice subset induced by a real cone `K : Set (Fin n → ℝ)`. -/
def intConeOfReal {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℤ) := {v | intToReal v ∈ K}
/-- Nonnegative lattice subset induced by a real cone `K : Set (Fin n → ℝ)`. -/
def natConeOfReal {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℕ) := {v | natToReal v ∈ K}
@[simp, grind =] theorem mem_intConeOfReal {n : ℕ} {K : Set (Fin n → ℝ)} {v : Fin n → ℤ} :
    v ∈ intConeOfReal K ↔ intToReal v ∈ K := Iff.rfl
@[simp, grind =] theorem mem_natConeOfReal {n : ℕ} {K : Set (Fin n → ℝ)} {v : Fin n → ℕ} :
    v ∈ natConeOfReal K ↔ natToReal v ∈ K := Iff.rfl

theorem IsPosRayCone.isPosScaleInvariant {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPosRayCone K) :
    IsPosScaleInvariant (intConeOfReal K) := by
  intro h hh v
  simpa [mem_intConeOfReal, intToReal_smul_nat] using
    hK.mem_iff_smul_mem (Nat.cast_pos.mpr hh) (intToReal v)

theorem IsPosRayCone.isNatPosScaleInvariant {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPosRayCone K) :
    IsNatPosScaleInvariant (natConeOfReal K) := by
  intro h hh v
  simpa [mem_natConeOfReal, natToReal_smul_nat] using
    hK.mem_iff_smul_mem (Nat.cast_pos.mpr hh) (natToReal v)

/-- Primitive ray factorization for the `ℤ^n` lattice points inside any positive ray cone
`K ⊆ ℝ^n`. -/
noncomputable def realLatticeConeFactorEquiv {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsPosRayCone K) :
    {x : Fin n → ℝ // x ∈ K ∧ x ∈ Set.range intToReal ∧ x ≠ 0} ≃
      {v : Fin n → ℤ // intToReal v ∈ K ∧ IsVPV v} × {h : ℕ // 1 ≤ h} :=
  let e1 : {x : Fin n → ℝ // x ∈ K ∧ x ∈ Set.range intToReal ∧ x ≠ 0} ≃
      {v : Fin n → ℤ // v ∈ intConeOfReal K ∧ v ≠ 0} :=
    { toFun := fun x ↦
        let v := Classical.choose x.2.2.1
        have hv : intToReal v = x.1 := Classical.choose_spec x.2.2.1
        ⟨v, show intToReal v ∈ K from hv.symm ▸ x.2.1,
          fun h0 ↦ x.2.2.2 (by rw [← hv, h0]; simp)⟩
      invFun := fun v ↦
        ⟨intToReal v.1, v.2.1, ⟨v.1, rfl⟩, fun h0 ↦ v.2.2 (intToReal_eq_zero_iff.mp h0)⟩
      left_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2.2.1)
      right_inv := fun v ↦ Subtype.ext (intToReal_injective (Classical.choose_spec
        (⟨v.1, rfl⟩ : intToReal v.1 ∈ Set.range intToReal))) }
  e1.trans (coneFactorEquiv hK.isPosScaleInvariant)

theorem realLatticeCone_eq_pos_smul_vpvs {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPosRayCone K) :
    (K ∩ Set.range intToReal) \ {0} =
      {x : Fin n → ℝ | ∃ v : Fin n → ℤ, intToReal v ∈ K ∧ IsVPV v ∧
        ∃ h : ℕ, 1 ≤ h ∧ x = (h : ℝ) • intToReal v} := by
  ext x; constructor
  · rintro ⟨⟨hxK, ⟨v, rfl⟩⟩, hx0⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
    obtain ⟨u, huK, huV, h, hh, hv⟩ :=
      (mem_cone_ne_zero_iff_exists_vpv hK.isPosScaleInvariant v).mp ⟨hxK, hv0⟩
    exact ⟨u, huK, huV, h, hh, by rw [hv, intToReal_smul_nat]⟩
  · rintro ⟨v, hvK, hvV, h, hh, rfl⟩
    have hmem : (fun i ↦ (h : ℤ) * v i) ∈ intConeOfReal K ∧ (fun i ↦ (h : ℤ) * v i) ≠ 0 :=
      (mem_cone_ne_zero_iff_exists_vpv hK.isPosScaleInvariant _).mpr ⟨v, hvK, hvV, h, hh, rfl⟩
    refine ⟨⟨by simpa [intToReal_smul_nat] using hmem.1,
      ⟨fun i ↦ (h : ℤ) * v i, intToReal_smul_nat h v⟩⟩, fun h0 ↦ hmem.2 ?_⟩
    exact intToReal_injective
      (by rw [intToReal_smul_nat, h0]; exact (intToReal_eq_zero_iff.mpr rfl).symm)

/-- Lattice vector in a real vector space `E` with integer coordinates `v : Fin n → ℤ` relative
to a basis `b : Module.Basis (Fin n) ℝ E`. -/
noncomputable def basisLatticeVec {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (v : Fin n → ℤ) : E :=
  ∑ i : Fin n, (v i : ℝ) • b i

theorem basisLatticeVec_injective {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) : Function.Injective (basisLatticeVec b) := by
  intro v w hvw; ext i
  have h1 : b.repr (basisLatticeVec b v) i = b.repr (basisLatticeVec b w) i := by rw [hvw]
  simpa [basisLatticeVec, Finsupp.single_apply] using h1

theorem basisLatticeVec_mem_span {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (v : Fin n → ℤ) :
    basisLatticeVec b v ∈ Submodule.span ℤ (Set.range b) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨v, by simp [basisLatticeVec, Int.cast_smul_eq_zsmul]⟩

theorem mem_span_iff_exists_basisLatticeVec {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (x : E) :
    x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ v : Fin n → ℤ, x = basisLatticeVec b v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by simpa [basisLatticeVec, Int.cast_smul_eq_zsmul] using hv.symm⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, by simpa [basisLatticeVec, Int.cast_smul_eq_zsmul] using hv.symm⟩⟩

@[simp] theorem basisLatticeVec_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) : basisLatticeVec b 0 = 0 := by simp [basisLatticeVec]

@[simp] theorem basisLatticeVec_eq_zero_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) {v : Fin n → ℤ} : basisLatticeVec b v = 0 ↔ v = 0 :=
  ⟨fun hv ↦ basisLatticeVec_injective b (hv.trans (basisLatticeVec_zero b).symm),
   fun hv ↦ by subst hv; exact basisLatticeVec_zero b⟩

theorem basisLatticeVec_smul_nat {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (h : ℕ) (v : Fin n → ℤ) :
    basisLatticeVec b (fun i ↦ (h : ℤ) * v i) = (h : ℝ) • basisLatticeVec b v := by
  simp only [basisLatticeVec, Int.cast_mul, Int.cast_natCast, Finset.smul_sum, smul_smul]

/-- A vector `x : E` in the lattice generated by `b : Module.Basis (Fin n) ℝ E` is a visible
point vector (VPV) when its integer coordinate tuple has `tupleGcd` equal to `1`. -/
def IsLatticeVPV {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (x : E) : Prop :=
  ∃ v : Fin n → ℤ, IsVPV v ∧ x = basisLatticeVec b v

theorem isLatticeVPV_def {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (x : E) :
    IsLatticeVPV b x ↔ ∃ v : Fin n → ℤ, IsVPV v ∧ x = basisLatticeVec b v := Iff.rfl

theorem IsLatticeVPV.mem_span {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {b : Module.Basis (Fin n) ℝ E} {x : E} (hx : IsLatticeVPV b x) :
    x ∈ Submodule.span ℤ (Set.range b) := by
  obtain ⟨v, _, rfl⟩ := hx; exact basisLatticeVec_mem_span b v

theorem IsLatticeVPV.ne_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {b : Module.Basis (Fin n) ℝ E} {x : E} (hx : IsLatticeVPV b x) : x ≠ 0 := by
  obtain ⟨v, hv, rfl⟩ := hx; simpa using hv.ne_zero

/-- Unique primitive ray factorization in any real vector space `E` with lattice basis
`b : Module.Basis (Fin n) ℝ E`. -/
noncomputable def basisConeFactorEquiv {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) {K : Set E} (hK : IsPosRayCone K) :
    {x : E // x ∈ K ∧ x ∈ (Submodule.span ℤ (Set.range b) : Set E) ∧ x ≠ 0} ≃
      {v : E // v ∈ K ∧ IsLatticeVPV b v} × {h : ℕ // 1 ≤ h} :=
  let C : Set (Fin n → ℤ) := {v | basisLatticeVec b v ∈ K}
  have hC : IsPosScaleInvariant C := fun h hh v ↦ by
    simpa [C, basisLatticeVec_smul_nat] using
      hK.mem_iff_smul_mem (Nat.cast_pos.mpr hh) (basisLatticeVec b v)
  let eLeft : {x : E // x ∈ K ∧ x ∈ (Submodule.span ℤ (Set.range b) : Set E) ∧ x ≠ 0} ≃
      {v : Fin n → ℤ // v ∈ C ∧ v ≠ 0} :=
    { toFun := fun x ↦
        let hex := (mem_span_iff_exists_basisLatticeVec b x.1).mp x.2.2.1
        let v := Classical.choose hex
        have hv : x.1 = basisLatticeVec b v := Classical.choose_spec hex
        ⟨v, show basisLatticeVec b v ∈ K from hv ▸ x.2.1,
          fun h0 ↦ x.2.2.2 (by rw [hv, h0, basisLatticeVec_zero])⟩
      invFun := fun v ↦
        ⟨basisLatticeVec b v.1, v.2.1, basisLatticeVec_mem_span b v.1,
          fun h0 ↦ v.2.2 ((basisLatticeVec_eq_zero_iff b).mp h0)⟩
      left_inv := fun x ↦ Subtype.ext (Classical.choose_spec
        ((mem_span_iff_exists_basisLatticeVec b x.1).mp x.2.2.1)).symm
      right_inv := fun v ↦ Subtype.ext (basisLatticeVec_injective b (Classical.choose_spec
        ((mem_span_iff_exists_basisLatticeVec b (basisLatticeVec b v.1)).mp
          (basisLatticeVec_mem_span b v.1)))).symm }
  let eRight : {v : Fin n → ℤ // v ∈ C ∧ IsVPV v} ≃ {v : E // v ∈ K ∧ IsLatticeVPV b v} :=
    { toFun := fun v ↦ ⟨basisLatticeVec b v.1, v.2.1, ⟨v.1, v.2.2, rfl⟩⟩
      invFun := fun x ↦
        let v := Classical.choose x.2.2
        have hv : IsVPV v ∧ x.1 = basisLatticeVec b v := Classical.choose_spec x.2.2
        ⟨v, show basisLatticeVec b v ∈ K from hv.2 ▸ x.2.1, hv.1⟩
      left_inv := fun v ↦ Subtype.ext (basisLatticeVec_injective b (Classical.choose_spec
        (⟨v.1, v.2.2, rfl⟩ : IsLatticeVPV b (basisLatticeVec b v.1))).2).symm
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2.2).2.symm }
  eLeft.trans ((coneFactorEquiv hC).trans (Equiv.prodCongr eRight (Equiv.refl _)))

theorem basisLatticeCone_eq_pos_smul_vpvs {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) {K : Set E} (hK : IsPosRayCone K) :
    (K ∩ (Submodule.span ℤ (Set.range b) : Set E)) \ {0} =
      {x : E | ∃ v ∈ K, IsLatticeVPV b v ∧ ∃ h : ℕ, 1 ≤ h ∧ x = (h : ℝ) • v} := by
  let C : Set (Fin n → ℤ) := {v | basisLatticeVec b v ∈ K}
  have hC : IsPosScaleInvariant C := fun h hh v ↦ by
    simpa [C, basisLatticeVec_smul_nat] using
      hK.mem_iff_smul_mem (Nat.cast_pos.mpr hh) (basisLatticeVec b v)
  ext x; constructor
  · rintro ⟨⟨hxK, hxL⟩, hx0⟩
    obtain ⟨v, rfl⟩ := (mem_span_iff_exists_basisLatticeVec b x).mp hxL
    have hv0 : v ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
    obtain ⟨u, huC, huV, h, hh, hvu⟩ := (mem_cone_ne_zero_iff_exists_vpv hC v).mp ⟨hxK, hv0⟩
    exact ⟨basisLatticeVec b u, huC, ⟨u, huV, rfl⟩, h, hh, by rw [hvu, basisLatticeVec_smul_nat]⟩
  · rintro ⟨v, hvK, ⟨u, huV, rfl⟩, h, hh, rfl⟩
    have hr : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    refine ⟨⟨hK (h : ℝ) hr _ hvK, ?_⟩, ?_⟩
    · rw [← basisLatticeVec_smul_nat]; exact basisLatticeVec_mem_span b _
    · intro h0; rw [Set.mem_singleton_iff, smul_eq_zero] at h0
      rcases h0 with hhr | hu0
      · exact hr.ne' hhr
      · exact huV.ne_zero ((basisLatticeVec_eq_zero_iff b).mp hu0)

theorem convexCone_basisLatticeCone_eq_pos_smul_vpvs {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : Module.Basis (Fin n) ℝ E) (K : ConvexCone ℝ E) :
    ((K : Set E) ∩ (Submodule.span ℤ (Set.range b) : Set E)) \ {0} =
      {x : E | ∃ v ∈ K, IsLatticeVPV b v ∧ ∃ h : ℕ, 1 ≤ h ∧ x = (h : ℝ) • v} :=
  basisLatticeCone_eq_pos_smul_vpvs b (convexCone_isPosRayCone K)

/-! ### 4. Hyperpyramid Lattice Regions -/

/-- Positive strict hyperpyramid lattice `{v : Fin (n + 1) → ℕ | 1 ≤ v_i, v_i < v_n}`. -/
def PosStrictPyramid (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {v | (∀ i : Fin (n + 1), 1 ≤ v i) ∧ ∀ i : Fin n, v i.castSucc < v (Fin.last n)}
theorem PosStrictPyramid_def (n : ℕ) : PosStrictPyramid n =
    {v | (∀ i : Fin (n + 1), 1 ≤ v i) ∧ ∀ i : Fin n, v i.castSucc < v (Fin.last n)} := rfl
@[simp, grind =] theorem mem_posStrictPyramid_iff {n : ℕ} {v : Fin (n + 1) → ℕ} :
    v ∈ PosStrictPyramid n ↔
      (∀ i : Fin (n + 1), 1 ≤ v i) ∧ ∀ i : Fin n, v i.castSucc < v (Fin.last n) := Iff.rfl

/-- Positive inclusive hyperpyramid lattice `{v : Fin (n + 1) → ℕ | 0 ≤ v_i < v_n, 1 ≤ v_n}`. -/
def PosNonnegStrictPyramid (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {v | (∀ i : Fin n, v i.castSucc < v (Fin.last n)) ∧ 1 ≤ v (Fin.last n)}
theorem PosNonnegStrictPyramid_def (n : ℕ) : PosNonnegStrictPyramid n =
    {v | (∀ i : Fin n, v i.castSucc < v (Fin.last n)) ∧ 1 ≤ v (Fin.last n)} := rfl
@[simp, grind =] theorem mem_posNonnegStrictPyramid_iff {n : ℕ} {v : Fin (n + 1) → ℕ} :
    v ∈ PosNonnegStrictPyramid n ↔
      (∀ i : Fin n, v i.castSucc < v (Fin.last n)) ∧ 1 ≤ v (Fin.last n) := Iff.rfl

/-- Positive closed hyperpyramid lattice `{v : Fin (n + 1) → ℕ | 1 ≤ v_i, v_i ≤ v_n}`. -/
def PosLePyramid (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {v | (∀ i : Fin (n + 1), 1 ≤ v i) ∧ ∀ i : Fin n, v i.castSucc ≤ v (Fin.last n)}
theorem PosLePyramid_def (n : ℕ) : PosLePyramid n =
    {v | (∀ i : Fin (n + 1), 1 ≤ v i) ∧ ∀ i : Fin n, v i.castSucc ≤ v (Fin.last n)} := rfl
@[simp, grind =] theorem mem_posLePyramid_iff {n : ℕ} {v : Fin (n + 1) → ℕ} :
    v ∈ PosLePyramid n ↔
      (∀ i : Fin (n + 1), 1 ≤ v i) ∧ ∀ i : Fin n, v i.castSucc ≤ v (Fin.last n) := Iff.rfl

/-- Full right-hyperpyramid lattice `{v : Fin (n + 1) → ℤ | |v_i| ≤ v_n, 1 ≤ v_n}`, including
the coordinate axes and central symmetry axis. -/
def RightPyramidAll (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {v | (∀ i : Fin n, |v i.castSucc| ≤ v (Fin.last n)) ∧ 1 ≤ v (Fin.last n)}
theorem RightPyramidAll_def (n : ℕ) : RightPyramidAll n =
    {v | (∀ i : Fin n, |v i.castSucc| ≤ v (Fin.last n)) ∧ 1 ≤ v (Fin.last n)} := rfl
@[simp, grind =] theorem mem_rightPyramidAll_iff {n : ℕ} {v : Fin (n + 1) → ℤ} :
    v ∈ RightPyramidAll n ↔
      (∀ i : Fin n, |v i.castSucc| ≤ v (Fin.last n)) ∧ 1 ≤ v (Fin.last n) := Iff.rfl

/-- Nonzero-coordinate right-hyperpyramid lattice
`{v : Fin (n + 1) → ℤ | 1 ≤ |v_i| ≤ v_n, 1 ≤ v_n}` omitting the coordinate hyperplanes. -/
def RightPyramidNonzero (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {v | (∀ i : Fin n, 1 ≤ |v i.castSucc| ∧ |v i.castSucc| ≤ v (Fin.last n)) ∧
    1 ≤ v (Fin.last n)}
theorem RightPyramidNonzero_def (n : ℕ) : RightPyramidNonzero n =
    {v | (∀ i : Fin n, 1 ≤ |v i.castSucc| ∧ |v i.castSucc| ≤ v (Fin.last n)) ∧
      1 ≤ v (Fin.last n)} := rfl
@[simp, grind =] theorem mem_rightPyramidNonzero_iff {n : ℕ} {v : Fin (n + 1) → ℤ} :
    v ∈ RightPyramidNonzero n ↔
      (∀ i : Fin n, 1 ≤ |v i.castSucc| ∧ |v i.castSucc| ≤ v (Fin.last n)) ∧
        1 ≤ v (Fin.last n) := Iff.rfl

theorem posStrictPyramid_subset_posLePyramid (n : ℕ) :
    PosStrictPyramid n ⊆ PosLePyramid n := fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).le⟩
theorem posStrictPyramid_subset_posNonnegStrictPyramid (n : ℕ) :
    PosStrictPyramid n ⊆ PosNonnegStrictPyramid n := fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1 (Fin.last n)⟩
theorem rightPyramidNonzero_subset_rightPyramidAll (n : ℕ) :
    RightPyramidNonzero n ⊆ RightPyramidAll n := fun _ ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).2, h2⟩

theorem PosStrictPyramid.ne_zero {n : ℕ} {v : Fin (n + 1) → ℕ} (hv : v ∈ PosStrictPyramid n) :
    v ≠ 0 := fun h0 ↦ by have h1 := hv.1 (Fin.last n); simp [h0] at h1
theorem PosNonnegStrictPyramid.ne_zero {n : ℕ} {v : Fin (n + 1) → ℕ}
    (hv : v ∈ PosNonnegStrictPyramid n) : v ≠ 0 :=
  fun h0 ↦ by have h1 := hv.2; simp [h0] at h1
theorem PosLePyramid.ne_zero {n : ℕ} {v : Fin (n + 1) → ℕ} (hv : v ∈ PosLePyramid n) :
    v ≠ 0 := fun h0 ↦ by have h1 := hv.1 (Fin.last n); simp [h0] at h1
theorem RightPyramidAll.ne_zero {n : ℕ} {v : Fin (n + 1) → ℤ} (hv : v ∈ RightPyramidAll n) :
    v ≠ 0 := fun h0 ↦ by have h1 := hv.2; simp [h0] at h1
theorem RightPyramidNonzero.ne_zero {n : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : v ∈ RightPyramidNonzero n) : v ≠ 0 :=
  RightPyramidAll.ne_zero (rightPyramidNonzero_subset_rightPyramidAll n hv)

/-- The vertical central axis vector `(0, ..., 0, k)` in `ℤ^(n + 1)`. -/
def centerAxisVec (n : ℕ) (k : ℤ) : Fin (n + 1) → ℤ := fun i ↦ if i = Fin.last n then k else 0
@[simp] theorem centerAxisVec_castSucc {n : ℕ} (k : ℤ) (i : Fin n) :
    centerAxisVec n k i.castSucc = 0 := by simp [centerAxisVec, Fin.castSucc_ne_last]
@[simp] theorem centerAxisVec_last {n : ℕ} (k : ℤ) :
    centerAxisVec n k (Fin.last n) = k := by simp [centerAxisVec]

theorem centerAxisVec_mem_rightPyramidAll {n : ℕ} {k : ℤ} (hk : 1 ≤ k) :
    centerAxisVec n k ∈ RightPyramidAll n := by
  refine ⟨fun i ↦ ?_, by simpa using hk⟩; simp; omega

theorem centerAxisVec_notMem_rightPyramidNonzero {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    centerAxisVec n k ∉ RightPyramidNonzero n := by
  intro hmem
  have h0 := (hmem.1 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩).1
  have hz : centerAxisVec n k (Fin.castSucc ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩) = 0 :=
    centerAxisVec_castSucc k _
  change 1 ≤ |centerAxisVec n k (Fin.castSucc ⟨0, _⟩)| at h0
  rw [hz, abs_zero] at h0; omega

theorem isVPV_centerAxisVec_iff {n : ℕ} (k : ℤ) :
    IsVPV (centerAxisVec n k) ↔ k.natAbs = 1 := by
  have hinit : tupleGcd (Fin.init (centerAxisVec n k)) = 0 := by
    rw [tupleGcd_eq_zero_iff]; ext i; exact centerAxisVec_castSucc k i
  simp [IsVPV, tupleGcd_snoc, hinit]

theorem mem_rightPyramidAll_sdiff_rightPyramidNonzero_iff {n : ℕ} (v : Fin (n + 1) → ℤ) :
    v ∈ RightPyramidAll n \ RightPyramidNonzero n ↔
      v ∈ RightPyramidAll n ∧ ∃ i : Fin n, v i.castSucc = 0 := by
  constructor
  · rintro ⟨hAll, hNotNz⟩
    refine ⟨hAll, ?_⟩; by_contra hnone; push Not at hnone
    exact hNotNz ⟨fun i ↦ ⟨Int.one_le_abs (hnone i), hAll.1 i⟩, hAll.2⟩
  · rintro ⟨hAll, i, hi0⟩
    refine ⟨hAll, fun hNz ↦ ?_⟩
    have h1 := (hNz.1 i).1; rw [hi0, abs_zero] at h1; omega

/-! #### Real Cone Realizations and Non-Vacuity Witnesses -/

/-- Open positive strict hyperpyramid as a `ConvexCone ℝ (Fin (n + 1) → ℝ)`. -/
def posStrictRealCone (n : ℕ) : ConvexCone ℝ (Fin (n + 1) → ℝ) where
  carrier := {x | (∀ i : Fin (n + 1), 0 < x i) ∧ ∀ i : Fin n, x i.castSucc < x (Fin.last n)}
  smul_mem' _ hc _ hx := ⟨fun i ↦ mul_pos hc (hx.1 i), fun i ↦ mul_lt_mul_of_pos_left (hx.2 i) hc⟩
  add_mem' _ hx _ hy := ⟨fun i ↦ add_pos (hx.1 i) (hy.1 i), fun i ↦ add_lt_add (hx.2 i) (hy.2 i)⟩

/-- Positive inclusive hyperpyramid as a `ConvexCone ℝ (Fin (n + 1) → ℝ)`. -/
def posNonnegStrictRealCone (n : ℕ) : ConvexCone ℝ (Fin (n + 1) → ℝ) where
  carrier := {x | (∀ i : Fin (n + 1), 0 ≤ x i) ∧
    (∀ i : Fin n, x i.castSucc < x (Fin.last n)) ∧ 0 < x (Fin.last n)}
  smul_mem' _ hc _ hx := ⟨fun i ↦ mul_nonneg hc.le (hx.1 i),
    fun i ↦ mul_lt_mul_of_pos_left (hx.2.1 i) hc, mul_pos hc hx.2.2⟩
  add_mem' _ hx _ hy := ⟨fun i ↦ add_nonneg (hx.1 i) (hy.1 i),
    fun i ↦ add_lt_add (hx.2.1 i) (hy.2.1 i), add_pos hx.2.2 hy.2.2⟩

/-- Positive closed hyperpyramid as a `ConvexCone ℝ (Fin (n + 1) → ℝ)`. -/
def posLeRealCone (n : ℕ) : ConvexCone ℝ (Fin (n + 1) → ℝ) where
  carrier := {x | (∀ i : Fin (n + 1), 0 < x i) ∧ ∀ i : Fin n, x i.castSucc ≤ x (Fin.last n)}
  smul_mem' _ hc _ hx :=
    ⟨fun i ↦ mul_pos hc (hx.1 i), fun i ↦ mul_le_mul_of_nonneg_left (hx.2 i) hc.le⟩
  add_mem' _ hx _ hy := ⟨fun i ↦ add_pos (hx.1 i) (hy.1 i), fun i ↦ add_le_add (hx.2 i) (hy.2 i)⟩

/-- Full right-hyperpyramid as a `ConvexCone ℝ (Fin (n + 1) → ℝ)`. -/
def rightAllRealCone (n : ℕ) : ConvexCone ℝ (Fin (n + 1) → ℝ) where
  carrier := {x | (∀ i : Fin n, |x i.castSucc| ≤ x (Fin.last n)) ∧ 0 < x (Fin.last n)}
  smul_mem' _ hc _ hx :=
    ⟨fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left (hx.1 i) hc.le,
      mul_pos hc hx.2⟩
  add_mem' _ hx _ hy :=
    ⟨fun i ↦ (abs_add_le _ _).trans (add_le_add (hx.1 i) (hy.1 i)), add_pos hx.2 hy.2⟩

/-- Nonzero-coordinate right-hyperpyramid real cone set in `Fin (n + 1) → ℝ`. -/
def rightNonzeroRealSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i : Fin n, x i.castSucc ≠ 0 ∧ |x i.castSucc| ≤ x (Fin.last n)) ∧ 0 < x (Fin.last n)}

theorem isPosRayCone_rightNonzeroRealSet (n : ℕ) : IsPosRayCone (rightNonzeroRealSet n) := by
  intro r hr x hx
  refine ⟨fun i ↦ ⟨mul_ne_zero hr.ne' (hx.1 i).1, ?_⟩, mul_pos hr hx.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (hx.1 i).2 hr.le

theorem natConeOfReal_posStrictRealCone (n : ℕ) :
    natConeOfReal (posStrictRealCone n : Set (Fin (n + 1) → ℝ)) = PosStrictPyramid n := by
  ext v
  simp only [mem_natConeOfReal, SetLike.mem_coe, posStrictRealCone, ConvexCone.mem_mk,
    Set.mem_ofPred_eq, natToReal_apply, Nat.cast_pos, Nat.cast_lt, mem_posStrictPyramid_iff]
  simp_rw [Nat.succ_le_iff]
theorem natConeOfReal_posNonnegStrictRealCone (n : ℕ) :
    natConeOfReal (posNonnegStrictRealCone n : Set (Fin (n + 1) → ℝ)) =
      PosNonnegStrictPyramid n := by
  ext v
  simp only [mem_natConeOfReal, SetLike.mem_coe, posNonnegStrictRealCone, ConvexCone.mem_mk,
    Set.mem_ofPred_eq, natToReal_apply, Nat.cast_nonneg, implies_true, Nat.cast_lt, Nat.cast_pos,
    true_and, mem_posNonnegStrictPyramid_iff]
  simp_rw [Nat.succ_le_iff]
theorem natConeOfReal_posLeRealCone (n : ℕ) :
    natConeOfReal (posLeRealCone n : Set (Fin (n + 1) → ℝ)) = PosLePyramid n := by
  ext v
  simp only [mem_natConeOfReal, SetLike.mem_coe, posLeRealCone, ConvexCone.mem_mk,
    Set.mem_ofPred_eq, natToReal_apply, Nat.cast_pos, Nat.cast_le, mem_posLePyramid_iff]
  simp_rw [Nat.succ_le_iff]
theorem intConeOfReal_rightAllRealCone (n : ℕ) :
    intConeOfReal (rightAllRealCone n : Set (Fin (n + 1) → ℝ)) = RightPyramidAll n := by
  ext v
  simp only [mem_intConeOfReal, SetLike.mem_coe, rightAllRealCone, ConvexCone.mem_mk,
    Set.mem_ofPred_eq, intToReal_apply, mem_rightPyramidAll_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by exact_mod_cast h1 i, Int.add_one_le_of_lt (Int.cast_pos.mp h2)⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨fun i ↦ by exact_mod_cast h1 i, Int.cast_pos.mpr (lt_of_lt_of_le Int.zero_lt_one h2)⟩⟩
theorem intConeOfReal_rightNonzeroRealSet (n : ℕ) :
    intConeOfReal (rightNonzeroRealSet n) = RightPyramidNonzero n := by
  ext v
  simp only [mem_intConeOfReal, rightNonzeroRealSet, Set.mem_ofPred_eq, intToReal_apply,
    mem_rightPyramidNonzero_iff]
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨fun i ↦ ⟨Int.one_le_abs (Int.cast_ne_zero.mp (h1 i).1), by exact_mod_cast (h1 i).2⟩,
      Int.add_one_le_of_lt (Int.cast_pos.mp h2)⟩
  · refine ⟨fun i ↦ ⟨Int.cast_ne_zero.mpr (by have := (h1 i).1; exact abs_pos.mp (by omega)),
      by exact_mod_cast (h1 i).2⟩, Int.cast_pos.mpr (lt_of_lt_of_le Int.zero_lt_one h2)⟩

theorem posStrictPyramid_nonempty (n : ℕ) :
    ∃ v : Fin (n + 1) → ℕ, v ∈ PosStrictPyramid n ∧ IsNatVPV v := by
  rcases n with _ | m
  · exact ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩, by simp [IsNatVPV]⟩
  · refine ⟨fun i ↦ if i = Fin.last (m + 1) then 2 else 1,
      ⟨fun i ↦ by dsimp only; split_ifs <;> omega, fun i ↦ by simp [Fin.castSucc_ne_last]⟩, ?_⟩
    rw [isNatVPV_def, ← Nat.dvd_one]
    simpa [Fin.castSucc_ne_last] using
      natTupleGcd_dvd (fun i ↦ if i = Fin.last (m + 1) then 2 else 1) 0
theorem posNonnegStrictPyramid_nonempty (n : ℕ) :
    ∃ v : Fin (n + 1) → ℕ, v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v := by
  refine ⟨fun i ↦ if i = Fin.last n then 1 else 0,
    ⟨fun i ↦ by simp [Fin.castSucc_ne_last], by simp⟩, ?_⟩
  have hinit : natTupleGcd (Fin.init (fun i ↦ if i = Fin.last n then 1 else 0)) = 0 := by
    rw [natTupleGcd_eq_zero_iff]; ext i; simp [Fin.init, Fin.castSucc_ne_last]
  simp [IsNatVPV, natTupleGcd_snoc, hinit]
theorem posLePyramid_nonempty (n : ℕ) :
    ∃ v : Fin (n + 1) → ℕ, v ∈ PosLePyramid n ∧ IsNatVPV v :=
  ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, by simp [IsNatVPV, natTupleGcd_snoc]⟩
theorem rightPyramidNonzero_nonempty (n : ℕ) :
    ∃ v : Fin (n + 1) → ℤ, v ∈ RightPyramidNonzero n ∧ IsVPV v :=
  ⟨fun _ ↦ 1, ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, le_rfl⟩, by simp [IsVPV, tupleGcd_snoc]⟩
theorem rightPyramidAll_nonempty (n : ℕ) :
    ∃ v : Fin (n + 1) → ℤ, v ∈ RightPyramidAll n ∧ IsVPV v :=
  let ⟨v, hv, hvV⟩ := rightPyramidNonzero_nonempty n
  ⟨v, rightPyramidNonzero_subset_rightPyramidAll n hv, hvV⟩

/-! #### Scale-Invariance and VPV Decompositions for All Five Hyperpyramids -/

theorem isNatPosScaleInvariant_posStrictPyramid (n : ℕ) :
    IsNatPosScaleInvariant (PosStrictPyramid n) := by
  rw [← natConeOfReal_posStrictRealCone]
  exact (convexCone_isPosRayCone (posStrictRealCone n)).isNatPosScaleInvariant
theorem isNatPosScaleInvariant_posNonnegStrictPyramid (n : ℕ) :
    IsNatPosScaleInvariant (PosNonnegStrictPyramid n) := by
  rw [← natConeOfReal_posNonnegStrictRealCone]
  exact (convexCone_isPosRayCone (posNonnegStrictRealCone n)).isNatPosScaleInvariant
theorem isNatPosScaleInvariant_posLePyramid (n : ℕ) :
    IsNatPosScaleInvariant (PosLePyramid n) := by
  rw [← natConeOfReal_posLeRealCone]
  exact (convexCone_isPosRayCone (posLeRealCone n)).isNatPosScaleInvariant
theorem isPosScaleInvariant_rightPyramidAll (n : ℕ) :
    IsPosScaleInvariant (RightPyramidAll n) := by
  rw [← intConeOfReal_rightAllRealCone]
  exact (convexCone_isPosRayCone (rightAllRealCone n)).isPosScaleInvariant
theorem isPosScaleInvariant_rightPyramidNonzero (n : ℕ) :
    IsPosScaleInvariant (RightPyramidNonzero n) := by
  rw [← intConeOfReal_rightNonzeroRealSet]
  exact (isPosRayCone_rightNonzeroRealSet n).isPosScaleInvariant

/-- Unique `(v, h)` VPV decomposition for `PosStrictPyramid n`. -/
def posStrictPyramidFactorEquiv (n : ℕ) :
    {x : Fin (n + 1) → ℕ // x ∈ PosStrictPyramid n} ≃
      {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x := natConeFactorEquiv (isNatPosScaleInvariant_posStrictPyramid n)
    ⟨x.1, x.2, PosStrictPyramid.ne_zero x.2⟩
  invFun p :=
    ⟨((natConeFactorEquiv (isNatPosScaleInvariant_posStrictPyramid n)).symm p).1,
     ((natConeFactorEquiv (isNatPosScaleInvariant_posStrictPyramid n)).symm p).2.1⟩
  left_inv x := Subtype.ext <| funext fun i ↦ Nat.mul_div_cancel' (natTupleGcd_dvd x.1 i)
  right_inv p := (natConeFactorEquiv (isNatPosScaleInvariant_posStrictPyramid n)).right_inv p

/-- Unique `(v, h)` VPV decomposition for `PosNonnegStrictPyramid n`. -/
def posNonnegStrictPyramidFactorEquiv (n : ℕ) :
    {x : Fin (n + 1) → ℕ // x ∈ PosNonnegStrictPyramid n} ≃
      {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x := natConeFactorEquiv (isNatPosScaleInvariant_posNonnegStrictPyramid n)
    ⟨x.1, x.2, PosNonnegStrictPyramid.ne_zero x.2⟩
  invFun p :=
    ⟨((natConeFactorEquiv (isNatPosScaleInvariant_posNonnegStrictPyramid n)).symm p).1,
     ((natConeFactorEquiv (isNatPosScaleInvariant_posNonnegStrictPyramid n)).symm p).2.1⟩
  left_inv x := Subtype.ext <| funext fun i ↦ Nat.mul_div_cancel' (natTupleGcd_dvd x.1 i)
  right_inv p :=
    (natConeFactorEquiv (isNatPosScaleInvariant_posNonnegStrictPyramid n)).right_inv p

/-- Unique `(v, h)` VPV decomposition for `PosLePyramid n`. -/
def posLePyramidFactorEquiv (n : ℕ) :
    {x : Fin (n + 1) → ℕ // x ∈ PosLePyramid n} ≃
      {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x := natConeFactorEquiv (isNatPosScaleInvariant_posLePyramid n)
    ⟨x.1, x.2, PosLePyramid.ne_zero x.2⟩
  invFun p :=
    ⟨((natConeFactorEquiv (isNatPosScaleInvariant_posLePyramid n)).symm p).1,
     ((natConeFactorEquiv (isNatPosScaleInvariant_posLePyramid n)).symm p).2.1⟩
  left_inv x := Subtype.ext <| funext fun i ↦ Nat.mul_div_cancel' (natTupleGcd_dvd x.1 i)
  right_inv p := (natConeFactorEquiv (isNatPosScaleInvariant_posLePyramid n)).right_inv p

/-- Unique `(v, h)` VPV decomposition for `RightPyramidAll n`. -/
def rightPyramidAllFactorEquiv (n : ℕ) :
    {x : Fin (n + 1) → ℤ // x ∈ RightPyramidAll n} ≃
      {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x := coneFactorEquiv (isPosScaleInvariant_rightPyramidAll n)
    ⟨x.1, x.2, RightPyramidAll.ne_zero x.2⟩
  invFun p :=
    ⟨((coneFactorEquiv (isPosScaleInvariant_rightPyramidAll n)).symm p).1,
     ((coneFactorEquiv (isPosScaleInvariant_rightPyramidAll n)).symm p).2.1⟩
  left_inv x := Subtype.ext <| funext fun i ↦ Int.mul_ediv_cancel' (tupleGcd_natCast_dvd x.1 i)
  right_inv p := (coneFactorEquiv (isPosScaleInvariant_rightPyramidAll n)).right_inv p

/-- Unique `(v, h)` VPV decomposition for `RightPyramidNonzero n`. -/
def rightPyramidNonzeroFactorEquiv (n : ℕ) :
    {x : Fin (n + 1) → ℤ // x ∈ RightPyramidNonzero n} ≃
      {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v} × {h : ℕ // 1 ≤ h} where
  toFun x := coneFactorEquiv (isPosScaleInvariant_rightPyramidNonzero n)
    ⟨x.1, x.2, RightPyramidNonzero.ne_zero x.2⟩
  invFun p :=
    ⟨((coneFactorEquiv (isPosScaleInvariant_rightPyramidNonzero n)).symm p).1,
     ((coneFactorEquiv (isPosScaleInvariant_rightPyramidNonzero n)).symm p).2.1⟩
  left_inv x := Subtype.ext <| funext fun i ↦ Int.mul_ediv_cancel' (tupleGcd_natCast_dvd x.1 i)
  right_inv p := (coneFactorEquiv (isPosScaleInvariant_rightPyramidNonzero n)).right_inv p

@[simp] theorem posStrictPyramidFactorEquiv_apply_fst_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℕ // x ∈ PosStrictPyramid n}) :
    ((posStrictPyramidFactorEquiv n x).1 : Fin (n + 1) → ℕ) =
      fun i ↦ x.1 i / natTupleGcd x.1 := rfl
@[simp] theorem posStrictPyramidFactorEquiv_apply_snd_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℕ // x ∈ PosStrictPyramid n}) :
    ((posStrictPyramidFactorEquiv n x).2 : ℕ) = natTupleGcd x.1 := rfl
@[simp] theorem posStrictPyramidFactorEquiv_symm_apply_coe (n : ℕ)
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h}) :
    ((posStrictPyramidFactorEquiv n).symm p : Fin (n + 1) → ℕ) = fun i ↦ p.2.1 * p.1.1 i := rfl
@[simp] theorem posNonnegStrictPyramidFactorEquiv_apply_fst_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℕ // x ∈ PosNonnegStrictPyramid n}) :
    ((posNonnegStrictPyramidFactorEquiv n x).1 : Fin (n + 1) → ℕ) =
      fun i ↦ x.1 i / natTupleGcd x.1 := rfl
@[simp] theorem posNonnegStrictPyramidFactorEquiv_apply_snd_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℕ // x ∈ PosNonnegStrictPyramid n}) :
    ((posNonnegStrictPyramidFactorEquiv n x).2 : ℕ) = natTupleGcd x.1 := rfl
@[simp] theorem posNonnegStrictPyramidFactorEquiv_symm_apply_coe (n : ℕ)
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v} ×
      {h : ℕ // 1 ≤ h}) :
    ((posNonnegStrictPyramidFactorEquiv n).symm p : Fin (n + 1) → ℕ) =
      fun i ↦ p.2.1 * p.1.1 i := rfl
@[simp] theorem posLePyramidFactorEquiv_apply_fst_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℕ // x ∈ PosLePyramid n}) :
    ((posLePyramidFactorEquiv n x).1 : Fin (n + 1) → ℕ) =
      fun i ↦ x.1 i / natTupleGcd x.1 := rfl
@[simp] theorem posLePyramidFactorEquiv_apply_snd_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℕ // x ∈ PosLePyramid n}) :
    ((posLePyramidFactorEquiv n x).2 : ℕ) = natTupleGcd x.1 := rfl
@[simp] theorem posLePyramidFactorEquiv_symm_apply_coe (n : ℕ)
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n ∧ IsNatVPV v} × {h : ℕ // 1 ≤ h}) :
    ((posLePyramidFactorEquiv n).symm p : Fin (n + 1) → ℕ) = fun i ↦ p.2.1 * p.1.1 i := rfl
@[simp] theorem rightPyramidAllFactorEquiv_apply_fst_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℤ // x ∈ RightPyramidAll n}) :
    ((rightPyramidAllFactorEquiv n x).1 : Fin (n + 1) → ℤ) =
      fun i ↦ x.1 i / (tupleGcd x.1 : ℤ) := rfl
@[simp] theorem rightPyramidAllFactorEquiv_apply_snd_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℤ // x ∈ RightPyramidAll n}) :
    ((rightPyramidAllFactorEquiv n x).2 : ℕ) = tupleGcd x.1 := rfl
@[simp] theorem rightPyramidAllFactorEquiv_symm_apply_coe (n : ℕ)
    (p : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v} × {h : ℕ // 1 ≤ h}) :
    ((rightPyramidAllFactorEquiv n).symm p : Fin (n + 1) → ℤ) =
      fun i ↦ (p.2.1 : ℤ) * p.1.1 i := rfl
@[simp] theorem rightPyramidNonzeroFactorEquiv_apply_fst_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℤ // x ∈ RightPyramidNonzero n}) :
    ((rightPyramidNonzeroFactorEquiv n x).1 : Fin (n + 1) → ℤ) =
      fun i ↦ x.1 i / (tupleGcd x.1 : ℤ) := rfl
@[simp] theorem rightPyramidNonzeroFactorEquiv_apply_snd_coe (n : ℕ)
    (x : {x : Fin (n + 1) → ℤ // x ∈ RightPyramidNonzero n}) :
    ((rightPyramidNonzeroFactorEquiv n x).2 : ℕ) = tupleGcd x.1 := rfl
@[simp] theorem rightPyramidNonzeroFactorEquiv_symm_apply_coe (n : ℕ)
    (p : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v} × {h : ℕ // 1 ≤ h}) :
    ((rightPyramidNonzeroFactorEquiv n).symm p : Fin (n + 1) → ℤ) =
      fun i ↦ (p.2.1 : ℤ) * p.1.1 i := rfl

/-! ### 5. Low-Dimensional Tuple Equivalences (2D through 5D) -/

/-- Coordinate equivalence `(Fin 2 → α) ≃ α × α`. -/
def fin2Equiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun v := (v 0, v 1); invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
/-- Coordinate equivalence `(Fin 3 → α) ≃ α × α × α`. -/
def fin3Equiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun v := (v 0, v 1, v 2); invFun p := ![p.1, p.2.1, p.2.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
/-- Coordinate equivalence `(Fin 4 → α) ≃ α × α × α × α`. -/
def fin4Equiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun v := (v 0, v 1, v 2, v 3); invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
/-- Coordinate equivalence `(Fin 5 → α) ≃ α × α × α × α × α`. -/
def fin5Equiv (α : Type*) : (Fin 5 → α) ≃ α × α × α × α × α where
  toFun v := (v 0, v 1, v 2, v 3, v 4); invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] theorem fin2Equiv_apply {α : Type*} (v : Fin 2 → α) : fin2Equiv α v = (v 0, v 1) := rfl
@[simp] theorem fin2Equiv_symm_apply {α : Type*} (p : α × α) :
    (fin2Equiv α).symm p = ![p.1, p.2] := rfl
@[simp] theorem fin3Equiv_apply {α : Type*} (v : Fin 3 → α) :
    fin3Equiv α v = (v 0, v 1, v 2) := rfl
@[simp] theorem fin3Equiv_symm_apply {α : Type*} (p : α × α × α) :
    (fin3Equiv α).symm p = ![p.1, p.2.1, p.2.2] := rfl
@[simp] theorem fin4Equiv_apply {α : Type*} (v : Fin 4 → α) :
    fin4Equiv α v = (v 0, v 1, v 2, v 3) := rfl
@[simp] theorem fin4Equiv_symm_apply {α : Type*} (p : α × α × α × α) :
    (fin4Equiv α).symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2] := rfl
@[simp] theorem fin5Equiv_apply {α : Type*} (v : Fin 5 → α) :
    fin5Equiv α v = (v 0, v 1, v 2, v 3, v 4) := rfl
@[simp] theorem fin5Equiv_symm_apply {α : Type*} (p : α × α × α × α × α) :
    (fin5Equiv α).symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] := rfl

theorem mem_posStrictPyramid_1_iff (v : Fin 2 → ℕ) :
    v ∈ PosStrictPyramid 1 ↔ 1 ≤ v 0 ∧ v 0 < v 1 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2 0⟩, fun ⟨h0, hlt⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;>
    fin_cases i <;> dsimp <;> omega
theorem mem_posStrictPyramid_2_iff (v : Fin 3 → ℕ) :
    v ∈ PosStrictPyramid 2 ↔ 1 ≤ v 0 ∧ 1 ≤ v 1 ∧ v 0 < v 2 ∧ v 1 < v 2 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h1 1, h2 0, h2 1⟩,
    fun ⟨h0, h1, l0, l1⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;> fin_cases i <;> dsimp <;> omega
theorem mem_posStrictPyramid_3_iff (v : Fin 4 → ℕ) :
    v ∈ PosStrictPyramid 3 ↔
      1 ≤ v 0 ∧ 1 ≤ v 1 ∧ 1 ≤ v 2 ∧ v 0 < v 3 ∧ v 1 < v 3 ∧ v 2 < v 3 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h1 1, h1 2, h2 0, h2 1, h2 2⟩,
    fun ⟨h0, h1, h2, l0, l1, l2⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;> fin_cases i <;> dsimp <;> omega
theorem mem_posStrictPyramid_4_iff (v : Fin 5 → ℕ) :
    v ∈ PosStrictPyramid 4 ↔ 1 ≤ v 0 ∧ 1 ≤ v 1 ∧ 1 ≤ v 2 ∧ 1 ≤ v 3 ∧
      v 0 < v 4 ∧ v 1 < v 4 ∧ v 2 < v 4 ∧ v 3 < v 4 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h1 1, h1 2, h1 3, h2 0, h2 1, h2 2, h2 3⟩,
    fun ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;>
    fin_cases i <;> dsimp <;> omega

theorem mem_posNonnegStrictPyramid_1_iff (v : Fin 2 → ℕ) :
    v ∈ PosNonnegStrictPyramid 1 ↔ v 0 < v 1 := by
  refine ⟨fun ⟨h, _⟩ ↦ h 0, fun h ↦ ⟨fun i ↦ by fin_cases i; exact h, ?_⟩⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h)
theorem mem_posNonnegStrictPyramid_2_iff (v : Fin 3 → ℕ) :
    v ∈ PosNonnegStrictPyramid 2 ↔ v 0 < v 2 ∧ v 1 < v 2 := by
  refine ⟨fun ⟨h, _⟩ ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h0)
theorem mem_posNonnegStrictPyramid_3_iff (v : Fin 4 → ℕ) :
    v ∈ PosNonnegStrictPyramid 3 ↔ v 0 < v 3 ∧ v 1 < v 3 ∧ v 2 < v 3 := by
  refine ⟨fun ⟨h, _⟩ ↦ ⟨h 0, h 1, h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h0)
theorem mem_posNonnegStrictPyramid_4_iff (v : Fin 5 → ℕ) :
    v ∈ PosNonnegStrictPyramid 4 ↔ v 0 < v 4 ∧ v 1 < v 4 ∧ v 2 < v 4 ∧ v 3 < v 4 := by
  refine ⟨fun ⟨h, _⟩ ↦ ⟨h 0, h 1, h 2, h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h0)

theorem mem_posLePyramid_1_iff (v : Fin 2 → ℕ) :
    v ∈ PosLePyramid 1 ↔ 1 ≤ v 0 ∧ v 0 ≤ v 1 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2 0⟩, fun ⟨h0, hle⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;>
    fin_cases i <;> dsimp <;> omega
theorem mem_posLePyramid_2_iff (v : Fin 3 → ℕ) :
    v ∈ PosLePyramid 2 ↔ 1 ≤ v 0 ∧ 1 ≤ v 1 ∧ v 0 ≤ v 2 ∧ v 1 ≤ v 2 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h1 1, h2 0, h2 1⟩,
    fun ⟨h0, h1, l0, l1⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;> fin_cases i <;> dsimp <;> omega
theorem mem_rightPyramidAll_1_iff (v : Fin 2 → ℤ) :
    v ∈ RightPyramidAll 1 ↔ |v 0| ≤ v 1 ∧ 1 ≤ v 1 := by simp [mem_rightPyramidAll_iff]
theorem mem_rightPyramidNonzero_1_iff (v : Fin 2 → ℤ) :
    v ∈ RightPyramidNonzero 1 ↔ 1 ≤ |v 0| ∧ |v 0| ≤ v 1 := by
  refine ⟨fun ⟨h, _⟩ ↦ h 0, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, le_trans h1 h2⟩⟩
  fin_cases i; exact ⟨h1, h2⟩
theorem mem_rightPyramidAll_2_iff (v : Fin 3 → ℤ) :
    v ∈ RightPyramidAll 2 ↔ |v 0| ≤ v 2 ∧ |v 1| ≤ v 2 ∧ 1 ≤ v 2 := by
  refine ⟨fun ⟨h, h2⟩ ↦ ⟨h 0, h 1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨fun i ↦ ?_, h2⟩⟩
  fin_cases i <;> assumption
theorem mem_rightPyramidNonzero_2_iff (v : Fin 3 → ℤ) :
    v ∈ RightPyramidNonzero 2 ↔ 1 ≤ |v 0| ∧ 1 ≤ |v 1| ∧ |v 0| ≤ v 2 ∧ |v 1| ≤ v 2 := by
  refine ⟨fun ⟨h, _⟩ ↦ ⟨(h 0).1, (h 1).1, (h 0).2, (h 1).2⟩,
    fun ⟨a0, a1, b0, b1⟩ ↦ ⟨fun i ↦ ?_, le_trans a0 b0⟩⟩
  fin_cases i <;> exact ⟨‹_›, ‹_›⟩

/-- Equivalence between `PosStrictPyramid 1` and pairs `(a, b) : ℕ × ℕ` with `1 ≤ a < b`. -/
def posStrict2DEquiv :
    {v : Fin 2 → ℕ // v ∈ PosStrictPyramid 1} ≃ {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2} :=
  (fin2Equiv ℕ).subtypeEquiv fun v ↦ by rw [mem_posStrictPyramid_1_iff]; simp
/-- Equivalence between `PosStrictPyramid 2` and triples `(a, b, c)` with `1 ≤ a, b < c`. -/
def posStrict3DEquiv :
    {v : Fin 3 → ℕ // v ∈ PosStrictPyramid 2} ≃
      {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2} :=
  (fin3Equiv ℕ).subtypeEquiv fun v ↦ by rw [mem_posStrictPyramid_2_iff]; simp
/-- Equivalence between `PosStrictPyramid 3` and 4-tuples `(a, b, c, d)` with `1 ≤ a, b, c < d`. -/
def posStrict4DEquiv :
    {v : Fin 4 → ℕ // v ∈ PosStrictPyramid 3} ≃
      {p : ℕ × ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧ p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧
          p.2.2.1 < p.2.2.2} :=
  (fin4Equiv ℕ).subtypeEquiv fun v ↦ by rw [mem_posStrictPyramid_3_iff]; simp
/-- Equivalence between `PosStrictPyramid 4` and 5-tuples `1 ≤ a, b, c, d < e`. -/
def posStrict5DEquiv :
    {v : Fin 5 → ℕ // v ∈ PosStrictPyramid 4} ≃
      {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧ 1 ≤ p.2.2.2.1 ∧
          p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2} :=
  (fin5Equiv ℕ).subtypeEquiv fun v ↦ by rw [mem_posStrictPyramid_4_iff]; simp
/-- Equivalence between `PosNonnegStrictPyramid 1` VPVs and coprime pairs `a < b`. -/
def posNonnegStrict2DVPVEquiv :
    {v : Fin 2 → ℕ // v ∈ PosNonnegStrictPyramid 1 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ // p.1 < p.2 ∧ Nat.Coprime p.1 p.2} :=
  (fin2Equiv ℕ).subtypeEquiv fun v ↦ by
    rw [mem_posNonnegStrictPyramid_1_iff, isNatVPV_fin2_iff]; simp
/-- Equivalence between `PosNonnegStrictPyramid 2` VPVs and coprime triples `a, b < c`. -/
def posNonnegStrict3DVPVEquiv :
    {v : Fin 3 → ℕ // v ∈ PosNonnegStrictPyramid 2 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ × ℕ // p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧ Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} :=
  (fin3Equiv ℕ).subtypeEquiv fun v ↦ by
    rw [mem_posNonnegStrictPyramid_2_iff, isNatVPV_fin3_iff]; simp [and_assoc]
/-- Equivalence between `PosNonnegStrictPyramid 3` VPVs and coprime 4-tuples `a, b, c < d`. -/
def posNonnegStrict4DVPVEquiv :
    {v : Fin 4 → ℕ // v ∈ PosNonnegStrictPyramid 3 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1} :=
  (fin4Equiv ℕ).subtypeEquiv fun v ↦ by
    rw [mem_posNonnegStrictPyramid_3_iff, isNatVPV_fin4_iff]; simp [and_assoc]
/-- Equivalence between `PosNonnegStrictPyramid 4` VPVs and coprime 5-tuples `a, b, c, d < e`. -/
def posNonnegStrict5DVPVEquiv :
    {v : Fin 5 → ℕ // v ∈ PosNonnegStrictPyramid 4 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1} :=
  (fin5Equiv ℕ).subtypeEquiv fun v ↦ by
    rw [mem_posNonnegStrictPyramid_4_iff, isNatVPV_fin5_iff]; simp [and_assoc]
/-- Equivalence between `PosLePyramid 1` VPVs and coprime pairs `(a, b)` with `1 ≤ a ≤ b`. -/
def posLe2DVPVEquiv :
    {v : Fin 2 → ℕ // v ∈ PosLePyramid 1 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} :=
  (fin2Equiv ℕ).subtypeEquiv fun v ↦ by
    rw [mem_posLePyramid_1_iff, isNatVPV_fin2_iff]; simp [and_assoc]
/-- Equivalence between `PosLePyramid 2` VPVs and coprime triples `1 ≤ a, b ≤ c`. -/
def posLe3DVPVEquiv :
    {v : Fin 3 → ℕ // v ∈ PosLePyramid 2 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} :=
  (fin3Equiv ℕ).subtypeEquiv fun v ↦ by
    rw [mem_posLePyramid_2_iff, isNatVPV_fin3_iff]; simp [and_assoc]

/-! ### 6. Fixed-Layer Finite Fibers and Euler Totient Layer Counts -/

/-- Embedding `Fin n → α` into `Fin (n + 1) → α` by appending a fixed last coordinate `k`. -/
def snocEmbedding {n : ℕ} {α : Type*} (k : α) : (Fin n → α) ↪ (Fin (n + 1) → α) where
  toFun f := Fin.snoc f k
  inj' _ _ h := by have := congrArg Fin.init h; simpa [Fin.init_snoc] using this
@[simp] theorem snocEmbedding_apply {n : ℕ} {α : Type*} (k : α) (f : Fin n → α) :
    snocEmbedding k f = Fin.snoc f k := rfl

private theorem mem_map_snocEmbedding {n : ℕ} {α : Type*}
    (s : Finset α) (k : α) (a : Fin (n + 1) → α) :
    a ∈ (Fintype.piFinset fun _ : Fin n ↦ s).map (snocEmbedding k) ↔
      (∀ i : Fin n, a i.castSucc ∈ s) ∧ a (Fin.last n) = k := by
  simp only [Finset.mem_map, Fintype.mem_piFinset, snocEmbedding_apply]
  refine ⟨fun ⟨f, hf, hfa⟩ ↦ ⟨fun i ↦ by rw [← hfa]; simpa using hf i, by rw [← hfa]; simp⟩,
    fun ⟨ha, hlast⟩ ↦ ⟨Fin.init a, fun i ↦ ha i, by rw [← hlast, Fin.snoc_init_self]⟩⟩

private theorem card_map_snocEmbedding {n : ℕ} {α : Type*} (s : Finset α) (k : α) :
    #((Fintype.piFinset fun _ : Fin n ↦ s).map (snocEmbedding k)) = (#s) ^ n := by
  rw [Finset.card_map, Fintype.piFinset, Finset.card_map, Finset.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Finite `a_n = k` layer of `PosLePyramid n`. -/
def posLeLayer (n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  if 1 ≤ k then (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 k).map (snocEmbedding k) else ∅
/-- Finite `a_n = k` layer of `PosNonnegStrictPyramid n`. -/
def posNonnegStrictLayer (n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  if 1 ≤ k then (Fintype.piFinset fun _ : Fin n ↦ Finset.range k).map (snocEmbedding k) else ∅
/-- Finite `a_n = k` layer of `PosStrictPyramid n`. -/
def posStrictLayer (n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  if 1 ≤ k then (Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 k).map (snocEmbedding k) else ∅

/-- Finite `a_n = k` layer of `RightPyramidAll n`. -/
def rightAllLayer (n k : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  if 1 ≤ k then
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).map
      (snocEmbedding (k : ℤ))
  else ∅

/-- Finite `a_n = k` layer of `RightPyramidNonzero n`. -/
def rightNonzeroLayer (n k : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  if 1 ≤ k then
    (Fintype.piFinset fun _ : Fin n ↦ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0).map
      (snocEmbedding (k : ℤ))
  else ∅

@[simp] theorem mem_posLeLayer {n k : ℕ} {a : Fin (n + 1) → ℕ} :
    a ∈ posLeLayer n k ↔ a ∈ PosLePyramid n ∧ a (Fin.last n) = k := by
  unfold posLeLayer; split_ifs with hk
  · rw [mem_map_snocEmbedding, mem_posLePyramid_iff]; simp only [Finset.mem_Icc]
    refine ⟨fun ⟨ha, hlast⟩ ↦ ⟨⟨fun i ↦ ?_, fun i ↦ hlast ▸ (ha i).2⟩, hlast⟩,
      fun ⟨⟨h1, hle⟩, hlast⟩ ↦ ⟨fun i ↦ ⟨h1 i.castSucc, hlast ▸ hle i⟩, hlast⟩⟩
    cases i using Fin.lastCases with | last => exact hlast ▸ hk | cast j => exact (ha j).1
  · simp only [Finset.notMem_empty, mem_posLePyramid_iff, false_iff, not_and]
    exact fun ha hlast ↦ hk (hlast ▸ ha.1 (Fin.last n))

@[simp] theorem mem_posNonnegStrictLayer {n k : ℕ} {a : Fin (n + 1) → ℕ} :
    a ∈ posNonnegStrictLayer n k ↔ a ∈ PosNonnegStrictPyramid n ∧ a (Fin.last n) = k := by
  unfold posNonnegStrictLayer; split_ifs with hk
  · rw [mem_map_snocEmbedding, mem_posNonnegStrictPyramid_iff]; simp only [Finset.mem_range]
    exact ⟨fun ⟨ha, hl⟩ ↦ ⟨⟨fun i ↦ hl ▸ ha i, hl ▸ hk⟩, hl⟩,
      fun ⟨⟨hlt, _⟩, hl⟩ ↦ ⟨fun i ↦ hl ▸ hlt i, hl⟩⟩
  · simp only [Finset.notMem_empty, mem_posNonnegStrictPyramid_iff, false_iff, not_and]
    exact fun ha hlast ↦ hk (hlast ▸ ha.2)

@[simp] theorem mem_posStrictLayer {n k : ℕ} {a : Fin (n + 1) → ℕ} :
    a ∈ posStrictLayer n k ↔ a ∈ PosStrictPyramid n ∧ a (Fin.last n) = k := by
  unfold posStrictLayer; split_ifs with hk
  · rw [mem_map_snocEmbedding, mem_posStrictPyramid_iff]; simp only [Finset.mem_Ico]
    refine ⟨fun ⟨ha, hlast⟩ ↦ ⟨⟨fun i ↦ ?_, fun i ↦ hlast ▸ (ha i).2⟩, hlast⟩,
      fun ⟨⟨h1, hlt⟩, hlast⟩ ↦ ⟨fun i ↦ ⟨h1 i.castSucc, hlast ▸ hlt i⟩, hlast⟩⟩
    cases i using Fin.lastCases with | last => exact hlast ▸ hk | cast j => exact (ha j).1
  · simp only [Finset.notMem_empty, mem_posStrictPyramid_iff, false_iff, not_and]
    exact fun ha hlast ↦ hk (hlast ▸ ha.1 (Fin.last n))

@[simp] theorem mem_rightAllLayer {n k : ℕ} {a : Fin (n + 1) → ℤ} :
    a ∈ rightAllLayer n k ↔ a ∈ RightPyramidAll n ∧ a (Fin.last n) = (k : ℤ) := by
  unfold rightAllLayer; split_ifs with hk
  · rw [mem_map_snocEmbedding, mem_rightPyramidAll_iff]; simp only [Finset.mem_Icc, ← abs_le]
    exact ⟨fun ⟨ha, hl⟩ ↦ ⟨⟨fun i ↦ hl ▸ ha i, by rw [hl]; exact_mod_cast hk⟩, hl⟩,
      fun ⟨⟨hle, _⟩, hl⟩ ↦ ⟨fun i ↦ hl ▸ hle i, hl⟩⟩
  · simp only [Finset.notMem_empty, mem_rightPyramidAll_iff, false_iff, not_and]
    exact fun ha hl ↦ hk (by exact_mod_cast (hl ▸ ha.2 : (1 : ℤ) ≤ (k : ℤ)))

@[simp] theorem mem_rightNonzeroLayer {n k : ℕ} {a : Fin (n + 1) → ℤ} :
    a ∈ rightNonzeroLayer n k ↔ a ∈ RightPyramidNonzero n ∧ a (Fin.last n) = (k : ℤ) := by
  unfold rightNonzeroLayer; split_ifs with hk
  · rw [mem_map_snocEmbedding, mem_rightPyramidNonzero_iff]
    simp only [Finset.mem_erase, Finset.mem_Icc, ← abs_le]
    refine ⟨fun ⟨ha, hl⟩ ↦ ⟨⟨fun i ↦ ⟨Int.one_le_abs (ha i).1, hl ▸ (ha i).2⟩,
        by rw [hl]; exact_mod_cast hk⟩, hl⟩,
      fun ⟨⟨hle, _⟩, hl⟩ ↦ ⟨fun i ↦ ⟨abs_pos.mp (by have := (hle i).1; omega), hl ▸ (hle i).2⟩,
        hl⟩⟩
  · simp only [Finset.notMem_empty, mem_rightPyramidNonzero_iff, false_iff, not_and]
    exact fun ha hl ↦ hk (by exact_mod_cast (hl ▸ ha.2 : (1 : ℤ) ≤ (k : ℤ)))

theorem card_posLeLayer (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : #(posLeLayer n k) = k ^ n := by
  rw [posLeLayer, ite_eq_left hk, card_map_snocEmbedding, Nat.card_Icc]; simp
theorem card_posLeLayer_zero (n : ℕ) : #(posLeLayer n 0) = 0 := by simp [posLeLayer]
theorem card_posNonnegStrictLayer (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(posNonnegStrictLayer n k) = k ^ n := by
  rw [posNonnegStrictLayer, ite_eq_left hk, card_map_snocEmbedding, Finset.card_range]
theorem card_posNonnegStrictLayer_zero (n : ℕ) : #(posNonnegStrictLayer n 0) = 0 := by
  simp [posNonnegStrictLayer]
theorem card_posStrictLayer (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(posStrictLayer n k) = (k - 1) ^ n := by
  rw [posStrictLayer, ite_eq_left hk, card_map_snocEmbedding, Nat.card_Ico]
theorem card_posStrictLayer_zero (n : ℕ) : #(posStrictLayer n 0) = 0 := by simp [posStrictLayer]
theorem card_rightAllLayer (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(rightAllLayer n k) = (2 * k + 1) ^ n := by
  rw [rightAllLayer, ite_eq_left hk, card_map_snocEmbedding, Int.card_Icc]; congr 1; omega
theorem card_rightAllLayer_zero (n : ℕ) : #(rightAllLayer n 0) = 0 := by simp [rightAllLayer]
theorem card_rightNonzeroLayer (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(rightNonzeroLayer n k) = (2 * k) ^ n := by
  rw [rightNonzeroLayer, ite_eq_left hk, card_map_snocEmbedding,
    Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega), Int.card_Icc]
  congr 1; omega
theorem card_rightNonzeroLayer_zero (n : ℕ) : #(rightNonzeroLayer n 0) = 0 := by
  simp [rightNonzeroLayer]

theorem ncard_posLe_fiber (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {a : Fin (n + 1) → ℕ | a ∈ PosLePyramid n ∧ a (Fin.last n) = k}.ncard = k ^ n := by
  have hs : {a | a ∈ PosLePyramid n ∧ a (Fin.last n) = k} = (posLeLayer n k : Set _) := by ext; simp
  rw [hs, Set.ncard_coe_finset, card_posLeLayer n hk]
theorem ncard_posNonnegStrict_fiber (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {a : Fin (n + 1) → ℕ | a ∈ PosNonnegStrictPyramid n ∧ a (Fin.last n) = k}.ncard = k ^ n := by
  have hs : {a | a ∈ PosNonnegStrictPyramid n ∧ a (Fin.last n) = k} =
      (posNonnegStrictLayer n k : Set _) := by ext; simp
  rw [hs, Set.ncard_coe_finset, card_posNonnegStrictLayer n hk]
theorem ncard_posStrict_fiber (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {a : Fin (n + 1) → ℕ | a ∈ PosStrictPyramid n ∧ a (Fin.last n) = k}.ncard = (k - 1) ^ n := by
  have hs : {a | a ∈ PosStrictPyramid n ∧ a (Fin.last n) = k} = (posStrictLayer n k : Set _) := by
    ext; simp
  rw [hs, Set.ncard_coe_finset, card_posStrictLayer n hk]
theorem ncard_rightAll_fiber (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {a : Fin (n + 1) → ℤ | a ∈ RightPyramidAll n ∧ a (Fin.last n) = (k : ℤ)}.ncard =
      (2 * k + 1) ^ n := by
  have hs : {a | a ∈ RightPyramidAll n ∧ a (Fin.last n) = (k : ℤ)} =
      (rightAllLayer n k : Set _) := by ext; simp
  rw [hs, Set.ncard_coe_finset, card_rightAllLayer n hk]
theorem ncard_rightNonzero_fiber (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {a : Fin (n + 1) → ℤ | a ∈ RightPyramidNonzero n ∧ a (Fin.last n) = (k : ℤ)}.ncard =
      (2 * k) ^ n := by
  have hs : {a | a ∈ RightPyramidNonzero n ∧ a (Fin.last n) = (k : ℤ)} =
      (rightNonzeroLayer n k : Set _) := by ext; simp
  rw [hs, Set.ncard_coe_finset, card_rightNonzeroLayer n hk]

/-! #### 2D Euler Totient Layer Counts -/

private theorem card_range_coprime (k : ℕ) :
    #{j ∈ Finset.range k | j.Coprime k} = Nat.totient k := by
  rw [Nat.totient_eq_card_coprime]; congr 1; ext j; simp [Nat.coprime_comm]

theorem card_Icc_one_coprime (k : ℕ) :
    #{j ∈ Finset.Icc 1 k | j.Coprime k} = Nat.totient k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have : k = 0 := by omega
    subst this; simp
  · decide
  · rw [← card_range_coprime k]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨_, hjk⟩, hc⟩ ↦ ⟨lt_of_le_of_ne hjk (by rintro rfl; simp at hc; omega), hc⟩,
      fun ⟨hjk, hc⟩ ↦ ⟨⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)),
        hjk.le⟩, hc⟩⟩

theorem card_Ico_one_coprime {k : ℕ} (hk : 2 ≤ k) :
    #{j ∈ Finset.Ico 1 k | j.Coprime k} = Nat.totient k := by
  rw [← card_Icc_one_coprime k]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, hlt⟩, hc⟩ ↦ ⟨⟨h1, hlt.le⟩, hc⟩,
    fun ⟨⟨h1, hle⟩, hc⟩ ↦ ⟨⟨h1, lt_of_le_of_ne hle (by rintro rfl; simp at hc; omega)⟩, hc⟩⟩

theorem card_Icc_neg_erase_zero_coprime (k : ℕ) :
    #{j ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 | Int.gcd j k = 1} = 2 * Nat.totient k := by
  let posSet := ({m ∈ Finset.Icc 1 k | m.Coprime k}).image (fun m : ℕ ↦ (m : ℤ))
  let negSet := ({m ∈ Finset.Icc 1 k | m.Coprime k}).image (fun m : ℕ ↦ -(m : ℤ))
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [posSet, negSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    obtain ⟨m, ⟨hm1, _⟩, rfl⟩ := hx1; obtain ⟨m', ⟨hm'1, _⟩, hmm'⟩ := hx2; omega
  have hunion : {j ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 | Int.gcd j k = 1} =
      posSet ∪ negSet := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
      posSet, negSet, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj0, hlo, hhi⟩, hgcd⟩
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hgcd
      rcases lt_trichotomy j 0 with hjneg | rfl | hjpos
      · right; exact ⟨j.natAbs, ⟨⟨by omega, by omega⟩, hgcd⟩, by omega⟩
      · exact False.elim (hj0 rfl)
      · left; exact ⟨j.natAbs, ⟨⟨by omega, by omega⟩, hgcd⟩, by omega⟩
    · rintro (⟨m, ⟨⟨hm1, hmk⟩, hc⟩, rfl⟩ | ⟨m, ⟨⟨hm1, hmk⟩, hc⟩, rfl⟩) <;>
        exact ⟨⟨by omega, by omega, by omega⟩, by simpa [Int.gcd_eq_natAbs] using hc⟩
  have hpos : #posSet = Nat.totient k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, card_Icc_one_coprime]
  have hneg : #negSet = Nat.totient k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)),
      card_Icc_one_coprime]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hpos, hneg, two_mul]

private theorem card_Icc_neg_coprime_one :
    #{j ∈ Finset.Icc (-1 : ℤ) 1 | Int.gcd j 1 = 1} = 3 := by decide

theorem card_Icc_neg_coprime_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    #{j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) | Int.gcd j k = 1} = 2 * Nat.totient k := by
  rw [← card_Icc_neg_erase_zero_coprime k]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hlo, hhi⟩, hgcd⟩ ↦ ⟨⟨fun hj0 ↦ ?_, hlo, hhi⟩, hgcd⟩,
    fun ⟨⟨_, hlo, hhi⟩, hgcd⟩ ↦ ⟨⟨hlo, hhi⟩, hgcd⟩⟩
  rw [hj0, Int.gcd_zero_left, Int.natAbs_natCast] at hgcd
  exact absurd hgcd (Nat.ne_of_gt (lt_of_lt_of_le Nat.one_lt_two hk))

private theorem card_layer_one_vpv_nat {k : ℕ} (s : Finset ℕ) :
    #{a ∈ (Fintype.piFinset fun _ : Fin 1 ↦ s).map (snocEmbedding k) | IsNatVPV a} =
      #{j ∈ s | j.Coprime k} := by
  refine Finset.card_bij (fun a _ ↦ a 0) ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter, mem_map_snocEmbedding] at ha
    have hlast : a 1 = k := ha.1.2
    have hvpv := ha.2; rw [isNatVPV_fin2_iff, hlast] at hvpv
    exact Finset.mem_filter.mpr ⟨ha.1.1 0, hvpv⟩
  · intro a ha b hb hab; rw [Finset.mem_filter, mem_map_snocEmbedding] at ha hb
    ext i; fin_cases i
    · exact hab
    · exact ha.1.2.trans hb.1.2.symm
  · intro j hj; rw [Finset.mem_filter] at hj
    refine ⟨![j, k], ?_, rfl⟩; rw [Finset.mem_filter, mem_map_snocEmbedding]
    exact ⟨⟨fun i ↦ by fin_cases i; exact hj.1, rfl⟩, by simpa [isNatVPV_fin2_iff] using hj.2⟩

private theorem card_layer_one_vpv_int {k : ℕ} (s : Finset ℤ) :
    #{a ∈ (Fintype.piFinset fun _ : Fin 1 ↦ s).map (snocEmbedding (k : ℤ)) | IsVPV a} =
      #{j ∈ s | Int.gcd j k = 1} := by
  refine Finset.card_bij (fun a _ ↦ a 0) ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter, mem_map_snocEmbedding] at ha
    have hlast : a 1 = (k : ℤ) := ha.1.2
    have hvpv := ha.2; rw [isVPV_fin2_iff, hlast, Int.natAbs_natCast] at hvpv
    rw [Finset.mem_filter, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact ⟨ha.1.1 0, hvpv⟩
  · intro a ha b hb hab; rw [Finset.mem_filter, mem_map_snocEmbedding] at ha hb
    ext i; fin_cases i
    · exact hab
    · exact ha.1.2.trans hb.1.2.symm
  · intro j hj; rw [Finset.mem_filter] at hj
    refine ⟨![j, (k : ℤ)], ?_, rfl⟩; rw [Finset.mem_filter, mem_map_snocEmbedding]
    exact ⟨⟨fun i ↦ by fin_cases i; exact hj.1, rfl⟩,
      by rw [isVPV_fin2_iff]; simpa [Nat.Coprime, Int.gcd_eq_natAbs] using hj.2⟩

theorem card_posLeLayer_one_vpv (k : ℕ) :
    #{a ∈ posLeLayer 1 k | IsNatVPV a} = Nat.totient k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [posLeLayer]
  · unfold posLeLayer
    rw [ite_eq_left (Nat.succ_le_of_lt hk), card_layer_one_vpv_nat, card_Icc_one_coprime]
theorem card_posNonnegStrictLayer_one_vpv (k : ℕ) :
    #{a ∈ posNonnegStrictLayer 1 k | IsNatVPV a} = Nat.totient k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [posNonnegStrictLayer]
  · unfold posNonnegStrictLayer
    rw [ite_eq_left (Nat.succ_le_of_lt hk), card_layer_one_vpv_nat, card_range_coprime]
theorem card_posStrictLayer_one_vpv (k : ℕ) :
    #{a ∈ posStrictLayer 1 k | IsNatVPV a} = if k = 1 then 0 else Nat.totient k := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have : k = 0 := by omega
    subst this; simp [posStrictLayer]
  · simp [posStrictLayer]
  · unfold posStrictLayer
    rw [ite_eq_left (by omega : 1 ≤ k), card_layer_one_vpv_nat, card_Ico_one_coprime hk2,
      ite_eq_right (by omega)]
theorem card_rightAllLayer_one_vpv_one : #{a ∈ rightAllLayer 1 1 | IsVPV a} = 3 := by
  unfold rightAllLayer; rw [ite_eq_left le_rfl, card_layer_one_vpv_int, Nat.cast_one]
  exact card_Icc_neg_coprime_one
theorem card_rightAllLayer_one_vpv_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    #{a ∈ rightAllLayer 1 k | IsVPV a} = 2 * Nat.totient k := by
  unfold rightAllLayer; rw [ite_eq_left (by omega : 1 ≤ k), card_layer_one_vpv_int]
  exact card_Icc_neg_coprime_of_two_le hk
theorem card_rightNonzeroLayer_one_vpv (k : ℕ) :
    #{a ∈ rightNonzeroLayer 1 k | IsVPV a} = 2 * Nat.totient k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [rightNonzeroLayer]
  · unfold rightNonzeroLayer
    rw [ite_eq_left (Nat.succ_le_of_lt hk), card_layer_one_vpv_int,
      card_Icc_neg_erase_zero_coprime]

end Papers.arxiv_2309_16094

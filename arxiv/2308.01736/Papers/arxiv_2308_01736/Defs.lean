module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calum Robson, "Self-Dual Maxwell Fields
   from Clifford Analysis", arXiv:2308.01736, https://arxiv.org/abs/2308.01736, DOI:
   https://doi.org/10.1007/s00006-024-01368-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Projection
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Geometric Algebra Grading, Inner/Outer Products, and Pseudoscalar Duality

Foundational Geometric Algebra carriers and algebraic operators for C. J. Robson, *Self-Dual
Maxwell Fields from Clifford Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras*
(2025) 35:7):

1. **Multivector grading and parity projections**: `K`-linear grade-`k` subspaces
   `gradeSubmodule` and projections `gradeProj` (`⟨X⟩ₖ`), even/odd
   projections `evenPart` and `oddPart`, and orthogonal-basis grade
   decompositions.
2. **Inner (`·`) and outer (`∧`) products**: general blade dot/wedge operators
   `bladeDot` and `bladeWedge`, left 1-vector inner and outer
   product operators `vecDot` (`m · X`) and `vecWedge` (`m ∧ X`),
   fundamental decomposition `ι Q m * X = vecDot Q m X + vecWedge Q m X`, sharp two-vector
   anticommutator/commutator formulas, and nilpotence `m ∧ (m ∧ X) = 0`, `m · (m · X) = 0`.
3. **Pseudoscalar duality exchange**: unit pseudoscalar `pseudoscalarUnit` and
   right-inverse duality equivalence `cliffordDual` (`X ↦ X * I⁻¹`), mapping grade
   `k` to grade `n - k` and universally exchanging inner and outer products:
   `m · (X * I⁻¹) = (m ∧ X) * I⁻¹` and `m ∧ (X * I⁻¹) = (m · X) * I⁻¹`.
4. **Signature `(p, q)` generators and pseudoscalar**: standard and reciprocal generators
   `stdVec`, `recipVec`, `stdRecipVec`,
   pseudoscalar `realPseudoscalar` (`I`), inverse
   `realPseudoscalarInv` (`I⁻¹`), and duality `realDual`.

## Main declarations

- `gradeSubmodule`, `gradeProj`, `evenPart`,
  `oddPart`
- `bladeDot`, `bladeWedge`, `vecDot`,
  `vecWedge`, `ι_mul_eq_vecDot_add_vecWedge`
- `pseudoscalarUnit`, `cliffordDual`,
  `vecDot_cliffordDual`, `vecWedge_cliffordDual`
- `stdVec`, `recipVec`, `stdRecipVec`,
  `realPseudoscalar`, `realPseudoscalarInv`,
  `realDual`

## Source correspondence

- `CliffordMaxwell.tex`:
  - Section 1.1 (lines 184–222): `gradeSubmodule`, `gradeProj`, `evenPart`, `oddPart`, `bladeDot`,
    `bladeWedge`, `vecDot`, `vecWedge`, `cliffordDual`, `realPseudoscalar`, `realDual`.

## Formalization Notes

- Section 1.1, lines 186 and 199–200: generator anticommutation and 1-vector inner/outer products
  are printed as `eᵢ eⱼ - eⱼ eᵢ = ηᵢⱼ` and `a · b = a ∧ b = ab - ba`; the sharp identities
  `a · b = (1/2)(ab + ba)` and `a ∧ b = (1/2)(ab - ba)` are proved in
  `vecDot_ι_eq_half_anticommutator` and `vecWedge_ι_eq_half_commutator`.
- Section 1.1, lines 208–209: pseudoscalar duality is printed without swapping `∧` and `·`;
  `vecDot_cliffordDual` and `vecWedge_cliffordDual` prove `a · (X I⁻¹) = (a ∧ X) I⁻¹` and
  `a ∧ (X I⁻¹) = (a · X) I⁻¹`.
-/

public section

noncomputable section

open scoped symmDiff

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. Linear Grading and Parity Projections on `CliffordAlgebra Q` -/

section Grading

variable {K M : Type*} [CommRing K] [Invertible (2 : K)] [AddCommGroup M] [Module K M]
  (Q : QuadraticForm K M)

/-- The `K`-linear grade-`k` blade subspace of `CliffordAlgebra Q`, defined as the image of the
`k`-th exterior power `⋀[K]^k M` under `(CliffordAlgebra.equivExterior Q).symm`. -/
def gradeSubmodule (k : ℕ) : Submodule K (CliffordAlgebra Q) :=
  (⋀[K]^k M).map (equivExterior Q).symm.toLinearMap

/-- Defining formula for `gradeSubmodule`. -/
theorem gradeSubmodule_def (k : ℕ) :
    gradeSubmodule Q k = (⋀[K]^k M).map (equivExterior Q).symm.toLinearMap := by rfl

/-- The `K`-linear grade-`k` extraction operator `⟨X⟩ₖ` on `CliffordAlgebra Q`. -/
def gradeProj (k : ℕ) : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
  (equivExterior Q).symm.toLinearMap ∘ₗ
    (⋀[K]^k M).subtype ∘ₗ
    TauCeti.exteriorPower.proj K M k ∘ₗ
    (equivExterior Q).toLinearMap

/-- Defining formula for `gradeProj`. -/
theorem gradeProj_def (k : ℕ) :
    gradeProj Q k =
      (equivExterior Q).symm.toLinearMap ∘ₗ
        (⋀[K]^k M).subtype ∘ₗ
        TauCeti.exteriorPower.proj K M k ∘ₗ
        (equivExterior Q).toLinearMap := by rfl

variable {Q}

theorem equivExterior_gradeProj (k : ℕ) (x : CliffordAlgebra Q) :
    equivExterior Q (gradeProj Q k x) =
      (TauCeti.exteriorPower.proj K M k (equivExterior Q x) : ExteriorAlgebra K M) := by
  rw [gradeProj_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, (equivExterior Q).apply_symm_apply,
    Submodule.subtype_apply]

theorem mem_gradeSubmodule_iff_equivExterior {k : ℕ} {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q k ↔ equivExterior Q x ∈ ⋀[K]^k M := by
  rw [gradeSubmodule_def, Submodule.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨equivExterior Q x, hx, ?_⟩⟩
  · rw [← hyx, LinearEquiv.coe_coe, (equivExterior Q).apply_symm_apply]
    exact hy
  · rw [LinearEquiv.coe_coe, (equivExterior Q).symm_apply_apply]

@[simp]
theorem gradeProj_mem_gradeSubmodule (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k x ∈ gradeSubmodule Q k := by
  rw [mem_gradeSubmodule_iff_equivExterior, equivExterior_gradeProj]
  exact (TauCeti.exteriorPower.proj K M k (equivExterior Q x)).2

/-- On an element already homogeneous of grade `k`, `gradeProj Q k` acts as the identity. -/
theorem gradeProj_eq_self_of_mem {k : ℕ} {x : CliffordAlgebra Q} (hx : x ∈ gradeSubmodule Q k) :
    gradeProj Q k x = x := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj,
    TauCeti.exteriorPower.coe_proj_of_mem (mem_gradeSubmodule_iff_equivExterior.mp hx),
    ite_eq_left rfl]

/-- On an element homogeneous of grade `j ≠ k`, `gradeProj Q k` vanishes. -/
theorem gradeProj_eq_zero_of_mem {k j : ℕ} (hkj : k ≠ j) {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q j) : gradeProj Q k x = 0 := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, map_zero,
    TauCeti.exteriorPower.coe_proj_of_mem (mem_gradeSubmodule_iff_equivExterior.mp hx),
    ite_eq_right hkj.symm]

/-- A multivector lies in `gradeSubmodule Q k` if and only if it equals its grade-`k` projection. -/
theorem mem_gradeSubmodule_iff {k : ℕ} {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q k ↔ gradeProj Q k x = x :=
  ⟨gradeProj_eq_self_of_mem, fun h ↦ h ▸ gradeProj_mem_gradeSubmodule k x⟩

@[simp]
theorem gradeProj_gradeProj (k j : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (gradeProj Q j x) = if j = k then gradeProj Q j x else 0 := by
  split_ifs with hjk
  · subst hjk; exact gradeProj_eq_self_of_mem (gradeProj_mem_gradeSubmodule j x)
  · exact gradeProj_eq_zero_of_mem (Ne.symm hjk) (gradeProj_mem_gradeSubmodule j x)

/-- Two multivectors are equal whenever all of their grade projections coincide. -/
theorem ext_gradeProj {x y : CliffordAlgebra Q}
    (h : ∀ k : ℕ, gradeProj Q k x = gradeProj Q k y) : x = y := by
  apply (equivExterior Q).injective
  apply (DirectSum.decomposeLinearEquiv (fun k ↦ ⋀[K]^k M)).injective
  ext k
  have hk := congrArg (equivExterior Q) (h k)
  rw [equivExterior_gradeProj, equivExterior_gradeProj, TauCeti.exteriorPower.proj_apply,
    TauCeti.exteriorPower.proj_apply] at hk
  exact hk

/-- A multivector vanishes if and only if every grade projection vanishes. -/
theorem eq_zero_iff_forall_gradeProj_eq_zero {x : CliffordAlgebra Q} :
    x = 0 ↔ ∀ k : ℕ, gradeProj Q k x = 0 :=
  ⟨fun hx k ↦ by simp [hx], fun h ↦ ext_gradeProj fun k ↦ by simp [h k]⟩

/-- Scalars have grade `0`. -/
theorem algebraMap_mem_gradeSubmodule_zero (r : K) :
    algebraMap K (CliffordAlgebra Q) r ∈ gradeSubmodule Q 0 := by
  rw [mem_gradeSubmodule_iff_equivExterior, equivExterior_algebraMap]
  change algebraMap K (ExteriorAlgebra K M) r ∈ (LinearMap.range (ExteriorAlgebra.ι K)) ^ 0
  rw [pow_zero]
  exact Submodule.mem_one.mpr ⟨r, rfl⟩

/-- An element has grade `0` if and only if it is in the image of `algebraMap`. -/
theorem mem_gradeSubmodule_zero_iff {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q 0 ↔ ∃ r : K, algebraMap K (CliffordAlgebra Q) r = x := by
  rw [mem_gradeSubmodule_iff_equivExterior]
  change equivExterior Q x ∈ (LinearMap.range (ExteriorAlgebra.ι K)) ^ 0 ↔ _
  rw [pow_zero, Submodule.mem_one]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, (equivExterior Q).injective ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, by rw [← hr, equivExterior_algebraMap]⟩⟩
  rw [equivExterior_algebraMap]
  exact hr

@[simp]
theorem gradeProj_zero_algebraMap (r : K) :
    gradeProj Q 0 (algebraMap K (CliffordAlgebra Q) r) = algebraMap K (CliffordAlgebra Q) r :=
  gradeProj_eq_self_of_mem (algebraMap_mem_gradeSubmodule_zero r)

@[simp]
theorem gradeProj_succ_algebraMap (k : ℕ) (r : K) :
    gradeProj Q (k + 1) (algebraMap K (CliffordAlgebra Q) r) = 0 :=
  gradeProj_eq_zero_of_mem (Nat.succ_ne_zero k) (algebraMap_mem_gradeSubmodule_zero r)

/-- Vectors `ι Q m` have grade `1`. -/
theorem ι_mem_gradeSubmodule_one (m : M) : ι Q m ∈ gradeSubmodule Q 1 := by
  rw [mem_gradeSubmodule_iff_equivExterior, equivExterior_ι]
  exact TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m

/-- An element has grade `1` if and only if it is a 1-vector `ι Q m`. -/
theorem mem_gradeSubmodule_one_iff {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q 1 ↔ ∃ m : M, ι Q m = x := by
  rw [mem_gradeSubmodule_iff_equivExterior]
  refine ⟨fun hx ↦ ⟨ExteriorAlgebra.ιInv (equivExterior Q x), (equivExterior Q).injective ?_⟩,
    fun ⟨m, hm⟩ ↦ hm ▸ equivExterior_ι Q m ▸ TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m⟩
  rw [equivExterior_ι]
  exact TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hx

@[simp]
theorem gradeProj_one_ι (m : M) : gradeProj Q 1 (ι Q m) = ι Q m :=
  gradeProj_eq_self_of_mem (ι_mem_gradeSubmodule_one m)

theorem gradeProj_ι_of_ne_one {k : ℕ} (hk : k ≠ 1) (m : M) : gradeProj Q k (ι Q m) = 0 :=
  gradeProj_eq_zero_of_mem hk (ι_mem_gradeSubmodule_one m)

/-- Grade involution multiplies any element of `gradeSubmodule Q k` by `(-1) ^ k`. -/
theorem involute_eq_of_mem_gradeSubmodule {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) : involute x = (-1 : K) ^ k • x := by
  apply (equivExterior Q).injective
  rw [equivExterior_involute, map_smul,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
      (mem_gradeSubmodule_iff_equivExterior.mp hx)]

/-- Even-grade blades lie in the even subalgebra `evenOdd Q 0`. -/
theorem gradeSubmodule_le_evenOdd_zero {k : ℕ} (hk : Even k) :
    gradeSubmodule Q k ≤ evenOdd Q 0 := by
  intro x hx
  rw [← involute_eq_self_iff, involute_eq_of_mem_gradeSubmodule hx, hk.neg_one_pow, one_smul]

/-- Odd-grade blades lie in the odd subspace `evenOdd Q 1`. -/
theorem gradeSubmodule_le_evenOdd_one {k : ℕ} (hk : Odd k) :
    gradeSubmodule Q k ≤ evenOdd Q 1 := by
  intro x hx
  rw [← involute_eq_neg_iff, involute_eq_of_mem_gradeSubmodule hx, hk.neg_one_pow, neg_one_smul]

omit [Invertible (2 : K)] in
private lemma coe_proj_involute_exterior (k : ℕ) (y : ExteriorAlgebra K M) :
    (TauCeti.exteriorPower.proj K M k (involute (Q := 0) y) : ExteriorAlgebra K M) =
      (-1 : K) ^ k • (TauCeti.exteriorPower.proj K M k y : ExteriorAlgebra K M) := by
  induction y using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i M) with
  | zero => simp
  | homogeneous hy =>
    rename_i i
    rw [TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hy.2, map_smul, Submodule.coe_smul,
      TauCeti.exteriorPower.coe_proj_of_mem hy.2]
    split_ifs with hik
    · subst hik; rfl
    · simp
  | add a b iha ihb =>
    rw [map_add, map_add, Submodule.coe_add, iha, ihb, map_add, Submodule.coe_add, smul_add]

@[simp]
theorem gradeProj_involute (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (involute x) = (-1 : K) ^ k • gradeProj Q k x := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, equivExterior_involute, map_smul, equivExterior_gradeProj]
  exact coe_proj_involute_exterior k (equivExterior Q x)

theorem gradeProj_eq_zero_of_mem_evenOdd_zero {k : ℕ} (hk : Odd k) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 0) : gradeProj Q k x = 0 := by
  have h := gradeProj_involute k x
  rw [involute_eq_of_mem_even hx, hk.neg_one_pow, neg_one_smul] at h
  have h2 : (2 : K) • gradeProj Q k x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (isUnit_of_invertible (2 : K)).smul_eq_zero.mp h2

theorem gradeProj_eq_zero_of_mem_evenOdd_one {k : ℕ} (hk : Even k) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 1) : gradeProj Q k x = 0 := by
  have h := gradeProj_involute k x
  rw [involute_eq_of_mem_odd hx, map_neg, hk.neg_one_pow, one_smul] at h
  have h2 : (2 : K) • gradeProj Q k x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr h
  exact (isUnit_of_invertible (2 : K)).smul_eq_zero.mp h2

variable (Q) in
/-- Linear projection onto the even subalgebra `evenOdd Q 0`. -/
def evenPart : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
  ⅟(2 : K) • (LinearMap.id + involute.toLinearMap)

variable (Q) in
/-- Defining formula for `evenPart`. -/
theorem evenPart_def :
    evenPart Q = ⅟(2 : K) • (LinearMap.id + involute.toLinearMap) := by rfl

variable (Q) in
/-- Linear projection onto the odd subspace `evenOdd Q 1`. -/
def oddPart : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
  ⅟(2 : K) • (LinearMap.id - involute.toLinearMap)

variable (Q) in
/-- Defining formula for `oddPart`. -/
theorem oddPart_def :
    oddPart Q = ⅟(2 : K) • (LinearMap.id - involute.toLinearMap) := by rfl

@[simp]
theorem evenPart_add_oddPart (x : CliffordAlgebra Q) : evenPart Q x + oddPart Q x = x := by
  rw [evenPart_def, oddPart_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, ← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul,
    invOf_mul_self, one_smul]

@[simp]
theorem evenPart_mem_evenOdd_zero (x : CliffordAlgebra Q) : evenPart Q x ∈ evenOdd Q 0 := by
  rw [← involute_eq_self_iff, evenPart_def]
  simp [add_comm]

@[simp]
theorem oddPart_mem_evenOdd_one (x : CliffordAlgebra Q) : oddPart Q x ∈ evenOdd Q 1 := by
  rw [← involute_eq_neg_iff, oddPart_def]
  simp [sub_eq_add_neg, add_comm]

theorem evenPart_eq_self_of_mem {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    evenPart Q x = x := by
  rw [evenPart_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, involute_eq_of_mem_even hx, ← two_smul K x, smul_smul,
    invOf_mul_self, one_smul]

theorem oddPart_eq_self_of_mem {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    oddPart Q x = x := by
  rw [oddPart_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, involute_eq_of_mem_odd hx, sub_neg_eq_add, ← two_smul K x,
    smul_smul, invOf_mul_self, one_smul]

@[simp]
theorem gradeProj_evenPart (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (evenPart Q x) = if Even k then gradeProj Q k x else 0 := by
  rw [evenPart_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, map_smul, map_add, gradeProj_involute]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left hk, hk.neg_one_pow, one_smul, ← two_smul K (gradeProj Q k x), smul_smul,
      invOf_mul_self, one_smul]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hk), hk.neg_one_pow, neg_one_smul, add_neg_cancel,
      smul_zero]

@[simp]
theorem gradeProj_oddPart (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (oddPart Q x) = if Odd k then gradeProj Q k x else 0 := by
  rw [oddPart_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sub, gradeProj_involute]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk), hk.neg_one_pow, one_smul, sub_self, smul_zero]
  · rw [ite_eq_left hk, hk.neg_one_pow, neg_one_smul, sub_neg_eq_add,
      ← two_smul K (gradeProj Q k x), smul_smul, invOf_mul_self, one_smul]

section OrthogonalBasis

variable {I : Type*} [LinearOrder I] {b : Module.Basis I K M}

omit [Invertible (2 : K)] in
private lemma exteriorBasis_mem_exteriorPower (b : Module.Basis I K M) (s : Finset I) :
    b.ExteriorAlgebra s ∈ ⋀[K]^s.card M := by
  induction s using Finset.induction_on_min with
  | empty =>
    rw [Finset.card_empty, b.exteriorAlgebra_eq_prod_map_sort]
    simp only [Finset.sort_empty, List.map_nil, List.prod_nil]
    change (1 : ExteriorAlgebra K M) ∈ (LinearMap.range (ExteriorAlgebra.ι K)) ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem has, b.exteriorAlgebra_eq_prod_map_sort,
      Finset.sort_insert _ (fun x hx ↦ (ha x hx).le) has, List.map_cons, List.map_cons,
      List.prod_cons, ← b.exteriorAlgebra_eq_prod_map_sort]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (b a) ih

/-- Every basis blade `basis Q b s` has grade `s.card`. -/
theorem basis_mem_gradeSubmodule (s : Finset I) :
    basis Q b s ∈ gradeSubmodule Q s.card := by
  rw [mem_gradeSubmodule_iff_equivExterior, basis_apply, LinearEquiv.apply_symm_apply]
  exact exteriorBasis_mem_exteriorPower b s

theorem gradeProj_basis (k : ℕ) (s : Finset I) :
    gradeProj Q k (basis Q b s) = if s.card = k then basis Q b s else 0 := by
  split_ifs with hsk
  · subst hsk; exact gradeProj_eq_self_of_mem (basis_mem_gradeSubmodule s)
  · exact gradeProj_eq_zero_of_mem (Ne.symm hsk) (basis_mem_gradeSubmodule s)

/-- On a finite-rank module with basis `b : Module.Basis I K M`, every grade above `Fintype.card I`
vanishes. -/
theorem gradeProj_eq_zero_of_card_lt [Fintype I] (b : Module.Basis I K M) {k : ℕ}
    (hk : Fintype.card I < k) (x : CliffordAlgebra Q) : gradeProj Q k x = 0 := by
  refine LinearMap.congr_fun ((basis Q b).ext (f₁ := gradeProj Q k) (f₂ := 0) fun s ↦ ?_) x
  rw [gradeProj_basis, LinearMap.zero_apply, ite_eq_right]
  have hs : s.card ≤ Fintype.card I := s.card_le_univ
  omega

/-- Every multivector is the sum of its grade-`k` components for `0 ≤ k ≤ Fintype.card I`. -/
theorem sum_gradeProj_range [Fintype I] (b : Module.Basis I K M) (x : CliffordAlgebra Q) :
    ∑ k ∈ Finset.range (Fintype.card I + 1), gradeProj Q k x = x := by
  have h := LinearMap.congr_fun
    ((basis Q b).ext (f₁ := ∑ k ∈ Finset.range (Fintype.card I + 1), gradeProj Q k)
      (f₂ := LinearMap.id) fun s ↦ by
        rw [LinearMap.sum_apply, LinearMap.id_apply, Finset.sum_eq_single s.card]
        · rw [gradeProj_basis, ite_eq_left rfl]
        · intro k _ hks
          rw [gradeProj_basis, ite_eq_right (Ne.symm hks)]
        · intro hs
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le s.card_le_univ)) hs) x
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using h

/-- On a finite-rank module with basis `b : Module.Basis I K M`, a multivector vanishes iff its
grade-`k` projections vanish for all `k ≤ Fintype.card I`. -/
theorem eq_zero_iff_forall_le_gradeProj_eq_zero [Fintype I] (b : Module.Basis I K M)
    {x : CliffordAlgebra Q} :
    x = 0 ↔ ∀ k ≤ Fintype.card I, gradeProj Q k x = 0 := by
  refine ⟨fun hx k _ ↦ by simp [hx], fun h ↦ ?_⟩
  rw [← sum_gradeProj_range b x]
  exact Finset.sum_eq_zero fun k hk ↦ h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

end OrthogonalBasis

end Grading

/-! ### 2. Inner (`·`) and Outer (`∧`) Products in `CliffordAlgebra Q` -/

section DotWedge

variable {K M : Type*} [CommRing K] [Invertible (2 : K)] [AddCommGroup M] [Module K M]
  (Q : QuadraticForm K M)

/-- The Geometric Algebra dot product `⟨⟨A⟩ᵢ ⟨B⟩ⱼ⟩_{|i - j|}` of the grade-`i` part of `A` and the
grade-`j` part of `B`. -/
def bladeDot (i j : ℕ) (A B : CliffordAlgebra Q) : CliffordAlgebra Q :=
  gradeProj Q ((i : ℤ) - (j : ℤ)).natAbs (gradeProj Q i A * gradeProj Q j B)

/-- Defining formula for `bladeDot`. -/
theorem bladeDot_def (i j : ℕ) (A B : CliffordAlgebra Q) :
    bladeDot Q i j A B =
      gradeProj Q ((i : ℤ) - (j : ℤ)).natAbs (gradeProj Q i A * gradeProj Q j B) := by rfl

/-- The Geometric Algebra wedge product `⟨⟨A⟩ᵢ ⟨B⟩ⱼ⟩_{i + j}` of the grade-`i` part of `A` and the
grade-`j` part of `B`. -/
def bladeWedge (i j : ℕ) (A B : CliffordAlgebra Q) : CliffordAlgebra Q :=
  gradeProj Q (i + j) (gradeProj Q i A * gradeProj Q j B)

/-- Defining formula for `bladeWedge`. -/
theorem bladeWedge_def (i j : ℕ) (A B : CliffordAlgebra Q) :
    bladeWedge Q i j A B = gradeProj Q (i + j) (gradeProj Q i A * gradeProj Q j B) := by rfl

/-- Left inner product `m · X` of a 1-vector `m : M` with an arbitrary multivector
`X : CliffordAlgebra Q`, lowering each grade component by `1` via interior contraction by
`QuadraticMap.associated Q m`. -/
def vecDot : M →ₗ[K] CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
  LinearMap.compl₂
    (LinearMap.compr₂ (-contractLeft (Q := 0)) (equivExterior Q).symm.toLinearMap)
    (equivExterior Q).toLinearMap ∘ₗ QuadraticMap.associated (-Q)

/-- Defining formula for `vecDot`. -/
theorem vecDot_def (m : M) (X : CliffordAlgebra Q) :
    vecDot Q m X =
      (equivExterior Q).symm (-contractLeft (Q := 0) (QuadraticMap.associated (-Q) m)
        (equivExterior Q X)) := by rfl

/-- Left outer (wedge) product `m ∧ X` of a 1-vector `m : M` with an arbitrary multivector
`X : CliffordAlgebra Q`, raising each grade component by `1` via exterior multiplication. -/
def vecWedge : M →ₗ[K] CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q :=
  LinearMap.compl₂
    (LinearMap.compr₂ (LinearMap.mul K (ExteriorAlgebra K M)) (equivExterior Q).symm.toLinearMap)
    (equivExterior Q).toLinearMap ∘ₗ ExteriorAlgebra.ι K

/-- Defining formula for `vecWedge`. -/
theorem vecWedge_def (m : M) (X : CliffordAlgebra Q) :
    vecWedge Q m X = (equivExterior Q).symm (ExteriorAlgebra.ι K m * equivExterior Q X) := by rfl

variable {Q}

theorem equivExterior_vecDot (m : M) (X : CliffordAlgebra Q) :
    equivExterior Q (vecDot Q m X) =
      -contractLeft (Q := 0) (QuadraticMap.associated (-Q) m) (equivExterior Q X) := by
  rw [vecDot_def, (equivExterior Q).apply_symm_apply]

theorem equivExterior_vecWedge (m : M) (X : CliffordAlgebra Q) :
    equivExterior Q (vecWedge Q m X) = ExteriorAlgebra.ι K m * equivExterior Q X := by
  rw [vecWedge_def, (equivExterior Q).apply_symm_apply]

/-- **Fundamental Geometric Algebra decomposition** `m X = m · X + m ∧ X` for left multiplication
by any 1-vector `m : M` on any multivector `X : CliffordAlgebra Q`. -/
theorem ι_mul_eq_vecDot_add_vecWedge (m : M) (X : CliffordAlgebra Q) :
    ι Q m * X = vecDot Q m X + vecWedge Q m X := by
  apply (equivExterior Q).injective
  rw [equivExterior_ι_mul, map_add, equivExterior_vecDot, equivExterior_vecWedge, sub_eq_add_neg,
    add_comm]

@[simp]
theorem vecDot_algebraMap (m : M) (r : K) :
    vecDot Q m (algebraMap K (CliffordAlgebra Q) r) = 0 := by
  apply (equivExterior Q).injective
  rw [equivExterior_vecDot, equivExterior_algebraMap, map_zero]
  change -contractLeft (Q := 0) (QuadraticMap.associated (-Q) m)
      (algebraMap K (CliffordAlgebra 0) r) = 0
  rw [contractLeft_algebraMap, neg_zero]

@[simp]
theorem vecWedge_algebraMap (m : M) (r : K) :
    vecWedge Q m (algebraMap K (CliffordAlgebra Q) r) = r • ι Q m := by
  apply (equivExterior Q).injective
  rw [equivExterior_vecWedge, equivExterior_algebraMap, map_smul, equivExterior_ι,
    ← Algebra.commutes, ← Algebra.smul_def]

/-- The inner product of a vector with any scalar (grade-`0`) multivector vanishes. -/
theorem vecDot_eq_zero_of_mem_zero {X : CliffordAlgebra Q} (hX : X ∈ gradeSubmodule Q 0)
    (m : M) : vecDot Q m X = 0 := by
  obtain ⟨r, rfl⟩ := mem_gradeSubmodule_zero_iff.mp hX
  exact vecDot_algebraMap m r

/-- `vecDot Q m` maps `gradeSubmodule Q (k + 1)` into `gradeSubmodule Q k`. -/
theorem vecDot_mem_gradeSubmodule {k : ℕ} {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q (k + 1)) (m : M) :
    vecDot Q m X ∈ gradeSubmodule Q k := by
  rw [mem_gradeSubmodule_iff_equivExterior, equivExterior_vecDot]
  exact neg_mem (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _
    (mem_gradeSubmodule_iff_equivExterior.mp hX))

/-- `vecWedge Q m` maps `gradeSubmodule Q k` into `gradeSubmodule Q (k + 1)`. -/
theorem vecWedge_mem_gradeSubmodule {k : ℕ} {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q k) (m : M) :
    vecWedge Q m X ∈ gradeSubmodule Q (k + 1) := by
  rw [mem_gradeSubmodule_iff_equivExterior, equivExterior_vecWedge]
  exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower m
    (mem_gradeSubmodule_iff_equivExterior.mp hX)

omit [Invertible (2 : K)] in
private lemma coe_proj_contractLeft_exterior (ξ : Module.Dual K M) (k : ℕ)
    (y : ExteriorAlgebra K M) :
    (TauCeti.exteriorPower.proj K M k (contractLeft (Q := 0) ξ y) : ExteriorAlgebra K M) =
      contractLeft (Q := 0) ξ (TauCeti.exteriorPower.proj K M (k + 1) y : ExteriorAlgebra K M) := by
  induction y using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i M) with
  | zero => simp
  | homogeneous hy =>
    rename_i i
    rw [TauCeti.exteriorPower.coe_proj_of_mem hy.2]
    rcases i with _ | i
    · rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero ξ hy.2]
      simp
    · rw [TauCeti.exteriorPower.coe_proj_of_mem
        (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ hy.2)]
      by_cases hik : i = k
      · subst hik; simp
      · rw [ite_eq_right hik, ite_eq_right (show i + 1 ≠ k + 1 by omega), map_zero]
  | add a b iha ihb =>
    rw [map_add, map_add, Submodule.coe_add, iha, ihb, map_add, Submodule.coe_add, map_add]

omit [Invertible (2 : K)] in
private lemma coe_proj_zero_ι_mul_exterior (m : M) (y : ExteriorAlgebra K M) :
    (TauCeti.exteriorPower.proj K M 0 (ExteriorAlgebra.ι K m * y) : ExteriorAlgebra K M) = 0 := by
  induction y using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i M) with
  | zero => simp
  | homogeneous hy =>
    rename_i i
    have hmul : ExteriorAlgebra.ι K m * hy.1 ∈ ⋀[K]^(i + 1) M :=
      TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower m hy.2
    rw [TauCeti.exteriorPower.coe_proj_of_mem hmul, ite_eq_right (Nat.succ_ne_zero i)]
  | add a b iha ihb =>
    rw [mul_add, map_add, Submodule.coe_add, iha, ihb, add_zero]

omit [Invertible (2 : K)] in
private lemma coe_proj_succ_ι_mul_exterior (k : ℕ) (m : M) (y : ExteriorAlgebra K M) :
    (TauCeti.exteriorPower.proj K M (k + 1) (ExteriorAlgebra.ι K m * y) : ExteriorAlgebra K M) =
      ExteriorAlgebra.ι K m * (TauCeti.exteriorPower.proj K M k y : ExteriorAlgebra K M) := by
  induction y using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i M) with
  | zero => simp
  | homogeneous hy =>
    rename_i i
    have hmul : ExteriorAlgebra.ι K m * hy.1 ∈ ⋀[K]^(i + 1) M :=
      TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower m hy.2
    rw [TauCeti.exteriorPower.coe_proj_of_mem hmul, TauCeti.exteriorPower.coe_proj_of_mem hy.2]
    by_cases hik : i = k
    · subst hik; simp
    · rw [ite_eq_right hik, ite_eq_right (show i + 1 ≠ k + 1 by omega), mul_zero]
  | add a b iha ihb =>
    rw [mul_add, map_add, Submodule.coe_add, iha, ihb, map_add, Submodule.coe_add, mul_add]

@[simp]
theorem gradeProj_vecDot (k : ℕ) (m : M) (X : CliffordAlgebra Q) :
    gradeProj Q k (vecDot Q m X) = vecDot Q m (gradeProj Q (k + 1) X) := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, equivExterior_vecDot, equivExterior_vecDot, equivExterior_gradeProj,
    map_neg, Submodule.coe_neg, neg_inj]
  exact coe_proj_contractLeft_exterior _ k (equivExterior Q X)

@[simp]
theorem gradeProj_zero_vecWedge (m : M) (X : CliffordAlgebra Q) :
    gradeProj Q 0 (vecWedge Q m X) = 0 := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, equivExterior_vecWedge, map_zero]
  exact coe_proj_zero_ι_mul_exterior m (equivExterior Q X)

@[simp]
theorem gradeProj_succ_vecWedge (k : ℕ) (m : M) (X : CliffordAlgebra Q) :
    gradeProj Q (k + 1) (vecWedge Q m X) = vecWedge Q m (gradeProj Q k X) := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, equivExterior_vecWedge, equivExterior_vecWedge,
    equivExterior_gradeProj]
  exact coe_proj_succ_ι_mul_exterior k m (equivExterior Q X)

/-- Grade-`0` part of `ι Q m * X`. -/
theorem gradeProj_zero_ι_mul (m : M) (X : CliffordAlgebra Q) :
    gradeProj Q 0 (ι Q m * X) = vecDot Q m (gradeProj Q 1 X) := by
  rw [ι_mul_eq_vecDot_add_vecWedge, map_add, gradeProj_vecDot, gradeProj_zero_vecWedge, add_zero]

/-- Grade-`(k + 1)` part of `ι Q m * X`. -/
theorem gradeProj_succ_ι_mul (k : ℕ) (m : M) (X : CliffordAlgebra Q) :
    gradeProj Q (k + 1) (ι Q m * X) =
      vecDot Q m (gradeProj Q (k + 2) X) + vecWedge Q m (gradeProj Q k X) := by
  rw [ι_mul_eq_vecDot_add_vecWedge, map_add, gradeProj_vecDot, gradeProj_succ_vecWedge]

/-- `bladeDot` of a 1-vector `ι Q m` with a grade-`(j + 1)` blade coincides with `vecDot`. -/
theorem bladeDot_one_succ_of_mem {j : ℕ} (m : M) {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q (j + 1)) :
    bladeDot Q 1 (j + 1) (ι Q m) X = vecDot Q m X := by
  have habs : (((1 : ℕ) : ℤ) - ↑(j + 1)).natAbs = j := by omega
  rw [bladeDot_def, habs, gradeProj_one_ι, gradeProj_eq_self_of_mem hX,
    ι_mul_eq_vecDot_add_vecWedge, map_add,
    gradeProj_eq_self_of_mem (vecDot_mem_gradeSubmodule hX m),
    gradeProj_eq_zero_of_mem (by omega) (vecWedge_mem_gradeSubmodule hX m), add_zero]

/-- `bladeWedge` of a 1-vector `ι Q m` with a grade-`j` blade coincides with `vecWedge`. -/
theorem bladeWedge_one_of_mem {j : ℕ} (m : M) {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q j) :
    bladeWedge Q 1 j (ι Q m) X = vecWedge Q m X := by
  rw [bladeWedge_def, Nat.add_comm 1 j, gradeProj_one_ι, gradeProj_eq_self_of_mem hX,
    gradeProj_succ_ι_mul, gradeProj_eq_zero_of_mem (by omega) hX, map_zero, zero_add,
    gradeProj_eq_self_of_mem hX]

/-- Inner product of two 1-vectors `a` and `b`: `a · b = associated Q a b`. -/
@[simp]
theorem vecDot_ι (a b : M) :
    vecDot Q a (ι Q b) = algebraMap K (CliffordAlgebra Q) (QuadraticMap.associated Q a b) := by
  apply (equivExterior Q).injective
  rw [equivExterior_vecDot, equivExterior_ι, equivExterior_algebraMap]
  change -contractLeft (Q := 0) (QuadraticMap.associated (-Q) a)
      (CliffordAlgebra.ι 0 b) = algebraMap K (ExteriorAlgebra K M) (QuadraticMap.associated Q a b)
  rw [contractLeft_ι, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]

/-- **Sharp 1-vector inner product formula**: `a · b = (1/2) • (a b + b a)`. -/
theorem vecDot_ι_eq_half_anticommutator (a b : M) :
    vecDot Q a (ι Q b) = ⅟(2 : K) • (ι Q a * ι Q b + ι Q b * ι Q a) := by
  rw [vecDot_ι, ι_mul_ι_add_swap, QuadraticMap.associated_apply]
  exact (Algebra.linearMap K (CliffordAlgebra Q)).map_smul _ _

/-- **Sharp 1-vector outer product formula**: `a ∧ b = (1/2) • (a b - b a)`. -/
theorem vecWedge_ι_eq_half_commutator (a b : M) :
    vecWedge Q a (ι Q b) = ⅟(2 : K) • (ι Q a * ι Q b - ι Q b * ι Q a) := by
  have h := ι_mul_eq_vecDot_add_vecWedge a (ι Q b)
  rw [vecDot_ι_eq_half_anticommutator] at h
  have h2 : (2 : K) • vecWedge Q a (ι Q b) = ι Q a * ι Q b - ι Q b * ι Q a := by
    have hmul := congrArg ((2 : K) • ·) h
    rw [smul_add, smul_smul, mul_invOf_self, one_smul, two_smul] at hmul
    exact eq_sub_of_add_eq' (by simpa [add_assoc, add_left_comm, add_comm] using hmul.symm)
  rw [← h2, smul_smul, invOf_mul_self, one_smul]

/-- For `Q`-orthogonal vectors `a, b`, `a ∧ b = a b`. -/
theorem vecWedge_ι_of_isOrtho {a b : M} (hab : Q.IsOrtho a b) :
    vecWedge Q a (ι Q b) = ι Q a * ι Q b := by
  have h := ι_mul_eq_vecDot_add_vecWedge a (ι Q b)
  rw [vecDot_ι, QuadraticMap.associated_isOrtho.mpr hab, map_zero, zero_add] at h
  exact h.symm

@[simp]
theorem vecWedge_vecWedge_self (m : M) (X : CliffordAlgebra Q) :
    vecWedge Q m (vecWedge Q m X) = 0 := by
  apply (equivExterior Q).injective
  rw [equivExterior_vecWedge, equivExterior_vecWedge, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul, map_zero]

theorem vecWedge_vecWedge_add_swap (m₁ m₂ : M) (X : CliffordAlgebra Q) :
    vecWedge Q m₁ (vecWedge Q m₂ X) + vecWedge Q m₂ (vecWedge Q m₁ X) = 0 := by
  have h := vecWedge_vecWedge_self (m₁ + m₂) X
  simp only [map_add, LinearMap.add_apply, vecWedge_vecWedge_self, zero_add, add_zero] at h
  rw [add_comm]
  exact h

@[simp]
theorem vecDot_vecDot_self (m : M) (X : CliffordAlgebra Q) :
    vecDot Q m (vecDot Q m X) = 0 := by
  apply (equivExterior Q).injective
  rw [equivExterior_vecDot, equivExterior_vecDot, LinearMap.map_neg, neg_neg,
    contractLeft_contractLeft, map_zero]

theorem vecDot_vecDot_add_swap (m₁ m₂ : M) (X : CliffordAlgebra Q) :
    vecDot Q m₁ (vecDot Q m₂ X) + vecDot Q m₂ (vecDot Q m₁ X) = 0 := by
  have h := vecDot_vecDot_self (m₁ + m₂) X
  simp only [map_add, LinearMap.add_apply, vecDot_vecDot_self, zero_add, add_zero] at h
  rw [add_comm]
  exact h

/-- On a finite-rank module with basis `b : Module.Basis I K M`, wedging any top-grade blade
(`grade = Fintype.card I`) with a 1-vector gives `0`. -/
theorem vecWedge_eq_zero_of_mem_top {I : Type*} [Fintype I] [LinearOrder I]
    (b : Module.Basis I K M) {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q (Fintype.card I)) (m : M) : vecWedge Q m X = 0 := by
  have hm := vecWedge_mem_gradeSubmodule hX m
  rw [← gradeProj_eq_self_of_mem hm]
  exact gradeProj_eq_zero_of_card_lt b (Nat.lt_succ_self _) _

/-- Explicit action of `vecDot` on an orthogonal basis blade `basis Q b t`. -/
theorem vecDot_basis {I : Type*} [LinearOrder I] {b : Module.Basis I K M}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (a : I) (t : Finset I) :
    vecDot Q (b a) (basis Q b t) =
      (if a ∈ t then (-1 : K) ^ (t.filter (· < a)).card * Q (b a) else 0) •
        basis Q b (t.erase a) := by
  have hmul := ι_mul_basis hb a t
  rw [ι_mul_eq_vecDot_add_vecWedge] at hmul
  by_cases hat : a ∈ t
  · have hsd : t ∆ {a} = t.erase a := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]; grind
    have herase : t.card = (t.erase a).card + 1 := (Finset.card_erase_add_one hat).symm
    have hproj := congrArg (gradeProj Q (t.erase a).card) hmul
    rw [map_add, gradeProj_eq_self_of_mem (vecDot_mem_gradeSubmodule
        (herase ▸ basis_mem_gradeSubmodule t) (b a)),
      gradeProj_eq_zero_of_mem (by omega)
        (vecWedge_mem_gradeSubmodule (basis_mem_gradeSubmodule t) (b a)),
      add_zero, map_smul, hsd, gradeProj_basis, ite_eq_left rfl, ite_eq_left hat] at hproj
    rw [ite_eq_left hat]
    exact hproj
  · have hsd : t ∆ {a} = insert a t := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; grind
    have hins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem hat
    rcases t.eq_empty_or_nonempty with rfl | htne
    · rw [ite_eq_right hat, zero_smul, basis_empty]
      exact vecDot_algebraMap (b a) 1
    · obtain ⟨c, hct⟩ := htne
      have htpos : 1 ≤ t.card := Finset.one_le_card.mpr ⟨c, hct⟩
      have hbt : basis Q b t ∈ gradeSubmodule Q ((t.card - 1) + 1) := by
        simpa [Nat.sub_add_cancel htpos] using basis_mem_gradeSubmodule (Q := Q) (b := b) t
      have hproj := congrArg (gradeProj Q (t.card - 1)) hmul
      rw [map_add, gradeProj_eq_self_of_mem (vecDot_mem_gradeSubmodule hbt (b a)),
        gradeProj_eq_zero_of_mem (by omega)
          (vecWedge_mem_gradeSubmodule (basis_mem_gradeSubmodule t) (b a)),
        add_zero, map_smul, hsd, gradeProj_basis, ite_eq_right hat,
        ite_eq_right (show (insert a t).card ≠ t.card - 1 by omega), smul_zero] at hproj
      rw [ite_eq_right hat, zero_smul]
      exact hproj

/-- Explicit action of `vecWedge` on an orthogonal basis blade `basis Q b t`. -/
theorem vecWedge_basis {I : Type*} [LinearOrder I] {b : Module.Basis I K M}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (a : I) (t : Finset I) :
    vecWedge Q (b a) (basis Q b t) =
      (if a ∈ t then 0 else (-1 : K) ^ (t.filter (· < a)).card) •
        basis Q b (insert a t) := by
  have hmul := ι_mul_basis hb a t
  rw [ι_mul_eq_vecDot_add_vecWedge, vecDot_basis hb] at hmul
  by_cases hat : a ∈ t
  · have hsd : t ∆ {a} = t.erase a := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]; grind
    rw [ite_eq_left hat, ite_eq_left hat, hsd] at hmul
    rw [ite_eq_left hat, zero_smul]
    exact add_left_cancel (hmul.trans (add_zero _).symm)
  · have hsd : t ∆ {a} = insert a t := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; grind
    rw [ite_eq_right hat, zero_smul, zero_add, ite_eq_right hat, mul_one, hsd] at hmul
    rw [ite_eq_right hat]
    exact hmul

end DotWedge

/-! ### 3. Pseudoscalar Unit and Universal Duality Exchange (`X ↦ X * I⁻¹`) -/

section PseudoscalarDuality

variable {K M I : Type*} [CommRing K] [Invertible (2 : K)] [AddCommGroup M] [Module K M]
  [Fintype I] [LinearOrder I] {Q : QuadraticForm K M} {b : Module.Basis I K M}

/-- The top-grade basis pseudoscalar `I = basis Q b Finset.univ` as a unit of `CliffordAlgebra Q`
whenever every basis generator has unit square. -/
def pseudoscalarUnit (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) : (CliffordAlgebra Q)ˣ :=
  (isUnit_basis hb Finset.univ fun i _ ↦ hQ i).unit

/-- Defining value of `pseudoscalarUnit`. -/
@[simp]
theorem coe_pseudoscalarUnit (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) :
    (pseudoscalarUnit hb hQ : CliffordAlgebra Q) = basis Q b Finset.univ :=
  IsUnit.unit_spec _

/-- Geometric Algebra right-inverse pseudoscalar duality `A★ = A * I⁻¹`, bundled as a `K`-linear
equivalence on `CliffordAlgebra Q`. -/
def cliffordDual (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q where
  toFun X := X * ↑(pseudoscalarUnit hb hQ)⁻¹
  invFun Y := Y * ↑(pseudoscalarUnit hb hQ)
  left_inv X := by dsimp only; rw [mul_assoc, Units.inv_mul, mul_one]
  right_inv Y := by dsimp only; rw [mul_assoc, Units.mul_inv, mul_one]
  map_add' X Y := add_mul X Y _
  map_smul' r X := smul_mul_assoc r X _

@[simp]
theorem cliffordDual_apply (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) (X : CliffordAlgebra Q) :
    cliffordDual hb hQ X = X * ↑(pseudoscalarUnit hb hQ)⁻¹ := by rfl

@[simp]
theorem cliffordDual_symm_apply (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) (Y : CliffordAlgebra Q) :
    (cliffordDual hb hQ).symm Y = Y * basis Q b Finset.univ := by
  change Y * ↑(pseudoscalarUnit hb hQ) = _
  rw [coe_pseudoscalarUnit]

/-- Square of the orthogonal-basis pseudoscalar:
`I² = (-1) ^ (card I).choose 2 * ∏ i, Q (b i)`. -/
theorem basis_univ_sq (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) :
    basis Q b Finset.univ * basis Q b Finset.univ =
      algebraMap K (CliffordAlgebra Q)
        ((-1 : K) ^ (Fintype.card I).choose 2 * ∏ i : I, Q (b i)) := by
  rw [basis_eq_prod_map_sort hb,
    prod_map_ι_sq_scalar (hb.pairwise_isOrtho_map_sort Finset.univ)]
  congr 1
  have hlen : (((Finset.univ : Finset I).sort (· ≤ ·)).map b).length = Fintype.card I := by simp
  rw [hlen, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

/-- Right multiplication by `I` maps `gradeSubmodule Q k` into
`gradeSubmodule Q (Fintype.card I - k)`. -/
theorem cliffordDual_symm_mem_gradeSubmodule (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) {k : ℕ} (hk : k ≤ Fintype.card I) {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q k) :
    (cliffordDual hb hQ).symm X ∈ gradeSubmodule Q (Fintype.card I - k) := by
  have hgrade : gradeProj Q k X = X := gradeProj_eq_self_of_mem hX
  rw [← hgrade, ← (basis Q b).sum_repr X, map_sum, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [map_smul, gradeProj_basis]
  split_ifs with hsk
  · subst hsk
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [cliffordDual_symm_apply, basis_mul_basis hb]
    have hcard : (s ∆ (Finset.univ : Finset I)).card = Fintype.card I - s.card := by
      have hcompl : s ∆ (Finset.univ : Finset I) = sᶜ := by
        ext x; simp [Finset.mem_symmDiff]
      rw [hcompl, Finset.card_compl]
    exact Submodule.smul_mem _ _ (hcard ▸ basis_mem_gradeSubmodule _)
  · simp

/-- Right multiplication by `I⁻¹` maps `gradeSubmodule Q k` into
`gradeSubmodule Q (Fintype.card I - k)`. -/
theorem cliffordDual_mem_gradeSubmodule (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) {k : ℕ} (hk : k ≤ Fintype.card I) {X : CliffordAlgebra Q}
    (hX : X ∈ gradeSubmodule Q k) :
    cliffordDual hb hQ X ∈ gradeSubmodule Q (Fintype.card I - k) := by
  have hsq := basis_univ_sq hb
  set c : K := (-1 : K) ^ (Fintype.card I).choose 2 * ∏ i : I, Q (b i)
  have hc : IsUnit c :=
    (isUnit_neg_one.pow _).mul
      (Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ hQ i)
  have hinv : (↑(pseudoscalarUnit hb hQ)⁻¹ : CliffordAlgebra Q) =
      (↑hc.unit⁻¹ : K) • basis Q b Finset.univ := by
    have h1 : (pseudoscalarUnit hb hQ : CliffordAlgebra Q) *
        ((↑hc.unit⁻¹ : K) • basis Q b Finset.univ) = 1 := by
      rw [coe_pseudoscalarUnit, mul_smul_comm, hsq, Algebra.smul_def, ← map_mul, hc.val_inv_mul,
        map_one]
    have hcancel : (pseudoscalarUnit hb hQ : CliffordAlgebra Q) * ↑(pseudoscalarUnit hb hQ)⁻¹ =
        (pseudoscalarUnit hb hQ : CliffordAlgebra Q) *
          ((↑hc.unit⁻¹ : K) • basis Q b Finset.univ) := by
      rw [Units.mul_inv, h1]
    have hu := congrArg ((↑(pseudoscalarUnit hb hQ)⁻¹ : CliffordAlgebra Q) * ·) hcancel
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hu
  rw [cliffordDual_apply, hinv, mul_smul_comm]
  exact Submodule.smul_mem _ _ (cliffordDual_symm_mem_gradeSubmodule hb hQ hk hX)

/-- Associativity `(ι Q m * X) * I⁻¹ = ι Q m * (X * I⁻¹)` in terms of `cliffordDual`. -/
theorem ι_mul_cliffordDual (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) (m : M) (X : CliffordAlgebra Q) :
    ι Q m * cliffordDual hb hQ X = cliffordDual hb hQ (ι Q m * X) := by
  simp [cliffordDual_apply, mul_assoc]

/-- **Universal Duality Exchange (dot-to-wedge)**: for every vector `m` and multivector `X`,
`m · (X * I⁻¹) = (m ∧ X) * I⁻¹`. -/
theorem vecDot_cliffordDual (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) (m : M) (X : CliffordAlgebra Q) :
    vecDot Q m (cliffordDual hb hQ X) = cliffordDual hb hQ (vecWedge Q m X) := by
  rw [← sum_gradeProj_range b X, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ Fintype.card I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set Y := gradeProj Q k X
  have hY : Y ∈ gradeSubmodule Q k := gradeProj_mem_gradeSubmodule k X
  by_cases hktop : k = Fintype.card I
  · subst hktop
    have hdual0 : cliffordDual hb hQ Y ∈ gradeSubmodule Q 0 := by
      simpa using cliffordDual_mem_gradeSubmodule hb hQ le_rfl hY
    rw [vecDot_eq_zero_of_mem_zero hdual0 m, vecWedge_eq_zero_of_mem_top b hY m, map_zero]
  · have hklt : k < Fintype.card I := lt_of_le_of_ne hkle hktop
    have hsub : Fintype.card I - k = (Fintype.card I - (k + 1)) + 1 := by omega
    have hsum := ι_mul_cliffordDual hb hQ m Y
    rw [ι_mul_eq_vecDot_add_vecWedge, ι_mul_eq_vecDot_add_vecWedge, map_add] at hsum
    have hl1 : vecDot Q m (cliffordDual hb hQ Y) ∈
        gradeSubmodule Q (Fintype.card I - (k + 1)) :=
      vecDot_mem_gradeSubmodule (hsub ▸ cliffordDual_mem_gradeSubmodule hb hQ hkle hY) m
    have hl2 : vecWedge Q m (cliffordDual hb hQ Y) ∈
        gradeSubmodule Q (Fintype.card I - k + 1) :=
      vecWedge_mem_gradeSubmodule (cliffordDual_mem_gradeSubmodule hb hQ hkle hY) m
    have hr2 : cliffordDual hb hQ (vecWedge Q m Y) ∈
        gradeSubmodule Q (Fintype.card I - (k + 1)) :=
      cliffordDual_mem_gradeSubmodule hb hQ hklt (vecWedge_mem_gradeSubmodule hY m)
    have hr1 : cliffordDual hb hQ (vecDot Q m Y) ∈
        gradeSubmodule Q (Fintype.card I - k + 1) := by
      rcases k with _ | k'
      · rw [vecDot_eq_zero_of_mem_zero hY m, map_zero]; exact zero_mem _
      · have hsub' : Fintype.card I - k' = Fintype.card I - (k' + 1) + 1 := by omega
        exact hsub' ▸ cliffordDual_mem_gradeSubmodule hb hQ (by omega)
          (vecDot_mem_gradeSubmodule hY m)
    have hproj := congrArg (gradeProj Q (Fintype.card I - (k + 1))) hsum
    rw [map_add, map_add, gradeProj_eq_self_of_mem hl1,
      gradeProj_eq_zero_of_mem (by omega) hl2, add_zero,
      gradeProj_eq_zero_of_mem (by omega) hr1, zero_add,
      gradeProj_eq_self_of_mem hr2] at hproj
    exact hproj

/-- **Universal Duality Exchange (wedge-to-dot)**: for every vector `m` and multivector `X`,
`m ∧ (X * I⁻¹) = (m · X) * I⁻¹`. -/
theorem vecWedge_cliffordDual (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i : I, IsUnit (Q (b i))) (m : M) (X : CliffordAlgebra Q) :
    vecWedge Q m (cliffordDual hb hQ X) = cliffordDual hb hQ (vecDot Q m X) := by
  have hsum := ι_mul_cliffordDual hb hQ m X
  rw [ι_mul_eq_vecDot_add_vecWedge, ι_mul_eq_vecDot_add_vecWedge, map_add,
    vecDot_cliffordDual hb hQ m X,
    add_comm (cliffordDual hb hQ (vecDot Q m X)) (cliffordDual hb hQ (vecWedge Q m X))] at hsum
  exact add_left_cancel hsum

end PseudoscalarDuality

/-! ### 4. Real Signature `(p, q)` Generators, Pseudoscalar, and Duality -/

section RealSignature

/-- Standard coordinate generator `eᵢ = ι (Pi.single i 1)` in
`CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
def stdVec (p q : ℕ) (i : Fin (p + q)) : CliffordAlgebra (realCliffordForm p q) :=
  ι (realCliffordForm p q) (Pi.single i 1)

/-- Defining formula for `stdVec`. -/
theorem stdVec_def (p q : ℕ) (i : Fin (p + q)) :
    stdVec p q i = ι (realCliffordForm p q) (Pi.single i 1) := by rfl

/-- Reciprocal coordinate vector `eⁱ = η^{ii} Pi.single i 1` in `Fin (p + q) → ℝ`. -/
def recipVec (p q : ℕ) (i : Fin (p + q)) : Fin (p + q) → ℝ :=
  realCliffordWeight p q i • Pi.single i 1

/-- Defining formula for `recipVec`. -/
theorem recipVec_def (p q : ℕ) (i : Fin (p + q)) :
    recipVec p q i = realCliffordWeight p q i • Pi.single i 1 := by rfl

theorem recipVec_eq_single (p q : ℕ) (i : Fin (p + q)) :
    recipVec p q i = Pi.single i (realCliffordWeight p q i) := by
  ext k
  rw [recipVec_def, Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Reciprocal coordinate generator `ι(eⁱ) = η^{ii} • eᵢ` in
`CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
def stdRecipVec (p q : ℕ) (i : Fin (p + q)) : CliffordAlgebra (realCliffordForm p q) :=
  ι (realCliffordForm p q) (recipVec p q i)

/-- Defining formula for `stdRecipVec`. -/
theorem stdRecipVec_def (p q : ℕ) (i : Fin (p + q)) :
    stdRecipVec p q i = ι (realCliffordForm p q) (recipVec p q i) := by rfl

theorem stdRecipVec_eq_smul (p q : ℕ) (i : Fin (p + q)) :
    stdRecipVec p q i = realCliffordWeight p q i • stdVec p q i := by
  rw [stdRecipVec_def, recipVec_def, map_smul, stdVec_def]

@[simp]
theorem stdVec_sq (p q : ℕ) (i : Fin (p + q)) :
    stdVec p q i * stdVec p q i =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (realCliffordWeight p q i) := by
  rw [stdVec_def, ι_sq_scalar, realCliffordForm_apply_single, one_pow, mul_one]

@[simp]
theorem stdRecipVec_mul_stdVec (p q : ℕ) (i : Fin (p + q)) :
    stdRecipVec p q i * stdVec p q i = 1 := by
  rw [stdRecipVec_eq_smul, smul_mul_assoc, stdVec_sq, Algebra.smul_def, ← map_mul,
    realCliffordWeight_mul_self, map_one]

@[simp]
theorem stdRecipVec_sq (p q : ℕ) (i : Fin (p + q)) :
    stdRecipVec p q i * stdRecipVec p q i =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (realCliffordWeight p q i) := by
  rw [stdRecipVec_eq_smul, smul_mul_smul_comm, realCliffordWeight_mul_self, one_smul, stdVec_sq]

theorem stdVec_mul_swap {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    stdVec p q i * stdVec p q j = -(stdVec p q j * stdVec p q i) :=
  ι_mul_ι_comm_of_isOrtho (isOrtho_realCliffordForm_single hij 1 1)

theorem stdRecipVec_mul_swap {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    stdRecipVec p q i * stdRecipVec p q j = -(stdRecipVec p q j * stdRecipVec p q i) := by
  rw [stdRecipVec_def, stdRecipVec_def, recipVec_eq_single, recipVec_eq_single]
  exact ι_mul_ι_comm_of_isOrtho
    (isOrtho_realCliffordForm_single hij (realCliffordWeight p q i) (realCliffordWeight p q j))

/-- Every standard basis vector of `realCliffordForm p q` has unit square `±1`. -/
theorem isUnit_realCliffordForm_basisFun (p q : ℕ) (i : Fin (p + q)) :
    IsUnit (realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) i)) := by
  rw [Pi.basisFun_apply, realCliffordForm_apply_single, one_pow, mul_one]
  exact (realCliffordWeight_ne_zero p q i).isUnit

/-- The canonical ordered pseudoscalar `I = e₀ e₁ ⋯ e_{p+q-1}` in
`CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
def realPseudoscalar (p q : ℕ) : CliffordAlgebra (realCliffordForm p q) :=
  basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) Finset.univ

/-- Defining formula for `realPseudoscalar`. -/
theorem realPseudoscalar_def (p q : ℕ) :
    realPseudoscalar p q =
      basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) Finset.univ := by rfl

/-- The inverse pseudoscalar `I⁻¹` in `CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
def realPseudoscalarInv (p q : ℕ) : CliffordAlgebra (realCliffordForm p q) :=
  ↑(pseudoscalarUnit (isOrthoᵢ_associated_realCliffordForm p q)
      (isUnit_realCliffordForm_basisFun p q))⁻¹

/-- Defining formula for `realPseudoscalarInv`. -/
theorem realPseudoscalarInv_def (p q : ℕ) :
    realPseudoscalarInv p q =
      ↑(pseudoscalarUnit (isOrthoᵢ_associated_realCliffordForm p q)
          (isUnit_realCliffordForm_basisFun p q))⁻¹ := by rfl

@[simp]
theorem realPseudoscalar_mul_inv (p q : ℕ) :
    realPseudoscalar p q * realPseudoscalarInv p q = 1 := by
  rw [realPseudoscalar_def, ← coe_pseudoscalarUnit (isOrthoᵢ_associated_realCliffordForm p q)
    (isUnit_realCliffordForm_basisFun p q), realPseudoscalarInv_def, Units.mul_inv]

@[simp]
theorem inv_mul_realPseudoscalar (p q : ℕ) :
    realPseudoscalarInv p q * realPseudoscalar p q = 1 := by
  rw [realPseudoscalar_def, ← coe_pseudoscalarUnit (isOrthoᵢ_associated_realCliffordForm p q)
    (isUnit_realCliffordForm_basisFun p q), realPseudoscalarInv_def, Units.inv_mul]

/-- Square of the canonical pseudoscalar in signature `(p, q)`:
`I² = (-1) ^ ((p + q).choose 2 + q)`. -/
theorem realPseudoscalar_sq (p q : ℕ) :
    realPseudoscalar p q * realPseudoscalar p q =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
        ((-1 : ℝ) ^ ((p + q).choose 2 + q)) := by
  rw [realPseudoscalar_def, basis_univ_sq (isOrthoᵢ_associated_realCliffordForm p q),
    Fintype.card_fin, pow_add]
  congr 2
  rw [← (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).prod_comp, Fintype.prod_sum_type]
  have hp : (∏ i : Fin p,
      realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) (finSumFinEquiv (Sum.inl i)))) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Pi.basisFun_apply, realCliffordForm_apply_single, finSumFinEquiv_apply_left,
      realCliffordWeight_of_lt (by simp), one_pow, mul_one]
  have hq : (∏ i : Fin q,
      realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) (finSumFinEquiv (Sum.inr i)))) =
      (-1 : ℝ) ^ q := by
    calc (∏ i : Fin q,
          realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) (finSumFinEquiv (Sum.inr i))))
        = ∏ _i : Fin q, (-1 : ℝ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Pi.basisFun_apply, realCliffordForm_apply_single, finSumFinEquiv_apply_right,
            realCliffordWeight_of_le (by simp), one_pow, mul_one]
      _ = (-1 : ℝ) ^ q := by simp
  rw [hp, hq, one_mul]

/-- Explicit scalar formula `I⁻¹ = (-1) ^ ((p + q).choose 2 + q) • I`. -/
theorem realPseudoscalarInv_eq_smul (p q : ℕ) :
    realPseudoscalarInv p q =
      (-1 : ℝ) ^ ((p + q).choose 2 + q) • realPseudoscalar p q := by
  have h : realPseudoscalar p q *
      ((-1 : ℝ) ^ ((p + q).choose 2 + q) • realPseudoscalar p q) = 1 := by
    rw [mul_smul_comm, realPseudoscalar_sq, Algebra.smul_def, ← map_mul, ← pow_add, ← two_mul,
      (even_two_mul _).neg_one_pow, map_one]
  have hcancel : realPseudoscalar p q * realPseudoscalarInv p q =
      realPseudoscalar p q * ((-1 : ℝ) ^ ((p + q).choose 2 + q) • realPseudoscalar p q) := by
    rw [realPseudoscalar_mul_inv, h]
  have hu := congrArg (realPseudoscalarInv p q * ·) hcancel
  simpa [← mul_assoc] using hu

/-- Right-inverse pseudoscalar duality `X ↦ X * I⁻¹` on
`CliffordAlgebra (TauCeti.realCliffordForm p q)`. -/
def realDual (p q : ℕ) :
    CliffordAlgebra (realCliffordForm p q) ≃ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) :=
  cliffordDual (isOrthoᵢ_associated_realCliffordForm p q)
    (isUnit_realCliffordForm_basisFun p q)

@[simp]
theorem realDual_apply (p q : ℕ) (X : CliffordAlgebra (realCliffordForm p q)) :
    realDual p q X = X * realPseudoscalarInv p q := by rfl

@[simp]
theorem realDual_symm_apply (p q : ℕ) (Y : CliffordAlgebra (realCliffordForm p q)) :
    (realDual p q).symm Y = Y * realPseudoscalar p q := by
  rw [realDual, cliffordDual_symm_apply, realPseudoscalar_def]

theorem realDual_mem_gradeSubmodule (p q : ℕ) {k : ℕ} (hk : k ≤ p + q)
    {X : CliffordAlgebra (realCliffordForm p q)}
    (hX : X ∈ gradeSubmodule (realCliffordForm p q) k) :
    realDual p q X ∈ gradeSubmodule (realCliffordForm p q) (p + q - k) := by
  simpa [realDual] using
    cliffordDual_mem_gradeSubmodule (isOrthoᵢ_associated_realCliffordForm p q)
      (isUnit_realCliffordForm_basisFun p q) (by simpa using hk) hX

theorem realDual_symm_mem_gradeSubmodule (p q : ℕ) {k : ℕ} (hk : k ≤ p + q)
    {X : CliffordAlgebra (realCliffordForm p q)}
    (hX : X ∈ gradeSubmodule (realCliffordForm p q) k) :
    (realDual p q).symm X ∈ gradeSubmodule (realCliffordForm p q) (p + q - k) := by
  simpa [realDual] using
    cliffordDual_symm_mem_gradeSubmodule (isOrthoᵢ_associated_realCliffordForm p q)
      (isUnit_realCliffordForm_basisFun p q) (by simpa using hk) hX

theorem vecDot_realDual (p q : ℕ) (m : Fin (p + q) → ℝ)
    (X : CliffordAlgebra (realCliffordForm p q)) :
    vecDot (realCliffordForm p q) m (realDual p q X) =
      realDual p q (vecWedge (realCliffordForm p q) m X) :=
  vecDot_cliffordDual (isOrthoᵢ_associated_realCliffordForm p q)
    (isUnit_realCliffordForm_basisFun p q) m X

theorem vecWedge_realDual (p q : ℕ) (m : Fin (p + q) → ℝ)
    (X : CliffordAlgebra (realCliffordForm p q)) :
    vecWedge (realCliffordForm p q) m (realDual p q X) =
      realDual p q (vecDot (realCliffordForm p q) m X) :=
  vecWedge_cliffordDual (isOrthoᵢ_associated_realCliffordForm p q)
    (isUnit_realCliffordForm_basisFun p q) m X

/-- Grade-`k` projection of `realDual p q X` for `k ≤ p + q`:
`⟨X * I⁻¹⟩ₖ = ⟨X⟩_{p + q - k} * I⁻¹`. -/
theorem gradeProj_realDual (p q : ℕ) {k : ℕ} (hk : k ≤ p + q)
    (X : CliffordAlgebra (realCliffordForm p q)) :
    gradeProj (realCliffordForm p q) k (realDual p q X) =
      realDual p q (gradeProj (realCliffordForm p q) (p + q - k) X) := by
  conv_lhs => rw [← sum_gradeProj_range (Pi.basisFun ℝ (Fin (p + q))) X]
  rw [Fintype.card_fin, map_sum, map_sum, Finset.sum_eq_single (p + q - k)]
  · have hmem := realDual_mem_gradeSubmodule p q (Nat.sub_le (p + q) k)
      (gradeProj_mem_gradeSubmodule (p + q - k) X)
    have hsub : p + q - (p + q - k) = k := by omega
    rw [hsub] at hmem
    exact gradeProj_eq_self_of_mem hmem
  · intro j hj hjk
    have hjle : j ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact gradeProj_eq_zero_of_mem (by omega)
      (realDual_mem_gradeSubmodule p q hjle (gradeProj_mem_gradeSubmodule j X))
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

end RealSignature

end Papers.arxiv_2308_01736

end

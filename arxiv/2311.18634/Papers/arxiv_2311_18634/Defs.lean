module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubrun, Jing Bai, "Maximal
   exponent of the Lorentz cones", arXiv:2311.18634, https://arxiv.org/abs/2311.18634, DOI:
   https://doi.org/10.5802/crmath.649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.ENat.Lattice
public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.Optimization.Conic.HermitianSemidefinite

/-!
# Core Definitions for Maximal Exponent of the Lorentz Cones

This module defines the mathematical objects from Aubrun and Bai, *Maximal exponent of the
Lorentz cones* (`arXiv:2311.18634`), using standard Lean axioms:

## Main declarations

* `lorentzCone`: the `n`-dimensional Lorentz cone in `EuclideanSpace ℝ (Fin n)`.
* `IsProperCone`, `IsConePositive`, `IsStrictlyConePositive`, `IsConePrimitive`,
  `primitivityIndex`, and `maximalExponent`: proper convex cones and cone primitivity.
* `soleHyperplane` and `IsSole`: affine hyperplanes and soles of a proper cone.
* `IsAffinePositive`, `affineIterate`, `IsStrictlyAffinePositive`, `IsAffinePrimitive`,
  `affinePrimitivityIndex`, and `affineMaximalExponent`: affine primitivity on convex sets.
* `unitBall`, `unitSphere`, `contactSet`, `IsSubsphere`, `IsEllipsoid`, and `latitudeCircle`:
  Euclidean unit ball, sphere, ellipsoid contact sets, subspheres, and circles of latitude.
* `psdCone`, `IsStrictlyPsdPositive`, `IsPsdPrimitive`, `psdPrimitivityIndex`, and
  `cpMaximalExponent`: complex positive semidefinite cone and completely positive exponent.

## Source correspondence

* Introduction (`main.tex:116-127`), Section 1 (`section:background`, `main.tex:129-186`),
  Section 2 (`section:upperbound`, `main.tex:196-215`), Section 3 (`section:lowerbound`,
  `main.tex:272-278`), and Section 4 (`section:qubits`, `main.tex:383-395`).

## Formalization Notes

* `IsEllipsoid`: defined as an affine image of `unitBall n` (`main.tex:211` states "linear image",
  while `main.tex:250-258` and `main.tex:268` use general affine images).
-/

namespace Papers.arxiv_2311_18634

public section

open scoped ComplexOrder

noncomputable section

/-! ### Lorentz cone -/

/-- The `n`-dimensional Lorentz cone (second-order cone) in `ℝ^n`:
`{(x_1, ..., x_n) ∈ ℝ^n | x_n ≥ (x_1^2 + ... + x_{n-1}^2)^(1/2)}`.
For `n = 1` this is `{x ∈ ℝ^1 | 0 ≤ x_0}`. -/
def lorentzCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | √(∑ i : Fin n, if i.val + 1 < n then (x i) ^ 2 else 0) ≤
    if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0}

lemma lorentzCone_def (n : ℕ) :
    lorentzCone n =
      {x : EuclideanSpace ℝ (Fin n) |
        √(∑ i : Fin n, if i.val + 1 < n then (x i) ^ 2 else 0) ≤
          if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0} := by
  rfl

@[simp]
lemma mem_lorentzCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lorentzCone n ↔
      √(∑ i : Fin n, if i.val + 1 < n then (x i) ^ 2 else 0) ≤
        if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 := by
  rfl

lemma mem_lorentzCone_succ_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ lorentzCone (m + 1) ↔
      √(∑ i : Fin m, (x i.castSucc) ^ 2) ≤ x (Fin.last m) := by
  rw [mem_lorentzCone_iff, dite_eq_left (Nat.succ_pos m)]
  have hsum :
      (∑ i : Fin (m + 1), if i.val + 1 < m + 1 then (x i) ^ 2 else 0) =
        ∑ i : Fin m, (x i.castSucc) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hsum]
  rfl

lemma mem_lorentzCone_one_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ lorentzCone 1 ↔ 0 ≤ x 0 := by
  rw [mem_lorentzCone_succ_iff (m := 0) (x := x)]
  simp

/-! ### Proper cones, primitivity, and maximal exponent -/

section ProperCones

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A subset `C` of a real normed vector space `V` is a proper cone if it is closed, a convex
cone (closed under addition and nonnegative scalar multiplication), salient (`C ∩ (-C) = {0}`),
and generating (`C - C = V`). -/
def IsProperCone (C : Set V) : Prop :=
  IsClosed C ∧
    (0 : V) ∈ C ∧
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
    (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) ∧
    (∀ x ∈ C, -x ∈ C → x = 0) ∧
    (∀ v : V, ∃ x ∈ C, ∃ y ∈ C, v = x - y)

lemma isProperCone_def (C : Set V) :
    IsProperCone C =
      (IsClosed C ∧
        (0 : V) ∈ C ∧
        (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
        (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) ∧
        (∀ x ∈ C, -x ∈ C → x = 0) ∧
        (∀ v : V, ∃ x ∈ C, ∃ y ∈ C, v = x - y)) := by
  rfl

lemma IsProperCone.isClosed {C : Set V} (hC : IsProperCone C) : IsClosed C := hC.1
lemma IsProperCone.zero_mem {C : Set V} (hC : IsProperCone C) : (0 : V) ∈ C := hC.2.1
lemma IsProperCone.add_mem {C : Set V} (hC : IsProperCone C) {x y : V} (hx : x ∈ C)
    (hy : y ∈ C) : x + y ∈ C := hC.2.2.1 x hx y hy
lemma IsProperCone.smul_mem {C : Set V} (hC : IsProperCone C) {x : V} (hx : x ∈ C)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ C := hC.2.2.2.1 x hx t ht
lemma IsProperCone.salient {C : Set V} (hC : IsProperCone C) {x : V} (hx : x ∈ C)
    (hnx : -x ∈ C) : x = 0 := hC.2.2.2.2.1 x hx hnx
lemma IsProperCone.generating {C : Set V} (hC : IsProperCone C) (v : V) :
    ∃ x ∈ C, ∃ y ∈ C, v = x - y := hC.2.2.2.2.2 v

lemma IsProperCone.convex {C : Set V} (hC : IsProperCone C) : Convex ℝ C := by
  intro x hx y hy a b ha hb _
  exact hC.add_mem (hC.smul_mem hx ha) (hC.smul_mem hy hb)

/-- A linear map `Ψ : V →ₗ[ℝ] V` is `C`-positive if `Ψ(C) ⊆ C`. -/
def IsConePositive (C : Set V) (Ψ : V →ₗ[ℝ] V) : Prop :=
  Set.MapsTo Ψ C C

lemma isConePositive_def (C : Set V) (Ψ : V →ₗ[ℝ] V) :
    IsConePositive C Ψ = Set.MapsTo Ψ C C := by
  rfl

@[simp]
lemma isConePositive_iff {C : Set V} {Ψ : V →ₗ[ℝ] V} :
    IsConePositive C Ψ ↔ ∀ x ∈ C, Ψ x ∈ C := by
  rfl

/-- A linear map `Ψ : V →ₗ[ℝ] V` is strictly `C`-positive if `Ψ(C \ {0}) ⊆ int(C)`. -/
def IsStrictlyConePositive (C : Set V) (Ψ : V →ₗ[ℝ] V) : Prop :=
  ∀ x ∈ C, x ≠ 0 → Ψ x ∈ interior C

lemma isStrictlyConePositive_def (C : Set V) (Ψ : V →ₗ[ℝ] V) :
    IsStrictlyConePositive C Ψ = ∀ x ∈ C, x ≠ 0 → Ψ x ∈ interior C := by
  rfl

@[simp]
lemma isStrictlyConePositive_iff {C : Set V} {Ψ : V →ₗ[ℝ] V} :
    IsStrictlyConePositive C Ψ ↔ ∀ x ∈ C, x ≠ 0 → Ψ x ∈ interior C := by
  rfl

/-- A linear map `Ψ : V →ₗ[ℝ] V` is `C`-primitive if it is `C`-positive and `Ψ ^ k` is
strictly `C`-positive for some integer `k ≥ 1`. -/
def IsConePrimitive (C : Set V) (Ψ : V →ₗ[ℝ] V) : Prop :=
  IsConePositive C Ψ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k)

lemma isConePrimitive_def (C : Set V) (Ψ : V →ₗ[ℝ] V) :
    IsConePrimitive C Ψ =
      (IsConePositive C Ψ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k)) := by
  rfl

@[simp]
lemma isConePrimitive_iff {C : Set V} {Ψ : V →ₗ[ℝ] V} :
    IsConePrimitive C Ψ ↔
      IsConePositive C Ψ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k) := by
  rfl

lemma IsConePrimitive.isConePositive {C : Set V} {Ψ : V →ₗ[ℝ] V} (h : IsConePrimitive C Ψ) :
    IsConePositive C Ψ :=
  h.1

private lemma sInf_pos_eq_iff {P : ℕ → Prop} (h : ∃ k, 0 < k ∧ P k) {k : ℕ} (hk : 0 < k) :
    sInf {m : ℕ | 0 < m ∧ P m} = k ↔ P k ∧ ∀ j, 0 < j → j < k → ¬ P j := by
  have hmem : sInf {m : ℕ | 0 < m ∧ P m} ∈ {m : ℕ | 0 < m ∧ P m} := Nat.sInf_mem h
  constructor
  · intro heq
    refine ⟨heq ▸ hmem.2, fun j hj hjk hpj ↦ ?_⟩
    have hle : sInf {m : ℕ | 0 < m ∧ P m} ≤ j := Nat.sInf_le ⟨hj, hpj⟩
    omega
  · rintro ⟨hpk, hmin⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨hk, hpk⟩
    · by_contra hlt
      push Not at hlt
      exact hmin _ hmem.1 hlt hmem.2

/-- The `C`-primitivity index `γ(C, Ψ)` of a `C`-primitive map `Ψ`: the smallest integer `k ≥ 1`
such that `Ψ ^ k` is strictly `C`-positive (totalized to `0` when no such `k` exists). -/
def primitivityIndex (C : Set V) (Ψ : V →ₗ[ℝ] V) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k)}

lemma primitivityIndex_def (C : Set V) (Ψ : V →ₗ[ℝ] V) :
    primitivityIndex C Ψ = sInf {k : ℕ | 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k)} := by
  rfl

lemma primitivityIndex_pos {C : Set V} {Ψ : V →ₗ[ℝ] V} (h : IsConePrimitive C Ψ) :
    0 < primitivityIndex C Ψ := by
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k)}) h.2).1

lemma isStrictlyConePositive_pow_primitivityIndex {C : Set V} {Ψ : V →ₗ[ℝ] V}
    (h : IsConePrimitive C Ψ) :
    IsStrictlyConePositive C (Ψ ^ primitivityIndex C Ψ) := by
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsStrictlyConePositive C (Ψ ^ k)}) h.2).2

lemma primitivityIndex_le {C : Set V} {Ψ : V →ₗ[ℝ] V}
    {k : ℕ} (hk : 0 < k) (hsp : IsStrictlyConePositive C (Ψ ^ k)) :
    primitivityIndex C Ψ ≤ k := by
  exact Nat.sInf_le ⟨hk, hsp⟩

lemma primitivityIndex_eq_iff {C : Set V} {Ψ : V →ₗ[ℝ] V} (h : IsConePrimitive C Ψ)
    {k : ℕ} (hk : 0 < k) :
    primitivityIndex C Ψ = k ↔
      IsStrictlyConePositive C (Ψ ^ k) ∧
        ∀ j, 0 < j → j < k → ¬ IsStrictlyConePositive C (Ψ ^ j) := by
  exact sInf_pos_eq_iff h.2 hk

/-- The maximal exponent `γ(C) ∈ ℕ∞` of a cone `C`: the supremum of `γ(C, Ψ)` over all
`C`-primitive linear maps `Ψ : V →ₗ[ℝ] V`. -/
def maximalExponent (C : Set V) : ℕ∞ :=
  ⨆ (Ψ : V →ₗ[ℝ] V) (_ : IsConePrimitive C Ψ), (primitivityIndex C Ψ : ℕ∞)

lemma maximalExponent_def (C : Set V) :
    maximalExponent C =
      ⨆ (Ψ : V →ₗ[ℝ] V) (_ : IsConePrimitive C Ψ), (primitivityIndex C Ψ : ℕ∞) := by
  rfl

lemma le_maximalExponent {C : Set V} {Ψ : V →ₗ[ℝ] V} (h : IsConePrimitive C Ψ) :
    (primitivityIndex C Ψ : ℕ∞) ≤ maximalExponent C :=
  le_iSup₂_of_le Ψ h le_rfl

lemma maximalExponent_le_iff {C : Set V} {m : ℕ∞} :
    maximalExponent C ≤ m ↔
      ∀ Ψ : V →ₗ[ℝ] V, IsConePrimitive C Ψ → (primitivityIndex C Ψ : ℕ∞) ≤ m := by
  simp only [maximalExponent, iSup_le_iff]

/-! ### Soles of a proper cone -/

/-- The affine hyperplane `{x ∈ V | f x = α}` determined by a continuous linear functional `f`
and scalar `α`. -/
def soleHyperplane (f : StrongDual ℝ V) (α : ℝ) : AffineSubspace ℝ V where
  carrier := {x : V | f x = α}
  smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
    change f (c • (p₁ - p₂) + p₃) = α
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
    rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

lemma soleHyperplane_def (f : StrongDual ℝ V) (α : ℝ) :
    (soleHyperplane f α : Set V) = {x : V | f x = α} := by
  rfl

@[simp]
lemma mem_soleHyperplane_iff {f : StrongDual ℝ V} {α : ℝ} {x : V} :
    x ∈ soleHyperplane f α ↔ f x = α := by
  rfl

/-- A sole of a proper cone `C ⊆ V` consists of an affine hyperplane `W = {x | f x = α}`
with `f ∈ interior (dualCone C)` and `α > 0`, together with the intersection `K = C ∩ W`
viewed as a subset of `W`. -/
def IsSole (C : Set V) (W : AffineSubspace ℝ V) (K : Set W) : Prop :=
  ∃ f ∈ interior (dualCone C), ∃ α : ℝ, 0 < α ∧
    W = soleHyperplane f α ∧ K = {x : W | (x : V) ∈ C}

lemma isSole_def (C : Set V) (W : AffineSubspace ℝ V) (K : Set W) :
    IsSole C W K =
      (∃ f ∈ interior (dualCone C), ∃ α : ℝ, 0 < α ∧
        W = soleHyperplane f α ∧ K = {x : W | (x : V) ∈ C}) := by
  rfl

end ProperCones

/-! ### Affine positivity, primitivity, and affine maximal exponent -/

section AffineAlgebra

variable {W V : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V W]

/-- An affine map `Φ : W →ᵃ[ℝ] W` is `K`-positive if `Φ(K) ⊆ K`. -/
def IsAffinePositive (K : Set W) (Φ : W →ᵃ[ℝ] W) : Prop :=
  Set.MapsTo Φ K K

lemma isAffinePositive_def (K : Set W) (Φ : W →ᵃ[ℝ] W) :
    IsAffinePositive K Φ = Set.MapsTo Φ K K := by
  rfl

@[simp]
lemma isAffinePositive_iff {K : Set W} {Φ : W →ᵃ[ℝ] W} :
    IsAffinePositive K Φ ↔ ∀ x ∈ K, Φ x ∈ K := by
  rfl

/-- The `k`-fold iterate of an affine endomorphism `Φ : W →ᵃ[ℝ] W`. -/
def affineIterate (Φ : W →ᵃ[ℝ] W) : ℕ → (W →ᵃ[ℝ] W)
  | 0 => AffineMap.id ℝ W
  | k + 1 => Φ.comp (affineIterate Φ k)

@[simp]
lemma affineIterate_zero (Φ : W →ᵃ[ℝ] W) : affineIterate Φ 0 = AffineMap.id ℝ W := by
  rfl

@[simp]
lemma affineIterate_succ (Φ : W →ᵃ[ℝ] W) (k : ℕ) :
    affineIterate Φ (k + 1) = Φ.comp (affineIterate Φ k) := by
  rfl

lemma affineIterate_one (Φ : W →ᵃ[ℝ] W) : affineIterate Φ 1 = Φ := by
  ext x; simp [affineIterate]

lemma affineIterate_apply (Φ : W →ᵃ[ℝ] W) (k : ℕ) (x : W) :
    affineIterate Φ k x = Φ^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [affineIterate_succ, AffineMap.comp_apply, ih, Function.iterate_succ_apply']

lemma affineIterate_add (Φ : W →ᵃ[ℝ] W) (m n : ℕ) :
    affineIterate Φ (m + n) = (affineIterate Φ m).comp (affineIterate Φ n) := by
  ext x
  simp only [affineIterate_apply, AffineMap.comp_apply, Function.iterate_add_apply]

lemma affineIterate_succ' (Φ : W →ᵃ[ℝ] W) (k : ℕ) :
    affineIterate Φ (k + 1) = (affineIterate Φ k).comp Φ := by
  rw [affineIterate_add, affineIterate_one]

end AffineAlgebra

section AffineExponent

variable {W V : Type*} [TopologicalSpace W] [AddCommGroup V] [Module ℝ V] [AddTorsor V W]

/-- An affine map `Φ : W →ᵃ[ℝ] W` is strictly `K`-positive if `Φ(K) ⊆ int(K)`. -/
def IsStrictlyAffinePositive (K : Set W) (Φ : W →ᵃ[ℝ] W) : Prop :=
  Set.MapsTo Φ K (interior K)

lemma isStrictlyAffinePositive_def (K : Set W) (Φ : W →ᵃ[ℝ] W) :
    IsStrictlyAffinePositive K Φ = Set.MapsTo Φ K (interior K) := by
  rfl

@[simp]
lemma isStrictlyAffinePositive_iff {K : Set W} {Φ : W →ᵃ[ℝ] W} :
    IsStrictlyAffinePositive K Φ ↔ ∀ x ∈ K, Φ x ∈ interior K := by
  rfl

/-- An affine map `Φ : W →ᵃ[ℝ] W` is `K`-primitive if it is `K`-positive and `Φ ^ k` is
strictly `K`-positive for some integer `k ≥ 1`. -/
def IsAffinePrimitive (K : Set W) (Φ : W →ᵃ[ℝ] W) : Prop :=
  IsAffinePositive K Φ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k)

lemma isAffinePrimitive_def (K : Set W) (Φ : W →ᵃ[ℝ] W) :
    IsAffinePrimitive K Φ =
      (IsAffinePositive K Φ ∧
        ∃ k : ℕ, 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k)) := by
  rfl

@[simp]
lemma isAffinePrimitive_iff {K : Set W} {Φ : W →ᵃ[ℝ] W} :
    IsAffinePrimitive K Φ ↔
      IsAffinePositive K Φ ∧
        ∃ k : ℕ, 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k) := by
  rfl

/-- The affine `K`-primitivity index `γ_aff(K, Φ)` of a `K`-primitive affine map `Φ`. -/
def affinePrimitivityIndex (K : Set W) (Φ : W →ᵃ[ℝ] W) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k)}

lemma affinePrimitivityIndex_def (K : Set W) (Φ : W →ᵃ[ℝ] W) :
    affinePrimitivityIndex K Φ =
      sInf {k : ℕ | 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k)} := by
  rfl

lemma affinePrimitivityIndex_pos {K : Set W} {Φ : W →ᵃ[ℝ] W} (h : IsAffinePrimitive K Φ) :
    0 < affinePrimitivityIndex K Φ := by
  exact (Nat.sInf_mem
    (s := {k : ℕ | 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k)}) h.2).1

lemma isStrictlyAffinePositive_iterate_affinePrimitivityIndex {K : Set W} {Φ : W →ᵃ[ℝ] W}
    (h : IsAffinePrimitive K Φ) :
    IsStrictlyAffinePositive K (affineIterate Φ (affinePrimitivityIndex K Φ)) := by
  exact (Nat.sInf_mem
    (s := {k : ℕ | 0 < k ∧ IsStrictlyAffinePositive K (affineIterate Φ k)}) h.2).2

lemma affinePrimitivityIndex_le {K : Set W} {Φ : W →ᵃ[ℝ] W}
    {k : ℕ} (hk : 0 < k) (hsp : IsStrictlyAffinePositive K (affineIterate Φ k)) :
    affinePrimitivityIndex K Φ ≤ k := by
  exact Nat.sInf_le ⟨hk, hsp⟩

lemma affinePrimitivityIndex_eq_iff {K : Set W} {Φ : W →ᵃ[ℝ] W} (h : IsAffinePrimitive K Φ)
    {k : ℕ} (hk : 0 < k) :
    affinePrimitivityIndex K Φ = k ↔
      IsStrictlyAffinePositive K (affineIterate Φ k) ∧
        ∀ j, 0 < j → j < k → ¬ IsStrictlyAffinePositive K (affineIterate Φ j) := by
  exact sInf_pos_eq_iff h.2 hk

/-- The affine maximal exponent `γ_aff(K) ∈ ℕ∞` of `K ⊆ W`. -/
def affineMaximalExponent (K : Set W) : ℕ∞ :=
  ⨆ (Φ : W →ᵃ[ℝ] W) (_ : IsAffinePrimitive K Φ), (affinePrimitivityIndex K Φ : ℕ∞)

lemma affineMaximalExponent_def (K : Set W) :
    affineMaximalExponent K =
      ⨆ (Φ : W →ᵃ[ℝ] W) (_ : IsAffinePrimitive K Φ),
        (affinePrimitivityIndex K Φ : ℕ∞) := by
  rfl

lemma le_affineMaximalExponent {K : Set W} {Φ : W →ᵃ[ℝ] W} (h : IsAffinePrimitive K Φ) :
    (affinePrimitivityIndex K Φ : ℕ∞) ≤ affineMaximalExponent K :=
  le_iSup₂_of_le Φ h le_rfl

lemma affineMaximalExponent_le_iff {K : Set W} {m : ℕ∞} :
    affineMaximalExponent K ≤ m ↔
      ∀ Φ : W →ᵃ[ℝ] W, IsAffinePrimitive K Φ → (affinePrimitivityIndex K Φ : ℕ∞) ≤ m := by
  simp only [affineMaximalExponent, iSup_le_iff]

end AffineExponent

/-! ### Euclidean ball, sphere, contact set, subsphere, ellipsoid, and latitude circles -/

/-- The closed Euclidean unit ball `B_n ⊆ ℝ^n`. -/
def unitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

lemma unitBall_def (n : ℕ) :
    unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rfl

@[simp]
lemma mem_unitBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBall n ↔ ‖x‖ ≤ 1 := by
  simp [unitBall]

/-- The Euclidean unit sphere `S^{n-1} = ∂B_n ⊆ ℝ^n`. -/
def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1

lemma unitSphere_def (n : ℕ) :
    unitSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rfl

@[simp]
lemma mem_unitSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSphere n ↔ ‖x‖ = 1 := by
  simp [unitSphere]

lemma interior_unitBall (n : ℕ) :
    interior (unitBall n) = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  cases n with
  | zero =>
    have huniv : unitBall 0 = Set.univ := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      simp [unitBall]
    rw [huniv, interior_univ]
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  | succ m =>
    exact interior_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) one_ne_zero

lemma mem_interior_unitBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (unitBall n) ↔ ‖x‖ < 1 := by
  rw [interior_unitBall]
  simp

/-- The contact set `C(Φ) = S^{n-1} ∩ Φ(S^{n-1})` of an affine map `Φ : ℝ^n → ℝ^n`. -/
def contactSet (n : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  unitSphere n ∩ Φ '' unitSphere n

lemma contactSet_def (n : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    contactSet n Φ = unitSphere n ∩ Φ '' unitSphere n := by
  rfl

@[simp]
lemma mem_contactSet_iff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ contactSet n Φ ↔ x ∈ unitSphere n ∧ ∃ y ∈ unitSphere n, Φ y = x := by
  simp [contactSet]

/-- A subset `A ⊆ S^{n-1}` is a subsphere if `A = S^{n-1} ∩ aff(A)`. -/
def IsSubsphere (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A ⊆ unitSphere n ∧
    A = unitSphere n ∩ (affineSpan ℝ A : Set (EuclideanSpace ℝ (Fin n)))

lemma isSubsphere_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubsphere n A =
      (A ⊆ unitSphere n ∧
        A = unitSphere n ∩ (affineSpan ℝ A : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- An ellipsoid in `ℝ^n` is an affine image of the unit ball `B_n`. -/
def IsEllipsoid (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n), E = Φ '' unitBall n

lemma isEllipsoid_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsEllipsoid n E =
      ∃ Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        E = Φ '' unitBall n := by
  rfl

lemma isEllipsoid_image_unitBall (n : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsEllipsoid n (Φ '' unitBall n) :=
  ⟨Φ, rfl⟩

/-- The circle of latitude `θ`: `E_{n,θ} = {x ∈ S^{n-1} | x_n = sin θ}`. -/
def latitudeCircle (n : ℕ) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ unitSphere n |
    (if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) = Real.sin θ}

lemma latitudeCircle_def (n : ℕ) (θ : ℝ) :
    latitudeCircle n θ =
      {x ∈ unitSphere n |
        (if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) = Real.sin θ} := by
  rfl

@[simp]
lemma mem_latitudeCircle_iff {n : ℕ} {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ latitudeCircle n θ ↔
      x ∈ unitSphere n ∧
        (if h : 0 < n then x ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) = Real.sin θ := by
  rfl

lemma mem_latitudeCircle_succ_iff {m : ℕ} {θ : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ latitudeCircle (m + 1) θ ↔ x ∈ unitSphere (m + 1) ∧ x (Fin.last m) = Real.sin θ := by
  rw [mem_latitudeCircle_iff, dite_eq_left (Nat.succ_pos m)]
  rfl

/-! ### Complex positive semidefinite cone and completely positive maximal exponent -/

/-- The cone `M_n^+` of positive semidefinite `n × n` complex matrices, viewed as the canonical
cone `ProperCone.hermPsdCone (Fin n)` inside the real Hilbert space
`Matrix.HermFrobenius (Fin n)`. -/
abbrev psdCone (n : ℕ) : Set (Matrix.HermFrobenius (Fin n)) :=
  (ProperCone.hermPsdCone (Fin n) : Set (Matrix.HermFrobenius (Fin n)))

lemma mem_psdCone_iff {n : ℕ} {A : Matrix.HermFrobenius (Fin n)} :
    A ∈ psdCone n ↔ A.toMatrix.PosSemidef := by
  exact ProperCone.mem_hermPsdCone_iff

/-- A `ℂ`-linear map `Φ : M_n(ℂ) →ₗ[ℂ] M_n(ℂ)` is strictly `M_n^+`-positive if it sends every
nonzero positive semidefinite matrix to a positive definite matrix. -/
def IsStrictlyPsdPositive {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → A ≠ 0 → (Φ A).PosDef

lemma isStrictlyPsdPositive_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsStrictlyPsdPositive Φ =
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → A ≠ 0 → (Φ A).PosDef := by
  rfl

@[simp]
lemma isStrictlyPsdPositive_iff {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} :
    IsStrictlyPsdPositive Φ ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → A ≠ 0 → (Φ A).PosDef := by
  rfl

/-- A `ℂ`-linear map `Φ : M_n(ℂ) →ₗ[ℂ] M_n(ℂ)` is `M_n^+`-primitive if it is positive and
`Φ ^ k` is strictly `M_n^+`-positive for some integer `k ≥ 1`. -/
def IsPsdPrimitive {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Matrix.IsPositiveMap Φ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k)

lemma isPsdPrimitive_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsPsdPrimitive Φ =
      (Matrix.IsPositiveMap Φ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k)) := by
  rfl

@[simp]
lemma isPsdPrimitive_iff {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} :
    IsPsdPrimitive Φ ↔
      Matrix.IsPositiveMap Φ ∧ ∃ k : ℕ, 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k) := by
  rfl

/-- The `M_n^+`-primitivity index `γ(M_n^+, Φ)` of an `M_n^+`-primitive `ℂ`-linear map `Φ`. -/
def psdPrimitivityIndex {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k)}

lemma psdPrimitivityIndex_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    psdPrimitivityIndex Φ = sInf {k : ℕ | 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k)} := by
  rfl

lemma psdPrimitivityIndex_pos {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} (h : IsPsdPrimitive Φ) :
    0 < psdPrimitivityIndex Φ := by
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k)}) h.2).1

lemma isStrictlyPsdPositive_pow_psdPrimitivityIndex {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} (h : IsPsdPrimitive Φ) :
    IsStrictlyPsdPositive (Φ ^ psdPrimitivityIndex Φ) := by
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsStrictlyPsdPositive (Φ ^ k)}) h.2).2

lemma psdPrimitivityIndex_le {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    {k : ℕ} (hk : 0 < k) (hsp : IsStrictlyPsdPositive (Φ ^ k)) :
    psdPrimitivityIndex Φ ≤ k := by
  exact Nat.sInf_le ⟨hk, hsp⟩

lemma psdPrimitivityIndex_eq_iff {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} (h : IsPsdPrimitive Φ)
    {k : ℕ} (hk : 0 < k) :
    psdPrimitivityIndex Φ = k ↔
      IsStrictlyPsdPositive (Φ ^ k) ∧
        ∀ j, 0 < j → j < k → ¬ IsStrictlyPsdPositive (Φ ^ j) := by
  exact sInf_pos_eq_iff h.2 hk

/-- The completely positive maximal exponent `γ^cp(M_n^+) ∈ ℕ∞`: the supremum of `γ(M_n^+, Φ)`
over all completely positive `M_n^+`-primitive maps `Φ : M_n(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
def cpMaximalExponent (n : ℕ) : ℕ∞ :=
  ⨆ (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (_ : Matrix.IsCompletelyPositiveMap Φ ∧ IsPsdPrimitive Φ),
    (psdPrimitivityIndex Φ : ℕ∞)

lemma cpMaximalExponent_def (n : ℕ) :
    cpMaximalExponent n =
      ⨆ (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
        (_ : Matrix.IsCompletelyPositiveMap Φ ∧ IsPsdPrimitive Φ),
        (psdPrimitivityIndex Φ : ℕ∞) := by
  rfl

lemma le_cpMaximalExponent {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hcp : Matrix.IsCompletelyPositiveMap Φ) (hp : IsPsdPrimitive Φ) :
    (psdPrimitivityIndex Φ : ℕ∞) ≤ cpMaximalExponent n :=
  le_iSup₂_of_le Φ ⟨hcp, hp⟩ le_rfl

lemma cpMaximalExponent_le_iff {n : ℕ} {m : ℕ∞} :
    cpMaximalExponent n ≤ m ↔
      ∀ Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        Matrix.IsCompletelyPositiveMap Φ → IsPsdPrimitive Φ →
          (psdPrimitivityIndex Φ : ℕ∞) ≤ m := by
  simp only [cpMaximalExponent, iSup_le_iff, and_imp]

end

end

end Papers.arxiv_2311_18634

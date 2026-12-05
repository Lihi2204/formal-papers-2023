module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Valjakas Djaljapayan, Yen-chi
   Roger Lin, Wei-Hsuan Yu, "Stability for hyperplane covers", arXiv:2306.07574,
   https://arxiv.org/abs/2306.07574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Atoms
public import PaperLib.Combinatorics.Polytope.CubeCover.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stability of Hyperplane Covers

This file establishes the foundational definitions for *Stability for hyperplane covers*
(Das, Djaljapayan, Lin, Yu, `arXiv:2306.07574`):

* Origin-avoiding affine hyperplanes in `ℝⁿ` (`IsOriginAvoidingHyperplane`) and their unique
  normal-vector parametrization `{x | c ⬝ᵥ x = 1}` (`hyperplaneSet`, `affineHyperplaneOfVec`,
  `existsUnique_vec_of_isOriginAvoidingHyperplane`).
* Characteristic vertices of subsets `S ⊆ Fin n` in the Boolean hypercube `Qⁿ = {0, 1}ⁿ` via
  `BooleanCube.vertex` (`cubePoint`), and the Clifton–Huang point, set, and hyperplane weights
  (`pointWeight`, `setWeight`, `hyperplaneWeight`, Definition 1.1).
* The total hypercube weight identity `∑_{S ≠ ∅} w(S) = H_n` (`sum_pointWeight_eq_harmonic`).
* Almost `k`-covers (`IsAlmostCover`) as multisets of origin-avoiding affine hyperplanes and the
  extremal function `f(n, k)` (`almostCoverMin`), together with nonemptiness and subadditivity.
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators Matrix
open PaperLib

/-! ### Origin-Avoiding Affine Hyperplanes -/

/-- The subset of `ℝⁿ` cut out by `∑ i, c i * x i = 1`, i.e., `c ⬝ᵥ x = 1`. -/
def hyperplaneSet {n : ℕ} (c : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | c ⬝ᵥ x = 1}

lemma hyperplaneSet_def {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneSet c = {x | c ⬝ᵥ x = 1} := by rfl

@[simp]
lemma mem_hyperplaneSet_iff {n : ℕ} {c x : Fin n → ℝ} :
    x ∈ hyperplaneSet c ↔ c ⬝ᵥ x = 1 := by rfl

/-- The affine subspace of `ℝⁿ` defined by `c ⬝ᵥ x = 1`, packaged as an
`AffineSubspace ℝ (Fin n → ℝ)`. When `c ≠ 0`, this is an affine hyperplane avoiding the origin. -/
def affineHyperplaneOfVec {n : ℕ} (c : Fin n → ℝ) : AffineSubspace ℝ (Fin n → ℝ) where
  carrier := hyperplaneSet c
  smul_vsub_vadd_mem' := by
    intro r p₁ p₂ p₃ hp₁ hp₂ hp₃
    change c ⬝ᵥ (r • (p₁ - p₂) + p₃) = 1
    simp only [mem_hyperplaneSet_iff] at hp₁ hp₂ hp₃
    simp [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, hp₁, hp₂, hp₃]

lemma affineHyperplaneOfVec_def {n : ℕ} (c : Fin n → ℝ) :
    (affineHyperplaneOfVec c : Set (Fin n → ℝ)) = hyperplaneSet c := by rfl

@[simp]
lemma mem_affineHyperplaneOfVec_iff {n : ℕ} {c x : Fin n → ℝ} :
    x ∈ affineHyperplaneOfVec c ↔ c ⬝ᵥ x = 1 := by rfl

lemma zero_notMem_affineHyperplaneOfVec {n : ℕ} (c : Fin n → ℝ) :
    (0 : Fin n → ℝ) ∉ affineHyperplaneOfVec c := by
  simp [mem_affineHyperplaneOfVec_iff]

/-- An affine hyperplane in `ℝⁿ` avoiding the origin: a nonempty affine subspace whose direction
is a codimension-`1` subspace (a coatom in `Submodule ℝ (Fin n → ℝ)`) and which does not contain
the origin `0`. -/
def IsOriginAvoidingHyperplane {n : ℕ} (H : AffineSubspace ℝ (Fin n → ℝ)) : Prop :=
  (H : Set (Fin n → ℝ)).Nonempty ∧ IsCoatom H.direction ∧ (0 : Fin n → ℝ) ∉ H

lemma isOriginAvoidingHyperplane_def {n : ℕ} (H : AffineSubspace ℝ (Fin n → ℝ)) :
    IsOriginAvoidingHyperplane H =
      ((H : Set (Fin n → ℝ)).Nonempty ∧ IsCoatom H.direction ∧ (0 : Fin n → ℝ) ∉ H) := by rfl

@[simp]
lemma isOriginAvoidingHyperplane_iff {n : ℕ} {H : AffineSubspace ℝ (Fin n → ℝ)} :
    IsOriginAvoidingHyperplane H ↔
      (H : Set (Fin n → ℝ)).Nonempty ∧ IsCoatom H.direction ∧ (0 : Fin n → ℝ) ∉ H := by rfl

/-- The linear functional `x ↦ c ⬝ᵥ x` on `Fin n → ℝ`. -/
private def dotLinearMap {n : ℕ} (c : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := c ⬝ᵥ x
  map_add' x y := dotProduct_add c x y
  map_smul' r x := by simp [dotProduct_smul]

private lemma dotLinearMap_surjective_of_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    Function.Surjective (dotLinearMap c) := by
  have hne : ∃ i : Fin n, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  rcases hne with ⟨i, hi⟩
  intro y
  refine ⟨Pi.single i (y / c i), ?_⟩
  change c ⬝ᵥ Pi.single i (y / c i) = y
  rw [dotProduct]
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_div_cancel₀ y hi

private lemma affineHyperplaneOfVec_nonempty_of_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    (affineHyperplaneOfVec c : Set (Fin n → ℝ)).Nonempty := by
  rcases dotLinearMap_surjective_of_ne_zero hc 1 with ⟨x, hx⟩
  exact ⟨x, hx⟩

private lemma direction_affineHyperplaneOfVec {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    (affineHyperplaneOfVec c).direction = LinearMap.ker (dotLinearMap c) := by
  rcases affineHyperplaneOfVec_nonempty_of_ne_zero hc with ⟨x₀, hx₀⟩
  have hx₀' : c ⬝ᵥ x₀ = 1 := hx₀
  ext v
  constructor
  · intro hv
    have hv' : v +ᵥ x₀ ∈ affineHyperplaneOfVec c :=
      AffineSubspace.vadd_mem_of_mem_direction hv hx₀
    have hv'' : c ⬝ᵥ (v + x₀) = 1 := hv'
    rw [dotProduct_add, hx₀'] at hv''
    change c ⬝ᵥ v = 0
    linarith
  · intro hv
    change c ⬝ᵥ v = 0 at hv
    have hmem : v + x₀ ∈ affineHyperplaneOfVec c := by
      rw [mem_affineHyperplaneOfVec_iff, dotProduct_add, hv, hx₀', zero_add]
    have hsub : (v + x₀) -ᵥ x₀ ∈ (affineHyperplaneOfVec c).direction :=
      AffineSubspace.vsub_mem_direction hmem hx₀
    simpa [vsub_eq_sub] using hsub

/-- Every nonzero coefficient vector `c : Fin n → ℝ` defines an origin-avoiding affine hyperplane
`{x | c ⬝ᵥ x = 1}`. -/
theorem isOriginAvoidingHyperplane_affineHyperplaneOfVec {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    IsOriginAvoidingHyperplane (affineHyperplaneOfVec c) := by
  refine ⟨affineHyperplaneOfVec_nonempty_of_ne_zero hc, ?_, zero_notMem_affineHyperplaneOfVec c⟩
  rw [direction_affineHyperplaneOfVec hc]
  exact LinearMap.isCoatom_ker_of_surjective (dotLinearMap_surjective_of_ne_zero hc)

/-- `affineHyperplaneOfVec` is injective on nonzero coefficient vectors. -/
theorem affineHyperplaneOfVec_injective {n : ℕ} {c₁ c₂ : Fin n → ℝ}
    (hc₁ : c₁ ≠ 0) (heq : affineHyperplaneOfVec c₁ = affineHyperplaneOfVec c₂) :
    c₁ = c₂ := by
  have hc₂ : c₂ ≠ 0 := by
    intro h0
    rcases affineHyperplaneOfVec_nonempty_of_ne_zero hc₁ with ⟨x, hx⟩
    rw [heq, h0] at hx
    simp [mem_affineHyperplaneOfVec_iff] at hx
  rcases affineHyperplaneOfVec_nonempty_of_ne_zero hc₁ with ⟨x₀, hx₀⟩
  have hx₀₁ : c₁ ⬝ᵥ x₀ = 1 := hx₀
  have hx₀₂ : c₂ ⬝ᵥ x₀ = 1 := by
    have : x₀ ∈ affineHyperplaneOfVec c₂ := heq ▸ hx₀
    exact this
  have hker : LinearMap.ker (dotLinearMap c₁) = LinearMap.ker (dotLinearMap c₂) := by
    rw [← direction_affineHyperplaneOfVec hc₁, ← direction_affineHyperplaneOfVec hc₂, heq]
  funext i
  let v : Fin n → ℝ := Pi.single i 1 - (c₁ i) • x₀
  have hv₁ : v ∈ LinearMap.ker (dotLinearMap c₁) := by
    change c₁ ⬝ᵥ (Pi.single i 1 - (c₁ i) • x₀) = 0
    rw [dotProduct_sub, dotProduct_smul, hx₀₁, smul_eq_mul, mul_one]
    simp [dotProduct, Pi.single_apply]
  have hv₂ : v ∈ LinearMap.ker (dotLinearMap c₂) := hker ▸ hv₁
  change c₂ ⬝ᵥ (Pi.single i 1 - (c₁ i) • x₀) = 0 at hv₂
  rw [dotProduct_sub, dotProduct_smul, hx₀₂, smul_eq_mul, mul_one] at hv₂
  have hsingle : c₂ ⬝ᵥ Pi.single i (1 : ℝ) = c₂ i := by
    simp [dotProduct, Pi.single_apply]
  rw [hsingle] at hv₂
  linarith

/-- Every origin-avoiding affine hyperplane `H` in `ℝⁿ` is of the form `affineHyperplaneOfVec c`
for a unique nonzero vector `c : Fin n → ℝ`. -/
theorem existsUnique_vec_of_isOriginAvoidingHyperplane {n : ℕ}
    {H : AffineSubspace ℝ (Fin n → ℝ)} (hH : IsOriginAvoidingHyperplane H) :
    ∃! c : Fin n → ℝ, c ≠ 0 ∧ H = affineHyperplaneOfVec c := by
  rcases hH with ⟨⟨x₀, hx₀⟩, hcoatom, h0⟩
  have hx₀_not_dir : x₀ ∉ H.direction := by
    intro hmem
    have hneg : (-x₀) +ᵥ x₀ ∈ H := AffineSubspace.vadd_mem_of_mem_direction (neg_mem hmem) hx₀
    rw [vadd_eq_add, neg_add_cancel] at hneg
    exact h0 hneg
  have hspan_top : H.direction ⊔ (ℝ ∙ x₀) = ⊤ := by
    apply hcoatom.2
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hx₀_le : (ℝ ∙ x₀) ≤ H.direction := by
      rw [heq]; exact le_sup_right
    exact hx₀_not_dir (hx₀_le (Submodule.mem_span_singleton_self x₀))
  have hdecomp : ∀ x : Fin n → ℝ, ∃! r : ℝ, x - r • x₀ ∈ H.direction := by
    intro x
    have hx_mem : x ∈ H.direction ⊔ (ℝ ∙ x₀) := by rw [hspan_top]; trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨v, hv, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    refine ⟨r, ?_, ?_⟩
    · simpa using hv
    · intro r' hr'
      have hdiff : (r - r') • x₀ ∈ H.direction := by
        have := sub_mem hr' (show v + r • x₀ - r • x₀ ∈ H.direction by simpa using hv)
        have heq : (v + r • x₀ - r' • x₀) - (v + r • x₀ - r • x₀) = (r - r') • x₀ := by
          rw [sub_smul]; abel
        rwa [heq] at this
      by_contra hne
      have hne' : r - r' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have := H.direction.smul_mem (r - r')⁻¹ hdiff
      rw [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
      exact hx₀_not_dir this
  choose φ hφ_mem hφ_uniq using hdecomp
  let c : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_add : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y
    symm
    apply hφ_uniq (x + y)
    have hsum := add_mem (hφ_mem x) (hφ_mem y)
    have heq : (x - φ x • x₀) + (y - φ y • x₀) = (x + y) - (φ x + φ y) • x₀ := by
      rw [add_smul]; abel
    rwa [heq] at hsum
  have hφ_smul : ∀ (a : ℝ) (x : Fin n → ℝ), φ (a • x) = a * φ x := by
    intro a x
    symm
    apply hφ_uniq (a • x)
    have hsm := H.direction.smul_mem a (hφ_mem x)
    have heq : a • (x - φ x • x₀) = a • x - (a * φ x) • x₀ := by
      rw [smul_sub, mul_smul]
    rwa [heq] at hsm
  have hφ_eq_dot : ∀ x : Fin n → ℝ, φ x = c ⬝ᵥ x := by
    intro x
    have hx_sum : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    have hsum_map : ∀ s : Finset (Fin n),
        φ (∑ i ∈ s, x i • Pi.single i (1 : ℝ)) = ∑ i ∈ s, x i * c i := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        symm
        exact hφ_uniq 0 0 (by simp)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hφ_add, hφ_smul, ih, Finset.sum_insert ha]
    rw [hsum_map Finset.univ]
    simp [dotProduct, mul_comm]
  have hφ_x₀ : φ x₀ = 1 := by
    symm
    apply hφ_uniq x₀ 1
    simp
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h1 := hφ_eq_dot x₀
    rw [hφ_x₀, hc0, zero_dotProduct] at h1
    norm_num at h1
  have hH_eq : H = affineHyperplaneOfVec c := by
    ext x
    rw [mem_affineHyperplaneOfVec_iff, ← hφ_eq_dot x]
    constructor
    · intro hx
      have hv : x - x₀ ∈ H.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₀
      exact (hφ_uniq x 1 (by simpa using hv)).symm
    · intro hφx
      have hv : x - x₀ ∈ H.direction := by
        have := hφ_mem x
        rwa [hφx, one_smul] at this
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hv hx₀
      simpa [vadd_eq_add] using hmem
  refine ⟨c, ⟨hc_ne, hH_eq⟩, ?_⟩
  intro c' ⟨_, hH_eq'⟩
  exact (affineHyperplaneOfVec_injective hc_ne (hH_eq.symm.trans hH_eq')).symm

/-! ### Boolean Hypercube Vertices and Clifton–Huang Weights -/

/-- The characteristic vector in `Qⁿ = {0, 1}ⁿ ⊆ ℝⁿ` of a subset `S ⊆ Fin n`, defined via the
canonical `BooleanCube.vertex` carrier. -/
def cubePoint {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  BooleanCube.vertex (fun i ↦ decide (i ∈ S))

lemma cubePoint_def {n : ℕ} (S : Finset (Fin n)) :
    cubePoint S = BooleanCube.vertex (fun i ↦ decide (i ∈ S)) := by rfl

@[simp]
lemma cubePoint_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    cubePoint S i = if i ∈ S then 1 else 0 := by
  simp [cubePoint, BooleanCube.vertex_apply]

lemma cubePoint_injective {n : ℕ} : Function.Injective (cubePoint (n := n)) := by
  intro S T hST
  ext i
  have hi := congrFun hST i
  simp only [cubePoint_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

@[simp]
lemma cubePoint_empty {n : ℕ} : cubePoint (∅ : Finset (Fin n)) = 0 := by
  ext i
  simp [cubePoint_apply]

lemma cubePoint_eq_zero_iff {n : ℕ} {S : Finset (Fin n)} :
    cubePoint S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    exact cubePoint_injective (h.trans cubePoint_empty.symm)
  · rintro rfl
    exact cubePoint_empty

@[simp]
lemma dotProduct_cubePoint {n : ℕ} (c : Fin n → ℝ) (S : Finset (Fin n)) :
    c ⬝ᵥ cubePoint S = ∑ i ∈ S, c i := by
  simp [dotProduct, cubePoint_apply, Finset.sum_ite_mem]

lemma cubePoint_mem_hyperplaneSet_iff {n : ℕ} {c : Fin n → ℝ} {S : Finset (Fin n)} :
    cubePoint S ∈ hyperplaneSet c ↔ ∑ i ∈ S, c i = 1 := by
  simp [mem_hyperplaneSet_iff]

lemma cubePoint_mem_affineHyperplaneOfVec_iff {n : ℕ} {c : Fin n → ℝ} {S : Finset (Fin n)} :
    cubePoint S ∈ affineHyperplaneOfVec c ↔ ∑ i ∈ S, c i = 1 := by
  simp [mem_affineHyperplaneOfVec_iff]

/-- The Clifton–Huang weight of a subset `S ⊆ Fin n` (Definition 1.1): for nonempty `S` with
`|S| = t`, `w(S) = 1 / (t * C(n, t))`, and `0` for `S = ∅`. -/
noncomputable def pointWeight (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S.Nonempty then ((S.card * n.choose S.card : ℕ) : ℝ)⁻¹ else 0

lemma pointWeight_def (n : ℕ) (S : Finset (Fin n)) :
    pointWeight n S =
      if S.Nonempty then ((S.card * n.choose S.card : ℕ) : ℝ)⁻¹ else 0 := by rfl

@[simp]
lemma pointWeight_empty (n : ℕ) : pointWeight n (∅ : Finset (Fin n)) = 0 := by
  simp [pointWeight]

lemma pointWeight_of_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    pointWeight n S = ((S.card * n.choose S.card : ℕ) : ℝ)⁻¹ := by
  simp [pointWeight, hS]

lemma pointWeight_nonneg (n : ℕ) (S : Finset (Fin n)) : 0 ≤ pointWeight n S := by
  unfold pointWeight
  split_ifs <;> positivity

lemma pointWeight_pos {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    0 < pointWeight n S := by
  rw [pointWeight_of_nonempty hS]
  have hcard : 0 < S.card := Finset.Nonempty.card_pos hS
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hch : 0 < n.choose S.card := Nat.choose_pos hle
  positivity

/-- The Clifton–Huang weight of a set `A ⊆ ℝⁿ` (Definition 1.1, eq. `eq:weight-at-most-1`):
the sum of `pointWeight n S` over all nonempty `S ⊆ Fin n` whose characteristic vector `cubePoint S`
lies in `A`. -/
noncomputable def setWeight (n : ℕ) (A : Set (Fin n → ℝ)) : ℝ :=
  by
    classical
    exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ cubePoint S ∈ A),
      pointWeight n S

lemma setWeight_def (n : ℕ) (A : Set (Fin n → ℝ)) :
    setWeight n A = by
      classical
      exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ cubePoint S ∈ A),
        pointWeight n S := by rfl

lemma setWeight_nonneg (n : ℕ) (A : Set (Fin n → ℝ)) : 0 ≤ setWeight n A := by
  classical
  rw [setWeight_def]
  exact Finset.sum_nonneg (fun S _ ↦ pointWeight_nonneg n S)

/-- The Clifton–Huang weight `w(h)` of the hyperplane `{x | c ⬝ᵥ x = 1}`. -/
noncomputable def hyperplaneWeight {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  setWeight n (hyperplaneSet c)

lemma hyperplaneWeight_def {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneWeight c = setWeight n (hyperplaneSet c) := by rfl

lemma hyperplaneWeight_eq_sum {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneWeight c = by
      classical
      exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ∑ i ∈ S, c i = 1),
        pointWeight n S := by
  classical
  rw [hyperplaneWeight_def, setWeight_def]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubePoint_mem_hyperplaneSet_iff]
  constructor
  · exact fun h ↦ h.2
  · intro hsum
    refine ⟨?_, hsum⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    norm_num at hsum

lemma hyperplaneWeight_eq_setWeight_affine {n : ℕ} (c : Fin n → ℝ) :
    hyperplaneWeight c = setWeight n (affineHyperplaneOfVec c : Set (Fin n → ℝ)) := by rfl

/-- The sum of weights over all nonzero vertices of `Qⁿ` equals the `n`-th harmonic number `H_n`. -/
theorem sum_pointWeight_eq_harmonic (n : ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty), pointWeight n S =
      (harmonic n : ℝ) := by
  have hpart :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty), pointWeight n S =
        ∑ t ∈ Finset.Icc 1 n,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, pointWeight n S := by
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hS
        exact ⟨S.card, ⟨Finset.Nonempty.card_pos hS, by simpa using Finset.card_le_univ S⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, _⟩, rfl⟩
        exact Finset.card_pos.mp (by omega)
    · intro t₁ _ t₂ _ hne
      change Disjoint ((Finset.univ : Finset (Fin n)).powersetCard t₁)
        ((Finset.univ : Finset (Fin n)).powersetCard t₂)
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  have hterm : ∀ t ∈ Finset.Icc 1 n,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, pointWeight n S = (t : ℝ)⁻¹ := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        pointWeight n S = ((t * n.choose t : ℕ) : ℝ)⁻¹ := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [pointWeight_of_nonempty (Finset.card_pos.mp (by omega)), hS.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch0 : (n.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht.2).ne'
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  clear hpart hterm
  induction n with
  | zero =>
    simp [harmonic_zero]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    push_cast
    rfl

/-! ### Almost `k`-Covers and the Extremal Function `f(n, k)` -/

/-- A multiset `ℋ` of nonzero normal vectors `c : Fin n → ℝ` (representing origin-avoiding affine
hyperplanes `{x | c ⬝ᵥ x = 1}` with multiplicity) is an *almost `k`-cover* of `Qⁿ` if every
nonzero vertex of `Qⁿ` is covered by at least `k` hyperplanes in `ℋ` counted with multiplicity. -/
def IsAlmostCover (n k : ℕ) (ℋ : Multiset (Fin n → ℝ)) : Prop :=
  by
    classical
    exact (∀ c ∈ ℋ, c ≠ 0) ∧
      ∀ S : Finset (Fin n), S.Nonempty → k ≤ (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card

lemma isAlmostCover_def (n k : ℕ) (ℋ : Multiset (Fin n → ℝ)) :
    IsAlmostCover n k ℋ = by
      classical
      exact ((∀ c ∈ ℋ, c ≠ 0) ∧
        ∀ S : Finset (Fin n), S.Nonempty → k ≤ (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card) := by
  rfl

lemma isAlmostCover_iff {n k : ℕ} {ℋ : Multiset (Fin n → ℝ)} :
    IsAlmostCover n k ℋ ↔ by
      classical
      exact (∀ c ∈ ℋ, c ≠ 0) ∧
        ∀ S : Finset (Fin n), S.Nonempty → k ≤ (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).card := by
  rfl

/-- Geometric formulation of an almost `k`-cover as a multiset of origin-avoiding affine
hyperplanes `H : AffineSubspace ℝ (Fin n → ℝ)`. -/
def IsGeometricAlmostCover (n k : ℕ) (ℋ : Multiset (AffineSubspace ℝ (Fin n → ℝ))) : Prop :=
  by
    classical
    exact (∀ H ∈ ℋ, IsOriginAvoidingHyperplane H) ∧
      ∀ S : Finset (Fin n), S.Nonempty → k ≤ (ℋ.filter (fun H ↦ cubePoint S ∈ H)).card

lemma isGeometricAlmostCover_def (n k : ℕ) (ℋ : Multiset (AffineSubspace ℝ (Fin n → ℝ))) :
    IsGeometricAlmostCover n k ℋ = by
      classical
      exact ((∀ H ∈ ℋ, IsOriginAvoidingHyperplane H) ∧
        ∀ S : Finset (Fin n), S.Nonempty → k ≤ (ℋ.filter (fun H ↦ cubePoint S ∈ H)).card) := by
  rfl

/-- Mapping a vector-parametrized almost `k`-cover via `affineHyperplaneOfVec` yields a geometric
almost `k`-cover of the same cardinality. -/
theorem isGeometricAlmostCover_map_affineHyperplaneOfVec {n k : ℕ}
    {ℋ : Multiset (Fin n → ℝ)} (hℋ : IsAlmostCover n k ℋ) :
    IsGeometricAlmostCover n k (ℋ.map affineHyperplaneOfVec) := by
  classical
  rw [isAlmostCover_iff] at hℋ
  rw [isGeometricAlmostCover_def]
  refine ⟨?_, ?_⟩
  · intro H hH
    rcases Multiset.mem_map.mp hH with ⟨c, hc, rfl⟩
    exact isOriginAvoidingHyperplane_affineHyperplaneOfVec (hℋ.1 c hc)
  · intro S hS
    have hfilt : (ℋ.map affineHyperplaneOfVec).filter (fun H ↦ cubePoint S ∈ H) =
        (ℋ.filter (fun c ↦ ∑ i ∈ S, c i = 1)).map affineHyperplaneOfVec := by
      rw [Multiset.filter_map]
      congr 1
      ext c
      simp
    rw [hfilt, Multiset.card_map]
    exact hℋ.2 S hS

/-- Conversely, every geometric almost `k`-cover pulls back to a vector-parametrized almost
`k`-cover of the same cardinality. -/
theorem exists_isAlmostCover_of_isGeometricAlmostCover {n k : ℕ}
    {ℋ : Multiset (AffineSubspace ℝ (Fin n → ℝ))} (hℋ : IsGeometricAlmostCover n k ℋ) :
    ∃ ℋ' : Multiset (Fin n → ℝ), ℋ'.card = ℋ.card ∧ IsAlmostCover n k ℋ' := by
  classical
  rw [isGeometricAlmostCover_def] at hℋ
  let pick : AffineSubspace ℝ (Fin n → ℝ) → (Fin n → ℝ) := fun H ↦
    if h : IsOriginAvoidingHyperplane H then
      (existsUnique_vec_of_isOriginAvoidingHyperplane h).exists.choose
    else 0
  have hpick : ∀ H ∈ ℋ, pick H ≠ 0 ∧ H = affineHyperplaneOfVec (pick H) := by
    intro H hH
    have hgood : IsOriginAvoidingHyperplane H := hℋ.1 H hH
    have hspec := (existsUnique_vec_of_isOriginAvoidingHyperplane hgood).exists.choose_spec
    have hval : pick H = (existsUnique_vec_of_isOriginAvoidingHyperplane hgood).exists.choose := by
      dsimp only [pick]
      split_ifs
      rfl
    rw [hval]
    exact hspec
  refine ⟨ℋ.map pick, Multiset.card_map pick ℋ, ?_⟩
  rw [isAlmostCover_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases Multiset.mem_map.mp hc with ⟨H, hH, rfl⟩
    exact (hpick H hH).1
  · intro S hS
    have hfilt : (ℋ.map pick).filter (fun c ↦ ∑ i ∈ S, c i = 1) =
        (ℋ.filter (fun H ↦ cubePoint S ∈ H)).map pick := by
      rw [Multiset.filter_map]
      congr 1
      apply Multiset.filter_congr
      intro H hH
      have hEq := (hpick H hH).2
      conv_rhs => rw [hEq]
      simp
    rw [hfilt, Multiset.card_map]
    exact hℋ.2 S hS

/-- Standard almost `k`-cover of `Qⁿ` using `k` copies of each coordinate hyperplane `x_i = 1`,
showing existence of almost `k`-covers of size `k * n`. -/
theorem exists_isAlmostCover (n k : ℕ) :
    ∃ ℋ : Multiset (Fin n → ℝ), ℋ.card = k * n ∧ IsAlmostCover n k ℋ := by
  classical
  let base : Multiset (Fin n → ℝ) := (Finset.univ : Finset (Fin n)).val.map (fun i ↦ Pi.single i 1)
  refine ⟨k • base, ?_, ?_⟩
  · simp [base]
  · rw [isAlmostCover_iff]
    refine ⟨?_, ?_⟩
    · intro c hc
      have hc' : c ∈ base := by
        rcases eq_or_ne k 0 with rfl | hk
        · simp at hc
        · exact (Multiset.mem_nsmul.mp hc).2
      rcases Multiset.mem_map.mp hc' with ⟨i, _, rfl⟩
      intro h0
      have hi := congrFun h0 i
      simp at hi
    · intro S hS
      rcases hS with ⟨i₀, hi₀⟩
      have hmem : Pi.single i₀ (1 : ℝ) ∈ base := by
        refine Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩
      have hsum : ∑ i ∈ S, (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i = 1 := by
        simp [Pi.single_apply, hi₀]
      have hle : k ≤ (k • base).count (Pi.single i₀ (1 : ℝ)) := by
        rw [Multiset.count_nsmul]
        have hpos : 1 ≤ base.count (Pi.single i₀ (1 : ℝ)) :=
          Multiset.count_pos.mpr hmem
        nlinarith
      have hcount_le : (k • base).count (Pi.single i₀ (1 : ℝ)) ≤
          ((k • base).filter (fun c ↦ ∑ i ∈ S, c i = 1)).card := by
        rw [← Multiset.count_filter_of_pos (p := fun c ↦ ∑ i ∈ S, c i = 1) hsum]
        exact Multiset.count_le_card _ _
      exact hle.trans hcount_le

/-- The minimum size `f(n, k)` of an almost `k`-cover of `Qⁿ`. -/
noncomputable def almostCoverMin (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ℋ : Multiset (Fin n → ℝ), ℋ.card = m ∧ IsAlmostCover n k ℋ}

lemma almostCoverMin_def (n k : ℕ) :
    almostCoverMin n k =
      sInf {m : ℕ | ∃ ℋ : Multiset (Fin n → ℝ), ℋ.card = m ∧ IsAlmostCover n k ℋ} := by rfl

/-- The set of cardinalities of almost `k`-covers of `Qⁿ` is always nonempty. -/
lemma almostCoverSizes_nonempty (n k : ℕ) :
    {m : ℕ | ∃ ℋ : Multiset (Fin n → ℝ), ℋ.card = m ∧ IsAlmostCover n k ℋ}.Nonempty := by
  rcases exists_isAlmostCover n k with ⟨ℋ, hcard, hcov⟩
  exact ⟨k * n, ℋ, hcard, hcov⟩

/-- There exists an optimal almost `k`-cover of `Qⁿ` of size `almostCoverMin n k`. -/
theorem exists_optimal_almostCover (n k : ℕ) :
    ∃ ℋ : Multiset (Fin n → ℝ), ℋ.card = almostCoverMin n k ∧ IsAlmostCover n k ℋ :=
  Nat.sInf_mem (almostCoverSizes_nonempty n k)

/-- Any almost `k`-cover of `Qⁿ` has size at least `almostCoverMin n k`. -/
theorem almostCoverMin_le_card {n k : ℕ} {ℋ : Multiset (Fin n → ℝ)} (hℋ : IsAlmostCover n k ℋ) :
    almostCoverMin n k ≤ ℋ.card :=
  Nat.sInf_le ⟨ℋ, rfl, hℋ⟩

/-- Lower-bound criterion for `almostCoverMin n k`: if every almost `k`-cover has cardinality at
least `m`, then `m ≤ almostCoverMin n k`. -/
theorem le_almostCoverMin {n k m : ℕ}
    (hm : ∀ ℋ : Multiset (Fin n → ℝ), IsAlmostCover n k ℋ → m ≤ ℋ.card) :
    m ≤ almostCoverMin n k := by
  rcases exists_optimal_almostCover n k with ⟨ℋ, hcard, hcov⟩
  rw [← hcard]
  exact hm ℋ hcov

/-- Geometric equivalence: `almostCoverMin n k` also equals the minimum cardinality of a
geometric almost `k`-cover by origin-avoiding affine hyperplanes. -/
theorem almostCoverMin_eq_geometric (n k : ℕ) :
    almostCoverMin n k =
      sInf {m : ℕ | ∃ ℋ : Multiset (AffineSubspace ℝ (Fin n → ℝ)),
        ℋ.card = m ∧ IsGeometricAlmostCover n k ℋ} := by
  rw [almostCoverMin_def]
  congr 1
  ext m
  constructor
  · rintro ⟨ℋ, hcard, hcov⟩
    exact ⟨ℋ.map affineHyperplaneOfVec, by simp [hcard],
      isGeometricAlmostCover_map_affineHyperplaneOfVec hcov⟩
  · rintro ⟨ℋ, hcard, hcov⟩
    rcases exists_isAlmostCover_of_isGeometricAlmostCover hcov with ⟨ℋ', hcard', hcov'⟩
    exact ⟨ℋ', hcard'.trans hcard, hcov'⟩

/-- Union of an almost `k`-cover and an almost `ℓ`-cover is an almost `(k + ℓ)`-cover. -/
theorem isAlmostCover_add {n k ℓ : ℕ} {ℋ₁ ℋ₂ : Multiset (Fin n → ℝ)}
    (h₁ : IsAlmostCover n k ℋ₁) (h₂ : IsAlmostCover n ℓ ℋ₂) :
    IsAlmostCover n (k + ℓ) (ℋ₁ + ℋ₂) := by
  classical
  rw [isAlmostCover_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · exact h₁.1 c h
    · exact h₂.1 c h
  · intro S hS
    rw [Multiset.filter_add, Multiset.card_add]
    exact Nat.add_le_add (h₁.2 S hS) (h₂.2 S hS)

/-- Subadditivity of the extremal function: `f(n, k + ℓ) ≤ f(n, k) + f(n, ℓ)`. -/
theorem almostCoverMin_add_le (n k ℓ : ℕ) :
    almostCoverMin n (k + ℓ) ≤ almostCoverMin n k + almostCoverMin n ℓ := by
  rcases exists_optimal_almostCover n k with ⟨ℋ₁, hcard₁, hcov₁⟩
  rcases exists_optimal_almostCover n ℓ with ⟨ℋ₂, hcard₂, hcov₂⟩
  calc almostCoverMin n (k + ℓ)
      ≤ (ℋ₁ + ℋ₂).card := almostCoverMin_le_card (isAlmostCover_add hcov₁ hcov₂)
    _ = ℋ₁.card + ℋ₂.card := Multiset.card_add ℋ₁ ℋ₂
    _ = almostCoverMin n k + almostCoverMin n ℓ := by rw [hcard₁, hcard₂]

/-- Iterated subadditivity: `f(n, k + m * d) ≤ f(n, k) + m * f(n, d)`. -/
theorem almostCoverMin_add_mul_le (n k d m : ℕ) :
    almostCoverMin n (k + m * d) ≤ almostCoverMin n k + m * almostCoverMin n d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : k + (m + 1) * d = (k + m * d) + d := by ring
    rw [h1]
    calc almostCoverMin n ((k + m * d) + d)
        ≤ almostCoverMin n (k + m * d) + almostCoverMin n d := almostCoverMin_add_le n _ d
      _ ≤ (almostCoverMin n k + m * almostCoverMin n d) + almostCoverMin n d :=
          Nat.add_le_add_right ih _
      _ = almostCoverMin n k + (m + 1) * almostCoverMin n d := by ring

end

end Papers.arxiv_2306_07574

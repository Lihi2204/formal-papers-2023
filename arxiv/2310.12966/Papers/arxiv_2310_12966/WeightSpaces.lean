module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.InvariantsAndCocycles
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weight-Plane Decomposition and Invariant Bivectors

This module formalizes the weight-plane decomposition and invariant bivector characterization from
Section 2 of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie
Groups* (`arXiv:2310.12966v2`, lines 153–233), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.sSubspace`, `zSubspace`, `aSubspace`, `weightPlane`, `uSubspace`,
  `sEllSubspace`: Milnor and weight-plane subspaces of `FlatLieAlgebra k₀ l₀ m Λ`.
* `Papers.arxiv_2310_12966.weightFunctional`, `planeComplexStruct`, `areaBivector`: weight
  functionals `λ_ℓ`, orthogonal complex structures `J_ℓ`, and area bivectors `ω_ℓ`.
* `Papers.arxiv_2310_12966.IsMultiplicityFreeWeights`, `IsV2Nondegenerate`,
  `IsStrictlyNonresonant`: nondegeneracy and nonresonance conditions (Definition 2.3 and `(H1)`).
* `Papers.arxiv_2310_12966.wedge2ZSubspace`, `wedge2ASubspace`, `areaBivectorSpan`,
  `sInvariantWedge2`: bivector subspaces for Proposition 2.5.

## Main results

* `Papers.arxiv_2310_12966.planeComplexStruct_sq_on_plane`, `planeComplexStruct_skew_metric`,
  `bracket_s_weightPlane`: properties of `J_ℓ` and the weight action `[s, v] = λ_ℓ(s) J_ℓ v`.
* `Papers.arxiv_2310_12966.prop_inv2_v2`, `disjoint_wedge2ZSubspace_areaBivectorSpan`,
  `sInvariantWedge2_eq`: invariant bivectors (Proposition 2.5) and `s`-invariant bivectors.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Subspaces and Weight-Plane Structure -/

section WeightPlaneStructure

variable (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)

/-- The abelian Cartan-like subspace `s = span {s_i}` of `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] noncomputable def sSubspace : Submodule ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  Submodule.span ℝ (Set.range (sVec k₀ l₀ m Λ))

/-- The central subspace `z = span {z_j}` of `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] noncomputable def zSubspace : Submodule ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  Submodule.span ℝ (Set.range (zVec k₀ l₀ m Λ))

/-- The abelian subalgebra `a := s ⊕ z` of `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] noncomputable def aSubspace : Submodule ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  sSubspace k₀ l₀ m Λ ⊔ zSubspace k₀ l₀ m Λ

/-- The `ℓ`-th weight plane `P_ℓ = span {d_{2ℓ-1}, d_{2ℓ}}` of `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] noncomputable def weightPlane (ℓ : Fin m) : Submodule ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  Submodule.span ℝ {dOdd k₀ l₀ m Λ ℓ, dEven k₀ l₀ m Λ ℓ}

/-- The commutator ideal `u = span {d_{2ℓ-1}, d_{2ℓ} | ℓ : Fin m}`. -/
@[expose] noncomputable def uSubspace : Submodule ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  Submodule.span ℝ (Set.range (dOdd k₀ l₀ m Λ) ∪ Set.range (dEven k₀ l₀ m Λ))

variable {k₀ l₀ m Λ}

theorem sVec_mem_sSubspace (i : Fin k₀) : sVec k₀ l₀ m Λ i ∈ sSubspace k₀ l₀ m Λ :=
  Submodule.subset_span ⟨i, rfl⟩

theorem zVec_mem_zSubspace (j : Fin l₀) : zVec k₀ l₀ m Λ j ∈ zSubspace k₀ l₀ m Λ :=
  Submodule.subset_span ⟨j, rfl⟩

theorem sVec_mem_aSubspace (i : Fin k₀) : sVec k₀ l₀ m Λ i ∈ aSubspace k₀ l₀ m Λ :=
  Submodule.mem_sup_left (sVec_mem_sSubspace i)

theorem zVec_mem_aSubspace (j : Fin l₀) : zVec k₀ l₀ m Λ j ∈ aSubspace k₀ l₀ m Λ :=
  Submodule.mem_sup_right (zVec_mem_zSubspace j)

theorem mem_aSubspace_iff {x : FlatLieAlgebra k₀ l₀ m Λ} :
    x ∈ aSubspace k₀ l₀ m Λ ↔ x ∈ sSubspace k₀ l₀ m Λ ⊔ zSubspace k₀ l₀ m Λ :=
  Iff.rfl

theorem dOdd_mem_weightPlane (ℓ : Fin m) : dOdd k₀ l₀ m Λ ℓ ∈ weightPlane k₀ l₀ m Λ ℓ :=
  Submodule.subset_span (by simp)

theorem dEven_mem_weightPlane (ℓ : Fin m) : dEven k₀ l₀ m Λ ℓ ∈ weightPlane k₀ l₀ m Λ ℓ :=
  Submodule.subset_span (by simp)

theorem dOdd_mem_uSubspace (ℓ : Fin m) : dOdd k₀ l₀ m Λ ℓ ∈ uSubspace k₀ l₀ m Λ :=
  Submodule.subset_span (Or.inl ⟨ℓ, rfl⟩)

theorem dEven_mem_uSubspace (ℓ : Fin m) : dEven k₀ l₀ m Λ ℓ ∈ uSubspace k₀ l₀ m Λ :=
  Submodule.subset_span (Or.inr ⟨ℓ, rfl⟩)

theorem weightPlane_le_uSubspace (ℓ : Fin m) : weightPlane k₀ l₀ m Λ ℓ ≤ uSubspace k₀ l₀ m Λ :=
  Submodule.span_le.mpr <| by
    rintro x (rfl | rfl)
    · exact dOdd_mem_uSubspace ℓ
    · exact dEven_mem_uSubspace ℓ

theorem uSubspace_eq_iSup_weightPlane :
    uSubspace k₀ l₀ m Λ = ⨆ ℓ : Fin m, weightPlane k₀ l₀ m Λ ℓ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun ℓ ↦ weightPlane_le_uSubspace ℓ)
  rintro x (⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩)
  · exact Submodule.mem_iSup_of_mem ℓ (dOdd_mem_weightPlane ℓ)
  · exact Submodule.mem_iSup_of_mem ℓ (dEven_mem_weightPlane ℓ)

theorem bracket_eq_zero_of_mem_sSubspace {x y : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ sSubspace k₀ l₀ m Λ) (hy : y ∈ sSubspace k₀ l₀ m Λ) : ⁅x, y⁆ = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [smul_lie, ha, smul_zero]) hx
  rintro _ ⟨i, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [lie_smul, ha, smul_zero]) hy
  rintro _ ⟨j, rfl⟩; exact bracket_sVec_sVec k₀ l₀ m Λ i j

theorem bracket_eq_zero_of_mem_aSubspace {x y : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ aSubspace k₀ l₀ m Λ) (hy : y ∈ aSubspace k₀ l₀ m Λ) : ⁅x, y⁆ = 0 := by
  have hzL : ∀ z ∈ zSubspace k₀ l₀ m Λ, ∀ w : FlatLieAlgebra k₀ l₀ m Λ, ⁅z, w⁆ = 0 := fun z hz w ↦
    Submodule.span_induction (by rintro _ ⟨j, rfl⟩; exact bracket_zVec_left k₀ l₀ m Λ j w)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [smul_lie, ha, smul_zero]) hz
  rw [aSubspace, Submodule.mem_sup] at hx hy
  rcases hx with ⟨sx, hsx, zx, hzx, rfl⟩; rcases hy with ⟨sy, hsy, zy, hzy, rfl⟩
  have hzR : ⁅sx, zy⁆ = 0 := by rw [← lie_skew, hzL zy hzy sx, neg_zero]
  rw [add_lie, lie_add, lie_add, bracket_eq_zero_of_mem_sSubspace hsx hsy, hzR,
    hzL zx hzx sy, hzL zx hzx zy, add_zero, add_zero]

/-- The `ℓ`-th weight functional `λ_ℓ : g → ℝ`, sending `x ↦ ∑ i, Λ ℓ i * x (Sum.inl i)`. -/
def weightFunctional (Λ : Matrix (Fin m) (Fin k₀) ℝ) (ℓ : Fin m) :
    Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x := ∑ i : Fin k₀, Λ ℓ i * x (Sum.inl i)
  map_add' x y := by
    change ∑ i : Fin k₀, Λ ℓ i * (x (Sum.inl i) + y (Sum.inl i)) = _
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change ∑ i : Fin k₀, Λ ℓ i * (c * x (Sum.inl i)) = c * _
    simp only [mul_left_comm, Finset.mul_sum]

theorem weightFunctional_apply (ℓ : Fin m) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    weightFunctional Λ ℓ x = ∑ i : Fin k₀, Λ ℓ i * x (Sum.inl i) := by
  rw [weightFunctional]; rfl

@[simp] theorem weightFunctional_sVec (ℓ : Fin m) (i : Fin k₀) :
    weightFunctional Λ ℓ (sVec k₀ l₀ m Λ i) = Λ ℓ i := by
  simp [weightFunctional_apply, sVec_apply]

@[simp] theorem weightFunctional_zVec (ℓ : Fin m) (j : Fin l₀) :
    weightFunctional Λ ℓ (zVec k₀ l₀ m Λ j) = 0 := by
  simp [weightFunctional_apply, zVec_apply]

@[simp] theorem weightFunctional_dOdd (ℓ k : Fin m) :
    weightFunctional Λ ℓ (dOdd k₀ l₀ m Λ k) = 0 := by
  simp [weightFunctional_apply, dOdd_apply]

@[simp] theorem weightFunctional_dEven (ℓ k : Fin m) :
    weightFunctional Λ ℓ (dEven k₀ l₀ m Λ k) = 0 := by
  simp [weightFunctional_apply, dEven_apply]

variable (k₀ l₀ m Λ) in
/-- Orthogonal complex structure `J_ℓ : End(g)` supported on `P_ℓ`:
`J_ℓ(d_{2ℓ-1}) = d_{2ℓ}`, `J_ℓ(d_{2ℓ}) = -d_{2ℓ-1}`, and `0` on all other basis vectors. -/
noncomputable def planeComplexStruct (ℓ : Fin m) : Module.End ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  (dOddDual k₀ l₀ m Λ ℓ).smulRight (dEven k₀ l₀ m Λ ℓ) -
  (dEvenDual k₀ l₀ m Λ ℓ).smulRight (dOdd k₀ l₀ m Λ ℓ)

theorem planeComplexStruct_apply (ℓ : Fin m) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    planeComplexStruct k₀ l₀ m Λ ℓ x =
      x (Sum.inr (Sum.inr (ℓ, 0))) • dEven k₀ l₀ m Λ ℓ -
      x (Sum.inr (Sum.inr (ℓ, 1))) • dOdd k₀ l₀ m Λ ℓ := by
  simp [planeComplexStruct]

@[simp] theorem planeComplexStruct_sVec (ℓ : Fin m) (i : Fin k₀) :
    planeComplexStruct k₀ l₀ m Λ ℓ (sVec k₀ l₀ m Λ i) = 0 := by
  simp [planeComplexStruct_apply]

@[simp] theorem planeComplexStruct_zVec (ℓ : Fin m) (j : Fin l₀) :
    planeComplexStruct k₀ l₀ m Λ ℓ (zVec k₀ l₀ m Λ j) = 0 := by
  simp [planeComplexStruct_apply]

@[simp] theorem planeComplexStruct_dOdd (ℓ k : Fin m) :
    planeComplexStruct k₀ l₀ m Λ ℓ (dOdd k₀ l₀ m Λ k) =
      if k = ℓ then dEven k₀ l₀ m Λ ℓ else 0 := by
  by_cases h : k = ℓ <;> simp [planeComplexStruct_apply, h]

@[simp] theorem planeComplexStruct_dEven (ℓ k : Fin m) :
    planeComplexStruct k₀ l₀ m Λ ℓ (dEven k₀ l₀ m Λ k) =
      if k = ℓ then -dOdd k₀ l₀ m Λ ℓ else 0 := by
  by_cases h : k = ℓ <;> simp [planeComplexStruct_apply, h]

/-- `J_ℓ^2 = -id` on the weight plane `P_ℓ`. -/
theorem planeComplexStruct_sq_on_plane (ℓ : Fin m) {v : FlatLieAlgebra k₀ l₀ m Λ}
    (hv : v ∈ weightPlane k₀ l₀ m Λ ℓ) :
    planeComplexStruct k₀ l₀ m Λ ℓ (planeComplexStruct k₀ l₀ m Λ ℓ v) = -v := by
  refine Submodule.span_induction (by rintro x (rfl | rfl) <;> simp)
    (by rw [map_zero, map_zero, neg_zero])
    (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, neg_add])
    (fun _ _ _ ha ↦ by rw [map_smul, map_smul, ha, smul_neg]) hv

/-- `J_ℓ` is skew-symmetric with respect to `flatLieMetric`. -/
theorem planeComplexStruct_skew_metric (ℓ : Fin m) (v w : FlatLieAlgebra k₀ l₀ m Λ) :
    flatLieMetric k₀ l₀ m Λ (planeComplexStruct k₀ l₀ m Λ ℓ v) w =
      -flatLieMetric k₀ l₀ m Λ v (planeComplexStruct k₀ l₀ m Λ ℓ w) := by
  have hmetric_odd : ∀ x : FlatLieAlgebra k₀ l₀ m Λ,
      flatLieMetric k₀ l₀ m Λ (dOdd k₀ l₀ m Λ ℓ) x = x (Sum.inr (Sum.inr (ℓ, 0))) := fun x ↦ by
    simp [flatLieMetric_apply, dOdd_apply, ite_mul]
  have hmetric_even : ∀ x : FlatLieAlgebra k₀ l₀ m Λ,
      flatLieMetric k₀ l₀ m Λ (dEven k₀ l₀ m Λ ℓ) x = x (Sum.inr (Sum.inr (ℓ, 1))) := fun x ↦ by
    simp [flatLieMetric_apply, dEven_apply, ite_mul]
  have hsym : ∀ x y : FlatLieAlgebra k₀ l₀ m Λ,
      flatLieMetric k₀ l₀ m Λ x y = flatLieMetric k₀ l₀ m Λ y x := fun x y ↦ by
    simp only [flatLieMetric_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [planeComplexStruct_apply, planeComplexStruct_apply, map_sub, LinearMap.sub_apply,
    map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    hmetric_even, hmetric_odd, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hsym v (dEven k₀ l₀ m Λ ℓ), hsym v (dOdd k₀ l₀ m Λ ℓ), hmetric_even, hmetric_odd]
  ring

/-- Weight-action identity (`eq:weightaction`): for `s ∈ sSubspace` and `v ∈ weightPlane ℓ`,
`[s, v] = λ_ℓ(s) • J_ℓ v`. -/
theorem bracket_s_weightPlane (ℓ : Fin m) {s v : FlatLieAlgebra k₀ l₀ m Λ}
    (hs : s ∈ sSubspace k₀ l₀ m Λ) (hv : v ∈ weightPlane k₀ l₀ m Λ ℓ) :
    ⁅s, v⁆ = weightFunctional Λ ℓ s • planeComplexStruct k₀ l₀ m Λ ℓ v := by
  refine Submodule.span_induction ?_ (by rw [zero_lie, map_zero, zero_smul])
    (fun _ _ _ _ ha hb ↦ by rw [add_lie, ha, hb, map_add, add_smul])
    (fun _ _ _ ha ↦ by rw [smul_lie, ha, map_smul, smul_eq_mul, mul_smul]) hs
  rintro _ ⟨i, rfl⟩
  refine Submodule.span_induction (by rintro x (rfl | rfl) <;> simp)
    (by rw [lie_zero, map_zero, smul_zero])
    (fun _ _ _ _ ha hb ↦ by rw [lie_add, ha, hb, map_add, smul_add])
    (fun _ _ _ ha ↦ by rw [lie_smul, ha, map_smul, smul_comm]) hv

variable (k₀ l₀ m Λ) in
/-- Oriented area bivector `ω_ℓ := d_{2ℓ-1} ∧ d_{2ℓ}` of the `ℓ`-th weight plane. -/
@[expose] noncomputable def areaBivector (ℓ : Fin m) : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
  wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)

theorem areaBivector_eq (ℓ : Fin m) :
    areaBivector k₀ l₀ m Λ ℓ = wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ) :=
  rfl

variable (k₀ l₀ m Λ) in
/-- Subspace `s_ℓ := {s ∈ s | ∀ ℓ' ≠ ℓ, λ_{ℓ'}(s) = 0}` (`eq:s-ell`). -/
noncomputable def sEllSubspace (ℓ : Fin m) : Submodule ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  carrier := {s | s ∈ sSubspace k₀ l₀ m Λ ∧ ∀ ℓ' : Fin m, ℓ' ≠ ℓ → weightFunctional Λ ℓ' s = 0}
  add_mem' {a b} ha hb :=
    ⟨Submodule.add_mem _ ha.1 hb.1, fun ℓ' h ↦ by rw [map_add, ha.2 ℓ' h, hb.2 ℓ' h, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ map_zero _⟩
  smul_mem' c {a} ha :=
    ⟨Submodule.smul_mem _ c ha.1, fun ℓ' h ↦ by rw [map_smul, ha.2 ℓ' h, smul_zero]⟩

theorem mem_sEllSubspace_iff (ℓ : Fin m) {s : FlatLieAlgebra k₀ l₀ m Λ} :
    s ∈ sEllSubspace k₀ l₀ m Λ ℓ ↔
      s ∈ sSubspace k₀ l₀ m Λ ∧ ∀ ℓ' : Fin m, ℓ' ≠ ℓ → weightFunctional Λ ℓ' s = 0 := Iff.rfl

end WeightPlaneStructure

/-! ### 2. Nondegeneracy Conditions (Definition 2.3 and Hypothesis (H1)) -/

section Nondegeneracy

/-- Hypothesis `(H1)` / clause `(a)` of Definition 2.3: `λ_i ≠ ± λ_j` for `i ≠ j`. -/
@[expose] def IsMultiplicityFreeWeights {k₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ) : Prop :=
  IsNondegenerateCharMatrix Λ

/-- Definition 2.3 (`def:nondeg`): multiplicity-free weights together with absence of ternary
resonances `λ_k = a λ_i + b λ_j` (`a, b ∈ {-1, 0, 1}`) for pairwise distinct `i, j, k`. -/
@[expose] def IsV2Nondegenerate {k₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ) : Prop :=
  IsNondegenerateCharMatrix Λ ∧
    ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      ∀ a b : ℝ, (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
        Λ k ≠ a • Λ i + b • Λ j

/-- Strict nonresonance strengthening Definition 2.3 by excluding `λ_j = ± 2 λ_i` for `i ≠ j`. -/
@[expose] def IsStrictlyNonresonant {k₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ) : Prop :=
  IsV2Nondegenerate Λ ∧
    ∀ i j : Fin m, i ≠ j → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → Λ j ≠ (2 * ε) • Λ i

end Nondegeneracy

/-! ### 3. Proposition 2.5 (Invariant Bivectors) and `s`-Invariant Bivectors -/

section BivectorInvariants

variable (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)

/-- Subspace `⋀^2 z` spanned by bivectors `z_i ∧ z_j`. -/
noncomputable def wedge2ZSubspace : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {r | ∃ i j : Fin l₀, r = wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j)}

/-- Subspace `⋀^2 a` spanned by bivectors `x ∧ y` with `x, y ∈ a`. -/
noncomputable def wedge2ASubspace : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {r | ∃ x ∈ aSubspace k₀ l₀ m Λ, ∃ y ∈ aSubspace k₀ l₀ m Λ, r = wedge2 (R := ℝ) x y}

/-- Subspace `⊕_ℓ ℝ ω_ℓ` spanned by the weight-plane area bivectors. -/
noncomputable def areaBivectorSpan : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ (Set.range (areaBivector k₀ l₀ m Λ))

/-- Subspace `(⋀^2 g)^s` of `s`-invariant bivectors. -/
noncomputable def sInvariantWedge2 : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) where
  carrier := {r | ∀ i : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) r = 0}
  add_mem' {a b} ha hb i := by change adWedge2 (sVec k₀ l₀ m Λ i) (a + b) = 0; simp [ha i, hb i]
  zero_mem' i := by change adWedge2 (sVec k₀ l₀ m Λ i) 0 = 0; simp
  smul_mem' c {a} ha i := by change adWedge2 (sVec k₀ l₀ m Λ i) (c • a) = 0; simp [ha i]

variable {k₀ l₀ m Λ}

theorem mem_sInvariantWedge2_iff {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)} :
    r ∈ sInvariantWedge2 k₀ l₀ m Λ ↔ ∀ i : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) r = 0 :=
  Iff.rfl

/-- Each weight-plane area bivector `ω_ℓ` belongs to `areaBivectorSpan`. -/
theorem areaBivector_mem_areaBivectorSpan (ℓ : Fin m) :
    areaBivector k₀ l₀ m Λ ℓ ∈ areaBivectorSpan k₀ l₀ m Λ :=
  Submodule.subset_span ⟨ℓ, rfl⟩

/-- Submodule inclusion characterization for `areaBivectorSpan`. -/
theorem areaBivectorSpan_le_iff {S : Submodule ℝ (⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))} :
    areaBivectorSpan k₀ l₀ m Λ ≤ S ↔ ∀ ℓ : Fin m, areaBivector k₀ l₀ m Λ ℓ ∈ S := by
  rw [areaBivectorSpan, Submodule.span_le, Set.range_subset_iff]
  rfl

/-- When `dim z ≤ 1`, `⋀^2 z` is trivial (`⊥`). -/
theorem wedge2ZSubspace_eq_bot_of_l0_le_one (hl : l₀ ≤ 1) :
    wedge2ZSubspace k₀ l₀ m Λ = ⊥ := by
  rw [eq_bot_iff, wedge2ZSubspace, Submodule.span_le]
  rintro _ ⟨i, j, rfl⟩
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp

/-- Every element of `areaBivectorSpan` pairs to zero against `(d_{2i-1}^*, d_{2j-1}^*)`. -/
theorem pairWedge2_dOddDual_dOddDual_eq_zero_of_mem_areaBivectorSpan
    {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)} (hr : r ∈ areaBivectorSpan k₀ l₀ m Λ)
    (i j : Fin m) :
    pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hr
  rintro _ ⟨ℓ, rfl⟩
  simp [areaBivector_eq]

/-- Vanishing criterion for a coupled pair of distinct non-opposite weight equations. -/
theorem two_weight_system_zero {k₀ : ℕ} {a b : Fin k₀ → ℝ} {x y : ℝ}
    (h1 : ∀ r : Fin k₀, a r * x + b r * y = 0) (h2 : ∀ r : Fin k₀, b r * x + a r * y = 0)
    (hne_pos : a ≠ b) (hne_neg : a ≠ -b) : x = 0 ∧ y = 0 := by
  have hsum : x + y = 0 := by
    have hex : ∃ r : Fin k₀, a r + b r ≠ 0 := by
      by_contra h; push Not at h; exact hne_neg (funext fun r ↦ eq_neg_of_add_eq_zero_left (h r))
    obtain ⟨r, hr⟩ := hex
    exact (mul_eq_zero.mp (show (a r + b r) * (x + y) = 0 by linear_combination h1 r + h2 r)
      ).resolve_left hr
  have hdiff : x - y = 0 := by
    have hex : ∃ r : Fin k₀, a r - b r ≠ 0 := by
      by_contra h; push Not at h; exact hne_pos (funext fun r ↦ sub_eq_zero.mp (h r))
    obtain ⟨r, hr⟩ := hex
    exact (mul_eq_zero.mp (show (a r - b r) * (x - y) = 0 by linear_combination h1 r - h2 r)
      ).resolve_left hr
  exact ⟨by linarith, by linarith⟩

/-- A nonzero weight row has at least one nonzero entry. -/
theorem row_nonzero_exists {k₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (j : Fin m) : ∃ l : Fin k₀, Λ j l ≠ 0 := by
  by_contra h; push Not at h; exact hrow j (funext h)

private lemma areaBivector_mem_invariantWedge2 (ℓ : Fin m) :
    areaBivector k₀ l₀ m Λ ℓ ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  rw [mem_invariantWedge2_iff]; intro x
  rw [← adCoboundary_apply, ← (flatLieBasis k₀ l₀ m Λ).sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [map_smul, adCoboundary_apply]
  suffices h0 : adWedge2 (R := ℝ) (flatLieBasis k₀ l₀ m Λ idx) (areaBivector k₀ l₀ m Λ ℓ) = 0 by
    rw [h0, smul_zero]
  rcases idx with i | j | ⟨k, p⟩
  · change adWedge2 (sVec k₀ l₀ m Λ i) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0; simp
  · change adWedge2 (zVec k₀ l₀ m Λ j) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0; simp
  · fin_cases p
    · change adWedge2 (dOdd k₀ l₀ m Λ k) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0; simp
    · change adWedge2 (dEven k₀ l₀ m Λ k) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0
      have hbr : ⁅dEven k₀ l₀ m Λ k, dOdd k₀ l₀ m Λ ℓ⁆ = 0 := by
        rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
      simp [hbr]

/-- `⋀^2 z` and `⊕_ℓ ℝ ω_ℓ` have trivial intersection. -/
theorem disjoint_wedge2ZSubspace_areaBivectorSpan :
    Disjoint (wedge2ZSubspace k₀ l₀ m Λ) (areaBivectorSpan k₀ l₀ m Λ) := by
  rw [Submodule.disjoint_def]; intro r hrz hrw
  have hz0 : ∀ α β, (∀ i j, pairWedge2 α β (wedge2 (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j)) = 0) →
      pairWedge2 α β r = 0 :=
        fun α β h ↦ Submodule.span_induction (by rintro _ ⟨i, j, rfl⟩; exact h i j)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hrz
  have hw0 : ∀ α β, (∀ ℓ, pairWedge2 α β (areaBivector k₀ l₀ m Λ ℓ) = 0) →
      pairWedge2 α β r = 0 := fun α β h ↦ Submodule.span_induction (by rintro _ ⟨ℓ, rfl⟩; exact h ℓ)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hrw
  rw [wedge2_eq_iff_coeffsOfWedge2_eq, coeffsOfWedge2_def, coeffsOfWedge2_def]
  ext i j <;> simp only [map_zero, ite_self]
  all_goals try split_ifs
  all_goals solve
    | rfl
    | (apply hz0; intro _ _; simp)
    | (apply hw0; intro _; simp [areaBivector])

/-- **Proposition 2.5** (`prop:inv2`, `eq:inv2`): under `IsCharacteristicMatrix Λ` and
`IsMultiplicityFreeWeights Λ`, `(⋀^2 g)^g = ⋀^2 z ⊔ ⊕_ℓ ℝ ω_ℓ`. -/
theorem prop_inv2_v2 (hΛ : IsCharacteristicMatrix Λ) (hnd : IsMultiplicityFreeWeights Λ) :
    invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) =
      wedge2ZSubspace k₀ l₀ m Λ ⊔ areaBivectorSpan k₀ l₀ m Λ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro r hr
    obtain ⟨ha, hb, hc, he, hg, hh, hmpn⟩ := (lemma_invariantWedge2_nondegenerate hΛ hnd r).mp hr
    rw [← toWedge2_coeffsOfWedge2 r, BivectorCoeffs.toWedge2_def]
    simp only [ha, hb, hc, he, hg, hh, zero_smul, ite_self, Finset.sum_const_zero, add_zero,
      zero_add]
    have hm0 : ∀ i j : Fin m, (if i < j then (coeffsOfWedge2 r).mCoeff i j •
        wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0) = 0 := fun i j ↦ by
      split_ifs with hij
      · rw [(hmpn i j hij).1, zero_smul]
      · rfl
    have hp0 : ∀ i j : Fin m, (if i < j then (coeffsOfWedge2 r).pCoeff i j •
        wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0) = 0 := fun i j ↦ by
      split_ifs with hij
      · rw [(hmpn i j hij).2.1, zero_smul]
      · rfl
    have hn_off : ∀ i j : Fin m, i ≠ j → (coeffsOfWedge2 r).nCoeff i j = 0 := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hmpn i j hlt).2.2.1
      · exact (hmpn j i hgt).2.2.2
    simp only [hm0, hp0, Finset.sum_const_zero, add_zero]
    refine Submodule.add_mem_sup
      (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, rfl⟩)
        · exact Submodule.zero_mem _)
      (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · rw [hn_off i j hij, zero_smul]; exact Submodule.zero_mem _)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, rfl⟩; rw [SetLike.mem_coe, mem_invariantWedge2_iff]; intro x; simp
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨ℓ, rfl⟩; exact areaBivector_mem_invariantWedge2 ℓ

/-- Equation `(eq:s-inv-decomp)`: under `∀ j, Λ j ≠ 0` and `IsMultiplicityFreeWeights Λ`,
`(⋀^2 g)^s = ⋀^2 a ⊔ ⊕_ℓ ℝ ω_ℓ`. -/
theorem sInvariantWedge2_eq (hrow : ∀ j : Fin m, Λ j ≠ 0) (hnd : IsMultiplicityFreeWeights Λ) :
    sInvariantWedge2 k₀ l₀ m Λ = wedge2ASubspace k₀ l₀ m Λ ⊔ areaBivectorSpan k₀ l₀ m Λ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro r hr
    rw [mem_sInvariantWedge2_iff] at hr
    have ha_u : ∀ α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
        (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) → ∀ j : Fin m,
        pairWedge2 α (dOddDual k₀ l₀ m Λ j) r = 0 ∧ pairWedge2 α (dEvenDual k₀ l₀ m Λ j) r = 0 := by
      intro α hα j; obtain ⟨l, hl⟩ := row_nonzero_exists hrow j
      have h1 := congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ j)) (hr l)
      have h2 := congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ j)) (hr l)
      rw [pairWedge2_adWedge2] at h1 h2
      simp only [hα l, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_zero_left,
        pairWedge2_smul_right, zero_add, map_zero, neg_mul, neg_eq_zero] at h1 h2
      exact ⟨(mul_eq_zero.mp h2).resolve_left hl, (mul_eq_zero.mp h1).resolve_left hl⟩
    have hmpn : ∀ i j : Fin m, i ≠ j →
        pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 ∧
        pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 ∧
        pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 := by
      intro i j hij
      have hneP : Λ j ≠ Λ i := by simpa [one_smul] using hnd i j hij 1 (Or.inl rfl)
      have hneN : Λ j ≠ -Λ i := by simpa [neg_one_smul] using hnd i j hij (-1) (Or.inr rfl)
      have hn1 : ∀ l, Λ j l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r +
          Λ i l * pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hr l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dOddDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
          map_zero] at h0
        linarith
      have hn2 : ∀ l, Λ i l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r +
          Λ j l * pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hr l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
          map_zero] at h0
        linarith
      have hm1 : ∀ l, Λ j l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r +
          Λ i l * (-pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r) = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hr l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
          pairWedge2_smul_right, map_zero] at h0; linarith
      have hm2 : ∀ l, Λ i l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r +
          Λ j l * (-pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r) = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hr l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
          pairWedge2_smul_right, map_zero] at h0; linarith
      exact ⟨(two_weight_system_zero hm1 hm2 hneP hneN).1,
        neg_eq_zero.mp (two_weight_system_zero hm1 hm2 hneP hneN).2,
        (two_weight_system_zero hn1 hn2 hneP hneN).1⟩
    rw [← toWedge2_coeffsOfWedge2 r, BivectorCoeffs.toWedge2_def, coeffsOfWedge2_def]
    dsimp only
    have hc0 : ∀ i j, pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 := fun i j ↦
      (ha_u _ (sDual_comp_ad_sVec i) j).1
    have he0 : ∀ i j, pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 := fun i j ↦
      (ha_u _ (sDual_comp_ad_sVec i) j).2
    have hg0 : ∀ i j, pairWedge2 (zDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 := fun i j ↦
      (ha_u _ (zDual_comp_ad_sVec i) j).1
    have hh0 : ∀ i j, pairWedge2 (zDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 := fun i j ↦
      (ha_u _ (zDual_comp_ad_sVec i) j).2
    have hm0 : ∀ i j, (if i < j then
        (if i < j then pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r else 0) •
        wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0) = 0 := fun i j ↦ by
      split_ifs with hij
      · rw [(hmpn i j (ne_of_lt hij)).1, zero_smul]
      · rfl
    have hp0 : ∀ i j, (if i < j then
        (if i < j then pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r else 0) •
        wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0) = 0 := fun i j ↦ by
      split_ifs with hij
      · rw [(hmpn i j (ne_of_lt hij)).2.1, zero_smul]
      · rfl
    simp only [hc0, he0, hg0, hh0, hm0, hp0, zero_smul, Finset.sum_const_zero, add_zero]
    refine Submodule.add_mem_sup (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨_, sVec_mem_aSubspace i, _, sVec_mem_aSubspace j, rfl⟩)
        · exact Submodule.zero_mem _
    · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, sVec_mem_aSubspace i, _, zVec_mem_aSubspace j, rfl⟩)
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨_, zVec_mem_aSubspace i, _, zVec_mem_aSubspace j, rfl⟩)
        · exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · rw [(hmpn i j hij).2.2, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_sInvariantWedge2_iff]; intro i
    rw [adWedge2_wedge2, bracket_eq_zero_of_mem_aSubspace (sVec_mem_aSubspace i) hx,
      bracket_eq_zero_of_mem_aSubspace (sVec_mem_aSubspace i) hy]; simp
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨ℓ, rfl⟩
    rw [SetLike.mem_coe, mem_sInvariantWedge2_iff]; intro i
    exact (mem_invariantWedge2_iff.mp (areaBivector_mem_invariantWedge2 ℓ)) (sVec k₀ l₀ m Λ i)

end BivectorInvariants


end Papers.arxiv_2310_12966

end
